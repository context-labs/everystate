//! Explicit-state breadth-first model checker (port of checker.ts).
use crate::ast::{Wrap, E, K, N};
use crate::eval::*;
use crate::intern::*;
use crate::model::*;
use crate::value::*;
use std::cmp::Ordering;
use std::cell::{Cell, RefCell};
use std::rc::Rc;

#[derive(Clone)]
pub struct TraceStep {
    pub state: StateRef,
    pub action: Option<usize>,
    pub id: i64,
}
#[derive(Clone, Copy)]
pub struct Outdegree {
    pub min: u32,
    pub avg: u32,
    pub p95: u32,
    pub max: u32,
}
pub struct CheckResult {
    pub status: &'static str,
    pub name: Option<String>,
    /// liveness: every PROPERTY that the counterexample violates, in the order of the configuration
    /// (TLC's message names them all; `name` is the first)
    pub violated: Vec<String>,
    pub message: Option<String>,
    pub trace: Option<Vec<TraceStep>>,
    /// liveness: index (0-based) of the state the lasso returns to; -1 = stuttering
    pub loop_to: Option<i64>,
    pub loop_action: Option<usize>,
    pub live_branches: usize,
    /// liveness: the counterexample is the trace followed by stuttering, and was found during the search
    /// when its last state was expanded (a safety-shaped temporal property; liveness.rs, `Onfly`). TLC
    /// reports it without a stuttering line and exits with status 12.
    pub finite: bool,
    /// deadlock: the temporal counterexample that the deadlocked state completes as well; TLC prints both
    pub also: Option<Box<CheckResult>>,
    /// TLC-style list of nested expression positions for evaluation errors
    pub call_stack: Option<String>,
    /// TLC message code for `message`, when it is not a generic error
    pub code: Option<u32>,
    /// TLC's exit status, when it is not the one of `status` and `code` (an evaluation error: `failed`)
    pub exit: Option<i32>,
    /// TLC's name for the exception it reports the error as, when that is not java.lang.RuntimeException
    pub exception: Option<&'static str>,
    /// an evaluation error of the search, before TLC's second pass over the step (`second_pass`): the
    /// state that was being expanded, and the exit status when that pass meets no error
    pub(crate) redo: Option<(usize, i32)>,
    pub generated: u64,
    pub distinct: u64,
    pub queue: u64,
    pub depth: u32,
    pub init_generated: u64,
    pub init_distinct: u64,
    pub print_summary: bool,
    pub outdegree: Option<Outdegree>,
}

/// Progress notifications (the CLI prints TLC's progress messages from these).
pub trait Events {
    fn init_done(&mut self, _init_generated: u64, _init_distinct: u64) {}
    fn progress(&mut self, _depth: u32, _generated: u64, _distinct: u64, _queue: u64) {}
    /// phase: "branches" | "start" | "end"
    fn liveness(&mut self, _phase: &str, _branches: usize, _depth: u32, _generated: u64, _distinct: u64) {}
    /// A remark about the run itself (the parallel search going back to one worker).
    fn note(&mut self, _text: &str) {}
}
pub struct NoEvents;
impl Events for NoEvents {}

/// When temporal properties are checked (TLC's `-lncheck`; see "Periodic liveness checking" in liveness.rs).
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum LnCheck {
    /// TLC's default: on the partial state graph during the search, the first time when `first`
    /// states have been expanded, and on the complete graph at the end.
    Periodic { first: usize },
    /// `-lncheck final` (and `seqfinal`): only on the complete graph.
    Final,
    /// `-lncheck off`: never. TLC then reports success whatever the temporal properties say.
    Off,
}
/// The number of expanded states at which the first periodic liveness check runs.
pub const LNCHECK_FIRST: usize = 1 << 16;
impl Default for LnCheck {
    fn default() -> LnCheck {
        LnCheck::Periodic { first: LNCHECK_FIRST }
    }
}

pub struct CheckOptions {
    pub check_deadlock: bool,
    pub record_graph: bool,
    pub lncheck: LnCheck,
    /// parallel breadth-first search (`-workers N`, N > 1); None = one worker
    pub par: Option<ParConfig>,
    /// Where the states are kept; None = in memory. With a store the search runs on one worker, on
    /// values and without the step cache (see `Checker::ext`).
    pub store: Option<Box<dyn crate::store::StateStore>>,
    /// count the states each action generates and finds (`-coverage`; `Checker::coverage`)
    pub coverage: bool,
    /// `-analyze`: disable compiled plans and idmode/StepMemo so every expression runs through
    /// the instrumented tree-walker, and track dynamic variable/constraint statistics.
    pub analyze: bool,
}

/// What `-coverage` counts during a search (`Checker::cover`). The states an action found are not
/// here: they are counted at the end, from `Checker::act`.
#[derive(Default)]
pub(crate) struct Tally {
    /// per action: the successors it generated
    pub(crate) generated: Vec<u64>,
    /// per action: the new states that only TLC's second pass came to (`Checker::second_pass`)
    found_again: Vec<u64>,
    /// per initial predicate: the states it gave, and the complete states it did not hold for
    init: Vec<[u64; 2]>,
    /// how often the initial states were enumerated again: for a behaviour (`Checker::cover_replay`),
    /// or as far as the one that could not be evaluated (`Checker::init_failed`)
    init_again: Cell<u64>,
    /// The actions of the successors of the state the sequential search expanded last, and the
    /// number of states generated before them. They are counted when the next state is expanded or
    /// at the end, as many as the search got to, so that the loop over the successors pays nothing.
    last: Vec<u32>,
    before: u64,
}
impl Tally {
    /// Counts the successors of the state expanded last; `generated` is the search's count now.
    fn settle(&mut self, generated: u64) {
        let n = ((generated - self.before) as usize).min(self.last.len());
        for &a in &self.last[..n] {
            self.generated[a as usize] += 1;
        }
        self.last.clear();
    }
    /// The actions of the successors generated for one state.
    pub(crate) fn count(&mut self, acts: &[u32]) {
        for &a in acts {
            self.generated[a as usize] += 1;
        }
    }
}
/// One line of TLC's coverage report: an initial predicate or an action, with its two counts.
pub struct CoverLine {
    pub label: String,
    pub init: bool,
    /// an action: the new states it found; an initial predicate: the states it gave
    pub distinct: u64,
    /// an action: the states it generated; an initial predicate: also the complete states it did not hold for
    pub generated: u64,
}

/// How to run the search on several threads. Every worker thread builds its own copy of the model
/// (`factory`), because the evaluator, the syntax tree and all values are single-threaded.
#[derive(Clone)]
pub struct ParConfig {
    pub workers: usize,
    pub factory: std::sync::Arc<dyn Fn() -> R<Model> + Send + Sync>,
    /// a level is searched in parallel when it has at least this many states
    pub min_frontier: usize,
    /// ... and, unless `eager`, the search has been running for a moment (starting the workers costs
    /// about as much as checking a small model)
    pub eager: bool,
    /// states per unit of work handed to a worker; 0 = chosen per level
    pub chunk: usize,
}

/// Open-addressing hash set of 64-bit fingerprints mapping to state ids.
///
/// One thread writes it while others may read it (the parallel search merges a level while the workers
/// still look fingerprints up): a slot's id is stored before its key, which is stored with release
/// ordering and read with acquire ordering, so a reader that finds a key finds its id. Growing needs
/// `&mut`, so no reader is left; `put_shared` refuses to insert when it would have to grow.
///
/// A large set is cut in `SEGMENTS` segments of consecutive slots, by the top bits of the fingerprint
/// (`segment`, the same whatever the size of the set), and a fingerprint is looked for in its segment
/// only (probing wraps around inside it): threads that insert fingerprints of disjoint sets of segments
/// do not meet (`put_owned`, the parallel search's merge).
pub struct FpSet {
    keys: Box<[AtomicU64]>, // 0 = empty
    /// The id of each fingerprint's state. An id of 0 is what an untouched slot holds and is never
    /// written, so a search that needs no ids (`Checker::lean` gives 0 for every state) leaves the
    /// pages of this array untouched: they take no memory.
    ids: Box<[AtomicU32]>,
    size: AtomicUsize,
    mask: usize,
    /// slots per segment - 1, and per segment (a set of one segment: `mask` and 0)
    seg_mask: usize,
    seg_len: usize,
}
/// The segments of a set of at least `SEGMENTED` slots (a smaller one has one segment: a segment of
/// 1024 slots or more, at most half full, is far from full however its share of the fingerprints
/// falls).
pub const SEGMENTS: usize = 64;
const SEGMENTED: usize = SEGMENTS << 10;
use std::sync::atomic::{AtomicU32, AtomicU64, AtomicUsize, Ordering as AtOrd};
// (zeroed memory from the allocator, as `vec![0; n]` gets it: the pages are touched only when used)
pub(crate) fn zeroed_u64(n: usize) -> Box<[AtomicU64]> {
    let b = vec![0u64; n].into_boxed_slice();
    // SAFETY: AtomicU64 has the same size and bit validity as u64, and the same alignment (asserted below)
    unsafe { Box::from_raw(Box::into_raw(b) as *mut [AtomicU64]) }
}
fn zeroed_u32(n: usize) -> Box<[AtomicU32]> {
    let b = vec![0u32; n].into_boxed_slice();
    // SAFETY: AtomicU32 has the same size and bit validity as u32, and the same alignment (asserted below)
    unsafe { Box::from_raw(Box::into_raw(b) as *mut [AtomicU32]) }
}
// (an atomic can be more aligned than its integer, as AtomicU64 is on 32-bit x86; not on any target here)
const _: () = assert!(std::mem::align_of::<AtomicU64>() == std::mem::align_of::<u64>());
const _: () = assert!(std::mem::align_of::<AtomicU32>() == std::mem::align_of::<u32>());
impl FpSet {
    pub fn new() -> FpSet {
        FpSet::with_capacity(1 << 16)
    }
    /// `cap` must be a power of two.
    pub fn with_capacity(cap: usize) -> FpSet {
        let (seg_mask, seg_len) = Self::segs_for(cap);
        FpSet { keys: zeroed_u64(cap), ids: zeroed_u32(cap), size: AtomicUsize::new(0), mask: cap - 1, seg_mask, seg_len }
    }
    fn segs_for(cap: usize) -> (usize, usize) {
        if cap >= SEGMENTED { (cap / SEGMENTS - 1, cap / SEGMENTS) } else { (cap - 1, 0) }
    }
    /// Whether the set is cut in segments (see `segment`).
    pub fn segmented(&self) -> bool {
        self.seg_len > 0
    }
    /// The slot where the search for a key starts.
    #[inline(always)]
    fn home(&self, key: u64) -> usize {
        (Self::segment_of(key) * self.seg_len) | (key as usize & self.seg_mask)
    }
    #[inline(always)]
    fn segment_of(key: u64) -> usize {
        (key >> (64 - SEGMENTS.trailing_zeros())) as usize
    }
    /// The slot after `i` in its segment.
    #[inline(always)]
    fn next(&self, i: usize) -> usize {
        (i & !self.seg_mask) | ((i + 1) & self.seg_mask)
    }
    /// The segment of `fp` (below `SEGMENTS`) when the set is `segmented`.
    #[inline]
    pub fn segment(fp: u64) -> usize {
        Self::segment_of(Self::key(fp))
    }
    /// `put` by one of several threads that insert at once, each into segments no other touches, while
    /// nobody reads; Err(()) when the set would have to grow first (see `room`).
    #[inline]
    pub fn put_owned(&self, fp: u64, id: u32) -> Result<Option<u32>, ()> {
        if self.size.load(AtOrd::Relaxed) * 2 >= self.keys.len() {
            return Err(());
        }
        Ok(self.insert(fp, id))
    }
    pub fn len(&self) -> usize {
        self.size.load(AtOrd::Relaxed)
    }
    #[inline]
    fn key(fp: u64) -> u64 {
        if fp == 0 { 0x9E37_79B9_7F4A_7C15 } else { fp }
    }
    /// The id stored for `fp`, without inserting.
    #[inline]
    pub fn get(&self, fp: u64) -> Option<u32> {
        let fp = Self::key(fp);
        let mut i = self.home(fp);
        loop {
            let k = self.keys[i].load(AtOrd::Acquire);
            if k == 0 {
                return None;
            }
            if k == fp {
                return Some(self.ids[i].load(AtOrd::Relaxed));
            }
            i = self.next(i);
        }
    }
    /// Returns the existing id, or None after inserting `id`.
    #[inline]
    pub fn put(&mut self, fp: u64, id: u32) -> Option<u32> {
        if *self.size.get_mut() * 2 >= self.keys.len() {
            self.grow();
        }
        let fp = Self::key(fp);
        let mut i = self.home(fp);
        loop {
            let k = *self.keys[i].get_mut();
            if k == 0 {
                if id != 0 {
                    *self.ids[i].get_mut() = id;
                }
                *self.keys[i].get_mut() = fp;
                *self.size.get_mut() += 1;
                return None;
            }
            if k == fp {
                return Some(*self.ids[i].get_mut());
            }
            i = self.next(i);
        }
    }
    /// `put` while other threads may be reading; Err(()) when the set would have to grow first.
    #[inline]
    pub fn put_shared(&self, fp: u64, id: u32) -> Result<Option<u32>, ()> {
        if self.size.load(AtOrd::Relaxed) * 2 >= self.keys.len() {
            return match self.get(fp) {
                Some(x) => Ok(Some(x)),
                None => Err(()),
            };
        }
        Ok(self.insert(fp, id))
    }
    /// Inserts `fp` (with id 0) unless it is there; whether it was not. For threads that insert at once,
    /// each into segments no other touches, while nobody reads, into a set with room for all they insert
    /// (`room`); the size is theirs to update (`add_len`).
    #[inline]
    pub fn insert_owned(&self, fp: u64) -> bool {
        let fp = Self::key(fp);
        let mut i = self.home(fp);
        loop {
            let k = self.keys[i].load(AtOrd::Relaxed);
            if k == 0 {
                self.keys[i].store(fp, AtOrd::Relaxed);
                return true;
            }
            if k == fp {
                return false;
            }
            i = self.next(i);
        }
    }
    /// Counts `n` fingerprints that `insert_owned` inserted.
    pub fn add_len(&self, n: usize) {
        self.size.fetch_add(n, AtOrd::Relaxed);
    }
    /// (only one thread inserts at a time into a segment)
    #[inline]
    fn insert(&self, fp: u64, id: u32) -> Option<u32> {
        let fp = Self::key(fp);
        let mut i = self.home(fp);
        loop {
            let k = self.keys[i].load(AtOrd::Relaxed);
            if k == 0 {
                if id != 0 {
                    self.ids[i].store(id, AtOrd::Relaxed);
                }
                self.keys[i].store(fp, AtOrd::Release);
                self.size.fetch_add(1, AtOrd::Relaxed);
                return None;
            }
            if k == fp {
                return Some(self.ids[i].load(AtOrd::Relaxed));
            }
            i = self.next(i);
        }
    }
    /// Whether `fp` is in the set. (`&mut`: nobody else reads it, so the loads need no ordering.)
    #[inline]
    pub fn contains(&mut self, fp: u64) -> bool {
        let fp = Self::key(fp);
        let mut i = self.home(fp);
        loop {
            let k = *self.keys[i].get_mut();
            if k == 0 {
                return false;
            }
            if k == fp {
                return true;
            }
            i = self.next(i);
        }
    }
    /// Whether `fp` is in the set, while one thread may be inserting: a key being inserted may not be
    /// seen yet (no id is read, so no ordering is needed).
    #[inline]
    pub fn has(&self, fp: u64) -> bool {
        let fp = Self::key(fp);
        let mut i = self.home(fp);
        loop {
            let k = self.keys[i].load(AtOrd::Relaxed);
            if k == 0 {
                return false;
            }
            if k == fp {
                return true;
            }
            i = self.next(i);
        }
    }
    /// Starts loading the slot where `fp` would be (a lookup of it soon after then waits less).
    #[inline]
    pub fn prefetch(&self, fp: u64) {
        let i = self.home(Self::key(fp));
        let p = self.keys[i].as_ptr() as *const u8;
        #[cfg(target_arch = "aarch64")]
        // SAFETY: a prefetch only hints the cache; the address is inside the table
        unsafe {
            std::arch::asm!("prfm pldl1keep, [{0}]", in(reg) p, options(nostack, readonly, preserves_flags));
        }
        #[cfg(target_arch = "x86_64")]
        // SAFETY: as above
        unsafe {
            std::arch::x86_64::_mm_prefetch(p as *const i8, std::arch::x86_64::_MM_HINT_T0);
        }
        #[cfg(not(any(target_arch = "aarch64", target_arch = "x86_64")))]
        let _ = p;
    }
    /// Whether `more` insertions fit without growing.
    pub fn room(&self, more: usize) -> bool {
        (self.len() + more) * 2 < self.keys.len()
    }
    pub fn capacity(&self) -> usize {
        self.keys.len()
    }
    /// A set of `cap` slots (a power of two, at least this one's, which is segmented) to be filled with
    /// this set's fingerprints by `refill_segment`, for every segment; it counts them already.
    #[cfg_attr(target_arch = "wasm32", allow(dead_code))]
    pub(crate) fn empty_like(&self, cap: usize) -> FpSet {
        debug_assert!(self.segmented() && cap >= self.capacity() && cap.is_power_of_two());
        let mut s = FpSet::with_capacity(cap);
        *s.size.get_mut() = self.len();
        s
    }
    /// Puts the fingerprints of segment `seg` of `old` into this set (larger, segmented: they go to the
    /// same segment). Threads that fill different segments at once do not meet.
    #[cfg_attr(target_arch = "wasm32", allow(dead_code))]
    pub(crate) fn refill_segment(&self, old: &FpSet, seg: usize) {
        for j in seg * old.seg_len..(seg + 1) * old.seg_len {
            let k = old.keys[j].load(AtOrd::Relaxed);
            if k == 0 {
                continue;
            }
            let mut i = self.home(k);
            while self.keys[i].load(AtOrd::Relaxed) != 0 {
                i = self.next(i);
            }
            let id = old.ids[j].load(AtOrd::Relaxed);
            if id != 0 {
                self.ids[i].store(id, AtOrd::Relaxed);
            }
            self.keys[i].store(k, AtOrd::Relaxed);
        }
    }
    pub(crate) fn grow(&mut self) {
        let cap = self.keys.len() * 2;
        let ok = std::mem::replace(&mut self.keys, zeroed_u64(cap));
        let oi = std::mem::replace(&mut self.ids, zeroed_u32(cap));
        self.mask = cap - 1;
        (self.seg_mask, self.seg_len) = Self::segs_for(cap);
        for (j, k) in ok.iter().enumerate() {
            let k = k.load(AtOrd::Relaxed);
            if k == 0 {
                continue;
            }
            let mut i = self.home(k);
            while *self.keys[i].get_mut() != 0 {
                i = self.next(i);
            }
            *self.keys[i].get_mut() = k;
            let id = oi[j].load(AtOrd::Relaxed);
            if id != 0 {
                *self.ids[i].get_mut() = id;
            }
        }
    }
}

// ---- state fingerprints ----
// A state's fingerprint is `fp_finish` of the sum (mod 2^64) of one term per variable; a term mixes the
// variable's index with the word of its value (`value_word`: content-based, cached inside composite values).
// Being a sum, the fingerprint of a successor is its parent's with the terms of the changed variables
// replaced, so unchanged variables cost one pointer comparison each.
#[inline]
fn mix64(mut x: u64) -> u64 {
    x ^= x >> 30;
    x = x.wrapping_mul(0xBF58_476D_1CE4_E5B9);
    x ^= x >> 27;
    x = x.wrapping_mul(0x94D0_49BB_1331_11EB);
    x ^ (x >> 31)
}
#[inline]
pub(crate) fn var_term(i: usize, word: u64) -> u64 {
    mix64(word ^ (i as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15))
}
#[inline]
pub(crate) fn fp_finish(sum: u64) -> u64 {
    mix64(sum ^ 0x243F_6A88_85A3_08D3)
}
fn fp_sum(vals: &[Value]) -> R<u64> {
    let mut sum = 0u64;
    for (i, v) in vals.iter().enumerate() {
        sum = sum.wrapping_add(var_term(i, value_word(v)?));
    }
    Ok(sum)
}
/// The two values are certainly equal: the same scalar or the same shared composite.
#[inline]
fn same_value(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Int(x), Value::Int(y)) => x == y,
        (Value::Bool(x), Value::Bool(y)) => x == y,
        (Value::Str(x), Value::Str(y)) => x == y,
        (Value::Model(x), Value::Model(y)) => x == y,
        (Value::Tuple(x), Value::Tuple(y)) => Rc::ptr_eq(x, y),
        (Value::Record(x), Value::Record(y)) => Rc::ptr_eq(x, y),
        (Value::Fcn(x), Value::Fcn(y)) => Rc::ptr_eq(x, y),
        (Value::Set(x), Value::Set(y)) => Rc::ptr_eq(x, y),
        _ => false,
    }
}

/// The state with every value replaced by the canonical equal value, where there is one (`hashcons`).
fn canon_state(s: &StateRef, nv: usize) -> StateRef {
    StateData::new(s.snapshot(nv).into_iter().map(crate::hashcons::canon_or_keep).collect())
}

/// The fingerprint terms of the variables of a state whose successors are being fingerprinted.
#[derive(Default)]
pub(crate) struct ParentTerms {
    term: Vec<u64>,
    /// the words the terms were made from
    word: Vec<u64>,
    sum: u64,
}
impl ParentTerms {
    /// What a successor's fingerprint is computed from at a step-cache hit (`compile::cached_rows`).
    pub(crate) fn fp_ctx<'a>(&'a self, seen: &'a FpSet) -> crate::compile::FpCtx<'a> {
        crate::compile::FpCtx { seen, ids: crate::hashcons::Local::get(), words: &self.word, terms: &self.term, sum: self.sum, verify: crate::compile::verify_deltas() }
    }
}

/// Where `successors_with` puts the successors it finds.
trait Sink {
    fn emit(&mut self, vals: &[Value], action: u32);
    fn mark(&self) -> usize;
    /// Forgets the successors emitted since `mark`.
    fn truncate(&mut self, mark: usize);
}
struct StateSink<'a> {
    out: &'a mut Vec<StateRef>,
    act: &'a mut Vec<u32>,
}
impl Sink for StateSink<'_> {
    fn emit(&mut self, vals: &[Value], action: u32) {
        self.out.push(StateData::new(vals.to_vec()));
        self.act.push(action);
    }
    fn mark(&self) -> usize {
        self.act.len()
    }
    fn truncate(&mut self, mark: usize) {
        self.out.truncate(mark);
        self.act.truncate(mark);
    }
}
struct RowSink<'a> {
    out: &'a mut Vec<Value>,
    act: &'a mut Vec<u32>,
    n: usize,
}
impl Sink for RowSink<'_> {
    fn emit(&mut self, vals: &[Value], action: u32) {
        self.out.extend_from_slice(vals);
        self.act.push(action);
    }
    fn mark(&self) -> usize {
        self.act.len()
    }
    fn truncate(&mut self, mark: usize) {
        self.out.truncate(mark * self.n);
        self.act.truncate(mark);
    }
}

/// Successors as rows of ids (see `stepcache::Rows`); a step-cache hit adds to the same rows directly.
struct IdSink<'a> {
    rows: &'a std::cell::RefCell<crate::stepcache::Rows>,
    /// where the rows were at the last mark
    at: Cell<Option<crate::stepcache::RowsMark>>,
}
impl Sink for IdSink<'_> {
    fn emit(&mut self, vals: &[Value], _action: u32) {
        // (the action is `cur_act`, set by `successors_with`)
        self.rows.borrow_mut().push_values(vals);
    }
    fn mark(&self) -> usize {
        let r = self.rows.borrow();
        self.at.set(Some(r.mark()));
        r.len()
    }
    fn truncate(&mut self, _mark: usize) {
        let m = self.at.get().expect("a mark before truncating");
        self.rows.borrow_mut().truncate(m);
    }
}

/// The states of a search whose successors are rows of ids: the row of each state, in state order.
/// A variable whose value cannot be interned is `NOT_INTERNED + i`, `i` an index into `opaque`.
#[derive(Default)]
pub(crate) struct IdStore {
    nv: usize,
    /// the rows of the states from `base` on
    ids: Vec<crate::hashcons::Id>,
    /// the states before `base` have been released, and so have those before `gone` (their rows are
    /// still in `ids` until enough of them make moving the rest worth it)
    base: usize,
    gone: usize,
    opaque: Vec<Value>,
}
impl IdStore {
    fn row(&self, i: usize) -> &[crate::hashcons::Id] {
        &self.ids[(i - self.base) * self.nv..(i - self.base + 1) * self.nv]
    }
    /// The rows of the states before `upto` are not needed again.
    fn release(&mut self, upto: usize) {
        self.gone = upto;
        let (dead, held) = (upto - self.base, self.ids.len() / self.nv.max(1));
        if dead >= 1 << 12 && dead * 2 >= held {
            self.ids.drain(..dead * self.nv);
            self.base = upto;
        }
    }
    /// Appends a successor row of `rows`, interning the values it holds as values (those that cannot be
    /// interned stay values, in `opaque`).
    fn push_row(&mut self, row: &[crate::hashcons::Id], rows: &crate::stepcache::Rows) {
        use crate::hashcons::NOT_INTERNED;
        for &x in row {
            if x >= NOT_INTERNED {
                let v = rows.value(x);
                match crate::hashcons::id(&v) {
                    Some(y) => self.ids.push(y),
                    None => {
                        self.opaque.push(v);
                        self.ids.push(NOT_INTERNED + (self.opaque.len() - 1) as u32);
                    }
                }
            } else {
                self.ids.push(x);
            }
        }
    }
    pub(crate) fn push_values(&mut self, vals: &[Value]) {
        for v in &vals[..self.nv] {
            self.push_value(v);
        }
    }
    /// Appends one variable of a row; its id, unless the value cannot be interned.
    #[inline]
    pub(crate) fn push_value(&mut self, v: &Value) -> Option<crate::hashcons::Id> {
        use crate::hashcons::NOT_INTERNED;
        let x = crate::hashcons::id(v);
        match x {
            Some(x) => self.ids.push(x),
            None => {
                self.opaque.push(v.clone());
                self.ids.push(NOT_INTERNED + (self.opaque.len() - 1) as u32);
            }
        }
        x
    }
    /// Appends one variable of a row, by the id of its value.
    #[cfg_attr(target_arch = "wasm32", allow(dead_code))]
    pub(crate) fn push_id(&mut self, x: crate::hashcons::Id) {
        self.ids.push(x);
    }
    /// The fingerprint terms of the state whose row is `row` (as `Checker::parent_terms` gets them from
    /// its values).
    fn parent_terms(&self, row: &[crate::hashcons::Id], nv: usize, pt: &mut ParentTerms) -> R<()> {
        use crate::hashcons::NOT_INTERNED;
        pt.term.resize(nv, 0);
        pt.word.resize(nv, 0);
        pt.sum = 0;
        let ids = crate::hashcons::Local::get();
        for (k, &x) in row[..nv].iter().enumerate() {
            let w = if x >= NOT_INTERNED { value_word(&self.opaque[(x - NOT_INTERNED) as usize])? } else { ids.word(x) };
            pt.word[k] = w;
            pt.term[k] = var_term(k, w);
            pt.sum = pt.sum.wrapping_add(pt.term[k]);
        }
        Ok(())
    }
    fn values(&self, row: &[crate::hashcons::Id]) -> Vec<Value> {
        use crate::hashcons::NOT_INTERNED;
        crate::hashcons::with_ids(|ids| row.iter().map(|&x| if x >= NOT_INTERNED { self.opaque[(x - NOT_INTERNED) as usize].clone() } else { ids.value(x) }).collect())
    }
    pub(crate) fn state(&self, i: usize) -> StateRef {
        StateData::new(self.values(self.row(i)))
    }
    /// Makes `st` state `i` (`StateData::refill_with`: for a state nothing else holds on to).
    fn refill(&self, i: usize, st: &StateData) {
        use crate::hashcons::NOT_INTERNED;
        let row = self.row(i);
        crate::hashcons::with_ids(|ids| st.refill_with(|v| v.extend(row.iter().map(|&x| if x >= NOT_INTERNED { self.opaque[(x - NOT_INTERNED) as usize].clone() } else { ids.value(x) }))));
    }
    /// The number of states whose rows were pushed (the released ones included).
    pub(crate) fn count(&self) -> usize {
        self.base + if self.nv == 0 { 0 } else { self.ids.len() / self.nv }
    }
}

/// The recorded state graph: the steps of every expanded state, in the order the search took them,
/// in flat arrays (a vector per state costs more than the steps it holds). States are expanded in the
/// order of their numbers, so the steps of state `i` are those from `start[i]` to `start[i + 1]` (to
/// the end for the state expanded last); a state that is not expanded yet has no steps.
#[derive(Default)]
pub struct Steps {
    start: Vec<usize>,
    to: Vec<u32>,
    act: Vec<u32>,
    /// the real successor state of each step, as a row of ids (only with VIEW/SYMMETRY + liveness)
    real: Option<IdStore>,
}
impl Steps {
    /// State `sid` is about to be expanded: the steps pushed from here on are its steps.
    #[inline]
    pub(crate) fn begin(&mut self, sid: usize) {
        assert_eq!(self.start.len(), sid, "the state graph is recorded in the order of the states");
        self.start.push(self.to.len());
    }
    #[inline]
    pub(crate) fn push(&mut self, to: u32, act: u32) {
        self.to.push(to);
        self.act.push(act);
    }
    /// (with `keep_real`: once for every step, after `push`)
    #[inline]
    pub(crate) fn push_real(&mut self, t: impl FnOnce() -> StateRef) {
        if let Some(r) = &mut self.real {
            t().with(|v| r.push_values(v));
        }
    }
    /// The real successor state of every step is kept too (`nv` variables).
    pub(crate) fn keep_real(&mut self, nv: usize) {
        self.real = Some(IdStore { nv, ..Default::default() });
    }
    pub(crate) fn keeps_real(&self) -> bool {
        self.real.is_some()
    }
    pub(crate) fn clear(&mut self) {
        self.start.clear();
        self.to.clear();
        self.act.clear();
        if let Some(r) = &mut self.real {
            *r = IdStore { nv: r.nv, ..Default::default() };
        }
    }
    /// Where the steps of state `i` are in `to`, `act` and `real`.
    #[inline]
    pub fn of(&self, i: usize) -> std::ops::Range<usize> {
        match self.start.get(i) {
            Some(&a) => a..self.start.get(i + 1).copied().unwrap_or(self.to.len()),
            None => 0..0,
        }
    }
    /// The states the steps of state `i` lead to, and the actions they are steps of.
    #[inline]
    pub fn to(&self, i: usize) -> &[u32] {
        &self.to[self.of(i)]
    }
    #[inline]
    pub fn act(&self, i: usize) -> &[u32] {
        &self.act[self.of(i)]
    }
    /// The real successor state of step `j` (a position in `of`), when those are kept.
    pub(crate) fn real(&self, j: usize) -> Option<StateRef> {
        self.real.as_ref().map(|r| r.state(j))
    }
}

/// Applies a model-value permutation; None when the value is unchanged.
/// `m` is a dense table indexed by string id (identity where the entry equals the index or is missing).
pub fn permute(v: &Value, m: &[u32]) -> R<Option<Value>> {
    fn all(vs: &[Value], m: &[u32]) -> R<Option<Vec<Value>>> {
        let mut out: Option<Vec<Value>> = None;
        for (i, x) in vs.iter().enumerate() {
            if let Some(y) = permute(x, m)? {
                let o = out.get_or_insert_with(|| vs.to_vec());
                o[i] = y;
            }
        }
        Ok(out)
    }
    Ok(match v {
        Value::Model(x) => match m.get(x.0 as usize) {
            Some(y) if *y != x.0 => Some(Value::Model(StrId(*y))),
            _ => None,
        },
        Value::Tuple(t) => all(t, m)?.map(|e| Value::Tuple(TupleV::rc(e))),
        Value::Record(r) => all(&r.vals, m)?.map(|vals| Value::Record(Rc::new(RecordV::new(r.names.clone(), vals)))),
        Value::Fcn(f) => {
            let d = all(&f.dom, m)?;
            let vs = all(&f.vals, m)?;
            match (d, vs) {
                (None, None) => None,
                (None, Some(vals)) => Some(Value::Fcn(Rc::new(FcnV::new(f.dom.clone(), vals)))),
                (Some(d), vs) => {
                    let vals = vs.unwrap_or_else(|| f.vals.clone());
                    Some(make_fcn_from_pairs(d.into_iter().zip(vals).collect())?)
                }
            }
        }
        Value::Set(s) => match &s.k {
            SetK::Interval(..) => None,
            _ => match all(s.elems()?, m)? {
                None => None,
                Some(e) => Some(mk_set(e)?),
            },
        },
        _ => None,
    })
}

/// Violations gathered across a bounded graph exploration (`everystate explain`).
#[derive(Default)]
pub struct CollectedViolations {
    /// First safety, deadlock, or action-property violation found in BFS order.
    pub first: Option<CheckResult>,
    /// All invariant-violating state ids in the graph with their invariant index.
    pub bad_invariants: Vec<(u32, usize)>,
    /// Fast membership set of invariant-violating state ids (not expanded further).
    pub bad_inv_set: std::collections::HashSet<u32>,
    /// All expanded state ids that deadlocked.
    pub deadlocks: Vec<u32>,
    /// Action-property violating transitions `(from_sid, to_id, action_idx, prop_name)`.
    pub bad_actions: Vec<(u32, i64, usize, String)>,
}

pub struct Checker<'a> {
    pub model: &'a Model,
    pub ev: &'static Evaluator,
    pub opts: CheckOptions,
    pub states: Vec<StateRef>,
    pub parent: Vec<u32>,
    /// The id of the first state of each level (level 1: the initial states). States are numbered level
    /// by level, so this gives every state's level (`level_of`) without a number per state.
    pub(crate) level_first: Vec<u32>,
    pub act: Vec<i32>,
    /// the recorded graph (if record_graph)
    pub steps: Steps,
    pub inits: Vec<u32>,
    pub(crate) fps: FpSet,
    pub generated: u64,
    pub init_generated: u64,
    pub init_distinct: u64,
    /// `-coverage`: the counts per action and initial predicate; None without it
    pub(crate) cover: Option<Box<Tally>>,
    pub head: usize,
    pub depth: u32,
    nvars: usize,
    /// the symmetry permutations as dense tables indexed by string id
    perms: Vec<Vec<u32>>,
    /// memo of `permute` for compound values: (value hash, permutation index) -> (value, its image)
    /// (the key is a hash already: the table mixes it, and does not hash it again as a byte string)
    perm_memo: std::cell::RefCell<std::collections::HashMap<(u64, u32), (Value, Option<Value>), crate::codec::FxBuild>>,
    pub(crate) outdeg: Vec<u64>,
    pub(crate) cur_level: u32,
    /// Also the placeholder in `states` for a state that the parallel search holds in serialized form
    /// only (see `state_at`).
    pub(crate) empty: StateRef,
    /// Index of the first state of the next level while the search may still go parallel; usize::MAX otherwise.
    #[cfg_attr(target_arch = "wasm32", allow(dead_code))]
    pub(crate) level_end: usize,
    pub(crate) last_progress: f64,
    #[cfg_attr(target_arch = "wasm32", allow(dead_code))]
    pub(crate) t_start: f64,
    /// Periodic liveness checking: the temporal formulas with what earlier checks computed, and the
    /// number of expanded states (`head`) at which the next check runs; usize::MAX = never, which is
    /// all a model without temporal properties pays (one comparison per expanded state).
    pub(crate) live: Option<Box<crate::liveness::PreparedLiveness>>,
    pub(crate) live_next: usize,
    /// Safety-shaped temporal properties, checked as each state is expanded (liveness.rs, `Onfly`); None
    /// when the model has none, which is all other models pay (one test per expanded state).
    pub(crate) onfly: Option<Box<crate::liveness::Onfly>>,
    /// Under a VIEW: the branch whose counterexample TLC could not print during the search, and the
    /// state that was expanded then (liveness.rs, `expanded`); the graphs TLC checks afterwards lack
    /// what that cost them (`Liveness::view_product`).
    pub(crate) onfly_lost: Option<(usize, usize)>,
    /// A temporal formula reads TLCGet("level"): the level is the one TLC has where it evaluates,
    /// so the formulas are checked on the graph TLC builds, as under a VIEW, and every step keeps
    /// the state it leads to (liveness.rs, `Liveness::lvl`).
    pub(crate) live_levels: bool,
    /// Temporal properties whose predicates are evaluated as each state is expanded (liveness.rs,
    /// `LiveBits`): the graph is recorded there with their values, not in `steps`, and the states are
    /// released as in `lean`.
    pub(crate) bits: Option<Box<crate::liveness::LiveBits>>,
    /// what a periodic check found while the parallel search was merging a level
    #[cfg_attr(target_arch = "wasm32", allow(dead_code))]
    pub(crate) live_hit: Option<CheckResult>,
    #[cfg(not(target_arch = "wasm32"))]
    pub(crate) par: Option<Box<crate::par::Par>>,
    /// Successors are kept as rows of a reusable buffer and a state is allocated only when its fingerprint
    /// is new. Possible when nothing but the fingerprint set looks at a generated state: no CONSTRAINT,
    /// ACTION_CONSTRAINT, VIEW, SYMMETRY, action property or recorded graph. Otherwise every successor is
    /// allocated before it is looked up.
    flat: bool,
    /// the action `successors_with` is evaluating, or evaluated last
    act_now: Cell<u32>,
    /// the compiled actions and invariants (see compile.rs); None with EVERYSTATE_EVAL=tree
    plans: Option<crate::compile::Plans>,
    /// Flat and one worker: states are kept as rows of value ids (`IdStore`), successors are found as
    /// rows of ids, and a state is rebuilt as values only to be expanded or checked. `states` then holds
    /// the placeholder `empty` for every state.
    idmode: bool,
    pub(crate) store: IdStore,
    /// The states of a recorded graph are all kept, and read again by the temporal properties and
    /// `-dump`: as rows of value ids in `store` too, though the search runs on values. (A state kept as
    /// values takes several times the memory, and one the parallel search found shares no value with
    /// any other.) The rows are those of the first `store.count()` states, for which `states` holds
    /// the placeholder `empty`: all states while one thread searches, and those the parallel search
    /// has handed over (`Par::to_rows`).
    pub(crate) rows: bool,
    /// The state store, when the states are not kept in memory (`CheckOptions::store`). `states` then
    /// holds the placeholder `empty` for every state, as in `idmode`: a new state goes to the store as
    /// bytes, and is read back to be expanded (`Stored::next`) or looked at (`state_at`). Nothing may
    /// keep every state alive then, so the search runs on values, values are not interned, and the
    /// step cache, whose keys are ids of interned values, is off.
    pub(crate) ext: Option<Box<crate::store::Stored>>,
    /// A state is not kept once it has been expanded (`search` decides). A safety check reads such a
    /// state again only to print a counterexample, and `rebuild_trace` gets it back by taking the steps
    /// of the trace again. `state_at` gives the placeholder `empty` for a state that was released.
    pub(crate) lean: bool,
    /// Optional exploration caps and invariant-bypass mode (used by `everystate audit`).
    max_states: Option<usize>,
    max_depth: Option<u32>,
    ignore_invariants: bool,
    /// Collect all safety/deadlock/action-property violations without stopping early (`everystate explain`).
    collect: Option<Box<CollectedViolations>>,
    /// The search on ids: one per action property, None for one that is evaluated on every step.
    step_memo: std::cell::RefCell<Vec<Option<crate::stepmemo::StepMemo>>>,
    /// The search on ids: for every invariant its conjuncts (`stepmemo::conjuncts`), None for one that
    /// is evaluated on every new state; and whether the invariant has to be evaluated on the state
    /// last asked about (`invariants_known`).
    inv_memo: std::cell::RefCell<Vec<Vec<Option<crate::stepmemo::StepMemo>>>>,
    inv_need: std::cell::RefCell<Vec<bool>>,
    /// `lean`: the fingerprint of every state, by which `rebuild_trace` knows a state again. (The
    /// fingerprint set then holds no ids: see `FpSet`.)
    pub(crate) fp_of: Vec<u64>,
    /// A model that uses `Trace`: every state the search has numbered, with its parent, where the
    /// evaluator can read them (`Evaluator::trace`). Such a model keeps its states and is searched by
    /// one worker, on values: `Trace` may be asked for in any state, and its value is the order of
    /// the search.
    tlog: Option<Rc<TraceLog>>,
    /// Dynamic state/variable/constraint tracker populated when `CheckOptions::analyze` is true.
    pub analyze_tracker: Option<crate::analyze::AnalyzeTracker>,
}

pub const NO_PARENT: u32 = u32::MAX;

/// Everything of a model but its actions that is evaluated on the states of the search.
fn preds_of(m: &Model) -> Vec<&Pred> {
    m.inits.iter().chain(&m.invariants).chain(&m.implied_inits).chain(&m.implied_actions).chain(&m.constraints).chain(&m.action_constraints).chain(&m.fairness).chain(&m.live_props).chain(&m.view).collect()
}

/// The state store could not take a state: the search stops with what the provider said.
#[cold]
fn store_failed(e: String) -> R<()> {
    Err(Box::new(Fail::Check { status: "error", message: format!("The state store failed: {}", e) }))
}

impl<'a> Checker<'a> {
    pub fn new(model: &'a Model, mut opts: CheckOptions) -> Checker<'a> {
        let cover = opts.coverage.then(|| Box::new(Tally { generated: vec![0; model.actions.len()], found_again: vec![0; model.actions.len()], ..Default::default() }));
        let ev = model.ev;
        let ext = opts.store.take().map(|p| Box::new(crate::store::Stored::new(p, model.vars.len())));
        let opts_record = opts.record_graph;
        let analyze = opts.analyze;
        crate::hashcons::reset();
        ev.stats.active.set(true);
        ev.stats.check_deadlock.set(opts.check_deadlock);
        {
            // TLCGet("spec"): the structure of TLC's record, without coverage statistics (built on demand)
            type Item = (String, Loc, String);
            let root = model.root_name.clone();
            let preds = |ps: &[Pred]| -> Vec<Item> { ps.iter().map(|p| (p.name.clone(), p.e.loc, p.e.module_str().unwrap_or_else(|| root.clone()))).collect() };
            let cats: Vec<Vec<Item>> = vec![
                preds(&model.inits),
                model.actions.iter().map(|a| (a.name.clone(), a.loc, a.module.clone())).collect(),
                preds(&model.invariants),
                preds(&model.implied_inits),
                preds(&model.implied_actions),
                preds(&model.live_props),
                preds(&model.fairness),
                preds(&model.constraints),
                preds(&model.action_constraints),
                model.vars.iter().map(|v| (v.name.to_string(), [0; 4], v.module.to_string())).collect(),
            ];
            *ev.spec_info.borrow_mut() = Some(Box::new(move || {
                use crate::stdlib::js_names;
                let mut sets = vec![];
                for c in &cats {
                    let mut items = vec![];
                    for (nm, loc, module) in c {
                        let inner = make_record(
                            &js_names(&["beginLine", "beginColumn", "endLine", "endColumn", "module"]),
                            vec![Value::Int(loc[0] as i64), Value::Int(loc[1] as i64), Value::Int(loc[2] as i64), Value::Int(loc[3] as i64), Value::Str(str_id(module))],
                        );
                        items.push(make_record(&js_names(&["name", "location"]), vec![Value::Str(str_id(nm)), inner]));
                    }
                    sets.push(mk_set(items)?);
                }
                Ok(make_record(&js_names(&["inits", "actions", "invariants", "impliedinits", "impliedactions", "impliedtemporals", "temporals", "constraints", "actionconstraints", "variables"]), sets))
            }));
        }
        Checker {
            model,
            ev,
            opts,
            states: vec![],
            parent: vec![],
            level_first: vec![],
            act: vec![],
            steps: Steps::default(),
            inits: vec![],
            fps: FpSet::new(),
            generated: 0,
            init_generated: 0,
            init_distinct: 0,
            cover,
            head: 0,
            depth: 0,
            nvars: model.vars.len(),
            perm_memo: Default::default(),
            perms: model.symmetry.as_ref().map_or(vec![], |sym| {
                sym.iter()
                    .map(|p| {
                        let n = p.keys().map(|k| k.0 as usize + 1).max().unwrap_or(0);
                        let mut t: Vec<u32> = (0..n as u32).collect();
                        for (a, b) in p {
                            t[a.0 as usize] = b.0;
                        }
                        t
                    })
                    .collect()
            }),
            outdeg: vec![],
            cur_level: 0,
            empty: StateData::blank(0),
            plans: if !analyze && crate::compile::enabled() { Some(crate::compile::compile(model, ext.is_none())) } else { None },
            act_now: Cell::new(0),
            flat: !analyze && !opts_record && model.constraints.is_empty() && model.action_constraints.is_empty() && model.view.is_none() && model.symmetry.is_none(),
            idmode: false,
            store: IdStore { nv: model.vars.len(), ..Default::default() },
            rows: false,
            ext,
            lean: false,
            max_states: None,
            max_depth: None,
            ignore_invariants: false,
            collect: None,
            step_memo: Default::default(),
            inv_memo: Default::default(),
            inv_need: Default::default(),
            fp_of: vec![],
            tlog: {
                let preds = preds_of(model);
                (preds.iter().any(|p| crate::compile::reads_trace(p.e, &p.ctx)) || model.actions.iter().any(|a| crate::compile::reads_trace(a.e, &a.ctx))).then(Default::default)
            },
            analyze_tracker: if analyze { Some(crate::analyze::AnalyzeTracker::new(model.vars.len())) } else { None },
            level_end: usize::MAX,
            last_progress: 0.0,
            t_start: 0.0,
            live: None,
            live_next: usize::MAX,
            onfly: None,
            onfly_lost: None,
            live_levels: false,
            bits: None,
            live_hit: None,
            #[cfg(not(target_arch = "wasm32"))]
            par: None,
        }
    }

    /// Caps BFS exploration for bounded graph construction (`everystate audit`).
    pub fn set_limits(&mut self, max_states: Option<usize>, max_depth: Option<u32>) {
        self.max_states = max_states;
        self.max_depth = max_depth;
    }
    /// Skips invariant checking during BFS so a full graph can still be inspected (`everystate audit -noinvariants`).
    pub fn skip_invariants(&mut self) {
        self.ignore_invariants = true;
    }
    /// Collects all violations across the bounded graph without stopping at the first one,
    /// and skips expanding invariant-violating states (`everystate explain`).
    pub fn collect_violations(&mut self) {
        self.collect = Some(Box::default());
    }
    /// Violations collected during BFS when `collect_violations()` was enabled.
    pub fn collected_violations(&self) -> Option<&CollectedViolations> {
        self.collect.as_deref()
    }
    /// Disables compiled plans (forces tree-walker evaluation, used for AST mutation checks).
    pub fn disable_plans(&mut self) {
        self.plans = None;
    }
    /// Keeps concrete successor states on recorded graph steps (for `VIEW`/`SYMMETRY` witness synthesis).
    pub fn keep_real_steps(&mut self) {
        self.steps.keep_real(self.nvars);
    }
    /// Returns the concrete successor state recorded for step index `j`, if `keep_real_steps` was enabled.
    pub fn real_step(&self, j: usize) -> Option<StateRef> {
        self.steps.real(j)
    }
    /// Looks up the graph state id matching `s` (under the checker's VIEW / SYMMETRY fingerprint).
    pub fn state_id_of(&self, s: &StateRef) -> R<Option<u32>> {
        let fp = self.fingerprint(s)?;
        Ok(self.fps.get(fp))
    }
    /// Whether exploration stopped with unexpanded states still on the queue.
    pub fn truncated(&self) -> bool {
        self.head < self.states.len()
    }
    /// Evaluates a custom action slice using the tree-walker (without recompiling plans).
    pub fn successors_for_actions(&self, s: &StateRef, actions: &[Action], out: &mut Vec<StateRef>, out_act: &mut Vec<u32>) -> R<()> {
        let ev = self.ev;
        let n = self.nvars;
        let mut nxt = StateData::blank(n);
        for (ai, a) in actions.iter().enumerate() {
            if Rc::strong_count(&nxt) > 2 {
                nxt = StateData::blank(n);
            }
            ev.set_state(s, Some(&nxt));
            ev.init_mode.set(false);
            ev.prime_depth.set(0);
            ev.call_depth.set(0);
            ev.n_assigned.set(0);
            let nxt_ref = &nxt;
            let mut found = || {
                if !nxt_ref.all_defined(n) {
                    let missing = self.missing(nxt_ref);
                    return Err(Box::new(Fail::Check {
                        status: "incomplete",
                        message: format!(
                            "Successor state is not completely specified by action {}. Missing: {}.",
                            a.name,
                            missing.join(", ")
                        ),
                    }));
                }
                let mut vals = Vec::with_capacity(n);
                nxt_ref.with(|v| vals.extend_from_slice(&v[..n]));
                out.push(StateData::new(vals));
                out_act.push(ai as u32);
                Ok(())
            };
            ev.enumerate(a.e, &a.ctx, &mut found)?;
        }
        Ok(())
    }
    /// State `i`. The states found by the parallel search are kept serialized and rebuilt on demand.
    pub fn state_at(&self, i: usize) -> StateRef {
        if self.idmode {
            return if i < self.store.gone { self.empty.clone() } else { self.store.state(i) };
        }
        if let Some(st) = &self.ext {
            return st.get(i).unwrap_or_else(|e| crate::store::fatal(&e));
        }
        if i < self.store.count() {
            // (`rows`: a state of the recorded graph)
            return self.store.state(i);
        }
        let s = &self.states[i];
        #[cfg(not(target_arch = "wasm32"))]
        if Rc::ptr_eq(s, &self.empty) {
            if let Some(t) = self.par.as_ref().and_then(|p| p.load(i, self.nvars)) {
                return t;
            }
        }
        s.clone()
    }

    /// `state_at(i)` in `st`, a state that nothing but the evaluator still holds, when state `i` is kept as
    /// a row of the recorded graph: no state is allocated. False when it is not (`st` is as it was).
    pub(crate) fn state_into(&self, i: usize, st: &StateData) -> bool {
        if self.idmode || self.ext.is_some() || i >= self.store.count() {
            return false;
        }
        self.store.refill(i, st);
        true
    }

    pub(crate) fn sync_stats(&self) {
        let st = &self.ev.stats;
        st.level.set(self.cur_level as i64);
        st.distinct.set(self.states.len() as i64);
        st.generated.set(self.generated as i64);
        st.queue.set(self.states.len() as i64 - self.head as i64);
        st.diameter.set(self.depth as i64);
    }
    pub(crate) fn set_level(&mut self, l: u32) {
        self.cur_level = l;
        self.ev.stats.level.set(l as i64);
    }
    /// The model uses `Trace` (see `tlog`).
    #[cfg_attr(target_arch = "wasm32", allow(dead_code))]
    pub(crate) fn reads_trace(&self) -> bool {
        self.tlog.is_some()
    }
    /// A new state has its number: `Trace` may be asked for in it.
    #[inline]
    fn log_state(&self, parent: u32, s: &StateRef) {
        if let Some(log) = &self.tlog {
            log.push(parent, s);
        }
    }
    /// What is evaluated next is evaluated in `s`, which is state `id`, or in a successor of it:
    /// `Trace` is the behaviour by which the search reached state `id`.
    #[inline]
    pub(crate) fn trace_here(&self, id: usize, s: &StateRef) {
        if let Some(log) = &self.tlog {
            self.ev.trace_at.replace(TraceAt::At { log: log.clone(), id: id as u32, here: s.clone() });
        }
    }

    /// `permute` with a memo: the same variable values (a set of messages, say) recur in many states, and
    /// permuting and re-sorting them once per permutation is what symmetry reduction costs.
    fn permute_memo(&self, v: &Value, p: &[u32], pi: u32) -> R<Option<Value>> {
        if !matches!(v, Value::Tuple(_) | Value::Record(_) | Value::Fcn(_) | Value::Set(_)) {
            return permute(v, p);
        }
        let mut h = Hasher::new();
        h.value(v)?;
        let key = (h.finish(), pi);
        if let Some((orig, img)) = self.perm_memo.borrow().get(&key) {
            // the hash only finds the entry; equality decides
            if matches!(val_eq(orig, v), Ok(true)) {
                return Ok(img.clone());
            }
        }
        let img = permute(v, p)?;
        let mut memo = self.perm_memo.borrow_mut();
        // bounded: the images are extra copies of state values
        if memo.len() >= 1 << 17 {
            memo.clear();
        }
        memo.insert(key, (v.clone(), img.clone()));
        Ok(img)
    }

    /// The values that identify a state: the VIEW value, or all variables, of the symmetry-canonical state.
    pub fn fingerprint_input(&self, s: &StateRef) -> R<Vec<Value>> {
        let m = self.model;
        let mut canon: Option<Vec<Value>> = None;
        if m.symmetry.is_some() {
            let base = s.snapshot(self.nvars);
            // Variables are compared cheapest first (by shallow size, which no permutation changes, so the
            // order is the same for every state of an orbit): most permutations are decided on a small
            // function and the big sets are never permuted. With a VIEW the declared order is kept.
            let mut order: Vec<usize> = (0..base.len()).collect();
            if m.view.is_none() {
                let weight = |v: &Value| -> usize {
                    match v {
                        Value::Tuple(t) => t.len(),
                        Value::Record(r) => r.vals.len(),
                        Value::Fcn(f) => f.dom.len(),
                        Value::Set(s) => match &s.k {
                            SetK::Enum(e) => e.len(),
                            _ => usize::MAX,
                        },
                        _ => 0,
                    }
                };
                order.sort_by_key(|&i| weight(&base[i]));
            }
            let mut u: Vec<Value> = Vec::new();
            for (pi, p) in self.perms.iter().enumerate() {
                // Lexicographic comparison with the best candidate so far, variable by variable: most
                // permutations lose early and the rest of the state is never permuted.
                u.clear();
                u.extend(base.iter().cloned());
                let mut wins = false;
                let mut lost = false;
                for &i in &order {
                    if let Some(x) = self.permute_memo(&base[i], p, pi as u32)? {
                        u[i] = x;
                    }
                    if !wins {
                        match compare(&u[i], &canon.as_ref().unwrap_or(&base)[i])? {
                            Ordering::Greater => {
                                lost = true;
                                break;
                            }
                            Ordering::Less => wins = true,
                            Ordering::Equal => {}
                        }
                    }
                }
                if wins && !lost {
                    canon = Some(std::mem::take(&mut u));
                }
            }
        }
        if let Some(view) = &m.view {
            let t = match canon {
                Some(c) => StateData::new(c),
                None => s.clone(),
            };
            self.ev.set_state(&t, None);
            self.ev.init_mode.set(false);
            return Ok(vec![self.ev.eval(view.e, &view.ctx)?]);
        }
        Ok(match canon {
            Some(c) => c,
            None => s.snapshot(self.nvars),
        })
    }

    pub fn fingerprint(&self, s: &StateRef) -> R<u64> {
        let sum = if self.model.symmetry.is_none() && self.model.view.is_none() { s.with(|vals| fp_sum(&vals[..self.nvars]))? } else { fp_sum(&self.fingerprint_input(s)?)? };
        Ok(fp_finish(sum))
    }

    /// Successors can be kept as rows and looked up before a state is built for them (see `flat`).
    /// (With action properties every step is still looked at, also one to a known state:
    /// `step_holds_ids` on rows of ids, `step_holds` on rows of values.)
    pub(crate) fn is_flat(&self) -> bool {
        self.flat
    }
    /// EVERYSTATE_EVAL_STATS: what the compiled evaluator and the step cache of this checker did.
    #[cfg_attr(target_arch = "wasm32", allow(dead_code))]
    pub(crate) fn eval_report(&self) -> Option<String> {
        self.plans.as_ref().filter(|_| std::env::var_os("EVERYSTATE_EVAL_STATS").is_some()).map(|p| {
            let mut out = p.report();
            for (p, m) in self.model.implied_actions.iter().zip(self.step_memo.borrow().iter()) {
                out += &format!("action property {}: {}\n", p.name, m.as_ref().map_or("evaluated on every step".into(), |m| m.report()));
            }
            for (p, parts) in self.model.invariants.iter().zip(self.inv_memo.borrow().iter()) {
                for (k, m) in parts.iter().enumerate() {
                    out += &format!("invariant {}, conjunct {}: {}\n", p.name, k + 1, m.as_ref().map_or("evaluated on every new state".into(), |m| m.report_state()));
                }
            }
            out
        })
    }
    /// Temporal properties are checked during the search: a periodic liveness check is due at some
    /// state, or safety-shaped properties are checked as each state is expanded. The parallel search
    /// then merges a level one state at a time, in state order, with the checks between them.
    #[cfg_attr(target_arch = "wasm32", allow(dead_code))]
    pub(crate) fn checks_during_search(&self) -> bool {
        self.live_next != usize::MAX || self.onfly.is_some()
    }
    /// See `Plans::verdicts` and `Plans::adopt`.
    #[cfg_attr(target_arch = "wasm32", allow(dead_code))]
    pub(crate) fn verdicts(&self) -> Vec<crate::compile::Verdict> {
        self.plans.as_ref().map(|p| p.verdicts()).unwrap_or_default()
    }
    #[cfg_attr(target_arch = "wasm32", allow(dead_code))]
    pub(crate) fn adopt(&self, vs: &[crate::compile::Verdict]) {
        if let Some(p) = &self.plans {
            p.adopt(vs);
        }
    }
    /// See `Plans::spare`.
    #[cfg_attr(target_arch = "wasm32", allow(dead_code))]
    pub(crate) fn spare(&self, on: bool) {
        if let Some(p) = &self.plans {
            p.spare(on);
        }
    }
    /// The step cache is on: successors can be found as rows of ids (`successors_ids`).
    #[cfg_attr(target_arch = "wasm32", allow(dead_code))]
    pub(crate) fn caching(&self) -> bool {
        self.plans.as_ref().is_some_and(|p| p.caching())
    }
    /// The terms of `s`, for `row_fingerprint`. (The state was fingerprinted when it was found: the words
    /// of its values are cached.)
    pub(crate) fn parent_terms(&self, s: &StateRef, pt: &mut ParentTerms) -> R<()> {
        let nv = self.nvars;
        pt.term.resize(nv, 0);
        pt.word.resize(nv, 0);
        pt.sum = 0;
        s.with(|pv| {
            for k in 0..nv {
                pt.word[k] = value_word(&pv[k])?;
                pt.term[k] = var_term(k, pt.word[k]);
                pt.sum = pt.sum.wrapping_add(pt.term[k]);
            }
            Ok(())
        })
    }
    /// `parent_terms` of the state whose variables have the ids `cur` (all interned).
    #[cfg_attr(target_arch = "wasm32", allow(dead_code))]
    pub(crate) fn id_terms(&self, cur: &[crate::hashcons::Id], pt: &mut ParentTerms) -> R<()> {
        let nv = self.nvars;
        pt.term.resize(nv, 0);
        pt.word.resize(nv, 0);
        pt.sum = 0;
        let ids = crate::hashcons::Local::get();
        for k in 0..nv {
            debug_assert!(cur[k] < crate::hashcons::NOT_INTERNED);
            pt.word[k] = ids.word(cur[k]);
            pt.term[k] = var_term(k, pt.word[k]);
            pt.sum = pt.sum.wrapping_add(pt.term[k]);
        }
        Ok(())
    }
    /// The row of a successor that `successors_ids` noted as a recipe (see `compile::cached_rows`), into
    /// `row`; false when its changes do not apply after all.
    pub(crate) fn build_recipe(&self, r: &crate::stepcache::Recipe, cur: &[crate::hashcons::Id], row: &mut Vec<crate::hashcons::Id>) -> bool {
        self.plans.as_ref().is_some_and(|p| p.build_recipe(self.ev, r, cur, self.nvars, row))
    }
    /// The fingerprint of a successor of `s` given as a row of variables (no VIEW, no SYMMETRY): the
    /// fingerprint of `s` with the terms of the changed variables replaced. Equal to `fingerprint` of the
    /// state with these variables.
    #[inline]
    pub(crate) fn row_fingerprint(&self, s: &StateRef, pt: &ParentTerms, row: &[Value]) -> R<u64> {
        s.with(|pv| {
            let mut sum = pt.sum;
            for k in 0..self.nvars {
                if !same_value(&row[k], &pv[k]) {
                    sum = sum.wrapping_sub(pt.term[k]).wrapping_add(var_term(k, value_word(&row[k])?));
                }
            }
            Ok(fp_finish(sum))
        })
    }

    /// The fingerprints of the successor rows of `s` (whose ids are `cur`), as `row_fingerprint` computes
    /// them from values: a changed variable is one whose id differs. None where a value has no word (the
    /// error is reported when the successor is fingerprinted from its values).
    pub(crate) fn id_fingerprints(&self, s: &StateRef, cur: &[crate::hashcons::Id], pt: &ParentTerms, rows: &crate::stepcache::Rows, out: &mut Vec<Option<u64>>) {
        use crate::hashcons::NOT_INTERNED;
        let nv = self.nvars;
        out.clear();
        crate::hashcons::with_words(|ids| {
            s.with(|pv| {
                for ri in 0..rows.len() {
                    if rows.meta.found[ri].fp != 0 {
                        out.push(Some(rows.meta.found[ri].fp));
                        continue;
                    }
                    let row = rows.row(ri, nv).expect("a successor without a fingerprint has a row");
                    let mut sum = pt.sum;
                    let mut ok = true;
                    for k in 0..nv {
                        let x = row[k];
                        if x == cur[k] && x < NOT_INTERNED {
                            continue;
                        }
                        let w = if x < NOT_INTERNED {
                            ids.word(x)
                        } else {
                            let v = &rows.opaque[(x - NOT_INTERNED) as usize];
                            if same_value(v, &pv[k]) {
                                continue;
                            }
                            match value_word(v) {
                                Ok(w) => w,
                                Err(_) => {
                                    ok = false;
                                    break;
                                }
                            }
                        };
                        sum = sum.wrapping_sub(pt.term[k]).wrapping_add(var_term(k, w));
                    }
                    out.push(if ok { Some(fp_finish(sum)) } else { None });
                }
            })
        });
    }

    pub fn result(&self, status: &'static str) -> CheckResult {
        CheckResult {
            status,
            name: None,
            violated: vec![],
            message: None,
            trace: None,
            loop_to: None,
            loop_action: None,
            live_branches: 0,
            finite: false,
            also: None,
            call_stack: None,
            code: None,
            exit: None,
            exception: None,
            redo: None,
            generated: self.generated,
            distinct: self.states.len() as u64,
            queue: (self.states.len() - self.head.min(self.states.len())) as u64,
            depth: self.depth,
            init_generated: self.init_generated,
            init_distinct: self.init_distinct,
            print_summary: true,
            outdegree: self.outdegree(),
        }
    }
    pub fn error(&self, message: String, trace: Option<Vec<TraceStep>>) -> CheckResult {
        let mut r = self.result("error");
        r.message = Some(message);
        r.trace = trace;
        r
    }
    /// The result for an evaluation that failed while state `sid` was expanded: in an action, a
    /// constraint or the VIEW (ModelChecker.doNextFailed). `named`: the message, its code and its exit
    /// status when TLC says what it was evaluating (an invariant, an action property).
    ///
    /// TLC's exit status is that of the last error code it has, and it expands the state once more
    /// to find the expressions that failed (`second_pass`), which usually ends with another code:
    ///   - a stack overflow is reported as it is, without a second pass (255);
    ///   - an exception of the second pass that is the error of a module's operator has that error's
    ///     code: 14 for an Assert that fails, 255 for every other one;
    ///   - any other exception of the second pass is "the nested expressions" (75);
    ///   - a second pass that meets no error leaves the code of the first report: that of `named`,
    ///     and without it 14 for an Assert and 255 for anything else.
    fn failed(&self, e: &Fail, named: Option<(String, u32, i32)>, trace: Vec<TraceStep>, sid: usize) -> CheckResult {
        let kind = match e {
            Fail::Tla(t) => t.kind,
            _ => "",
        };
        if kind == "stack" || kind == "deep" {
            // (TLC's worker does not know which successor it was looking at)
            let mut r = self.error(self.describe_err(e, true), Some(self.trace_to(sid)));
            r.exit = Some(255);
            return r;
        }
        if !matches!(e, Fail::Tla(_)) {
            return self.error(self.describe_err(e, true), Some(trace));
        }
        let mut r = match named {
            Some((text, code, quiet)) => {
                let mut r = self.error(text, Some(trace));
                r.code = Some(code);
                r.redo = Some((sid, quiet));
                r
            }
            None => {
                let mut r = self.error(self.describe_err(e, true), Some(trace));
                r.redo = Some((sid, Self::first_exit(e)));
                r
            }
        };
        if r.code.is_none() && (kind == "module" || kind == "assert") {
            // (TLC prints the error of a module's operator as it is, under the error's own code)
            r.code = Some(if kind == "assert" { 2132 } else { 1000 });
        }
        r.exception = exception_of(e);
        r
    }
    /// The result for a predicate of a temporal formula that cannot be evaluated: TLC evaluates it when
    /// it has expanded state `s` (Worker.doNextCheckLiveness) or found the initial state `s` (`init`),
    /// and stops there, with the states it has by then. Without `s` it is not known where.
    /// `again`: the states were not kept (`bits`). The states found again so far, and how many states
    /// the steps of the states up to `s` lead to.
    pub(crate) fn live_failed(&self, e: &Fail, init: bool, s: Option<usize>, mut again: Option<(&mut std::collections::HashMap<u32, StateRef>, usize)>) -> CheckResult {
        let Some(s) = s else {
            let mut r = self.error(self.describe_err(e, true), None);
            r.exit = Some(Self::first_exit(e));
            return r;
        };
        let reached = again.as_ref().map(|a| a.1);
        let lost = reached.is_some();
        let mut state = |i: usize| -> R<StateRef> {
            match &mut again {
                Some((memo, _)) => self.state_again(i, memo),
                None => Ok(self.state_at(i)),
            }
        };
        let rebuilt = |e: Box<Fail>| self.error(format!("The counterexample could not be rebuilt.\n{}", self.describe_err(&e, false)), None);
        if init {
            // (TLC goes through the initial states once more, and has them all in the end)
            let first = match state(s) {
                Ok(first) => first,
                Err(e) => return rebuilt(e),
            };
            let mut r = self.error(self.describe_err(e, true), Some(vec![TraceStep { state: first, action: None, id: -1 }]));
            r.exit = Some(255);
            r.generated = self.init_generated;
            r.distinct = self.init_distinct;
            r.queue = self.init_distinct;
            r.depth = 1;
            return r;
        }
        let mut trace = self.trace_to(s);
        for t in trace.iter_mut().filter(|t| Rc::ptr_eq(&t.state, &self.empty)) {
            match state(t.id as usize) {
                Ok(found) => t.state = found,
                Err(e) => return rebuilt(e),
            }
        }
        let mut r = self.error(self.describe_err(e, true), Some(trace));
        if matches!(e, Fail::Tla(t) if t.kind == "module" || t.kind == "assert") {
            r.code = Some(if Self::first_exit(e) == 14 { 2132 } else { 1000 });
        }
        r.exit = Some(Self::first_exit(e));
        // the states found when `s` had been expanded: those its steps and the steps before lead to
        let m = self.model;
        let (mut generated, mut distinct) = (self.init_generated, self.init_distinct as usize);
        if lost {
            distinct = distinct.max(reached.unwrap_or(0));
        } else {
            for i in 0..=s {
                let to = &self.steps.to(i);
                generated += to.len() as u64;
                distinct = to.iter().fold(distinct, |d, &t| d.max(t as usize + 1));
            }
        }
        let constrained = !m.constraints.is_empty() || !m.action_constraints.is_empty();
        if constrained || lost {
            let _pause = crate::analyze::ProbePause::pause(self.ev);
            // (a step out of the model is not recorded, and counts as a state generated; without the
            // states the steps are not recorded either, and are taken again to be counted)
            let (mut succs, mut acts) = (vec![], vec![]);
            let mut all = self.init_generated;
            for i in 0..=s {
                succs.clear();
                acts.clear();
                let from = match state(i) {
                    Ok(from) => from,
                    Err(e) => return rebuilt(e),
                };
                if self.successors(&from, &mut succs, &mut acts).is_err() {
                    all = generated;
                    break;
                }
                let extra = self.ev.extra_generated.replace(0);
                all += succs.len() as u64 + if constrained { extra } else { 0 };
            }
            generated = all;
        }
        r.generated = generated;
        r.distinct = distinct as u64;
        r.queue = (distinct - (s + 1).min(distinct)) as u64;
        r.depth = self.level_of(distinct.max(1) - 1);
        r
    }
    /// The exit status of an evaluation error that TLC reports as it is: the Assert of the TLC module
    /// has an exit status of its own.
    pub(crate) fn first_exit(e: &Fail) -> i32 {
        if matches!(e, Fail::Tla(t) if t.kind == "assert") { 14 } else { 255 }
    }
    /// The exit status when TLC's second pass ends with this error (`failed`).
    fn thrown_exit(e: &Fail) -> i32 {
        match e {
            Fail::Tla(t) if t.kind == "assert" => 14,
            Fail::Tla(t) if t.kind == "module" => 255,
            _ => 75,
        }
    }
    /// TLC's second pass over the step of an evaluation error (ModelChecker.modelCheckImpl: `doNext`
    /// with a CallStackTool, which records the expressions being evaluated). It takes the successors
    /// of state `sid` again, one action after the other, and does with each what the search does, but
    /// reports nothing: it ends at a violation, and at the first evaluation that fails. What it does
    /// shows all the same. A successor the search had not come to is in TLC's set of fingerprints after
    /// it, and in the queue when nothing was wrong with it; and the exit status is that of the
    /// exception that ended the pass, if one did (`failed`).
    ///
    /// True when it was an action that failed, before the state had any successor: TLC's worker then
    /// takes the state for a deadlock too, which matters to `-coverage` only (`run`).
    fn second_pass(&mut self, r: &mut CheckResult, sid: usize, quiet: i32) -> bool {
        let _pause = crate::analyze::ProbePause::pause(self.ev);
        let s = self.state_at(sid);
        let lvl = self.level_of(sid);
        self.set_level(lvl);
        let (mut succs, mut acts) = (vec![], vec![]);
        let found = self.successors(&s, &mut succs, &mut acts);
        self.ev.extra_generated.set(0);
        // (TLC computes all successors by one action before it looks at any: of an action that cannot
        // be evaluated it has none, and of one that leaves a variable undefined all up to that state)
        let whole = match &found {
            Err(e) if !matches!(**e, Fail::Check { .. }) => acts.iter().take_while(|&&a| a < self.act_now.get()).count(),
            _ => acts.len(),
        };
        let mut new: std::collections::HashSet<u64> = Default::default();
        let mut pass: R<bool> = Ok(true);
        let mut looked = 0;
        let mut fresh = vec![];
        for (t, &a) in succs.iter().zip(&acts).take(whole) {
            looked += 1;
            let distinct = r.distinct;
            pass = self.second_look(r, &s, t, lvl, &mut new);
            if r.distinct > distinct {
                fresh.push(a);
            }
            if !matches!(pass, Ok(true)) {
                break;
            }
        }
        if let Some(c) = self.cover.as_deref_mut() {
            c.count(&acts[..looked]);
            for a in fresh {
                c.found_again[a as usize] += 1;
            }
        }
        let stuck = succs.is_empty() && matches!(&found, Err(e) if !matches!(**e, Fail::Check { .. }));
        r.exit = Some(match (pass, found) {
            (Err(e), _) => Self::thrown_exit(&e),
            (Ok(true), Err(e)) if !matches!(*e, Fail::Check { .. }) => Self::thrown_exit(&e),
            _ => quiet,
        });
        stuck
    }

    /// `second_pass`: the successor `t` of `s`. False at a violation, where the pass ends.
    fn second_look(&mut self, r: &mut CheckResult, s: &StateRef, t: &StateRef, lvl: u32, new: &mut std::collections::HashSet<u64>) -> R<bool> {
        let m = self.model;
        self.set_level(lvl + 1);
        let mut in_model = true;
        for c in &m.constraints {
            if !self.eval_pred(c, t, None)? {
                in_model = false;
                break;
            }
        }
        self.set_level(lvl);
        if in_model {
            for c in &m.action_constraints {
                if !self.eval_pred(c, s, Some(t))? {
                    in_model = false;
                    break;
                }
            }
        }
        self.set_level(lvl + 1);
        // (TLC checks the invariants of a state outside the model, too)
        let mut unseen = true;
        if in_model {
            let fp = self.fingerprint(t)?;
            unseen = !self.fps.contains(fp) && new.insert(fp);
            if unseen {
                r.distinct += 1;
            }
        }
        if unseen {
            match self.broken_invariant(t, None) {
                Some((_, Err(e))) => return Err(e),
                Some(_) => return Ok(false),
                None => {}
            }
        }
        self.set_level(lvl);
        for p in &m.implied_actions {
            if !self.eval_pred(p, s, Some(t))? {
                return Ok(false);
            }
        }
        if in_model && unseen {
            r.queue += 1;
        }
        Ok(true)
    }

    /// The lines of TLC's coverage report after a search with `CheckOptions::coverage`: the initial
    /// predicates, then the actions in the order of where they are written, an action of TLC once
    /// (`model::Cover`). TLC reports one action per position and leaves out a later one written at
    /// the same position (another operator of the same INSTANCE statement); so does this.
    pub fn coverage(&self) -> Option<Vec<CoverLine>> {
        let c = self.cover.as_deref()?;
        let m = self.model;
        if m.actions.is_empty() {
            return None;
        }
        let mut generated = c.generated.clone();
        let n = ((self.generated.saturating_sub(c.before)) as usize).min(c.last.len());
        for &a in &c.last[..n] {
            generated[a as usize] += 1;
        }
        let mut found = vec![0u64; m.actions.len()];
        for &a in &self.act {
            if a >= 0 {
                found[a as usize] += 1;
            }
        }
        for (n, more) in found.iter_mut().zip(&c.found_again) {
            *n += more;
        }
        let mut lines: Vec<CoverLine> = vec![];
        for (i, label) in m.init_labels.iter().enumerate() {
            let [states, unsat] = c.init.get(i).map_or([0; 2], |x| x.map(|n| n * (1 + c.init_again.get())));
            lines.push(CoverLine { label: label.label(), init: true, distinct: states, generated: states + unsat });
        }
        // the lines of TLC's report, each with the first of our actions that is counted in it
        let mut of_key: std::collections::HashMap<usize, usize> = Default::default();
        let mut groups: Vec<(usize, u64, u64)> = vec![];
        for (i, a) in m.actions.iter().enumerate() {
            let g = *of_key.entry(a.cover.key).or_insert_with(|| {
                groups.push((i, 0, 0));
                groups.len() - 1
            });
            groups[g].1 += found[i];
            groups[g].2 += generated[i];
        }
        // (TLC compares the modules of two positions by when it first met their names)
        let place = |g: &(usize, u64, u64)| {
            let at = &m.actions[g.0].cover.at;
            (at.0 .0, at.1)
        };
        groups.sort_by_key(|g| (place(g), g.0));
        groups.dedup_by_key(|g| place(g));
        for g in &groups {
            lines.push(CoverLine { label: m.actions[g.0].cover.label(), init: false, distinct: g.1, generated: g.2 });
        }
        Some(lines)
    }

    /// For each action of the model, the action of TLC's that it is, or is a part of (`Cover::held`),
    /// numbered in the order of the model's.
    fn tlc_actions(&self) -> Vec<usize> {
        let mut of_key: std::collections::HashMap<usize, usize> = Default::default();
        let mut n = 0;
        let mut of = vec![];
        for a in &self.model.actions {
            let fresh = !a.cover.held || !of_key.contains_key(&a.cover.key);
            of.push(if fresh { n } else { of_key[&a.cover.key] });
            if fresh {
                of_key.insert(a.cover.key, n);
                n += 1;
            }
        }
        of
    }

    /// `successors` for a state the search has expanded, only to count them (`-coverage`): what the
    /// actions print is not printed again.
    fn successors_again(&self, s: &StateRef, out: &mut Vec<StateRef>, out_act: &mut Vec<u32>) -> R<()> {
        let host = self.ev.host.borrow().clone();
        let host = self.ev.host.replace(Rc::new(crate::host::Quiet(host)));
        let r = self.successors(s, out, out_act);
        self.ev.host.replace(host);
        self.ev.extra_generated.set(0);
        r
    }

    /// `-coverage`: what TLC counts when it generates the states of a behaviour again, to print it or
    /// to hand it to a POSTCONDITION. It enumerates the initial states (`init`: whether it does), and
    /// for each step the successors of the first state by one action after the other, all of them, up
    /// to the action that gives the second state (Tool.getState). It knows the second state by its
    /// fingerprint, and the last one, with `last_known`, by its values.
    fn cover_replay(&mut self, init: bool, steps: &[(StateRef, StateRef)], last_known: bool) {
        let _pause = crate::analyze::ProbePause::pause(self.ev);
        let of = self.tlc_actions();
        let mut more = vec![0u64; of.len()];
        let (mut succs, mut acts) = (vec![], vec![]);
        for (j, (s, t)) in steps.iter().enumerate() {
            succs.clear();
            acts.clear();
            // (an action that cannot be evaluated here could not be in the search either)
            let _ = self.successors_again(s, &mut succs, &mut acts);
            let known = last_known && j + 1 == steps.len();
            let fp = self.fingerprint(t).ok();
            let is = |u: &StateRef| match known {
                true => (0..self.nvars).all(|k| matches!(val_eq(&u.get(k), &t.get(k)), Ok(true))),
                false => fp.is_some() && self.fingerprint(u).ok() == fp,
            };
            let upto = succs.iter().zip(&acts).filter(|(u, _)| is(u)).map(|(_, &a)| of[a as usize]).min();
            for &a in &acts {
                if upto.is_none_or(|g| of[a as usize] <= g) {
                    more[a as usize] += 1;
                }
            }
        }
        if let Some(c) = self.cover.as_deref_mut() {
            c.settle(self.generated);
            c.before = self.generated;
            c.init_again.set(c.init_again.get() + init as u64);
            for (n, m) in c.generated.iter_mut().zip(more) {
                *n += m;
            }
        }
    }

    /// `-coverage`: TLC's counts for the behaviour of the violation `r` (`cover_replay`).
    ///  - A step that violates an invariant or an action property, and a deadlock: the behaviour is
    ///    generated to be printed (TLCTrace.printTrace: not when it is the step from an initial state,
    ///    which is only looked up, or an initial state alone), and once more for the postconditions
    ///    (Worker.doPostCondition), whether there are any or not.
    ///  - A temporal counterexample: once, with the step that closes the loop (LiveWorker.printTrace).
    ///  - A successor with a variable left undefined: TLC has counted it for its action. It generates
    ///    the behaviour once, to print it, and that state as the last one: all successors of the
    ///    actions before, and those of its action. (Of that action only the ones up to it are counted
    ///    here, and no part of the same action of TLC's that comes later in the model.)
    ///
    /// An evaluation error has its own way (`second_pass`).
    pub(crate) fn cover_behaviour(&mut self, r: &CheckResult) {
        let (true, Some(tr)) = (self.cover.is_some(), &r.trace) else { return };
        let mut steps: Vec<(StateRef, StateRef)> = tr.windows(2).map(|w| (w[0].state.clone(), w[1].state.clone())).collect();
        match r.status {
            "invariant" | "action-property" if !steps.is_empty() => {
                self.cover_replay(steps.len() > 1, &steps, true);
                self.cover_replay(true, &steps, true);
            }
            "deadlock" => {
                if !steps.is_empty() {
                    self.cover_replay(true, &steps, false);
                }
                self.cover_replay(true, &steps, false);
            }
            "incomplete" => {
                let Some(s) = tr.last().map(|x| x.state.clone()) else { return };
                if !steps.is_empty() {
                    self.cover_replay(true, &steps, false);
                }
                let (mut succs, mut acts) = (vec![], vec![]);
                if self.successors_again(&s, &mut succs, &mut acts).is_err() {
                    // (the one in the search, and the one generated again)
                    acts.extend([self.act_now.get(); 2]);
                }
                if let Some(c) = self.cover.as_deref_mut() {
                    c.count(&acts);
                }
            }
            "liveness" => {
                if let Some(to) = r.loop_to.filter(|&to| to >= 0 && (to as usize) + 1 < tr.len()) {
                    steps.push((tr[tr.len() - 1].state.clone(), tr[to as usize].state.clone()));
                }
                self.cover_replay(true, &steps, false);
            }
            _ => {}
        }
    }

    fn outdegree(&self) -> Option<Outdegree> {
        // (`outdeg[d]`: how many states have `d` new successors; the figures are those of the sorted list)
        let n: u64 = self.outdeg.iter().sum();
        if n == 0 {
            return None;
        }
        let sum: u64 = self.outdeg.iter().enumerate().map(|(d, c)| d as u64 * c).sum();
        let avg = (sum as f64 / n as f64 + 0.5).floor() as u32;
        let p = ((n as f64 * 0.95).ceil() as u64).saturating_sub(1).min(n - 1);
        let (mut seen, mut p95) = (0u64, 0u32);
        for (d, c) in self.outdeg.iter().enumerate() {
            seen += c;
            if seen > p {
                p95 = d as u32;
                break;
            }
        }
        let min = self.outdeg.iter().position(|c| *c > 0).unwrap_or(0) as u32;
        Some(Outdegree { min, avg, p95, max: self.outdeg.len() as u32 - 1 })
    }
    /// A state has been expanded and has `d` new successors.
    #[inline]
    pub(crate) fn note_outdeg(&mut self, d: u32) {
        if self.outdeg.len() <= d as usize {
            self.outdeg.resize(d as usize + 1, 0);
        }
        self.outdeg[d as usize] += 1;
    }
    /// The state just appended is of level `lvl` (only the first state of a level is noted) and has
    /// fingerprint `fp`.
    #[inline]
    pub(crate) fn note_state(&mut self, lvl: u32, fp: u64) {
        debug_assert!(lvl as usize <= self.level_first.len() + 1);
        if lvl as usize > self.level_first.len() {
            self.level_first.push(self.states.len() as u32 - 1);
        }
        if self.lean {
            self.fp_of.push(fp);
        }
    }
    /// The id the fingerprint set is given for the state about to be appended: none when nothing
    /// will ask the set for it.
    #[inline]
    pub(crate) fn set_id(&self) -> u32 {
        // (a recorded graph names the state every step leads to)
        if self.lean && !self.opts.record_graph { 0 } else { self.states.len() as u32 }
    }
    /// The level of state `i` (1: an initial state).
    pub fn level_of(&self, i: usize) -> u32 {
        self.level_first.partition_point(|&f| f as usize <= i) as u32
    }

    pub fn trace_to(&self, id: usize) -> Vec<TraceStep> {
        let mut out = vec![];
        let mut i = id as u32;
        loop {
            let a = self.act[i as usize];
            out.push(TraceStep { state: self.state_at(i as usize), action: if a >= 0 { Some(a as usize) } else { None }, id: i as i64 });
            i = self.parent[i as usize];
            if i == NO_PARENT {
                break;
            }
        }
        out.reverse();
        out
    }
    fn trace_plus(&self, sid: usize, t: &StateRef, a: usize, id: i64) -> Vec<TraceStep> {
        let mut tr = self.trace_to(sid);
        tr.push(TraceStep { state: t.clone(), action: Some(a), id });
        tr
    }

    pub fn eval_pred(&self, p: &Pred, s: &StateRef, t: Option<&StateRef>) -> R<bool> {
        self.eval_pred_at(p.e, &p.ctx, s, t)
    }
    pub fn eval_pred_at(&self, e: N, ctx: &C, s: &StateRef, t: Option<&StateRef>) -> R<bool> {
        let ev = self.ev;
        ev.set_state(s, t);
        ev.init_mode.set(false);
        ev.prime_depth.set(0);
        ev.call_depth.set(0);
        ev.n_assigned.set(0);
        if t.is_some() {
            // a predicate on a step between two complete states
            return ev.with_pair(|| ev.eval_bool(e, ctx));
        }
        ev.eval_bool(e, ctx)
    }

    /// Re-run a failing evaluation while recording the chain of nested expressions being evaluated.
    pub fn nested_expressions(&self, p: &Pred, s: &StateRef, t: Option<&StateRef>) -> String {
        let _pause = crate::analyze::ProbePause::pause(self.ev);
        let ev = self.ev;
        ev.trace_stack.borrow_mut().clear();
        ev.set_tracing(true);
        let _ = self.eval_pred(p, s, t);
        ev.set_tracing(false);
        let stack = std::mem::take(&mut *ev.trace_stack.borrow_mut());
        let mut lines: Vec<String> = vec![];
        let mut last: Option<N> = None;
        for n in stack {
            if std::ptr::eq(n, p.e) || last.map_or(false, |l| std::ptr::eq(l, n)) || n.loc[0] == 0 || matches!(n.e, E::Num(_) | E::Str(..)) {
                continue;
            }
            last = Some(n);
            lines.push(format!(
                "{}. Line {}, column {} to line {}, column {} in {}",
                lines.len(),
                n.loc[0],
                n.loc[1],
                n.loc[2],
                n.loc[3],
                n.module_str().unwrap_or_else(|| self.model.root_name.clone())
            ));
        }
        if lines.is_empty() { "    The error call stack is empty.\n".to_string() } else { lines.join("\n") + "\n" }
    }

    pub fn check_assumptions(&self) -> Option<CheckResult> {
        let _pause = crate::analyze::ProbePause::pause(self.ev);
        let ev = self.ev;
        for a in &self.model.root.assumes {
            if a.axiom {
                continue; // TLC does not evaluate AXIOMs
            }
            ev.set_state(&self.empty, None);
            ev.init_mode.set(false);
            // (a list of one item is the list, as in SANY: from its bullet)
            let loc = match a.e.wraps.first() {
                Some(Wrap::Bullet(_, l)) => *l,
                _ => a.e.loc,
            };
            let at = loc_str(&loc, &a.module.to_string());
            if std::env::var_os("EVERYSTATE_DEBUG_ASSUMES").is_some() {
                // debugging aid: report every failing assumption instead of stopping at the first
                if std::env::var("EVERYSTATE_DEBUG_ASSUMES").map_or(false, |v| v == "2") {
                    eprintln!("CHECK {}", at);
                }
                match ev.eval(a.e, &None) {
                    Ok(Value::Bool(true)) => {}
                    Ok(v) => eprintln!("ASSUME {}: {}", at, if matches!(v, Value::Bool(false)) { "FALSE" } else { "not boolean" }),
                    Err(e) => eprintln!("ASSUME {}: {}", at, self.describe_err(&e, false).replace('\n', " | ")),
                }
                continue;
            }
            match ev.eval(a.e, &None) {
                Err(e) => {
                    let mut r = match *e {
                        // (TLC has no report of its own for a stack overflow in an assumption)
                        Fail::Tla(t) if t.kind == "stack" || t.kind == "deep" => {
                            let mut r = self.error(self.describe_err(&Fail::Tla(t), true), None);
                            r.exit = Some(255);
                            r.print_summary = false;
                            return Some(r);
                        }
                        Fail::Tla(t) => self.error(format!("Evaluating assumption {} failed.\n{}", at, t.msg), None),
                        _ => self.error(format!("Evaluating assumption {} failed.", at), None),
                    };
                    r.code = Some(2105);
                    r.print_summary = false;
                    return Some(r);
                }
                Ok(Value::Bool(true)) => {}
                Ok(Value::Bool(false)) => {
                    let mut r = self.result("assumption");
                    r.message = Some(format!("Assumption {} is false.", at));
                    r.print_summary = false;
                    return Some(r);
                }
                Ok(_) => {
                    let mut r = self.error(format!("The assumption {} was not a boolean.", at), None);
                    r.print_summary = false;
                    return Some(r);
                }
            }
        }
        None
    }

    pub fn describe_err(&self, e: &Fail, with_loc: bool) -> String {
        match e {
            Fail::Tla(t) => {
                if t.kind == "stack" {
                    return "Stack overflow while evaluating the specification (recursion too deep). Re-run with a larger stack.".into();
                }
                let mut m = t.msg.clone();
                if with_loc {
                    if let Some(l) = t.loc {
                        if l[0] > 0 {
                            m += &format!("\n(evaluating the expression at line {}, col {} to line {}, col {} of module {})", l[0], l[1], l[2], l[3], t.module.as_deref().unwrap_or("?"));
                        }
                    }
                }
                m
            }
            Fail::Found => "internal error: unexpected control flow".into(),
            Fail::Check { message, .. } => message.clone(),
        }
    }

    pub fn missing(&self, s: &StateData) -> Vec<String> {
        let mut v: Vec<String> = self.model.vars.iter().enumerate().filter(|(j, _)| s.is_undef(*j)).map(|(_, d)| d.name.to_string()).collect();
        v.sort();
        v
    }

    /// Calls `each` with every state satisfying the initial predicate, in enumeration order (duplicates
    /// included), as soon as it is found. `each` may evaluate other predicates on other states; an error
    /// from it ends the enumeration.
    ///
    /// With `tally` (`-coverage`) it counts, per initial predicate, what TLC counts: a state for the
    /// predicate in which its last variable got a value (`done`), and for that one too a complete state
    /// that a later conjunct does not hold for (`Evaluator::init_unsat`).
    fn each_init(ev: &Evaluator, model: &Model, nvars: usize, tally: Option<&RefCell<Vec<[u64; 2]>>>, each: &mut dyn FnMut(StateRef) -> R<()>) -> R<()> {
        let buf = StateData::blank(nvars);
        ev.set_state(&buf, None);
        ev.init_mode.set(true);
        ev.prime_depth.set(0);
        ev.n_assigned.set(0);
        ev.init_unsat.set(0);
        #[allow(clippy::too_many_arguments)]
        fn go(ev: &Evaluator, model: &Model, nvars: usize, i: usize, done: Option<usize>, buf: &StateRef, tally: Option<&RefCell<Vec<[u64; 2]>>>, each: &mut dyn FnMut(StateRef) -> R<()>) -> R<()> {
            let preds = &model.inits;
            if i == preds.len() {
                if (0..nvars).any(|k| buf.is_undef(k)) {
                    let mut missing: Vec<String> = model.vars.iter().enumerate().filter(|(j, _)| buf.is_undef(*j)).map(|(_, d)| d.name.to_string()).collect();
                    missing.sort();
                    let many = missing.len() > 1;
                    return Err(Box::new(Fail::Check {
                        status: "init-error",
                        message: format!(
                            "current state is not a legal state\nWhile working on the initial state:\nThe variable{} {} {} not assigned a value by the initial predicate.",
                            if many { "s" } else { "" },
                            missing.join(", "),
                            if many { "are" } else { "is" }
                        ),
                    }));
                }
                if let Some(t) = tally {
                    t.borrow_mut()[done.unwrap_or(i - 1)][0] += 1;
                }
                let (assigned, depth) = (ev.n_assigned.get(), ev.call_depth.get());
                let r = each(StateData::new(buf.snapshot(nvars)));
                // the enumeration goes on in the state it was building
                ev.set_state(buf, None);
                ev.init_mode.set(true);
                ev.prime_depth.set(0);
                ev.n_assigned.set(assigned);
                ev.call_depth.set(depth);
                ev.init_unsat.set(0);
                return r;
            }
            // (what was counted up to here belongs to the predicate that completed the state, or to this one)
            let me = done.unwrap_or(i);
            let note = |to: usize| {
                if let Some(t) = tally {
                    t.borrow_mut()[to][1] += ev.init_unsat.take();
                }
            };
            let r = ev.enumerate(preds[i].e, &preds[i].ctx, &mut || {
                note(me);
                let done = done.or_else(|| (ev.n_assigned.get() == nvars as i64).then_some(i));
                go(ev, model, nvars, i + 1, done, buf, tally, each)
            });
            note(me);
            r
        }
        let r = go(ev, model, nvars, 0, None, &buf, tally, each);
        ev.init_mode.set(false);
        r
    }

    /// All states satisfying the initial predicate, in enumeration order (duplicates included).
    pub fn enumerate_init(&self) -> R<Vec<StateRef>> {
        let mut found: Vec<StateRef> = vec![];
        Self::each_init(self.ev, self.model, self.nvars, None, &mut |s| {
            found.push(s);
            Ok(())
        })?;
        Ok(found)
    }

    /// As `enumerate_init`, with a failure already turned into a result; no initial predicate gives no states.
    pub fn init_states(&self) -> Result<Vec<StateRef>, CheckResult> {
        if self.model.inits.is_empty() {
            return Ok(vec![]);
        }
        self.enumerate_init().map_err(|e| match *e {
            Fail::Check { status, message } => {
                let mut r = self.result(status);
                r.message = Some(message);
                r
            }
            ref other => self.error(self.describe_err(other, true), None),
        })
    }

    // Enumerate initial states.
    fn compute_init(&mut self, #[allow(unused_variables)] events: &mut dyn Events) -> Option<CheckResult> {
        let m = self.model;
        if m.inits.is_empty() {
            return None;
        }
        // One worker checks every initial state as it is found, as TLC does: a violation is reported
        // before a later state is computed (or cannot be), and the candidates are never all in memory.
        // Several workers share them out, so they are collected first, unless finding or checking a state
        // may have an effect: then the order of the two matters. So it does to `-coverage`, which counts
        // the states found up to the one the run ends with.
        #[cfg(not(target_arch = "wasm32"))]
        let collect = self.par.is_some() && self.cover.is_none() && !m.inits.iter().chain(&m.constraints).chain(&m.invariants).chain(&m.implied_inits).chain(&m.view).any(|p| crate::compile::may_have_effect(p.e));
        #[cfg(target_arch = "wasm32")]
        let collect = false;
        let mut found: Vec<StateRef> = vec![];
        let mut stop: Option<CheckResult> = None;
        let tally = self.cover.is_some().then(|| RefCell::new(vec![[0u64; 2]; m.inits.len()]));
        let r = Self::each_init(self.ev, m, self.nvars, tally.as_ref(), &mut |s| {
            if collect {
                found.push(s);
                return Ok(());
            }
            self.set_level(1);
            stop = self.init_state(s);
            self.set_level(0);
            if stop.is_some() {
                return Err(Box::new(Fail::Found));
            }
            Ok(())
        });
        if let (Some(c), Some(t)) = (self.cover.as_deref_mut(), tally) {
            c.init = t.into_inner();
        }
        if stop.is_some() {
            return stop;
        }
        self.set_level(1);
        if let Err(e) = r {
            // (the states collected before the failure are checked first, as one worker has done by now)
            for s in found {
                if let Some(r) = self.init_state(s) {
                    return Some(r);
                }
            }
            return Some(match *e {
                Fail::Check { status, message } => {
                    let mut r = self.result(status);
                    r.message = Some(message);
                    r
                }
                ref other => self.init_failed(other, None),
            });
        }
        // the workers may take the initial states up to one the sequential code has to look at
        #[cfg(not(target_arch = "wasm32"))]
        let found = {
            let done = crate::par::init(self, &found, events);
            self.sync_stats();
            found.into_iter().skip(done)
        };
        for s in found {
            if let Some(r) = self.init_state(s) {
                return Some(r);
            }
        }
        None
    }

    /// The result for an evaluation that failed while the initial states were computed (`state`: in
    /// that state, which the initial predicate gave). TLC computes them once more to find the
    /// expressions that failed, fails again, and exits with the status of that: 75, whatever failed.
    fn init_failed(&self, e: &Fail, state: Option<Vec<TraceStep>>) -> CheckResult {
        let mut r = self.error(self.describe_err(e, true), state);
        if matches!(e, Fail::Tla(_)) {
            r.exit = Some(75);
            if let Some(c) = self.cover.as_deref() {
                c.init_again.set(c.init_again.get() + 1);
            }
        }
        r
    }

    /// Counts, stores and checks one initial state; a result when the run ends with it.
    fn init_state(&mut self, s: StateRef) -> Option<CheckResult> {
        let m = self.model;
        // (with a state store no value is interned: the table of interned values only grows)
        let s = if self.ext.is_some() { s } else { canon_state(&s, self.nvars) };
        self.generated += 1;
        self.init_generated += 1;
        let mut unseen = true;
        let mut id: i64 = -1;
        let step: R<()> = (|| {
            let mut in_model = true;
            for c in 0..m.constraints.len() {
                if !self.eval_constraint(c, &s)? {
                    in_model = false;
                    if let Some(tr) = &mut self.analyze_tracker {
                        tr.constraint_pruned_states += 1;
                    }
                    break;
                }
            }
            if in_model {
                let fp = self.fingerprint(&s)?;
                let nid = self.states.len();
                id = nid as i64;
                unseen = self.fps.put(fp, self.set_id()).is_none();
                if unseen {
                    if let Some(tr) = &mut self.analyze_tracker {
                        tr.observe_state(&s, self.nvars);
                    }
                    if self.idmode || self.rows {
                        debug_assert_eq!(self.store.count(), nid);
                        s.with(|v| self.store.push_values(v));
                        self.states.push(self.empty.clone());
                    } else if let Some(st) = &mut self.ext {
                        st.push(&s, NO_PARENT, -1).or_else(store_failed)?;
                        self.states.push(self.empty.clone());
                    } else {
                        self.states.push(s.clone());
                    }
                    self.parent.push(NO_PARENT);
                    self.log_state(NO_PARENT, &s);
                    self.note_state(1, fp);
                    self.act.push(-1);
                    self.inits.push(nid as u32);
                    self.depth = self.depth.max(1);
                    self.init_distinct += 1;
                }
            }
            Ok(())
        })();
        self.sync_stats();
        let one = |id: i64| Some(vec![TraceStep { state: s.clone(), action: None, id }]);
        if let Err(e) = step {
            return Some(self.init_failed(&e, one(-1)));
        }
        if unseen {
            if let Some((ii, res)) = self.broken_invariant(&s, None) {
                let inv = &m.invariants[ii];
                match res {
                    // (TLC does not say which invariant: the error, and the state)
                    Err(e) => return Some(self.init_failed(&e, one(-1))),
                    Ok(_) => {
                        let mut r = self.result("invariant-init");
                        r.name = Some(inv.name.clone());
                        r.trace = one(id);
                        r.print_summary = false;
                        if let Some(col) = self.collect.as_deref_mut() {
                            if col.first.is_none() {
                                col.first = Some(r);
                            }
                            if id >= 0 {
                                col.bad_invariants.push((id as u32, ii));
                                col.bad_inv_set.insert(id as u32);
                            }
                            return None;
                        }
                        return Some(r);
                    }
                }
            }
            for p in &m.implied_inits {
                match self.eval_pred(p, &s, None) {
                    Err(e) => return Some(self.init_failed(&e, one(-1))),
                    Ok(false) => {
                        let mut r = self.result("implied-init");
                        r.name = Some(p.name.clone());
                        r.trace = one(id);
                        r.print_summary = false;
                        if let Some(col) = self.collect.as_deref_mut() {
                            if col.first.is_none() {
                                col.first = Some(r);
                            }
                            if id >= 0 {
                                col.bad_inv_set.insert(id as u32);
                            }
                            break;
                        }
                        return Some(r);
                    }
                    Ok(true) => {}
                }
            }
        }
        None
    }

    // Successors of one state, as (state, action index) pairs in action order.
    pub fn successors(&self, s: &StateRef, out: &mut Vec<StateRef>, out_act: &mut Vec<u32>) -> R<()> {
        self.successors_with(s, None, None, None, None, &mut StateSink { out, act: out_act })
    }
    /// As `successors`, without allocating a state per successor: the variables of each successor are
    /// appended to `out` (`nvars` values per successor).
    pub(crate) fn successors_flat(&self, s: &StateRef, out: &mut Vec<Value>, out_act: &mut Vec<u32>) -> R<()> {
        self.successors_with(s, None, None, None, None, &mut RowSink { out, act: out_act, n: self.nvars })
    }
    /// As `successors`, as rows of ids in `rows` (cleared first). `cur` are the ids of `s` as the store
    /// has them; a value that is not interned is renumbered into `rows` (so that a row copied from `cur`
    /// means what it says). `fill`, when given, puts the state's values into `s` (which does not have them
    /// yet): it is called only when something has to be evaluated on values. With `fpx`, a successor found
    /// from a step-cache entry is fingerprinted at once and, when it is a known state, only counted
    /// (`Rows::dups`).
    pub(crate) fn successors_ids(&self, s: &StateRef, fill: Option<&dyn Fn()>, cur: &mut [crate::hashcons::Id], rows: &std::cell::RefCell<crate::stepcache::Rows>, fpx: Option<&crate::compile::FpCtx>) -> R<()> {
        use crate::hashcons::NOT_INTERNED;
        {
            let mut r = rows.borrow_mut();
            r.clear();
            for (k, x) in cur.iter_mut().enumerate() {
                if *x >= NOT_INTERNED {
                    if let Some(f) = fill {
                        f();
                    }
                    r.opaque.push(s.get(k));
                    *x = NOT_INTERNED + (r.opaque.len() - 1) as u32;
                }
            }
        }
        self.successors_with(s, fill, Some(cur), Some(rows), fpx, &mut IdSink { rows, at: Cell::new(None) })
    }
    /// `cur`: the ids of the variables of `s` when known; `rows`: where the sink collects rows of ids, if
    /// it does (a step-cache hit then adds to it directly).
    fn successors_with(&self, s: &StateRef, fill: Option<&dyn Fn()>, cur: Option<&[crate::hashcons::Id]>, rows: Option<&std::cell::RefCell<crate::stepcache::Rows>>, fpx: Option<&crate::compile::FpCtx>, sink: &mut dyn Sink) -> R<()> {
        if let Some(plans) = &self.plans {
            plans.tick();
        }
        let ev = self.ev;
        let m = self.model;
        let n = self.nvars;
        let actions = &m.actions;
        let mut nxt = StateData::blank(n);
        let mut own_ids = vec![];
        // the state's values, when it does not have them yet
        let filled = Cell::new(fill.is_none());
        let have_values = || {
            if !filled.get() {
                filled.set(true);
                (fill.unwrap())();
            }
        };
        if cur.is_none() {
            have_values();
        }
        let cur: &[crate::hashcons::Id] = match cur {
            Some(c) => c,
            None if self.plans.as_ref().is_some_and(|p| p.caching_now()) => {
                s.with(|v| crate::stepcache::ids_of(&v[..n], &mut own_ids));
                &own_ids
            }
            None => &[],
        };
        for (ai, a) in actions.iter().enumerate() {
            self.act_now.set(ai as u32);
            if let Some(r) = rows {
                r.borrow_mut().meta.cur_act = ai as u32;
            }
            // The buffer is all-unassigned again after an enumeration; reuse it unless a lazy value kept a
            // reference to it (ours plus the evaluator's make two).
            if Rc::strong_count(&nxt) > 2 {
                nxt = StateData::blank(n);
            }
            ev.init_mode.set(false);
            ev.prime_depth.set(0);
            ev.call_depth.set(0);
            ev.n_assigned.set(0);
            let mut compiled = true;
            if let (Some(plans), Some(r)) = (&self.plans, rows) {
                if plans.has_skel(ai) && !cur.is_empty() {
                    // the action runs on ids; the state's values are made when something needs them
                    // (the sink's rows are `r`: where they are is noted here, without a call per action)
                    let mark = r.borrow().mark();
                    let set = Cell::new(false);
                    let vals = || {
                        if !set.get() {
                            set.set(true);
                            have_values();
                            ev.set_state(s, Some(&nxt));
                        }
                    };
                    let attempt = plans.run_skel(ev, ai, s, cur, &nxt, n, r, fpx, &vals, &mut || {
                        if !nxt.all_defined(n) {
                            // (the tree-walker, run again below, words the error)
                            return Err(Box::new(Fail::Check { status: "incomplete", message: String::new() }));
                        }
                        nxt.with(|v| sink.emit(&v[..n], ai as u32));
                        Ok(())
                    });
                    match attempt {
                        Some(Ok(())) => continue,
                        Some(Err(_)) => {
                            // as for a failed compiled attempt below: the tree-walker evaluates the action
                            r.borrow_mut().truncate(mark);
                            nxt = StateData::blank(n);
                            ev.init_mode.set(false);
                            ev.prime_depth.set(0);
                            ev.call_depth.set(0);
                            ev.n_assigned.set(0);
                            compiled = false;
                        }
                        None => {}
                    }
                }
            }
            have_values();
            ev.set_state(s, Some(&nxt));
            if let (Some(plans), true) = (&self.plans, compiled) {
                let mark = sink.mark();
                let attempt = plans.run_action(ev, ai, s, cur, &nxt, n, rows, fpx, &mut || {
                    if !nxt.all_defined(n) {
                        // (the tree-walker, run again below, words the error)
                        return Err(Box::new(Fail::Check { status: "incomplete", message: String::new() }));
                    }
                    nxt.with(|v| sink.emit(&v[..n], ai as u32));
                    Ok(())
                });
                match attempt {
                    Some(Ok(())) => continue,
                    Some(Err(_)) => {
                        // The compiled attempt failed: forget what it produced and let the tree-walker
                        // evaluate the action from the start (it decides whether, and how, this is an error).
                        sink.truncate(mark);
                        nxt = StateData::blank(n);
                        ev.set_state(s, Some(&nxt));
                        ev.init_mode.set(false);
                        ev.prime_depth.set(0);
                        ev.call_depth.set(0);
                        ev.n_assigned.set(0);
                    }
                    None => {}
                }
            }
            let nxt = &nxt;
            let act_pid = if ev.probing() {
                ev.probes.borrow().as_ref().and_then(|t| t.action_probe(ai))
            } else {
                None
            };
            let before_emitted = if act_pid.is_some() { ev.probe_emitted.get() } else { 0 };
            let mut found = || {
                if !nxt.all_defined(n) {
                    let missing = self.missing(nxt);
                    let which = if actions.len() == 1 { "the next-state action".to_string() } else { format!("action {} of the next-state relation", a.name) };
                    return Err(Box::new(Fail::Check {
                        status: "incomplete",
                        message: format!(
                            "Successor state is not completely specified by {}. The following variable{} not defined: {}.",
                            which,
                            if missing.len() > 1 { "s are" } else { " is" },
                            missing.join(", ")
                        ),
                    }));
                }
                if ev.probe_active.get() {
                    ev.probe_emitted.set(ev.probe_emitted.get() + 1);
                }
                nxt.with(|v| sink.emit(&v[..n], ai as u32));
                Ok(())
            };
            let enum_res = ev.enumerate(a.e, &a.ctx, &mut found);
            if let Some(pid) = act_pid {
                let produced = ev.probe_emitted.get().saturating_sub(before_emitted);
                ev.with_probes(|t| {
                    t.bump_reached(pid);
                    if produced > 0 {
                        t.bump_taken(pid);
                        t.bump_yielded(pid, produced);
                    } else {
                        t.bump_not_taken(pid);
                    }
                });
            }
            enum_res?;
        }
        Ok(())
    }

    /// The action properties on the step from `s` (state `sid`) to `t` by action `ai`: None when they
    /// hold, else the result that ends the search. `new`: `t` is a new state, not yet in the queue count.
    fn step_holds(&self, s: &StateRef, t: &StateRef, sid: usize, ai: usize, id: i64, new: bool) -> Option<CheckResult> {
        self.model.implied_actions.iter().find_map(|p| self.step_holds_one(p, s, t, sid, ai, id, new))
    }
    fn step_holds_one(&self, p: &Pred, s: &StateRef, t: &StateRef, sid: usize, ai: usize, id: i64, new: bool) -> Option<CheckResult> {
        match self.eval_pred(p, s, Some(t)) {
            Err(e) => {
                let text = format!("Evaluating action property {} failed.\n{}", p.name, self.describe_err(&e, true));
                let mut r = self.failed(&e, Some((text, 2113, 13)), self.trace_plus(sid, t, ai, id), sid);
                if new {
                    r.queue = r.queue.saturating_sub(1); // the new state has not been enqueued yet
                }
                Some(r)
            }
            Ok(false) => {
                let mut r = self.result("action-property");
                r.name = Some(p.name.clone());
                r.trace = Some(self.trace_plus(sid, t, ai, id));
                if new {
                    r.queue = r.queue.saturating_sub(1);
                }
                Some(r)
            }
            Ok(true) => None,
        }
    }
    /// The search on ids: gives the state being expanded (`sid`) its values, unless it has them (`full`).
    fn fill_state(&self, s: &StateRef, full: &Cell<bool>, sid: usize) {
        if !full.replace(true) {
            let row = self.store.row(sid);
            s.refill(|v| v.extend(self.store.values(row)));
        }
    }
    /// `step_holds` in a search on ids, which has the two states of a step as rows of ids (`ids`: of
    /// `s`, of the successor, and what the latter's ids mean). A property is evaluated only on a step
    /// that `StepMemo` does not know. Only then are the values of `s` made (`fill`) and those of the
    /// successor: `t`, or `buf` when no state was built for it. `fail`: evaluates a property that was
    /// not found to hold, and gives what ends the search if it does not.
    pub(crate) fn step_holds_ids<T>(&self, s: &StateRef, fill: &dyn Fn(), t: Option<&StateRef>, buf: &mut StateRef, ids: (&[crate::hashcons::Id], &[crate::hashcons::Id], &crate::stepcache::Rows), fail: impl Fn(&Pred, &StateRef) -> Option<T>) -> Option<T> {
        let (cur, row, rows) = ids;
        let props = &self.model.implied_actions;
        let mut memo = self.step_memo.borrow_mut();
        if memo.len() != props.len() {
            *memo = props.iter().map(|p| crate::stepmemo::StepMemo::of(self.ev, p, self.nvars, props.len())).collect();
        }
        let mut made = false;
        for (p, memo) in props.iter().zip(memo.iter_mut()) {
            // (with debug assertions a known step is evaluated all the same, and must hold)
            let known = memo.as_mut().is_some_and(|m| m.known(cur, row));
            if known && !cfg!(debug_assertions) {
                continue;
            }
            fill();
            if t.is_none() && !made {
                // (the buffer is used again unless something kept it: ours and the evaluator's make two)
                if Rc::strong_count(buf) > 2 {
                    *buf = StateData::blank(self.nvars);
                }
                buf.refill(|v| v.extend(row.iter().map(|&x| rows.value(x))));
                made = true;
            }
            let t = t.unwrap_or(buf);
            if known {
                assert!(matches!(self.eval_pred(p, s, Some(t)), Ok(true)), "action property {}: a step known to satisfy it does not", p.name);
                continue;
            }
            // (`[A]_v`, in its two parts: a step that satisfies it is noted with what `A` gave)
            if let (Some(m), E::Op(K::BoxAct, a)) = (memo.as_mut(), &p.e.e) {
                let ev = self.ev;
                ev.set_state(s, Some(t));
                ev.init_mode.set(false);
                ev.prime_depth.set(0);
                ev.call_depth.set(0);
                ev.n_assigned.set(0);
                if let Ok((a, true)) = ev.with_pair(|| ev.box_act(a, &p.ctx)) {
                    m.note(a, cur, row);
                    continue;
                }
            }
            // (also a step found not to satisfy a property with a memo: evaluated again, for the report)
            if let Some(r) = fail(p, t) {
                return Some(r);
            }
        }
        None
    }
    /// A search on ids: whether every invariant is known to hold in the new state with ids `row`, which a
    /// step from the state with ids `cur` leads to, without evaluating any: each of its conjuncts
    /// reads nothing the step changed, or was found to hold with the values it reads (`StepMemo`).
    /// When not, `invariant_needed` says which invariants have to be evaluated; `invariant_holds` is
    /// to be told of each that was found to hold.
    pub(crate) fn invariants_known(&self, cur: &[crate::hashcons::Id], row: &[crate::hashcons::Id]) -> bool {
        let invs = &self.model.invariants;
        let mut memo = self.inv_memo.borrow_mut();
        if memo.len() != invs.len() {
            let parts: Vec<Vec<(N, C)>> = invs
                .iter()
                .map(|p| {
                    let mut out = vec![];
                    crate::stepmemo::conjuncts(self.ev, p.e, &p.ctx, 0, &mut out);
                    out
                })
                .collect();
            let n = parts.iter().map(|p| p.len()).sum();
            *memo = parts.iter().map(|p| p.iter().map(|(e, ctx)| crate::stepmemo::StepMemo::of_state(self.ev, e, ctx, self.nvars, n)).collect()).collect();
        }
        let mut need = self.inv_need.borrow_mut();
        need.clear();
        for parts in memo.iter_mut() {
            // (every conjunct is asked, so that each one that is not known can be noted)
            let mut all = true;
            for m in parts.iter_mut() {
                all &= m.as_mut().is_some_and(|m| m.known_after(Some(cur), row));
            }
            need.push(!all);
        }
        !need.contains(&true)
    }
    /// After `invariants_known`: invariant `i` has to be evaluated.
    pub(crate) fn invariant_needed(&self, i: usize) -> bool {
        self.inv_need.borrow().get(i).copied().unwrap_or(true)
    }
    /// After `invariants_known` about a row whose values were interned for it (`Rows::interned`), `row`
    /// being the row before that: an invariant is known that reads a variable `row` holds as a value,
    /// so interning saved its evaluation.
    #[cfg_attr(target_arch = "wasm32", allow(dead_code))]
    pub(crate) fn interning_paid(&self, row: &[crate::hashcons::Id]) -> bool {
        let need = self.inv_need.borrow();
        self.inv_memo.borrow().iter().zip(need.iter()).any(|(parts, &need)| !need && parts.iter().flatten().any(|m| m.reads_value(row)))
    }
    /// After `invariants_known`: invariant `i` was evaluated in that state, and holds.
    pub(crate) fn invariant_holds(&self, i: usize, row: &[crate::hashcons::Id]) {
        if let Some(parts) = self.inv_memo.borrow_mut().get_mut(i) {
            for m in parts.iter_mut().flatten() {
                m.note(true, &[], row);
            }
        }
    }
    /// The first invariant that does not hold in `s`, with what evaluating it gave (false or the
    /// failure); None when all hold. An invariant is evaluated only where those before it hold in `s`,
    /// which its compiled plan counts on (`compile::compile`). The search checks every new state with
    /// this, an initial state too. `ids`: the ids of `s` in a search on ids, after `invariants_known`
    /// was asked about it: an invariant known to hold is not evaluated then, and one found to hold is
    /// noted.
    pub(crate) fn broken_invariant(&self, s: &StateRef, ids: Option<&[crate::hashcons::Id]>) -> Option<(usize, R<bool>)> {
        if self.ignore_invariants {
            return None;
        }
        for i in 0..self.model.invariants.len() {
            let known = ids.is_some() && !self.invariant_needed(i);
            // (with debug assertions an invariant known to hold is evaluated all the same)
            if known && !cfg!(debug_assertions) {
                continue;
            }
            let res = self.eval_invariant(i, s);
            assert!(!known || matches!(res, Ok(true)), "invariant {}: a state known to satisfy it does not", self.model.invariants[i].name);
            match (res, ids) {
                (Ok(true), Some(row)) if !known => self.invariant_holds(i, row),
                (Ok(true), _) => {}
                (res, _) => return Some((i, res)),
            }
        }
        None
    }
    /// Evaluates every invariant on `s` in configuration order, ignoring `skip_invariants` (used by
    /// `everystate diff` to inspect safety across the full bounded graph without stopping BFS early).
    pub fn check_invariants(&self, s: &StateRef) -> Option<(usize, R<bool>)> {
        for i in 0..self.model.invariants.len() {
            match self.eval_invariant(i, s) {
                Ok(true) => {}
                other => return Some((i, other)),
            }
        }
        None
    }
    /// An invariant in a state where those before it hold: compiled code when there is some and it
    /// succeeds, else the tree-walker.
    fn eval_invariant(&self, i: usize, s: &StateRef) -> R<bool> {
        if let Some(plans) = &self.plans {
            self.before_plan(s);
            if let Some(b) = plans.run_invariant(self.ev, i, s, self.nvars) {
                return Ok(b);
            }
        }
        self.eval_pred(&self.model.invariants[i], s, None)
    }
    /// The same for a state constraint.
    pub(crate) fn eval_constraint(&self, i: usize, s: &StateRef) -> R<bool> {
        if let Some(plans) = &self.plans {
            self.before_plan(s);
            if let Some(b) = plans.run_constraint(self.ev, i, s, self.nvars) {
                return Ok(b);
            }
        }
        self.eval_pred(&self.model.constraints[i], s, None)
    }
    /// The evaluator as `eval_pred` leaves it for a predicate on the state `s`.
    fn before_plan(&self, s: &StateRef) {
        let ev = self.ev;
        ev.set_state(s, None);
        ev.init_mode.set(false);
        ev.prime_depth.set(0);
        ev.call_depth.set(0);
        ev.n_assigned.set(0);
    }

    /// Puts back the states of `trace` that were released (`lean`), in order: an initial state is the
    /// first one the initial predicate gives with the state's fingerprint, and a later state the first
    /// successor of the state before it, by the step's action, with the state's fingerprint. That is
    /// the state the search stored, because it stored the first state it met with that fingerprint.
    fn rebuild_trace(&self, trace: &mut [TraceStep]) -> R<()> {
        let _pause = crate::analyze::ProbePause::pause(self.ev);
        let m = self.model;
        for j in 0..trace.len() {
            if !Rc::ptr_eq(&trace[j].state, &self.empty) {
                continue;
            }
            let id = trace[j].id as u32;
            // the search's own test of a state it is about to store
            let is = |from: Option<&StateRef>, t: &StateRef| -> R<bool> {
                for c in &m.constraints {
                    if !self.eval_pred(c, t, None)? {
                        return Ok(false);
                    }
                }
                if let Some(from) = from {
                    for c in &m.action_constraints {
                        if !self.eval_pred(c, from, Some(t))? {
                            return Ok(false);
                        }
                    }
                }
                Ok(self.fingerprint(t)? == self.fp_of[id as usize])
            };
            let mut found: Option<StateRef> = None;
            if j == 0 {
                let r = Self::each_init(self.ev, m, self.nvars, None, &mut |s| {
                    if is(None, &s)? {
                        found = Some(s);
                        return Err(Box::new(Fail::Found));
                    }
                    Ok(())
                });
                if found.is_none() {
                    r?;
                }
            } else {
                let (from, act) = (trace[j - 1].state.clone(), trace[j].action);
                let (mut succs, mut acts) = (vec![], vec![]);
                self.successors(&from, &mut succs, &mut acts)?;
                for (t, a) in succs.iter().zip(&acts) {
                    if Some(*a as usize) == act && is(Some(&from), t)? {
                        found = Some(t.clone());
                        break;
                    }
                }
            }
            match found {
                Some(s) => trace[j].state = s,
                None => return Err(Box::new(Fail::Check { status: "error", message: format!("state {} of the trace was not found again", j + 1) })),
            }
        }
        Ok(())
    }

    /// State `id`, which was released (`lean`), found again: the states on the search's way to it, as
    /// `rebuild_trace` finds them. `memo`: the states found again so far.
    pub(crate) fn state_again(&self, id: usize, memo: &mut std::collections::HashMap<u32, StateRef>) -> R<StateRef> {
        if let Some(s) = memo.get(&(id as u32)) {
            return Ok(s.clone());
        }
        // the search's way to it, back to the last state on it that is at hand (the states of a
        // counterexample share most of their ways, which are long in a deep graph)
        let mut tr = vec![];
        let mut i = id as u32;
        loop {
            let a = self.act[i as usize];
            let state = match memo.get(&i) {
                Some(s) => s.clone(),
                None => self.state_at(i as usize),
            };
            let known = !Rc::ptr_eq(&state, &self.empty);
            tr.push(TraceStep { state, action: if a >= 0 { Some(a as usize) } else { None }, id: i as i64 });
            i = self.parent[i as usize];
            if known || i == NO_PARENT {
                break;
            }
        }
        tr.reverse();
        // (the search may go on after this: what it counts stays as it is)
        let extra = self.ev.extra_generated.get();
        let r = self.rebuild_trace(&mut tr);
        self.ev.extra_generated.set(extra);
        r?;
        for t in &tr {
            memo.insert(t.id as u32, t.state.clone());
        }
        Ok(tr.pop().unwrap().state)
    }
    /// The state that step number `place` of state `from` leads to, of its steps inside the model in
    /// the order the search takes them.
    pub(crate) fn step_again(&self, from: &StateRef, place: usize) -> R<StateRef> {
        let _pause = crate::analyze::ProbePause::pause(self.ev);
        let m = self.model;
        let (mut succs, mut acts) = (vec![], vec![]);
        let extra = self.ev.extra_generated.get();
        let r = self.successors(from, &mut succs, &mut acts);
        self.ev.extra_generated.set(extra);
        r?;
        let mut k = 0;
        'next: for t in &succs {
            for c in &m.constraints {
                if !self.eval_pred(c, t, None)? {
                    continue 'next;
                }
            }
            for c in &m.action_constraints {
                if !self.eval_pred(c, from, Some(t))? {
                    continue 'next;
                }
            }
            if k == place {
                return Ok(t.clone());
            }
            k += 1;
        }
        Err(Box::new(Fail::Check { status: "error", message: "a step of the state graph was not found again".into() }))
    }
    /// The steps of `from` inside the model, in the order the search takes them: the states they lead
    /// to, their actions, and the number of the state the search kept for each fingerprint (u32::MAX:
    /// one it never met, which a state that is not kept for its own fingerprint may lead to).
    pub(crate) fn steps_from(&self, from: &StateRef) -> R<(Vec<StateRef>, Vec<u32>, Vec<u32>)> {
        let _pause = crate::analyze::ProbePause::pause(self.ev);
        let m = self.model;
        let (mut succs, mut acts) = (vec![], vec![]);
        let extra = self.ev.extra_generated.get();
        let r = self.successors(from, &mut succs, &mut acts);
        self.ev.extra_generated.set(extra);
        r?;
        let (mut to, mut by, mut class) = (vec![], vec![], vec![]);
        'next: for (t, a) in succs.into_iter().zip(acts) {
            for c in &m.constraints {
                if !self.eval_pred(c, &t, None)? {
                    continue 'next;
                }
            }
            for c in &m.action_constraints {
                if !self.eval_pred(c, from, Some(&t))? {
                    continue 'next;
                }
            }
            class.push(self.fps.get(self.fingerprint(&t)?).unwrap_or(u32::MAX));
            to.push(t);
            by.push(a);
        }
        Ok((to, by, class))
    }
    /// Taking the steps of the search again gives the same states and has no effect, and nothing
    /// reads the states the search has left behind: a state that was released can be found again.
    pub(crate) fn can_take_again(&self) -> bool {
        let m = self.model;
        self.ext.is_none() && self.tlog.is_none() && preds_of(m).iter().all(|p| crate::compile::same_again_in(p.e, &p.ctx)) && m.actions.iter().all(|a| crate::compile::same_again_in(a.e, &a.ctx))
    }

    pub fn run(&mut self, events: &mut dyn Events) -> CheckResult {
        let mut r = self.search(events);
        let mut failed_at = None;
        if let Some((sid, quiet)) = r.redo.take() {
            let stuck = self.second_pass(&mut r, sid, quiet);
            failed_at = Some((self.level_of(sid) as usize, stuck));
        }
        self.ev.trace_at.take();
        #[cfg(not(target_arch = "wasm32"))]
        crate::par::finish(self);
        if self.lean {
            if let Some(Err(e)) = r.trace.as_mut().map(|t| self.rebuild_trace(t)) {
                r = self.error(format!("The counterexample could not be rebuilt.\n{}", self.describe_err(&e, false)), None);
            }
        }
        if let (true, Some((lvl, stuck)), Some(tr)) = (self.cover.is_some(), failed_at, &r.trace) {
            // an evaluation error: TLC printed the behaviour before its second pass, up to the state
            // it was expanding, and the successor if the error was in one (`cover_behaviour`)
            let steps: Vec<(StateRef, StateRef)> = tr.windows(2).map(|w| (w[0].state.clone(), w[1].state.clone())).collect();
            self.cover_replay(lvl > 1, &steps, steps.len() == lvl);
            if stuck && self.opts.check_deadlock {
                // (a state without successors so far: the worker goes on to its deadlock report, which
                // prints nothing after an error but generates the behaviour for the postconditions)
                self.cover_replay(true, &steps, true);
            }
        }
        if let Some(report) = self.eval_report() {
            eprint!("{}", report);
        }
        r
    }

    fn search(&mut self, events: &mut dyn Events) -> CheckResult {
        let m = self.model;
        self.t_start = self.ev.host.borrow().now_ms();
        if let Some(r) = self.check_assumptions() {
            return r;
        }
        // (a state store is read and written by one thread, in state order)
        #[cfg(not(target_arch = "wasm32"))]
        if self.ext.is_none() {
            crate::par::prepare(self);
        }
        #[cfg(not(target_arch = "wasm32"))]
        let parallel = self.par.is_some();
        #[cfg(target_arch = "wasm32")]
        let parallel = false;
        self.idmode = self.is_flat() && !parallel && self.ext.is_none() && self.tlog.is_none();
        self.rows = self.opts.record_graph && self.ext.is_none() && self.bits.is_none();
        let props = !m.implied_actions.is_empty();
        // (the steps of a trace are taken again only when that can have no effect, and the states are
        // all kept when something reads them later: the recorded graph of temporal properties and -dump)
        self.lean = self.bits.is_some()
            || !self.opts.record_graph
            && !self.steps.keeps_real()
            && self.ext.is_none()
            && self.tlog.is_none()
            && m.inits.iter().chain(&m.constraints).chain(&m.action_constraints).chain(&m.view).all(|p| crate::compile::same_again(p.e))
            && m.actions.iter().all(|a| crate::compile::same_again(a.e));
        if let Some(p) = &self.plans {
            // (workers that search on ids intern every state: they take this thread's verdicts as they are)
            p.spare(self.lean && !self.idmode && !(parallel && self.is_flat() && !self.opts.record_graph));
        }
        if self.tlog.is_some() {
            self.ev.trace_at.replace(TraceAt::Init);
        }
        if let Some(r) = self.compute_init(events) {
            return r;
        }
        events.init_done(self.init_generated, self.init_distinct);
        let mut succs: Vec<StateRef> = vec![];
        let mut succ_act: Vec<u32> = vec![];
        let flat = self.flat;
        let nv = self.nvars;
        // flat mode: the variables of all successors of the current state, and the fingerprint terms of
        // the current state's variables
        let mut rows: Vec<Value> = vec![];
        let mut pterms = ParentTerms::default();
        // id mode: the ids of the state being expanded, its successors as rows of ids, their fingerprints
        let idmode = self.idmode;
        let mut cur_ids: Vec<crate::hashcons::Id> = vec![];
        let idrows = std::cell::RefCell::new(crate::stepcache::Rows::default());
        // the row of a successor noted as a recipe (`compile::cached_rows`), when it is a new state
        let mut recipe_row: Vec<crate::hashcons::Id> = vec![];
        // the row of a new state that was found on values, as ids (`Rows::interned`)
        let mut key_row: Vec<crate::hashcons::Id> = vec![];
        let mut idbuf = StateData::blank(nv);
        // id mode: the state being expanded has its values
        let s_full = Cell::new(false);
        // with action properties: the successor of a step to a state seen before
        let mut stepbuf = StateData::blank(nv);
        let mut row_fps: Vec<Option<u64>> = vec![];
        let record = self.opts.record_graph;
        // with `bits`: the states the steps of the state being expanded lead to, when the steps are
        // told apart by them
        let mut step_states: Vec<StateRef> = vec![];
        let keep_steps = self.bits.as_ref().is_some_and(|b| b.real || cfg!(debug_assertions));
        let ev = self.ev;
        self.last_progress = ev.host.borrow().now_ms();
        if m.inits.is_empty() {
            return self.result("ok");
        }
        if m.actions.is_empty() {
            let mut r = self.error("No next state actions defined to generate successor states from.".into(), None);
            r.code = Some(2115);
            r.print_summary = false;
            return r;
        }
        while self.head < self.states.len() && !ev.stats.stop_requested.get() {
            let sid = self.head;
            if self.max_states.is_some_and(|lim| self.states.len() >= lim) {
                break;
            }
            if self.max_depth.is_some_and(|d| self.level_of(sid) >= d) {
                break;
            }
            if sid == self.live_next {
                // a periodic liveness check is due before state `sid` is expanded (par.rs: the same
                // test in the merge, so that the check sees the same graph with any number of workers)
                self.sync_stats();
                // the check reads the expanded states, which the parallel search may hold as bytes only
                #[cfg(not(target_arch = "wasm32"))]
                if self.bits.is_none() {
                    crate::par::materialize_upto(self, sid);
                }
                if let Some(r) = crate::liveness::periodic(self, events) {
                    return r;
                }
            }
            #[cfg(not(target_arch = "wasm32"))]
            if sid == self.level_end {
                // a level starts here: it is searched by the workers when that pays
                self.level_end = self.states.len();
                if crate::par::level(self, events) {
                    if let Some(r) = self.live_hit.take() {
                        return r;
                    }
                    continue;
                }
            }
            self.head += 1;
            if self.collect.as_ref().is_some_and(|c| c.bad_inv_set.contains(&(sid as u32))) {
                if record && self.bits.is_none() {
                    self.steps.begin(sid);
                }
                continue;
            }
            let s = if idmode {
                cur_ids.clear();
                cur_ids.extend_from_slice(self.store.row(sid));
                // the values of the state are made only if something needs them (`fill`), in a buffer that
                // is reused unless something kept it (ours plus the evaluator's make two)
                if Rc::strong_count(&idbuf) > 2 {
                    idbuf = StateData::blank(nv);
                }
                s_full.set(false);
                idbuf.clone()
            } else if let Some(st) = &mut self.ext {
                match st.next(sid) {
                    Ok(s) => s,
                    Err(e) => {
                        self.head -= 1;
                        return self.error(format!("The state store failed: {}", e), None);
                    }
                }
            } else if self.rows {
                self.store.state(sid)
            } else {
                self.states[sid].clone()
            };
            if record && self.bits.is_none() {
                self.steps.begin(sid);
            }
            step_states.clear();
            let lvl = self.level_of(sid);
            self.cur_level = lvl;
            self.sync_stats();
            if let Some(log) = &self.tlog {
                // (a state numbered without `log_state` would give every later one another's behaviour)
                assert_eq!(log.len(), self.states.len(), "the states Trace reads");
                self.trace_here(sid, &s);
            }
            succs.clear();
            succ_act.clear();
            rows.clear();
            let generated = if idmode {
                let r = match self.store.parent_terms(&cur_ids, nv, &mut pterms) {
                    Ok(()) => {
                        let fill = || self.fill_state(&s, &s_full, sid);
                        // (a graph is recorded with every successor's id, and an action property looks at
                        // every step: no successor is dropped)
                        let fpx = pterms.fp_ctx(&self.fps);
                        self.successors_ids(&s, Some(&fill), &mut cur_ids, &idrows, if record || props { None } else { Some(&fpx) })
                    }
                    Err(e) => Err(e),
                };
                succ_act.extend(idrows.borrow().meta.found.iter().map(|f| f.act));
                r
            } else if flat {
                self.successors_flat(&s, &mut rows, &mut succ_act)
            } else {
                self.successors(&s, &mut succs, &mut succ_act)
            };
            // An action that cannot be evaluated: TLC has by then dealt with every successor found
            // before (a worker takes each one as it is found), so they are looked at first, each as a
            // state of its own, and the error is reported after them (`failed`, below).
            let mut failed: Option<Box<Fail>> = None;
            let generated_failed = generated.is_err();
            if let Err(e) = generated {
                failed = Some(e);
                if idmode || flat {
                    if idmode {
                        self.fill_state(&s, &s_full, sid);
                    }
                    succs.clear();
                    succ_act.clear();
                    ev.extra_generated.set(0);
                    failed = self.successors(&s, &mut succs, &mut succ_act).err();
                }
            }
            // (how the successors of this state are held: as values when they were computed again, also
            // when that went through, since the rows of the first attempt are not all of them)
            let again = generated_failed && (idmode || flat);
            let (idmode, flat, late) = (idmode && !again, flat && !again, idmode && again);
            let extra = ev.extra_generated.replace(0);
            if let Some(c) = self.cover.as_deref_mut() {
                c.settle(self.generated);
                c.last.extend_from_slice(&succ_act);
                c.before = self.generated + extra;
            }
            self.generated += extra;
            let mut fresh = 0u32;
            if idmode && !succ_act.is_empty() {
                // (`pterms` are the parent's, from its ids: see above)
                self.id_fingerprints(&s, &cur_ids, &pterms, &idrows.borrow(), &mut row_fps);
            } else if flat && !succ_act.is_empty() {
                if let Err(e) = self.parent_terms(&s, &mut pterms) {
                    return self.error(self.describe_err(&e, true), Some(self.trace_to(sid)));
                }
            }
            if idmode && !succ_act.is_empty() {
                // (the lookups of the seen set below miss the cache: start them all now; those of the
                // successors noted as recipes were started when they were found)
                let r = idrows.borrow();
                for (fp, f) in row_fps.iter().zip(r.meta.found.iter()) {
                    if let Some(fp) = fp.filter(|_| f.src < crate::stepcache::RECIPE) {
                        self.fps.prefetch(fp);
                    }
                }
            }
            let mut next = 0;
            while next < succ_act.len() {
                let i = next;
                next += 1;
                let ai = succ_act[i] as usize;
                let mut known_fp: Option<u64> = None;
                let mut keyed = false;
                let t = if idmode {
                    let seen = row_fps[i].is_some_and(|fp| self.fps.contains(fp));
                    if seen && !props {
                        self.generated += 1;
                        continue;
                    }
                    // a new state (or one to be told so from its values): its row, built now if it is a
                    // recipe
                    let built = {
                        let r = idrows.borrow();
                        match r.meta.recipe_of(i) {
                            None => true,
                            Some(rc) => self.build_recipe(rc, &cur_ids, &mut recipe_row),
                        }
                    };
                    if !built {
                        // (its changes did not apply after all: the successors of the state are found
                        // again, each with its row, in the same order, and this one is taken again)
                        let fill = || self.fill_state(&s, &s_full, sid);
                        if let Err(e) = self.successors_ids(&s, Some(&fill), &mut cur_ids, &idrows, None) {
                            return self.failed(&e, None, self.trace_to(sid), sid);
                        }
                        assert_eq!(idrows.borrow().len(), succ_act.len(), "the successors of a state, found again");
                        self.id_fingerprints(&s, &cur_ids, &pterms, &idrows.borrow(), &mut row_fps);
                        next = i;
                        continue;
                    }
                    self.generated += 1;
                    let r = idrows.borrow();
                    let row: &[crate::hashcons::Id] = r.row(i, nv).unwrap_or(&recipe_row);
                    if seen {
                        // (only an action property looks at this step)
                        ev.stats.generated.set(self.generated as i64);
                        self.set_level(lvl);
                        let res = self.step_holds_ids(&s, &|| self.fill_state(&s, &s_full, sid), None, &mut stepbuf, (&cur_ids, row, &r), |p, t| self.step_holds_one(p, &s, t, sid, ai, -1, false));
                        if let Some(res) = res {
                            return res;
                        }
                        continue;
                    }
                    // (the invariants are asked about by ids; the values are those the state is kept with)
                    keyed = !m.invariants.is_empty() && r.interned(i, nv, &mut key_row);
                    let ids = if keyed { &key_row } else { row };
                    // (with debug assertions an invariant known to hold is evaluated all the same)
                    let quiet = m.invariants.is_empty() || self.invariants_known(&cur_ids, ids) && !cfg!(debug_assertions);
                    match row_fps[i] {
                        Some(fp) if quiet => {
                            // a new state that nothing looks at, or whose invariants are known to hold
                            // (`invariants_known`): no values are built for it
                            self.fps.put(fp, self.set_id());
                            self.store.push_row(ids, &r);
                            self.states.push(self.empty.clone());
                            self.parent.push(sid as u32);
                            self.note_state(lvl + 1, fp);
                            self.act.push(ai as i32);
                            if lvl + 1 > self.depth {
                                self.depth = lvl + 1;
                                ev.stats.diameter.set(self.depth as i64);
                            }
                            fresh += 1;
                            ev.stats.distinct.set(self.states.len() as i64);
                            ev.stats.queue.set(self.states.len() as i64 - self.head as i64);
                            if props {
                                ev.stats.generated.set(self.generated as i64);
                                self.set_level(lvl);
                                let id = self.states.len() as i64 - 1;
                                let res = self.step_holds_ids(&s, &|| self.fill_state(&s, &s_full, sid), None, &mut stepbuf, (&cur_ids, row, &r), |p, t| self.step_holds_one(p, &s, t, sid, ai, id, true));
                                if let Some(res) = res {
                                    return res;
                                }
                            }
                            continue;
                        }
                        Some(fp) => known_fp = Some(fp),
                        None => {}
                    }
                    StateData::new(row.iter().map(|&x| r.value(x)).collect())
                } else if flat {
                    self.generated += 1;
                    let row = &rows[i * nv..(i + 1) * nv];
                    match self.row_fingerprint(&s, &pterms, row) {
                        // seen before: only an action property looks at this successor, in a state that
                        // is used again for the next one (unless something has kept it)
                        Ok(fp) if self.fps.contains(fp) => {
                            if !m.implied_actions.is_empty() {
                                if Rc::strong_count(&stepbuf) > 2 {
                                    stepbuf = StateData::blank(nv);
                                }
                                stepbuf.refill_from(row);
                                ev.stats.generated.set(self.generated as i64);
                                self.set_level(lvl);
                                if let Some(r) = self.step_holds(&s, &stepbuf, sid, ai, -1, false) {
                                    return r;
                                }
                            }
                            continue;
                        }
                        Ok(fp) => known_fp = Some(fp),
                        Err(_) => {} // reported below, as when every successor is a state
                    }
                    StateData::new(row.to_vec())
                } else {
                    self.generated += 1;
                    succs[i].clone()
                };
                ev.stats.generated.set(self.generated as i64);
                let mut in_model = true;
                let mut unseen = true;
                let mut id: i64 = -1;
                // the VIEW of the state cannot be evaluated
                let mut no_fp = false;
                let step: R<()> = (|| {
                    self.set_level(lvl + 1);
                    for c in 0..m.constraints.len() {
                        if !self.eval_constraint(c, &t)? {
                            in_model = false;
                            if let Some(tr) = &mut self.analyze_tracker {
                                tr.constraint_pruned_states += 1;
                            }
                            break;
                        }
                    }
                    self.set_level(lvl);
                    if in_model {
                        for c in &m.action_constraints {
                            if !self.eval_pred(c, &s, Some(&t))? {
                                in_model = false;
                                if let Some(tr) = &mut self.analyze_tracker {
                                    tr.action_constraint_pruned_steps += 1;
                                }
                                break;
                            }
                        }
                    }
                    self.set_level(lvl + 1);
                    if in_model {
                        if let Some(tr) = &mut self.analyze_tracker {
                            tr.observe_step(&s, &t, nv);
                        }
                        let fp = match known_fp {
                            Some(fp) => fp,
                            None => self.fingerprint(&t).inspect_err(|_| no_fp = true)?,
                        };
                        let nid = self.states.len();
                        match self.fps.put(fp, self.set_id()) {
                            None => {
                                if let Some(tr) = &mut self.analyze_tracker {
                                    tr.observe_state(&t, nv);
                                }
                                id = nid as i64;
                                if idmode {
                                    let r = idrows.borrow();
                                    let row = if keyed { &key_row } else { r.row(i, nv).unwrap_or(&recipe_row) };
                                    self.store.push_row(row, &r);
                                    self.states.push(self.empty.clone());
                                } else if late {
                                    // (a search on ids: the state as a row all the same)
                                    canon_state(&t, nv).with(|v| self.store.push_values(v));
                                    self.states.push(self.empty.clone());
                                } else if let Some(st) = &mut self.ext {
                                    st.push(&t, sid as u32, ai as i32).or_else(store_failed)?;
                                    self.states.push(self.empty.clone());
                                } else if self.rows {
                                    debug_assert_eq!(self.store.count(), nid);
                                    t.with(|v| self.store.push_values(v));
                                    self.states.push(self.empty.clone());
                                } else if self.plans.as_ref().is_some_and(|p| p.caching_now()) {
                                    // a new state keeps canonical values (`hashcons`): shared with every
                                    // other state that has them, and found by id in the step cache
                                    self.states.push(canon_state(&t, nv));
                                } else {
                                    // (nothing would look its values up by id: interning them costs ~5%
                                    // of the search; the step cache interns a state it meets later)
                                    self.states.push(t.clone());
                                }
                                self.parent.push(sid as u32);
                                self.log_state(sid as u32, &t);
                                self.note_state(lvl + 1, fp);
                                self.act.push(ai as i32);
                                if lvl + 1 > self.depth {
                                    self.depth = lvl + 1;
                                    ev.stats.diameter.set(self.depth as i64);
                                }
                                fresh += 1;
                                ev.stats.distinct.set(self.states.len() as i64);
                                ev.stats.queue.set(self.states.len() as i64 - self.head as i64);
                            }
                            Some(ex) => {
                                unseen = false;
                                id = ex as i64;
                            }
                        }
                        if let Some(b) = &mut self.bits {
                            // (the class of the step: see `LiveBits`)
                            let before = if b.real && b.seen.seen(id as u64) { (0..b.to.len()).find(|&i| b.to[i] == id as u32 && crate::liveness::same_state(&step_states[i], &t)) } else { None };
                            let class = if b.real { before.unwrap_or(b.to.len()) } else { 0 };
                            b.to.push(id as u32);
                            b.act.push(ai as u32);
                            b.aux.push(b.plan.step_word(&s, &t, ai) | class as u64);
                            if b.plan.view {
                                let mut b = self.bits.take().unwrap();
                                b.plan.eval_step(self, &t, &mut b.srow);
                                self.bits = Some(b);
                            }
                            if keep_steps {
                                step_states.push(t.clone());
                            }
                        } else if record {
                            self.steps.push(id as u32, ai as u32);
                            self.steps.push_real(|| t.clone());
                        }
                    }
                    Ok(())
                })();
                if let Err(e) = step {
                    // (after a failure of the state store the states of a trace cannot be read back)
                    if self.ext.as_ref().is_some_and(|st| st.failed().is_some()) {
                        return self.error(self.describe_err(&e, true), None);
                    }
                    // (TLC prints a state by its fingerprint, and has none for this one)
                    let trace = if no_fp { self.trace_to(sid) } else { self.trace_plus(sid, &t, ai, -1) };
                    return self.failed(&e, None, trace, sid);
                }
                if unseen {
                    // (the search on ids: an invariant known to hold in this state is not evaluated)
                    let rows = idrows.borrow();
                    let ids = if idmode { Some(if keyed { &key_row } else { rows.row(i, nv).unwrap_or(&recipe_row) }) } else { None };
                    if let Some((ii, res)) = self.broken_invariant(&t, ids) {
                        let inv = &m.invariants[ii];
                        match res {
                            Err(e) => {
                                let text = format!("Evaluating invariant {} failed.\n{}", inv.name, self.describe_err(&e, false));
                                let mut r = self.failed(&e, Some((text, 2111, 76)), self.trace_plus(sid, &t, ai, id), sid);
                                if !in_model && r.redo.is_some() {
                                    r.call_stack = Some(self.nested_expressions(inv, &t, None));
                                }
                                if in_model {
                                    r.queue = r.queue.saturating_sub(1); // the new state has not been enqueued yet
                                }
                                return r;
                            }
                            Ok(_) => {
                                let mut r = self.result("invariant");
                                r.name = Some(inv.name.clone());
                                r.trace = Some(self.trace_plus(sid, &t, ai, id));
                                if in_model {
                                    r.queue = r.queue.saturating_sub(1);
                                }
                                if let Some(col) = self.collect.as_deref_mut() {
                                    if col.first.is_none() {
                                        col.first = Some(r);
                                    }
                                    if id >= 0 {
                                        col.bad_invariants.push((id as u32, ii));
                                        col.bad_inv_set.insert(id as u32);
                                    }
                                } else {
                                    return r;
                                }
                            }
                        }
                    }
                }
                self.set_level(lvl);
                let res = if idmode && props {
                    let r = idrows.borrow();
                    let row = r.row(i, nv).unwrap_or(&recipe_row);
                    self.step_holds_ids(&s, &|| self.fill_state(&s, &s_full, sid), Some(&t), &mut stepbuf, (&cur_ids, row, &r), |p, t| self.step_holds_one(p, &s, t, sid, ai, id, in_model && unseen))
                } else {
                    self.step_holds(&s, &t, sid, ai, id, in_model && unseen)
                };
                if let Some(r) = res {
                    if r.status == "action-property" {
                        if let Some(col) = self.collect.as_deref_mut() {
                            col.bad_actions.push((sid as u32, id, ai, r.name.clone().unwrap_or_default()));
                            if col.first.is_none() {
                                col.first = Some(r);
                            }
                            continue;
                        }
                    }
                    return r;
                }
            }
            if let Some(e) = failed {
                return match *e {
                    Fail::Check { status, message } => {
                        let mut r = self.result(status);
                        r.message = Some(message);
                        r.trace = Some(self.trace_to(sid));
                        r.queue = (self.states.len() - self.head) as u64;
                        if status == "incomplete" {
                            r.generated += 1; // (TLC counts the successor before it looks at it)
                        }
                        r
                    }
                    ref other => self.failed(other, None, self.trace_to(sid), sid),
                };
            }
            self.note_outdeg(fresh);
            let dead = succ_act.is_empty() && self.opts.check_deadlock;
            // state `sid` is expanded: does it complete a counterexample to a safety-shaped temporal
            // property? (par.rs: the same call in the merge.) TLC reports a deadlock first and then this.
            let mut also = None;
            if self.onfly.is_some() {
                self.sync_stats();
                match crate::liveness::expanded(self, sid, &mut |ck, i| ck.state_at(i)) {
                    Some(r) if !dead => return r,
                    Some(r) if r.status == "liveness" => also = Some(Box::new(r)),
                    _ => {}
                }
            }
            if dead {
                let mut r = self.result("deadlock");
                r.trace = Some(self.trace_to(sid));
                r.also = also;
                if let Some(col) = self.collect.as_deref_mut() {
                    col.deadlocks.push(sid as u32);
                    if col.first.is_none() {
                        col.first = Some(r);
                    }
                } else {
                    return r;
                }
            }
            if let Some(mut b) = self.bits.take() {
                // state `sid` is expanded: the predicates of the temporal properties in it and on its
                // steps (par.rs: the workers evaluate them, the merge makes the same call)
                #[cfg(debug_assertions)]
                b.plan.verify(self, &s, &step_states, &b.act, &b.aux);
                b.plan.eval_state(self, &s, &mut b.row);
                b.state_done(sid);
                self.bits = Some(b);
            }
            if self.lean {
                if idmode {
                    self.store.release(sid + 1);
                } else {
                    self.states[sid] = self.empty.clone();
                }
            }
            if sid & 1023 == 0 {
                let now = ev.host.borrow().now_ms();
                if now - self.last_progress > 60000.0 {
                    self.last_progress = now;
                    events.progress(self.depth, self.generated, self.states.len() as u64, (self.states.len() - self.head) as u64);
                }
            }
        }
        self.sync_stats();
        self.result("ok")
    }
}
