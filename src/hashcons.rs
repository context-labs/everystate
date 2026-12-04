//! Hash-consing of values: every distinct value the search keeps is stored once, in a per-thread table,
//! and all its occurrences share that one allocation.
//!
//! A value is *canonical* when it is a scalar, or a tuple, record, function or explicit set whose node
//! is in the table and whose children are all canonical. The table owns a reference to each canonical
//! node and marks it with a tag (`canon` in the node: this table's epoch in the high 32 bits, the node's
//! id in the low 32), so asking whether a node is canonical is one load.
//!
//! What it buys:
//! - Two canonical values of the same epoch are equal exactly when they are the same scalar or the same
//!   node (`ident`), because every value has one canonical form (functions are kept as tuple, record or
//!   function by their domain, sets are sorted and duplicate-free) and the table holds one node per
//!   form. Comparing them costs a pointer comparison instead of a walk of two trees.
//! - The id is a small dense number for a value, usable as a key (`id`).
//! - Interning a value whose children are canonical costs one hash of the children's words (the same
//!   word the fingerprint uses, so it is computed once and cached in the node) and one probe.
//!
//! What is not interned (`canon` returns None): operators, lazy functions and every set that is not an
//! explicit sorted vector (intervals, symbolic and lazy sets), and any value containing one. Those keep
//! today's path: a full comparison where an identity check would do. An interval is not interned even
//! though it is a plain value: `1..3` and `{1, 2, 3}` are equal but print differently, so sharing one
//! node between them would change what a trace shows, and keeping both would break `ident`.
//!
//! Lifetime: the table belongs to the thread and is emptied by `reset` (at the start of each check),
//! which also moves to a new epoch, so a node interned by an earlier check is not taken as canonical.
//!
//! A worker of the parallel search lets go of the nodes it has not met for a while (`release`): the
//! id, its word and its shape stay, and the node is built again from the value the worker can get
//! elsewhere (`set_source`) when someone asks for the value or interns an equal one.
use crate::codec::FxBuild;
use crate::value::*;
use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;
use std::sync::atomic::{AtomicU32, Ordering};

static NEXT_EPOCH: AtomicU32 = AtomicU32::new(1);

/// The number of a canonical value in this thread's table (scalars have one too). Ids are dense, start at
/// 1, and stay below `NOT_INTERNED`.
pub type Id = u32;
/// Ids from here on are not ids of the table: users mark values that cannot be interned with them.
pub const NOT_INTERNED: Id = 1 << 31;
/// Ids from here to `NOT_INTERNED` are *immediate*: the value is in the id (a Boolean, or an integer
/// within `IMM_INT`), with no entry in the table. Integers are most of the scalars a search meets, and a
/// counter can take millions of values; this way they cost neither a probe nor memory.
pub const IMMEDIATE: Id = 1 << 30;
/// integers `-IMM_INT ..= IMM_INT - 1` are immediate
const IMM_INT: i64 = 1 << 28;

/// The immediate id of `v`, if it has one.
#[inline]
fn immediate(v: &Value) -> Option<Id> {
    match v {
        Value::Bool(b) => Some(IMMEDIATE + *b as Id),
        Value::Int(i) if (-IMM_INT..IMM_INT).contains(i) => Some(IMMEDIATE + 2 + (*i + IMM_INT) as Id),
        _ => None,
    }
}
/// The value of an immediate id.
#[inline]
fn immediate_value(x: Id) -> Value {
    debug_assert!((IMMEDIATE..NOT_INTERNED).contains(&x));
    match x - IMMEDIATE {
        0 => Value::Bool(false),
        1 => Value::Bool(true),
        k => Value::Int((k - 2) as i64 - IMM_INT),
    }
}

struct Table {
    /// tag bits of this table's nodes: the epoch, shifted into the high half
    epoch: u64,
    /// id -> node (id 0 is unused, so a zero `canon` means "not interned")
    vals: Vec<Value>,
    /// id -> the node's word (`value_word`)
    words: Vec<u64>,
    /// id -> what kind of value the node is (`Shape`, packed)
    shapes: Vec<u32>,
    /// open addressing over ids, 0 = empty
    slots: Vec<u32>,
    mask: usize,
    /// bytes of the composite nodes interned so far, about (`kept`)
    kept: usize,
    /// the ids whose node was let go (`release`: `vals` has `Undef` for them), with the name each
    /// has for `source`
    gone: HashMap<Id, u32, FxBuild>,
    /// the value by that name (`set_source`)
    source: Option<Box<dyn FnMut(u32) -> Value>>,
    /// how many nodes were built again (`revive`)
    revived: u64,
}

impl Table {
    fn new() -> Table {
        let epoch = (NEXT_EPOCH.fetch_add(1, Ordering::Relaxed) as u64) << 32;
        EPOCH.with(|e| e.set(epoch));
        Table { epoch, vals: vec![Value::Undef], words: vec![0], shapes: vec![0], slots: vec![0; 1 << 12], mask: (1 << 12) - 1, kept: 0, gone: Default::default(), source: None, revived: 0 }
    }

    #[inline]
    fn is_mine(&self, tag: u64) -> bool {
        tag & !0xFFFF_FFFF == self.epoch
    }

    /// Whether `v` is canonical as it is: `canon` would return a copy of it.
    #[inline]
    fn is_canon(&self, v: &Value) -> bool {
        match v {
            Value::Int(_) | Value::Bool(_) | Value::Str(_) | Value::Model(_) => true,
            Value::Tuple(t) => self.is_mine(t.canon.get()),
            Value::Record(r) => self.is_mine(r.canon.get()),
            Value::Fcn(f) => self.is_mine(f.canon.get()),
            Value::Set(s) => self.is_mine(s.canon.get()),
            _ => false,
        }
    }

    /// The canonical value equal to `v`, interning it (and its children) if needed.
    fn canon(&mut self, v: &Value) -> Option<Value> {
        match v {
            Value::Int(_) | Value::Bool(_) | Value::Str(_) | Value::Model(_) => Some(v.clone()),
            Value::Tuple(t) if self.is_mine(t.canon.get()) => Some(v.clone()),
            Value::Record(r) if self.is_mine(r.canon.get()) => Some(v.clone()),
            Value::Fcn(f) if self.is_mine(f.canon.get()) => Some(v.clone()),
            Value::Set(s) if self.is_mine(s.canon.get()) => Some(v.clone()),
            Value::Tuple(_) | Value::Record(_) | Value::Fcn(_) | Value::Set(_) => self.intern(v),
            _ => None,
        }
    }

    /// `vs` with every element canonical: None when one cannot be; `Ok(None)`-like `Some(None)` when
    /// every element already is (nothing to rebuild).
    fn canon_all(&mut self, vs: &[Value]) -> Option<Option<Vec<Value>>> {
        let mut out: Option<Vec<Value>> = None;
        for (i, x) in vs.iter().enumerate() {
            // most elements are canonical already (numbers, the parts a state shares with its parent):
            // those are looked at, not copied
            if out.is_none() && self.is_canon(x) {
                continue;
            }
            let c = self.canon(x)?;
            if out.is_none() && !ident_child(&c, x) {
                // (the node is kept for the rest of the check: no room beyond its elements)
                let mut o = Vec::with_capacity(vs.len());
                o.extend_from_slice(&vs[..i]);
                out = Some(o);
            }
            if let Some(o) = &mut out {
                o.push(c);
            }
        }
        Some(out)
    }

    /// The id of the canonical value equal to `v` (interning it, scalars included).
    fn id(&mut self, v: &Value) -> Option<Id> {
        if let Some(x) = immediate(v) {
            return Some(x);
        }
        let c = match v {
            Value::Int(_) | Value::Bool(_) | Value::Str(_) | Value::Model(_) => return Some(self.scalar_id(v)),
            _ => self.canon(v)?,
        };
        Some(tag(&c) as Id)
    }

    fn scalar_id(&mut self, v: &Value) -> Id {
        let w = value_word(v).expect("a scalar has a word");
        let mut i = (spread(w) as usize) & self.mask;
        loop {
            let id = self.slots[i] as usize;
            if id == 0 {
                break;
            }
            if self.words[id] == w && ident_child(&self.vals[id], v) {
                return id as Id;
            }
            i = (i + 1) & self.mask;
        }
        self.insert_at(i, v.clone(), w) as Id
    }

    fn insert_at(&mut self, slot: usize, node: Value, w: u64) -> usize {
        let id = self.vals.len();
        assert!(id < IMMEDIATE as usize, "more than 2^30 distinct values");
        self.slots[slot] = id as u32;
        self.shapes.push(Shape::of(&node).pack());
        self.vals.push(node);
        self.words.push(w);
        if self.vals.len() * 2 > self.slots.len() {
            self.grow();
        }
        id
    }

    /// A node equal to `v` whose children are canonical (`v` itself when they already are).
    #[inline(always)]
    fn node(&mut self, v: &Value) -> Option<Value> {
        Some(match v {
            Value::Tuple(t) => match self.canon_all(&t.e)? {
                None => v.clone(),
                Some(e) => Value::Tuple(TupleV::rc(e)),
            },
            Value::Record(r) => match self.canon_all(&r.vals)? {
                None => v.clone(),
                Some(vals) => Value::Record(Rc::new(RecordV::new(r.names.clone(), vals))),
            },
            Value::Fcn(f) => {
                let dom = self.canon_all(&f.dom)?;
                let vals = self.canon_all(&f.vals)?;
                match (dom, vals) {
                    (None, None) => v.clone(),
                    (dom, vals) => {
                        let dom = match dom {
                            None => f.dom.clone(),
                            Some(d) => Rc::new(d),
                        };
                        Value::Fcn(Rc::new(FcnV::new(dom, vals.unwrap_or_else(|| f.vals.clone()))))
                    }
                }
            }
            Value::Set(s) => match &s.k {
                SetK::Enum(e) => match self.canon_all(e)? {
                    None => v.clone(),
                    Some(e) => SetV::of(e),
                },
                _ => return None,
            },
            _ => return None,
        })
    }

    #[cold]
    fn intern(&mut self, v: &Value) -> Option<Value> {
        // 1. its node
        let node = self.node(v)?;
        // 2. the node already in the table, or this one
        let w = value_word(&node).ok()?;
        let mut i = (spread(w) as usize) & self.mask;
        loop {
            let id = self.slots[i] as usize;
            if id == 0 {
                break;
            }
            if self.words[id] == w {
                if same_node(&self.vals[id], &node) {
                    return Some(self.vals[id].clone());
                }
                if matches!(self.vals[id], Value::Undef) {
                    // (let go: only its node can tell whether it is this value; building it may move
                    // the slots, so look again)
                    self.revive(id as Id);
                    i = (spread(w) as usize) & self.mask;
                    continue;
                }
            }
            i = (i + 1) & self.mask;
        }
        let len = mark(&node, self.epoch | self.vals.len() as u64);
        self.kept += NODE_BYTES + len * std::mem::size_of::<Value>();
        self.insert_at(i, node.clone(), w);
        Some(node)
    }

    /// Lets go of the node of `id` when the table is the only one to hold it; `name` is what `source`
    /// knows the value by. Whoever has the id still gets the value (`revive`).
    fn release(&mut self, id: Id, name: u32) -> bool {
        let alone = self.source.is_some() && self.alone(id);
        if alone {
            self.gone.insert(id, name);
            self.vals[id as usize] = Value::Undef;
        }
        alone
    }

    /// Whether `id` has a composite node that only the table holds.
    fn alone(&self, id: Id) -> bool {
        match self.vals.get(id as usize) {
            Some(Value::Tuple(t)) => Rc::strong_count(t) == 1,
            Some(Value::Record(r)) => Rc::strong_count(r) == 1,
            Some(Value::Fcn(f)) => Rc::strong_count(f) == 1,
            Some(Value::Set(s)) => Rc::strong_count(s) == 1,
            _ => false,
        }
    }

    /// The node of an id that was let go, built again from the value `source` gives: the same value
    /// under the same id, so what was computed from the id still holds.
    #[cold]
    fn revive(&mut self, id: Id) -> Value {
        let name = self.gone.remove(&id).expect("a value without a node has a name");
        self.revived += 1;
        let raw = (self.source.as_mut().expect("a value without a node has a source"))(name);
        let node = self.node(&raw).expect("an interned value can be interned again");
        debug_assert_eq!(value_word(&node).ok(), Some(self.words[id as usize]));
        mark(&node, self.epoch | id as u64);
        self.vals[id as usize] = node.clone();
        node
    }

    /// The value with id `id` (not an immediate one).
    #[inline]
    fn value(&mut self, id: Id) -> Value {
        if let Value::Undef = self.vals[id as usize] {
            return self.revive(id);
        }
        self.vals[id as usize].clone()
    }

    /// Every node that was let go, back.
    #[cold]
    fn revive_all(&mut self) {
        let ids: Vec<Id> = self.gone.keys().copied().collect();
        for id in ids {
            // (building one node builds the parts of it that were let go)
            if self.gone.contains_key(&id) {
                self.revive(id);
            }
        }
    }

    fn grow(&mut self) {
        let cap = self.slots.len() * 2;
        self.slots = vec![0; cap];
        self.mask = cap - 1;
        for id in 1..self.vals.len() {
            let mut i = (spread(self.words[id]) as usize) & self.mask;
            while self.slots[i] != 0 {
                i = (i + 1) & self.mask;
            }
            self.slots[i] = id as u32;
        }
    }
}

/// Marks a composite node as the table's (`tag`: epoch and id); its number of elements.
#[inline(always)]
fn mark(node: &Value, tag: u64) -> usize {
    // (a function's domain is mostly shared with other functions: not counted)
    match node {
        Value::Tuple(t) => {
            t.canon.set(tag);
            t.e.len()
        }
        Value::Record(r) => {
            r.canon.set(tag);
            r.vals.len()
        }
        Value::Fcn(f) => {
            f.canon.set(tag);
            f.vals.len()
        }
        Value::Set(s) => {
            s.canon.set(tag);
            match &s.k {
                SetK::Enum(e) => e.len(),
                _ => 0,
            }
        }
        _ => unreachable!(),
    }
}

/// What a node takes besides its elements, about: its header and the table's entry for it.
const NODE_BYTES: usize = 64;

/// Spreads a word over the table's index bits (words of small tuples differ mostly in their high bits).
#[inline]
fn spread(w: u64) -> u64 {
    (w ^ (w >> 29)).wrapping_mul(0xBF58_476D_1CE4_E5B9) >> 7
}

/// The same scalar or the same node. For canonical values of one epoch this is equality.
#[inline]
fn ident_child(a: &Value, b: &Value) -> bool {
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
fn all_ident(a: &[Value], b: &[Value]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| ident_child(x, y))
}

/// Whether two nodes with canonical children are equal: the same kind and identical children.
fn same_node(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Tuple(x), Value::Tuple(y)) => all_ident(&x.e, &y.e),
        (Value::Record(x), Value::Record(y)) => (Rc::ptr_eq(&x.names, &y.names) || x.names[..] == y.names[..]) && all_ident(&x.vals, &y.vals),
        (Value::Fcn(x), Value::Fcn(y)) => (Rc::ptr_eq(&x.dom, &y.dom) || all_ident(&x.dom, &y.dom)) && all_ident(&x.vals, &y.vals),
        (Value::Set(x), Value::Set(y)) => match (&x.k, &y.k) {
            (SetK::Enum(p), SetK::Enum(q)) => all_ident(p, q),
            _ => false,
        },
        _ => false,
    }
}

thread_local! {
    static TABLE: RefCell<Table> = RefCell::new(Table::new());
    /// a copy of the table's epoch, readable without borrowing the table
    static EPOCH: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// The canonical value equal to `v` (interning it), or None when `v` cannot be interned.
#[inline]
pub fn canon(v: &Value) -> Option<Value> {
    match v {
        Value::Int(_) | Value::Bool(_) | Value::Str(_) | Value::Model(_) => Some(v.clone()),
        _ => TABLE.with(|t| t.borrow_mut().canon(v)),
    }
}

/// The id of the canonical value equal to `v` (interning it), or None when `v` cannot be interned.
#[inline]
pub fn id(v: &Value) -> Option<Id> {
    match v {
        Value::Tuple(t) if is_current(t.canon.get()) => Some(t.canon.get() as Id),
        Value::Record(r) if is_current(r.canon.get()) => Some(r.canon.get() as Id),
        Value::Fcn(f) if is_current(f.canon.get()) => Some(f.canon.get() as Id),
        Value::Set(s) if is_current(s.canon.get()) => Some(s.canon.get() as Id),
        _ => TABLE.with(|t| t.borrow_mut().id(v)),
    }
}

/// The id of `v` when it is a canonical composite of this thread's table (no interning, no borrow).
#[inline]
pub fn id_if_canonical(v: &Value) -> Option<Id> {
    if let Some(x) = immediate(v) {
        return Some(x);
    }
    let t = tag(v);
    if is_current(t) {
        Some(t as Id)
    } else {
        None
    }
}

/// The value with id `id` (a shared reference to the canonical node).
#[inline]
pub fn value(id: Id) -> Value {
    if id >= IMMEDIATE {
        return immediate_value(id);
    }
    TABLE.with(|t| t.borrow_mut().value(id))
}

/// Lets go of the node of the value with id `id` if nothing but the table holds it: the id stays, and
/// the node is built again from `source(name)` when it is asked for (`set_source`). For a thread
/// that may not meet the value again and can get it elsewhere (a worker of the parallel search).
pub fn release(id: Id, name: u32) -> bool {
    id < IMMEDIATE && TABLE.with(|t| t.borrow_mut().release(id, name))
}

/// How many nodes this thread's table has built again after it let them go (`release`).
pub fn revived() -> u64 {
    TABLE.with(|t| t.borrow().revived)
}

/// Whether the value with id `id` has a node that nothing but the table holds (see `release`).
pub fn alone(id: Id) -> bool {
    id < IMMEDIATE && TABLE.with(|t| t.borrow().alone(id))
}

/// Where this thread's table gets the values it let go of (`release`): `source(name)` is a value
/// equal to the one released under `name`, and must not use the table.
pub fn set_source(source: Box<dyn FnMut(u32) -> Value>) {
    TABLE.with(|t| t.borrow_mut().source = Some(source));
}

/// The fingerprint word (`value_word`) of the value with id `id`.
#[inline]
pub fn word(id: Id) -> u64 {
    if id >= IMMEDIATE {
        return value_word(&immediate_value(id)).expect("a scalar has a word");
    }
    TABLE.with(|t| t.borrow().words[id as usize])
}

/// What kind of value a node is, as the word deltas of `stepcache::delta_word` need to know it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Shape {
    /// a function (a tuple, record or function), a set (explicit), or anything else
    pub kind: ShapeKind,
    /// the number of elements, or of pairs of a function (below 2^28; else the kind is `Other`)
    pub len: u32,
    /// a function whose values are all positive integers (a bag)
    pub bag: bool,
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ShapeKind {
    Other,
    Fcn,
    Set,
}
impl Shape {
    fn of(v: &Value) -> Shape {
        let other = Shape { kind: ShapeKind::Other, len: 0, bag: false };
        let (kind, len, vals): (ShapeKind, usize, &[Value]) = match v {
            Value::Tuple(t) => (ShapeKind::Fcn, t.len(), &t.e),
            Value::Record(r) => (ShapeKind::Fcn, r.vals.len(), &r.vals),
            Value::Fcn(f) => (ShapeKind::Fcn, f.vals.len(), &f.vals),
            Value::Set(s) => match &s.k {
                SetK::Enum(e) => (ShapeKind::Set, e.len(), &[]),
                _ => return other,
            },
            _ => return other,
        };
        if len >= 1 << 28 {
            return other;
        }
        let bag = kind == ShapeKind::Fcn && vals.iter().all(|x| matches!(x, Value::Int(n) if *n > 0));
        Shape { kind, len: len as u32, bag }
    }
    fn pack(self) -> u32 {
        (self.len << 4) | ((self.bag as u32) << 2) | self.kind as u32
    }
    fn unpack(x: u32) -> Shape {
        let kind = match x & 3 {
            1 => ShapeKind::Fcn,
            2 => ShapeKind::Set,
            _ => ShapeKind::Other,
        };
        Shape { kind, len: x >> 4, bag: x & 4 != 0 }
    }
}
/// The shape of the value with id `id` (an immediate one is a scalar).
#[inline]
pub fn shape(id: Id) -> Shape {
    if id >= IMMEDIATE {
        return Shape { kind: ShapeKind::Other, len: 0, bag: false };
    }
    TABLE.with(|t| Shape::unpack(t.borrow().shapes[id as usize]))
}

/// This thread's table, reached without a thread-local lookup per access: for loops that ask for many
/// words and shapes (a thread-local access is a call on macOS). Valid on the thread that made it.
#[derive(Clone, Copy)]
pub struct Local(*const RefCell<Table>);
impl Local {
    #[inline]
    pub fn get() -> Local {
        TABLE.with(|t| Local(t as *const RefCell<Table>))
    }
    #[inline]
    fn t(&self) -> &RefCell<Table> {
        // SAFETY: the thread-local outlives every use of this pointer, which stays on its thread (`Local`
        // is neither Send nor Sync, holding a raw pointer)
        unsafe { &*self.0 }
    }
    #[inline]
    pub fn word(&self, id: Id) -> u64 {
        if id >= IMMEDIATE {
            return value_word(&immediate_value(id)).expect("a scalar has a word");
        }
        self.t().borrow().words[id as usize]
    }
    #[inline]
    pub fn shape(&self, id: Id) -> Shape {
        if id >= IMMEDIATE {
            return Shape { kind: ShapeKind::Other, len: 0, bag: false };
        }
        Shape::unpack(self.t().borrow().shapes[id as usize])
    }
}
/// The integer that the id stands for, when it is an immediate integer.
#[inline]
pub fn int_of(x: Id) -> Option<i64> {
    if (IMMEDIATE + 2..NOT_INTERNED).contains(&x) {
        Some((x - IMMEDIATE - 2) as i64 - IMM_INT)
    } else {
        None
    }
}
/// The immediate id of an integer, if it has one.
#[inline]
pub fn int_id(i: i64) -> Option<Id> {
    immediate(&Value::Int(i))
}

/// Whether `id` is immediate (its value is in it; see `IMMEDIATE`).
#[inline]
pub fn is_immediate(id: Id) -> bool {
    (IMMEDIATE..NOT_INTERNED).contains(&id)
}

/// Read access to the values and words by id, for loops over many ids (`with_ids`).
pub struct Ids<'a> {
    vals: &'a [Value],
    words: &'a [u64],
}
impl Ids<'_> {
    #[inline]
    pub fn value(&self, id: Id) -> Value {
        if id >= IMMEDIATE { immediate_value(id) } else { self.vals[id as usize].clone() }
    }
    #[inline]
    pub fn word(&self, id: Id) -> u64 {
        if id >= IMMEDIATE { value_word(&immediate_value(id)).expect("a scalar has a word") } else { self.words[id as usize] }
    }
}

/// Read access to the words by id, for loops over many ids (`with_words`).
pub struct Words<'a> {
    words: &'a [u64],
}
impl Words<'_> {
    #[inline]
    pub fn word(&self, id: Id) -> u64 {
        if id >= IMMEDIATE { value_word(&immediate_value(id)).expect("a scalar has a word") } else { self.words[id as usize] }
    }
}

/// Runs `f` with read access to the words by id. `f` must not intern anything.
#[inline]
pub fn with_words<T>(f: impl FnOnce(&Words) -> T) -> T {
    TABLE.with(|t| f(&Words { words: &t.borrow().words }))
}

/// Runs `f` with read access to the values and words by id. `f` must not intern anything.
#[inline]
pub fn with_ids<T>(f: impl FnOnce(&Ids) -> T) -> T {
    TABLE.with(|t| {
        // (the nodes are handed out as they are: none may be missing)
        if !t.borrow().gone.is_empty() {
            t.borrow_mut().revive_all();
        }
        let t = t.borrow();
        f(&Ids { vals: &t.vals, words: &t.words })
    })
}

/// Whether a tag marks a node of this thread's current table.
#[inline]
fn is_current(tag: u64) -> bool {
    tag != 0 && tag & !0xFFFF_FFFF == EPOCH.with(|e| e.get())
}

/// `canon(&v)`, or `v` itself when it cannot be interned.
#[inline]
pub fn canon_or_keep(v: Value) -> Value {
    match v {
        Value::Int(_) | Value::Bool(_) | Value::Str(_) | Value::Model(_) => v,
        _ => canon(&v).unwrap_or(v),
    }
}

/// The tag of a composite node (0: not interned by any table). It names one canonical value of one
/// epoch, so it can key a memo of results computed from that value.
#[inline]
pub fn tag(v: &Value) -> u64 {
    match v {
        Value::Tuple(t) => t.canon.get(),
        Value::Record(r) => r.canon.get(),
        Value::Fcn(f) => f.canon.get(),
        Value::Set(s) => s.canon.get(),
        _ => 0,
    }
}

/// Some(whether a and b are equal) when identity decides it: two equal scalars, one shared node, or two
/// canonical values of the same table and epoch. None when only a full comparison can tell.
#[inline]
pub fn ident(a: &Value, b: &Value) -> Option<bool> {
    if ident_child(a, b) {
        return Some(true);
    }
    let (ta, tb) = (tag(a), tag(b));
    if ta != 0 && tb != 0 && ta >> 32 == tb >> 32 {
        return Some(false);
    }
    match (a, b) {
        (Value::Int(_), Value::Int(_)) | (Value::Bool(_), Value::Bool(_)) | (Value::Str(_), Value::Str(_)) => Some(false),
        _ => None,
    }
}

/// Empties this thread's table and moves to a new epoch.
pub fn reset() {
    TABLE.with(|t| *t.borrow_mut() = Table::new());
}

/// Number of values interned on this thread since the last `reset` (scalars included).
pub fn len() -> usize {
    TABLE.with(|t| t.borrow().vals.len() - 1)
}

/// Bytes of the composite values interned on this thread since the last `reset`, about. The table
/// keeps them until the next one, whether or not anything else does (but for `release`, which this
/// does not count).
pub fn kept() -> usize {
    TABLE.with(|t| t.borrow().kept)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::intern::str_id;

    fn tup(e: Vec<Value>) -> Value {
        Value::Tuple(TupleV::rc(e))
    }

    #[test]
    fn equal_values_share_one_node() {
        reset();
        let a = canon(&tup(vec![Value::Int(1), tup(vec![Value::Str(str_id("x"))])])).unwrap();
        let b = canon(&tup(vec![Value::Int(1), tup(vec![Value::Str(str_id("x"))])])).unwrap();
        assert_eq!(ident(&a, &b), Some(true));
        let c = canon(&tup(vec![Value::Int(2), tup(vec![Value::Str(str_id("x"))])])).unwrap();
        assert_eq!(ident(&a, &c), Some(false));
        // the shared child is the same node in both
        if let (Value::Tuple(x), Value::Tuple(y)) = (&a, &c) {
            assert_eq!(ident(&x.e[1], &y.e[1]), Some(true));
        }
    }

    #[test]
    fn interning_keeps_the_fingerprint_word() {
        reset();
        let raw = SetV::of(vec![Value::Int(1), Value::Int(3)]);
        let w = value_word(&SetV::of(vec![Value::Int(1), Value::Int(3)])).unwrap();
        let c = canon(&raw).unwrap();
        assert_eq!(value_word(&c).unwrap(), w);
    }

    #[test]
    fn intervals_and_lazy_values_are_not_interned() {
        reset();
        let iv = Value::Set(Rc::new(SetV::new(SetK::Interval(1, 3))));
        assert!(canon(&iv).is_none());
        assert!(canon(&tup(vec![iv.clone()])).is_none());
        let en = canon(&SetV::of(vec![Value::Int(1), Value::Int(2), Value::Int(3)])).unwrap();
        // equal, but identity cannot tell: the interval is not canonical
        assert_eq!(ident(&iv, &en), None);
    }

    #[test]
    fn a_reset_forgets_earlier_nodes() {
        reset();
        let a = canon(&tup(vec![Value::Int(7)])).unwrap();
        reset();
        let b = canon(&tup(vec![Value::Int(7)])).unwrap();
        // `a` is from the old epoch: not identical to `b`, and not known to differ either
        assert_eq!(ident(&a, &b), None);
        assert_eq!(len(), 1); // <<7>> (a scalar gets a slot only when its id is asked for)
    }

    #[test]
    fn kept_counts_new_nodes_only() {
        reset();
        assert_eq!(kept(), 0);
        let v = tup((0..100).map(Value::Int).collect());
        canon(&v).unwrap();
        let k = kept();
        assert!(k >= 100 * std::mem::size_of::<Value>());
        // the same value again, as another node and as the canonical one: nothing new is kept
        canon(&tup((0..100).map(Value::Int).collect())).unwrap();
        canon(&canon(&v).unwrap()).unwrap();
        assert_eq!(kept(), k);
        // a node around a canonical child is kept, the child is not kept twice
        canon(&tup(vec![canon(&v).unwrap()])).unwrap();
        assert!(kept() > k && kept() < k + 200);
    }

    #[test]
    fn a_rebuilt_node_has_no_spare_room() {
        reset();
        // (children equal to nodes already in the table, but other nodes: the parent is built anew
        // around the ones in the table, from the first such child on)
        for first in [0, 5, 19] {
            let child = |i| tup(vec![Value::Int(first), Value::Int(i)]);
            let elems = || (0..20).map(|i| if i < first { Value::Int(i) } else { child(i) }).collect::<Vec<Value>>();
            let known: Vec<Value> = (first..20).map(|i| canon(&child(i)).unwrap()).collect();
            let raw = tup(elems());
            let c = canon(&raw).unwrap();
            assert_eq!(ident_child(&c, &raw), false);
            match &c {
                Value::Tuple(t) => {
                    assert_eq!(ident(&t.e[19], &known[(19 - first) as usize]), Some(true));
                    assert_eq!((t.e.len(), t.e.capacity()), (20, 20));
                }
                _ => unreachable!(),
            }
            // a set is built the same way
            match canon(&SetV::of((first..20).map(child).collect())).unwrap() {
                Value::Set(s) => match &s.k {
                    SetK::Enum(e) => {
                        assert_eq!(ident(&e[0], &known[0]), Some(true));
                        assert_eq!(e.len(), e.capacity());
                    }
                    _ => unreachable!(),
                },
                _ => unreachable!(),
            }
        }
    }

    #[test]
    fn a_released_node_comes_back_under_its_id() {
        fn made(n: u32) -> Value {
            tup(vec![Value::Int(n as i64), tup(vec![Value::Int(n as i64 + 1)])])
        }
        reset();
        // (no source yet: nothing is let go)
        let a = id(&made(7)).unwrap();
        assert!(alone(a) && !release(a, 7));
        set_source(Box::new(made));
        let w = word(a);
        // held by someone else: it stays
        let held = value(a);
        assert!(!alone(a) && !release(a, 7));
        drop(held);
        assert!(release(a, 7) && !alone(a));
        // the id still has its word, and other values are interned without it
        assert_eq!(word(a), w);
        assert_ne!(id(&made(8)), Some(a));
        assert_eq!(revived(), 0);
        // an equal value is the same id, on the node built again
        assert_eq!(id(&made(7)), Some(a));
        assert_eq!(revived(), 1);
        assert!(release(a, 7));
        // so is the value by id, and the part it shares is the one in the table
        let v = value(a);
        assert_eq!((id_if_canonical(&v), revived()), (Some(a), 2));
        assert_eq!(ident(&v, &canon(&made(7)).unwrap()), Some(true));
        if let Value::Tuple(t) = &v {
            assert_eq!(ident(&t.e[1], &canon(&tup(vec![Value::Int(8)])).unwrap()), Some(true));
        }
        drop(v);
        // `with_ids` hands out nodes as they are: none is missing
        assert!(release(a, 7));
        with_ids(|ids| assert!(matches!(ids.value(a), Value::Tuple(_))));
        assert_eq!(revived(), 3);
        // a part that was let go too comes back with the whole, once
        set_source(Box::new(|n| if n < 100 { made(n) } else { tup(vec![Value::Int(n as i64 - 100)]) }));
        let part = id(&tup(vec![Value::Int(8)])).unwrap();
        assert!(!release(part, 108) && release(a, 7) && release(part, 108));
        with_ids(|ids| {
            let (whole, part) = (ids.value(a), ids.value(part));
            assert!(matches!(&whole, Value::Tuple(t) if ident(&t.e[1], &part) == Some(true)));
        });
        assert_eq!(revived(), 5);
        assert_eq!((id(&made(7)), id(&tup(vec![Value::Int(8)]))), (Some(a), Some(part)));
    }

    #[test]
    fn ids_name_values() {
        reset();
        let a = id(&tup(vec![Value::Int(1), Value::Str(str_id("y"))])).unwrap();
        let b = id(&tup(vec![Value::Int(1), Value::Str(str_id("y"))])).unwrap();
        assert_eq!(a, b);
        let one = id(&Value::Int(1)).unwrap();
        assert_ne!(one, a);
        assert_eq!(id(&Value::Int(1)), Some(one));
        // a scalar and a model value with the same number are different values
        assert_ne!(id(&Value::Str(str_id("y"))), id(&Value::Model(str_id("y"))));
        assert_eq!(word(a), value_word(&value(a)).unwrap());
        assert!(id(&Value::Set(Rc::new(SetV::new(SetK::Interval(1, 2))))).is_none());
    }
}
