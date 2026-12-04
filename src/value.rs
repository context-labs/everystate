//! Runtime values. Functions are kept in canonical form: domain 1..n => Tuple, non-empty all-string
//! domain => Record, anything else => Fcn. Sets are an explicit sorted vector or a symbolic set.
use crate::ast::N;
use crate::eval::{ev, Closure, Ctx, DefRef, Lazy, LazyFcn, StateRef};
use crate::intern::*;
use std::cell::{Cell, OnceCell};
use std::cmp::Ordering;
use std::rc::Rc;

#[derive(Clone)]
pub enum Value {
    Undef,
    Bool(bool),
    Int(i64),
    Str(StrId),
    Model(StrId),
    Tuple(Rc<TupleV>),
    Record(Rc<RecordV>),
    Fcn(Rc<FcnV>),
    Set(Rc<SetV>),
    Closure(Rc<Closure>),
    DefRef(Rc<DefRef>),
    LazyFcn(Rc<LazyFcn>),
    Thunk(Rc<Lazy>),
}

/// A sequence / tuple. `h` caches the fingerprint hash of the value (0 = not computed yet); `canon`
/// marks a value interned by `hashcons` (0 = not interned; see `hashcons::Canon`).
pub struct TupleV {
    pub e: Vec<Value>,
    pub h: Cell<u64>,
    pub canon: Cell<u64>,
}
impl TupleV {
    #[inline]
    pub fn rc(e: Vec<Value>) -> Rc<TupleV> {
        Rc::new(TupleV { e, h: Cell::new(0), canon: Cell::new(0) })
    }
}
impl std::ops::Deref for TupleV {
    type Target = Vec<Value>;
    #[inline]
    fn deref(&self) -> &Vec<Value> {
        &self.e
    }
}

pub struct RecordV {
    pub names: Rc<Vec<StrId>>, // sorted by string id
    pub vals: Vec<Value>,
    pub h: Cell<u64>,
    pub canon: Cell<u64>,
}
impl RecordV {
    #[inline]
    pub fn new(names: Rc<Vec<StrId>>, vals: Vec<Value>) -> RecordV {
        RecordV { names, vals, h: Cell::new(0), canon: Cell::new(0) }
    }
    #[inline]
    pub fn get(&self, name: StrId) -> Option<&Value> {
        self.names.iter().position(|n| *n == name).map(|i| &self.vals[i])
    }
}
pub struct FcnV {
    pub dom: Rc<Vec<Value>>, // sorted, deduplicated
    pub vals: Vec<Value>,
    pub h: Cell<u64>,
    pub canon: Cell<u64>,
}
impl FcnV {
    #[inline]
    pub fn new(dom: Rc<Vec<Value>>, vals: Vec<Value>) -> FcnV {
        FcnV { dom, vals, h: Cell::new(0), canon: Cell::new(0) }
    }
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum Inf {
    Nat,
    Int,
    Real,
    String,
}

pub struct FilterSet {
    pub s: Rc<SetV>,
    pub node: N, // the SetFilter node
    pub ctx: Option<Rc<Ctx>>,
    pub cur: StateRef,
    pub nxt: Option<StateRef>,
}

pub enum SetK {
    Enum(Vec<Value>),
    Interval(i64, i64),
    Subset(Rc<SetV>),
    FcnSet(Rc<SetV>, Rc<SetV>),
    RecSet(Rc<Vec<StrId>>, Vec<Rc<SetV>>),
    Cross(Vec<Rc<SetV>>),
    Seq(Rc<SetV>),
    Inf(Inf),
    Any,
    KSubset(i64, Rc<SetV>),
    // TLC's lazy SetCup / SetCap / SetDiff / SetPred values
    Cup(Rc<SetV>, Rc<SetV>),
    Cap(Rc<SetV>, Rc<SetV>),
    Diff(Rc<SetV>, Rc<SetV>),
    Union(Vec<Rc<SetV>>),
    Filter(Box<FilterSet>),
}

pub struct SetV {
    pub k: SetK,
    cache: OnceCell<Vec<Value>>,
    shape: OnceCell<FcnShape>,
    h: Cell<u64>,
    pub canon: Cell<u64>,
}

/// A pass over `SUBSET S` (`SetV::walk`) builds the set while S has at most this many elements and
/// makes the subsets one at a time beyond. Built, the 2^20 subsets of 20 elements take 0.3 GB and
/// half a second, and every further element doubles both; up to there the vector is affordable, and it
/// serves every later pass over the same set.
const KEPT_BASE: i64 = 20;
/// What needs the vector (`SetV::elems`) gets it for `SUBSET S` while S has at most this many elements.
const BUILT_BASE: usize = 26;

/// The elements of a set for one pass over them (`SetV::walk`).
pub enum Elems<'a> {
    /// of a set that is kept as a vector
    Kept(&'a [Value]),
    /// of a set of subsets that is not: made one at a time
    Made(Subsets<'a>),
}
impl Elems<'_> {
    /// Calls `f` with one element after the other until it returns true; whether it did. This is for
    /// the subsets that are made. The loop over the vector of a set that is kept stays where it was,
    /// in the caller: quantifiers over small sets are evaluated by the million, and a call per element
    /// costs them several percent.
    pub fn until(self, f: &mut dyn FnMut(&Value) -> R<bool>) -> R<bool> {
        match self {
            Elems::Kept(es) => {
                for x in es {
                    if f(x)? {
                        return Ok(true);
                    }
                }
            }
            Elems::Made(subsets) => {
                for x in subsets {
                    if f(&x)? {
                        return Ok(true);
                    }
                }
            }
        }
        Ok(false)
    }
}
/// The elements of a set by position (`SetV::by_index`): of a set of functions, a set of records and
/// a product, the position read with one digit for each component, the last changing fastest, which
/// is the order `compute` builds them in.
pub enum ByIndex<'a> {
    Interval(i64, usize),
    Kept(&'a [Value]),
    /// the subsets of a base, of one size or of all sizes (`walked_at`), and how many there are
    Subsets(&'a [Value], Option<usize>, usize),
    /// functions: the shape their domain gives them, its size, the range, and how many there are
    Fcns(&'a FcnShape, usize, Box<ByIndex<'a>>, usize),
    Recs(&'a Rc<Vec<StrId>>, Vec<ByIndex<'a>>, usize),
    Tuples(Vec<ByIndex<'a>>, usize),
}
impl ByIndex<'_> {
    pub fn len(&self) -> usize {
        match self {
            ByIndex::Kept(es) => es.len(),
            ByIndex::Interval(_, n) | ByIndex::Subsets(_, _, n) | ByIndex::Fcns(_, _, _, n) | ByIndex::Recs(_, _, n) | ByIndex::Tuples(_, n) => *n,
        }
    }
    pub fn get(&self, i: usize) -> Value {
        // one value of each component, from the last digit to the first
        fn digits<'b>(parts: impl DoubleEndedIterator<Item = &'b ByIndex<'b>> + ExactSizeIterator, mut i: usize) -> Vec<Value> {
            let mut vals = Vec::with_capacity(parts.len());
            for p in parts.rev() {
                vals.push(p.get(i % p.len()));
                i /= p.len();
            }
            vals.reverse();
            vals
        }
        match self {
            ByIndex::Interval(lo, _) => Value::Int(lo + i as i64),
            ByIndex::Kept(es) => es[i].clone(),
            ByIndex::Subsets(base, size, _) => SetV::walked_at(base, *size, i as u64),
            ByIndex::Fcns(shape, n, range, _) => shape.make(digits((0..*n).map(|_| &**range), i)),
            ByIndex::Recs(names, parts, _) => Value::Record(Rc::new(RecordV::new((*names).clone(), digits(parts.iter(), i)))),
            ByIndex::Tuples(parts, _) => Value::Tuple(TupleV::rc(digits(parts.iter(), i))),
        }
    }
}
/// The subsets of `base` (normalized) with `idx.len()` to `max` elements: by size, and those of one
/// size by index combinations in lexicographic order, which is the normalized order. `idx` is the
/// combination to give next, None after the last.
pub struct Subsets<'a> {
    base: &'a [Value],
    idx: Option<Vec<usize>>,
    max: usize,
}
impl<'a> Subsets<'a> {
    fn new(base: &'a [Value], min: usize, max: usize) -> Subsets<'a> {
        Subsets { base, idx: if min <= max && max <= base.len() { Some((0..min).collect()) } else { None }, max }
    }
}
impl Iterator for Subsets<'_> {
    type Item = Value;
    fn next(&mut self) -> Option<Value> {
        let ix = self.idx.as_mut()?;
        let v = SetV::of(ix.iter().map(|&i| self.base[i].clone()).collect());
        // the next combination: the last index that can still move goes up by one and those
        // after it follow it; when none can, the first combination of the next size
        let (n, k) = (self.base.len(), ix.len());
        match (0..k).rev().find(|&i| ix[i] < n - k + i) {
            Some(i) => {
                ix[i] += 1;
                for j in i + 1..k {
                    ix[j] = ix[j - 1] + 1;
                }
            }
            None if k < self.max => self.idx = Some((0..=k).collect()),
            None => self.idx = None,
        }
        Some(v)
    }
}

thread_local! {
    static EMPTY_TUPLE: Value = Value::Tuple(TupleV::rc(Vec::new()));
    static EMPTY_SET: Rc<SetV> = Rc::new(SetV::new(SetK::Enum(Vec::new())));
}
pub fn empty_tuple() -> Value {
    EMPTY_TUPLE.with(|v| v.clone())
}
pub fn empty_set() -> Rc<SetV> {
    EMPTY_SET.with(|v| v.clone())
}

impl SetV {
    pub fn new(k: SetK) -> SetV {
        SetV { k, cache: OnceCell::new(), shape: OnceCell::new(), h: Cell::new(0), canon: Cell::new(0) }
    }
    pub fn of(elems: Vec<Value>) -> Value {
        Value::Set(Rc::new(SetV::new(SetK::Enum(elems))))
    }
    /// The canonical shape of functions whose domain is this set (cached: it is shared by all such functions).
    pub fn fcn_shape(&self) -> R<&FcnShape> {
        if let Some(s) = self.shape.get() {
            return Ok(s);
        }
        let sh = FcnShape::of(self.elems()?);
        let _ = self.shape.set(sh);
        Ok(self.shape.get().unwrap())
    }
    #[inline]
    pub fn reducible(&self) -> bool {
        matches!(self.k, SetK::Enum(_) | SetK::Interval(..))
    }
    /// Is the set finite? An enumerable set is, and so is the set of k-subsets of a finite set, which
    /// is kept as it is and never enumerated.
    pub fn finite(&self) -> bool {
        match &self.k {
            SetK::KSubset(_, b) => self.enumerable() || b.finite(),
            _ => self.enumerable(),
        }
    }
    pub fn enumerable(&self) -> bool {
        match &self.k {
            SetK::Enum(_) | SetK::Interval(..) => true,
            SetK::Subset(b) => b.enumerable(),
            SetK::FcnSet(d, r) => d.enumerable() && r.enumerable(),
            SetK::RecSet(_, s) | SetK::Cross(s) => s.iter().all(|x| x.enumerable()),
            SetK::Seq(_) | SetK::Inf(_) | SetK::Any => false,
            SetK::KSubset(k, _) => *k == 0, // kSubset(0, S) = {{}} whatever S is
            SetK::Cup(a, b) => a.enumerable() && b.enumerable(),
            SetK::Cap(a, b) => a.enumerable() || b.enumerable(),
            SetK::Diff(a, _) => a.enumerable(),
            SetK::Union(ss) => ss.iter().all(|x| x.enumerable()),
            // (the base only has to be walked: a kSubset that is never enumerated will do)
            SetK::Filter(f) => f.s.enumerable() || matches!(&f.s.k, SetK::KSubset(_, b) if b.enumerable()),
        }
    }
    pub fn size(&self) -> R<i64> {
        Ok(match &self.k {
            SetK::Enum(e) => e.len() as i64,
            SetK::Interval(lo, hi) => (hi - lo + 1).max(0),
            SetK::Subset(b) => {
                let n = b.size()?;
                if n >= 62 { i64::MAX } else { 1i64 << n }
            }
            SetK::FcnSet(d, r) => {
                let (r, d) = (r.size()?, d.size()?);
                r.checked_pow(d.min(u32::MAX as i64) as u32).unwrap_or(i64::MAX)
            }
            SetK::RecSet(_, s) | SetK::Cross(s) => {
                let mut n: i64 = 1;
                for x in s {
                    n = n.saturating_mul(x.size()?);
                }
                n
            }
            SetK::KSubset(k, b) if *k > 0 && b.enumerable() => {
                // n choose k, through the short side of Pascal's triangle
                let n = b.size()? as i128;
                let k = (*k as i128).min(n - *k as i128);
                if k < 0 {
                    return Ok(0);
                }
                let mut c: i128 = 1;
                for i in 0..k {
                    c = c * (n - i) / (i + 1);
                    if c > i64::MAX as i128 {
                        return Ok(i64::MAX);
                    }
                }
                c as i64
            }
            _ => self.elems()?.len() as i64,
        })
    }
    /// The number of elements as TLC's `size()` counts them, in 31 bits and without building the set,
    /// or its error for a set it cannot count: an interval, a set of subsets, of functions, of
    /// records and a product each have their own words (two of them under an error code:
    /// `count_coded_err`). Any other set is counted as `size` counts it.
    pub fn counted(&self) -> R<i64> {
        let over = |coded: bool, sep: &str| {
            let msg = format!("Overflow when computing the number of elements in{}{}", sep, crate::pprint::ppr(&fmt_set(self)));
            if coded {
                count_coded_err(msg)
            } else {
                count_err(msg)
            }
        };
        // (TLC's isEmpty: of these sets it asks the components)
        fn none(s: &SetV) -> R<bool> {
            Ok(match &s.k {
                SetK::Interval(lo, hi) => hi < lo,
                SetK::Subset(_) => false,
                SetK::FcnSet(d, r) => !none(d)? && none(r)?,
                SetK::RecSet(_, ss) | SetK::Cross(ss) => {
                    for x in ss {
                        if none(x)? {
                            return Ok(true);
                        }
                    }
                    false
                }
                _ => s.size()? == 0,
            })
        }
        let max = i32::MAX as i64;
        match &self.k {
            SetK::Interval(lo, hi) if hi - lo >= max => count_err(format!("Size of interval value exceeds the maximum representable size (32bits): {}..{}.", lo, hi)),
            SetK::Subset(b) => match b.counted()? {
                n if n >= 31 => over(true, ":\n"),
                n => Ok(1 << n),
            },
            SetK::FcnSet(d, r) => {
                if none(d)? {
                    return Ok(1);
                }
                if none(r)? {
                    return Ok(0);
                }
                let rs = r.counted()?;
                if rs == 1 {
                    return Ok(1);
                }
                let mut n: i64 = 1;
                for _ in 0..d.counted()? {
                    n *= rs;
                    if n > max {
                        return over(false, ":\n");
                    }
                }
                Ok(n)
            }
            SetK::RecSet(_, ss) | SetK::Cross(ss) => {
                if none(self)? {
                    return Ok(0);
                }
                let mut n: i64 = 1;
                for x in ss {
                    n *= x.counted()?;
                    if n > max {
                        return if matches!(self.k, SetK::Cross(_)) { over(false, " ") } else { over(true, ":\n") };
                    }
                }
                Ok(n)
            }
            _ => self.size(),
        }
    }
    fn is_derived(&self) -> bool {
        matches!(self.k, SetK::Cup(..) | SetK::Cap(..) | SetK::Diff(..) | SetK::Union(_) | SetK::Filter(_))
    }
    pub fn contains(&self, v: &Value) -> R<bool> {
        match &self.k {
            SetK::Enum(e) => Ok(bsearch(e, v)?.is_some()),
            SetK::Interval(lo, hi) => match v {
                Value::Int(i) => Ok(i >= lo && i <= hi),
                _ => {
                    if hi < lo || matches!(v, Value::Model(_)) {
                        Ok(false)
                    } else {
                        eval_err(format!("Attempted to check if the value:\n{}\nis in the integer interval {}", fmt(v), fmt_set(self)))
                    }
                }
            },
            SetK::Subset(base) => {
                let s = match v {
                    Value::Set(s) => s,
                    _ => return eval_err(format!("Attempted to check if the non-set value:\n{}\nis in {}", fmt(v), fmt_set(self))),
                };
                if !s.enumerable() {
                    return eval_err("Attempted to check if a non-enumerable set is an element of SUBSET".into());
                }
                for x in s.elems()? {
                    if !base.contains(x)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            SetK::FcnSet(dom, rng) => {
                // the common shape, a function whose domain is literally the set's (scalars in the same
                // order), without building the domain as a set
                let same_dom = match (v, &dom.k) {
                    (Value::Fcn(f), SetK::Enum(e)) => f.dom.len() == e.len() && f.dom.iter().zip(e.iter()).all(|(x, y)| scalar_cmp(x, y) == Some(Ordering::Equal)),
                    (Value::Tuple(t), SetK::Interval(1, hi)) => t.len() as i64 == *hi,
                    _ => false,
                };
                if same_dom {
                    for x in fcn_values(v)? {
                        if !rng.contains(x)? {
                            return Ok(false);
                        }
                    }
                    return Ok(true);
                }
                let d = match domain_of(v) {
                    None => {
                        return match v {
                            Value::Model(m) => {
                                if model_type(*m).is_none() {
                                    Ok(false)
                                } else {
                                    eval_err(format!("Attempted to check if the typed model value {} is an element of\n{}", str_of(*m), fmt_set(self)))
                                }
                            }
                            Value::Set(_) | Value::Int(_) | Value::Bool(_) | Value::Str(_) | Value::Undef => {
                                eval_err(format!("Attempted to check if \n{}\nwhich is not a TLC function value, is in the set of functions:\n{}", fmt(v), fmt_set(self)))
                            }
                            _ => Ok(false),
                        };
                    }
                    Some(d) => d,
                };
                if !set_eq(&d, dom)? {
                    return Ok(false);
                }
                for x in fcn_values(v)? {
                    if !rng.contains(x)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            SetK::RecSet(names, sets) => {
                let r = match v {
                    Value::Record(r) if r.names.len() == names.len() => r,
                    _ => return Ok(false),
                };
                for i in 0..names.len() {
                    if r.names[i] != names[i] || !sets[i].contains(&r.vals[i])? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            SetK::Cross(sets) => {
                let t = match v {
                    Value::Tuple(t) if t.len() == sets.len() => t,
                    _ => return Ok(false),
                };
                for i in 0..sets.len() {
                    if !sets[i].contains(&t[i])? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            SetK::Seq(base) => {
                let t = match v {
                    Value::Tuple(t) => t,
                    _ => return Ok(false),
                };
                for x in t.iter() {
                    if !base.contains(x)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            SetK::Inf(kind) => {
                let ok = match (kind, v) {
                    (Inf::Nat, Value::Int(i)) => *i >= 0,
                    (Inf::Int, Value::Int(_)) | (Inf::Real, Value::Int(_)) | (Inf::String, Value::Str(_)) => true,
                    (_, Value::Model(_)) => false,
                    _ => return eval_err(format!("Attempted to check if the value:\n{}\nis in {}.", fmt(v), fmt_set(self))),
                };
                Ok(ok)
            }
            SetK::Any => Ok(true),
            SetK::KSubset(k, base) => {
                let s = match v {
                    Value::Set(s) => s,
                    _ => return eval_err(format!("Attempted to check if the non-set value:\n{}\nis in {}", fmt(v), fmt_set(self))),
                };
                if !s.enumerable() {
                    return Ok(false);
                }
                let e = s.elems()?;
                if e.len() as i64 != *k {
                    return Ok(false);
                }
                for x in e {
                    if !base.contains(x)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => {
                if let Some(c) = self.cache.get() {
                    return Ok(bsearch(c, v)?.is_some());
                }
                match &self.k {
                    SetK::Cup(a, b) => Ok(a.contains(v)? || b.contains(v)?),
                    SetK::Cap(a, b) => Ok(a.contains(v)? && b.contains(v)?),
                    SetK::Diff(a, b) => Ok(a.contains(v)? && !b.contains(v)?),
                    SetK::Union(ss) => {
                        for x in ss {
                            if x.contains(v)? {
                                return Ok(true);
                            }
                        }
                        Ok(false)
                    }
                    SetK::Filter(f) => Ok(f.s.contains(v)? && ev().filter_test(f, v)?),
                    _ => unreachable!(),
                }
            }
        }
    }

    /// Normalized (sorted, duplicate-free) elements; fails if the set is not enumerable.
    pub fn elems(&self) -> R<&[Value]> {
        if let SetK::Enum(e) = &self.k {
            return Ok(e);
        }
        if let Some(c) = self.cache.get() {
            return Ok(c);
        }
        let v = self.compute()?;
        let _ = self.cache.set(v);
        Ok(self.cache.get().unwrap())
    }

    /// For a set of subsets too large to keep as a vector: the elements of its base and, when the
    /// subsets all have one size, that size. That is `SUBSET S` with more than `KEPT_BASE` elements in S,
    /// and a `kSubset(k, S)` that was not enumerated when it was made. None for a set that is kept.
    pub fn walked(&self) -> R<Option<(&[Value], Option<usize>)>> {
        if self.cache.get().is_none() {
            match &self.k {
                SetK::Subset(b) if b.enumerable() && b.size()? > KEPT_BASE => {
                    // (TLC counts the base before it goes through its subsets)
                    b.counted()?;
                    return Ok(Some((b.elems()?, None)));
                }
                SetK::KSubset(k, b) if *k > 0 && b.enumerable() => {
                    // TLC counts the subsets in 63 bits and enumerates at most 2^31 - 1 of them
                    // (SubsetValue.numberOfKElements, KElementEnumerator); these are its words
                    let n = self.size()?;
                    if n == i64::MAX {
                        return eval_err(format!("k={} and n={}", k, b.size()?));
                    }
                    if n > i32::MAX as i64 {
                        return eval_err("Subset too large.".into());
                    }
                    return Ok(Some((b.elems()?, Some(usize::try_from(*k).unwrap_or(usize::MAX)))));
                }
                _ => {}
            }
        }
        Ok(None)
    }

    /// Is this a set that is only ever walked, because `elems` cannot build it? (What is wrong with
    /// such a set is left for the walk to report.)
    pub fn never_built(&self) -> bool {
        self.cache.get().is_none()
            && match &self.k {
                SetK::Subset(b) => b.enumerable() && matches!(b.size(), Ok(n) if n > BUILT_BASE as i64),
                SetK::KSubset(k, b) => *k > 0 && b.enumerable(),
                _ => false,
            }
    }
    /// The filter, when this is a filter that has not been enumerated of a set that is never built.
    pub fn unbuilt_filter(&self) -> Option<&FilterSet> {
        match &self.k {
            SetK::Filter(f) if self.cache.get().is_none() && f.s.never_built() => Some(f),
            _ => None,
        }
    }
    /// Does enumerating this set take a pass over a set that is never built, through a filter of it?
    /// Such a pass is long and may end at TLC's bound on what a filter keeps, so what can answer without
    /// the elements does not ask for them: a function over such a set stays lazy, as in TLC, and an
    /// intersection enumerates its other side. (The cases are those of `compute`; a base that is such
    /// a pass itself is seen before its size is asked for.)
    pub fn long_pass(&self) -> bool {
        self.cache.get().is_none()
            && match &self.k {
                SetK::Filter(f) => f.s.long_pass() || f.s.never_built(),
                SetK::Subset(a) | SetK::Diff(a, _) => a.long_pass(),
                SetK::Cup(a, b) | SetK::FcnSet(a, b) => a.long_pass() || b.long_pass(),
                SetK::Cap(a, b) => (!a.enumerable() || a.long_pass()) && (!b.enumerable() || b.long_pass()),
                SetK::RecSet(_, ss) | SetK::Cross(ss) | SetK::Union(ss) => ss.iter().any(|x| x.long_pass()),
                _ => false,
            }
    }

    /// The element at position `at` of a pass over the subsets of `base` (those of `size` elements, or
    /// all of them: `walked`), without the pass: for each place in turn, the first index that leaves
    /// more combinations than are still to be skipped. There are fewer than 2^31 subsets.
    pub fn walked_at(base: &[Value], size: Option<usize>, mut at: u64) -> Value {
        fn choose(n: usize, k: usize) -> u64 {
            (0..k.min(n - k)).fold(1, |c, i| c * (n - i) as u64 / (i as u64 + 1))
        }
        let n = base.len();
        // of all subsets, the smaller come first
        let mut k = size.unwrap_or(0);
        while size.is_none() && at >= choose(n, k) {
            at -= choose(n, k);
            k += 1;
        }
        let mut out = Vec::with_capacity(k);
        let mut i = 0;
        for left in (0..k).rev() {
            // the combinations with index i in this place
            while at >= choose(n - i - 1, left) {
                at -= choose(n - i - 1, left);
                i += 1;
            }
            out.push(base[i].clone());
            i += 1;
        }
        SetV::of(out)
    }

    /// The elements by their position in the normalized order (`elems`), for what takes a few of them:
    /// a set of functions, a set of records, a product and a set of subsets are not built for it, as
    /// TLC does not build the first three to draw an element (SetOfFcnsOrRcdsValue.SubsetEnumerator).
    /// None for a set with 2^31 elements or more, which TLC does not count, and for one this cannot
    /// index: the caller then builds the set, and reports what is wrong with it if it cannot.
    pub fn by_index(&self) -> Option<ByIndex<'_>> {
        if let Some(c) = self.cache.get() {
            return Some(ByIndex::Kept(c));
        }
        let len = |s: &SetV| s.size().ok().filter(|n| *n <= i32::MAX as i64).map(|n| n as usize);
        // a component: indexed in its turn, or built as `compute` builds it
        fn part(s: &Rc<SetV>) -> Option<ByIndex<'_>> {
            match s.by_index() {
                Some(ix) => Some(ix),
                None => s.elems().ok().map(ByIndex::Kept),
            }
        }
        Some(match &self.k {
            SetK::Enum(e) => ByIndex::Kept(e),
            SetK::Interval(lo, hi) => ByIndex::Interval(*lo, (hi - lo + 1).max(0) as usize),
            SetK::Subset(b) if b.enumerable() => ByIndex::Subsets(b.elems().ok()?, None, len(self)?),
            SetK::KSubset(..) => match self.walked().ok()? {
                Some((b, k)) => ByIndex::Subsets(b, k, len(self)?),
                None => return None,
            },
            SetK::FcnSet(d, r) if self.enumerable() => {
                let n = len(self)?;
                ByIndex::Fcns(d.fcn_shape().ok()?, d.size().ok()? as usize, Box::new(part(r)?), n)
            }
            SetK::RecSet(_, ss) | SetK::Cross(ss) if self.enumerable() => {
                let n = len(self)?;
                let parts = ss.iter().map(part).collect::<Option<Vec<_>>>()?;
                match &self.k {
                    SetK::RecSet(names, _) => ByIndex::Recs(names, parts, n),
                    _ => ByIndex::Tuples(parts, n),
                }
            }
            _ => return None,
        })
    }

    /// The elements in normalized order, for one pass over them. A set that is not kept (`walked`) is
    /// not built: its elements are made one at a time, in the order `elems` would have them, as TLC's
    /// SubsetValue.elementsNormalized and KElementEnumerator make them. Fails as `elems` does when the
    /// set, or the base of such a set, cannot be enumerated; the pass itself cannot fail.
    #[inline(always)]
    pub fn walk(&self) -> R<Elems<'_>> {
        match &self.k {
            SetK::Subset(_) | SetK::KSubset(..) => self.walk_subsets(),
            _ => Ok(Elems::Kept(self.elems()?)),
        }
    }
    fn walk_subsets(&self) -> R<Elems<'_>> {
        Ok(match self.walked()? {
            Some((b, None)) => Elems::Made(Subsets::new(b, 0, b.len())),
            Some((b, Some(k))) => Elems::Made(Subsets::new(b, k, k)),
            None => Elems::Kept(self.elems()?),
        })
    }

    /// The number of elements `compute` is about to build for this set of functions, set of records or
    /// product (`what`), from the sizes of its components and before any of them is enumerated; None
    /// when a component has no size (enumerating it then reports that). More than 50 million is an
    /// error, in the words TLC has from a million on (it builds these sets element by element, and
    /// TLCGlobals.setBound is the most it keeps: ValueVec.addElement).
    fn enum_size(&self) -> R<Option<usize>> {
        match self.size() {
            Ok(n) if n > 50_000_000 => bound_err(),
            Ok(n) => Ok(Some(n as usize)),
            Err(_) => Ok(None),
        }
    }

    fn compute(&self) -> R<Vec<Value>> {
        match &self.k {
            SetK::Enum(_) => unreachable!(),
            SetK::Interval(lo, hi) => {
                // (2^31 integers or more: TLC's error, where the vector would be 32 GB)
                self.counted()?;
                Ok((*lo..=*hi).map(Value::Int).collect())
            }
            SetK::Subset(base) => {
                // TLC counts the subsets before it builds them (SubsetValue.toSetEnum), and does
                // not count those of 31 elements or more
                if base.enumerable() {
                    self.counted()?;
                }
                let b = base.elems()?;
                let n = b.len();
                if n > BUILT_BASE {
                    return eval_err(format!("Attempted to enumerate SUBSET of a set with {} elements; this is too large.", n));
                }
                let mut out: Vec<Value> = Vec::with_capacity(1usize << n);
                // by size, then lexicographic: this is the normalized set order
                out.extend(Subsets::new(b, 0, n));
                Ok(out)
            }
            SetK::FcnSet(dom, rng) => {
                self.enum_size()?;
                let d = dom.elems()?;
                if d.is_empty() && rng.enumerable() {
                    // (the one function with no argument, whatever the range, which may be too large to build)
                    return Ok(vec![dom.fcn_shape()?.make(vec![])]);
                }
                let r = rng.elems()?;
                let n = d.len();
                if r.is_empty() {
                    return Ok(if n == 0 { vec![empty_tuple()] } else { vec![] });
                }
                let total = (r.len() as f64).powi(n as i32);
                let mut out = Vec::with_capacity(total as usize);
                let mut idx = vec![0usize; n];
                let shape = dom.fcn_shape()?;
                loop {
                    out.push(shape.make(idx.iter().map(|&i| r[i].clone()).collect()));
                    let mut k = n as isize - 1;
                    while k >= 0 {
                        idx[k as usize] += 1;
                        if idx[k as usize] == r.len() {
                            idx[k as usize] = 0;
                            k -= 1;
                        } else {
                            break;
                        }
                    }
                    if k < 0 {
                        break;
                    }
                }
                Ok(out) // odometer order over normalized components is already the normalized order
            }
            SetK::RecSet(names, sets) => {
                let total = self.enum_size()?;
                if total == Some(0) {
                    return Ok(vec![]);
                }
                let mut es = Vec::with_capacity(sets.len());
                for s in sets {
                    es.push(s.elems()?);
                }
                let mut out = Vec::with_capacity(total.unwrap_or(0));
                if es.iter().any(|e| e.is_empty()) {
                    return Ok(out);
                }
                let n = es.len();
                let mut idx = vec![0usize; n];
                loop {
                    out.push(Value::Record(Rc::new(RecordV::new(names.clone(), idx.iter().enumerate().map(|(k, &i)| es[k][i].clone()).collect()))));
                    let mut k = n as isize - 1;
                    while k >= 0 {
                        idx[k as usize] += 1;
                        if idx[k as usize] == es[k as usize].len() {
                            idx[k as usize] = 0;
                            k -= 1;
                        } else {
                            break;
                        }
                    }
                    if k < 0 {
                        break;
                    }
                }
                Ok(out) // odometer order over normalized components is already the normalized order
            }
            SetK::Cross(sets) => {
                let total = self.enum_size()?;
                if total == Some(0) {
                    return Ok(vec![]);
                }
                let mut es = Vec::with_capacity(sets.len());
                for s in sets {
                    es.push(s.elems()?);
                }
                let mut out = Vec::with_capacity(total.unwrap_or(0));
                if es.iter().any(|e| e.is_empty()) {
                    return Ok(out);
                }
                let n = es.len();
                let mut idx = vec![0usize; n];
                loop {
                    out.push(Value::Tuple(TupleV::rc(idx.iter().enumerate().map(|(k, &i)| es[k][i].clone()).collect())));
                    let mut k = n as isize - 1;
                    while k >= 0 {
                        idx[k as usize] += 1;
                        if idx[k as usize] == es[k as usize].len() {
                            idx[k as usize] = 0;
                            k -= 1;
                        } else {
                            break;
                        }
                    }
                    if k < 0 {
                        break;
                    }
                }
                Ok(out)
            }
            SetK::Seq(base) => eval_err(format!("Attempted to enumerate the non-enumerable set Seq({}).", fmt_set(base))),
            SetK::Inf(_) => eval_err(format!("Attempted to enumerate the non-enumerable set {}.", fmt_set(self))),
            SetK::KSubset(0, _) => Ok(vec![Value::Set(empty_set())]),
            SetK::Any | SetK::KSubset(..) => eval_err(format!("Attempted to enumerate a non-enumerable set ({}).", fmt_set(self))),
            SetK::Cup(a, b) => {
                if !(a.enumerable() && b.enumerable()) {
                    return self.not_enum();
                }
                let mut out = a.elems()?.to_vec();
                out.extend_from_slice(b.elems()?);
                sort_dedup(out)
            }
            SetK::Cap(a, b) => {
                // (of two sets that can be enumerated, not the one that takes a pass over a set never built)
                let (x, y) = if a.enumerable() && !(b.enumerable() && a.long_pass()) {
                    (a, b)
                } else if b.enumerable() {
                    (b, a)
                } else {
                    return self.not_enum();
                };
                let mut out = Vec::new();
                for e in x.elems()? {
                    if y.contains(e)? {
                        out.push(e.clone());
                    }
                }
                sort_dedup(out)
            }
            SetK::Diff(a, b) => {
                if !a.enumerable() {
                    return self.not_enum();
                }
                let mut out = Vec::new();
                for e in a.elems()? {
                    if !b.contains(e)? {
                        out.push(e.clone());
                    }
                }
                sort_dedup(out)
            }
            SetK::Union(ss) => {
                if !self.enumerable() {
                    return self.not_enum();
                }
                let mut out = Vec::new();
                for x in ss {
                    out.extend_from_slice(x.elems()?);
                }
                sort_dedup(out)
            }
            SetK::Filter(f) => {
                if !self.enumerable() {
                    return self.not_enum();
                }
                sort_dedup(ev().filter_elems(f)?)
            }
        }
    }
    fn not_enum<X>(&self) -> R<X> {
        eval_err(format!("Attempted to enumerate a non-enumerable set ({}).", self.desc()))
    }
    fn desc(&self) -> String {
        match &self.k {
            SetK::Cup(a, b) => format!("{} \\cup {}", fmt_set(a), fmt_set(b)),
            SetK::Cap(a, b) => format!("{} \\cap {}", fmt_set(a), fmt_set(b)),
            SetK::Diff(a, b) => format!("{} \\ {}", fmt_set(a), fmt_set(b)),
            SetK::Filter(f) => format!("{{x \\in {} : ...}}", fmt_set(&f.s)),
            SetK::Union(_) => "UNION ...".to_string(),
            _ => fmt_set(self),
        }
    }
}

// ---- kinds, comparison, equality ----
fn kind_name(v: &Value) -> &'static str {
    match v {
        Value::Bool(_) => "boolean",
        Value::Int(_) => "integer",
        Value::Str(_) => "string",
        Value::Model(_) => "model value",
        Value::Tuple(_) => "tuple",
        Value::Record(_) => "record",
        Value::Fcn(_) => "function",
        Value::Set(_) => "set",
        _ => "operator",
    }
}
#[cold]
fn cmp_fail<X>(a: &Value, b: &Value) -> R<X> {
    eval_err(format!("Attempted to compare the {} {} with the {} {}", kind_name(a), fmt(a), kind_name(b), fmt(b)))
}
#[cold]
fn eq_fail<X>(a: &Value, b: &Value) -> R<X> {
    eval_err(format!("Attempted to check equality of the {} {} with the {} {}", kind_name(a), fmt(a), kind_name(b), fmt(b)))
}


fn model_cmp(m: StrId, o: &Value) -> R<Ordering> {
    if let Value::Model(x) = o {
        if m != *x && any_typed() {
            if let (Some(t1), Some(t2)) = (model_type(m), model_type(*x)) {
                if t1 != t2 {
                    return eval_err(format!("Attempted to compare the differently-typed model values {} and {}", str_of(m), str_of(*x)));
                }
            }
        }
        return Ok(m.0.cmp(&x.0));
    }
    if any_typed() && model_type(m).is_some() {
        return eval_err(format!("Attempted to compare the typed model value {} with the non-model value\n{}", str_of(m), fmt(o)));
    }
    Ok(Ordering::Less) // an untyped model value is smaller than every non-model value
}

/// Total order used for set normalization. Mirrors TLC's compareTo.
#[inline]
pub fn compare(a: &Value, b: &Value) -> R<Ordering> {
    match scalar_cmp(a, b) {
        Some(c) => Ok(c),
        None => compare_composite(a, b),
    }
}
/// `compare` past two scalars of one kind (also for a caller that has looked with `scalar_cmp` itself, as
/// the binary searches do: `compare` would look again). This only tells the kind of pair: two tuples
/// and two records (the keys of functions, the elements of sets) are what a search compares most, and
/// each has a function that calls nothing while the elements are scalars, so that it needs no frame.
/// Never inlined: as a part of `bsearch` it cost every search over scalars 20% more instructions.
#[inline(never)]
pub fn compare_composite(a: &Value, b: &Value) -> R<Ordering> {
    match (a, b) {
        (Value::Tuple(x), Value::Tuple(y)) => tuple_cmp(x, y),
        (Value::Record(x), Value::Record(y)) => record_cmp(x, y),
        _ => compare_rest(a, b),
    }
}
#[inline(never)]
fn tuple_cmp(x: &Rc<TupleV>, y: &Rc<TupleV>) -> R<Ordering> {
    if Rc::ptr_eq(x, y) {
        return Ok(Ordering::Equal);
    }
    if x.len() != y.len() {
        return Ok(x.len().cmp(&y.len()));
    }
    vals_cmp(&x.e, &y.e)
}
#[inline(never)]
fn record_cmp(x: &Rc<RecordV>, y: &Rc<RecordV>) -> R<Ordering> {
    if Rc::ptr_eq(x, y) {
        return Ok(Ordering::Equal);
    }
    let n = x.names.len();
    if n != y.names.len() {
        return Ok(n.cmp(&y.names.len()));
    }
    if !Rc::ptr_eq(&x.names, &y.names) {
        for i in 0..n {
            if x.names[i] != y.names[i] {
                return Ok(x.names[i].0.cmp(&y.names[i].0));
            }
        }
    }
    vals_cmp(&x.vals, &y.vals)
}
/// Two vectors of one length, element by element.
#[inline(always)]
fn vals_cmp(x: &[Value], y: &[Value]) -> R<Ordering> {
    for (i, (p, q)) in x.iter().zip(y).enumerate() {
        match scalar_cmp(p, q) {
            Some(Ordering::Equal) => {}
            Some(c) => return Ok(c),
            None => return vals_cmp_from(x, y, i),
        }
    }
    Ok(Ordering::Equal)
}
/// `vals_cmp` from element `from`, which is not a pair of scalars.
#[inline(never)]
fn vals_cmp_from(x: &[Value], y: &[Value], from: usize) -> R<Ordering> {
    for (p, q) in x[from..].iter().zip(&y[from..]) {
        let c = compare(p, q)?;
        if c != Ordering::Equal {
            return Ok(c);
        }
    }
    Ok(Ordering::Equal)
}
fn compare_rest(a: &Value, b: &Value) -> R<Ordering> {
    match (a, b) {
        (Value::Int(x), Value::Int(y)) => Ok(x.cmp(y)),
        (Value::Str(x), Value::Str(y)) => Ok(x.0.cmp(&y.0)),
        (Value::Bool(x), Value::Bool(y)) => Ok(x.cmp(y)),
        (Value::Model(m), _) => model_cmp(*m, b),
        (_, Value::Model(m)) => Ok(model_cmp(*m, a)?.reverse()),
        (Value::Int(_), _) | (Value::Str(_), _) | (Value::Bool(_), _) => cmp_fail(a, b),
        (Value::Set(x), Value::Set(y)) => {
            if let (SetK::Inf(i), SetK::Inf(j)) = (&x.k, &y.k) {
                return Ok((*i as u8).cmp(&(*j as u8)));
            }
            if matches!(x.k, SetK::Inf(_)) || matches!(y.k, SetK::Inf(_)) {
                let (u, o) = if matches!(x.k, SetK::Inf(_)) { (x, y) } else { (y, x) };
                return eval_err(format!("Attempted to compare overridden value {} with non-overridden value:\n{}", fmt_set(u), fmt_set(o)));
            }
            if Rc::ptr_eq(x, y) {
                return Ok(Ordering::Equal);
            }
            // TLC (KSubsetValue.compareTo): k-subsets of the same infinite base are ordered by k
            if let (SetK::KSubset(k1, b1), SetK::KSubset(k2, b2)) = (&x.k, &y.k) {
                if let (SetK::Inf(i), SetK::Inf(j)) = (&b1.k, &b2.k) {
                    if i == j && k1 != k2 {
                        return Ok(k1.cmp(k2));
                    }
                }
            }
            let (x, y) = (x.elems()?, y.elems()?);
            if x.len() != y.len() {
                return Ok(x.len().cmp(&y.len()));
            }
            for i in 0..x.len() {
                let c = compare(&x[i], &y[i])?;
                if c != Ordering::Equal {
                    return Ok(c);
                }
            }
            Ok(Ordering::Equal)
        }
        (Value::Set(_), _) => cmp_fail(a, b),
        (Value::Tuple(x), Value::Tuple(y)) => tuple_cmp(x, y),
        (Value::Record(x), Value::Record(y)) => record_cmp(x, y),
        (Value::Tuple(_) | Value::Record(_) | Value::Fcn(_), Value::Tuple(_) | Value::Record(_) | Value::Fcn(_)) => fcn_cmp(a, b),
        _ => cmp_fail(a, b),
    }
}

fn fcn_cmp(a: &Value, b: &Value) -> R<Ordering> {
    let (da, db) = (domain_elems(a)?, domain_elems(b)?);
    if da.len() != db.len() {
        return Ok(da.len().cmp(&db.len()));
    }
    let (va, vb) = (fcn_values(a)?, fcn_values(b)?);
    for i in 0..da.len() {
        let c = compare(&da[i], &db[i])?;
        if c != Ordering::Equal {
            return Ok(c);
        }
    }
    for i in 0..da.len() {
        let c = compare(&va[i], &vb[i])?;
        if c != Ordering::Equal {
            return Ok(c);
        }
    }
    Ok(Ordering::Equal)
}

fn model_eq(m: StrId, o: &Value) -> R<bool> {
    if let Value::Model(x) = o {
        if m == *x {
            return Ok(true);
        }
        if let (Some(t1), Some(t2)) = (model_type(m), model_type(*x)) {
            if t1 != t2 {
                return eval_err(format!("Attempted to check equality of the differently-typed model values {} and {}", str_of(m), str_of(*x)));
            }
        }
        return Ok(false);
    }
    if model_type(m).is_some() {
        return eval_err(format!("Attempted to check equality of typed model value {} and non-model value\n{}", str_of(m), fmt(o)));
    }
    Ok(false)
}

#[inline]
pub fn val_eq(a: &Value, b: &Value) -> R<bool> {
    match scalar_cmp(a, b) {
        Some(c) => Ok(c == Ordering::Equal),
        None => val_eq_composite(a, b),
    }
}
/// `val_eq` past two scalars of one kind.
fn val_eq_composite(a: &Value, b: &Value) -> R<bool> {
    match (a, b) {
        (Value::Int(x), Value::Int(y)) => Ok(x == y),
        (Value::Str(x), Value::Str(y)) => Ok(x == y),
        (Value::Bool(x), Value::Bool(y)) => Ok(x == y),
        (Value::Model(m), _) => model_eq(*m, b),
        (_, Value::Model(m)) => model_eq(*m, a),
        (Value::Int(_) | Value::Str(_) | Value::Bool(_) | Value::Undef, _) => eq_fail(a, b),
        (_, Value::Int(_) | Value::Str(_) | Value::Bool(_) | Value::Undef) => eq_fail(a, b),
        (Value::Set(x), Value::Set(y)) => set_eq(x, y),
        (Value::Set(_), _) => eq_fail(a, b),
        (Value::Tuple(x), Value::Tuple(y)) => {
            if Rc::ptr_eq(x, y) {
                return Ok(true);
            }
            if x.len() != y.len() {
                return Ok(false);
            }
            for i in 0..x.len() {
                if !val_eq(&x[i], &y[i])? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        (Value::Record(x), Value::Record(y)) => {
            if Rc::ptr_eq(x, y) {
                return Ok(true);
            }
            let n = x.names.len();
            if n != y.names.len() {
                return Ok(false);
            }
            if !Rc::ptr_eq(&x.names, &y.names) && x.names[..] != y.names[..] {
                return Ok(false);
            }
            for i in 0..n {
                if !val_eq(&x.vals[i], &y.vals[i])? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        (Value::Fcn(x), Value::Fcn(y)) => {
            if Rc::ptr_eq(x, y) {
                return Ok(true);
            }
            let n = x.dom.len();
            if n != y.dom.len() {
                return Ok(false);
            }
            if !Rc::ptr_eq(&x.dom, &y.dom) {
                for i in 0..n {
                    if !val_eq(&x.dom[i], &y.dom[i])? {
                        return Ok(false);
                    }
                }
            }
            for i in 0..n {
                if !val_eq(&x.vals[i], &y.vals[i])? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        (Value::Tuple(_) | Value::Record(_) | Value::Fcn(_), Value::Tuple(_) | Value::Record(_) | Value::Fcn(_)) => Ok(false), // canonical forms differ
        (Value::Closure(x), Value::Closure(y)) if Rc::ptr_eq(x, y) => Ok(true),
        (Value::DefRef(x), Value::DefRef(y)) if Rc::ptr_eq(x, y) => Ok(true),
        (Value::LazyFcn(x), Value::LazyFcn(y)) if Rc::ptr_eq(x, y) => Ok(true),
        _ => eq_fail(a, b),
    }
}

pub fn set_eq(a: &Rc<SetV>, b: &Rc<SetV>) -> R<bool> {
    if Rc::ptr_eq(a, b) {
        return Ok(true);
    }
    if let (SetK::Interval(l1, h1), SetK::Interval(l2, h2)) = (&a.k, &b.k) {
        let (s1, s2) = ((h1 - l1 + 1).max(0), (h2 - l2 + 1).max(0));
        return Ok(s1 == s2 && (s1 == 0 || l1 == l2));
    }
    // SUBSET A = SUBSET B exactly when A = B: no need to build either (they may be too large to)
    if let (SetK::Subset(x), SetK::Subset(y)) = (&a.k, &b.k) {
        return set_eq(x, y);
    }
    let (ea, eb) = (a.enumerable(), b.enumerable());
    if !ea || !eb {
        if let (SetK::Inf(x), SetK::Inf(y)) = (&a.k, &b.k) {
            return Ok(x == y);
        }
        // TLC (KSubsetValue.equals): two non-empty k-subset values are equal iff k and the base sets are
        if let (SetK::KSubset(k1, b1), SetK::KSubset(k2, b2)) = (&a.k, &b.k) {
            if *k1 > 0 && *k2 > 0 {
                return Ok(k1 == k2 && set_eq(b1, b2)?);
            }
        }
        // sets of records over the same fields with equal component sets
        if let (SetK::RecSet(n1, s1), SetK::RecSet(n2, s2)) = (&a.k, &b.k) {
            if n1 == n2 {
                let mut all = true;
                for (x, y) in s1.iter().zip(s2.iter()) {
                    if !set_eq(x, y)? {
                        all = false;
                        break;
                    }
                }
                if all {
                    return Ok(true);
                }
            }
        }
        if ea != eb {
            return Ok(false);
        }
        return eval_err("Attempted to check equality of two non-enumerable sets.".into());
    }
    let (x, y) = (a.elems()?, b.elems()?);
    if x.len() != y.len() {
        return Ok(false);
    }
    for i in 0..x.len() {
        if !val_eq(&x[i], &y[i])? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `compare` for two scalars of the same kind, without a call; None for everything else.
#[inline(always)]
pub fn scalar_cmp(a: &Value, b: &Value) -> Option<Ordering> {
    match (a, b) {
        (Value::Int(x), Value::Int(y)) => Some(x.cmp(y)),
        (Value::Str(x), Value::Str(y)) => Some(x.0.cmp(&y.0)),
        (Value::Bool(x), Value::Bool(y)) => Some(x.cmp(y)),
        (Value::Model(x), Value::Model(y)) if !any_typed() => Some(x.0.cmp(&y.0)),
        _ => None,
    }
}

pub fn bsearch(arr: &[Value], v: &Value) -> R<Option<usize>> {
    // A number among numbers, a model value among model values, a string among strings: the keys of
    // most functions and the elements of most sets. The same steps as below without telling the kinds
    // of the two values at each; at an element of another kind the search starts again below, where
    // it takes these steps once more and then goes on.
    macro_rules! among {
        ($kind:ident, $x:expr) => {{
            let (mut lo, mut hi) = (0isize, arr.len() as isize - 1);
            while lo <= hi {
                let mid = (lo + hi) >> 1;
                let Value::$kind(y) = &arr[mid as usize] else {
                    return bsearch_any(arr, v);
                };
                match y.cmp($x) {
                    Ordering::Equal => return Ok(Some(mid as usize)),
                    Ordering::Less => lo = mid + 1,
                    Ordering::Greater => hi = mid - 1,
                }
            }
            Ok(None)
        }};
    }
    match v {
        Value::Int(x) => among!(Int, x),
        Value::Model(x) if !any_typed() => among!(Model, x),
        Value::Str(x) => among!(Str, x),
        _ => bsearch_any(arr, v),
    }
}
fn bsearch_any(arr: &[Value], v: &Value) -> R<Option<usize>> {
    let (mut lo, mut hi) = (0isize, arr.len() as isize - 1);
    while lo <= hi {
        let mid = (lo + hi) >> 1;
        let c = match scalar_cmp(&arr[mid as usize], v) {
            Some(c) => c,
            None => compare_composite(&arr[mid as usize], v)?,
        };
        match c {
            Ordering::Equal => return Ok(Some(mid as usize)),
            Ordering::Less => lo = mid + 1,
            Ordering::Greater => hi = mid - 1,
        }
    }
    Ok(None)
}

/// Stable sort with a fallible comparator: the first comparison error is reported.
pub fn try_sort_by<T>(a: &mut [T], mut f: impl FnMut(&T, &T) -> R<Ordering>) -> R<()> {
    let mut error: Option<Box<Fail>> = None;
    a.sort_by(|x, y| {
        if error.is_some() {
            return Ordering::Equal;
        }
        match f(x, y) {
            Ok(o) => o,
            Err(e) => {
                error = Some(e);
                Ordering::Equal
            }
        }
    });
    match error {
        Some(e) => Err(e),
        None => Ok(()),
    }
}

pub fn sort_dedup(mut a: Vec<Value>) -> R<Vec<Value>> {
    if a.len() < 2 {
        return Ok(a);
    }
    let mut sorted = true;
    for i in 1..a.len() {
        if compare(&a[i - 1], &a[i])? != Ordering::Less {
            sorted = false;
            break;
        }
    }
    if sorted {
        return Ok(a);
    }
    try_sort_by(&mut a, compare)?;
    let mut out: Vec<Value> = Vec::with_capacity(a.len());
    for v in a {
        if let Some(last) = out.last() {
            if compare(last, &v)? == Ordering::Equal {
                continue;
            }
        }
        out.push(v);
    }
    Ok(out)
}
pub fn mk_set(elems: Vec<Value>) -> R<Value> {
    Ok(SetV::of(sort_dedup(elems)?))
}

// ---- functions ----
/// The canonical shape of a function with a given (sorted, duplicate-free) domain.
pub enum FcnShape {
    Empty,
    Tuple,
    Record(Rc<Vec<StrId>>),
    Fcn(Rc<Vec<Value>>),
}
impl FcnShape {
    pub fn of(dom: &[Value]) -> FcnShape {
        let n = dom.len();
        if n == 0 {
            return FcnShape::Empty;
        }
        match &dom[0] {
            Value::Int(1) => {
                if dom.iter().enumerate().all(|(i, d)| matches!(d, Value::Int(x) if *x == i as i64 + 1)) {
                    return FcnShape::Tuple;
                }
            }
            Value::Str(_) => {
                if dom.iter().all(|d| matches!(d, Value::Str(_))) {
                    return FcnShape::Record(Rc::new(dom.iter().map(|d| if let Value::Str(s) = d { *s } else { unreachable!() }).collect()));
                }
            }
            _ => {}
        }
        FcnShape::Fcn(Rc::new(dom.to_vec()))
    }
    /// As `of`, taking the domain: a function that is neither a tuple nor a record keeps the vector.
    pub fn of_owned(dom: Vec<Value>) -> FcnShape {
        match dom.first() {
            None => FcnShape::Empty,
            Some(Value::Int(1)) | Some(Value::Str(_)) => match FcnShape::of(&dom) {
                FcnShape::Fcn(_) => FcnShape::Fcn(Rc::new(dom)),
                sh => sh,
            },
            _ => FcnShape::Fcn(Rc::new(dom)),
        }
    }
    pub fn make(&self, vals: Vec<Value>) -> Value {
        match self {
            FcnShape::Empty => empty_tuple(),
            FcnShape::Tuple => Value::Tuple(TupleV::rc(vals)),
            FcnShape::Record(names) => Value::Record(Rc::new(RecordV::new(names.clone(), vals))),
            FcnShape::Fcn(dom) => Value::Fcn(Rc::new(FcnV::new(dom.clone(), vals))),
        }
    }
}
/// Build a function from a sorted, deduplicated domain and parallel values, in canonical form.
pub fn make_fcn(dom: &[Value], vals: Vec<Value>) -> Value {
    FcnShape::of(dom).make(vals)
}
/// As `make_fcn`, for a domain the caller no longer needs.
pub fn make_fcn_owned(dom: Vec<Value>, vals: Vec<Value>) -> Value {
    FcnShape::of_owned(dom).make(vals)
}
/// Build from unsorted pairs (the first of equal keys wins).
pub fn make_fcn_from_pairs(mut pairs: Vec<(Value, Value)>) -> R<Value> {
    // already strictly increasing (the usual case: pairs derived from a sorted domain): nothing to sort
    let mut sorted = true;
    for i in 1..pairs.len() {
        let c = match scalar_cmp(&pairs[i - 1].0, &pairs[i].0) {
            Some(c) => c,
            None => compare_composite(&pairs[i - 1].0, &pairs[i].0).unwrap_or(Ordering::Equal), // a failure is reported by the sort
        };
        if c != Ordering::Less {
            sorted = false;
            break;
        }
    }
    if sorted {
        let (dom, vals): (Vec<Value>, Vec<Value>) = pairs.into_iter().unzip();
        return Ok(make_fcn_owned(dom, vals));
    }
    try_sort_by(&mut pairs, |x, y| compare(&x.0, &y.0))?;
    let mut dom: Vec<Value> = Vec::with_capacity(pairs.len());
    let mut vals: Vec<Value> = Vec::with_capacity(pairs.len());
    for (d, v) in pairs {
        if let Some(last) = dom.last() {
            if compare(last, &d)? == Ordering::Equal {
                continue;
            }
        }
        dom.push(d);
        vals.push(v);
    }
    Ok(make_fcn(&dom, vals))
}
/// The function with the pairs of two functions, given their domains (sorted, as every domain is) and
/// values, where the first one's value stands for a key of both: what `make_fcn_from_pairs` makes of the
/// first one's pairs followed by the second's, in one merging pass instead of a sort. Only when every key
/// is an integer or every key is a string, whose order cannot fail; None otherwise.
pub fn make_fcn_merged(d0: &[Value], v0: &[Value], d1: &[Value], v1: &[Value]) -> Option<Value> {
    let ints = matches!(d0.first()?, Value::Int(_));
    if !d0.iter().chain(d1).all(|k| if ints { matches!(k, Value::Int(_)) } else { matches!(k, Value::Str(_)) }) {
        return None;
    }
    let mut dom: Vec<Value> = Vec::with_capacity(d0.len() + d1.len());
    let mut vals: Vec<Value> = Vec::with_capacity(d0.len() + d1.len());
    let (mut i, mut j) = (0, 0);
    while i < d0.len() && j < d1.len() {
        let c = scalar_cmp(&d0[i], &d1[j])?;
        if c == Ordering::Greater {
            dom.push(d1[j].clone());
            vals.push(v1[j].clone());
        } else {
            dom.push(d0[i].clone());
            vals.push(v0[i].clone());
            i += 1;
        }
        j += (c != Ordering::Less) as usize;
    }
    dom.extend_from_slice(&d0[i..]);
    vals.extend_from_slice(&v0[i..]);
    dom.extend_from_slice(&d1[j..]);
    vals.extend_from_slice(&v1[j..]);
    Some(make_fcn_owned(dom, vals))
}
pub fn make_record(names: &[StrId], vals: Vec<Value>) -> Value {
    let mut idx: Vec<usize> = (0..names.len()).collect();
    idx.sort_by_key(|&i| names[i].0);
    let mut slots: Vec<Option<Value>> = vals.into_iter().map(Some).collect();
    Value::Record(Rc::new(RecordV::new(Rc::new(idx.iter().map(|&i| names[i]).collect()), idx.iter().map(|&i| slots[i].take().unwrap()).collect())))
}
pub fn is_fcn(v: &Value) -> bool {
    matches!(v, Value::Tuple(_) | Value::Record(_) | Value::Fcn(_))
}
pub fn domain_elems(f: &Value) -> R<std::borrow::Cow<'_, [Value]>> {
    use std::borrow::Cow;
    match f {
        Value::Tuple(t) => Ok(Cow::Owned((1..=t.len() as i64).map(Value::Int).collect())),
        Value::Record(r) => Ok(Cow::Owned(r.names.iter().map(|n| Value::Str(*n)).collect())),
        Value::Fcn(f) => Ok(Cow::Borrowed(&f.dom[..])),
        _ => eval_err(format!("Attempted to compute the domain of the non-function value:\n{}", fmt(f))),
    }
}
pub fn domain_of(f: &Value) -> Option<Rc<SetV>> {
    match f {
        Value::Tuple(t) => Some(Rc::new(SetV::new(SetK::Interval(1, t.len() as i64)))),
        Value::Record(r) => Some(Rc::new(SetV::new(SetK::Enum(r.names.iter().map(|n| Value::Str(*n)).collect())))),
        Value::Fcn(f) => Some(Rc::new(SetV::new(SetK::Enum(f.dom.to_vec())))),
        _ => None,
    }
}
pub fn fcn_values(f: &Value) -> R<&[Value]> {
    match f {
        Value::Tuple(t) => Ok(t),
        Value::Record(r) => Ok(&r.vals),
        Value::Fcn(f) => Ok(&f.vals),
        _ => eval_err(format!("Attempted to apply a function operation to the non-function value:\n{}", fmt(f))),
    }
}

// ---- hashing ----
/// 64-bit fingerprint hasher (folded-multiply mixing). Equal values (as decided by `val_eq`) hash equally
/// because every value is hashed in its canonical form.
pub struct Hasher {
    h: u64,
}
const K1: u64 = 0x9E37_79B9_7F4A_7C15;
const K2: u64 = 0xD6E8_FEB8_6659_FD93;
impl Hasher {
    pub fn new() -> Hasher {
        Hasher { h: 0x243F_6A88_85A3_08D3 }
    }
    #[inline]
    pub fn add(&mut self, x: u64) {
        let m = ((self.h ^ x) as u128).wrapping_mul(K2 as u128);
        self.h = ((m as u64) ^ ((m >> 64) as u64)).wrapping_add(K1);
    }
    /// Composite values are hashed once: the result is cached in the value and mixed into the enclosing
    /// hash as a single word (unchanged parts of a state are shared between states, so most of a state is
    /// never re-hashed).
    #[inline]
    pub fn value(&mut self, v: &Value) -> R<()> {
        let w = value_word(v)?;
        self.add(w);
        Ok(())
    }
    #[inline]
    pub fn finish(&self) -> u64 {
        let mut h = self.h;
        h ^= h >> 32;
        h = h.wrapping_mul(0xD6E8_FEB8_6659_FD93);
        h ^= h >> 32;
        h = h.wrapping_mul(0xD6E8_FEB8_6659_FD93);
        h ^= h >> 32;
        h
    }
}
// The words of composite values are sums (mod 2^64) of one term per element, so that the word of a
// value changed in a few places is the old word with those terms replaced (`stepcache::delta_word`):
// - a function (tuple, record or function, whichever its domain makes it: the word does not depend on
//   which) is `fn_tag(n)` plus `entry_term(word of k, word of f[k])` for each k in its domain;
// - a set is `set_tag(n)` plus `elem_term(word of e)` for each element e.
#[inline]
fn mix_word(mut x: u64) -> u64 {
    x ^= x >> 30;
    x = x.wrapping_mul(0xBF58_476D_1CE4_E5B9);
    x ^= x >> 27;
    x = x.wrapping_mul(0x94D0_49BB_1331_11EB);
    x ^ (x >> 31)
}
#[inline]
pub fn fn_tag(n: usize) -> u64 {
    mix_word(0x0F17_C710_0000_0008 ^ ((n as u64) << 8))
}
#[inline]
pub fn set_tag(n: usize) -> u64 {
    mix_word(0x05E7_5E75_0000_0007 ^ ((n as u64) << 8))
}
/// The folded 128-bit product of `a` and `b` (as wyhash mixes two words): one multiplication.
#[inline]
fn mum(a: u64, b: u64) -> u64 {
    let m = (a as u128).wrapping_mul(b as u128);
    (m as u64) ^ ((m >> 64) as u64)
}
#[inline]
pub fn entry_term(wk: u64, wv: u64) -> u64 {
    mum(wk ^ 0xA076_1D64_78BD_642F, wv ^ 0xE703_7ED1_A0B4_28DB)
}
#[inline]
pub fn elem_term(we: u64) -> u64 {
    mum(we ^ 0x8EBC_6AF0_9C88_C6E3, 0x5899_65CC_7537_4CC3)
}
/// The words of an integer and a string (as `value_word` has them).
#[inline]
pub fn int_word(i: i64) -> u64 {
    1 ^ ((i as u64) << 4)
}
#[inline]
pub fn str_word(s: StrId) -> u64 {
    str_hash(s).rotate_left(5) ^ 4
}
/// The 64-bit word that stands for a value in a hash: a tagged scalar, or the (cached) word of a
/// composite (see `fn_tag`). It depends only on the content of the value.
#[inline]
pub fn value_word(v: &Value) -> R<u64> {
    Ok(match v {
        Value::Int(i) => int_word(*i),
        Value::Bool(b) => {
            if *b {
                3
            } else {
                2
            }
        }
        Value::Str(s) => str_word(*s),
        Value::Model(m) => str_hash(*m).rotate_left(11) ^ 9,
        Value::Tuple(t) => {
            let c = t.h.get();
            if c != 0 {
                c
            } else {
                composite_word(v)?
            }
        }
        Value::Record(r) => {
            let c = r.h.get();
            if c != 0 {
                c
            } else {
                composite_word(v)?
            }
        }
        Value::Fcn(f) => {
            let c = f.h.get();
            if c != 0 {
                c
            } else {
                composite_word(v)?
            }
        }
        _ => composite_word(v)?,
    })
}
#[inline(never)]
fn composite_word(v: &Value) -> R<u64> {
    let mut hh = Hasher::new();
    hh.composite(v)?;
    Ok(hh.h)
}
impl Hasher {
    /// Hashes a composite value once (the result is cached in the value) and leaves its word in `self.h`.
    fn composite(&mut self, v: &Value) -> R<()> {
        self.h = 0;
        match v {
            Value::Tuple(t) => {
                let mut c = t.h.get();
                if c == 0 {
                    let mut w = fn_tag(t.len());
                    for (i, x) in t.iter().enumerate() {
                        w = w.wrapping_add(entry_term(int_word(i as i64 + 1), value_word(x)?));
                    }
                    c = w;
                    t.h.set(c);
                }
                self.h = c;
            }
            Value::Record(r) => {
                let mut c = r.h.get();
                if c == 0 {
                    let mut w = fn_tag(r.names.len());
                    for i in 0..r.names.len() {
                        w = w.wrapping_add(entry_term(str_word(r.names[i]), value_word(&r.vals[i])?));
                    }
                    c = w;
                    r.h.set(c);
                }
                self.h = c;
            }
            Value::Set(s) => {
                let mut c = s.h.get();
                if c == 0 {
                    let mut w;
                    if let SetK::Interval(lo, hi) = &s.k {
                        // the same as the enumerated set, without materializing it
                        let n = (hi - lo + 1).max(0);
                        w = set_tag(n as usize);
                        for i in *lo..=*hi {
                            w = w.wrapping_add(elem_term(int_word(i)));
                        }
                    } else {
                        let e = s.elems()?;
                        w = set_tag(e.len());
                        for x in e {
                            w = w.wrapping_add(elem_term(value_word(x)?));
                        }
                    }
                    c = w;
                    s.h.set(c);
                }
                self.h = c;
            }
            Value::Fcn(f) => {
                let mut c = f.h.get();
                if c == 0 {
                    let mut w = fn_tag(f.dom.len());
                    for i in 0..f.dom.len() {
                        w = w.wrapping_add(entry_term(value_word(&f.dom[i])?, value_word(&f.vals[i])?));
                    }
                    c = w;
                    f.h.set(c);
                }
                self.h = c;
            }
            _ => return eval_err("Attempted to fingerprint a non-value (operator or lazy function).".into()),
        }
        Ok(())
    }
}

// ---- printing (TLC format) ----
fn fmt_str(s: &str, o: &mut String) {
    o.push('"');
    for ch in s.chars() {
        match ch {
            '\\' => o.push_str("\\\\"),
            '"' => o.push_str("\\\""),
            '\n' => o.push_str("\\n"),
            '\t' => o.push_str("\\t"),
            '\r' => o.push_str("\\r"),
            '\x0c' => o.push_str("\\f"),
            c => o.push(c),
        }
    }
    o.push('"');
}
/// TLC's test for a field name (FcnRcdValue.isName): letters, digits and `_` with at least one letter, and
/// not the start of a fairness operator. A function whose keys are all such strings prints as a record.
fn is_ident(s: &str) -> bool {
    s.chars().all(|c| c.is_alphanumeric() || c == '_')
        && s.chars().any(|c| c.is_alphabetic())
        && !(s.chars().count() > 3 && (s.starts_with("WF_") || s.starts_with("SF_")))
}

thread_local! {
    static FMT_ERR: std::cell::RefCell<Option<Box<Fail>>> = const { std::cell::RefCell::new(None) };
}
/// Like `fmt`, but reports an error raised while enumerating a lazy set that has to be printed
/// (the TypeScript `fmt` throws in that case).
pub fn fmt_checked(v: &Value) -> R<String> {
    FMT_ERR.with(|c| *c.borrow_mut() = None);
    let s = fmt(v);
    match FMT_ERR.with(|c| c.borrow_mut().take()) {
        Some(e) => Err(e),
        None => Ok(s),
    }
}

pub fn fmt(v: &Value) -> String {
    let mut o = String::new();
    fmt_into(v, &mut o);
    o
}
pub fn fmt_set(s: &SetV) -> String {
    let mut o = String::new();
    fmt_set_into(s, &mut o);
    o
}
fn join(items: &[Value], sep: &str, o: &mut String) {
    for (i, x) in items.iter().enumerate() {
        if i > 0 {
            o.push_str(sep);
        }
        fmt_into(x, o);
    }
}
fn fmt_set_into(s: &SetV, o: &mut String) {
    // TLC prints these sets by their elements when they are few: SUBSET S when S has fewer than 7
    // elements (SubsetValue.toString), the others when they have fewer than 2000 (TLCGlobals.enumBound)
    let few = match &s.k {
        SetK::Subset(b) => b.enumerable() && b.size().map_or(false, |n| n < 7),
        SetK::FcnSet(..) | SetK::RecSet(..) | SetK::Cross(_) => s.enumerable() && s.size().map_or(false, |n| n < 2000),
        _ => false,
    };
    if few {
        if let Ok(e) = s.elems() {
            o.push('{');
            join(e, ", ", o);
            o.push('}');
            return;
        }
    }
    match &s.k {
        SetK::Enum(e) => {
            o.push('{');
            join(e, ", ", o);
            o.push('}');
        }
        // (TLC: the empty interval is printed as the empty set)
        SetK::Interval(lo, hi) if hi < lo => o.push_str("{}"),
        SetK::Interval(lo, hi) => {
            o.push_str(&format!("{}..{}", lo, hi));
        }
        SetK::Subset(b) => {
            o.push_str("SUBSET ");
            // (TLC's ParenthesizedSubset: an interval, and a union, intersection or difference it does not enumerate)
            let paren = matches!(b.k, SetK::Interval(..)) || (matches!(b.k, SetK::Cup(..) | SetK::Cap(..) | SetK::Diff(..)) && !b.enumerable());
            if paren {
                o.push('(');
            }
            fmt_set_into(b, o);
            if paren {
                o.push(')');
            }
        }
        SetK::FcnSet(d, r) => {
            o.push('[');
            fmt_set_into(d, o);
            o.push_str(" -> ");
            fmt_set_into(r, o);
            o.push(']');
        }
        SetK::RecSet(names, sets) => {
            o.push('[');
            for i in 0..names.len() {
                if i > 0 {
                    o.push_str(", ");
                }
                o.push_str(&str_of(names[i]));
                o.push_str(": ");
                fmt_set_into(&sets[i], o);
            }
            o.push(']');
        }
        SetK::Cross(sets) => {
            o.push('(');
            for (i, x) in sets.iter().enumerate() {
                if i > 0 {
                    o.push_str(" \\X ");
                }
                fmt_set_into(x, o);
            }
            o.push(')');
        }
        SetK::Seq(b) => {
            o.push_str("Seq(");
            fmt_set_into(b, o);
            o.push(')');
        }
        SetK::Inf(k) => o.push_str(match k {
            Inf::Nat => "Nat",
            Inf::Int => "Int",
            Inf::Real => "Real",
            Inf::String => "STRING",
        }),
        SetK::Any => o.push_str("Any"),
        SetK::KSubset(0, _) => o.push_str("{{}}"),
        SetK::KSubset(k, b) => {
            o.push_str(&format!("kSubset({}, ", k));
            fmt_set_into(b, o);
            o.push(')');
        }
        _ => {
            if s.is_derived() && s.enumerable() {
                match s.elems() {
                    Ok(e) => {
                        o.push('{');
                        join(e, ", ", o);
                        o.push('}');
                        return;
                    }
                    Err(e) => FMT_ERR.with(|c| {
                        let mut c = c.borrow_mut();
                        if c.is_none() {
                            *c = Some(e);
                        }
                    }),
                }
            }
            o.push_str(&s.desc());
        }
    }
}
pub fn fmt_into(v: &Value, o: &mut String) {
    match v {
        Value::Undef => o.push_str("<undefined>"),
        Value::Int(i) => o.push_str(&i.to_string()),
        Value::Bool(b) => o.push_str(if *b { "TRUE" } else { "FALSE" }),
        Value::Str(s) => fmt_str(&str_of(*s), o),
        Value::Model(m) => o.push_str(&str_of(*m)),
        Value::Tuple(t) => {
            o.push_str("<<");
            join(t, ", ", o);
            o.push_str(">>");
        }
        Value::Record(r) => {
            // [a |-> 1] only when every key is a name; otherwise ("72" :> 1 @@ ...), as TLC prints it
            let names: Vec<_> = r.names.iter().map(|n| str_of(*n)).collect();
            let rec = names.iter().all(|n| is_ident(n));
            o.push(if rec { '[' } else { '(' });
            for (i, n) in names.iter().enumerate() {
                if i > 0 {
                    o.push_str(if rec { ", " } else { " @@ " });
                }
                if rec {
                    o.push_str(n);
                } else {
                    fmt_str(n, o);
                }
                o.push_str(if rec { " |-> " } else { " :> " });
                fmt_into(&r.vals[i], o);
            }
            o.push(if rec { ']' } else { ')' });
        }
        Value::Fcn(f) => {
            o.push('(');
            for i in 0..f.dom.len() {
                if i > 0 {
                    o.push_str(" @@ ");
                }
                fmt_into(&f.dom[i], o);
                o.push_str(" :> ");
                fmt_into(&f.vals[i], o);
            }
            o.push(')');
        }
        Value::Set(s) => fmt_set_into(s, o),
        Value::Closure(c) => o.push_str(&format!("<operator {}>", c.name)),
        Value::DefRef(d) => o.push_str(&format!("<operator {}>", d.def.name)),
        Value::LazyFcn(_) => o.push_str("<lazy function>"),
        Value::Thunk(_) => o.push_str("<operator>"),
    }
}
