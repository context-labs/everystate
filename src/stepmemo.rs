//! Action properties and invariants in a search on ids.
//!
//! An action property `[A]_v` is looked at on every step of the search, also a step to a state seen
//! before, and an invariant on every new state. Evaluating them each time costs more than finding the
//! step did, yet most read a few variables only and so see the same values again and again.
//! `StepMemo` remembers, by the ids of the values a property reads (`hashcons`), the combinations for
//! which it was found to hold; a step with such a combination is not evaluated. An invariant is
//! taken conjunct by conjunct (`conjuncts`), each with a memo of its own, and a conjunct that reads
//! nothing a step changed holds after it because it held before. What a predicate reads is told from
//! its text (`Reads`).
use crate::ast::{Bound, DefNode, LetDef, LocalDef, Node, Param, Res, E, K, N};
use crate::eval::{base_of, Bind, Evaluator, C};
use crate::hashcons::{Id, NOT_INTERNED};
use crate::intern::Name;
use crate::model::Pred;
use crate::modules::Def;
use crate::value::Value;
use std::collections::{HashMap, HashSet};
use std::hash::Hasher;
use std::rc::Rc;

/// A set of combinations of ids, all of one length. The ids are kept side by side in arrays, and a
/// table with open addressing holds the number of each combination, so one costs four bytes per id and
/// eight to sixteen for the table, where a set of vectors took some 60 and an allocation for each.
/// Every worker has its own memos, and a model can have many.
#[derive(Default)]
struct Keys {
    /// the combinations, one after the other, `CHUNK` to an array (an array that grew would be copied
    /// again and again, and the allocator keeps what was left behind for a while)
    ids: Vec<Vec<Id>>,
    /// by hash: the number of a combination + 1, 0 for none; a power of two long, at most half taken
    index: Vec<u32>,
    len: usize,
}
impl Keys {
    const CHUNK: usize = 1 << 10;
    fn len(&self) -> usize {
        self.len
    }
    fn is_empty(&self) -> bool {
        self.len == 0
    }
    #[inline]
    fn hash(key: &[Id]) -> usize {
        let mut h = crate::codec::Fx::default();
        for &x in key {
            h.write_u32(x);
        }
        h.finish() as usize
    }
    /// Where `key` is in the index, or the free place it would go to.
    #[inline]
    fn find(&self, key: &[Id]) -> (usize, bool) {
        let (n, mask) = (key.len(), self.index.len() - 1);
        let mut i = Self::hash(key) & mask;
        loop {
            let c = self.index[i] as usize;
            if c == 0 {
                return (i, false);
            }
            // (a loop: the combinations are a few ids long, and comparing slices is a call)
            let at = (c - 1) % Self::CHUNK * n;
            if self.ids[(c - 1) / Self::CHUNK][at..at + n].iter().zip(key).all(|(a, b)| a == b) {
                return (i, true);
            }
            i = (i + 1) & mask;
        }
    }
    #[inline]
    fn contains(&self, key: &[Id]) -> bool {
        // (a predicate that reads no variable has the one combination)
        if self.len == 0 || key.is_empty() {
            return self.len > 0;
        }
        self.find(key).1
    }
    fn insert(&mut self, key: &[Id]) {
        let n = key.len();
        if n == 0 {
            self.len = 1;
            return;
        }
        if (self.len + 1) * 2 > self.index.len() {
            let mask = (self.index.len() * 2).max(16) - 1;
            self.index.clear();
            self.index.resize(mask + 1, 0);
            for (c, k) in self.ids.iter().flat_map(|a| a.chunks_exact(n)).enumerate() {
                let mut i = Self::hash(k) & mask;
                while self.index[i] != 0 {
                    i = (i + 1) & mask;
                }
                self.index[i] = c as u32 + 1;
            }
        }
        let (i, found) = self.find(key);
        if !found {
            if self.len % Self::CHUNK == 0 {
                self.ids.push(Vec::with_capacity(Self::CHUNK * n));
            }
            self.ids[self.len / Self::CHUNK].extend_from_slice(key);
            self.len += 1;
            self.index[i] = self.len as u32;
        }
    }
}

pub(crate) struct StepMemo {
    /// the variables `v` reads
    sub: Vec<u32>,
    /// the variables `A` reads in the first state of a step, and in the second
    cur: Vec<u32>,
    nxt: Vec<u32>,
    /// how many combinations each of the two sets may hold
    max: usize,
    /// the combinations for which `A` is true
    holds: Keys,
    /// those (followed by the ids of `sub`) for which `A` is false and `v` has a value: a step that
    /// leaves `v` alone then satisfies the property. (TLC evaluates `A` first, so an error in `A` is
    /// reported also on such a step: only combinations that were evaluated are known.)
    quiet: Keys,
    /// the combination of the step last asked about; `keyed`: it has one
    key: Vec<Id>,
    keyed: bool,
    /// steps asked about and steps known since the last look at the two, steps not to ask about until
    /// the next try, and how many that will be after another try that did not pay
    asked: u32,
    hits: u32,
    pause: u64,
    wait: u64,
    /// (EVERYSTATE_EVAL_STATS: the same two counts, before the last look)
    total: (u64, u64),
    /// (EVERYSTATE_EVAL_STATS: a conjunct of an invariant: the steps that changed nothing it reads)
    same: u64,
}
impl StepMemo {
    /// The combinations remembered for all the action properties of a model, in each of the two sets:
    /// a property has its share, and a step with a combination beyond it is evaluated.
    const ROOM: usize = 1 << 18;
    /// Every so many steps: when fewer than one in eight was known, the combinations are dropped and
    /// the property is evaluated on every step for a while (twice as long after each such try).
    const WINDOW: u32 = 1 << 13;

    /// None when what the property reads cannot be told, or evaluating it twice might not give the same.
    /// `props`: how many action properties the model has.
    pub(crate) fn of(ev: &Evaluator, p: &Pred, nvars: usize, props: usize) -> Option<StepMemo> {
        let E::Op(K::BoxAct, a) = &p.e.e else { return None };
        let reads = |n: N| {
            let mut r = Reads { ev, seen: HashSet::new(), under: HashMap::new(), keep: vec![], bound: vec![], entry: false, params: (&[], vec![]), out: [vec![false; nvars], vec![false; nvars]], left: 100_000, for_coi: false };
            let list = |m: &[bool]| m.iter().enumerate().filter(|x| *x.1).map(|x| x.0 as u32).collect::<Vec<u32>>();
            r.expr(n, false, &p.ctx).then(|| (list(&r.out[0]), list(&r.out[1])))
        };
        let ((cur, nxt), (sub, primed)) = (reads(&a[0])?, reads(&a[1])?);
        if !primed.is_empty() {
            return None;
        }
        Some(Self::new(sub, cur, nxt, props))
    }
    fn new(sub: Vec<u32>, cur: Vec<u32>, nxt: Vec<u32>, props: usize) -> StepMemo {
        StepMemo { sub, cur, nxt, max: (Self::ROOM / props.max(1)).max(1 << 10), holds: Keys::default(), quiet: Keys::default(), key: vec![], keyed: false, asked: 0, hits: 0, pause: 0, wait: Self::WINDOW as u64, total: (0, 0), same: 0 }
    }
    /// For a predicate on one state (a conjunct of an invariant), asked about the state a step leads
    /// to. None as for `of`. `props`: how many such predicates the model has.
    pub(crate) fn of_state(ev: &Evaluator, e: N, ctx: &C, nvars: usize, props: usize) -> Option<StepMemo> {
        let mut r = Reads { ev, seen: HashSet::new(), under: HashMap::new(), keep: vec![], bound: vec![], entry: false, params: (&[], vec![]), out: [vec![false; nvars], vec![false; nvars]], left: 100_000, for_coi: false };
        if !r.expr(e, false, ctx) || r.out[1].contains(&true) {
            return None;
        }
        let reads = r.out[0].iter().enumerate().filter(|x| *x.1).map(|x| x.0 as u32).collect();
        Some(Self::new(vec![], vec![], reads, props))
    }
    /// `known` for a predicate on one state (`of_state`), in the state with ids `row` that a step from
    /// the state with ids `cur` leads to (None: an initial state). The state the step comes from
    /// satisfies the predicate, so a step that changes nothing the predicate reads keeps it.
    pub(crate) fn known_after(&mut self, cur: Option<&[Id]>, row: &[Id]) -> bool {
        if cur.is_some_and(|cur| self.nxt.iter().all(|&k| cur[k as usize] == row[k as usize] && row[k as usize] < NOT_INTERNED)) {
            self.keyed = false;
            self.same += 1;
            return true;
        }
        self.known(&[], row)
    }
    /// (of a conjunct of an invariant) It reads a variable that `row` holds as a value, without an id.
    pub(crate) fn reads_value(&self, row: &[Id]) -> bool {
        self.nxt.iter().any(|&k| row[k as usize] >= NOT_INTERNED)
    }
    /// `v` is the same in both states of the step, by the ids of what it reads.
    fn still(&self, cur: &[Id], row: &[Id]) -> bool {
        self.sub.iter().all(|&k| cur[k as usize] == row[k as usize] && cur[k as usize] < NOT_INTERNED)
    }
    /// Whether the step from the state with ids `cur` to the one with ids `row` is known to satisfy the
    /// property.
    pub(crate) fn known(&mut self, cur: &[Id], row: &[Id]) -> bool {
        self.keyed = false;
        if self.pause > 0 {
            self.pause -= 1;
            return false;
        }
        self.key.clear();
        self.key.extend(self.cur.iter().map(|&k| cur[k as usize]).chain(self.nxt.iter().map(|&k| row[k as usize])));
        if self.key.iter().any(|&x| x >= NOT_INTERNED) {
            return false;
        }
        self.keyed = true;
        let mut yes = self.holds.contains(&self.key);
        if !yes && !self.quiet.is_empty() && self.still(cur, row) {
            let n = self.key.len();
            self.key.extend(self.sub.iter().map(|&k| cur[k as usize]));
            yes = self.quiet.contains(&self.key);
            self.key.truncate(n);
        }
        self.asked += 1;
        self.hits += yes as u32;
        if self.asked == Self::WINDOW {
            if self.hits < Self::WINDOW / 8 {
                (self.holds, self.quiet) = Default::default();
                self.pause = self.wait;
                self.wait = self.wait.saturating_mul(2);
            } else {
                self.wait = Self::WINDOW as u64;
            }
            self.total = (self.total.0 + self.asked as u64, self.total.1 + self.hits as u64);
            (self.asked, self.hits) = (0, 0);
        }
        yes
    }
    /// The step `known` was last asked about satisfies the property: with `A` true (`a`), or with `A`
    /// false and `v` the same in both states.
    pub(crate) fn note(&mut self, a: bool, cur: &[Id], row: &[Id]) {
        if !self.keyed || self.pause > 0 {
            return;
        }
        if a {
            if self.holds.len() < self.max {
                self.holds.insert(&self.key);
            }
        } else if self.quiet.len() < self.max && self.still(cur, row) {
            let n = self.key.len();
            self.key.extend(self.sub.iter().map(|&k| cur[k as usize]));
            self.quiet.insert(&self.key);
            self.key.truncate(n);
        }
    }
    pub(crate) fn report(&self) -> String {
        let (asked, hits) = (self.total.0 + self.asked as u64, self.total.1 + self.hits as u64);
        format!("reads {} + {} variables, {} in the subscript; {} steps asked about, {} known; {} + {} combinations", self.cur.len(), self.nxt.len(), self.sub.len(), asked, hits, self.holds.len(), self.quiet.len())
    }
    /// (of a conjunct of an invariant)
    pub(crate) fn report_state(&self) -> String {
        let (asked, hits) = (self.total.0 + self.asked as u64, self.total.1 + self.hits as u64);
        format!("reads {} variables; {} states unchanged in them, {} asked about, {} known; {} combinations", self.nxt.len(), self.same, asked, hits, self.holds.len())
    }
}

/// The conjuncts of the predicate `e`, in the order they are evaluated in: a conjunction is taken
/// apart, also behind the name of a definition without parameters. `e` holds exactly when all of them
/// do, and evaluating them in turn up to the first that does not hold is evaluating `e`.
pub(crate) fn conjuncts(ev: &Evaluator, e: N, ctx: &C, depth: u32, out: &mut Vec<(N, C)>) {
    match &e.e {
        E::Op(K::And, a) if depth < 64 => {
            for c in a {
                conjuncts(ev, c, ctx, depth + 1, out);
            }
        }
        E::App { args, r, .. } if depth < 64 && args.is_empty() && matches!(r.get(), Res::Def(_)) => match ev.expand_app(e, ctx) {
            Ok(Some((body, c))) => conjuncts(ev, body, &c, depth + 1, out),
            _ => out.push((e, ctx.clone())),
        },
        _ => out.push((e, ctx.clone())),
    }
}

/// Collects `(unprimed_vars, primed_vars)` referenced by `e` under `ctx` for cone-of-influence
/// slicing (`explain.rs`). Skips `UNCHANGED` and `v' = v` frame clauses so unchanged variables do
/// not pollute the slice.
pub(crate) fn coi_reads(ev: &Evaluator, e: N, ctx: &C, nvars: usize) -> Option<(Vec<u32>, Vec<u32>)> {
    let mut r = Reads {
        ev,
        seen: HashSet::new(),
        under: HashMap::new(),
        keep: vec![],
        bound: vec![],
        entry: false,
        params: (&[], vec![]),
        out: [vec![false; nvars], vec![false; nvars]],
        left: 100_000,
        for_coi: true,
    };
    let list = |m: &[bool]| m.iter().enumerate().filter(|x| *x.1).map(|x| x.0 as u32).collect::<Vec<u32>>();
    r.expr(e, false, ctx).then(|| (list(&r.out[0]), list(&r.out[1])))
}

fn plain_var_idx(n: &Node) -> Option<usize> {
    match &n.e {
        E::App { args, r, .. } if args.is_empty() => match r.get() {
            Res::Decl(d) if d.is_var => usize::try_from(d.idx.get()).ok(),
            _ => None,
        },
        _ => None,
    }
}

fn primed_var_idx(n: &Node) -> Option<usize> {
    match &n.e {
        E::Op(K::Prime, a) if a.len() == 1 => plain_var_idx(&a[0]),
        _ => None,
    }
}

fn is_self_frame(a: &[Node]) -> bool {
    a.len() == 2
        && ((primed_var_idx(&a[0]).is_some() && primed_var_idx(&a[0]) == plain_var_idx(&a[1]))
            || (primed_var_idx(&a[1]).is_some() && primed_var_idx(&a[1]) == plain_var_idx(&a[0])))
}

/// Which variables evaluating an expression on a step may read: `out[0]` in the first state, `out[1]`
/// in the second. It follows what the evaluator would: definitions, the substitutions of an instance,
/// and what the names of a context stand for.
struct Reads<'a> {
    ev: &'a Evaluator,
    /// what was looked at, by address: (definition or binding, under a prime, context)
    seen: HashSet<(usize, bool, usize)>,
    /// A definition with parameters (by address, and context), looked at outside a prime: which of its
    /// parameters it reads under one, as `Monotonic(x) == x' >= x` does. The argument is then read in
    /// the second state too, where the definition is used. None while the definition is looked at.
    under: HashMap<(usize, usize), Option<Vec<bool>>>,
    /// the contexts made here (an address in `seen` is not used again while they live)
    keep: Vec<C>,
    /// the bound variables in scope: a prime leaves their values alone
    bound: Vec<Name>,
    /// the text being looked at (the body of a definition, say) is all under a prime
    entry: bool,
    /// the parameters of the definition being looked at, and those read under a prime so far
    params: (&'static [Param], Vec<bool>),
    out: [Vec<bool>; 2],
    /// expressions it may still look at
    left: u32,
    /// cone-of-influence mode: skip frame clauses (`UNCHANGED`, `v' = v`) and accept effectful builtins
    for_coi: bool,
}
fn at(c: &C) -> usize {
    c.as_ref().map_or(0, |c| Rc::as_ptr(c) as usize)
}
impl Reads<'_> {
    /// False when it cannot be told, or the expression has an operator that does not give the same
    /// every time (`compile::same_again`).
    fn expr(&mut self, n: N, primed: bool, ctx: &C) -> bool {
        if self.left == 0 {
            return false;
        }
        self.left -= 1;
        match &n.e {
            E::Op(K::Prime, a) => self.expr(&a[0], true, ctx),
            E::Op(K::Unchanged, _) if self.for_coi => true,
            E::Op(K::Eq, a) if self.for_coi && !primed && is_self_frame(a) => true,
            E::Op(K::Unchanged, a) => !primed && self.expr(&a[0], false, ctx) && self.expr(&a[0], true, ctx),
            E::Op(K::BoxAct | K::AngleAct, a) => !primed && self.expr(&a[0], false, ctx) && self.expr(&a[1], false, ctx) && self.expr(&a[1], true, ctx),
            E::Op(K::Enabled | K::Cdot | K::Always | K::Eventually | K::LeadsTo | K::Wf | K::Sf | K::Guarantee, a) => {
                if self.for_coi {
                    a.iter().all(|x| self.expr(x, primed, ctx))
                } else {
                    false
                }
            }
            E::TQuant { .. } | E::StepRef | E::AssumeProve => false,
            E::Quant { bounds, body, .. } | E::FnDef { bounds, body, .. } => self.bind(&bounds.iter().collect::<Vec<_>>(), body, primed, ctx),
            E::SetMap { e, bounds } => self.bind(&bounds.iter().collect::<Vec<_>>(), e, primed, ctx),
            E::Choose { bound, body } | E::SetFilter { bound, pred: body } => self.bind(&[bound], body, primed, ctx),
            E::Let { defs, body } => {
                defs.iter().all(|d| match d {
                    LetDef::Def(d) => self.expr(&d.body, primed, ctx),
                    LetDef::Inst(_) => false,
                }) && self.expr(body, primed, ctx)
            }
            E::App { name, args, r, .. } => {
                (match r.get() {
                    Res::Decl(d) => match self.ev.env_lookup(&base_of(ctx), *name) {
                        // (inside an instance: what was substituted for the name)
                        Some(v) => self.value(&v, primed),
                        None if d.is_var => match usize::try_from(d.idx.get()) {
                            Ok(i) if i < self.out[0].len() => {
                                self.out[primed as usize][i] = true;
                                true
                            }
                            _ => false,
                        },
                        None => d.subst.get().map_or(true, |sd| {
                            let under = self.def(sd, primed, &None, false);
                            self.again(under, args, ctx)
                        }),
                    },
                    Res::Def(d) => {
                        let under = self.def(d, primed, &base_of(ctx), false);
                        self.again(under, args, ctx)
                    }
                    Res::Local => self.local(n, *name, primed, ctx),
                    Res::None => false,
                }) && args.iter().all(|a| self.expr(a, primed, ctx))
            }
            _ => {
                let mut ok = true;
                crate::modules::for_children(n, &mut |c| ok = ok && self.expr(c, primed, ctx));
                ok
            }
        }
    }
    /// The arguments of a definition that reads some of its parameters under a prime (`under`, from
    /// `def`): those are read in the second state.
    fn again(&mut self, under: Option<Vec<bool>>, args: &'static [Node], ctx: &C) -> bool {
        match under {
            None => false,
            Some(u) if !u.contains(&true) => true,
            // (an operator given without its arguments is applied where they cannot be seen)
            Some(u) => u.len() == args.len() && u.iter().zip(args).all(|(u, a)| !*u || self.expr(a, true, ctx)),
        }
    }
    fn bind(&mut self, bs: &[&'static Bound], body: N, primed: bool, ctx: &C) -> bool {
        let n = self.bound.len();
        let mut ok = bs.iter().all(|b| b.set.as_ref().map_or(true, |s| self.expr(s, primed, ctx)));
        for b in bs {
            self.bound.extend(b.names.iter().flatten().chain(b.tuple.iter().flatten()));
        }
        ok = ok && self.expr(body, primed, ctx);
        self.bound.truncate(n);
        ok
    }
    /// A name that is no definition or declaration of a module.
    fn local(&mut self, n: N, name: Name, primed: bool, ctx: &C) -> bool {
        if self.bound.contains(&name) {
            return true;
        }
        // (as `Evaluator::lookup`)
        let mut head: Option<&Rc<crate::eval::Ctx>> = None;
        let mut c = ctx.as_ref();
        while let Some(x) = c {
            if x.let_head {
                head = Some(x);
            }
            if x.name == name {
                return match &x.val {
                    Bind::Val(v) => self.value(v, primed),
                    Bind::LetLazy { body, .. } => self.once(Rc::as_ptr(x) as usize, primed, 0) || self.scope(body, primed, &head.cloned(), &[]).is_some(),
                    Bind::LetOp(d) => self.once(Rc::as_ptr(x) as usize, primed, 0) || self.scope(&d.body, primed, &head.cloned(), &[]).is_some(),
                    Bind::LetInst(_) => false,
                };
            }
            c = x.next.as_ref();
        }
        // A name of the text looked at: a parameter, or a LET definition. It stands for an expression
        // that was looked at where it is written, in the state that text is in. A prime since then moves
        // it to the second state: the expression of a LET definition without parameters is at hand to
        // look at again, another is not.
        match n.ld.get() {
            _ if primed == self.entry => true,
            Some(LocalDef::Let(d)) => self.once(d as *const DefNode as usize, true, at(ctx)) || self.expr(&d.body, true, ctx),
            // a parameter of the definition being looked at: noted, for where the definition is used
            _ => match self.params.0.iter().position(|p| p.name == name) {
                Some(i) if self.params.0[i].arity == 0 => {
                    self.params.1[i] = true;
                    true
                }
                _ => false,
            },
        }
    }
    /// What a name of a context stands for.
    fn value(&mut self, v: &Value, primed: bool) -> bool {
        match v {
            Value::Thunk(lz) => self.once(Rc::as_ptr(lz) as usize, primed, 0) || self.scope(lz.e, primed, &lz.ctx, &[]).is_some(),
            Value::Closure(c) => self.once(Rc::as_ptr(c) as usize, primed, 0) || self.scope(c.body, primed, &c.ctx, &[]).is_some(),
            // (its arguments are not at hand here)
            Value::DefRef(d) => self.def(d.def, primed, &d.base, false).is_some_and(|u| !u.contains(&true)),
            Value::LazyFcn(_) => false,
            _ => true,
        }
    }
    /// True when this was looked at before (or is being looked at).
    fn once(&mut self, what: usize, primed: bool, ctx: usize) -> bool {
        !self.seen.insert((what, primed, ctx))
    }
    /// An expression of another scope: the bound variables around the name that led here are not its.
    /// `params`: the parameters of the definition it is the body of. Gives which of them it reads
    /// under a prime, or None when what it reads cannot be told.
    fn scope(&mut self, n: N, primed: bool, ctx: &C, params: &'static [Param]) -> Option<Vec<bool>> {
        let bound = std::mem::take(&mut self.bound);
        let entry = std::mem::replace(&mut self.entry, primed);
        let outer = std::mem::replace(&mut self.params, (params, vec![false; params.len()]));
        let ok = self.expr(n, primed, ctx);
        (self.bound, self.entry) = (bound, entry);
        let under = std::mem::replace(&mut self.params, outer).1;
        ok.then_some(under)
    }
    /// A definition, reached with or without a prime: which of its parameters it reads under a prime
    /// (see `under`), or None when what it reads cannot be told. `via`: it is the original of an
    /// instance (as `Evaluator::expand_def`).
    fn def(&mut self, d: &'static Def, primed: bool, base: &C, via: bool) -> Option<Vec<bool>> {
        let d = match d.over.get() {
            Some(o) if !(via && o.builtin.get().is_none()) => o,
            _ => d,
        };
        if d.builtin.get().is_some() {
            return (self.for_coi || crate::compile::builtin_same_again(d)).then(Vec::new);
        }
        if let Some(inst) = &d.inst {
            if inst.nparams > 0 {
                return None;
            }
            let env = self.ev.build_env(d, &[], base);
            self.keep.push(env.clone());
            return self.def(inst.orig, primed, &env, true);
        }
        let body = d.body.get()?;
        let me = d as *const Def as usize;
        if primed || d.params.is_empty() {
            // (all of it is in the state its arguments were looked at in)
            return (self.once(me, primed, at(base)) || self.scope(body, primed, base, &[]).is_some()).then(Vec::new);
        }
        match self.under.get(&(me, at(base))) {
            Some(Some(u)) => return Some(u.clone()),
            // (a recursive definition, met again inside itself: any of its arguments may be)
            Some(None) => return Some(vec![true; d.params.len()]),
            None => {}
        }
        self.under.insert((me, at(base)), None);
        let under = self.scope(body, false, base, &d.params)?;
        self.under.insert((me, at(base)), Some(under.clone()));
        Some(under)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn keys_hold_what_was_put_in() {
        for n in 0..4usize {
            let mut k = Keys::default();
            let key = |i: u32| (0..n as u32).map(|j| i.wrapping_mul(2654435761).rotate_left(j) % (1 << 20) + j).collect::<Vec<Id>>();
            assert!(!k.contains(&key(1)) && k.is_empty());
            let mut put = HashSet::new();
            for i in 0..5000 {
                k.insert(&key(i));
                k.insert(&key(i));
                put.insert(key(i));
                assert_eq!(k.len(), put.len());
            }
            assert!((0..5000).all(|i| k.contains(&key(i))));
            assert!((5000..9000).all(|i| k.contains(&key(i)) == put.contains(&key(i))));
        }
    }
}
