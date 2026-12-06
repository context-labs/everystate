//! Liveness checking (port of liveness.ts): temporal formula normalisation, tableau construction, and
//! SCC search over the product of the state graph and the tableau (same approach as TLC: possible
//! error models made of []<> (AE) and <>[] (EA) constraints plus a particle tableau for the rest).
use crate::ast::*;
use crate::checker::*;
use crate::eval::*;
use crate::intern::*;
use crate::model::*;
use crate::value::{make_record, TupleV, Value};
use std::collections::{HashMap, VecDeque};
use std::rc::Rc;

// ---- live expressions ----
enum LE {
    Bool(bool),
    Atom { id: usize, lvl: u8 },
    Not(L, u8),
    And(Vec<L>, u8),
    Or(Vec<L>, u8),
    Always(L),
    Eventually(L),
}
type L = Rc<LE>;

fn lvl(x: &LE) -> u8 {
    match x {
        LE::Bool(_) => 0,
        LE::Atom { lvl, .. } | LE::Not(_, lvl) | LE::And(_, lvl) | LE::Or(_, lvl) => *lvl,
        LE::Always(_) | LE::Eventually(_) => 3,
    }
}
fn mk_bool(b: bool) -> L {
    Rc::new(LE::Bool(b))
}
fn mk_not(a: &L) -> L {
    match &**a {
        LE::Bool(v) => mk_bool(!v),
        LE::Not(x, _) => x.clone(),
        _ => Rc::new(LE::Not(a.clone(), lvl(a))),
    }
}
fn mk_junc(and: bool, items: Vec<L>) -> L {
    let mut out: Vec<L> = vec![];
    for x in items {
        match &*x {
            LE::Bool(v) => {
                if *v == !and {
                    return x; // TRUE in or / FALSE in and
                }
            }
            LE::And(xs, _) if and => out.extend(xs.iter().cloned()),
            LE::Or(xs, _) if !and => out.extend(xs.iter().cloned()),
            _ => out.push(x),
        }
    }
    if out.is_empty() {
        return mk_bool(and);
    }
    if out.len() == 1 {
        return out.pop().unwrap();
    }
    let l = out.iter().map(|x| lvl(x)).max().unwrap();
    Rc::new(if and { LE::And(out, l) } else { LE::Or(out, l) })
}

#[derive(Clone)]
enum AtomKind {
    Expr(N),
    /// <<A>>_v built from WF_v(A) / SF_v(A)
    Angle(N, N),
    EnabledAngle(N, N),
}
#[derive(Clone)]
struct Atom {
    kind: AtomKind,
    ctx: C,
}

fn eval_atom(c: &Checker, a: &Atom, s: &StateRef, t: Option<&StateRef>) -> R<bool> {
    // (for <<A>>_v and its ENABLED the evaluator is prepared exactly as for a predicate)
    let prime = || {
        let ev = c.ev;
        ev.set_state(s, t);
        ev.init_mode.set(false);
        ev.prime_depth.set(0);
        ev.call_depth.set(0);
        ev.n_assigned.set(0);
    };
    match &a.kind {
        AtomKind::Expr(e) => c.eval_pred_at(e, &a.ctx, s, t),
        AtomKind::Angle(act, v) => {
            prime();
            c.ev.eval_angle(act, v, &a.ctx)
        }
        AtomKind::EnabledAngle(act, v) => {
            prime();
            c.ev.enabled_angle(act, v, &a.ctx)
        }
    }
}

/// TLCGet("level") while a predicate of a temporal formula is evaluated (`Liveness::at_level`); what
/// the search had is put back at the end.
struct LevelAt {
    ev: &'static Evaluator,
    was: (i64, Option<i64>),
}
impl LevelAt {
    fn new(ev: &'static Evaluator, l: i64, next: i64) -> Self {
        LevelAt { ev, was: (ev.stats.level.replace(l), ev.stats.next_level.replace(Some(next))) }
    }
}
impl Drop for LevelAt {
    fn drop(&mut self) {
        self.ev.stats.level.set(self.was.0);
        self.ev.stats.next_level.set(self.was.1);
    }
}

struct Pem {
    ae_state: Vec<L>,
    ae_action: Vec<L>,
    ea: Vec<L>,
}
struct Group {
    tf: L,
    pems: Vec<Pem>,
}

struct Part {
    preds: Vec<L>,
    /// the predicates in the order TLC evaluates them in, as far as it is known: that of the formula
    /// (TLC's particle keeps the terms in the order it derived them). It shows only when one of
    /// them cannot be evaluated (`Liveness::first_failure`).
    asked: Vec<L>,
    succ: Vec<usize>,
    // insertion-ordered sets (JS Set semantics): the order decides the numbering of particles
    set: Vec<usize>,
    next: Vec<usize>,
}
struct Tableau {
    init: Vec<usize>,
    parts: Vec<Part>,
    promises: Vec<(usize, usize)>, // (eventually formula, its body)
}

fn config_err<T>(msg: String) -> R<T> {
    err("config", msg)
}
/// An error of the specification's expressions, not of what TLC can check.
fn evaluation_failed(e: &Fail) -> bool {
    matches!(e, Fail::Tla(t) if t.kind != "config" && t.kind != "error")
}

pub struct Liveness<'a, 'b> {
    model: &'a Model,
    checker: &'b Checker<'a>,
    atom_ids: HashMap<(usize, usize), usize>,
    atoms: Vec<Atom>,
    /// TLC does not fold constants through temporal operators when it decides whether a property is a
    /// tautology ([]TRUE stays a temporal formula); switched off for that test only.
    fold_temporal: bool,
    // graph
    s: usize,
    e_start: Vec<u32>,
    e_to: Vec<u32>,
    e_act: Vec<i32>,
    /// values of the state-level and the action-level atoms, by atom id, then by state or edge number:
    /// 0 = not evaluated, 1 = false, 2 = true; an atom never evaluated has an empty table
    state_cache: Vec<Vec<u8>>,
    edge_cache: Vec<Vec<u8>>,
    /// the state last evaluated in, and the state last stepped to (`state`)
    recent: [Option<(usize, StateRef)>; 2],
    groups: Option<Vec<Group>>,
    /// the temporal parts of the properties, in the order of `Model::live_props`
    props: Vec<L>,
    pub tautology: bool,
    /// The checker did not keep the states (`LiveBits`): the values of the predicates are in the tables
    /// already, and a state that is needed after all (an evaluation that failed, the counterexample)
    /// is found again, by the steps that led the search to it. The states found again so far.
    again: Option<HashMap<u32, StateRef>>,
    /// Under a VIEW the graph is the one TLC builds (`view_product`). A node of it may stand for a
    /// state that the search did not keep for its fingerprint: those states are numbered from `s`
    /// on, with their steps after those of the kept states in `e_to` and `e_act` (the state each
    /// step leads to is in `extra_to`). They last for one check of one branch.
    view: bool,
    extra: Vec<StateRef>,
    extra_to: Vec<Vec<StateRef>>,
    /// A formula reads TLCGet("level") (`Checker::live_levels`). TLC takes the level from the state
    /// it has at hand: the level the search found it at for a state it expands, one more than
    /// that of the state it comes from for the state of a step, the same for the stuttering step.
    /// So the graph is built as under a VIEW (`view` is set): a state reached again at another
    /// level is a state of its own, with the level in `extra_lvl` and its own truth values.
    lvl: bool,
    extra_lvl: Vec<i64>,
    /// by state: one of its steps leads to the state itself (`twin`)
    twins: HashMap<usize, bool>,
    /// the state kept for the fingerprint of each node of the graph being checked
    n_class: Vec<u32>,
    /// without the states (`again`): what the search evaluated in the state each step really leads
    /// to (`LiveBits::step_rows`), and the place of each atom in such a row (`LivePlan::slot`)
    step_rows: Vec<u8>,
    step_slot: Vec<u32>,
    step_w: usize,
}

/// TLC's graph under a VIEW while it is built: the nodes by (kept state, particle), their edges (node,
/// place among the steps of the node's state), and for a state that is not expanded yet the particles
/// its nodes have, in the order they were found.
struct ViewGraph {
    rec: HashMap<u64, u32>,
    n_state: Vec<u32>,
    n_part: Vec<u32>,
    edges: Vec<Vec<(u32, u32)>>,
    pending: HashMap<u32, Vec<u32>>,
}

impl<'a, 'b> Liveness<'a, 'b> {
    pub fn new(model: &'a Model, checker: &'b Checker<'a>) -> Self {
        Liveness {
            model,
            checker,
            atom_ids: HashMap::new(),
            atoms: vec![],
            fold_temporal: true,
            s: 0,
            e_start: vec![],
            e_to: vec![],
            e_act: vec![],
            state_cache: vec![],
            edge_cache: vec![],
            recent: [None, None],
            groups: None,
            props: vec![],
            tautology: false,
            again: None,
            view: (model.view.is_some() || checker.live_levels) && checker.steps.keeps_real(),
            extra: vec![],
            extra_to: vec![],
            lvl: checker.live_levels,
            extra_lvl: vec![],
            twins: HashMap::new(),
            n_class: vec![],
            step_rows: vec![],
            step_slot: vec![],
            step_w: 0,
        }
    }

    fn mk_always(&self, a: L) -> L {
        if matches!(&*a, LE::Bool(_)) && self.fold_temporal { a } else { Rc::new(LE::Always(a)) }
    }
    fn mk_eventually(&self, a: L) -> L {
        if matches!(&*a, LE::Bool(_)) && self.fold_temporal { a } else { Rc::new(LE::Eventually(a)) }
    }

    fn atom(&mut self, e: N, ctx: &C, l: i8) -> L {
        let key = (e as *const Node as usize, ctx.as_ref().map_or(0, |c| Rc::as_ptr(c) as usize));
        let id = match self.atom_ids.get(&key) {
            Some(id) => *id,
            None => {
                let id = self.atoms.len();
                self.atom_ids.insert(key, id);
                self.atoms.push(Atom { kind: AtomKind::Expr(e), ctx: ctx.clone() });
                id
            }
        };
        Rc::new(LE::Atom { id, lvl: (l.max(1)) as u8 })
    }
    fn fresh_atom(&mut self, kind: AtomKind, ctx: &C, l: u8) -> L {
        let id = self.atoms.len();
        self.atoms.push(Atom { kind, ctx: ctx.clone() });
        Rc::new(LE::Atom { id, lvl: l })
    }

    fn const_eval(&self, e: N, ctx: &C) -> Option<bool> {
        let ev = self.model.ev;
        ev.set_state(&StateData::blank(0), None);
        ev.init_mode.set(false);
        match ev.eval(e, ctx) {
            Ok(Value::Bool(b)) => Some(b),
            _ => None,
        }
    }

    /// Is TLCGet("level") in a formula the level TLC has (`lvl`)? Not under SYMMETRY, where the graph
    /// is not TLC's either, and not in simulation, where a behaviour is checked as a graph of its own
    /// (simulate.rs, `check_liveness`): there such a formula is read as it was before.
    fn tlc_level(&self) -> bool {
        self.model.symmetry.is_none() && self.model.ev.stats.sim.get().is_none()
    }

    fn to_live(&mut self, e: N, ctx: &C) -> R<L> {
        check_stack()?;
        let ev = self.model.ev;
        let l = expr_level(ev, e, ctx);
        if l == 0 {
            // (TLCGet("level") is no constant: TLC has TLCGet at the level of a state predicate,
            // Spec.getLevelBound with the `minLevel` of TLCGetSet.TLCGetEval)
            if self.tlc_level() && crate::compile::reads_level(e, ctx) {
                return Ok(self.atom(e, ctx, 1));
            }
            if let Some(v) = self.const_eval(e, ctx) {
                return Ok(mk_bool(v));
            }
            return Ok(self.atom(e, ctx, 1));
        }
        if l <= 2 {
            return Ok(self.atom(e, ctx, l));
        }
        match &e.e {
            E::App { .. } => {
                if let Some((b, c)) = ev.expand_app(e, ctx)? {
                    return self.to_live(b, &c);
                }
            }
            E::Let { defs, body } => return self.to_live(body, &ev.bind_let(defs, ctx)),
            E::Quant { forall, bounds, body } => {
                let mut ctxs: Vec<C> = vec![];
                ev.set_state(&StateData::blank(0), None);
                ev.for_bindings(bounds, ctx, &mut |c| {
                    ctxs.push(c.clone());
                    Ok(false)
                })?;
                let mut parts = vec![];
                for c in &ctxs {
                    parts.push(self.to_live(body, c)?);
                }
                return Ok(mk_junc(*forall, parts));
            }
            E::Op(k, a) => match k {
                K::And | K::Or => {
                    let mut parts = vec![];
                    for x in a {
                        parts.push(self.to_live(x, ctx)?);
                    }
                    return Ok(mk_junc(*k == K::And, parts));
                }
                K::Not => return Ok(mk_not(&self.to_live(&a[0], ctx)?)),
                K::Imp => {
                    let x = mk_not(&self.to_live(&a[0], ctx)?);
                    let y = self.to_live(&a[1], ctx)?;
                    return Ok(mk_junc(false, vec![x, y]));
                }
                K::Eqv => {
                    let (x, y) = (self.to_live(&a[0], ctx)?, self.to_live(&a[1], ctx)?);
                    return Ok(mk_junc(false, vec![mk_junc(true, vec![x.clone(), y.clone()]), mk_junc(true, vec![mk_not(&x), mk_not(&y)])]));
                }
                K::If => {
                    if expr_level(ev, &a[0], ctx) == 0 {
                        // constant guard: translate only the chosen branch (lets recursive temporal operators terminate)
                        // (TLC evaluates it in a state of its own, where TLCGet("level") is 1)
                        let gv = {
                            let _at = self.tlc_level().then(|| LevelAt::new(self.checker.ev, 1, 2));
                            self.const_eval(&a[0], ctx)
                        };
                        if let Some(gv) = gv {
                            return self.to_live(if gv { &a[1] } else { &a[2] }, ctx);
                        }
                    }
                    let g = self.to_live(&a[0], ctx)?;
                    let t = self.to_live(&a[1], ctx)?;
                    let f = self.to_live(&a[2], ctx)?;
                    return Ok(mk_junc(false, vec![mk_junc(true, vec![g.clone(), t]), mk_junc(true, vec![mk_not(&g), f])]));
                }
                K::Always => {
                    let x = self.to_live(&a[0], ctx)?;
                    return Ok(self.mk_always(x));
                }
                K::Eventually => {
                    let x = self.to_live(&a[0], ctx)?;
                    return Ok(self.mk_eventually(x));
                }
                K::LeadsTo => {
                    let x = mk_not(&self.to_live(&a[0], ctx)?);
                    let y = self.to_live(&a[1], ctx)?;
                    let y = self.mk_eventually(y);
                    return Ok(self.mk_always(mk_junc(false, vec![x, y])));
                }
                K::Wf | K::Sf => {
                    let en = self.fresh_atom(AtomKind::EnabledAngle(&a[1], &a[0]), ctx, 1);
                    let act = self.fresh_atom(AtomKind::Angle(&a[1], &a[0]), ctx, 2);
                    if *k == K::Wf {
                        let x = self.mk_eventually(mk_junc(false, vec![mk_not(&en), act]));
                        return Ok(self.mk_always(x));
                    }
                    let x = self.mk_always(mk_not(&en));
                    let x = self.mk_eventually(x);
                    let y = self.mk_eventually(act);
                    let y = self.mk_always(y);
                    return Ok(mk_junc(false, vec![x, y]));
                }
                _ => {}
            },
            _ => {}
        }
        config_err(format!(
            "TLC cannot handle the temporal formula at line {}, col {} to line {}, col {} of module {}",
            e.loc[0],
            e.loc[1],
            e.loc[2],
            e.loc[3],
            e.module_str().unwrap_or_else(|| "?".into())
        ))
    }

    // Push negations inward; non-temporal subtrees stay as (possibly negated) predicates.
    fn push_neg(&self, x: &L, neg: bool) -> L {
        if lvl(x) <= 2 {
            return if neg { mk_not(x) } else { x.clone() };
        }
        match &**x {
            LE::Not(a, _) => self.push_neg(a, !neg),
            LE::And(xs, _) | LE::Or(xs, _) => {
                let is_and = matches!(&**x, LE::And(..));
                mk_junc(is_and != neg, xs.iter().map(|y| self.push_neg(y, neg)).collect())
            }
            LE::Always(a) => {
                if neg {
                    self.mk_eventually(self.push_neg(a, true))
                } else {
                    self.mk_always(self.push_neg(a, false))
                }
            }
            LE::Eventually(a) => {
                if neg {
                    self.mk_always(self.push_neg(a, true))
                } else {
                    self.mk_eventually(self.push_neg(a, false))
                }
            }
            _ => x.clone(),
        }
    }

    fn simp(&self, x: &L) -> L {
        if lvl(x) <= 2 {
            return x.clone();
        }
        match &**x {
            // As TLC does: []<>p \/ []<>q is []<>(p \/ q), and <>[]p /\ <>[]q is <>[](p /\ q). Without this a
            // conjunction of n fairness conditions written as disjunctions has 2^n disjuncts in its normal form.
            LE::And(xs, _) | LE::Or(xs, _) => {
                let and = matches!(&**x, LE::And(..));
                let (mut rest, mut bodies) = (vec![], vec![]);
                for y in xs {
                    let y = self.simp(y);
                    let body = match &*y {
                        LE::Eventually(a) if and => match &**a {
                            LE::Always(b) if lvl(b) <= 2 => Some(b.clone()),
                            _ => None,
                        },
                        LE::Always(a) if !and => match &**a {
                            LE::Eventually(b) if lvl(b) <= 2 => Some(b.clone()),
                            _ => None,
                        },
                        _ => None,
                    };
                    match body {
                        Some(b) => bodies.push(b),
                        None => rest.push(y),
                    }
                }
                if !bodies.is_empty() {
                    let b = mk_junc(and, bodies);
                    rest.push(if and { self.mk_eventually(self.mk_always(b)) } else { self.mk_always(self.mk_eventually(b)) });
                }
                mk_junc(and, rest)
            }
            LE::Always(a0) => {
                let a = self.simp(a0);
                match &*a {
                    LE::Always(_) => return a,
                    LE::And(ys, 3) => return mk_junc(true, ys.iter().map(|y| self.simp(&self.mk_always(y.clone()))).collect()),
                    LE::Eventually(b) => match &**b {
                        LE::Always(_) => return a, // []<>[]p = <>[]p
                        LE::Or(ys, 3) => return mk_junc(false, ys.iter().map(|y| self.simp(&self.mk_always(self.mk_eventually(y.clone())))).collect()),
                        _ => {}
                    },
                    _ => {}
                }
                self.mk_always(a)
            }
            LE::Eventually(a0) => {
                let a = self.simp(a0);
                match &*a {
                    LE::Eventually(_) => return a,
                    LE::Or(ys, 3) => return mk_junc(false, ys.iter().map(|y| self.simp(&self.mk_eventually(y.clone()))).collect()),
                    LE::Always(b) => match &**b {
                        LE::Eventually(_) => return a, // <>[]<>p = []<>p
                        LE::And(ys, 3) => return mk_junc(true, ys.iter().map(|y| self.simp(&self.mk_eventually(self.mk_always(y.clone())))).collect()),
                        _ => {}
                    },
                    _ => {}
                }
                self.mk_eventually(a)
            }
            _ => x.clone(),
        }
    }

    fn dnf(&self, x: &L) -> R<Vec<Vec<L>>> {
        match &**x {
            LE::Or(xs, 3) => {
                let mut out = vec![];
                for y in xs {
                    out.extend(self.dnf(y)?);
                }
                Ok(out)
            }
            LE::And(xs, 3) => {
                let mut acc: Vec<Vec<L>> = vec![vec![]];
                for y in xs {
                    let d = self.dnf(y)?;
                    let mut next = Vec::with_capacity(acc.len() * d.len());
                    for a in &acc {
                        for b in &d {
                            let mut v = a.clone();
                            v.extend(b.iter().cloned());
                            next.push(v);
                        }
                    }
                    acc = next;
                    if acc.len() > 100000 {
                        return config_err("The temporal formula is too large to check (DNF blow-up).".into());
                    }
                }
                Ok(acc)
            }
            LE::Bool(v) => Ok(if *v { vec![vec![]] } else { vec![] }),
            _ => Ok(vec![vec![x.clone()]]),
        }
    }

    fn key(&self, x: &LE) -> String {
        match x {
            LE::Bool(v) => (if *v { "T" } else { "F" }).to_string(),
            LE::Atom { id, .. } => format!("a{}", id),
            LE::Not(a, _) => format!("!{}", self.key(a)),
            LE::Always(a) => format!("[]{}", self.key(a)),
            LE::Eventually(a) => format!("<>{}", self.key(a)),
            LE::And(xs, _) => format!("&({})", xs.iter().map(|y| self.key(y)).collect::<Vec<_>>().join(",")),
            LE::Or(xs, _) => format!("|({})", xs.iter().map(|y| self.key(y)).collect::<Vec<_>>().join(",")),
        }
    }

    // ---- graph ----
    /// The graph of the states `0..limit`: their recorded successors and a stuttering step each. With
    /// `limit` below the number of states it is the partial graph of a periodic check: the states the
    /// search has expanded. An edge to a state outside is kept in the arrays, so that edge numbers stay
    /// the same from one check to the next and the graph is only ever extended (`graph_from` on), and
    /// is skipped when the graph is walked (`check_group`), as TLC skips a node that is not "done"
    /// (LiveWorker.checkSccs).
    fn build_graph(&mut self, limit: usize) {
        let c = self.checker;
        let s_count = limit;
        let from = self.s.min(s_count);
        self.s = s_count;
        let mut e_count = s_count - from;
        for i in from..s_count {
            e_count += c.steps.of(i).len();
        }
        // (with the real successor states kept, every recorded step is an edge, in the order of the
        // steps: `eval_le` finds the state of an edge by its place)
        let real = c.steps.keeps_real();
        self.e_start.truncate(from);
        self.e_start.reserve(s_count + 1 - from);
        self.e_to.reserve(e_count);
        self.e_act.reserve(e_count);
        for i in from..s_count {
            self.e_start.push(self.e_to.len() as u32);
            let (su, sa) = (c.steps.to(i), c.steps.act(i));
            let mut seen: Vec<u32> = Vec::with_capacity(su.len());
            for j in 0..su.len() {
                if !real && seen.contains(&su[j]) {
                    continue;
                }
                seen.push(su[j]);
                self.e_to.push(su[j]);
                self.e_act.push(sa[j] as i32);
            }
            if !seen.contains(&(i as u32)) || real {
                // stuttering self-loop
                self.e_to.push(i as u32);
                self.e_act.push(-1);
            }
        }
        self.e_start.push(self.e_to.len() as u32);
        // what earlier checks evaluated stays valid: a state or an edge keeps its number
        let e_count = self.e_to.len();
        self.state_cache.resize(self.atoms.len(), vec![]);
        self.edge_cache.resize(self.atoms.len(), vec![]);
        for v in self.state_cache.iter_mut().filter(|v| !v.is_empty()) {
            v.resize(s_count, 0);
        }
        for v in self.edge_cache.iter_mut().filter(|v| !v.is_empty()) {
            v.resize(e_count, 0);
        }
    }

    fn eval_atom(&self, id: usize, s: &StateRef, t: Option<&StateRef>) -> R<bool> {
        eval_atom(self.checker, &self.atoms[id], s, t)
    }

    /// The level TLC has for state `s` of the graph (`lvl`).
    fn level(&self, s: usize) -> i64 {
        if s < self.s { self.checker.level_of(s) as i64 } else { self.extra_lvl[s - self.s] }
    }
    /// With `lvl`: until the result is dropped, TLCGet("level") is `l`, and `next` in the state of a step.
    fn at_level(&self, l: i64, next: i64) -> Option<LevelAt> {
        self.lvl.then(|| LevelAt::new(self.checker.ev, l, next))
    }
    /// With `lvl`: one of the steps of the kept state `s` leads to `s` itself. The set of successors
    /// that the search hands TLC's graph then has that state, one level on, and not the state it
    /// expands (SetOfStates.put keeps the first of two equal states; Worker.doNextCheckLiveness
    /// adds the stuttering step last). A node that is expanded with a state of its own has both
    /// (TableauLiveChecker.addNextState).
    fn twin(&mut self, s: usize) -> bool {
        if s >= self.s {
            return false;
        }
        if let Some(&t) = self.twins.get(&s) {
            return t;
        }
        let c = self.checker;
        let st = c.state_at(s);
        let t = c.steps.of(s).zip(c.steps.to(s)).any(|(j, &to)| to as usize == s && c.steps.real(j).is_some_and(|t| same_state(&t, &st)));
        self.twins.insert(s, t);
        t
    }
    /// The level of the state that edge `e` of state `s` leads to (`lvl`).
    fn level_to(&mut self, s: usize, e: usize) -> i64 {
        let stutter = e + 1 == self.e_start[s + 1] as usize;
        self.level(s) + (!stutter || self.twin(s)) as i64
    }

    /// State `s` as values: to evaluate in, or (`next`) to step to. The checker keeps the states as rows
    /// of ids, so the last state of each kind is kept here: the predicates of a node and the actions of
    /// its steps are evaluated one after the other in the same state, and what the evaluator has
    /// computed for a state it knows again by the state it is handed. Another state is built in the
    /// one kept, unless something still holds on to it (ours plus the evaluator's make two).
    fn state(&mut self, s: usize, next: bool) -> StateRef {
        let c = self.checker;
        match &mut self.recent[next as usize] {
            Some((i, st)) if *i == s => st.clone(),
            Some((i, st)) if Rc::strong_count(st) <= 2 && c.state_into(s, st) => {
                *i = s;
                st.clone()
            }
            slot => {
                let st = c.state_at(s);
                *slot = Some((s, st.clone()));
                st
            }
        }
    }
    /// Without the states (`again`): atom `id` in state `s`, or on its edge `e`, evaluated in states
    /// found again. The state an edge leads to is the state itself for the stuttering step, which is
    /// the last edge.
    #[cold]
    #[inline(never)]
    fn eval_again(&mut self, id: usize, s: usize, e: Option<usize>) -> R<bool> {
        let c = self.checker;
        let memo = self.again.as_mut().unwrap();
        let cur = c.state_again(s, memo)?;
        let Some(e) = e else {
            c.trace_here(s, &cur);
            let v = self.eval_atom(id, &cur, None)?;
            self.state_cache[id][s] = if v { 2 } else { 1 };
            return Ok(v);
        };
        let next = if self.e_act[e] < 0 {
            cur.clone()
        } else if c.model.view.is_none() && c.model.symmetry.is_none() {
            c.state_again(self.e_to[e] as usize, memo)?
        } else {
            // (every step in the model is an edge then, in the order of the steps)
            c.step_again(&cur, e - self.e_start[s] as usize)?
        };
        let v = self.eval_atom(id, &cur, Some(&next))?;
        self.edge_cache[id][e] = if v { 2 } else { 1 };
        Ok(v)
    }

    // Evaluate a non-temporal live expression at a state (and, for action level, along edge `e`).
    fn eval_le(&mut self, x: &LE, s: usize, e: i64) -> R<bool> {
        match x {
            LE::Bool(v) => Ok(*v),
            LE::Not(a, _) => Ok(!self.eval_le(a, s, e)?),
            LE::And(xs, _) => {
                for y in xs {
                    if !self.eval_le(y, s, e)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            LE::Or(xs, _) => {
                for y in xs {
                    if self.eval_le(y, s, e)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            LE::Atom { id, lvl } => {
                if *lvl <= 1 {
                    if self.state_cache[*id].len() <= s {
                        self.state_cache[*id].resize(self.s + self.extra.len(), 0);
                    }
                    let hit = self.state_cache[*id][s];
                    if hit != 0 {
                        return Ok(hit == 2);
                    }
                    let _at = self.lvl.then(|| self.level(s)).and_then(|l| self.at_level(l, l + 1));
                    if self.view && s >= self.s {
                        let v = self.eval_atom(*id, &self.extra[s - self.s], None)?;
                        self.state_cache[*id][s] = if v { 2 } else { 1 };
                        return Ok(v);
                    }
                    if self.again.is_some() {
                        return self.eval_again(*id, s, None);
                    }
                    let cur = self.state(s, false);
                    self.checker.trace_here(s, &cur);
                    let v = self.eval_atom(*id, &cur, None)?;
                    self.state_cache[*id][s] = if v { 2 } else { 1 };
                    return Ok(v);
                }
                if e < 0 {
                    return config_err("TLC cannot handle a temporal formula with an action in a state-level position.".into());
                }
                let e = e as usize;
                if self.edge_cache[*id].len() <= e {
                    self.edge_cache[*id].resize(self.e_to.len(), 0);
                }
                let hit = self.edge_cache[*id][e];
                if hit != 0 {
                    return Ok(hit == 2);
                }
                let to = if self.lvl { self.level_to(s, e) } else { 0 };
                let _at = self.at_level(if self.lvl { self.level(s) } else { 0 }, to);
                if self.view && s >= self.s {
                    let cur = &self.extra[s - self.s];
                    let next = self.extra_to[s - self.s].get(e - self.e_start[s] as usize).unwrap_or(cur);
                    let v = self.eval_atom(*id, cur, Some(next))?;
                    self.edge_cache[*id][e] = if v { 2 } else { 1 };
                    return Ok(v);
                }
                if self.again.is_some() {
                    return self.eval_again(*id, s, Some(e));
                }
                // the state the step leads to: the real one where those are kept (the edges of `s` are
                // then its recorded steps in their order, and the stuttering step last)
                let c = self.checker;
                let real = if c.steps.keeps_real() {
                    let steps = c.steps.of(s);
                    Some(steps.start + (e - self.e_start[s] as usize)).filter(|j| *j < steps.end).and_then(|j| c.steps.real(j))
                } else {
                    None
                };
                let next = match real {
                    Some(t) => t,
                    None => self.state(self.e_to[e] as usize, true),
                };
                let cur = self.state(s, false);
                c.trace_here(s, &cur);
                let v = self.eval_atom(*id, &cur, Some(&next))?;
                self.edge_cache[*id][e] = if v { 2 } else { 1 };
                Ok(v)
            }
            _ => err("error", "temporal operator in evalLE".into()),
        }
    }

    /// Whether state `t` is consistent with the particles of the tableaux `tabs`, as TLC asks it
    /// (TBGraphNode.isConsistent: the predicates of a particle up to the first that is false): of the
    /// initial particles (`init`) or of all. Only an error matters.
    fn tableau_preds(&mut self, tabs: &[Tableau], t: usize, init: bool) -> R<()> {
        for tb in tabs {
            for (i, part) in tb.parts.iter().enumerate() {
                if init && !tb.init.contains(&i) {
                    continue;
                }
                for x in &part.asked {
                    let holds = if t < self.s {
                        self.eval_le(x, t, -1)?
                    } else {
                        // (a state that is not expanded yet is not in the graph)
                        let st = self.shown(t)?;
                        eval_plain(self, x, &st)?
                    };
                    if !holds {
                        break;
                    }
                }
            }
        }
        Ok(())
    }
    /// What TLC evaluates of the temporal formulas when state `s` has been expanded (LiveCheck.addNextState):
    /// the conditions of the possible-error models in `s` and on its steps, and the predicates of the
    /// tableau in the states the steps lead to.
    fn as_expanded(&mut self, groups: &[Group], tabs: &[Tableau], s: usize) -> R<()> {
        let edges = self.e_start[s] as usize..self.e_start[s + 1] as usize;
        for p in groups.iter().flat_map(|g| &g.pems) {
            for x in &p.ae_state {
                self.eval_le(x, s, -1)?;
            }
            for e in edges.clone() {
                for x in p.ae_action.iter().chain(&p.ea) {
                    self.eval_le(x, s, e as i64)?;
                }
            }
        }
        for e in edges {
            self.tableau_preds(tabs, self.e_to[e] as usize, false)?;
        }
        Ok(())
    }
    /// A predicate of a temporal formula cannot be evaluated: where TLC meets such an error. It
    /// evaluates the predicates while it searches, those of the tableau in every state it finds and
    /// the other ones in every state it has expanded, and stops at the first that fails; the check of
    /// the graph evaluates what it needs when it needs it, so it comes to the error later, and maybe to
    /// another one. Gives the first initial state (true) or expanded state (false) at which an
    /// evaluation fails, taking the states in the order of the search, and the error.
    fn first_failure(&mut self, groups: &[Group]) -> Option<(bool, usize, Box<Fail>)> {
        let tabs: Vec<Tableau> = groups.iter().filter_map(|g| self.build_tableau(&g.tf).ok()).collect();
        let c = self.checker;
        for &i in &c.inits {
            match self.tableau_preds(&tabs, i as usize, true) {
                Err(e) if evaluation_failed(&e) => return Some((true, i as usize, e)),
                _ => {}
            }
        }
        for s in 0..self.s {
            match self.as_expanded(groups, &tabs, s) {
                Err(e) if evaluation_failed(&e) => return Some((false, s, e)),
                _ => {}
            }
        }
        None
    }

    fn has_action(&self, x: &LE) -> bool {
        match x {
            LE::Atom { lvl, .. } => *lvl == 2,
            LE::Not(a, _) | LE::Always(a) | LE::Eventually(a) => self.has_action(a),
            LE::And(xs, _) | LE::Or(xs, _) => xs.iter().any(|y| self.has_action(y)),
            LE::Bool(_) => false,
        }
    }

    fn whole_formula(&mut self) -> R<L> {
        let m = self.model;
        let mut fair = vec![];
        for f in &m.fairness {
            fair.push(self.to_live(f.e, &f.ctx)?);
        }
        let fair = mk_junc(true, fair);
        let mut props = vec![];
        for p in &m.live_props {
            props.push(self.to_live(p.e, &p.ctx)?);
        }
        let whole = mk_junc(true, vec![fair, mk_junc(false, props.iter().map(mk_not).collect())]);
        self.props = props;
        Ok(whole)
    }

    /// The truth of `x` at every position of the behaviour that goes through the states `st` and then
    /// on from position `back`, for ever (`back` the last position: it stutters there).
    fn on_lasso(&self, x: &LE, st: &[StateRef], back: usize) -> R<Vec<bool>> {
        let n = st.len();
        Ok(match x {
            LE::Bool(v) => vec![*v; n],
            LE::Atom { id, lvl } => {
                let mut v = Vec::with_capacity(n);
                for i in 0..n {
                    let next = &st[if i + 1 < n { i + 1 } else { back }];
                    // (TLC's states of a counterexample have their place in it as their level)
                    let _at = self.at_level(i as i64 + 1, if i + 1 < n { i as i64 + 2 } else { back as i64 + 1 });
                    v.push(self.eval_atom(*id, &st[i], if *lvl <= 1 { None } else { Some(next) })?);
                }
                v
            }
            LE::Not(a, _) => self.on_lasso(a, st, back)?.iter().map(|b| !b).collect(),
            LE::And(xs, _) | LE::Or(xs, _) => {
                let and = matches!(x, LE::And(..));
                let mut v = vec![and; n];
                for y in xs {
                    for (a, b) in v.iter_mut().zip(self.on_lasso(y, st, back)?) {
                        *a = if and { *a && b } else { *a || b };
                    }
                }
                v
            }
            LE::Always(a) | LE::Eventually(a) => {
                // (from a position of the cycle the behaviour visits all of the cycle; from one before
                // it, that position and what the next one visits)
                let all = matches!(x, LE::Always(_));
                let mut v = self.on_lasso(a, st, back)?;
                let cycle = if all { v[back..].iter().all(|b| *b) } else { v[back..].iter().any(|b| *b) };
                for b in v[back..].iter_mut() {
                    *b = cycle;
                }
                for i in (0..back).rev() {
                    v[i] = if all { v[i] && v[i + 1] } else { v[i] || v[i + 1] };
                }
                v
            }
        })
    }
    /// The properties that a counterexample is reported for, as TLC decides it: every PROPERTY of the
    /// configuration that the behaviour violates, in that order (`loop_to`: where it goes on from after
    /// its last state; negative: it stutters). TLC evaluates each one on the states it prints, so there
    /// may be none: under a VIEW they need not be a behaviour that the graph has, and with `lvl` they
    /// have their places as their levels, not the levels the graph was built with.
    fn violated(&self, steps: &[TraceStep], loop_to: i64) -> Vec<String> {
        let names = &self.model.live_props;
        // (one property, and the states are a behaviour of the graph: it is the one, and a predicate
        // that prints is not evaluated once more; with `lvl` the graph is TLC's as under a VIEW)
        if self.model.view.is_none() && !self.lvl && self.model.symmetry.is_none() && names.iter().all(|p| p.name == names[0].name) {
            return names.first().map(|p| p.name.clone()).into_iter().collect();
        }
        let st: Vec<StateRef> = steps.iter().map(|s| s.state.clone()).collect();
        let back = if loop_to < 0 { st.len().saturating_sub(1) } else { loop_to as usize };
        let mut out: Vec<String> = vec![];
        if back >= st.len() || self.props.len() != names.len() {
            return out;
        }
        for (p, x) in names.iter().zip(&self.props) {
            // (a property that cannot be evaluated here is left out, as in TLC)
            if !out.contains(&p.name) && matches!(self.on_lasso(x, &st, back).as_deref(), Ok([false, ..])) {
                out.push(p.name.clone());
            }
        }
        out
    }
    /// Puts the properties that the counterexample of `r` violates into it. `-json` has one name: the
    /// first of them, or the only PROPERTY there is.
    fn name_violated(&self, r: &mut CheckResult, steps: &[TraceStep], loop_to: i64) {
        r.violated = self.violated(steps, loop_to);
        let names = &self.model.live_props;
        r.name = match r.violated.first() {
            Some(n) => Some(n.clone()),
            None if names.iter().all(|p| p.name == names[0].name) => names.first().map(|p| p.name.clone()),
            None => None,
        };
    }

    /// Normalise the temporal formulas; returns the number of tableau branches (0 = nothing to check).
    pub fn prepare(&mut self) -> R<usize> {
        let mut groups: Vec<Group> = vec![];
        let mut index: HashMap<String, usize> = HashMap::new();
        if self.model.live_props.is_empty() {
            self.groups = Some(groups);
            return Ok(0);
        }
        self.groups = Some(vec![]);
        let formula = self.whole_formula()?;
        let nf = self.simp(&self.push_neg(&formula, false));
        let disjuncts = self.dnf(&nf)?;
        for d in disjuncts {
            let mut pem = Pem { ae_state: vec![], ae_action: vec![], ea: vec![] };
            let mut tfs: Vec<L> = vec![];
            for c in d {
                let mut handled = false;
                match &*c {
                    LE::Always(a) => {
                        if let LE::Eventually(b) = &**a {
                            if lvl(b) <= 2 {
                                if lvl(b) <= 1 {
                                    pem.ae_state.push(b.clone());
                                } else {
                                    pem.ae_action.push(b.clone());
                                }
                                handled = true;
                            }
                        }
                    }
                    LE::Eventually(a) => {
                        if let LE::Always(b) = &**a {
                            if lvl(b) <= 2 {
                                pem.ea.push(b.clone());
                                handled = true;
                            }
                        }
                    }
                    _ => {}
                }
                if !handled {
                    if self.has_action(&c) {
                        return config_err("TLC cannot handle the temporal formula: an action appears outside of a []<> or <>[] context.".into());
                    }
                    tfs.push(c);
                }
            }
            let tf = mk_junc(true, tfs);
            let k = self.key(&tf);
            let gi = *index.entry(k).or_insert_with(|| {
                groups.push(Group { tf: tf.clone(), pems: vec![] });
                groups.len() - 1
            });
            groups[gi].pems.push(pem);
        }
        if groups.is_empty() {
            self.fold_temporal = false;
            let f2 = self.whole_formula();
            self.fold_temporal = true;
            self.tautology = matches!(&*f2?, LE::Bool(false));
        }
        let n = groups.len();
        self.groups = Some(groups);
        Ok(n)
    }

    // ---- tableau ----
    fn build_tableau(&self, tf: &L) -> R<Tableau> {
        #[derive(PartialEq, Clone, Copy)]
        enum Kind {
            Pred,
            And,
            Or,
            Always,
            Eventually,
        }
        struct Form {
            le: L,
            kind: Kind,
            kids: Vec<usize>,
        }
        struct Interner<'x, 'a, 'b> {
            ids: HashMap<String, usize>,
            forms: Vec<Form>,
            lv: &'x Liveness<'a, 'b>,
        }
        impl Interner<'_, '_, '_> {
            fn intern(&mut self, x: &L) -> usize {
                let k = self.lv.key(x);
                if let Some(id) = self.ids.get(&k) {
                    return *id;
                }
                let id = self.forms.len();
                self.ids.insert(k, id);
                self.forms.push(Form { le: x.clone(), kind: Kind::Pred, kids: vec![] });
                if lvl(x) == 3 {
                    match &**x {
                        LE::And(xs, _) | LE::Or(xs, _) => {
                            let kids: Vec<usize> = xs.iter().map(|y| self.intern(y)).collect();
                            self.forms[id].kind = if matches!(&**x, LE::And(..)) { Kind::And } else { Kind::Or };
                            self.forms[id].kids = kids;
                        }
                        LE::Always(a) | LE::Eventually(a) => {
                            let kid = self.intern(a);
                            self.forms[id].kind = if matches!(&**x, LE::Always(_)) { Kind::Always } else { Kind::Eventually };
                            self.forms[id].kids = vec![kid];
                        }
                        _ => {}
                    }
                }
                id
            }
        }
        let mut it = Interner { ids: HashMap::new(), forms: vec![], lv: self };
        let root = it.intern(tf);
        let forms = it.forms;
        let mut promises = vec![];
        for (i, f) in forms.iter().enumerate() {
            if f.kind == Kind::Eventually {
                promises.push((i, f.kids[0]));
            }
        }
        // particles: closed sets of formula ids plus the set of formulas required in the next state
        type P = (Vec<usize>, Vec<usize>);
        fn plus(v: &[usize], f: usize) -> Vec<usize> {
            let mut o = v.to_vec();
            if !o.contains(&f) {
                o.push(f);
            }
            o
        }
        fn rec(forms: &[Form], todo: &[usize], set: Vec<usize>, next: Vec<usize>, out: &mut Vec<P>) {
            let f = match todo.last() {
                None => {
                    out.push((set, next));
                    return;
                }
                Some(f) => *f,
            };
            let rest = &todo[..todo.len() - 1];
            if set.contains(&f) {
                rec(forms, rest, set, next, out);
                return;
            }
            let s2 = plus(&set, f);
            let ff = &forms[f];
            let with = |extra: &[usize]| -> Vec<usize> {
                let mut v = rest.to_vec();
                v.extend_from_slice(extra);
                v
            };
            match ff.kind {
                Kind::Pred => rec(forms, rest, s2, next, out),
                Kind::And => rec(forms, &with(&ff.kids), s2, next, out),
                Kind::Or => {
                    for k in &ff.kids {
                        rec(forms, &with(&[*k]), s2.clone(), next.clone(), out);
                    }
                }
                Kind::Always => {
                    let n2 = plus(&next, f);
                    rec(forms, &with(&[ff.kids[0]]), s2, n2, out);
                }
                Kind::Eventually => {
                    rec(forms, &with(&[ff.kids[0]]), s2.clone(), next.clone(), out);
                    let n2 = plus(&next, f);
                    rec(forms, rest, s2, n2, out);
                }
            }
        }
        let cover = |start: &[usize]| -> Vec<P> {
            let mut out = vec![];
            rec(&forms, start, Vec::new(), Vec::new(), &mut out);
            out
        };
        let mut part_ids: HashMap<P, usize> = HashMap::new();
        let mut parts: Vec<Part> = vec![];
        let mut add = |p: P, parts: &mut Vec<Part>| -> usize {
            let mut key = p.clone();
            key.0.sort_unstable();
            key.1.sort_unstable();
            if let Some(id) = part_ids.get(&key) {
                return *id;
            }
            let id = parts.len();
            let preds = p.0.iter().filter(|f| forms[**f].kind == Kind::Pred).map(|f| forms[*f].le.clone()).collect();
            let mut ids: Vec<usize> = p.0.iter().copied().filter(|f| forms[*f].kind == Kind::Pred).collect();
            ids.sort_unstable();
            let asked = ids.iter().map(|f| forms[*f].le.clone()).collect();
            parts.push(Part { preds, asked, succ: vec![], set: p.0, next: p.1 });
            part_ids.insert(key, id);
            id
        };
        let dedup = |v: Vec<usize>| -> Vec<usize> {
            let mut out: Vec<usize> = vec![];
            for x in v {
                if !out.contains(&x) {
                    out.push(x);
                }
            }
            out
        };
        // the todo list is consumed from its end, so the start list is given in insertion order
        let init = dedup(cover(&[root]).into_iter().map(|p| add(p, &mut parts)).collect());
        let mut i = 0;
        while i < parts.len() {
            let start: Vec<usize> = parts[i].next.clone();
            let succ = dedup(cover(&start).into_iter().map(|p| add(p, &mut parts)).collect());
            parts[i].succ = succ;
            if parts.len() > 20000 {
                return config_err("The temporal formula is too large to check (tableau blow-up).".into());
            }
            i += 1;
        }
        Ok(Tableau { init, parts, promises })
    }

    fn check_group(&mut self, index: usize, tf: &L, pems: &[Pem]) -> R<Option<CheckResult>> {
        let c = self.checker;
        let mut tb = self.build_tableau(tf)?;
        if !self.view && matches!(&**tf, LE::Bool(true)) {
            // TLC has no tableau for such a branch: one node per state, and the node of an initial
            // state is the one its steps lead back to (`tlc_search` starts the cycle there).
            tb = Tableau { init: vec![0], parts: vec![Part { preds: vec![], asked: vec![], succ: vec![0], set: vec![], next: vec![] }], promises: vec![] };
        }
        let p_count = tb.parts.len();
        let s_count = self.s;
        let (n_state, n_part, mut adj, init_nodes) = if self.view {
            let early = pems.iter().any(|p| p.ae_state.is_empty() && p.ae_action.is_empty() && p.ea.is_empty());
            let skip = c.onfly_lost.filter(|l| l.0 < index).map_or(usize::MAX, |l| l.1);
            self.view_product(&tb, matches!(&**tf, LE::Bool(true)), early, skip)?
        } else {
            // product nodes: reachable (state, particle) pairs
            // a table when it is small next to the graph, a map for a large tableau
            let dense = p_count <= 8;
            let mut node_tab: Vec<u32> = if dense { vec![u32::MAX; s_count * p_count] } else { vec![] };
            let mut node_id: HashMap<u64, u32> = HashMap::new();
            let mut n_state: Vec<u32> = vec![];
            let mut n_part: Vec<u32> = vec![];
            let most = (0..s_count).map(|s| self.e_start[s + 1] - self.e_start[s]).max().unwrap_or(0);
            let mut adj = Adj { start: vec![], to: vec![], place: Places::new(most) };
            let mut cons_cache: Vec<u8> = vec![0; s_count * p_count];
            macro_rules! cons {
                ($s:expr, $p:expr) => {{
                    let k = $s * p_count + $p;
                    if cons_cache[k] == 0 {
                        let mut ok = true;
                        for pr in &tb.parts[$p].preds {
                            if !self.eval_le(pr, $s, -1)? {
                                ok = false;
                                break;
                            }
                        }
                        cons_cache[k] = if ok { 2 } else { 1 };
                    }
                    cons_cache[k] == 2
                }};
            }
            macro_rules! get_node {
                ($s:expr, $p:expr) => {{
                    let k = $s * p_count + $p;
                    let known = if dense { node_tab[k] } else { node_id.get(&(k as u64)).copied().unwrap_or(u32::MAX) };
                    if known != u32::MAX {
                        known
                    } else {
                        let id = n_state.len() as u32;
                        if dense {
                            node_tab[k] = id;
                        } else {
                            node_id.insert(k as u64, id);
                        }
                        n_state.push($s as u32);
                        n_part.push($p as u32);
                        id
                    }
                }};
            }
            let mut init_nodes: Vec<u32> = vec![];
            for &s in &c.inits {
                if s as usize >= s_count {
                    continue;
                }
                for &p in &tb.init {
                    if cons!(s as usize, p) {
                        init_nodes.push(get_node!(s as usize, p));
                    }
                }
            }
            let mut n = 0;
            while n < n_state.len() {
                let (s, p) = (n_state[n] as usize, n_part[n] as usize);
                adj.start.push(adj.to.len());
                for e in self.e_start[s]..self.e_start[s + 1] {
                    let t = self.e_to[e as usize] as usize;
                    if t >= s_count {
                        continue; // partial graph: a state that has not been expanded yet
                    }
                    for &q in &tb.parts[p].succ {
                        if !cons!(t, q) {
                            continue;
                        }
                        let id = get_node!(t, q);
                        adj.to.push(id);
                        adj.place.push(e - self.e_start[s]);
                    }
                }
                n += 1;
            }
            adj.start.push(adj.to.len());
            drop(node_tab);
            drop(node_id);
            drop(cons_cache);
            (n_state, n_part, adj, init_nodes)
        };
        let n_count = n_state.len();
        // group PEMs by their EA constraints
        let mut by_ea: Vec<(String, Vec<usize>)> = vec![];
        for (pi, pem) in pems.iter().enumerate() {
            let mut ks: Vec<String> = pem.ea.iter().map(|x| self.key(x)).collect();
            ks.sort();
            let k = ks.join(";");
            match by_ea.iter_mut().find(|g| g.0 == k) {
                Some(g) => g.1.push(pi),
                None => by_ea.push((k, vec![pi])),
            }
        }
        // (the group, the model and its witnesses, the components and the one that fulfils it)
        let mut violation: Option<(usize, usize, Vec<(u32, i64)>, Vec<i32>, i32)> = None;
        'groups: for (gi, (_, pem_ids)) in by_ea.iter().enumerate() {
            let ea: &[L] = &pems[pem_ids[0]].ea;
            // iterative Tarjan
            let mut index: Vec<i32> = vec![-1; n_count];
            let mut low: Vec<i32> = vec![0; n_count];
            let mut on_stack: Vec<bool> = vec![false; n_count];
            let mut comp: Vec<i32> = vec![-1; n_count];
            let mut stack: Vec<u32> = vec![];
            let (mut idx, mut ncomp) = (0i32, 0i32);
            let mut call_n: Vec<u32> = vec![];
            let mut call_j: Vec<usize> = vec![];
            for root in 0..n_count {
                if index[root] != -1 {
                    continue;
                }
                call_n.push(root as u32);
                call_j.push(0);
                index[root] = idx;
                low[root] = idx;
                idx += 1;
                stack.push(root as u32);
                on_stack[root] = true;
                while let Some(&nn) = call_n.last() {
                    let n = nn as usize;
                    let mut j = *call_j.last().unwrap();
                    let mut pushed = false;
                    while j < adj.len(n) {
                        let w = adj.to(n, j) as usize;
                        if !self.edge_ok(ea, &n_state, &adj, n, j)? {
                            j += 1;
                            continue;
                        }
                        if index[w] == -1 {
                            *call_j.last_mut().unwrap() = j + 1;
                            index[w] = idx;
                            low[w] = idx;
                            idx += 1;
                            stack.push(w as u32);
                            on_stack[w] = true;
                            call_n.push(w as u32);
                            call_j.push(0);
                            pushed = true;
                            break;
                        }
                        if on_stack[w] && index[w] < low[n] {
                            low[n] = index[w];
                        }
                        j += 1;
                    }
                    if pushed {
                        continue;
                    }
                    call_n.pop();
                    call_j.pop();
                    if let Some(&par) = call_n.last() {
                        if low[n] < low[par as usize] {
                            low[par as usize] = low[n];
                        }
                    }
                    if low[n] == index[n] {
                        let mut members: Vec<u32> = vec![];
                        loop {
                            let w = stack.pop().unwrap();
                            on_stack[w as usize] = false;
                            comp[w as usize] = ncomp;
                            members.push(w);
                            if w as usize == n {
                                break;
                            }
                        }
                        let g = Graph { comp: &comp, cid: ncomp, n_state: &n_state, n_part: &n_part, adj: &adj, init_nodes: &init_nodes, ea };
                        let r = self.check_component(&members, pems, pem_ids, &tb, &g)?;
                        ncomp += 1;
                        if let Some((pi, targets)) = r {
                            violation = Some((gi, pi, targets, comp, ncomp - 1));
                            break 'groups;
                        }
                    }
                }
            }
        }
        let Some((gi, pi, mut targets, comp, cid)) = violation else { return Ok(None) };
        // The verdict is in; what is printed is decided here, after the loops, so that they are
        // the same code as without this.
        if !self.view && p_count > 1 {
            tlc_order(&n_state, &mut adj, &init_nodes, s_count, &mut targets);
        }
        let ea: &[L] = &pems[by_ea[gi].1[0]].ea;
        let g = Graph { comp: &comp, cid, n_state: &n_state, n_part: &n_part, adj: &adj, init_nodes: &init_nodes, ea };
        Ok(Some(self.chosen(&tb, pems, &by_ea[gi..], pi, &targets, &g)?))
    }

    // ---- the graph under a VIEW ----
    /// The states of the last check that are not kept states, and their steps, go.
    fn drop_extras(&mut self) {
        self.n_class.clear();
        if self.extra.is_empty() {
            return;
        }
        let e = self.e_start[self.s] as usize;
        self.e_start.truncate(self.s + 1);
        self.e_to.truncate(e);
        self.e_act.truncate(e);
        for v in self.state_cache.iter_mut() {
            v.truncate(self.s);
        }
        for v in self.edge_cache.iter_mut() {
            v.truncate(e);
        }
        self.extra.clear();
        self.extra_to.clear();
        self.extra_lvl.clear();
    }
    /// `st`, a state with the fingerprint of kept state `class`, as a state of the graph: its steps
    /// are computed here, since the search took those of the kept state only.
    fn add_extra(&mut self, st: StateRef, class: u32, level: i64) -> R<usize> {
        let (to, by, cls) = {
            let _at = self.at_level(level, level + 1);
            self.checker.steps_from(&st)?
        };
        self.extra_lvl.push(level);
        self.e_to.extend_from_slice(&cls);
        self.e_act.extend(by.iter().map(|&a| a as i32));
        // stuttering self-loop
        self.e_to.push(class);
        self.e_act.push(-1);
        self.e_start.push(self.e_to.len() as u32);
        self.extra.push(st);
        self.extra_to.push(to);
        Ok(self.s + self.extra.len() - 1)
    }
    /// The state that step `place` of state `s` really leads to (not the stuttering step).
    fn step_to(&mut self, s: usize, place: usize) -> R<StateRef> {
        let c = self.checker;
        if s >= self.s {
            return Ok(self.extra_to[s - self.s][place].clone());
        }
        match &mut self.again {
            Some(memo) => c.step_again(&c.state_again(s, memo)?, place),
            None => Ok(c.steps.real(c.steps.of(s).start + place).unwrap()),
        }
    }
    /// Is the state that step `place` of state `s` leads to consistent with particle `p`
    /// (TBGraphNode.isConsistent)? The state itself for the stuttering step, which is the last.
    fn step_cons(&mut self, tb: &Tableau, s: usize, place: usize, p: usize) -> R<bool> {
        let e = self.e_start[s] as usize + place;
        if e + 1 == self.e_start[s + 1] as usize {
            for pr in &tb.parts[p].preds {
                if !self.eval_le(pr, s, -1)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        if s < self.s && self.again.is_some() {
            // the search evaluated the predicates there (every state before `s` has a stuttering step)
            let w = self.step_w;
            let at = (e - s) * w;
            let mut open = false;
            for pr in &tb.parts[p].preds {
                match row_le(pr, &self.step_rows[at..at + w], &self.step_slot) {
                    Some(true) => {}
                    Some(false) => return Ok(false),
                    None => {
                        open = true;
                        break;
                    }
                }
            }
            if !open {
                return Ok(true);
            }
        }
        let t = self.step_to(s, place)?;
        let _at = self.lvl.then(|| self.level(s) + 1).and_then(|l| self.at_level(l, l + 1));
        for pr in &tb.parts[p].preds {
            if !eval_plain(self, pr, &t)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
    /// The graph TLC checks under a VIEW. TLC names a node by the fingerprint of the view and a
    /// particle, and builds the graph while it searches (LiveCheck.addNextState), from the states it
    /// has at hand at that moment; they are not always the states the search keeps:
    /// - whether a step leads to a node is asked of the state the step really leads to, and the
    ///   first step that leads to a node makes the only edge to it;
    /// - a node first met before its state was expanded gets the steps of the kept state when that
    ///   is expanded; a node first met afterwards is expanded at once, with the state the step
    ///   really led to, its own steps (the stuttering step first) and its own values of the
    ///   predicates;
    /// - without a tableau (`plain`) every kept state is one node, and of the steps to a state that
    ///   was expanded earlier only the first is an edge.
    /// So the result need not be a graph of behaviours of the specification, and a property may hold
    /// or fail here that does not in the specification; it is what TLC reports. TLC takes the steps
    /// of a state in the order of a hash table of the successors, we take them in the order of the
    /// search: where that changes the result, TLC's changes from run to run with its fingerprint seed.
    ///
    /// Two things TLC does while it searches leave their mark on the graph when the search goes on
    /// (`expanded`). `early`: the branch has the shape of a safety property; the first node expanded
    /// with a state of its own that can stay in that state with the empty particle would have ended
    /// the search with a counterexample, and is left without steps. `skip`: a state this branch was
    /// never told of (`Checker::onfly_lost`); its nodes have no steps.
    fn view_product(&mut self, tb: &Tableau, plain: bool, early: bool, skip: usize) -> R<(Vec<u32>, Vec<u32>, Adj, Vec<u32>)> {
        let c = self.checker;
        let s_count = self.s;
        self.drop_extras();
        let mut g = ViewGraph { rec: HashMap::new(), n_state: vec![], n_part: vec![], edges: vec![], pending: HashMap::new() };
        let mut init_nodes: Vec<u32> = vec![];
        if plain {
            g.n_state = (0..s_count as u32).collect();
            g.n_part = vec![0; s_count];
            self.n_class = g.n_state.clone();
            init_nodes = c.inits.iter().copied().filter(|&s| (s as usize) < s_count).collect();
            for i in 0..s_count {
                let count = if i == skip { 0 } else { (self.e_start[i + 1] - self.e_start[i]) as usize };
                let mut out: Vec<(u32, u32)> = Vec::with_capacity(count);
                for place in 0..count {
                    let t = self.e_to[self.e_start[i] as usize + place];
                    if t as usize >= s_count {
                        continue; // partial graph: a state that has not been expanded yet
                    }
                    if self.lvl && place + 1 == count && self.twin(i) {
                        continue; // TLC has the step to the state itself only
                    }
                    // (LiveChecker.addNextState: a node that is written already gets one edge)
                    if t as usize >= i || t as usize == skip || !out.iter().any(|x| x.0 == t) {
                        out.push((t, place as u32));
                    }
                }
                g.edges.push(out);
            }
        } else {
            let node = |g: &mut ViewGraph, n_class: &mut Vec<u32>, t: u32, p: usize| -> u32 {
                let id = g.n_state.len() as u32;
                g.rec.insert((t as u64) << 32 | p as u64, id);
                g.n_state.push(t);
                g.n_part.push(p as u32);
                g.edges.push(vec![]);
                n_class.push(t);
                id
            };
            let mut n_class = vec![];
            for &s in &c.inits {
                if s as usize >= s_count {
                    continue;
                }
                for &p in &tb.init {
                    let mut holds = true;
                    for pr in &tb.parts[p].preds {
                        holds = holds && self.eval_le(pr, s as usize, -1)?;
                    }
                    if holds {
                        init_nodes.push(node(&mut g, &mut n_class, s, p));
                        g.pending.entry(s).or_default().push(p as u32);
                    }
                }
            }
            // (node, its state, the step and the particle to look at next, the stuttering step first)
            let mut todo: Vec<(u32, usize, usize, usize, bool)> = vec![];
            let mut hit = false;
            for i in (0..s_count).filter(|i| *i != skip) {
                for p in g.pending.remove(&(i as u32)).unwrap_or_default() {
                    todo.push((g.rec[&((i as u64) << 32 | p as u64)], i, 0, 0, false));
                    while let Some(f) = todo.last_mut() {
                        let (n, s) = (f.0, f.1);
                        let count = (self.e_start[s + 1] - self.e_start[s]) as usize;
                        let succ = &tb.parts[g.n_part[n as usize] as usize].succ;
                        if f.2 == count {
                            todo.pop();
                            continue;
                        }
                        if f.3 == succ.len() {
                            f.2 += 1;
                            f.3 = 0;
                            continue;
                        }
                        let place = if !f.4 { f.2 } else if f.2 == 0 { count - 1 } else { f.2 - 1 };
                        if self.lvl && place + 1 == count && self.twin(s) {
                            f.2 += 1; // TLC has the step to the state itself only
                            continue;
                        }
                        let q = succ[f.3];
                        f.3 += 1;
                        let t = self.e_to[self.e_start[s] as usize + place];
                        if t == u32::MAX {
                            continue; // a state the search never met: nothing is known of it
                        }
                        let known = g.rec.get(&((t as u64) << 32 | q as u64)).copied();
                        if known.is_some_and(|k| g.edges[n as usize].iter().any(|x| x.0 == k)) {
                            continue;
                        }
                        if !self.step_cons(tb, s, place, q)? {
                            continue;
                        }
                        if early && !hit && f.4 && place + 1 == count && tb.parts[q].set.is_empty() {
                            hit = true;
                            todo.pop();
                            continue;
                        }
                        let k = match known {
                            Some(k) => k,
                            None => node(&mut g, &mut n_class, t, q),
                        };
                        g.edges[n as usize].push((k, place as u32));
                        if known.is_none() {
                            if t as usize <= i && t as usize != skip {
                                // its state is expanded already: the node is expanded here
                                let at = if place + 1 == count {
                                    s
                                } else {
                                    let st = self.step_to(s, place)?;
                                    let level = if self.lvl { self.level(s) + 1 } else { 0 };
                                    self.add_extra(st, t, level)?
                                };
                                g.n_state[k as usize] = at as u32;
                                todo.push((k, at, 0, 0, true));
                            } else {
                                g.pending.entry(t).or_default().push(q as u32);
                            }
                        }
                    }
                }
            }
            self.n_class = n_class;
        }
        let most = (0..s_count + self.extra.len()).map(|s| self.e_start[s + 1] - self.e_start[s]).max().unwrap_or(0);
        let mut adj = Adj { start: Vec::with_capacity(g.edges.len() + 1), to: vec![], place: Places::new(most) };
        for out in &g.edges {
            adj.start.push(adj.to.len());
            for &(k, place) in out {
                adj.to.push(k);
                adj.place.push(place);
            }
        }
        adj.start.push(adj.to.len());
        Ok((g.n_state, g.n_part, adj, init_nodes))
    }
    /// The state TLC prints after `prev` in a counterexample under a VIEW for the kept state `kept`,
    /// and its action: the first state with that fingerprint that `prev` steps to (Tool.getState).
    fn view_shown(&self, prev: &StateRef, at: usize, kept: &StateRef) -> R<Option<(StateRef, usize)>> {
        let c = self.checker;
        let (mut succs, mut acts) = (vec![], vec![]);
        // (`prev` is state number `at` of the counterexample, which is its level there)
        let _at = self.at_level(at as i64, at as i64 + 1);
        let extra = c.ev.extra_generated.get();
        let r = c.successors(prev, &mut succs, &mut acts);
        c.ev.extra_generated.set(extra);
        r?;
        let fp = c.fingerprint(kept)?;
        for (t, a) in succs.into_iter().zip(acts) {
            if c.fingerprint(&t)? == fp {
                return Ok(Some((t, a as usize)));
            }
        }
        Ok(None)
    }

    fn edge_ok(&mut self, ea: &[L], n_state: &[u32], adj: &Adj, n: usize, j: usize) -> R<bool> {
        for x in ea {
            if !self.eval_le(x, n_state[n] as usize, adj.edge(n, j, n_state, &self.e_start) as i64)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The first of the models `pem_ids` that the component fulfils, and a witness of each of its
    /// conditions (a node, or a node and one of its edges).
    fn check_component(&mut self, members: &[u32], pems: &[Pem], pem_ids: &[usize], tb: &Tableau, g: &Graph) -> R<Option<(usize, Vec<(u32, i64)>)>> {
        // must contain at least one internal edge
        let mut has_edge = false;
        'outer: for &n in members {
            let n = n as usize;
            for j in 0..g.adj.len(n) {
                if g.comp[g.adj.to(n, j) as usize] == g.cid && self.edge_ok(g.ea, g.n_state, g.adj, n, j)? {
                    has_edge = true;
                    break 'outer;
                }
            }
        }
        if !has_edge {
            return Ok(None);
        }
        // promises
        let mut promise_nodes: Vec<u32> = vec![];
        for (pev, pbody) in &tb.promises {
            let mut found: Option<u32> = None;
            for &n in members {
                let set = &tb.parts[g.n_part[n as usize] as usize].set;
                if !set.contains(pev) || set.contains(pbody) {
                    found = Some(n);
                    break;
                }
            }
            match found {
                None => return Ok(None),
                Some(n) => promise_nodes.push(n),
            }
        }
        for &pi in pem_ids {
            let pem = &pems[pi];
            let mut targets: Vec<(u32, i64)> = promise_nodes.iter().map(|n| (*n, -1)).collect();
            let mut ok = true;
            for x in &pem.ae_state {
                let mut found: Option<u32> = None;
                for &n in members {
                    if self.eval_le(x, g.n_state[n as usize] as usize, -1)? {
                        found = Some(n);
                        break;
                    }
                }
                match found {
                    None => {
                        ok = false;
                        break;
                    }
                    Some(n) => targets.push((n, -1)),
                }
            }
            if !ok {
                continue;
            }
            for x in &pem.ae_action {
                let mut found: Option<(u32, i64)> = None;
                'find: for &n in members {
                    let nu = n as usize;
                    for j in 0..g.adj.len(nu) {
                        if g.comp[g.adj.to(nu, j) as usize] == g.cid
                            && self.edge_ok(g.ea, g.n_state, g.adj, nu, j)?
                            && self.eval_le(x, g.n_state[nu] as usize, g.adj.edge(nu, j, g.n_state, &self.e_start) as i64)?
                        {
                            found = Some((n, j as i64));
                            break 'find;
                        }
                    }
                }
                match found {
                    None => {
                        ok = false;
                        break;
                    }
                    Some(t) => targets.push(t),
                }
            }
            if !ok {
                continue;
            }
            return Ok(Some((pi, targets)));
        }
        Ok(None)
    }

    // BFS helper: shortest path from `from` to a node satisfying `goal`; `inside` restricts to the component.
    fn bfs(&mut self, g: &Graph, from: &[u32], goal: &dyn Fn(u32) -> bool, inside: bool, min_len: usize) -> R<Option<(Vec<u32>, Vec<u32>)>> {
        let n_count = g.n_state.len();
        let mut prev: Vec<i64> = vec![-2; n_count];
        let mut prev_e: Vec<i64> = vec![-1; n_count];
        let mut q: Vec<u32> = vec![];
        if min_len == 0 {
            for &f in from {
                if prev[f as usize] == -2 {
                    prev[f as usize] = -1;
                    q.push(f);
                }
            }
        } else {
            // paths of length >= 1: seed with successors
            for &f in from {
                let fu = f as usize;
                for j in 0..g.adj.len(fu) {
                    let w = g.adj.to(fu, j) as usize;
                    if inside && (g.comp[w] != g.cid || !self.edge_ok(g.ea, g.n_state, g.adj, fu, j)?) {
                        continue;
                    }
                    if prev[w] == -2 {
                        prev[w] = -3 - f as i64;
                        prev_e[w] = g.adj.edge(fu, j, g.n_state, &self.e_start) as i64;
                        q.push(w as u32);
                    }
                }
            }
        }
        let mut h = 0;
        while h < q.len() {
            let n = q[h];
            h += 1;
            if goal(n) {
                let mut nodes: Vec<u32> = vec![];
                let mut edges: Vec<u32> = vec![];
                let mut x = n;
                loop {
                    nodes.push(x);
                    let p = prev[x as usize];
                    if p == -1 {
                        break;
                    }
                    edges.push(prev_e[x as usize] as u32);
                    if p <= -3 {
                        nodes.push((-3 - p) as u32);
                        break;
                    }
                    x = p as u32;
                }
                nodes.reverse();
                edges.reverse();
                return Ok(Some((nodes, edges)));
            }
            let nu = n as usize;
            for j in 0..g.adj.len(nu) {
                let w = g.adj.to(nu, j) as usize;
                if inside && (g.comp[w] != g.cid || !self.edge_ok(g.ea, g.n_state, g.adj, nu, j)?) {
                    continue;
                }
                if prev[w] == -2 {
                    prev[w] = n as i64;
                    prev_e[w] = g.adj.edge(nu, j, g.n_state, &self.e_start) as i64;
                    q.push(w as u32);
                }
            }
        }
        Ok(None)
    }

    fn counterexample(&mut self, targets: &[(u32, i64)], g: &Graph) -> R<CheckResult> {
        let internal = || err::<(Vec<u32>, Vec<u32>)>("error", "internal error: no path while building a liveness counterexample".into());
        let comp = g.comp;
        let cid = g.cid;
        let (pre_nodes, pre_edges) = match self.bfs(g, g.init_nodes, &|n| comp[n as usize] == cid, false, 0)? {
            Some(p) => p,
            None => internal()?,
        };
        let entry = *pre_nodes.last().unwrap();
        // cycle through all targets and back to entry
        let mut cyc_nodes: Vec<u32> = vec![entry];
        let mut cyc_edges: Vec<u32> = vec![];
        let mut cur = entry;
        for &(tn, te) in targets {
            if cur != tn {
                let (pn, pe) = match self.bfs(g, &[cur], &|n| n == tn, true, 0)? {
                    Some(p) => p,
                    None => internal()?,
                };
                cyc_nodes.extend_from_slice(&pn[1..]);
                cyc_edges.extend_from_slice(&pe);
                cur = tn;
            }
            if te >= 0 {
                let w = g.adj.to(cur as usize, te as usize);
                cyc_nodes.push(w);
                cyc_edges.push(g.adj.edge(cur as usize, te as usize, g.n_state, &self.e_start));
                cur = w;
            }
        }
        if cur != entry || cyc_edges.is_empty() {
            let (pn, pe) = match self.bfs(g, &[cur], &|n| n == entry, true, if cur == entry { 1 } else { 0 })? {
                Some(p) => p,
                None => internal()?,
            };
            cyc_nodes.extend_from_slice(&pn[1..]);
            cyc_edges.extend_from_slice(&pe);
        }
        // project onto states
        let pre: Vec<i64> = pre_nodes.iter().map(|&n| self.state_of(g, n)).collect();
        let cyc: Vec<i64> = cyc_nodes.iter().map(|&n| self.state_of(g, n)).collect();
        let act_of = |e: &u32| Some(self.e_act[*e as usize]).filter(|a| *a >= 0).map(|a| a as usize);
        let pre_acts: Vec<Option<usize>> = pre_edges.iter().map(act_of).collect();
        let cyc_acts: Vec<Option<usize>> = cyc_edges.iter().map(act_of).collect();
        self.lasso(&pre, &pre_acts, &cyc, &cyc_acts)
    }

    /// The state a node is shown as: under a VIEW the one kept for its fingerprint.
    fn state_of(&self, g: &Graph, n: u32) -> i64 {
        (if self.view { self.n_class[n as usize] } else { g.n_state[n as usize] }) as i64
    }

    // ---- the counterexample TLC prints ----
    // Once a component is known to hold a counterexample, TLC's own search is followed to find the one
    // TLC prints (tlc2.tool.liveness.LiveWorker: checkSccs, checkComponent, printTrace with dfsPostFix
    // and bfsPostFix; TableauDiskGraph.getPath). It differs from the search above in what decides the
    // result: the models of a branch are taken one after the other, each with a depth-first search
    // from the initial nodes that takes the last edge of a node first; the cycle starts at the node
    // of the component that this search met first; the prefix is a shortest path to that very node.
    // TLC keeps the successors of a state in the order of a hash table of their fingerprints, so the
    // order of the edges here is not TLC's, and the result is TLC's only where that order does not
    // decide it.

    /// The counterexample to print once the component of `g` is known to fulfil model `pi` with the
    /// witnesses `targets`. Which one that is, is for TLC's own search to say (`tlc_choice`); the
    /// lasso through the witnesses is what is left when that search cannot finish (a predicate that
    /// cannot be evaluated). Kept out of `check_group`, which a run without a violation never leaves
    /// this way.
    #[cold]
    #[inline(never)]
    fn chosen(&mut self, tb: &Tableau, pems: &[Pem], groups: &[(String, Vec<usize>)], pi: usize, targets: &[(u32, i64)], g: &Graph) -> R<CheckResult> {
        match self.tlc_choice(tb, pems, groups, pi, g) {
            Ok(Some(r)) => Ok(r),
            _ => self.counterexample(targets, g),
        }
    }

    /// TLC's counterexample when model `upto` is fulfilled by some component and the models before
    /// it in `groups` may be (those with the same `<>[]` conditions together): that of the first
    /// model, in the order of the models, that some component fulfils. The models of a group meet
    /// the same components in the same order, so one search does for all of them.
    fn tlc_choice(&mut self, tb: &Tableau, pems: &[Pem], groups: &[(String, Vec<usize>)], upto: usize, g: &Graph) -> R<Option<CheckResult>> {
        // (the model, the node its component was entered by, the component)
        let mut best: Option<(usize, u32, Vec<u32>)> = None;
        for (_, ids) in groups {
            let below = best.as_ref().map_or(upto + 1, |b| b.0);
            let ids: Vec<usize> = ids.iter().copied().filter(|i| *i < below).collect();
            if !ids.is_empty() {
                best = self.tlc_search(tb, pems, &ids, g)?.or(best);
            }
        }
        let Some((i, root, members)) = best else { return Ok(None) };
        let mut link: Vec<u32> = vec![0; g.n_state.len()];
        for &m in &members {
            link[m as usize] = TLC_COM;
        }
        Ok(Some(self.tlc_trace(tb, &pems[i], g, root, &members, &link)?))
    }

    /// LiveWorker.checkSccs for the models `ids`, which have the same `<>[]` conditions: the
    /// components in the order TLC completes them. The first of the models that some component
    /// fulfils, with the first such component and the node the search entered it by.
    fn tlc_search(&mut self, tb: &Tableau, pems: &[Pem], ids: &[usize], g: &Graph) -> R<Option<(usize, u32, Vec<u32>)>> {
        let ea: &[L] = &pems[ids[0]].ea;
        let mut found: Option<(usize, u32, Vec<u32>)> = None;
        let n_count = g.n_state.len();
        // 0: not met; the number of the node in the order they are met; and when its component is done
        let mut link: Vec<u32> = vec![0; n_count];
        let mut low: Vec<u32> = vec![0; n_count];
        let mut met = 0u32;
        // where a search starts: the initial nodes, then the nodes that an edge the model rules out
        // led to (TLC's nodeQueue)
        let mut roots: VecDeque<u32> = g.init_nodes.iter().copied().collect();
        let mut com: Vec<u32> = vec![];
        // (node, how many of its edges are still to take: the last one first)
        let mut frames: Vec<(u32, u32)> = vec![];
        while let Some(root) = roots.pop_front() {
            if link[root as usize] != 0 {
                continue;
            }
            let mut enter = Some(root);
            loop {
                if let Some(n) = enter.take() {
                    let nu = n as usize;
                    met += 1;
                    link[nu] = met;
                    low[nu] = met;
                    let s = g.n_state[nu] as usize;
                    let mut dead = false;
                    if g.adj.len(nu) > 0 {
                        // what the model asks of the state alone rules out every edge at once
                        for x in ea.iter().take_while(|x| lvl(x) <= 1) {
                            if !self.eval_le(x, s, -1)? {
                                dead = true;
                                break;
                            }
                        }
                    }
                    if dead {
                        for &w in &g.adj.to[g.adj.start[nu]..g.adj.start[nu + 1]] {
                            if link[w as usize] == 0 {
                                roots.push_back(w);
                            }
                        }
                        link[nu] = TLC_DONE;
                        continue;
                    }
                    com.push(n);
                    if !ea.is_empty() {
                        for j in 0..g.adj.len(nu) {
                            let w = g.adj.to(nu, j);
                            if link[w as usize] == 0 && !self.edge_ok(ea, g.n_state, g.adj, nu, j)? {
                                roots.push_back(w);
                            }
                        }
                    }
                    frames.push((n, g.adj.len(nu) as u32));
                }
                let Some(&(n, left)) = frames.last() else { break };
                let nu = n as usize;
                if left > 0 {
                    let j = left as usize - 1;
                    frames.last_mut().unwrap().1 -= 1;
                    let w = g.adj.to(nu, j) as usize;
                    if link[w] == TLC_DONE || (!ea.is_empty() && !self.edge_ok(ea, g.n_state, g.adj, nu, j)?) {
                        continue;
                    }
                    if link[w] == 0 {
                        enter = Some(w as u32);
                    } else if link[w] < low[nu] {
                        low[nu] = link[w];
                    }
                    continue;
                }
                frames.pop();
                if low[nu] == link[nu] && com.last() == Some(&n) && !self.tlc_stutters(ea, g, nu)? {
                    // by itself and without a step to itself: no component to look at
                    com.pop();
                    link[nu] = TLC_DONE;
                } else if low[nu] == link[nu] {
                    // the component of `n`, the node met last first (the order TLC's table of the
                    // component has them in)
                    let at = com.iter().rposition(|m| *m == n).unwrap();
                    let members: Vec<u32> = com.drain(at..).rev().collect();
                    for &m in &members {
                        link[m as usize] = TLC_COM;
                    }
                    // (only a model before the one found already is of interest)
                    let below = found.as_ref().map_or(usize::MAX, |f| f.0);
                    let mut hit = None;
                    for &i in ids.iter().take_while(|i| **i < below) {
                        if self.tlc_fulfils(tb, &pems[i], g, &members, &link)? {
                            hit = Some(i);
                            break;
                        }
                    }
                    for &m in &members {
                        link[m as usize] = TLC_DONE;
                    }
                    if let Some(i) = hit {
                        found = Some((i, n, members));
                        if i == ids[0] {
                            return Ok(found);
                        }
                    }
                }
                if let Some(&(p, _)) = frames.last() {
                    if low[nu] < low[p as usize] {
                        low[p as usize] = low[nu];
                    }
                }
            }
        }
        Ok(found)
    }

    /// LiveWorker.isStuttering: node `n` has an edge to itself that the conditions `ea` allow (under
    /// SYMMETRY, where every step is an edge, it may have several).
    fn tlc_stutters(&mut self, ea: &[L], g: &Graph, n: usize) -> R<bool> {
        for j in (0..g.adj.len(n)).filter(|j| g.adj.to(n, *j) as usize == n) {
            if self.edge_ok(ea, g.n_state, g.adj, n, j)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// LiveWorker.checkComponent: whether the component `members` (marked in `link`) fulfils every
    /// condition of the model and every promise. (The order the nodes are asked in does not
    /// matter to the answer: the node the component was entered by first, where `tlc_trace` starts.)
    fn tlc_fulfils(&mut self, tb: &Tableau, pem: &Pem, g: &Graph, members: &[u32], link: &[u32]) -> R<bool> {
        for (pev, pbody) in &tb.promises {
            let fulfilling = |n: &u32| {
                let set = &tb.parts[g.n_part[*n as usize] as usize].set;
                !set.contains(pev) || set.contains(pbody)
            };
            if !members.iter().any(fulfilling) {
                return Ok(false);
            }
        }
        for x in &pem.ae_state {
            let mut found = false;
            for &n in members.iter().rev() {
                if self.eval_le(x, g.n_state[n as usize] as usize, -1)? {
                    found = true;
                    break;
                }
            }
            if !found {
                return Ok(false);
            }
        }
        for x in &pem.ae_action {
            let mut found = false;
            'find: for &n in members.iter().rev() {
                let nu = n as usize;
                for j in 0..g.adj.len(nu) {
                    if link[g.adj.to(nu, j) as usize] == TLC_COM
                        && self.edge_ok(&pem.ea, g.n_state, g.adj, nu, j)?
                        && self.eval_le(x, g.n_state[nu] as usize, g.adj.edge(nu, j, g.n_state, &self.e_start) as i64)?
                    {
                        found = true;
                        break 'find;
                    }
                }
            }
            if !found {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// LiveWorker.printTrace for the component `members` (marked in `link`) that the search entered
    /// at `root`.
    fn tlc_trace(&mut self, tb: &Tableau, pem: &Pem, g: &Graph, root: u32, members: &[u32], link: &[u32]) -> R<CheckResult> {
        const NONE: u32 = u32::MAX;
        let ea: &[L] = &pem.ea;
        let lost = || err::<CheckResult>("error", "internal error: no path while building a liveness counterexample".into());
        // The prefix (getPath): breadth first from the initial nodes, over every edge, to `root` itself.
        let mut pre: Vec<u32> = vec![root];
        if !g.init_nodes.contains(&root) {
            let mut from: Vec<u32> = vec![NONE; g.n_state.len()];
            let mut queue: VecDeque<u32> = VecDeque::new();
            for &i in g.init_nodes {
                if from[i as usize] == NONE {
                    from[i as usize] = i;
                    queue.push_back(i);
                }
            }
            let mut at = NONE;
            'prefix: while let Some(c) = queue.pop_front() {
                for &w in &g.adj.to[g.adj.start[c as usize]..g.adj.start[c as usize + 1]] {
                    if w == root {
                        at = c;
                        break 'prefix;
                    }
                    if from[w as usize] == NONE {
                        from[w as usize] = c;
                        queue.push_back(w);
                    }
                }
            }
            if at == NONE {
                return lost();
            }
            loop {
                pre.push(at);
                if from[at as usize] == at {
                    break;
                }
                at = from[at as usize];
            }
            pre.reverse();
        }
        // The walk (dfsPostFix): from `root` along edges of the component until every condition of
        // the model and every promise has been met on the way. An edge that meets a new condition is
        // taken at once; a node that met one is left by its last edge; otherwise the walk goes to
        // the last node not visited since the last condition was met, and back when there is none.
        let mut got_state = vec![false; pem.ae_state.len()];
        let mut got_action = vec![false; pem.ae_action.len()];
        let mut got_promise = vec![false; tb.promises.len()];
        let mut open = got_state.len() + got_action.len() + got_promise.len();
        // (a node is seen when it has the number of the round: a round ends when a condition is met)
        let mut seen: Vec<u32> = vec![0; g.n_state.len()];
        let mut round = 1;
        seen[root as usize] = round;
        let mut walk: Vec<u32> = vec![];
        let mut cur = root;
        while open > 0 {
            let open0 = open;
            loop {
                let cu = cur as usize;
                let s = g.n_state[cu] as usize;
                for (i, x) in pem.ae_state.iter().enumerate() {
                    if !got_state[i] && self.eval_le(x, s, -1)? {
                        got_state[i] = true;
                        open -= 1;
                    }
                }
                let set = &tb.parts[g.n_part[cu] as usize].set;
                for (i, (pev, pbody)) in tb.promises.iter().enumerate() {
                    if !got_promise[i] && (!set.contains(pev) || set.contains(pbody)) {
                        got_promise[i] = true;
                        open -= 1;
                    }
                }
                if open == 0 {
                    break;
                }
                let open1 = open;
                let (mut last_in, mut last_new) = (NONE, NONE);
                for j in 0..g.adj.len(cu) {
                    let w = g.adj.to(cu, j);
                    if link[w as usize] != TLC_COM || !self.edge_ok(ea, g.n_state, g.adj, cu, j)? {
                        continue;
                    }
                    last_in = w;
                    let e = g.adj.edge(cu, j, g.n_state, &self.e_start) as i64;
                    for (k, x) in pem.ae_action.iter().enumerate() {
                        if !got_action[k] && self.eval_le(x, s, e)? {
                            got_action[k] = true;
                            open -= 1;
                        }
                    }
                    if open < open1 {
                        break;
                    }
                    if seen[w as usize] != round {
                        last_new = w;
                    }
                }
                if open < open0 {
                    if last_in == NONE {
                        return lost();
                    }
                    walk.push(cur);
                    cur = last_in;
                    round += 1;
                    break;
                }
                while last_new == NONE {
                    // (going back, TLC takes the first node not visited, whatever the edge)
                    cur = match walk.pop() {
                        Some(b) => b,
                        None => return lost(),
                    };
                    let cu = cur as usize;
                    last_new = (0..g.adj.len(cu)).map(|j| g.adj.to(cu, j)).find(|w| link[*w as usize] == TLC_COM && seen[*w as usize] != round).unwrap_or(NONE);
                }
                walk.push(cur);
                cur = last_new;
                seen[cur as usize] = round;
            }
        }
        // Back to `root` (bfsPostFix): breadth first over the states of the component, each with all
        // its nodes in the component, to the first edge that leads to `root`.
        let mut back: Vec<i64> = vec![];
        if cur != root {
            drop(seen);
            // the nodes of the component by the state they are shown as, in the order of `members`
            // (the first of a state, and the next after each)
            let most = members.iter().map(|m| self.state_of(g, *m)).max().unwrap_or(0) as usize;
            let mut first: Vec<u32> = vec![NONE; most + 1];
            let mut next: Vec<u32> = vec![NONE; g.n_state.len()];
            for &m in members.iter().rev() {
                next[m as usize] = std::mem::replace(&mut first[self.state_of(g, m) as usize], m);
            }
            // (the state a state was reached from; the first one from itself)
            let start = self.state_of(g, cur);
            let mut parent: Vec<u32> = vec![NONE; first.len()];
            parent[start as usize] = start as u32;
            let mut queue: VecDeque<i64> = VecDeque::new();
            let mut at = start;
            'back: loop {
                let mut m = first[at as usize];
                while m != NONE {
                    let mu = m as usize;
                    for j in 0..g.adj.len(mu) {
                        let w = g.adj.to(mu, j);
                        if w == m || !self.edge_ok(ea, g.n_state, g.adj, mu, j)? {
                            continue;
                        }
                        if w == root {
                            break 'back;
                        }
                        let t = self.state_of(g, w);
                        if first.get(t as usize).is_some_and(|m| *m != NONE) && parent[t as usize] == NONE {
                            parent[t as usize] = at as u32;
                            queue.push_back(t);
                        }
                    }
                    m = next[mu];
                }
                at = match queue.pop_front() {
                    Some(t) => t,
                    None => return lost(),
                };
            }
            while at != start {
                back.push(at);
                at = parent[at as usize] as i64;
            }
            back.push(start);
        }
        // The cycle: the walk, then the way back; TLC drops a state that repeats the one before it.
        for &n in walk.iter().rev() {
            let t = self.state_of(g, n);
            if back.last() != Some(&t) {
                back.push(t);
            }
        }
        let first = self.state_of(g, root);
        if back.last() == Some(&first) {
            back.pop();
        }
        let mut cyc: Vec<i64> = vec![first];
        cyc.extend(back.iter().rev());
        if cyc.len() > 1 {
            cyc.push(first);
        }
        let pre: Vec<i64> = pre.iter().map(|&n| self.state_of(g, n)).collect();
        let pre_acts: Vec<Option<usize>> = pre.windows(2).map(|w| self.step_action(w[0], w[1])).collect();
        let cyc_acts: Vec<Option<usize>> = cyc.windows(2).map(|w| self.step_action(w[0], w[1])).collect();
        self.lasso(&pre, &pre_acts, &cyc, &cyc_acts)
    }

    /// The action of the first step from state `s` to state `t` (not asked under a VIEW).
    fn step_action(&self, s: i64, t: i64) -> Option<usize> {
        if self.view || s == t {
            return None;
        }
        let edges = self.e_start[s as usize] as usize..self.e_start[s as usize + 1] as usize;
        edges.into_iter().find(|e| self.e_to[*e] as i64 == t).and_then(|e| Some(self.e_act[e]).filter(|a| *a >= 0).map(|a| a as usize))
    }

    /// State `s` for a counterexample.
    fn shown(&mut self, s: usize) -> R<StateRef> {
        match &mut self.again {
            Some(memo) => self.checker.state_again(s, memo),
            None => Ok(self.checker.state_at(s)),
        }
    }

    /// The counterexample that goes through the states `pre` and then round the states `cyc`, each
    /// step by the action given for it (under a VIEW `view_shown` finds the step and its action).
    fn lasso(&mut self, pre: &[i64], pre_acts: &[Option<usize>], cyc: &[i64], cyc_acts: &[Option<usize>]) -> R<CheckResult> {
        let c = self.checker;
        let mut steps: Vec<TraceStep> = vec![];
        let mut last: i64 = -1;
        let view = self.view;
        for (i, &s) in pre.iter().enumerate() {
            if s == last {
                continue;
            }
            let mut step = TraceStep { state: self.shown(s as usize)?, action: if i == 0 { None } else { pre_acts[i - 1] }, id: s };
            if let (true, Some(prev)) = (view, steps.last()) {
                match self.view_shown(&prev.state, steps.len(), &step.state)? {
                    Some((t, a)) => (step.state, step.action) = (t, Some(a)),
                    None => return Ok(not_recovered(c, None)),
                }
            }
            steps.push(step);
            last = s;
        }
        let loop_start = steps.len() - 1;
        let mut loop_action: Option<usize> = None;
        let mut have_loop_action = false;
        for i in 1..cyc.len() {
            let s = cyc[i];
            if s == last {
                continue;
            }
            let mut step = TraceStep { state: self.shown(s as usize)?, action: cyc_acts[i - 1], id: s };
            if view {
                match self.view_shown(&steps.last().unwrap().state, steps.len(), &step.state)? {
                    Some((t, a)) => (step.state, step.action) = (t, Some(a)),
                    // (TLC looks for the step back to the cycle's first state after it has printed the rest)
                    None if i == cyc.len() - 1 => {
                        let mut r = c.result("liveness");
                        self.name_violated(&mut r, &steps, loop_start as i64);
                        r.trace = Some(steps);
                        return Ok(not_recovered(c, Some(r)));
                    }
                    None => return Ok(not_recovered(c, None)),
                }
            }
            if i == cyc.len() - 1 {
                // returns to the entry state
                loop_action = step.action;
                have_loop_action = loop_action.is_some();
                break;
            }
            steps.push(step);
            last = s;
        }
        if !have_loop_action && steps.len() - 1 > loop_start && steps[steps.len() - 1].id == steps[loop_start].id {
            loop_action = steps.pop().unwrap().action;
            have_loop_action = loop_action.is_some();
        }
        let stutter = steps.len() - 1 == loop_start && !have_loop_action;
        let mut r = c.result("liveness");
        let loop_to = if stutter { -1 } else { loop_start as i64 };
        self.name_violated(&mut r, &steps, loop_to);
        r.trace = Some(steps);
        r.loop_to = Some(loop_to);
        r.loop_action = loop_action;
        Ok(r)
    }
}

/// Under a VIEW a step of TLC's graph need not be a step of the state TLC has printed before it (the
/// graph has the steps of whichever state with that view was at hand). TLC then ends with this error
/// (Tool.getState, EC 2117) and exit status 1: before it prints anything, or, when the step is the one
/// back to the first state of the cycle, after the states (`shown`).
fn not_recovered(c: &Checker, shown: Option<CheckResult>) -> CheckResult {
    let text = "TLC threw an unexpected exception.\nThis was probably caused by an error in the spec or model.\nSee the User Output or TLC Console for clues to what happened.\nThe exception was a tlc2.tool.EvalException\n: Failed to recover the next state from its fingerprint.";
    let mut r = shown.unwrap_or_else(|| c.error(String::new(), None));
    r.message = Some(text.into());
    r.code = Some(1000);
    r.exit = Some(1);
    r.print_summary = false;
    r
}

/// Marks of a node in `Liveness::tlc_search`, above the numbers of the nodes: its component is the
/// one being looked at, or has been.
const TLC_COM: u32 = u32::MAX - 1;
const TLC_DONE: u32 = u32::MAX;

/// The edges of the product graph: those of node `n` are `start[n]..start[n + 1]` in `to` (the node
/// reached) and `place` (the edge of the state graph it comes from, as its place among the edges of
/// the node's state).
struct Adj {
    start: Vec<usize>,
    to: Vec<u32>,
    place: Places,
}
/// Small numbers, one per edge of the product graph (which has several times the edges of the state
/// graph), in as few bytes each as the largest of them needs.
enum Places {
    B1(Vec<u8>),
    B2(Vec<u16>),
    B4(Vec<u32>),
}
impl Places {
    /// For numbers below `most`.
    fn new(most: u32) -> Places {
        if most <= 1 << 8 {
            Places::B1(vec![])
        } else if most <= 1 << 16 {
            Places::B2(vec![])
        } else {
            Places::B4(vec![])
        }
    }
    #[inline]
    fn push(&mut self, x: u32) {
        match self {
            Places::B1(v) => v.push(x as u8),
            Places::B2(v) => v.push(x as u16),
            Places::B4(v) => v.push(x),
        }
    }
    #[inline]
    fn get(&self, i: usize) -> u32 {
        match self {
            Places::B1(v) => v[i] as u32,
            Places::B2(v) => v[i] as u32,
            Places::B4(v) => v[i],
        }
    }
    /// Moves the last `k` of the numbers `from..to` before the others.
    fn rotate(&mut self, from: usize, to: usize, k: usize) {
        match self {
            Places::B1(v) => v[from..to].rotate_right(k),
            Places::B2(v) => v[from..to].rotate_right(k),
            Places::B4(v) => v[from..to].rotate_right(k),
        }
    }
}
impl Adj {
    #[inline]
    fn len(&self, n: usize) -> usize {
        self.start[n + 1] - self.start[n]
    }
    #[inline]
    fn to(&self, n: usize, j: usize) -> u32 {
        self.to[self.start[n] + j]
    }
    /// The edge of the state graph that edge `j` of node `n` comes from (`e_start`: where the edges of
    /// each state start).
    #[inline]
    fn edge(&self, n: usize, j: usize, n_state: &[u32], e_start: &[u32]) -> u32 {
        e_start[n_state[n] as usize] + self.place.get(self.start[n] + j)
    }
}

/// Puts the edges of the product graph of a tableau in the order TLC has them in, as far as that
/// order is TLC's own choice. TLC gives a node its edges when its state is expanded, the successor
/// states in the order of a hash table (TableauLiveChecker.addNextState: nothing to follow there, the
/// edges stay as they are). But a node that is first met when its state has been expanded already
/// gets them at once, from the steps of the state taken again: the stuttering step first, then the
/// steps in the order of the actions (the other addNextState). Which nodes those are does not depend
/// on the order of anything: the states are expanded in the order of their numbers, and what is met
/// before a state is expanded is all that the nodes of the earlier states lead to. The witnesses
/// `targets` that are edges are found again where they have moved to.
#[cold]
#[inline(never)]
fn tlc_order(n_state: &[u32], adj: &mut Adj, init_nodes: &[u32], s_count: usize, targets: &mut [(u32, i64)]) {
    const NONE: u32 = u32::MAX;
    let at: Vec<u32> = targets.iter().map(|t| if t.1 < 0 { 0 } else { adj.place.get(adj.start[t.0 as usize] + t.1 as usize) }).collect();
    let to: Vec<u32> = targets.iter().map(|t| if t.1 < 0 { 0 } else { adj.to(t.0 as usize, t.1 as usize) }).collect();
    // the nodes met of each state that is still to be expanded, as a list through `next`
    let mut head: Vec<u32> = vec![NONE; s_count];
    let mut next: Vec<u32> = vec![NONE; n_state.len()];
    let mut met: Vec<bool> = vec![false; n_state.len()];
    for &n in init_nodes.iter().rev() {
        met[n as usize] = true;
        next[n as usize] = std::mem::replace(&mut head[n_state[n as usize] as usize], n);
    }
    let mut late: Vec<u32> = vec![];
    let mut todo: Vec<u32> = vec![];
    for s in 0..s_count {
        let mut n = head[s];
        while n != NONE {
            todo.push(n);
            n = next[n as usize];
        }
        while let Some(n) = todo.pop() {
            for &w in &adj.to[adj.start[n as usize]..adj.start[n as usize + 1]] {
                if met[w as usize] {
                    continue;
                }
                met[w as usize] = true;
                let t = n_state[w as usize] as usize;
                if t > s {
                    next[w as usize] = std::mem::replace(&mut head[t], w);
                } else {
                    late.push(w);
                    todo.push(w);
                }
            }
        }
    }
    drop((head, next, met));
    // met late: the edges that stay in the node's state go first
    for w in late {
        let (from, to) = (adj.start[w as usize], adj.start[w as usize + 1]);
        let stays = |e: &usize| n_state[adj.to[*e] as usize] == n_state[w as usize];
        if let Some(a) = (from..to).find(stays) {
            let k = (a..to).take_while(stays).count();
            adj.to[from..a + k].rotate_right(k);
            adj.place.rotate(from, a + k, k);
        }
    }
    for (i, t) in targets.iter_mut().enumerate().filter(|t| t.1 .1 >= 0) {
        let n = t.0 as usize;
        t.1 = (0..adj.len(n)).find(|j| adj.to(n, *j) == to[i] && adj.place.get(adj.start[n] + j) == at[i]).unwrap() as i64;
    }
}

struct Graph<'g> {
    comp: &'g [i32],
    cid: i32,
    n_state: &'g [u32],
    n_part: &'g [u32],
    adj: &'g Adj,
    init_nodes: &'g [u32],
    ea: &'g [L],
}

fn describe(e: &Fail) -> String {
    match e {
        Fail::Tla(t) => t.msg.clone(),
        Fail::Check { message, .. } => message.clone(),
        Fail::Found => String::new(),
    }
}

// ---- Periodic liveness checking (TLC's -lncheck) ----
//
// What TLC does (tlc2/tool/ModelChecker.java doPeriodicWork, AbstractChecker.runTLC, liveness/LiveCheck.java
// doLiveCheck / check / check0 / finalCheck, TLCGlobals.lnCheck):
//
// - The main thread waits 3 s after the workers start, then calls doPeriodicWork once every
//   progressInterval (60 s). With `-lncheck default` (any value but final, seqfinal, off) that stops
//   the workers and checks the temporal properties on the graph recorded so far, when (a) the graph has
//   grown by more than 10 % since the last check (livenessThreshold) and (b) liveness checking has used
//   less than 20 % of the run time so far (livenessRatio). Nodes of states that are not expanded yet
//   are "undone" and skipped. A violation ends the run with the counterexample and exit status 13.
// - It prints "Checking temporal properties for the current state space with N total distinct states"
//   (N = the nodes of the graphs, i.e. expanded states times branches) and "Finished checking temporal
//   properties in ...". The check at the end says "complete" instead and follows a progress line.
// - `-lncheck final` / `seqfinal`: only the check at the end. `-lncheck off`: no check at all.
//
// Both of TLC's conditions for *when* are wall-clock time: a run shorter than 3 s never has a periodic
// check, and which states the graph holds at a check depends on the speed of the machine. So TLC's
// output and counterexample under the default are not reproducible, and neither are its state counts
// when it finds a violation early. everystate replaces the clock by the size of the graph, which is
// what the clock stands for:
//
// - the first check runs when 65536 states have been expanded (`LNCHECK_FIRST`). TLC's first check, 3 s
//   after its start, saw between 700 and 320,000 expanded states on the models compared (104,000 on
//   test/liveness/LnShallow); 65536 is within that range, and above the size of every model with a
//   liveness violation in the recorded corpora, whose results therefore stay those of TLC's complete
//   run,
// - the next ones each time the number of expanded states has grown by the factor `LNCHECK_GROWTH`.
//   That subsumes TLC's 10 % rule, and a geometric schedule is the deterministic form of its 20 %
//   budget: the periodic checks before a given one walk at most 1/(GROWTH-1) of its graph, and a check
//   repeats only the graph work of the one before, not the evaluation of predicates (`Kept`). Measured
//   in ARCHITECTURE.md, "Liveness checking".
//
// A check runs between two expansions, at exactly that count, in the one-thread search and in the merge
// of the parallel search alike, so the verdict, the counts, the counterexample and the output are a
// function of the model alone: the same on every machine, every run and with any number of workers. A
// model with fewer than 65536 states behaves as it did before (and as TLC does when it needs less than
// 3 s). `EVERYSTATE_LNCHECK_FIRST` moves the first check (test hook).
//
// Soundness of a partial check: the graph is a subgraph of the complete one (expanded states, their
// recorded steps, stuttering), predicates and ENABLED are evaluated on the states themselves, so a
// lasso found in it is a behaviour of the specification that satisfies the fairness conditions and
// violates the property. Nothing is concluded from a check that finds none.

// ---- Safety-shaped temporal properties, during the search ----
//
// What TLC does (tlc2/tool/liveness/LiveCheck.java, TableauLiveChecker): it builds the graph of (state,
// tableau node) pairs while the search runs. Worker.run calls addNextState for a state when all its
// successors are generated (also after reporting a deadlock there), with the stuttering step among the
// successors. A pair is explored when its state is expanded ("done"). In the recursive addNextState
// (:869-960), when a tableau successor of the pair is consistent with the state and accepting
// (TBGraphNode.isAccepting: the empty particle, which only leads to itself) and one of the branch's
// possible error models has no []<> or <>[] condition (OrderOfSolution.hasEmptyPEM), the pair ends a
// counterexample: every promise is fulfilled and nothing is left to hold, so the path to it followed by
// stuttering violates the property. printErrorTrace (:796-860) prints "Temporal property ... was
// violated", the path with repeated states dropped and no stuttering line, and stops the search; the
// exit status is that of an invariant violation, 12. `-lncheck` plays no part, `off` included.
//
// `Onfly` is the same graph for the branches that can end this way (a tableau with the empty particle,
// a possible error model without conditions). A pair at a state that is not expanded yet waits in
// `pend`, unevaluated; when `expanded` is called for the state its predicates are evaluated, and from
// each pair that holds the graph is followed along the state's recorded steps and the stuttering step,
// through expanded states as far as it goes. The first pair with the empty particle among its tableau
// successors is reported. That is sound for the reason above: the path consists of steps of the
// specification, and stuttering for ever in its last state is always a behaviour.

/// One branch: its tableau and the pairs reached so far.
struct OnflyGroup {
    preds: Vec<Vec<L>>,
    succ: Vec<Vec<u32>>,
    init: Vec<u32>,
    /// the empty particle is among the successors
    to_sink: Vec<bool>,
    /// 64-bit words per state in `seen`
    words: usize,
    /// per state, the particles a pair has been recorded for (as a pair or waiting in `pend`)
    seen: Vec<u64>,
    /// per state not expanded yet: (particle, the pair it is reached from)
    pend: Vec<Vec<(u32, u32)>>,
    n_state: Vec<u32>,
    n_parent: Vec<u32>,
    /// under a VIEW (`step_view`): the particles without predicates and with themselves as their only
    /// future, the nodes by (kept state, particle), the edges of each node, and the nodes of the
    /// initial states (None until the first state is expanded); `pend` then holds (particle, node)
    sink: Vec<bool>,
    rec: HashMap<u64, u32>,
    edges: Vec<Vec<u32>>,
    inits: Option<Vec<u32>>,
    /// under a VIEW: by fingerprint, the (particle, node) of the nodes whose state the search has
    /// not met yet (a state that is not kept may step to one); they wait for the search to meet it
    unmet: HashMap<u64, Vec<(u32, u32)>>,
    /// under a VIEW: the number of the branch, a counterexample has been found (TLC looks for no
    /// other, `errorGraphNode`), and the state this branch was not told of (`Checker::onfly_lost`)
    index: usize,
    hit: bool,
    skipped: usize,
}
pub struct Onfly {
    atoms: Vec<Atom>,
    groups: Vec<OnflyGroup>,
    /// `Liveness::props`
    props: Vec<L>,
}
const NO_PAIR: u32 = u32::MAX;

fn eval_plain(live: &Liveness, x: &LE, s: &StateRef) -> R<bool> {
    match x {
        LE::Bool(v) => Ok(*v),
        LE::Not(a, _) => Ok(!eval_plain(live, a, s)?),
        LE::And(xs, _) => {
            for y in xs {
                if !eval_plain(live, y, s)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        LE::Or(xs, _) => {
            for y in xs {
                if eval_plain(live, y, s)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        LE::Atom { id, lvl } if *lvl <= 1 => live.eval_atom(*id, s, None),
        _ => config_err("TLC cannot handle a temporal formula with an action in a state-level position.".into()),
    }
}

impl OnflyGroup {
    /// Records the pair (state, particle); false if it was recorded before.
    fn mark(&mut self, s: usize, p: u32) -> bool {
        let (w, bit) = (s * self.words + p as usize / 64, 1u64 << (p % 64));
        let new = self.seen[w] & bit == 0;
        self.seen[w] |= bit;
        new
    }
    fn consistent(&self, live: &Liveness, p: u32, s: &StateRef) -> R<bool> {
        self.consistent_at(live, p, s, 0)
    }
    /// `consistent` for a state TLC has at level `level` (`Liveness::lvl`).
    fn consistent_at(&self, live: &Liveness, p: u32, s: &StateRef, level: i64) -> R<bool> {
        let _at = live.at_level(level, level + 1);
        for x in &self.preds[p as usize] {
            if !eval_plain(live, x, s)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
    fn add(&mut self, s: usize, parent: u32) -> u32 {
        self.n_state.push(s as u32);
        self.n_parent.push(parent);
        (self.n_state.len() - 1) as u32
    }
    /// State `sid` has been expanded. Returns the pair that ends a counterexample, if there is one now.
    fn step(&mut self, live: &Liveness, ck: &Checker, sid: usize, load: &mut dyn FnMut(&Checker, usize) -> StateRef) -> R<Option<u32>> {
        let n = ck.states.len();
        if self.pend.len() < n {
            self.pend.resize_with(n, Vec::new);
            self.seen.resize(n * self.words, 0);
        }
        let mut cand = std::mem::take(&mut self.pend[sid]);
        if ck.parent[sid] == NO_PARENT {
            for i in 0..self.init.len() {
                let p = self.init[i];
                if self.mark(sid, p) {
                    cand.push((p, NO_PAIR));
                }
            }
        }
        if cand.is_empty() {
            return Ok(None);
        }
        let s = load(ck, sid);
        let mut stack: Vec<(u32, u32)> = vec![];
        for (p, parent) in cand {
            ck.trace_here(sid, &s);
            if self.consistent(live, p, &s)? {
                let m = self.add(sid, parent);
                if self.to_sink[p as usize] {
                    return Ok(Some(m));
                }
                stack.push((m, p));
            }
        }
        while let Some((m, p)) = stack.pop() {
            let t = self.n_state[m as usize] as usize;
            let to = ck.steps.to(t);
            // the recorded steps of t, then the stuttering step
            for k in 0..=to.len() {
                let u = if k < to.len() { to[k] as usize } else { t };
                for j in 0..self.succ[p as usize].len() {
                    let q = self.succ[p as usize][j];
                    if !self.mark(u, q) {
                        continue;
                    }
                    if u > sid {
                        self.pend[u].push((q, m));
                        continue;
                    }
                    let us = if u == sid { s.clone() } else { load(ck, u) };
                    ck.trace_here(u, &us);
                    if self.consistent(live, q, &us)? {
                        let m2 = self.add(u, m);
                        if self.to_sink[q as usize] {
                            return Ok(Some(m2));
                        }
                        stack.push((m2, q));
                    }
                }
            }
        }
        Ok(None)
    }
}

impl OnflyGroup {
    /// `step` under a VIEW: TLC's graph as `Liveness::view_product` describes it, built as TLC builds
    /// it (TableauLiveChecker.addNextState). A counterexample ends at a node that is expanded with a
    /// state of its own, not when the kept state is expanded, and has the empty particle as a future.
    fn step_view(&mut self, live: &Liveness, ck: &Checker, sid: usize, load: &mut dyn FnMut(&Checker, usize) -> StateRef) -> R<Option<u32>> {
        let n = ck.states.len();
        if self.pend.len() < n {
            self.pend.resize_with(n, Vec::new);
        }
        if self.inits.is_none() {
            let mut inits = vec![];
            for &i in &ck.inits {
                let st = load(ck, i as usize);
                for k in 0..self.init.len() {
                    let p = self.init[k];
                    if self.consistent_at(live, p, &st, 1)? {
                        let m = self.add(i as usize, NO_PAIR);
                        self.rec.insert((i as u64) << 32 | p as u64, m);
                        self.edges.push(vec![]);
                        self.pend[i as usize].push((p, m));
                        inits.push(m);
                    }
                }
            }
            self.inits = Some(inits);
        }
        if !self.unmet.is_empty() {
            // the search has met some of them since: their nodes wait for those states now, ahead
            // of the nodes found from here on, as in TLC's table
            let met: Vec<(u64, u32)> = self.unmet.keys().filter_map(|&fp| ck.fps.get(fp).map(|t| (fp, t))).collect();
            for (fp, t) in met {
                for (q, x) in self.unmet.remove(&fp).unwrap() {
                    self.rec.insert((t as u64) << 32 | q as u64, x);
                    self.n_state[x as usize] = t;
                    self.pend[t as usize].push((q, x));
                }
            }
        }
        let cand = std::mem::take(&mut self.pend[sid]);
        if cand.is_empty() {
            return Ok(None);
        }
        // the steps of a state: the states they really lead to, and the states kept for those
        type Steps = Rc<(Vec<StateRef>, Vec<u32>)>;
        let s = load(ck, sid);
        let steps = ck.steps.of(sid);
        let mut to: Vec<StateRef> = steps.clone().map(|j| ck.steps.real(j).unwrap()).collect();
        let mut class = ck.steps.to(sid).to_vec();
        // (with `Liveness::lvl` the stuttering step is left out where a step leads to the state
        // itself, `Liveness::twin`; `stut` is its place)
        let mut stut = usize::MAX;
        if !(live.lvl && to.iter().any(|t| same_state(t, &s))) {
            stut = to.len();
            to.push(s.clone());
            class.push(sid as u32);
        }
        let first: Steps = Rc::new((to, class));
        struct Frame {
            node: u32,
            p: u32,
            steps: Rc<(Vec<StateRef>, Vec<u32>)>,
            k: usize,
            j: usize,
            own: bool,
            stut: usize,
            level: i64,
        }
        let mut found = None;
        let mut todo: Vec<Frame> = vec![];
        let level = if live.lvl { ck.level_of(sid) as i64 } else { 0 };
        for (p, m) in cand {
            todo.push(Frame { node: m, p, steps: first.clone(), k: 0, j: 0, own: false, stut, level });
            while let Some(f) = todo.last_mut() {
                let succ = &self.succ[f.p as usize];
                if f.k == f.steps.0.len() {
                    todo.pop();
                    continue;
                }
                if f.j == succ.len() {
                    f.k += 1;
                    f.j = 0;
                    continue;
                }
                let q = succ[f.j];
                f.j += 1;
                let (node, t, k) = (f.node, f.steps.1[f.k], f.k);
                let st = f.steps.0[k].clone();
                // (a node expanded with its own state looks at the stuttering step first)
                let (own, stutter) = (f.own, k == f.stut);
                let level = f.level + !stutter as i64;
                // (a state the search has not met has no number: its nodes are known by its fingerprint)
                let fp = if t == u32::MAX { ck.fingerprint(&st)? } else { 0 };
                let known = if t == u32::MAX { self.unmet.get(&fp).and_then(|v| v.iter().find(|x| x.0 == q)).map(|x| x.1) } else { self.rec.get(&((t as u64) << 32 | q as u64)).copied() };
                if known.is_some_and(|x| self.edges[node as usize].contains(&x)) {
                    continue;
                }
                if !self.consistent_at(live, q, &st, level)? {
                    continue;
                }
                if t == u32::MAX {
                    let x = match known {
                        Some(x) => x,
                        None => {
                            let x = self.add(NO_PAIR as usize, node);
                            self.unmet.entry(fp).or_default().push((q, x));
                            self.edges.push(vec![]);
                            x
                        }
                    };
                    self.edges[node as usize].push(x);
                    continue;
                }
                if own && stutter && self.sink[q as usize] && !self.hit {
                    self.hit = true;
                    found = Some(node);
                    todo.pop();
                    continue;
                }
                let x = match known {
                    Some(x) => x,
                    None => {
                        let x = self.add(t as usize, node);
                        self.rec.insert((t as u64) << 32 | q as u64, x);
                        self.edges.push(vec![]);
                        x
                    }
                };
                self.edges[node as usize].push(x);
                if known.is_none() {
                    if t as usize <= sid && t as usize != self.skipped {
                        let (steps, stut): (Steps, usize) = if own && stutter {
                            (f.steps.clone(), f.stut)
                        } else {
                            let (mut to, _, mut class) = {
                                let _at = live.at_level(level, level + 1);
                                ck.steps_from(&st)?
                            };
                            to.insert(0, st.clone());
                            class.insert(0, t);
                            (Rc::new((to, class)), 0)
                        };
                        todo.push(Frame { node: x, p: q, steps, k: 0, j: 0, own: true, stut, level });
                    } else {
                        self.pend[t as usize].push((q, x));
                    }
                }
            }
        }
        Ok(found)
    }
    /// The states of TLC's path to node `m` under a VIEW (TableauDiskGraph.getPath): a shortest one
    /// from a node of an initial state.
    fn path_view(&self, m: u32) -> Vec<usize> {
        let inits = self.inits.as_deref().unwrap_or(&[]);
        let mut from: Vec<u32> = vec![NO_PAIR; self.n_state.len()];
        let mut queue: Vec<u32> = vec![];
        let mut seen = vec![false; self.n_state.len()];
        for &i in inits {
            seen[i as usize] = true;
            queue.push(i);
        }
        let mut h = 0;
        while !seen[m as usize] && h < queue.len() {
            let x = queue[h];
            h += 1;
            for &y in &self.edges[x as usize] {
                if !seen[y as usize] {
                    seen[y as usize] = true;
                    from[y as usize] = x;
                    queue.push(y);
                }
            }
        }
        let mut ids = vec![];
        let mut x = m;
        while x != NO_PAIR {
            let s = self.n_state[x as usize] as usize;
            if ids.last() != Some(&s) {
                ids.push(s);
            }
            x = from[x as usize];
        }
        ids.reverse();
        ids
    }
}

/// State `sid` has just been expanded (its successors are recorded, `ck.head` is past it). Returns the
/// result that ends the run: a counterexample to a safety-shaped temporal property that this state
/// completes, or an error in evaluating one. `load` gives an expanded state by its number.
pub(crate) fn expanded(ck: &mut Checker, sid: usize, load: &mut dyn FnMut(&Checker, usize) -> StateRef) -> Option<CheckResult> {
    let mut of = ck.onfly.take()?;
    let c: &Checker = ck;
    let mut live = Liveness::new(c.model, c);
    live.atoms = std::mem::take(&mut of.atoms);
    live.props = of.props.clone();
    let mut found: R<Option<CheckResult>> = Ok(None);
    let view = live.view;
    let mut lost = c.onfly_lost;
    for g in of.groups.iter_mut() {
        if lost.is_some_and(|l| l.1 == sid && l.0 < g.index) {
            g.skipped = sid; // TLC's exception left the later branches without this state
            continue;
        }
        match if view { g.step_view(&live, c, sid, load) } else { g.step(&live, c, sid, load) } {
            Ok(None) => {}
            // (TLC prints one counterexample, also when it did not get to the end of it)
            Ok(Some(_)) if lost.is_some() => {}
            Err(e) => {
                found = Err(e);
                break;
            }
            Ok(Some(mut m)) => {
                // the path to the pair, in states, without the repetitions of stuttering
                let mut ids: Vec<usize> = vec![];
                if view {
                    ids = g.path_view(m);
                } else {
                    loop {
                        let s = g.n_state[m as usize] as usize;
                        if ids.last() != Some(&s) {
                            ids.push(s);
                        }
                        m = g.n_parent[m as usize];
                        if m == NO_PAIR {
                            break;
                        }
                    }
                    ids.reverse();
                }
                let mut steps: Vec<TraceStep> = vec![];
                for (i, &s) in ids.iter().enumerate() {
                    let action = if i == 0 { None } else { c.steps.to(ids[i - 1]).iter().position(|t| *t as usize == s).map(|j| c.steps.act(ids[i - 1])[j] as usize) };
                    let mut step = TraceStep { state: load(c, s), action, id: s as i64 };
                    if let (true, Some(prev)) = (view, steps.last()) {
                        match live.view_shown(&prev.state, steps.len(), &step.state) {
                            Ok(Some((t, a))) => (step.state, step.action) = (t, Some(a)),
                            Ok(None) => {
                                // The state TLC has printed does not take this step of the graph
                                // (`not_recovered`). Here TLC drops the exception and searches on
                                // (Worker.doNextCheckLiveness), and reports nothing more of this kind.
                                lost = Some((g.index, sid));
                                break;
                            }
                            Err(e) => {
                                found = Err(e);
                                break;
                            }
                        }
                    }
                    steps.push(step);
                }
                if found.is_err() {
                    break;
                }
                if lost.is_some() {
                    continue;
                }
                let mut r = c.result("liveness");
                live.name_violated(&mut r, &steps, -1);
                r.trace = Some(steps);
                r.loop_to = Some(-1);
                r.finite = true;
                found = Ok(Some(r));
                break;
            }
        }
    }
    of.atoms = std::mem::take(&mut live.atoms);
    drop(live);
    let r = match found {
        Ok(r) => r,
        Err(e) if evaluation_failed(&e) => Some(c.live_failed(&e, false, Some(sid), None)),
        Err(e) => Some(c.error(c.describe_err(&e, true), None)),
    };
    ck.onfly = Some(of);
    ck.onfly_lost = lost;
    r
}

/// The factor by which the number of expanded states grows between two periodic checks.
pub const LNCHECK_GROWTH: usize = 4;

/// A periodic check is due: `ck.head` states have been expanded. Returns the result that ends the run
/// (a violation, or an error in evaluating a temporal formula).
pub(crate) fn periodic(ck: &mut Checker, events: &mut dyn Events) -> Option<CheckResult> {
    let _pause = crate::analyze::ProbePause::pause(ck.model.ev);
    let n = ck.head;
    ck.live_next = n.saturating_mul(LNCHECK_GROWTH).max(n.saturating_add(1));
    let mut live = match ck.live.take() {
        Some(l) => l,
        None => {
            ck.live_next = usize::MAX;
            return None;
        }
    };
    events.liveness("current", live.branches, ck.depth, ck.generated, n as u64);
    let found = match ck.bits.take() {
        Some(mut bits) => {
            assert_eq!(bits.done(), n, "the graph of the states expanded so far");
            let r = live.check_bits(ck.model, ck, &mut bits);
            ck.bits = Some(bits);
            r
        }
        None => live.check_upto(ck.model, ck, n),
    };
    let branches = live.branches;
    ck.live = Some(live);
    match found {
        Ok(None) => {
            events.liveness("end", branches, ck.depth, ck.generated, n as u64);
            None
        }
        Ok(Some(r)) => Some(r),
        Err(e) => Some(ck.error(ck.describe_err(&e, true), None)),
    }
}

/// Run safety checking, then (if there are temporal properties) liveness checking, then POSTCONDITIONs.
pub fn model_check<'a>(model: &'a Model, opts: CheckOptions, events: &mut dyn Events) -> (CheckResult, Checker<'a>) {
    let need_live = !model.live_props.is_empty();
    let record = opts.record_graph || need_live;
    let lncheck = opts.lncheck;
    let mut checker = Checker::new(model, CheckOptions { check_deadlock: opts.check_deadlock, record_graph: record, lncheck, par: opts.par, store: opts.store, coverage: opts.coverage, analyze: opts.analyze });
    let real = model.view.is_some() || model.symmetry.is_some();
    let mut branches = 0;
    // The temporal formulas are normalised before the search starts (errors in them are reported first),
    // on a checker that has no states yet.
    let mut prepared: Option<Box<PreparedLiveness>> = None;
    let prep_res = {
        let _pause = crate::analyze::ProbePause::pause(model.ev);
        PreparedLiveness::new(model, &checker)
    };
    match prep_res {
        Err(r) => return (r, checker),
        Ok(None) => {}
        Ok(Some(p)) => {
            branches = p.branches;
            // (not under SYMMETRY, where the graph is not TLC's either)
            checker.live_levels = model.symmetry.is_none() && p.reads_level();
            checker.onfly = p.onfly(model, &checker);
            // The states are not kept when nothing reads them: no -dump, no check during the search
            // that walks back through expanded states (`Onfly`), and predicates that the search can
            // evaluate as it goes (`plan`). With -lncheck off no check will ask for their values.
            if !opts.record_graph && checker.onfly.is_none() && lncheck != LnCheck::Off && checker.can_take_again() && !checker.live_levels {
                checker.bits = p.plan(model, &checker).map(|plan| Box::new(LiveBits::new(plan, real)));
            }
            prepared = Some(Box::new(p));
            events.liveness("branches", branches, checker.depth, checker.generated, checker.states.len() as u64);
        }
    }
    if need_live && (real || checker.live_levels) && checker.bits.is_none() {
        checker.steps.keep_real(model.vars.len());
    }
    if let (LnCheck::Periodic { first }, true) = (lncheck, branches > 0) {
        checker.live = prepared.take();
        checker.live_next = first.max(1);
    }
    let mut result = checker.run(events);
    checker.live_next = usize::MAX;
    checker.onfly = None;
    if let Some(p) = checker.live.take() {
        prepared = Some(p);
    }
    if result.status == "ok" && branches > 0 {
        if lncheck == LnCheck::Off {
            events.liveness("off", branches, checker.depth, checker.generated, checker.states.len() as u64);
        } else {
            events.liveness("start", branches, checker.depth, checker.generated, checker.states.len() as u64);
            let _pause = crate::analyze::ProbePause::pause(model.ev);
            let mut p = prepared.take().unwrap();
            let found = match checker.bits.take() {
                Some(mut bits) => {
                    assert_eq!(bits.done(), checker.states.len(), "every state of the graph has been expanded");
                    p.check_bits(model, &checker, &mut bits)
                }
                None => p.check_upto(model, &checker, checker.states.len()),
            };
            match found {
                Ok(Some(r)) => result = r,
                Ok(None) => {}
                Err(e) => result = checker.error(checker.describe_err(&e, true), None),
            }
            if result.status == "ok" {
                events.liveness("end", branches, checker.depth, checker.generated, checker.states.len() as u64);
            }
        }
    }
    // (the last state a temporal property was evaluated in is not where anything else is)
    model.ev.trace_at.take();
    if result.status == "ok" {
        if let Some(r) = check_postconditions(model, &checker) {
            result = r;
        }
    }
    result.live_branches = branches;
    checker.cover_behaviour(&result);
    (result, checker)
}

/// Evaluates the POSTCONDITIONs after a run without errors; returns the error result of the first
/// one that does not hold.
pub fn check_postconditions(model: &Model, checker: &Checker) -> Option<CheckResult> {
    let (code, message) = eval_postconditions(model, None)?;
    let mut result = checker.error(message, None);
    if code == 0 {
        // (a stack overflow: TLC has no report of its own for it)
        result.exit = Some(255);
    } else {
        result.code = Some(code);
    }
    Some(result)
}

/// Evaluates the POSTCONDITIONs after the violation `res` (a behaviour that violates an invariant or a
/// property, or ends in a deadlock), with that behaviour as the value of `CounterExample`; returns
/// TLC's message, and its code, for the first one that does not hold. The result of the run stays the
/// violation. A postcondition may print, so this is called once the violation has been reported.
/// (TLC: Worker.doPostCondition, LiveWorker, LiveCheck, ModelChecker.modelCheckImpl. After an error in
/// the specification itself TLC evaluates no postcondition.)
pub fn postconditions_after(model: &Model, res: &CheckResult) -> Option<(u32, String)> {
    if !matches!(res.status, "invariant" | "invariant-init" | "implied-init" | "action-property" | "deadlock" | "liveness") {
        return None;
    }
    postconditions_with(model, res)
}

/// The POSTCONDITIONs with the behaviour of `res` as `CounterExample`, whatever `res` is: TLC's simulator
/// evaluates them also after an evaluation that failed while it generated a behaviour (Simulator.simulate).
pub(crate) fn postconditions_with(model: &Model, res: &CheckResult) -> Option<(u32, String)> {
    if model.postconditions.is_empty() || res.trace.is_none() {
        return None;
    }
    if res.status == "liveness" && res.message.is_some() {
        return None; // `not_recovered`: TLC has no counterexample to give
    }
    match counterexample_of(model, res) {
        Ok(ce) => eval_postconditions(model, Some(ce)),
        Err(e) => {
            let pc = &model.postconditions[0];
            Some((2405, format!("Evaluating postcondition {} at {} failed.\n{}", pc.pred.name, loc_str(&pc.loc, &pc.module), describe(&e))))
        }
    }
}

/// The POSTCONDITIONs in order, with `ce` as the value of `CounterExample` (None: the empty graph):
/// the code and the message of the first that is not true.
fn eval_postconditions(model: &Model, ce: Option<Value>) -> Option<(u32, String)> {
    let ev = model.ev;
    let _pause = crate::analyze::ProbePause::pause(ev);
    let ce_none = ce.is_none();
    *ev.counterexample.borrow_mut() = ce;
    let mut found = None;
    for pc in &model.postconditions {
        let at = format!("{} at {}", pc.pred.name, loc_str(&pc.loc, &pc.module));
        ev.set_state(&StateData::blank(0), None);
        ev.init_mode.set(false);
        ev.prime_depth.set(0);
        ev.call_depth.set(0);
        match ev.eval(pc.pred.e, &pc.pred.ctx) {
            Err(e) if ce_none && matches!(&*e, Fail::Tla(t) if t.kind == "stack" || t.kind == "deep") => found = Some((0, describe(&e))),
            Err(e) => found = Some((2405, format!("Evaluating postcondition {} failed.\n{}", at, describe(&e)))),
            Ok(Value::Bool(true)) => continue,
            Ok(_) if pc.possible => {
                found = Some((
                    2780,
                    format!("The _POSSIBLE predicate {} was never witnessed.\nOthers may be unwitnessed too; only witnessed predicates appear with a\nnon-zero count in the record printed above.\nSee https://explain.tlapl.us/possible-conditions for additional details.", at),
                ))
            }
            Ok(_) => found = Some((2404, format!("Postcondition {} is false.", at))),
        }
        break;
    }
    ev.counterexample.borrow_mut().take();
    found
}

/// The states of the behaviour of `res`, as records.
pub(crate) fn trace_records(model: &Model, res: &CheckResult) -> Rc<Vec<Value>> {
    Rc::new(res.trace.iter().flatten().map(|t| model.ev.state_record(&t.state)).collect())
}

/// The ALIAS in state `i` of the behaviour of `res`, as TLC evaluates it to print that state: primed
/// variables are those of the next state (of the state a lasso returns to; of the state itself at the
/// end), TLCGet("level") is the position of the state and `Trace` the behaviour up to it. `recs`:
/// `trace_records`. None without an ALIAS.
pub(crate) fn eval_alias(model: &Model, res: &CheckResult, recs: &Rc<Vec<Value>>, i: usize) -> Option<R<Value>> {
    let p = model.alias.as_ref()?;
    let tr = res.trace.as_ref()?;
    let t = &tr[i];
    let nxt = match tr.get(i + 1) {
        Some(n) => &n.state,
        None => match res.loop_to {
            Some(l) if l >= 0 && (l as usize) < tr.len() => &tr[l as usize].state,
            _ => &t.state,
        },
    };
    // (TLC, LiveWorker.printTrace: before the state where the cycle of a lasso starts, the behaviour
    // it gives `Trace` ends one state early)
    let start = match res.loop_to {
        Some(l) if l >= 0 => l as usize,
        _ => tr.len() - 1,
    };
    let upto = if res.status == "liveness" && !res.finite && i < start { i } else { i + 1 };
    let ev = model.ev;
    let _pause = crate::analyze::ProbePause::pause(ev);
    let level = ev.stats.level.replace(i as i64 + 1);
    let at = ev.trace_at.replace(TraceAt::Upto(recs.clone(), upto));
    ev.set_state(&t.state, Some(nxt));
    ev.init_mode.set(false);
    ev.prime_depth.set(0);
    ev.call_depth.set(0);
    ev.n_assigned.set(0);
    let r = ev.eval(p.e, &p.ctx);
    ev.trace_at.replace(at);
    ev.stats.level.set(level);
    Some(r)
}

/// An action as TLC's record of it (RecordValue of an Action): its name and where it is defined, and
/// for an action with parameters their values and their names. None: the action TLC has no name for.
fn action_record(model: &Model, a: Option<usize>) -> Value {
    // (the names in the order in which TLC first uses them, which is the order of the fields)
    let mut names = vec![str_id("name"), str_id("location")];
    let inner: Vec<StrId> = ["beginLine", "beginColumn", "endLine", "endColumn", "module"].iter().map(|n| str_id(n)).collect();
    let at = |l: &Loc, module: &str| make_record(&inner, vec![Value::Int(l[0] as i64), Value::Int(l[1] as i64), Value::Int(l[2] as i64), Value::Int(l[3] as i64), Value::Str(str_id(module))]);
    let a = match a {
        Some(a) => &model.actions[a],
        None => return make_record(&names, vec![Value::Str(str_id("UnnamedAction")), at(&[0; 4], "--TLA+ BUILTINS--")]),
    };
    let mut vals = vec![Value::Str(str_id(&a.name)), at(&a.loc, &a.module)];
    let context = a.context();
    if !context.is_empty() {
        let params: Vec<StrId> = context.iter().map(|(n, _)| str_id(n)).collect();
        names.push(str_id("context"));
        vals.push(make_record(&params, context.iter().map(|(_, v)| v.clone()).collect()));
        names.push(str_id("parameters"));
        vals.push(Value::Tuple(TupleV::rc(params.iter().map(|n| Value::Str(*n)).collect())));
    }
    make_record(&names, vals)
}

/// TLC's CounterExample of the violation `res` (tlc2.value.impl.CounterExample): the states of its
/// behaviour, each with its position, and its steps, each with its action. A lasso has the step that
/// closes it, and a behaviour that ends in stuttering a step from its last state to itself, by the
/// action that led there. A state is what the ALIAS makes of it where TLC applies the ALIAS: in a
/// behaviour that ended the search, not in a lasso and not in an initial state that violates.
fn counterexample_of(model: &Model, res: &CheckResult) -> R<Value> {
    let tr: &[TraceStep] = res.trace.as_deref().unwrap_or(&[]);
    let lasso = res.status == "liveness" && !res.finite;
    let recs = trace_records(model, res);
    let aliased = !lasso && !matches!(res.status, "invariant-init" | "implied-init");
    let shown = |i: usize| -> Value {
        if !aliased {
            return recs[i].clone();
        }
        match eval_alias(model, res, &recs, i) {
            Some(Ok(v @ Value::Record(_))) => v,
            Some(Err(e)) => match &*e {
                // (as in the state printed: the variables and the error)
                Fail::Tla(t) => {
                    let mut names: Vec<StrId> = model.vars.iter().map(|v| str_id(&v.name.to_string())).collect();
                    let mut vals = tr[i].state.snapshot(names.len());
                    names.push(str_id("_ALIASEvalError"));
                    vals.push(Value::Str(str_id(&t.msg)));
                    make_record(&names, vals)
                }
                _ => recs[i].clone(),
            },
            _ => recs[i].clone(),
        }
    };
    let nodes: Vec<Value> = (0..tr.len()).map(|i| Value::Tuple(TupleV::rc(vec![Value::Int(i as i64 + 1), shown(i)]))).collect();
    let step = |from: usize, a: Option<usize>, to: usize| Value::Tuple(TupleV::rc(vec![nodes[from].clone(), action_record(model, a), nodes[to].clone()]));
    let mut steps: Vec<Value> = (1..tr.len()).map(|i| step(i - 1, tr[i].action, i)).collect();
    if lasso && !tr.is_empty() {
        let last = tr.len() - 1;
        steps.push(match res.loop_to {
            Some(l) if l >= 0 && (l as usize) < tr.len() => step(last, res.loop_action, l as usize),
            _ => step(last, tr[last].action, last),
        });
    }
    crate::stdlib::counterexample(nodes, steps)
}

// ---- Temporal properties without the states ----
//
// What TLC does (tlc2/tool/liveness: LiveCheck.addInitState / addNextState, OrderOfSolution.checkState /
// checkAction, GraphNode, TableauNodePtrTable): it keeps no states for liveness. When a state has been
// expanded it evaluates the state predicates of the formula in it and the action predicates on each of
// its steps, and the graph it writes holds fingerprints, those truth values and the edges. A
// counterexample is a list of fingerprints, and the states are found again by taking the steps again.
//
// Here that is what `LiveBits` does, where it costs no more than evaluating on kept states does
// (`PreparedLiveness::plan` decides; otherwise the states are kept as rows and nothing changes):
//
// - The state predicates are evaluated in a state when it has been expanded, by the thread that expanded
//   it, as far as a check can ask for them: the predicates of a tableau particle in their order up to
//   the first that is false, a []<> state condition in full. A check asks for nothing else, because it
//   evaluates the same expressions in the same order with the same values.
// - WF_v(A) and SF_v(A) need <<A>>_v on every step and its ENABLED in every state. Evaluating them
//   everywhere is what TLC does, and a check on kept states evaluates far fewer of them. So they are
//   not evaluated at all: when A is a disjunction of actions of the next-state relation (found the way
//   `Model::split` finds those: `disjuncts`) and v a tuple of variables, the search has computed both.
//   <<A>>_v is true of a step from s to t iff one of those actions gave t as a successor of s and a
//   variable of v differs, and ENABLED <<A>>_v is true in s iff there is such a step. (Without
//   CONSTRAINT: a successor outside the model enables too, and is not a step.) With any other
//   action-level atom the model keeps its states.
// - What does not fit in a truth value is marked (3): a predicate whose evaluation failed, a comparison
//   of v with v' that failed. If a check asks for it, the state is found again (`Checker::state_again`)
//   and the predicate evaluated in it, which gives the failure or the value as before.
// - The counterexample is found again in the same way, each state by the steps that led the search to
//   it, so it is the one printed when the states are kept.

/// A fairness condition whose atoms are known from the steps of the search.
struct Derived {
    /// the atoms ENABLED <<A>>_v and <<A>>_v
    en: usize,
    angle: usize,
    /// by action of the model: is it a disjunct of A?
    member: Vec<bool>,
    /// v, as an index into `LivePlan::vs`
    v: usize,
}

/// What the search evaluates in every state it has expanded, for the temporal properties.
pub(crate) struct LivePlan {
    atoms: Vec<Atom>,
    /// the predicates of each tableau particle: evaluated in order, up to the first that is false
    parts: Vec<Vec<L>>,
    /// []<> state conditions: evaluated in full
    whole: Vec<L>,
    /// the state-level atoms of the conditions on steps
    always: Vec<usize>,
    /// by atom: its place in the row of a state (`NO_SLOT`: not evaluated by the search)
    slot: Vec<u32>,
    /// the atom of each place
    slots: Vec<usize>,
    derived: Vec<Derived>,
    /// the tuples v of the fairness conditions: the variables of each, in the order they are compared
    vs: Vec<Vec<usize>>,
    /// by action of the model: the v (a bit each) of the conditions it is an action of; only a step
    /// by such an action is asked whether it changes v
    need: Vec<u64>,
    /// the model has a VIEW: the search calls `eval_step` for every step
    pub(crate) view: bool,
}
const NO_SLOT: u32 = u32::MAX;
/// How many different v the word of a step has room for (two bits each, above the 32 of the class).
const MAX_VS: usize = 16;

/// The disjuncts of the action `e`, as `Model::split` finds the actions of the next-state relation.
/// (It need not find the same ones: an action is known again by its expression and context.)
fn disjuncts(ev: &Evaluator, e: N, ctx: &C, depth: usize, out: &mut Vec<(N, C)>) {
    match &e.e {
        E::Let { defs, body } => return disjuncts(ev, body, &ev.bind_let(defs, ctx), depth, out),
        E::App { args, r, .. } => {
            // (a name of the context too: the A of LET A == ... IN WF_v(A))
            let builtin = matches!(r.get(), Res::Def(d) if d.resolved().builtin.get().is_some());
            if !builtin && depth < 100 && args.iter().all(|a| expr_level(ev, a, ctx) == 0) {
                if let Ok(Some((b, c))) = ev.expand_app(e, ctx) {
                    return disjuncts(ev, b, &c, depth + 1, out);
                }
            }
        }
        E::Quant { forall: false, bounds, body } => {
            let mut ctxs: Vec<C> = vec![];
            ev.set_state(&StateData::blank(0), None);
            let r = ev.for_bindings(bounds, ctx, &mut |c| {
                ctxs.push(c.clone());
                Ok(false)
            });
            if r.is_ok() && !ctxs.is_empty() {
                for c in &ctxs {
                    disjuncts(ev, body, c, depth, out);
                }
                return;
            }
        }
        E::Op(K::Or, a) => {
            for d in a {
                disjuncts(ev, d, ctx, depth, out);
            }
            return;
        }
        _ => {}
    }
    out.push((e, ctx.clone()));
}

/// Do the two contexts bind the same names to the same values?
fn same_ctx(ev: &Evaluator, a: &C, b: &C) -> bool {
    let (mut a, mut b) = (a.clone(), b.clone());
    loop {
        let (x, y) = match (&a, &b) {
            (None, None) => return true,
            (Some(x), Some(y)) => (x.clone(), y.clone()),
            _ => return false,
        };
        if Rc::ptr_eq(&x, &y) {
            return true;
        }
        if x.name != y.name || x.env != y.env || x.let_head != y.let_head || !same_ctx(ev, &x.base, &y.base) {
            return false;
        }
        match (&x.val, &y.val) {
            (Bind::Val(p), Bind::Val(q)) => {
                ev.set_state(&StateData::blank(0), None);
                match (ev.unthunk(p), ev.unthunk(q)) {
                    (Ok(p), Ok(q)) if matches!(crate::value::val_eq(&p, &q), Ok(true)) => {}
                    _ => return false,
                }
            }
            _ => return false,
        }
        a = x.next.clone();
        b = y.next.clone();
    }
}

/// The variables of `e`, when it is a variable or a tuple of such expressions; false when it is not.
fn var_tuple(ev: &Evaluator, e: N, ctx: &C, out: &mut Vec<usize>, depth: usize) -> bool {
    if let Ok(i) = ev.as_var(e, ctx) {
        if i >= 0 {
            out.push(i as usize);
            return true;
        }
    }
    match &e.e {
        E::Op(K::Tuple, items) => items.iter().all(|x| var_tuple(ev, x, ctx, out, depth)),
        E::App { args, .. } if args.is_empty() && depth < 100 => match ev.expand_app(e, ctx) {
            Ok(Some((b, c))) => var_tuple(ev, b, &c, out, depth + 1),
            _ => false,
        },
        _ => false,
    }
}

impl LivePlan {
    /// The number of places in the row of a state.
    #[cfg_attr(target_arch = "wasm32", allow(dead_code))]
    pub(crate) fn width(&self) -> usize {
        self.slots.len()
    }

    /// A state-level atom in a state, by way of the state's row.
    fn atom(&self, ck: &Checker, id: usize, s: &StateRef, row: &mut [u8]) -> Option<bool> {
        let k = self.slot[id] as usize;
        if row[k] == 0 {
            row[k] = match eval_atom(ck, &self.atoms[id], s, None) {
                Ok(true) => 2,
                Ok(false) => 1,
                Err(_) => 3,
            };
        }
        match row[k] {
            1 => Some(false),
            2 => Some(true),
            _ => None,
        }
    }
    /// `Liveness::eval_le` of a state-level expression; None when an atom could not be evaluated.
    fn eval(&self, ck: &Checker, x: &LE, s: &StateRef, row: &mut [u8]) -> Option<bool> {
        match x {
            LE::Bool(v) => Some(*v),
            LE::Not(a, _) => self.eval(ck, a, s, row).map(|v| !v),
            LE::And(xs, _) => {
                for y in xs {
                    if !self.eval(ck, y, s, row)? {
                        return Some(false);
                    }
                }
                Some(true)
            }
            LE::Or(xs, _) => {
                for y in xs {
                    if self.eval(ck, y, s, row)? {
                        return Some(true);
                    }
                }
                Some(false)
            }
            LE::Atom { id, .. } => self.atom(ck, *id, s, row),
            _ => None,
        }
    }
    /// The row of state `s`, which has just been expanded, appended to `out`: per place 1 = false,
    /// 2 = true, 3 = the evaluation failed, 0 = no check will ask.
    pub(crate) fn eval_state(&self, ck: &Checker, s: &StateRef, out: &mut Vec<u8>) {
        let at = out.len();
        out.resize(at + self.slots.len(), 0);
        let row = &mut out[at..];
        for preds in &self.parts {
            for x in preds {
                if self.eval(ck, x, s, row) != Some(true) {
                    break;
                }
            }
        }
        for x in &self.whole {
            self.eval(ck, x, s, row);
        }
        for &id in &self.always {
            self.atom(ck, id, s, row);
        }
    }
    /// Under a VIEW: the predicates of the tableau in `t`, the state a step really leads to (TLC asks
    /// them of that state, which need not be the one kept for its fingerprint).
    pub(crate) fn eval_step(&self, ck: &Checker, t: &StateRef, out: &mut Vec<u8>) {
        let at = out.len();
        out.resize(at + self.slots.len(), 0);
        let row = &mut out[at..];
        for preds in &self.parts {
            for x in preds {
                if self.eval(ck, x, t, row) != Some(true) {
                    break;
                }
            }
        }
    }
    /// What `LiveBits::state_done` needs of the step from `s` to `t` by action `act` besides its
    /// class: for every v of a fairness condition on that action whether v' = v there (0), not (1), or
    /// the comparison fails (2), as `Evaluator::unchanged_val` finds it.
    #[inline(always)]
    pub(crate) fn step_word(&self, s: &StateRef, t: &StateRef, act: usize) -> u64 {
        let need = self.need[act];
        if need == 0 {
            return 0;
        }
        self.compare(s, t, need)
    }
    fn compare(&self, s: &StateRef, t: &StateRef, need: u64) -> u64 {
        let mut w = 0u64;
        s.with(|a| {
            t.with(|b| {
                for (i, v) in self.vs.iter().enumerate() {
                    if need >> i & 1 == 0 {
                        continue;
                    }
                    let mut c = 0u64;
                    for &k in v {
                        match crate::value::val_eq(&b[k], &a[k]) {
                            Ok(true) => {}
                            Ok(false) => {
                                c = 1;
                                break;
                            }
                            Err(_) => {
                                c = 2;
                                break;
                            }
                        }
                    }
                    w |= c << (32 + 2 * i);
                }
            })
        });
        w
    }
    /// With debug assertions: what `state_done` derives for the steps of `s` (`succ`, by the actions
    /// `act`, with the words `aux`) is what the evaluator finds.
    #[cfg(debug_assertions)]
    pub(crate) fn verify(&self, ck: &Checker, s: &StateRef, succ: &[StateRef], act: &[u32], aux: &[u64]) {
        for d in &self.derived {
            let mut en = 1;
            for (j, t) in succ.iter().enumerate() {
                // (the word of a step by an action of the condition says whether v changes)
                let by = (0..succ.len()).find(|&i| d.member[act[i] as usize] && (i == j || same_state(&succ[i], t)));
                let c = by.map_or(0, |i| (aux[i] >> (32 + 2 * d.v)) & 3);
                let val = if c == 0 { 1 } else if c == 1 { 2 } else { 3 };
                if val == 3 {
                    en = 3;
                } else if val == 2 && en != 3 {
                    en = 2;
                }
                if val != 3 {
                    let real = eval_atom(ck, &self.atoms[d.angle], s, Some(t));
                    assert!(matches!(real, Ok(r) if r == (val == 2)), "a step of a fairness condition: derived {}, evaluated {:?}", val == 2, real.ok());
                }
            }
            if en != 3 {
                let real = eval_atom(ck, &self.atoms[d.en], s, None);
                assert!(matches!(real, Ok(r) if r == (en == 2)), "ENABLED of a fairness condition: derived {}, evaluated {:?}", en == 2, real.ok());
            }
        }
    }
}

/// A state-level expression by the row of a state (`LivePlan::eval_state`); None when the row does
/// not have the value of an atom it comes to.
fn row_le(x: &LE, row: &[u8], slot: &[u32]) -> Option<bool> {
    match x {
        LE::Bool(v) => Some(*v),
        LE::Not(a, _) => row_le(a, row, slot).map(|v| !v),
        LE::And(xs, _) => {
            for y in xs {
                if !row_le(y, row, slot)? {
                    return Some(false);
                }
            }
            Some(true)
        }
        LE::Or(xs, _) => {
            for y in xs {
                if row_le(y, row, slot)? {
                    return Some(true);
                }
            }
            Some(false)
        }
        LE::Atom { id, .. } => match slot.get(*id).map_or(0, |&k| if k == NO_SLOT { 0 } else { row[k as usize] }) {
            1 => Some(false),
            2 => Some(true),
            _ => None,
        },
        _ => None,
    }
}

/// Are the two states equal, variable by variable?
pub(crate) fn same_state(a: &StateRef, b: &StateRef) -> bool {
    a.with(|x| b.with(|y| x.len() == y.len() && x.iter().zip(y).all(|(p, q)| matches!(crate::value::val_eq(p, q), Ok(true)))))
}

/// The numbers seen among the steps of one state, less a few: `seen` says no only of a number it was
/// not given before, so that most steps need not be compared with the ones before them.
#[derive(Default)]
pub(crate) struct Filter([u64; 4]);
impl Filter {
    #[inline(always)]
    fn bit(x: u64) -> (usize, u64) {
        let h = x.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 56;
        ((h >> 6) as usize, 1 << (h & 63))
    }
    /// May `x` have been given before? It is given now.
    #[inline(always)]
    pub(crate) fn seen(&mut self, x: u64) -> bool {
        let (i, b) = Filter::bit(x);
        let was = self.0[i] & b != 0;
        self.0[i] |= b;
        was
    }
}

/// The graph and the values of the predicates, for a search that does not keep its states: extended
/// by every state that has been expanded (`state_done`), and read by the checks (`check_bits`).
pub(crate) struct LiveBits {
    pub(crate) plan: LivePlan,
    /// every step in the model is an edge of its own: the state it leads to need not be the one kept
    /// for its fingerprint (VIEW, SYMMETRY)
    pub(crate) real: bool,
    /// as in `Liveness`, for the states expanded so far (`e_start` without its last entry)
    s: usize,
    e_start: Vec<u32>,
    e_to: Vec<u32>,
    e_act: Vec<i32>,
    state_cache: Vec<Vec<u8>>,
    edge_cache: Vec<Vec<u8>>,
    /// The state being expanded, for `state_done`: its row (`LivePlan::eval_state`) and its steps in the
    /// model, in order: the state each leads to, its action, and its word: the class in the low half
    /// (with `real`: the first step of this state to the same state) and `LivePlan::step_word`.
    pub(crate) row: Vec<u8>,
    pub(crate) to: Vec<u32>,
    pub(crate) act: Vec<u32>,
    pub(crate) aux: Vec<u64>,
    /// under a VIEW: `LivePlan::eval_step` of each of those steps, and of all steps so far
    pub(crate) srow: Vec<u8>,
    step_rows: Vec<u8>,
    /// scratch of `state_done`: the states reached so far with their edges, and the steps on which
    /// some v changes (the edge, or with `real` the class; the upper half of the word; the action)
    first: Vec<(u32, u32, u32)>,
    marked: Vec<(u32, u32, u32)>,
    /// with `real`: the states the steps so far lead to (for the search, which finds the classes)
    pub(crate) seen: Filter,
}
impl LiveBits {
    pub(crate) fn new(plan: LivePlan, real: bool) -> LiveBits {
        let n = plan.atoms.len();
        LiveBits { plan, real, s: 0, e_start: vec![], e_to: vec![], e_act: vec![], state_cache: vec![vec![]; n], edge_cache: vec![vec![]; n], row: vec![], to: vec![], act: vec![], aux: vec![], srow: vec![], step_rows: vec![], first: vec![], marked: vec![], seen: Filter::default() }
    }
    /// The number of states expanded so far.
    pub(crate) fn done(&self) -> usize {
        self.s
    }
    /// State `sid` has been expanded: `row`, `to`, `act` and `aux` are its own (and are emptied). Its
    /// edges are those `Liveness::build_graph` makes of recorded steps: without `real` one per state
    /// reached, then the stuttering step unless the state reaches itself.
    pub(crate) fn state_done(&mut self, sid: usize) {
        assert_eq!(sid, self.s, "the states of the graph are expanded in the order of their numbers");
        let n = self.to.len();
        self.e_start.push(self.e_to.len() as u32);
        for (k, &id) in self.plan.slots.iter().enumerate() {
            // (an evaluation that failed is one the check makes again, if it asks: 0)
            self.state_cache[id].push(if self.row[k] == 3 { 0 } else { self.row[k] });
        }
        let (real, e0) = (self.real, self.e_to.len());
        let (to, act, aux, marked) = (&self.to[..], &self.act[..], &self.aux[..], &mut self.marked);
        marked.clear();
        self.seen = Filter::default();
        // (this is run for every step of the search: one pass, and room for the edges at once)
        self.e_to.resize(e0 + n + 1, 0);
        self.e_act.resize(e0 + n + 1, 0);
        let (e_to, e_act) = (&mut self.e_to[e0..], &mut self.e_act[e0..]);
        let mut edges = 0;
        let (mask, stamp) = ((2 * n + 2).next_power_of_two().max(8) - 1, sid as u32 + 1);
        if real {
            e_to[..n].copy_from_slice(to);
            for ((e, &a), &w) in e_act.iter_mut().zip(act).zip(aux) {
                *e = a as i32;
                if w >> 32 != 0 {
                    marked.push((w as u32, (w >> 32) as u32, a));
                }
            }
            edges = n;
        } else {
            // an edge for the first step to each state, by a table of the states reached (an entry is
            // of this state if it has its stamp) with the place of the edge
            if self.first.len() <= mask {
                self.first.resize(mask + 1, (0, 0, 0));
            }
            let first = &mut self.first[..=mask];
            for ((&t, &a), &w) in to.iter().zip(act).zip(aux) {
                let mut h = (t.wrapping_mul(0x9e37_79b1) >> 16) as usize & mask;
                let edge = loop {
                    let e = &mut first[h];
                    if e.0 != stamp {
                        *e = (stamp, t, edges as u32);
                        e_to[edges] = t;
                        e_act[edges] = a as i32;
                        edges += 1;
                        break edges - 1;
                    }
                    if e.1 == t {
                        break e.2 as usize;
                    }
                    h = (h + 1) & mask;
                };
                if w >> 32 != 0 {
                    marked.push((edge as u32, (w >> 32) as u32, a));
                }
            }
        }
        // the stuttering step, unless the state reaches itself
        let me = !real && {
            let mut h = ((sid as u32).wrapping_mul(0x9e37_79b1) >> 16) as usize & mask;
            loop {
                let e = self.first[h];
                if e.0 != stamp {
                    break false;
                }
                if e.1 == sid as u32 {
                    break true;
                }
                h = (h + 1) & mask;
            }
        };
        if !me {
            e_to[edges] = sid as u32;
            e_act[edges] = -1;
            edges += 1;
        }
        self.e_to.truncate(e0 + edges);
        self.e_act.truncate(e0 + edges);
        for d in &self.plan.derived {
            // <<A>>_v holds on the edges to a state that an action of A leads to with v changed
            // (steps of one class are steps between the same two states), and on no other; `marked`
            // are the steps whose word says that some v changes
            let cache = &mut self.edge_cache[d.angle];
            let c0 = cache.len();
            cache.resize(c0 + edges, 1);
            let mut en = 1;
            for &(at, w, a) in marked.iter() {
                let c = (w >> (2 * d.v) & 3) as u8;
                if c == 0 || !d.member[a as usize] {
                    continue;
                }
                // (a comparison that fails: 0, and the check evaluates the step or the state itself
                // if it asks; whether the evaluator meets the failure decides)
                let val = if c == 2 { 0 } else { 2 };
                if real {
                    for i in (0..n).filter(|&i| aux[i] as u32 == at) {
                        cache[c0 + i] = val;
                    }
                } else {
                    cache[c0 + at as usize] = val;
                }
                if c == 2 {
                    en = 0;
                } else if en != 0 {
                    en = 2;
                }
            }
            self.state_cache[d.en].push(en);
        }
        self.s += 1;
        self.step_rows.extend_from_slice(&self.srow);
        self.srow.clear();
        self.row.clear();
        self.to.clear();
        self.act.clear();
        self.aux.clear();
    }
}

/// The temporal formulas of a model, normalised once so that many small graphs (the behaviours of
/// simulation mode) can be checked against them.
pub struct PreparedLiveness {
    atoms: Vec<Atom>,
    atom_ids: HashMap<(usize, usize), usize>,
    groups: Vec<Group>,
    /// `Liveness::props`
    props: Vec<L>,
    pub branches: usize,
    /// what `check_upto` keeps from one check of a growing graph to the next: the graph and the values
    /// of the predicates on its states and edges
    kept: Kept,
}
#[derive(Default)]
struct Kept {
    s: usize,
    e_start: Vec<u32>,
    e_to: Vec<u32>,
    e_act: Vec<i32>,
    state_cache: Vec<Vec<u8>>,
    edge_cache: Vec<Vec<u8>>,
}

impl PreparedLiveness {
    /// `Ok(None)`: the model has no temporal properties. `Err`: the result to report.
    pub fn new<'a>(model: &'a Model, checker: &Checker<'a>) -> Result<Option<PreparedLiveness>, CheckResult> {
        if model.live_props.is_empty() {
            return Ok(None);
        }
        let mut live = Liveness::new(model, checker);
        let branches = match live.prepare() {
            Err(e) => {
                let mut r = checker.error(describe(&e), None);
                r.print_summary = false;
                return Err(r);
            }
            Ok(n) => n,
        };
        if branches == 0 && live.tautology {
            let mut r = checker.error("Temporal formula is a tautology (its negation is unsatisfiable).".into(), None);
            r.code = Some(2253);
            r.print_summary = false;
            return Err(r);
        }
        Ok(Some(PreparedLiveness { atoms: live.atoms, atom_ids: live.atom_ids, groups: live.groups.take().unwrap_or_default(), props: live.props, branches, kept: Kept::default() }))
    }

    /// Does a predicate or an action of the formulas read TLCGet("level") (`Liveness::lvl`)?
    fn reads_level(&self) -> bool {
        self.atoms.iter().any(|a| match &a.kind {
            AtomKind::Expr(e) => crate::compile::reads_level(e, &a.ctx),
            AtomKind::Angle(act, v) | AtomKind::EnabledAngle(act, v) => crate::compile::reads_level(act, &a.ctx) || crate::compile::reads_level(v, &a.ctx),
        })
    }

    /// The branches whose counterexamples can end in a finite prefix (see `Onfly`); None if there are none.
    pub(crate) fn onfly<'a>(&self, model: &'a Model, checker: &Checker<'a>) -> Option<Box<Onfly>> {
        let live = Liveness::new(model, checker);
        let mut groups = vec![];
        for (index, g) in self.groups.iter().enumerate() {
            if matches!(&*g.tf, LE::Bool(_)) || !g.pems.iter().any(|p| p.ae_state.is_empty() && p.ae_action.is_empty() && p.ea.is_empty()) {
                continue;
            }
            let tb = match live.build_tableau(&g.tf) {
                Ok(tb) => tb,
                Err(_) => continue, // reported by the check of the graph
            };
            let sink: Vec<bool> = tb.parts.iter().map(|p| p.set.is_empty()).collect();
            if !sink.iter().any(|x| *x) {
                continue;
            }
            groups.push(OnflyGroup {
                preds: tb.parts.iter().map(|p| p.preds.clone()).collect(),
                succ: tb.parts.iter().map(|p| p.succ.iter().map(|q| *q as u32).collect()).collect(),
                init: tb.init.iter().map(|q| *q as u32).collect(),
                to_sink: tb.parts.iter().map(|p| p.succ.iter().any(|q| sink[*q])).collect(),
                words: tb.parts.len().div_ceil(64),
                seen: vec![],
                pend: vec![],
                n_state: vec![],
                n_parent: vec![],
                sink,
                rec: HashMap::new(),
                edges: vec![],
                inits: None,
                unmet: HashMap::new(),
                index,
                hit: false,
                skipped: usize::MAX,
            });
        }
        if groups.is_empty() {
            return None;
        }
        Some(Box::new(Onfly { atoms: self.atoms.clone(), groups, props: self.props.clone() }))
    }

    /// What a search that does not keep its states evaluates for these formulas (`LiveBits`); None
    /// when it has to keep them: a predicate on steps that the steps of the search do not decide, or
    /// one that may not be evaluated at another time or more often than a check would.
    pub(crate) fn plan<'a>(&self, model: &'a Model, checker: &Checker<'a>) -> Option<LivePlan> {
        let ev = model.ev;
        let mut live = Liveness::new(model, checker);
        live.atoms = self.atoms.clone();
        let n = self.atoms.len();
        let mut plan = LivePlan { atoms: vec![], parts: vec![], whole: vec![], always: vec![], slot: vec![NO_SLOT; n], slots: vec![], derived: vec![], vs: vec![], need: vec![], view: model.view.is_some() };
        let mut steps: Vec<L> = vec![];
        for g in &self.groups {
            let t = live.build_tableau(&g.tf).ok()?;
            // A particle with predicates that only an initial state can be in (P => F): a check on
            // kept states evaluates the predicates of F only in the states reached from the initial
            // states where P holds, which may be few; here they would be evaluated in every state.
            fn asks(x: &LE) -> bool {
                match x {
                    LE::Bool(_) => false,
                    LE::Not(a, _) => asks(a),
                    LE::And(xs, _) | LE::Or(xs, _) => xs.iter().any(|y| asks(y)),
                    _ => true,
                }
            }
            if t.init.iter().any(|&i| t.parts[i].preds.iter().any(|x| asks(x)) && !t.parts.iter().any(|p| p.succ.contains(&i))) {
                return None;
            }
            for p in t.parts {
                if !p.preds.is_empty() {
                    plan.parts.push(p.preds);
                }
            }
            for pem in &g.pems {
                plan.whole.extend(pem.ae_state.iter().cloned());
                steps.extend(pem.ae_action.iter().chain(&pem.ea).cloned());
            }
        }
        // the atoms of an expression; false if one of them is at the level of actions (`on_steps`:
        // unless it is one of a fairness condition)
        fn atoms_of(x: &LE, on_steps: bool, kinds: &[Atom], out: &mut Vec<usize>) -> bool {
            match x {
                LE::Bool(_) => true,
                LE::Atom { id, lvl } => {
                    out.push(*id);
                    match &kinds[*id].kind {
                        AtomKind::Expr(_) => *lvl <= 1,
                        _ => on_steps,
                    }
                }
                LE::Not(a, _) => atoms_of(a, on_steps, kinds, out),
                LE::And(xs, _) | LE::Or(xs, _) => xs.iter().all(|y| atoms_of(y, on_steps, kinds, out)),
                LE::Always(_) | LE::Eventually(_) => false,
            }
        }
        let (mut in_states, mut in_steps) = (vec![], vec![]);
        if !plan.parts.iter().flatten().chain(&plan.whole).all(|x| atoms_of(x, false, &self.atoms, &mut in_states)) || !steps.iter().all(|x| atoms_of(x, true, &self.atoms, &mut in_steps)) {
            return None;
        }
        let constrained = !model.constraints.is_empty() || !model.action_constraints.is_empty();
        for (k, id) in in_states.iter().map(|id| (false, *id)).chain(in_steps.iter().map(|id| (true, *id))) {
            if plan.slot[id] != NO_SLOT || plan.derived.iter().any(|d| d.en == id || d.angle == id) {
                continue;
            }
            let a = &self.atoms[id];
            match &a.kind {
                AtomKind::Expr(e) => {
                    if !crate::compile::same_again_in(e, &a.ctx) {
                        return None;
                    }
                    plan.slot[id] = plan.slots.len() as u32;
                    plan.slots.push(id);
                    if k {
                        plan.always.push(id);
                    }
                }
                AtomKind::Angle(act, v) | AtomKind::EnabledAngle(act, v) => {
                    // the two atoms of a fairness condition are made together (`to_live`)
                    let en = if matches!(a.kind, AtomKind::Angle(..)) { id.checked_sub(1)? } else { id };
                    match (&self.atoms[en].kind, &self.atoms.get(en + 1)?.kind) {
                        (AtomKind::EnabledAngle(a1, v1), AtomKind::Angle(a2, v2)) if std::ptr::eq(*a1, *a2) && std::ptr::eq(*v1, *v2) => {}
                        _ => return None,
                    }
                    if constrained || base_of(&a.ctx).is_some() {
                        return None;
                    }
                    let mut vars = vec![];
                    if !var_tuple(ev, v, &a.ctx, &mut vars, 0) {
                        return None;
                    }
                    let vi = match plan.vs.iter().position(|x| *x == vars) {
                        Some(i) => i,
                        None => {
                            plan.vs.push(vars);
                            plan.vs.len() - 1
                        }
                    };
                    let mut ds = vec![];
                    disjuncts(ev, act, &a.ctx, 0, &mut ds);
                    let mut member = vec![false; model.actions.len()];
                    for (e, c) in &ds {
                        let mut any = false;
                        for (i, ma) in model.actions.iter().enumerate() {
                            if std::ptr::eq(*e, ma.e) && same_ctx(ev, c, &ma.ctx) {
                                member[i] = true;
                                any = true;
                            }
                        }
                        if !any {
                            return None;
                        }
                    }
                    plan.derived.push(Derived { en, angle: en + 1, member, v: vi });
                }
            }
        }
        if plan.vs.len() > MAX_VS {
            return None;
        }
        plan.need = (0..model.actions.len()).map(|a| plan.derived.iter().filter(|d| d.member[a]).fold(0, |m, d| m | 1 << d.v)).collect();
        plan.atoms = self.atoms.clone();
        Some(plan)
    }

    /// `check_upto` for a search that did not keep its states, on the graph of the states it has
    /// expanded.
    pub(crate) fn check_bits<'a>(&mut self, model: &'a Model, checker: &Checker<'a>, bits: &mut LiveBits) -> R<Option<CheckResult>> {
        self.check_graph(model, checker, 0, Some(bits), true)
    }

    /// Checks the graph recorded in `checker` (states, successors, initial states). Nothing is carried
    /// over from an earlier call: simulation calls this with a new graph every time.
    pub fn check<'a>(&mut self, model: &'a Model, checker: &Checker<'a>) -> R<Option<CheckResult>> {
        self.kept = Kept::default();
        let r = self.check_graph(model, checker, checker.states.len(), None, false);
        self.kept = Kept::default();
        r
    }

    /// Checks the graph of the first `limit` states of `checker`, which must be the graph of the last
    /// call with more states added (the search expands states in the order of their numbers, and an
    /// expanded state's successors do not change).
    /// A predicate that cannot be evaluated is reported as TLC reports it, from where its search
    /// stops at it (`Liveness::first_failure`, `Checker::live_failed`).
    pub fn check_upto<'a>(&mut self, model: &'a Model, checker: &Checker<'a>, limit: usize) -> R<Option<CheckResult>> {
        self.check_graph(model, checker, limit, None, true)
    }
    /// The check of `check_upto`, or with `bits` of `check_bits`. `searched`: the graph is that of a
    /// breadth-first search.
    fn check_graph<'a>(&mut self, model: &'a Model, checker: &Checker<'a>, limit: usize, mut bits: Option<&mut LiveBits>, searched: bool) -> R<Option<CheckResult>> {
        if self.groups.is_empty() {
            return Ok(None);
        }
        let mut live = Liveness::new(model, checker);
        live.atoms = std::mem::take(&mut self.atoms);
        live.atom_ids = std::mem::take(&mut self.atom_ids);
        live.props = self.props.clone();
        match &mut bits {
            Some(bits) => {
                live.again = Some(HashMap::new());
                live.view = bits.plan.view;
                live.step_rows = std::mem::take(&mut bits.step_rows);
                live.step_slot = bits.plan.slot.clone();
                live.step_w = bits.plan.width();
                live.s = bits.s;
                live.e_start = std::mem::take(&mut bits.e_start);
                live.e_start.push(bits.e_to.len() as u32);
                live.e_to = std::mem::take(&mut bits.e_to);
                live.e_act = std::mem::take(&mut bits.e_act);
                live.state_cache = std::mem::take(&mut bits.state_cache);
                live.edge_cache = std::mem::take(&mut bits.edge_cache);
                // (the table of a predicate that an earlier check had to evaluate itself)
                let e_count = live.e_to.len();
                for v in live.state_cache.iter_mut().filter(|v| !v.is_empty()) {
                    v.resize(live.s, 0);
                }
                for v in live.edge_cache.iter_mut().filter(|v| !v.is_empty()) {
                    v.resize(e_count, 0);
                }
            }
            None => {
                let k = std::mem::take(&mut self.kept);
                live.s = k.s;
                live.e_start = k.e_start;
                live.e_to = k.e_to;
                live.e_act = k.e_act;
                live.state_cache = k.state_cache;
                live.edge_cache = k.edge_cache;
                live.build_graph(limit);
            }
        }
        let mut found = Ok(None);
        for (i, g) in self.groups.iter().enumerate() {
            match live.check_group(i, &g.tf, &g.pems) {
                Ok(None) => {}
                r => {
                    found = r;
                    break;
                }
            }
        }
        if searched && matches!(&found, Err(e) if evaluation_failed(e)) {
            if let Err(e) = std::mem::replace(&mut found, Ok(None)) {
                let at = live.first_failure(&self.groups);
                // (without the states: they are found again, and the states reached are those of the edges)
                let reached = |s: usize| live.e_to[..live.e_start[s + 1] as usize].iter().max().map_or(0, |&t| t as usize + 1);
                found = Ok(Some(match at {
                    Some((init, s, e)) => checker.live_failed(&e, init, Some(s), live.again.as_mut().map(|memo| (memo, if init { 0 } else { reached(s) }))),
                    None => checker.live_failed(&e, false, None, None),
                }));
            }
        }
        live.drop_extras();
        self.atoms = live.atoms;
        self.atom_ids = live.atom_ids;
        match bits {
            Some(bits) => {
                live.e_start.pop();
                bits.step_rows = live.step_rows;
                bits.e_start = live.e_start;
                bits.e_to = live.e_to;
                bits.e_act = live.e_act;
                bits.state_cache = live.state_cache;
                bits.edge_cache = live.edge_cache;
            }
            None => self.kept = Kept { s: live.s, e_start: live.e_start, e_to: live.e_to, e_act: live.e_act, state_cache: live.state_cache, edge_cache: live.edge_cache },
        }
        found
    }
}

