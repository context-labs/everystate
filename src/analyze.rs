//! Specification dead-code, branch, guard, invariant-vacuity, and variable-liveness analyzer
//! (`everystate -analyze` and `everystate analyze-sweep`).
//!
//! All file/process I/O goes through `HostRef`, keeping this module compatible with
//! `wasm32-unknown-unknown`.
use crate::ast::*;
use crate::checker::{CheckOptions, CheckResult, Checker, LnCheck};
use crate::cli::{basename, dirname, path_join, path_resolve};
use crate::conform::{analyze_trace_with_checker, parse_json, BehaviorStep, ConformOptions, Json, NONE};
use crate::eval::{Evaluator, StateData, StateRef, C};
use crate::host::HostRef;
use crate::intern::*;
use crate::model::{expr_level, loc_str, Model};
use crate::modules::{for_children, Def};
use crate::value::{fmt, val_eq, Value};
use std::cell::Cell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

/// Exit status when `-analyze-strict` finds at least one actionable non-caveated finding.
pub const EXIT_STRICT_FINDINGS: i32 = 15;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AnalyzeMode {
    All,
    Branches,
    Guards,
    Invariants,
    Vars,
    Static,
}

impl AnalyzeMode {
    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "all" => Ok(AnalyzeMode::All),
            "branches" => Ok(AnalyzeMode::Branches),
            "guards" => Ok(AnalyzeMode::Guards),
            "invariants" => Ok(AnalyzeMode::Invariants),
            "vars" => Ok(AnalyzeMode::Vars),
            "static" => Ok(AnalyzeMode::Static),
            _ => Err(format!("unknown -analyze mode '{}' (expected: all, branches, guards, invariants, vars, static)", s)),
        }
    }

    pub fn as_str(&self) -> &'static str {
        match self {
            AnalyzeMode::All => "all",
            AnalyzeMode::Branches => "branches",
            AnalyzeMode::Guards => "guards",
            AnalyzeMode::Invariants => "invariants",
            AnalyzeMode::Vars => "vars",
            AnalyzeMode::Static => "static",
        }
    }

    pub fn needs_dynamic(&self) -> bool {
        !matches!(self, AnalyzeMode::Static)
    }

    fn allows_category(&self, cat: &str, is_static: bool) -> bool {
        match self {
            AnalyzeMode::All => true,
            AnalyzeMode::Branches => cat == "branches",
            AnalyzeMode::Guards => cat == "guards",
            AnalyzeMode::Invariants => cat == "invariants",
            AnalyzeMode::Vars => cat == "vars",
            AnalyzeMode::Static => is_static,
        }
    }
}

#[derive(Clone, Debug)]
pub struct AnalyzeConfig {
    pub mode: AnalyzeMode,
    pub strict: bool,
    pub out_file: Option<String>,
    pub ignore_pcal: bool,
}

impl Default for AnalyzeConfig {
    fn default() -> Self {
        AnalyzeConfig {
            mode: AnalyzeMode::All,
            strict: false,
            out_file: None,
            ignore_pcal: false,
        }
    }
}

/// RAII guard that pauses evaluator probe recording during replays, trace rebuilds,
/// `ALIAS` formatting, `POSTCONDITION` checks, `ASSUME` checks, and liveness re-evaluations.
pub struct ProbePause<'a> {
    ev: &'a Evaluator,
    prev: bool,
}

impl<'a> ProbePause<'a> {
    #[inline]
    pub fn pause(ev: &'a Evaluator) -> Self {
        let prev = ev.probe_active.replace(false);
        ProbePause { ev, prev }
    }
}

impl Drop for ProbePause<'_> {
    #[inline]
    fn drop(&mut self) {
        self.ev.probe_active.set(self.prev);
    }
}

// ---------------------------------------------------------------------------------------------
// ProbeTable: deterministic AST probe assignment and O(1) runtime counters
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ProbeKind {
    Action,
    OrBranch,
    IfBranch { is_then: bool },
    CaseArm { idx: usize },
    CaseOther,
    Guard,
    Implication,
    QuantDomain { forall: bool },
}

impl ProbeKind {
    pub fn tag(&self) -> String {
        match self {
            ProbeKind::Action => "action".to_string(),
            ProbeKind::OrBranch => "or".to_string(),
            ProbeKind::IfBranch { is_then: true } => "if_then".to_string(),
            ProbeKind::IfBranch { is_then: false } => "if_else".to_string(),
            ProbeKind::CaseArm { idx } => format!("case_arm_{}", idx),
            ProbeKind::CaseOther => "case_other".to_string(),
            ProbeKind::Guard => "guard".to_string(),
            ProbeKind::Implication => "implication".to_string(),
            ProbeKind::QuantDomain { forall: true } => "forall".to_string(),
            ProbeKind::QuantDomain { forall: false } => "exists".to_string(),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ProbeKey {
    Action(usize),
    OrBranch(usize),
    IfBranch(usize, bool),
    CaseArm(usize, usize),
    CaseOther(usize),
    Guard(usize),
    Implication(usize),
    QuantDomain(usize),
}

#[derive(Default)]
pub struct ProbeCell {
    pub reached: Cell<u64>,
    pub taken: Cell<u64>,
    pub not_taken: Cell<u64>,
    pub yielded: Cell<u64>,
    pub action_taken: Cell<u64>,
    pub cond_true: Cell<u64>,
    pub empty_domain: Cell<u64>,
    pub nonempty_domain: Cell<u64>,
}

#[derive(Clone, Debug)]
pub struct ProbeInfo {
    pub id: usize,
    pub anchor: String,
    pub kind: ProbeKind,
    pub module: String,
    pub loc: Loc,
    pub head_loc: Loc,
    pub owner: String,
    pub in_invariant: bool,
    pub pcal_generated: bool,
}

pub struct ProbeTable {
    pub infos: Vec<ProbeInfo>,
    pub cells: Vec<ProbeCell>,
    key_to_id: HashMap<ProbeKey, usize>,
    used_anchors: HashMap<String, usize>,
    /// Maps `model.actions` index `ai` to its `Action` probe id.
    action_to_probe: Vec<usize>,
    /// Maps each probe id back to its owning action probe id (if registered under an action).
    pub probe_parent_action: Vec<Option<usize>>,
}

impl ProbeTable {
    pub fn new(model: &Model) -> Rc<Self> {
        let has_pcal = is_pcal_model(model);
        let mut table = ProbeTable {
            infos: Vec::new(),
            cells: Vec::new(),
            key_to_id: HashMap::new(),
            used_anchors: HashMap::new(),
            action_to_probe: Vec::with_capacity(model.actions.len()),
            probe_parent_action: Vec::new(),
        };

        // 1. Register Action probes (grouped by TLC's `cover.key` so parameterized `\E p : Act(p)`
        //    shares one source-level action probe, while distinct disjuncts each get their own).
        let mut cover_to_probe: HashMap<usize, usize> = HashMap::new();
        for a in &model.actions {
            let pid = if let Some(&existing) = cover_to_probe.get(&a.cover.key) {
                existing
            } else {
                let head_loc = a.cover.def.map(|(_, h, _)| h).unwrap_or(a.loc);
                let pcal = has_pcal && is_pcal_action(&a.name, a.e);
                let id = table.register(
                    ProbeKey::Action(a.cover.key),
                    ProbeKind::Action,
                    &a.module,
                    a.loc,
                    head_loc,
                    &a.name,
                    false,
                    pcal,
                    None,
                );
                cover_to_probe.insert(a.cover.key, id);
                id
            };
            table.action_to_probe.push(pid);
        }

        // 2. Walk each action's AST in deterministic pre-order.
        let mut visited_action_defs: HashSet<usize> = HashSet::new();
        let mut visited_action_nodes: HashSet<usize> = HashSet::new();
        for (ai, a) in model.actions.iter().enumerate() {
            let parent_act = table.action_to_probe[ai];
            let pcal = has_pcal && is_pcal_action(&a.name, a.e);
            table.walk_action_node(
                model,
                a.e,
                &a.ctx,
                &a.name,
                &a.module,
                parent_act,
                pcal,
                &mut visited_action_defs,
                &mut visited_action_nodes,
            );
        }

        // 3. Walk each invariant's AST in deterministic pre-order.
        let mut visited_inv_defs: HashSet<usize> = HashSet::new();
        let mut visited_inv_nodes: HashSet<usize> = HashSet::new();
        for inv in &model.invariants {
            let inv_mod = inv.e.module_str().unwrap_or_else(|| model.root_name.clone());
            table.walk_inv_node(
                model,
                inv.e,
                &inv.name,
                &inv_mod,
                has_pcal,
                &mut visited_inv_defs,
                &mut visited_inv_nodes,
            );
        }

        Rc::new(table)
    }

    #[allow(clippy::too_many_arguments)]
    fn register(
        &mut self,
        key: ProbeKey,
        kind: ProbeKind,
        module: &str,
        loc: Loc,
        head_loc: Loc,
        owner: &str,
        in_invariant: bool,
        pcal_generated: bool,
        parent_action: Option<usize>,
    ) -> usize {
        if let Some(&id) = self.key_to_id.get(&key) {
            if in_invariant {
                self.infos[id].in_invariant = true;
            }
            return id;
        }
        let id = self.infos.len();
        let base_anchor = if matches!(kind, ProbeKind::Action) && !owner.is_empty() {
            format!(
                "{}:{}:{}-{}:{}:{}:{}",
                module,
                loc[0],
                loc[1],
                loc[2],
                loc[3],
                kind.tag(),
                owner
            )
        } else {
            format!(
                "{}:{}:{}-{}:{}:{}",
                module,
                loc[0],
                loc[1],
                loc[2],
                loc[3],
                kind.tag()
            )
        };
        let anchor = if !self.used_anchors.contains_key(&base_anchor) {
            self.used_anchors.insert(base_anchor.clone(), 1);
            base_anchor
        } else {
            let with_owner = if !matches!(kind, ProbeKind::Action) && !owner.is_empty() {
                format!("{}:{}", base_anchor, owner)
            } else {
                String::new()
            };
            if !with_owner.is_empty() && !self.used_anchors.contains_key(&with_owner) {
                self.used_anchors.insert(with_owner.clone(), 1);
                with_owner
            } else {
                let mut cnt = self.used_anchors.get(&base_anchor).copied().unwrap_or(1) + 1;
                let mut cand = format!("{}#{}", base_anchor, cnt);
                while self.used_anchors.contains_key(&cand) {
                    cnt += 1;
                    cand = format!("{}#{}", base_anchor, cnt);
                }
                self.used_anchors.insert(base_anchor, cnt);
                self.used_anchors.insert(cand.clone(), 1);
                cand
            }
        };
        self.infos.push(ProbeInfo {
            id,
            anchor,
            kind,
            module: module.to_string(),
            loc,
            head_loc,
            owner: owner.to_string(),
            in_invariant,
            pcal_generated,
        });
        self.cells.push(ProbeCell::default());
        self.key_to_id.insert(key, id);
        self.probe_parent_action.push(parent_action);
        id
    }

    #[allow(clippy::too_many_arguments)]
    fn walk_action_node(
        &mut self,
        model: &Model,
        n: N,
        ctx: &C,
        owner: &str,
        fallback_mod: &str,
        parent_act: usize,
        pcal_parent: bool,
        visited_defs: &mut HashSet<usize>,
        visited_nodes: &mut HashSet<usize>,
    ) {
        let ptr = n as *const Node as usize;
        if !visited_nodes.insert(ptr) {
            return;
        }
        let m = n.module_str().unwrap_or_else(|| fallback_mod.to_string());
        let pcal = pcal_parent || (is_pcal_model(model) && is_pcal_expr(n));
        match &n.e {
            E::Op(K::And, items) => {
                for item in items {
                    let is_structural = matches!(
                        &item.e,
                        E::Op(K::And | K::Or | K::If | K::Imp, _) | E::Case { .. } | E::Bool(true)
                    );
                    if !is_structural && expr_level(model.ev, item, ctx) <= 1 {
                        // If item is a zero-arg user Def whose body is a conjunction, recurse into its
                        // conjuncts rather than treating the whole conjunction as one coarse guard.
                        let expands_to_and = match &item.e {
                            E::App { args, r, .. } if args.is_empty() => match r.get() {
                                Res::Def(d) => d.resolved().body.get().is_some_and(|b| b.is_k(K::And)),
                                _ => false,
                            },
                            _ => false,
                        };
                        if !expands_to_and {
                            let im = item.module_str().unwrap_or_else(|| m.clone());
                            let ipcal = pcal || (is_pcal_model(model) && is_pcal_expr(item));
                            self.register(
                                ProbeKey::Guard(item as *const Node as usize),
                                ProbeKind::Guard,
                                &im,
                                item.loc,
                                item.loc,
                                owner,
                                false,
                                ipcal,
                                Some(parent_act),
                            );
                        }
                    }
                    self.walk_action_node(model, item, ctx, owner, &m, parent_act, pcal, visited_defs, visited_nodes);
                }
            }
            E::Op(K::Or, branches) => {
                for b in branches {
                    let bm = b.module_str().unwrap_or_else(|| m.clone());
                    let bpcal = pcal || (is_pcal_model(model) && is_pcal_expr(b));
                    self.register(
                        ProbeKey::OrBranch(b as *const Node as usize),
                        ProbeKind::OrBranch,
                        &bm,
                        b.loc,
                        b.loc,
                        owner,
                        false,
                        bpcal,
                        Some(parent_act),
                    );
                    self.walk_action_node(model, b, ctx, owner, &bm, parent_act, bpcal, visited_defs, visited_nodes);
                }
            }
            E::Op(K::If, a) => {
                self.walk_action_node(model, &a[0], ctx, owner, &m, parent_act, pcal, visited_defs, visited_nodes);
                let tm = a[1].module_str().unwrap_or_else(|| m.clone());
                self.register(
                    ProbeKey::IfBranch(ptr, true),
                    ProbeKind::IfBranch { is_then: true },
                    &tm,
                    a[1].loc,
                    a[1].loc,
                    owner,
                    false,
                    pcal,
                    Some(parent_act),
                );
                self.walk_action_node(model, &a[1], ctx, owner, &tm, parent_act, pcal, visited_defs, visited_nodes);
                let em = a[2].module_str().unwrap_or_else(|| m.clone());
                self.register(
                    ProbeKey::IfBranch(ptr, false),
                    ProbeKind::IfBranch { is_then: false },
                    &em,
                    a[2].loc,
                    a[2].loc,
                    owner,
                    false,
                    pcal,
                    Some(parent_act),
                );
                self.walk_action_node(model, &a[2], ctx, owner, &em, parent_act, pcal, visited_defs, visited_nodes);
            }
            E::Case { arms, other } => {
                for (idx, (cond, body)) in arms.iter().enumerate() {
                    let am = body.module_str().unwrap_or_else(|| cond.module_str().unwrap_or_else(|| m.clone()));
                    let arm_loc = [cond.loc[0], cond.loc[1], body.loc[2], body.loc[3]];
                    self.register(
                        ProbeKey::CaseArm(ptr, idx),
                        ProbeKind::CaseArm { idx },
                        &am,
                        arm_loc,
                        cond.loc,
                        owner,
                        false,
                        pcal,
                        Some(parent_act),
                    );
                    self.walk_action_node(model, cond, ctx, owner, &am, parent_act, pcal, visited_defs, visited_nodes);
                    self.walk_action_node(model, body, ctx, owner, &am, parent_act, pcal, visited_defs, visited_nodes);
                }
                if let Some(o) = other {
                    let om = o.module_str().unwrap_or_else(|| m.clone());
                    self.register(
                        ProbeKey::CaseOther(ptr),
                        ProbeKind::CaseOther,
                        &om,
                        o.loc,
                        o.loc,
                        owner,
                        false,
                        pcal,
                        Some(parent_act),
                    );
                    self.walk_action_node(model, o, ctx, owner, &om, parent_act, pcal, visited_defs, visited_nodes);
                }
            }
            E::Op(K::Imp, a) => {
                self.register(
                    ProbeKey::Implication(ptr),
                    ProbeKind::Implication,
                    &m,
                    n.loc,
                    a[0].loc,
                    owner,
                    false,
                    pcal,
                    Some(parent_act),
                );
                self.walk_action_node(model, &a[0], ctx, owner, &m, parent_act, pcal, visited_defs, visited_nodes);
                self.walk_action_node(model, &a[1], ctx, owner, &m, parent_act, pcal, visited_defs, visited_nodes);
            }
            E::Quant { forall, bounds, body } => {
                self.register(
                    ProbeKey::QuantDomain(ptr),
                    ProbeKind::QuantDomain { forall: *forall },
                    &m,
                    n.loc,
                    n.loc,
                    owner,
                    false,
                    pcal,
                    Some(parent_act),
                );
                for b in bounds {
                    if let Some(s) = &b.set {
                        self.walk_action_node(model, s, ctx, owner, &m, parent_act, pcal, visited_defs, visited_nodes);
                    }
                }
                self.walk_action_node(model, body, ctx, owner, &m, parent_act, pcal, visited_defs, visited_nodes);
            }
            E::App { args, r, .. } => {
                for a in args {
                    self.walk_action_node(model, a, ctx, owner, &m, parent_act, pcal, visited_defs, visited_nodes);
                }
                if let Res::Def(rd) = r.get() {
                    let d = rd.resolved();
                    if d.builtin.get().is_none() && d.module == model.root.name.unwrap_or(d.module) {
                        let dptr = d as *const Def as usize;
                        if visited_defs.insert(dptr) {
                            if let Some(body) = d.body.get() {
                                self.walk_action_node(model, body, &None, owner, &d.module.to_string(), parent_act, pcal, visited_defs, visited_nodes);
                            }
                        }
                    }
                }
            }
            E::Let { defs, body } => {
                for ld in *defs {
                    if let LetDef::Def(d) = ld {
                        self.walk_action_node(model, &d.body, ctx, owner, &m, parent_act, pcal, visited_defs, visited_nodes);
                    }
                }
                self.walk_action_node(model, body, ctx, owner, &m, parent_act, pcal, visited_defs, visited_nodes);
            }
            _ => {
                for_children(n, &mut |c| {
                    self.walk_action_node(model, c, ctx, owner, &m, parent_act, pcal, visited_defs, visited_nodes);
                });
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn walk_inv_node(
        &mut self,
        model: &Model,
        n: N,
        owner: &str,
        fallback_mod: &str,
        has_pcal: bool,
        visited_defs: &mut HashSet<usize>,
        visited_nodes: &mut HashSet<usize>,
    ) {
        let ptr = n as *const Node as usize;
        if !visited_nodes.insert(ptr) {
            return;
        }
        let m = n.module_str().unwrap_or_else(|| fallback_mod.to_string());
        let pcal = has_pcal && is_pcal_expr(n);
        match &n.e {
            E::Op(K::Imp, a) => {
                self.register(
                    ProbeKey::Implication(ptr),
                    ProbeKind::Implication,
                    &m,
                    n.loc,
                    a[0].loc,
                    owner,
                    true,
                    pcal,
                    None,
                );
                self.walk_inv_node(model, &a[0], owner, &m, has_pcal, visited_defs, visited_nodes);
                self.walk_inv_node(model, &a[1], owner, &m, has_pcal, visited_defs, visited_nodes);
            }
            E::Quant { forall, bounds, body } => {
                self.register(
                    ProbeKey::QuantDomain(ptr),
                    ProbeKind::QuantDomain { forall: *forall },
                    &m,
                    n.loc,
                    n.loc,
                    owner,
                    true,
                    pcal,
                    None,
                );
                for b in bounds {
                    if let Some(s) = &b.set {
                        self.walk_inv_node(model, s, owner, &m, has_pcal, visited_defs, visited_nodes);
                    }
                }
                self.walk_inv_node(model, body, owner, &m, has_pcal, visited_defs, visited_nodes);
            }
            E::Op(K::If, a) => {
                self.walk_inv_node(model, &a[0], owner, &m, has_pcal, visited_defs, visited_nodes);
                let tm = a[1].module_str().unwrap_or_else(|| m.clone());
                self.register(
                    ProbeKey::IfBranch(ptr, true),
                    ProbeKind::IfBranch { is_then: true },
                    &tm,
                    a[1].loc,
                    a[1].loc,
                    owner,
                    true,
                    pcal,
                    None,
                );
                self.walk_inv_node(model, &a[1], owner, &tm, has_pcal, visited_defs, visited_nodes);
                let em = a[2].module_str().unwrap_or_else(|| m.clone());
                self.register(
                    ProbeKey::IfBranch(ptr, false),
                    ProbeKind::IfBranch { is_then: false },
                    &em,
                    a[2].loc,
                    a[2].loc,
                    owner,
                    true,
                    pcal,
                    None,
                );
                self.walk_inv_node(model, &a[2], owner, &em, has_pcal, visited_defs, visited_nodes);
            }
            E::Case { arms, other } => {
                for (idx, (cond, body)) in arms.iter().enumerate() {
                    let am = body.module_str().unwrap_or_else(|| cond.module_str().unwrap_or_else(|| m.clone()));
                    let arm_loc = [cond.loc[0], cond.loc[1], body.loc[2], body.loc[3]];
                    self.register(
                        ProbeKey::CaseArm(ptr, idx),
                        ProbeKind::CaseArm { idx },
                        &am,
                        arm_loc,
                        cond.loc,
                        owner,
                        true,
                        pcal,
                        None,
                    );
                    self.walk_inv_node(model, cond, owner, &am, has_pcal, visited_defs, visited_nodes);
                    self.walk_inv_node(model, body, owner, &am, has_pcal, visited_defs, visited_nodes);
                }
                if let Some(o) = other {
                    let om = o.module_str().unwrap_or_else(|| m.clone());
                    self.register(
                        ProbeKey::CaseOther(ptr),
                        ProbeKind::CaseOther,
                        &om,
                        o.loc,
                        o.loc,
                        owner,
                        true,
                        pcal,
                        None,
                    );
                    self.walk_inv_node(model, o, owner, &om, has_pcal, visited_defs, visited_nodes);
                }
            }
            E::App { args, r, .. } => {
                for a in args {
                    self.walk_inv_node(model, a, owner, &m, has_pcal, visited_defs, visited_nodes);
                }
                if let Res::Def(rd) = r.get() {
                    let d = rd.resolved();
                    if d.builtin.get().is_none() && d.module == model.root.name.unwrap_or(d.module) {
                        let dptr = d as *const Def as usize;
                        if visited_defs.insert(dptr) {
                            if let Some(body) = d.body.get() {
                                self.walk_inv_node(model, body, owner, &d.module.to_string(), has_pcal, visited_defs, visited_nodes);
                            }
                        }
                    }
                }
            }
            E::Let { defs, body } => {
                for ld in *defs {
                    if let LetDef::Def(d) = ld {
                        self.walk_inv_node(model, &d.body, owner, &m, has_pcal, visited_defs, visited_nodes);
                    }
                }
                self.walk_inv_node(model, body, owner, &m, has_pcal, visited_defs, visited_nodes);
            }
            _ => {
                for_children(n, &mut |c| {
                    self.walk_inv_node(model, c, owner, &m, has_pcal, visited_defs, visited_nodes);
                });
            }
        }
    }

    #[inline]
    pub fn lookup(&self, key: ProbeKey) -> Option<usize> {
        self.key_to_id.get(&key).copied()
    }

    #[inline]
    pub fn action_probe(&self, ai: usize) -> Option<usize> {
        self.action_to_probe.get(ai).copied()
    }

    #[inline]
    pub fn bump_reached(&self, id: usize) {
        let c = &self.cells[id].reached;
        c.set(c.get() + 1);
    }

    #[inline]
    pub fn bump_taken(&self, id: usize) {
        let c = &self.cells[id].taken;
        c.set(c.get() + 1);
    }

    #[inline]
    pub fn bump_not_taken(&self, id: usize) {
        let c = &self.cells[id].not_taken;
        c.set(c.get() + 1);
    }

    #[inline]
    pub fn bump_yielded(&self, id: usize, n: u64) {
        let c = &self.cells[id].yielded;
        c.set(c.get() + n);
    }

    #[inline]
    pub fn bump_action_taken(&self, id: usize) {
        let c = &self.cells[id].action_taken;
        c.set(c.get() + 1);
    }

    #[inline]
    pub fn bump_cond_true(&self, id: usize) {
        let c = &self.cells[id].cond_true;
        c.set(c.get() + 1);
    }

    #[inline]
    pub fn bump_quant(&self, id: usize, empty: bool) {
        self.bump_reached(id);
        if empty {
            let c = &self.cells[id].empty_domain;
            c.set(c.get() + 1);
            self.bump_not_taken(id);
        } else {
            let c = &self.cells[id].nonempty_domain;
            c.set(c.get() + 1);
            self.bump_taken(id);
        }
    }

    pub fn probes_json(&self) -> Vec<Json> {
        self.infos
            .iter()
            .zip(&self.cells)
            .map(|(info, cell)| {
                let mut fields = vec![
                    ("id".into(), Json::Int(info.id as i64)),
                    ("anchor".into(), Json::Str(info.anchor.clone())),
                    ("kind".into(), Json::Str(info.kind.tag())),
                    ("module".into(), Json::Str(info.module.clone())),
                    ("loc".into(), loc_json(&info.loc)),
                    ("headLoc".into(), loc_json(&info.head_loc)),
                    ("owner".into(), Json::Str(info.owner.clone())),
                    ("inInvariant".into(), Json::Bool(info.in_invariant)),
                    ("reached".into(), Json::Int(cell.reached.get() as i64)),
                    ("taken".into(), Json::Int(cell.taken.get() as i64)),
                    ("notTaken".into(), Json::Int(cell.not_taken.get() as i64)),
                    ("yielded".into(), Json::Int(cell.yielded.get() as i64)),
                ];
                if matches!(info.kind, ProbeKind::CaseArm { .. }) {
                    fields.push(("condTrue".into(), Json::Int(cell.cond_true.get() as i64)));
                }
                if matches!(info.kind, ProbeKind::QuantDomain { .. }) {
                    fields.push(("emptyDomain".into(), Json::Int(cell.empty_domain.get() as i64)));
                    fields.push(("nonemptyDomain".into(), Json::Int(cell.nonempty_domain.get() as i64)));
                }
                Json::Obj(fields)
            })
            .collect()
    }
}

// ---------------------------------------------------------------------------------------------
// Dynamic state / variable / constraint tracker attached to Checker when `-analyze` is enabled
// ---------------------------------------------------------------------------------------------

const MAX_DISTINCT_SAMPLE: usize = 32;

pub struct AnalyzeTracker {
    pub constraint_pruned_states: u64,
    pub action_constraint_pruned_steps: u64,
    pub var_first: Vec<Option<Value>>,
    pub var_varied: Vec<bool>,
    pub var_distinct_sample: Vec<Vec<Value>>,
    pub var_distinct_overflow: Vec<bool>,
    pub var_mutations: Vec<u64>,
    pub states_observed: u64,
    pub steps_observed: u64,
}

impl AnalyzeTracker {
    pub fn new(nvars: usize) -> Self {
        AnalyzeTracker {
            constraint_pruned_states: 0,
            action_constraint_pruned_steps: 0,
            var_first: vec![None; nvars],
            var_varied: vec![false; nvars],
            var_distinct_sample: vec![Vec::new(); nvars],
            var_distinct_overflow: vec![false; nvars],
            var_mutations: vec![0; nvars],
            states_observed: 0,
            steps_observed: 0,
        }
    }

    pub fn observe_state(&mut self, s: &StateRef, nvars: usize) {
        self.states_observed += 1;
        for i in 0..nvars {
            let v = s.get(i);
            if matches!(v, Value::Undef) {
                continue;
            }
            match &self.var_first[i] {
                None => {
                    self.var_first[i] = Some(v.clone());
                    self.var_distinct_sample[i].push(v);
                }
                Some(first) => {
                    if !self.var_varied[i] && !matches!(val_eq(first, &v), Ok(true)) {
                        self.var_varied[i] = true;
                    }
                    if !self.var_distinct_overflow[i] {
                        let already = self.var_distinct_sample[i].iter().any(|x| matches!(val_eq(x, &v), Ok(true)));
                        if !already {
                            if self.var_distinct_sample[i].len() < MAX_DISTINCT_SAMPLE {
                                self.var_distinct_sample[i].push(v);
                            } else {
                                self.var_distinct_overflow[i] = true;
                            }
                        }
                    }
                }
            }
        }
    }

    pub fn observe_step(&mut self, s: &StateRef, t: &StateRef, nvars: usize) {
        self.steps_observed += 1;
        for i in 0..nvars {
            if !matches!(val_eq(&s.get(i), &t.get(i)), Ok(true)) {
                self.var_mutations[i] += 1;
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------
// PlusCal detection helpers
// ---------------------------------------------------------------------------------------------

fn is_pcal_model(model: &Model) -> bool {
    let has_pc = model.vars.iter().any(|v| v.name.to_string() == "pc");
    let has_terminating = model.root.own_defs.iter().any(|d| {
        let nm = d.name.to_string();
        nm == "Terminating" || nm == "Termination" || nm == "procSet"
    });
    has_pc && has_terminating
}

fn is_pcal_action(action_name: &str, body: N) -> bool {
    action_name == "Terminating" || is_pcal_expr(body)
}

fn is_pcal_def_name(name: &str) -> bool {
    matches!(name, "Terminating" | "Termination" | "procSet" | "vars" | "Spec" | "Init" | "Next")
}

fn is_pcal_expr(n: N) -> bool {
    match &n.e {
        E::Op(K::Eq, a) if a.len() == 2 => {
            let lhs_pc = is_pc_ref(&a[0]);
            let rhs_done = matches!(&a[1].e, E::Str(s, _) if s.as_ref() == "Done");
            lhs_pc && rhs_done
        }
        E::Op(K::And, items) => items.iter().any(|x| is_pcal_expr(x)),
        E::Quant { forall: true, body, .. } => is_pcal_expr(body),
        E::App { name, .. } => name.to_string() == "Terminating",
        _ => false,
    }
}

fn is_pc_ref(n: N) -> bool {
    match &n.e {
        E::App { name, .. } => name.to_string() == "pc",
        E::FnApp { f, .. } => is_pc_ref(f),
        _ => false,
    }
}

// ---------------------------------------------------------------------------------------------
// Static Analysis: Variable Read/Write Matrix, Unused Definitions, Invariant Static Checks
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Default)]
struct VarStatic {
    read_in_next_other: bool,
    read_in_next_self: bool,
    read_in_init_other: bool,
    read_in_invariants: bool,
    read_in_constraints_or_view: bool,
    written_in_init: bool,
    mutated_in_next: bool,
    unchanged_in_next: bool,
}

fn resolve_decl_var_idx(n: N, subst_frames: &[&[InstSubst]]) -> Option<usize> {
    if let E::App { name, args, r, .. } = &n.e {
        if args.is_empty() {
            if let Res::Decl(d) = r.get() {
                if d.is_var && d.idx.get() >= 0 {
                    return Some(d.idx.get() as usize);
                }
                if let Some((top, parent)) = subst_frames.split_last() {
                    if let Some(s) = top.iter().find(|s| s.name == *name) {
                        return resolve_decl_var_idx(s.e, parent);
                    }
                }
            }
        }
    }
    None
}

fn primed_plain_var_idx(n: N, subst_frames: &[&[InstSubst]]) -> Option<usize> {
    if let E::Op(K::Prime, a) = &n.e {
        if a.len() == 1 {
            return resolve_decl_var_idx(&a[0], subst_frames);
        }
    }
    None
}

/// Checks whether parameter `param_name` appears inside a primed or UNCHANGED context in `n`.
fn param_is_primed(n: N, param_name: Name, under_prime: bool) -> bool {
    match &n.e {
        E::Op(K::Prime, a) => a.iter().any(|x| param_is_primed(x, param_name, true)),
        E::App { name, args, r, .. } => {
            if under_prime && matches!(r.get(), Res::Local) && *name == param_name {
                return true;
            }
            args.iter().any(|x| param_is_primed(x, param_name, under_prime))
        }
        _ => {
            let mut found = false;
            for_children(n, &mut |c| {
                if !found && param_is_primed(c, param_name, under_prime) {
                    found = true;
                }
            });
            found
        }
    }
}

fn collect_unchanged_vars(
    n: N,
    out: &mut Vec<usize>,
    seen_defs: &mut HashSet<(usize, usize)>,
    subst_frames: &[&[InstSubst]],
) {
    let frame_id = subst_frames.last().map_or(0usize, |f| f.as_ptr() as usize);
    match &n.e {
        E::App { name, args, r, .. } => {
            if let Res::Decl(d) = r.get() {
                if d.is_var && d.idx.get() >= 0 {
                    out.push(d.idx.get() as usize);
                } else if let Some((top, parent)) = subst_frames.split_last() {
                    if let Some(s) = top.iter().find(|s| s.name == *name) {
                        collect_unchanged_vars(s.e, out, seen_defs, parent);
                    }
                }
            } else if let Res::Def(rd) = r.get() {
                let d = rd.resolved();
                if d.builtin.get().is_none() && seen_defs.insert((d as *const Def as usize, frame_id)) {
                    if let Some(inst) = &d.inst {
                        if let Some(b) = inst.orig.body.get() {
                            let mut next_frames = subst_frames.to_vec();
                            next_frames.push(inst.substs.as_slice());
                            collect_unchanged_vars(b, out, seen_defs, &next_frames);
                        }
                    } else if let Some(b) = d.body.get() {
                        collect_unchanged_vars(b, out, seen_defs, subst_frames);
                    }
                }
            }
            for a in args {
                collect_unchanged_vars(a, out, seen_defs, subst_frames);
            }
        }
        _ => {
            for_children(n, &mut |c| collect_unchanged_vars(c, out, seen_defs, subst_frames));
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum VarWalkCtx {
    Init,
    Next,
    InvariantOrProp,
    ConstraintOrView,
}

fn walk_vars(
    n: N,
    ctx_kind: VarWalkCtx,
    prime_depth: u32,
    self_var: Option<usize>,
    matrix: &mut [VarStatic],
    seen_defs: &mut HashSet<(usize, u8, u32, usize)>,
    subst_frames: &[&[InstSubst]],
) {
    let ctx_tag = match ctx_kind {
        VarWalkCtx::Init => 0u8,
        VarWalkCtx::Next => 1,
        VarWalkCtx::InvariantOrProp => 2,
        VarWalkCtx::ConstraintOrView => 3,
    };
    let frame_id = subst_frames.last().map_or(0usize, |f| f.as_ptr() as usize);
    match &n.e {
        E::Op(K::Unchanged, a) if ctx_kind == VarWalkCtx::Next => {
            let mut vars = Vec::new();
            let mut sdefs = HashSet::new();
            collect_unchanged_vars(&a[0], &mut vars, &mut sdefs, subst_frames);
            for v in vars {
                if v < matrix.len() {
                    matrix[v].unchanged_in_next = true;
                }
            }
            return;
        }
        E::Op(K::Eq, a) if a.len() == 2 && ctx_kind == VarWalkCtx::Next && prime_depth == 0 => {
            if let Some(v) = primed_plain_var_idx(&a[0], subst_frames) {
                if resolve_decl_var_idx(&a[1], subst_frames) == Some(v) {
                    if v < matrix.len() {
                        matrix[v].unchanged_in_next = true;
                    }
                    return;
                }
                if v < matrix.len() {
                    matrix[v].mutated_in_next = true;
                }
                walk_vars(&a[1], ctx_kind, 0, Some(v), matrix, seen_defs, subst_frames);
                return;
            }
            if let Some(v) = primed_plain_var_idx(&a[1], subst_frames) {
                if resolve_decl_var_idx(&a[0], subst_frames) == Some(v) {
                    if v < matrix.len() {
                        matrix[v].unchanged_in_next = true;
                    }
                    return;
                }
                if v < matrix.len() {
                    matrix[v].mutated_in_next = true;
                }
                walk_vars(&a[0], ctx_kind, 0, Some(v), matrix, seen_defs, subst_frames);
                return;
            }
        }
        E::Op(K::In | K::Subseteq, a) if a.len() == 2 && ctx_kind == VarWalkCtx::Next && prime_depth == 0 => {
            if let Some(v) = primed_plain_var_idx(&a[0], subst_frames) {
                if v < matrix.len() {
                    matrix[v].mutated_in_next = true;
                }
                walk_vars(&a[1], ctx_kind, 0, Some(v), matrix, seen_defs, subst_frames);
                return;
            }
        }
        E::Op(K::Eq | K::In | K::Subseteq, a) if a.len() == 2 && ctx_kind == VarWalkCtx::Init && prime_depth == 0 => {
            if let Some(v) = resolve_decl_var_idx(&a[0], subst_frames) {
                if v < matrix.len() {
                    matrix[v].written_in_init = true;
                }
                walk_vars(&a[1], ctx_kind, 0, Some(v), matrix, seen_defs, subst_frames);
                return;
            }
        }
        E::Op(K::Prime, a) => {
            for x in a {
                walk_vars(x, ctx_kind, prime_depth + 1, self_var, matrix, seen_defs, subst_frames);
            }
            return;
        }
        E::App { name, args, r, .. } => {
            match r.get() {
                Res::Decl(d) => {
                    if d.is_var && d.idx.get() >= 0 {
                        let idx = d.idx.get() as usize;
                        if idx < matrix.len() {
                            match ctx_kind {
                                VarWalkCtx::Init => {
                                    if self_var == Some(idx) || self_var.is_none() {
                                        matrix[idx].written_in_init = true;
                                    } else {
                                        matrix[idx].read_in_init_other = true;
                                    }
                                }
                                VarWalkCtx::Next => {
                                    if prime_depth > 0 {
                                        matrix[idx].mutated_in_next = true;
                                    } else if self_var == Some(idx) {
                                        matrix[idx].read_in_next_self = true;
                                    } else {
                                        matrix[idx].read_in_next_other = true;
                                    }
                                }
                                VarWalkCtx::InvariantOrProp => {
                                    matrix[idx].read_in_invariants = true;
                                }
                                VarWalkCtx::ConstraintOrView => {
                                    matrix[idx].read_in_constraints_or_view = true;
                                }
                            }
                        }
                    } else if let Some((top, parent)) = subst_frames.split_last() {
                        if let Some(s) = top.iter().find(|s| s.name == *name) {
                            walk_vars(s.e, ctx_kind, prime_depth, self_var, matrix, seen_defs, parent);
                        }
                    }
                }
                Res::Def(rd) => {
                    let d = rd.resolved();
                    // Check if any parameter is primed in d's body (e.g. `Inc(x)` where `Inc(v) == v' = v + 1`).
                    if ctx_kind == VarWalkCtx::Next && !args.is_empty() && d.builtin.get().is_none() {
                        let body_opt = d.inst.as_ref().and_then(|i| i.orig.body.get()).or_else(|| d.body.get());
                        let params = d.inst.as_ref().map_or(&d.params, |i| &i.orig.params);
                        if let Some(b) = body_opt {
                            for (p, arg) in params.iter().zip(args.iter()) {
                                if param_is_primed(b, p.name, false) {
                                    if let Some(v) = resolve_decl_var_idx(arg, subst_frames) {
                                        if v < matrix.len() {
                                            matrix[v].mutated_in_next = true;
                                        }
                                    }
                                }
                            }
                        }
                    }
                    for a in args {
                        walk_vars(a, ctx_kind, prime_depth, self_var, matrix, seen_defs, subst_frames);
                    }
                    if d.builtin.get().is_none() {
                        let key = (d as *const Def as usize, ctx_tag, prime_depth.min(1), frame_id);
                        if seen_defs.insert(key) {
                            if let Some(inst) = &d.inst {
                                if let Some(b) = inst.orig.body.get() {
                                    let mut next_frames = subst_frames.to_vec();
                                    next_frames.push(inst.substs.as_slice());
                                    walk_vars(b, ctx_kind, prime_depth, self_var, matrix, seen_defs, &next_frames);
                                }
                            } else if let Some(b) = d.body.get() {
                                walk_vars(b, ctx_kind, prime_depth, self_var, matrix, seen_defs, subst_frames);
                            }
                        }
                    }
                    return;
                }
                _ => {}
            }
            for a in args {
                walk_vars(a, ctx_kind, prime_depth, self_var, matrix, seen_defs, subst_frames);
            }
            return;
        }
        _ => {}
    }
    for_children(n, &mut |c| walk_vars(c, ctx_kind, prime_depth, self_var, matrix, seen_defs, subst_frames));
}

fn compute_var_matrix(model: &Model) -> Vec<VarStatic> {
    let mut matrix = vec![VarStatic::default(); model.vars.len()];
    let mut seen = HashSet::new();
    for p in &model.inits {
        walk_vars(p.e, VarWalkCtx::Init, 0, None, &mut matrix, &mut seen, &[]);
    }
    for a in &model.actions {
        walk_vars(a.e, VarWalkCtx::Next, 0, None, &mut matrix, &mut seen, &[]);
    }
    for p in model
        .invariants
        .iter()
        .chain(&model.implied_inits)
        .chain(&model.implied_actions)
        .chain(&model.live_props)
        .chain(&model.fairness)
    {
        walk_vars(p.e, VarWalkCtx::InvariantOrProp, 0, None, &mut matrix, &mut seen, &[]);
    }
    for pc in &model.postconditions {
        walk_vars(pc.pred.e, VarWalkCtx::InvariantOrProp, 0, None, &mut matrix, &mut seen, &[]);
    }
    for p in model
        .constraints
        .iter()
        .chain(&model.action_constraints)
        .chain(model.view.iter())
        .chain(model.alias.iter())
    {
        walk_vars(p.e, VarWalkCtx::ConstraintOrView, 0, None, &mut matrix, &mut seen, &[]);
    }
    matrix
}

/// Computes the set of reachable `Def` pointers from all config roots, assumes, and model predicates.
fn compute_used_defs(model: &Model) -> HashSet<usize> {
    let mut used: HashSet<usize> = HashSet::new();
    let mut stack: Vec<&'static Def> = Vec::new();

    let push_def = |d: &'static Def, used: &mut HashSet<usize>, stack: &mut Vec<&'static Def>| {
        let p = d as *const Def as usize;
        if used.insert(p) {
            stack.push(d);
        }
        let r = d.resolved();
        let rp = r as *const Def as usize;
        if used.insert(rp) {
            stack.push(r);
        }
    };

    for root_nm in &model.cfg_roots {
        if let Some(crate::modules::Sym::Def(d)) = model.root.syms.get(name(root_nm)) {
            push_def(d, &mut used, &mut stack);
        }
    }

    fn walk_node_refs(n: N, used: &mut HashSet<usize>, stack: &mut Vec<&'static Def>) {
        match &n.e {
            E::App { args, r, .. } => {
                if let Res::Def(d) = r.get() {
                    let p = d as *const Def as usize;
                    if used.insert(p) {
                        stack.push(d);
                    }
                    let res = d.resolved();
                    let rp = res as *const Def as usize;
                    if used.insert(rp) {
                        stack.push(res);
                    }
                }
                for a in args {
                    walk_node_refs(a, used, stack);
                }
            }
            E::Let { defs, body } => {
                for ld in *defs {
                    match ld {
                        LetDef::Def(d) => walk_node_refs(&d.body, used, stack),
                        LetDef::Inst(inst) => {
                            for (_, e) in &inst.substs {
                                walk_node_refs(e, used, stack);
                            }
                            if let Some(ds) = inst.inst_defs.get() {
                                for d in ds {
                                    let p = *d as *const Def as usize;
                                    if used.insert(p) {
                                        stack.push(d);
                                    }
                                }
                            }
                        }
                    }
                }
                walk_node_refs(body, used, stack);
            }
            _ => {
                for_children(n, &mut |c| walk_node_refs(c, used, stack));
            }
        }
    }

    for a in &model.root.assumes {
        if !a.axiom {
            walk_node_refs(a.e, &mut used, &mut stack);
        }
    }
    for p in model
        .inits
        .iter()
        .chain(&model.invariants)
        .chain(&model.implied_inits)
        .chain(&model.implied_actions)
        .chain(&model.constraints)
        .chain(&model.action_constraints)
        .chain(&model.fairness)
        .chain(&model.live_props)
        .chain(model.view.iter())
        .chain(model.alias.iter())
    {
        walk_node_refs(p.e, &mut used, &mut stack);
    }
    for pc in &model.postconditions {
        walk_node_refs(pc.pred.e, &mut used, &mut stack);
    }
    for a in &model.actions {
        walk_node_refs(a.e, &mut used, &mut stack);
    }

    while let Some(d) = stack.pop() {
        if let Some(inst) = &d.inst {
            for s in inst.substs.iter() {
                walk_node_refs(s.e, &mut used, &mut stack);
            }
            let op = inst.orig as *const Def as usize;
            if used.insert(op) {
                stack.push(inst.orig);
            }
        }
        if let Some(b) = d.body.get() {
            walk_node_refs(b, &mut used, &mut stack);
        }
    }

    used
}

/// Flattens top-level `K::And` conjuncts of an invariant expression (expanding zero-arg user defs).
fn flatten_inv_conjuncts(n: N, out: &mut Vec<N>, depth: u32) {
    if depth > 32 {
        out.push(n);
        return;
    }
    match &n.e {
        E::Op(K::And, items) => {
            for x in items {
                flatten_inv_conjuncts(x, out, depth + 1);
            }
        }
        E::App { args, r, .. } if args.is_empty() => {
            if let Res::Def(rd) = r.get() {
                let d = rd.resolved();
                if d.builtin.get().is_none() {
                    if let Some(b) = d.body.get() {
                        flatten_inv_conjuncts(b, out, depth + 1);
                        return;
                    }
                }
            }
            out.push(n);
        }
        _ => out.push(n),
    }
}

/// Canonical structural signature of an AST expression for duplicate conjunct detection.
fn ast_sig(n: N, o: &mut String) {
    match &n.e {
        E::Num(v) => o.push_str(&format!("N({})", v)),
        E::Str(s, _) => o.push_str(&format!("S({:?})", s.as_ref())),
        E::Bool(b) => o.push_str(if *b { "B(1)" } else { "B(0)" }),
        E::At => o.push('@'),
        E::StepRef => o.push_str("SR"),
        E::AssumeProve => o.push_str("AP"),
        E::App { name, args, r, .. } => {
            match r.get() {
                Res::Decl(d) => o.push_str(&format!("D({:p}", d as *const crate::modules::Decl)),
                Res::Def(d) => o.push_str(&format!("F({:p}", d.resolved())),
                Res::Local => o.push_str(&format!("L({}", name)),
                Res::None => o.push_str(&format!("U({}", name)),
            }
            for a in args {
                o.push(',');
                ast_sig(a, o);
            }
            o.push(')');
        }
        E::Op(k, args) => {
            o.push_str(&format!("O({:?}", k));
            for a in args {
                o.push(',');
                ast_sig(a, o);
            }
            o.push(')');
        }
        E::Case { arms, other } => {
            o.push_str("CASE(");
            for (c, e) in arms {
                ast_sig(c, o);
                o.push_str("->");
                ast_sig(e, o);
                o.push(';');
            }
            if let Some(ot) = other {
                o.push_str("OTHER->");
                ast_sig(ot, o);
            }
            o.push(')');
        }
        E::Let { defs, body } => {
            o.push_str("LET(");
            for ld in *defs {
                if let LetDef::Def(d) = ld {
                    o.push_str(&format!("{}=", d.name));
                    ast_sig(&d.body, o);
                    o.push(';');
                }
            }
            ast_sig(body, o);
            o.push(')');
        }
        E::Quant { forall, bounds, body } => {
            o.push_str(if *forall { "FA(" } else { "EX(" });
            for b in bounds {
                if let Some(ns) = &b.names {
                    for x in ns {
                        o.push_str(&x.to_string());
                        o.push(',');
                    }
                }
                if let Some(tp) = &b.tuple {
                    o.push_str("<<");
                    for x in tp {
                        o.push_str(&x.to_string());
                        o.push(',');
                    }
                    o.push_str(">>");
                }
                if let Some(s) = &b.set {
                    o.push_str("IN:");
                    ast_sig(s, o);
                }
                o.push(';');
            }
            ast_sig(body, o);
            o.push(')');
        }
        E::Choose { bound, body } => {
            o.push_str("CH(");
            if let Some(s) = &bound.set {
                ast_sig(s, o);
            }
            o.push(':');
            ast_sig(body, o);
            o.push(')');
        }
        E::SetFilter { bound, pred } => {
            o.push_str("SF(");
            if let Some(s) = &bound.set {
                ast_sig(s, o);
            }
            o.push(':');
            ast_sig(pred, o);
            o.push(')');
        }
        E::SetMap { e, bounds } => {
            o.push_str("SM(");
            ast_sig(e, o);
            for b in bounds {
                if let Some(s) = &b.set {
                    o.push(',');
                    ast_sig(s, o);
                }
            }
            o.push(')');
        }
        E::FnDef { bounds, body, .. } => {
            o.push_str("FN(");
            for b in bounds {
                if let Some(s) = &b.set {
                    ast_sig(s, o);
                    o.push(',');
                }
            }
            ast_sig(body, o);
            o.push(')');
        }
        E::Rec(fs, _) => {
            o.push_str("REC(");
            for (k, v) in fs {
                o.push_str(&str_of(*k));
                o.push(':');
                ast_sig(v, o);
                o.push(',');
            }
            o.push(')');
        }
        E::RecSet(fs) => {
            o.push_str("RSET(");
            for (k, v) in fs {
                o.push_str(&str_of(*k));
                o.push(':');
                ast_sig(v, o);
                o.push(',');
            }
            o.push(')');
        }
        E::Except { base, updates } => {
            o.push_str("EXC(");
            ast_sig(base, o);
            for (path, val) in updates {
                o.push(';');
                for p in path {
                    ast_sig(p, o);
                    o.push('.');
                }
                o.push('=');
                ast_sig(val, o);
            }
            o.push(')');
        }
        E::FnApp { f, args } => {
            o.push_str("FAPP(");
            ast_sig(f, o);
            for a in args {
                o.push(',');
                ast_sig(a, o);
            }
            o.push(')');
        }
        E::Dot { e, field } => {
            o.push_str("DOT(");
            ast_sig(e, o);
            o.push('.');
            o.push_str(&str_of(*field));
            o.push(')');
        }
        E::Lambda { body, .. } => {
            o.push_str("LAM(");
            ast_sig(body, o);
            o.push(')');
        }
        E::TQuant { body, .. } => {
            o.push_str("TQ(");
            ast_sig(body, o);
            o.push(')');
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Findings & Report
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct Finding {
    pub id: String,
    pub kind: String,
    pub original_kind: Option<String>,
    pub category: String,
    pub severity: String,
    pub confidence: String,
    pub caveats: Vec<String>,
    pub module: String,
    pub loc: Loc,
    pub head_loc: Loc,
    pub owner: String,
    pub probe_id: Option<usize>,
    pub probe_anchor: Option<String>,
    pub probe_kind: Option<String>,
    pub message: String,
    pub counters: Option<(u64, u64, u64, u64)>,
    pub is_static: bool,
}

impl Finding {
    /// Returns true if this finding has zero caveats (strictly excludes bounded_model and all other caveats).
    pub fn is_non_caveated(&self) -> bool {
        self.kind != "unexercised_in_partial_run" && self.caveats.is_empty()
    }

    /// Returns true if this finding is actionable under `-analyze-strict` (no disqualifying caveats).
    pub fn is_strict_actionable(&self) -> bool {
        if self.kind == "unexercised_in_partial_run" || self.kind == "init_parameter_variable" {
            return false;
        }
        !self.caveats.iter().any(|c| {
            matches!(
                c.as_str(),
                "symmetry_reduction"
                    | "view_lossy"
                    | "constraint_truncated"
                    | "pcal_generated"
                    | "partial_run"
                    | "simulated"
                    | "non_distinct_configs"
            )
        })
    }

    pub fn to_json(&self) -> Json {
        let mut fields = vec![
            ("id".into(), Json::Str(self.id.clone())),
            ("kind".into(), Json::Str(self.kind.clone())),
            ("category".into(), Json::Str(self.category.clone())),
            ("severity".into(), Json::Str(self.severity.clone())),
            ("confidence".into(), Json::Str(self.confidence.clone())),
            ("static".into(), Json::Bool(self.is_static)),
            (
                "caveats".into(),
                Json::Arr(self.caveats.iter().map(|c| Json::Str(c.clone())).collect()),
            ),
            ("module".into(), Json::Str(self.module.clone())),
            ("loc".into(), loc_json(&self.loc)),
            ("headLoc".into(), loc_json(&self.head_loc)),
            ("owner".into(), Json::Str(self.owner.clone())),
            ("message".into(), Json::Str(self.message.clone())),
        ];
        if let Some(orig) = &self.original_kind {
            fields.push(("originalKind".into(), Json::Str(orig.clone())));
        }
        if let Some(pid) = self.probe_id {
            fields.push(("probeId".into(), Json::Int(pid as i64)));
        }
        if let Some(anchor) = &self.probe_anchor {
            fields.push(("probeAnchor".into(), Json::Str(anchor.clone())));
        }
        if let Some(pk) = &self.probe_kind {
            fields.push(("probeKind".into(), Json::Str(pk.clone())));
        }
        if let Some((reached, taken, not_taken, yielded)) = self.counters {
            fields.push((
                "counters".into(),
                Json::Obj(vec![
                    ("reached".into(), Json::Int(reached as i64)),
                    ("taken".into(), Json::Int(taken as i64)),
                    ("notTaken".into(), Json::Int(not_taken as i64)),
                    ("yielded".into(), Json::Int(yielded as i64)),
                ]),
            ));
        }
        Json::Obj(fields)
    }
}

pub struct VarReport {
    pub name: String,
    pub read_in_next: bool,
    pub read_in_invariants: bool,
    pub mutated_in_next: bool,
    pub unchanged_in_next: bool,
    pub mutations: u64,
    pub distinct_values: usize,
    pub distinct_overflow: bool,
    pub dynamically_constant: bool,
    pub sample_value: Option<String>,
}

pub struct AnalysisReport {
    pub mode: AnalyzeMode,
    pub exhaustive: bool,
    pub status: String,
    pub caveats: Vec<String>,
    pub findings: Vec<Finding>,
    pub probes: Vec<Json>,
    pub variables: Vec<VarReport>,
    pub constraint_pruned_states: u64,
    pub action_constraint_pruned_steps: u64,
    pub total_probes: usize,
    pub covered_probes: usize,
}

impl AnalysisReport {
    pub fn has_strict_findings(&self) -> bool {
        self.findings.iter().any(|f| f.is_strict_actionable())
    }

    pub fn to_json(&self) -> Json {
        let count_kind = |k: &str| self.findings.iter().filter(|f| f.kind == k).count() as i64;
        let non_caveated = self.findings.iter().filter(|f| f.is_non_caveated()).count() as i64;
        let strict_eligible = self.findings.iter().filter(|f| f.is_strict_actionable()).count() as i64;
        let summary = Json::Obj(vec![
            ("totalFindings".into(), Json::Int(self.findings.len() as i64)),
            ("nonCaveatedFindings".into(), Json::Int(non_caveated)),
            ("strictEligibleFindings".into(), Json::Int(strict_eligible)),
            ("probes".into(), Json::Int(self.total_probes as i64)),
            ("coveredProbes".into(), Json::Int(self.covered_probes as i64)),
            ("deadActions".into(), Json::Int(count_kind("dead_action"))),
            ("deadBranches".into(), Json::Int(count_kind("dead_branch"))),
            ("shadowedCaseArms".into(), Json::Int(count_kind("shadowed_case_arm"))),
            ("alwaysTrueGuards".into(), Json::Int(count_kind("always_true_guard"))),
            ("fruitlessBranches".into(), Json::Int(count_kind("fruitless_branch"))),
            (
                "vacuousInvariants".into(),
                Json::Int(
                    count_kind("vacuous_implication_invariant")
                        + count_kind("vacuous_forall_invariant")
                        + count_kind("constant_invariant")
                        + count_kind("duplicate_invariant_conjunct"),
                ),
            ),
            (
                "variableFindings".into(),
                Json::Int(
                    count_kind("dead_variable_unread")
                        + count_kind("ghost_only_variable")
                        + count_kind("static_constant_variable")
                        + count_kind("init_parameter_variable")
                        + count_kind("dynamically_constant_variable")
                        + count_kind("init_only_variable"),
                ),
            ),
            ("unusedDefinitions".into(), Json::Int(count_kind("unused_definition"))),
            (
                "unexercisedInPartialRun".into(),
                Json::Int(count_kind("unexercised_in_partial_run")),
            ),
            (
                "constraintPrunedStates".into(),
                Json::Int(self.constraint_pruned_states as i64),
            ),
            (
                "actionConstraintPrunedSteps".into(),
                Json::Int(self.action_constraint_pruned_steps as i64),
            ),
        ]);

        let vars_json: Vec<Json> = self
            .variables
            .iter()
            .map(|v| {
                let mut fields = vec![
                    ("name".into(), Json::Str(v.name.clone())),
                    ("readInNext".into(), Json::Bool(v.read_in_next)),
                    ("readInInvariants".into(), Json::Bool(v.read_in_invariants)),
                    ("mutatedInNext".into(), Json::Bool(v.mutated_in_next)),
                    ("unchangedInNext".into(), Json::Bool(v.unchanged_in_next)),
                    ("mutations".into(), Json::Int(v.mutations as i64)),
                    ("distinctValues".into(), Json::Int(v.distinct_values as i64)),
                    ("distinctOverflow".into(), Json::Bool(v.distinct_overflow)),
                    ("dynamicallyConstant".into(), Json::Bool(v.dynamically_constant)),
                ];
                if let Some(sv) = &v.sample_value {
                    fields.push(("constantValue".into(), Json::Str(sv.clone())));
                }
                Json::Obj(fields)
            })
            .collect();

        Json::Obj(vec![
            ("schemaVersion".into(), Json::Int(1)),
            ("mode".into(), Json::Str(self.mode.as_str().to_string())),
            ("exhaustive".into(), Json::Bool(self.exhaustive)),
            ("status".into(), Json::Str(self.status.clone())),
            (
                "caveats".into(),
                Json::Arr(self.caveats.iter().map(|c| Json::Str(c.clone())).collect()),
            ),
            ("summary".into(), summary),
            (
                "findings".into(),
                Json::Arr(self.findings.iter().map(|f| f.to_json()).collect()),
            ),
            ("probes".into(), Json::Arr(self.probes.clone())),
            ("variables".into(), Json::Arr(vars_json)),
        ])
    }

    pub fn to_text(&self) -> String {
        let mut out = String::new();
        out.push_str(&format!(
            "\nAnalysis ({}, exhaustive={}, probes={}/{} covered, findings={}):\n",
            self.mode.as_str(),
            self.exhaustive,
            self.covered_probes,
            self.total_probes,
            self.findings.len()
        ));
        if !self.caveats.is_empty() {
            out.push_str(&format!("  caveats: {}\n", self.caveats.join(", ")));
        }
        if self.constraint_pruned_states > 0 || self.action_constraint_pruned_steps > 0 {
            out.push_str(&format!(
                "  pruned: {} state(s) by CONSTRAINT, {} step(s) by ACTION_CONSTRAINT\n",
                self.constraint_pruned_states, self.action_constraint_pruned_steps
            ));
        }
        if self.findings.is_empty() {
            out.push_str("  no findings.\n");
            return out;
        }
        for f in &self.findings {
            let cav = if f.caveats.is_empty() {
                String::new()
            } else {
                format!(" [{}]", f.caveats.join(", "))
            };
            out.push_str(&format!(
                "  [{}] {} ({}, {}): {} ({}){}\n",
                f.severity,
                f.kind,
                f.owner,
                f.confidence,
                f.message,
                loc_str(&f.loc, &f.module),
                cav
            ));
        }
        out
    }
}

fn loc_json(l: &Loc) -> Json {
    Json::Arr(vec![
        Json::Int(l[0] as i64),
        Json::Int(l[1] as i64),
        Json::Int(l[2] as i64),
        Json::Int(l[3] as i64),
    ])
}

fn finding_id(kind: &str, module: &str, loc: &Loc, suffix: &str) -> String {
    if suffix.is_empty() {
        format!("{}:{}:{}:{}-{}:{}", kind, module, loc[0], loc[1], loc[2], loc[3])
    } else {
        format!("{}:{}:{}:{}-{}:{}:{}", kind, module, loc[0], loc[1], loc[2], loc[3], suffix)
    }
}

/// Builds the complete static + dynamic analysis report after a model check or simulation run.
pub fn build_report(
    model: &Model,
    res: &CheckResult,
    checker: Option<&Checker>,
    table: Option<&ProbeTable>,
    cfg: &AnalyzeConfig,
    simulated: bool,
) -> AnalysisReport {
    let truncated = model.ev.stats.stop_requested.get()
        || res.queue > 0
        || checker.is_some_and(|c| c.head < c.states.len());
    let exhaustive = res.status == "ok" && !simulated && !truncated;
    let has_pcal = is_pcal_model(model);

    let tracker = checker.and_then(|c| c.analyze_tracker.as_ref());
    let constraint_pruned_states = tracker.map_or(0, |t| t.constraint_pruned_states);
    let action_constraint_pruned_steps = tracker.map_or(0, |t| t.action_constraint_pruned_steps);

    // Base caveats for dynamic findings
    let mut base_caveats: Vec<String> = Vec::new();
    if cfg.mode.needs_dynamic() {
        base_caveats.push("bounded_model".to_string());
    }
    if model.symmetry.is_some() {
        base_caveats.push("symmetry_reduction".to_string());
    }
    if model.view.is_some() {
        base_caveats.push("view_lossy".to_string());
    }
    if constraint_pruned_states > 0 || action_constraint_pruned_steps > 0 {
        base_caveats.push("constraint_truncated".to_string());
    }
    if simulated {
        base_caveats.push("simulated".to_string());
    }
    if !exhaustive {
        base_caveats.push("partial_run".to_string());
    }

    let make_dyn_caveats = |pcal: bool| -> Vec<String> {
        let mut c = base_caveats.clone();
        if pcal && !c.iter().any(|x| x == "pcal_generated") {
            c.push("pcal_generated".to_string());
        }
        c
    };

    let mut findings: Vec<Finding> = Vec::new();
    let mut var_static_findings: Vec<Finding> = Vec::new();

    // Helper to push a dynamic finding, enforcing the contrarian partial-run downgrade rule.
    let mut push_dynamic = |raw_kind: &str,
                            category: &str,
                            severity: &str,
                            info_module: String,
                            loc: Loc,
                            head_loc: Loc,
                            owner: String,
                            probe_id: Option<usize>,
                            probe_anchor: Option<String>,
                            probe_kind: Option<String>,
                            message: String,
                            counters: Option<(u64, u64, u64, u64)>,
                            pcal: bool,
                            suffix: &str| {
        if !cfg.mode.allows_category(category, false) {
            return;
        }
        let caveats = make_dyn_caveats(pcal);
        if cfg.ignore_pcal && caveats.iter().any(|c| c == "pcal_generated") {
            return;
        }
        let (kind, original_kind, confidence, sev, msg) = if !exhaustive {
            (
                "unexercised_in_partial_run".to_string(),
                Some(raw_kind.to_string()),
                "partial".to_string(),
                "info".to_string(),
                format!("{} (run was not exhaustive; status={})", message, res.status),
            )
        } else {
            (
                raw_kind.to_string(),
                None,
                "bounded".to_string(),
                severity.to_string(),
                message,
            )
        };
        let id = finding_id(&kind, &info_module, &loc, suffix);
        findings.push(Finding {
            id,
            kind,
            original_kind,
            category: category.to_string(),
            severity: sev,
            confidence,
            caveats,
            module: info_module,
            loc,
            head_loc,
            owner,
            probe_id,
            probe_anchor,
            probe_kind,
            message: msg,
            counters,
            is_static: false,
        });
    };

    // -----------------------------------------------------------------
    // 1. Dynamic probe findings (Actions, Branches, Guards, Invariants)
    // -----------------------------------------------------------------
    let mut total_probes = 0usize;
    let mut covered_probes = 0usize;
    let mut probes_json = Vec::new();

    if let Some(tbl) = table {
        total_probes = tbl.infos.len();
        probes_json = tbl.probes_json();

        // Track which action probes are dead so we avoid redundant sub-branch noise inside dead actions.
        let mut dead_action_ids: HashSet<usize> = HashSet::new();
        for (info, cell) in tbl.infos.iter().zip(&tbl.cells) {
            if matches!(info.kind, ProbeKind::Action) && cell.yielded.get() == 0 {
                dead_action_ids.insert(info.id);
            }
        }

        for (info, cell) in tbl.infos.iter().zip(&tbl.cells) {
            let reached = cell.reached.get();
            let taken = cell.taken.get();
            let not_taken = cell.not_taken.get();
            let yielded = cell.yielded.get();
            let action_taken = cell.action_taken.get();
            let cond_true = cell.cond_true.get();
            let empty_dom = cell.empty_domain.get();
            let nonempty_dom = cell.nonempty_domain.get();
            let counters = Some((reached, taken, not_taken, yielded));

            let is_covered = match info.kind {
                ProbeKind::Action => yielded > 0,
                ProbeKind::QuantDomain { .. } => nonempty_dom > 0,
                _ => taken > 0,
            };
            if is_covered {
                covered_probes += 1;
            }

            // Skip sub-probes belonging to an already-dead action if never reached.
            if !matches!(info.kind, ProbeKind::Action) {
                if let Some(parent_id) = tbl.probe_parent_action[info.id] {
                    if dead_action_ids.contains(&parent_id) && reached == 0 {
                        continue;
                    }
                }
            }

            let pk_tag = info.kind.tag();
            match info.kind {
                ProbeKind::Action => {
                    if yielded == 0 {
                        push_dynamic(
                            "dead_action",
                            "branches",
                            "warning",
                            info.module.clone(),
                            info.loc,
                            info.head_loc,
                            info.owner.clone(),
                            Some(info.id),
                            Some(info.anchor.clone()),
                            Some(pk_tag),
                            format!("Action {} never produced a successor (tried {} time(s))", info.owner, reached),
                            counters,
                            info.pcal_generated,
                            &info.owner,
                        );
                    }
                }
                ProbeKind::OrBranch => {
                    if reached > 0 && taken == 0 {
                        push_dynamic(
                            "dead_branch",
                            "branches",
                            "warning",
                            info.module.clone(),
                            info.loc,
                            info.head_loc,
                            info.owner.clone(),
                            Some(info.id),
                            Some(info.anchor.clone()),
                            Some(pk_tag),
                            format!("Disjunct branch in {} was never taken (reached {} time(s))", info.owner, reached),
                            counters,
                            info.pcal_generated,
                            "or",
                        );
                    } else if action_taken > 0 && yielded == 0 {
                        push_dynamic(
                            "fruitless_branch",
                            "branches",
                            "warning",
                            info.module.clone(),
                            info.loc,
                            info.head_loc,
                            info.owner.clone(),
                            Some(info.id),
                            Some(info.anchor.clone()),
                            Some(pk_tag),
                            format!(
                                "Disjunct branch in {} was taken {} time(s) but produced 0 complete successors",
                                info.owner, action_taken
                            ),
                            counters,
                            info.pcal_generated,
                            "or_fruitless",
                        );
                    }
                }
                ProbeKind::IfBranch { is_then } => {
                    let which = if is_then { "THEN" } else { "ELSE" };
                    let suf = if is_then { "if_then" } else { "if_else" };
                    if reached > 0 && taken == 0 {
                        push_dynamic(
                            "dead_branch",
                            "branches",
                            "warning",
                            info.module.clone(),
                            info.loc,
                            info.head_loc,
                            info.owner.clone(),
                            Some(info.id),
                            Some(info.anchor.clone()),
                            Some(pk_tag),
                            format!("IF {} branch in {} was never taken (reached {} time(s))", which, info.owner, reached),
                            counters,
                            info.pcal_generated,
                            suf,
                        );
                    } else if action_taken > 0 && yielded == 0 {
                        push_dynamic(
                            "fruitless_branch",
                            "branches",
                            "warning",
                            info.module.clone(),
                            info.loc,
                            info.head_loc,
                            info.owner.clone(),
                            Some(info.id),
                            Some(info.anchor.clone()),
                            Some(pk_tag),
                            format!(
                                "IF {} branch in {} was taken {} time(s) but produced 0 complete successors",
                                which, info.owner, action_taken
                            ),
                            counters,
                            info.pcal_generated,
                            &format!("{}_fruitless", suf),
                        );
                    }
                }
                ProbeKind::CaseArm { idx } => {
                    let suf = format!("case_arm_{}", idx);
                    if cond_true > 0 && taken == 0 {
                        push_dynamic(
                            "shadowed_case_arm",
                            "branches",
                            "warning",
                            info.module.clone(),
                            info.loc,
                            info.head_loc,
                            info.owner.clone(),
                            Some(info.id),
                            Some(info.anchor.clone()),
                            Some(pk_tag),
                            format!(
                                "CASE arm {} in {} had its condition true {} time(s) but was always shadowed by an earlier arm",
                                idx, info.owner, cond_true
                            ),
                            counters,
                            info.pcal_generated,
                            &suf,
                        );
                    } else if reached > 0 && taken == 0 {
                        push_dynamic(
                            "dead_branch",
                            "branches",
                            "warning",
                            info.module.clone(),
                            info.loc,
                            info.head_loc,
                            info.owner.clone(),
                            Some(info.id),
                            Some(info.anchor.clone()),
                            Some(pk_tag),
                            format!("CASE arm {} in {} was never taken (reached {} time(s))", idx, info.owner, reached),
                            counters,
                            info.pcal_generated,
                            &suf,
                        );
                    } else if action_taken > 0 && yielded == 0 {
                        push_dynamic(
                            "fruitless_branch",
                            "branches",
                            "warning",
                            info.module.clone(),
                            info.loc,
                            info.head_loc,
                            info.owner.clone(),
                            Some(info.id),
                            Some(info.anchor.clone()),
                            Some(pk_tag),
                            format!(
                                "CASE arm {} in {} was taken {} time(s) but produced 0 complete successors",
                                idx, info.owner, action_taken
                            ),
                            counters,
                            info.pcal_generated,
                            &format!("{}_fruitless", suf),
                        );
                    }
                }
                ProbeKind::CaseOther => {
                    if reached > 0 && taken == 0 {
                        push_dynamic(
                            "dead_branch",
                            "branches",
                            "warning",
                            info.module.clone(),
                            info.loc,
                            info.head_loc,
                            info.owner.clone(),
                            Some(info.id),
                            Some(info.anchor.clone()),
                            Some(pk_tag),
                            format!("CASE OTHER branch in {} was never taken (reached {} time(s))", info.owner, reached),
                            counters,
                            info.pcal_generated,
                            "case_other",
                        );
                    } else if action_taken > 0 && yielded == 0 {
                        push_dynamic(
                            "fruitless_branch",
                            "branches",
                            "warning",
                            info.module.clone(),
                            info.loc,
                            info.head_loc,
                            info.owner.clone(),
                            Some(info.id),
                            Some(info.anchor.clone()),
                            Some(pk_tag),
                            format!(
                                "CASE OTHER branch in {} was taken {} time(s) but produced 0 complete successors",
                                info.owner, action_taken
                            ),
                            counters,
                            info.pcal_generated,
                            "case_other_fruitless",
                        );
                    }
                }
                ProbeKind::Guard => {
                    if reached > 0 && taken > 0 && not_taken == 0 {
                        push_dynamic(
                            "always_true_guard",
                            "guards",
                            "info",
                            info.module.clone(),
                            info.loc,
                            info.head_loc,
                            info.owner.clone(),
                            Some(info.id),
                            Some(info.anchor.clone()),
                            Some(pk_tag),
                            format!(
                                "Guard conjunct in {} evaluated to TRUE all {} time(s) reached",
                                info.owner, reached
                            ),
                            counters,
                            info.pcal_generated,
                            "guard",
                        );
                    }
                }
                ProbeKind::Implication => {
                    if info.in_invariant && reached > 0 && taken == 0 {
                        push_dynamic(
                            "vacuous_implication_invariant",
                            "invariants",
                            "warning",
                            info.module.clone(),
                            info.loc,
                            info.head_loc,
                            info.owner.clone(),
                            Some(info.id),
                            Some(info.anchor.clone()),
                            Some(pk_tag),
                            format!(
                                "Implication antecedent in invariant {} was never TRUE across {} evaluation(s)",
                                info.owner, reached
                            ),
                            counters,
                            info.pcal_generated,
                            "imp",
                        );
                    }
                }
                ProbeKind::QuantDomain { forall } => {
                    if info.in_invariant && forall && reached > 0 && nonempty_dom == 0 {
                        push_dynamic(
                            "vacuous_forall_invariant",
                            "invariants",
                            "warning",
                            info.module.clone(),
                            info.loc,
                            info.head_loc,
                            info.owner.clone(),
                            Some(info.id),
                            Some(info.anchor.clone()),
                            Some(pk_tag),
                            format!(
                                "Universal quantifier in invariant {} ranged over an empty domain all {} time(s)",
                                info.owner, empty_dom
                            ),
                            counters,
                            info.pcal_generated,
                            "forall",
                        );
                    } else if !forall && reached > 0 && nonempty_dom == 0 {
                        push_dynamic(
                            "empty_quantifier_domain",
                            if info.in_invariant { "invariants" } else { "branches" },
                            "warning",
                            info.module.clone(),
                            info.loc,
                            info.head_loc,
                            info.owner.clone(),
                            Some(info.id),
                            Some(info.anchor.clone()),
                            Some(pk_tag),
                            format!(
                                "Existential quantifier in {} ranged over an empty domain all {} time(s)",
                                info.owner, empty_dom
                            ),
                            counters,
                            info.pcal_generated,
                            "exists",
                        );
                    }
                }
            }
        }
    }

    // -----------------------------------------------------------------
    // 2. Static + Dynamic Variable Read/Write Liveness
    // -----------------------------------------------------------------
    let var_matrix = compute_var_matrix(model);
    let mut variables: Vec<VarReport> = Vec::with_capacity(model.vars.len());
    let states_observed = tracker.map_or(0, |t| t.states_observed);
    let steps_observed = tracker.map_or(0, |t| t.steps_observed);

    for (i, decl) in model.vars.iter().enumerate() {
        let vname = decl.name.to_string();
        let vm = &var_matrix[i];
        let vmod = decl.module.to_string();
        let vloc = [0, 0, 0, 0];
        let pcal_var = has_pcal && vname == "pc";

        let mutations = tracker.map_or(0, |t| t.var_mutations[i]);
        let distinct_values = tracker.map_or(0, |t| t.var_distinct_sample[i].len());
        let distinct_overflow = tracker.map_or(false, |t| t.var_distinct_overflow[i]);
        let varied = tracker.map_or(true, |t| t.var_varied[i]);
        let sample_value = tracker.and_then(|t| t.var_first[i].as_ref().map(fmt));
        let dynamically_constant = states_observed > 0 && !varied && sample_value.is_some();
        let mutated_in_next = vm.mutated_in_next || mutations > 0;

        variables.push(VarReport {
            name: vname.clone(),
            read_in_next: vm.read_in_next_other || vm.read_in_next_self,
            read_in_invariants: vm.read_in_invariants,
            mutated_in_next,
            unchanged_in_next: vm.unchanged_in_next,
            mutations,
            distinct_values,
            distinct_overflow,
            dynamically_constant,
            sample_value: if dynamically_constant { sample_value.clone() } else { None },
        });

        let unread_everywhere = !vm.read_in_next_other
            && !vm.read_in_init_other
            && !vm.read_in_invariants
            && !vm.read_in_constraints_or_view;
        let ghost_only = !unread_everywhere
            && !vm.read_in_next_other
            && !vm.read_in_init_other
            && !vm.read_in_constraints_or_view
            && vm.read_in_invariants;
        let static_constant = !mutated_in_next;

        if cfg.mode.allows_category("vars", true) {
            let static_caveats = if pcal_var { vec!["pcal_generated".to_string()] } else { vec![] };
            if !(cfg.ignore_pcal && pcal_var) {
                if unread_everywhere {
                    var_static_findings.push(Finding {
                        id: finding_id("dead_variable_unread", &vmod, &vloc, &vname),
                        kind: "dead_variable_unread".to_string(),
                        original_kind: None,
                        category: "vars".to_string(),
                        severity: "warning".to_string(),
                        confidence: "exact".to_string(),
                        caveats: static_caveats.clone(),
                        module: vmod.clone(),
                        loc: vloc,
                        head_loc: vloc,
                        owner: vname.clone(),
                        probe_id: None,
                        probe_anchor: None,
                        probe_kind: None,
                        message: format!(
                            "Variable '{}' is never read in Next guards, other variable updates, invariants, properties, or constraints",
                            vname
                        ),
                        counters: None,
                        is_static: true,
                    });
                } else if ghost_only && mutated_in_next {
                    var_static_findings.push(Finding {
                        id: finding_id("ghost_only_variable", &vmod, &vloc, &vname),
                        kind: "ghost_only_variable".to_string(),
                        original_kind: None,
                        category: "vars".to_string(),
                        severity: "info".to_string(),
                        confidence: "exact".to_string(),
                        caveats: static_caveats.clone(),
                        module: vmod.clone(),
                        loc: vloc,
                        head_loc: vloc,
                        owner: vname.clone(),
                        probe_id: None,
                        probe_anchor: None,
                        probe_kind: None,
                        message: format!(
                            "Variable '{}' is only read in invariants/properties (never influences Next transitions)",
                            vname
                        ),
                        counters: None,
                        is_static: true,
                    });
                }
                if static_constant {
                    let is_init_param =
                        mutations == 0 && states_observed > 0 && (distinct_values > 1 || distinct_overflow);
                    if is_init_param {
                        let count_label = if distinct_overflow {
                            format!(">{}", MAX_DISTINCT_SAMPLE)
                        } else {
                            distinct_values.to_string()
                        };
                        var_static_findings.push(Finding {
                            id: finding_id("init_parameter_variable", &vmod, &vloc, &vname),
                            kind: "init_parameter_variable".to_string(),
                            original_kind: None,
                            category: "vars".to_string(),
                            severity: "info".to_string(),
                            confidence: "exact".to_string(),
                            caveats: static_caveats,
                            module: vmod.clone(),
                            loc: vloc,
                            head_loc: vloc,
                            owner: vname.clone(),
                            probe_id: None,
                            probe_anchor: None,
                            probe_kind: None,
                            message: format!(
                                "Variable '{}' takes {} distinct value(s) across Init and is never mutated in Next (input parameter)",
                                vname, count_label
                            ),
                            counters: None,
                            is_static: true,
                        });
                    } else {
                        var_static_findings.push(Finding {
                            id: finding_id("static_constant_variable", &vmod, &vloc, &vname),
                            kind: "static_constant_variable".to_string(),
                            original_kind: None,
                            category: "vars".to_string(),
                            severity: "info".to_string(),
                            confidence: "exact".to_string(),
                            caveats: static_caveats,
                            module: vmod.clone(),
                            loc: vloc,
                            head_loc: vloc,
                            owner: vname.clone(),
                            probe_id: None,
                            probe_anchor: None,
                            probe_kind: None,
                            message: format!(
                                "Variable '{}' is never mutated in any Next action (only UNCHANGED or self-copy)",
                                vname
                            ),
                            counters: None,
                            is_static: true,
                        });
                    }
                }
            }
        }

        // Dynamic variable liveness findings (only when dynamic tracking ran).
        if cfg.mode.needs_dynamic() && states_observed > 0 {
            if dynamically_constant && !static_constant {
                let sv = sample_value.as_deref().unwrap_or("?");
                push_dynamic(
                    "dynamically_constant_variable",
                    "vars",
                    "warning",
                    vmod.clone(),
                    vloc,
                    vloc,
                    vname.clone(),
                    None,
                    None,
                    None,
                    format!(
                        "Variable '{}' took only 1 distinct value ({}) across all {} reachable states",
                        vname, sv, states_observed
                    ),
                    None,
                    pcal_var,
                    &vname,
                );
            } else if steps_observed > 0 && mutations == 0 && !static_constant {
                push_dynamic(
                    "init_only_variable",
                    "vars",
                    "info",
                    vmod.clone(),
                    vloc,
                    vloc,
                    vname.clone(),
                    None,
                    None,
                    None,
                    format!(
                        "Variable '{}' had 0 mutations across {} transition(s) (value fixed after Init)",
                        vname, steps_observed
                    ),
                    None,
                    pcal_var,
                    &vname,
                );
            }
        }
    }
    drop(push_dynamic);
    findings.extend(var_static_findings);

    // -----------------------------------------------------------------
    // 3. Static: Unused Root-Module Definitions
    // -----------------------------------------------------------------
    if cfg.mode.allows_category("static", true) {
        let used_defs = compute_used_defs(model);
        for d in &model.root.own_defs {
            if d.builtin.get().is_some() || d.inst.is_some() {
                continue;
            }
            let dptr = *d as *const Def as usize;
            if !used_defs.contains(&dptr) {
                let dname = d.name.to_string();
                let pcal_def = has_pcal && is_pcal_def_name(&dname);
                if cfg.ignore_pcal && pcal_def {
                    continue;
                }
                let caveats = if pcal_def { vec!["pcal_generated".to_string()] } else { vec![] };
                let dmod = d.module.to_string();
                findings.push(Finding {
                    id: finding_id("unused_definition", &dmod, &d.loc, &dname),
                    kind: "unused_definition".to_string(),
                    original_kind: None,
                    category: "static".to_string(),
                    severity: "info".to_string(),
                    confidence: "exact".to_string(),
                    caveats,
                    module: dmod,
                    loc: d.loc,
                    head_loc: d.head,
                    owner: dname.clone(),
                    probe_id: None,
                    probe_anchor: None,
                    probe_kind: None,
                    message: format!("Definition '{}' in root module is not reachable from the checked configuration", dname),
                    counters: None,
                    is_static: true,
                });
            }
        }
    }

    // -----------------------------------------------------------------
    // 4. Static: Constant-Level & Duplicate Invariant Conjuncts
    // -----------------------------------------------------------------
    if cfg.mode.allows_category("invariants", true) {
        let mut seen_conjuncts: HashMap<String, (String, Loc, String)> = HashMap::new();
        for inv in &model.invariants {
            let imod = inv.e.module_str().unwrap_or_else(|| model.root_name.clone());
            if expr_level(model.ev, inv.e, &inv.ctx) == 0 {
                findings.push(Finding {
                    id: finding_id("constant_invariant", &imod, &inv.e.loc, &inv.name),
                    kind: "constant_invariant".to_string(),
                    original_kind: None,
                    category: "invariants".to_string(),
                    severity: "warning".to_string(),
                    confidence: "exact".to_string(),
                    caveats: vec![],
                    module: imod.clone(),
                    loc: inv.e.loc,
                    head_loc: inv.e.loc,
                    owner: inv.name.clone(),
                    probe_id: None,
                    probe_anchor: None,
                    probe_kind: None,
                    message: format!(
                        "Invariant '{}' has constant level (reads no state variables)",
                        inv.name
                    ),
                    counters: None,
                    is_static: true,
                });
            }
            let mut conjs = Vec::new();
            flatten_inv_conjuncts(inv.e, &mut conjs, 0);
            for (ci, c) in conjs.iter().enumerate() {
                let cmod = c.module_str().unwrap_or_else(|| imod.clone());
                if conjs.len() > 1 && expr_level(model.ev, c, &inv.ctx) == 0 {
                    findings.push(Finding {
                        id: finding_id("constant_invariant", &cmod, &c.loc, &format!("{}#{}", inv.name, ci)),
                        kind: "constant_invariant".to_string(),
                        original_kind: None,
                        category: "invariants".to_string(),
                        severity: "warning".to_string(),
                        confidence: "exact".to_string(),
                        caveats: vec![],
                        module: cmod.clone(),
                        loc: c.loc,
                        head_loc: c.loc,
                        owner: inv.name.clone(),
                        probe_id: None,
                        probe_anchor: None,
                        probe_kind: None,
                        message: format!(
                            "Conjunct in invariant '{}' has constant level (reads no state variables)",
                            inv.name
                        ),
                        counters: None,
                        is_static: true,
                    });
                }
                let mut sig = String::new();
                ast_sig(c, &mut sig);
                if let Some((prev_inv, prev_loc, prev_mod)) = seen_conjuncts.get(&sig) {
                    findings.push(Finding {
                        id: finding_id("duplicate_invariant_conjunct", &cmod, &c.loc, &inv.name),
                        kind: "duplicate_invariant_conjunct".to_string(),
                        original_kind: None,
                        category: "invariants".to_string(),
                        severity: "info".to_string(),
                        confidence: "exact".to_string(),
                        caveats: vec![],
                        module: cmod,
                        loc: c.loc,
                        head_loc: c.loc,
                        owner: inv.name.clone(),
                        probe_id: None,
                        probe_anchor: None,
                        probe_kind: None,
                        message: format!(
                            "Invariant conjunct in '{}' duplicates an earlier conjunct in '{}' ({})",
                            inv.name,
                            prev_inv,
                            loc_str(prev_loc, prev_mod)
                        ),
                        counters: None,
                        is_static: true,
                    });
                } else {
                    seen_conjuncts.insert(sig, (inv.name.clone(), c.loc, cmod));
                }
            }
        }
    }

    AnalysisReport {
        mode: cfg.mode,
        exhaustive,
        status: res.status.to_string(),
        caveats: base_caveats,
        findings,
        probes: probes_json,
        variables,
        constraint_pruned_states,
        action_constraint_pruned_steps,
        total_probes,
        covered_probes,
    }
}

// ---------------------------------------------------------------------------------------------
// Trace Probe Coverage Replay (`everystate conform -coverage-out FILE`)
// ---------------------------------------------------------------------------------------------

/// Replays a matched conformance witness with `ProbeTable` instrumentation enabled and returns
/// the probe-coverage JSON document consumed by `everystate bridge -trace-cov`.
pub fn trace_coverage_json(model: &Model, trace_path: &str, status: &str, steps: &[BehaviorStep]) -> Json {
    let table = ProbeTable::new(model);
    let ev = model.ev;
    let prev_probes = ev.probes.replace(Some(table.clone()));
    let prev_active = ev.probe_active.replace(true);
    let prev_emitted = ev.probe_emitted.replace(0);
    let nvars = model.vars.len();

    // Evaluate invariants on every state in the witness so invariant probes record trace hits.
    for step in steps {
        ev.set_state(&step.state, None);
        ev.init_mode.set(false);
        ev.prime_depth.set(0);
        ev.call_depth.set(0);
        ev.n_assigned.set(0);
        for inv in &model.invariants {
            let _ = ev.eval_bool(inv.e, &inv.ctx);
        }
    }

    // Replay each matched transition along the witness.
    let mut transition_steps = 0i64;
    for w in steps.windows(2) {
        let from = &w[0].state;
        let to_step = &w[1];
        if to_step.stutter {
            continue;
        }
        let Some(ai) = to_step.action else { continue };
        let Some(a) = model.actions.get(ai) else { continue };
        transition_steps += 1;

        let act_pid = table.action_probe(ai);
        if let Some(pid) = act_pid {
            table.bump_reached(pid);
        }

        let nxt = StateData::blank(nvars);
        ev.set_state(from, Some(&nxt));
        ev.init_mode.set(false);
        ev.prime_depth.set(0);
        ev.call_depth.set(0);
        ev.n_assigned.set(0);

        let before = ev.probe_emitted.get();
        let mut matched = 0u64;
        let _ = ev.enumerate(a.e, &a.ctx, &mut || {
            if !nxt.all_defined(nvars) {
                return Ok(());
            }
            let same = (0..nvars).all(|v| matches!(val_eq(&nxt.get(v), &to_step.state.get(v)), Ok(true)));
            if same {
                matched += 1;
                ev.probe_emitted.set(ev.probe_emitted.get() + 1);
            }
            Ok(())
        });
        let produced = ev.probe_emitted.get() - before;
        if let Some(pid) = act_pid {
            if matched > 0 || produced > 0 {
                table.bump_taken(pid);
                table.bump_yielded(pid, produced.max(matched));
            } else {
                table.bump_not_taken(pid);
            }
        }
    }

    ev.probe_active.set(prev_active);
    ev.probe_emitted.set(prev_emitted);
    *ev.probes.borrow_mut() = prev_probes;

    // Re-evaluate trace ambiguity from the trace file (without mutating probe counters) so
    // ambiguous witnesses are accurately stamped with `ambiguous`, `ambiguousSteps`, `maxCandidates`,
    // and `candidates`.
    let (ambiguous, ambiguous_steps, max_candidates, final_candidates) =
        detect_trace_ambiguity(model, trace_path, status, steps);

    Json::Obj(vec![
        ("schemaVersion".into(), Json::Int(1)),
        ("spec".into(), Json::Str(model.root_name.clone())),
        ("trace".into(), Json::Str(trace_path.to_string())),
        ("status".into(), Json::Str(status.to_string())),
        ("ok".into(), Json::Bool(status == "conforms")),
        ("ambiguous".into(), Json::Bool(ambiguous)),
        ("ambiguousSteps".into(), Json::Int(ambiguous_steps as i64)),
        ("maxCandidates".into(), Json::Int(max_candidates as i64)),
        ("candidates".into(), Json::Int(final_candidates as i64)),
        ("steps".into(), Json::Int(transition_steps)),
        ("probes".into(), Json::Arr(table.probes_json())),
    ])
}

fn detect_trace_ambiguity(
    model: &Model,
    trace_path: &str,
    status: &str,
    steps: &[BehaviorStep],
) -> (bool, usize, usize, usize) {
    let host = model.ev.host.borrow().clone();
    let Ok(bytes) = host.read_file(trace_path) else {
        return (false, 0, 1, 1);
    };
    let text = String::from_utf8_lossy(&bytes);

    let mut max_hidden: u32 = 0;
    let mut cur_hidden: u32 = 0;
    let mut has_stutter = false;
    for s in steps {
        if s.stutter {
            has_stutter = true;
        }
        if s.line.is_none() {
            cur_hidden = cur_hidden.saturating_add(1);
            if cur_hidden > max_hidden {
                max_hidden = cur_hidden;
            }
        } else {
            cur_hidden = 0;
        }
    }

    let ck = Checker::new(
        model,
        CheckOptions {
            check_deadlock: false,
            record_graph: false,
            lncheck: LnCheck::Final,
            par: None,
            store: None,
            coverage: false,
            analyze: false,
        },
    );
    let mut opts = ConformOptions::default();
    opts.stutter = has_stutter;
    opts.hidden = max_hidden;

    let mut ta = analyze_trace_with_checker(model, &ck, &text, &opts, true);
    if ta.report.status != status && opts.constraints {
        opts.constraints = false;
        let retry = analyze_trace_with_checker(model, &ck, &text, &opts, true);
        if retry.report.status == status {
            ta = retry;
        }
    }

    // Check accepting DAG for multi-parent (action or predecessor) ambiguity.
    let mut dag_ambiguous_nodes = 0usize;
    if ta.report.status == "conforms" && !ta.final_frontier.is_empty() && !ta.nodes.is_empty() {
        let mut visited: HashSet<u32> = HashSet::new();
        let mut stack: Vec<u32> = ta.final_frontier.clone();
        while let Some(nid) = stack.pop() {
            if !visited.insert(nid) {
                continue;
            }
            if let Some(node) = ta.nodes.get(nid as usize) {
                if node.parents.len() > 1 {
                    dag_ambiguous_nodes += 1;
                }
                for &(pid, _) in &node.parents {
                    if pid != NONE {
                        stack.push(pid);
                    }
                }
            }
        }
    }

    let ambiguous_steps = ta.ambiguous_steps.max(dag_ambiguous_nodes);
    let max_candidates = ta.max_candidates;
    let final_candidates = ta.report.candidates;
    let ambiguous = ambiguous_steps > 0 || max_candidates > 1 || final_candidates > 1;
    (ambiguous, ambiguous_steps, max_candidates, final_candidates)
}

// ---------------------------------------------------------------------------------------------
// Multi-config bound sweep (`everystate analyze-sweep`)
// ---------------------------------------------------------------------------------------------

pub const SWEEP_USAGE: &str = concat!(
    "everystate analyze-sweep - run -analyze across multiple .cfg bounds and intersect findings\n\n",
    "Usage: everystate analyze-sweep -configs c1.cfg,c2.cfg[,...] [options] SPEC[.tla]\n\n",
    "  -configs LIST      comma-separated list of .cfg files (may be repeated)\n",
    "  -mode MODE         analysis mode: all|branches|guards|invariants|vars|static (default: all)\n",
    "  -ignore-pcal       filter PlusCal-generated findings\n",
    "  -strict            exit 15 if at least one non-caveated finding survives the sweep\n",
    "  -out FILE.json     write sweep JSON report to FILE.json\n",
    "  -deadlock          disable deadlock checking in child runs\n",
    "  -json              print a single JSON result object\n\n",
    "Findings that remain dead across all exhaustive configs (with >= 2 configs) are upgraded\n",
    "from confidence \"bounded\" to \"sweep_confirmed\". Findings that become live at larger bounds\n",
    "are dropped and listed in droppedByLargerBound.\n"
);

fn json_str_field<'a>(obj: &'a Json, key: &str) -> Option<&'a str> {
    match obj.get(key) {
        Some(Json::Str(s)) => Some(s.as_str()),
        _ => None,
    }
}

fn json_bool_field(obj: &Json, key: &str) -> Option<bool> {
    match obj.get(key) {
        Some(Json::Bool(b)) => Some(*b),
        _ => None,
    }
}

fn json_int_field(obj: &Json, key: &str) -> Option<i64> {
    match obj.get(key) {
        Some(Json::Int(n)) => Some(*n),
        _ => None,
    }
}

fn json_arr_field<'a>(obj: &'a Json, key: &str) -> Option<&'a [Json]> {
    match obj.get(key) {
        Some(Json::Arr(a)) => Some(a.as_slice()),
        _ => None,
    }
}

fn set_obj_field(obj: &mut Vec<(String, Json)>, key: &str, val: Json) {
    if let Some((_, existing)) = obj.iter_mut().find(|(k, _)| k == key) {
        *existing = val;
    } else {
        obj.push((key.to_string(), val));
    }
}

fn finding_is_non_caveated_json(f: &Json) -> bool {
    if json_str_field(f, "kind") == Some("unexercised_in_partial_run") {
        return false;
    }
    match json_arr_field(f, "caveats") {
        Some(cavs) => cavs.is_empty(),
        None => true,
    }
}

fn finding_is_strict_json(f: &Json) -> bool {
    if matches!(
        json_str_field(f, "kind"),
        Some("unexercised_in_partial_run" | "init_parameter_variable")
    ) {
        return false;
    }
    if let Some(cavs) = json_arr_field(f, "caveats") {
        for c in cavs {
            if let Json::Str(s) = c {
                if matches!(
                    s.as_str(),
                    "symmetry_reduction"
                        | "view_lossy"
                        | "constraint_truncated"
                        | "pcal_generated"
                        | "partial_run"
                        | "simulated"
                        | "non_distinct_configs"
                ) {
                    return false;
                }
            }
        }
    }
    true
}

/// Strips TLA+ `.cfg` comments (`\* ...` and nested `(* ... *)`) and produces a canonical
/// state-space signature over state-space-defining directives so identical or comment/whitespace
/// duplicate configs are detected reliably in `analyze-sweep`.
fn canonical_cfg_state_space_sig(text: &str) -> String {
    let bytes = text.as_bytes();
    let mut cleaned = String::with_capacity(text.len());
    let mut i = 0usize;
    let mut block_depth = 0u32;
    while i < bytes.len() {
        if block_depth > 0 {
            if i + 1 < bytes.len() && bytes[i] == b'(' && bytes[i + 1] == b'*' {
                block_depth += 1;
                i += 2;
            } else if i + 1 < bytes.len() && bytes[i] == b'*' && bytes[i + 1] == b')' {
                block_depth -= 1;
                i += 2;
            } else {
                i += 1;
            }
            continue;
        }
        if i + 1 < bytes.len() && bytes[i] == b'(' && bytes[i + 1] == b'*' {
            block_depth = 1;
            cleaned.push(' ');
            i += 2;
            continue;
        }
        if i + 1 < bytes.len() && bytes[i] == b'\\' && bytes[i + 1] == b'*' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            cleaned.push('\n');
            continue;
        }
        cleaned.push(bytes[i] as char);
        i += 1;
    }

    // Separate punctuation tokens so `N=2` and `N = 2` (or `{a,b}` and `{ a , b }`) normalize identically.
    let mut spaced = String::with_capacity(cleaned.len() + 32);
    let cbytes = cleaned.as_bytes();
    let mut j = 0usize;
    while j < cbytes.len() {
        if j + 1 < cbytes.len() && cbytes[j] == b'<' && cbytes[j + 1] == b'-' {
            spaced.push_str(" <- ");
            j += 2;
            continue;
        }
        let ch = cbytes[j] as char;
        if matches!(ch, '=' | '{' | '}' | ',') {
            spaced.push(' ');
            spaced.push(ch);
            spaced.push(' ');
        } else {
            spaced.push(ch);
        }
        j += 1;
    }

    let mut sections: HashMap<&'static str, Vec<String>> = HashMap::new();
    let mut cur_sec: Option<&'static str> = None;
    let mut ignore_sec = false;

    for tok in spaced.split_whitespace() {
        match tok {
            "SPECIFICATION" => {
                cur_sec = Some("SPECIFICATION");
                ignore_sec = false;
            }
            "INIT" => {
                cur_sec = Some("INIT");
                ignore_sec = false;
            }
            "NEXT" => {
                cur_sec = Some("NEXT");
                ignore_sec = false;
            }
            "CONSTANT" | "CONSTANTS" => {
                cur_sec = Some("CONSTANT");
                ignore_sec = false;
            }
            "CONSTRAINT" | "CONSTRAINTS" => {
                cur_sec = Some("CONSTRAINT");
                ignore_sec = false;
            }
            "ACTION_CONSTRAINT" | "ACTION_CONSTRAINTS" => {
                cur_sec = Some("ACTION_CONSTRAINT");
                ignore_sec = false;
            }
            "VIEW" => {
                cur_sec = Some("VIEW");
                ignore_sec = false;
            }
            "SYMMETRY" => {
                cur_sec = Some("SYMMETRY");
                ignore_sec = false;
            }
            "INVARIANT" | "INVARIANTS" | "PROPERTY" | "PROPERTIES" | "CHECK_DEADLOCK" | "ALIAS" | "POSTCONDITION"
            | "TERMINAL" => {
                cur_sec = None;
                ignore_sec = true;
            }
            _ => {
                if !ignore_sec {
                    if let Some(sec) = cur_sec {
                        sections.entry(sec).or_default().push(tok.to_string());
                    }
                }
            }
        }
    }

    let mut keys: Vec<&'static str> = sections.keys().copied().collect();
    keys.sort_unstable();
    let mut out = String::new();
    for k in keys {
        out.push_str(k);
        out.push(':');
        for tok in &sections[k] {
            out.push(' ');
            out.push_str(tok);
        }
        out.push('\n');
    }
    out
}

fn push_caveat_json(fields: &mut Vec<(String, Json)>, tag: &str) {
    if let Some((_, Json::Arr(cavs))) = fields.iter_mut().find(|(k, _)| k == "caveats") {
        if !cavs.iter().any(|x| matches!(x, Json::Str(s) if s == tag)) {
            cavs.push(Json::Str(tag.to_string()));
        }
    } else {
        fields.push(("caveats".to_string(), Json::Arr(vec![Json::Str(tag.to_string())])));
    }
}

/// `everystate analyze-sweep ...` (arguments after `analyze-sweep`).
pub fn run_sweep_cli(argv: &[String], host: HostRef, library_paths: &[String]) -> i32 {
    let mut configs: Vec<String> = Vec::new();
    let mut spec: Option<String> = None;
    let mut mode = AnalyzeMode::All;
    let mut strict = false;
    let mut ignore_pcal = false;
    let mut deadlock = true;
    let mut json = false;
    let mut out_file: Option<String> = None;

    let usage_err = |m: &str| -> i32 {
        host.print(&format!("Error: {}\n\n{}", m, SWEEP_USAGE));
        1
    };

    let mut i = 0;
    while i < argv.len() {
        let a = argv[i].as_str();
        match a {
            "-configs" | "-config" => {
                i += 1;
                match argv.get(i) {
                    Some(v) => {
                        for part in v.split(',').filter(|s| !s.is_empty()) {
                            configs.push(part.to_string());
                        }
                    }
                    None => return usage_err("-configs requires a comma-separated list of .cfg files"),
                }
            }
            "-mode" => {
                i += 1;
                match argv.get(i).map(|s| AnalyzeMode::parse(s)) {
                    Some(Ok(m)) => mode = m,
                    Some(Err(e)) => return usage_err(&e),
                    None => return usage_err("-mode requires a value"),
                }
            }
            _ if a.starts_with("-analyze=") => match AnalyzeMode::parse(&a[9..]) {
                Ok(m) => mode = m,
                Err(e) => return usage_err(&e),
            },
            "-strict" | "-analyze-strict" => strict = true,
            "-ignore-pcal" | "-analyze-ignore-pcal" => ignore_pcal = true,
            "-deadlock" => deadlock = false,
            "-json" => json = true,
            "-out" | "-analyze-out" => {
                i += 1;
                match argv.get(i) {
                    Some(f) => out_file = Some(f.clone()),
                    None => return usage_err("-out requires a file path"),
                }
            }
            "-h" | "-help" | "--help" => {
                host.print(SWEEP_USAGE);
                return 0;
            }
            _ if a.starts_with('-') => return usage_err(&format!("unknown option {}", a)),
            _ => {
                if spec.is_some() {
                    return usage_err(&format!("unexpected argument {}", a));
                }
                spec = Some(a.to_string());
            }
        }
        i += 1;
    }

    let spec = match spec {
        Some(s) => s,
        None => return usage_err("Missing input TLA+ module."),
    };
    if configs.is_empty() {
        return usage_err("Missing -configs c1.cfg,c2.cfg[,...].");
    }

    let exe = host.install();
    if exe == "unknown" || exe.is_empty() {
        host.print("Error: analyze-sweep requires native process execution (Host::install).\n");
        return 1;
    }

    let spec_path = if spec.ends_with(".tla") { spec.clone() } else { format!("{}.tla", spec) };
    let cwd = host.cwd();
    let spec_resolved = path_resolve(&cwd, &spec_path);
    let spec_dir = dirname(&spec_resolved);
    let spec_name = basename(&spec_path, ".tla").to_string();

    struct RunData {
        config: String,
        cfg_sig: String,
        exit_code: i32,
        status: String,
        exhaustive: bool,
        distinct: i64,
        generated: i64,
        findings: Vec<Json>,
        probes: Vec<Json>,
        variables: Vec<Json>,
        caveats: Vec<String>,
    }

    let mut runs: Vec<RunData> = Vec::with_capacity(configs.len());

    for cfg in &configs {
        let mut cfg_path = cfg.clone();
        if !host.exists(&cfg_path) {
            let in_dir = path_join(&spec_dir, &cfg_path);
            if host.exists(&in_dir) {
                cfg_path = in_dir;
            }
        }
        let cfg_sig = match host.read_file(&cfg_path) {
            Ok(bytes) => canonical_cfg_state_space_sig(&String::from_utf8_lossy(&bytes)),
            Err(_) => cfg_path.clone(),
        };
        let mut cmd = vec![exe.clone()];
        if !library_paths.is_empty() {
            cmd.push(format!("-DTLA-Library={}", library_paths.join(":")));
        }
        cmd.push("-json".to_string());
        cmd.push(format!("-analyze={}", mode.as_str()));
        if ignore_pcal {
            cmd.push("-analyze-ignore-pcal".to_string());
        }
        if !deadlock {
            cmd.push("-deadlock".to_string());
        }
        cmd.push("-config".to_string());
        cmd.push(cfg_path);
        cmd.push(spec_resolved.clone());

        let (code, stdout, stderr) = match host.exec(&cmd, None) {
            Ok(out) => out,
            Err(e) => {
                host.print(&format!("Error: failed to run child check for {}: {}\n", cfg, e));
                return 1;
            }
        };

        let parsed = match parse_json(stdout.trim()) {
            Ok(v) => v,
            Err(e) => {
                host.print(&format!(
                    "Error: failed to parse JSON output for {} (exit {}): {} (stderr: {})\n",
                    cfg, code, e.message, stderr
                ));
                return 1;
            }
        };

        let status = json_str_field(&parsed, "status").unwrap_or("error").to_string();
        if status == "setup-error" {
            let msg = json_str_field(&parsed, "message").unwrap_or("setup error");
            if json {
                host.print(&format!("{}\n", parsed.text()));
            } else {
                host.print(&format!("Error: {} failed with setup-error: {}\n", cfg, msg));
            }
            return code;
        }

        let distinct = json_int_field(&parsed, "distinct").unwrap_or(0);
        let generated = json_int_field(&parsed, "generated").unwrap_or(0);
        let analysis = match parsed.get("analysis") {
            Some(a) => a,
            None => {
                host.print(&format!("Error: child run for {} produced no analysis object\n", cfg));
                return 1;
            }
        };
        let exhaustive = json_bool_field(analysis, "exhaustive").unwrap_or(false);
        let findings = json_arr_field(analysis, "findings").map(|a| a.to_vec()).unwrap_or_default();
        let probes = json_arr_field(analysis, "probes").map(|a| a.to_vec()).unwrap_or_default();
        let variables = json_arr_field(analysis, "variables").map(|a| a.to_vec()).unwrap_or_default();
        let caveats = json_arr_field(analysis, "caveats")
            .map(|a| {
                a.iter()
                    .filter_map(|x| match x {
                        Json::Str(s) => Some(s.clone()),
                        _ => None,
                    })
                    .collect()
            })
            .unwrap_or_default();

        runs.push(RunData {
            config: cfg.clone(),
            cfg_sig,
            exit_code: code,
            status,
            exhaustive,
            distinct,
            generated,
            findings,
            probes,
            variables,
            caveats,
        });
    }

    let is_lossy_caveat = |c: &str| matches!(c, "symmetry_reduction" | "view_lossy" | "constraint_truncated");
    let all_exhaustive = runs.iter().all(|r| r.exhaustive);
    let any_lossy = runs.iter().any(|r| r.caveats.iter().any(|c| is_lossy_caveat(c)));

    let distinct_cfg_sigs: HashSet<&str> = runs.iter().map(|r| r.cfg_sig.as_str()).collect();
    let distinct_state_spaces: HashSet<(i64, i64)> = runs.iter().map(|r| (r.distinct, r.generated)).collect();
    let has_distinct_configs = distinct_cfg_sigs.len() >= 2 && distinct_state_spaces.len() >= 2;

    let clean_cfg_sigs: HashSet<&str> = runs
        .iter()
        .filter(|r| r.exhaustive && !r.caveats.iter().any(|c| is_lossy_caveat(c)))
        .map(|r| r.cfg_sig.as_str())
        .collect();
    let clean_state_spaces: HashSet<(i64, i64)> = runs
        .iter()
        .filter(|r| r.exhaustive && !r.caveats.iter().any(|c| is_lossy_caveat(c)))
        .map(|r| (r.distinct, r.generated))
        .collect();
    let can_confirm = all_exhaustive
        && !any_lossy
        && clean_cfg_sigs.len() >= 2
        && clean_state_spaces.len() >= 2;

    let sweep_caveats: Vec<String> = {
        let mut c: Vec<String> = Vec::new();
        if !can_confirm {
            c.push("bounded_model".to_string());
        }
        if !all_exhaustive {
            c.push("partial_run".to_string());
        }
        if runs.len() >= 2 && !has_distinct_configs {
            c.push("non_distinct_configs".to_string());
        }
        for tag in ["symmetry_reduction", "view_lossy", "constraint_truncated"] {
            if runs.iter().any(|r| r.caveats.iter().any(|x| x == tag)) {
                c.push(tag.to_string());
            }
        }
        c
    };

    // Build per-run finding ID sets and track all finding IDs seen in any earlier run.
    let run_id_sets: Vec<HashSet<String>> = runs
        .iter()
        .map(|r| {
            r.findings
                .iter()
                .filter_map(|f| json_str_field(f, "id").map(|s| s.to_string()))
                .collect()
        })
        .collect();

    // Intersect findings across all runs, keeping the last run's detailed counters/metadata.
    let mut surviving: Vec<Json> = Vec::new();
    let mut dropped: Vec<Json> = Vec::new();
    let mut seen_dropped: HashSet<String> = HashSet::new();

    if let Some(last) = runs.last() {
        for f in &last.findings {
            let Some(fid) = json_str_field(f, "id") else { continue };
            if run_id_sets.iter().all(|s| s.contains(fid)) {
                let mut f_clone = f.clone();
                let is_static = json_bool_field(f, "static").unwrap_or(false);
                if can_confirm {
                    if let Json::Obj(fields) = &mut f_clone {
                        if json_str_field(f, "confidence") == Some("bounded") {
                            set_obj_field(fields, "confidence", Json::Str("sweep_confirmed".to_string()));
                            // Remove "bounded_model" caveat since multiple distinct bounds confirmed it.
                            if let Some((_, Json::Arr(cavs))) = fields.iter_mut().find(|(k, _)| k == "caveats") {
                                cavs.retain(|x| !matches!(x, Json::Str(s) if s == "bounded_model"));
                            }
                        }
                    }
                } else if !is_static {
                    if let Json::Obj(fields) = &mut f_clone {
                        for tag in &sweep_caveats {
                            push_caveat_json(fields, tag);
                        }
                    }
                }
                surviving.push(f_clone);
            }
        }
    }

    // Collect findings that appeared in at least one earlier config but disappeared in a later/larger config.
    for (ri, r) in runs.iter().enumerate() {
        for f in &r.findings {
            let Some(fid) = json_str_field(f, "id") else { continue };
            if !run_id_sets.iter().all(|s| s.contains(fid)) && seen_dropped.insert(fid.to_string()) {
                let mut f_drop = f.clone();
                if let Json::Obj(fields) = &mut f_drop {
                    set_obj_field(fields, "seenInConfig", Json::Str(runs[ri].config.clone()));
                }
                dropped.push(f_drop);
            }
        }
    }

    // Merge probes across runs (summing counters so bridge sees total hits across all bounds).
    let mut merged_probes: Vec<Json> = runs.last().map(|r| r.probes.clone()).unwrap_or_default();
    if runs.len() > 1 {
        let mut by_anchor: HashMap<String, usize> = HashMap::new();
        for (idx, p) in merged_probes.iter().enumerate() {
            if let Some(a) = json_str_field(p, "anchor") {
                by_anchor.insert(a.to_string(), idx);
            }
        }
        for r in &runs[..runs.len() - 1] {
            for p in &r.probes {
                let Some(a) = json_str_field(p, "anchor") else { continue };
                let Some(&idx) = by_anchor.get(a) else { continue };
                let add_field = |dst: &mut Vec<(String, Json)>, key: &str, delta: i64| {
                    if let Some((_, Json::Int(v))) = dst.iter_mut().find(|(k, _)| k == key) {
                        *v += delta;
                    }
                };
                if let Json::Obj(dst) = &mut merged_probes[idx] {
                    for key in ["reached", "taken", "notTaken", "yielded", "condTrue", "emptyDomain", "nonemptyDomain"] {
                        if let Some(d) = json_int_field(p, key) {
                            add_field(dst, key, d);
                        }
                    }
                }
            }
        }
    }

    let runs_json: Vec<Json> = runs
        .iter()
        .map(|r| {
            Json::Obj(vec![
                ("config".into(), Json::Str(r.config.clone())),
                ("exitCode".into(), Json::Int(r.exit_code as i64)),
                ("status".into(), Json::Str(r.status.clone())),
                ("exhaustive".into(), Json::Bool(r.exhaustive)),
                ("distinct".into(), Json::Int(r.distinct)),
                ("generated".into(), Json::Int(r.generated)),
                ("findingCount".into(), Json::Int(r.findings.len() as i64)),
            ])
        })
        .collect();

    let non_caveated_count = surviving.iter().filter(|f| finding_is_non_caveated_json(f)).count();
    let strict_count = surviving.iter().filter(|f| finding_is_strict_json(f)).count();
    let confirmed_count = surviving
        .iter()
        .filter(|f| json_str_field(f, "confidence") == Some("sweep_confirmed"))
        .count();

    let out_obj = Json::Obj(vec![
        ("schemaVersion".into(), Json::Int(1)),
        ("spec".into(), Json::Str(spec_name)),
        ("mode".into(), Json::Str(mode.as_str().to_string())),
        ("exhaustive".into(), Json::Bool(all_exhaustive)),
        ("sweepConfirmed".into(), Json::Bool(can_confirm)),
        (
            "caveats".into(),
            Json::Arr(sweep_caveats.iter().map(|s| Json::Str(s.clone())).collect()),
        ),
        ("runs".into(), Json::Arr(runs_json)),
        (
            "summary".into(),
            Json::Obj(vec![
                ("configsRun".into(), Json::Int(runs.len() as i64)),
                ("survivingFindings".into(), Json::Int(surviving.len() as i64)),
                ("sweepConfirmedFindings".into(), Json::Int(confirmed_count as i64)),
                ("droppedByLargerBound".into(), Json::Int(dropped.len() as i64)),
                ("nonCaveatedFindings".into(), Json::Int(non_caveated_count as i64)),
                ("strictEligibleFindings".into(), Json::Int(strict_count as i64)),
            ]),
        ),
        ("findings".into(), Json::Arr(surviving.clone())),
        ("droppedByLargerBound".into(), Json::Arr(dropped.clone())),
        ("probes".into(), Json::Arr(merged_probes)),
        (
            "variables".into(),
            Json::Arr(runs.last().map(|r| r.variables.clone()).unwrap_or_default()),
        ),
    ]);

    if let Some(path) = &out_file {
        host.make_parent(path);
        if let Err(e) = host.write_file(path, format!("{}\n", out_obj.text()).as_bytes()) {
            host.print(&format!("Error: failed to write {}: {}\n", path, e));
            return 1;
        }
    }

    if json {
        host.print(&format!("{}\n", out_obj.text()));
    } else {
        host.print(&format!(
            "Analyze sweep across {} config(s) (all_exhaustive={}, surviving={}, dropped_by_larger_bound={}):\n",
            runs.len(),
            all_exhaustive,
            surviving.len(),
            dropped.len()
        ));
        for r in &runs {
            host.print(&format!(
                "  config {}: status={} exhaustive={} distinct={} generated={} findings={}\n",
                r.config, r.status, r.exhaustive, r.distinct, r.generated, r.findings.len()
            ));
        }
        for f in &surviving {
            let kind = json_str_field(f, "kind").unwrap_or("?");
            let owner = json_str_field(f, "owner").unwrap_or("?");
            let conf = json_str_field(f, "confidence").unwrap_or("?");
            let msg = json_str_field(f, "message").unwrap_or("");
            host.print(&format!("  [{}] {} ({}): {}\n", conf, kind, owner, msg));
        }
    }

    if strict && strict_count > 0 {
        EXIT_STRICT_FINDINGS
    } else {
        0
    }
}
