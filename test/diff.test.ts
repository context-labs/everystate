// Semantic specification diffing (`everystate diff Old.tla New.tla`):
// isolated subprocess canonical snapshots, GLOBAL_STRS-independent value canonicalization,
// reachable state deltas with shortest BFS witnesses, refinement modulo stuttering,
// auto/explicit variable projection, action liveness deltas, and safety/deadlock regressions.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';

const here = import.meta.dirname;
const bin = path.resolve(here, '../target/release/everystate');

function cli(args: string[], cwd: string) {
  const r = spawnSync(bin, args, { cwd, encoding: 'utf8' });
  return { code: r.status, out: r.stdout, err: r.stderr };
}

function mkTmp(prefix: string): string {
  return fs.mkdtempSync(path.join(os.tmpdir(), `everystate-diff-${prefix}-`));
}

function writeSpec(dir: string, name: string, tla: string, cfg?: string) {
  fs.writeFileSync(path.join(dir, `${name}.tla`), tla);
  if (cfg !== undefined) {
    fs.writeFileSync(path.join(dir, `${name}.cfg`), cfg);
  }
}

test('diff: identical specs (even with reordered string/set/record literals) produce zero delta', () => {
  const dir = mkTmp('identical');
  try {
    // Deliberately introduce string tokens in opposite order between Old and New
    // to prove GLOBAL_STRS intern order cannot cause spurious state diffs.
    writeSpec(
      dir,
      'Old',
      `---- MODULE Old ----
EXTENDS Naturals, TLC
VARIABLES tags, rec

Helper == "zeta"

Init ==
  /\\ tags = {"beta", "alpha"}
  /\\ rec = [b |-> "two", a |-> "one"]
  /\\ PrintT("old-init-noise")

Swap ==
  /\\ tags = {"beta", "alpha"}
  /\\ tags' = {"alpha", "gamma"}
  /\\ rec' = [a |-> "one", b |-> "three"]

Next == Swap
Inv == "alpha" \\in tags
====
`,
      `INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
`,
    );

    writeSpec(
      dir,
      'New',
      `---- MODULE New ----
EXTENDS Naturals, TLC
VARIABLES rec, tags

Helper == "alpha"

Init ==
  /\\ tags = {"alpha", "beta"}
  /\\ rec = [a |-> "one", b |-> "two"]
  /\\ PrintT("new-init-noise")

Swap ==
  /\\ tags = {"alpha", "beta"}
  /\\ tags' = {"gamma", "alpha"}
  /\\ rec' = [b |-> "three", a |-> "one"]

Next == Swap
Inv == "alpha" \\in tags
====
`,
      `INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
`,
    );

    const r = cli(['diff', '-json', 'Old.tla', 'New.tla'], dir);
    assert.equal(r.code, 0, `expected exit 0, got ${r.code}: ${r.out}\n${r.err}`);
    const j = JSON.parse(r.out);

    assert.equal(j.schemaVersion, 1);
    assert.equal(j.oldSpec, 'Old');
    assert.equal(j.newSpec, 'New');
    assert.deepEqual(j.variables.addedVars, []);
    assert.deepEqual(j.variables.removedVars, []);
    assert.deepEqual(j.variables.sharedVars, ['rec', 'tags']);
    assert.deepEqual(j.variables.projectedVars, ['rec', 'tags']);
    assert.equal(j.states.newlyReachableStates.count, 0);
    assert.equal(j.states.lostStates.count, 0);
    assert.equal(j.refinement.refinesOld, true);
    assert.equal(j.refinement.initViolations.count, 0);
    assert.equal(j.refinement.refinementViolations.count, 0);
    assert.equal(j.safety.oldSafetyOk, true);
    assert.equal(j.safety.newSafetyOk, true);
    assert.equal(j.safety.safetyRegression, false);
    assert.equal(j.safety.deadlockRegression, false);
    assert.equal(j.caveats.incompleteGraph, false);
    assert.equal(j.caveats.projected, false);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('diff: strict refinement (strengthened guard) has refinesOld=true, lostStates>0, newlyReachableStates=0', () => {
  const dir = mkTmp('refine');
  try {
    writeSpec(
      dir,
      'Old',
      `---- MODULE Old ----
EXTENDS Naturals
VARIABLES x

Init == x = 0
Inc == x < 3 /\\ x' = x + 1
Next == Inc
====
`,
      `INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
`,
    );

    writeSpec(
      dir,
      'New',
      `---- MODULE New ----
EXTENDS Naturals
VARIABLES x

Init == x = 0
Inc == x < 2 /\\ x' = x + 1
Next == Inc
====
`,
      `INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
`,
    );

    const r = cli(['diff', '-json', '-fail-on-regression', 'Old.tla', 'New.tla'], dir);
    assert.equal(r.code, 0, `expected exit 0 on strict refinement, got ${r.code}: ${r.out}`);
    const j = JSON.parse(r.out);

    assert.equal(j.refinement.refinesOld, true);
    assert.equal(j.refinement.initViolations.count, 0);
    assert.equal(j.refinement.refinementViolations.count, 0);
    assert.equal(j.states.newlyReachableStates.count, 0);
    assert.equal(j.states.lostStates.count, 1);
    assert.deepEqual(j.states.lostStates.witnesses[0].state, { x: 3 });
    assert.equal(j.states.lostStates.witnesses[0].depth, 4);
    assert.equal(j.states.lostStates.witnesses[0].trace.length, 4);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('diff: refinement violation reports shortest witness naming the offending action', () => {
  const dir = mkTmp('refviol');
  try {
    writeSpec(
      dir,
      'Old',
      `---- MODULE Old ----
EXTENDS Naturals
VARIABLES x

Init == x = 0
Step == x < 2 /\\ x' = x + 1
Next == Step
====
`,
      `INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
`,
    );

    // New reaches the exact same states {0, 1, 2}, but adds a forbidden Skip transition 0 -> 2!
    writeSpec(
      dir,
      'New',
      `---- MODULE New ----
EXTENDS Naturals
VARIABLES x

Init == x = 0
Step == x < 2 /\\ x' = x + 1
Skip == x = 0 /\\ x' = 2
Next == Step \\/ Skip
====
`,
      `INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
`,
    );

    const r = cli(['diff', '-json', 'Old.tla', 'New.tla'], dir);
    assert.equal(r.code, 0, `default exit code should be 0, got ${r.code}: ${r.out}`);
    const j = JSON.parse(r.out);

    assert.equal(j.states.newlyReachableStates.count, 0);
    assert.equal(j.states.lostStates.count, 0);
    assert.equal(j.refinement.refinesOld, false);
    assert.equal(j.refinement.initViolations.count, 0);
    assert.equal(j.refinement.refinementViolations.count, 1);

    const w = j.refinement.refinementViolations.witnesses[0];
    assert.equal(w.action, 'Skip');
    assert.deepEqual(w.from, { x: 0 });
    assert.deepEqual(w.to, { x: 2 });
    assert.equal(w.depth, 2);
    assert.equal(w.trace.length, 2);
    assert.equal(w.trace[0].action, null);
    assert.deepEqual(w.trace[0].state, { x: 0 });
    assert.equal(w.trace[1].action, 'Skip');
    assert.deepEqual(w.trace[1].state, { x: 2 });

    // With -fail-on-regression, refinement violation must exit 1.
    const rFail = cli(['diff', '-json', '-fail-on-regression', 'Old.tla', 'New.tla'], dir);
    assert.equal(rFail.code, 1, `expected exit 1 with -fail-on-regression, got ${rFail.code}`);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('diff: detects newly reachable states, newly dead actions, newly live actions, and added/removed actions', () => {
  const dir = mkTmp('actions');
  try {
    writeSpec(
      dir,
      'Old',
      `---- MODULE Old ----
EXTENDS Naturals
VARIABLES x

Init == x = 0
GoOne == x = 0 /\\ x' = 1
GoTwo == x = 99 /\\ x' = 2
Legacy == x = 1 /\\ x' = 1
Next == GoOne \\/ GoTwo \\/ Legacy
====
`,
      `INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
`,
    );

    writeSpec(
      dir,
      'New',
      `---- MODULE New ----
EXTENDS Naturals
VARIABLES x

Init == x = 0
GoOne == x = 99 /\\ x' = 1
GoTwo == x = 0 /\\ x' = 2
Modern == x = 2 /\\ x' = 3
Next == GoOne \\/ GoTwo \\/ Modern
====
`,
      `INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
`,
    );

    const r = cli(['diff', '-json', 'Old.tla', 'New.tla'], dir);
    assert.equal(r.code, 0, r.out);
    const j = JSON.parse(r.out);

    // Newly reachable: x=2 (depth 2 via GoTwo) and x=3 (depth 3 via GoTwo -> Modern)
    assert.equal(j.states.newlyReachableStates.count, 2);
    assert.deepEqual(j.states.newlyReachableStates.witnesses[0].state, { x: 2 });
    assert.equal(j.states.newlyReachableStates.witnesses[0].depth, 2);
    assert.deepEqual(j.states.newlyReachableStates.witnesses[1].state, { x: 3 });
    assert.equal(j.states.newlyReachableStates.witnesses[1].depth, 3);

    // Lost state: x=1
    assert.equal(j.states.lostStates.count, 1);
    assert.deepEqual(j.states.lostStates.witnesses[0].state, { x: 1 });

    // Actions diff
    assert.deepEqual(j.actions.addedActions, ['Modern']);
    assert.deepEqual(j.actions.removedActions, ['Legacy']);
    assert.deepEqual(j.actions.newlyDeadActions, ['GoOne']);
    assert.deepEqual(j.actions.newlyLiveActions, ['GoTwo']);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('diff: auto-projects onto shared variables when New adds an auxiliary variable and allows stuttering', () => {
  const dir = mkTmp('projection');
  try {
    writeSpec(
      dir,
      'Old',
      `---- MODULE Old ----
EXTENDS Naturals
VARIABLES x

Init == x = 0
Inc == x < 2 /\\ x' = x + 1
Next == Inc
====
`,
      `INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
`,
    );

    // New adds an internal auxiliary variable `aux` and takes an internal Prepare step
    // that leaves `x` unchanged (stuttering under projection onto {x}).
    writeSpec(
      dir,
      'New',
      `---- MODULE New ----
EXTENDS Naturals
VARIABLES x, aux

Init == x = 0 /\\ aux = "idle"
Prepare == x < 2 /\\ aux = "idle" /\\ aux' = "ready" /\\ UNCHANGED x
Commit == x < 2 /\\ aux = "ready" /\\ x' = x + 1 /\\ aux' = "idle"
Next == Prepare \\/ Commit
====
`,
      `INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
`,
    );

    const r = cli(['diff', '-json', '-fail-on-regression', 'Old.tla', 'New.tla'], dir);
    assert.equal(r.code, 0, `expected exit 0 for stuttering refinement, got ${r.code}: ${r.out}`);
    const j = JSON.parse(r.out);

    assert.deepEqual(j.variables.addedVars, ['aux']);
    assert.deepEqual(j.variables.removedVars, []);
    assert.deepEqual(j.variables.sharedVars, ['x']);
    assert.deepEqual(j.variables.projectedVars, ['x']);
    assert.equal(j.caveats.projected, true);
    assert.equal(j.states.newlyReachableStates.count, 0);
    assert.equal(j.states.lostStates.count, 0);
    assert.equal(j.refinement.refinesOld, true);
    assert.equal(j.refinement.initViolations.count, 0);
    assert.equal(j.refinement.refinementViolations.count, 0);
    // Concrete state count of New (5) exceeds Old (3), while projected state count matches (3).
    assert.equal(j.oldGraph.states, 3);
    assert.equal(j.newGraph.states, 5);
    assert.equal(j.oldGraph.projectedStates, 3);
    assert.equal(j.newGraph.projectedStates, 3);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('diff: explicit -project flag projects both specs onto the chosen variable subset', () => {
  const dir = mkTmp('explicit-project');
  try {
    writeSpec(
      dir,
      'Old',
      `---- MODULE Old ----
EXTENDS Naturals
VARIABLES x, y

Init == x = 0 /\\ y = 0
Step == x < 2 /\\ x' = x + 1 /\\ y' = y + 1
Next == Step
====
`,
      `INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
`,
    );

    writeSpec(
      dir,
      'New',
      `---- MODULE New ----
EXTENDS Naturals
VARIABLES x, y

Init == x = 0 /\\ y = 10
Step == x < 2 /\\ x' = x + 1 /\\ y' = y + 10
Next == Step
====
`,
      `INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
`,
    );

    // Without -project: y differs so init violation & newly reachable states appear.
    const rFull = cli(['diff', '-json', 'Old.tla', 'New.tla'], dir);
    assert.equal(rFull.code, 0, rFull.out);
    const jFull = JSON.parse(rFull.out);
    assert.equal(jFull.refinement.refinesOld, false);
    assert.equal(jFull.refinement.initViolations.count, 1);

    // With -project x: projected behavior is identical and refinesOld=true!
    const rProj = cli(['diff', '-json', '-project', 'x', 'Old.tla', 'New.tla'], dir);
    assert.equal(rProj.code, 0, rProj.out);
    const jProj = JSON.parse(rProj.out);
    assert.deepEqual(jProj.variables.projectedVars, ['x']);
    assert.equal(jProj.caveats.projected, true);
    assert.equal(jProj.refinement.refinesOld, true);
    assert.equal(jProj.states.newlyReachableStates.count, 0);
    assert.equal(jProj.states.lostStates.count, 0);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('diff: safety regression and deadlock regression set flags and trigger -fail-on-regression exit 1', () => {
  const dir = mkTmp('safety');
  try {
    writeSpec(
      dir,
      'Old',
      `---- MODULE Old ----
EXTENDS Naturals
VARIABLES x

Init == x = 0
Inc == x < 2 /\\ x' = x + 1
Reset == x = 2 /\\ x' = 0
Next == Inc \\/ Reset
BoundOK == x <= 2
====
`,
      `INIT Init
NEXT Next
INVARIANT BoundOK
`,
    );

    // New allows x=3 (breaking BoundOK) and drops Reset when x=3 (creating a deadlock at x=3).
    writeSpec(
      dir,
      'New',
      `---- MODULE New ----
EXTENDS Naturals
VARIABLES x

Init == x = 0
Inc == x < 3 /\\ x' = x + 1
Reset == x = 2 /\\ x' = 0
Next == Inc \\/ Reset
BoundOK == x <= 2
====
`,
      `INIT Init
NEXT Next
INVARIANT BoundOK
`,
    );

    const r = cli(['diff', '-json', 'Old.tla', 'New.tla'], dir);
    assert.equal(r.code, 0, r.out);
    const j = JSON.parse(r.out);

    assert.equal(j.safety.oldSafetyOk, true);
    assert.equal(j.safety.newSafetyOk, false);
    assert.equal(j.safety.safetyRegression, true);
    assert.equal(j.safety.safetyFixed, false);
    assert.equal(j.safety.newViolation.kind, 'invariant');
    assert.equal(j.safety.newViolation.name, 'BoundOK');
    assert.equal(j.safety.newViolation.trace.length, 4);
    assert.deepEqual(j.safety.newViolation.trace[3].state, { x: 3 });

    assert.equal(j.safety.oldDeadlockOk, true);
    assert.equal(j.safety.newDeadlockOk, false);
    assert.equal(j.safety.deadlockRegression, true);
    assert.equal(j.safety.deadlockFixed, false);
    assert.ok(j.safety.newDeadlockWitness.trace.length >= 4);

    // -fail-on-regression exits 1 on safety/deadlock/refinement regression.
    const rFail = cli(['diff', '-json', '-fail-on-regression', 'Old.tla', 'New.tla'], dir);
    assert.equal(rFail.code, 1, `expected exit 1 on regression, got ${rFail.code}`);

    // Reversing Old and New reports safetyFixed and deadlockFixed.
    const rRev = cli(['diff', '-json', 'New.tla', 'Old.tla'], dir);
    assert.equal(rRev.code, 0, rRev.out);
    const jRev = JSON.parse(rRev.out);
    assert.equal(jRev.safety.safetyFixed, true);
    assert.equal(jRev.safety.safetyRegression, false);
    assert.equal(jRev.safety.deadlockFixed, true);
    assert.equal(jRev.safety.deadlockRegression, false);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('diff: -max-states flags incompleteGraph caveat and custom -old-config/-new-config + text output work', () => {
  const dir = mkTmp('bounds');
  try {
    writeSpec(
      dir,
      'Counter',
      `---- MODULE Counter ----
EXTENDS Naturals
CONSTANT LIMIT
VARIABLES x

Init == x = 0
Inc == x < LIMIT /\\ x' = x + 1
Next == Inc
====
`,
    );
    fs.writeFileSync(path.join(dir, 'small.cfg'), 'CONSTANT LIMIT = 5\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n');
    fs.writeFileSync(path.join(dir, 'large.cfg'), 'CONSTANT LIMIT = 10\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n');

    const rJson = cli(
      ['diff', '-json', '-old-config', 'small.cfg', '-new-config', 'large.cfg', '-max-states', '3', 'Counter.tla', 'Counter.tla'],
      dir,
    );
    assert.equal(rJson.code, 0, rJson.out);
    const j = JSON.parse(rJson.out);
    assert.equal(j.caveats.incompleteGraph, true);
    assert.equal(j.caveats.oldComplete, false);
    assert.equal(j.caveats.newComplete, false);

    // Human-readable text output smoke test
    const rText = cli(
      ['diff', '-old-config', 'small.cfg', '-new-config', 'large.cfg', 'Counter.tla', 'Counter.tla'],
      dir,
    );
    assert.equal(rText.code, 0, rText.out);
    assert.match(rText.out, /Semantic diff: Counter -> Counter/);
    assert.match(rText.out, /Refinement \(New refines Old modulo stuttering\): NO/);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('diff: catches multi-step hidden-variable refinement violation under -project (Unkept Gone vs Back)', () => {
  const dir = mkTmp('unkept-refinement');
  try {
    const unkeptSrc = fs.readFileSync(path.resolve(here, 'liveness/Unkept.tla'), 'utf8');
    fs.writeFileSync(path.join(dir, 'Unkept.tla'), unkeptSrc);
    fs.writeFileSync(path.join(dir, 'gone.cfg'), 'SPECIFICATION Gone\nCHECK_DEADLOCK FALSE\n');
    fs.writeFileSync(path.join(dir, 'back.cfg'), 'SPECIFICATION Back\nCHECK_DEADLOCK FALSE\n');

    // Old (Gone) allows 0 -> 1 (h=0) and 0 -> 2 -> 1 (h=1) -> 3, but forbids 0 -> 1 -> 3.
    // New (Back) allows 0 -> 1 -> 3 (via B3 -> B2). Edge-wise projection misses this; product refinement must catch it.
    const r = cli(
      ['diff', '-json', '-project', 'x', '-fail-on-regression', '-old-config', 'gone.cfg', '-new-config', 'back.cfg', 'Unkept.tla', 'Unkept.tla'],
      dir,
    );
    assert.equal(r.code, 1, `expected exit 1 on hidden-variable refinement violation, got ${r.code}: ${r.out}\n${r.err}`);
    const j = JSON.parse(r.out);

    assert.equal(j.refinement.refinesOld, false);
    assert.equal(j.refinement.status, 'violated');
    assert.ok(j.refinement.refinementViolations.count >= 1);
    const w = j.refinement.refinementViolations.witnesses[0];
    assert.equal(w.action, 'B2');
    assert.deepEqual(w.from, { x: 1 });
    assert.deepEqual(w.to, { x: 3 });
    assert.equal(w.depth, 3);
    assert.deepEqual(
      w.trace.map((s: any) => s.state.x),
      [0, 1, 3],
    );
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('diff: product refinement allows stuttering closure in Old on hidden variables', () => {
  const dir = mkTmp('old-stutter-closure');
  try {
    writeSpec(
      dir,
      'Old',
      `---- MODULE Old ----
EXTENDS Naturals
VARIABLES x, h

Init == x = 0 /\\ h = 0
Prep == x = 0 /\\ h = 0 /\\ h' = 1 /\\ UNCHANGED x
Fire == x = 0 /\\ h = 1 /\\ x' = 1 /\\ h' = 1
Next == Prep \\/ Fire
====
`,
      `INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
`,
    );

    writeSpec(
      dir,
      'New',
      `---- MODULE New ----
EXTENDS Naturals
VARIABLES x

Init == x = 0
Fire == x = 0 /\\ x' = 1
Next == Fire
====
`,
      `INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
`,
    );

    const r = cli(['diff', '-json', '-fail-on-regression', 'Old.tla', 'New.tla'], dir);
    assert.equal(r.code, 0, `expected exit 0 when Old matches via internal stuttering, got ${r.code}: ${r.out}`);
    const j = JSON.parse(r.out);
    assert.equal(j.refinement.refinesOld, true);
    assert.equal(j.refinement.status, 'holds');
    assert.equal(j.refinement.refinementViolations.count, 0);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('diff: catches invariant violations on CONSTRAINT-pruned states matching checker exit 12', () => {
  const dir = mkTmp('constraint-inv');
  try {
    writeSpec(
      dir,
      'Counter',
      `---- MODULE Counter ----
EXTENDS Naturals
VARIABLES x

Init == x = 0
Inc == x < 5 /\\ x' = x + 1
Next == Inc
NeverFour == x < 4
AlwaysOk == x < 10
====
`,
    );
    fs.writeFileSync(
      path.join(dir, 'ok.cfg'),
      'INIT Init\nNEXT Next\nCONSTRAINT NeverFour\nINVARIANT AlwaysOk\nCHECK_DEADLOCK FALSE\n',
    );
    fs.writeFileSync(
      path.join(dir, 'bad.cfg'),
      'INIT Init\nNEXT Next\nCONSTRAINT NeverFour\nINVARIANT NeverFour\nCHECK_DEADLOCK FALSE\n',
    );

    // Sanity check: normal model checker exits 12 on bad.cfg.
    const ck = cli(['-config', 'bad.cfg', 'Counter.tla'], dir);
    assert.equal(ck.code, 12, `expected checker exit 12, got ${ck.code}: ${ck.out}`);

    // diff must detect the invariant violation on the constraint-pruned state x=4.
    const r = cli(
      ['diff', '-json', '-fail-on-regression', '-old-config', 'ok.cfg', '-new-config', 'bad.cfg', 'Counter.tla', 'Counter.tla'],
      dir,
    );
    assert.equal(r.code, 1, `expected exit 1 on safety regression under CONSTRAINT, got ${r.code}: ${r.out}\n${r.err}`);
    const j = JSON.parse(r.out);
    assert.equal(j.safety.oldSafetyOk, true);
    assert.equal(j.safety.newSafetyOk, false);
    assert.equal(j.safety.safetyRegression, true);
    assert.equal(j.safety.newViolation.kind, 'invariant');
    assert.equal(j.safety.newViolation.name, 'NeverFour');
    assert.equal(j.safety.newViolation.trace[j.safety.newViolation.trace.length - 1].state.x, 4);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('diff: detects temporal PROPERTY regressions (Flips S4 vs Base) and flags incomplete temporal check', () => {
  const dir = mkTmp('temporal-reg');
  try {
    const flipsSrc = fs.readFileSync(path.resolve(here, 'liveness/Flips.tla'), 'utf8');
    fs.writeFileSync(path.join(dir, 'Flips.tla'), flipsSrc);
    fs.writeFileSync(path.join(dir, 's4.cfg'), 'SPECIFICATION S4\nPROPERTY P7\nCHECK_DEADLOCK FALSE\n');
    fs.writeFileSync(path.join(dir, 'base.cfg'), 'SPECIFICATION Base\nPROPERTY P7\nCHECK_DEADLOCK FALSE\n');

    const r = cli(
      ['diff', '-json', '-fail-on-regression', '-old-config', 's4.cfg', '-new-config', 'base.cfg', 'Flips.tla', 'Flips.tla'],
      dir,
    );
    assert.equal(r.code, 1, `expected exit 1 on temporal regression, got ${r.code}: ${r.out}\n${r.err}`);
    const j = JSON.parse(r.out);
    assert.equal(j.caveats.temporalChecked, true);
    assert.equal(j.safety.oldTemporalOk, true);
    assert.equal(j.safety.newTemporalOk, false);
    assert.equal(j.safety.temporalRegression, true);
    assert.equal(j.safety.temporalFixed, false);
    assert.equal(j.safety.newTemporalViolation.kind, 'liveness');
    assert.equal(j.safety.newTemporalViolation.name, 'P7');

    // Truncated graph with PROPERTY must report temporalChecked=false explicitly.
    const rTrunc = cli(
      ['diff', '-json', '-max-states', '3', '-old-config', 's4.cfg', '-new-config', 'base.cfg', 'Flips.tla', 'Flips.tla'],
      dir,
    );
    assert.equal(rTrunc.code, 0, rTrunc.out);
    const jTrunc = JSON.parse(rTrunc.out);
    assert.equal(jTrunc.caveats.temporalChecked, false);
    assert.ok(jTrunc.caveats.notes.some((n: string) => /temporal/i.test(n)));
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('diff: ignores lossy VIEW (Unkept VIEW NoLimit, Hidden VIEW V) and fails closed on truncated -max-states', () => {
  const dir = mkTmp('view-and-trunc');
  try {
    // 1) Unkept Gone vs Back with VIEW NoLimit on Back must still catch the refinement violation.
    const unkeptSrc = fs.readFileSync(path.resolve(here, 'liveness/Unkept.tla'), 'utf8');
    fs.writeFileSync(path.join(dir, 'Unkept.tla'), unkeptSrc);
    fs.writeFileSync(path.join(dir, 'gone.cfg'), 'SPECIFICATION Gone\nCHECK_DEADLOCK FALSE\n');
    fs.writeFileSync(path.join(dir, 'back_view.cfg'), 'SPECIFICATION Back\nVIEW NoLimit\nCHECK_DEADLOCK FALSE\n');
    fs.writeFileSync(path.join(dir, 'back.cfg'), 'SPECIFICATION Back\nCHECK_DEADLOCK FALSE\n');

    const rView = cli(
      ['diff', '-json', '-project', 'x', '-fail-on-regression', '-old-config', 'gone.cfg', '-new-config', 'back_view.cfg', 'Unkept.tla', 'Unkept.tla'],
      dir,
    );
    assert.equal(rView.code, 1, `expected exit 1 with VIEW NoLimit, got ${rView.code}: ${rView.out}\n${rView.err}`);
    const jView = JSON.parse(rView.out);
    assert.equal(jView.refinement.refinesOld, false);
    assert.equal(jView.refinement.status, 'violated');

    // 2) Truncated -max-states 2 on Unkept Gone vs Back must fail closed (never holds / exit 0).
    const rTrunc = cli(
      ['diff', '-json', '-project', 'x', '-fail-on-regression', '-max-states', '2', '-old-config', 'gone.cfg', '-new-config', 'back.cfg', 'Unkept.tla', 'Unkept.tla'],
      dir,
    );
    assert.equal(rTrunc.code, 1, `expected exit 1 on truncated refinement check, got ${rTrunc.code}: ${rTrunc.out}\n${rTrunc.err}`);
    const jTrunc = JSON.parse(rTrunc.out);
    assert.equal(jTrunc.refinement.refinesOld, false);
    assert.notEqual(jTrunc.refinement.status, 'holds');
    assert.equal(jTrunc.caveats.incompleteGraph, true);

    // 3) Identical Hidden.tla with VIEW V on old config must NOT emit spurious Up violations.
    const hiddenSrc = fs.readFileSync(path.resolve(here, 'liveness/Hidden.tla'), 'utf8');
    fs.writeFileSync(path.join(dir, 'Hidden.tla'), hiddenSrc);
    fs.writeFileSync(path.join(dir, 'hidden_view.cfg'), 'SPECIFICATION Spec\nVIEW V\nCHECK_DEADLOCK FALSE\n');
    fs.writeFileSync(path.join(dir, 'hidden_exact.cfg'), 'SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n');

    const rHidden = cli(
      ['diff', '-json', '-project', 'x', '-fail-on-regression', '-old-config', 'hidden_view.cfg', '-new-config', 'hidden_exact.cfg', 'Hidden.tla', 'Hidden.tla'],
      dir,
    );
    assert.equal(rHidden.code, 0, `expected exit 0 for identical Hidden.tla with VIEW V, got ${rHidden.code}: ${rHidden.out}\n${rHidden.err}`);
    const jHidden = JSON.parse(rHidden.out);
    assert.equal(jHidden.refinement.refinesOld, true);
    assert.equal(jHidden.refinement.status, 'holds');
    assert.equal(jHidden.refinement.refinementViolations.count, 0);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('diff: tracks TLCGet("level") during temporal PROPERTY checking (Levels PROPERTY P7)', () => {
  const dir = mkTmp('levels-temporal');
  try {
    const levelsSrc = fs.readFileSync(path.resolve(here, 'liveness/Levels.tla'), 'utf8');
    fs.writeFileSync(path.join(dir, 'Levels.tla'), levelsSrc);
    fs.writeFileSync(path.join(dir, 'old.cfg'), 'SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n');
    fs.writeFileSync(path.join(dir, 'new_p7.cfg'), 'SPECIFICATION Spec\nPROPERTY P7\nCHECK_DEADLOCK FALSE\n');

    // Confirm normal checker rejects Levels with PROPERTY P7 (exit 13).
    const rCheck = cli(['-config', 'new_p7.cfg', 'Levels.tla'], dir);
    assert.equal(rCheck.code, 13, `expected checker exit 13 on Levels P7, got ${rCheck.code}: ${rCheck.out}`);

    // diff must detect the same temporal violation and fail with exit 1 under -fail-on-regression.
    const rDiff = cli(
      ['diff', '-json', '-fail-on-regression', '-old-config', 'old.cfg', '-new-config', 'new_p7.cfg', 'Levels.tla', 'Levels.tla'],
      dir,
    );
    assert.equal(rDiff.code, 1, `expected diff exit 1 on Levels P7 regression, got ${rDiff.code}: ${rDiff.out}\n${rDiff.err}`);
    const j = JSON.parse(rDiff.out);
    assert.equal(j.caveats.temporalChecked, true);
    assert.equal(j.safety.oldTemporalOk, true);
    assert.equal(j.safety.newTemporalOk, false);
    assert.equal(j.safety.temporalRegression, true);
    assert.equal(j.safety.newTemporalViolation.kind, 'liveness');
    assert.equal(j.safety.newTemporalViolation.name, 'P7');
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('diff: truncated Old reports unknown (not spurious violated) while complete Old + truncated New reports genuine violated', () => {
  const dir = mkTmp('trunc-old-ring');
  try {
    const ringSrc = fs.readFileSync(path.resolve(here, 'liveness/Ring.tla'), 'utf8');
    fs.writeFileSync(path.join(dir, 'Ring.tla'), ringSrc);
    fs.writeFileSync(path.join(dir, 'n4.cfg'), 'CONSTANT N = 4\nSPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n');
    fs.writeFileSync(path.join(dir, 'n1.cfg'), 'CONSTANT N = 1\nSPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n');

    // Unbounded: New (N=1) refines Old (N=4) under -project y.
    const rFull = cli(
      ['diff', '-json', '-project', 'y', '-fail-on-regression', '-old-config', 'n4.cfg', '-new-config', 'n1.cfg', 'Ring.tla', 'Ring.tla'],
      dir,
    );
    assert.equal(rFull.code, 0, rFull.out);
    const jFull = JSON.parse(rFull.out);
    assert.equal(jFull.refinement.status, 'holds');
    assert.equal(jFull.refinement.refinesOld, true);

    // Truncated Old (-max-states 3): Old is incomplete, so missing Flip in Old must report status='unknown'
    // (NOT spurious 'violated') and still fail closed (exit 1) under -fail-on-regression.
    const rTruncOld = cli(
      ['diff', '-json', '-project', 'y', '-max-states', '3', '-fail-on-regression', '-old-config', 'n4.cfg', '-new-config', 'n1.cfg', 'Ring.tla', 'Ring.tla'],
      dir,
    );
    assert.equal(rTruncOld.code, 1, `expected exit 1 fail-closed on truncated Old, got ${rTruncOld.code}: ${rTruncOld.out}`);
    const jTruncOld = JSON.parse(rTruncOld.out);
    assert.equal(jTruncOld.caveats.oldComplete, false);
    assert.equal(jTruncOld.refinement.refinesOld, false);
    assert.equal(jTruncOld.refinement.status, 'unknown', `truncated Old must not report violated: ${rTruncOld.out}`);
    assert.equal(jTruncOld.refinement.refinementViolations.count, 0);

    // Complete Old (2 states) + truncated New (genuine violation within first 3 states) must report 'violated'.
    writeSpec(
      dir,
      'OldSmall',
      `---- MODULE OldSmall ----
EXTENDS Naturals
VARIABLES x
Init == x = 0
Inc == x < 1 /\\ x' = x + 1
Next == Inc
====
`,
      'INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n',
    );
    writeSpec(
      dir,
      'NewBig',
      `---- MODULE NewBig ----
EXTENDS Naturals
VARIABLES x
Init == x = 0
Inc == x < 10 /\\ x' = x + 1
Next == Inc
====
`,
      'INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n',
    );
    const rTruncNew = cli(
      ['diff', '-json', '-max-states', '3', '-fail-on-regression', 'OldSmall.tla', 'NewBig.tla'],
      dir,
    );
    assert.equal(rTruncNew.code, 1, rTruncNew.out);
    const jTruncNew = JSON.parse(rTruncNew.out);
    assert.equal(jTruncNew.caveats.oldComplete, true);
    assert.equal(jTruncNew.caveats.newComplete, false);
    assert.equal(jTruncNew.refinement.status, 'violated');
    assert.equal(jTruncNew.refinement.refinesOld, false);
    assert.ok(jTruncNew.refinement.refinementViolations.count >= 1);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});
