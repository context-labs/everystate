// Counterexample explanation (`everystate explain`) and structural trace diffs (`-difftrace`):
// recursive nested deltas, cone-of-influence slicing, backward-attractor causal pivot,
// automatic constant bound shrinking, and clean/truncated graph handling.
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
  return fs.mkdtempSync(path.join(os.tmpdir(), `everystate-explain-${prefix}-`));
}

function writeSpec(dir: string, name: string, tla: string, cfg: string) {
  fs.writeFileSync(path.join(dir, `${name}.tla`), tla);
  fs.writeFileSync(path.join(dir, `${name}.cfg`), cfg);
}

test('difftrace + explain: structural nested deltas for records, sets, and sequences', () => {
  const dir = mkTmp('difftrace');
  try {
    writeSpec(
      dir,
      'Nested',
      `---- MODULE Nested ----
EXTENDS Naturals, Sequences
VARIABLES rec, items, log, stable

Init ==
  /\\ rec = [status |-> "idle", meta |-> [count |-> 0, ok |-> TRUE]]
  /\\ items = {1, 2}
  /\\ log = <<"init">>
  /\\ stable = "constant"

Step1 ==
  /\\ rec.status = "idle"
  /\\ rec' = [rec EXCEPT !.status = "active", !.meta.count = 1]
  /\\ items' = (items \\ {1}) \\cup {3}
  /\\ log' = Append(log, "started")
  /\\ UNCHANGED stable

Step2 ==
  /\\ rec.status = "active"
  /\\ rec' = [rec EXCEPT !.meta.count = 2]
  /\\ log' = [log EXCEPT ![1] = "boot"]
  /\\ UNCHANGED <<items, stable>>

Next == Step1 \\/ Step2
Inv == rec.meta.count < 2
====
`,
      'INIT Init\nNEXT Next\nINVARIANT Inv\n',
    );

    // 1. Normal `everystate -difftrace` text mode: state 1 full, state 2+ delta only, no warning.
    const rText = cli(['-difftrace', 'Nested.tla'], dir);
    assert.equal(rText.code, 12, rText.out);
    assert.ok(!rText.out.includes('not supported'), `unexpected unsupported warning: ${rText.out}`);
    assert.ok(rText.out.includes('stable = "constant"'), 'state 1 should print stable in full');
    assert.ok(rText.out.includes('+{3}, -{1}'), `expected set delta in output:\n${rText.out}`);
    assert.ok(rText.out.includes('~status: "idle" -> "active"'), `expected record field delta:\n${rText.out}`);
    assert.ok(rText.out.includes('+[2] = "started"'), `expected sequence append delta:\n${rText.out}`);
    // State 2 should NOT mention unchanged variable `stable`.
    const state2Idx = rText.out.indexOf('State 2:');
    assert.ok(state2Idx > 0);
    assert.ok(!rText.out.slice(state2Idx).includes('stable'), 'unchanged variable should be omitted from delta states');

    // 2. Normal `everystate -difftrace -json` mode: includes `delta` per step.
    const rJson = cli(['-difftrace', '-json', 'Nested.tla'], dir);
    assert.equal(rJson.code, 12, rJson.out);
    const j = JSON.parse(rJson.out);
    assert.equal(j.status, 'invariant');
    assert.equal(j.name, 'Inv');
    assert.equal(j.trace.length, 3);
    assert.equal(j.trace[0].delta, null);
    assert.equal(j.trace[1].delta.stable, undefined);
    assert.equal(j.trace[1].delta.rec.kind, 'record');
    assert.deepEqual(j.trace[1].delta.rec.changed.status, { kind: 'changed', from: '"idle"', to: '"active"' });
    assert.equal(j.trace[1].delta.rec.changed.meta.kind, 'record');
    assert.deepEqual(j.trace[1].delta.rec.changed.meta.changed.count, { kind: 'changed', from: '0', to: '1' });
    assert.deepEqual(j.trace[1].delta.items, { kind: 'set', added: ['3'], removed: ['1'] });
    assert.equal(j.trace[1].delta.log.kind, 'sequence');
    assert.deepEqual(j.trace[1].delta.log.added, [{ index: 2, value: '"started"' }]);

    assert.equal(j.trace[2].delta.items, undefined);
    assert.equal(j.trace[2].delta.log.kind, 'sequence');
    assert.deepEqual(j.trace[2].delta.log.changed, [
      { index: 1, diff: { kind: 'changed', from: '"init"', to: '"boot"' } },
    ]);

    // 3. `everystate explain -json` carries the same nested deltas.
    const rExp = cli(['explain', '-json', 'Nested.tla'], dir);
    assert.equal(rExp.code, 12, rExp.out);
    const ej = JSON.parse(rExp.out);
    assert.equal(ej.status, 'invariant');
    assert.equal(ej.trace[1].delta.rec.changed.meta.changed.count.to, '1');
    assert.deepEqual(ej.trace[1].delta.items, { kind: 'set', added: ['3'], removed: ['1'] });
    assert.deepEqual(ej.trace[2].delta.log.changed, [
      { index: 1, diff: { kind: 'changed', from: '"init"', to: '"boot"' } },
    ]);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('explain: cone-of-influence (COI) slicing filters irrelevant noise variables and steps', () => {
  const dir = mkTmp('coi');
  try {
    // BreakX requires y = 1 and TLCGet("level") >= 3, forcing the shortest counterexample
    // to include a pure noise-only BumpNoise step in addition to StepY and BreakX.
    // StepY also increments noise as an independent conjunct, while Inv only reads x.
    writeSpec(
      dir,
      'CoiSpec',
      `---- MODULE CoiSpec ----
EXTENDS Naturals, TLC
VARIABLES x, y, noise

Init == x = 0 /\\ y = 0 /\\ noise = 0

BumpNoise ==
  /\\ noise < 3
  /\\ noise' = noise + 1
  /\\ UNCHANGED <<x, y>>

StepY ==
  /\\ y = 0
  /\\ y' = 1
  /\\ noise' = noise + 1
  /\\ UNCHANGED x

BreakX ==
  /\\ y = 1
  /\\ TLCGet("level") >= 3
  /\\ x' = y + 10
  /\\ UNCHANGED <<y, noise>>

Next == BumpNoise \\/ StepY \\/ BreakX
Inv == x < 10
====
`,
      'INIT Init\nNEXT Next\nINVARIANT Inv\n',
    );

    const r = cli(['explain', '-json', 'CoiSpec.tla'], dir);
    assert.equal(r.code, 12, r.out);
    const j = JSON.parse(r.out);
    assert.equal(j.status, 'invariant');
    assert.equal(j.name, 'Inv');
    assert.deepEqual(j.slice.seedVars, ['x']);
    assert.deepEqual(j.slice.relevantVars, ['x', 'y']);
    assert.deepEqual(j.slice.irrelevantVars, ['noise']);

    const byVar = Object.fromEntries(j.slice.variables.map((v: any) => [v.name, v]));
    assert.equal(byVar.x.relevant, true);
    assert.equal(byVar.y.relevant, true);
    assert.equal(byVar.noise.relevant, false);

    // Trace must contain at least one noise-only BumpNoise step tagged `relevant: false`,
    // while StepY and BreakX are tagged `relevant: true`.
    const bumpSteps = j.trace.filter((t: any) => t.baseAction === 'BumpNoise');
    assert.ok(bumpSteps.length >= 1, `expected BumpNoise step in trace: ${JSON.stringify(j.trace)}`);
    for (const s of bumpSteps) {
      assert.equal(s.relevant, false, 'BumpNoise should be marked irrelevant');
    }
    const stepY = j.trace.find((t: any) => t.baseAction === 'StepY');
    const breakX = j.trace.find((t: any) => t.baseAction === 'BreakX');
    assert.equal(stepY?.relevant, true, 'StepY must be relevant');
    assert.equal(breakX?.relevant, true, 'BreakX must be relevant');
    assert.ok(j.slice.relevantSteps < j.slice.totalSteps);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('explain: backward-attractor causal pivot pinpoints point of no return and safe alternatives', () => {
  const dir = mkTmp('pivot');
  try {
    writeSpec(
      dir,
      'PivotSpec',
      `---- MODULE PivotSpec ----
EXTENDS Naturals
VARIABLES mode, step

Init ==
  /\\ mode = "start"
  /\\ step = 0

CommitBad ==
  /\\ mode = "start"
  /\\ mode' = "bad"
  /\\ step' = 1

AdvanceBad ==
  /\\ mode = "bad"
  /\\ step < 3
  /\\ step' = step + 1
  /\\ UNCHANGED mode

TakeSafe ==
  /\\ mode = "start"
  /\\ mode' = "safe"
  /\\ UNCHANGED step

StaySafe ==
  /\\ mode = "safe"
  /\\ UNCHANGED <<mode, step>>

Next == CommitBad \\/ AdvanceBad \\/ TakeSafe \\/ StaySafe
Inv == step < 3
====
`,
      'INIT Init\nNEXT Next\nINVARIANT Inv\n',
    );

    const r = cli(['explain', '-json', 'PivotSpec.tla'], dir);
    assert.equal(r.code, 12, r.out);
    const j = JSON.parse(r.out);

    assert.equal(j.status, 'invariant');
    assert.equal(j.name, 'Inv');
    assert.equal(j.graphComplete, true);
    // Trace: 0 (start,0) -> 1 CommitBad (bad,1) -> 2 AdvanceBad (bad,2) -> 3 AdvanceBad (bad,3 violates Inv)
    assert.equal(j.trace.length, 4);
    assert.equal(j.trace[0].doomed, false);
    assert.equal(j.trace[1].doomed, true);
    assert.equal(j.trace[2].doomed, true);
    assert.equal(j.trace[3].doomed, true);

    assert.equal(j.pivotStep, 1);
    assert.equal(j.pivot.pivotStep, 1);
    assert.equal(j.pivot.fromStep, 0);
    assert.equal(j.pivot.toStep, 1);
    assert.equal(j.pivot.baseAction, 'CommitBad');
    assert.equal(j.pivot.stepsBeforeViolation, 2);

    const safeNames = j.pivot.safeAlternatives.map((a: any) => a.baseAction);
    assert.ok(safeNames.includes('TakeSafe'), `expected TakeSafe in safeAlternatives: ${JSON.stringify(safeNames)}`);
    assert.ok(!safeNames.includes('CommitBad'), 'CommitBad must not be listed as safe');

    // Also verify human text output mentions pivot and safe alternative.
    const rText = cli(['explain', 'PivotSpec.tla'], dir);
    assert.equal(rText.code, 12, rText.out);
    assert.ok(rText.out.includes('CommitBad'));
    assert.ok(rText.out.includes('TakeSafe'));
    assert.ok(rText.out.includes('[RELEVANT, PIVOT, DOOMED]'));
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('explain: reports pivotStep 0 when initial state is already doomed', () => {
  const dir = mkTmp('initdoomed');
  try {
    writeSpec(
      dir,
      'AlwaysBad',
      `---- MODULE AlwaysBad ----
EXTENDS Naturals
VARIABLES x

Init == x = 0
Inc == x < 2 /\\ x' = x + 1
Next == Inc
Inv == x < 2
====
`,
      'INIT Init\nNEXT Next\nINVARIANT Inv\n',
    );

    const r = cli(['explain', '-json', 'AlwaysBad.tla'], dir);
    assert.equal(r.code, 12, r.out);
    const j = JSON.parse(r.out);
    assert.equal(j.status, 'invariant');
    assert.equal(j.graphComplete, true);
    assert.equal(j.pivotStep, 0);
    assert.equal(j.pivot.pivotStep, 0);
    assert.equal(j.trace[0].doomed, true);
    assert.equal(j.pivot.safeAlternatives.length, 0);
    assert.ok(j.pivot.reason.includes('initial state is already doomed'));
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('explain -shrink: shrinks integer and set CONSTANTS via isolated subprocesses and cleans up temp files', () => {
  const dir = mkTmp('shrink');
  try {
    writeSpec(
      dir,
      'QuorumBug',
      `---- MODULE QuorumBug ----
EXTENDS Naturals, FiniteSets
CONSTANTS N, Nodes
VARIABLES voted, round

Init ==
  /\\ voted = {}
  /\\ round = 0

Vote(p) ==
  /\\ p \\notin voted
  /\\ voted' = voted \\cup {p}
  /\\ round' = round

Bump ==
  /\\ round < N
  /\\ round' = round + 1
  /\\ UNCHANGED voted

Next == (\\E p \\in Nodes : Vote(p)) \\/ Bump

\\* Violation needs at least 2 distinct nodes in voted AND round >= 2 (so minimal is N = 2, Nodes = {n1, n2}).
Inv == ~(Cardinality(voted) >= 2 /\\ round >= 2)
====
`,
      'INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANTS\n  N = 4\n  Nodes = {n1, n2, n3, n4}\n',
    );

    const r = cli(['explain', '-shrink', '-json', 'QuorumBug.tla'], dir);
    assert.equal(r.code, 12, r.out);
    const j = JSON.parse(r.out);

    assert.equal(j.status, 'invariant');
    assert.equal(j.name, 'Inv');
    assert.equal(j.shrunk, true);
    assert.equal(j.originalConstants.N, '4');
    assert.equal(j.originalConstants.Nodes, '{n1, n2, n3, n4}');
    assert.equal(j.shrunkConstants.N, '2');
    assert.equal(j.shrunkConstants.Nodes, '{n1, n2}');
    assert.ok(Array.isArray(j.shrunkTrace) && j.shrunkTrace.length > 0, 'expected non-empty shrunkTrace');
    assert.ok(Array.isArray(j.shrinkAttempts) && j.shrinkAttempts.length >= 2, 'expected shrinkAttempts');

    // Verify all temporary shrink config files were cleaned up.
    const leftover = fs.readdirSync(dir).filter((f) => f.includes('everystate-shrink'));
    assert.deepEqual(leftover, [], `temporary shrink files left behind: ${JSON.stringify(leftover)}`);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('explain: clean spec exits 0 with status ok and truncated graph sets graphComplete false', () => {
  const dir = mkTmp('clean');
  try {
    writeSpec(
      dir,
      'CleanSpec',
      `---- MODULE CleanSpec ----
EXTENDS Naturals
VARIABLES x

Init == x = 0
Inc == x' = (x + 1) % 4
Next == Inc
Inv == x < 4
====
`,
      'INIT Init\nNEXT Next\nINVARIANT Inv\n',
    );

    const rOk = cli(['explain', '-json', 'CleanSpec.tla'], dir);
    assert.equal(rOk.code, 0, rOk.out);
    const jOk = JSON.parse(rOk.out);
    assert.equal(jOk.status, 'ok');
    assert.equal(jOk.graphComplete, true);
    assert.equal(jOk.stats.distinct, 4);

    // Truncated graph with -max-states 2 should report graphComplete: false.
    const rTrunc = cli(['explain', '-max-states', '2', '-json', 'CleanSpec.tla'], dir);
    assert.equal(rTrunc.code, 0, rTrunc.out);
    const jTrunc = JSON.parse(rTrunc.out);
    assert.equal(jTrunc.status, 'ok');
    assert.equal(jTrunc.graphComplete, false);
    assert.ok(jTrunc.caveats.length >= 1);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('explain: backward attractor excludes deadlocking alternatives when deadlock checking is enabled', () => {
  const dir = mkTmp('pivot-deadlock');
  try {
    // Reproduces V.tla + Inv4:
    // From (x=0, y=0):
    //   A -> (x=1, y=0) -> B -> (x=2, y=0) violates Inv4 (x < 2)
    //   C -> (x=4, y=0) has NO outgoing transition (deadlocks!)
    //   Wait: also test a variant where a genuine Safe loop exists alongside C.
    writeSpec(
      dir,
      'V',
      `---- MODULE V ----
EXTENDS Naturals
VARIABLES x, y

Init == x = 0 /\\ y = 0

A == x = 0 /\\ y = 0 /\\ x' = 1 /\\ y' = 0
B == x = 1 /\\ y = 0 /\\ x' = 2 /\\ y' = 1
C == x = 0 /\\ y = 0 /\\ x' = 4 /\\ y' = 0

Next == A \\/ B \\/ C
Inv4 == y < 1
====
`,
      'INIT Init\nNEXT Next\nINVARIANT Inv4\n',
    );

    // With deadlock checking enabled (default): C -> (x=4, y=0) deadlocks, so it is NOT a safe alternative!
    // Every path from Init either violates Inv4 or deadlocks -> Init is doomed (pivotStep = 0), no safeAlternatives.
    const rDead = cli(['explain', '-json', 'V.tla'], dir);
    assert.ok(rDead.code === 11 || rDead.code === 12, rDead.out);
    const jDead = JSON.parse(rDead.out);
    const badAlts = jDead.pivot.safeAlternatives.map((a: any) => a.baseAction);
    assert.ok(!badAlts.includes('C'), `deadlocking action C must not be recommended as safe: ${JSON.stringify(jDead.pivot)}`);
    assert.equal(jDead.pivotStep, 0);

    // With -deadlock (deadlock checking disabled): C is legitimate termination, so C IS a safe alternative!
    const rNoDead = cli(['explain', '-deadlock', '-json', 'V.tla'], dir);
    assert.equal(rNoDead.code, 12, rNoDead.out);
    const jNoDead = JSON.parse(rNoDead.out);
    const noDeadAlts = jNoDead.pivot.safeAlternatives.map((a: any) => a.baseAction);
    assert.ok(noDeadAlts.includes('C'), `with -deadlock, C should be a safe alternative: ${JSON.stringify(jNoDead.pivot)}`);

    // Variant with a genuine non-deadlocking Safe action alongside deadlocking C:
    // Pivot is step 1 (A), safeAlternatives must include Safe and exclude C.
    writeSpec(
      dir,
      'VWithSafe',
      `---- MODULE VWithSafe ----
EXTENDS Naturals
VARIABLES x, y

Init == x = 0 /\\ y = 0

A == x = 0 /\\ y = 0 /\\ x' = 1 /\\ y' = 0
B == x = 1 /\\ y = 0 /\\ x' = 2 /\\ y' = 1
C == x = 0 /\\ y = 0 /\\ x' = 4 /\\ y' = 0
Safe == x = 0 /\\ y = 0 /\\ x' = 3 /\\ y' = 0
LoopSafe == x = 3 /\\ y = 0 /\\ UNCHANGED <<x, y>>

Next == A \\/ B \\/ C \\/ Safe \\/ LoopSafe
Inv4 == y < 1
====
`,
      'INIT Init\nNEXT Next\nINVARIANT Inv4\n',
    );
    const rMixed = cli(['explain', '-json', 'VWithSafe.tla'], dir);
    assert.ok(rMixed.code === 11 || rMixed.code === 12, rMixed.out);
    const jMixed = JSON.parse(rMixed.out);
    if (jMixed.status === 'invariant') {
      const mixedAlts = jMixed.pivot.safeAlternatives.map((a: any) => a.baseAction);
      assert.ok(mixedAlts.includes('Safe'), `expected Safe in safeAlternatives: ${JSON.stringify(mixedAlts)}`);
      assert.ok(!mixedAlts.includes('C'), `deadlocking C must be excluded from safeAlternatives: ${JSON.stringify(mixedAlts)}`);
    }
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('explain: backward attractor excludes action-property violating continuations on invariant violation', () => {
  const dir = mkTmp('pivot-ap');
  try {
    const vSpec = path.resolve(here, 'coverage/V.tla');
    const cfgPath = path.join(dir, 'V.inv4.ap.cfg');
    fs.writeFileSync(cfgPath, 'INIT Init\nNEXT NextS\nINVARIANT Inv4\nPROPERTY APseen\n');

    const r = cli(['explain', '-json', '-config', cfgPath, vSpec], dir);
    assert.equal(r.code, 12, r.out + r.err);
    const j = JSON.parse(r.out);
    assert.equal(j.status, 'invariant');
    assert.equal(j.name, 'Inv4');
    // From (2,0), every continuation either enters (3,1) -> Inv4 violation, (4,0) -> deadlock,
    // or (3,0) -> (4,0) deadlock / (5,0) -> (2,0) violating APseen. Thus Init is already doomed.
    assert.equal(j.pivotStep, 0, `expected pivotStep 0, got: ${JSON.stringify(j.pivot)}`);
    assert.deepEqual(j.pivot.safeAlternatives, []);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('explain -shrink: records exact matching child exit codes for invariant (12) and deadlock (11)', () => {
  const dir = mkTmp('shrink-exit');
  try {
    writeSpec(
      dir,
      'DeadShrink',
      `---- MODULE DeadShrink ----
EXTENDS Naturals
CONSTANT N
VARIABLE x
Init == x = 0
Next == x < N /\\ x' = x + 1
====
`,
      'INIT Init\nNEXT Next\nCONSTANT N = 4\n',
    );
    const r = cli(['explain', '-shrink', '-json', 'DeadShrink.tla'], dir);
    assert.equal(r.code, 11, r.out + r.err);
    const j = JSON.parse(r.out);
    assert.equal(j.status, 'deadlock');
    assert.equal(j.shrunk, true);
    assert.equal(j.shrunkConstants.N, '1');
    const reproAttempts = j.shrinkAttempts.filter((a: any) => a.reproduced);
    assert.ok(reproAttempts.length >= 1);
    for (const a of reproAttempts) {
      assert.equal(a.exitCode, 11);
      assert.equal(a.status, 'deadlock');
    }
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});
