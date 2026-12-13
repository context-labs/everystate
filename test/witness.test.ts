// Targeted reachability and covering witness synthesis (`everystate witness`):
// -pred in root module scope without editing .tla/.cfg, -avoid routing and exit 20,
// -faults layered 0-1 BFS (fault count before hop count), -k N multi-witness ordering,
// -cover-actions / -cover-edges minimal covering suites with -out DIR + conform round-trip,
// VIEW / SYMMETRY concrete witness materialization, -noinvariants, text/JSON output, and exit codes.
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
  return fs.mkdtempSync(path.join(os.tmpdir(), `everystate-witness-${prefix}-`));
}

function writeSpec(dir: string, name: string, tla: string, cfg: string) {
  fs.writeFileSync(path.join(dir, `${name}.tla`), tla);
  fs.writeFileSync(path.join(dir, `${name}.cfg`), cfg);
}

function assertAllConform(dir: string, specFile: string, outDir: string, expectedCount: number, cfgFile?: string) {
  const files = fs
    .readdirSync(outDir)
    .filter((f) => f.endsWith('.jsonl'))
    .sort();
  assert.equal(files.length, expectedCount, `expected ${expectedCount} JSONL witnesses in ${outDir}, got ${files.length}`);
  for (const f of files) {
    const tracePath = path.join(outDir, f);
    const args = ['conform', '-json', '-trace', tracePath];
    if (cfgFile) args.push('-config', cfgFile);
    args.push(specFile);
    const r = cli(args, dir);
    assert.equal(r.code, 0, `witness ${f} failed conform (exit ${r.code}): ${r.out}\n${fs.readFileSync(tracePath, 'utf8')}`);
    const j = JSON.parse(r.out);
    assert.equal(j.status, 'conforms', `witness ${f} did not conform: ${r.out}`);
  }
}

test('witness: -pred uses root variables, CONSTANTS, EXTENDS, LOCAL defs, and nested submodules without touching files', () => {
  const dir = mkTmp('pred');
  try {
    const tla = `Prelude prose before root module
---- MODULE ScopeSpec ----
EXTENDS Naturals
CONSTANTS Limit
VARIABLES x, phase

\\* ==== comment with fake end marker
(* block comment (* nested ==== *) ==== *)
Marker == "===="

---- MODULE NestedHelper ----
Double(n) == n + n
====

LOCAL IsGoal == phase = "done" /\\ x = Limit

Init == x = 0 /\\ phase = "init"
Step == phase = "init" /\\ x < Limit /\\ x' = x + 1 /\\ phase' = IF x + 1 = Limit THEN "done" ELSE "init"
Next == Step
====
Trailing prose after module
`;
    const cfg = `CONSTANTS Limit = 3
INIT Init
NEXT Next
`;
    writeSpec(dir, 'ScopeSpec', tla, cfg);
    const outDir = path.join(dir, 'out');

    const r = cli(['witness', '-json', '-pred', 'IsGoal /\\ x >= 3 \\* inline comment', '-out', outDir, 'ScopeSpec.tla'], dir);
    assert.equal(r.code, 0, `expected exit 0, got ${r.code}: ${r.out}`);

    // Verify .tla and .cfg on disk were never modified.
    assert.equal(fs.readFileSync(path.join(dir, 'ScopeSpec.tla'), 'utf8'), tla);
    assert.equal(fs.readFileSync(path.join(dir, 'ScopeSpec.cfg'), 'utf8'), cfg);

    const j = JSON.parse(r.out);
    assert.equal(j.schemaVersion, 1);
    assert.equal(j.status, 'found');
    assert.equal(j.spec, 'ScopeSpec');
    assert.equal(j.mode, 'pred');
    assert.equal(j.witnessCount, 1);
    assert.equal(j.witnesses.length, 1);

    const w = j.witnesses[0];
    assert.equal(w.id, 'witness_001');
    assert.equal(w.kind, 'pred');
    assert.equal(w.faults, 0);
    assert.equal(w.hops, 3);
    assert.equal(w.length, 4);
    assert.deepEqual(w.faultSteps, []);
    assert.equal(w.steps[0].state.x, 0);
    assert.equal(w.steps[3].state.x, 3);
    assert.equal(w.steps[3].state.phase, 'done');
    assert.ok(w.file && w.file.endsWith('witness_001.jsonl'));

    assertAllConform(dir, 'ScopeSpec.tla', outDir, 1);

    // Initial state matching -pred directly (0 hops, length 1).
    const outInit = path.join(dir, 'out_init');
    const r0 = cli(['witness', '-json', '-pred', 'x = 0 /\\ phase = "init"', '-out', outInit, 'ScopeSpec.tla'], dir);
    assert.equal(r0.code, 0, r0.out);
    const j0 = JSON.parse(r0.out);
    assert.equal(j0.witnesses[0].hops, 0);
    assert.equal(j0.witnesses[0].length, 1);
    assertAllConform(dir, 'ScopeSpec.tla', outInit, 1);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('witness: -avoid routes around forbidden states and returns exit 20 when blocked or unreachable', () => {
  const dir = mkTmp('avoid');
  try {
    writeSpec(
      dir,
      'Detour',
      `---- MODULE Detour ----
EXTENDS Naturals
VARIABLES node

Init == node = "start"

\\* Short 2-hop path through "danger": start -> danger -> goal
GoDanger == node = "start" /\\ node' = "danger"
FromDanger == node = "danger" /\\ node' = "goal"

\\* Longer 4-hop safe path: start -> s1 -> s2 -> s3 -> goal
GoS1 == node = "start" /\\ node' = "s1"
GoS2 == node = "s1" /\\ node' = "s2"
GoS3 == node = "s2" /\\ node' = "s3"
FromS3 == node = "s3" /\\ node' = "goal"

Next == GoDanger \\/ FromDanger \\/ GoS1 \\/ GoS2 \\/ GoS3 \\/ FromS3
====
`,
      `INIT Init
NEXT Next
`,
    );

    // Without -avoid: takes 2-hop path through "danger".
    const rShort = cli(['witness', '-json', '-pred', 'node = "goal"', 'Detour.tla'], dir);
    assert.equal(rShort.code, 0, rShort.out);
    const jShort = JSON.parse(rShort.out);
    assert.equal(jShort.witnesses[0].hops, 2);
    assert.deepEqual(
      jShort.witnesses[0].steps.map((s: any) => s.state.node),
      ['start', 'danger', 'goal'],
    );

    // With -avoid: must route around "danger" via 4-hop safe path.
    const outSafe = path.join(dir, 'out_safe');
    const rSafe = cli(
      ['witness', '-json', '-pred', 'node = "goal"', '-avoid', 'node = "danger"', '-out', outSafe, 'Detour.tla'],
      dir,
    );
    assert.equal(rSafe.code, 0, rSafe.out);
    const jSafe = JSON.parse(rSafe.out);
    assert.equal(jSafe.graph.avoidedStates, 1);
    assert.equal(jSafe.witnesses[0].hops, 4);
    assert.deepEqual(
      jSafe.witnesses[0].steps.map((s: any) => s.state.node),
      ['start', 's1', 's2', 's3', 'goal'],
    );
    assertAllConform(dir, 'Detour.tla', outSafe, 1);

    // Blocking both paths yields exit 20 (unreachable).
    const rBlocked = cli(
      ['witness', '-json', '-pred', 'node = "goal"', '-avoid', 'node \\in {"danger", "s2"}', 'Detour.tla'],
      dir,
    );
    assert.equal(rBlocked.code, 20, `expected exit 20 when blocked, got ${rBlocked.code}: ${rBlocked.out}`);
    const jBlocked = JSON.parse(rBlocked.out);
    assert.equal(jBlocked.status, 'unreachable');
    assert.equal(jBlocked.witnessCount, 0);

    // Unreachable predicate yields exit 20.
    const rImposs = cli(['witness', '-json', '-pred', 'node = "nonexistent"', 'Detour.tla'], dir);
    assert.equal(rImposs.code, 20, `expected exit 20 for impossible pred, got ${rImposs.code}: ${rImposs.out}`);
    assert.equal(JSON.parse(rImposs.out).status, 'unreachable');
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('witness: -faults layered 0-1 BFS prefers 0-fault or 1-fault longer paths over 2-fault shorter paths', () => {
  const dir = mkTmp('faults');
  try {
    writeSpec(
      dir,
      'FaultRoutes',
      `---- MODULE FaultRoutes ----
EXTENDS Naturals
CONSTANTS Nodes
VARIABLES pos

Init == pos = "init"

\\* Route A: 2 hops, 2 faults (init -> f1 -> goal)
CrashA(n) == pos = "init" /\\ n = "a" /\\ pos' = "f1"
DropB     == pos = "f1" /\\ pos' = "goal"

\\* Route B: 4 hops, 1 fault (init -> b1 -> b2 -> b3 -> goal)
StepB1    == pos = "init" /\\ pos' = "b1"
StepB2    == pos = "b1" /\\ pos' = "b2"
CrashB(n) == pos = "b2" /\\ n = "b" /\\ pos' = "b3"
FinishB   == pos = "b3" /\\ pos' = "goal"

\\* Route C: 5 hops, 0 faults (init -> c1 -> c2 -> c3 -> c4 -> goal)
StepC1    == pos = "init" /\\ pos' = "c1"
StepC2    == pos = "c1" /\\ pos' = "c2"
StepC3    == pos = "c2" /\\ pos' = "c3"
StepC4    == pos = "c3" /\\ pos' = "c4"
FinishC   == pos = "c4" /\\ pos' = "goal"

Next ==
  \\/ \\E n \\in Nodes : CrashA(n)
  \\/ DropB
  \\/ StepB1 \\/ StepB2
  \\/ \\E n \\in Nodes : CrashB(n)
  \\/ FinishB
  \\/ StepC1 \\/ StepC2 \\/ StepC3 \\/ StepC4 \\/ FinishC
====
`,
      `CONSTANTS Nodes = {"a", "b"}
INIT Init
NEXT Next
`,
    );

    // Without -faults: shortest hop path wins (Route A: 2 hops).
    const rPlain = cli(['witness', '-json', '-pred', 'pos = "goal"', 'FaultRoutes.tla'], dir);
    assert.equal(rPlain.code, 0, rPlain.out);
    const jPlain = JSON.parse(rPlain.out);
    assert.equal(jPlain.witnesses[0].hops, 2);
    assert.equal(jPlain.witnesses[0].faults, 0);

    // With -faults (matching parameterized CrashA/CrashB by part_name and DropB):
    // 0-fault 5-hop Route C must beat 1-fault 4-hop Route B and 2-fault 2-hop Route A!
    const outZero = path.join(dir, 'out_zero');
    const rZero = cli(
      ['witness', '-json', '-pred', 'pos = "goal"', '-faults', 'CrashA,CrashB,DropB', '-out', outZero, 'FaultRoutes.tla'],
      dir,
    );
    assert.equal(rZero.code, 0, rZero.out);
    const jZero = JSON.parse(rZero.out);
    assert.equal(jZero.witnesses[0].faults, 0);
    assert.equal(jZero.witnesses[0].hops, 5);
    assert.deepEqual(jZero.witnesses[0].faultSteps, []);
    assert.deepEqual(
      jZero.witnesses[0].steps.map((s: any) => s.state.pos),
      ['init', 'c1', 'c2', 'c3', 'c4', 'goal'],
    );
    assertAllConform(dir, 'FaultRoutes.tla', outZero, 1);

    // Avoid Route C: now 1-fault 4-hop Route B must beat 2-fault 2-hop Route A!
    const outOne = path.join(dir, 'out_one');
    const rOne = cli(
      [
        'witness',
        '-json',
        '-pred', 'pos = "goal"',
        '-avoid', 'pos = "c1"',
        '-faults', 'CrashA,CrashB,DropB',
        '-out', outOne,
        'FaultRoutes.tla',
      ],
      dir,
    );
    assert.equal(rOne.code, 0, rOne.out);
    const jOne = JSON.parse(rOne.out);
    assert.equal(jOne.witnesses[0].faults, 1);
    assert.equal(jOne.witnesses[0].hops, 4);
    assert.deepEqual(jOne.witnesses[0].faultSteps, [3]);
    assert.equal(jOne.witnesses[0].steps[3].action, 'CrashB');
    assert.deepEqual(jOne.witnesses[0].steps[3].params, ['b']);
    assertAllConform(dir, 'FaultRoutes.tla', outOne, 1);

    // Check human-readable text output marks [FAULT] and contains zero em dashes.
    const rText = cli(
      [
        'witness',
        '-pred', 'pos = "goal"',
        '-avoid', 'pos = "c1"',
        '-faults', 'CrashA,CrashB,DropB',
        'FaultRoutes.tla',
      ],
      dir,
    );
    assert.equal(rText.code, 0, rText.out);
    assert.ok(rText.out.includes('CrashB("b") [FAULT]'), `expected [FAULT] marker in text output:\n${rText.out}`);
    assert.ok(!rText.out.includes('\u2014'), 'text output must not contain em dashes');
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('witness: -k N returns multiple distinct target witnesses sorted by (faults, length, targetStateId)', () => {
  const dir = mkTmp('multi-k');
  try {
    writeSpec(
      dir,
      'MultiTarget',
      `---- MODULE MultiTarget ----
EXTENDS Naturals
VARIABLES x, tag

Init == x = 0 /\\ tag = "none"

FastFault == x = 0 /\\ x' = 10 /\\ tag' = "hit"
Clean1    == x = 0 /\\ x' = 1 /\\ tag' = "mid"
Clean2    == x = 1 /\\ x' = 2 /\\ tag' = "hit"
Clean3    == x = 2 /\\ x' = 3 /\\ tag' = "hit"
Clean4    == x = 3 /\\ x' = 4 /\\ tag' = "hit"

Next == FastFault \\/ Clean1 \\/ Clean2 \\/ Clean3 \\/ Clean4
====
`,
      `INIT Init
NEXT Next
`,
    );

    const outDir = path.join(dir, 'out_k');
    const r = cli(
      ['witness', '-json', '-pred', 'tag = "hit"', '-faults', 'FastFault', '-k', '3', '-out', outDir, 'MultiTarget.tla'],
      dir,
    );
    assert.equal(r.code, 0, r.out);
    const j = JSON.parse(r.out);
    assert.equal(j.graph.matchingStates, 4);
    assert.equal(j.witnessCount, 3);

    // All three 0-fault targets (hops 2, 3, 4) must come before the 1-fault target (hops 1).
    assert.deepEqual(
      j.witnesses.map((w: any) => [w.faults, w.hops, w.steps[w.steps.length - 1].state.x]),
      [
        [0, 2, 2],
        [0, 3, 3],
        [0, 4, 4],
      ],
    );
    const sids = new Set(j.witnesses.map((w: any) => w.targetStateId));
    assert.equal(sids.size, 3);
    assertAllConform(dir, 'MultiTarget.tla', outDir, 3);

    // With -k 10, all 4 distinct targets are returned with the 1-fault target last.
    const rAll = cli(
      ['witness', '-json', '-pred', 'tag = "hit"', '-faults', 'FastFault', '-k', '10', 'MultiTarget.tla'],
      dir,
    );
    assert.equal(rAll.code, 0, rAll.out);
    const jAll = JSON.parse(rAll.out);
    assert.equal(jAll.witnessCount, 4);
    assert.equal(jAll.witnesses[3].faults, 1);
    assert.equal(jAll.witnesses[3].hops, 1);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('witness: -cover-actions and -cover-edges synthesize minimal suites and every JSONL passes conform', () => {
  const dir = mkTmp('cover');
  try {
    writeSpec(
      dir,
      'Order',
      `---- MODULE Order ----
EXTENDS Naturals
VARIABLES status, paid, count

Init ==
  /\\ status = "idle"
  /\\ paid = FALSE
  /\\ count = 0

Open ==
  /\\ status = "idle"
  /\\ status' = "open"
  /\\ UNCHANGED <<paid, count>>

Pay ==
  /\\ status = "open"
  /\\ paid = FALSE
  /\\ status' = "paid"
  /\\ paid' = TRUE
  /\\ count' = count + 1

Close ==
  /\\ status = "paid"
  /\\ status' = "closed"
  /\\ UNCHANGED <<paid, count>>

Cancel ==
  /\\ status = "open"
  /\\ status' = "cancelled"
  /\\ UNCHANGED <<paid, count>>

Ping ==
  /\\ status = "open"
  /\\ UNCHANGED <<status, paid, count>>

DeadAdmin ==
  /\\ status = "impossible"
  /\\ status' = "closed"
  /\\ UNCHANGED <<paid, count>>

Next == Open \\/ Pay \\/ Close \\/ Cancel \\/ Ping \\/ DeadAdmin
TypeOK == status \\in {"idle", "open", "paid", "closed", "cancelled"} /\\ paid \\in BOOLEAN /\\ count \\in 0..2
====
`,
      `INIT Init
NEXT Next
INVARIANT TypeOK
`,
    );

    // 1) -cover-actions: 5 reachable actions (Open, Pay, Close, Cancel, Ping; DeadAdmin unreachable).
    // Minimal greedy set cover needs only 3 traces: [Open,Pay,Close], [Open,Cancel], [Open,Ping].
    const outAct = path.join(dir, 'out_actions');
    const rAct = cli(['witness', '-json', '-cover-actions', '-out', outAct, 'Order.tla'], dir);
    assert.equal(rAct.code, 0, rAct.out);
    const jAct = JSON.parse(rAct.out);
    assert.equal(jAct.status, 'found');
    assert.equal(jAct.mode, 'cover-actions');
    assert.equal(jAct.graph.actionsTotal, 6);
    assert.equal(jAct.graph.actionsReachable, 5);
    assert.equal(jAct.coverage.actions.covered, 5);
    assert.equal(jAct.coverage.actions.total, 5);
    assert.equal(jAct.witnessCount, 3, `expected 3 minimal action-covering traces, got ${jAct.witnessCount}`);
    assertAllConform(dir, 'Order.tla', outAct, 3);

    // 2) -cover-edges: 5 reachable transitions covered in 3 minimal traces.
    const outEdges = path.join(dir, 'out_edges');
    const rEdges = cli(['witness', '-json', '-cover-edges', '-out', outEdges, 'Order.tla'], dir);
    assert.equal(rEdges.code, 0, rEdges.out);
    const jEdges = JSON.parse(rEdges.out);
    assert.equal(jEdges.status, 'found');
    assert.equal(jEdges.mode, 'cover-edges');
    assert.equal(jEdges.coverage.transitions.covered, jEdges.coverage.transitions.total);
    assert.equal(jEdges.coverage.transitions.total, 5);
    assert.equal(jEdges.coverage.actions.covered, 5);
    assert.equal(jEdges.witnessCount, 3, `expected 3 minimal edge-covering traces, got ${jEdges.witnessCount}`);
    assertAllConform(dir, 'Order.tla', outEdges, 3);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('witness: ignores VIEW and SYMMETRY for exact concrete states that round-trip through conform', () => {
  const dir = mkTmp('viewsym');
  try {
    // 1) VIEW spec where clock advances while view only tracks state (bounded so exact search completes).
    writeSpec(
      dir,
      'ViewSpec',
      `---- MODULE ViewSpec ----
EXTENDS Naturals
VARIABLES s, clk

Init == s = "a" /\\ clk = 0
ToB == s = "a" /\\ clk < 3 /\\ s' = "b" /\\ clk' = clk + 1
ToA == s = "b" /\\ clk < 3 /\\ s' = "a" /\\ clk' = clk + 1
Next == ToB \\/ ToA
View == s
====
`,
      `INIT Init
NEXT Next
VIEW View
`,
    );
    const outView = path.join(dir, 'out_view');
    const rView = cli(['witness', '-json', '-cover-edges', '-out', outView, 'ViewSpec.tla'], dir);
    assert.equal(rView.code, 0, rView.out);
    const jView = JSON.parse(rView.out);
    assert.equal(jView.graph.stateEquivalence, 'exact');
    assert.equal(jView.coverage.transitions.covered, jView.coverage.transitions.total);
    assertAllConform(dir, 'ViewSpec.tla', outView, jView.witnessCount);

    // 2) SYMMETRY spec over model values {n1, n2}.
    writeSpec(
      dir,
      'SymSpec',
      `---- MODULE SymSpec ----
EXTENDS TLC
CONSTANTS Nodes
VARIABLES owner, done

Perms == Permutations(Nodes)
Init == owner \\in Nodes /\\ done = FALSE
HandOff(n) == owner /= n /\\ owner' = n /\\ done' = done
Finish == done = FALSE /\\ done' = TRUE /\\ UNCHANGED owner
Next == (\\E n \\in Nodes : HandOff(n)) \\/ Finish
====
`,
      `CONSTANTS Nodes = {n1, n2}
SYMMETRY Perms
INIT Init
NEXT Next
`,
    );
    const outSym = path.join(dir, 'out_sym');
    const rSym = cli(['witness', '-json', '-cover-edges', '-out', outSym, 'SymSpec.tla'], dir);
    assert.equal(rSym.code, 0, rSym.out);
    const jSym = JSON.parse(rSym.out);
    assert.equal(jSym.graph.stateEquivalence, 'exact');
    assert.equal(jSym.coverage.transitions.covered, jSym.coverage.transitions.total);
    assertAllConform(dir, 'SymSpec.tla', outSym, jSym.witnessCount);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('witness: -noinvariants, -max-depth, -help, and error exit codes', () => {
  const dir = mkTmp('errors');
  try {
    writeSpec(
      dir,
      'BrokenInv',
      `---- MODULE BrokenInv ----
EXTENDS Naturals
VARIABLES x

Init == x = 0
Inc == x < 3 /\\ x' = x + 1
Next == Inc
Small == x < 2
====
`,
      `INIT Init
NEXT Next
INVARIANT Small
`,
    );

    // Without -noinvariants: invariant failure during BFS exits 12.
    const rInv = cli(['witness', '-json', '-pred', 'x = 3', 'BrokenInv.tla'], dir);
    assert.equal(rInv.code, 12, `expected exit 12 on invariant violation, got ${rInv.code}: ${rInv.out}`);

    // With -noinvariants: finds witness to x = 3.
    const rNoInv = cli(['witness', '-json', '-noinvariants', '-pred', 'x = 3', 'BrokenInv.tla'], dir);
    assert.equal(rNoInv.code, 0, rNoInv.out);
    assert.equal(JSON.parse(rNoInv.out).witnesses[0].hops, 3);

    // With -max-depth 2 and -noinvariants: x = 3 is beyond depth 2 -> exit 21 (truncated, NOT proven unreachable).
    const rDepth = cli(['witness', '-json', '-noinvariants', '-max-depth', '2', '-pred', 'x = 3', 'BrokenInv.tla'], dir);
    assert.equal(rDepth.code, 21, `expected exit 21 when truncated before target, got ${rDepth.code}: ${rDepth.out}`);
    const jDepth = JSON.parse(rDepth.out);
    assert.equal(jDepth.graph.complete, false);
    assert.equal(jDepth.status, 'truncated');

    // With -max-states 2 and -noinvariants: truncated before target -> exit 21 (truncated, NOT exit 20 unreachable).
    const rStates = cli(['witness', '-json', '-noinvariants', '-max-states', '2', '-pred', 'x = 3', 'BrokenInv.tla'], dir);
    assert.equal(rStates.code, 21, `expected exit 21 when truncated by -max-states, got ${rStates.code}: ${rStates.out}`);
    const jStates = JSON.parse(rStates.out);
    assert.equal(jStates.graph.complete, false);
    assert.equal(jStates.status, 'truncated');

    // Parse error in -pred -> exit 150.
    const rParse = cli(['witness', '-json', '-noinvariants', '-pred', 'x ===', 'BrokenInv.tla'], dir);
    assert.equal(rParse.code, 150, `expected exit 150 for parse error, got ${rParse.code}: ${rParse.out}`);

    // Action-level predicate (primed variable) in -pred -> exit 151.
    const rPrimed = cli(['witness', '-json', '-noinvariants', '-pred', "x' = 1", 'BrokenInv.tla'], dir);
    assert.equal(rPrimed.code, 151, `expected exit 151 for primed -pred, got ${rPrimed.code}: ${rPrimed.out}`);

    // Usage errors -> exit 1.
    assert.equal(cli(['witness', 'BrokenInv.tla'], dir).code, 1);
    assert.equal(cli(['witness', '-k', '0', '-pred', 'x = 0', 'BrokenInv.tla'], dir).code, 1);
    assert.equal(cli(['witness', '-bogus', 'BrokenInv.tla'], dir).code, 1);

    // Help -> exit 0, zero em dashes.
    const rHelp = cli(['witness', '-help'], dir);
    assert.equal(rHelp.code, 0);
    assert.ok(rHelp.out.includes('everystate witness'));
    assert.ok(!rHelp.out.includes('\u2014'));
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('witness: Flips with lossy VIEW W evaluates -pred/-avoid on exact states and validates every concrete trace', () => {
  const dir = mkTmp('flips-view-w');
  try {
    const flipsSrc = fs.readFileSync(path.resolve(here, 'liveness/Flips.tla'), 'utf8');
    fs.writeFileSync(path.join(dir, 'Flips.tla'), flipsSrc);
    fs.writeFileSync(path.join(dir, 'Flips.cfg'), 'INIT Init\nNEXT Next\nVIEW W\n');

    // 1) VIEW W hides y, yet -pred 'y = 1' is reachable via Flip in 1 hop.
    const out1 = path.join(dir, 'out1');
    const r1 = cli(['witness', '-json', '-pred', 'y = 1', '-out', out1, 'Flips.tla'], dir);
    assert.equal(r1.code, 0, `expected exit 0 for reachable y=1 under VIEW W, got ${r1.code}: ${r1.out}`);
    const j1 = JSON.parse(r1.out);
    assert.equal(j1.status, 'found');
    const w1 = j1.witnesses[0];
    assert.equal(w1.steps[w1.steps.length - 1].state.y, 1);
    assertAllConform(dir, 'Flips.tla', out1, 1);

    // 2) -pred 'x = 1 /\ y = 0' -faults Inc,Alt must end in x=1, y=0 (not y=1) with 0 faults via Flip -> Both.
    const out2 = path.join(dir, 'out2');
    const r2 = cli(['witness', '-json', '-pred', 'x = 1 /\\ y = 0', '-faults', 'Inc,Alt', '-out', out2, 'Flips.tla'], dir);
    assert.equal(r2.code, 0, r2.out);
    const j2 = JSON.parse(r2.out);
    assert.equal(j2.status, 'found');
    const w2 = j2.witnesses[0];
    const last2 = w2.steps[w2.steps.length - 1].state;
    assert.equal(last2.x, 1);
    assert.equal(last2.y, 0, `final state must satisfy y=0, got ${JSON.stringify(w2.steps)}`);
    assert.equal(w2.faults, 0);
    assert.deepEqual(w2.faultSteps, []);
    assertAllConform(dir, 'Flips.tla', out2, 1);

    // 3) -pred 'x = 1' -avoid 'y = 1' -faults Inc,Alt must never traverse y=1 and must pay 1 fault.
    const out3 = path.join(dir, 'out3');
    const r3 = cli(
      ['witness', '-json', '-pred', 'x = 1', '-avoid', 'y = 1', '-faults', 'Inc,Alt', '-out', out3, 'Flips.tla'],
      dir,
    );
    assert.equal(r3.code, 0, r3.out);
    const j3 = JSON.parse(r3.out);
    assert.equal(j3.status, 'found');
    const w3 = j3.witnesses[0];
    for (const st of w3.steps) {
      assert.notEqual(st.state.y, 1, `witness violated -avoid y=1: ${JSON.stringify(w3.steps)}`);
    }
    assert.equal(w3.steps[w3.steps.length - 1].state.x, 1);
    assert.equal(w3.faults, 1);
    assert.equal(w3.faultSteps.length, 1);
    assertAllConform(dir, 'Flips.tla', out3, 1);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('witness: tracks TLCGet("level") in -pred evaluation and trace validation (Levels.tla)', () => {
  const dir = mkTmp('levels-pred');
  try {
    const levelsSrc = fs.readFileSync(path.resolve(here, 'liveness/Levels.tla'), 'utf8');
    fs.writeFileSync(path.join(dir, 'Levels.tla'), levelsSrc);
    fs.writeFileSync(path.join(dir, 'Levels.cfg'), 'SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n');

    // L = 1 holds at initial states (0 hops, 1 state).
    const r1 = cli(['witness', '-json', '-pred', 'L = 1', 'Levels.tla'], dir);
    assert.equal(r1.code, 0, `expected exit 0 for L=1, got ${r1.code}: ${r1.out}`);
    const j1 = JSON.parse(r1.out);
    assert.equal(j1.status, 'found');
    assert.equal(j1.witnesses[0].hops, 0);
    assert.equal(j1.witnesses[0].steps.length, 1);

    // L = 4 holds only at level 4 (3 hops, 4 states), NOT at initial state 0 hops.
    const r4 = cli(['witness', '-json', '-pred', 'L = 4', 'Levels.tla'], dir);
    assert.equal(r4.code, 0, `expected exit 0 for L=4, got ${r4.code}: ${r4.out}`);
    const j4 = JSON.parse(r4.out);
    assert.equal(j4.status, 'found');
    assert.equal(j4.witnesses[0].hops, 3, `expected 3 hops for L=4, got ${JSON.stringify(j4.witnesses[0])}`);
    assert.equal(j4.witnesses[0].steps.length, 4);

    // Level-dependent -avoid: (1,0) -> (4,1) -> (1,1) avoids (x=1 /\ L=2) by reaching (1,1) at level 3.
    const outAvoid = path.join(dir, 'out_avoid_lvl');
    const rAvoid = cli(
      ['witness', '-json', '-pred', 'x = 1 /\\ y = 1', '-avoid', 'x = 1 /\\ L = 2', '-out', outAvoid, 'Levels.tla'],
      dir,
    );
    assert.equal(rAvoid.code, 0, `expected exit 0 for level-dependent -avoid, got ${rAvoid.code}: ${rAvoid.out}`);
    const jAvoid = JSON.parse(rAvoid.out);
    assert.equal(jAvoid.status, 'found');
    const wAvoid = jAvoid.witnesses[0];
    assert.equal(wAvoid.hops, 2);
    assert.equal(wAvoid.steps.length, 3);
    assert.notEqual(wAvoid.steps[1].state.x, 1, 'step at L=2 must not have x=1');
    assert.deepEqual(wAvoid.steps[2].state, { x: 1, y: 1 });
    assertAllConform(dir, 'Levels.tla', outAvoid, 1);

    // Unsatisfiable level-dependent predicate on cyclic graph hits depth bound and returns truncated (exit 21), never false exit 20.
    const rUnk = cli(['witness', '-json', '-pred', 'x = 99 /\\ L >= 1', 'Levels.tla'], dir);
    assert.equal(rUnk.code, 21, `expected exit 21 (truncated) on bounded level search, got ${rUnk.code}: ${rUnk.out}`);
    const jUnk = JSON.parse(rUnk.out);
    assert.equal(jUnk.status, 'truncated');
    assert.equal(jUnk.graph.complete, false);

    // Level-aware coverage denominator must never be smaller than covered transitions/actions (no 4/3).
    const rCov = cli(['witness', '-json', '-pred', 'L = 5 /\\ x = 3', '-avoid', 'L = 2 /\\ x # 4', 'Levels.tla'], dir);
    assert.equal(rCov.code, 0, rCov.out);
    const jCov = JSON.parse(rCov.out);
    assert.equal(jCov.status, 'found');
    assert.ok(
      jCov.coverage.transitions.covered <= jCov.coverage.transitions.total,
      `covered transitions ${jCov.coverage.transitions.covered} exceeded total ${jCov.coverage.transitions.total}`,
    );
    assert.ok(
      jCov.coverage.actions.covered <= jCov.coverage.actions.total,
      `covered actions ${jCov.coverage.actions.covered} exceeded total ${jCov.coverage.actions.total}`,
    );

    // Partial -k success that hits the level bound must report graph.complete = false (never silent truncation).
    const rPartial = cli(['witness', '-json', '-pred', 'L = 1 \\/ L = 33', '-k', '3', 'Levels.tla'], dir);
    assert.equal(rPartial.code, 0, rPartial.out);
    const jPartial = JSON.parse(rPartial.out);
    assert.equal(jPartial.witnessCount, 2);
    assert.equal(jPartial.graph.complete, false, 'hitting level bound with partial -k witnesses must set graph.complete=false');
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('witness: disables VIEW/SYMMETRY in -cover-actions, fails closed on truncation, and parses parameterized -faults', () => {
  const dir = mkTmp('cover-soundness');
  try {
    // 1) P.sym.cfg with -cover-actions -faults 'a(p1)' must cover all 7/7 actions (exact states).
    const pSrc = fs.readFileSync(path.resolve(here, 'coverage/P.tla'), 'utf8');
    const pSymCfg = fs.readFileSync(path.resolve(here, 'coverage/P.sym.cfg'), 'utf8');
    fs.writeFileSync(path.join(dir, 'P.tla'), pSrc);
    fs.writeFileSync(path.join(dir, 'P.sym.cfg'), pSymCfg);
    const outP = path.join(dir, 'out_p');
    const rP = cli(
      ['witness', '-json', '-noinvariants', '-config', 'P.sym.cfg', '-cover-actions', '-faults', 'a(p1)', '-out', outP, 'P.tla'],
      dir,
    );
    assert.equal(rP.code, 0, rP.out);
    const jP = JSON.parse(rP.out);
    assert.equal(jP.graph.stateEquivalence, 'exact');
    assert.equal(jP.coverage.actions.total, 7);
    assert.equal(jP.coverage.actions.covered, 7);
    fs.writeFileSync(path.join(dir, 'P.noinv.cfg'), 'CONSTANT Procs = {p1, p2}\nSPECIFICATION Spec\n');
    assertAllConform(dir, 'P.tla', outP, jP.witnessCount, 'P.noinv.cfg');

    // 2) Flips with VIEW V and -cover-actions must discover Clear.
    const flipsSrc = fs.readFileSync(path.resolve(here, 'liveness/Flips.tla'), 'utf8');
    fs.writeFileSync(path.join(dir, 'Flips.tla'), flipsSrc);
    fs.writeFileSync(path.join(dir, 'FlipsV.cfg'), 'INIT Init\nNEXT Next\nVIEW V\n');
    const rFlips = cli(['witness', '-json', '-config', 'FlipsV.cfg', '-cover-actions', 'Flips.tla'], dir);
    assert.equal(rFlips.code, 0, rFlips.out);
    const jFlips = JSON.parse(rFlips.out);
    const coveredActions = new Set<string>();
    for (const w of jFlips.witnesses) {
      for (const st of w.steps) {
        if (st.action) coveredActions.add(st.action);
      }
    }
    assert.ok(coveredActions.has('Clear'), `expected Clear covered under VIEW V, got ${[...coveredActions].join(', ')}`);

    // 3) -cover-actions -max-states 1 must return status='truncated' with exit 21 (not 'found' with 0 witnesses).
    const rTrunc = cli(['witness', '-json', '-config', 'FlipsV.cfg', '-cover-actions', '-max-states', '1', 'Flips.tla'], dir);
    assert.equal(rTrunc.code, 21, `expected exit 21 on truncated -cover-actions, got ${rTrunc.code}: ${rTrunc.out}`);
    const jTrunc = JSON.parse(rTrunc.out);
    assert.equal(jTrunc.status, 'truncated');
    assert.equal(jTrunc.graph.complete, false);

    // 4) Balanced-delimiter -faults parsing: Gossip.tla with -faults 'Send(1,2)' must match Send(1,2).
    const gossipSrc = fs.readFileSync(path.resolve(here, 'liveness/Gossip.tla'), 'utf8');
    fs.writeFileSync(path.join(dir, 'Gossip.tla'), gossipSrc);
    fs.writeFileSync(path.join(dir, 'Gossip.cfg'), 'CONSTANTS N = 2 K = 1 Cap = 1\nSPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n');
    const rGossip = cli(['witness', '-json', '-cover-actions', '-faults', 'Send(1,2)', 'Gossip.tla'], dir);
    assert.equal(rGossip.code, 0, rGossip.out);
    const jGossip = JSON.parse(rGossip.out);
    assert.deepEqual(jGossip.faultActions, ['Send(1,2)']);
    const isSend12 = (st: { action?: string; params?: unknown[] }) =>
      st.action === 'Send' && Array.isArray(st.params) && st.params.length === 2 && st.params[0] === 1 && st.params[1] === 2;
    const send12Wits = jGossip.witnesses.filter((w: { steps: Array<{ action?: string; params?: unknown[] }> }) =>
      w.steps.some(isSend12),
    );
    assert.ok(send12Wits.length >= 1, 'expected witness covering Send(1,2)');
    for (const w of send12Wits) {
      const expectedCount = w.steps.filter(isSend12).length;
      assert.equal(w.faults, expectedCount, `expected faults=${expectedCount} for Send(1,2): ${JSON.stringify(w)}`);
      assert.equal(w.faultSteps.length, expectedCount);
    }

    // 5) Turns.tla has duplicate Exit definitions; -cover-actions must deduplicate observable (action, params) -> 9/9.
    const turnsSrc = fs.readFileSync(path.resolve(here, 'liveness/Turns.tla'), 'utf8');
    fs.writeFileSync(path.join(dir, 'Turns.tla'), turnsSrc);
    fs.writeFileSync(path.join(dir, 'Turns.cfg'), 'CONSTANT Procs = {p1, p2}\nSPECIFICATION Base\nVIEW V\nCHECK_DEADLOCK FALSE\n');
    const outTurns = path.join(dir, 'out_turns');
    const rTurns = cli(['witness', '-json', '-cover-actions', '-out', outTurns, 'Turns.tla'], dir);
    assert.equal(rTurns.code, 0, rTurns.out);
    const jTurns = JSON.parse(rTurns.out);
    assert.equal(jTurns.coverage.actions.total, 9, `expected 9 observable actions on Turns, got ${JSON.stringify(jTurns.coverage.actions)}`);
    assert.equal(jTurns.coverage.actions.covered, 9);
    const obsTurns = new Set<string>();
    for (const w of jTurns.witnesses) {
      for (const st of w.steps) {
        if (st.action) {
          obsTurns.add(st.params ? `${st.action}(${JSON.stringify(st.params)})` : st.action);
        }
      }
    }
    assert.equal(obsTurns.size, 9);
    assertAllConform(dir, 'Turns.tla', outTurns, jTurns.witnessCount, 'Turns.cfg');
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});
