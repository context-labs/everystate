// Spec analysis (`everystate -analyze`, `everystate analyze-sweep`),
// trace probe coverage (`everystate conform -coverage-out`),
// and 3-way spec/trace/code bridge (`everystate bridge`).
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
  return fs.mkdtempSync(path.join(os.tmpdir(), `everystate-analyze-${prefix}-`));
}

function writeSpec(dir: string, name: string, tla: string, cfg: string) {
  fs.writeFileSync(path.join(dir, `${name}.tla`), tla);
  fs.writeFileSync(path.join(dir, `${name}.cfg`), cfg);
}

test('analyze: detects dead action, dead IF branch, shadowed CASE arm, always-true guard, fruitless branch, vacuous invariants, variable liveness, and unused defs', () => {
  const dir = mkTmp('core');
  try {
    const spec = `---- MODULE Kitchen ----
EXTENDS Naturals
VARIABLES x, y, unread, ghost, staticConst, dynConst

Init ==
  /\\ x = 0
  /\\ y = 0
  /\\ unread = 0
  /\\ ghost = 0
  /\\ staticConst = 7
  /\\ dynConst = 1

Step ==
  /\\ x >= 0
  /\\ x < 2
  /\\ x' = IF x < 10 THEN x + 1 ELSE 99
  /\\ y' = CASE x >= 0 -> y + 1
            [] x = 1  -> y + 2
            [] OTHER  -> y
  /\\ unread' = unread + 1
  /\\ ghost' = ghost + 1
  /\\ UNCHANGED staticConst
  /\\ dynConst' = IF x < 10 THEN 1 ELSE 2

Fruitless ==
  /\\ ((x = 0 /\\ x' = 1) \\/ (x = 1 /\\ x' = 2))
  /\\ x' = 999
  /\\ UNCHANGED <<y, unread, ghost, staticConst, dynConst>>

DeadAct ==
  /\\ x = 50
  /\\ x' = 0
  /\\ UNCHANGED <<y, unread, ghost, staticConst, dynConst>>

Reset ==
  /\\ x = 2
  /\\ x' = 0
  /\\ y' = 0
  /\\ unread' = 0
  /\\ ghost' = 0
  /\\ UNCHANGED <<staticConst, dynConst>>

UnusedHelper(a) == a + 42

Next == Step \\/ Fruitless \\/ DeadAct \\/ Reset

TypeOK ==
  /\\ x \\in 0..2
  /\\ ghost >= 0
  /\\ 1 = 1

VacuousImp == (x = 99) => (y = 123)
VacuousForall == \\A e \\in {} : e > 0
DupInv == x \\in 0..2
====
`;
    const cfg = `INIT Init
NEXT Next
INVARIANT TypeOK
INVARIANT VacuousImp
INVARIANT VacuousForall
INVARIANT DupInv
`;
    writeSpec(dir, 'Kitchen', spec, cfg);

    const outJson = path.join(dir, 'analysis.json');
    const r = cli(['-json', '-analyze', '-analyze-out', outJson, 'Kitchen.tla'], dir);
    assert.equal(r.code, 0, `expected exit 0, got ${r.code}: ${r.out}\n${r.err}`);

    const parsed = JSON.parse(r.out);
    assert.equal(parsed.status, 'ok');
    assert.ok(parsed.analysis, 'expected embedded analysis object');
    const a = parsed.analysis;
    assert.equal(a.exhaustive, true);

    // Standalone -analyze-out file matches embedded analysis.
    const standalone = JSON.parse(fs.readFileSync(outJson, 'utf8'));
    assert.equal(standalone.findings.length, a.findings.length);
    assert.equal(standalone.probes.length, a.probes.length);

    const kinds = new Set(a.findings.map((f: any) => f.kind));
    assert.ok(kinds.has('dead_action'), `missing dead_action in ${[...kinds]}`);
    assert.ok(kinds.has('dead_branch'), `missing dead_branch in ${[...kinds]}`);
    assert.ok(kinds.has('shadowed_case_arm'), `missing shadowed_case_arm in ${[...kinds]}`);
    assert.ok(kinds.has('always_true_guard'), `missing always_true_guard in ${[...kinds]}`);
    assert.ok(kinds.has('fruitless_branch'), `missing fruitless_branch in ${[...kinds]}`);
    assert.ok(kinds.has('vacuous_implication_invariant'), `missing vacuous_implication_invariant in ${[...kinds]}`);
    assert.ok(kinds.has('vacuous_forall_invariant'), `missing vacuous_forall_invariant in ${[...kinds]}`);
    assert.ok(kinds.has('dead_variable_unread'), `missing dead_variable_unread in ${[...kinds]}`);
    assert.ok(kinds.has('ghost_only_variable'), `missing ghost_only_variable in ${[...kinds]}`);
    assert.ok(kinds.has('static_constant_variable'), `missing static_constant_variable in ${[...kinds]}`);
    assert.ok(kinds.has('dynamically_constant_variable'), `missing dynamically_constant_variable in ${[...kinds]}`);
    assert.ok(kinds.has('unused_definition'), `missing unused_definition in ${[...kinds]}`);
    assert.ok(kinds.has('constant_invariant'), `missing constant_invariant in ${[...kinds]}`);
    assert.ok(kinds.has('duplicate_invariant_conjunct'), `missing duplicate_invariant_conjunct in ${[...kinds]}`);

    // Verify specific owners.
    assert.ok(a.findings.some((f: any) => f.kind === 'dead_action' && f.owner === 'DeadAct'));
    assert.ok(a.findings.some((f: any) => f.kind === 'shadowed_case_arm' && f.owner === 'Step'));
    assert.ok(a.findings.some((f: any) => f.kind === 'fruitless_branch' && f.owner === 'Fruitless'));
    assert.ok(a.findings.some((f: any) => f.kind === 'dead_variable_unread' && f.owner === 'unread'));
    assert.ok(a.findings.some((f: any) => f.kind === 'ghost_only_variable' && f.owner === 'ghost'));
    assert.ok(a.findings.some((f: any) => f.kind === 'static_constant_variable' && f.owner === 'staticConst'));
    assert.ok(a.findings.some((f: any) => f.kind === 'dynamically_constant_variable' && f.owner === 'dynConst'));
    assert.ok(a.findings.some((f: any) => f.kind === 'unused_definition' && f.owner === 'UnusedHelper'));

    // Dynamic findings must be stamped with bounded confidence and bounded_model caveat.
    const deadAct = a.findings.find((f: any) => f.kind === 'dead_action' && f.owner === 'DeadAct');
    assert.equal(deadAct.confidence, 'bounded');
    assert.ok(deadAct.caveats.includes('bounded_model'));

    // Mode filtering: -analyze=static returns only static findings.
    const rStatic = cli(['-json', '-analyze=static', 'Kitchen.tla'], dir);
    assert.equal(rStatic.code, 0);
    const staticA = JSON.parse(rStatic.out).analysis;
    assert.ok(staticA.findings.length > 0);
    assert.ok(staticA.findings.every((f: any) => f.static === true), 'expected only static findings in -analyze=static');

    // Mode filtering: -analyze=invariants returns only invariant findings.
    const rInv = cli(['-json', '-analyze=invariants', 'Kitchen.tla'], dir);
    assert.equal(rInv.code, 0);
    const invA = JSON.parse(rInv.out).analysis;
    assert.ok(invA.findings.some((f: any) => f.kind === 'vacuous_implication_invariant'));
    assert.ok(invA.findings.every((f: any) => f.category === 'invariants'));

    // -analyze-strict exits 15 when non-caveated findings exist.
    const rStrict = cli(['-json', '-analyze-strict', 'Kitchen.tla'], dir);
    assert.equal(rStrict.code, 15, `expected exit 15 for -analyze-strict, got ${rStrict.code}`);

    // Text mode prints readable analysis summary.
    const rText = cli(['-analyze', 'Kitchen.tla'], dir);
    assert.equal(rText.code, 0);
    assert.match(rText.out, /Analysis \(all, exhaustive=true/);
    assert.match(rText.out, /dead_action/);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('analyze: non-exhaustive runs (invariant violation and -simulate) never emit dead_* or always_true_* verdicts', () => {
  const dir = mkTmp('partial');
  try {
    const spec = `---- MODULE Partial ----
EXTENDS Naturals
VARIABLES x

Init == x = 0

Inc == x < 5 /\\ x' = x + 1
Unreached == x = 4 /\\ x' = 0

Next == Inc \\/ Unreached
Small == x < 2
====
`;
    const cfg = `INIT Init
NEXT Next
INVARIANT Small
`;
    writeSpec(dir, 'Partial', spec, cfg);

    // 1. Invariant violation stops search early -> non-exhaustive!
    const r = cli(['-json', '-analyze', 'Partial.tla'], dir);
    assert.equal(r.code, 12, `expected safety violation exit 12, got ${r.code}`);
    const parsed = JSON.parse(r.out);
    assert.equal(parsed.status, 'invariant');
    const a = parsed.analysis;
    assert.equal(a.exhaustive, false);
    assert.ok(a.caveats.includes('partial_run'));

    const dynFindings = a.findings.filter((f: any) => !f.static);
    assert.ok(dynFindings.length > 0, 'expected at least one partial dynamic finding');
    for (const f of dynFindings) {
      assert.equal(f.kind, 'unexercised_in_partial_run', `forbidden verdict in partial run: ${f.kind}`);
      assert.equal(f.confidence, 'partial');
      assert.ok(f.caveats.includes('partial_run'));
    }

    // 2. Simulation mode is also non-exhaustive -> never emits dead_* or always_true_*!
    const cfgOk = `INIT Init
NEXT Next
`;
    fs.writeFileSync(path.join(dir, 'PartialOk.cfg'), cfgOk);
    const rSim = cli(['-json', '-simulate', 'num=5', '-depth', '2', '-seed', '1', '-analyze', '-config', 'PartialOk.cfg', 'Partial.tla'], dir);
    assert.equal(rSim.code, 0, `expected sim exit 0, got ${rSim.code}: ${rSim.out}`);
    const simA = JSON.parse(rSim.out).analysis;
    assert.equal(simA.exhaustive, false);
    assert.ok(simA.caveats.includes('simulated'));
    assert.ok(simA.caveats.includes('partial_run'));
    for (const f of simA.findings.filter((x: any) => !x.static)) {
      assert.equal(f.kind, 'unexercised_in_partial_run', `forbidden verdict in simulated run: ${f.kind}`);
    }
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('analyze: stamps SYMMETRY and CONSTRAINT caveats and reports constraintPrunedStates', () => {
  const dir = mkTmp('caveats');
  try {
    const spec = `---- MODULE SymConst ----
EXTENDS Naturals, TLC
CONSTANT Nodes
VARIABLES cur, steps

Sym == Permutations(Nodes)
Bound == steps < 2

Init ==
  /\\ cur \\in Nodes
  /\\ steps = 0

Move ==
  /\\ \\E n \\in Nodes : n /= cur /\\ cur' = n
  /\\ steps' = steps + 1

NeverReached ==
  /\\ steps = 5
  /\\ UNCHANGED <<cur, steps>>

Next == Move \\/ NeverReached
====
`;
    const cfg = `INIT Init
NEXT Next
CONSTANT Nodes = {n1, n2}
SYMMETRY Sym
CONSTRAINT Bound
`;
    writeSpec(dir, 'SymConst', spec, cfg);

    const r = cli(['-json', '-analyze', '-analyze-strict', 'SymConst.tla'], dir);
    // All findings are caveated by symmetry_reduction + constraint_truncated -> -analyze-strict must exit 0!
    assert.equal(r.code, 0, `expected exit 0 when all findings are caveated, got ${r.code}: ${r.out}`);
    const a = JSON.parse(r.out).analysis;
    assert.equal(a.exhaustive, true);
    assert.ok(a.caveats.includes('symmetry_reduction'), `missing symmetry_reduction in ${a.caveats}`);
    assert.ok(a.caveats.includes('constraint_truncated'), `missing constraint_truncated in ${a.caveats}`);
    assert.ok(a.summary.constraintPrunedStates > 0, `expected constraintPrunedStates > 0, got ${a.summary.constraintPrunedStates}`);

    const deadAct = a.findings.find((f: any) => f.kind === 'dead_action' && f.owner === 'NeverReached');
    assert.ok(deadAct, 'expected dead_action for NeverReached');
    assert.ok(deadAct.caveats.includes('symmetry_reduction'));
    assert.ok(deadAct.caveats.includes('constraint_truncated'));
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('analyze: -analyze-ignore-pcal filters PlusCal-generated Terminating findings', () => {
  const dir = mkTmp('pcal');
  try {
    const spec = `---- MODULE PcalStyle ----
EXTENDS Naturals
VARIABLES pc, x

Init == pc = "L1" /\\ x = 0

L1 ==
  /\\ pc = "L1"
  /\\ x' = (x + 1) % 2
  /\\ pc' = "L1"

Terminating == pc = "Done" /\\ UNCHANGED <<pc, x>>

Next == L1 \\/ Terminating
====
`;
    const cfg = `INIT Init
NEXT Next
`;
    writeSpec(dir, 'PcalStyle', spec, cfg);

    const rAll = cli(['-json', '-analyze', 'PcalStyle.tla'], dir);
    assert.equal(rAll.code, 0);
    const aAll = JSON.parse(rAll.out).analysis;
    const termFinding = aAll.findings.find((f: any) => f.owner === 'Terminating');
    assert.ok(termFinding, 'expected finding for Terminating without -analyze-ignore-pcal');
    assert.ok(termFinding.caveats.includes('pcal_generated'), `expected pcal_generated caveat, got ${termFinding.caveats}`);

    const rFiltered = cli(['-json', '-analyze', '-analyze-ignore-pcal', 'PcalStyle.tla'], dir);
    assert.equal(rFiltered.code, 0);
    const aFiltered = JSON.parse(rFiltered.out).analysis;
    assert.ok(!aFiltered.findings.some((f: any) => f.owner === 'Terminating'), 'Terminating should be filtered by -analyze-ignore-pcal');
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('analyze-sweep: upgrades persistent dead findings to sweep_confirmed and drops bound-sensitive false positives', () => {
  const dir = mkTmp('sweep');
  try {
    const spec = `---- MODULE BoundSweep ----
EXTENDS Naturals
CONSTANT N
VARIABLES x

Init == x = 0

Inc ==
  /\\ x < N
  /\\ x' = x + 1

Reset ==
  /\\ x = N
  /\\ x' = 0

OnlyAtLargeN ==
  /\\ x = 3
  /\\ x' = 0

AlwaysDead ==
  /\\ x > N + 5
  /\\ x' = 0

Next == Inc \\/ Reset \\/ OnlyAtLargeN \\/ AlwaysDead
====
`;
    const cfgSmall = `INIT Init
NEXT Next
CONSTANT N = 2
`;
    const cfgLarge = `INIT Init
NEXT Next
CONSTANT N = 4
`;
    fs.writeFileSync(path.join(dir, 'BoundSweep.tla'), spec);
    fs.writeFileSync(path.join(dir, 'small.cfg'), cfgSmall);
    fs.writeFileSync(path.join(dir, 'large.cfg'), cfgLarge);

    const r = cli(['analyze-sweep', '-configs', 'small.cfg,large.cfg', '-json', 'BoundSweep.tla'], dir);
    assert.equal(r.code, 0, `expected exit 0, got ${r.code}: ${r.out}\n${r.err}`);
    const sw = JSON.parse(r.out);
    assert.equal(sw.exhaustive, true);
    assert.equal(sw.sweepConfirmed, true);
    assert.equal(sw.runs.length, 2);

    // AlwaysDead stays dead across N=2 and N=4 -> upgraded to sweep_confirmed!
    const alwaysDead = sw.findings.find((f: any) => f.kind === 'dead_action' && f.owner === 'AlwaysDead');
    assert.ok(alwaysDead, 'expected AlwaysDead to survive sweep');
    assert.equal(alwaysDead.confidence, 'sweep_confirmed');
    assert.ok(!alwaysDead.caveats.includes('bounded_model'), 'sweep_confirmed should remove bounded_model caveat');

    // OnlyAtLargeN was dead at N=2, live at N=4 -> dropped from findings and listed in droppedByLargerBound!
    assert.ok(!sw.findings.some((f: any) => f.owner === 'OnlyAtLargeN'), 'OnlyAtLargeN must be dropped by larger bound');
    assert.ok(
      sw.droppedByLargerBound.some((f: any) => f.kind === 'dead_action' && f.owner === 'OnlyAtLargeN'),
      'expected OnlyAtLargeN in droppedByLargerBound',
    );

    // -analyze-strict exits 15 when sweep_confirmed findings survive.
    const rStrict = cli(['analyze-sweep', '-configs', 'small.cfg,large.cfg', '-analyze-strict', '-json', 'BoundSweep.tla'], dir);
    assert.equal(rStrict.code, 15, `expected exit 15 on strict sweep, got ${rStrict.code}`);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('conform -coverage-out + bridge: @code comments, defensive suppression, dead_code_candidate (exit 24), and spec_code_divergence (exit 23)', () => {
  const dir = mkTmp('bridge');
  try {
    const spec = `---- MODULE BridgeSpec ----
EXTENDS Naturals
CONSTANT N
VARIABLES x

Init == x = 0

\\* @code src/engine.ts:10-20 role=transition symbol=stepInc
Inc ==
  /\\ x < N
  /\\ x' = x + 1

\\* @code src/engine.ts:22-30 role=transition symbol=stepReset
Reset ==
  /\\ x = N
  /\\ x' = 0

\\* @code src/engine.ts:32-40 role=transition symbol=deadPath
DeadPath ==
  /\\ x = 99
  /\\ x' = 0

\\* @code src/engine.ts:42-50 role=defensive symbol=defensiveGuard
DefensivePath ==
  /\\ x = 88
  /\\ x' = 0

\\* @code src/engine.ts:52-60 role=transition symbol=divergentPath
DivergentPath ==
  /\\ x = 3
  /\\ x' = 0

Next == Inc \\/ Reset \\/ DeadPath \\/ DefensivePath \\/ DivergentPath
====
`;
    const cfgSmall = `INIT Init
NEXT Next
CONSTANT N = 2
`;
    const cfgLarge = `INIT Init
NEXT Next
CONSTANT N = 4
`;
    fs.writeFileSync(path.join(dir, 'BridgeSpec.tla'), spec);
    fs.writeFileSync(path.join(dir, 'small.cfg'), cfgSmall);
    fs.writeFileSync(path.join(dir, 'large.cfg'), cfgLarge);

    // 1. Run analysis under small.cfg (N=2): DeadPath, DefensivePath, and DivergentPath are dead.
    const smallAnalysis = path.join(dir, 'small-analysis.json');
    const rSmall = cli(['-json', '-config', 'small.cfg', '-analyze', '-analyze-out', smallAnalysis, 'BridgeSpec.tla'], dir);
    assert.equal(rSmall.code, 0);

    // 2. Run analyze-sweep across small.cfg,large.cfg (N=2,4): DeadPath and DefensivePath are sweep_confirmed dead;
    //    DivergentPath is LIVE in sweep!
    const sweepAnalysis = path.join(dir, 'sweep-analysis.json');
    const rSweep = cli(['analyze-sweep', '-configs', 'small.cfg,large.cfg', '-out', sweepAnalysis, '-json', 'BridgeSpec.tla'], dir);
    assert.equal(rSweep.code, 0);

    // 3. Record a conforming trace that exercises Inc (NOT Reset), and write -coverage-out.
    const traceFile = path.join(dir, 'trace.jsonl');
    fs.writeFileSync(
      traceFile,
      [
        JSON.stringify({ state: { x: 0 } }),
        JSON.stringify({ action: 'Inc', state: { x: 1 } }),
      ].join('\n') + '\n',
    );
    const traceCov = path.join(dir, 'trace-cov.json');
    const rConf = cli(['conform', '-config', 'small.cfg', '-trace', traceFile, '-coverage-out', traceCov, '-json', 'BridgeSpec.tla'], dir);
    assert.equal(rConf.code, 0, `conform failed: ${rConf.out}`);
    const covJson = JSON.parse(fs.readFileSync(traceCov, 'utf8'));
    assert.equal(covJson.status, 'conforms');
    assert.ok(covJson.probes.some((p: any) => p.owner === 'Inc' && p.taken > 0), 'expected Inc probe hit in trace coverage');
    assert.ok(!covJson.probes.some((p: any) => p.owner === 'Reset' && p.taken > 0), 'Reset should have 0 hits in trace coverage');

    // 4. Bridge against sweepAnalysis + traceCov (no divergence):
    //    - Inc -> covered
    //    - Reset -> untested_live_branch
    //    - DeadPath -> dead_code_candidate (sweep_confirmed!)
    //    - DefensivePath -> defensive_unmodeled (suppressed!)
    const rBridgeSweep = cli(
      ['bridge', '-analysis', sweepAnalysis, '-spec', 'BridgeSpec.tla', '-trace-cov', traceCov, '-json'],
      dir,
    );
    assert.equal(rBridgeSweep.code, 0, `expected exit 0 with no divergence, got ${rBridgeSweep.code}: ${rBridgeSweep.out}`);
    const bSweep = JSON.parse(rBridgeSweep.out);
    const bySymbol = new Map(bSweep.items.map((it: any) => [it.symbol, it]));
    assert.equal((bySymbol.get('stepInc') as any).verdict, 'covered');
    assert.equal((bySymbol.get('stepReset') as any).verdict, 'untested_live_branch');
    assert.equal((bySymbol.get('deadPath') as any).verdict, 'dead_code_candidate');
    assert.equal((bySymbol.get('defensiveGuard') as any).verdict, 'defensive_unmodeled');
    assert.equal((bySymbol.get('defensiveGuard') as any).suppressed, true);

    // With -fail-on dead, dead_code_candidate triggers exit 24!
    const rBridgeDead = cli(
      ['bridge', '-analysis', sweepAnalysis, '-spec', 'BridgeSpec.tla', '-trace-cov', traceCov, '-fail-on', 'dead', '-json'],
      dir,
    );
    assert.equal(rBridgeDead.code, 24, `expected exit 24 with -fail-on dead, got ${rBridgeDead.code}`);

    // 5. Spec/code divergence test:
    //    Run conform under large.cfg on a trace that executes DivergentPath (x=3 -> x=0),
    //    then bridge that trace coverage against smallAnalysis (where DivergentPath was dead) -> exit 23!
    const divTrace = path.join(dir, 'div-trace.jsonl');
    fs.writeFileSync(
      divTrace,
      [
        JSON.stringify({ state: { x: 0 } }),
        JSON.stringify({ action: 'Inc', state: { x: 1 } }),
        JSON.stringify({ action: 'Inc', state: { x: 2 } }),
        JSON.stringify({ action: 'Inc', state: { x: 3 } }),
        JSON.stringify({ action: 'DivergentPath', state: { x: 0 } }),
      ].join('\n') + '\n',
    );
    const divCov = path.join(dir, 'div-cov.json');
    const rConfDiv = cli(['conform', '-config', 'large.cfg', '-trace', divTrace, '-coverage-out', divCov, '-json', 'BridgeSpec.tla'], dir);
    assert.equal(rConfDiv.code, 0);

    const rBridgeDiv = cli(
      ['bridge', '-analysis', smallAnalysis, '-spec', 'BridgeSpec.tla', '-trace-cov', divCov, '-json'],
      dir,
    );
    assert.equal(rBridgeDiv.code, 23, `expected exit 23 on spec_code_divergence, got ${rBridgeDiv.code}: ${rBridgeDiv.out}`);
    const bDiv = JSON.parse(rBridgeDiv.out);
    const divItem = bDiv.items.find((it: any) => it.symbol === 'divergentPath');
    assert.ok(divItem, 'expected divergentPath item');
    assert.equal(divItem.verdict, 'spec_code_divergence');
    assert.equal(divItem.severity, 'error');
    assert.ok(divItem.traceHits > 0);
    // DeadPath in single-config bounded analysis is bounded_dead_candidate (not dead_code_candidate).
    const boundedDead = bDiv.items.find((it: any) => it.symbol === 'deadPath');
    assert.equal(boundedDead.verdict, 'bounded_dead_candidate');

    // 6. External -map + -lcov divergence test (LCOV hits a spec-dead non-defensive branch -> exit 23;
    //    -fail-on none -> exit 0).
    const mapFile = path.join(dir, 'mapping.json');
    fs.writeFileSync(
      mapFile,
      JSON.stringify([
        { anchor: 'DeadPath', file: 'src/engine.ts', lines: [32, 40], symbol: 'deadPath', role: 'transition' },
        { anchor: 'DefensivePath', file: 'src/engine.ts', lines: [42, 50], symbol: 'defensiveGuard', role: 'defensive' },
      ]),
    );
    const lcovFile = path.join(dir, 'cov.lcov');
    fs.writeFileSync(
      lcovFile,
      [
        'TN:',
        'SF:src/engine.ts',
        'DA:35,4',
        'DA:45,2',
        'end_of_record',
        '',
      ].join('\n'),
    );
    const rLcovDiv = cli(
      ['bridge', '-analysis', sweepAnalysis, '-map', mapFile, '-lcov', lcovFile, '-json'],
      dir,
    );
    assert.equal(rLcovDiv.code, 23, `expected exit 23 from LCOV divergence, got ${rLcovDiv.code}: ${rLcovDiv.out}`);
    const bLcov = JSON.parse(rLcovDiv.out);
    assert.equal(bLcov.items.find((it: any) => it.symbol === 'deadPath').verdict, 'spec_code_divergence');
    assert.equal(bLcov.items.find((it: any) => it.symbol === 'defensiveGuard').verdict, 'defensive_unmodeled');

    const rFailNone = cli(
      ['bridge', '-analysis', sweepAnalysis, '-map', mapFile, '-lcov', lcovFile, '-fail-on', 'none', '-json'],
      dir,
    );
    assert.equal(rFailNone.code, 0, 'expected exit 0 with -fail-on none');
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});
