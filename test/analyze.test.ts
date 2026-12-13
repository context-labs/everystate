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

test('bridge: reads probeAnchor from -analyze -json and preserves finding metadata and caveats', () => {
  const dir = mkTmp('probe-anchor');
  try {
    const spec = `---- MODULE AnchorSpec ----
EXTENDS Naturals
VARIABLES x

Init == x = 0

\\* @code src/app.ts:10-15 role=transition symbol=doStep
Step == x' = (x + 1) % 3

\\* @code src/app.ts:20-25 role=transition symbol=doDead
Dead == x = 99 /\\ x' = 0

Next == Step \\/ Dead
====
`;
    const cfg = `INIT Init
NEXT Next
`;
    writeSpec(dir, 'AnchorSpec', spec, cfg);

    const analysisFile = path.join(dir, 'analysis.json');
    const r = cli(['-json', '-analyze', '-analyze-out', analysisFile, 'AnchorSpec.tla'], dir);
    assert.equal(r.code, 0, r.out);
    const parsed = JSON.parse(fs.readFileSync(analysisFile, 'utf8'));
    const deadFinding = parsed.findings.find((f: any) => f.kind === 'dead_action' && f.owner === 'Dead');
    assert.ok(deadFinding && deadFinding.probeAnchor, 'expected probeAnchor on dead_action finding');

    const rBridge = cli(['bridge', '-analysis', analysisFile, '-spec', 'AnchorSpec.tla', '-json'], dir);
    assert.equal(rBridge.code, 0, rBridge.out);
    const b = JSON.parse(rBridge.out);
    const deadItem = b.items.find((it: any) => it.symbol === 'doDead');
    assert.ok(deadItem, 'expected doDead bridge item');
    assert.equal(deadItem.findingKind, 'dead_action', 'findingKind must flow from probeAnchor');
    assert.ok(deadItem.caveats.includes('bounded_model'), `expected bounded_model caveat, got ${deadItem.caveats}`);

    // Backward compatibility: legacy findings using "anchor" still work.
    const legacy = JSON.parse(JSON.stringify(parsed));
    for (const f of legacy.findings) {
      if (f.probeAnchor) {
        f.anchor = f.probeAnchor;
        delete f.probeAnchor;
      }
    }
    const legacyFile = path.join(dir, 'legacy-analysis.json');
    fs.writeFileSync(legacyFile, JSON.stringify(legacy));
    const rLegacy = cli(['bridge', '-analysis', legacyFile, '-spec', 'AnchorSpec.tla', '-json'], dir);
    assert.equal(rLegacy.code, 0, rLegacy.out);
    const bLegacy = JSON.parse(rLegacy.out);
    assert.equal(bLegacy.items.find((it: any) => it.symbol === 'doDead').findingKind, 'dead_action');
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('analyze-sweep + bridge: identical configs, VIEW, unmatched coverage, and missing probes fail closed (no dead_code_candidate exit 24)', () => {
  const dir = mkTmp('view-sweep');
  try {
    const spec = `---- MODULE Flips ----
EXTENDS Naturals
CONSTANT N
VARIABLES a, b

V == a

Init == a = 0 /\\ b = 0

\\* @code src/flips.ts:10-15 role=transition symbol=doFlip
Flip == a' = (a + 1) % 2 /\\ b' = (b + 1) % N

\\* @code src/flips.ts:20-25 role=transition symbol=doClear
Clear == b = 2 /\\ a' = 0 /\\ b' = 0

Next == Flip \\/ Clear
====
`;
    const cfgNoView = `INIT Init
NEXT Next
CONSTANT N = 3
`;
    const cfgViewA = `INIT Init
NEXT Next
CONSTANT N = 3
VIEW V
`;
    const cfgViewB = `INIT Init
NEXT Next
CONSTANT N = 3
VIEW V
`;
    const cfgViewLarger = `INIT Init
NEXT Next
CONSTANT N = 5
VIEW V
`;
    fs.writeFileSync(path.join(dir, 'Flips.tla'), spec);
    fs.writeFileSync(path.join(dir, 'noview.cfg'), cfgNoView);
    fs.writeFileSync(path.join(dir, 'viewA.cfg'), cfgViewA);
    fs.writeFileSync(path.join(dir, 'viewB.cfg'), cfgViewB);
    fs.writeFileSync(path.join(dir, 'viewLarger.cfg'), cfgViewLarger);

    // Without VIEW V, Clear yields successors (live).
    const rNoView = cli(['-json', '-config', 'noview.cfg', '-analyze', 'Flips.tla'], dir);
    assert.equal(rNoView.code, 0, rNoView.out);
    const noViewA = JSON.parse(rNoView.out).analysis;
    const clearNoView = noViewA.probes.find((p: any) => p.owner === 'Clear' && p.kind === 'action');
    assert.ok(clearNoView && clearNoView.yielded > 0, 'Clear must yield successors without VIEW');

    // 1. Two identical configs with VIEW V must NOT become sweepConfirmed=true and must carry caveats.
    const dupViewSweep = path.join(dir, 'dup-view-sweep.json');
    const rDupView = cli(
      ['analyze-sweep', '-configs', 'viewA.cfg,viewB.cfg', '-out', dupViewSweep, '-json', 'Flips.tla'],
      dir,
    );
    assert.equal(rDupView.code, 0, rDupView.out);
    const swDupView = JSON.parse(rDupView.out);
    assert.equal(swDupView.sweepConfirmed, false, 'identical VIEW configs must not be sweepConfirmed');
    assert.ok(swDupView.caveats.includes('view_lossy'), `expected view_lossy in ${swDupView.caveats}`);
    assert.ok(swDupView.caveats.includes('non_distinct_configs'), `expected non_distinct_configs in ${swDupView.caveats}`);
    const clearFinding = swDupView.findings.find((f: any) => f.owner === 'Clear');
    assert.ok(clearFinding, 'expected Clear finding under VIEW');
    assert.notEqual(clearFinding.confidence, 'sweep_confirmed');
    assert.ok(clearFinding.caveats.includes('view_lossy'));

    // Bridge with -fail-on dead MUST fail closed (exit 0, not 24, verdict inconclusive, caveats populated).
    const rBridgeDupView = cli(
      ['bridge', '-analysis', dupViewSweep, '-spec', 'Flips.tla', '-fail-on', 'dead', '-json'],
      dir,
    );
    assert.equal(rBridgeDupView.code, 0, `expected exit 0 under VIEW, got ${rBridgeDupView.code}: ${rBridgeDupView.out}`);
    const bDupView = JSON.parse(rBridgeDupView.out);
    const clearItem = bDupView.items.find((it: any) => it.symbol === 'doClear');
    assert.equal(clearItem.verdict, 'inconclusive');
    assert.ok(clearItem.caveats.includes('view_lossy'), `expected view_lossy caveat on bridge item, got ${clearItem.caveats}`);

    // 2. Two distinct configs that BOTH use VIEW V must also refuse sweepConfirmed and fail closed in bridge.
    const distViewSweep = path.join(dir, 'dist-view-sweep.json');
    const rDistView = cli(
      ['analyze-sweep', '-configs', 'viewA.cfg,viewLarger.cfg', '-out', distViewSweep, '-json', 'Flips.tla'],
      dir,
    );
    assert.equal(rDistView.code, 0, rDistView.out);
    const swDistView = JSON.parse(rDistView.out);
    assert.equal(swDistView.sweepConfirmed, false, 'lossy VIEW sweep must not set sweepConfirmed=true');
    assert.ok(swDistView.caveats.includes('view_lossy'));
    const rBridgeDistView = cli(
      ['bridge', '-analysis', distViewSweep, '-spec', 'Flips.tla', '-fail-on', 'dead', '-json'],
      dir,
    );
    assert.equal(rBridgeDistView.code, 0, `expected exit 0 for distinct VIEW sweep, got ${rBridgeDistView.code}`);
    assert.equal(JSON.parse(rBridgeDistView.out).items.find((it: any) => it.symbol === 'doClear').verdict, 'inconclusive');

    // 3. Two identical CLEAN configs (no VIEW) must still refuse sweepConfirmed.
    const specDead = `---- MODULE IdentClean ----
EXTENDS Naturals
VARIABLES x
Init == x = 0
\\* @code src/clean.ts:10-12 role=transition symbol=incFn
Inc == x' = (x + 1) % 3
\\* @code src/clean.ts:20-22 role=transition symbol=deadFn
Dead == x = 99 /\\ x' = 0
Next == Inc \\/ Dead
====
`;
    const cfgClean = `INIT Init\nNEXT Next\n`;
    fs.writeFileSync(path.join(dir, 'IdentClean.tla'), specDead);
    fs.writeFileSync(path.join(dir, 'clean1.cfg'), cfgClean);
    fs.writeFileSync(path.join(dir, 'clean2.cfg'), cfgClean);
    const identSweep = path.join(dir, 'ident-clean-sweep.json');
    const rIdent = cli(['analyze-sweep', '-configs', 'clean1.cfg,clean2.cfg', '-out', identSweep, '-json', 'IdentClean.tla'], dir);
    assert.equal(rIdent.code, 0, rIdent.out);
    const swIdent = JSON.parse(rIdent.out);
    assert.equal(swIdent.sweepConfirmed, false, 'identical clean configs must not be sweepConfirmed');
    assert.ok(swIdent.caveats.includes('non_distinct_configs'));
    const rBridgeIdent = cli(['bridge', '-analysis', identSweep, '-spec', 'IdentClean.tla', '-fail-on', 'dead', '-json'], dir);
    assert.equal(rBridgeIdent.code, 0, `expected exit 0 on non-distinct sweep, got ${rBridgeIdent.code}`);

    // 4. Bridge fail-closed checks on forged/incomplete analysis inputs:
    //    (a) sweepConfirmed=true + view_lossy caveat -> exit 0, inconclusive
    //    (b) missing probe instrumentation (reached=0) -> exit 0, inconclusive
    //    (c) -lcov provided but file unmatched (lcovMatched=false) -> exit 0, inconclusive
    const forgedView = path.join(dir, 'forged-view.json');
    fs.writeFileSync(
      forgedView,
      JSON.stringify({
        exhaustive: true,
        sweepConfirmed: true,
        caveats: ['view_lossy'],
        probes: [{ anchor: 'IdentClean:7:1-7:25:action', kind: 'action', owner: 'Dead', module: 'IdentClean', loc: [7, 1, 7, 25], headLoc: [7, 1, 7, 5], reached: 3, taken: 0, yielded: 0 }],
        findings: [{ kind: 'dead_action', probeAnchor: 'IdentClean:7:1-7:25:action', confidence: 'sweep_confirmed', caveats: ['view_lossy'] }],
      }),
    );
    const mapOne = path.join(dir, 'map-one.json');
    fs.writeFileSync(mapOne, JSON.stringify([{ anchor: 'Dead', file: 'src/clean.ts', lines: [20, 22], symbol: 'deadFn', role: 'transition' }]));
    const rForgedView = cli(['bridge', '-analysis', forgedView, '-map', mapOne, '-fail-on', 'dead', '-json'], dir);
    assert.equal(rForgedView.code, 0, `forged view_lossy must exit 0, got ${rForgedView.code}`);
    assert.equal(JSON.parse(rForgedView.out).items[0].verdict, 'inconclusive');

    const missingProbes = path.join(dir, 'missing-probes.json');
    fs.writeFileSync(
      missingProbes,
      JSON.stringify({
        exhaustive: true,
        sweepConfirmed: true,
        caveats: [],
        probes: [{ anchor: 'IdentClean:7:1-7:25:action', kind: 'action', owner: 'Dead', module: 'IdentClean', loc: [7, 1, 7, 25], headLoc: [7, 1, 7, 5], reached: 0, taken: 0, yielded: 0 }],
        findings: [{ kind: 'dead_action', probeAnchor: 'IdentClean:7:1-7:25:action', confidence: 'sweep_confirmed', caveats: [] }],
      }),
    );
    const rMissingProbes = cli(['bridge', '-analysis', missingProbes, '-map', mapOne, '-fail-on', 'dead', '-json'], dir);
    assert.equal(rMissingProbes.code, 0, `missing probe instrumentation must exit 0, got ${rMissingProbes.code}`);
    assert.equal(JSON.parse(rMissingProbes.out).items[0].verdict, 'inconclusive');
    assert.ok(JSON.parse(rMissingProbes.out).items[0].caveats.includes('missing_probe_instrumentation'));

    const cleanConfirmed = path.join(dir, 'clean-confirmed.json');
    fs.writeFileSync(
      cleanConfirmed,
      JSON.stringify({
        exhaustive: true,
        sweepConfirmed: true,
        caveats: [],
        probes: [{ anchor: 'IdentClean:7:1-7:25:action', kind: 'action', owner: 'Dead', module: 'IdentClean', loc: [7, 1, 7, 25], headLoc: [7, 1, 7, 5], reached: 5, taken: 0, yielded: 0 }],
        findings: [{ kind: 'dead_action', probeAnchor: 'IdentClean:7:1-7:25:action', confidence: 'sweep_confirmed', caveats: [] }],
      }),
    );
    const unrelatedLcov = path.join(dir, 'unrelated.lcov');
    fs.writeFileSync(unrelatedLcov, 'TN:\nSF:src/other.ts\nDA:1,1\nend_of_record\n');
    const rUnmatchedLcov = cli(
      ['bridge', '-analysis', cleanConfirmed, '-map', mapOne, '-lcov', unrelatedLcov, '-fail-on', 'dead', '-json'],
      dir,
    );
    assert.equal(rUnmatchedLcov.code, 0, `unmatched LCOV file must exit 0, got ${rUnmatchedLcov.code}`);
    const bUnmatched = JSON.parse(rUnmatchedLcov.out);
    assert.equal(bUnmatched.items[0].lcovMatched, false);
    assert.equal(bUnmatched.items[0].verdict, 'inconclusive');
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('simulate -analyze: records action probe counts and avoids false bridge divergence', () => {
  const dir = mkTmp('sim-probes');
  try {
    const spec = `---- MODULE Counter ----
EXTENDS Naturals
VARIABLES x

Init == x = 0

\\* @code src/counter.ts:5-10 role=transition symbol=inc
Inc == x < 10 /\\ x' = x + 1

Next == Inc
====
`;
    const cfg = `INIT Init
NEXT Next
`;
    writeSpec(dir, 'Counter', spec, cfg);

    // 5 3-step simulations must record 15 action attempts / taken / yielded (not 0!).
    const simAnalysis = path.join(dir, 'sim-analysis.json');
    const rSim = cli(
      ['-json', '-simulate', 'num=5', '-depth', '3', '-seed', '1', '-analyze', '-analyze-out', simAnalysis, 'Counter.tla'],
      dir,
    );
    assert.equal(rSim.code, 0, `simulate failed: ${rSim.out}`);
    const simA = JSON.parse(rSim.out).analysis;
    const incProbe = simA.probes.find((p: any) => p.owner === 'Inc' && p.kind === 'action');
    assert.ok(incProbe, 'expected Inc action probe');
    assert.equal(incProbe.reached, 15, `expected 15 action attempts, got ${incProbe.reached}`);
    assert.equal(incProbe.taken, 15, `expected 15 action taken, got ${incProbe.taken}`);
    assert.equal(incProbe.yielded, 15, `expected 15 action yielded, got ${incProbe.yielded}`);

    // -generate mode must also record action probe counts.
    const rGen = cli(
      ['-json', '-generate', 'num=5', '-depth', '3', '-seed', '1', '-analyze', 'Counter.tla'],
      dir,
    );
    assert.equal(rGen.code, 0, `generate failed: ${rGen.out}`);
    const genA = JSON.parse(rGen.out).analysis;
    const incGen = genA.probes.find((p: any) => p.owner === 'Inc' && p.kind === 'action');
    assert.ok(incGen && incGen.reached === 15 && incGen.taken === 15 && incGen.yielded === 15);

    // Conformance trace + bridge against simAnalysis must NOT emit divergence (exit 23)!
    const traceFile = path.join(dir, 'trace.jsonl');
    fs.writeFileSync(
      traceFile,
      [
        JSON.stringify({ state: { x: 0 } }),
        JSON.stringify({ action: 'Inc', state: { x: 1 } }),
      ].join('\n') + '\n',
    );
    const traceCov = path.join(dir, 'trace-cov.json');
    const rConf = cli(['conform', '-trace', traceFile, '-coverage-out', traceCov, '-json', 'Counter.tla'], dir);
    assert.equal(rConf.code, 0, rConf.out);

    const rBridge = cli(
      ['bridge', '-analysis', simAnalysis, '-spec', 'Counter.tla', '-trace-cov', traceCov, '-json'],
      dir,
    );
    assert.equal(rBridge.code, 0, `expected exit 0 (not divergence 23), got ${rBridge.code}: ${rBridge.out}`);
    const b = JSON.parse(rBridge.out);
    assert.equal(b.items.find((it: any) => it.symbol === 'inc').verdict, 'covered');
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('bridge: rejects failed/ambiguous trace coverage and disambiguates multi-package LCOV paths', () => {
  const dir = mkTmp('trace-lcov');
  try {
    const spec = `---- MODULE MultiPkg ----
EXTENDS Naturals
VARIABLES x

Init == x = 0

Inc == x' = (x + 1) % 3
DeadA == x = 90 /\\ x' = 0
DeadB == x = 91 /\\ x' = 0
DeadAmbig == x = 92 /\\ x' = 0

Next == Inc \\/ DeadA \\/ DeadB \\/ DeadAmbig
====
`;
    const cfg = `INIT Init
NEXT Next
`;
    writeSpec(dir, 'MultiPkg', spec, cfg);

    const analysisFile = path.join(dir, 'analysis.json');
    const rAn = cli(['-json', '-analyze', '-analyze-out', analysisFile, 'MultiPkg.tla'], dir);
    assert.equal(rAn.code, 0, rAn.out);

    // 1. Failed conformance trace must be rejected by bridge (never certifies coverage).
    const badTrace = path.join(dir, 'bad-trace.jsonl');
    fs.writeFileSync(
      badTrace,
      [
        JSON.stringify({ state: { x: 0 } }),
        JSON.stringify({ action: 'Inc', state: { x: 1 } }),
        JSON.stringify({ action: 'Inc', state: { x: 99 } }),
      ].join('\n') + '\n',
    );
    const badCov = path.join(dir, 'bad-cov.json');
    const rBadConf = cli(['conform', '-trace', badTrace, '-coverage-out', badCov, '-json', 'MultiPkg.tla'], dir);
    assert.equal(rBadConf.code, 20, `expected mismatch exit 20, got ${rBadConf.code}`);
    const mapInc = path.join(dir, 'map-inc.json');
    fs.writeFileSync(mapInc, JSON.stringify([{ anchor: 'Inc', file: 'packages/a/src/index.ts', lines: [10, 10], symbol: 'inc', role: 'transition' }]));

    const rBridgeBad = cli(['bridge', '-analysis', analysisFile, '-map', mapInc, '-trace-cov', badCov, '-json'], dir);
    assert.equal(rBridgeBad.code, 1, `expected bridge to reject failed trace-cov with exit 1, got ${rBridgeBad.code}: ${rBridgeBad.out}`);

    // Ambiguous trace-cov must also be rejected.
    const ambigCov = path.join(dir, 'ambig-cov.json');
    fs.writeFileSync(
      ambigCov,
      JSON.stringify({
        schemaVersion: 1,
        trace: 'ambig.jsonl',
        status: 'conforms',
        ambiguousSteps: 2,
        probes: [],
      }),
    );
    const rBridgeAmbigTrace = cli(['bridge', '-analysis', analysisFile, '-map', mapInc, '-trace-cov', ambigCov, '-json'], dir);
    assert.equal(rBridgeAmbigTrace.code, 1, `expected bridge to reject ambiguous trace-cov with exit 1, got ${rBridgeAmbigTrace.code}`);

    // 2. Multi-package LCOV disambiguation:
    //    - packages/a/src/index.ts:10 has 0 hits, packages/b/src/index.ts:10 has 7 hits
    //    - src/exact.ts:5 has 0 hits, packages/other/src/exact.ts:5 has 9 hits
    const lcovFile = path.join(dir, 'multi.lcov');
    fs.writeFileSync(
      lcovFile,
      [
        'TN:',
        'SF:packages/a/src/index.ts',
        'DA:10,0',
        'end_of_record',
        'SF:packages/b/src/index.ts',
        'DA:10,7',
        'end_of_record',
        'SF:src/exact.ts',
        'DA:5,0',
        'end_of_record',
        'SF:packages/other/src/exact.ts',
        'DA:5,9',
        'end_of_record',
        '',
      ].join('\n'),
    );
    const mapMulti = path.join(dir, 'map-multi.json');
    fs.writeFileSync(
      mapMulti,
      JSON.stringify([
        { anchor: 'DeadA', file: 'packages/a/src/index.ts', lines: [10, 10], symbol: 'deadA', role: 'transition' },
        { anchor: 'DeadB', file: 'src/exact.ts', lines: [5, 5], symbol: 'deadB', role: 'transition' },
        { anchor: 'DeadAmbig', file: 'src/index.ts', lines: [10, 10], symbol: 'deadAmbig', role: 'transition' },
      ]),
    );

    const rMulti = cli(['bridge', '-analysis', analysisFile, '-map', mapMulti, '-lcov', lcovFile, '-json'], dir);
    assert.equal(rMulti.code, 0, `expected exit 0 (no cross-package contamination), got ${rMulti.code}: ${rMulti.out}`);
    const bMulti = JSON.parse(rMulti.out);
    const bySym = new Map(bMulti.items.map((it: any) => [it.symbol, it]));

    const itemA: any = bySym.get('deadA');
    assert.equal(itemA.lcovMatched, true);
    assert.equal(itemA.codeHits, 0, 'packages/a/src/index.ts must not be contaminated by packages/b');

    const itemB: any = bySym.get('deadB');
    assert.equal(itemB.lcovMatched, true);
    assert.equal(itemB.codeHits, 0, 'exact match src/exact.ts must win over packages/other/src/exact.ts');

    const itemAmbig: any = bySym.get('deadAmbig');
    assert.equal(itemAmbig.lcovMatched, false, 'ambiguous src/index.ts must not silently match');
    assert.equal(itemAmbig.codeHits, 0, 'ambiguous src/index.ts must not sum unrelated packages');
    assert.equal(itemAmbig.verdict, 'inconclusive');
    assert.ok(
      itemAmbig.caveats.includes('ambiguous_coverage_path'),
      `expected ambiguous_coverage_path caveat, got ${itemAmbig.caveats}`,
    );
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('analyze & bridge ergonomics: init_parameter_variable, nonCaveatedFindings, -go-cover, and untested_in_conformance', () => {
  const dir = mkTmp('ergonomics');
  try {
    // 1. init_parameter_variable + accurate summary.nonCaveatedFindings & strictEligibleFindings
    const paramSpec = `---- MODULE InitParam ----
EXTENDS Naturals
VARIABLES param, fixed, x

Init ==
  /\\ param \\in {1, 2}
  /\\ fixed = 7
  /\\ x = 0

Step ==
  /\\ x' = (x + 1) % 3
  /\\ UNCHANGED <<param, fixed>>

Dead ==
  /\\ x = 99
  /\\ x' = 0
  /\\ UNCHANGED <<param, fixed>>

Next == Step \\/ Dead
Inv == param > 0 /\\ fixed = 7 /\\ x <= 2
====
`;
    const paramCfg = `INIT Init
NEXT Next
INVARIANT Inv
`;
    writeSpec(dir, 'InitParam', paramSpec, paramCfg);

    const rParam = cli(['-json', '-analyze', 'InitParam.tla'], dir);
    assert.equal(rParam.code, 0, rParam.out);
    const pa = JSON.parse(rParam.out).analysis;

    const paramFinding = pa.findings.find((f: any) => f.owner === 'param');
    assert.ok(paramFinding, 'expected finding for param');
    assert.equal(paramFinding.kind, 'init_parameter_variable');
    assert.equal(paramFinding.severity, 'info');
    assert.ok(
      !pa.findings.some((f: any) => f.kind === 'static_constant_variable' && f.owner === 'param'),
      'param must not be reported as static_constant_variable',
    );
    assert.ok(
      pa.findings.some((f: any) => f.kind === 'static_constant_variable' && f.owner === 'fixed'),
      'fixed must still be reported as static_constant_variable',
    );

    const trueNonCaveated = pa.findings.filter((f: any) => f.caveats.length === 0).length;
    assert.equal(
      pa.summary.nonCaveatedFindings,
      trueNonCaveated,
      `nonCaveatedFindings (${pa.summary.nonCaveatedFindings}) must exclude bounded_model findings (expected ${trueNonCaveated})`,
    );
    assert.equal(typeof pa.summary.strictEligibleFindings, 'number');

    // Pure bounded-only spec: nonCaveatedFindings must be 0!
    const boundedSpec = `---- MODULE BoundedOnly ----
EXTENDS Naturals
VARIABLES x
Init == x = 0
Step == x' = (x + 1) % 3
Dead == x = 99 /\\ x' = 0
Next == Step \\/ Dead
====
`;
    writeSpec(dir, 'BoundedOnly', boundedSpec, 'INIT Init\nNEXT Next\n');
    const rBounded = cli(['-json', '-analyze', 'BoundedOnly.tla'], dir);
    assert.equal(rBounded.code, 0, rBounded.out);
    const ba = JSON.parse(rBounded.out).analysis;
    assert.equal(ba.summary.totalFindings, 1);
    assert.equal(ba.summary.nonCaveatedFindings, 0, 'bounded_model finding must not be counted in nonCaveatedFindings');
    assert.equal(ba.summary.strictEligibleFindings, 1);

    // 2. -go-cover + untested_in_conformance in bridge
    const goSpec = `---- MODULE GoBridge ----
EXTENDS Naturals
CONSTANT N
VARIABLES x

Init == x = 0

\\* @code pkg/engine.go:10-20 role=transition symbol=Inc
Inc == x < N /\\ x' = x + 1

\\* @code pkg/engine.go:22-30 role=transition symbol=Reset
Reset == x = N /\\ x' = 0

\\* @code pkg/engine.go:32-40 role=transition symbol=Dead
Dead == x = 99 /\\ x' = 0

Next == Inc \\/ Reset \\/ Dead
====
`;
    fs.writeFileSync(path.join(dir, 'GoBridge.tla'), goSpec);
    fs.writeFileSync(path.join(dir, 'small.cfg'), 'INIT Init\nNEXT Next\nCONSTANT N = 2\n');
    fs.writeFileSync(path.join(dir, 'large.cfg'), 'INIT Init\nNEXT Next\nCONSTANT N = 4\n');

    const goSweep = path.join(dir, 'go-sweep.json');
    const rGoSweep = cli(['analyze-sweep', '-configs', 'small.cfg,large.cfg', '-out', goSweep, '-json', 'GoBridge.tla'], dir);
    assert.equal(rGoSweep.code, 0, rGoSweep.out);

    const traceFile = path.join(dir, 'go-trace.jsonl');
    fs.writeFileSync(
      traceFile,
      [
        JSON.stringify({ state: { x: 0 } }),
        JSON.stringify({ action: 'Inc', state: { x: 1 } }),
      ].join('\n') + '\n',
    );
    const goTraceCov = path.join(dir, 'go-trace-cov.json');
    const rGoConf = cli(['conform', '-config', 'small.cfg', '-trace', traceFile, '-coverage-out', goTraceCov, '-json', 'GoBridge.tla'], dir);
    assert.equal(rGoConf.code, 0, rGoConf.out);

    const goCover = path.join(dir, 'cover.out');
    fs.writeFileSync(
      goCover,
      [
        'mode: count',
        'github.com/example/repo/pkg/engine.go:10.1,20.2 3 5',
        'github.com/example/repo/pkg/engine.go:22.1,30.2 2 4',
        'github.com/example/repo/pkg/engine.go:32.1,40.2 1 0',
        '',
      ].join('\n'),
    );

    const rGoBridge = cli(
      ['bridge', '-analysis', goSweep, '-spec', 'GoBridge.tla', '-trace-cov', goTraceCov, '-go-cover', goCover, '-json'],
      dir,
    );
    assert.equal(rGoBridge.code, 0, `expected exit 0 for GoBridge, got ${rGoBridge.code}: ${rGoBridge.out}`);
    const gb = JSON.parse(rGoBridge.out);
    const gBySym = new Map(gb.items.map((it: any) => [it.symbol, it]));

    const gInc: any = gBySym.get('Inc');
    assert.equal(gInc.verdict, 'covered');
    assert.equal(gInc.lcovMatched, true);
    assert.ok(gInc.traceHits > 0 && gInc.codeHits > 0);

    const gReset: any = gBySym.get('Reset');
    assert.equal(gReset.verdict, 'untested_in_conformance', 'traceHits=0 && codeHits>0 must be untested_in_conformance');
    assert.equal(gReset.lcovMatched, true);
    assert.equal(gReset.traceHits, 0);
    assert.ok(gReset.codeHits > 0);

    const gDead: any = gBySym.get('Dead');
    assert.equal(gDead.verdict, 'dead_code_candidate');
    assert.equal(gDead.lcovMatched, true);
    assert.equal(gDead.codeHits, 0);
    assert.equal(gb.summary.untestedInConformance, 1);

    // Go cover hitting Dead must trigger spec_code_divergence (exit 23).
    const goCoverDiv = path.join(dir, 'cover-div.out');
    fs.writeFileSync(
      goCoverDiv,
      [
        'mode: set',
        'github.com/example/repo/pkg/engine.go:32.1,40.2 1 1',
        '',
      ].join('\n'),
    );
    const rGoDiv = cli(
      ['bridge', '-analysis', goSweep, '-spec', 'GoBridge.tla', '-go-cover', goCoverDiv, '-json'],
      dir,
    );
    assert.equal(rGoDiv.code, 23, `expected exit 23 from -go-cover divergence, got ${rGoDiv.code}: ${rGoDiv.out}`);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('analyze-sweep & bridge soundness: identical state graphs, fruitless_branch, VIEW divergence, anchor collisions, ambiguous traces, INSTANCE mutations, and bridge parser/matching edges', () => {
  const dir = mkTmp('soundness-audit');
  try {
    // 1a. Identical explored state space (same distinct/generated, differing only in disabled action attempts)
    // must NOT become sweepConfirmed=true or trigger exit 24.
    const zedSpec = `---- MODULE Zed ----
EXTENDS Naturals
CONSTANT Extra
VARIABLES x

Init == x = 0

\\* @code src/zed.ts:10-12 role=transition symbol=Inc
Inc == x' = (x + 1) % 4

\\* @code src/zed.ts:20-22 role=transition symbol=Dead
Dead == \\E k \\in Extra : x = 99 /\\ k = k /\\ x' = 0

Next == Inc \\/ Dead
====
`;
    fs.writeFileSync(path.join(dir, 'Zed.tla'), zedSpec);
    fs.writeFileSync(path.join(dir, 'Zed.cfg'), 'INIT Init\nNEXT Next\nCONSTANT Extra = {1, 2}\n');
    fs.writeFileSync(path.join(dir, 'Zed.empty.cfg'), 'INIT Init\nNEXT Next\nCONSTANT Extra = {}\n');

    const zedSweepOut = path.join(dir, 'zed-sweep.json');
    const rZedSweep = cli(
      ['analyze-sweep', '-configs', 'Zed.cfg,Zed.empty.cfg', '-out', zedSweepOut, '-json', 'Zed.tla'],
      dir,
    );
    assert.equal(rZedSweep.code, 0, rZedSweep.out);
    const zedSw = JSON.parse(rZedSweep.out);
    assert.equal(zedSw.runs[0].distinct, zedSw.runs[1].distinct);
    assert.equal(zedSw.runs[0].generated, zedSw.runs[1].generated);
    assert.equal(zedSw.sweepConfirmed, false, 'identical (distinct, generated) runs must not set sweepConfirmed=true');
    assert.ok(zedSw.caveats.includes('non_distinct_configs'), 'expected non_distinct_configs caveat');

    const rZedBridge = cli(
      ['bridge', '-analysis', zedSweepOut, '-spec', 'Zed.tla', '-fail-on', 'dead', '-json'],
      dir,
    );
    assert.equal(rZedBridge.code, 0, `identical state-space sweep must not exit 24: ${rZedBridge.out}`);
    const zedBr = JSON.parse(rZedBridge.out);
    assert.equal(zedBr.summary.deadCodeCandidates, 0);

    // 1a-ii. Same distinct state count with different generated count (duplicate transition) must STILL
    // refuse sweepConfirmed=true and not trigger exit 24.
    const dupEdgeSpec = `---- MODULE DupEdge ----
EXTENDS Naturals
CONSTANT K
VARIABLES x

Init == x = 0

\\* @code src/dup.ts:10-12 role=transition symbol=Inc
Inc == x' = (x + 1) % 4

ExtraDup == \\E k \\in K : x = 0 /\\ k = k /\\ x' = 1

\\* @code src/dup.ts:20-22 role=transition symbol=Dead
Dead == x = 99 /\\ x' = 0

Next == Inc \\/ ExtraDup \\/ Dead
====
`;
    fs.writeFileSync(path.join(dir, 'DupEdge.tla'), dupEdgeSpec);
    fs.writeFileSync(path.join(dir, 'DupEdge.empty.cfg'), 'INIT Init\nNEXT Next\nCONSTANT K = {}\n');
    fs.writeFileSync(path.join(dir, 'DupEdge.six.cfg'), 'INIT Init\nNEXT Next\nCONSTANT K = {6}\n');

    const dupSweepOut = path.join(dir, 'dup-edge-sweep.json');
    const rDupSweep = cli(
      ['analyze-sweep', '-configs', 'DupEdge.empty.cfg,DupEdge.six.cfg', '-out', dupSweepOut, '-json', 'DupEdge.tla'],
      dir,
    );
    assert.equal(rDupSweep.code, 0, rDupSweep.out);
    const dupSw = JSON.parse(rDupSweep.out);
    assert.equal(dupSw.runs[0].distinct, dupSw.runs[1].distinct, 'distinct state count must be identical');
    assert.notEqual(dupSw.runs[0].generated, dupSw.runs[1].generated, 'generated count differs via duplicate transition');
    assert.equal(dupSw.sweepConfirmed, false, 'same distinct count with bumped generated count must not set sweepConfirmed=true');
    assert.ok(dupSw.caveats.includes('non_distinct_configs'));

    const rDupBridge = cli(
      ['bridge', '-analysis', dupSweepOut, '-spec', 'DupEdge.tla', '-fail-on', 'dead', '-json'],
      dir,
    );
    assert.equal(rDupBridge.code, 0, `duplicate-transition sweep must not exit 24: ${rDupBridge.out}`);
    assert.equal(JSON.parse(rDupBridge.out).summary.deadCodeCandidates, 0);

    // 1b. Fruitless IF-ELSE branch (taken > 0, yielded == 0) is NOT unreachable dead code and must NOT exit 24.
    const iffSpec = `---- MODULE Iff ----
EXTENDS Naturals
CONSTANT N
VARIABLES x

Init == x = 0

Step ==
  /\\ IF x < N
     THEN x' = x + 1
     ELSE x' = 0
  /\\ x' > 0

Wrap == x = N /\\ x' = 0

Next == Step \\/ Wrap
====
`;
    fs.writeFileSync(path.join(dir, 'Iff.tla'), iffSpec);
    fs.writeFileSync(path.join(dir, 'Iff.small.cfg'), 'INIT Init\nNEXT Next\nCONSTANT N = 2\n');
    fs.writeFileSync(path.join(dir, 'Iff.large.cfg'), 'INIT Init\nNEXT Next\nCONSTANT N = 4\n');

    const iffSweepOut = path.join(dir, 'iff-sweep.json');
    const rIffSweep = cli(
      ['analyze-sweep', '-configs', 'Iff.small.cfg,Iff.large.cfg', '-out', iffSweepOut, '-json', 'Iff.tla'],
      dir,
    );
    assert.equal(rIffSweep.code, 0, rIffSweep.out);
    const iffSw = JSON.parse(rIffSweep.out);
    const elseProbe = iffSw.probes.find((p: any) => p.kind === 'if_else');
    assert.ok(elseProbe, 'expected if_else probe in Iff');
    assert.ok(elseProbe.taken > 0 && elseProbe.yielded === 0, `expected taken>0 && yielded==0, got ${JSON.stringify(elseProbe)}`);
    const iffFinding = iffSw.findings.find((f: any) => f.probeAnchor === elseProbe.anchor);
    assert.ok(iffFinding && iffFinding.kind === 'fruitless_branch', 'expected fruitless_branch finding');

    const iffMap = path.join(dir, 'iff-map.json');
    fs.writeFileSync(
      iffMap,
      JSON.stringify([{ anchor: elseProbe.anchor, file: 'src/iff.ts', lines: [10, 12], role: 'transition', symbol: 'elseBranch' }]),
    );
    const rIffBridge = cli(
      ['bridge', '-analysis', iffSweepOut, '-map', iffMap, '-fail-on', 'any', '-json'],
      dir,
    );
    assert.equal(rIffBridge.code, 0, `fruitless_branch (taken>0) must not exit 23 or 24: ${rIffBridge.out}`);
    const iffBr = JSON.parse(rIffBridge.out);
    assert.equal(iffBr.summary.deadCodeCandidates, 0);
    assert.equal(iffBr.summary.specCodeDivergence, 0);
    assert.equal(iffBr.items[0].verdict, 'inconclusive');
    assert.ok(iffBr.items[0].caveats.includes('non_yielding_branch'));

    // 2. False exit 23 under VIEW: both mapped and unmapped divergence paths must downgrade to inconclusive (exit 0).
    const viewDivSpec = `---- MODULE ViewDiv ----
EXTENDS Naturals
VARIABLES x, y

Init == x = 2 /\\ y = 0

\\* @code src/view.ts:10-12 role=transition symbol=ActA
ActA == x = 2 /\\ x' = 3 /\\ y' = 0

\\* @code src/view.ts:20-22 role=transition symbol=ActB
ActB == x = 2 /\\ y = 0 /\\ x' = 3 /\\ y' = 1

Wrap == x = 3 /\\ x' = 2 /\\ y' = 0

Next == ActA \\/ ActB \\/ Wrap
V == x
====
`;
    fs.writeFileSync(path.join(dir, 'ViewDiv.tla'), viewDivSpec);
    fs.writeFileSync(path.join(dir, 'ViewDiv.view.cfg'), 'INIT Init\nNEXT Next\nVIEW V\n');
    fs.writeFileSync(path.join(dir, 'ViewDiv.plain.cfg'), 'INIT Init\nNEXT Next\n');

    const viewAnalysis = path.join(dir, 'view-analysis.json');
    const rViewAn = cli(
      ['-json', '-analyze', '-analyze-out', viewAnalysis, '-config', 'ViewDiv.view.cfg', 'ViewDiv.tla'],
      dir,
    );
    assert.equal(rViewAn.code, 0, rViewAn.out);
    const va = JSON.parse(rViewAn.out).analysis;
    assert.ok(va.caveats.includes('view_lossy'), 'expected view_lossy caveat');

    const viewTrace = path.join(dir, 'view-trace.jsonl');
    fs.writeFileSync(
      viewTrace,
      [
        JSON.stringify({ state: { x: 2, y: 0 } }),
        JSON.stringify({ action: 'ActB', state: { x: 3, y: 1 } }),
      ].join('\n') + '\n',
    );
    const viewTraceCov = path.join(dir, 'view-trace-cov.json');
    const rViewConf = cli(
      ['conform', '-config', 'ViewDiv.plain.cfg', '-trace', viewTrace, '-coverage-out', viewTraceCov, '-json', 'ViewDiv.tla'],
      dir,
    );
    assert.equal(rViewConf.code, 0, rViewConf.out);

    // 2a. Mapped ActB under VIEW must downgrade to inconclusive (exit 0, not exit 23).
    const rViewBrMapped = cli(
      ['bridge', '-analysis', viewAnalysis, '-spec', 'ViewDiv.tla', '-trace-cov', viewTraceCov, '-fail-on', 'divergence', '-json'],
      dir,
    );
    assert.equal(rViewBrMapped.code, 0, `VIEW analysis must not emit exit 23 on mapped probe: ${rViewBrMapped.out}`);
    const vbm = JSON.parse(rViewBrMapped.out);
    assert.equal(vbm.summary.specCodeDivergence, 0);

    // 2b. Unmapped ActB under VIEW (no -spec / -map) must also downgrade to inconclusive (exit 0, not exit 23).
    const rViewBrUnmapped = cli(
      ['bridge', '-analysis', viewAnalysis, '-trace-cov', viewTraceCov, '-fail-on', 'divergence', '-json'],
      dir,
    );
    assert.equal(rViewBrUnmapped.code, 0, `VIEW analysis must not emit exit 23 on unmapped probe: ${rViewBrUnmapped.out}`);
    const vbu = JSON.parse(rViewBrUnmapped.out);
    assert.equal(vbu.summary.specCodeDivergence, 0);

    // 3. Anchor collisions: INSTANCE-derived actions sharing identical loc span get distinct anchors
    // and never share trace coverage credit.
    const collInnerSpec = `---- MODULE CollInner ----
EXTENDS Naturals
VARIABLE v
Un == v = 0 /\\ v' = 1
Dis == v = 1 /\\ v' = 0
====
`;
    const collOuterSpec = `---- MODULE CollOuter ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
INSTANCE CollInner WITH v <- x
Next == Un \\/ Dis
====
`;
    fs.writeFileSync(path.join(dir, 'CollInner.tla'), collInnerSpec);
    writeSpec(dir, 'CollOuter', collOuterSpec, 'INIT Init\nNEXT Next\n');

    const collAnPath = path.join(dir, 'coll-an.json');
    const rCollAn = cli(['-json', '-analyze', '-analyze-out', collAnPath, 'CollOuter.tla'], dir);
    assert.equal(rCollAn.code, 0, rCollAn.out);
    const collProbes = JSON.parse(rCollAn.out).analysis.probes;
    const unProbe = collProbes.find((p: any) => p.kind === 'action' && p.owner === 'Un');
    const disProbe = collProbes.find((p: any) => p.kind === 'action' && p.owner === 'Dis');
    assert.ok(unProbe && disProbe, `expected both Un and Dis action probes, got ${JSON.stringify(collProbes)}`);
    assert.deepEqual(unProbe.loc, disProbe.loc, 'Un and Dis share identical INSTANCE loc');
    assert.notEqual(unProbe.anchor, disProbe.anchor, 'distinct actions must have distinct probe anchors');
    assert.ok(unProbe.anchor.endsWith(':Un'), `expected :Un suffix in ${unProbe.anchor}`);
    assert.ok(disProbe.anchor.endsWith(':Dis'), `expected :Dis suffix in ${disProbe.anchor}`);

    // End-to-end: trace executing ONLY Un must certify Un as covered and Dis as untested_live_branch.
    const collTrace = path.join(dir, 'coll-trace.jsonl');
    fs.writeFileSync(
      collTrace,
      [JSON.stringify({ state: { x: 0 } }), JSON.stringify({ action: 'Un', state: { x: 1 } })].join('\n') + '\n',
    );
    const collTcPath = path.join(dir, 'coll-tc.json');
    const rCollConf = cli(
      ['conform', '-config', 'CollOuter.cfg', '-trace', collTrace, '-coverage-out', collTcPath, '-json', 'CollOuter.tla'],
      dir,
    );
    assert.equal(rCollConf.code, 0, rCollConf.out);
    const collMapPath = path.join(dir, 'coll-map.json');
    fs.writeFileSync(
      collMapPath,
      JSON.stringify([
        { anchor: 'Un', file: 'src/c.ts', lines: [1, 5], role: 'transition', symbol: 'un' },
        { anchor: 'Dis', file: 'src/c.ts', lines: [10, 15], role: 'transition', symbol: 'dis' },
      ]),
    );
    const rCollBr = cli(
      ['bridge', '-analysis', collAnPath, '-map', collMapPath, '-trace-cov', collTcPath, '-json'],
      dir,
    );
    assert.equal(rCollBr.code, 0, rCollBr.out);
    const collBySym = new Map(JSON.parse(rCollBr.out).items.map((it: any) => [it.symbol, it]));
    assert.equal((collBySym.get('un') as any).verdict, 'covered');
    assert.equal((collBySym.get('dis') as any).verdict, 'untested_live_branch', 'trace executing only Un must not certify Dis as covered');
    assert.equal((collBySym.get('dis') as any).traceHits, 0);

    // Defense-in-depth: even if legacy JSON has identical anchor strings for Un and Dis, trace hitting only Un
    // must NEVER certify Dis as covered.
    const legacyAnPath = path.join(dir, 'legacy-coll-an.json');
    fs.writeFileSync(
      legacyAnPath,
      JSON.stringify({
        schemaVersion: 1,
        mode: 'all',
        exhaustive: true,
        sweepConfirmed: false,
        caveats: [],
        probes: [
          { anchor: 'C:5:1-5:24:action', kind: 'action', owner: 'Un', module: 'C', loc: [5, 1, 5, 24], headLoc: [5, 1, 5, 3], reached: 2, taken: 1, yielded: 1 },
          { anchor: 'C:5:1-5:24:action', kind: 'action', owner: 'Dis', module: 'C', loc: [5, 1, 5, 24], headLoc: [5, 1, 5, 4], reached: 2, taken: 1, yielded: 1 },
        ],
        findings: [],
      }),
    );
    const legacyTcPath = path.join(dir, 'legacy-coll-tc.json');
    fs.writeFileSync(
      legacyTcPath,
      JSON.stringify({
        schemaVersion: 1,
        status: 'conforms',
        ok: true,
        ambiguous: false,
        ambiguousSteps: 0,
        probes: [
          { anchor: 'C:5:1-5:24:action', kind: 'action', owner: 'Un', taken: 1, yielded: 1 },
          { anchor: 'C:5:1-5:24:action', kind: 'action', owner: 'Dis', taken: 0, yielded: 0 },
        ],
      }),
    );
    const legacyMapPath = path.join(dir, 'legacy-coll-map.json');
    fs.writeFileSync(
      legacyMapPath,
      JSON.stringify([
        { anchor: 'Un', file: 'src/c.ts', lines: [1, 5], role: 'transition', symbol: 'un' },
        { anchor: 'Dis', file: 'src/c.ts', lines: [10, 15], role: 'transition', symbol: 'dis' },
      ]),
    );
    const rLegColl = cli(
      ['bridge', '-analysis', legacyAnPath, '-map', legacyMapPath, '-trace-cov', legacyTcPath, '-json'],
      dir,
    );
    assert.equal(rLegColl.code, 0, rLegColl.out);
    const legColl = JSON.parse(rLegColl.out);
    const legBySym = new Map(legColl.items.map((it: any) => [it.symbol, it]));
    assert.equal((legBySym.get('un') as any).verdict, 'covered');
    assert.equal((legBySym.get('dis') as any).verdict, 'untested_live_branch', 'trace hitting only Un must not certify Dis as covered');
    assert.equal((legBySym.get('dis') as any).traceHits, 0);

    // 4. Ambiguous trace coverage JSON (e.g. stamped by conform with ambiguous/ambiguousSteps/maxCandidates/candidates)
    // must be rejected by bridge (never certifying coverage).
    const plainAnalysis = path.join(dir, 'view-plain-an.json');
    cli(['-json', '-analyze', '-analyze-out', plainAnalysis, '-config', 'ViewDiv.plain.cfg', 'ViewDiv.tla'], dir);
    const ambigCov = path.join(dir, 'ambig-cov.json');
    fs.writeFileSync(
      ambigCov,
      JSON.stringify({
        schemaVersion: 1,
        spec: 'ViewDiv',
        trace: 'ambig-trace.jsonl',
        status: 'conforms',
        ok: true,
        ambiguous: true,
        ambiguousSteps: 1,
        maxCandidates: 2,
        candidates: 2,
        steps: 1,
        probes: [{ anchor: 'ViewDiv:8:9-8:34:action:ActA', kind: 'action', owner: 'ActA', taken: 1, yielded: 1 }],
      }),
    );
    const rAmbigBr = cli(
      ['bridge', '-analysis', plainAnalysis, '-spec', 'ViewDiv.tla', '-trace-cov', ambigCov, '-json'],
      dir,
    );
    assert.equal(rAmbigBr.code, 1, `bridge must reject ambiguous -trace-cov JSON: ${rAmbigBr.out}`);
    assert.match(rAmbigBr.out, /ambiguous/i);

    // Also reject when only maxCandidates > 1 or candidates > 1 is set.
    const ambigCandCov = path.join(dir, 'ambig-cand-cov.json');
    fs.writeFileSync(
      ambigCandCov,
      JSON.stringify({
        schemaVersion: 1,
        spec: 'ViewDiv',
        trace: 'ambig-trace.jsonl',
        status: 'conforms',
        ok: true,
        maxCandidates: 2,
        probes: [{ anchor: 'ViewDiv:8:9-8:34:action:ActA', kind: 'action', owner: 'ActA', taken: 1, yielded: 1 }],
      }),
    );
    const rAmbigCandBr = cli(
      ['bridge', '-analysis', plainAnalysis, '-spec', 'ViewDiv.tla', '-trace-cov', ambigCandCov, '-json'],
      dir,
    );
    assert.equal(rAmbigCandBr.code, 1, `bridge must reject maxCandidates>1 trace-cov: ${rAmbigCandBr.out}`);
    assert.match(rAmbigCandBr.out, /ambiguous/i);

    // 5. HeldBare.tla (INSTANCE WITH v <- x): mutations=5 must NEVER be labeled init_parameter_variable,
    // and -analyze=vars -analyze-strict must behave accurately on real static_constant vs init_parameter.
    const regressDir = path.resolve(here, 'regress');
    const heldCfg = path.join(dir, 'HeldBare.plain.cfg');
    fs.writeFileSync(heldCfg, 'INIT Init\nNEXT Next\n');
    const rHeld = cli(
      ['-json', '-deadlock', '-analyze=vars', '-analyze-strict', '-config', heldCfg, path.join(regressDir, 'HeldBare.tla')],
      dir,
    );
    assert.equal(rHeld.code, 0, `HeldBare has no genuine var defects: ${rHeld.out}`);
    const heldAn = JSON.parse(rHeld.out).analysis;
    assert.equal(heldAn.variables[0].name, 'x');
    assert.equal(heldAn.variables[0].mutations, 5);
    assert.equal(heldAn.variables[0].mutatedInNext, true, 'INSTANCE-substituted variable mutation must set mutatedInNext=true');
    assert.equal(heldAn.findings.length, 0, `HeldBare must not emit bogus init_parameter_variable: ${JSON.stringify(heldAn.findings)}`);

    // Real static_constant_variable (mutations=0, distinctValues=1) MUST still exit 15 under -analyze=vars -analyze-strict.
    const staticConstSpec = `---- MODULE StaticConstStrict ----
EXTENDS Naturals
VARIABLES c, x
Init == c = 1 /\\ x = 0
Next == ((x < 2 /\\ x' = x + c) \\/ (x >= 2 /\\ x' = 0)) /\\ UNCHANGED c
====
`;
    writeSpec(dir, 'StaticConstStrict', staticConstSpec, 'INIT Init\nNEXT Next\n');
    const rStaticStrict = cli(['-json', '-analyze=vars', '-analyze-strict', 'StaticConstStrict.tla'], dir);
    assert.equal(rStaticStrict.code, 15, `static_constant_variable must still exit 15 under -analyze-strict: ${rStaticStrict.out}`);

    // Real init_parameter_variable (mutations=0, distinctValues=2) emits init_parameter_variable and exits 0 under -analyze-strict.
    const initParamSpec = `---- MODULE InitParamStrict ----
EXTENDS Naturals
VARIABLES p, x
Init == p \\in {1, 2} /\\ x = 0
Next == ((x < 3 /\\ x' = (x + p) % 4) \\/ (x = 3 /\\ x' = 0)) /\\ UNCHANGED p
====
`;
    writeSpec(dir, 'InitParamStrict', initParamSpec, 'INIT Init\nNEXT Next\n');
    const rInitParamStrict = cli(['-json', '-analyze=vars', '-analyze-strict', 'InitParamStrict.tla'], dir);
    assert.equal(rInitParamStrict.code, 0, `genuine init_parameter_variable should not fail -analyze-strict: ${rInitParamStrict.out}`);
    const ipAn = JSON.parse(rInitParamStrict.out).analysis;
    assert.ok(ipAn.findings.some((f: any) => f.kind === 'init_parameter_variable' && f.owner === 'p'));

    // 6a. Matching filename with 0 instrumented lines in mapped range must be uninstrumented_range (no exit 24).
    const cleanDeadAn = path.join(dir, 'clean-dead-an.json');
    fs.writeFileSync(
      cleanDeadAn,
      JSON.stringify({
        schemaVersion: 1,
        mode: 'all',
        exhaustive: true,
        sweepConfirmed: true,
        caveats: [],
        probes: [
          { anchor: 'M:5:1-5:20:action:Dead', kind: 'action', owner: 'Dead', module: 'M', loc: [5, 1, 5, 20], headLoc: [5, 1, 5, 5], reached: 10, taken: 0, yielded: 0 },
        ],
        findings: [
          { kind: 'dead_action', probeAnchor: 'M:5:1-5:20:action:Dead', owner: 'Dead', confidence: 'sweep_confirmed', caveats: [] },
        ],
      }),
    );
    const uninstMap = path.join(dir, 'uninst-map.json');
    fs.writeFileSync(
      uninstMap,
      JSON.stringify([{ anchor: 'M:5:1-5:20:action:Dead', file: 'src/s.go', lines: [50, 60], role: 'transition', symbol: 'Dead' }]),
    );
    const uninstGoCov = path.join(dir, 'uninst.cover');
    fs.writeFileSync(uninstGoCov, 'mode: count\nrepo/src/s.go:1.1,5.2 2 10\n');
    const rUninst = cli(
      ['bridge', '-analysis', cleanDeadAn, '-map', uninstMap, '-go-cover', uninstGoCov, '-fail-on', 'dead', '-json'],
      dir,
    );
    assert.equal(rUninst.code, 0, `0 instrumented lines in mapped range must not exit 24: ${rUninst.out}`);
    const uninstBr = JSON.parse(rUninst.out);
    assert.equal(uninstBr.items[0].lcovMatched, false);
    assert.equal(uninstBr.items[0].verdict, 'inconclusive');
    assert.ok(uninstBr.items[0].caveats.includes('uninstrumented_range'));

    // 6b. Absolute path /src/s.go must NOT suffix-match /other/src/s.go (no false exit 23).
    const absMap = path.join(dir, 'abs-map.json');
    fs.writeFileSync(
      absMap,
      JSON.stringify([{ anchor: 'M:5:1-5:20:action:Dead', file: '/src/s.go', lines: [10, 15], role: 'transition', symbol: 'Dead' }]),
    );
    const otherAbsCov = path.join(dir, 'other-abs.cover');
    fs.writeFileSync(otherAbsCov, 'mode: count\n/other/src/s.go:10.1,15.2 2 7\n');
    const rAbsNoMatch = cli(
      ['bridge', '-analysis', cleanDeadAn, '-map', absMap, '-go-cover', otherAbsCov, '-fail-on', 'divergence', '-json'],
      dir,
    );
    assert.equal(rAbsNoMatch.code, 0, `absolute /src/s.go must not match /other/src/s.go: ${rAbsNoMatch.out}`);
    const absBr = JSON.parse(rAbsNoMatch.out);
    assert.equal(absBr.items[0].lcovMatched, false);
    assert.equal(absBr.items[0].codeHits, 0);
    assert.equal(absBr.summary.specCodeDivergence, 0);

    // 6b-ii. Relative mapping src/s.go against LCOV containing BOTH /src/s.go (0 hits) and /other/src/s.go (1 hit)
    // must detect ambiguity (both match src/s.go) instead of dropping /src/s.go and firing false exit 23.
    const relAmbigMap = path.join(dir, 'rel-ambig-map.json');
    fs.writeFileSync(
      relAmbigMap,
      JSON.stringify([{ anchor: 'M:5:1-5:20:action:Dead', file: 'src/s.go', lines: [10, 15], role: 'transition', symbol: 'Dead' }]),
    );
    const relAmbigLcov = path.join(dir, 'rel-ambig.info');
    fs.writeFileSync(
      relAmbigLcov,
      [
        'SF:/src/s.go',
        'DA:10,0',
        'end_of_record',
        'SF:/other/src/s.go',
        'DA:10,1',
        'end_of_record',
        '',
      ].join('\n'),
    );
    const rRelAmbig = cli(
      ['bridge', '-analysis', cleanDeadAn, '-map', relAmbigMap, '-lcov', relAmbigLcov, '-fail-on', 'divergence', '-json'],
      dir,
    );
    assert.equal(rRelAmbig.code, 0, `relative src/s.go vs /src/s.go + /other/src/s.go must be ambiguous, not exit 23: ${rRelAmbig.out}`);
    const relAmbigBr = JSON.parse(rRelAmbig.out);
    assert.equal(relAmbigBr.summary.specCodeDivergence, 0);
    assert.equal(relAmbigBr.items[0].lcovMatched, false);
    assert.equal(relAmbigBr.items[0].codeHits, 0);
    assert.ok(relAmbigBr.items[0].caveats.includes('ambiguous_coverage_path'));
    assert.ok(Array.isArray(relAmbigBr.warnings) && relAmbigBr.warnings.length > 0);

    // 6e. Legacy action anchor compatibility: anchor without :{owner} resolves when unique,
    // and stays unmatched when multiple probes share the same base anchor (no ambiguous cross-crediting).
    const legacyUniqueMap = path.join(dir, 'legacy-unique-map.json');
    fs.writeFileSync(
      legacyUniqueMap,
      JSON.stringify([{ anchor: 'M:5:1-5:20:action', file: 'src/s.go', lines: [10, 15], role: 'transition', symbol: 'DeadLegacy' }]),
    );
    const rLegacyUnique = cli(
      ['bridge', '-analysis', cleanDeadAn, '-map', legacyUniqueMap, '-fail-on', 'none', '-json'],
      dir,
    );
    assert.equal(rLegacyUnique.code, 0, rLegacyUnique.out);
    const legUniqueBr = JSON.parse(rLegacyUnique.out);
    assert.equal(legUniqueBr.items[0].verdict, 'dead_code_candidate', 'unique legacy action anchor without :{owner} must match');
    assert.equal(legUniqueBr.items[0].anchor, 'M:5:1-5:20:action:Dead');

    // Shared-line collision (CollOuter has both :action:Un and :action:Dis with identical base anchor):
    // legacy base anchor without :{owner} must NOT match either probe ambiguously.
    const collBaseAnchor = unProbe.anchor.replace(/:Un$/, '');
    const legacyAmbigCollMap = path.join(dir, 'legacy-ambig-coll-map.json');
    fs.writeFileSync(
      legacyAmbigCollMap,
      JSON.stringify([{ anchor: collBaseAnchor, file: 'src/c.ts', lines: [1, 5], role: 'transition', symbol: 'ambigBase' }]),
    );
    const rLegacyAmbigColl = cli(
      ['bridge', '-analysis', collAnPath, '-map', legacyAmbigCollMap, '-trace-cov', collTcPath, '-json'],
      dir,
    );
    assert.equal(rLegacyAmbigColl.code, 0, rLegacyAmbigColl.out);
    const legAmbigCollBr = JSON.parse(rLegacyAmbigColl.out);
    assert.equal(legAmbigCollBr.items[0].verdict, 'unmatched_mapping', 'ambiguous legacy base anchor shared by Un and Dis must stay unmatched');

    // 6c. Go coverprofile strict validation: reject missing mode:, invalid mode, missing .col, invalid col.
    const badGoProfiles: Array<[string, string]> = [
      ['no-mode.cover', 'pkg/s.go:10.1,15.2 2 1\n'],
      ['bad-mode.cover', 'mode: invalid\npkg/s.go:10.1,15.2 2 1\n'],
      ['no-col.cover', 'mode: count\npkg/s.go:10,15.2 2 1\n'],
      ['bad-col.cover', 'mode: count\npkg/s.go:10.abc,15.2 2 1\n'],
    ];
    for (const [fname, content] of badGoProfiles) {
      const p = path.join(dir, fname);
      fs.writeFileSync(p, content);
      const rBad = cli(['bridge', '-analysis', cleanDeadAn, '-map', uninstMap, '-go-cover', p, '-json'], dir);
      assert.equal(rBad.code, 1, `malformed Go coverprofile ${fname} must exit 1, got ${rBad.code}: ${rBad.out}`);
    }

    // 6d. Simulated always_true_guard with taken=15 + matching trace hit must be covered (NOT unexercised_in_partial_run).
    const simGuardSpec = `---- MODULE SimGuard ----
EXTENDS Naturals
VARIABLES x

Init == x = 0

\\* @code src/guard.ts:10-12 role=guard kind=guard symbol=AlwaysTrueGuard
Step == x >= 0 /\\ x' = (x + 1) % 4

Next == Step
====
`;
    writeSpec(dir, 'SimGuard', simGuardSpec, 'INIT Init\nNEXT Next\n');
    const simGuardAn = path.join(dir, 'sim-guard-an.json');
    const rSimGuard = cli(
      ['-simulate', 'num=5', '-depth', '3', '-seed', '7', '-json', '-analyze', '-analyze-out', simGuardAn, 'SimGuard.tla'],
      dir,
    );
    assert.equal(rSimGuard.code, 0, rSimGuard.out);
    const sga = JSON.parse(rSimGuard.out).analysis;
    const guardProbe = sga.probes.find((p: any) => p.kind === 'guard');
    assert.ok(guardProbe && guardProbe.taken >= 15, `expected guard probe taken>=15, got ${JSON.stringify(guardProbe)}`);
    const guardFinding = sga.findings.find((f: any) => f.probeAnchor === guardProbe.anchor);
    assert.ok(
      guardFinding && guardFinding.kind === 'unexercised_in_partial_run' && guardFinding.originalKind === 'always_true_guard',
      `expected downgraded always_true_guard finding, got ${JSON.stringify(guardFinding)}`,
    );

    const simGuardTrace = path.join(dir, 'sim-guard-trace.jsonl');
    fs.writeFileSync(
      simGuardTrace,
      [JSON.stringify({ state: { x: 0 } }), JSON.stringify({ action: 'Step', state: { x: 1 } })].join('\n') + '\n',
    );
    const simGuardTc = path.join(dir, 'sim-guard-tc.json');
    const rSimGuardConf = cli(
      ['conform', '-config', 'SimGuard.cfg', '-trace', simGuardTrace, '-coverage-out', simGuardTc, '-json', 'SimGuard.tla'],
      dir,
    );
    assert.equal(rSimGuardConf.code, 0, rSimGuardConf.out);

    const rSimGuardBr = cli(
      ['bridge', '-analysis', simGuardAn, '-spec', 'SimGuard.tla', '-trace-cov', simGuardTc, '-json'],
      dir,
    );
    assert.equal(rSimGuardBr.code, 0, rSimGuardBr.out);
    const sgBr = JSON.parse(rSimGuardBr.out);
    assert.equal(sgBr.items.length, 1);
    assert.equal(
      sgBr.items[0].verdict,
      'covered',
      `simulated always_true_guard with taken>=15 and trace hit must be covered, not ${sgBr.items[0].verdict}`,
    );
    assert.equal(sgBr.items[0].specStatus, 'live');
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});
