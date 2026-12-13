// Tests for `everystate schedule` (actions, pairs, boundaries, faults + conform round-trip),
// CLI `everystate stepper` interactive stdin/stdout JSON-RPC, and WASM `createStepper`.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { spawn, spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import readline from 'node:readline';
import { conform, createStepper } from '../wasm/everystate.mjs';

const here = import.meta.dirname;
const bin = path.resolve(here, '../target/release/everystate');

function cli(args: string[], cwd: string) {
  const r = spawnSync(bin, args, { cwd, encoding: 'utf8' });
  return { code: r.status, out: r.stdout, err: r.stderr };
}

function mkTmp(prefix: string): string {
  return fs.mkdtempSync(path.join(os.tmpdir(), `everystate-sched-${prefix}-`));
}

function writeSpec(dir: string, name: string, tla: string, cfg: string) {
  fs.writeFileSync(path.join(dir, `${name}.tla`), tla);
  fs.writeFileSync(path.join(dir, `${name}.cfg`), cfg);
}

interface ExportedStep {
  step: number;
  action: string;
  params?: unknown[];
  isFault: boolean;
  expectedState: Record<string, unknown>;
}

interface ExportedSchedule {
  id: string;
  goal: string;
  faultCount: number;
  length: number;
  initialState: Record<string, unknown>;
  steps: ExportedStep[];
}

interface ScheduleReport {
  spec: string;
  target: string;
  exploredStates: number;
  complete: boolean;
  coverage: { covered: number; total: number };
  schedules: ExportedSchedule[];
}

function scheduleToTrace(s: ExportedSchedule) {
  const rows: Record<string, unknown>[] = [{ state: s.initialState }];
  for (const st of s.steps) {
    const row: Record<string, unknown> = { action: st.action, state: st.expectedState };
    if (st.params !== undefined) row.params = st.params;
    rows.push(row);
  }
  return rows;
}

function assertAllConform(dir: string, specFile: string, cfgFile: string | null, schedules: ExportedSchedule[]) {
  for (const s of schedules) {
    const tracePath = path.join(dir, `${s.id}.jsonl`);
    const lines = scheduleToTrace(s).map((r) => JSON.stringify(r)).join('\n') + '\n';
    fs.writeFileSync(tracePath, lines);
    const args = ['conform', '-json', '-trace', tracePath];
    if (cfgFile) args.push('-config', cfgFile);
    args.push(specFile);
    const r = cli(args, dir);
    assert.equal(r.code, 0, `conform failed for ${s.id} (${s.goal}): ${r.out} ${r.err}`);
    const parsed = JSON.parse(r.out);
    assert.equal(parsed.status, 'conforms', `schedule ${s.id} did not conform: ${r.out}`);
  }
}

const DIEHARD = `---- MODULE DieHard ----
EXTENDS Naturals
VARIABLES big, small
TypeOK == small \\in 0..3 /\\ big \\in 0..5
Init == big = 0 /\\ small = 0
FillSmall == small' = 3 /\\ big' = big
FillBig == big' = 5 /\\ small' = small
EmptySmall == small' = 0 /\\ big' = big
EmptyBig == big' = 0 /\\ small' = small
Min(m, n) == IF m < n THEN m ELSE n
SmallToBig == /\\ big' = Min(big + small, 5)
              /\\ small' = small - (big' - big)
BigToSmall == /\\ small' = Min(big + small, 3)
              /\\ big' = big - (small' - small)
Next == FillSmall \\/ FillBig \\/ EmptySmall \\/ EmptyBig \\/ SmallToBig \\/ BigToSmall
Spec == Init /\\ [][Next]_<<big, small>>
NotSolved == big # 4
====
`;

const DIEHARD_OK_CFG = `SPECIFICATION Spec
INVARIANT TypeOK
`;

const DIEHARD_INV_CFG = `SPECIFICATION Spec
INVARIANTS TypeOK NotSolved
`;

const CLUSTER_SPEC = `---- MODULE Cluster ----
EXTENDS Naturals, Sequences, FiniteSets
VARIABLES epoch, queue, alive, crashed

Init ==
  /\\ epoch = 0
  /\\ queue = <<>>
  /\\ alive = {"n1", "n2"}
  /\\ crashed = FALSE

Enqueue ==
  /\\ ~crashed
  /\\ Len(queue) < 2
  /\\ queue' = Append(queue, epoch)
  /\\ UNCHANGED <<epoch, alive, crashed>>

Dequeue ==
  /\\ ~crashed
  /\\ Len(queue) > 0
  /\\ queue' = Tail(queue)
  /\\ UNCHANGED <<epoch, alive, crashed>>

Tick ==
  /\\ ~crashed
  /\\ epoch < 2
  /\\ epoch' = epoch + 1
  /\\ UNCHANGED <<queue, alive, crashed>>

Crash ==
  /\\ ~crashed
  /\\ crashed' = TRUE
  /\\ alive' = {"n1"}
  /\\ UNCHANGED <<epoch, queue>>

Recover ==
  /\\ crashed
  /\\ crashed' = FALSE
  /\\ alive' = {"n1", "n2"}
  /\\ UNCHANGED <<epoch, queue>>

Next == Enqueue \\/ Dequeue \\/ Tick \\/ Crash \\/ Recover

TypeOK ==
  /\\ epoch \\in 0..2
  /\\ Len(queue) <= 2
  /\\ alive \\subseteq {"n1", "n2"}
  /\\ crashed \\in BOOLEAN
====
`;

const CLUSTER_CFG = `INIT Init
NEXT Next
INVARIANT TypeOK
`;

test('schedule -target actions covers all reachable actions and every schedule conforms', () => {
  const dir = mkTmp('actions');
  try {
    writeSpec(dir, 'DieHard', DIEHARD, DIEHARD_OK_CFG);
    const r = cli(['schedule', '-target', 'actions', '-json', 'DieHard.tla'], dir);
    assert.equal(r.code, 0, r.out + r.err);
    const rep = JSON.parse(r.out) as ScheduleReport;
    assert.equal(rep.spec, 'DieHard');
    assert.equal(rep.target, 'actions');
    assert.equal(rep.exploredStates, 16);
    assert.equal(rep.complete, true);
    assert.equal(rep.coverage.total, 6);
    assert.equal(rep.coverage.covered, 6);
    assert.ok(rep.schedules.length >= 1 && rep.schedules.length <= 6);

    const seenActions = new Set<string>();
    for (const s of rep.schedules) {
      assert.equal(s.length, s.steps.length);
      assert.equal(s.faultCount, 0);
      for (const st of s.steps) {
        assert.equal(st.isFault, false);
        seenActions.add(st.action);
      }
    }
    assert.deepEqual(
      [...seenActions].sort(),
      ['BigToSmall', 'EmptyBig', 'EmptySmall', 'FillBig', 'FillSmall', 'SmallToBig'],
    );
    assertAllConform(dir, 'DieHard.tla', null, rep.schedules);

    // Human-readable text output works when -json is omitted.
    const txt = cli(['schedule', '-target', 'actions', 'DieHard.tla'], dir);
    assert.equal(txt.code, 0, txt.out + txt.err);
    assert.match(txt.out, /everystate schedule: DieHard/);
    assert.match(txt.out, /Coverage: 6\/6/);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('schedule -target pairs covers reachable consecutive action pairs (A -> B)', () => {
  const dir = mkTmp('pairs');
  try {
    writeSpec(dir, 'Cluster', CLUSTER_SPEC, CLUSTER_CFG);
    const r = cli(['schedule', '-target', 'pairs', '-json', 'Cluster.tla'], dir);
    assert.equal(r.code, 0, r.out + r.err);
    const rep = JSON.parse(r.out) as ScheduleReport;
    assert.equal(rep.target, 'pairs');
    assert.equal(rep.complete, true);
    assert.ok(rep.coverage.total > 5);
    assert.equal(rep.coverage.covered, rep.coverage.total);

    const seenPairs = new Set<string>();
    for (const s of rep.schedules) {
      for (let i = 0; i + 1 < s.steps.length; i++) {
        seenPairs.add(`${s.steps[i].action}->${s.steps[i + 1].action}`);
      }
    }
    assert.equal(seenPairs.size, rep.coverage.total);
    assert.ok(seenPairs.has('Enqueue->Dequeue'));
    assert.ok(seenPairs.has('Crash->Recover'));
    assert.ok(seenPairs.has('Tick->Enqueue'));
    assertAllConform(dir, 'Cluster.tla', null, rep.schedules);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('schedule -target boundaries hits integer min/max and set/sequence cardinality min/max', () => {
  const dir = mkTmp('boundaries');
  try {
    writeSpec(dir, 'Cluster', CLUSTER_SPEC, CLUSTER_CFG);
    const r = cli(['schedule', '-target', 'boundaries', '-json', 'Cluster.tla'], dir);
    assert.equal(r.code, 0, r.out + r.err);
    const rep = JSON.parse(r.out) as ScheduleReport;
    assert.equal(rep.target, 'boundaries');
    assert.equal(rep.complete, true);
    // epoch: min=0, max=2; queue: min_len=0, max_len=2; alive: min_len=1, max_len=2 => 6 boundaries
    assert.equal(rep.coverage.total, 6);
    assert.equal(rep.coverage.covered, 6);

    const epochs = new Set<number>();
    const qLens = new Set<number>();
    const aliveLens = new Set<number>();
    for (const s of rep.schedules) {
      const states = [s.initialState, ...s.steps.map((st) => st.expectedState)];
      for (const st of states) {
        epochs.add(st.epoch as number);
        qLens.add((st.queue as unknown[]).length);
        aliveLens.add((st.alive as unknown[]).length);
      }
    }
    assert.ok(epochs.has(0) && epochs.has(2));
    assert.ok(qLens.has(0) && qLens.has(2));
    assert.ok(aliveLens.has(1) && aliveLens.has(2));
    assertAllConform(dir, 'Cluster.tla', null, rep.schedules);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('schedule -faults Crash tags isFault, tracks faultCount, and minimizes faults', () => {
  const dir = mkTmp('faults');
  try {
    writeSpec(dir, 'Cluster', CLUSTER_SPEC, CLUSTER_CFG);
    const r = cli(['schedule', '-target', 'actions', '-faults', 'Crash', '-json', 'Cluster.tla'], dir);
    assert.equal(r.code, 0, r.out + r.err);
    const rep = JSON.parse(r.out) as ScheduleReport;
    assert.equal(rep.coverage.covered, rep.coverage.total);

    let sawFaultStep = false;
    let sawFaultFreeSchedule = false;
    for (const s of rep.schedules) {
      const actualFaults = s.steps.filter((st) => st.isFault).length;
      assert.equal(s.faultCount, actualFaults);
      for (const st of s.steps) {
        assert.equal(st.isFault, st.action === 'Crash');
        if (st.isFault) sawFaultStep = true;
      }
      if (s.faultCount === 0) sawFaultFreeSchedule = true;
      // Reaching Recover only requires 1 Crash (minimized)
      if (s.goal === 'action:Recover') {
        assert.equal(s.faultCount, 1);
      }
    }
    assert.ok(sawFaultStep, 'expected at least one Crash step tagged isFault: true');
    assert.ok(sawFaultFreeSchedule, 'expected fault-free schedules for normal actions');
    assertAllConform(dir, 'Cluster.tla', null, rep.schedules);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('CLI everystate stepper interactive stdin/stdout JSON-RPC lifecycle', async () => {
  const dir = mkTmp('stepper-cli');
  try {
    writeSpec(dir, 'DieHard', DIEHARD, DIEHARD_INV_CFG);
    const child = spawn(bin, ['stepper', 'DieHard.tla'], {
      cwd: dir,
      stdio: ['pipe', 'pipe', 'pipe'],
    });
    const rl = readline.createInterface({ input: child.stdout });
    const lines = rl[Symbol.asyncIterator]();

    let nextId = 1;
    async function rpc(method: string, params?: Record<string, unknown>) {
      const id = nextId++;
      const payload = params === undefined ? { id, method } : { id, method, params };
      child.stdin.write(JSON.stringify(payload) + '\n');
      const next = await lines.next();
      assert.equal(next.done, false, `stepper closed stdout early on ${method}`);
      const resp = JSON.parse(next.value);
      assert.equal(resp.id, id);
      return resp;
    }

    // 1. init
    const initResp = await rpc('init');
    assert.equal(initResp.ok, true);
    assert.deepEqual(initResp.result.vars, ['big', 'small']);
    assert.deepEqual(initResp.result.invariants, ['TypeOK', 'NotSolved']);
    assert.equal(initResp.result.initStates.length, 1);
    assert.deepEqual(initResp.result.initStates[0].state, { big: 0, small: 0 });

    // 2. state
    const st0 = await rpc('state');
    assert.equal(st0.ok, true);
    assert.deepEqual(st0.result, { step: 0, state: { big: 0, small: 0 }, historyLen: 1 });

    // 3. enabled
    const en0 = await rpc('enabled');
    assert.equal(en0.ok, true);
    assert.deepEqual(en0.result.state, { big: 0, small: 0 });
    assert.ok(en0.result.transitions.length > 0);
    const fillBigIdx = en0.result.transitions.findIndex((t: { action: string }) => t.action === 'FillBig');
    assert.ok(fillBigIdx >= 0);

    // 4. step by index (FillBig -> big=5, small=0)
    const step1 = await rpc('step', { index: fillBigIdx });
    assert.equal(step1.ok, true);
    assert.equal(step1.result.action, 'FillBig');
    assert.deepEqual(step1.result.state, { big: 5, small: 0 });
    assert.equal(step1.result.invariantsOk, true);
    assert.deepEqual(step1.result.violatedInvariants, []);

    // 5. invalid step rejected (nextState impossible for EmptySmall)
    const badStep = await rpc('step', { action: 'EmptySmall', nextState: { big: 99, small: 99 } });
    assert.equal(badStep.ok, false);
    assert.match(badStep.error, /not enabled/);

    // 6. checkInvariants passing on current state and failing on supplied state
    const invPass = await rpc('checkInvariants');
    assert.equal(invPass.ok, true);
    assert.deepEqual(invPass.result, { ok: true, violated: [] });

    const invFailSupplied = await rpc('checkInvariants', { state: { big: 4, small: 0 } });
    assert.equal(invFailSupplied.ok, true);
    assert.deepEqual(invFailSupplied.result, { ok: false, violated: ['NotSolved'] });

    // 7. step along DieHard solution to violate NotSolved live:
    // (5,0) -BigToSmall-> (2,3) -EmptySmall-> (2,0) -BigToSmall-> (0,2) -FillBig-> (5,2) -BigToSmall-> (4,3)
    for (const act of ['BigToSmall', 'EmptySmall', 'BigToSmall', 'FillBig']) {
      const sr = await rpc('step', { action: act });
      assert.equal(sr.ok, true);
      assert.equal(sr.result.invariantsOk, true);
    }
    const solvedStep = await rpc('step', { action: 'BigToSmall', nextState: { big: 4, small: 3 } });
    assert.equal(solvedStep.ok, true);
    assert.equal(solvedStep.result.step, 6);
    assert.deepEqual(solvedStep.result.state, { big: 4, small: 3 });
    assert.equal(solvedStep.result.invariantsOk, false);
    assert.deepEqual(solvedStep.result.violatedInvariants, ['NotSolved']);

    const invFailLive = await rpc('checkInvariants');
    assert.equal(invFailLive.ok, true);
    assert.deepEqual(invFailLive.result, { ok: false, violated: ['NotSolved'] });

    // 8. trace has 7 entries (init + 6 steps)
    const tr = await rpc('trace');
    assert.equal(tr.ok, true);
    assert.equal(tr.result.length, 7);
    assert.equal(tr.result[0].action, null);
    assert.deepEqual(tr.result[6], { action: 'BigToSmall', state: { big: 4, small: 3 } });

    // 9. reset clears history back to initial state
    const rst = await rpc('reset');
    assert.equal(rst.ok, true);
    assert.deepEqual(rst.result, { index: 0, step: 0, state: { big: 0, small: 0 } });
    const trAfterReset = await rpc('trace');
    assert.equal(trAfterReset.result.length, 1);

    // 10. quit closes cleanly
    const quitResp = await rpc('quit');
    assert.equal(quitResp.ok, true);
    const exitCode = await new Promise<number | null>((resolve) => child.on('close', resolve));
    assert.equal(exitCode, 0);
    rl.close();
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('WASM createStepper full init, enabled, step, checkInvariants, reset, trace, free cycle', () => {
  // Test positional (spec, cfg) form with raw TLA+ source
  const stepper = createStepper(DIEHARD, DIEHARD_INV_CFG);
  const initRes = stepper.init();
  assert.deepEqual(initRes.vars, ['big', 'small']);
  assert.deepEqual(initRes.invariants, ['TypeOK', 'NotSolved']);
  assert.equal(initRes.initStates.length, 1);
  assert.deepEqual(initRes.initStates[0].state, { big: 0, small: 0 });

  assert.deepEqual(stepper.state(), { step: 0, state: { big: 0, small: 0 }, historyLen: 1 });

  const en = stepper.enabled();
  assert.deepEqual(en.state, { big: 0, small: 0 });
  const fillBig = en.transitions.find((t) => t.action === 'FillBig');
  assert.ok(fillBig);
  assert.deepEqual(fillBig.nextState, { big: 5, small: 0 });

  // Step by index
  const s1 = stepper.step({ index: fillBig.index });
  assert.equal(s1.ok, true);
  assert.equal(s1.step, 1);
  assert.equal(s1.action, 'FillBig');
  assert.deepEqual(s1.state, { big: 5, small: 0 });
  assert.equal(s1.invariantsOk, true);
  assert.deepEqual(s1.violatedInvariants, []);

  // Invalid step throws
  assert.throws(() => stepper.step({ action: 'NoSuchAction' }), /not enabled/);

  // Step by action name to violation (big = 4)
  stepper.step({ action: 'BigToSmall' });
  stepper.step({ action: 'EmptySmall' });
  stepper.step({ action: 'BigToSmall' });
  stepper.step({ action: 'FillBig' });
  const s6 = stepper.step({ action: 'BigToSmall', nextState: { big: 4, small: 3 } });
  assert.equal(s6.invariantsOk, false);
  assert.deepEqual(s6.violatedInvariants, ['NotSolved']);

  assert.deepEqual(stepper.checkInvariants(), { ok: false, violated: ['NotSolved'] });
  assert.deepEqual(stepper.checkInvariants({ big: 2, small: 3 }), { ok: true, violated: [] });
  assert.deepEqual(stepper.checkInvariants({ big: 9, small: 0 }), { ok: false, violated: ['TypeOK'] });

  // Exported trace conforms to DieHard without NotSolved
  const trace = stepper.trace();
  assert.equal(trace.length, 7);
  const confRes = conform({
    root: 'DieHard',
    modules: { DieHard: DIEHARD },
    config: DIEHARD_OK_CFG,
    trace,
  });
  assert.equal(confRes.status, 'conforms');

  // Reset and verify
  const resetRes = stepper.reset();
  assert.deepEqual(resetRes, { index: 0, step: 0, state: { big: 0, small: 0 } });
  assert.equal(stepper.trace().length, 1);
  assert.deepEqual(stepper.checkInvariants(), { ok: true, violated: [] });

  // Free and confirm subsequent calls throw
  stepper.free();
  assert.throws(() => stepper.state(), /freed/);

  // Also test object input form `{ root, modules, config }` with sets/sequences
  const clusterStepper = createStepper({
    root: 'Cluster',
    modules: { Cluster: CLUSTER_SPEC },
    config: CLUSTER_CFG,
  });
  clusterStepper.init();
  clusterStepper.step({ action: 'Enqueue' });
  const crashed = clusterStepper.step({ action: 'Crash' });
  assert.deepEqual(crashed.state.crashed, true);
  assert.deepEqual(clusterStepper.checkInvariants(), { ok: true, violated: [] });
  assert.deepEqual(
    clusterStepper.checkInvariants({ epoch: 0, queue: [], alive: ['n1'], crashed: true }),
    { ok: true, violated: [] },
  );
  assert.deepEqual(
    clusterStepper.checkInvariants({ epoch: 99, queue: [], alive: ['n1'], crashed: true }),
    { ok: false, violated: ['TypeOK'] },
  );
  clusterStepper.free();
});

test('schedule handles parameterized actions with SYMMETRY, -config, -max-schedules, -max-depth, and multi-init/multi-module WASM stepper', () => {
  const dir = mkTmp('param-sym');
  try {
    const symSpec = `---- MODULE Lock ----
EXTENDS Naturals, FiniteSets, TLC
CONSTANTS Procs, None
VARIABLES owner, waiting
Init == owner = None /\\ waiting = {}
Request(p) == p \\notin waiting /\\ owner # p /\\ waiting' = waiting \\cup {p} /\\ UNCHANGED owner
Grant(p) == owner = None /\\ p \\in waiting /\\ owner' = p /\\ waiting' = waiting \\ {p}
Release(p) == owner = p /\\ owner' = None /\\ UNCHANGED waiting
Next == \\E p \\in Procs : Request(p) \\/ Grant(p) \\/ Release(p)
Mutex == Cardinality({p \\in Procs : owner = p}) <= 1
Sym == Permutations(Procs)
====
`;
    const symCfg = `INIT Init
NEXT Next
CONSTANTS
  Procs = {p1, p2}
  None = None
INVARIANT Mutex
SYMMETRY Sym
`;
    fs.writeFileSync(path.join(dir, 'Lock.tla'), symSpec);
    fs.writeFileSync(path.join(dir, 'Custom.cfg'), symCfg);

    const r = cli(['schedule', '-config', 'Custom.cfg', '-target', 'actions', '-json', 'Lock.tla'], dir);
    assert.equal(r.code, 0, r.out + r.err);
    const rep = JSON.parse(r.out) as ScheduleReport;
    assert.equal(rep.complete, true);
    assert.equal(rep.coverage.covered, rep.coverage.total);
    assert.ok(rep.schedules.some((s) => s.steps.some((st) => Array.isArray(st.params) && st.params.length === 1)));
    assertAllConform(dir, 'Lock.tla', 'Custom.cfg', rep.schedules);

    // -max-schedules cap and -max-depth truncation
    const capped = cli(['schedule', '-config', 'Custom.cfg', '-target', 'pairs', '-max-schedules', '2', '-max-depth', '1', '-json', 'Lock.tla'], dir);
    assert.equal(capped.code, 0, capped.out + capped.err);
    const capRep = JSON.parse(capped.out) as ScheduleReport;
    assert.ok(capRep.schedules.length <= 2);
    assert.equal(capRep.complete, false);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }

  // Multi-module + multi-init WASM stepper
  const helperMod = `---- MODULE Helper ----
EXTENDS Naturals
Inc(n) == n + 1
====
`;
  const mainMod = `---- MODULE Main ----
EXTENDS Helper
VARIABLE x
Init == x \\in {0, 1}
Bump == x < 3 /\\ x' = Inc(x)
Next == Bump
Bound == x <= 2
====
`;
  const mainCfg = `INIT Init
NEXT Next
INVARIANT Bound
`;
  const st = createStepper(mainMod, mainCfg, { Helper: helperMod });
  const init1 = st.init(1);
  assert.equal(init1.initStates.length, 2);
  assert.equal(init1.selectedIndex, 1);
  assert.deepEqual(st.state().state, { x: 1 });
  const step1 = st.step({ action: 'Bump' });
  assert.deepEqual(step1.state, { x: 2 });
  assert.equal(step1.invariantsOk, true);
  const step2 = st.step({ action: 'Bump' });
  assert.deepEqual(step2.state, { x: 3 });
  assert.equal(step2.invariantsOk, false);
  assert.deepEqual(step2.violatedInvariants, ['Bound']);
  const rst0 = st.reset(0);
  assert.deepEqual(rst0, { index: 0, step: 0, state: { x: 0 } });
  st.free();
});

test('schedule: Flips with lossy VIEW V never exports impossible schedules and all schedules conform', () => {
  const dir = mkTmp('flips-view-v');
  try {
    const flipsSrc = fs.readFileSync(path.resolve(here, 'liveness/Flips.tla'), 'utf8');
    fs.writeFileSync(path.join(dir, 'Flips.tla'), flipsSrc);
    fs.writeFileSync(path.join(dir, 'FlipsV.cfg'), 'INIT Init\nNEXT Next\nVIEW V\n');

    const r = cli(['schedule', '-config', 'FlipsV.cfg', '-target', 'pairs', '-max-schedules', '200', '-json', 'Flips.tla'], dir);
    assert.equal(r.code, 0, r.out + r.err);
    const rep = JSON.parse(r.out) as ScheduleReport;
    assert.equal(rep.complete, true);
    assert.ok(rep.schedules.length > 0);

    // Every exported schedule must conform concretely (no impossible Bump(1)->Bump(1) or Bump(2)->Bump(2)).
    assertAllConform(dir, 'Flips.tla', 'FlipsV.cfg', rep.schedules);

    const seenPairs = new Set<string>();
    const fmtStep = (st: ExportedStep) =>
      st.params && st.params.length > 0 ? `${st.action}(${st.params.join(',')})` : st.action;
    for (const s of rep.schedules) {
      for (let i = 0; i + 1 < s.steps.length; i++) {
        const pair = `${fmtStep(s.steps[i])}->${fmtStep(s.steps[i + 1])}`;
        seenPairs.add(pair);
        assert.notEqual(pair, 'Bump(1)->Bump(1)', `impossible pair exported in ${s.id}`);
        assert.notEqual(pair, 'Bump(2)->Bump(2)', `impossible pair exported in ${s.id}`);
      }
    }
    assert.equal(rep.coverage.covered, seenPairs.size);
    assert.equal(rep.coverage.covered, rep.coverage.total);
    assert.ok(seenPairs.has('Bump(1)->Clear'), 'exact search should discover Bump(1)->Clear');
    assert.ok(seenPairs.has('Bump(1)->Bump(2)'), 'exact search should discover Bump(1)->Bump(2)');

    // Also verify -target actions and -target boundaries conform 100%.
    for (const tgt of ['actions', 'boundaries']) {
      const rt = cli(['schedule', '-config', 'FlipsV.cfg', '-target', tgt, '-json', 'Flips.tla'], dir);
      assert.equal(rt.code, 0, rt.out + rt.err);
      const rept = JSON.parse(rt.out) as ScheduleReport;
      assert.equal(rept.coverage.covered, rept.coverage.total);
      assertAllConform(dir, 'Flips.tla', 'FlipsV.cfg', rept.schedules);
    }
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('schedule: parses parameterized -faults (Gossip Send(1,2)) and deduplicates observable action pairs (Turns.tla)', () => {
  const dir = mkTmp('faults-and-obs-pairs');
  try {
    // 1) Gossip.tla with -faults 'Send(1,2)' must tag Send(1,2) as isFault=true and count faults accurately.
    const gossipSrc = fs.readFileSync(path.resolve(here, 'liveness/Gossip.tla'), 'utf8');
    fs.writeFileSync(path.join(dir, 'Gossip.tla'), gossipSrc);
    fs.writeFileSync(path.join(dir, 'Gossip.cfg'), 'CONSTANTS N = 2 K = 1 Cap = 1\nSPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n');

    const rGossip = cli(['schedule', '-target', 'actions', '-faults', 'Send(1,2)', '-json', 'Gossip.tla'], dir);
    assert.equal(rGossip.code, 0, rGossip.out + rGossip.err);
    const repGossip = JSON.parse(rGossip.out) as ScheduleReport;
    assert.equal(repGossip.complete, true);
    let sawSend12Fault = false;
    for (const s of repGossip.schedules) {
      let counted = 0;
      for (const st of s.steps) {
        const isSend12 =
          st.action === 'Send' && Array.isArray(st.params) && st.params.length === 2 && st.params[0] === 1 && st.params[1] === 2;
        assert.equal(st.isFault, isSend12, `unexpected isFault=${st.isFault} on ${st.action}(${JSON.stringify(st.params)})`);
        if (st.isFault) {
          counted += 1;
          sawSend12Fault = true;
        }
      }
      assert.equal(s.faultCount, counted);
    }
    assert.ok(sawSend12Fault, 'expected Send(1,2) step tagged isFault=true');
    assertAllConform(dir, 'Gossip.tla', 'Gossip.cfg', repGossip.schedules);

    // 2) Turns.tla has duplicate Exit definitions; -target pairs coverage must match unique exported (action, params) pairs.
    const turnsSrc = fs.readFileSync(path.resolve(here, 'liveness/Turns.tla'), 'utf8');
    fs.writeFileSync(path.join(dir, 'Turns.tla'), turnsSrc);
    fs.writeFileSync(path.join(dir, 'Turns.cfg'), 'CONSTANT Procs = {p1, p2}\nSPECIFICATION Base\nVIEW V\nCHECK_DEADLOCK FALSE\n');

    const rTurns = cli(['schedule', '-target', 'pairs', '-max-schedules', '200', '-json', 'Turns.tla'], dir);
    assert.equal(rTurns.code, 0, rTurns.out + rTurns.err);
    const repTurns = JSON.parse(rTurns.out) as ScheduleReport;
    assert.equal(repTurns.complete, true);

    const fmtStep = (st: ExportedStep) =>
      st.params && st.params.length > 0 ? `${st.action}(${JSON.stringify(st.params)})` : st.action;
    const uniqueExportedPairs = new Set<string>();
    for (const s of repTurns.schedules) {
      for (let i = 0; i + 1 < s.steps.length; i++) {
        uniqueExportedPairs.add(`${fmtStep(s.steps[i])}->${fmtStep(s.steps[i + 1])}`);
      }
    }
    assert.equal(repTurns.coverage.covered, repTurns.coverage.total);
    assert.equal(
      repTurns.coverage.covered,
      uniqueExportedPairs.size,
      `reported pair coverage (${repTurns.coverage.covered}/${repTurns.coverage.total}) must match unique exported pairs (${uniqueExportedPairs.size})`,
    );
    assertAllConform(dir, 'Turns.tla', 'Turns.cfg', repTurns.schedules);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});
