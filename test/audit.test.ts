// Multi-trace test suite auditing (`everystate audit`): dead/impossible/vacuous tests,
// dead spec actions, sound may/must attribution, minimal set-cover redundancy ranking,
// BFS witness synthesis with conform round-trip, and spec-level AST mutation testing.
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
  return fs.mkdtempSync(path.join(os.tmpdir(), `everystate-audit-${prefix}-`));
}

const ORDER_SPEC = `---- MODULE Order ----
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
  /\\ status = "unreachable_state"
  /\\ status' = "closed"
  /\\ UNCHANGED <<paid, count>>

Next == Open \\/ Pay \\/ Close \\/ Cancel \\/ Ping \\/ DeadAdmin
TypeOK == status \\in {"idle", "open", "paid", "closed", "cancelled"} /\\ paid \\in BOOLEAN /\\ count \\in 0..2
====
`;

const ORDER_CFG = `INIT Init
NEXT Next
INVARIANT TypeOK
`;

function writeSpec(dir: string, name: string, tla: string, cfg: string) {
  fs.writeFileSync(path.join(dir, `${name}.tla`), tla);
  fs.writeFileSync(path.join(dir, `${name}.cfg`), cfg);
}

function writeJsonl(dir: string, file: string, rows: unknown[]): string {
  const p = path.join(dir, file);
  fs.writeFileSync(p, rows.map((r) => JSON.stringify(r)).join('\n') + '\n');
  return p;
}

test('audit: classifies dead-init (impossible vs midstate), dead-transition, vacuous-stutter, self-loop, dead actions, and negative traces', () => {
  const dir = mkTmp('dead');
  try {
    writeSpec(dir, 'Order', ORDER_SPEC, ORDER_CFG);

    const tLive = writeJsonl(dir, 'live_happy.jsonl', [
      { state: { status: 'idle', paid: false, count: 0 } },
      { action: 'Open', state: { status: 'open', paid: false, count: 0 } },
      { action: 'Pay', state: { status: 'paid', paid: true, count: 1 } },
      { action: 'Close', state: { status: 'closed', paid: true, count: 1 } },
    ]);
    const tImpossible = writeJsonl(dir, 'dead_impossible.jsonl', [
      { state: { status: 'paid', paid: false, count: 99 } },
    ]);
    const tMidstate = writeJsonl(dir, 'dead_midstate.jsonl', [
      { state: { status: 'open', paid: false, count: 0 } },
      { action: 'Cancel', state: { status: 'cancelled', paid: false, count: 0 } },
    ]);
    const tBadTrans = writeJsonl(dir, 'dead_trans.jsonl', [
      { state: { status: 'idle', paid: false, count: 0 } },
      { action: 'Open', state: { status: 'open', paid: false, count: 0 } },
      { action: 'Close', state: { status: 'closed', paid: false, count: 0 } },
    ]);
    const tVacuous = writeJsonl(dir, 'vacuous.jsonl', [
      { state: { status: 'idle', paid: false, count: 0 } },
      { state: { status: 'idle', paid: false, count: 0 } },
    ]);
    const tSelfLoop = writeJsonl(dir, 'self_loop.jsonl', [
      { state: { status: 'idle', paid: false, count: 0 } },
      { action: 'Open', state: { status: 'open', paid: false, count: 0 } },
      { action: 'Ping', state: { status: 'open', paid: false, count: 0 } },
    ]);
    const tNegGood = writeJsonl(dir, 'neg_good.jsonl', [
      { state: { status: 'idle', paid: false, count: 0 } },
      { action: 'Close', state: { status: 'closed', paid: false, count: 0 } },
    ]);
    const tNegBad = writeJsonl(dir, 'neg_bad.jsonl', [
      { state: { status: 'idle', paid: false, count: 0 } },
      { action: 'Open', state: { status: 'open', paid: false, count: 0 } },
    ]);

    const r = cli(
      [
        'audit',
        '-stutter',
        '-json',
        '-trace', tLive,
        '-trace', tImpossible,
        '-trace', tMidstate,
        '-trace', tBadTrans,
        '-trace', tVacuous,
        '-trace', tSelfLoop,
        '-negative-trace', tNegGood,
        '-negative-trace', tNegBad,
        'Order.tla',
      ],
      dir,
    );
    assert.equal(r.code, 20, `expected exit 20 for dead tests, got ${r.code}: ${r.out}`);
    const j = JSON.parse(r.out);

    assert.equal(j.graph.complete, true);
    assert.deepEqual(j.graph.unreachableActions, ['DeadAdmin']);
    assert.equal(j.summary.live, 2);
    assert.equal(j.summary.dead, 3);
    assert.equal(j.summary.vacuousStutter, 1);
    assert.equal(j.summary.negativeLive, 1);
    assert.equal(j.summary.negativeDead, 1);

    const byId = Object.fromEntries(j.traces.map((t: any) => [t.id, t]));
    assert.equal(byId.live_happy.verdict, 'live');
    assert.equal(byId.live_happy.selfLoopOnly, false);
    assert.equal(byId.dead_impossible.verdict, 'dead-init');
    assert.equal(byId.dead_impossible.reason, 'impossible-state');
    assert.equal(byId.dead_midstate.verdict, 'dead-init');
    assert.equal(byId.dead_midstate.reason, 'reachable-midstate-not-init');
    assert.equal(byId.dead_trans.verdict, 'dead-transition');
    assert.equal(byId.vacuous.verdict, 'vacuous-stutter');
    assert.equal(byId.self_loop.verdict, 'live');
    assert.equal(byId.neg_good.verdict, 'live-negative');
    assert.equal(byId.neg_bad.verdict, 'dead-negative');
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('audit: distinguishes pure self-loop trace from vacuous stutter', () => {
  const dir = mkTmp('selfloop');
  try {
    writeSpec(
      dir,
      'Loop',
      `---- MODULE Loop ----
VARIABLES x
Init == x = 0
Tick == x = 0 /\\ x' = 0
Next == Tick
====`,
      'INIT Init\nNEXT Next\n',
    );
    const tLoop = writeJsonl(dir, 'tick.jsonl', [
      { state: { x: 0 } },
      { action: 'Tick', state: { x: 0 } },
    ]);
    const r = cli(['audit', '-json', '-trace', tLoop, 'Loop.tla'], dir);
    assert.equal(r.code, 0, r.out);
    const j = JSON.parse(r.out);
    assert.equal(j.traces[0].verdict, 'live');
    assert.equal(j.traces[0].selfLoopOnly, true);
    assert.equal(j.traces[0].effectiveSteps, 1);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('audit: sound may/must attribution prevents false subsumption under partial observability', () => {
  const dir = mkTmp('maymust');
  try {
    writeSpec(
      dir,
      'Branch',
      `---- MODULE Branch ----
VARIABLES done, path
Init == done = FALSE /\\ path = "none"
TakeA == done = FALSE /\\ done' = TRUE /\\ path' = "A"
TakeB == done = FALSE /\\ done' = TRUE /\\ path' = "B"
Next == TakeA \\/ TakeB
====`,
      'INIT Init\nNEXT Next\n',
    );
    // Partial trace omits `path` and `action`: consistent with BOTH TakeA and TakeB.
    const tPartial = writeJsonl(dir, 'partial.jsonl', [
      { state: { done: false } },
      { state: { done: true } },
    ]);
    // Concrete trace specifically tests TakeA.
    const tConcreteA = writeJsonl(dir, 'concrete_a.jsonl', [
      { state: { done: false, path: 'none' } },
      { action: 'TakeA', state: { done: true, path: 'A' } },
    ]);

    const r = cli(['audit', '-json', '-trace', tPartial, '-trace', tConcreteA, 'Branch.tla'], dir);
    assert.equal(r.code, 0, r.out);
    const j = JSON.parse(r.out);
    const byId = Object.fromEntries(j.traces.map((t: any) => [t.id, t]));

    // Partial trace MAY cover 2 actions (TakeA, TakeB), MUST cover 0 actions.
    assert.equal(byId.partial.covered.actionsMay, 2);
    assert.equal(byId.partial.covered.actionsMust, 0);
    assert.equal(byId.partial.covered.transitionsMay, 2);
    assert.equal(byId.partial.covered.transitionsMust, 0);
    assert.equal(byId.partial.maxCandidates, 2);

    // Concrete A MUST cover TakeA and must NEVER be declared subsumed by partial.
    assert.equal(byId.concrete_a.covered.actionsMust, 1);
    assert.ok(j.redundancy.coreSet.includes('concrete_a'));
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('audit: detects exact duplicates, strict subsets, and solves exact minimal set cover', () => {
  const dir = mkTmp('redundant');
  try {
    writeSpec(dir, 'Order', ORDER_SPEC, ORDER_CFG);

    const tFull = writeJsonl(dir, 'full_pay.jsonl', [
      { state: { status: 'idle', paid: false, count: 0 } },
      { action: 'Open', state: { status: 'open', paid: false, count: 0 } },
      { action: 'Pay', state: { status: 'paid', paid: true, count: 1 } },
      { action: 'Close', state: { status: 'closed', paid: true, count: 1 } },
    ]);
    const tDup = writeJsonl(dir, 'full_pay_dup.jsonl', [
      { state: { status: 'idle', paid: false, count: 0 } },
      { action: 'Open', state: { status: 'open', paid: false, count: 0 } },
      { action: 'Pay', state: { status: 'paid', paid: true, count: 1 } },
      { action: 'Close', state: { status: 'closed', paid: true, count: 1 } },
    ]);
    const tSub = writeJsonl(dir, 'open_only.jsonl', [
      { state: { status: 'idle', paid: false, count: 0 } },
      { action: 'Open', state: { status: 'open', paid: false, count: 0 } },
    ]);
    const tCancel = writeJsonl(dir, 'cancel_flow.jsonl', [
      { state: { status: 'idle', paid: false, count: 0 } },
      { action: 'Open', state: { status: 'open', paid: false, count: 0 } },
      { action: 'Cancel', state: { status: 'cancelled', paid: false, count: 0 } },
    ]);

    const r = cli(
      ['audit', '-json', '-trace', tFull, '-trace', tDup, '-trace', tSub, '-trace', tCancel, 'Order.tla'],
      dir,
    );
    assert.equal(r.code, 0, r.out);
    const j = JSON.parse(r.out);

    assert.equal(j.redundancy.solver, 'exact');
    assert.equal(j.redundancy.coreSet.length, 2);
    assert.ok(j.redundancy.coreSet.includes('cancel_flow'));
    assert.ok(j.redundancy.coreSet.includes('full_pay'));
    assert.deepEqual(j.redundancy.equivalentGroups, [['full_pay', 'full_pay_dup']]);

    const cands = Object.fromEntries(j.redundancy.rankedCandidates.map((c: any) => [c.id, c]));
    assert.equal(cands.full_pay_dup.relation, 'equivalent');
    assert.equal(cands.open_only.relation, 'subsumed');
    assert.ok(j.redundancy.caveats.length >= 1);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('audit: synthesizes minimal conform-valid witness traces from scratch and with -consolidate', () => {
  const dir = mkTmp('witness');
  try {
    writeSpec(dir, 'Order', ORDER_SPEC, ORDER_CFG);
    const wdir = path.join(dir, 'witnesses');

    // Run with ZERO traces: synthesizes a full covering suite from scratch.
    const r = cli(['audit', '-json', '-consolidate', '-witness-dir', wdir, 'Order.tla'], dir);
    assert.equal(r.code, 0, r.out);
    const j = JSON.parse(r.out);

    assert.ok(j.witnesses.length > 0, 'expected synthesized witnesses');
    const files = fs.readdirSync(wdir).filter((f) => f.endsWith('.jsonl')).sort();
    assert.equal(files.length, j.witnesses.length);

    // Every synthesized witness MUST pass `everystate conform`.
    for (const f of files) {
      const cr = cli(['conform', '-json', '-trace', path.join(wdir, f), 'Order.tla'], dir);
      assert.equal(cr.code, 0, `witness ${f} failed conform: ${cr.out}`);
      assert.equal(JSON.parse(cr.out).status, 'conforms');
    }

    // Re-auditing using the synthesized witnesses must achieve 100% reachable action & transition coverage!
    const re = cli(['audit', '-json', '-traces', wdir, 'Order.tla'], dir);
    assert.equal(re.code, 0, re.out);
    const rj = JSON.parse(re.out);
    assert.equal(rj.coverage.actions.pctMust, 100);
    assert.equal(rj.coverage.transitions.pctMust, 100);
    assert.equal(rj.witnesses.length, 0);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('audit: spec-level AST mutation testing exposes weak observations and separates positive vs negative scores', () => {
  const dir = mkTmp('mutate');
  try {
    writeSpec(dir, 'Order', ORDER_SPEC, ORDER_CFG);

    // Weak trace: logs Open -> Pay -> Close actions, but NEVER observes `count`.
    const tWeak = writeJsonl(dir, 'weak_pay.jsonl', [
      { state: { status: 'idle', paid: false, count: 0 } },
      { action: 'Open', state: { status: 'open' } },
      { action: 'Pay', state: { status: 'paid', paid: true } },
      { action: 'Close', state: { status: 'closed' } },
    ]);
    // Strong trace: also observes `count` after Pay.
    const tStrong = writeJsonl(dir, 'strong_pay.jsonl', [
      { state: { status: 'idle', paid: false, count: 0 } },
      { action: 'Open', state: { status: 'open', paid: false, count: 0 } },
      { action: 'Pay', state: { status: 'paid', paid: true, count: 1 } },
      { action: 'Close', state: { status: 'closed', paid: true, count: 1 } },
    ]);
    // Negative trace: tries Pay directly from idle (would pass if `status = "open"` guard were dropped!).
    const tNegGuard = writeJsonl(dir, 'neg_pay_from_idle.jsonl', [
      { state: { status: 'idle', paid: false, count: 0 } },
      { action: 'Pay', state: { status: 'paid', paid: true, count: 1 } },
    ]);

    const rWeak = cli(['audit', '-json', '-mutate', '-trace', tWeak, 'Order.tla'], dir);
    assert.equal(rWeak.code, 0, rWeak.out);
    const jWeak = JSON.parse(rWeak.out);
    assert.ok(jWeak.mutation.mutantsGenerated > 0);
    assert.equal(jWeak.mutation.negative.tested, 0);
    // The `effect-unchanged` mutant on `count` in Pay should SURVIVE under tWeak!
    const countSurvivor = jWeak.mutation.survivors.find(
      (s: any) => s.op === 'effect-unchanged' && s.action === 'Pay' && s.diagnosis.includes('count'),
    );
    assert.ok(countSurvivor, `expected count survivor in weak suite, got: ${JSON.stringify(jWeak.mutation.survivors)}`);

    // Now run with tStrong + negative trace: `count` mutant is killed AND negative guard-drop is killed!
    const rStrong = cli(
      ['audit', '-json', '-mutate', '-trace', tStrong, '-negative-trace', tNegGuard, 'Order.tla'],
      dir,
    );
    assert.equal(rStrong.code, 0, rStrong.out);
    const jStrong = JSON.parse(rStrong.out);
    const countStillAlive = jStrong.mutation.survivors.find(
      (s: any) => s.op === 'effect-unchanged' && s.action === 'Pay' && s.diagnosis.includes('count'),
    );
    assert.equal(countStillAlive, undefined, 'strong trace should kill count effect-unchanged mutant');
    assert.ok(jStrong.mutation.positive.killed > jWeak.mutation.positive.killed);
    assert.ok(jStrong.mutation.negative.tested > 0);
    assert.ok(jStrong.mutation.negative.killed > 0, 'negative trace should kill weakened guard-drop mutant');
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('audit: supports @manifest.json loading and parameterized action witnesses round-trip through conform', () => {
  const dir = mkTmp('manifest');
  try {
    writeSpec(
      dir,
      'Workers',
      `---- MODULE Workers ----
CONSTANTS W
VARIABLES busy

Init == busy = {}
Start(w) == w \\notin busy /\\ busy' = busy \\cup {w}
Stop(w)  == w \\in busy /\\ busy' = busy \\ {w}
Next == \\E w \\in W : Start(w) \\/ Stop(w)
====`,
      'INIT Init\nNEXT Next\nCONSTANT W = {w1, w2}\n',
    );
    writeJsonl(dir, 'start_w1.jsonl', [
      { state: { busy: [] } },
      { action: 'Start', params: ['w1'], state: { busy: ['w1'] } },
    ]);
    writeJsonl(dir, 'bad_stop.jsonl', [
      { state: { busy: [] } },
      { action: 'Stop', params: ['w1'], state: { busy: [] } },
    ]);
    const manifest = path.join(dir, 'suite.json');
    fs.writeFileSync(
      manifest,
      JSON.stringify([
        { id: 'pos_start', path: 'start_w1.jsonl', kind: 'positive' },
        { id: 'neg_stop', path: 'bad_stop.jsonl', kind: 'negative' },
      ]),
    );
    const wdir = path.join(dir, 'gaps');
    const r = cli(['audit', '-json', '-traces', `@${manifest}`, '-witness-dir', wdir, 'Workers.tla'], dir);
    assert.equal(r.code, 0, r.out);
    const j = JSON.parse(r.out);
    assert.equal(j.summary.live, 1);
    assert.equal(j.summary.negativeLive, 1);
    assert.ok(j.witnesses.length > 0);

    // Every parameterized witness must conform cleanly.
    for (const f of fs.readdirSync(wdir).filter((x) => x.endsWith('.jsonl'))) {
      const cr = cli(['conform', '-json', '-trace', path.join(wdir, f), 'Workers.tla'], dir);
      assert.equal(cr.code, 0, `parameterized witness ${f} failed conform: ${cr.out}`);
    }
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('audit: mutation-aware set cover protects unique mutant killers (Counter.tla)', () => {
  const dir = mkTmp('mut-cover');
  try {
    const counterTla = path.resolve(here, '../examples/Counter.tla');
    const counterCfg = path.resolve(here, '../examples/Counter.cfg');
    const tWeak = writeJsonl(dir, 'weak.jsonl', [
      { action: 'Next' },
    ]);
    const tStrong = writeJsonl(dir, 'strong.jsonl', [
      { state: { n: 0 } },
      { action: 'Next', state: { n: 1 } },
    ]);

    const r = cli(
      [
        'audit',
        '-json',
        '-noinvariants',
        '-mutate',
        '-config', counterCfg,
        '-trace', `weak=${tWeak}`,
        '-trace', `strong=${tStrong}`,
        counterTla,
      ],
      dir,
    );
    assert.equal(r.code, 0, r.out);
    const j = JSON.parse(r.out);

    assert.equal(j.mutation.positive.tested, 3);
    assert.equal(j.mutation.positive.killed, 3);
    assert.ok(j.redundancy.coreSet.includes('strong'), `strong trace must stay in coreSet, got ${JSON.stringify(j.redundancy)}`);
    assert.equal(
      j.redundancy.rankedCandidates.find((c: any) => c.id === 'strong'),
      undefined,
      `strong trace must not be recommended for deletion: ${JSON.stringify(j.redundancy.rankedCandidates)}`,
    );
    assert.equal(j.redundancy.equivalentGroups.length, 0, 'weak and strong traces differ in mutant kills and must not be equivalent');

    const weakCand = j.redundancy.rankedCandidates.find((c: any) => c.id === 'weak');
    assert.ok(weakCand, 'weak trace should be subsumed by strong');
    assert.equal(weakCand.relation, 'subsumed');
    assert.deepEqual(weakCand.subsumedBy, ['strong']);
    assert.equal(weakCand.uniqueMutationKills, 0);

    // Re-running mutation testing with only the proposed coreSet must preserve 100% of kills.
    const coreArgs: string[] = ['audit', '-json', '-noinvariants', '-mutate', '-config', counterCfg];
    const mapPath: Record<string, string> = { weak: tWeak, strong: tStrong };
    for (const id of j.redundancy.coreSet) {
      coreArgs.push('-trace', `${id}=${mapPath[id]}`);
    }
    coreArgs.push(counterTla);
    const rCore = cli(coreArgs, dir);
    assert.equal(rCore.code, 0, rCore.out);
    const jCore = JSON.parse(rCore.out);
    assert.equal(jCore.mutation.positive.killed, j.mutation.positive.killed);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('audit: hidden-step DAG attribution strictly respects -hidden bound (Flips.tla)', () => {
  const dir = mkTmp('hidden-bound');
  try {
    const flipsTla = path.resolve(here, 'liveness/Flips.tla');
    const cfgPath = path.join(dir, 'Flips.cfg');
    fs.writeFileSync(cfgPath, 'INIT Init\nNEXT Next\n');

    const tReset = writeJsonl(dir, 'reset.jsonl', [
      { action: 'Reset', state: { x: 0, y: 0, f: [0, 0] } },
    ]);
    const r = cli(
      ['audit', '-json', '-hidden', '2', '-config', cfgPath, '-trace', tReset, flipsTla],
      dir,
    );
    assert.equal(r.code, 0, r.out);
    const j = JSON.parse(r.out);
    const tr = j.traces[0];
    assert.equal(tr.verdict, 'live');
    assert.equal(tr.effectiveSteps, 3, `max legal steps with -hidden 2 + 1 Reset is 3, got ${tr.effectiveSteps}`);
    assert.equal(tr.covered.actionsMay, 4, `only Inc, Alt, Both, Reset can participate in valid 3-step paths, got ${tr.covered.actionsMay}`);
    assert.equal(tr.covered.actionsMust, 1, 'Reset is the only must-covered action');

    // Also verify Zero::Tag with -hidden 1 does not create self-loop cycles.
    const tInitSnap = writeJsonl(dir, 'init_snap.jsonl', [
      { state: { x: 0, y: 0, f: [0, 0] } },
    ]);
    const r2 = cli(
      ['audit', '-json', '-hidden', '1', '-config', cfgPath, '-trace', tInitSnap, flipsTla],
      dir,
    );
    assert.equal(r2.code, 0, r2.out);
    const j2 = JSON.parse(r2.out);
    assert.equal(j2.traces[0].effectiveSteps, 1, `max steps for initial snapshot with -hidden 1 is 1, got ${j2.traces[0].effectiveSteps}`);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('audit: is_equivalent_mutant preserves action identities (Flips Inc vs Alt)', () => {
  const dir = mkTmp('equiv-action-id');
  try {
    const flipsTla = path.resolve(here, 'liveness/Flips.tla');
    const cfgPath = path.join(dir, 'Flips.cfg');
    fs.writeFileSync(cfgPath, 'INIT Init\nNEXT Next\n');

    const tInc = writeJsonl(dir, 'inc.jsonl', [
      { state: { x: 0, y: 0, f: [0, 0] } },
      { action: 'Inc', state: { x: 1, y: 0, f: [0, 0] } },
    ]);
    const r = cli(
      [
        'audit',
        '-json',
        '-mutate',
        '-mutants', 'action-drop',
        '-check-equiv',
        '-config', cfgPath,
        '-trace', tInc,
        flipsTla,
      ],
      dir,
    );
    assert.equal(r.code, 0, r.out);
    const j = JSON.parse(r.out);
    assert.equal(j.mutation.equivalent, 0, 'dropping Inc or Alt changes action-labeled transitions and must not be marked equivalent');
    assert.equal(j.mutation.positive.killed, 1, 'explicit Inc trace must kill the Inc action-drop mutant');
    assert.ok(
      j.mutation.survivors.some((s: any) => s.op === 'action-drop' && s.action === 'Alt'),
      'Alt action-drop should be a survivor, not filtered as equivalent',
    );
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('audit: mutation testing classifies eval errors as invalid and candidate limits as inconclusive', () => {
  const dir = mkTmp('mut-invalid-inconclusive');
  try {
    // Sub-case A: effect-op swaps \cup to \, making Step2's CHOOSE over empty set throw an eval error.
    writeSpec(
      dir,
      'MutErr',
      `---- MODULE MutErr ----
VARIABLES s, x
Init == s = {1} /\\ x = 0
Step1 == x = 0 /\\ s' = s \\cup {1} /\\ x' = 1
Step2 == x = 1 /\\ s' = s /\\ x' = CHOOSE y \\in s : TRUE
Next == Step1 \\/ Step2
====`,
      'INIT Init\nNEXT Next\n',
    );
    const tErr = writeJsonl(dir, 'step.jsonl', [
      { state: { s: [1], x: 0 } },
      { action: 'Step1' },
      { action: 'Step2' },
    ]);
    const rErr = cli(
      ['audit', '-json', '-mutate', '-mutants', 'effect-op', '-no-check-equiv', '-trace', tErr, 'MutErr.tla'],
      dir,
    );
    assert.equal(rErr.code, 0, rErr.out);
    const jErr = JSON.parse(rErr.out);
    assert.equal(jErr.mutation.positive.killed, 0, `eval error must not count as a kill: ${JSON.stringify(jErr.mutation)}`);
    assert.ok(jErr.mutation.invalid >= 1, `expected invalid >= 1, got ${JSON.stringify(jErr.mutation)}`);
    assert.ok(jErr.mutation.positive.invalid >= 1);

    // Sub-case B: guard-negate widens nondeterminism past -limit 2, triggering candidate limit.
    writeSpec(
      dir,
      'MutLim',
      `---- MODULE MutLim ----
EXTENDS Naturals
VARIABLES x
Init == x = 0
Pick == \\E v \\in 1..5 : (v = 1 /\\ x' = v)
Next == Pick
====`,
      'INIT Init\nNEXT Next\n',
    );
    const tLim = writeJsonl(dir, 'pick.jsonl', [
      { state: { x: 0 } },
      { action: 'Pick' },
    ]);
    const rLim = cli(
      ['audit', '-json', '-limit', '2', '-mutate', '-mutants', 'guard-negate', '-no-check-equiv', '-trace', tLim, 'MutLim.tla'],
      dir,
    );
    assert.equal(rLim.code, 0, rLim.out);
    const jLim = JSON.parse(rLim.out);
    assert.ok(jLim.mutation.inconclusive >= 1, `candidate-limit abort must be classified inconclusive: ${JSON.stringify(jLim.mutation)}`);
    assert.ok(jLim.mutation.positive.inconclusive >= 1);
    assert.equal(jLim.mutation.positive.killed, 0, 'candidate-limit abort must not inflate kill count');
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('audit: ambiguous zero-must trace is protected as insufficient_evidence instead of group-subsumed by []', () => {
  const dir = mkTmp('ambig-zero-must');
  try {
    const flipsTla = path.resolve(here, 'liveness/Flips.tla');
    const cfgPath = path.join(dir, 'Flips.cfg');
    fs.writeFileSync(cfgPath, 'INIT Init\nNEXT Next\n');

    // Unlabeled step x: 0 -> 1 matches both Inc and Alt: actionsMay=2, actionsMust=0.
    const tAmbig = writeJsonl(dir, 'ambig.jsonl', [
      { state: { x: 0, y: 0, f: [0, 0] } },
      { state: { x: 1, y: 0, f: [0, 0] } },
    ]);
    const r = cli(
      ['audit', '-json', '-granularity', 'actions', '-config', cfgPath, '-trace', tAmbig, flipsTla],
      dir,
    );
    assert.equal(r.code, 0, r.out);
    const j = JSON.parse(r.out);
    assert.equal(j.traces[0].covered.actionsMay, 2);
    assert.equal(j.traces[0].covered.actionsMust, 0);
    assert.deepEqual(j.redundancy.coreSet, ['ambig'], `single ambiguous trace must be kept in coreSet, got ${JSON.stringify(j.redundancy)}`);
    assert.equal(j.redundancy.rankedCandidates.length, 0, `ambiguous trace must not be recommended for deletion: ${JSON.stringify(j.redundancy)}`);
    assert.ok(
      Array.isArray(j.redundancy.insufficientEvidence) &&
        j.redundancy.insufficientEvidence.some((e: any) => e.id === 'ambig' && e.reason === 'insufficient_evidence'),
      `expected insufficientEvidence entry for ambig, got ${JSON.stringify(j.redundancy)}`,
    );
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('audit: truncated graph never reports >100% coverage or false unreachable actions, and VIEW witnesses validate concretely', () => {
  const dir = mkTmp('trunc-and-view');
  try {
    // Part A: 4-step linear chain audited with -max-depth 2.
    writeSpec(
      dir,
      'Chain',
      `---- MODULE Chain ----
EXTENDS Naturals
VARIABLES x
Init == x = 0
S1 == x = 0 /\\ x' = 1
S2 == x = 1 /\\ x' = 2
S3 == x = 2 /\\ x' = 3
S4 == x = 3 /\\ x' = 4
Next == S1 \\/ S2 \\/ S3 \\/ S4
====`,
      'INIT Init\nNEXT Next\n',
    );
    const tFull = writeJsonl(dir, 'full.jsonl', [
      { state: { x: 0 } },
      { action: 'S1', state: { x: 1 } },
      { action: 'S2', state: { x: 2 } },
      { action: 'S3', state: { x: 3 } },
      { action: 'S4', state: { x: 4 } },
    ]);
    const r = cli(['audit', '-json', '-max-depth', '2', '-trace', tFull, 'Chain.tla'], dir);
    assert.equal(r.code, 0, r.out);
    const j = JSON.parse(r.out);
    assert.equal(j.graph.complete, false);
    assert.ok(j.coverage.actions.pctMust <= 100, `action coverage exceeded 100%: ${JSON.stringify(j.coverage.actions)}`);
    assert.ok(j.coverage.actionParts.pctMust <= 100, `actionParts coverage exceeded 100%: ${JSON.stringify(j.coverage.actionParts)}`);
    assert.equal(j.coverage.truncated, true);
    assert.equal(j.coverage.denominatorStatus, 'unknown-truncated');
    assert.deepEqual(j.graph.unreachableActions, [], 'truncated graph must not report covered actions as unreachable');

    // Part B: VIEW hides `flag`, collapsing (x=1, flag=1) and (x=1, flag=0) into one graph node.
    // Consolidated BFS witnesses must validate concretely and pass `everystate conform`.
    writeSpec(
      dir,
      'ViewGap',
      `---- MODULE ViewGap ----
EXTENDS Naturals
VARIABLES x, flag
V == x
Init == x = 0 /\\ flag = 0
GoA == x = 0 /\\ x' = 1 /\\ flag' = 1
GoB == x = 0 /\\ x' = 1 /\\ flag' = 0
NeedFlag == x = 1 /\\ flag = 1 /\\ x' = 2 /\\ flag' = 1
NeedZero == x = 1 /\\ flag = 0 /\\ x' = 2 /\\ flag' = 0
Next == GoA \\/ GoB \\/ NeedFlag \\/ NeedZero
====`,
      'INIT Init\nNEXT Next\nVIEW V\n',
    );
    const wdir = path.join(dir, 'view_witnesses');
    const rv = cli(['audit', '-json', '-consolidate', '-witness-dir', wdir, 'ViewGap.tla'], dir);
    assert.equal(rv.code, 0, rv.out);
    const jv = JSON.parse(rv.out);
    assert.ok(jv.witnesses.length > 0, 'expected synthesized witnesses under VIEW');
    for (const f of fs.readdirSync(wdir).filter((x) => x.endsWith('.jsonl'))) {
      const cr = cli(['conform', '-json', '-trace', path.join(wdir, f), 'ViewGap.tla'], dir);
      assert.equal(cr.code, 0, `VIEW witness ${f} failed conform: ${cr.out}`);
    }
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('audit: propagates exact trace-error details and reports equivCheckSkipped above 20k states', () => {
  const dir = mkTmp('ux-details');
  try {
    writeSpec(dir, 'Order', ORDER_SPEC, ORDER_CFG);
    const tBadVar = writeJsonl(dir, 'bad_var.jsonl', [
      { state: { nonexistent_field: 42 } },
    ]);
    const tBadJson = path.join(dir, 'bad_json.jsonl');
    fs.writeFileSync(tBadJson, '{not valid json\n');

    const rErr = cli(['audit', '-json', '-trace', tBadVar, '-trace', tBadJson, 'Order.tla'], dir);
    assert.equal(rErr.code, 21, rErr.out);
    const jErr = JSON.parse(rErr.out);
    const byId = Object.fromEntries(jErr.traces.map((t: any) => [t.id, t]));

    assert.equal(byId.bad_var.verdict, 'trace-error');
    assert.notEqual(byId.bad_var.reason, 'malformed-trace');
    assert.ok(
      String(byId.bad_var.reason).includes('nonexistent_field') || String(byId.bad_var.detail).includes('nonexistent_field'),
      `expected exact variable error in reason/detail, got ${JSON.stringify(byId.bad_var)}`,
    );
    assert.equal(byId.bad_json.verdict, 'trace-error');
    assert.notEqual(byId.bad_json.reason, 'malformed-trace');
    assert.ok(typeof byId.bad_json.detail === 'string' && byId.bad_json.detail.length > 0);

    // Spec with 20,006 states (> 20,000 auto-equiv threshold).
    writeSpec(
      dir,
      'BigCounter',
      `---- MODULE BigCounter ----
EXTENDS Naturals
VARIABLE n
Init == n = 0
Inc == n < 20005 /\\ n' = n + 1
Next == Inc
====`,
      'INIT Init\nNEXT Next\n',
    );
    const tBig = writeJsonl(dir, 'big.jsonl', [
      { state: { n: 0 } },
      { action: 'Inc', state: { n: 1 } },
    ]);
    const rBig = cli(['audit', '-json', '-mutate', '-max-mutants', '5', '-trace', tBig, 'BigCounter.tla'], dir);
    assert.equal(rBig.code, 0, rBig.out);
    const jBig = JSON.parse(rBig.out);
    assert.equal(jBig.graph.complete, true);
    assert.equal(jBig.graph.states, 20006);
    assert.equal(jBig.mutation.equivCheckSkipped, true);
    assert.ok(
      typeof jBig.mutation.equivCheckSkipReason === 'string' && jBig.mutation.equivCheckSkipReason.includes('20000'),
      `expected threshold reason, got ${JSON.stringify(jBig.mutation)}`,
    );

    const rBigText = cli(['audit', '-mutate', '-max-mutants', '5', '-trace', tBig, 'BigCounter.tla'], dir);
    assert.equal(rBigText.code, 0, rBigText.out);
    assert.ok(rBigText.out.includes('SKIPPED') || rBigText.out.includes('skipped'), `expected text report to mention skipped equiv check:\n${rBigText.out}`);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('audit: ignores lossy VIEW so unique mutant killers and reachable actions are never hidden (Flips.tla)', () => {
  const dir = mkTmp('view-flips');
  try {
    const flipsTla = path.resolve(here, 'liveness/Flips.tla');
    const cfgPath = path.join(dir, 'FlipsView.cfg');
    fs.writeFileSync(cfgPath, 'INIT Init\nNEXT Next\nVIEW V\n');

    const tShort = writeJsonl(dir, 'short.jsonl', [
      { action: 'Bump', params: [1] },
    ]);
    const tLong = writeJsonl(dir, 'long.jsonl', [
      { action: 'Bump', params: [1] },
      { action: 'Clear' },
    ]);

    const r = cli(
      [
        'audit',
        '-json',
        '-config',
        cfgPath,
        '-mutate',
        '-mutants',
        'action-drop',
        '-trace',
        `short=${tShort}`,
        '-trace',
        `long=${tLong}`,
        flipsTla,
      ],
      dir,
    );
    assert.equal(r.code, 0, r.out);
    const j = JSON.parse(r.out);
    assert.equal(j.graph.complete, true);
    assert.deepEqual(j.graph.unreachableActions, [], `Clear must not be declared unreachable under VIEW V: ${JSON.stringify(j.graph)}`);
    assert.equal(j.mutation.equivalent, 0, `dropping Clear must not be misclassified equivalent under VIEW V: ${JSON.stringify(j.mutation)}`);
    assert.ok(j.redundancy.coreSet.includes('long'), `long (unique Clear killer) must stay in coreSet: ${JSON.stringify(j.redundancy)}`);
    assert.ok(
      !j.redundancy.rankedCandidates.some((c: any) => c.id === 'long'),
      `long must never be recommended for deletion: ${JSON.stringify(j.redundancy)}`,
    );
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('audit: colliding trace IDs deduplicate cleanly and never corrupt mutation-aware set cover', () => {
  const dir = mkTmp('id-collision');
  try {
    const counterTla = path.resolve(here, '../examples/Counter.tla');
    const counterCfg = path.resolve(here, '../examples/Counter.cfg');

    const tWeak = writeJsonl(dir, 'weak.jsonl', [{ action: 'Next' }]);
    const tStrong = writeJsonl(dir, 'strong.jsonl', [
      { state: { n: 0 } },
      { action: 'Next', state: { n: 1 } },
    ]);

    // Previously `x`, `x`, `x#2` collapsed to `x`, `x#2`, `x#2`, letting the weak trace steal kills.
    const r = cli(
      [
        'audit',
        '-json',
        '-config',
        counterCfg,
        '-noinvariants',
        '-mutate',
        '-trace',
        `x=${tWeak}`,
        '-trace',
        `x=${tWeak}`,
        '-trace',
        `x#2=${tStrong}`,
        counterTla,
      ],
      dir,
    );
    assert.equal(r.code, 0, r.out);
    const j = JSON.parse(r.out);

    const ids: string[] = j.traces.map((t: any) => t.id);
    assert.equal(new Set(ids).size, 3, `all trace IDs must be unique, got ${JSON.stringify(ids)}`);
    const strongTrace = j.traces.find((t: any) => t.path === tStrong);
    assert.ok(strongTrace, 'strong trace missing from report');
    assert.ok(
      j.redundancy.coreSet.includes(strongTrace.id),
      `strong killer (${strongTrace.id}) must be protected in coreSet: ${JSON.stringify(j.redundancy)}`,
    );
    assert.ok(
      !j.redundancy.rankedCandidates.some((c: any) => c.id === strongTrace.id),
      `strong killer (${strongTrace.id}) must never be marked redundant: ${JSON.stringify(j.redundancy)}`,
    );
    assert.equal(j.mutation.positive.killed, 3);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('audit: truncated graph blocks false equivalence and skips -check-equiv even when forced', () => {
  const dir = mkTmp('trunc-false-equiv');
  try {
    const flipsTla = path.resolve(here, 'liveness/Flips.tla');
    const cfgPath = path.join(dir, 'Flips.cfg');
    fs.writeFileSync(cfgPath, 'INIT Init\nNEXT Next\n');

    const tShort = writeJsonl(dir, 'short.jsonl', [{ action: 'Inc' }]);
    const tAmb = writeJsonl(dir, 'amb.jsonl', [{ action: 'Inc' }, { state: { x: 2 } }]);

    const r = cli(
      [
        'audit',
        '-json',
        '-config',
        cfgPath,
        '-max-depth',
        '2',
        '-mutate',
        '-mutants',
        'action-drop',
        '-check-equiv',
        '-trace',
        `short=${tShort}`,
        '-trace',
        `amb=${tAmb}`,
        flipsTla,
      ],
      dir,
    );
    assert.equal(r.code, 0, r.out);
    const j = JSON.parse(r.out);
    assert.equal(j.graph.complete, false);
    assert.equal(j.mutation.equivCheckSkipped, true, `equiv check must be skipped on truncated graph: ${JSON.stringify(j.mutation)}`);
    assert.equal(j.mutation.equivalent, 0, `no mutant may be filtered as equivalent on truncated graph: ${JSON.stringify(j.mutation)}`);
    assert.equal(j.redundancy.equivalentGroups.length, 0, `short and amb must not be declared equivalent: ${JSON.stringify(j.redundancy)}`);
    assert.ok(j.redundancy.coreSet.includes('amb'), `amb must stay protected in coreSet: ${JSON.stringify(j.redundancy)}`);
    assert.ok(
      !j.redundancy.rankedCandidates.some((c: any) => c.id === 'amb'),
      `amb must not be recommended for deletion: ${JSON.stringify(j.redundancy)}`,
    );
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('audit: stuttering strictly enforces candidate -limit', () => {
  const dir = mkTmp('stutter-limit');
  try {
    const flipsTla = path.resolve(here, 'liveness/Flips.tla');
    const cfgPath = path.join(dir, 'Flips.cfg');
    fs.writeFileSync(cfgPath, 'INIT Init\nNEXT Next\n');

    const t = writeJsonl(dir, 'stut.jsonl', [
      { state: { x: 0 } },
      { state: { x: 0 } },
    ]);

    const r = cli(['audit', '-json', '-config', cfgPath, '-stutter', '-limit', '3', '-trace', t, flipsTla], dir);
    assert.equal(r.code, 22, `expected EXIT_LIMIT (22), got ${r.code}: ${r.out}`);
    const j = JSON.parse(r.out);
    assert.equal(j.traces[0].verdict, 'limit', `stutter + steps exceeding -limit 3 must return limit: ${JSON.stringify(j.traces[0])}`);
    assert.ok(j.traces[0].maxCandidates <= 3, `maxCandidates must not exceed -limit 3: ${JSON.stringify(j.traces[0])}`);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('audit: synthesized -consolidate witnesses respect model invariants even under -noinvariants', () => {
  const dir = mkTmp('witness-invariants');
  try {
    const counterTla = path.resolve(here, '../examples/Counter.tla');
    const counterCfg = path.resolve(here, '../examples/Counter.cfg');
    const wDir = path.join(dir, 'witnesses');

    const r = cli(
      ['audit', '-json', '-config', counterCfg, '-noinvariants', '-consolidate', '-witness-dir', wDir, counterTla],
      dir,
    );
    assert.equal(r.code, 0, r.out);
    const j = JSON.parse(r.out);
    assert.ok(j.witnesses.length >= 1, `expected at least 1 invariant-safe witness: ${JSON.stringify(j.witnesses)}`);

    for (const w of j.witnesses) {
      const wf = path.join(wDir, `${w.id}.jsonl`);
      assert.ok(fs.existsSync(wf), `missing witness file ${wf}`);
      const cr = cli(['conform', '-json', '-config', counterCfg, '-trace', wf, counterTla], dir);
      assert.equal(cr.code, 0, `witness ${w.id} violated Counter invariants/conformance: ${cr.out}`);
      const cj = JSON.parse(cr.out);
      assert.equal(cj.status, 'conforms', `witness ${w.id} must conform cleanly: ${cr.out}`);
    }
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('audit: -noconstraints clears BFS constraints so equiv check and set cover match conform (Flips.tla)', () => {
  const dir = mkTmp('noconstraints-flips');
  try {
    const flipsTla = path.resolve(here, 'liveness/Flips.tla');
    const cfgPath = path.join(dir, 'FlipsConstrained.cfg');
    fs.writeFileSync(cfgPath, 'INIT Init\nNEXT Next\nCONSTRAINT Init\n');

    const tShort = writeJsonl(dir, 'short.jsonl', [
      { action: 'Bump', params: [1], state: { f: { '1': 1, '2': 0 } } },
    ]);
    const tLong = writeJsonl(dir, 'long.jsonl', [
      { action: 'Bump', params: [1], state: { f: { '1': 1, '2': 0 } } },
      { action: 'Clear', state: { f: { '1': 0, '2': 0 } } },
    ]);

    const r = cli(
      [
        'audit',
        '-json',
        '-config',
        cfgPath,
        '-noconstraints',
        '-mutate',
        '-mutants',
        'effect-unchanged',
        '-check-equiv',
        '-trace',
        `short=${tShort}`,
        '-trace',
        `long=${tLong}`,
        flipsTla,
      ],
      dir,
    );
    assert.equal(r.code, 0, r.out);
    const j = JSON.parse(r.out);
    assert.ok(j.graph.states > 1, `BFS under -noconstraints must not be limited to CONSTRAINT Init (got ${j.graph.states} state(s))`);
    assert.equal(j.graph.complete, true);
    assert.deepEqual(j.graph.unreachableActions, [], `Clear must be reachable under -noconstraints: ${JSON.stringify(j.graph)}`);
    assert.ok(j.redundancy.coreSet.includes('long'), `long (unique Clear killer) must stay in coreSet: ${JSON.stringify(j.redundancy)}`);
    assert.ok(
      !j.redundancy.rankedCandidates.some((c: any) => c.id === 'long'),
      `long must not be recommended for deletion: ${JSON.stringify(j.redundancy)}`,
    );
    assert.ok(j.mutation.positive.killed >= 2, `expected both Bump and Clear effect-unchanged mutants killed: ${JSON.stringify(j.mutation)}`);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});
