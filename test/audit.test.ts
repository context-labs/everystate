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
