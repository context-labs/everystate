// Fairness written out by hand as []<>~G \/ []<><<A>>_v (issue 19). A conjunction of n such conditions must
// not be expanded into 2^n cases: like TLC, []<>p \/ []<>q is checked as []<>(p \/ q). The verdicts of
// HandFair.tla are the ones Java TLC gives.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { spawn, spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';

const here = import.meta.dirname;
const bin = path.resolve(here, '../target/release/everystate');
function place(spec: string, cfg: string) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-liveness-'));
  fs.copyFileSync(path.join(here, 'liveness', spec + '.tla'), path.join(dir, spec + '.tla'));
  fs.writeFileSync(path.join(dir, spec + '.cfg'), cfg);
  return dir;
}
function check(spec: string, cfg: string, args: string[] = [], env: Record<string, string> = {}) {
  const dir = place(spec, cfg);
  const r = spawnSync(bin, [...args, spec + '.tla'], { cwd: dir, encoding: 'utf8', env: { ...process.env, ...env }, maxBuffer: 1 << 28 });
  fs.rmSync(dir, { recursive: true, force: true });
  return r;
}
for (const k of [3, 17, 24, 40]) {
  test(`${k} hand-written fairness conditions`, () => {
    const r = check('ManyFair', `SPECIFICATION Spec\nCONSTANT K = ${k}\nPROPERTY Done\nCHECK_DEADLOCK FALSE\n`);
    assert.equal(r.status, 0, r.stdout);
    assert.match(r.stdout, new RegExp(`${k + 1} states generated, 2 distinct states found`));
  });
}
const VERDICTS: [string, number, number][] = [['P1', 0, 0], ['P2', 0, 0], ['P3', 13, 3], ['P4', 13, 2], ['P5', 0, 0], ['P6', 13, 3], ['P7', 0, 0]];
for (const [prop, status, states] of VERDICTS) {
  test(`HandFair ${prop}`, () => {
    const r = check('HandFair', `SPECIFICATION Spec\nCONSTANT K = 2\nPROPERTY ${prop}\nCHECK_DEADLOCK FALSE\n`);
    assert.equal(r.status, status, r.stdout);
    assert.match(r.stdout, /15 states generated, 6 distinct states found/);
    // the counterexample has as many states as TLC's
    assert.equal((r.stdout.match(/^State \d+: </gm) ?? []).length, states);
  });
}

// What a check of temporal properties keeps in memory (issue 20): the states of the recorded graph as
// rows of value ids, its steps in flat arrays, and under a VIEW the state every step really leads to
// as a row too. The exit statuses and state counts are the ones Java TLC 2026.11.06 gives, and the
// output is the same with several workers from the first level on and with a check of the properties
// after every few states.
const scrub = (s: string) => s.replace(/^Parsing file .*$/gm, 'Parsing file F').replace(/\d{4}-\d\d-\d\d \d\d:\d\d:\d\d/g, 'T').replace(/Finished in [^\n]*/g, 'Finished in D').replace(/with \d+ workers? on \d+ cores/g, 'with N workers');
const PAR = { EVERYSTATE_PAR_MIN: '1', EVERYSTATE_PAR_CHUNK: '2' };
const OFTEN = { EVERYSTATE_LNCHECK_FIRST: '2' };
// TLC: with the view 4 states and Low violated (the state kept for x = 3 has h = 1; Back is a step only to
// the state it really leads to), without it 8 states and both properties hold
const HIDDEN: [string, string, number, RegExp][] = [
  ['Round', 'VIEW V\n', 0, /^5 states generated, 4 distinct states found, 0 states left on queue\.$/m],
  ['Low', 'VIEW V\n', 13, /^5 states generated, 4 distinct states found, 0 states left on queue\.$/m],
  ['Round', '', 0, /^9 states generated, 8 distinct states found, 0 states left on queue\.$/m],
  ['Low', '', 0, /^9 states generated, 8 distinct states found, 0 states left on queue\.$/m],
];
for (const [prop, view, status, counts] of HIDDEN) {
  test(`Hidden ${prop}${view ? ' under a VIEW' : ''}: the steps lead to states that are not the ones kept`, () => {
    const cfg = `SPECIFICATION Spec\n${view}PROPERTY ${prop}\n`;
    const one = check('Hidden', cfg);
    assert.equal(one.status, status, one.stdout);
    assert.match(one.stdout, counts);
    assert.equal(scrub(check('Hidden', cfg, ['-workers', '3'], PAR).stdout), scrub(one.stdout));
    const often = check('Hidden', cfg, [], OFTEN);
    assert.equal(often.status, status, often.stdout);
    assert.equal(scrub(check('Hidden', cfg, ['-workers', '3'], { ...PAR, ...OFTEN }).stdout), scrub(often.stdout));
  });
}

const gossip = (cap: number, spec: string, props: string) => `CONSTANTS N = 3\nK = 1\nCap = ${cap}\nSPECIFICATION ${spec}\nINVARIANT TypeOK\nPROPERTY ${props}\nCHECK_DEADLOCK FALSE\n`;
// TLC -lncheck final, Cap = 2: Spec exit 0, Lazy exit 13, both "123943 states generated, 55910 distinct states found"
for (const [spec, props, status] of [['Spec', 'Converge Spread', 0], ['Lazy', 'Converge', 13]] as [string, string, number][]) {
  test(`Gossip ${spec}: large states, the counts of TLC with one worker and with four`, () => {
    const one = check('Gossip', gossip(2, spec, props), ['-lncheck', 'final']);
    assert.equal(one.status, status, one.stdout.slice(-2000));
    assert.match(one.stdout, /^123943 states generated, 55910 distinct states found, 0 states left on queue\.$/m);
    // (the states the workers find reach the main thread as bytes and become rows there)
    const four = check('Gossip', gossip(2, spec, props), ['-lncheck', 'final', '-workers', '4'], PAR);
    assert.equal(scrub(four.stdout), scrub(one.stdout));
  });
}

// Peak resident memory, read from /proc while the check runs. Cap = 3: 204,041 states, each a function of
// functions, a set of records and a function of sequences of records. Kept as rows of ids, with each
// distinct value once, the run needs 120 MB with four workers; when every state was rebuilt as values
// of its own at the end of the parallel search (0.4.6) it needed 585 MB.
async function peakOf(spec: string, cfg: string, args: string[], env: Record<string, string> = {}) {
  const dir = place(spec, cfg);
  const p = spawn(bin, [...args, spec + '.tla'], { cwd: dir, env: { ...process.env, ...env } });
  let [out, peak] = ['', 0];
  p.stdout.on('data', d => (out += d));
  const poll = setInterval(() => {
    try {
      peak = Math.max(peak, Number(/^VmHWM:\s+(\d+) kB/m.exec(fs.readFileSync(`/proc/${p.pid}/status`, 'utf8'))?.[1] ?? 0) / 1024);
    } catch { /* the process has ended */ }
  }, 10);
  const status = await new Promise(res => p.on('close', res));
  clearInterval(poll);
  fs.rmSync(dir, { recursive: true, force: true });
  return { status, out, peak };
}
test('Gossip with four workers: the states are not kept as values (peak memory)', { skip: !fs.existsSync('/proc/self/status') }, async () => {
  const { status, out, peak } = await peakOf('Gossip', gossip(3, 'Spec', 'Converge'), ['-lncheck', 'final', '-workers', '4'], { EVERYSTATE_PAR_MIN: '1' });
  assert.equal(status, 0, out.slice(-2000));
  // TLC: "616414 states generated, 204041 distinct states found, 0 states left on queue."
  assert.match(out, /^616414 states generated, 204041 distinct states found, 0 states left on queue\.$/m);
  assert.ok(peak > 30, `no reading of the peak memory (${peak} MB)`);
  assert.ok(peak < 300, `peak resident memory ${peak.toFixed(0)} MB`);
});

// With -lncheck off no check asks for the value of a predicate: the search does not evaluate them, and the
// run is the one it was (46 MB; 80 MB when the search evaluated them and kept its frontier as values).
test('Gossip with -lncheck off: the search evaluates no predicate (peak memory)', { skip: !fs.existsSync('/proc/self/status') }, async () => {
  const { status, out, peak } = await peakOf('Gossip', gossip(3, 'Spec', 'Converge Spread'), ['-lncheck', 'off']);
  assert.equal(status, 0, out.slice(-2000));
  assert.match(out, /^616414 states generated, 204041 distinct states found, 0 states left on queue\.$/m);
  assert.ok(peak > 30, `no reading of the peak memory (${peak} MB)`);
  assert.ok(peak < 62, `peak resident memory ${peak.toFixed(0)} MB`);
});

// Temporal properties checked without the states (issue 101). Where the fairness conditions are of actions
// of the next-state relation, the search evaluates the predicates of the properties in every state it
// expands and its steps decide the fairness; the states are let go as in a check of invariants only.
// With a CONSTRAINT the steps do not decide the fairness and the states are kept: NoLimit is TRUE, so
// that check must print the same. Exit statuses, state counts and the number of states of the
// counterexample are the ones Java TLC 2026.11.06 gives (N = 3, K = 3, P = 4).
const padded = (spec: string, prop: string, extra: string, n = 3, k = 3, p = 4) => `SPECIFICATION ${spec}\nCONSTANTS N = ${n}\nK = ${k}\nP = ${p}\nPROPERTY ${prop}\n${extra}`;
const PADDED: [string, string, number, number][] = [['Fair', 'Finishes', 0, 0], ['Fair', 'Grows', 0, 0], ['Half', 'Finishes', 13, 9], ['Half', 'Grows', 13, 8], ['Lazy', 'Finishes', 13, 9], ['Lazy', 'Grows', 13, 8],
  // (Starts speaks of the initial states, and is checked on kept states in any case)
  ['Fair', 'Starts', 0, 0], ['Half', 'Starts', 13, 9]];
for (const [spec, prop, status, states] of PADDED) {
  for (const [view, counts] of [['', /^319 states generated, 145 distinct states found, 0 states left on queue\.$/m], ['VIEW View\n', /^146 states generated, 64 distinct states found, 0 states left on queue\.$/m]] as [string, RegExp][]) {
    test(`Padded ${spec} ${prop}${view ? ' under a VIEW' : ''}: without the states, as with them`, () => {
      const cfg = padded(spec, prop, view);
      const one = check('Padded', cfg);
      assert.equal(one.status, status, one.stdout);
      assert.match(one.stdout, counts);
      assert.equal((one.stdout.match(/^State \d+: </gm) ?? []).length, states);
      assert.equal(scrub(check('Padded', cfg + 'CONSTRAINT NoLimit\n').stdout), scrub(one.stdout));
      assert.equal(scrub(check('Padded', cfg, ['-workers', '3'], PAR).stdout), scrub(one.stdout));
      const often = check('Padded', cfg, [], OFTEN);
      assert.equal(often.status, status, often.stdout);
      assert.equal(scrub(check('Padded', cfg + 'CONSTRAINT NoLimit\n', [], OFTEN).stdout), scrub(often.stdout));
      assert.equal(scrub(check('Padded', cfg, ['-workers', '3'], { ...PAR, ...OFTEN }).stdout), scrub(often.stdout));
    });
  }
}
// A predicate that prints, by way of a name its LET defines: the search must not evaluate it in every state
// it expands, or the output changes. The check on kept states asks for it in 32 states before it finds
// the counterexample (TLC, which evaluates every predicate in every state, prints 154 lines).
test('Padded Half Says: a predicate with an effect is evaluated when the check asks, as on kept states', () => {
  const cfg = padded('Half', 'Says', '');
  const one = check('Padded', cfg);
  assert.equal(one.status, 13, one.stdout);
  assert.equal((one.stdout.match(/^<<"count", \d>>$/gm) ?? []).length, 32);
  assert.equal(scrub(check('Padded', cfg + 'CONSTRAINT NoLimit\n').stdout), scrub(one.stdout));
  assert.equal(scrub(check('Padded', cfg, ['-workers', '3'], PAR).stdout), scrub(one.stdout));
});
// A predicate or a comparison that has no value (see the module). TLC evaluates every predicate in every
// state and stops at the first failure; here a failure is noticed when the check asks for the value, with
// the states or without them, and is then reported from where TLC's search stops. The statuses below are
// the ones on which the two agree (null: they do not: the check never asks), and TLC finds the
// counterexample of ByPc Never (3 states and back).
const MARKED: [string, string, number | null][] = [['Spec', 'Never', 13], ['Spec', 'Round', 13], ['Spec', 'Early', 13], ['Spec', 'Table', 255],
  ['Weak', 'Never', 255], ['Weak', 'Round', 255], ['Weak', 'Table', 255], ['Weak', 'Early', null], ['Strong', 'Never', 255], ['Strong', 'Round', 255], ['Strong', 'Table', 255], ['Strong', 'Early', null],
  ['ByPc', 'Never', 13], ['ByPc', 'Round', 0], ['ByPc', 'Early', 0], ['ByPc', 'Table', 255]];
for (const [spec, prop, status] of MARKED) {
  test(`Marked ${spec} ${prop}: a value that cannot be had, without the states as with them`, () => {
    const cfg = `SPECIFICATION ${spec}\nPROPERTY ${prop}\n`;
    const one = check('Marked', cfg);
    if (status !== null) assert.equal(one.status, status, one.stdout);
    const kept = check('Marked', cfg + 'CONSTRAINT NoLimit\n');
    assert.equal(kept.status, one.status);
    assert.equal(scrub(kept.stdout), scrub(one.stdout));
    assert.equal(kept.stderr, one.stderr);
    const par = check('Marked', cfg, ['-workers', '3'], PAR);
    assert.equal(par.status, one.status);
    assert.equal(scrub(par.stdout), scrub(one.stdout));
  });
}
// The report of such a failure without the states: the behaviour up to the state TLC stops at is found
// again and the steps up to it are counted by taking them again. Output of Java TLC 2026.11.06 (it stops
// when the state with pc = 1 has been expanded, and f[2] is asked for in the state that step leads to).
for (const [spec, extra] of [['Spec', ''], ['Spec', 'CONSTRAINT NoLimit\n'], ['ByPc', ''], ['ByPc', 'CONSTRAINT NoLimit\n']]) {
  test(`Marked ${spec} Table${extra ? ' with a CONSTRAINT' : ''}: the failure is reported where TLC stops`, () => {
    const cfg = `SPECIFICATION ${spec}\nPROPERTY Table\n${extra}`;
    for (const r of [check('Marked', cfg), check('Marked', cfg, ['-workers', '3'], PAR)]) {
      assert.equal(r.status, 255, r.stdout);
      assert.match(r.stdout, /to argument 2, which is not in the domain of the function\./);
      assert.match(r.stdout, /Error: The behavior up to this point is:\nState 1: <Initial predicate>\n\/\\ x = 0\n\/\\ pc = 0\n\nState 2: <A [^\n]*>\n\/\\ x = 1\n\/\\ pc = 1\n\n3 states generated, 3 distinct states found, 1 states left on queue\.\nThe depth of the complete state graph search is 3\./);
    }
  });
}
test('Marked ByPc Never: the counterexample is rebuilt from the steps', () => {
  const r = check('Marked', 'SPECIFICATION ByPc\nPROPERTY Never\n');
  assert.match(r.stdout, /State 3: <B [^\n]*>\n\/\\ x = "a"\n\/\\ pc = 2\n\nBack to state 1: <C /);
});

// The states of a long counterexample in a deep graph are found again in time linear in its length: 0.2 s
// here, and 94 s when each state was found by the whole way from the initial state. Status and counts
// are TLC's; its counterexample starts the round elsewhere.
test('Ring: the 20,000 states of a counterexample are found again by the ways they share', () => {
  const cfg = 'SPECIFICATION Spec\nCONSTANT N = 20000\nPROPERTY Stays\n';
  const t0 = Date.now();
  const one = check('Ring', cfg);
  assert.ok(Date.now() - t0 < 30000, `${Date.now() - t0} ms`);
  assert.equal(one.status, 13, one.stdout.slice(-2000));
  assert.match(one.stdout, /^40003 states generated, 40000 distinct states found, 0 states left on queue\.$/m);
  assert.equal(scrub(check('Ring', cfg + 'CONSTRAINT NoLimit\n').stdout), scrub(one.stdout));
});

// Peak resident memory without the states: 46,656 states under the VIEW, each with a payload of 600
// numbers of which the states share little. The run needs 100 MB with one worker and 300 MB with four;
// when the states were kept for the check it needed 515 MB and 900 MB. What it needs beyond the 70 and
// 120 MB of a run with EVERYSTATE_STEP_CACHE=off is what the trial of the step cache interns in each
// thread, which the table of values then keeps: the trial ends when that reaches the cache's budget
// (32 MB of values per thread, `Plans::spare`), so the peak does not follow how the times of a trial
// happen to fall. Before that bound four workers needed 340 to 450 MB from one run to the next, and
// 510 to 980 MB with a cheaper interning that made the trials longer.
for (const [workers, limit] of [[1, 250], [4, 450]]) {
  test(`Padded with ${workers} worker${workers > 1 ? 's' : ''}: the states are not kept (peak memory)`, { skip: !fs.existsSync('/proc/self/status') }, async () => {
    const { status, out, peak } = await peakOf('Padded', padded('Fair', 'Finishes', 'VIEW View\n', 6, 5, 600), ['-workers', String(workers)], { EVERYSTATE_PAR_MIN: '1' });
    assert.equal(status, 0, out.slice(-2000));
    // TLC: "233282 states generated, 46656 distinct states found, 0 states left on queue."
    assert.match(out, /^233282 states generated, 46656 distinct states found, 0 states left on queue\.$/m);
    assert.ok(peak > 30, `no reading of the peak memory (${peak} MB)`);
    assert.ok(peak < limit, `peak resident memory ${peak.toFixed(0)} MB`);
  });
}
