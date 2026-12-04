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

// A VIEW that hides a variable a property or a fairness condition speaks of. TLC builds the graph it
// checks from the one state the search keeps for each value of the view (docs/TLC_NOTES.md), and its
// verdict is given here, with the states kept or not, with any number of workers, and with a check
// after every few states. Java TLC 2026.11.06 with one worker and each of 35 values of -fp: the exit
// status and the counts below (before, P4 and P7 were reported violated).
const VIEWED: [string, string, number, RegExp][] = [
  ...['S1', 'S2', 'S8'].map((s): [string, string, number, RegExp] => ['Turns', `SPECIFICATION ${s}\nPROPERTY P4\nCONSTANT Procs = {a, b, c}\nCHECK_DEADLOCK FALSE\nVIEW V\n`, 0, /^105 states generated, 20 distinct states found, 0 states left on queue\.$/m]),
  ['Flips', 'SPECIFICATION S4\nPROPERTY P7\nCHECK_DEADLOCK FALSE\nVIEW W\n', 0, /^81 states generated, 12 distinct states found, 0 states left on queue\.$/m],
];
// The same for properties with the shape of a safety property, which are checked while the states are
// found: TLC stops with these counts and exit status 12 (before, the search ran to its end and the
// properties held). The fourth number is the length of TLC's counterexample where every -fp gives one length.
const VIEWED_EARLY: [string, string, string, number | null][] = [
  ['Q2', 'V', '22 states generated, 6 distinct states found, 3 states left', null], ['Q3', 'W', '22 states generated, 8 distinct states found, 5 states left', null],
  ['Q4', 'V', '29 states generated, 6 distinct states found, 2 states left', 2], ['Q4', 'W', '35 states generated, 10 distinct states found, 5 states left', 5],
  ['Q5', 'V', '35 states generated, 6 distinct states found, 1 states left', null], ['Q6', 'V', '41 states generated, 6 distinct states found, 0 states left', 4],
  ['Q6', 'W', '35 states generated, 10 distinct states found, 5 states left', 5],
];
function everyWay(spec: string, cfg: string, status: number, counts: RegExp) {
  const one = check(spec, cfg);
  assert.equal(one.status, status, one.stdout);
  assert.match(one.stdout, counts);
  const kept = cfg + 'CONSTRAINT NoLimit\n';
  for (const other of [check(spec, kept), check(spec, cfg, ['-workers', '3'], PAR), check(spec, kept, ['-workers', '3'], PAR)]) assert.equal(scrub(other.stdout), scrub(one.stdout));
  const often = check(spec, cfg, [], OFTEN);
  assert.equal(often.status, status, often.stdout);
  assert.match(often.stdout, counts);
  for (const other of [check(spec, kept, [], OFTEN), check(spec, cfg, ['-workers', '3'], { ...PAR, ...OFTEN })]) assert.equal(scrub(other.stdout), scrub(often.stdout));
  return one;
}
for (const [spec, cfg, status, counts] of VIEWED) {
  test(`${spec} ${cfg.split('\n').slice(0, 2).join(' ')}: a VIEW hides a variable of the property, TLC's verdict`, () => {
    everyWay(spec, cfg, status, counts);
  });
}
for (const [prop, view, counts, states] of VIEWED_EARLY) {
  test(`Flips ${prop} under the VIEW ${view}: a safety-shaped property and a hidden variable, where TLC stops`, () => {
    const one = everyWay('Flips', `SPECIFICATION Base\nPROPERTY ${prop}\nCHECK_DEADLOCK FALSE\nVIEW ${view}\n`, 12, new RegExp(`^${counts} on queue\\.$`, 'm'));
    if (states !== null) assert.equal((one.stdout.match(/^State \d+: </gm) ?? []).length, states);
  });
}

// Properties that read TLCGet("level") (Levels.tla says which level TLC has where). Java TLC 2026.11.06
// with one worker and each of 14 values of -fp: the exit status of P1 to P36 in turn, after "@" the states
// generated, distinct and left where TLC stops early (else 26, 10, 0, and 14, 5, 0 under the VIEW).
// What it prints, from 23 values of -fp. After the status "~" where its message names no property
// (the states it prints do not violate it at the levels they have there), "?" where that depends on
// -fp (P36 is reported as an invariant). After ":" its counterexample: the states as x and y, then "!" for stuttering or "<" and the
// state it goes back to, where TLC prints the same one with all of them; the number of states where
// only that is the same; "-" where that depends on -fp too. Before, 104 of the 216 had another exit
// status (Spec P6: 0 where TLC has 13).
const LEVELS: [string, boolean, string][] = [
  ['Spec', false, '13:10.31.00.20! 13:10! 13:10! 13:10! 0 13?:- 13:- 13:10.31.00.20! 13:6 12~@14,8,3:10.41 12@17,9,3:3 0 12?@14,8,3:- 12@12,8,4:10.31 13:2 13:3 13:- 13:10! 13:10! 0 0 0 13:- 13:10.31.00.20! 12?@19,9,2:- 13:1 13:10! 13~:- 13:- 13:10.31! 13:3 13:10! 0 0 13:10! 12@21,10,1:10.31.00.20'],
  ['SpecW', false, '13:- 0 13:- 0 0 0 13:- 13:- 13:- 13?:- 13:- 0 13:- 13:- 0 13:- 13:- 13:- 0 0 0 0 13?:- 0 13?:- 13:- 0 13~:- 13?:- 13?:- 0 13:- 0 0 0 12@21,10,1:10.31.00.20'],
  ['SpecS', false, '13?:- 0 13:- 0 0 0 13?:- 13?:- 13:- 13?:- 13:- 0 13:- 13:- 0 13?:- 13:- 13?:- 0 0 0 0 13?:- 0 13?:- 13:- 0 13~:- 13?:- 13?:- 0 13:- 0 0 0 12@21,10,1:10.31.00.20'],
  ['Spec', true, '13:10! 13:10! 13:10! 13:30! 0 13:4 13:- 13:- 0 12?@9,4,1:- 12@12,5,1:3 0 12~@9,4,1:10.41.11 12@7,4,2:10.31 13:2 13:30.01.21! 13:- 13:10! 13:30! 0 0 0 13:- 0 12:- 13:1 13:10! 0 0 13:10! 13:10.41! 13:10! 0 0 13:1 0'],
  ['SpecW', true, '13:- 0 13:- 13:10! 0 0 13?:- 13:- 0 13~:10.41.11.30.01<3 13:- 0 13:10.41.11.30.01<3 13:- 13:10! 13:- 13:- 13:- 13:10! 0 0 0 13:- 0 13:30.01.21.41.11.30.01<5 13:- 0 0 0 13?:- 0 13:- 0 0 0 0'],
  ['SpecS', true, '13:- 0 13:10! 13:10! 0 0 13?:- 13?:- 0 13~:10.41.11.30.01<3 13:- 0 13:10.41.11.30.01<3 13:- 13:10! 13:10! 13:- 13:10! 13:10! 0 0 0 13:- 0 13:30.01.21.41.11.30.01<5 13:- 0 0 0 13:10! 0 13:- 0 0 0 0'],
];
for (const [spec, view, row] of LEVELS) {
  test(`Levels ${spec}${view ? ' under a VIEW' : ''}: TLCGet("level") in a property is the level TLC has`, () => {
    row.split(' ').forEach((want, i) => {
      const [, status, named, , counts, , shown] = want.match(/^(\d+)([~?])?(@([\d,]+))?(:(.+))?$/)!;
      const [g, d, q] = (counts ?? (view ? '14,5,0' : '26,10,0')).split(',');
      const cfg = `SPECIFICATION ${spec}\nPROPERTY P${i + 1}\n${view ? 'VIEW V\n' : ''}`;
      const one = check('Levels', cfg);
      assert.equal(one.status, Number(status), `P${i + 1}\n${one.stdout}`);
      assert.match(one.stdout, new RegExp(`^${g} states generated, ${d} distinct states found, ${q} states left on queue\\.$`, 'm'), `P${i + 1}`);
      if (status !== '0' && named !== '?') assert.match(one.stdout, new RegExp(`^Error: (Temporal propert${named ? 'ies were' : `y P${i + 1} was`}|Invariant P${i + 1} is) violated\\.$`, 'm'), `P${i + 1}`);
      const states = [...one.stdout.matchAll(/^State \d+: <.*\n\/\\ x = (\d)\n\/\\ y = (\d)$/gm)].map((m) => m[1] + m[2]);
      if (/^\d+$/.test(shown ?? '-')) assert.equal(states.length, Number(shown), `P${i + 1}`);
      else if (shown && shown !== '-') {
        const end = /^State \d+: Stuttering$/m.test(one.stdout) ? '!' : (one.stdout.match(/^Back to state (\d+): /m)?.[1] ?? '').replace(/^(?=.)/, '<');
        assert.equal(states.join('.') + end, shown, `P${i + 1}`);
      }
      assert.equal(scrub(check('Levels', cfg, ['-workers', '3'], PAR).stdout), scrub(one.stdout), `P${i + 1}`);
      const often = check('Levels', cfg, [], OFTEN);
      assert.equal(often.status, Number(status), `P${i + 1}\n${often.stdout}`);
      assert.equal(scrub(check('Levels', cfg, ['-workers', '3'], { ...PAR, ...OFTEN }).stdout), scrub(often.stdout), `P${i + 1}`);
    });
  });
}

// The same when a step of TLC's graph is a step of a state the search did not keep (Unkept.tla says
// what happens in each). Java TLC 2026.11.06, one worker, each of 35 values of -fp: the exit status,
// the counts and the number of states printed. A check after every few states is left out: it may
// find another counterexample in the part of the graph it has.
const lost = /^Error: TLC threw an unexpected exception\.\nThis was probably caused by an error in the spec or model\.\nSee the User Output or TLC Console for clues to what happened\.\nThe exception was a tlc2\.tool\.EvalException\n: Failed to recover the next state from its fingerprint\.\n$/m;
const UNKEPT: [string, string, number, number, RegExp][] = [
  // (before: 13, with a stuttering state at the end)
  ['Late', 'Q1', 12, 4, /^8 states generated, 6 distinct states found, 0 states left on queue\.$/m],
  // (before: 12, with a state that the one before it does not step to)
  ['Gone', 'Q2', 0, 0, /^6 states generated, 4 distinct states found, 0 states left on queue\.$/m],
  // (P2 alone fails, with exit status 13; after Q2 its graph has lost the state with x = 2)
  ['Gone', 'Q2 P2', 0, 0, /^6 states generated, 4 distinct states found, 0 states left on queue\.$/m],
  // (before: 13, and "Back to state 2" by a step its state cannot take)
  ['Back', 'P3', 1, 3, lost],
  ['Fore', 'P4', 1, 0, lost],
];
for (const [spec, props, status, states, text] of UNKEPT) {
  test(`Unkept ${spec} ${props}: a step of a state that was not kept, TLC's result`, () => {
    const cfg = `SPECIFICATION ${spec}\nPROPERTY ${props}\nCHECK_DEADLOCK FALSE\nVIEW V\n`;
    const one = check('Unkept', cfg);
    assert.equal(one.status, status, one.stdout);
    assert.match(one.stdout, text);
    assert.equal((one.stdout.match(/^State \d+: </gm) ?? []).length, states);
    // TLC ends with the exception; in -tool mode it frames its message for the lost state inside that one
    if (status === 1) {
      assert.ok(one.stdout.endsWith('fingerprint.\n'), one.stdout);
      const tool = check('Unkept', cfg, ['-tool']);
      assert.ok(tool.stdout.endsWith('The exception was a tlc2.tool.EvalException\n: @!@!@STARTMSG 2117:0 @!@!@\nFailed to recover the next state from its fingerprint.\n@!@!@ENDMSG 2117 @!@!@\n@!@!@ENDMSG 1000 @!@!@\n'), tool.stdout);
    }
    // (TLC names no property there: P3 holds on the three states it has printed, which lack the step back)
    if (spec === 'Back') assert.match(one.stdout, /^Error: Temporal properties were violated\.$/m);
    if (spec === 'Late') assert.match(one.stdout, /^Error: Temporal property Q1 was violated\.$/m);
    const kept = cfg + 'CONSTRAINT NoLimit\n';
    for (const other of [check('Unkept', kept), check('Unkept', cfg, ['-workers', '3'], PAR), check('Unkept', kept, ['-workers', '3'], PAR), check('Unkept', cfg, ['-lncheck', 'final'])]) {
      assert.equal(other.status, status, other.stdout);
      assert.equal(scrub(other.stdout), scrub(one.stdout));
    }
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
// it expands, or the output changes. The check on kept states asks for it in 33 states before it has
// TLC's counterexample (32 to find one, and one more on the way to TLC's; TLC, which evaluates every
// predicate in every state, prints 154 lines).
test('Padded Half Says: a predicate with an effect is evaluated when the check asks, as on kept states', () => {
  const cfg = padded('Half', 'Says', '');
  const one = check('Padded', cfg);
  assert.equal(one.status, 13, one.stdout);
  assert.equal((one.stdout.match(/^<<"count", \d>>$/gm) ?? []).length, 33);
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

// Which counterexample is printed: the component TLC completes first, the shortest way to the node it
// was entered by, and TLC's walk through it and back. In these TLC prints the same behaviour whatever
// -fp is (27 values tried, Java TLC 2026.11.06), and that is the one expected: the states as x y f, the
// steps, and the line that closes it. Before, other ones were printed.
const LASSO: [string, string, string, string, string][] = [
  ['S5', 'P4', '', '0 0 <<0, 0>>|0 0 <<0, 1>>', 'Initial predicate|Bump(2)|Back to state 1: <Clear'],
  ['S1', 'P2', 'VIEW W\n', '0 0 <<0, 0>>|1 0 <<0, 0>>|2 0 <<0, 0>>', 'Initial predicate|Inc|Inc|Back to state 1: <Reset'],
  ['S9', 'P5', 'VIEW W\n', '0 0 <<0, 0>>|1 0 <<0, 0>>|2 0 <<0, 0>>', 'Initial predicate|Inc|Inc|Back to state 1: <Reset'],
  ['S4', 'P8', 'VIEW W\n', '0 0 <<0, 0>>|1 0 <<0, 0>>|2 0 <<0, 0>>', 'Initial predicate|Inc|Inc|Back to state 1: <Reset'],
  ['S5', 'P4', 'VIEW V\n', '0 0 <<0, 0>>', 'Initial predicate|State 2: Stuttering'],
  ['S6', 'P6', 'VIEW V\n', '0 0 <<0, 0>>', 'Initial predicate|State 2: Stuttering'],
  // without fairness TLC stutters in the initial state, also when several properties are violated
  // (before: three more states and back to the second, or one more state)
  ['Base', 'P2', '', '0 0 <<0, 0>>', 'Initial predicate|State 2: Stuttering'],
  ['Base', 'P2 P4 P1', '', '0 0 <<0, 0>>', 'Initial predicate|State 2: Stuttering'],
];
for (const [spec, prop, view, states, steps] of LASSO) {
  test(`Lasso ${spec} ${prop}${view ? ' ' + view.trim() : ''}: the counterexample is the one TLC chooses`, () => {
    const cfg = `SPECIFICATION ${spec}\nPROPERTY ${prop}\nCHECK_DEADLOCK FALSE\n${view}`;
    const one = check('Lasso', cfg);
    assert.equal(one.status, 13, one.stdout);
    const got = [...one.stdout.matchAll(/^\/\\ f = (.*)\n\/\\ x = (\d)\n\/\\ y = (\d)$/gm)].map((m) => `${m[2]} ${m[3]} ${m[1]}`);
    assert.equal(got.join('|'), states, one.stdout);
    const lines = [...one.stdout.matchAll(/^State \d+: <([^ >]+(?: predicate)?)|^(Back to state \d+: <\w+)|^(State \d+: Stuttering)$/gm)].map((m) => m[1] ?? m[2] ?? m[3]);
    assert.equal(lines.join('|'), steps, one.stdout);
    // with the states kept, with several workers, and when the check comes only at the end
    assert.equal(scrub(check('Lasso', cfg + 'CONSTRAINT NoLimit\n').stdout), scrub(one.stdout));
    assert.equal(scrub(check('Lasso', cfg, ['-workers', '3'], PAR).stdout), scrub(one.stdout));
    assert.equal(scrub(check('Lasso', cfg, ['-lncheck', 'final']).stdout), scrub(one.stdout));
  });
}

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
