// Simulation mode (-simulate, -generate) of the native binary: output layout, options, reproducibility,
// and above all soundness. Every trace a simulation reports is replayed here against the state graph that
// exhaustive checking writes with -dump: its first state must be an initial state of that graph and
// every step one of its edges, by the action the trace names.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { check as checkWasm } from '../wasm/everystate.mjs';

const bin =path.resolve(import.meta.dirname, '../target/release/everystate' + (process.platform === 'win32' ? '.exe' : ''));
const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-simulate-'));
process.on('exit', () => fs.rmSync(dir, { recursive: true, force: true }));

/** Writes NAME.tla, NAME.cfg and NAME_graph.cfg (the model without the properties to check). */
function spec(name: string, body: string, model: string, props: string) {
  fs.writeFileSync(path.join(dir, name + '.tla'), `---- MODULE ${name} ----\n${body}\n====\n`);
  fs.writeFileSync(path.join(dir, name + '.cfg'), model + '\n' + props + '\n');
  fs.writeFileSync(path.join(dir, name + '_graph.cfg'), model + '\n');
}
function run(args: string[], env: Record<string, string> = {}) {
  const r = spawnSync(bin, args, { cwd: dir, encoding: 'utf8', timeout: 120_000, env: { ...process.env, ...env } });
  return { code: r.status, out: r.stdout + r.stderr };
}
type Result = {
  status: string; name?: string; message?: string; mode?: string; generated: number; distinct: number; queue: number; depth: number;
  traces?: number; seed?: number; aril?: number; loopTo?: number; trace?: { action: string | null; state: Record<string, string> }[];
};
function simulate(name: string, ...flags: string[]): Result & { code: number | null } {
  const r = run(['-json', '-simulate', ...flags, name], { EVERYSTATE_SIM_REPLAY: '1' });
  return { ...JSON.parse(r.out.trim().split('\n').pop()!), code: r.code };
}
const check = (name: string, ...flags: string[]): Result => JSON.parse(run(['-json', ...flags, name]).out.trim().split('\n').pop()!);

const squash = (s: string) => s.replace(/\s+/g, '');
/** The complete state graph of a model, from exhaustive checking: initial states and labelled edges. */
function graph(name: string) {
  const file = path.join(dir, name + '.dot');
  const r = run(['-deadlock', '-config', name + '_graph.cfg', '-dump', 'dot,actionlabels', file, name]);
  assert.equal(r.code, 0, r.out);
  const unesc = (s: string) => squash(s.replace(/\\n/g, '\n').replace(/\\"/g, '"').replace(/\\\\/g, '\\'));
  const label = new Map<string, string>(), inits = new Set<string>(), edges = new Set<string>();
  for (const line of fs.readFileSync(file, 'utf8').split('\n')) {
    let m;
    if ((m = /^(-?\d+) -> (-?\d+) \[label="(.*)",color=/.exec(line))) edges.add(`${m[1]}>${m[2]}>${m[3].replace(/\(.*\)$/, '')}`); // the label is `Action(args)`; a JSON trace names the action alone
    else if ((m = /^(-?\d+) \[label="(.*)"(,style = filled)?\];?$/.exec(line))) {
      label.set(unesc(m[2]), m[1]);
      if (m[3]) inits.add(m[1]);
    }
  }
  return { label, inits, edges };
}
/** Asserts that the trace of a simulation result is a path of the model's state graph. */
function replay(name: string, r: Result) {
  const g = graph(name);
  const vars = Object.keys(r.trace![0].state);
  const id = (state: Record<string, string>) => {
    const text = vars.length === 1 ? `${vars[0]} = ${state[vars[0]]}` : vars.map(v => `/\\ ${v} = ${state[v]}`).join('\n');
    const n = g.label.get(squash(text));
    assert.ok(n !== undefined, `not a reachable state of ${name}: ${text}`);
    return n;
  };
  const ids = r.trace!.map(t => id(t.state));
  assert.ok(g.inits.has(ids[0]), 'the first state of the trace is not an initial state');
  assert.equal(r.trace![0].action, null);
  for (let i = 1; i < ids.length; i++) assert.ok(g.edges.has(`${ids[i - 1]}>${ids[i]}>${r.trace![i].action}`), `step ${i} -> ${i + 1} (${r.trace![i].action}) is not a step of ${name}`);
  if (r.loopTo !== undefined && r.loopTo >= 0) assert.ok([...g.edges].some(e => e.startsWith(`${ids.at(-1)}>${ids[r.loopTo!]}>`)), 'the step back to the loop is not a step of the model');
  return ids;
}

spec('DieHard', `EXTENDS Naturals
VARIABLES big, small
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
TypeOK == small \\in 0..3 /\\ big \\in 0..5
NotSolved == big # 4`, 'SPECIFICATION Spec', 'INVARIANTS TypeOK NotSolved');

spec('Mutex', `EXTENDS Naturals
CONSTANT N
VARIABLES pc, turn
Procs == 1..N
Init == pc = [p \\in Procs |-> "idle"] /\\ turn \\in Procs
Try(p) == pc[p] = "idle" /\\ pc' = [pc EXCEPT ![p] = "waiting"] /\\ turn' = turn
Enter(p) == pc[p] = "waiting" /\\ pc' = [pc EXCEPT ![p] = "critical"] /\\ turn' = turn
Exit(p) == pc[p] = "critical" /\\ pc' = [pc EXCEPT ![p] = "idle"] /\\ turn' = (turn % N) + 1
Next == \\E p \\in Procs : Try(p) \\/ Enter(p) \\/ Exit(p)
Spec == Init /\\ [][Next]_<<pc, turn>>
Mutex == \\A p, q \\in Procs : p # q => ~(pc[p] = "critical" /\\ pc[q] = "critical")`, 'SPECIFICATION Spec\nCONSTANT N = 3', 'INVARIANT Mutex');

spec('Stuck', `EXTENDS Naturals
VARIABLES x, y
Init == x \\in {0, 1} /\\ y = 0
Up == x < 3 /\\ x' = x + 1 /\\ y' = y
Side == y < 2 /\\ y' = y + 1 /\\ x' = x
Next == Up \\/ Side`, 'INIT Init\nNEXT Next', '');

spec('Mono', `EXTENDS Naturals
VARIABLE n
Init == n = 0
Step == n' = (n + 1) % 4
Idle == n' = n
Next == Step \\/ Idle
Spec == Init /\\ [][Next]_n
Mono == [][n' >= n]_n`, 'SPECIFICATION Spec', 'PROPERTY Mono');

spec('Live', `EXTENDS Naturals
VARIABLES n, m
Init == n = 0 /\\ m \\in {0, 1}
Inc == n' = (n + 1) % 3 /\\ m' = m
Flip == n = 2 /\\ m' = 1 - m /\\ n' = n
Next == Inc \\/ Flip
Spec == Init /\\ [][Next]_<<n, m>> /\\ WF_<<n, m>>(Next)
Stable == <>[](m = 1)
Returns == []<>(n = 2)`, 'SPECIFICATION Spec', 'PROPERTY Stable');
fs.writeFileSync(path.join(dir, 'LiveOk.cfg'), 'SPECIFICATION Spec\nPROPERTY Returns\n');

spec('LevelRing', `EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 4
Spec == Init /\\ [][Next]_x /\\ WF_x(Next)
Late == <>[](TLCGet("level") > 3)`, 'SPECIFICATION Spec', 'PROPERTY Late');

spec('Bounded', `EXTENDS Naturals
VARIABLE n
Init == n = 0
Next == n' = n + 1
Small == n < 5
Low == n < 5`, 'INIT Init\nNEXT Next\nCONSTRAINT Small', '');

const SEEDS = [1, 2, 3, 4, 5, 6, 7, 8];

test('an invariant violation is found, and its trace is a behaviour of the model', () => {
  for (const seed of SEEDS) {
    const r = simulate('DieHard', 'num=2000', '-seed', String(seed));
    assert.equal(r.status, 'invariant', `seed ${seed}`);
    assert.equal(r.name, 'NotSolved');
    assert.equal(r.code, 12);
    assert.equal(r.trace!.at(-1)!.state.big, '4');
    replay('DieHard', r);
  }
  assert.equal(check('DieHard').status, 'invariant');
});

test('a model that passes exhaustively passes every simulation', () => {
  assert.equal(check('Mutex').status, 'invariant'); // three processes can all enter
  fs.writeFileSync(path.join(dir, 'Mutex1.cfg'), 'SPECIFICATION Spec\nCONSTANT N = 1\nINVARIANT Mutex\n');
  assert.equal(check('Mutex', '-config', 'Mutex1.cfg').status, 'ok');
  assert.equal(check('Live', '-config', 'LiveOk.cfg').status, 'ok');
  for (const seed of SEEDS) {
    const a = simulate('Mutex', 'num=300', '-seed', String(seed), '-config', 'Mutex1.cfg');
    assert.deepEqual([a.status, a.traces, a.code], ['ok', 300, 0]);
    const b = simulate('Live', 'num=300', '-seed', String(seed), '-config', 'LiveOk.cfg');
    assert.deepEqual([b.status, b.traces, b.code], ['ok', 300, 0]);
    const c = simulate('Mutex', 'num=300', '-seed', String(seed));
    assert.equal(c.status, 'invariant');
    replay('Mutex', c);
  }
});

test('deadlock: reported with a real trace, not reported with -deadlock, and not caused by a CONSTRAINT', () => {
  for (const seed of SEEDS) {
    const r = simulate('Stuck', 'num=50', '-seed', String(seed));
    assert.equal(r.status, 'deadlock');
    assert.equal(r.code, 11);
    const last = r.trace!.at(-1)!.state;
    assert.deepEqual([last.x, last.y], ['3', '2']);
    replay('Stuck', r);
    const off = simulate('Stuck', 'num=50', '-seed', String(seed), '-deadlock');
    assert.deepEqual([off.status, off.traces], ['ok', 50]);
    // every behaviour of Bounded runs into the constraint; the state there has a successor
    const b = simulate('Bounded', 'num=50', '-seed', String(seed));
    assert.deepEqual([b.status, b.traces, b.depth], ['ok', 50, 5]);
  }
  // an invariant is still checked on the state that the constraint excludes, as in TLC
  fs.writeFileSync(path.join(dir, 'BoundedInv.cfg'), 'INIT Init\nNEXT Next\nCONSTRAINT Small\nINVARIANT Low\n');
  const v = simulate('Bounded', 'num=5', '-seed', '1', '-config', 'BoundedInv.cfg');
  assert.deepEqual([v.status, v.name, v.trace!.at(-1)!.state.n], ['invariant', 'Low', '5']);
});

test('an action property is checked on every step; stuttering steps are left out of the trace', () => {
  for (const seed of SEEDS) {
    const r = simulate('Mono', 'num=200', '-seed', String(seed));
    assert.equal(r.status, 'action-property');
    assert.equal(r.name, 'Mono');
    assert.equal(r.code, 13);
    assert.deepEqual(r.trace!.map(t => t.state.n), ['0', '1', '2', '3', '0']);
    assert.deepEqual(r.trace!.map(t => t.action), [null, 'Step', 'Step', 'Step', 'Step']);
    replay('Mono', r);
  }
});

test('temporal properties are checked on each behaviour; a counterexample is a real lasso', () => {
  for (const seed of SEEDS) {
    const r = simulate('Live', 'num=200', '-seed', String(seed));
    assert.equal(r.status, 'liveness');
    assert.equal(r.code, 13);
    assert.ok(r.loopTo !== undefined && r.loopTo >= 0);
    replay('Live', r);
    // the loop never reaches m = 1 for good: some state of it has m = 0
    assert.ok(r.trace!.slice(r.loopTo).some(t => t.state.m === '0'));
  }
  assert.equal(check('Live').status, 'liveness');
});

// A property that reads TLCGet("level"): in a model-checking run it is checked on the graph TLC builds
// (liveness.test.ts, Levels), which simulation does not have. There it is read as before; this one
// is violated in Java TLC 2026.11.06 too (-simulate num=3 -depth 10), others are not TLC's.
test('TLCGet("level") in a temporal property of a simulated behaviour is read as before', () => {
  const r = simulate('LevelRing', 'num=3', '-depth', '10', '-seed', '1');
  assert.equal(r.status, 'liveness');
  assert.equal(r.code, 13);
});

test('the same seed repeats the run; another seed or aril gives another one', () => {
  const a = simulate('DieHard', 'num=2000', '-seed', '42');
  const b = simulate('DieHard', 'num=2000', '-seed', '42');
  assert.deepEqual(a, b);
  assert.equal(a.seed, 42);
  assert.equal(a.aril, 0);
  const runs = [simulate('DieHard', 'num=2000', '-seed', '43'), simulate('DieHard', 'num=2000', '-seed', '42', '-aril', '1'), simulate('DieHard', 'num=2000', '-seed', '44')];
  assert.ok(runs.some(r => JSON.stringify(r.trace) !== JSON.stringify(a.trace)));
  const c = simulate('DieHard', 'num=2000', '-seed', '42', '-aril', '1');
  assert.deepEqual(c, runs[1]);
  // without -seed one is chosen and reported; using it repeats the run
  const free = simulate('DieHard', 'num=2000');
  assert.ok(Number.isSafeInteger(free.seed));
  assert.deepEqual(simulate('DieHard', 'num=2000', '-seed', String(free.seed)), free);
});

test('the JSON result: fields of a simulation, and a bounded default', () => {
  const r = simulate('Bounded', 'num=7', '-depth', '3', '-seed', '9');
  assert.deepEqual(r, { status: 'ok', mode: 'simulate', generated: 1 + 7 * 3, distinct: -1, queue: -1, depth: 4, traces: 7, seed: 9, aril: 0, code: 0 });
  // -json without num= stops after 1000 behaviours instead of running forever
  const d = simulate('Bounded', '-seed', '9');
  assert.deepEqual([d.status, d.traces, d.depth], ['ok', 1000, 5]);
  // exhaustive results are unchanged
  assert.deepEqual(check('Bounded'), { status: 'ok', generated: 6, distinct: 5, queue: 0, depth: 5 });
});

test('text output follows TLC: banner, initial states, trace, statistics, exit status', () => {
  const r = run(['-simulate', 'num=50', '-depth', '10', '-seed', '1', 'Mono']);
  assert.equal(r.code, 13);
  const lines = r.out.split('\n').filter(l => !/^(Parsing file|Semantic processing)/.test(l)).map(l => l.replace(/\d{4}-\d\d-\d\d \d\d:\d\d:\d\d/, 'TS').replace(/in \d+s at/, 'in 00s at'));
  assert.match(lines[1], /^Running Random Simulation with seed 1 with 1 worker on 1 cores with 0MB heap and 0MB offheap memory \(everystate .*\)\.$/);
  assert.deepEqual(lines.slice(2, 8), [
    'Starting... (TS)',
    'Computed 1 initial states...',
    'Finished computing initial states: 1 distinct state generated at TS.',
    'Error: Action property Mono is violated.',
    'Error: The behavior up to this point is:',
    'State 1: <Init line 4, col 9 to line 4, col 13 of module Mono>',
  ]);
  const tail = lines.slice(lines.indexOf('State 5: <Step line 5, col 9 to line 5, col 24 of module Mono>'));
  assert.equal(tail[1], 'n = 0');
  assert.match(tail[3], /^The number of states generated: \d+$/);
  assert.equal(tail[4], 'Simulation using seed 1 and aril 0');
  assert.match(tail[5], /^Progress: \d+ states checked, \d+ traces generated \(trace length: mean=\d+, var\(x\)=\d+, sd=\d+\)$/);
  assert.equal(tail[6], 'Finished in 00s at (TS)');

  const ok = run(['-simulate', 'num=20', '-depth', '4', '-seed', '1', 'Bounded']);
  assert.equal(ok.code, 0);
  assert.match(ok.out, /\nProgress: 81 states checked, 20 traces generated \(trace length: mean=4, var\(x\)=0, sd=0\)\nThe number of states generated: 81\nSimulation using seed 1 and aril 0\nFinished in/);

  const tool = run(['-tool', '-simulate', 'num=20', '-depth', '4', '-seed', '1', 'Bounded']).out;
  assert.match(tool, /@!@!@STARTMSG 2188:0 @!@!@\nRunning Random Simulation with seed 1 /);
  assert.match(tool, /@!@!@STARTMSG 2269:0 @!@!@\nComputed 1 initial states\.\.\.\n@!@!@ENDMSG 2269 @!@!@/);
  assert.match(tool, /@!@!@STARTMSG 2209:0 @!@!@\nProgress\(20\) at [-\d: ]+: 81 states generated, -1 distinct states found, -1 states left on queue\.\n@!@!@ENDMSG 2209 @!@!@/);
  assert.match(tool, /@!@!@STARTMSG 2210:0 @!@!@\nThe number of states generated: 81\nSimulation using seed 1 and aril 0\n@!@!@ENDMSG 2210 @!@!@/);
});

test('options: the java stand-in, file=, and the errors TLC gives for bad values', () => {
  const j = run(['java', '-cp', 'tla2tools.jar', 'tlc2.TLC', '-simulate', 'num=30', '-depth', '5', '-seed', '3', '-deadlock', 'Stuck']);
  assert.equal(j.code, 0);
  assert.match(j.out, /Running Random Simulation with seed 3 /);
  assert.match(j.out, /Progress: \d+ states checked, 30 traces generated/);

  const prefix = path.join(dir, 'traces', 't');
  assert.equal(run(['-simulate', `num=2,file=${prefix}`, '-depth', '2', '-seed', '1', 'Bounded']).code, 0);
  assert.equal(
    fs.readFileSync(prefix + '_0_1', 'utf8'),
    `---------------- MODULE ${prefix}_0_1 -----------------\n` +
      '\\* <Init line 4, col 9 to line 4, col 13 of module Bounded>\nSTATE_1 == \nn = 0\n\n\n' +
      '\\* <Next line 5, col 9 to line 5, col 18 of module Bounded>\nSTATE_2 == \nn = 1\n\n\n' +
      '\\* <Next line 5, col 9 to line 5, col 18 of module Bounded>\nSTATE_3 == \nn = 2\n\n\n' +
      '=================================================\n',
  );
  const bad = (args: string[], message: RegExp) => {
    const r = run([...args, 'Bounded']);
    assert.equal(r.code, 1);
    assert.match(r.out, message);
  };
  bad(['-simulate', '-depth', 'x'], /^Error: An integer for trace length required\. But encountered x\n/);
  bad(['-simulate', '-seed', '1.5'], /^Error: An integer for seed required\. But encountered 1\.5\n/);
  bad(['-simulate', '-aril'], /^Error: An integer for aril required\. But encountered Bounded\n/);
  bad(['-simulate', 'file=x'], /^Error: You need to specify a 'num' argument when using the 'file' argument/);
  bad(['-generate', '-depth', 'x'], /^Error: An integer for trace length required\. But encountered x\n/);
  bad(['-generate', 'file=x'], /^Error: You need to specify a 'num' argument when using the 'file' argument/);
});

// Issue 54: -generate, TLC's generator. A step makes one successor of the chosen action by random choices
// (disjuncts, \E, x' \in S, x' \subseteq S) instead of all of them, and stops at the first one inside the
// constraints. Every count, message and exit status below is real TLC's for the same files and options.
spec('Gen', `EXTENDS Naturals, TLC
VARIABLES x, n
ASSUME TLCGet("config").mode = "generate" /\\ TLCGet("revision").timestamp >= 1663720820
Init == x = 0 /\\ n = 0
In == x' \\in 1..10 /\\ n' = n + 1
Ex == (\\E v, w \\in 1..3 : x' = v + w) /\\ n' = n + 1
Or == (x' = 1 \\/ x' = 2 \\/ x' = 3) /\\ n' = n + 1
Sub == x' \\subseteq {1, 2} /\\ n' = n + 1
Case == n' = n + 1 /\\ CASE n < 3 -> x' = 1 [] OTHER -> x' = 2
CaseLast == n' = n + 1 /\\ x' = 1 /\\ CASE n < 3 -> TRUE [] OTHER -> TRUE
None == n < 1
Not5 == x # 5`, 'INIT Init\nNEXT In', 'INVARIANT Not5');
for (const a of ['In', 'Ex', 'Or', 'Sub', 'Case', 'CaseLast']) {
  fs.writeFileSync(path.join(dir, `Gen_${a}.cfg`), `INIT Init\nNEXT ${a}\n`);
  fs.writeFileSync(path.join(dir, `Gen_${a}_None.cfg`), `INIT Init\nNEXT ${a}\nCONSTRAINT None\n`);
}
function generate(name: string, ...flags: string[]): Result & { code: number | null } {
  const r = run(['-json', '-generate', ...flags, name], { EVERYSTATE_SIM_REPLAY: '1' });
  return { ...JSON.parse(r.out.trim().split('\n').pop()!), code: r.code };
}

test('-generate: one successor a step, and the states TLC counts when the constraints refuse them', () => {
  const count = (cfg: string) => {
    const r = generate('Gen', 'num=3', '-depth', '20', '-seed', '7', '-deadlock', '-config', cfg + '.cfg');
    assert.deepEqual([r.status, r.mode, r.traces], ['ok', 'generate', 3], cfg);
    return r.generated;
  };
  // a state a step: the initial state and 3 behaviours of 20 steps
  for (const a of ['In', 'Ex', 'Or', 'CaseLast']) assert.equal(count('Gen_' + a), 61, a);
  // No successor is inside the constraint, so every choice is tried, once: 9 bindings of \E, 3 disjuncts.
  assert.equal(count('Gen_Ex_None'), 1 + 3 * 9);
  assert.equal(count('Gen_Or_None'), 1 + 3 * 3);
  // TLC goes through the set of x' \in S and x' \subseteq S a second time, in order, when the random
  // pass gave nothing: 2 * 10 elements and 2 * 4 subsets a behaviour
  assert.equal(count('Gen_In_None'), 1 + 3 * 20);
  assert.equal(count('Gen_Sub_None'), 1 + 3 * 8);
  // the specification asks for the generator, as the statistics specifications do: not for -simulate
  assert.equal(simulate('Gen', 'num=3', '-depth', '20', '-seed', '7', '-config', 'Gen_In.cfg').status, 'assumption');
});

test('-generate: invariants are checked on the states made; the same seed repeats the run', () => {
  for (const seed of SEEDS) {
    const r = generate('Gen', 'num=200', '-depth', '20', '-seed', String(seed));
    assert.deepEqual([r.status, r.name, r.code, r.trace!.at(-1)!.state.x], ['invariant', 'Not5', 12, '5']);
    assert.deepEqual(generate('Gen', 'num=200', '-depth', '20', '-seed', String(seed)), r);
    // the violation DieHard has is found too, and the trace is a behaviour of the model
    const d = generate('DieHard', 'num=5000', '-seed', String(seed));
    assert.deepEqual([d.status, d.name], ['invariant', 'NotSolved']);
    replay('DieHard', d);
  }
  assert.notDeepEqual(generate('Gen', 'num=200', '-depth', '20', '-seed', '1').trace, generate('Gen', 'num=200', '-depth', '20', '-seed', '2').trace);
});

test('-generate: text output and exit status follow TLC, also for the CASE its generator does not have', () => {
  const text = (cfg: string) => {
    const r = run(['-generate', 'num=3', '-depth', '20', '-seed', '7', '-deadlock', '-config', cfg, 'Gen']);
    return { code: r.code, out: r.out.slice(r.out.indexOf('Finished computing initial states')).replace(/\d{4}-\d\d-\d\d \d\d:\d\d:\d\d/g, 'TS').replace(/in \d+\w+ at/, 'in 00s at') };
  };
  assert.deepEqual(text('Gen_In.cfg'), {
    code: 0,
    out: 'Finished computing initial states: 1 distinct state generated at TS.\n' +
      'Progress: 61 states checked, 3 traces generated (trace length: mean=20, var(x)=0, sd=0)\n' +
      'The number of states generated: 61\nSimulation using seed 7 and aril 0\nFinished in 00s at (TS)\n',
  });
  assert.deepEqual(text('Gen_Case.cfg'), {
    code: 255,
    out: 'Finished computing initial states: 1 distinct state generated at TS.\n' +
      'Error: TLC threw an unexpected exception.\nThis was probably caused by an error in the spec or model.\n' +
      'See the User Output or TLC Console for clues to what happened.\nThe exception was a java.lang.UnsupportedOperationException\n' +
      ': Probabilistic evaluation of next-state relation not implemented for CASE yet.\n' +
      'Error: The behavior up to this point is:\nState 1: <Init line 5, col 9 to line 5, col 22 of module Gen>\n/\\ n = 0\n/\\ x = 0\n\n' +
      'The number of states generated: 1\nSimulation using seed 7 and aril 0\n' +
      'Progress: 1 states checked, 1 traces generated (trace length: mean=0, var(x)=0, sd=0)\nFinished in 00s at (TS)\n',
  });
  // the banner is the one of -simulate
  assert.match(run(['-generate', 'num=3', '-seed', '7', '-config', 'Gen_In.cfg', 'Gen']).out, /\nRunning Random Simulation with seed 7 with 1 worker /);
});

// The set of a \E is evaluated once a step, as TLC evaluates it (what it prints is printed once: real TLC
// prints these six lines for two behaviours of three steps), and a large one is not gone through to
// take one binding from it.
test('-generate: the sets of \\E are evaluated once, and not enumerated to choose from them', () => {
  spec('GenOnce', `EXTENDS Naturals, TLC
VARIABLES x, n
Init == x = 0 /\\ n = 0
Next == (\\E v, w \\in (IF PrintT(<<"set", n>>) THEN 1..3 ELSE {}), u \\in 1..3000000 : x' = v + w + u) /\\ n' = n + 1
Big == x' \\in 1..3000000 /\\ n' = n + 1`, 'INIT Init\nNEXT Next', '');
  const r = run(['-generate', 'num=2', '-depth', '3', '-seed', '5', 'GenOnce']);
  assert.equal(r.code, 0, r.out);
  assert.deepEqual(r.out.split('\n').filter(l => l.startsWith('<<"set"')), [0, 1, 2, 0, 1, 2].map(n => `<<"set", ${n}>>`));
  assert.match(r.out, /\nThe number of states generated: 7\n/);
  fs.writeFileSync(path.join(dir, 'GenOnce_Big.cfg'), 'INIT Init\nNEXT Big\n');
  const t0 = Date.now();
  for (const cfg of ['GenOnce.cfg', 'GenOnce_Big.cfg']) assert.equal(generate('GenOnce', 'num=20', '-depth', '50', '-seed', '5', '-config', cfg).generated, 1001);
  assert.ok(Date.now() - t0 < 20_000, `${Date.now() - t0} ms`);
});

// The random orders are TLC's (a linear congruential generator over the elements of a set, a prime stride
// over disjuncts), because statistics over generated behaviours depend on them. With TLC's order of 0..4,
// a step from x = 0 goes to 2 or 4 eight times in fifteen and to 1 or 3 seven times (real TLC on these files:
// 4812, 5574, 4767, 5434 and 4832, 5498, 4667, 5543); an infix a \/ b \/ c is (a \/ b) \/ c, so c is
// chosen half of the time (TLC: 1463, 1519, 3018 and 1537, 1510, 2953), a list a third (2015, 2012, 1973).
test('-generate: the random choices have the distribution TLC gives them', () => {
  const body = (next: string) => `EXTENDS Naturals, TLC\nVARIABLE x\nASSUME \\A i \\in 1..4 : TLCSet(i, 0)\nInit == x = 0\nNext == ${next}\nCount == x = 0 => TLCSet(x', TLCGet(x') + 1)\nPost == PrintT(<<"counts", TLCGet(1), TLCGet(2), TLCGet(3), TLCGet(4)>>)`;
  const model = 'INIT Init\nNEXT Next\nACTION_CONSTRAINT Count\nPOSTCONDITION Post';
  const counts = (name: string, ...flags: string[]) => /<<"counts", (\d+), (\d+), (\d+), (\d+)>>/.exec(run(['-generate', ...flags, '-seed', '1', name]).out)!.slice(1).map(Number);
  spec('GenOrder', body("x' \\in 0..4 /\\ x' # x"), model, '');
  const [c1, c2, c3, c4] = counts('GenOrder', 'num=1000', '-depth', '100');
  const ratio = (c2 + c4) / (c1 + c3);
  assert.ok(ratio > 1.08 && ratio < 1.21, `${[c1, c2, c3, c4]}`);
  spec('GenInfix', body("(x' = 1 \\/ x' = 2 \\/ x' = 3) /\\ TRUE"), model, '');
  const infix = counts('GenInfix', 'num=6000', '-depth', '1');
  assert.ok(infix[0] > 1380 && infix[0] < 1620 && infix[1] > 1380 && infix[1] < 1620 && infix[2] > 2880 && infix[2] < 3120, `${infix}`);
  spec('GenList', body("/\\ \\/ x' = 1\n           \\/ x' = 2\n           \\/ x' = 3\n        /\\ TRUE"), model, '');
  const list = counts('GenList', 'num=6000', '-depth', '1');
  assert.ok(list.slice(0, 3).every(c => c > 1880 && c < 2120), `${list}`);
});

// A set of functions, a set of records, a product and a set of subsets give the element at an index
// without being built, as TLC's do (SetOfFcnsOrRcdsValue.SubsetEnumerator). Real TLC makes the 61 states of
// GenLarge in 2 s; before, the 134 million functions were "too large" and a step over 16.7 million took 2 s.
test('-generate: an element of a large set of functions, records, tuples or subsets is drawn without building the set', () => {
  spec('GenLarge', `EXTENDS Naturals
VARIABLES f, r, t, s, n
Init == f = <<>> /\\ r = <<>> /\\ t = <<>> /\\ s = {} /\\ n = 0
Next == /\\ f' \\in [1..9 -> 1..8]
        /\\ r' \\in [a: 1..100, b: SUBSET (1..10), c: (1..20) \\X (1..20)]
        /\\ \\E x \\in (1..300) \\X (1..300) \\X (1..300) : t' = x
        /\\ s' \\in SUBSET (1..18)
        /\\ n' = n + 1`, 'INIT Init\nNEXT Next', '');
  const t0 = Date.now();
  const r = generate('GenLarge', 'num=3', '-depth', '20', '-seed', '7', '-deadlock');
  assert.deepEqual([r.status, r.generated, r.traces], ['ok', 61, 3]);
  assert.ok(Date.now() - t0 < 20_000, `${Date.now() - t0} ms`);
  // The element an index stands for is the one at that place in the set as it is built: this is the
  // behaviour of seed 7 from before the change, when the sets were built.
  spec('GenAt', `EXTENDS Naturals
VARIABLES f, g, r, t, s, n
Init == f = <<>> /\\ g = <<>> /\\ r = <<>> /\\ t = <<>> /\\ s = {} /\\ n = 0
Next == /\\ f' \\in [{"p", "q", "r"} -> 0..4]
        /\\ g' \\in [2..3 -> [1..2 -> BOOLEAN]]
        /\\ r' \\in [a: 1..5, b: SUBSET (1..3), c: {"x", "y"} \\X (1..4)]
        /\\ \\E x \\in (1..6) \\X {"a", "b"} \\X (n..n + 3), <<u, v>> \\in (1..3) \\X [1..2 -> 1..3] : t' = <<x, u, v>>
        /\\ s' \\subseteq (n..n + 6)
        /\\ n' = n + 1
Small == n < 3`, 'INIT Init\nNEXT Next', 'INVARIANT Small');
  // (not through `generate`: its replay of the behaviour takes every successor of a state)
  const at: Result = JSON.parse(run(['-json', '-generate', 'num=5', '-depth', '20', '-seed', '7', 'GenAt']).out.trim().split('\n').pop()!);
  assert.deepEqual([at.status, at.name], ['invariant', 'Small']);
  assert.deepEqual(at.trace!.slice(1).map(s => s.state), [
    { f: '[r |-> 4, p |-> 1, q |-> 1]', g: '(2 :> <<FALSE, FALSE>> @@ 3 :> <<TRUE, FALSE>>)', n: '1', r: '[a |-> 3, b |-> {1}, c |-> <<"x", 3>>]', s: '{0, 1, 4}', t: '<<<<4, "b", 0>>, 2, <<1, 1>>>>' },
    { f: '[r |-> 4, p |-> 3, q |-> 1]', g: '(2 :> <<FALSE, TRUE>> @@ 3 :> <<FALSE, TRUE>>)', n: '2', r: '[a |-> 1, b |-> {2, 3}, c |-> <<"y", 2>>]', s: '{3, 4, 5, 7}', t: '<<<<6, "a", 4>>, 3, <<2, 3>>>>' },
    { f: '[r |-> 2, p |-> 0, q |-> 2]', g: '(2 :> <<TRUE, TRUE>> @@ 3 :> <<FALSE, TRUE>>)', n: '3', r: '[a |-> 3, b |-> {3}, c |-> <<"y", 2>>]', s: '{2, 5, 6}', t: '<<<<2, "a", 4>>, 1, <<1, 1>>>>' },
  ]);
  // And it is the element TLC takes for the index. Where most elements are refused, the one that comes
  // out depends on it: of 6000 steps, each to one of six functions, six records and six tuples, real
  // TLC makes these two functions 1862, 1859 and 1854 times, the records 1760, 1732 and 1829 times and
  // the tuples 2134, 2120 and 2177 times (seeds 1, 2, 3); a third of the steps would be 2000. (With the
  // first component changing fastest the counts are near 2100, 1590 and 1990.)
  spec('GenDraw', `EXTENDS Naturals, TLC
VARIABLES f, r, t
ASSUME \\A i \\in 1..3 : TLCSet(i, 0)
Init == f = <<1, 2, 1>> /\\ r = [a |-> 1, b |-> 1, c |-> 2] /\\ t = <<2, 1, 1>>
Next == /\\ f' \\in [1..3 -> 1..3] /\\ f'[1] < f'[2] /\\ f'[3] # 1
        /\\ r' \\in [a: 1..2, b: 1..5, c: 1..3] /\\ r'.a + r'.b + r'.c \\in {4, 9}
        /\\ t' \\in (1..4) \\X (1..2) \\X (1..3) /\\ t'[1] = t'[3] + 1
Count == /\\ f' \\in {<<1, 2, 2>>, <<1, 2, 3>>} => TLCSet(1, TLCGet(1) + 1)
         /\\ r' \\in {[a |-> 1, b |-> 2, c |-> 1], [a |-> 2, b |-> 4, c |-> 3]} => TLCSet(2, TLCGet(2) + 1)
         /\\ t' \\in {<<2, 1, 1>>, <<4, 2, 3>>} => TLCSet(3, TLCGet(3) + 1)
Post == PrintT(<<"counts", TLCGet(1), TLCGet(2), TLCGet(3)>>)`, 'INIT Init\nNEXT Next\nACTION_CONSTRAINT Count\nPOSTCONDITION Post', '');
  const out = run(['-generate', 'num=60', '-depth', '100', '-seed', '1', '-deadlock', 'GenDraw']).out;
  const [cf, cr, ct] = /<<"counts", (\d+), (\d+), (\d+)>>/.exec(out)!.slice(1).map(Number);
  assert.ok(cf > 1730 && cf < 1990 && cr > 1610 && cr < 1870 && ct > 2020 && ct < 2280, `${[cf, cr, ct]}`);
  // When no element gives a successor TLC goes through the set a second time, in order, and counts
  // both passes: 9 functions, 6 records, 4 tuples and 8 subsets, in 3 behaviours.
  spec('GenNone', `EXTENDS Naturals
VARIABLES x, n
Init == x = 0 /\\ n = 0
Fn == x' \\in [1..2 -> 1..3] /\\ n' = n + 1
Rec == x' \\in [a: 1..2, b: 1..3] /\\ n' = n + 1
Tup == x' \\in (1..2) \\X (1..2) /\\ n' = n + 1
Sub == x' \\in SUBSET (1..3) /\\ n' = n + 1
None == n < 1`, 'INIT Init\nNEXT Fn', '');
  for (const [a, size] of [['Fn', 9], ['Rec', 6], ['Tup', 4], ['Sub', 8]] as const) {
    fs.writeFileSync(path.join(dir, `GenNone_${a}.cfg`), `INIT Init\nNEXT ${a}\nCONSTRAINT None\n`);
    const none = generate('GenNone', 'num=3', '-depth', '20', '-seed', '7', '-deadlock', '-config', `GenNone_${a}.cfg`);
    assert.deepEqual([none.status, none.generated], ['ok', 1 + 3 * 2 * size], a);
  }
});

test('the WebAssembly build makes the same random choices as the native binary', () => {
  const modules = { DieHard: fs.readFileSync(path.join(dir, 'DieHard.tla'), 'utf8') };
  const config = fs.readFileSync(path.join(dir, 'DieHard.cfg'), 'utf8');
  for (const seed of [1, 7, 123456789]) {
    const native = simulate('DieHard', 'num=5000', '-depth', '40', '-seed', String(seed));
    const wasm = checkWasm({ root: 'DieHard', modules, config, simulate: { traces: 5000, depth: 40, seed } }).result;
    assert.deepEqual([wasm.status, wasm.traces, wasm.generated, wasm.depth], [native.status, native.traces, native.generated, native.depth]);
    assert.deepEqual(wasm.trace!.map(t => t.action?.name ?? null), native.trace!.map(t => t.action));
  }
});

// Issue 61: TLCDefer(expr) evaluates nothing itself. The simulator runs the expression last deferred for
// the successor it chooses, once per step; breadth-first search runs none (TLC's results for these specs).
test('TLCDefer runs for the chosen successor only, and never in breadth-first search', () => {
  const body = (next: string, extra = '') => `EXTENDS Naturals, Sequences, TLC, TLCExt\nVARIABLE x\nASSUME TLCSet(1, 0) /\\ TLCSet(2, <<>>)\nInit == x = 0\nNext == ${next}\n${extra}\nPost == PrintT(<<"deferred", TLCGet(1), TLCGet(2)>>)`;
  const model = 'INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE';
  const deferred = (name: string, ...flags: string[]) => /<<"deferred", (\d+), (<<.*>>)>>/.exec(run([...flags, name]).out)!.slice(1);
  const sim = ['-simulate', 'num=1', '-depth', '4', '-seed', '1'];
  // five successors a step, of which one is chosen: one count a step (0.4.4 counted all twenty)
  spec('DeferAction', body("x' \\in 1..5 /\\ TLCDefer(TLCSet(1, TLCGet(1) + 1))"), model, 'POSTCONDITION Post');
  assert.deepEqual(deferred('DeferAction', ...sim), ['4', '<<>>']);
  // deferred by a state constraint: once per chosen state, at the level of that state
  spec('DeferConstraint', body("x' \\in 1..5", 'Con == TLCDefer(TLCSet(2, Append(TLCGet(2), <<x, TLCGet("level")>>)))'), model, 'CONSTRAINT Con\nPOSTCONDITION Post');
  assert.match(deferred('DeferConstraint', ...sim)[1], /^<<<<\d, 2>>, <<\d, 3>>, <<\d, 4>>, <<\d, 5>>>>$/);
  // breadth-first search: nothing runs, also when TLCDefer comes before the next state is known
  spec('DeferBfs', body("TLCDefer(TLCSet(2, Append(TLCGet(2), x'))) /\\ x' \\in 1..5"), model, 'POSTCONDITION Post');
  assert.deepEqual(deferred('DeferBfs'), ['0', '<<>>']);
  assert.deepEqual([check('DeferBfs').generated, check('DeferBfs').distinct], [31, 6]);
});

// What TLC's simulator does when an evaluation fails while it generates a behaviour (the outputs are
// TLC's): the error of a module's operator is reported as a tlc2.tool.EvalException, with the statistics;
// any other as a java.lang.RuntimeException, without them; and the POSTCONDITIONs are evaluated after
// either, with the behaviour as CounterExample.
test('an evaluation error in a behaviour: the exception TLC names, and the postconditions after it', () => {
  const HEAD = 'EXTENDS Naturals, Sequences, TLC, TLCExt\nVARIABLE x\nInit == x = 0\nPost == PrintT(<<"post", Len(ToTrace(CounterExample)), TLCGet("stats").generated>>)\n';
  const MODEL = 'INIT Init\nNEXT Next\nPOSTCONDITION ';
  const WRAP = 'Error: TLC threw an unexpected exception.\nThis was probably caused by an error in the spec or model.\nSee the User Output or TLC Console for clues to what happened.\nThe exception was a ';
  const STATS = 'The number of states generated: 4\nSimulation using seed 1 and aril 0\n';
  const END = 'Progress: 4 states checked, 1 traces generated (trace length: mean=0, var(x)=0, sd=0)\nFinished in';
  spec('FailModule', HEAD + "Next == x' = IF x < 3 THEN x + 1 ELSE Head(<<>>)", MODEL + 'Post', '');
  spec('FailAssert', HEAD + "Next == x' = x + 1 /\\ Assert(x < 3, \"boom\")", MODEL + 'Post', '');
  spec('FailDiv', HEAD + "Next == x' = IF x < 3 THEN x + 1 ELSE 1 \\div 0\nNo == Post /\\ FALSE", MODEL + 'No', '');
  spec('FailConstraint', HEAD + "Next == x' = x + 1\nC == x < 3 \\/ Head(<<>>) = 1", MODEL + 'Post\nCONSTRAINT C', '');
  spec('FailChoose', HEAD + "Next == x' = IF x < 3 THEN x + 1 ELSE CHOOSE i \\in {} : TRUE", MODEL + 'Post', '');
  for (const [name, error, states, tail] of [
    ['FailModule', 'tlc2.tool.EvalException\n: Attempted to apply Head to the empty sequence.\n', 4, STATS + '<<"post", 4, 4>>\n' + END],
    ['FailAssert', 'tlc2.tool.EvalException\n: The first argument of Assert evaluated to FALSE; the second argument was:\n"boom"\n', 4, STATS + '<<"post", 4, 4>>\n' + END],
    ['FailDiv', 'tlc2.tool.EvalException\n: The second argument of \\div is 0.\n', 4,
      STATS + '<<"post", 4, 4>>\nError: Postcondition No at line 7, col 7 to line 7, col 19 of module FailDiv is false.\n' + END],
    // (the constraint fails on the successor: the behaviour ends in the state the step was taken from)
    ['FailConstraint', 'tlc2.tool.EvalException\n: Attempted to apply Head to the empty sequence.\n', 3, STATS + '<<"post", 3, 4>>\n' + END],
    ['FailChoose', 'java.lang.RuntimeException\n: Attempted to compute the value of an expression of form\nCHOOSE x \\in S: P, but no element of S satisfied P.\n', 4, '<<"post", 4, 4>>\n' + END],
  ] as [string, string, number, string][]) {
    const r = run(['-simulate', 'num=5', '-seed', '1', '-depth', '10', name]);
    assert.equal(r.code, 255, r.out);
    assert.ok(r.out.includes(WRAP + error), r.out);
    assert.equal((r.out.match(/^State \d+:/gm) ?? []).length, states, r.out);
    assert.ok(r.out.includes(`\nx = ${states - 1}\n\n${tail}`), r.out);
    // (the JSON result is the error; a postcondition is evaluated for what it prints)
    const j = run(['-json', '-simulate', 'num=5', '-seed', '1', '-depth', '10', name]);
    assert.ok(j.out.startsWith(`<<"post", ${states}, 4>>\n{"status":"error",`), j.out);
  }
});

// An invariant or an action property that cannot be evaluated in a behaviour: TLC's simulator ends with
// the exit status of exhaustive checking (76, 13) and evaluates the POSTCONDITIONs with the behaviour.
// (TLC goes on to count the states of four more behaviours; that is not modelled, so no count is compared.)
test('an invariant or action property that fails to evaluate in a behaviour: exit status and postconditions', () => {
  const HEAD = 'EXTENDS Naturals, Sequences, TLC, TLCExt\nVARIABLE x\nInit == x = 0\nNext == x\' = x + 1\nPost == PrintT(<<"post", Len(ToTrace(CounterExample))>>)\n';
  spec('FailInv', HEAD + 'Inv == x < 3 \\/ Head(<<>>) = 1', 'INIT Init\nNEXT Next\nPOSTCONDITION Post\nINVARIANT Inv', '');
  spec('FailProp', HEAD + "AP == [][x < 3 \\/ Head(<<>>) = x']_x", 'INIT Init\nNEXT Next\nPOSTCONDITION Post\nPROPERTY AP', '');
  for (const [name, error, code, states] of [
    ['FailInv', 'Error: Evaluating invariant Inv failed.\nAttempted to apply Head to the empty sequence.\n', 76, 4],
    ['FailProp', 'Error: Evaluating action property AP failed.\nAttempted to apply Head to the empty sequence.\n', 13, 5],
  ] as [string, string, number, number][]) {
    const r = run(['-simulate', 'num=5', '-seed', '1', '-depth', '10', name]);
    assert.equal(r.code, code, r.out);
    assert.ok(r.out.includes(error + 'Error: The behavior up to this point is:\n'), r.out);
    assert.equal((r.out.match(/^State \d+:/gm) ?? []).length, states, r.out);
    assert.match(r.out, new RegExp(`\nSimulation using seed 1 and aril 0\n<<"post", ${states}>>\nProgress: `), r.out);
  }
});

// TLC's simulator needs an initial state: a specification without behaviours, which exhaustive checking
// passes once its assumptions hold, is an error to it.
test('a specification without behaviours has no initial state to simulate from', () => {
  spec('NoBehaviour', 'EXTENDS TLC\nASSUME PrintT("assumed")', '', '');
  const r = run(['-simulate', 'num=5', '-seed', '1', 'NoBehaviour']);
  assert.equal(r.code, 255, r.out);
  assert.ok(r.out.includes('\n"assumed"\nComputed 0 initial states...\nError: There is no state satisfying the initial state predicate.\nFinished in'), r.out);
  assert.equal(run(['NoBehaviour']).code, 0);
});

// A set that TLC cannot count (2^31 elements or more: its size() is an int) cannot be drawn from by its
// generator: the run ends with TLC's error and status 255, where every element used to be made. TLC's
// simulator prints an error that has a code as it is and any other as an unexpected exception, and
// neither with the summary lines. (The outputs are TLC's, whole.)
test('-generate: a set of 2^31 elements or more ends the run with the error of TLC', () => {
  const UNEXPECTED = 'TLC threw an unexpected exception.\nThis was probably caused by an error in the spec or model.\nSee the User Output or TLC Console for clues to what happened.\nThe exception was a java.lang.RuntimeException\n: ';
  for (const [i, set, error] of [
    [0, "x' \\in SUBSET (1..31)", 'Overflow when computing the number of elements in:\nSUBSET (1..31)'],
    [1, "x' \\in SUBSET (1..40)", 'Overflow when computing the number of elements in:\nSUBSET (1..40)'],
    [2, "x' \\subseteq [1..5 -> 1..3]", 'Overflow when computing the number of elements in:\nSUBSET { <<1, 1, 1, 1, 1>>,\n   <<1, 1, 1, 1, 2>>,'],
    [3, "x' \\in [a: 1..70000, b: 1..70000]", 'Overflow when computing the number of elements in:\n[a: 1..70000, b: 1..70000]\n'],
    [4, "x' \\in [1..31 -> {0, 1}]", UNEXPECTED + 'Overflow when computing the number of elements in:\n[1..31 -> {0, 1}]\n'],
    [5, "x' \\in (1..70000) \\X (1..70000)", UNEXPECTED + 'Overflow when computing the number of elements in (1..70000 \\X 1..70000)\n'],
    [6, "x' \\in 0..2147483647", UNEXPECTED + 'Size of interval value exceeds the maximum representable size (32bits): 0..2147483647.\n'],
  ] as [number, string, string][]) {
    const name = 'GenHuge' + i;
    spec(name, `EXTENDS Naturals\nVARIABLE x\nInit == x = {}\nNext == ${set}`, 'INIT Init\nNEXT Next', '');
    const r = run(['-generate', 'num=3', '-depth', '3', '-seed', '1', name]);
    assert.equal(r.code, 255, r.out);
    assert.ok(r.out.includes('\nFinished computing initial states: 1 distinct state generated at '), r.out);
    assert.ok(r.out.includes('.\nError: ' + error), r.out);
    assert.ok(r.out.includes(`\nError: The behavior up to this point is:\nState 1: <Init line 4, col 9 to line 4, col 14 of module ${name}>\nx = {}\n\nProgress: 1 states checked, 1 traces generated (trace length: mean=0, var(x)=0, sd=0)\nFinished in `), r.out);
    assert.ok(!r.out.includes('The number of states generated'), r.out);
  }
  // sets that TLC can count are drawn from as before
  for (const [i, set] of [[8, "x' \\in 1..2147483647"], [9, "x' \\in [1..30 -> {0, 1}]"], [10, "x' \\in (1..40000) \\X (1..40000)"]] as [number, string][]) {
    const name = 'GenHuge' + i;
    spec(name, `EXTENDS Naturals\nVARIABLE x\nInit == x = {}\nNext == ${set}`, 'INIT Init\nNEXT Next', '');
    const r = run(['-generate', 'num=3', '-depth', '3', '-seed', '1', name]);
    assert.equal(r.code, 0, r.out);
    assert.ok(r.out.includes('\nProgress: 10 states checked, 3 traces generated (trace length: mean=3, var(x)=0, sd=0)\nThe number of states generated: 10\n'), r.out);
  }
});
