// Command-line options: an option that is not one of TLC's is an error, as in TLC; a TLC option that would
// change the result and is not implemented is reported, not dropped silently.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import path from 'node:path';

const here = import.meta.dirname;
const bin = path.resolve(here, '../target/release/everystate');
const run = (...args: string[]) => spawnSync(bin, [...args, 'Counter.tla'], { cwd: path.resolve(here, '../examples'), encoding: 'utf8' });

test('an unknown option is an error', () => {
  const r = run('-bogus');
  assert.equal(r.status, 1);
  assert.match(r.stdout, /^Error: Error: unrecognized option: -bogus\n/);
});
test('-continue is reported as unsupported', () => {
  const r = run('-continue');
  assert.equal(r.status, 12);
  assert.match(r.stdout, /^Warning: the option -continue is not supported by everystate: the check stops at the first violation\.\n/);
});
test("TLC and Java options without an effect on the result are accepted silently", () => {
  const r = run('-cleanup', '-metadir', 'x', '-fp', '3', '-Dfoo=bar', '-XX:+UseParallelGC', '-terse', '-nowarning', '-noTE', '-note', '-noTEBin', '-noGenerateSpecTEBin');
  assert.equal(r.status, 12);
  assert.doesNotMatch(r.stdout, /Warning|unrecognized/);
});

// Issue 8: the error trace and the edges of `-dump dot,actionlabels` name a step the same way. The command
// follows current TLC (`Run(TRUE)`), the Java stand-in, which presents itself as TLC 2.19, that release (`Run`).
test('a step has the same name in the trace and in the dot graph', async () => {
  const fs = await import('node:fs'), os = await import('node:os');
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-names-'));
  fs.writeFileSync(path.join(dir, 'ActionName.tla'), "---- MODULE ActionName ----\nEXTENDS Naturals\nVARIABLE n\nRun(update) == n < 2 /\\ n' = n + 1\nRunWithUpdate == Run(TRUE)\nNext == RunWithUpdate\nInit == n = 0\nSmall == n < 1\n====\n");
  fs.writeFileSync(path.join(dir, 'ActionName.cfg'), 'INIT Init\nNEXT Next\nINVARIANT Small\nCHECK_DEADLOCK FALSE\n');
  for (const [pre, name] of [[[], 'Run(TRUE)'], [['java', '-cp', 'tla2tools.jar', 'tlc2.TLC'], 'Run']] as [string[], string][]) {
    const r = spawnSync(bin, [...pre, '-dump', 'dot,actionlabels', 'g.dot', 'ActionName.tla'], { cwd: dir, encoding: 'utf8' });
    assert.ok(r.stdout.includes(`State 2: <${name} line 4, col 16 to line 4, col 34 of module ActionName>`), r.stdout);
    assert.ok(fs.readFileSync(path.join(dir, 'g.dot'), 'utf8').includes(`[label="${name}",`));
  }
  fs.rmSync(dir, { recursive: true, force: true });
});

// Issue 55: the stand-in for `java tla2sany.SANY` printed nothing when a module had an error, and looked
// only at the last file it was given.
test('the SANY stand-in reports the errors of the first module that has one', async () => {
  const fs = await import('node:fs'), os = await import('node:os');
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-sany-'));
  fs.writeFileSync(path.join(dir, 'Good.tla'), '---- MODULE Good ----\nx == 1\n====\n');
  fs.writeFileSync(path.join(dir, 'Bad.tla'), '---- MODULE Bad ----\nx ==\n====\n');
  fs.writeFileSync(path.join(dir, 'Sem.tla'), '---- MODULE Sem ----\nx == y\n====\n');
  const sany = (...files: string[]) => spawnSync(bin, ['java', '-cp', 'tla2tools.jar', 'tla2sany.SANY', ...files], { cwd: dir, encoding: 'utf8' });
  assert.deepEqual([sany('Good.tla').status, sany('Good.tla').stdout], [0, '']);
  for (const [files, message] of [[['Bad.tla'], /line 3, col 1 of module Bad\n\*\*\* Errors: 1\n$/], [['Sem.tla'], /y.*\n\*\*\* Errors: 1\n$/], [['Bad.tla', 'Good.tla'], /module Bad/], [[], /^At least 1 filename is required\./]] as [string[], RegExp][]) {
    const r = sany(...files);
    assert.equal(r.status, 1, files.join(' '));
    assert.match(r.stdout, message);
  }
  fs.rmSync(dir, { recursive: true });
});

// Issue 63: TLC prints the variables of a state in the order SANY's symbol table (a java.util.Hashtable)
// enumerates them. Two variables in one bucket are ordered by when they entered it and by every time the
// table grew since, not by their declaration: here `kind` comes before `cmds`, as TLC prints it.
test('variables that share a hash bucket are printed in the order TLC prints them', async () => {
  const fs = await import('node:fs'), os = await import('node:os');
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-varorder-'));
  const defs = Array.from({ length: 70 }, (_, i) => `D${i + 1} == ${i + 1}`).join('\n');
  fs.writeFileSync(path.join(dir, 'VarOrder.tla'), `---- MODULE VarOrder ----\nEXTENDS Naturals\nVARIABLES cmds, kind\n${defs}\nInit == cmds = 0 /\\ kind = 0\nNext == cmds' = (cmds + 1) % 3 /\\ kind' = cmds\nInv == cmds < 2\n====\n`);
  fs.writeFileSync(path.join(dir, 'VarOrder.cfg'), 'INIT Init\nNEXT Next\nINVARIANT Inv\n');
  const r = spawnSync(bin, ['VarOrder.tla'], { cwd: dir, encoding: 'utf8' });
  assert.equal(r.status, 12);
  assert.match(r.stdout, /State 1: <Initial predicate>\n\/\\ kind = 0\n\/\\ cmds = 0\n/);
  fs.rmSync(dir, { recursive: true });
});

// Issue 51: IOSerialize / IODeserialize with compression (what TLC's own trace files use). The file
// everystate writes is read by gzip, and files compressed by zlib at each level, in two members and with
// bytes after the last one are read as java.util.zip.GZIPInputStream reads them.
test('IOSerialize and IODeserialize write and read gzip', async () => {
  const fs = await import('node:fs'), os = await import('node:os'), zlib = await import('node:zlib');
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-gzip-'));
  const spec = (name: string, assume: string) => {
    fs.writeFileSync(path.join(dir, name + '.tla'), `---- MODULE ${name} ----\nEXTENDS Naturals, Sequences, IOUtils\nV == [i \\in 1..3000 |-> [id |-> i, name |-> "abc", s |-> {i, i + 1, i % 7}, t |-> <<i % 5, "x">>]]\nASSUME ${assume}\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n`);
    fs.writeFileSync(path.join(dir, name + '.cfg'), 'INIT Init\nNEXT Next\n');
    return spawnSync(bin, [name + '.tla'], { cwd: dir, encoding: 'utf8' });
  };
  assert.equal(spec('W', 'IOSerialize(V, "raw.bin", FALSE) /\\ IOSerialize(V, "own.bin", TRUE) /\\ IOSerialize(<<>>, "empty.bin", TRUE) /\\ IODeserialize("own.bin", TRUE) = V /\\ IODeserialize("empty.bin", TRUE) = <<>>').status, 0);
  const raw = fs.readFileSync(path.join(dir, 'raw.bin'));
  assert.deepEqual(zlib.gunzipSync(fs.readFileSync(path.join(dir, 'own.bin'))), raw);
  for (const level of [0, 1, 9]) fs.writeFileSync(path.join(dir, `l${level}.bin`), zlib.gzipSync(raw, { level }));
  fs.writeFileSync(path.join(dir, 'fixed.bin'), zlib.gzipSync(raw, { strategy: zlib.constants.Z_FIXED }));
  fs.writeFileSync(path.join(dir, 'two.bin'), Buffer.concat([zlib.gzipSync(raw.subarray(0, 1000)), zlib.gzipSync(raw.subarray(1000)), Buffer.from('\0\0junk')]));
  assert.equal(spec('R', '\\A f \\in {"l0.bin", "l1.bin", "l9.bin", "fixed.bin", "two.bin"} : IODeserialize(f, TRUE) = V').status, 0);
  fs.writeFileSync(path.join(dir, 'cut.bin'), zlib.gzipSync(raw).subarray(0, 5000));
  const cut = spec('Cut', 'IODeserialize("cut.bin", TRUE) = V');
  assert.equal(cut.status, 10);
  assert.match(cut.stdout, /IODeserialize: cut\.bin: Unexpected end of ZLIB input stream/);
  fs.rmSync(dir, { recursive: true });
});

// Issue 52: TLCGet("level") in an ALIAS is the position of the state in the trace (it was the depth of
// the search for every state, so an animation wrote all its frames to one file).
test('TLCGet("level") in an ALIAS is the position of the state in the trace', async () => {
  const fs = await import('node:fs'), os = await import('node:os');
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-alias-'));
  fs.writeFileSync(path.join(dir, 'Lvl.tla'), '---- MODULE Lvl ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x\' = x + 1\nInv == x < 3\nAl == [x |-> x, level |-> TLCGet("level")]\n====\n');
  fs.writeFileSync(path.join(dir, 'Lvl.cfg'), 'INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS Al\n');
  const r = spawnSync(bin, ['Lvl.tla'], { cwd: dir, encoding: 'utf8' });
  assert.equal(r.status, 12);
  assert.deepEqual([...r.stdout.matchAll(/level = (\d+)/g)].map(m => +m[1]), [1, 2, 3, 4]);
  fs.rmSync(dir, { recursive: true });
});

// Issue 63: a tool that asks the stand-in for its version, as it would ask Java, gets an answer.
test('the java stand-in answers -version', () => {
  const [short, long] = ['-version', '--version'].map(v => spawnSync(bin, ['java', v], { encoding: 'utf8' }));
  assert.deepEqual([short.status, long.status], [0, 0]);
  assert.match(short.stderr, /^openjdk version "21" \(everystate \d+\.\d+\.\d+ standing in for java\)\n$/);
  assert.equal(long.stdout, short.stderr);
});

// SANY's precedence conflicts (found while looking at issue 74): two operators with nothing to say which
// binds tighter are a parse error. Each line is what TLC says for `S == <expression>`: the two operators
// its message names, or null when it parses. The parser agrees with TLC on 6,961 generated combinations;
// these are a sample.
test('operators without a preferred grouping are a precedence conflict, as in SANY', async () => {
  const fs = await import('node:fs'), os = await import('node:os');
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-prec-'));
  const cases: [string, [string, string] | null][] = [
    ['a \\cup b \\cap c', ['\\union', '\\intersect']], ['a /\\ b \\/ c', ['\\land', '\\lor']], ['a = b = c', ['=', '=']], ['a \\leq b =< c', ['\\leq', '\\leq']],
    ['a => b => c', ['=>', '=>']], ['a \\ b \\ c', ['\\', '\\']], ['a * b / c', ['*', '/']], ['a \\o b \\X c', ['\\o', '\\times']], ['a .. b .. c', ['..', '..']],
    ['UNION a \\cup b', ['UNION', '\\union']], ['SUBSET a \\ b', ['SUBSET', '\\']], ['- a \\X b', ['-.', '\\times']], ["[] x'", ['[]', "'"]], ["UNCHANGED x'", ['UNCHANGED', "'"]],
    ['a + b + c', null], ['a - b + c', null], ['a /\\ b /\\ c', null], ['a \\cup b \\cup c', null], ['a \\X b \\X c', null], ['a + b * c - d', null], ['x \\in a \\cup b', null],
    ['(a \\cup b) \\cap c', null], ['(UNION a) \\cup b', null], ['SUBSET a \\X b', null], ['DOMAIN a \\cup b', null], ["[] (x')", null], ["~ x'", null], ["DOMAIN f'", null], ['a = b /\\ c = d', null],
  ];
  for (const [expr, ops] of cases) {
    fs.writeFileSync(path.join(dir, 'T.tla'), `---- MODULE T ----\nS == ${expr}\n====\n`);
    const out = spawnSync(bin, ['java', '-cp', 'x', 'tla2sany.SANY', 'T.tla'], { cwd: dir, encoding: 'utf8' }).stdout;
    const m = /Precedence conflict between ops (\S+) in block line 2, col \d+ to line 2, col \d+ of module T and (\S+)\.\n/.exec(out);
    assert.deepEqual(m ? [m[1], m[2]] : null, ops, expr);
  }
  fs.rmSync(dir, { recursive: true });
});

// A safety check does not keep a state it has expanded; the states of a counterexample are found again by
// taking its steps (checker.rs, `rebuild_trace`). The trace must be the one a search that keeps every state
// prints (`-dump` makes it keep them): the second initial state, and at each step the successor the search
// stored, which is not the first one generated (outside the CONSTRAINT) nor any other with the same VIEW.
test('a counterexample rebuilt from released states is the one the search stored', async () => {
  const fs = await import('node:fs'), os = await import('node:os');
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-lean-'));
  const specs: Record<string, [string, string]> = {
    LeanView: ["EXTENDS Naturals\nVARIABLES x, h\nInit == x \\in {0, 10} /\\ h = 0\nNext == x % 10 < 6 /\\ x' = x + 1 /\\ h' \\in {7, 3, 5}\nC == h # 7\nV == x\nInv == x # 15", 'INIT Init\nNEXT Next\nVIEW V\nCONSTRAINT C\nINVARIANT Inv\n'],
    LeanSym: ["EXTENDS Naturals, FiniteSets, TLC\nCONSTANT P\nVARIABLES s, n\nInit == s = {} /\\ n = 0\nNext == \\E p \\in P \\ s : s' = s \\cup {p} /\\ n' = n + 1\nSym == Permutations(P)\nInv == n < 3", 'CONSTANT P = {a, b, c, d}\nINIT Init\nNEXT Next\nSYMMETRY Sym\nINVARIANT Inv\n'],
    LeanDeep: ["EXTENDS Naturals\nVARIABLES x, y\nInit == x = 0 /\\ y \\in 0..3\nNext == \\/ x < 300 /\\ x' = x + 1 /\\ y' = y\n        \\/ y < 3 /\\ y' = y + 1 /\\ x' = x\nInv == ~(x = 300 /\\ y = 3)", 'INIT Init\nNEXT Next\nINVARIANT Inv\n'],
  };
  const trace = (out: string) => out.slice(out.indexOf('Error:'), out.lastIndexOf(' states generated'));
  for (const [name, [body, cfg]] of Object.entries(specs)) {
    fs.writeFileSync(path.join(dir, name + '.tla'), `---- MODULE ${name} ----\n${body}\n====\n`);
    fs.writeFileSync(path.join(dir, name + '.cfg'), cfg);
    const run = (args: string[], env: Record<string, string> = {}) => spawnSync(bin, [...args, name + '.tla'], { cwd: dir, encoding: 'utf8', env: { ...process.env, ...env } });
    const kept = run(['-dump', path.join(dir, name + '.dump')]);
    assert.equal(kept.status, 12, name);
    assert.match(trace(kept.stdout), /State 3: /);
    for (const [args, env] of [[[], {}], [[], { EVERYSTATE_EVAL: 'tree' }], [[], { EVERYSTATE_STEP_CACHE: 'off' }], [['-workers', '2'], { EVERYSTATE_PAR_MIN: '1' }]] as [string[], Record<string, string>][]) {
      const lean = run(args, env);
      assert.equal(trace(lean.stdout), trace(kept.stdout), `${name} ${args.join(' ')} ${JSON.stringify(env)}`);
    }
  }
  assert.match(trace(spawnSync(bin, ['LeanView.tla'], { cwd: dir, encoding: 'utf8' }).stdout), /State 1: <Initial predicate>\n\/\\ h = 0\n\/\\ x = 10\n\nState 2: [^\n]*\n\/\\ h = 3\n\/\\ x = 11\n/);
  fs.rmSync(dir, { recursive: true });
});

// An invariant is not evaluated on a new state when each of its conjuncts reads nothing the step
// changed, or was found to hold with the values it reads (`StepMemo`). What is reported is what
// evaluating every invariant on every state reports (`-dump` makes the search do that): a violation
// found late, by a conjunct behind a definition; an invariant that stops with an error; and one whose
// second conjunct is what fails, after the first was known for hundreds of states.
test('an invariant is reported the same when the states it holds in are remembered', async () => {
  const fs = await import('node:fs'), os = await import('node:os');
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-inv-'));
  const next = "Init == x = 0 /\\ y = 0 /\\ z = 0\nNext == \\/ x < 40 /\\ x' = x + 1 /\\ UNCHANGED <<y, z>>\n        \\/ y' = (y + 1) % 5 /\\ UNCHANGED <<x, z>>\n        \\/ z' = 1 - z /\\ UNCHANGED <<x, y>>\n";
  const specs: Record<string, string> = {
    InvLate: `EXTENDS Naturals\nVARIABLES x, y, z\n${next}Small == x < 40 \\/ y < 4\nInv == /\\ y \\in 0..4\n       /\\ z \\in {0, 1}\n       /\\ Small`,
    InvError: `EXTENDS Naturals, TLC\nVARIABLES x, y, z\n${next}Inv == z \\in {0, 1} /\\ Assert(x < 30 \\/ y < 3, "too far")`,
    InvSecond: `EXTENDS Naturals\nVARIABLES x, y, z\n${next}Inv == x + y >= 0 /\\ (x = 37 => y + z < 5)`,
  };
  const report = (out: string) => out.slice(out.indexOf('Error:'), out.lastIndexOf('The depth of'));
  for (const [name, body] of Object.entries(specs)) {
    fs.writeFileSync(path.join(dir, name + '.tla'), `---- MODULE ${name} ----\n${body}\n====\n`);
    fs.writeFileSync(path.join(dir, name + '.cfg'), 'INIT Init\nNEXT Next\nINVARIANT Inv\n');
    const run = (args: string[], env: Record<string, string> = {}) => spawnSync(bin, [...args, name + '.tla'], { cwd: dir, encoding: 'utf8', env: { ...process.env, ...env } });
    const every = run(['-dump', path.join(dir, name + '.dump')]);
    assert.notEqual(every.status, 0, name);
    assert.match(report(every.stdout), /State 30: /, name);
    for (const [args, env] of [[[], {}], [[], { EVERYSTATE_EVAL: 'tree' }], [[], { EVERYSTATE_STEP_CACHE: 'off' }], [['-workers', '2'], { EVERYSTATE_PAR_MIN: '1' }]] as [string[], Record<string, string>][]) {
      const r = run(args, env);
      assert.equal(r.status, every.status, `${name} ${args.join(' ')} ${JSON.stringify(env)}`);
      assert.equal(report(r.stdout), report(every.stdout), `${name} ${args.join(' ')} ${JSON.stringify(env)}`);
    }
    // (states were known, not evaluated: else this test compares the old path with itself)
    assert.match(run([], { EVERYSTATE_EVAL_STATS: '1' }).stderr, /invariant Inv, conjunct 1: reads [^\n]* [1-9]\d+ (states unchanged|known)/, name);
  }
  fs.rmSync(dir, { recursive: true });
});

// SANY prints a semantic error under a heading, after where it is. (TLC's output for the same text.)
test('a semantic error says where it is, as SANY does', async () => {
  const fs = await import('node:fs'), os = await import('node:os');
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-sem-'));
  const head = (n: number) => `Semantic errors:\n\n*** Errors: ${n}\n\n`;
  const cases: [string, string, string][] = [
    // an operator that is not defined
    ['W', "EXTENDS Naturals\nVARIABLES x\nInit == x = 0\nNext == x' = x + 1\nSpec == Init /\\ [][Next]_x /\\ WF_vars(Next)", head(1) + "line 6, col 34 to line 6, col 37 of module W\n\nUnknown operator: `vars'.\n\n\n"],
    // a prefix minus without Integers
    ['M', "EXTENDS Naturals\nVARIABLES x\nNoneBase == -1\nInit == x = 0\nNext == x' = NoneBase", head(2) + "line 4, col 13 to line 4, col 13 of module M\n\nCould not find declaration or definition of symbol '-.'.\n\n\nline 4, col 13 to line 4, col 14 of module M\n\nCouldn't resolve prefix operator symbol `-.'.\n\n\n"],
    // too many arguments: the arguments are what is pointed at
    ['A', "EXTENDS Naturals\nVARIABLES x\nFoo(a) == a + 1\nInit == x = Foo(1, 2)\nNext == x' = x", head(1) + 'line 5, col 16 to line 5, col 21 of module A\n\nThe operator Foo requires 1 arguments.\n\n\n'],
    // none where one is needed: the name is
    ['B', "EXTENDS Naturals\nVARIABLES x\nFoo(a) == a + 1\nInit == x = Foo\nNext == x' = x", head(1) + 'line 5, col 13 to line 5, col 15 of module B\n\nThe operator Foo requires 1 arguments.\n\n\n'],
  ];
  for (const [name, body, said] of cases) {
    fs.writeFileSync(path.join(dir, name + '.tla'), `---- MODULE ${name} ----\n${body}\n====\n`);
    fs.writeFileSync(path.join(dir, name + '.cfg'), 'INIT Init\nNEXT Next\n');
    const r = spawnSync(bin, [name + '.tla'], { cwd: dir, encoding: 'utf8' });
    assert.equal(r.status, 150, name);
    assert.ok(r.stdout.includes(said + 'Error: Parsing or semantic analysis failed.\n'), `${name}: ${r.stdout}`);
  }
  fs.rmSync(dir, { recursive: true });
});

// Which PROPERTY a liveness counterexample is reported for: TLC evaluates every temporal property of the
// configuration on the behaviour it found and names those it violates, by their names in the
// configuration, also for a property that is a conjunction or quantified. -json gives the first.
// The third column is what Java TLC 2026.11.06 prints for the same files; the Java stand-in, which
// presents itself as TLC 2.19, names none, as that release did not.
test('a liveness counterexample names the properties it violates', async () => {
  const fs = await import('node:fs'), os = await import('node:os');
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-live-name-'));
  fs.writeFileSync(path.join(dir, 'TwoProps.tla'), [
    '---- MODULE TwoProps ----', 'EXTENDS Naturals', 'VARIABLE x', 'Init == x = 0', "Next == x' = (x + 1) % 3", 'Spec == Init /\\ [][Next]_x /\\ WF_x(Next)',
    'ReachesTwo == <>(x = 2)', 'ReachesFive == <>(x = 5)', 'Both == ReachesTwo /\\ ReachesFive', 'ReachesAll == \\A i \\in {1, 7} : <>(x = i)',
    "Mixed == x = 0 /\\ [][x' # x]_x /\\ <>(x = 5)", 'Inner == <>(x = 1) /\\ <>(x = 6)', 'Outer == ReachesTwo /\\ Inner', '====', ''].join('\n'));
  const one = (n: string) => `Temporal property ${n} was violated.`, many = (n: string) => `Temporal properties ${n} were violated.`;
  const named: [string, string, string][] = [['ReachesTwo ReachesFive', 'ReachesFive', one('ReachesFive')], ['ReachesFive ReachesTwo', 'ReachesFive', one('ReachesFive')],
    ['ReachesFive', 'ReachesFive', one('ReachesFive')], ['Both', 'Both', one('Both')], ['ReachesAll', 'ReachesAll', one('ReachesAll')], ['Mixed', 'Mixed', one('Mixed')],
    ['Outer', 'Outer', one('Outer')], ['ReachesTwo Both ReachesAll', 'Both', many('Both and ReachesAll')], ['ReachesFive Both ReachesAll', 'ReachesFive', many('ReachesFive, Both, and ReachesAll')],
    ['Outer ReachesFive Mixed ReachesAll', 'Outer', many('Outer, ReachesFive, Mixed, and ReachesAll')]];
  for (const [props, name, text] of named) {
    fs.writeFileSync(path.join(dir, 'P.cfg'), `SPECIFICATION Spec\nPROPERTY ${props}\n`);
    for (const args of [[], ['-workers', '2']]) {
      const env = { ...process.env, EVERYSTATE_PAR_MIN: '1' };
      const r = spawnSync(bin, [...args, '-json', '-config', 'P.cfg', 'TwoProps.tla'], { cwd: dir, encoding: 'utf8', env });
      const out = JSON.parse(r.stdout);
      assert.deepEqual([r.status, out.status, out.name], [13, 'liveness', name], `${props} ${args.join(' ')}`);
      const plain = spawnSync(bin, [...args, '-config', 'P.cfg', 'TwoProps.tla'], { cwd: dir, encoding: 'utf8', env });
      assert.ok(plain.stdout.includes(`\nError: ${text}\n\nError: The following behavior constitutes a counter-example:\n`), `${props} ${args.join(' ')}\n${plain.stdout}`);
    }
    const tool = spawnSync(bin, ['-tool', '-config', 'P.cfg', 'TwoProps.tla'], { cwd: dir, encoding: 'utf8' });
    assert.ok(tool.stdout.includes(`@!@!@STARTMSG 2116:1 @!@!@\n${text}\n\n@!@!@ENDMSG 2116 @!@!@\n`), tool.stdout);
    const java = spawnSync(bin, ['java', '-cp', 'tla2tools.jar', 'tlc2.TLC', '-config', 'P.cfg', 'TwoProps.tla'], { cwd: dir, encoding: 'utf8' });
    assert.ok(java.stdout.includes('\nError: Temporal properties were violated.\n\nError: The following'), java.stdout);
  }
  fs.rmSync(dir, { recursive: true });
});

// What TLC does not take apart is one action to it, and a step by any part of it has its name and
// position: a conjunction list with one item is an action of the definition it is in, from its bullet,
// and an operator of an instance with substitutions is named after the operator and located at the
// INSTANCE statement. The lines are those of Java TLC 2026.11.06 for the modules of test/regress.
test('a step by a part of what TLC does not take apart is named and located as TLC does', async () => {
  const fs = await import('node:fs'), os = await import('node:os');
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-held-'));
  for (const f of ['Bullets', 'Held', 'HeldInner', 'HeldMid', 'HeldBare', 'HeldSame']) fs.copyFileSync(path.join(here, 'regress', f + '.tla'), path.join(dir, f + '.tla'));
  fs.writeFileSync(path.join(dir, 'Inv.cfg'), 'INIT Init\nNEXT Next\nINVARIANT Inv\n');
  fs.writeFileSync(path.join(dir, 'Through.cfg'), 'SPECIFICATION Through\n');
  const TRACES: [string, string, number, string[]][] = [
    ['Bullets', 'Inv', 12, ['N1 line 10, col 7 to line 10, col 10', 'B line 7, col 3 to line 8, col 14', 'Next line 20, col 12 to line 20, col 29', 'C(3) line 9, col 9 to line 9, col 30',
      'D line 11, col 6 to line 12, col 26', 'D line 11, col 6 to line 12, col 26', 'E line 13, col 9 to line 13, col 23', 'F line 14, col 6 to line 14, col 25', 'G line 15, col 6 to line 15, col 45',
      'G line 15, col 6 to line 15, col 45', 'H line 16, col 6 to line 17, col 18', 'Next line 27, col 12 to line 27, col 34', 'Next line 28, col 28 to line 28, col 46', 'Next line 29, col 12 to line 29, col 19',
      'Next line 30, col 13 to line 30, col 32', 'Next line 31, col 12 to line 31, col 45']],
    ['Held', 'Inv', 12, ['I0!Two line 7, col 1 to line 7, col 44', 'I0!Two line 7, col 1 to line 7, col 44', 'J!Set(2,2,3) line 8, col 1 to line 9, col 38', 'Next line 16, col 12 to line 16, col 34',
      'J!Ex(4) line 8, col 1 to line 9, col 38', 'Next line 18, col 27 to line 18, col 47', 'Next line 19, col 12 to line 19, col 22', 'J!One(7) line 8, col 1 to line 9, col 38',
      'I8!Ex line 10, col 1 to line 10, col 44', 'Z!MStep line 11, col 1 to line 11, col 33', 'Z!M!Set(10,11) line 11, col 1 to line 11, col 33', 'Z!Local line 11, col 1 to line 11, col 33',
      'I0!Set(12,13) line 7, col 1 to line 7, col 44', 'I0!Set(13,14) line 7, col 1 to line 7, col 44']],
    // (the specification itself is an operator of the instance: TLC has no name for the action)
    ['Held', 'Through', 11, ['Action line 7, col 1 to line 7, col 44', 'Action line 7, col 1 to line 7, col 44']],
    ['HeldBare', 'Inv', 12, ['Two line 5, col 1 to line 5, col 38', 'Two line 5, col 1 to line 5, col 38', 'Set(2,3) line 5, col 1 to line 5, col 38', 'Next line 7, col 30 to line 7, col 47',
      'Set(4,5) line 5, col 1 to line 5, col 38']],
    ['HeldSame', 'Inv', 12, ['Two line 7, col 1 to line 7, col 18', 'Two line 7, col 1 to line 7, col 18', 'Q!Set(2,3) line 8, col 1 to line 8, col 23', 'Next line 10, col 32 to line 10, col 51']],
  ];
  for (const [spec, cfg, status, steps] of TRACES) {
    for (const args of [[], ['-workers', '2']]) {
      const r = spawnSync(bin, [...args, '-config', cfg + '.cfg', spec + '.tla'], { cwd: dir, encoding: 'utf8', env: { ...process.env, EVERYSTATE_PAR_MIN: '1' } });
      assert.equal(r.status, status, r.stdout);
      assert.deepEqual([...r.stdout.matchAll(/^State \d+: <(.*) of module (\w+)>$/gm)].map(m => [m[1], m[2]]), steps.map(t => [t, spec]), `${spec} ${cfg} ${args.join(' ')}`);
    }
  }
  // `conform` goes on knowing the parts by their own names (TLC has no such command)
  fs.writeFileSync(path.join(dir, 'ok.jsonl'), ['{"state": {"x": 0}}', '{"action": "A", "state": {"x": 1}}', '{"action": "B", "state": {"x": 2}}', '{"state": {"x": 3}}',
    '{"action": "C", "params": [3], "state": {"x": 4}}'].join('\n') + '\n');
  const ok = spawnSync(bin, ['conform', '-config', 'Inv.cfg', '-trace', 'ok.jsonl', 'Bullets.tla'], { cwd: dir, encoding: 'utf8' });
  assert.equal(ok.status, 0, ok.stdout);
  fs.writeFileSync(path.join(dir, 'held.jsonl'), ['{"state": {"x": 0}}', '{"action": "Set", "params": [0, 1], "state": {"x": 1}}', '{"action": "Set", "params": {"b": 2}, "state": {"x": 2}}',
    '{"action": "J!Set", "state": {"x": 3}}'].join('\n') + '\n');
  const held = spawnSync(bin, ['conform', '-config', 'Inv.cfg', '-trace', 'held.jsonl', 'Held.tla'], { cwd: dir, encoding: 'utf8' });
  assert.equal(held.status, 0, held.stdout);
  // and shows them so: in the behaviour it prints, and in what it says of a step that does not match
  const shown = spawnSync(bin, ['conform', '-behavior', '-config', 'Inv.cfg', '-trace', 'held.jsonl', 'Held.tla'], { cwd: dir, encoding: 'utf8' });
  assert.deepEqual([...shown.stdout.matchAll(/^State \d+: <(.*)>$/gm)].map(m => m[1]), ['Initial predicate', 'Set(0,1) line 6, col 14 to line 6, col 28 of module HeldInner',
    'Set(1,2) line 6, col 14 to line 6, col 28 of module HeldInner', 'J!Set(2,3) line 6, col 14 to line 6, col 28 of module HeldInner'], shown.stdout);
  const json = spawnSync(bin, ['conform', '-behavior', '-json', '-config', 'Inv.cfg', '-trace', 'held.jsonl', 'Held.tla'], { cwd: dir, encoding: 'utf8' });
  assert.deepEqual(JSON.parse(json.stdout).behavior.map((b: { action: string | null }) => b.action), [null, 'Set', 'Set', 'J!Set']);
  fs.writeFileSync(path.join(dir, 'bad.jsonl'), ['{"state": {"x": 0}}', '{"action": "Set", "params": [0, 1], "state": {"x": 1}}', '{"action": "Set", "params": [7, 9], "state": {"x": 2}}'].join('\n') + '\n');
  const bad = spawnSync(bin, ['conform', '-config', 'Inv.cfg', '-trace', 'bad.jsonl', 'Held.tla'], { cwd: dir, encoding: 'utf8' });
  assert.match(bad.stdout, /^Set cannot happen here with these parameters; the spec allows it with \(1,2\)\.$/m);
  // A parameter of an instance and one of its operator with the same name (Java TLC 2026.11.06): the step
  // has both values, the action's record in CounterExample and the edge of -dump dot the first one's.
  fs.writeFileSync(path.join(dir, 'SameInner.tla'), ['---- MODULE SameInner ----', 'CONSTANT K', 'VARIABLE v', "Go(a, b) == v = K /\\ v' = b /\\ a = 77", "Gb(b, a) == v = K /\\ v' = b /\\ a = 77", '====', ''].join('\n'));
  fs.writeFileSync(path.join(dir, 'Same.tla'), ['---- MODULE Same ----', 'EXTENDS Naturals, TLC, TLCExt', 'VARIABLE x', 'P(a) == INSTANCE SameInner WITH K <- a, v <- x',
    'Q(b, c) == INSTANCE SameInner WITH K <- b + c, v <- x', 'Init == x = 0', 'Next == P(0)!Go(77, 1) \\/ P(1)!Gb(2, 77) \\/ Q(1, 1)!Go(77, 3) \\/ Q(2, 1)!Gb(4, 77)',
    'Post == PrintT(CounterExample.action)', 'Inv == x < 4', '====', ''].join('\n'));
  fs.writeFileSync(path.join(dir, 'Post.cfg'), 'INIT Init\nNEXT Next\nINVARIANT Inv\nPOSTCONDITION Post\n');
  const same = spawnSync(bin, ['-dump', 'dot,actionlabels', 'same', '-config', 'Post.cfg', 'Same.tla'], { cwd: dir, encoding: 'utf8' });
  assert.equal(same.status, 12, same.stdout);
  assert.deepEqual([...same.stdout.matchAll(/^State \d+: <(\S+) line/gm)].map(m => m[1]), ['P!Go(0,77,1)', 'P!Gb(1,2,77)', 'Q!Go(1,1,77,3)', 'Q!Gb(2,1,4,77)']);
  assert.deepEqual([...same.stdout.matchAll(/^ +(context \|-> \[.*\]|parameters \|-> <<.*>>)/gm)].map(m => m[1]), ['context |-> [a |-> 0, b |-> 1]', 'parameters |-> <<"a", "b">>',
    'context |-> [a |-> 1, b |-> 2]', 'parameters |-> <<"a", "b">>', 'context |-> [a |-> 77, b |-> 1, c |-> 1]', 'parameters |-> <<"b", "c", "a">>',
    'context |-> [a |-> 77, b |-> 2, c |-> 1]', 'parameters |-> <<"b", "c", "a">>']);
  assert.deepEqual([...fs.readFileSync(path.join(dir, 'same.dot'), 'utf8').matchAll(/ -> .*label="([^"]*)"/g)].map(m => m[1]), ['P!Go(0,1)', 'P!Gb(1,2)', 'Q!Go(1,1,77)', 'Q!Gb(2,1,77)']);
  fs.rmSync(dir, { recursive: true });
});

// `everystate` from npm is a launcher that runs the native binary. A signal sent to the launcher (kill,
// timeout, a cancelled job) has to stop the check too, and the launcher ends as the checker did.
test('the npm launcher passes a signal on to the checker', { skip: process.platform === 'win32' }, async () => {
  const fs = await import('node:fs'), os = await import('node:os');
  const { spawn, execFileSync } = await import('node:child_process');
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-launcher-'));
  fs.writeFileSync(path.join(dir, 'Big.tla'), "---- MODULE Big ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\n====\n");
  fs.writeFileSync(path.join(dir, 'Big.cfg'), 'INIT Init\nNEXT Next\n');
  const launcher = path.resolve(import.meta.dirname, '../bin/everystate.mjs');
  const env = { ...process.env, EVERYSTATE_BINARY: bin };
  const alive = (pid: number) => { try { process.kill(pid, 0); return true; } catch { return false; } };
  const until = async (ok: () => boolean) => { for (let i = 0; i < 100 && !ok(); i++) await new Promise(r => setTimeout(r, 50)); return ok(); };
  for (const [signal, status] of [['SIGTERM', 143], ['SIGHUP', 129], ['SIGINT', 130]] as [NodeJS.Signals, number][]) {
    // (through a shell, to read the exit status a shell sees: 128 + the signal)
    const sh = spawn('sh', ['-c', `"${process.execPath}" "${launcher}" Big.tla > /dev/null & echo $!; wait $!; echo "status $?"`], { cwd: dir, env });
    let out = '';
    sh.stdout.on('data', d => (out += d));
    assert.ok(await until(() => /^\d+\n/.test(out)), 'the launcher started');
    const pid = Number(out.split('\n')[0]);
    let checker = 0;
    assert.ok(await until(() => { try { checker = Number(execFileSync('pgrep', ['-P', String(pid)], { encoding: 'utf8' }).trim().split('\n')[0]); } catch {} return checker > 0; }), 'the checker started');
    process.kill(pid, signal);
    assert.ok(await until(() => out.includes('status')), `${signal}: the launcher ended`);
    assert.match(out, new RegExp(`status ${status}\n`), signal);
    assert.ok(await until(() => !alive(checker)), `${signal}: the checker ended`);
  }
  // a check that ends by itself: its exit status is the launcher's
  fs.writeFileSync(path.join(dir, 'Bad.tla'), "---- MODULE Bad ----\nVARIABLE x\nInit == x = 0\nNext == x' = 1\nInv == x = 0\n====\n");
  fs.writeFileSync(path.join(dir, 'Bad.cfg'), 'INIT Init\nNEXT Next\nINVARIANT Inv\n');
  assert.equal(spawnSync(process.execPath, [launcher, 'Bad.tla'], { cwd: dir, env }).status, 12);
  assert.equal(spawnSync(process.execPath, [launcher, '-config', 'None.cfg', 'Bad.tla'], { cwd: dir, env }).status, 151);
  fs.rmSync(dir, { recursive: true });
});

// -DTLA-Library=DIR[:DIR...] is how TLC's java command line names more directories of modules. The
// checker's own command line takes it too (TLC's result for the same files: 4 generated, 4 distinct).
test('-DTLA-Library names more directories to look for modules in', async () => {
  const fs = await import('node:fs'), os = await import('node:os');
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-lib-'));
  for (const d of ['lib', 'other', 'spec']) fs.mkdirSync(path.join(dir, d));
  fs.writeFileSync(path.join(dir, 'lib/Shared.tla'), '---- MODULE Shared ----\nEXTENDS Naturals\nLimit == 3\n====\n');
  fs.writeFileSync(path.join(dir, 'spec/Counter.tla'), "---- MODULE Counter ----\nEXTENDS Shared\nVARIABLE x\nInit == x = 0\nNext == x < Limit /\\ x' = x + 1\nBounded == x <= Limit\n====\n");
  fs.writeFileSync(path.join(dir, 'spec/Counter.cfg'), 'INIT Init\nNEXT Next\nINVARIANT Bounded\nCHECK_DEADLOCK FALSE\n');
  const run = (...args: string[]) => spawnSync(bin, [...args, 'Counter.tla'], { cwd: path.join(dir, 'spec'), encoding: 'utf8' });
  assert.match(run().stdout, /Cannot find source file for module Shared/);
  for (const lib of ['../lib', `../other:${path.join(dir, 'lib')}`, '../other;../lib']) {
    const r = run('-DTLA-Library=' + lib);
    assert.equal(r.status, 0, lib);
    assert.match(r.stdout, /4 states generated, 4 distinct states found/, lib);
  }
  // (a module beside the spec comes first)
  fs.writeFileSync(path.join(dir, 'spec/Shared.tla'), '---- MODULE Shared ----\nEXTENDS Naturals\nLimit == 1\n====\n');
  assert.match(run('-DTLA-Library=../lib').stdout, /2 states generated, 2 distinct states found/);
  fs.rmSync(dir, { recursive: true });
});

// TLC names a part of a PROPERTY that has no name of its own (a conjunct, the body of a quantifier) by
// where it is written, and a part that is the name of a definition by that name.
test('the parts of a property are named as TLC names them', async () => {
  const fs = await import('node:fs'), os = await import('node:os');
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-parts-'));
  fs.writeFileSync(path.join(dir, 'Parts.tla'), [
    '---- MODULE Parts ----', 'EXTENDS Naturals', 'VARIABLE x', 'Init == x = 0', "Next == x' = (x + 1) % 3", 'Spec == Init /\\ [][Next]_x', 'Small == x < 2',
    "Mono == [][x' > x]_x", 'A == x = 0 /\\ [](x < 2)', 'B == x = 0 /\\ []Small', "C == /\\ x = 0", "     /\\ [][x' > x]_x", "D == x = 0 /\\ (x >= 0 /\\ [][x' > x]_x)",
    "Inner == x >= 0 /\\ [][x' > x]_x", 'E == x = 0 /\\ Inner', "F == \\A i \\in {1, 2} : [][x' > x + i - i]_x", 'G == [](x < 2)', 'Q == x = 0 /\\ Mono', "I == x = 1 /\\ [][x' >= 0]_x", '====', ''].join('\n'));
  const at = (l: number, a: number, b: number) => `line ${l}, col ${a} to line ${l}, col ${b} of module Parts`;
  const said: Record<string, string> = {
    A: `Invariant ${at(9, 15, 23)} is violated.`, B: 'Invariant Small is violated.', C: `Action property ${at(12, 9, 20)} is violated.`, D: `Action property ${at(13, 26, 37)} is violated.`,
    E: `Action property ${at(14, 20, 31)} is violated.`, F: `Action property ${at(16, 24, 43)} is violated.`, G: 'Invariant G is violated.', Q: 'Action property Mono is violated.',
    I: `Property ${at(19, 6, 10)} is violated by the initial state:`,
  };
  for (const [prop, line] of Object.entries(said)) {
    fs.writeFileSync(path.join(dir, prop + '.cfg'), `SPECIFICATION Spec\nPROPERTY ${prop}\n`);
    const r = spawnSync(bin, ['-config', prop + '.cfg', 'Parts.tla'], { cwd: dir, encoding: 'utf8' });
    assert.equal(r.stdout.split('\n').find(l => l.startsWith('Error: ')), 'Error: ' + line, prop);
  }
  fs.rmSync(dir, { recursive: true });
});

// An action property is evaluated only on a step whose values it has not seen (`StepMemo`). What is
// reported is what evaluating it on every step reports (`-dump` makes the search do that): a violation on
// a step to a state seen before, after hundreds of steps that were known; an error in `A` on a step that
// leaves the subscript alone (TLC evaluates `A` first); a refinement through an instance, whose steps
// mostly leave the substituted variable alone; and a definition that primes its parameter.
test('an action property is reported the same when its steps are remembered', async () => {
  const fs = await import('node:fs'), os = await import('node:os');
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-step-'));
  const next = "Init == x = 0 /\\ y = 0 /\\ z = 0\nNext == \\/ x < 40 /\\ x' = x + 1 /\\ UNCHANGED <<y, z>>\n        \\/ y' = (y + 1) % 5 /\\ UNCHANGED <<x, z>>\n        \\/ z' = 1 - z /\\ UNCHANGED <<x, y>>\n        \\/ x = 40 /\\ y = 4 /\\ x' = 39 /\\ UNCHANGED <<y, z>>\n";
  const specs: Record<string, string> = {
    StepSeen: `EXTENDS Naturals\nVARIABLES x, y, z\n${next}P == [][x' >= x]_<<x, y>>`,
    StepError: `EXTENDS Naturals, TLC\nVARIABLES x, y, z\n${next}P == [][Assert(y' = y \\/ x < 30, "y moved")]_x`,
    StepRefines: `EXTENDS Naturals\nVARIABLES x, y, z\n${next}A == INSTANCE StepAbs WITH c <- x\nP == A!Spec`,
    // (an operator that reads its parameter in the second state, used with two arguments)
    StepParam: `EXTENDS Naturals\nVARIABLES x, y, z\n${next}Mono(v) == v' >= v\nP == [][Mono(y) => Mono(x)]_<<x, y>>`,
  };
  fs.writeFileSync(path.join(dir, 'StepAbs.tla'), "---- MODULE StepAbs ----\nEXTENDS Naturals\nVARIABLE c\nInit == c = 0\nNext == c' = c + 1\nSpec == Init /\\ [][Next]_c\n====\n");
  const report = (out: string) => out.slice(out.indexOf('Error:'), out.lastIndexOf('The depth of'));
  for (const [name, body] of Object.entries(specs)) {
    fs.writeFileSync(path.join(dir, name + '.tla'), `---- MODULE ${name} ----\n${body}\n====\n`);
    fs.writeFileSync(path.join(dir, name + '.cfg'), 'INIT Init\nNEXT Next\nPROPERTY P\n');
    const run = (args: string[], env: Record<string, string> = {}) => spawnSync(bin, [...args, name + '.tla'], { cwd: dir, encoding: 'utf8', env: { ...process.env, ...env } });
    const every = run(['-dump', path.join(dir, name + '.dump')]);
    assert.notEqual(every.status, 0, name);
    assert.match(report(every.stdout), /State 30: /, name);
    for (const [args, env] of [[[], {}], [[], { EVERYSTATE_EVAL: 'tree' }], [[], { EVERYSTATE_STEP_CACHE: 'off' }], [['-workers', '2'], { EVERYSTATE_PAR_MIN: '1' }]] as [string[], Record<string, string>][]) {
      const r = run(args, env);
      assert.equal(r.status, every.status, `${name} ${args.join(' ')} ${JSON.stringify(env)}`);
      assert.equal(report(r.stdout), report(every.stdout), `${name} ${args.join(' ')} ${JSON.stringify(env)}`);
    }
    // (the steps were known, not evaluated: else this test compares the old path with itself)
    assert.match(run([], { EVERYSTATE_EVAL_STATS: '1' }).stderr, /action property [^\n]*: reads [^\n]* [1-9]\d+ known/, name);
  }
  fs.rmSync(dir, { recursive: true });
});

// The XMLExporter stand-in lists the parameters of an operator as SANY does: an entry for each with its
// name and arity, and in the operator's entry a reference to each, marked Leibniz unless the parameter
// occurs under a prime, ENABLED, UNCHANGED or a temporal operator, also through another operator.
// (What SANY's exporter gives for the same module.)
test('the XMLExporter stand-in lists the parameters of an operator', async () => {
  const fs = await import('node:fs'), os = await import('node:os');
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-xml-'));
  fs.writeFileSync(path.join(dir, 'Leib.tla'), [
    '---- MODULE Leib ----', 'EXTENDS Naturals', 'VARIABLE n', 'Plain(a) == a + 1', "Primed(v) == v' >= v", "En(v) == ENABLED (n' = v)", 'Via(w) == Primed(w)',
    'Box(p) == [](p > 0)', "Two(a, b) == a = b'", "Hi(F(_), x) == F(x)'", 'Apply(F(_), x) == F(x)', 'Init == n = 0', "Next == n' = n", '====', ''].join('\n'));
  const r = spawnSync(bin, ['java', '-cp', '_', 'tla2sany.xml.XMLExporter', '-o', '-I', '.', 'Leib.tla'], { cwd: dir, encoding: 'utf8' });
  assert.equal(r.status, 0);
  const formal = new Map([...r.stdout.matchAll(/<entry><UID>(\d+)<\/UID><FormalParamNode><level>0<\/level><uniquename>([^<]*)<\/uniquename><arity>(\d+)<\/arity><\/FormalParamNode><\/entry>/g)].map(m => [m[1], `${m[2]}/${m[3]}`]));
  const params = (op: string) => {
    const body = new RegExp(`<UserDefinedOpKind><level>\\d</level><uniquename>${op}</uniquename><arity>(\\d+)</arity>(.*?)</UserDefinedOpKind>`).exec(r.stdout)!;
    return [body[1], ...[...body[2].matchAll(/<leibnizparam><FormalParamNodeRef><UID>(\d+)<\/UID><\/FormalParamNodeRef>(<leibniz\/>)?<\/leibnizparam>/g)].map(m => formal.get(m[1]) + (m[2] ? ' leibniz' : ''))];
  };
  assert.deepEqual(params('Plain'), ['1', 'a/0 leibniz']);
  assert.deepEqual(params('Primed'), ['1', 'v/0']);
  assert.deepEqual(params('En'), ['1', 'v/0']);
  assert.deepEqual(params('Via'), ['1', 'w/0']);
  assert.deepEqual(params('Box'), ['1', 'p/0']);
  assert.deepEqual(params('Two'), ['2', 'a/0 leibniz', 'b/0']);
  assert.deepEqual(params('Hi'), ['2', 'F/1', 'x/0']);
  assert.deepEqual(params('Apply'), ['2', 'F/1 leibniz', 'x/0 leibniz']);
  assert.match(r.stdout, /<uniquename>Init<\/uniquename><arity>0<\/arity><params\/><\/UserDefinedOpKind>/);
  fs.rmSync(dir, { recursive: true });
});

// SANY reads a module from top to bottom: a name can be used only after its declaration or definition,
// or after a RECURSIVE declaration of it; the same within a LET. (TLC's verdict and position for each.)
test('a name used before the module has it is an unknown operator, as in SANY', async () => {
  const fs = await import('node:fs'), os = await import('node:os');
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-order-'));
  const tail = "Init == x = 0\nNext == UNCHANGED x";
  const cases: [string, string, string | null][] = [
    ['Later', `VARIABLE x\nA == B + 1\nB == 1\n${tail}`, "line 4, col 6 to line 4, col 6 of module Later\n\nUnknown operator: `B'."],
    ['InLet', `VARIABLE x\nY == LET a == b + 1\n         b == 1 IN a\n${tail}`, "line 4, col 15 to line 4, col 15 of module InLet\n\nUnknown operator: `b'."],
    ['Self', `VARIABLE x\nF(n) == IF n = 0 THEN 0 ELSE F(n-1)\n${tail}`, "line 4, col 30 to line 4, col 30 of module Self\n\nUnknown operator: `F'."],
    ['BeforeRec', `VARIABLE x\nG(n) == F(n) + 1\nRECURSIVE F(_)\nF(n) == IF n = 0 THEN 0 ELSE F(n-1)\n${tail}`, "line 4, col 9 to line 4, col 9 of module BeforeRec\n\nUnknown operator: `F'."],
    ['Var', `A == x + 1\nVARIABLE x\n${tail}`, "line 3, col 6 to line 3, col 6 of module Var\n\nUnknown operator: `x'."],
    ['LetSelf', `VARIABLE x\nZ == LET h(n) == IF n = 0 THEN 0 ELSE h(n-1) IN h(2)\n${tail}`, "line 4, col 39 to line 4, col 39 of module LetSelf\n\nUnknown operator: `h'."],
    ['Assume', `VARIABLE x\nASSUME C > 0\nC == 1\n${tail}`, "line 4, col 8 to line 4, col 8 of module Assume\n\nUnknown operator: `C'."],
    // allowed: RECURSIVE before the use, recursive functions, an operator of an extended module used before an instance brings it again
    ['Rec', `VARIABLE x\nRECURSIVE F(_)\nG(n) == F(n) + 1\nF(n) == IF n = 0 THEN 0 ELSE G(n-1)\n${tail}`, null],
    ['Fn', `VARIABLE x\nf[n \\in 0..3] == IF n = 0 THEN 0 ELSE f[n-1]\nY == LET g[n \\in 0..3] == IF n = 0 THEN 0 ELSE g[n-1] IN g[2]\n${tail}`, null],
    ['LetRec', `VARIABLE x\nY == LET RECURSIVE h(_)\n         k(n) == h(n)\n         h(n) == IF n = 0 THEN 0 ELSE k(n-1) IN h(2)\n${tail}`, null],
    ['Again', `VARIABLE x\nS == 1 .. 2\nINSTANCE Sequences\n${tail}`, null],
  ];
  for (const [name, body, said] of cases) {
    fs.writeFileSync(path.join(dir, name + '.tla'), `---- MODULE ${name} ----\nEXTENDS Naturals\n${body}\n====\n`);
    fs.writeFileSync(path.join(dir, name + '.cfg'), 'INIT Init\nNEXT Next\n');
    const r = spawnSync(bin, [name + '.tla'], { cwd: dir, encoding: 'utf8' });
    if (said === null) assert.equal(r.status, 0, `${name}: ${r.stdout}`);
    else assert.ok(r.status === 150 && r.stdout.includes(said), `${name}: ${r.stdout}`);
  }
  fs.rmSync(dir, { recursive: true });
});

// Recursive operators are compiled as functions. The depth of the recursion is counted as the tree-walker
// counts it, so that a definition that does not terminate is reported the same way under every setting
// (TLC ends with a StackOverflowError of the Java machine), and one near the limit gets the same answer.
test('recursive operators: the depth limit and what the step cache keeps', async () => {
  const fs = await import('node:fs'), os = await import('node:os');
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-recursive-'));
  const D = 'RECURSIVE D(_)\nD(k) == IF k = 0 THEN 0 ELSE 1 + D(k - 1)\n';
  const specs: Record<string, string> = {
    Loop: 'RECURSIVE Loop(_)\nLoop(k) == Loop(k + 1)\nInv == x < 2 \\/ Loop(x) = 0',
    Deep: D + 'Inv == D(5950 + x) = 5950 + x',
    Limit: D + 'Inv == D(5997 + x) = 5997 + x',
    LimitInside: D + 'Id(v) == v\nInv == Id(Id(D(5995 + x))) = 5995 + x',
  };
  const SETTINGS = [[[], {}], [[], { EVERYSTATE_EVAL: 'tree' }], [[], { EVERYSTATE_STEP_CACHE: 'off' }], [['-workers', '2'], { EVERYSTATE_PAR_MIN: '1' }]] as [string[], Record<string, string>][];
  const run = (name: string, args: string[] = [], env: Record<string, string> = {}) => spawnSync(bin, [...args, name + '.tla'], { cwd: dir, encoding: 'utf8', env: { ...process.env, ...env } });
  const report = (out: string) => out.slice(out.indexOf('Error:'), out.lastIndexOf('The depth of'));
  for (const [name, defs] of Object.entries(specs)) {
    fs.writeFileSync(path.join(dir, name + '.tla'), `---- MODULE ${name} ----\nEXTENDS Naturals\nVARIABLE x\n${defs}\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1\n====\n`);
    fs.writeFileSync(path.join(dir, name + '.cfg'), 'INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n');
    const tree = run(name, [], { EVERYSTATE_EVAL: 'tree' });
    for (const [args, env] of SETTINGS) {
      const r = run(name, args, env), label = `${name} ${args.join(' ')} ${JSON.stringify(env)}`;
      assert.equal(r.status, tree.status, label);
      assert.equal(report(r.stdout), report(tree.stdout), label);
    }
    if (name === 'Deep') assert.equal(tree.status, 0, tree.stdout);
    if (name === 'Loop') {
      assert.equal(tree.status, 255); // (TLC's status for its StackOverflowError)
      assert.match(tree.stdout, /Evaluation of Loop exceeded the maximum recursion depth; the definition is probably non-terminating\./);
    }
  }
  // the recursion is evaluated by compiled code, and its reads are recorded: steps are kept and found again
  for (const f of ['RecursiveCache.tla', 'RecursiveCache.cfg']) fs.copyFileSync(path.resolve(here, 'regress', f), path.join(dir, f));
  const stats = run('RecursiveCache', [], { EVERYSTATE_EVAL_STATS: '1' }).stderr;
  assert.match(stats, /[1-9]\d* hits [^\n]* [1-9]\d* stored[^\n]* 0 evaluations not cacheable/);
  assert.match(stats, /evaluations: \d+ compiled, 0 by the tree-walker \(not compiled\), 0 redone/);
  fs.rmSync(dir, { recursive: true });
});

// Issue 43: the compiled form of an invariant does not evaluate again an invariant listed before it
// (`Inv == TypeOK /\ ...` after TypeOK), in a step or in an initial state. What is reported is what the
// tree-walker reports, which evaluates everything: the invariant TLC names, the same trace, and an error
// in the part that is evaluated.
test('an invariant that names an earlier one is reported as when both are evaluated', async () => {
  const fs = await import('node:fs'), os = await import('node:os');
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-inv-'));
  fs.writeFileSync(path.join(dir, 'Shared.tla'), [
    '---- MODULE Shared ----', 'EXTENDS Naturals', 'VARIABLE f', 'TypeOK == f \\in [0..1 -> 0..2]', 'Inv == TypeOK /\\ f[0] + f[1] < 4', 'Wide == TypeOK /\\ f[0] + f[1] < 5',
    'Loose == f[0] + f[1] < 5', 'Bad == TypeOK /\\ f[f[0] + f[1]] >= 0', 'Init == f = [i \\in 0..1 |-> 0]', "Next == \\E i \\in 0..1 : f[i] < 2 /\\ f' = [f EXCEPT ![i] = @ + 1]",
    'Every == f \\in [0..1 -> 0..2]', 'Stay == UNCHANGED f', '====', ''].join('\n'));
  const run = (model: string, invs: string, env: Record<string, string> = {}, args: string[] = []) => {
    fs.writeFileSync(path.join(dir, 'Shared.cfg'), `${model}\nINVARIANTS ${invs}\nCHECK_DEADLOCK FALSE\n`);
    return spawnSync(bin, [...args, 'Shared.tla'], { cwd: dir, encoding: 'utf8', env: { ...process.env, ...env } });
  };
  // (without the times of day, which differ when a second passes between two runs)
  const report = (out: string) => out.slice(out.indexOf('Error:'), out.lastIndexOf('The depth of')).replace(/\d{4}-\d\d-\d\d \d\d:\d\d:\d\d/g, '');
  const [steps, inits] = ['INIT Init\nNEXT Next', 'INIT Every\nNEXT Stay'];
  // (the first line is TLC's; for an error in an initial state TLC's is the error itself, so none is given)
  const said: [string, string, string | null][] = [
    [steps, 'TypeOK Inv', 'Error: Invariant Inv is violated.'], [steps, 'Inv TypeOK', 'Error: Invariant Inv is violated.'], [inits, 'TypeOK Inv', 'Error: Invariant Inv is violated by the initial state:'],
    [steps, 'TypeOK Bad', 'Error: Evaluating invariant Bad failed.'], [inits, 'TypeOK Bad', null],
  ];
  for (const [model, invs, line] of said) {
    const tree = run(model, invs, { EVERYSTATE_EVAL: 'tree' });
    assert.notEqual(tree.status, 0, invs);
    if (line) assert.equal(tree.stdout.split('\n').find(l => l.startsWith('Error: ')), line, invs);
    for (const [args, env] of [[[], {}], [[], { EVERYSTATE_STEP_CACHE: 'off' }], [['-workers', '2'], { EVERYSTATE_PAR_MIN: '1' }]] as [string[], Record<string, string>][]) {
      const r = run(model, invs, env, args);
      assert.equal(r.status, tree.status, `${invs} ${args.join(' ')} ${JSON.stringify(env)}`);
      assert.equal(report(r.stdout), report(tree.stdout), `${invs} ${args.join(' ')} ${JSON.stringify(env)}`);
    }
  }
  // (TypeOK was not evaluated again: its membership test is handed to the tree-walker each time, and that
  // happens as often with Wide after it as with Loose, which is Wide without TypeOK; twice as often
  // with Wide before it. Else this test compares the old path with itself.)
  const handed = (model: string, invs: string) => Number(/(\d+) fallback expressions/.exec(run(model, invs, { EVERYSTATE_EVAL_STATS: '1' }).stderr)![1]);
  for (const model of [steps, inits]) {
    const once = handed(model, 'TypeOK Loose');
    assert.ok(once > 0, model);
    assert.equal(handed(model, 'TypeOK Wide'), once, model);
    assert.equal(handed(model, 'Wide TypeOK'), 2 * once, model);
  }
  fs.rmSync(dir, { recursive: true });
});

// Issue 60. Every text below is what TLC prints for the same module and configuration.
const p60 = async (body: string, cfg: string, args: string[] = [], env: Record<string, string> = {}, ext = '') => {
  const fs = await import('node:fs'), os = await import('node:os');
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-post-'));
  fs.writeFileSync(path.join(dir, 'P.tla'), `---- MODULE P ----\nEXTENDS Naturals, Sequences, TLC, TLCExt${ext}\n${body}\n====\n`);
  fs.writeFileSync(path.join(dir, 'P.cfg'), cfg);
  const r = spawnSync(bin, [...args, 'P.tla'], { cwd: dir, encoding: 'utf8', env: { ...process.env, ...env } });
  const file = (f: string) => fs.readFileSync(path.join(dir, f), 'utf8');
  return { status: r.status, out: r.stdout, file, done: () => fs.rmSync(dir, { recursive: true, force: true }) };
};
const TWO = "VARIABLES x, y\nInit == x \\in {0, 1} /\\ y = \"a\"\nNext == \\/ x < 5 /\\ x' = x + 1 /\\ y' = y\n        \\/ x < 5 /\\ x' = x + 2 /\\ y' = \"b\"\n";
const LINE = "VARIABLES x, y\nInit == x = 0 /\\ y = \"a\"\nNext == x < 3 /\\ x' = x + 1 /\\ y' = y\nSpec == Init /\\ [][Next]_<<x, y>>\n";
// a state of a counterexample with its position, and an action as TLC's record of it
const S = "S(i, a, b) == <<i, [x |-> a, y |-> b]>>\nAt(n, l, c, d) == [name |-> n, location |-> [beginLine |-> l, beginColumn |-> c, endLine |-> l, endColumn |-> d, module |-> \"P\"]]\n";

// TLC evaluates the POSTCONDITIONs also when the run ends with a violation, once it has printed it, and
// TLCExt!CounterExample is then the behaviour: its states with their positions, its steps with their
// actions, the step that closes a lasso (for stuttering: from the last state to itself). A postcondition
// that does not hold is reported, and the exit status stays that of the violation.
test('a postcondition is evaluated after a violation, with the behaviour as CounterExample', async () => {
  const ring = "VARIABLES x, y\nInit == x = 0 /\\ y = \"a\"\nNext == \\/ x < 2 /\\ x' = x + 1 /\\ y' = y\n        \\/ x = 2 /\\ x' = 1 /\\ y' = \"b\"\nSpec == Init /\\ [][Next]_<<x, y>> /\\ WF_<<x, y>>(Next)\n";
  const INV = 'INIT Init\nNEXT Next\nINVARIANT Inv\nPOSTCONDITION Post\nCHECK_DEADLOCK FALSE\n';
  const LIVE = 'SPECIFICATION Spec\nPROPERTY Prop\nPOSTCONDITION Post\nCHECK_DEADLOCK FALSE\n';
  const false9 = 'Error: Postcondition Post at line 9, col 9 to line 9, col 91 of module P is false.\n';
  const cases: [string, string, string, number, string[]][] = [
    ['an invariant', TWO + S + "Inv == x < 4\nPost == PrintT(<<\"post\", Len(ToTrace(CounterExample)), CounterExample = [state |-> {S(1, 0, \"a\"), S(2, 2, \"b\"), S(3, 4, \"b\")},\n  action |-> {<<S(1, 0, \"a\"), At(\"Next\", 6, 12, 42), S(2, 2, \"b\")>>, <<S(2, 2, \"b\"), At(\"Next\", 6, 12, 42), S(3, 4, \"b\")>>}]>>)",
      INV, 12, ['/\\ y = "b"\n\n<<"post", 3, TRUE>>\n8 states generated, 6 distinct states found, 2 states left on queue.\n']],
    ['the example of the issue', "VARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\nInv == x < 2\nPost == PrintT(ToTrace(CounterExample)) /\\ Len(ToTrace(CounterExample)) = 3",
      INV, 12, ['x = 2\n\n<<[x |-> 0], [x |-> 1], [x |-> 2]>>\n3 states generated, 3 distinct states found, 0 states left on queue.\n']],
    ['a deadlock, and a postcondition that is false', "VARIABLES x, y\nInit == x = 0 /\\ y = \"a\"\nNext == x < 2 /\\ x' = x + 1 /\\ y' = y\nPost == Len(ToTrace(CounterExample)) = 17",
      'INIT Init\nNEXT Next\nPOSTCONDITION Post\n', 11, ['/\\ y = "a"\n\nError: Postcondition Post at line 6, col 9 to line 6, col 41 of module P is false.\n3 states generated, 3 distinct states found, 0 states left on queue.\n']],
    ['a postcondition that cannot be evaluated', TWO + "Inv == x < 4\nPost == Assert(Len(ToTrace(CounterExample)) = 17, \"no\")",
      INV, 12, ['/\\ y = "b"\n\nError: Evaluating postcondition Post at line 8, col 9 to line 8, col 55 of module P failed.\nThe first argument of Assert evaluated to FALSE; the second argument was:\n"no"\n8 states generated']],
    // an action with parameters has their values and names in its record
    ['an action property', "VARIABLES x, y\nInit == x = 0 /\\ y = \"a\"\nA(i, j) == x < 3 /\\ x' = x + i /\\ y' = j\nNext == \\E i \\in {1, 2} : A(i, \"b\")\n" + S + "Prop == [][x' < 2]_<<x, y>>\nPost == PrintT(<<\"post\", CounterExample = [state |-> {S(1, 0, \"a\"), S(2, 2, \"b\")},\n  action |-> {<<S(1, 0, \"a\"), At(\"A\", 5, 12, 40) @@ [context |-> [i |-> 2, j |-> \"b\"], parameters |-> <<\"i\", \"j\">>], S(2, 2, \"b\")>>}]>>)",
      'INIT Init\nNEXT Next\nPROPERTY Prop\nPOSTCONDITION Post\nCHECK_DEADLOCK FALSE\n', 13, ['State 2: <A(2,"b") line 5, col 12 to line 5, col 40 of module P>\n/\\ x = 2\n/\\ y = "b"\n\n<<"post", TRUE>>\n3 states generated']],
    // the states of a lasso are not what the ALIAS makes of them
    ['a lasso', ring + S + "Prop == <>[](x = 2)\nShown == [x |-> x, twice |-> 2 * x]\nPost == PrintT(<<\"post\", CounterExample = [state |-> {S(1, 0, \"a\"), S(2, 1, \"a\"), S(3, 2, \"a\"), S(4, 1, \"b\"), S(5, 2, \"b\")},\n  action |-> {<<S(1, 0, \"a\"), At(\"Next\", 5, 12, 40), S(2, 1, \"a\")>>, <<S(2, 1, \"a\"), At(\"Next\", 5, 12, 40), S(3, 2, \"a\")>>, <<S(3, 2, \"a\"), At(\"Next\", 6, 12, 38), S(4, 1, \"b\")>>,\n    <<S(4, 1, \"b\"), At(\"Next\", 5, 12, 40), S(5, 2, \"b\")>>, <<S(5, 2, \"b\"), At(\"Next\", 6, 12, 38), S(4, 1, \"b\")>>}]>>)",
      'SPECIFICATION Spec\nPROPERTY Prop\nALIAS Shown\nPOSTCONDITION Post\nCHECK_DEADLOCK FALSE\n', 13, ['Back to state 4: <Next line 6, col 12 to line 6, col 38 of module P>\n\n<<"post", TRUE>>\nFinished checking temporal properties']],
    ['stuttering', LINE + S + "Prop == <>(x = 3)\nPost == PrintT(<<\"post\", CounterExample = [state |-> {S(1, 0, \"a\"), S(2, 1, \"a\"), S(3, 2, \"a\")},\n  action |-> {<<S(1, 0, \"a\"), At(\"Next\", 5, 9, 37), S(2, 1, \"a\")>>, <<S(2, 1, \"a\"), At(\"Next\", 5, 9, 37), S(3, 2, \"a\")>>, <<S(3, 2, \"a\"), At(\"Next\", 5, 9, 37), S(3, 2, \"a\")>>}]>>)",
      LIVE, 13, ['State 4: Stuttering\n<<"post", TRUE>>\nFinished checking temporal properties']],
    ['stuttering in the initial state', "VARIABLES x, y\nInit == x = 0 /\\ y = \"a\"\nNext == x > 5 /\\ x' = x + 1 /\\ y' = y\nSpec == Init /\\ [][Next]_<<x, y>>\n" + S + "Prop == <>(x = 3)\nPost == PrintT(<<\"post\", CounterExample = [state |-> {S(1, 0, \"a\")},\n  action |-> {<<S(1, 0, \"a\"), [name |-> \"UnnamedAction\", location |-> [beginLine |-> 0, beginColumn |-> 0, endLine |-> 0, endColumn |-> 0, module |-> \"--TLA+ BUILTINS--\"]], S(1, 0, \"a\")>>}]>>)",
      LIVE, 13, ['State 2: Stuttering\n<<"post", TRUE>>\nFinished checking temporal properties']],
    // ... nor is an initial state that violates
    ['an initial state', TWO + S + "Inv == x < 1\nShown == [x |-> x, twice |-> 2 * x]\nPost == PrintT(<<\"post\", CounterExample = [state |-> {S(1, 1, \"a\")}, action |-> {}]>>)",
      'INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS Shown\nPOSTCONDITION Post\nCHECK_DEADLOCK FALSE\n', 12, ['Error: Invariant Inv is violated by the initial state:\n/\\ x = 1\n', '\n\n<<"post", TRUE>>\n']],
    // ... but the states of a behaviour that ended the search are
    ['an ALIAS', TWO + "Inv == x < 4\nShown == [x |-> x, twice |-> 2 * x, next |-> x']\nPost == PrintT(<<\"post\", ToTrace(CounterExample) = <<[x |-> 0, twice |-> 0, next |-> 2], [x |-> 2, twice |-> 4, next |-> 4], [x |-> 4, twice |-> 8, next |-> 4]>> >>)",
      'INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS Shown\nPOSTCONDITION Post\nCHECK_DEADLOCK FALSE\n', 12, ['/\\ next = 4\n\n<<"post", TRUE>>\n8 states generated']],
    // a deadlock in the state that completes a temporal counterexample: both are reported, each with its postconditions
    ['a deadlock and a temporal property', "VARIABLES x, y\nInit == x = 0 /\\ y = 0\nNext == x < 3 /\\ x' = x + 1 /\\ y' = y\nSpec == Init /\\ [][Next]_<<x, y>>\nProp == [](x = 1 => [](x < 3))\nShown == [x |-> x, twice |-> 2 * x]\nPost == PrintT(<<\"post\", ToTrace(CounterExample)[4]>>) /\\ Len(ToTrace(CounterExample)) = 17",
      'SPECIFICATION Spec\nPROPERTY Prop\nALIAS Shown\nPOSTCONDITION Post\n', 11, ['/\\ twice = 6\n\n<<"post", [x |-> 3, twice |-> 6]>>\n' + false9 + 'Error: Temporal propert', '/\\ twice = 6\n\n<<"post", [x |-> 3, twice |-> 6]>>\n' + false9 + '4 states generated']],
  ];
  for (const [name, body, cfg, status, texts] of cases) {
    const r = await p60(body, cfg);
    assert.equal(r.status, status, name + '\n' + r.out);
    for (const t of texts) assert.ok(r.out.includes(t), name + '\n' + r.out);
    r.done();
  }
});

// The fields of CounterExample print as TLC prints them, `state` first: without a violation, and after one.
// (TLC wraps the long value at 80 columns; the text is compared without the white space.)
test('CounterExample prints its fields in the order of TLC', async () => {
  const body = (limit: number) => `VARIABLE x\nInit == x = 0\nNext == x < 1 /\\ x' = x + 1\nInv == x < ${limit}\nPost == PrintT(CounterExample)`;
  const cfg = 'INIT Init\nNEXT Next\nINVARIANT Inv\nPOSTCONDITION Post\nCHECK_DEADLOCK FALSE\n';
  const clean = await p60(body(2), cfg);
  assert.equal(clean.status, 0, clean.out);
  assert.ok(clean.out.includes('\n[state |-> {}, action |-> {}]\nModel checking completed. No error has been found.\n'), clean.out);
  clean.done();
  const bad = await p60(body(1), cfg);
  assert.equal(bad.status, 12, bad.out);
  const tlc = `[ state |-> {<<1, [x |-> 0]>>, <<2, [x |-> 1]>>},
  action |->
      { << <<1, [x |-> 0]>>,
           [ name |-> "Next",
             location |->
                 [ beginLine |-> 5,
                   beginColumn |-> 9,
                   endLine |-> 5,
                   endColumn |-> 27,
                   module |-> "P" ] ],
           <<2, [x |-> 1]>> >> } ]`;
  assert.ok(bad.out.replace(/\s/g, '').includes('x=1' + tlc.replace(/\s/g, '') + '2statesgenerated'), bad.out);
  bad.done();
});

// In simulation TLC evaluates them after its statistics. With -json nothing is printed in between, and a
// postcondition is evaluated for what it does: here it writes the counterexample to a file, as TLC does.
test('a postcondition after a violation: in simulation, and with -json', async () => {
  const sim = await p60("VARIABLES x, y\nInit == x = 0 /\\ y = \"a\"\nNext == x < 3 /\\ x' = x + 1 /\\ y' = y\nPost == PrintT(<<\"post\", Len(ToTrace(CounterExample))>>) /\\ Len(ToTrace(CounterExample)) = 17",
    'INIT Init\nNEXT Next\nPOSTCONDITION Post\n', ['-simulate', 'num=2', '-depth', '8', '-seed', '1']);
  assert.equal(sim.status, 11, sim.out);
  assert.ok(sim.out.includes('Simulation using seed 1 and aril 0\n<<"post", 4>>\nError: Postcondition Post at line 6, col 9 to line 6, col 93 of module P is false.\nProgress: '), sim.out);
  sim.done();
  for (const args of [[], ['-json']]) {
    const r = await p60("VARIABLE x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1\nInv == x < 2\nPost == JsonSerialize(\"ce.json\", ToTrace(CounterExample))", 'INIT Init\nNEXT Next\nINVARIANT Inv\nPOSTCONDITION Post\nCHECK_DEADLOCK FALSE\n', args, {}, ', Json');
    assert.equal(r.status, 12, r.out);
    assert.equal(r.file('ce.json').trim(), '[{"x":0},{"x":1},{"x":2}]', args.join(' '));
    if (args.length) assert.equal(JSON.parse(r.out).status, 'invariant');
    r.done();
  }
});

// TLCExt!Trace in an ALIAS is the behaviour up to the state that is printed. (In a lasso TLC ends it one
// state early for the states before the one where the cycle starts: here that is the last state.)
test('Trace in an ALIAS is the behaviour up to the state', async () => {
  const r = await p60("VARIABLE x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1\nInv == x < 2\nShown == [x |-> x, len |-> Len(Trace), tr |-> Trace]", 'INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS Shown\nCHECK_DEADLOCK FALSE\n');
  assert.equal(r.status, 12, r.out);
  assert.ok(r.out.includes('State 1: <Initial predicate>\n/\\ x = 0\n/\\ len = 1\n/\\ tr = <<[x |-> 0]>>\n\nState 2: <Next line 5, col 9 to line 5, col 27 of module P>\n/\\ x = 1\n/\\ len = 2\n/\\ tr = <<[x |-> 0], [x |-> 1]>>\n\nState 3: <Next line 5, col 9 to line 5, col 27 of module P>\n/\\ x = 2\n/\\ len = 3\n/\\ tr = <<[x |-> 0], [x |-> 1], [x |-> 2]>>\n\n3 states generated'), r.out);
  r.done();
  const l = await p60(LINE + "Prop == <>(x = 3)\nShown == [x |-> x, len |-> Len(Trace)]", 'SPECIFICATION Spec\nPROPERTY Prop\nALIAS Shown\nCHECK_DEADLOCK FALSE\n');
  assert.equal(l.status, 13, l.out);
  for (const t of ['/\\ x = 0\n/\\ len = 0\n', '/\\ x = 1\n/\\ len = 1\n', '/\\ x = 2\n/\\ len = 3\n\nState 4: Stuttering\n']) assert.ok(l.out.includes(t), l.out);
  l.done();
});

// Where no behaviour leads to the state (a postcondition, an assumption), TLC fails with these words.
test('Trace where there is no state is the error TLC reports', async () => {
  const why = 'failed.\nAttempted to apply the operator overridden by the Java method\npublic static tlc2.value.impl.TupleValue tlc2.module.TLCExt.getTrace(tlc2.tool.impl.Tool,tla2sany.semantic.ExprOrOpArgNode[],tlc2.util.Context,tlc2.tool.TLCState,tlc2.tool.TLCState,int,tlc2.tool.coverage.CostModel) throws java.io.IOException,\nbut it produced the following error:\nIn evaluating TLCExt!Trace, the state is not completely specified yet (variables x, y undefined).\n';
  const small = TWO.replaceAll('x < 5', 'x < 2');
  const post = await p60(small + 'Post == Len(Trace) = 1', 'INIT Init\nNEXT Next\nPOSTCONDITION Post\nCHECK_DEADLOCK FALSE\n');
  assert.equal(post.status, 10, post.out);
  assert.ok(post.out.includes('Error: Evaluating postcondition Post at line 7, col 9 to line 7, col 22 of module P ' + why + '6 states generated, 5 distinct states found, 0 states left on queue.\n'), post.out);
  post.done();
  const assume = await p60(small + 'ASSUME Len(Trace) = 1', 'INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n');
  assert.equal(assume.status, 10, assume.out);
  assert.ok(assume.out.includes('Error: Evaluating assumption line 7, col 8 to line 7, col 21 of module P ' + why), assume.out);
  assume.done();
});

// The value of Trace is the order of the search, and it may be asked for in any state: such a model is
// searched by one worker, which says so when a level would have gone to the others, and the result is
// that of one worker. (The invariant fails unless every state has the behaviour the search found to it.)
test('a specification that reads Trace is searched by one worker', async () => {
  const body = TWO.replaceAll('x < 5', 'x < 40') + "Inv == Trace[Len(Trace)] = [x |-> x, y |-> y] /\\ (Len(Trace) > 1 => Trace[Len(Trace) - 1].x \\in {x - 1, x - 2})";
  const cfg = 'INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n';
  const one = await p60(body, cfg);
  const four = await p60(body, cfg, ['-workers', '4'], { EVERYSTATE_PAR_MIN: '1' });
  const counts = (out: string) => /\d+ states generated, \d+ distinct states found, \d+ states left on queue\./.exec(out)?.[0];
  assert.deepEqual([one.status, four.status], [0, 0], one.out + four.out);
  assert.ok(counts(one.out));
  assert.equal(counts(four.out), counts(one.out));
  assert.ok(four.out.includes('The search continues with 1 worker instead of 4: the specification reads Trace.\n'), four.out);
  one.done();
  four.done();
});

// Issue 49: SUBSET of more than 20 elements and a kSubset too large to enumerate are walked, not built. The
// order is TLC's: subsets by size, those of one size by position in the base (for strings, the order TLC met
// them in), the first bound variable fastest. What is expected here is what TLC 2026.11.06 prints for this
// module and writes with -dump: the values CHOOSE picks, the bindings of the two quantifiers, the trace
// and the states in the order they were found.
test('a set of subsets too large to build is walked in the order of TLC', async () => {
  const fs = await import('node:fs'), os = await import('node:os');
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-walk-'));
  const names = ['zeta', 'alpha', 'mid', 'beta', ...Array.from({ length: 26 }, (_, i) => 's' + i)].map(s => `"${s}"`).join(', ');
  const body = `Names == {${names}}\nFew(s) == 1..8 \\subseteq s /\\ s \\subseteq 1..10\n`
    + "ASSUME PrintT(CHOOSE s \\in SUBSET (1..30) : Cardinality(s) = 3 /\\ 30 \\in s)\nASSUME PrintT(CHOOSE s \\in SUBSET Names : Cardinality(s) = 2 /\\ \"beta\" \\in s)\n"
    + "ASSUME PrintT(CHOOSE s \\in kSubset(10, 1..30) : 5 \\notin s)\nASSUME PrintT(CHOOSE s \\in kSubset(3, 1..300) : 299 \\in s)\n"
    + "ASSUME \\A s \\in kSubset(9, 1..22), i \\in 1..2 : Few(s) => PrintT(<<s, i>>)\nASSUME \\A i \\in 1..2, s \\in kSubset(9, 1..22) : Few(s) => PrintT(<<s, i>>)\n"
    + "VARIABLES x, y\nInit == x \\in SUBSET (1..21) /\\ Cardinality(x) <= 1 /\\ y = 0\nNext == /\\ y = 0 /\\ Cardinality(x) = 0\n        /\\ x' \\in SUBSET (1..21) /\\ Cardinality(x') = 2 /\\ (21 \\in x' \\/ 1 \\in x')\n        /\\ y' = 1\nInv == ~(y = 1 /\\ x = {2, 21})";
  fs.writeFileSync(path.join(dir, 'Walk.tla'), `---- MODULE Walk ----\nEXTENDS Naturals, FiniteSets, FiniteSetsExt, TLC\n${body}\n====\n`);
  fs.writeFileSync(path.join(dir, 'Walk.cfg'), 'INIT Init\nNEXT Next\nINVARIANT Inv\n');
  const [a, b] = ['{1, 2, 3, 4, 5, 6, 7, 8, 9}', '{1, 2, 3, 4, 5, 6, 7, 8, 10}'];
  const printed = ['{1, 2, 30}', '{"zeta", "beta"}', '{1, 2, 3, 4, 6, 7, 8, 9, 10, 11}', '{1, 2, 299}', ...[[a, 1], [b, 1], [a, 2], [b, 2], [a, 1], [a, 2], [b, 1], [b, 2]].map(([s, i]) => `<<${s}, ${i}>>`)];
  const trace = 'Error: Invariant Inv is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\n/\\ x = {}\n/\\ y = 0\n\nState 2: <Next line 13, col 9 to line 15, col 17 of module Walk>\n/\\ x = {2, 21}\n/\\ y = 1\n\n44 states generated, 43 distinct states found, 41 states left on queue.\n';
  const found = ['{}', ...Array.from({ length: 21 }, (_, i) => `{${i + 1}}`), ...Array.from({ length: 20 }, (_, i) => `{1, ${i + 2}}`), '{2, 21}'];
  for (const [args, env] of [[[], {}], [[], { EVERYSTATE_EVAL: 'tree' }], [['-workers', '2'], { EVERYSTATE_PAR_MIN: '1' }]] as [string[], Record<string, string>][]) {
    const r = spawnSync(bin, [...args, '-dump', 'states', 'Walk.tla'], { cwd: dir, encoding: 'utf8', env: { ...process.env, ...env } });
    const label = `${args.join(' ')} ${JSON.stringify(env)}`;
    assert.equal(r.status, 12, label);
    assert.ok(r.stdout.includes('\n' + printed.join('\n') + '\nComputing initial states...\n'), label + '\n' + r.stdout);
    assert.ok(r.stdout.includes(trace), label + '\n' + r.stdout);
    assert.deepEqual([...fs.readFileSync(path.join(dir, 'states.dump'), 'utf8').matchAll(/x = (.*)/g)].map(m => m[1]), found, label);
  }
  fs.rmSync(dir, { recursive: true });
});

// Issue 49: what TLC does not enumerate is refused in its words: a kSubset of more than 2^31 - 1 subsets, or
// one it cannot count in 63 bits; more than a million elements kept of a set that is only walked.
test('a set of subsets that TLC refuses is refused with its message', async () => {
  const fs = await import('node:fs'), os = await import('node:os');
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-limit-'));
  fs.writeFileSync(path.join(dir, 'Limit.cfg'), '');
  const java = 'Attempted to apply the operator overridden by the Java method\npublic static tlc2.value.impl.Value tlc2.module.TLC.RandomElement(tlc2.value.impl.Value),\nbut it produced the following error:\n';
  for (const [e, message] of [
    ['\\E s \\in kSubset(15, 1..40) : 1 \\in s', 'Subset too large.'],
    ['\\E s \\in kSubset(40, 1..100) : 1 \\in s', 'k=40 and n=100'],
    ['(CHOOSE t \\in {s \\in kSubset(5, 1..50) : 1 \\notin s} : 2 \\in t) = {}', 'Attempted to construct a set with too many elements (>1000000).'],
    ['RandomElement(kSubset(15, 1..40)) = {}', java + 'k=15 and n=40'],
  ]) {
    fs.writeFileSync(path.join(dir, 'Limit.tla'), `---- MODULE Limit ----\nEXTENDS Naturals, FiniteSets, FiniteSetsExt, TLC\nASSUME ${e}\n====\n`);
    const r = spawnSync(bin, ['Limit.tla'], { cwd: dir, encoding: 'utf8' });
    assert.equal(r.status, 10, e);
    assert.ok(r.stdout.includes(` of module Limit failed.\n${message}\n`), e + '\n' + r.stdout);
  }
  fs.rmSync(dir, { recursive: true });
});

// Issue 49: RandomElement of a set of subsets that is walked makes the element at the position it draws. That
// is the element it takes from the set built (here through a filter that keeps every subset), after one draw
// as for any set, so a model draws what it drew before sets were walked: the first line is what the release
// before printed for this module, when it built the 2^21 subsets.
test('RandomElement of a walked set of subsets is the element at the position drawn', async () => {
  const fs = await import('node:fs'), os = await import('node:os');
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-random-'));
  fs.writeFileSync(path.join(dir, 'Draw.cfg'), '');
  const drawn = (set: string) => {
    fs.writeFileSync(path.join(dir, 'Draw.tla'), `---- MODULE Draw ----\nEXTENDS Naturals, FiniteSetsExt, TLC\nS == ${set}\nASSUME PrintT(ToString(<<RandomElement(S), RandomElement(S), RandomElement(S), RandomElement(1..1000)>>))\n====\n`);
    const r = spawnSync(bin, ['Draw.tla'], { cwd: dir, encoding: 'utf8' });
    assert.equal(r.status, 0, set + '\n' + r.stdout);
    // (as a string: PrintT breaks a longer value into lines, as TLC does)
    return /^"<<.*>>"$/m.exec(r.stdout)![0];
  };
  assert.equal(drawn('SUBSET (1..21)'), '"<<{1, 5, 7, 12, 13, 15, 19}, {8, 9, 11, 12, 14, 15, 19, 20, 21}, {4, 5, 7, 10, 11, 12, 14, 15, 17, 19, 20}, 490>>"');
  assert.equal(drawn('kSubset(9, 1..22)'), drawn('{s \\in kSubset(9, 1..22) : TRUE}'));
  fs.rmSync(dir, { recursive: true });
});

// Issue 49: compiled code walks a quantifier with several bounds too. It used to ask for the elements of
// every set, so over SUBSET of 21 to 26 elements it built the set the tree-walker walks (2.6 GB for 23), and
// over a larger one the attempt failed and the tree-walker did the evaluation again. The trace is TLC's.
test('compiled code walks a quantifier with several bounds over a set of subsets', async () => {
  const fs = await import('node:fs'), os = await import('node:os');
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-each-'));
  const body = "VARIABLE x\nS == SUBSET (1..30)\nInit == x = 1\nNext == x < 3 /\\ \\E s \\in SUBSET (1..21), i \\in 1..2 : s = {x, x + i} /\\ i = 1 /\\ x' = x + i\n"
    + "Inv == /\\ \\E s \\in S, i \\in 1..2 : s = {x, x + i}\n       /\\ ~(\\A s \\in S, i \\in 1..2 : x + i + 20 \\notin s)\n       /\\ x < 3";
  fs.writeFileSync(path.join(dir, 'Each.tla'), `---- MODULE Each ----\nEXTENDS Naturals, FiniteSets\n${body}\n====\n`);
  fs.writeFileSync(path.join(dir, 'Each.cfg'), 'INIT Init\nNEXT Next\nINVARIANT Inv\n');
  const trace = 'Error: Invariant Inv is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\nx = 1\n\nState 2: <Next line 6, col 9 to line 6, col 92 of module Each>\nx = 2\n\nState 3: <Next line 6, col 9 to line 6, col 92 of module Each>\nx = 3\n\n3 states generated, 3 distinct states found, 0 states left on queue.\n';
  for (const env of [{}, { EVERYSTATE_EVAL: 'tree' }, { EVERYSTATE_STEP_CACHE: 'off' }] as Record<string, string>[]) {
    const r = spawnSync(bin, ['Each.tla'], { cwd: dir, encoding: 'utf8', env: { ...process.env, ...env, EVERYSTATE_EVAL_STATS: '1' } });
    assert.equal(r.status, 12, JSON.stringify(env));
    assert.ok(r.stdout.includes(trace), JSON.stringify(env) + '\n' + r.stdout);
    // (no compiled evaluation gave up on a set it could not build)
    if (env.EVERYSTATE_EVAL !== 'tree') assert.match(r.stderr, /1 of 1 actions and 1 of 1 invariants compiled; [^\n]* 0 redone by the tree-walker after a failed attempt/, JSON.stringify(env));
  }
  fs.rmSync(dir, { recursive: true });
});

// Issues 52 and 53: operators of the bundled community modules that TLC computes in Java. An ASSUME runs one
// expression in a module that extends `ext`; the result is the exit status and what was printed.
const assume = async (ext: string, expr: string, ...args: string[]) => {
  const fs = await import('node:fs'), os = await import('node:os');
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-community-'));
  fs.writeFileSync(path.join(dir, 'T.tla'), `---- MODULE T ----\nEXTENDS Naturals, TLC, ${ext}\nASSUME PrintT(${expr})\n====\n`);
  fs.writeFileSync(path.join(dir, 'T.cfg'), '');
  const r = spawnSync(bin, [...args, 'T.tla'], { cwd: dir, encoding: 'utf8' });
  fs.rmSync(dir, { recursive: true });
  return r;
};

// GraphViz!DotDiGraph names a node by TLC's fingerprint of its value, so the string depends on the polynomial:
// TLC draws one at random unless -fp gives its index. These are the strings of TLC with -fp 0 and -fp 77.
test('DotDiGraph gives the string of TLC for the polynomial of -fp', async () => {
  const graph = String.raw`DotDiGraph([node |-> 0..2, edge |-> {<<i, (i + 1) % 3>> : i \in 0..2}], LAMBDA v : <<"n", v>>, LAMBDA e : e[2] - e[1])`;
  const dot = (a: string, b: string, c: string) => String.raw`"digraph MyGraph {${a}[label=<<\"n\", 0>>];${b}[label=<<\"n\", 1>>];${c}[label=<<\"n\", 2>>];${a}->${b}[label=1];${b}->${c}[label=1];${c}->${a}[label=-2];}"`;
  for (const [args, ids] of [[[], ['-3406341414084290173', '-686636423115914061', '-7115858903467826205']], [['-fp', '0'], ['-3406341414084290173', '-686636423115914061', '-7115858903467826205']],
    [['-fp', '77'], ['-7027248595005161698', '-5857400974037413987', '-8164605589332456']]] as [string[], [string, string, string]][]) {
    const r = await assume('GraphViz', graph, ...args);
    assert.equal(r.status, 0, r.stdout);
    assert.ok(r.stdout.includes(dot(...ids) + '\n'), args.join(' ') + '\n' + r.stdout);
    assert.match(r.stdout, new RegExp(`Model-Checking with fp ${args[1] ?? 0} and seed`));
  }
  // the fingerprint of a model value is the number TLC gave its name: not something to guess
  const r = await assume('GraphViz, TLCExt', 'DotDiGraph([node |-> {TLCModelValue("m")}, edge |-> {}], LAMBDA v : v, LAMBDA e : e)');
  assert.equal(r.status, 10);
  assert.match(r.stdout, /DotDiGraph cannot compute TLC's fingerprint of the model value m/);
});

// TLC computes the positions with a graph layout library. The TLA+ definition (a CHOOSE over all functions
// to [x: Int, y: Int]) used to be evaluated, and failed on the set Int without naming the operator.
test('NodesOfDirectedMultiGraph is an error that names the operator', async () => {
  const r = await assume('SVG', 'NodesOfDirectedMultiGraph({"v1", "v2"}, {<<"v1", "v2">>}, [algo |-> "Sugiyama", view_width |-> 100, view_height |-> 100, layering |-> "LONGEST_PATH", node_width |-> 5, node_height |-> 5])');
  assert.equal(r.status, 10);
  assert.match(r.stdout, /\nSVG!NodesOfDirectedMultiGraph is not supported: /);
});

// The messages of TLC's CBOR override, each with the offset of the item it is about.
test('CBOR refuses what TLC refuses, in its words', async () => {
  for (const [expr, message] of [
    ['FromCBOR(<<130, 130, 1>>)', 'FromCBOR: the input ends inside a CBOR data item at byte 1.'],
    // an empty map needs no byte: the one that is missing is that of the array's third element
    ['FromCBOR(<<131, 24, 1, 160>>)', 'FromCBOR: the input ends inside a CBOR data item at byte 4.'],
    ['FromCBOR(<<1, 2>>)', 'FromCBOR: there are bytes after the first CBOR data item at byte 1.'],
    ['FromCBOR(<<130, 1, 64>>)', 'FromCBOR: a byte string has no TLA+ counterpart at byte 2.'],
    ['FromCBOR(<<159, 1, 255>>)', 'FromCBOR: indefinite-length items are not supported at byte 0.'],
    ['FromCBOR(<<252>>)', 'FromCBOR: the initial byte 0xfc is not well-formed at byte 0.'],
    ['FromCBOR(<<59, 255, 255, 255, 255, 255, 255, 255, 255>>)', "FromCBOR: the integer -18446744073709551616 is outside TLC's range -2147483648..2147483647 at byte 0."],
    ['FromCBOR(<<98, 195, 40>>)', 'FromCBOR: a text string is not valid UTF-8 at byte 0.'],
    ['FromCBOR(<<193, 1>>)', 'FromCBOR: tag 1 has no TLA+ counterpart at byte 0.'],
    ['FromCBOR(<<217, 128, 232, 129, 131, 1, 2, 3>>)', 'FromCBOR: tag 33000 must enclose an array of [key, value] arrays at byte 0.'],
    ['FromCBOR(<<162, 97, 97, 1, 97, 97, 2>>)', 'FromCBOR: the key "a" occurs twice at byte 0.'],
    ['FromCBOR(<<217, 1, 2, 132, 3, 245, 2, 97, 97>>)', 'FromCBOR: TLC cannot compare the elements 3 and TRUE at byte 0.'],
    ['FromCBOR(<<216, 39, 97, 113>>)', 'FromCBOR: the model value q is not defined in the model at byte 0. Declare it in the .cfg or create it with TLCExt!TLCModelValue("q").'],
    ['FromCBOR(<<1, 256>>)', 'The argument of FromCBOR should be a sequence of integers in 0..255, but instead it is:\n<<1, 256>>'],
    ['ToCBOR(<<1, {Nat}>>)', 'ToCBOR cannot encode a special set constant:\nNat'],
    ['ToCBOR([x \\in Nat |-> x])', 'ToCBOR cannot encode a function with the infinite domain:\nNat'],
    ['CBORSerialize(1, 2)', 'The first argument of CBORSerialize should be a string, but instead it is:\n1'],
    ['CBORDeserialize("nope.cbor")', 'CBORDeserialize could not read nope.cbor: the file does not exist.'],
  ] as [string, string][]) {
    const r = await assume('CBOR', expr);
    assert.equal(r.status, 10, expr);
    assert.ok(r.stdout.includes(`of module T failed.\n${message}\n`), expr + '\n' + r.stdout);
  }
});

// An evaluation error ends the search as TLC's ends: the states found before it are counted, with those TLC
// finds when it goes over the successors of the state once more, and the behaviour printed is the one TLC
// prints. The values are TLC's (the specifications: test/regress/cases.mjs, which has the exit statuses).
test('an evaluation error leaves the counts, the depth and the behaviour of TLC', async () => {
  const fs = await import('node:fs'), os = await import('node:os');
  const { cases } = await import('./regress/cases.mjs');
  for (const [name, counts, depth, states, text] of [
    ['constraint-tuple', '7 states generated, 4 distinct states found, 1 states left on queue.', 2, 3, ''],
    ['invariant-function', '7 states generated, 6 distinct states found, 1 states left on queue.', 3, 3, 'Error: Evaluating invariant Inv failed.\nIn applying the function\n'],
    ['action-property-function', '7 states generated, 5 distinct states found, 1 states left on queue.', 3, 3, ''],
    // (TLC cannot print the state whose view it could not compute)
    ['view-function', '7 states generated, 4 distinct states found, 1 states left on queue.', 2, 2, ''],
    ['next-second-action-assert', '16 states generated, 8 distinct states found, 3 states left on queue.', 4, 3, 'Error: The first argument of Assert evaluated to FALSE; the second argument was:\n"boom"\n'],
    ['invariant-initial-state-function', '3 states generated, 3 distinct states found, 3 states left on queue.', 1, 0, 'which is not in its domain.\n\nWhile working on the initial state:\n/\\ x = 0\n/\\ y = 2\n'],
    // (TLC's Java method for TLCGet fails with an exception of its own kind: a general error, in the wrapper)
    ['java-method-tlcget', '12 states generated, 8 distinct states found, 3 states left on queue.', 4, 3, 'Error: TLC threw an unexpected exception.\n'],
    ['property-always-head', '7 states generated, 6 distinct states found, 1 states left on queue.', 3, 3, 'Error: Evaluating invariant TP failed.\nAttempted to apply Head to the empty sequence.\n'],
  ] as [string, string, number, number, string][]) {
    const c = (cases as { name: string; tla: string; cfg: string }[]).find(c => c.name === 'eval-error-' + name)!;
    const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-evalerr-'));
    fs.writeFileSync(path.join(dir, 'M.tla'), c.tla);
    fs.writeFileSync(path.join(dir, 'M.cfg'), c.cfg);
    for (const [workers, env] of [['1', {}], ['4', { EVERYSTATE_PAR_MIN: '1' }]] as [string, Record<string, string>][]) {
      const r = spawnSync(bin, ['-workers', workers, 'M.tla'], { cwd: dir, encoding: 'utf8', env: { ...process.env, ...env } });
      const label = `${name}, ${workers} workers\n${r.stdout}`;
      assert.ok(r.stdout.includes(`\n${counts}\nThe depth of the complete state graph search is ${depth}.\n`), label);
      assert.equal((r.stdout.match(/^State \d+:/gm) ?? []).length, states, label);
      assert.ok(r.stdout.includes(text), label);
    }
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

// What TLC calls the steps of a behaviour (the specifications are those of test/coverage; the lines are
// TLC's). An expression whose first operand is in parentheses begins at the parenthesis, so an action
// `(A) /\ B` does. An operator of a LET is a definition like any other: taken apart and named, with its
// arguments, when they are constants, and one action named after it, where it is applied, when they are not.
test('the steps of a trace are located and named as in TLC: a leading parenthesis, an operator of a LET', () => {
  const dir = path.resolve(here, 'coverage');
  const steps = (out: string) => (out.match(/^State \d+: <.*>$/gm) ?? []).slice(1).map(l => l.replace(/^State \d+: <(.*)>$/, '$1'));
  const paren = [
    'A line 5, col 6 to line 5, col 32', 'B line 6, col 6 to line 6, col 32', 'C line 7, col 6 to line 7, col 39', 'D line 8, col 6 to line 8, col 42',
    'Next line 21, col 30 to line 21, col 39', 'F line 10, col 6 to line 10, col 36', 'G line 11, col 6 to line 12, col 16', 'H line 13, col 9 to line 13, col 35',
    'H line 14, col 10 to line 14, col 36', 'H line 15, col 9 to line 16, col 32', 'I line 17, col 6 to line 17, col 56', 'J line 18, col 6 to line 18, col 74',
    'K line 19, col 6 to line 19, col 66',
  ].map(l => l + ' of module Paren');
  const letop = [
    'Op line 15, col 24 to line 15, col 31', 'Op line 15, col 24 to line 15, col 31', 'M line 8, col 18 to line 8, col 42', 'L(1) line 7, col 18 to line 7, col 50',
    'L(2) line 7, col 18 to line 7, col 50', 'M line 9, col 18 to line 9, col 42', 'K line 12, col 30 to line 12, col 33', 'E(9) line 11, col 27 to line 11, col 55',
    'E(10) line 11, col 27 to line 11, col 55', 'P(0) line 13, col 21 to line 13, col 50', 'Q line 20, col 21 to line 22, col 29', 'R(13) line 24, col 24 to line 24, col 49',
  ].map(l => l + ' of module LetOp');
  for (const [args, env] of [[[], {}], [['-workers', '4'], { EVERYSTATE_PAR_MIN: '1' }], [[], { EVERYSTATE_EVAL: 'tree' }]] as [string[], Record<string, string>][]) {
    const run = (name: string, ...more: string[]) => spawnSync(bin, [...args, ...more, '-config', name + '.cfg', name + '.tla'], { cwd: dir, encoding: 'utf8', env: { ...process.env, ...env } });
    let r = run('Paren');
    assert.deepEqual([r.status, steps(r.stdout)], [255, paren], r.stdout);
    r = run('LetOp');
    assert.deepEqual([r.status, steps(r.stdout)], [12, letop], r.stdout);
    assert.ok(r.stdout.includes('\n44 states generated, 28 distinct states found, 1 states left on queue.\n'), r.stdout);
    // (the model has one behaviour, so the simulator's is the same)
    r = run('Paren', '-simulate', 'num=1', '-seed', '1', '-depth', '20');
    assert.deepEqual([r.status, steps(r.stdout)], [255, paren], r.stdout);
  }
  // -tool and -json name the steps the same way
  const tool = spawnSync(bin, ['-tool', '-config', 'Paren.cfg', 'Paren.tla'], { cwd: dir, encoding: 'utf8' }).stdout;
  assert.ok(tool.includes('@!@!@STARTMSG 2217:4 @!@!@\n3: <B line 6, col 6 to line 6, col 32 of module Paren>\n'), tool);
  const json = JSON.parse(spawnSync(bin, ['-json', '-config', 'LetOp.cfg', 'LetOp.tla'], { cwd: dir, encoding: 'utf8' }).stdout);
  assert.deepEqual(json.trace.slice(1).map((s: { action: string }) => s.action), letop.map(l => l.split(/[ (]/)[0]));
});

// TLCGet("config") and TLCGet("revision") have the fields of TLC's records. `install` is where the program
// is (TLC: its jar); the seed and the fingerprint polynomial are strings, the polynomial that of -fp (TLC's
// value for -fp 5). The time and the date of the revision are those of the TLC build followed (the
// reference TLC gives the same two), so a specification that asks for a TLC of some date or later is checked.
test('TLCGet("config") and TLCGet("revision") have the fields of TLC', async () => {
  const fs = await import('node:fs'), os = await import('node:os');
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-tlcget-'));
  fs.writeFileSync(path.join(dir, 'G.tla'), `---- MODULE G ----
EXTENDS Naturals, TLC
ASSUME PrintT(<<"config", DOMAIN TLCGet("config"), [TLCGet("config") EXCEPT !.install = "?"]>>)
ASSUME PrintT(TLCGet("config").install)
ASSUME PrintT(<<"revision", DOMAIN TLCGet("revision")>>)
ASSUME PrintT(<<"build", TLCGet("revision").tag, TLCGet("revision").count>>)
ASSUME PrintT(<<"built", TLCGet("revision").timestamp, TLCGet("revision").date>>)
VARIABLE x
Init == x = 0
Next == x' = x
====
`);
  fs.writeFileSync(path.join(dir, 'G.cfg'), 'INIT Init\nNEXT Next\n');
  const r = spawnSync(bin, ['-fp', '5', 'G.tla'], { cwd: dir, encoding: 'utf8' });
  assert.equal(r.status, 0, r.stdout);
  assert.ok(r.stdout.includes('<< "config",\n   {"install", "mode", "deadlock", "seed", "fingerprint", "worker"},\n   [ install |-> "?",\n     mode |-> "bfs",\n     deadlock |-> TRUE,\n     seed |-> "0",\n     fingerprint |-> "-2515093551313386284",\n     worker |-> 1 ] >>\n'), r.stdout);
  assert.ok(r.stdout.includes(`\n"${fs.realpathSync(bin)}"\n`), r.stdout);
  assert.ok(r.stdout.includes('<<"revision", {"tag", "count", "timestamp", "date", "calver"}>>\n<<"build", "development", 0>>\n'), r.stdout);
  assert.ok(r.stdout.includes('<<"built", 1794003837, "2026-11-06T22:23:57.662Z">>\n'), r.stdout);
  const sim = spawnSync(bin, ['-simulate', 'num=1', '-depth', '3', '-seed', '1', 'G.tla'], { cwd: dir, encoding: 'utf8' });
  assert.ok(sim.stdout.includes('{ "install",\n     "mode",\n     "deadlock",\n     "seed",\n     "worker",\n     "traces",\n     "depth",\n     "aril",\n     "sched" },\n'), sim.stdout);
  fs.rmSync(dir, { recursive: true, force: true });
});

// What specifications do with TLCGet("config").install: start another check with `java -jar install ...`
// or `java -cp install tlc2.TLC ...`. Where `java` is everystate's stand-in both run the check (the exit
// values are TLC's, started the same way with its jar).
test('a check started with java and TLCGet("config").install runs where java is the stand-in', { skip: process.platform === 'win32' }, async () => {
  const fs = await import('node:fs'), os = await import('node:os');
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-install-'));
  fs.symlinkSync(bin, path.join(dir, 'java'));
  fs.writeFileSync(path.join(dir, 'Child.tla'), "---- MODULE Child ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1\nInv == x < 3\n====\n");
  fs.writeFileSync(path.join(dir, 'Child.cfg'), 'INIT Init\nNEXT Next\nINVARIANT Inv\n');
  fs.writeFileSync(path.join(dir, 'Par.tla'), `---- MODULE Par ----
EXTENDS TLC, IOUtils
I == TLCGet("config").install
ASSUME PrintT(<<"jar", IOExec(<<"java", "-jar", I, "-noTE", "-config", "Child.cfg", "Child.tla">>).exitValue>>)
ASSUME PrintT(<<"cp", IOExec(<<"java", "-cp", I, "tlc2.TLC", "-noTE", "-config", "Child.cfg", "Child.tla">>).exitValue>>)
====
`);
  fs.writeFileSync(path.join(dir, 'Par.cfg'), '');
  const r = spawnSync(bin, ['Par.tla'], { cwd: dir, encoding: 'utf8', env: { ...process.env, PATH: dir + path.delimiter + process.env.PATH } });
  assert.equal(r.status, 0, r.stdout);
  assert.ok(r.stdout.includes('<<"jar", 12>>\n<<"cp", 12>>\n'), r.stdout);
  fs.rmSync(dir, { recursive: true, force: true });
});

// Where TLC says an assumption is: from the parenthesis its first operand is in, and from the bullet of
// a list, also a list of one item (the lines are TLC's).
test('an assumption is located as in TLC: a leading parenthesis, the bullet of a list of one item', async () => {
  const fs = await import('node:fs'), os = await import('node:os');
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-assume-'));
  for (const [text, at] of [
    ['  /\\ (1) = (2)', 'line 3, col 3 to line 3, col 14'],
    ['  \\/ (1) = (2)', 'line 3, col 3 to line 3, col 14'],
    ['  (1) = (2)', 'line 3, col 3 to line 3, col 11'],
    ['  /\\ /\\ (1) = 2', 'line 3, col 3 to line 3, col 15'],
    // (the list ends where its item does, with the parenthesis that closes it)
    ['  /\\ (1 = 2)', 'line 3, col 3 to line 3, col 12'],
    ['  /\\ (/\\ 1 = 2)', 'line 3, col 3 to line 3, col 15'],
    ['  \\/ (1 = 2)', 'line 3, col 3 to line 3, col 12'],
    ['  /\\ 1 = 2\n  /\\ 2 = 2', 'line 3, col 3 to line 4, col 10'],
  ]) {
    fs.writeFileSync(path.join(dir, 'As.tla'), `---- MODULE As ----\nASSUME\n${text}\n====\n`);
    fs.writeFileSync(path.join(dir, 'As.cfg'), '');
    const r = spawnSync(bin, ['As.tla'], { cwd: dir, encoding: 'utf8' });
    assert.ok(r.stdout.includes(`Error: Assumption ${at} of module As is false.\n`), text + '\n' + r.stdout);
  }
  fs.rmSync(dir, { recursive: true, force: true });
});

// A set that TLC cannot count (its size() is an int: 2^31 elements or more) or will not build (a set of
// functions, records or tuples of more than a million elements, built element by element) ends the
// search with TLC's error, status 75 and the counts TLC has by then; the sets used to be built, or
// refused with a text of our own. (The messages, exception classes and counts are those of Java TLC
// 2026.11.06 for these modules; its "nested expressions" and "unable to fingerprint" sections are not printed.)
test('sets that TLC cannot count or will not build: its error, exception class and counts', async () => {
  const fs = await import('node:fs'), os = await import('node:os');
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-huge-'));
  const RT = 'java.lang.RuntimeException', WI = 'util.WrongInvocationException';
  const INT = 'Size of interval value exceeds the maximum representable size (32bits): 0..2147483647.';
  const MANY = 'Attempted to construct a set with too many elements (>1000000).';
  const OVER = 'Overflow when computing the number of elements in';
  const java = (type: string, method: string) => `Attempted to apply the operator overridden by the Java method\npublic static tlc2.value.impl.${type} tlc2.module.${method}(tlc2.value.impl.Value),\nbut it produced the following error:\n`;
  for (const [next, cls, error] of [
    ["x' = IF (0..2147483647) = {} THEN 1 ELSE 2", RT, INT],
    ["x' = {<<y>> : y \\in 0..2147483647}", RT, INT],
    ["x' = IF SUBSET (1..31) = {} THEN 1 ELSE 2", RT, OVER + ':\nSUBSET (1..31)'],
    ["x' = IF SUBSET [a: 1..70000, b: 1..70000] = {} THEN 1 ELSE 2", RT, OVER + ':\n[a: 1..70000, b: 1..70000]'],
    ["x = 0 /\\ \\E y \\in SUBSET ((1..70000) \\X (1..70000)) : x' = 1", RT, OVER + ' (1..70000 \\X 1..70000)'],
    ["x' = CHOOSE y \\in [1..31 -> {0, 1}] : y = y", WI, MANY],
    ["x' = IF \\A y \\in [a: 1..70000, b: 1..70000] : y = y THEN 1 ELSE 2", WI, MANY],
    ["x' = IF [1..2 -> SUBSET (1..31)] = {} THEN 1 ELSE 2", WI, MANY],
    ["x' = Cardinality(0..2147483647)", RT, java('IntValue', 'FiniteSets.Cardinality') + INT],
    ["x' = Cardinality((SUBSET (1..31)) \\cup {})", RT, java('IntValue', 'FiniteSets.Cardinality') + OVER + ':\nSUBSET (1..31)'],
    ["x' = Cardinality((1..70000) \\X (1..70000))", RT, java('IntValue', 'FiniteSets.Cardinality') + OVER + ' (1..70000 \\X 1..70000)'],
    ["x' = Cardinality([1..31 -> {0, 1}] \\ {})", RT, java('IntValue', 'FiniteSets.Cardinality') + MANY],
    ["x' = RandomElement(0..2147483647)", RT, java('Value', 'TLC.RandomElement') + INT],
  ]) {
    fs.writeFileSync(path.join(dir, 'Huge.tla'), `---- MODULE Huge ----\nEXTENDS Naturals, FiniteSets, TLC\nVARIABLE x\nInit == x = 0\nNext == ${next}\n====\n`);
    fs.writeFileSync(path.join(dir, 'Huge.cfg'), 'INIT Init\nNEXT Next\n');
    for (const args of [[], ['-workers', '2']]) {
      const r = spawnSync(bin, [...args, 'Huge.tla'], { cwd: dir, encoding: 'utf8' });
      assert.equal(r.status, 75, next + '\n' + r.stdout);
      assert.ok(r.stdout.includes(`\nError: TLC threw an unexpected exception.\nThis was probably caused by an error in the spec or model.\nSee the User Output or TLC Console for clues to what happened.\nThe exception was a ${cls}\n: ${error}\n`), next + '\n' + r.stdout);
      assert.ok(r.stdout.includes('\nError: The behavior up to this point is:\nState 1: <Initial predicate>\nx = 0\n'), next + '\n' + r.stdout);
      assert.ok(r.stdout.includes('\n1 states generated, 1 distinct states found, 0 states left on queue.\n'), next + '\n' + r.stdout);
    }
  }
  // an interval that TLC can count is drawn from by position, as in TLC, and not built (32 GB)
  fs.writeFileSync(path.join(dir, 'Huge.tla'), `---- MODULE Huge ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = IF RandomElement(1..2147483647) > 0 THEN 1 ELSE 2\n====\n`);
  const r = spawnSync(bin, ['Huge.tla'], { cwd: dir, encoding: 'utf8' });
  assert.equal(r.status, 0, r.stdout);
  assert.ok(r.stdout.includes('\n3 states generated, 2 distinct states found, 0 states left on queue.\n'), r.stdout);
  fs.rmSync(dir, { recursive: true, force: true });
});
