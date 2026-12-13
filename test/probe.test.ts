// Canonical SQLite state graph (`-save-graph`, `everystate probe --build`) and offline
// graph probing (`everystate probe -stats / -inv / -inductive`).
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';

const here = import.meta.dirname;
const bin = path.resolve(here, '../target/release/everystate');

let DatabaseSync: any;
try {
  ({ DatabaseSync } = process.getBuiltinModule('node:sqlite') as any);
} catch {}

const native =
  fs.existsSync(bin) &&
  !/no SQLite state store/.test(spawnSync(bin, ['-store', 'sqlite:x', 'X'], { encoding: 'utf8' }).stdout);
const skip = native
  ? false
  : 'the binary is built without the sqlite feature (cargo build --release --features sqlite)';

function mkTmp(prefix: string): string {
  return fs.mkdtempSync(path.join(os.tmpdir(), `everystate-probe-${prefix}-`));
}

function cli(args: string[], cwd: string) {
  const r = spawnSync(bin, args, { cwd, encoding: 'utf8', timeout: 120_000 });
  return { code: r.status, out: r.stdout, err: r.stderr };
}

const COUNTER_SPEC = `---- MODULE Counter ----
EXTENDS Naturals, Sequences, FiniteSets
VARIABLES x, y, bag, log

Init ==
  /\\ x = 0
  /\\ y = 0
  /\\ bag = {}
  /\\ log = <<>>

Inc ==
  /\\ x < 4
  /\\ x' = x + 1
  /\\ y' = y + 1
  /\\ bag' = bag \\cup {x + 1}
  /\\ log' = Append(log, x + 1)

DeadReset ==
  /\\ x = 99
  /\\ x' = 0
  /\\ y' = 0
  /\\ bag' = {}
  /\\ log' = <<>>

Next == Inc \\/ DeadReset

VacuousNamed == x > 100 => y = 999
====`;

const COUNTER_CFG = `INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
`;

const RICH_TYPES_SPEC = `---- MODULE RichTypes ----
EXTENDS Integers, Sequences, FiniteSets
CONSTANTS m1, m2
VARIABLES num, flag, text, mv, rec, fcnModel, fcnInt, items, seq, emptySeq, emptySet

Init ==
  /\\ num = -5
  /\\ flag = TRUE
  /\\ text = "m1"
  /\\ mv = m1
  /\\ rec = [a |-> 1, b |-> "ok"]
  /\\ fcnModel = [p \\in {m1, m2} |-> IF p = m1 THEN 10 ELSE 20]
  /\\ fcnInt = [k \\in {0, 2} |-> k + 1]
  /\\ items = {1, 2, 3}
  /\\ seq = <<10, 20>>
  /\\ emptySeq = <<>>
  /\\ emptySet = {}

Step ==
  /\\ num < -3
  /\\ num' = num + 1
  /\\ flag' = ~flag
  /\\ text' = "step"
  /\\ mv' = IF mv = m1 THEN m2 ELSE m1
  /\\ rec' = [rec EXCEPT !.a = @ + 1]
  /\\ fcnModel' = [fcnModel EXCEPT ![m1] = @ + 1]
  /\\ fcnInt' = [fcnInt EXCEPT ![0] = @ + 1]
  /\\ items' = items \\cup {num + 10}
  /\\ seq' = Append(seq, num + 10)
  /\\ UNCHANGED <<emptySeq, emptySet>>

Next == Step
====`;

const RICH_TYPES_CFG = `INIT Init
NEXT Next
CONSTANTS
  m1 = m1
  m2 = m2
CHECK_DEADLOCK FALSE
`;

test('probe --build and -save-graph write canonical SQLite schema and indexes', { skip }, () => {
  const dir = mkTmp('schema');
  try {
    fs.writeFileSync(path.join(dir, 'Counter.tla'), COUNTER_SPEC);
    fs.writeFileSync(path.join(dir, 'Counter.cfg'), COUNTER_CFG);
    const db1 = path.join(dir, 'build.db');
    const db2 = path.join(dir, 'save.db');

    const r1 = cli(['probe', '--build', db1, '-json', 'Counter.tla'], dir);
    assert.equal(r1.code, 0, r1.out + r1.err);
    const j1 = JSON.parse(r1.out);
    assert.equal(j1.status, 'ok');
    assert.equal(j1.built, true);
    assert.equal(j1.specName, 'Counter');
    assert.equal(j1.schemaVersion, '1');
    assert.equal(j1.complete, true);
    assert.equal(j1.stateCount, 5);
    assert.equal(j1.initCount, 1);
    assert.equal(j1.edgeCount, 4);

    // Rebuilding over an existing file overwrites cleanly.
    const r1b = cli(['probe', '--build', db1, '-json', 'Counter.tla'], dir);
    assert.equal(r1b.code, 0, r1b.out + r1b.err);
    assert.equal(JSON.parse(r1b.out).stateCount, 5);

    // Normal TLC run with -save-graph preserves normal exit and writes the same graph.
    const r2 = cli(['-save-graph', db2, '-json', 'Counter.tla'], dir);
    assert.equal(r2.code, 0, r2.out + r2.err);
    const j2 = JSON.parse(r2.out);
    assert.equal(j2.status, 'ok');
    assert.equal(j2.distinct, 5);
    assert.ok(fs.existsSync(db2));

    if (DatabaseSync) {
      for (const dbPath of [db1, db2]) {
        const q = new DatabaseSync(dbPath, { readOnly: true });
        const meta = Object.fromEntries(
          (q.prepare('SELECT key, value FROM meta').all() as Array<{ key: string; value: string }>).map(r => [r.key, r.value])
        );
        assert.equal(meta.schema_version, '1');
        assert.equal(meta.spec_name, 'Counter');
        assert.equal(meta.complete, '1');
        assert.equal(meta.state_count, '5');
        assert.equal(meta.edge_count, '4');
        assert.equal(meta.init_count, '1');
        assert.ok(meta.created_at.length > 0);

        const vars = q.prepare('SELECT idx, name FROM vars ORDER BY idx').all() as Array<{ idx: number; name: string }>;
        assert.deepEqual(vars.map(v => v.name).sort(), ['bag', 'log', 'x', 'y']);

        const actions = q.prepare('SELECT idx, name FROM actions ORDER BY idx').all() as Array<{ idx: number; name: string }>;
        assert.deepEqual(actions.map(a => a.name), ['Inc', 'DeadReset']);

        // External SQL queryability via json_extract on states.state_json
        const extracted = q
          .prepare("SELECT id, depth, json_extract(state_json, '$.x') AS xv FROM states ORDER BY id")
          .all() as Array<{ id: number; depth: number; xv: number }>;
        assert.deepEqual(extracted.map(r => [r.id, r.depth, r.xv]), [
          [0, 0, 0],
          [1, 1, 1],
          [2, 2, 2],
          [3, 3, 3],
          [4, 4, 4],
        ]);

        const edges = q.prepare('SELECT src, dst, act FROM edges ORDER BY src').all() as Array<{ src: number; dst: number; act: number }>;
        assert.equal(edges.length, 4);
        assert.deepEqual({ ...edges[0] }, { src: 0, dst: 1, act: 0 });

        const idxNames = (q.prepare("SELECT name FROM sqlite_master WHERE type='index'").all() as Array<{ name: string }>).map(r => r.name);
        assert.ok(idxNames.includes('idx_edges_src'));
        assert.ok(idxNames.includes('idx_edges_dst'));
        q.close();
      }
    }
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('probe -stats computes scalar bounds, distinct counts, set/seq cardinalities, and dead actions', { skip }, () => {
  const dir = mkTmp('stats');
  try {
    fs.writeFileSync(path.join(dir, 'Counter.tla'), COUNTER_SPEC);
    fs.writeFileSync(path.join(dir, 'Counter.cfg'), COUNTER_CFG);
    const db = path.join(dir, 'counter.db');
    assert.equal(cli(['probe', '--build', db, 'Counter.tla'], dir).code, 0);

    // Works standalone without SPEC.tla and with SPEC.tla
    for (const args of [
      ['probe', '-stats', '-json', db],
      ['probe', '-stats', '-json', db, 'Counter.tla'],
    ]) {
      const r = cli(args, dir);
      assert.equal(r.code, 0, r.out + r.err);
      const j = JSON.parse(r.out);
      assert.equal(j.status, 'ok');
      const st = j.stats;
      assert.equal(st.stateCount, 5);
      assert.equal(st.initCount, 1);
      assert.equal(st.edgeCount, 4);
      assert.equal(st.maxDepth, 4);
      assert.equal(st.terminalStateCount, 1);
      assert.deepEqual(st.deadActions, ['DeadReset']);

      const incAct = st.actions.find((a: any) => a.name === 'Inc');
      assert.equal(incAct.transitions, 4);
      assert.equal(incAct.dead, false);

      const xVar = st.variables.find((v: any) => v.name === 'x');
      assert.equal(xVar.intMin, 0);
      assert.equal(xVar.intMax, 4);
      assert.equal(xVar.distinctValues, 5);

      const bagVar = st.variables.find((v: any) => v.name === 'bag');
      assert.equal(bagVar.maxSetCardinality, 4);
      assert.equal(bagVar.distinctValues, 5);

      const logVar = st.variables.find((v: any) => v.name === 'log');
      assert.equal(logVar.maxSeqCardinality, 4);
      assert.equal(logVar.distinctValues, 5);
    }
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('probe -inv screens multiple candidate invariants in one pass with vacuity and shortest BFS traces', { skip }, () => {
  const dir = mkTmp('inv');
  try {
    fs.writeFileSync(path.join(dir, 'Counter.tla'), COUNTER_SPEC);
    fs.writeFileSync(path.join(dir, 'Counter.cfg'), COUNTER_CFG);
    const db = path.join(dir, 'counter.db');
    assert.equal(cli(['probe', '--build', db, 'Counter.tla'], dir).code, 0);

    // Batch screen: true invariant, false invariant, vacuous implication, vacuous named def, constant
    const r = cli(
      [
        'probe',
        '-inv', 'x = y /\\ Cardinality(bag) = x /\\ Len(log) = x',
        '-inv', 'x < 2',
        '-inv', 'x > 50 => y = 0',
        '-inv', 'VacuousNamed',
        '-inv', '1 + 1 = 2',
        '-json',
        db,
        'Counter.tla',
      ],
      dir
    );
    // Exit code 12 because `x < 2` failed
    assert.equal(r.code, 12, r.out + r.err);
    const j = JSON.parse(r.out);
    assert.equal(j.status, 'violated');
    assert.equal(j.invariants.length, 5);

    // 1. True invariant
    const invTrue = j.invariants[0];
    assert.equal(invTrue.holds, true);
    assert.equal(invTrue.statesChecked, 5);
    assert.equal(invTrue.violationCount, 0);
    assert.equal(invTrue.vacuous, false);

    // 2. False invariant: violated at x = 2, 3, 4 (3 violations); shortest BFS trace ends at x = 2 (3 states: 0->1->2)
    const invFalse = j.invariants[1];
    assert.equal(invFalse.holds, false);
    assert.equal(invFalse.statesChecked, 5);
    assert.equal(invFalse.violationCount, 3);
    assert.equal(invFalse.vacuous, false);
    assert.equal(invFalse.counterexample.length, 3);
    assert.equal(invFalse.counterexample[0].action, null);
    assert.equal(invFalse.counterexample[0].state.x, 0);
    assert.equal(invFalse.counterexample[1].action, 'Inc');
    assert.equal(invFalse.counterexample[1].state.x, 1);
    assert.equal(invFalse.counterexample[2].action, 'Inc');
    assert.equal(invFalse.counterexample[2].state.x, 2);

    // 3. Vacuous implication
    const invVacImp = j.invariants[2];
    assert.equal(invVacImp.holds, true);
    assert.equal(invVacImp.vacuous, true);
    assert.match(invVacImp.vacuityReason, /antecedent/i);

    // 4. Vacuous named implication
    const invVacNamed = j.invariants[3];
    assert.equal(invVacNamed.holds, true);
    assert.equal(invVacNamed.vacuous, true);
    assert.match(invVacNamed.vacuityReason, /antecedent/i);

    // 5. Trivially constant expression
    const invConst = j.invariants[4];
    assert.equal(invConst.holds, true);
    assert.equal(invConst.vacuous, true);
    assert.match(invConst.vacuityReason, /constant/i);

    // When all invariants hold, exit status is 0
    const rOk = cli(['probe', '-inv', 'x = y', '-json', db, 'Counter.tla'], dir);
    assert.equal(rOk.code, 0, rOk.out + rOk.err);
    assert.equal(JSON.parse(rOk.out).status, 'ok');
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('probe -inductive checks Init, consecution on graph, and frontier Next CTIs', { skip }, () => {
  const dir = mkTmp('inductive');
  try {
    fs.writeFileSync(path.join(dir, 'Counter.tla'), COUNTER_SPEC);
    fs.writeFileSync(path.join(dir, 'Counter.cfg'), COUNTER_CFG);
    const fullDb = path.join(dir, 'full.db');
    const partialDb = path.join(dir, 'partial.db');

    assert.equal(cli(['probe', '--build', fullDb, 'Counter.tla'], dir).code, 0);
    // Truncated graph: level <= 3 (x = 0, 1, 2; x = 2 is unexpanded frontier)
    const rPartial = cli(['probe', '--build', partialDb, '-max-depth', '3', '-json', 'Counter.tla'], dir);
    assert.equal(rPartial.code, 0, rPartial.out + rPartial.err);
    const jPartial = JSON.parse(rPartial.out);
    assert.equal(jPartial.complete, false);
    assert.equal(jPartial.stateCount, 3);

    // Inductive on full graph -> exit 0
    const rOk = cli(['probe', '-inductive', 'x = y', '-json', fullDb, 'Counter.tla'], dir);
    assert.equal(rOk.code, 0, rOk.out + rOk.err);
    const jOk = JSON.parse(rOk.out);
    assert.equal(jOk.status, 'ok');
    assert.equal(jOk.inductive[0].holdsOnInit, true);
    assert.equal(jOk.inductive[0].holdsOnReachable, true);
    assert.equal(jOk.inductive[0].consecutionOnGraph, true);
    assert.equal(jOk.inductive[0].inductiveOnGraph, true);

    // Non-inductive candidates on full graph: one fails consecution, one fails init
    const rBad = cli(
      ['probe', '-inductive', 'x <= 2', '-inductive', 'x >= 1', '-json', fullDb, 'Counter.tla'],
      dir
    );
    assert.equal(rBad.code, 12, rBad.out + rBad.err);
    const jBad = JSON.parse(rBad.out);
    assert.equal(jBad.status, 'violated');

    const failCons = jBad.inductive[0];
    assert.equal(failCons.holdsOnInit, true);
    assert.equal(failCons.consecutionOnGraph, false);
    assert.equal(failCons.inductiveOnGraph, false);
    assert.equal(failCons.cti.action, 'Inc');
    assert.equal(failCons.cti.preState.x, 2);
    assert.equal(failCons.cti.postState.x, 3);

    const failInit = jBad.inductive[1];
    assert.equal(failInit.holdsOnInit, false);
    assert.equal(failInit.consecutionOnGraph, true);
    assert.equal(failInit.inductiveOnGraph, false);
    assert.equal(failInit.failingInit.state.x, 0);

    // Partial graph (x = 0, 1, 2): `x <= 2` holds on all saved states, but live Next on frontier catches CTI 2 -> 3
    const rFrontier = cli(['probe', '-inductive', 'x <= 2', '-json', partialDb, 'Counter.tla'], dir);
    assert.equal(rFrontier.code, 12, rFrontier.out + rFrontier.err);
    const jFrontier = JSON.parse(rFrontier.out);
    assert.equal(jFrontier.inductive[0].holdsOnInit, true);
    assert.equal(jFrontier.inductive[0].holdsOnReachable, true);
    assert.equal(jFrontier.inductive[0].consecutionOnGraph, false);
    assert.equal(jFrontier.inductive[0].inductiveOnGraph, false);
    assert.equal(jFrontier.inductive[0].cti.action, 'Inc');
    assert.equal(jFrontier.inductive[0].cti.preState.x, 2);
    assert.equal(jFrontier.inductive[0].cti.postState.x, 3);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('probe preserves fidelity of all TLA+ value types across processes via canonical state_json', { skip }, () => {
  const dir = mkTmp('rich-types');
  try {
    fs.writeFileSync(path.join(dir, 'RichTypes.tla'), RICH_TYPES_SPEC);
    fs.writeFileSync(path.join(dir, 'RichTypes.cfg'), RICH_TYPES_CFG);
    const db = path.join(dir, 'rich.db');

    // Process 1: build and save SQLite state graph
    const build = cli(['probe', '--build', db, '-json', 'RichTypes.tla'], dir);
    assert.equal(build.code, 0, build.out + build.err);
    const jb = JSON.parse(build.out);
    assert.equal(jb.stateCount, 3);
    assert.equal(jb.edgeCount, 2);

    // Process 2: fresh process decodes state_json -> eval::State and evaluates type-sensitive TLA+ invariants
    const probe = cli(
      [
        'probe',
        '-stats',
        '-inv', 'num \\in -5..-3 /\\ flag \\in BOOLEAN',
        '-inv', 'mv \\in {m1, m2} /\\ text \\in {"m1", "step"} /\\ text /= mv',
        '-inv', 'rec.b = "ok" /\\ rec.a = num + 6',
        '-inv', 'DOMAIN fcnModel = {m1, m2} /\\ fcnModel[m2] = 20 /\\ fcnModel[m1] = num + 15',
        '-inv', 'DOMAIN fcnInt = {0, 2} /\\ fcnInt[2] = 3 /\\ fcnInt[0] = num + 6',
        '-inv', '1 \\in items /\\ Cardinality(items) >= 3',
        '-inv', 'Len(seq) >= 2 /\\ seq[1] = 10 /\\ seq[2] = 20',
        '-inv', 'emptySeq = <<>> /\\ Len(emptySeq) = 0 /\\ emptySet = {} /\\ Cardinality(emptySet) = 0',
        '-inductive', 'DOMAIN fcnModel = {m1, m2} /\\ rec.a = fcnInt[0]',
        '-json',
        db,
        'RichTypes.tla',
      ],
      dir
    );
    assert.equal(probe.code, 0, probe.out + probe.err);
    const jp = JSON.parse(probe.out);
    assert.equal(jp.status, 'ok');
    assert.equal(jp.invariants.length, 8);
    for (const inv of jp.invariants) {
      assert.equal(inv.holds, true, `expected true: ${inv.expr}`);
      assert.equal(inv.vacuous, false, `expected non-vacuous: ${inv.expr}`);
    }
    assert.equal(jp.inductive[0].inductiveOnGraph, true);

    const numVar = jp.stats.variables.find((v: any) => v.name === 'num');
    assert.equal(numVar.intMin, -5);
    assert.equal(numVar.intMax, -3);
    const fcnVar = jp.stats.variables.find((v: any) => v.name === 'fcnModel');
    assert.equal(fcnVar.maxFcnCardinality, 2);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('probe reports clean errors for missing DB, bad expressions, and action-level predicates', { skip }, () => {
  const dir = mkTmp('errors');
  try {
    fs.writeFileSync(path.join(dir, 'Counter.tla'), COUNTER_SPEC);
    fs.writeFileSync(path.join(dir, 'Counter.cfg'), COUNTER_CFG);
    const db = path.join(dir, 'counter.db');
    assert.equal(cli(['probe', '--build', db, 'Counter.tla'], dir).code, 0);

    const missing = path.join(dir, 'does-not-exist.db');
    const rMiss = cli(['probe', '-stats', '-json', missing], dir);
    assert.equal(rMiss.code, 151);
    assert.equal(fs.existsSync(missing), false);

    const rParse = cli(['probe', '-inv', 'x +', '-json', db, 'Counter.tla'], dir);
    assert.equal(rParse.code, 150);

    const rAction = cli(['probe', '-inv', "x' = x", '-json', db, 'Counter.tla'], dir);
    assert.equal(rAction.code, 150);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('probe verifies semantic digest and rejects stale graphs unless --force or --ignore-digest is passed', { skip }, () => {
  const dir = mkTmp('digest');
  try {
    fs.writeFileSync(path.join(dir, 'Counter.tla'), COUNTER_SPEC);
    fs.writeFileSync(path.join(dir, 'Counter.cfg'), COUNTER_CFG);
    const db = path.join(dir, 'counter.db');
    const savedDb = path.join(dir, 'saved.db');

    assert.equal(cli(['probe', '--build', db, 'Counter.tla'], dir).code, 0);
    assert.equal(cli(['-save-graph', savedDb, 'Counter.tla'], dir).code, 0);

    // Matching spec works cleanly on both probe --build and -save-graph databases.
    assert.equal(cli(['probe', '-inv', 'x = y', '-json', db, 'Counter.tla'], dir).code, 0);
    assert.equal(cli(['probe', '-inv', 'x = y', '-json', savedDb, 'Counter.tla'], dir).code, 0);

    // Modify Counter.tla (keep same variable set so only semantic digest catches staleness).
    fs.writeFileSync(path.join(dir, 'Counter.tla'), COUNTER_SPEC.replace('x < 4', 'x < 5'));

    // Stale graph must be rejected cleanly with exit 151.
    const rStaleInv = cli(['probe', '-inv', 'x = y', '-json', db, 'Counter.tla'], dir);
    assert.equal(rStaleInv.code, 151, rStaleInv.out + rStaleInv.err);
    assert.match(rStaleInv.out, /digest|stale|mismatch/i);

    const rStaleStats = cli(['probe', '-stats', '-json', db, 'Counter.tla'], dir);
    assert.equal(rStaleStats.code, 151, rStaleStats.out + rStaleStats.err);
    assert.match(rStaleStats.out, /digest|stale|mismatch/i);

    // Explicit --ignore-digest and --force bypass the digest check.
    assert.equal(cli(['probe', '--ignore-digest', '-inv', 'x = y', '-json', db, 'Counter.tla'], dir).code, 0);
    assert.equal(cli(['probe', '--force', '-inv', 'x = y', '-json', db, 'Counter.tla'], dir).code, 0);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('probe --build and -save-graph refuse to overwrite non-everystate SQLite databases', { skip }, () => {
  if (!DatabaseSync) return;
  const dir = mkTmp('ownership');
  try {
    fs.writeFileSync(path.join(dir, 'Counter.tla'), COUNTER_SPEC);
    fs.writeFileSync(path.join(dir, 'Counter.cfg'), COUNTER_CFG);
    const foreignDb = path.join(dir, 'foreign.db');

    const db = new DatabaseSync(foreignDb);
    db.exec('CREATE TABLE users (id INTEGER PRIMARY KEY, name TEXT); INSERT INTO users VALUES (1, \'alice\');');
    db.close();

    // probe --build must refuse to clobber foreign.db
    const rBuild = cli(['probe', '--build', foreignDb, '-json', 'Counter.tla'], dir);
    assert.equal(rBuild.code, 151, rBuild.out + rBuild.err);
    assert.match(rBuild.out, /refusing|everystate/i);

    // everystate -save-graph must also refuse and exit non-zero
    const rSave = cli(['-save-graph', foreignDb, '-json', 'Counter.tla'], dir);
    assert.notEqual(rSave.code, 0, rSave.out + rSave.err);

    // Verify foreign.db contents remain untouched
    const check = new DatabaseSync(foreignDb, { readOnly: true });
    const rows = check.prepare('SELECT id, name FROM users').all() as Array<{ id: number; name: string }>;
    assert.deepEqual(rows.map(r => ({ id: r.id, name: r.name })), [{ id: 1, name: 'alice' }]);
    check.close();
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('probe -stats distinguishes unexpanded frontier states from true terminal states and clarifies -inductive help', { skip }, () => {
  const dir = mkTmp('frontier');
  try {
    fs.writeFileSync(path.join(dir, 'Counter.tla'), COUNTER_SPEC);
    fs.writeFileSync(path.join(dir, 'Counter.cfg'), COUNTER_CFG);
    const partialDb = path.join(dir, 'partial.db');
    const fullDb = path.join(dir, 'full.db');

    assert.equal(cli(['probe', '--build', partialDb, '-max-depth', '3', 'Counter.tla'], dir).code, 0);
    assert.equal(cli(['probe', '--build', fullDb, 'Counter.tla'], dir).code, 0);

    // On partial graph (x = 0, 1, 2): x = 2 is an unexpanded frontier state, NOT terminal!
    const rPartial = cli(['probe', '-stats', '-json', partialDb], dir);
    assert.equal(rPartial.code, 0, rPartial.out + rPartial.err);
    const stPartial = JSON.parse(rPartial.out).stats;
    assert.equal(stPartial.stateCount, 3);
    assert.equal(stPartial.terminalStateCount, 0);
    assert.equal(stPartial.frontierStateCount, 1);
    assert.equal(stPartial.expandedStateCount, 2);

    // On full graph (x = 0..4): x = 4 was expanded and has 0 successors -> terminalStateCount = 1, frontier = 0.
    const rFull = cli(['probe', '-stats', '-json', fullDb], dir);
    assert.equal(rFull.code, 0, rFull.out + rFull.err);
    const stFull = JSON.parse(rFull.out).stats;
    assert.equal(stFull.terminalStateCount, 1);
    assert.equal(stFull.frontierStateCount, 0);
    assert.equal(stFull.expandedStateCount, 5);

    // Help text clarifies inductiveOnGraph vs universal inductiveness.
    const rHelp = cli(['probe', '-help'], dir);
    assert.equal(rHelp.code, 0);
    assert.match(rHelp.out, /inductiveOnGraph/i);
    assert.match(rHelp.out, /reachable/i);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('CLI propagates non-zero exit codes when -save-graph or -analyze-out fails to write', { skip }, () => {
  const dir = mkTmp('persist-err');
  try {
    fs.writeFileSync(path.join(dir, 'Counter.tla'), COUNTER_SPEC);
    fs.writeFileSync(path.join(dir, 'Counter.cfg'), COUNTER_CFG);
    const unwritableDir = path.join(dir, 'is-a-directory');
    fs.mkdirSync(unwritableDir);

    // -save-graph targeting a directory fails both in text and -json modes with non-zero exit.
    const rSaveText = cli(['-save-graph', unwritableDir, 'Counter.tla'], dir);
    assert.notEqual(rSaveText.code, 0, `expected non-zero exit for unwritable -save-graph:\n${rSaveText.out}`);

    const rSaveJson = cli(['-save-graph', unwritableDir, '-json', 'Counter.tla'], dir);
    assert.notEqual(rSaveJson.code, 0, `expected non-zero exit for unwritable -save-graph -json:\n${rSaveJson.out}`);
    assert.doesNotThrow(() => JSON.parse(rSaveJson.out), `stdout must stay valid JSON:\n${rSaveJson.out}`);

    // -analyze-out targeting a directory fails both in text and -json modes with non-zero exit.
    const rAnaText = cli(['-analyze', '-analyze-out', unwritableDir, 'Counter.tla'], dir);
    assert.notEqual(rAnaText.code, 0, `expected non-zero exit for unwritable -analyze-out:\n${rAnaText.out}`);

    const rAnaJson = cli(['-analyze', '-analyze-out', unwritableDir, '-json', 'Counter.tla'], dir);
    assert.notEqual(rAnaJson.code, 0, `expected non-zero exit for unwritable -analyze-out -json:\n${rAnaJson.out}`);
    assert.doesNotThrow(() => JSON.parse(rAnaJson.out), `stdout must stay valid JSON:\n${rAnaJson.out}`);

    // Simulation and generate modes also propagate -analyze-out write failures to exit 151.
    for (const modeFlag of ['-simulate', '-generate']) {
      const rSimText = cli(['-deadlock', modeFlag, 'num=1', '-analyze', '-analyze-out', unwritableDir, 'Counter.tla'], dir);
      assert.equal(rSimText.code, 151, `expected exit 151 for ${modeFlag} unwritable -analyze-out:\n${rSimText.out}`);

      const rSimJson = cli(['-deadlock', modeFlag, 'num=1', '-analyze', '-analyze-out', unwritableDir, '-json', 'Counter.tla'], dir);
      assert.equal(rSimJson.code, 151, `expected exit 151 for ${modeFlag} -json unwritable -analyze-out:\n${rSimJson.out}`);
      const parsed = JSON.parse(rSimJson.out);
      assert.match(parsed.writeError, /Failed to write/i);
    }
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('probe semantic digest includes runtime config (deadlock, workers, fp)', { skip }, () => {
  const dir = mkTmp('digest-runtime');
  try {
    const spec = `---- MODULE CfgCheck ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\\ x' = x + 1
====
`;
    const cfg = 'INIT Init\nNEXT Next\n';
    fs.writeFileSync(path.join(dir, 'CfgCheck.tla'), spec);
    fs.writeFileSync(path.join(dir, 'CfgCheck.cfg'), cfg);

    // Save graph with -deadlock enabled (check_deadlock = false)
    const dbDead = path.join(dir, 'dead.db');
    assert.equal(cli(['-deadlock', '-save-graph', dbDead, 'CfgCheck.tla'], dir).code, 0);

    // Default probe has check_deadlock = true -> digest mismatch (exit 151)
    const rMismatchDead = cli(['probe', '-inv', 'x <= 2', '-json', dbDead, 'CfgCheck.tla'], dir);
    assert.equal(rMismatchDead.code, 151, rMismatchDead.out + rMismatchDead.err);
    assert.match(rMismatchDead.out, /digest|mismatch/i);

    // Passing matching -deadlock flag passes digest verification
    assert.equal(cli(['probe', '-deadlock', '-inv', 'x <= 2', '-json', dbDead, 'CfgCheck.tla'], dir).code, 0);

    // Save graph with -fp 7 -> default probe (fp 0) rejects, matching -fp 7 passes
    const dbFp = path.join(dir, 'fp.db');
    assert.equal(cli(['-deadlock', '-fp', '7', '-save-graph', dbFp, 'CfgCheck.tla'], dir).code, 0);
    assert.equal(cli(['probe', '-deadlock', '-inv', 'x <= 2', '-json', dbFp, 'CfgCheck.tla'], dir).code, 151);
    assert.equal(cli(['probe', '-deadlock', '-fp', '7', '-inv', 'x <= 2', '-json', dbFp, 'CfgCheck.tla'], dir).code, 0);

    // Save graph with -workers 2 -> default probe (workers 1) rejects, matching -workers 2 passes
    const dbW = path.join(dir, 'workers.db');
    assert.equal(cli(['-deadlock', '-workers', '2', '-save-graph', dbW, 'CfgCheck.tla'], dir).code, 0);
    assert.equal(cli(['probe', '-deadlock', '-inv', 'x <= 2', '-json', dbW, 'CfgCheck.tla'], dir).code, 151);
    assert.equal(cli(['probe', '-deadlock', '-workers', '2', '-inv', 'x <= 2', '-json', dbW, 'CfgCheck.tla'], dir).code, 0);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('probe marks interrupted state as unexpanded when -save-graph stops early on violation', { skip }, () => {
  const dir = mkTmp('interrupted');
  try {
    const vSpec = path.resolve(here, 'coverage/V.tla');
    const vCfg = path.resolve(here, 'coverage/V.inv4.cfg');
    const partialDb = path.join(dir, 'partial.db');

    // Stops early on Inv4 violation while expanding (x=3, y=1) -> (x=4, y=1), before (x=3, y=1) -> (x=5, y=1).
    const rSave = cli(['-save-graph', partialDb, '-config', vCfg, vSpec], dir);
    assert.equal(rSave.code, 12, rSave.out + rSave.err);

    // `x < 5 \/ y = 0` holds on all saved states (including (4,1)), but fails consecution on
    // the unexplored edge (3,1) -> (5,1). Because (3,1) was interrupted mid-expansion, it must
    // be marked expanded=0 so `probe -inductive` re-expands it via Next and catches the CTI!
    const rInd = cli(
      ['probe', '-inductive', 'x < 5 \\/ y = 0', '-config', vCfg, '-json', partialDb, vSpec],
      dir,
    );
    assert.equal(rInd.code, 12, rInd.out + rInd.err);
    const j = JSON.parse(rInd.out);
    assert.equal(j.inductive.length, 1);
    assert.equal(j.inductive[0].inductiveOnGraph, false);
    assert.equal(j.inductive[0].consecutionOnGraph, false);
    assert.ok(j.inductive[0].cti, 'expected CTI from interrupted state (3,1) -> (5,1)');
    assert.equal(j.inductive[0].cti.preState.x, 3);
    assert.equal(j.inductive[0].cti.preState.y, 1);
    assert.equal(j.inductive[0].cti.postState.x, 5);
    assert.equal(j.inductive[0].cti.postState.y, 1);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});
