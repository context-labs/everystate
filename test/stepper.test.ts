// Regression tests for `everystate stepper` (CLI JSON-RPC and WASM createStepper):
// atomic step on invariant eval error, stdout isolation under Print/PrintT,
// 64-bit index overflow safety on wasm32/native, init paging/filtering, and linear-time dedup.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { spawn } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import readline from 'node:readline';
import { createStepper } from '../wasm/everystate.mjs';

const here = import.meta.dirname;
const bin = path.resolve(here, '../target/release/everystate');

function mkTmp(prefix: string): string {
  return fs.mkdtempSync(path.join(os.tmpdir(), `everystate-stepper-${prefix}-`));
}

function writeSpec(dir: string, name: string, tla: string, cfg: string) {
  fs.writeFileSync(path.join(dir, `${name}.tla`), tla);
  fs.writeFileSync(path.join(dir, `${name}.cfg`), cfg);
}

function openCliStepper(dir: string, args: string[]) {
  const child = spawn(bin, ['stepper', ...args], {
    cwd: dir,
    stdio: ['pipe', 'pipe', 'pipe'],
  });
  let stderr = '';
  child.stderr.on('data', (chunk) => {
    stderr += chunk.toString();
  });
  const rl = readline.createInterface({ input: child.stdout });
  const lines = rl[Symbol.asyncIterator]();
  let nextId = 1;
  let closed = false;

  async function rpc(method: string, params?: Record<string, unknown>) {
    const id = nextId++;
    const payload = params === undefined ? { id, method } : { id, method, params };
    child.stdin.write(JSON.stringify(payload) + '\n');
    const next = await Promise.race([
      lines.next(),
      new Promise<never>((_, rej) => setTimeout(() => rej(new Error(`timeout waiting for ${method}`)), 5000)),
    ]);
    assert.equal(next.done, false, `stepper closed stdout early on ${method} (stderr: ${stderr})`);
    const resp = JSON.parse(next.value);
    assert.equal(resp.id, id, `mismatched id on ${method}: ${next.value}`);
    return resp;
  }

  async function close() {
    if (closed) return { code: child.exitCode, stderr };
    closed = true;
    await rpc('quit');
    child.stdin.end();
    const code = await new Promise<number | null>((resolve) => {
      if (child.exitCode !== null) return resolve(child.exitCode);
      child.on('close', resolve);
    });
    rl.close();
    return { code, stderr };
  }

  function destroy() {
    if (!closed) {
      closed = true;
      try {
        child.stdin.end();
      } catch {}
      try {
        child.kill('SIGKILL');
      } catch {}
      rl.close();
    }
  }

  return { rpc, close, destroy };
}

const INV_ERR_SPEC = `---- MODULE V ----
EXTENDS Integers
VARIABLE x

Init == x = 0
Bump == x < 3 /\\ x' = x + 1
Next == Bump
InvErr == (x = 0) \\/ (1 \\div (x - 1) = 0)
====
`;

const INV_ERR_CFG = `INIT Init
NEXT Next
INVARIANT InvErr
`;

test('stepper op_step is atomic when invariant evaluation throws an error (CLI and WASM)', async () => {
  const dir = mkTmp('atomic-step');
  let cli: ReturnType<typeof openCliStepper> | undefined;
  try {
    writeSpec(dir, 'V', INV_ERR_SPEC, INV_ERR_CFG);
    cli = openCliStepper(dir, ['-config', 'V.cfg', 'V.tla']);
    const init = await cli.rpc('init');
    assert.equal(init.ok, true);
    assert.deepEqual(init.result.initStates[0].state, { x: 0 });

    // Stepping to x = 1 triggers division by zero in InvErr.
    const badStep = await cli.rpc('step', { action: 'Bump' });
    assert.equal(badStep.ok, false);
    assert.match(badStep.error, /InvErr/);

    // State, step counter, and history must remain unchanged at step 0 (x = 0).
    const st = await cli.rpc('state');
    assert.equal(st.ok, true);
    assert.deepEqual(st.result, { step: 0, state: { x: 0 }, historyLen: 1 });

    const tr = await cli.rpc('trace');
    assert.equal(tr.ok, true);
    assert.equal(tr.result.length, 1);

    const { code } = await cli.close();
    assert.equal(code, 0);
  } finally {
    cli?.destroy();
    fs.rmSync(dir, { recursive: true, force: true });
  }

  // Same atomic guarantee in WASM createStepper.
  const ws = createStepper(INV_ERR_SPEC, INV_ERR_CFG);
  try {
    ws.init();
    assert.throws(() => ws.step({ action: 'Bump' }), /InvErr/);
    assert.deepEqual(ws.state(), { step: 0, state: { x: 0 }, historyLen: 1 });
    assert.equal(ws.trace().length, 1);
  } finally {
    ws.free();
  }
});

const LOUD_SPEC = `---- MODULE E ----
EXTENDS Naturals, TLC
VARIABLE x

Init == PrintT("init-loud") /\\ x = 0
Step == x < 2 /\\ PrintT("step-loud") /\\ x' = x + 1
Next == Step
LoudInv == PrintT("inv-loud") /\\ x < 5
====
`;

const LOUD_CFG = `INIT Init
NEXT Next
INVARIANT LoudInv
`;

test('CLI stepper isolates PrintT output so stdout remains valid newline-delimited JSON-RPC', async () => {
  const dir = mkTmp('loud');
  let cli: ReturnType<typeof openCliStepper> | undefined;
  try {
    writeSpec(dir, 'E', LOUD_SPEC, LOUD_CFG);
    cli = openCliStepper(dir, ['-config', 'E.cfg', 'E.tla']);

    const init = await cli.rpc('init');
    assert.equal(init.ok, true);
    assert.deepEqual(init.result.initStates[0].state, { x: 0 });

    const en = await cli.rpc('enabled');
    assert.equal(en.ok, true);
    assert.equal(en.result.transitions.length, 1);

    const s1 = await cli.rpc('step', { action: 'Step' });
    assert.equal(s1.ok, true);
    assert.deepEqual(s1.result.state, { x: 1 });
    assert.equal(s1.result.invariantsOk, true);

    const inv = await cli.rpc('checkInvariants');
    assert.equal(inv.ok, true);
    assert.deepEqual(inv.result, { ok: true, violated: [] });

    const { code } = await cli.close();
    assert.equal(code, 0);
  } finally {
    cli?.destroy();
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

const SMALL_SPEC = `---- MODULE Small ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Inc == x < 3 /\\ x' = x + 1
Next == Inc
====
`;

const SMALL_CFG = `INIT Init
NEXT Next
`;

test('stepper rejects 64-bit overflow index 4294967296 cleanly in both WASM and CLI', async () => {
  const OVERFLOW_IDX = 4294967296; // 2^32, wraps to 0 on 32-bit usize truncation

  // WASM stepper
  const ws = createStepper(SMALL_SPEC, SMALL_CFG);
  try {
    assert.throws(() => ws.init(OVERFLOW_IDX), /out of range/);
    assert.throws(() => ws.init(-1), /nonnegative/);
    ws.init(0);
    assert.throws(() => ws.reset(OVERFLOW_IDX), /out of range/);
    assert.throws(() => ws.step({ index: OVERFLOW_IDX }), /out of range/);
    assert.throws(() => ws.step({ index: -1 }), /nonnegative|out of range/);
    // State must not have advanced on rejected step.
    assert.deepEqual(ws.state(), { step: 0, state: { x: 0 }, historyLen: 1 });
  } finally {
    ws.free();
  }

  // CLI stepper
  const dir = mkTmp('overflow-idx');
  let cli: ReturnType<typeof openCliStepper> | undefined;
  try {
    writeSpec(dir, 'Small', SMALL_SPEC, SMALL_CFG);
    cli = openCliStepper(dir, ['Small.tla']);
    const badInit = await cli.rpc('init', { index: OVERFLOW_IDX });
    assert.equal(badInit.ok, false);
    assert.match(badInit.error, /out of range/);

    const goodInit = await cli.rpc('init', { index: 0 });
    assert.equal(goodInit.ok, true);

    const badReset = await cli.rpc('reset', { index: OVERFLOW_IDX });
    assert.equal(badReset.ok, false);
    assert.match(badReset.error, /out of range/);

    const badStep = await cli.rpc('step', { index: OVERFLOW_IDX });
    assert.equal(badStep.ok, false);
    assert.match(badStep.error, /out of range/);

    const { code } = await cli.close();
    assert.equal(code, 0);
  } finally {
    cli?.destroy();
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

const MANY_INIT_SPEC = `---- MODULE ManyInit ----
EXTENDS Naturals
VARIABLES x, tag
Init == x \\in 0..299 /\\ tag = IF x % 2 = 0 THEN "even" ELSE "odd"
Inc == x < 300 /\\ x' = x + 1 /\\ tag' = tag
Next == Inc
====
`;

const MANY_INIT_CFG = `INIT Init
NEXT Next
`;

test('stepper init supports paging (limit/offset), filtering (filter), and initCount/truncated metadata', async () => {
  // WASM stepper
  const ws = createStepper(MANY_INIT_SPEC, MANY_INIT_CFG);
  try {
    const defInit = ws.init();
    assert.equal(defInit.initCount, 300);
    assert.equal(defInit.matchedCount, 300);
    assert.equal(defInit.truncated, true);
    assert.equal(defInit.initStates.length, 256);
    assert.equal(defInit.selectedIndex, 0);

    // Filter to a specific state
    const filtered = ws.init({ filter: { x: 42 } });
    assert.equal(filtered.initCount, 300);
    assert.equal(filtered.matchedCount, 1);
    assert.equal(filtered.truncated, false);
    assert.equal(filtered.initStates.length, 1);
    assert.deepEqual(filtered.initStates[0].state, { x: 42, tag: 'even' });
    assert.equal(filtered.selectedIndex, filtered.initStates[0].index);
    assert.deepEqual(ws.state().state, { x: 42, tag: 'even' });

    // Filter + limit + offset
    const paged = ws.init({ filter: { tag: 'odd' }, limit: 5, offset: 2 });
    assert.equal(paged.initCount, 300);
    assert.equal(paged.matchedCount, 150);
    assert.equal(paged.truncated, true);
    assert.equal(paged.initStates.length, 5);
    for (const entry of paged.initStates) {
      assert.equal(entry.state.tag, 'odd');
    }

    // Unmatched filter errors cleanly
    assert.throws(() => ws.init({ filter: { x: 999 } }), /matches/);
  } finally {
    ws.free();
  }

  // CLI stepper
  const dir = mkTmp('init-paging');
  let cli: ReturnType<typeof openCliStepper> | undefined;
  try {
    writeSpec(dir, 'ManyInit', MANY_INIT_SPEC, MANY_INIT_CFG);
    cli = openCliStepper(dir, ['ManyInit.tla']);
    const r = await cli.rpc('init', { filter: { x: 17 }, limit: 10 });
    assert.equal(r.ok, true);
    assert.equal(r.result.initCount, 300);
    assert.equal(r.result.matchedCount, 1);
    assert.equal(r.result.truncated, false);
    assert.deepEqual(r.result.initStates[0].state, { x: 17, tag: 'odd' });
    const st = await cli.rpc('state');
    assert.deepEqual(st.result.state, { x: 17, tag: 'odd' });
    const { code } = await cli.close();
    assert.equal(code, 0);
  } finally {
    cli?.destroy();
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('stepper hash-bucketed dedup handles many duplicate initial states and transitions without quadratic slowdown', () => {
  const dedupSpec = `---- MODULE Dedup ----
EXTENDS Naturals
VARIABLE x
Init == \\E i \\in 1..600 : x = i % 150
Step == (\\E i \\in 1..600 : x' = i % 150) /\\ TRUE
Next == Step
====
`;
  const dedupCfg = 'INIT Init\nNEXT Next\n';
  const t0 = Date.now();
  const ws = createStepper(dedupSpec, dedupCfg);
  try {
    const initRes = ws.init({ limit: 5 });
    assert.equal(initRes.initCount, 150);
    assert.equal(initRes.initStates.length, 5);
    assert.equal(initRes.truncated, true);
    const en = ws.enabled();
    assert.equal(en.transitions.length, 150);
  } finally {
    ws.free();
  }
  assert.ok(Date.now() - t0 < 5000, 'dedup took too long');
});
