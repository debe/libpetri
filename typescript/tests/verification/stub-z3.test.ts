import { describe, it, expect, beforeAll, afterAll } from 'vitest';
import { existsSync, mkdtempSync, mkdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { dumpedFiles, dumpPhase } from '../fixtures/z3.js';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { getEventListeners } from 'node:events';
import { SmtVerifier } from '../../src/verification/smt-verifier.js';
import { placeBound, unreachable, type SmtProperty } from '../../src/verification/smt-property.js';
import { ignore } from '../../src/verification/analysis/environment-analysis-mode.js';
import { resolveZ3, runZ3Text, z3SolverAt, Z3_ENV, DUMP_ENV } from '../../src/verification/z3/z3-process.js';
import { Deadline } from '../../src/verification/total-budget.js';
import { PetriNet } from '../../src/core/petri-net.js';
import { Transition } from '../../src/core/transition.js';
import { place } from '../../src/core/place.js';
import { one } from '../../src/core/in.js';
import { outPlace } from '../../src/core/out.js';
import { bindProducers } from '../fixtures/producing-actions.js';

/**
 * End-to-end tests against a STUB `z3` (V5, V6, C4, and the VER-013 transport
 * contract), the TypeScript mirror of Rust's `tests/stub_z3.rs`.
 *
 * The verifier shells out to a `z3` executable, so the only way to pin how it reads a
 * solver reply is to control the reply. Each scenario writes a tiny POSIX shell script
 * named `z3` and points `LIBPETRI_Z3` at it (vitest gives every test file its own
 * worker, so the environment is ours to set). Every stub answers `--version` first,
 * because the transport probes the executable before it runs a script.
 */
const VERSION_OK = 'Z3 version 4.16.0 - 64 bit';

describe.skipIf(process.platform === 'win32')('stub z3 (VER-013 transport contract)', () => {
  let root: string;
  let savedEnv: string | undefined;
  let savedDump: string | undefined;
  let savedPath: string | undefined;

  beforeAll(() => {
    root = mkdtempSync(join(tmpdir(), 'libpetri-stub-z3-'));
    savedEnv = process.env[Z3_ENV];
    savedDump = process.env[DUMP_ENV];
    savedPath = process.env['PATH'];
  });

  afterAll(() => {
    restore(Z3_ENV, savedEnv);
    restore(DUMP_ENV, savedDump);
    restore('PATH', savedPath);
    rmSync(root, { recursive: true, force: true });
  });

  function restore(name: string, value: string | undefined): void {
    if (value == null) delete process.env[name];
    else process.env[name] = value;
  }

  /** Writes `<root>/<name>/z3` answering `--version` with `version`, else running `body`; points LIBPETRI_Z3 at it. */
  function stub(name: string, version: string, body: string): string {
    const dir = join(root, name);
    mkdirSync(dir, { recursive: true });
    const script = join(dir, 'z3');
    writeFileSync(script, `#!/bin/sh\nif [ "$1" = "--version" ]; then echo '${version}'; exit 0; fi\n${body}`, { mode: 0o755 });
    process.env[Z3_ENV] = script;
    return script;
  }

  const p0 = place('p0');
  const p1 = place('p1');
  const blocker = place('blocker');

  /** p0(1) -> p1: a plain chain the stub's answers are applied to. */
  function chainNet(): PetriNet {
    const t = Transition.builder('t').inputs(one(p0)).outputs(outPlace(p1)).build();
    return bindProducers(PetriNet.builder('stub_chain').transitions(t).build());
  }

  /** Nothing ever drains `blocker`, so `t` can never fire: p1 is unreachable. */
  function frozenNet(): PetriNet {
    const t = Transition.builder('t').inputs(one(p0)).inhibitors(blocker).outputs(outPlace(p1)).build();
    return bindProducers(PetriNet.builder('stub_frozen').transitions(t).build());
  }

  function verify(net: PetriNet, property: SmtProperty, timeoutMs = 5_000, tokens: Array<[typeof p0, number]> = [[p0, 1]]) {
    return SmtVerifier.forNet(net)
      .enumerationMaxClasses(0)
      .initialMarking(m => { for (const [p, n] of tokens) m.tokens(p, n); })
      .property(property)
      .environmentMode(ignore())
      // The contract under test is the HORN and certificate scripts' transport. The
      // phases of VER-018/019/025 run first and would consume the stub's canned replies.
      .stateEquationPhase(false)
      .firingBound(false)
      .witnessDepth(0)
      .timeout(timeoutMs)
      .verify();
  }

  function unknownReason(result: { verdict: { type: string; reason?: string }; report: string }): string {
    expect(result.verdict.type, `expected unknown\n${result.report}`).toBe('unknown');
    return (result.verdict as { reason: string }).reason;
  }

  /** The V5 reply: a banner, `unsat`, the benign model error, a two-state proof. */
  const V5_BODY = `cat > /dev/null
echo 'WARNING: solver configured with a non-default strategy'
echo 'unsat'
echo '(error "model is not available")'
echo '(proof (asserted (Reachable 1 0)) (asserted (Reachable 0 1)))'
`;

  it('V5 via PATH: a warning line before the verdict must not lose it', async () => {
    // LIBPETRI_Z3 unset, the stub's directory first on PATH: the default resolution.
    const script = stub('path', VERSION_OK, V5_BODY);
    delete process.env[Z3_ENV];
    process.env['PATH'] = `${join(root, 'path')}:${savedPath ?? ''}`;
    expect(resolveZ3().program).toBe(script);
    const result = await verify(chainNet(), placeBound(p1, 0));
    expect(result.verdict.type, result.report).toBe('violated');
    expect(result.counterexampleConfirmed, `the decoded chain replays\n${result.report}`).toBe(true);
    expect(result.report, 'the report names the probed solver version').toContain('  Solver: z3 4.16.0');
    restore('PATH', savedPath);
  });

  it('C4: a genuine no-chain replay is the one downgrade', async () => {
    stub('c4', VERSION_OK, `cat > /dev/null
echo 'unsat'
echo '(proof (asserted (Reachable 1 1 0)))'
`);
    const result = await verify(frozenNet(), unreachable(new Set([p1])), 5_000, [[p0, 1], [blocker, 1]]);
    expect(unknownReason(result)).toBe(
      'counterexample replay found no firing chain to the violation under the abstract semantics, so VIOLATED is withheld ' +
      '[attempts: linear bound unknown; IC3/PDR query refused]',
    );
    expect(result.counterexampleConfirmed).toBe(false);
  });

  it('V6: an (error …) on stderr must never leave a proven standing', async () => {
    stub('v6-stderr', VERSION_OK, `script=$(cat)
case "$script" in
  *"set-logic HORN"*)
    echo 'sat'
    echo '(error "proof is not available")'
    echo '(define-fun Reachable ((x!0 Int) (x!1 Int)) Bool (<= x!1 1))'
    ;;
  *)
    echo '(error "line 4: unknown constant Reachable")' >&2
    echo 'unsat'
    echo 'unsat'
    echo 'unsat'
    ;;
esac
`);
    const result = await verify(chainNet(), placeBound(p1, 1));
    const reason = unknownReason(result);
    expect(reason.startsWith('certificate check could not run:')).toBe(true);
    expect(reason).toContain('stderr');
    expect(reason.endsWith(
      'PROVEN is withheld without an independently validated certificate [attempts: linear bound unknown; IC3/PDR query refused]',
    ), reason).toBe(true);
    expect(result.report).toContain('  Certificate check: FAILED');
  });

  it('V6: a non-zero exit with truncated answers does not certify', async () => {
    stub('v6-exit', VERSION_OK, `script=$(cat)
case "$script" in
  *"set-logic HORN"*)
    echo 'sat'
    echo '(define-fun Reachable ((x!0 Int) (x!1 Int)) Bool (<= x!1 1))'
    ;;
  *)
    echo 'unsat'
    exit 1
    ;;
esac
`);
    const result = await verify(chainNet(), placeBound(p1, 1));
    expect(result.verdict.type, result.report).toBe('unknown');
  });

  it('V5: an error reply without a verdict is unknown, not a rejection', async () => {
    stub('no-verdict', VERSION_OK, `cat > /dev/null
echo '(error "line 1: invalid command")'
`);
    expect(unknownReason(await verify(chainNet(), placeBound(p1, 1)))).toBe(
      'Z3 error: (error "line 1: invalid command") [attempts: linear bound unknown; IC3/PDR query unknown]',
    );
  });

  it('VER-013 AC4: the timeout line is the backstop, not a verdict', async () => {
    stub('timeout', VERSION_OK, "cat > /dev/null\necho 'timeout'\n");
    const result = await verify(chainNet(), placeBound(p1, 1));
    // [VER-003]: each phase the timeout stopped names it as its limit.
    expect(unknownReason(result)).toBe(
      'z3 hard timeout after 6s [attempts: linear bound unknown at timeoutMs=5000; IC3/PDR query unknown at timeoutMs=5000]',
    );
    expect(result.report).toContain('  Status: UNKNOWN (z3 hard timeout after 6s)');
  });

  it('VER-003 s14: an unknown at the soft timeout names the query timeout; one before it does not', async () => {
    // z3 answers `unknown` once `-t` runs out. The stub answers it after the timeout has passed.
    stub('soft-timeout', VERSION_OK, "cat > /dev/null\nsleep 0.4\necho 'unknown'\n");
    const late = await verify(chainNet(), placeBound(p1, 1), 200);
    expect(unknownReason(late)).toBe(
      'Z3 answered unknown at the query timeout [attempts: linear bound unknown at timeoutMs=200; ' +
      'IC3/PDR query unknown at timeoutMs=200]',
    );
    stub('solver-unknown', VERSION_OK, "cat > /dev/null\necho 'unknown'\n");
    const early = await verify(chainNet(), placeBound(p1, 1));
    expect(unknownReason(early)).toBe('Z3 answered unknown [attempts: linear bound unknown; IC3/PDR query unknown]');
  }, 20_000);

  it('VER-003: a total budget spent in the certificate check refuses the query, then stops', async () => {
    // The fixpoint query answers `sat` with a model at once; the certificate run never returns.
    const program = stub('certificate-wedged', VERSION_OK, `script=$(cat)
case "$script" in
  *"set-logic HORN"*)
    echo 'sat'
    echo '(define-fun Reachable ((x!0 Int) (x!1 Int)) Bool (<= x!1 1))'
    ;;
  *)
    exec sleep 30
    ;;
esac
`);
    z3SolverAt(program);
    const result = await SmtVerifier.forNet(chainNet())
      .enumerationMaxClasses(0)
      .initialMarking(m => m.tokens(p0, 1))
      .property(placeBound(p1, 1))
      .environmentMode(ignore())
      .linearBound(false)
      .stateEquationPhase(false)
      .firingBound(false)
      .witnessDepth(0)
      .timeout(20_000)
      .totalBudget(1_500)
      .verify();
    expect(unknownReason(result)).toBe('total verification budget of 1500 ms exhausted during certificate check');
    expect((result.attempts ?? []).map(a => `${a.phase} ${a.outcome}`)).toEqual([
      'IC3/PDR query refused', 'certificate check stopped',
    ]);
    // The refused query names the stop, as in Rust and Java.
    expect(result.attempts?.[0]?.reason).toBe('total verification budget of 1500 ms exhausted during certificate check');
  }, 20_000);

  it('VER-013 AC4: a solver ignoring both timeouts is killed', async () => {
    stub('wedged', VERSION_OK, 'exec sleep 30\n');
    const result = await verify(chainNet(), placeBound(p1, 1), 200);
    expect(unknownReason(result)).toBe(
      'z3 did not exit within 2200 ms and was killed [attempts: linear bound unknown at timeoutMs=200; ' +
      'IC3/PDR query unknown at timeoutMs=200]',
    );
  }, 20_000);

  it('VER-013 AC9: a total budget below the per-call timeout ends a wedged solver within the budget', async () => {
    const program = stub('wedged-total', VERSION_OK, 'exec sleep 30\n');
    // Probe once first: the first exec of a fresh script can be slow (macOS scans it), and the
    // probe inside verify() counts against the budget.
    z3SolverAt(program);
    const t0 = performance.now();
    const result = await SmtVerifier.forNet(chainNet())
      .enumerationMaxClasses(0)
      .initialMarking(m => m.tokens(p0, 1))
      .property(placeBound(p1, 1))
      .environmentMode(ignore())
      .stateEquationPhase(false)
      .firingBound(false)
      .timeout(20_000)
      .totalBudget(1_500)
      .verify();
    const elapsed = performance.now() - t0;
    // The bound query is clamped to what is left of the 1.5 s and killed by its watchdog 2 s
    // later; without the clamp it would run to the 22 s watchdog of the per-call timeout.
    const reason = 'total verification budget of 1500 ms exhausted during linear bound';
    expect(unknownReason(result)).toBe(reason);
    expect(result.report).toContain(`UNKNOWN: ${reason}`);
    expect(elapsed).toBeLessThan(1_500 + 2_000 + 2_000);
  }, 30_000);

  it('VER-013 AC9: no z3 process starts once the total budget is spent', async () => {
    const marker = join(root, 'spent-ran');
    const program = stub('spent', VERSION_OK, `touch '${marker}'\ncat > /dev/null\necho 'unsat'\n`);
    const solver = { ...z3SolverAt(program), deadline: Deadline.start(0) };
    await expect(runZ3Text(solver, '(check-sat)', 'bound', 5_000)).rejects.toThrow(
      'total verification budget of 0 ms exhausted; z3 not started',
    );
    expect(existsSync(marker)).toBe(false);
  });

  it('VER-013 AC11: cancelling while z3 runs kills it at once, with the cancellation reason', async () => {
    const pidFile = join(root, 'cancel-pid');
    const program = stub('cancel', VERSION_OK, `echo $$ > '${pidFile}'\nexec sleep 30\n`);
    z3SolverAt(program); // the first exec of a fresh script can be slow (macOS scans it)
    const controller = new AbortController();
    const t0 = performance.now();
    const running = SmtVerifier.forNet(chainNet())
      .enumerationMaxClasses(0)
      .initialMarking(m => m.tokens(p0, 1))
      .property(placeBound(p1, 1))
      .environmentMode(ignore())
      .stateEquationPhase(false)
      .firingBound(false)
      .timeout(20_000)
      .signal(controller.signal)
      .verify();
    // Cancel once the stub is running (it has written its pid).
    while (!existsSync(pidFile) || readFileSync(pidFile, 'utf8').trim() === '') {
      await new Promise(r => setTimeout(r, 10));
    }
    const pid = Number(readFileSync(pidFile, 'utf8').trim());
    controller.abort();
    const result = await running;
    const elapsed = performance.now() - t0;
    const reason = 'verification cancelled during linear bound';
    expect(unknownReason(result)).toBe(reason);
    expect(result.report).toContain(`UNKNOWN: ${reason}`);
    // Well before the 20 s timeout and its 22 s watchdog.
    expect(elapsed).toBeLessThan(3_000);
    // The process is gone: signalling it fails.
    expect(() => process.kill(pid, 0)).toThrow();
  }, 30_000);

  it('VER-013 AC11: a cancelled call starts no z3 process', async () => {
    const marker = join(root, 'cancelled-ran');
    const program = stub('cancelled', VERSION_OK, `touch '${marker}'\ncat > /dev/null\necho 'unsat'\n`);
    const controller = new AbortController();
    controller.abort();
    const solver = { ...z3SolverAt(program), deadline: Deadline.start(null, controller.signal) };
    await expect(runZ3Text(solver, '(check-sat)', 'bound', 5_000)).rejects.toThrow(
      'verification cancelled; z3 not started',
    );
    const result = await SmtVerifier.forNet(chainNet())
      .enumerationMaxClasses(0)
      .initialMarking(m => m.tokens(p0, 1))
      .property(placeBound(p1, 1))
      .signal(controller.signal)
      .verify();
    expect(unknownReason(result)).toBe('verification cancelled during net preparation');
    expect(existsSync(marker)).toBe(false);
  });

  it('VER-013: a run under a signal leaves no abort listener behind, answered or failed', async () => {
    const answers = stub('listener-ok', VERSION_OK, `cat > /dev/null\necho 'unsat'\n`);
    const fails = stub('listener-fail', VERSION_OK, `cat > /dev/null\nexit 3\n`);
    const controller = new AbortController();
    const deadline = Deadline.start(null, controller.signal);
    for (const program of [answers, fails]) {
      const reply = await runZ3Text({ ...z3SolverAt(program), deadline }, '(check-sat)', 'bound', 5_000);
      expect(reply.cancelled).toBeUndefined();
    }
    await expect(runZ3Text({ program: join(root, 'missing-z3'), version: z3SolverAt(answers).version, dumpDir: null, deadline },
      '(check-sat)', 'bound', 5_000)).rejects.toThrow('failed to spawn');
    expect(getEventListeners(controller.signal, 'abort')).toHaveLength(0);
  });

  it('VER-013 AC5: a reply larger than a pipe buffer is drained', async () => {
    stub('banner', VERSION_OK, `cat > /dev/null
yes 'WARNING: a very long banner line' | head -c 2000000
yes 'WARNING: a very long banner line' | head -c 2000000 >&2
echo
echo 'unsat'
echo '(proof (asserted (Reachable 1 0)) (asserted (Reachable 0 1)))'
`);
    const result = await verify(chainNet(), placeBound(p1, 0));
    expect(result.verdict.type, result.report).toBe('violated');
    expect(result.counterexampleConfirmed).toBe(true);
  });

  it('VER-013 AC3: a solver below the version floor is refused', async () => {
    stub('too-old', 'Z3 version 4.7.1 - 64 bit', V5_BODY);
    const result = await verify(chainNet(), placeBound(p1, 0));
    expect(unknownReason(result)).toBe('z3 4.7.1 is older than the minimum 4.8.0');
    expect(result.report).toContain('  Solver: z3 unavailable (z3 4.7.1 is older than the minimum 4.8.0)');
  });

  it('VER-013 AC3: a probe that reports no version is refused', async () => {
    stub('no-version', 'not a solver', V5_BODY);
    expect(unknownReason(await verify(chainNet(), placeBound(p1, 0)))).toBe('z3 --version did not report a version: not a solver');
  });

  it('VER-013 AC2: a missing executable names the command and the env var', async () => {
    process.env[Z3_ENV] = '/nonexistent/libpetri-z3';
    const result = await verify(chainNet(), placeBound(p1, 0));
    expect(unknownReason(result)).toBe('z3 binary not found: /nonexistent/libpetri-z3; install z3 >= 4.8.0 or set LIBPETRI_Z3');
    expect(result.report).toContain('  Solver: z3 unavailable (z3 binary not found:');
    expect(() => z3SolverAt('/nonexistent/libpetri-z3')).toThrow(/z3 binary not found/);
  });

  it('VER-013: LIBPETRI_SMT_DUMP records every script and reply', async () => {
    const dump = join(root, 'dump');
    stub('dump-src', VERSION_OK, V5_BODY);
    process.env[DUMP_ENV] = dump;
    const result = await verify(chainNet(), placeBound(p1, 0));
    delete process.env[DUMP_ENV];
    expect(result.verdict.type, result.report).toBe('violated');
    const names = dumpedFiles(dump);
    // The linear state-equation bound query (VER-015, phase `bound`) runs first for a
    // reachability-safety property; the stub's `unsat` says no bound separates, so the
    // HORN query follows. Two scripts, two replies, in phase order.
    expect(names.map(dumpPhase), 'two scripts and two replies').toEqual([
      'bound.out', 'bound.smt2', 'horn.out', 'horn.smt2',
    ]);
    expect(readFileSync(join(dump, names[1]!), 'utf8')).toContain('(set-logic QF_LIA)');
    const script = readFileSync(join(dump, names[3]!), 'utf8');
    expect(script).toContain('(set-logic HORN)');
    expect(script.endsWith('(get-model)')).toBe(true);
    expect(readFileSync(join(dump, names[2]!), 'utf8')).toContain('\nunsat\n');
  });
});
