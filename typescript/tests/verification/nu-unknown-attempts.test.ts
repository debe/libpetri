import { describe, expect, it } from 'vitest';
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { describeZ3 } from '../fixtures/z3.js';
import { SmtVerifier } from '../../src/verification/smt-verifier.js';
import { deadlockFree, nameAligned, placeBound, type SmtProperty } from '../../src/verification/smt-property.js';
import { alwaysAvailable, ignore, type EnvironmentAnalysisMode } from '../../src/verification/analysis/environment-analysis-mode.js';
import {
  byName, type RouteAttempt, type SmtVerificationResult,
} from '../../src/verification/smt-verification-result.js';
import { Z3_ENV } from '../../src/verification/z3/z3-process.js';
import { PetriNet } from '../../src/core/petri-net.js';
import { Transition } from '../../src/core/transition.js';
import { environmentPlace, place } from '../../src/core/place.js';
import { one } from '../../src/core/in.js';
import { and, outPlace } from '../../src/core/out.js';
import { matchKey, matchSpec } from '../../src/core/match-spec.js';
import { nameId } from '../../src/core/name.js';
import { produces } from '../fixtures/producing-actions.js';

/**
 * The verifier explains its `unknown`s: [NU-050] AC7 (a truncation reason names the class bound
 * and, with a budget place declared, the places that grow instead of advising one), AC8 and AC9
 * (a budgeted reachability-safety `unknown` goes to Route B once), and [VER-003] AC9 (every result
 * lists the phases that ran, in order, and `byName`). The same nets as Rust, Java and the Python
 * binding.
 *
 * Some tests run with no usable `z3`: they point `LIBPETRI_Z3` at a missing file. Vitest runs the
 * tests of a file in order in one worker, so none sees another's environment.
 */

const ROUTE_B = 'Route B (ν name-partition graph)';
const ADVICE = 'Declare a budget place';
const key = (s: string) => nameId(s);

/** Runs `f` with no usable `z3` executable, then restores `LIBPETRI_Z3`. */
async function withoutZ3<R>(f: () => Promise<R>): Promise<R> {
  const previous = process.env[Z3_ENV];
  process.env[Z3_ENV] = '/nonexistent/libpetri-z3';
  try {
    return await f();
  } finally {
    if (previous === undefined) delete process.env[Z3_ENV];
    else process.env[Z3_ENV] = previous;
  }
}

/**
 * [NU-050] AC7, net T: `F` mints a name onto `A` and `B`, `J` joins them by name and returns the
 * budget, and `S` adds a token to `spill` at every firing, so the graph never closes whatever
 * bounds the names.
 */
function netT() {
  const [budget, a, b, tick, spill] = ['budget', 'A', 'B', 'tick', 'spill'].map(n => place<string>(n));
  const net = PetriNet.builder('net_t').transitions(
    Transition.builder('F').inputs(one(budget!)).outputs(and(outPlace(a!), outPlace(b!))).action(produces()).build(),
    Transition.builder('J').inputs(one(a!), one(b!))
      .match(matchSpec(matchKey(a!, key), matchKey(b!, key)))
      .outputs(outPlace(budget!)).action(produces()).build(),
    Transition.builder('S').inputs(one(tick!)).outputs(and(outPlace(tick!), outPlace(spill!))).action(produces()).build(),
  ).build();
  const verify = (property: SmtProperty, budgeted: boolean, totalBudgetMs?: number): Promise<SmtVerificationResult> => {
    const v = SmtVerifier.forNet(net)
      .initialMarking(m => m.tokens(budget!, 1).tokens(tick!, 1))
      .mintTransitions('F')
      .fragmentMode('extended')
      .carrierPlaces()
      .nuMaxClasses(50)
      .property(property)
      .timeout(15_000);
    if (totalBudgetMs !== undefined) v.totalBudget(totalBudgetMs);
    return (budgeted ? v.budgetPlaces(budget!) : v).verify();
  };
  return { p: { a: a!, b: b! }, verify };
}

/**
 * [NU-050] AC6: `F1` mints a name onto `A`, `F2` another onto `B`, `J` joins them by name, so it
 * never fires. With `spill`, `Spin` drains `job2` into a place without bound (the net
 * adk-libpetri reported).
 */
function twoMints(spill: boolean) {
  const [budget, a, b, done, spillPlace] = ['budget', 'A', 'B', 'done', 'spill'].map(n => place<string>(n));
  const job = environmentPlace<string>('job');
  const job2 = environmentPlace<string>('job2');
  const transitions = [
    Transition.builder('F1').inputs(one(job.place), one(budget!)).outputs(outPlace(a!)).action(produces()).build(),
    Transition.builder('F2').inputs(one(job2.place), one(budget!)).outputs(outPlace(b!)).action(produces()).build(),
    Transition.builder('J').inputs(one(a!), one(b!))
      .match(matchSpec(matchKey(a!, key), matchKey(b!, key)))
      .outputs(and(outPlace(budget!), outPlace(done!))).action(produces()).build(),
  ];
  if (spill) {
    transitions.push(
      Transition.builder('Spin').inputs(one(job2.place)).outputs(outPlace(spillPlace!)).action(produces()).build(),
    );
  }
  const net = PetriNet.builder('two_mints').transitions(...transitions).build();
  const verifier = (
    property: SmtProperty, budgeted: boolean, nuMaxClasses: number,
    mode: EnvironmentAnalysisMode = alwaysAvailable(),
  ) => {
    const v = SmtVerifier.forNet(net)
      .initialMarking(m => m.tokens(budget!, 2))
      .environmentPlaces(job, job2)
      .environmentMode(mode)
      .mintTransitions('F1', 'F2')
      .fragmentMode('extended')
      .carrierPlaces()
      .nuMaxClasses(nuMaxClasses)
      .property(property)
      .timeout(15_000);
    return budgeted ? v.budgetPlaces(budget!) : v;
  };
  return { p: { done: done!, budget: budget! }, net, verifier };
}

function unknownReason(result: SmtVerificationResult): string {
  if (result.verdict.type !== 'unknown') throw new Error(`expected unknown, got ${result.verdict.type}\n${result.report}`);
  return result.verdict.reason;
}

const attemptsOf = (result: SmtVerificationResult): readonly RouteAttempt[] => result.attempts ?? [];

/** `<phase> <outcome>` per attempt. */
const listed = (result: SmtVerificationResult): string[] => attemptsOf(result).map(a => `${a.phase} ${a.outcome}`);

/**
 * [VER-003] s12-s16: at least one attempt, none with an empty reason, exactly one `decided` exactly
 * when the verdict is `proven` or `violated`, on the result's route, and `byName` read off it.
 */
function expectAttemptsRules(result: SmtVerificationResult): void {
  const attempts = attemptsOf(result);
  expect(attempts.length, result.report).toBeGreaterThan(0);
  expect(attempts.every(a => a.reason !== '')).toBe(true);
  const decided = attempts.filter(a => a.outcome === 'decided');
  expect(decided.length, JSON.stringify(attempts)).toBe(result.verdict.type === 'unknown' ? 0 : 1);
  if (decided.length > 0) {
    expect(decided[0]!.route).toBe(result.route);
    expect(byName(result)).toBe(decided[0]!.byName);
  } else {
    expect(byName(result)).toBe(false);
  }
}

describe('NU-050 / VER-003: the verifier explains its unknowns', () => {
  it('AC7: with a budget place a truncation names the growing places; without one it advises one', async () => {
    const t = netT();
    const budgeted = await t.verify(nameAligned(t.p.a, t.p.b), true);
    expect(budgeted.route, budgeted.report).toBe('nu-scg');
    const reason = unknownReason(budgeted);
    expect(reason).toContain('nuMaxClasses=50');
    expect(reason).toContain("'spill' (");
    expect(reason).not.toContain(ADVICE);
    expect(reason.startsWith(
      'ν name-aware state-class graph truncated at nuMaxClasses=50 classes (NU-050, Route B) with a ' +
      "budget place declared; the most tokens in a stored class are on 'spill' (",
    ), reason).toBe(true);
    // [VER-003]: Route B alone ran.
    expect(listed(budgeted)).toEqual([`${ROUTE_B} truncated`]);
    const entry = attemptsOf(budgeted)[0]!;
    expect(entry.limit).toEqual({ name: 'nuMaxClasses', value: 50 });
    expect(entry.place).toBe('spill');
    expect(entry.byName).toBe(true);
    expect(byName(budgeted)).toBe(false);

    const unbudgeted = await t.verify(nameAligned(t.p.a, t.p.b), false);
    expect(unknownReason(unbudgeted)).toBe(
      'ν name-aware state-class graph truncated at nuMaxClasses=50 classes (NU-050, Route B): no budget ' +
      'place is declared, so the live correlation pool may be unbounded, and reachability over unbounded ' +
      'fresh names is undecidable. Declare a budget place to bound the live pool, or raise nuMaxClasses.',
    );
    expect(attemptsOf(unbudgeted)[0]!.place).toBeNull();
  });

  it('AC8: with no solver the budgeted unknown goes to Route B, which proves the bound', async () => {
    const m = twoMints(false);
    const result = await withoutZ3(() => m.verifier(placeBound(m.p.done, 0), true, 100_000).verify());
    expect(result.verdict.type, result.report).toBe('proven');
    expect(result.route, result.report).toBe('nu-scg');
    expect(listed(result)).toEqual(['IC3/PDR query declined', `${ROUTE_B} decided`]);
    expect(attemptsOf(result)[0]!.reason.startsWith('z3 unavailable ('), JSON.stringify(result.attempts)).toBe(true);
    expect(attemptsOf(result)[0]!.byName).toBe(false);
    expect(byName(result)).toBe(true);
    expectAttemptsRules(result);
    expect(result.report).toContain(
      'ν-net: the exact Route B decides the query the pipeline left Unknown (NU-050).\n' +
      '=== ν-net Route B: name-aware state-class graph (NU-050) ===\n',
    );
  });

  it('ignore: Route B, tried for the unknown, proves the bound only vacuously and is refused', async () => {
    // [NU-050] s27, [VER-006]: under `ignore` the environment places never receive a token, so
    // `F1` and `F2` never fire and Route B's proof is vacuous. The `unknown` stays.
    const m = twoMints(false);
    const result = await withoutZ3(() => m.verifier(placeBound(m.p.done, 0), true, 100_000, ignore()).verify());
    expect(unknownReason(result)).toContain(
      'Route B did not decide: environment places present but not modeled (mode=ignore); a proof would be vacuous',
    );
    const routeB = attemptsOf(result).filter(a => a.phase === ROUTE_B);
    expect(routeB.map(a => a.outcome), JSON.stringify(result.attempts)).toEqual(['refused']);
    expect(byName(result)).toBe(false);
    expectAttemptsRules(result);
  });

  it('AC9: both reasons when Route B, tried for the unknown, truncates', async () => {
    const t = netT();
    const result = await withoutZ3(() => t.verify(placeBound(t.p.a, 1), true));
    const reason = unknownReason(result);
    expect(reason.startsWith(
      'z3 binary not found: /nonexistent/libpetri-z3; install z3 >= 4.8.0 or set LIBPETRI_Z3; Route B did ' +
      'not decide: ν name-aware state-class graph truncated at nuMaxClasses=50 classes (NU-050, Route B) ' +
      "with a budget place declared; the most tokens in a stored class are on 'spill' (",
    ), reason).toBe(true);
    expect(reason.endsWith(
      `or raise nuMaxClasses. (NU-050) [attempts: IC3/PDR query declined; ${ROUTE_B} truncated at nuMaxClasses=50]`,
    ), reason).toBe(true);
    // The report says what Route B did and ends with the reason, attempts included.
    expect(result.report).toContain(
      'ν-net: Route B, tried for the query the pipeline left Unknown, did not decide (NU-050): ν name-aware ' +
      'state-class graph truncated at nuMaxClasses=50 classes',
    );
    expect(result.report.endsWith(`UNKNOWN: ${reason}`), result.report).toBe(true);
    // The pipeline's route stays.
    expect(result.route).toBe('unavailable');
    expect(listed(result)).toEqual(['IC3/PDR query declined', `${ROUTE_B} truncated`]);
    const routeB = attemptsOf(result)[1]!;
    expect(routeB.limit).toEqual({ name: 'nuMaxClasses', value: 50 });
    expect(routeB.place).toBe('spill');
    expect(byName(result)).toBe(false);
    expectAttemptsRules(result);
  });

  it('VER-013: a stopped call keeps the stop reason, its last attempt stopped at the total budget', async () => {
    const m = twoMints(false);
    const result = await SmtVerifier.forNet(m.net)
      .initialMarking(mk => mk.tokens(m.p.budget, 2))
      .mintTransitions('F1', 'F2')
      .fragmentMode('extended')
      .carrierPlaces()
      .budgetPlaces(m.p.budget)
      .property(placeBound(m.p.done, 0))
      .totalBudget(0)
      .verify();
    expect(unknownReason(result)).toBe('total verification budget of 0 ms exhausted during net preparation');
    expect(listed(result)).toEqual(['net preparation stopped']);
    expect(attemptsOf(result)[0]!.limit).toEqual({ name: 'totalBudgetMs', value: 0 });
    expectAttemptsRules(result);
  });
});

describeZ3('NU-050 / VER-003: the verifier explains its unknowns (z3)', () => {
  it('the budgeted spill net names spill and runs Route B once', async () => {
    const m = twoMints(true);
    const budgeted = await m.verifier(placeBound(m.p.done, 0), true, 30).verify();
    const reason = unknownReason(budgeted);
    expect(reason).toContain('nuMaxClasses=30');
    expect(reason).toContain("'spill' (");
    expect(reason).not.toContain(ADVICE);
    expectAttemptsRules(budgeted);
    const routeB = attemptsOf(budgeted).filter(a => a.phase === ROUTE_B);
    expect(routeB.length, JSON.stringify(budgeted.attempts)).toBe(1);
    expect(routeB[0]!.outcome).toBe('truncated');
    expect(routeB[0]!.place).toBe('spill');
    // The phase whose run was handed over comes first, naming the join it fires.
    const handed = attemptsOf(budgeted)[attemptsOf(budgeted).findIndex(a => a.phase === ROUTE_B) - 1]!;
    expect(handed.outcome, JSON.stringify(budgeted.attempts)).toBe('refused');
    expect(handed.transition).toBe('J');
    expect(reason.endsWith(`${ROUTE_B} truncated at nuMaxClasses=30]`), reason).toBe(true);

    for (const property of [placeBound(m.p.done, 0), deadlockFree()]) {
      const unbudgeted = await m.verifier(property, false, 30).verify();
      const r = unknownReason(unbudgeted);
      expect(r).toContain('nuMaxClasses=30');
      expect(r).toContain(ADVICE);
      expectAttemptsRules(unbudgeted);
    }
  }, 60_000);

  it('VER-003 AC9: Route B truncates, then the coloured fixpoint query decides name-exactly', async () => {
    const result = await netT().verify(deadlockFree(), true);
    expect(result.verdict.type, result.report).toBe('proven');
    expect(listed(result)).toEqual([`${ROUTE_B} truncated`, 'IC3/PDR query decided']);
    const routeB = attemptsOf(result)[0]!;
    expect(routeB.limit).toEqual({ name: 'nuMaxClasses', value: 50 });
    expect(routeB.place).toBe('spill');
    expect(attemptsOf(result)[1]!.byName).toBe(true);
    expect(byName(result)).toBe(true);
    expectAttemptsRules(result);
  }, 60_000);

  it.skipIf(process.platform === 'win32')(
    'VER-013: a coloured fixpoint query the total budget stops keeps reading names exactly',
    async () => {
      // A wedged solver: the coloured query is killed at what is left of the budget.
      const dir = mkdtempSync(join(tmpdir(), 'libpetri-coloured-stop-'));
      const script = join(dir, 'z3');
      writeFileSync(script, `#!/bin/sh\nif [ "$1" = "--version" ]; then echo 'Z3 version 4.16.0 - 64 bit'; exit 0; fi\nexec sleep 30\n`, { mode: 0o755 });
      const previous = process.env[Z3_ENV];
      process.env[Z3_ENV] = script;
      try {
        const result = await netT().verify(deadlockFree(), true, 1_500);
        expect(unknownReason(result)).toBe('total verification budget of 1500 ms exhausted during IC3/PDR query');
        expect(listed(result)).toEqual([`${ROUTE_B} truncated`, 'IC3/PDR query stopped']);
        const query = attemptsOf(result)[1]!;
        expect(query.byName).toBe(true);
        expect(query.limit).toEqual({ name: 'totalBudgetMs', value: 1_500 });
      } finally {
        if (previous === undefined) delete process.env[Z3_ENV];
        else process.env[Z3_ENV] = previous;
        rmSync(dir, { recursive: true, force: true });
      }
    },
    20_000,
  );

  it('VER-003: the phases are listed in order on every route', async () => {
    // A plain chain: the enumeration decides after the linear bound hands over.
    const [p0, p1] = ['p0', 'p1'].map(n => place(n));
    const chain = PetriNet.builder('chain').transitions(
      Transition.builder('T').inputs(one(p0!)).outputs(outPlace(p1!)).action(produces()).build(),
    ).build();
    const verifier = () => SmtVerifier.forNet(chain).initialMarking(m => m.tokens(p0!, 1)).timeout(15_000);

    const violated = await verifier().property(placeBound(p1!, 0)).verify();
    expect(violated.verdict.type, violated.report).toBe('violated');
    expect(listed(violated)).toEqual(['linear bound unknown', 'state-space enumeration decided']);
    expect(attemptsOf(violated)[1]!.reason).toBe('counterexample of 1 firing(s)');
    expect(byName(violated)).toBe(false);
    expectAttemptsRules(violated);

    // The linear bound proves it structurally.
    const structural = await verifier().property(placeBound(p1!, 1)).verify();
    expect(structural.verdict.type, structural.report).toBe('proven');
    expect(listed(structural)).toEqual(['linear bound decided']);
    expect(attemptsOf(structural)[0]!.route).toBe('structural');
    expect(attemptsOf(structural)[0]!.reason).toBe('structural');
    expectAttemptsRules(structural);

    // No enumeration, no linear bound: the state-equation phase decides, and with the flat phases
    // off the fixpoint query does.
    const flat = () => verifier().property(placeBound(p1!, 1)).enumerationMaxClasses(0).linearBound(false);
    const stateEquation = await flat().verify();
    expect(stateEquation.verdict.type, stateEquation.report).toBe('proven');
    expect(listed(stateEquation)).toEqual(['state-equation phase decided']);
    expect(attemptsOf(stateEquation)[0]!.reason).toBe('state-equation');
    expectAttemptsRules(stateEquation);
    const fixpoint = await flat().stateEquationPhase(false).firingBound(false).witnessDepth(0).verify();
    expect(fixpoint.verdict.type, fixpoint.report).toBe('proven');
    expect(listed(fixpoint)).toEqual(['IC3/PDR query decided']);
    expect(attemptsOf(fixpoint)[0]!.reason).toBe('IC3/PDR');
    expect(byName(fixpoint)).toBe(false);
    expectAttemptsRules(fixpoint);
    // The witness phase hands over at its depth before the fixpoint query decides.
    const witnessed = await flat().stateEquationPhase(false).firingBound(false).verify();
    expect(listed(witnessed)).toEqual(['witness phase unknown', 'IC3/PDR query decided']);
    expect(attemptsOf(witnessed)[0]!.limit).toEqual({ name: 'witnessDepth', value: 8 });
    expectAttemptsRules(witnessed);

    // Route B decides up front on a ν-net without a budget place.
    const m = twoMints(false);
    const routeB = await m.verifier(placeBound(m.p.done, 0), false, 100_000).verify();
    expect(routeB.verdict.type, routeB.report).toBe('proven');
    expect(listed(routeB)).toEqual([`${ROUTE_B} decided`]);
    expect(attemptsOf(routeB)[0]!.reason).toBe('ν name-partition SCG (NU-050, Route B)');
    expect(byName(routeB)).toBe(true);
    expectAttemptsRules(routeB);

    // With a budget place the name-blind run is handed to Route B, which refutes it.
    const refuted = await m.verifier(placeBound(m.p.done, 0), true, 100_000).verify();
    expect(refuted.verdict.type, refuted.report).toBe('proven');
    expect(listed(refuted).slice(-2)).toEqual(['witness phase refused', `${ROUTE_B} decided`]);
    expect(byName(refuted)).toBe(true);
    expectAttemptsRules(refuted);

    // An unknown carries no decided attempt and is not name-exact.
    const t = netT();
    const unknown = await t.verify(nameAligned(t.p.a, t.p.b), true);
    expect(unknown.verdict.type).toBe('unknown');
    expectAttemptsRules(unknown);
  }, 120_000);
});
