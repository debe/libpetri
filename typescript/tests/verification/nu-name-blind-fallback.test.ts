import { expect, it, vi } from 'vitest';
import { describeZ3 } from '../fixtures/z3.js';
import { SmtVerifier } from '../../src/verification/smt-verifier.js';
import { TotalBudgetExhausted } from '../../src/verification/total-budget.js';
import { placeBound } from '../../src/verification/smt-property.js';
import { alwaysAvailable, bounded } from '../../src/verification/analysis/environment-analysis-mode.js';
import type { EnvironmentAnalysisMode } from '../../src/verification/analysis/environment-analysis-mode.js';
import { keyDrains } from '../../src/verification/analysis/name-fragment.js';
import { PetriNet } from '../../src/core/petri-net.js';
import { Transition } from '../../src/core/transition.js';
import { environmentPlace, place } from '../../src/core/place.js';
import { atLeast, one } from '../../src/core/in.js';
import { and, outPlace } from '../../src/core/out.js';
import { matchKey, matchSpec } from '../../src/core/match-spec.js';
import { nameId } from '../../src/core/name.js';
import { deadline } from '../../src/core/timing.js';
import { produces } from '../fixtures/producing-actions.js';

/**
 * The name-blind fallback of [NU-050]: the two nets of AC5 and AC6, as the adk-libpetri project
 * reported them.
 */

const byName = (s: string) => nameId(s);

/**
 * AC5, a key drain. F1 mints n onto A and B, F2 mints m onto A and ready. J joins A and B by name
 * and drains A (atLeast 1): at run time it takes only n's tokens, so m's token stays on A and G
 * marks X. The flat net empties A when J fires, so it never marks X.
 */
function drainNet() {
  const [go1, go2, budget, a, b, ready, done, x] =
    ['go1', 'go2', 'budget', 'A', 'B', 'ready', 'done', 'X'].map(n => place<string>(n));
  const net = PetriNet.builder('drain').transitions(
    Transition.builder('F1').inputs(one(go1!), one(budget!)).outputs(and(outPlace(a!), outPlace(b!)))
      .action(produces()).build(),
    Transition.builder('F2').inputs(one(go2!), one(budget!)).outputs(and(outPlace(a!), outPlace(ready!)))
      .action(produces()).build(),
    Transition.builder('J').inputs(atLeast(1, a!), one(b!), one(ready!))
      .match(matchSpec(matchKey(a!, byName), matchKey(b!, byName)))
      .outputs(outPlace(done!)).action(produces()).build(),
    Transition.builder('G').inputs(one(a!), one(done!)).outputs(outPlace(x!)).action(produces()).build(),
  ).build();
  const p = { go1: go1!, go2: go2!, budget: budget!, b: b!, done: done!, x: x! };
  const verifier = (budgeted: boolean) => {
    const v = SmtVerifier.forNet(net)
      .initialMarking(m => m.tokens(p.go1, 1).tokens(p.go2, 1).tokens(p.budget, 2))
      .mintTransitions('F1', 'F2')
      .fragmentMode('extended')
      .carrierPlaces()
      .assumeAtomicFiring(true)
      .timeout(30_000);
    return budgeted ? v.budgetPlaces(p.budget) : v;
  };
  return { net, p, verifier };
}

/**
 * AC6, a refuted counterexample. F1 mints onto A, F2 onto B, J joins A and B by name: the names
 * differ, so J never fires and done stays empty. The flat net fires J on the two names.
 */
function twoMintsNet() {
  const [budget, a, b, done] = ['budget', 'A', 'B', 'done'].map(n => place<string>(n));
  const job = environmentPlace<string>('job');
  const job2 = environmentPlace<string>('job2');
  const transitions = [
    Transition.builder('F1').inputs(one(job.place), one(budget!)).outputs(outPlace(a!)).action(produces()).build(),
    Transition.builder('F2').inputs(one(job2.place), one(budget!)).outputs(outPlace(b!)).action(produces()).build(),
    Transition.builder('J').inputs(one(a!), one(b!))
      .match(matchSpec(matchKey(a!, byName), matchKey(b!, byName)))
      .outputs(and(outPlace(budget!), outPlace(done!))).action(produces()).build(),
  ];
  const net = PetriNet.builder('two_mints').transitions(...transitions).build();
  const on = (n: PetriNet, mode: EnvironmentAnalysisMode, budgeted: boolean) => {
    const v = SmtVerifier.forNet(n)
      .initialMarking(m => m.tokens(budget!, 2))
      .environmentPlaces(job, job2)
      .environmentMode(mode)
      .mintTransitions('F1', 'F2')
      .fragmentMode('extended')
      .carrierPlaces()
      .property(placeBound(done!, 0))
      .timeout(30_000);
    return budgeted ? v.budgetPlaces(budget!) : v;
  };
  const verifier = (mode: EnvironmentAnalysisMode, budgeted: boolean) => on(net, mode, budgeted);
  return { transitions, p: { budget: budget!, a: a! }, on, verifier };
}

it('keyDrains names the atLeast input of J on its key A', () => {
  expect(keyDrains(drainNet().net)).toEqual([{ transition: 'J', place: 'A', kind: 'at_least' }]);
});

describeZ3('NU-050 name-blind fallback', () => {
  it('AC5: a key drain refuses the name-blind proof of placeBound(X, 0), naming J and A', async () => {
    const { p, verifier } = drainNet();
    const result = await verifier(true).property(placeBound(p.x, 0)).verify();
    expect(result.verdict.type, result.report).toBe('unknown');
    const reason = result.verdict.type === 'unknown' ? result.verdict.reason : '';
    expect(reason).toBe(
      "ν-join 'J' drains match key 'A' (at_least): at run time it consumes one name's tokens, the " +
      'name-blind encoding consumes every token, so the encoding does not over-approximate the net (NU-050) ' +
      // [VER-003]: the reason ends with every phase that ran.
      '[attempts: linear bound unknown; witness phase unknown at witnessDepth=8; IC3/PDR query refused]',
    );
    const refused = result.attempts?.[result.attempts.length - 1];
    expect([refused?.transition, refused?.place]).toEqual(['J', 'A']);
  }, 60_000);

  // Every proving exit passes the guard, here on a bound that holds (`ready` is marked once, so
  // J fires once): the linear bound proves it, and the fixpoint query without it.
  for (const linear of [true, false]) {
    it(`AC5: a key drain refuses the name-blind proof of placeBound(done, 1) with linearBound(${linear})`, async () => {
      const { p, verifier } = drainNet();
      const result = await verifier(true).property(placeBound(p.done, 1)).linearBound(linear).verify();
      expect(result.verdict.type, result.report).toBe('unknown');
      const reason = result.verdict.type === 'unknown' ? result.verdict.reason : '';
      // The linear bound's refusal is the only phase; Spacer's follows the witness phase.
      const drain =
        "ν-join 'J' drains match key 'A' (at_least): at run time it consumes one name's tokens, the " +
        'name-blind encoding consumes every token, so the encoding does not over-approximate the net (NU-050)';
      expect(reason, result.report).toBe(
        linear ? drain : `${drain} [attempts: witness phase unknown at witnessDepth=8; IC3/PDR query refused]`,
      );
      expect(result.report.includes('PROVEN (structural)'), result.report).toBe(linear);
    }, 60_000);
  }

  it('AC5: without a budget place placeBound(X, 0) is not proven either', async () => {
    const { p, verifier } = drainNet();
    const result = await verifier(false).property(placeBound(p.x, 0)).verify();
    expect(result.verdict.type, result.report).toBe('unknown');
  }, 60_000);

  for (const [label, mode] of [['alwaysAvailable', alwaysAvailable()], ['bounded(1)', bounded(1)]] as const) {
    for (const budgeted of [false, true]) {
      it(`AC6: placeBound(done, 0) is proven by Route B under ${label}, ${budgeted ? 'with' : 'without'} a budget place`, async () => {
        const result = await twoMintsNet().verifier(mode, budgeted).verify();
        expect(result.verdict.type, result.report).toBe('proven');
        expect(result.route).toBe('nu-scg');
        expect(result.counterexampleTransitions).toEqual([]);
        if (budgeted) {
          // The name-blind run that fires J on two names reached the guard, which Route B refuted.
          expect(result.report).toContain('ν-net: the exact Route B refutes the name-blind counterexample (NU-050).\n');
        }
      }, 60_000);
    }
  }

  for (const depth of [8, 0]) {
    it(`a name-blind violation whose run fires no matched transition stays violated (witnessDepth ${depth})`, async () => {
      // F1 marks B; Route B declines the key-drain net, and the run fires no join.
      const { p, verifier } = drainNet();
      const result = await verifier(true).property(placeBound(p.b, 0)).witnessDepth(depth).verify();
      expect(result.verdict.type, result.report).toBe('violated');
      expect(result.route).toBe('smt');
      expect(result.counterexampleTransitions).not.toContain('J');
      expect(result.report).toContain(
        'Note: the counterexample fires no matched (ν-join) transition, so name equality does not ' +
        'bear on it (NU-050).\n',
      );
    }, 60_000);

    it(`a total-budget stop in the confirming Route B is Route B not deciding (witnessDepth ${depth})`, async () => {
      // [VER-013]: the stop lands as Route B starts. The run that fires no join stays violated,
      // the one that fires J is unknown with the stop as the reason Route B did not decide. The
      // reason names the step that was running, never Route B about to start, as in Rust and Java.
      const step = depth > 0 ? 'witness phase' : 'IC3/PDR query';
      const { p, verifier } = drainNet();
      const stopAtRouteB = () => vi.spyOn(SmtVerifier.prototype as any, 'routeB')
        .mockImplementationOnce(() => { throw new TotalBudgetExhausted(5); });
      const spy = stopAtRouteB();
      try {
        const kept = await verifier(true).property(placeBound(p.b, 0)).witnessDepth(depth).verify();
        expect(spy).toHaveBeenCalledTimes(1);
        expect(kept.verdict.type, kept.report).toBe('violated');
        expect(kept.report).toContain('the counterexample fires no matched (ν-join) transition');
      } finally {
        spy.mockRestore();
      }
      const spy2 = stopAtRouteB();
      try {
        const unknown = await verifier(true).property(placeBound(p.done, 0)).witnessDepth(depth).verify();
        expect(spy2).toHaveBeenCalledTimes(1);
        expect(unknown.verdict.type, unknown.report).toBe('unknown');
        const reason = unknown.verdict.type === 'unknown' ? unknown.verdict.reason : '';
        expect(reason).toContain("fires the matched transition(s) 'J'");
        expect(reason).toContain(
          `Route B did not decide: total verification budget of 5 ms exhausted during ${step} (NU-050)`,
        );
      } finally {
        spy2.mockRestore();
      }
    }, 60_000);

    it(`a name-blind violation Route B cannot decide is unknown when its run fires a join (witnessDepth ${depth})`, async () => {
      const { p, verifier } = drainNet();
      const result = await verifier(true).property(placeBound(p.done, 0)).witnessDepth(depth).verify();
      expect(result.verdict.type, result.report).toBe('unknown');
      const reason = result.verdict.type === 'unknown' ? result.verdict.reason : '';
      expect(reason).toContain("the name-blind counterexample fires the matched transition(s) 'J', whose name " +
        'equality the encoding does not check, and Route B did not decide: ν-net Route B (EXTENDED) declined');
      // [VER-003]: the phase whose run was handed to Route B is listed before it.
      const phase = depth > 0 ? 'witness phase' : 'IC3/PDR query';
      expect(reason.endsWith(
        `(NU-050) [attempts: linear bound unknown; ${phase} refused; Route B (ν name-partition graph) declined]`,
      ), reason).toBe(true);
      expect(result.attempts?.[1]?.transition, JSON.stringify(result.attempts)).toBe('J');
      expect(result.counterexampleTransitions).toEqual([]);
    }, 60_000);
  }

  it('a name-blind violation without a replayed run is unknown, naming every matched transition', async () => {
    const { p, verifier } = drainNet();
    const result = await verifier(true).property(placeBound(p.done, 0))
      .witnessDepth(0).counterexampleReplay(false).verify();
    expect(result.verdict.type, result.report).toBe('unknown');
    const reason = result.verdict.type === 'unknown' ? result.verdict.reason : '';
    expect(reason.startsWith(
      "the name-blind counterexample was not replayed, so it may fire the matched transition(s) 'J', " +
      'whose name equality the encoding does not check, and Route B did not decide: ',
    ), reason).toBe(true);
    expect(reason.endsWith(
      '(NU-050) [attempts: linear bound unknown; IC3/PDR query refused; Route B (ν name-partition graph) declined]',
    ), reason).toBe(true);
  }, 60_000);

  it('Route B confirms under the selected conflict priority, budget place or not', async () => {
    // [NU-052]: H pre-empts L on C, so under conflict priority X stays empty; read
    // priority-blind, L marks it. A budget place must not flip the verdict.
    const { transitions, on } = twoMintsNet();
    const [c, q, x, y] = ['C', 'Q', 'X', 'Y'].map(n => place<string>(n));
    const net = PetriNet.builder('two_mints_conflict').transitions(
      ...transitions,
      Transition.builder('H').priority(10).inputs(one(c!), one(q!)).outputs(outPlace(y!)).action(produces()).build(),
      Transition.builder('L').inputs(one(c!)).outputs(outPlace(x!)).action(produces()).build(),
    ).build();
    for (const atomic of [true, false]) {
      for (const budgeted of [false, true]) {
        const result = await on(net, alwaysAvailable(), budgeted)
          .initialMarking(m => m.tokens(place<string>('budget'), 2).tokens(c!, 1).tokens(q!, 1))
          .prioritySemantics('conflict')
          .assumeAtomicFiring(atomic)
          .property(placeBound(x!, 0))
          .verify();
        const tag = `atomic=${atomic} budget=${budgeted}`;
        expect(result.verdict.type, `${tag}\n${result.report}`).toBe('proven');
        expect(result.route, tag).toBe('nu-scg');
      }
    }
  }, 120_000);

  it('a Route B violation under conflict priority on a net with a reapable transition decides', async () => {
    // [NU-052]: J has a deadline, so it is read as reapable and conflict priority never applies;
    // Route B's verdict under NONE is the specified answer. F mints one name onto A and B.
    const budget = place<string>('budget');
    const [a, b, done] = ['A', 'B', 'done'].map(n => place<string>(n));
    const job = environmentPlace<string>('job');
    const net = PetriNet.builder('reapable_join').transitions(
      Transition.builder('F').inputs(one(job.place), one(budget)).outputs(and(outPlace(a!), outPlace(b!)))
        .action(produces()).build(),
      Transition.builder('J').inputs(one(a!), one(b!)).timing(deadline(1000))
        .match(matchSpec(matchKey(a!, byName), matchKey(b!, byName)))
        .outputs(outPlace(done!)).action(produces()).build(),
    ).build();
    for (const semantics of ['conflict', 'none'] as const) {
      const result = await SmtVerifier.forNet(net)
        .initialMarking(m => m.tokens(budget, 1))
        .environmentPlaces(job)
        .environmentMode(alwaysAvailable())
        .mintTransitions('F')
        .fragmentMode('extended')
        .carrierPlaces()
        .budgetPlaces(budget)
        .prioritySemantics(semantics)
        .property(placeBound(done!, 0))
        .timeout(30_000)
        .verify();
      expect(result.verdict.type, `${semantics}\n${result.report}`).toBe('violated');
      expect(result.route, semantics).toBe('nu-scg');
      expect(result.report).toContain('ν-net: the exact Route B confirms the name-blind counterexample');
    }
  }, 60_000);

  it('a marked coloured place is named as why Route B did not decide', async () => {
    const { p, verifier } = twoMintsNet();
    const result = await verifier(alwaysAvailable(), true)
      .initialMarking(m => m.tokens(p.budget, 2).tokens(p.a, 1))
      .verify();
    expect(result.verdict.type, result.report).toBe('unknown');
    const reason = result.verdict.type === 'unknown' ? result.verdict.reason : '';
    expect(reason).toContain("'J'");
    expect(reason.endsWith(
      "Route B did not decide: coloured place 'A' holds a token in the initial marking, which " +
        'Route B does not model (NU-050) [attempts: linear bound unknown; witness phase refused; ' +
        'Route B (ν name-partition graph) declined]',
    ), reason).toBe(true);
  }, 60_000);

  it('the EXTENDED decline note names the name-blind pipeline, not an over-approximation', async () => {
    // Without a budget place Route B runs in the pipeline and declines the key-drain net.
    const { p, verifier } = drainNet();
    const result = await verifier(false).property(placeBound(p.x, 0)).verify();
    expect(result.report).toContain('; verified via the name-blind pipeline instead (NU-050).');
    expect(result.report).not.toContain('sound over-approximation');
  }, 60_000);

  it('the EXTENDED decline note names a marked coloured place', async () => {
    const { p, verifier } = twoMintsNet();
    const result = await verifier(alwaysAvailable(), false)
      .initialMarking(m => m.tokens(p.budget, 2).tokens(p.a, 1))
      .verify();
    expect(result.report).toContain(
      "ν-net Route B (EXTENDED) declined: coloured place 'A' holds a token in the initial marking, " +
        'which Route B does not model; verified via the name-blind pipeline instead (NU-050).',
    );
  }, 60_000);
});
