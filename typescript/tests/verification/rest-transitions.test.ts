import { describe, expect, it } from 'vitest';
import { SmtVerifier } from '../../src/verification/smt-verifier.js';
import type { SmtVerificationResult } from '../../src/verification/smt-verification-result.js';
import {
  deadlockFree, joinedOrDeadLettered, nameAligned, placeBound, unreachable, type SmtProperty,
} from '../../src/verification/smt-property.js';
import { StateSpaceCache, resolveStateSpace } from '../../src/verification/state-space-cache.js';
import { stateSpaceBuildCount } from '../../src/verification/scg-verifier.js';
import { conflictDemand } from '../../src/verification/in-flight.js';
import { flatten } from '../../src/verification/encoding/net-flattener.js';
import type { FlatNet } from '../../src/verification/encoding/flat-net.js';
import { blockingRows, restRoles } from '../../src/verification/rest-transitions.js';
import { successors } from '../../src/verification/z3/abstract-replayer.js';
import { searchWithinCounts } from '../../src/verification/z3/parikh-search.js';
import { replayRun } from '../../src/verification/z3/bounded-run.js';
import { alwaysAvailable, arrivals, bounded } from '../../src/verification/analysis/environment-analysis-mode.js';
import { OpenNetContract, verifyOpenNet } from '../../src/verification/open-net/index.js';
import { MarkingState } from '../../src/verification/marking-state.js';
import { BitmapNetExecutor } from '../../src/runtime/bitmap-net-executor.js';
import { PrecompiledNetExecutor } from '../../src/runtime/precompiled-net-executor.js';
import type { EventStore } from '../../src/event/event-store.js';
import { PetriNet } from '../../src/core/petri-net.js';
import { SubnetDef } from '../../src/core/subnet-def.js';
import { Transition } from '../../src/core/transition.js';
import { environmentPlace, place } from '../../src/core/place.js';
import { exactly, one } from '../../src/core/in.js';
import { andPlaces, outPlace } from '../../src/core/out.js';
import { matchKey, matchSpec } from '../../src/core/match-spec.js';
import { nameId } from '../../src/core/name.js';
import { deadline, delayed, exact, window, type Timing } from '../../src/core/timing.js';
import { tokenOf } from '../../src/core/token.js';
import { produces } from '../fixtures/producing-actions.js';
import { describeZ3 } from '../fixtures/z3.js';

/** [VER-026]: rest transitions, on every route and for every refusal. */

interface Row {
  readonly in?: readonly string[];
  readonly out?: readonly string[];
  readonly read?: readonly string[];
  readonly inhibit?: readonly string[];
  readonly reset?: readonly string[];
  /** Match the inputs by name, each `n` tokens of it (default 1). */
  readonly match?: number;
  readonly timing?: Timing;
  readonly priority?: number;
}

function net(rows: Record<string, Row>): PetriNet {
  const b = PetriNet.builder('rest');
  for (const [name, r] of Object.entries(rows)) {
    const ins = (r.in ?? []).map(n => place<unknown>(n));
    let t = Transition.builder(name)
      .inputs(...ins.map(p => ((r.match ?? 1) > 1 ? exactly(r.match!, p) : one(p))));
    if (r.match !== undefined) t = t.match(matchSpec(...ins.map(p => matchKey(p, (v: unknown) => nameId(String(v))))));
    const outs = (r.out ?? []).map(n => place(n));
    if (outs.length > 0) t = t.outputs(outs.length === 1 ? outPlace(outs[0]!) : andPlaces(...outs)).action(produces());
    for (const n of r.read ?? []) t = t.read(place(n));
    for (const n of r.inhibit ?? []) t = t.inhibitor(place(n));
    for (const n of r.reset ?? []) t = t.reset(place(n));
    if (r.timing !== undefined) t = t.timing(r.timing);
    if (r.priority !== undefined) t = t.priority(r.priority);
    b.transition(t.build());
  }
  return b.build();
}

type Configure = (v: SmtVerifier) => SmtVerifier;

function verifier(
  n: PetriNet, marking: Record<string, number>, property: SmtProperty, rest: readonly string[], configure: Configure = v => v,
): SmtVerifier {
  return configure(SmtVerifier.forNet(n)
    .initialMarking(m => { for (const [p, k] of Object.entries(marking)) m.tokens(place(p), k); })
    .property(property).timeout(20_000).restTransitions(...rest));
}

const run = (...args: Parameters<typeof verifier>): Promise<SmtVerificationResult> => verifier(...args).verify();

const never = (...names: string[]): SmtProperty => unreachable(new Set(names.map(n => place(n))));

/** Only the named phases of the solver pipeline: no enumeration, and each phase before the query off. */
const smt = (on: { bound?: boolean; equation?: boolean; firing?: boolean; witness?: number } = {}): Configure => v => v
  .enumerationMaxClasses(0).linearBound(on.bound ?? false).stateEquationPhase(on.equation ?? false)
  .firingBound(on.firing ?? false).witnessDepth(on.witness ?? 0);

const classes = (r: SmtVerificationResult): number => Number(/tate classes: (\d+)/.exec(r.report)?.[1] ?? NaN);

function expectUnknown(r: SmtVerificationResult, ...parts: string[]): void {
  expect(r.verdict.type, r.report).toBe('unknown');
  if (r.verdict.type === 'unknown') for (const p of parts) expect(r.verdict.reason).toContain(p);
}

/** Criterion 1: `c` outlives the answer, and `next` opens the next turn. */
const TURN: Record<string, Row> = {
  a: { in: ['in'], out: ['y', 'ans'] },
  c: { in: ['y'] },
  next: { in: ['ans'], out: ['in'] },
};
const Y1 = placeBound(place('y'), 1);

/** {@link TURN} with a counter of turns, so a second turn is a violation that needs `c` before `next`. */
const COUNTED: Record<string, Row> = { ...TURN, a: { in: ['in'], out: ['y', 'ans', 'turns'] } };
const ONE_TURN = placeBound(place('turns'), 1);

/** {@link TURN} that ends: every run is finite, and `y` with `fin` marked needs an unguarded `next`. */
const ENDS: Record<string, Row> = { ...TURN, next: { in: ['ans'], out: ['fin'] } };

describe('VER-026 enumeration', () => {
  it('fires a listed transition only at rest (AC1)', async () => {
    const without = await run(net(TURN), { in: 1 }, Y1, [], v => v.linearBound(false).enumerationMaxClasses(20));
    expect(without.verdict.type, without.report).toBe('violated');
    expect(without.counterexampleTransitions).toEqual(['a', 'next', 'a']);
    const r = await run(net(TURN), { in: 1 }, Y1, ['next'], v => v.linearBound(false));
    expect(r.verdict.type, r.report).toBe('proven');
    expect(r.route).toBe('enumeration');
    expect(classes(r)).toBe(3);
    expect(r.report).toContain('Rest transitions (VER-026): next. ');
    expect(r.report).toContain('enable no unlisted transition, no action is in flight and no token accepted from outside');
    expect(r.report).not.toContain('closed graph never fires');
  });

  it('decides a session that never ends, with and without its stop', async () => {
    const rows: Record<string, Row> = {
      answer: { in: ['userIn'], out: ['eventOut', 'junk'] },
      'turn:next': { in: ['eventOut'], out: ['userIn'], reset: ['junk'] },
    };
    const sinks: Configure = v => v.sinkPlaces(place('eventOut'), place('stopped'));
    const goesOn = await run(net(rows), { userIn: 1 }, deadlockFree(), ['turn:next'], sinks);
    expect(goesOn.verdict.type, goesOn.report).toBe('proven');
    // `answer` is split (VER-004), since `turn:next` resets its output `junk`: one class in flight.
    expect(classes(goesOn)).toBe(3);
    const stops = await run(
      net({ ...rows, 'turn:stop': { in: ['eventOut'], out: ['stopped'] } }), { userIn: 1 }, deadlockFree(),
      ['turn:next', 'turn:stop'], sinks,
    );
    expect(stops.verdict.type, stops.report).toBe('violated');
    expect(stops.counterexampleTransitions).toEqual(['answer', 'complete:answer', 'turn:stop']);
  });

  it('changes nothing with no transition listed (AC2)', async () => {
    const strip = (r: SmtVerificationResult) => ({ ...r, elapsedMs: 0 });
    const base = () => SmtVerifier.forNet(net(TURN)).initialMarking(m => m.tokens(place('in'), 1)).property(Y1)
      .linearBound(false).enumerationMaxClasses(20);
    const plain = await base().verify();
    const empty = await base().restTransitions().verify();
    expect(strip(empty).report).toBe(strip(plain).report);
    expect(empty.counterexampleTransitions).toEqual(plain.counterexampleTransitions);
    expect(plain.report).not.toContain('VER-026');
  });

  it('fires two listed transitions enabled together in either order (AC4)', async () => {
    const n = net({ n1: { in: ['ans'], out: ['x'] }, n2: { in: ['ans'], out: ['z'] } });
    for (const [target, step] of [['x', 'n1'], ['z', 'n2']] as const) {
      const r = await run(n, { ans: 1 }, never(target), ['n1', 'n2']);
      expect(r.verdict.type, r.report).toBe('violated');
      expect(r.counterexampleTransitions).toEqual([step]);
    }
  });

  it('counts a marking that enables only a listed transition as no rest', async () => {
    const r = await run(net({ next: { in: ['ans'], out: ['ans'] } }), { ans: 1 }, deadlockFree(), ['next']);
    expect(r.verdict.type, r.report).toBe('proven');
  });

  it('names a listed transition a closed graph never fires (AC12)', async () => {
    const ticking = { ...TURN, tick: { in: ['clock'], out: ['clock'] } };
    const r = await run(net(ticking), { in: 1, clock: 1 }, Y1, ['next'], v => v.linearBound(false));
    expect(r.verdict.type, r.report).toBe('proven');
    expect(r.route).toBe('enumeration');
    expect(r.report).toContain("the closed graph never fires the rest transition 'next'");
    const truncated = await run(
      net(ticking), { in: 1, clock: 1 }, never('y'), ['next'], v => v.linearBound(false).enumerationMaxClasses(2));
    expect(truncated.verdict.type, truncated.report).toBe('violated');
    expect(truncated.report).not.toContain('closed graph never fires');
  });

  it('proves an arrival during an action unreachable, and says what it rests on (AC3)', async () => {
    const n = net({
      u: { in: ['p'], out: ['q'] }, w: { in: ['q', 's'], out: ['bad'] }, v: { in: ['q'], out: ['t'] },
      next: { in: ['r'], out: ['s'] },
    });
    const r = await run(n, { p: 1, r: 1 }, never('bad'), ['next']);
    expect(r.verdict.type, r.report).toBe('proven');
    expect(r.report).toContain('The verifier cannot check the host');
    expect((await run(n, { p: 1, r: 1 }, never('bad'), [])).verdict.type).toBe('violated');
  });
});

describe('VER-026 completion steps (VER-004)', () => {
  it('an action in flight blocks a listed transition', async () => {
    // `k` tests `q`, so `u` is split; `s` may not arrive between its two steps.
    const n = net({
      u: { in: ['p'], out: ['q'] }, w: { in: ['q', 's'], out: ['bad'] }, v: { in: ['q'], out: ['t'] },
      k: { in: ['off'], inhibit: ['q'] }, next: { in: ['r'], out: ['s'] },
    });
    for (const configure of [((v) => v) as Configure, smt()]) {
      const r = await run(n, { p: 1, r: 1 }, never('bad'), ['next'], configure);
      expect(r.report).toContain('In-flight actions (VER-004)');
      expect(r.verdict.type, r.report).toBe('proven');
    }
  });
});

describe('VER-026 premise: a host that injects at rest (AC3)', () => {
  const rows: Record<string, Row> = {
    u: { in: ['p'], out: ['q'] }, w: { in: ['q', 's'], out: ['bad'] }, v: { in: ['q'], out: ['t'] },
    next: { in: ['r'], out: ['s'] },
  };

  /** Every marking the guarded net reaches from one token in `p` and `r`, as `place:count` lists. */
  function reachable(): Set<string> {
    const f = flatten(net(rows), new Set(), alwaysAvailable());
    const flat: FlatNet = { ...f, restRoles: restRoles({ listed: new Set(['next']), arrivalSteps: new Set() }, f) };
    const seen = new Map<string, readonly number[]>();
    const show = (m: readonly number[]) => f.places.map((p, i) => `${p.name}:${m[i]}`).sort().join(' ');
    const todo: (readonly number[])[] = [f.places.map(p => (p.name === 'p' || p.name === 'r' ? 1 : 0))];
    for (let m = todo.pop(); m !== undefined; m = todo.pop()) {
      if (seen.has(show(m))) continue;
      seen.set(show(m), m);
      todo.push(...successors(m, flat).map(s => s.state));
    }
    return new Set(seen.keys());
  }

  /** Runs the net without `next`, whose step the host takes: at rest, or while `u` is in flight. */
  async function host(kind: 'bitmap' | 'precompiled', atRest: boolean): Promise<string[]> {
    const { next: _host, ...own } = rows;
    let open!: () => void;
    const gate = new Promise<void>(resolve => { open = resolve; });
    const executed = net(own).bindActionsWithResolver(name => (name !== 'u' ? null : async ctx => {
      await gate;
      ctx.output(place('q'), null);
    }));
    const seen: string[] = [];
    let taken = 0;
    const record = (): void => {
      const { marking } = executor.snapshot();
      const count = (p: string): number => (p === 'r' ? 1 - taken : marking.get(p)?.length ?? 0);
      seen.push(['p', 'q', 's', 'bad', 't', 'r'].map(p => `${p}:${count(p)}`).sort().join(' '));
    };
    const store: EventStore = {
      append: e => { if (e.type === 'transition-completed') record(); },
      events: () => [], isEnabled: () => true, size: () => 0, isEmpty: () => true,
    };
    const arrives = environmentPlace('s');
    const options = { eventStore: store, environmentPlaces: new Set([arrives]) };
    const tokens = new Map([[place('p'), [tokenOf(null)]]]);
    const executor = kind === 'bitmap'
      ? new BitmapNetExecutor(executed, tokens, options) : new PrecompiledNetExecutor(executed, tokens, options);
    const turn = () => new Promise<void>(resolve => setImmediate(resolve));
    const settled = async () => { while (!executor.isQuiescent() || executor.snapshot().actionInFlight) await turn(); };
    const running = executor.run();
    if (atRest) {
      open();
      while (seen.length === 0) await turn();
      await settled();
    } else {
      while (!executor.snapshot().actionInFlight) await turn();
    }
    taken = 1;
    await executor.inject(arrives, tokenOf(null));
    if (atRest) record();
    open();
    while (seen.length < (atRest ? 3 : 2)) await turn();
    executor.drain();
    await running;
    return seen;
  }

  for (const kind of ['bitmap', 'precompiled'] as const) {
    it(`${kind}: at rest every marking is one the verified net reaches, earlier not`, async () => {
      const verified = reachable();
      const kept = await host(kind, true);
      expect(kept).toHaveLength(3);
      for (const m of kept) expect(verified, m).toContain(m);
      const early = await host(kind, false);
      expect(early.at(-1)).toContain('bad:1');
      expect(verified).not.toContain(early.at(-1));
    });
  }
});

describe('VER-026 two blocking transitions', () => {
  const n = PetriNet.builder('two-blockers').transitions(
    Transition.builder('w1').inputs(one(place('p'))).build(),
    Transition.builder('w2').inputs(one(place('q'))).build(),
    Transition.builder('next').inputs(one(place('r'))).outputs(outPlace(place('z'))).action(produces()).build(),
  ).build();

  it('each of them blocks on the enumeration', async () => {
    const r = await run(n, { q: 1, r: 1 }, never('q', 'z'), ['next']);
    expect(r.verdict.type, r.report).toBe('proven');
  });

  it('each of them blocks a flat row', () => {
    const f = flatten(n, new Set(), alwaysAvailable());
    const roles: FlatNet = { ...f, restRoles: restRoles({ listed: new Set(['next']), arrivalSteps: new Set() }, f) };
    expect(blockingRows(roles, false)).toHaveLength(2);
  });
});

describe('VER-026 stubborn sets', () => {
  /** Forks into `k` chains of two steps that outlive the answer. */
  const forked = (k: number): Record<string, Row> => {
    const rows: Record<string, Row> = {
      fork: { in: ['in'], out: ['ans', ...Array.from({ length: k }, (_, i) => `s${i}_0`)] },
      next: { in: ['ans'], out: ['in'] },
    };
    for (let i = 0; i < k; i++) {
      rows[`t${i}_0`] = { in: [`s${i}_0`], out: [`s${i}_1`] };
      rows[`t${i}_1`] = { in: [`s${i}_1`] };
    }
    return rows;
  };

  it('keeps the verdict of the full guarded graph in fewer classes (AC11)', async () => {
    const reduced = await run(net(forked(3)), { in: 1 }, deadlockFree(), ['next']);
    const full = await run(net(forked(3)), { in: 1 }, deadlockFree(), ['next'], v => v.partialOrderReduction(false));
    expect(reduced.verdict.type, reduced.report).toBe('proven');
    expect(full.verdict.type, full.report).toBe('proven');
    expect(classes(full)).toBe(1 + 3 ** 3);
    expect(classes(reduced)).toBe(1 + 1 + 2 * 3);
  });

  it('expands every listed transition at rest', async () => {
    // Independent, so a stubborn set of the two would hold one of them; both steps are the host's.
    const n = net({ n1: { in: ['p'], out: ['x'] }, n2: { in: ['q'], out: ['z'] } });
    const r = await run(n, { p: 1, q: 1 }, deadlockFree(), ['n1', 'n2'], v => v.sinkPlaces(place('x'), place('z')));
    expect(r.verdict.type, r.report).toBe('proven');
    expect(classes(r)).toBe(4);
  });

  it('builds the full graph beside arrival steps', async () => {
    const env = environmentPlace('mail');
    const rows = { ...forked(2), read: { in: ['mail'] } };
    const configure: Configure = v => v.environmentPlaces(env).environmentMode(arrivals(1));
    const listed = await run(net(rows), { in: 1 }, deadlockFree(), ['next'], configure);
    const full = await run(net(rows), { in: 1 }, deadlockFree(), ['next'], v => configure(v).partialOrderReduction(false));
    expect(listed.verdict.type, listed.report).toBe('proven');
    expect(listed.report).not.toContain('Stubborn-set reduction');
    expect(classes(listed)).toBe(classes(full));
  });
});

describe('VER-026 arrivals', () => {
  const env = environmentPlace('mail');
  const configure: Configure = v => v.environmentPlaces(env).environmentMode(arrivals(1, 1)).linearBound(false);
  const n = net({ ...ENDS, read: { in: ['mail'], out: ['got'] } });

  it('a token still to arrive blocks nothing', async () => {
    const r = await run(n, { in: 1 }, never('fin', 'env:arrivals[0]'), ['next'], configure);
    expect(r.verdict.type, r.report).toBe('violated');
    expect(r.counterexampleTransitions).toEqual(['a', 'c', 'next']);
  });

  it('neither an optional arrival nor its decline blocks', async () => {
    const maybe: Configure = v => v.environmentPlaces(env).environmentMode(arrivals(1)).linearBound(false);
    const r = await run(n, { in: 1 }, never('fin', 'env:optional[0]'), ['next'], maybe);
    expect(r.verdict.type, r.report).toBe('violated');
    expect(r.counterexampleTransitions).toEqual(['a', 'c', 'next']);
  });

  it('an arrived token blocks while it enables an unlisted transition', async () => {
    const peeks = net({ ...ENDS, next: { in: ['ans'], out: ['fin'], read: ['mail'] }, read: { in: ['mail'] } });
    const r = await run(peeks, { in: 1 }, never('fin'), ['next'], configure);
    expect(r.verdict.type, r.report).toBe('proven');
    expect((await run(peeks, { in: 1 }, never('fin'), [], configure)).verdict.type).toBe('violated');
  });
});

describe('VER-026 state-space cache (AC7)', () => {
  it('never shares a graph between a query with the option and one without', async () => {
    const n = net(TURN);
    const cache = new StateSpaceCache();
    const m0 = place('in');
    const ask = (rest: string[]) => SmtVerifier.forNet(n).initialMarking(m => m.tokens(m0, 1)).property(Y1)
      .linearBound(false).enumerationMaxClasses(20).stateSpaceCache(cache).restTransitions(...rest).verify();
    const before = stateSpaceBuildCount();
    expect((await ask(['next'])).verdict.type).toBe('proven');
    expect((await ask([])).verdict.type).toBe('violated');
    expect(stateSpaceBuildCount() - before).toBe(2);
    const again = await ask(['next']);
    expect(again.verdict.type).toBe('proven');
    expect(again.report).toContain('reused cached state space');
    expect((await ask(['c'])).verdict.type).toBe('violated');
    expect(stateSpaceBuildCount() - before).toBe(3);
  });

  it('keeps graphs apart that differ only in their arrival steps', () => {
    const n = net(ENDS);
    const m0 = MarkingState.builder().tokens(place('in'), 1).build();
    const cache = new StateSpaceCache();
    const ask = (steps: string[]) => resolveStateSpace(
      cache, n, [], n, m0, 1_000, null, false, { listed: new Set(['next']), arrivalSteps: new Set(steps) });
    const before = stateSpaceBuildCount();
    expect(ask([]).kind).toBe('built');
    expect(ask(['c']).kind).toBe('built');
    expect(ask([]).kind).toBe('reused');
    expect(stateSpaceBuildCount() - before).toBe(2);
  });

  it('names a never-fired listed transition from a cached graph (AC12)', async () => {
    const n = net({ ...TURN, tick: { in: ['clock'], out: ['clock'] } });
    const cache = new StateSpaceCache();
    const m0 = MarkingState.builder().tokens(place('in'), 1).tokens(place('clock'), 1).build();
    const ask = () => SmtVerifier.forNet(n).initialMarking(m0).property(Y1).linearBound(false)
      .stateSpaceCache(cache).restTransitions('next').verify();
    await ask();
    const again = await ask();
    expect(again.report).toContain('reused cached state space');
    expect(again.report).toContain("the closed graph never fires the rest transition 'next'");
  });
});

describe('VER-026 refusals (AC5)', () => {
  it('rejects a name that is not in the net', () => {
    expect(() => SmtVerifier.forNet(net(TURN)).restTransitions('next', 'zz', 'nxt'))
      .toThrow("rest transitions 'nxt', 'zz' not in the net (VER-026)");
  });

  for (const strict of [false, true]) {
    const cases: [string, Record<string, Row>, string, string][] = [
      ['a listed ν-join', { ...TURN, join: { in: ['k1', 'k2'], match: 1 } }, 'join', 'is a ν-join'],
      ...[delayed(5), exact(5), window(1, 5), deadline(5)].map((timing): [string, Record<string, Row>, string, string] => [
        `a listed ${timing.type}`, { ...TURN, later: { in: ['ans'], out: ['in'], timing } }, 'later', `has ${timing.type} timing`,
      ]),
      ['a listed delay beside an unlisted deadline',
        { ...TURN, c: { in: ['y'], timing: deadline(5) }, later: { in: ['ans'], timing: delayed(5) } }, 'later', 'has delayed timing'],
      ['an unlisted deadline', { ...TURN, c: { in: ['y'], timing: deadline(5) } }, 'c', 'has deadline timing'],
      ['an unlisted window', { ...TURN, c: { in: ['y'], timing: window(1, 5) } }, 'c', 'has window timing'],
    ];
    for (const [what, rows, name, why] of cases) {
      it(`answers unknown for ${what}${strict ? ' under assumeNoReaping' : ''}`, async () => {
        const listed = ['later', 'join'].includes(name) ? ['next', name] : ['next'];
        const r = await run(net(rows), { in: 1 }, Y1, listed, v => v.assumeNoReaping(strict));
        expectUnknown(r, `transition '${name}' ${why}`, 'VER-026');
        expect(r.route).toBe('unavailable');
        expect(r.attempts!).toHaveLength(1);
        expect(r.attempts![0]!.transition).toBe(name);
        expect(r.report).toContain('Rest transitions (VER-026): ');
        expect(() => verifier(net(rows), { in: 1 }, Y1, listed).encodeScripts()).toThrow(`'${name}' ${why}`);
      });
    }
  }

  it('rejects the option for an open-net contract, through the hook too', async () => {
    const n = net(ENDS);
    const contract = OpenNetContract.builder().arrive(1, place('in')).expect('out', 1, place('fin')).build();
    await expect(verifyOpenNet(n, contract, { configureSmt: v => v.restTransitions('next') }))
      .rejects.toThrow('open-net contract');
    await expect(verifyOpenNet(n, contract, { configureSmt: v => v.restTransitions('nope') }))
      .rejects.toThrow("'nope' not in the net");
  });
});

describeZ3('VER-026 solver routes', () => {
  it('holds a listed transition back for each of two blocking transitions', async () => {
    const twoBlockers = PetriNet.builder('two-blockers').transitions(
      Transition.builder('w1').inputs(one(place('p'))).build(),
      Transition.builder('w2').inputs(one(place('q'))).build(),
      Transition.builder('next').inputs(one(place('r'))).outputs(outPlace(place('z'))).action(produces()).build(),
    ).build();
    for (const witness of [0, 4]) {
      const r = await run(twoBlockers, { q: 1, r: 1 }, never('q', 'z'), ['next'], smt({ witness }));
      expect(r.verdict.type, r.report).toBe('proven');
    }
  });

  it('allows an unlisted delayed or exact transition, which blocks from the moment its arcs hold', async () => {
    for (const timing of [delayed(50), exact(50)]) {
      const r = await run(net({ ...TURN, c: { in: ['y'], timing } }), { in: 1 }, Y1, ['next'], smt());
      expect(r.verdict.type, r.report).toBe('proven');
    }
  });

  it('proves criterion 1 in the fixpoint query, and its certificate under the guard (AC10)', async () => {
    const r = await run(net(TURN), { in: 1 }, Y1, ['next'], smt());
    expect(r.verdict.type, r.report).toBe('proven');
    expect(r.report).toContain('PROVEN (IC3/PDR)');
    expect(r.report).toContain('Certificate check: PASSED');
    const equation = await run(net(TURN), { in: 1 }, Y1, ['next'], v => smt()(v).stateEquation(true));
    expect(equation.verdict.type, equation.report).toBe('proven');
    expect((await run(net(TURN), { in: 1 }, Y1, [], smt())).verdict.type).toBe('violated');
  });

  it('finds and replays a violation that needs the guard kept', async () => {
    const r = await run(net(COUNTED), { in: 1 }, ONE_TURN, ['next'], smt());
    expect(r.verdict.type, r.report).toBe('violated');
    expect(r.counterexampleConfirmed).toBe(true);
    expect(r.counterexampleTransitions).toEqual(['a', 'c', 'next', 'a']);
  });

  it('applies the guard to an inhibitor, a read and a listed net with nothing unlisted', async () => {
    const guards = net({
      w: { in: ['p'], out: ['p2'], inhibit: ['stop'], read: ['go'] }, next: { in: ['ans'], out: ['z'] },
    });
    const ask = (m: Record<string, number>) => run(guards, { p: 1, ans: 1, ...m }, never('p', 'z'), ['next'], smt());
    expect((await ask({ go: 1 })).verdict.type).toBe('proven');
    expect((await ask({ go: 1, stop: 1 })).verdict.type).toBe('violated');
    expect((await ask({})).verdict.type).toBe('violated');
    const alone = await run(net({ next: { in: ['ans'], out: ['z'] } }), { ans: 1 }, never('z'), ['next'], smt({ witness: 4 }));
    expect(alone.verdict.type, alone.report).toBe('violated');
  });

  it('never fires a listed transition beside an unlisted one that is always enabled', async () => {
    const n = net({ beat: { out: ['log'] }, next: { in: ['ans'], out: ['z'] } });
    const r = await run(n, { ans: 1 }, never('z'), ['next'], smt());
    expect(r.verdict.type, r.report).toBe('proven');
    expect(r.report).toContain('Certificate check: PASSED');
  });

  it('keeps the bounded witness runs under the guard (VER-025)', async () => {
    const none = await run(net(TURN), { in: 1 }, Y1, ['next'], smt({ witness: 8 }));
    expect(none.verdict.type, none.report).toBe('proven');
    expect(none.report).toContain('no run of at most 8 steps reaches a violation');
    const found = await run(net(COUNTED), { in: 1 }, ONE_TURN, ['next'], smt({ witness: 8 }));
    expect(found.verdict.type, found.report).toBe('violated');
    expect(found.report).toContain('a run of 4 steps reaches a violation');
    expect(found.counterexampleTransitions).toEqual(['a', 'c', 'next', 'a']);
  });

  it('guards every listed row of a bounded run', async () => {
    const n = net({ w: { in: ['p'] }, n1: { in: ['r'], out: ['x'] }, n2: { in: ['ans'], out: ['z'] } });
    const r = await run(n, { p: 1, r: 1, ans: 1 }, never('p', 'z'), ['n1', 'n2'], smt({ witness: 4 }));
    expect(r.verdict.type, r.report).toBe('proven');
    expect(r.report).toContain('no run of at most 4 steps reaches a violation');
  });

  it('lets an arrival still to come block nothing in the encoding', async () => {
    const configure: Configure = v => smt()(v).environmentPlaces(environmentPlace('mail')).environmentMode(arrivals(1, 1));
    const n = net({ ...ENDS, read: { in: ['mail'], out: ['got'] } });
    const r = await run(n, { in: 1 }, never('fin', 'env:arrivals[0]'), ['next'], configure);
    expect(r.verdict.type, r.report).toBe('violated');
    expect(r.counterexampleConfirmed).toBe(true);
  });

  it('keeps the bounded runs of the firing bound under the guard (VER-019)', async () => {
    const r = await run(net(ENDS), { in: 1 }, never('y', 'fin'), ['next'], smt({ firing: true }));
    expect(r.verdict.type, r.report).toBe('proven');
    expect(r.attempts!.at(-1)).toMatchObject({ phase: 'firing-bound phase', outcome: 'decided' });
    expect((await run(net(ENDS), { in: 1 }, never('y', 'fin'), [], smt({ firing: true }))).verdict.type).toBe('violated');
  });

  it('keeps the witness search of the state equation under the guard (VER-018)', async () => {
    const r = await run(net(COUNTED), { in: 1 }, ONE_TURN, ['next'], smt({ equation: true }));
    expect(r.verdict.type, r.report).toBe('violated');
    expect(r.counterexampleTransitions).toEqual(['a', 'c', 'next', 'a']);
  });

  it('keeps `next` atomic beside a reset of its output, under bounded(1) (AC8)', async () => {
    const n = net({ ...TURN, k: { in: ['abort'], reset: ['in'] } });
    const configure: Configure = v => v.environmentPlaces(environmentPlace('abort')).environmentMode(bounded(1));
    const r = await run(n, { in: 1 }, Y1, ['next'], configure);
    expect(r.verdict.type, r.report).toBe('proven');
    expect(r.route).not.toBe('enumeration');
    expect(r.report).not.toContain('inflight:next');
    expect(r.report).not.toContain('In-flight actions (VER-004)');
    const without = await run(n, { in: 1 }, Y1, [], configure);
    expect(without.verdict.type, without.report).toBe('violated');
  });

  it('reads the tokens an environment place holds, not those it could be given (AC9)', async () => {
    const n = net({ start: { in: ['e'], out: ['x'] }, next: { in: ['done'], out: ['z'] } });
    const env: Configure = v => v.environmentPlaces(environmentPlace('e'));
    for (const mode of [alwaysAvailable(), bounded(1)]) {
      for (const witness of [0, 4]) {
        const r = await run(n, { done: 1 }, never('z'), ['next'], v => smt({ witness })(env(v)).environmentMode(mode));
        expect(r.verdict.type, r.report).toBe('violated');
        expect(r.counterexampleTransitions).toEqual(['next']);
      }
    }
    // A token that has arrived blocks it: `z` with the token still there needs a later injection.
    const held = await run(n, { done: 1, e: 1 }, never('z'), ['next'], v => smt()(env(v)).environmentMode(bounded(1)));
    expect(held.counterexampleTransitions).toEqual(['start', 'next']);
  });

  it('guards the timed counterexample check (VER-023)', async () => {
    const n = net({
      e: { in: ['p'], out: ['x'], timing: exact(5) }, d: { in: ['q'], out: ['z'], timing: delayed(10) },
      next: { in: ['r'], out: ['z'] },
    });
    const r = await run(n, { p: 1, q: 1, r: 1 }, never('p', 'z'), ['next'], v => v.timedCounterexampleCheck(true));
    expect(r.verdict.type, r.report).toBe('violated');
    expect(r.counterexampleTiming, r.report).toBe('spurious-under-timing');
    const without = await run(n, { p: 1, q: 1, r: 1 }, never('p', 'z'), [], v => v.timedCounterexampleCheck(true));
    expect(without.counterexampleTiming).toBe('timed-confirmed');
  });
});

describe('VER-026 replay and searches on the flat net', () => {
  const flat = (rows: Record<string, Row>, listed: string[]): FlatNet => {
    const f = flatten(net(rows), new Set(), alwaysAvailable());
    return { ...f, restRoles: restRoles({ listed: new Set(listed), arrivalSteps: new Set() }, f) };
  };
  const f = flat(COUNTED, ['next']);
  const at = (m: Record<string, number>) => f.places.map(p => m[p.name] ?? 0);
  const row = (name: string) => f.transitions.findIndex(t => t.name === name);
  const names = (m: Record<string, number>) => successors(at(m), f).map(s => (s.step.kind === 'fire' ? s.step.transition : ''));

  it('reads one row per blocking transition, and a join only by name', () => {
    const t = (name: string) => ({ source: { name } });
    const x = t('x');
    const rows = { transitions: [x, x, t('j'), t('n')], restRoles: ['blocks', 'blocks', 'join', 'listed'] };
    expect(blockingRows(rows as any, false)).toEqual([0]);
    expect(blockingRows(rows as any, true)).toEqual([0, 2]);
  });

  it('steps a listed row only at rest', () => {
    expect(names({ y: 1, ans: 1 })).toEqual(['c']);
    expect(names({ ans: 1 })).toEqual(['next']);
  });

  it('refuses a run that fires a listed row early', () => {
    const bad = (s: readonly number[]) => s[f.placeIndex.get('turns')!]! > 1;
    expect(replayRun(f, at({ in: 1 }), [row('a'), row('next'), row('a')], bad)).toBeNull();
    expect(replayRun(f, at({ in: 1 }), [row('a'), row('c'), row('next'), row('a')], bad)?.steps).toHaveLength(4);
  });

  it('searches the counts under the guard', () => {
    const bad = (s: readonly number[]) => s[f.placeIndex.get('turns')!]! > 1;
    const counts = (c: number) => f.transitions.map(t => ({ a: 2, c, next: 1 })[t.name as 'a' | 'c' | 'next']);
    expect(searchWithinCounts(f, at({ in: 1 }), counts(0), bad).kind).toBe('none');
    expect(searchWithinCounts(f, at({ in: 1 }), counts(1), bad).kind).toBe('found');
  });
});

/** Two mints and a join that holds two different names, beside a listed `next`. */
const JOIN: Record<string, Row> = {
  mintA: { in: ['p'], out: ['a'] },
  mintB: { in: ['q'], out: ['b'] },
  join: { in: ['a', 'b'], out: ['done'], match: 1 },
  next: { in: ['answer'], out: ['z'] },
};
const JOIN_M0 = { p: 1, q: 1, answer: 1 };
const budget: Configure = v => v.budgetPlaces(place('p'), place('q')).linearBound(false);
const minted: Configure = v => v.mintTransitions('mintA', 'mintB');

describeZ3('VER-026 on ν-nets', () => {
  it('a join without a shared name blocks nothing on Route B (AC6)', async () => {
    const r = await run(net(JOIN), JOIN_M0, never('z'), ['next'], minted);
    expect(r.route).toBe('nu-scg');
    expect(r.verdict.type, r.report).toBe('violated');
    expect(r.counterexampleTransitions.at(-1)).toBe('next');
    expect(r.counterexampleTransitions).toHaveLength(3);
  });

  it('a join without a shared name blocks nothing on Route A (AC6)', async () => {
    const r = await run(net(JOIN), JOIN_M0, never('z'), ['next'], v => budget(v).witnessDepth(0));
    expect(r.route).toBe('smt');
    expect(r.report).toContain('name-coloured');
    expect(r.verdict.type, r.report).toBe('violated');
  });

  it('an enabled join, mint or drain blocks on both routes', async () => {
    // One mint onto both keys: the join is enabled by name until it fires.
    const same: Record<string, Row> = {
      mint: { in: ['p'], out: ['a', 'b'] }, join: { in: ['a', 'b'], out: ['done'], match: 1 },
      next: { in: ['answer'], out: ['z'] },
    };
    const drained: Record<string, Row> = { ...JOIN, drain: { in: ['a'] } };
    const cases: [Record<string, Row>, string, Record<string, number>, Configure][] = [
      [same, 'a', { p: 1, answer: 1 }, v => v],
      [JOIN, 'p', JOIN_M0, v => v],
      [drained, 'a', JOIN_M0, v => v.fragmentMode('extended')],
    ];
    for (const [rows, held, m0, configure] of cases) {
      const mints = Object.keys(rows).filter(t => t.startsWith('mint'));
      const b = await run(net(rows), m0, never(held, 'z'), ['next'], v => configure(v).mintTransitions(...mints));
      expect(b.route).toBe('nu-scg');
      expect(b.verdict.type, b.report).toBe('proven');
      const a = await run(net(rows), m0, never(held, 'z'), ['next'], v => configure(budget(v)).witnessDepth(0));
      expect(a.report).toContain('ν-encoding: name-coloured');
      expect(a.verdict.type, a.report).toBe('proven');
      const free = await run(net(rows), m0, never(held, 'z'), [], v => configure(v).mintTransitions(...mints));
      expect(free.verdict.type, free.report).toBe('violated');
    }
  });

  it('counts a marking that enables only a listed transition as no rest, on both routes', async () => {
    const n = net({
      mint: { in: ['p'], out: ['a', 'b'] }, join: { in: ['a', 'b'], out: ['done'], match: 1 },
      next: { in: ['done'], out: ['p'] },
    });
    const b = await run(n, { p: 1 }, deadlockFree(), ['next'], v => v.mintTransitions('mint'));
    expect(b.route).toBe('nu-scg');
    expect(b.verdict.type, b.report).toBe('proven');
    const a = await run(n, { p: 1 }, deadlockFree(), ['next'],
      v => v.budgetPlaces(place('p')).nuMaxClasses(1).linearBound(false).witnessDepth(0));
    expect(a.report).toContain('ν-encoding: name-coloured');
    expect(a.verdict.type, a.report).toBe('proven');
  });

  it('holds back a listed drain on both routes', async () => {
    const n = net({
      mint: { in: ['p'], out: ['a', 'b'] }, join: { in: ['a', 'b'], out: ['done'], read: ['go'], match: 1 },
      next: { in: ['a'], out: ['z'] }, w: { in: ['x'] },
    });
    const m0 = { p: 1, x: 1 };
    const extended: Configure = v => v.fragmentMode('extended');
    for (const [rest, verdict] of [[['next'], 'proven'], [[], 'violated']] as const) {
      const b = await run(n, m0, never('x', 'z'), rest, v => extended(v).mintTransitions('mint'));
      expect(b.route).toBe('nu-scg');
      expect(b.verdict.type, b.report).toBe(verdict);
      const a = await run(n, m0, never('x', 'z'), rest,
        v => extended(v).budgetPlaces(place('p')).linearBound(false).witnessDepth(0));
      expect(a.report).toContain('ν-encoding: name-coloured');
      expect(a.verdict.type, a.report).toBe(verdict);
    }
  });

  it('reads a read and an inhibitor arc of a blocking transition on both routes', async () => {
    const n = net({ ...JOIN, w: { in: ['x'], read: ['go'], inhibit: ['stop'] } });
    for (const [extra, verdict] of [
      [{ go: 1 }, 'proven'], [{}, 'violated'], [{ go: 1, stop: 1 }, 'violated'],
    ] as [Record<string, number>, string][]) {
      const m0 = { ...JOIN_M0, x: 1, ...extra };
      const b = await run(n, m0, never('x', 'z'), ['next'], minted);
      expect(b.route).toBe('nu-scg');
      expect(b.verdict.type, b.report).toBe(verdict);
      const a = await run(n, m0, never('x', 'z'), ['next'], v => budget(v).witnessDepth(0));
      expect(a.report).toContain('ν-encoding: name-coloured');
      expect(a.verdict.type, a.report).toBe(verdict);
    }
  });

  it('a delayed or exact transition blocks on Route B before it is ready', async () => {
    for (const timing of [delayed(50), exact(50)]) {
      const r = await run(net({ ...JOIN, w: { in: ['x'], timing } }), { ...JOIN_M0, x: 1 }, never('x', 'z'), ['next'], minted);
      expect(r.route).toBe('nu-scg');
      expect(r.verdict.type, r.report).toBe('proven');
    }
  });

  it('names a listed transition the name-partition graph never fires', async () => {
    const r = await run(
      net({ ...JOIN, tick: { in: ['clock'], out: ['clock'] } }), { ...JOIN_M0, clock: 1 }, never('z'), ['next'], minted);
    expect(r.verdict.type, r.report).toBe('proven');
    expect(r.report).toContain("the closed graph never fires the rest transition 'next'");
  });

  it('withholds a name-blind run that fires a listed transition where the counts enable a join', async () => {
    // Marked keys keep both ν routes off the net, so the name-blind pipeline stands alone.
    const configure: Configure = v => v.budgetPlaces(place('p')).linearBound(false);
    const r = await run(net(JOIN), { a: 1, b: 1, answer: 1 }, never('z', 'a'), ['next'], configure);
    expectUnknown(r, "rest transition 'next'", "matched transition 'join'", 'Route B did not decide');
    const clear = await run(net(JOIN), { a: 1, answer: 1 }, never('z', 'a'), ['next'], configure);
    expect(clear.verdict.type, clear.report).toBe('violated');
  });

  it('keeps the name-blind verdict Route B confirms (AC6)', async () => {
    // Two tokens per key: outside Route A, inside Route B.
    const pairs: Record<string, Row> = {
      mintA: { in: ['p'], out: ['a'] }, mintB: { in: ['q'], out: ['b'] },
      join: { in: ['a', 'b'], out: ['done'], match: 2 }, next: { in: ['answer'], out: ['z'] },
    };
    const r = await run(net(pairs), { p: 2, q: 2, answer: 1 }, never('z'), ['next'], budget);
    expect(r.route).toBe('nu-scg');
    expect(r.verdict.type, r.report).toBe('violated');
    expect(r.report).toContain('confirms the name-blind counterexample');
  });

  it('declines both routes when a listed transition writes a coloured place, declared a mint or not', async () => {
    const rows: Record<string, Row> = { ...JOIN, next: { in: ['answer'], out: ['a'] } };
    for (const configure of [minted, (v: SmtVerifier) => v.mintTransitions('mintA', 'mintB', 'next')]) {
      const r = await run(net(rows), JOIN_M0, joinedOrDeadLettered(place('done')), ['next'], configure);
      expectUnknown(r, "rest transition 'next' writes the coloured place 'a'");
      expect(r.attempts!.find(a => a.phase.startsWith('Route B'))?.transition).toBe('next');
    }
    // Consuming a budget place declares no mint either, and Route A says why it stood aside.
    const viaBudget = await run(net(rows), JOIN_M0, never('done'), ['next'],
      v => budget(v).budgetPlaces(place('answer')).witnessDepth(0));
    expect(viaBudget.report).toContain("(rest transition 'next' writes the coloured place 'a'");
    expect(viaBudget.report).not.toContain('ν-encoding: name-coloured');
  });

  it('declines a listed write to a place that is coloured only as a carrier', async () => {
    const n = net({
      mint: { in: ['p'], out: ['c'] }, next: { in: ['answer'], out: ['c'] }, d: { in: ['c'] },
      m2: { in: ['q'], out: ['a', 'b'] }, join: { in: ['a', 'b'], out: ['done'], match: 1 },
    });
    const r = await run(n, { p: 1, q: 1, answer: 1 }, nameAligned(place('a')), ['next'],
      v => v.fragmentMode('extended').carrierPlaces(place('c')).mintTransitions('mint', 'm2', 'next'));
    expectUnknown(r, "rest transition 'next' writes the coloured place 'c'");
  });

  it('declines a listed relay and names it before an undeclared mint', async () => {
    const rows: Record<string, Row> = {
      mint: { in: ['p'], out: ['c'] }, other: { in: ['q'], out: ['b'] }, next: { in: ['c'], out: ['a'] },
      join: { in: ['a', 'b'], out: ['done'], match: 1 },
    };
    const extended: Configure = v => v.fragmentMode('extended').carrierPlaces(place('c'));
    const r = await run(net(rows), { p: 1, q: 1 }, nameAligned(place('a')), ['next'], extended);
    expectUnknown(r, "rest transition 'next' writes the coloured place 'a'");
    if (r.verdict.type === 'unknown') expect(r.verdict.reason).not.toContain('NU-010');
    const declared = await run(net(rows), { p: 1, q: 1 }, nameAligned(place('a')), ['next'],
      v => extended(v).mintTransitions('mint', 'other'));
    expectUnknown(declared, "rest transition 'next' writes the coloured place 'a'");
  });

  it('declines Route B when an unlisted transition tests an environment place', async () => {
    for (const arc of ['in', 'read', 'inhibit'] as const) {
      const rows: Record<string, Row> = { ...JOIN, start: { [arc]: ['e'], ...(arc === 'in' ? {} : { in: ['once'] }), out: ['x'] } };
      for (const mode of [alwaysAvailable(), bounded(1)]) {
        const r = await run(net(rows), { ...JOIN_M0, once: 1 }, never('done'), ['next'],
          v => minted(v).environmentPlaces(environmentPlace('e')).environmentMode(mode));
        expectUnknown(r, "environment place 'e'");
        if (arc !== 'inhibit') expectUnknown(r, "tested by the unlisted transition 'start'");
      }
    }
    // Only the listed transition reads it: Route B decides.
    const own = await run(net({ ...JOIN, next: { in: ['answer', 'e'], out: ['z'] } }), JOIN_M0, never('z'), ['next'],
      v => minted(v).environmentPlaces(environmentPlace('e')).environmentMode(alwaysAvailable()));
    expect(own.route).toBe('nu-scg');
    expect(own.verdict.type, own.report).toBe('violated');
  });

  it('neither prunes nor is pruned under conflict priority (NU-052)', async () => {
    const rows: Record<string, Row> = {
      ...JOIN, next: { in: ['answer'], out: ['z'], priority: 5 }, stop: { in: ['answer'], out: ['s'] },
    };
    const conflict: Configure = v => minted(v).prioritySemantics('conflict');
    // `next` is held back while `stop` is enabled, so it must not prune `stop` away.
    const unlisted = await run(net(rows), JOIN_M0, never('s'), ['next'], conflict);
    expect(unlisted.route).toBe('nu-scg');
    expect(unlisted.verdict.type, unlisted.report).toBe('violated');
    // Both listed: either may go first, whatever the priority.
    const both = await run(net(rows), JOIN_M0, never('s'), ['next', 'stop'], conflict);
    expect(both.verdict.type, both.report).toBe('violated');
    expect((await run(net(rows), JOIN_M0, never('s'), [], conflict)).verdict.type).toBe('proven');
    // A listed pruner asks for no split of what feeds it.
    const fed = await run(
      net({ ...rows, pre: { in: ['early'], out: ['answer'] } }), { p: 1, q: 1, early: 1 }, never('s'), ['next'], conflict);
    expect(fed.report).not.toContain('VER-004');
    expect([...conflictDemand(net(rows)).forced]).toEqual(['next']);
    expect([...conflictDemand(net(rows), new Set(['next'])).forced]).toEqual([]);
    expect([...conflictDemand(net(rows), new Set(['stop'])).forced]).toEqual([]);
  });
});

describe('VER-026 in SubnetDef.verify (MOD-051)', () => {
  it('takes the names of the net it builds', async () => {
    const input = place('in');
    const def = SubnetDef.builder('turn').inputPort('in', input);
    for (const t of net(TURN).transitions) def.transition(t);
    const r = await def.build().verify(
      { params: undefined, portInputGenerators: { in: () => tokenOf(null) }, properties: [placeBound(place('sut/y'), 1)] },
      { environmentMode: arrivals(1), configure: v => v.restTransitions('sut/next').linearBound(false) },
    );
    const [result] = [...r.perProperty.values()];
    expect(result!.verdict.type, result!.report).toBe('proven');
    expect(result!.report).toContain('Rest transitions (VER-026): sut/next. ');
  });
});
