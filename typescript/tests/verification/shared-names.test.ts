import { describe, expect, it } from 'vitest';
import { PetriNet } from '../../src/core/petri-net.js';
import { Transition } from '../../src/core/transition.js';
import { place } from '../../src/core/place.js';
import { one } from '../../src/core/in.js';
import { outPlace, xorPlaces } from '../../src/core/out.js';
import { fork } from '../../src/core/transition-action.js';
import { TimePetriNetAnalyzer } from '../../src/verification/analysis/time-petri-net-analyzer.js';
import { splitInFlight } from '../../src/verification/in-flight.js';
import { MarkingState } from '../../src/verification/marking-state.js';
import { OpenNetContract, verifyOpenNet } from '../../src/verification/open-net/index.js';
import { deadline, immediate, window } from '../../src/core/timing.js';
import { StateClassGraph } from '../../src/verification/analysis/state-class-graph.js';
import { reapableTransitions } from '../../src/verification/reaping.js';
import { decideOverStateSpace } from '../../src/verification/scg-verifier.js';
import { deadlockFree, placeBound } from '../../src/verification/smt-property.js';
import { SmtVerifier } from '../../src/verification/smt-verifier.js';

/**
 * VER-001 AC6: a net in which two transitions share a name ([CORE-021]) is refused at every entry
 * point. The verdicts per route setup are the `shared-name-` cases of `rest-fixtures.json`.
 */
const REASON = "transition 'j' shares its name with another transition of the net, and the verifier "
  + 'tells transitions apart by name (VER-001); rename one of them';

const t = (name: string, from: string, to: string) =>
  Transition.builder(name).inputs(one(place(from))).outputs(outPlace(place(to))).action(fork()).build();

/** Two loops, of which only the one on `p` ever fires from `{p: 1}`. */
const loops = (first: string, second: string) =>
  PetriNet.builder('loops').transitions(t(first, 'p', 'p'), t(second, 'z', 'z')).build();

const verifier = (net: PetriNet) =>
  SmtVerifier.forNet(net).initialMarking(m => m.tokens(place('p'), 1)).property(placeBound(place('p'), 1));

describe('two transitions with one name (VER-001)', () => {
  it('verify answers unknown', async () => {
    const r = await verifier(loops('j', 'j')).verify();
    expect(r.verdict, r.report).toEqual({ type: 'unknown', reason: REASON });
    expect(r.attempts).toHaveLength(1);
    expect((await verifier(loops('j1', 'j2')).verify()).verdict.type).toBe('proven');
  });

  it('encodeScripts throws, before a rest refusal as verify does', () => {
    expect(() => verifier(loops('j', 'j')).encodeScripts()).toThrow(REASON);
    const late = Transition.builder('n').inputs(one(place('p'))).timing(deadline(5)).action(fork()).build();
    const net = PetriNet.builder('late').transitions(t('j', 'p', 'p'), t('j', 'z', 'z'), late).build();
    expect(() => verifier(net).restTransitions('n').encodeScripts()).toThrow(REASON);
  });

  it('the open-net verifier answers unknown before either route', async () => {
    const net = PetriNet.builder('open').transitions(t('j', 'p', 'q'), t('j', 'r', 'q')).build();
    const contract = OpenNetContract.builder().initialMarking(m => m.tokens(place('r'), 1)).rest(place('q')).build();
    const r = await verifyOpenNet(net, contract);
    expect(r.verdict, r.report).toEqual({ type: 'unknown', reason: REASON });
    expect(r.classCount).toBe(0);
    expect(r.report).toContain('skipped (two transitions of the closed net share a name (VER-001))');
  });

  // The loop on `z` never fires, and by name the loop on `p` used to count for it.
  it('the liveness analysis answers neither question', () => {
    const analyze = (net: PetriNet) => TimePetriNetAnalyzer.forNet(net)
      .initialMarking(MarkingState.builder().tokens(place('p'), 1).build()).goalPlaces(place('p')).build().analyze();
    const refused = analyze(loops('j', 'j'));
    expect([refused.isGoalLive, refused.isL4Live, refused.isComplete], refused.report).toEqual([false, false, false]);
    expect(refused.report.endsWith(`UNKNOWN: ${REASON}`), refused.report).toBe(true);
    expect(refused.report).not.toContain('VERIFIED');
    const apart = analyze(loops('j1', 'j2'));
    expect([apart.isGoalLive, apart.isL4Live, apart.isComplete], apart.report).toEqual([true, false, true]);
  });

  it('a graph route called on its own answers unknown', () => {
    const net = PetriNet.builder('reap').transitions(
      t('j', 'a', 'b'),
      Transition.builder('j').inputs(one(place('x'))).outputs(outPlace(place('b'))).timing(deadline(5)).action(fork()).build(),
    ).build();
    const graph = StateClassGraph.build(net, MarkingState.builder().tokens(place('a'), 1).build(), 100);
    const outcome = decideOverStateSpace(graph, deadlockFree(), new Set([place('b')]), [], false, reapableTransitions(net));
    expect(outcome.kind === 'decided' && outcome.verdict).toEqual({ type: 'unknown', reason: REASON });
  });

  // VER-021: a branch is taken exactly when an edge fires that transition with it.
  it('the XOR branch analysis reads each of two transitions on its own edges', () => {
    const x = (from: string, a: string, b: string) => Transition.builder('j').inputs(one(place(from)))
      .outputs(xorPlaces(place(a), place(b))).action(fork()).build();
    const net = PetriNet.builder('xor').transitions(x('p', 'a', 'b'), x('z', 'c', 'd')).build();
    for (const [start, taken] of [['p', [2, 0]], ['z', [0, 2]]] as const) {
      const graph = StateClassGraph.build(net, MarkingState.builder().tokens(place(start), 1).build(), 100);
      for (const of of [undefined, net]) {
        const analysis = TimePetriNetAnalyzer.analyzeXorBranches(graph, of);
        expect([...analysis.transitionBranches.values()].map(i => i.takenBranches.size), start).toEqual(taken);
        expect(analysis.isXorComplete()).toBe(false);
      }
    }
  });

  // CORE-021, VER-010: the clocks stay apart, so the graph is the one of the same net with distinct
  // names: the same classes in the same order, the same edges.
  it('a state class graph is the graph of the same net with distinct names', () => {
    let seed = 1;
    const random = (n: number) => (seed = (seed * 48271) % 2147483647) % n;
    for (let round = 0; round < 300; round++) {
      const specs = Array.from({ length: 3 + random(3) }, () => {
        const early = random(4);
        return {
          from: place(`p${random(4)}`), to: place(`p${random(4)}`),
          timing: random(3) === 0 ? immediate() : window(early, early + 1 + random(4)),
        };
      });
      const shape = (name: (i: number) => string) => {
        const ts = specs.map((s, i) => Transition.builder(name(i)).inputs(one(s.from)).outputs(outPlace(s.to))
          .timing(s.timing).action(fork()).build());
        const m0 = MarkingState.builder().tokens(place('p0'), 1).tokens(place('p1'), 1).build();
        const graph = StateClassGraph.build(PetriNet.builder('shape').transitions(...ts).build(), m0, 300);
        const classes = [...graph.stateClasses()];
        return classes.map(c => [c.marking.toString(), ts.flatMap((x, i) =>
          graph.branchEdges(c, x).map(e => `${i}:${e.branchIndex}>${classes.indexOf(e.target)}`))]);
      };
      expect(shape(() => 'j')).toEqual(shape(i => `t${i}`));
    }
  });

  // The split on its own, which has no verifier in front of it.
  it('the in-flight split refuses a transition that shares its name', () => {
    const watch = Transition.builder('v').inputs(one(place('r'))).inhibitor(place('x')).action(fork()).build();
    const net = PetriNet.builder('split').transitions(t('j', 'p', 'x'), t('j', 'q', 'y'), watch).build();
    const outcome = splitInFlight(net);
    expect(outcome.type).toBe('refused');
    if (outcome.type === 'refused') {
      expect(outcome.reason).toMatch(/^transition 'j'.*another transition has the same name/);
    }
  });
});
