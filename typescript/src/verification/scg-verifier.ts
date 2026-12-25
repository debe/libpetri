/**
 * @module scg-verifier
 *
 * Bounded state-space enumeration ([VER-017]): decide a property by building the
 * state-class graph and reading the verdict off it, when the graph closes within
 * a class budget.
 *
 * IC3/PDR is built for state spaces that are wide and shallow. A workflow net is
 * the opposite — narrow and deep: a forty-node pipeline has under two thousand
 * reachable classes, but its diameter is the length of the pipeline, so the
 * fixpoint engine needs a frame per stage and its cost climbs with the cube of
 * the length. Enumerating the same net is linear in the state space and finishes
 * in milliseconds. Measured on a forty-node chain (370 places): 410 s on the
 * fixpoint path, 0.11 s here.
 *
 * The route is exact when the graph closes — sound *and* complete, so a
 * `violated` is a real firing sequence rather than a possibly-spurious
 * over-approximation, and a `proven` is never the `unknown` a fixpoint search
 * runs out of time for.
 *
 * It applies only to an **untimed** net — every transition `immediate` — and that
 * restriction is what makes the verdict interchangeable with the encoders'. The
 * state-class graph carries firing domains, so on a timed net it would explore
 * only the runs the timing admits and its `proven` would be the weaker timed
 * claim; [VER-004] is explicit that the untimed proof is the stronger one, and a
 * route must not quietly hand back a weaker claim than the one it replaced. On an
 * untimed net no domain excludes anything, the graph explores exactly the untimed
 * reachable set, and the two routes decide the same predicate over the same
 * abstraction — enumeration simply decides it where the search may not.
 *
 * When the graph does not close within the budget, a violation among the classes it did
 * explore still stands (every explored class is reachable); otherwise the route declines and
 * the caller runs the SMT pipeline unchanged: enumeration never turns a verdict into
 * `unknown` that the solver could have decided.
 */
import type { PetriNet } from '../core/petri-net.js';
import type { Place } from '../core/place.js';
import type { MarkingState } from './marking-state.js';
import type { SmtProperty } from './smt-property.js';
import type { Verdict } from './smt-verification-result.js';
import type { ConditionalSinks } from './rest-set.js';
import { decideOverClasses } from './graph-decision.js';
import { isNameAlignment, routeBOnlyReason } from './name-alignment.js';
import { sharedNameRefusal } from './shared-names.js';
import { StateClassGraph } from './analysis/state-class-graph.js';
import { StubbornSets } from './analysis/stubborn-sets.js';
import type { StateClass } from './analysis/state-class.js';
import type { Deadline } from './total-budget.js';
import type { RestGuard } from './rest-transitions.js';

/**
 * Whether every transition is `immediate`, so the state-class graph explores the
 * untimed reachable set exactly and its verdict is the encoders' claim rather
 * than the weaker timed one. See this module's header.
 */
export function isUntimed(net: PetriNet): boolean {
  for (const t of net.transitions) {
    if (t.timing.type !== 'immediate') return false;
  }
  return true;
}

/** The note a decided verdict carries into the report. */
export const NOTE_ENUMERATED =
  '\nNote: decided by bounded state-space enumeration — the state-class graph closed, so the ' +
  'verdict is sound AND complete: a `violated` is a real firing sequence, not a possibly-' +
  'spurious over-approximation. The net is untimed, so this is the same claim the encoders ' +
  'make (VER-017).\n';

/** Outcome of the enumeration route. */
export type ScgOutcome =
  /**
   * The graph decided the property. `truncated` is `true` for a violation found in the explored
   * prefix of a graph that did not close ([VER-017]): every explored class is reachable, so the
   * witness is a real firing sequence — the shortest within the explored graph.
   */
  | {
      readonly kind: 'decided';
      readonly verdict: Verdict;
      readonly trace: MarkingState[];
      readonly transitions: string[];
      readonly classCount: number;
      readonly truncated: boolean;
    }
  /** The graph hit the class budget and its prefix violates nothing; the caller falls through to the SMT pipeline. */
  | { readonly kind: 'truncated'; readonly classCount: number };

/**
 * Decides `property` by enumeration, or reports truncation.
 *
 * Builds the graph with {@link buildStateSpace} and reads the verdict off it with
 * {@link decideOverStateSpace}; a `StateSpaceCache` runs the same two steps
 * with the build shared across queries.
 *
 * Applies neither the in-flight split of [VER-004] nor reap-aware quiescence ([TIME-013]):
 * it decides `net` as given, every firing atomic and every quiescence strict. `SmtVerifier.verify`
 * applies both before it calls this; a direct caller rewrites the net itself or reads the verdict
 * under those assumptions.
 *
 * @param maxClasses the class budget; `<= 0` disables the route (the caller then
 *   never calls this).
 */
export function verifyViaStateClassGraph(
  net: PetriNet,
  initial: MarkingState,
  property: SmtProperty,
  sinkPlaces: ReadonlySet<Place<any>>,
  maxClasses: number,
  conditionalSinks: readonly ConditionalSinks[] = [],
  deadline: Deadline | null = null,
  stubborn: boolean = false,
): ScgOutcome {
  return decideOverStateSpace(
    buildStateSpace(net, initial, maxClasses, deadline, stubborn), property, sinkPlaces, conditionalSinks,
  );
}

let builds = 0;

/**
 * @internal Number of state-class graphs this route has built since the module loaded — the
 * test hook that shows a `StateSpaceCache` hit builds nothing ([VER-017] AC7–AC10).
 */
export function stateSpaceBuildCount(): number {
  return builds;
}

/**
 * Builds the state-class graph the route reads, up to `maxClasses` classes. The graph depends
 * only on `net` and `initial`; the property and the sinks only read it ([VER-017]). With
 * `stubborn`, the graph is reduced by stubborn sets ([VER-024]) and answers quiescence
 * properties only. With `rest`, a listed transition fires only at rest ([VER-026]); a caller that
 * also asks for `stubborn` must have no arrival step in the net.
 */
export function buildStateSpace(
  net: PetriNet,
  initial: MarkingState,
  maxClasses: number,
  deadline: Deadline | null = null,
  stubborn: boolean = false,
  rest: RestGuard | null = null,
): StateClassGraph {
  builds++;
  return StateClassGraph.build(net, initial, maxClasses, undefined, undefined, {
    deadline,
    stubborn: stubborn ? new StubbornSets(net, rest?.listed) : null,
    rest,
  });
}

/**
 * Decides `property` over a state-class graph: the verdict, and for a violation the shortest
 * witnessing firing sequence from the initial class.
 *
 * A graph that did not close — or one read `asPrefix`, as the state-space cache reads a graph
 * built past the budget asked for — is decided over its explored prefix only ([VER-017]): every
 * stored class counts for a safety property (each is a real reachable class), but only an
 * **expanded** class with no successor counts as quiescent; a frontier class whose successors
 * were never computed is not dead. A hit is a `violated` with `truncated: true`; no hit is
 * `truncated`. A prefix never proves anything.
 *
 * `reapable` names the transitions a late executor can reap ([TIME-013]): an expanded class
 * whose enabled transitions are all reapable rests too ([VER-002] reap-quiescence). On a timed
 * graph, build it on `relaxLate`'s net to include the runs a late executor takes after a
 * reap. Empty (the default), the rule is the plain one.
 *
 * A name-alignment property ([NU-055]) is decided `unknown`: this graph carries no names.
 */
export function decideOverStateSpace(
  graph: StateClassGraph,
  property: SmtProperty,
  sinkPlaces: ReadonlySet<Place<any>>,
  conditionalSinks: readonly ConditionalSinks[] = [],
  asPrefix = false,
  reapable: ReadonlySet<string> = new Set(),
): ScgOutcome {
  // NU-055: this graph has no name layer, so it gives name alignment no verdict.
  if (isNameAlignment(property)) {
    return {
      kind: 'decided',
      verdict: { type: 'unknown', reason: routeBOnlyReason(property) },
      trace: [],
      transitions: [],
      classCount: graph.size(),
      truncated: false,
    };
  }
  // VER-001: `SmtVerifier` refuses such a net before any route; a direct caller gets the same answer.
  const sharedName = sharedNameRefusal(graph.net);
  if (sharedName !== null) {
    return {
      kind: 'decided',
      verdict: { type: 'unknown', reason: sharedName.reason },
      trace: [],
      transitions: [],
      classCount: graph.size(),
      truncated: false,
    };
  }
  const closed = graph.isComplete() && !asPrefix;
  const classes = graph.stateClasses();
  const expanded = graph.expandedCount();
  const violating = decideOverClasses(
    {
      count: classes.length,
      markingOf: i => classes[i]!.marking,
      isQuiescent: i => i < expanded && (graph.successors(classes[i]!).size === 0
        || (reapable.size > 0 && classes[i]!.enabledTransitions.every(t => reapable.has(t.name)))),
    },
    property,
    sinkPlaces,
    conditionalSinks,
  );

  if (violating >= 0) {
    const [trace, transitions] = counterexamplePath(graph, classes[violating]!);
    return {
      kind: 'decided', verdict: { type: 'violated' }, trace, transitions, classCount: classes.length,
      truncated: !closed,
    };
  }
  if (!closed) return { kind: 'truncated', classCount: graph.size() };
  return {
    kind: 'decided',
    verdict: { type: 'proven', method: 'state-space enumeration (VER-017)', inductiveInvariant: null },
    trace: [],
    transitions: [],
    classCount: classes.length,
    truncated: false,
  };
}

/** The transitions some edge of `graph` fires, by name. */
export function firedTransitions(graph: StateClassGraph): Set<string> {
  const fired = new Set<string>();
  for (const c of graph.stateClasses()) for (const t of graph.outgoingBranchEdges(c).keys()) fired.add(t.name);
  return fired;
}

/** Shortest firing sequence from the initial class to `target`, as markings and transition names. */
function counterexamplePath(graph: StateClassGraph, target: StateClass): [MarkingState[], string[]] {
  const parent = new Map<StateClass, StateClass>();
  const via = new Map<StateClass, string>();
  const seen = new Set<StateClass>([graph.initialClass]);
  const queue: StateClass[] = [graph.initialClass];
  for (let head = 0; head < queue.length; head++) {
    const current = queue[head]!;
    if (current === target) break;
    for (const [transition, edges] of graph.outgoingBranchEdges(current)) {
      for (const edge of edges) {
        if (seen.has(edge.target)) continue;
        seen.add(edge.target);
        parent.set(edge.target, current);
        via.set(edge.target, transition.name);
        queue.push(edge.target);
      }
    }
  }
  const chain: StateClass[] = [];
  for (let cur: StateClass | undefined = target; cur != null; cur = parent.get(cur)) {
    chain.push(cur);
  }
  chain.reverse();
  return [chain.map(sc => sc.marking), chain.slice(1).map(sc => via.get(sc)!)];
}
