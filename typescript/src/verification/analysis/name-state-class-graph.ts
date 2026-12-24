/**
 * The ν-aware (name-partition quotient) State Class Graph (NU-050, Route B).
 *
 * Mirrors {@link StateClassGraph} — same Berthomieu-Diaz BFS, same count + DBM
 * successor step (reused verbatim via {@link computeSuccessor}) — but each class
 * additionally carries the abstract {@link NameMarking} partition. A ν-join is
 * enabled only when one shared name is present at the required multiplicity in
 * every correlated input; a mint introduces a globally-fresh name-symbol; dedup
 * is by the symmetry-canonical key so states differing only by a permutation of
 * names collapse. If BFS closes within `maxClasses` the graph is the complete
 * reachable quotient (exact); otherwise it truncates and the verifier reports
 * `unknown` (ν-PN reachability is undecidable).
 */
import { Deadline } from '../total-budget.js';
import type { PetriNet } from '../../core/petri-net.js';
import { place, type Place } from '../../core/place.js';
import { inFlightPlace } from '../in-flight.js';
import type { EnvironmentPlace } from '../../core/place.js';
import type { In } from '../../core/in.js';
import type { Transition } from '../../core/transition.js';
import type { MarkingState } from '../marking-state.js';
import type { EnvironmentAnalysisMode } from './environment-analysis-mode.js';
import { arrivalsNotModelled, ignore } from './environment-analysis-mode.js';
import { initialStateClass, expandTransition, computeSuccessor } from './state-class-graph.js';
import { environmentPlaceNames } from '../../core/internal/place-names.js';
import { NameMarking, type Sym } from './name-marking.js';
import { NameStateClass, baseKeyOf } from './name-state-class.js';
import type { StateClass } from './state-class.js';
import type { NameFragment, Role } from './name-fragment.js';
import type { PrioritySemantics } from './priority-semantics.js';
import { blocksRest, type RestGuard } from '../rest-transitions.js';

export interface NameEdge {
  readonly from: number;
  readonly to: number;
  readonly transitionName: string;
}

export class NameStateClassGraph {
  readonly classes: NameStateClass[] = [];
  readonly edges: NameEdge[] = [];
  private readonly _successors: number[][] = [];
  private readonly _labels: string[][] = [];
  private _complete = true;
  private _expanded = 0;
  private _stoppedEarly = false;

  /** Whether BFS closed: every reachable class is present and expanded. */
  isComplete(): boolean {
    return this._complete;
  }

  /**
   * Whether the build stopped at the first class matching its `stopAt` predicate
   * ([VER-012]). That class is the last one, `classCount() - 1`; the graph is then not
   * complete, and the class being expanded when it was found does not count as expanded.
   */
  stoppedEarly(): boolean {
    return this._stoppedEarly;
  }

  /**
   * How many classes had their successors computed. BFS expands in index order, so class `i`
   * is expanded iff `i < expandedCount()`; on a complete graph that is every class. A truncated
   * graph's unexpanded frontier has no successors recorded yet, which says nothing about
   * whether it is quiescent ([VER-012]).
   */
  expandedCount(): number {
    return this._expanded;
  }

  /** The transition names labelling {@link successorsOf}`(idx)`, index for index. */
  successorLabelsOf(idx: number): readonly string[] {
    return this._labels[idx]!;
  }

  classCount(): number {
    return this.classes.length;
  }

  successorsOf(idx: number): readonly number[] {
    return this._successors[idx]!;
  }

  /** The base count-marking of class `idx` (for property queries). */
  markingOf(idx: number): MarkingState {
    return this.classes[idx]!.base.marking;
  }

  /** The name layer of class `idx` (for the name-alignment queries of NU-055). */
  namesOf(idx: number): NameMarking {
    return this.classes[idx]!.names;
  }

  static build(
    net: PetriNet,
    initialMarking: MarkingState,
    fragment: NameFragment,
    maxClasses: number,
    environmentPlaces?: Set<EnvironmentPlace<any>>,
    environmentMode?: EnvironmentAnalysisMode,
    prioritySemantics: PrioritySemantics = 'none',
    deadline: Deadline | null = null,
    stopAt: ((marking: MarkingState, names: NameMarking) => boolean) | null = null,
    rest: RestGuard | null = null,
  ): NameStateClassGraph {
    const envMode = environmentMode ?? ignore();
    // By name, as the plain graph does: an arc may name another object of an environment place.
    const envPlaces = environmentPlaceNames(environmentPlaces ?? []);
    if (envMode.type === 'arrivals' && envPlaces.size > 0) throw arrivalsNotModelled('NameStateClassGraph.build');

    const graph = new NameStateClassGraph();
    // No join is enabled here: every correlated input consumes at least one token (NU-020,
    // checked when the transition is built) and coloured places start empty (the verifier
    // guards this), so the count test alone gives the clocks.
    const base0 = initialStateClass(net, initialMarking, envPlaces, envMode);
    // Hash-consing (memory only, no semantic effect — VER-012, `Interning.lean`):
    // the base layer is shared between classes at the same (marking, zone,
    // earliest-ready times) and the name layer between classes with the same
    // canonical key; a class is identified by the pair of intern ids, so no
    // per-class key string is retained.
    const baseIntern = new Map<string, InternedBase>();
    const nameIntern = new Map<string, InternedNames>();
    const indexOf = new Map<string, number>();
    // Coloured places start empty in the supported fragment (the verifier guards
    // this), so the initial name partition is empty.
    const b0 = internBase(baseIntern, base0);
    const n0 = internNames(nameIntern, new NameMarking(), fragment.colouredOrder);
    graph.pushClass(
      new NameStateClass(b0.base, n0.names, fragment.colouredOrder, n0.nameKey),
      classId(b0.id, n0.id),
      indexOf,
    );
    // On-the-fly early stop ([VER-012]): every class is tested once, as it is discovered.
    // BFS discovers classes in index order at non-decreasing depth, so the first match is the
    // lowest-index one — what a check over the finished graph would return — and every edge
    // on its shortest path is already recorded.
    if (stopAt !== null && stopAt(graph.markingOf(0), graph.namesOf(0))) {
      graph._complete = false;
      graph._stoppedEarly = true;
      return graph;
    }

    const sym = { next: 0 as Sym };
    // BFS in index order: every class is queued once, when it is created, so the queue is the
    // index range [expanded, classes.length) and needs no array of its own.

    // VER-013 total budget: polled per class; throws TotalBudgetExhausted once passed.
    const poll = Deadline.poller(deadline, 16);
    while (graph._expanded < graph.classes.length) {
      if (graph.classes.length >= maxClasses) {
        graph._complete = false;
        break;
      }
      poll();
      const curIdx = graph._expanded++;
      const current = graph.classes[curIdx]!;

      // The enabled transitions of this class as objects — used by the
      // conflict-only priority prune below (NU-052).
      const enabled = current.base.enabledTransitions;
      // [VER-026]: a listed transition fires only where no blocking one is enabled. `enabled`
      // holds a ν-join only while it has an eligible name: the successor step gates it by name.
      const working = rest !== null && enabled.some(t => blocksRest(rest, t));
      for (let idxL = 0; idxL < enabled.length; idxL++) {
        const transition = enabled[idxL]!;
        if (working && rest!.listed.has(transition.name)) continue;
        // NU-052: under CONFLICT semantics, skip a firing the eager,
        // priority-ordered executor would never produce — a conflicting,
        // no-later-ready, strictly-higher-priority transition that actually fires
        // takes the contested token first. `idxL` is L's index in the enabled set
        // (parallel to `readyEarliest`).
        if (
          prioritySemantics === 'conflict' &&
          priorityDominated(
            transition,
            idxL,
            enabled,
            current.base.readyEarliest,
            current.base.marking,
            current.names,
            fragment,
            rest?.listed ?? NONE_LISTED,
          )
        ) {
          continue;
        }
        const role = fragment.role(transition.name);
        for (const vt of expandTransition(transition)) {
          // Name-layer steps of this firing (the join may yield 0). The base successor is
          // computed per step: a ν-join holds a clock only while one name is present in every
          // correlated input (NU-020), judged on the step's intermediate and new layers
          // (TIME-012).
          for (const step of nameSuccessors(role, current.names, vt.outputPlaces, fragment, sym)) {
            const between = step.intermediate ?? current.names;
            const baseSucc = computeSuccessor(net, current.base, vt, envPlaces, envMode, false, {
              between: t => nameEnabled(t, between, fragment),
              after: t => nameEnabled(t, step.after, fragment),
            });
            if (baseSucc === null || baseSucc.isEmpty()) continue;
            const shared = internBase(baseIntern, baseSucc);
            const sharedNames = internNames(nameIntern, step.after, fragment.colouredOrder);
            const id = classId(shared.id, sharedNames.id);
            let toIdx = indexOf.get(id);
            if (toIdx === undefined) {
              toIdx = graph.classes.length;
              graph.pushClass(
                new NameStateClass(shared.base, sharedNames.names, fragment.colouredOrder, sharedNames.nameKey),
                id,
                indexOf,
              );
              if (stopAt !== null && stopAt(graph.markingOf(toIdx), graph.namesOf(toIdx))) {
                graph.addEdge(curIdx, toIdx, transition.name);
                graph._expanded = curIdx; // partly expanded: not counted
                graph._complete = false;
                graph._stoppedEarly = true;
                return graph;
              }
            }
            graph.addEdge(curIdx, toIdx, transition.name);
          }
        }
      }
    }
    return graph;
  }

  private pushClass(c: NameStateClass, id: string, indexOf: Map<string, number>): void {
    const idx = this.classes.length;
    this.classes.push(c);
    this._successors.push([]);
    this._labels.push([]);
    indexOf.set(id, idx);
  }

  private addEdge(from: number, to: number, name: string): void {
    this.edges.push({ from, to, transitionName: name });
    this._successors[from]!.push(to);
    this._labels[from]!.push(name);
  }
}

interface InternedBase {
  readonly id: number;
  readonly base: StateClass;
}

interface InternedNames {
  readonly id: number;
  readonly names: NameMarking;
  readonly nameKey: string;
}

/** A class's identity: the pair of intern ids of its two layers. */
function classId(baseId: number, nameId: number): string {
  return `${baseId}:${nameId}`;
}

/**
 * Interns the base layer: one {@link StateClass} per distinct (marking, zone,
 * earliest-ready times). `StateClass.equals` is marking + zone, which is all base
 * timed-reachability needs — but the NU-052 prune ({@link priorityDominated}) also
 * reads `readyEarliest`, the class-relative lower bounds captured before
 * `letTimePass`, and two arrivals at one zone can disagree on those (a transition
 * freshly enabled here versus one persistent through an unbounded delay). Sharing a
 * base across name layers is semantics-free only if the shared object carries
 * everything the successor step reads (`Interning.lean`, `equivariance_is_necessary`
 * is the witness), so the key is all three.
 */
function internBase(intern: Map<string, InternedBase>, base: StateClass): InternedBase {
  const key = `${baseKeyOf(base)}#${base.readyEarliest.join(',')}`;
  let entry = intern.get(key);
  if (entry === undefined) {
    entry = { id: intern.size, base };
    intern.set(key, entry);
  }
  return entry;
}

/**
 * Interns the name layer: one {@link NameMarking} per canonical key. Two layers with
 * the same key are the same partition up to a renaming of symbols, and every
 * consumer of the layer — {@link nameSuccessors}, {@link willFire}, the key itself —
 * is invariant under renaming; freshness stays sound because the mint counter never
 * revisits an id (`Interning.lean`, `interned_keys_eq`).
 */
function internNames(
  intern: Map<string, InternedNames>,
  names: NameMarking,
  colouredOrder: readonly string[],
): InternedNames {
  const nameKey = names.canonicalKey(colouredOrder);
  let entry = intern.get(nameKey);
  if (entry === undefined) {
    entry = { id: intern.size, names, nameKey };
    intern.set(nameKey, entry);
  }
  return entry;
}

const NONE_LISTED: ReadonlySet<string> = new Set();

/** Float slack for the class-relative earliest-ready comparison (matches the DBM's own EPSILON). */
const READY_EPS = 1e-9;

/**
 * True if a firing of `l` is pre-empted by conflict-only priority (NU-052): some
 * other enabled transition `h` has strictly higher priority, shares a consumed
 * input place with `l` **under real competition**, becomes ready no later than
 * `l`, and actually fires in this class (produces a name-successor). The executor
 * fires ready transitions in descending priority order within a pass, so `h` takes
 * the contested token and `l` cannot fire — the pruned firing is not
 * runtime-reachable.
 *
 * **Readiness (DBM residual-earliest).** The name-SCG carries a DBM, so a static
 * `earliest(h) <= earliest(l)` does NOT entail "H ready no later than L": their
 * class-relative enabling epochs can put H's clock behind L's. We compare the
 * class-relative earliest-ready times captured on the base class
 * (`StateClass.readyEarliest`, the DBM lower bounds before `letTimePass`): H
 * pre-empts L only when `readyEarliest[H] <= readyEarliest[L] + EPS`. This is
 * fully precise on the zone off-diagonal and subsumes the previously-shipped
 * `earliest 0` case (an immediate H has `readyEarliest[H] === 0 <=
 * readyEarliest[L]`), so no capability is lost.
 *
 * **Real competition (multiplicity).** Sharing a consumed place is not enough: if
 * the place holds enough tokens for H and L at once they do not compete, and
 * pruning L would be unsound — see {@link sharesConsumedInput}.
 *
 * The `willFire` guard is essential on a ν-net: a match (join) transition can be
 * base-enabled yet **name-disabled** (its inputs carry no shared name). Such a
 * join never consumes the contested token, so it must not pre-empt a conflicting
 * drain — otherwise a genuine straggler would strand.
 */
function priorityDominated(
  l: Transition,
  idxL: number,
  enabled: readonly Transition[],
  readyEarliest: readonly number[],
  marking: MarkingState,
  names: NameMarking,
  fragment: NameFragment,
  listed: ReadonlySet<string>,
): boolean {
  // [VER-026]: a listed rest transition does not prune. Nor is it pruned: one that reaches here
  // is at rest, where every enabled transition is listed or an arrival.
  return enabled.some(
    (h, idxH) =>
      h !== l &&
      !listed.has(h.name) &&
      h.priority > l.priority &&
      // VER-004: a pruner whose own action is in flight pre-empts nothing, since the Java and
      // TypeScript executors do not start it again while its action runs. A no-op on a net
      // without the in-flight place.
      marking.tokens(place(inFlightPlace(h.name))) === 0 &&
      readyEarliest[idxH]! <= readyEarliest[idxL]! + READY_EPS &&
      willFire(h, names, fragment) &&
      sharesConsumedInput(h, l, marking),
  );
}

/**
 * True if base-enabled `h` actually produces a name-successor from this class — a
 * join finds a shared enabling name and a consumer finds a resident symbol.
 * Ordinary and Mint always fire; only a name-disabled join (or an empty-input
 * consumer) does not, and such a transition must not pre-empt a conflicting firing.
 */
function willFire(h: Transition, names: NameMarking, fragment: NameFragment): boolean {
  const role = fragment.role(h.name);
  switch (role.type) {
    case 'join':
      return enablingSymbols(names, role.colouredIn).length > 0;
    case 'consume':
      return names.symbolsIn(role.colouredInput).length > 0;
    case 'ordinary':
    case 'mint':
      return true;
    default: {
      // Exhaustiveness guard: a future Role member is a compile error here,
      // rather than silently defaulting to will-fire=true.
      const _exhaustive: never = role;
      return _exhaustive;
    }
  }
}

/**
 * True if `h` and `l` genuinely compete for a consumed token — they share a
 * consumed input place `p` whose token count in `marking` cannot satisfy both
 * demands at once (`count(p) < demand_h(p) + demand_l(p)`). Read and inhibitor
 * arcs are excluded ({@link Transition.inputPlaces} is consumed inputs only),
 * since they do not remove a token another transition competes for. Compared by
 * place name (name-based Place equality, MOD-024).
 *
 * The multiplicity clause is a soundness guard for the NU-052 prune: if the shared
 * place holds enough tokens for both, `h` does NOT rob `l`, so pruning `l` would
 * drop a runtime-reachable firing.
 */
function sharesConsumedInput(h: Transition, l: Transition, marking: MarkingState): boolean {
  const lIns = new Set<string>();
  for (const p of l.inputPlaces()) lIns.add(p.name);
  for (const p of h.inputPlaces()) {
    if (lIns.has(p.name) && marking.tokens(p) < consumedDemand(h, p.name) + consumedDemand(l, p.name)) {
      return true;
    }
  }
  return false;
}

/**
 * Tokens `t` consumes from the named place on one firing (summed across its input
 * specs referencing that place — normally a single spec). Uses the enablement
 * required-count so `all`/`at-least` demand their minimum, matching the base SCG's
 * consumption model.
 */
function consumedDemand(t: Transition, placeName: string): number {
  let demand = 0;
  for (const spec of t.inputSpecs) {
    if (spec.place.name === placeName) demand += inputRequiredCount(spec);
  }
  return demand;
}

function inputRequiredCount(spec: In): number {
  switch (spec.type) {
    case 'one': return 1;
    case 'exactly': return spec.count;
    case 'all': return 1;
    case 'at-least': return spec.minimum;
  }
}

/**
 * The coloured output place names of the fired branch (used by Mint to stamp a
 * fresh symbol, and by Consume to relay the consumed symbol).
 */
function colouredOutputs(outputPlaces: ReadonlySet<Place<any>>, fragment: NameFragment): string[] {
  return [...outputPlaces].filter(p => fragment.isColoured(p.name)).map(p => p.name);
}

/**
 * One name-layer step of a firing: the layer once the firing has taken its inputs (`null` when it
 * takes no symbol, so the layer is the class's own) and the layer once its outputs have landed.
 * The first is the name half of the intermediate marking of TIME-012.
 */
export interface NameStep {
  readonly intermediate: NameMarking | null;
  readonly after: NameMarking;
}

/**
 * Whether `t` is enabled by the name layer `names`, given that the count marking enables it: a
 * ν-join needs one symbol present at the required multiplicity in every correlated input
 * (NU-020); every other role is enabled by counts alone (a consumer's input count is its symbol
 * count).
 */
function nameEnabled(t: Transition, names: NameMarking, fragment: NameFragment): boolean {
  const role = fragment.role(t.name);
  return role.type !== 'join' || enablingSymbols(names, role.colouredIn).length > 0;
}

/**
 * Name-layer successors of one firing, as {@link NameStep}s. Ordinary passes the layer through; Mint
 * stamps one globally-fresh symbol into the coloured outputs of this branch (one
 * symbol into several = same-mint siblings); Join yields one successor per
 * enabling symbol (none ⇒ the join is name-disabled), adding that symbol back once to
 * each relay target of the fired branch (EXTENDED, NU-054); Consume (EXTENDED, NU-051)
 * yields one successor per resident symbol of the single coloured input (count 1,
 * so NONE is dropped). Both emit one successor per distinct symbol signature only —
 * symbols with equal signatures give the same canonical key ({@link distinctSignatures}) —
 * threading that symbol into every coloured output (relay)
 * or dropping it (drain, no coloured output). A join or consume step's intermediate layer is the
 * class's layer with the chosen symbol removed from the consumed places; it is renamed with the
 * successor, and {@link nameEnabled} reads only whether some symbol enables a join, so the clocks
 * it decides are invariant under renaming too.
 *
 * Exported for the interning test only: this step's equivariance under symbol
 * renaming is the hypothesis `Interning.lean` rests on.
 */
export function nameSuccessors(
  role: Role,
  names: NameMarking,
  outputPlaces: ReadonlySet<Place<any>>,
  fragment: NameFragment,
  sym: { next: Sym },
): NameStep[] {
  switch (role.type) {
    case 'ordinary':
      return [{ intermediate: null, after: names.copy() }];
    case 'mint': {
      const colouredOut = colouredOutputs(outputPlaces, fragment);
      const nm = names.copy();
      if (colouredOut.length > 0) {
        const fresh = sym.next++;
        for (const p of colouredOut) nm.add(p, fresh, 1);
      }
      return [{ intermediate: null, after: nm }];
    }
    case 'join': {
      // NU-054: the relay targets of the fired branch, in output order. Relaying adds back the
      // symbol the join removed, so the step mints nothing, and it is still equivariant under
      // renaming: the orbit dedup below reads signatures on the pre-step layer, and a
      // transposition of two equal-signature symbols fixes that layer and maps one successor
      // onto the other — equal keys, as for a drain.
      const relays = role.relayTo.size === 0
        ? []
        : [...outputPlaces].filter(p => role.relayTo.has(p.name)).map(p => p.name);
      const result: NameStep[] = [];
      for (const s of distinctSignatures(enablingSymbols(names, role.colouredIn), names, fragment)) {
        const between = names.copy();
        for (const [p, req] of role.colouredIn) between.remove(p, s, req);
        const after = between.copy();
        for (const p of relays) after.add(p, s, 1);
        result.push({ intermediate: between, after });
      }
      return result;
    }
    case 'consume': {
      // Count is fixed at one, so every resident symbol satisfies the required
      // count — NO base-enabled firing is dropped. Emit EXACTLY ONE symbol per
      // coloured output (relay), keeping the name-layer total == base count.
      const colouredOut = colouredOutputs(outputPlaces, fragment);
      const result: NameStep[] = [];
      for (const s of distinctSignatures(names.symbolsIn(role.colouredInput), names, fragment)) {
        const between = names.copy();
        between.remove(role.colouredInput, s, 1);
        const after = between.copy();
        for (const p of colouredOut) after.add(p, s, 1);
        result.push({ intermediate: between, after });
      }
      return result;
    }
  }
}

/**
 * The first symbol of each distinct signature among `symbols`, in their order. A symbol's
 * signature is its count vector over `colouredOrder`. Two symbols with equal signatures are
 * swapped by a transposition that fixes the name marking, so firing with either yields the same
 * canonical key: emitting both only builds a copy and a key that collapse onto the class the
 * first one produced. Dropping them leaves the class set and the (label, key) set of every
 * class's successors unchanged — only parallel identical edges disappear (VER-012). A join over
 * N live names otherwise costs N copies and keys per class, O(N² log N) over the graph.
 */
function distinctSignatures(symbols: readonly Sym[], names: NameMarking, fragment: NameFragment): readonly Sym[] {
  if (symbols.length < 2) return symbols;
  const seen = new Set<string>();
  const result: Sym[] = [];
  for (const s of symbols) {
    let signature = '';
    for (const p of fragment.colouredOrder) signature += `${names.countOf(p, s)},`;
    if (seen.has(signature)) continue;
    seen.add(signature);
    result.push(s);
  }
  return result;
}

/**
 * Symbols that enable a join: present at the required multiplicity in EVERY
 * correlated input — the exactness core of NU-050 (a count-only check would
 * wrongly fire on two distinct names).
 */
function enablingSymbols(names: NameMarking, colouredIn: ReadonlyArray<readonly [string, number]>): Sym[] {
  if (colouredIn.length === 0) return [];
  const [firstPlace, firstReq] = colouredIn[0]!;
  const result: Sym[] = [];
  for (const s of names.symbolsIn(firstPlace)) {
    if (names.countOf(firstPlace, s) < firstReq) continue;
    let ok = true;
    for (let i = 1; i < colouredIn.length; i++) {
      const [p, req] = colouredIn[i]!;
      if (names.countOf(p, s) < req) {
        ok = false;
        break;
      }
    }
    if (ok) result.push(s);
  }
  return result;
}
