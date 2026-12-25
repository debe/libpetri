import { terminalExcusedPlaces, withTerminalInhibitors } from './terminal-places.js';
import { PetriNet } from '../core/petri-net.js';
import type { Transition } from '../core/transition.js';
import { rethrowIfProgrammingError } from './programming-error.js';
import type { EnvironmentPlace, Place } from '../core/place.js';
import { MarkingState, MarkingStateBuilder } from './marking-state.js';
import type { NameAligned, QuiescentNameAligned, SmtProperty } from './smt-property.js';
import { deadlockFree, propertyDescription } from './smt-property.js';
import { describeSinks, type ConditionalSinks } from './rest-set.js';
import type {
  AttemptLimit, AttemptOutcome, CounterexampleTiming, RouteAttempt, SmtVerificationResult, SmtStatistics, Verdict,
  VerificationRoute,
} from './smt-verification-result.js';
import type { PInvariant } from './invariant/p-invariant.js';
import type { FlatNet } from './encoding/flat-net.js';
import { flatten } from './encoding/net-flattener.js';
import { type EnvironmentAnalysisMode, alwaysAvailable } from './analysis/environment-analysis-mode.js';
import { IncidenceMatrix } from './encoding/incidence-matrix.js';
import { canonicalInvariantOrder, computePInvariants, computePSemiflows, isCoveredByInvariants, strengthenWithSemiflows, validateInvariantsExact } from './invariant/p-invariant-computer.js';
import { structuralCheck } from './invariant/structural-check.js';
import { runZ3Spacer, SOFT_TIMEOUT_REASON, solverUnknownReason } from './z3/spacer-runner.js';
import { checkCertificate, vcScript, type CertificateCheckOutcome } from './z3/certificate-checker.js';
import { encodeNet, quiescenceUnreachable, resolveEnvInjection, type SmtEncoding } from './z3/smt-encoder.js';
import {
  checkLinearBoundExact, decodeLinearBound, encodeLinearBound, formatLinearBound, formatLinearDemand,
} from './z3/linear-bound.js';
import { classifyFirstLine, errorLine } from './z3/smt-text.js';
import { encodeStateEquationQuery, formatInequality, refinementCertificate } from './z3/state-equation-query.js';
import { describeCandidate, runStateEquationPhase } from './z3/state-equation-phase.js';
import {
  encodeBoundedRun, formatRanking, runFiringBoundPhase, runWitnessPhase, type DepthStep, type FiringBound,
  type WitnessOutcome,
} from './z3/bounded-run.js';
import { failureReason, formatZ3Version, resolveZ3, runZ3Text, timeoutBudget, Z3Unavailable, type Z3Solver } from './z3/z3-process.js';
import { buildColouredPlan, encodeColoured, type ColouredPlan } from './z3/name-coloured-encoder.js';
import { slotBoundReportLine, solveSlotBound, type LpAnswer, type SlotBound } from './z3/slot-bound-lp.js';
import { MAX_CLASSES_OPTION, routeBRun, type RouteBEnd } from './nu-scg-verifier.js';
import { isNameAlignment, routeBOnlyReason } from './name-alignment.js';
import { buildStateSpace, decideOverStateSpace, firedTransitions, isUntimed, NOTE_ENUMERATED } from './scg-verifier.js';
import { prefixNote } from './graph-decision.js';
import { closeArrivals } from './open-net/closure.js';
import {
  atomicAssumptionNoteFor, conflictDemand, conflictOffNote, emptyDemand, firstUnsplittable, inFlightTransitions,
  inFlightTransitionsFor, quiescentCountDemand, restartNote, sourceTransition, splitInFlightFor, splitNoteFor,
  unionDemand, type SplitReasons,
} from './in-flight.js';
import type { ScgOutcome } from './scg-verifier.js';
import { resolveStateSpace, type StateSpaceCache } from './state-space-cache.js';
import {
  classify, colouredPlaces, contractNote, declaredMints, keyDrainReason, keyDrains, undeclaredMints, undeclaredMintsPointer,
  unknownMintReason, type KeyDrain,
  type FragmentMode, type NameFragment,
} from './analysis/name-fragment.js';
import { compareCodePoints } from '../core/internal/code-point-order.js';
import { placeNames } from '../core/internal/place-names.js';
import type { PrioritySemantics } from './analysis/priority-semantics.js';
import { decode } from './z3/counterexample-decoder.js';
import {
  enabledA, replayCounterexample, vectorize, toMarkingState, stepName, satisfiesBad, type AbstractState,
  type ReplayOutcome,
} from './z3/abstract-replayer.js';
import { requireOutputProducingActions } from '../core/internal/output-action-check.js';
import { deadArcMessage, findDeadArcs } from '../core/internal/dead-arcs.js';
import { StateClassGraph } from './analysis/state-class-graph.js';
import { drainedForward, drainedForwardReason } from './analysis/branch-outcomes.js';
import { Deadline, TotalBudgetExhausted, VerificationCancelled, VerificationStopped } from './total-budget.js';
import {
  restColouredWrite, restEnvironmentTest, restNeverFired, restNeverFiredNote, restNote, restRefusal, restRoles,
  unknownRestReason, type RestGuard,
} from './rest-transitions.js';
import { sharedNameRefusal } from './shared-names.js';
import { lateTransitions, noReapingAssumptionNote, noReapingRouteBNote, reapAwareNote, reapableTransitions } from './reaping.js';

/**
 * IC3/PDR-based safety verifier for Petri nets using Z3's Spacer engine.
 *
 * Proves safety properties (especially deadlock-freedom) without
 * enumerating all reachable states. IC3 constructs inductive invariants
 * incrementally, which works well for bounded nets.
 *
 * Key design decisions:
 * - Operates on the marking projection (integer vectors) — no timing
 * - An untimed deadlock-freedom proof is stronger than needed
 *   (timing can only restrict behavior)
 * - Input specifications are purely structural (IO-006) — there is no per-arc
 *   predicate for the encoder to be blind to
 * - If a counterexample is found, it may be spurious in timed semantics —
 *   the report notes this
 *
 * Verification Pipeline:
 * 1. Flatten — expand XOR, index places, build pre/post vectors
 * 2. Structural pre-check — siphon/trap analysis (may prove early)
 * 3. P-invariants — compute conservation laws for strengthening
 * 4. SMT encode + query — IC3/PDR via Z3 Spacer
 * 5. Decode result — proof or counterexample trace
 */
/**
 * Why a `proven` is refused under `ignore()` (VER-006). Shared by every route that can
 * return `proven`, so the guards cannot drift apart.
 */
const IGNORE_MODE_VACUITY_REASON =
  'environment places present but not modeled (mode=ignore); a proof would be ' +
  'vacuous — use alwaysAvailable() or bounded(k) to model external injection';

/**
 * The VER-006 AC6 note on a quiescence property no marking can satisfy. Shared by Route B
 * and the solver path.
 */
const QUIESCENCE_VACUITY_NOTE =
  '  NOTE: no marking of this net can be quiescent — a transition is enabled in every ' +
  'marking (an environment-gated one under modelled injection, VER-006). Every quiescence ' +
  'property is therefore vacuously true here, and a `proven` says nothing about the net.';

/**
 * Configures a verifier for a query on a closed open net ([VER-022]): names the transitions that
 * model the environment (left atomic by the in-flight split) and the reapable transitions of the
 * net the closure's untimed rewrite is about to strip ([TIME-013]). Internal to the open-net
 * route: it bypasses the checks a caller's net goes through, so it is kept off the public
 * surface (neither a method nor re-exported from the package index).
 */
export let closeOpenNetSteps: (
  verifier: SmtVerifier,
  environment: Iterable<string>,
  reapable: ReadonlySet<string>,
) => SmtVerifier;

/**
 * The carrier places, mint transitions and rest transitions an open-net `configureSmt` hook
 * declares ([NU-051], [NU-010], [VER-026]), read by applying the hook to a probe verifier on `net`. Internal to the open-net
 * route, like {@link closeOpenNetSteps}.
 */
export let openNetDeclarations: (
  net: PetriNet,
  configure: (verifier: SmtVerifier) => SmtVerifier,
) => {
  readonly carriers: ReadonlySet<string>;
  readonly mints: ReadonlySet<string>;
  readonly rest: ReadonlySet<string>;
};

export class SmtVerifier {
  /*
   * The caller's configuration. The rewrites {@link prepare} applies (arrivals, inert places,
   * in-flight split, terminals) never touch these; each run copies them into the working
   * fields below and derives the rest afresh, so an option set after a run takes effect.
   */
  private _callerMarking: MarkingState = MarkingState.empty();
  private readonly _callerEnvironmentPlaces = new Set<EnvironmentPlace<any>>();
  private readonly _callerSinkPlaces = new Set<Place<any>>();
  private readonly _callerConditionalSinks: { marker: Place<any>; places: Set<Place<any>> }[] = [];
  /* Working copies, reset by {@link prepare} on every run. */
  private _initialMarking: MarkingState = MarkingState.empty();
  private _environmentPlaces = new Set<EnvironmentPlace<any>>();
  private _sinkPlaces = new Set<Place<any>>();
  private _conditionalSinks: { marker: Place<any>; places: Set<Place<any>> }[] = [];
  private _property: SmtProperty = deadlockFree();
  private readonly _budgetPlaces = new Set<string>();
  /** Transitions declared to mint a fresh ν-name (NU-010); see {@link mintTransitions}. */
  private readonly _mintTransitions = new Set<string>();
  /** Transitions that fire only at rest ([VER-026]); see {@link restTransitions}. */
  private readonly _restTransitions = new Set<string>();
  private _environmentMode: EnvironmentAnalysisMode = alwaysAvailable();
  private _timeoutMs: number = 60_000;
  private _totalBudgetMs: number | null = null;
  private _signal: AbortSignal | null = null;
  /** Set once {@link applyArrivals} has closed the net: the bounds and the environment places it fed. */
  private _arrivals: { readonly min: number; readonly max: number; readonly places: readonly string[]; readonly injected: readonly string[] } | null = null;
  private _timedCounterexampleCheck: boolean = false;
  private _certificateCheck: boolean = true;
  private _counterexampleReplay: boolean = true;
  private _semiflowInvariants: boolean | 'auto' = false;
  private _stateEquation: boolean = false;
  private _linearBound: boolean = true;
  private _stateEquationPhase: boolean = true;
  private _firingBound: boolean = true;
  private _witnessDepth: number = 8;
  private _nuMaxClasses: number = 100_000;
  private _enumerationMaxClasses: number = 50_000;
  private _partialOrderReduction: boolean = true;
  private _stateSpaceCache: StateSpaceCache | null = null;
  private _fragmentMode: FragmentMode = 'base';
  private readonly _carrierPlaces = new Set<string>();
  private _prioritySemantics: PrioritySemantics = 'none';
  /**
   * The priority semantics this run applies: the caller's, or `'none'` when conflict priority
   * cannot hold because a transition it needs split cannot be ({@link applyInFlight}).
   */
  private _effectivePriority: PrioritySemantics = 'none';
  /** The injection and decline steps of this run's `arrivals` closure ([VER-006]). */
  private _arrivalSteps: ReadonlySet<string> = new Set();
  /**
   * What keeps this run's net off the ν routes when one declaration does: a rest transition that
   * writes a coloured place (`restColouredWrite`, [VER-026]), else an undeclared mint
   * (`undeclaredMintsPointer`, [NU-010]); `null` otherwise. Set per run by {@link runPipeline}.
   */
  private _offNuRoutes: string | null = null;
  /** The first transition {@link _offNuRoutes} names, or `null` ([VER-003]). */
  private _offNuRoutesTransition: string | null = null;
  /** Quiescence read strictly, as if no transition were reaped ([TIME-013]); see {@link assumeNoReaping}. */
  private _assumeNoReaping = false;
  /**
   * The transitions a late executor can reap, by name, named on the caller's net before any
   * rewrite; the open-net route names them before it strips the timing. `null` until then.
   */
  private _reapable: ReadonlySet<string> | null = null;
  /** Every firing read as one step ([VER-004]); see {@link assumeAtomicFiring}. */
  private _assumeAtomicFiring = false;
  /** The transitions modelling the environment of a closed open net ([VER-022]), left atomic. */
  private readonly _environmentSteps = new Set<string>();
  /**
   * Set on the verifier `openNetDeclarations` applies an open-net `configureSmt` hook to:
   * it records the declared mints instead of rejecting an unknown one, so the open-net route can
   * answer `unknown` with the reason before either route runs.
   */
  private _probe = false;

  static {
    closeOpenNetSteps = (verifier, environment, reapable) => {
      for (const n of environment) verifier._environmentSteps.add(n);
      verifier._reapable = new Set(reapable);
      return verifier;
    };
    openNetDeclarations = (net, configure) => {
      const probe = new SmtVerifier(net);
      probe._probe = true;
      const configured = configure(probe);
      return {
        carriers: new Set(configured._carrierPlaces),
        mints: new Set(configured._mintTransitions),
        rest: new Set(configured._restTransitions),
      };
    };
  }
  /** The report line of the in-flight split ([VER-004]), once {@link applyInFlight} ran. */
  private _inFlightLine: string | null = null;
  /** Why the in-flight split cannot express this net ([VER-004]); every route declines when set. */
  private _inFlightRefusal: string | null = null;
  /** The transitions the in-flight split rewrote ([VER-004]), in net order; empty when none was. */
  private _inFlightSplit: readonly string[] = [];

  /** Not readonly: {@link applyNetTerminals} swaps in the terminal encoding ([EXEC-042]). */
  private net: PetriNet;
  /**
   * The net as the caller passed it: with the in-flight split it rewrote, the {@link StateSpaceCache}
   * key ([VER-017]).
   */
  private readonly callerNet: PetriNet;

  private constructor(net: PetriNet) {
    this.net = net;
    this.callerNet = net;
  }

  static forNet(net: PetriNet): SmtVerifier {
    return new SmtVerifier(net);
  }

  initialMarking(marking: MarkingState): this;
  initialMarking(configurator: (builder: MarkingStateBuilder) => void): this;
  initialMarking(arg: MarkingState | ((builder: MarkingStateBuilder) => void)): this {
    if (arg instanceof MarkingState) {
      this._callerMarking = arg;
    } else {
      const builder = MarkingState.builder();
      arg(builder);
      this._callerMarking = builder.build();
    }
    return this;
  }

  /**
   * The property to verify (default `deadlockFree()`). Throws on a name-alignment property with
   * no place ([NU-055] AC7): a hand-written object skips the check of `nameAligned` and
   * `quiescentNameAligned`, and its empty `S` would otherwise hold vacuously.
   */
  property(property: SmtProperty): this {
    if (isNameAlignment(property) && property.places.length === 0) {
      throw new Error(`${property.type} needs at least one place`);
    }
    this._property = property;
    return this;
  }

  environmentPlaces(...places: EnvironmentPlace<any>[]): this {
    for (const p of places) this._callerEnvironmentPlaces.add(p);
    return this;
  }

  /**
   * How injection into the {@link environmentPlaces} is modeled ([VER-006]; default
   * `alwaysAvailable()`): `bounded(k)` caps the tokens resident at a time, `arrivals(k)` /
   * `arrivals(min, max)` the total injected over a run — the latter by closing the net before any
   * route runs, so its counterexamples name the injection transitions `env:arrive[i]:<place>` /
   * `env:arrive?[i]:<place>` (and the declines `env:decline[i]`).
   */
  environmentMode(mode: EnvironmentAnalysisMode): this {
    this._environmentMode = mode;
    return this;
  }

  /**
   * Declares expected sink (terminal) places for deadlock-freedom analysis
   * (VER-002): a token resting in one is never stranded, and `TerminatesAtSink`
   * asks whether one of them was reached.
   */
  sinkPlaces(...places: Place<any>[]): this {
    for (const p of places) this._callerSinkPlaces.add(p);
    return this;
  }

  /**
   * Declares places where a token may rest **while `marker` holds a token**
   * (VER-014) — a designed terminal such as a halt or pause marker, under which
   * the work it interrupted legitimately stays where it was delivered.
   *
   * `DeadlockFree` then reads a quiescent marking against the union of the
   * declared sinks, the markers, and every conditional set whose marker is marked:
   * a token in `p` is stranded only when none of those excuse it. The marker
   * itself is at rest whenever it is marked, so `sinkPlacesWhen(halt)` with no
   * further places excuses exactly the halt token. Repeated calls for one marker
   * accumulate; declarations for several markers union. `TerminatesAtSink` is
   * unaffected and reads only {@link sinkPlaces}.
   *
   * ```ts
   * SmtVerifier.forNet(net)
   *   .property(deadlockFree())
   *   .sinkPlaces(done)                       // may always rest
   *   .sinkPlacesWhen(halt, inbox, pending)   // may rest once the run halted
   *   .sinkPlacesWhen(pause, inbox)           // may rest while paused
   * ```
   *
   * An unresolved marker or place contributes nothing, as an unresolved sink
   * does: a mistyped marker makes the property stricter, never laxer.
   */
  sinkPlacesWhen(marker: Place<any>, ...places: Place<any>[]): this {
    let entry = this._callerConditionalSinks.find(c => c.marker.name === marker.name);
    if (entry == null) {
      entry = { marker, places: new Set<Place<any>>() };
      this._callerConditionalSinks.push(entry);
    }
    for (const p of places) entry.places.add(p);
    return this;
  }

  /**
   * Applies the net's own terminal places ([EXEC-042], [VER-014] "Net-declared terminals"):
   * each terminal place inhibits every transition, is a sink, and is a conditional-sink marker
   * excusing every place. The caller restates nothing.
   *
   * A net without terminals is left untouched — the same instance, the same sink declarations —
   * so its scripts stay byte-identical ([VER-013]). The encoded net declares no terminals, so a
   * second call is a no-op.
   */
  /**
   * The `arrivals(min, max)` rewrite ([VER-006]): closes the net over its environment places with the
   * [VER-022] arrival construction ({@link closeArrivals}), before any route and before the
   * terminal rewrite, so terminals inhibit the injection transitions as they inhibit every other.
   * Afterwards the run has no environment places.
   */
  private applyArrivals(): void {
    if (this._environmentMode.type !== 'arrivals' || this._environmentPlaces.size === 0) return;
    const { minTokens: min, maxTokens: max } = this._environmentMode;
    const envPlaces = [...this._environmentPlaces].map(e => e.place);
    const closed = closeArrivals(this.net, this._initialMarking, envPlaces, min, max);
    this.net = closed.net;
    this._initialMarking = closed.initialMarking;
    this._arrivals = { min, max, places: envPlaces.map(p => p.name), injected: closed.injected };
    const own = everyTransition(this.callerNet);
    this._arrivalSteps = new Set([...everyTransition(this.net)].filter(n => !own.has(n)));
    this._environmentPlaces.clear();
  }

  /**
   * Why no ν route may decide this net ([VER-006] AC10), or `null`: under `arrivals(k)` an
   * injection transition producing into a coloured place (a match key or carrier) would be
   * classified as a mint, making two arrivals that may carry one name distinct — which can hide
   * a reachable join, an unsound `proven`.
   */
  private colouredArrivalReason(): string | null {
    if (this._arrivals === null || this._arrivals.injected.length === 0) return null;
    // Every producer of a coloured place counts as declared here: the question is which
    // places are coloured, not whether the mints are declared.
    const fragment = classify(
      this.net, this._fragmentMode, this._carrierPlaces, everyTransition(this.net), isNameAlignment(this._property),
    );
    if (fragment === null) return null;
    const place = this._arrivals.injected.find(p => fragment.isColoured(p));
    if (place === undefined) return null;
    return `environment place '${place}' carries ν-names (a match key or carrier place) and is fed ` +
      'by arrivals(k): an injected token\'s name is unknown, so an arrival is not a fresh mint; ' +
      'refusing to decide it by name (VER-006)';
  }

  /**
   * Declares every place the initial marking marks and the net does not as an **inert** place —
   * no arc touches it — so every route sees the token the executors retain ([CORE-072],
   * [VER-001]): `deadlockFree` finds it stranded unless a sink excuses it, `placeBound` counts it,
   * and it is its own P-invariant. After the arrivals closure, whose places the net declares, and
   * before the terminal rewrite, so a terminal excuses it as it excuses every place.
   *
   * A marking that names only declared places leaves the net untouched — the same instance — so
   * its scripts stay byte-identical ([VER-013]). Idempotent.
   */
  private applyInertPlaces(): void {
    this.net = withInertMarkedPlaces(this.net, this._initialMarking);
  }

  /**
   * The in-flight split ([VER-004]): every transition whose output some transition tests
   * non-monotonically becomes a start and a completion step ({@link splitInFlight}). A net with
   * no such transition is left untouched, the same instance, so its scripts stay byte-identical.
   * One the split cannot express is recorded, and no route answers. After the inert places and
   * before the terminal rewrite, so a terminal's inhibitor counts as a test and also inhibits
   * each completion step. The transitions the arrivals closure added model the environment and
   * stay atomic, and so do the rest transitions, each one step of the host ([VER-026]).
   *
   * Two readings add to the split (`SplitDemand`): a `quiescentCount` with a lower bound on
   * a net with a terminal place (`quiescentCountDemand`), and conflict priority where
   * Route B applies it (`conflictDemand`, `conflictPruningApplies`). When a
   * transition the conflict demand adds cannot be split, conflict priority is turned off for
   * this verification instead (`'none'`) and the report says why (`conflictOffNote`).
   */
  private applyInFlight(): void {
    const environment = new Set([...this._environmentSteps, ...this._arrivalSteps, ...this._restTransitions]);
    const base = inFlightTransitions(this.net, environment);
    const terminal = quiescentCountDemand(this.net, this._property);
    const withTerminal = inFlightTransitionsFor(this.net, environment, terminal);
    const conflict = this.conflictPruningApplies() ? conflictDemand(this.net, this._restTransitions) : emptyDemand();
    let reasons: SplitReasons = {
      tested: base.length > 0,
      terminal: withTerminal.length > base.length,
      conflict: conflict.forced.size > 0,
    };
    let demand = unionDemand(terminal, conflict);
    if (this._assumeAtomicFiring) {
      const split = inFlightTransitionsFor(this.net, environment, demand);
      if (split.length > 0) this._inFlightLine = atomicAssumptionNoteFor(split, reasons).trimEnd();
      return;
    }
    // [NU-052]: the pruning holds only with every pruner and its feeders split. When one of them
    // cannot be, the pruning is off, not the verification.
    let conflictOff: string | null = null;
    if (reasons.conflict) {
      const split = inFlightTransitionsFor(this.net, environment, demand);
      const unsplittable = firstUnsplittable(this.net, this._carrierPlaces, split);
      if (unsplittable !== null) {
        conflictOff = conflictOffNote(unsplittable[0], unsplittable[1]);
        this._effectivePriority = 'none';
        reasons = { ...reasons, conflict: false };
        demand = terminal;
      }
    }
    const outcome = splitInFlightFor(this.net, this._carrierPlaces, environment, demand);
    if (outcome.type === 'atomic') {
      if (conflictOff !== null) this._inFlightLine = conflictOff.trimEnd();
    } else if (outcome.type === 'split') {
      this.net = outcome.net;
      this._inFlightSplit = outcome.split;
      this._inFlightLine = ((conflictOff ?? '') + splitNoteFor(outcome.split, reasons)).trimEnd();
    } else {
      this._inFlightRefusal = outcome.reason;
    }
  }

  /**
   * Whether Route B will read conflict priority ([NU-052]): it is selected, the property is a
   * name-alignment one ([NU-055]) or the net has a ν-join, and no transition is read as
   * reapable, since Route B turns the pruning off itself on a net with one. Route B takes every
   * property of a net with a ν-join: first where {@link runPipeline} triggers it, otherwise to
   * decide a name-blind `violated` ({@link nameBlindViolated}), which a budget place does not
   * prevent. No other route reads it.
   */
  private conflictPruningApplies(): boolean {
    return this._prioritySemantics === 'conflict'
      && (isNameAlignment(this._property) || [...this.net.transitions].some(t => t.matchSpec !== null))
      && this.reapableSet.size === 0;
  }

  /**
   * The priority semantics Route B may read on this configuration ([NU-052]): `'conflict'` only
   * where {@link conflictPruningApplies} and the in-flight split kept it on, since only then are
   * the pruners and their feeders split.
   */
  private routeBPriority(): PrioritySemantics {
    return this._effectivePriority === 'conflict' && this.conflictPruningApplies() ? 'conflict' : 'none';
  }

  /**
   * Derives the net and the declarations every route reads from the caller's configuration:
   * the arrivals closure, the inert places, the in-flight split and the terminal rewrite, in that
   * order. Starts from the caller's net and declarations on every run, so an option changed
   * between two runs (the environment mode, {@link assumeAtomicFiring}, the carrier places)
   * reaches the rewrites instead of meeting the previous run's net.
   */
  private prepare(): void {
    this.net = this.callerNet;
    this._initialMarking = this._callerMarking;
    this._environmentPlaces = new Set(this._callerEnvironmentPlaces);
    this._sinkPlaces = new Set(this._callerSinkPlaces);
    this._conditionalSinks = this._callerConditionalSinks.map(c => ({ marker: c.marker, places: new Set(c.places) }));
    this._arrivals = null;
    this._arrivalSteps = new Set();
    this._inFlightLine = null;
    this._inFlightRefusal = null;
    this._inFlightSplit = [];
    this._effectivePriority = this._prioritySemantics;
    // [TIME-013]: the reapable transitions are named on the caller's net.
    this.nameReapable();
    this.applyArrivals();
    this.applyInertPlaces();
    this.applyInFlight();
    this.applyNetTerminals();
  }

  private applyNetTerminals(): void {
    const net = this.net;
    if (net.terminals.size === 0) return;
    const terminals = [...net.terminals];
    const all = terminalExcusedPlaces(net);
    this.net = withTerminalInhibitors(net);
    for (const p of terminals) {
      if (![...this._sinkPlaces].some(s => s.name === p.name)) this._sinkPlaces.add(p);
      let entry = this._conditionalSinks.find(c => c.marker.name === p.name);
      if (entry == null) {
        entry = { marker: p, places: new Set<Place<any>>() };
        this._conditionalSinks.push(entry);
      }
      const present = new Set([...entry.places].map(q => q.name));
      for (const q of all) if (!present.has(q.name)) entry.places.add(q);
    }
  }

  /**
   * Declares ν-net budget places (NU-040): places whose token count bounds the
   * live correlation pool (they gate fresh-name minting). Declaring at least one
   * places the net in the decidable bounded fragment, so reachability-safety
   * properties over its ν-joins are verified (the matched transitions are
   * over-approximated). Without any budget place, a net that mints fresh names
   * is treated as unbounded and the verifier returns `unknown` (NU-050).
   *
   * The declaration also states the mint contract of NU-010 for every transition that consumes
   * the place: where such a transition writes a coloured place (a match key, carrier or relay
   * target) without consuming one, its action writes a name it minted with `freshName()` in that
   * firing. The ν routes read those writes as fresh names. See {@link mintTransitions}.
   */
  budgetPlaces(...places: Place<any>[]): this {
    for (const p of places) this._budgetPlaces.add(p.name);
    return this;
  }

  /**
   * Declares transitions that mint (NU-010): where such a transition writes a coloured place (a
   * match key, carrier or relay target) without consuming one, its action writes a name it minted
   * with `freshName()` in that firing.
   *
   * The ν routes (Route A and Route B of NU-050) read such a write as a fresh name, and they
   * cannot check that an action does so: an action may as well copy a correlation id out of its
   * input, as the built-in `fork()` does, and two copies of one id join at run time. So a
   * transition that writes a coloured place without consuming one is read as a mint only when it
   * is declared, here or by consuming a declared {@link budgetPlaces | budget place}. An
   * undeclared one keeps the net off both routes, and the verifier answers through the
   * name-blind over-approximation. What the executor writes on timeout is never a mint, declared
   * or not (IO-013, IO-014). Accumulating. Throws, naming the transition, if one is not in the
   * net.
   */
  mintTransitions(...transitions: (Transition | string)[]): this {
    const names = transitions.map(t => (typeof t === 'string' ? t : t.name));
    // A probe of the open-net route records the names; verifyOpenNet rejects them itself.
    const unknown = this._probe ? null : unknownMintReason(this.callerNet, names);
    if (unknown !== null) throw new Error(unknown);
    for (const name of names) this._mintTransitions.add(name);
    return this;
  }

  /**
   * The transitions the ν routes may read as mints (NU-010): the declared ones and those consuming
   * a declared budget place. A rest transition among them never is one: both routes decline before
   * they read it ({@link restColouredWrite}, [VER-026]).
   */
  private declaredMints(): Set<string> {
    return declaredMints(this.net, this._budgetPlaces, this._mintTransitions);
  }

  /**
   * Lists rest transitions (VER-026): transitions that model a step the host takes only once the
   * net is at rest, such as `next: answer → userIn`, which opens the next turn of a session. The
   * verifier fires a listed transition only at a marking whose arcs enable no unlisted one, so the
   * tokens of two turns do not mix. No executor reads this option.
   *
   * The verdict speaks for a host that keeps that premise: at the marking where it takes the step,
   * no unlisted transition is enabled, no action is in flight and no token accepted before it is
   * still waiting to enter. The report names the listed transitions and states the premise; the
   * verifier cannot check the host.
   *
   * List every step the host can take at rest. An unlisted `stop: answer → done` beside a listed
   * `next: answer → userIn` is enabled wherever `next` is, so `next` never fires and the verdict
   * covers one turn. A route that closes its state graph reports that; the others do not check it.
   *
   * A listed transition must be `immediate` and no ν-join, and no unlisted transition may have a
   * `deadline` or `window` timing; otherwise the verdict is `unknown`, naming the transition. Not
   * available with `verifyOpenNet`. Accumulating. Throws, naming the transition, if one is not in
   * the net.
   */
  restTransitions(...transitions: (Transition | string)[]): this {
    const names = transitions.map(t => (typeof t === 'string' ? t : t.name));
    // A probe of the open-net route records the names; verifyOpenNet rejects them itself.
    const unknown = this._probe ? null : unknownRestReason(this.callerNet, names);
    if (unknown !== null) throw new Error(unknown);
    for (const name of names) this._restTransitions.add(name);
    return this;
  }

  /** The guard every route applies ([VER-026]), or `null` with no transition listed. */
  private get rest(): RestGuard | null {
    return this._restTransitions.size === 0
      ? null
      : { listed: this._restTransitions, arrivalSteps: this._arrivalSteps };
  }

  /**
   * Why the ν routes decline this net for a rest transition that writes a coloured place
   * ([VER-026]), or `null`.
   */
  private restColouredWrite(): { reason: string; transition: string } | null {
    return restColouredWrite(
      this.net, this._restTransitions, colouredPlaces(this.net, this._fragmentMode, this._carrierPlaces));
  }

  timeout(ms: number): this {
    this._timeoutMs = ms;
    return this;
  }

  /**
   * Bounds the whole of {@link verify} by `ms` milliseconds of wall-clock time ([VER-013];
   * default: no total budget, and behaviour is exactly as without this call).
   *
   * {@link timeout} bounds each z3 process, and a verification can run several — the bound
   * query, the state-equation phase and its certificate check, the firing bound, the bounded
   * witness query, the fixpoint query and its certificate check — besides solver-free work:
   * the enumeration and Route B graph builds, the siphon/trap search, the semiflow enumeration,
   * the colour-slot simplex
   * (its own phase, `colour-slot bound`, polled before every pivot). The total budget starts at
   * the top of `verify()`; every z3 process then gets the smaller of its own budget and what
   * remains (no process starts once nothing remains), and the solver-free builds and loops poll
   * it. When it runs out the verdict is `unknown`, with the reason and report line
   * `total verification budget of <N> ms exhausted during <phase>`. A verdict reached before
   * that stands.
   *
   * Under a total budget the fixpoint query is no longer promised its full {@link timeout}
   * after the firing-bound phase ({@link firingBound}): it gets what is left.
   */
  totalBudget(ms: number): this {
    if (!Number.isFinite(ms) || ms < 0) {
      throw new Error(`total budget must be a non-negative number of milliseconds: ${ms}`);
    }
    this._totalBudgetMs = ms;
    return this;
  }

  /**
   * Cancels {@link verify} when `signal` fires ([VER-013]; default: none).
   *
   * Cancellation is the {@link totalBudget}'s stop mechanism with a different trigger: every
   * point that polls the budget (the graph builds, the siphon/trap search, the semiflow
   * enumeration, the colour-slot simplex, the start of each phase) also sees the signal, and a
   * z3 process in flight is killed the moment it fires rather than at its watchdog. The verdict
   * is then `unknown` with the reason and report line `verification cancelled during <phase>`,
   * the phase named as for an exhausted budget. A verdict reached before the signal fires stands. A signal that has
   * already fired cancels during `net preparation`. When a {@link totalBudget} is set too,
   * whichever stop comes first names the reason.
   *
   * The graph builds and loops are synchronous: an abort dispatched on the event loop cannot run
   * while one of them does, so it takes effect at the next phase boundary (or, for a z3
   * process, at once). The builds still poll `signal.aborted`, so a signal whose flag is set
   * from elsewhere stops them mid-way.
   */
  signal(signal: AbortSignal): this {
    this._signal = signal;
    return this;
  }

  /**
   * Checks a `violated` counterexample under the net's timing ([VER-023]; default: off).
   *
   * The verdict is the untimed claim ([VER-004]) and stays so: this never changes a verdict. On
   * a timed net without environment places or ν-matching transitions (the graph models neither
   * injection nor names) whose counterexample came from the untimed model, it
   * builds the **timed** state-class graph — same net, initial marking and terminal rewrite as
   * the other routes, up to {@link enumerationMaxClasses} classes and within the
   * {@link totalBudget} — and decides the same property over it with the same predicate; a
   * truncated graph is decided over its explored prefix as the enumeration route does. The
   * outcome lands in {@link SmtVerificationResult.counterexampleTiming}: `'timed-confirmed'`
   * (the counterexample is replaced by the shortest timed path), `'spurious-under-timing'`
   * (the graph closed and nothing violates: the property holds under timing, a timed claim
   * only), or `'timed-undecided'`. That timed claim assumes an on-time executor with atomic
   * firings (no transition reaped or fired after its latest bound, no action duration), and the
   * report says so. It does not use the {@link stateSpaceCache}.
   */
  timedCounterexampleCheck(on: boolean): this {
    this._timedCounterexampleCheck = on;
    return this;
  }

  /**
   * Assumes **atomic firings**: no transition tests a place while an action that writes it is in
   * flight ([VER-004], [EXEC-003]; default `false`).
   *
   * The executor consumes a firing's inputs when its action starts and deposits its outputs when
   * the action completes; an asynchronous action leaves that gap open while it runs, and a
   * synchronous one until the end of its firing pass. By default every transition whose output
   * some transition tests with an inhibitor, reset or draining input (`all`, `atLeast`), or that
   * marks a terminal place, is verified in two steps: a start that consumes and marks
   * `inflight:<name>`, and an immediate `complete:<name>` that deposits. Two readings split more:
   * a `quiescentCount` with a lower bound on a net with a terminal place that does not waive it
   * splits every transition depositing into a counted or waiver place, since a terminal stop
   * abandons an action in flight ([EXEC-042]); and `'conflict'` priority semantics splits every
   * pruning transition and every transition feeding one ({@link prioritySemantics}). A net with
   * no such transition verifies identically either way. A counterexample that starts a
   * transition again while it is in flight says that only the Rust executor does that
   * ([CONC-002]).
   *
   * `true` reads every firing as one step again, and the report of a net with such a transition
   * then says the verdict rests on that assumption.
   */
  assumeAtomicFiring(on: boolean): this {
    this._assumeAtomicFiring = on;
    return this;
  }

  /**
   * Assumes an **on-time executor**: no transition is reaped and none fires after its latest
   * bound ([VER-002], [VER-004], [TIME-006], [TIME-013]; default `false`).
   *
   * A `deadline` / `window` transition still enabled past its latest bound plus the executor's
   * tolerance is reaped: disabled, its tokens left in place, and not re-enabled until one of its
   * input places changes. A late executor can therefore come to rest at a marking that still
   * enables it. By default every quiescence property (`deadlockFree`, `terminatesAtSink`,
   * `quiescentCount`, `joinedOrDeadLettered` and the conditional sinks of [VER-014]) is evaluated
   * at every **reap-quiescent** marking (one where every enabled transition is reapable) on
   * every route, so a `proven` holds for late executors too. A late executor also fires an
   * `exact` transition after its bound, so Route B, the one route that keeps timing, drops the
   * latest bound of every deadline, window and exact transition for every property.
   *
   * `true` restores the strict quiescence (no transition enabled) and Route B's strong-semantics
   * graph, and the report of a net with such a transition then says the verdict assumes an
   * on-time executor. On Route B that graph also reads each firing as one instant step, so a
   * verdict Route B reaches assumes as well that an action takes no time, and its report says so:
   * an action that runs while a latest bound passes lets other transitions fire first. A net
   * timed only with `immediate` and `delayed` verifies identically either way.
   */
  assumeNoReaping(on: boolean): this {
    this._assumeNoReaping = on;
    return this;
  }

  /** Names the reapable transitions off the caller's net unless that was done already. */
  private nameReapable(): void {
    if (this._reapable === null) this._reapable = reapableTransitions(this.net);
  }

  /** The transitions whose enabledness does not keep a marking from resting: none under {@link assumeNoReaping}. */
  private get reapableSet(): ReadonlySet<string> {
    if (this._assumeNoReaping) return new Set();
    return this._reapable ?? reapableTransitions(this.net);
  }

  /**
   * The transitions whose latest bound a late executor overruns ([TIME-006], [TIME-013]): every
   * deadline, window and exact transition, none under {@link assumeNoReaping}. Route B drops
   * their latest bound (`relaxLate`).
   */
  private get lateSet(): ReadonlySet<string> {
    return this._assumeNoReaping ? new Set() : lateTransitions(this.net);
  }

  /** The flat net every encoder reads, its reapable transitions and its rest roles marked. */
  private flatNet(): FlatNet {
    const reapable = this.reapableSet;
    const flat = flatten(this.net, this._environmentPlaces, this._environmentMode, t => reapable.has(t.name));
    const rest = this.rest;
    return rest === null ? flat : { ...flat, restRoles: restRoles(rest, flat) };
  }

  /**
   * The report line on reaping ([TIME-013]) for a net with a reapable transition: the reap-aware
   * reading of a quiescence property, or the on-time executor a verdict reached under
   * {@link assumeNoReaping} rests on. On a ν-net Route B also reads the latest bounds
   * ([TIME-006]), so there an exact transition alone makes the assumption line appear. `null`
   * when the net has no such transition or lateness cannot bear on the verdict (a marking
   * property off Route B). `routeB` picks the assumption line of a verdict Route B reached, which
   * also assumes that an action takes no time (`noReapingRouteBNote`).
   */
  private reapingLine(routeB = false): string | null {
    const inNet = this._reapable ?? reapableTransitions(this.net);
    // NU-055: a name-alignment property goes to Route B on any net.
    const onRouteB = isNameAlignment(this._property) || [...this.net.transitions].some(t => t.matchSpec !== null);
    const lateInNet = new Set(inNet);
    if (onRouteB) for (const n of lateTransitions(this.net)) lateInNet.add(n);
    if (lateInNet.size === 0) return null;
    if (isReachabilitySafety(this._property) && !onRouteB) return null;
    if (this._assumeNoReaping && routeB) return noReapingRouteBNote(lateInNet).trimEnd();
    if (this._assumeNoReaping) return noReapingAssumptionNote(lateInNet).trimEnd();
    // Route B's own note says which latest bounds it lifted.
    return inNet.size === 0 ? null : reapAwareNote(inNet).trimEnd();
  }

  /**
   * Enables/disables the independent IC3 certificate check (default: enabled).
   *
   * When a proven verdict comes from the IC3/Spacer path on the flat count
   * encoding, the synthesized inductive invariant is re-validated with a plain
   * solver against the UNSTRENGTHENED step relation — VC1 (init), VC2
   * (consecution), VC3 (safety) — so a Spacer or encoder defect cannot certify
   * a false PROVEN. A certificate that fails validation downgrades the verdict
   * to unknown. Structural proofs and the coloured ν-encoding are unaffected.
   */
  certificateCheck(enabled: boolean): this {
    this._certificateCheck = enabled;
    return this;
  }

  /**
   * Enables/disables abstract counterexample replay (default: enabled).
   *
   * When a violated verdict comes from the flat count encoding, the decoded
   * counterexample states (an order-free set — the derivation tree is walked in
   * traversal order, not firing order) are re-executed TS-side against the
   * abstract semantics the encoder emits (Lean's `fireA`, Basic.lean), searching
   * for a firing order from M₀ to a property-violating marking. See
   * `SmtVerificationResult.counterexampleConfirmed` for how each outcome lands.
   *
   * It governs the replay behind the fixpoint query only: a run a pre-fixpoint phase reports
   * (VER-018, VER-019, VER-025) is replayed by the phase itself, with this option on or off.
   */
  counterexampleReplay(enabled: boolean): this {
    this._counterexampleReplay = enabled;
    return this;
  }

  /**
   * Also hands the validated **P-semiflows** to the encoders as invariants
   * (VER-007; default: disabled — the encoders then see only the null-space basis).
   *
   * Every validated semiflow is a conservation law in its own right (`y >= 0`,
   * `y·C = 0`, `y·M0` exact, zero weight on every reset / consume-all place), and
   * the Farkas enumeration returns the *minimal* laws of the net. The null-space
   * basis the encoders get by default is one basis of many: elimination hands back
   * mixed-sign rows (discarded as not semi-positive) or rows that fold a reset place
   * into a chain whose other combinations avoid it (dropped by the H1 guard). On a
   * net with a few reset arcs that can lose every law of the chains those arcs
   * touch, and without them IC3 has to rediscover the conservation of each chain —
   * on a ~100-place net it does not within any practical budget.
   *
   * **Turn this on if the net has any `all()` / `atLeast(n)` or reset arc on a busy
   * place** — draining an input queue is the everyday case. Every basis row whose
   * support touches such a place fails the H1 guard and is dropped, so the encoders
   * run on a deficient invariant set and nothing in the report says a law is missing
   * beyond the `Dropped` lines.
   *
   * This reaches the **name-coloured** encoder (NU-050) as well as the flat one, and
   * it matters most there. On a 113-place ν-net, whole-net deadlock-freedom went from
   * `unknown` after 50 minutes to `proven` in about 15 seconds with this option as the
   * only change; on the flat path, reachability-safety queries that timed out at 120 s
   * close in about a second.
   *
   * Soundness is unchanged: the semiflows pass the same exact re-validation as the
   * basis rows, the union is pure strengthening (`Semiflow.lean`,
   * `semiflow_union_sound`), and the certificate check re-proves the strengthened
   * invariant — that check is flat-path only, so a coloured `proven` reports
   * `Certificate check: not applicable (name-coloured encoding)`. Off by default so
   * reports stay byte-equal.
   */
  /**
   * `'auto'` decides whether the semiflows would add **information to the
   * encoding**, which is not the same question as whether they would appear in
   * {@link SmtVerificationResult.invariants} for a caller who reads them.
   *
   * A complete basis spans every conservation law of the net, so a semiflow it
   * spans constrains nothing further and IC3 gains nothing from it — that is why
   * `'auto'` skips the enumeration there. But the basis is the *signed*
   * null-space, and a law it spans need not appear in it in **non-negative**
   * form; only the Farkas enumeration produces that. A caller inspecting the
   * invariant list for a law of a given shape — "a non-negative law weighting the
   * budget place and every running place positively" — can therefore find nothing
   * on a net that plainly has one. Such a caller should ask for the union
   * explicitly: `'auto'` is the setting to prefer for verification, not for
   * harvesting.
   */
  semiflowInvariants(enabled: boolean | 'auto'): this {
    this._semiflowInvariants = enabled;
    return this;
  }

  /**
   * Enables/disables the linear state-equation bound phase (VER-015; default:
   * enabled). A reachability-safety property whose violating markings exceed some
   * `y·M <= y·M0` with `y >= 0`, `y·C <= 0` is then proven structurally, from one
   * linear query re-checked in exact integer arithmetic, before any fixpoint search.
   * Disable it to force the IC3/PDR path — for its certificate, or to exercise the
   * fixpoint engine itself.
   */
  linearBound(enabled: boolean): this {
    this._linearBound = enabled;
    return this;
  }

  /**
   * Encodes the **state equation** with firing counters (VER-016; default:
   * disabled — the encoding then carries places only).
   *
   * The flat encoding gains one counter `n_t` per flat transition and every
   * transition rule conjoins the marking equation `M' = M0 + C·n'` for each place
   * whose column is exact (no consume-all / reset arc, not injected). Every linear
   * consequence of the marking equation — the equality laws of VER-005/VER-007
   * **and** the inequality laws `y·M ≤ y·M0` (`y ≥ 0, y·C ≤ 0`) and their mixed-sign
   * kin, which are what an *ordering* argument ("both join slots armed means every
   * upstream stage has run, so nothing can still halt") looks like in linear
   * arithmetic — is then available to Spacer as a fact rather than a lemma it has to
   * invent. On a 50-place agent-dispatch workflow, proper completion under conditional
   * sinks went from `unknown` after 120 s to `proven` in 1.5 s with this as the only
   * change; a 53-place pipeline stage before a join, `unknown` at 300 s, proves in
   * under a second.
   *
   * The cost is a larger state (places + transitions) and a slower witness search
   * on genuinely violated properties (about 1.5× on the nets above), so it is opt-in.
   * Soundness is unchanged: the counters are exact bookkeeping, the equation holds
   * on every reachable state by construction (`Strengthening.lean`, the same shape
   * as the equality laws), and the certificate check re-proves it against the raw
   * step relation, whose only counter knowledge is the increment. Not applied to the
   * name-coloured encoding or Route B, which the report says when it applies.
   *
   * Not {@link stateEquationPhase}, the VER-018 pre-phase (on by default) that can decide
   * the property instead of the fixpoint query.
   */
  stateEquation(enabled: boolean): this {
    this._stateEquation = enabled;
    return this;
  }

  /**
   * Enables/disables the state-equation phase (VER-018; default: enabled).
   *
   * Before the fixpoint query, one linear query asks whether a marking the marking
   * equation (`M = M0 + C·n`, `n ≥ 0`, an upper bound on a cleared place) admits violates
   * the property; `unsat` proves it. A `sat` candidate is settled cheapest first: a run
   * within its firing counts that reaches a violation (the counterexample), an initially
   * marked trap it empties, or an inequality `a·M ≤ b` kept by the exact step relation
   * that excludes it. The refinement is added and the query asked again.
   *
   * The proof `SE ∧ refinements` passes the certificate check before it is reported, and
   * the report prints each refinement, e.g. `Merge/hasdata <= Merge/ready_0 +
   * Merge/ready_1` on a workflow join. When nothing settles a candidate, the pipeline
   * continues unchanged. Flat path only: skipped for a ν-net and under `ignore` with
   * environment places. Runs within the full {@link timeout}; the certificate check gets
   * its own.
   *
   * Not {@link stateEquation}, which adds firing counters inside the fixpoint encoding.
   */
  stateEquationPhase(enabled: boolean): this {
    this._stateEquationPhase = enabled;
    return this;
  }

  /**
   * Enables/disables the firing-bound phase (VER-019; default: enabled).
   *
   * Weights `r ≥ 0` that every firing lowers by at least one bound every run by
   * `K = r·M0` firings, so a bounded model check to depth `K` decides the property. The
   * depth doubles from 8, which finds a short counterexample early. Without such weights
   * the report names the transitions the marking equation lets repeat, and the fixpoint
   * query runs.
   *
   * A proof carries no inductive invariant: the ranking is re-checked in exact integer
   * arithmetic, and a counterexample is replayed. Runs after the state-equation phase, on
   * the same nets, within half the {@link timeout}. The fixpoint query after it still gets its
   * full timeout — except under a {@link totalBudget}, which caps it at what remains.
   */
  firingBound(enabled: boolean): this {
    this._firingBound = enabled;
    return this;
  }

  /**
   * The depth of the bounded witness phase (VER-025; default: 8). `0` disables it.
   *
   * Directly before the flat fixpoint query, one linear query asks for a run of at most `n`
   * steps from the initial marking to a violating one, where a step fires a transition or
   * injects a token into an environment place ([VER-006]). A run it finds is replayed under
   * the exact abstract semantics, trimmed (it ends at the first violating marking it reaches,
   * and no single step of it can be dropped; the empty run when the initial marking violates),
   * and reported `violated`, confirmed. Anything else (no such run, an inconclusive solver, a run that does
   * not replay) leaves the pipeline unchanged and the fixpoint query runs: the phase never
   * reports `proven`, since the net may run longer than `n` steps.
   *
   * Runs within an eighth of the {@link timeout}, also with {@link counterexampleReplay}
   * disabled (that option governs the replay after the fixpoint query). Skipped on a ν-net
   * whose verdict the ν guard would turn into `unknown` (a quiescence property, or no budget
   * place declared).
   *
   * @throws Error when `n` is negative or not an integer
   */
  witnessDepth(n: number): this {
    if (n < 0) throw new Error(`witnessDepth must be non-negative, got ${n}`);
    if (!Number.isInteger(n)) throw new Error(`witnessDepth must be an integer, got ${n}`);
    this._witnessDepth = n;
    return this;
  }

  /**
   * Sets the class-count cap for the ν-aware state-class-graph analysis (NU-050,
   * Route B). When the symbolic name-aware graph would exceed this, the analysis
   * truncates (the live correlation pool is not structurally bounded): a violation among
   * the classes it explored is still `violated`, with the shortest witness in the explored
   * graph (VER-012 AC3); otherwise the verdict is `unknown`. Default 100_000.
   */
  nuMaxClasses(max: number): this {
    this._nuMaxClasses = max;
    return this;
  }

  /**
   * Sets the class budget for the bounded state-space enumeration route
   * (VER-017; default 50 000). `0` disables the route, so every query goes to
   * the SMT pipeline.
   *
   * When the state-class graph closes within the budget the property is decided
   * exactly — sound and complete over the timed semantics — and no solver runs.
   * This is what makes a long pipeline tractable: IC3 needs a frame per stage and
   * its cost climbs with the cube of the length, while enumeration is linear in
   * the reachable state space. A forty-node chain (370 places, 1 967 classes)
   * takes 410 s on the fixpoint path and 0.11 s here.
   *
   * When the graph exceeds the budget, a violation among the classes it explored is
   * still decided here — every explored class is reachable; only an expanded class
   * without successors counts as quiescent — and a prefix never proves anything.
   * Otherwise the route declines and the SMT pipeline runs unchanged — it can only
   * add verdicts, never remove them. It is
   * skipped for ν-nets, which have their own exact route (NU-050, Route B), for
   * nets with environment places, whose injection the graph does not model, and
   * for **timed** nets, where its verdict would be the weaker timed claim rather
   * than the untimed one the encoders make (VER-004).
   */
  enumerationMaxClasses(max: number): this {
    this._enumerationMaxClasses = max;
    return this;
  }

  /**
   * Stubborn-set reduction of the enumeration route (VER-024), on by default. For a quiescence
   * property (`deadlockFree`, `terminatesAtSink`, `joinedOrDeadLettered`, `quiescentCount`) the
   * route expands, at each class, only the enabled transitions of one stubborn set. Every
   * reachable dead marking is kept, so the verdict is unchanged, and a net that forks into
   * independent subnets closes in about the sum of their state spaces instead of the product.
   * A violation's witness is the shortest path in the reduced graph, which may be longer than
   * the shortest run. `false` restores the full graph.
   */
  partialOrderReduction(enabled: boolean): this {
    this._partialOrderReduction = enabled;
    return this;
  }

  /**
   * Whether the enumeration reads a stubborn-set reduced graph ([VER-024]): a quiescence
   * property, on a net without a drained forward ([IO-014]). Arrival steps beside rest
   * transitions need the full graph ([VER-026]).
   */
  private get stubbornEnumeration(): boolean {
    if (this.rest !== null && this._arrivalSteps.size > 0) return false;
    switch (this._property.type) {
      case 'deadlock-free':
      case 'terminates-at-sink':
      case 'joined-or-dead-lettered':
      case 'quiescent-count':
        return this._partialOrderReduction && drainedForward(this.net) === null;
      default:
        return false;
    }
  }

  /**
   * Shares the bounded state-space enumeration route's state-class graph across queries
   * (VER-017). The graph depends only on the net and the initial marking, so every verifier
   * given the same `cache`, net instance and initial marking builds it once; a remembered
   * truncation, kept with its explored prefix, makes a later query at the same or a smaller
   * budget skip the build and only check that prefix for a violation.
   *
   * The verdict, witness and route are the same as without the cache — except that a query at a
   * budget below a remembered truncation checks the larger remembered prefix, so it can find a
   * violation an uncached query at its own budget would not reach (still a real firing
   * sequence, never a `proven`). The report adds one line when a cached graph or a cached
   * truncation was used. Without this call behaviour is unchanged.
   */
  stateSpaceCache(cache: StateSpaceCache): this {
    this._stateSpaceCache = cache;
    return this;
  }

  /**
   * Selects the ν-net coloured-place fragment for Route B (NU-051). `base`
   * (default) admits the shipped mint → matched-join fragment only; `extended`
   * additionally admits the opt-in coloured-consumer (drain/relay) role and the
   * declared {@link carrierPlaces}. When `extended` is requested but the net
   * falls outside the coloured-consumer fragment, Route B declines and a short
   * note is appended to the report before falling back to the sound
   * over-approximation.
   */
  fragmentMode(mode: FragmentMode): this {
    this._fragmentMode = mode;
    return this;
  }

  /**
   * Declares ν-net *carrier* places (NU-051, EXTENDED only): intermediate places
   * that carry a fresh name from the minting fork onward to a ν-join input. Under
   * {@link fragmentMode} `extended` they are unioned into the coloured set so the
   * existing mint co-mints one fresh name into all of them; under `base` they are
   * ignored. Accumulating. Throws if a declared place is not in the net — a
   * mistyped carrier name would let two fork branches mint independent names, so
   * the join never becomes name-enabled and the verifier would otherwise report a
   * confident false deadlock; it must surface, never silently proceed.
   */
  carrierPlaces(...places: Place<any>[]): this {
    for (const p of places) {
      if (![...this.callerNet.places].some(np => np.name === p.name)) {
        throw new Error(`declared carrier place '${p.name}' not in the net`);
      }
      this._carrierPlaces.add(p.name);
    }
    return this;
  }

  /**
   * Selects how the Route-B name-aware analyzer treats transition priority
   * (NU-052). Defaults to `'none'` (the priority-blind over-approximation).
   * `'conflict'` models the executor's conflict-only priority resolution, so a
   * lower-priority transition pre-empted by a conflicting, no-later-ready,
   * strictly-higher-priority one is not explored — removing spurious
   * dead-letter-drain stalls the eager, priority-ordered executor never produces.
   *
   * The pruning holds only while no pruning transition, and no transition feeding one, has an
   * action in flight ([VER-004]): `verify` splits all of them into a start and a completion
   * step, and a pruner pre-empts nothing while its own action runs. When one of them cannot be
   * split (such as a ν-join or a writer into a coloured place), the pruning is off for that call and the
   * report says so.
   */
  prioritySemantics(semantics: PrioritySemantics): this {
    this._prioritySemantics = semantics;
    return this;
  }

  /**
   * The name-coloured plan and its encoding, or a null plan when the net is outside
   * the fragment (NU-050) and a null encoding when the property names a place the net
   * does not resolve.
   *
   * {@link verify} and {@link encodeScripts} share this deliberately. They used to
   * invoke `buildColouredPlan` and `encodeColoured` separately, so handing the encoder
   * the wrong one of the two lists changed only one of them — and the script-parity
   * goldens are generated from `encodeScripts`. Unifying the invocation closes that. It
   * does not make the two paths identical: each still computes its own invariant list,
   * so they can still drift through the arguments rather than the call.
   *
   * `invariants` is what the encoder conjoins into every rule body (the null-space
   * basis, unioned with the semiflows when VER-007 is enabled). `lp` solves the
   * colour-slot program of NU-053 (`slot-bound-lp`) and `onSlotBound` receives the
   * re-checked bound; both go to `buildColouredPlan` unchanged, which calls `lp` only after
   * every structural refusal. {@link verify} runs the solve as its own step and reports the
   * bound; {@link encodeScripts} solves bare and reports nothing.
   */
  private colouredAttempt(
    flatNet: FlatNet,
    invariants: readonly PInvariant[],
    lp: (coloured: readonly number[]) => LpAnswer,
    onSlotBound: (bound: SlotBound) => void = () => {},
  ): { plan: ColouredPlan | null; encoding: SmtEncoding | null } {
    const hasMatch = [...this.net.transitions].some(t => t.matchSpec !== null);
    const nuBounded = this._budgetPlaces.size > 0;
    // The name-coloured encoding has no injection rule (VER-006): its environment places
    // would stay empty and every verdict would describe the closed net. Decline, so the
    // flat encoding, which models injection, answers soundly.
    if (!hasMatch || !nuBounded || flatNet.environmentInjection.size > 0) return { plan: null, encoding: null };
    // VER-006 AC10: an arrival into a coloured place is not a mint.
    if (this.colouredArrivalReason() !== null) return { plan: null, encoding: null };
    // VER-026: neither is a rest transition.
    if (this.restColouredWrite() !== null) return { plan: null, encoding: null };
    const plan = buildColouredPlan(
      this.net, flatNet, this._initialMarking, this.declaredMints(),
      this._fragmentMode, this._carrierPlaces, lp, onSlotBound,
    );
    if (plan == null) return { plan: null, encoding: null };
    return {
      plan,
      encoding: encodeColoured(
        plan, flatNet, this._initialMarking, this._property, invariants, this._sinkPlaces,
        this._conditionalSinks,
      ),
    };
  }

  /**
   * The SMT-LIB2 scripts {@link verify} would send to z3 for this configuration,
   * without running a solver (VER-013 AC1): the HORN query (flat, or name-coloured
   * when a declared budget puts the net on Route A's exact encoding) and, for the
   * flat encoding, the certificate-check script built around
   * {@link placeholderCertificate}. This is what the cross-language golden tests diff
   * byte for byte. Route B, the structural pre-check and the unresolved-place
   * refusal are bypassed: it is what Route A encodes.
   *
   * @throws Error for a name-alignment property ([NU-055]): only Route B decides it, and Route B
   *   sends no script, so there is none to return.
   * @throws Error naming the transition when the rest transitions make every route decline
   *   ([VER-026]), or when two transitions share a name ([VER-001]).
   */
  encodeScripts(): EncodedScripts {
    // NU-055: only Route B, which sends no script, decides a name-alignment property.
    if (isNameAlignment(this._property)) throw new Error(routeBOnlyReason(this._property));
    // NU-010: scripts without a declaration the caller made would not be the scripts it asked for.
    const unknownMint = unknownMintReason(this.callerNet, this._mintTransitions);
    if (unknownMint !== null) throw new Error(unknownMint);
    const sharedName = sharedNameRefusal(this.callerNet);
    if (sharedName !== null) throw new Error(sharedName.reason);
    const restRefused = restRefusal(this.callerNet, this._restTransitions);
    if (restRefused !== null) throw new Error(restRefused.reason);
    // CORE-043: the caller's net, once, before any rewrite.
    requireOutputProducingActions(this.callerNet);
    this.prepare();
    const flatNet = this.flatNet();
    const matrix = IncidenceMatrix.from(flatNet);
    const { valid: basis, dropped: basisDropped } = validateInvariantsExact(
      matrix, computePInvariants(matrix, flatNet, this._initialMarking), flatNet, this._initialMarking,
    );
    // `'auto'` decides from the same fact here as in verify() — whether the basis
    // lost a law to the H1 guard — so the script this reports is the script that
    // would be sent. Deciding it differently would make the parity goldens pin
    // something the pipeline never emits.
    const autoUnion = this._semiflowInvariants === 'auto'
      && basisDropped.some(d => d.reason.includes('Strengthening.lean H1'));
    // Same gate as verify(): the semiflows only when the union reads them.
    const scriptsHasMatch = [...this.net.transitions].some(t => t.matchSpec !== null);
    const unionWanted = this._semiflowInvariants === true || autoUnion;
    let invariants: readonly PInvariant[] = basis;
    if (unionWanted) {
      const semiflows = validateInvariantsExact(
        matrix, computePSemiflows(matrix, flatNet, this._initialMarking), flatNet, this._initialMarking,
      ).valid;
      invariants = strengthenWithSemiflows(basis, semiflows).invariants;
    }
    invariants = canonicalInvariantOrder(invariants);
    // The colour-slot bound is solved bare: no deadline is polled here, so the script
    // carries the `k` verify() would use.
    const attempt = this.colouredAttempt(
      flatNet, invariants, coloured => solveSlotBound(flatNet, this._initialMarking, coloured),
    );
    // The bound query (VER-015) exactly when verify() would send it: enabled, not refused
    // by VER-006, and a property with a linear demand (else null). A coloured plan does not
    // suppress it: verify() sends the bound before the name-coloured query.
    const bound =
      this._linearBound &&
      !this.ignoresEnvironment
        ? encodeLinearBound(flatNet, this._initialMarking, this._property)
        : null;
    // The state-equation query (VER-018) under verify()'s phase guard; `!hasMatch` implies
    // no coloured plan.
    const stateEquation =
      !scriptsHasMatch &&
      this._stateEquationPhase &&
      !this.ignoresEnvironment
        ? encodeStateEquationQuery(
            flatNet, this._initialMarking, this._property, this._sinkPlaces, this._conditionalSinks, [],
          )
        : null;
    if (attempt.encoding != null) {
      return { horn: attempt.encoding.smt2, certificate: null, coloured: true, bound, stateEquation, witness: null };
    }
    const flat = encodeNet(flatNet, this._initialMarking, this._property, invariants, {
      sinkPlaces: this._sinkPlaces,
      produceProofs: this._counterexampleReplay,
      conditionalSinks: this._conditionalSinks,
      stateEquation: this._stateEquation,
    });
    const certificate = vcScript(
      placeholderCertificate(flatNet.places.length + flat.counterCount), flatNet, this._initialMarking,
      this._property, this._sinkPlaces, invariants, this._conditionalSinks, this._stateEquation,
    );
    // The bounded-witness query (VER-025) under verify()'s guard, at the depth it would ask.
    const witness = this.witnessPhaseApplies(scriptsHasMatch)
      ? encodeBoundedRun(
          flatNet, vectorize(this._initialMarking, flatNet), this._property, this._sinkPlaces,
          this._conditionalSinks, this._witnessDepth,
        )
      : null;
    return { horn: flat.smt2, certificate, coloured: false, bound, stateEquation, witness };
  }

  /**
   * Runs the verification pipeline.
   *
   * @throws Error if the net violates CORE-043 — verification rejects the same nets execution rejects.
   */
  async verify(): Promise<SmtVerificationResult> {
    // VER-013: a total budget counts every step, the terminal rewrite included; a cancellation
    // signal rides the same deadline.
    const deadline = this._totalBudgetMs === null && this._signal === null
      ? null
      : Deadline.start(this._totalBudgetMs, this._signal);
    // CORE-043: the caller's net, once, before any rewrite.
    requireOutputProducingActions(this.callerNet);
    this.prepare();
    const start = performance.now();
    const report: string[] = [];
    const run: RunState = { deadline, phase: NET_PREPARATION, route: 'unavailable', attempts: [], stop: null };
    let result: SmtVerificationResult;
    try {
      result = await this.runPipeline(run, start, report);
      result = this.routeBOnUnknown(result, run, start);
    } catch (e) {
      if (!(e instanceof VerificationStopped)) throw e;
      run.stop = stopOf(e, run.phase);
      const reason = run.stop.reason;
      report.push('');
      report.push('=== RESULT ===\n');
      report.push(`UNKNOWN: ${reason}`);
      result = buildResult(
        { type: 'unknown', reason }, report.join('\n'), [], [], [], [],
        performance.now() - start,
        {
          places: placeNames(this.net.places).size,
          transitions: [...this.net.transitions].length,
          invariantsFound: 0,
          structuralResult: `n/a (${e.message})`,
        },
        null,
        run.route,
      );
    }
    // [TIME-013] / [VER-004]: Route B keeps timing, so its assumption line differs.
    const reaping = this.reapingLine();
    const routeBReaping = this.reapingLine(true);
    if (result.route === 'nu-scg' && reaping !== null && routeBReaping !== null && reaping !== routeBReaping) {
      result = { ...result, report: result.report.replace(reaping, routeBReaping) };
    }
    return this.withRestartNote(this.withCounterexampleTiming(closeAttempts(result, run), run, start));
  }

  /**
   * [CONC-002]: a counterexample that starts a transition while an earlier firing of it is in
   * flight is a run of the Rust executor only; the report ends saying so ({@link restartNote}).
   * Read after the timed check, which may have replaced the trace.
   */
  private withRestartNote(result: SmtVerificationResult): SmtVerificationResult {
    if (result.verdict.type !== 'violated') return result;
    const note = restartNote(result.counterexampleTrace, result.counterexampleTransitions);
    if (note === null) return result;
    const sep = result.report.endsWith('\n') ? '' : '\n';
    return { ...result, report: result.report + sep + note };
  }

  /**
   * Starts `phase` of the pipeline: first polls the total budget, so a deadline that passed
   * during the previous phase is reported against that phase ([VER-013]).
   */
  private enter(run: RunState, phase: string, route?: VerificationRoute): void {
    run.deadline?.check();
    run.phase = phase;
    if (route !== undefined) run.route = route;
  }

  /**
   * The body of {@link verify}; throws a {@link VerificationStopped} when the total budget runs
   * out or the run is cancelled.
   */
  private async runPipeline(run: RunState, start: number, report: string[]): Promise<SmtVerificationResult> {
    report.push('=== IC3/PDR SAFETY VERIFICATION ===\n');
    report.push(`Net: ${this.net.name}`);
    const sinkDesc = describeSinks(this._sinkPlaces, this._conditionalSinks);
    const propDesc = sinkDesc === null
      ? propertyDescription(this._property)
      : `${propertyDescription(this._property)} (${sinkDesc})`;
    report.push(`Property: ${propDesc}`);
    if (this._totalBudgetMs !== null) report.push(`Total budget: ${this._totalBudgetMs} ms`);
    report.push(`Timeout: ${(this._timeoutMs / 1000).toFixed(0)}s\n`);
    if (this._arrivals !== null) {
      const { min, max, injected } = this._arrivals;
      // One entry per non-empty source, as closeOpenNet adds them: mandatory, then optional.
      const sources = (p: string, i: number): string[] => [
        ...(min > 0 ? [`env:arrive[${i}]:${p} from env:arrivals[${i}] (exactly ${min})`] : []),
        ...(max > min ? [`env:arrive?[${i}]:${p} from env:optional[${i}] (at most ${max - min})`] : []),
      ];
      report.push(
        injected.length === 0
          ? 'Environment: arrivals(0) — nothing is injected; the environment places are ordinary places (VER-006)'
          : `Environment: arrivals(${min > 0 ? `${min}..${max}` : max}) — net closed before any route: ` +
            injected.flatMap(sources).join(', ') +
            ' (VER-006)',
      );
      report.push('');
    }
    // [TIME-013]: how the verdict reads reaping, on a net that has a reapable transition.
    const reaping = this.reapingLine();
    if (reaping !== null) {
      report.push(reaping);
      report.push('');
    }
    // [VER-004]: the transitions verified in two steps, or the assumption that none need it.
    if (this._inFlightLine !== null) {
      report.push(this._inFlightLine);
      report.push('');
    }
    // [VER-026]: the listed rest transitions and the premise on the host.
    if (this._restTransitions.size > 0) {
      report.push(restNote(this._restTransitions));
      report.push('');
    }
    // CORE-037: read / inhibitor / reset arcs that can never have an effect. Read off the net
    // the caller passed — the terminal rewrite's inhibitors are the verifier's own.
    const marked = new Set(this._initialMarking.placesWithTokens().map(p => p.name));
    const envNames = new Set([...this._environmentPlaces].map(e => e.place.name));
    for (const p of this._arrivals?.places ?? []) envNames.add(p);
    const deadArcs = findDeadArcs(this.callerNet, n => marked.has(n), n => envNames.has(n));
    for (const arc of deadArcs) report.push(`WARNING: ${deadArcMessage(arc)}`);
    if (deadArcs.length > 0) report.push('');

    // NU-010: a declared mint transition that is not in the net is a typo, and a typo'd
    // declaration would silently leave a real mint undeclared. Fail loudly.
    const unknownMint = unknownMintReason(this.net, this._mintTransitions);
    if (unknownMint !== null) {
      this.record(run, NET_PREPARATION, 'unavailable', 'refused', unknownMint);
      report.push('=== RESULT ===\n');
      report.push(`UNKNOWN: ${unknownMint}`);
      return buildResult(
        { type: 'unknown', reason: unknownMint }, report.join('\n'), [], [], [], [],
        performance.now() - start,
        {
          places: placeNames(this.net.places).size,
          transitions: [...this.net.transitions].length,
          invariantsFound: 0,
          structuralResult: 'n/a',
        },
        null,
        'unavailable',
      );
    }

    // Before ANY route. Each of them answers a property naming an absent place
    // vacuously, and each returns before the flat encoder's own refusal could
    // fire, so the guard has to sit above all of them or it guards nothing.
    // VER-013: a call cancelled (or out of budget) before it starts says so, ahead of any refusal.
    run.deadline?.check();
    const absent = unresolvedPropertyPlaceInNet(this.net, this._property);
    if (absent != null) {
      const reason =
        `property names a place that does not resolve in the net ('${absent}'); ` +
        'refusing to certify (the encoding would be vacuously proven)';
      this.record(run, NET_PREPARATION, 'unavailable', 'refused', reason);
      report.push('=== RESULT ===\n');
      report.push(`UNKNOWN: ${reason}`);
      return buildResult(
        { type: 'unknown', reason }, report.join('\n'), [], [], [], [],
        performance.now() - start,
        {
          places: placeNames(this.net.places).size,
          transitions: [...this.net.transitions].length,
          invariantsFound: 0,
          structuralResult: 'n/a (unresolved property place)',
        },
        null,
        'unavailable',
      );
    }

    // VER-001: every later step may read a transition by its name, so no route answers for a net
    // in which two share one. Read off the rewritten net, so a step a closure added counts too.
    const sharedName = sharedNameRefusal(this.net);
    if (sharedName !== null) {
      this.record(run, NET_PREPARATION, 'unavailable', 'refused', sharedName.reason).transition = sharedName.transition;
      report.push('=== RESULT ===\n');
      report.push(`UNKNOWN: ${sharedName.reason}`);
      return buildResult(
        { type: 'unknown', reason: sharedName.reason }, report.join('\n'), [], [], [], [],
        performance.now() - start,
        {
          places: placeNames(this.net.places).size,
          transitions: [...this.net.transitions].length,
          invariantsFound: 0,
          structuralResult: 'n/a (shared transition name)',
        },
        null,
        'unavailable',
      );
    }

    // VER-006 AC3: every route below models a bounded(k) environment place as a source
    // holding at most k, which is the executor only within the premises. Outside them a
    // proven can miss a firing and a violated can report a rest the executor never
    // reaches, so no route answers.
    const outsidePremises = boundedPremiseViolation(
      this.net, this._initialMarking, this._environmentPlaces, this._environmentMode);
    if (outsidePremises != null) {
      this.record(run, NET_PREPARATION, 'unavailable', 'refused', outsidePremises);
      report.push('=== RESULT ===\n');
      report.push(`UNKNOWN: ${outsidePremises}`);
      return buildResult(
        { type: 'unknown', reason: outsidePremises }, report.join('\n'), [], [], [], [],
        performance.now() - start,
        {
          places: placeNames(this.net.places).size,
          transitions: [...this.net.transitions].length,
          invariantsFound: 0,
          structuralResult: 'n/a (bounded(k) premises)',
        },
        null,
        'unavailable',
      );
    }

    // VER-026: what cannot be listed, or stand unlisted beside a listed transition. Read off the
    // caller's net, whatever `assumeNoReaping` says.
    const restRefused = restRefusal(this.callerNet, this._restTransitions);
    if (restRefused !== null) {
      this.record(run, NET_PREPARATION, 'unavailable', 'refused', restRefused.reason).transition = restRefused.transition;
      report.push('=== RESULT ===\n');
      report.push(`UNKNOWN: ${restRefused.reason}`);
      return buildResult(
        { type: 'unknown', reason: restRefused.reason }, report.join('\n'), [], [], [], [],
        performance.now() - start,
        {
          places: placeNames(this.net.places).size,
          transitions: [...this.net.transitions].length,
          invariantsFound: 0,
          structuralResult: 'n/a (rest transitions)',
        },
        null,
        'unavailable',
      );
    }

    // VER-004: every route fires a transition atomically. A net whose in-flight actions
    // matter and that the split cannot express gets no answer from any of them.
    if (this._inFlightRefusal !== null) {
      this.record(run, NET_PREPARATION, 'unavailable', 'refused', this._inFlightRefusal);
      report.push('=== RESULT ===\n');
      report.push(`UNKNOWN: ${this._inFlightRefusal}`);
      return buildResult(
        { type: 'unknown', reason: this._inFlightRefusal }, report.join('\n'), [], [], [], [],
        performance.now() - start,
        {
          places: placeNames(this.net.places).size,
          transitions: [...this.net.transitions].length,
          invariantsFound: 0,
          structuralResult: 'n/a (in-flight actions)',
        },
        null,
        'unavailable',
      );
    }

    // ν-net awareness (NU-040, NU-050). A transition with a match spec joins by
    // name equality; the untimed flat encoder assumes it satisfiable. On a net
    // without a key drain that over-approximates the net, so a reachability-safety
    // `proven` holds (the real net fires strictly fewer joins); quiescence-based
    // properties, which name-blind firing distorts, and a `violated`, which may join
    // two names, are not answered as-is. `applyNuGuard` decides every such verdict.
    const hasMatch = [...this.net.transitions].some(t => t.matchSpec !== null);
    const nuBounded = this._budgetPlaces.size > 0;
    // NU-055: a name-alignment property goes to Route B whatever the shape of the net, ahead of
    // every other routing test (a declared budget place included), and nothing else decides it.
    const nameAlignment = isNameAlignment(this._property);

    // NU-054: BASE reads a join's coloured output as a re-mint whatever it declares, so a relay
    // declaration changes nothing there. Say so, and name the mode that uses it.
    if (hasMatch && this._fragmentMode === 'base') {
      const ignored = relayDeclarations(this.net);
      if (ignored.length > 0) {
        report.push(
          `NOTE: ν relay declarations ignored under BASE fragment mode (NU-054): ${ignored.join(', ')}; ` +
          "select fragmentMode('extended') to analyse the joins as relays.",
        );
        report.push('');
      }
    }

    // NU-010: a transition that writes a coloured place without consuming one and is not
    // declared to mint keeps the net off both ν routes. Name it where a route declines or the ν
    // guard answers unknown.
    // VER-026: a rest transition that writes a coloured place keeps it off too, and is named first.
    this._offNuRoutes = null;
    this._offNuRoutesTransition = null;
    const restWrite = hasMatch || nameAlignment ? this.restColouredWrite() : null;
    if (restWrite !== null) {
      this._offNuRoutes = restWrite.reason;
      this._offNuRoutesTransition = restWrite.transition;
    } else if (hasMatch || nameAlignment) {
      const undeclared = undeclaredMints(
        this.net, this._fragmentMode, this._carrierPlaces, this.declaredMints(), nameAlignment,
      );
      if (undeclared.length > 0) {
        this._offNuRoutes = undeclaredMintsPointer(undeclared);
        this._offNuRoutesTransition = undeclared[0]!;
      }
    }

    // ν-net Route B (NU-050): the name-aware state-class-graph name-partition
    // quotient decides ν-join correlation EXACTLY — including name×time and
    // quiescence — without a budget. It "fills the gaps" the SMT / Route A path
    // cannot answer exactly: quiescence properties on a ν-net, and unbudgeted
    // reachability-safety. Budgeted, untimed reachability-safety in Route A's
    // fragment stays on Route A below (this trigger is false there). If the net is
    // outside the supported fragment, Route B passes and we fall through to the
    // name-blind pipeline, whose verdicts `applyNuGuard` decides (NU-050).
    // A name-alignment property (NU-055) never falls through: Route B alone decides it.
    // The key drains are read once per call: only a name-blind verdict asks for them.
    const nu: NuGuard = {
      hasMatch,
      nuBounded,
      keyDrains: hasMatch ? keyDrains(this.net) : [],
      run,
      start,
    };
    if (nameAlignment || (hasMatch && (!isReachabilitySafety(this._property) || !nuBounded))) {
      const routeB = this.routeB(run, start, report, nameAlignment, nuBounded, this._effectivePriority);
      if (routeB.kind === 'answered') return routeB.result;
      if (routeB.deferred) {
        report.push(
          'ν-net Route B inconclusive (name-partition truncated); deferring to ' +
          'Route A coloured IC3/PDR (NU-053).',
        );
      } else if (this._offNuRoutes !== null) {
        // EXTENDED was requested but Route B built no graph: the net is outside the
        // coloured-consumer fragment (classify declined), or a coloured place starts marked.
        // Surface a short note instead of a silent cliff, then verify via the name-blind
        // pipeline below (NU-051, §5 diagnosability). That pipeline is no over-approximation on
        // a net with a key drain, where the ν guard refuses its `proven` ([NU-050]).
        report.push(`ν-net Route B declined: ${this._offNuRoutes}.`);
      } else if (this._fragmentMode === 'extended') {
        const why = routeB.marked === null
          ? EXTENDED_FRAGMENT_DECLINE
          : `ν-net Route B (EXTENDED) declined: ${markedColouredDecline(routeB.marked)}`;
        report.push(`${why}; ${NAME_BLIND_INSTEAD}`);
      }
    }

    const enumerationRoute =
      !hasMatch &&
      this._environmentPlaces.size === 0 &&
      this._enumerationMaxClasses > 0 &&
      isUntimed(this.net);

    // Linear state-equation bound ahead of the enumeration (VER-015): one query proves in
    // milliseconds what a graph that does not close spends its whole class budget on before
    // the bound below is reached. Not on a net with a drained forward, whose flat net is not
    // the net (VER-001 AC5): the enumeration decides those. A missing solver skips it; the
    // enumeration needs none.
    let earlyFlatNet: FlatNet | null = null;
    let boundTried = false;
    if (
      enumerationRoute &&
      this._linearBound &&
      isReachabilitySafety(this._property) &&
      drainedForward(this.net) === null
    ) {
      this.enter(run, LINEAR_BOUND, 'smt');
      earlyFlatNet = this.flatNet();
      let solver: Z3Solver | null = null;
      try {
        solver = run.deadline === null ? resolveZ3() : { ...resolveZ3(), deadline: run.deadline };
      } catch (e: any) {
        rethrowIfProgrammingError(e);
        const reason = e instanceof Z3Unavailable ? e.message : String(e?.message ?? e);
        report.push(`Linear state-equation bound (VER-015): skipped, z3 unavailable (${reason})`);
        this.record(run, LINEAR_BOUND, 'structural', 'declined', `skipped, z3 unavailable (${reason})`);
      }
      if (solver !== null) {
        boundTried = true;
        report.push('Linear state-equation bound (VER-015), before the state-space enumeration:');
        const from = report.length;
        const proof = await this.linearBoundProof(earlyFlatNet, solver, report);
        if (proof != null) {
          report.push('  P-invariants: not computed (proven before the encoding is built)');
          report.push('  Certificate check: not applicable (structural proof)');
          report.push('');
          report.push('=== RESULT ===\n');
          report.push(`PROVEN (structural): ${propDesc}`);
          report.push('  Linear state-equation bound: y >= 0 with y.C <= 0 gives y.M <= y.M0 on every');
          report.push('  reachable marking, and the violating markings exceed it (VER-015).');
          report.push(`  ${proof}`);
          return this.recordEnd(run, LINEAR_BOUND, buildResult(
            { type: 'proven', method: 'structural', inductiveInvariant: null },
            report.join('\n'), [], [], [], [],
            performance.now() - start,
            {
              places: earlyFlatNet.places.length,
              transitions: earlyFlatNet.transitions.length,
              invariantsFound: 0,
              structuralResult: 'n/a (linear state-equation bound)',
            },
            null,
            'structural',
          ));
        }
        this.recordUnknown(run, LINEAR_BOUND, 'structural', handOverReason(report, from, [LINEAR_BOUND_LABEL]));
        report.push('');
      }
    }

    // Bounded state-space enumeration (VER-017): when the state-class graph closes
    // within the budget it decides the property exactly, with no solver at all —
    // the answer for the narrow, deep state spaces a workflow net produces, where
    // IC3 needs a frame per pipeline stage. Skipped for ν-nets (Route B above is
    // their exact route) and for nets with environment places, whose injection the
    // graph does not model; on truncation the SMT pipeline below runs unchanged.
    if (enumerationRoute) {
      this.enter(run, ENUMERATION, 'enumeration');
      const { enumerated, cacheLine, neverFired } = this.enumerate(run.deadline);
      if (enumerated.kind === 'decided') {
        if (cacheLine !== null) report.push(cacheLine);
        report.push('=== Bounded state-space enumeration (VER-017) ===');
        report.push(`  State classes: ${enumerated.classCount}`);
        if (this.stubbornEnumeration) report.push('  Stubborn-set reduction (VER-024): on');
        report.push('  P-invariants: not computed (no encoding is built on this route)');
        report.push(enumerated.truncated ? prefixNote('state-class graph', this._enumerationMaxClasses) : NOTE_ENUMERATED);
        if (neverFired.length > 0) report.push(restNeverFiredNote(neverFired));
        if (enumerated.transitions.length > 0) {
          report.push(`  Counterexample trace: ${enumerated.trace.length} states, ${enumerated.transitions.length} transitions`);
        }
        return this.recordEnd(run, ENUMERATION, buildResult(
          enumerated.verdict, report.join('\n'), [], [], enumerated.trace, enumerated.transitions,
          performance.now() - start,
          {
            places: placeNames(this.net.places).size,
            transitions: [...this.net.transitions].length,
            invariantsFound: 0,
            structuralResult: 'n/a (state-space enumeration)',
          },
          // The graph path IS a firing sequence, so a violation is ordered and
          // confirmed by construction; there is nothing left to replay.
          enumerated.verdict.type === 'violated' ? true : null,
          'enumeration',
        ));
      }
      if (cacheLine !== null) report.push(cacheLine);
      report.push(
        `Bounded state-space enumeration truncated at ${this._enumerationMaxClasses} classes ` +
        '(VER-017); verifying via the SMT pipeline.',
      );
      const max = this._enumerationMaxClasses;
      this.record(run, ENUMERATION, 'enumeration', 'truncated', `truncated at ${max} classes (VER-017)`).limit =
        { name: 'enumerationMaxClasses', value: max };
    }

    // [IO-014]: a timeout forward of an `all` / `atLeast` input deposits the whole drained
    // batch, a marking-dependent count. Route B and the enumeration above resolve it from the
    // marking each firing drains, exactly as the executor does (`Deposit` kind 'drained'), so
    // they decide such a net. Every route below reads the flat net, whose post vectors are
    // constants — the structural pre-check, the P-invariants, the linear bound, the VER-018 /
    // VER-019 / VER-025 phases, the CHC fixpoint query and Route A — so a verdict from any of
    // them would be about a different net. Refuse here, after the graph routes and before the
    // first linear one: every exit below this point is then covered ([VER-003] AC5).
    // The linear bound ahead of the enumeration skips such a net, so none ran before.
    const drained = drainedForward(this.net);
    if (drained !== null) {
      const reason = drainedForwardReason(drained);
      this.record(run, 'flattening', 'unavailable', 'refused', reason);
      report.push('=== RESULT ===\n');
      report.push(`UNKNOWN: ${reason}`);
      return buildResult(
        { type: 'unknown', reason }, report.join('\n'), [], [], [], [],
        performance.now() - start,
        {
          places: placeNames(this.net.places).size,
          transitions: [...this.net.transitions].length,
          invariantsFound: 0,
          structuralResult: 'n/a (drained forward)',
        },
        null,
        'unavailable',
      );
    }

    // Phase 1: Flatten
    this.enter(run, 'flattening', 'smt');
    report.push('Phase 1: Flattening net...');
    const flatNet = earlyFlatNet ?? this.flatNet();
    report.push(`  Places: ${flatNet.places.length}`);
    report.push(`  Transitions (expanded): ${flatNet.transitions.length}`);
    if (flatNet.environmentBounds.size > 0) {
      report.push(`  Environment bounds: ${flatNet.environmentBounds.size} places`);
    }
    report.push('');

    // Phase 2: Structural pre-check
    report.push('Phase 2: Structural pre-check (siphon/trap)...');
    // The structural check proves only deadlock-freedom, and only when no sink
    // places are declared (it does not account for sinks). It is skipped when
    // environment places are registered: the siphon/trap analysis runs on the
    // closed net and is blind to env injection (VER-006), so the injection-aware
    // SMT encoding decides instead. It is skipped too for any net Commoner's theorem
    // does not govern: see {@link commonerApplies}. The search is exponential, so
    // it runs only when its answer could return PROVEN.
    // Commoner's theorem rules out dead markings only: a net with a reapable transition can also
    // rest where one is still enabled ([VER-002], [TIME-013]), so the encoders, which read that,
    // decide it.
    const structuralCandidate =
      this._property.type === 'deadlock-free' &&
      !hasMatch &&
      !flatNet.transitions.some(t => t.reapable) &&
      commonerApplies(flatNet) &&
      this._sinkPlaces.size === 0 &&
      this._conditionalSinks.length === 0 &&
      this._environmentPlaces.size === 0;
    this.enter(run, STRUCTURAL_PRE_CHECK);
    const structResult = structuralCandidate ? structuralCheck(flatNet, this._initialMarking, run.deadline) : null;
    let structResultStr: string;
    switch (structResult?.type) {
      case undefined:
        structResultStr = 'n/a (not a deadlock-freedom proof candidate)';
        break;
      case 'no-potential-deadlock':
        structResultStr = 'no potential deadlock';
        break;
      case 'potential-deadlock':
        structResultStr = `potential deadlock (siphon: {${[...structResult.siphon].join(',')}})`;
        break;
      case 'inconclusive':
        structResultStr = `inconclusive (${structResult.reason})`;
        break;
    }
    report.push(`  Result: ${structResultStr}\n`);
    if (structuralCandidate && structResult?.type !== 'no-potential-deadlock') {
      this.recordUnknown(run, STRUCTURAL_PRE_CHECK, 'structural', structResultStr);
    }

    if (structuralCandidate && structResult?.type === 'no-potential-deadlock') {
      report.push('=== RESULT ===\n');
      report.push('PROVEN (structural): Deadlock-freedom verified by Commoner\'s theorem.');
      report.push('  All siphons contain initially marked traps.');
      report.push('  Certificate check: not applicable (structural proof)');
      return this.recordEnd(run, STRUCTURAL_PRE_CHECK, buildResult(
        { type: 'proven', method: 'structural', inductiveInvariant: null },
        report.join('\n'), [], [], [], [],
        performance.now() - start,
        { places: flatNet.places.length, transitions: flatNet.transitions.length, invariantsFound: 0, structuralResult: structResultStr },
        null,
        'structural',
      ));
    }

    // Phase 3: P-invariants
    this.enter(run, 'P-invariant computation');
    report.push('Phase 3: Computing P-invariants...');
    const matrix = IncidenceMatrix.from(flatNet);
    // Exact re-check (BigInt) before invariants reach the encoder: the Gaussian
    // elimination runs in f64 `number`, and a numerically wrong invariant conjoined
    // into the CHC transition bodies removes reachable successors — i.e. it could
    // certify a false PROVEN. Drop anything the exact re-verification rejects.
    const { valid: basisInvariants, dropped: droppedInvariants } = validateInvariantsExact(
      matrix,
      computePInvariants(matrix, flatNet, this._initialMarking),
      flatNet,
      this._initialMarking,
    );
    // P-semiflows (non-negative conservation laws), validated the same way (incl. the H1
    // linearity guard) before the union may conjoin them, mirroring the Rust verifier.
    //
    // Computed ONLY when the [VER-007] union will read them. Nothing else does: the
    // colour-slot bound of the name-coloured encoder ([NU-053]) is a linear program over
    // the incidence matrix (`slot-bound-lp`), not a semiflow search. The enumeration is
    // worst-case exponential (the minimal semiflows of `k` independent diamonds in series
    // number 2^k, measured at 2 048 for eleven and 8 189, the backstop, beyond thirteen),
    // so running it for a caller who did not ask for it is a large cost, and on a wide net
    // an uncatchable one: the heap it exhausts aborts the process rather than returning a
    // verdict. Skipping it is invisible to every other phase.
    // `'auto'` (VER-007): compute them exactly when the basis LOST a law to the H1
    // guard, which is the condition the option exists for — a consume-all / reset
    // arc on a busy place drops every basis row whose support touches it, and the
    // semiflows are the minimal laws that avoid it. On a net with a complete basis
    // they add nothing and cost the enumeration, so `'auto'` skips them there. The
    // drops are already known at this point, so this decides in ONE pass rather
    // than running the pipeline twice to read its own report.
    const basisLostALaw = droppedInvariants.some(d => d.reason.includes('Strengthening.lean H1'));
    const unionWanted =
      this._semiflowInvariants === true || (this._semiflowInvariants === 'auto' && basisLostALaw);
    const { valid: semiflows, dropped: droppedSemiflows } = unionWanted
      ? validateInvariantsExact(
          matrix,
          computePSemiflows(matrix, flatNet, this._initialMarking, run.deadline),
          flatNet,
          this._initialMarking,
        )
      : { valid: [] as PInvariant[], dropped: [] as { invariant: PInvariant; reason: string }[] };
    report.push(`  Found: ${basisInvariants.length} P-invariant(s)`);
    // VER-007: the minimal conservation laws, as extra invariants for the encoders.
    // The report line is emitted only when enabled so default reports stay
    // byte-identical (AC2/AC3).
    if (this._semiflowInvariants === 'auto') {
      report.push(basisLostALaw
        ? '  Semiflow union: ON (auto — the basis lost a law to the H1 guard)'
        : '  Semiflow union: off (auto — the basis is complete, so the semiflows would add no ' +
          'constraint the encoding does not already have; they may still differ in FORM)');
    }
    let invariants: readonly PInvariant[] = basisInvariants;
    if (unionWanted) {
      const { invariants: strengthened, added } = strengthenWithSemiflows(basisInvariants, semiflows);
      invariants = strengthened;
      report.push(`  Semiflows encoded as invariants: ${added}`);
    }
    // VER-013: canonical invariant order (support, weights, constant), so the
    // strengthened rule bodies and the certificate candidate read the same in every
    // implementation whatever order the elimination produced them in.
    invariants = canonicalInvariantOrder(invariants);
    const structurallyBounded = isCoveredByInvariants(invariants, flatNet.places.length);
    report.push(`  Structurally bounded: ${structurallyBounded ? 'YES' : 'NO'}`);
    for (const inv of invariants) {
      report.push(`  ${formatInvariant(inv, flatNet)}`);
    }
    // Canonical cross-language wording: "  Dropped <kind>: <desc> - <reason>",
    // ASCII hyphen-minus as the clause separator so the four implementations'
    // reports diff byte-for-byte. The structured {invariant, reason} pairs stay
    // on the result for callers that want more than the rendered line.
    for (const { invariant, reason } of droppedInvariants) {
      report.push(`  Dropped invariant: ${formatInvariant(invariant, flatNet)} - ${reason}`);
    }
    if (droppedInvariants.length > 0) {
      report.push(`  Dropped: ${droppedInvariants.length} invariant(s) failed the exact re-check`);
    }
    for (const { invariant, reason } of droppedSemiflows) {
      report.push(`  Dropped semiflow: ${formatInvariant(invariant, flatNet)} - ${reason}`);
    }
    if (droppedSemiflows.length > 0) {
      report.push(`  Dropped: ${droppedSemiflows.length} semiflow(s) failed the exact re-check`);
    }
    report.push('');

    // A quiescence property on a net that can never come to rest is vacuously
    // true: the verdict would be `proven` whatever the net does. Say so, or the
    // caller reads an empty claim as a guarantee about their workflow.
    if (!isReachabilitySafety(this._property) && quiescenceUnreachable(flatNet, resolveEnvInjection(flatNet))) {
      report.push(QUIESCENCE_VACUITY_NOTE);
    }

    // Phase 4: SMT encode + query via Spacer
    report.push('Phase 4: IC3/PDR verification via Z3 Spacer...');

    // VER-013: one z3 process per query. Resolve the executable before any encoding
    // work so a missing or too-old solver is reported as such.
    const stats: SmtStatistics = {
      places: flatNet.places.length,
      transitions: flatNet.transitions.length,
      invariantsFound: invariants.length,
      structuralResult: structResultStr,
    };
    let solver: Z3Solver;
    try {
      // VER-013 total budget: the transport clamps every run to what remains of it.
      solver = run.deadline === null ? resolveZ3() : { ...resolveZ3(), deadline: run.deadline };
    } catch (e: any) {
      rethrowIfProgrammingError(e);
      const reason = e instanceof Z3Unavailable ? e.message : String(e?.message ?? e);
      report.push(`  Solver: z3 unavailable (${reason})`);
      report.push(`  Status: UNKNOWN (${reason})\n`);
      this.record(run, IC3_QUERY, 'smt', 'declined', `z3 unavailable (${reason})`);
      report.push('=== RESULT ===\n');
      report.push(`UNKNOWN: Could not determine ${propDesc}`);
      report.push(`  Reason: ${reason}`);
      return buildResult({ type: 'unknown', reason }, report.join('\n'), invariants, [], [], [], performance.now() - start, stats, null, 'unavailable');
    }
    report.push(`  Solver: z3 ${formatZ3Version(solver.version)}`);

    if (hasMatch && nuBounded && flatNet.environmentInjection.size > 0) {
      report.push('  ν-encoding: name-blind over-approximation (the name-coloured encoding does not');
      report.push('  model environment injection, VER-006)');
    }
    const colouredArrival = hasMatch && nuBounded ? this.colouredArrivalReason() : null;
    if (colouredArrival !== null) {
      report.push(`  ν-encoding: name-blind over-approximation (${colouredArrival})`);
    }
    if (restWrite !== null && nuBounded) {
      report.push(`  ν-encoding: name-blind over-approximation (${restWrite.reason})`);
    }

    // Linear state-equation bound (VER-015): a reachability-safety property whose
    // violating markings exceed some `y·M <= y·M0` with `y >= 0`, `y·C <= 0` is
    // proven structurally, without the fixpoint search — the ordering arguments
    // IC3 does not invent on pipeline-shaped nets. It runs before the name-coloured
    // encoding too: the flat state equation is name-blind and over-approximates ν
    // semantics on a net without a key drain, so its `proven` passes the ν guard there
    // (which refuses it on a net with one, NU-050), and it closes in milliseconds
    // bounds the coloured IC3 query times out on (slots = 2-4x the budget). Not proven
    // falls through to the coloured query unchanged. Skipped under `ignore` with
    // environment places, where VER-006 refuses every `proven`. Sent once per run: a net
    // that tried it ahead of the enumeration already has its answer in the report.
    if (
      !boundTried &&
      this._linearBound &&
      isReachabilitySafety(this._property) &&
      !this.ignoresEnvironment
    ) {
      this.enter(run, LINEAR_BOUND);
      const from = report.length;
      const proof = await this.linearBoundProof(flatNet, solver, report);
      if (proof != null) {
        report.push('  Certificate check: not applicable (structural proof)');
        report.push('');
        report.push('=== RESULT ===\n');
        report.push(`PROVEN (structural): ${propDesc}`);
        report.push('  Linear state-equation bound: y >= 0 with y.C <= 0 gives y.M <= y.M0 on every');
        report.push('  reachable marking, and the violating markings exceed it (VER-015).');
        report.push(`  ${proof}`);
        return this.guarded(run, LINEAR_BOUND, 'structural', buildResult(
          { type: 'proven', method: 'structural', inductiveInvariant: null },
          report.join('\n'), invariants, [], [], [],
          performance.now() - start,
          stats,
          null,
          'structural',
        ), nu, flatNet, false);
      }
      this.recordUnknown(run, LINEAR_BOUND, 'structural', handOverReason(report, from, [LINEAR_BOUND_LABEL]));
    }

    // State-equation phase (VER-018), then the firing bound (VER-019): flat path only. Not
    // on a ν-net (name-blind here, exact routes elsewhere), and not under `ignore` with
    // environment places (VER-006 refuses every `proven`). Neither returns through
    // `applyNuGuard`, which is the identity when `!hasMatch`.
    if (!hasMatch && !this.ignoresEnvironment) {
      const phase: PhaseContext = { flatNet, solver, report, propDesc, invariants, stats, start };
      if (this._stateEquationPhase) {
        this.enter(run, STATE_EQUATION_PHASE);
        const from = report.length;
        const decided = await this.stateEquationDecision(phase);
        if (decided != null) return this.recordEnd(run, STATE_EQUATION_PHASE, decided);
        this.recordUnknown(run, STATE_EQUATION_PHASE, 'smt', handOverReason(report, from, ['Status', 'Certificate check']));
      }
      if (this._firingBound) {
        this.enter(run, FIRING_BOUND_PHASE);
        const from = report.length;
        const decided = await this.firingBoundDecision(phase);
        if (decided != null) return this.recordEnd(run, FIRING_BOUND_PHASE, decided);
        this.recordUnknown(run, FIRING_BOUND_PHASE, 'smt', handOverReason(report, from, ['Status']));
      }
    }

    // ν-net exact refinement (NU-050 #1, Route A). For a budget-bounded ν-net in
    // the supported fragment, encode names as a finite colour set (k = the colour-slot
    // bound: the floor of a linear program's optimum, re-checked exactly, which bounds the
    // coloured tokens and so the live names) with exact same-colour join matching, instead
    // of the name-blind over-approximation. This rules out spurious counterexamples that
    // would equate two distinct names. Reachability-safety AND quiescence (NU-053)
    // properties are both routed here; a net outside the fragment keeps the flat encoding.
    //
    // Built only after the linear bound, which never needs it: a structural Proven skips
    // the plan and its slot-bound simplex. Nothing above reads the plan.
    // [VER-003]: the colour-slot bound is listed only when it set no `k`.
    let slotDeclined: string | null = null;
    const colouredAttempt = this.colouredAttempt(
      flatNet,
      invariants,
      coloured => {
        // The simplex is a solver-free loop under VER-013: its own step, and a poll before
        // every pivot. A stop already due is charged to the step before; one that comes
        // during the solve is charged to this step.
        this.enter(run, COLOUR_SLOT_BOUND);
        const poll = Deadline.poller(run.deadline, 1);
        return solveSlotBound(flatNet, this._initialMarking, coloured, () => {
          poll();
          return false;
        });
      },
      bound => {
        const line = slotBoundReportLine(bound);
        if (line !== null) {
          if (bound.type !== 'bound') slotDeclined = line.trimStart().replace(/^Colour-slot bound: /, '');
          report.push(line);
        }
      },
    );
    if (slotDeclined !== null) this.record(run, COLOUR_SLOT_BOUND, 'smt', 'declined', slotDeclined);
    const colouredPlan: ColouredPlan | null = colouredAttempt.plan;

    let encoding: SmtEncoding;
    if (colouredPlan != null) {
      report.push(
        `  ν-encoding: name-coloured (colour-slot bound k=${colouredPlan.k}; ` +
          `${colouredPlan.coloured.length} coloured place(s))`,
      );
      const contracts = contractNote(colouredPlan.mints, colouredPlan.relays);
      if (contracts !== '') report.push(contracts.trimEnd());
      const coloured = colouredAttempt.encoding;
      if (coloured == null) {
        // The property names a place that does not resolve in the net (e.g. a
        // typo'd bound/pending place). Emitting the encoding anyway would certify
        // a vacuous PROVEN; refuse and report Unknown so a mis-named place never
        // silently certifies.
        const reason =
          'property names a place that does not resolve in the net; refusing to certify ' +
          '(the encoding would be vacuously proven)';
        this.record(run, IC3_QUERY, 'smt', 'refused', reason).byName = true;
        report.push('  Status: UNKNOWN (unresolved property place)\n');
        report.push('=== RESULT ===\n');
        report.push(`UNKNOWN: ${reason}`);
        return buildResult({ type: 'unknown', reason }, report.join('\n'), invariants, [], [], [], performance.now() - start, stats, null, 'unavailable');
      }
      encoding = coloured;
    } else {
      // A property naming a place outside the net would encode to a vacuous
      // violation predicate (`false` proves anything). Refuse, as the coloured path
      // does, so a mis-named place never silently certifies.
      const unresolved = unresolvedPropertyPlace(flatNet, this._property);
      if (unresolved != null) {
        const reason =
          `property names a place that does not resolve in the net ('${unresolved}'); ` +
          'refusing to certify (the encoding would be vacuously proven)';
        this.record(run, NET_PREPARATION, 'unavailable', 'refused', reason);
        report.push('  Status: UNKNOWN (unresolved property place)\n');
        report.push('=== RESULT ===\n');
        report.push(`UNKNOWN: ${reason}`);
        return buildResult({ type: 'unknown', reason }, report.join('\n'), invariants, [], [], [], performance.now() - start, stats, null, 'unavailable');
      }
      // Bounded witness phase (VER-025): a short run to a violation, injection steps
      // included, before the fixpoint search. Through the ν guard: the run is name-blind,
      // so on a ν-net Route B decides it, or it must fire no matched transition (NU-050).
      if (this.witnessPhaseApplies(hasMatch)) {
        this.enter(run, WITNESS_PHASE);
        const decided = await this.witnessDecision(
          { flatNet, solver, report, propDesc, invariants, stats, start }, run,
        );
        if (decided != null) return this.guarded(run, WITNESS_PHASE, 'smt', decided, nu, flatNet, false);
      }
      // C3: request the refutation proof the replay decoder reads.
      encoding = encodeNet(flatNet, this._initialMarking, this._property, invariants, {
        sinkPlaces: this._sinkPlaces,
        produceProofs: this._counterexampleReplay,
        conditionalSinks: this._conditionalSinks,
        stateEquation: this._stateEquation,
      });
      if (this._stateEquation) {
        report.push(`  State equation: encoded over ${encoding.counterCount} firing counters (VER-016)`);
      }
    }
    if (this._stateEquation && colouredPlan != null) {
      report.push('  State equation: not applied (name-coloured encoding)');
    }
    this.enter(run, IC3_QUERY);
    const queryResult = await runZ3Spacer(
      solver, this._timeoutMs, encoding.smt2, colouredPlan != null ? 'horn-coloured' : 'horn',
    );
    const exact = colouredPlan != null;
    // [VER-003]: the query's entry on a verdict, settled once the checks below have spoken.
    const decidedEntry = (): Attempt => {
      const entry = this.record(run, IC3_QUERY, 'smt', 'decided', HANDED_OVER);
      entry.byName = exact;
      return entry;
    };
    const refuse = (entry: Attempt, reason: string): void => {
      entry.outcome = 'refused';
      entry.reason = reason;
    };

    switch (queryResult.type) {
      case 'proven': {
        const ic3 = decidedEntry();
        // Guard against silent vacuous proofs (VER-006): in `ignore` mode the
        // encoding does not model env injection, so env-gated transitions never
        // fire and ANY safety bound is trivially "proven". Refuse to certify —
        // downgrade to UNKNOWN with actionable guidance.
        if (this.ignoresEnvironment) {
          const reason = IGNORE_MODE_VACUITY_REASON;
          refuse(ic3, reason);
          report.push(`  Status: UNSAT, but vacuous under ignore mode\n`);
          report.push('=== RESULT ===\n');
          report.push(`UNKNOWN: ${reason}`);
          return buildResult({ type: 'unknown', reason }, report.join('\n'), invariants, [], [], [], performance.now() - start, stats);
        }

        report.push('  Status: UNSAT (property holds)');

        // Independent certificate check (flat count encoding only): re-validate
        // the IC3 certificate in a second z3 run against the UNSTRENGTHENED step
        // relation, so neither a Spacer/encoder defect nor a wrong-but-
        // validated-looking invariant strengthening can certify a false PROVEN.
        // The coloured ν-encoding has its own state shape and is out of scope;
        // structural proofs return before this point.
        if (colouredPlan != null) {
          report.push('  Certificate check: not applicable (name-coloured encoding)');
        } else if (!this._certificateCheck) {
          report.push('  Certificate check: not applicable (disabled)');
        } else {
          this.enter(run, 'certificate check');
          const certificate = await checkCertificate(
            queryResult.invariantFormula, flatNet, this._initialMarking,
            this._property, invariants, this._sinkPlaces, solver, this._timeoutMs,
            this._conditionalSinks, this._stateEquation,
          );
          const reason = certificateDowngradeReason(certificate);
          if (reason != null) {
            // The query's verdict is taken back whatever stops the call here ([VER-003]).
            // A check the total budget cut short is the budget's verdict, not the
            // certificate's: the refusal then names the stop, as in Rust and Java.
            const stop = run.deadline?.stopped() ?? null;
            refuse(ic3, stop != null ? stop.reasonDuring(run.phase) : reason);
            if (stop != null) throw stop;
            report.push('  Certificate check: FAILED');
            if (certificate.type !== 'passed' && certificate.invariant != null) {
              report.push('  Uncertified invariant:');
              for (const line of certificate.invariant.split('\n')) report.push(`    ${line}`);
            }
            report.push('');
            report.push('=== RESULT ===\n');
            report.push(`UNKNOWN: ${reason}`);
            return buildResult({ type: 'unknown', reason }, report.join('\n'), invariants, [], [], [], performance.now() - start, stats);
          }
          report.push('  Certificate check: PASSED (init, consecution, safety)');
        }
        report.push('');

        // The inductive invariant is the (define-fun …) block of the model,
        // verbatim (the certificate the check above re-validated).
        const formula = queryResult.invariantFormula;
        const discoveredInvariants: string[] = formula != null ? [formula] : [];

        // Phase 5: Inductive invariant
        if (formula != null) {
          report.push('Phase 5: Inductive invariant (discovered by IC3)');
          report.push('  Spacer synthesized:');
          for (const line of formula.split('\n')) report.push(`    ${line}`);
          report.push('  This formula is INDUCTIVE: preserved by all transitions.');
          report.push('');
        }

        report.push('=== RESULT ===\n');
        report.push(`PROVEN (IC3/PDR): ${propDesc}`);
        report.push('  Z3 Spacer proved no reachable state violates the property.');
        report.push('  NOTE: Verification ignores timing constraints.');
        report.push('  An untimed proof is STRONGER than a timed one (timing only restricts behavior).');

        return this.settled(ic3, this.applyNuGuard(buildResult(
          { type: 'proven', method: 'IC3/PDR', inductiveInvariant: formula },
          report.join('\n'), invariants, discoveredInvariants, [], [],
          performance.now() - start,
          stats,
        ), nu, flatNet, exact, ic3), nu);
      }

      case 'violated': {
        const ic3 = decidedEntry();
        report.push('  Status: SAT (counterexample found)\n');

        const decoded = decode(queryResult.answer, flatNet, encoding.counterCount);
        if (decoded.note != null) report.push(`  Counterexample decoding: ${decoded.note}`);

        // C3/C4: abstract counterexample replay (flat count encoding only — the
        // coloured ν-encoding's state shape is outside the replayer's scope). The
        // decoder collects the ground Reachable states of the refutation proof as
        // an order-free set; the replay recovers a genuine firing order.
        let confirmed: boolean | null = null;
        let trace: readonly MarkingState[] = [...decoded.states];
        let transitions: readonly string[] = [];
        let replayed = false;
        // The initial marking itself violates: the counterexample is the empty firing
        // sequence, whatever the proof text holds. Spacer's refutation for it has no ground
        // Reachable step to decode, and a violation with no trace cannot be replayed by
        // anyone, so it is reported as [] from M0, confirmed by evaluating Bad(M0) — the
        // check the replay would make first — with or without the replay enabled.
        const m0 = vectorize(this._initialMarking, flatNet);
        const initialViolates = colouredPlan == null && satisfiesBad(
          m0, flatNet, this._property, this._sinkPlaces, this._conditionalSinks);
        if (initialViolates) {
          confirmed = true;
          replayed = true;
          trace = [toMarkingState(m0, flatNet)];
          transitions = [];
          report.push('  Counterexample: the initial marking violates the property (empty firing sequence)');
        } else if (colouredPlan == null && this._counterexampleReplay) {
          const assessment = assessCounterexample(
            flatNet, this._initialMarking, decoded.states, this._property, this._sinkPlaces,
            this._conditionalSinks,
          );
          if (assessment.kind === 'confirmed') {
            confirmed = true;
            replayed = true;
            trace = assessment.trace;
            transitions = assessment.firings;
            report.push('  Counterexample replay: CONFIRMED (abstract chain M0 -> bad re-executed)');
          } else if (assessment.kind === 'unconfirmed') {
            // The replay could not run to completion (nothing decoded, or the
            // search hit a budget). Spacer's answer stands on its own — only a
            // completed search that found no chain may withdraw it.
            confirmed = false;
            report.push(`  Counterexample replay: UNCONFIRMED (${assessment.note})`);
            report.push("  The verdict rests on Spacer's answer.");
          } else {
            // The search completed and no abstract chain reaches a violating
            // marking: a spurious counterexample of the untimed+value-blind
            // over-approximation, or a decoder mismatch. Never keep an
            // unreplayable VIOLATED — downgrade, with raw + decoded evidence.
            report.push('  Counterexample replay: FAILED');
            report.push(`  Decoded states (order-free set, ${decoded.states.size}):`);
            for (const m of decoded.states) report.push(`    ${m}`);
            report.push(`  Raw Z3 answer: ${truncate(queryResult.answer, 2000)}`);
            report.push('');
            report.push('=== RESULT ===\n');
            report.push(`UNKNOWN: ${assessment.reason}`);
            refuse(ic3, assessment.reason);
            // The replay APPLIED and refuted the trace, so `false` — not `null`,
            // which is reserved for "the replay did not apply".
            return buildResult(
              { type: 'unknown', reason: assessment.reason },
              report.join('\n'), invariants, [], [], [],
              performance.now() - start,
              stats,
              false,
            );
          }
        }

        report.push('=== RESULT ===\n');
        report.push(`VIOLATED: ${propDesc}`);
        if (trace.length > 0) {
          report.push(`  Counterexample trace (${replayed ? 'replay order, ' : 'proof order, '}${trace.length} states):`);
          for (let i = 0; i < trace.length; i++) report.push(`    ${i}: ${trace[i]}`);
        }
        if (transitions.length > 0) report.push(`  Firing sequence: ${transitions.join(' -> ')}`);
        report.push('\n  WARNING: This counterexample is in UNTIMED semantics.');
        report.push('  It may be spurious if timing constraints prevent this sequence.');

        return this.settled(ic3, this.applyNuGuard(buildResult(
          { type: 'violated' },
          report.join('\n'), invariants, [], trace as MarkingState[], transitions as string[],
          performance.now() - start,
          stats,
          confirmed,
        ), nu, flatNet, exact, ic3), nu);
      }

      case 'unknown': {
        // Recorded first: a stop found below restamps this entry, keeping `byName` ([VER-003]).
        this.recordUnknown(run, IC3_QUERY, 'smt', queryResult.reason).byName = exact;
        // A query the total budget clamped answers unknown for the budget's reason (VER-013).
        run.deadline?.check();
        report.push(`  Status: UNKNOWN (${queryResult.reason})\n`);
        report.push('=== RESULT ===\n');
        report.push(`UNKNOWN: Could not determine ${propDesc}`);
        report.push(`  Reason: ${queryResult.reason}`);
        return buildResult(
          { type: 'unknown', reason: queryResult.reason },
          report.join('\n'), invariants, [], [], [],
          performance.now() - start,
          stats,
        );
      }
    }
  }

  /**
   * Runs the VER-017 enumeration, through the {@link StateSpaceCache} when one is set.
   * `cacheLine` is the report line for a cached graph, a cached truncation or a cache the
   * arrivals closure bypasses, else `null`. `neverFired` names the rest transitions no edge of the
   * graph fires ([VER-026]), empty when the graph did not close.
   */
  private enumerate(
    deadline: Deadline | null,
  ): { enumerated: ScgOutcome; cacheLine: string | null; neverFired: readonly string[] } {
    const rest = this.rest;
    const neverFired = (graph: StateClassGraph, closed: boolean): readonly string[] =>
      rest === null || !closed ? [] : restNeverFired(rest, firedTransitions(graph));
    const cache = this._stateSpaceCache;
    // [VER-017] AC7: the key names the caller's net, and the arrivals closure is a new net with
    // new source places on every call, so it could never hit; the cache is bypassed and the
    // report says so.
    const closedByArrivals = this._arrivals !== null && this._arrivals.injected.length > 0;
    if (cache === null || closedByArrivals) {
      const graph = buildStateSpace(
        this.net, this._initialMarking, this._enumerationMaxClasses, deadline, this.stubbornEnumeration, rest,
      );
      return {
        enumerated: decideOverStateSpace(graph, this._property, this._sinkPlaces, this._conditionalSinks),
        neverFired: neverFired(graph, graph.isComplete()),
        cacheLine: cache === null
          ? null
          : 'Bounded state-space enumeration: state-space cache not used — the net was closed by '
            + 'arrivals(k) (VER-006, VER-017).',
      };
    }
    const lookup = resolveStateSpace(
      cache, this.callerNet, this._inFlightSplit, this.net, this._initialMarking,
      this._enumerationMaxClasses, deadline, this.stubbornEnumeration, rest,
    );
    // The key includes the marking's listing and Place objects, so a reused graph's witness is
    // the one a cold build would return; only the initial MarkingState object is the first
    // caller's, and the caller's own stands in for it. A declined query reads the cached graph as
    // an explored prefix: a violation in it stands, nothing is proven from it.
    const decided = decideOverStateSpace(
      lookup.graph, this._property, this._sinkPlaces, this._conditionalSinks, lookup.kind === 'declined',
    );
    const enumerated = decided.kind === 'decided' && decided.trace.length > 0
      ? { ...decided, trace: [this._initialMarking, ...decided.trace.slice(1)] }
      : decided;
    if (lookup.kind === 'declined') {
      return {
        enumerated: enumerated.kind === 'truncated'
          ? { kind: 'truncated', classCount: this._enumerationMaxClasses }
          : enumerated,
        neverFired: [],
        cacheLine: enumerated.kind === 'truncated'
          ? `Bounded state-space enumeration: cached truncation at ${this._enumerationMaxClasses} classes (VER-017); ` +
            'verifying via the SMT pipeline.'
          : `Bounded state-space enumeration: cached truncation at ${this._enumerationMaxClasses} classes (VER-017); ` +
            `its explored prefix (${lookup.graph.size()} classes) was read.`,
      };
    }
    return {
      enumerated,
      neverFired: neverFired(lookup.graph, lookup.graph.isComplete()),
      cacheLine: lookup.kind === 'reused'
        ? `Bounded state-space enumeration: reused cached state space (${lookup.graph.size()} classes) (VER-017).`
        : null,
    };
  }

  /**
   * Runs the linear state-equation bound query (VER-015) and re-checks its answer in
   * exact integer arithmetic. Returns the bound as the report prints it when one
   * separates the violation, `null` otherwise (no bound, solver inconclusive, or a
   * model that failed the re-check — each named in the report). Never the last word:
   * `null` hands over to the fixpoint query.
   */
  private async linearBoundProof(flatNet: FlatNet, solver: Z3Solver, report: string[]): Promise<string | null> {
    const script = encodeLinearBound(flatNet, this._initialMarking, this._property);
    if (script == null) return null;
    let reply;
    const startedAt = performance.now();
    try {
      reply = await runZ3Text(solver, script, 'bound', this._timeoutMs, []);
    } catch (e: any) {
      rethrowIfProgrammingError(e);
      report.push(`  Linear state-equation bound: inconclusive (${String(e?.message ?? e)})`);
      return null;
    }
    const stdout = reply.stdout.trim();
    switch (classifyFirstLine(stdout)) {
      case 'sat': {
        const y = decodeLinearBound(stdout, flatNet.places.length);
        const bound = y == null ? null : checkLinearBoundExact(flatNet, this._initialMarking, this._property, y);
        if (bound == null) {
          report.push('  Linear state-equation bound: inconclusive (solver model failed the exact re-check)');
          return null;
        }
        const rendered = `${formatLinearBound(flatNet, bound)}; violation needs ${formatLinearDemand(flatNet, this._property, bound)}`;
        report.push(`  Linear state-equation bound: ${rendered}`);
        report.push('  Status: bound excludes every violating marking (re-checked in exact integer arithmetic)');
        return rendered;
      }
      case 'unsat':
        report.push('  Linear state-equation bound: none separates the violation');
        return null;
      case 'unknown':
        report.push(`  Linear state-equation bound: inconclusive (${solverUnknownReason(startedAt, this._timeoutMs)})`);
        return null;
      default:
        report.push(`  Linear state-equation bound: inconclusive (${failureReason(reply, timeoutBudget(this._timeoutMs))})`);
        return null;
    }
  }

  /**
   * Whether environment places are registered but not modelled ([VER-006] `ignore`). A
   * proof over a frozen environment is vacuous, so every route that can return `proven`
   * refuses it. See {@link IGNORE_MODE_VACUITY_REASON}.
   */
  private get ignoresEnvironment(): boolean {
    return this._environmentPlaces.size > 0 && this._environmentMode.type === 'ignore';
  }

  /**
   * Runs the state-equation phase (VER-018). Returns the final result when it decided
   * the property — a `proven` only once the certificate check passed — and `null` when
   * it stepped aside, with the reason in the report.
   */
  private async stateEquationDecision(phase: PhaseContext): Promise<SmtVerificationResult | null> {
    const { flatNet, report } = phase;
    report.push('  State-equation phase (VER-018):');
    const outcome = await runStateEquationPhase(
      flatNet, this._initialMarking, this._property, this._sinkPlaces, this._conditionalSinks,
      phaseSolver(phase.solver),
      { budgetMs: this._timeoutMs },
    );
    for (const r of outcome.refinements) report.push(`    Refinement (${r.origin}): ${formatInequality(flatNet, r)}`);
    report.push(`    Queries: ${outcome.queries}`);
    switch (outcome.kind) {
      case 'inconclusive':
        report.push(`    Status: inconclusive (${outcome.reason})`);
        if (outcome.candidate != null) report.push(`    Unsettled candidate: ${describeCandidate(flatNet, outcome.candidate)}`);
        return null;
      case 'violated':
        report.push("    Status: a run within the candidate's firing counts reaches a violation");
        return witnessResult(phase, outcome.states, outcome.steps);
      case 'proven': {
        report.push('    Status: no marking the equation admits violates the property');
        const certificate = refinementCertificate(flatNet.places.length, flatNet.transitions.length, outcome.refinements);
        if (this._certificateCheck) {
          // No P-invariants, and the step relation that carries the counters: the
          // certificate ranges over places + transitions and must stand on its own.
          const checked = await checkCertificate(
            certificate, flatNet, this._initialMarking, this._property, [], this._sinkPlaces, phase.solver,
            this._timeoutMs, this._conditionalSinks, true,
          );
          const reason = certificateDowngradeReason(checked);
          if (reason != null) {
            // Not a verdict: the fixpoint query still runs.
            report.push(`    Certificate check: FAILED (${reason})`);
            return null;
          }
          // Two spaces, as on the fixpoint path: pinned by VER-018 AC1.
          report.push('  Certificate check: PASSED (init, consecution, safety)');
        } else {
          report.push('  Certificate check: not applicable (disabled)');
        }
        report.push('');
        report.push('=== RESULT ===\n');
        report.push(`PROVEN (state equation): ${phase.propDesc}`);
        report.push(
          `  Every reachable marking satisfies the marking equation over ${flatNet.transitions.length} firing ` +
          `counters${outcome.refinements.length > 0 ? ' and the refinements above' : ''}, and none of those ` +
          'markings violates the property (VER-018).',
        );
        report.push('  NOTE: Verification ignores timing constraints.');
        const readable = outcome.refinements.map((r) => formatInequality(flatNet, r));
        return buildResult(
          { type: 'proven', method: 'state-equation', inductiveInvariant: certificate },
          report.join('\n'), phase.invariants, readable, [], [], performance.now() - phase.start, phase.stats,
        );
      }
    }
  }

  /**
   * Runs the firing-bound phase (VER-019). Returns the final result when it decided the
   * property and `null` when it stepped aside, with the reason in the report.
   */
  private async firingBoundDecision(phase: PhaseContext): Promise<SmtVerificationResult | null> {
    const { flatNet, report } = phase;
    report.push('  Firing bound (VER-019):');
    // Half the timeout: a short counterexample is found in seconds, a proof to a deep bound
    // can outlast any budget, and the fixpoint query after this still gets its full one.
    const outcome = await runFiringBoundPhase(
      flatNet, this._initialMarking, this._property, this._sinkPlaces, this._conditionalSinks,
      phaseSolver(phase.solver), { budgetMs: Math.max(1, Math.floor(this._timeoutMs / 2)) },
    );
    const formatDepths = (steps: readonly DepthStep[]): string =>
      steps.map((d) => `${d.depth} ${d.answer === 'sat' ? 'violation' : 'none'}`).join(', ');
    const pushBound = (b: FiringBound): void => {
      report.push(`    Bound: ${b.bound} firings (${formatRanking(flatNet, b)} drops on every firing)`);
    };
    switch (outcome.kind) {
      case 'unbounded':
        report.push(
          outcome.repeatable == null
            ? '    Status: no firing bound (no weights decrease on every firing); not attempted'
            : '    Status: no firing bound — the marking equation lets ' +
              `${outcome.repeatable.map((t) => flatNet.transitions[t]!.name).join(', ')} repeat; not attempted`,
        );
        return null;
      case 'inconclusive':
        if (outcome.bound != null) pushBound(outcome.bound);
        if (outcome.depths.length > 0) report.push(`    Depths: ${formatDepths(outcome.depths)}`);
        report.push(`    Status: inconclusive (${outcome.reason})`);
        return null;
      case 'violated':
        pushBound(outcome.bound);
        report.push(`    Depths: ${formatDepths(outcome.depths)}`);
        report.push('    Status: a bounded run reaches a violation (replayed)');
        return witnessResult(phase, outcome.states, outcome.steps);
      case 'proven':
        pushBound(outcome.bound);
        report.push(`    Depths: ${formatDepths(outcome.depths)}`);
        report.push('    Status: no run of at most the bound reaches a violation, and no run is longer');
        report.push('  Certificate check: not applicable (bounded model check to the firing bound)');
        report.push('');
        report.push('=== RESULT ===\n');
        report.push(`PROVEN (bounded model check): ${phase.propDesc}`);
        report.push(
          `  No run has more than ${outcome.bound.bound} firings, and none of at most that many reaches a ` +
          'violation (VER-019).',
        );
        report.push('  NOTE: Verification ignores timing constraints.');
        return buildResult(
          { type: 'proven', method: 'bounded-model-check', inductiveInvariant: null },
          report.join('\n'), phase.invariants, [], [], [], performance.now() - phase.start, phase.stats,
        );
    }
  }

  /**
   * Whether the bounded witness phase (VER-025) runs on the flat path: enabled, and not on a
   * ν-net whose verdict the ν guard turns into `unknown` (a quiescence property, or no budget
   * place declared), where it would be pure cost. Shared by {@link verify} and
   * {@link encodeScripts}.
   */
  private witnessPhaseApplies(hasMatch: boolean): boolean {
    return this._witnessDepth > 0
      && !(hasMatch && (!isReachabilitySafety(this._property) || this._budgetPlaces.size === 0));
  }

  /**
   * Runs the bounded witness phase (VER-025). Returns the confirmed `violated` result when a
   * run replayed, and `null` when the phase stepped aside, with the reason in the report.
   * Never a `proven`.
   *
   * A stop of the run's deadline during the phase (VER-013: the total budget, or a
   * cancellation) is thrown, as from any other step, after the header got its one status line:
   * `Status: inconclusive (<the stop's reason>)`. It comes from the trim, which polls the
   * deadline before each candidate, or from a query the deadline cut short.
   */
  private async witnessDecision(phase: PhaseContext, run: RunState): Promise<SmtVerificationResult | null> {
    const { flatNet, report } = phase;
    const depth = this._witnessDepth;
    report.push('  Bounded witness phase (VER-025):');
    let outcome: WitnessOutcome;
    try {
      // An eighth of the timeout: a short run is found in milliseconds, and the fixpoint query
      // after this still gets its full one (under a total budget, what remains).
      outcome = await runWitnessPhase(
        flatNet, this._initialMarking, this._property, this._sinkPlaces, this._conditionalSinks,
        phaseSolver(phase.solver),
        { depth, budgetMs: Math.max(1, Math.floor(this._timeoutMs / 8)), poll: Deadline.poller(run.deadline, 1) },
      );
      // A query the deadline cut short is the stop's verdict, not the transport's failure.
      if (outcome.kind === 'inconclusive') run.deadline?.check();
    } catch (e) {
      if (e instanceof VerificationStopped) report.push(`    Status: inconclusive (${e.reasonDuring(run.phase)})`);
      throw e;
    }
    switch (outcome.kind) {
      case 'inconclusive':
        report.push(`    Status: inconclusive (${outcome.reason})`);
        this.recordUnknown(run, WITNESS_PHASE, 'smt', `inconclusive (${outcome.reason})`);
        return null;
      case 'none': {
        const reason = `no run of at most ${depth} steps reaches a violation (not a proof)`;
        report.push(`    Status: ${reason}`);
        this.recordUnknown(run, WITNESS_PHASE, 'smt', reason).limit = { name: 'witnessDepth', value: depth };
        return null;
      }
      case 'violated':
        report.push(`    Status: a run of ${outcome.steps.length} steps reaches a violation (replayed; depth ${depth})`);
        return witnessResult(phase, outcome.states, outcome.steps);
    }
  }

  /**
   * Sets {@link SmtVerificationResult.counterexampleTiming} on a `violated` result ([VER-003]),
   * running the opt-in timed check of [VER-023] where it applies. Never changes a verdict.
   */
  private withCounterexampleTiming(result: SmtVerificationResult, run: RunState, start: number): SmtVerificationResult {
    if (result.verdict.type !== 'violated') return result;
    const timing = (t: CounterexampleTiming): SmtVerificationResult => ({ ...result, counterexampleTiming: t });
    if (isUntimed(this.net)) return timing('untimed-net');
    if (result.route === 'nu-scg') return timing('timed-exact');
    // VER-023 "When it runs": the graph models neither injection nor ν-names.
    if (
      !this._timedCounterexampleCheck ||
      this._environmentPlaces.size > 0 ||
      [...this.net.transitions].some(t => t.matchSpec !== null)
    ) {
      return timing('untimed-abstraction');
    }

    const lines = ['', '=== Timed counterexample check (VER-023) ==='];
    let outcome: ScgOutcome | null = null;
    let stopped = run.deadline?.stopped() ?? null;
    if (stopped === null) {
      try {
        const graph = StateClassGraph.build(
          this.net, this._initialMarking, this._enumerationMaxClasses, undefined, undefined,
          { deadline: run.deadline, rest: this.rest },
        );
        // [TIME-013]: a class also rests where every enabled transition is reapable. The graph
        // fires every transition on time, so it does not hold the runs a late executor takes
        // after a reap: `spurious-under-timing` means no on-time run reaches a violating rest.
        outcome = decideOverStateSpace(
          graph, this._property, this._sinkPlaces, this._conditionalSinks, false, this.reapableSet,
        );
      } catch (e) {
        if (!(e instanceof VerificationStopped)) throw e;
        stopped = e;
      }
    }
    const finish = (t: CounterexampleTiming, extra: Partial<SmtVerificationResult> = {}): SmtVerificationResult => ({
      ...result,
      ...extra,
      counterexampleTiming: t,
      report: `${result.report}\n${lines.join('\n')}`,
      elapsedMs: performance.now() - start,
    });
    if (outcome === null) {
      lines.push(
        stopped instanceof VerificationCancelled
          ? '  UNDECIDED: verification was cancelled before the timed state-class graph closed.'
          : `  UNDECIDED: the total verification budget of ${this._totalBudgetMs} ms ran out before the ` +
            'timed state-class graph closed.',
      );
      return finish('timed-undecided');
    }
    if (outcome.kind === 'truncated') {
      lines.push(
        `  UNDECIDED: the timed state-class graph exceeded ${this._enumerationMaxClasses} classes ` +
        '(enumerationMaxClasses).',
      );
      return finish('timed-undecided');
    }
    lines.push(`  Timed state classes: ${outcome.classCount}`);
    if (outcome.verdict.type === 'violated') {
      lines.push(
        outcome.truncated
          ? `  CONFIRMED: the timed state-class graph, truncated at ${this._enumerationMaxClasses} classes ` +
            '(enumerationMaxClasses), reaches a violating class in its explored prefix.'
          : '  CONFIRMED: the timed state-class graph reaches a violating class.',
      );
      lines.push(
        '  The counterexample trace and firing sequence of this result are REPLACED by the shortest ' +
        'timed-graph path:',
      );
      lines.push(`  Counterexample trace (timed, ${outcome.trace.length} states):`);
      for (let i = 0; i < outcome.trace.length; i++) lines.push(`    ${i}: ${outcome.trace[i]}`);
      if (outcome.transitions.length > 0) lines.push(`  Firing sequence: ${outcome.transitions.join(' -> ')}`);
      // The graph path is an ordered firing sequence: confirmed, as on the enumeration route.
      return finish('timed-confirmed', {
        counterexampleTrace: outcome.trace,
        counterexampleTransitions: outcome.transitions,
        counterexampleConfirmed: true,
      });
    }
    lines.push(
      `  SPURIOUS UNDER TIMING: the timed state-class graph closed with ${outcome.classCount} classes ` +
      'and none of them violates the property, so it holds under the net\'s timing — a timed claim only.',
    );
    lines.push(
      '  The verdict stays VIOLATED: the untimed semantics is the contract (VER-004). The untimed ' +
      'counterexample above is kept.',
    );
    // What the timed claim assumes: the graph fires every transition by its latest bound and a
    // firing takes no time ([TIME-006], [TIME-013]).
    lines.push(
      '  The timed claim assumes an on-time executor with atomic firings: no transition is reaped ' +
      'or fires after its latest bound, and an action takes no time. A late executor or a long ' +
      'action can still reach the untimed counterexample.',
    );
    return finish('spurious-under-timing');
  }

  /**
   * Route B ([NU-050]): the name-aware state-class graph. {@link runPipeline} runs it ahead of
   * the linear routes, and {@link nameBlindViolated} runs it to decide a name-blind `violated`
   * where it did not run there (s22). `answered` carries the result to return: a verdict, a
   * truncation, or a refusal no later route would decide better. `passed` says why Route B gave
   * no answer, and `deferred` that a truncated quiescence property goes on to Route A (NU-053).
   * The graph reads `priority`.
   */
  private routeB(
    run: RunState, start: number, report: string[], nameAlignment: boolean, nuBounded: boolean,
    priority: PrioritySemantics,
  ): RouteBAttempt {
    this.enter(run, ROUTE_B_PHASE, 'nu-scg');
    // Every Route B result, a verdict or a refusal, reports the same statistics.
    const routeBResult = (
      verdict: Verdict, trace: readonly MarkingState[] = [], transitions: readonly string[] = [],
    ): RouteBAttempt => ({
      kind: 'answered',
      result: buildResult(
        verdict, report.join('\n'), [], [], trace, transitions, performance.now() - start,
        {
          places: placeNames(this.net.places).size,
          transitions: [...this.net.transitions].length,
          invariantsFound: 0,
          structuralResult: 'n/a (ν name-partition SCG)',
        },
        null,
        'nu-scg',
      ),
    });
    let quiescenceVacuous = false;
    if (!isReachabilitySafety(this._property)) {
      const flat = this.flatNet();
      quiescenceVacuous = quiescenceUnreachable(flat, resolveEnvInjection(flat));
    }
    // VER-006: Route B sees an environment place only as an inexhaustible input.
    // A verdict that reads its count or names would be vacuous, so refuse here and
    // never defer to Route A, which declines under injection too and would lose the reason.
    const mints = this.declaredMints();
    const restWrite = this.restColouredWrite();
    const fragment = restWrite !== null
      ? null
      : classify(this.net, this._fragmentMode, this._carrierPlaces, mints, nameAlignment);
    // The injection refusals apply only where Route B would build the graph: inside the
    // fragment, and with the coloured places empty, since otherwise the pipeline below decides
    // the property. A name-alignment property (NU-055) skips the second test: nothing below
    // decides it, and its refusal order puts the arrival and environment refusals before a
    // marked coloured place.
    const routeBBuilds = (f: NameFragment | null): f is NameFragment =>
      f !== null
      && (nameAlignment || !this._initialMarking.placesWithTokens().some(p => f.isColoured(p.name)));
    // An arrival into a coloured place declines whether or not the mints are declared.
    const anyFragment = classify(
      this.net, this._fragmentMode, this._carrierPlaces, everyTransition(this.net), nameAlignment,
    );
    const arrivalReason = routeBBuilds(anyFragment) ? this.colouredArrivalReason() : null;
    // [NU-052]: the shared-input refusal reads whether conflict priority is in effect, not the
    // selected mode; on a net with a reapable transition Route B turns the pruning off itself.
    const envReason = arrivalReason ?? (
      routeBBuilds(fragment)
        ? routeBEnvObservation(
            this.net, fragment, this._property, this._sinkPlaces, this._conditionalSinks,
            this._environmentPlaces, this._environmentMode, this.routeBPriority(),
            quiescenceVacuous,
          ) ?? restEnvironmentTest(this.net, this._restTransitions, this._environmentPlaces, this._environmentMode)
        : null);
    if (envReason !== null) {
      this.recordRouteBDecline(run, envReason, null);
      report.push('=== ν-net Route B: name-aware state-class graph (NU-050) ===');
      report.push(`  Declined under environment injection: ${envReason}`);
      return routeBResult({ type: 'unknown', reason: envReason });
    }
    const ran = restWrite !== null ? null : routeBRun(
      this.net, this._initialMarking, this._property, this._sinkPlaces,
      this._environmentPlaces, this._environmentMode, this._nuMaxClasses,
      this._fragmentMode, this._carrierPlaces, mints, priority,
      this._conditionalSinks, run.deadline, this.reapableSet, this.lateSet,
      // [NU-050]: the truncation reason advises a budget place only when none is declared.
      nuBounded, this.rest,
    );
    const outcome = ran?.outcome ?? null;
    // Route B truncating to unknown on a bounded quiescence ν-net is not the
    // final word: defer to the scalable Route A coloured IC3/PDR encoder
    // (NU-053) below instead of returning unknown here.
    if (
      !nameAlignment &&
      outcome !== null &&
      outcome.verdict.type === 'unknown' &&
      !isReachabilitySafety(this._property) &&
      nuBounded
    ) {
      this.recordRouteB(run, outcome.verdict, ran!.end, outcome.transitions.length);
      return { kind: 'passed', why: outcome.verdict.reason, deferred: true, marked: null };
    }
    if (outcome !== null) {
      report.push('=== ν-net Route B: name-aware state-class graph (NU-050) ===');
      report.push(`  Name-partition state classes: ${outcome.classCount}`);
      report.push(outcome.note);
      // NU-055: the reason of a Route B unknown, a refusal (an uncoloured or marked coloured
      // place) or a truncation, since no other route follows to state it.
      if (nameAlignment && outcome.verdict.type === 'unknown') report.push(`  UNKNOWN: ${outcome.verdict.reason}`);
      // NU-010, NU-051: the actions whose writes the verdict trusts.
      const contracts = fragment === null ? '' : contractNote(fragment.mints, fragment.relays);
      if (contracts !== '') report.push(contracts.trimEnd());
      if (outcome.transitions.length > 0) {
        report.push(`  Counterexample trace: ${outcome.trace.length} states, ${outcome.transitions.length} transitions`);
      }
      // VER-006 binds every route that can return `proven`, not only the SMT
      // encoding. Under `ignore` the name-partition graph treats an environment
      // place as an ordinary empty one, so a bound that holds only because
      // injection never happens is exactly the vacuous proof the guard exists to
      // refuse, and Route B returns here without passing the guard on the solver
      // path below.
      let routeBVerdict = outcome.verdict;
      if (
        routeBVerdict.type === 'proven' && this.ignoresEnvironment
      ) {
        report.push(`  Downgraded to UNKNOWN: ${IGNORE_MODE_VACUITY_REASON}`);
        routeBVerdict = { type: 'unknown', reason: IGNORE_MODE_VACUITY_REASON };
      } else if (quiescenceVacuous) {
        report.push(QUIESCENCE_VACUITY_NOTE); // VER-006 AC6, as on the solver path
      }
      this.recordRouteB(run, routeBVerdict, ran!.end, outcome.transitions.length);
      return routeBResult(routeBVerdict, outcome.trace, outcome.transitions);
    }
    // NU-055: outside the fragment no other route decides a name-alignment property.
    if (isNameAlignment(this._property)) {
      const reason = nameAlignmentDecline(this._property, this._fragmentMode, this._offNuRoutes);
      this.recordRouteBDecline(run, reason, this._offNuRoutesTransition);
      report.push('=== ν-net Route B: name-aware state-class graph (NU-050) ===');
      report.push(`  Declined: ${reason}`);
      return routeBResult({ type: 'unknown', reason });
    }
    // Route B builds no graph outside its fragment, nor on a net whose coloured place starts
    // marked; the two are told apart for the reason.
    const marked = this.markedColoured(fragment);
    const why = marked === null
      ? fragmentDecline(this._fragmentMode, this._offNuRoutes)
      : markedColouredDecline(marked);
    this.recordRouteBDecline(run, why, marked === null ? this._offNuRoutesTransition : null);
    return { kind: 'passed', why, deferred: false, marked };
  }

  /**
   * The first coloured place of `fragment`, in its colour order, that the initial marking marks;
   * `null` when there is none or `fragment` is `null`.
   */
  private markedColoured(fragment: NameFragment | null): string | null {
    if (fragment === null) return null;
    const marked = new Set(this._initialMarking.placesWithTokens().map(p => p.name));
    return fragment.colouredOrder.find(p => marked.has(p)) ?? null;
  }

  /** Records a phase that ran ([VER-003]) and returns its entry, for the optional fields. */
  private record(
    run: RunState, phase: string, route: VerificationRoute, outcome: AttemptOutcome, reason: string,
  ): Attempt {
    const entry = newAttempt(phase, route, outcome, reason);
    run.attempts.push(entry);
    return entry;
  }

  /**
   * Records a phase that ran to its end without a verdict, with the per-query timeout as its limit
   * when that is what stopped its solver ([VER-013] s6).
   */
  private recordUnknown(run: RunState, phase: string, route: VerificationRoute, reason: string): Attempt {
    const entry = this.record(run, phase, route, 'unknown', reason);
    if (isTimeout(reason)) entry.limit = { name: 'timeoutMs', value: this._timeoutMs };
    return entry;
  }

  /** Records the phase whose `result` ends the call: `decided` on the result's route. */
  private recordEnd(run: RunState, phase: string, result: SmtVerificationResult): SmtVerificationResult {
    if (result.verdict.type === 'unknown') {
      this.record(run, phase, result.route, 'unknown', result.verdict.reason);
    } else {
      this.record(run, phase, result.route, 'decided', decidedReason(result.verdict, result.counterexampleTransitions.length));
    }
    return result;
  }

  /**
   * A phase's verdict through the ν guard ({@link applyNuGuard}): records the phase `decided`
   * before the guard runs, so a name-blind `violated` it hands to Route B is listed ahead of
   * Route B ([VER-003]), then settles the entry on the answer, unless Route B's result replaced
   * the phase's.
   */
  private guarded(
    run: RunState, phase: string, route: VerificationRoute, result: SmtVerificationResult, nu: NuGuard,
    flatNet: FlatNet, exact: boolean,
  ): SmtVerificationResult {
    const entry = this.record(run, phase, route, 'decided', decidedReason(result.verdict, result.counterexampleTransitions.length));
    entry.byName = exact;
    return this.settled(entry, this.applyNuGuard(result, nu, flatNet, exact, entry), nu);
  }

  /**
   * Settles `entry` once the verdict of `result` is final ([VER-003]): `decided` with the verdict's
   * reason, or `refused` when a check after the phase took its verdict back, naming the key drain
   * ([NU-050] s21) or the first undeclared mint ([NU-010]) the refusal names. A result Route B
   * decided leaves the entry as {@link nameBlindViolated} set it.
   */
  private settled(entry: Attempt, result: SmtVerificationResult, nu: NuGuard): SmtVerificationResult {
    if (result.route === 'nu-scg') return result;
    if (result.verdict.type !== 'unknown') {
      entry.outcome = 'decided';
      entry.reason = decidedReason(result.verdict, result.counterexampleTransitions.length);
      entry.limit = null;
      entry.transition = null;
      entry.place = null;
      return result;
    }
    if (entry.outcome !== 'decided') return result;
    const reason = result.verdict.reason;
    entry.outcome = 'refused';
    entry.reason = reason;
    const drain = nu.keyDrains[0];
    if (drain !== undefined && reason === keyDrainReason(nu.keyDrains)) {
      entry.transition = drain.transition;
      entry.place = drain.place;
    } else if (this._offNuRoutes !== null && reason.endsWith(this._offNuRoutes)) {
      entry.transition = this._offNuRoutesTransition;
    }
    return result;
  }

  /**
   * Records a Route B run that built its graph ([VER-003]): `decided`, or why not, with the class
   * bound and the first place the truncation reason names ([NU-050]). A graph that decided but
   * whose `proven` the [VER-006] `ignore` refusal took back is `refused`.
   */
  private recordRouteB(run: RunState, verdict: Verdict, end: RouteBEnd, firings: number): void {
    const outcome: AttemptOutcome = verdict.type !== 'unknown'
      ? 'decided'
      : end.kind === 'decided' ? 'refused' : end.kind === 'truncated' ? 'truncated' : 'declined';
    const entry = this.record(run, ROUTE_B_PHASE, 'nu-scg', outcome, decidedReason(verdict, firings));
    entry.byName = true;
    if (outcome === 'truncated' && end.kind === 'truncated') {
      entry.limit = { name: MAX_CLASSES_OPTION, value: this._nuMaxClasses };
      entry.place = end.topPlace;
    } else if (outcome === 'declined' && end.kind === 'declined') {
      entry.place = end.place;
    }
  }

  /** Records a Route B run that declined before building its graph ([VER-003]). */
  private recordRouteBDecline(run: RunState, reason: string, transition: string | null): void {
    const entry = this.record(run, ROUTE_B_PHASE, 'nu-scg', 'declined', reason);
    entry.byName = true;
    entry.transition = transition;
  }

  /**
   * A stop caught around a Route B run ([VER-013]): kept on `run`, and when the graph build was
   * under way, Route B's entry is the stopped one ([VER-003]). Returns the stop's reason.
   */
  private routeBStopped(run: RunState, e: VerificationStopped): string {
    const stop = stopOf(e, run.phase);
    run.stop = stop;
    if (stop.phase === ROUTE_B_PHASE) {
      const entry = this.record(run, ROUTE_B_PHASE, 'nu-scg', 'stopped', stop.reason);
      entry.limit = stop.limit;
      entry.byName = true;
    }
    return stop.reason;
  }

  /**
   * [NU-050] s27, s28: an `unknown` the pipeline would answer for a reachability-safety property
   * of a net with match transitions, a declared budget place and no key drain goes to Route B,
   * when Route B has not run in the call (its up-front slot, or {@link nameBlindViolated}), no
   * refusal came before every route and the call is not stopped ([VER-013]). Route B's `proven`
   * (unless `ignore` refuses it, [VER-006]) or `violated` is the answer; otherwise the `unknown`
   * stays, its reason extended by why Route B did not decide, and so does its route. A stop found
   * as Route B starts is the stop's `unknown`.
   */
  private routeBOnUnknown(result: SmtVerificationResult, run: RunState, start: number): SmtVerificationResult {
    if (result.verdict.type !== 'unknown') return result;
    const hasMatch = [...this.net.transitions].some(t => t.matchSpec !== null);
    const tried = run.attempts.some(a => a.phase === ROUTE_B_PHASE);
    const refusedUpFront = run.attempts.some(a => a.phase === NET_PREPARATION && a.outcome === 'refused');
    if (
      !hasMatch
      || this._budgetPlaces.size === 0
      || !isReachabilitySafety(this._property)
      || isNameAlignment(this._property)
      || keyDrains(this.net).length > 0
      || tried
      || refusedUpFront
      || run.stop !== null
    ) {
      return result;
    }
    const reason = result.verdict.reason;
    const section: string[] = [];
    let routeB: RouteBAttempt;
    try {
      routeB = this.routeB(run, start, section, false, true, this.routeBPriority());
    } catch (e) {
      if (!(e instanceof VerificationStopped)) throw e;
      const starting = run.phase !== ROUTE_B_PHASE;
      const stop = this.routeBStopped(run, e);
      if (starting) {
        return {
          ...result,
          verdict: { type: 'unknown', reason: stop },
          report: `${result.report}\n=== RESULT ===\n\nUNKNOWN: ${stop}`,
        };
      }
      routeB = { kind: 'passed', why: stop, deferred: false, marked: null };
    }
    if (routeB.kind === 'answered' && routeB.result.verdict.type !== 'unknown') {
      const line = 'ν-net: the exact Route B decides the query the pipeline left Unknown (NU-050).';
      return { ...routeB.result, report: `${result.report.trimEnd()}\n${line}\n${routeB.result.report}` };
    }
    const why = routeB.kind === 'passed'
      ? routeB.why
      : routeB.result.verdict.type === 'unknown' ? routeB.result.verdict.reason : '';
    const unknown = `${reason}; Route B did not decide: ${why} (NU-050)`;
    const line = `ν-net: Route B, tried for the query the pipeline left Unknown, did not decide (NU-050): ${why}`;
    return {
      ...result,
      verdict: { type: 'unknown', reason: unknown },
      report: `${result.report.trimEnd()}\n${line}\nUNKNOWN: ${unknown}`,
      elapsedMs: performance.now() - start,
    };
  }

  /**
   * The ν guard ([NU-040], [NU-050]) on a verdict of the SMT pipeline. The identity on a net
   * without match transitions and on an `unknown`.
   *
   * - `exact` (Route A's name-coloured encoding): the verdict is kept with the exact-path note.
   *   Name equality is encoded by colouring, so no counterexample equates two names. A net with
   *   a coloured plan has no key drain: the plan refuses a drained coloured place.
   * - A name-blind `proven` of a net with a key drain is `unknown` whatever the property: the
   *   flat net empties a key place the executor drains one name from, so it does not
   *   over-approximate the net.
   * - A name-blind verdict of a quiescence property is `unknown` (the over-fired joins hide
   *   stranded markings), and so is one with no budget place (unbounded fresh names are
   *   undecidable).
   * - Otherwise a `proven` is kept, and a `violated` is decided by {@link nameBlindViolated}.
   */
  private applyNuGuard(
    result: SmtVerificationResult,
    nu: NuGuard,
    flatNet: FlatNet,
    exact: boolean,
    entry: Attempt,
  ): SmtVerificationResult {
    if (!nu.hasMatch || result.verdict.type === 'unknown') return result;
    // Coloured path FIRST (NU-050 #1 / NU-053, Route A): name equality is encoded by
    // name-colouring over the colour-slot bound, so no counterexample equates two distinct
    // names. This holds for reachability-safety AND quiescence (deadlock / joined-or-dead-
    // lettered), so a coloured plan keeps its verdict for quiescence too; the colour-aware
    // deadlock encoding does not over-fire joins. The verdict rests on the mint and relay
    // contracts (NU-010, NU-051).
    if (exact) {
      const note =
        '\nNote: ν-join name equality is encoded by name-colouring over k colour slots, ' +
        'k bounding the live names: a join fires only on one colour, so no counterexample ' +
        'equates two different names (NU-050 #1 / NU-053). The verdict assumes the mint and ' +
        'relay contracts named above.\n';
      return { ...result, report: result.report + note };
    }
    // [NU-050]: a key drain consumes one name's tokens at run time and every token of the place
    // in the flat net, which can therefore miss a marking the net reaches.
    if (result.verdict.type === 'proven' && nu.keyDrains.length > 0) {
      return downgradeToUnknown(result, keyDrainReason(nu.keyDrains));
    }
    // NU-010: an undeclared mint that alone keeps the net off the ν routes is named.
    const withPointer = (reason: string): string =>
      this._offNuRoutes === null ? reason : `${reason}; ${this._offNuRoutes}`;
    if (!isReachabilitySafety(this._property)) {
      return downgradeToUnknown(
        result,
        withPointer(
          'ν-matching transitions present and the property depends on quiescence ' +
            '(deadlock / joined-or-dead-lettered); the name-blind over-approximation cannot ' +
            'decide it soundly — deferred to the exact ν-analysis (NU-050)',
        ),
      );
    }
    if (!nu.nuBounded) {
      return downgradeToUnknown(
        result,
        withPointer(
          'ν-matching transitions present with unbounded fresh names (no budget place declared ' +
            'via budgetPlaces(...)); reachability over unbounded fresh names is undecidable ' +
            '(NU-040) — declare the budget place(s) that gate minting to verify within the ' +
            'bounded fragment',
        ),
      );
    }
    // Bounded reachability-safety, outside the name-coloured fragment, on a net without a key
    // drain: the flat net over-approximates the net, so `proven` is sound.
    if (result.verdict.type === 'proven') return { ...result, report: result.report + NAME_BLIND_PROVEN_NOTE };
    return this.nameBlindViolated(result, nu, flatNet, entry);
  }

  /**
   * [NU-050]: decides a `violated` of the name-blind pipeline on a net with match transitions,
   * which may join two different names. Route B decides it when it can (s22): its result, with
   * the line saying what it made of the counterexample and its section, replaces this one.
   * Otherwise the `violated` stands only when the counterexample fires no matched transition
   * (s23). A counterexample with no confirmed firing sequence counts as one that fires a
   * matched transition. One that fires a rest transition where the counts enable a ν-join does
   * not stand either: the pipeline cannot tell whether the join holds the step back ([VER-026]).
   *
   * Route B has not run before in the call: its trigger in {@link runPipeline} is false for a
   * reachability-safety property with a budget place, the only verdict {@link applyNuGuard}
   * leaves a name-blind `violated` for.
   *
   * The graph reads conflict priority where {@link routeBPriority} allows it ([NU-052]), which a
   * budget place does not change, so the in-flight split prepared its pruners. A total-budget
   * stop or a cancellation in Route B is Route B not deciding, and its reason names the step in
   * force when the stop was detected, as the top-level stop does ([VER-013]).
   */
  private nameBlindViolated(
    result: SmtVerificationResult, nu: NuGuard, flatNet: FlatNet, entry: Attempt,
  ): SmtVerificationResult {
    const fired = firedMatched(result, flatNet);
    const restPastJoin = restFiredPastJoin(result, flatNet);
    const matched = (): string[] => [...this.net.transitions].filter(t => t.matchSpec !== null).map(t => t.name);
    // [VER-003]: the phase's entry comes before Route B's, as the hand-over did.
    entry.outcome = 'refused';
    entry.reason = fired === null
      ? `the name-blind counterexample was not replayed, so it may fire the matched transition(s) ${quoted(matched())}; ` +
        'handed to Route B (NU-050)'
      : restPastJoin !== null
        ? `${restPastJoin.text}; handed to Route B (NU-050)`
      : fired.length === 0
        ? 'the name-blind counterexample fires no matched transition; handed to Route B (NU-050)'
        : `the name-blind counterexample fires the matched transition(s) ${quoted(fired)}; handed to Route B (NU-050)`;
    entry.transition = restPastJoin?.listed ?? fired?.[0] ?? null;
    const section: string[] = [];
    let routeB: RouteBAttempt;
    try {
      routeB = this.routeB(nu.run, nu.start, section, false, nu.nuBounded, this.routeBPriority());
    } catch (e) {
      if (!(e instanceof VerificationStopped)) throw e;
      routeB = { kind: 'passed', why: this.routeBStopped(nu.run, e), deferred: false, marked: null };
    }
    let why: string;
    if (routeB.kind === 'passed') {
      why = routeB.why;
    } else if (routeB.result.verdict.type === 'unknown') {
      // An injection refusal, a truncation, or a `proven` VER-006 refuses under `ignore`.
      why = routeB.result.verdict.reason;
    } else {
      const line = routeB.result.verdict.type === 'violated'
        ? 'ν-net: the exact Route B confirms the name-blind counterexample; its own ' +
          'counterexample replaces it (NU-050).'
        : 'ν-net: the exact Route B refutes the name-blind counterexample (NU-050).';
      // The name-blind RESULT block gives way to Route B's section; its run stays named.
      const cut = result.report.lastIndexOf('=== RESULT ===');
      const prior = (cut < 0 ? result.report : result.report.slice(0, cut)).trimEnd();
      const steps = result.counterexampleTransitions;
      const run = steps.length > 0 ? `\n  Name-blind firing sequence: ${steps.join(' -> ')}` : '';
      return { ...routeB.result, report: `${prior}${run}\n${line}\n${routeB.result.report}` };
    }
    if (fired === null) {
      return downgradeToUnknown(
        result,
        `the name-blind counterexample was not replayed, so it may fire the matched transition(s) ` +
          `${quoted(matched())}, whose name equality the encoding does not check, and Route B did not ` +
          `decide: ${why} (NU-050)`,
      );
    }
    if (restPastJoin !== null) {
      return downgradeToUnknown(result, `${restPastJoin.text}, and Route B did not decide: ${why} (NU-050)`);
    }
    if (fired.length > 0) {
      return downgradeToUnknown(
        result,
        `the name-blind counterexample fires the matched transition(s) ${quoted(fired)}, whose name ` +
          `equality the encoding does not check, and Route B did not decide: ${why} (NU-050)`,
      );
    }
    return { ...result, report: result.report + NAME_BLIND_UNMATCHED_NOTE };
  }
}

/**
 * The per-call state the ν guard reads ({@link SmtVerifier.applyNuGuard}): set once by
 * {@link SmtVerifier.runPipeline} before any route runs.
 */
interface NuGuard {
  readonly hasMatch: boolean;
  /** A budget place is declared (NU-040). */
  readonly nuBounded: boolean;
  /** The key drains of the net ([NU-050]); empty without match transitions. */
  readonly keyDrains: readonly KeyDrain[];
  readonly run: RunState;
  readonly start: number;
}

/**
 * What {@link SmtVerifier.routeB} did: answered with a result, or passed, saying why. A pass
 * that is `deferred` sends a truncated quiescence property on to Route A (NU-053); `marked`
 * names the coloured place marked in the initial marking when that alone kept Route B from
 * building its graph ({@link markedColouredDecline}).
 */
type RouteBAttempt =
  | { readonly kind: 'answered'; readonly result: SmtVerificationResult }
  | { readonly kind: 'passed'; readonly why: string; readonly deferred: boolean; readonly marked: string | null };

/** The note on a kept name-blind `proven` of a net with match transitions and no key drain. */
const NAME_BLIND_PROVEN_NOTE =
  '\nNote: matched (ν-join) transitions are over-approximated (name equality assumed ' +
  "satisfiable) and no match key is drained, so 'Proven' is sound (NU-050).\n";

/** The phase name of Route B in a stop reason ([VER-013]). */
const ROUTE_B_PHASE = 'Route B (ν name-partition graph)';

/** The note on a kept name-blind `violated` whose run fires no matched transition. */
const NAME_BLIND_UNMATCHED_NOTE =
  '\nNote: the counterexample fires no matched (ν-join) transition, so name equality does not ' +
  'bear on it (NU-050).\n';

/**
 * The matched transitions the counterexample of `result` fires, deduplicated in firing order;
 * `null` when it has no confirmed firing sequence ([NU-050] s23). A step is the name of a flat
 * transition of `flatNet`.
 */
function firedMatched(result: SmtVerificationResult, flatNet: FlatNet): string[] | null {
  if (result.counterexampleConfirmed !== true) return null;
  const matched = new Map<string, string>();
  for (const ft of flatNet.transitions) {
    if (ft.source.matchSpec !== null) matched.set(ft.name, ft.source.name);
  }
  const fired: string[] = [];
  for (const step of result.counterexampleTransitions) {
    const name = matched.get(step);
    if (name !== undefined && !fired.includes(name)) fired.push(name);
  }
  return fired;
}

/**
 * The first step of the confirmed counterexample of `result` that fires a rest transition at a
 * marking whose counts enable a ν-join ([VER-026]), as the reason names both; `null` when none
 * does. The name-blind pipeline lets no ν-join block, since counts do not say whether it has an
 * eligible name, so such a step may be one the host does not take.
 */
function restFiredPastJoin(
  result: SmtVerificationResult, flatNet: FlatNet,
): { readonly listed: string; readonly text: string } | null {
  if (flatNet.restRoles === undefined || result.counterexampleConfirmed !== true) return null;
  const rows = flatNet.transitions.map((ft, t) => ({ ft, role: flatNet.restRoles![t]! }));
  const listed = new Map(rows.filter(r => r.role === 'listed').map(r => [r.ft.name, r.ft.source.name]));
  const joins = rows.filter(r => r.role === 'join').map(r => r.ft);
  for (const [i, step] of result.counterexampleTransitions.entries()) {
    const name = listed.get(step);
    if (name === undefined) continue;
    const at = vectorize(result.counterexampleTrace[i]!, flatNet);
    const join = joins.find(ft => enabledA(at, ft));
    if (join === undefined) continue;
    return {
      listed: name,
      text: `the name-blind counterexample fires the rest transition '${name}' at a marking whose counts enable the ` +
        `matched transition '${join.source.name}', which holds it back when the names match (VER-026)`,
    };
  }
  return null;
}

/** `names`, each in single quotes, comma-separated. */
function quoted(names: readonly string[]): string {
  return names.map(n => `'${n}'`).join(', ');
}

/** The per-call state of one {@link SmtVerifier.verify} run. */
interface RunState {
  /** The total budget's deadline ([VER-013]), or `null` when none is set. */
  readonly deadline: Deadline | null;
  /** The step running or about to start — what an exhausted budget is reported against. */
  phase: string;
  /** The route that step belongs to. */
  route: VerificationRoute;
  /**
   * The phases that ran, in the order they started ([VER-003]): what the result's `attempts`
   * lists. Also says whether Route B ran in the call, which its fallbacks read ([NU-050]).
   */
  readonly attempts: Attempt[];
  /** The stop of the total budget or a cancellation ([VER-013]), once one was caught. */
  stop: Stop | null;
}

/** A stop caught during a run ([VER-013]): its reason, the step it is charged to, its limit. */
interface Stop {
  readonly reason: string;
  readonly phase: string;
  readonly limit: AttemptLimit | null;
}

/** A {@link RouteAttempt} while the run still settles it. */
type Attempt = { -readonly [K in keyof RouteAttempt]: RouteAttempt[K] };

/** The stop `e` caught while `run` was in `phase`. */
function stopOf(e: VerificationStopped, phase: string): Stop {
  return {
    reason: e.reasonDuring(phase),
    phase,
    limit: e instanceof TotalBudgetExhausted ? { name: 'totalBudgetMs', value: e.budgetMs } : null,
  };
}

// The steps an attempt names ([VER-003], [VER-013]), the same in every implementation.
const NET_PREPARATION = 'net preparation';
const LINEAR_BOUND = 'linear bound';
const ENUMERATION = 'state-space enumeration';
const STRUCTURAL_PRE_CHECK = 'structural pre-check';
const STATE_EQUATION_PHASE = 'state-equation phase';
const FIRING_BOUND_PHASE = 'firing-bound phase';
const COLOUR_SLOT_BOUND = 'colour-slot bound';
const WITNESS_PHASE = 'witness phase';
const IC3_QUERY = 'IC3/PDR query';

/** The label of the linear bound's report lines ([VER-015]). */
const LINEAR_BOUND_LABEL = 'Linear state-equation bound';

/** The reason of a phase that handed over and wrote no line saying why ([VER-003]). */
const HANDED_OVER = 'handed over without a verdict';

/** A new attempt with no limit, transition or place, not name-exact. */
function newAttempt(phase: string, route: VerificationRoute, outcome: AttemptOutcome, reason: string): Attempt {
  return { phase, route, outcome, reason, limit: null, transition: null, place: null, byName: false };
}

/** The reason of a `decided` attempt ([VER-003]): a `proven`'s method, or the length of a `violated`'s counterexample. */
function decidedReason(verdict: Verdict, firings: number): string {
  switch (verdict.type) {
    case 'proven': return verdict.method;
    case 'violated': return `counterexample of ${firings} firing(s)`;
    case 'unknown': return verdict.reason;
  }
}

/**
 * What a phase that handed over said about it: the text after `<label>: ` on the last line it
 * wrote since `from` that opens with one of `labels`, else {@link HANDED_OVER}.
 */
function handOverReason(report: readonly string[], from: number, labels: readonly string[]): string {
  const lines = report.slice(from).join('\n').split('\n').reverse();
  for (const raw of lines) {
    const line = raw.trimStart();
    for (const label of labels) {
      if (line.startsWith(`${label}: `)) return line.slice(label.length + 2);
    }
  }
  return HANDED_OVER;
}

/**
 * Whether a solver failure is the per-query timeout: an `unknown` at the soft timeout
 * ({@link SOFT_TIMEOUT_REASON}), the `-T` backstop's line or the watchdog's kill ([VER-013] s6).
 */
function isTimeout(reason: string): boolean {
  return reason.includes('z3 hard timeout after') || reason.includes('and was killed')
    || reason.includes(SOFT_TIMEOUT_REASON);
}

/** The route of the step a stop is charged to, for its `stopped` entry ([VER-003]). */
function stepRoute(phase: string): VerificationRoute {
  switch (phase) {
    case NET_PREPARATION: return 'unavailable';
    case ROUTE_B_PHASE: return 'nu-scg';
    case LINEAR_BOUND:
    case STRUCTURAL_PRE_CHECK: return 'structural';
    case ENUMERATION: return 'enumeration';
    default: return 'smt';
  }
}

/**
 * `<phase> <outcome>`, then ` at <limit name>=<limit value>` when the entry has a limit: one item
 * of the list an `unknown` reason ends with ([VER-003]).
 */
function attemptSummary(a: RouteAttempt): string {
  return a.limit === null ? `${a.phase} ${a.outcome}` : `${a.phase} ${a.outcome} at ${a.limit.name}=${a.limit.value}`;
}

/**
 * `result` with the attempts of `run` ([VER-003]), closed for an `unknown`. A stop ([VER-013])
 * marks the step it was charged to `stopped`: the last entry when that is the step, a new one
 * otherwise. A call that was not stopped and ran more than one phase ends its reason with every
 * attempt, ` [attempts: <phase> <outcome>[ at <limit>=<value>]; ...]`, and so does the report's
 * last `UNKNOWN:` line where it repeats the reason.
 */
function closeAttempts(result: SmtVerificationResult, run: RunState): SmtVerificationResult {
  const attempts = run.attempts;
  let { verdict, report } = result;
  if (verdict.type === 'unknown') {
    const stop = run.stop;
    if (stop !== null) {
      const last = attempts[attempts.length - 1];
      if (last !== undefined && last.phase === stop.phase) {
        last.outcome = 'stopped';
        last.reason = stop.reason;
        last.limit = stop.limit;
      } else {
        const entry = newAttempt(stop.phase, stepRoute(stop.phase), 'stopped', stop.reason);
        entry.limit = stop.limit;
        entry.byName = stop.phase === ROUTE_B_PHASE;
        attempts.push(entry);
      }
    } else if (attempts.length >= 2) {
      const suffix = ` [attempts: ${attempts.map(attemptSummary).join('; ')}]`;
      const line = `UNKNOWN: ${verdict.reason}`;
      const at = report.endsWith(line) ? report.length - line.length : report.lastIndexOf(`${line}\n`);
      if (at >= 0) report = report.slice(0, at + line.length) + suffix + report.slice(at + line.length);
      verdict = { type: 'unknown', reason: verdict.reason + suffix };
    }
  }
  return { ...result, verdict, report, attempts: attempts.map(a => ({ ...a })) };
}

/** What the pre-fixpoint phases of VER-018/019/025 read from `verify()`. */
interface PhaseContext {
  readonly flatNet: FlatNet;
  readonly solver: Z3Solver;
  /** The report so far; each phase appends its section. */
  readonly report: string[];
  readonly propDesc: string;
  readonly invariants: readonly PInvariant[];
  readonly stats: SmtStatistics;
  readonly start: number;
}

/**
 * The solver as the phases of VER-018/019/025 ask it: resolves with stdout. Rejects a reply
 * with no verdict line, and one where z3 reported an error other than the `model is not
 * available` that `(get-model)` after `unsat` draws: an errored assert silently drops out
 * of the query.
 */
function phaseSolver(solver: Z3Solver): (script: string, phase: string, timeoutMs: number) => Promise<string> {
  return async (script, phase, timeoutMs) => {
    const reply = await runZ3Text(solver, script, phase, timeoutMs, []);
    const unexpected = [reply.stdout, reply.stderr]
      .flatMap((text) => text.split('\n'))
      .map((line) => errorLine(line))
      .find((line) => line != null && !line.includes('model is not available'));
    if (unexpected != null) throw new Error(`z3 reported an error: ${unexpected}`);
    if (classifyFirstLine(reply.stdout) == null) throw new Error(failureReason(reply, timeoutBudget(timeoutMs)));
    return reply.stdout;
  };
}

/** The confirmed `violated` result for a run a VER-018/019/025 phase found and replayed. */
function witnessResult(
  phase: PhaseContext,
  states: readonly AbstractState[],
  steps: readonly string[],
): SmtVerificationResult {
  const { report } = phase;
  const trace = states.map((s) => toMarkingState(s, phase.flatNet));
  report.push('');
  report.push('=== RESULT ===\n');
  report.push(`VIOLATED: ${phase.propDesc}`);
  report.push(`  Counterexample trace (replay order, ${trace.length} states):`);
  for (let i = 0; i < trace.length; i++) report.push(`    ${i}: ${trace[i]}`);
  if (steps.length > 0) report.push(`  Firing sequence: ${steps.join(' -> ')}`);
  report.push('\n  WARNING: This counterexample is in UNTIMED semantics.');
  report.push('  It may be spurious if timing constraints prevent this sequence.');
  return buildResult(
    { type: 'violated' }, report.join('\n'), phase.invariants, [], trace, [...steps],
    performance.now() - phase.start, phase.stats, true,
  );
}

/**
 * Whether a property is a reachability-safety property — one whose violation is
 * a reachable bad marking. For these the matched-transition over-approximation
 * is sound for `proven` on a net without a key drain. Quiescence-based properties (deadlock,
 * terminates-at-sink, joined-or-dead-lettered) are not: their violation involves
 * the absence of enabled transitions, which the name-blind over-approximation
 * distorts (NU-050).
 */
function isReachabilitySafety(property: SmtProperty): boolean {
  switch (property.type) {
    case 'place-bound':
    case 'branch-place-bound':
    case 'mutual-exclusion':
    case 'unreachable':
    case 'name-aligned':
      return true;
    case 'deadlock-free':
    case 'terminates-at-sink':
    case 'joined-or-dead-lettered':
    case 'quiescent-count':
    case 'quiescent-name-aligned':
      return false;
  }
}

/**
 * Assessment of a decoded counterexample by abstract replay (C4). Pure and free
 * of Z3 types, so the verdict mapping is unit-testable without booting the WASM
 * solver — the mirror of {@link certificateDowngradeReason}.
 */
export type ReplayAssessment =
  /** The decoded states chain into an abstract run reaching the violation. */
  | {
      readonly kind: 'confirmed';
      readonly trace: readonly MarkingState[];
      readonly firings: readonly string[];
    }
  /** The replay could not complete; the VIOLATED verdict stands, unconfirmed. */
  | { readonly kind: 'unconfirmed'; readonly note: string }
  /** No firing chain exists at all; the verdict must not be trusted. */
  | { readonly kind: 'downgraded'; readonly reason: string };

/**
 * Maps a decoded counterexample to its replay assessment. Only a completed
 * search that found no chain (`no-chain`) downgrades: nothing decoded, a
 * truncated search (node/segment budget, `M₀` absent from the decoded set) and
 * a replayer crash all leave the verdict `violated` but unconfirmed, because
 * none of them is evidence that the counterexample is spurious.
 */
export function assessCounterexample(
  flatNet: FlatNet,
  initialMarking: MarkingState,
  decodedStates: ReadonlySet<MarkingState>,
  property: SmtProperty,
  sinkPlaces: ReadonlySet<Place<any>>,
  conditionalSinks: readonly ConditionalSinks[] = [],
): ReplayAssessment {
  if (decodedStates.size === 0) {
    return {
      kind: 'unconfirmed',
      note: 'no counterexample states could be decoded from the Spacer answer, ' +
        'so the abstract replay could not run',
    };
  }

  let outcome: ReplayOutcome;
  try {
    outcome = replayCounterexample(
      flatNet,
      vectorize(initialMarking, flatNet),
      [...decodedStates].map(m => vectorize(m, flatNet)),
      property,
      sinkPlaces,
      {},
      conditionalSinks,
    );
  } catch (e: any) {
    // A replay that ran out of room degrades like a truncated search — it never
    // withdraws a verdict on its own. A replayer *defect* is not that: it would be
    // indistinguishable from an exhausted search and so invisible forever, which
    // is why a TypeError propagates and a RangeError (a deep net overflowing the
    // stack) stays the capacity verdict it really is.
    rethrowIfProgrammingError(e);
    outcome = { kind: 'exhausted', reason: `replay threw: ${e?.message ?? e}`, nodesExplored: 0 };
  }

  switch (outcome.kind) {
    case 'confirmed':
      return {
        kind: 'confirmed',
        trace: outcome.states.map(s => toMarkingState(s, flatNet)),
        firings: outcome.steps.map(stepName),
      };
    case 'exhausted':
      return { kind: 'unconfirmed', note: `abstract replay did not complete: ${outcome.reason}` };
    case 'no-chain':
      return {
        kind: 'downgraded',
        reason: 'counterexample replay found no firing chain to the violation under ' +
          'the abstract semantics, so VIOLATED is withheld',
      };
  }
}

/**
 * Maps a certificate-check outcome to the UNKNOWN downgrade reason, or null
 * when the PROVEN verdict stands. Pure (no Z3 involvement) so the verdict
 * plumbing is unit-testable without booting the WASM solver.
 */
export function certificateDowngradeReason(outcome: CertificateCheckOutcome): string | null {
  switch (outcome.type) {
    case 'passed':
      return null;
    case 'failed':
      return `certificate check failed: ${outcome.vc} was not UNSAT - ${outcome.detail}; ` +
        'the IC3 certificate could not be independently re-validated against the ' +
        'unstrengthened step relation, so PROVEN is withheld';
    case 'unavailable':
      return `certificate check could not run: ${outcome.reason}; ` +
        'PROVEN is withheld without an independently validated certificate';
  }
}

/** The scripts {@link SmtVerifier.encodeScripts} reports. */
export interface EncodedScripts {
  /** The HORN query, flat or name-coloured. */
  readonly horn: string;
  /** The certificate-check script around {@link placeholderCertificate}; `null` for the name-coloured encoding. */
  readonly certificate: string | null;
  /** Whether `horn` is the name-coloured encoding. */
  readonly coloured: boolean;
  /**
   * The linear state-equation bound query (VER-015), or `null` for a property with
   * no linear demand (the quiescence properties).
   */
  readonly bound: string | null;
  /**
   * The first query of the state-equation phase (VER-018), before any refinement, or
   * `null` where the phase does not run (the name-coloured encoding, a ν-net, `ignore`
   * with environment places, or the phase disabled).
   */
  readonly stateEquation: string | null;
  /**
   * The bounded-run query of the witness phase (VER-025) at the configured
   * {@link SmtVerifier.witnessDepth}, or `null` where the phase does not run (the
   * name-coloured encoding, depth `0`, or a ν-net whose verdict the ν guard turns into
   * `unknown`).
   */
  readonly witness: string | null;
}

/**
 * `(define-fun Reachable ((x!0 Int) …) Bool true)`: the certificate stand-in the
 * golden certificate scripts are built around (a real certificate is solver output
 * and never part of a golden).
 */
export function placeholderCertificate(placeCount: number): string {
  const params: string[] = [];
  for (let i = 0; i < placeCount; i++) params.push(`(x!${i} Int)`);
  return `(define-fun Reachable (${params.join(' ')}) Bool\n    true)`;
}

function downgradeToUnknown(result: SmtVerificationResult, reason: string): SmtVerificationResult {
  return {
    ...result,
    verdict: { type: 'unknown', reason },
    report: result.report + `\nDowngraded to UNKNOWN: ${reason}\n`,
    discoveredInvariants: [],
    counterexampleTrace: [],
    counterexampleTransitions: [],
    counterexampleConfirmed: null,
    counterexampleTiming: null,
  };
}

/** Truncates long raw solver output for the report. */
function truncate(s: string, max: number): string {
  return s.length <= max ? s : `${s.slice(0, max)}… (${s.length - max} chars truncated)`;
}

/**
 * The name of the first place the property names that the NET does not declare,
 * or `null`. The flat-net twin below answers the same question after flattening;
 * this one can be asked before any route runs, which is where it has to be.
 *
 * A property naming a place the net does not have is not a question about the
 * net: every route answers it vacuously and each in its own way — the flat
 * encoder would emit a `false` violation term that proves anything, the linear
 * bound would drop the conjunct and separate a strictly stronger demand, the
 * enumeration route would find no class marking a place that cannot be marked.
 * All three then report `proven`. Refusing once, before any of them, is the only
 * way the refusal cannot be routed around.
 */
/**
 * `net` with each place `marking` marks but `net` does not declare appended as a place with no
 * arcs, in the marking's listing order after the declared places; `net` itself when there is none.
 * The flattener orders places by name, so the listing order reaches no encoding.
 */
export function withInertMarkedPlaces(net: PetriNet, marking: MarkingState): PetriNet {
  const declared = new Set<string>();
  for (const p of net.places) declared.add(p.name);
  const inert = marking.placesWithTokens().filter(p => !declared.has(p.name));
  if (inert.length === 0) return net;
  return PetriNet.builder(net.name)
    .places(...net.places, ...inert)
    .terminals(...net.terminals)
    .transitions(...net.transitions)
    .build();
}

function unresolvedPropertyPlaceInNet(net: PetriNet, property: SmtProperty): string | null {
  const declared = new Set<string>();
  for (const p of net.places) declared.add(p.name);
  for (const place of propertyPlaces(property)) {
    if (!declared.has(place.name)) return place.name;
  }
  return null;
}

/**
 * Whether Commoner's theorem governs this net, so a siphon/trap answer may be
 * turned into a `proven`.
 *
 * The theorem — every siphon contains an initially marked trap implies
 * deadlock-freedom — is about an **ordinary** net, one where the only reason a
 * transition is disabled is an input place with too few tokens. The siphon and
 * trap fixpoints are computed from the pre/post vectors alone and never read
 * `readPlaces`, `inhibitorPlaces`, `resetPlaces` or `consumeAll`, so on a net
 * carrying any of those the analysis answers a question about a DIFFERENT,
 * strictly more permissive net: dropping a read or inhibitor arc can only add
 * firings, which is the wrong direction for a deadlock proof. An arc weight above
 * one is the same problem — a place holding one token satisfies `m >= 1` but not
 * `exactly(2)`.
 *
 * Each of these was demonstrated to produce a `proven` for a net both executors
 * run to a dead marking: `t1: one(a) read(g) -> g` with `t2: one(g) -> a` from
 * `{a:1}`; `t: exactly(2, a) -> a` from `{a:1}`; `t: one(a) inhibitor(b) -> a`
 * from `{a:1, b:1}`. Refusing the shortcut costs a fixpoint query and sends those
 * nets to a route that models what disables them.
 */
function commonerApplies(flatNet: FlatNet): boolean {
  for (const ft of flatNet.transitions) {
    if (ft.readPlaces.length > 0 || ft.inhibitorPlaces.length > 0 || ft.resetPlaces.length > 0) return false;
    if (ft.consumeAll.some(Boolean)) return false;
    if (ft.preVector.some(w => w > 1)) return false;
  }
  return true;
}

/** The places a property names, whichever kind it is. */
function propertyPlaces(property: SmtProperty): Place<any>[] {
  switch (property.type) {
    case 'deadlock-free': return [];
    case 'terminates-at-sink': return [];
    case 'mutual-exclusion': return [property.p1, property.p2];
    case 'place-bound': return [property.place];
    case 'branch-place-bound': return [property.place];
    case 'unreachable': return [...property.places];
    case 'joined-or-dead-lettered': return [property.pending];
    case 'quiescent-count': return [...property.places, ...property.waivedBy];
    case 'name-aligned': return [...property.places];
    case 'quiescent-name-aligned': return [...property.places];
  }
}

/**
 * Why Route B ([NU-050]) must not answer under modelled injection ([VER-006]), or `null`.
 *
 * The name-partition graph treats an environment place as an inexhaustible input: its count
 * stays frozen and it carries no injected names. Any verdict that reads either is vacuous.
 * Returns the first hit; rules run in a fixed order and scan names in code-point order, so
 * every implementation names the same culprit:
 * 1. an environment place is coloured (a match key or carrier place);
 * 2. an environment place is tested by an inhibitor arc;
 * 3. where conflict priority is in effect ([NU-052]; `prioritySemantics` is `'conflict'` only
 *    then), an environment place is a consumed input of two or more transitions (the pruning
 *    compares against the frozen count);
 * 4. the property observes an environment place. Quiescence properties observe nothing when
 *    `quiescenceVacuous`, since no quiescent marking exists to read.
 */
function routeBEnvObservation(
  net: PetriNet,
  fragment: NameFragment,
  property: SmtProperty,
  sinkPlaces: ReadonlySet<Place<any>>,
  conditionalSinks: readonly ConditionalSinks[],
  environmentPlaces: ReadonlySet<EnvironmentPlace<any>>,
  environmentMode: EnvironmentAnalysisMode,
  prioritySemantics: PrioritySemantics,
  quiescenceVacuous: boolean,
): string | null {
  if (environmentMode.type === 'ignore' || environmentPlaces.size === 0) return null;
  // Only environment places the net declares: an undeclared one has nothing to observe.
  const declared = new Set([...net.places].map(p => p.name));
  const env = [...new Set([...environmentPlaces].map(e => e.place.name))]
    .filter(n => declared.has(n))
    .sort(compareCodePoints);
  const transitions = [...net.transitions].sort((a, b) => compareCodePoints(a.name, b.name));
  const decline = (place: string, why: string): string =>
    `environment place '${place}' ${why}; the name-partition state-class graph (NU-050, Route B) ` +
    'models an environment place only as an inexhaustible input, not its token count or the ' +
    'names injected into it; refusing to certify (VER-006)';

  for (const p of env) {
    if (fragment.isColoured(p)) return decline(p, 'carries ν-names (a match key or carrier place)');
  }
  for (const p of env) {
    const t = transitions.find(t => t.inhibitors.some(i => i.place.name === p));
    if (t !== undefined) return decline(p, `is tested by an inhibitor arc of transition '${t.name}'`);
  }
  if (prioritySemantics === 'conflict') {
    for (const p of env) {
      const consumers = transitions.filter(t => t.inputSpecs.some(s => s.place.name === p)).length;
      if (consumers >= 2) return decline(p, 'is a consumed input shared under conflict priority');
    }
  }
  const sinks = new Set([...sinkPlaces].map(s => s.name));
  let observed: Iterable<string>;
  switch (property.type) {
    case 'deadlock-free':
      observed = quiescenceVacuous
        ? []
        : [...env.filter(p => !sinks.has(p)), ...conditionalSinks.map(c => c.marker.name)];
      break;
    case 'terminates-at-sink':
      observed = quiescenceVacuous ? [] : sinks;
      break;
    case 'joined-or-dead-lettered':
    case 'quiescent-count':
      observed = quiescenceVacuous ? [] : propertyPlaces(property).map(p => p.name);
      break;
    // NU-055: the graph never consumes an environment place, so a net reading input from one has
    // no resting class and its graph would read as vacuously aligned, while the executor rests
    // misaligned between inputs. The vacuity reading of VER-006 AC6 does not apply.
    case 'quiescent-name-aligned':
      if (env.length > 0) {
        return decline(env[0]!, 'is registered and the property reads quiescence (NU-055): the graph never ' +
          'consumes it, so a net that reads input from it has no resting class; model its input with arrivals(k)');
      }
      observed = [];
      break;
    case 'place-bound':
    case 'branch-place-bound':
    case 'mutual-exclusion':
    case 'unreachable':
    case 'name-aligned':
      observed = propertyPlaces(property).map(p => p.name);
      break;
  }
  const observedSet = new Set(observed);
  for (const p of env) {
    if (observedSet.has(p)) return decline(p, 'is read by the property');
  }
  return null;
}

/** The name of the first place the property names that is not in the flat net, or `null`. */
function unresolvedPropertyPlace(flatNet: FlatNet, property: SmtProperty): string | null {
  for (const place of propertyPlaces(property)) {
    if (!flatNet.placeIndex.has(place.name)) return place.name;
  }
  return null;
}

function formatInvariant(inv: PInvariant, flatNet: FlatNet): string {
  const parts: string[] = [];
  for (const idx of inv.support) {
    if (inv.weights[idx] !== 1) {
      parts.push(`${inv.weights[idx]}*${flatNet.places[idx]!.name}`);
    } else {
      parts.push(flatNet.places[idx]!.name);
    }
  }
  // Empty support renders as `0 = c`, matching Java and Rust — the line is byte-diffed.
  return `${parts.length === 0 ? '0' : parts.join(' + ')} = ${inv.constant}`;
}

function buildResult(
  verdict: Verdict,
  report: string,
  invariants: readonly PInvariant[],
  discoveredInvariants: readonly string[],
  trace: readonly MarkingState[],
  transitions: readonly string[],
  elapsedMs: number,
  statistics: SmtStatistics,
  counterexampleConfirmed: boolean | null = null,
  route: VerificationRoute = 'smt',
): SmtVerificationResult {
  return {
    verdict, route, report, invariants, discoveredInvariants, counterexampleTrace: trace,
    counterexampleTransitions: transitions, counterexampleConfirmed, counterexampleTiming: null, elapsedMs, statistics,
  };
}

/**
 * Every relay declaration of `net` as `'<transition> -> <place>'`, in transition then declaration
 * order (NU-054) — what the BASE-mode report names as ignored.
 */
function relayDeclarations(net: PetriNet): string[] {
  const out: string[] = [];
  for (const t of net.transitions) {
    for (const r of t.matchSpec?.relays ?? []) out.push(`'${t.name}' -> '${r.place.name}'`);
  }
  return out;
}

/** Why Route B under the EXTENDED fragment declines a net that `classify` rejects (NU-051). */
const EXTENDED_FRAGMENT_DECLINE =
  'ν-net Route B (EXTENDED) declined: net outside coloured-consumer fragment (a coloured place ' +
  'consumed count != 1 or by multiple inputs, carries a reset/read/inhibitor arc, or a join writes ' +
  'a coloured place it does not declare as a relay target)';

/**
 * What the report says after Route B declines a net under EXTENDED ([NU-051]): the name-blind
 * pipeline decides it, which is not an over-approximation on a net with a key drain ([NU-050]).
 */
const NAME_BLIND_INSTEAD = 'verified via the name-blind pipeline instead (NU-050).';

/**
 * Why Route B builds no graph for a net in its fragment whose coloured `place` is marked in the
 * initial marking.
 */
function markedColouredDecline(place: string): string {
  return `coloured place '${place}' holds a token in the initial marking, which Route B does not model`;
}

/**
 * Why Route B declines a net outside the fragment of `mode`. Names the undeclared mints when
 * declaring them is all that is missing (NU-010), and EXTENDED under BASE (NU-055 AC3).
 */
function fragmentDecline(mode: FragmentMode, undeclaredPointer: string | null): string {
  if (undeclaredPointer !== null) return undeclaredPointer;
  return mode === 'base'
    ? 'net outside the BASE fragment, which colours the match keys alone (a non-match transition ' +
      'consumes a coloured place, a join writes a coloured place, or a non-mint writes one); carrier ' +
      "places and relay targets are coloured only under the EXTENDED fragment (fragmentMode('extended'), " +
      'NU-051, NU-054)'
    : EXTENDED_FRAGMENT_DECLINE;
}

/**
 * Why Route B declined the name-alignment `property` (NU-055): the net is outside the fragment
 * of `mode` ({@link fragmentDecline}). Never says the property was verified another way: nothing
 * else decides it.
 */
function nameAlignmentDecline(
  property: NameAligned | QuiescentNameAligned,
  mode: FragmentMode,
  undeclaredPointer: string | null,
): string {
  return `${fragmentDecline(mode, undeclaredPointer)}; ${routeBOnlyReason(property)}, so the verdict is unknown`;
}

/** Every transition name of `net`. */
function everyTransition(net: PetriNet): Set<string> {
  return new Set([...net.transitions].map(t => t.name));
}

/**
 * VER-006 AC3: why the `bounded(k)` model does not describe the executor on this net, or
 * `null` when it does. Every route models a `bounded(k)` environment place as a source
 * holding at most k: the flat encoding caps each successor there at k, the state-class graphs
 * enable an environment input exactly when it demands at most k, and the quiescence clause
 * calls a demand above k permanently disabled. That holds only when the initial marking holds
 * at most k on each environment place and no transition deposits into one. Environment places
 * are checked in code-point order, the initial marking first; the depositing transition named
 * is the first in code-point order.
 */
function boundedPremiseViolation(
  net: PetriNet,
  initialMarking: MarkingState,
  environmentPlaces: ReadonlySet<EnvironmentPlace<any>>,
  mode: EnvironmentAnalysisMode,
): string | null {
  if (mode.type !== 'bounded' || environmentPlaces.size === 0) return null;
  const k = mode.maxTokens;
  const outside = (place: string, what: string): string =>
    `environment place '${place}' is outside the Bounded(${k}) premises (VER-006 AC3): ${what}. ` +
    `Every route models it as a source holding at most ${k}, so a verdict would not describe the executor`;
  const places = [...environmentPlaces].map(e => e.place).sort((a, b) => compareCodePoints(a.name, b.name));
  for (const place of places) {
    const held = initialMarking.tokens(place);
    if (held > k) return outside(place.name, `the initial marking holds ${held} tokens there, more than ${k}`);
  }
  for (const place of places) {
    const depositors = [...net.transitions]
      .filter(t => [...t.outputPlaces()].some(p => p.name === place.name))
      // VER-004: a completion step deposits for the caller's transition; name that one.
      .map(t => sourceTransition(net, t.name))
      .sort(compareCodePoints);
    if (depositors.length > 0) return outside(place.name, `transition '${depositors[0]}' deposits into it`);
  }
  return null;
}
