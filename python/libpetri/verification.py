"""SMT verification facade."""

from __future__ import annotations

from collections.abc import Callable, Iterable, Mapping
from typing import Any, Literal

from . import _libpetri as _ext
from .model import (
    BuiltNet,
    BuiltSubnetDef,
    BuiltTransition,
    PlaceLike,
    _coerce_net,
    _coerce_place_name,
    _coerce_subnet,
)

SmtProperty = _ext.SmtProperty
EnvironmentAnalysisMode = _ext.EnvironmentAnalysisMode
VerificationResult = _ext.VerificationResult
RouteAttempt = _ext.RouteAttempt
PropertyResult = _ext.PropertyResult
SubnetVerificationResult = _ext.SubnetVerificationResult
StateSpaceCache = _ext.StateSpaceCache
CancelToken = _ext.CancelToken


class VerificationHarness:
    def __init__(self) -> None:
        self._inner = _ext.VerificationHarness()

    def input(self, port_name: str, supplier: Callable[[], Any]) -> "VerificationHarness":
        self._inner = self._inner.input(port_name, supplier)
        return self

    def property(self, property: SmtProperty) -> "VerificationHarness":
        self._inner = self._inner.property(property)
        return self

    @classmethod
    def from_properties(cls, properties: Iterable[SmtProperty]) -> "VerificationHarness":
        harness = cls()
        for property in properties:
            harness.property(property)
        return harness


def always_available() -> EnvironmentAnalysisMode:
    """Environment mode (VER-006): the outside world may inject env tokens without
    bound — the broadest reachability, recommended for reactive nets."""
    return _ext.always_available()


def bounded(max_tokens: int) -> EnvironmentAnalysisMode:
    """Environment mode (VER-006): at most ``max_tokens`` tokens *resident* in an
    environment place at a time, refilled forever -- each firing may draw at most
    ``max_tokens`` from it, but the total over a run is unbounded. For a total, see
    :func:`arrivals`."""
    return _ext.bounded(max_tokens)


def arrivals(
    *bounds: int, min_tokens: int | None = None, max_tokens: int | None = None
) -> EnvironmentAnalysisMode:
    """Environment mode (VER-006): at most ``max_tokens`` tokens injected into each
    environment place *in total*, over the whole run.

    ``arrivals(k)`` (or ``arrivals(max_tokens=k)``) is "at most ``k``";
    ``arrivals(min, max)`` (or ``arrivals(min_tokens=min, max_tokens=max)``) also
    makes the first ``min`` arrivals mandatory, so ``arrivals(k, k)`` delivers
    exactly ``k`` before the net can rest. ``arrivals(k)`` is ``arrivals(0, k)``.
    Raises ``ValueError`` when a bound is negative or ``max < min``.

    A net rewrite applied before any route: the ``i``-th registered environment
    place ``P`` gets a source ``env:optional[i]`` holding ``max_tokens``, an
    injection transition ``env:arrive?[i]:P`` and ``env:decline[i]``, which
    discards an arrival that never comes. Counterexample traces name them, and the
    report says the net was closed. The rewritten net has no environment places, so
    the enumeration route, P-invariants and quiescence apply to it as to any closed
    net. Mandatory arrivals come from a second source ``env:arrivals[i]`` through
    ``env:arrive[i]:P``; a source whose count is ``0`` is left out."""
    if len(bounds) > 2:
        raise TypeError(f"arrivals() takes at most 2 positional bounds, got {len(bounds)}")
    if len(bounds) == 2:
        if min_tokens is not None or max_tokens is not None:
            raise TypeError("arrivals(min, max) takes no min_tokens/max_tokens keywords")
        min_tokens, max_tokens = bounds
    elif len(bounds) == 1:
        if max_tokens is not None:
            if min_tokens is not None:
                raise TypeError("arrivals() got min_tokens both positionally and by keyword")
            min_tokens = bounds[0]
        else:
            max_tokens = bounds[0]
    if max_tokens is None:
        raise TypeError("arrivals() needs max_tokens")
    if min_tokens is None:
        min_tokens = 0
    if min_tokens < 0 or max_tokens < 0:
        raise ValueError(
            f"arrivals: bounds must be non-negative, got {min_tokens}..{max_tokens} (VER-006)"
        )
    if max_tokens < min_tokens:
        raise ValueError(
            f"arrivals: needs min_tokens <= max_tokens, got {min_tokens}..{max_tokens} (VER-006)"
        )
    if min_tokens == 0:
        return _ext.arrivals(max_tokens)
    return _ext.arrivals_between(min_tokens, max_tokens)


def ignore() -> EnvironmentAnalysisMode:
    """Environment mode (VER-006): env places are treated as ordinary (not modeled
    as injected). A would-be vacuous ``proven`` is downgraded to ``unknown``."""
    return _ext.ignore()


def deadlock_free() -> SmtProperty:
    """No reachable quiescent marking strands a token outside the declared sinks
    ([VER-002]). The empty marking strands nothing and never violates. Pairs with
    :func:`terminates_at_sink`, which inverts on the empty marking."""
    return _ext.deadlock_free()


def terminates_at_sink() -> SmtProperty:
    """Every reachable quiescent marking has at least one declared sink marked
    ([VER-002]). Says nothing about tokens left elsewhere. Meaningful only when at
    least one sink is declared; with none, every quiescent marking violates."""
    return _ext.terminates_at_sink()


def mutual_exclusion(places: Iterable[PlaceLike]) -> SmtProperty:
    """No two of ``places`` are marked at once in any reachable marking ([VER-002]):
    violated iff some two listed entries both hold a token, on every route. A place
    listed twice pairs with itself; fewer than two entries are never violated."""
    return _ext.mutual_exclusion([_coerce_place_name(p) for p in places])


def place_bound(place: PlaceLike, bound: int) -> SmtProperty:
    return _ext.place_bound(_coerce_place_name(place), bound)


def unreachable(places: Iterable[PlaceLike]) -> SmtProperty:
    return _ext.unreachable([_coerce_place_name(p) for p in places])


def branch_place_bound(place: PlaceLike, bound: int) -> SmtProperty:
    """ν-net budget / fork-branch place bound (NU-040): ``place`` never exceeds
    ``bound`` tokens. Encodes like :func:`place_bound`, but pairing it with a
    ``budget_places`` declaration in :func:`verify` keeps a name-minting net in
    the decidable bounded fragment."""
    return _ext.branch_place_bound(_coerce_place_name(place), bound)


def joined_or_dead_lettered(pending: PlaceLike) -> SmtProperty:
    """ν-net liveness (NU-040): every forked name is joined or dead-lettered —
    no reachable quiescent (deadlocked) state still holds a token in
    ``pending``."""
    return _ext.joined_or_dead_lettered(_coerce_place_name(pending))


def name_aligned(places: Iterable[PlaceLike]) -> SmtProperty:
    """ν-net name alignment (NU-055): in every reachable marking, the places of
    ``places`` together hold at most one distinct name. An empty place imposes
    nothing, but a place holding two names violates it whatever the others hold, so
    ``name_aligned([p])`` says ``p`` never holds two names. Places compare by name and
    each counts once, at its first occurrence; the order changes no verdict, only the
    description and which place a reason names. An empty ``places`` raises
    ``ValueError``, a bare name instead of a list ``TypeError``.

    Every place must be a coloured place of the ν fragment (a match key, a declared
    carrier or a relay target): on an uncoloured place the verdict is ``unknown``,
    never ``proven``. Decided only by Route B, the name-partition state-class graph
    (NU-050); :func:`encode_smt_scripts` raises ``ValueError`` for it."""
    return _ext.name_aligned(_alignment_names("name_aligned", places))


def quiescent_name_aligned(places: Iterable[PlaceLike]) -> SmtProperty:
    """ν-net name alignment at rest (NU-055): the predicate of :func:`name_aligned`,
    read only in the reachable quiescent markings (the reap-aware quiescence of
    VER-002). Like :func:`joined_or_dead_lettered` it carries no sink clause. An empty
    ``places`` raises ``ValueError``, a bare name instead of a list ``TypeError``."""
    return _ext.quiescent_name_aligned(_alignment_names("quiescent_name_aligned", places))


def _alignment_names(factory: str, places: Iterable[PlaceLike]) -> list[str]:
    # A str is an iterable of one-letter names; for these factories a bare name is the
    # likely mistake for the singleton list (NU-055), so it is refused, not split.
    if isinstance(places, str):
        raise TypeError(f"{factory} takes a list of places: {factory}([{places!r}])")
    return _place_names(places)


def _place_names(places: Iterable[PlaceLike]) -> list[str]:
    return [_coerce_place_name(p) for p in places]


def quiescent_count(
    places: Iterable[PlaceLike],
    min: int,
    max: int | float,
    waived_by: Iterable[PlaceLike] | None = None,
) -> SmtProperty:
    """Every reachable quiescent marking holds between ``min`` and ``max`` tokens
    across ``places``, and the lower bound is waived while any ``waived_by`` place
    holds a token ([VER-002]).

    ``max`` is ``math.inf`` for no upper bound, which contributes no clause to the
    encoding and renders without one in the report. This is how a designed
    terminal ([VER-014]) makes a count conditional: a halted run need not refund
    its budget, but it never holds more than there is::

        quiescent_count([budget], k, k, waived_by=[halt])

    A negative or fractional bound, or a ``max`` below ``min``, raises
    ``ValueError`` here instead of coming back as a verdict about the net.
    """
    return _ext.quiescent_count(_place_names(places), min, max, _place_names(waived_by or ()))


def _coerce_sink_places_when(
    declarations: Mapping[PlaceLike, Iterable[PlaceLike]] | None,
) -> dict[str, list[str]]:
    """``{marker: places}`` with every place coerced to its name, in declaration
    order. A marker named twice (say as a ``Place`` and as its name) accumulates,
    as the Rust builder does."""
    coerced: dict[str, list[str]] = {}
    for marker, places in (declarations or {}).items():
        coerced.setdefault(_coerce_place_name(marker), []).extend(
            _coerce_place_name(p) for p in places
        )
    return coerced


def _coerce_transition_name(transition: Any, prefix: str = "") -> str:
    """A transition name from a ``Transition`` (its name under ``prefix``) or a name
    string (taken as spelled)."""
    if isinstance(transition, str):
        return transition
    name = getattr(transition, "name", None)
    if isinstance(name, str):
        return prefix + name
    raise TypeError("expected a Transition or transition-name string")


def _coerce_transitions(keyword: str, transitions: Any, prefix: str = "") -> list[str]:
    """The names given to ``keyword``. A bare string is refused: iterating it would
    declare one transition per character."""
    if transitions is None:
        return []
    if isinstance(transitions, (str, bytes)):
        raise TypeError(
            f"{keyword} takes an iterable of transitions or names, not a single "
            f"string: pass [{transitions!r}]"
        )
    return [_coerce_transition_name(t, prefix) for t in transitions]


def verify(
    net: BuiltNet,
    property: SmtProperty,
    *,
    initial_marking: Mapping[PlaceLike, int] | None = None,
    environment_places: Iterable[PlaceLike] | None = None,
    environment_mode: EnvironmentAnalysisMode | None = None,
    sink_places: Iterable[PlaceLike] | None = None,
    budget_places: Iterable[PlaceLike] | None = None,
    timeout_ms: int = 60_000,
    nu_max_classes: int | None = None,
    fragment_mode: str | int | None = None,
    carrier_places: Iterable[PlaceLike] | None = None,
    mint_transitions: Iterable[BuiltTransition | str] | None = None,
    priority_semantics: str | int | None = None,
    certificate_check: bool = True,
    counterexample_replay: bool = True,
    semiflow_invariants: bool | Literal["auto"] = False,
    sink_places_when: Mapping[PlaceLike, Iterable[PlaceLike]] | None = None,
    linear_bound: bool = True,
    state_equation: bool = False,
    enumeration_max_classes: int | None = None,
    partial_order_reduction: bool = True,
    state_equation_phase: bool = True,
    firing_bound: bool = True,
    witness_depth: int = 8,
    state_space_cache: StateSpaceCache | None = None,
    total_budget_ms: int | None = None,
    timed_counterexample_check: bool = False,
    cancel: CancelToken | None = None,
    assume_no_reaping: bool = False,
    assume_atomic_firing: bool = False,
    rest_transitions: Iterable[BuiltTransition | str] | None = None,
) -> VerificationResult:
    """Verify ``property`` against ``net`` via SMT (Z3).

    ``initial_marking`` maps places to their starting token counts (empty by
    default). Reactive nets instead leave it empty and model arriving tokens via
    ``environment_places`` + ``environment_mode``.

    ``environment_mode`` (VER-006) controls how registered ``environment_places``
    are modeled: :func:`always_available` (the default; unbounded injection),
    :func:`bounded` (at most ``k`` resident, refilled forever), :func:`arrivals`
    (at most ``k`` injected in total over the run), or :func:`ignore`, under which
    a would-be vacuous ``proven`` is downgraded to ``unknown``.

    ``budget_places`` (NU-040) declares the places whose token count bounds the
    live correlation pool of a ν-net (they gate fresh-name minting). For a
    budget-bounded ν-net under a reachability-safety bound, name equality is
    decided exactly via bounded name-colouring (NU-050 #1, Route A). For
    quiescence properties (deadlock-freedom, joined-or-dead-lettered), unbudgeted
    ν-nets, and timed ν-nets, ν-join correlation is decided exactly via the
    name-aware state-class-graph name-partition quotient (NU-050, Route B) — which
    also discovers structural boundedness without a declared budget. When the live
    correlation pool is not structurally bounded the name-aware graph is truncated
    at ``nu_max_classes`` (default 100 000) and the verdict is ``unknown``.

    ``fragment_mode`` (NU-051) selects which coloured-place fragment the
    ν-aware state-class graph admits. ``"base"`` (the default, also selectable
    as ``0``) reproduces the shipped mint to matched-join behaviour.
    ``"extended"`` (or ``1``) additionally admits the opt-in drain/relay
    coloured-consumer role and the declared ``carrier_places``. When EXTENDED is
    requested but the net falls outside the coloured-consumer fragment, the
    verifier appends a short "Route B (EXTENDED) declined" note to
    ``result.report`` and verifies via the name-blind pipeline instead, under
    the NU-050 rules: a ν-join that drains a match key (``at_least``/``all``)
    refuses its ``proven``, and a ``violated`` goes to Route B or stands only
    when its run fires no matched transition.

    ``carrier_places`` (NU-051) declares intermediate places that carry a fresh
    name from the minting fork onward to a ν-join input, so the fork co-mints
    one name into each of them. Effective only under ``fragment_mode="extended"``
    and ignored under ``"base"``. A declared carrier name that is not a place in
    ``net`` surfaces as an ``unknown`` verdict whose ``reason`` names the
    offending place, in either mode, never a silent fall-back.

    ``mint_transitions`` (NU-010) declares the transitions (``Transition`` objects
    or names) whose action writes a freshly minted name (``ctx.fresh_name()``) into
    every match key, carrier or relay target it writes without consuming one. The
    ν routes read such a write as a fresh name only when the transition is declared
    here or consumes a declared budget place: an action may as well copy a
    correlation id from its input, as the built-in fork does, and two copies of one
    id join at run time. An undeclared one keeps the net off the ν routes. What the
    executor writes on timeout is never read as a mint. A name that is no transition
    of ``net`` makes the verdict ``unknown``; a single string instead of an iterable
    raises ``TypeError``.

    ``priority_semantics`` (NU-052) selects how the ν-aware Route B analyzer
    treats transition priority. ``"none"`` (the default, also selectable as
    ``0``) is the priority- and timing-blind over-approximation: it expands every
    base-enabled transition, so a delayed, lower-priority drain competing for a
    coloured token with an immediate, higher-priority ν-join is reported as a
    spurious stall. ``"conflict"`` (or ``1``) models the executor's conflict-only
    priority resolution: a lower-priority transition is not expanded when a ready,
    conflicting (shares a consumed input place), strictly-higher-priority
    transition can pre-empt it — pruning exactly those interleavings the eager,
    priority-ordered executor never produces, without hiding a genuine stall.
    A pruning transition pre-empts nothing while its own action is in flight, and
    a feeder in flight has not yet enabled it, so by default every pruning
    transition and every transition depositing into its input or read places is
    verified in two steps (VER-004). When one of them cannot be split (such as
    a ν-join or a mint, which writes a coloured place), the pruning is off for that
    call and the report says why: the canonical ν-join against a drain then gets
    the ``"none"`` verdict unless ``assume_atomic_firing=True``.

    ``certificate_check`` (default ``True``) re-verifies a ``proven`` verdict
    from the flat IC3/PDR path: the solver's inductive invariant is re-checked
    against the unstrengthened step relation in a second, independent solver
    run, and a failing or unrunnable check downgrades the verdict to
    ``unknown`` rather than certify on the solver's say-so.

    ``counterexample_replay`` (default ``True``) re-validates a ``violated``
    verdict by replaying the states decoded from the solver's refutation
    against the abstract semantics. ``result.counterexample_confirmed`` is the
    tri-state outcome (canonical definition:
    ``VerificationResult::counterexample_confirmed`` in the Rust verifier):

    * ``None`` -- the replay did not apply (turned off here, a non-violated
      verdict, or a verdict from the coloured / Route B / structural path);
    * ``False`` -- the replay applied and did not confirm the counterexample.
      Either it could not conclude (nothing decodable in the proof, the initial
      marking absent from the decoded set, or a budget exhausted), in which case
      the ``violated`` verdict stands unconfirmed; or it refuted the trace
      outright by covering the successor space and finding no firing chain, in
      which case the verdict is downgraded to ``unknown``. A refutation is more
      informative than "did not apply", so it reports ``False``, never ``None``;
    * ``True`` -- the replay chained the initial marking to a violating state.

    Turning this off leaves the fixpoint query's ``violated`` without a
    ``counterexample_trace``. A run one of the phases ahead of that query finds
    (``state_equation_phase``, ``firing_bound``, ``witness_depth``) is replayed by
    the phase itself, so it keeps its trace and ``True`` either way.

    ``semiflow_invariants`` (default ``False``, VER-007) also hands the
    gate-validated P-semiflows (the net's minimal non-negative conservation
    laws) to the encoders as invariants, alongside the null-space basis. The
    basis is one basis of many and on a reset-heavy net can lose every law of
    the chains the reset arcs touch, leaving IC3 to rediscover conservation it
    cannot within any practical budget; the semiflows are those laws.

    Turn it on if the net has any ``all()`` / ``at_least(n)`` or reset arc on a
    busy place -- draining an input queue is the everyday case. Every basis row
    whose support touches such a place fails the H1 guard and is dropped, so the
    encoders run on a deficient invariant set and nothing in the report says a
    law is missing beyond the ``Dropped`` lines. It reaches the name-coloured
    encoder (NU-050) as well as the flat one, and matters most there: on a
    113-place nu-net, whole-net deadlock-freedom went from ``unknown`` after 50
    minutes to ``proven`` in about 15 seconds on this option alone.

    Pure strengthening (Lean ``semiflow_union_sound``): the semiflows pass the
    same exact gate as the basis rows and the certificate check re-proves the
    strengthened invariant, so a ``violated`` verdict can never become
    ``proven``. That check is flat-path only -- a coloured ``proven`` reports
    ``Certificate check: not applicable (name-coloured encoding)``. When enabled
    the report carries ``  Semiflows encoded as invariants: N``; off by default
    so reports stay byte-identical.

    ``semiflow_invariants="auto"`` applies that condition for you: the union
    happens exactly when the basis lost a law to the H1 guard -- the case the
    option exists for -- and the enumeration, worst-case exponential in the net's
    branching, is skipped otherwise. It is decided in one pass (the drops are
    known before the semiflows are needed) and the report says which way it went.
    Prefer it **for verification**: it answers whether the semiflows would
    strengthen the *encoding*, which is not the same question as whether they
    appear in the invariant list a caller inspects -- a law the signed null-space
    basis spans need not appear in it in non-negative form, and only the Farkas
    enumeration produces that form. A caller harvesting laws by shape must ask
    for the union explicitly with ``True``.

    ``sink_places_when`` (VER-014) maps a marker place to the places where a
    token may rest *while that marker holds a token* -- a designed terminal such
    as a halt, under which the work it interrupted legitimately stays where it
    was delivered. :func:`deadlock_free` then strands a token only when neither
    a sink, a marker, nor a marked marker's set excuses it; the marker itself is
    at rest whenever marked, so ``{halt: []}`` excuses exactly the halt token.
    Entries are declared in dict order, which is how the report's ``Property:``
    line renders them (``Deadlock-freedom (sinks: done; when halt: b)``);
    :func:`terminates_at_sink` ignores them.

    ``linear_bound`` (default ``True``, VER-015) proves a reachability-safety
    property structurally, from one linear query re-checked in exact integer
    arithmetic, whenever the violating markings exceed a bound ``y.M <= y.M0``
    with ``y >= 0``, ``y.C <= 0`` -- before any fixpoint search, with
    ``result.method == "structural"`` and no certificate to check. Turn it off
    to force the IC3/PDR path, for its certificate.

    ``state_equation`` (default ``False``, VER-016) adds one firing counter per
    flat transition and the marking equation ``M' = M0 + C.n'`` to the flat
    encoding, so every linear consequence of the state equation is a fact the
    solver need not rediscover; the report says ``State equation: encoded over
    T firing counters (VER-016)``, or ``not applied`` on the name-coloured
    encoding. Larger state and a slower witness search, so opt-in.

    ``enumeration_max_classes`` (``None`` keeps the engine default of 50 000,
    VER-017) is the class budget of
    the bounded state-space enumeration route, which runs BEFORE the SMT
    pipeline: when the state-class graph closes within the budget the property is
    decided exactly -- sound and complete -- and no solver runs at all. That is
    what makes a long pipeline tractable (a forty-node chain: 410 s on the
    fixpoint path, 0.11 s here). The route is skipped for ν-nets, for nets with
    environment places and for timed nets, and on truncation it declines and the
    SMT pipeline runs unchanged; pass ``0`` to disable it, which is what a test
    pinning the encoders' own answer wants.

    ``partial_order_reduction`` (default ``True``, VER-024) reduces that route by
    stubborn sets for the quiescence properties (``deadlock_free``,
    ``terminates_at_sink``, ``joined_or_dead_lettered``, ``quiescent_count``): each
    class expands only one stubborn set, every reachable dead marking is kept, and a
    net that forks into independent subnets closes in about the sum of their state
    spaces instead of the product. A witness is then the shortest path in the
    reduced graph, not necessarily the shortest run. ``False`` restores the full
    graph.

    ``state_equation_phase`` (default ``True``, VER-018) runs after the linear
    bound and before the fixpoint query: can a marking the marking equation
    admits violate the property? ``unsat`` proves it (``result.method ==
    "state-equation"``, certificate checked); a spurious candidate is refined by
    a trap or an inductive inequality, which the report prints and
    ``result.discovered_invariants`` lists; a run within the candidate's firing
    counts is a confirmed violation. Not to be confused with ``state_equation``,
    which adds counters inside the fixpoint encoding.

    ``firing_bound`` (default ``True``, VER-019) looks for place weights every
    firing lowers and model-checks runs up to the bound they give
    (``result.method == "bounded-model-check"``); without one, the report names
    the transitions that can repeat. Turn either phase off to force the fixpoint
    path, for its certificate or to pin a test to it.

    ``witness_depth`` (default ``8``, VER-025) is the depth of the bounded witness
    phase, which runs directly before the flat fixpoint query: one query asks for a
    run of at most that many steps from the initial marking to a violating one, a
    step being a transition firing or an injection into an environment place
    (VER-006). A run the solver finds is replayed under the exact abstract
    semantics, trimmed of every step it can lose, and reported ``violated`` with
    ``counterexample_confirmed`` ``True``; an injection step shows in
    ``counterexample_transitions`` as ``inject(<place>)``. Finding no run proves
    nothing: the report says ``no run of at most 8 steps reaches a violation (not a
    proof)`` and the fixpoint query decides, as it does when the query is
    inconclusive. A larger depth asks one query at that depth, not 8 first; ``0``
    disables the phase, so verdict, route and report are those of the pipeline
    without it; a negative depth raises ``ValueError`` (``witness_depth must be
    non-negative, got -1``). The phase runs on the flat
    encoding only: not on the name-coloured encoding of a ν-net, nor on a ν-net
    with a quiescence property or no budget place, where the verdict is
    ``unknown`` whatever the flat encoding finds. It runs under :func:`ignore`
    and with ``counterexample_replay=False``, which governs the replay of the
    fixpoint query's counterexample only. Its budget is an eighth of ``timeout_ms``.

    ``state_space_cache`` (VER-017) is a :class:`StateSpaceCache` the caller
    creates, passes to every query on one net, and owns. The state-class graph
    the enumeration route builds depends only on the net and its initial
    marking, so with a cache it is built once: later queries with a larger
    budget than its class count reuse it, and a known truncation declines
    without building. The verdict, witness and route are the same as without
    it; the report adds ``Bounded state-space enumeration: reused cached state
    space (C classes) (VER-017).`` or ``... cached truncation at B classes ...``.
    The net is keyed by its structure, so a rebuilt copy of the same net hits.
    ``len(cache)`` counts entries, ``cache.build_count`` the graphs built, and
    ``cache.clear()`` drops them::

        cache = StateSpaceCache()
        for prop in properties:
            verify(net, prop, initial_marking=m0, state_space_cache=cache)

    ``result.route`` (VER-003 AC4) names which route decided: ``"smt"``,
    ``"enumeration"``, ``"nu-scg"``, ``"structural"`` or ``"unavailable"``. Read
    it before concluding anything from an EMPTY invariant list -- off the
    ``"smt"`` route that means "not computed", never "the net has none".

    ``total_budget_ms`` (default ``None``: no cap, VER-013) caps the wall clock
    of the whole call. ``timeout_ms`` stays the budget of one z3 process, but it
    is granted afresh to every phase and the solver-free routes have none, so one
    call can run for several timeouts. With a total budget every z3 process gets
    at most what is left and none starts once nothing is, and the graph builds
    stop at the deadline; a verdict not reached in time is ``"unknown"`` with
    ``reason == "total verification budget of N ms exhausted during <phase>"``.

    ``result.counterexample_timing`` (VER-003) says what a ``"violated"``
    counterexample means for the TIMED net -- the verdict itself is always the
    untimed claim (VER-004): ``"untimed-net"`` (every transition immediate),
    ``"untimed-abstraction"`` (timed net, counterexample unchecked under timing),
    ``"timed-exact"`` (Route B, which explores timing), or, with
    ``timed_counterexample_check=True`` (VER-023, default ``False``), the verdict
    of the timed state-class graph: ``"timed-confirmed"`` (a run of the timed
    semantics, which ignore priority; the trace is replaced by it), ``"spurious-under-timing"`` (the graph closed with
    no violation: the property holds under timing, the verdict stays
    ``"violated"``) or ``"timed-undecided"``. ``None`` for other verdicts.
    ``result.counterexample_confirmed`` says only that the trace replays in the
    untimed abstraction.

    ``cancel`` (VER-013) is a :class:`CancelToken`: calling ``cancel.cancel()``
    from another thread, or from an asyncio task while this call runs in an
    executor (``loop.run_in_executor``), stops it -- the verification runs with the
    GIL released, a running z3 process is killed at once, and the result is
    ``"unknown"`` with ``reason == "verification cancelled during <phase>"``. It
    shares the total budget's stop, so the graph builds and the long loops see it
    too; a token already cancelled returns at once.

    Deadline reaping (TIME-013): a ``deadline`` / ``window`` transition still
    enabled past its latest bound is disabled by the executor with its tokens left
    in place, so a late executor can rest at a marking that still enables it. By
    default every quiescence property reads such a marking as quiescent (VER-002
    reap-quiescence), so ``"proven"`` holds for late executors too.
    ``assume_no_reaping=True`` restores the strict reading (no transition
    enabled), and the report then says the verdict assumes no transition is
    reaped.

    In-flight actions (VER-004): the executor consumes a firing's inputs when its
    action starts and deposits its outputs when the action completes, and fires
    other transitions in between. A transition whose output another transition
    tests with an inhibitor, reset or drain (``all``, ``at_least``), or that marks a
    terminal place, is therefore verified in two steps by default: a start that
    consumes and marks ``inflight:<name>``, and ``complete:<name>``, which deposits.
    Two readings split more: a :func:`quiescent_count` with a lower bound on a net
    with a terminal place that does not waive it splits every transition depositing
    into a counted or waiver place, since a terminal stop abandons an action in
    flight (EXEC-042); and ``priority_semantics="conflict"`` splits every pruning
    transition and every transition feeding one, or turns itself off with a report
    note when one of them cannot be split. A split verdict also says that an action
    calling ``ctx.flush()`` is not modelled, and a counterexample that starts a
    transition again while it is in flight says that only the Rust executor does
    that (CONC-002). ``assume_atomic_firing=True`` reads every firing as one step,
    and the report then says the verdict rests on that assumption.

    ``rest_transitions`` (VER-026) lists the transitions (``Transition`` objects or
    names) that model a step the *host* takes only once the net is at rest, such as the
    next turn of a session. Each fires only at a marking whose arcs enable no unlisted
    transition, so work that outlives an answer finishes before the next turn and the
    state space of a session that never ends can close. The verdict speaks for a host
    that keeps to that: it injects only when the executor is quiescent, no action is in
    flight and nothing it injected is still queued. The report says so; the verifier
    cannot check it. List every step the host can take at rest: an unlisted stop step that
    takes the same answer is enabled wherever the listed next step is, so the next step
    never fires and the verdict covers one turn. Only a route that closes its state graph
    reports that. A listed transition must be ``immediate`` and no ν-join, and no
    unlisted one may have ``deadline`` or ``window`` timing; otherwise the verdict is
    ``unknown`` and names the transition, as it does for a name that is no transition
    of ``net``. A single string raises ``TypeError``.
    """
    return _ext.verify_net(
        _coerce_net(net),
        property,
        initial_marking={
            _coerce_place_name(p): n for p, n in (initial_marking or {}).items()
        },
        environment_places=[
            _coerce_place_name(p) for p in (environment_places or ())
        ],
        environment_mode=environment_mode,
        sink_places=[_coerce_place_name(p) for p in (sink_places or ())],
        budget_places=[_coerce_place_name(p) for p in (budget_places or ())],
        timeout_ms=timeout_ms,
        nu_max_classes=nu_max_classes,
        fragment_mode=fragment_mode,
        carrier_places=[_coerce_place_name(p) for p in (carrier_places or ())],
        mint_transitions=_coerce_transitions("mint_transitions", mint_transitions),
        priority_semantics=priority_semantics,
        certificate_check=certificate_check,
        counterexample_replay=counterexample_replay,
        semiflow_invariants=semiflow_invariants,
        sink_places_when=_coerce_sink_places_when(sink_places_when),
        linear_bound=linear_bound,
        state_equation=state_equation,
        enumeration_max_classes=enumeration_max_classes,
        partial_order_reduction=partial_order_reduction,
        state_equation_phase=state_equation_phase,
        firing_bound=firing_bound,
        witness_depth=witness_depth,
        state_space_cache=state_space_cache,
        total_budget_ms=total_budget_ms,
        timed_counterexample_check=timed_counterexample_check,
        cancel=cancel,
        assume_no_reaping=assume_no_reaping,
        assume_atomic_firing=assume_atomic_firing,
        rest_transitions=_coerce_transitions("rest_transitions", rest_transitions),
    )


def _coerce_harness(harness):
    if isinstance(harness, VerificationHarness):
        return harness._inner
    return VerificationHarness.from_properties(harness)._inner


def verify_subnet(
    subnet: BuiltSubnetDef,
    harness,
    *,
    environment_mode: EnvironmentAnalysisMode | None = None,
    timeout_ms: int | None = None,
    total_budget_ms: int | None = None,
    cancel: CancelToken | None = None,
    sink_places: Iterable[PlaceLike] | None = None,
    sink_places_when: Mapping[PlaceLike, Iterable[PlaceLike]] | None = None,
    enumeration_max_classes: int | None = None,
    partial_order_reduction: bool | None = None,
    state_space_cache: StateSpaceCache | None = None,
    budget_places: Iterable[PlaceLike] | None = None,
    carrier_places: Iterable[PlaceLike] | None = None,
    mint_transitions: Iterable[BuiltTransition | str] | None = None,
    fragment_mode: str | int | None = None,
    nu_max_classes: int | None = None,
    priority_semantics: str | int | None = None,
    timed_counterexample_check: bool | None = None,
    assume_no_reaping: bool | None = None,
    assume_atomic_firing: bool | None = None,
    rest_transitions: Iterable[BuiltTransition | str] | None = None,
) -> SubnetVerificationResult:
    """Verifies a subnet in isolation under a harness (MOD-051).

    ``environment_mode`` decides how injection into the synthetic environment places
    (one per input and in-out port) is modeled, per VER-006. It defaults to
    :func:`always_available`, under which a ``proven`` verdict holds for any
    environment. :func:`bounded` caps the tokens *resident* in each input place and
    refills it forever, so it bounds what one firing can take, not the input as a
    whole; :func:`arrivals` bounds the total each input port receives over the run.
    :func:`ignore` is accepted but can never yield ``proven``: VER-006 refuses to
    certify a proof that holds only because injection was never modeled.

    The remaining keywords are forwarded to each per-property verification, as
    :func:`verify` takes them (a callback cannot configure the Rust verifier
    cheaply, so these stand in for the ``configure`` hook of the other
    languages); ``None`` keeps the verifier's default. ``timeout_ms`` and
    ``total_budget_ms`` therefore apply **per property**: each property's
    verification gets the full budget, so a harness of ``n`` properties may run
    for up to ``n`` times ``total_budget_ms``. Place names are the
    synthetic net's, spelled as the properties spell them: the subnet's own places
    under the ``sut/`` prefix (``"sut/relay"``), the ports' synthetic places
    ``harness_in_<port>`` / ``harness_out_<port>`` / ``harness_io_<port>``. As in
    :func:`verify`, a name that is no place of the synthetic net is not rejected:
    it matches nothing, so an unprefixed ``"relay"`` silently declares no sink.

    A *ν subnet* -- one that mints and joins correlation names and threads a name
    through a relay -- needs ``fragment_mode="extended"``, its ``carrier_places``
    and its mints declared (``mint_transitions``, or a budget place the mint
    consumes). The ν routes read a write as a fresh name only for a declared mint
    (NU-010), so without the declarations the net stays off them and the verdict
    comes from the name-blind over-approximation. ``mint_transitions`` takes the
    subnet's ``Transition`` objects, each read as ``"sut/<its name>"``, or name
    strings spelled as the synthetic net spells them (``"sut/<transition>"``); a
    single string raises ``TypeError``, and a name that is no transition of the
    synthetic net makes the verdict ``unknown``. ``rest_transitions`` (VER-026) takes
    its transitions the same way.
    """
    places = lambda ps: None if ps is None else [_coerce_place_name(p) for p in ps]  # noqa: E731
    return _ext.verify_subnet(
        _coerce_subnet(subnet),
        _coerce_harness(harness),
        environment_mode=environment_mode,
        timeout_ms=timeout_ms,
        total_budget_ms=total_budget_ms,
        cancel=cancel,
        sink_places=places(sink_places),
        sink_places_when=(
            None if sink_places_when is None else _coerce_sink_places_when(sink_places_when)
        ),
        enumeration_max_classes=enumeration_max_classes,
        partial_order_reduction=partial_order_reduction,
        state_space_cache=state_space_cache,
        budget_places=places(budget_places),
        carrier_places=places(carrier_places),
        mint_transitions=(
            None
            if mint_transitions is None
            else _coerce_transitions("mint_transitions", mint_transitions, prefix="sut/")
        ),
        fragment_mode=fragment_mode,
        nu_max_classes=nu_max_classes,
        priority_semantics=priority_semantics,
        timed_counterexample_check=timed_counterexample_check,
        assume_no_reaping=assume_no_reaping,
        assume_atomic_firing=assume_atomic_firing,
        rest_transitions=(
            None
            if rest_transitions is None
            else _coerce_transitions("rest_transitions", rest_transitions, prefix="sut/")
        ),
    )


def encode_smt_scripts(
    net: BuiltNet,
    property: SmtProperty,
    *,
    initial_marking: Mapping[PlaceLike, int] | None = None,
    environment_places: Iterable[PlaceLike] | None = None,
    environment_mode: EnvironmentAnalysisMode | None = None,
    sink_places: Iterable[PlaceLike] | None = None,
    budget_places: Iterable[PlaceLike] | None = None,
    fragment_mode: str | int | None = None,
    carrier_places: Iterable[PlaceLike] | None = None,
    mint_transitions: Iterable[BuiltTransition | str] | None = None,
    counterexample_replay: bool = True,
    semiflow_invariants: bool | Literal["auto"] = False,
    sink_places_when: Mapping[PlaceLike, Iterable[PlaceLike]] | None = None,
    linear_bound: bool = True,
    state_equation: bool = False,
    state_equation_phase: bool = True,
    witness_depth: int = 8,
    assume_no_reaping: bool = False,
    assume_atomic_firing: bool = False,
    rest_transitions: Iterable[BuiltTransition | str] | None = None,
) -> dict:
    """The SMT-LIB2 scripts :func:`verify` would send to z3 for this configuration,
    without running a solver (VER-013 AC1); the cross-language golden tests diff
    them byte for byte. ``None`` marks a query :func:`verify` would not send:

    * ``"horn"`` -- the fixpoint query: flat, or name-coloured (``"coloured":
      True``) when a declared budget puts the net on Route A's exact encoding;
    * ``"certificate"`` -- the certificate check around a placeholder
      certificate; ``None`` on the name-coloured encoding;
    * ``"bound"`` -- the VER-015 linear bound query; ``None`` for a quiescence
      property, on the name-coloured encoding, under ``ignore()`` with environment
      places, or with ``linear_bound=False``;
    * ``"state_equation"`` -- the first query of the VER-018 phase, before any
      refinement; ``None`` for a ν-net, under ``ignore()`` with environment
      places, or with ``state_equation_phase=False``. The ``state_equation``
      *keyword* is VER-016's counters in ``"horn"``, not this query;
    * ``"witness"`` -- the query of the VER-025 bounded witness phase, at
      ``witness_depth`` steps; ``None`` on the name-coloured encoding, for a ν-net
      with a quiescence property or no budget place, or with ``witness_depth=0``.
      A negative ``witness_depth`` raises ``ValueError``.

    Every option :func:`verify` takes that shapes a script changes it the same way
    here: ``semiflow_invariants`` (``"auto"`` included) conjoins the strengthened
    invariants into either encoding's rule bodies; ``sink_places_when`` (VER-014)
    adds the marker-unmarked conjuncts to a :func:`deadlock_free` query;
    ``state_equation`` (VER-016) adds the firing counters and marking equation to
    the flat ``"horn"`` and widens the placeholder certificate to ``P + T``
    arguments; ``assume_no_reaping`` (TIME-013) keeps the ``deadline`` / ``window``
    transitions in a quiescence clause, which leaves them out by default;
    ``assume_atomic_firing`` (VER-004) encodes the net without the in-flight split.
    ``mint_transitions`` (NU-010) declares the mints as :func:`verify` takes them; a
    name that is no transition of ``net`` raises ``ValueError`` with the reason
    :func:`verify` gives for its ``unknown`` verdict, and so does a
    ``carrier_places`` name (NU-051) that is no place of ``net``, in either
    fragment mode. A name-alignment property
    (:func:`name_aligned`, :func:`quiescent_name_aligned`, NU-055) raises
    ``StructureError`` (a ``ValueError``): only Route B decides it, and Route B
    sends no script.
    ``rest_transitions`` (VER-026) guards the listed transitions in every query as
    :func:`verify` does; where every route refuses the list, this raises
    ``StructureError`` with that reason.
    """
    return _ext.encode_smt_scripts(
        _coerce_net(net),
        property,
        initial_marking={
            _coerce_place_name(p): n for p, n in (initial_marking or {}).items()
        },
        environment_places=[
            _coerce_place_name(p) for p in (environment_places or ())
        ],
        environment_mode=environment_mode,
        sink_places=[_coerce_place_name(p) for p in (sink_places or ())],
        budget_places=[_coerce_place_name(p) for p in (budget_places or ())],
        fragment_mode=fragment_mode,
        carrier_places=[_coerce_place_name(p) for p in (carrier_places or ())],
        mint_transitions=_coerce_transitions("mint_transitions", mint_transitions),
        counterexample_replay=counterexample_replay,
        semiflow_invariants=semiflow_invariants,
        sink_places_when=_coerce_sink_places_when(sink_places_when),
        linear_bound=linear_bound,
        state_equation=state_equation,
        state_equation_phase=state_equation_phase,
        witness_depth=witness_depth,
        assume_no_reaping=assume_no_reaping,
        assume_atomic_firing=assume_atomic_firing,
        rest_transitions=_coerce_transitions("rest_transitions", rest_transitions),
    )


def split_in_flight(
    net: BuiltNet,
    *,
    coloured_places: Iterable[PlaceLike] | None = None,
    environment_transitions: Iterable[BuiltTransition | str] | None = None,
) -> tuple[BuiltNet, list[str]]:
    """The net :func:`verify` reads ``net`` as when actions take time (VER-004), and the
    names of the transitions it split, in net order.

    A split transition becomes a start, which consumes and marks ``inflight:<name>``, and
    ``complete:<name>``, which deposits. A transition is split when another one tests an
    output of it with an inhibitor, reset or drain (``all``, ``at_least``), or when it
    marks a terminal place. A net that needs no split comes back as it is, with an empty
    list. ``verify`` splits more for some properties and for
    ``priority_semantics="conflict"``; that depends on the query and is not part of this.

    ``coloured_places`` are places whose tokens carry a ν name beyond the match keys and
    relay targets, as ``carrier_places`` do. ``environment_transitions`` model the
    environment and stay one step. Raises ``ValueError`` where the split cannot express a
    transition, with the reason :func:`verify` gives for its ``unknown``.
    """
    return _ext.split_in_flight(
        _coerce_net(net),
        coloured_places=[_coerce_place_name(p) for p in (coloured_places or ())],
        environment_transitions=_coerce_transitions(
            "environment_transitions", environment_transitions
        ),
    )


def z3_available() -> bool:
    """Whether SMT verification can actually run on this machine.

    The verifier shells out to a ``z3`` executable (VER-013): ``LIBPETRI_Z3``
    if set, else ``z3`` on ``PATH``, version 4.8.0 or newer. ``libpetri.HAS_Z3``
    only says the wheel was *built* with the SMT surface; without a usable
    binary every :func:`verify` call returns ``unknown`` with a reason naming
    the command and the variable. Set ``LIBPETRI_SMT_DUMP`` to a directory to
    keep every script and solver reply.
    """
    return bool(_ext.z3_available())


# ---------- VER-022 open-net verification --------------------------------

# The Rust open-net module is gated on the `z3` feature, like the rest of the SMT
# surface, so a wheel built without it has none of these classes.
_HAS_OPEN_NET = bool(_ext.HAS_Z3)


def _require_open_net() -> None:
    if not _HAS_OPEN_NET:
        raise RuntimeError("z3 feature not enabled")


if _HAS_OPEN_NET:
    OpenNetResult = _ext.OpenNetResult
    ContractViolation = _ext.ContractViolation
    PortStep = _ext.PortStep
else:

    class _Unavailable:
        def __init__(self, *_args, **_kwargs) -> None:
            _require_open_net()

    class OpenNetResult(_Unavailable):  # type: ignore[no-redef]
        pass

    class ContractViolation(_Unavailable):  # type: ignore[no-redef]
        pass

    class PortStep(_Unavailable):  # type: ignore[no-redef]
        pass


class OpenNetContract:
    """A subnet's contract: the environment it assumes and what it guarantees at
    quiescence ([VER-022]). Build one with :meth:`builder`; check it with
    :func:`verify_open_net`::

        contract = (
            OpenNetContract.builder()
            .initial_marking({idle: 1, budget: k})
            .arrive(1, in_data, in_empty)        # exactly one arrival on the input edge
            .arrive_at_most(1, halt)             # never or once
            .expect("e3", 1, e3_data, e3_empty)  # one of data / empty per outgoing edge
            .expect("idle", 1, idle)
            .expect("budget", k, budget)
            .terminal(halt, in_data, in_empty)   # a halted run leaves the arrival where it was delivered
            .build()
        )

    A place the contract does not name is internal to the subnet and must be empty
    at quiescence, and every run must come to rest unless
    :meth:`OpenNetContractBuilder.require_termination` turns that off.

    A node that can skip needs its edge clauses conditional: name the place that
    marks a skip as a :meth:`OpenNetContractBuilder.terminal`, which waives the
    clauses' lower bounds while it is marked and keeps every upper bound. A subnet
    that asks something of its neighbours needs an environment: give the contract
    the transitions they would fire (:meth:`OpenNetContractBuilder.environment`).
    """

    def __init__(self, inner: _ext.OpenNetContract) -> None:
        # Built by OpenNetContractBuilder.build(); not constructed directly.
        self._inner = inner

    @classmethod
    def builder(cls) -> "OpenNetContractBuilder":
        return OpenNetContractBuilder()

    def places(self) -> list[str]:
        """Every place the contract names, in first-mention order: the places a
        port trace reports token changes on."""
        return self._inner.places()

    def describe(self) -> list[str]:
        """The contract as the report prints it, one line per part."""
        return self._inner.describe()

    @property
    def requires_termination(self) -> bool:
        return self._inner.requires_termination

    def __repr__(self) -> str:
        return repr(self._inner)


class OpenNetContractBuilder:
    """Builds an :class:`OpenNetContract`. Places are ``Place`` objects or names.

    Every method validates as it goes: a contract that cannot mean anything -- a
    group or clause over no place, a ``max`` below ``min``, a duplicate clause name
    -- raises ``ValueError`` (``StructureError`` where the Rust builder refuses it)
    where it is built, never a verdict about the net.
    """

    def __init__(self) -> None:
        _require_open_net()
        self._inner = _ext.OpenNetContractBuilder()

    def initial_marking(self, marking: Mapping[PlaceLike, int]) -> "OpenNetContractBuilder":
        """Replaces the tokens the subnet holds before anything arrives: its own
        resources and any shared pool it borrows from. Dict order is the order a
        port trace lists them in."""
        self._inner = self._inner.initial_marking(
            [(_coerce_place_name(p), n) for p, n in marking.items()]
        )
        return self

    def initial_tokens(self, place: PlaceLike, count: int) -> "OpenNetContractBuilder":
        """Sets the tokens ``place`` holds before anything arrives; ``0`` removes it."""
        self._inner = self._inner.initial_tokens(_coerce_place_name(place), count)
        return self

    def arrive(self, count: int, *places: PlaceLike) -> "OpenNetContractBuilder":
        """The environment delivers exactly ``count`` tokens, each onto one of
        ``places``, at any point of the run."""
        return self.arrive_between(count, count, *places)

    def arrive_at_most(self, max: int, *places: PlaceLike) -> "OpenNetContractBuilder":
        """The environment delivers at most ``max`` tokens, possibly none.
        ``arrive_at_most(1, halt)`` is "never or once"."""
        return self.arrive_between(0, max, *places)

    def arrive_between(self, min: int, max: int, *places: PlaceLike) -> "OpenNetContractBuilder":
        """The environment delivers between ``min`` and ``max`` tokens in total.
        Both bounds are finite: each is the runtime cap as well as the width of the
        claim."""
        self._inner = self._inner.arrive_between(min, max, _place_names(places))
        return self

    def expect(self, name: str, count: int, *places: PlaceLike) -> "OpenNetContractBuilder":
        """At every quiescent marking, exactly ``count`` tokens across ``places``."""
        return self.expect_between(name, count, count, *places)

    def expect_between(
        self, name: str, min: int, max: int | float, *places: PlaceLike
    ) -> "OpenNetContractBuilder":
        """At every quiescent marking, between ``min`` and ``max`` tokens across
        ``places``; ``max`` may be ``math.inf``. A marked terminal waives ``min``,
        never ``max``."""
        self._inner = self._inner.expect_between(name, min, max, _place_names(places))
        return self

    def rest(self, *places: PlaceLike) -> "OpenNetContractBuilder":
        """Places that may hold any number of tokens at quiescence."""
        self._inner = self._inner.rest(_place_names(places))
        return self

    def terminal(self, marker: PlaceLike, *excused: PlaceLike) -> "OpenNetContractBuilder":
        """A designed terminal: while ``marker`` holds a token, lower bounds are
        waived and tokens may rest on ``excused``. Repeated calls for one marker
        accumulate."""
        self._inner = self._inner.terminal(_coerce_place_name(marker), _place_names(excused))
        return self

    def environment(self, *transitions: BuiltTransition) -> "OpenNetContractBuilder":
        """Transitions the environment fires: a neighbour that reacts to what the
        subnet sends. They join the closed net unchanged and are marked as
        environment steps in the port trace; a place only they touch is the
        environment's own and is never reported stranded. Their actions never run."""
        self._inner = self._inner.environment(list(transitions))
        return self

    def require_termination(self, required: bool) -> "OpenNetContractBuilder":
        """Whether every run must come to rest (default ``True``)."""
        self._inner = self._inner.require_termination(required)
        return self

    def build(self) -> OpenNetContract:
        return OpenNetContract(self._inner.build())


def verify_open_net(
    net: BuiltNet,
    contract: OpenNetContract,
    *,
    max_classes: int = 50_000,
    smt: bool = True,
    termination_timeout_ms: int = 60_000,
    timeout_ms: int = 60_000,
    linear_bound: bool = True,
    state_equation: bool = False,
    state_equation_phase: bool = True,
    firing_bound: bool = True,
    witness_depth: int = 8,
    semiflow_invariants: bool | Literal["auto"] = False,
    cancel: CancelToken | None = None,
    assume_no_reaping: bool = False,
    assume_atomic_firing: bool = False,
    mint_transitions: Iterable[BuiltTransition | str] | None = None,
) -> OpenNetResult:
    """Verifies ``net`` in isolation against ``contract`` ([VER-022]).

    The subnet is closed with the environment the contract describes, and the
    closed net's untimed state-class graph is enumerated within ``max_classes``
    (``0`` skips it). When the graph closes the verdict is exact. When it does not,
    a violation among the explored classes is still real, and the rest goes to the
    SMT pipeline unless ``smt`` is ``False``: one query per part of the contract,
    and termination by the firing bound of VER-019 within
    ``termination_timeout_ms``. ``timeout_ms`` and the phase toggles configure each
    of those queries exactly as they configure :func:`verify`: ``witness_depth``
    (default ``8``, VER-025) is the depth of the bounded witness phase ahead of each
    query's fixpoint query, ``0`` disables it, and a negative depth raises
    ``ValueError``.

    ``result.verdict`` is ``"proven"`` when, in every run of the environment the
    contract assumes, every quiescent marking meets the contract and (unless
    termination is waived) every run comes to rest. The claim is untimed,
    priority-blind and value-blind. ``"violated"`` lists every broken part in
    ``result.violations``, each with a firing sequence and a port trace;
    ``"unknown"`` says in ``result.reason`` which parts neither route decided.
    ``result.report`` is the full text, byte-identical to Rust's; Java and
    TypeScript write the same text except the ``ctx.flush()`` line of a split
    verdict, since their actions have no ``flush``.

    ``cancel`` (VER-013) is a :class:`CancelToken`: the graph build, every SMT query
    and the termination ranking honour it, and a part it leaves undecided reports
    ``verification cancelled during <phase>``.

    ``assume_no_reaping`` (TIME-013, default ``False``) reads quiescence strictly,
    as :func:`verify` does with it: by default a marking where only ``deadline`` /
    ``window`` transitions are enabled counts as quiescent on both routes.
    ``assume_atomic_firing`` (VER-004, default ``False``) reads every firing as one
    step on both routes, as :func:`verify` does with it. By default a transition
    whose output another tests with an inhibitor, reset or drain, or that marks a
    terminal place (EXEC-042, which inhibits every transition), is verified as a
    start and a completion step on both routes.

    ``mint_transitions`` (NU-010) declares the transitions the ν routes may read as
    minting a fresh name, as :func:`verify` takes it. A name that is no transition of
    ``net`` makes the verdict ``unknown`` with that reason before either route runs.

    Raises ``StructureError`` when the net violates CORE-043 or the closure's names
    collide with the net's.
    """
    _require_open_net()
    if not isinstance(contract, OpenNetContract):
        raise TypeError("expected an OpenNetContract; call .build() on the builder first")
    return _ext.verify_open_net(
        _coerce_net(net),
        contract._inner,
        max_classes=max_classes,
        smt=smt,
        termination_timeout_ms=termination_timeout_ms,
        timeout_ms=timeout_ms,
        linear_bound=linear_bound,
        state_equation=state_equation,
        state_equation_phase=state_equation_phase,
        firing_bound=firing_bound,
        witness_depth=witness_depth,
        semiflow_invariants=semiflow_invariants,
        cancel=cancel,
        assume_no_reaping=assume_no_reaping,
        assume_atomic_firing=assume_atomic_firing,
        mint_transitions=_coerce_transitions("mint_transitions", mint_transitions),
    )


__all__ = [
    "ContractViolation",
    "OpenNetContract",
    "OpenNetContractBuilder",
    "OpenNetResult",
    "PortStep",
    "EnvironmentAnalysisMode",
    "PropertyResult",
    "RouteAttempt",
    "SmtProperty",
    "SubnetVerificationResult",
    "VerificationHarness",
    "VerificationResult",
    "CancelToken",
    "StateSpaceCache",
    "always_available",
    "arrivals",
    "bounded",
    "branch_place_bound",
    "deadlock_free",
    "terminates_at_sink",
    "ignore",
    "joined_or_dead_lettered",
    "mutual_exclusion",
    "name_aligned",
    "place_bound",
    "quiescent_count",
    "quiescent_name_aligned",
    "unreachable",
    "verify",
    "verify_open_net",
    "verify_subnet",
    "encode_smt_scripts",
    "z3_available",
]
