"""Type stubs for libpetri.verification."""

from __future__ import annotations

from collections.abc import Callable, Iterable, Mapping
from typing import Any, Literal, TypeAlias, overload

from . import _libpetri as _ext
from .model import BuiltNet, BuiltSubnetDef, BuiltTransition, Place, PlaceLike

SmtProperty: TypeAlias = _ext.SmtProperty
VerificationResult: TypeAlias = _ext.VerificationResult
RouteAttempt: TypeAlias = _ext.RouteAttempt
PropertyResult: TypeAlias = _ext.PropertyResult
SubnetVerificationResult: TypeAlias = _ext.SubnetVerificationResult
StateSpaceCache: TypeAlias = _ext.StateSpaceCache
CancelToken: TypeAlias = _ext.CancelToken
EnvironmentAnalysisMode: TypeAlias = _ext.EnvironmentAnalysisMode
OpenNetResult: TypeAlias = _ext.OpenNetResult
ContractViolation: TypeAlias = _ext.ContractViolation
PortStep: TypeAlias = _ext.PortStep

# `Mapping` is invariant in its key, so `Mapping[PlaceLike, V]` alone would reject a
# `dict[str, V]` or `dict[Place, V]` held in a variable.
_PlaceCounts: TypeAlias = Mapping[str, int] | Mapping[Place, int] | Mapping[PlaceLike, int]
_PlaceSets: TypeAlias = (
    Mapping[str, Iterable[PlaceLike]]
    | Mapping[Place, Iterable[PlaceLike]]
    | Mapping[PlaceLike, Iterable[PlaceLike]]
)

class VerificationHarness:
    def __init__(self) -> None: ...
    def input(
        self, port_name: str, supplier: Callable[[], Any]
    ) -> VerificationHarness: ...
    def property(self, property: SmtProperty) -> VerificationHarness: ...
    @classmethod
    def from_properties(
        cls, properties: Iterable[SmtProperty]
    ) -> VerificationHarness: ...

def always_available() -> EnvironmentAnalysisMode: ...
def bounded(max_tokens: int) -> EnvironmentAnalysisMode:
    """At most ``max_tokens`` tokens resident in each environment place at a time
    (VER-006). The model is the executor only when no transition deposits into an
    environment place and the initial marking holds at most ``max_tokens`` on each
    one (AC3); ``verify`` answers unknown, naming the place, when either fails."""
@overload
def arrivals(max_tokens: int, /) -> EnvironmentAnalysisMode:
    """At most ``max_tokens`` tokens injected into each environment place over the
    whole run (VER-006): a net rewrite with ``env:optional[i]``,
    ``env:arrive?[i]:P`` and ``env:decline[i]``."""
@overload
def arrivals(min_tokens: int, max_tokens: int, /) -> EnvironmentAnalysisMode:
    """Between ``min_tokens`` and ``max_tokens`` tokens injected into each
    environment place over the whole run (VER-006), the first ``min_tokens``
    mandatory (``env:arrivals[i]``, ``env:arrive[i]:P``). ``arrivals(k, k)`` is
    exactly ``k``."""
@overload
def arrivals(min_tokens: int, /, *, max_tokens: int) -> EnvironmentAnalysisMode:
    """``arrivals(k, max_tokens=m)`` is ``arrivals(k, m)``."""
@overload
def arrivals(
    *, min_tokens: int = 0, max_tokens: int
) -> EnvironmentAnalysisMode: ...
def ignore() -> EnvironmentAnalysisMode: ...
def deadlock_free() -> SmtProperty: ...
def terminates_at_sink() -> SmtProperty: ...
def mutual_exclusion(places: Iterable[PlaceLike]) -> SmtProperty: ...
def place_bound(place: PlaceLike, bound: int) -> SmtProperty: ...
def unreachable(places: Iterable[PlaceLike]) -> SmtProperty: ...
def branch_place_bound(place: PlaceLike, bound: int) -> SmtProperty: ...
def joined_or_dead_lettered(pending: PlaceLike) -> SmtProperty: ...
def name_aligned(places: Iterable[PlaceLike]) -> SmtProperty:
    """The places of ``places`` together hold at most one distinct name, in every
    reachable marking (NU-055). Each must be coloured; decided only by Route B. An
    empty ``places`` raises ``ValueError``, a bare name ``TypeError``."""
def quiescent_name_aligned(places: Iterable[PlaceLike]) -> SmtProperty:
    """:func:`name_aligned`, read only in the reachable quiescent markings (NU-055).
    An empty ``places`` raises ``ValueError``, a bare name ``TypeError``."""
def quiescent_count(
    places: Iterable[PlaceLike],
    min: int,
    max: int | float,
    waived_by: Iterable[PlaceLike] | None = ...,
) -> SmtProperty:
    """Every quiescent marking holds between ``min`` and ``max`` tokens across
    ``places``, the lower bound waived while a ``waived_by`` place is marked
    (VER-002). ``max`` is ``math.inf`` for no upper bound."""
def verify(
    net: BuiltNet,
    property: SmtProperty,
    *,
    initial_marking: _PlaceCounts | None = ...,
    environment_places: Iterable[PlaceLike] | None = ...,
    environment_mode: EnvironmentAnalysisMode | None = ...,
    sink_places: Iterable[PlaceLike] | None = ...,
    budget_places: Iterable[PlaceLike] | None = ...,
    timeout_ms: int = ...,
    nu_max_classes: int | None = ...,
    fragment_mode: str | int | None = ...,
    carrier_places: Iterable[PlaceLike] | None = ...,
    mint_transitions: Iterable[BuiltTransition | str] | None = ...,
    priority_semantics: str | int | None = ...,
    certificate_check: bool = ...,
    counterexample_replay: bool = ...,
    semiflow_invariants: bool | Literal["auto"] = ...,
    sink_places_when: _PlaceSets | None = ...,
    linear_bound: bool = ...,
    state_equation: bool = ...,
    enumeration_max_classes: int | None = ...,
    partial_order_reduction: bool = ...,
    state_equation_phase: bool = ...,
    firing_bound: bool = ...,
    witness_depth: int = ...,
    state_space_cache: StateSpaceCache | None = ...,
    total_budget_ms: int | None = ...,
    timed_counterexample_check: bool = ...,
    cancel: CancelToken | None = ...,
    assume_no_reaping: bool = ...,
    assume_atomic_firing: bool = ...,
    rest_transitions: Iterable[BuiltTransition | str] | None = ...,
) -> VerificationResult:
    """``sink_places_when`` declares, in dict order, the places where a token may
    rest while its marker place holds a token (VER-014). ``linear_bound`` (default
    on) proves a reachability-safety property from one exactly re-checked linear
    state-equation bound before any fixpoint query (VER-015). ``state_equation``
    (default off) adds firing counters and the marking equation to the flat
    encoding (VER-016). ``enumeration_max_classes`` (``None`` keeps the engine
    default of 50 000) is the class
    budget of the bounded state-space enumeration route, which decides an untimed
    closed net exactly with no solver at all; ``0`` disables it (VER-017).
    ``partial_order_reduction`` (default ``True``) reduces that route by stubborn
    sets for the quiescence properties; every dead marking is kept (VER-024).
    ``semiflow_invariants="auto"`` unions the P-semiflows exactly when the
    null-space basis lost a law to the H1 guard (VER-007). ``state_equation_phase``
    (VER-018) and ``firing_bound`` (VER-019), both on by default, can decide the
    property before the fixpoint query; ``False`` forces the fixpoint path.
    ``witness_depth`` (default ``8``, VER-025) is the depth of the bounded witness
    phase directly before the flat fixpoint query: one query for a run of at most
    that many steps, environment injections among them, to a violation, reported
    ``"violated"`` and confirmed once it replays; no run is no proof, and the
    fixpoint query then decides. ``0`` disables the phase; a negative depth raises
    ``ValueError``.
    ``state_space_cache`` shares the enumeration route's state-class graph across
    queries on one net and initial marking (VER-017). The result names the
    deciding route in ``route`` (VER-003). ``total_budget_ms`` caps the whole
    call's wall clock (VER-013); ``timed_counterexample_check`` checks a
    ``"violated"`` on a timed net against the timed state-class graph, reported
    in ``counterexample_timing`` (VER-023). ``cancel`` is a :class:`CancelToken`
    whose ``cancel()`` stops the call from another thread, or from an asyncio task
    while the call runs in ``asyncio.to_thread`` / ``run_in_executor``; the
    result is then ``"unknown"`` with ``verification cancelled during <phase>``
    (VER-013). ``assume_no_reaping`` assumes an on-time executor (TIME-006,
    TIME-013): quiescence is read strictly, as if no ``deadline`` / ``window``
    transition were ever reaped, and Route B keeps every latest bound. By default a
    marking where only such transitions are enabled counts as quiescent (VER-002),
    and Route B drops the latest bound of every ``deadline``, ``window`` and
    ``exact`` transition. ``assume_atomic_firing`` (VER-004) reads every firing as
    one step; by default a transition whose output another tests with an
    inhibitor, reset or drain, or that marks a terminal place, is verified as a
    start and ``complete:<name>``. A :func:`quiescent_count` with a lower bound on a
    net with a terminal place that does not waive it also splits every transition
    depositing into a counted or waiver place (EXEC-042), and
    ``priority_semantics="conflict"`` splits every pruning transition and its
    feeders, or turns itself off with a report note when one cannot be split.
    ``mint_transitions`` (NU-010) declares the transitions (``Transition`` objects or
    names) whose action writes a freshly minted name (``ctx.fresh_name()``); the ν
    routes read a write as a fresh name only for a declared mint or a transition
    consuming a declared budget place. A name that is no transition of ``net``
    makes the verdict ``"unknown"``; a single string raises ``TypeError``.
    ``rest_transitions`` (VER-026) lists the
    transitions that model a step of the host: each fires only where the arcs enable no
    unlisted transition, and the verdict speaks for a host that waits for that."""
def verify_subnet(
    subnet: BuiltSubnetDef,
    harness: VerificationHarness | Iterable[SmtProperty],
    *,
    environment_mode: EnvironmentAnalysisMode | None = ...,
    timeout_ms: int | None = ...,
    total_budget_ms: int | None = ...,
    cancel: CancelToken | None = ...,
    sink_places: Iterable[PlaceLike] | None = ...,
    sink_places_when: _PlaceSets | None = ...,
    enumeration_max_classes: int | None = ...,
    partial_order_reduction: bool | None = ...,
    state_space_cache: StateSpaceCache | None = ...,
    budget_places: Iterable[PlaceLike] | None = ...,
    carrier_places: Iterable[PlaceLike] | None = ...,
    mint_transitions: Iterable[BuiltTransition | str] | None = ...,
    fragment_mode: str | int | None = ...,
    nu_max_classes: int | None = ...,
    priority_semantics: str | int | None = ...,
    timed_counterexample_check: bool | None = ...,
    assume_no_reaping: bool | None = ...,
    assume_atomic_firing: bool | None = ...,
    rest_transitions: Iterable[BuiltTransition | str] | None = ...,
) -> SubnetVerificationResult:
    """MOD-051. The keywords after ``environment_mode`` are forwarded to each
    per-property verification, so ``total_budget_ms`` caps each property's call, not
    the whole harness; place names are the synthetic net's (``sut/<place>``,
    ``harness_in_<port>``, ...). A ν subnet needs ``fragment_mode="extended"``, its
    ``carrier_places`` and its mints declared (``mint_transitions``, or a budget
    place the mint consumes): the ν routes read a write as a fresh name only for a
    declared mint (NU-010). ``mint_transitions`` takes the subnet's ``Transition``
    objects, each read as ``"sut/<its name>"``, or name strings spelled
    ``"sut/<transition>"``; a single string raises ``TypeError``.
    ``rest_transitions`` (VER-026) takes its transitions the same way."""
def encode_smt_scripts(
    net: BuiltNet,
    property: SmtProperty,
    *,
    initial_marking: _PlaceCounts | None = ...,
    environment_places: Iterable[PlaceLike] | None = ...,
    environment_mode: EnvironmentAnalysisMode | None = ...,
    sink_places: Iterable[PlaceLike] | None = ...,
    budget_places: Iterable[PlaceLike] | None = ...,
    fragment_mode: str | int | None = ...,
    carrier_places: Iterable[PlaceLike] | None = ...,
    mint_transitions: Iterable[BuiltTransition | str] | None = ...,
    counterexample_replay: bool = ...,
    semiflow_invariants: bool | Literal["auto"] = ...,
    sink_places_when: _PlaceSets | None = ...,
    linear_bound: bool = ...,
    state_equation: bool = ...,
    state_equation_phase: bool = ...,
    witness_depth: int = ...,
    assume_no_reaping: bool = ...,
    assume_atomic_firing: bool = ...,
    rest_transitions: Iterable[BuiltTransition | str] | None = ...,
) -> dict[str, str | bool | None]:
    """Returns ``horn``, ``certificate``, ``coloured``, ``bound`` -- the linear
    state-equation bound query, present exactly when :func:`verify` would send it
    (VER-015) -- ``state_equation``, the first query of the VER-018 phase, present
    exactly where that phase runs, and ``witness``, the query of the VER-025 bounded
    witness phase, present exactly where that phase runs. ``sink_places_when``
    (VER-014), ``linear_bound`` (VER-015; ``False`` returns ``bound: None``),
    ``state_equation`` (VER-016's counters in ``horn``), ``state_equation_phase``
    (VER-018; ``False`` returns ``state_equation: None``) and ``witness_depth``
    (VER-025; the depth of ``witness``, ``0`` returns ``witness: None``, a negative
    depth raises ``ValueError``) shape the scripts as they do for :func:`verify`.
    ``assume_no_reaping`` (TIME-013) keeps the ``deadline`` / ``window``
    transitions in a quiescence clause, which leaves them out by default;
    ``assume_atomic_firing`` (VER-004) encodes the net without the in-flight split.
    ``mint_transitions`` (NU-010) declares the mints as :func:`verify` takes them; a
    name that is no transition of ``net`` raises ``ValueError``.
    ``rest_transitions`` (VER-026) guards the listed
    transitions; a list no route answers for raises ``StructureError``."""
def split_in_flight(
    net: BuiltNet,
    *,
    coloured_places: Iterable[PlaceLike] | None = ...,
    environment_transitions: Iterable[BuiltTransition | str] | None = ...,
) -> tuple[BuiltNet, list[str]]:
    """The net :func:`verify` reads ``net`` as when actions take time (VER-004), and the
    names of the transitions it split. ``ValueError`` where the split is refused."""
def z3_available() -> bool: ...

class OpenNetContract:
    def __init__(self, inner: _ext.OpenNetContract) -> None: ...
    @classmethod
    def builder(cls) -> OpenNetContractBuilder: ...
    def places(self) -> list[str]: ...
    def describe(self) -> list[str]: ...
    @property
    def requires_termination(self) -> bool: ...

class OpenNetContractBuilder:
    def __init__(self) -> None: ...
    def initial_marking(self, marking: _PlaceCounts) -> OpenNetContractBuilder: ...
    def initial_tokens(self, place: PlaceLike, count: int) -> OpenNetContractBuilder: ...
    def arrive(self, count: int, *places: PlaceLike) -> OpenNetContractBuilder: ...
    def arrive_at_most(self, max: int, *places: PlaceLike) -> OpenNetContractBuilder: ...
    def arrive_between(self, min: int, max: int, *places: PlaceLike) -> OpenNetContractBuilder: ...
    def expect(self, name: str, count: int, *places: PlaceLike) -> OpenNetContractBuilder: ...
    def expect_between(
        self, name: str, min: int, max: int | float, *places: PlaceLike
    ) -> OpenNetContractBuilder: ...
    def rest(self, *places: PlaceLike) -> OpenNetContractBuilder: ...
    def terminal(self, marker: PlaceLike, *excused: PlaceLike) -> OpenNetContractBuilder: ...
    def environment(self, *transitions: BuiltTransition) -> OpenNetContractBuilder: ...
    def require_termination(self, required: bool) -> OpenNetContractBuilder: ...
    def build(self) -> OpenNetContract: ...

def verify_open_net(
    net: BuiltNet,
    contract: OpenNetContract,
    *,
    max_classes: int = ...,
    smt: bool = ...,
    termination_timeout_ms: int = ...,
    timeout_ms: int = ...,
    linear_bound: bool = ...,
    state_equation: bool = ...,
    state_equation_phase: bool = ...,
    firing_bound: bool = ...,
    witness_depth: int = ...,
    semiflow_invariants: bool | Literal["auto"] = ...,
    cancel: CancelToken | None = ...,
    assume_no_reaping: bool = ...,
    assume_atomic_firing: bool = ...,
    mint_transitions: Iterable[BuiltTransition | str] | None = ...,
) -> OpenNetResult:
    """Verifies ``net`` in isolation against ``contract`` (VER-022): the closed
    net's untimed state-class graph within ``max_classes``, then, unless ``smt`` is
    ``False``, one SMT query per part of the contract, configured by the remaining
    keywords as :func:`verify` is: ``witness_depth`` (default ``8``, VER-025) is the
    depth of the bounded witness phase ahead of each query's fixpoint query, ``0``
    disables it, and a negative depth raises ``ValueError``. ``assume_atomic_firing`` (VER-004) reads every
    firing as one step on both routes; by default a transition whose output another
    tests with an inhibitor, reset or drain, or that marks a terminal place
    (EXEC-042), is verified as a start and a completion step. A ``mint_transitions``
    name that is no transition of ``net`` makes the verdict ``"unknown"`` before
    either route runs."""
