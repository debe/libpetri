"""libpetri — Python bindings for the Rust Coloured Time Petri Net engine.

Note on token typing: the Java, TypeScript, and Rust implementations enforce
``Place[T]`` token types at compile time. The Python binding stores tokens as
``Py<PyAny>`` across the FFI boundary — net *structure* (arcs, transitions,
composition) is still validated, but token *runtime types* are not. A place
named ``"order"`` will accept dicts, integers, or strings interchangeably.
This is intentional: Python has no static generics across the FFI. If you need
type discipline, validate at your boundary (Pydantic, dataclasses, ``isinstance``)
and only put validated values into markings.
"""

from __future__ import annotations

from importlib.metadata import PackageNotFoundError, version

from . import _libpetri
from .asyncio_helpers import action_gather, action_on_loop, action_to_thread
from .debug import DebugProtocolHandler, SessionSummary, require_debug
from .events import EventStoreProtocol, InMemoryEventStore, NetEvent
from .export import DotConfig, RankDir, dot_export

if _libpetri.HAS_TOKIO:
    from .events import EventStream, EventSubscription

if _libpetri.HAS_ARCHIVE:
    from .archive import (
        ComputedState,
        MarkingCache,
        SessionArchive,
        SessionArchiveReader,
        SessionArchiveWriter,
    )
from .model import (
    BuiltNet,
    BuiltSubnetDef,
    BuiltTransition,
    BuiltinAction,
    Channel,
    fork,
    passthrough,
    InputSpec,
    Instance,
    Interface,
    InterfaceBuilder,
    BuiltInterface,
    InhibitorArc,
    MatchSpec,
    Net,
    NetBuilder,
    OutputSpec,
    Place,
    PlaceLike,
    Port,
    ReadArc,
    ResetArc,
    SubnetDef,
    SubnetDefBuilder,
    SubnetInstance,
    Timing,
    Transition,
    TransitionBuilder,
    TransitionContext,
    all_tokens,
    and_,
    and_outputs,
    at_least,
    deadline,
    delayed,
    exact,
    exactly,
    forward_input,
    immediate,
    inhibitor,
    match_spec,
    one,
    out,
    out_place,
    read,
    reset,
    timeout,
    window,
    xor,
    xor_outputs,
)
from .runtime import (
    CompiledNet,
    ExecutorHandle,
    ExecutorOptions,
    ManualClock,
    MarkingView,
    SnapshotResult,
    SteppedClock,
    compile,
    run_async,
    run_sync,
    start_async,
)
from .verification import (
    CancelToken,
    ContractViolation,
    EnvironmentAnalysisMode,
    OpenNetContract,
    OpenNetContractBuilder,
    OpenNetResult,
    PortStep,
    PropertyResult,
    RouteAttempt,
    SmtProperty,
    StateSpaceCache,
    SubnetVerificationResult,
    VerificationHarness,
    VerificationResult,
    always_available,
    arrivals,
    bounded,
    branch_place_bound,
    deadlock_free,
    terminates_at_sink,
    ignore,
    joined_or_dead_lettered,
    mutual_exclusion,
    name_aligned,
    place_bound,
    quiescent_count,
    quiescent_name_aligned,
    unreachable,
    encode_smt_scripts,
    split_in_flight,
    verify,
    verify_open_net,
    verify_subnet,
    z3_available,
)

CallbackError = _libpetri.CallbackError
LibpetriError = _libpetri.LibpetriError
StructureError = _libpetri.StructureError

HAS_TOKIO = bool(_libpetri.HAS_TOKIO)
# Compile feature only: the wheel carries the SMT surface. Whether a ``z3``
# executable is actually available is :func:`z3_available` (VER-013).
HAS_Z3 = bool(_libpetri.HAS_Z3)
HAS_DEBUG = bool(_libpetri.HAS_DEBUG)
HAS_ARCHIVE = bool(_libpetri.HAS_ARCHIVE)

try:
    __version__ = version("libpetri")
except PackageNotFoundError:
    __version__ = "0+local"

__all__ = [
    "__version__",
    "BuiltinAction",
    "CallbackError",
    "Channel",
    "fork",
    "passthrough",
    "CompiledNet",
    "ContractViolation",
    "DebugProtocolHandler",
    "DotConfig",
    "EnvironmentAnalysisMode",
    "ExecutorHandle",
    "ExecutorOptions",
    "HAS_ARCHIVE",
    "HAS_DEBUG",
    "HAS_TOKIO",
    "HAS_Z3",
    "EventStoreProtocol",
    "InMemoryEventStore",
    "InputSpec",
    "InhibitorArc",
    "MatchSpec",
    "match_spec",
    "Instance",
    "Interface",
    "InterfaceBuilder",
    "BuiltInterface",
    "LibpetriError",
    "ManualClock",
    "MarkingView",
    "SnapshotResult",
    "SteppedClock",
    "Net",
    "NetBuilder",
    "NetEvent",
    "OpenNetContract",
    "OpenNetContractBuilder",
    "OpenNetResult",
    "OutputSpec",
    "Place",
    "PlaceLike",
    "Port",
    "PortStep",
    "PropertyResult",
    "RankDir",
    "ReadArc",
    "ResetArc",
    "RouteAttempt",
    "SessionSummary",
    "SmtProperty",
    "StateSpaceCache",
    "CancelToken",
    "StructureError",
    "SubnetDef",
    "SubnetDefBuilder",
    "SubnetInstance",
    "SubnetVerificationResult",
    "Timing",
    "Transition",
    "TransitionBuilder",
    "TransitionContext",
    "VerificationHarness",
    "VerificationResult",
    "action_gather",
    "action_on_loop",
    "action_to_thread",
    "all_tokens",
    "always_available",
    "arrivals",
    "and_",
    "and_outputs",
    "at_least",
    "bounded",
    "branch_place_bound",
    "compile",
    "deadlock_free",
    "terminates_at_sink",
    "deadline",
    "delayed",
    "dot_export",
    "exact",
    "exactly",
    "forward_input",
    "ignore",
    "immediate",
    "inhibitor",
    "joined_or_dead_lettered",
    "mutual_exclusion",
    "name_aligned",
    "one",
    "out",
    "out_place",
    "place_bound",
    "quiescent_count",
    "quiescent_name_aligned",
    "read",
    "require_debug",
    "reset",
    "run_async",
    "run_sync",
    "start_async",
    "timeout",
    "unreachable",
    "verify",
    "verify_open_net",
    "verify_subnet",
    "encode_smt_scripts",
    "split_in_flight",
    "z3_available",
    "window",
    "xor",
    "xor_outputs",
    "BuiltNet",
    "BuiltSubnetDef",
    "BuiltTransition",
]

if HAS_ARCHIVE:
    __all__.extend(
        [
            "ComputedState",
            "MarkingCache",
            "SessionArchive",
            "SessionArchiveReader",
            "SessionArchiveWriter",
        ]
    )

if HAS_TOKIO:
    __all__.extend(["EventStream", "EventSubscription"])
