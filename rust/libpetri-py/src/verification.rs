//! SMT verification bindings.

use std::sync::Arc;

use libpetri::verification::environment::EnvironmentAnalysisMode;
use libpetri::verification::harness::{SubnetVerifyExt, SubnetVerifyOptions, VerificationHarness};
use libpetri::verification::marking_state::MarkingState;
use libpetri::verification::property::SmtProperty;
use libpetri::verification::result::{RouteAttempt, Verdict, VerificationResult, VerificationRoute};
#[cfg(feature = "z3")]
use libpetri::verification::smt_verifier::SemiflowMode;
use libpetri::verification::state_space_cache::StateSpaceCache;
use pyo3::exceptions::{PyTypeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::PyDict;
use pyo3::wrap_pyfunction;

use crate::error::panic_to_py;
use crate::model::{PyPetriNet, PySubnetDef};
#[cfg(feature = "z3")]
use crate::value::erased_from_py;

/// A marking's places with their counts, in the order `MarkingState::places` lists them:
/// first-mention order for a built marking, code-point order for a derived one.
pub(crate) fn marking_entries(marking: &MarkingState) -> Vec<(String, usize)> {
    marking.places().map(|(name, count)| (name.to_string(), count)).collect()
}

/// A dict in the order of `entries`, which a `HashMap` would not keep.
pub(crate) fn marking_dict(py: Python<'_>, entries: &[(String, usize)]) -> PyResult<Py<PyDict>> {
    let d = PyDict::new(py);
    for (name, count) in entries {
        d.set_item(name, count)?;
    }
    Ok(d.unbind())
}

/// An SMT property to verify against a net. Build via `deadlock_free`, `mutual_exclusion`, `place_bound`, `unreachable`.
#[pyclass(module = "_libpetri", name = "SmtProperty", from_py_object)]
#[derive(Clone)]
pub struct PySmtProperty {
    pub(crate) inner: SmtProperty,
}

#[pymethods]
impl PySmtProperty {
    /// Returns a human-readable description of the property.
    fn description(&self) -> String {
        self.inner.description()
    }
}

/// A caller-owned cache of the enumeration route's state space (VER-017). Pass it to
/// every `libpetri.verify(..., state_space_cache=cache)` on one net: the state-class graph
/// of a net and initial marking is built once, and a known truncation declines
/// without building. Safe to share across threads; parallel queries build once.
#[pyclass(module = "_libpetri", name = "StateSpaceCache", frozen)]
pub struct PyStateSpaceCache {
    inner: StateSpaceCache,
}

#[pymethods]
impl PyStateSpaceCache {
    #[new]
    fn new() -> Self {
        Self {
            inner: StateSpaceCache::new(),
        }
    }

    /// Drops every entry.
    fn clear(&self) {
        self.inner.clear();
    }

    /// How many state-class graphs this cache has built over its lifetime; a query
    /// answered from the cache builds none.
    #[getter]
    fn build_count(&self) -> usize {
        self.inner.build_count()
    }

    /// The number of entries: closed graphs and remembered truncations.
    fn __len__(&self) -> usize {
        self.inner.len()
    }

    fn __repr__(&self) -> String {
        format!(
            "StateSpaceCache(entries={}, builds={})",
            self.inner.len(),
            self.inner.build_count()
        )
    }
}

/// Cancels a running verification from outside it (VER-013). Keep the token, pass it
/// as `verify(..., cancel=token)` or `verify_subnet(..., cancel=token)`, and call
/// `cancel()` from any other thread: the verification runs with the GIL released,
/// so it blocks its own thread. An asyncio task can cancel it only while the call
/// runs off the event loop (`asyncio.to_thread` / `loop.run_in_executor`). A running
/// z3 process is killed at once, and the result is `"unknown"`
/// with the reason `verification cancelled during <phase>`. A token stays cancelled;
/// a call handed one that already is returns at once. It wraps the Rust
/// `CancelToken`, so clones share one flag.
#[pyclass(module = "_libpetri", name = "CancelToken", frozen)]
pub struct PyCancelToken {
    pub(crate) inner: libpetri::verification::CancelToken,
}

#[pymethods]
impl PyCancelToken {
    #[new]
    fn new() -> Self {
        Self { inner: libpetri::verification::CancelToken::new() }
    }

    /// Cancels every verification this token was handed. Idempotent.
    fn cancel(&self) {
        self.inner.cancel();
    }

    /// Whether `cancel()` has been called.
    fn is_cancelled(&self) -> bool {
        self.inner.is_cancelled()
    }

    fn __repr__(&self) -> String {
        format!("CancelToken(cancelled={})", if self.inner.is_cancelled() { "True" } else { "False" })
    }
}

/// Outcome of an SMT verification run. Inspect `verdict` (`"proven"` / `"violated"` / `"unknown"`), and if violated, `counterexample_trace` / `counterexample_transitions` plus `counterexample_confirmed`.
#[pyclass(module = "_libpetri", name = "VerificationResult", from_py_object)]
#[derive(Clone)]
pub struct PyVerificationResult {
    verdict: String,
    route: String,
    method: Option<String>,
    reason: Option<String>,
    report: String,
    discovered_invariants: Vec<String>,
    counterexample_transitions: Vec<String>,
    counterexample_trace: Vec<Vec<(String, usize)>>,
    counterexample_confirmed: Option<bool>,
    counterexample_timing: Option<String>,
    elapsed_ms: u64,
    places: usize,
    transitions: usize,
    invariants_found: usize,
    structural_result: String,
    attempts: Vec<PyRouteAttempt>,
    by_name: bool,
}

/// VER-003 AC4: a route as the string every implementation reports it under.
fn route_str(route: VerificationRoute) -> &'static str {
    match route {
        VerificationRoute::Smt => "smt",
        VerificationRoute::Enumeration => "enumeration",
        VerificationRoute::NuScg => "nu-scg",
        VerificationRoute::Structural => "structural",
        VerificationRoute::Unavailable => "unavailable",
    }
}

/// One phase of the verifier's dispatch that ran (VER-003): its step name (`phase`),
/// the route it belongs to, what became of it (`outcome`: `"decided"`, `"declined"`,
/// `"truncated"`, `"stopped"`, `"unknown"` or `"refused"`), why, and, where they apply,
/// the configured limit it reached (`(name, value)`), a transition and a place.
/// `by_name` is true when the phase reads names exactly (Route B, or the fixpoint
/// query on the name-coloured encoding, NU-053). Canonical definition:
/// `libpetri_verification::result::RouteAttempt`.
#[pyclass(module = "_libpetri", name = "RouteAttempt", frozen, skip_from_py_object)]
#[derive(Clone)]
pub struct PyRouteAttempt {
    phase: String,
    route: String,
    outcome: String,
    reason: String,
    limit: Option<(String, u64)>,
    transition: Option<String>,
    place: Option<String>,
    by_name: bool,
}

impl PyRouteAttempt {
    fn from_rust(attempt: &RouteAttempt) -> Self {
        Self {
            phase: attempt.phase.clone(),
            route: route_str(attempt.route).to_string(),
            outcome: attempt.outcome.as_str().to_string(),
            reason: attempt.reason.clone(),
            limit: attempt.limit.as_ref().map(|l| (l.name.clone(), l.value)),
            transition: attempt.transition.clone(),
            place: attempt.place.clone(),
            by_name: attempt.by_name,
        }
    }
}

#[pymethods]
impl PyRouteAttempt {
    #[getter] fn phase(&self) -> String { self.phase.clone() }
    #[getter] fn route(&self) -> String { self.route.clone() }
    #[getter] fn outcome(&self) -> String { self.outcome.clone() }
    #[getter] fn reason(&self) -> String { self.reason.clone() }
    /// The configured limit the phase reached, as `(name, value)`: `nu_max_classes`,
    /// `enumeration_max_classes`, `timeout_ms`, `total_budget_ms` or `witness_depth`.
    #[getter] fn limit(&self) -> Option<(String, u64)> { self.limit.clone() }
    #[getter] fn transition(&self) -> Option<String> { self.transition.clone() }
    #[getter] fn place(&self) -> Option<String> { self.place.clone() }
    #[getter] fn by_name(&self) -> bool { self.by_name }

    fn __repr__(&self) -> String {
        // Step names, outcomes and routes hold no quote.
        format!("RouteAttempt(phase='{}', outcome='{}', route='{}')", self.phase, self.outcome, self.route)
    }
}

impl PyVerificationResult {
    fn from_rust(result: VerificationResult) -> Self {
        let by_name = result.by_name();
        let attempts = result.attempts.iter().map(PyRouteAttempt::from_rust).collect();
        let (verdict, method, reason) = match result.verdict {
            Verdict::Proven {
                method,
                inductive_invariant: _,
            } => ("proven".to_string(), Some(method), None),
            Verdict::Violated => ("violated".to_string(), None, None),
            Verdict::Unknown { reason } => ("unknown".to_string(), None, Some(reason)),
        };

        let counterexample_trace = result.counterexample_trace.iter().map(marking_entries).collect();

        Self {
            verdict,
            route: route_str(result.route).to_string(),
            method,
            reason,
            report: result.report,
            discovered_invariants: result.discovered_invariants,
            counterexample_transitions: result.counterexample_transitions,
            counterexample_trace,
            counterexample_confirmed: result.counterexample_confirmed,
            // VER-003: spelled as TypeScript spells it, like `route`.
            counterexample_timing: result.counterexample_timing.map(|t| t.as_str().to_string()),
            elapsed_ms: result.elapsed_ms,
            places: result.statistics.places,
            transitions: result.statistics.transitions,
            invariants_found: result.statistics.invariants_found,
            structural_result: result.statistics.structural_result,
            attempts,
            by_name,
        }
    }

    #[cfg(not(feature = "z3"))]
    fn unknown(reason: impl Into<String>) -> Self {
        let reason = reason.into();
        Self {
            verdict: "unknown".to_string(),
            // No route ran at all (VER-003): the wheel carries no SMT surface.
            route: "unavailable".to_string(),
            method: None,
            attempts: vec![PyRouteAttempt {
                phase: "net preparation".to_string(),
                route: "unavailable".to_string(),
                outcome: "refused".to_string(),
                reason: reason.clone(),
                limit: None,
                transition: None,
                place: None,
                by_name: false,
            }],
            by_name: false,
            reason: Some(reason),
            report: String::new(),
            discovered_invariants: Vec::new(),
            counterexample_transitions: Vec::new(),
            counterexample_trace: Vec::new(),
            counterexample_confirmed: None,
            counterexample_timing: None,
            elapsed_ms: 0,
            places: 0,
            transitions: 0,
            invariants_found: 0,
            structural_result: String::new(),
        }
    }
}

#[pymethods]
impl PyVerificationResult {
    #[getter] fn verdict(&self) -> String { self.verdict.clone() }
    /// Which route decided this verdict (VER-003 AC4): `"smt"`, `"enumeration"`
    /// (VER-017), `"nu-scg"` (Route B), `"structural"` (Commoner's theorem or the
    /// VER-015 linear bound), or `"unavailable"` (no route could run). Read it
    /// before concluding anything from an EMPTY invariant list: off the `"smt"`
    /// route that means "not computed", never "the net has none".
    #[getter] fn route(&self) -> String { self.route.clone() }
    #[getter] fn method(&self) -> Option<String> { self.method.clone() }
    #[getter] fn reason(&self) -> Option<String> { self.reason.clone() }
    #[getter] fn report(&self) -> String { self.report.clone() }
    #[getter] fn discovered_invariants(&self) -> Vec<String> { self.discovered_invariants.clone() }
    #[getter] fn counterexample_transitions(&self) -> Vec<String> { self.counterexample_transitions.clone() }
    /// Each marking as a dict in the order the Rust marking lists its places.
    #[getter]
    fn counterexample_trace(&self, py: Python<'_>) -> PyResult<Vec<Py<PyDict>>> {
        self.counterexample_trace.iter().map(|m| marking_dict(py, m)).collect()
    }
    /// Tri-state outcome of the abstract counterexample replay: `None` when it
    /// did not apply (disabled, a non-violated verdict, or a coloured / Route B
    /// / structural path), `False` when it applied without confirming — either
    /// inconclusively (the verdict stays `"violated"`) or by refuting the trace
    /// outright (the verdict is downgraded to `"unknown"`) — and `True` when it
    /// chained M0 to a violating state. Canonical definition:
    /// `libpetri_verification::result::VerificationResult::counterexample_confirmed`.
    #[getter] fn counterexample_confirmed(&self) -> Option<bool> { self.counterexample_confirmed }
    /// What a `"violated"` counterexample means for the TIMED net (VER-003):
    /// `None` unless the verdict is `"violated"`, else one of `"untimed-net"`,
    /// `"untimed-abstraction"`, `"timed-exact"`, `"timed-confirmed"`,
    /// `"spurious-under-timing"`, `"timed-undecided"`. Never changes a verdict.
    /// Canonical definition:
    /// `libpetri_verification::result::VerificationResult::counterexample_timing`.
    #[getter] fn counterexample_timing(&self) -> Option<String> { self.counterexample_timing.clone() }
    #[getter] fn elapsed_ms(&self) -> u64 { self.elapsed_ms }
    #[getter] fn places(&self) -> usize { self.places }
    #[getter] fn transitions(&self) -> usize { self.transitions }
    #[getter] fn invariants_found(&self) -> usize { self.invariants_found }
    #[getter] fn structural_result(&self) -> String { self.structural_result.clone() }
    /// Every phase that ran, in the order they started (VER-003). Never empty;
    /// exactly one is `"decided"` when the verdict is `"proven"` or `"violated"`, on
    /// this result's `route`, and none when it is `"unknown"`.
    #[getter] fn attempts(&self) -> Vec<PyRouteAttempt> { self.attempts.clone() }
    /// `True` exactly when the deciding attempt reads names exactly: Route B, or the
    /// fixpoint query on the name-coloured encoding (VER-003, NU-053).
    #[getter] fn by_name(&self) -> bool { self.by_name }

    /// `True` if the verdict is `"proven"`.
    fn is_proven(&self) -> bool { self.verdict == "proven" }
    /// `True` if the verdict is `"violated"` (a counterexample is available).
    fn is_violated(&self) -> bool { self.verdict == "violated" }
}

/// A property paired with the verification outcome for that property.
#[pyclass(module = "_libpetri", name = "PropertyResult", from_py_object)]
#[derive(Clone)]
pub struct PyPropertyResult {
    property: PySmtProperty,
    result: PyVerificationResult,
}

#[pymethods]
impl PyPropertyResult {
    #[getter] fn property(&self) -> PySmtProperty { self.property.clone() }
    #[getter] fn result(&self) -> PyVerificationResult { self.result.clone() }
}

/// Result of verifying a subnet under a harness: the synthetic net used and per-property outcomes.
#[pyclass(module = "_libpetri", name = "SubnetVerificationResult", from_py_object)]
#[derive(Clone)]
pub struct PySubnetVerificationResult {
    synthetic_net: PyPetriNet,
    property_results: Vec<PyPropertyResult>,
}

#[pymethods]
impl PySubnetVerificationResult {
    /// The closed net the verifier actually checked (subnet + harness wiring).
    fn synthetic_net(&self) -> PyPetriNet { self.synthetic_net.clone() }
    /// One entry per property supplied to the harness.
    fn property_results(&self) -> Vec<PyPropertyResult> { self.property_results.clone() }
    /// `True` if every property was proven.
    fn all_proven(&self) -> bool { self.property_results.iter().all(|e| e.result.is_proven()) }
    /// `True` if any property was violated.
    fn any_violated(&self) -> bool { self.property_results.iter().any(|e| e.result.is_violated()) }
}

/// Builder for subnet verification: wires port suppliers and properties, then `verify_subnet` runs the check.
#[pyclass(module = "_libpetri", name = "VerificationHarness")]
pub struct PyVerificationHarness {
    inputs: Vec<(String, Py<PyAny>)>,
    properties: Vec<SmtProperty>,
}

#[pymethods]
impl PyVerificationHarness {
    /// Starts an empty harness.
    #[new]
    fn new() -> Self {
        Self { inputs: Vec::new(), properties: Vec::new() }
    }

    /// Wires a token supplier (zero-arg callable) to an input port. Called
    /// once per simulated event during verification.
    fn input(slf: Py<Self>, py: Python<'_>, port_name: String, supplier: Py<PyAny>) -> PyResult<Py<Self>> {
        if !supplier.bind(py).is_callable() {
            return Err(PyTypeError::new_err("verification input supplier must be callable"));
        }
        { let mut this = slf.borrow_mut(py); this.inputs.push((port_name, supplier)); }
        Ok(slf)
    }

    /// Adds a property to verify.
    fn property(slf: Py<Self>, py: Python<'_>, property: &PySmtProperty) -> PyResult<Py<Self>> {
        { let mut this = slf.borrow_mut(py); this.properties.push(property.inner.clone()); }
        Ok(slf)
    }

}

/// How environment places are modeled during SMT verification (VER-006). Build via
/// `always_available`, `bounded`, `arrivals`, or `ignore`. `AlwaysAvailable` lets the
/// outside world inject env tokens without limit (broadest reachability), `Bounded(k)`
/// caps the tokens resident in an env place at `k` (refilled forever), `Arrivals(k)`
/// caps the total injected into each env place over the run at `k` (`arrivals(min, max)`
/// also makes the first `min` mandatory), and `Ignore`
/// treats env places as ordinary (no injection — a `proven` verdict is then downgraded
/// to `unknown` to avoid vacuity).
#[pyclass(module = "_libpetri", name = "EnvironmentAnalysisMode", from_py_object)]
#[derive(Clone)]
pub struct PyEnvironmentAnalysisMode {
    pub(crate) inner: EnvironmentAnalysisMode,
}

#[pymethods]
impl PyEnvironmentAnalysisMode {
    fn __repr__(&self) -> String {
        match &self.inner {
            EnvironmentAnalysisMode::AlwaysAvailable => "EnvironmentAnalysisMode.always_available()".to_string(),
            EnvironmentAnalysisMode::Bounded { max_tokens } => {
                format!("EnvironmentAnalysisMode.bounded({max_tokens})")
            }
            EnvironmentAnalysisMode::Ignore => "EnvironmentAnalysisMode.ignore()".to_string(),
            EnvironmentAnalysisMode::Arrivals { max_tokens } => {
                format!("EnvironmentAnalysisMode.arrivals({max_tokens})")
            }
            EnvironmentAnalysisMode::ArrivalsBetween { min_tokens, max_tokens } => {
                format!("EnvironmentAnalysisMode.arrivals({min_tokens}, {max_tokens})")
            }
            other => format!("EnvironmentAnalysisMode({other:?})"),
        }
    }
}

/// Environment mode: the outside world may inject env tokens without bound
/// (broadest reachability — the recommended mode for reactive nets).
#[pyfunction(name = "always_available")]
fn py_always_available() -> PyEnvironmentAnalysisMode {
    PyEnvironmentAnalysisMode { inner: EnvironmentAnalysisMode::AlwaysAvailable }
}

/// Environment mode: at most `max_tokens` tokens resident in an env place at a time,
/// refilled forever — so each firing may draw at most `max_tokens` from it, but the
/// total over a run is unbounded. For a total, see `arrivals`.
#[pyfunction(name = "bounded")]
fn py_environment_bounded(max_tokens: usize) -> PyEnvironmentAnalysisMode {
    PyEnvironmentAnalysisMode { inner: EnvironmentAnalysisMode::Bounded { max_tokens } }
}

/// Environment mode (VER-006): at most `max_tokens` tokens injected into each env
/// place over the whole run. The verifier closes the net before any route: the
/// `i`-th registered env place `P` gets a source `env:optional[i]` holding
/// `max_tokens`, an injection transition `env:arrive?[i]:P` and `env:decline[i]`,
/// which counterexample traces name.
#[pyfunction(name = "arrivals")]
fn py_environment_arrivals(max_tokens: usize) -> PyEnvironmentAnalysisMode {
    PyEnvironmentAnalysisMode { inner: EnvironmentAnalysisMode::Arrivals { max_tokens } }
}

/// Environment mode (VER-006): between `min_tokens` and `max_tokens` tokens injected
/// into each env place over the whole run. The first `min_tokens` are mandatory, from a
/// source `env:arrivals[i]` through `env:arrive[i]:P`; the rest optional, as for
/// `arrivals`. `arrivals_between(0, k)` is `arrivals(k)`.
#[pyfunction(name = "arrivals_between")]
fn py_environment_arrivals_between(
    min_tokens: usize,
    max_tokens: usize,
) -> PyResult<PyEnvironmentAnalysisMode> {
    if max_tokens < min_tokens {
        return Err(PyValueError::new_err(format!(
            "arrivals: needs min_tokens <= max_tokens, got {min_tokens}..{max_tokens} (VER-006)"
        )));
    }
    Ok(PyEnvironmentAnalysisMode {
        inner: libpetri::verification::environment::arrivals_between(min_tokens, max_tokens),
    })
}

/// Environment mode: env places are treated as ordinary (not modeled as injected).
#[pyfunction(name = "ignore")]
fn py_environment_ignore() -> PyEnvironmentAnalysisMode {
    PyEnvironmentAnalysisMode { inner: EnvironmentAnalysisMode::Ignore }
}

/// Property: no reachable quiescent state strands a token outside the declared
/// sinks (VER-002). The empty marking strands nothing and never violates. For
/// the weaker "did the net reach a terminal at all", see `terminates_at_sink` —
/// the two invert on the empty marking.
#[pyfunction(name = "deadlock_free")]
fn py_deadlock_free() -> PySmtProperty {
    PySmtProperty { inner: SmtProperty::deadlock_free() }
}

/// Property: every reachable quiescent state has at least one declared sink
/// marked (VER-002). Says nothing about tokens left elsewhere; meaningful only
/// with at least one sink declared.
#[pyfunction(name = "terminates_at_sink")]
fn py_terminates_at_sink() -> PySmtProperty {
    PySmtProperty { inner: SmtProperty::terminates_at_sink() }
}

/// Property ([VER-002]): no two of `places` are marked at once in any reachable state —
/// pairwise, on every route. A place listed twice pairs with itself; fewer than two
/// entries are never violated.
#[pyfunction(name = "mutual_exclusion")]
fn py_mutual_exclusion(places: Vec<String>) -> PySmtProperty {
    PySmtProperty { inner: SmtProperty::mutual_exclusion(places) }
}

/// Property: `place` never holds more than `bound` tokens.
#[pyfunction(name = "place_bound")]
fn py_place_bound(place: String, bound: usize) -> PySmtProperty {
    PySmtProperty { inner: SmtProperty::place_bound(place, bound) }
}

/// Property: no reachable state has any token in any of `places`.
#[pyfunction(name = "unreachable")]
fn py_unreachable(places: Vec<String>) -> PySmtProperty {
    PySmtProperty { inner: SmtProperty::unreachable(places) }
}

/// Property: a ν-net budget / fork-branch place never holds more than `bound`
/// tokens — the bounded-budget decidability lever (NU-040). Encodes like
/// `place_bound`, but declaring it (with a budget place via `verify_net`) keeps
/// a ν-net in the decidable bounded fragment.
#[pyfunction(name = "branch_place_bound")]
fn py_branch_place_bound(place: String, bound: usize) -> PySmtProperty {
    PySmtProperty { inner: SmtProperty::branch_place_bound(place, bound) }
}

/// Property: every forked name is joined or dead-lettered — no reachable
/// quiescent (deadlocked) state still holds a token in `pending` (NU-040).
#[pyfunction(name = "joined_or_dead_lettered")]
fn py_joined_or_dead_lettered(pending: String) -> PySmtProperty {
    PySmtProperty { inner: SmtProperty::joined_or_dead_lettered(pending) }
}

/// Property (NU-055): in every reachable marking, the places of `places` together
/// hold at most one distinct name; each place counts once, at its first occurrence.
/// Every place must be a coloured place of the ν fragment (a match key, a declared
/// carrier or a relay target): on an uncoloured one the verdict is `unknown`, never
/// `proven`. Decided only by Route B, the name-partition state-class graph (NU-050).
/// An empty `places` raises `ValueError`.
#[pyfunction(name = "name_aligned")]
fn py_name_aligned(places: Vec<String>) -> PyResult<PySmtProperty> {
    reject_empty_alignment("name_aligned", &places)?;
    Ok(PySmtProperty { inner: SmtProperty::name_aligned(places) })
}

/// Property (NU-055): the predicate of `name_aligned`, read only in the reachable
/// quiescent markings (the reap-aware quiescence of VER-002). No sink clause. An empty
/// `places` raises `ValueError`.
#[pyfunction(name = "quiescent_name_aligned")]
fn py_quiescent_name_aligned(places: Vec<String>) -> PyResult<PySmtProperty> {
    reject_empty_alignment("quiescent_name_aligned", &places)?;
    Ok(PySmtProperty { inner: SmtProperty::quiescent_name_aligned(places) })
}

/// The `ValueError` for an empty list `S` (NU-055), where the Rust constructor would
/// panic: a caller's error, reported where the property is built.
fn reject_empty_alignment(constructor: &str, places: &[String]) -> PyResult<()> {
    if places.is_empty() {
        return Err(PyValueError::new_err(format!("{constructor} needs at least one place")));
    }
    Ok(())
}

/// Reads one bound of a count (VER-002): a whole number `>= 0`, or, where
/// `unbounded` allows it, `math.inf`, which is how Python spells an unbounded
/// threshold. `Some(None)` is infinity; `None` is anything else — a negative or
/// fractional number, a non-number, or infinity where it is not allowed — which the
/// caller rejects with its own message, the one the Rust constructor panics with.
pub(crate) fn parse_count_bound(value: &Bound<'_, PyAny>, unbounded: bool) -> Option<Option<usize>> {
    if let Ok(n) = value.extract::<i64>() {
        return usize::try_from(n).ok().map(Some);
    }
    match value.extract::<f64>() {
        Ok(f) if unbounded && f == f64::INFINITY => Some(None),
        _ => None,
    }
}

/// Renders a bound as the caller wrote it, for an error message: `str()` of the
/// Python object, so `math.inf` reads `inf` and `-1` reads `-1`.
pub(crate) fn bound_text(value: &Bound<'_, PyAny>) -> String {
    value.str().map(|s| s.to_string()).unwrap_or_else(|_| "?".to_string())
}

/// Property: every reachable quiescent marking holds between `min` and `max`
/// tokens across `places`, the lower bound waived while any `waived_by` place is
/// marked (VER-002). `max` is a whole number or `math.inf` for no upper bound,
/// which then contributes no clause to the encoding. A bound that is negative,
/// fractional, or a `max` below `min` raises `ValueError` here rather than coming
/// back as a verdict about the net.
#[pyfunction(name = "quiescent_count")]
#[pyo3(signature = (places, min, max, waived_by = None))]
fn py_quiescent_count(
    places: Vec<String>,
    min: Bound<'_, PyAny>,
    max: Bound<'_, PyAny>,
    waived_by: Option<Vec<String>>,
) -> PyResult<PySmtProperty> {
    let lower = parse_count_bound(&min, false).flatten();
    let upper = parse_count_bound(&max, true);
    match (lower, upper) {
        (Some(lo), Some(hi)) if hi.is_none_or(|hi| hi >= lo) => Ok(PySmtProperty {
            inner: SmtProperty::quiescent_count(places, lo, hi, waived_by.unwrap_or_default()),
        }),
        _ => Err(PyValueError::new_err(format!(
            "quiescent_count needs whole bounds with 0 <= min <= max, got {}..{}",
            bound_text(&min),
            bound_text(&max)
        ))),
    }
}

/// Parses the `fragment_mode` keyword argument (NU-051). Accepts a string
/// `"base"`/`"extended"` (case-insensitive) or an int `0`/`1`.
#[cfg(feature = "z3")]
fn parse_fragment_mode(
    obj: &Bound<'_, PyAny>,
) -> PyResult<libpetri::verification::name_fragment::FragmentMode> {
    use libpetri::verification::name_fragment::FragmentMode;
    if let Ok(s) = obj.extract::<String>() {
        match s.to_ascii_lowercase().as_str() {
            "base" => Ok(FragmentMode::Base),
            "extended" => Ok(FragmentMode::Extended),
            other => Err(PyValueError::new_err(format!(
                "fragment_mode must be \"base\" or \"extended\" (or 0/1), got {other:?}"
            ))),
        }
    } else if let Ok(n) = obj.extract::<i64>() {
        match n {
            0 => Ok(FragmentMode::Base),
            1 => Ok(FragmentMode::Extended),
            other => Err(PyValueError::new_err(format!(
                "fragment_mode int must be 0 (base) or 1 (extended), got {other}"
            ))),
        }
    } else {
        Err(PyTypeError::new_err(
            "fragment_mode must be a str (\"base\"/\"extended\") or an int (0/1)",
        ))
    }
}

/// Parses the `priority_semantics` keyword argument (NU-052). Accepts a string
/// `"none"`/`"conflict"` (case-insensitive) or an int `0`/`1`.
#[cfg(feature = "z3")]
fn parse_priority_semantics(
    obj: &Bound<'_, PyAny>,
) -> PyResult<libpetri::verification::priority_semantics::PrioritySemantics> {
    use libpetri::verification::priority_semantics::PrioritySemantics;
    if let Ok(s) = obj.extract::<String>() {
        match s.to_ascii_lowercase().as_str() {
            "none" => Ok(PrioritySemantics::None),
            "conflict" => Ok(PrioritySemantics::Conflict),
            other => Err(PyValueError::new_err(format!(
                "priority_semantics must be \"none\" or \"conflict\" (or 0/1), got {other:?}"
            ))),
        }
    } else if let Ok(n) = obj.extract::<i64>() {
        match n {
            0 => Ok(PrioritySemantics::None),
            1 => Ok(PrioritySemantics::Conflict),
            other => Err(PyValueError::new_err(format!(
                "priority_semantics int must be 0 (none) or 1 (conflict), got {other}"
            ))),
        }
    } else {
        Err(PyTypeError::new_err(
            "priority_semantics must be a str (\"none\"/\"conflict\") or an int (0/1)",
        ))
    }
}

/// Reads the `sink_places_when` keyword argument (VER-014): a `{marker: [places]}`
/// dict, kept in insertion order — the order the verifier declares the entries
/// in and the report's `Property:` line renders them in.
#[cfg(feature = "z3")]
fn parse_sink_places_when(
    declarations: Option<&Bound<'_, PyDict>>,
) -> PyResult<Vec<(String, Vec<String>)>> {
    let Some(declarations) = declarations else {
        return Ok(Vec::new());
    };
    let mut entries = Vec::with_capacity(declarations.len());
    for (marker, places) in declarations.iter() {
        let marker: String = marker.extract().map_err(|_| {
            PyTypeError::new_err("sink_places_when keys must be place-name strings")
        })?;
        let places: Vec<String> = places.extract().map_err(|_| {
            PyTypeError::new_err("sink_places_when values must be lists of place-name strings")
        })?;
        entries.push((marker, places));
    }
    Ok(entries)
}

/// Reads the `initial_marking` dict (`{place_name: count}`) in the caller's order.
/// A `HashMap` would scramble it, and the order is observable: the first state of a
/// witness lists the caller's marking as the caller wrote it (VER-017), so a
/// `HashMap` made it differ from call to call.
#[cfg(feature = "z3")]
fn parse_initial_marking(marking: Option<&Bound<'_, PyDict>>) -> PyResult<MarkingState> {
    let mut mb = libpetri::verification::marking_state::MarkingStateBuilder::new();
    if let Some(marking) = marking {
        for (name, count) in marking.iter() {
            let name: String = name.extract().map_err(|_| {
                PyTypeError::new_err("initial_marking keys must be place-name strings")
            })?;
            let count: usize = count.extract().map_err(|_| {
                PyTypeError::new_err("initial_marking values must be non-negative ints")
            })?;
            mb = mb.tokens(name, count);
        }
    }
    Ok(mb.build())
}

/// Reads the `semiflow_invariants` keyword argument (VER-007): `True` / `False`,
/// or the string `"auto"` — union the gate-validated P-semiflows into the
/// invariant list exactly when the null-space basis lost a law to the H1 guard,
/// and skip the (worst-case exponential) enumeration otherwise.
#[cfg(feature = "z3")]
pub(crate) fn parse_semiflow_mode(value: Option<&Bound<'_, PyAny>>) -> PyResult<SemiflowMode> {
    let Some(value) = value else {
        return Ok(SemiflowMode::Off);
    };
    if let Ok(enabled) = value.extract::<bool>() {
        return Ok(SemiflowMode::from(enabled));
    }
    match value.extract::<String>() {
        Ok(word) if word == "auto" => Ok(SemiflowMode::Auto),
        Ok(word) => Err(PyValueError::new_err(format!(
            "semiflow_invariants: unknown mode '{word}' (expected True, False or 'auto')"
        ))),
        Err(_) => Err(PyTypeError::new_err(
            "semiflow_invariants must be a bool or the string 'auto'",
        )),
    }
}

/// Reads the `witness_depth` keyword argument (VER-025): the depth of the bounded
/// witness phase, `0` disabling it. A negative depth is an argument error, named as the
/// keyword is spelled.
#[cfg(feature = "z3")]
pub(crate) fn parse_witness_depth(depth: i64) -> PyResult<usize> {
    usize::try_from(depth)
        .map_err(|_| PyValueError::new_err(format!("witness_depth must be non-negative, got {depth}")))
}

/// Verifies a single property against `net` using SMT (Z3). Without the `z3`
/// feature, returns `VerificationResult` with verdict `"unknown"`.
///
/// `sink_places_when` (`{marker: [places]}`, VER-014) declares where a token may
/// rest while the marker is marked, in dict order; `linear_bound` (default
/// `True`, VER-015) runs the linear state-equation bound before any fixpoint
/// query; `state_equation` (default `False`, VER-016) adds firing counters and
/// the marking equation to the flat encoding; `enumeration_max_classes`
/// (VER-017; `None` keeps the engine default of 50 000) is the class budget of
/// the bounded state-space enumeration route, `0` disabling it;
/// `partial_order_reduction` (default `True`, VER-024) reduces that route by
/// stubborn sets for the quiescence properties;
/// `state_equation_phase` (VER-018) and `firing_bound` (VER-019), both default
/// `True`, are the pre-fixpoint phases, `False` forcing the fixpoint path. Unlike
/// `state_equation`, neither changes the fixpoint encoding. `witness_depth` (VER-025,
/// default 8) is the depth of the bounded witness phase directly before the flat
/// fixpoint query: one query for a run of at most that many steps, environment
/// injections among them, to a violation; `0` disables it and a negative depth
/// raises `ValueError`. `state_space_cache`
/// (VER-017) shares the enumeration route's state space across calls.
/// `total_budget_ms` (VER-013, default `None`) caps the whole call's wall clock;
/// `timed_counterexample_check` (VER-023, default `False`) checks a `"violated"`
/// on a timed net against the timed state-class graph. `assume_no_reaping`
/// (TIME-006, TIME-013, default `False`) assumes an on-time executor: quiescence is
/// read strictly, as if no `deadline` / `window` transition were ever reaped, and
/// Route B keeps every latest bound. By default a marking where only such
/// transitions are enabled counts as quiescent (VER-002), and Route B drops the
/// latest bound of every `deadline`, `window` and `exact` transition.
/// `assume_atomic_firing` (VER-004, default `False`) reads every firing as one step.
/// By default a transition whose output another tests with an inhibitor, reset or
/// drain is verified as a start and a `complete:<name>` step, since the executor
/// fires other transitions while its action is in flight.
/// `rest_transitions` (VER-026) names the transitions that model a step of the host:
/// each fires only where the arcs enable no unlisted transition.
#[pyfunction(name = "verify_net")]
#[pyo3(signature = (net, property, *, initial_marking = None, environment_places = None, environment_mode = None, sink_places = None, budget_places = None, timeout_ms = 60_000, nu_max_classes = None, fragment_mode = None, carrier_places = None, mint_transitions = None, priority_semantics = None, certificate_check = true, counterexample_replay = true, semiflow_invariants = None, sink_places_when = None, linear_bound = true, state_equation = false, enumeration_max_classes = None, partial_order_reduction = true, state_equation_phase = true, firing_bound = true, witness_depth = 8, state_space_cache = None, total_budget_ms = None, timed_counterexample_check = false, cancel = None, assume_no_reaping = false, assume_atomic_firing = false, rest_transitions = None))]
fn py_verify_net(
    py: Python<'_>,
    net: &PyPetriNet,
    property: &PySmtProperty,
    initial_marking: Option<Bound<'_, PyDict>>,
    environment_places: Option<Vec<String>>,
    environment_mode: Option<PyEnvironmentAnalysisMode>,
    sink_places: Option<Vec<String>>,
    budget_places: Option<Vec<String>>,
    timeout_ms: u64,
    nu_max_classes: Option<usize>,
    fragment_mode: Option<Bound<'_, PyAny>>,
    carrier_places: Option<Vec<String>>,
    mint_transitions: Option<Vec<String>>,
    priority_semantics: Option<Bound<'_, PyAny>>,
    certificate_check: bool,
    counterexample_replay: bool,
    semiflow_invariants: Option<Bound<'_, PyAny>>,
    sink_places_when: Option<Bound<'_, PyDict>>,
    linear_bound: bool,
    state_equation: bool,
    enumeration_max_classes: Option<usize>,
    partial_order_reduction: bool,
    state_equation_phase: bool,
    firing_bound: bool,
    witness_depth: i64,
    state_space_cache: Option<PyRef<'_, PyStateSpaceCache>>,
    total_budget_ms: Option<u64>,
    timed_counterexample_check: bool,
    cancel: Option<PyRef<'_, PyCancelToken>>,
    assume_no_reaping: bool,
    assume_atomic_firing: bool,
    rest_transitions: Option<Vec<String>>,
) -> PyResult<PyVerificationResult> {
    #[cfg(feature = "z3")]
    {
        use libpetri::verification::name_fragment::FragmentMode;
        let net = net.net().clone();
        // VER-013: a clone shares the caller's flag, so `cancel()` from another
        // thread reaches the detached verification.
        let cancel = cancel.map(|c| c.inner.clone());
        // VER-017: a clone shares the caller's cache. The net is cloned per call, so
        // the cache keys on the net's structure, which every clone shares.
        let state_space_cache = state_space_cache.map(|c| c.inner.clone());
        let property = property.inner.clone();
        let environment_places = environment_places.unwrap_or_default();
        // ν-net fragment mode (NU-051): "base" (default) reproduces the shipped
        // mint → matched-join behaviour; "extended" also admits the drain/relay
        // coloured-consumer role and the declared carrier places. Accept a string
        // ("base"/"extended", case-insensitive) or an int (0/1).
        let fragment_mode = match &fragment_mode {
            Some(obj) => parse_fragment_mode(obj)?,
            None => FragmentMode::Base,
        };
        // EXTENDED-only carrier places (NU-051): the fragment ignores them under Base,
        // but an unknown name surfaces as an Unknown verdict from verify() in either
        // mode, never a silent fall-back.
        let carrier_places = carrier_places.unwrap_or_default();
        // NU-010 mint declarations: the transitions whose writes into a coloured
        // place the ν routes may read as fresh names, beside those consuming a
        // budget place. An unknown name makes the verdict "unknown".
        let mint_transitions = mint_transitions.unwrap_or_default();
        // ν-aware Route B priority semantics (NU-052): "none" (default) is the
        // priority-blind over-approximation; "conflict" prunes a lower-priority
        // transition that a ready, conflicting, strictly-higher-priority one
        // pre-empts. Accept a string ("none"/"conflict", case-insensitive) or an
        // int (0/1).
        let priority_semantics = match &priority_semantics {
            Some(obj) => parse_priority_semantics(obj)?,
            None => libpetri::verification::priority_semantics::PrioritySemantics::None,
        };
        // Default to AlwaysAvailable, matching the Rust builder. Under Ignore the
        // verifier downgrades a would-be vacuous "proven" to "unknown" whenever env
        // places are present (VER-006), so it can never prove anything about a net
        // with an environment; over-approximating injection is the useful default,
        // and a proof under it holds for any environment.
        let environment_mode = environment_mode
            .map(|m| m.inner)
            .unwrap_or(EnvironmentAnalysisMode::AlwaysAvailable);
        let sink_places = sink_places.unwrap_or_default();
        // ν-net budget places (NU-040): declaring them places a name-minting net
        // in the decidable bounded fragment; without them a ν-net yields
        // "unknown" (NU-050).
        let budget_places = budget_places.unwrap_or_default();
        // Initial marking as a {place_name: count} map (empty if omitted).
        let marking = parse_initial_marking(initial_marking.as_ref())?;
        // VER-014 conditional sinks, read off the dict before detaching (a Bound
        // cannot cross into the detached region) and in the caller's order.
        let sink_places_when = parse_sink_places_when(sink_places_when.as_ref())?;
        // VER-007: bool or "auto", read here for the same reason.
        let semiflow_invariants = parse_semiflow_mode(semiflow_invariants.as_ref())?;
        // VER-025: a negative depth is refused before any work.
        let witness_depth = parse_witness_depth(witness_depth)?;
        // `for_net` panics on a CORE-043 net; a panic must not unwind across the FFI
        // boundary, least of all out of a detached region.
        let result = panic_to_py(|| py.detach(move || {
            let mut verifier = libpetri::verification::smt_verifier::SmtVerifier::for_net(&net)
                .initial_marking(marking)
                .property(property)
                .environment_places(environment_places)
                .environment_mode(environment_mode)
                .sink_places(sink_places)
                .budget_places(budget_places)
                .fragment_mode(fragment_mode)
                .carrier_places(carrier_places)
                .mint_transitions(mint_transitions)
                .priority_semantics(priority_semantics)
                // Independent validation layers, both on by default: a Proven
                // is re-checked against the unstrengthened step relation and a
                // Violated is replayed under the abstract semantics.
                .certificate_check(certificate_check)
                .counterexample_replay(counterexample_replay)
                // VER-007: hand the gate-validated P-semiflows to the encoders as
                // extra invariants (off by default, report parity).
                .semiflow_invariants(semiflow_invariants)
                // VER-015: the linear state-equation bound phase, on by default;
                // off forces the IC3/PDR path (for its certificate).
                .linear_bound(linear_bound)
                // VER-016: firing-counter state equation in the flat encoding
                // (off by default, script parity).
                .state_equation(state_equation)
                // VER-018 / VER-019: on by default in every implementation, since a
                // phase's verdict carries its own method and report.
                .state_equation_phase(state_equation_phase)
                .firing_bound(firing_bound)
                // VER-025: the bounded witness phase ahead of the flat fixpoint
                // query, at depth 8 by default; 0 disables it.
                .witness_depth(witness_depth)
                // VER-023: the timed counterexample check, off by default.
                .timed_counterexample_check(timed_counterexample_check)
                // TIME-013: quiescence read strictly (off by default: reap-aware).
                .assume_no_reaping(assume_no_reaping)
                // VER-004: every firing read as one step (off by default: split).
                .assume_atomic_firing(assume_atomic_firing)
                // VER-026: the host steps that wait for rest.
                .rest_transitions(rest_transitions.unwrap_or_default())
                .timeout(timeout_ms);
            // VER-013: the optional wall-clock cap on the whole call, and the
            // caller's cancellation, which shares its stop.
            if let Some(ms) = total_budget_ms {
                verifier = verifier.total_budget(ms);
            }
            if let Some(token) = &cancel {
                verifier = verifier.cancel_token(token);
            }
            // VER-017: the class budget of the bounded state-space enumeration
            // route (0 disables it, sending every query to the SMT pipeline).
            // None keeps the Rust default, as `nu_max_classes` does below, so the
            // default lives in one place.
            if let Some(n) = enumeration_max_classes {
                verifier = verifier.enumeration_max_classes(n);
            }
            // VER-024: stubborn-set reduction of the enumeration for quiescence properties.
            verifier = verifier.partial_order_reduction(partial_order_reduction);
            if let Some(cache) = &state_space_cache {
                verifier = verifier.state_space_cache(cache);
            }
            // VER-014: one declaration per dict entry, in insertion order, so the
            // report renders them as the caller wrote them.
            for (marker, places) in sink_places_when {
                verifier = verifier.sink_places_when(marker, places);
            }
            // ν name-aware SCG class cap (NU-050, Route B); None keeps the Rust default.
            if let Some(n) = nu_max_classes {
                verifier = verifier.nu_max_classes(n);
            }
            verifier.verify()
        }))?;
        Ok(PyVerificationResult::from_rust(result))
    }
    #[cfg(not(feature = "z3"))]
    {
        let _ = (py, net, property, initial_marking, environment_places, environment_mode, sink_places, budget_places, timeout_ms, nu_max_classes, fragment_mode, carrier_places, mint_transitions, priority_semantics, certificate_check, counterexample_replay, semiflow_invariants, sink_places_when, linear_bound, state_equation, enumeration_max_classes, partial_order_reduction, state_equation_phase, firing_bound, witness_depth, state_space_cache, total_budget_ms, timed_counterexample_check, cancel, assume_no_reaping, assume_atomic_firing, rest_transitions);
        Ok(PyVerificationResult::unknown("z3 feature not enabled"))
    }
}

/// The SMT-LIB2 scripts `verify_net` would send to z3 for this configuration, without
/// running a solver (VER-013 AC1), as the cross-language golden tests diff them:
/// `{"horn": str, "certificate": str | None, "coloured": bool, "bound": str | None,
/// "state_equation": str | None, "witness": str | None}`. `bound` (VER-015),
/// `state_equation` (VER-018 AC7, the phase's first query) and `witness` (VER-025, the
/// bounded witness query at `witness_depth`) are `None` exactly when `verify_net` would
/// not send them, so `linear_bound = False`, `state_equation_phase = False` and
/// `witness_depth = 0` null them; a negative `witness_depth` raises `ValueError`. The
/// `state_equation` keyword is VER-016's counters in `horn`, not that key. A declared
/// mint (`mint_transitions`, NU-010) that is no transition of `net` raises `ValueError`
/// with the reason `verify_net` gives for its Unknown verdict. A name-alignment property
/// (NU-055) raises `StructureError` (a `ValueError`): only Route B decides it, and Route B
/// sends no script.
/// `rest_transitions` (VER-026) that no route answers for, or that name no transition of
/// `net`, raise `StructureError` with that reason.
#[pyfunction(name = "encode_smt_scripts")]
#[pyo3(signature = (net, property, *, initial_marking = None, environment_places = None, environment_mode = None, sink_places = None, budget_places = None, fragment_mode = None, carrier_places = None, mint_transitions = None, counterexample_replay = true, semiflow_invariants = None, sink_places_when = None, linear_bound = true, state_equation = false, state_equation_phase = true, witness_depth = 8, assume_no_reaping = false, assume_atomic_firing = false, rest_transitions = None))]
fn py_encode_smt_scripts(
    py: Python<'_>,
    net: &PyPetriNet,
    property: &PySmtProperty,
    initial_marking: Option<Bound<'_, PyDict>>,
    environment_places: Option<Vec<String>>,
    environment_mode: Option<PyEnvironmentAnalysisMode>,
    sink_places: Option<Vec<String>>,
    budget_places: Option<Vec<String>>,
    fragment_mode: Option<Bound<'_, PyAny>>,
    carrier_places: Option<Vec<String>>,
    mint_transitions: Option<Vec<String>>,
    counterexample_replay: bool,
    semiflow_invariants: Option<Bound<'_, PyAny>>,
    sink_places_when: Option<Bound<'_, PyDict>>,
    linear_bound: bool,
    state_equation: bool,
    state_equation_phase: bool,
    witness_depth: i64,
    assume_no_reaping: bool,
    assume_atomic_firing: bool,
    rest_transitions: Option<Vec<String>>,
) -> PyResult<Py<PyDict>> {
    #[cfg(feature = "z3")]
    {
        use libpetri::verification::name_fragment::FragmentMode;
        let net = net.net().clone();
        let property = property.inner.clone();
        let fragment_mode = match &fragment_mode {
            Some(obj) => parse_fragment_mode(obj)?,
            None => FragmentMode::Base,
        };
        // Same default as `verify` and the Rust builder: AlwaysAvailable.
        let environment_mode = environment_mode
            .map(|m| m.inner)
            .unwrap_or(EnvironmentAnalysisMode::AlwaysAvailable);
        let marking = parse_initial_marking(initial_marking.as_ref())?;
        let sink_places_when = parse_sink_places_when(sink_places_when.as_ref())?;
        let semiflow_invariants = parse_semiflow_mode(semiflow_invariants.as_ref())?;
        let witness_depth = parse_witness_depth(witness_depth)?;
        let mint_transitions = mint_transitions.unwrap_or_default();
        // NU-010 / NU-051: `encode_scripts` panics on a declared mint that is not a
        // transition of the net, or a declared carrier that is not a place of it; raise
        // the same reason as a ValueError, as `verify_net` answers Unknown.
        let carrier_places = carrier_places.unwrap_or_default();
        if let Some(reason) =
            libpetri::verification::name_fragment::unknown_mint_reason(&net, &mint_transitions)
                .or_else(|| libpetri::verification::name_fragment::unknown_carrier_reason(&net, &carrier_places))
        {
            return Err(pyo3::exceptions::PyValueError::new_err(reason));
        }
        let scripts = panic_to_py(|| {
            let mut verifier = libpetri::verification::smt_verifier::SmtVerifier::for_net(&net)
                .initial_marking(marking)
                .property(property)
                .environment_places(environment_places.unwrap_or_default())
                .environment_mode(environment_mode)
                .sink_places(sink_places.unwrap_or_default())
                .budget_places(budget_places.unwrap_or_default())
                .fragment_mode(fragment_mode)
                .carrier_places(carrier_places)
                .mint_transitions(mint_transitions)
                .counterexample_replay(counterexample_replay)
                .semiflow_invariants(semiflow_invariants)
                // VER-015: the emitted `bound` script is gated on this exactly as
                // the phase is in `verify_net`, so `linear_bound = False` returns
                // `bound: None` rather than a query that would never be sent.
                .linear_bound(linear_bound)
                .state_equation(state_equation)
                // VER-018 AC7: the `state_equation` script is gated on the phase
                // exactly as `verify_net` gates the phase itself.
                .state_equation_phase(state_equation_phase)
                // VER-025: the `witness` script is gated on the depth exactly as
                // `verify_net` gates the phase, and encoded at that depth.
                .witness_depth(witness_depth)
                // TIME-013: the quiescence clause keeps reapable transitions only
                // under the strict reading.
                .assume_no_reaping(assume_no_reaping)
                .assume_atomic_firing(assume_atomic_firing)
                .rest_transitions(rest_transitions.unwrap_or_default());
            for (marker, places) in sink_places_when {
                verifier = verifier.sink_places_when(marker, places);
            }
            verifier.encode_scripts()
        })?;
        let dict = PyDict::new(py);
        dict.set_item("horn", scripts.horn)?;
        dict.set_item("certificate", scripts.certificate)?;
        dict.set_item("coloured", scripts.coloured)?;
        dict.set_item("bound", scripts.bound)?;
        dict.set_item("state_equation", scripts.state_equation)?;
        dict.set_item("witness", scripts.witness)?;
        Ok(dict.unbind())
    }
    #[cfg(not(feature = "z3"))]
    {
        let _ = (py, net, property, initial_marking, environment_places, environment_mode, sink_places, budget_places, fragment_mode, carrier_places, mint_transitions, counterexample_replay, semiflow_invariants, sink_places_when, linear_bound, state_equation, state_equation_phase, witness_depth, assume_no_reaping, assume_atomic_firing, rest_transitions);
        Err(pyo3::exceptions::PyRuntimeError::new_err("z3 feature not enabled"))
    }
}

/// The net the verifier reads a firing of `net` as (VER-004): each transition whose output
/// another tests with an inhibitor, reset or drain, or that marks a terminal place, becomes
/// a start that marks `inflight:<name>` and a `complete:<name>` step that deposits. Returns
/// that net and the names of the split transitions in net order, `(net, [])` when none
/// needs it. `coloured_places` carry a ν name beyond the match keys and relay targets, as
/// declared carriers do; `environment_transitions` model the environment and stay one
/// step. A net the split cannot express raises `ValueError` with the reason.
#[pyfunction(name = "split_in_flight")]
#[pyo3(signature = (net, *, coloured_places = None, environment_transitions = None))]
fn py_split_in_flight(
    net: &PyPetriNet,
    coloured_places: Option<Vec<String>>,
    environment_transitions: Option<Vec<String>>,
) -> PyResult<(PyPetriNet, Vec<String>)> {
    use libpetri::verification::in_flight::{InFlight, split_in_flight};
    let coloured = coloured_places.unwrap_or_default().into_iter().collect();
    let environment = environment_transitions.unwrap_or_default().into_iter().collect();
    match panic_to_py(|| split_in_flight(net.net(), &coloured, &environment))? {
        InFlight::Atomic => Ok((net.clone(), Vec::new())),
        InFlight::Split { net, split } => Ok((PyPetriNet::from_net(net), split)),
        InFlight::Refused { reason } => Err(PyValueError::new_err(reason)),
        other => Err(PyValueError::new_err(format!("unexpected in-flight split {other:?}"))),
    }
}

/// True when a usable `z3` executable resolves (`LIBPETRI_Z3` if set, else
/// `z3` on `PATH`, at or above the version floor). `HAS_Z3` says whether the
/// wheel was BUILT with the SMT surface; this says whether it can run.
#[pyfunction(name = "z3_available")]
fn py_z3_available() -> bool {
    #[cfg(feature = "z3")]
    {
        libpetri::verification::smt_verifier::z3_available()
    }
    #[cfg(not(feature = "z3"))]
    {
        false
    }
}

/// Verifies all properties in `harness` against `subnet`. The harness's
/// input suppliers and channels are wired into a closed synthetic net.
///
/// The keywords after `environment_mode` are forwarded to each per-property
/// verification (MOD-051), as `verify_net` takes them; `None` leaves the verifier's
/// default — so `total_budget_ms` caps each property's call, not the whole harness.
/// Place names are the synthetic net's, spelled as the properties spell
/// them: the subnet's own places as `sut/<place>`, the ports' synthetic places as
/// `harness_in_<port>` / `harness_out_<port>` / `harness_io_<port>`. A ν subnet
/// needs `fragment_mode="extended"`, its `carrier_places` and its mints declared
/// (`mint_transitions`, spelled `sut/<transition>`, or a budget place the mint
/// consumes): the ν routes read a write as a fresh name only for a declared mint
/// (NU-010), so without the declarations the net stays off them and the verdict comes
/// from the name-blind pipeline.
#[pyfunction(name = "verify_subnet")]
#[pyo3(signature = (subnet, harness, *, environment_mode = None, timeout_ms = None, total_budget_ms = None, cancel = None, sink_places = None, sink_places_when = None, enumeration_max_classes = None, partial_order_reduction = None, state_space_cache = None, budget_places = None, carrier_places = None, mint_transitions = None, fragment_mode = None, nu_max_classes = None, priority_semantics = None, timed_counterexample_check = None, assume_no_reaping = None, assume_atomic_firing = None, rest_transitions = None))]
fn py_verify_subnet(
    py: Python<'_>,
    subnet: &PySubnetDef,
    harness: &PyVerificationHarness,
    environment_mode: Option<PyEnvironmentAnalysisMode>,
    timeout_ms: Option<u64>,
    total_budget_ms: Option<u64>,
    cancel: Option<PyRef<'_, PyCancelToken>>,
    sink_places: Option<Vec<String>>,
    sink_places_when: Option<Bound<'_, PyDict>>,
    enumeration_max_classes: Option<usize>,
    partial_order_reduction: Option<bool>,
    state_space_cache: Option<PyRef<'_, PyStateSpaceCache>>,
    budget_places: Option<Vec<String>>,
    carrier_places: Option<Vec<String>>,
    mint_transitions: Option<Vec<String>>,
    fragment_mode: Option<Bound<'_, PyAny>>,
    nu_max_classes: Option<usize>,
    priority_semantics: Option<Bound<'_, PyAny>>,
    timed_counterexample_check: Option<bool>,
    assume_no_reaping: Option<bool>,
    assume_atomic_firing: Option<bool>,
    rest_transitions: Option<Vec<String>>,
) -> PyResult<PySubnetVerificationResult> {
    // Same default as `verify`: AlwaysAvailable, under which a `proven` holds for any
    // environment. Under Ignore VER-006 refuses to certify (MOD-051 AC3).
    let environment_mode = environment_mode
        .map(|m| m.inner)
        .unwrap_or(EnvironmentAnalysisMode::AlwaysAvailable);
    #[allow(unused_mut)]
    let mut options = SubnetVerifyOptions::default().with_environment_mode(environment_mode);
    #[cfg(feature = "z3")]
    {
        // Parsed here, where the Python objects are still bound; the hook runs detached.
        let fragment_mode = fragment_mode.as_ref().map(parse_fragment_mode).transpose()?;
        let priority_semantics =
            priority_semantics.as_ref().map(parse_priority_semantics).transpose()?;
        let sink_places_when = match &sink_places_when {
            Some(d) => Some(parse_sink_places_when(Some(d))?),
            None => None,
        };
        let cancel = cancel.map(|c| c.inner.clone());
        let state_space_cache = state_space_cache.map(|c| c.inner.clone());
        options = options.with_configure(move |mut v, _synth| {
            if let Some(ms) = timeout_ms {
                v = v.timeout(ms);
            }
            if let Some(ms) = total_budget_ms {
                v = v.total_budget(ms);
            }
            if let Some(token) = &cancel {
                v = v.cancel_token(token);
            }
            if let Some(places) = &sink_places {
                v = v.sink_places(places.iter().cloned());
            }
            for (marker, places) in sink_places_when.iter().flatten() {
                v = v.sink_places_when(marker.clone(), places.iter().cloned());
            }
            if let Some(n) = enumeration_max_classes {
                v = v.enumeration_max_classes(n);
            }
            if let Some(on) = partial_order_reduction {
                v = v.partial_order_reduction(on);
            }
            if let Some(cache) = &state_space_cache {
                v = v.state_space_cache(cache);
            }
            if let Some(places) = &budget_places {
                v = v.budget_places(places.iter().cloned());
            }
            if let Some(places) = &carrier_places {
                v = v.carrier_places(places.iter().cloned());
            }
            if let Some(names) = &mint_transitions {
                v = v.mint_transitions(names.iter().cloned());
            }
            if let Some(mode) = fragment_mode {
                v = v.fragment_mode(mode);
            }
            if let Some(n) = nu_max_classes {
                v = v.nu_max_classes(n);
            }
            if let Some(semantics) = priority_semantics {
                v = v.priority_semantics(semantics);
            }
            if let Some(on) = timed_counterexample_check {
                v = v.timed_counterexample_check(on);
            }
            if let Some(on) = assume_no_reaping {
                v = v.assume_no_reaping(on);
            }
            if let Some(on) = assume_atomic_firing {
                v = v.assume_atomic_firing(on);
            }
            if let Some(names) = &rest_transitions {
                v = v.rest_transitions(names.iter().cloned());
            }
            v
        });
    }
    #[cfg(not(feature = "z3"))]
    {
        let _ = (timeout_ms, total_budget_ms, cancel, sink_places, sink_places_when, enumeration_max_classes, partial_order_reduction, state_space_cache, budget_places, carrier_places, mint_transitions, fragment_mode, nu_max_classes, priority_semantics, timed_counterexample_check, assume_no_reaping, assume_atomic_firing, rest_transitions);
    }
    let mut rust_harness = VerificationHarness::<()>::new();
    #[cfg(feature = "z3")]
    {
        for (port_name, supplier) in &harness.inputs {
            let supplier = supplier.clone_ref(py);
            let token_supplier: libpetri::verification::harness::TokenSupplier = Arc::new(move || {
                Python::attach(|py| {
                    let value = supplier
                        .bind(py)
                        .call0()
                        .expect("verification supplier raised")
                        .unbind();
                    erased_from_py(value)
                })
            });
            rust_harness = rust_harness.input(port_name.clone(), token_supplier);
        }
    }
    #[cfg(not(feature = "z3"))]
    {
        // Without z3, suppliers can't be exercised (verify returns Unknown).
        // Still record port names so the harness shape matches.
        let _ = py;
        for (port_name, _) in &harness.inputs {
            let token_supplier: libpetri::verification::harness::TokenSupplier =
                Arc::new(|| panic!("z3 feature not enabled"));
            rust_harness = rust_harness.input(port_name.clone(), token_supplier);
        }
    }
    for property in &harness.properties {
        rust_harness = rust_harness.property(property.clone());
    }

    let subnet = subnet.inner.clone();
    // Same CORE-043 guard as the net path: the harness compiles a synthetic net.
    let result = panic_to_py(|| {
        py.detach(move || subnet.verify_with_options(rust_harness, options))
    })?;

    let property_results = result
        .per_property
        .into_iter()
        .map(|(property, result)| PyPropertyResult {
            property: PySmtProperty { inner: property },
            result: PyVerificationResult::from_rust(result),
        })
        .collect();

    Ok(PySubnetVerificationResult {
        synthetic_net: PyPetriNet::from_net(result.synthetic_net),
        property_results,
    })
}

pub fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<PySmtProperty>()?;
    m.add_class::<PyEnvironmentAnalysisMode>()?;
    m.add_class::<PyVerificationResult>()?;
    m.add_class::<PyRouteAttempt>()?;
    m.add_class::<PyStateSpaceCache>()?;
    m.add_class::<PyCancelToken>()?;
    m.add_class::<PyPropertyResult>()?;
    m.add_class::<PySubnetVerificationResult>()?;
    m.add_class::<PyVerificationHarness>()?;
    m.add_function(wrap_pyfunction!(py_always_available, m)?)?;
    m.add_function(wrap_pyfunction!(py_environment_bounded, m)?)?;
    m.add_function(wrap_pyfunction!(py_environment_arrivals, m)?)?;
    m.add_function(wrap_pyfunction!(py_environment_arrivals_between, m)?)?;
    m.add_function(wrap_pyfunction!(py_environment_ignore, m)?)?;
    m.add_function(wrap_pyfunction!(py_deadlock_free, m)?)?;
    m.add_function(wrap_pyfunction!(py_terminates_at_sink, m)?)?;
    m.add_function(wrap_pyfunction!(py_mutual_exclusion, m)?)?;
    m.add_function(wrap_pyfunction!(py_place_bound, m)?)?;
    m.add_function(wrap_pyfunction!(py_unreachable, m)?)?;
    m.add_function(wrap_pyfunction!(py_branch_place_bound, m)?)?;
    m.add_function(wrap_pyfunction!(py_joined_or_dead_lettered, m)?)?;
    m.add_function(wrap_pyfunction!(py_quiescent_count, m)?)?;
    m.add_function(wrap_pyfunction!(py_name_aligned, m)?)?;
    m.add_function(wrap_pyfunction!(py_quiescent_name_aligned, m)?)?;
    m.add_function(wrap_pyfunction!(py_verify_net, m)?)?;
    m.add_function(wrap_pyfunction!(py_verify_subnet, m)?)?;
    m.add_function(wrap_pyfunction!(py_z3_available, m)?)?;
    m.add_function(wrap_pyfunction!(py_encode_smt_scripts, m)?)?;
    m.add_function(wrap_pyfunction!(py_split_in_flight, m)?)?;
    Ok(())
}
