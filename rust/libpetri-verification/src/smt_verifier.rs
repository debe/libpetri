use std::collections::{BTreeSet, HashMap, HashSet};
use std::time::{Duration, Instant};

use libpetri_core::petri_net::{PetriNet, require_output_producing_actions};
use libpetri_core::place::PlaceRef;

use crate::abstract_replay::{self, ReplayOutcome};
use crate::branch_outcomes;
use crate::cancel::CancelToken;
use crate::bounded_run::{
    self, DepthAnswer, DepthStep, FiringBound, FiringBoundOptions, FiringBoundOutcome, WitnessOptions,
    WitnessOutcome,
};
use crate::certificate_check::{self, CertificateCheck};
use crate::counterexample::{self, DecodedTrace};
use crate::environment::EnvironmentAnalysisMode;
use crate::incidence_matrix::IncidenceMatrix;
use crate::linear_bound;
use crate::marking_state::{MarkingState, MarkingStateBuilder};
use crate::name_coloured_encoder;
use crate::name_fragment::{self, FragmentMode, NameFragment};
use crate::net_flattener::{self, FlatNet};
use crate::nu_scg_verifier::{self, NuScgOutcome, RouteBEnd};
use crate::open_net::close_arrivals_between;
use crate::p_invariant::{self, PInvariant};
use crate::priority_semantics::PrioritySemantics;
use crate::property::SmtProperty;
use crate::reaping;
use crate::rest_set::{ConditionalSinks, describe_sinks};
use crate::rest_transitions::{self, RestGuard, RestRefusal, RestRole};
use crate::scg_verifier::{self, ScgOutcome};
use crate::slot_bound_lp;
use crate::shared_names::shared_name_refusal;
use crate::state_class_graph::StateClassGraph;
use crate::state_space_cache::{StateSpaceCache, StateSpaceKey, StateSpaceLookup};
use crate::result::{
    AttemptLimit, AttemptOutcome, CounterexampleTiming, RouteAttempt, Verdict, VerificationResult,
    VerificationRoute, VerificationStatistics,
};
use crate::smt_encoder;
use crate::state_equation_phase::{self, StateEquationOutcome, StateEquationPhaseOptions};
use crate::state_equation_query;
use crate::structural_check::{self, StructuralCheckResult};
use crate::in_flight::{self, InFlight};
use crate::terminal_places::{all_place_names, inhibit_on_terminals};
use crate::total_budget;
use crate::z3_process::{self, Z3Solver};

/// How the gate-validated P-semiflows reach the encoders ([VER-007]).
///
/// `bool` converts (`false` → [`Off`](SemiflowMode::Off), `true` →
/// [`On`](SemiflowMode::On)), so `semiflow_invariants(true)` keeps working;
/// [`Auto`](SemiflowMode::Auto) is the setting to prefer for verification.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SemiflowMode {
    /// The encoders see only the null-space basis (the default). The semiflows
    /// are not computed at all.
    Off,
    /// Union the validated semiflows into the invariant list the encoders receive.
    On,
    /// Union them exactly when the basis lost a law to the H1 guard — the
    /// condition the option exists for — and skip the (worst-case exponential)
    /// enumeration otherwise. Decided in one pass: the drops are known before the
    /// semiflows are needed.
    Auto,
}

impl From<bool> for SemiflowMode {
    fn from(enabled: bool) -> Self {
        if enabled { Self::On } else { Self::Off }
    }
}

/// Builder for SMT verification of Petri net properties.
///
/// Uses a 5-phase pipeline:
/// 1. Flatten — expand XOR branches into separate transitions
/// 2. Structural pre-check — siphon/trap analysis (may prove deadlock-freedom early)
/// 3. P-invariants — conservation laws for IC3 strengthening
/// 4. SMT encode + query — CHC encoding for Z3 Spacer
/// 5. Result formatting
pub struct SmtVerifier<'a> {
    net: &'a PetriNet,
    initial_marking: MarkingState,
    property: SmtProperty,
    env_places: BTreeSet<String>,
    env_mode: EnvironmentAnalysisMode,
    sink_places: Vec<String>,
    /// Conditional sinks ([VER-014]): places where a token may rest while a marker
    /// holds a token, in declaration order. See [`SmtVerifier::sink_places_when`].
    conditional_sinks: Vec<ConditionalSinks>,
    /// ν-net budget places ([NU-040]): places whose token count bounds the live
    /// correlation pool (they gate fresh-name minting). Declaring at least one
    /// places the net in the decidable bounded fragment; without it a net that
    /// mints fresh names is treated as unbounded and yields `Unknown` ([NU-050]).
    budget_places: HashSet<String>,
    /// Transitions declared to mint a fresh ν-name ([NU-010]), beside those that
    /// consume a budget place. See [`SmtVerifier::mint_transition`].
    mint_transitions: HashSet<String>,
    /// Transitions that fire only at rest ([VER-026]). See
    /// [`SmtVerifier::rest_transition`].
    rest_transitions: BTreeSet<String>,
    timeout_ms: u64,
    /// Class-count cap for the ν-aware state-class-graph name-partition analysis
    /// ([NU-050], Route B). When the symbolic name-aware graph would exceed this,
    /// the analysis truncates: a violation in the explored prefix is still
    /// `Violated` ([VER-012] AC3), and otherwise the verdict is `Unknown` (the live
    /// correlation pool is not structurally bounded). Default 100_000.
    nu_max_classes: usize,
    /// Which coloured-place fragment the ν-aware SCG admits ([NU-051]). `Base`
    /// (default) reproduces the shipped mint → matched-join behaviour; `Extended`
    /// additionally admits the drain/relay coloured-consumer role and the
    /// declared `carrier_places`.
    fragment_mode: FragmentMode,
    /// EXTENDED-only carrier places ([NU-051]): intermediate places that carry a
    /// fresh name from the minting fork onward to a ν-join input. The fragment
    /// ignores them under `FragmentMode::Base`, but an unknown name (not in the net)
    /// surfaces as `Unknown` from [`SmtVerifier::verify`] in either mode, never a
    /// silent fall-back.
    carrier_places: HashSet<String>,
    /// How the ν-aware Route B analyzer treats transition priority ([NU-052]).
    /// [`PrioritySemantics::None`] (default) is the priority-blind
    /// over-approximation; [`PrioritySemantics::Conflict`] prunes a lower-priority
    /// firing pre-empted by a conflicting, no-later-ready, strictly-higher-priority
    /// one.
    priority_semantics: PrioritySemantics,
    /// Whether a flat-path `Proven` is re-verified by [`crate::certificate_check`]
    /// (default `true`). See [`SmtVerifier::certificate_phase`].
    certificate_check: bool,
    /// Whether a flat-path `Violated` is re-validated by [`crate::abstract_replay`]
    /// (default `true`). See [`SmtVerifier::replay_phase`].
    counterexample_replay: bool,
    /// How the gate-validated P-semiflows reach the encoders alongside the
    /// null-space basis ([VER-007], default [`SemiflowMode::Off`]). See
    /// [`SmtVerifier::semiflow_invariants`].
    semiflow_invariants: SemiflowMode,
    /// Class budget for the bounded state-space enumeration route ([VER-017],
    /// default 50 000; `0` disables it). See
    /// [`SmtVerifier::enumeration_max_classes`].
    enumeration_max_classes: usize,
    partial_order_reduction: bool,
    /// The caller's state-space cache for the enumeration route ([VER-017]), if
    /// any. See [`SmtVerifier::state_space_cache`].
    state_space_cache: Option<StateSpaceCache>,
    /// The cache key of the caller's net and initial marking, taken in
    /// [`SmtVerifier::verify`] before the terminal rewrite ([EXEC-042]) replaces
    /// the net. `None` without a cache, or when the route cannot apply.
    state_space_key: Option<StateSpaceKey>,
    /// Whether the flat CHC encoding carries the state equation with firing
    /// counters ([VER-016], default `false`). See [`SmtVerifier::state_equation`].
    state_equation: bool,
    /// Whether a reachability-safety property is first tried against the linear
    /// state-equation bound ([VER-015], default `true`). See
    /// [`SmtVerifier::linear_bound`].
    linear_bound: bool,
    /// Whether the state-equation phase runs before the fixpoint query ([VER-018],
    /// default `true`). See [`SmtVerifier::state_equation_phase`].
    state_equation_phase: bool,
    /// Whether the firing-bound phase runs before the fixpoint query ([VER-019],
    /// default `true`). See [`SmtVerifier::firing_bound`].
    firing_bound: bool,
    /// The depth of the bounded witness phase ahead of the flat fixpoint query
    /// ([VER-025], default 8; `0` disables it). See [`SmtVerifier::witness_depth`].
    witness_depth: usize,
    /// Wall-clock cap on the whole `verify()` call ([VER-013], default `None`:
    /// no cap). See [`SmtVerifier::total_budget`].
    total_budget_ms: Option<u64>,
    /// Whether a `Violated` on a timed net is checked against the timed
    /// state-class graph ([VER-023], default `false`). See
    /// [`SmtVerifier::timed_counterexample_check`].
    timed_counterexample_check: bool,
    /// Stops `verify()` from outside it ([VER-013], default `None`). See
    /// [`SmtVerifier::cancel_token`].
    cancel_token: Option<CancelToken>,
    /// The environment places in the order they were registered: [VER-006]
    /// `Arrivals(k)` numbers its sources and injection transitions by it.
    env_registration: Vec<String>,
    /// Set once the `Arrivals(k)` rewrite closed the net ([VER-006]).
    arrivals: Option<ArrivalsApplied>,
    /// Whether quiescence is read strictly, as if no transition were ever reaped
    /// ([TIME-013], default `false`). See [`SmtVerifier::assume_no_reaping`].
    assume_no_reaping: bool,
    /// Whether every firing is read as one atomic step, with no transition split
    /// into a start and a completion ([VER-004], default `false`). See
    /// [`SmtVerifier::assume_atomic_firing`].
    assume_atomic_firing: bool,
    /// The transitions a late executor can reap, by name ([`crate::reaping`]). Named
    /// when `verify()` is entered, off the caller's net, so a rewrite that rebuilds a
    /// transition cannot drop one; the open-net route names them before it strips the
    /// timing. `None` until then.
    reapable: Option<BTreeSet<String>>,
    /// Why the net cannot be verified with its in-flight actions modelled
    /// ([`crate::in_flight`], [VER-004]); every route declines when set.
    in_flight_refusal: Option<String>,
    /// Why a rest ([VER-026]), mint ([NU-010]) or carrier ([NU-051]) declaration names no
    /// transition or place of the caller's net. Judged when `verify()` is entered, before
    /// any rewrite adds a transition or place the caller never declared; every route
    /// declines when set.
    declaration_refusal: Option<String>,
    /// Why no route may answer with the listed rest transitions ([VER-026]), and the
    /// transition it names. Judged with [`Self::declaration_refusal`], on the caller's net.
    rest_refusal: Option<RestRefusal>,
    /// The transitions a closure added to model the environment ([VER-006] `Arrivals`):
    /// they run no action, so the in-flight split leaves them atomic.
    environment_steps: HashSet<String>,
    /// The phases that ran, in the order they started ([VER-003]): what the result's
    /// `attempts` lists. Also says whether Route B ran in the call, which its
    /// fallbacks read ([NU-050]).
    attempts: Vec<RouteAttempt>,
    /// Test seam: replaces the extracted certificate fed to the certificate
    /// check, so tests can prove end-to-end that a corrupt certificate
    /// downgrades the verdict.
    #[cfg(test)]
    certificate_override: Option<String>,
    /// Test seam: replaces the state set decoded from the z3 refutation
    /// proof, so tests can prove end-to-end that an unchainable set
    /// downgrades the verdict and an empty decode leaves it
    /// Violated-unconfirmed.
    #[cfg(test)]
    replay_state_set_override: Option<Vec<Vec<i64>>>,
    /// Test seam: shrinks the replay's node budget, so a test can reach the
    /// exhaustion arm on a small net.
    #[cfg(test)]
    replay_node_budget_override: Option<usize>,
    /// Test seam: cancels the run's token as the Route B that decides a name-blind
    /// `Violated` starts, so a test can stop the run there ([VER-013]).
    #[cfg(test)]
    cancel_at_confirmation: bool,
}

/// Why a `Proven` is refused under [`EnvironmentAnalysisMode::Ignore`] ([VER-006]).
/// Shared by every route that can return `Proven`, so the guards cannot drift apart.
const IGNORE_MODE_VACUITY_REASON: &str =
    "environment places present but not modeled (mode=Ignore); a proof would be vacuous \
     — use AlwaysAvailable or Bounded(k) to model external injection";

/// [VER-006] AC6: the note every route appends to a quiescence verdict on a net that
/// can never come to rest.
const QUIESCENCE_VACUITY_NOTE: &str =
    "NOTE: no marking of this net can be quiescent — a transition is enabled in every \
     marking (an environment-gated one under modelled injection, VER-006). Every \
     quiescence property is therefore vacuously true here, and a `proven` says \
     nothing about the net.\n";

impl<'a> SmtVerifier<'a> {
    /// Creates a verifier for the given net.
    ///
    /// # Panics
    /// Panics per **CORE-043** if a transition declares an output spec but carries
    /// `passthrough()`, so a proof over this net implies a net that can actually run.
    pub fn for_net(net: &'a PetriNet) -> Self {
        require_output_producing_actions(net);
        Self {
            net,
            initial_marking: MarkingStateBuilder::new().build(),
            property: SmtProperty::DeadlockFree,
            env_places: BTreeSet::new(),
            env_mode: EnvironmentAnalysisMode::AlwaysAvailable,
            sink_places: Vec::new(),
            conditional_sinks: Vec::new(),
            budget_places: HashSet::new(),
            mint_transitions: HashSet::new(),
            rest_transitions: BTreeSet::new(),
            // 60 s, as in TypeScript and Java. The phases of [VER-018], [VER-019] and
            // [VER-025] take their budgets from it (the whole of it, half, and an eighth),
            // so a different default decides a query that runs between two of them in one
            // language and not the other.
            timeout_ms: 60_000,
            nu_max_classes: 100_000,
            fragment_mode: FragmentMode::Base,
            carrier_places: HashSet::new(),
            priority_semantics: PrioritySemantics::None,
            certificate_check: true,
            counterexample_replay: true,
            semiflow_invariants: SemiflowMode::Off,
            enumeration_max_classes: 50_000,
            partial_order_reduction: true,
            state_space_cache: None,
            state_space_key: None,
            state_equation: false,
            linear_bound: true,
            // Both on, as in every implementation: a phase verdict carries its own
            // `method` and report, so differing defaults would split the verdict-parity
            // fixtures ([VER-019]).
            state_equation_phase: true,
            firing_bound: true,
            witness_depth: 8,
            total_budget_ms: None,
            timed_counterexample_check: false,
            cancel_token: None,
            env_registration: Vec::new(),
            arrivals: None,
            assume_no_reaping: false,
            assume_atomic_firing: false,
            reapable: None,
            in_flight_refusal: None,
            declaration_refusal: None,
            rest_refusal: None,
            environment_steps: HashSet::new(),
            attempts: Vec::new(),
            #[cfg(test)]
            certificate_override: None,
            #[cfg(test)]
            replay_state_set_override: None,
            #[cfg(test)]
            replay_node_budget_override: None,
            #[cfg(test)]
            cancel_at_confirmation: false,
        }
    }

    /// Sets the initial marking.
    pub fn initial_marking(mut self, marking: MarkingState) -> Self {
        self.initial_marking = marking;
        self
    }

    /// Sets the property to verify.
    pub fn property(mut self, property: SmtProperty) -> Self {
        self.property = property;
        self
    }

    /// Adds environment places.
    pub fn environment_places(mut self, places: impl IntoIterator<Item = String>) -> Self {
        for place in places {
            if self.env_places.insert(place.clone()) {
                self.env_registration.push(place);
            }
        }
        self
    }

    /// Sets the environment analysis mode.
    pub fn environment_mode(mut self, mode: EnvironmentAnalysisMode) -> Self {
        self.env_mode = mode;
        self
    }

    /// Declares expected sink (terminal) places for deadlock-freedom analysis
    /// ([VER-002]): a token resting in one is never stranded, and
    /// `TerminatesAtSink` asks whether one of them was reached.
    pub fn sink_places(mut self, places: impl IntoIterator<Item = String>) -> Self {
        self.sink_places.extend(places);
        self
    }

    /// Declares places where a token may rest **while `marker` holds a token**
    /// ([VER-014]) — a designed terminal such as a halt or pause marker, under
    /// which the work it interrupted legitimately stays where it was delivered.
    ///
    /// `DeadlockFree` then reads a quiescent marking against the union of the
    /// declared sinks, the markers, and every conditional set whose marker is
    /// marked: a token in `p` is stranded only when none of those excuse it. The
    /// marker itself is at rest whenever it is marked, so `sink_places_when(halt,
    /// [])` excuses exactly the halt token. Repeated calls for one marker
    /// accumulate; declarations for several markers union. `TerminatesAtSink` is
    /// unaffected and reads only [`SmtVerifier::sink_places`].
    ///
    /// ```ignore
    /// SmtVerifier::for_net(&net)
    ///     .property(SmtProperty::DeadlockFree)
    ///     .sink_places(["done".to_string()])                          // may always rest
    ///     .sink_places_when("halt", ["inbox".to_string(), "pending".to_string()]) // once halted
    ///     .sink_places_when("pause", ["inbox".to_string()])           // while paused
    /// ```
    ///
    /// An unresolved marker or place contributes nothing, as an unresolved sink
    /// does: a mistyped marker makes the property stricter, never laxer.
    pub fn sink_places_when(
        mut self,
        marker: impl Into<String>,
        places: impl IntoIterator<Item = String>,
    ) -> Self {
        let marker = marker.into();
        let entry = match self.conditional_sinks.iter_mut().find(|c| c.marker == marker) {
            Some(entry) => entry,
            None => {
                self.conditional_sinks.push(ConditionalSinks {
                    marker,
                    places: Vec::new(),
                });
                self.conditional_sinks.last_mut().unwrap()
            }
        };
        // Set-backed dedup keeps declaration order at O(n) rather than O(n²).
        let mut seen: HashSet<String> = entry.places.iter().cloned().collect();
        for place in places {
            if seen.insert(place.clone()) {
                entry.places.push(place);
            }
        }
        self
    }

    /// Declares a ν-net budget place ([NU-040]): a place whose token count bounds
    /// the live correlation pool (it gates fresh-name minting). Declaring at
    /// least one budget place asserts the net lives in the decidable bounded
    /// fragment, so reachability-safety properties over its ν-joins are verified
    /// (over-approximating name equality). Without any budget place, a net that
    /// mints fresh names is treated as unbounded and the verifier returns
    /// `Unknown` ([NU-050]).
    ///
    /// The declaration also states the mint contract of [NU-010] for every
    /// transition that consumes the place: where such a transition writes a
    /// coloured place (a match key, carrier or relay target) without consuming one,
    /// its action writes a name it minted with `fresh_name` in that firing. The ν
    /// routes read those writes as fresh names. See [`SmtVerifier::mint_transition`].
    pub fn budget_place(mut self, place: impl Into<String>) -> Self {
        self.budget_places.insert(place.into());
        self
    }

    /// Declares multiple ν-net budget places. See [`SmtVerifier::budget_place`].
    pub fn budget_places(mut self, places: impl IntoIterator<Item = String>) -> Self {
        self.budget_places.extend(places);
        self
    }

    /// Declares that `transition` mints ([NU-010]): where it writes a coloured place
    /// (a match key, carrier or relay target) without consuming one, its action
    /// writes a name it minted with `fresh_name` in that firing.
    ///
    /// The ν routes (Route A and Route B of [NU-050]) read such a write as a fresh
    /// name, and they cannot check that an action does so: an action may as well
    /// copy a correlation id out of its input, as the stock `fork()` does, and two
    /// copies of one id join at run time. So a transition that writes a coloured
    /// place without consuming one is read as a mint only when it is declared, here
    /// or by consuming a declared [`budget_place`](Self::budget_place). An
    /// undeclared one keeps the net off both routes, and the verifier answers
    /// through the name-blind over-approximation. What the executor writes on
    /// timeout is never a mint, declared or not ([IO-013], [IO-014]). A name that is
    /// not a transition of the net makes the verdict `Unknown`, naming it.
    pub fn mint_transition(mut self, transition: impl Into<String>) -> Self {
        self.mint_transitions.insert(transition.into());
        self
    }

    /// Declares several mint transitions. See [`SmtVerifier::mint_transition`].
    pub fn mint_transitions(mut self, transitions: impl IntoIterator<Item = String>) -> Self {
        self.mint_transitions.extend(transitions);
        self
    }

    /// Lists a rest transition ([VER-026]): a transition that models a step the host takes
    /// only once the net is at rest, such as `next: answer → user_in`, which opens the next
    /// turn of a session. The verifier fires a listed transition only at a marking whose
    /// arcs enable no unlisted one, so the tokens of two turns do not mix. No executor
    /// reads this option.
    ///
    /// The verdict speaks for a host that keeps that premise: at the marking where it takes
    /// the step, no unlisted transition is enabled, no action is in flight and no token
    /// accepted before it is still waiting to enter. The report names the listed
    /// transitions and states the premise; the verifier cannot check the host.
    ///
    /// List every step the host can take at rest. An unlisted `stop: answer → done` beside a
    /// listed `next: answer → user_in` is enabled wherever `next` is, so `next` never fires
    /// and the verdict covers one turn. A route that closes its state graph reports that;
    /// the others do not check it.
    ///
    /// A listed transition must be `immediate` and no ν-join, and no unlisted transition
    /// may have a `deadline` or `window` timing; otherwise the verdict is `Unknown`, naming
    /// the transition. A name that is not a transition of the net makes the verdict
    /// `Unknown`, naming it. Not available with
    /// [`verify_open_net`](crate::open_net::verify_open_net).
    pub fn rest_transition(mut self, transition: impl Into<String>) -> Self {
        self.rest_transitions.insert(transition.into());
        self
    }

    /// Lists several rest transitions. See [`SmtVerifier::rest_transition`].
    pub fn rest_transitions(mut self, transitions: impl IntoIterator<Item = String>) -> Self {
        self.rest_transitions.extend(transitions);
        self
    }

    /// The guard every route applies ([VER-026]), or `None` with no transition listed.
    fn rest_guard(&self) -> Option<RestGuard> {
        (!self.rest_transitions.is_empty()).then(|| RestGuard {
            listed: self.rest_transitions.clone(),
            arrival_steps: self.environment_steps.iter().cloned().collect(),
        })
    }

    /// Why the ν routes decline this net for a rest transition that writes a coloured place
    /// ([VER-026]), or `None`.
    fn rest_coloured_write(&self) -> Option<RestRefusal> {
        if self.rest_transitions.is_empty() {
            return None;
        }
        let coloured = name_fragment::coloured_places(self.net, self.fragment_mode, &self.carrier_places);
        rest_transitions::rest_coloured_write(self.net, &self.rest_transitions, &coloured)
    }

    /// The transitions the ν routes may read as mints ([NU-010]): the declared ones
    /// and those consuming a declared budget place. A rest transition among them never is
    /// one: both routes decline before they read it ([`Self::rest_coloured_write`]).
    fn declared_mints(&self) -> BTreeSet<String> {
        name_fragment::declared_mints(self.net, &self.budget_places, &self.mint_transitions)
    }

    /// Sets the Z3 timeout in milliseconds (default 60 000). It is also the budget of the
    /// state-equation phase ([VER-018]), and twice that of the firing bound ([VER-019]).
    pub fn timeout(mut self, ms: u64) -> Self {
        self.timeout_ms = ms;
        self
    }

    /// Sets the class-count cap for the ν-aware state-class-graph analysis
    /// ([NU-050], Route B). See [`SmtVerifier`]'s `nu_max_classes` field.
    pub fn nu_max_classes(mut self, max: usize) -> Self {
        self.nu_max_classes = max;
        self
    }

    /// Selects the coloured-place fragment for the ν-aware SCG ([NU-051]).
    /// [`FragmentMode::Base`] (default) admits only mint → matched-join;
    /// [`FragmentMode::Extended`] additionally admits the drain/relay
    /// coloured-consumer role and the declared [`SmtVerifier::carrier_place`]s.
    /// If EXTENDED is requested but the net falls outside the coloured-consumer
    /// fragment, [`SmtVerifier::verify`] appends a short "Route B (EXTENDED)
    /// declined" note and verifies via the name-blind pipeline instead ([NU-050]).
    pub fn fragment_mode(mut self, mode: FragmentMode) -> Self {
        self.fragment_mode = mode;
        self
    }

    /// Declares a ν-net carrier place ([NU-051]): an intermediate place that
    /// carries a fresh name from the minting fork onward to a ν-join input, so
    /// the fork co-mints one name into it. Effective only under
    /// [`FragmentMode::Extended`]; ignored under `Base`. A name not present in the
    /// net surfaces as an `Unknown` verdict from [`SmtVerifier::verify`] in either
    /// mode (Rust's fluent builder is infallible), never a silent fall-back.
    pub fn carrier_place(mut self, place: impl Into<String>) -> Self {
        self.carrier_places.insert(place.into());
        self
    }

    /// Declares multiple ν-net carrier places. See [`SmtVerifier::carrier_place`].
    pub fn carrier_places(mut self, places: impl IntoIterator<Item = String>) -> Self {
        self.carrier_places.extend(places);
        self
    }

    /// Selects how the Route-B name-aware analyzer treats transition priority
    /// ([NU-052]). Defaults to [`PrioritySemantics::None`] (priority-blind
    /// over-approximation). [`PrioritySemantics::Conflict`] models the executor's
    /// conflict-only priority resolution, so a lower-priority transition pre-empted
    /// by a conflicting, no-later-ready, strictly-higher-priority one is not
    /// explored — removing spurious dead-letter-drain stalls the eager,
    /// priority-ordered executor never produces.
    ///
    /// The pruning holds only while no pruning transition, and no transition feeding
    /// one, has an action in flight ([VER-004]): `verify` splits all of them into a start
    /// and a completion step, and a pruner pre-empts nothing while its own action runs.
    /// When one of them cannot be split (such as a ν-join or a writer into a coloured place), the
    /// pruning is off for that call and the report says so.
    pub fn priority_semantics(mut self, semantics: PrioritySemantics) -> Self {
        self.priority_semantics = semantics;
        self
    }

    /// Enables or disables the independent certificate check on the proven
    /// IC3/PDR path (default: enabled). With it off, `Proven` rests on the
    /// solver's say-so alone. See [`crate::certificate_check`].
    pub fn certificate_check(mut self, enabled: bool) -> Self {
        self.certificate_check = enabled;
        self
    }

    /// Enables or disables abstract counterexample replay on the violated
    /// flat-path verdict (default: enabled). With it off, the fixpoint query's
    /// counterexample carries no trace. A run one of the phases ahead of that query
    /// reports ([VER-018], [VER-019], [VER-025]) is replayed by the phase itself, so
    /// it keeps its trace and its confirmation either way. See
    /// [`crate::abstract_replay`].
    pub fn counterexample_replay(mut self, enabled: bool) -> Self {
        self.counterexample_replay = enabled;
        self
    }

    /// Also hands the validated **P-semiflows** to the encoders as invariants
    /// ([VER-007]; default: disabled — the encoders then see only the null-space
    /// basis).
    ///
    /// Every validated semiflow is a conservation law in its own right (`y ≥ 0`,
    /// `y·C = 0`, `y·M0` exact, zero weight on every reset / consume-all place), and
    /// the Farkas enumeration returns the *minimal* laws of the net. The null-space
    /// basis the encoders get by default is one basis of many: elimination hands back
    /// rows that fold a reset place into a chain whose other combinations avoid it,
    /// and the H1 guard drops them. On a net with a few reset arcs that can lose every
    /// law of the chains those arcs touch, and without them IC3 has to rediscover the
    /// conservation of each chain — on a ~100-place net it does not within any
    /// practical budget.
    ///
    /// **Turn this on if the net has any `all()` / `at_least(n)` or reset arc on a busy
    /// place** — draining an input queue is the everyday case. Every basis row whose
    /// support touches such a place fails the H1 guard and is dropped, so the encoders
    /// run on a deficient invariant set and nothing in the report says a law is missing
    /// beyond the `Dropped` lines.
    ///
    /// This reaches the **name-coloured** encoder ([NU-050]) as well as the flat one,
    /// and it matters most there. On a 113-place ν-net, whole-net deadlock-freedom went
    /// from `Unknown` after 50 minutes to `Proven` in about 15 seconds with this option
    /// as the only change; on the flat path, reachability-safety queries that timed out
    /// at 120 s close in about a second.
    ///
    /// Soundness is unchanged: the semiflows pass the same exact re-validation as the
    /// basis rows, the union is pure strengthening (`Semiflow.lean`,
    /// `semiflow_union_sound`), and the certificate check re-proves the strengthened
    /// invariant — that check is flat-path only, so a coloured `Proven` reports
    /// `Certificate check: not applicable (name-coloured encoding)`. Off by default so
    /// reports stay byte-equal.
    ///
    /// [`SemiflowMode::Auto`] decides whether the semiflows would add
    /// **information to the encoding**, which is not the same question as whether
    /// they would appear in [`VerificationResult::invariants`] for a caller who
    /// reads them. A complete basis spans every conservation law of the net, so a
    /// semiflow it spans constrains nothing further and IC3 gains nothing from it
    /// — that is why `Auto` skips the enumeration there. But the basis is the
    /// *signed* null-space, and a law it spans need not appear in it in
    /// **non-negative** form; only the Farkas enumeration produces that. A caller
    /// inspecting the invariant list for a law of a given shape — "a non-negative
    /// law weighting the budget place and every running place positively" — can
    /// therefore find nothing on a net that plainly has one. Such a caller should
    /// ask for the union explicitly: `Auto` is the setting to prefer for
    /// verification, not for harvesting.
    pub fn semiflow_invariants(mut self, enabled: impl Into<SemiflowMode>) -> Self {
        self.semiflow_invariants = enabled.into();
        self
    }

    /// Sets the class budget for the bounded state-space enumeration route
    /// ([VER-017]; default 50 000). `0` disables the route, so every query goes
    /// to the SMT pipeline.
    ///
    /// When the state-class graph closes within the budget the property is
    /// decided exactly — sound and complete — and no solver runs. This is what
    /// makes a long pipeline tractable: IC3 needs a frame per stage and its cost
    /// climbs with the cube of the length, while enumeration is linear in the
    /// reachable state space. A forty-node chain (370 places, 1 967 classes)
    /// takes 410 s on the fixpoint path and 0.11 s here.
    ///
    /// When the graph exceeds the budget, a violation in its explored prefix still
    /// stands (a real firing sequence, the shortest within the explored graph);
    /// otherwise the route declines and the SMT pipeline then runs unchanged — it
    /// can only add verdicts, never remove them, and a truncated graph never
    /// proves anything. It is
    /// skipped for ν-nets, which have their own exact route ([NU-050], Route B),
    /// for nets with environment places, whose injection the graph does not
    /// model, and for **timed** nets, where its verdict would be the weaker timed
    /// claim rather than the untimed one the encoders make ([VER-004]).
    pub fn enumeration_max_classes(mut self, max: usize) -> Self {
        self.enumeration_max_classes = max;
        self
    }

    /// Stubborn-set reduction of the enumeration route ([VER-024]), on by default.
    /// For a quiescence property (`DeadlockFree`, `TerminatesAtSink`,
    /// `JoinedOrDeadLettered`, `QuiescentCount`) the route expands, at each class,
    /// only the enabled transitions of one stubborn set. Every reachable dead marking
    /// is kept, so the verdict is unchanged, and a net that forks into independent
    /// subnets closes in about the sum of their state spaces instead of the product.
    /// A violation's witness is the shortest path in the reduced graph, which may be
    /// longer than the shortest run. `false` restores the full graph.
    pub fn partial_order_reduction(mut self, enabled: bool) -> Self {
        self.partial_order_reduction = enabled;
        self
    }

    /// Whether the enumeration reads a stubborn-set reduced graph ([VER-024]): a
    /// quiescence property, on a net without a drained forward ([IO-014]). Arrival steps
    /// beside rest transitions need the full graph ([VER-026]).
    fn stubborn_enumeration(&self) -> bool {
        matches!(
            self.property,
            SmtProperty::DeadlockFree
                | SmtProperty::TerminatesAtSink
                | SmtProperty::JoinedOrDeadLettered { .. }
                | SmtProperty::QuiescentCount { .. }
        ) && self.partial_order_reduction
            && (self.rest_transitions.is_empty() || self.environment_steps.is_empty())
            && branch_outcomes::drained_forward(self.net).is_none()
    }

    /// Shares a caller-owned [`StateSpaceCache`] with this verification
    /// ([VER-017]), so the enumeration route builds the state-class graph of a net
    /// and initial marking once across every query that passes the same cache.
    ///
    /// The graph depends only on the net and its initial marking; the property and
    /// the sinks only read it. A closed graph of `C` classes answers any later
    /// query whose budget exceeds `C`; a truncation at budget `B` makes any later
    /// budget of `B` or less decline at once, without building. The verdict, the
    /// witness and the route are the same with and without the cache; the report
    /// adds one line when a cached graph or a cached truncation was used. Without
    /// this call the behaviour is unchanged.
    ///
    /// ```ignore
    /// let cache = StateSpaceCache::new();
    /// let a = SmtVerifier::for_net(&net).property(p1).state_space_cache(&cache).verify();
    /// let b = SmtVerifier::for_net(&net).property(p2).state_space_cache(&cache).verify(); // no build
    /// ```
    pub fn state_space_cache(mut self, cache: &StateSpaceCache) -> Self {
        self.state_space_cache = Some(cache.clone());
        self
    }

    /// Enables or disables the linear state-equation bound phase ([VER-015];
    /// default: enabled). A reachability-safety property whose violating markings
    /// exceed some `y·M <= y·M0` with `y >= 0`, `y·C <= 0` is then proven
    /// structurally, from one linear query re-checked in exact integer arithmetic,
    /// before any fixpoint search. Disable it to force the IC3/PDR path — for its
    /// certificate, or to exercise the fixpoint engine itself.
    pub fn linear_bound(mut self, enabled: bool) -> Self {
        self.linear_bound = enabled;
        self
    }

    /// Encodes the **state equation** with firing counters ([VER-016]; default:
    /// disabled — the encoding then carries places only).
    ///
    /// The flat encoding gains one counter `n_t` per flat transition and every
    /// transition rule conjoins the marking equation `M' = M0 + C·n'` for each
    /// place whose column is exact (no consume-all / reset arc, not injected).
    /// Every linear consequence of the marking equation — the equality laws of
    /// [VER-005]/[VER-007] **and** the inequality laws `y·M ≤ y·M0` (`y ≥ 0,
    /// y·C ≤ 0`) and their mixed-sign kin, which are what an *ordering* argument
    /// ("both join slots armed means every upstream stage has run, so nothing can
    /// still halt") looks like in linear arithmetic — is then available to Spacer
    /// as a fact rather than a lemma it has to invent. On a 50-place
    /// agent-dispatch workflow, proper completion under conditional sinks went
    /// from `Unknown` after 120 s to `Proven` in 1.5 s with this as the only
    /// change; a 53-place pipeline stage before a join, `Unknown` at 300 s, proves
    /// in under a second.
    ///
    /// The cost is a larger state (places + transitions) and a slower witness
    /// search on genuinely violated properties (about 1.5× on the nets above), so
    /// it is opt-in. Soundness is unchanged: the counters are exact bookkeeping,
    /// the equation holds on every reachable state by construction
    /// (`Strengthening.lean`, the same shape as the equality laws), and the
    /// certificate check re-proves it against the raw step relation, whose only
    /// counter knowledge is the increment. Not applied to the name-coloured
    /// encoding or Route B, which the report says when it applies.
    ///
    /// Not [`SmtVerifier::state_equation_phase`], the [VER-018] pre-phase.
    pub fn state_equation(mut self, enabled: bool) -> Self {
        self.state_equation = enabled;
        self
    }

    /// Enables or disables the **state-equation phase** ([VER-018]; default: enabled).
    ///
    /// Before the fixpoint query, one `QF_LIA` query asks whether a marking the marking
    /// equation admits (`M = M0 + C·n`, `n ≥ 0`, an upper bound on a place a consume-all
    /// or reset arc clears) violates the property; `unsat` proves it. A `sat` candidate
    /// is settled cheapest first: a real run within its firing counts (`Violated`,
    /// confirmed), an initially marked trap it leaves empty, or an inequality `a·M ≤ b`
    /// kept by the exact step relation that excludes it, added before asking again.
    ///
    /// A proof is `SE ∧ refinements`, re-proven by the certificate check and reported
    /// with method `state-equation`; the refinements are the result's discovered
    /// invariants (on a workflow join, `Merge/hasdata <= Merge/ready_0 + Merge/ready_1`).
    /// When nothing settles a candidate the phase steps aside. Flat path only: skipped
    /// for a ν-net and under `Ignore` with environment places. Runs within the full
    /// [`SmtVerifier::timeout`], its certificate check within another. Not
    /// [`SmtVerifier::state_equation`], which adds firing counters inside the fixpoint
    /// encoding.
    pub fn state_equation_phase(mut self, enabled: bool) -> Self {
        self.state_equation_phase = enabled;
        self
    }

    /// Enables or disables the **firing-bound phase** ([VER-019]; default: enabled).
    ///
    /// Weights `r ≥ 0` that every firing lowers by at least one bound every run by
    /// `K = r·M0` firings, so a bounded model check to depth `K` (doubling from 8)
    /// decides the property: a violating run is the replayed counterexample, and none is
    /// a proof with method `bounded-model-check`, which carries no certificate (the
    /// ranking is re-checked exactly). Without such weights the report names the
    /// transitions the marking equation lets repeat, and the fixpoint query decides.
    /// Runs after the state-equation phase, on the same nets, within half the timeout.
    pub fn firing_bound(mut self, enabled: bool) -> Self {
        self.firing_bound = enabled;
        self
    }

    /// Sets the depth of the **bounded witness phase** ([VER-025]; default 8). `0`
    /// disables it: verdict, route and report are then those of the pipeline without it.
    ///
    /// Directly before the flat fixpoint query, one `QF_LIA` query asks for a run of at
    /// most `depth` steps from the initial marking to a violating one, a step being a
    /// transition firing or an environment injection ([VER-006]). A run the solver
    /// finds is replayed under the exact abstract semantics, trimmed of every step it
    /// can lose, and reported `Violated`, confirmed. Anything else — no such run, an
    /// `unknown`, a solver failure, a spent budget, a run that does not replay — leaves
    /// the pipeline as it was and the fixpoint query runs: the depth is a search limit,
    /// so the phase never proves anything.
    ///
    /// A violation is usually a short run, which IC3/PDR can take minutes to dig out of
    /// a wide net and this query finds in milliseconds. A larger depth asks one query at
    /// that depth, not 8 first; its cost grows with the depth and is paid on every
    /// query the fixpoint goes on to prove.
    ///
    /// Flat encoding only: a net on the name-coloured encoding ([NU-050]) never enters
    /// the phase, and neither does a ν-net whose verdict the ν guard would turn into
    /// `Unknown` anyway (a quiescence property, or no budget place). It runs under
    /// `Ignore` with environment places, where a run without injections is still a real
    /// one, and with [`SmtVerifier::counterexample_replay`] off, which governs the replay
    /// of the fixpoint query's counterexample only. Within an eighth of
    /// [`SmtVerifier::timeout`].
    pub fn witness_depth(mut self, depth: usize) -> Self {
        self.witness_depth = depth;
        self
    }

    /// Test seam: substitute the certificate handed to the certificate check.
    #[cfg(test)]
    fn certificate_override(mut self, certificate: impl Into<String>) -> Self {
        self.certificate_override = Some(certificate.into());
        self
    }

    /// Test seam: substitute the state set handed to the abstract replay.
    #[cfg(test)]
    fn replay_state_set_override(mut self, states: Vec<Vec<i64>>) -> Self {
        self.replay_state_set_override = Some(states);
        self
    }

    /// Test seam: shrink the replay's node budget.
    #[cfg(test)]
    fn replay_node_budget(mut self, budget: usize) -> Self {
        self.replay_node_budget_override = Some(budget);
        self
    }

    /// Test seam: cancel the run's token as the confirming Route B starts.
    #[cfg(test)]
    fn cancel_at_confirmation(mut self) -> Self {
        self.cancel_at_confirmation = true;
        self
    }

    /// Runs the verification pipeline.
    ///
    /// Returns a result with verdict, report, and diagnostics.
    ///
    /// This method performs the full 5-phase pipeline:
    /// 1. Flatten the net (XOR expansion)
    /// 2. Structural pre-check (siphon/trap)
    /// 3. Compute P-invariants
    /// 4. Encode as CHC and query Z3 Spacer
    /// 5. Format results
    pub fn verify(mut self) -> VerificationResult {
        // [VER-013] total budget and cancellation: the deadline starts here, before
        // any rewrite, so all of the call's work counts. Without either this is
        // `None` and nothing below consults a deadline.
        let _stop = total_budget::enter(self.total_budget_ms, self.cancel_token.clone());
        // [TIME-013]: the reapable transitions are named on the caller's net.
        self.name_reapable();
        // [VER-026] / [NU-010] / [NU-051]: so are the declarations, as `encode_scripts`
        // judges them.
        self.declaration_refusal = self.unknown_declaration_reason();
        self.rest_refusal = rest_transitions::rest_refusal(self.net, &self.rest_transitions);
        // [CORE-037]: judged on the net as the caller built it, with the
        // environment places the caller registered — the rewrites' arcs are the
        // verifier's own, not the caller's.
        let dead_arcs = self.dead_arc_lines();
        self.with_arrivals(|verifier| verifier.verify_closed(&dead_arcs))
    }

    /// [VER-006] `Arrivals(k)`: closes the net over its environment places with
    /// the [VER-022] arrival construction ([`close_arrivals`]) before any route,
    /// and runs `f` on the closed net, which has no environment places. Any other
    /// mode, or no environment place, runs `f` on `self` unchanged.
    fn with_arrivals<R>(mut self, f: impl for<'b> FnOnce(SmtVerifier<'b>) -> R) -> R {
        let (min, k) = match self.env_mode {
            _ if self.env_places.is_empty() => return f(self),
            EnvironmentAnalysisMode::Arrivals { max_tokens } => (0, max_tokens),
            EnvironmentAnalysisMode::ArrivalsBetween { min_tokens, max_tokens } => {
                if max_tokens < min_tokens {
                    panic!(
                        "EnvironmentAnalysisMode::ArrivalsBetween needs min_tokens <= max_tokens, \
                         got {min_tokens}..{max_tokens} (VER-006)"
                    );
                }
                (min_tokens, max_tokens)
            }
            _ => return f(self),
        };
        let injected = std::mem::take(&mut self.env_registration);
        self.env_places.clear();
        if k == 0 {
            // Nothing is injected: the environment places are ordinary places.
            self.arrivals = Some(ArrivalsApplied { min, k, injected: Vec::new() });
            return f(self);
        }
        let closed = close_arrivals_between(self.net, &self.initial_marking, &injected, min, k);
        let mut verifier = self.on_net(&closed.net);
        verifier.environment_steps.extend(closed.environment.iter().map(|(name, _)| name.clone()));
        verifier.initial_marking = closed.initial_marking.clone();
        verifier.arrivals = Some(ArrivalsApplied { min, k, injected });
        f(verifier)
    }

    /// [`verify`](Self::verify) after the [VER-006] `Arrivals(k)` rewrite, if any.
    fn verify_closed(self, dead_arcs: &[String]) -> VerificationResult {
        self.with_inert_places(|verifier| verifier.verify_terminals(dead_arcs))
    }

    /// [`verify_closed`](Self::verify_closed) after the inert-place rewrite.
    fn verify_terminals(self, dead_arcs: &[String]) -> VerificationResult {
        self.with_in_flight(|verifier, note| verifier.verify_terminals_split(dead_arcs, note))
    }

    /// [VER-004]: runs `f` on the net with every transition whose output some transition
    /// tests non-monotonically split into a start and a completion step
    /// ([`in_flight::split_in_flight`]), with the report line naming them. A net with no
    /// such transition runs `f` on `self` unchanged, so its scripts stay byte-identical.
    /// A net the split cannot express runs `f` with the refusal recorded, and no route
    /// answers. Before the terminal rewrite, so a terminal's inhibitor counts as a test
    /// and also inhibits each completion step. The transitions a closure added stay atomic,
    /// and so do the rest transitions, each one step of the host ([VER-026]).
    ///
    /// Two readings add to the split ([`in_flight::SplitDemand`]): a `QuiescentCount`
    /// with a lower bound on a net with a terminal place
    /// ([`in_flight::quiescent_count_demand`]), and conflict priority where Route B
    /// applies it ([`in_flight::conflict_demand`], [`Self::conflict_pruning_applies`]).
    /// When a transition the conflict demand adds cannot be split, conflict priority is
    /// turned off for this verification instead ([`PrioritySemantics::None`]) and the
    /// report says why ([`in_flight::conflict_off_note`]).
    fn with_in_flight<R>(mut self, f: impl for<'b> FnOnce(SmtVerifier<'b>, Option<String>) -> R) -> R {
        let mut environment = self.environment_steps.clone();
        environment.extend(self.rest_transitions.iter().cloned());
        let base = in_flight::in_flight_transitions(self.net, &environment);
        let terminal = in_flight::quiescent_count_demand(self.net, &self.property);
        let with_terminal = in_flight::in_flight_transitions_for(self.net, &environment, &terminal);
        let conflict = if self.conflict_pruning_applies() {
            in_flight::conflict_demand(self.net, &self.rest_transitions)
        } else {
            in_flight::SplitDemand::default()
        };
        let mut reasons = in_flight::SplitReasons {
            tested: !base.is_empty(),
            terminal: with_terminal.len() > base.len(),
            conflict: !conflict.forced.is_empty(),
        };
        let mut demand = terminal.clone();
        demand.extend(conflict);
        if self.assume_atomic_firing {
            let split = in_flight::in_flight_transitions_for(self.net, &environment, &demand);
            let note = (!split.is_empty()).then(|| in_flight::atomic_assumption_note_for(&split, reasons));
            return f(self, note);
        }
        // [NU-052]: the pruning holds only with every pruner and its feeders split. When
        // one of them cannot be, the pruning is off, not the verification.
        let mut conflict_off: Option<String> = None;
        if reasons.conflict {
            let split = in_flight::in_flight_transitions_for(self.net, &environment, &demand);
            if let Some((t, cause)) = in_flight::first_unsplittable(self.net, &self.carrier_places, &split) {
                conflict_off = Some(in_flight::conflict_off_note(&t, &cause));
                self.priority_semantics = PrioritySemantics::None;
                reasons.conflict = false;
                demand = terminal;
            }
        }
        match in_flight::split_in_flight_for(self.net, &self.carrier_places, &environment, &demand) {
            InFlight::Atomic => f(self, conflict_off),
            InFlight::Split { net, split } => {
                let note = [
                    conflict_off,
                    Some(in_flight::split_note_for(&split, reasons)),
                    Some(in_flight::FLUSH_NOTE.to_string()),
                ];
                f(self.on_net(&net), Some(note.into_iter().flatten().collect()))
            }
            InFlight::Refused { reason } => {
                let mut verifier = self;
                verifier.in_flight_refusal = Some(reason);
                f(verifier, None)
            }
        }
    }

    /// Why a listed rest transition ([VER-026]), a declared mint transition ([NU-010]) or a
    /// carrier place ([NU-051]) cannot be used on `self.net`, in that order. `None` when
    /// every declaration names a member of the net.
    fn unknown_declaration_reason(&self) -> Option<String> {
        rest_transitions::unknown_rest_reason(self.net, &self.rest_transitions)
            .or_else(|| name_fragment::unknown_mint_reason(self.net, &self.mint_transitions))
            .or_else(|| name_fragment::unknown_carrier_reason(self.net, &self.carrier_places))
    }

    /// Whether Route B will read [`PrioritySemantics::Conflict`] ([NU-052]): it is
    /// selected, the property is a name-alignment one ([NU-055]) or the net has a ν-join,
    /// and no transition is read as reapable, since Route B turns the pruning off itself
    /// on a net with one ([`nu_scg_verifier::verify_via_name_scg_reaping`]). Route B
    /// takes every property of a net with a ν-join: first where `verify_net` triggers
    /// it, otherwise to decide a name-blind `Violated` ([`Self::name_blind_violated`]),
    /// which a budget place does not prevent. No other route reads it.
    fn conflict_pruning_applies(&self) -> bool {
        self.priority_semantics == PrioritySemantics::Conflict
            && (self.property.is_name_alignment() || self.net.transitions().iter().any(|t| t.match_spec().is_some()))
            && self.reapable_set().is_empty()
    }

    /// [`verify_terminals`](Self::verify_terminals) after the in-flight split.
    fn verify_terminals_split(mut self, dead_arcs: &[String], in_flight_line: Option<String>) -> VerificationResult {
        // [VER-017]: the state-space cache is keyed on the net every route reads:
        // closed under `Arrivals(k)`, with its inert places, and split in flight
        // ([VER-004]) unless `assume_atomic_firing` kept it atomic. A key taken before
        // the split would let a graph of the atomic net answer a query on the split
        // one. The terminal rewrite below is a function of this net, so the key still
        // determines the graph built from the rewritten one. It adds inhibitors
        // only, so whether the route can apply is the same question on either net.
        if self.state_space_cache.is_some() && self.enumeration_applies() {
            self.state_space_key = Some(StateSpaceKey::new(
                self.net,
                &self.initial_marking,
                self.stubborn_enumeration(),
                self.rest_guard(),
            ));
        }
        // [EXEC-042] / [VER-014]: a net's own terminal places apply with no
        // restatement by the caller. A net without them is verified exactly as
        // before.
        let rewritten = inhibit_on_terminals(self.net);
        let verifier = match &rewritten {
            None => {
                let net = self.net;
                self.on_net(net)
            }
            Some(rewritten) => self.on_net(rewritten).with_net_terminals(),
        };
        let timed = verifier.timed_check_setup();
        let arrivals_line = verifier.arrivals.as_ref().map(ArrivalsApplied::report_line);
        // [TIME-013] / [VER-004]: Route B keeps timing, so its assumption line differs.
        let reaping_lines = (verifier.reaping_line(false), verifier.reaping_line(true));
        // [VER-026]: the listed rest transitions and the premise on the host.
        let rest_line = (!verifier.rest_transitions.is_empty())
            .then(|| format!("{}\n", rest_transitions::rest_note(&verifier.rest_transitions)));
        let result = verifier.verify_net();
        let reaping_line =
            if result.route == VerificationRoute::NuScg { reaping_lines.1 } else { reaping_lines.0 };
        let notes: String = [reaping_line, in_flight_line, rest_line].into_iter().flatten().collect();
        finish(result, &timed, dead_arcs, arrivals_line.as_deref(), (!notes.is_empty()).then_some(notes.as_str()))
    }

    /// [CORE-072] / [VER-001]: runs `f` on the net plus one arc-less place for every
    /// place the initial marking marks that the net does not declare. Such a place is
    /// inert — its tokens are kept and nothing moves them — but it is a place of the
    /// verified net: its token strands a quiescent marking, counts towards a bound and
    /// is its own trivial P-invariant, and a property may name it ([VER-003] AC5).
    /// Every route reads this one net; the flattener built its place list from the
    /// declared places alone, so the SMT routes used to verify a different marking than
    /// the enumeration did. A marking with no such place runs `f` on `self` unchanged,
    /// so its scripts stay byte-identical. After the [VER-006] arrivals rewrite and
    /// before the [EXEC-042] terminal rewrite, so a terminal excuses an inert place.
    fn with_inert_places<R>(self, f: impl for<'b> FnOnce(SmtVerifier<'b>) -> R) -> R {
        match inert_places_net(self.net, &self.initial_marking) {
            None => f(self),
            Some(net) => f(self.on_net(&net)),
        }
    }

    /// Whether the bounded state-space enumeration route ([VER-017]) runs on this
    /// configuration: no ν-join, no environment place, a positive budget and an
    /// untimed net.
    fn enumeration_applies(&self) -> bool {
        !self.net.transitions().iter().any(|t| t.match_spec().is_some())
            && self.env_places.is_empty()
            && self.enumeration_max_classes > 0
            && scg_verifier::is_untimed(self.net)
    }

    /// Runs the enumeration route, through the state-space cache when one is set.
    /// Returns the outcome, the report line saying so when the cache answered, and the rest
    /// transitions no edge of the graph fires ([VER-026]), empty when the graph did not
    /// close.
    fn enumerate(&self) -> (ScgOutcome, Option<String>, Vec<String>) {
        let stubborn = self.stubborn_enumeration();
        let rest = self.rest_guard();
        let never_fired = |graph: &StateClassGraph| match &rest {
            Some(rest) if graph.is_complete() => {
                rest.never_fired(&graph.edges().iter().map(|e| e.transition_name.as_str()).collect())
            }
            _ => Vec::new(),
        };
        let build = |budget: usize| {
            if stubborn {
                StateClassGraph::build_stubborn(self.net, &self.initial_marking, budget, rest.as_ref())
            } else {
                StateClassGraph::build_at_rest(self.net, &self.initial_marking, budget, rest.as_ref())
            }
        };
        let (Some(cache), Some(key)) = (&self.state_space_cache, &self.state_space_key) else {
            let graph = build(self.enumeration_max_classes);
            let outcome = scg_verifier::decide_over_state_space(
                &graph,
                &self.initial_marking,
                &self.property,
                &self.sink_places,
                &self.conditional_sinks,
            );
            return (outcome, None, never_fired(&graph));
        };
        let budget = self.enumeration_max_classes;
        let lookup = cache.lookup(key.clone(), budget, || build(budget));
        let decide = |graph: &StateClassGraph, as_prefix: bool| {
            let read = if as_prefix {
                scg_verifier::decide_over_prefix
            } else {
                scg_verifier::decide_over_state_space
            };
            read(
                graph,
                &self.initial_marking,
                &self.property,
                &self.sink_places,
                &self.conditional_sinks,
            )
        };
        match lookup {
            StateSpaceLookup::Built(graph) => (decide(&graph, false), None, never_fired(&graph)),
            // Stopped while waiting on a concurrent build ([VER-013]).
            StateSpaceLookup::Stopped => (ScgOutcome::Stopped { class_count: 0 }, None, Vec::new()),
            StateSpaceLookup::Reused(graph) => {
                let line = format!(
                    "Bounded state-space enumeration: reused cached state space ({} classes) \
                     (VER-017).\n",
                    graph.class_count()
                );
                (decide(&graph, false), Some(line), never_fired(&graph))
            }
            // The cached graph — a remembered truncation, or a closed graph larger
            // than this budget — is read as an explored prefix ([VER-017]): a
            // violation in it stands, nothing is proven from it. The line names
            // this query's budget, as the truncation line that follows it does,
            // not the budget the cached truncation was found at.
            StateSpaceLookup::Declined(graph) => match decide(&graph, true) {
                decided @ ScgOutcome::Decided { .. } => {
                    let line = format!(
                        "Bounded state-space enumeration: cached truncation at {budget} classes \
                         (VER-017); its explored prefix ({} classes) was read.\n",
                        graph.class_count()
                    );
                    (decided, Some(line), Vec::new())
                }
                _ => {
                    let line = format!(
                        "Bounded state-space enumeration: cached truncation at {budget} classes \
                         (VER-017); verifying via the SMT pipeline.\n"
                    );
                    (ScgOutcome::Truncated { class_count: budget }, Some(line), Vec::new())
                }
            },
        }
    }

    /// Re-targets this configuration at `net`, every option carried over. The
    /// terminal-place rewrite ([EXEC-042]) builds a net the caller never held,
    /// so the borrow changes.
    fn on_net<'b>(self, net: &'b PetriNet) -> SmtVerifier<'b> {
        SmtVerifier {
            net,
            initial_marking: self.initial_marking,
            property: self.property,
            env_places: self.env_places,
            env_mode: self.env_mode,
            sink_places: self.sink_places,
            conditional_sinks: self.conditional_sinks,
            budget_places: self.budget_places,
            mint_transitions: self.mint_transitions,
            rest_transitions: self.rest_transitions,
            timeout_ms: self.timeout_ms,
            nu_max_classes: self.nu_max_classes,
            fragment_mode: self.fragment_mode,
            carrier_places: self.carrier_places,
            priority_semantics: self.priority_semantics,
            certificate_check: self.certificate_check,
            counterexample_replay: self.counterexample_replay,
            semiflow_invariants: self.semiflow_invariants,
            enumeration_max_classes: self.enumeration_max_classes,
            partial_order_reduction: self.partial_order_reduction,
            state_space_cache: self.state_space_cache,
            state_space_key: self.state_space_key,
            state_equation: self.state_equation,
            linear_bound: self.linear_bound,
            state_equation_phase: self.state_equation_phase,
            firing_bound: self.firing_bound,
            witness_depth: self.witness_depth,
            total_budget_ms: self.total_budget_ms,
            timed_counterexample_check: self.timed_counterexample_check,
            cancel_token: self.cancel_token,
            env_registration: self.env_registration,
            arrivals: self.arrivals,
            assume_no_reaping: self.assume_no_reaping,
            assume_atomic_firing: self.assume_atomic_firing,
            reapable: self.reapable,
            in_flight_refusal: self.in_flight_refusal,
            declaration_refusal: self.declaration_refusal,
            rest_refusal: self.rest_refusal,
            environment_steps: self.environment_steps,
            attempts: self.attempts,
            #[cfg(test)]
            certificate_override: self.certificate_override,
            #[cfg(test)]
            replay_state_set_override: self.replay_state_set_override,
            #[cfg(test)]
            replay_node_budget_override: self.replay_node_budget_override,
            #[cfg(test)]
            cancel_at_confirmation: self.cancel_at_confirmation,
        }
    }

    /// Adds the rest-set half of the net's terminal places ([VER-014]): each
    /// terminal `P` becomes a sink, then `sink_places_when(P, all places)`,
    /// after the caller's own declarations and in terminal declaration order.
    fn with_net_terminals(mut self) -> Self {
        let net = self.net;
        let all_places = all_place_names(net);
        for p in net.terminals() {
            if !self.sink_places.iter().any(|s| s == p.name()) {
                self.sink_places.push(p.name().to_string());
            }
        }
        for p in net.terminals() {
            self = self.sink_places_when(p.name(), all_places.iter().cloned());
        }
        self
    }

    /// [`verify`](Self::verify) on `self.net` as given: the terminal rewrite
    /// has already been applied, or there was none. The result lists every phase that
    /// ran ([VER-003]); an `Unknown` the pipeline left on a budgeted reachability-safety
    /// query goes to Route B first ([NU-050], [`Self::route_b_on_unknown`]).
    fn verify_net(mut self) -> VerificationResult {
        let start = Instant::now();
        let result = self.pipeline(start);
        let mut result = self.route_b_on_unknown(result, start);
        result.attempts = std::mem::take(&mut self.attempts);
        result
    }

    /// The routes of [`verify_net`](Self::verify_net) up to its first answer, each
    /// phase that runs recorded in `self.attempts`.
    fn pipeline(&mut self, start: Instant) -> VerificationResult {
        let mut report = String::new();
        // [VER-013]: step `$phase` on `$route`; `Unknown` once a total budget ran out.
        let mut route = VerificationRoute::Unavailable;
        macro_rules! step {
            ($phase:expr, $route:expr, $stats:expr) => {
                if total_budget::step($phase) {
                    return budget_exhausted_result(&mut report, start, route, $stats);
                }
                route = $route;
            };
        }

        // [VER-013]: a call cancelled before it started, or with its total budget
        // already spent, returns the stop's reason before any other exit.
        step!(NET_PREPARATION, VerificationRoute::Unavailable, net_statistics(self.net));

        // Before ANY route. Each of them answers a property naming an absent place
        // vacuously — the ν name-partition graph and the enumeration graph find no
        // class marking a place that cannot be marked, the linear bound drops the
        // conjunct and separates a strictly stronger demand — and each returns
        // before the flat encoder's own refusal below could fire, so the guard has
        // to sit above all of them or it guards nothing.
        if let Some(name) = unresolved_property_place_in_net(self.net, &self.property) {
            let reason = format!(
                "property names a place that does not resolve in the net ('{name}'); \
                 refusing to certify (the encoding would be vacuously proven)"
            );
            self.record(NET_PREPARATION, VerificationRoute::Unavailable, AttemptOutcome::Refused, reason.clone());
            report.push_str(&format!("Downgraded to UNKNOWN: {reason}\n"));
            let elapsed_ms = start.elapsed().as_millis() as u64;
            return build_result(
                Verdict::Unknown { reason },
                VerificationRoute::Unavailable,
                report,
                elapsed_ms,
                VerificationStatistics {
                    places: self.net.places().len(),
                    transitions: self.net.transitions().len(),
                    invariants_found: 0,
                    structural_result: "n/a (unresolved property place)".into(),
                },
                Diagnostics::none(),
            );
        }

        // ν-net awareness ([NU-040], [NU-050]). A transition with a match spec
        // joins by name equality; the untimed encoder reads it name-blind (name
        // equality assumed satisfiable). That over-approximates the net for
        // reachability-safety bounds (`Proven` holds: the real net fires fewer
        // joins) unless a join drains a match key, but NOT for quiescence-based
        // properties (deadlock / joined-or-dead-lettered), which the name-blind
        // firing distorts. The ν guard turns those cases into `Unknown`, and a
        // name-blind `Violated` is decided by `name_blind_violated`.
        let has_match = self.net.transitions().iter().any(|t| t.match_spec().is_some());
        // [NU-050]: computed once, read by every name-blind `Proven` exit.
        let key_drains = name_fragment::key_drains(self.net);
        let nu_bounded = !self.budget_places.is_empty();
        // [NU-055]: a name-alignment property goes to Route B whatever the shape of the
        // net, ahead of every other routing test (a declared budget place included), and
        // nothing else decides it.
        let name_alignment = self.property.is_name_alignment();
        // The `Property:` line carries the sink declarations ([VER-002], [VER-014])
        // in declaration order: `<description> (sinks: a, b; when h: c)`.
        let sink_desc = describe_sinks(&self.sink_places, &self.conditional_sinks);
        let describe = |desc: String| match &sink_desc {
            Some(sinks) => format!("{desc} ({sinks})"),
            None => desc,
        };

        // [NU-010] / [NU-051]: a declared mint transition or carrier place that is not in
        // the caller's net is a typo, and a typo'd declaration would silently leave a real
        // mint undeclared or let two fork branches mint independent names. Fail loudly,
        // in either fragment mode, before any route.
        if let Some(reason) = self.declaration_refusal.clone() {
            self.record(NET_PREPARATION, VerificationRoute::Unavailable, AttemptOutcome::Refused, reason.clone());
            let elapsed_ms = start.elapsed().as_millis() as u64;
            report.push_str(&format!("Property: {}\n", describe(self.property.description())));
            report.push_str(&format!("UNKNOWN: {reason}\n"));
            report.push_str(&format!("\nElapsed: {elapsed_ms}ms\n"));
            return build_result(
                Verdict::Unknown { reason },
                VerificationRoute::Unavailable,
                report,
                elapsed_ms,
                VerificationStatistics {
                    places: self.net.places().len(),
                    transitions: self.net.transitions().len(),
                    invariants_found: 0,
                    structural_result: "n/a".into(),
                },
                Diagnostics::none(),
            );
        }

        // [VER-001]: every later step may read a transition by its name, so no route answers for
        // a net in which two share one. Read off the rewritten net, so a step a closure added
        // counts too.
        if let Some((transition, reason)) = shared_name_refusal(self.net) {
            self.record(NET_PREPARATION, VerificationRoute::Unavailable, AttemptOutcome::Refused, reason.clone())
                .transition = Some(transition);
            let elapsed_ms = start.elapsed().as_millis() as u64;
            report.push_str(&format!("Property: {}\n", describe(self.property.description())));
            report.push_str(&format!("UNKNOWN: {reason}\n"));
            report.push_str(&format!("\nElapsed: {elapsed_ms}ms\n"));
            return build_result(
                Verdict::Unknown { reason },
                VerificationRoute::Unavailable,
                report,
                elapsed_ms,
                VerificationStatistics {
                    places: self.net.places().len(),
                    transitions: self.net.transitions().len(),
                    invariants_found: 0,
                    structural_result: "n/a (shared transition name)".into(),
                },
                Diagnostics::none(),
            );
        }

        // [VER-006] AC3: every route below models a `Bounded(k)` environment place as a
        // source holding at most `k`, which is the executor only within the premises.
        // Outside them a `Proven` can miss a firing and a `Violated` can report a rest
        // the executor never reaches, so no route answers.
        if let Some(reason) = crate::environment::bounded_premise_violation(
            self.net,
            &self.initial_marking,
            &self.env_places,
            &self.env_mode,
        ) {
            self.record(NET_PREPARATION, VerificationRoute::Unavailable, AttemptOutcome::Refused, reason.clone());
            let elapsed_ms = start.elapsed().as_millis() as u64;
            report.push_str(&format!("Property: {}\n", describe(self.property.description())));
            report.push_str(&format!("UNKNOWN: {reason}\n"));
            report.push_str(&format!("\nElapsed: {elapsed_ms}ms\n"));
            return build_result(
                Verdict::Unknown { reason },
                VerificationRoute::Unavailable,
                report,
                elapsed_ms,
                VerificationStatistics {
                    places: self.net.places().len(),
                    transitions: self.net.transitions().len(),
                    invariants_found: 0,
                    structural_result: "n/a (Bounded(k) premises)".into(),
                },
                Diagnostics::none(),
            );
        }

        // [VER-026]: what cannot be listed, or stand unlisted beside a listed transition,
        // whatever `assume_no_reaping` says.
        if let Some(RestRefusal { reason, transition }) = self.rest_refusal.clone() {
            self.record(NET_PREPARATION, VerificationRoute::Unavailable, AttemptOutcome::Refused, reason.clone())
                .transition = Some(transition);
            let elapsed_ms = start.elapsed().as_millis() as u64;
            report.push_str(&format!("Property: {}\n", describe(self.property.description())));
            report.push_str(&format!("UNKNOWN: {reason}\n"));
            report.push_str(&format!("\nElapsed: {elapsed_ms}ms\n"));
            return build_result(
                Verdict::Unknown { reason },
                VerificationRoute::Unavailable,
                report,
                elapsed_ms,
                VerificationStatistics {
                    places: self.net.places().len(),
                    transitions: self.net.transitions().len(),
                    invariants_found: 0,
                    structural_result: "n/a (rest transitions)".into(),
                },
                Diagnostics::none(),
            );
        }

        // [VER-004]: every route fires a transition atomically. A net whose in-flight
        // actions matter and that the split cannot express gets no answer from any of
        // them.
        if let Some(reason) = self.in_flight_refusal.clone() {
            self.record(NET_PREPARATION, VerificationRoute::Unavailable, AttemptOutcome::Refused, reason.clone());
            let elapsed_ms = start.elapsed().as_millis() as u64;
            report.push_str(&format!("Property: {}\n", describe(self.property.description())));
            report.push_str(&format!("UNKNOWN: {reason}\n"));
            report.push_str(&format!("\nElapsed: {elapsed_ms}ms\n"));
            return build_result(
                Verdict::Unknown { reason },
                VerificationRoute::Unavailable,
                report,
                elapsed_ms,
                VerificationStatistics {
                    places: self.net.places().len(),
                    transitions: self.net.transitions().len(),
                    invariants_found: 0,
                    structural_result: "n/a (in-flight actions)".into(),
                },
                Diagnostics::none(),
            );
        }

        // [NU-054]: BASE reads a join's coloured output as a re-mint whatever it
        // declares, so a relay declaration changes nothing there. Say so, and name
        // the mode that uses it.
        if has_match && self.fragment_mode == FragmentMode::Base {
            let ignored = relay_declarations(&self.net);
            if !ignored.is_empty() {
                report.push_str(&format!(
                    "NOTE: ν relay declarations ignored under BASE fragment mode (NU-054): {}; \
                     select fragment_mode(FragmentMode::Extended) to analyse the joins as relays.\n\n",
                    ignored.join(", ")
                ));
            }
        }

        // [NU-010]: a transition that writes a coloured place without consuming one and is
        // not declared to mint keeps the net off both ν routes, and so does a rest
        // transition that writes one ([VER-026]). Name it where a route declines or the ν
        // guard answers Unknown.
        let off_nu = self.off_nu_routes(has_match, name_alignment);
        let off_nu_pointer = off_nu.pointer();

        // ν-net Route B ([NU-050]): the name-aware state-class-graph name-partition
        // quotient decides ν-join correlation EXACTLY — including name×time and
        // quiescence — without a budget. It "fills the gaps" the SMT / Route A path
        // cannot answer exactly: quiescence properties on a ν-net, and unbudgeted
        // reachability-safety. Budgeted, untimed reachability-safety in Route A's
        // fragment stays on Route A below (this trigger is false there). If the net
        // is outside the supported fragment, `verify_via_name_scg` returns None and
        // we fall through to the existing pipeline (which applies the sound Unknown
        // downgrade for these cases). A name-alignment property ([NU-055]) never falls
        // through: Route B alone decides it.
        if name_alignment || (has_match && (!is_reachability_safety(&self.property) || !nu_bounded)) {
            step!(
                ROUTE_B_PHASE,
                VerificationRoute::NuScg,
                net_statistics(self.net)
            );
            let route_b = self.run_route_b(name_alignment, self.priority_semantics);
            // Route B truncating to Unknown on a bounded quiescence ν-net is not the
            // final word: defer to the scalable Route A coloured IC3/PDR encoder
            // ([NU-053]) below instead of returning Unknown here.
            let defer_to_route_a = !name_alignment
                && matches!(&route_b, RouteB::Ran { outcome, .. } if matches!(outcome.verdict, Verdict::Unknown { .. })
                    && !is_reachability_safety(&self.property)
                    && nu_bounded);
            let mut marked_coloured: Option<String> = None;
            match route_b {
                RouteB::Declined(reason) => {
                    self.record_route_b_decline(reason.clone(), None);
                    let property = describe(self.property.description());
                    return self.route_b_declined(report, &property, "Declined under environment injection", reason, start);
                }
                RouteB::Ran { mut outcome, quiescence_vacuous, end } if !defer_to_route_a => {
                    let property = describe(self.property.description());
                    self.route_b_section(&mut outcome, quiescence_vacuous, name_alignment, &property, &mut report);
                    self.record_route_b(&outcome, &end);
                    return self.route_b_result(outcome, report, start);
                }
                RouteB::Ran { outcome, end, .. } => {
                    self.record_route_b(&outcome, &end);
                    report.push_str(
                        "ν-net Route B inconclusive (name-partition truncated); deferring to \
                         Route A coloured IC3/PDR ([NU-053]).\n",
                    );
                }
                RouteB::Outside if !name_alignment => self.record_route_b_decline(
                    fragment_decline(self.fragment_mode, off_nu_pointer.as_deref()),
                    off_nu.first(),
                ),
                RouteB::Outside => {}
                RouteB::MarkedColoured(place) => {
                    if !name_alignment {
                        self.record_route_b_decline(marked_coloured_decline(&place), None);
                    }
                    marked_coloured = Some(place);
                }
            }
            // [NU-055]: outside the fragment no other route decides a name-alignment
            // property.
            if name_alignment {
                let reason =
                    name_alignment_decline(&self.property, self.fragment_mode, off_nu_pointer.as_deref());
                self.record_route_b_decline(reason.clone(), off_nu.first());
                let property = describe(self.property.description());
                return self.route_b_declined(report, &property, "Declined", reason, start);
            }
            // EXTENDED was requested but Route B built no graph: the net is outside the
            // coloured-consumer fragment (classify declined), or a coloured place starts
            // marked. Surface a short note instead of a silent cliff, then verify via the
            // name-blind pipeline below ([NU-051], §5 diagnosability). That pipeline is
            // no over-approximation on a net with a key drain, where the ν guard refuses
            // its `Proven` ([NU-050]).
            if let Some(pointer) = off_nu_pointer.as_deref().filter(|_| !defer_to_route_a) {
                report.push_str(&format!("ν-net Route B declined: {pointer}.\n"));
            } else if self.fragment_mode == FragmentMode::Extended && !defer_to_route_a {
                let why = marked_coloured.as_deref().map_or_else(
                    || EXTENDED_DECLINE.to_string(),
                    |place| format!("ν-net Route B (EXTENDED) declined: {}", marked_coloured_decline(place)),
                );
                report.push_str(&format!("{why}; {NAME_BLIND_INSTEAD}\n"));
            }
        }

        let enumeration_route = !has_match
            && self.env_places.is_empty()
            && self.enumeration_max_classes > 0
            && scg_verifier::is_untimed(self.net);

        // Linear state-equation bound ahead of the enumeration ([VER-015]): one query
        // proves in milliseconds what a graph that does not close spends its whole
        // class budget on before the bound below is reached. Not on a net with a
        // drained forward, whose flat net is not the net ([VER-001] AC5): the
        // enumeration decides those. A missing solver skips it; the enumeration needs
        // none.
        let mut early_flat: Option<FlatNet> = None;
        let mut bound_tried = false;
        if enumeration_route
            && self.linear_bound
            && is_reachability_safety(&self.property)
            && branch_outcomes::drained_forward(self.net).is_none()
        {
            step!(LINEAR_BOUND, VerificationRoute::Smt, net_statistics(self.net));
            let flat = self.flatten();
            let property = canonical_property(&flat, &self.property);
            if unresolved_property_place(&flat, &property).is_none() {
                match Z3Solver::resolve() {
                    Err(reason) => {
                        report.push_str(&format!(
                            "Linear state-equation bound (VER-015): skipped, z3 unavailable ({reason})\n"
                        ));
                        self.record(
                            LINEAR_BOUND,
                            VerificationRoute::Structural,
                            AttemptOutcome::Declined,
                            format!("skipped, z3 unavailable ({reason})"),
                        );
                    }
                    Ok(solver) => {
                        bound_tried = true;
                        report.push_str(
                            "Linear state-equation bound (VER-015), before the state-space enumeration:\n",
                        );
                        let from = report.len();
                        if let Some(rendered) = self.linear_bound_proof(
                            &flat,
                            &property,
                            &self.env_injection(),
                            &solver,
                            &mut report,
                        ) {
                            report.push_str("  P-invariants: not computed (proven before the encoding is built)\n");
                            report.push_str(&cert_not_applicable("structural proof"));
                            report.push_str("Result: property proven structurally (linear state-equation bound)\n");
                            report.push_str(
                                "  Linear state-equation bound: y >= 0 with y.C <= 0 gives y.M <= y.M0 on every\n",
                            );
                            report.push_str("  reachable marking, and the violating markings exceed it (VER-015).\n");
                            report.push_str(&format!("  {rendered}\n"));
                            let elapsed_ms = start.elapsed().as_millis() as u64;
                            report.push_str(&format!("\nElapsed: {}ms\n", elapsed_ms));
                            let result = build_result(
                                Verdict::Proven {
                                    method: "structural".into(),
                                    inductive_invariant: None,
                                },
                                VerificationRoute::Structural,
                                report,
                                elapsed_ms,
                                flat_statistics(&flat, 0, "n/a (linear state-equation bound)"),
                                Diagnostics::none(),
                            );
                            self.record_end(LINEAR_BOUND, false, &result);
                            return result;
                        }
                        let reason = hand_over_reason(&report, from, &[LINEAR_BOUND_LABEL]);
                        self.record_unknown(LINEAR_BOUND, VerificationRoute::Structural, reason);
                        report.push('\n');
                    }
                }
            }
            early_flat = Some(flat);
        }

        // Bounded state-space enumeration ([VER-017]): when the state-class graph
        // closes within the budget it decides the property exactly, with no solver
        // at all — the answer for the narrow, deep state spaces a workflow net
        // produces, where IC3 needs a frame per pipeline stage. Skipped for ν-nets
        // (Route B above is their exact route) and for nets with environment
        // places, whose injection the graph does not model; on truncation the SMT
        // pipeline below runs unchanged.
        if enumeration_route {
            step!(ENUMERATION, VerificationRoute::Enumeration, net_statistics(self.net));
            let (enumerated, cache_line, never_fired) = self.enumerate();
            match enumerated {
                ScgOutcome::Decided {
                    verdict,
                    trace,
                    transitions,
                    class_count,
                    truncated,
                } => {
                    let elapsed_ms = start.elapsed().as_millis() as u64;
                    if let Some(line) = &cache_line {
                        report.push_str(line);
                    }
                    report.push_str("=== Bounded state-space enumeration (VER-017) ===\n");
                    report.push_str(&format!("Property: {}\n", describe(self.property.description())));
                    report.push_str(&format!("State classes: {class_count}\n"));
                    if self.stubborn_enumeration() {
                        report.push_str("Stubborn-set reduction (VER-024): on\n");
                    }
                    report.push_str(
                        "P-invariants: not computed (no encoding is built on this route)\n",
                    );
                    if truncated {
                        // [VER-017]: a violation in the explored prefix of a graph
                        // that did not close.
                        report.push_str(&scg_verifier::prefix_note(
                            "state-class graph",
                            self.enumeration_max_classes,
                        ));
                    } else {
                        report.push_str(scg_verifier::NOTE_ENUMERATED);
                    }
                    if !never_fired.is_empty() {
                        report.push_str(&rest_transitions::rest_never_fired_note(&never_fired));
                        report.push('\n');
                    }
                    if !transitions.is_empty() {
                        report.push_str(&format!(
                            "Counterexample trace: {} states, {} transitions\n",
                            trace.len(),
                            transitions.len()
                        ));
                    }
                    report.push_str(&format!("\nElapsed: {elapsed_ms}ms\n"));
                    // The graph path IS a firing sequence, so a violation is
                    // ordered and confirmed by construction; there is nothing left
                    // to replay.
                    let confirmed = verdict.is_violated().then_some(true);
                    let result = build_result(
                        verdict,
                        VerificationRoute::Enumeration,
                        report,
                        elapsed_ms,
                        VerificationStatistics {
                            places: self.net.places().len(),
                            transitions: self.net.transitions().len(),
                            invariants_found: 0,
                            structural_result: "n/a (state-space enumeration)".into(),
                        },
                        Diagnostics {
                            trace: DecodedTrace { trace, transitions },
                            confirmed,
                            ..Diagnostics::none()
                        },
                    );
                    self.record_end(ENUMERATION, false, &result);
                    return result;
                }
                // The total budget or a cancellation stopped the build
                // ([VER-013]), and the graph says nothing about the net.
                ScgOutcome::Stopped { class_count } => {
                    report.push_str(&format!(
                        "Bounded state-space enumeration stopped after {class_count} classes by \
                         {} (VER-013).\n",
                        stop_cause()
                    ));
                    let stats = net_statistics(self.net);
                    return budget_exhausted_result(&mut report, start, route, stats);
                }
                ScgOutcome::Truncated { .. } => {
                    if let Some(line) = &cache_line {
                        report.push_str(line);
                    }
                    report.push_str(&format!(
                        "Bounded state-space enumeration truncated at {} classes (VER-017); \
                         verifying via the SMT pipeline.\n",
                        self.enumeration_max_classes
                    ));
                    let max = self.enumeration_max_classes;
                    self.record(
                        ENUMERATION,
                        VerificationRoute::Enumeration,
                        AttemptOutcome::Truncated,
                        format!("truncated at {max} classes (VER-017)"),
                    )
                    .limit = Some(AttemptLimit::new("enumeration_max_classes", max as u64));
                }
            }
        }

        // [IO-014]: a timeout forward of an `All` / `AtLeast` input deposits the whole
        // drained batch, a marking-dependent count. Route B and the enumeration above
        // resolve it from the marking each firing drains, exactly as the executor does
        // (`branch_outcomes::Deposit::Drained`), so they decide such a net. Every route
        // below reads the flat net, whose post vectors are constants — the structural
        // pre-check, the P-invariants, the linear bound, the VER-018 / VER-019 phases,
        // the CHC fixpoint query and Route A — so a `Proven` from any of them would be
        // about a different net. Refuse here, after the graph routes and before the
        // first linear one: every exit below this point is then covered ([VER-003] AC5).
        // The linear bound ahead of the enumeration skips such a net, so none ran before.
        if let Some(forward) = branch_outcomes::drained_forward(self.net) {
            let reason = forward.reason();
            self.record("flattening", VerificationRoute::Unavailable, AttemptOutcome::Refused, reason.clone());
            report.push_str(&format!("Downgraded to UNKNOWN: {reason}\n"));
            let elapsed_ms = start.elapsed().as_millis() as u64;
            return build_result(
                Verdict::Unknown { reason },
                VerificationRoute::Unavailable,
                report,
                elapsed_ms,
                VerificationStatistics {
                    places: self.net.places().len(),
                    transitions: self.net.transitions().len(),
                    invariants_found: 0,
                    structural_result: "n/a (drained forward)".into(),
                },
                Diagnostics::none(),
            );
        }

        // Phase 1: Flatten
        step!("flattening", VerificationRoute::Smt, net_statistics(self.net));
        report.push_str("=== Phase 1: Net Flattening ===\n");
        let flat = early_flat.take().unwrap_or_else(|| self.flatten());
        report.push_str(&format!(
            "Places: {}, Transitions: {} (flat: {})\n\n",
            flat.place_count,
            self.net.transitions().len(),
            flat.transitions.len()
        ));

        // [VER-013] Script determinism: the encoders receive the sink places and
        // the property's place lists in place-index order, so the emitted script
        // does not depend on the order the caller listed them in.
        let sink_places = canonical_place_order(&flat, &self.sink_places);
        let property = canonical_property(&flat, &self.property);

        // Environment bounds (legacy post-cap) and the injection map (VER-006).
        // env_injection drives the env-injection CHC rule, the incidence-matrix
        // injector columns, and the relaxed deadlock check. None = unbounded
        // (AlwaysAvailable), Some(k) = Bounded(k); Ignore models no injection.
        let env_bounds: Vec<(String, usize)> = match &self.env_mode {
            EnvironmentAnalysisMode::Bounded { max_tokens } => self
                .env_places
                .iter()
                .map(|name| (name.clone(), *max_tokens))
                .collect(),
            _ => Vec::new(),
        };
        let env_injection = self.env_injection();
        // Resolved injector place indices for the incidence matrix.
        let env_inject_indices: Vec<usize> = env_injection
            .iter()
            .filter_map(|(name, _)| flat.place_index.get(name).copied())
            .collect();

        // [VER-013]: the siphon/trap search, the semiflow enumeration and the
        // colour-slot simplex also poll the stop inside their loops; one that gives up
        // early is caught by the next step, since the stop is sticky.
        step!(STRUCTURAL_PRE_CHECK, VerificationRoute::Smt, flat_statistics(&flat, 0, "n/a"));

        // Phase 2: Structural pre-check
        report.push_str("=== Phase 2: Structural Analysis ===\n");
        // The siphon search is exponential in the worst case, so it runs only when a
        // `NoPotentialDeadlock` answer could return `Proven` below.
        // Commoner's theorem rules out dead markings only: a net with a reapable
        // transition can also rest where one is still enabled ([VER-002],
        // [TIME-013]), so it is left to the encoders, which read that.
        let structural_candidate = matches!(property, SmtProperty::DeadlockFree)
            && !has_match
            && !flat.transitions.iter().any(|t| t.reapable)
            && commoner_applies(&flat)
            && sink_places.is_empty()
            && self.conditional_sinks.is_empty()
            && self.env_places.is_empty();
        let structural_result = if structural_candidate {
            Some(structural_check::structural_check(&flat, &self.initial_marking))
        } else {
            None
        };
        let structural_str = match &structural_result {
            None => "n/a (not a deadlock-freedom proof candidate)",
            Some(StructuralCheckResult::NoPotentialDeadlock) => "no potential deadlock",
            Some(StructuralCheckResult::PotentialDeadlock) => "potential deadlock detected",
            Some(StructuralCheckResult::Inconclusive) => "inconclusive",
        };
        report.push_str(&format!("Result: {structural_str}\n\n"));
        if structural_candidate && structural_result != Some(StructuralCheckResult::NoPotentialDeadlock) {
            self.record_unknown(STRUCTURAL_PRE_CHECK, VerificationRoute::Structural, structural_str.to_string());
        }

        // If structural analysis proves deadlock-freedom and we're checking that property,
        // we can return early. Skipped when environment places are registered: the
        // siphon/trap analysis runs on the closed net and is blind to env injection
        // (VER-006), so its early proof could be unsound — fall through to the
        // (injection-aware) SMT encoding instead. Skipped too on any net Commoner's
        // theorem does not govern (`commoner_applies`) — that guard is what makes
        // this a proof rather than a guess, and it was missing.
        if structural_result == Some(StructuralCheckResult::NoPotentialDeadlock) {
            let elapsed_ms = start.elapsed().as_millis() as u64;
            report.push_str("Deadlock freedom proven structurally (Commoner's theorem).\n");
            report.push_str(&cert_not_applicable("structural proof"));
            let result = build_result(
                Verdict::Proven {
                    method: "structural".into(),
                    inductive_invariant: None,
                },
                VerificationRoute::Structural,
                report,
                elapsed_ms,
                flat_statistics(&flat, 0, structural_str),
                Diagnostics::none(),
            );
            self.record_end(STRUCTURAL_PRE_CHECK, false, &result);
            return result;
        }

        step!(
            "P-invariant computation",
            VerificationRoute::Smt,
            flat_statistics(&flat, 0, structural_str)
        );

        // Phase 3: P-invariants
        report.push_str("=== Phase 3: P-Invariants ===\n");
        let matrix = IncidenceMatrix::from_flat_net(&flat, &env_inject_indices);
        // Exact re-validation between computation and use: the encoders conjoin each
        // invariant into the CHC transition-rule BODIES, where a numerically wrong
        // equality (the elimination is unchecked i64) removes reachable successors
        // and could certify a false `Proven`. Only invariants that re-verify exactly
        // (checked i128: y·C = 0 componentwise, constant = y·M0) reach an encoder;
        // the rest are dropped with a report line below.
        let validation = p_invariant::validate_invariants_exact(
            p_invariant::compute_p_invariants(&matrix, &self.initial_marking, &flat.places),
            &matrix,
            &self.initial_marking,
            &flat,
        );
        let invariants = validation.valid;
        // P-semiflows (non-negative conservation laws), validated the same way before
        // the union may conjoin them.
        //
        // Computed ONLY when the union will read them ([VER-007]). Nothing else does:
        // the colour-slot bound of the name-coloured encoder ([NU-053]) is a linear
        // program over the incidence matrix (`slot_bound_lp`), not a semiflow search.
        // The enumeration is worst-case exponential — the minimal semiflows of `k`
        // independent diamonds in series number 2^k — so running it for a caller who
        // did not ask for it is a large cost, and on a wide net an uncatchable one: the
        // heap it exhausts aborts the process rather than returning a verdict. Skipping
        // it is invisible to every other phase.
        //
        // `Auto`: compute them exactly when the basis LOST a law to the H1 guard,
        // which is the condition the option exists for — a consume-all / reset arc
        // on a busy place drops every basis row whose support touches it, and the
        // semiflows are the minimal laws that avoid it. On a net with a complete
        // basis they add nothing and cost the enumeration, so `Auto` skips them
        // there. The drops are already known at this point, so this decides in ONE
        // pass rather than running the pipeline twice to read its own report.
        let basis_lost_a_law = validation
            .dropped
            .iter()
            .any(|d| d.contains("Strengthening.lean H1"));
        let union_wanted = self.semiflow_invariants == SemiflowMode::On
            || (self.semiflow_invariants == SemiflowMode::Auto && basis_lost_a_law);
        let semiflow_validation = if union_wanted {
            p_invariant::validate_invariants_exact(
                p_invariant::compute_p_semiflows(&matrix, &self.initial_marking, &flat.places),
                &matrix,
                &self.initial_marking,
                &flat,
            )
        } else {
            p_invariant::InvariantValidation {
                valid: Vec::new(),
                dropped: Vec::new(),
            }
        };
        let semiflows = semiflow_validation.valid;
        report.push_str(&format!("Found {} P-invariant(s)\n", invariants.len()));
        // [VER-007]: the minimal conservation laws, as extra invariants for the
        // encoders. The report line is emitted only when enabled so default reports
        // stay byte-identical (AC2/AC3).
        if self.semiflow_invariants == SemiflowMode::Auto {
            report.push_str(if basis_lost_a_law {
                "  Semiflow union: ON (auto — the basis lost a law to the H1 guard)\n"
            } else {
                "  Semiflow union: off (auto — the basis is complete, so the semiflows would add \
no constraint the encoding does not already have; they may still differ in FORM)\n"
            });
        }
        let invariants = if union_wanted {
            let (strengthened, added) =
                p_invariant::strengthen_with_semiflows(invariants, &semiflows);
            report.push_str(&format!("  Semiflows encoded as invariants: {added}\n"));
            strengthened
        } else {
            invariants
        };
        // [VER-013] Canonical invariant order (support, weights, constant), so the
        // strengthened rule bodies and the certificate candidate read the same in
        // every implementation whatever order the elimination produced them in.
        let mut invariants = invariants;
        invariants.sort_by(|a, b| {
            a.support
                .cmp(&b.support)
                .then_with(|| a.weights.cmp(&b.weights))
                .then_with(|| a.constant.cmp(&b.constant))
        });

        for (i, inv) in invariants.iter().enumerate() {
            let terms: Vec<String> = inv
                .support
                .iter()
                .map(|&pid| {
                    if inv.weights[pid] == 1 {
                        flat.places[pid].clone()
                    } else {
                        format!("{}·{}", inv.weights[pid], flat.places[pid])
                    }
                })
                .collect();
            report.push_str(&format!(
                "  I{}: {} = {}\n",
                i,
                terms.join(" + "),
                inv.constant
            ));
        }

        append_invariant_drop_report(&mut report, &validation.dropped, "P-invariant");
        append_invariant_drop_report(&mut report, &semiflow_validation.dropped, "P-semiflow");

        let is_covered = p_invariant::is_covered_by_invariants(&invariants, flat.place_count);
        if is_covered {
            report.push_str("All places covered by invariants (structurally bounded)\n");
        }

        // A quiescence property on a net that can never come to rest is vacuously
        // true: the verdict would be `Proven` whatever the net does. Say so
        // ([VER-006] AC6), or the caller reads an empty claim as a guarantee about
        // their workflow.
        if !is_reachability_safety(&property)
            && smt_encoder::quiescence_unreachable(
                &flat,
                &smt_encoder::resolve_env_injection(&flat, &env_injection),
            )
        {
            report.push_str(QUIESCENCE_VACUITY_NOTE);
        }
        report.push('\n');

        // Phase 4: SMT Encode + Query
        report.push_str("=== Phase 4: SMT Verification ===\n");
        report.push_str(&format!("Property: {}\n", describe(property.description())));

        // [VER-013] One z3 process per query. Resolve the executable before any
        // encoding work so a missing or too-old solver is reported as such. The
        // `--version` probe is a process too: none starts once the total budget
        // has run out.
        if total_budget::cut() {
            let stats = flat_statistics(&flat, invariants.len(), structural_str);
            return budget_exhausted_result(&mut report, start, route, stats);
        }
        let solver = match Z3Solver::resolve() {
            Ok(solver) => {
                report.push_str(&format!("  Solver: z3 {}\n", solver.version()));
                solver
            }
            Err(reason) => {
                report.push_str(&format!("  Solver: z3 unavailable ({reason})\n"));
                report.push_str(&format!("Result: UNKNOWN ({reason})\n"));
                self.record(
                    IC3_QUERY,
                    VerificationRoute::Smt,
                    AttemptOutcome::Declined,
                    format!("z3 unavailable ({reason})"),
                );
                let elapsed_ms = start.elapsed().as_millis() as u64;
                return build_result(
                    Verdict::Unknown { reason },
                    VerificationRoute::Unavailable,
                    report,
                    elapsed_ms,
                    flat_statistics(&flat, invariants.len(), structural_str),
                    Diagnostics {
                        invariants,
                        ..Diagnostics::none()
                    },
                );
            }
        };

        if has_match && nu_bounded && !env_injection.is_empty() {
            report.push_str(
                "  ν-encoding: name-blind over-approximation (the name-coloured encoding does not\n  model environment injection, VER-006)\n",
            );
        }
        if has_match && nu_bounded {
            if let Some(reason) = self.coloured_arrival_reason() {
                report.push_str(&format!("  ν-encoding: name-blind over-approximation ({reason})\n"));
            }
            if let Some(RestRefusal { reason, .. }) = self.rest_coloured_write() {
                report.push_str(&format!("  ν-encoding: name-blind over-approximation ({reason})\n"));
            }
        }

        // A property naming a place outside the net would encode to a vacuous
        // violation predicate (`false` proves anything), and its linear demand
        // ([VER-015]) would be that of a stricter property. Refuse before any query,
        // as the coloured path does, so a mis-named place never silently certifies.
        // Not gated on the coloured plan, which is built only after the linear bound
        // (below): the plan's own refusal reads the same flat net, so the gate never
        // separated the two.
        if let Some(name) = unresolved_property_place(&flat, &property) {
            let reason = format!(
                "property names a place that does not resolve in the net ('{name}'); \
                 refusing to certify (the encoding would be vacuously proven)"
            );
            self.record(NET_PREPARATION, VerificationRoute::Unavailable, AttemptOutcome::Refused, reason.clone());
            report.push_str(&format!("Downgraded to UNKNOWN: {reason}\n"));
            let elapsed_ms = start.elapsed().as_millis() as u64;
            return build_result(
                Verdict::Unknown { reason },
                VerificationRoute::Unavailable,
                report,
                elapsed_ms,
                flat_statistics(&flat, invariants.len(), structural_str),
                Diagnostics {
                    invariants,
                    ..Diagnostics::none()
                },
            );
        }

        // Linear state-equation bound ([VER-015]): a reachability-safety property
        // whose violating markings exceed some `y·M <= y·M0` with `y >= 0`,
        // `y·C <= 0` is proven structurally, without the fixpoint search — the
        // ordering arguments IC3 does not invent on pipeline-shaped nets. Also on a
        // net with a name-coloured plan, before that query ([NU-053]): the flat state
        // equation is name-blind and over-approximates the ν semantics on a net without
        // a key drain, which a net with a plan is, so its `Proven` holds there too (the
        // ν guard refuses it on a net with one, [NU-050]), and the coloured IC3 times out on bounds this
        // proves in milliseconds (its slot count is a multiple of the budget). Not
        // proven: the coloured query decides, with its verdict and notes. Skipped
        // under `Ignore` with environment places, where VER-006 refuses every
        // `Proven`. A property naming a place the net lacks never gets here: it is
        // refused before any route ([VER-003] AC5). Sent once per run: a net that
        // tried it ahead of the enumeration already has its answer in the report.
        if !bound_tried
            && self.linear_bound
            && is_reachability_safety(&property)
            && !self.ignores_environment()
        {
            let stats = flat_statistics(&flat, invariants.len(), structural_str);
            step!(LINEAR_BOUND, VerificationRoute::Smt, stats);
            let from = report.len();
            if let Some(rendered) =
                self.linear_bound_proof(&flat, &property, &env_injection, &solver, &mut report)
            {
                report.push_str(&cert_not_applicable("structural proof"));
                report.push_str("Result: property proven structurally (linear state-equation bound)\n");
                report.push_str(
                    "  Linear state-equation bound: y >= 0 with y.C <= 0 gives y.M <= y.M0 on every\n",
                );
                report.push_str("  reachable marking, and the violating markings exceed it (VER-015).\n");
                report.push_str(&format!("  {rendered}\n"));
                let verdict = apply_nu_guard(
                    Verdict::Proven {
                        method: "structural".into(),
                        inductive_invariant: None,
                    },
                    has_match,
                    nu_bounded,
                    false,
                    &key_drains,
                    &property,
                    off_nu_pointer.as_deref(),
                    &mut report,
                );
                self.record_guarded(
                    LINEAR_BOUND,
                    VerificationRoute::Structural,
                    false,
                    &verdict,
                    &key_drains,
                    &off_nu,
                );
                let elapsed_ms = start.elapsed().as_millis() as u64;
                report.push_str(&format!("\nElapsed: {}ms\n", elapsed_ms));
                return build_result(
                    verdict,
                    VerificationRoute::Structural,
                    report,
                    elapsed_ms,
                    flat_statistics(&flat, invariants.len(), structural_str),
                    Diagnostics {
                        invariants,
                        ..Diagnostics::none()
                    },
                );
            }
            let reason = hand_over_reason(&report, from, &[LINEAR_BOUND_LABEL]);
            self.record_unknown(LINEAR_BOUND, VerificationRoute::Structural, reason);
        }

        // State-equation phase ([VER-018]), then the firing bound ([VER-019]): flat path
        // only. Not on a ν-net, whose matched transitions the flat encoding treats
        // name-blind and which has exact routes of its own, and not under `Ignore` with
        // environment places, where [VER-006] refuses every `Proven`. Neither phase
        // returns through `apply_nu_guard`, which is safe only because this requires
        // `!has_match`, where that guard is the identity.
        let flat_phases = !has_match && !self.ignores_environment();
        let phase_context = PhaseContext {
            flat: &flat,
            property: &property,
            sink_places: &sink_places,
            env_bounds: &env_bounds,
            env_injection: &env_injection,
            solver: &solver,
            prop_desc: describe(property.description()),
            invariants: &invariants,
            structural_str,
            start,
        };
        let stats = || flat_statistics(&flat, invariants.len(), structural_str);
        if flat_phases && self.state_equation_phase {
            step!(STATE_EQUATION_PHASE, VerificationRoute::Smt, stats());
            let from = report.len();
            if let Some(result) = self.state_equation_decision(&phase_context, &mut report) {
                self.record_end(STATE_EQUATION_PHASE, false, &result);
                return result;
            }
            let reason = hand_over_reason(&report, from, &["Status", "Certificate check"]);
            self.record_unknown(STATE_EQUATION_PHASE, VerificationRoute::Smt, reason);
        }
        if flat_phases && self.firing_bound {
            step!(FIRING_BOUND_PHASE, VerificationRoute::Smt, stats());
            let from = report.len();
            if let Some(result) = self.firing_bound_decision(&phase_context, &mut report) {
                self.record_end(FIRING_BOUND_PHASE, false, &result);
                return result;
            }
            let reason = hand_over_reason(&report, from, &["Status"]);
            self.record_unknown(FIRING_BOUND_PHASE, VerificationRoute::Smt, reason);
        }

        // ν-net refinement (NU-050 #1, Route A). For a budget-declared ν-net in the
        // supported mint→matched-join fragment, encode names as a finite colour set
        // (k = the colour-slot bound: the floor of a linear program's optimum, re-checked
        // exactly, which bounds the coloured tokens and so the live names) with
        // same-colour join matching, instead of the name-blind over-approximation.
        // This rules out counterexamples that would equate two distinct names. A
        // verdict holds while the declared mints and the coloured consumers keep their
        // contracts ([NU-010], [NU-051]). Reachability-safety AND quiescence ([NU-053])
        // properties are both routed here; a net outside the fragment keeps the flat
        // encoding.
        //
        // Built only after the linear bound, which never needs it: a structural Proven
        // skips the plan and its slot-bound simplex. Nothing above reads the plan.
        // [VER-003]: the colour-slot bound is listed only when it set no `k`.
        let mut slot_declined: Option<String> = None;
        let (coloured_plan, coloured_encoding) = match self.coloured_attempt(
            &flat,
            &property,
            &invariants,
            |coloured| {
                // The simplex is a solver-free loop under [VER-013]: its own step, and a
                // poll before every pivot. A stop already due is charged to the step
                // before and ends the query at the next step; skip the work.
                if total_budget::step(COLOUR_SLOT_BOUND) {
                    return slot_bound_lp::LpAnswer::Stopped;
                }
                slot_bound_lp::solve(&flat, &self.initial_marking, coloured)
            },
            |bound| {
                if let Some(line) = bound.report_line() {
                    if bound.k().is_none() {
                        slot_declined = Some(line.trim_start().trim_start_matches("Colour-slot bound: ").to_string());
                    }
                    report.push_str(&line);
                    report.push('\n');
                }
            },
            &sink_places,
            &env_injection,
        ) {
            Some((plan, encoding)) => (Some(plan), encoding),
            None => (None, None),
        };
        if let Some(reason) = slot_declined {
            self.record(COLOUR_SLOT_BOUND, VerificationRoute::Smt, AttemptOutcome::Declined, reason);
        }

        // Bounded witness phase ([VER-025]): on the flat encoding, directly before its
        // fixpoint query. A run it replays is the verdict; anything else changes
        // nothing below.
        if coloured_plan.is_none() && self.witness_phase_applies(&property, has_match, nu_bounded) {
            step!(WITNESS_PHASE, VerificationRoute::Smt, stats());
            if let Some(result) = self.witness_decision(&phase_context, has_match, &off_nu, &mut report) {
                return result;
            }
        }

        step!(IC3_QUERY, VerificationRoute::Smt, stats());
        let by_name = coloured_plan.is_some();
        let encoding = if let Some(plan) = &coloured_plan {
            report.push_str(&format!(
                "  ν-encoding: name-coloured (colour-slot bound k={}; {} coloured place(s))\n",
                plan.k,
                plan.coloured.len()
            ));
            report.push_str(&name_fragment::contract_note(plan.mints(), plan.relays()));
            match coloured_encoding {
                Some(enc) => enc,
                None => {
                    // The property names a place that does not resolve in the net
                    // (e.g. a typo'd bound/pending place). Emitting the encoding
                    // anyway would certify a vacuous `Proven`; refuse and report
                    // Unknown so a mis-named place never silently certifies.
                    let reason = "property names a place that does not resolve in the net; \
                        refusing to certify (the encoding would be vacuously Proven)"
                        .to_string();
                    self.record(IC3_QUERY, VerificationRoute::Smt, AttemptOutcome::Refused, reason.clone()).by_name =
                        by_name;
                    report.push_str(&format!("Downgraded to UNKNOWN: {reason}\n"));
                    let elapsed_ms = start.elapsed().as_millis() as u64;
                    return build_result(
                        Verdict::Unknown { reason },
                        VerificationRoute::Unavailable,
                        report,
                        elapsed_ms,
                        flat_statistics(&flat, invariants.len(), structural_str),
                        Diagnostics {
                            invariants: invariants.clone(),
                            ..Diagnostics::none()
                        },
                    );
                }
            }
        } else {
            let encoding = smt_encoder::encode_net(
                &flat,
                &self.initial_marking,
                &property,
                &invariants,
                &sink_places,
                &env_bounds,
                &env_injection,
                &smt_encoder::EncodeOptions {
                    // C3: request the refutation proof the replay decoder reads.
                    produce_proofs: self.counterexample_replay,
                    conditional_sinks: &self.conditional_sinks,
                    state_equation: self.state_equation,
                },
            );
            if self.state_equation {
                report.push_str(&format!(
                    "  State equation: encoded over {} firing counters (VER-016)\n",
                    encoding.counter_count
                ));
            }
            encoding
        };
        if self.state_equation && coloured_plan.is_some() {
            report.push_str("  State equation: not applied (name-coloured encoding)\n");
        }

        // Run Z3 Spacer
        let phase = if coloured_plan.is_some() { "horn-coloured" } else { "horn" };
        let z3_result = run_z3_spacer(&encoding.smt2, &solver, self.timeout_ms, phase);

        let (mut verdict, decoded_trace, discovered_invariants) =
            process_z3_result(&z3_result, &mut report);
        let solver_unknown = match &verdict {
            Verdict::Unknown { reason } => Some(reason.clone()),
            _ => None,
        };

        // Guard against silent vacuous proofs (VER-006): in Ignore mode the encoding
        // does not model env injection, so env-gated transitions never fire and ANY
        // safety bound is trivially "proven". Refuse to certify — downgrade to Unknown.
        if matches!(verdict, Verdict::Proven { .. }) && self.ignores_environment() {
            let reason = IGNORE_MODE_VACUITY_REASON.to_string();
            report.push_str(&format!("Downgraded to UNKNOWN: {reason}\n"));
            verdict = Verdict::Unknown { reason };
        }

        let verdict = apply_nu_guard(
            verdict,
            has_match,
            nu_bounded,
            coloured_plan.is_some(),
            &key_drains,
            &property,
            off_nu_pointer.as_deref(),
            &mut report,
        );
        // [VER-003]: the query's entry, settled once the checks below have spoken.
        let ic3 = self.attempts.len();
        match solver_unknown {
            Some(reason) => {
                self.record_unknown(IC3_QUERY, VerificationRoute::Smt, reason);
            }
            None => self.record_guarded(IC3_QUERY, VerificationRoute::Smt, by_name, &verdict, &key_drains, &off_nu),
        }
        self.attempts[ic3].by_name = by_name;

        if verdict.is_proven() && coloured_plan.is_none() && self.certificate_check {
            step!("certificate check", VerificationRoute::Smt, stats());
        }
        let _ = route; // the last step's route is not read again
        let verdict = self.certificate_phase(
            verdict,
            &flat,
            &property,
            &sink_places,
            &invariants,
            &env_bounds,
            &env_injection,
            coloured_plan.is_some(),
            &solver,
            &mut report,
        );

        let (mut verdict, mut decoded_trace, mut counterexample_confirmed) = self.replay_phase(
            verdict,
            &z3_result,
            &flat,
            &property,
            &sink_places,
            &env_bounds,
            &env_injection,
            coloured_plan.is_some(),
            encoding.counter_count,
            decoded_trace,
            &mut report,
        );

        // [NU-050]: a name-blind `Violated` on a net with match transitions may join two
        // different names. Only a replayed counterexample says which transitions it
        // fires.
        if verdict.is_violated() && has_match && coloured_plan.is_none() {
            let fired = (counterexample_confirmed == Some(true)).then_some(&decoded_trace);
            let prop_desc = describe(property.description());
            match self.name_blind_violated(&flat, fired, &prop_desc, &off_nu, ic3, &mut report) {
                NameBlindViolated::Keep => {}
                NameBlindViolated::RouteB(outcome) => return self.route_b_result(outcome, report, start),
                NameBlindViolated::Unknown(reason) => {
                    report.push_str(&format!("Downgraded to UNKNOWN: {reason}\n"));
                    verdict = Verdict::Unknown { reason };
                    decoded_trace = DecodedTrace::empty();
                    counterexample_confirmed = None;
                }
            }
        }

        // [VER-003] AC7: a fixpoint `Violated` on the flat encodings is a claim
        // about the untimed abstraction, as the pre-fixpoint witnesses say too.
        if verdict.is_violated() && coloured_plan.is_none() {
            report.push_str("\n  WARNING: This counterexample is in UNTIMED semantics.\n");
            report.push_str("  It may be spurious if timing constraints prevent this sequence.\n");
        }

        self.settle(ic3, &verdict, decoded_trace.transitions.len());

        let elapsed_ms = start.elapsed().as_millis() as u64;

        report.push_str(&format!("\nElapsed: {}ms\n", elapsed_ms));

        build_result(
            verdict,
            VerificationRoute::Smt,
            report,
            elapsed_ms,
            flat_statistics(&flat, invariants.len(), structural_str),
            Diagnostics {
                invariants,
                discovered: discovered_invariants,
                trace: decoded_trace,
                confirmed: counterexample_confirmed,
            },
        )
    }

    /// The SMT-LIB2 scripts [`SmtVerifier::verify`] would send to z3 for this
    /// configuration, without running a solver ([VER-013] AC1): the HORN query
    /// (flat, or name-coloured when a declared budget puts the net on Route A's
    /// exact encoding) and, for the flat encoding, the certificate-check script
    /// built around [`placeholder_certificate`]. This is what the cross-language
    /// golden tests diff byte for byte. Route B, the structural pre-check and the
    /// unresolved-place refusal are bypassed: it is what Route A encodes. `bound`
    /// is the linear state-equation query ([VER-015]) exactly when `verify()` would
    /// send it: flat path, enabled, not refused by [VER-006], and a property with
    /// a linear demand (else `None`). `witness` is the bounded witness query
    /// ([VER-025]) exactly where that phase runs: the flat encoding,
    /// [`witness_depth`](Self::witness_depth) above 0, and not a ν-net with a
    /// quiescence property or no budget place (else `None`).
    ///
    /// [`SemiflowMode::Auto`] is honoured here exactly as `verify()` honours it —
    /// the union happens when the basis lost a law to the H1 guard — so the script
    /// this reports is the script the pipeline would send. It used to be read as
    /// [`SemiflowMode::Off`], which made the parity goldens able to pin something
    /// `verify()` never emits.
    ///
    /// # Panics
    /// When a listed rest transition ([`rest_transition`](Self::rest_transition)) or a
    /// declared mint transition ([`mint_transition`](Self::mint_transition)) is not a
    /// transition of the net, or a declared carrier place
    /// ([`carrier_place`](Self::carrier_place)) is not a place of it, with the reason
    /// [`verify`](Self::verify) answers `Unknown` with
    /// ([`name_fragment::unknown_mint_reason`], [`name_fragment::unknown_carrier_reason`]):
    /// scripts without the declaration would not be the ones the caller asked about. When
    /// the rest transitions make every route refuse ([VER-026]) or two transitions share a
    /// name ([VER-001]), with that reason. And
    /// for a name-alignment property ([NU-055]): only Route B decides it, and Route B
    /// sends no script, so there is none to return.
    pub fn encode_scripts(mut self) -> EncodedScripts {
        // [NU-055]: only Route B, which sends no script, decides a name-alignment property.
        if self.property.is_name_alignment() {
            panic!("{}", self.property.route_b_only_reason());
        }
        if let Some(reason) = self.unknown_declaration_reason() {
            panic!("{reason}");
        }
        if let Some((_, reason)) = shared_name_refusal(self.net) {
            panic!("{reason}");
        }
        if let Some(RestRefusal { reason, .. }) = rest_transitions::rest_refusal(self.net, &self.rest_transitions) {
            panic!("{reason}");
        }
        self.name_reapable();
        // [VER-006] and [EXEC-042]: the same rewrites `verify()` applies; none
        // without `Arrivals(k)` or terminals, so those scripts stay byte-identical
        // ([EXEC-042] AC8).
        // [VER-004]: and the in-flight split, none on a net that needs no split.
        self.with_arrivals(|verifier| {
            verifier.with_inert_places(|verifier| {
                verifier.with_in_flight(|verifier, _| match inhibit_on_terminals(verifier.net) {
                    None => verifier.encode_net_scripts(),
                    Some(rewritten) => {
                        verifier.on_net(&rewritten).with_net_terminals().encode_net_scripts()
                    }
                })
            })
        })
    }

    fn encode_net_scripts(self) -> EncodedScripts {
        let flat = self.flatten();
        let sink_places = canonical_place_order(&flat, &self.sink_places);
        let property = canonical_property(&flat, &self.property);

        let env_bounds: Vec<(String, usize)> = match &self.env_mode {
            EnvironmentAnalysisMode::Bounded { max_tokens } => self
                .env_places
                .iter()
                .map(|name| (name.clone(), *max_tokens))
                .collect(),
            _ => Vec::new(),
        };
        let env_injection = self.env_injection();
        let env_inject_indices: Vec<usize> = env_injection
            .iter()
            .filter_map(|(name, _)| flat.place_index.get(name).copied())
            .collect();

        let matrix = IncidenceMatrix::from_flat_net(&flat, &env_inject_indices);
        let basis = p_invariant::validate_invariants_exact(
            p_invariant::compute_p_invariants(&matrix, &self.initial_marking, &flat.places),
            &matrix,
            &self.initial_marking,
            &flat,
        );
        // `Auto` decides from the same fact here as in verify() — whether the basis
        // lost a law to the H1 guard — so the script this reports is the script that
        // would be sent. Deciding it differently would let the parity goldens pin
        // something the pipeline never emits ([VER-013] AC1).
        let basis_lost_a_law = basis
            .dropped
            .iter()
            .any(|d| d.contains("Strengthening.lean H1"));
        let invariants = basis.valid;
        // Same gate as verify(): the semiflows only when the union reads them.
        let scripts_has_match = self.net.transitions().iter().any(|t| t.match_spec().is_some());
        let union_wanted = self.semiflow_invariants == SemiflowMode::On
            || (self.semiflow_invariants == SemiflowMode::Auto && basis_lost_a_law);
        let semiflows = if union_wanted {
            p_invariant::validate_invariants_exact(
                p_invariant::compute_p_semiflows(&matrix, &self.initial_marking, &flat.places),
                &matrix,
                &self.initial_marking,
                &flat,
            )
            .valid
        } else {
            Vec::new()
        };
        let mut invariants = if union_wanted {
            p_invariant::strengthen_with_semiflows(invariants, &semiflows).0
        } else {
            invariants
        };
        invariants.sort_by(|a, b| {
            a.support
                .cmp(&b.support)
                .then_with(|| a.weights.cmp(&b.weights))
                .then_with(|| a.constant.cmp(&b.constant))
        });

        // The colour-slot bound is solved bare: no deadline is bound here, so the
        // simplex's polls do nothing and the script carries the `k` verify() would use.
        let attempt = self.coloured_attempt(
            &flat,
            &property,
            &invariants,
            |coloured| slot_bound_lp::solve(&flat, &self.initial_marking, coloured),
            |_| {},
            &sink_places,
            &env_injection,
        );
        // The linear bound query ([VER-015]) exactly when verify() would send it,
        // before the coloured query on a net with a plan. A pairwise mutual exclusion
        // over three or more places sends one query per pair; this is the first.
        let bound = if self.linear_bound
            && !self.ignores_environment()
        {
            let env_inject = smt_encoder::resolve_env_injection(&flat, &env_injection);
            property.linear_parts().first().and_then(|part| {
                linear_bound::encode_linear_bound(&flat, &self.initial_marking, part, &env_inject)
            })
        } else {
            None
        };
        // The state-equation query ([VER-018]) exactly when verify() would send it, so
        // this mirrors `flat_phases` there — no plan conjunct, since `!scripts_has_match`
        // already implies one.
        let state_equation = if !scripts_has_match
            && self.state_equation_phase
            && !self.ignores_environment()
        {
            let env_inject = smt_encoder::resolve_env_injection(&flat, &env_injection);
            Some(state_equation_query::encode_state_equation_query(
                &flat,
                &self.initial_marking,
                &property,
                &sink_places,
                &env_inject,
                &self.conditional_sinks,
                &[],
            ))
        } else {
            None
        };
        if let Some((_, Some(enc))) = attempt {
            return EncodedScripts {
                horn: enc.smt2,
                certificate: None,
                coloured: true,
                bound,
                state_equation,
                witness: None,
            };
        }
        // The bounded witness query ([VER-025]) exactly when verify() would send it:
        // ahead of the flat HORN query, under the gate verify() applies.
        let witness = self
            .witness_phase_applies(&property, scripts_has_match, !self.budget_places.is_empty())
            .then(|| {
                bounded_run::encode_witness_query(
                    &flat,
                    &self.initial_marking,
                    &property,
                    &sink_places,
                    &self.conditional_sinks,
                    &smt_encoder::resolve_env_injection(&flat, &env_injection),
                    self.witness_depth,
                )
            });

        let flat_encoding = smt_encoder::encode_net(
            &flat,
            &self.initial_marking,
            &property,
            &invariants,
            &sink_places,
            &env_bounds,
            &env_injection,
            &smt_encoder::EncodeOptions {
                produce_proofs: self.counterexample_replay,
                conditional_sinks: &self.conditional_sinks,
                state_equation: self.state_equation,
            },
        );
        let certificate = certificate_check::vc_script(
            &placeholder_certificate(flat.place_count + flat_encoding.counter_count),
            &flat,
            &self.initial_marking,
            &property,
            &invariants,
            &sink_places,
            &self.conditional_sinks,
            &env_bounds,
            &env_injection,
            self.state_equation,
        );
        EncodedScripts {
            horn: flat_encoding.smt2,
            certificate: Some(certificate),
            coloured: false,
            bound,
            state_equation,
            witness,
        }
    }

    /// The name-coloured plan and its encoding, or `None` when the net is outside
    /// the fragment ([NU-050]). The inner `Option` is `None` when the property names
    /// a place the net does not resolve.
    ///
    /// [`Self::verify`] and [`Self::encode_scripts`] share this deliberately. They
    /// used to invoke `build_plan` and `encode_coloured` separately, a few hundred
    /// lines apart, so handing the encoder the wrong one of the two lists changed only
    /// one of them — and the script-parity goldens are generated from `encode_scripts`.
    /// Unifying the invocation closes that. It does not make the two paths identical:
    /// each still computes its own invariant and semiflow lists, so they can still
    /// drift through the arguments rather than through the call. (The dumped-script
    /// cross-check in `tests/smt_script_parity.rs` is what pins the two together for
    /// the shared fixtures.)
    ///
    /// `invariants` is what the encoder conjoins into every rule body (the null-space
    /// basis, unioned with the semiflows when [VER-007] is enabled). `lp` solves the
    /// colour-slot program of [NU-053] ([`slot_bound_lp`]) and `on_slot_bound` receives
    /// the re-checked bound; both go to `build_plan` unchanged, which calls `lp` only
    /// after every structural refusal. `verify()` runs the solve as its own step and
    /// reports the bound; `encode_scripts()` solves bare and reports nothing.
    #[allow(clippy::too_many_arguments)]
    fn coloured_attempt(
        &self,
        flat: &FlatNet,
        property: &SmtProperty,
        invariants: &[PInvariant],
        lp: impl FnOnce(&[usize]) -> slot_bound_lp::LpAnswer,
        on_slot_bound: impl FnOnce(&slot_bound_lp::SlotBound),
        sink_places: &[String],
        env_injection: &[(String, Option<usize>)],
    ) -> Option<(name_coloured_encoder::ColouredPlan, Option<smt_encoder::SmtEncoding>)> {
        let has_match = self.net.transitions().iter().any(|t| t.match_spec().is_some());
        let nu_bounded = !self.budget_places.is_empty();
        // The name-coloured encoding has no injection rule ([VER-006]): its environment
        // places would stay empty and every verdict would describe the closed net.
        // Decline, so the flat encoding, which models injection, answers soundly.
        if !has_match || !nu_bounded || !env_injection.is_empty() {
            return None;
        }
        // [VER-006] AC10: an arrival into a coloured place is not a mint.
        if self.coloured_arrival_reason().is_some() {
            return None;
        }
        // [VER-026]: neither is a write of a rest transition.
        if self.rest_coloured_write().is_some() {
            return None;
        }
        let plan = name_coloured_encoder::build_plan(
            self.net,
            flat,
            &self.initial_marking,
            &self.declared_mints(),
            self.fragment_mode,
            &self.carrier_places,
            lp,
            on_slot_bound,
        )?;
        let encoding = name_coloured_encoder::encode_coloured(
            &plan,
            flat,
            &self.initial_marking,
            property,
            invariants,
            sink_places,
            &self.conditional_sinks,
            // Injection is empty here: Route A declines under it ([VER-006]).
            &[],
        );
        Some((plan, encoding))
    }

    /// Runs the linear state-equation bound query ([VER-015]) and re-checks its
    /// answer in exact integer arithmetic. Returns the bound as the report prints
    /// it when one separates the violation, `None` otherwise (no bound, solver
    /// inconclusive, or a model that failed the re-check — each named in the
    /// report). Never the last word: `None` hands over to the fixpoint query.
    fn linear_bound_proof(
        &self,
        flat: &FlatNet,
        property: &SmtProperty,
        env_injection: &[(String, Option<usize>)],
        solver: &Z3Solver,
        report: &mut String,
    ) -> Option<String> {
        // A pairwise mutual exclusion over three or more places is violated iff one of
        // its pairs is ([VER-002]): proven when every pair's demand is separated, each
        // by its own bound. Every other property is one part.
        let mut rendered: Vec<String> = Vec::new();
        for part in property.linear_parts() {
            rendered.push(self.linear_bound_part(flat, &part, env_injection, solver, report)?);
        }
        Some(rendered.join("; "))
    }

    /// [`linear_bound_proof`](Self::linear_bound_proof) for one part: one `QF_LIA`
    /// query, its model re-checked in exact arithmetic.
    fn linear_bound_part(
        &self,
        flat: &FlatNet,
        property: &SmtProperty,
        env_injection: &[(String, Option<usize>)],
        solver: &Z3Solver,
        report: &mut String,
    ) -> Option<String> {
        let env_inject = smt_encoder::resolve_env_injection(flat, env_injection);
        let script =
            linear_bound::encode_linear_bound(flat, &self.initial_marking, property, &env_inject)?;
        let started = Instant::now();
        let reply = match solver.run(&script, "bound", self.timeout_ms, &[]) {
            Ok(reply) => reply,
            Err(reason) => {
                report.push_str(&format!("  Linear state-equation bound: inconclusive ({reason})\n"));
                return None;
            }
        };
        let stdout = reply.stdout.trim();
        match z3_process::classify_first_line(stdout) {
            Some("sat") => {
                let bound = linear_bound::decode_linear_bound(stdout, flat.place_count).and_then(|y| {
                    linear_bound::check_linear_bound_exact(
                        flat,
                        &self.initial_marking,
                        property,
                        &env_inject,
                        &y,
                    )
                });
                let Some(bound) = bound else {
                    report.push_str(
                        "  Linear state-equation bound: inconclusive (solver model failed the exact re-check)\n",
                    );
                    return None;
                };
                let rendered = format!(
                    "{}; violation needs {}",
                    linear_bound::format_linear_bound(flat, &bound),
                    linear_bound::format_linear_demand(flat, property, &bound)
                );
                report.push_str(&format!("  Linear state-equation bound: {rendered}\n"));
                report.push_str(
                    "  Status: bound excludes every violating marking (re-checked in exact integer arithmetic)\n",
                );
                Some(rendered)
            }
            Some("unsat") => {
                report.push_str("  Linear state-equation bound: none separates the violation\n");
                None
            }
            Some(_) => {
                report.push_str(&format!(
                    "  Linear state-equation bound: inconclusive ({})\n",
                    solver_unknown_reason(started, self.timeout_ms)
                ));
                None
            }
            None => {
                report.push_str(&format!(
                    "  Linear state-equation bound: inconclusive ({})\n",
                    z3_process::failure_reason(&reply, self.timeout_ms)
                ));
                None
            }
        }
    }

    /// Whether the net has environment places the analysis is not modelling
    /// ([VER-006] `Ignore`). Every route that can return `Proven` has to refuse one
    /// here — a proof over a frozen environment is vacuous — so the rule is named once
    /// rather than spelled out at each guard. See [`IGNORE_MODE_VACUITY_REASON`].
    fn ignores_environment(&self) -> bool {
        !self.env_places.is_empty() && self.env_mode == EnvironmentAnalysisMode::Ignore
    }

    /// The modelled injection per environment place ([VER-006]): `None` is unbounded
    /// (`AlwaysAvailable`), `Some(k)` is `Bounded(k)`; `Ignore` models none.
    fn env_injection(&self) -> Vec<(String, Option<usize>)> {
        match &self.env_mode {
            EnvironmentAnalysisMode::AlwaysAvailable => {
                self.env_places.iter().map(|n| (n.clone(), None)).collect()
            }
            EnvironmentAnalysisMode::Bounded { max_tokens } => self
                .env_places
                .iter()
                .map(|n| (n.clone(), Some(*max_tokens)))
                .collect(),
            // Rewritten away before any route ([VER-006]); never reached with
            // environment places.
            EnvironmentAnalysisMode::Ignore
            | EnvironmentAnalysisMode::Arrivals { .. }
            | EnvironmentAnalysisMode::ArrivalsBetween { .. } => Vec::new(),
        }
    }

    /// Why no ν route may decide this net ([VER-006] AC10), or `None`: under
    /// `Arrivals(k)` an injection transition producing into a coloured place (a
    /// match key or carrier) would be classified as a mint, making two arrivals
    /// that may carry one name distinct — which can hide a reachable join, an
    /// unsound `Proven`.
    fn coloured_arrival_reason(&self) -> Option<String> {
        let arrivals = self.arrivals.as_ref()?;
        if arrivals.injected.is_empty() {
            return None;
        }
        let carrier_set: BTreeSet<String> = self.carrier_places.iter().cloned().collect();
        // Every producer of a coloured place counts as declared here: the question is
        // which places are coloured, not whether the mints are declared.
        let fragment = name_fragment::classify(
            self.net,
            self.fragment_mode,
            &carrier_set,
            &every_transition(self.net),
            self.property.is_name_alignment(),
        )?;
        let place = arrivals.injected.iter().find(|p| fragment.is_coloured(p))?;
        Some(format!(
            "environment place '{place}' carries ν-names (a match key or carrier place) and is fed \
             by arrivals(k): an injected token's name is unknown, so an arrival is not a fresh mint; \
             refusing to decide it by name (VER-006)"
        ))
    }

    /// Whether the bounded witness phase ([VER-025]) runs ahead of the flat fixpoint
    /// query: enabled, and not on a ν-net whose verdict [`apply_nu_guard`] turns into
    /// `Unknown` whatever it is (a quiescence property, or no budget place), where the
    /// phase would be pure cost. `verify()` and `encode_scripts()` share it, on top of
    /// "the encoding is flat".
    fn witness_phase_applies(&self, property: &SmtProperty, has_match: bool, nu_bounded: bool) -> bool {
        self.witness_depth > 0 && !(has_match && (!is_reachability_safety(property) || !nu_bounded))
    }

    /// Runs the bounded witness phase ([VER-025]). Returns the final result when a run
    /// replayed (`Violated`, or on a net with match transitions the decision of
    /// [`Self::name_blind_violated`] on the name-blind run it is) and `None` otherwise,
    /// with the status in the report: no run within the depth is not a proof, so the
    /// fixpoint query still decides.
    fn witness_decision(
        &mut self,
        cx: &PhaseContext<'_>,
        has_match: bool,
        off_nu: &OffNuRoutes,
        report: &mut String,
    ) -> Option<VerificationResult> {
        let flat = cx.flat;
        report.push_str("  Bounded witness phase (VER-025):\n");
        let env_inject = smt_encoder::resolve_env_injection(flat, cx.env_injection);
        let depth = self.witness_depth;
        let outcome = bounded_run::run_witness_phase(
            flat,
            &self.initial_marking,
            cx.property,
            cx.sink_places,
            &self.conditional_sinks,
            &env_inject,
            phase_solver(cx.solver),
            WitnessOptions {
                // An eighth of the timeout: a short run is found in milliseconds, and
                // the fixpoint query still gets its full budget.
                budget_ms: (self.timeout_ms / 8).max(1),
                depth,
            },
        );
        match outcome {
            WitnessOutcome::Inconclusive { reason } => {
                // [VER-013]: a query the stop cut short comes back as the transport's
                // failure. The status line names the stop instead, as the verdict will.
                total_budget::cut();
                let reason = total_budget::stopped_reason().unwrap_or(reason);
                report.push_str(&format!("    Status: inconclusive ({reason})\n"));
                self.record_unknown(WITNESS_PHASE, VerificationRoute::Smt, format!("inconclusive ({reason})"));
                None
            }
            WitnessOutcome::NoRun => {
                let reason = format!("no run of at most {depth} steps reaches a violation (not a proof)");
                report.push_str(&format!("    Status: {reason}\n"));
                self.record_unknown(WITNESS_PHASE, VerificationRoute::Smt, reason).limit =
                    Some(AttemptLimit::new("witness_depth", depth as u64));
                None
            }
            WitnessOutcome::Stopped => {
                // [VER-013]: the total budget ran out, or the call was cancelled, while
                // the run was trimmed. The stop is sticky and already charged to this
                // step, so the next step ends the query with the same reason.
                let reason = total_budget::stopped_reason()
                    .unwrap_or_else(|| "verification stopped during witness phase".to_string());
                report.push_str(&format!("    Status: inconclusive ({reason})\n"));
                self.record_unknown(WITNESS_PHASE, VerificationRoute::Smt, format!("inconclusive ({reason})"));
                None
            }
            WitnessOutcome::Violated { states, steps } => {
                report.push_str(&format!(
                    "    Status: a run of {} steps reaches a violation (replayed; depth {depth})\n",
                    steps.len()
                ));
                let entry = self.attempts.len();
                self.record(
                    WITNESS_PHASE,
                    VerificationRoute::Smt,
                    AttemptOutcome::Decided,
                    decided_reason(&Verdict::Violated, steps.len()),
                );
                // [NU-050]: on a net with match transitions the run is name-blind.
                if has_match {
                    let run = DecodedTrace {
                        trace: states.iter().map(|state| abstract_state_to_marking(cx.flat, state)).collect(),
                        transitions: steps.clone(),
                    };
                    match self.name_blind_violated(cx.flat, Some(&run), &cx.prop_desc, off_nu, entry, report) {
                        NameBlindViolated::Keep => self.settle(entry, &Verdict::Violated, steps.len()),
                        NameBlindViolated::RouteB(outcome) => {
                            return Some(self.route_b_result(outcome, std::mem::take(report), cx.start));
                        }
                        NameBlindViolated::Unknown(reason) => {
                            report.push_str(&format!("Downgraded to UNKNOWN: {reason}\n"));
                            let invariants = cx.invariants.to_vec();
                            let verdict = Verdict::Unknown { reason };
                            return Some(phase_result(cx, verdict, report, Diagnostics { invariants, ..Diagnostics::none() }));
                        }
                    }
                }
                Some(witness_result(cx, states, steps, report))
            }
        }
    }

    /// Whether no marking of the net can be quiescent under the modelled injection, so a
    /// quiescence property holds vacuously ([VER-006] AC6). False for a
    /// reachability-safety property, which quiescence does not bear on.
    fn quiescence_vacuous(&self) -> bool {
        if is_reachability_safety(&self.property) {
            return false;
        }
        let flat = self.flatten();
        smt_encoder::quiescence_unreachable(
            &flat,
            &smt_encoder::resolve_env_injection(&flat, &self.env_injection()),
        )
    }

    /// Runs the state-equation phase ([VER-018]). Returns the final result when it
    /// decided the property — a `Proven` only once the certificate check passed — and
    /// `None` when it stepped aside, with the reason in the report.
    fn state_equation_decision(
        &self,
        cx: &PhaseContext<'_>,
        report: &mut String,
    ) -> Option<VerificationResult> {
        let flat = cx.flat;
        report.push_str("  State-equation phase (VER-018):\n");
        let env_inject = smt_encoder::resolve_env_injection(flat, cx.env_injection);
        let outcome = state_equation_phase::run_state_equation_phase(
            flat,
            &self.initial_marking,
            cx.property,
            cx.sink_places,
            &self.conditional_sinks,
            &env_inject,
            phase_solver(cx.solver),
            StateEquationPhaseOptions {
                budget_ms: self.timeout_ms,
                ..Default::default()
            },
        );
        for r in outcome.refinements() {
            report.push_str(&format!(
                "    Refinement ({}): {}\n",
                r.origin.as_str(),
                state_equation_query::format_inequality(flat, r)
            ));
        }
        report.push_str(&format!("    Queries: {}\n", outcome.queries()));
        match outcome {
            StateEquationOutcome::Inconclusive {
                reason, candidate, ..
            } => {
                report.push_str(&format!("    Status: inconclusive ({reason})\n"));
                if let Some(candidate) = candidate {
                    report.push_str(&format!(
                        "    Unsettled candidate: {}\n",
                        state_equation_phase::describe_candidate(flat, &candidate)
                    ));
                }
                None
            }
            StateEquationOutcome::Violated { states, steps, .. } => {
                report.push_str(
                    "    Status: a run within the candidate's firing counts reaches a violation\n",
                );
                Some(witness_result(cx, states, steps, report))
            }
            StateEquationOutcome::Proven { refinements, .. } => {
                report.push_str("    Status: no marking the equation admits violates the property\n");
                let certificate = state_equation_query::refinement_certificate(
                    flat.place_count,
                    flat.transitions.len(),
                    &refinements,
                );
                if self.certificate_check {
                    // No P-invariants and the counter-augmented step relation forced: the
                    // refinement certificate has to stand on its own, and its arity is
                    // places + transitions, so the VCs need the relation that carries the
                    // counters.
                    let failure = match certificate_check::check_certificate_with(
                        &certificate,
                        flat,
                        &self.initial_marking,
                        cx.property,
                        &[],
                        cx.sink_places,
                        &self.conditional_sinks,
                        cx.env_bounds,
                        cx.env_injection,
                        true,
                        self.timeout_ms,
                        cx.solver,
                    ) {
                        CertificateCheck::Passed => None,
                        CertificateCheck::Failed { vc, detail } => {
                            Some(certificate_failed_reason(vc, &detail))
                        }
                        CertificateCheck::Inconclusive { reason } => {
                            Some(certificate_inconclusive_reason(&reason))
                        }
                    };
                    if let Some(reason) = failure {
                        // Never a verdict: the fixpoint query still runs, and the failure
                        // stays in the report where a test over the fixtures can see it.
                        report.push_str(&format!("    Certificate check: FAILED ({reason})\n"));
                        return None;
                    }
                    // Two spaces, not four: this line is pinned verbatim by [VER-018] AC1
                    // and matches the fixpoint path. The FAILED line above is nested under
                    // the phase instead.
                    report.push_str(CERT_PASSED_LINE);
                } else {
                    report.push_str(&cert_not_applicable("disabled"));
                }
                report.push('\n');
                report.push_str("=== RESULT ===\n\n");
                report.push_str(&format!("PROVEN (state equation): {}\n", cx.prop_desc));
                report.push_str(&format!(
                    "  Every reachable marking satisfies the marking equation over {} firing \
                     counters{}, and none of those markings violates the property (VER-018).\n",
                    flat.transitions.len(),
                    if refinements.is_empty() {
                        ""
                    } else {
                        " and the refinements above"
                    }
                ));
                report.push_str("  NOTE: Verification ignores timing constraints.\n");
                let readable: Vec<String> = refinements
                    .iter()
                    .map(|r| state_equation_query::format_inequality(flat, r))
                    .collect();
                Some(phase_result(
                    cx,
                    Verdict::Proven {
                        method: "state-equation".into(),
                        inductive_invariant: Some(certificate),
                    },
                    report,
                    Diagnostics {
                        invariants: cx.invariants.to_vec(),
                        discovered: readable,
                        ..Diagnostics::none()
                    },
                ))
            }
        }
    }

    /// Runs the firing-bound phase ([VER-019]). Returns the final result when it
    /// decided the property and `None` when it stepped aside, with the reason in the
    /// report.
    fn firing_bound_decision(
        &self,
        cx: &PhaseContext<'_>,
        report: &mut String,
    ) -> Option<VerificationResult> {
        let flat = cx.flat;
        report.push_str("  Firing bound (VER-019):\n");
        let env_inject = smt_encoder::resolve_env_injection(flat, cx.env_injection);
        // Gate on the DECLARED injection list: resolution drops an environment place no
        // arc touches, which TypeScript's gate keeps, so the resolved list would run the
        // phase on a net TypeScript hands to IC3/PDR ([VER-019]).
        let outcome = if cx.env_injection.is_empty() {
            // Half the timeout: a short counterexample is found in seconds, a deep bound
            // can outlast any budget, and the fixpoint query still gets its full one.
            bounded_run::run_firing_bound_phase(
                flat,
                &self.initial_marking,
                cx.property,
                cx.sink_places,
                &self.conditional_sinks,
                &env_inject,
                phase_solver(cx.solver),
                FiringBoundOptions {
                    budget_ms: (self.timeout_ms / 2).max(1),
                    ..Default::default()
                },
            )
        } else {
            FiringBoundOutcome::Inconclusive {
                reason: bounded_run::ENVIRONMENT_INJECTION_REASON.to_string(),
                bound: None,
                depths: Vec::new(),
            }
        };
        let format_depths = |steps: &[DepthStep]| -> String {
            steps
                .iter()
                .map(|d| {
                    let answer = match d.answer {
                        DepthAnswer::Sat => "violation",
                        DepthAnswer::Unsat => "none",
                    };
                    format!("{} {answer}", d.depth)
                })
                .collect::<Vec<_>>()
                .join(", ")
        };
        let bound_line = |b: &FiringBound| -> String {
            format!(
                "    Bound: {} firings ({} drops on every firing)\n",
                b.bound,
                bounded_run::format_ranking(flat, b)
            )
        };
        match outcome {
            FiringBoundOutcome::Unbounded { repeatable } => {
                match repeatable {
                    None => report.push_str(
                        "    Status: no firing bound (no weights decrease on every firing); not attempted\n",
                    ),
                    Some(transitions) => {
                        let names: Vec<&str> = transitions
                            .iter()
                            .filter_map(|&t| flat.transitions.get(t).map(|ft| ft.name.as_str()))
                            .collect();
                        report.push_str(&format!(
                            "    Status: no firing bound — the marking equation lets {} repeat; not attempted\n",
                            names.join(", ")
                        ));
                    }
                }
                None
            }
            FiringBoundOutcome::Inconclusive {
                reason,
                bound,
                depths,
            } => {
                if let Some(bound) = &bound {
                    report.push_str(&bound_line(bound));
                }
                if !depths.is_empty() {
                    report.push_str(&format!("    Depths: {}\n", format_depths(&depths)));
                }
                report.push_str(&format!("    Status: inconclusive ({reason})\n"));
                None
            }
            FiringBoundOutcome::Violated {
                bound,
                depths,
                states,
                steps,
            } => {
                report.push_str(&bound_line(&bound));
                report.push_str(&format!("    Depths: {}\n", format_depths(&depths)));
                report.push_str("    Status: a bounded run reaches a violation (replayed)\n");
                Some(witness_result(cx, states, steps, report))
            }
            FiringBoundOutcome::Proven { bound, depths } => {
                report.push_str(&bound_line(&bound));
                report.push_str(&format!("    Depths: {}\n", format_depths(&depths)));
                report.push_str(
                    "    Status: no run of at most the bound reaches a violation, and no run is longer\n",
                );
                report.push_str(&cert_not_applicable(
                    "bounded model check to the firing bound",
                ));
                report.push('\n');
                report.push_str("=== RESULT ===\n\n");
                report.push_str(&format!("PROVEN (bounded model check): {}\n", cx.prop_desc));
                report.push_str(&format!(
                    "  No run has more than {} firings, and none of at most that many reaches a \
                     violation (VER-019).\n",
                    bound.bound
                ));
                report.push_str("  NOTE: Verification ignores timing constraints.\n");
                Some(phase_result(
                    cx,
                    Verdict::Proven {
                        method: "bounded-model-check".into(),
                        inductive_invariant: None,
                    },
                    report,
                    Diagnostics {
                        invariants: cx.invariants.to_vec(),
                        ..Diagnostics::none()
                    },
                ))
            }
        }
    }

    /// Certificate phase — the second independent layer, after Phase 3's exact
    /// P-invariant re-validation: a flat-path `Proven` must survive
    /// [`crate::certificate_check`] (canonical description there). Any failure
    /// downgrades to `Unknown`; a `Proven` the check did not examine says so in
    /// the report rather than passing silently.
    #[allow(clippy::too_many_arguments)]
    fn certificate_phase(
        &self,
        verdict: Verdict,
        flat: &FlatNet,
        property: &SmtProperty,
        sink_places: &[String],
        invariants: &[PInvariant],
        env_bounds: &[(String, usize)],
        env_injection: &[(String, Option<usize>)],
        coloured: bool,
        solver: &Z3Solver,
        report: &mut String,
    ) -> Verdict {
        if !matches!(verdict, Verdict::Proven { .. }) {
            return verdict;
        }
        // The coloured/ν encoding has its own variable layout, so the flat
        // count-vector VCs do not describe it. Say so rather than stay silent.
        if coloured {
            report.push_str(&cert_not_applicable("name-coloured encoding"));
            return verdict;
        }
        if !self.certificate_check {
            report.push_str(&cert_not_applicable("disabled"));
            return verdict;
        }

        let certificate = {
            let extracted = match &verdict {
                Verdict::Proven { inductive_invariant, .. } => inductive_invariant.clone(),
                _ => None,
            };
            #[cfg(test)]
            let extracted = self.certificate_override.clone().or(extracted);
            extracted
        };
        let Some(cert) = certificate else {
            let reason = certificate_inconclusive_reason(
                "no inductive invariant (define-fun block) could be extracted from the z3 model",
            );
            report.push_str(CERT_FAILED_LINE);
            report.push_str(&format!("Downgraded to UNKNOWN: {reason}\n"));
            return Verdict::Unknown { reason };
        };

        match certificate_check::check_certificate_with(
            &cert,
            flat,
            &self.initial_marking,
            property,
            invariants,
            sink_places,
            &self.conditional_sinks,
            env_bounds,
            env_injection,
            self.state_equation,
            self.timeout_ms,
            solver,
        ) {
            CertificateCheck::Passed => {
                report.push_str(CERT_PASSED_LINE);
                verdict
            }
            CertificateCheck::Failed { vc, detail } => {
                let reason = certificate_failed_reason(vc, &detail);
                report.push_str(CERT_FAILED_LINE);
                report.push_str(&format!("Downgraded to UNKNOWN: {reason}\n"));
                Verdict::Unknown { reason }
            }
            CertificateCheck::Inconclusive { reason } => {
                let reason = certificate_inconclusive_reason(&reason);
                report.push_str(CERT_FAILED_LINE);
                report.push_str(&format!("Downgraded to UNKNOWN: {reason}\n"));
                Verdict::Unknown { reason }
            }
        }
    }

    /// Counterexample-replay phase: a flat-path `Violated` is re-validated
    /// against the abstract semantics ([`crate::abstract_replay`], canonical
    /// description there).
    ///
    /// Only [`ReplayOutcome::NoChain`] downgrades to `Unknown`. An exhausted
    /// budget, a decoded set without M₀, and an empty decode all leave
    /// `Violated` standing with `Some(false)` and a report note: they are
    /// absences of evidence, not evidence of absence. Flat count encoding only
    /// — the coloured/ν layout is not this abstraction.
    ///
    /// Before any of that, an initial marking that violates the property is
    /// reported as the empty firing sequence (`[M₀]`, no transition), confirmed,
    /// whether or not the replay is enabled: the proof has no step to decode then.
    #[allow(clippy::too_many_arguments)]
    fn replay_phase(
        &self,
        verdict: Verdict,
        z3_result: &Z3Result,
        flat: &FlatNet,
        property: &SmtProperty,
        sink_places: &[String],
        env_bounds: &[(String, usize)],
        env_injection: &[(String, Option<usize>)],
        coloured: bool,
        counter_count: usize,
        decoded_trace: DecodedTrace,
        report: &mut String,
    ) -> (Verdict, DecodedTrace, Option<bool>) {
        if coloured || !matches!(verdict, Verdict::Violated) {
            return (verdict, decoded_trace, None);
        }
        let Z3Result::Violated { answer } = z3_result else {
            return (verdict, decoded_trace, None);
        };

        let m0: Vec<i64> = flat
            .places
            .iter()
            .map(|name| self.initial_marking.count(name) as i64)
            .collect();
        let env_inject = smt_encoder::resolve_env_injection(flat, env_injection);
        // The initial marking itself violates: the counterexample is the empty firing
        // sequence, whatever the proof text holds. Spacer's refutation for it has no
        // ground `Reachable` step to decode, and a `Violated` with no trace cannot be
        // replayed by anyone, so it is reported as `[]` from M0, confirmed by evaluating
        // `Bad(M0)` — the check the replay would make first — with or without the
        // replay enabled.
        if abstract_replay::violates(
            flat,
            &m0,
            property,
            sink_places,
            &self.conditional_sinks,
            &env_inject,
        ) {
            report.push_str(
                "Counterexample: the initial marking violates the property (empty firing sequence)\n",
            );
            let trace = DecodedTrace {
                trace: vec![abstract_state_to_marking(flat, &m0)],
                transitions: Vec::new(),
            };
            return (verdict, trace, Some(true));
        }
        if !self.counterexample_replay {
            return (verdict, decoded_trace, None);
        }

        // A fact of the counter-carrying encoding ([VER-016]) yields the marking of
        // its leading `P` arguments.
        let decoded_set = counterexample::decode_state_set(answer, flat, counter_count);
        #[cfg(test)]
        let decoded_set: BTreeSet<Vec<i64>> = self
            .replay_state_set_override
            .clone()
            .map(|states| states.into_iter().collect())
            .unwrap_or(decoded_set);
        if decoded_set.is_empty() {
            report.push_str(
                "Counterexample replay: no ground Reachable states in the z3 proof — \
                 verdict stays Violated (counterexample unconfirmed)\n",
            );
            return (verdict, decoded_trace, Some(false));
        }

        // The chain must anchor at the real initial marking. A decoded set
        // without M₀ carries no chain to search, but that is a property of the
        // proof text, not of the net: unconfirmed, not downgraded.
        if !decoded_set.contains(&m0) {
            report.push_str(
                "Counterexample replay: the decoded state set does not contain M0 — \
                 verdict stays Violated (counterexample unconfirmed)\n",
            );
            return (verdict, decoded_trace, Some(false));
        }

        let env_caps: Vec<(usize, usize)> = env_bounds
            .iter()
            .filter_map(|(name, cap)| flat.place_index.get(name).map(|&pid| (pid, *cap)))
            .collect();
        #[cfg(test)]
        let node_budget = self.replay_node_budget_override.unwrap_or(REPLAY_NODE_BUDGET);
        #[cfg(not(test))]
        let node_budget = REPLAY_NODE_BUDGET;

        match abstract_replay::replay(
            flat,
            &m0,
            &decoded_set,
            property,
            sink_places,
            &self.conditional_sinks,
            &env_inject,
            &env_caps,
            REPLAY_MAX_SEGMENT_STEPS,
            node_budget,
        ) {
            ReplayOutcome::Confirmed(replayed) => {
                report.push_str(&format!(
                    "Counterexample replay: CONFIRMED — {} decoded state(s), chain of {} step(s) \
                     from M0 to a violating state (re-emitted in replay order):\n",
                    decoded_set.len(),
                    replayed.transitions.len()
                ));
                for (i, state) in replayed.states.iter().enumerate() {
                    report.push_str(&format!("  [{}] {}\n", i, format_abstract_state(flat, state)));
                    if let Some(label) = replayed.transitions.get(i) {
                        report.push_str(&format!("      --{label}-->\n"));
                    }
                }
                let trace = DecodedTrace {
                    trace: replayed
                        .states
                        .iter()
                        .map(|state| abstract_state_to_marking(flat, state))
                        .collect(),
                    transitions: replayed.transitions,
                };
                (verdict, trace, Some(true))
            }
            ReplayOutcome::Exhausted { reason } => {
                report.push_str(&format!(
                    "Counterexample replay: search budget exhausted ({reason}) — \
                     verdict stays Violated (counterexample unconfirmed)\n"
                ));
                (verdict, decoded_trace, Some(false))
            }
            ReplayOutcome::NoChain => {
                report.push_str(&format!("Downgraded to UNKNOWN: {REPLAY_NO_CHAIN_REASON}\n"));
                report.push_str("  decoded state set (no chain M0 ->* Bad):\n");
                append_elided(
                    report,
                    "    ",
                    decoded_set
                        .iter()
                        .map(|state| format_abstract_state(flat, state))
                        .collect::<Vec<_>>()
                        .join("\n")
                        .as_str(),
                );
                report.push_str("  raw z3 answer:\n");
                append_elided(report, "    ", answer);
                (
                    Verdict::Unknown {
                        reason: REPLAY_NO_CHAIN_REASON.to_string(),
                    },
                    DecodedTrace::empty(),
                    Some(false),
                )
            }
        }
    }
}

/// The scripts [`SmtVerifier::encode_scripts`] reports.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EncodedScripts {
    /// The HORN query, flat or name-coloured.
    pub horn: String,
    /// The certificate-check script around [`placeholder_certificate`]; `None`
    /// for the name-coloured encoding, which has no certificate check.
    pub certificate: Option<String>,
    /// Whether `horn` is the name-coloured encoding.
    pub coloured: bool,
    /// The linear state-equation bound query ([VER-015]), or `None` for a
    /// property with no linear demand (the quiescence properties) and on the
    /// name-coloured path.
    pub bound: Option<String>,
    /// The first query of the state-equation phase ([VER-018]), before any
    /// refinement, or `None` where the phase does not run (the name-coloured
    /// encoding, a ν-net, `Ignore` with environment places, or the phase disabled).
    pub state_equation: Option<String>,
    /// The query of the bounded witness phase ([VER-025]), or `None` where the phase
    /// does not run (the name-coloured encoding, `witness_depth(0)`, or a ν-net with a
    /// quiescence property or no budget place).
    pub witness: Option<String>,
}

/// `(define-fun Reachable ((x!0 Int) …) Bool true)`: the certificate stand-in
/// the golden certificate scripts are built around (a real certificate is
/// solver output and never part of a golden).
pub fn placeholder_certificate(place_count: usize) -> String {
    let params: Vec<String> = (0..place_count).map(|i| format!("(x!{i} Int)")).collect();
    format!("(define-fun Reachable ({}) Bool\n    true)", params.join(" "))
}

/// What the pre-fixpoint phases of [VER-018], [VER-019] and [VER-025] read from
/// `verify()`: the flat net and the canonical declarations the fixpoint path encodes,
/// the solver, and what their result carries when they decide.
struct PhaseContext<'p> {
    flat: &'p FlatNet,
    /// The property with its place lists in canonical order.
    property: &'p SmtProperty,
    /// The sink places in canonical order.
    sink_places: &'p [String],
    env_bounds: &'p [(String, usize)],
    env_injection: &'p [(String, Option<usize>)],
    solver: &'p Z3Solver,
    /// The property as the report names it, sinks included.
    prop_desc: String,
    invariants: &'p [PInvariant],
    structural_str: &'p str,
    start: Instant,
}

/// The solver as the phases of [VER-018], [VER-019] and [VER-025] ask it: one script
/// through the transport, returning stdout. Refuses a reply with no verdict line, and
/// one where z3 reported an error other than the `model is not available` a
/// `(get-model)` after `unsat` always draws — an errored assert silently drops out of
/// the query, so the verdict line alone would answer a different question.
fn phase_solver(solver: &Z3Solver) -> impl Fn(&str, &str, u64) -> Result<String, String> + '_ {
    move |script: &str, phase: &str, timeout_ms: u64| {
        let reply = solver.run(script, phase, timeout_ms, &[])?;
        let unexpected = reply
            .stdout
            .lines()
            .chain(reply.stderr.lines())
            .map(str::trim)
            .find(|line| line.starts_with("(error") && !line.contains("model is not available"));
        if let Some(line) = unexpected {
            return Err(format!("z3 reported an error: {line}"));
        }
        if z3_process::classify_first_line(&reply.stdout).is_none() {
            return Err(z3_process::failure_reason(&reply, timeout_ms.max(1)));
        }
        Ok(reply.stdout)
    }
}

/// A `Violated` result for a run the phases of [VER-018] and [VER-019] found and
/// replayed. A firing sequence re-executed under the exact abstract semantics is
/// confirmed by construction.
fn witness_result(
    cx: &PhaseContext<'_>,
    states: Vec<Vec<i64>>,
    steps: Vec<String>,
    report: &mut String,
) -> VerificationResult {
    append_witness(cx, &states, &steps, report);
    confirmed_violation(cx, states, steps, report)
}

/// The `=== RESULT ===` block of a replayed run: the verdict line, the markings, the
/// steps between them, and the untimed warning ([VER-018], [VER-019], [VER-025]).
fn append_witness(cx: &PhaseContext<'_>, states: &[Vec<i64>], steps: &[String], report: &mut String) {
    report.push('\n');
    report.push_str("=== RESULT ===\n\n");
    report.push_str(&format!("VIOLATED: {}\n", cx.prop_desc));
    report.push_str(&format!(
        "  Counterexample trace (replay order, {} states):\n",
        states.len()
    ));
    for (i, state) in states.iter().enumerate() {
        report.push_str(&format!("    {i}: {}\n", format_marking(cx.flat, state)));
    }
    if !steps.is_empty() {
        report.push_str(&format!("  Firing sequence: {}\n", steps.join(" -> ")));
    }
    report.push_str("\n  WARNING: This counterexample is in UNTIMED semantics.\n");
    report.push_str("  It may be spurious if timing constraints prevent this sequence.\n");
}

/// The confirmed `Violated` result of a replayed run, its report already written
/// ([`append_witness`]).
fn confirmed_violation(
    cx: &PhaseContext<'_>,
    states: Vec<Vec<i64>>,
    steps: Vec<String>,
    report: &mut String,
) -> VerificationResult {
    let trace = states
        .iter()
        .map(|state| abstract_state_to_marking(cx.flat, state))
        .collect();
    phase_result(
        cx,
        Verdict::Violated,
        report,
        Diagnostics {
            invariants: cx.invariants.to_vec(),
            trace: DecodedTrace {
                trace,
                transitions: steps,
            },
            confirmed: Some(true),
            ..Diagnostics::none()
        },
    )
}

/// The result a pre-fixpoint phase returns: on the SMT route, with the elapsed time
/// closing the report as on every other exit.
fn phase_result(
    cx: &PhaseContext<'_>,
    verdict: Verdict,
    report: &mut String,
    diagnostics: Diagnostics,
) -> VerificationResult {
    let elapsed_ms = cx.start.elapsed().as_millis() as u64;
    report.push_str(&format!("\nElapsed: {elapsed_ms}ms\n"));
    build_result(
        verdict,
        VerificationRoute::Smt,
        std::mem::take(report),
        elapsed_ms,
        flat_statistics(cx.flat, cx.invariants.len(), cx.structural_str),
        diagnostics,
    )
}

/// `{a:1, b:2}` — a marking as the phases' counterexample trace prints it, the
/// TypeScript `MarkingState` rendering: the marked places in flat order, `{}` when none
/// is.
fn format_marking(flat: &FlatNet, state: &[i64]) -> String {
    let parts: Vec<String> = flat
        .places
        .iter()
        .zip(state)
        .filter(|&(_, &count)| count > 0)
        .map(|(name, count)| format!("{name}:{count}"))
        .collect();
    format!("{{{}}}", parts.join(", "))
}

/// Everything a [`VerificationResult`] carries beyond its verdict, report and
/// statistics. [`Diagnostics::none`] is the shape of an early exit.
struct Diagnostics {
    invariants: Vec<PInvariant>,
    discovered: Vec<String>,
    trace: DecodedTrace,
    confirmed: Option<bool>,
}

impl Diagnostics {
    fn none() -> Self {
        Self {
            invariants: Vec::new(),
            discovered: Vec::new(),
            trace: DecodedTrace::empty(),
            confirmed: None,
        }
    }
}

/// The single construction site of [`VerificationResult`] (which is
/// `#[non_exhaustive]`): every `verify()` exit — Route B, structural,
/// early-Unknown, full pipeline — routes through here, so a new field gets one
/// default rather than four.
fn build_result(
    verdict: Verdict,
    route: VerificationRoute,
    report: String,
    elapsed_ms: u64,
    statistics: VerificationStatistics,
    diagnostics: Diagnostics,
) -> VerificationResult {
    VerificationResult {
        verdict,
        route,
        report,
        invariants: diagnostics.invariants,
        discovered_invariants: diagnostics.discovered,
        counterexample_trace: diagnostics.trace.trace,
        counterexample_transitions: diagnostics.trace.transitions,
        counterexample_confirmed: diagnostics.confirmed,
        // Set once, by `finish`, after every route has spoken.
        counterexample_timing: None,
        elapsed_ms,
        statistics,
        // Set once, by `verify_net`, from the phases it recorded.
        attempts: Vec::new(),
    }
}

/// Statistics keyed off the flattened net — the shape every post-flattening
/// exit reports.
fn flat_statistics(
    flat: &FlatNet,
    invariants_found: usize,
    structural_result: &str,
) -> VerificationStatistics {
    VerificationStatistics {
        places: flat.place_count,
        transitions: flat.transitions.len(),
        invariants_found,
        structural_result: structural_result.into(),
    }
}

/// Certificate-check report lines (C2) — one canonical wording per outcome,
/// byte-identical across the four implementations.
const CERT_PASSED_LINE: &str = "  Certificate check: PASSED (init, consecution, safety)\n";
const CERT_FAILED_LINE: &str = "  Certificate check: FAILED\n";

/// `  Certificate check: not applicable (<why>)` — emitted on a `Proven`
/// verdict the check did not examine (`structural proof`, `name-coloured
/// encoding`, `disabled`).
fn cert_not_applicable(why: &str) -> String {
    format!("  Certificate check: not applicable ({why})\n")
}

/// Downgrade reason when a VC came back other than `unsat`.
fn certificate_failed_reason(vc: &str, detail: &str) -> String {
    format!(
        "certificate check failed: {vc} was not UNSAT - {detail}; the IC3 certificate could \
         not be independently re-validated against the unstrengthened step relation, so \
         PROVEN is withheld"
    )
}

/// Downgrade reason when the check could not be run to a verdict at all.
fn certificate_inconclusive_reason(reason: &str) -> String {
    format!(
        "certificate check could not run: {reason}; PROVEN is withheld without an \
         independently validated certificate"
    )
}

/// The one replay outcome that withdraws a `Violated` verdict (C2).
const REPLAY_NO_CHAIN_REASON: &str = "counterexample replay found no firing chain to the \
     violation under the abstract semantics, so VIOLATED is withheld";

/// Appends `text` to the report at `indent`, keeping only the first and last
/// [`REPORT_ELISION_HEAD`]/[`REPORT_ELISION_TAIL`] lines. A Spacer refutation
/// proof for a real net runs to megabytes; the report is meant to be read.
fn append_elided(report: &mut String, indent: &str, text: &str) {
    let lines: Vec<&str> = text.lines().collect();
    let keep = REPORT_ELISION_HEAD + REPORT_ELISION_TAIL;
    if lines.len() <= keep {
        for line in lines {
            report.push_str(&format!("{indent}{line}\n"));
        }
        return;
    }
    for line in &lines[..REPORT_ELISION_HEAD] {
        report.push_str(&format!("{indent}{line}\n"));
    }
    report.push_str(&format!(
        "{indent}… {} line(s) elided …\n",
        lines.len() - keep
    ));
    for line in &lines[lines.len() - REPORT_ELISION_TAIL..] {
        report.push_str(&format!("{indent}{line}\n"));
    }
}

/// Lines kept at the head / tail of an elided report block.
const REPORT_ELISION_HEAD: usize = 20;
const REPORT_ELISION_TAIL: usize = 5;

/// Appends the Phase-3 report lines for invariants dropped by the exact
/// re-validation pass ([`p_invariant::validate_invariants_exact`]): one line per
/// drop plus a closing count line. `kind` is "P-invariant" or "P-semiflow".
///
/// The per-drop line is canonical across the four implementations and is
/// diffed byte-for-byte: `  Dropped invariant: <desc> - <reason>` (`Dropped
/// semiflow:` for the semiflow pass), with an ASCII hyphen-minus separator.
/// `validate_invariants_exact` supplies `<desc> - <reason>`.
fn append_invariant_drop_report(report: &mut String, dropped: &[String], kind: &str) {
    if dropped.is_empty() {
        return;
    }
    let noun = if kind == "P-semiflow" { "semiflow" } else { "invariant" };
    for reason in dropped {
        report.push_str(&format!("  Dropped {noun}: {reason}\n"));
    }
    report.push_str(&format!(
        "Dropped {} {kind}(s) that failed exact re-validation (excluded from the encoding)\n",
        dropped.len()
    ));
}

/// Every transition of `net`, passed to [`name_fragment::classify`] as the declared
/// mints where only the coloured-place set matters ([NU-010]).
fn every_transition(net: &PetriNet) -> BTreeSet<String> {
    net.transitions().iter().map(|t| t.name().to_string()).collect()
}

/// Every relay declaration of `net` as `'<transition> -> <place>'`, in transition
/// then declaration order ([NU-054]) — what the BASE-mode report names as ignored.
fn relay_declarations(net: &PetriNet) -> Vec<String> {
    let mut out = Vec::new();
    for t in net.transitions() {
        if let Some(ms) = t.match_spec() {
            for r in ms.relays() {
                out.push(format!("'{}' -> '{}'", t.name(), r.place_name()));
            }
        }
    }
    out
}

/// Why Route B declined, under EXTENDED, a net outside the coloured-consumer fragment
/// ([NU-051]).
const EXTENDED_DECLINE: &str = "ν-net Route B (EXTENDED) declined: net outside coloured-consumer \
     fragment (a coloured place consumed count != 1 or by multiple inputs, carries a \
     reset/read/inhibitor arc, or a join writes a coloured place it does not declare as a relay \
     target)";

/// Why Route B declines a net outside the fragment of `mode`. Names the undeclared mints
/// when declaring them is all that is missing ([NU-010]), and EXTENDED under BASE
/// ([NU-055] AC3).
fn fragment_decline(mode: FragmentMode, off_nu_pointer: Option<&str>) -> String {
    match (off_nu_pointer, mode) {
        (Some(pointer), _) => pointer.to_string(),
        (None, FragmentMode::Base) => "net outside the BASE fragment, which colours the match keys alone \
             (a non-match transition consumes a coloured place, a join writes a coloured place, or a \
             non-mint writes one); carrier places and relay targets are coloured only under the \
             EXTENDED fragment (fragment_mode(FragmentMode::Extended), NU-051, NU-054)"
            .to_string(),
        (None, FragmentMode::Extended) => EXTENDED_DECLINE.to_string(),
    }
}

/// What the report says after Route B declines a net under EXTENDED ([NU-051]): the
/// name-blind pipeline decides it, which is not an over-approximation on a net with a
/// key drain ([NU-050]).
const NAME_BLIND_INSTEAD: &str = "verified via the name-blind pipeline instead (NU-050).";

/// The step Route B runs in ([VER-013]), the same name in every implementation.
const ROUTE_B_PHASE: &str = "Route B (ν name-partition graph)";

// The other steps an attempt names ([VER-003], [VER-013]), the same in every implementation.
const NET_PREPARATION: &str = "net preparation";
const LINEAR_BOUND: &str = "linear bound";
const ENUMERATION: &str = "state-space enumeration";
const STRUCTURAL_PRE_CHECK: &str = "structural pre-check";
const STATE_EQUATION_PHASE: &str = "state-equation phase";
const FIRING_BOUND_PHASE: &str = "firing-bound phase";
const COLOUR_SLOT_BOUND: &str = "colour-slot bound";
const WITNESS_PHASE: &str = "witness phase";
const IC3_QUERY: &str = "IC3/PDR query";

/// The label of the linear bound's report lines ([VER-015]).
const LINEAR_BOUND_LABEL: &str = "Linear state-equation bound";

/// The reason of a phase that handed over and wrote no line saying why ([VER-003]).
const HANDED_OVER: &str = "handed over without a verdict";

/// What keeps a net off both ν routes when one declaration does: a rest transition that
/// writes a coloured place ([`rest_transitions::rest_coloured_write`], [VER-026]), else an
/// undeclared mint ([`name_fragment::undeclared_mints_pointer`], [NU-010]). The pointer
/// says so, and `first` is the first transition it names.
#[derive(Default)]
struct OffNuRoutes {
    pointer: Option<String>,
    first: Option<String>,
}

impl OffNuRoutes {
    fn pointer(&self) -> Option<String> {
        self.pointer.clone()
    }

    fn first(&self) -> Option<&str> {
        self.first.as_deref()
    }
}

/// The reason of a `Decided` attempt ([VER-003]): a `Proven`'s method, or the length
/// of a `Violated`'s counterexample.
fn decided_reason(verdict: &Verdict, firings: usize) -> String {
    match verdict {
        Verdict::Proven { method, .. } => method.clone(),
        Verdict::Violated => format!("counterexample of {firings} firing(s)"),
        Verdict::Unknown { reason } => reason.clone(),
    }
}

/// What a phase that handed over said about it: the text after `<label>: ` on the last
/// line it wrote since `from` that opens with one of `labels`, else [`HANDED_OVER`].
fn hand_over_reason(report: &str, from: usize, labels: &[&str]) -> String {
    report[from..]
        .lines()
        .rev()
        .find_map(|line| {
            let line = line.trim_start();
            labels.iter().find_map(|label| line.strip_prefix(label).and_then(|rest| rest.strip_prefix(": ")))
        })
        .map_or_else(|| HANDED_OVER.to_string(), str::to_string)
}

/// Whether a solver failure is the per-query timeout: an `unknown` at the soft timeout
/// ([`SOFT_TIMEOUT_REASON`]), the `-T` backstop's line or the watchdog's kill ([VER-013]
/// s6, [`z3_process::failure_reason`]).
fn is_timeout(reason: &str) -> bool {
    reason.contains("z3 hard timeout after") || reason.contains("and was killed") || reason.contains(SOFT_TIMEOUT_REASON)
}

/// A solver's `unknown` that came back at or after the query's soft timeout (`-t`), which
/// is how z3 reports reaching it ([VER-013] s6). An `unknown` before it is the solver's own.
const SOFT_TIMEOUT_REASON: &str = "Z3 answered unknown at the query timeout";

/// Why a solver answered `unknown`, `started` when its query did: the query timeout when
/// the query ran for `timeout_ms` or longer ([`SOFT_TIMEOUT_REASON`]). A query a total
/// budget clamped below `timeout_ms` ends earlier, and the budget's stop says so.
fn solver_unknown_reason(started: Instant, timeout_ms: u64) -> &'static str {
    if started.elapsed() >= Duration::from_millis(timeout_ms) {
        SOFT_TIMEOUT_REASON
    } else {
        "Z3 answered unknown"
    }
}

/// The limit of a stopped attempt: the total budget when it ran out, none on a
/// cancellation ([VER-013]).
fn stop_limit() -> Option<AttemptLimit> {
    (total_budget::stopped_by() == Some(total_budget::Stop::Budget))
        .then(|| AttemptLimit::new("total_budget_ms", total_budget::budget_ms().unwrap_or(0)))
}

/// The route of the step a stop is charged to, for its `stopped` entry ([VER-003]).
fn step_route(phase: &str) -> VerificationRoute {
    match phase {
        NET_PREPARATION => VerificationRoute::Unavailable,
        ROUTE_B_PHASE => VerificationRoute::NuScg,
        LINEAR_BOUND | STRUCTURAL_PRE_CHECK => VerificationRoute::Structural,
        ENUMERATION => VerificationRoute::Enumeration,
        _ => VerificationRoute::Smt,
    }
}

/// Drops the closing `Elapsed:` line of a report another section will follow.
fn strip_elapsed(report: &mut String) {
    if let Some(pos) = report.rfind("\nElapsed: ") {
        if report.ends_with("ms\n") && !report[pos + 1..report.len() - 1].contains('\n') {
            report.truncate(pos + 1);
        }
    }
}

/// Why Route B builds no graph for a net in its fragment whose coloured `place` is
/// marked in the initial marking ([`RouteB::MarkedColoured`]).
fn marked_coloured_decline(place: &str) -> String {
    format!("coloured place '{place}' holds a token in the initial marking, which Route B does not model")
}

/// Why Route B declined the name-alignment `property` ([NU-055]): the net is outside the
/// fragment of `mode` ([`fragment_decline`]). Never says the property was verified
/// another way: nothing else decides it.
fn name_alignment_decline(property: &SmtProperty, mode: FragmentMode, off_nu_pointer: Option<&str>) -> String {
    let why = fragment_decline(mode, off_nu_pointer);
    format!("{why}; {}, so the verdict is unknown", property.route_b_only_reason())
}

/// What Route B ([NU-050]) made of a verification ([`SmtVerifier::run_route_b`]).
enum RouteB {
    /// The net is outside Route B's fragment.
    Outside,
    /// The net is in Route B's fragment, but this coloured place is marked in the
    /// initial marking, which Route B does not model ([`marked_coloured_decline`]).
    MarkedColoured(String),
    /// Route B declined before building its graph ([VER-006] AC8, AC10), and why.
    Declined(String),
    /// The graph's outcome, whether the quiescence property holds vacuously
    /// ([VER-006] AC6), and how the run ended ([VER-003]).
    Ran { outcome: NuScgOutcome, quiescence_vacuous: bool, end: RouteBEnd },
}

/// How a name-blind `Violated` on a net with match transitions is decided ([NU-050],
/// [`SmtVerifier::name_blind_violated`]).
enum NameBlindViolated {
    /// The counterexample fires no matched transition: the `Violated` stands.
    Keep,
    /// Route B decided: its result replaces the name-blind one.
    RouteB(NuScgOutcome),
    /// Neither: `Unknown`, and why.
    Unknown(String),
}

/// [NU-050]: names the run of a name-blind counterexample that does not stand, whose
/// `RESULT` block the report will not have. Nothing when the run was not replayed or is
/// empty.
fn name_blind_sequence(fired: Option<&[String]>, report: &mut String) {
    if let Some(steps) = fired.filter(|steps| !steps.is_empty()) {
        report.push_str(&format!("Name-blind firing sequence: {}\n", steps.join(" -> ")));
    }
}

/// The labels of the flat transitions of `flat` whose source transition of `net` is
/// matched, each with that transition's name. `flat` is the flattening of `net`, which
/// lists the flat transitions of each source transition together, in net order, one per
/// [`branch_outcomes::outcomes`].
fn matched_flat_labels<'f>(net: &'f PetriNet, flat: &'f FlatNet) -> HashMap<&'f str, &'f str> {
    let mut out = HashMap::new();
    let mut next = 0;
    for t in net.transitions() {
        let count = branch_outcomes::outcomes(t).len();
        if t.match_spec().is_some() {
            for ft in &flat.transitions[next..next + count] {
                out.insert(ft.name.as_str(), t.name());
            }
        }
        next += count;
    }
    out
}

/// The first step of the replayed name-blind `run` that fires a rest transition at a marking
/// whose counts enable a ν-join ([VER-026]), as the reason names both; `None` when none does.
/// The name-blind pipeline lets no ν-join block, since counts do not say whether it has an
/// eligible name, so such a step may be one the host does not take.
fn rest_fired_past_join(run: &DecodedTrace, net: &PetriNet, flat: &FlatNet) -> Option<RestRefusal> {
    let source = |role: RestRole, ft: &net_flattener::FlatTransition| {
        ft.rest.filter(|row| row.role == role).map(|row| net.transitions()[row.source].name())
    };
    run.transitions.iter().zip(&run.trace).find_map(|(step, marking)| {
        let listed =
            flat.transitions.iter().filter(|ft| ft.name == *step).find_map(|ft| source(RestRole::Listed, ft))?;
        let at: Vec<i64> = flat.places.iter().map(|p| marking.count(p) as i64).collect();
        let join = flat
            .transitions
            .iter()
            .find_map(|ft| source(RestRole::Join, ft).filter(|_| abstract_replay::enabled_a(flat, &at, ft)))?;
        Some(RestRefusal {
            reason: format!(
                "the name-blind counterexample fires the rest transition '{listed}' at a marking whose counts \
                 enable the matched transition '{join}', which holds it back when the names match (VER-026)"
            ),
            transition: listed.to_string(),
        })
    })
}

/// Whether a property is a *reachability-safety* property: one whose violation
/// is a reachable bad marking (a "∃ reachable state" check). For these the
/// name-blind reading of matched transitions is sound for `Proven` on a net without a
/// key drain (the real net reaches a subset of states). Quiescence-based properties
/// (deadlock, terminates-at-sink, joined-or-dead-lettered) are NOT reachability-safety:
/// their violation involves the *absence* of enabled transitions, which the name-blind
/// over-approximation distorts unsafely ([NU-050]).
fn is_reachability_safety(property: &SmtProperty) -> bool {
    match property {
        SmtProperty::PlaceBound { .. }
        | SmtProperty::BranchPlaceBound { .. }
        | SmtProperty::MutualExclusion { .. }
        | SmtProperty::Unreachable { .. }
        | SmtProperty::NameAligned { .. } => true,
        SmtProperty::DeadlockFree
        | SmtProperty::TerminatesAtSink
        | SmtProperty::JoinedOrDeadLettered { .. }
        | SmtProperty::QuiescentCount { .. }
        | SmtProperty::QuiescentNameAligned { .. } => false,
    }
}

/// ν-net soundness guard ([NU-040], [NU-050]). Applied only when the net
/// contains match (ν-join) transitions, and only to a Proven/Violated verdict
/// (an existing Unknown is left as-is). `coloured` says whether the verdict came
/// from the exact name-coloured encoding; a structural proof ([VER-015]) passes
/// `false` and is treated as any other name-blind proof.
///
/// A name-blind `Proven` of a net with a key drain ([`name_fragment::key_drains`]) is
/// refused whatever the property: the flat net empties a key place the executor drains
/// one name from, so it does not over-approximate the net. A name-blind `Violated` of a
/// bounded reachability-safety property is returned unchanged, for
/// [`SmtVerifier::name_blind_violated`] to decide.
///
/// `undeclared` is the [`name_fragment::undeclared_mints_pointer`] of a net that only an
/// undeclared mint keeps off the ν routes ([NU-010]); an `Unknown` reason ends with it.
#[allow(clippy::too_many_arguments)]
fn apply_nu_guard(
    verdict: Verdict,
    has_match: bool,
    nu_bounded: bool,
    coloured: bool,
    key_drains: &[name_fragment::KeyDrain<'_>],
    property: &SmtProperty,
    undeclared: Option<&str>,
    report: &mut String,
) -> Verdict {
    let with_pointer = |reason: String| match undeclared {
        Some(pointer) => format!("{reason}; {pointer}"),
        None => reason,
    };
    if !has_match || matches!(verdict, Verdict::Unknown { .. }) {
        return verdict;
    }
    if coloured {
        // Coloured path (NU-050 #1 / NU-053, Route A): name equality is encoded by
        // name-colouring over the colour-slot bound, so no counterexample equates
        // two distinct names. This holds for reachability-safety AND quiescence
        // (deadlock / joined-or-dead-lettered), so the quiescence downgrade below
        // does NOT apply when a coloured plan was used: the colour-aware deadlock
        // encoding does not over-fire joins. The verdict rests on the mint and
        // relay contracts ([NU-010], [NU-051]). A net with a coloured plan has no
        // key drain: the plan refuses a drained coloured place.
        report.push_str(
            "Note: ν-join name equality is encoded by name-colouring over k colour slots, \
             k bounding the live names: a join fires only on one colour, so no \
             counterexample equates two different names (NU-050 #1 / NU-053). The verdict \
             assumes the mint and relay contracts named above.\n",
        );
        verdict
    } else if verdict.is_proven() && !key_drains.is_empty() {
        // [NU-050]: a key drain consumes one name's tokens at run time and every token
        // of the place in the flat net, which can therefore miss a marking the net
        // reaches.
        let reason = name_fragment::key_drain_reason(key_drains);
        report.push_str(&format!("Downgraded to UNKNOWN: {reason}\n"));
        Verdict::Unknown { reason }
    } else if !is_reachability_safety(property) {
        // Quiescence-based properties, name-blind (no coloured plan): the
        // over-approximation over-fires joins, so it sees fewer quiescent
        // states and may miss a real stranded marking. Refuse to certify —
        // exact quiescence reasoning over names is deferred to the SCG
        // name-partition quotient (NU-050 #1).
        let reason = "ν-matching transitions present and the property depends on \
            quiescence (deadlock / joined-or-dead-lettered); the name-blind \
            over-approximation cannot decide it soundly — deferred to the exact \
            ν-analysis (NU-050)"
            .to_string();
        let reason = with_pointer(reason);
        report.push_str(&format!("Downgraded to UNKNOWN: {reason}\n"));
        Verdict::Unknown { reason }
    } else if !nu_bounded {
        // Unbounded fresh names: outside the decidable bounded fragment.
        // Reachability/liveness over unbounded fresh names is undecidable
        // (ν-PN reachability); a budget place restores a finite WSTS.
        let reason = "ν-matching transitions present with unbounded fresh names (no \
            budget place declared via .budget_place(...)); reachability over unbounded \
            fresh names is undecidable (NU-040) — declare the budget place(s) that gate \
            minting to verify within the bounded fragment"
            .to_string();
        let reason = with_pointer(reason);
        report.push_str(&format!("Downgraded to UNKNOWN: {reason}\n"));
        Verdict::Unknown { reason }
    } else {
        // Bounded reachability-safety, outside the name-coloured fragment, on a net
        // without a key drain: the flat net over-approximates the net, so `Proven` is
        // sound. A `Violated` may join two different names, which
        // `SmtVerifier::name_blind_violated` decides.
        if verdict.is_proven() {
            report.push_str(
                "Note: matched (ν-join) transitions are over-approximated (name equality \
                 assumed satisfiable) and no match key is drained, so 'Proven' is sound (NU-050).\n",
            );
        }
        verdict
    }
}

/// Outcome of a Z3 Spacer run, in verdict terms.
///
/// Note the HORN/Spacer convention (verified empirically): with the query
/// `(assert (not Error))`, z3 prints `sat` when the property is PROVEN (an
/// inductive invariant excluding all violating states exists) and `unsat` when it
/// is VIOLATED (no such invariant). `run_z3_spacer` performs that translation, so
/// downstream code works in verdict terms.
enum Z3Result {
    /// Property proven (z3 `sat`); the model is the inductive invariant, if printed.
    Proven { invariant_formula: Option<String> },
    /// Property violated (z3 `unsat`); `answer` is the raw solver output.
    Violated { answer: String },
    Unknown { reason: String },
}

/// Runs Z3 Spacer on the given SMT-LIB2 string through one `z3` process
/// ([`crate::z3_process`]) and classifies the reply in verdict terms.
fn run_z3_spacer(smt2: &str, solver: &Z3Solver, timeout_ms: u64, phase: &str) -> Z3Result {
    let started = Instant::now();
    let reply = match solver.run(smt2, phase, timeout_ms, &["fp.engine=spacer"]) {
        Ok(reply) => reply,
        Err(reason) => return Z3Result::Unknown { reason },
    };
    let stdout = reply.stdout.trim();

    // The verdict is a LINE anywhere in the reply, never its first bytes: the
    // script asks for both (get-proof) and (get-model), one of which answers
    // `(error …)` on either branch, and a build is free to print a warning
    // first. Anchoring on `starts_with` once turned every such reply into
    // Unknown.
    match z3_process::classify_first_line(stdout) {
        // unsat => no inductive invariant excludes the bad state => VIOLATED.
        Some("unsat") => Z3Result::Violated {
            answer: stdout.to_string(),
        },
        // sat => an inductive invariant exists => PROVEN.
        Some("sat") => Z3Result::Proven {
            invariant_formula: extract_invariant_from_output(stdout),
        },
        Some(_) => Z3Result::Unknown {
            reason: solver_unknown_reason(started, timeout_ms).to_string(),
        },
        // No verdict at all: the `-T` backstop, the watchdog, an `(error …)`
        // on either stream, in that order ([VER-013]).
        None => Z3Result::Unknown {
            reason: z3_process::failure_reason(&reply, timeout_ms),
        },
    }
}

/// Extracts the inductive invariant from Z3's `sat` output: every
/// `(define-fun …)` in the `(get-model)` block, joined verbatim. Keeping the
/// auxiliary definitions alongside `Reachable` means the block stays
/// self-contained — the certificate check can paste it into a fresh script
/// with every name resolvable. Returns `None` when no model was printed (the
/// unsat path's `(error "model is not available")` has no define-funs).
fn extract_invariant_from_output(output: &str) -> Option<String> {
    let defs = extract_define_funs(output);
    if defs.is_empty() {
        None
    } else {
        Some(defs.join("\n"))
    }
}

/// Balanced-paren scanner: returns each complete `(define-fun …)`
/// s-expression in `output`, in order. Paren counting skips string literals
/// (`"…"`, with `""` escapes) and quoted symbols (`|…|`) — Spacer model
/// output has neither today, but the scanner does not rely on that. A
/// truncated (unbalanced) definition is dropped rather than half-captured.
pub(crate) fn extract_define_funs(output: &str) -> Vec<String> {
    let mut defs = Vec::new();
    let mut from = 0;
    while let Some(pos) = output[from..].find("(define-fun") {
        let start = from + pos;
        match sexpr_end(output, start) {
            Some(end) => {
                defs.push(output[start..end].to_string());
                from = end;
            }
            None => break,
        }
    }
    defs
}

/// Returns the byte index one past the `)` matching the `(` at `start`.
/// Shared with the proof-state decoder ([`crate::counterexample::decode_state_set`]).
pub(crate) fn sexpr_end(s: &str, start: usize) -> Option<usize> {
    let mut depth = 0usize;
    let mut in_string = false;
    let mut in_symbol = false;
    for (off, c) in s[start..].char_indices() {
        if in_string {
            // SMT-LIB escapes a quote as `""` — reading it as close-then-reopen
            // keeps the paren count right.
            if c == '"' {
                in_string = false;
            }
        } else if in_symbol {
            if c == '|' {
                in_symbol = false;
            }
        } else {
            match c {
                '"' => in_string = true,
                '|' => in_symbol = true,
                '(' => depth += 1,
                ')' => {
                    depth -= 1;
                    if depth == 0 {
                        return Some(start + off + c.len_utf8());
                    }
                }
                _ => {}
            }
        }
    }
    None
}

/// The given place names in flat place-index order, unknown names last in
/// name order, duplicates removed ([VER-013] script determinism).
fn canonical_place_order(flat: &FlatNet, names: &[String]) -> Vec<String> {
    let mut seen = HashSet::new();
    let mut named: Vec<&String> = names.iter().filter(|n| seen.insert(n.as_str())).collect();
    named.sort_by(|a, b| {
        (flat.place_index.get(*a).copied(), a.as_str())
            .cmp(&(flat.place_index.get(*b).copied(), b.as_str()))
    });
    named.into_iter().cloned().collect()
}

/// [`canonical_place_order`] without removing duplicates, for the pairwise
/// [`SmtProperty::MutualExclusion`] list, whose entries are positions.
fn canonical_order_keeping_duplicates(flat: &FlatNet, names: &[String]) -> Vec<String> {
    let mut named: Vec<String> = names.to_vec();
    named.sort_by(|a, b| {
        (flat.place_index.get(a).copied(), a.as_str())
            .cmp(&(flat.place_index.get(b).copied(), b.as_str()))
    });
    named
}

/// Whether Commoner's theorem governs this net, so a siphon/trap answer may be
/// turned into a `Proven`.
///
/// The theorem — every siphon contains an initially marked trap implies
/// deadlock-freedom — is about an **ordinary** net, one where the only reason a
/// transition is disabled is an input place holding too few tokens. The siphon and
/// trap fixpoints in [`structural_check`] are computed from the pre/post vectors
/// alone and never read `read_places`, `inhibitor_places`, `reset_places` or
/// `consume_all`, so on a net carrying any of those the analysis answers a question
/// about a DIFFERENT, strictly more permissive net: dropping a read or inhibitor arc
/// can only add firings, which is the wrong direction for a deadlock proof. An arc
/// weight above one is the same problem — a place holding one token satisfies
/// `m >= 1` but not `exactly(2)`.
///
/// Each of these was demonstrated to produce a `Proven` for a net both executors run
/// to a dead marking: `t1: one(a) read(g) -> g` with `t2: one(g) -> a` from `{a:1}`;
/// `t: exactly(2, a) -> a` from `{a:1}`; `t: one(a) inhibitor(b) -> a` from
/// `{a:1, b:1}`. Refusing the shortcut costs a fixpoint query and sends those nets to
/// a route that models what disables them.
///
/// Modelling these features in the fixpoints instead is real work needing its own
/// proof; this only declines to claim what has not been proved.
fn commoner_applies(flat: &FlatNet) -> bool {
    flat.transitions.iter().all(|ft| {
        ft.read_places.is_empty()
            && ft.inhibitor_places.is_empty()
            && ft.reset_places.is_empty()
            && ft.consume_all.is_empty()
            && ft.pre.iter().all(|&w| w <= 1)
    })
}

/// The place names a property refers to, whichever kind it is.
fn property_place_names(property: &SmtProperty) -> Vec<&String> {
    match property {
        SmtProperty::DeadlockFree | SmtProperty::TerminatesAtSink => Vec::new(),
        SmtProperty::MutualExclusion { places }
        | SmtProperty::Unreachable { places }
        | SmtProperty::NameAligned { places }
        | SmtProperty::QuiescentNameAligned { places } => places.iter().collect(),
        SmtProperty::PlaceBound { place, .. } | SmtProperty::BranchPlaceBound { place, .. } => {
            vec![place]
        }
        SmtProperty::JoinedOrDeadLettered { pending } => vec![pending],
        // The waivers too: a mistyped waiver would never be marked, so it would
        // silently turn a waived lower bound into an unconditional one.
        SmtProperty::QuiescentCount {
            places, waived_by, ..
        } => places.iter().chain(waived_by.iter()).collect(),
    }
}

/// `net` plus an arc-less place for each place `marking` marks that `net` does not
/// declare, after the declared places and in the order the marking lists them; `None`
/// when there is none. Terminals carry over. See [`SmtVerifier::with_inert_places`].
fn inert_places_net(net: &PetriNet, marking: &MarkingState) -> Option<PetriNet> {
    let declared: HashSet<&str> = net.places().iter().map(|p| p.name()).collect();
    let inert: Vec<PlaceRef> = marking
        .places()
        .filter(|(p, _)| !declared.contains(p))
        .map(|(p, _)| PlaceRef::new(p))
        .collect();
    if inert.is_empty() {
        return None;
    }
    Some(
        PetriNet::builder(net.name())
            .places(net.places().iter().cloned())
            .places(inert)
            .transitions(net.transitions().iter().cloned())
            .terminals(net.terminals().iter().cloned())
            .build(),
    )
}

/// The first place the property names that the NET does not declare, or `None`.
///
/// The flat-path refusal below is the same check against the flattened net, but it
/// is reached only after Route B, the bounded enumeration route and the linear bound
/// have each had their chance to answer — and each of them answers a property naming
/// an absent place vacuously, in the `Proven` direction: no reachable class marks a
/// place the net has not got, and the bound's demand for it drops out of the
/// conjunction. Refusing once, before any route runs, is the only place the refusal
/// cannot be routed around.
fn unresolved_property_place_in_net(net: &PetriNet, property: &SmtProperty) -> Option<String> {
    let declared: HashSet<&str> = net.places().iter().map(|p| p.name()).collect();
    property_place_names(property)
        .into_iter()
        .find(|name| !declared.contains(name.as_str()))
        .cloned()
}

/// The first place the property names that is not in the flat net.
fn unresolved_property_place(flat: &FlatNet, property: &SmtProperty) -> Option<String> {
    property_place_names(property)
        .into_iter()
        .find(|name| !flat.place_index.contains_key(*name))
        .cloned()
}

/// The property with its place lists in canonical order; the sets are
/// unordered, so this changes nothing but the emitted script text.
fn canonical_property(flat: &FlatNet, property: &SmtProperty) -> SmtProperty {
    match property {
        // Sorted but not deduplicated: a pairwise list reads a place named twice as a
        // pair ([VER-002]), so dropping the copy would change the property.
        SmtProperty::MutualExclusion { places } => SmtProperty::MutualExclusion {
            places: canonical_order_keeping_duplicates(flat, places),
        },
        SmtProperty::Unreachable { places } => SmtProperty::Unreachable {
            places: canonical_place_order(flat, places),
        },
        other => other.clone(),
    }
}

/// Replay search bounds (C3): at most this many abstract steps between
/// consecutive decoded proof states (and after the last one) …
const REPLAY_MAX_SEGMENT_STEPS: usize = 3;
/// … and this many search nodes ADMITTED in total before the search gives up
/// (which leaves the verdict alone — exhaustion is not a no-chain finding).
/// "Admitted" is the counting rule the sibling implementations conform to:
/// non-dominated nodes only, anchor included, tripped on `>=` — see
/// [`abstract_replay::replay`].
const REPLAY_NODE_BUDGET: usize = 10_000;

/// Renders an abstract count vector with place names for the report,
/// omitting zero counts (`"p1:2, p2:1"`, or `"(empty)"`).
fn format_abstract_state(flat: &FlatNet, state: &[i64]) -> String {
    let parts: Vec<String> = flat
        .places
        .iter()
        .zip(state)
        .filter(|&(_, &count)| count != 0)
        .map(|(name, count)| format!("{name}:{count}"))
        .collect();
    if parts.is_empty() {
        "(empty)".to_string()
    } else {
        parts.join(", ")
    }
}

/// Converts an abstract count vector into the result's `MarkingState` form.
fn abstract_state_to_marking(flat: &FlatNet, state: &[i64]) -> MarkingState {
    let mut builder = MarkingStateBuilder::new();
    for (name, &count) in flat.places.iter().zip(state) {
        if count > 0 {
            builder = builder.tokens(name, count as usize);
        }
    }
    builder.build()
}

/// Processes the Z3 result into a verdict.
fn process_z3_result(
    result: &Z3Result,
    report: &mut String,
) -> (Verdict, DecodedTrace, Vec<String>) {
    match result {
        Z3Result::Proven { invariant_formula } => {
            report.push_str("Result: property proven (Spacer SAT — inductive invariant found)\n");
            let discovered = if let Some(formula) = invariant_formula {
                report.push_str(&format!("Inductive invariant: {formula}\n"));
                vec![formula.clone()]
            } else {
                Vec::new()
            };
            (
                Verdict::Proven {
                    method: "IC3/PDR".into(),
                    inductive_invariant: invariant_formula.clone(),
                },
                DecodedTrace::empty(),
                discovered,
            )
        }
        Z3Result::Violated { .. } => {
            report.push_str("Result: property violated (Spacer UNSAT — no inductive invariant)\n");
            // No trace yet: the refutation proof is a SET of ground `Reachable`
            // facts in an order the proof printer chose, so the only ordered
            // trace this crate emits is the one the abstract replay
            // reconstructs by search (see `replay_phase`).
            (Verdict::Violated, DecodedTrace::empty(), Vec::new())
        }
        Z3Result::Unknown { reason } => {
            report.push_str(&format!("Result: UNKNOWN ({reason})\n"));
            (
                Verdict::Unknown {
                    reason: reason.clone(),
                },
                DecodedTrace::empty(),
                Vec::new(),
            )
        }
    }
}

/// True if a usable `z3` executable resolves: `LIBPETRI_Z3` if set, else `z3`
/// on `PATH`, at or above [`crate::z3_process::MIN_Z3_VERSION`]. Without one
/// every SMT path returns `Unknown`; the test suites use this to skip loudly
/// rather than fail.
pub fn z3_available() -> bool {
    Z3Solver::resolve().is_ok()
}

/// Why Route B ([NU-050]) must not answer under modelled injection ([VER-006] AC8), or
/// `None` when it may. The name-partition graph supplies an environment place as an
/// inexhaustible input: never consumed, its count frozen at the initial value plus
/// outputs, and carrying no injected names. So a verdict that reads that count or
/// those names can be a vacuous `Proven`. The rules run in a fixed order, each
/// scanning places (outer) and transitions (inner) in code-point order of their names,
/// so every implementation names the same culprit. `Ignore` never reaches here; the
/// downgrade after Route B covers it.
#[allow(clippy::too_many_arguments)]
fn route_b_env_observation(
    net: &PetriNet,
    fragment: &NameFragment,
    property: &SmtProperty,
    sink_places: &[String],
    conditional_sinks: &[ConditionalSinks],
    env_places: &BTreeSet<String>,
    priority_semantics: PrioritySemantics,
    quiescence_vacuous: bool,
) -> Option<String> {
    // An environment name the net does not declare holds nothing to observe.
    let declared: HashSet<&str> = net.places().iter().map(|p| p.name()).collect();
    let env: BTreeSet<&str> = env_places
        .iter()
        .map(|s| s.as_str())
        .filter(|p| declared.contains(p))
        .collect();
    let mut transitions: Vec<_> = net.transitions().iter().collect();
    transitions.sort_by(|a, b| a.name().cmp(b.name()));
    let refuse = |place: &str, why: &str| {
        Some(format!(
            "environment place '{place}' {why}; the name-partition state-class graph \
             (NU-050, Route B) models an environment place only as an inexhaustible input, \
             not its token count or the names injected into it; refusing to certify (VER-006)"
        ))
    };

    // 1. Coloured: the graph carries no names into it.
    if let Some(p) = env.iter().find(|p| fragment.is_coloured(p)) {
        return refuse(p, "carries ν-names (a match key or carrier place)");
    }
    // 2. Inhibitor: tests the frozen count.
    for p in &env {
        if let Some(t) = transitions
            .iter()
            .find(|t| t.inhibitors().iter().any(|i| i.place.name() == *p))
        {
            return refuse(p, &format!("is tested by an inhibitor arc of transition '{}'", t.name()));
        }
    }
    // 3. Conflict pruning compares enablement against the frozen count.
    if priority_semantics == PrioritySemantics::Conflict {
        for p in &env {
            let consumers = transitions
                .iter()
                .filter(|t| t.input_specs().iter().any(|s| s.place_name() == *p))
                .count();
            if consumers >= 2 {
                return refuse(p, "is a consumed input shared under conflict priority");
            }
        }
    }
    // 4. The property reads it. A vacuous quiescence property reads nothing.
    //
    // [NU-055]: the graph never consumes an environment place, so a net reading input
    // from one has no resting class and its graph would read as vacuously aligned,
    // while the executor rests misaligned between inputs. The vacuity reading of
    // [VER-006] AC6 does not apply.
    if let (SmtProperty::QuiescentNameAligned { .. }, Some(p)) = (property, env.first()) {
        return refuse(
            p,
            "is registered and the property reads quiescence (NU-055): the graph never consumes \
             it, so a net that reads input from it has no resting class; model its input with \
             arrivals(k)",
        );
    }
    let observed: BTreeSet<&str> = if is_reachability_safety(property) {
        property_place_names(property).into_iter().map(|s| s.as_str()).collect()
    } else if quiescence_vacuous {
        BTreeSet::new()
    } else {
        match property {
            SmtProperty::DeadlockFree => env
                .iter()
                .copied()
                .filter(|p| !sink_places.iter().any(|s| s == p))
                .chain(conditional_sinks.iter().map(|c| c.marker.as_str()))
                .collect(),
            SmtProperty::TerminatesAtSink => sink_places.iter().map(|s| s.as_str()).collect(),
            SmtProperty::JoinedOrDeadLettered { .. }
            | SmtProperty::QuiescentCount { .. }
            | SmtProperty::QuiescentNameAligned { .. }
            | SmtProperty::PlaceBound { .. }
            | SmtProperty::BranchPlaceBound { .. }
            | SmtProperty::MutualExclusion { .. }
            | SmtProperty::Unreachable { .. }
            | SmtProperty::NameAligned { .. } => {
                property_place_names(property).into_iter().map(|s| s.as_str()).collect()
            }
        }
    };
    if let Some(p) = env.iter().find(|p| observed.contains(*p)) {
        return refuse(p, "is read by the property");
    }
    None
}

impl<'a> SmtVerifier<'a> {
    /// Caps the whole [`verify`](Self::verify) call at `ms` milliseconds of wall
    /// clock ([VER-013]; default: no cap, and then nothing changes).
    ///
    /// [`timeout`](Self::timeout) stays the budget of **one** z3 process, but it
    /// is granted afresh to every phase — the bound query, the state-equation
    /// phase and its certificate check, the firing bound, the HORN query and its
    /// certificate check come to about 7.5 timeouts — and the solver-free work
    /// (the enumeration route, Route B, the timed check of
    /// [`timed_counterexample_check`](Self::timed_counterexample_check)) has no
    /// timeout at all. With a total budget the deadline starts when `verify()` is
    /// entered, before the terminal rewrite; every z3 process gets
    /// `min(its budget, what is left)` and none starts once nothing is; the graph
    /// builds poll the deadline once per class; and the siphon/trap search, the
    /// semiflow enumeration and the colour-slot simplex (its own step,
    /// `colour-slot bound`) poll it inside their loops and give up without a
    /// result once it has passed. When the deadline passes before a verdict
    /// is reached the verdict is `Unknown` with the reason
    /// `total verification budget of <N> ms exhausted during <phase>`, and the
    /// report carries the same line; a verdict reached in time stands. A graph
    /// build the deadline cut short is not recorded in a
    /// [`StateSpaceCache`] as a truncation.
    ///
    /// Under a total budget the HORN query no longer keeps its full timeout
    /// after the [VER-018], [VER-019] and [VER-025] phases: it gets what they left.
    pub fn total_budget(mut self, ms: u64) -> Self {
        self.total_budget_ms = Some(ms);
        self
    }

    /// Lets the caller stop [`verify`](Self::verify) from outside it ([VER-013];
    /// default: none). Keep a clone of `token` and call
    /// [`CancelToken::cancel`] from any thread.
    ///
    /// Cancellation is the [`total_budget`](Self::total_budget)'s stop with a
    /// different trigger, and works with or without a budget: everything that
    /// polls the deadline — the clamp before each z3 process, the graph builds,
    /// the siphon/trap search, the semiflow enumeration and the colour-slot
    /// simplex, the start of each step — sees it at the same points, and a z3
    /// process running when it comes is killed and reaped at once, not left to its
    /// timeout. No further
    /// process starts. The verdict is `Unknown` with the reason
    /// `verification cancelled during <phase>`, and the report carries the same
    /// line; a verdict reached before cancellation stands. A token cancelled
    /// before the call returns at once, during `net preparation`. When a total
    /// budget is also set, whichever stop comes first names the reason. A graph
    /// build cancellation stopped is not recorded in a [`StateSpaceCache`].
    pub fn cancel_token(mut self, token: &CancelToken) -> Self {
        self.cancel_token = Some(token.clone());
        self
    }

    /// Checks a `Violated` on a timed net against the **timed** state-class graph
    /// ([VER-023]; default: off).
    ///
    /// The encoders decide the untimed abstraction ([VER-004]), so on a timed net
    /// a counterexample may be a run the timing forbids — a call answering
    /// within `window(0, 2)` raced by a `delayed(5)` watchdog never times out, yet
    /// `unreachable(TIMEOUT)` is `Violated`. With the check on, a `Violated` on a
    /// timed net with no environment places and no match transitions (the graph
    /// is name-blind), not already decided by Route B, is re-asked of the timed
    /// graph of the same net, initial marking and terminal rewrite, under
    /// [`enumeration_max_classes`](Self::enumeration_max_classes) classes and the
    /// [`total_budget`](Self::total_budget), with the same predicate, sinks and
    /// conditional sinks the graph routes use.
    /// [`VerificationResult::counterexample_timing`] then reports
    /// [`CounterexampleTiming::TimedConfirmed`] (the trace is replaced by the
    /// timed graph's shortest path), [`CounterexampleTiming::SpuriousUnderTiming`]
    /// (the graph closed with no violation: the property holds under timing) or
    /// [`CounterexampleTiming::TimedUndecided`]. **The verdict never changes**:
    /// the untimed claim is the contract, and a closed timed graph only
    /// establishes the weaker, timed one. That timed claim assumes an on-time
    /// executor with atomic firings: the graph fires every transition by its latest
    /// bound, never reaps one ([TIME-013]) and gives an action no duration, and the
    /// report says so. The check reads and writes no [`StateSpaceCache`].
    pub fn timed_counterexample_check(mut self, enabled: bool) -> Self {
        self.timed_counterexample_check = enabled;
        self
    }

    /// Assumes an **on-time executor**: no transition is reaped and none fires after
    /// its latest bound ([VER-002], [VER-004], [TIME-006], [TIME-013]; default `false`).
    ///
    /// A `deadline` / `window` transition still enabled past its latest bound plus the
    /// executor's tolerance is reaped: disabled, its tokens left in place, and not
    /// re-enabled until one of its input places changes. A late executor can therefore
    /// come to rest at a marking that still enables it. By default every quiescence
    /// property ([`SmtProperty::DeadlockFree`], [`SmtProperty::TerminatesAtSink`],
    /// [`SmtProperty::QuiescentCount`], [`SmtProperty::JoinedOrDeadLettered`] and the
    /// conditional sinks of [VER-014]) is evaluated at every **reap-quiescent** marking
    /// (one where every enabled transition is reapable) on every route, so a `Proven`
    /// holds for late executors too. A late executor also fires an `exact` transition
    /// after its bound, so Route B, the one route that keeps timing, drops the latest
    /// bound of every `deadline`, `window` and `exact` transition for every property.
    ///
    /// `true` restores the strict quiescence (no transition enabled) and Route B's
    /// strong-semantics graph, and the report of a net with such a transition then says
    /// the verdict assumes an on-time executor. On Route B that graph also reads each
    /// firing as one instant step, so a verdict Route B reaches assumes as well that an
    /// action takes no time, and its report says so
    /// ([`reaping::no_reaping_route_b_note`]): an action running while a latest bound
    /// passes lets other transitions fire first. The marking properties do not depend on
    /// it on the untimed routes. A net timed only with `immediate` and `delayed`
    /// verifies identically either way.
    pub fn assume_no_reaping(mut self, assume: bool) -> Self {
        self.assume_no_reaping = assume;
        self
    }

    /// Assumes **atomic firings**: no transition tests a place while an action that
    /// writes it is in flight ([VER-004], [EXEC-003]; default `false`).
    ///
    /// The executor consumes a firing's inputs when its action starts and deposits its
    /// outputs when the action completes; an asynchronous action leaves that gap open
    /// while it runs, and a synchronous one until the end of its firing pass. By default
    /// every transition whose output some transition tests with an inhibitor, reset or
    /// draining input (`all`, `at_least`), or that marks a terminal place, is verified in
    /// two steps: a start that consumes and marks `inflight:<name>`, and an immediate
    /// `complete:<name>` that deposits ([`crate::in_flight`]). Two readings split more:
    /// a [`SmtProperty::QuiescentCount`] with a lower bound on a net with a terminal place
    /// that does not waive it splits every transition depositing into a counted or waiver
    /// place, since a terminal stop abandons an action in flight ([EXEC-042]); and
    /// [`PrioritySemantics::Conflict`] splits every pruning transition and every
    /// transition feeding one ([`priority_semantics`](Self::priority_semantics)). A net
    /// with no such transition verifies identically either way. A split verdict also says
    /// that an action calling `ctx.flush()` is not modelled, and a counterexample that
    /// starts a transition again while it is in flight says that only the Rust executor
    /// does that ([CONC-002]).
    ///
    /// `true` reads every firing as one step again, and the report of a net with such a
    /// transition then says the verdict rests on that assumption.
    pub fn assume_atomic_firing(mut self, assume: bool) -> Self {
        self.assume_atomic_firing = assume;
        self
    }

    /// The declared carrier places ([NU-051]), as a hook configured them: the open-net
    /// route splits its closed net with them ([VER-022], [VER-004]).
    pub(crate) fn configured_carrier_places(&self) -> &HashSet<String> {
        &self.carrier_places
    }

    /// The declared mint transitions ([NU-010]), as a hook configured them: the open-net
    /// route rejects a name that is not in its net before either route runs ([VER-022]).
    pub(crate) fn configured_mint_transitions(&self) -> &HashSet<String> {
        &self.mint_transitions
    }

    /// The listed rest transitions ([VER-026]), as a hook configured them: the open-net
    /// route rejects them before either route runs ([VER-022]).
    pub(crate) fn configured_rest_transitions(&self) -> &BTreeSet<String> {
        &self.rest_transitions
    }

    /// Names the transitions that model the environment of a closed open net
    /// ([VER-022]); the in-flight split leaves them atomic ([VER-004]).
    pub(crate) fn environment_steps(mut self, names: impl IntoIterator<Item = String>) -> Self {
        self.environment_steps.extend(names);
        self
    }

    /// Names the reapable transitions for a net whose timing a rewrite is about to
    /// drop (the open-net route's untimed copy, [VER-022]).
    pub(crate) fn reapable_transitions(mut self, names: BTreeSet<String>) -> Self {
        self.reapable = Some(names);
        self
    }

    /// Names the reapable transitions off `self.net` unless the caller already did.
    fn name_reapable(&mut self) {
        if self.reapable.is_none() {
            self.reapable = Some(reaping::reapable_transitions(self.net));
        }
    }

    /// The transitions whose enabledness does not keep a marking from resting: none
    /// under [`assume_no_reaping`](Self::assume_no_reaping).
    fn reapable_set(&self) -> BTreeSet<String> {
        if self.assume_no_reaping {
            return BTreeSet::new();
        }
        match &self.reapable {
            Some(names) => names.clone(),
            None => reaping::reapable_transitions(self.net),
        }
    }

    /// The transitions whose latest bound a late executor overruns ([TIME-006],
    /// [TIME-013]): every `deadline`, `window` and `exact` transition of `self.net`,
    /// none under [`assume_no_reaping`](Self::assume_no_reaping). The timed graph of
    /// Route B drops their latest bound ([`reaping::relax_late`]).
    fn late_set(&self) -> BTreeSet<String> {
        if self.assume_no_reaping {
            return BTreeSet::new();
        }
        reaping::late_transitions(self.net)
    }

    /// The reapable transitions the caller's net has, whether or not they are read so.
    fn reapable_in_net(&self) -> BTreeSet<String> {
        match &self.reapable {
            Some(names) => names.clone(),
            None => reaping::reapable_transitions(self.net),
        }
    }

    /// Runs Route B ([NU-050]) on this configuration, its graph reading `priority`
    /// ([NU-052]). Declines first, by name, where the graph would answer about
    /// something the net does not do ([VER-006] AC8, AC10).
    fn run_route_b(&self, name_alignment: bool, priority: PrioritySemantics) -> RouteB {
        let env_refs: Vec<&str> = self.env_places.iter().map(|s| s.as_str()).collect();
        let carrier_set: BTreeSet<String> = self.carrier_places.iter().cloned().collect();
        let mint_set = self.declared_mints();
        let quiescence_vacuous = self.quiescence_vacuous();
        // [VER-006] AC8: Route B models an environment place only as an
        // inexhaustible input. A verdict that reads its count or its names would
        // be vacuous, so decline here; Route A and the flat path could only
        // return the same Unknown without the reason.
        //
        // [VER-006] AC10: under `Arrivals(k)` the net has no environment places
        // left, but an injection transition feeding a coloured place would be
        // read as a mint; decline by name, as for an environment place above.
        // A marked coloured place lifts this decline: Route B then declines the net
        // and the pipeline below decides it. Not for a name-alignment property
        // ([NU-055]): nothing below decides it, and its refusal order puts the
        // arrival refusal before the marked place.
        let arrival_declined = self.coloured_arrival_reason().filter(|_| {
            name_fragment::classify(
                self.net,
                self.fragment_mode,
                &carrier_set,
                &every_transition(self.net),
                name_alignment,
            )
            .is_some_and(|fragment| {
                name_alignment || fragment.coloured_order.iter().all(|p| self.initial_marking.count(p) == 0)
            })
        });
        if arrival_declined.is_none() && self.rest_coloured_write().is_some() {
            return RouteB::Outside;
        }
        let declined = if arrival_declined.is_some() {
            arrival_declined
        } else if self.env_places.is_empty() || self.ignores_environment() {
            None
        } else {
            name_fragment::classify(self.net, self.fragment_mode, &carrier_set, &mint_set, name_alignment).and_then(
                |fragment| {
                    route_b_env_observation(
                        self.net,
                        &fragment,
                        &self.property,
                        &self.sink_places,
                        &self.conditional_sinks,
                        &self.env_places,
                        // [NU-052]: `Conflict` only where conflict priority applies;
                        // Route B turns it off itself on a net with a reapable
                        // transition, and the split may have turned it off here.
                        self.route_b_priority(),
                        quiescence_vacuous,
                    )
                    // [VER-026]: only where Route B would build the graph.
                    .or_else(|| {
                        let builds = name_alignment
                            || fragment.coloured_order.iter().all(|p| self.initial_marking.count(p) == 0);
                        builds.then(|| {
                            rest_transitions::rest_environment_test(self.net, &self.rest_transitions, &self.env_places)
                        })?
                    })
                },
            )
        };
        if let Some(reason) = declined {
            return RouteB::Declined(reason);
        }
        match nu_scg_verifier::route_b_run(
            self.net,
            &self.initial_marking,
            &self.property,
            &self.sink_places,
            &env_refs,
            &self.env_mode,
            self.nu_max_classes,
            self.fragment_mode,
            &carrier_set,
            &mint_set,
            priority,
            &self.conditional_sinks,
            &self.reapable_set(),
            &self.late_set(),
            // [NU-050]: the truncation reason advises a budget place only when none is.
            !self.budget_places.is_empty(),
            self.rest_guard().as_ref(),
        ) {
            Some((outcome, end)) => RouteB::Ran { outcome, quiescence_vacuous, end },
            // Route B builds no graph outside its fragment, nor on a net whose coloured
            // place starts marked; the two are told apart for the reason.
            None => name_fragment::classify(self.net, self.fragment_mode, &carrier_set, &mint_set, name_alignment)
                .and_then(|fragment| {
                    fragment.coloured_order.into_iter().find(|p| self.initial_marking.count(p) != 0)
                })
                .map_or(RouteB::Outside, RouteB::MarkedColoured),
        }
    }

    /// The priority semantics Route B may read on this configuration ([NU-052]):
    /// `Conflict` only where [`Self::conflict_pruning_applies`].
    fn route_b_priority(&self) -> PrioritySemantics {
        if self.conflict_pruning_applies() {
            PrioritySemantics::Conflict
        } else {
            PrioritySemantics::None
        }
    }

    /// Writes the Route B section of the report for `outcome`, with `property` on its
    /// `Property:` line, and applies the [VER-006] downgrade of a `Proven` under
    /// `Ignore` to its verdict.
    fn route_b_section(
        &self,
        outcome: &mut NuScgOutcome,
        quiescence_vacuous: bool,
        name_alignment: bool,
        property: &str,
        report: &mut String,
    ) {
        report.push_str("=== ν-net Route B: name-aware state-class graph (NU-050) ===\n");
        report.push_str(&format!("Property: {property}\n"));
        report.push_str(&format!("Name-partition state classes: {}\n", outcome.class_count));
        report.push_str(&outcome.note);
        // [NU-055]: Route B's own refusals (an uncoloured place, a marked
        // coloured place) and its truncation, which nothing else answers.
        if let (true, Verdict::Unknown { reason }) = (name_alignment, &outcome.verdict) {
            report.push_str(&format!("UNKNOWN: {reason}\n"));
        }
        // [NU-010], [NU-051]: the actions whose writes the verdict trusts.
        let carrier_set: BTreeSet<String> = self.carrier_places.iter().cloned().collect();
        if let Some(fragment) = name_fragment::classify(
            self.net,
            self.fragment_mode,
            &carrier_set,
            &self.declared_mints(),
            name_alignment,
        ) {
            report.push_str(&name_fragment::contract_note(&fragment.mints, &fragment.relays));
        }
        if quiescence_vacuous {
            report.push_str(QUIESCENCE_VACUITY_NOTE);
        }
        if !outcome.transitions.is_empty() {
            report.push_str(&format!(
                "Counterexample trace: {} states, {} transitions\n",
                outcome.trace.len(),
                outcome.transitions.len()
            ));
        }
        // [VER-006] binds every route that can return Proven, not only the SMT
        // encoding. Under Ignore the name-partition graph treats an environment
        // place as an ordinary empty one, so a bound that holds only because
        // injection never happens is exactly the vacuous proof the guard exists
        // to refuse.
        if matches!(outcome.verdict, Verdict::Proven { .. }) && self.ignores_environment() {
            let reason = IGNORE_MODE_VACUITY_REASON.to_string();
            report.push_str(&format!("Downgraded to UNKNOWN: {reason}\n"));
            outcome.verdict = Verdict::Unknown { reason };
        }
    }

    /// The result of a verdict Route B reached, its section already written
    /// ([`Self::route_b_section`]).
    fn route_b_result(&self, outcome: NuScgOutcome, mut report: String, start: Instant) -> VerificationResult {
        let elapsed_ms = start.elapsed().as_millis() as u64;
        report.push_str(&format!("\nElapsed: {elapsed_ms}ms\n"));
        build_result(
            outcome.verdict,
            VerificationRoute::NuScg,
            report,
            elapsed_ms,
            self.route_b_statistics(),
            Diagnostics {
                trace: DecodedTrace {
                    trace: outcome.trace,
                    transitions: outcome.transitions,
                },
                ..Diagnostics::none()
            },
        )
    }

    /// [NU-050]: decides a `Violated` of the name-blind pipeline on a net with match
    /// transitions, which may join two different names. Route B decides it when it
    /// can, its section and the line saying what it made of the counterexample
    /// written to `report`. Otherwise the `Violated` stands only when the
    /// counterexample fires no matched transition. Unless it stands, the
    /// `Name-blind firing sequence:` line comes first, since no `RESULT` block will
    /// list the run. `fired` is the counterexample's firing sequence (labels of `flat`)
    /// and markings, `None` when there is none or it was not replayed, which counts as one
    /// that fires a matched transition. A run that fires a rest transition where the counts
    /// enable a ν-join does not stand either ([VER-026]). `property` is the `Property:` line
    /// of the Route B section; `off_nu` says what keeps the net off Route B.
    ///
    /// Route B has not run before in the call: its trigger in `verify_net` is false
    /// for a reachability-safety property with a budget place, the only verdict the
    /// ν guard leaves a name-blind `Violated` for ([`apply_nu_guard`]).
    ///
    /// A total-budget stop or a cancellation as Route B starts or while it builds is
    /// Route B not deciding. The reason names the step the stop was charged to
    /// ([VER-013]): the step that was running before, when the poll on entering
    /// Route B finds it, and Route B itself once it runs. [`finish`] keeps the
    /// reason, which already reports the stop.
    fn name_blind_violated(
        &mut self,
        flat: &FlatNet,
        fired: Option<&DecodedTrace>,
        property: &str,
        off_nu: &OffNuRoutes,
        entry: usize,
        report: &mut String,
    ) -> NameBlindViolated {
        #[cfg(test)]
        if self.cancel_at_confirmation {
            if let Some(token) = total_budget::cancel_token() {
                token.cancel();
            }
        }
        let rest_past_join = fired.and_then(|run| rest_fired_past_join(run, self.net, flat));
        let fired = fired.map(|run| run.transitions.as_slice());
        let quoted = |names: &[&str]| names.iter().map(|n| format!("'{n}'")).collect::<Vec<_>>().join(", ");
        // The matched transitions the run fires, in firing order; `None` when it was not
        // replayed, which counts as one that may fire any of them.
        let fired_matched: Option<Vec<&str>> = fired.map(|steps| {
            let matched = matched_flat_labels(self.net, flat);
            let mut names: Vec<&str> = Vec::new();
            for step in steps {
                if let Some(&name) = matched.get(step.as_str()) {
                    if !names.contains(&name) {
                        names.push(name);
                    }
                }
            }
            names
        });
        let net = self.net;
        let all_matched = || -> Vec<&str> {
            net.transitions().iter().filter(|t| t.match_spec().is_some()).map(|t| t.name()).collect()
        };
        // [VER-003]: the phase's entry comes before Route B's, as the hand-over did.
        let attempt = &mut self.attempts[entry];
        attempt.outcome = AttemptOutcome::Refused;
        attempt.reason = match (&rest_past_join, &fired_matched) {
            (Some(rest), _) => format!("{}; handed to Route B (NU-050)", rest.reason),
            (None, Some(names)) if names.is_empty() => {
                "the name-blind counterexample fires no matched transition; handed to Route B (NU-050)".to_string()
            }
            (None, Some(names)) => format!(
                "the name-blind counterexample fires the matched transition(s) {}; handed to Route B (NU-050)",
                quoted(names)
            ),
            (None, None) => format!(
                "the name-blind counterexample was not replayed, so it may fire the matched transition(s) {}; \
                 handed to Route B (NU-050)",
                quoted(&all_matched())
            ),
        };
        attempt.transition = match &rest_past_join {
            Some(rest) => Some(rest.transition.clone()),
            None => fired_matched.as_ref().and_then(|names| names.first()).map(|name| name.to_string()),
        };
        let decided = if total_budget::step(ROUTE_B_PHASE) {
            Err(total_budget::stopped_reason().unwrap_or_else(|| "verification stopped".to_string()))
        } else {
            self.route_b_decides(off_nu)
        };
        let why = match decided {
            Ok((mut outcome, quiescence_vacuous)) => {
                name_blind_sequence(fired, report);
                let line = if outcome.verdict.is_violated() {
                    "ν-net: the exact Route B confirms the name-blind counterexample; its own \
                     counterexample replaces it (NU-050).\n"
                } else {
                    "ν-net: the exact Route B refutes the name-blind counterexample (NU-050).\n"
                };
                report.push_str(line);
                self.route_b_section(&mut outcome, quiescence_vacuous, false, property, report);
                return NameBlindViolated::RouteB(outcome);
            }
            Err(why) => why,
        };
        if let Some(rest) = rest_past_join {
            name_blind_sequence(fired, report);
            return NameBlindViolated::Unknown(format!(
                "{}, and Route B did not decide: {why} (NU-050)",
                rest.reason
            ));
        }
        match fired_matched {
            Some(names) if names.is_empty() => {
                report.push_str(
                    "Note: the counterexample fires no matched (ν-join) transition, so name \
                     equality does not bear on it (NU-050).\n",
                );
                NameBlindViolated::Keep
            }
            Some(names) => {
                name_blind_sequence(fired, report);
                NameBlindViolated::Unknown(format!(
                    "the name-blind counterexample fires the matched transition(s) {}, whose name \
                     equality the encoding does not check, and Route B did not decide: {why} (NU-050)",
                    quoted(&names)
                ))
            }
            None => NameBlindViolated::Unknown(format!(
                "the name-blind counterexample was not replayed, so it may fire the matched \
                 transition(s) {}, whose name equality the encoding does not check, and Route B \
                 did not decide: {why} (NU-050)",
                quoted(&all_matched())
            )),
        }
    }

    /// Runs Route B for a verdict the pipeline handed over ([NU-050] s22, s27), its step
    /// already started, and records Route B's entry ([VER-003]). `Ok` with the outcome
    /// and whether the quiescence property holds vacuously when Route B decides: a
    /// `Violated`, or a `Proven` that no `Ignore` refuses ([VER-006]). `Err` with why not
    /// otherwise, the stop reason first ([VER-013]).
    fn route_b_decides(&mut self, off_nu: &OffNuRoutes) -> Result<(NuScgOutcome, bool), String> {
        let why = match self.run_route_b(false, self.route_b_priority()) {
            RouteB::Ran { outcome, quiescence_vacuous, end } => match &outcome.verdict {
                Verdict::Proven { .. } if self.ignores_environment() => {
                    self.record(
                        ROUTE_B_PHASE,
                        VerificationRoute::NuScg,
                        AttemptOutcome::Refused,
                        IGNORE_MODE_VACUITY_REASON.to_string(),
                    )
                    .by_name = true;
                    IGNORE_MODE_VACUITY_REASON.to_string()
                }
                Verdict::Unknown { reason } => {
                    let reason = reason.clone();
                    self.record_route_b(&outcome, &end);
                    reason
                }
                _ => {
                    self.record_route_b(&outcome, &end);
                    return Ok((outcome, quiescence_vacuous));
                }
            },
            RouteB::Declined(reason) => {
                self.record_route_b_decline(reason.clone(), None);
                reason
            }
            RouteB::Outside => {
                let reason = fragment_decline(self.fragment_mode, off_nu.pointer.as_deref());
                self.record_route_b_decline(reason.clone(), off_nu.first());
                reason
            }
            RouteB::MarkedColoured(place) => {
                let reason = marked_coloured_decline(&place);
                self.record_route_b_decline(reason.clone(), None);
                reason
            }
        };
        Err(total_budget::stopped_reason().unwrap_or(why))
    }

    /// [NU-050] s27, s28: an `Unknown` the pipeline would answer for a
    /// reachability-safety property of a net with match transitions, a declared budget
    /// place and no key drain goes to Route B, when Route B has not run in the call
    /// (its up-front slot, or [`Self::name_blind_violated`]), no refusal came before
    /// every route and the call is not stopped ([VER-013]). Route B's `Proven` (unless
    /// `Ignore` refuses it, [VER-006]) or `Violated` is the answer; otherwise the
    /// `Unknown` stays, its reason extended by why Route B did not decide, and so does
    /// its route. A stop found as Route B starts leaves the result to [`finish`].
    fn route_b_on_unknown(&mut self, mut result: VerificationResult, start: Instant) -> VerificationResult {
        let Verdict::Unknown { reason } = &result.verdict else {
            return result;
        };
        let has_match = self.net.transitions().iter().any(|t| t.match_spec().is_some());
        let tried = self.attempts.iter().any(|a| a.phase == ROUTE_B_PHASE);
        let refused_up_front =
            self.attempts.iter().any(|a| a.phase == NET_PREPARATION && a.outcome == AttemptOutcome::Refused);
        if !has_match
            || self.budget_places.is_empty()
            || !is_reachability_safety(&self.property)
            || self.property.is_name_alignment()
            || !name_fragment::key_drains(self.net).is_empty()
            || tried
            || refused_up_front
            || total_budget::stopped_reason().is_some()
        {
            return result;
        }
        let reason = reason.clone();
        if total_budget::step(ROUTE_B_PHASE) {
            return result;
        }
        let off_nu = self.off_nu_routes(has_match, false);
        match self.route_b_decides(&off_nu) {
            Ok((mut outcome, quiescence_vacuous)) => {
                let mut report = std::mem::take(&mut result.report);
                strip_elapsed(&mut report);
                report.push_str("ν-net: the exact Route B decides the query the pipeline left Unknown (NU-050).\n");
                let property = self.property_line();
                self.route_b_section(&mut outcome, quiescence_vacuous, false, &property, &mut report);
                self.route_b_result(outcome, report, start)
            }
            Err(why) => {
                let reason = format!("{reason}; Route B did not decide: {why} (NU-050)");
                strip_elapsed(&mut result.report);
                result.report.push_str(&format!(
                    "ν-net: Route B, tried for the query the pipeline left Unknown, did not decide (NU-050): \
                     {why}\nUNKNOWN: {reason}\n"
                ));
                result.elapsed_ms = start.elapsed().as_millis() as u64;
                result.report.push_str(&format!("\nElapsed: {}ms\n", result.elapsed_ms));
                result.verdict = Verdict::Unknown { reason };
                result
            }
        }
    }

    /// The `Property:` line of a report: the property, then its sink declarations
    /// ([VER-002], [VER-014]) in declaration order.
    fn property_line(&self) -> String {
        let desc = self.property.description();
        match describe_sinks(&self.sink_places, &self.conditional_sinks) {
            Some(sinks) => format!("{desc} ({sinks})"),
            None => desc,
        }
    }

    /// What keeps the net off both ν routes, when a declaration does ([`OffNuRoutes`]).
    /// Nothing unless the net has match transitions or the property is a name-alignment
    /// one.
    fn off_nu_routes(&self, has_match: bool, name_alignment: bool) -> OffNuRoutes {
        if !has_match && !name_alignment {
            return OffNuRoutes::default();
        }
        if let Some(RestRefusal { reason, transition }) = self.rest_coloured_write() {
            return OffNuRoutes { pointer: Some(reason), first: Some(transition) };
        }
        let carriers: BTreeSet<String> = self.carrier_places.iter().cloned().collect();
        let names = name_fragment::undeclared_mints_for(
            self.net,
            self.fragment_mode,
            &carriers,
            &self.declared_mints(),
            name_alignment,
        );
        OffNuRoutes {
            pointer: (!names.is_empty()).then(|| name_fragment::undeclared_mints_pointer(&names)),
            first: names.into_iter().next(),
        }
    }

    /// Records a phase that ran ([VER-003]) and returns its entry, for the optional
    /// fields.
    fn record(
        &mut self,
        phase: &str,
        route: VerificationRoute,
        outcome: AttemptOutcome,
        reason: String,
    ) -> &mut RouteAttempt {
        self.attempts.push(RouteAttempt::new(phase, route, outcome, reason));
        self.attempts.last_mut().expect("an entry was just pushed")
    }

    /// Records a phase that ran to its end without a verdict, with the per-query
    /// timeout as its limit when that is what stopped its solver ([VER-013] s6).
    fn record_unknown(&mut self, phase: &str, route: VerificationRoute, reason: String) -> &mut RouteAttempt {
        let limit = is_timeout(&reason).then(|| AttemptLimit::new("timeout_ms", self.timeout_ms));
        let entry = self.record(phase, route, AttemptOutcome::Unknown, reason);
        entry.limit = limit;
        entry
    }

    /// Records the phase whose `result` ends the call, `Decided` on the result's route.
    fn record_end(&mut self, phase: &str, by_name: bool, result: &VerificationResult) {
        let firings = result.counterexample_transitions.len();
        let entry = match &result.verdict {
            Verdict::Unknown { reason } => self.record(phase, result.route, AttemptOutcome::Unknown, reason.clone()),
            verdict => self.record(phase, result.route, AttemptOutcome::Decided, decided_reason(verdict, firings)),
        };
        entry.by_name = by_name;
    }

    /// Records a phase whose verdict passed the ν guard ([`apply_nu_guard`]) and the
    /// [VER-006] `Ignore` refusal: `Decided` (its reason settled with the result,
    /// [`Self::settle`]), or `Refused` naming the key drain ([NU-050] s21) or the first
    /// undeclared mint ([NU-010]) the refusal names.
    fn record_guarded(
        &mut self,
        phase: &str,
        route: VerificationRoute,
        by_name: bool,
        verdict: &Verdict,
        key_drains: &[name_fragment::KeyDrain<'_>],
        off_nu: &OffNuRoutes,
    ) {
        let Verdict::Unknown { reason } = verdict else {
            self.record(phase, route, AttemptOutcome::Decided, decided_reason(verdict, 0)).by_name = by_name;
            return;
        };
        let drain = key_drains.first().filter(|_| *reason == name_fragment::key_drain_reason(key_drains));
        let mint = off_nu.pointer.as_deref().filter(|p| reason.ends_with(p)).and(off_nu.first());
        let entry = self.record(phase, route, AttemptOutcome::Refused, reason.clone());
        entry.by_name = by_name;
        match drain {
            Some(drain) => {
                entry.transition = Some(drain.transition.to_string());
                entry.place = Some(drain.place.to_string());
            }
            None => entry.transition = mint.map(str::to_string),
        }
    }

    /// Settles the entry at `index` once the verdict is final: `Decided` with the
    /// verdict's reason, or `Refused` when a check after the phase took its verdict
    /// back (the certificate check, the replay).
    fn settle(&mut self, index: usize, verdict: &Verdict, firings: usize) {
        let entry = &mut self.attempts[index];
        match verdict {
            Verdict::Unknown { reason } => {
                if entry.outcome == AttemptOutcome::Decided {
                    // A stop of the call takes the verdict back: the refusal names the stop,
                    // as in Java and TypeScript, not the downgrade it caused ([VER-003]).
                    entry.outcome = AttemptOutcome::Refused;
                    entry.reason = total_budget::stopped_reason().unwrap_or_else(|| reason.clone());
                }
            }
            verdict => {
                entry.outcome = AttemptOutcome::Decided;
                entry.reason = decided_reason(verdict, firings);
                entry.limit = None;
                entry.transition = None;
                entry.place = None;
            }
        }
    }

    /// Records a Route B run that built its graph ([VER-003]): `Decided`, or why not,
    /// with the class bound and the first place the truncation reason names
    /// ([NU-050]). A graph that decided but whose `Proven` the [VER-006] `Ignore`
    /// refusal took back is `Refused`.
    fn record_route_b(&mut self, outcome: &NuScgOutcome, end: &RouteBEnd) {
        let (kind, reason) = match &outcome.verdict {
            Verdict::Unknown { reason } => (
                match end {
                    RouteBEnd::Decided => AttemptOutcome::Refused,
                    RouteBEnd::Truncated { .. } => AttemptOutcome::Truncated,
                    RouteBEnd::Stopped => AttemptOutcome::Stopped,
                    RouteBEnd::Declined { .. } => AttemptOutcome::Declined,
                },
                reason.clone(),
            ),
            verdict => (AttemptOutcome::Decided, decided_reason(verdict, outcome.transitions.len())),
        };
        let max_classes = self.nu_max_classes as u64;
        let entry = self.record(ROUTE_B_PHASE, VerificationRoute::NuScg, kind, reason);
        entry.by_name = true;
        match (kind, end) {
            (AttemptOutcome::Truncated, RouteBEnd::Truncated { top_place }) => {
                entry.limit = Some(AttemptLimit::new(nu_scg_verifier::MAX_CLASSES_OPTION, max_classes));
                entry.place = top_place.clone();
            }
            (AttemptOutcome::Stopped, _) => {
                if let Some(stop) = total_budget::stopped_reason() {
                    entry.reason = stop;
                }
                entry.limit = stop_limit();
            }
            (AttemptOutcome::Declined, RouteBEnd::Declined { place }) => entry.place = place.clone(),
            _ => {}
        }
    }

    /// Records a Route B run that declined before building its graph ([VER-003]).
    fn record_route_b_decline(&mut self, reason: String, transition: Option<&str>) {
        let entry = self.record(ROUTE_B_PHASE, VerificationRoute::NuScg, AttemptOutcome::Declined, reason);
        entry.by_name = true;
        entry.transition = transition.map(str::to_string);
    }

    /// The statistics of a Route B result: the graph uses no invariant.
    fn route_b_statistics(&self) -> VerificationStatistics {
        VerificationStatistics {
            places: self.net.places().len(),
            transitions: self.net.transitions().len(),
            invariants_found: 0,
            structural_result: "n/a (ν name-partition SCG)".into(),
        }
    }

    /// The `Unknown` result of a query Route B declined before building its graph, with
    /// `property` on the `Property:` line and `reason` on the report line `label`.
    fn route_b_declined(
        &self,
        mut report: String,
        property: &str,
        label: &str,
        reason: String,
        start: Instant,
    ) -> VerificationResult {
        let elapsed_ms = start.elapsed().as_millis() as u64;
        report.push_str("=== ν-net Route B: name-aware state-class graph (NU-050) ===\n");
        report.push_str(&format!("Property: {property}\n"));
        report.push_str(&format!("{label}: {reason}\n"));
        report.push_str(&format!("\nElapsed: {elapsed_ms}ms\n"));
        build_result(
            Verdict::Unknown { reason },
            VerificationRoute::NuScg,
            report,
            elapsed_ms,
            self.route_b_statistics(),
            Diagnostics::none(),
        )
    }

    /// The flat net every encoder reads, its reapable transitions
    /// ([`net_flattener::flatten_with_reapable`]) and its rest roles marked.
    fn flatten(&self) -> FlatNet {
        let reapable = self.reapable_set();
        let mut flat = net_flattener::flatten_with_reapable(self.net, &|t| reapable.contains(t.name()));
        if let Some(rest) = self.rest_guard() {
            rest_transitions::mark_rest_rows(&rest, self.net, &mut flat);
        }
        flat
    }

    /// The report line on reaping ([TIME-013]) for a net with a reapable transition:
    /// the reap-aware reading of a quiescence property, or the on-time executor a
    /// verdict reached under [`assume_no_reaping`](Self::assume_no_reaping) rests on.
    /// On a ν-net Route B also reads the latest bounds ([TIME-006]), so there an `exact`
    /// transition alone makes the assumption line appear. `None` when the net has no
    /// such transition, or lateness cannot bear on the verdict: a marking property off
    /// Route B. `route_b` picks the assumption line of a verdict Route B reached, which
    /// also assumes that an action takes no time ([`reaping::no_reaping_route_b_note`]).
    fn reaping_line(&self, route_b: bool) -> Option<String> {
        let in_net = self.reapable_in_net();
        // [NU-055]: a name-alignment property goes to Route B on any net.
        let on_route_b = self.property.is_name_alignment()
            || self.net.transitions().iter().any(|t| t.match_spec().is_some());
        let mut late_in_net = in_net.clone();
        if on_route_b {
            late_in_net.extend(reaping::late_transitions(self.net));
        }
        if late_in_net.is_empty() {
            return None;
        }
        if is_reachability_safety(&self.property) && !on_route_b {
            return None;
        }
        if self.assume_no_reaping && route_b {
            Some(reaping::no_reaping_route_b_note(&late_in_net))
        } else if self.assume_no_reaping {
            Some(reaping::no_reaping_assumption_note(&late_in_net))
        } else if in_net.is_empty() {
            // Route B's own note says which latest bounds it lifted.
            None
        } else {
            Some(reaping::reap_aware_note(&in_net))
        }
    }

    /// The [CORE-037] report lines: one `WARNING:` line per dead read, inhibitor
    /// or reset arc, judged against this verification's initial marking and
    /// environment places.
    fn dead_arc_lines(&self) -> Vec<String> {
        libpetri_core::dead_arcs::dead_arcs(
            self.net,
            |p| self.env_places.contains(p),
            |p| self.initial_marking.count(p) > 0,
        )
        .iter()
        .map(|d| format!("WARNING: {}\n", d.message()))
        .collect()
    }

    /// What the end-of-`verify()` wrapper needs to classify a `Violated`
    /// ([VER-003]) and run the timed check ([VER-023]) on the same net, initial
    /// marking, property and sinks the routes used — after the terminal
    /// rewrite, so the check sees the net they saw.
    fn timed_check_setup(&self) -> TimedCheckSetup<'a> {
        TimedCheckSetup {
            net: self.net,
            initial_marking: self.initial_marking.clone(),
            property: self.property.clone(),
            sink_places: self.sink_places.clone(),
            conditional_sinks: self.conditional_sinks.clone(),
            max_classes: self.enumeration_max_classes,
            enabled: self.timed_counterexample_check,
            untimed: scg_verifier::is_untimed(self.net),
            has_environment: !self.env_places.is_empty(),
            has_match: self.net.transitions().iter().any(|t| t.match_spec().is_some()),
            reapable: self.reapable_set(),
            rest: self.rest_guard(),
        }
    }
}

/// The `Arrivals(k)` rewrite a verification applied ([VER-006]).
struct ArrivalsApplied {
    /// The mandatory arrivals per environment place: `0` under `Arrivals(k)`.
    min: usize,
    k: usize,
    /// The environment places it feeds, in registration order; empty for `k = 0`.
    injected: Vec<String>,
}

impl ArrivalsApplied {
    /// The report line saying the net was closed, and how.
    fn report_line(&self) -> String {
        if self.injected.is_empty() {
            return "Environment: arrivals(0) — nothing is injected; the environment places are \
                    ordinary places (VER-006)"
                .to_string();
        }
        let (min, k) = (self.min, self.k);
        if min == 0 {
            let parts: Vec<String> = self
                .injected
                .iter()
                .enumerate()
                .map(|(i, p)| format!("env:arrive?[{i}]:{p} from env:optional[{i}] (at most {k})"))
                .collect();
            return format!(
                "Environment: arrivals({k}) — net closed before any route: {} (VER-006)",
                parts.join(", ")
            );
        }
        let mut parts: Vec<String> = Vec::new();
        for (i, p) in self.injected.iter().enumerate() {
            parts.push(format!("env:arrive[{i}]:{p} from env:arrivals[{i}] (exactly {min})"));
            if k > min {
                parts.push(format!(
                    "env:arrive?[{i}]:{p} from env:optional[{i}] (at most {})",
                    k - min
                ));
            }
        }
        format!(
            "Environment: arrivals({min}..{k}) — net closed before any route: {} (VER-006)",
            parts.join(", ")
        )
    }
}

/// See [`SmtVerifier::timed_check_setup`].
struct TimedCheckSetup<'n> {
    net: &'n PetriNet,
    initial_marking: MarkingState,
    property: SmtProperty,
    sink_places: Vec<String>,
    conditional_sinks: Vec<ConditionalSinks>,
    max_classes: usize,
    enabled: bool,
    untimed: bool,
    has_environment: bool,
    has_match: bool,
    /// The transitions a late executor can reap ([TIME-013]); empty under
    /// `assume_no_reaping`.
    reapable: BTreeSet<String>,
    /// The guard of the rest transitions ([VER-026]).
    rest: Option<RestGuard>,
}

/// The end of every `verify()` call, whichever route answered — one wrapper,
/// like the ν guard, so no exit can skip it:
///
/// 1. a `Violated` gets its [`CounterexampleTiming`] ([VER-003]), running the
///    timed check of [VER-023] when it is on and applies;
/// 2. an `Unknown` reached after the total budget ran out says so ([VER-013]);
/// 3. the [CORE-037] dead-arc warnings open the report.
///
/// None of it changes a verdict that was reached.
fn finish(
    mut result: VerificationResult,
    setup: &TimedCheckSetup<'_>,
    dead_arcs: &[String],
    arrivals_line: Option<&str>,
    reaping_line: Option<&str>,
) -> VerificationResult {
    if result.verdict.is_violated() {
        let timing = if setup.untimed {
            CounterexampleTiming::UntimedNet
        } else if result.route == VerificationRoute::NuScg {
            CounterexampleTiming::TimedExact
        } else if !setup.enabled || setup.has_environment || setup.has_match {
            // The graph models no injection ([VER-006]) and is name-blind, so on
            // those nets neither its violation nor its closure would mean
            // anything ([VER-023] conditions 2 and 3).
            CounterexampleTiming::UntimedAbstraction
        } else {
            timed_counterexample_check(&mut result, setup)
        };
        result.counterexample_timing = Some(timing);
    }
    // A reason that already reports the stop keeps it: the [NU-050] reason of a
    // name-blind `Violated` the stopped Route B did not decide names the matched
    // transitions as well.
    if let Verdict::Unknown { reason } = &result.verdict {
        if !total_budget::reports_stop(reason) {
            if let Some(stopped) = total_budget::stopped_reason() {
                result
                    .report
                    .push_str(&format!("\n=== RESULT ===\n\nUNKNOWN: {stopped}\n"));
                result.verdict = Verdict::Unknown { reason: stopped };
            }
        }
    }
    attempts_close(&mut result);
    // The report opens with the total budget, when one is set ([VER-013]), the
    // `Arrivals(k)` closure ([VER-006]), and the dead-arc warnings of [CORE-037],
    // read off the net as the caller passed it.
    let mut head = String::new();
    if let Some(ms) = total_budget::budget_ms() {
        head.push_str(&format!("Total budget: {ms} ms\n"));
    }
    if let Some(line) = arrivals_line {
        head.push_str(line);
        head.push_str("\n\n");
    }
    // [TIME-013]: how the verdict reads reaping, on a net that has a reapable transition.
    if let Some(line) = reaping_line {
        head.push_str(line);
        head.push('\n');
    }
    if !dead_arcs.is_empty() {
        head.push_str(&dead_arcs.concat());
        head.push('\n');
    }
    result.report.insert_str(0, &head);
    // [CONC-002]: a counterexample that starts a transition while an earlier firing of
    // it is in flight is a run of the Rust executor only.
    if result.verdict.is_violated() {
        if let Some(note) =
            in_flight::restart_note(&result.counterexample_trace, &result.counterexample_transitions)
        {
            result.report.push_str(&note);
        }
    }
    debug_assert_eq!(attempts_violation(&result), None, "{:#?}\n{}", result.attempts, result.report);
    result
}

/// Closes the attempt list of an `Unknown` ([VER-003]). A stop ([VER-013]) marks the
/// step it was charged to `stopped`: the last entry when that is the step, a new one
/// otherwise. A call that was not stopped and ran more than one phase ends its reason
/// with every attempt, ` [attempts: <phase> <outcome>[ at <limit>=<value>]; ...]`, and
/// so does the report's last `UNKNOWN:` line where it repeats the reason.
fn attempts_close(result: &mut VerificationResult) {
    let Verdict::Unknown { reason } = &mut result.verdict else {
        return;
    };
    match (total_budget::stopped_reason(), total_budget::stopped_phase()) {
        (Some(stop), Some(phase)) => {
            let limit = stop_limit();
            match result.attempts.last_mut() {
                Some(last) if last.phase == phase => {
                    last.outcome = AttemptOutcome::Stopped;
                    last.reason = stop;
                    last.limit = limit;
                }
                _ => {
                    let mut entry = RouteAttempt::new(&phase, step_route(&phase), AttemptOutcome::Stopped, stop);
                    entry.limit = limit;
                    entry.by_name = phase == ROUTE_B_PHASE;
                    result.attempts.push(entry);
                }
            }
        }
        _ if result.attempts.len() >= 2 => {
            let summary: Vec<String> = result.attempts.iter().map(RouteAttempt::summary).collect();
            let suffix = format!(" [attempts: {}]", summary.join("; "));
            let line = format!("UNKNOWN: {reason}\n");
            if let Some(pos) = result.report.rfind(&line) {
                result.report.insert_str(pos + line.len() - 1, &suffix);
            }
            reason.push_str(&suffix);
        }
        _ => {}
    }
}

/// What breaks the [VER-003] rules for `attempts` in `result`, if anything: at least one
/// entry, none with an empty reason, exactly one `Decided` exactly when the verdict is
/// `Proven` or `Violated`, on the result's route, and no entry after a `stopped` one.
fn attempts_violation(result: &VerificationResult) -> Option<String> {
    let attempts = &result.attempts;
    if attempts.is_empty() {
        return Some("no attempt".into());
    }
    if attempts.iter().any(|a| a.reason.is_empty()) {
        return Some("an attempt with an empty reason".into());
    }
    let decided: Vec<&RouteAttempt> = attempts.iter().filter(|a| a.outcome == AttemptOutcome::Decided).collect();
    let verdict = matches!(result.verdict, Verdict::Proven { .. } | Verdict::Violated);
    if decided.len() != usize::from(verdict) {
        return Some(format!("{} decided attempt(s) for {:?}", decided.len(), result.verdict));
    }
    if decided.first().is_some_and(|a| a.route != result.route) {
        return Some(format!("decided on {:?}, result on {:?}", decided[0].route, result.route));
    }
    let stopped = attempts.iter().position(|a| a.outcome == AttemptOutcome::Stopped);
    if stopped.is_some_and(|i| i + 1 != attempts.len()) {
        return Some("an attempt after a stopped one".into());
    }
    None
}

/// The timed check of [VER-023]: the **timed** state-class graph of the net the
/// routes verified, decided by the same predicate ([`scg_verifier::decide_over_state_space`],
/// i.e. [`crate::graph_decision::decide_over_classes`]) with the same sinks.
/// Annotates only: the verdict stays `Violated` whatever it finds. Uses no
/// state-space cache, which holds untimed graphs.
///
/// A class of the timed graph has no successor exactly when no transition is
/// enabled in it: whatever its interval — `delayed(5)` is `[5, ∞)` — an enabled
/// transition with the smallest latest firing time can always fire, so the
/// quiescence properties read the same on the timed graph as on the untimed one.
/// With reapable transitions ([TIME-013]) a class also rests when every transition it
/// enables is reapable, as the encoders read it
/// ([`scg_verifier::decide_over_state_space_reaping`]). The graph itself fires every
/// transition on time: it does not hold the runs a late executor takes after a reap,
/// so `SpuriousUnderTiming` means no on-time run reaches a violating rest.
fn timed_counterexample_check(
    result: &mut VerificationResult,
    setup: &TimedCheckSetup<'_>,
) -> CounterexampleTiming {
    let graph =
        StateClassGraph::build_at_rest(setup.net, &setup.initial_marking, setup.max_classes, setup.rest.as_ref());
    let outcome = scg_verifier::decide_over_state_space_reaping(
        &graph,
        &setup.initial_marking,
        &setup.property,
        &setup.sink_places,
        &setup.conditional_sinks,
        &setup.reapable,
    );
    let report = &mut result.report;
    report.push_str("\n=== Timed counterexample check (VER-023) ===\n");
    match outcome {
        // The total budget or a cancellation stopped the build ([VER-013]).
        ScgOutcome::Stopped { .. } => {
            if total_budget::stopped_by() == Some(total_budget::Stop::Cancelled) {
                report.push_str(
                    "  UNDECIDED: verification was cancelled before the timed state-class graph \
                     closed.\n",
                );
            } else {
                report.push_str(&format!(
                    "  UNDECIDED: the total verification budget of {} ms ran out before the timed \
                     state-class graph closed.\n",
                    total_budget::budget_ms().unwrap_or(0)
                ));
            }
            CounterexampleTiming::TimedUndecided
        }
        ScgOutcome::Truncated { .. } => {
            report.push_str(&format!(
                "  UNDECIDED: the timed state-class graph exceeded {} classes \
                 (enumeration_max_classes).\n",
                setup.max_classes
            ));
            CounterexampleTiming::TimedUndecided
        }
        ScgOutcome::Decided {
            verdict: Verdict::Violated,
            trace,
            transitions,
            class_count,
            truncated,
        } => {
            report.push_str(&format!("  Timed state classes: {class_count}\n"));
            if truncated {
                // [VER-023]: a violation in the explored prefix of a truncated
                // timed graph is a run of the timed semantics (priority-blind),
                // not necessarily one the executor takes.
                report.push_str(&format!(
                    "  CONFIRMED: the timed state-class graph, truncated at {} classes \
                     (enumeration_max_classes), reaches a violating class in its explored \
                     prefix.\n",
                    setup.max_classes
                ));
            } else {
                report.push_str(
                    "  CONFIRMED: the timed state-class graph reaches a violating class.\n",
                );
            }
            report.push_str(
                "  The counterexample trace and firing sequence of this result are REPLACED by the \
                 shortest timed-graph path:\n",
            );
            report.push_str(&format!(
                "  Counterexample trace (timed, {} states):\n",
                trace.len()
            ));
            for (i, marking) in trace.iter().enumerate() {
                report.push_str(&format!("    {i}: {}\n", render_marking(marking)));
            }
            if !transitions.is_empty() {
                report.push_str(&format!("  Firing sequence: {}\n", transitions.join(" -> ")));
            }
            // The graph path is an ordered firing sequence: confirmed, as on the
            // enumeration route.
            result.counterexample_trace = trace;
            result.counterexample_transitions = transitions;
            result.counterexample_confirmed = Some(true);
            CounterexampleTiming::TimedConfirmed
        }
        ScgOutcome::Decided { class_count, .. } => {
            report.push_str(&format!("  Timed state classes: {class_count}\n"));
            report.push_str(&format!(
                "  SPURIOUS UNDER TIMING: the timed state-class graph closed with {class_count} \
                 classes and none of them violates the property, so it holds under the net's \
                 timing — a timed claim only.\n"
            ));
            report.push_str(
                "  The verdict stays VIOLATED: the untimed semantics is the contract (VER-004). \
                 The untimed counterexample above is kept.\n",
            );
            report.push_str(TIMED_CHECK_ASSUMPTION);
            CounterexampleTiming::SpuriousUnderTiming
        }
    }
}

/// What a `SpuriousUnderTiming` of [VER-023] assumes. The timed graph fires every
/// transition by its latest bound and each firing takes no time, so its claim covers
/// neither an executor that runs late (and reaps or fires late, [TIME-006],
/// [TIME-013]) nor actions whose duration lets other firings interleave.
const TIMED_CHECK_ASSUMPTION: &str = "  The timed claim assumes an on-time executor with atomic \
firings: no transition is reaped or fires after its latest bound, and an action takes no time. \
A late executor or a long action can still reach the untimed counterexample.\n";

/// `{a:1, b:2}`: the marked places in name order, as TypeScript's
/// `MarkingState.toString` prints a timed-graph trace.
fn render_marking(marking: &MarkingState) -> String {
    let mut entries: Vec<(&str, usize)> = marking.places().filter(|&(_, n)| n > 0).collect();
    entries.sort_unstable();
    let entries: Vec<String> = entries.iter().map(|(p, n)| format!("{p}:{n}")).collect();
    format!("{{{}}}", entries.join(", "))
}

/// What stopped the verification, as a report line names it ([VER-013]).
fn stop_cause() -> &'static str {
    match total_budget::stopped_by() {
        Some(total_budget::Stop::Cancelled) => "cancellation",
        _ => "the total verification budget",
    }
}

/// Statistics of the net as given — the shape of an exit before flattening.
fn net_statistics(net: &PetriNet) -> VerificationStatistics {
    VerificationStatistics {
        places: net.places().len(),
        transitions: net.transitions().len(),
        invariants_found: 0,
        structural_result: "n/a (total verification budget exhausted)".into(),
    }
}

/// The `Unknown` a step returns when the total budget ([VER-013]) has run out
/// before it could start. The reason names the step that found it spent.
fn budget_exhausted_result(
    report: &mut String,
    start: Instant,
    route: VerificationRoute,
    statistics: VerificationStatistics,
) -> VerificationResult {
    let reason = total_budget::stopped_reason()
        .unwrap_or_else(|| "total verification budget exhausted".to_string());
    report.push_str(&format!("\n=== RESULT ===\n\nUNKNOWN: {reason}\n"));
    let elapsed_ms = start.elapsed().as_millis() as u64;
    report.push_str(&format!("\nElapsed: {elapsed_ms}ms\n"));
    build_result(
        Verdict::Unknown { reason },
        route,
        std::mem::take(report),
        elapsed_ms,
        statistics,
        Diagnostics::none(),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::environment::arrivals_between;
    use crate::marking_state::MarkingStateBuilder;
    use libpetri_core::action::fork;
    use libpetri_core::input::{all, exactly, one};
    use libpetri_core::output::{and, out_place};
    use libpetri_core::place::Place;
    use libpetri_core::transition::Transition;

    /// CORE-043: verification rejects the same nets compilation rejects.
    #[test]
    #[should_panic(expected = "Transition 't1' declares an output spec but carries passthrough()")]
    fn for_net_rejects_output_declaring_passthrough() {
        let p1 = Place::<i32>::new("p1");
        let p2 = Place::<i32>::new("p2");
        let t = Transition::builder("t1")
            .input(one(&p1))
            .output(out_place(&p2))
            .build();
        let net = PetriNet::builder("test").transition(t).build();

        SmtVerifier::for_net(&net);
    }

    /// [CORE-043]: a verification entry point fails exactly when compiling the submitted
    /// net does. Under conflict priority ([NU-052]) the split forces every pruner, a sink
    /// on the default passthrough included, and gives its start half an output place; the
    /// derived net must not then be refused for an output spec the sink never declared.
    /// `grab` (priority 10) is a sink pruning `take` on `X`; `fork`/`join` make the net a
    /// ν-net, so Route B reads the priority.
    #[test]
    fn core043_conflict_split_of_a_passthrough_sink_is_not_refused() {
        use libpetri_core::match_spec::MatchSpec;
        use libpetri_core::name::NameId;
        let (source, x, taken) = (Place::<()>::new("source"), Place::<()>::new("X"), Place::<()>::new("taken"));
        let (a, b, merged) = (Place::<String>::new("A"), Place::<String>::new("B"), Place::<String>::new("merged"));
        let fork_t = Transition::builder("fork")
            .input(one(&source))
            .output(and(vec![out_place(&a), out_place(&b)]))
            .action(fork())
            .build();
        let join = Transition::builder("join")
            .input(one(&a))
            .input(one(&b))
            .match_spec(
                MatchSpec::builder()
                    .key(&a, |s: &String| NameId::new(s.clone()))
                    .key(&b, |s: &String| NameId::new(s.clone()))
                    .build(),
            )
            .output(out_place(&merged))
            .action(fork())
            .build();
        let grab = Transition::builder("grab").input(one(&x)).priority(10).build();
        let take = Transition::builder("take").input(one(&x)).output(out_place(&taken)).action(fork()).build();
        let net = PetriNet::builder("core043_conflict_sink").transitions([fork_t, join, grab, take]).build();
        let result = SmtVerifier::for_net(&net)
            .mint_transition("fork")
            .initial_marking(MarkingStateBuilder::new().tokens("source", 1).tokens("X", 1).build())
            .property(SmtProperty::DeadlockFree)
            .sink_places(vec!["merged".into(), "taken".into()])
            .priority_semantics(PrioritySemantics::Conflict)
            .verify();
        assert_eq!(result.route, VerificationRoute::NuScg, "{}", result.report);
        assert!(result.report.contains("grab"), "the split names the pruner\n{}", result.report);
    }

    // === Commoner's theorem governs ORDINARY nets only ([VER-001]) ===

    /// Every net below is genuinely DEAD at its initial marking — both executors
    /// confirm it — and the structural shortcut used to answer `Proven` for each,
    /// because the siphon/trap fixpoints read the pre/post vectors alone and so
    /// answer about a strictly more permissive net.
    mod commoner_shortcut {
        use super::*;
        use libpetri_core::arc::{inhibitor, read};

        fn deadlock_free(net: &PetriNet, m0: MarkingState) -> VerificationResult {
            // Explicit [VER-017] opt-out: the enumeration route would decide these
            // nets exactly, and the subject here is the structural shortcut above it.
            SmtVerifier::for_net(net)
                .enumeration_max_classes(0)
                .initial_marking(m0)
                .property(SmtProperty::DeadlockFree)
                .timeout(30_000)
                .verify()
        }

        // These three need NO solver, unlike most tests here, and are deliberately
        // ungated because of what they are. Their assertion is that the structural
        // shortcut did not fire, and that gate returns before z3 is ever consulted:
        // without a solver the verdict is `Unknown`, which satisfies the assertion
        // just as `Violated` does. Skipping them without z3 would leave the
        // witnesses for the one SOUNDNESS defect in this set inert on exactly the
        // machine where a reintroduction would go unnoticed.
        fn proven_structurally(result: &VerificationResult) -> bool {
            matches!(&result.verdict, Verdict::Proven { method, .. } if method == "structural")
                && result.route == VerificationRoute::Structural
        }

        /// `t1: one(a) read(g) -> g` and `t2: one(g) -> a` from `{a:1}`. t1 needs a
        /// token in `g` to fire and only t2 can put one there, but t2 needs `g` too:
        /// nothing is enabled. The fixpoints never see the read arc.
        #[test]
        fn a_read_arc_is_not_governed() {
            let a = Place::<i32>::new("a");
            let g = Place::<i32>::new("g");
            let t1 = Transition::builder("t1")
                .input(one(&a))
                .read(read(&g))
                .output(out_place(&g))
                .action(fork())
                .build();
            let t2 = Transition::builder("t2")
                .input(one(&g))
                .output(out_place(&a))
                .action(fork())
                .build();
            let net = PetriNet::builder("read-gate").transition(t1).transition(t2).build();
            let r = deadlock_free(&net, MarkingStateBuilder::new().tokens("a", 1).build());
            assert!(
                !proven_structurally(&r),
                "a dead net was proven deadlock-free structurally:\n{}",
                r.report
            );
        }

        /// `t: exactly(2, a) -> a` from `{a:1}`. One token satisfies `m >= 1` but not
        /// the weight-2 demand, so the net is dead; the fixpoints read the support of
        /// the pre-vector, not its weights.
        #[test]
        fn an_arc_weight_above_one_is_not_governed() {
            let a = Place::<i32>::new("a");
            let t = Transition::builder("t")
                .input(exactly(2, &a))
                .output(out_place(&a))
                .action(fork())
                .build();
            let net = PetriNet::builder("weighted").transition(t).build();
            let r = deadlock_free(&net, MarkingStateBuilder::new().tokens("a", 1).build());
            assert!(!proven_structurally(&r), "{}", r.report);
        }

        /// `t: one(a) inhibitor(b) -> a` from `{a:1, b:1}`. The marked inhibitor place
        /// blocks the only transition; the fixpoints do not read `inhibitor_places`.
        #[test]
        fn an_inhibitor_arc_is_not_governed() {
            let a = Place::<i32>::new("a");
            let b = Place::<i32>::new("b");
            let t = Transition::builder("t")
                .input(one(&a))
                .inhibitor(inhibitor(&b))
                .output(out_place(&a))
                .action(fork())
                .build();
            let net = PetriNet::builder("inhibited").transition(t).build();
            let r = deadlock_free(
                &net,
                MarkingStateBuilder::new().tokens("a", 1).tokens("b", 1).build(),
            );
            assert!(!proven_structurally(&r), "{}", r.report);
        }

        /// The shortcut still fires where the theorem does hold: a token circulating
        /// a ring, every siphon holding a marked trap, nothing outside what the
        /// fixpoints model. Without this the guard could pass by refusing everything.
        #[test]
        fn an_ordinary_net_still_takes_the_shortcut() {
            let a = Place::<i32>::new("a");
            let b = Place::<i32>::new("b");
            let t1 = Transition::builder("t1")
                .input(one(&a))
                .output(out_place(&b))
                .action(fork())
                .build();
            let t2 = Transition::builder("t2")
                .input(one(&b))
                .output(out_place(&a))
                .action(fork())
                .build();
            let net = PetriNet::builder("ring").transition(t1).transition(t2).build();
            let r = deadlock_free(&net, MarkingStateBuilder::new().tokens("a", 1).build());
            assert!(proven_structurally(&r), "{}", r.report);
        }

        /// `t1: a + c -> b + c`, `t2: b -> a` from `{c:1}`: dead at M0 with a token
        /// stranded in `c` ([VER-020]). The minimal siphon {a,b} is empty; a search
        /// that pads each siphon with every input of a producer only finds {a,b,c},
        /// whose trap is marked through `c`, and used to answer `Proven`.
        #[test]
        fn a_padded_siphon_search_is_not_a_proof() {
            let a = Place::<i32>::new("a");
            let b = Place::<i32>::new("b");
            let c = Place::<i32>::new("c");
            let t1 = Transition::builder("t1")
                .input(one(&a))
                .input(one(&c))
                .output(and(vec![out_place(&b), out_place(&c)]))
                .action(fork())
                .build();
            let t2 = Transition::builder("t2")
                .input(one(&b))
                .output(out_place(&a))
                .action(fork())
                .build();
            let net = PetriNet::builder("stranded").transition(t1).transition(t2).build();
            let r = deadlock_free(&net, MarkingStateBuilder::new().tokens("c", 1).build());
            assert!(!proven_structurally(&r), "{}", r.report);
            if z3_available() {
                assert!(r.is_violated(), "{}", r.report);
            }
        }

        /// The trap must be marked under the INITIAL marking: the ring `a <-> b`
        /// from the empty marking has a trap and nothing to keep it alive. (The
        /// verdict itself is `Proven`, a drained net being deadlock-free, but not
        /// by Commoner's theorem.)
        #[test]
        fn an_unmarked_trap_is_not_a_proof() {
            let a = Place::<i32>::new("a");
            let b = Place::<i32>::new("b");
            let t1 = Transition::builder("t1")
                .input(one(&a))
                .output(out_place(&b))
                .action(fork())
                .build();
            let t2 = Transition::builder("t2")
                .input(one(&b))
                .output(out_place(&a))
                .action(fork())
                .build();
            let net = PetriNet::builder("empty-ring").transition(t1).transition(t2).build();
            let r = deadlock_free(&net, MarkingStateBuilder::new().build());
            assert!(!proven_structurally(&r), "{}", r.report);
        }

        /// The predicate itself, on the flat net, so the reason a net is refused is
        /// pinned rather than inferred from a verdict.
        #[test]
        fn the_predicate_names_each_feature() {
            let a = Place::<i32>::new("a");
            let b = Place::<i32>::new("b");
            let ordinary = Transition::builder("ordinary")
                .input(one(&a))
                .output(out_place(&b))
                .action(fork())
                .build();
            let plain = PetriNet::builder("plain").transition(ordinary).build();
            assert!(commoner_applies(&net_flattener::flatten(&plain)));

            let with_reset = PetriNet::builder("reset")
                .transition(
                    Transition::builder("t")
                        .input(one(&a))
                        .reset(libpetri_core::arc::reset(&b))
                        .output(out_place(&b))
                        .action(fork())
                        .build(),
                )
                .build();
            assert!(!commoner_applies(&net_flattener::flatten(&with_reset)));

            let with_all = PetriNet::builder("consume-all")
                .transition(
                    Transition::builder("t")
                        .input(all(&a))
                        .output(out_place(&b))
                        .action(fork())
                        .build(),
                )
                .build();
            assert!(!commoner_applies(&net_flattener::flatten(&with_all)));
        }
    }

    /// [VER-006]/[VER-002]: a property naming a place the NET does not declare is
    /// refused before ANY route runs. The enumeration route ([VER-017]) is the
    /// witness: it returns before the flat encoder's own refusal, and it answers
    /// such a property vacuously — no reachable class marks a place the net has not
    /// got — so a typo used to certify `Proven` there.
    #[test]
    fn an_absent_property_place_is_refused_before_every_route() {
        let p1 = Place::<i32>::new("p1");
        let p2 = Place::<i32>::new("p2");
        let net = PetriNet::builder("tiny")
            .transition(
                Transition::builder("t1")
                    .input(one(&p1))
                    .output(out_place(&p2))
                    .action(fork())
                    .build(),
            )
            .build();
        let m0 = MarkingStateBuilder::new().tokens("p1", 1).build();
        // The enumeration route is ON (the default), so this is the route that would
        // have answered — and it needs no solver, hence no z3 gate on this test.
        let result = SmtVerifier::for_net(&net)
            .initial_marking(m0.clone())
            .property(SmtProperty::unreachable(vec!["Ghost".into()]))
            .verify();
        match &result.verdict {
            Verdict::Unknown { reason } => assert_eq!(
                reason,
                "property names a place that does not resolve in the net ('Ghost'); refusing to \
                 certify (the encoding would be vacuously proven)"
            ),
            other => panic!("expected the refusal, got {other:?}\n{}", result.report),
        }
        assert_eq!(result.route, VerificationRoute::Unavailable);
        // The same refusal on the linear-bound route, which also returns early.
        let bound = SmtVerifier::for_net(&net)
            .initial_marking(m0)
            .property(SmtProperty::place_bound("Ghost", 0))
            .verify();
        assert!(matches!(bound.verdict, Verdict::Unknown { .. }), "{}", bound.report);
        // And a property naming only declared places still runs.
        let ok = SmtVerifier::for_net(&net)
            .initial_marking(MarkingStateBuilder::new().tokens("p1", 1).build())
            .property(SmtProperty::place_bound("p2", 1))
            .verify();
        assert!(!matches!(ok.verdict, Verdict::Unknown { .. }), "{}", ok.report);
    }

    #[test]
    fn unresolved_property_place_refuses_to_certify() {
        if !z3_available() {
            eprintln!("skipping unresolved_property_place_refuses_to_certify: no z3");
            return;
        }
        // A property over a place the net never declares would encode to `false`,
        // which proves anything. The flat path refuses, as the coloured path does,
        // with the same reason in every implementation.
        let p1 = Place::<i32>::new("p1");
        let p2 = Place::<i32>::new("p2");
        let t = Transition::builder("t1")
            .input(one(&p1))
            .output(out_place(&p2))
            .action(fork())
            .build();
        let net = PetriNet::builder("tiny").transition(t).build();
        // Explicit [VER-017] opt-out: this test exercises the SMT pipeline, which the
        // enumeration route would otherwise short-circuit before a solver ran.
        let result = SmtVerifier::for_net(&net)
            .enumeration_max_classes(0)
            .initial_marking(MarkingStateBuilder::new().tokens("p1", 1).build())
            .property(SmtProperty::unreachable(vec!["Ghost".into()]))
            .verify();
        match &result.verdict {
            Verdict::Unknown { reason } => assert_eq!(
                reason,
                "property names a place that does not resolve in the net ('Ghost'); refusing to \
                 certify (the encoding would be vacuously proven)"
            ),
            other => panic!("expected the refusal, got {other:?}\n{}", result.report),
        }
        assert!(result.counterexample_confirmed.is_none());
    }

    /// `t: c -> d`, sink `d`, and a token on `a`, which no arc names and the net does
    /// not declare ([CORE-072]: inert). `a` strands the quiescent initial marking.
    fn stray_token_net() -> (PetriNet, MarkingState) {
        let c = Place::<i32>::new("c");
        let d = Place::<i32>::new("d");
        let t = Transition::builder("t").input(one(&c)).output(out_place(&d)).action(fork()).build();
        let net = PetriNet::builder("stray").transition(t).build();
        (net, MarkingStateBuilder::new().tokens("a", 1).build())
    }

    #[test]
    fn an_undeclared_marked_place_is_an_inert_place_and_its_own_p_invariant() {
        let (net, m0) = stray_token_net();
        assert!(inert_places_net(&net, &MarkingStateBuilder::new().tokens("c", 1).build()).is_none());
        let inert = inert_places_net(&net, &m0).expect("`a` is undeclared and marked");
        let names: Vec<&str> = inert.places().iter().map(|p| p.name()).collect();
        assert_eq!(names, ["c", "d", "a"]);
        let flat = net_flattener::flatten(&inert);
        let ia = flat.place_index["a"];
        assert!(flat.transitions.iter().all(|t| t.pre[ia] == 0 && t.post[ia] == 0));
        let matrix = IncidenceMatrix::from_flat_net(&flat, &[]);
        let invariants = p_invariant::compute_p_invariants(&matrix, &m0, &flat.places);
        assert!(
            invariants.iter().any(|inv| inv.support == [ia] && inv.constant == 1),
            "{invariants:?}"
        );
    }

    /// [VER-013]: the inert place joins the net, so the flattener indexes it by name
    /// with the declared ones (`a < c < d`) — the order TS and Java emit.
    #[test]
    fn an_inert_place_is_indexed_in_name_order_in_the_scripts() {
        let (net, m0) = stray_token_net();
        let scripts = SmtVerifier::for_net(&net)
            .initial_marking(m0)
            .property(SmtProperty::deadlock_free())
            .sink_places(["d".to_string()])
            .encode_scripts();
        if let Ok(path) = std::env::var("LIBPETRI_STRAY_HORN_OUT") {
            std::fs::write(path, &scripts.horn).unwrap();
        }
        // m0 = a, m1 = c, m2 = d; `a` is its own P-invariant, `a = 1`.
        assert!(scripts.horn.contains("(assert (Reachable 1 0 0))"), "{}", scripts.horn);
        assert!(scripts.horn.contains("(= (* 1 m0p) 1)"), "{}", scripts.horn);
    }

    #[test]
    fn route_b_sees_an_inert_marked_place() {
        if !z3_available() {
            eprintln!("skipping route_b_sees_an_inert_marked_place: no z3");
            return;
        }
        let net = nu_scatter_gather_net();
        let run = |m0: MarkingState| {
            SmtVerifier::for_net(&net)
                .mint_transition("fork")
                .initial_marking(m0)
                .property(SmtProperty::DeadlockFree)
                .sink_places(["merged".to_string(), "budget".to_string()])
                .verify()
        };
        let clean = run(nu_initial_marking(1));
        assert!(matches!(clean.verdict, Verdict::Proven { .. }), "{}", clean.report);
        assert_eq!(clean.route, VerificationRoute::NuScg, "{}", clean.report);
        let dirty = run(MarkingStateBuilder::new()
            .tokens("source", 3)
            .tokens("budget", 1)
            .tokens("a", 1)
            .build());
        assert!(matches!(dirty.verdict, Verdict::Violated), "{}", dirty.report);
        assert_eq!(dirty.route, VerificationRoute::NuScg, "{}", dirty.report);
    }

    #[test]
    fn an_undeclared_marked_place_is_inert_on_every_route() {
        if !z3_available() {
            eprintln!("skipping an_undeclared_marked_place_is_inert_on_every_route: no z3");
            return;
        }
        let (net, m0) = stray_token_net();
        // Budget 0 skips the enumeration, budget 1 truncates it, the default decides it:
        // one verdict whichever route answers.
        for budget in [0, 1, 50_000] {
            let deadlock = SmtVerifier::for_net(&net)
                .initial_marking(m0.clone())
                .property(SmtProperty::deadlock_free())
                .sink_places(["d".to_string()])
                .enumeration_max_classes(budget)
                .verify();
            assert!(
                matches!(deadlock.verdict, Verdict::Violated),
                "budget {budget}: {:?}\n{}",
                deadlock.verdict,
                deadlock.report
            );
            // [VER-003] AC5: a place the marking marks may be named.
            let bound = SmtVerifier::for_net(&net)
                .initial_marking(m0.clone())
                .property(SmtProperty::place_bound("a", 0))
                .enumeration_max_classes(budget)
                .verify();
            assert!(
                matches!(bound.verdict, Verdict::Violated),
                "budget {budget}: {:?}\n{}",
                bound.verdict,
                bound.report
            );
        }
        // Without the stray token the same net is unchanged: it cannot deadlock off-sink.
        for budget in [0, 50_000] {
            let clean = SmtVerifier::for_net(&net)
                .initial_marking(MarkingStateBuilder::new().tokens("c", 1).build())
                .property(SmtProperty::deadlock_free())
                .sink_places(["d".to_string()])
                .enumeration_max_classes(budget)
                .verify();
            assert!(
                matches!(clean.verdict, Verdict::Proven { .. }),
                "budget {budget}: {:?}\n{}",
                clean.verdict,
                clean.report
            );
        }
    }

    /// `t: exactly(2, a) -> xor(c, timeout(50, forward_input(a, b)))`: the timeout forwards
    /// both consumed tokens into `b` ([IO-014]).
    fn forward_two_net(input: libpetri_core::input::In) -> PetriNet {
        use libpetri_core::output::{forward_input, timeout, xor};
        let a = Place::<i32>::new("a");
        let b = Place::<i32>::new("b");
        let c = Place::<i32>::new("c");
        let t = Transition::builder("t")
            .input(input)
            .output(xor(vec![out_place(&c), timeout(50, forward_input(&a, &b))]))
            .action(fork())
            .build();
        PetriNet::builder("forward").transition(t).build()
    }

    /// The executor ends this net at `b = 2`; every route proved `placeBound(b, 1)`
    /// while the analyses deposited one token per forward. Each route now finds the
    /// timeout outcome and a replayable trace to it: the linear bound (budget 0), the
    /// VER-018 / VER-019 phases, the CHC fixpoint query and the enumeration ([VER-017]).
    #[test]
    fn a_forward_of_two_consumed_tokens_violates_a_bound_of_one_on_every_route() {
        if !z3_available() {
            eprintln!("skipping a_forward_of_two_consumed_tokens_violates_a_bound_of_one_on_every_route: no z3");
            return;
        }
        let net = forward_two_net(exactly(2, &Place::<i32>::new("a")));
        // (enumeration budget, linear bound, VER-018 phase and VER-019 bound, route): the
        // last SMT arm leaves the CHC fixpoint query alone to decide.
        for (budget, linear_bound, phases, route) in [
            (0, true, true, VerificationRoute::Smt),
            (0, false, true, VerificationRoute::Smt),
            (0, false, false, VerificationRoute::Smt),
            (50_000, true, true, VerificationRoute::Enumeration),
        ] {
            let result = SmtVerifier::for_net(&net)
                .initial_marking(MarkingStateBuilder::new().tokens("a", 2).build())
                .property(SmtProperty::place_bound("b", 1))
                .enumeration_max_classes(budget)
                .linear_bound(linear_bound)
                .state_equation_phase(phases)
                .firing_bound(phases)
                // With the phases off the fixpoint query is the route under test.
                .witness_depth(if phases { 8 } else { 0 })
                .verify();
            let tag = format!("budget {budget}, linear bound {linear_bound}, phases {phases}");
            assert!(matches!(result.verdict, Verdict::Violated), "{tag}: {:?}\n{}", result.verdict, result.report);
            assert_eq!(result.route, route, "{tag}\n{}", result.report);
            assert_eq!(result.counterexample_transitions.len(), 1, "{tag}\n{}", result.report);
            let last = result.counterexample_trace.last().expect("a trace");
            assert_eq!((last.count("a"), last.count("b")), (0, 2), "{tag}\n{}", result.report);
        }
    }

    /// The deposit of a drained batch is marking-dependent: no flat encoding can hold it,
    /// so the linear routes refuse the net ([VER-003] AC5), while the enumeration
    /// ([VER-017]) counts the drained batch exactly as the executor does ([IO-014]) and
    /// decides it: `b` reaches 2 (the timeout forwards both drained tokens), never 3.
    #[test]
    fn a_forward_of_a_drained_input_is_decided_by_the_graph_and_refused_by_the_linear_routes() {
        for input in [all(&Place::<i32>::new("a")), libpetri_core::input::at_least(1, &Place::<i32>::new("a"))] {
            let net = forward_two_net(input);
            let verify = |bound: usize, budget: usize| {
                SmtVerifier::for_net(&net)
                    .initial_marking(MarkingStateBuilder::new().tokens("a", 2).build())
                    .property(SmtProperty::place_bound("b", bound))
                    .enumeration_max_classes(budget)
                    .verify()
            };
            // Enumeration off: only the linear routes are left, and each refuses.
            let refused = verify(1, 0);
            match &refused.verdict {
                Verdict::Unknown { reason } => assert!(
                    reason.contains("forwards its All/AtLeast input 'a' to 'b'")
                        && reason.contains("refusing to certify on the linear routes"),
                    "{reason}"
                ),
                other => panic!("expected the refusal, got {other:?}\n{}", refused.report),
            }
            assert_eq!(refused.route, VerificationRoute::Unavailable);

            // The enumeration decides both directions.
            let violated = verify(1, 50_000);
            assert!(matches!(violated.verdict, Verdict::Violated), "{:?}\n{}", violated.verdict, violated.report);
            assert_eq!(violated.route, VerificationRoute::Enumeration);
            assert_eq!(violated.counterexample_transitions, vec!["t".to_string()]);
            let last = violated.counterexample_trace.last().expect("a trace");
            assert_eq!((last.count("a"), last.count("b")), (0, 2), "{}", violated.report);

            let proven = verify(2, 50_000);
            assert!(proven.verdict.is_proven(), "{:?}\n{}", proven.verdict, proven.report);
            assert_eq!(proven.route, VerificationRoute::Enumeration);
        }
    }

    /// The fixpoint query reports a violation of the initial marking itself as the
    /// empty firing sequence: one marking (M0), no transition — with the replay on
    /// or off. It used to report `Violated` with no trace at all.
    #[test]
    fn an_initial_violation_on_the_fixpoint_query_is_the_empty_trace() {
        if !z3_available() {
            eprintln!("skipping an_initial_violation_on_the_fixpoint_query_is_the_empty_trace: no z3");
            return;
        }
        let (p, q) = (Place::<i32>::new("p"), Place::<i32>::new("q"));
        let t = Transition::builder("t").input(one(&p)).output(out_place(&q)).action(fork()).build();
        let net = PetriNet::builder("initial").transition(t).build();
        for (property, sinks) in [
            (SmtProperty::place_bound("p", 0), vec![]),
            (SmtProperty::mutual_exclusion(vec!["p".into(), "r".into()]), vec![]),
            (SmtProperty::deadlock_free(), vec!["q".to_string()]),
        ] {
            for replay in [true, false] {
                let marking = MarkingStateBuilder::new().tokens("p", 1).tokens("r", 1).build();
                // Deadlock-freedom: q holds a token, but so does the inert r, and p can fire;
                // start at a quiescent stranding marking instead.
                let marking = if matches!(property, SmtProperty::DeadlockFree) {
                    MarkingStateBuilder::new().tokens("r", 1).build()
                } else {
                    marking
                };
                let result = SmtVerifier::for_net(&net)
                    .initial_marking(marking)
                    .property(property.clone())
                    .sink_places(sinks.clone())
                    .enumeration_max_classes(0)
                    .linear_bound(false)
                    .state_equation_phase(false)
                    .firing_bound(false)
                    .witness_depth(0)
                    .counterexample_replay(replay)
                    .verify();
                let tag = format!("{} (replay {replay})", property.description());
                assert!(matches!(result.verdict, Verdict::Violated), "{tag}: {:?}\n{}", result.verdict, result.report);
                assert_eq!(result.route, VerificationRoute::Smt, "{tag}");
                assert_eq!(result.counterexample_trace.len(), 1, "{tag}\n{}", result.report);
                assert!(result.counterexample_transitions.is_empty(), "{tag}");
                assert_eq!(result.counterexample_confirmed, Some(true), "{tag}");
                assert!(result.report.contains("the initial marking violates the property"), "{tag}");
            }
        }
    }

    /// The four route setups of the conformance suite: (enumeration budget, linear
    /// bound, VER-018 / VER-019 phases). The last is the fixpoint query alone, so a test
    /// turns the witness phase of VER-025 off with the phases.
    const ROUTE_SETUPS: [(usize, bool, bool); 4] =
        [(50_000, true, true), (0, true, true), (0, false, true), (0, false, false)];

    /// [VER-002]: a mutual exclusion over three places is pairwise — violated as soon
    /// as any two are marked — on every route. The SMT encoder used to read the list
    /// as "all marked" and proved this net, where `c` is never marked; the enumeration
    /// read it as "two marked" and found the violation.
    #[test]
    fn a_three_place_mutual_exclusion_is_pairwise_on_every_route() {
        if !z3_available() {
            eprintln!("skipping a_three_place_mutual_exclusion_is_pairwise_on_every_route: no z3");
            return;
        }
        let (s, a, b, c) =
            (Place::<i32>::new("s"), Place::<i32>::new("a"), Place::<i32>::new("b"), Place::<i32>::new("c"));
        let names = |ps: &[&str]| ps.iter().map(|p| p.to_string()).collect::<Vec<_>>();
        // `s -> a + b`: a and b marked together, c never.
        let fork_net = PetriNet::builder("fork")
            .transition(
                Transition::builder("t")
                    .input(one(&s))
                    .output(and(vec![out_place(&a), out_place(&b)]))
                    .action(fork())
                    .build(),
            )
            .place((&c).into())
            .build();
        // `s -> a -> b -> c`: one token, one place at a time.
        let chain = PetriNet::builder("chain")
            .transition(Transition::builder("t1").input(one(&s)).output(out_place(&a)).action(fork()).build())
            .transition(Transition::builder("t2").input(one(&a)).output(out_place(&b)).action(fork()).build())
            .transition(Transition::builder("t3").input(one(&b)).output(out_place(&c)).action(fork()).build())
            .build();
        let m0 = || MarkingStateBuilder::new().tokens("s", 1).build();
        for (budget, linear_bound, phases) in ROUTE_SETUPS {
            let verify = |net: &PetriNet, places: &[&str], marking: MarkingState| {
                SmtVerifier::for_net(net)
                    .initial_marking(marking)
                    .property(SmtProperty::mutual_exclusion(names(places)))
                    .enumeration_max_classes(budget)
                    .linear_bound(linear_bound)
                    .state_equation_phase(phases)
                    .firing_bound(phases)
                    // With the phases off the fixpoint query is the route under test.
                    .witness_depth(if phases { 8 } else { 0 })
                    .verify()
            };
            let tag = format!("budget {budget}, linear bound {linear_bound}, phases {phases}");

            let violated = verify(&fork_net, &["c", "a", "b"], m0());
            assert!(matches!(violated.verdict, Verdict::Violated), "{tag}: {:?}\n{}", violated.verdict, violated.report);
            assert_eq!(violated.counterexample_transitions, vec!["t".to_string()], "{tag}");

            let proven = verify(&chain, &["a", "b", "c"], m0());
            assert!(proven.verdict.is_proven(), "{tag}: {:?}\n{}", proven.verdict, proven.report);

            // A place listed twice pairs with itself: any token there violates, as
            // `MutualExclusion(p, p)` does in every implementation.
            let twice = verify(&chain, &["c", "c"], m0());
            assert!(matches!(twice.verdict, Verdict::Violated), "{tag}: {:?}\n{}", twice.verdict, twice.report);
            // One entry has no pair: never violated.
            let single = verify(&chain, &["c"], m0());
            assert!(single.verdict.is_proven(), "{tag}: {:?}\n{}", single.verdict, single.report);
        }
    }

    #[test]
    fn a_terminal_excuses_an_inert_marked_place() {
        if !z3_available() {
            eprintln!("skipping a_terminal_excuses_an_inert_marked_place: no z3");
            return;
        }
        // [EXEC-042]: a marked terminal excuses every place, the inert `a` included.
        let c = Place::<i32>::new("c");
        let d = Place::<i32>::new("d");
        let t = Transition::builder("t").input(one(&c)).output(out_place(&d)).action(fork()).build();
        let net = PetriNet::builder("stray").transition(t).terminal(&d).build();
        for budget in [0, 50_000] {
            let result = SmtVerifier::for_net(&net)
                .initial_marking(MarkingStateBuilder::new().tokens("c", 1).tokens("a", 1).build())
                .property(SmtProperty::deadlock_free())
                .enumeration_max_classes(budget)
                .verify();
            assert!(
                matches!(result.verdict, Verdict::Proven { .. }),
                "budget {budget}: {:?}\n{}",
                result.verdict,
                result.report
            );
        }
    }

    #[test]
    fn verifier_builder_creates_defaults() {
        let p1 = Place::<i32>::new("p1");
        let p2 = Place::<i32>::new("p2");
        let t = Transition::builder("t1")
            .input(one(&p1))
            .output(out_place(&p2))
            .action(fork())
            .build();
        let net = PetriNet::builder("test").transition(t).build();

        let verifier = SmtVerifier::for_net(&net)
            .initial_marking(MarkingStateBuilder::new().tokens("p1", 1).build())
            .property(SmtProperty::DeadlockFree)
            .timeout(5000);

        assert_eq!(verifier.timeout_ms, 5000);
        // [VER-007] AC2: the semiflow union is opt-in.
        assert_eq!(verifier.semiflow_invariants, SemiflowMode::Off);
        // [VER-017] runs before the pipeline by default.
        assert_eq!(verifier.enumeration_max_classes, 50_000);
        // [VER-016] is opt-in; [VER-015] is on by default.
        assert!(!verifier.state_equation);
        assert!(verifier.linear_bound);
        assert!(verifier.conditional_sinks.is_empty());
    }

    /// [VER-007] test derivation: a budgeted work loop with one reset arc on a side
    /// place. `Open: one(budget), reset(stamp) -> and(work, stamp)`,
    /// `Step: one(work) -> done`, `Close: one(done) -> and(budget, sink)`. The
    /// semiflow enumeration finds `budget + work + done = 1` with zero weight on
    /// the reset place; the null-space basis may fold `stamp` into it and lose it
    /// to the H1 guard.
    fn semiflow_loop() -> PetriNet {
        use libpetri_core::arc::reset;
        use libpetri_core::output::and;
        let budget = Place::<i32>::new("budget");
        let work = Place::<i32>::new("work");
        let done = Place::<i32>::new("done");
        let stamp = Place::<i32>::new("stamp");
        let sink = Place::<i32>::new("sink");
        let open = Transition::builder("Open")
            .input(one(&budget))
            .reset(reset(&stamp))
            .output(and(vec![out_place(&work), out_place(&stamp)]))
            .action(fork())
            .build();
        let step = Transition::builder("Step")
            .input(one(&work))
            .output(out_place(&done))
            .action(fork())
            .build();
        let close = Transition::builder("Close")
            .input(one(&done))
            .output(and(vec![out_place(&budget), out_place(&sink)]))
            .action(fork())
            .build();
        PetriNet::builder("loop").transitions([open, step, close]).build()
    }

    /// The scatter-gather ν-net (which puts the verifier on the name-coloured
    /// encoder) alongside the reset-bearing loop above (which is what makes the
    /// null-space basis deficient). The two halves share no places; the loop is
    /// there purely so the semiflow enumeration has a law to contribute.
    ///
    /// The reset arc has to sit on the uncoloured half: the coloured encoder rejects
    /// any transition whose reset or consume-all set touches a coloured place, and
    /// `build_plan` then returns `None` and the verifier falls back silently to the
    /// flat encoding — which would make the test pass for the wrong reason. That is
    /// what the `coloured` assertions guard.
    fn coloured_loop() -> PetriNet {
        use libpetri_core::arc::reset;
        use libpetri_core::match_spec::MatchSpec;
        use libpetri_core::name::NameId;
        use libpetri_core::output::and;

        let source = Place::<()>::new("source");
        let nu_budget = Place::<()>::new("budget");
        let pending = Place::<()>::new("pending");
        let a = Place::<String>::new("branchA");
        let b = Place::<String>::new("branchB");
        let merged = Place::<String>::new("merged");

        let t_fork = Transition::builder("fork")
            .input(one(&source))
            .input(one(&nu_budget))
            .output(and(vec![out_place(&a), out_place(&b), out_place(&pending)]))
            .action(fork())
            .build();
        let join = Transition::builder("join")
            .input(one(&a))
            .input(one(&b))
            .input(one(&pending))
            .match_spec(
                MatchSpec::builder()
                    .key(&a, |s: &String| NameId::new(s.clone()))
                    .key(&b, |s: &String| NameId::new(s.clone()))
                    .build(),
            )
            .output(and(vec![out_place(&merged), out_place(&nu_budget)]))
            .action(fork())
            .build();

        let budget = Place::<i32>::new("loopBudget");
        let work = Place::<i32>::new("work");
        let done = Place::<i32>::new("done");
        let stamp = Place::<i32>::new("stamp");
        let sink = Place::<i32>::new("sink");
        let open = Transition::builder("Open")
            .input(one(&budget))
            .reset(reset(&stamp))
            .output(and(vec![out_place(&work), out_place(&stamp)]))
            .action(fork())
            .build();
        let step = Transition::builder("Step")
            .input(one(&work))
            .output(out_place(&done))
            .action(fork())
            .build();
        let close = Transition::builder("Close")
            .input(one(&done))
            .output(and(vec![out_place(&budget), out_place(&sink)]))
            .action(fork())
            .build();

        PetriNet::builder("coloured_loop")
            .transitions([t_fork, join, open, step, close])
            .build()
    }

    fn coloured_scripts(net: &PetriNet, semiflows: impl Into<SemiflowMode>) -> EncodedScripts {
        SmtVerifier::for_net(net)
            .initial_marking(
                MarkingStateBuilder::new()
                    .tokens("source", 3)
                    .tokens("budget", 2)
                    .tokens("loopBudget", 1)
                    .build(),
            )
            .property(SmtProperty::branch_place_bound("pending", 2))
            .budget_places(["budget".to_string()])
            .semiflow_invariants(semiflows)
            .encode_scripts()
    }

    /// [VER-007]: the strengthened list reaches the *name-coloured* encoder, not only
    /// the flat one. Solver-free — `encode_scripts` returns the script a verification
    /// would send, so this needs no z3.
    ///
    /// This is the case that catches the coloured encoder being handed the semiflows
    /// where it wants the strengthened invariants: they are separate lists, and every
    /// other test is blind to the swap.
    #[test]
    fn semiflows_reach_the_coloured_encoder() {
        let net = coloured_loop();
        let off = coloured_scripts(&net, false);
        let on = coloured_scripts(&net, true);

        assert!(off.coloured, "fixture must take the name-coloured path, not fall back to flat");
        assert!(on.coloured, "fixture must take the name-coloured path, not fall back to flat");
        assert_ne!(
            off.horn, on.horn,
            "the semiflows must change the coloured HORN script when the option is on"
        );
    }

    /// [VER-007] AC2/AC3: the validated P-semiflows reach the encoder as extra
    /// invariants, and only when asked for.
    #[test]
    fn semiflows_are_encoded_only_when_enabled() {
        if !z3_available() {
            eprintln!("skipping semiflows_are_encoded_*: z3 binary not on PATH");
            return;
        }
        let net = semiflow_loop();
        let off = SmtVerifier::for_net(&net)
            .initial_marking(MarkingStateBuilder::new().tokens("budget", 1).build())
            .property(SmtProperty::place_bound("work", 1))
            .timeout(30_000)
            .verify();
        assert!(
            !off.report.contains("Semiflows encoded as invariants"),
            "off by default, no report line\n{}",
            off.report
        );

        let on = SmtVerifier::for_net(&net)
            .linear_bound(false)
            .initial_marking(MarkingStateBuilder::new().tokens("budget", 1).build())
            .property(SmtProperty::place_bound("work", 1))
            .semiflow_invariants(true)
            // The semiflow-strengthened HORN encoding is under test; VER-018/019 would decide first.
            .state_equation_phase(false)
            .firing_bound(false)
            .timeout(30_000)
            .verify();
        assert!(matches!(on.verdict, Verdict::Proven { .. }), "{}", on.report);
        assert!(
            on.report.contains("  Semiflows encoded as invariants: "),
            "{}",
            on.report
        );
        assert!(
            on.report.lines().any(|l| l.starts_with("  I")
                && l.contains("budget")
                && l.contains("work")
                && l.contains("done")
                && l.ends_with("= 1")),
            "the loop's conservation law must survive the reset arc on stamp\n{}",
            on.report
        );
    }

    /// [VER-007] AC5: strengthening never hides a counterexample. `sink` gains a
    /// token per loop iteration, so the bound 1 is genuinely violated.
    #[test]
    fn strengthening_never_hides_a_counterexample() {
        if !z3_available() {
            eprintln!("skipping strengthening_never_hides_*: z3 binary not on PATH");
            return;
        }
        let net = semiflow_loop();
        let result = SmtVerifier::for_net(&net)
            .initial_marking(MarkingStateBuilder::new().tokens("budget", 1).build())
            .property(SmtProperty::place_bound("sink", 1))
            .semiflow_invariants(true)
            // The semiflow-strengthened HORN encoding is under test; VER-018/019/025 would decide first.
            .state_equation_phase(false)
            .firing_bound(false)
            .witness_depth(0)
            .timeout(30_000)
            .verify();
        assert!(matches!(result.verdict, Verdict::Violated), "{}", result.report);
    }

    #[test]
    fn structural_shortcut_for_cycle() {
        let p1 = Place::<i32>::new("p1");
        let p2 = Place::<i32>::new("p2");
        let t1 = Transition::builder("t1")
            .input(one(&p1))
            .output(out_place(&p2))
            .action(fork())
            .build();
        let t2 = Transition::builder("t2")
            .input(one(&p2))
            .output(out_place(&p1))
            .action(fork())
            .build();
        let net = PetriNet::builder("cycle").transitions([t1, t2]).build();

        // Explicit [VER-017] opt-out: this test exercises the SMT pipeline, which the
        // enumeration route would otherwise short-circuit before a solver ran.
        let result = SmtVerifier::for_net(&net)
            .enumeration_max_classes(0)
            .initial_marking(MarkingStateBuilder::new().tokens("p1", 1).build())
            .property(SmtProperty::DeadlockFree)
            .verify();

        assert!(result.is_proven());
        assert!(result.report.contains("structural"));
    }

    #[test]
    fn verifier_with_env_places() {
        let p1 = Place::<i32>::new("p1");
        let p2 = Place::<i32>::new("p2");
        let t = Transition::builder("t1")
            .input(one(&p1))
            .output(out_place(&p2))
            .action(fork())
            .build();
        let net = PetriNet::builder("test").transition(t).build();

        let verifier = SmtVerifier::for_net(&net)
            .initial_marking(MarkingStateBuilder::new().tokens("p1", 1).build())
            .property(SmtProperty::DeadlockFree)
            .environment_places(vec!["p1".into()])
            .environment_mode(EnvironmentAnalysisMode::Bounded { max_tokens: 5 });

        assert!(verifier.env_places.contains("p1"));
    }

    #[test]
    fn verifier_with_sink_places() {
        let p1 = Place::<i32>::new("p1");
        let p2 = Place::<i32>::new("p2");
        let t = Transition::builder("t1")
            .input(one(&p1))
            .output(out_place(&p2))
            .action(fork())
            .build();
        let net = PetriNet::builder("test").transition(t).build();

        let verifier = SmtVerifier::for_net(&net)
            .initial_marking(MarkingStateBuilder::new().tokens("p1", 1).build())
            .property(SmtProperty::DeadlockFree)
            .sink_places(vec!["p2".into()]);

        assert_eq!(verifier.sink_places, vec!["p2"]);
    }

    /// The Phase-3 drop report: one line per dropped invariant plus a count line,
    /// exactly what the invariant phase pushes when exact re-validation rejects a
    /// poisoned invariant. Pure string plumbing — no z3 needed.
    #[test]
    fn invariant_drop_report_lines() {
        let mut report = String::new();
        append_invariant_drop_report(&mut report, &[], "P-invariant");
        assert!(report.is_empty(), "no drops must add no lines");

        // `<desc> - <reason>` as `validate_invariants_exact` renders it: the
        // separator is an ASCII hyphen-minus, never an em dash (the four
        // implementations diff these lines byte-for-byte).
        let dropped = vec![
            "p1 = 1 - y*C is -1 (not 0) at transition 't'".to_string(),
            "3*p2 = 9 - constant 9 does not match exact y*M0 = 3".to_string(),
        ];
        append_invariant_drop_report(&mut report, &dropped, "P-invariant");
        assert!(report.contains("  Dropped invariant: p1 = 1 - y*C is -1 (not 0) at transition 't'\n"));
        assert!(report.contains("  Dropped invariant: 3*p2 = 9 - constant 9 does not match exact y*M0 = 3\n"));
        assert!(
            !report.contains('—'),
            "the canonical drop line uses ' - ', never an em dash:\n{report}"
        );
        assert!(report.contains("Dropped 2 P-invariant(s) that failed exact re-validation"));
    }

    // === Certificate check (independent IC3/PDR proof re-verification) ===

    /// Balanced-paren define-fun extraction: nested parens, multiple
    /// definitions, and robustness against parens inside string literals and
    /// quoted symbols. Pure string plumbing — no z3 needed.
    #[test]
    fn extract_define_funs_nested_and_multiple() {
        let output = "sat\n(\n  (define-fun Error () Bool\n    (exists ((x!1 Int))\n  (! (and (not (>= x!1 2))) :weight 0)))\n  (define-fun Reachable ((x!0 Int) (x!1 Int)) Bool\n    (and (or (not (>= x!0 1)) (not (>= x!1 1)))\n         (not (>= x!1 2))))\n)";
        let defs = extract_define_funs(output);
        assert_eq!(defs.len(), 2);
        assert!(defs[0].starts_with("(define-fun Error"));
        assert!(defs[0].ends_with(":weight 0)))"), "nested close captured: {}", defs[0]);
        assert!(defs[1].starts_with("(define-fun Reachable"));
        assert!(defs[1].ends_with("(not (>= x!1 2))))"), "{}", defs[1]);

        // Parens inside a string literal or a |quoted symbol| must not count.
        let tricky = "(define-fun |odd )name| () String \"un(balanced\") (define-fun f () Int 1)";
        let defs = extract_define_funs(tricky);
        assert_eq!(defs.len(), 2);
        assert_eq!(defs[0], "(define-fun |odd )name| () String \"un(balanced\")");
        assert_eq!(defs[1], "(define-fun f () Int 1)");

        // A truncated definition is dropped, not half-captured.
        assert!(extract_define_funs("(define-fun f ((x Int)) Bool (and (= x 1)").is_empty());
    }

    /// The unsat path prints `(error "model is not available")` after the
    /// verdict line — no define-funs, so extraction yields a clean None.
    #[test]
    fn extract_invariant_none_when_model_unavailable() {
        assert_eq!(
            extract_invariant_from_output("unsat\n(error \"line 42 column 10: model is not available\")"),
            None
        );
        assert_eq!(extract_invariant_from_output("sat"), None);
        let some = extract_invariant_from_output(
            "sat\n(\n  (define-fun Reachable ((x!0 Int)) Bool (>= x!0 0))\n)",
        );
        assert_eq!(
            some.as_deref(),
            Some("(define-fun Reachable ((x!0 Int)) Bool (>= x!0 0))")
        );
    }

    /// Proven-path fixture for the certificate check: the 2-place cycle with
    /// PlaceBound goes through the flat IC3/PDR path (no structural shortcut,
    /// no ν, no colouring).
    fn cert_cycle_net() -> PetriNet {
        let p1 = Place::<i32>::new("p1");
        let p2 = Place::<i32>::new("p2");
        let t1 = Transition::builder("t1")
            .input(one(&p1))
            .output(out_place(&p2))
            .action(fork())
            .build();
        let t2 = Transition::builder("t2")
            .input(one(&p2))
            .output(out_place(&p1))
            .action(fork())
            .build();
        PetriNet::builder("cert_cycle").transitions([t1, t2]).build()
    }

    /// Default-on happy path: a flat-path proof extracts the Spacer model and
    /// the certificate check discharges all three VCs. Incidentally this also
    /// cross-checks the HORN polarity convention: the three VC answers are
    /// ordinary sat/unsat queries with the standard unambiguous reading, and
    /// they only all come back unsat because the `sat`-side model of the CHC
    /// system really is an inductive invariant — independent corroboration of
    /// the empirical sat ⇒ proven mapping in [`run_z3_spacer`].
    #[test]
    fn certificate_check_passes_on_proven_flat_path() {
        if !z3_available() {
            eprintln!("skipping certificate_check_passes_*: z3 binary not on PATH");
            return;
        }
        // The bound is a plain conservation law, which the linear state-equation
        // bound ([VER-015]) would prove structurally first; this test is about the
        // IC3 path.
        let net = cert_cycle_net();
        // Explicit [VER-017] opt-out: this test exercises the SMT pipeline, which the
        // enumeration route would otherwise short-circuit before a solver ran.
        let result = SmtVerifier::for_net(&net)
            .enumeration_max_classes(0)
            .initial_marking(MarkingStateBuilder::new().tokens("p1", 3).build())
            .property(SmtProperty::place_bound("p2", 3))
            .linear_bound(false)
            // The IC3/PDR path is under test; the phases of VER-018/019 would decide first.
            .state_equation_phase(false)
            .firing_bound(false)
            .timeout(15_000)
            .verify();
        assert!(result.is_proven(), "{}", result.report);
        assert!(
            result.report.contains("  Certificate check: PASSED (init, consecution, safety)"),
            "proven flat path must carry the PASSED line\n{}",
            result.report
        );
        match &result.verdict {
            Verdict::Proven { inductive_invariant: Some(inv), .. } => assert!(
                inv.contains("(define-fun Reachable"),
                "the extracted certificate is the model's Reachable block: {inv}"
            ),
            other => panic!("expected Proven with an extracted invariant, got {other:?}"),
        }
        assert_eq!(result.discovered_invariants.len(), 1);
    }

    /// End-to-end H1 witness (`Strengthening.lean`,
    /// `consume_all_hypothesis_is_necessary`): `t: all(p0) → p1` with M0 = (2, 0).
    /// Without the linearity guard, the C2 gate accepts y = (1, 1) (the linearized
    /// column is (−1, +1)), the conjoined `p0 + p1 = 2` prunes the genuine successor
    /// (the real firing drains both tokens, y·M drops 2 → 1), and
    /// `PlaceBound(p1, 0)` comes out falsely Proven. With the guard the invariant is
    /// dropped and the verdict must be Violated — p1 genuinely reaches 1.
    #[test]
    fn h1_witness_place_bound_is_violated_not_proven() {
        if !z3_available() {
            eprintln!("skipping h1_witness_place_bound_*: z3 binary not on PATH");
            return;
        }
        let p0 = Place::<i32>::new("p0");
        let p1 = Place::<i32>::new("p1");
        let t = Transition::builder("t")
            .input(all(&p0))
            .output(out_place(&p1))
            .action(fork())
            .build();
        let net = PetriNet::builder("h1_witness").transition(t).build();

        // Explicit [VER-017] opt-out: this test exercises the SMT pipeline, which the
        // enumeration route would otherwise short-circuit before a solver ran.
        let result = SmtVerifier::for_net(&net)
            .enumeration_max_classes(0)
            .initial_marking(MarkingStateBuilder::new().tokens("p0", 2).build())
            .property(SmtProperty::place_bound("p1", 0))
            .timeout(15_000)
            .verify();
        assert!(
            matches!(result.verdict, Verdict::Violated),
            "PlaceBound(p1, 0) must be VIOLATED on the witness net, got {:?}\n{}",
            result.verdict,
            result.report
        );
        assert!(
            result.report.contains("non-linear consumption")
                && result.report.contains("Strengthening.lean H1"),
            "the report must carry the H1 drop line\n{}",
            result.report
        );
    }

    /// The check also runs (and passes) on the env-injection flat path, where
    /// the step relation includes injection disjuncts and env bounds.
    #[test]
    fn certificate_check_passes_with_env_injection() {
        if !z3_available() {
            eprintln!("skipping certificate_check_passes_with_env_*: z3 binary not on PATH");
            return;
        }
        let in_p = Place::<i32>::new("IN");
        let out = Place::<i32>::new("OUT");
        let t = Transition::builder("T2")
            .input(exactly(2, &in_p))
            .output(out_place(&out))
            .action(fork())
            .build();
        let net = PetriNet::builder("env-mult").transition(t).build();
        let result = SmtVerifier::for_net(&net)
            .environment_places(vec!["IN".into()])
            .environment_mode(EnvironmentAnalysisMode::Bounded { max_tokens: 1 })
            .property(SmtProperty::place_bound("OUT", 0))
            .timeout(15_000)
            .verify();
        assert!(result.is_proven(), "{}", result.report);
        assert!(
            result.report.contains("Certificate check: PASSED"),
            "env-injection proven path must also re-verify\n{}",
            result.report
        );
    }

    /// End-to-end seam: a corrupt certificate must downgrade the flat-path
    /// proof to Unknown with a reason naming the failing VC — never certify,
    /// never panic.
    ///
    /// The net is the env-injection one deliberately: it has no P-invariants
    /// (the injector column forces `y = 0` on IN, which then forces `y = 0` on
    /// OUT), so `Reachable := true` really is the whole candidate. On a
    /// conserving net the validated invariant rides along in `R'` and rescues
    /// the safety VC by itself — a pass, correctly.
    #[test]
    fn corrupt_certificate_downgrades_proven_to_unknown() {
        if !z3_available() {
            eprintln!("skipping corrupt_certificate_*: z3 binary not on PATH");
            return;
        }
        let in_p = Place::<i32>::new("IN");
        let out = Place::<i32>::new("OUT");
        let t = Transition::builder("T2")
            .input(exactly(2, &in_p))
            .output(out_place(&out))
            .action(fork())
            .build();
        let net = PetriNet::builder("env-mult").transition(t).build();
        let result = SmtVerifier::for_net(&net)
            .environment_places(vec!["IN".into()])
            .environment_mode(EnvironmentAnalysisMode::Bounded { max_tokens: 1 })
            .property(SmtProperty::place_bound("OUT", 0))
            // The seam sits behind the fixpoint query; the phases of VER-018/019 run first.
            .state_equation_phase(false)
            .firing_bound(false)
            .certificate_override("(define-fun Reachable ((x!0 Int) (x!1 Int)) Bool true)")
            .timeout(15_000)
            .verify();
        match &result.verdict {
            Verdict::Unknown { reason } => {
                assert!(
                    reason.contains("certificate check failed: safety (VC3) was not UNSAT")
                        && reason.contains("PROVEN is withheld"),
                    "reason must name the failing VC (C2): {reason}"
                );
            }
            other => panic!("expected Unknown after corrupt certificate, got {other:?}\n{}", result.report),
        }
        assert!(
            result.report.contains("  Certificate check: FAILED"),
            "{}",
            result.report
        );
        assert!(!result.report.contains("Certificate check: PASSED"), "{}", result.report);
    }

    /// Opt-out: `.certificate_check(false)` skips the second z3 run — no
    /// PASSED line, verdict unchanged.
    #[test]
    fn certificate_check_opt_out_skips_the_check() {
        if !z3_available() {
            eprintln!("skipping certificate_check_opt_out_*: z3 binary not on PATH");
            return;
        }
        let net = cert_cycle_net();
        // Explicit [VER-017] opt-out: this test exercises the SMT pipeline, which the
        // enumeration route would otherwise short-circuit before a solver ran.
        let result = SmtVerifier::for_net(&net)
            .enumeration_max_classes(0)
            .initial_marking(MarkingStateBuilder::new().tokens("p1", 3).build())
            .property(SmtProperty::place_bound("p2", 3))
            .linear_bound(false)
            // The IC3/PDR path is under test; the phases of VER-018/019 would decide first.
            .state_equation_phase(false)
            .firing_bound(false)
            .certificate_check(false)
            .timeout(15_000)
            .verify();
        assert!(result.is_proven(), "{}", result.report);
        assert!(
            result
                .report
                .contains("  Certificate check: not applicable (disabled)"),
            "opt-out must say why no check ran\n{}",
            result.report
        );
        // Even a corrupt certificate is ignored when the check is off.
        // Explicit [VER-017] opt-out: this test exercises the SMT pipeline, which the
        // enumeration route would otherwise short-circuit before a solver ran.
        let result = SmtVerifier::for_net(&net)
            .enumeration_max_classes(0)
            .initial_marking(MarkingStateBuilder::new().tokens("p1", 3).build())
            .property(SmtProperty::place_bound("p2", 3))
            .linear_bound(false)
            // The IC3/PDR path is under test; the phases of VER-018/019 would decide first.
            .state_equation_phase(false)
            .firing_bound(false)
            .certificate_check(false)
            .certificate_override("(define-fun Reachable ((x!0 Int) (x!1 Int)) Bool true)")
            .timeout(15_000)
            .verify();
        assert!(result.is_proven(), "{}", result.report);
    }

    /// End-to-end through verify(): on a well-behaved net every computed invariant
    /// re-verifies exactly, so Phase 3 reports them and drops nothing. Runs without
    /// z3 — the phase-3 report is built before the solver is spawned, and the
    /// assertions hold whether the verdict is Proven or Unknown(no z3).
    #[test]
    fn invariant_phase_validates_without_dropping_on_sound_net() {
        let p1 = Place::<i32>::new("p1");
        let p2 = Place::<i32>::new("p2");
        let t1 = Transition::builder("t1")
            .input(one(&p1))
            .output(out_place(&p2))
            .action(fork())
            .build();
        let t2 = Transition::builder("t2")
            .input(one(&p2))
            .output(out_place(&p1))
            .action(fork())
            .build();
        let net = PetriNet::builder("cycle").transitions([t1, t2]).build();

        // Explicit [VER-017] opt-out: this test exercises the SMT pipeline, which the
        // enumeration route would otherwise short-circuit before a solver ran.
        let result = SmtVerifier::for_net(&net)
            .enumeration_max_classes(0)
            .initial_marking(MarkingStateBuilder::new().tokens("p1", 3).build())
            .property(SmtProperty::place_bound("p2", 3))
            .verify();

        assert!(
            result.report.contains("Found 1 P-invariant(s)"),
            "the validated invariant must reach the report\n{}",
            result.report
        );
        assert_eq!(result.invariants.len(), 1);
        assert_eq!(result.invariants[0].constant, 3);
        assert!(
            !result.report.contains("Dropped invariant:"),
            "a sound net must not lose invariants to validation\n{}",
            result.report
        );
    }

    // === VER-006: Environment injection soundness ===
    // Regression for the bug where the SMT verifier vacuously "proved" safety bounds
    // on nets with environment places (env columns could only be consumed, never
    // produced, so the reachable set froze at the initial marking).

    fn env_source_net() -> PetriNet {
        // env IN -> T -> OUT
        let in_p = Place::<i32>::new("IN");
        let out = Place::<i32>::new("OUT");
        let t = Transition::builder("T")
            .input(one(&in_p))
            .output(out_place(&out))
            .action(fork())
            .build();
        PetriNet::builder("env-source").transition(t).build()
    }

    #[test]
    fn ver006_env_source_always_available_place_bound_violated() {
        if !z3_available() {
            eprintln!("skipping ver006_env_source_*: z3 binary not on PATH");
            return;
        }
        // AlwaysAvailable lets IN be injected without bound, so OUT grows without
        // bound: place_bound(OUT, k) is violated for every finite k.
        for k in [0usize, 1, 5] {
            let result = SmtVerifier::for_net(&env_source_net())
                .environment_places(vec!["IN".into()])
                .environment_mode(EnvironmentAnalysisMode::AlwaysAvailable)
                .property(SmtProperty::place_bound("OUT", k))
                .timeout(15_000)
                .verify();
            assert!(
                result.is_violated(),
                "place_bound(OUT, {k}) must be violated under env injection\n{}",
                result.report
            );
        }
    }

    #[test]
    fn ver006_bounded_gates_by_multiplicity() {
        if !z3_available() {
            eprintln!("skipping ver006_bounded_*: z3 binary not on PATH");
            return;
        }
        // T2 needs EXACTLY 2 tokens from env IN per firing. bounded(1) starves it
        // (OUT stays 0 -> proven), AlwaysAvailable feeds it (OUT unbounded -> violated).
        // Also exercises the env-aware P-invariant: the closed-net law IN + 2*OUT = 0
        // must be discarded so OUT is not vacuously pinned.
        let build = || {
            let in_p = Place::<i32>::new("IN");
            let out = Place::<i32>::new("OUT");
            let t = Transition::builder("T2")
                .input(exactly(2, &in_p))
                .output(out_place(&out))
                .action(fork())
                .build();
            PetriNet::builder("env-mult").transition(t).build()
        };

        let bounded1 = SmtVerifier::for_net(&build())
            .environment_places(vec!["IN".into()])
            .environment_mode(EnvironmentAnalysisMode::Bounded { max_tokens: 1 })
            .property(SmtProperty::place_bound("OUT", 0))
            .timeout(15_000)
            .verify();
        assert!(
            bounded1.is_proven(),
            "bounded(1) starves a 2-token env input -> OUT stays 0\n{}",
            bounded1.report
        );

        let always = SmtVerifier::for_net(&build())
            .environment_places(vec!["IN".into()])
            .environment_mode(EnvironmentAnalysisMode::AlwaysAvailable)
            .property(SmtProperty::place_bound("OUT", 0))
            .timeout(15_000)
            .verify();
        assert!(
            always.is_violated(),
            "AlwaysAvailable feeds the 2-token env input -> OUT unbounded\n{}",
            always.report
        );
    }

    #[test]
    fn ver006_ignore_mode_with_env_places_downgrades_to_unknown() {
        if !z3_available() {
            eprintln!("skipping ver006_ignore_*: z3 binary not on PATH");
            return;
        }
        // Ignore mode does not model injection; a "proven" here would be vacuous.
        let result = SmtVerifier::for_net(&env_source_net())
            .environment_places(vec!["IN".into()])
            .environment_mode(EnvironmentAnalysisMode::Ignore)
            .property(SmtProperty::place_bound("OUT", 1))
            .timeout(15_000)
            .verify();
        assert!(
            matches!(result.verdict, Verdict::Unknown { .. }),
            "ignore mode with env places must not silently prove, got {:?}\n{}",
            result.verdict,
            result.report
        );
    }

    /// [VER-006] binds Route B too. An unbudgeted ν-net takes the name-partition
    /// state-class graph, which returns its verdict without passing the solver path's
    /// vacuity guard; under `Ignore` the graph treats the environment place as an
    /// ordinary empty one, so `accepted` is unreachable and the bound holds for a
    /// reason that says nothing about the real system.
    ///
    /// Solver-free: Route B is structural, so no z3 gate is needed.
    #[test]
    fn ver006_ignore_mode_on_route_b_downgrades_to_unknown() {
        use libpetri_core::match_spec::MatchSpec;
        use libpetri_core::name::NameId;
        use libpetri_core::output::and;

        let in_p = Place::<String>::new("IN");
        let branch_a = Place::<String>::new("branchA");
        let branch_b = Place::<String>::new("branchB");
        let accepted = Place::<String>::new("accepted");

        let fork_t = Transition::builder("fork")
            .input(one(&in_p))
            .output(and(vec![out_place(&branch_a), out_place(&branch_b)]))
            .action(fork())
            .build();
        // A match transition with no declared budget place: has_match && !nu_bounded,
        // which is exactly Route B's trigger.
        let join = Transition::builder("join")
            .input(one(&branch_a))
            .input(one(&branch_b))
            .match_spec(
                MatchSpec::builder()
                    .key(&branch_a, |s: &String| NameId::new(s.clone()))
                    .key(&branch_b, |s: &String| NameId::new(s.clone()))
                    .build(),
            )
            .output(out_place(&accepted))
            .action(fork())
            .build();
        let net = PetriNet::builder("nu_env_route_b")
            .transitions([fork_t, join])
            .build();

        let result = SmtVerifier::for_net(&net)
            .environment_places(vec!["IN".into()])
            .environment_mode(EnvironmentAnalysisMode::Ignore)
            .property(SmtProperty::place_bound("accepted", 0))
            .timeout(15_000)
            .verify();

        assert!(
            matches!(result.verdict, Verdict::Unknown { .. }),
            "Route B must not certify a bound that holds only because injection was \
             never modelled, got {:?}\n{}",
            result.verdict,
            result.report
        );
    }

    // === VER-006 AC8: Route B under environment injection ===
    // Route B supplies an environment place as an inexhaustible input whose count
    // stays frozen and which carries no injected names, so it must decline any
    // verdict that reads either. Solver-free: every case returns from Route B.

    /// Which variant of the Route B witness to build.
    #[derive(Clone, Copy, PartialEq)]
    enum EnvWitness {
        Plain,
        /// `probe: one(slot2), inhibitor(IN) -> hit`.
        Probe,
        /// The join is keyed on `IN` too; `fork` no longer consumes it.
        KeyedOnIn,
        /// `heartbeat: one(IN) + reset(beat) -> beat`, so no marking is quiescent.
        Heartbeat,
    }

    /// `fork: one(IN) + one(slot) -> A, B`; `join: one(A), one(B)` matched on A and
    /// B `-> accepted`; `ack: one(accepted) -> slot`. No budget, so Route B runs.
    fn route_b_env_witness(variant: EnvWitness) -> PetriNet {
        use libpetri_core::arc::{inhibitor, reset};
        use libpetri_core::match_spec::MatchSpec;
        use libpetri_core::name::NameId;

        let in_p = Place::<String>::new("IN");
        let slot = Place::<String>::new("slot");
        let a = Place::<String>::new("A");
        let b = Place::<String>::new("B");
        let accepted = Place::<String>::new("accepted");
        let keyed = variant == EnvWitness::KeyedOnIn;

        let mut fork_t = Transition::builder("fork").input(one(&slot));
        if !keyed {
            fork_t = fork_t.input(one(&in_p));
        }
        let fork_t = fork_t
            .output(and(vec![out_place(&a), out_place(&b)]))
            .action(fork())
            .build();
        let mut keys = MatchSpec::builder()
            .key(&a, |s: &String| NameId::new(s.clone()))
            .key(&b, |s: &String| NameId::new(s.clone()));
        let mut join = Transition::builder("join").input(one(&a)).input(one(&b));
        if keyed {
            keys = keys.key(&in_p, |s: &String| NameId::new(s.clone()));
            join = join.input(one(&in_p));
        }
        let join = join
            .match_spec(keys.build())
            .output(out_place(&accepted))
            .action(fork())
            .build();
        let ack = Transition::builder("ack")
            .input(one(&accepted))
            .output(out_place(&slot))
            .action(fork())
            .build();
        let mut transitions = vec![fork_t, join, ack];
        match variant {
            EnvWitness::Probe => {
                let slot2 = Place::<String>::new("slot2");
                let hit = Place::<String>::new("hit");
                transitions.push(
                    Transition::builder("probe")
                        .input(one(&slot2))
                        .inhibitor(inhibitor(&in_p))
                        .output(out_place(&hit))
                        .action(fork())
                        .build(),
                );
            }
            EnvWitness::Heartbeat => {
                let beat = Place::<String>::new("beat");
                transitions.push(
                    Transition::builder("heartbeat")
                        .input(one(&in_p))
                        .reset(reset(&beat))
                        .output(out_place(&beat))
                        .action(fork())
                        .build(),
                );
            }
            EnvWitness::Plain | EnvWitness::KeyedOnIn => {}
        }
        PetriNet::builder("route_b_env_witness")
            .transitions(transitions)
            .build()
    }

    fn verify_env_witness(
        variant: EnvWitness,
        m0: MarkingState,
        mode: EnvironmentAnalysisMode,
        property: SmtProperty,
    ) -> VerificationResult {
        // `heartbeat` resets its own output, so by default it is verified in two steps
        // ([VER-004]); under injection it then starts without bound. The witnesses are
        // about the environment, on the atomic net.
        SmtVerifier::for_net(&route_b_env_witness(variant))
            .assume_atomic_firing(true)
            .mint_transition("fork")
            .initial_marking(m0)
            .environment_places(vec!["IN".into()])
            .environment_mode(mode)
            .property(property)
            .verify()
    }

    fn slot_marking() -> MarkingState {
        MarkingStateBuilder::new().tokens("slot", 1).build()
    }

    fn assert_declined(result: &VerificationResult, fragment: &str) {
        let Verdict::Unknown { reason } = &result.verdict else {
            panic!("expected Unknown, got {:?}\n{}", result.verdict, result.report);
        };
        assert!(reason.contains(fragment), "reason: {reason}");
        assert!(reason.contains("(VER-006)"), "reason: {reason}");
        assert_eq!(result.route, VerificationRoute::NuScg, "{}", result.report);
        assert!(
            result
                .report
                .contains(&format!("Declined under environment injection: {reason}")),
            "{}",
            result.report
        );
    }

    /// Route B would prove `IN <= 0` from the frozen count; the real net injects.
    #[test]
    fn ver006_route_b_declines_a_property_reading_an_env_place() {
        for mode in [
            EnvironmentAnalysisMode::AlwaysAvailable,
            EnvironmentAnalysisMode::Bounded { max_tokens: 1 },
        ] {
            let result = verify_env_witness(
                EnvWitness::Plain,
                slot_marking(),
                mode,
                SmtProperty::place_bound("IN", 0),
            );
            assert_declined(&result, "environment place 'IN' is read by the property");
            // The full text, byte-identical in Java, TypeScript and Rust.
            let Verdict::Unknown { reason } = &result.verdict else { unreachable!() };
            assert_eq!(
                reason,
                "environment place 'IN' is read by the property; the name-partition state-class graph \
                 (NU-050, Route B) models an environment place only as an inexhaustible input, not its \
                 token count or the names injected into it; refusing to certify (VER-006)"
            );
        }
    }

    /// [NU-052], [VER-006] AC8, [NU-055]: the env decline for a shared consumed input
    /// reads whether conflict priority applies, not the selected mode. The plain witness
    /// plus `drop: one(IN) + one(slot) -> dropped` with a deadline, so `IN` has two consumers and
    /// `drop` is read as reapable ([TIME-013]): Route B turns the pruning off itself, so
    /// `CONFLICT` verifies the call as `NONE` does.
    #[test]
    fn nu_052_env_decline_only_where_conflict_priority_applies() {
        use libpetri_core::timing::deadline;
        let base = route_b_env_witness(EnvWitness::Plain);
        let (in_p, slot) = (Place::<String>::new("IN"), Place::<String>::new("slot"));
        let dropped = Place::<String>::new("dropped");
        let with_drop = |reapable: bool| {
            let mut drop = Transition::builder("drop").input(one(&in_p)).input(one(&slot)).output(out_place(&dropped));
            if reapable {
                drop = drop.timing(deadline(5));
            }
            PetriNet::builder("route_b_env_witness_drop")
                .transitions(base.transitions().iter().cloned().chain([drop.action(fork()).build()]))
                .build()
        };
        // Without the deadline conflict priority applies, and the decline stands.
        let immediate = with_drop(false);
        let declined = SmtVerifier::for_net(&immediate)
            .mint_transition("fork")
            .initial_marking(slot_marking())
            .environment_places(vec!["IN".into()])
            .environment_mode(EnvironmentAnalysisMode::AlwaysAvailable)
            .priority_semantics(PrioritySemantics::Conflict)
            .property(SmtProperty::place_bound("accepted", 1))
            .verify();
        assert_declined(&declined, "is a consumed input shared under conflict priority");
        let net = with_drop(true);
        let run = |semantics: PrioritySemantics, property: SmtProperty| {
            SmtVerifier::for_net(&net)
                .mint_transition("fork")
                .initial_marking(slot_marking())
                .environment_places(vec!["IN".into()])
                .environment_mode(EnvironmentAnalysisMode::AlwaysAvailable)
                .priority_semantics(semantics)
                .property(property)
                .verify()
        };
        for property in [SmtProperty::place_bound("accepted", 1), SmtProperty::unreachable(vec!["dropped".into()])] {
            let none = run(PrioritySemantics::None, property.clone());
            let conflict = run(PrioritySemantics::Conflict, property.clone());
            assert_eq!(none.route, VerificationRoute::NuScg, "{}", none.report);
            assert!(!matches!(none.verdict, Verdict::Unknown { .. }), "{:?}\n{}", none.verdict, none.report);
            assert_eq!(conflict.route, VerificationRoute::NuScg, "{}", conflict.report);
            assert_eq!(
                std::mem::discriminant(&conflict.verdict),
                std::mem::discriminant(&none.verdict),
                "{:?} vs {:?}\n{}",
                conflict.verdict,
                none.verdict,
                conflict.report
            );
            assert!(!conflict.report.contains("Declined under environment injection"), "{}", conflict.report);
        }
    }

    /// Route B never consumes `IN`, so the inhibitor keeps `probe` blocked forever;
    /// the real `fork` empties `IN` and `probe` fires.
    #[test]
    fn ver006_route_b_declines_an_inhibitor_on_an_env_place() {
        let m0 = MarkingStateBuilder::new()
            .tokens("slot", 1)
            .tokens("IN", 1)
            .tokens("slot2", 1)
            .build();
        let result = verify_env_witness(
            EnvWitness::Probe,
            m0,
            EnvironmentAnalysisMode::AlwaysAvailable,
            SmtProperty::unreachable(vec!["hit".to_string()]),
        );
        assert_declined(
            &result,
            "environment place 'IN' is tested by an inhibitor arc of transition 'probe'",
        );
    }

    /// A join keyed on an environment place needs injected names Route B never has.
    #[test]
    fn ver006_route_b_declines_a_coloured_env_place() {
        let result = verify_env_witness(
            EnvWitness::KeyedOnIn,
            slot_marking(),
            EnvironmentAnalysisMode::AlwaysAvailable,
            SmtProperty::unreachable(vec!["accepted".to_string()]),
        );
        assert_declined(
            &result,
            "environment place 'IN' carries ν-names (a match key or carrier place)",
        );
    }

    /// Non-vacuity: a property that reads no environment count keeps Route B's answer.
    #[test]
    fn ver006_route_b_still_answers_when_no_env_count_is_read() {
        let violated = verify_env_witness(
            EnvWitness::Plain,
            slot_marking(),
            EnvironmentAnalysisMode::AlwaysAvailable,
            SmtProperty::unreachable(vec!["accepted".to_string()]),
        );
        assert!(violated.verdict.is_violated(), "{}", violated.report);
        assert_eq!(violated.route, VerificationRoute::NuScg);
        assert!(!violated.counterexample_transitions.is_empty());

        let proven = verify_env_witness(
            EnvWitness::Plain,
            slot_marking(),
            EnvironmentAnalysisMode::AlwaysAvailable,
            SmtProperty::place_bound("accepted", 1),
        );
        assert!(
            matches!(proven.verdict, Verdict::Proven { .. }),
            "{:?}\n{}",
            proven.verdict,
            proven.report
        );
        assert_eq!(proven.route, VerificationRoute::NuScg);
    }

    /// [VER-006] AC6 on Route B: `heartbeat` is always enabled under injection, so
    /// deadlock freedom is vacuous, reads nothing, and carries the note. Without it
    /// the quiescence check reads `IN`, and Route B declines.
    #[test]
    fn ver006_route_b_quiescence_vacuity_note_and_decline() {
        let vacuous = verify_env_witness(
            EnvWitness::Heartbeat,
            slot_marking(),
            EnvironmentAnalysisMode::AlwaysAvailable,
            SmtProperty::DeadlockFree,
        );
        assert!(
            matches!(vacuous.verdict, Verdict::Proven { .. }),
            "{:?}\n{}",
            vacuous.verdict,
            vacuous.report
        );
        assert_eq!(vacuous.route, VerificationRoute::NuScg);
        assert!(
            vacuous.report.contains("no marking of this net can be quiescent"),
            "{}",
            vacuous.report
        );

        let read = verify_env_witness(
            EnvWitness::Plain,
            slot_marking(),
            EnvironmentAnalysisMode::AlwaysAvailable,
            SmtProperty::DeadlockFree,
        );
        assert_declined(&read, "environment place 'IN' is read by the property");
    }

    // === NU-040 / NU-050: ν-net verification (sound carve-out, Stage 6a) ===
    // The untimed encoder over-approximates ν-join name equality. That is sound
    // for reachability-safety bounds (a Proven holds for the real net) — so the
    // bounded-budget decidability lever is checkable today — but not for
    // quiescence properties, and not for unbounded fresh names. These tests pin
    // the resulting verdict discipline on the real Z3 path.

    /// Structural scatter-gather: `fork` consumes a `budget` token and stamps a
    /// `pending` token plus both branches; `join` correlates the branches by
    /// name, consumes `pending`, and returns the `budget` token. The structural
    /// conservation laws `budget + pending = k` and `branchA = branchB = pending`
    /// hold regardless of names, so the over-approximation can prove the bounds.
    fn nu_scatter_gather_net() -> PetriNet {
        use libpetri_core::match_spec::MatchSpec;
        use libpetri_core::name::NameId;
        use libpetri_core::output::and;

        let source = Place::<()>::new("source");
        let budget = Place::<()>::new("budget");
        let pending = Place::<()>::new("pending");
        let a = Place::<String>::new("branchA");
        let b = Place::<String>::new("branchB");
        let merged = Place::<String>::new("merged");

        let t_fork = Transition::builder("fork")
            .input(one(&source))
            .input(one(&budget)) // minting a name costs one budget token
            .output(and(vec![
                out_place(&a),
                out_place(&b),
                out_place(&pending), // mark a live correlation group
            ]))
            .action(fork())
            .build();

        let join = Transition::builder("join")
            .input(one(&a))
            .input(one(&b))
            .input(one(&pending))
            .match_spec(
                MatchSpec::builder()
                    .key(&a, |s: &String| NameId::new(s.clone()))
                    .key(&b, |s: &String| NameId::new(s.clone()))
                    .build(),
            )
            .output(and(vec![out_place(&merged), out_place(&budget)])) // return budget
            .action(fork())
            .build();

        PetriNet::builder("nu_scatter_gather_verify")
            .transitions([t_fork, join])
            .build()
    }

    fn nu_initial_marking(k: usize) -> MarkingState {
        MarkingStateBuilder::new()
            .tokens("source", 3)
            .tokens("budget", k)
            .build()
    }

    /// [NU-053] AC6: a mid-phase marking with no budget token — the covering
    /// semiflow's initial sum is zero — is decided exactly by the zero-slot
    /// coloured plan instead of being downgraded to Unknown. Route B is forced to
    /// truncate (`nu_max_classes(1)`) so the deferral to Route A is exercised.
    #[test]
    fn nu_zero_budget_quiescence_decided_by_zero_slot_plan() {
        if !z3_available() {
            eprintln!("skipping nu_zero_budget_*: z3 binary not on PATH");
            return;
        }
        let net = nu_scatter_gather_net();
        // No sink: the initial marking is quiescent with `source` tokens stranded.
        let violated = SmtVerifier::for_net(&net)
            .initial_marking(nu_initial_marking(0))
            .property(SmtProperty::DeadlockFree)
            .budget_place("budget")
            .nu_max_classes(1)
            .timeout(15_000)
            .verify();
        assert!(
            violated.report.contains("colour-slot bound k=0"),
            "the zero-slot plan must be taken\n{}",
            violated.report
        );
        assert!(
            matches!(violated.verdict, Verdict::Violated),
            "no budget, no sink: the initial marking is a deadlock\n{}",
            violated.report
        );
        // Declaring `source` a sink makes that marking a legitimate end state.
        let proven = SmtVerifier::for_net(&net)
            .initial_marking(nu_initial_marking(0))
            .property(SmtProperty::DeadlockFree)
            .budget_place("budget")
            .sink_places(["source".to_string()])
            .nu_max_classes(1)
            .timeout(15_000)
            .verify();
        assert!(
            proven.report.contains("colour-slot bound k=0"),
            "{}",
            proven.report
        );
        assert!(
            matches!(proven.verdict, Verdict::Proven { .. }),
            "with `source` a sink the only quiescent marking is a sink state\n{}",
            proven.report
        );
    }

    #[test]
    fn nu_branch_budget_bound_proven_with_declared_budget() {
        if !z3_available() {
            eprintln!("skipping nu_branch_budget_bound_*: z3 binary not on PATH");
            return;
        }
        // NU-040 #1: with the budget declared, the live correlation pool is
        // bounded — BranchPlaceBound(budget, k) is proven by conservation.
        let net = nu_scatter_gather_net();
        let result = SmtVerifier::for_net(&net)
            .initial_marking(nu_initial_marking(2))
            .property(SmtProperty::branch_place_bound("budget", 2))
            .budget_place("budget")
            .timeout(15_000)
            .verify();
        assert!(
            result.is_proven(),
            "BranchPlaceBound(budget, 2) must be proven for the bounded scatter-gather\n{}",
            result.report
        );
    }

    #[test]
    fn nu_pending_bound_proven_with_declared_budget() {
        if !z3_available() {
            eprintln!("skipping nu_pending_bound_*: z3 binary not on PATH");
            return;
        }
        // NU-040 #2 (bound half): at most k live groups — Pending is bounded by k.
        let net = nu_scatter_gather_net();
        let result = SmtVerifier::for_net(&net)
            .initial_marking(nu_initial_marking(2))
            .property(SmtProperty::branch_place_bound("pending", 2))
            .budget_place("budget")
            // The [VER-015] linear bound would prove it first, before the coloured query.
            .linear_bound(false)
            .timeout(15_000)
            .verify();
        assert!(
            result.is_proven(),
            "BranchPlaceBound(pending, 2) must be proven for the bounded scatter-gather\n{}",
            result.report
        );
        // The scatter-gather is in the name-coloured fragment, so the bound is
        // decided exactly (NU-050 #1), not via the name-blind over-approximation.
        assert!(
            result.report.contains("name-coloured"),
            "a bounded ν-net in the supported fragment uses the exact name-coloured encoding\n{}",
            result.report
        );
    }

    /// [VER-006] binds every route that can return `Proven`. The name-coloured
    /// encoding has no injection rule, so with `source` an environment place the
    /// net stays frozen there and `Unreachable(merged)` came back `Proven`,
    /// although one injection makes `merged` reachable. Route A now declines
    /// under injection and the flat encoding answers.
    #[test]
    fn nu_route_a_declines_under_environment_injection() {
        if !z3_available() {
            eprintln!("skipping nu_route_a_declines_under_environment_injection: z3 binary not on PATH");
            return;
        }
        let net = nu_scatter_gather_net();
        for mode in [
            EnvironmentAnalysisMode::AlwaysAvailable,
            EnvironmentAnalysisMode::Bounded { max_tokens: 2 },
        ] {
            let result = SmtVerifier::for_net(&net)
                .initial_marking(MarkingStateBuilder::new().tokens("budget", 2).build())
                .environment_places(vec!["source".into()])
                .environment_mode(mode.clone())
                .property(SmtProperty::unreachable(vec!["merged".into()]))
                .budget_place("budget")
                .timeout(15_000)
                .verify();
            assert!(
                result.is_violated(),
                "{mode:?}: one injection makes merged reachable\n{}",
                result.report
            );
            assert!(
                result.report.contains("does not\n  model environment injection"),
                "{}",
                result.report
            );
        }
    }

    // === NU-053: Route A coloured quiescence (EXTENDED + deadlock encoding) ===

    /// A single-turn co-mint→join net: `fork` consumes `source` + `budget` and
    /// co-mints one fresh name into join inputs `a` and `b`; `join` correlates them
    /// into `merged` and refunds `budget`. The only quiescent marking holds just the
    /// sinks {merged, budget}, so it is deadlock-free.
    fn nu053_no_stall_net() -> PetriNet {
        use libpetri_core::match_spec::MatchSpec;
        use libpetri_core::name::NameId;
        use libpetri_core::output::and;

        let source = Place::<()>::new("source");
        let budget = Place::<()>::new("budget");
        let a = Place::<String>::new("a");
        let b = Place::<String>::new("b");
        let merged = Place::<String>::new("merged");

        let t_fork = Transition::builder("fork")
            .input(one(&source))
            .input(one(&budget))
            .output(and(vec![out_place(&a), out_place(&b)]))
            .action(fork())
            .build();
        let join = Transition::builder("join")
            .input(one(&a))
            .input(one(&b))
            .match_spec(
                MatchSpec::builder()
                    .key(&a, |s: &String| NameId::new(s.clone()))
                    .key(&b, |s: &String| NameId::new(s.clone()))
                    .build(),
            )
            .output(and(vec![out_place(&merged), out_place(&budget)]))
            .action(fork())
            .build();
        PetriNet::builder("nu053_no_stall")
            .transitions([t_fork, join])
            .build()
    }

    /// The no-stall net plus an EXTENDED drain that steals `a` into a dead-letter,
    /// stranding `b`: an unprioritised schedule can reach a quiescent marking where
    /// the non-sink `b` still holds a token, so it is NOT deadlock-free.
    fn nu053_steal_net() -> PetriNet {
        use libpetri_core::match_spec::MatchSpec;
        use libpetri_core::name::NameId;
        use libpetri_core::output::and;

        let source = Place::<()>::new("source");
        let budget = Place::<()>::new("budget");
        let a = Place::<String>::new("a");
        let b = Place::<String>::new("b");
        let merged = Place::<String>::new("merged");
        let deadletter = Place::<String>::new("deadletter");

        let t_fork = Transition::builder("fork")
            .input(one(&source))
            .input(one(&budget))
            .output(and(vec![out_place(&a), out_place(&b)]))
            .action(fork())
            .build();
        let join = Transition::builder("join")
            .input(one(&a))
            .input(one(&b))
            .match_spec(
                MatchSpec::builder()
                    .key(&a, |s: &String| NameId::new(s.clone()))
                    .key(&b, |s: &String| NameId::new(s.clone()))
                    .build(),
            )
            .output(and(vec![out_place(&merged), out_place(&budget)]))
            .action(fork())
            .build();
        let drain = Transition::builder("drain")
            .input(one(&a))
            .output(out_place(&deadletter))
            .action(fork())
            .build();
        PetriNet::builder("nu053_steal")
            .transitions([t_fork, join, drain])
            .build()
    }

    fn nu053_seed() -> MarkingState {
        MarkingStateBuilder::new()
            .tokens("source", 1)
            .tokens("budget", 1)
            .build()
    }

    #[test]
    fn nu053_route_a_proves_deadlock_free_when_route_b_truncates() {
        if !z3_available() {
            eprintln!("skipping nu053_route_a_proves_*: z3 binary not on PATH");
            return;
        }
        // nu_max_classes = 1 forces Route B to truncate, so the bounded quiescence
        // proof defers to the Route A coloured IC3/PDR encoder ([NU-053]).
        let net = nu053_no_stall_net();
        let result = SmtVerifier::for_net(&net)
            .initial_marking(nu053_seed())
            .property(SmtProperty::DeadlockFree)
            .sink_places(["merged".to_string(), "budget".to_string()])
            .budget_place("budget")
            .nu_max_classes(1)
            .timeout(15_000)
            .verify();
        assert!(
            result.report.contains("Route A"),
            "expected the proof to defer to Route A\n{}",
            result.report
        );
        assert!(
            result.is_proven(),
            "Route A must prove the co-mint→join net deadlock-free\n{}",
            result.report
        );
    }

    #[test]
    fn nu053_route_a_detects_stranding_deadlock() {
        if !z3_available() {
            eprintln!("skipping nu053_route_a_detects_*: z3 binary not on PATH");
            return;
        }
        // The EXTENDED drain can steal `a` and strand `b` under an unprioritised
        // schedule — a genuine reachable deadlock the coloured encoding must catch.
        // Sinks are {merged, budget} only: under [VER-002] a quiescent marking is
        // excused as soon as ANY declared sink holds a token, so declaring
        // `deadletter` a sink would excuse the stranded-`b` marking (which also
        // holds the dead-lettered token) and hide the stall.
        let net = nu053_steal_net();
        let result = SmtVerifier::for_net(&net)
            .initial_marking(nu053_seed())
            .property(SmtProperty::DeadlockFree)
            .sink_places(["merged".to_string(), "budget".to_string()])
            .budget_place("budget")
            .fragment_mode(FragmentMode::Extended)
            .nu_max_classes(1)
            .timeout(15_000)
            .verify();
        assert!(
            result.is_violated(),
            "Route A must detect the drain-steal stranding as a deadlock\n{}",
            result.report
        );
    }

    #[test]
    fn nu053_route_a_agrees_with_route_b_on_no_stall() {
        if !z3_available() {
            eprintln!("skipping nu053_route_a_agrees_*: z3 binary not on PATH");
            return;
        }
        // Differential: Route B (exact SCG, default class bound) and Route A (forced
        // via a tiny class bound) must agree that the net is deadlock-free.
        let net = nu053_no_stall_net();
        let build = |max_classes: usize| {
            SmtVerifier::for_net(&net)
                .initial_marking(nu053_seed())
                .property(SmtProperty::DeadlockFree)
                .sink_places(["merged".to_string(), "budget".to_string()])
                .budget_place("budget")
                .nu_max_classes(max_classes)
                .timeout(15_000)
                .verify()
        };
        let route_b = build(100_000);
        let route_a = build(1);
        assert!(route_b.is_proven(), "Route B must prove no-stall\n{}", route_b.report);
        assert!(route_a.is_proven(), "Route A must prove no-stall\n{}", route_a.report);
    }

    #[test]
    fn nu_structurally_bounded_without_declared_budget_decided_by_route_b() {
        // NU-050 Route B: without a DECLARED budget place, Route A returns Unknown.
        // Route B's name-partition quotient discovers the structural bound (the
        // budget token caps live groups) and proves BranchPlaceBound(budget, 2)
        // exactly — the beyond-bounded win. Pure SCG, so no Z3 binary is needed.
        let net = nu_scatter_gather_net();
        let result = SmtVerifier::for_net(&net)
            .mint_transition("fork")
            .initial_marking(nu_initial_marking(2))
            .property(SmtProperty::branch_place_bound("budget", 2))
            .verify();
        assert!(
            result.is_proven(),
            "Route B decides a structurally-bounded ν-net without a declared budget\n{}",
            result.report
        );
        assert!(
            result.report.contains("Route B"),
            "expected the Route B note\n{}",
            result.report
        );
    }

    #[test]
    fn nu_joined_or_dead_lettered_proven_by_route_b() {
        // NU-050 Route B: quiescence on a ν-net is now decided exactly by the
        // name-aware SCG (the SMT path deferred it to Unknown). Same-mint siblings
        // always join, so no quiescent state strands `pending` → PROVEN. No Z3.
        let net = nu_scatter_gather_net();
        let result = SmtVerifier::for_net(&net)
            .mint_transition("fork")
            .initial_marking(nu_initial_marking(2))
            .property(SmtProperty::joined_or_dead_lettered("pending"))
            .verify();
        assert!(
            result.is_proven(),
            "every same-mint group joins → no stranded pending → Proven\n{}",
            result.report
        );
        assert!(
            result.report.contains("Route B"),
            "expected the Route B note\n{}",
            result.report
        );
    }

    #[test]
    fn nu_deadlock_free_violated_by_route_b() {
        // NU-050 Route B: DeadlockFree is now exact. The scatter-gather quiesces
        // when `source` is exhausted (budget returned, no group in flight) — a
        // genuine deadlock with no declared sinks → VIOLATED (was Unknown). No Z3.
        let net = nu_scatter_gather_net();
        let result = SmtVerifier::for_net(&net)
            .mint_transition("fork")
            .initial_marking(nu_initial_marking(2))
            .property(SmtProperty::DeadlockFree)
            .verify();
        assert!(
            result.is_violated(),
            "the net quiesces when source is exhausted → DeadlockFree violated\n{}",
            result.report
        );
        assert!(
            result.report.contains("Route B"),
            "expected the Route B note\n{}",
            result.report
        );
    }

    // === QuiescentCount ([VER-002]) ===
    // The TypeScript `quiescent-count` tests. Two jobs share a budget of two: `start`
    // takes a unit, `finish` refunds it; with `abort` a running job may stop the run
    // instead, keeping its unit, and `start` is inhibited by `halt`.

    fn jobs_net(refund: bool, abort: bool) -> PetriNet {
        use libpetri_core::arc::inhibitor;
        let budget = Place::<()>::new("budget");
        let done = Place::<()>::new("done");
        let halt = Place::<()>::new("halt");
        let jobs = Place::<()>::new("jobs");
        let running = Place::<()>::new("running");
        let mut transitions = vec![
            Transition::builder("start")
                .input(one(&jobs))
                .input(one(&budget))
                .inhibitor(inhibitor(&halt))
                .output(out_place(&running))
                .action(fork())
                .build(),
            Transition::builder("finish")
                .input(one(&running))
                .output(if refund {
                    and(vec![out_place(&budget), out_place(&done)])
                } else {
                    out_place(&done)
                })
                .action(fork())
                .build(),
        ];
        if abort {
            transitions.push(
                Transition::builder("abort")
                    .input(one(&running))
                    .output(out_place(&halt))
                    .action(fork())
                    .build(),
            );
        }
        // `halt` is declared by the inhibitor even without `abort`, so a waiver on
        // it always resolves.
        PetriNet::builder("jobs").transitions(transitions).build()
    }

    fn jobs_m0() -> MarkingState {
        MarkingStateBuilder::new().tokens("jobs", 2).tokens("budget", 2).build()
    }

    fn budget_count(min: usize, max: Option<usize>, waived_by: &[&str]) -> SmtProperty {
        SmtProperty::quiescent_count(
            vec!["budget".into()],
            min,
            max,
            waived_by.iter().map(|w| w.to_string()).collect(),
        )
    }

    #[test]
    fn quiescent_count_enumeration_proves_a_refunded_budget_and_finds_a_kept_one() {
        let refunded = jobs_net(true, false);
        let proven = SmtVerifier::for_net(&refunded)
            .initial_marking(jobs_m0())
            .property(budget_count(2, Some(2), &["halt"]))
            .verify();
        assert!(proven.is_proven(), "{}", proven.report);
        assert_eq!(proven.route, VerificationRoute::Enumeration);
        assert!(
            proven.report.contains(
                "Property: Quiescent count: exactly 2 across {budget}; lower bound waived while {halt} is marked\n"
            ),
            "{}",
            proven.report
        );

        let keeping = jobs_net(false, false);
        let kept = SmtVerifier::for_net(&keeping)
            .initial_marking(jobs_m0())
            .property(budget_count(2, Some(2), &["halt"]))
            .verify();
        assert!(kept.is_violated(), "{}", kept.report);
        assert!(kept.counterexample_trace.last().unwrap().count("budget") < 2, "{}", kept.report);
    }

    #[test]
    fn quiescent_count_enumeration_waives_the_lower_bound_only_while_the_marker_is_marked() {
        let net = jobs_net(true, true);
        let waived = SmtVerifier::for_net(&net)
            .initial_marking(jobs_m0())
            .property(budget_count(2, Some(2), &["halt"]))
            .verify();
        assert!(waived.is_proven(), "{}", waived.report);
        let strict = SmtVerifier::for_net(&net)
            .initial_marking(jobs_m0())
            .property(budget_count(2, Some(2), &[]))
            .verify();
        assert!(strict.is_violated(), "{}", strict.report);
        assert!(strict.counterexample_trace.last().unwrap().count("halt") > 0, "{}", strict.report);
        // The upper bound is never waived.
        let at_most_one = SmtVerifier::for_net(&net)
            .initial_marking(jobs_m0())
            .property(budget_count(0, Some(1), &["halt"]))
            .verify();
        assert!(at_most_one.is_violated(), "{}", at_most_one.report);
    }

    /// The fixpoint query decides it too, and its certificate passes the check.
    #[test]
    fn quiescent_count_ic3_agrees_and_its_certificate_passes() {
        if !z3_available() {
            eprintln!("skipping quiescent_count_ic3_*: z3 binary not on PATH");
            return;
        }
        let waiving = jobs_net(true, true);
        let proven = SmtVerifier::for_net(&waiving)
            .enumeration_max_classes(0)
            // The IC3/PDR path is under test; the phases of VER-018/019 would decide first.
            .state_equation_phase(false)
            .firing_bound(false)
            .initial_marking(jobs_m0())
            .property(budget_count(2, Some(2), &["halt"]))
            .timeout(30_000)
            .verify();
        assert!(proven.is_proven(), "{}", proven.report);
        assert!(
            matches!(&proven.verdict, Verdict::Proven { method, .. } if method == "IC3/PDR"),
            "{}",
            proven.report
        );
        assert!(
            proven.report.contains("  Certificate check: PASSED (init, consecution, safety)"),
            "{}",
            proven.report
        );

        let keeping = jobs_net(false, false);
        let kept = SmtVerifier::for_net(&keeping)
            .enumeration_max_classes(0)
            // The IC3/PDR path is under test; the phases of VER-018/019/025 would decide first.
            .state_equation_phase(false)
            .firing_bound(false)
            .witness_depth(0)
            .initial_marking(jobs_m0())
            .property(budget_count(2, Some(2), &["halt"]))
            .timeout(30_000)
            .verify();
        assert!(kept.is_violated(), "{}", kept.report);
        assert_eq!(kept.counterexample_confirmed, Some(true), "{}", kept.report);
    }

    /// A count or a waiver over a place the net does not declare is refused before
    /// any route: a mistyped waiver would never be marked and would silently make
    /// the lower bound unconditional.
    #[test]
    fn quiescent_count_refuses_an_undeclared_place_or_waiver() {
        let net = jobs_net(true, false);
        for (places, waived_by, ghost) in [
            (vec!["ghost".to_string()], Vec::new(), "ghost"),
            (vec!["budget".to_string()], vec!["hlat".to_string()], "hlat"),
        ] {
            let result = SmtVerifier::for_net(&net)
                .initial_marking(jobs_m0())
                .property(SmtProperty::quiescent_count(places, 1, Some(1), waived_by))
                .verify();
            match &result.verdict {
                Verdict::Unknown { reason } => {
                    assert!(reason.contains(&format!("'{ghost}'")), "{reason}")
                }
                other => panic!("expected the refusal, got {other:?}\n{}", result.report),
            }
        }
    }

    /// [VER-016] AC2/AC3: with the state equation on a net whose place a consume-all
    /// input clears, that place carries an upper-bound row in the candidate, and the
    /// certificate check still passes against the raw step relation.
    #[test]
    fn state_equation_certificate_passes_with_a_consume_all_place() {
        if !z3_available() {
            eprintln!("skipping state_equation_certificate_*: z3 binary not on PATH");
            return;
        }
        let src = Place::<()>::new("src");
        let q = Place::<()>::new("q");
        let done = Place::<()>::new("done");
        let net = PetriNet::builder("fill-drain")
            .transition(Transition::builder("fill").input(one(&src)).output(out_place(&q)).action(fork()).build())
            .transition(Transition::builder("drain").input(all(&q)).output(out_place(&done)).action(fork()).build())
            .build();
        // `drain` drains `fill`'s output, so by default `fill` is verified in two steps
        // ([VER-004]); the encoding of the atomic net is what this test pins.
        let result = SmtVerifier::for_net(&net)
            .enumeration_max_classes(0)
            .assume_atomic_firing(true)
            .initial_marking(MarkingStateBuilder::new().tokens("src", 3).build())
            .property(SmtProperty::place_bound("done", 3))
            .linear_bound(false)
            .state_equation(true)
            .timeout(30_000)
            .verify();
        assert!(result.is_proven(), "{}", result.report);
        assert!(
            result.report.contains("  Certificate check: PASSED (init, consecution, safety)"),
            "{}",
            result.report
        );
        let scripts = SmtVerifier::for_net(&net)
            .assume_atomic_firing(true)
            .initial_marking(MarkingStateBuilder::new().tokens("src", 3).build())
            .property(SmtProperty::place_bound("done", 3))
            .state_equation(true)
            .encode_scripts();
        // Places: done=0, q=1, src=2; transitions fill=0, drain=1.
        assert!(scripts.horn.contains("(<= m1p (+ 0 n0p (- n1p)))"), "{}", scripts.horn);
        assert!(
            scripts.certificate.as_deref().is_some_and(|c| c.contains("(<= m1 (+ 0 n0 (- n1)))")),
            "{:?}",
            scripts.certificate
        );
    }

    #[test]
    fn joined_or_dead_lettered_proven_on_non_nu_net() {
        if !z3_available() {
            eprintln!("skipping joined_or_dead_lettered_proven_*: z3 binary not on PATH");
            return;
        }
        // On a net WITHOUT ν-matching the encoding is exact for quiescence, so
        // the property is soundly decided. Here `pending` always drains before
        // quiescence -> Proven.
        let start = Place::<()>::new("start");
        let pending = Place::<()>::new("pending");
        let done = Place::<()>::new("done");
        let produce = Transition::builder("gen")
            .input(one(&start))
            .output(out_place(&pending))
            .action(fork())
            .build();
        let fin = Transition::builder("fin")
            .input(one(&pending))
            .output(out_place(&done))
            .action(fork())
            .build();
        let net = PetriNet::builder("pending_drains")
            .transitions([produce, fin])
            .build();

        // Explicit [VER-017] opt-out: this test exercises the SMT pipeline, which the
        // enumeration route would otherwise short-circuit before a solver ran.
        let result = SmtVerifier::for_net(&net)
            .enumeration_max_classes(0)
            .initial_marking(MarkingStateBuilder::new().tokens("start", 1).build())
            .property(SmtProperty::joined_or_dead_lettered("pending"))
            .timeout(15_000)
            .verify();
        assert!(
            result.is_proven(),
            "every group joins/dead-letters before quiescence -> Proven\n{}",
            result.report
        );
    }

    #[test]
    fn joined_or_dead_lettered_violated_on_non_nu_net() {
        if !z3_available() {
            eprintln!("skipping joined_or_dead_lettered_violated_*: z3 binary not on PATH");
            return;
        }
        // A stranded `pending` token: `leak` produces into `pending` but nothing
        // consumes it, so the quiescent marking still holds a pending token ->
        // Violated.
        let start = Place::<()>::new("start");
        let pending = Place::<()>::new("pending");
        let leak = Transition::builder("leak")
            .input(one(&start))
            .output(out_place(&pending))
            .action(fork())
            .build();
        let net = PetriNet::builder("pending_strands").transition(leak).build();

        // Explicit [VER-017] opt-out: this test exercises the SMT pipeline, which the
        // enumeration route would otherwise short-circuit before a solver ran.
        let result = SmtVerifier::for_net(&net)
            .enumeration_max_classes(0)
            .initial_marking(MarkingStateBuilder::new().tokens("start", 1).build())
            .property(SmtProperty::joined_or_dead_lettered("pending"))
            .timeout(15_000)
            .verify();
        assert!(
            result.is_violated(),
            "a stranded pending token at quiescence -> Violated\n{}",
            result.report
        );
    }

    // === NU-050 #1: name-coloured exact ν-verification (Stage 6b, Route A) ===
    // The flat encoder over-approximates ν-join name equality (name-blind). The
    // bounded name-coloured encoding (k colour slots) decides it exactly: a join
    // fires only on same-coloured tokens, so a counterexample requiring two
    // distinct names to be equal is eliminated. These tests pin that on Z3.

    /// Two INDEPENDENT mints feed one join: `forkA` mints a name into `branchA`,
    /// `forkB` mints a *different* name into `branchB`. Their names can never be
    /// equal, so the join can never correlate them and `merged` is unreachable.
    /// The name-blind over-approximation would (wrongly) fire the join — exactly
    /// the spurious "two distinct names are equal" counterexample NU-050 #1 kills.
    fn nu_distinct_mints_net() -> PetriNet {
        use libpetri_core::match_spec::MatchSpec;
        use libpetri_core::name::NameId;

        let source_a = Place::<()>::new("sourceA");
        let source_b = Place::<()>::new("sourceB");
        let budget = Place::<()>::new("budget");
        let a = Place::<String>::new("branchA");
        let b = Place::<String>::new("branchB");
        let merged = Place::<String>::new("merged");

        let fork_a = Transition::builder("forkA")
            .input(one(&source_a))
            .input(one(&budget))
            .output(out_place(&a))
            .action(fork())
            .build();
        let fork_b = Transition::builder("forkB")
            .input(one(&source_b))
            .input(one(&budget))
            .output(out_place(&b))
            .action(fork())
            .build();
        let join = Transition::builder("join")
            .input(one(&a))
            .input(one(&b))
            .match_spec(
                MatchSpec::builder()
                    .key(&a, |s: &String| NameId::new(s.clone()))
                    .key(&b, |s: &String| NameId::new(s.clone()))
                    .build(),
            )
            .output(out_place(&merged))
            .action(fork())
            .build();

        PetriNet::builder("nu_distinct_mints")
            .transitions([fork_a, fork_b, join])
            .build()
    }

    #[test]
    fn nu_distinct_mints_never_join_merged_unreachable() {
        if !z3_available() {
            eprintln!("skipping nu_distinct_mints_*: z3 binary not on PATH");
            return;
        }
        // NU-050 #1: distinct-mint names can never join -> `merged` unreachable.
        // The name-blind over-approximation would report this Violated (spurious);
        // the name-coloured encoding proves it.
        let net = nu_distinct_mints_net();
        let result = SmtVerifier::for_net(&net)
            .initial_marking(
                MarkingStateBuilder::new()
                    .tokens("sourceA", 1)
                    .tokens("sourceB", 1)
                    .tokens("budget", 2)
                    .build(),
            )
            .property(SmtProperty::unreachable(vec!["merged".into()]))
            .budget_place("budget")
            .timeout(15_000)
            .verify();
        assert!(
            result.is_proven(),
            "distinct-mint names can never correlate -> merged unreachable -> Proven\n{}",
            result.report
        );
        assert!(
            result.report.contains("name-coloured"),
            "must use the exact name-coloured encoding\n{}",
            result.report
        );
    }

    #[test]
    fn nu_same_mint_can_join_merged_reachable() {
        if !z3_available() {
            eprintln!("skipping nu_same_mint_*: z3 binary not on PATH");
            return;
        }
        // Companion (non-vacuity): the SAME-mint scatter-gather stamps both
        // branches with one name, so the join CAN fire and `merged` IS reachable.
        // The colouring tracks real reachability — Unreachable(merged) is Violated.
        let net = nu_scatter_gather_net();
        let result = SmtVerifier::for_net(&net)
            .initial_marking(nu_initial_marking(2))
            .property(SmtProperty::unreachable(vec!["merged".into()]))
            .budget_place("budget")
            .timeout(15_000)
            .verify();
        assert!(
            result.is_violated(),
            "same-mint siblings can join -> merged reachable -> Violated\n{}",
            result.report
        );
    }

    // === NU-051: EXTENDED coloured-consumer fragment (drain/relay + carrier co-mint) ===
    // The name-aware SCG decides DeadlockFree exactly, so these route through
    // Route B without ever touching the z3 binary.

    /// A `fork` co-mints one fresh name into `branchA`, `branchB`, and the
    /// declared carrier `stray`; the `join` correlates the branches into `merged`
    /// (a sink), leaving `stray`; the optional `drain` dead-letters the leftover
    /// `stray` into `deadletter` (a sink). Without the drain, `stray` is stranded
    /// at quiescence — a genuine stall.
    fn comint_carrier_drain_net(with_drain: bool) -> PetriNet {
        use libpetri_core::match_spec::MatchSpec;
        use libpetri_core::name::NameId;
        use libpetri_core::output::and;

        let source = Place::<()>::new("source");
        let a = Place::<String>::new("branchA");
        let b = Place::<String>::new("branchB");
        let stray = Place::<String>::new("stray");
        let merged = Place::<String>::new("merged");
        let dl = Place::<()>::new("deadletter");

        let t_fork = Transition::builder("fork")
            .input(one(&source))
            .output(and(vec![out_place(&a), out_place(&b), out_place(&stray)]))
            .action(fork())
            .build();
        let join = Transition::builder("join")
            .input(one(&a))
            .input(one(&b))
            .match_spec(
                MatchSpec::builder()
                    .key(&a, |s: &String| NameId::new(s.clone()))
                    .key(&b, |s: &String| NameId::new(s.clone()))
                    .build(),
            )
            .output(out_place(&merged))
            .action(fork())
            .build();

        let mut builder = PetriNet::builder("comint_carrier_drain").transitions([t_fork, join]);
        if with_drain {
            let drain = Transition::builder("drain")
                .input(one(&stray))
                .output(out_place(&dl))
                .action(fork())
                .build();
            builder = builder.transition(drain);
        }
        builder.build()
    }

    #[test]
    fn extended_deadlock_free_proven_with_drain_via_route_b() {
        // With the drain, the only quiescent marking is {merged, deadletter}, both
        // declared sinks → no stall → PROVEN. Decided by Route B EXTENDED (no z3).
        let net = comint_carrier_drain_net(true);
        let result = SmtVerifier::for_net(&net)
            .mint_transition("fork")
            .initial_marking(MarkingStateBuilder::new().tokens("source", 1).build())
            .property(SmtProperty::DeadlockFree)
            .sink_places(vec!["merged".into(), "deadletter".into()])
            .fragment_mode(FragmentMode::Extended)
            .carrier_place("stray")
            .verify();
        assert!(
            result.is_proven(),
            "the drain dead-letters the leftover carrier token → no stall → Proven\n{}",
            result.report
        );
        assert!(
            result.report.contains("Route B"),
            "the verdict must come from Route B (name-partition quotient), not the SMT path\n{}",
            result.report
        );
    }

    #[test]
    fn extended_deadlock_free_violated_without_drain_via_route_b() {
        // Remove the drain: after the join, `stray` is stranded at quiescence
        // ({merged, stray}, and `stray` is not a sink) → a genuine stall → VIOLATED.
        let net = comint_carrier_drain_net(false);
        let result = SmtVerifier::for_net(&net)
            .mint_transition("fork")
            .initial_marking(MarkingStateBuilder::new().tokens("source", 1).build())
            .property(SmtProperty::DeadlockFree)
            .sink_places(vec!["merged".into(), "deadletter".into()])
            .fragment_mode(FragmentMode::Extended)
            .carrier_place("stray")
            .verify();
        assert!(
            result.is_violated(),
            "without the drain the carrier token strands at quiescence → Violated\n{}",
            result.report
        );
        assert!(
            result.report.contains("Route B"),
            "the verdict must come from Route B\n{}",
            result.report
        );
    }

    #[test]
    fn extended_unknown_on_unknown_carrier_place() {
        // A mistyped carrier name must surface as Unknown naming the place — never
        // a silent fall-back to a confident (possibly false) verdict.
        let net = comint_carrier_drain_net(true);
        let result = SmtVerifier::for_net(&net)
            .initial_marking(MarkingStateBuilder::new().tokens("source", 1).build())
            .property(SmtProperty::DeadlockFree)
            .sink_places(vec!["merged".into(), "deadletter".into()])
            .fragment_mode(FragmentMode::Extended)
            .carrier_place("nonExistent")
            .verify();
        match &result.verdict {
            Verdict::Unknown { reason } => assert!(
                reason.contains("nonExistent"),
                "reason must name the offending carrier: {reason}\n{}",
                result.report
            ),
            other => panic!("expected Unknown on unknown carrier, got {other:?}\n{}", result.report),
        }
    }

    // === C3: abstract counterexample replay ===

    /// Default-on happy path: a genuinely violated flat-path fixture decodes
    /// ground `Reachable` states from the z3 refutation proof and the
    /// abstract replay confirms the chain — verdict stays Violated,
    /// `counterexample_confirmed` set, trace re-emitted in replay order
    /// (M0 first, violating state last).
    #[test]
    fn violated_counterexample_confirmed_by_replay() {
        if !z3_available() {
            eprintln!("skipping violated_counterexample_confirmed_*: z3 binary not on PATH");
            return;
        }
        let net = cert_cycle_net();
        // Explicit [VER-017] opt-out: this test exercises the SMT pipeline, which the
        // enumeration route would otherwise short-circuit before a solver ran.
        let result = SmtVerifier::for_net(&net)
            .enumeration_max_classes(0)
            // The replay reads Spacer's refutation; the phases of VER-018/019/025 would
            // find this counterexample first, by a search of their own.
            .state_equation_phase(false)
            .firing_bound(false)
            .witness_depth(0)
            .initial_marking(MarkingStateBuilder::new().tokens("p1", 3).build())
            .property(SmtProperty::place_bound("p2", 2))
            .timeout(15_000)
            .verify();
        assert!(result.is_violated(), "{}", result.report);
        assert_eq!(
            result.counterexample_confirmed,
            Some(true),
            "the genuine CEX must replay\n{}",
            result.report
        );
        assert!(
            result.report.contains("Counterexample replay: CONFIRMED"),
            "{}",
            result.report
        );
        let trace = &result.counterexample_trace;
        assert!(!trace.is_empty(), "replay must re-emit the trace");
        assert_eq!(trace[0].count("p1"), 3, "trace starts at M0\n{}", result.report);
        assert!(
            trace.last().unwrap().count("p2") > 2,
            "trace ends in a violating state\n{}",
            result.report
        );
        assert_eq!(
            result.counterexample_transitions.len(),
            trace.len() - 1,
            "one step label between consecutive states"
        );
    }

    /// C4: an exhausted SEGMENT budget (test seam: M0 alone, Bad six steps
    /// away — twice the budget) is an absence of evidence. The Violated
    /// verdict stands, unconfirmed, with the exhaustion named in the report.
    #[test]
    fn segment_budget_exhaustion_keeps_violated_unconfirmed() {
        if !z3_available() {
            eprintln!("skipping segment_budget_exhaustion_*: z3 binary not on PATH");
            return;
        }
        let net = cert_cycle_net();
        // Explicit [VER-017] opt-out: this test exercises the SMT pipeline, which the
        // enumeration route would otherwise short-circuit before a solver ran.
        let result = SmtVerifier::for_net(&net)
            .enumeration_max_classes(0)
            // The replay reads Spacer's refutation; the phases of VER-018/019/025 would
            // find this counterexample first, by a search of their own.
            .state_equation_phase(false)
            .firing_bound(false)
            .witness_depth(0)
            .initial_marking(MarkingStateBuilder::new().tokens("p1", 6).build())
            .property(SmtProperty::place_bound("p2", 5))
            // flat place order is sorted: [p1, p2] — this is M0 and nothing else.
            .replay_state_set_override(vec![vec![6, 0]])
            .timeout(15_000)
            .verify();
        assert!(result.is_violated(), "{}", result.report);
        assert_eq!(result.counterexample_confirmed, Some(false));
        assert!(
            result.report.contains("search budget exhausted (segment budget"),
            "the report must name the exhausted budget\n{}",
            result.report
        );
    }

    /// V4: an exhausted NODE budget likewise leaves the verdict alone. The
    /// seam shrinks the budget to 1, so the search dies at the anchor node.
    #[test]
    fn node_budget_exhaustion_keeps_violated_unconfirmed() {
        if !z3_available() {
            eprintln!("skipping node_budget_exhaustion_*: z3 binary not on PATH");
            return;
        }
        let net = cert_cycle_net();
        // Explicit [VER-017] opt-out: this test exercises the SMT pipeline, which the
        // enumeration route would otherwise short-circuit before a solver ran.
        let result = SmtVerifier::for_net(&net)
            .enumeration_max_classes(0)
            // The replay reads Spacer's refutation; the phases of VER-018/019/025 would
            // find this counterexample first, by a search of their own.
            .state_equation_phase(false)
            .firing_bound(false)
            .witness_depth(0)
            .initial_marking(MarkingStateBuilder::new().tokens("p1", 3).build())
            .property(SmtProperty::place_bound("p2", 2))
            .replay_node_budget(1)
            .timeout(15_000)
            .verify();
        assert!(result.is_violated(), "{}", result.report);
        assert_eq!(result.counterexample_confirmed, Some(false));
        assert!(
            result
                .report
                .contains("search budget exhausted (search node budget of 1 exhausted)"),
            "the report must name the exhausted budget\n{}",
            result.report
        );
    }

    /// C4: a decoded set without M0 cannot anchor a search, so no search runs
    /// — that says nothing about the net, and the verdict must survive it.
    #[test]
    fn state_set_missing_initial_marking_keeps_violated() {
        if !z3_available() {
            eprintln!("skipping state_set_missing_initial_*: z3 binary not on PATH");
            return;
        }
        let net = cert_cycle_net();
        // Explicit [VER-017] opt-out: this test exercises the SMT pipeline, which the
        // enumeration route would otherwise short-circuit before a solver ran.
        let result = SmtVerifier::for_net(&net)
            .enumeration_max_classes(0)
            // The replay reads Spacer's refutation; the phases of VER-018/019/025 would
            // find this counterexample first, by a search of their own.
            .state_equation_phase(false)
            .firing_bound(false)
            .witness_depth(0)
            .initial_marking(MarkingStateBuilder::new().tokens("p1", 3).build())
            .property(SmtProperty::place_bound("p2", 2))
            .replay_state_set_override(vec![vec![2, 1], vec![0, 3]])
            .timeout(15_000)
            .verify();
        assert!(result.is_violated(), "{}", result.report);
        assert_eq!(result.counterexample_confirmed, Some(false));
        assert!(
            result
                .report
                .contains("the decoded state set does not contain M0"),
            "{}",
            result.report
        );
    }

    /// Decode-nothing is NOT a downgrade (mass-downgrading real verdicts
    /// would regress the suite): Violated stands, unconfirmed, with a note.
    #[test]
    fn empty_decode_keeps_violated_unconfirmed() {
        if !z3_available() {
            eprintln!("skipping empty_decode_keeps_*: z3 binary not on PATH");
            return;
        }
        let net = cert_cycle_net();
        // Explicit [VER-017] opt-out: this test exercises the SMT pipeline, which the
        // enumeration route would otherwise short-circuit before a solver ran.
        let result = SmtVerifier::for_net(&net)
            .enumeration_max_classes(0)
            // The replay reads Spacer's refutation; the phases of VER-018/019/025 would
            // find this counterexample first, by a search of their own.
            .state_equation_phase(false)
            .firing_bound(false)
            .witness_depth(0)
            .initial_marking(MarkingStateBuilder::new().tokens("p1", 3).build())
            .property(SmtProperty::place_bound("p2", 2))
            .replay_state_set_override(Vec::new())
            .timeout(15_000)
            .verify();
        assert!(result.is_violated(), "{}", result.report);
        assert_eq!(result.counterexample_confirmed, Some(false));
        assert!(
            result
                .report
                .contains("no ground Reachable states in the z3 proof"),
            "{}",
            result.report
        );
    }

    /// Opt-out: `.counterexample_replay(false)` skips proof emission and
    /// replay entirely — verdict untouched, no replay lines.
    #[test]
    fn counterexample_replay_opt_out() {
        if !z3_available() {
            eprintln!("skipping counterexample_replay_opt_out_*: z3 binary not on PATH");
            return;
        }
        let net = cert_cycle_net();
        // Explicit [VER-017] opt-out: this test exercises the SMT pipeline, which the
        // enumeration route would otherwise short-circuit before a solver ran.
        let result = SmtVerifier::for_net(&net)
            .enumeration_max_classes(0)
            // The replay reads Spacer's refutation; the phases of VER-018/019/025 would
            // find this counterexample first, by a search of their own.
            .state_equation_phase(false)
            .firing_bound(false)
            .witness_depth(0)
            .initial_marking(MarkingStateBuilder::new().tokens("p1", 3).build())
            .property(SmtProperty::place_bound("p2", 2))
            .counterexample_replay(false)
            .timeout(15_000)
            .verify();
        assert!(result.is_violated(), "{}", result.report);
        assert_eq!(
            result.counterexample_confirmed, None,
            "the replay did not apply (C1)"
        );
        assert!(
            !result.report.contains("Counterexample replay"),
            "opt-out must not run or mention the replay\n{}",
            result.report
        );
    }

    /// Replay across an env-injection step (VER-006): the confirmed chain
    /// includes an `inject(...)` label.
    #[test]
    fn replay_confirms_env_injection_counterexample() {
        if !z3_available() {
            eprintln!("skipping replay_confirms_env_*: z3 binary not on PATH");
            return;
        }
        let result = SmtVerifier::for_net(&env_source_net())
            .environment_places(vec!["IN".into()])
            .environment_mode(EnvironmentAnalysisMode::AlwaysAvailable)
            .property(SmtProperty::place_bound("OUT", 0))
            // The replay of the fixpoint query's refutation is under test; the witness
            // phase of VER-025 would find this run first, by a search of its own.
            .witness_depth(0)
            .timeout(15_000)
            .verify();
        assert!(result.is_violated(), "{}", result.report);
        assert_eq!(
            result.counterexample_confirmed,
            Some(true),
            "the injection CEX must replay\n{}",
            result.report
        );
        assert!(
            result
                .counterexample_transitions
                .iter()
                .any(|label| label == "inject(IN)"),
            "the chain must step through env injection: {:?}\n{}",
            result.counterexample_transitions,
            result.report
        );
    }

    /// The report must stay readable: a Spacer refutation proof runs to
    /// megabytes, so a raw block is kept head-and-tail with an elision marker.
    #[test]
    fn long_report_blocks_are_elided() {
        let mut report = String::new();
        let text: String = (0..200).map(|i| format!("line{i}\n")).collect();
        append_elided(&mut report, "    ", &text);
        assert!(report.contains("    line0\n") && report.contains("    line19\n"));
        assert!(!report.contains("    line20\n"), "{report}");
        assert!(report.contains("    … 175 line(s) elided …\n"), "{report}");
        assert!(report.contains("    line199\n"), "{report}");
        assert_eq!(report.lines().count(), 26);

        // Short blocks pass through untouched.
        let mut short = String::new();
        append_elided(&mut short, "  ", "a\nb\n");
        assert_eq!(short, "  a\n  b\n");
    }

    /// A coloured/ν `Proven` gets no certificate check (different variable
    /// layout) — the report says so rather than staying silent (C2).
    #[test]
    fn coloured_path_reports_certificate_not_applicable() {
        if !z3_available() {
            eprintln!("skipping coloured_path_reports_*: z3 binary not on PATH");
            return;
        }
        let net = nu_scatter_gather_net();
        let result = SmtVerifier::for_net(&net)
            .initial_marking(nu_initial_marking(2))
            .property(SmtProperty::branch_place_bound("budget", 2))
            .budget_place("budget")
            // The [VER-015] linear bound would prove it first, before the coloured query.
            .linear_bound(false)
            .timeout(15_000)
            .verify();
        assert!(result.is_proven(), "{}", result.report);
        assert!(
            result
                .report
                .contains("  Certificate check: not applicable (name-coloured encoding)"),
            "{}",
            result.report
        );
        assert_eq!(result.counterexample_confirmed, None);
    }

    /// A structural proof returns before any solver runs; it must say so too.
    #[test]
    fn structural_proof_reports_certificate_not_applicable() {
        let p1 = Place::<i32>::new("p1");
        let p2 = Place::<i32>::new("p2");
        let t1 = Transition::builder("t1")
            .input(one(&p1))
            .output(out_place(&p2))
            .action(fork())
            .build();
        let t2 = Transition::builder("t2")
            .input(one(&p2))
            .output(out_place(&p1))
            .action(fork())
            .build();
        let net = PetriNet::builder("cycle").transitions([t1, t2]).build();
        // Explicit [VER-017] opt-out: this test exercises the SMT pipeline, which the
        // enumeration route would otherwise short-circuit before a solver ran.
        let result = SmtVerifier::for_net(&net)
            .enumeration_max_classes(0)
            .initial_marking(MarkingStateBuilder::new().tokens("p1", 1).build())
            .property(SmtProperty::DeadlockFree)
            .verify();
        assert!(result.is_proven(), "{}", result.report);
        assert!(
            result
                .report
                .contains("  Certificate check: not applicable (structural proof)"),
            "{}",
            result.report
        );
        assert_eq!(result.counterexample_confirmed, None);
    }

    // === Conditional sinks ([VER-014]) ===

    /// p0(1) → t → AND(a, b); a → ta → XOR(done | halt); b → tb → done unless
    /// `halt` is marked. Reachable quiescent markings: {done:2}, {halt:1, done:1},
    /// {halt:1, b:1} — the last is the designed terminal a plain sink declaration
    /// cannot excuse: `b` holds pending work the halt legitimately stopped.
    fn halt_net() -> PetriNet {
        use libpetri_core::arc::inhibitor;
        use libpetri_core::output::{and, xor};
        let p0 = Place::<i32>::new("p0");
        let a = Place::<i32>::new("a");
        let b = Place::<i32>::new("b");
        let done = Place::<i32>::new("done");
        let halt = Place::<i32>::new("halt");
        let t = Transition::builder("t")
            .input(one(&p0))
            .output(and(vec![out_place(&a), out_place(&b)]))
            .action(fork())
            .build();
        let ta = Transition::builder("ta")
            .input(one(&a))
            .output(xor(vec![out_place(&done), out_place(&halt)]))
            .action(fork())
            .build();
        let tb = Transition::builder("tb")
            .input(one(&b))
            .inhibitor(inhibitor(&halt))
            .output(out_place(&done))
            .action(fork())
            .build();
        PetriNet::builder("haltNet").transitions([t, ta, tb]).build()
    }

    /// p0(1) → t01 → p1 → t12 → p2: quiescent at {p2:1}, with `p0` consumed.
    fn dead_end_chain_net() -> PetriNet {
        let p0 = Place::<i32>::new("p0");
        let p1 = Place::<i32>::new("p1");
        let p2 = Place::<i32>::new("p2");
        let t01 = Transition::builder("t01").input(one(&p0)).output(out_place(&p1)).action(fork()).build();
        let t12 = Transition::builder("t12").input(one(&p1)).output(out_place(&p2)).action(fork()).build();
        PetriNet::builder("deadEndChain").transitions([t01, t12]).build()
    }

    /// The `nuMixedTerminal` fixture: `fork` co-mints one fresh name into
    /// `branchA` + `branchB`; the matched `join` produces `done` + `stuck`, so the
    /// only quiescent marking is {done:1, stuck:1}.
    fn nu_mixed_terminal_net() -> PetriNet {
        use libpetri_core::match_spec::MatchSpec;
        use libpetri_core::name::NameId;
        use libpetri_core::output::and;
        let source = Place::<()>::new("source");
        let a = Place::<String>::new("branchA");
        let b = Place::<String>::new("branchB");
        let done = Place::<i32>::new("done");
        let stuck = Place::<i32>::new("stuck");
        let t_fork = Transition::builder("fork")
            .input(one(&source))
            .output(and(vec![out_place(&a), out_place(&b)]))
            .action(fork())
            .build();
        let t_join = Transition::builder("join")
            .input(one(&a))
            .input(one(&b))
            .match_spec(
                MatchSpec::builder()
                    .key(&a, |s: &String| NameId::new(s.clone()))
                    .key(&b, |s: &String| NameId::new(s.clone()))
                    .build(),
            )
            .output(and(vec![out_place(&done), out_place(&stuck)]))
            .action(fork())
            .build();
        PetriNet::builder("nuMixedTerminal").transitions([t_fork, t_join]).build()
    }

    /// Declarations accumulate per marker, dedupe places, and keep declaration
    /// order — the order the `Property:` line renders.
    #[test]
    fn conditional_sinks_accumulate_per_marker_in_declaration_order() {
        let net = halt_net();
        let verifier = SmtVerifier::for_net(&net)
            .sink_places(["done".to_string()])
            .sink_places_when("halt", ["b".to_string()])
            .sink_places_when("pause", Vec::new())
            .sink_places_when("halt", ["a".to_string(), "b".to_string()]);
        assert_eq!(
            verifier.conditional_sinks,
            vec![
                ConditionalSinks {
                    marker: "halt".to_string(),
                    places: vec!["b".to_string(), "a".to_string()],
                },
                ConditionalSinks {
                    marker: "pause".to_string(),
                    places: Vec::new(),
                },
            ]
        );
        assert_eq!(
            describe_sinks(&verifier.sink_places, &verifier.conditional_sinks).as_deref(),
            Some("sinks: done; when halt: b, a; when pause")
        );
    }

    /// [VER-014] test derivation: a halt that strands pending work is a violation
    /// until the work is excused under the halt; `TerminatesAtSink` ignores the
    /// declaration.
    #[test]
    fn conditional_sinks_excuse_pending_work_under_the_halt_marker() {
        if !z3_available() {
            eprintln!("skipping conditional_sinks_excuse_*: z3 binary not on PATH");
            return;
        }
        let net = halt_net();
        // Explicit [VER-017] opt-out: this test exercises the SMT pipeline, which the
        // enumeration route would otherwise short-circuit before a solver ran.
        let base = || {
            SmtVerifier::for_net(&net)
                .enumeration_max_classes(0)
                .initial_marking(MarkingStateBuilder::new().tokens("p0", 1).build())
                .property(SmtProperty::DeadlockFree)
                .sink_places(["done".to_string()])
                .timeout(30_000)
        };

        let plain = base().verify();
        assert!(plain.is_violated(), "{}", plain.report);
        assert_eq!(plain.counterexample_confirmed, Some(true), "{}", plain.report);
        let witness = plain.counterexample_trace.last().expect("a replayed trace");
        assert_eq!(witness.count("halt"), 1, "{}", plain.report);

        // The marker alone: halt is at rest, b is still stranded under it.
        let marker_only = base().sink_places_when("halt", Vec::new()).verify();
        assert!(marker_only.is_violated(), "{}", marker_only.report);
        let witness = marker_only.counterexample_trace.last().expect("a replayed trace");
        assert_eq!(witness.count("b"), 1, "{}", marker_only.report);

        // b may rest while halted: nothing is stranded in any quiescent marking.
        let excused = base().sink_places_when("halt", ["b".to_string()]).verify();
        assert!(excused.is_proven(), "{}", excused.report);
        assert!(
            excused.report.contains("Property: Deadlock-freedom (sinks: done; when halt: b)\n"),
            "{}",
            excused.report
        );

        // TerminatesAtSink reads only the unconditional sinks: {halt:1, b:1} marks none.
        let reaches = base()
            .property(SmtProperty::TerminatesAtSink)
            .sink_places_when("halt", ["b".to_string()])
            .verify();
        assert!(reaches.is_violated(), "{}", reaches.report);
    }

    /// [VER-014] AC2 / AC3 on the dead-end chain: a marker that is unmarked at
    /// quiescence excuses nothing; a place as its own marker is a designed terminal.
    #[test]
    fn conditional_sinks_unmarked_marker_excuses_nothing() {
        if !z3_available() {
            eprintln!("skipping conditional_sinks_unmarked_*: z3 binary not on PATH");
            return;
        }
        let net = dead_end_chain_net();
        // Explicit [VER-017] opt-out: this test exercises the SMT pipeline, which the
        // enumeration route would otherwise short-circuit before a solver ran.
        let base = || {
            SmtVerifier::for_net(&net)
                .enumeration_max_classes(0)
                .initial_marking(MarkingStateBuilder::new().tokens("p0", 1).build())
                .property(SmtProperty::DeadlockFree)
                .timeout(30_000)
        };
        // p0 is empty by the time the chain quiesces at {p2:1}.
        let unmarked = base().sink_places_when("p0", ["p2".to_string()]).verify();
        assert!(unmarked.is_violated(), "{}", unmarked.report);
        assert_eq!(unmarked.counterexample_confirmed, Some(true), "{}", unmarked.report);
        // p2 as its own marker: the resting token is the designed terminal.
        let marker = base().sink_places_when("p2", Vec::new()).verify();
        assert!(marker.is_proven(), "{}", marker.report);
        assert!(
            marker.report.contains("Property: Deadlock-freedom (when p2)\n"),
            "{}",
            marker.report
        );
    }

    /// [VER-014] AC5: Route B decides the same rest set as the encoders. No solver
    /// is involved — the name-partition graph answers before Phase 4.
    #[test]
    fn conditional_sinks_route_b_reads_the_same_rest_set() {
        let net = nu_mixed_terminal_net();
        let base = || {
            SmtVerifier::for_net(&net)
                .mint_transition("fork")
                .initial_marking(MarkingStateBuilder::new().tokens("source", 1).build())
                .property(SmtProperty::DeadlockFree)
                .sink_places(["done".to_string()])
        };
        let route_b = "ν-net Route B: name-aware state-class graph (NU-050)";
        // {done:1, stuck:1} strands `stuck` with `done` a plain sink.
        let plain = base().verify();
        assert!(plain.report.contains(route_b), "{}", plain.report);
        assert!(plain.is_violated(), "{}", plain.report);
        // ... and rests once `stuck` may rest while `done` is marked.
        let excused = base().sink_places_when("done", ["stuck".to_string()]).verify();
        assert!(excused.report.contains(route_b), "{}", excused.report);
        assert!(excused.is_proven(), "{}", excused.report);
        assert!(
            excused
                .report
                .contains("Property: Deadlock-freedom (sinks: done; when done: stuck)\n"),
            "{}",
            excused.report
        );
    }

    // === Linear state-equation bound ([VER-015]) ===

    /// A fork that may halt instead: p0(1) → f → AND(a, b) | halt; a → ga → ra;
    /// b → gb → rb; join: ra + rb → done. `{ra, rb, halt}` is unreachable — a halt
    /// consumes the token that would have fed both arms — and no EQUALITY law says
    /// so (the halt branch turns 2 units into 1), so the null-space basis cannot
    /// exclude it. The decreasing law 2·p0 + a + b + ra + rb + halt + 2·done ≤ 2
    /// does: the target needs 3.
    fn fork_or_halt_net() -> PetriNet {
        use libpetri_core::output::{and, xor};
        let p0 = Place::<i32>::new("p0");
        let a = Place::<i32>::new("a");
        let b = Place::<i32>::new("b");
        let ra = Place::<i32>::new("ra");
        let rb = Place::<i32>::new("rb");
        let halt = Place::<i32>::new("halt");
        let done = Place::<i32>::new("done");
        let f = Transition::builder("f")
            .input(one(&p0))
            .output(xor(vec![and(vec![out_place(&a), out_place(&b)]), out_place(&halt)]))
            .action(fork())
            .build();
        let ga = Transition::builder("ga").input(one(&a)).output(out_place(&ra)).action(fork()).build();
        let gb = Transition::builder("gb").input(one(&b)).output(out_place(&rb)).action(fork()).build();
        let join = Transition::builder("join")
            .input(one(&ra))
            .input(one(&rb))
            .output(out_place(&done))
            .action(fork())
            .build();
        PetriNet::builder("forkOrHalt").transitions([f, ga, gb, join]).build()
    }

    fn fork_or_halt_marking() -> MarkingState {
        MarkingStateBuilder::new().tokens("p0", 1).build()
    }

    fn fork_or_halt_targets() -> SmtProperty {
        SmtProperty::unreachable(vec!["halt".into(), "ra".into(), "rb".into()])
    }

    const BOUND_STATUS_LINE: &str =
        "  Status: bound excludes every violating marking (re-checked in exact integer arithmetic)\n";

    /// [VER-015] AC1: proven with method `structural`, without a fixpoint query,
    /// and the report names the bound and the demand.
    #[test]
    fn linear_bound_proves_an_unreachable_marking_structurally() {
        if !z3_available() {
            eprintln!("skipping linear_bound_proves_*: z3 binary not on PATH");
            return;
        }
        let net = fork_or_halt_net();
        // Explicit [VER-017] opt-out: this test exercises the SMT pipeline, which the
        // enumeration route would otherwise short-circuit before a solver ran.
        let result = SmtVerifier::for_net(&net)
            .enumeration_max_classes(0)
            .initial_marking(fork_or_halt_marking())
            .property(fork_or_halt_targets())
            .timeout(30_000)
            .verify();
        match &result.verdict {
            Verdict::Proven { method, inductive_invariant } => {
                assert_eq!(method, "structural", "{}", result.report);
                assert!(inductive_invariant.is_none());
            }
            other => panic!("expected a structural proof, got {other:?}\n{}", result.report),
        }
        // The solver is free to pick any separating weighting; the report names it
        // and the exact re-check vouched for it.
        let line = result
            .report
            .lines()
            .find(|l| l.starts_with("  Linear state-equation bound: ") && l.contains(" <= "))
            .unwrap_or_else(|| panic!("no bound line\n{}", result.report));
        assert!(
            line.contains("; violation needs ") && line.contains(" >= "),
            "{line}\n{}",
            result.report
        );
        assert!(result.report.contains(BOUND_STATUS_LINE), "{}", result.report);
        assert!(
            result.report.contains("  Certificate check: not applicable (structural proof)\n"),
            "{}",
            result.report
        );
        assert!(
            result.report.contains(
                "  Linear state-equation bound: y >= 0 with y.C <= 0 gives y.M <= y.M0 on every\n  \
                 reachable marking, and the violating markings exceed it (VER-015).\n"
            ),
            "{}",
            result.report
        );
        // No fixpoint query ran.
        assert!(!result.report.contains("Spacer SAT"), "{}", result.report);
        assert!(result.discovered_invariants.is_empty());
        assert_eq!(result.counterexample_confirmed, None);
    }

    /// [VER-015] AC2 / AC5: a reachable target hands over to the fixpoint query,
    /// which finds and replays the genuine violation.
    #[test]
    fn linear_bound_hands_over_when_no_bound_separates_a_reachable_target() {
        if !z3_available() {
            eprintln!("skipping linear_bound_hands_over_*: z3 binary not on PATH");
            return;
        }
        let net = fork_or_halt_net();
        // Explicit [VER-017] opt-out: this test exercises the SMT pipeline, which the
        // enumeration route would otherwise short-circuit before a solver ran.
        let result = SmtVerifier::for_net(&net)
            .enumeration_max_classes(0)
            .initial_marking(fork_or_halt_marking())
            .property(SmtProperty::mutual_exclusion(vec!["ra".into(), "rb".into()]))
            .timeout(30_000)
            .verify();
        assert!(result.is_violated(), "{}", result.report);
        assert!(
            result
                .report
                .contains("  Linear state-equation bound: none separates the violation\n"),
            "{}",
            result.report
        );
        assert!(!result.report.contains(BOUND_STATUS_LINE));
        assert_eq!(result.counterexample_confirmed, Some(true), "{}", result.report);
    }

    /// [VER-015] AC7: on an untimed net the bound runs ahead of the enumeration, so
    /// a property it separates spends no class budget.
    #[test]
    fn linear_bound_runs_ahead_of_the_enumeration() {
        if !z3_available() {
            eprintln!("skipping linear_bound_runs_ahead_*: z3 binary not on PATH");
            return;
        }
        let net = fork_or_halt_net();
        let result = SmtVerifier::for_net(&net)
            .initial_marking(fork_or_halt_marking())
            .property(fork_or_halt_targets())
            .timeout(30_000)
            .verify();
        assert!(result.is_proven(), "{}", result.report);
        assert_eq!(result.route, VerificationRoute::Structural, "{}", result.report);
        assert!(
            result
                .report
                .contains("Linear state-equation bound (VER-015), before the state-space enumeration:\n"),
            "{}",
            result.report
        );
        assert!(!result.report.contains("Bounded state-space enumeration"), "{}", result.report);
    }

    /// [VER-015] AC7: a property the bound does not separate is decided by the
    /// enumeration, and the run sends the bound query once.
    #[test]
    fn linear_bound_leaves_an_unseparated_property_to_the_enumeration() {
        if !z3_available() {
            eprintln!("skipping linear_bound_leaves_*: z3 binary not on PATH");
            return;
        }
        let net = fork_or_halt_net();
        let result = SmtVerifier::for_net(&net)
            .initial_marking(fork_or_halt_marking())
            .property(SmtProperty::mutual_exclusion(vec!["ra".into(), "rb".into()]))
            .timeout(30_000)
            .verify();
        assert!(result.is_violated(), "{}", result.report);
        assert_eq!(result.route, VerificationRoute::Enumeration, "{}", result.report);
        assert_eq!(
            result
                .report
                .matches("  Linear state-equation bound: none separates the violation\n")
                .count(),
            1,
            "{}",
            result.report
        );
    }

    /// `linear_bound(false)` forces the IC3/PDR path — for its certificate.
    #[test]
    fn linear_bound_disabled_forces_the_fixpoint_path() {
        if !z3_available() {
            eprintln!("skipping linear_bound_disabled_*: z3 binary not on PATH");
            return;
        }
        let net = fork_or_halt_net();
        // Explicit [VER-017] opt-out: this test exercises the SMT pipeline, which the
        // enumeration route would otherwise short-circuit before a solver ran.
        let result = SmtVerifier::for_net(&net)
            .enumeration_max_classes(0)
            .initial_marking(fork_or_halt_marking())
            .property(fork_or_halt_targets())
            .linear_bound(false)
            // The IC3/PDR path is under test; the phases of VER-018/019 would decide first.
            .state_equation_phase(false)
            .firing_bound(false)
            .timeout(30_000)
            .verify();
        match &result.verdict {
            Verdict::Proven { method, .. } => assert_eq!(method, "IC3/PDR", "{}", result.report),
            other => panic!("expected an IC3 proof, got {other:?}\n{}", result.report),
        }
        assert!(!result.report.contains("Linear state-equation bound"), "{}", result.report);
        assert!(result.report.contains(CERT_PASSED_LINE), "{}", result.report);
    }

    /// [VER-015] AC4: `encode_scripts()` reports the bound query exactly when
    /// `verify()` would send it.
    #[test]
    fn encode_scripts_reports_the_bound_query_for_reachability_safety_only() {
        let net = fork_or_halt_net();
        let scripts = SmtVerifier::for_net(&net)
            .initial_marking(fork_or_halt_marking())
            .property(fork_or_halt_targets())
            .encode_scripts();
        let bound = scripts.bound.expect("a reachability-safety property has a linear demand");
        assert!(bound.contains("(set-logic QF_LIA)"), "{bound}");
        assert_eq!(
            bound,
            linear_bound::encode_linear_bound(
                &net_flattener::flatten(&net),
                &fork_or_halt_marking(),
                &fork_or_halt_targets(),
                &[]
            )
            .unwrap()
        );
        assert!(!scripts.coloured);
        assert!(scripts.certificate.is_some());
        // A quiescence property has no linear demand.
        let none = SmtVerifier::for_net(&net)
            .initial_marking(fork_or_halt_marking())
            .property(SmtProperty::DeadlockFree)
            .encode_scripts();
        assert!(none.bound.is_none());
        // Disabled: verify() would not send it either.
        let disabled = SmtVerifier::for_net(&net)
            .initial_marking(fork_or_halt_marking())
            .property(fork_or_halt_targets())
            .linear_bound(false)
            .encode_scripts();
        assert!(disabled.bound.is_none());
    }

    // === State equation ([VER-016]) ===

    /// [VER-016] AC3 / AC4: a proven quiescence property keeps its verdict, passes
    /// the certificate check with the equation in the candidate, and the report
    /// names the counters.
    #[test]
    fn state_equation_proven_deadlock_freedom_passes_the_certificate_check() {
        if !z3_available() {
            eprintln!("skipping state_equation_proven_*: z3 binary not on PATH");
            return;
        }
        let net = fork_or_halt_net();
        // Explicit [VER-017] opt-out: this test exercises the SMT pipeline, which the
        // enumeration route would otherwise short-circuit before a solver ran.
        let result = SmtVerifier::for_net(&net)
            .enumeration_max_classes(0)
            .initial_marking(fork_or_halt_marking())
            .property(SmtProperty::DeadlockFree)
            .sink_places(["done".to_string(), "halt".to_string()])
            .state_equation(true)
            // The HORN encoding under test; the state-equation phase (VER-018) would decide first.
            .state_equation_phase(false)
            .firing_bound(false)
            .timeout(30_000)
            .verify();
        assert!(result.is_proven(), "{}", result.report);
        assert!(
            result
                .report
                .contains("  State equation: encoded over 5 firing counters (VER-016)\n"),
            "{}",
            result.report
        );
        assert!(result.report.contains(CERT_PASSED_LINE), "{}", result.report);
    }

    /// [VER-016] AC3: a genuine violation stays violated and its counterexample —
    /// decoded from the leading `P` arguments of each fact — replays.
    #[test]
    fn state_equation_violation_stays_violated_and_replays() {
        if !z3_available() {
            eprintln!("skipping state_equation_violation_*: z3 binary not on PATH");
            return;
        }
        let net = fork_or_halt_net();
        // Explicit [VER-017] opt-out: this test exercises the SMT pipeline, which the
        // enumeration route would otherwise short-circuit before a solver ran.
        let result = SmtVerifier::for_net(&net)
            .enumeration_max_classes(0)
            .initial_marking(fork_or_halt_marking())
            .property(SmtProperty::DeadlockFree)
            .sink_places(["done".to_string()])
            .state_equation(true)
            .state_equation_phase(false)
            .firing_bound(false)
            // The counter-carrying fixpoint encoding is under test; the witness phase of
            // VER-025 would find this run first.
            .witness_depth(0)
            .timeout(30_000)
            .verify();
        assert!(result.is_violated(), "{}", result.report);
        assert_eq!(result.counterexample_confirmed, Some(true), "{}", result.report);
        let last = result.counterexample_trace.last().expect("a replayed trace");
        assert_eq!(last.count("halt"), 1, "{}", result.report);
    }

    /// [VER-016] AC4: requested on the name-coloured path, the option does not
    /// apply and the report says so.
    #[test]
    fn state_equation_not_applied_on_the_name_coloured_path() {
        if !z3_available() {
            eprintln!("skipping state_equation_not_applied_*: z3 binary not on PATH");
            return;
        }
        let net = nu_scatter_gather_net();
        let result = SmtVerifier::for_net(&net)
            .initial_marking(nu_initial_marking(2))
            .property(SmtProperty::branch_place_bound("pending", 2))
            .budget_place("budget")
            .state_equation(true)
            // The [VER-015] linear bound would prove it first, before the coloured query.
            .linear_bound(false)
            .timeout(15_000)
            .verify();
        assert!(result.is_proven(), "{}", result.report);
        assert!(result.report.contains("name-coloured"), "{}", result.report);
        assert!(
            result
                .report
                .contains("  State equation: not applied (name-coloured encoding)\n"),
            "{}",
            result.report
        );
        assert!(!result.report.contains("Linear state-equation bound"), "{}", result.report);
    }

    /// [VER-016] AC1 / AC5: `encode_scripts()` reflects the option — counters in
    /// the HORN script, a `P + T` placeholder in the certificate script.
    #[test]
    fn state_equation_encode_scripts_reflects_the_option() {
        let net = fork_or_halt_net();
        let scripts = |on: bool| {
            SmtVerifier::for_net(&net)
                .initial_marking(fork_or_halt_marking())
                .property(SmtProperty::DeadlockFree)
                .sink_places(["done".to_string()])
                .state_equation(on)
                .encode_scripts()
        };
        let off = scripts(false);
        let on = scripts(true);
        assert!(!off.horn.contains("n0p"));
        assert!(on.horn.contains("n0p"));
        // 7 places + 5 flat transitions: the placeholder gains `x!7 .. x!11`.
        assert!(on.certificate.as_deref().unwrap().contains("(x!7 Int)"));
        assert!(!off.certificate.as_deref().unwrap().contains("(x!7 Int)"));
        assert!(on.certificate.as_deref().unwrap().contains("(declare-const n4p Int)"));
        assert!(on.bound.is_none() && off.bound.is_none());
    }

    // ---- [VER-007] semiflow computation and the `auto` setting ----

    /// A draining `all()` arc on a busy place: the H1 guard drops every law whose
    /// support touches it, which is the condition `Auto` exists for.
    fn draining_loop() -> (PetriNet, MarkingState) {
        let budget = Place::<i32>::new("budget");
        let queue = Place::<i32>::new("queue");
        let work = Place::<i32>::new("work");
        let sink = Place::<i32>::new("sink");
        let take = Transition::builder("take")
            .input(one(&budget))
            .input(all(&queue))
            .output(out_place(&work))
            .action(fork())
            .build();
        let done = Transition::builder("done")
            .input(one(&work))
            .output(and(vec![out_place(&budget), out_place(&sink)]))
            .action(fork())
            .build();
        let net = PetriNet::builder("drain")
            .transition(take)
            .transition(done)
            .build();
        let m0 = MarkingStateBuilder::new()
            .tokens("budget", 1)
            .tokens("queue", 2)
            .build();
        (net, m0)
    }

    /// A clean pipeline: nothing is dropped, so the union would add only cost.
    fn clean_chain() -> (PetriNet, MarkingState) {
        let a = Place::<i32>::new("a");
        let b = Place::<i32>::new("b");
        let c = Place::<i32>::new("c");
        let net = PetriNet::builder("clean")
            .transition(
                Transition::builder("t1")
                    .input(one(&a))
                    .output(out_place(&b))
                    .action(fork())
                    .build(),
            )
            .transition(
                Transition::builder("t2")
                    .input(one(&b))
                    .output(out_place(&c))
                    .action(fork())
                    .build(),
            )
            .build();
        (net, MarkingStateBuilder::new().tokens("a", 1).build())
    }

    /// [VER-007] AC2: with the option off the semiflows are not computed at all —
    /// observable because a net whose semiflows fail the H1 gate reports no
    /// `Dropped semiflow:` line until something asks for them.
    #[test]
    fn semiflows_are_not_computed_when_nothing_reads_them() {
        let (net, m0) = draining_loop();
        // Explicit [VER-017] opt-out: this test reads the Phase-3 report of the SMT
        // pipeline, which the enumeration route would short-circuit past.
        let build = |mode: SemiflowMode| {
            SmtVerifier::for_net(&net)
                .enumeration_max_classes(0)
                .initial_marking(m0.clone())
                .property(SmtProperty::place_bound("sink", 2))
                .semiflow_invariants(mode)
                .verify()
        };
        let off = build(SemiflowMode::Off);
        assert!(
            !off.report.contains("Dropped semiflow:"),
            "the enumeration must not run with the option off\n{}",
            off.report
        );
        let on = build(SemiflowMode::On);
        assert!(
            on.report.contains("Dropped semiflow:"),
            "the enumeration must run with the option on\n{}",
            on.report
        );
    }

    /// [VER-007] AC2 and [NU-053]: the coloured plan takes its slot bound from the
    /// linear program, so building it enumerates no semiflow. A draining loop whose
    /// semiflows fail the H1 gate sits beside the scatter-gather ν-net: the enumeration
    /// would report them as `Dropped semiflow:` lines, as the `On` run shows. With the
    /// option off the plan is built and no such line appears. The semiflow slot bound
    /// that preceded the linear program enumerated them here and wrote those lines.
    #[test]
    fn the_coloured_plan_enumerates_no_semiflows() {
        if !z3_available() {
            eprintln!("skipping the_coloured_plan_enumerates_no_semiflows: z3 binary not on PATH");
            return;
        }
        let loop_budget = Place::<i32>::new("loopBudget");
        let queue = Place::<i32>::new("queue");
        let work = Place::<i32>::new("work");
        let sink = Place::<i32>::new("sink");
        let take = Transition::builder("take")
            .input(one(&loop_budget))
            .input(all(&queue))
            .output(out_place(&work))
            .action(fork())
            .build();
        let done = Transition::builder("done")
            .input(one(&work))
            .output(libpetri_core::output::and(vec![out_place(&loop_budget), out_place(&sink)]))
            .action(fork())
            .build();
        let nu = nu_scatter_gather_net();
        let net = PetriNet::builder("drain_beside_scatter_gather")
            .transitions(nu.transitions().iter().cloned().chain([take, done]))
            .build();
        let run = |mode: SemiflowMode| {
            SmtVerifier::for_net(&net)
                .enumeration_max_classes(0)
                .linear_bound(false)
                .initial_marking(
                    MarkingStateBuilder::new()
                        .tokens("source", 3)
                        .tokens("budget", 2)
                        .tokens("loopBudget", 1)
                        .tokens("queue", 2)
                        .build(),
                )
                .property(SmtProperty::place_bound("merged", 3))
                .budget_place("budget")
                .semiflow_invariants(mode)
                .timeout(30_000)
                .verify()
        };
        let off = run(SemiflowMode::Off);
        assert!(off.report.contains("ν-encoding: name-coloured (colour-slot bound k=4;"), "{}", off.report);
        assert!(
            off.report.contains("  Colour-slot bound: LP optimum 4 over 5 places and 2 transitions, so k=4"),
            "{}",
            off.report
        );
        assert!(!off.report.contains("Dropped semiflow:"), "the plan must not enumerate semiflows\n{}", off.report);
        let on = run(SemiflowMode::On);
        assert!(on.report.contains("Dropped semiflow:"), "the net must have semiflows the gate drops\n{}", on.report);
        assert!(on.report.contains("ν-encoding: name-coloured (colour-slot bound k=4;"), "{}", on.report);
    }

    /// [VER-007] AC3: `Auto` says which way it went and why, and the union happens
    /// only when a law was dropped.
    #[test]
    fn semiflow_auto_unions_when_the_basis_lost_a_law() {
        let (net, m0) = draining_loop();
        // Explicit [VER-017] opt-out: as above, the Phase-3 report is the subject.
        let r = SmtVerifier::for_net(&net)
            .enumeration_max_classes(0)
            .initial_marking(m0)
            .property(SmtProperty::place_bound("sink", 2))
            .semiflow_invariants(SemiflowMode::Auto)
            .verify();
        assert!(r.report.contains("Strengthening.lean H1"), "{}", r.report);
        assert!(
            r.report
                .contains("  Semiflow union: ON (auto — the basis lost a law to the H1 guard)"),
            "{}",
            r.report
        );
        assert!(
            r.report.contains("  Semiflows encoded as invariants: "),
            "{}",
            r.report
        );
    }

    /// The other half of AC3: the "off" wording must say the skipped semiflows add
    /// no *constraint*, not that they would add nothing.
    #[test]
    fn semiflow_auto_skips_when_the_basis_is_complete() {
        let (net, m0) = clean_chain();
        // Explicit [VER-017] opt-out: as above.
        let r = SmtVerifier::for_net(&net)
            .enumeration_max_classes(0)
            .initial_marking(m0)
            .property(SmtProperty::place_bound("c", 1))
            .semiflow_invariants(SemiflowMode::Auto)
            .verify();
        assert!(!r.report.contains("Strengthening.lean H1"), "{}", r.report);
        assert!(
            r.report.contains(
                "  Semiflow union: off (auto — the basis is complete, so the semiflows would \
                 add no constraint the encoding does not already have; they may still differ \
                 in FORM)"
            ),
            "{}",
            r.report
        );
        assert!(
            !r.report.contains("Semiflows encoded as invariants:"),
            "{}",
            r.report
        );
    }

    /// [VER-013] AC1: `encode_scripts()` honours `Auto`, so the parity goldens pin
    /// the script the pipeline would actually send. It used to read `Auto` as `Off`,
    /// which under-reported the query on every net whose basis lost a law.
    ///
    /// `coloured_loop` is the net that makes the difference observable: its reset arc
    /// costs the basis a law to the H1 guard (so `Auto` under `verify()` DOES union —
    /// see `semiflow_auto_unions_when_the_basis_lost_a_law` for the report side) and
    /// the union changes the emitted script (`semiflows_reach_the_coloured_encoder`).
    /// `clean_chain` is the other half: a complete basis, where `Auto` declines and
    /// the script must match the `Off` one.
    #[test]
    fn encode_scripts_honours_semiflow_auto() {
        let net = coloured_loop();
        let off = coloured_scripts(&net, SemiflowMode::Off);
        let auto = coloured_scripts(&net, SemiflowMode::Auto);
        let on = coloured_scripts(&net, SemiflowMode::On);
        // A deficient basis: auto unions, so the script must be the strengthened one.
        assert_eq!(
            auto.horn, on.horn,
            "Auto must emit what the setting it CHOSE (On) emits"
        );
        assert_eq!(auto.certificate, on.certificate);
        assert_eq!(auto.bound, on.bound);
        // ... and this is a net where the option genuinely bites, so the equality
        // above is a decision rather than a coincidence.
        assert_ne!(
            on.horn, off.horn,
            "coloured_loop must be a net whose semiflow union changes the script"
        );

        // A complete basis: auto declines, so the script matches the off case.
        let (clean, m0) = clean_chain();
        let scripts = |mode: SemiflowMode| {
            SmtVerifier::for_net(&clean)
                .initial_marking(m0.clone())
                .property(SmtProperty::place_bound("c", 1))
                .semiflow_invariants(mode)
                .encode_scripts()
        };
        let clean_auto = scripts(SemiflowMode::Auto);
        let clean_off = scripts(SemiflowMode::Off);
        assert_eq!(clean_auto.horn, clean_off.horn);
        assert_eq!(clean_auto.certificate, clean_off.certificate);
        assert_eq!(clean_auto.bound, clean_off.bound);
    }

    /// AC3's last clause: the verdict never differs from whichever explicit
    /// setting `auto` chose.
    #[test]
    fn semiflow_auto_never_differs_from_the_explicit_settings() {
        if !z3_available() {
            eprintln!("skipping semiflow_auto_never_differs_*: z3 binary not on PATH");
            return;
        }
        for (net, m0, target) in [
            (draining_loop().0, draining_loop().1, "sink"),
            (clean_chain().0, clean_chain().1, "c"),
        ] {
            let mut seen: Vec<String> = Vec::new();
            for mode in [SemiflowMode::On, SemiflowMode::Off, SemiflowMode::Auto] {
                // Explicit [VER-017] opt-out: the point is that the three SEMIFLOW
                // settings agree on the solver path, so the route must not answer
                // all three before the option can matter.
                let r = SmtVerifier::for_net(&net)
                    .enumeration_max_classes(0)
                    .initial_marking(m0.clone())
                    .property(SmtProperty::place_bound(target, 2))
                    .semiflow_invariants(mode)
                    .timeout(30_000)
                    .verify();
                seen.push(format!("{:?}", std::mem::discriminant(&r.verdict)));
            }
            assert!(
                seen.windows(2).all(|w| w[0] == w[1]),
                "verdicts differed across semiflow modes on {}: {seen:?}",
                net.name()
            );
        }
    }

    // ---- [VER-006] AC6: a quiescence property on a net that never rests ----

    /// An open net never comes to rest, so a quiescence property there is
    /// vacuously true. The verdict is correct and says nothing; the report must
    /// say which.
    #[test]
    fn vacuous_quiescence_is_named_in_the_report() {
        let src = Place::<i32>::new("src");
        let inp = Place::<i32>::new("in");
        let done = Place::<i32>::new("done");
        let net = PetriNet::builder("open")
            .transition(
                Transition::builder("trigger")
                    .input(one(&src))
                    .output(out_place(&inp))
                    .action(fork())
                    .build(),
            )
            .transition(
                Transition::builder("step")
                    .input(one(&inp))
                    .output(out_place(&done))
                    .action(fork())
                    .build(),
            )
            .build();
        let result = SmtVerifier::for_net(&net)
            .initial_marking(MarkingStateBuilder::new().build())
            .property(SmtProperty::DeadlockFree)
            .sink_places(vec!["done".to_string()])
            .environment_places(vec!["src".to_string()])
            .environment_mode(EnvironmentAnalysisMode::AlwaysAvailable)
            .verify();
        assert!(
            result
                .report
                .contains("NOTE: no marking of this net can be quiescent"),
            "{}",
            result.report
        );
    }

    /// ... and says nothing of the kind for a closed net, whose quiescence is real.
    #[test]
    fn a_closed_net_carries_no_vacuity_note() {
        let (net, m0) = clean_chain();
        // Explicit [VER-017] opt-out: the note is a Phase-3 line of the SMT
        // pipeline, which the enumeration route would skip entirely.
        let result = SmtVerifier::for_net(&net)
            .enumeration_max_classes(0)
            .initial_marking(m0)
            .property(SmtProperty::DeadlockFree)
            .sink_places(vec!["c".to_string()])
            .verify();
        assert!(
            !result
                .report
                .contains("no marking of this net can be quiescent"),
            "{}",
            result.report
        );
    }

    // === VER-018 state-equation phase and VER-019 firing bound, end to end ===

    /// The join of a compiled workflow ([VER-018] test derivation): `route` sends data
    /// down one arm and an empty marker down the other; a data arm writes `hasdata` with
    /// its `ready`, an empty arm `ready` alone; `mergeStart` takes both readies with
    /// `all(hasdata)`, `mergeSkip` both readies under `inhibitor(hasdata)`. The marking
    /// equation admits `mergeSkip` firing after a data token arrived, stranding
    /// `hasdata`; only the inhibitor rules that out. `M0 = {start: 1}`.
    fn join_with_skip() -> PetriNet {
        use libpetri_core::arc::inhibitor;
        use libpetri_core::output::xor;
        let start = Place::<i32>::new("start");
        let a_data = Place::<i32>::new("aData");
        let a_empty = Place::<i32>::new("aEmpty");
        let b_data = Place::<i32>::new("bData");
        let b_empty = Place::<i32>::new("bEmpty");
        let hasdata = Place::<i32>::new("hasdata");
        let ready0 = Place::<i32>::new("ready0");
        let ready1 = Place::<i32>::new("ready1");
        let done = Place::<i32>::new("done");
        let skipped = Place::<i32>::new("skipped");
        let t = |name: &str| Transition::builder(name).action(fork());
        PetriNet::builder("joinWithSkip")
            .transitions([
                t("route")
                    .input(one(&start))
                    .output(xor(vec![
                        and(vec![out_place(&a_data), out_place(&b_empty)]),
                        and(vec![out_place(&a_empty), out_place(&b_data)]),
                    ]))
                    .build(),
                t("armAData")
                    .input(one(&a_data))
                    .output(and(vec![out_place(&hasdata), out_place(&ready0)]))
                    .build(),
                t("armAEmpty").input(one(&a_empty)).output(out_place(&ready0)).build(),
                t("armBData")
                    .input(one(&b_data))
                    .output(and(vec![out_place(&hasdata), out_place(&ready1)]))
                    .build(),
                t("armBEmpty").input(one(&b_empty)).output(out_place(&ready1)).build(),
                t("mergeStart")
                    .input(one(&ready0))
                    .input(one(&ready1))
                    .input(all(&hasdata))
                    .output(out_place(&done))
                    .build(),
                t("mergeSkip")
                    .input(one(&ready0))
                    .input(one(&ready1))
                    .inhibitor(inhibitor(&hasdata))
                    .output(out_place(&skipped))
                    .build(),
            ])
            .build()
    }

    fn join_verifier(net: &PetriNet) -> SmtVerifier<'_> {
        // Explicit [VER-017] opt-out: this test exercises the SMT pipeline, which the
        // enumeration route would otherwise short-circuit before a solver ran. The
        // phases are under test on the atomic net: `skip` inhibits the arms' output, so
        // the default would verify the arms in two steps ([VER-004]).
        SmtVerifier::for_net(net)
            .enumeration_max_classes(0)
            .assume_atomic_firing(true)
            .initial_marking(MarkingStateBuilder::new().tokens("start", 1).build())
            .property(SmtProperty::DeadlockFree)
            .sink_places(["done".to_string(), "skipped".to_string()])
            .timeout(30_000)
    }

    /// The queue-and-bundle net: a producer fires up to `n` times into `q` until the
    /// signal arrives, and the bundler takes `all(q)` with the signal (`bundleEmpty`
    /// takes the signal alone when the queue is empty). Cancellable: the signal may
    /// never come. `M0 = {budget: n, src: 1}`.
    fn queue_and_bundle(n: usize, cancellable: bool) -> (PetriNet, MarkingState) {
        use libpetri_core::arc::inhibitor;
        let budget = Place::<i32>::new("budget");
        let q = Place::<i32>::new("q");
        let src = Place::<i32>::new("src");
        let s = Place::<i32>::new("s");
        let out = Place::<i32>::new("out");
        let cancelled = Place::<i32>::new("cancelled");
        let t = |name: &str| Transition::builder(name).action(fork());
        let mut transitions = vec![
            t("produce")
                .input(one(&budget))
                .inhibitor(inhibitor(&s))
                .inhibitor(inhibitor(&out))
                .output(out_place(&q))
                .build(),
            t("signal").input(one(&src)).output(out_place(&s)).build(),
            t("bundle").input(all(&q)).input(one(&s)).output(out_place(&out)).build(),
            t("bundleEmpty")
                .input(one(&s))
                .inhibitor(inhibitor(&q))
                .output(out_place(&out))
                .build(),
        ];
        if cancellable {
            transitions.push(t("cancel").input(one(&src)).output(out_place(&cancelled)).build());
        }
        let net = PetriNet::builder(format!("queue{n}")).transitions(transitions).build();
        let m0 = MarkingStateBuilder::new().tokens("budget", n).tokens("src", 1).build();
        (net, m0)
    }

    fn queue_verifier<'n>(net: &'n PetriNet, m0: &MarkingState, sinks: &[&str]) -> SmtVerifier<'n> {
        // The phases are under test on the atomic net. With `produce` in flight the
        // executor can take `bundleEmpty` and strand the queue ([VER-004]), which the
        // default would report.
        SmtVerifier::for_net(net)
            .enumeration_max_classes(0)
            .assume_atomic_firing(true)
            .initial_marking(m0.clone())
            .property(SmtProperty::DeadlockFree)
            .sink_places(sinks.iter().map(|s| s.to_string()))
            .timeout(30_000)
    }

    fn method_of(result: &VerificationResult) -> Option<&str> {
        match &result.verdict {
            Verdict::Proven { method, .. } => Some(method.as_str()),
            _ => None,
        }
    }

    /// [VER-018] AC1/AC2: the join proves with the inequality the inhibitor makes
    /// inductive, certified, and the discovered invariants are the refinements as
    /// printed. The report lines are the TypeScript port's, byte for byte.
    #[test]
    fn state_equation_phase_proves_the_join_with_an_inductive_refinement() {
        if !z3_available() {
            eprintln!("skipping state_equation_phase_proves_the_join_*: z3 binary not on PATH");
            return;
        }
        let net = join_with_skip();
        let result = join_verifier(&net).verify();
        assert!(result.is_proven(), "{}", result.report);
        assert_eq!(method_of(&result), Some("state-equation"), "{}", result.report);
        assert_eq!(result.route, VerificationRoute::Smt);
        assert!(
            result.report.contains(
                "  State-equation phase (VER-018):\n\
                 \x20   Refinement (inductive): hasdata <= ready0 + ready1\n\
                 \x20   Queries: 3\n\
                 \x20   Status: no marking the equation admits violates the property\n\
                 \x20 Certificate check: PASSED (init, consecution, safety)\n\
                 \n\
                 === RESULT ===\n\
                 \n\
                 PROVEN (state equation): Deadlock-freedom (sinks: done, skipped)\n\
                 \x20 Every reachable marking satisfies the marking equation over 8 firing counters \
                 and the refinements above, and none of those markings violates the property (VER-018).\n\
                 \x20 NOTE: Verification ignores timing constraints.\n"
            ),
            "{}",
            result.report
        );
        assert_eq!(result.discovered_invariants, vec!["hasdata <= ready0 + ready1"]);
        match &result.verdict {
            Verdict::Proven { inductive_invariant: Some(certificate), .. } => assert!(
                certificate.contains("(<= (+ x!5 (- x!6) (- x!7)) 0)"),
                "the certificate is the refinement over places and counters: {certificate}"
            ),
            other => panic!("expected a certified proof, got {other:?}"),
        }
        assert!(!result.report.contains("Phase 5"), "{}", result.report);
    }

    /// [VER-018] AC5 and [VER-019] AC5: with both phases off, the verdict and report
    /// are the fixpoint pipeline's.
    #[test]
    fn with_both_phases_off_the_fixpoint_query_decides() {
        if !z3_available() {
            eprintln!("skipping with_both_phases_off_*: z3 binary not on PATH");
            return;
        }
        let net = join_with_skip();
        let result = join_verifier(&net)
            .state_equation_phase(false)
            .firing_bound(false)
            .verify();
        assert!(result.is_proven(), "{}", result.report);
        assert_eq!(method_of(&result), Some("IC3/PDR"), "{}", result.report);
        assert!(!result.report.contains("VER-018"), "{}", result.report);
        assert!(!result.report.contains("VER-019"), "{}", result.report);
    }

    /// [VER-018] test derivation: the queue is empty at every quiescence once the
    /// signal came, which holds only relative to the marking equation.
    #[test]
    fn state_equation_phase_proves_the_queue_with_a_relative_refinement() {
        if !z3_available() {
            eprintln!("skipping state_equation_phase_proves_the_queue_*: z3 binary not on PATH");
            return;
        }
        let (net, m0) = queue_and_bundle(3, false);
        let result = queue_verifier(&net, &m0, &["out", "budget"]).verify();
        assert!(result.is_proven(), "{}", result.report);
        assert_eq!(method_of(&result), Some("state-equation"), "{}", result.report);
        assert!(
            result.report.contains("    Refinement (relative): 3*out + q <= 3\n"),
            "{}",
            result.report
        );
        assert!(result.report.contains(CERT_PASSED_LINE), "{}", result.report);
        // The refinements before it depend on the models z3 returns (4.11 also adds `out + q <= 3`).
        assert!(result.discovered_invariants.iter().any(|i| i == "3*out + q <= 3"), "{}", result.report);
    }

    /// [VER-018] AC3: a candidate a run within its counts realises is `Violated`, with
    /// that run as the confirmed counterexample.
    #[test]
    fn state_equation_phase_reports_the_run_that_strands_the_queue() {
        if !z3_available() {
            eprintln!("skipping state_equation_phase_reports_the_run_*: z3 binary not on PATH");
            return;
        }
        let (net, m0) = queue_and_bundle(3, true);
        let result = queue_verifier(&net, &m0, &["out", "budget", "cancelled"]).verify();
        assert!(result.is_violated(), "{}", result.report);
        assert_eq!(result.counterexample_confirmed, Some(true), "{}", result.report);
        assert_eq!(
            result.counterexample_transitions,
            vec!["produce", "produce", "produce", "cancel"]
        );
        assert!(result.counterexample_trace.last().unwrap().count("q") > 0);
        assert!(
            result.report.contains(
                "    Status: a run within the candidate's firing counts reaches a violation\n\
                 \n\
                 === RESULT ===\n\
                 \n\
                 VIOLATED: Deadlock-freedom (sinks: out, budget, cancelled)\n\
                 \x20 Counterexample trace (replay order, 5 states):\n\
                 \x20   0: {budget:3, src:1}\n\
                 \x20   1: {budget:2, q:1, src:1}\n\
                 \x20   2: {budget:1, q:2, src:1}\n\
                 \x20   3: {q:3, src:1}\n\
                 \x20   4: {cancelled:1, q:3}\n\
                 \x20 Firing sequence: produce -> produce -> produce -> cancel\n\
                 \n\
                 \x20 WARNING: This counterexample is in UNTIMED semantics.\n\
                 \x20 It may be spurious if timing constraints prevent this sequence.\n"
            ),
            "{}",
            result.report
        );
    }

    /// [VER-018] test derivation for [VER-002]'s QuiescentCount: the phase decides the
    /// jobs net, the proof and the witness alike.
    #[test]
    fn state_equation_phase_decides_a_quiescent_count() {
        if !z3_available() {
            eprintln!("skipping state_equation_phase_decides_a_quiescent_count: z3 binary not on PATH");
            return;
        }
        let waiving = jobs_net(true, true);
        let proven = SmtVerifier::for_net(&waiving)
            .enumeration_max_classes(0)
            .initial_marking(jobs_m0())
            .property(budget_count(2, Some(2), &["halt"]))
            .timeout(30_000)
            .verify();
        assert!(proven.is_proven(), "{}", proven.report);
        assert_eq!(method_of(&proven), Some("state-equation"), "{}", proven.report);

        let keeping = jobs_net(false, false);
        let kept = SmtVerifier::for_net(&keeping)
            .enumeration_max_classes(0)
            .initial_marking(jobs_m0())
            .property(budget_count(2, Some(2), &["halt"]))
            .timeout(30_000)
            .verify();
        assert!(kept.is_violated(), "{}", kept.report);
        assert_eq!(kept.counterexample_confirmed, Some(true), "{}", kept.report);
    }

    /// [VER-019] AC1/AC3: with the state-equation phase off, the queue is proven by a
    /// bounded model check to its firing bound.
    #[test]
    fn firing_bound_proves_the_queue_by_a_bounded_model_check() {
        if !z3_available() {
            eprintln!("skipping firing_bound_proves_the_queue_*: z3 binary not on PATH");
            return;
        }
        let (net, m0) = queue_and_bundle(3, false);
        let result = queue_verifier(&net, &m0, &["out", "budget"])
            .state_equation_phase(false)
            .verify();
        assert!(result.is_proven(), "{}", result.report);
        assert_eq!(method_of(&result), Some("bounded-model-check"), "{}", result.report);
        assert!(
            result.report.contains(
                "  Firing bound (VER-019):\n\
                 \x20   Bound: 5 firings (budget + s + 2*src drops on every firing)\n\
                 \x20   Depths: 5 none\n\
                 \x20   Status: no run of at most the bound reaches a violation, and no run is longer\n\
                 \x20 Certificate check: not applicable (bounded model check to the firing bound)\n\
                 \n\
                 === RESULT ===\n\
                 \n\
                 PROVEN (bounded model check): Deadlock-freedom (sinks: out, budget)\n\
                 \x20 No run has more than 5 firings, and none of at most that many reaches a violation (VER-019).\n\
                 \x20 NOTE: Verification ignores timing constraints.\n"
            ),
            "{}",
            result.report
        );
        assert!(result.discovered_invariants.is_empty());
        assert!(matches!(
            result.verdict,
            Verdict::Proven { inductive_invariant: None, .. }
        ));

        // A declared environment place that no arc touches still turns the phase off, as
        // it does in TypeScript, whose gate reads the unresolved injection map.
        let result = queue_verifier(&net, &m0, &["out", "budget"])
            .state_equation_phase(false)
            .environment_places(vec!["ghost".into()])
            .environment_mode(EnvironmentAnalysisMode::Bounded { max_tokens: 1 })
            .verify();
        assert!(
            result.report.contains(
                "  Firing bound (VER-019):\n\
                 \x20   Status: inconclusive (environment injection has no firing bound)\n"
            ),
            "{}",
            result.report
        );
        assert_ne!(method_of(&result), Some("bounded-model-check"), "{}", result.report);
    }

    /// [VER-019] AC2: a violating bounded run is replayed and reported, confirmed.
    #[test]
    fn firing_bound_finds_the_cancelled_queue_and_replays_it() {
        if !z3_available() {
            eprintln!("skipping firing_bound_finds_the_cancelled_queue_*: z3 binary not on PATH");
            return;
        }
        let (net, m0) = queue_and_bundle(3, true);
        let result = queue_verifier(&net, &m0, &["out", "budget", "cancelled"])
            .state_equation_phase(false)
            .verify();
        assert!(result.is_violated(), "{}", result.report);
        assert_eq!(result.counterexample_confirmed, Some(true), "{}", result.report);
        assert!(
            result
                .report
                .contains("    Depths: 5 violation\n    Status: a bounded run reaches a violation (replayed)\n"),
            "{}",
            result.report
        );
        assert!(result.counterexample_trace.last().unwrap().count("q") > 0);
    }

    /// [VER-019] AC4: a ring has no ranking; the report names the transitions the
    /// marking equation lets repeat, and the fixpoint query proves the bound.
    #[test]
    fn firing_bound_names_the_transitions_an_unbounded_net_repeats() {
        if !z3_available() {
            eprintln!("skipping firing_bound_names_the_transitions_*: z3 binary not on PATH");
            return;
        }
        let p0 = Place::<i32>::new("p0");
        let p1 = Place::<i32>::new("p1");
        let p2 = Place::<i32>::new("p2");
        let t = |name: &str| Transition::builder(name).action(fork());
        let net = PetriNet::builder("ring")
            .transitions([
                t("t0").input(one(&p0)).output(out_place(&p1)).build(),
                t("t1").input(one(&p1)).output(out_place(&p2)).build(),
                t("t2").input(one(&p2)).output(out_place(&p0)).build(),
            ])
            .build();
        let result = SmtVerifier::for_net(&net)
            .enumeration_max_classes(0)
            .initial_marking(MarkingStateBuilder::new().tokens("p0", 1).build())
            .property(SmtProperty::place_bound("p0", 1))
            .linear_bound(false)
            .state_equation_phase(false)
            .timeout(30_000)
            .verify();
        assert!(result.is_proven(), "{}", result.report);
        assert!(
            result.report.contains(
                "    Status: no firing bound — the marking equation lets t0, t1, t2 repeat; not attempted\n"
            ),
            "{}",
            result.report
        );
        assert_eq!(method_of(&result), Some("IC3/PDR"), "{}", result.report);
    }

    /// Where the phases do not run: under `Ignore` with environment places ([VER-006]),
    /// where every `Proven` is refused anyway, and on a ν-net's exact routes. A phase
    /// that stepped aside on a net with injection says why, and the bounded witness
    /// phase ([VER-025]), which searches injection steps, finds the run.
    #[test]
    fn the_phases_step_aside_where_they_cannot_decide() {
        if !z3_available() {
            eprintln!("skipping the_phases_step_aside_*: z3 binary not on PATH");
            return;
        }
        let ignored = SmtVerifier::for_net(&env_source_net())
            .environment_places(vec!["IN".into()])
            .environment_mode(EnvironmentAnalysisMode::Ignore)
            .property(SmtProperty::place_bound("OUT", 0))
            .timeout(15_000)
            .verify();
        assert!(!ignored.report.contains("VER-018"), "{}", ignored.report);
        assert!(!ignored.report.contains("VER-019"), "{}", ignored.report);

        let net = nu_scatter_gather_net();
        let coloured = SmtVerifier::for_net(&net)
            .initial_marking(nu_initial_marking(2))
            .property(SmtProperty::branch_place_bound("budget", 2))
            .budget_place("budget")
            .timeout(15_000)
            .verify();
        assert!(coloured.is_proven(), "{}", coloured.report);
        assert!(!coloured.report.contains("VER-018"), "{}", coloured.report);

        let injected = SmtVerifier::for_net(&env_source_net())
            .environment_places(vec!["IN".into()])
            .environment_mode(EnvironmentAnalysisMode::AlwaysAvailable)
            .property(SmtProperty::place_bound("OUT", 0))
            .timeout(15_000)
            .verify();
        assert!(injected.is_violated(), "{}", injected.report);
        assert!(
            injected.report.contains(
                "    Status: inconclusive (no trap and no inductive inequality with weights within ±8 excludes the candidate)\n\
                 \x20   Unsettled candidate: OUT=1 after T x1\n\
                 \x20 Firing bound (VER-019):\n\
                 \x20   Status: inconclusive (environment injection has no firing bound)\n\
                 \x20 Bounded witness phase (VER-025):\n\
                 \x20   Status: a run of 2 steps reaches a violation (replayed; depth 8)\n"
            ),
            "{}",
            injected.report
        );
        assert_eq!(injected.counterexample_confirmed, Some(true), "{}", injected.report);
        assert_eq!(injected.counterexample_transitions, vec!["inject(IN)", "T"]);
    }

    /// [VER-018] AC7: `encode_scripts()` exposes the phase's first query exactly where
    /// `verify()` would send it.
    #[test]
    fn encode_scripts_reports_the_state_equation_query_exactly_where_the_phase_runs() {
        let net = join_with_skip();
        let on = join_verifier(&net).encode_scripts();
        let query = on.state_equation.expect("the phase runs on the flat path");
        assert!(query.starts_with("; State-equation phase (VER-018)"), "{query}");
        assert!(!query.contains("(<= (+ m"), "the first query carries no refinement: {query}");
        assert_eq!(join_verifier(&net).state_equation_phase(false).encode_scripts().state_equation, None);
        // The firing bound does not gate it.
        assert!(join_verifier(&net).firing_bound(false).encode_scripts().state_equation.is_some());

        let env = env_source_net();
        let with_env = |mode: EnvironmentAnalysisMode| {
            SmtVerifier::for_net(&env)
                .environment_places(vec!["IN".into()])
                .environment_mode(mode)
                .property(SmtProperty::place_bound("OUT", 0))
                .encode_scripts()
                .state_equation
        };
        assert_eq!(with_env(EnvironmentAnalysisMode::Ignore), None);
        assert!(with_env(EnvironmentAnalysisMode::AlwaysAvailable).is_some());

        let nu = nu_scatter_gather_net();
        let coloured = SmtVerifier::for_net(&nu)
            .initial_marking(nu_initial_marking(2))
            .property(SmtProperty::branch_place_bound("budget", 2))
            .budget_place("budget")
            .encode_scripts();
        assert!(coloured.coloured);
        assert_eq!(coloured.state_equation, None);
    }

    #[test]
    fn both_phases_are_on_by_default() {
        let net = join_with_skip();
        let verifier = SmtVerifier::for_net(&net);
        assert!(verifier.state_equation_phase);
        assert!(verifier.firing_bound);
        let off = SmtVerifier::for_net(&net).state_equation_phase(false).firing_bound(false);
        assert!(!off.state_equation_phase && !off.firing_bound);
    }

    // === VER-025: the bounded witness phase ===

    /// The header and the three status lines of the phase, as the report prints them.
    const WITNESS_HEADER: &str = "  Bounded witness phase (VER-025):\n";
    const WITNESS_NO_RUN_8: &str =
        "  Bounded witness phase (VER-025):\n    Status: no run of at most 8 steps reaches a violation (not a proof)\n";

    /// `envBoundedPair` of the shared fixtures on [`env_source_net`]: `IN` injected under
    /// `Bounded(2)`, so `OUT` exceeds `bound` after `bound + 1` injections and firings.
    fn bounded_pair(net: &PetriNet, bound: usize) -> SmtVerifier<'_> {
        SmtVerifier::for_net(net)
            .environment_places(vec!["IN".into()])
            .environment_mode(EnvironmentAnalysisMode::Bounded { max_tokens: 2 })
            .property(SmtProperty::place_bound("OUT", bound))
            .timeout(15_000)
    }

    /// A report with its `Elapsed:` line, the one line that differs between two runs
    /// of one query, taken out.
    fn without_elapsed(report: &str) -> String {
        report.lines().filter(|line| !line.starts_with("Elapsed: ")).collect::<Vec<_>>().join("\n")
    }

    #[test]
    fn the_witness_depth_is_8_by_default() {
        let net = env_source_net();
        assert_eq!(SmtVerifier::for_net(&net).witness_depth, 8);
        assert_eq!(SmtVerifier::for_net(&net).witness_depth(0).witness_depth, 0);
        // The rewrites ahead of the pipeline carry the option to the net they verify.
        assert_eq!(SmtVerifier::for_net(&net).witness_depth(12).on_net(&net).witness_depth, 12);
    }

    /// The run needs two injections under a bounded environment: the phases of
    /// [VER-018]/[VER-019] step aside there, and the witness phase reports it, replayed
    /// and trimmed to the four steps it takes, with no fixpoint query.
    #[test]
    fn the_witness_phase_reports_a_run_with_injections_as_a_confirmed_violation() {
        if !z3_available() {
            eprintln!("skipping the_witness_phase_reports_a_run_with_injections_*: z3 binary not on PATH");
            return;
        }
        let net = env_source_net();
        let result = bounded_pair(&net, 1).verify();
        assert!(result.is_violated(), "{}", result.report);
        assert_eq!(result.route, VerificationRoute::Smt);
        assert_eq!(result.counterexample_confirmed, Some(true), "{}", result.report);
        assert!(
            result.report.contains(
                "  Firing bound (VER-019):\n\
                 \x20   Status: inconclusive (environment injection has no firing bound)\n\
                 \x20 Bounded witness phase (VER-025):\n\
                 \x20   Status: a run of 4 steps reaches a violation (replayed; depth 8)\n\
                 \n\
                 === RESULT ===\n\
                 \n\
                 VIOLATED: Place OUT bounded by 1\n\
                 \x20 Counterexample trace (replay order, 5 states):\n\
                 \x20   0: {}\n"
            ),
            "{}",
            result.report
        );
        assert!(
            result.report.contains(
                "    4: {OUT:2}\n\
                 \x20 Firing sequence: "
            ),
            "{}",
            result.report
        );
        assert!(
            result.report.contains(
                "\n  WARNING: This counterexample is in UNTIMED semantics.\n  It may be spurious if \
                 timing constraints prevent this sequence.\n\nElapsed: "
            ),
            "{}",
            result.report
        );
        assert!(!result.report.contains("Spacer"), "no fixpoint query: {}", result.report);
        let mut steps = result.counterexample_transitions.clone();
        steps.sort();
        assert_eq!(steps, vec!["T", "T", "inject(IN)", "inject(IN)"]);
        assert_eq!(result.counterexample_trace.len(), 5);
        assert_eq!(result.counterexample_trace[0].count("OUT"), 0);
        assert_eq!(result.counterexample_trace[4].count("OUT"), 2);
    }

    /// The shortest violating run has ten steps: the phase reports none at its depth,
    /// which is no proof, and the fixpoint query answers. At depth 10 the phase finds
    /// it, with one query at that depth.
    #[test]
    fn the_witness_phase_finding_no_run_leaves_the_verdict_to_the_fixpoint_query() {
        if !z3_available() {
            eprintln!("skipping the_witness_phase_finding_no_run_*: z3 binary not on PATH");
            return;
        }
        let net = env_source_net();
        let result = bounded_pair(&net, 4).verify();
        assert!(result.is_violated(), "{}", result.report);
        assert!(
            result.report.contains(&format!(
                "{WITNESS_NO_RUN_8}Result: property violated (Spacer UNSAT — no inductive invariant)\n\
                 Counterexample replay: CONFIRMED"
            )),
            "{}",
            result.report
        );
        assert_eq!(result.counterexample_transitions.len(), 10, "{}", result.report);

        let deeper = bounded_pair(&net, 4).witness_depth(10).verify();
        assert!(deeper.is_violated(), "{}", deeper.report);
        assert!(
            deeper.report.contains(&format!(
                "{WITNESS_HEADER}    Status: a run of 10 steps reaches a violation (replayed; depth 10)\n"
            )),
            "{}",
            deeper.report
        );
        assert!(!deeper.report.contains("Spacer"), "no fixpoint query: {}", deeper.report);
        assert_eq!(deeper.counterexample_transitions.len(), 10);

        // A property that holds: `unsat` at the depth is never the proof. The fixpoint
        // query proves it, and its certificate is what is checked.
        let cycle = cert_cycle_net();
        let proven = SmtVerifier::for_net(&cycle)
            .enumeration_max_classes(0)
            .initial_marking(MarkingStateBuilder::new().tokens("p1", 3).build())
            .property(SmtProperty::place_bound("p2", 3))
            .linear_bound(false)
            .state_equation_phase(false)
            .firing_bound(false)
            .timeout(15_000)
            .verify();
        assert!(proven.is_proven(), "{}", proven.report);
        assert_eq!(method_of(&proven), Some("IC3/PDR"), "{}", proven.report);
        assert!(
            proven.report.contains(&format!(
                "{WITNESS_NO_RUN_8}Result: property proven (Spacer SAT — inductive invariant found)\n"
            )),
            "{}",
            proven.report
        );
        assert!(proven.report.contains("  Certificate check: PASSED"), "{}", proven.report);
    }

    /// `witness_depth(0)`: verdict, route and report are those of the pipeline without
    /// the phase. With the phase on and no run found, the report differs by the two
    /// lines of the phase and by nothing else.
    #[test]
    fn witness_depth_zero_is_the_pipeline_without_the_phase() {
        if !z3_available() {
            eprintln!("skipping witness_depth_zero_is_the_pipeline_without_the_phase: z3 binary not on PATH");
            return;
        }
        let net = env_source_net();
        let off = bounded_pair(&net, 4).witness_depth(0).verify();
        let on = bounded_pair(&net, 4).verify();
        assert!(!off.report.contains("VER-025"), "{}", off.report);
        assert!(on.report.contains(WITNESS_NO_RUN_8), "{}", on.report);
        assert_eq!(off.verdict, on.verdict);
        assert_eq!(off.route, on.route);
        assert_eq!(off.counterexample_transitions, on.counterexample_transitions);
        assert_eq!(off.counterexample_confirmed, on.counterexample_confirmed);
        assert_eq!(without_elapsed(&off.report), without_elapsed(&on.report.replace(WITNESS_NO_RUN_8, "")));

        // Where the phase would have answered, the fixpoint query does.
        let off = bounded_pair(&net, 1).witness_depth(0).verify();
        assert!(off.is_violated(), "{}", off.report);
        assert!(!off.report.contains("VER-025"), "{}", off.report);
        assert!(off.report.contains("Result: property violated (Spacer UNSAT"), "{}", off.report);
        assert_eq!(bounded_pair(&net, 1).witness_depth(0).encode_scripts().witness, None);
    }

    /// The phase is not entered on the name-coloured encoding, where names decide what
    /// a run is: the coloured query answers, and no witness script is reported.
    #[test]
    fn the_witness_phase_is_not_entered_on_the_name_coloured_encoding() {
        if !z3_available() {
            eprintln!("skipping the_witness_phase_is_not_entered_on_the_name_coloured_encoding: z3 binary not on PATH");
            return;
        }
        // A violation the flat bounded run would find in two steps (`fork`, `join`).
        let net = comint_carrier_drain_net(true);
        let coloured = || {
            SmtVerifier::for_net(&net)
                .initial_marking(MarkingStateBuilder::new().tokens("source", 1).build())
                .property(SmtProperty::place_bound("merged", 0))
                .budget_place("source")
                .timeout(15_000)
        };
        let result = coloured().verify();
        assert!(result.is_violated(), "{}", result.report);
        assert!(result.report.contains("  ν-encoding: name-coloured (colour-slot bound k="), "{}", result.report);
        assert!(!result.report.contains("VER-025"), "{}", result.report);
        assert_eq!(result.counterexample_confirmed, None, "{}", result.report);
        let scripts = coloured().encode_scripts();
        assert!(scripts.coloured);
        assert_eq!(scripts.witness, None);
    }

    /// On a ν-net the flat encoding is name-blind, and the ν guard turns its verdict
    /// into `Unknown` for a quiescence property and without a budget place: the phase is
    /// skipped there. With a budget place and a reachability-safety property the guard
    /// keeps a `Violated`, so the phase runs, and Route B decides the run it finds
    /// ([NU-050]).
    #[test]
    fn the_witness_phase_runs_on_a_nu_net_only_where_the_guard_keeps_its_verdict() {
        if !z3_available() {
            eprintln!("skipping the_witness_phase_runs_on_a_nu_net_only_*: z3 binary not on PATH");
            return;
        }
        // Outside the BASE fragment (the undeclared mint), so the flat encoding answers.
        let net = comint_carrier_drain_net(true);
        let flat = |property: SmtProperty| {
            SmtVerifier::for_net(&net)
                .initial_marking(MarkingStateBuilder::new().tokens("source", 1).build())
                .property(property)
                .sink_places(vec!["merged".into(), "deadletter".into()])
                .timeout(15_000)
        };
        // A quiescence property.
        let quiescence = flat(SmtProperty::DeadlockFree).verify();
        assert!(quiescence.report.contains("=== Phase 4: SMT Verification ===\n"), "{}", quiescence.report);
        assert!(!quiescence.report.contains("VER-025"), "{}", quiescence.report);
        assert!(
            matches!(&quiescence.verdict, Verdict::Unknown { reason } if reason.contains("the property depends on quiescence")),
            "{:?}\n{}",
            quiescence.verdict,
            quiescence.report
        );
        assert_eq!(flat(SmtProperty::DeadlockFree).encode_scripts().witness, None);

        // No budget place: `fork`, `join` violates the bound, and the verdict is Unknown
        // whatever the flat encoding finds.
        let unbudgeted = flat(SmtProperty::place_bound("merged", 0)).verify();
        assert!(unbudgeted.report.contains("Result: property violated (Spacer UNSAT"), "{}", unbudgeted.report);
        assert!(!unbudgeted.report.contains("VER-025"), "{}", unbudgeted.report);
        assert!(
            matches!(&unbudgeted.verdict, Verdict::Unknown { reason } if reason.contains("unbounded fresh names")),
            "{:?}\n{}",
            unbudgeted.verdict,
            unbudgeted.report
        );
        assert_eq!(flat(SmtProperty::place_bound("merged", 0)).encode_scripts().witness, None);

        // A budget place and a reachability-safety property, on the flat encoding
        // because the name-coloured one does not model injection ([VER-006]).
        let net = nu_scatter_gather_net();
        let budgeted = || {
            SmtVerifier::for_net(&net)
                .initial_marking(MarkingStateBuilder::new().tokens("budget", 2).build())
                .environment_places(vec!["source".into()])
                .environment_mode(EnvironmentAnalysisMode::Bounded { max_tokens: 2 })
                .property(SmtProperty::unreachable(vec!["merged".into()]))
                .budget_place("budget")
                .timeout(15_000)
        };
        // The run fires `join`, which may join two different names, so Route B decides
        // it ([NU-050]): here it confirms, with its own counterexample.
        let result = budgeted().verify();
        assert!(result.is_violated(), "{}", result.report);
        assert_eq!(result.route, VerificationRoute::NuScg, "{}", result.report);
        assert_eq!(result.counterexample_transitions, vec!["fork", "join"]);
        assert!(
            result.report.contains(&format!(
                "{WITNESS_HEADER}    Status: a run of 3 steps reaches a violation (replayed; depth 8)\n\
                 Name-blind firing sequence: inject(source) -> fork -> join\n\
                 ν-net: the exact Route B confirms the name-blind counterexample; its own \
                 counterexample replaces it (NU-050).\n\
                 === ν-net Route B: name-aware state-class graph (NU-050) ===\n"
            )),
            "{}",
            result.report
        );
        assert!(!result.report.contains("may be spurious pending"), "{}", result.report);
        let scripts = budgeted().encode_scripts();
        assert!(!scripts.coloured);
        assert!(scripts.witness.is_some());
    }

    /// The phase runs under `Ignore` with environment places — the flat net has no
    /// injection step there, and a run without one is a real run — and with
    /// `counterexample_replay(false)`, which governs the replay of the fixpoint query's
    /// counterexample only: the phase's run is replayed and confirmed either way.
    #[test]
    fn the_witness_phase_runs_under_ignore_and_with_the_fixpoint_replay_off() {
        if !z3_available() {
            eprintln!("skipping the_witness_phase_runs_under_ignore_*: z3 binary not on PATH");
            return;
        }
        let net = env_source_net();
        let ignored = |tokens: usize| {
            SmtVerifier::for_net(&net)
                .environment_places(vec!["IN".into()])
                .environment_mode(EnvironmentAnalysisMode::Ignore)
                .initial_marking(MarkingStateBuilder::new().tokens("IN", tokens).build())
                .property(SmtProperty::place_bound("OUT", 0))
                .timeout(15_000)
        };
        let result = ignored(1).verify();
        assert!(result.is_violated(), "{}", result.report);
        assert_eq!(result.counterexample_transitions, vec!["T"]);
        assert!(
            result.report.contains(&format!(
                "{WITNESS_HEADER}    Status: a run of 1 steps reaches a violation (replayed; depth 8)\n"
            )),
            "{}",
            result.report
        );
        // No injection step is searched under `Ignore`: with `IN` empty there is no
        // run, and the fixpoint query's vacuous proof is still refused ([VER-006]).
        let empty = ignored(0).verify();
        assert!(empty.report.contains(WITNESS_NO_RUN_8), "{}", empty.report);
        assert!(
            matches!(&empty.verdict, Verdict::Unknown { reason } if *reason == format!(
                "{IGNORE_MODE_VACUITY_REASON} [attempts: witness phase unknown at witness_depth=8; \
                 IC3/PDR query refused]"
            )),
            "{:?}\n{}",
            empty.verdict,
            empty.report
        );
        let script = ignored(0).encode_scripts().witness.expect("the phase runs under Ignore");
        assert!(script.contains("(assert (and (>= s0 0) (<= s0 1)))\n"), "no injection selector: {script}");

        let cycle = cert_cycle_net();
        let result = SmtVerifier::for_net(&cycle)
            .enumeration_max_classes(0)
            .state_equation_phase(false)
            .firing_bound(false)
            .initial_marking(MarkingStateBuilder::new().tokens("p1", 3).build())
            .property(SmtProperty::place_bound("p2", 2))
            .counterexample_replay(false)
            .timeout(15_000)
            .verify();
        assert!(result.is_violated(), "{}", result.report);
        assert_eq!(result.counterexample_confirmed, Some(true), "{}", result.report);
        assert_eq!(result.counterexample_transitions, vec!["t1", "t1", "t1"]);
        assert!(
            result.report.contains(&format!(
                "{WITNESS_HEADER}    Status: a run of 3 steps reaches a violation (replayed; depth 8)\n"
            )),
            "{}",
            result.report
        );
    }

    /// An initial marking that violates is the run of no steps: one marking, no firing
    /// sequence, confirmed — the form the fixpoint path reports it in.
    #[test]
    fn the_witness_phase_reports_a_violating_initial_marking_as_the_empty_trace() {
        if !z3_available() {
            eprintln!("skipping the_witness_phase_reports_a_violating_initial_marking_*: z3 binary not on PATH");
            return;
        }
        let (p, q) = (Place::<i32>::new("p"), Place::<i32>::new("q"));
        let t = Transition::builder("t").input(one(&p)).output(out_place(&q)).action(fork()).build();
        let net = PetriNet::builder("initial").transition(t).build();
        let result = SmtVerifier::for_net(&net)
            .initial_marking(MarkingStateBuilder::new().tokens("p", 1).build())
            .property(SmtProperty::place_bound("p", 0))
            .enumeration_max_classes(0)
            .linear_bound(false)
            .state_equation_phase(false)
            .firing_bound(false)
            .verify();
        assert!(result.is_violated(), "{}", result.report);
        assert_eq!(result.route, VerificationRoute::Smt);
        assert_eq!(result.counterexample_trace.len(), 1, "{}", result.report);
        assert!(result.counterexample_transitions.is_empty());
        assert_eq!(result.counterexample_confirmed, Some(true));
        assert!(
            result.report.contains(&format!(
                "{WITNESS_HEADER}    Status: a run of 0 steps reaches a violation (replayed; depth 8)\n\
                 \n\
                 === RESULT ===\n\
                 \n\
                 VIOLATED: Place p bounded by 0\n\
                 \x20 Counterexample trace (replay order, 1 states):\n\
                 \x20   0: {{p:1}}\n\
                 \n\
                 \x20 WARNING: This counterexample is in UNTIMED semantics.\n"
            )),
            "{}",
            result.report
        );
        assert!(!result.report.contains("Firing sequence"), "{}", result.report);
    }

    /// `encode_scripts()` reports the witness query exactly where `verify()` sends it,
    /// at the depth asked for, with the injection steps the verifier resolved.
    #[test]
    fn encode_scripts_reports_the_witness_query_exactly_where_the_phase_runs() {
        let net = env_source_net();
        let script = bounded_pair(&net, 1).encode_scripts().witness.expect("the phase runs on the flat path");
        assert!(
            script.starts_with("; Bounded run (VER-019): 8 steps of the exact step relation from M0, idle\n"),
            "{script}"
        );
        // One transition and one injection: selectors 0 and 1, idling 2, the injection
        // guarded below its bound.
        assert!(script.contains("(assert (and (>= s0 0) (<= s0 2)))\n"), "{script}");
        assert!(script.contains("(assert (=> (= s0 1) (< 0 2)))\n"), "{script}");
        assert!(script.contains("(assert (> m8_1 1))\n"), "{script}");
        let deeper = bounded_pair(&net, 1).witness_depth(12).encode_scripts().witness.expect("a script");
        assert!(deeper.starts_with("; Bounded run (VER-019): 12 steps "), "{deeper}");
        // The phases of [VER-018]/[VER-019] do not gate it, nor does the fixpoint replay.
        let ungated = bounded_pair(&net, 1)
            .state_equation_phase(false)
            .firing_bound(false)
            .counterexample_replay(false)
            .encode_scripts();
        assert_eq!(ungated.witness.as_deref(), Some(script.as_str()));
    }

    /// A catch that degrades a result must not launder a defect into a verdict:
    /// once a bug and a real limitation arrive as the same `Unknown`, the bug is
    /// invisible. TypeScript needs an explicit `rethrowIfProgrammingError` at every
    /// such catch because a `TypeError` and a dead solver arrive as the same
    /// `catch (e)`. Rust separates them in the type system — a failure the pipeline
    /// is written for is an `Err(String)`, a defect is a panic — so the only way to
    /// re-merge them is to catch the unwind. This crate must never do that —
    /// tests included, where a caught panic is a review question either way.
    #[test]
    fn the_verification_crate_never_catches_a_panic() {
        // Both needles are split so this test does not match itself. The second
        // one is the unwind-safety assertion wrapper: catching an unwind around a
        // closure that captures the pipeline's state needs it, so it flags a
        // wrapper that reached the catch through an alias the first needle misses.
        let needles = [concat!("catch_", "unwind"), concat!("Assert", "UnwindSafe")];
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
        // Recursive, and over `tests/` as well as `src/`: the rule is about the
        // crate, and a subdirectory added later must not become a blind spot.
        fn rust_files(dir: &std::path::Path, into: &mut Vec<std::path::PathBuf>) {
            let Ok(entries) = std::fs::read_dir(dir) else { return };
            let mut paths: Vec<_> = entries.map(|e| e.expect("dir entry").path()).collect();
            paths.sort();
            for path in paths {
                if path.is_dir() {
                    rust_files(&path, into);
                } else if path.extension().is_some_and(|e| e == "rs") {
                    into.push(path);
                }
            }
        }
        let mut files = Vec::new();
        rust_files(&root.join("src"), &mut files);
        rust_files(&root.join("tests"), &mut files);
        assert!(files.len() > 1, "the source walk found nothing to check");
        let mut offenders = Vec::new();
        for path in files {
            let text = std::fs::read_to_string(&path).expect("read source");
            for needle in needles {
                if text.contains(needle) {
                    offenders.push(format!("{} ({needle})", path.display()));
                }
            }
        }
        assert!(
            offenders.is_empty(),
            "a caught panic would arrive as the same Unknown a dead solver does: {offenders:?}"
        );
    }

    // === Counterexample timing ([VER-003]) and the timed check ([VER-023]) ===

    /// `research/net-metrics/lab/TimedNets.java` `watchdogs(n, false)`: per
    /// request `start: REQ_i → CALLING_i`, `answer: CALLING_i → RESP_i` within
    /// `window(0, 2)`, `watchdog: CALLING_i → TIMEOUT_i` after `watchdog_ms`.
    fn watchdogs(n: usize, watchdog_ms: u64) -> (PetriNet, MarkingState) {
        use libpetri_core::timing::{delayed, window};
        let mut b = PetriNet::builder(format!("watchdog-timing-{n}"));
        let mut m = MarkingStateBuilder::new();
        for i in 0..n {
            let req = Place::<()>::new(format!("REQ_{i}"));
            let calling = Place::<()>::new(format!("CALLING_{i}"));
            let resp = Place::<()>::new(format!("RESP_{i}"));
            let to = Place::<()>::new(format!("TIMEOUT_{i}"));
            b = b
                .transition(
                    Transition::builder(format!("start_{i}"))
                        .input(one(&req))
                        .output(out_place(&calling))
                        .action(fork())
                        .build(),
                )
                .transition(
                    Transition::builder(format!("answer_{i}"))
                        .input(one(&calling))
                        .output(out_place(&resp))
                        .timing(window(0, 2))
                        .action(fork())
                        .build(),
                )
                .transition(
                    Transition::builder(format!("watchdog_{i}"))
                        .input(one(&calling))
                        .output(out_place(&to))
                        .timing(delayed(watchdog_ms))
                        .action(fork())
                        .build(),
                );
            m = m.tokens(format!("REQ_{i}"), 1);
        }
        (b.build(), m.build())
    }

    fn no_timeout_0() -> SmtProperty {
        SmtProperty::unreachable(vec!["TIMEOUT_0".into()])
    }

    #[test]
    fn untimed_abstraction_is_the_default_on_a_timed_net() {
        let (net, m0) = watchdogs(2, 5);
        let result = SmtVerifier::for_net(&net).initial_marking(m0).property(no_timeout_0()).verify();
        assert!(result.is_violated(), "{}", result.report);
        assert_eq!(result.counterexample_timing, Some(CounterexampleTiming::UntimedAbstraction));
        assert!(
            result.report.contains("WARNING: This counterexample is in UNTIMED semantics."),
            "{}",
            result.report
        );
        assert!(!result.report.contains("VER-023"), "the check is off: {}", result.report);
    }

    #[test]
    fn a_fixpoint_violation_carries_the_untimed_warning() {
        // [VER-003] AC7: the HORN query's own `Violated`, with the pre-fixpoint
        // phases (whose witnesses always carried it) switched off.
        let (net, m0) = watchdogs(1, 5);
        let result = SmtVerifier::for_net(&net)
            .initial_marking(m0)
            .property(no_timeout_0())
            .linear_bound(false)
            .state_equation_phase(false)
            .firing_bound(false)
            .witness_depth(0)
            .verify();
        assert!(result.is_violated(), "{}", result.report);
        assert!(result.report.contains("Result: property violated (Spacer UNSAT"), "{}", result.report);
        assert!(
            result.report.contains(
                "\n  WARNING: This counterexample is in UNTIMED semantics.\n  It may be spurious if \
                 timing constraints prevent this sequence.\n"
            ),
            "{}",
            result.report
        );
        assert_eq!(result.counterexample_timing, Some(CounterexampleTiming::UntimedAbstraction));
    }

    #[test]
    fn the_timed_check_finds_the_watchdog_counterexample_spurious() {
        let (net, m0) = watchdogs(2, 5);
        let off = SmtVerifier::for_net(&net)
            .initial_marking(m0.clone())
            .property(no_timeout_0())
            .verify();
        let on = SmtVerifier::for_net(&net)
            .initial_marking(m0)
            .property(no_timeout_0())
            .timed_counterexample_check(true)
            .verify();
        // The verdict, route and untimed trace are untouched ([VER-023] AC6).
        assert!(on.is_violated(), "{}", on.report);
        assert_eq!(on.route, off.route);
        assert_eq!(on.counterexample_transitions, off.counterexample_transitions);
        assert_eq!(on.counterexample_confirmed, off.counterexample_confirmed);
        assert_eq!(on.counterexample_timing, Some(CounterexampleTiming::SpuriousUnderTiming));
        // Two parallel watchdogs close in 10 classes with no TIMEOUT marking.
        assert!(
            on.report.contains(
                "  SPURIOUS UNDER TIMING: the timed state-class graph closed with 10 classes and \
                 none of them violates the property"
            ),
            "{}",
            on.report
        );
    }

    #[test]
    fn a_timing_real_violation_is_confirmed_with_the_timed_trace() {
        // [VER-023] AC2: the watchdog at delayed(1) can beat window(0, 2).
        let (net, m0) = watchdogs(1, 1);
        let result = SmtVerifier::for_net(&net)
            .initial_marking(m0)
            .property(no_timeout_0())
            .timed_counterexample_check(true)
            .verify();
        assert!(result.is_violated(), "{}", result.report);
        assert_eq!(result.counterexample_timing, Some(CounterexampleTiming::TimedConfirmed));
        assert_eq!(result.counterexample_transitions, ["start_0", "watchdog_0"]);
        assert_eq!(result.counterexample_trace.len(), 3);
        assert_eq!(result.counterexample_confirmed, Some(true));
        assert!(
            result.report.contains(
                "  CONFIRMED: the timed state-class graph reaches a violating class.\n  The \
                 counterexample trace and firing sequence of this result are REPLACED by the \
                 shortest timed-graph path:\n"
            ),
            "{}",
            result.report
        );
        assert!(result.report.contains("  Firing sequence: start_0 -> watchdog_0\n"), "{}", result.report);
    }

    #[test]
    fn a_class_budget_below_the_timed_graph_is_undecided() {
        let (net, m0) = watchdogs(2, 5);
        let result = SmtVerifier::for_net(&net)
            .initial_marking(m0)
            .property(no_timeout_0())
            .timed_counterexample_check(true)
            .enumeration_max_classes(3)
            .verify();
        assert!(result.is_violated(), "{}", result.report);
        assert_eq!(result.counterexample_timing, Some(CounterexampleTiming::TimedUndecided));
        assert!(
            result.report.contains(
                "  UNDECIDED: the timed state-class graph exceeded 3 classes (enumeration_max_classes)."
            ),
            "{}",
            result.report
        );
    }

    #[test]
    fn a_total_budget_that_runs_out_in_the_check_is_undecided() {
        // [VER-023] AC4, second half, at the wrapper: the deadline has passed by
        // the time the check builds its graph.
        let (net, m0) = watchdogs(2, 5);
        let setup = TimedCheckSetup {
            net: &net,
            initial_marking: m0,
            property: no_timeout_0(),
            sink_places: Vec::new(),
            conditional_sinks: Vec::new(),
            max_classes: 50_000,
            enabled: true,
            untimed: false,
            has_environment: false,
            has_match: false,
            reapable: BTreeSet::new(),
            rest: None,
        };
        let mut result = build_result(
            Verdict::Violated,
            VerificationRoute::Smt,
            String::new(),
            0,
            VerificationStatistics {
                places: 0,
                transitions: 0,
                invariants_found: 0,
                structural_result: String::new(),
            },
            Diagnostics::none(),
        );
        let _budget = total_budget::enter(Some(0), None);
        assert_eq!(
            timed_counterexample_check(&mut result, &setup),
            CounterexampleTiming::TimedUndecided
        );
        assert!(
            result.report.contains(
                "  UNDECIDED: the total verification budget of 0 ms ran out before the timed \
                 state-class graph closed."
            ),
            "{}",
            result.report
        );
    }

    #[test]
    fn an_untimed_net_reports_untimed_net_whatever_the_route() {
        let (net, m0) = watchdogs(1, 5);
        let net = net.map_transitions(|t| {
            let mut b = Transition::builder(t.name_arc().clone())
                .inputs(t.input_specs().to_vec())
                .action(fork());
            if let Some(out) = t.output_spec() {
                b = b.output(out.clone());
            }
            b.build()
        });
        for enumeration in [50_000, 0] {
            let result = SmtVerifier::for_net(&net)
                .initial_marking(m0.clone())
                .property(no_timeout_0())
                .timed_counterexample_check(true)
                .enumeration_max_classes(enumeration)
                .verify();
            assert!(result.is_violated(), "{}", result.report);
            assert_eq!(result.counterexample_timing, Some(CounterexampleTiming::UntimedNet));
        }
    }

    #[test]
    fn a_route_b_violation_on_a_timed_net_is_timed_exact() {
        use libpetri_core::match_spec::MatchSpec;
        use libpetri_core::name::NameId;
        use libpetri_core::output::and;
        use libpetri_core::timing::delayed;

        let source = Place::<()>::new("source");
        let budget = Place::<()>::new("budget");
        let pending = Place::<()>::new("pending");
        let a = Place::<String>::new("branchA");
        let b = Place::<String>::new("branchB");
        let merged = Place::<String>::new("merged");
        let t_fork = Transition::builder("fork")
            .input(one(&source))
            .input(one(&budget))
            .output(and(vec![out_place(&a), out_place(&b), out_place(&pending)]))
            .timing(delayed(1))
            .action(fork())
            .build();
        let join = Transition::builder("join")
            .input(one(&a))
            .input(one(&b))
            .input(one(&pending))
            .match_spec(
                MatchSpec::builder()
                    .key(&a, |s: &String| NameId::new(s.clone()))
                    .key(&b, |s: &String| NameId::new(s.clone()))
                    .build(),
            )
            .output(and(vec![out_place(&merged), out_place(&budget)]))
            .action(fork())
            .build();
        let net = PetriNet::builder("nu_timed").transitions([t_fork, join]).build();
        let result = SmtVerifier::for_net(&net)
            .mint_transition("fork")
            .initial_marking(nu_initial_marking(2))
            .property(SmtProperty::DeadlockFree)
            .timed_counterexample_check(true)
            .verify();
        assert!(result.is_violated(), "{}", result.report);
        assert_eq!(result.route, VerificationRoute::NuScg);
        assert_eq!(result.counterexample_timing, Some(CounterexampleTiming::TimedExact));
        assert!(!result.report.contains("VER-023"), "{}", result.report);
    }

    #[test]
    fn only_a_violated_verdict_carries_a_timing() {
        let (net, m0) = watchdogs(1, 5);
        let proven = SmtVerifier::for_net(&net)
            .initial_marking(m0)
            .property(SmtProperty::place_bound("RESP_0", 1))
            .timed_counterexample_check(true)
            .verify();
        assert!(proven.is_proven(), "{}", proven.report);
        assert_eq!(proven.counterexample_timing, None);
    }

    #[test]
    fn environment_places_keep_the_untimed_abstraction() {
        // [VER-023] condition 2: the graph models no injection, so the check
        // does not run.
        let (net, m0) = watchdogs(1, 5);
        let result = SmtVerifier::for_net(&net)
            .initial_marking(m0)
            .property(no_timeout_0())
            .environment_places(["REQ_0".to_string()])
            .timed_counterexample_check(true)
            .verify();
        assert!(result.is_violated(), "{}", result.report);
        assert_eq!(result.counterexample_timing, Some(CounterexampleTiming::UntimedAbstraction));
        assert!(!result.report.contains("VER-023"), "{}", result.report);
    }

    /// `S → d → X`, `d` at `delayed(5)`, one token on `S`.
    fn delayed_step() -> (PetriNet, MarkingState) {
        use libpetri_core::timing::delayed;
        let s_ = Place::<()>::new("S");
        let x = Place::<()>::new("X");
        let d = Transition::builder("d")
            .input(one(&s_))
            .output(out_place(&x))
            .timing(delayed(5))
            .action(fork())
            .build();
        let net = PetriNet::builder("delayed_step").transition(d).build();
        (net, MarkingStateBuilder::new().tokens("S", 1).build())
    }

    #[test]
    fn deadlock_freedom_on_the_timed_graph_fires_out_of_a_delayed_class() {
        // [VER-023] AC3: the class holding S is not a deadlock — `d`'s interval
        // [5, ∞) has no upper bound, yet it still fires — so the confirmed trace
        // is `d`, not the empty run.
        let (net, m0) = delayed_step();
        let result = SmtVerifier::for_net(&net)
            .initial_marking(m0)
            .property(SmtProperty::DeadlockFree)
            .timed_counterexample_check(true)
            .verify();
        assert!(result.is_violated(), "{}", result.report);
        assert_eq!(result.counterexample_timing, Some(CounterexampleTiming::TimedConfirmed));
        assert_eq!(result.counterexample_transitions, ["d"]);
    }

    #[test]
    fn deadlock_freedom_spurious_under_timing_when_the_slow_branch_never_wins() {
        // [VER-023] AC3: `S → start → A`, `fast: A → DONE` at window(0, 2),
        // `slow: A → STUCK` at delayed(5), DONE a sink.
        use libpetri_core::timing::{delayed, window};
        let s_ = Place::<()>::new("S");
        let a = Place::<()>::new("A");
        let done = Place::<()>::new("DONE");
        let stuck = Place::<()>::new("STUCK");
        let net = PetriNet::builder("race")
            .transition(
                Transition::builder("start").input(one(&s_)).output(out_place(&a)).action(fork()).build(),
            )
            .transition(
                Transition::builder("fast")
                    .input(one(&a))
                    .output(out_place(&done))
                    .timing(window(0, 2))
                    .action(fork())
                    .build(),
            )
            .transition(
                Transition::builder("slow")
                    .input(one(&a))
                    .output(out_place(&stuck))
                    .timing(delayed(5))
                    .action(fork())
                    .build(),
            )
            .build();
        let verify = |check: bool| {
            SmtVerifier::for_net(&net)
                .initial_marking(MarkingStateBuilder::new().tokens("S", 1).build())
                .property(SmtProperty::DeadlockFree)
                .sink_places(["DONE".to_string()])
                .timed_counterexample_check(check)
                .verify()
        };
        let off = verify(false);
        let on = verify(true);
        assert!(off.is_violated() && on.is_violated(), "{}", on.report);
        assert_eq!(off.counterexample_timing, Some(CounterexampleTiming::UntimedAbstraction));
        assert_eq!(on.counterexample_timing, Some(CounterexampleTiming::SpuriousUnderTiming));
    }

    // === Total verification budget ([VER-013]) ===

    #[test]
    fn a_spent_total_budget_is_unknown_naming_the_step() {
        // Spent before the first step: charged to `net preparation`.
        let (net, m0) = clean_chain();
        let result = SmtVerifier::for_net(&net).initial_marking(m0).total_budget(0).verify();
        assert_eq!(
            result.verdict,
            Verdict::Unknown {
                reason: "total verification budget of 0 ms exhausted during net preparation".into()
            },
            "{}",
            result.report
        );
        assert!(
            result.report.starts_with("Total budget: 0 ms\n")
                && result.report.contains(
                    "\n=== RESULT ===\n\nUNKNOWN: total verification budget of 0 ms exhausted \
                     during net preparation\n"
                ),
            "{}",
            result.report
        );
        assert_eq!(result.route, VerificationRoute::Unavailable);
        // Timed: the same, whatever route would have run.
        let (net, m0) = watchdogs(1, 5);
        let result = SmtVerifier::for_net(&net)
            .initial_marking(m0)
            .property(no_timeout_0())
            .total_budget(0)
            .verify();
        assert_eq!(
            result.verdict,
            Verdict::Unknown {
                reason: "total verification budget of 0 ms exhausted during net preparation".into()
            },
            "{}",
            result.report
        );
        assert_eq!(result.counterexample_timing, None);
        // Without the option the report carries no budget line.
        let (net, m0) = clean_chain();
        let plain = SmtVerifier::for_net(&net).initial_marking(m0).verify();
        assert!(!plain.report.contains("Total budget:"), "{}", plain.report);
    }

    #[test]
    fn a_verdict_reached_within_the_total_budget_stands() {
        let (net, m0) = watchdogs(2, 5);
        let plain = SmtVerifier::for_net(&net)
            .initial_marking(m0.clone())
            .property(no_timeout_0())
            .verify();
        let budgeted = SmtVerifier::for_net(&net)
            .initial_marking(m0)
            .property(no_timeout_0())
            .total_budget(120_000)
            .verify();
        assert_eq!(budgeted.verdict, plain.verdict);
        assert_eq!(budgeted.route, plain.route);
    }

    // === Dead arcs ([CORE-037]) ===

    #[test]
    fn a_dead_reset_arc_is_a_report_warning_and_nothing_else() {
        let kill = Place::<()>::new("KILL");
        let ghost = Place::<()>::new("answer/IN");
        let hub_kill = Transition::builder("hub_kill")
            .input(one(&kill))
            .reset(libpetri_core::arc::reset(&ghost))
            .build();
        let net = PetriNet::builder("dead").transition(hub_kill).build();
        let line = "WARNING: reset arc of 'hub_kill' on 'answer/IN': no transition produces into \
                    or consumes from it and it starts empty; the arc has no effect.\n";
        let result = SmtVerifier::for_net(&net)
            .initial_marking(MarkingStateBuilder::new().tokens("KILL", 1).build())
            .verify();
        assert!(result.report.starts_with(line), "{}", result.report);
        assert_eq!(result.report.matches("WARNING: reset arc").count(), 1);
        // Seeded by the verification's own initial marking: not dead.
        let seeded = SmtVerifier::for_net(&net)
            .initial_marking(MarkingStateBuilder::new().tokens("KILL", 1).tokens("answer/IN", 1).build())
            .verify();
        assert!(!seeded.report.contains("WARNING: reset arc"), "{}", seeded.report);
        assert_eq!(seeded.verdict, result.verdict);
    }

    // === Arrivals(k) ([VER-006] AC9, AC10) ===

    fn verify_env_source(mode: EnvironmentAnalysisMode, property: SmtProperty) -> VerificationResult {
        SmtVerifier::for_net(&env_source_net())
            .environment_places(vec!["IN".into()])
            .environment_mode(mode)
            .property(property)
            .timeout(15_000)
            .verify()
    }

    /// AC9: `Arrivals(k)` bounds the total. The closed net is untimed with no
    /// environment place left, so the linear bound runs ahead of the enumeration
    /// ([VER-015] AC7) and proves it.
    #[test]
    fn arrivals_bounds_the_total_injected() {
        let k = 2;
        let arrivals = EnvironmentAnalysisMode::Arrivals { max_tokens: k };
        let proven = verify_env_source(arrivals.clone(), SmtProperty::place_bound("OUT", k));
        assert!(proven.is_proven(), "{}", proven.report);
        assert_eq!(proven.route, VerificationRoute::Structural, "{}", proven.report);
        assert!(
            proven.report.contains(
                "Environment: arrivals(2) — net closed before any route: env:arrive?[0]:IN from \
                 env:optional[0] (at most 2) (VER-006)\n"
            ),
            "{}",
            proven.report
        );

        let violated = verify_env_source(arrivals.clone(), SmtProperty::place_bound("OUT", k - 1));
        assert!(violated.is_violated(), "{}", violated.report);
        let fired = |name: &str| {
            violated.counterexample_transitions.iter().filter(|t| t.as_str() == name).count()
        };
        assert_eq!(fired("env:arrive?[0]:IN"), k, "{:?}", violated.counterexample_transitions);
        assert_eq!(fired("T"), k, "{:?}", violated.counterexample_transitions);

        // DeadlockFree with OUT a sink: the closed net comes to rest once every
        // arrival is delivered or declined, so no AC6 vacuity note.
        let dlf = SmtVerifier::for_net(&env_source_net())
            .environment_places(vec!["IN".into()])
            .environment_mode(arrivals)
            .sink_places(vec!["OUT".into()])
            .property(SmtProperty::DeadlockFree)
            .verify();
        assert!(dlf.is_proven(), "{}", dlf.report);
        assert!(!dlf.report.contains(QUIESCENCE_VACUITY_NOTE), "{}", dlf.report);
    }

    /// AC9 contrast: `Bounded(k)` caps what is resident, not the total.
    #[test]
    fn bounded_does_not_bound_the_total() {
        if !z3_available() {
            eprintln!("skipping bounded_does_not_bound_the_total: z3 binary not on PATH");
            return;
        }
        let bounded = EnvironmentAnalysisMode::Bounded { max_tokens: 2 };
        for bound in [1, 2] {
            let result = verify_env_source(bounded.clone(), SmtProperty::place_bound("OUT", bound));
            assert!(result.is_violated(), "bound {bound}\n{}", result.report);
        }
    }

    /// Arrivals are optional: a run may rest after fewer than `k` of them, the rest
    /// declined, so a count demanding exactly `k` at rest is violated.
    #[test]
    fn arrivals_is_at_most_k_at_quiescence_too() {
        let result = verify_env_source(
            EnvironmentAnalysisMode::Arrivals { max_tokens: 2 },
            SmtProperty::quiescent_count(vec!["OUT".into()], 2, Some(2), Vec::new()),
        );
        assert!(result.is_violated(), "{}", result.report);
        assert!(
            result.counterexample_transitions.iter().any(|t| t == "env:decline[0]"),
            "{:?}",
            result.counterexample_transitions
        );
    }

    /// `ArrivalsBetween(k, k)` is exact accounting: every arrival is mandatory, so a
    /// run rests only after all `k` were delivered and processed.
    #[test]
    fn arrivals_between_k_k_is_exactly_k_at_quiescence() {
        let result = verify_env_source(
            arrivals_between(2, 2),
            SmtProperty::quiescent_count(vec!["OUT".into()], 2, Some(2), Vec::new()),
        );
        assert!(result.is_proven(), "{}", result.report);
        assert!(
            result.report.contains(
                "Environment: arrivals(2..2) — net closed before any route: env:arrive[0]:IN from \
                 env:arrivals[0] (exactly 2) (VER-006)\n"
            ),
            "{}",
            result.report
        );
        // `ArrivalsBetween(1, 2)`: one arrival may still be declined.
        let partial = verify_env_source(
            arrivals_between(1, 2),
            SmtProperty::quiescent_count(vec!["OUT".into()], 2, Some(2), Vec::new()),
        );
        assert!(partial.is_violated(), "{}", partial.report);
        assert!(
            partial.counterexample_transitions.iter().any(|t| t == "env:decline[0]"),
            "{:?}",
            partial.counterexample_transitions
        );
        assert!(
            partial.report.contains(
                "Environment: arrivals(1..2) — net closed before any route: env:arrive[0]:IN from \
                 env:arrivals[0] (exactly 1), env:arrive?[0]:IN from env:optional[0] (at most 1) \
                 (VER-006)\n"
            ),
            "{}",
            partial.report
        );
        // ... but never fewer than the mandatory one.
        let at_least_one = verify_env_source(
            arrivals_between(1, 2),
            SmtProperty::quiescent_count(vec!["OUT".into()], 1, Some(2), Vec::new()),
        );
        assert!(at_least_one.is_proven(), "{}", at_least_one.report);
    }

    #[test]
    #[should_panic(expected = "min_tokens <= max_tokens")]
    fn arrivals_between_rejects_a_hand_built_max_below_min() {
        verify_env_source(
            EnvironmentAnalysisMode::ArrivalsBetween { min_tokens: 2, max_tokens: 1 },
            SmtProperty::place_bound("OUT", 0),
        );
    }

    #[test]
    fn arrivals_zero_injects_nothing() {
        let result = verify_env_source(
            EnvironmentAnalysisMode::Arrivals { max_tokens: 0 },
            SmtProperty::place_bound("OUT", 0),
        );
        assert!(result.is_proven(), "{}", result.report);
        assert!(result.report.contains(
            "Environment: arrivals(0) — nothing is injected; the environment places are ordinary \
             places (VER-006)"
        ));
    }

    #[test]
    #[should_panic(expected = "closing the net would add 'env:optional[0]'")]
    fn arrivals_refuses_a_name_the_net_already_declares() {
        let net = PetriNet::builder("taken")
            .transition(
                Transition::builder("T")
                    .input(one(&Place::<()>::new("IN")))
                    .input(one(&Place::<()>::new("env:optional[0]")))
                    .output(out_place(&Place::<()>::new("OUT")))
                    .action(fork())
                    .build(),
            )
            .build();
        SmtVerifier::for_net(&net)
            .environment_places(vec!["IN".into()])
            .environment_mode(EnvironmentAnalysisMode::Arrivals { max_tokens: 1 })
            .verify();
    }

    /// AC10, Route B: an arrival into a match key is not a mint; decline by name.
    #[test]
    fn arrivals_into_a_coloured_place_is_declined_by_route_b() {
        let result = verify_env_witness(
            EnvWitness::KeyedOnIn,
            slot_marking(),
            EnvironmentAnalysisMode::Arrivals { max_tokens: 1 },
            SmtProperty::unreachable(vec!["accepted".to_string()]),
        );
        assert_declined(
            &result,
            "environment place 'IN' carries ν-names (a match key or carrier place) and is fed by \
             arrivals(k)",
        );
    }

    /// AC10, Route A: the coloured encoding declines to the flat one and says why.
    #[test]
    fn arrivals_into_a_coloured_place_is_not_coloured_by_route_a() {
        if !z3_available() {
            eprintln!("skipping arrivals Route A: z3 binary not on PATH");
            return;
        }
        let result = SmtVerifier::for_net(&route_b_env_witness(EnvWitness::KeyedOnIn))
            .initial_marking(slot_marking())
            .environment_places(vec!["IN".into()])
            .environment_mode(EnvironmentAnalysisMode::Arrivals { max_tokens: 1 })
            .budget_place("slot")
            .property(SmtProperty::unreachable(vec!["accepted".to_string()]))
            .timeout(15_000)
            .verify();
        assert!(
            result.report.contains(
                "ν-encoding: name-blind over-approximation (environment place 'IN' carries ν-names"
            ),
            "{}",
            result.report
        );
        assert_ne!(result.route, VerificationRoute::NuScg, "{}", result.report);
    }

    // === Verdicts from a truncated graph ([VER-017], [VER-012] AC3, [VER-023]) ===

    /// `gen: G → G, A`, one token on `G`: an unbounded producer whose graph never
    /// closes.
    fn unbounded_producer(timed: bool) -> (PetriNet, MarkingState) {
        let g = Place::<()>::new("G");
        let a = Place::<()>::new("A");
        let t = Transition::builder("gen")
            .input(one(&g))
            .output(and(vec![out_place(&g), out_place(&a)]))
            .action(fork());
        let t = if timed { t.timing(libpetri_core::timing::delayed(1)) } else { t };
        let net = PetriNet::builder("gen").transition(t.build()).build();
        (net, MarkingStateBuilder::new().tokens("G", 1).build())
    }

    /// [VER-017] AC11: a safety violation in the explored prefix stands.
    #[test]
    fn enumeration_reads_a_violation_off_a_truncated_graph() {
        let (net, m0) = unbounded_producer(false);
        let result = SmtVerifier::for_net(&net)
            .initial_marking(m0)
            .property(SmtProperty::place_bound("A", 2))
            .enumeration_max_classes(50)
            .verify();
        assert!(result.is_violated(), "{}", result.report);
        assert_eq!(result.route, VerificationRoute::Enumeration, "{}", result.report);
        assert_eq!(result.counterexample_transitions, vec!["gen", "gen", "gen"]);
        assert_eq!(result.counterexample_confirmed, Some(true));
        assert!(
            result.report.contains(
                "the state-class graph was truncated at 50 classes; the violation was found in the \
                 explored prefix."
            ),
            "{}",
            result.report
        );
    }

    /// [VER-017] AC11: a frontier class is never read as quiescent. Every class of
    /// the producer's graph enables `gen`, but the last ones stored were never
    /// expanded; a deadlock read off them would be false.
    #[test]
    fn enumeration_never_reads_a_frontier_class_as_dead() {
        let (net, m0) = unbounded_producer(false);
        let result = SmtVerifier::for_net(&net)
            .initial_marking(m0)
            .property(SmtProperty::DeadlockFree)
            .enumeration_max_classes(50)
            .timeout(5_000)
            .verify();
        assert!(!result.is_violated() || result.route != VerificationRoute::Enumeration, "{}", result.report);
        assert!(
            result.report.contains(
                "Bounded state-space enumeration truncated at 50 classes (VER-017); verifying via \
                 the SMT pipeline."
            ),
            "{}",
            result.report
        );
    }

    /// [VER-017] AC8: a cached truncation keeps its prefix. A later query at the
    /// same budget builds nothing and still finds the violation; one at a smaller
    /// budget reads the larger remembered prefix.
    #[test]
    fn a_cached_truncation_answers_from_its_prefix() {
        let (net, m0) = unbounded_producer(false);
        let cache = StateSpaceCache::new();
        let query = |bound: usize, budget: usize| {
            SmtVerifier::for_net(&net)
                .initial_marking(m0.clone())
                .property(SmtProperty::place_bound("A", bound))
                .enumeration_max_classes(budget)
                .state_space_cache(&cache)
                .verify()
        };
        let first = query(2, 50);
        assert!(first.is_violated() && first.route == VerificationRoute::Enumeration);
        assert_eq!(cache.build_count(), 1);
        assert_eq!(cache.len(), 1);

        let second = query(5, 50);
        assert!(second.is_violated(), "{}", second.report);
        assert_eq!(second.route, VerificationRoute::Enumeration, "{}", second.report);
        assert_eq!(second.counterexample_transitions.len(), 6);
        assert!(
            second.report.contains(
                "Bounded state-space enumeration: cached truncation at 50 classes (VER-017); its \
                 explored prefix (50 classes) was read.\n"
            ),
            "{}",
            second.report
        );
        // A smaller budget reads the larger remembered prefix: a real firing
        // sequence an uncached query at 30 classes would not reach.
        let smaller = query(40, 30);
        assert!(smaller.is_violated(), "{}", smaller.report);
        assert_eq!(smaller.counterexample_transitions.len(), 41);
        assert_eq!(cache.build_count(), 1, "answered from the cache");
    }

    /// The class count Route B's report prints.
    fn route_b_class_count(report: &str) -> usize {
        report
            .lines()
            .find_map(|l| l.strip_prefix("Name-partition state classes: "))
            .and_then(|n| n.trim().parse().ok())
            .unwrap_or_else(|| panic!("no class count in\n{report}"))
    }

    /// [VER-012]: PNID Fig. 11(b) never closes; the bound is violated three mints
    /// deep. Route B checks each class as it is discovered and stops there, at the
    /// default class cap, instead of filling the cap first.
    #[test]
    fn route_b_stops_at_the_first_violating_class() {
        let (net, m0) = crate::name_state_class_graph::tests::fig11b();
        let result = SmtVerifier::for_net(&net)
            .mint_transition("create_order")
            .initial_marking(m0)
            .property(SmtProperty::place_bound("order_clerk", 2))
            .verify();
        assert!(result.is_violated(), "{}", result.report);
        assert_eq!(result.route, VerificationRoute::NuScg, "{}", result.report);
        assert_eq!(
            result.counterexample_transitions,
            vec!["create_order", "create_order", "create_order"]
        );
        assert_eq!(result.counterexample_trace.len(), 4);
        let classes = route_b_class_count(&result.report);
        assert!(classes < 50, "{classes} classes\n{}", result.report);
        assert!(
            result.report.contains(&format!(
                "Route B stopped at the first violating class after {classes} classes (VER-012)."
            )),
            "{}",
            result.report
        );
        assert!(!result.report.contains("truncated"), "{}", result.report);
    }

    /// The early stop at a small cap: the violation is found before the cap is
    /// reached, so the stop line replaces the truncation note.
    #[test]
    fn route_b_stops_before_a_small_cap() {
        let (net, m0) = crate::name_state_class_graph::tests::fig11b();
        let result = SmtVerifier::for_net(&net)
            .mint_transition("create_order")
            .initial_marking(m0)
            .property(SmtProperty::place_bound("order_clerk", 2))
            .nu_max_classes(50)
            .verify();
        assert!(result.is_violated(), "{}", result.report);
        assert_eq!(
            result.counterexample_transitions,
            vec!["create_order", "create_order", "create_order"]
        );
        assert!(result.report.contains("Route B stopped at the first violating class"), "{}", result.report);
        assert!(!result.report.contains("truncated at nu_max_classes=50 classes"), "{}", result.report);
    }

    /// [VER-012] AC3: a quiescence property is never violated by a frontier class.
    /// `create_order` is enabled in every class of Fig. 11(b), so the truncated
    /// graph holds no dead class; its unexpanded frontier would look like one.
    #[test]
    fn route_b_never_reads_a_frontier_class_as_dead() {
        let (net, m0) = crate::name_state_class_graph::tests::fig11b();
        let result = SmtVerifier::for_net(&net)
            .mint_transition("create_order")
            .initial_marking(m0)
            .sink_places(vec!["send_done".into()])
            .property(SmtProperty::DeadlockFree)
            .nu_max_classes(50)
            .verify();
        let Verdict::Unknown { reason } = &result.verdict else {
            panic!("expected Unknown, got {:?}\n{}", result.verdict, result.report);
        };
        assert!(reason.contains("truncated at nu_max_classes=50 classes"), "{reason}");
        // No early stop for quiescence: the build fills the cap, as before.
        assert!(route_b_class_count(&result.report) >= 50, "{}", result.report);
    }

    /// [VER-023] AC4: a truncated timed graph whose prefix violates confirms.
    #[test]
    fn the_timed_check_confirms_a_violation_in_a_truncated_prefix() {
        if !z3_available() {
            eprintln!("skipping the timed prefix check: z3 binary not on PATH");
            return;
        }
        let (net, m0) = unbounded_producer(true);
        let result = SmtVerifier::for_net(&net)
            .initial_marking(m0)
            .property(SmtProperty::place_bound("A", 2))
            .enumeration_max_classes(50)
            .timed_counterexample_check(true)
            .timeout(15_000)
            .verify();
        assert!(result.is_violated(), "{}", result.report);
        assert_eq!(result.counterexample_timing, Some(CounterexampleTiming::TimedConfirmed));
        assert_eq!(result.counterexample_transitions, vec!["gen", "gen", "gen"]);
        assert!(
            result.report.contains(
                "CONFIRMED: the timed state-class graph, truncated at 50 classes \
                 (enumeration_max_classes), reaches a violating class in its explored prefix."
            ),
            "{}",
            result.report
        );
    }

    // === Cancellation ([VER-013]) ===

    #[test]
    fn a_token_cancelled_before_the_call_returns_at_once() {
        let (net, m0) = unbounded_producer(false);
        let token = CancelToken::new();
        token.cancel();
        let result = SmtVerifier::for_net(&net)
            .initial_marking(m0)
            .property(SmtProperty::place_bound("A", 2))
            .cancel_token(&token)
            .verify();
        let Verdict::Unknown { reason } = &result.verdict else {
            panic!("expected Unknown, got {:?}\n{}", result.verdict, result.report);
        };
        assert_eq!(reason, "verification cancelled during net preparation");
        assert!(
            result.report.contains("UNKNOWN: verification cancelled during net preparation"),
            "{}",
            result.report
        );
    }

    /// A call cancelled before it starts, or given a zero total budget, returns the
    /// stop's reason at once — before any other exit, including the refusal of a
    /// property naming a place the net does not have.
    #[test]
    fn a_stop_before_the_call_wins_over_the_absent_place_refusal() {
        let (net, m0) = unbounded_producer(false);
        let token = CancelToken::new();
        token.cancel();
        let cancelled = SmtVerifier::for_net(&net)
            .initial_marking(m0.clone())
            .property(SmtProperty::place_bound("NO_SUCH_PLACE", 2))
            .cancel_token(&token)
            .verify();
        assert!(
            matches!(&cancelled.verdict, Verdict::Unknown { reason }
                if reason == "verification cancelled during net preparation"),
            "{:?}\n{}",
            cancelled.verdict,
            cancelled.report
        );
        let spent = SmtVerifier::for_net(&net)
            .initial_marking(m0)
            .property(SmtProperty::place_bound("NO_SUCH_PLACE", 2))
            .total_budget(0)
            .verify();
        assert!(
            matches!(&spent.verdict, Verdict::Unknown { reason }
                if reason == "total verification budget of 0 ms exhausted during net preparation"),
            "{:?}\n{}",
            spent.verdict,
            spent.report
        );
    }

    /// Cancels `token` from another thread after `after_ms`.
    fn cancel_later(token: &CancelToken, after_ms: u64) -> std::thread::JoinHandle<()> {
        let token = token.clone();
        std::thread::spawn(move || {
            std::thread::sleep(std::time::Duration::from_millis(after_ms));
            token.cancel();
        })
    }

    /// AC12: cancellation stops an enumeration build at its next poll and leaves the
    /// state-space cache as it found it.
    #[test]
    fn cancellation_stops_an_enumeration_build_and_leaves_the_cache() {
        let (net, m0) = unbounded_producer(false);
        let cache = StateSpaceCache::new();
        let token = CancelToken::new();
        let canceller = cancel_later(&token, 200);
        let result = SmtVerifier::for_net(&net)
            .initial_marking(m0)
            .property(SmtProperty::place_bound("A", usize::MAX - 1))
            .enumeration_max_classes(usize::MAX)
            .state_space_cache(&cache)
            .cancel_token(&token)
            .verify();
        canceller.join().unwrap();
        let Verdict::Unknown { reason } = &result.verdict else {
            panic!("expected Unknown, got {:?}\n{}", result.verdict, result.report);
        };
        assert_eq!(reason, "verification cancelled during state-space enumeration");
        assert!(result.report.contains("classes by cancellation (VER-013)"), "{}", result.report);
        assert!(cache.is_empty(), "a cancelled build is not a truncation");
    }

    /// AC12 for Route B. The bound holds on every class, so the build runs until
    /// the cancellation arrives (a violated one would stop at its first violating
    /// class, [VER-012]); a stopped graph is not a truncation, and the verdict is
    /// the cancellation's `Unknown`.
    #[test]
    fn cancellation_stops_a_route_b_build() {
        let (net, m0) = crate::name_state_class_graph::tests::fig11b();
        let token = CancelToken::new();
        let canceller = cancel_later(&token, 200);
        let result = SmtVerifier::for_net(&net)
            .mint_transition("create_order")
            .initial_marking(m0)
            .property(SmtProperty::place_bound("order_clerk", usize::MAX - 1))
            .nu_max_classes(usize::MAX)
            .cancel_token(&token)
            .verify();
        canceller.join().unwrap();
        let Verdict::Unknown { reason } = &result.verdict else {
            panic!("expected Unknown, got {:?}\n{}", result.verdict, result.report);
        };
        assert_eq!(reason, "verification cancelled during Route B (ν name-partition graph)");
    }

    /// [NU-050] AC5's key drain: `F1` mints a name onto `A` and `B`, `F2` one onto `A`
    /// and `ready`, and `J` joins `A` and `B` by name, draining `A`. Route B declines it.
    fn key_drain_net() -> PetriNet {
        let name = |s: &String| libpetri_core::name::NameId::new(s.clone());
        let (go1, go2, budget) = (Place::<()>::new("go1"), Place::<()>::new("go2"), Place::<()>::new("budget"));
        let (a, b) = (Place::<String>::new("A"), Place::<String>::new("B"));
        let (ready, done, x) = (Place::<()>::new("ready"), Place::<()>::new("done"), Place::<()>::new("X"));
        let f1 = Transition::builder("F1")
            .input(one(&go1))
            .input(one(&budget))
            .output(and(vec![out_place(&a), out_place(&b)]))
            .action(fork())
            .build();
        let f2 = Transition::builder("F2")
            .input(one(&go2))
            .input(one(&budget))
            .output(and(vec![out_place(&a), out_place(&ready)]))
            .action(fork())
            .build();
        let j = Transition::builder("J")
            .input(libpetri_core::input::at_least(1, &a))
            .input(one(&b))
            .input(one(&ready))
            .match_spec(libpetri_core::match_spec::MatchSpec::builder().key(&a, name).key(&b, name).build())
            .output(out_place(&done))
            .action(fork())
            .build();
        let g = Transition::builder("G").input(one(&a)).input(one(&done)).output(out_place(&x)).action(fork()).build();
        PetriNet::builder("drain").transitions([f1, f2, j, g]).build()
    }

    /// [VER-013] / [NU-050]: a stop as the Route B that decides a name-blind `Violated`
    /// starts is Route B not deciding. The run that fires no join stays `Violated`; the
    /// one that fires `J` is `Unknown`, its reason naming `J` and the stop charged to
    /// the step that was running before Route B (VER-013), which `finish` keeps.
    #[test]
    fn a_stop_in_the_confirming_route_b_is_route_b_not_deciding() {
        if !z3_available() {
            eprintln!("skipping a_stop_in_the_confirming_route_b_is_route_b_not_deciding: z3 not available");
            return;
        }
        let net = key_drain_net();
        for depth in [8, 0] {
            let verify = |bound: &str| {
                let token = CancelToken::new();
                SmtVerifier::for_net(&net)
                    .initial_marking(MarkingStateBuilder::new().tokens("go1", 1).tokens("go2", 1).tokens("budget", 2).build())
                    .mint_transitions(["F1".to_string(), "F2".to_string()])
                    .fragment_mode(FragmentMode::Extended)
                    .carrier_places(Vec::new())
                    .assume_atomic_firing(true)
                    .budget_place("budget")
                    .witness_depth(depth)
                    .property(SmtProperty::place_bound(bound, 0))
                    .timeout(15_000)
                    .cancel_token(&token)
                    .cancel_at_confirmation()
                    .verify()
            };
            let kept = verify("B");
            assert!(kept.is_violated(), "depth {depth}: {:?}\n{}", kept.verdict, kept.report);
            assert!(kept.report.contains("the counterexample fires no matched (ν-join) transition"), "{}", kept.report);

            let unknown = verify("done");
            let Verdict::Unknown { reason } = &unknown.verdict else {
                panic!("depth {depth}: expected Unknown, got {:?}\n{}", unknown.verdict, unknown.report);
            };
            assert!(reason.contains("fires the matched transition(s) 'J'"), "depth {depth}: {reason}");
            // The poll on entering Route B finds the stop, so it is charged to the step
            // that was running: the witness phase, or the IC3/PDR query at depth 0.
            let step = if depth > 0 { "witness phase" } else { "IC3/PDR query" };
            assert!(
                reason.ends_with(&format!("Route B did not decide: verification cancelled during {step} (NU-050)")),
                "depth {depth}: {reason}"
            );
            assert_eq!(unknown.report.matches("=== RESULT ===").count(), 0, "depth {depth}\n{}", unknown.report);
        }
    }
}
