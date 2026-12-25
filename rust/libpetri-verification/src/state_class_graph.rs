use std::collections::{HashMap, HashSet, VecDeque};

use libpetri_core::input::{self, In};
use libpetri_core::petri_net::{PetriNet, require_output_producing_actions};
use libpetri_core::timing::Timing;
use libpetri_core::transition::Transition;

use crate::branch_outcomes::{self, Outcome};
use crate::dbm::Dbm;
use crate::environment::EnvironmentAnalysisMode;
use crate::marking_state::MarkingState;
use crate::rest_transitions::RestGuard;
use crate::shared_names::{name_ordinals, shared_name_refusal};
use crate::state_class::StateClass;
use crate::stubborn_sets::StubbornSets;

/// Edge in the state class graph representing a transition firing.
#[derive(Debug, Clone)]
pub struct StateClassEdge {
    pub from: usize,
    pub to: usize,
    pub transition_name: String,
    pub branch_index: usize,
}

/// Options for [`StateClassGraph::build_with_options`]. The default is the timed
/// graph every other constructor builds.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct StateClassGraphOptions {
    /// Explore the **untimed** reachable set: every clock gets `immediate()`'s `[0, ∞)`,
    /// so the graph holds exactly the markings the untimed encoders reason about
    /// ([VER-004]) and its verdicts are the untimed claim ([VER-022]). A no-op on a net
    /// of immediate transitions.
    pub untimed: bool,
}

/// The timing a clock is given: the transition's own, or `immediate()` when exploring
/// untimed.
fn clock_timing(t: &Transition, untimed: bool) -> Timing {
    if untimed { Timing::Immediate } else { *t.timing() }
}

/// State Class Graph implementing the Berthomieu-Diaz (1991) algorithm.
///
/// BFS exploration with deduplication by canonical key (marking + firing domain).
#[derive(Debug)]
pub struct StateClassGraph {
    classes: Vec<StateClass>,
    edges: Vec<StateClassEdge>,
    /// Edge for edge, which transition of its name fired, counted from 0 in net order: two
    /// transitions can share a name ([CORE-021]).
    edge_ordinals: Vec<usize>,
    /// Why no verdict is read off this graph when its net has two transitions of one name
    /// ([VER-001]).
    shared_name: Option<String>,
    successors: HashMap<usize, Vec<usize>>,
    predecessors: HashMap<usize, Vec<usize>>,
    complete: bool,
    /// How many classes were expanded: their successors are all recorded. The
    /// worklist is first-in-first-out, so these are exactly the classes
    /// `0 .. expanded` ([VER-017] "Verdicts from a truncated graph").
    expanded: usize,
    /// Whether the total budget or a cancellation stopped the build ([VER-013]):
    /// not a truncation at the class budget.
    stopped: bool,
}

impl StateClassGraph {
    pub fn new() -> Self {
        Self {
            classes: Vec::new(),
            edges: Vec::new(),
            edge_ordinals: Vec::new(),
            shared_name: None,
            successors: HashMap::new(),
            predecessors: HashMap::new(),
            complete: true,
            expanded: 0,
            stopped: false,
        }
    }

    /// Builds the state class graph for a Time Petri Net using BFS exploration.
    ///
    /// The graph is built for the net as given, and every firing is one atomic step. The
    /// executor consumes at the start of an action and deposits at its completion, and other
    /// transitions can fire in between ([VER-004], [VER-010] AC4). To get that two-step firing,
    /// call [`crate::in_flight::split_in_flight`] first and build the graph of the net it
    /// returns; its refused case means no graph of this kind is faithful to the executor.
    /// `SmtVerifier` does this itself.
    pub fn build(net: &PetriNet, initial_marking: &MarkingState, max_classes: usize) -> Self {
        Self::build_with_env(
            net,
            initial_marking,
            max_classes,
            &[],
            &EnvironmentAnalysisMode::Ignore,
        )
    }

    /// Builds with environment place support.
    ///
    /// # Panics
    /// Panics per **CORE-043** if a transition declares an output spec but carries
    /// `passthrough()`: the graph derives production from the `Out` spec, so such a net
    /// would be explored as if it produced tokens it can never emit.
    pub fn build_with_env(
        net: &PetriNet,
        initial_marking: &MarkingState,
        max_classes: usize,
        env_places: &[&str],
        env_mode: &EnvironmentAnalysisMode,
    ) -> Self {
        Self::build_with_options(
            net,
            initial_marking,
            max_classes,
            env_places,
            env_mode,
            StateClassGraphOptions::default(),
        )
    }

    /// [`StateClassGraph::build_with_env`] with [`StateClassGraphOptions`], e.g. the
    /// untimed exploration.
    ///
    /// # Panics
    /// Panics per **CORE-043**, as [`StateClassGraph::build_with_env`] does.
    pub fn build_with_options(
        net: &PetriNet,
        initial_marking: &MarkingState,
        max_classes: usize,
        env_places: &[&str],
        env_mode: &EnvironmentAnalysisMode,
        options: StateClassGraphOptions,
    ) -> Self {
        Self::build_core(net, initial_marking, max_classes, env_places, env_mode, options, None, None)
    }

    /// [`StateClassGraph::build`] under the guard of the rest transitions ([VER-026]): a
    /// class that enables a blocking transition expands no listed one.
    #[cfg_attr(not(feature = "z3"), allow(dead_code))]
    pub(crate) fn build_at_rest(
        net: &PetriNet,
        initial_marking: &MarkingState,
        max_classes: usize,
        rest: Option<&RestGuard>,
    ) -> Self {
        Self::build_core(
            net,
            initial_marking,
            max_classes,
            &[],
            &EnvironmentAnalysisMode::Ignore,
            StateClassGraphOptions::default(),
            None,
            rest,
        )
    }

    /// The untimed-net graph that expands, at each class, only the enabled
    /// transitions of one stubborn set ([VER-024]). It keeps every reachable dead
    /// marking but not every reachable class, so only a quiescence property may read
    /// it. With `rest` ([VER-026]) a stubborn set is chosen among the unlisted
    /// transitions, at a class that enables a blocking one; a class at rest expands every
    /// enabled transition.
    #[cfg_attr(not(feature = "z3"), allow(dead_code))]
    pub(crate) fn build_stubborn(
        net: &PetriNet,
        initial_marking: &MarkingState,
        max_classes: usize,
        rest: Option<&RestGuard>,
    ) -> Self {
        let stubborn = StubbornSets::new(net, rest.map(|r| &r.listed));
        Self::build_core(
            net,
            initial_marking,
            max_classes,
            &[],
            &EnvironmentAnalysisMode::Ignore,
            StateClassGraphOptions::default(),
            Some(&stubborn),
            rest,
        )
    }

    /// The breadth-first build behind every constructor: with `stubborn`, a class expands
    /// only the enabled transitions its stubborn set selects; `rest` guards the listed ones
    /// ([VER-026]).
    #[allow(clippy::too_many_arguments)]
    fn build_core(
        net: &PetriNet,
        initial_marking: &MarkingState,
        max_classes: usize,
        env_places: &[&str],
        env_mode: &EnvironmentAnalysisMode,
        options: StateClassGraphOptions,
        stubborn: Option<&StubbornSets>,
        rest: Option<&RestGuard>,
    ) -> Self {
        require_output_producing_actions(net);
        env_mode.reject_arrivals(env_places.len(), "StateClassGraph::build");

        let env_set: HashSet<&str> = env_places.iter().copied().collect();
        let untimed = options.untimed;
        let (initial_class, initial_enabled) = initial_state_class(net, initial_marking, &env_set, env_mode, untimed);

        let mut graph = StateClassGraph::new();
        graph.shared_name = shared_name_refusal(net).map(|(_, reason)| reason);
        let ordinals = name_ordinals(net);
        let initial_key = initial_class.canonical_key();

        graph.classes.push(initial_class);
        let mut class_keys: HashMap<String, usize> = HashMap::new();
        class_keys.insert(initial_key, 0);
        graph.successors.insert(0, Vec::new());
        graph.predecessors.insert(0, Vec::new());

        // Each class with the net indices of its enabled transitions: a name can name two
        // transitions ([CORE-021]).
        let mut queue: VecDeque<(usize, Vec<usize>)> = VecDeque::new();
        queue.push_back((0, initial_enabled));

        while let Some((current_idx, enabled)) = queue.pop_front() {
            if graph.classes.len() >= max_classes {
                graph.complete = false;
                break;
            }
            // [VER-013]: the total budget ran out or the caller cancelled. Not a
            // truncation: the graph says nothing, not even about its prefix.
            if crate::total_budget::cut() {
                graph.complete = false;
                graph.stopped = true;
                break;
            }

            let current = graph.classes[current_idx].clone();
            let working = rest.is_none_or(|r| enabled.iter().any(|&t| r.blocks(&net.transitions()[t])));
            let guard = if working { rest } else { None };
            let selected = stubborn.filter(|_| working).map(|s| s.select(&current.marking, &enabled));

            for (clock_idx, &fired) in enabled.iter().enumerate() {
                let transition = &net.transitions()[fired];
                if guard.is_some_and(|r| r.lists(transition)) {
                    continue;
                }
                if selected.as_ref().is_some_and(|s| !s[clock_idx]) {
                    continue;
                }

                // Expand XOR branches into virtual transitions
                let virtual_transitions = expand_transition(transition);

                for (branch_index, outcome) in virtual_transitions {
                    let (successor, successor_enabled) = compute_successor(
                        net,
                        &current,
                        &enabled,
                        clock_idx,
                        &outcome,
                        &env_set,
                        env_mode,
                        untimed,
                    );

                    if successor.is_empty() {
                        continue;
                    }

                    let key = successor.canonical_key();

                    let target_idx = if let Some(&existing_idx) = class_keys.get(&key) {
                        existing_idx
                    } else {
                        let idx = graph.classes.len();
                        class_keys.insert(key, idx);
                        graph.classes.push(successor);
                        graph.successors.insert(idx, Vec::new());
                        graph.predecessors.insert(idx, Vec::new());
                        queue.push_back((idx, successor_enabled));
                        idx
                    };

                    graph.edges.push(StateClassEdge {
                        from: current_idx,
                        to: target_idx,
                        transition_name: transition.name().to_string(),
                        branch_index,
                    });
                    graph.edge_ordinals.push(ordinals[fired]);
                    graph
                        .successors
                        .entry(current_idx)
                        .or_default()
                        .push(target_idx);
                    graph
                        .predecessors
                        .entry(target_idx)
                        .or_default()
                        .push(current_idx);
                }
            }
            graph.expanded += 1;
        }

        graph
    }

    /// Returns the number of state classes.
    pub fn class_count(&self) -> usize {
        self.classes.len()
    }

    /// Returns the state classes.
    pub fn classes(&self) -> &[StateClass] {
        &self.classes
    }

    /// Returns all edges.
    pub fn edges(&self) -> &[StateClassEdge] {
        &self.edges
    }

    /// Returns whether the graph was fully explored (not truncated).
    pub fn is_complete(&self) -> bool {
        self.complete
    }

    /// How many classes the build expanded, with all their successors recorded.
    /// The worklist is first-in-first-out, so they are the classes
    /// `0 .. expanded_count()`; the rest of an incomplete graph is its frontier,
    /// whose successors nobody computed. Every class of a closed graph is
    /// expanded.
    pub fn expanded_count(&self) -> usize {
        self.expanded
    }

    /// Whether the total verification budget or a cancellation stopped the build
    /// ([VER-013]). Such a graph is incomplete but not truncated at its class
    /// budget, and no verdict is read off it.
    pub fn is_stopped(&self) -> bool {
        self.stopped
    }

    /// Returns successor class indices for a given class.
    pub fn successors(&self, class_idx: usize) -> &[usize] {
        self.successors
            .get(&class_idx)
            .map_or(&[], |v| v.as_slice())
    }

    /// Returns predecessor class indices for a given class.
    pub fn predecessors(&self, class_idx: usize) -> &[usize] {
        self.predecessors
            .get(&class_idx)
            .map_or(&[], |v| v.as_slice())
    }

    /// Checks if a marking is reachable (exists in any state class).
    pub fn is_reachable(&self, marking: &MarkingState) -> bool {
        self.classes.iter().any(|sc| sc.marking == *marking)
    }

    /// Returns all unique reachable markings.
    pub fn reachable_markings(&self) -> Vec<&MarkingState> {
        let mut seen = HashSet::new();
        let mut result = Vec::new();
        for sc in &self.classes {
            let key = sc.marking.canonical_key();
            if seen.insert(key) {
                result.push(&sc.marking);
            }
        }
        result
    }

    /// Returns the edge count.
    pub fn edge_count(&self) -> usize {
        self.edges.len()
    }

    /// Returns the enabled transition names for a state class.
    pub fn enabled_transitions(&self, class_idx: usize) -> &[String] {
        &self.classes[class_idx].enabled_transitions
    }

    /// Returns edges from a given class that fired a specific transition name.
    pub fn branch_edges(&self, class_idx: usize, transition_name: &str) -> Vec<&StateClassEdge> {
        self.edges
            .iter()
            .filter(|e| e.from == class_idx && e.transition_name == transition_name)
            .collect()
    }

    /// Every edge that fires the `ordinal`-th transition named `name`, counted from 0 in net
    /// order.
    pub(crate) fn edges_of<'g>(&'g self, name: &'g str, ordinal: usize) -> impl Iterator<Item = &'g StateClassEdge> {
        self.edges
            .iter()
            .zip(&self.edge_ordinals)
            .filter(move |(e, o)| **o == ordinal && e.transition_name == name)
            .map(|(e, _)| e)
    }

    /// Why no verdict is read off this graph ([VER-001]), if its net has two transitions of one
    /// name.
    pub(crate) fn shared_name(&self) -> Option<&str> {
        self.shared_name.as_deref()
    }
}

impl Default for StateClassGraph {
    fn default() -> Self {
        Self::new()
    }
}

// ==================== Internal Functions ====================

/// Builds the initial state class (enabled set + firing-domain DBM after letting
/// time pass) for a net and marking, with the net indices of its enabled transitions,
/// clock for clock. Shared by the plain SCG and the name-aware
/// ν-partition SCG ([`crate::name_state_class_graph`]). `untimed` gives every clock
/// the `immediate()` interval ([`StateClassGraphOptions::untimed`]).
pub(crate) fn initial_state_class(
    net: &PetriNet,
    initial_marking: &MarkingState,
    env_set: &HashSet<&str>,
    env_mode: &EnvironmentAnalysisMode,
    untimed: bool,
) -> (StateClass, Vec<usize>) {
    let mut enabled: Vec<usize> = net
        .transitions()
        .iter()
        .enumerate()
        .filter(|(_, t)| is_enabled(t, initial_marking, env_set, env_mode))
        .map(|(i, _)| i)
        .collect();
    if let Some(order) = canonical_order(&enabled, net) {
        enabled = permute(&enabled, &order);
    }
    let names = transition_names(net, &enabled);
    let (lower_bounds, upper_bounds) = clock_bounds(net, &enabled, untimed);
    let base_dbm = Dbm::create(names.clone(), &lower_bounds, &upper_bounds);
    // Class-relative earliest-ready time of each enabled clock, captured BEFORE
    // `let_time_pass()` zeroes the DBM lower bounds ([NU-052] residual-earliest).
    let ready_earliest: Vec<f64> = (0..enabled.len()).map(|k| base_dbm.lower_bound(k)).collect();
    let initial_dbm = base_dbm.let_time_pass();
    (StateClass::new(initial_marking.clone(), initial_dbm, names, ready_earliest), enabled)
}

/// The names of the transitions at `indices` of `net`.
fn transition_names(net: &PetriNet, indices: &[usize]) -> Vec<String> {
    indices.iter().map(|&i| net.transitions()[i].name().to_string()).collect()
}

/// Earliest and latest firing times (seconds) of the clocks of the transitions at
/// `indices` of `net`.
fn clock_bounds(net: &PetriNet, indices: &[usize], untimed: bool) -> (Vec<f64>, Vec<f64>) {
    indices
        .iter()
        .map(|&i| clock_timing(&net.transitions()[i], untimed))
        .map(|timing| (timing.earliest() as f64 / 1000.0, timing.latest() as f64 / 1000.0))
        .unzip()
}

/// The canonical clock order of an enabled set ([VER-010] AC1): ascending by
/// transition name (byte order, which is code-point order for UTF-8), two transitions of
/// one name in net order. Returns the permutation as indices into `enabled`, which holds
/// net indices, or `None` when it is already in order, the common case, which then
/// costs no allocation.
pub(crate) fn canonical_order(enabled: &[usize], net: &PetriNet) -> Option<Vec<usize>> {
    let key = |i: usize| (net.transitions()[i].name(), i);
    if enabled.windows(2).all(|w| key(w[0]) <= key(w[1])) {
        return None;
    }
    let mut order: Vec<usize> = (0..enabled.len()).collect();
    order.sort_by_key(|&k| key(enabled[k]));
    Some(order)
}

fn permute<T: Clone>(items: &[T], order: &[usize]) -> Vec<T> {
    order.iter().map(|&i| items[i].clone()).collect()
}

pub(crate) fn is_enabled(
    transition: &libpetri_core::transition::Transition,
    marking: &MarkingState,
    env_places: &HashSet<&str>,
    env_mode: &EnvironmentAnalysisMode,
) -> bool {
    for spec in transition.input_specs() {
        let required = input::required_count(spec);
        if !check_place_enabled(spec.place_name(), required, marking, env_places, env_mode) {
            return false;
        }
    }
    for arc in transition.reads() {
        if !check_place_enabled(arc.place.name(), 1, marking, env_places, env_mode) {
            return false;
        }
    }
    for arc in transition.inhibitors() {
        if marking.count(arc.place.name()) > 0 {
            return false;
        }
    }
    true
}

/// Whether `place` can supply `required` tokens ([VER-006] AC3). An environment place
/// under `AlwaysAvailable` always can; under `Bounded(k)` it can exactly when `required <= k`,
/// whatever it holds (the executor's answer only within the AC3 premises `SmtVerifier` checks);
/// under `Ignore` it is an ordinary place. Mirrors Java `StateClassGraph.checkPlaceEnabled`.
fn check_place_enabled(
    place: &str,
    required: usize,
    marking: &MarkingState,
    env_places: &HashSet<&str>,
    env_mode: &EnvironmentAnalysisMode,
) -> bool {
    if !env_places.contains(place) {
        return marking.count(place) >= required;
    }
    match env_mode {
        EnvironmentAnalysisMode::AlwaysAvailable => true,
        EnvironmentAnalysisMode::Bounded { max_tokens } => required <= *max_tokens,
        EnvironmentAnalysisMode::Ignore => marking.count(place) >= required,
        // Rejected when the graph is built (`reject_arrivals`).
        EnvironmentAnalysisMode::Arrivals { .. } | EnvironmentAnalysisMode::ArrivalsBetween { .. } => {
            unreachable!("Arrivals is rewritten away before a graph is built (VER-006)")
        }
    }
}

/// The virtual transitions of one firing of `transition`: every way it can end
/// ([`branch_outcomes::outcomes`]), numbered as the flattener numbers its `_b<i>` rows.
pub(crate) fn expand_transition(
    transition: &libpetri_core::transition::Transition,
) -> Vec<(usize, Outcome)> {
    branch_outcomes::outcomes(transition).into_iter().enumerate().collect()
}

/// The class a firing of clock `fired_clock` leads to, with the net indices of its
/// enabled transitions, as `enabled` holds those of `current`: clock for clock.
#[allow(clippy::too_many_arguments)]
pub(crate) fn compute_successor(
    net: &PetriNet,
    current: &StateClass,
    enabled: &[usize],
    fired_clock: usize,
    outcome: &Outcome,
    env_places: &HashSet<&str>,
    env_mode: &EnvironmentAnalysisMode,
    untimed: bool,
) -> (StateClass, Vec<usize>) {
    compute_successor_gated(
        net,
        current,
        enabled,
        fired_clock,
        outcome,
        env_places,
        env_mode,
        untimed,
        |_| true,
        |_| true,
    )
}

/// [`compute_successor`] with an enabling condition beyond the count marking:
/// a transition holds a clock in the intermediate marking only if
/// `enabled_between` accepts it, and in the new marking only if `enabled_after`
/// does. The transitions of `enabled` must already satisfy the condition for
/// the marking before the firing.
///
/// The ν-aware graph ([`crate::name_state_class_graph`]) passes a ν-join's name
/// test here: the executor enables a join only when one name is present in every
/// correlated input ([NU-020]), and a removal that breaks the binding restarts its
/// clock ([TIME-012]). A count-enabled join whose inputs share no name has no clock,
/// so its latest bound constrains no other firing.
#[allow(clippy::too_many_arguments)]
pub(crate) fn compute_successor_gated(
    net: &PetriNet,
    current: &StateClass,
    enabled: &[usize],
    fired_clock: usize,
    outcome: &Outcome,
    env_places: &HashSet<&str>,
    env_mode: &EnvironmentAnalysisMode,
    untimed: bool,
    enabled_between: impl Fn(&Transition) -> bool,
    enabled_after: impl Fn(&Transition) -> bool,
) -> (StateClass, Vec<usize>) {
    let fired = enabled[fired_clock];
    let transition = &net.transitions()[fired];

    // 1. The intermediate marking (inputs taken, resets drained, nothing
    //    produced yet), then the new marking.
    let intermediate = consume_marking(&current.marking, transition, env_places, env_mode);
    let new_marking = produce_marking(
        &current.marking,
        &intermediate,
        transition,
        outcome,
        env_places,
        env_mode,
    );

    // 2. Determine persistent and newly enabled transitions. A clock survives
    //    the firing only if the firing never disabled its transition: enabled
    //    before, in the intermediate marking, and after (TIME-012,
    //    Berthomieu-Diaz). A transition whose token the fired one takes and
    //    puts back is newly enabled with a fresh interval, exactly as the
    //    executors restart its clock.
    let new_enabled: Vec<bool> = net
        .transitions()
        .iter()
        .map(|t| is_enabled(t, &new_marking, env_places, env_mode) && enabled_after(t))
        .collect();

    let mut persistent = Vec::new();
    let mut persistent_indices = Vec::new();
    let mut persists = vec![false; new_enabled.len()];
    for (clock, &i) in enabled.iter().enumerate() {
        let t = &net.transitions()[i];
        if i != fired
            && new_enabled[i]
            && is_enabled(t, &intermediate, env_places, env_mode)
            && enabled_between(t)
        {
            persistent.push(i);
            persistent_indices.push(clock);
            persists[i] = true;
        }
    }
    let newly_enabled: Vec<usize> =
        (0..new_enabled.len()).filter(|&i| new_enabled[i] && !persists[i]).collect();

    // 3. Compute successor DBM
    let (new_lower_bounds, new_upper_bounds) = clock_bounds(net, &newly_enabled, untimed);
    let mut fired_dbm = current.dbm.fire_transition(
        fired_clock,
        &transition_names(net, &newly_enabled),
        &new_lower_bounds,
        &new_upper_bounds,
        &persistent_indices,
    );

    // `fire_transition` lays the clocks out persistent-then-newly-enabled, which
    // is path-dependent; put them in canonical order so the class key is
    // ([VER-010] AC1). The enabled list and the earliest-ready times below are
    // permuted with them, so index k means the same clock in all three.
    let mut all_enabled = persistent;
    all_enabled.extend(newly_enabled);
    if let Some(order) = canonical_order(&all_enabled, net) {
        all_enabled = permute(&all_enabled, &order);
        fired_dbm = fired_dbm.permuted(&order);
    }

    // Capture the class-relative earliest-ready time BEFORE `let_time_pass()`
    // zeroes the lower bounds ([NU-052] residual-earliest).
    let ready_earliest: Vec<f64> = (0..all_enabled.len())
        .map(|k| fired_dbm.lower_bound(k))
        .collect();

    let new_dbm = fired_dbm.let_time_pass();

    let names = transition_names(net, &all_enabled);
    (StateClass::new(new_marking, new_dbm, names, ready_earliest), all_enabled)
}

/// The intermediate marking of a firing: `marking` after `transition` has taken
/// its inputs and drained its reset places, before any output lands. Every other
/// transition enabled before the firing but not here gets a fresh clock
/// (TIME-012). Environment places are not consumed under `AlwaysAvailable` /
/// `Bounded`, matching [`is_enabled`], which treats them as supplied.
fn consume_marking(
    marking: &MarkingState,
    transition: &libpetri_core::transition::Transition,
    env_places: &HashSet<&str>,
    env_mode: &EnvironmentAnalysisMode,
) -> MarkingState {
    let mut next = marking.derived();

    // Consume from inputs (skip env places in AlwaysAvailable/Bounded modes)
    for spec in transition.input_specs() {
        let place_name = spec.place_name();
        let is_env = env_places.contains(place_name);

        if is_env && *env_mode != EnvironmentAnalysisMode::Ignore {
            // Don't consume from environment places in AlwaysAvailable/Bounded modes
            continue;
        }

        let current = marking.count(place_name);
        let to_consume = input_consume_count(spec, current);
        let remaining = current.saturating_sub(to_consume);
        next.set(place_name, remaining);
    }

    // Reset places
    for arc in transition.resets() {
        next.set(arc.place.name(), 0);
    }

    next
}

/// `intermediate` with the fired outcome's tokens deposited: one per place an action
/// writes, and for a timeout forward one per token the firing consumed from its `from`
/// place ([IO-014]) — a fixed count for `One` / `Exactly`, the batch `marking` drained
/// for `All` / `AtLeast`. An environment place the analysis supplies ([`is_enabled`]) is
/// not drained; its forward counts the tokens the firing required.
fn produce_marking(
    marking: &MarkingState,
    intermediate: &MarkingState,
    transition: &Transition,
    outcome: &Outcome,
    env_places: &HashSet<&str>,
    env_mode: &EnvironmentAnalysisMode,
) -> MarkingState {
    let drained = |from: &str| {
        let Some(spec) = transition.input_specs().iter().find(|s| s.place_name() == from) else {
            return 0;
        };
        if env_places.contains(from) && *env_mode != EnvironmentAnalysisMode::Ignore {
            return input::required_count(spec);
        }
        input_consume_count(spec, marking.count(from))
    };
    let mut next = intermediate.derived();
    for (place, n) in outcome.resolved(drained) {
        next.set(place, next.count(place) + n);
    }
    next
}

/// Tokens removed from an input place by one firing, given how many are there.
///
/// Defers to [`input::consumption_count`], the canonical \[IO-007\] definition:
/// `All`/`AtLeast` consume **every** available token, not a minimum.
///
/// The executors do not call it. `bitmap_backend.rs` fuses the rule into
/// `consume_for_firing` (where it also has to intersect with ν-matching, so it
/// counts *matching* tokens rather than all available), and `precompiled_net.rs`
/// compiles it to a `CONSUME_ALL` / `CONSUME_ATLEAST` opcode resolved at run
/// time. Three encodings of one rule, which must stay in agreement.
///
/// This used to be an independent copy that returned the *minimum* (1 for `All`,
/// `minimum` for `AtLeast`). That left residual tokens the real net never holds,
/// which suppressed inhibitor-gated successors and could report a reachable state
/// as unreachable — a false `Proven` on the `nu_scg_verifier` safety path. Keep it
/// delegating; a second definition of consumption is what caused that bug.
fn input_consume_count(spec: &In, available: usize) -> usize {
    // `consumption_count` asserts `available >= required_count`. Successors are only
    // computed for transitions `is_enabled` accepted, so that holds; clamp anyway
    // rather than let an analysis pass panic.
    if available < input::required_count(spec) {
        return available;
    }
    input::consumption_count(spec, available)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::marking_state::MarkingStateBuilder;
    use libpetri_core::action::fork;
    use libpetri_core::arc::{inhibitor, read};
    use libpetri_core::input::{all, at_least, exactly, one};
    use libpetri_core::output::out_place;
    use libpetri_core::place::Place;
    use libpetri_core::transition::Transition;

    /// [VER-010]: two classes share a key exactly when they have the same marking and
    /// zone. `t1: x -> a, b` and `t2: x -> 'a:1,b'` reach {a:1, b:1} and {'a:1,b':1}, both
    /// with no clocks, and a rendering that does not escape place names keyed them alike:
    /// the graph closed with 2 classes and lost the second marking.
    #[test]
    fn ver_010_class_key_does_not_merge_markings_through_place_names() {
        use libpetri_core::output::and;
        let (x, a, b, odd) = (Place::<()>::new("x"), Place::<()>::new("a"), Place::<()>::new("b"), Place::<()>::new("a:1,b"));
        let t1 = Transition::builder("t1").input(one(&x)).output(and(vec![out_place(&a), out_place(&b)])).action(fork()).build();
        let t2 = Transition::builder("t2").input(one(&x)).output(out_place(&odd)).action(fork()).build();
        let net = PetriNet::builder("names").transitions([t1, t2]).build();
        let graph = StateClassGraph::build(&net, &MarkingStateBuilder::new().tokens("x", 1).build(), 100);
        assert!(graph.is_complete());
        assert_eq!(graph.class_count(), 3);
        assert!(graph.is_reachable(&MarkingStateBuilder::new().tokens("a:1,b", 1).build()));
        assert!(graph.is_reachable(&MarkingStateBuilder::new().tokens("a", 1).tokens("b", 1).build()));
    }

    /// `t: <input on a> -> xor(c, timeout(50, forward_input(a, b)))` from `a = 2`.
    fn forward_graph(input: In) -> StateClassGraph {
        use libpetri_core::output::{forward_input, timeout, xor};
        let (a, b, c) = (Place::<i32>::new("a"), Place::<i32>::new("b"), Place::<i32>::new("c"));
        let t = Transition::builder("t")
            .input(input)
            .output(xor(vec![out_place(&c), timeout(50, forward_input(&a, &b))]))
            .action(fork())
            .build();
        let net = PetriNet::builder("forward").transition(t).build();
        StateClassGraph::build(&net, &MarkingStateBuilder::new().tokens("a", 2).build(), 100)
    }

    fn b_counts(graph: &StateClassGraph) -> Vec<usize> {
        let mut counts: Vec<usize> = graph.classes().iter().map(|c| c.marking.count("b")).collect();
        counts.sort();
        counts.dedup();
        counts
    }

    /// [IO-014]: the timeout forwards one token per consumed token. `Exactly(2)` puts
    /// two in `b`; the action may also write `b` itself, one token ([IO-016]).
    #[test]
    fn an_exactly_two_forward_deposits_two_in_the_state_space() {
        let graph = forward_graph(exactly(2, &Place::<i32>::new("a")));
        assert!(graph.is_complete());
        assert_eq!(b_counts(&graph), vec![0, 1, 2]);
    }

    /// `All` drains the batch and the timeout forwards all of it: the graph reads the
    /// count from the marking it fires in.
    #[test]
    fn an_all_forward_deposits_the_drained_batch_in_the_state_space() {
        let graph = forward_graph(all(&Place::<i32>::new("a")));
        assert!(graph.is_complete());
        assert_eq!(b_counts(&graph), vec![0, 1, 2]);
    }

    /// CORE-043: the graph reads production from the `Out` spec, so a net whose action
    /// can never produce must not be explored as if it could.
    #[test]
    #[should_panic(expected = "Transition 't1' declares an output spec but carries passthrough()")]
    fn build_rejects_output_declaring_passthrough() {
        let p1 = Place::<i32>::new("p1");
        let p2 = Place::<i32>::new("p2");
        let t = Transition::builder("t1")
            .input(one(&p1))
            .output(out_place(&p2))
            .build();
        let net = PetriNet::builder("chain").transition(t).build();

        StateClassGraph::build(&net, &MarkingStateBuilder::new().tokens("p1", 1).build(), 1000);
    }

    /// A reset arc on a place the SAME transition consumes. Both executors run this
    /// net, so the graph must too.
    ///
    /// The reset clears whatever is LEFT after the input loop rather than removing
    /// the PRE-firing count: reading the original count would overdraw — the input
    /// already took its share — which in a builder that removes rather than sets is
    /// an error, and the whole enumeration route dies on a net that runs fine. This
    /// implementation states the reset directly (`set(place, 0)`), which cannot
    /// overdraw, and agrees by construction with what the flat encoder emits
    /// (`m'_p = post[p]` for a reset place). Outputs are produced afterwards, so a
    /// place that is both reset and an output target ends at its post count
    /// (\[EXEC-013\] AC4: consume, then read, then drain).
    #[test]
    fn reset_on_a_place_the_transition_also_consumes() {
        for spec in ["one", "all"] {
            let p = Place::<i32>::new("p");
            let q = Place::<i32>::new("q");
            let builder = Transition::builder("t");
            let builder = if spec == "one" {
                builder.input(one(&p))
            } else {
                builder.input(all(&p))
            };
            let t = builder
                .reset(libpetri_core::arc::reset(&p))
                .output(out_place(&q))
                .action(fork())
                .build();
            let net = PetriNet::builder("reset-input").transition(t).build();

            let graph = StateClassGraph::build(
                &net,
                &MarkingStateBuilder::new().tokens("p", 3).build(),
                1000,
            );
            assert!(graph.is_complete(), "{spec}: the graph must close");
            // p goes 3 -> 0 (the input takes its share, the reset clears the rest),
            // q gets exactly one token, and `t` cannot re-enable on a residue.
            let mut counts: Vec<usize> =
                graph.classes().iter().map(|c| c.marking.count("p")).collect();
            counts.sort_unstable();
            counts.dedup();
            assert_eq!(counts, vec![0, 3], "{spec}");
            assert!(
                graph.classes().iter().all(|c| c.marking.count("q") <= 1),
                "{spec}: the transition fires once"
            );
        }
    }

    /// \[IO-007\] regression: `In::All` must drain its place in the analysis, exactly
    /// as `consume_for_firing` does at runtime.
    ///
    /// The graph previously consumed a *minimum* (1 token for `All`), leaving a
    /// residue the real net never holds. Here that residue keeps `u`'s inhibitor
    /// unsatisfied forever, so `bad` — which the executor reaches — was reported
    /// unreachable. On the `nu_scg_verifier` path that is a false `Proven` for
    /// `Unreachable`.
    ///
    /// `t` can fire only once (`g` holds a single token), so `p` is drained in one
    /// firing or not at all.
    #[test]
    fn all_input_drains_place_so_inhibited_successor_is_reachable() {
        let p = Place::<i32>::new("p");
        let g = Place::<i32>::new("g");
        let out = Place::<i32>::new("out");
        let bad = Place::<i32>::new("bad");

        let t = Transition::builder("t")
            .input(all(&p))
            .input(one(&g))
            .output(out_place(&out))
            .action(fork())
            .build();
        let u = Transition::builder("u")
            .input(one(&out))
            .inhibitor(inhibitor(&p))
            .output(out_place(&bad))
            .action(fork())
            .build();
        let net = PetriNet::builder("drain").transitions([t, u]).build();

        let initial = MarkingStateBuilder::new()
            .tokens("p", 3)
            .tokens("g", 1)
            .build();
        let scg = StateClassGraph::build(&net, &initial, 1000);
        assert!(scg.is_complete());

        assert!(
            scg.reachable_markings().iter().any(|m| m.count("bad") > 0),
            "`bad` is reachable in the real net: `t` drains all 3 tokens from `p`, \
             satisfying `u`'s inhibitor. Consuming a minimum instead leaves p=2 and \
             blocks `u` forever — a false `Proven` for Unreachable([\"bad\"])."
        );
    }

    /// Same contract for `AtLeast`, which also consumes everything once enabled.
    #[test]
    fn at_least_input_drains_place() {
        let p = Place::<i32>::new("p");
        let out = Place::<i32>::new("out");

        let t = Transition::builder("t")
            .input(at_least(2, &p))
            .output(out_place(&out))
            .action(fork())
            .build();
        let net = PetriNet::builder("drain-at-least").transition(t).build();

        let initial = MarkingStateBuilder::new().tokens("p", 5).build();
        let scg = StateClassGraph::build(&net, &initial, 1000);
        assert!(scg.is_complete());

        // One firing takes all five; the graph must not model a p=3 residue.
        assert!(
            scg.reachable_markings()
                .iter()
                .all(|m| m.count("p") == 0 || m.count("p") == 5),
            "AtLeast(2) consumes every available token, so `p` is only ever 5 or 0; \
             got {:?}",
            scg.reachable_markings()
                .iter()
                .map(|m| m.count("p"))
                .collect::<Vec<_>>()
        );
    }

    #[test]
    fn build_simple_chain() {
        let p1 = Place::<i32>::new("p1");
        let p2 = Place::<i32>::new("p2");
        let t = Transition::builder("t1")
            .input(one(&p1))
            .output(out_place(&p2))
            .action(fork())
            .build();
        let net = PetriNet::builder("chain").transition(t).build();

        let initial = MarkingStateBuilder::new().tokens("p1", 1).build();
        let scg = StateClassGraph::build(&net, &initial, 1000);

        assert!(scg.is_complete());
        assert!(scg.class_count() >= 2); // initial + after firing
        assert!(!scg.edges().is_empty());

        // p2 should be reachable
        let target = MarkingStateBuilder::new().tokens("p2", 1).build();
        assert!(scg.is_reachable(&target));
    }

    #[test]
    fn build_cycle() {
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

        let initial = MarkingStateBuilder::new().tokens("p1", 1).build();
        let scg = StateClassGraph::build(&net, &initial, 1000);

        assert!(scg.is_complete());
        // Two markings: p1=1 and p2=1, cycling
        assert_eq!(scg.reachable_markings().len(), 2);
    }

    #[test]
    fn build_truncated() {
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

        let initial = MarkingStateBuilder::new().tokens("p1", 1).build();
        let scg = StateClassGraph::build(&net, &initial, 1); // max 1 class

        assert!(!scg.is_complete());
    }

    #[test]
    fn build_no_enabled_transitions() {
        let p1 = Place::<i32>::new("p1");
        let p2 = Place::<i32>::new("p2");
        let t = Transition::builder("t1")
            .input(one(&p1))
            .output(out_place(&p2))
            .action(fork())
            .build();
        let net = PetriNet::builder("test").transition(t).build();

        // No tokens in p1 — nothing enabled
        let initial = MarkingState::new();
        let scg = StateClassGraph::build(&net, &initial, 1000);

        assert!(scg.is_complete());
        assert_eq!(scg.class_count(), 1); // just the initial class
        assert!(scg.edges().is_empty());
    }

    #[test]
    fn build_fork_net() {
        let p = Place::<i32>::new("p");
        let a = Place::<i32>::new("a");
        let b = Place::<i32>::new("b");

        let t = Transition::builder("t1")
            .input(one(&p))
            .output(libpetri_core::output::and(vec![
                out_place(&a),
                out_place(&b),
            ]))
            .action(fork())
            .build();
        let net = PetriNet::builder("fork").transition(t).build();

        let initial = MarkingStateBuilder::new().tokens("p", 1).build();
        let scg = StateClassGraph::build(&net, &initial, 1000);

        let target = MarkingStateBuilder::new()
            .tokens("a", 1)
            .tokens("b", 1)
            .build();
        assert!(scg.is_reachable(&target));
    }

    #[test]
    fn build_xor_net() {
        let p = Place::<i32>::new("p");
        let a = Place::<i32>::new("a");
        let b = Place::<i32>::new("b");

        let t = Transition::builder("t1")
            .input(one(&p))
            .output(libpetri_core::output::xor(vec![
                out_place(&a),
                out_place(&b),
            ]))
            .action(fork())
            .build();
        let net = PetriNet::builder("xor").transition(t).build();

        let initial = MarkingStateBuilder::new().tokens("p", 1).build();
        let scg = StateClassGraph::build(&net, &initial, 1000);

        // Both branches should be reachable
        let target_a = MarkingStateBuilder::new().tokens("a", 1).build();
        let target_b = MarkingStateBuilder::new().tokens("b", 1).build();
        assert!(scg.is_reachable(&target_a));
        assert!(scg.is_reachable(&target_b));
    }

    #[test]
    fn build_inhibitor_net() {
        let p1 = Place::<i32>::new("p1");
        let p2 = Place::<i32>::new("p2");
        let p_inh = Place::<i32>::new("inh");

        let t = Transition::builder("t1")
            .input(one(&p1))
            .inhibitor(libpetri_core::arc::inhibitor(&p_inh))
            .output(out_place(&p2))
            .action(fork())
            .build();
        let net = PetriNet::builder("test").transition(t).build();

        // With inhibitor present — transition disabled
        let initial_blocked = MarkingStateBuilder::new()
            .tokens("p1", 1)
            .tokens("inh", 1)
            .build();
        let scg = StateClassGraph::build(&net, &initial_blocked, 1000);
        assert_eq!(scg.class_count(), 1); // no transitions fire
        assert!(scg.edges().is_empty());

        // Without inhibitor — transition enabled
        let initial_free = MarkingStateBuilder::new().tokens("p1", 1).build();
        let scg2 = StateClassGraph::build(&net, &initial_free, 1000);
        assert!(scg2.class_count() >= 2);
        let target = MarkingStateBuilder::new().tokens("p2", 1).build();
        assert!(scg2.is_reachable(&target));
    }

    #[test]
    fn build_with_timing_constraints() {
        let p1 = Place::<i32>::new("p1");
        let p2 = Place::<i32>::new("p2");
        let p3 = Place::<i32>::new("p3");

        let t1 = Transition::builder("t1")
            .input(one(&p1))
            .output(out_place(&p2))
            .timing(libpetri_core::timing::delayed(100))
            .action(fork())
            .build();
        let t2 = Transition::builder("t2")
            .input(one(&p2))
            .output(out_place(&p3))
            .timing(libpetri_core::timing::window(50, 200))
            .action(fork())
            .build();

        let net = PetriNet::builder("timed").transitions([t1, t2]).build();

        let initial = MarkingStateBuilder::new().tokens("p1", 1).build();
        let scg = StateClassGraph::build(&net, &initial, 1000);

        assert!(scg.is_complete());
        let target = MarkingStateBuilder::new().tokens("p3", 1).build();
        assert!(scg.is_reachable(&target));

        // Check that DBMs have timing information
        let initial_class = &scg.classes()[0];
        assert!(!initial_class.dbm.is_empty());
    }

    #[test]
    fn build_concurrent_transitions() {
        // Two transitions enabled concurrently with different timings
        let p1 = Place::<i32>::new("p1");
        let p2 = Place::<i32>::new("p2");
        let out_a = Place::<i32>::new("a");
        let out_b = Place::<i32>::new("b");

        let t1 = Transition::builder("t1")
            .input(one(&p1))
            .output(out_place(&out_a))
            .timing(libpetri_core::timing::delayed(100))
            .action(fork())
            .build();
        let t2 = Transition::builder("t2")
            .input(one(&p2))
            .output(out_place(&out_b))
            .timing(libpetri_core::timing::delayed(200))
            .action(fork())
            .build();

        let net = PetriNet::builder("concurrent")
            .transitions([t1, t2])
            .build();

        let initial = MarkingStateBuilder::new()
            .tokens("p1", 1)
            .tokens("p2", 1)
            .build();
        let scg = StateClassGraph::build(&net, &initial, 1000);

        assert!(scg.is_complete());
        // Both transitions should fire
        let target = MarkingStateBuilder::new()
            .tokens("a", 1)
            .tokens("b", 1)
            .build();
        assert!(scg.is_reachable(&target));
    }

    #[test]
    fn build_env_always_available() {
        let p_env = Place::<i32>::new("env");
        let p_ready = Place::<i32>::new("ready");
        let p_out = Place::<i32>::new("out");

        let t = Transition::builder("t1")
            .input(one(&p_env))
            .input(one(&p_ready))
            .output(out_place(&p_out))
            .action(fork())
            .build();

        let net = PetriNet::builder("env").transition(t).build();

        let initial = MarkingStateBuilder::new().tokens("ready", 1).build();

        // Without env mode — env place has no tokens, transition blocked
        let scg_no_env = StateClassGraph::build(&net, &initial, 100);
        assert_eq!(scg_no_env.class_count(), 1);

        // With always-available — transition should fire
        let scg_env = StateClassGraph::build_with_env(
            &net,
            &initial,
            100,
            &["env"],
            &EnvironmentAnalysisMode::AlwaysAvailable,
        );
        assert!(scg_env.class_count() >= 2);
        let target = MarkingStateBuilder::new().tokens("out", 1).build();
        assert!(scg_env.is_reachable(&target));
    }

    #[test]
    fn build_env_always_available_cycles() {
        // With always-available env, a cycle where env is consumed should work indefinitely
        let p_env = Place::<i32>::new("env");
        let p_ready = Place::<i32>::new("ready");
        let p_out = Place::<i32>::new("out");

        let t1 = Transition::builder("process")
            .input(one(&p_env))
            .input(one(&p_ready))
            .output(out_place(&p_out))
            .action(fork())
            .build();
        let t2 = Transition::builder("reset")
            .input(one(&p_out))
            .output(out_place(&p_ready))
            .action(fork())
            .build();

        let net = PetriNet::builder("env-cycle").transitions([t1, t2]).build();

        let initial = MarkingStateBuilder::new().tokens("ready", 1).build();

        let scg = StateClassGraph::build_with_env(
            &net,
            &initial,
            100,
            &["env"],
            &EnvironmentAnalysisMode::AlwaysAvailable,
        );

        assert!(scg.is_complete());
        // Should cycle between ready and out states
        assert!(scg.class_count() >= 2);
        let target = MarkingStateBuilder::new().tokens("out", 1).build();
        assert!(scg.is_reachable(&target));
    }

    /// [VER-006] AC3: a read arc on an environment place is satisfied by modelled
    /// injection, like an input arc, not checked against the (empty) count.
    #[test]
    fn env_read_arc_is_satisfied_under_always_available() {
        let p_env = Place::<i32>::new("env");
        let p_ready = Place::<i32>::new("ready");
        let p_out = Place::<i32>::new("out");
        let t = Transition::builder("t1")
            .read(read(&p_env))
            .input(one(&p_ready))
            .output(out_place(&p_out))
            .action(fork())
            .build();
        let net = PetriNet::builder("env-read").transition(t).build();
        let initial = MarkingStateBuilder::new().tokens("ready", 1).build();

        let scg = StateClassGraph::build_with_env(
            &net,
            &initial,
            100,
            &["env"],
            &EnvironmentAnalysisMode::AlwaysAvailable,
        );
        let target = MarkingStateBuilder::new().tokens("out", 1).build();
        assert!(scg.is_reachable(&target));
    }

    /// [VER-006] AC3: under `Bounded(k)` an environment input is enabled exactly when
    /// its demand is at most `k`; tokens already in the place do not add to `k`.
    #[test]
    fn env_bounded_gates_demand_above_k_whatever_the_count() {
        let p_env = Place::<i32>::new("env");
        let p_ready = Place::<i32>::new("ready");
        let p_out = Place::<i32>::new("out");
        let t = Transition::builder("t1")
            .input(exactly(2, &p_env))
            .input(one(&p_ready))
            .output(out_place(&p_out))
            .action(fork())
            .build();
        let net = PetriNet::builder("env-bounded").transition(t).build();
        let initial = MarkingStateBuilder::new()
            .tokens("env", 2)
            .tokens("ready", 1)
            .build();

        let scg = StateClassGraph::build_with_env(
            &net,
            &initial,
            100,
            &["env"],
            &EnvironmentAnalysisMode::Bounded { max_tokens: 1 },
        );
        assert!(scg.is_complete());
        assert!(scg.reachable_markings().iter().all(|m| m.count("out") == 0));
    }

    #[test]
    fn edge_count_matches_edges() {
        let p1 = Place::<i32>::new("p1");
        let p2 = Place::<i32>::new("p2");
        let t = Transition::builder("t1")
            .input(one(&p1))
            .output(out_place(&p2))
            .action(fork())
            .build();
        let net = PetriNet::builder("test").transition(t).build();

        let initial = MarkingStateBuilder::new().tokens("p1", 1).build();
        let scg = StateClassGraph::build(&net, &initial, 1000);

        assert_eq!(scg.edge_count(), scg.edges().len());
    }

    #[test]
    fn enabled_transitions_returns_names() {
        let p1 = Place::<i32>::new("p1");
        let p2 = Place::<i32>::new("p2");
        let t = Transition::builder("t1")
            .input(one(&p1))
            .output(out_place(&p2))
            .action(fork())
            .build();
        let net = PetriNet::builder("test").transition(t).build();

        let initial = MarkingStateBuilder::new().tokens("p1", 1).build();
        let scg = StateClassGraph::build(&net, &initial, 1000);

        let enabled = scg.enabled_transitions(0);
        assert!(enabled.contains(&"t1".to_string()));
    }

    #[test]
    fn branch_edges_for_xor() {
        let p = Place::<i32>::new("p");
        let a = Place::<i32>::new("a");
        let b = Place::<i32>::new("b");

        let t = Transition::builder("t1")
            .input(one(&p))
            .output(libpetri_core::output::xor(vec![
                out_place(&a),
                out_place(&b),
            ]))
            .action(fork())
            .build();
        let net = PetriNet::builder("xor").transition(t).build();

        let initial = MarkingStateBuilder::new().tokens("p", 1).build();
        let scg = StateClassGraph::build(&net, &initial, 1000);

        let edges = scg.branch_edges(0, "t1");
        assert_eq!(edges.len(), 2); // two XOR branches
        let branch_indices: HashSet<usize> = edges.iter().map(|e| e.branch_index).collect();
        assert!(branch_indices.contains(&0));
        assert!(branch_indices.contains(&1));
    }

    #[test]
    fn predecessors_and_successors() {
        let p1 = Place::<i32>::new("p1");
        let p2 = Place::<i32>::new("p2");
        let t = Transition::builder("t1")
            .input(one(&p1))
            .output(out_place(&p2))
            .action(fork())
            .build();
        let net = PetriNet::builder("test").transition(t).build();

        let initial = MarkingStateBuilder::new().tokens("p1", 1).build();
        let scg = StateClassGraph::build(&net, &initial, 1000);

        // Initial class (0) should have successors
        assert!(!scg.successors(0).is_empty());
        // Successor should have predecessors pointing back to 0
        let succ = scg.successors(0)[0];
        assert!(scg.predecessors(succ).contains(&0));
    }

    // VER-010 AC1: a class is identified by its marking and zone, not by the order
    // in which its transitions became enabled.

    /// Two independent chains a→c→e and b→d→f. From {c, d} the enabled set is
    /// {u, v} whichever chain moved first, but `fire_transition` lays clocks out
    /// persistent-then-new, so the two arrivals used to carry the orders [u, v]
    /// and [v, u] and count as two classes. Untimed, every zone is `[0, ∞)` per
    /// clock, so the marking is the whole identity: 3 × 3 = 9 markings, 9 classes.
    fn two_chains(timed: bool) -> (PetriNet, MarkingState) {
        let a = Place::<i32>::new("a");
        let b = Place::<i32>::new("b");
        let c = Place::<i32>::new("c");
        let d = Place::<i32>::new("d");
        let e = Place::<i32>::new("e");
        let f = Place::<i32>::new("f");
        let t = |name: &str, from: &Place<i32>, to: &Place<i32>| {
            let builder = Transition::builder(name)
                .input(one(from))
                .output(out_place(to))
                .action(fork());
            if timed {
                builder.timing(libpetri_core::timing::window(0, 2000)).build()
            } else {
                builder.build()
            }
        };
        let net = PetriNet::builder("two-chains")
            .transitions([t("tx", &a, &c), t("ty", &b, &d), t("u", &c, &e), t("v", &d, &f)])
            .build();
        let marking = MarkingStateBuilder::new().tokens("a", 1).tokens("b", 1).build();
        (net, marking)
    }

    /// [VER-004], used by [VER-022]: `t1` must fire within 5 ms and `t2` waits 10 ms,
    /// so the timed graph never fires `t2`; the untimed one reaches the marking the
    /// timing excludes. The TypeScript `untimed exploration` test.
    #[test]
    fn untimed_exploration_reaches_a_marking_the_timing_excludes() {
        let p = Place::<i32>::new("p");
        let a = Place::<i32>::new("a");
        let b = Place::<i32>::new("b");
        let t1 = Transition::builder("t1")
            .input(one(&p))
            .output(out_place(&a))
            .timing(libpetri_core::timing::deadline(5))
            .action(fork())
            .build();
        let t2 = Transition::builder("t2")
            .input(one(&p))
            .output(out_place(&b))
            .timing(libpetri_core::timing::delayed(10))
            .action(fork())
            .build();
        let net = PetriNet::builder("race").transitions([t1, t2]).build();
        let m0 = MarkingStateBuilder::new().tokens("p", 1).build();
        let marks_b = |scg: &StateClassGraph| scg.classes().iter().any(|sc| sc.marking.count("b") > 0);
        let timed = StateClassGraph::build(&net, &m0, 100);
        let untimed = StateClassGraph::build_with_options(
            &net,
            &m0,
            100,
            &[],
            &EnvironmentAnalysisMode::Ignore,
            StateClassGraphOptions { untimed: true },
        );
        assert!(!marks_b(&timed));
        assert!(marks_b(&untimed));
        // The default options are the timed graph.
        let default = StateClassGraph::build_with_options(
            &net,
            &m0,
            100,
            &[],
            &EnvironmentAnalysisMode::Ignore,
            StateClassGraphOptions::default(),
        );
        assert_eq!(default.class_count(), timed.class_count());
        assert!(!marks_b(&default));
    }

    fn classes_at<'a>(scg: &'a StateClassGraph, marking: &MarkingState) -> Vec<&'a StateClass> {
        scg.classes().iter().filter(|sc| sc.marking == *marking).collect()
    }

    #[test]
    fn canonical_order_counts_one_marking_once_whatever_the_enabling_order() {
        let (net, marking) = two_chains(false);
        let scg = StateClassGraph::build(&net, &marking, 1000);
        assert!(scg.is_complete());
        assert_eq!(scg.reachable_markings().len(), 9);
        assert_eq!(scg.class_count(), 9);
        let at_cd = classes_at(&scg, &MarkingStateBuilder::new().tokens("c", 1).tokens("d", 1).build());
        assert_eq!(at_cd.len(), 1);
        assert_eq!(at_cd[0].dbm.clock_names(), &["u".to_string(), "v".to_string()]);
    }

    #[test]
    fn canonical_order_keeps_clocks_enabled_list_and_ready_earliest_aligned() {
        let (net, marking) = two_chains(true);
        let scg = StateClassGraph::build(&net, &marking, 1000);
        assert!(scg.is_complete());
        // Same zone from both paths (v and u are each fresh when enabled), so one class.
        let at_cd = classes_at(&scg, &MarkingStateBuilder::new().tokens("c", 1).tokens("d", 1).build());
        assert_eq!(at_cd.len(), 1);
        let sc = at_cd[0];
        assert_eq!(sc.enabled_transitions, sc.dbm.clock_names());
        assert_eq!(sc.ready_earliest.len(), sc.enabled_transitions.len());
        for k in 0..sc.enabled_transitions.len() {
            assert!(sc.can_fire(k));
        }
    }

    #[test]
    fn canonical_order_applies_to_the_initial_class_too() {
        let a = Place::<i32>::new("a");
        let b = Place::<i32>::new("b");
        let x = Place::<i32>::new("x");
        // Declared in the order tz, ty — the initial clocks come out ty, tz.
        let tz = Transition::builder("tz").input(one(&b)).output(out_place(&x)).action(fork()).build();
        let ty = Transition::builder("ty").input(one(&a)).output(out_place(&x)).action(fork()).build();
        let net = PetriNet::builder("initial-order").transitions([tz, ty]).build();
        let marking = MarkingStateBuilder::new().tokens("a", 1).tokens("b", 1).build();
        let scg = StateClassGraph::build(&net, &marking, 100);
        let initial = &scg.classes()[0];
        assert_eq!(initial.dbm.clock_names(), &["ty".to_string(), "tz".to_string()]);
        assert_eq!(initial.enabled_transitions, vec!["ty".to_string(), "tz".to_string()]);
    }

    #[test]
    fn canonical_order_sorts_by_name_and_twins_by_net_order() {
        let t = |name: &str| Transition::builder(name).input(one(&Place::<()>::new("p"))).build();
        let net = PetriNet::builder("order").transitions([t("b"), t("a"), t("b")]).build();
        assert_eq!(canonical_order(&[1, 0, 2], &net), None);
        assert_eq!(canonical_order(&[], &net), None);
        assert_eq!(canonical_order(&[0, 1, 2], &net), Some(vec![1, 0, 2]));
        assert_eq!(canonical_order(&[2, 0, 1], &net), Some(vec![2, 1, 0]));
    }

    // TIME-012: a clock survives a firing only if the firing never disabled its
    // transition. `Refresh` (exact 100 ms) fires first and does something to
    // `timer`; `CloseSession` (delayed 200 ms) depends on `timer`. Entering the
    // successor class, a persistent CloseSession clock has 100 ms left, a fresh
    // one the full 200 ms.

    const FRESH_S: f64 = 0.2;
    const PERSISTENT_S: f64 = 0.1;

    /// The class-relative earliest time of `CloseSession` right after the one
    /// `Refresh` firing out of the initial class.
    fn close_session_earliest_after_refresh(
        refresh: Transition,
        close_session: Transition,
        initial: MarkingState,
    ) -> f64 {
        let net = PetriNet::builder("session")
            .transitions([refresh, close_session])
            .build();
        let scg = StateClassGraph::build(&net, &initial, 1000);
        assert!(scg.is_complete());
        let edge = scg
            .edges()
            .iter()
            .find(|e| e.from == 0 && e.transition_name == "Refresh")
            .expect("Refresh fires out of the initial class");
        let class = &scg.classes()[edge.to];
        let k = class
            .transition_index("CloseSession")
            .expect("CloseSession is enabled after the refresh");
        class.ready_earliest[k]
    }

    /// `Refresh` takes the activity and the timer token and puts the timer back.
    fn refresh_taking_timer() -> Transition {
        let activity = Place::<i32>::new("activity");
        let timer = Place::<i32>::new("timer");
        Transition::builder("Refresh")
            .input(one(&activity))
            .input(one(&timer))
            .output(out_place(&timer))
            .timing(libpetri_core::timing::exact(100))
            .action(fork())
            .build()
    }

    fn close_session_taking_timer() -> Transition {
        let timer = Place::<i32>::new("timer");
        let closed = Place::<i32>::new("closed");
        Transition::builder("CloseSession")
            .input(one(&timer))
            .output(out_place(&closed))
            .timing(libpetri_core::timing::delayed(200))
            .action(fork())
            .build()
    }

    fn assert_seconds(actual: f64, expected: f64, what: &str) {
        assert!(
            (actual - expected).abs() < 1e-9,
            "{what}: expected CloseSession to enter the successor with earliest {expected}s, got {actual}s"
        );
    }

    #[test]
    fn conserved_input_refresh_gives_a_fresh_interval() {
        let initial = MarkingStateBuilder::new()
            .tokens("activity", 1)
            .tokens("timer", 1)
            .build();
        let earliest = close_session_earliest_after_refresh(
            refresh_taking_timer(),
            close_session_taking_timer(),
            initial,
        );
        assert_seconds(earliest, FRESH_S, "the refresh empties timer before refilling it");
    }

    #[test]
    fn surplus_token_keeps_the_interval() {
        let initial = MarkingStateBuilder::new()
            .tokens("activity", 1)
            .tokens("timer", 2)
            .build();
        let earliest = close_session_earliest_after_refresh(
            refresh_taking_timer(),
            close_session_taking_timer(),
            initial,
        );
        assert_seconds(earliest, PERSISTENT_S, "one timer token stays through the refresh");
    }

    #[test]
    fn reset_refresh_gives_a_fresh_interval() {
        let activity = Place::<i32>::new("activity");
        let timer = Place::<i32>::new("timer");
        let refresh = Transition::builder("Refresh")
            .input(one(&activity))
            .reset(libpetri_core::arc::reset(&timer))
            .output(out_place(&timer))
            .timing(libpetri_core::timing::exact(100))
            .action(fork())
            .build();
        let initial = MarkingStateBuilder::new()
            .tokens("activity", 1)
            .tokens("timer", 1)
            .build();
        let earliest =
            close_session_earliest_after_refresh(refresh, close_session_taking_timer(), initial);
        assert_seconds(earliest, FRESH_S, "the reset drains timer before the refill");
    }

    #[test]
    fn read_arc_dependent_gets_a_fresh_interval() {
        let timer = Place::<i32>::new("timer");
        let armed = Place::<i32>::new("armed");
        let closed = Place::<i32>::new("closed");
        let close_session = Transition::builder("CloseSession")
            .read(libpetri_core::arc::read(&timer))
            .input(one(&armed))
            .output(out_place(&closed))
            .timing(libpetri_core::timing::delayed(200))
            .action(fork())
            .build();
        let initial = MarkingStateBuilder::new()
            .tokens("activity", 1)
            .tokens("timer", 1)
            .tokens("armed", 1)
            .build();
        let earliest =
            close_session_earliest_after_refresh(refresh_taking_timer(), close_session, initial);
        assert_seconds(earliest, FRESH_S, "the read place is empty between consume and produce");
    }
}
