//! The verifier explains its `Unknown`s: \[NU-050\] AC7 (a truncation reason names the class
//! bound and, with a budget place declared, the places that grow instead of advising one),
//! AC8 and AC9 (a budgeted reachability-safety `Unknown` goes to Route B once), and
//! \[VER-003\] AC9 (every result lists the phases that ran, in order, and `by_name`). The
//! same nets as TypeScript, Java and the Python binding.
//!
//! Some tests run with no usable `z3`: they point `LIBPETRI_Z3` at a missing file. Every
//! test here holds [`ENV`], so none sees another's environment.

#![cfg(feature = "z3")]

use std::sync::{Mutex, MutexGuard};

use libpetri_core::action::fork;
use libpetri_core::input::one;
use libpetri_core::match_spec::MatchSpec;
use libpetri_core::name::NameId;
use libpetri_core::output::{and, out_place};
use libpetri_core::petri_net::PetriNet;
use libpetri_core::place::Place;
use libpetri_core::transition::Transition;
use libpetri_verification::environment::EnvironmentAnalysisMode;
use libpetri_verification::marking_state::MarkingStateBuilder;
use libpetri_verification::name_fragment::FragmentMode;
use libpetri_verification::property::SmtProperty;
use libpetri_verification::result::{AttemptOutcome, RouteAttempt, VerificationResult, VerificationRoute, Verdict};
use libpetri_verification::smt_verifier::{SmtVerifier, z3_available};

/// Serialises the tests of this binary: the no-solver ones change the environment.
static ENV: Mutex<()> = Mutex::new(());

fn lock() -> MutexGuard<'static, ()> {
    ENV.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// Runs `f` with no usable `z3` executable, then restores `LIBPETRI_Z3`.
fn without_z3<R>(f: impl FnOnce() -> R) -> R {
    let previous = std::env::var_os("LIBPETRI_Z3");
    // SAFETY: every test of this binary holds `ENV`, so no other thread reads the
    // environment meanwhile.
    unsafe { std::env::set_var("LIBPETRI_Z3", "/nonexistent/libpetri-z3") };
    let result = f();
    match previous {
        // SAFETY: as above.
        Some(value) => unsafe { std::env::set_var("LIBPETRI_Z3", value) },
        None => unsafe { std::env::remove_var("LIBPETRI_Z3") },
    }
    result
}

fn name(s: &String) -> NameId {
    NameId::new(s.clone())
}

/// \[NU-050\] AC7, net T: `F` mints a name onto `A` and `B`, `J` joins them by name and
/// returns the budget, and `S` adds a token to `spill` at every firing, so the graph never
/// closes whatever bounds the names.
fn net_t() -> PetriNet {
    let budget = Place::<()>::new("budget");
    let a = Place::<String>::new("A");
    let b = Place::<String>::new("B");
    let tick = Place::<()>::new("tick");
    let spill = Place::<()>::new("spill");
    let f = Transition::builder("F")
        .input(one(&budget))
        .output(and(vec![out_place(&a), out_place(&b)]))
        .action(fork())
        .build();
    let j = Transition::builder("J")
        .input(one(&a))
        .input(one(&b))
        .match_spec(MatchSpec::builder().key(&a, name).key(&b, name).build())
        .output(out_place(&budget))
        .action(fork())
        .build();
    let s = Transition::builder("S")
        .input(one(&tick))
        .output(and(vec![out_place(&tick), out_place(&spill)]))
        .action(fork())
        .build();
    PetriNet::builder("net_t").transitions([f, j, s]).build()
}

fn verify_t(net: &PetriNet, property: SmtProperty, budgeted: bool) -> VerificationResult {
    let mut verifier = SmtVerifier::for_net(net)
        .initial_marking(MarkingStateBuilder::new().tokens("budget", 1).tokens("tick", 1).build())
        .mint_transition("F")
        .fragment_mode(FragmentMode::Extended)
        .carrier_places(Vec::new())
        .nu_max_classes(50)
        .property(property)
        .timeout(15_000);
    if budgeted {
        verifier = verifier.budget_place("budget");
    }
    verifier.verify()
}

/// \[NU-050\] AC6: `F1` mints a name onto `A`, `F2` another onto `B`, `J` joins them by
/// name, so it never fires. With `spill`, `S` drains `job2` into a place without bound
/// (the net adk-libpetri reported).
fn two_mints_net(spill: bool) -> PetriNet {
    let job = Place::<()>::new("job");
    let job2 = Place::<()>::new("job2");
    let budget = Place::<()>::new("budget");
    let a = Place::<String>::new("A");
    let b = Place::<String>::new("B");
    let done = Place::<()>::new("done");
    let spill_place = Place::<()>::new("spill");
    let f1 = Transition::builder("F1")
        .input(one(&job))
        .input(one(&budget))
        .output(out_place(&a))
        .action(fork())
        .build();
    let f2 = Transition::builder("F2")
        .input(one(&job2))
        .input(one(&budget))
        .output(out_place(&b))
        .action(fork())
        .build();
    let j = Transition::builder("J")
        .input(one(&a))
        .input(one(&b))
        .match_spec(MatchSpec::builder().key(&a, name).key(&b, name).build())
        .output(and(vec![out_place(&budget), out_place(&done)]))
        .action(fork())
        .build();
    let mut transitions = vec![f1, f2, j];
    if spill {
        transitions.push(
            Transition::builder("Spin").input(one(&job2)).output(out_place(&spill_place)).action(fork()).build(),
        );
    }
    PetriNet::builder("two_mints").transitions(transitions).build()
}

fn verify_two_mints(
    net: &PetriNet,
    property: SmtProperty,
    budgeted: bool,
    nu_max_classes: usize,
) -> VerificationResult {
    let mut verifier = SmtVerifier::for_net(net)
        .initial_marking(MarkingStateBuilder::new().tokens("budget", 2).build())
        .environment_places(["job".to_string(), "job2".to_string()])
        .environment_mode(EnvironmentAnalysisMode::AlwaysAvailable)
        .mint_transitions(["F1".to_string(), "F2".to_string()])
        .fragment_mode(FragmentMode::Extended)
        .carrier_places(Vec::new())
        .nu_max_classes(nu_max_classes)
        .property(property)
        .timeout(15_000);
    if budgeted {
        verifier = verifier.budget_place("budget");
    }
    verifier.verify()
}

fn unknown_reason(result: &VerificationResult) -> &str {
    match &result.verdict {
        Verdict::Unknown { reason } => reason,
        other => panic!("expected Unknown, got {other:?}\n{}", result.report),
    }
}

/// `<phase> <outcome>` per attempt.
fn listed(result: &VerificationResult) -> Vec<String> {
    result.attempts.iter().map(|a| format!("{} {}", a.phase, a.outcome.as_str())).collect()
}

fn route_b_entries(result: &VerificationResult) -> Vec<&RouteAttempt> {
    result.attempts.iter().filter(|a| a.phase == ROUTE_B).collect()
}

const ROUTE_B: &str = "Route B (ν name-partition graph)";
const ADVICE: &str = "Declare a budget place";

/// \[VER-003\] s12-s16: at least one attempt, none with an empty reason, exactly one
/// `decided` exactly when the verdict is `Proven` or `Violated`, on the result's route,
/// and `by_name` read off it.
fn assert_attempts_rules(result: &VerificationResult) {
    assert!(!result.attempts.is_empty(), "{}", result.report);
    assert!(result.attempts.iter().all(|a| !a.reason.is_empty()), "{:?}", result.attempts);
    let decided: Vec<&RouteAttempt> =
        result.attempts.iter().filter(|a| a.outcome == AttemptOutcome::Decided).collect();
    assert_eq!(decided.len(), usize::from(!matches!(result.verdict, Verdict::Unknown { .. })), "{:?}", result.attempts);
    if let Some(d) = decided.first() {
        assert_eq!(d.route, result.route, "{:?}", result.attempts);
        assert_eq!(result.by_name(), d.by_name);
    } else {
        assert!(!result.by_name());
    }
}

/// \[NU-050\] AC7 (s24-s26): with a budget place declared the truncation reason names the
/// class bound and the places that grew, and does not advise declaring a budget place;
/// without one it advises it.
#[test]
fn nu050_ac7_a_truncation_with_a_budget_place_names_the_growing_places() {
    let _env = lock();
    let net = net_t();
    let budgeted = verify_t(&net, SmtProperty::name_aligned(["A", "B"]), true);
    assert_eq!(budgeted.route, VerificationRoute::NuScg, "{}", budgeted.report);
    let reason = unknown_reason(&budgeted);
    assert!(reason.contains("nu_max_classes=50"), "{reason}");
    assert!(reason.contains("'spill' ("), "{reason}");
    assert!(!reason.contains(ADVICE), "{reason}");
    assert!(
        reason.starts_with(
            "ν name-aware state-class graph truncated at nu_max_classes=50 classes (NU-050, Route B) with a \
             budget place declared; the most tokens in a stored class are on 'spill' ("
        ),
        "{reason}"
    );
    // [VER-003]: Route B alone ran.
    assert_eq!(listed(&budgeted), [format!("{ROUTE_B} truncated")]);
    let entry = &budgeted.attempts[0];
    let limit = entry.limit.as_ref().expect("the class bound");
    assert_eq!((limit.name.as_str(), limit.value), ("nu_max_classes", 50));
    assert_eq!(entry.place.as_deref(), Some("spill"));
    assert!(entry.by_name);
    assert!(!budgeted.by_name());

    let unbudgeted = verify_t(&net, SmtProperty::name_aligned(["A", "B"]), false);
    let reason = unknown_reason(&unbudgeted);
    assert_eq!(
        reason,
        "ν name-aware state-class graph truncated at nu_max_classes=50 classes (NU-050, Route B): no budget \
         place is declared, so the live correlation pool may be unbounded, and reachability over unbounded \
         fresh names is undecidable. Declare a budget place to bound the live pool, or raise nu_max_classes."
    );
    assert_eq!(unbudgeted.attempts[0].place, None);
}

/// The net adk-libpetri reported: a declared budget, and `spill` fed without limit from an
/// environment place. The name-blind run that joins two names is handed to Route B, which
/// truncates: the reason names `spill` and gives no budget advice, and Route B runs once
/// ([NU-050] s22, s24-s26; [VER-003] s12).
#[test]
fn nu050_a_budgeted_spill_net_names_spill_and_runs_route_b_once() {
    let _env = lock();
    if !z3_available() {
        eprintln!("skipping nu050_a_budgeted_spill_net_*: z3 not available");
        return;
    }
    let net = two_mints_net(true);
    let budgeted = verify_two_mints(&net, SmtProperty::place_bound("done", 0), true, 30);
    let reason = unknown_reason(&budgeted);
    assert!(reason.contains("nu_max_classes=30"), "{reason}");
    assert!(reason.contains("'spill' ("), "{reason}");
    assert!(!reason.contains(ADVICE), "{reason}");
    assert_attempts_rules(&budgeted);
    let route_b = route_b_entries(&budgeted);
    assert_eq!(route_b.len(), 1, "Route B runs once: {:?}", budgeted.attempts);
    assert_eq!(route_b[0].outcome, AttemptOutcome::Truncated);
    assert_eq!(route_b[0].place.as_deref(), Some("spill"));
    // The phase whose run was handed over comes first, naming the join it fires.
    let handed = budgeted.attempts.iter().position(|a| a.phase == ROUTE_B).expect("Route B") - 1;
    assert_eq!(budgeted.attempts[handed].outcome, AttemptOutcome::Refused, "{:?}", budgeted.attempts);
    assert_eq!(budgeted.attempts[handed].transition.as_deref(), Some("J"));
    assert!(reason.ends_with(&format!("{ROUTE_B} truncated at nu_max_classes=30]")), "{reason}");

    for property in [SmtProperty::place_bound("done", 0), SmtProperty::DeadlockFree] {
        let unbudgeted = verify_two_mints(&net, property, false, 30);
        let reason = unknown_reason(&unbudgeted);
        assert!(reason.contains("nu_max_classes=30"), "{reason}");
        assert!(reason.contains(ADVICE), "{reason}");
        assert_attempts_rules(&unbudgeted);
    }
}

/// \[NU-050\] AC8 (s27) and \[VER-003\] AC9: with no solver the pipeline answers `Unknown`;
/// Route B, tried for it, proves the bound.
#[test]
fn nu050_ac8_a_budgeted_unknown_goes_to_route_b() {
    let _env = lock();
    let net = two_mints_net(false);
    let result = without_z3(|| verify_two_mints(&net, SmtProperty::place_bound("done", 0), true, 100_000));
    assert!(result.is_proven(), "{:?}\n{}", result.verdict, result.report);
    assert_eq!(result.route, VerificationRoute::NuScg, "{}", result.report);
    assert_eq!(listed(&result), ["IC3/PDR query declined".to_string(), format!("{ROUTE_B} decided")]);
    assert!(result.attempts[0].reason.starts_with("z3 unavailable ("), "{:?}", result.attempts);
    assert!(!result.attempts[0].by_name);
    assert!(result.by_name());
    assert_attempts_rules(&result);
    assert!(
        result.report.contains(
            "ν-net: the exact Route B decides the query the pipeline left Unknown (NU-050).\n\
             === ν-net Route B: name-aware state-class graph (NU-050) ===\n"
        ),
        "{}",
        result.report
    );
}

/// \[NU-050\] s27, \[VER-006\]: under `Ignore` the environment places never receive a token,
/// so Route B, tried for the pipeline's `Unknown`, proves the bound only vacuously. The
/// `Proven` is refused and the `Unknown` stays.
#[test]
fn nu050_route_b_on_unknown_refuses_a_vacuous_proof_under_ignore() {
    let _env = lock();
    let net = two_mints_net(false);
    let result = without_z3(|| {
        SmtVerifier::for_net(&net)
            .initial_marking(MarkingStateBuilder::new().tokens("budget", 2).build())
            .environment_places(["job".to_string(), "job2".to_string()])
            .environment_mode(EnvironmentAnalysisMode::Ignore)
            .mint_transitions(["F1".to_string(), "F2".to_string()])
            .fragment_mode(FragmentMode::Extended)
            .carrier_places(Vec::new())
            .budget_place("budget")
            .property(SmtProperty::place_bound("done", 0))
            .timeout(15_000)
            .verify()
    });
    let reason = unknown_reason(&result);
    assert!(
        reason.contains(
            "Route B did not decide: environment places present but not modeled (mode=Ignore); a proof would be \
             vacuous"
        ),
        "{reason}"
    );
    let route_b = route_b_entries(&result);
    assert_eq!(route_b.len(), 1, "{:?}", result.attempts);
    assert_eq!(route_b[0].outcome, AttemptOutcome::Refused, "{:?}", result.attempts);
    assert!(!result.by_name());
    assert_attempts_rules(&result);
}

/// \[NU-050\] AC9 (s28) and \[VER-003\] AC9: Route B, tried for the pipeline's `Unknown`,
/// truncates, and the reason gives both, then lists both attempts.
#[test]
fn nu050_ac9_both_reasons_when_route_b_does_not_decide() {
    let _env = lock();
    let net = net_t();
    let result = without_z3(|| verify_t(&net, SmtProperty::place_bound("A", 1), true));
    let reason = unknown_reason(&result);
    assert!(
        reason.starts_with(
            "z3 binary not found: /nonexistent/libpetri-z3; install z3 >= 4.8.0 or set LIBPETRI_Z3; Route B did \
             not decide: ν name-aware state-class graph truncated at nu_max_classes=50 classes (NU-050, Route B) \
             with a budget place declared; the most tokens in a stored class are on 'spill' ("
        ),
        "{reason}"
    );
    assert!(
        reason.ends_with(&format!(
            "or raise nu_max_classes. (NU-050) [attempts: IC3/PDR query declined; {ROUTE_B} truncated at \
             nu_max_classes=50]"
        )),
        "{reason}"
    );
    // The report says what Route B did and ends with the reason, attempts included.
    assert!(
        result.report.contains(
            "ν-net: Route B, tried for the query the pipeline left Unknown, did not decide (NU-050): ν name-aware \
             state-class graph truncated at nu_max_classes=50 classes"
        ),
        "{}",
        result.report
    );
    assert!(result.report.contains(&format!("UNKNOWN: {reason}\n")), "{}", result.report);
    // The pipeline's route stays.
    assert_eq!(result.route, VerificationRoute::Unavailable);
    assert_eq!(listed(&result), ["IC3/PDR query declined".to_string(), format!("{ROUTE_B} truncated")]);
    let route_b = &result.attempts[1];
    let limit = route_b.limit.as_ref().expect("the class bound");
    assert_eq!((limit.name.as_str(), limit.value), ("nu_max_classes", 50));
    assert_eq!(route_b.place.as_deref(), Some("spill"));
    assert!(!result.by_name());
    assert_attempts_rules(&result);
}

/// \[VER-003\] AC9, first case: Route B truncates on a quiescence property, Route A's
/// coloured fixpoint query decides it name-exactly.
#[test]
fn ver003_ac9_route_b_truncated_then_the_coloured_query_decides() {
    let _env = lock();
    if !z3_available() {
        eprintln!("skipping ver003_ac9_route_b_truncated_*: z3 not available");
        return;
    }
    let result = verify_t(&net_t(), SmtProperty::DeadlockFree, true);
    assert!(result.is_proven(), "{:?}\n{}", result.verdict, result.report);
    assert_eq!(listed(&result), [format!("{ROUTE_B} truncated"), "IC3/PDR query decided".to_string()]);
    let route_b = &result.attempts[0];
    let limit = route_b.limit.as_ref().expect("the class bound");
    assert_eq!((limit.name.as_str(), limit.value), ("nu_max_classes", 50));
    assert_eq!(route_b.place.as_deref(), Some("spill"));
    assert!(result.attempts[1].by_name);
    assert!(result.by_name());
    assert_attempts_rules(&result);
}

/// \[VER-003\] s12-s16 across the routes: the phases in the order they ran, one `decided`
/// on the result's route, `by_name` only for a name-exact decision.
#[test]
fn ver003_attempts_are_listed_in_order_on_every_route() {
    let _env = lock();
    if !z3_available() {
        eprintln!("skipping ver003_attempts_are_listed_*: z3 not available");
        return;
    }
    // A plain chain: the enumeration decides after the linear bound hands over.
    let p0 = Place::<()>::new("p0");
    let p1 = Place::<()>::new("p1");
    let chain = PetriNet::builder("chain")
        .transitions([Transition::builder("T").input(one(&p0)).output(out_place(&p1)).action(fork()).build()])
        .build();
    let verifier = || {
        SmtVerifier::for_net(&chain)
            .initial_marking(MarkingStateBuilder::new().tokens("p0", 1).build())
            .timeout(15_000)
    };
    let violated = verifier().property(SmtProperty::place_bound("p1", 0)).verify();
    assert!(violated.is_violated(), "{}", violated.report);
    assert_eq!(listed(&violated), ["linear bound unknown", "state-space enumeration decided"]);
    assert_eq!(violated.attempts[1].reason, "counterexample of 1 firing(s)");
    assert!(!violated.by_name());
    assert_attempts_rules(&violated);

    // The linear bound proves it structurally.
    let structural = verifier().property(SmtProperty::place_bound("p1", 1)).verify();
    assert!(structural.is_proven(), "{}", structural.report);
    assert_eq!(listed(&structural), ["linear bound decided"]);
    assert_eq!(structural.attempts[0].route, VerificationRoute::Structural);
    assert_eq!(structural.attempts[0].reason, "structural");
    assert_attempts_rules(&structural);

    // No enumeration, no linear bound: the state-equation phase decides, and with the
    // flat phases off the fixpoint query does.
    let flat = || verifier().property(SmtProperty::place_bound("p1", 1)).enumeration_max_classes(0).linear_bound(false);
    let state_equation = flat().verify();
    assert!(state_equation.is_proven(), "{}", state_equation.report);
    assert_eq!(listed(&state_equation), ["state-equation phase decided"]);
    assert_eq!(state_equation.attempts[0].reason, "state-equation");
    assert_attempts_rules(&state_equation);
    let fixpoint = flat().state_equation_phase(false).firing_bound(false).witness_depth(0).verify();
    assert!(fixpoint.is_proven(), "{}", fixpoint.report);
    assert_eq!(listed(&fixpoint), ["IC3/PDR query decided"]);
    assert_eq!(fixpoint.attempts[0].reason, "IC3/PDR");
    assert!(!fixpoint.by_name());
    assert_attempts_rules(&fixpoint);
    // The witness phase hands over at its depth before the fixpoint query decides.
    let witnessed = flat().state_equation_phase(false).firing_bound(false).verify();
    assert_eq!(listed(&witnessed), ["witness phase unknown", "IC3/PDR query decided"]);
    let limit = witnessed.attempts[0].limit.as_ref().expect("the witness depth");
    assert_eq!((limit.name.as_str(), limit.value), ("witness_depth", 8));
    assert_attempts_rules(&witnessed);

    // Route B decides up front on a ν-net without a budget place.
    let net = two_mints_net(false);
    let route_b = verify_two_mints(&net, SmtProperty::place_bound("done", 0), false, 100_000);
    assert!(route_b.is_proven(), "{}", route_b.report);
    assert_eq!(listed(&route_b), [format!("{ROUTE_B} decided")]);
    assert_eq!(route_b.attempts[0].reason, "ν name-partition SCG (NU-050, Route B)");
    assert!(route_b.by_name());
    assert_attempts_rules(&route_b);

    // With a budget place the name-blind run is handed to Route B, which refutes it.
    let refuted = verify_two_mints(&net, SmtProperty::place_bound("done", 0), true, 100_000);
    assert!(refuted.is_proven(), "{}", refuted.report);
    let last_two: Vec<String> = listed(&refuted).into_iter().rev().take(2).collect();
    assert_eq!(last_two, [format!("{ROUTE_B} decided"), "witness phase refused".to_string()]);
    assert!(refuted.by_name());
    assert_attempts_rules(&refuted);

    // An `Unknown` carries no decided attempt and is not name-exact.
    let unknown = verify_t(&net_t(), SmtProperty::name_aligned(["A", "B"]), true);
    assert!(matches!(unknown.verdict, Verdict::Unknown { .. }));
    assert_attempts_rules(&unknown);
}

/// \[VER-003\] s15, \[VER-013\]: a stopped call keeps the stop reason exactly, its last
/// attempt `stopped` at the total budget.
#[test]
fn ver003_a_stopped_call_keeps_the_stop_reason() {
    let _env = lock();
    let net = two_mints_net(false);
    let result = SmtVerifier::for_net(&net)
        .initial_marking(MarkingStateBuilder::new().tokens("budget", 2).build())
        .mint_transitions(["F1".to_string(), "F2".to_string()])
        .fragment_mode(FragmentMode::Extended)
        .carrier_places(Vec::new())
        .budget_place("budget")
        .property(SmtProperty::place_bound("done", 0))
        .total_budget(0)
        .verify();
    assert_eq!(unknown_reason(&result), "total verification budget of 0 ms exhausted during net preparation");
    assert_eq!(listed(&result), ["net preparation stopped"]);
    let limit = result.attempts[0].limit.as_ref().expect("the total budget");
    assert_eq!((limit.name.as_str(), limit.value), ("total_budget_ms", 0));
    assert_attempts_rules(&result);
}
