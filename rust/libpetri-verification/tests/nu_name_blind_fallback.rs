//! \[NU-050\] the name-blind fallback: a key drain refuses a name-blind `Proven` (AC5),
//! and Route B decides a name-blind `Violated` on a net with match transitions (AC6),
//! which otherwise stands only when its counterexample fires no matched transition.
//! The same nets, and the same expected verdicts, as TypeScript, Java and the Python
//! binding.

#![cfg(feature = "z3")]

use libpetri_core::action::fork;
use libpetri_core::input::{at_least, one};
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
use libpetri_verification::result::{VerificationResult, VerificationRoute, Verdict};
use libpetri_verification::smt_verifier::{SmtVerifier, z3_available};

fn name(s: &String) -> NameId {
    NameId::new(s.clone())
}

/// AC5. `F1` mints a name onto `A` and `B`, `F2` one onto `A` and `ready`. `J` joins `A`
/// and `B` by name and drains `A` (`at_least(1)`): at run time it takes only the matched
/// name's tokens, so the token of `F2` stays on `A` and `G` marks `X`. The flat net
/// empties `A` and never marks `X`.
fn drain_net() -> PetriNet {
    let go1 = Place::<()>::new("go1");
    let go2 = Place::<()>::new("go2");
    let budget = Place::<()>::new("budget");
    let a = Place::<String>::new("A");
    let b = Place::<String>::new("B");
    let ready = Place::<()>::new("ready");
    let done = Place::<()>::new("done");
    let x = Place::<()>::new("X");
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
        .input(at_least(1, &a))
        .input(one(&b))
        .input(one(&ready))
        .match_spec(MatchSpec::builder().key(&a, name).key(&b, name).build())
        .output(out_place(&done))
        .action(fork())
        .build();
    let g = Transition::builder("G")
        .input(one(&a))
        .input(one(&done))
        .output(out_place(&x))
        .action(fork())
        .build();
    PetriNet::builder("drain").transitions([f1, f2, j, g]).build()
}

fn drain(net: &PetriNet, property: SmtProperty) -> SmtVerifier<'_> {
    SmtVerifier::for_net(net)
        .initial_marking(MarkingStateBuilder::new().tokens("go1", 1).tokens("go2", 1).tokens("budget", 2).build())
        .mint_transitions(["F1".to_string(), "F2".to_string()])
        .fragment_mode(FragmentMode::Extended)
        .carrier_places(Vec::new())
        .assume_atomic_firing(true)
        .property(property)
        .timeout(15_000)
}

/// AC6. `F1` mints a name onto `A`, `F2` another onto `B`, `J` joins `A` and `B` by
/// name: the names differ, so `J` never fires and `done` stays empty.
fn two_mints_net() -> PetriNet {
    let job = Place::<()>::new("job");
    let job2 = Place::<()>::new("job2");
    let budget = Place::<()>::new("budget");
    let a = Place::<String>::new("A");
    let b = Place::<String>::new("B");
    let done = Place::<()>::new("done");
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
    PetriNet::builder("two_mints").transitions([f1, f2, j]).build()
}

fn unknown_reason(result: &VerificationResult) -> &str {
    match &result.verdict {
        Verdict::Unknown { reason } => reason,
        other => panic!("expected Unknown, got {other:?}\n{}", result.report),
    }
}

/// AC5: the flat net proves `X` stays empty, which the executor refutes. With a budget
/// place the name-blind `Proven` is refused by name; without one the net is still never
/// `Proven`.
#[test]
fn a_key_drain_refuses_a_name_blind_proven() {
    if !z3_available() {
        eprintln!("skipping a_key_drain_refuses_a_name_blind_proven: z3 not available");
        return;
    }
    let net = drain_net();
    let drain_reason = "ν-join 'J' drains match key 'A' (at_least): at run time it consumes one name's \
                        tokens, the name-blind encoding consumes every token, so the encoding does not \
                        over-approximate the net (NU-050)";
    let budgeted = drain(&net, SmtProperty::place_bound("X", 0)).budget_place("budget").verify();
    // [VER-003]: the reason ends with every phase that ran.
    assert_eq!(
        unknown_reason(&budgeted),
        format!(
            "{drain_reason} [attempts: linear bound unknown; witness phase unknown at witness_depth=8; \
             IC3/PDR query refused]"
        ),
        "{}",
        budgeted.report
    );
    let refused = budgeted.attempts.last().expect("attempts");
    assert_eq!((refused.transition.as_deref(), refused.place.as_deref()), (Some("J"), Some("A")));
    // Every proving exit passes the guard, here on a bound that holds (`ready` is marked
    // once, so `J` fires once): the linear bound proves it, and Spacer without it.
    for linear in [true, false] {
        let result =
            drain(&net, SmtProperty::place_bound("done", 1)).budget_place("budget").linear_bound(linear).verify();
        // The linear bound's refusal is the only phase; Spacer's follows the witness phase.
        let expected = if linear {
            drain_reason.to_string()
        } else {
            format!("{drain_reason} [attempts: witness phase unknown at witness_depth=8; IC3/PDR query refused]")
        };
        assert_eq!(unknown_reason(&result), expected, "linear_bound({linear})\n{}", result.report);
        assert_eq!(
            result.report.contains("Result: property proven structurally (linear state-equation bound)"),
            linear,
            "linear_bound({linear})\n{}",
            result.report
        );
    }

    let unbudgeted = drain(&net, SmtProperty::place_bound("X", 0)).verify();
    assert!(!unbudgeted.is_proven(), "{:?}\n{}", unbudgeted.verdict, unbudgeted.report);
    assert!(matches!(unbudgeted.verdict, Verdict::Unknown { .. }), "{}", unbudgeted.report);
}

/// AC6: the name-blind run `F1, F2, J` joins two names. Route B, the exact route,
/// refutes it, with and without a budget place, under both environment modes.
#[test]
fn route_b_refutes_a_name_blind_counterexample_joining_two_names() {
    if !z3_available() {
        eprintln!("skipping route_b_refutes_a_name_blind_counterexample_*: z3 not available");
        return;
    }
    let net = two_mints_net();
    // Depth 0 skips the witness phase, so the fixpoint query's counterexample is the one
    // Route B refutes.
    for depth in [8, 0] {
        for mode in [EnvironmentAnalysisMode::AlwaysAvailable, EnvironmentAnalysisMode::Bounded { max_tokens: 1 }] {
            for budgeted in [false, true] {
                let mut verifier = SmtVerifier::for_net(&net)
                    .initial_marking(MarkingStateBuilder::new().tokens("budget", 2).build())
                    .environment_places(["job".to_string(), "job2".to_string()])
                    .environment_mode(mode.clone())
                    .mint_transitions(["F1".to_string(), "F2".to_string()])
                    .fragment_mode(FragmentMode::Extended)
                    .carrier_places(Vec::new())
                    .witness_depth(depth)
                    .property(SmtProperty::place_bound("done", 0))
                    .timeout(15_000);
                if budgeted {
                    verifier = verifier.budget_place("budget");
                }
                let result = verifier.verify();
                let tag = format!("depth {depth} {mode:?} budget={budgeted}");
                assert!(result.is_proven(), "{tag}: {:?}\n{}", result.verdict, result.report);
                assert_eq!(result.route, VerificationRoute::NuScg, "{tag}\n{}", result.report);
                if budgeted {
                    assert!(
                        result.report.contains(
                            "\nν-net: the exact Route B refutes the name-blind counterexample (NU-050).\n\
                             === ν-net Route B: name-aware state-class graph (NU-050) ===\n"
                        ),
                        "{tag}\n{}",
                        result.report
                    );
                }
            }
        }
    }
}

/// Route B confirms a name-blind `Violated` it decides with its own run, from the witness
/// phase and from the fixpoint query alike: `F1` marks `A`.
#[test]
fn route_b_confirms_a_violation_with_its_own_run() {
    if !z3_available() {
        eprintln!("skipping route_b_confirms_a_violation_with_its_own_run: z3 not available");
        return;
    }
    let net = two_mints_net();
    for depth in [8, 0] {
        let result = SmtVerifier::for_net(&net)
            .initial_marking(MarkingStateBuilder::new().tokens("budget", 2).build())
            .environment_places(["job".to_string(), "job2".to_string()])
            .environment_mode(EnvironmentAnalysisMode::AlwaysAvailable)
            .mint_transitions(["F1".to_string(), "F2".to_string()])
            .fragment_mode(FragmentMode::Extended)
            .carrier_places(Vec::new())
            .budget_place("budget")
            .witness_depth(depth)
            .property(SmtProperty::place_bound("A", 0))
            .timeout(15_000)
            .verify();
        assert!(result.is_violated(), "depth {depth}: {:?}\n{}", result.verdict, result.report);
        assert_eq!(result.route, VerificationRoute::NuScg, "depth {depth}\n{}", result.report);
        assert!(
            result.report.contains(
                "ν-net: the exact Route B confirms the name-blind counterexample; its own \
                 counterexample replaces it (NU-050).\n"
            ),
            "depth {depth}\n{}",
            result.report
        );
    }
}

/// A name-blind run that fires no matched transition is a run of the net, names or not:
/// `F1` marks `B`, Route B declines the key drain, and the `Violated` stands.
#[test]
fn a_name_blind_violated_firing_no_matched_transition_stands() {
    if !z3_available() {
        eprintln!("skipping a_name_blind_violated_firing_no_matched_transition_stands: z3 not available");
        return;
    }
    let net = drain_net();
    for depth in [8, 0] {
        let result = drain(&net, SmtProperty::place_bound("B", 0)).budget_place("budget").witness_depth(depth).verify();
        assert!(result.is_violated(), "depth {depth}: {:?}\n{}", result.verdict, result.report);
        assert_eq!(result.route, VerificationRoute::Smt, "depth {depth}\n{}", result.report);
        assert!(
            !result.counterexample_transitions.iter().any(|t| t == "J"),
            "depth {depth}: {:?}\n{}",
            result.counterexample_transitions,
            result.report
        );
        assert!(
            result.report.contains(
                "Note: the counterexample fires no matched (ν-join) transition, so name equality does \
                 not bear on it (NU-050).\n"
            ),
            "depth {depth}\n{}",
            result.report
        );
    }
}

/// A name-blind run that fires the join `J`, on a net Route B declines (the key drain
/// puts it outside the fragment): `Unknown`, naming `J` and why Route B did not decide.
/// From the witness phase and from the fixpoint query alike.
#[test]
fn a_name_blind_violated_route_b_cannot_decide_is_unknown() {
    if !z3_available() {
        eprintln!("skipping a_name_blind_violated_route_b_cannot_decide_is_unknown: z3 not available");
        return;
    }
    let net = drain_net();
    for depth in [8, 0] {
        let result = drain(&net, SmtProperty::place_bound("done", 0)).budget_place("budget").witness_depth(depth).verify();
        let reason = unknown_reason(&result);
        assert!(reason.contains("'J'"), "depth {depth}: {reason}\n{}", result.report);
        assert!(reason.contains("Route B did not decide: ν-net Route B (EXTENDED) declined"), "depth {depth}: {reason}");
        // [VER-003]: the phase whose run was handed to Route B is listed before it.
        let phase = if depth > 0 { "witness phase" } else { "IC3/PDR query" };
        assert!(
            reason.ends_with(&format!(
                "(NU-050) [attempts: linear bound unknown; {phase} refused; Route B (ν name-partition graph) declined]"
            )),
            "depth {depth}: {reason}"
        );
        assert_eq!(result.attempts[1].transition.as_deref(), Some("J"), "{:?}", result.attempts);
        assert!(result.counterexample_transitions.is_empty(), "depth {depth}\n{}", result.report);
        // No RESULT block lists the run, so the line before the downgrade names it.
        let line = result.report.lines().position(|l| l.starts_with("Downgraded to UNKNOWN: ")).expect("downgrade");
        let previous = result.report.lines().nth(line - 1).unwrap_or_default();
        assert!(previous.starts_with("Name-blind firing sequence: "), "depth {depth}\n{}", result.report);
        assert!(previous.contains("J"), "depth {depth}\n{}", result.report);
    }
}

/// A name-blind `Violated` whose run was not replayed may fire a matched transition, so
/// it does not stand when Route B cannot decide: `Unknown`, naming every matched
/// transition.
#[test]
fn a_name_blind_violated_without_a_replayed_run_is_unknown() {
    if !z3_available() {
        eprintln!("skipping a_name_blind_violated_without_a_replayed_run_is_unknown: z3 not available");
        return;
    }
    let net = drain_net();
    let result = drain(&net, SmtProperty::place_bound("done", 0))
        .budget_place("budget")
        .witness_depth(0)
        .counterexample_replay(false)
        .verify();
    let reason = unknown_reason(&result);
    assert!(
        reason.starts_with(
            "the name-blind counterexample was not replayed, so it may fire the matched transition(s) \
             'J', whose name equality the encoding does not check, and Route B did not decide: "
        ),
        "{reason}\n{}",
        result.report
    );
    assert!(
        reason.ends_with(
            "(NU-050) [attempts: linear bound unknown; IC3/PDR query refused; Route B (ν name-partition graph) \
             declined]"
        ),
        "{reason}"
    );
    assert!(!result.report.contains("Name-blind firing sequence"), "{}", result.report);
}

/// Route B decides a name-blind `Violated` under the priority semantics the caller
/// selected ([NU-052]). `H` pre-empts `L` on `C`, so under conflict priority `X` stays
/// empty; read priority-blind, `L` marks it. A budget place must not flip the verdict.
#[test]
fn route_b_confirms_under_the_selected_conflict_priority() {
    if !z3_available() {
        eprintln!("skipping route_b_confirms_under_the_selected_conflict_priority: z3 not available");
        return;
    }
    use libpetri_verification::priority_semantics::PrioritySemantics;
    let base = two_mints_net();
    let c = Place::<()>::new("C");
    let q = Place::<()>::new("Q");
    let x = Place::<()>::new("X");
    let y = Place::<()>::new("Y");
    let h = Transition::builder("H")
        .input(one(&c))
        .input(one(&q))
        .output(out_place(&y))
        .priority(10)
        .action(fork())
        .build();
    let l = Transition::builder("L").input(one(&c)).output(out_place(&x)).action(fork()).build();
    let net = PetriNet::builder("two_mints_conflict")
        .transitions(base.transitions().iter().cloned().chain([h, l]))
        .build();
    for depth in [8, 0] {
        for atomic in [true, false] {
            for budgeted in [false, true] {
                let mut verifier = SmtVerifier::for_net(&net)
                    .initial_marking(MarkingStateBuilder::new().tokens("budget", 2).tokens("C", 1).tokens("Q", 1).build())
                    .environment_places(["job".to_string(), "job2".to_string()])
                    .environment_mode(EnvironmentAnalysisMode::AlwaysAvailable)
                    .mint_transitions(["F1".to_string(), "F2".to_string()])
                    .fragment_mode(FragmentMode::Extended)
                    .carrier_places(Vec::new())
                    .priority_semantics(PrioritySemantics::Conflict)
                    .assume_atomic_firing(atomic)
                    .witness_depth(depth)
                    .property(SmtProperty::place_bound("X", 0))
                    .timeout(15_000);
                if budgeted {
                    verifier = verifier.budget_place("budget");
                }
                let result = verifier.verify();
                let tag = format!("depth {depth} atomic={atomic} budget={budgeted}");
                assert!(result.is_proven(), "{tag}: {:?}\n{}", result.verdict, result.report);
                assert_eq!(result.route, VerificationRoute::NuScg, "{tag}\n{}", result.report);
            }
        }
    }
}

/// Route B builds no graph when a coloured place starts marked. The reason names the
/// place, not a fragment the net is in.
#[test]
fn a_marked_coloured_place_is_named_as_why_route_b_did_not_decide() {
    if !z3_available() {
        eprintln!("skipping a_marked_coloured_place_is_named_as_why_route_b_did_not_decide: z3 not available");
        return;
    }
    let net = two_mints_net();
    let result = SmtVerifier::for_net(&net)
        .initial_marking(MarkingStateBuilder::new().tokens("budget", 2).tokens("A", 1).build())
        .environment_places(["job".to_string(), "job2".to_string()])
        .environment_mode(EnvironmentAnalysisMode::AlwaysAvailable)
        .mint_transitions(["F1".to_string(), "F2".to_string()])
        .fragment_mode(FragmentMode::Extended)
        .carrier_places(Vec::new())
        .budget_place("budget")
        .property(SmtProperty::place_bound("done", 0))
        .timeout(15_000)
        .verify();
    let reason = unknown_reason(&result);
    assert!(reason.contains("'J'"), "{reason}\n{}", result.report);
    assert!(
        reason.ends_with(
            "Route B did not decide: coloured place 'A' holds a token in the initial marking, which \
             Route B does not model (NU-050) [attempts: linear bound unknown; witness phase refused; \
             Route B (ν name-partition graph) declined]"
        ),
        "{reason}\n{}",
        result.report
    );
}
