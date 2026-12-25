//! [VER-001] AC6: a net in which two transitions share a name ([CORE-021]) is refused at every
//! entry point. The verdicts per route setup are the `shared-name-` cases of
//! `rest-fixtures.json`.

use std::collections::HashSet;

use libpetri_core::action::fork;
use libpetri_core::arc::inhibitor;
use libpetri_core::input::one;
use libpetri_core::output::{out_place, xor};
use libpetri_core::petri_net::PetriNet;
use libpetri_core::place::Place;
use libpetri_core::timing::{deadline, immediate, window};
use libpetri_core::transition::Transition;
use libpetri_verification::analyzer::TimePetriNetAnalyzer;
use libpetri_verification::in_flight::{InFlight, split_in_flight};
use libpetri_verification::marking_state::MarkingStateBuilder;
use libpetri_verification::property::SmtProperty;
use libpetri_verification::reaping::reapable_transitions;
use libpetri_verification::result::Verdict;
use libpetri_verification::scg_verifier::{ScgOutcome, decide_over_state_space_reaping};
use libpetri_verification::state_class_graph::StateClassGraph;

const REASON: &str = "transition 'j' shares its name with another transition of the net, and the \
                      verifier tells transitions apart by name (VER-001); rename one of them";

fn t(name: &str, from: &str, to: &str) -> Transition {
    let (from, to) = (Place::<()>::new(from), Place::<()>::new(to));
    Transition::builder(name).input(one(&from)).output(out_place(&to)).action(fork()).build()
}

/// Two loops, of which only the one on `p` ever fires from `{p: 1}`.
fn loops(first: &str, second: &str) -> PetriNet {
    PetriNet::builder("loops").transitions([t(first, "p", "p"), t(second, "z", "z")]).build()
}

/// The loop on `z` never fires, and by name the loop on `p` used to count for it.
#[test]
fn the_liveness_analysis_answers_neither_question() {
    let analyze = |net: &PetriNet| {
        TimePetriNetAnalyzer::for_net(net)
            .initial_marking(MarkingStateBuilder::new().tokens("p", 1).build())
            .goal_place("p")
            .build()
            .analyze()
    };
    let refused = analyze(&loops("j", "j"));
    assert!(!refused.is_l4_live && !refused.is_goal_live && !refused.is_complete, "{}", refused.report);
    assert!(refused.report.ends_with(&format!("UNKNOWN: {REASON}")), "{}", refused.report);
    assert!(!refused.report.contains("VERIFIED"), "{}", refused.report);
    let apart = analyze(&loops("j1", "j2"));
    assert!(apart.is_goal_live && !apart.is_l4_live && apart.is_complete, "{}", apart.report);
}

#[test]
fn a_graph_route_called_on_its_own_answers_unknown() {
    let late = Transition::builder("j")
        .input(one(&Place::<()>::new("x")))
        .output(out_place(&Place::<()>::new("b")))
        .timing(deadline(5))
        .action(fork())
        .build();
    let net = PetriNet::builder("reap").transitions([t("j", "a", "b"), late]).build();
    let m0 = MarkingStateBuilder::new().tokens("a", 1).build();
    let graph = StateClassGraph::build(&net, &m0, 100);
    let outcome = decide_over_state_space_reaping(
        &graph, &m0, &SmtProperty::DeadlockFree, &["b".to_string()], &[], &reapable_transitions(&net),
    );
    let ScgOutcome::Decided { verdict, .. } = outcome else {
        panic!("the graph closes, so the route decides");
    };
    assert!(matches!(&verdict, Verdict::Unknown { reason } if reason == REASON), "{verdict:?}");
}

/// [CORE-021], [VER-010]: the clocks stay apart, so the graph is the one of the same net with
/// distinct names: the same classes in the same order, the same edges.
#[test]
fn a_state_class_graph_is_the_graph_of_the_same_net_with_distinct_names() {
    let mut seed: u64 = 1;
    let mut random = |n: u64| {
        seed = seed * 48271 % 2147483647;
        seed % n
    };
    for _ in 0..300 {
        let specs: Vec<_> = (0..3 + random(3))
            .map(|_| {
                let early = random(4);
                let (from, to) = (format!("p{}", random(4)), format!("p{}", random(4)));
                let timing = if random(3) == 0 { immediate() } else { window(early, early + 1 + random(4)) };
                (from, to, timing)
            })
            .collect();
        let shape = |shared: bool| {
            let net = PetriNet::builder("shape")
                .transitions(specs.iter().enumerate().map(|(i, (from, to, timing))| {
                    Transition::builder(if shared { "j".to_string() } else { format!("t{i}") })
                        .input(one(&Place::<()>::new(from.as_str())))
                        .output(out_place(&Place::<()>::new(to.as_str())))
                        .timing(*timing)
                        .action(fork())
                        .build()
                }))
                .build();
            let m0 = MarkingStateBuilder::new().tokens("p0", 1).tokens("p1", 1).build();
            let graph = StateClassGraph::build(&net, &m0, 300);
            let markings: Vec<_> = graph.classes().iter().map(|c| c.marking.clone()).collect();
            let edges: Vec<_> = graph.edges().iter().map(|e| (e.from, e.to, e.branch_index)).collect();
            (markings, edges)
        };
        assert_eq!(shape(true), shape(false), "{specs:?}");
    }
}

/// [VER-021]: a branch is taken exactly when an edge fires that transition with it.
#[test]
fn the_xor_branch_analysis_reads_each_of_two_transitions_on_its_own_edges() {
    let x = |from: &str, a: &str, b: &str| {
        let (a, b) = (Place::<()>::new(a), Place::<()>::new(b));
        Transition::builder("j")
            .input(one(&Place::<()>::new(from)))
            .output(xor(vec![out_place(&a), out_place(&b)]))
            .action(fork())
            .build()
    };
    let net = PetriNet::builder("xor").transitions([x("p", "a", "b"), x("z", "c", "d")]).build();
    for (start, taken) in [("p", [2, 0]), ("z", [0, 2])] {
        let graph = StateClassGraph::build(&net, &MarkingStateBuilder::new().tokens(start, 1).build(), 100);
        let analysis = TimePetriNetAnalyzer::analyze_xor_branches(&net, &graph);
        assert_eq!(analysis.branches.iter().map(|b| b.taken_branches.len()).collect::<Vec<_>>(), taken, "{start}");
        assert!(!analysis.is_xor_complete());
    }
}

/// The split on its own, which has no verifier in front of it.
#[test]
fn the_in_flight_split_refuses_a_transition_that_shares_its_name() {
    let watch = Transition::builder("v")
        .input(one(&Place::<()>::new("r")))
        .inhibitor(inhibitor(&Place::<()>::new("x")))
        .action(fork())
        .build();
    let net = PetriNet::builder("split").transitions([t("j", "p", "x"), t("j", "q", "y"), watch]).build();
    let InFlight::Refused { reason } = split_in_flight(&net, &HashSet::new(), &HashSet::new()) else {
        panic!("not refused");
    };
    assert!(reason.starts_with("transition 'j'") && reason.contains("another transition has the same name"), "{reason}");
}

#[cfg(feature = "z3")]
mod verifier {
    use super::*;
    use libpetri_verification::open_net::{OpenNetContract, OpenNetOptions, verify_open_net};
    use libpetri_verification::smt_verifier::SmtVerifier;

    fn verifier(net: &PetriNet) -> SmtVerifier<'_> {
        SmtVerifier::for_net(net)
            .initial_marking(MarkingStateBuilder::new().tokens("p", 1).build())
            .property(SmtProperty::place_bound("p", 1))
    }

    #[test]
    fn verify_answers_unknown() {
        let result = verifier(&loops("j", "j")).verify();
        assert!(matches!(&result.verdict, Verdict::Unknown { reason } if reason == REASON), "{}", result.report);
        assert_eq!(result.attempts.len(), 1, "{:?}", result.attempts);
        assert!(verifier(&loops("j1", "j2")).verify().verdict.is_proven());
    }

    #[test]
    #[should_panic(expected = "transition 'j' shares its name with another transition of the net")]
    fn encode_scripts_panics() {
        let _ = verifier(&loops("j", "j")).encode_scripts();
    }

    #[test]
    fn the_open_net_verifier_answers_unknown_before_either_route() {
        let net = PetriNet::builder("open").transitions([t("j", "p", "q"), t("j", "r", "q")]).build();
        let contract = OpenNetContract::builder().initial_tokens("r", 1).rest(["q"]).build();
        let result = verify_open_net(&net, &contract, &OpenNetOptions::default());
        assert!(matches!(&result.verdict, Verdict::Unknown { reason } if reason == REASON), "{}", result.report);
        assert_eq!(result.class_count, 0, "{}", result.report);
        assert!(
            result.report.contains("skipped (two transitions of the closed net share a name (VER-001))"),
            "{}",
            result.report
        );
    }
}
