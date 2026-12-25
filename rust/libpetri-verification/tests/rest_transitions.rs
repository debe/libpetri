//! Rest transitions ([VER-026]), beyond what the shared fixtures of `tests/rest_fixtures.rs`
//! express: unknown names, the refusals of `encode_scripts`, open-net contracts, the
//! state-space cache and `SubnetDef::verify`. The premise on a running host is checked in the
//! umbrella crate (`libpetri/tests/rest_transitions_premise.rs`). Mirrors TypeScript's
//! `tests/verification/rest-transitions.test.ts`.
//!
//! Enumeration decides every query here before a solver is resolved, except where a test
//! says otherwise.

#![cfg(feature = "z3")]

#[path = "common/json.rs"]
mod json;
#[path = "common/rest_fixtures.rs"]
mod rest_fixtures;
use json::parse_json;

use libpetri_core::petri_net::PetriNet;
use libpetri_core::place::Place;
use libpetri_core::subnet_def::SubnetDef;
use libpetri_core::token::Token;
use libpetri_verification::environment::{always_available, arrivals};
use libpetri_verification::harness::{SubnetVerifyExt, SubnetVerifyOptions, VerificationHarness, token_supplier};
use libpetri_verification::marking_state::{MarkingState, MarkingStateBuilder};
use libpetri_verification::open_net::{OpenNetContract, OpenNetOptions, OpenNetResult, verify_open_net};
use libpetri_verification::property::SmtProperty;
use libpetri_verification::result::{Verdict, VerificationResult, VerificationRoute};
use libpetri_verification::smt_verifier::{SmtVerifier, z3_available};
use libpetri_verification::state_space_cache::StateSpaceCache;

/// `c` outlives the answer of `a`, and `next` opens the next turn.
const TURN: &str = r#"
    {"name": "a", "in": ["in"], "out": ["y", "ans"]},
    {"name": "c", "in": ["y"]},
    {"name": "next", "in": ["ans"], "out": ["in"]}"#;

/// A net of rows in the schema of the shared fixtures.
fn net(rows: &str) -> PetriNet {
    rest_fixtures::net_of(&parse_json(&format!(r#"{{"id": "rest", "transitions": [{rows}]}}"#)))
}

fn marking(tokens: &[(&str, usize)]) -> MarkingState {
    tokens.iter().fold(MarkingStateBuilder::new(), |m, (p, n)| m.tokens(*p, *n)).build()
}

/// The bound 1 on `y` from one token in `in`, by enumeration.
fn y1<'a>(net: &'a PetriNet, rest: &[&str]) -> SmtVerifier<'a> {
    SmtVerifier::for_net(net)
        .initial_marking(marking(&[("in", 1)]))
        .property(SmtProperty::place_bound("y", 1))
        .linear_bound(false)
        .enumeration_max_classes(20)
        .rest_transitions(rest.iter().map(|n| n.to_string()))
}

fn reason(r: &VerificationResult) -> &str {
    match &r.verdict {
        Verdict::Unknown { reason } => reason,
        other => panic!("expected Unknown, got {other:?}\n{}", r.report),
    }
}

#[test]
fn an_empty_list_changes_nothing() {
    let net = net(TURN);
    let plain = SmtVerifier::for_net(&net)
        .initial_marking(marking(&[("in", 1)]))
        .property(SmtProperty::place_bound("y", 1))
        .linear_bound(false)
        .enumeration_max_classes(20)
        .verify();
    let empty = y1(&net, &[]).verify();
    let timeless = |r: &VerificationResult| -> Vec<String> {
        r.report.lines().filter(|l| !l.starts_with("Elapsed: ")).map(String::from).collect()
    };
    assert_eq!(timeless(&empty), timeless(&plain));
    assert_eq!(empty.counterexample_transitions, plain.counterexample_transitions);
    assert!(!plain.report.contains("VER-026"), "{}", plain.report);
}

/// As a mint name that is not in the net: `verify` answers `Unknown` with the reason.
#[test]
fn a_name_that_is_not_in_the_net_is_rejected() {
    let net = net(TURN);
    let two = "rest transitions 'nxt', 'zz' not in the net (VER-026)";
    let r = y1(&net, &["next", "zz", "nxt"]).verify();
    assert_eq!(reason(&r), two);
    assert_eq!(r.route, VerificationRoute::Unavailable);
    let one = y1(&net, &["next"]).rest_transition("nxt").verify();
    assert_eq!(reason(&one), "rest transition 'nxt' not in the net (VER-026)");
}

/// `encode_scripts` has no verdict to give, so it panics with the reason.
#[test]
#[should_panic(expected = "rest transitions 'nxt', 'zz' not in the net (VER-026)")]
fn encode_scripts_panics_for_a_name_that_is_not_in_the_net() {
    let net = net(TURN);
    let _ = y1(&net, &["next", "zz", "nxt"]).encode_scripts();
}

#[test]
#[should_panic(expected = "rest transition 'later' has delayed timing")]
fn encode_scripts_panics_for_a_net_the_guard_cannot_answer_for() {
    let later = r#"{"name": "later", "in": ["ans"], "timing": {"type": "delayed", "afterMs": 5}}"#;
    let net = net(&format!("{TURN}, {later}"));
    let _ = y1(&net, &["later"]).encode_scripts();
}

/// Each refusal, under both readings of a reapable transition.
#[test]
fn a_net_the_guard_cannot_answer_for_is_refused() {
    let listed = |timing: &str| format!(r#"{TURN}, {{"name": "later", "in": ["ans"], "out": ["in"], "timing": {timing}}}"#);
    let unlisted = |timing: &str| {
        TURN.replace(r#"{"name": "c", "in": ["y"]}"#, &format!(r#"{{"name": "c", "in": ["y"], "timing": {timing}}}"#))
    };
    let deadline = r#"{"type": "deadline", "byMs": 5}"#;
    let window = r#"{"type": "window", "earliestMs": 1, "latestMs": 5}"#;
    let delayed = r#"{"type": "delayed", "afterMs": 5}"#;
    let cases = [
        (format!(r#"{TURN}, {{"name": "join", "in": ["k1", "k2"], "match": 1}}"#), "join", "is a ν-join"),
        (listed(delayed), "later", "has delayed timing"),
        (listed(r#"{"type": "exact", "atMs": 5}"#), "later", "has exact timing"),
        (listed(window), "later", "has window timing"),
        (listed(deadline), "later", "has deadline timing"),
        // The listed transitions are named before the others.
        (unlisted(deadline) + &listed(delayed)[TURN.len()..], "later", "has delayed timing"),
        (unlisted(deadline), "c", "has deadline timing"),
        (unlisted(window), "c", "has window timing"),
    ];
    for (rows, name, why) in cases {
        let net = net(&rows);
        let rest: &[&str] = if name == "c" { &["next"] } else { &["next", name] };
        let expected = format!("transition '{name}' {why}");
        for strict in [false, true] {
            let r = y1(&net, rest).assume_no_reaping(strict).verify();
            assert!(reason(&r).contains(&expected), "{}", reason(&r));
            assert!(reason(&r).contains("VER-026"), "{}", reason(&r));
            assert_eq!(r.route, VerificationRoute::Unavailable, "{}", r.report);
            assert_eq!(r.attempts.len(), 1, "{:?}", r.attempts);
            assert_eq!(r.attempts[0].transition.as_deref(), Some(name), "{:?}", r.attempts);
            assert!(r.report.contains("Rest transitions (VER-026): "), "{}", r.report);
        }
    }
}

/// A verification against a contract closes the net with the host's side already in it.
#[test]
fn an_open_net_contract_rejects_the_option_through_its_hook() {
    let net = net(&TURN.replace(r#""out": ["in"]"#, r#""out": ["fin"]"#));
    let contract = OpenNetContract::builder().arrive(1, ["in"]).expect("out", 1, ["fin"]).build();
    let ask = |rest: &'static str, configure: fn(SmtVerifier<'_>) -> SmtVerifier<'_>| -> OpenNetResult {
        let options = OpenNetOptions::default()
            .with_configure_smt(Box::new(move |v| configure(v).rest_transition(rest)));
        verify_open_net(&net, &contract, &options)
    };
    let rejected = |r: OpenNetResult, why: &str| {
        assert!(matches!(&r.verdict, Verdict::Unknown { reason } if reason == why), "{:?}\n{}", r.verdict, r.report);
        assert_eq!(r.class_count, 0, "{}", r.report);
    };
    let in_contract = "rest transitions cannot be listed for a verification against an open-net contract \
                       (VER-022, VER-026)";
    rejected(ask("next", |v| v), in_contract);
    rejected(ask("nope", |v| v), "rest transition 'nope' not in the net (VER-026)");
    // Before a mint or a carrier that is not in the net either.
    rejected(ask("next", |v| v.mint_transition("m").carrier_place("k")), in_contract);
    let plain = verify_open_net(&net, &contract, &OpenNetOptions::default());
    assert!(plain.class_count > 0, "{}", plain.report);
}

#[test]
fn the_cache_shares_no_graph_across_rest_transitions() {
    let net = net(TURN);
    let cache = StateSpaceCache::new();
    let ask = |rest: &[&str]| y1(&net, rest).state_space_cache(&cache).verify();
    assert!(ask(&["next"]).is_proven());
    assert!(ask(&[]).is_violated());
    assert_eq!(cache.build_count(), 2);
    let again = ask(&["next"]);
    assert!(again.is_proven(), "{}", again.report);
    assert!(again.report.contains("reused cached state space"), "{}", again.report);
    assert!(ask(&["c"]).is_violated());
    assert_eq!(cache.build_count(), 3);
}

/// An arrival still to come blocks nothing ([VER-006]), while the same step written into the net
/// by hand does, so the two graphs differ although the closed nets are alike.
#[test]
fn the_cache_shares_no_graph_between_arrivals_and_their_closure_by_hand() {
    let rows = r#"{"name": "use", "in": ["e"], "out": ["u"]}, {"name": "next", "in": ["r"], "out": ["z"]}"#;
    let open = net(rows);
    let closed = net(&format!(
        r#"{rows}, {{"name": "env:arrive?[0]:e", "in": ["env:optional[0]"], "out": ["e"]}},
        {{"name": "env:decline[0]", "in": ["env:optional[0]"]}}"#
    ));
    let cache = StateSpaceCache::new();
    let ask = |net, held: &[(&str, usize)]| {
        SmtVerifier::for_net(net)
            .initial_marking(marking(held))
            .property(SmtProperty::unreachable(vec!["z".into(), "env:optional[0]".into()]))
            .linear_bound(false)
            .partial_order_reduction(false)
            .rest_transition("next")
            .state_space_cache(&cache)
    };
    let arriving = ask(&open, &[("r", 1)]).environment_places(["e".to_string()]).environment_mode(arrivals(1)).verify();
    assert!(arriving.is_violated(), "{}", arriving.report);
    let by_hand = ask(&closed, &[("r", 1), ("env:optional[0]", 1)]).verify();
    assert!(by_hand.is_proven(), "{}", by_hand.report);
    assert_eq!(cache.build_count(), 2);
}

/// The graph remembers what it fired, so a reused one still names the rest.
#[test]
fn a_cached_graph_names_the_rest_transition_it_never_fires() {
    let net = net(&format!(r#"{TURN}, {{"name": "tick", "in": ["clock"], "out": ["clock"]}}"#));
    let cache = StateSpaceCache::new();
    let ask = || {
        y1(&net, &["next"])
            .initial_marking(marking(&[("in", 1), ("clock", 1)]))
            .state_space_cache(&cache)
            .verify()
    };
    let note = "the closed graph never fires the rest transition 'next'";
    let built = ask();
    assert!(built.report.contains(note), "{}", built.report);
    let again = ask();
    assert!(again.report.contains("reused cached state space"), "{}", again.report);
    assert!(again.report.contains(note), "{}", again.report);
}

/// `k` resets the output of `next`, which would split any other transition ([VER-004]).
#[test]
fn a_rest_transition_stays_one_step() {
    let net = net(&format!(r#"{TURN}, {{"name": "k", "in": ["abort"], "reset": ["in"]}}"#));
    let ask = |rest: &[&str]| y1(&net, rest).initial_marking(marking(&[("in", 1), ("abort", 1)])).verify();
    let listed = ask(&["next"]);
    assert!(!listed.report.contains("In-flight actions (VER-004)"), "{}", listed.report);
    let unlisted = ask(&[]);
    assert!(unlisted.report.contains("In-flight actions (VER-004)"), "{}", unlisted.report);
}

/// Two mints and a join, beside a listed `next` that writes `to`.
fn joining(to: &str, more: &str) -> PetriNet {
    net(&format!(
        r#"{{"name": "mintA", "in": ["p"], "out": ["a"]}}, {{"name": "mintB", "in": ["q"], "out": ["b"]}},
           {{"name": "join", "in": ["a", "b"], "out": ["done"], "match": 1}},
           {{"name": "next", "in": ["answer"], "out": ["{to}"]}}{more}"#
    ))
}

/// Consuming a budget place makes no mint of a rest transition: Route A's encoding, which has
/// no certificate script, stands aside for the flat one.
#[test]
fn a_listed_write_to_a_coloured_place_leaves_the_name_coloured_encoding() {
    let flat = |to: &str| {
        let net = joining(to, "");
        SmtVerifier::for_net(&net)
            .initial_marking(marking(&[("p", 1), ("q", 1), ("answer", 1)]))
            .property(SmtProperty::unreachable(vec!["done".into()]))
            .budget_places(["p", "q", "answer"].map(String::from))
            .rest_transition("next")
            .encode_scripts()
            .certificate
            .is_some()
    };
    assert!(!flat("z"));
    assert!(flat("a"));
}

/// An arrival into a coloured place is the reason given before a listed write to one
/// ([VER-006] AC10).
#[test]
fn an_arrival_into_a_coloured_place_is_named_before_a_listed_write() {
    let net = joining("b", "");
    for property in [SmtProperty::unreachable(vec!["done".into()]), SmtProperty::name_aligned(["a"])] {
        let r = SmtVerifier::for_net(&net)
            .initial_marking(marking(&[("q", 1), ("answer", 1)]))
            .property(property)
            .mint_transitions(["mintA", "mintB"].map(String::from))
            .environment_places(["a".to_string()])
            .environment_mode(arrivals(1))
            .rest_transition("next")
            .verify();
        assert!(reason(&r).contains("is fed by arrivals(k)"), "{}", r.report);
    }
}

/// With a coloured place marked Route B builds no graph, so what an unlisted transition reads
/// from an environment place does not matter to it. A name-alignment property has no other
/// route, and names the environment place first.
#[test]
fn the_environment_test_applies_where_route_b_would_decide() {
    let net = joining("z", r#", {"name": "start", "in": ["e"], "out": ["x"]}"#);
    let ask = |property: SmtProperty| {
        SmtVerifier::for_net(&net)
            .initial_marking(marking(&[("a", 1), ("q", 1), ("answer", 1)]))
            .property(property)
            .mint_transitions(["mintA", "mintB"].map(String::from))
            .environment_places(["e".to_string()])
            .environment_mode(always_available())
            .rest_transition("next")
            .verify()
    };
    let tested = "environment place 'e' is tested by the unlisted transition 'start'";
    let below = ask(SmtProperty::unreachable(vec!["done".into()]));
    assert!(!below.report.contains(tested), "{}", below.report);
    let aligned = ask(SmtProperty::name_aligned(["a"]));
    assert!(reason(&aligned).contains(tested), "{}", aligned.report);
}

/// The attempt that found a name-blind run past an enabled join says why the run went on to
/// Route B.
#[test]
fn a_run_past_a_join_names_the_step_in_its_attempt() {
    if !z3_available() {
        eprintln!("skipping: z3 binary not on PATH");
        return;
    }
    let id = "rest-withholds-a-name-blind-run-that-fires-a-listed-1";
    let fixtures = rest_fixtures::rest_fixtures();
    let fixture = fixtures.iter().find(|f| f.str("id") == id).expect("the shared fixture");
    let r = rest_fixtures::verifier(fixture, &rest_fixtures::net_of(fixture)).verify();
    let handed = "the name-blind counterexample fires the rest transition 'next' at a marking whose counts \
                  enable the matched transition 'join', which holds it back when the names match (VER-026); \
                  handed to Route B (NU-050)";
    let attempt = r.attempts.iter().find(|a| a.reason == handed).unwrap_or_else(|| panic!("{:?}", r.attempts));
    assert_eq!(attempt.transition.as_deref(), Some("next"));
}

/// \[MOD-051\]: the option names transitions of the net the harness builds.
#[test]
fn a_subnet_harness_takes_the_names_of_the_net_it_builds() {
    let def = SubnetDef::<()>::builder("turn")
        .transitions(net(TURN).transitions().iter().cloned())
        .input_port("in", &Place::<String>::new("in"))
        .build();
    let harness = VerificationHarness::<()>::new()
        .input("in", token_supplier(|| Token::new(String::from("turn"))))
        .property(SmtProperty::place_bound("sut/y", 1));
    let options = SubnetVerifyOptions::default()
        .with_environment_mode(arrivals(1))
        .with_configure(|v, _| v.rest_transition("sut/next").linear_bound(false));
    let result = def.verify_with_options(harness, options);
    let (_, r) = result.per_property.iter().next().expect("one property");
    assert!(r.is_proven(), "{}", r.report);
    assert!(r.report.contains("Rest transitions (VER-026): sut/next. "), "{}", r.report);
}
