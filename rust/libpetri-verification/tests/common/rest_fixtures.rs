//! The shared \[VER-026\] fixtures of `spec/verification-fixtures/rest-fixtures.json` (its
//! `$comment` is the schema): the net a fixture writes inline and the verifier it configures.
//! Needs the `json` module beside it.

#![allow(dead_code)]

use super::json::{Json, parse_json};

use libpetri_core::action::fork;
use libpetri_core::arc::{inhibitor, read, reset};
use libpetri_core::input::{exactly, one};
use libpetri_core::match_spec::MatchSpec;
use libpetri_core::name::NameId;
use libpetri_core::output::{and, out_place};
use libpetri_core::petri_net::PetriNet;
use libpetri_core::place::Place;
use libpetri_core::timing::{Timing, deadline, delayed, exact, window};
use libpetri_core::transition::Transition;
use libpetri_verification::environment::EnvironmentAnalysisMode;
use libpetri_verification::marking_state::{MarkingState, MarkingStateBuilder};
use libpetri_verification::name_fragment::FragmentMode;
use libpetri_verification::priority_semantics::PrioritySemantics;
use libpetri_verification::property::SmtProperty;
use libpetri_verification::smt_verifier::SmtVerifier;

/// Every field a fixture may have; [`verifier`] reads them all.
const FIELDS: &[&str] = &[
    "id",
    "transitions",
    "marking",
    "property",
    "restTransitions",
    "environmentPlaces",
    "environmentMode",
    "mintTransitions",
    "scripts",
    "expected",
    "sinkPlaces",
    "budgetPlaces",
    "carrierPlaces",
    "linearBound",
    "enumerationMaxClasses",
    "stateEquationPhase",
    "stateEquation",
    "firingBound",
    "witnessDepth",
    "partialOrderReduction",
    "assumeNoReaping",
    "assumeAtomicFiring",
    "nuMaxClasses",
    "timedCounterexampleCheck",
    "fragmentMode",
    "prioritySemantics",
];

pub fn rest_fixtures() -> Vec<Json> {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../spec/verification-fixtures/rest-fixtures.json");
    let raw = std::fs::read_to_string(path).expect("read rest-fixtures.json");
    parse_json(&raw).arr("fixtures").to_vec()
}

fn timing_of(t: &Json) -> Timing {
    let ms = |key: &str| t.usize(key) as u64;
    match t.str("type") {
        "delayed" => delayed(ms("afterMs")),
        "exact" => exact(ms("atMs")),
        "deadline" => deadline(ms("byMs")),
        "window" => window(ms("earliestMs"), ms("latestMs")),
        other => panic!("unmapped timing '{other}'"),
    }
}

/// The net of `fixture`, its transitions in the fixture's order. Two may share one name
/// (\[CORE-021\]).
pub fn net_of(fixture: &Json) -> PetriNet {
    let place = |n: &String| Place::<String>::new(n.as_str());
    let transitions = fixture.arr("transitions").iter().map(|row| {
        let ins: Vec<Place<String>> = row.str_arr_opt("in").iter().map(place).collect();
        let per_name = row.get("match").map(|_| row.usize("match"));
        let mut b = Transition::builder(row.str("name"));
        for p in &ins {
            b = b.input(match per_name {
                Some(n) if n > 1 => exactly(n, p),
                _ => one(p),
            });
        }
        if per_name.is_some() {
            let keys = ins.iter().fold(MatchSpec::builder(), |ms, p| ms.key(p, |s: &String| NameId::new(s.clone())));
            b = b.match_spec(keys.build());
        }
        let outs: Vec<Place<String>> = row.str_arr_opt("out").iter().map(place).collect();
        match outs.as_slice() {
            [] => {}
            [out] => b = b.output(out_place(out)),
            _ => b = b.output(and(outs.iter().map(out_place).collect())),
        }
        for p in row.str_arr_opt("read") {
            b = b.read(read(&place(&p)));
        }
        for p in row.str_arr_opt("inhibit") {
            b = b.inhibitor(inhibitor(&place(&p)));
        }
        for p in row.str_arr_opt("reset") {
            b = b.reset(reset(&place(&p)));
        }
        if let Some(t) = row.get("timing") {
            b = b.timing(timing_of(t));
        }
        if row.get("priority").is_some() {
            b = b.priority(row.usize("priority") as i32);
        }
        b.action(fork()).build()
    });
    PetriNet::builder(fixture.str("id")).transitions(transitions).build()
}

pub fn marking_of(fixture: &Json) -> MarkingState {
    let Some(Json::Obj(entries)) = fixture.get("marking") else { panic!("fixture without a marking object") };
    entries
        .iter()
        .fold(MarkingStateBuilder::new(), |m, (place, n)| match n {
            Json::Num(n) => m.tokens(place.clone(), *n as usize),
            other => panic!("expected a token count for '{place}', got {other:?}"),
        })
        .build()
}

fn property_of(p: &Json) -> SmtProperty {
    match p.str("type") {
        "deadlock-free" => SmtProperty::DeadlockFree,
        "place-bound" => SmtProperty::place_bound(p.str("place"), p.usize("bound")),
        "unreachable" => SmtProperty::unreachable(p.str_arr_opt("places")),
        "joined-or-dead-lettered" => SmtProperty::joined_or_dead_lettered(p.str("pending")),
        "name-aligned" => SmtProperty::name_aligned(p.str_arr_opt("places")),
        other => panic!("unmapped property '{other}'"),
    }
}

fn environment_mode_of(m: &Json) -> EnvironmentAnalysisMode {
    match m.str("type") {
        "always-available" => EnvironmentAnalysisMode::AlwaysAvailable,
        "bounded" => EnvironmentAnalysisMode::Bounded { max_tokens: m.usize("maxTokens") },
        "arrivals" => EnvironmentAnalysisMode::ArrivalsBetween {
            min_tokens: m.usize("minTokens"),
            max_tokens: m.usize("maxTokens"),
        },
        other => panic!("unmapped environment mode '{other}'"),
    }
}

/// The verifier `fixture` configures on its `net`. An option it does not name keeps its
/// default; with no rest transition the option is not set.
pub fn verifier<'a>(fixture: &Json, net: &'a PetriNet) -> SmtVerifier<'a> {
    let Json::Obj(fields) = fixture else { panic!("a fixture is not an object") };
    for (field, _) in fields {
        assert!(FIELDS.contains(&field.as_str()), "{}: this runner does not know '{field}'", fixture.str("id"));
    }
    let given = |key: &str| fixture.get(key).is_some();
    let mut v = SmtVerifier::for_net(net)
        .initial_marking(marking_of(fixture))
        .property(property_of(fixture.get("property").expect("fixture without property")))
        .timeout(20_000);
    let rest = fixture.str_arr_opt("restTransitions");
    if !rest.is_empty() {
        v = v.rest_transitions(rest);
    }
    if given("environmentPlaces") {
        v = v
            .environment_places(fixture.str_arr_opt("environmentPlaces"))
            .environment_mode(environment_mode_of(fixture.get("environmentMode").expect("no environmentMode")));
    }
    v = v
        .mint_transitions(fixture.str_arr_opt("mintTransitions"))
        .sink_places(fixture.str_arr_opt("sinkPlaces"))
        .budget_places(fixture.str_arr_opt("budgetPlaces"))
        .carrier_places(fixture.str_arr_opt("carrierPlaces"));
    if given("linearBound") {
        v = v.linear_bound(fixture.bool_opt("linearBound"));
    }
    if given("enumerationMaxClasses") {
        v = v.enumeration_max_classes(fixture.usize("enumerationMaxClasses"));
    }
    if given("stateEquationPhase") {
        v = v.state_equation_phase(fixture.bool_opt("stateEquationPhase"));
    }
    if given("stateEquation") {
        v = v.state_equation(fixture.bool_opt("stateEquation"));
    }
    if given("firingBound") {
        v = v.firing_bound(fixture.bool_opt("firingBound"));
    }
    if given("witnessDepth") {
        v = v.witness_depth(fixture.usize("witnessDepth"));
    }
    if given("partialOrderReduction") {
        v = v.partial_order_reduction(fixture.bool_opt("partialOrderReduction"));
    }
    if given("assumeNoReaping") {
        v = v.assume_no_reaping(fixture.bool_opt("assumeNoReaping"));
    }
    if given("assumeAtomicFiring") {
        v = v.assume_atomic_firing(fixture.bool_opt("assumeAtomicFiring"));
    }
    if given("nuMaxClasses") {
        v = v.nu_max_classes(fixture.usize("nuMaxClasses"));
    }
    if given("timedCounterexampleCheck") {
        v = v.timed_counterexample_check(fixture.bool_opt("timedCounterexampleCheck"));
    }
    match fixture.str_opt("fragmentMode") {
        None => {}
        Some("base") => v = v.fragment_mode(FragmentMode::Base),
        Some("extended") => v = v.fragment_mode(FragmentMode::Extended),
        Some(other) => panic!("unmapped fragment mode '{other}'"),
    }
    match fixture.str_opt("prioritySemantics") {
        None => {}
        Some("none") => v = v.priority_semantics(PrioritySemantics::None),
        Some("conflict") => v = v.priority_semantics(PrioritySemantics::Conflict),
        Some(other) => panic!("unmapped priority semantics '{other}'"),
    }
    v
}
