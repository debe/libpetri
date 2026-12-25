//! The shared rest-transition fixtures ([VER-026]): every language answers
//! `spec/verification-fixtures/rest-fixtures.json` alike. The scripts of the cases marked
//! `scripts` are pinned by `tests/smt_script_parity.rs`.

#![cfg(feature = "z3")]

#[path = "common/json.rs"]
mod json;
#[path = "common/rest_fixtures.rs"]
mod rest_fixtures;
use json::Json;

use std::fmt::Debug;

use libpetri_verification::result::{Verdict, VerificationResult, VerificationRoute};
use libpetri_verification::smt_verifier::z3_available;

const EXPECTED: [&str; 9] =
    ["verdict", "route", "classes", "trace", "confirmed", "timing", "reasonContains", "attemptTransition", "report"];

fn verdict_word(verdict: &Verdict) -> &'static str {
    match verdict {
        Verdict::Proven { .. } => "proven",
        Verdict::Violated => "violated",
        Verdict::Unknown { .. } => "unknown",
    }
}

fn route_word(route: VerificationRoute) -> &'static str {
    match route {
        VerificationRoute::Smt => "smt",
        VerificationRoute::Enumeration => "enumeration",
        VerificationRoute::NuScg => "nu-scg",
        VerificationRoute::Structural => "structural",
        VerificationRoute::Unavailable => "unavailable",
    }
}

/// The count of the report's state-classes line, of either graph.
fn classes(report: &str) -> Option<usize> {
    let count = &report[report.find("tate classes: ")? + "tate classes: ".len()..];
    count.split(|c: char| !c.is_ascii_digit()).next()?.parse().ok()
}

/// The report lines about rest transitions as the fixtures spell them: options in camel case
/// and no indentation, which the reports of the languages lay out in their own way.
fn rest_lines(report: &str) -> Vec<String> {
    report
        .lines()
        .filter(|l| l.contains("VER-026"))
        .map(|l| l.trim_start().replace("fresh_name", "freshName()").replace("mint_transitions", "mintTransitions"))
        .collect()
}

/// What of `expected` the result does not meet.
fn differences(expected: &Json, r: &VerificationResult) -> Vec<String> {
    fn check<T: PartialEq + Debug>(out: &mut Vec<String>, what: &str, want: T, got: T) {
        if want != got {
            out.push(format!("{what}: expected {want:?}, got {got:?}"));
        }
    }
    let Json::Obj(fields) = expected else { panic!("`expected` is not an object") };
    let mut out = Vec::new();
    for (field, _) in fields {
        assert!(EXPECTED.contains(&field.as_str()), "this runner does not know `expected.{field}`");
    }
    check(&mut out, "verdict", expected.str("verdict"), verdict_word(&r.verdict));
    check(&mut out, "route", expected.str("route"), route_word(r.route));
    if expected.get("classes").is_some() {
        check(&mut out, "classes", Some(expected.usize("classes")), classes(&r.report));
    }
    if expected.get("trace").is_some() {
        check(&mut out, "trace", expected.str_arr_opt("trace"), r.counterexample_transitions.clone());
    }
    match expected.get("confirmed") {
        None => {}
        Some(Json::Null) => check(&mut out, "confirmed", None, r.counterexample_confirmed),
        Some(Json::Bool(b)) => check(&mut out, "confirmed", Some(*b), r.counterexample_confirmed),
        Some(other) => panic!("`expected.confirmed` is {other:?}"),
    }
    if let Some(timing) = expected.str_opt("timing") {
        check(&mut out, "timing", Some(timing), r.counterexample_timing.map(|t| t.as_str()));
    }
    if let Some(part) = expected.str_opt("reasonContains") {
        match &r.verdict {
            Verdict::Unknown { reason } if reason.contains(part) => {}
            verdict => out.push(format!("reason: expected {part:?} in {verdict:?}")),
        }
    }
    // A phase that sent its runs without the guard would get back one the guarded replay rejects.
    for a in r.attempts.iter().filter(|a| format!("{a:?}").contains("did not replay under the exact semantics")) {
        out.push(format!("a bounded run was rejected: {a:?}"));
    }
    let named = r.attempts.iter().find_map(|a| a.transition.as_deref());
    check(&mut out, "attempt transition", expected.str_opt("attemptTransition"), named);
    let report: Vec<String> = expected.str_arr_opt("report").iter().map(|l| l.trim_start().to_string()).collect();
    check(&mut out, "report", report, rest_lines(&r.report));
    out
}

/// Every fixture runs before the test fails, so one finding does not mask another.
#[test]
fn every_shared_fixture_answers_as_expected() {
    if !z3_available() {
        assert!(std::env::var("CI").is_err(), "the rest fixtures cannot run on this CI runner: no `z3` binary");
        eprintln!("skipping every_shared_fixture_answers_as_expected: z3 binary not on PATH");
        return;
    }
    let fixtures = rest_fixtures::rest_fixtures();
    assert!(!fixtures.is_empty(), "rest-fixtures.json lists no fixtures");
    let mut findings = Vec::new();
    for fixture in &fixtures {
        let id = fixture.str("id");
        let net = rest_fixtures::net_of(fixture);
        let r = rest_fixtures::verifier(fixture, &net).verify();
        let found = differences(fixture.get("expected").expect("fixture without `expected`"), &r);
        if !found.is_empty() {
            findings.push(format!("[{id}]\n  {}\n--- report ---\n{}", found.join("\n  "), r.report));
        }
    }
    assert!(
        findings.is_empty(),
        "{} of {} fixtures differ:\n\n{}",
        findings.len(),
        fixtures.len(),
        findings.join("\n\n")
    );
}
