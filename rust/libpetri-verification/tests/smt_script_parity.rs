//! Cross-language SMT script parity ([VER-013] AC1).
//!
//! For every fixture in `spec/verification-fixtures/fixtures.json` the scripts the
//! verifier would send to z3 ([`SmtVerifier::encode_scripts`]) must equal the
//! committed goldens under `spec/verification-fixtures/scripts/<id>/`, byte for
//! byte: `horn.smt2`, `certificate.smt2` (flat encoding), `bound.smt2` (the
//! [VER-015] query, for a reachability-safety property on the flat path),
//! `state-equation.smt2` (the first query of the [VER-018] phase, wherever that
//! phase runs — [VER-018] AC7) and `witness.smt2` (the bounded witness query of
//! [VER-025], wherever that phase runs). The goldens are written by THIS test with `LIBPETRI_SMT_SCRIPT_UPDATE=1`
//! (`scripts/smt-script-parity.py --update`) and diffed by the Java, TypeScript
//! and Python script-parity tests too, so the four implementations emit the same
//! text. A diff is a parity finding in whichever emitter drifted, never a reason
//! to edit a golden by hand.
//!
//! With a z3 on the machine the test also ties the API to the pipeline: what
//! `verify()` actually sends (captured through `LIBPETRI_SMT_DUMP`) is what
//! `encode_scripts()` reports. Each fixture is verified twice for that: with the
//! defaults, where the phases of [VER-018]/[VER-019] run and send the state-equation
//! query, and the witness phase of [VER-025] its own where they step aside; and with all
//! three off, where the fixpoint path sends the HORN query they would otherwise decide
//! before. The environment is process-global, so this file
//! holds exactly ONE `#[test]`.
//!
//! The same test writes and checks the `expected` objects of the shared colour-slot LP
//! cases of [NU-053] (`spec/verification-fixtures/slot-bound-lp.json`): status, presolved
//! sizes, pivots, work, optimum, `k` and the weighting of the exact simplex, which every
//! implementation must reproduce.

#![cfg(feature = "z3")]

#[path = "common/json.rs"]
mod json;
#[path = "common/nets.rs"]
mod nets;
#[path = "common/relay_fixtures.rs"]
mod relay_fixtures;
#[path = "common/relay_nets.rs"]
mod relay_nets;
#[path = "common/rest_fixtures.rs"]
mod rest_fixtures;
#[path = "common/slot_lp_cases.rs"]
mod slot_lp_cases;
use json::{Json, parse_json};

use std::fs;
use std::path::{Path, PathBuf};

use libpetri_verification::environment::EnvironmentAnalysisMode;
use libpetri_verification::marking_state::MarkingStateBuilder;
use libpetri_verification::name_fragment::FragmentMode;
use libpetri_verification::property::SmtProperty;
use libpetri_verification::smt_verifier::{EncodedScripts, SmtVerifier, z3_available};

fn property_of(prop: &Json) -> SmtProperty {
    match prop.str("type") {
        "deadlock-free" => SmtProperty::DeadlockFree,
        "terminates-at-sink" => SmtProperty::TerminatesAtSink,
        "mutual-exclusion" => SmtProperty::mutual_exclusion(
            prop.arr("places")
                .iter()
                .map(|p| match p {
                    Json::Str(s) => s.clone(),
                    other => panic!("expected place name string, got {other:?}"),
                })
                .collect(),
        ),
        "place-bound" => SmtProperty::place_bound(prop.str("place"), prop.usize("bound")),
        "unreachable" => SmtProperty::unreachable(vec![prop.str("place").to_string()]),
        other => panic!("unknown fixture property type '{other}'"),
    }
}

/// The verifier a fixture configures, with both validation layers on (the
/// defaults; the certificate script depends on nothing else).
fn verifier_for<'a>(fixture: &Json, built: &'a nets::FixtureNet) -> SmtVerifier<'a> {
    // The [VER-026] fixtures have their own schema and reader; the opt-out below holds for
    // them too.
    if fixture.get("restTransitions").is_some() {
        return rest_fixtures::verifier(fixture, &built.net).enumeration_max_classes(0);
    }
    let property = property_of(fixture.get("property").expect("fixture without property"));
    let mut verifier = SmtVerifier::for_net(&built.net)
        // Explicit [VER-017] opt-out: these fixtures pin the scripts verify()
        // SENDS, and the enumeration route would decide several of them before a
        // solver ran, leaving nothing dumped to compare.
        .enumeration_max_classes(0)
        .initial_marking(built.initial.clone())
        .property(property)
        .certificate_check(true)
        .counterexample_replay(true)
        .timeout(30_000);
    if !built.env_places.is_empty() {
        verifier = verifier
            .environment_places(built.env_places.iter().cloned())
            .environment_mode(built.env_mode.clone());
    }
    let sinks = fixture.str_arr_opt("sinkPlaces");
    if !sinks.is_empty() {
        verifier = verifier.sink_places(sinks.iter().cloned());
    }
    let budgets = fixture.str_arr_opt("budgetPlaces");
    if !budgets.is_empty() {
        verifier = verifier.budget_places(budgets.iter().cloned());
    }
    // Optional shared-schema field: declared mint transitions ([NU-010]).
    let mints = fixture.str_arr_opt("mintTransitions");
    if !mints.is_empty() {
        verifier = verifier.mint_transitions(mints.iter().cloned());
    }
    // Optional shared-schema field: [VER-007]'s semiflow union.
    verifier = verifier.semiflow_invariants(fixture.bool_opt("semiflowInvariants"));
    // Optional shared-schema field: [VER-014]'s conditional sinks, declared in the
    // object's order (the report renders declarations in that order).
    for (marker, places) in fixture.str_arr_obj_opt("sinkPlacesWhen") {
        verifier = verifier.sink_places_when(marker, places);
    }
    // Optional shared-schema field: [VER-016]'s firing-counter state equation.
    verifier = verifier.state_equation(fixture.bool_opt("stateEquation"));
    // Optional shared-schema field: [TIME-013]'s strict reading of quiescence.
    verifier = verifier.assume_no_reaping(fixture.bool_opt("assumeNoReaping"));
    // Optional fields of the [NU-054] relay fixtures: [NU-051]'s carrier places and
    // fragment mode. Absent everywhere else, where the defaults stand.
    let carriers = fixture.str_arr_opt("carrierPlaces");
    if !carriers.is_empty() {
        verifier = verifier.carrier_places(carriers.iter().cloned());
    }
    match fixture.str_opt("fragmentMode") {
        None | Some("base") => {}
        Some("extended") => verifier = verifier.fragment_mode(FragmentMode::Extended),
        Some(other) => panic!("unknown fixture fragmentMode '{other}'"),
    }
    verifier
}

/// Every fixture of the parity set with its built net: the shared
/// `fixtures.json`, then the [NU-054] relay fixtures, whose nets are given inline
/// as rows (`spec/verification-fixtures/nu-relay-fixtures.json`), then the
/// [VER-026] fixtures marked `scripts`.
fn parity_cases(shared: &[Json]) -> Vec<(Json, nets::FixtureNet)> {
    let mut cases: Vec<(Json, nets::FixtureNet)> = shared
        .iter()
        .map(|fixture| {
            let built = nets::declare_terminals(
                nets::build(fixture.str("net")),
                &fixture.str_arr_opt("terminals"),
            );
            (fixture.clone(), built)
        })
        .collect();
    for fixture in relay_fixtures::relay_fixtures() {
        let mut initial = MarkingStateBuilder::new();
        for (place, count) in relay_fixtures::fixture_marking(&fixture) {
            initial = initial.tokens(place, count);
        }
        let built = nets::FixtureNet {
            net: relay_fixtures::fixture_net(&fixture),
            initial: initial.build(),
            env_places: Vec::new(),
            env_mode: EnvironmentAnalysisMode::Ignore,
        };
        cases.push((fixture, built));
    }
    for fixture in rest_fixtures::rest_fixtures().into_iter().filter(|f| f.bool_opt("scripts")) {
        let built = nets::FixtureNet {
            net: rest_fixtures::net_of(&fixture),
            initial: rest_fixtures::marking_of(&fixture),
            env_places: Vec::new(),
            env_mode: EnvironmentAnalysisMode::Ignore,
        };
        cases.push((fixture, built));
    }
    cases
}

/// The first line on which two texts differ, for the finding.
fn first_difference(expected: &str, actual: &str) -> String {
    for (i, (e, a)) in expected.lines().zip(actual.lines()).enumerate() {
        if e != a {
            return format!("line {}:\n  golden: {e}\n  actual: {a}", i + 1);
        }
    }
    format!(
        "one text is a prefix of the other (golden {} lines, actual {} lines)",
        expected.lines().count(),
        actual.lines().count()
    )
}

fn compare(findings: &mut Vec<String>, id: &str, file: &Path, actual: Option<&str>) {
    let golden = fs::read_to_string(file).ok();
    match (golden, actual) {
        (Some(g), Some(a)) if g == a => {}
        (Some(g), Some(a)) => findings.push(format!(
            "SCRIPT PARITY FINDING [{id}]: {} differs from the golden at {}",
            file.display(),
            first_difference(&g, a)
        )),
        (None, Some(_)) => findings.push(format!(
            "SCRIPT PARITY FINDING [{id}]: no golden at {} (run scripts/smt-script-parity.py --update)",
            file.display()
        )),
        (Some(_), None) => findings.push(format!(
            "SCRIPT PARITY FINDING [{id}]: {} exists but this encoding emits no such script",
            file.display()
        )),
        (None, None) => {}
    }
}

#[test]
fn smt_scripts_match_the_committed_goldens() {
    let root = PathBuf::from(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../spec/verification-fixtures"
    ));
    let raw = fs::read_to_string(root.join("fixtures.json")).expect("read fixtures.json");
    let doc = parse_json(&raw);
    let fixtures = doc.arr("fixtures");
    assert!(!fixtures.is_empty(), "fixtures.json lists no fixtures");
    let update = std::env::var_os("LIBPETRI_SMT_SCRIPT_UPDATE").is_some();

    let cases = parity_cases(fixtures);
    let mut findings: Vec<String> = Vec::new();
    let mut encoded: Vec<(String, EncodedScripts)> = Vec::new();
    for (fixture, built) in &cases {
        let id = fixture.str("id");
        let scripts = verifier_for(fixture, built).encode_scripts();
        let dir = root.join("scripts").join(id);
        let horn = dir.join("horn.smt2");
        let certificate = dir.join("certificate.smt2");
        let bound = dir.join("bound.smt2");
        let state_equation = dir.join("state-equation.smt2");
        let witness = dir.join("witness.smt2");
        if update {
            fs::create_dir_all(&dir).expect("create golden dir");
            fs::write(&horn, &scripts.horn).expect("write horn golden");
            match &scripts.certificate {
                Some(text) => fs::write(&certificate, text).expect("write certificate golden"),
                None => {
                    let _ = fs::remove_file(&certificate);
                }
            }
            match &scripts.bound {
                Some(text) => fs::write(&bound, text).expect("write bound golden"),
                None => {
                    let _ = fs::remove_file(&bound);
                }
            }
            match &scripts.state_equation {
                Some(text) => {
                    fs::write(&state_equation, text).expect("write state-equation golden")
                }
                None => {
                    let _ = fs::remove_file(&state_equation);
                }
            }
            match &scripts.witness {
                Some(text) => fs::write(&witness, text).expect("write witness golden"),
                None => {
                    let _ = fs::remove_file(&witness);
                }
            }
            eprintln!("[script-parity] wrote {}", dir.display());
        } else {
            compare(&mut findings, id, &horn, Some(&scripts.horn));
            compare(&mut findings, id, &certificate, scripts.certificate.as_deref());
            compare(&mut findings, id, &bound, scripts.bound.as_deref());
            compare(&mut findings, id, &state_equation, scripts.state_equation.as_deref());
            compare(&mut findings, id, &witness, scripts.witness.as_deref());
        }
        encoded.push((id.to_string(), scripts));
    }

    // [NU-053] the colour-slot LP parity cases: hand-written inputs, Rust-written
    // expectations. Rewritten under update with every input kept as it was.
    let lp_path = root.join("slot-bound-lp.json");
    let mut lp_doc = parse_json(&fs::read_to_string(&lp_path).expect("read slot-bound-lp.json"));
    let Json::Obj(top) = &mut lp_doc else { panic!("slot-bound-lp.json is not an object") };
    let Some((_, Json::Arr(lp_cases))) = top.iter_mut().find(|(k, _)| k == "cases") else {
        panic!("slot-bound-lp.json lists no cases")
    };
    assert!(!lp_cases.is_empty(), "slot-bound-lp.json lists no cases");
    for case in lp_cases.iter_mut() {
        let built = slot_lp_cases::build(case);
        let expected = slot_lp_cases::expected(&built);
        let Json::Obj(fields) = case else { panic!("an LP case is not an object") };
        match fields.iter_mut().find(|(k, _)| k == "expected") {
            Some((_, old)) if *old == expected => {}
            Some((_, old)) if update => *old = expected,
            None if update => fields.push(("expected".into(), expected)),
            found => findings.push(format!(
                "SLOT-BOUND LP PARITY FINDING [{}]: expected {} but the simplex gives {}",
                built.id,
                found.map_or("nothing".to_string(), |(_, old)| slot_lp_cases::pretty(old, 0)),
                slot_lp_cases::pretty(&expected, 0)
            )),
        }
    }
    if update {
        fs::write(&lp_path, slot_lp_cases::pretty(&lp_doc, 0) + "\n").expect("write slot-bound-lp.json");
        eprintln!("[script-parity] wrote {}", lp_path.display());
    }

    // API ↔ pipeline: the scripts verify() sends are the ones encode_scripts()
    // reports. Route B fixtures never reach the solver; a structural early proof
    // leaves no HORN dump (a [VER-015] proof still leaves the bound dump), a phase
    // that decides leaves none either, and whatever was not sent is skipped. The
    // first dump of a phase is compared: the state-equation phase's later queries
    // carry refinements, and only its first is exposed.
    if z3_available() {
        let scratch = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../target/smt-parity")
            .join(format!("{}", std::process::id()));
        // Which scripts were compared at all: a cross-check that skipped every fixture
        // would pass while checking nothing.
        let mut compared: Vec<&str> = Vec::new();
        for (fixture, built) in &cases {
            if fixture.str_opt("route") == Some("B") {
                continue;
            }
            let id = fixture.str("id");
            let reported = &encoded.iter().find(|(f, _)| f == id).expect("encoded").1;
            // With the defaults the phases of [VER-018]/[VER-019] run before the fixpoint
            // query and, on most fixtures, decide, and the witness phase of [VER-025]
            // asks its query where they step aside; with all three off, the HORN query
            // is sent. encode_scripts() reports the same HORN script either way, since
            // no toggle changes the encoding.
            let runs: [(&str, bool, Vec<(&str, &str, Option<&str>)>); 2] = [
                (
                    "phases",
                    true,
                    vec![
                        ("-bound", "bound", reported.bound.as_deref()),
                        ("-state-equation", "state-equation", reported.state_equation.as_deref()),
                        ("-witness", "witness", reported.witness.as_deref()),
                        ("-horn", "HORN", Some(reported.horn.as_str())),
                    ],
                ),
                (
                    "fixpoint",
                    false,
                    vec![
                        ("-bound", "bound", reported.bound.as_deref()),
                        ("-horn", "HORN", Some(reported.horn.as_str())),
                    ],
                ),
            ];
            for (run, phases, checks) in runs {
                let dump = scratch.join(id).join(run);
                // SAFETY: this binary runs one test; no other thread reads the environment.
                unsafe { std::env::set_var("LIBPETRI_SMT_DUMP", &dump) };
                let mut verifier = verifier_for(fixture, built);
                // A [VER-026] fixture says itself which phases run.
                if !phases || fixture.get("restTransitions").is_none() {
                    verifier = verifier
                        .state_equation_phase(phases)
                        .firing_bound(phases)
                        .witness_depth(if phases { 8 } else { 0 });
                }
                let _ = verifier.verify();
                // SAFETY: as above.
                unsafe { std::env::remove_var("LIBPETRI_SMT_DUMP") };
                let sent = |phase: &str| {
                    fs::read_dir(&dump)
                        .ok()
                        .into_iter()
                        .flatten()
                        .filter_map(|e| e.ok())
                        .map(|e| e.path())
                        .filter(|p| {
                            let name = p.file_name().unwrap_or_default().to_string_lossy().into_owned();
                            name.contains(phase) && name.ends_with(".smt2")
                        })
                        .min()
                };
                for (phase, label, expected) in checks {
                    let Some(path) = sent(phase) else {
                        continue;
                    };
                    let actual = fs::read_to_string(&path).expect("read dumped script");
                    if !compared.contains(&label) {
                        compared.push(label);
                    }
                    match expected {
                        Some(text) if actual == text => {}
                        Some(text) => findings.push(format!(
                            "SCRIPT PARITY FINDING [{id}]: the {label} script verify() sent ({}) differs \
                             from encode_scripts() at {}",
                            path.display(),
                            first_difference(text, &actual)
                        )),
                        None => findings.push(format!(
                            "SCRIPT PARITY FINDING [{id}]: verify() sent a {label} script ({}) that \
                             encode_scripts() does not report",
                            path.display()
                        )),
                    }
                }
            }
        }
        let _ = fs::remove_dir_all(&scratch);
        for label in ["bound", "state-equation", "witness", "HORN"] {
            assert!(
                compared.contains(&label),
                "the verify() dump cross-check compared no {label} script on any fixture"
            );
        }
    } else {
        eprintln!("skipping the verify() dump cross-check: no usable z3");
    }

    assert!(
        findings.is_empty(),
        "\n{} script parity finding(s):\n\n{}",
        findings.len(),
        findings.join("\n\n")
    );
}
