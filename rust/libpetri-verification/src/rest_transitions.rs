//! Rest transitions ([VER-026]): transitions of the verified net that model a step of the
//! host, which the host takes only once the net is at rest. A listed transition fires only
//! at a marking whose arcs enable no transition that *blocks*.
//!
//! The guard reads the tokens a marking holds. It is not the quiescence predicate, which
//! also counts a token that could still be injected ([VER-006]) and leaves out a reapable
//! transition ([TIME-013]): reading that one here would hold back a step the host takes.

use std::collections::{BTreeSet, HashSet};

use libpetri_core::petri_net::PetriNet;
use libpetri_core::timing::Timing;
use libpetri_core::transition::Transition;

use crate::branch_outcomes;
use crate::net_flattener::{FlatNet, FlatTransition};

/// The listed transitions of a verification, and the arrival and decline steps that never
/// block one.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) struct RestGuard {
    pub listed: BTreeSet<String>,
    /// The injection and decline steps of the `Arrivals` closure ([VER-006]).
    pub arrival_steps: BTreeSet<String>,
}

impl RestGuard {
    pub(crate) fn lists(&self, t: &Transition) -> bool {
        self.listed.contains(t.name())
    }

    /// Whether an enabled `t` holds a listed transition back. A ν-join is the route's to
    /// judge.
    pub(crate) fn blocks(&self, t: &Transition) -> bool {
        !self.lists(t) && !self.arrival_steps.contains(t.name())
    }

    /// The listed transitions not in `fired`, in code-point order.
    pub(crate) fn never_fired(&self, fired: &HashSet<&str>) -> Vec<String> {
        self.listed.iter().filter(|n| !fired.contains(n.as_str())).cloned().collect()
    }
}

/// What a flat row does in the guard: `Listed` rows are guarded, `Blocks` rows hold them
/// back, `Join` rows hold them back only where the route reads names, `Free` rows
/// (arrivals) never do.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum RestRole {
    Listed,
    Blocks,
    Join,
    Free,
}

/// The role of a flat row, and the index of its source transition in the net.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct RestRow {
    pub role: RestRole,
    pub source: usize,
}

/// Marks every row of `flat`, the flattened `net`, with the role of its source transition.
/// The rows follow the net's transitions in order, one per outcome.
pub(crate) fn mark_rest_rows(guard: &RestGuard, net: &PetriNet, flat: &mut FlatNet) {
    let sources = net
        .transitions()
        .iter()
        .enumerate()
        .flat_map(|(i, t)| std::iter::repeat_n((i, t), branch_outcomes::outcomes(t).len()));
    for (ft, (source, t)) in flat.transitions.iter_mut().zip(sources) {
        let role = if guard.lists(t) {
            RestRole::Listed
        } else if !guard.blocks(t) {
            RestRole::Free
        } else if t.match_spec().is_some() {
            RestRole::Join
        } else {
            RestRole::Blocks
        };
        ft.rest = Some(RestRow { role, source });
    }
}

/// Whether the guard holds back the flat row `ft`.
pub(crate) fn is_listed(ft: &FlatTransition) -> bool {
    matches!(ft.rest, Some(RestRow { role: RestRole::Listed, .. }))
}

/// The rows whose enablement holds a listed row back, ascending: one per source transition,
/// since the rows of one transition share its enabling arcs. Two transitions of one name are
/// two sources ([CORE-021]). A ν-join counts only with `reads_names`. Empty when no
/// transition is listed.
pub(crate) fn blocking_rows(flat: &FlatNet, reads_names: bool) -> Vec<usize> {
    let mut seen = HashSet::new();
    (0..flat.transitions.len())
        .filter(|&t| match flat.transitions[t].rest {
            Some(RestRow { role: RestRole::Blocks, source }) => seen.insert(source),
            Some(RestRow { role: RestRole::Join, source }) => reads_names && seen.insert(source),
            _ => false,
        })
        .collect()
}

fn quoted<'a>(names: impl IntoIterator<Item = &'a String>) -> String {
    names.into_iter().map(|n| format!("'{n}'")).collect::<Vec<_>>().join(", ")
}

/// Why `listed` does not name transitions of `net`, or `None`; the unknown names in
/// code-point order.
pub(crate) fn unknown_rest_reason(net: &PetriNet, listed: &BTreeSet<String>) -> Option<String> {
    let unknown: Vec<&String> = listed
        .iter()
        .filter(|n| !net.transitions().iter().any(|t| t.name() == n.as_str()))
        .collect();
    if unknown.is_empty() {
        return None;
    }
    Some(format!(
        "rest transition{} {} not in the net (VER-026)",
        if unknown.len() == 1 { "" } else { "s" },
        quoted(unknown)
    ))
}

/// Why the listed transitions cannot be verified against an open-net contract ([VER-022]).
pub(crate) const REST_IN_OPEN_NET: &str =
    "rest transitions cannot be listed for a verification against an open-net contract (VER-022, VER-026)";

/// Why a route declines or refuses, and the transition its reason names.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct RestRefusal {
    pub reason: String,
    pub transition: String,
}

/// The transitions of `net` in code-point order of their names.
fn by_name(net: &PetriNet) -> Vec<&Transition> {
    let mut transitions: Vec<&Transition> = net.transitions().iter().collect();
    transitions.sort_by(|a, b| a.name().cmp(b.name()));
    transitions
}

fn timing_kind(timing: &Timing) -> &'static str {
    match timing {
        Timing::Immediate => "immediate",
        Timing::Deadline { .. } => "deadline",
        Timing::Delayed { .. } => "delayed",
        Timing::Window { .. } => "window",
        Timing::Exact { .. } => "exact",
    }
}

/// Why no route may answer with `listed` on `net`, naming the transition, or `None`.
/// Transitions are checked in code-point order, the listed ones first. A `deadline` or
/// `window` transition is refused whatever `assume_no_reaping` says: the host reads the
/// executor's stop as rest.
pub(crate) fn rest_refusal(net: &PetriNet, listed: &BTreeSet<String>) -> Option<RestRefusal> {
    if listed.is_empty() {
        return None;
    }
    let refused = |t: &Transition, reason: String| {
        Some(RestRefusal { reason, transition: t.name().to_string() })
    };
    let (host, others): (Vec<&Transition>, Vec<&Transition>) =
        by_name(net).into_iter().partition(|t| listed.contains(t.name()));
    for t in host {
        if t.match_spec().is_some() {
            return refused(t, format!(
                "rest transition '{}' is a ν-join; a step of the host matches no names (VER-026)",
                t.name()
            ));
        }
        if !matches!(t.timing(), Timing::Immediate) {
            return refused(t, format!(
                "rest transition '{}' has {} timing; a step of the host must be immediate (VER-026)",
                t.name(),
                timing_kind(t.timing())
            ));
        }
    }
    let t = others
        .into_iter()
        .find(|t| matches!(t.timing(), Timing::Deadline { .. } | Timing::Window { .. }))?;
    refused(t, format!(
        "transition '{}' has {} timing and rest transitions are listed: a late executor can reap it and \
         stop at a marking that still enables it, which a host would read as rest (VER-026, TIME-013)",
        t.name(),
        timing_kind(t.timing())
    ))
}

/// The report line naming the listed transitions and the premise the verdict rests on.
pub(crate) fn rest_note(listed: &BTreeSet<String>) -> String {
    format!(
        "Rest transitions (VER-026): {}. Each is a step of the host that fires only at rest, so the \
         verdict speaks for a host that takes it only at a marking where the arcs enable no unlisted \
         transition, no action is in flight and no token accepted from outside before it is still \
         waiting to enter. The verifier cannot check the host, and only a route that closes its state \
         graph reports a listed transition that never fires.",
        listed.iter().map(String::as_str).collect::<Vec<_>>().join(", ")
    )
}

/// The report line on listed transitions a closed graph never fires.
pub(crate) fn rest_never_fired_note(names: &[String]) -> String {
    format!(
        "  NOTE: the closed graph never fires the rest transition{} {}, so the verdict covers no turn \
         that begins with it (VER-026).",
        if names.len() == 1 { "" } else { "s" },
        quoted(names)
    )
}

/// Why the ν routes decline a net on which a listed transition writes a place of
/// `coloured`, or `None`: a host may write one name twice, so the write is no fresh name
/// ([NU-010]). The first such transition and its first such place, in code-point order.
pub(crate) fn rest_coloured_write(
    net: &PetriNet,
    listed: &BTreeSet<String>,
    coloured: &BTreeSet<String>,
) -> Option<RestRefusal> {
    if listed.is_empty() {
        return None;
    }
    by_name(net).into_iter().filter(|t| listed.contains(t.name())).find_map(|t| {
        let written: BTreeSet<String> =
            branch_outcomes::outcomes(t).into_iter().flat_map(|o| o.deposits).map(|(p, _)| p).collect();
        let place = written.intersection(coloured).next()?;
        Some(RestRefusal {
            reason: format!(
                "rest transition '{}' writes the coloured place '{place}', and two inputs of a host may \
                 carry one name, so the write is not read as a fresh one (VER-026)",
                t.name()
            ),
            transition: t.name().to_string(),
        })
    })
}

/// Why Route B declines rest transitions beside environment places that inject, or `None`:
/// an unlisted transition has an input or read arc on one, and the graph does not count its
/// tokens ([VER-006] AC8), so it cannot tell whether the transition blocks. An inhibitor arc
/// on one never gets here: [VER-006] refuses it for any transition. The first place, then
/// the first transition, in code-point order.
pub(crate) fn rest_environment_test(
    net: &PetriNet,
    listed: &BTreeSet<String>,
    environment_places: &BTreeSet<String>,
) -> Option<String> {
    if listed.is_empty() {
        return None;
    }
    let unlisted: Vec<&Transition> =
        by_name(net).into_iter().filter(|t| !listed.contains(t.name())).collect();
    environment_places.iter().find_map(|p| {
        let t = unlisted.iter().find(|t| {
            t.input_specs().iter().any(|s| s.place_name() == p)
                || t.reads().iter().any(|a| a.place.name() == p)
        })?;
        Some(format!(
            "environment place '{p}' is tested by the unlisted transition '{}' while rest transitions are \
             listed; the name-partition state-class graph (NU-050, Route B) does not count its tokens, so \
             it cannot tell whether the transition blocks one (VER-006, VER-026)",
            t.name()
        ))
    })
}

#[cfg(all(test, feature = "z3"))]
mod tests {
    use super::*;
    use crate::abstract_replay::{ReplayOutcome, replay};
    use crate::bounded_run::{encode_bounded_run, replay_run};
    use crate::in_flight::conflict_demand;
    use crate::marking_state::MarkingStateBuilder;
    use crate::net_flattener::flatten;
    use crate::parikh_search::{WitnessOutcome, search_within_counts};
    use crate::property::SmtProperty;
    use crate::state_space_cache::StateSpaceKey;
    use libpetri_core::action::fork;
    use libpetri_core::input::one;
    use libpetri_core::match_spec::MatchSpec;
    use libpetri_core::name::NameId;
    use libpetri_core::output::{and_places, out_place, xor_places};
    use libpetri_core::place::Place;
    use libpetri_core::transition::TransitionBuilder;

    fn p(name: &str) -> Place<String> {
        Place::new(name)
    }

    fn guard(listed: &[&str], arrival_steps: &[&str]) -> RestGuard {
        let set = |names: &[&str]| names.iter().map(|n| n.to_string()).collect();
        RestGuard { listed: set(listed), arrival_steps: set(arrival_steps) }
    }

    fn net(transitions: impl IntoIterator<Item = TransitionBuilder>) -> PetriNet {
        PetriNet::builder("rest").transitions(transitions.into_iter().map(|b| b.action(fork()).build())).build()
    }

    fn marked_flat(net: &PetriNet, guard: &RestGuard) -> FlatNet {
        let mut flat = flatten(net);
        mark_rest_rows(guard, net, &mut flat);
        flat
    }

    /// `c` outlives the answer of `a`, `next` opens the next turn, and `turns` counts them: a
    /// second turn needs `c` before `next`.
    fn counted() -> FlatNet {
        let net = net([
            Transition::builder("a")
                .input(one(&p("in")))
                .output(and_places(&[&p("y").as_ref(), &p("ans").as_ref(), &p("turns").as_ref()])),
            Transition::builder("c").input(one(&p("y"))),
            Transition::builder("next").input(one(&p("ans"))).output(out_place(&p("in"))),
        ]);
        marked_flat(&net, &guard(&["next"], &[]))
    }

    fn at(flat: &FlatNet, tokens: &[&str]) -> Vec<i64> {
        flat.places.iter().map(|p| i64::from(tokens.contains(&p.as_str()))).collect()
    }

    fn rows(flat: &FlatNet, names: &[&str]) -> Vec<usize> {
        let row = |n: &&str| flat.transitions.iter().position(|t| t.name == *n).expect("a row of that name");
        names.iter().map(row).collect()
    }

    /// One row per blocking transition, whatever its outcomes and its name; a join only where
    /// the route reads names; an arrival step never.
    #[test]
    fn blocking_rows_are_read_from_the_source_transition() {
        let key = |s: &String| NameId::new(s.clone());
        let net = net([
            Transition::builder("w").input(one(&p("p"))).output(xor_places(&[&p("x"), &p("z")])),
            Transition::builder("w").input(one(&p("q"))),
            Transition::builder("join")
                .input(one(&p("a")))
                .input(one(&p("b")))
                .match_spec(MatchSpec::builder().key(&p("a"), key).key(&p("b"), key).build()),
            Transition::builder("arrive").input(one(&p("due"))),
            Transition::builder("next").input(one(&p("r"))),
        ]);
        let flat = marked_flat(&net, &guard(&["next"], &["arrive"]));
        assert_eq!(flat.transitions.len(), 6);
        assert_eq!(blocking_rows(&flat, false), [0, 2]);
        assert_eq!(blocking_rows(&flat, true), [0, 2, 3]);
        assert_eq!(rows(&flat, &["next"]), [5]);
        assert!(is_listed(&flat.transitions[5]) && !flat.transitions[..5].iter().any(is_listed));
        assert!(blocking_rows(&flatten(&net), true).is_empty());
    }

    /// A row whose flat name is another transition's own is read by its source: `t` branches
    /// into `t_b0` and `t_b1`, and a listed `t_b1` stands beside it.
    #[test]
    fn a_role_is_not_read_from_the_flat_name() {
        let net = net([
            Transition::builder("t").input(one(&p("p"))).output(xor_places(&[&p("x"), &p("z")])),
            Transition::builder("t_b1").input(one(&p("r"))),
        ]);
        let flat = marked_flat(&net, &guard(&["t_b1"], &[]));
        let names: Vec<&str> = flat.transitions.iter().map(|t| t.name.as_str()).collect();
        assert_eq!(names, ["t_b0", "t_b1", "t_b1"]);
        assert_eq!(flat.transitions.iter().map(is_listed).collect::<Vec<_>>(), [false, false, true]);
        assert_eq!(blocking_rows(&flat, false), [0]);
    }

    /// The counterexample replay ([VER-003]) steps a listed row only at rest.
    #[test]
    fn the_replay_fires_a_listed_row_only_at_rest() {
        let flat = counted();
        let confirmed = |start: &[&str], decoded: &[&str], together: [&str; 2]| {
            let property = SmtProperty::unreachable(together.map(String::from).to_vec());
            let decoded = BTreeSet::from([at(&flat, decoded)]);
            let replayed = replay(&flat, &at(&flat, start), &decoded, &property, &[], &[], &[], &[], 1, 10_000);
            matches!(replayed, ReplayOutcome::Confirmed(_))
        };
        assert!(confirmed(&["ans", "turns"], &["in", "turns"], ["in", "turns"]));
        // `y` is still there, so `next` waits for `c`.
        assert!(!confirmed(&["y", "ans"], &["y", "in"], ["y", "in"]));
    }

    /// The bounded query guards every listed row at every step, over the marking before it.
    #[test]
    fn a_bounded_run_guards_every_listed_row() {
        let net = net([
            Transition::builder("w").input(one(&p("p"))),
            Transition::builder("n1").input(one(&p("r"))),
            Transition::builder("n2").input(one(&p("ans"))),
        ]);
        let flat = marked_flat(&net, &guard(&["n1", "n2"], &[]));
        let dead = SmtProperty::DeadlockFree;
        let script = encode_bounded_run(&flat, &at(&flat, &["p", "r", "ans"]), &dead, &[], &[], &[], 2);
        for step in ["s0", "s1"] {
            assert!(script.contains(&format!("(assert (=> (or (= {step} 1) (= {step} 2)) (< ")), "{script}");
        }
    }

    #[test]
    fn a_run_that_fires_a_listed_row_early_is_refused() {
        let flat = counted();
        let turns = flat.place_index["turns"];
        let run = |names: &[&str]| replay_run(&flat, &at(&flat, &["in"]), &rows(&flat, names), &[], |s| s[turns] > 1);
        assert!(run(&["a", "next", "a"]).is_none());
        assert_eq!(run(&["a", "c", "next", "a"]).expect("a run at rest").steps, ["a", "c", "next", "a"]);
    }

    #[test]
    fn the_counts_are_searched_under_the_guard() {
        let flat = counted();
        let turns = flat.place_index["turns"];
        let search = |c: i64| {
            let counts: Vec<i64> = flat
                .transitions
                .iter()
                .map(|t| match t.name.as_str() {
                    "a" => 2,
                    "c" => c,
                    _ => 1,
                })
                .collect();
            search_within_counts(&flat, &at(&flat, &["in"]), &counts, &[], |s| s[turns] > 1, 10_000)
        };
        assert!(matches!(search(0), WitnessOutcome::None { .. }));
        assert!(matches!(search(1), WitnessOutcome::Found { .. }));
    }

    /// Two graphs that differ only in their arrival steps share no cache entry.
    #[test]
    fn the_cache_key_holds_the_whole_guard() {
        let net = net([Transition::builder("next").input(one(&p("p")))]);
        let m0 = MarkingStateBuilder::new().tokens("p", 1).build();
        let key = |rest: Option<RestGuard>| StateSpaceKey::new(&net, &m0, false, rest);
        assert!(key(Some(guard(&["next"], &[]))) == key(Some(guard(&["next"], &[]))));
        assert!(key(Some(guard(&["next"], &[]))) != key(Some(guard(&["next"], &["c"]))));
        assert!(key(Some(guard(&["next"], &[]))) != key(None));
    }

    /// Conflict priority ([NU-052]) asks for no split where a listed transition would prune or
    /// be pruned: it does neither.
    #[test]
    fn a_listed_transition_takes_no_part_in_the_conflict_demand() {
        let net = net([
            Transition::builder("next").input(one(&p("answer"))).priority(5),
            Transition::builder("stop").input(one(&p("answer"))),
        ]);
        let forced = |listed: &[&str]| conflict_demand(&net, &guard(listed, &[]).listed).forced;
        assert_eq!(forced(&[]), HashSet::from(["next".to_string()]));
        assert!(forced(&["next"]).is_empty());
        assert!(forced(&["stop"]).is_empty());
    }
}
