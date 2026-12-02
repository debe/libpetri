"""NU-050 the name-blind fallback, through the Python binding.

A key drain refuses a name-blind ``proven`` (AC5), and Route B decides a name-blind
``violated`` on a net with match transitions (AC6). The same nets, and the same
expected verdicts, as Rust, TypeScript and Java. The logic is the Rust verifier's.
"""

import libpetri as lp
import pytest

pytestmark = [
    pytest.mark.skipif(not lp.HAS_Z3, reason="z3 feature not enabled"),
    pytest.mark.skipif(not lp.z3_available(), reason="no usable z3 executable"),
]


def _same(name):
    return name


def _t(name, ins, out, match=None, priority=None):
    b = lp.Transition(name)
    for i in ins:
        b = b.input(i)
    b = b.output(out)
    if match is not None:
        b = b.match_spec(lp.match_spec(match))
    if priority is not None:
        b = b.priority(priority)
    return b.action(lp.fork).build()


def _net(name, *transitions):
    n = lp.Net(name)
    for t in transitions:
        n = n.transition(t)
    return n.build()


def _drain_net():
    """AC5. ``F1`` mints a name onto ``A`` and ``B``, ``F2`` one onto ``A`` and
    ``ready``. ``J`` joins ``A`` and ``B`` by name and drains ``A`` (``at_least(1)``):
    at run time it takes only the matched name's tokens, so the token of ``F2`` stays
    on ``A`` and ``G`` marks ``X``. The flat net empties ``A`` and never marks ``X``."""
    go1, go2, budget, a, b, ready, done, x = (
        lp.Place(n) for n in ("go1", "go2", "budget", "A", "B", "ready", "done", "X")
    )
    return _net(
        "drain",
        _t("F1", [lp.one(go1), lp.one(budget)], lp.and_(a, b)),
        _t("F2", [lp.one(go2), lp.one(budget)], lp.and_(a, ready)),
        _t(
            "J",
            [lp.at_least(1, a), lp.one(b), lp.one(ready)],
            lp.out(done),
            [(a, _same), (b, _same)],
        ),
        _t("G", [lp.one(a), lp.one(done)], lp.out(x)),
    )


_DRAIN = dict(
    initial_marking={"go1": 1, "go2": 1, "budget": 2},
    mint_transitions=["F1", "F2"],
    fragment_mode="extended",
    carrier_places=[],
    assume_atomic_firing=True,
)

_DRAIN_REASON = (
    "ν-join 'J' drains match key 'A' (at_least): at run time it consumes one name's "
    "tokens, the name-blind encoding consumes every token, so the encoding does not "
    "over-approximate the net (NU-050)"
)


def _two_mints_transitions():
    job, job2, budget, a, b, done = (
        lp.Place(n) for n in ("job", "job2", "budget", "A", "B", "done")
    )
    return [
        _t("F1", [lp.one(job), lp.one(budget)], lp.out(a)),
        _t("F2", [lp.one(job2), lp.one(budget)], lp.out(b)),
        _t("J", [lp.one(a), lp.one(b)], lp.and_(budget, done), [(a, _same), (b, _same)]),
    ]


def _two_mints_net():
    """AC6. ``F1`` mints a name onto ``A``, ``F2`` another onto ``B``, ``J`` joins
    ``A`` and ``B`` by name: the names differ, so ``J`` never fires and ``done``
    stays empty."""
    return _net("two_mints", *_two_mints_transitions())


_TWO_MINTS = dict(
    environment_places=["job", "job2"],
    mint_transitions=["F1", "F2"],
    fragment_mode="extended",
    carrier_places=[],
)


def test_a_key_drain_refuses_a_name_blind_proven():
    net = _drain_net()
    budgeted = lp.verify(net, lp.place_bound("X", 0), budget_places=["budget"], **_DRAIN)
    assert budgeted.verdict == "unknown", budgeted.report
    # VER-003: the reason ends with every phase that ran.
    assert budgeted.reason == (
        f"{_DRAIN_REASON} [attempts: linear bound unknown; witness phase unknown at "
        "witness_depth=8; IC3/PDR query refused]"
    ), budgeted.report
    refused = budgeted.attempts[-1]
    assert (refused.transition, refused.place) == ("J", "A"), budgeted.attempts

    unbudgeted = lp.verify(net, lp.place_bound("X", 0), **_DRAIN)
    assert unbudgeted.verdict == "unknown", unbudgeted.report


@pytest.mark.parametrize("linear_bound", [True, False])
def test_every_proving_exit_refuses_a_key_drain(linear_bound):
    # `done` <= 1 holds (`ready` is marked once), and the linear bound or Spacer proves
    # it on the flat net. The guard refuses either proof by name.
    result = lp.verify(
        _drain_net(),
        lp.place_bound("done", 1),
        budget_places=["budget"],
        linear_bound=linear_bound,
        **_DRAIN,
    )
    assert result.verdict == "unknown", result.report
    # The linear bound's refusal is the only phase; Spacer's follows the witness phase.
    expected = (
        _DRAIN_REASON
        if linear_bound
        else f"{_DRAIN_REASON} [attempts: witness phase unknown at witness_depth=8; "
        "IC3/PDR query refused]"
    )
    assert result.reason == expected, result.report
    assert (
        "Result: property proven structurally (linear state-equation bound)" in result.report
    ) == linear_bound, result.report


# Depth 0 skips the witness phase, so Route B refutes the fixpoint query's counterexample.
@pytest.mark.parametrize("depth", [8, 0])
@pytest.mark.parametrize("budgeted", [False, True])
@pytest.mark.parametrize("mode", ["always_available", "bounded_1"])
def test_route_b_refutes_a_name_blind_counterexample_joining_two_names(mode, budgeted, depth):
    env_mode = lp.always_available() if mode == "always_available" else lp.bounded(1)
    extra = {"budget_places": ["budget"]} if budgeted else {}
    result = lp.verify(
        _two_mints_net(),
        lp.place_bound("done", 0),
        initial_marking={"budget": 2},
        environment_places=["job", "job2"],
        environment_mode=env_mode,
        mint_transitions=["F1", "F2"],
        fragment_mode="extended",
        carrier_places=[],
        witness_depth=depth,
        **extra,
    )
    assert result.verdict == "proven", result.report
    assert result.route == "nu-scg", result.report
    if budgeted:
        assert (
            "ν-net: the exact Route B refutes the name-blind counterexample (NU-050)."
            in result.report
        ), result.report


def test_a_name_blind_violated_firing_no_matched_transition_stands():
    # F1 marks B: a run of the net whatever the names. Route B declines the key drain.
    result = lp.verify(
        _drain_net(), lp.place_bound("B", 0), budget_places=["budget"], **_DRAIN
    )
    assert result.verdict == "violated", result.report
    assert "J" not in result.counterexample_transitions, result.report
    assert (
        "Note: the counterexample fires no matched (ν-join) transition, so name equality "
        "does not bear on it (NU-050)." in result.report
    ), result.report


def test_a_name_blind_violated_route_b_cannot_decide_is_unknown():
    # The run that marks `done` fires the join J; Route B declines the key drain.
    result = lp.verify(
        _drain_net(), lp.place_bound("done", 0), budget_places=["budget"], **_DRAIN
    )
    assert result.verdict == "unknown", result.report
    assert "'J'" in result.reason, result.reason
    assert "Route B did not decide" in result.reason, result.reason
    # VER-003: the phase whose run was handed to Route B is listed before it.
    assert result.reason.endswith(
        "(NU-050) [attempts: linear bound unknown; witness phase refused; "
        "Route B (ν name-partition graph) declined]"
    ), result.reason
    assert result.attempts[1].transition == "J", result.attempts


def test_a_name_blind_violated_without_a_replayed_run_is_unknown():
    # No replayed run: it may fire J, so the Violated does not stand.
    result = lp.verify(
        _drain_net(),
        lp.place_bound("done", 0),
        budget_places=["budget"],
        witness_depth=0,
        counterexample_replay=False,
        **_DRAIN,
    )
    assert result.verdict == "unknown", result.report
    assert result.reason.startswith(
        "the name-blind counterexample was not replayed, so it may fire the matched "
        "transition(s) 'J', "
    ), result.reason
    assert result.reason.endswith(
        "(NU-050) [attempts: linear bound unknown; IC3/PDR query refused; "
        "Route B (ν name-partition graph) declined]"
    ), result.reason


@pytest.mark.parametrize("atomic", [True, False])
@pytest.mark.parametrize("budgeted", [False, True])
def test_route_b_decides_under_the_selected_conflict_priority(atomic, budgeted):
    # H pre-empts L on C under conflict priority, so X stays empty. A budget place must
    # not make Route B read priority-blind and confirm the run L.
    c, q, x, y = (lp.Place(n) for n in ("C", "Q", "X", "Y"))
    net = _net(
        "two_mints_conflict",
        *_two_mints_transitions(),
        _t("H", [lp.one(c), lp.one(q)], lp.out(y), priority=10),
        _t("L", [lp.one(c)], lp.out(x)),
    )
    extra = {"budget_places": ["budget"]} if budgeted else {}
    result = lp.verify(
        net,
        lp.place_bound("X", 0),
        initial_marking={"budget": 2, "C": 1, "Q": 1},
        environment_mode=lp.always_available(),
        priority_semantics="conflict",
        assume_atomic_firing=atomic,
        **_TWO_MINTS,
        **extra,
    )
    assert result.verdict == "proven", result.report
    assert result.route == "nu-scg", result.report


def test_a_marked_coloured_place_is_named_as_why_route_b_did_not_decide():
    result = lp.verify(
        _two_mints_net(),
        lp.place_bound("done", 0),
        initial_marking={"budget": 2, "A": 1},
        environment_mode=lp.always_available(),
        budget_places=["budget"],
        **_TWO_MINTS,
    )
    assert result.verdict == "unknown", result.report
    assert result.reason.endswith(
        "Route B did not decide: coloured place 'A' holds a token in the initial marking, "
        "which Route B does not model (NU-050) [attempts: linear bound unknown; witness "
        "phase refused; Route B (ν name-partition graph) declined]"
    ), result.reason
