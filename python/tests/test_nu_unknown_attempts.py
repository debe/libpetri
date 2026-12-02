"""The verifier explains its ``unknown``s, through the Python binding.

NU-050 AC7 (a truncation reason names the class bound and, with a budget place
declared, the places that grow instead of advising one), AC8 and AC9 (a budgeted
reachability-safety ``unknown`` goes to Route B once), and VER-003 AC9 (every result
lists the phases that ran, in order, and ``by_name``). The same nets and expectations
as ``rust/libpetri-verification/tests/nu_unknown_attempts.rs``; the logic is the Rust
verifier's.

Some tests run with no usable ``z3``: they point ``LIBPETRI_Z3`` at a missing file for
the call (``monkeypatch`` restores it). The verifier resolves the executable per query,
so nothing is cached across tests.
"""

import libpetri as lp
import pytest

pytestmark = pytest.mark.skipif(not lp.HAS_Z3, reason="z3 feature not enabled")

needs_z3 = pytest.mark.skipif(not lp.z3_available(), reason="no usable z3 executable")

ROUTE_B = "Route B (ν name-partition graph)"
ADVICE = "Declare a budget place"
MISSING_Z3 = "/nonexistent/libpetri-z3"


@pytest.fixture
def without_z3(monkeypatch):
    monkeypatch.setenv("LIBPETRI_Z3", MISSING_Z3)


def _same(name):
    return name


def _t(name, ins, out, match=None):
    b = lp.Transition(name)
    for i in ins:
        b = b.input(i)
    b = b.output(out)
    if match is not None:
        b = b.match_spec(lp.match_spec(match))
    return b.action(lp.fork).build()


def _net(name, *transitions):
    n = lp.Net(name)
    for t in transitions:
        n = n.transition(t)
    return n.build()


def _net_t():
    """NU-050 AC7, net T: ``F`` mints a name onto ``A`` and ``B``, ``J`` joins them by
    name and returns the budget, and ``S`` adds a token to ``spill`` at every firing,
    so the graph never closes whatever bounds the names."""
    budget, a, b, tick, spill = (lp.Place(n) for n in ("budget", "A", "B", "tick", "spill"))
    return _net(
        "net_t",
        _t("F", [lp.one(budget)], lp.and_(a, b)),
        _t("J", [lp.one(a), lp.one(b)], lp.out(budget), [(a, _same), (b, _same)]),
        _t("S", [lp.one(tick)], lp.and_(tick, spill)),
    )


def _verify_t(net, prop, budgeted):
    extra = {"budget_places": ["budget"]} if budgeted else {}
    return lp.verify(
        net,
        prop,
        initial_marking={"budget": 1, "tick": 1},
        mint_transitions=["F"],
        fragment_mode="extended",
        carrier_places=[],
        nu_max_classes=50,
        timeout_ms=15_000,
        **extra,
    )


def _two_mints_net(spill):
    """NU-050 AC6: ``F1`` mints a name onto ``A``, ``F2`` another onto ``B``, ``J``
    joins them by name, so it never fires. With ``spill``, ``Spin`` drains ``job2``
    into a place without bound (the net adk-libpetri reported)."""
    job, job2, budget, a, b, done, spill_place = (
        lp.Place(n) for n in ("job", "job2", "budget", "A", "B", "done", "spill")
    )
    transitions = [
        _t("F1", [lp.one(job), lp.one(budget)], lp.out(a)),
        _t("F2", [lp.one(job2), lp.one(budget)], lp.out(b)),
        _t("J", [lp.one(a), lp.one(b)], lp.and_(budget, done), [(a, _same), (b, _same)]),
    ]
    if spill:
        transitions.append(_t("Spin", [lp.one(job2)], lp.out(spill_place)))
    return _net("two_mints", *transitions)


def _verify_two_mints(net, prop, budgeted, nu_max_classes, environment_mode=None):
    extra = {"budget_places": ["budget"]} if budgeted else {}
    return lp.verify(
        net,
        prop,
        initial_marking={"budget": 2},
        environment_places=["job", "job2"],
        environment_mode=environment_mode or lp.always_available(),
        mint_transitions=["F1", "F2"],
        fragment_mode="extended",
        carrier_places=[],
        nu_max_classes=nu_max_classes,
        timeout_ms=15_000,
        **extra,
    )


def _unknown_reason(result):
    assert result.verdict == "unknown", result.report
    return result.reason


def _listed(result):
    """``<phase> <outcome>`` per attempt."""
    return [f"{a.phase} {a.outcome}" for a in result.attempts]


def _route_b_entries(result):
    return [a for a in result.attempts if a.phase == ROUTE_B]


def _assert_attempts_rules(result):
    """VER-003 s12-s16: at least one attempt, none with an empty reason, exactly one
    ``decided`` exactly when the verdict is ``proven`` or ``violated``, on the result's
    route, and ``by_name`` read off it."""
    attempts = result.attempts
    assert attempts, result.report
    assert all(a.reason for a in attempts), attempts
    decided = [a for a in attempts if a.outcome == "decided"]
    assert len(decided) == (result.verdict != "unknown"), attempts
    if decided:
        assert decided[0].route == result.route, attempts
        assert result.by_name == decided[0].by_name
    else:
        assert not result.by_name


def test_nu050_ac7_a_truncation_with_a_budget_place_names_the_growing_places():
    # NU-050 AC7 (s24-s26).
    net = _net_t()
    budgeted = _verify_t(net, lp.name_aligned(["A", "B"]), True)
    assert budgeted.route == "nu-scg", budgeted.report
    reason = _unknown_reason(budgeted)
    assert "nu_max_classes=50" in reason, reason
    assert "'spill' (" in reason, reason
    assert ADVICE not in reason, reason
    assert reason.startswith(
        "ν name-aware state-class graph truncated at nu_max_classes=50 classes (NU-050, "
        "Route B) with a budget place declared; the most tokens in a stored class are on "
        "'spill' ("
    ), reason
    # VER-003: Route B alone ran.
    assert _listed(budgeted) == [f"{ROUTE_B} truncated"]
    entry = budgeted.attempts[0]
    assert entry.limit == ("nu_max_classes", 50)
    assert entry.place == "spill"
    assert entry.route == "nu-scg"
    assert entry.by_name
    assert not budgeted.by_name

    unbudgeted = _verify_t(net, lp.name_aligned(["A", "B"]), False)
    assert _unknown_reason(unbudgeted) == (
        "ν name-aware state-class graph truncated at nu_max_classes=50 classes (NU-050, "
        "Route B): no budget place is declared, so the live correlation pool may be "
        "unbounded, and reachability over unbounded fresh names is undecidable. Declare a "
        "budget place to bound the live pool, or raise nu_max_classes."
    )
    assert unbudgeted.attempts[0].place is None


@needs_z3
def test_nu050_a_budgeted_spill_net_names_spill_and_runs_route_b_once():
    # The net adk-libpetri reported (NU-050 s22, s24-s26; VER-003 s12): the name-blind
    # run joining two names is handed to Route B, which truncates, once.
    net = _two_mints_net(True)
    budgeted = _verify_two_mints(net, lp.place_bound("done", 0), True, 30)
    reason = _unknown_reason(budgeted)
    assert "nu_max_classes=30" in reason, reason
    assert "'spill' (" in reason, reason
    assert ADVICE not in reason, reason
    _assert_attempts_rules(budgeted)
    route_b = _route_b_entries(budgeted)
    assert len(route_b) == 1, f"Route B runs once: {budgeted.attempts}"
    assert route_b[0].outcome == "truncated"
    assert route_b[0].place == "spill"
    # The phase whose run was handed over comes first, naming the join it fires.
    handed = budgeted.attempts[_listed(budgeted).index(f"{ROUTE_B} truncated") - 1]
    assert handed.outcome == "refused", budgeted.attempts
    assert handed.transition == "J"
    assert reason.endswith(f"{ROUTE_B} truncated at nu_max_classes=30]"), reason

    for prop in (lp.place_bound("done", 0), lp.deadlock_free()):
        unbudgeted = _verify_two_mints(net, prop, False, 30)
        reason = _unknown_reason(unbudgeted)
        assert "nu_max_classes=30" in reason, reason
        assert ADVICE in reason, reason
        _assert_attempts_rules(unbudgeted)


def test_nu050_ac8_a_budgeted_unknown_goes_to_route_b(without_z3):
    # NU-050 AC8 (s27), VER-003 AC9: with no solver the pipeline answers unknown; Route
    # B, tried for it, proves the bound.
    result = _verify_two_mints(_two_mints_net(False), lp.place_bound("done", 0), True, 100_000)
    assert result.verdict == "proven", result.report
    assert result.route == "nu-scg", result.report
    assert _listed(result) == ["IC3/PDR query declined", f"{ROUTE_B} decided"]
    assert result.attempts[0].reason.startswith("z3 unavailable ("), result.attempts
    assert not result.attempts[0].by_name
    assert result.by_name
    _assert_attempts_rules(result)
    assert (
        "ν-net: the exact Route B decides the query the pipeline left Unknown (NU-050).\n"
        "=== ν-net Route B: name-aware state-class graph (NU-050) ===\n" in result.report
    ), result.report


def test_nu050_route_b_on_unknown_refuses_a_vacuous_proof_under_ignore(without_z3):
    # NU-050 s27, VER-006: under ``ignore`` the environment places never receive a
    # token, so Route B, tried for the pipeline's unknown, proves the bound only
    # vacuously. The proven is refused and the unknown stays.
    result = _verify_two_mints(
        _two_mints_net(False), lp.place_bound("done", 0), True, 100_000, lp.ignore()
    )
    reason = _unknown_reason(result)
    assert (
        "Route B did not decide: environment places present but not modeled "
        "(mode=Ignore); a proof would be vacuous"
    ) in reason, reason
    route_b = _route_b_entries(result)
    assert [a.outcome for a in route_b] == ["refused"], result.attempts
    assert not result.by_name
    _assert_attempts_rules(result)


def test_nu050_ac9_both_reasons_when_route_b_does_not_decide(without_z3):
    # NU-050 AC9 (s28), VER-003 AC9: Route B, tried for the pipeline's unknown,
    # truncates; the reason gives both, then lists both attempts.
    result = _verify_t(_net_t(), lp.place_bound("A", 1), True)
    reason = _unknown_reason(result)
    assert reason.startswith(
        f"z3 binary not found: {MISSING_Z3}; install z3 >= 4.8.0 or set LIBPETRI_Z3; "
        "Route B did not decide: ν name-aware state-class graph truncated at "
        "nu_max_classes=50 classes (NU-050, Route B) with a budget place declared; the "
        "most tokens in a stored class are on 'spill' ("
    ), reason
    assert reason.endswith(
        f"or raise nu_max_classes. (NU-050) [attempts: IC3/PDR query declined; {ROUTE_B} "
        "truncated at nu_max_classes=50]"
    ), reason
    # The report says what Route B did and ends with the reason, attempts included.
    assert (
        "ν-net: Route B, tried for the query the pipeline left Unknown, did not decide "
        "(NU-050): ν name-aware state-class graph truncated at nu_max_classes=50 classes"
    ) in result.report, result.report
    assert f"UNKNOWN: {reason}\n" in result.report, result.report
    # The pipeline's route stays.
    assert result.route == "unavailable"
    assert _listed(result) == ["IC3/PDR query declined", f"{ROUTE_B} truncated"]
    route_b = result.attempts[1]
    assert route_b.limit == ("nu_max_classes", 50)
    assert route_b.place == "spill"
    assert not result.by_name
    _assert_attempts_rules(result)


@needs_z3
def test_ver003_ac9_route_b_truncated_then_the_coloured_query_decides():
    # VER-003 AC9, first case: Route B truncates on a quiescence property, Route A's
    # coloured fixpoint query decides it name-exactly.
    result = _verify_t(_net_t(), lp.deadlock_free(), True)
    assert result.verdict == "proven", result.report
    assert _listed(result) == [f"{ROUTE_B} truncated", "IC3/PDR query decided"]
    route_b = result.attempts[0]
    assert route_b.limit == ("nu_max_classes", 50)
    assert route_b.place == "spill"
    assert result.attempts[1].by_name
    assert result.by_name
    _assert_attempts_rules(result)


@needs_z3
def test_ver003_attempts_are_listed_in_order_on_every_route():
    # VER-003 s12-s16 across the routes.
    p0, p1 = lp.Place("p0"), lp.Place("p1")
    chain = _net("chain", _t("T", [lp.one(p0)], lp.out(p1)))

    def verify(prop, **options):
        return lp.verify(chain, prop, initial_marking={"p0": 1}, timeout_ms=15_000, **options)

    # The enumeration decides after the linear bound hands over.
    violated = verify(lp.place_bound("p1", 0))
    assert violated.verdict == "violated", violated.report
    assert _listed(violated) == ["linear bound unknown", "state-space enumeration decided"]
    assert violated.attempts[1].reason == "counterexample of 1 firing(s)"
    assert violated.attempts[1].route == "enumeration"
    assert not violated.by_name
    _assert_attempts_rules(violated)

    # The linear bound proves it structurally.
    structural = verify(lp.place_bound("p1", 1))
    assert structural.verdict == "proven", structural.report
    assert _listed(structural) == ["linear bound decided"]
    assert structural.attempts[0].route == "structural"
    assert structural.attempts[0].reason == "structural"
    _assert_attempts_rules(structural)

    # No enumeration, no linear bound: the state-equation phase decides, and with the
    # flat phases off the fixpoint query does.
    flat = dict(enumeration_max_classes=0, linear_bound=False)
    state_equation = verify(lp.place_bound("p1", 1), **flat)
    assert state_equation.verdict == "proven", state_equation.report
    assert _listed(state_equation) == ["state-equation phase decided"]
    assert state_equation.attempts[0].reason == "state-equation"
    _assert_attempts_rules(state_equation)
    no_phases = dict(flat, state_equation_phase=False, firing_bound=False)
    fixpoint = verify(lp.place_bound("p1", 1), witness_depth=0, **no_phases)
    assert fixpoint.verdict == "proven", fixpoint.report
    assert _listed(fixpoint) == ["IC3/PDR query decided"]
    assert fixpoint.attempts[0].reason == "IC3/PDR"
    assert not fixpoint.by_name
    _assert_attempts_rules(fixpoint)
    # The witness phase hands over at its depth before the fixpoint query decides.
    witnessed = verify(lp.place_bound("p1", 1), **no_phases)
    assert _listed(witnessed) == ["witness phase unknown", "IC3/PDR query decided"]
    assert witnessed.attempts[0].limit == ("witness_depth", 8)
    _assert_attempts_rules(witnessed)

    # Route B decides up front on a ν-net without a budget place.
    net = _two_mints_net(False)
    route_b = _verify_two_mints(net, lp.place_bound("done", 0), False, 100_000)
    assert route_b.verdict == "proven", route_b.report
    assert _listed(route_b) == [f"{ROUTE_B} decided"]
    assert route_b.attempts[0].reason == "ν name-partition SCG (NU-050, Route B)"
    assert route_b.by_name
    _assert_attempts_rules(route_b)

    # With a budget place the name-blind run is handed to Route B, which refutes it.
    refuted = _verify_two_mints(net, lp.place_bound("done", 0), True, 100_000)
    assert refuted.verdict == "proven", refuted.report
    assert _listed(refuted)[-2:] == ["witness phase refused", f"{ROUTE_B} decided"]
    assert refuted.by_name
    _assert_attempts_rules(refuted)

    # An unknown carries no decided attempt and is not name-exact.
    unknown = _verify_t(_net_t(), lp.name_aligned(["A", "B"]), True)
    assert unknown.verdict == "unknown"
    _assert_attempts_rules(unknown)


def test_ver003_a_stopped_call_keeps_the_stop_reason():
    # VER-003 s15, VER-013: a stopped call keeps the stop reason exactly, its last
    # attempt stopped at the total budget.
    result = lp.verify(
        _two_mints_net(False),
        lp.place_bound("done", 0),
        initial_marking={"budget": 2},
        mint_transitions=["F1", "F2"],
        fragment_mode="extended",
        carrier_places=[],
        budget_places=["budget"],
        total_budget_ms=0,
    )
    assert (
        _unknown_reason(result)
        == "total verification budget of 0 ms exhausted during net preparation"
    )
    assert _listed(result) == ["net preparation stopped"]
    attempt = result.attempts[0]
    assert attempt.limit == ("total_budget_ms", 0)
    assert attempt.route == "unavailable"
    assert repr(attempt) == (
        "RouteAttempt(phase='net preparation', outcome='stopped', route='unavailable')"
    )
    _assert_attempts_rules(result)


def test_route_attempt_is_exported():
    assert lp.RouteAttempt is lp.verification.RouteAttempt
    assert "RouteAttempt" in lp.__all__
