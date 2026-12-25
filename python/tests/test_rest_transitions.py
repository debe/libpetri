"""Rest transitions (VER-026) through the Python API, and ``split_in_flight`` (VER-004).

The shared fixtures (``spec/verification-fixtures/rest-fixtures.json``; its ``$comment`` is
the schema) are answered alike by every language, and the ones marked ``scripts`` send the
solver text the Rust goldens pin. The rest is what only this binding does: names or
``Transition`` objects, the ``sut/`` prefix of a subnet, and which error a refused call raises.
"""

from __future__ import annotations

import json
import re

import libpetri as lp
import pytest

from test_verdict_parity import FIXTURES

pytestmark = pytest.mark.skipif(not lp.HAS_Z3, reason="z3 feature not enabled")

DOC = json.loads(FIXTURES.with_name("rest-fixtures.json").read_text())["fixtures"]
SCRIPTS = FIXTURES.parent / "scripts"

# Fixture options and the keywords they set.
OPTIONS = {
    "linearBound": "linear_bound",
    "enumerationMaxClasses": "enumeration_max_classes",
    "stateEquationPhase": "state_equation_phase",
    "stateEquation": "state_equation",
    "firingBound": "firing_bound",
    "witnessDepth": "witness_depth",
    "partialOrderReduction": "partial_order_reduction",
    "assumeNoReaping": "assume_no_reaping",
    "assumeAtomicFiring": "assume_atomic_firing",
    "nuMaxClasses": "nu_max_classes",
    "timedCounterexampleCheck": "timed_counterexample_check",
    "fragmentMode": "fragment_mode",
    "prioritySemantics": "priority_semantics",
    "sinkPlaces": "sink_places",
    "budgetPlaces": "budget_places",
    "carrierPlaces": "carrier_places",
    "mintTransitions": "mint_transitions",
    "environmentPlaces": "environment_places",
}
FIELDS = {"id", "transitions", "marking", "property", "restTransitions", "environmentMode", "scripts", "expected"}
EXPECTED = {
    "verdict", "route", "classes", "trace", "confirmed", "timing", "reasonContains", "attemptTransition", "report",
}
# Options `encode_smt_scripts` does not take: they shape no script.
NO_SCRIPT = {
    "enumeration_max_classes", "firing_bound", "partial_order_reduction", "nu_max_classes",
    "timed_counterexample_check", "priority_semantics",
}


def _timing(t):
    match t["type"]:
        case "delayed":
            return lp.delayed(t["afterMs"])
        case "exact":
            return lp.exact(t["atMs"])
        case "deadline":
            return lp.deadline(t["byMs"])
        case "window":
            return lp.window(t["earliestMs"], t["latestMs"])
    raise ValueError(f"unmapped timing {t}")


def _transition(row):
    t = lp.Transition(row["name"])
    each = row.get("match", 1)
    for n in row.get("in", []):
        t = t.input(lp.exactly(each, lp.Place(n)) if each > 1 else lp.one(lp.Place(n)))
    if "match" in row:
        t = t.match_spec(lp.match_spec([(lp.Place(n), str) for n in row["in"]]))
    outs = [lp.out(lp.Place(n)) for n in row.get("out", [])]
    if outs:
        t = t.output(outs[0] if len(outs) == 1 else lp.and_(*outs))
    for n in row.get("read", []):
        t = t.read(lp.read(lp.Place(n)))
    for n in row.get("inhibit", []):
        t = t.inhibitor(lp.inhibitor(lp.Place(n)))
    for n in row.get("reset", []):
        t = t.reset(lp.reset(lp.Place(n)))
    if "timing" in row:
        t = t.timing(_timing(row["timing"]))
    if "priority" in row:
        t = t.priority(row["priority"])
    return t.action(lp.fork).build()


def _net(rows, name="rest"):
    net = lp.Net(name)
    for row in rows:
        net = net.transition(_transition(row))
    return net.build()


def _property(p):
    match p["type"]:
        case "deadlock-free":
            return lp.deadlock_free()
        case "place-bound":
            return lp.place_bound(p["place"], p["bound"])
        case "unreachable":
            return lp.unreachable(p["places"])
        case "joined-or-dead-lettered":
            return lp.joined_or_dead_lettered(p["pending"])
        case "name-aligned":
            return lp.name_aligned(p["places"])
    raise ValueError(f"unmapped property {p}")


def _environment(m):
    match m["type"]:
        case "always-available":
            return lp.always_available()
        case "bounded":
            return lp.bounded(m["maxTokens"])
        case "arrivals":
            return lp.arrivals(m["minTokens"], m["maxTokens"])
    raise ValueError(f"unmapped environment mode {m}")


def _options(f):
    assert set(f) <= FIELDS | set(OPTIONS), "fields this runner does not know"
    out = {OPTIONS[k]: v for k, v in f.items() if k in OPTIONS}
    if "environmentMode" in f:
        out["environment_mode"] = _environment(f["environmentMode"])
    if f["restTransitions"]:
        out["rest_transitions"] = f["restTransitions"]
    return out


def _rest_lines(report):
    """The report lines about rest transitions as the fixtures spell them."""
    return [
        line.strip().replace("fresh_name", "freshName()").replace("mint_transitions", "mintTransitions")
        for line in report.splitlines()
        if "VER-026" in line
    ]


@pytest.mark.parametrize("f", DOC, ids=[f["id"] for f in DOC])
def test_shared_fixture(f):
    if not lp.z3_available():
        pytest.skip("no usable z3 executable")
    e = f["expected"]
    assert set(e) <= EXPECTED, "fields this runner does not know"
    r = lp.verify(
        _net(f["transitions"], f["id"]),
        _property(f["property"]),
        initial_marking=f["marking"],
        timeout_ms=20_000,
        **_options(f),
    )
    assert r.verdict == e["verdict"], r.report
    assert r.route == e["route"], r.report
    if "classes" in e:
        assert int(re.search(r"tate classes: (\d+)", r.report)[1]) == e["classes"]
    if "trace" in e:
        assert r.counterexample_transitions == e["trace"]
    if "confirmed" in e:
        assert r.counterexample_confirmed == e["confirmed"]
    if "timing" in e:
        assert r.counterexample_timing == e["timing"]
    if "reasonContains" in e:
        assert e["reasonContains"] in r.reason
    assert next((a.transition for a in r.attempts if a.transition), None) == e.get("attemptTransition")
    assert _rest_lines(r.report) == [line.strip() for line in e.get("report", [])]


PINNED = [f for f in DOC if f.get("scripts")]


@pytest.mark.parametrize("f", PINNED, ids=[f["id"] for f in PINNED])
def test_scripts_match_the_rust_goldens(f):
    options = {k: v for k, v in _options(f).items() if k not in NO_SCRIPT}
    scripts = lp.encode_smt_scripts(
        _net(f["transitions"], f["id"]), _property(f["property"]), initial_marking=f["marking"], **options
    )
    for name in ("horn", "certificate", "bound", "state_equation", "witness"):
        golden = SCRIPTS / f["id"] / f"{name.replace('_', '-')}.smt2"
        assert scripts[name] == (golden.read_text() if golden.is_file() else None), name


# `c` outlives the answer of `a`, and `next` opens the next turn.
TURN = [
    {"name": "a", "in": ["in"], "out": ["y", "ans"]},
    {"name": "c", "in": ["y"]},
    {"name": "next", "in": ["ans"], "out": ["in"]},
]


def _ask(rest, rows=TURN, **options):
    return lp.verify(
        _net(rows), lp.place_bound("y", 1), initial_marking={"in": 1}, linear_bound=False,
        enumeration_max_classes=20, rest_transitions=rest, **options,
    )


def test_a_transition_object_and_its_name_list_the_same_step():
    assert _ask(None).verdict == "violated"
    assert _ask(["next"]).verdict == "proven"
    assert _ask([_transition(TURN[2])]).verdict == "proven"


def test_a_single_string_is_refused():
    with pytest.raises(TypeError, match="rest_transitions takes an iterable"):
        _ask("next")
    with pytest.raises(TypeError, match="rest_transitions takes an iterable"):
        lp.encode_smt_scripts(_net(TURN), lp.place_bound("y", 1), rest_transitions="next")


def test_an_unknown_name_is_named():
    result = _ask(["nxt"])
    assert result.verdict == "unknown"
    assert "'nxt'" in result.reason
    with pytest.raises(ValueError, match="'nxt'"):
        lp.encode_smt_scripts(_net(TURN), lp.place_bound("y", 1), rest_transitions=["nxt"])


def test_scripts_are_refused_where_every_route_refuses():
    rows = [*TURN, {"name": "late", "in": ["y"], "timing": {"type": "deadline", "byMs": 5}}]
    assert "late" in _ask(["next"], rows).reason
    with pytest.raises(ValueError, match="late"):
        lp.encode_smt_scripts(_net(rows), lp.place_bound("y", 1), rest_transitions=["next"])


def test_open_net_verification_has_no_such_option():
    contract = lp.OpenNetContract.builder().build()
    with pytest.raises(TypeError, match="rest_transitions"):
        lp.verify_open_net(_net(TURN), contract, rest_transitions=["next"])


def test_a_subnet_lists_its_own_transitions():
    port, y, ans, again = (lp.Place(n) for n in ("in", "y", "ans", "again"))
    a = lp.Transition("a").input(lp.one(port)).output(lp.and_(lp.out(y), lp.out(ans))).action(lp.fork).build()
    c = lp.Transition("c").input(lp.one(y)).action(lp.fork).build()
    after = lp.Transition("next").input(lp.one(ans)).output(lp.out(again)).action(lp.fork).build()
    subnet = lp.SubnetDef("turns").transition(a).transition(c).transition(after).input_port("in", port).build()
    harness = lp.VerificationHarness().input("in", lambda: "x").property(lp.unreachable(["sut/y", "sut/again"]))
    ask = lambda rest: (  # noqa: E731
        lp.verify_subnet(subnet, harness, environment_mode=lp.arrivals(1), rest_transitions=rest)
        .property_results()[0].result
    )
    assert ask(None).verdict == "violated"
    assert ask([after]).verdict == "proven", ask([after]).report
    assert ask(["sut/next"]).verdict == "proven"
    assert "'next'" in ask(["next"]).reason


# split_in_flight (VER-004)

GUARDED = [{"name": "start", "in": ["req"], "out": ["busy"], "inhibit": ["busy"]}, {"name": "end", "in": ["busy"]}]


def test_split_in_flight_returns_the_net_the_verifier_reads():
    net, split = lp.split_in_flight(_net(GUARDED))
    assert split == ["start"]
    assert {p.name for p in net.places} >= {"inflight:start", "busy", "req"}
    # The split net asked atomically answers as the net asked with the split.
    ask = lambda n, **k: lp.verify(n, lp.place_bound("busy", 1), initial_marking={"req": 2}, **k).verdict  # noqa: E731
    assert ask(_net(GUARDED)) == ask(net, assume_atomic_firing=True) == "violated"
    assert ask(_net(GUARDED), assume_atomic_firing=True) == "proven"


def test_split_in_flight_leaves_other_nets_and_the_environment_alone():
    net, split = lp.split_in_flight(_net(TURN))
    assert split == []
    assert {p.name for p in net.places} == {"in", "y", "ans"}
    start = _transition(GUARDED[0])
    assert lp.split_in_flight(_net(GUARDED), environment_transitions=[start])[1] == []


def test_split_in_flight_names_what_it_cannot_split():
    with pytest.raises(ValueError, match="'start'.*coloured place 'busy'"):
        lp.split_in_flight(_net(GUARDED), coloured_places=["busy"])
