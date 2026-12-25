"""VER-001 AC6: a net in which two transitions share a name (CORE-021) is refused."""

import pytest

import libpetri as lp

REASON = (
    "transition 'j' shares its name with another transition of the net, and the verifier "
    "tells transitions apart by name (VER-001); rename one of them"
)


def _loops(first: str, second: str):
    """Two loops, of which only the one on ``p`` ever fires from ``{p: 1}``."""
    net = lp.Net("loops")
    for name, place in ((first, lp.Place("p")), (second, lp.Place("z"))):
        net = net.transition(
            lp.Transition(name).input(lp.one(place)).output(lp.out(place)).action(lp.fork).build()
        )
    return net.build()


def test_verify_answers_unknown():
    refused = lp.verify(_loops("j", "j"), lp.place_bound("p", 1), initial_marking={"p": 1})
    assert (refused.verdict, refused.reason) == ("unknown", REASON), refused.report
    apart = lp.verify(_loops("j1", "j2"), lp.place_bound("p", 1), initial_marking={"p": 1})
    assert apart.verdict == "proven", apart.report


def test_encode_smt_scripts_raises():
    with pytest.raises(Exception, match="shares its name with another transition"):
        lp.encode_smt_scripts(_loops("j", "j"), lp.place_bound("p", 1), initial_marking={"p": 1})


def test_open_net_answers_unknown():
    contract = lp.OpenNetContract.builder().arrive(1, "p").rest("p").build()
    result = lp.verify_open_net(_loops("j", "j"), contract)
    assert result.verdict == "unknown" and REASON in result.report, result.report
