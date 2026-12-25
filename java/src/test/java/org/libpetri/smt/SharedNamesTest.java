package org.libpetri.smt;

import java.time.Duration;
import java.util.List;
import java.util.Set;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.condition.EnabledIf;
import org.libpetri.analysis.InFlight;
import org.libpetri.analysis.MarkingState;
import org.libpetri.analysis.StateClassGraph;
import org.libpetri.analysis.TimePetriNetAnalyzer;
import org.libpetri.core.Arc.In;
import org.libpetri.core.Arc.Out;
import org.libpetri.core.PetriNet;
import org.libpetri.core.Place;
import org.libpetri.core.Timing;
import org.libpetri.core.Transition;
import org.libpetri.fixtures.StructureOnly;
import org.libpetri.smt.opennet.OpenNetContract;
import org.libpetri.smt.opennet.OpenNetOptions;
import org.libpetri.smt.opennet.OpenNetVerifier;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertInstanceOf;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * [VER-001] AC6: a net in which two transitions share a name ([CORE-021]) is refused at every entry
 * point. The verdicts per route setup are the {@code shared-name-} cases of
 * {@code rest-fixtures.json}.
 */
class SharedNamesTest {

    private static final String REASON = "transition 'j' shares its name with another transition of the net, "
        + "and the verifier tells transitions apart by name (VER-001); rename one of them";

    static boolean z3Available() {
        return SmtVerifier.z3Available();
    }

    private static Place<Object> p(String name) {
        return Place.of(name, Object.class);
    }

    private static Transition t(String name, String from, String to) {
        return Transition.builder(name).inputs(In.one(p(from))).outputs(Out.place(p(to))).build();
    }

    private static PetriNet net(Transition... transitions) {
        return StructureOnly.bind(PetriNet.builder("net").transitions(transitions).build());
    }

    /** Two loops, of which only the one on {@code p} ever fires from {@code {p: 1}}. */
    private static PetriNet loops(String first, String second) {
        return net(t(first, "p", "p"), t(second, "z", "z"));
    }

    private static SmtVerifier verifier(PetriNet net) {
        return SmtVerifier.forNet(net).initialMarking(MarkingState.builder().tokens(p("p"), 1).build())
            .property(new SmtProperty.PlaceBound(p("p"), 1));
    }

    private static void assertRefused(SmtVerificationResult.Verdict verdict, String report) {
        assertEquals(REASON, assertInstanceOf(SmtVerificationResult.Verdict.Unknown.class, verdict, report).reason());
    }

    @Test
    void verifyAnswersUnknown() {
        var result = verifier(loops("j", "j")).verify();
        assertRefused(result.verdict(), result.report());
        assertEquals(1, result.attempts().size());
    }

    @Test
    @EnabledIf("z3Available")
    void theSameNetWithDistinctNamesIsDecided() {
        assertTrue(verifier(loops("j1", "j2")).verify().isProven());
    }

    @Test
    void encodeScriptsThrows() {
        var verifier = verifier(loops("j", "j"));
        assertEquals(REASON, assertThrows(IllegalStateException.class, verifier::encodeScripts).getMessage());
    }

    @Test
    void theOpenNetVerifierAnswersUnknownBeforeEitherRoute() {
        var contract = OpenNetContract.builder().initialMarking(m -> m.tokens(p("r"), 1)).rest(p("q")).build();
        var result = OpenNetVerifier.verifyOpenNet(
            net(t("j", "p", "q"), t("j", "r", "q")), contract, OpenNetOptions.DEFAULT);
        assertRefused(result.verdict(), result.report());
        assertEquals(0, result.classCount());
        assertTrue(result.report().contains("skipped (two transitions of the closed net share a name (VER-001))"),
            result.report());
    }

    private static TimePetriNetAnalyzer.LivenessResult analyze(PetriNet net) {
        return TimePetriNetAnalyzer.forNet(net).initialMarking(MarkingState.builder().tokens(p("p"), 1).build())
            .goalPlaces(p("p")).build().analyze();
    }

    /** The loop on {@code z} never fires, and by name the loop on {@code p} used to count for it. */
    @Test
    void theLivenessAnalysisAnswersNeitherQuestion() {
        var refused = analyze(loops("j", "j"));
        assertFalse(refused.isGoalLive() || refused.isL4Live() || refused.isComplete(), refused.report());
        assertTrue(refused.report().endsWith("UNKNOWN: " + REASON + "\n"), refused.report());
        assertFalse(refused.report().contains("VERIFIED"), refused.report());
        var apart = analyze(loops("j1", "j2"));
        assertTrue(apart.isGoalLive() && !apart.isL4Live() && apart.isComplete(), apart.report());
    }

    @Test
    void aGraphRouteCalledOnItsOwnAnswersUnknown() {
        var late = Transition.builder("j").inputs(In.one(p("x"))).outputs(Out.place(p("b")))
            .timing(Timing.deadline(Duration.ofMillis(5))).build();
        var net = net(t("j", "a", "b"), late);
        var graph = StateClassGraph.build(net, MarkingState.builder().tokens(p("a"), 1).build(), 100);
        var outcome = ScgVerifier.decide(graph, new SmtProperty.DeadlockFree(), List.of(p("b")), List.of(), false,
            Reaping.reapableTransitions(net));
        assertRefused(assertInstanceOf(ScgVerifier.Outcome.Decided.class, outcome).verdict(), "");
    }

    /** [VER-021]: a branch is taken exactly when an edge fires that transition with it. */
    @Test
    void theXorBranchAnalysisReadsEachOfTwoTransitionsOnItsOwnEdges() {
        var first = Transition.builder("j").inputs(In.one(p("p"))).outputs(Out.xor(p("a"), p("b"))).build();
        var second = Transition.builder("j").inputs(In.one(p("z"))).outputs(Out.xor(p("c"), p("d"))).build();
        var net = net(first, second);
        for (var start : List.of("p", "z")) {
            var graph = StateClassGraph.build(net, MarkingState.builder().tokens(p(start), 1).build(), 100);
            var analysis = TimePetriNetAnalyzer.analyzeXorBranches(graph);
            var taken = net.transitions().stream()
                .map(t -> analysis.branchInfo(t).orElseThrow().takenBranches().size()).toList();
            assertEquals(start.equals("p") ? List.of(2, 0) : List.of(0, 2), taken);
            assertFalse(analysis.isXorComplete());
        }
    }

    /** The split on its own, which has no verifier in front of it. */
    @Test
    void theInFlightSplitRefusesATransitionThatSharesItsName() {
        var watch = Transition.builder("v").inputs(In.one(p("r"))).inhibitors(p("x")).build();
        var outcome = InFlight.split(net(t("j", "p", "x"), t("j", "q", "y"), watch), Set.of(), Set.of());
        var reason = assertInstanceOf(InFlight.Outcome.Refused.class, outcome).reason();
        assertTrue(reason.startsWith("transition 'j'")
            && reason.contains("another transition has the same name"), reason);
    }
}
