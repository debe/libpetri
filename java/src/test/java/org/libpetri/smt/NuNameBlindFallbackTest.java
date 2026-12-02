package org.libpetri.smt;

import java.time.Duration;
import java.util.List;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.condition.EnabledIf;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.MethodSource;
import org.junit.jupiter.params.provider.ValueSource;
import org.libpetri.analysis.EnvironmentAnalysisMode;
import org.libpetri.analysis.FragmentMode;
import org.libpetri.analysis.MarkingState;
import org.libpetri.analysis.NameFragment;
import org.libpetri.analysis.PrioritySemantics;
import org.libpetri.core.Arc.In;
import org.libpetri.core.Arc.Out;
import org.libpetri.core.EnvironmentPlace;
import org.libpetri.core.MatchSpec;
import org.libpetri.core.NameId;
import org.libpetri.core.PetriNet;
import org.libpetri.core.Place;
import org.libpetri.core.Transition;
import org.libpetri.fixtures.StructureOnly;
import org.libpetri.smt.SmtVerificationResult.Route;
import org.libpetri.smt.SmtVerificationResult.Verdict;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertInstanceOf;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * [NU-050] the name-blind fallback: what the verifier answers on a ν-net when the name-blind
 * pipeline decides. AC5 (a key drain refuses a name-blind {@code Proven}) and AC6 (Route B decides
 * a name-blind {@code Violated} it has not tried yet), plus the rule for a {@code Violated} Route B
 * cannot decide: it stands only when its run fires no matched transition.
 */
@EnabledIf("z3Available")
class NuNameBlindFallbackTest {

    static boolean z3Available() {
        return SmtVerifier.z3Available();
    }

    private static MatchSpec byName(Place<String> a, Place<String> b) {
        return MatchSpec.builder().key(a, NameId::of).key(b, NameId::of).build();
    }

    // ==================== AC5: a key drain ====================

    private static final Place<String> GO1 = Place.of("go1", String.class);
    private static final Place<String> GO2 = Place.of("go2", String.class);
    private static final Place<String> BUDGET = Place.of("budget", String.class);
    private static final Place<String> A = Place.of("A", String.class);
    private static final Place<String> B = Place.of("B", String.class);
    private static final Place<String> READY = Place.of("ready", String.class);
    private static final Place<String> DONE = Place.of("done", String.class);
    private static final Place<String> X = Place.of("X", String.class);

    /**
     * F1 mints n onto A and B, F2 mints m onto A and ready. J joins A and B by name and drains A
     * ({@code atLeast(1)}): at run time it takes only n's tokens, so m's A token stays and G marks
     * X. The flat net empties A at J, so it never marks X.
     */
    static PetriNet drainNet() {
        return StructureOnly.bind(PetriNet.builder("drain").transitions(
            Transition.builder("F1").inputs(In.one(GO1), In.one(BUDGET))
                .outputs(Out.and(Out.place(A), Out.place(B))).build(),
            Transition.builder("F2").inputs(In.one(GO2), In.one(BUDGET))
                .outputs(Out.and(Out.place(A), Out.place(READY))).build(),
            Transition.builder("J").inputs(In.atLeast(1, A), In.one(B), In.one(READY)).match(byName(A, B))
                .outputs(Out.place(DONE)).build(),
            Transition.builder("G").inputs(In.one(A), In.one(DONE)).outputs(Out.place(X)).build()
        ).build());
    }

    private static SmtVerifier drain() {
        return SmtVerifier.forNet(drainNet())
            .initialMarking(MarkingState.builder().tokens(GO1, 1).tokens(GO2, 1).tokens(BUDGET, 2).build())
            .mintTransitions("F1", "F2")
            .fragmentMode(FragmentMode.EXTENDED)
            .assumeAtomicFiring(true)
            .property(SmtProperty.placeBound(X, 0))
            .timeout(Duration.ofSeconds(30));
    }

    @Test
    void keyDrainsAreTheConsumeAllInputsOnAMatchKey() {
        assertEquals(List.of(new NameFragment.KeyDrain("J", "A", "at_least")), NameFragment.keyDrains(drainNet()));
    }

    @Test
    void aKeyDrainRefusesTheNameBlindProven() {
        var r = drain().budgetPlaces(BUDGET).verify();
        var unknown = assertInstanceOf(Verdict.Unknown.class, r.verdict(), r.report());
        // [VER-003]: the reason ends with every phase that ran.
        assertEquals("ν-join 'J' drains match key 'A' (at_least): at run time it consumes one name's tokens, "
            + "the name-blind encoding consumes every token, so the encoding does not over-approximate the net "
            + "(NU-050) [attempts: linear bound unknown; witness phase unknown at witnessDepth=8; IC3/PDR query "
            + "refused]", unknown.reason(), r.report());
        var refused = r.attempts().getLast();
        assertEquals("J", refused.transition());
        assertEquals("A", refused.place());
    }

    @Test
    void aKeyDrainWithoutABudgetStaysUnknown() {
        var r = drain().verify();
        assertInstanceOf(Verdict.Unknown.class, r.verdict(), r.report());
    }

    @Test
    void everyProvingPhaseIsRefused() {
        // The linear bound off: the fixpoint query proves the flat net, and is refused the same way.
        var r = drain().budgetPlaces(BUDGET).linearBound(false).verify();
        var unknown = assertInstanceOf(Verdict.Unknown.class, r.verdict(), r.report());
        assertTrue(unknown.reason().startsWith("ν-join 'J' drains match key 'A' (at_least)"), r.report());
    }

    // ==================== AC6: a refuted counterexample ====================

    private static final Place<String> JOB = Place.of("job", String.class);
    private static final Place<String> JOB2 = Place.of("job2", String.class);

    /** F1 mints onto A, F2 onto B, J joins A and B by name: the names differ, so J never fires. */
    static PetriNet twoMints() {
        return StructureOnly.bind(PetriNet.builder("two_mints").transitions(
            Transition.builder("F1").inputs(In.one(JOB), In.one(BUDGET)).outputs(Out.place(A)).build(),
            Transition.builder("F2").inputs(In.one(JOB2), In.one(BUDGET)).outputs(Out.place(B)).build(),
            Transition.builder("J").inputs(In.one(A), In.one(B)).match(byName(A, B))
                .outputs(Out.and(Out.place(BUDGET), Out.place(DONE))).build()
        ).build());
    }

    private static SmtVerifier twoMints(EnvironmentAnalysisMode mode, SmtProperty property) {
        return SmtVerifier.forNet(twoMints())
            .initialMarking(MarkingState.builder().tokens(BUDGET, 2).build())
            .environmentPlaces(EnvironmentPlace.of(JOB), EnvironmentPlace.of(JOB2))
            .environmentMode(mode)
            .mintTransitions("F1", "F2")
            .fragmentMode(FragmentMode.EXTENDED)
            .property(property)
            .timeout(Duration.ofSeconds(30));
    }

    static List<EnvironmentAnalysisMode> modes() {
        return List.of(EnvironmentAnalysisMode.alwaysAvailable(), EnvironmentAnalysisMode.bounded(1));
    }

    @ParameterizedTest
    @MethodSource("modes")
    void routeBRefutesTheNameBlindCounterexample(EnvironmentAnalysisMode mode) {
        var r = twoMints(mode, SmtProperty.placeBound(DONE, 0)).budgetPlaces(BUDGET).verify();
        assertTrue(r.isProven(), r.report());
        assertEquals(Route.NU_SCG, r.route(), r.report());
        assertTrue(r.report().contains("\n  Name-blind firing sequence: ") && r.report().contains(" -> J\n"
            + "ν-net: the exact Route B refutes the name-blind counterexample (NU-050).\n"
            + "=== ν-net Route B: name-aware state-class graph (NU-050) ===\n"), r.report());
        // The name-blind run is named, but its RESULT section is not reported.
        assertFalse(r.report().contains("VIOLATED"), r.report());
    }

    @ParameterizedTest
    @MethodSource("modes")
    void withoutABudgetRouteBProvesItFirst(EnvironmentAnalysisMode mode) {
        var r = twoMints(mode, SmtProperty.placeBound(DONE, 0)).verify();
        assertTrue(r.isProven(), r.report());
        assertEquals(Route.NU_SCG, r.route(), r.report());
        assertFalse(r.report().contains("name-blind counterexample"), r.report());
    }

    // ==================== Route B undecided ====================

    /** Route B truncated: a name-blind run that fires J cannot stand. */
    @Test
    void anUndecidedRouteBLeavesARunThroughAJoinUnknown() {
        var r = twoMints(EnvironmentAnalysisMode.alwaysAvailable(), SmtProperty.placeBound(DONE, 0))
            .budgetPlaces(BUDGET).nuMaxClasses(1).verify();
        var unknown = assertInstanceOf(Verdict.Unknown.class, r.verdict(), r.report());
        assertTrue(unknown.reason().startsWith("the name-blind counterexample fires the matched transition(s) 'J', "
            + "whose name equality the encoding does not check, and Route B did not decide: ν name-aware "
            + "state-class graph truncated at nuMaxClasses=1 classes"), r.report());
        // [VER-003]: the phase whose run was handed to Route B is listed before it.
        assertTrue(unknown.reason().endsWith(" (NU-050) [attempts: linear bound unknown; witness phase refused; "
            + "Route B (ν name-partition graph) truncated at nuMaxClasses=1]"), unknown.reason());
    }

    /** Route B truncated: a name-blind run through no matched transition is a run of the net. */
    @Test
    void anUndecidedRouteBKeepsARunThroughNoJoin() {
        var r = twoMints(EnvironmentAnalysisMode.alwaysAvailable(), SmtProperty.placeBound(A, 0))
            .budgetPlaces(BUDGET).nuMaxClasses(1).verify();
        assertTrue(r.isViolated(), r.report());
        assertEquals(Route.SMT, r.route(), r.report());
        assertFalse(r.counterexampleTransitions().contains("J"), r.report());
        assertTrue(r.counterexampleTransitions().contains("F1"), r.report());
        assertTrue(r.report().contains("Note: the counterexample fires no matched (ν-join) transition, so name equality does not "
            + "bear on it (NU-050).\n"), r.report());
    }

    /** Route B decides a name-blind run it has not tried, whether or not the run fires a join. */
    @Test
    void routeBConfirmsAViolationWithItsOwnRun() {
        var r = twoMints(EnvironmentAnalysisMode.alwaysAvailable(), SmtProperty.placeBound(A, 0))
            .budgetPlaces(BUDGET).verify();
        assertTrue(r.isViolated(), r.report());
        assertEquals(Route.NU_SCG, r.route(), r.report());
        assertTrue(r.report().contains("ν-net: the exact Route B confirms the name-blind counterexample; its own "
            + "counterexample replaces it (NU-050).\n"), r.report());
    }

    /**
     * Route B decides a name-blind {@code Violated} under the priority semantics the caller
     * selected ([NU-052]). {@code H} pre-empts {@code L} on {@code C}, so under conflict priority
     * {@code X} stays empty; read priority-blind, {@code L} marks it. A budget place must not flip
     * the verdict: the in-flight split prepares the pruners for the ν guard's Route B too.
     */
    @Test
    void routeBConfirmsUnderTheSelectedConflictPriority() {
        var c = Place.of("C", String.class);
        var q = Place.of("Q", String.class);
        var y = Place.of("Y", String.class);
        var net = StructureOnly.bind(PetriNet.builder("two_mints_conflict").transitions(
            Transition.builder("F1").inputs(In.one(JOB), In.one(BUDGET)).outputs(Out.place(A)).build(),
            Transition.builder("F2").inputs(In.one(JOB2), In.one(BUDGET)).outputs(Out.place(B)).build(),
            Transition.builder("J").inputs(In.one(A), In.one(B)).match(byName(A, B))
                .outputs(Out.and(Out.place(BUDGET), Out.place(DONE))).build(),
            Transition.builder("H").inputs(In.one(c), In.one(q)).outputs(Out.place(y)).priority(10).build(),
            Transition.builder("L").inputs(In.one(c)).outputs(Out.place(X)).build()
        ).build());
        for (boolean atomic : new boolean[] {true, false}) {
            for (boolean budgeted : new boolean[] {false, true}) {
                var verifier = SmtVerifier.forNet(net)
                    .initialMarking(MarkingState.builder().tokens(BUDGET, 2).tokens(c, 1).tokens(q, 1).build())
                    .environmentPlaces(EnvironmentPlace.of(JOB), EnvironmentPlace.of(JOB2))
                    .environmentMode(EnvironmentAnalysisMode.alwaysAvailable())
                    .mintTransitions("F1", "F2")
                    .fragmentMode(FragmentMode.EXTENDED)
                    .prioritySemantics(PrioritySemantics.CONFLICT)
                    .assumeAtomicFiring(atomic)
                    .property(SmtProperty.placeBound(X, 0))
                    .timeout(Duration.ofSeconds(30));
                if (budgeted) {
                    verifier.budgetPlaces(BUDGET);
                }
                var r = verifier.verify();
                String tag = "atomic=" + atomic + " budget=" + budgeted + "\n";
                assertTrue(r.isProven(), tag + r.report());
                assertEquals(Route.NU_SCG, r.route(), tag + r.report());
            }
        }
    }

    /**
     * Without a budget place Route B runs, and declines the key drain, before the name-blind
     * pipeline: unbounded fresh names refuse its verdict (NU-040) before the run is looked at.
     */
    @Test
    void withoutABudgetANameBlindViolatedIsUnknown() {
        var r = drain().property(SmtProperty.placeBound(DONE, 0)).verify();
        var unknown = assertInstanceOf(Verdict.Unknown.class, r.verdict(), r.report());
        assertTrue(unknown.reason().startsWith("ν-matching transitions present with unbounded fresh names"),
            r.report());
        assertFalse(r.report().contains("name-blind counterexample"), r.report());
    }

    /**
     * With a budget place Route B is first tried by the ν guard, and declines the key drain: a
     * run through no matched transition ({@code F1} marks {@code B}) stands, from the witness
     * phase and from the fixpoint query alike.
     */
    @ParameterizedTest
    @ValueSource(ints = {8, 0})
    void aDeclinedRouteBKeepsARunThroughNoJoin(int depth) {
        var r = drain().property(SmtProperty.placeBound(B, 0)).budgetPlaces(BUDGET).witnessDepth(depth).verify();
        assertTrue(r.isViolated(), r.report());
        assertEquals(Route.SMT, r.route(), r.report());
        assertFalse(r.counterexampleTransitions().contains("J"), r.report());
        assertTrue(r.report().contains("Note: the counterexample fires no matched (ν-join) transition, so name "
            + "equality does not bear on it (NU-050).\n"), r.report());
    }

    /**
     * With a budget place Route B is first tried by the ν guard, and declines the key drain: a
     * run through {@code J} is {@code Unknown}, naming {@code J} and why Route B did not decide.
     */
    @ParameterizedTest
    @ValueSource(ints = {8, 0})
    void aDeclinedRouteBLeavesARunThroughAJoinUnknown(int depth) {
        var r = drain().property(SmtProperty.placeBound(DONE, 0)).budgetPlaces(BUDGET).witnessDepth(depth).verify();
        var unknown = assertInstanceOf(Verdict.Unknown.class, r.verdict(), r.report());
        assertTrue(unknown.reason().startsWith("the name-blind counterexample fires the matched transition(s) 'J', "
            + "whose name equality the encoding does not check, and Route B did not decide: ν-net Route B "
            + "(EXTENDED) declined"), r.report());
        // [VER-003]: the phase whose run was handed to Route B is listed before it.
        String phase = depth > 0 ? "witness phase" : "IC3/PDR query";
        assertTrue(unknown.reason().endsWith(" (NU-050) [attempts: linear bound unknown; " + phase + " refused; "
            + "Route B (ν name-partition graph) declined]"), unknown.reason());
        assertEquals("J", r.attempts().get(1).transition(), r.attempts().toString());
        assertTrue(r.counterexampleTransitions().isEmpty(), r.report());
    }

    private static final MarkingState A_MARKED = MarkingState.builder().tokens(BUDGET, 2).tokens(A, 1).build();

    /** Route B builds no graph when a coloured place starts marked: the reason names the place. */
    @Test
    void aMarkedColouredPlaceIsNamedAsWhyRouteBDidNotDecide() {
        var r = twoMints(EnvironmentAnalysisMode.alwaysAvailable(), SmtProperty.placeBound(DONE, 0))
            .budgetPlaces(BUDGET).initialMarking(A_MARKED).verify();
        var unknown = assertInstanceOf(Verdict.Unknown.class, r.verdict(), r.report());
        assertTrue(unknown.reason().contains("'J'"), r.report());
        assertTrue(unknown.reason().endsWith("Route B did not decide: coloured place 'A' holds a token in the "
            + "initial marking, which Route B does not model (NU-050) [attempts: linear bound unknown; witness "
            + "phase refused; Route B (ν name-partition graph) declined]"), unknown.reason());
    }

    /** Without a budget place Route B runs in the pipeline and declines the key-drain net (NU-051). */
    @Test
    void theExtendedDeclineNoteNamesTheNameBlindPipeline() {
        var r = drain().verify();
        assertTrue(r.report().contains("; verified via the name-blind pipeline instead (NU-050).\n"), r.report());
        assertFalse(r.report().contains("sound over-approximation"), r.report());
    }

    @Test
    void theExtendedDeclineNoteNamesAMarkedColouredPlace() {
        var r = twoMints(EnvironmentAnalysisMode.alwaysAvailable(), SmtProperty.placeBound(DONE, 0))
            .initialMarking(A_MARKED).verify();
        assertTrue(r.report().contains("ν-net Route B (EXTENDED) declined: coloured place 'A' holds a token in the "
            + "initial marking, which Route B does not model; verified via the name-blind pipeline instead "
            + "(NU-050).\n"), r.report());
    }

    /** A Violated without a replayed run counts as one that fires a matched transition. */
    @Test
    void aViolatedWithoutAReplayedRunIsUnknown() {
        var r = twoMints(EnvironmentAnalysisMode.alwaysAvailable(), SmtProperty.placeBound(A, 0))
            .budgetPlaces(BUDGET).nuMaxClasses(1).witnessDepth(0).counterexampleReplay(false).verify();
        var unknown = assertInstanceOf(Verdict.Unknown.class, r.verdict(), r.report());
        assertTrue(unknown.reason().startsWith("the name-blind counterexample was not replayed, so it may fire the "
            + "matched transition(s) 'J', whose name equality the encoding does not check, and Route B did not "
            + "decide: "), r.report());
    }

    @Test
    void theReasonNamesEveryKeyDrain() {
        var c = Place.of("C", String.class);
        var net = StructureOnly.bind(PetriNet.builder("two-drains").transitions(
            Transition.builder("F").inputs(In.one(GO1)).outputs(Out.and(Out.place(A), Out.place(B))).build(),
            Transition.builder("J").inputs(In.all(A), In.atLeast(2, B)).match(byName(A, B))
                .outputs(Out.place(c)).build()
        ).build());
        var drains = NameFragment.keyDrains(net);
        assertEquals(List.of(new NameFragment.KeyDrain("J", "A", "all"), new NameFragment.KeyDrain("J", "B", "at_least")),
            drains);
        assertTrue(NameFragment.keyDrainReason(drains).startsWith(
            "ν-join 'J' drains match key 'A' (all), ν-join 'J' drains match key 'B' (at_least): "));
    }
}
