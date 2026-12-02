package org.libpetri.smt;

import java.time.Duration;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;

import org.junit.jupiter.api.Test;
import org.libpetri.analysis.EnvironmentAnalysisMode;
import org.libpetri.analysis.FragmentMode;
import org.libpetri.analysis.MarkingState;
import org.libpetri.core.Arc.In;
import org.libpetri.core.Arc.Out;
import org.libpetri.core.EnvironmentPlace;
import org.libpetri.core.MatchSpec;
import org.libpetri.core.NameId;
import org.libpetri.core.PetriNet;
import org.libpetri.core.Place;
import org.libpetri.core.Transition;
import org.libpetri.fixtures.StructureOnly;
import org.libpetri.smt.RouteAttempt.Outcome;
import org.libpetri.smt.SmtVerificationResult.Route;
import org.libpetri.smt.SmtVerificationResult.Verdict;
import org.libpetri.smt.z3.Z3Solver;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertInstanceOf;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertTrue;
import static org.junit.jupiter.api.Assumptions.assumeTrue;

/**
 * The verifier explains its {@code Unknown}s: [NU-050] AC7 (a truncation reason names the class
 * bound and, with a budget place declared, the places that grow instead of advising one), AC8 and
 * AC9 (a budgeted reachability-safety {@code Unknown} goes to Route B once), and [VER-003] AC9
 * (every result lists the phases that ran, in order, and {@code byName}). The same nets as Rust,
 * TypeScript and the Python binding.
 *
 * <p>The tests with no usable {@code z3} resolve it against an environment whose
 * {@code LIBPETRI_Z3} names a missing file ({@link SmtVerifier#solverEnvironment}).
 */
class NuUnknownAttemptsTest {

    private static final String ROUTE_B = "Route B (ν name-partition graph)";
    private static final String ADVICE = "Declare a budget place";
    private static final Map<String, String> NO_Z3 = Map.of(Z3Solver.Z3_ENV, "/nonexistent/libpetri-z3");

    private static final Place<String> BUDGET = Place.of("budget", String.class);
    private static final Place<String> A = Place.of("A", String.class);
    private static final Place<String> B = Place.of("B", String.class);
    private static final Place<String> TICK = Place.of("tick", String.class);
    private static final Place<String> SPILL = Place.of("spill", String.class);
    private static final Place<String> JOB = Place.of("job", String.class);
    private static final Place<String> JOB2 = Place.of("job2", String.class);
    private static final Place<String> DONE = Place.of("done", String.class);

    private static MatchSpec byName() {
        return MatchSpec.builder().key(A, NameId::of).key(B, NameId::of).build();
    }

    /**
     * [NU-050] AC7, net T: {@code F} mints a name onto {@code A} and {@code B}, {@code J} joins them
     * by name and returns the budget, and {@code S} adds a token to {@code spill} at every firing, so
     * the graph never closes whatever bounds the names.
     */
    static PetriNet netT() {
        return StructureOnly.bind(PetriNet.builder("net_t").transitions(
            Transition.builder("F").inputs(In.one(BUDGET)).outputs(Out.and(Out.place(A), Out.place(B))).build(),
            Transition.builder("J").inputs(In.one(A), In.one(B)).match(byName()).outputs(Out.place(BUDGET)).build(),
            Transition.builder("S").inputs(In.one(TICK)).outputs(Out.and(Out.place(TICK), Out.place(SPILL))).build()
        ).build());
    }

    private static SmtVerifier verifierT(SmtProperty property, boolean budgeted) {
        var verifier = SmtVerifier.forNet(netT())
            .initialMarking(MarkingState.builder().tokens(BUDGET, 1).tokens(TICK, 1).build())
            .mintTransitions("F")
            .fragmentMode(FragmentMode.EXTENDED)
            .nuMaxClasses(50)
            .property(property)
            .timeout(Duration.ofSeconds(15));
        return budgeted ? verifier.budgetPlaces(BUDGET) : verifier;
    }

    /**
     * [NU-050] AC6: {@code F1} mints a name onto {@code A}, {@code F2} another onto {@code B},
     * {@code J} joins them by name, so it never fires. With {@code spill}, {@code Spin} drains
     * {@code job2} into a place without bound (the net adk-libpetri reported).
     */
    static PetriNet twoMints(boolean spill) {
        var transitions = new ArrayList<Transition>(List.of(
            Transition.builder("F1").inputs(In.one(JOB), In.one(BUDGET)).outputs(Out.place(A)).build(),
            Transition.builder("F2").inputs(In.one(JOB2), In.one(BUDGET)).outputs(Out.place(B)).build(),
            Transition.builder("J").inputs(In.one(A), In.one(B)).match(byName())
                .outputs(Out.and(Out.place(BUDGET), Out.place(DONE))).build()));
        if (spill) {
            transitions.add(Transition.builder("Spin").inputs(In.one(JOB2)).outputs(Out.place(SPILL)).build());
        }
        return StructureOnly.bind(PetriNet.builder("two_mints").transitions(transitions.toArray(Transition[]::new))
            .build());
    }

    private static SmtVerifier verifierTwoMints(PetriNet net, SmtProperty property, boolean budgeted, int nuMaxClasses) {
        var verifier = SmtVerifier.forNet(net)
            .initialMarking(MarkingState.builder().tokens(BUDGET, 2).build())
            .environmentPlaces(EnvironmentPlace.of(JOB), EnvironmentPlace.of(JOB2))
            .environmentMode(EnvironmentAnalysisMode.alwaysAvailable())
            .mintTransitions("F1", "F2")
            .fragmentMode(FragmentMode.EXTENDED)
            .nuMaxClasses(nuMaxClasses)
            .property(property)
            .timeout(Duration.ofSeconds(15));
        return budgeted ? verifier.budgetPlaces(BUDGET) : verifier;
    }

    private static String unknownReason(SmtVerificationResult result) {
        return assertInstanceOf(Verdict.Unknown.class, result.verdict(), result.report()).reason();
    }

    /** {@code <phase> <outcome>} per attempt. */
    private static List<String> listed(SmtVerificationResult result) {
        return result.attempts().stream()
            .map(a -> a.phase() + " " + a.outcome().name().toLowerCase(java.util.Locale.ROOT))
            .toList();
    }

    private static List<RouteAttempt> routeBEntries(SmtVerificationResult result) {
        return result.attempts().stream().filter(a -> a.phase().equals(ROUTE_B)).toList();
    }

    private static void assumeZ3() {
        assumeTrue(SmtVerifier.z3Available(), "z3 not available");
    }

    /**
     * [VER-003] s12-s16: at least one attempt, none with an empty reason, exactly one
     * {@code decided} exactly when the verdict is {@code Proven} or {@code Violated}, on the
     * result's route, and {@code byName} read off it.
     */
    private static void assertAttemptsRules(SmtVerificationResult result) {
        assertNull(SmtVerifier.attemptsViolation(result), result.attempts() + "\n" + result.report());
        var decided = result.attempts().stream().filter(a -> a.outcome() == Outcome.DECIDED).toList();
        assertEquals(!decided.isEmpty() && decided.getFirst().byName(), result.byName(), result.attempts().toString());
    }

    /**
     * [NU-050] AC7 (s24-s26): with a budget place declared the truncation reason names the class
     * bound and the places that grew, and does not advise declaring a budget place; without one it
     * advises it.
     */
    @Test
    void nu050Ac7ATruncationWithABudgetPlaceNamesTheGrowingPlaces() {
        var budgeted = verifierT(SmtProperty.nameAligned(A, B), true).verify();
        assertEquals(Route.NU_SCG, budgeted.route(), budgeted.report());
        String reason = unknownReason(budgeted);
        assertTrue(reason.contains("nuMaxClasses=50"), reason);
        assertTrue(reason.contains("'spill' ("), reason);
        assertFalse(reason.contains(ADVICE), reason);
        assertTrue(reason.startsWith("ν name-aware state-class graph truncated at nuMaxClasses=50 classes (NU-050, "
            + "Route B) with a budget place declared; the most tokens in a stored class are on 'spill' ("), reason);
        // [VER-003]: Route B alone ran.
        assertEquals(List.of(ROUTE_B + " truncated"), listed(budgeted));
        var entry = budgeted.attempts().getFirst();
        assertEquals(new RouteAttempt.Limit("nuMaxClasses", 50), entry.limit());
        assertEquals("spill", entry.place());
        assertTrue(entry.byName());
        assertFalse(budgeted.byName());

        var unbudgeted = verifierT(SmtProperty.nameAligned(A, B), false).verify();
        assertEquals("ν name-aware state-class graph truncated at nuMaxClasses=50 classes (NU-050, Route B): no "
            + "budget place is declared, so the live correlation pool may be unbounded, and reachability over "
            + "unbounded fresh names is undecidable. Declare a budget place to bound the live pool, or raise "
            + "nuMaxClasses.", unknownReason(unbudgeted));
        assertNull(unbudgeted.attempts().getFirst().place());
    }

    /**
     * The net adk-libpetri reported: a declared budget, and {@code spill} fed without limit from an
     * environment place. The name-blind run that joins two names is handed to Route B, which
     * truncates: the reason names {@code spill} and gives no budget advice, and Route B runs once
     * ([NU-050] s22, s24-s26; [VER-003] s12).
     */
    @Test
    void nu050ABudgetedSpillNetNamesSpillAndRunsRouteBOnce() {
        assumeZ3();
        var net = twoMints(true);
        var budgeted = verifierTwoMints(net, SmtProperty.placeBound(DONE, 0), true, 30).verify();
        String reason = unknownReason(budgeted);
        assertTrue(reason.contains("nuMaxClasses=30"), reason);
        assertTrue(reason.contains("'spill' ("), reason);
        assertFalse(reason.contains(ADVICE), reason);
        assertAttemptsRules(budgeted);
        var routeB = routeBEntries(budgeted);
        assertEquals(1, routeB.size(), "Route B runs once: " + budgeted.attempts());
        assertEquals(Outcome.TRUNCATED, routeB.getFirst().outcome());
        assertEquals("spill", routeB.getFirst().place());
        // The phase whose run was handed over comes first, naming the join it fires.
        int handed = budgeted.attempts().indexOf(routeB.getFirst()) - 1;
        assertEquals(Outcome.REFUSED, budgeted.attempts().get(handed).outcome(), budgeted.attempts().toString());
        assertEquals("J", budgeted.attempts().get(handed).transition());
        assertTrue(reason.endsWith(ROUTE_B + " truncated at nuMaxClasses=30]"), reason);

        for (var property : List.of(SmtProperty.placeBound(DONE, 0), SmtProperty.deadlockFree())) {
            var unbudgeted = verifierTwoMints(net, property, false, 30).verify();
            String why = unknownReason(unbudgeted);
            assertTrue(why.contains("nuMaxClasses=30"), why);
            assertTrue(why.contains(ADVICE), why);
            assertAttemptsRules(unbudgeted);
        }
    }

    /**
     * [NU-050] AC8 (s27) and [VER-003] AC9: with no solver the pipeline answers {@code Unknown};
     * Route B, tried for it, proves the bound.
     */
    @Test
    void nu050Ac8ABudgetedUnknownGoesToRouteB() {
        var result = verifierTwoMints(twoMints(false), SmtProperty.placeBound(DONE, 0), true, 100_000)
            .solverEnvironment(NO_Z3).verify();
        assertTrue(result.isProven(), result.verdict() + "\n" + result.report());
        assertEquals(Route.NU_SCG, result.route(), result.report());
        assertEquals(List.of("IC3/PDR query declined", ROUTE_B + " decided"), listed(result));
        assertTrue(result.attempts().getFirst().reason().startsWith("z3 unavailable ("), result.attempts().toString());
        assertFalse(result.attempts().getFirst().byName());
        assertTrue(result.byName());
        assertAttemptsRules(result);
        assertTrue(result.report().contains(
            "ν-net: the exact Route B decides the query the pipeline left Unknown (NU-050).\n"
                + "=== ν-net Route B: name-aware state-class graph (NU-050) ===\n"), result.report());
    }

    /**
     * [NU-050] AC9 (s28) and [VER-003] AC9: Route B, tried for the pipeline's {@code Unknown},
     * truncates, and the reason gives both, then lists both attempts.
     */
    @Test
    void nu050Ac9BothReasonsWhenRouteBDoesNotDecide() {
        var result = verifierT(SmtProperty.placeBound(A, 1), true).solverEnvironment(NO_Z3).verify();
        String reason = unknownReason(result);
        assertTrue(reason.startsWith("z3 binary not found: /nonexistent/libpetri-z3; install z3 >= 4.8.0 or set "
            + "LIBPETRI_Z3; Route B did not decide: ν name-aware state-class graph truncated at nuMaxClasses=50 "
            + "classes (NU-050, Route B) with a budget place declared; the most tokens in a stored class are on "
            + "'spill' ("), reason);
        assertTrue(reason.endsWith("or raise nuMaxClasses. (NU-050) [attempts: IC3/PDR query declined; " + ROUTE_B
            + " truncated at nuMaxClasses=50]"), reason);
        // The report says what Route B did and ends with the reason, attempts included.
        assertTrue(result.report().contains("ν-net: Route B, tried for the query the pipeline left Unknown, did not "
            + "decide (NU-050): ν name-aware state-class graph truncated at nuMaxClasses=50 classes"), result.report());
        assertTrue(result.report().contains("UNKNOWN: " + reason + "\n"), result.report());
        // The pipeline's route stays.
        assertEquals(Route.UNAVAILABLE, result.route());
        assertEquals(List.of("IC3/PDR query declined", ROUTE_B + " truncated"), listed(result));
        var routeB = result.attempts().get(1);
        assertEquals(new RouteAttempt.Limit("nuMaxClasses", 50), routeB.limit());
        assertEquals("spill", routeB.place());
        assertFalse(result.byName());
        assertAttemptsRules(result);
    }

    /**
     * [NU-050] s27, [VER-006]: under {@code Ignore} the environment places never receive a token, so
     * Route B, tried for the pipeline's {@code Unknown}, proves the bound only vacuously. The
     * {@code Proven} is refused and the {@code Unknown} stays.
     */
    @Test
    void nu050RouteBOnUnknownRefusesAVacuousProofUnderIgnore() {
        var result = verifierTwoMints(twoMints(false), SmtProperty.placeBound(DONE, 0), true, 100_000)
            .environmentMode(EnvironmentAnalysisMode.ignore())
            .solverEnvironment(NO_Z3).verify();
        String reason = unknownReason(result);
        assertTrue(reason.contains("Route B did not decide: environment places present but not modeled "
            + "(mode=ignore); a proof would be vacuous"), reason);
        var routeB = routeBEntries(result);
        assertEquals(1, routeB.size(), result.attempts().toString());
        assertEquals(Outcome.REFUSED, routeB.getFirst().outcome(), result.attempts().toString());
        assertFalse(result.byName());
        assertAttemptsRules(result);
    }

    /**
     * [VER-013], [VER-003]: a coloured fixpoint query the total budget stops keeps reading names
     * exactly on its {@code stopped} entry.
     */
    @Test
    void ver013AColouredQueryTheBudgetStopsKeepsReadingNamesExactly() throws java.io.IOException {
        var dir = java.nio.file.Files.createTempDirectory("libpetri-coloured-stop-");
        var script = dir.resolve("z3");
        java.nio.file.Files.writeString(script, "#!/bin/sh\nif [ \"$1\" = \"--version\" ]; then echo 'Z3 version "
            + "4.16.0 - 64 bit'; exit 0; fi\nexec sleep 30\n");
        java.nio.file.Files.setPosixFilePermissions(script,
            java.nio.file.attribute.PosixFilePermissions.fromString("rwxr-xr-x"));
        try {
            var result = verifierT(SmtProperty.deadlockFree(), true)
                .solverEnvironment(Map.of(Z3Solver.Z3_ENV, script.toString()))
                .totalBudget(Duration.ofMillis(1_500))
                .verify();
            assertEquals("total verification budget of 1500 ms exhausted during IC3/PDR query", unknownReason(result));
            assertEquals(List.of(ROUTE_B + " truncated", "IC3/PDR query stopped"), listed(result));
            var query = result.attempts().get(1);
            assertTrue(query.byName());
            assertEquals(new RouteAttempt.Limit("totalBudgetMs", 1_500), query.limit());
        } finally {
            java.nio.file.Files.deleteIfExists(script);
            java.nio.file.Files.deleteIfExists(dir);
        }
    }

    /**
     * [VER-003] AC9, first case: Route B truncates on a quiescence property, Route A's coloured
     * fixpoint query decides it name-exactly.
     */
    @Test
    void ver003Ac9RouteBTruncatedThenTheColouredQueryDecides() {
        assumeZ3();
        var result = verifierT(SmtProperty.deadlockFree(), true).verify();
        assertTrue(result.isProven(), result.verdict() + "\n" + result.report());
        assertEquals(List.of(ROUTE_B + " truncated", "IC3/PDR query decided"), listed(result));
        var routeB = result.attempts().getFirst();
        assertEquals(new RouteAttempt.Limit("nuMaxClasses", 50), routeB.limit());
        assertEquals("spill", routeB.place());
        assertTrue(result.attempts().get(1).byName());
        assertTrue(result.byName());
        assertAttemptsRules(result);
    }

    /**
     * [VER-003] s12-s16 across the routes: the phases in the order they ran, one {@code decided} on
     * the result's route, {@code byName} only for a name-exact decision.
     */
    @Test
    void ver003AttemptsAreListedInOrderOnEveryRoute() {
        assumeZ3();
        // A plain chain: the enumeration decides after the linear bound hands over.
        var p0 = Place.of("p0", String.class);
        var p1 = Place.of("p1", String.class);
        var chain = StructureOnly.bind(PetriNet.builder("chain").transitions(
            Transition.builder("T").inputs(In.one(p0)).outputs(Out.place(p1)).build()).build());
        java.util.function.Supplier<SmtVerifier> verifier = () -> SmtVerifier.forNet(chain)
            .initialMarking(MarkingState.builder().tokens(p0, 1).build())
            .timeout(Duration.ofSeconds(15));
        var violated = verifier.get().property(SmtProperty.placeBound(p1, 0)).verify();
        assertTrue(violated.isViolated(), violated.report());
        assertEquals(List.of("linear bound unknown", "state-space enumeration decided"), listed(violated));
        assertEquals("counterexample of 1 firing(s)", violated.attempts().get(1).reason());
        assertFalse(violated.byName());
        assertAttemptsRules(violated);

        // The linear bound proves it structurally.
        var structural = verifier.get().property(SmtProperty.placeBound(p1, 1)).verify();
        assertTrue(structural.isProven(), structural.report());
        assertEquals(List.of("linear bound decided"), listed(structural));
        assertEquals(Route.STRUCTURAL, structural.attempts().getFirst().route());
        assertEquals("structural", structural.attempts().getFirst().reason());
        assertAttemptsRules(structural);

        // No enumeration, no linear bound: the state-equation phase decides, and with the flat
        // phases off the fixpoint query does.
        java.util.function.Supplier<SmtVerifier> flat = () -> verifier.get()
            .property(SmtProperty.placeBound(p1, 1)).enumerationMaxClasses(0).linearBound(false);
        var stateEquation = flat.get().verify();
        assertTrue(stateEquation.isProven(), stateEquation.report());
        assertEquals(List.of("state-equation phase decided"), listed(stateEquation));
        assertEquals("state-equation", stateEquation.attempts().getFirst().reason());
        assertAttemptsRules(stateEquation);
        var fixpoint = flat.get().stateEquationPhase(false).firingBound(false).witnessDepth(0).verify();
        assertTrue(fixpoint.isProven(), fixpoint.report());
        assertEquals(List.of("IC3/PDR query decided"), listed(fixpoint));
        assertEquals("IC3/PDR", fixpoint.attempts().getFirst().reason());
        assertFalse(fixpoint.byName());
        assertAttemptsRules(fixpoint);
        // The witness phase hands over at its depth before the fixpoint query decides.
        var witnessed = flat.get().stateEquationPhase(false).firingBound(false).verify();
        assertEquals(List.of("witness phase unknown", "IC3/PDR query decided"), listed(witnessed));
        assertEquals(new RouteAttempt.Limit("witnessDepth", 8), witnessed.attempts().getFirst().limit());
        assertAttemptsRules(witnessed);

        // Route B decides up front on a ν-net without a budget place.
        var net = twoMints(false);
        var routeB = verifierTwoMints(net, SmtProperty.placeBound(DONE, 0), false, 100_000).verify();
        assertTrue(routeB.isProven(), routeB.report());
        assertEquals(List.of(ROUTE_B + " decided"), listed(routeB));
        assertEquals("ν name-partition SCG (NU-050, Route B)", routeB.attempts().getFirst().reason());
        assertTrue(routeB.byName());
        assertAttemptsRules(routeB);

        // With a budget place the name-blind run is handed to Route B, which refutes it.
        var refuted = verifierTwoMints(net, SmtProperty.placeBound(DONE, 0), true, 100_000).verify();
        assertTrue(refuted.isProven(), refuted.report());
        var all = listed(refuted);
        assertEquals(List.of("witness phase refused", ROUTE_B + " decided"), all.subList(all.size() - 2, all.size()));
        assertTrue(refuted.byName());
        assertAttemptsRules(refuted);

        // An Unknown carries no decided attempt and is not name-exact.
        var unknown = verifierT(SmtProperty.nameAligned(A, B), true).verify();
        assertInstanceOf(Verdict.Unknown.class, unknown.verdict());
        assertAttemptsRules(unknown);
    }

    /**
     * [VER-003] s15, [VER-013]: a stopped call keeps the stop reason exactly, its last attempt
     * {@code stopped} at the total budget.
     */
    @Test
    void ver003AStoppedCallKeepsTheStopReason() {
        var result = SmtVerifier.forNet(twoMints(false))
            .initialMarking(MarkingState.builder().tokens(BUDGET, 2).build())
            .mintTransitions("F1", "F2")
            .fragmentMode(FragmentMode.EXTENDED)
            .budgetPlaces(BUDGET)
            .property(SmtProperty.placeBound(DONE, 0))
            .totalBudget(Duration.ZERO)
            .verify();
        assertEquals("total verification budget of 0 ms exhausted during net preparation", unknownReason(result));
        assertEquals(List.of("net preparation stopped"), listed(result));
        var limit = result.attempts().getFirst().limit();
        assertNotNull(limit);
        assertEquals(new RouteAttempt.Limit("totalBudgetMs", 0), limit);
        assertAttemptsRules(result);
    }
}
