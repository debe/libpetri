package org.libpetri.smt;

import org.junit.jupiter.api.DynamicTest;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.TestFactory;
import org.junit.jupiter.api.Timeout;
import org.junit.jupiter.api.condition.EnabledIf;
import org.libpetri.analysis.EnvironmentAnalysisMode;
import org.libpetri.analysis.InFlight;
import org.libpetri.analysis.MarkingState;
import org.libpetri.analysis.RestGuard;
import org.libpetri.analysis.StateClass;
import org.libpetri.analysis.StateClassGraph;
import org.libpetri.core.Arc.In;
import org.libpetri.core.Arc.Out;
import org.libpetri.core.EnvironmentPlace;
import org.libpetri.core.MatchSpec;
import org.libpetri.core.NameId;
import org.libpetri.core.PetriNet;
import org.libpetri.core.Place;
import org.libpetri.core.SubnetDef;
import org.libpetri.core.SubnetVerifyOptions;
import org.libpetri.core.Timing;
import org.libpetri.core.Token;
import org.libpetri.core.Transition;
import org.libpetri.event.EventStore;
import org.libpetri.event.NetEvent;
import org.libpetri.fixtures.StructureOnly;
import org.libpetri.runtime.BitmapNetExecutor;
import org.libpetri.runtime.PetriNetExecutor;
import org.libpetri.runtime.PrecompiledNetExecutor;
import org.libpetri.smt.encoding.NetFlattener;
import org.libpetri.smt.encoding.RestRows;
import org.libpetri.smt.opennet.OpenNetContract;
import org.libpetri.smt.opennet.OpenNetOptions;
import org.libpetri.smt.opennet.OpenNetVerifier;
import org.libpetri.smt.z3.AbstractReplayer;
import org.libpetri.smt.z3.BoundedRun;
import org.libpetri.smt.z3.CertificateChecker;
import org.libpetri.smt.z3.ParikhSearch;
import org.libpetri.verification.VerificationHarness;

import java.time.Duration;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;
import java.util.concurrent.CompletableFuture;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.CountDownLatch;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.atomic.AtomicReference;
import java.util.function.Consumer;
import java.util.function.Predicate;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.*;

/** [VER-026]: what the shared fixtures ({@link RestFixturesTest}) cannot express. */
@Timeout(60)
class RestTransitionsTest {

    static boolean z3Available() {
        return SmtVerifier.z3Available();
    }

    private static Place<String> p(String name) {
        return Place.of(name, String.class);
    }

    private static Transition.Builder t(String name, List<String> in, String... out) {
        var b = Transition.builder(name).inputs(in.stream().map(n -> (In) In.one(p(n))).toArray(In[]::new));
        if (out.length == 1) b.outputs(Out.place(p(out[0])));
        if (out.length > 1) b.outputs(Out.and(List.of(out).stream().map(RestTransitionsTest::p).toArray(Place<?>[]::new)));
        return b;
    }

    private static PetriNet net(Transition.Builder... rows) {
        var b = PetriNet.builder("rest");
        for (var r : rows) b.transition(r.build());
        return StructureOnly.bind(b.build());
    }

    private static MatchSpec match(String... keys) {
        var m = MatchSpec.builder();
        for (var k : keys) m.key(p(k), (String v) -> NameId.of(v));
        return m.build();
    }

    private static MarkingState marking(String... places) {
        var b = MarkingState.builder();
        for (var n : places) b.tokens(p(n), 1);
        return b.build();
    }

    private static SmtVerifier verifier(PetriNet net, MarkingState m0, SmtProperty property) {
        return SmtVerifier.forNet(net).initialMarking(m0).property(property).timeout(Duration.ofSeconds(20));
    }

    private static SmtProperty never(String... places) {
        return SmtProperty.unreachable(List.of(places).stream().map(RestTransitionsTest::p).collect(Collectors.toSet()));
    }

    /** {@code c} outlives the answer, and {@code next} opens the next turn; {@code extra} beside them. */
    private static PetriNet turn(Transition.Builder... extra) {
        var rows = new ArrayList<Transition.Builder>(List.of(
            t("a", List.of("in"), "y", "ans"), t("c", List.of("y")), t("next", List.of("ans"), "in")));
        rows.addAll(List.of(extra));
        return net(rows.toArray(Transition.Builder[]::new));
    }

    private static final SmtProperty Y1 = SmtProperty.placeBound(p("y"), 1);

    /** {@link #turn} that ends: {@code y} beside {@code fin} needs an unguarded {@code next}. */
    private static PetriNet ends() {
        return net(t("a", List.of("in"), "y", "ans"), t("c", List.of("y")), t("next", List.of("ans"), "fin"));
    }

    private static String reason(SmtVerificationResult r) {
        return assertInstanceOf(SmtVerificationResult.Verdict.Unknown.class, r.verdict(), r.report()).reason();
    }

    // ── The option ──────────────────────────────────────────────────────────────────────────

    /** AC2: a call that lists nothing changes nothing. */
    @Test
    void anEmptyListChangesNothing() {
        var plain = verifier(turn(), marking("in"), Y1).linearBound(false).enumerationMaxClasses(20).verify();
        var empty = verifier(turn(), marking("in"), Y1).linearBound(false).enumerationMaxClasses(20)
            .restTransitions(new String[0]).verify();
        assertEquals(plain.report(), empty.report());
        assertEquals(plain.counterexampleTransitions(), empty.counterexampleTransitions());
        assertFalse(plain.report().contains("VER-026"), plain.report());
    }

    @Test
    void accumulatesAndTakesTransitions() {
        var net = turn();
        var next = net.transitions().stream().filter(t -> t.name().equals("next")).findFirst().orElseThrow();
        var v = verifier(net, marking("in"), Y1).restTransitions(next).restTransitions("c");
        assertEquals(Set.of("next", "c"), v.configuredRestTransitions());
        assertTrue(v.verify().report().contains("Rest transitions (VER-026): c, next. "));
    }

    /** AC5: every unknown name, in code-point order, and none of the call is taken. */
    @Test
    void rejectsANameThatIsNotInTheNet() {
        var v = verifier(turn(), marking("in"), Y1);
        var e = assertThrows(IllegalArgumentException.class, () -> v.restTransitions("next", "zz", "nxt", "zz"));
        assertEquals("rest transitions 'nxt', 'zz' not in the net (VER-026)", e.getMessage());
        assertEquals("rest transition 'zz' not in the net (VER-026)",
            assertThrows(IllegalArgumentException.class, () -> v.restTransitions("zz")).getMessage());
        assertEquals(Set.of(), v.configuredRestTransitions());
    }

    /** A step the verifier adds itself is no transition of the caller's net, before a call or after one. */
    @Test
    void rejectsAStepOfTheArrivalsClosure() {
        var v = verifier(turn(t("read", List.of("mail"))), marking("in"), Y1)
            .environmentPlaces(EnvironmentPlace.of(p("mail"))).environmentMode(EnvironmentAnalysisMode.arrivals(1, 1));
        v.verify();
        assertThrows(IllegalArgumentException.class, () -> v.restTransitions("env:arrive[0]:mail"));
    }

    /** A verifier reused after the option changed redoes the in-flight split of [VER-004]. */
    @Test
    void aReusedVerifierReadsTheOptionSetSinceTheLastCall() {
        // `k` resets what `next` writes, so an unlisted `next` is split.
        var net = turn(Transition.builder("k").inputs(In.one(p("abort"))).reset(p("in")));
        var v = verifier(net, marking("in"), Y1).linearBound(false).enumerationMaxClasses(50);
        var before = v.verify();
        assertTrue(before.report().contains("In-flight actions (VER-004)"), before.report());
        assertTrue(before.isViolated(), before.report());
        var after = v.restTransitions("next").verify();
        assertFalse(after.report().contains("In-flight actions (VER-004)"), after.report());
        assertTrue(after.isProven(), after.report());
    }

    /** The arrival steps of one call are not read by a later one that closes nothing. */
    @Test
    void aReusedVerifierForgetsTheArrivalsClosure() {
        var v = verifier(turn(t("read", List.of("mail"))), marking("in"), SmtProperty.deadlockFree())
            .restTransitions("next")
            .environmentPlaces(EnvironmentPlace.of(p("mail"))).environmentMode(EnvironmentAnalysisMode.arrivals(1));
        assertFalse(v.verify().report().contains("Stubborn-set reduction"));
        var closed = v.environmentMode(EnvironmentAnalysisMode.arrivals(0)).verify();
        assertTrue(closed.report().contains("Stubborn-set reduction (VER-024): on"), closed.report());
        assertTrue(closed.isProven(), closed.report());
    }

    /** An arrival is one step of the environment, so no completion of one could hold the host back. */
    @Test
    void anArrivalIsNeverSplit() {
        var r = verifier(turn(Transition.builder("k").inputs(In.one(p("abort"))).reset(p("mail"))), marking("in"), Y1)
            .restTransitions("next").linearBound(false)
            .environmentPlaces(EnvironmentPlace.of(p("mail"))).environmentMode(EnvironmentAnalysisMode.arrivals(1))
            .verify();
        assertTrue(r.isProven(), r.report());
        assertFalse(r.report().contains("In-flight actions (VER-004)"), r.report());
    }

    // ── Refusals (AC5) ──────────────────────────────────────────────────────────────────────

    private record Refused(PetriNet net, List<String> listed, String transition, String why) {}

    private static List<Refused> refusals() {
        var ms5 = Duration.ofMillis(5);
        var out = new ArrayList<Refused>();
        out.add(new Refused(turn(t("join", List.of("k1", "k2")).match(match("k1", "k2"))),
            List.of("next", "join"), "join", "is a ν-join"));
        Map.of("delayed", Timing.delayed(ms5), "exact", Timing.exact(ms5), "deadline", Timing.deadline(ms5),
            "window", Timing.window(Duration.ofMillis(1), ms5)).forEach((type, timing) ->
            out.add(new Refused(turn(t("later", List.of("ans"), "in").timing(timing)),
                List.of("next", "later"), "later", "has " + type + " timing; a step of the host")));
        out.add(new Refused(
            turn(t("due", List.of("y")).timing(Timing.deadline(ms5)), t("later", List.of("ans")).timing(Timing.delayed(ms5))),
            List.of("next", "later"), "later", "has delayed timing"));
        out.add(new Refused(turn(t("due", List.of("y")).timing(Timing.deadline(ms5))),
            List.of("next"), "due", "has deadline timing and rest transitions are listed"));
        out.add(new Refused(turn(t("due", List.of("y")).timing(Timing.window(Duration.ofMillis(1), ms5))),
            List.of("next"), "due", "has window timing and rest transitions are listed"));
        return out;
    }

    /** No route answers and no script is returned, whatever {@code assumeNoReaping} says. */
    @TestFactory
    List<DynamicTest> refusesOnEveryRouteAndSendsNoScript() {
        var tests = new ArrayList<DynamicTest>();
        for (var c : refusals()) {
            for (boolean strict : new boolean[] {false, true}) {
                tests.add(DynamicTest.dynamicTest(c.transition() + " " + c.why() + " " + strict, () -> {
                    Consumer<SmtVerifier> set = v -> v.restTransitions(c.listed().toArray(String[]::new)).assumeNoReaping(strict);
                    var v = verifier(c.net(), marking("in"), Y1);
                    set.accept(v);
                    var r = v.verify();
                    String named = "transition '" + c.transition() + "' " + c.why();
                    assertTrue(reason(r).contains(named), reason(r));
                    assertEquals(SmtVerificationResult.Route.UNAVAILABLE, r.route());
                    assertEquals(1, r.attempts().size());
                    assertEquals(RouteAttempt.Outcome.REFUSED, r.attempts().getFirst().outcome());
                    assertEquals(c.transition(), r.attempts().getFirst().transition());
                    var fresh = verifier(c.net(), marking("in"), Y1);
                    set.accept(fresh);
                    var e = assertThrows(IllegalStateException.class, fresh::encodeScripts);
                    assertTrue(e.getMessage().contains(named), e.getMessage());
                }));
            }
        }
        return tests;
    }

    @Test
    void anOpenNetContractRejectsTheOption() {
        var contract = OpenNetContract.builder().arrive(1, p("in")).expect("out", 1, p("fin")).build();
        var listed = assertThrows(IllegalArgumentException.class, () -> OpenNetVerifier.verifyOpenNet(ends(), contract,
            OpenNetOptions.DEFAULT.withConfigureSmt(v -> v.restTransitions("next"))));
        assertTrue(listed.getMessage().contains("open-net contract (VER-022, VER-026)"), listed.getMessage());
        var unknown = assertThrows(IllegalArgumentException.class, () -> OpenNetVerifier.verifyOpenNet(ends(), contract,
            OpenNetOptions.DEFAULT.withConfigureSmt(v -> v.restTransitions("nope"))));
        assertTrue(unknown.getMessage().contains("'nope' not in the net"), unknown.getMessage());
    }

    // ── The state-space cache (AC7) ─────────────────────────────────────────────────────────

    @Test
    void aCachedGraphIsNeverSharedBetweenListsOfRestTransitions() {
        var net = turn();
        var m0 = marking("in");
        var cache = new StateSpaceCache();
        java.util.function.Function<String[], SmtVerificationResult> ask = listed -> verifier(net, m0, Y1)
            .linearBound(false).enumerationMaxClasses(20).stateSpaceCache(cache).restTransitions(listed).verify();
        assertTrue(ask.apply(new String[] {"next"}).isProven());
        assertTrue(ask.apply(new String[0]).isViolated());
        assertEquals(2, cache.buildsForTesting());
        var again = ask.apply(new String[] {"next"});
        assertTrue(again.isProven());
        assertTrue(again.report().contains("reused cached state space"), again.report());
        assertTrue(ask.apply(new String[] {"c"}).isViolated());
        assertEquals(3, cache.buildsForTesting());
    }

    @Test
    void keepsGraphsApartThatDifferOnlyInTheirArrivalSteps() {
        var net = ends();
        var m0 = marking("in");
        var cache = new StateSpaceCache();
        java.util.function.Function<Set<String>, Boolean> fromCache = steps -> {
            var rest = new RestGuard(Set.of("next"), steps);
            return cache.lookup(net, List.of(), m0, 1_000, false, rest,
                budget -> StateClassGraph.buildAtRest(net, m0, budget, false, rest)).fromCache();
        };
        assertFalse(fromCache.apply(Set.of()));
        assertFalse(fromCache.apply(Set.of("c")));
        assertTrue(fromCache.apply(Set.of()));
        assertEquals(2, cache.buildsForTesting());
    }

    /** Two lists are two keys even where their hash codes meet, as those of "Aa" and "BB" do. */
    @Test
    void keepsGraphsApartWhoseListsHashAlike() {
        var net = net(t("Aa", List.of("p")), t("BB", List.of("p")));
        var cache = new StateSpaceCache();
        for (String listed : List.of("Aa", "BB")) {
            var rest = new RestGuard(Set.of(listed), Set.of());
            assertFalse(cache.lookup(net, List.of(), marking("p"), 1_000, false, rest,
                budget -> StateClassGraph.buildAtRest(net, marking("p"), budget, false, rest)).fromCache());
        }
    }

    /** AC12 on a graph another query built, and not on one only read as a prefix. */
    @Test
    void namesANeverFiredTransitionFromACachedGraph() {
        var net = turn(t("tick", List.of("clock"), "clock"));
        var m0 = marking("in", "clock");
        var cache = new StateSpaceCache();
        String note = "the closed graph never fires the rest transition 'next'";
        for (int i = 0; i < 2; i++) {
            var r = verifier(net, m0, Y1).linearBound(false).stateSpaceCache(cache).restTransitions("next").verify();
            assertEquals(i == 1, r.report().contains("reused cached state space"), r.report());
            assertTrue(r.report().contains(note), r.report());
        }
        var prefix = verifier(net, m0, never("y")).linearBound(false).stateSpaceCache(cache).restTransitions("next")
            .enumerationMaxClasses(1).verify();
        assertTrue(prefix.isViolated(), prefix.report());
        assertTrue(prefix.report().contains("explored prefix"), prefix.report());
        assertFalse(prefix.report().contains("never fires"), prefix.report());
    }

    // ── Transitions that share a name (CORE-021) ────────────────────────────────────────────

    /** Two transitions {@code w}, and a listed {@code next} beside them. */
    private static PetriNet twins() {
        return net(t("w", List.of("p")), t("w", List.of("q")), t("next", List.of("r"), "z"));
    }

    @Test
    void eachOfTwoTransitionsWithOneNameBlocks() {
        for (String held : List.of("p", "q")) {
            var r = verifier(twins(), marking(held, "r"), never(held, "z")).linearBound(false)
                .restTransitions("next").verify();
            assertEquals(SmtVerificationResult.Route.ENUMERATION, r.route());
            assertTrue(r.isProven(), r.report());
        }
        var flat = NetFlattener.flatten(twins(), Set.of(), EnvironmentAnalysisMode.ignore());
        var rows = RestRows.of(new RestGuard(Set.of("next"), Set.of()), flat);
        assertEquals(2, rows.blockingRows(false).size());
    }

    /** The rows of one transition share its enabling arcs, and a join blocks only where names are read. */
    @Test
    void readsOneRowPerBlockingTransitionAndAJoinOnlyByName() {
        var branches = Transition.builder("x").inputs(In.one(p("p"))).outputs(Out.xor(p("u"), p("v")));
        var net = net(branches, t("j", List.of("k1", "k2")).match(match("k1", "k2")), t("n", List.of("r")),
            t("in", List.of(), "p"));
        var flat = NetFlattener.flatten(net, Set.of(), EnvironmentAnalysisMode.ignore());
        var rows = RestRows.of(new RestGuard(Set.of("n"), Set.of("in")), flat);
        var names = flat.transitions();
        assertEquals(List.of("x"), rows.blockingRows(false).stream().map(i -> names.get(i).source().name()).toList());
        assertEquals(List.of("x", "j"), rows.blockingRows(true).stream().map(i -> names.get(i).source().name()).toList());
        assertEquals(List.of("n"), rows.rows(RestRows.Role.LISTED).stream().map(i -> names.get(i).name()).toList());
        assertEquals(List.of("in"), rows.rows(RestRows.Role.FREE).stream().map(i -> names.get(i).name()).toList());
    }

    /** An unlisted transition named like the flat row of a listed branch still blocks. */
    @Test
    @EnabledIf("z3Available")
    void theRoleComesFromTheSourceNotFromTheFlatName() {
        var net = net(
            Transition.builder("n").inputs(In.one(p("r"))).outputs(Out.xor(p("z"), p("z2"))),
            t("n_b0", List.of("q")));
        for (int budget : new int[] {0, 100}) {
            var r = verifier(net, marking("q", "r"), never("q", "z")).restTransitions("n")
                .linearBound(false).enumerationMaxClasses(budget).verify();
            assertTrue(r.isProven(), r.report());
        }
    }

    // ── The flat net ────────────────────────────────────────────────────────────────────────

    @Test
    void theReplayAndTheSearchesStepAListedRowOnlyAtRest() {
        // A second turn needs `c` before `next`.
        var net = net(t("a", List.of("in"), "y", "ans", "turns"), t("c", List.of("y")), t("next", List.of("ans"), "in"));
        var flat = NetFlattener.flatten(net, Set.of(), EnvironmentAnalysisMode.ignore());
        var rest = RestRows.of(new RestGuard(Set.of("next"), Set.of()), flat);
        int[] m0 = AbstractReplayer.toVector(flat, marking("in"));
        int turns = flat.indexOf(p("turns"));
        Predicate<int[]> twoTurns = m -> m[turns] > 1;
        var row = flat.transitions().stream().map(ft -> ft.name()).toList();
        var early = List.of(row.indexOf("a"), row.indexOf("next"), row.indexOf("a"));
        var kept = List.of(row.indexOf("a"), row.indexOf("c"), row.indexOf("next"), row.indexOf("a"));

        assertNotNull(BoundedRun.replayRun(flat, m0, early, twoTurns));
        assertNull(BoundedRun.replayRun(flat, m0, early, twoTurns, rest));
        assertEquals(4, BoundedRun.replayRun(flat, m0, kept, twoTurns, rest).steps().size());
        // Without the guard the trim drops `c`; with it `c` is what lets `next` fire.
        assertEquals(early, BoundedRun.trimRun(flat, m0, kept, twoTurns));
        assertEquals(kept, BoundedRun.trimRun(flat, m0, kept, twoTurns, rest));

        for (int c = 0; c <= 1; c++) {
            long[] counts = new long[row.size()];
            counts[row.indexOf("a")] = 2;
            counts[row.indexOf("c")] = c;
            counts[row.indexOf("next")] = 1;
            var found = ParikhSearch.searchWithinCounts(flat, m0, counts, twoTurns, 1_000, rest);
            assertEquals(c == 0, found instanceof ParikhSearch.WitnessOutcome.None);
            assertEquals(c == 1, found instanceof ParikhSearch.WitnessOutcome.Found);
        }

        var ends = NetFlattener.flatten(ends(), Set.of(), EnvironmentAnalysisMode.ignore());
        var endsRest = RestRows.of(new RestGuard(Set.of("next"), Set.of()), ends);
        var decoded = Set.of(marking("in"), marking("y", "ans"), marking("y", "fin"));
        java.util.function.Function<RestRows, AbstractReplayer.ReplayOutcome> replay = r -> AbstractReplayer.replay(
            ends, marking("in"), decoded, never("y", "fin"), Set.of(), List.of(), 3, 1_000, r);
        assertInstanceOf(AbstractReplayer.ReplayOutcome.Confirmed.class, replay.apply(RestRows.NONE));
        assertInstanceOf(AbstractReplayer.ReplayOutcome.NoChain.class, replay.apply(endsRest));
    }

    /** The guard names every listed row, and none is written where no transition blocks. */
    @Test
    void aBoundedRunCarriesOneGuardPerStep() {
        java.util.function.BiFunction<PetriNet, RestRows, String> encode = (net, rest) -> BoundedRun.encodeBoundedRun(
            NetFlattener.flatten(net, Set.of(), EnvironmentAnalysisMode.ignore()), new int[net.places().size()],
            never("z"), List.of(), List.of(), 1, rest);
        var net = net(t("w", List.of("p")), t("n1", List.of("q"), "z"), t("n2", List.of("r"), "z"));
        var flat = NetFlattener.flatten(net, Set.of(), EnvironmentAnalysisMode.ignore());
        var rest = RestRows.of(new RestGuard(Set.of("n1", "n2"), Set.of()), flat);
        assertTrue(encode.apply(net, rest).contains("(assert (=> (or (= s0 1) (= s0 2)) "), encode.apply(net, rest));

        var alone = net(t("n1", List.of("q"), "z"));
        var aloneRest = RestRows.of(new RestGuard(Set.of("n1"), Set.of()),
            NetFlattener.flatten(alone, Set.of(), EnvironmentAnalysisMode.ignore()));
        assertEquals(encode.apply(alone, RestRows.NONE), encode.apply(alone, aloneRest));
    }

    /** The replay of a fixpoint counterexample steps under the guard too. */
    @Test
    @EnabledIf("z3Available")
    void aFixpointCounterexampleIsReplayedUnderTheGuard() {
        var net = net(t("a", List.of("in"), "y", "ans", "turns"), t("c", List.of("y")), t("next", List.of("ans"), "in"));
        // The states of the run that opens the second turn before `c`.
        var early = Set.of(marking("in"), marking("y", "ans", "turns"), marking("in", "y", "turns"),
            MarkingState.builder().tokens(p("y"), 2).tokens(p("ans"), 1).tokens(p("turns"), 2).build());
        java.util.function.Function<String[], SmtVerificationResult> ask = listed ->
            verifier(net, marking("in"), SmtProperty.placeBound(p("turns"), 1)).restTransitions(listed)
                .linearBound(false).enumerationMaxClasses(0).stateEquationPhase(false).firingBound(false)
                .witnessDepth(0).replayStateSetOverride(early).verify();
        assertEquals(List.of("a", "next", "a"), ask.apply(new String[0]).counterexampleTransitions());
        var guarded = ask.apply(new String[] {"next"});
        assertTrue(guarded.isViolated(), guarded.report());
        assertNotEquals(List.of("a", "next", "a"), guarded.counterexampleTransitions());
    }

    /** The certificate of the state equation is checked against the guarded step relation. */
    @Test
    @EnabledIf("z3Available")
    void theStateEquationCertificateIsCheckedUnderTheGuard() {
        var seen = new ArrayList<Boolean>();
        var net = net(t("u", List.of("p"), "q"), t("next", List.of("r"), "z"));
        var r = verifier(net, marking("p", "r"), SmtProperty.placeBound(p("q"), 1)).restTransitions("next")
            .linearBound(false).enumerationMaxClasses(0)
            .certificateChecker((cert, flat, m0, property, sinks, invariants, z3, timeout, conditional, equation, rest) -> {
                if (equation) seen.add(rest.isEmpty());
                return CertificateChecker.check(
                    cert, flat, m0, property, sinks, invariants, z3, timeout, conditional, equation, rest);
            }).verify();
        assertTrue(r.report().contains("Certificate check: PASSED"), r.report());
        assertEquals(List.of(false), seen);
    }

    // ── The ν routes ────────────────────────────────────────────────────────────────────────

    private static PetriNet join(Transition.Builder... extra) {
        var rows = new ArrayList<Transition.Builder>(List.of(t("mintA", List.of("p"), "a"),
            t("mintB", List.of("q"), "b"), t("join", List.of("a", "b"), "done").match(match("a", "b"))));
        rows.addAll(List.of(extra));
        return net(rows.toArray(Transition.Builder[]::new));
    }

    /** Route A never reads the write of a listed transition as a mint, declared or not. */
    @Test
    void aListedColouredWriteKeepsTheNetOffRouteA() {
        java.util.function.Function<String[], SmtVerifier> with = listed ->
            verifier(join(t("next", List.of("answer"), "a")), marking("p", "q", "answer"), never("done"))
                .budgetPlaces(p("p"), p("q"), p("answer")).mintTransitions("mintA", "mintB", "next")
                .restTransitions(listed);
        assertTrue(with.apply(new String[0]).encodeScripts().coloured());
        assertFalse(with.apply(new String[] {"next"}).encodeScripts().coloured());
    }

    /** The coloured write is named before an environment place Route B could not read. */
    @Test
    void aListedColouredWriteIsNamedBeforeAnEnvironmentTest() {
        var r = verifier(join(t("next", List.of("answer"), "a"), t("start", List.of("once", "mail"))),
                marking("p", "q", "answer", "once"), SmtProperty.nameAligned(List.of(p("a"))))
            .mintTransitions("mintA", "mintB", "next").restTransitions("next")
            .environmentPlaces(EnvironmentPlace.of(p("mail"))).environmentMode(EnvironmentAnalysisMode.alwaysAvailable())
            .verify();
        assertTrue(reason(r).contains("rest transition 'next' writes the coloured place 'a'"), reason(r));
        assertEquals("next", r.attempts().getLast().transition());
    }

    /** Each arc that tests an environment place counts; Route B refuses an inhibitor before this one. */
    @Test
    void namesTheUnlistedTransitionThatTestsAnEnvironmentPlace() {
        for (var arc : List.of(t("start", List.of("mail")), t("start", List.of("once")).read(p("mail")),
                t("start", List.of("once")).inhibitor(p("mail")))) {
            var why = RestTransitions.environmentTest(turn(arc), Set.of("next"),
                Set.of(EnvironmentPlace.of(p("mail"))), EnvironmentAnalysisMode.alwaysAvailable());
            assertTrue(why.startsWith("environment place 'mail' is tested by the unlisted transition 'start'"), why);
        }
    }

    /** Where a coloured place starts marked Route B builds no graph, so the pipeline still answers. */
    @Test
    @EnabledIf("z3Available")
    void anEnvironmentTestDoesNotStopThePipelineWhereRouteBBuildsNothing() {
        var r = verifier(join(t("next", List.of("answer"), "z"), t("start", List.of("once", "mail"), "x")),
                marking("a", "answer", "once"), SmtProperty.placeBound(p("x"), 1))
            .budgetPlaces(p("p"), p("q")).restTransitions("next")
            .environmentPlaces(EnvironmentPlace.of(p("mail"))).environmentMode(EnvironmentAnalysisMode.alwaysAvailable())
            .verify();
        assertTrue(r.isProven(), r.report());
    }

    /** The phase whose run is withheld says why, beside the entry of Route B ([VER-003]). */
    @Test
    @EnabledIf("z3Available")
    void theWithheldPhaseNamesTheRestTransition() {
        var r = verifier(join(t("next", List.of("answer"), "z")), marking("a", "b", "answer"), never("z", "a"))
            .restTransitions("next").budgetPlaces(p("p")).linearBound(false).verify();
        assertTrue(r.attempts().stream().anyMatch(a -> a.reason() != null
            && a.reason().startsWith("the name-blind counterexample fires the rest transition 'next' at a marking")
            && a.reason().endsWith("; handed to Route B (NU-050)")), r.attempts().toString());
    }

    /** NU-052: a listed transition neither prunes nor is pruned, so it asks for no split. */
    @Test
    void aListedTransitionTakesNoPartInTheConflictDemand() {
        var net = net(t("next", List.of("answer"), "z").priority(5), t("stop", List.of("answer"), "s"));
        assertEquals(Set.of("next"), InFlight.conflictDemand(net).forced());
        assertEquals(Set.of(), InFlight.conflictDemand(net, Set.of("next")).forced());
        assertEquals(Set.of(), InFlight.conflictDemand(net, Set.of("stop")).forced());
    }

    // ── The premise on the host (AC3) ───────────────────────────────────────────────────────

    private static Transition.Builder[] premise() {
        return new Transition.Builder[] {
            t("u", List.of("p"), "q"),
            // Pre-empts `v`, so a run with `s` there while `q` is marked takes it.
            t("w", List.of("q", "s"), "bad").priority(1),
            t("v", List.of("q"), "t"),
        };
    }

    /** Every marking the guarded net reaches from one token in {@code p} and {@code r}. */
    private static Set<Map<String, Integer>> verifiedMarkings() {
        var rows = new ArrayList<>(List.of(premise()));
        rows.add(t("next", List.of("r"), "s"));
        var graph = StateClassGraph.buildAtRest(net(rows.toArray(Transition.Builder[]::new)), marking("p", "r"), 100,
            false, new RestGuard(Set.of("next"), Set.of()));
        assertTrue(graph.isComplete());
        return graph.stateClasses().stream().map(StateClass::marking).map(m -> {
            var out = new TreeMap<String, Integer>();
            m.placesWithTokens().forEach(q -> out.put(q.name(), m.tokens(q)));
            return (Map<String, Integer>) out;
        }).collect(Collectors.toSet());
    }

    private interface MakeExecutor {
        PetriNetExecutor make(PetriNet net, Map<Place<?>, List<Token<?>>> m0, EnvironmentPlace<?> arrives, EventStore store);
    }

    /**
     * Runs the premise net without {@code next}, whose step the host takes: at rest, or while the
     * action of {@code u} runs. Returns the marking after each step, the host's token in {@code r}
     * included.
     */
    private static List<Map<String, Integer>> host(MakeExecutor make, boolean atRest) throws Exception {
        var gate = new CompletableFuture<Void>();
        var started = new CountDownLatch(1);
        var completed = new ConcurrentHashMap<>(
            Map.of("u", new CountDownLatch(1), "v", new CountDownLatch(1), "w", new CountDownLatch(1)));
        var net = net(premise()).bindActions(name -> ctx -> {
            if (name.equals("u")) {
                started.countDown();
                return gate.thenRun(() -> ctx.output(p("q"), "x"));
            }
            ctx.output(p(name.equals("w") ? "bad" : "t"), "x");
            return CompletableFuture.completedFuture(null);
        });
        var seen = java.util.Collections.synchronizedList(new ArrayList<Map<String, Integer>>());
        var executor = new AtomicReference<PetriNetExecutor>();
        var taken = new java.util.concurrent.atomic.AtomicBoolean();
        Runnable record = () -> {
            var m = new TreeMap<String, Integer>();
            executor.get().snapshot().marking().forEach((place, tokens) -> {
                if (!tokens.isEmpty()) m.put(place, tokens.size());
            });
            if (!taken.get()) m.put("r", 1);
            seen.add(m);
        };
        var store = new EventStore() {
            @Override
            public void append(NetEvent event) {
                if (event instanceof NetEvent.TransitionCompleted done) {
                    record.run();
                    completed.get(done.transitionName()).countDown();
                }
            }

            @Override
            public List<NetEvent> events() {
                return List.of();
            }

            @Override
            public int size() {
                return 0;
            }

            @Override
            public boolean isEmpty() {
                return true;
            }
        };
        var arrives = EnvironmentPlace.of(p("s"));
        try (var running = make.make(net, Map.of(p("p"), List.of(Token.of("x"))), arrives, store)) {
            executor.set(running);
            var run = CompletableFuture.supplyAsync(running::run);
            if (atRest) {
                gate.complete(null);
                assertTrue(completed.get("v").await(20, TimeUnit.SECONDS));
                assertFalse(running.snapshot().actionInFlight());
            } else {
                assertTrue(started.await(20, TimeUnit.SECONDS));
                assertTrue(running.snapshot().actionInFlight());
            }
            taken.set(true);
            assertTrue(running.inject(arrives, Token.of("x")).get(20, TimeUnit.SECONDS));
            if (atRest) {
                record.run();
            } else {
                gate.complete(null);
                assertTrue(completed.get("w").await(20, TimeUnit.SECONDS));
            }
            running.drain();
            run.get(20, TimeUnit.SECONDS);
        }
        return List.copyOf(seen);
    }

    /** At rest every marking is one the verified net reaches; with an action in flight, not. */
    @TestFactory
    List<DynamicTest> theVerdictSpeaksForAHostThatKeepsThePremise() {
        Map<String, MakeExecutor> executors = Map.of(
            "bitmap", (net, m0, arrives, store) ->
                BitmapNetExecutor.builder(net, m0).environmentPlaces(arrives).eventStore(store).build(),
            "precompiled", (net, m0, arrives, store) ->
                PrecompiledNetExecutor.builder(net, m0).environmentPlaces(arrives).eventStore(store).build());
        return executors.entrySet().stream().map(e -> DynamicTest.dynamicTest(e.getKey(), () -> {
            var verified = verifiedMarkings();
            var kept = host(e.getValue(), true);
            assertEquals(List.of(Map.of("q", 1, "r", 1), Map.of("t", 1, "r", 1), Map.of("s", 1, "t", 1)), kept);
            assertTrue(verified.containsAll(kept), verified + " lacks one of " + kept);
            var early = host(e.getValue(), false);
            assertEquals(Map.of("bad", 1), early.getLast());
            assertFalse(verified.contains(early.getLast()), verified.toString());
        })).toList();
    }

    // ── SubnetDef.verify (MOD-051) ──────────────────────────────────────────────────────────

    @Test
    void aSubnetVerificationTakesTheNamesOfTheNetItBuilds() {
        var b = SubnetDef.builder("turn").inputPort("in", p("in"));
        turn().transitions().forEach(b::transition);
        var property = SmtProperty.placeBound(p("sut/y"), 1);
        var result = b.build().verify(
            VerificationHarness.builder().input("in", () -> Token.of("x")).property(property).build(),
            SubnetVerifyOptions.DEFAULT.withEnvironmentMode(EnvironmentAnalysisMode.arrivals(1))
                .withConfigure((v, _) -> v.restTransitions("sut/next").linearBound(false)));
        var r = result.perProperty().get(property);
        assertTrue(r.isProven(), r.report());
        assertTrue(r.report().contains("Rest transitions (VER-026): sut/next. "), r.report());
    }
}
