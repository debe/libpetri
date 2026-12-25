package org.libpetri.smt;

import com.fasterxml.jackson.databind.JsonNode;
import com.fasterxml.jackson.databind.ObjectMapper;
import org.junit.jupiter.api.DynamicTest;
import org.junit.jupiter.api.TestFactory;
import org.libpetri.analysis.EnvironmentAnalysisMode;
import org.libpetri.analysis.FragmentMode;
import org.libpetri.analysis.PrioritySemantics;
import org.libpetri.core.Arc.In;
import org.libpetri.core.Arc.Out;
import org.libpetri.core.EnvironmentPlace;
import org.libpetri.core.MatchSpec;
import org.libpetri.core.NameId;
import org.libpetri.core.PetriNet;
import org.libpetri.core.Place;
import org.libpetri.core.Timing;
import org.libpetri.core.Transition;
import org.libpetri.fixtures.StructureOnly;

import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.time.Duration;
import java.util.ArrayList;
import java.util.List;
import java.util.Locale;
import java.util.Objects;
import java.util.Set;
import java.util.function.Predicate;
import java.util.regex.Pattern;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.*;
import static org.junit.jupiter.api.Assumptions.assumeTrue;

/**
 * The shared [VER-026] fixtures ({@code spec/verification-fixtures/rest-fixtures.json}; its
 * {@code $comment} is the schema): every language answers them alike, and the ones marked
 * {@code scripts} send the same solver text.
 */
class RestFixturesTest {

    private static final Pattern CLASSES = Pattern.compile("tate classes: (\\d+)");

    /** Every field this runner reads. One it does not know fails the fixture. */
    private static final Set<String> FIELDS = Set.of(
        "id", "transitions", "marking", "property", "restTransitions", "environmentPlaces", "environmentMode",
        "mintTransitions", "scripts", "expected", "linearBound", "enumerationMaxClasses", "stateEquationPhase",
        "stateEquation", "firingBound", "witnessDepth", "partialOrderReduction", "assumeNoReaping", "assumeAtomicFiring", "nuMaxClasses",
        "timedCounterexampleCheck", "fragmentMode", "prioritySemantics", "sinkPlaces", "budgetPlaces",
        "carrierPlaces");
    private static final Set<String> EXPECTED_FIELDS = Set.of(
        "verdict", "route", "classes", "trace", "confirmed", "timing", "reasonContains", "attemptTransition", "report");
    private static final Set<String> ROW_FIELDS = Set.of(
        "name", "in", "out", "match", "read", "inhibit", "reset", "timing", "priority");

    private static Path file() {
        return VerdictParityTest.locateFixtures().resolveSibling("rest-fixtures.json");
    }

    private static List<JsonNode> fixtures(Predicate<JsonNode> keep) throws IOException {
        var out = new ArrayList<JsonNode>();
        for (JsonNode f : new ObjectMapper().readTree(Files.readString(file())).get("fixtures")) {
            if (keep.test(f)) out.add(f);
        }
        assertFalse(out.isEmpty(), "no such fixture in " + file());
        return out;
    }

    @TestFactory
    List<DynamicTest> verdicts() throws IOException {
        return fixtures(_ -> true).stream()
            .map(f -> DynamicTest.dynamicTest(f.get("id").asText(), () -> check(f)))
            .toList();
    }

    /** [VER-013] AC1: the goldens are written by Rust and only read here. */
    @TestFactory
    List<DynamicTest> scriptParity() throws IOException {
        return fixtures(f -> f.path("scripts").asBoolean()).stream()
            .map(f -> DynamicTest.dynamicTest(f.get("id").asText(), () -> {
                String id = f.get("id").asText();
                Path dir = file().resolveSibling("scripts").resolve(id);
                assertTrue(Files.isRegularFile(dir.resolve("horn.smt2")), "no golden under " + dir);
                var scripts = verifierOf(f).encodeScripts();
                SmtScriptParityTest.compare(id, dir.resolve("horn.smt2"), scripts.horn());
                SmtScriptParityTest.compare(id, dir.resolve("certificate.smt2"), scripts.certificate());
                SmtScriptParityTest.compare(id, dir.resolve("bound.smt2"), scripts.bound());
                SmtScriptParityTest.compare(id, dir.resolve("state-equation.smt2"), scripts.stateEquation());
                SmtScriptParityTest.compare(id, dir.resolve("witness.smt2"), scripts.witness());
            }))
            .toList();
    }

    private static void check(JsonNode f) {
        assumeTrue(SmtVerifier.z3Available(), "no z3 executable");
        assertKnown(f, FIELDS);
        JsonNode e = f.get("expected");
        assertKnown(e, EXPECTED_FIELDS);
        var r = verifierOf(f).verify();
        String verdict = switch (r.verdict()) {
            case SmtVerificationResult.Verdict.Proven _ -> "proven";
            case SmtVerificationResult.Verdict.Violated _ -> "violated";
            case SmtVerificationResult.Verdict.Unknown _ -> "unknown";
        };
        assertEquals(e.get("verdict").asText(), verdict, r.report());
        assertEquals(e.get("route").asText(), kebab(r.route()), r.report());
        if (e.has("classes")) {
            var m = CLASSES.matcher(r.report());
            assertTrue(m.find(), r.report());
            assertEquals(e.get("classes").asInt(), Integer.parseInt(m.group(1)), r.report());
        }
        if (e.has("trace")) {
            assertEquals(strings(e.get("trace")), r.counterexampleTransitions(), r.report());
        }
        if (e.has("confirmed")) {
            assertEquals(e.get("confirmed").isNull() ? null : e.get("confirmed").asBoolean(),
                r.counterexampleConfirmed(), r.report());
        }
        if (e.has("timing")) {
            assertEquals(e.get("timing").asText(), kebab(r.counterexampleTiming()), r.report());
        }
        if (e.has("reasonContains")) {
            var reason = ((SmtVerificationResult.Verdict.Unknown) r.verdict()).reason();
            assertTrue(reason.contains(e.get("reasonContains").asText()), reason);
        }
        // A phase that sent its runs without the guard would get back one the guarded replay rejects.
        assertEquals(List.of(), r.attempts().stream()
            .filter(a -> a.toString().contains("did not replay under the exact semantics")).toList(), r.report());
        assertEquals(e.path("attemptTransition").asText(null),
            r.attempts().stream().map(RouteAttempt::transition).filter(Objects::nonNull).findFirst().orElse(null),
            r.report());
        assertEquals(strings(e.get("report")),
            r.report().lines().filter(l -> l.contains("VER-026")).toList(), r.report());
    }

    private static void assertKnown(JsonNode node, Set<String> known) {
        assertEquals(Set.of(), node.properties().stream().map(java.util.Map.Entry::getKey)
            .filter(k -> !known.contains(k)).collect(Collectors.toSet()), "fields this runner does not know");
    }

    private static String kebab(Enum<?> e) {
        return e.name().toLowerCase(Locale.ROOT).replace('_', '-');
    }

    private static List<String> strings(JsonNode array) {
        var out = new ArrayList<String>();
        if (array != null) array.forEach(n -> out.add(n.asText()));
        return out;
    }

    static Place<String> p(String name) {
        return Place.of(name, String.class);
    }

    /** A place a property names. The sources of the arrivals closure have their own token type ([VER-006]). */
    static Place<?> named(String name) {
        return name.startsWith("env:") ? Place.of(name, Object.class) : p(name);
    }

    private static Place<?>[] places(JsonNode names) {
        return strings(names).stream().map(RestFixturesTest::p).toArray(Place<?>[]::new);
    }

    private static PetriNet netOf(JsonNode f) {
        var b = PetriNet.builder(f.get("id").asText());
        for (JsonNode row : f.get("transitions")) {
            assertKnown(row, ROW_FIELDS);
            b.transition(transition(row));
        }
        return StructureOnly.bind(b.build());
    }

    private static Transition transition(JsonNode row) {
        var t = Transition.builder(row.get("name").asText());
        var ins = strings(row.get("in"));
        int each = row.path("match").asInt(1);
        t.inputs(ins.stream().map(n -> (In) (each > 1 ? In.exactly(each, p(n)) : In.one(p(n)))).toArray(In[]::new));
        if (row.has("match")) {
            var match = MatchSpec.builder();
            ins.forEach(n -> match.key(p(n), (String v) -> NameId.of(v)));
            t.match(match.build());
        }
        var outs = places(row.get("out"));
        if (outs.length > 0) t.outputs(outs.length == 1 ? Out.place(outs[0]) : Out.and(outs));
        strings(row.get("read")).forEach(n -> t.read(p(n)));
        strings(row.get("inhibit")).forEach(n -> t.inhibitor(p(n)));
        strings(row.get("reset")).forEach(n -> t.reset(p(n)));
        if (row.has("timing")) t.timing(timing(row.get("timing")));
        if (row.has("priority")) t.priority(row.get("priority").asInt());
        return t.build();
    }

    private static Timing timing(JsonNode t) {
        return switch (t.get("type").asText()) {
            case "delayed" -> Timing.delayed(ms(t, "afterMs"));
            case "exact" -> Timing.exact(ms(t, "atMs"));
            case "deadline" -> Timing.deadline(ms(t, "byMs"));
            case "window" -> Timing.window(ms(t, "earliestMs"), ms(t, "latestMs"));
            default -> throw new IllegalArgumentException("unmapped timing " + t);
        };
    }

    private static Duration ms(JsonNode t, String field) {
        return Duration.ofMillis(t.get(field).asLong());
    }

    private static SmtProperty propertyOf(JsonNode p) {
        return switch (p.get("type").asText()) {
            case "deadlock-free" -> SmtProperty.deadlockFree();
            case "place-bound" -> SmtProperty.placeBound(p(p.get("place").asText()), p.get("bound").asInt());
            case "unreachable" -> SmtProperty.unreachable(
                strings(p.get("places")).stream().<Place<?>>map(RestFixturesTest::named).collect(Collectors.toSet()));
            case "joined-or-dead-lettered" -> SmtProperty.joinedOrDeadLettered(p(p.get("pending").asText()));
            case "name-aligned" -> SmtProperty.nameAligned(List.of(places(p.get("places"))));
            default -> throw new IllegalArgumentException("unmapped property " + p);
        };
    }

    private static EnvironmentAnalysisMode environmentMode(JsonNode m) {
        return switch (m.get("type").asText()) {
            case "always-available" -> EnvironmentAnalysisMode.alwaysAvailable();
            case "bounded" -> EnvironmentAnalysisMode.bounded(m.get("maxTokens").asInt());
            case "arrivals" ->
                EnvironmentAnalysisMode.arrivals(m.get("minTokens").asInt(), m.get("maxTokens").asInt());
            default -> throw new IllegalArgumentException("unmapped environment mode " + m);
        };
    }

    private static SmtVerifier verifierOf(JsonNode f) {
        var v = SmtVerifier.forNet(netOf(f))
            .initialMarking(m -> f.get("marking").properties()
                .forEach(e -> m.tokens(p(e.getKey()), e.getValue().asInt())))
            .property(propertyOf(f.get("property")))
            .timeout(Duration.ofSeconds(20));
        var listed = strings(f.get("restTransitions"));
        if (!listed.isEmpty()) v.restTransitions(listed.toArray(String[]::new));
        if (f.has("environmentPlaces")) {
            v.environmentPlaces(strings(f.get("environmentPlaces")).stream()
                .map(n -> EnvironmentPlace.of(p(n))).toArray(EnvironmentPlace<?>[]::new));
            v.environmentMode(environmentMode(f.get("environmentMode")));
        }
        if (f.has("mintTransitions")) v.mintTransitions(strings(f.get("mintTransitions")).toArray(String[]::new));
        if (f.has("sinkPlaces")) v.sinkPlaces(places(f.get("sinkPlaces")));
        if (f.has("budgetPlaces")) v.budgetPlaces(places(f.get("budgetPlaces")));
        if (f.has("carrierPlaces")) v.carrierPlaces(places(f.get("carrierPlaces")));
        if (f.has("linearBound")) v.linearBound(f.get("linearBound").asBoolean());
        if (f.has("enumerationMaxClasses")) v.enumerationMaxClasses(f.get("enumerationMaxClasses").asInt());
        if (f.has("stateEquationPhase")) v.stateEquationPhase(f.get("stateEquationPhase").asBoolean());
        if (f.has("stateEquation")) v.stateEquation(f.get("stateEquation").asBoolean());
        if (f.has("firingBound")) v.firingBound(f.get("firingBound").asBoolean());
        if (f.has("witnessDepth")) v.witnessDepth(f.get("witnessDepth").asInt());
        if (f.has("partialOrderReduction")) v.partialOrderReduction(f.get("partialOrderReduction").asBoolean());
        if (f.has("assumeNoReaping")) v.assumeNoReaping(f.get("assumeNoReaping").asBoolean());
        if (f.has("assumeAtomicFiring")) v.assumeAtomicFiring(f.get("assumeAtomicFiring").asBoolean());
        if (f.has("nuMaxClasses")) v.nuMaxClasses(f.get("nuMaxClasses").asInt());
        if (f.has("timedCounterexampleCheck")) {
            v.timedCounterexampleCheck(f.get("timedCounterexampleCheck").asBoolean());
        }
        if (f.has("fragmentMode")) {
            v.fragmentMode(FragmentMode.valueOf(f.get("fragmentMode").asText().toUpperCase(Locale.ROOT)));
        }
        if (f.has("prioritySemantics")) {
            v.prioritySemantics(PrioritySemantics.valueOf(f.get("prioritySemantics").asText().toUpperCase(Locale.ROOT)));
        }
        return v;
    }
}
