package org.libpetri.smt;

import org.libpetri.analysis.EnvironmentAnalysisMode;
import org.libpetri.analysis.FragmentMode;
import org.libpetri.analysis.MarkingState;
import org.libpetri.analysis.NameFragment;
import org.libpetri.analysis.NameStateClassGraph;
import org.libpetri.analysis.PrioritySemantics;
import org.libpetri.analysis.RestGuard;
import org.libpetri.core.EnvironmentPlace;
import org.libpetri.core.PetriNet;
import org.libpetri.core.Place;
import org.libpetri.core.internal.CodePointOrder;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.Comparator;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeSet;

/**
 * &nu;-net exact verification via the name-aware state-class-graph name-partition
 * quotient (NU-050, Route B). Bridges {@link NameStateClassGraph} to
 * {@link SmtVerificationResult}.
 *
 * <p>{@link #verify} returns {@code null} when the net is outside the supported
 * mint&rarr;matched-join fragment (the caller falls back to the SMT / Route A
 * path); otherwise an <i>exact</i> verdict when the symbolic graph closes. When it
 * truncates (the live correlation pool is unbounded — undecidability surfaces as
 * truncation, never an unsound verdict) a violation in the explored prefix is still a
 * {@code Violated}; otherwise the verdict is {@code Unknown}. A reachability-safety property
 * stops the build at its first violating class ([VER-012]).
 *
 * <p>A name-alignment property ([NU-055]) is classified on a net without a matched transition
 * too, and an uncoloured property place or a coloured place the initial marking marks is an
 * {@code Unknown} outcome naming the place, not {@code null}: no other route decides it.
 */
final class NuScgVerifier {

    static final String NOTE_EXACT =
        "\nNote: ν-join correlation decided exactly via the state-class-graph name-partition "
        + "quotient — the symbolic graph closed, so the verdict is sound AND complete (no spurious "
        + "different-name counterexample; quiescence is name-aware), beyond the bounded-budget "
        + "fragment (NU-050, Route B).\n";

    /**
     * {@link #NOTE_EXACT} for a graph built on a net in which a transition keeps its latest bound
     * (the on-time executor of {@code assumeNoReaping}, or a direct call on a timed net). The
     * strong-semantics graph fires every transition by its latest bound and reads each firing as
     * one instant step, so its verdict is exact for that executor alone ([VER-004], [TIME-013]).
     */
    static final String NOTE_ON_TIME =
        "\nNote: ν-join correlation decided via the state-class-graph name-partition quotient: the "
        + "symbolic graph closed, and a transition keeps its latest bound in it, so the verdict is exact "
        + "only for an on-time executor whose actions take no time (quiescence is name-aware; NU-050, "
        + "Route B).\n";

    /** The note of a closed graph built on {@code net} ({@link #NOTE_EXACT} or {@link #NOTE_ON_TIME}). */
    private static String closedNote(PetriNet net) {
        return net.transitions().stream().anyMatch(t -> Reaping.hasLatestBound(t.timing())) ? NOTE_ON_TIME : NOTE_EXACT;
    }

    /** {@link #closedNote(PetriNet)}, with the line on the rest transitions {@code scg} never fires ([VER-026]). */
    private static String closedNote(PetriNet net, NameStateClassGraph scg, RestGuard rest) {
        if (rest == null) {
            return closedNote(net);
        }
        var fired = new HashSet<String>();
        scg.edges().forEach(e -> fired.add(e.transitionName()));
        var never = RestTransitions.neverFiredNote(rest, fired);
        return never == null ? closedNote(net) : closedNote(net) + never + "\n";
    }

    /**
     * The graph's verdict and witness, and how the run ended ({@code end}), which the verifier
     * records as the run's attempt ([VER-003]). {@code place} is the first place a truncation
     * reason names when a budget place is declared ({@link End#TRUNCATED}), or the place a
     * name-alignment refusal names ({@link End#DECLINED}); {@code null} otherwise.
     */
    record Outcome(
        SmtVerificationResult.Verdict verdict,
        List<MarkingState> trace,
        List<String> transitions,
        String note,
        int classCount,
        End end,
        String place
    ) {
        Outcome(SmtVerificationResult.Verdict verdict, List<MarkingState> trace, List<String> transitions,
                String note, int classCount) {
            this(verdict, trace, transitions, note, classCount, End.DECIDED, null);
        }
    }

    /**
     * How a Route B run ended beside its verdict ([VER-003]). A build the total budget or a
     * cancellation stops throws {@link org.libpetri.core.internal.VerificationDeadline.Stopped}
     * instead ([VER-013]).
     */
    enum End {
        /** The graph decided: it closed, or its explored classes hold a violation. */
        DECIDED,
        /** The graph reached its class bound without deciding. */
        TRUNCATED,
        /** Route B answered {@code Unknown} before building its graph ([NU-055]). */
        DECLINED
    }

    /** The option that sets Route B's class bound, as the truncation reason and the attempt name it. */
    static final String MAX_CLASSES_OPTION = "nuMaxClasses";

    private NuScgVerifier() {}

    static Outcome verify(
            PetriNet net,
            MarkingState initial,
            SmtProperty property,
            Set<Place<?>> sinkPlaces,
            Set<EnvironmentPlace<?>> environmentPlaces,
            EnvironmentAnalysisMode environmentMode,
            int maxClasses,
            FragmentMode fragmentMode,
            Set<String> carrierPlaces,
            Set<String> mintTransitions,
            PrioritySemantics prioritySemantics,
            List<RestSet.ConditionalSinks> conditionalSinks
    ) {
        return verify(net, initial, property, sinkPlaces, environmentPlaces, environmentMode, maxClasses,
            fragmentMode, carrierPlaces, mintTransitions, prioritySemantics, conditionalSinks, true);
    }

    /**
     * {@link #verify} for a late executor ([VER-002], [VER-004], [TIME-006], [TIME-013]):
     * <ul>
     *   <li>the graph is built on {@link Reaping#relaxLate}'s net, in which no transition named in
     *       {@code late} has a latest bound, for <em>every</em> property: a late executor reaps a
     *       deadline / window transition or fires an exact one after its bound, and fires the others
     *       meanwhile, and a strong-semantics {@code Proven} of any property could miss those runs
     *       (Lean: {@code TimedScg/Retrodict.reaping_escapes_timed_graph});</li>
     *   <li>an expanded class rests when every firing out of it is of a transition in
     *       {@code reapable}; only a quiescence property reads it;</li>
     *   <li>{@link PrioritySemantics#CONFLICT} falls back to {@link PrioritySemantics#NONE} when a
     *       transition in {@code reapable} exists: a reapable transition that pre-empts a
     *       conflicting one on time is reaped by a late executor, which then fires the other.</li>
     * </ul>
     * Both empty (the on-time executor of {@code assumeNoReaping}, or a net timed only with
     * {@code immediate} and {@code delayed}), it is {@link #verify} exactly.
     */
    static Outcome verifyReaping(
            PetriNet net,
            MarkingState initial,
            SmtProperty property,
            Set<Place<?>> sinkPlaces,
            Set<EnvironmentPlace<?>> environmentPlaces,
            EnvironmentAnalysisMode environmentMode,
            int maxClasses,
            FragmentMode fragmentMode,
            Set<String> carrierPlaces,
            Set<String> mintTransitions,
            PrioritySemantics prioritySemantics,
            List<RestSet.ConditionalSinks> conditionalSinks,
            Set<String> reapable,
            Set<String> late
    ) {
        return verifyReaping(net, initial, property, sinkPlaces, environmentPlaces, environmentMode, maxClasses,
            fragmentMode, carrierPlaces, mintTransitions, prioritySemantics, conditionalSinks, reapable, late, false,
            null);
    }

    /**
     * {@link #verifyReaping} for the verifier: {@code budgetDeclared} says whether the call declares
     * a budget place, which the truncation reason reads ([NU-050]), and {@code rest} holds the
     * listed rest transitions ([VER-026]), {@code null} for none.
     */
    static Outcome verifyReaping(
            PetriNet net,
            MarkingState initial,
            SmtProperty property,
            Set<Place<?>> sinkPlaces,
            Set<EnvironmentPlace<?>> environmentPlaces,
            EnvironmentAnalysisMode environmentMode,
            int maxClasses,
            FragmentMode fragmentMode,
            Set<String> carrierPlaces,
            Set<String> mintTransitions,
            PrioritySemantics prioritySemantics,
            List<RestSet.ConditionalSinks> conditionalSinks,
            Set<String> reapable,
            Set<String> late,
            boolean budgetDeclared,
            RestGuard rest
    ) {
        var reapableInNet = new LinkedHashSet<String>();
        var lifted = new LinkedHashSet<String>();
        for (var t : net.transitions()) {
            if (reapable.contains(t.name())) {
                reapableInNet.add(t.name());
            }
            if (late.contains(t.name()) && Reaping.hasLatestBound(t.timing())) {
                lifted.add(t.name());
            }
        }
        if (reapableInNet.isEmpty() && lifted.isEmpty()) {
            return verify(net, initial, property, sinkPlaces, environmentPlaces, environmentMode, maxClasses,
                fragmentMode, carrierPlaces, mintTransitions, prioritySemantics, conditionalSinks, true, Set.of(),
                budgetDeclared, rest);
        }
        boolean pruningOff = !reapableInNet.isEmpty() && prioritySemantics == PrioritySemantics.CONFLICT;
        var semantics = reapableInNet.isEmpty() ? prioritySemantics : PrioritySemantics.NONE;
        // The marking properties read no rest ([VER-004]).
        Set<String> restsOn = GraphDecision.safetyViolation(property) == null ? reapableInNet : Set.of();
        var outcome = verify(Reaping.relaxLate(net, lifted), initial, property, sinkPlaces, environmentPlaces,
            environmentMode, maxClasses, fragmentMode, carrierPlaces, mintTransitions, semantics, conditionalSinks, true, restsOn,
            budgetDeclared, rest);
        if (outcome == null || outcome.note().isEmpty() || lifted.isEmpty()) {
            return outcome;
        }
        var names = new TreeSet<String>(CodePointOrder.COMPARATOR);
        names.addAll(lifted);
        return new Outcome(outcome.verdict(), outcome.trace(), outcome.transitions(),
            outcome.note() + "Note: the latest bound of " + String.join(", ", names) + " was lifted"
                + (pruningOff ? " and priority pruning is off" : "")
                + ", so the graph holds the runs of a late executor, which reaps a deadline or window "
                + "transition and fires an exact one after its bound (TIME-006, TIME-013).\n",
            outcome.classCount(), outcome.end(), outcome.place());
    }

    /**
     * {@code earlyStop = false} builds the graph in full (to the cap) before deciding: the
     * reference the early-stop witness is tested against.
     */
    static Outcome verify(
            PetriNet net,
            MarkingState initial,
            SmtProperty property,
            Set<Place<?>> sinkPlaces,
            Set<EnvironmentPlace<?>> environmentPlaces,
            EnvironmentAnalysisMode environmentMode,
            int maxClasses,
            FragmentMode fragmentMode,
            Set<String> carrierPlaces,
            Set<String> mintTransitions,
            PrioritySemantics prioritySemantics,
            List<RestSet.ConditionalSinks> conditionalSinks,
            boolean earlyStop
    ) {
        return verify(net, initial, property, sinkPlaces, environmentPlaces, environmentMode, maxClasses,
            fragmentMode, carrierPlaces, mintTransitions, prioritySemantics, conditionalSinks, earlyStop, Set.of(),
            false, null);
    }

    private static Outcome verify(
            PetriNet net,
            MarkingState initial,
            SmtProperty property,
            Set<Place<?>> sinkPlaces,
            Set<EnvironmentPlace<?>> environmentPlaces,
            EnvironmentAnalysisMode environmentMode,
            int maxClasses,
            FragmentMode fragmentMode,
            Set<String> carrierPlaces,
            Set<String> mintTransitions,
            PrioritySemantics prioritySemantics,
            List<RestSet.ConditionalSinks> conditionalSinks,
            boolean earlyStop,
            Set<String> reapable,
            boolean budgetDeclared,
            RestGuard rest
    ) {
        boolean nameAlignment = NameAlignment.isNameAlignment(property);
        var fragment = NameFragment.classify(net, fragmentMode, carrierPlaces, mintTransitions, nameAlignment);
        if (fragment == null) {
            return null;
        }
        // NU-055: nothing but this graph decides a name-alignment property, so where it cannot, the
        // verdict is Unknown naming the place rather than a decline the caller would route elsewhere.
        if (nameAlignment) {
            var refusal = nameAlignmentRefusal(property, fragment, fragmentMode, initial);
            if (refusal != null) {
                return new Outcome(new SmtVerificationResult.Verdict.Unknown(refusal.reason()), List.of(), List.of(),
                    "", 0, End.DECLINED, refusal.place());
            }
        }
        if (fragment.firstMarked(initial) != null) {
            return null;
        }

        // A reachability-safety property stops the build at its first violating class ([VER-012]):
        // same predicate, same witness, same shortest path as deciding over the finished graph.
        // Quiescence properties need expanded classes, so they build in full.
        var violates = earlyStop ? GraphDecision.safetyViolation(property) : null;
        var scg = NameStateClassGraph.buildStoppingAt(
                net, initial, fragment, maxClasses, environmentPlaces, environmentMode, prioritySemantics,
                violates == null ? null : (g, idx) -> violates.violates(view(g, Set.of()), idx), rest);

        boolean complete = scg.isComplete();
        // On truncation the same predicate runs over the explored prefix ([VER-012] AC3,
        // [VER-017] "Verdicts from a truncated graph"): every stored class is a real reachable
        // class, and only an expanded class counts as quiescent. A hit is a real firing
        // sequence; a prefix never proves anything.
        int violating = decide(scg, property, sinkPlaces, conditionalSinks, reapable);
        if (violating >= 0) {
            // The trace below is an explicit path of the name-aware state-class graph —
            // a genuine run of Route B's semantics by construction. The flat abstract
            // replay does not apply to these state shapes, so the result reports
            // counterexampleConfirmed = null rather than false.
            var path = counterexamplePath(scg, violating);
            return new Outcome(new SmtVerificationResult.Verdict.Violated(), path.markings(), path.transitions(),
                scg.stoppedAt() >= 0 ? earlyStopNote(scg.classCount())
                    : complete ? closedNote(net, scg, rest) : GraphDecision.prefixNote("ν name-aware state-class graph", maxClasses),
                scg.classCount());
        }
        if (!complete) {
            var top = topPlaces(scg);
            return new Outcome(
                new SmtVerificationResult.Verdict.Unknown(truncationReason(top, maxClasses, budgetDeclared)),
                List.of(), List.of(), "", scg.classCount(), End.TRUNCATED,
                budgetDeclared && !top.isEmpty() ? top.getFirst().getKey() : null);
        }
        return new Outcome(
            new SmtVerificationResult.Verdict.Proven("ν name-partition SCG (NU-050, Route B)", null),
            List.of(), List.of(), closedNote(net, scg, rest), scg.classCount());
    }

    /**
     * The {@code Unknown} reason of a graph that reached {@code maxClasses} without deciding
     * ([NU-050]). Without a budget place the live pool may be unbounded, and the reason advises
     * declaring one. With one, declaring it is not the cure: the reason names the places with the
     * most tokens in a stored class ({@code top}) instead, evidence of what keeps the graph open,
     * not a claim about boundedness.
     */
    static String truncationReason(List<Map.Entry<String, Integer>> top, int maxClasses, boolean budgetDeclared) {
        String head = "ν name-aware state-class graph truncated at " + MAX_CLASSES_OPTION + "=" + maxClasses
            + " classes (NU-050, Route B)";
        if (!budgetDeclared) {
            return head + ": no budget place is declared, so the live correlation pool may be unbounded, and "
                + "reachability over unbounded fresh names is undecidable. Declare a budget place to bound the "
                + "live pool, or raise " + MAX_CLASSES_OPTION + ".";
        }
        String list;
        if (top.isEmpty()) {
            list = "no place (every stored class is empty)";
        } else {
            var items = new ArrayList<String>(top.size());
            for (var e : top) {
                items.add("'" + e.getKey() + "' (" + e.getValue() + ")");
            }
            list = String.join(", ", items);
        }
        return head + " with a budget place declared; the most tokens in a stored class are on " + list
            + ". A place that collects tokens without limit keeps the graph open; bound the places that grow, "
            + "or raise " + MAX_CLASSES_OPTION + ".";
    }

    /**
     * At most three places by the largest token count a stored class gives them, descending, then
     * by name in code-point order; a place no stored class marks is left out.
     */
    private static List<Map.Entry<String, Integer>> topPlaces(NameStateClassGraph scg) {
        var most = new HashMap<String, Integer>();
        for (int i = 0; i < scg.classCount(); i++) {
            for (var e : scg.markingOf(i).asMap().entrySet()) {
                if (e.getValue() > 0) {
                    most.merge(e.getKey().name(), e.getValue(), Math::max);
                }
            }
        }
        var ranked = new ArrayList<Map.Entry<String, Integer>>(most.entrySet());
        ranked.sort(Comparator.<Map.Entry<String, Integer>>comparingInt(Map.Entry::getValue).reversed()
            .thenComparing(Map.Entry::getKey, CodePointOrder.COMPARATOR));
        return List.copyOf(ranked.subList(0, Math.min(3, ranked.size())));
    }

    /**
     * The report note of a violation found by stopping the build at the first violating class
     * ([VER-012]). The graph was never finished, so it says nothing about closure.
     */
    static String earlyStopNote(int classCount) {
        return "\nNote: Route B stopped at the first violating class after " + classCount + " classes (VER-012). "
            + "Every explored class is reachable and classes are discovered breadth-first, so the "
            + "counterexample is a real firing sequence and a shortest one to any violation.\n";
    }

    /**
     * Why Route B cannot decide the name-alignment {@code property} on {@code fragment} (NU-055),
     * or {@code null}: a property place that is not coloured, whose predicate would hold vacuously
     * (AC2, AC3), or a coloured place the initial marking marks (AC6), since the graph models no
     * initial names. Checked in that order, the last two steps of the NU-055 refusal order: the
     * first uncoloured place of {@code S} in the order of {@code S}, then the first marked coloured
     * place in code-point order.
     */
    private static Refusal nameAlignmentRefusal(
            SmtProperty property, NameFragment fragment, FragmentMode fragmentMode, MarkingState initial
    ) {
        for (var place : SmtVerifier.propertyPlaces(property)) {
            if (!fragment.isColoured(place.name())) {
                String underBase = fragmentMode == FragmentMode.BASE
                    ? "; under BASE only the match keys are coloured, carrier places and relay targets only "
                        + "under the EXTENDED fragment (fragmentMode(EXTENDED), NU-051, NU-054)"
                    : "";
                return new Refusal("place '" + place.name() + "' is not a coloured place of the ν fragment (a "
                    + "match key, declared carrier or relay target), so it carries no name and name alignment on it "
                    + "would hold vacuously (NU-055)" + underBase, place.name());
            }
        }
        return initial.placesWithTokens().stream()
            .map(Place::name)
            .filter(fragment::isColoured)
            .min(CodePointOrder.COMPARATOR)
            .map(marked -> new Refusal("coloured place '" + marked + "' holds a token in the initial marking; "
                + "the name-partition graph models no initial names, so the coloured places must start empty "
                + "(NU-055)", marked))
            .orElse(null);
    }

    /** A name-alignment refusal ([NU-055]) and the place it names. */
    private record Refusal(String reason, String place) {}

    /**
     * Returns a witnessing class index for a violation, or -1 if the property holds.
     *
     * <p>The predicate itself lives in {@link GraphDecision#decideOverClasses}, shared with
     * the plain enumeration route of [VER-017] so the two cannot drift ([VER-002] AC7).
     */
    private static int decide(
            NameStateClassGraph scg, SmtProperty property, Set<Place<?>> sinkPlaces,
            List<RestSet.ConditionalSinks> conditionalSinks, Set<String> reapable
    ) {
        return GraphDecision.decideOverClasses(view(scg, reapable), property, sinkPlaces, conditionalSinks);
    }

    /** {@code scg} as {@link GraphDecision} reads it, its name layer included ([NU-055]). */
    private static GraphDecision.NamedClassView view(NameStateClassGraph scg, Set<String> reapable) {
        return new GraphDecision.NamedClassView() {
            @Override
            public int count() {
                return scg.classCount();
            }

            @Override
            public MarkingState markingOf(int i) {
                return scg.markingOf(i);
            }

            @Override
            public boolean isQuiescent(int i) {
                // A frontier class of a truncated graph was never expanded: no successors
                // recorded, but not dead. An expanded class rests when nothing fires out of
                // it, or only reapable transitions do ([VER-002] reap-quiescence, [TIME-013]).
                return i < scg.expandedCount() && reapable.containsAll(scg.successorLabelsOf(i));
            }

            @Override
            public boolean namesAligned(int i, List<String> places) {
                return scg.namesAligned(i, places);
            }
        };
    }

    private record Path(List<MarkingState> markings, List<String> transitions) {}

    /**
     * Shortest firing sequence from the initial class (0) to {@code target}: breadth-first over
     * each class's labelled successor list, {@code O(V + E)}. (Scanning the whole edge list for
     * every dequeued class made this {@code O(V·E)}.)
     */
    private static Path counterexamplePath(NameStateClassGraph scg, int target) {
        int n = scg.classCount();
        int[] parent = new int[n];
        String[] via = new String[n];
        boolean[] visited = new boolean[n];
        Arrays.fill(parent, -1);
        visited[0] = true;
        var queue = new ArrayDeque<Integer>();
        queue.add(0);
        while (!queue.isEmpty()) {
            int u = queue.poll();
            if (u == target) break;
            var succ = scg.successorsOf(u);
            var labels = scg.successorLabelsOf(u);
            for (int k = 0; k < succ.size(); k++) {
                int v = succ.get(k);
                if (!visited[v]) {
                    visited[v] = true;
                    parent[v] = u;
                    via[v] = labels.get(k);
                    queue.add(v);
                }
            }
        }
        var chain = new ArrayList<Integer>();
        for (int cur = target; cur != -1; cur = parent[cur]) {
            chain.add(cur);
        }
        Collections.reverse(chain);
        var markings = new ArrayList<MarkingState>();
        var transitions = new ArrayList<String>();
        for (int k = 0; k < chain.size(); k++) {
            markings.add(scg.markingOf(chain.get(k)));
            if (k > 0) {
                transitions.add(via[chain.get(k)]);
            }
        }
        return new Path(markings, transitions);
    }
}
