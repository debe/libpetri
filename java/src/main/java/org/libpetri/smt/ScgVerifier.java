package org.libpetri.smt;

import org.libpetri.analysis.MarkingState;
import org.libpetri.analysis.StateClass;
import org.libpetri.analysis.StateClassGraph;
import org.libpetri.core.PetriNet;
import org.libpetri.core.Place;
import org.libpetri.core.Timing;
import org.libpetri.core.internal.SharedNames;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collection;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Set;

/**
 * Bounded state-space enumeration ([VER-017]): decide a property by building the
 * state-class graph and reading the verdict off it, when the graph closes within a class
 * budget.
 *
 * <p>IC3/PDR is built for state spaces that are wide and shallow. A workflow net is the
 * opposite — narrow and deep: a forty-node pipeline has under two thousand reachable
 * classes, but its <em>diameter</em> is the length of the pipeline, so the fixpoint engine
 * needs a frame per stage and its cost climbs with the cube of the length. Enumerating the
 * same net is linear in the state space and finishes in milliseconds. Measured on a
 * forty-node chain (370 places): 410 s on the fixpoint path, 0.11 s here.
 *
 * <p>The route is exact when the graph closes — sound <em>and</em> complete, so a
 * {@code Violated} is a real firing sequence rather than a possibly-spurious
 * over-approximation, and a {@code Proven} is never the {@code Unknown} a fixpoint search
 * runs out of time for.
 *
 * <p>It applies only to an <b>untimed</b> net — every transition {@code immediate} — and
 * that restriction is what makes the verdict interchangeable with the encoders'. The
 * state-class graph carries firing domains, so on a timed net it would explore only the
 * runs the timing admits and its {@code Proven} would be the weaker timed claim;
 * [VER-004] is explicit that the untimed proof is the stronger one, and a route must not
 * quietly hand back a weaker claim than the one it replaced. On an untimed net no domain
 * excludes anything, the graph explores exactly the untimed reachable set, and the two
 * routes decide the same predicate over the same abstraction — enumeration simply decides
 * it where the search may not.
 *
 * <p>When the graph does not close within the budget, the same predicate reads its explored
 * prefix ([VER-017], "Verdicts from a truncated graph"): every stored class is reachable, so a
 * safety property violated by one is {@code Violated} with the shortest witness inside the
 * explored graph, and a quiescence property is violated only by an <em>expanded</em> class
 * without successors. Otherwise the route declines and the caller runs the SMT pipeline
 * unchanged: enumeration never turns a verdict into {@code Unknown} that the solver could have
 * decided, and a prefix never proves anything.
 */
public final class ScgVerifier {

    private ScgVerifier() {}

    /** The note a decided verdict carries into the report. */
    static final String NOTE_ENUMERATED =
        "\nNote: decided by bounded state-space enumeration — the state-class graph closed, so "
        + "the verdict is sound AND complete: a `violated` is a real firing sequence, not a "
        + "possibly-spurious over-approximation. The net is untimed, so this is the same claim "
        + "the encoders make (VER-017).\n";

    /**
     * Whether every transition is {@code immediate}, so the state-class graph explores the
     * untimed reachable set exactly and its verdict is the encoders' claim rather than the
     * weaker timed one. See this class's header.
     */
    public static boolean isUntimed(PetriNet net) {
        for (var t : net.transitions()) {
            if (!(t.timing() instanceof Timing.Immediate)) {
                return false;
            }
        }
        return true;
    }

    /** Outcome of the enumeration route. */
    public sealed interface Outcome {
        /**
         * The graph closed and decided the property.
         *
         * @param verdict     the verdict read off the closed graph — exact, not an
         *                    over-approximation
         * @param trace       the shortest firing sequence to the witnessing class, as
         *                    markings; empty for a proof
         * @param transitions the transition names along {@code trace}; empty for a proof
         * @param classCount  how many state classes the graph holds
         * @param truncated   whether the graph did not close and the violation was found in its
         *                    explored prefix; never set on a proof
         */
        record Decided(
            SmtVerificationResult.Verdict verdict,
            List<MarkingState> trace,
            List<String> transitions,
            int classCount,
            boolean truncated
        ) implements Outcome {
            /** A verdict read off a closed graph. */
            public Decided(
                    SmtVerificationResult.Verdict verdict,
                    List<MarkingState> trace,
                    List<String> transitions,
                    int classCount
            ) {
                this(verdict, trace, transitions, classCount, false);
            }
        }

        /**
         * The graph hit the class budget; the caller falls through to the SMT pipeline.
         *
         * @param classCount how many classes were explored before the budget bound
         */
        record Truncated(int classCount) implements Outcome {}
    }

    /**
     * Decides {@code property} by enumeration, or reports truncation.
     *
     * @param maxClasses the class budget; {@code <= 0} disables the route (the caller then
     *                   never calls this)
     */
    public static Outcome verify(
            PetriNet net,
            MarkingState initial,
            SmtProperty property,
            Collection<Place<?>> sinkPlaces,
            int maxClasses,
            List<RestSet.ConditionalSinks> conditionalSinks
    ) {
        var graph = StateClassGraph.build(net, initial, maxClasses);
        return decide(graph, property, sinkPlaces, conditionalSinks, false);
    }

    /**
     * Decides {@code property} over a graph that has already closed. The graph is only read,
     * so one graph answers any number of properties, concurrently — which is what
     * {@link StateSpaceCache} relies on.
     *
     * @param graph a <em>complete</em> state-class graph of the net and its initial marking
     */
    static Outcome.Decided decide(
            StateClassGraph graph,
            SmtProperty property,
            Collection<Place<?>> sinkPlaces,
            List<RestSet.ConditionalSinks> conditionalSinks
    ) {
        if (!graph.isComplete()) {
            throw new IllegalArgumentException("decide() needs a closed state-class graph");
        }
        return (Outcome.Decided) decide(graph, property, sinkPlaces, conditionalSinks, false);
    }

    /**
     * Decides {@code property} over {@code graph}: the verdict of a closed graph, or — for a
     * graph that did not close, or one read {@code asPrefix}, as the state-space cache reads a
     * graph built past the budget asked for — its explored prefix only ([VER-017], "Verdicts
     * from a truncated graph"). Every stored class counts for a safety property; only an
     * <b>expanded</b> class with no successor counts as quiescent. A hit is a
     * {@link Outcome.Decided} {@code Violated} marked {@code truncated}; no hit is
     * {@link Outcome.Truncated}. A prefix never proves anything.
     */
    static Outcome decide(
            StateClassGraph graph,
            SmtProperty property,
            Collection<Place<?>> sinkPlaces,
            List<RestSet.ConditionalSinks> conditionalSinks,
            boolean asPrefix
    ) {
        return decide(graph, property, sinkPlaces, conditionalSinks, asPrefix, Set.of());
    }

    /**
     * {@link #decide(StateClassGraph, SmtProperty, Collection, List, boolean)} reading quiescence
     * reap-aware ([VER-002], [TIME-013]): an expanded class whose enabled transitions are all in
     * {@code reapable} rests too. On a timed graph, build it on {@link Reaping#relaxLate}'s net
     * to include the runs a late executor takes after a reap. Empty, the rule is the plain one.
     */
    static Outcome decide(
            StateClassGraph graph,
            SmtProperty property,
            Collection<Place<?>> sinkPlaces,
            List<RestSet.ConditionalSinks> conditionalSinks,
            boolean asPrefix,
            Set<String> reapable
    ) {
        // NU-055: this graph has no name layer.
        if (NameAlignment.isNameAlignment(property)) {
            return new Outcome.Decided(
                new SmtVerificationResult.Verdict.Unknown(NameAlignment.routeBOnlyReason(property)),
                List.of(), List.of(), graph.size());
        }
        // [VER-001]: SmtVerifier refuses such a net before any route; a direct caller gets the same
        // answer.
        var sharedName = SharedNames.refusal(graph.net());
        if (sharedName != null) {
            return new Outcome.Decided(
                new SmtVerificationResult.Verdict.Unknown(sharedName.reason()),
                List.of(), List.of(), graph.size());
        }
        boolean closed = graph.isComplete() && !asPrefix;
        var classes = List.copyOf(graph.stateClasses());
        int expanded = graph.expandedCount();
        int violating = GraphDecision.decideOverClasses(
            new GraphDecision.ClassView() {
                @Override
                public int count() {
                    return classes.size();
                }

                @Override
                public MarkingState markingOf(int i) {
                    return classes.get(i).marking();
                }

                @Override
                public boolean isQuiescent(int i) {
                    // A frontier class of a truncated graph was never expanded: no successors
                    // recorded, but not dead. An expanded class also rests where every enabled
                    // transition is reapable ([VER-002] reap-quiescence, [TIME-013]).
                    return i < expanded && (graph.successors(classes.get(i)).isEmpty()
                        || (!reapable.isEmpty() && classes.get(i).enabledTransitions().stream()
                            .allMatch(t -> reapable.contains(t.name()))));
                }
            },
            property, sinkPlaces, conditionalSinks);

        if (violating >= 0) {
            var path = counterexamplePath(graph, classes.get(violating));
            return new Outcome.Decided(
                new SmtVerificationResult.Verdict.Violated(),
                path.markings(), path.transitions(), classes.size(), !closed);
        }
        if (!closed) {
            return new Outcome.Truncated(classes.size());
        }
        return new Outcome.Decided(
            new SmtVerificationResult.Verdict.Proven("state-space enumeration (VER-017)", null),
            List.of(), List.of(), classes.size());
    }

    /** The transitions some edge of {@code graph} fires, by name. */
    static Set<String> firedTransitions(StateClassGraph graph) {
        var fired = new HashSet<String>();
        for (var c : graph.stateClasses()) {
            graph.outgoingBranchEdges(c).keySet().forEach(t -> fired.add(t.name()));
        }
        return fired;
    }

    private record Path(List<MarkingState> markings, List<String> transitions) {}

    /**
     * Shortest firing sequence from the initial class to {@code target}, as markings and
     * transition names.
     */
    private static Path counterexamplePath(StateClassGraph graph, StateClass target) {
        var parent = new HashMap<StateClass, StateClass>();
        var via = new HashMap<StateClass, String>();
        var seen = new HashSet<StateClass>();
        var queue = new ArrayDeque<StateClass>();
        seen.add(graph.initialClass());
        queue.add(graph.initialClass());
        while (!queue.isEmpty()) {
            var current = queue.poll();
            if (current.equals(target)) {
                break;
            }
            for (var entry : graph.outgoingBranchEdges(current).entrySet()) {
                for (var edge : entry.getValue()) {
                    if (!seen.add(edge.target())) {
                        continue;
                    }
                    parent.put(edge.target(), current);
                    via.put(edge.target(), entry.getKey().name());
                    queue.add(edge.target());
                }
            }
        }
        var chain = new ArrayList<StateClass>();
        for (StateClass cur = target; cur != null; cur = parent.get(cur)) {
            chain.add(cur);
        }
        Collections.reverse(chain);
        var markings = new ArrayList<MarkingState>(chain.size());
        var transitions = new ArrayList<String>(Math.max(0, chain.size() - 1));
        for (int i = 0; i < chain.size(); i++) {
            markings.add(chain.get(i).marking());
            if (i > 0) {
                transitions.add(via.get(chain.get(i)));
            }
        }
        return new Path(List.copyOf(markings), List.copyOf(transitions));
    }
}
