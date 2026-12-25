package org.libpetri.smt;

import org.libpetri.analysis.BranchOutcomes;
import org.libpetri.analysis.EnvironmentAnalysisMode;
import org.libpetri.analysis.RestGuard;
import org.libpetri.core.EnvironmentPlace;
import org.libpetri.core.PetriNet;
import org.libpetri.core.Timing;
import org.libpetri.core.Transition;
import org.libpetri.core.internal.CodePointOrder;

import java.util.ArrayList;
import java.util.Collection;
import java.util.Comparator;
import java.util.List;
import java.util.Locale;
import java.util.Set;
import java.util.TreeSet;
import java.util.stream.Collectors;

/**
 * The refusals, declines and report lines of the rest transitions ([VER-026]); the guard itself is
 * {@link RestGuard}. The texts are identical in every implementation.
 *
 * <p>Internal API of the verifier; the option is {@link SmtVerifier#restTransitions(String...)}.
 */
public final class RestTransitions {

    private RestTransitions() {}

    /** Why the listed transitions cannot be verified against an open-net contract ([VER-022]). */
    public static final String IN_OPEN_NET =
        "rest transitions cannot be listed for a verification against an open-net contract (VER-022, VER-026)";

    /** Why the listed transitions keep a route from answering, and the transition the reason names. */
    record Refusal(String reason, String transition) {}

    /** Why {@code listed} names what {@code net} does not have, in code-point order, or {@code null}. */
    static String unknownReason(PetriNet net, Collection<String> listed) {
        var unknown = sorted(listed);
        net.transitions().forEach(t -> unknown.remove(t.name()));
        if (unknown.isEmpty()) {
            return null;
        }
        return "rest transition" + (unknown.size() == 1 ? " " : "s ") + quoted(unknown) + " not in the net (VER-026)";
    }

    /**
     * Why no route may answer with {@code listed} on {@code net}, or {@code null}. Transitions are
     * checked in code-point order, the listed ones first. A {@code deadline} or {@code window}
     * transition is refused whatever {@code assumeNoReaping} says: the host reads the executor's
     * stop as rest.
     */
    static Refusal refusal(PetriNet net, Set<String> listed) {
        if (listed.isEmpty()) {
            return null;
        }
        var transitions = byName(net);
        for (var t : transitions) {
            if (!listed.contains(t.name())) {
                continue;
            }
            if (t.matchSpec() != null) {
                return new Refusal("rest transition '" + t.name() + "' is a ν-join; a step of the host matches "
                    + "no names (VER-026)", t.name());
            }
            if (!(t.timing() instanceof Timing.Immediate)) {
                return new Refusal("rest transition '" + t.name() + "' has " + timing(t) + " timing; a step of the "
                    + "host must be immediate (VER-026)", t.name());
            }
        }
        for (var t : transitions) {
            // Unlisted: every listed one is immediate here.
            if (t.timing() instanceof Timing.Deadline || t.timing() instanceof Timing.Window) {
                return new Refusal("transition '" + t.name() + "' has " + timing(t) + " timing and rest transitions "
                    + "are listed: a late executor can reap it and stop at a marking that still enables it, which a "
                    + "host would read as rest (VER-026, TIME-013)", t.name());
            }
        }
        return null;
    }

    private static String timing(Transition t) {
        return t.timing().getClass().getSimpleName().toLowerCase(Locale.ROOT);
    }

    /** The report line naming the listed transitions and the premise the verdict rests on. */
    static String note(Set<String> listed) {
        return "Rest transitions (VER-026): " + String.join(", ", sorted(listed)) + ". Each is a step of the host "
            + "that fires only at rest, so the verdict speaks for a host that takes it only at a marking where the "
            + "arcs enable no unlisted transition, no action is in flight and no token accepted from outside "
            + "before it is still waiting to enter. The verifier cannot check the host, and only a route that closes "
            + "its state graph reports a listed transition that never fires.";
    }

    /**
     * The report line on the listed transitions a closed graph never fires: those of {@code guard}
     * not in {@code fired}. {@code null} when it fires them all or none is listed.
     */
    static String neverFiredNote(RestGuard guard, Set<String> fired) {
        if (guard == null) {
            return null;
        }
        var never = sorted(guard.listed());
        never.removeAll(fired);
        if (never.isEmpty()) {
            return null;
        }
        return "  NOTE: the closed graph never fires the rest transition" + (never.size() == 1 ? " " : "s ")
            + quoted(never) + ", so the verdict covers no turn that begins with it (VER-026).";
    }

    /**
     * Why the &nu; routes decline a net on which a listed transition writes a place of
     * {@code coloured}, or {@code null}: a host may write one name twice, so the write is no fresh
     * name ([NU-010]). The first such transition and its first such place, in code-point order.
     */
    static Refusal colouredWrite(PetriNet net, Set<String> listed, Set<String> coloured) {
        if (listed.isEmpty()) {
            return null;
        }
        for (var t : byName(net)) {
            if (!listed.contains(t.name())) {
                continue;
            }
            var place = BranchOutcomes.outcomes(t).stream()
                .flatMap(o -> o.deposits().keySet().stream())
                .map(p -> p.name())
                .filter(coloured::contains)
                .min(CodePointOrder.COMPARATOR);
            if (place.isPresent()) {
                return new Refusal("rest transition '" + t.name() + "' writes the coloured place '" + place.get()
                    + "', and two inputs of a host may carry one name, so the write is not read as a fresh one "
                    + "(VER-026)", t.name());
            }
        }
        return null;
    }

    /**
     * Why Route B declines rest transitions beside environment places under {@code AlwaysAvailable}
     * or {@code Bounded(k)}, or {@code null}: an unlisted transition has an input, read or inhibitor
     * arc on one, and the graph does not count its tokens ([VER-006] AC8), so it cannot tell whether
     * the transition blocks. The first place, then the first transition, in code-point order.
     */
    static String environmentTest(
            PetriNet net, Set<String> listed, Collection<EnvironmentPlace<?>> environmentPlaces,
            EnvironmentAnalysisMode mode
    ) {
        if (listed.isEmpty() || !(mode instanceof EnvironmentAnalysisMode.AlwaysAvailable
                || mode instanceof EnvironmentAnalysisMode.Bounded)) {
            return null;
        }
        var transitions = byName(net);
        for (var p : sorted(environmentPlaces.stream().map(EnvironmentPlace::name).toList())) {
            for (var t : transitions) {
                if (listed.contains(t.name())
                        || !(t.inputSpecs().stream().anyMatch(a -> a.place().name().equals(p))
                            || t.reads().stream().anyMatch(a -> a.place().name().equals(p))
                            || t.inhibitors().stream().anyMatch(a -> a.place().name().equals(p)))) {
                    continue;
                }
                return "environment place '" + p + "' is tested by the unlisted transition '" + t.name()
                    + "' while rest transitions are listed; the name-partition state-class graph (NU-050, Route B) "
                    + "does not count its tokens, so it cannot tell whether the transition blocks one (VER-006, "
                    + "VER-026)";
            }
        }
        return null;
    }

    private static List<Transition> byName(PetriNet net) {
        var out = new ArrayList<>(net.transitions());
        out.sort(Comparator.comparing(Transition::name, CodePointOrder.COMPARATOR));
        return out;
    }

    private static TreeSet<String> sorted(Collection<String> names) {
        var out = new TreeSet<String>(CodePointOrder.COMPARATOR);
        out.addAll(names);
        return out;
    }

    private static String quoted(Collection<String> names) {
        return names.stream().map(n -> "'" + n + "'").collect(Collectors.joining(", "));
    }
}
