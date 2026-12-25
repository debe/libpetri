package org.libpetri.analysis;

import org.libpetri.core.Transition;

import java.util.List;
import java.util.Set;

/**
 * The rest transitions of a verification ([VER-026]): transitions of the verified net that model a
 * step of the host, which the host takes only once the net is at rest. A listed transition fires
 * only at a marking whose arcs enable no transition that <em>blocks</em>.
 *
 * <p>The guard reads the tokens a marking holds. It is not the quiescence predicate, which also
 * counts a token that could still be injected ([VER-006]) and leaves out a reapable transition
 * ([TIME-013]): reading that one here would hold back a step the host takes.
 *
 * <p>Internal API of the verifier, which passes {@code null} when no transition is listed.
 *
 * @param listed       the listed transitions, by name
 * @param arrivalSteps the injection and decline steps of the {@code arrivals} closure ([VER-006]),
 *                     by name; none of them blocks
 */
public record RestGuard(Set<String> listed, Set<String> arrivalSteps) {

    public RestGuard {
        listed = Set.copyOf(listed);
        arrivalSteps = Set.copyOf(arrivalSteps);
    }

    /** Whether {@code t} is a listed transition. */
    public boolean lists(Transition t) {
        return listed.contains(t.name());
    }

    /** Whether an enabled {@code t} holds a listed transition back. A &nu;-join is the route's to judge. */
    public boolean blocks(Transition t) {
        return !lists(t) && !arrivalSteps.contains(t.name());
    }

    /** Whether some transition of {@code enabled} blocks, so that no listed one may fire. */
    boolean working(List<Transition> enabled) {
        for (var t : enabled) {
            if (blocks(t)) {
                return true;
            }
        }
        return false;
    }
}
