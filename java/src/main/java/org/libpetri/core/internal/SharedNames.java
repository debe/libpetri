package org.libpetri.core.internal;

import java.util.HashSet;

import org.libpetri.core.PetriNet;

/**
 * The refusal of a net in which two transitions share a name ([VER-001]). The core keeps such
 * transitions apart ([CORE-021]); the verifier takes and reports transitions by name (declared
 * mints, listed rest transitions, reapable transitions, clocks, traces), so on such a net one
 * transition could be read as the other.
 */
public final class SharedNames {

    /** The transition the refusal names, and the reason. */
    public record Refusal(String transition, String reason) {}

    private SharedNames() {}

    /**
     * Why the verifier refuses {@code net} ([VER-001]): the first transition, in net order, whose
     * name another transition has too. {@code null} when the names are unique.
     */
    public static Refusal refusal(PetriNet net) {
        var seen = new HashSet<String>();
        var shared = new HashSet<String>();
        for (var t : net.transitions()) {
            if (!seen.add(t.name())) {
                shared.add(t.name());
            }
        }
        for (var t : net.transitions()) {
            if (shared.contains(t.name())) {
                return new Refusal(t.name(), "transition '" + t.name() + "' shares its name with another "
                    + "transition of the net, and the verifier tells transitions apart by name (VER-001); "
                    + "rename one of them");
            }
        }
        return null;
    }
}
