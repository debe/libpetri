package org.libpetri.smt.encoding;

import org.libpetri.analysis.RestGuard;
import org.libpetri.core.Transition;

import java.util.ArrayList;
import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.List;

/**
 * What each row of a {@link FlatNet} does in the guard of the rest transitions ([VER-026]), index
 * for index. Passed beside the net to every route that fires its rows; {@link #NONE} when no
 * transition is listed.
 *
 * <p>Internal API of the verifier.
 */
public final class RestRows {

    /** The role of one row, read off its source transition. */
    public enum Role {
        /** A listed transition: it fires only at rest. */
        LISTED,
        /** Holds the listed rows back while it is enabled. */
        BLOCKS,
        /** A &nu;-join: holds them back only where the route reads names. */
        JOIN,
        /** An arrival or decline step: never holds one back. */
        FREE
    }

    /** No transition is listed. */
    public static final RestRows NONE = new RestRows(List.of(), List.of());

    private final List<Role> roles;
    private final List<Transition> sources;

    private RestRows(List<Role> roles, List<Transition> sources) {
        this.roles = roles;
        this.sources = sources;
    }

    /** The roles of the rows of {@code flatNet}; {@link #NONE} for a {@code null} guard. */
    public static RestRows of(RestGuard guard, FlatNet flatNet) {
        if (guard == null) {
            return NONE;
        }
        var sources = flatNet.transitions().stream().map(FlatTransition::source).toList();
        return new RestRows(sources.stream().map(t ->
            guard.lists(t) ? Role.LISTED
                : !guard.blocks(t) ? Role.FREE
                : t.matchSpec() != null ? Role.JOIN : Role.BLOCKS).toList(), sources);
    }

    /** Whether no transition is listed. */
    public boolean isEmpty() {
        return roles.isEmpty();
    }

    /** Whether row {@code t} is a listed one. */
    public boolean listed(int t) {
        return !roles.isEmpty() && roles.get(t) == Role.LISTED;
    }

    /** The rows of {@code role}, ascending. */
    public List<Integer> rows(Role role) {
        var out = new ArrayList<Integer>();
        for (int t = 0; t < roles.size(); t++) {
            if (roles.get(t) == role) {
                out.add(t);
            }
        }
        return out;
    }

    /**
     * The rows whose enablement holds a listed row back, ascending: one per source transition,
     * since the rows of one transition share its enabling arcs. Two transitions of one name are
     * two sources ([CORE-021]). A &nu;-join counts only with {@code readsNames}.
     */
    public List<Integer> blockingRows(boolean readsNames) {
        var seen = Collections.<Transition>newSetFromMap(new IdentityHashMap<>());
        var out = new ArrayList<Integer>();
        for (int t = 0; t < roles.size(); t++) {
            boolean blocks = roles.get(t) == Role.BLOCKS || (readsNames && roles.get(t) == Role.JOIN);
            if (blocks && seen.add(sources.get(t))) {
                out.add(t);
            }
        }
        return out;
    }
}
