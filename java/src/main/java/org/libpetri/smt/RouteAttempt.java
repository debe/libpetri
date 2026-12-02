package org.libpetri.smt;

import java.util.Objects;

/**
 * One phase of the dispatch that ran ([VER-003]): what {@link SmtVerificationResult#attempts()}
 * lists, in the order the phases started.
 *
 * @param phase      the step name, as the total budget names it ([VER-013]), e.g.
 *     {@code IC3/PDR query} or {@code Route B (ν name-partition graph)}
 * @param route      the route the phase belongs to
 * @param outcome    what became of the phase
 * @param reason     why, never empty: a decided phase's method or counterexample length, else the
 *     reason the phase gave
 * @param limit      the configured limit the phase reached, or {@code null}
 * @param transition the transition the phase names (a key drain, a matched transition the
 *     name-blind counterexample fires, an undeclared mint), or {@code null}
 * @param place      the place the phase names (a key drain's key, the first place a truncation
 *     names, a name-alignment refusal's place), or {@code null}
 * @param byName     whether the phase reads names exactly: Route B, or the fixpoint query on the
 *     name-coloured encoding ([NU-053])
 */
public record RouteAttempt(
    String phase,
    SmtVerificationResult.Route route,
    Outcome outcome,
    String reason,
    Limit limit,
    String transition,
    String place,
    boolean byName
) {

    public RouteAttempt {
        Objects.requireNonNull(phase, "phase");
        Objects.requireNonNull(route, "route");
        Objects.requireNonNull(outcome, "outcome");
        Objects.requireNonNull(reason, "reason");
    }

    /** What became of one phase of the dispatch ([VER-003]). */
    public enum Outcome {
        /** The phase answered {@code Proven} or {@code Violated}, and the result carries that verdict. */
        DECIDED,
        /** The phase did not apply to this net or call, or could not run. */
        DECLINED,
        /** A graph reached its class bound without deciding. */
        TRUNCATED,
        /** The total budget ran out or the call was cancelled ([VER-013]). */
        STOPPED,
        /** The phase ran to its end without a verdict. */
        UNKNOWN,
        /** The verifier refused the call, or the verdict the phase answered. */
        REFUSED
    }

    /**
     * A configured limit an attempt reached: the option that sets it ({@code nuMaxClasses},
     * {@code enumerationMaxClasses}, {@code timeoutMs}, {@code totalBudgetMs}, {@code witnessDepth})
     * and its value.
     */
    public record Limit(String name, long value) {
        public Limit {
            Objects.requireNonNull(name, "name");
        }
    }
}
