package org.libpetri.analysis;

import org.junit.jupiter.api.Test;

import java.util.HashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.stream.IntStream;

import static org.junit.jupiter.api.Assertions.*;

/**
 * Tarjan SCC analysis. Mirrors {@code rust/libpetri-verification/src/scc.rs} tests and
 * {@code typescript/tests/verification/analysis/scc-analyzer.test.ts}, plus graphs deeper
 * than a thread stack can recurse through.
 */
class SCCAnalyzerTest {

    /** Long enough that a recursive DFS overflows a default thread stack. */
    private static final int DEEP = 500_000;

    private static Set<Integer> nodes(int n) {
        var set = new LinkedHashSet<Integer>();
        IntStream.range(0, n).forEach(set::add);
        return set;
    }

    /** 0 -> 1 -> ... -> n-1, closed back to 0 when {@code cycle}. */
    private static Map<Integer, Set<Integer>> chain(int n, boolean cycle) {
        var edges = new HashMap<Integer, Set<Integer>>();
        for (int i = 0; i + 1 < n; i++) edges.put(i, Set.of(i + 1));
        if (cycle && n > 0) edges.put(n - 1, Set.of(0));
        return edges;
    }

    @Test
    void simpleCycle() {
        var sccs = SCCAnalyzer.computeSCCs(nodes(3), chain(3, true));
        assertEquals(List.of(Set.of(0, 1, 2)), sccs);
    }

    @Test
    void linearChain_emitsSinkFirst() {
        var sccs = SCCAnalyzer.computeSCCs(nodes(3), chain(3, false));
        assertEquals(List.of(Set.of(2), Set.of(1), Set.of(0)), sccs);
    }

    @Test
    void multipleSccs() {
        // Two cycles: {0,1} and {2,3}, 0 -> 2
        Map<Integer, Set<Integer>> edges = Map.of(0, Set.of(1, 2), 1, Set.of(0), 2, Set.of(3), 3, Set.of(2));
        var sccs = SCCAnalyzer.computeSCCs(nodes(4), edges);
        assertEquals(Set.of(Set.of(0, 1), Set.of(2, 3)), Set.copyOf(sccs));
        assertEquals(Set.of(2, 3), sccs.getFirst(), "a successor SCC is emitted before its predecessor");
    }

    @Test
    void singleNode() {
        assertEquals(List.of(Set.of(0)), SCCAnalyzer.computeSCCs(nodes(1), Map.of()));
    }

    @Test
    void terminalSccs() {
        // 0 -> 1 -> 2 -> 1, {1,2} is terminal
        Map<Integer, Set<Integer>> edges = Map.of(0, Set.of(1), 1, Set.of(2), 2, Set.of(1));
        assertEquals(List.of(Set.of(1, 2)), SCCAnalyzer.findTerminalSCCs(nodes(3), edges));
    }

    @Test
    void allTerminalWhenIsolated() {
        Map<Integer, Set<Integer>> edges = Map.of(0, Set.of(0), 1, Set.of(1));
        assertEquals(2, SCCAnalyzer.findTerminalSCCs(nodes(2), edges).size());
    }

    @Test
    void emptyGraph() {
        assertTrue(SCCAnalyzer.computeSCCs(Set.<Integer>of(), Map.of()).isEmpty());
        assertTrue(SCCAnalyzer.findTerminalSCCs(Set.<Integer>of(), Map.of()).isEmpty());
    }

    @Test
    void deepChain_doesNotOverflowTheStack() {
        var edges = chain(DEEP, false);
        var sccs = SCCAnalyzer.computeSCCs(nodes(DEEP), edges);
        assertEquals(DEEP, sccs.size());
        assertEquals(Set.of(DEEP - 1), sccs.getFirst());
        assertEquals(Set.of(0), sccs.getLast());
        assertEquals(List.of(Set.of(DEEP - 1)), SCCAnalyzer.findTerminalSCCs(nodes(DEEP), edges));
    }

    @Test
    void deepCycle_isOneScc() {
        var sccs = SCCAnalyzer.computeSCCs(nodes(DEEP), chain(DEEP, true));
        assertEquals(1, sccs.size());
        assertEquals(DEEP, sccs.getFirst().size());
    }
}
