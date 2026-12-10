/**
 * Strongly Connected Component analysis using Tarjan's algorithm.
 * Generic over node type T. Uses a key function for Map-based lookups.
 */

/**
 * Computes all SCCs in a graph. O(V + E) via Tarjan's algorithm, with an explicit DFS
 * stack so graph depth is bounded by heap, not by the call stack.
 */
export function computeSCCs<T>(
  nodes: Iterable<T>,
  successors: (node: T) => Iterable<T>,
): Set<T>[] {
  const nodeArray = [...nodes];
  const indexMap = new Map<T, number>();
  const lowlink = new Map<T, number>();
  const onStack = new Set<T>();
  const stack: T[] = [];
  const sccs: Set<T>[] = [];
  let index = 0;

  // A DFS frame: a node and the successors it has not yet visited.
  interface Frame {
    readonly node: T;
    readonly pending: Iterator<T>;
  }

  function visit(v: T, callStack: Frame[]): void {
    indexMap.set(v, index);
    lowlink.set(v, index);
    index++;
    stack.push(v);
    onStack.add(v);
    callStack.push({ node: v, pending: successors(v)[Symbol.iterator]() });
  }

  // Tarjan's DFS from `root`, iterative: a recursive DFS needs one call frame per node on
  // the current path, which exceeds the engine's stack on long chains of states (an
  // unbounded net easily produces one as long as the class budget). SCCs, and the nodes
  // within each, come out in the same order as the recursive formulation.
  function strongConnect(root: T): void {
    const callStack: Frame[] = [];
    visit(root, callStack);

    while (callStack.length > 0) {
      const frame = callStack[callStack.length - 1]!;
      const v = frame.node;

      const next = frame.pending.next();
      if (!next.done) {
        const w = next.value;
        if (!indexMap.has(w)) {
          // Successor not yet visited: descend
          visit(w, callStack);
        } else if (onStack.has(w)) {
          lowlink.set(v, Math.min(lowlink.get(v)!, indexMap.get(w)!));
        }
        continue;
      }

      // All successors done: v's lowlink is final
      callStack.pop();

      if (lowlink.get(v) === indexMap.get(v)) {
        const scc = new Set<T>();
        let w: T;
        do {
          w = stack.pop()!;
          onStack.delete(w);
          scc.add(w);
        } while (w !== v);
        sccs.push(scc);
      }

      // Return to the parent, which takes the child's lowlink
      const parent = callStack[callStack.length - 1];
      if (parent !== undefined) {
        lowlink.set(parent.node, Math.min(lowlink.get(parent.node)!, lowlink.get(v)!));
      }
    }
  }

  for (const node of nodeArray) {
    if (!indexMap.has(node)) {
      strongConnect(node);
    }
  }

  return sccs;
}

/** Finds terminal (bottom) SCCs — SCCs with no outgoing edges to other SCCs. */
export function findTerminalSCCs<T>(
  nodes: Iterable<T>,
  successors: (node: T) => Iterable<T>,
): Set<T>[] {
  const allSCCs = computeSCCs(nodes, successors);

  const terminal: Set<T>[] = [];
  for (const scc of allSCCs) {
    let isTerminal = true;
    for (const node of scc) {
      for (const succ of successors(node)) {
        if (!scc.has(succ)) {
          isTerminal = false;
          break;
        }
      }
      if (!isTerminal) break;
    }
    if (isTerminal) {
      terminal.push(scc);
    }
  }

  return terminal;
}
