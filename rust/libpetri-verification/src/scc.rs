/// Computes all SCCs in a graph defined by node count and successor function.
/// Uses Tarjan's algorithm, with an explicit DFS stack so graph depth is bounded by heap,
/// not by the thread stack. O(V + E) time complexity.
///
/// Returns SCCs as vectors of node indices.
pub fn compute_sccs(
    node_count: usize,
    successors: impl Fn(usize) -> Vec<usize>,
) -> Vec<Vec<usize>> {
    let mut state = TarjanState {
        index_map: vec![None; node_count],
        lowlink: vec![0; node_count],
        on_stack: vec![false; node_count],
        stack: Vec::new(),
        sccs: Vec::new(),
        next_index: 0,
    };

    for node in 0..node_count {
        if state.index_map[node].is_none() {
            strong_connect(node, &successors, &mut state);
        }
    }

    state.sccs
}

/// Finds terminal (bottom) SCCs — SCCs with no outgoing edges to other SCCs.
pub fn find_terminal_sccs(
    node_count: usize,
    successors: impl Fn(usize) -> Vec<usize>,
) -> Vec<Vec<usize>> {
    let all_sccs = compute_sccs(node_count, &successors);

    // Build a lookup: node → SCC index
    let mut node_to_scc = vec![0usize; node_count];
    for (scc_idx, scc) in all_sccs.iter().enumerate() {
        for &node in scc {
            node_to_scc[node] = scc_idx;
        }
    }

    all_sccs
        .into_iter()
        .enumerate()
        .filter(|(scc_idx, scc)| {
            // Terminal if no node has a successor in a different SCC
            !scc.iter().any(|&node| {
                successors(node)
                    .iter()
                    .any(|&succ| node_to_scc[succ] != *scc_idx)
            })
        })
        .map(|(_, scc)| scc)
        .collect()
}

struct TarjanState {
    index_map: Vec<Option<usize>>,
    lowlink: Vec<usize>,
    on_stack: Vec<bool>,
    stack: Vec<usize>,
    sccs: Vec<Vec<usize>>,
    next_index: usize,
}

/// Tarjan's DFS from `root`, iterative: each frame on `call_stack` is a node and the
/// successors it has yet to visit. A recursive DFS needs one thread-stack frame per node on
/// the current path, which overflows on long chains of states (an unbounded net easily
/// produces one as long as the class budget). SCCs, and the nodes within each, come out in
/// the same order as the recursive formulation.
fn strong_connect(root: usize, successors: &impl Fn(usize) -> Vec<usize>, state: &mut TarjanState) {
    let mut call_stack: Vec<(usize, std::vec::IntoIter<usize>)> = Vec::new();
    visit(root, successors, state, &mut call_stack);

    while let Some((v, pending)) = call_stack.last_mut() {
        let v = *v;
        if let Some(w) = pending.next() {
            if state.index_map[w].is_none() {
                // Successor not yet visited: descend
                visit(w, successors, state, &mut call_stack);
            } else if state.on_stack[w] {
                state.lowlink[v] = state.lowlink[v].min(state.index_map[w].unwrap());
            }
            continue;
        }

        // All successors done: v's lowlink is final
        call_stack.pop();

        if state.lowlink[v] == state.index_map[v].unwrap() {
            let mut scc = Vec::new();
            loop {
                let w = state.stack.pop().unwrap();
                state.on_stack[w] = false;
                scc.push(w);
                if w == v {
                    break;
                }
            }
            state.sccs.push(scc);
        }

        // Return to the parent, which takes the child's lowlink
        if let Some(&(u, _)) = call_stack.last() {
            state.lowlink[u] = state.lowlink[u].min(state.lowlink[v]);
        }
    }
}

fn visit(
    v: usize,
    successors: &impl Fn(usize) -> Vec<usize>,
    state: &mut TarjanState,
    call_stack: &mut Vec<(usize, std::vec::IntoIter<usize>)>,
) {
    state.index_map[v] = Some(state.next_index);
    state.lowlink[v] = state.next_index;
    state.next_index += 1;
    state.stack.push(v);
    state.on_stack[v] = true;
    call_stack.push((v, successors(v).into_iter()));
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn simple_cycle() {
        // A(0) -> B(1) -> C(2) -> A(0)
        let edges: Vec<Vec<usize>> = vec![vec![1], vec![2], vec![0]];
        let sccs = compute_sccs(3, |n| edges[n].clone());
        assert_eq!(sccs.len(), 1);
        assert_eq!(sccs[0].len(), 3);
    }

    #[test]
    fn linear_chain() {
        // A(0) -> B(1) -> C(2)
        let edges: Vec<Vec<usize>> = vec![vec![1], vec![2], vec![]];
        let sccs = compute_sccs(3, |n| edges[n].clone());
        assert_eq!(sccs.len(), 3);
        for scc in &sccs {
            assert_eq!(scc.len(), 1);
        }
    }

    #[test]
    fn multiple_sccs() {
        // Two cycles: {0,1} and {2,3}, 0 -> 2
        let edges: Vec<Vec<usize>> = vec![vec![1, 2], vec![0], vec![3], vec![2]];
        let sccs = compute_sccs(4, |n| edges[n].clone());
        assert_eq!(sccs.len(), 2);
    }

    #[test]
    fn single_node() {
        let sccs = compute_sccs(1, |_| vec![]);
        assert_eq!(sccs.len(), 1);
        assert!(sccs[0].contains(&0));
    }

    #[test]
    fn terminal_sccs() {
        // A(0) -> B(1) -> C(2) -> B(1), {B,C} is terminal
        let edges: Vec<Vec<usize>> = vec![vec![1], vec![2], vec![1]];
        let terminal = find_terminal_sccs(3, |n| edges[n].clone());
        assert_eq!(terminal.len(), 1);
        let scc = &terminal[0];
        assert!(scc.contains(&1));
        assert!(scc.contains(&2));
        assert!(!scc.contains(&0));
    }

    #[test]
    fn all_terminal_when_isolated() {
        // A(0) -> A(0), B(1) -> B(1)
        let edges: Vec<Vec<usize>> = vec![vec![0], vec![1]];
        let terminal = find_terminal_sccs(2, |n| edges[n].clone());
        assert_eq!(terminal.len(), 2);
    }

    /// Long enough that a recursive DFS overflows a test thread's 2 MiB stack.
    const DEEP: usize = 500_000;

    #[test]
    fn deep_chain_does_not_overflow_the_stack() {
        // 0 -> 1 -> ... -> DEEP-1
        let sccs = compute_sccs(DEEP, |n| if n + 1 < DEEP { vec![n + 1] } else { vec![] });
        assert_eq!(sccs.len(), DEEP);
        assert_eq!(sccs[0], vec![DEEP - 1]);
        assert_eq!(sccs[DEEP - 1], vec![0]);

        let terminal = find_terminal_sccs(DEEP, |n| if n + 1 < DEEP { vec![n + 1] } else { vec![] });
        assert_eq!(terminal, vec![vec![DEEP - 1]]);
    }

    #[test]
    fn deep_cycle_is_one_scc() {
        let sccs = compute_sccs(DEEP, |n| vec![(n + 1) % DEEP]);
        assert_eq!(sccs.len(), 1);
        assert_eq!(sccs[0].len(), DEEP);
    }

    #[test]
    fn empty_graph() {
        let sccs = compute_sccs(0, |_| vec![]);
        assert!(sccs.is_empty());

        let terminal = find_terminal_sccs(0, |_| vec![]);
        assert!(terminal.is_empty());
    }
}
