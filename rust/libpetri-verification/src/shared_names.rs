//! The refusal of a net in which two transitions share a name ([VER-001]). The core keeps such
//! transitions apart ([CORE-021]); the verifier takes and reports transitions by name (declared
//! mints, listed rest transitions, reapable transitions, clocks, traces), so on such a net one
//! transition could be read as the other.

use std::collections::{HashMap, HashSet};

use libpetri_core::petri_net::PetriNet;

/// Why the verifier refuses `net` ([VER-001]): the first transition, in net order, whose name
/// another transition has too. `None` when the names are unique.
pub(crate) fn shared_name_refusal(net: &PetriNet) -> Option<(String, String)> {
    let (mut seen, mut shared) = (HashSet::new(), HashSet::new());
    for t in net.transitions() {
        if !seen.insert(t.name()) {
            shared.insert(t.name());
        }
    }
    let name = net.transitions().iter().map(|t| t.name()).find(|n| shared.contains(n))?;
    Some((
        name.to_string(),
        format!(
            "transition '{name}' shares its name with another transition of the net, and the verifier \
             tells transitions apart by name (VER-001); rename one of them"
        ),
    ))
}

/// Transition for transition, how many transitions before it in net order have its name.
pub(crate) fn name_ordinals(net: &PetriNet) -> Vec<usize> {
    let mut seen: HashMap<&str, usize> = HashMap::new();
    net.transitions()
        .iter()
        .map(|t| {
            let next = seen.entry(t.name()).or_default();
            *next += 1;
            *next - 1
        })
        .collect()
}
