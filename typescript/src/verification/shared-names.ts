/**
 * The refusal of a net in which two transitions share a name ([VER-001]). The core keeps such
 * transitions apart ([CORE-021]); the verifier takes and reports transitions by name (declared
 * mints, listed rest transitions, reapable transitions, clocks, traces), so on such a net one
 * transition could be read as the other.
 */
import type { PetriNet } from '../core/petri-net.js';
import type { Transition } from '../core/transition.js';

/**
 * Why the verifier refuses `net` ([VER-001]): the first transition, in net order, whose name
 * another transition has too. `null` when the names are unique.
 */
export function sharedNameRefusal(net: PetriNet): { readonly transition: string; readonly reason: string } | null {
  const seen = new Set<string>();
  const shared = new Set<string>();
  for (const { name } of net.transitions) (seen.has(name) ? shared : seen).add(name);
  for (const { name } of net.transitions) {
    if (!shared.has(name)) continue;
    return {
      transition: name,
      reason: `transition '${name}' shares its name with another transition of the net, and the verifier `
        + 'tells transitions apart by name (VER-001); rename one of them',
    };
  }
  return null;
}

/** Each transition of `net`, in net order, with how many before it have its name. */
export function nameOrdinals(net: PetriNet): [Transition, number][] {
  const seen = new Map<string, number>();
  return [...net.transitions].map(t => {
    const k = seen.get(t.name) ?? 0;
    seen.set(t.name, k + 1);
    return [t, k];
  });
}
