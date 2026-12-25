/**
 * @module rest-transitions
 *
 * Rest transitions ([VER-026]): transitions of the verified net that model a step of the host,
 * which the host takes only once the net is at rest. A listed transition fires only at a marking
 * whose arcs enable no transition that *blocks*.
 *
 * The guard reads the tokens a marking holds. It is not the quiescence predicate, which also
 * counts a token that could still be injected ([VER-006]) and leaves out a reapable transition
 * ([TIME-013]): reading that one here would hold back a step the host takes.
 */
import type { PetriNet } from '../core/petri-net.js';
import type { Transition } from '../core/transition.js';
import type { EnvironmentPlace } from '../core/place.js';
import type { EnvironmentAnalysisMode } from './analysis/environment-analysis-mode.js';
import type { FlatNet } from './encoding/flat-net.js';
import { outcomes } from './analysis/branch-outcomes.js';
import { compareCodePoints } from '../core/internal/code-point-order.js';

/** The listed transitions of a verification, and the arrival and decline steps that never block one. */
export interface RestGuard {
  readonly listed: ReadonlySet<string>;
  /** The injection and decline steps of the `arrivals` closure ([VER-006]). */
  readonly arrivalSteps: ReadonlySet<string>;
}

/** Whether an enabled `t` holds a listed transition back. A ν-join is the route's to judge. */
export function blocksRest(guard: RestGuard, t: Transition): boolean {
  return !guard.listed.has(t.name) && !guard.arrivalSteps.has(t.name);
}

/**
 * What a flat row does in the guard: `listed` rows are guarded, `blocks` rows hold them back,
 * `join` rows hold them back only where the route reads names, `free` rows (arrivals) never do.
 */
export type RestRole = 'listed' | 'blocks' | 'join' | 'free';

/** The role of every flat row, read off its source transition. */
export function restRoles(guard: RestGuard, flatNet: FlatNet): RestRole[] {
  return flatNet.transitions.map(({ source }) =>
    guard.listed.has(source.name) ? 'listed'
      : !blocksRest(guard, source) ? 'free'
        : source.matchSpec !== null ? 'join' : 'blocks');
}

/** The listed rows of `flatNet`, ascending; empty when no transition is listed. */
export function listedRows(flatNet: FlatNet): number[] {
  return (flatNet.restRoles ?? []).flatMap((role, t) => (role === 'listed' ? [t] : []));
}

/**
 * The rows whose enablement holds a listed row back, ascending: one per source transition, since
 * the rows of one transition share its enabling arcs. Two transitions of one name are two sources
 * ([CORE-021]). A ν-join counts only with `readsNames`.
 */
export function blockingRows(flatNet: FlatNet, readsNames: boolean): number[] {
  const seen = new Set<Transition>();
  const rows: number[] = [];
  flatNet.restRoles?.forEach((role, t) => {
    if (role !== 'blocks' && !(readsNames && role === 'join')) return;
    const { source } = flatNet.transitions[t]!;
    if (seen.has(source)) return;
    seen.add(source);
    rows.push(t);
  });
  return rows;
}

const quoted = (names: Iterable<string>): string => [...names].map(n => `'${n}'`).join(', ');

/** Why `listed` does not name transitions of `net`, or `null`; the unknown names in code-point order. */
export function unknownRestReason(net: PetriNet, listed: Iterable<string>): string | null {
  const inNet = new Set([...net.transitions].map(t => t.name));
  const unknown = [...new Set([...listed].filter(n => !inNet.has(n)))].sort(compareCodePoints);
  if (unknown.length === 0) return null;
  return `rest transition${unknown.length === 1 ? '' : 's'} ${quoted(unknown)} not in the net (VER-026)`;
}

/** Why the listed transitions cannot be verified against an open-net contract ([VER-022]). */
export const REST_IN_OPEN_NET =
  'rest transitions cannot be listed for a verification against an open-net contract (VER-022, VER-026)';

/**
 * Why no route may answer with `listed` on `net`, naming the transition, or `null`. Transitions
 * are checked in code-point order, the listed ones first. A `deadline` or `window` transition is
 * refused whatever `assumeNoReaping` says: the host reads the executor's stop as rest.
 */
export function restRefusal(net: PetriNet, listed: ReadonlySet<string>): { reason: string; transition: string } | null {
  if (listed.size === 0) return null;
  const transitions = [...net.transitions].sort((a, b) => compareCodePoints(a.name, b.name));
  for (const t of transitions) {
    if (!listed.has(t.name)) continue;
    if (t.matchSpec !== null) {
      return { transition: t.name, reason: `rest transition '${t.name}' is a ν-join; a step of the host matches no names (VER-026)` };
    }
    if (t.timing.type !== 'immediate') {
      return {
        transition: t.name,
        reason: `rest transition '${t.name}' has ${t.timing.type} timing; a step of the host must be immediate (VER-026)`,
      };
    }
  }
  for (const t of transitions) {
    if (listed.has(t.name) || (t.timing.type !== 'deadline' && t.timing.type !== 'window')) continue;
    return {
      transition: t.name,
      reason: `transition '${t.name}' has ${t.timing.type} timing and rest transitions are listed: a late executor ` +
        'can reap it and stop at a marking that still enables it, which a host would read as rest (VER-026, TIME-013)',
    };
  }
  return null;
}

/** The report line naming the listed transitions and the premise the verdict rests on. */
export function restNote(listed: ReadonlySet<string>): string {
  return `Rest transitions (VER-026): ${[...listed].sort(compareCodePoints).join(', ')}. Each is a step of the host ` +
    'that fires only at rest, so the verdict speaks for a host that takes it only at a marking where the arcs ' +
    'enable no unlisted transition, no action is in flight and no token accepted from outside before it is ' +
    'still waiting to enter. The verifier cannot check the host, and only a route that closes its state graph ' +
    'reports a listed transition that never fires.';
}

/** The report line on listed transitions a closed graph never fires. */
export function restNeverFiredNote(names: readonly string[]): string {
  return `  NOTE: the closed graph never fires the rest transition${names.length === 1 ? '' : 's'} ${quoted(names)}, ` +
    'so the verdict covers no turn that begins with it (VER-026).';
}

/** The listed transitions not in `fired`, in code-point order. */
export function restNeverFired(guard: RestGuard, fired: ReadonlySet<string>): string[] {
  return [...guard.listed].filter(n => !fired.has(n)).sort(compareCodePoints);
}

/**
 * Why the ν routes decline a net on which a listed transition writes a place of `coloured`, or
 * `null`: a host may write one name twice, so the write is no fresh name ([NU-010]). The first
 * such transition and its first such place, in code-point order.
 */
export function restColouredWrite(
  net: PetriNet, listed: ReadonlySet<string>, coloured: ReadonlySet<string>,
): { reason: string; transition: string } | null {
  if (listed.size === 0) return null;
  for (const t of [...net.transitions].sort((a, b) => compareCodePoints(a.name, b.name))) {
    if (!listed.has(t.name)) continue;
    const place = outcomes(t).flatMap(o => o.deposits.map(d => d.place.name))
      .filter(p => coloured.has(p)).sort(compareCodePoints)[0];
    if (place === undefined) continue;
    return {
      transition: t.name,
      reason: `rest transition '${t.name}' writes the coloured place '${place}', and two inputs of a host may ` +
        'carry one name, so the write is not read as a fresh one (VER-026)',
    };
  }
  return null;
}

/**
 * Why Route B declines rest transitions beside environment places under `alwaysAvailable()` or
 * `bounded(k)`, or `null`: an unlisted transition has an input, read or inhibitor arc on one, and
 * the graph does not count its tokens ([VER-006] AC8), so it cannot tell whether the transition
 * blocks. The first place, then the first transition, in code-point order.
 */
export function restEnvironmentTest(
  net: PetriNet,
  listed: ReadonlySet<string>,
  environmentPlaces: ReadonlySet<EnvironmentPlace<any>>,
  mode: EnvironmentAnalysisMode,
): string | null {
  if (listed.size === 0 || (mode.type !== 'always-available' && mode.type !== 'bounded')) return null;
  const transitions = [...net.transitions]
    .filter(t => !listed.has(t.name))
    .sort((a, b) => compareCodePoints(a.name, b.name));
  for (const p of [...new Set([...environmentPlaces].map(e => e.place.name))].sort(compareCodePoints)) {
    const t = transitions.find(t =>
      t.inputSpecs.some(s => s.place.name === p)
      || t.reads.some(a => a.place.name === p)
      || t.inhibitors.some(a => a.place.name === p));
    if (t !== undefined) {
      return `environment place '${p}' is tested by the unlisted transition '${t.name}' while rest transitions are ` +
        'listed; the name-partition state-class graph (NU-050, Route B) does not count its tokens, so it cannot ' +
        'tell whether the transition blocks one (VER-006, VER-026)';
    }
  }
  return null;
}
