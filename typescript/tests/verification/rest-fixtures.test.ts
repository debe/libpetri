import { describe, expect, it } from 'vitest';
import { readFileSync } from 'node:fs';
import { dirname, resolve, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { SmtVerifier } from '../../src/verification/smt-verifier.js';
import {
  deadlockFree, joinedOrDeadLettered, nameAligned, placeBound, unreachable, type SmtProperty,
} from '../../src/verification/smt-property.js';
import { alwaysAvailable, arrivals, bounded, type EnvironmentAnalysisMode } from '../../src/verification/analysis/environment-analysis-mode.js';
import { PetriNet } from '../../src/core/petri-net.js';
import { Transition } from '../../src/core/transition.js';
import { environmentPlace, place } from '../../src/core/place.js';
import { exactly, one } from '../../src/core/in.js';
import { andPlaces, outPlace } from '../../src/core/out.js';
import { matchKey, matchSpec } from '../../src/core/match-spec.js';
import { nameId } from '../../src/core/name.js';
import { deadline, delayed, exact, window, type Timing } from '../../src/core/timing.js';
import { produces } from '../fixtures/producing-actions.js';
import { compareScript } from '../fixtures/script-parity.js';
import { describeZ3 } from '../fixtures/z3.js';

/**
 * The shared [VER-026] fixtures (`spec/verification-fixtures/rest-fixtures.json`; its `$comment`
 * is the schema): every language answers them alike, and the ones marked `scripts` send the same
 * solver text.
 */
const directory = resolve(dirname(fileURLToPath(import.meta.url)), '../../../spec/verification-fixtures');
const fixtures: any[] = JSON.parse(readFileSync(join(directory, 'rest-fixtures.json'), 'utf8')).fixtures;

/** The options passed on under their own name. */
const SCALARS = [
  'linearBound', 'enumerationMaxClasses', 'stateEquationPhase', 'stateEquation', 'firingBound', 'witnessDepth',
  'partialOrderReduction', 'assumeNoReaping', 'assumeAtomicFiring', 'nuMaxClasses', 'timedCounterexampleCheck', 'fragmentMode', 'prioritySemantics',
];
const PLACE_LISTS = ['sinkPlaces', 'budgetPlaces', 'carrierPlaces'];
const FIELDS = new Set([
  'id', 'transitions', 'marking', 'property', 'restTransitions', 'environmentPlaces', 'environmentMode', 'mintTransitions',
  'scripts', 'expected', ...SCALARS, ...PLACE_LISTS,
]);

function timing(t: any): Timing {
  switch (t.type) {
    case 'delayed': return delayed(t.afterMs);
    case 'exact': return exact(t.atMs);
    case 'deadline': return deadline(t.byMs);
    case 'window': return window(t.earliestMs, t.latestMs);
    default: throw new Error(`unmapped timing '${t.type}'`);
  }
}

function netOf(f: any): PetriNet {
  const b = PetriNet.builder(f.id);
  for (const row of f.transitions) {
    const ins = (row.in ?? []).map((n: string) => place<unknown>(n));
    let t = Transition.builder(row.name).inputs(...ins.map((p: any) => ((row.match ?? 1) > 1 ? exactly(row.match, p) : one(p))));
    if (row.match !== undefined) t = t.match(matchSpec(...ins.map((p: any) => matchKey(p, (v: unknown) => nameId(String(v))))));
    const outs = (row.out ?? []).map((n: string) => place(n));
    if (outs.length > 0) t = t.outputs(outs.length === 1 ? outPlace(outs[0]!) : andPlaces(...outs)).action(produces());
    for (const n of row.read ?? []) t = t.read(place(n));
    for (const n of row.inhibit ?? []) t = t.inhibitor(place(n));
    for (const n of row.reset ?? []) t = t.reset(place(n));
    if (row.timing !== undefined) t = t.timing(timing(row.timing));
    if (row.priority !== undefined) t = t.priority(row.priority);
    b.transition(t.build());
  }
  return b.build();
}

function propertyOf(p: any): SmtProperty {
  switch (p.type) {
    case 'deadlock-free': return deadlockFree();
    case 'place-bound': return placeBound(place(p.place), p.bound);
    case 'unreachable': return unreachable(new Set(p.places.map((n: string) => place(n))));
    case 'joined-or-dead-lettered': return joinedOrDeadLettered(place(p.pending));
    case 'name-aligned': return nameAligned(...(p.places.map((n: string) => place(n)) as [any]));
    default: throw new Error(`unmapped property '${p.type}'`);
  }
}

function environmentMode(m: any): EnvironmentAnalysisMode {
  switch (m.type) {
    case 'always-available': return alwaysAvailable();
    case 'bounded': return bounded(m.maxTokens);
    case 'arrivals': return arrivals(m.minTokens, m.maxTokens);
    default: throw new Error(`unmapped environment mode '${m.type}'`);
  }
}

function verifierOf(f: any): SmtVerifier {
  const v: any = SmtVerifier.forNet(netOf(f))
    .initialMarking(m => { for (const [n, k] of Object.entries(f.marking)) m.tokens(place(n), k as number); })
    .property(propertyOf(f.property)).timeout(20_000);
  if (f.restTransitions.length > 0) v.restTransitions(...f.restTransitions);
  if (f.environmentPlaces !== undefined) {
    v.environmentPlaces(...f.environmentPlaces.map((n: string) => environmentPlace(n))).environmentMode(environmentMode(f.environmentMode));
  }
  if (f.mintTransitions !== undefined) v.mintTransitions(...f.mintTransitions);
  for (const k of PLACE_LISTS) if (f[k] !== undefined) v[k](...f[k].map((n: string) => place(n)));
  for (const k of SCALARS) if (f[k] !== undefined) v[k](f[k]);
  return v;
}

describeZ3('VER-026 shared fixtures', () => {
  for (const f of fixtures) {
    it(f.id, async () => {
      expect(Object.keys(f).filter(k => !FIELDS.has(k)), 'fields this runner does not know').toEqual([]);
      const e = f.expected;
      const r = await verifierOf(f).verify();
      expect(r.verdict.type, r.report).toBe(e.verdict);
      expect(r.route).toBe(e.route);
      if (e.classes !== undefined) expect(Number(/tate classes: (\d+)/.exec(r.report)?.[1])).toBe(e.classes);
      if (e.trace !== undefined) expect(r.counterexampleTransitions).toEqual(e.trace);
      if (e.confirmed !== undefined) expect(r.counterexampleConfirmed).toBe(e.confirmed);
      if (e.timing !== undefined) expect(r.counterexampleTiming).toBe(e.timing);
      if (e.reasonContains !== undefined) expect((r.verdict as { reason: string }).reason).toContain(e.reasonContains);
      expect(r.attempts!.find(a => a.transition !== null)?.transition).toBe(e.attemptTransition);
      // A phase that sent its runs without the guard would get back one the guarded replay rejects.
      expect(r.attempts!.filter(a => a.reason?.includes('did not replay under the exact semantics'))).toEqual([]);
      expect(r.report.split('\n').filter(l => l.includes('VER-026'))).toEqual(e.report ?? []);
    });
  }
});

describe('VER-026 script parity with the Rust goldens (VER-013 AC1)', () => {
  for (const f of fixtures.filter(f => f.scripts === true)) {
    it(f.id, () => {
      const scripts = verifierOf(f).encodeScripts();
      const dir = join(directory, 'scripts', f.id);
      compareScript(f.id, join(dir, 'horn.smt2'), scripts.horn);
      compareScript(f.id, join(dir, 'certificate.smt2'), scripts.certificate);
      compareScript(f.id, join(dir, 'bound.smt2'), scripts.bound);
      compareScript(f.id, join(dir, 'state-equation.smt2'), scripts.stateEquation);
      compareScript(f.id, join(dir, 'witness.smt2'), scripts.witness);
    });
  }
});
