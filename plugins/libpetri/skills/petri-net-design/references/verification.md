# Verification reference

How to make a net provable, which route proves what, and what silently destroys a proof.

## Contents

1. [What is checkable](#1-what-is-checkable)
2. [The three routes](#2-the-three-routes)
2a. [Actions in flight: the two-step split](#2a-actions-in-flight-the-two-step-split)
3. [P-invariants and semiflows: why proofs scale](#3-p-invariants-and-semiflows-why-proofs-scale)
4. [Environment modes and the vacuity guard](#4-environment-modes-and-the-vacuity-guard)
5. [What makes a net unprovable](#5-what-makes-a-net-unprovable)
6. [Design choices that keep proofs cheap](#6-design-choices-that-keep-proofs-cheap)
7. [Reading a verdict](#7-reading-a-verdict)
8. [Wiring proofs into the build](#8-wiring-proofs-into-the-build)
9. [Verifier knobs and what they promise](#9-verifier-knobs-and-what-they-promise)
10. [Assertion discipline](#10-assertion-discipline)
11. [When a query does not close](#11-when-a-query-does-not-close)
12. [Whole net versus slices](#12-whole-net-versus-slices)
13. [State-class analysis: what is sound under a cap](#13-state-class-analysis-what-is-sound-under-a-cap)
13a. [`verify()` throws on a bug, and that is deliberate](#13a-verify-throws-on-a-bug-and-that-is-deliberate)
14. [Proofs do not test action code](#14-proofs-do-not-test-action-code)

---

## 1. What is checkable

| Property | Question it answers |
|---|---|
| `DeadlockFree` | can the net reach a quiescent marking that still holds a token outside the declared sinks? |
| `TerminatesAtSink` | does every quiescent marking have at least one declared sink marked? |
| `MutualExclusion(places)` | can two of these places hold tokens at the same time? |
| `PlaceBound(place, k)` | can this place ever hold more than k tokens? |
| `Unreachable(places)` | can all of these be non-empty simultaneously? |
| `QuiescentCount(places, min, max, waivedBy)` | does every quiescent marking hold `min..max` tokens across these places? The lower bound is waived while a `waivedBy` place (a halt marker) is marked; the upper bound never is. |
| `BranchPlaceBound(place, k)` | ν: can more than k tokens of one correlation name pile up here? |
| `JoinedOrDeadLettered(pending)` | ν: is every forked name eventually joined or dead-lettered? |

A result carries a verdict (`Proven` with proof method and inductive invariant, `Violated` with a counterexample trace of markings and transitions, or `Unknown` with a reason), the route that decided it, `attempts` (one entry per route that ran, in order: phase, outcome, reason, and the limit it hit with its value), the discovered P-invariants, and statistics (VER-002, VER-003). `byName` (`by_name()` in Rust and Python) says whether the verdict was decided name-exactly, by Route B or the name-coloured query.

### The two stop-condition properties (VER-002, changed in the 5.0 wave)

`DeadlockFree` is **strict**: the error condition is *quiescent* and *some marked place is not a
declared sink*. It answers "is anything stranded". Before the 5.0 wave the condition was
*quiescent* and *no sink holds a token*, so a single token resting in any one declared sink
excused every other token in the marking, which is the opposite of what the name promises. That
older, permissive predicate still exists under its own name, `TerminatesAtSink`: *every quiescent
marking has at least one declared sink marked*.

**The two are not ordered by strength. They invert on the empty marking**, which is why both
exist and why neither could be dropped:

| quiescent marking | `DeadlockFree` | `TerminatesAtSink` |
|---|---|---|
| `{done:1, stuck:1}`, `done` a sink | violated | proven |
| `{}`, fully drained | proven | violated |

So a net that drains completely is deadlock-free, and a net that parks one token in a sink
place while another sits stranded upstream is not. Pick the one that states your intent, and say
which. If the claim you mean is "a token in a sink place is a legitimate stop", that is
`TerminatesAtSink`:

```java
SmtVerifier.forNet(net).property(SmtProperty.terminatesAtSink())        // Java
```
```ts
SmtVerifier.forNet(net).property(terminatesAtSink()).sinkPlaces(done)   // TypeScript
```
```rust
SmtProperty::terminates_at_sink()                                       // Rust
```
```python
lp.terminates_at_sink()                                                 # Python
```

**Declare sink places for a net that is meant to come to rest**, and declare *every* place it
may legitimately rest in, not a representative one. Under the strict reading the list is load
bearing in both directions: a resting place you forget to declare is reported as stranded, and a
place you declare that is not really a resting place excuses a token that should have moved on. With no sinks
declared at all, `DeadlockFree` degenerates to "any quiescent marking still holding a token",
which is what most closed nets already assumed.

Every violation is a token stranded outside your declared sinks, which is the thing you wanted
found.

## 2. The three routes

### Route A: SMT, IC3/PDR over an untimed abstraction (VER-001, VER-004)

Pipeline: flatten `Xor` into virtual transitions (VER-021), run the structural pre-check, compute P-invariants from the incidence matrix, encode as constrained Horn clauses, hand to Z3 Spacer, decode.

- **Untimed.** Timing only restricts behaviour, so `Proven` on the untimed net holds for the timed net. Nothing proved here is *about* time.
- **Deadline reaping counts as rest (TIME-013, VER-002).** A late executor reaps a `deadline` / `window` transition and keeps its tokens, so the run can stop where that transition is still enabled. Every quiescence property therefore treats a marking whose enabled transitions are all `deadline` / `window` ones as quiescent. A `deadlockFree` that turns `Violated` with the empty trace on a net whose only way forward is a deadline transition is this, not a modelling bug: give the flow an `immediate` or `delayed` path (a fallback, a retry) wherever a deadline can lapse, or opt out with `assumeNoReaping(true)`, whose report then says the verdict assumes no transition is reaped. On a ν-net answered by Route B the opt-out also reads every action as taking no time, and the report says that too.
- **Value-blind.** Every value-dependent choice (which `Xor` branch the action writes, which token a correlated input picks) is over-approximated as freely available.
- Therefore `Proven` is trustworthy, `Violated` on the over-approximating path may be spurious, and `Unknown` is common.
- Transport (VER-013): one `z3` process per query, SMT-LIB2 on stdin, `fp.engine=spacer`. `z3` on `PATH` or `LIBPETRI_Z3`, 4.8.0 or newer. All four languages emit byte-identical scripts. `LIBPETRI_SMT_DUMP=<dir>` keeps every script and reply of a run, which is the fastest way to see what the encoder actually asked.

### Route B: state-class graph, Berthomieu-Diaz (VER-010, VER-011, VER-012)

State classes are (marking, DBM zone over firing clocks). Solver-free, no Z3.

- **This is the only route that reasons about time.** Timed reachability, "can this deadline be missed", lives here.
- For ν-nets it is the name-partition quotient (NU-050 Route B): correlation tokens carry interchangeable abstract name symbols, quotiented under name-permutation symmetry, which is what keeps the graph finite even without a budget. Exact over name and time, and it is the route that decides quiescence.
- Undecidability surfaces as truncation, never as an unsound verdict. A truncated graph still
  reports a `Violated` it found in the part it explored, with a real trace: for a safety property
  (`placeBound`, `mutualExclusion`, `unreachable`, `branchPlaceBound`) any explored class counts;
  for a quiescence property only a class the builder actually expanded and found without
  successors counts, never a frontier class nobody expanded. A truncated graph never yields
  `Proven`; with no violation in its prefix the answer is `Unknown` (VER-012, VER-017).

### The enumeration route: bounded state-space enumeration (VER-017)

(Route A and Route B are the [NU-050] names and appear throughout the spec; this third route has
no letter, so it is named for what it does.)

Since the 5.1 wave there is a third route, and for an ordinary workflow net it is usually the one
that answers. It builds the plain state-class graph up to a class budget and, if the graph closes,
reads the verdict straight off it. No solver runs at all.

It exists because IC3 and workflow nets are a bad match. The fixpoint engine is built for state
spaces that are wide and shallow; a pipeline is narrow and deep. A forty-node workflow has under
two thousand reachable states, but its *diameter* is the length of the pipeline, so the search
needs a frame per stage and its cost climbs with roughly the cube of the length. Enumeration is
linear in the state space. Measured on a compiled forty-node linear workflow: **410 s on the
fixpoint path, 0.11 s here**; a 62-place diamond went 53.9 s to 0.0 s.

- The verdict is **exact**, sound *and* complete, so a `Violated` carries a real firing
  sequence rather than a possibly-spurious one, and reports `counterexampleConfirmed: true`.
- It applies only to an **untimed** net (every transition `immediate`) with no ν-join and no
  environment place. The timed case is excluded deliberately: the graph carries firing domains,
  so there its `Proven` would be the weaker *timed* claim, and a route must not quietly hand back
  less than the one it replaced.
- Past its budget it **declines** and the SMT pipeline runs unchanged, unless the classes it did
  explore already violate the property: then it answers `Violated` with the shortest trace inside
  the explored graph, and the report names the truncation. The same rule as Route B: any explored
  class for a safety property, only expanded dead classes for a quiescence property, and never
  `Proven` from a prefix. It can only add verdicts, never remove them, which is why it is on by
  default. `enumerationMaxClasses(0)` turns it off.

### Which route runs

For an ordinary untimed net with no environment places, **the enumeration route is tried first**
and usually ends it. Past its budget it declines and the query continues to the SMT pipeline exactly as
before. A timed net, or one with environment places, skips it entirely.

A ν-net asking about quiescence, or one with no declared budget place, goes to Route B. If Route B
truncates on a bounded quiescence query, the verifier defers to the scalable coloured Route A
encoder (NU-053). Budget-declared untimed safety stays on Route A, where IC3 scales.

Read `result.route` rather than inferring it: it is one of `enumeration`, `nu-scg`, `structural`,
`smt`, `unavailable`. It matters for more than curiosity: **only the `smt` route computes
P-invariants**, so an empty `result.invariants` off any other route means "not computed", never
"this net has none". A non-empty list is real whatever the route says.

On the flat `smt` path two phases run before Spacer, both on by default. The **state-equation
phase** (VER-018) asks whether the marking equation admits a violation and refines spurious
candidates with traps and inductive inequalities; its proofs are certificate-checked, report
method `state-equation`, and list the refinements in `discoveredInvariants`. The **firing bound**
(VER-019) looks for place weights every firing lowers, then model-checks every run up to that
length (method `bounded-model-check`). A `Violated` from either is a replayed run. Neither runs on
a ν-net; the firing bound also skips nets with injected environment places.

Directly before Spacer a third phase looks for a short counterexample: the **bounded witness
phase** (VER-025) asks one bounded run of at most `witnessDepth` steps (default 8, `0` disables),
where a step is a firing or an environment injection. It runs on a ν-net under the name-blind
encoding and on nets with injected environment places, the cases the other two leave to Spacer,
which finds a short counterexample late and at a cost that swings with the place names. It only
ever adds a `Violated` (a replayed run with `inject(<place>)` steps, trimmed of the steps it does
not need); the report line `no run of at most 8 steps reaches a violation (not a proof)` means
exactly that, and Spacer then runs as before. A query without a run gets expensive quickly as
the depth grows, so raise `witnessDepth` only for a net whose counterexamples are known to be
longer.

## 2a. Actions in flight: the two-step split

Every route used to read a firing as one step. The executor consumes a firing's inputs when the action starts, deposits its outputs when the action completes, and fires other transitions in between: for as long as an asynchronous action runs, and until the end of the firing pass for a synchronous one. The gap only matters to a transition that tests an output non-monotonically, so by default the verifier (VER-004) splits exactly these transitions `t` into `t`, which consumes and marks `inflight:<t>`, and an immediate `complete:<t>`, which deposits the outputs:

- `t` has an output that some transition tests with an inhibitor, a reset, or an `all` / `atLeast` input;
- `t` deposits into a terminal place, which inhibits every transition;
- the property is a `QuiescentCount` with `min > 0` and the net has a terminal place not listed in `waivedBy`: every transition depositing into a counted or waiver place, because a terminal stop abandons an action in flight and its tokens never arrive;
- conflict priority on Route B (NU-052): every pruner (a transition with strictly higher priority than one it shares a consumed input with) and every transition depositing into a pruner's input or read place. A pruner pre-empts nothing while its own action is in flight.

Arrivals and open-net environment steps stay atomic. A net with none of these verifies, and scripts, exactly as before. The report names the split transitions (`In-flight actions (VER-004): start is verified in two steps, ...`).

**Reading a trace.** `inflight:<t>` in a marking is an action still running; `complete:<t>` is the step where it returns and its outputs land. Everything between `t` and `complete:<t>` fired while the action ran. The classic case is the self-guarded latch `start: req + inhibitor(busy) → busy`: from two requests, `placeBound(busy, 1)` is `Violated` with `start, start, complete:start, complete:start` (`metrics.md` §7 has the fix).

**Restarts (CONC-002).** The model lets `t` start again while `inflight:<t>` is marked. The Rust executor does that; the Java and TypeScript executors never start a transition again while it is in flight. A `Violated` whose trace relies on it ends with `NOTE (CONC-002): the counterexample starts 't' again while its earlier firing is still in flight (inflight:t marked). ...`. The verdict stands, since it is sound for all three executors, but on Java and TypeScript that trace may be a false alarm. Model the exclusion with a consumed token and the question goes away.

**Flush (Rust and Python).** A split transition's outputs land together at `complete:<t>`. An action that calls `ctx.flush()` publishes some of them earlier, which the verdict does not model, and every split verdict says so.

**Unique transition names.** The core lets two transitions share a name; the verifier refuses such a net (VER-001). Every route answers `Unknown` with `transition 't' shares its name with another transition of the net`, `encodeScripts()` throws, and `TimePetriNetAnalyzer` reports neither property. Rename one of them. No option turns this off.

**When the split is refused.** Some transitions cannot be cut in two, and then every route answers `Unknown` naming the transition (`transition 't' must be verified as two steps, since ..., but <cause>`):

| Cause | What to do |
|---|---|
| a ν-join: its outputs carry the matched name | keep inhibitors, resets and drains off the join's outputs |
| it writes a coloured place (match key, relay target, declared carrier), a declared mint included | move the tested output to a transition that writes no coloured place |
| its timeout forwards an `exactly(n)`, `all` or `atLeast` input | forward a `one` input, or stop testing the forward's target |
| the net already uses `inflight:<t>` or `complete:<t>` | rename |

Under conflict priority a refused pruner or feeder does not give `Unknown`. The pruning is turned off for that call instead, every enabled transition is explored, the verdict is the `NONE` verdict, and the report says `Conflict priority (NU-052) is off: ...`, naming the transition. The canonical ν-join-versus-drain idiom hits this, because the join is the pruner and cannot be split.

**`assumeAtomicFiring(true)`** (`assume_atomic_firing`) reads every firing as one step again, keeps conflict pruning on, and the report states `ASSUMPTION: every firing is atomic ...`, naming every transition the assumption covers. The verdict then holds only for runs in which none of those actions is in flight when it matters. Use it when you can argue the gap is harmless for each named transition, for example when the inhibited transition also needs a token that only the same firing deposits, and write the argument next to the proof. It is also the only way to verify a net whose ν-join or mint has a tested output, since the split refuses those.

## 3. P-invariants and semiflows: why proofs scale

A P-invariant is a weight vector `y` with `y·M = c` for every reachable marking. It is a proof that needs no state enumeration, and libpetri conjoins the discovered ones into the transition rules of the encoding so IC3 does not have to rediscover them.

**The exact gate (VER-007) is the single most important cost fact in the whole system.** A candidate law is accepted only if `y·C = 0` and `y·M0 = c` re-check in exact overflow-checked integer arithmetic **and** `y` carries zero weight on every place consumed with `all()` / `at_least(n)` or cleared by a reset arc, because the encoder's fire relation is not linear there.

The consequence in plain terms: one draining arc or reset arc on a busy place kills every basis row whose support touches that place. IC3 then has to rediscover those conservation laws on its own, which on a hundred-place net it will not do inside any practical budget. Draining an input queue is an everyday modelling choice, not an exotic one, so this bites normal designs.

**The semiflow option** (`semiflowInvariants` / `semiflow_invariants`) unions gate-validated non-negative semiflows (the minimal laws, from Farkas and Colom-Silva) into the invariant list. It is off by default so reports stay byte-identical across runs and languages. It is pure strengthening: it can close a proof IC3 could not, and it can never turn a `Violated` into a `Proven`. It does not rescue rows whose support touches an offending place (they fail the same gate); it supplies the *other* minimal laws that avoid the place entirely, which Gaussian elimination had folded away.

**Turn it on when a `PlaceBound` or deadlock query on a loop containing a reset or draining arc comes back `Unknown`.** That is exactly the shape it was built for.

**Siphons and traps (VER-020).** A siphon is a place set that stays empty once empty; a trap stays marked once marked. Commoner's condition (every minimal siphon contains a marked trap) is a cheap structural deadlock pre-check, run for nets up to roughly 50 places, that can settle deadlock-freedom before any solver starts. When it fires, you get an answer in milliseconds. A siphon reported by the analysis is also the best debugging artefact you will get: it names the exact set of places that can drain and never refill, which is usually the bug.

**It applies to ORDINARY nets only, and libpetri enforces that.** The siphon and trap fixpoints are computed from the pre/post vectors, so they model a net where the only reason a transition is disabled is an input place holding too few tokens. A read arc, an inhibitor arc, a reset arc, a consume-all input or an arc weight above one is a disablement they do not see, and dropping it yields a strictly *more permissive* net, the wrong direction for a deadlock proof. Without the restriction, all three of these would be reported deadlock-free while being dead at their initial marking on both executors:

```
t1: one(a) read(g) -> g ;  t2: one(g) -> a      M0 = {a:1}
t:  exactly(2, a) -> a                           M0 = {a:1}
t:  one(a) inhibitor(b) -> a                     M0 = {a:1, b:1}
```

If your net carries any of those you will no longer see `method: 'structural'`, and the query costs a route that models what disables it. That is the correct trade, and it is worth knowing why your fast answer went away.

## 4. Environment modes and the vacuity guard (VER-006)

| Mode | Meaning |
|---|---|
| `AlwaysAvailable` | unbounded external source, injection modelled. The sane default. |
| `Bounded(k)` | at most k tokens **resident** in each environment place, refilled forever. It bounds what one firing can take and leaves the total input unbounded. It holds only when no transition deposits into the environment place and the initial marking holds at most k there; otherwise the verdict is `Unknown` naming the place and the transition (or the count). Register a different place as the environment place, or use `Arrivals(k)`. |
| `Arrivals(k)` | at most k tokens injected into each environment place **over the whole run**. Implemented as a net rewrite before any route runs: a source place per environment place and an injection transition, plus a decline transition for the optional arrivals. |
| `Arrivals(min, max)` | between `min` and `max` arrivals per environment place; the first `min` are mandatory. `Arrivals(k, k)` means exactly k. |
| `Ignore` | injection not modelled at all. |

`Ignore` with registered environment places can never return `Proven`. It returns `Unknown`, because a property that holds only because env-gated transitions never fire is vacuous. This binds every route that can return `Proven`, including the solver-free structural ones. A `Violated` under `Ignore` is still real.

Practical consequence: under `AlwaysAvailable`, a bare `env -> T -> OUT` makes `PlaceBound(OUT, k)` `Violated` for every finite k. That is the correct answer. An unbounded external source really is unbounded. If you want a bound, put a permit or budget place in front of the consuming transition, which is what a real system does anyway.

`Arrivals(k)` is the mode for "a generator delivers at most k events": the same `env -> T -> OUT` proves `PlaceBound(OUT, k)`. For accounting at quiescence ("outcomes equal inputs") use `Arrivals(k, k)`: under `Arrivals(k)` a run may decline its arrivals, and such a run always violates a count that expects all k. `Arrivals` is an assumption about the environment, not something the executor enforces: at run time injection stays unbounded. Under `Arrivals` with an environment place that is a ν match key or carrier, no ν route answers, because an injected token's name is unknown and treating each arrival as a fresh mint could hide two arrivals carrying one name (VER-006).

## 5. What makes a net unprovable

1. **Unbounded places.** Every one is an infinite dimension. No permit place in front of a producer means `PlaceBound` is genuinely violated and IC3 has nothing to converge on.
2. **Unbounded fresh names.** A ν-net with no budget place and no structural bound the permutation quotient can find is `Unknown` by construction.
3. **Draining and reset arcs on invariant-bearing places** (VER-007). Silent, common, and the difference between seconds and never.
4. **Value-dependent safety.** If the property holds only because "the action never routes to branch B when x < 0", it is not provable. Make it structural: a place, a token, an inhibitor arc.
   **The same, one step harder: anything held outside the net.** A flag on a service, a row in a database, a cache entry, a counter in a closure, an actor's field. The verifier reads places, arcs, cardinalities, timing and name equality, and nothing else, so a property resting on any of those cannot be proven now or later. This is a permanent limit, not a solver budget. The fix is always the same: move the fact into the marking, then prove it.
5. **Inhibitor-heavy models.** Inhibitor arcs are what make the formalism Turing-complete. Use them where they express the domain, and expect the decidable fragment to shrink as you add more.
6. **Heavy independent-branch parallelism under Route B.** The name-partition graph has no partial-order reduction and will truncate. The flat enumeration route does reduce, by stubborn sets, for the quiescence properties (`deadlockFree` and its relatives, VER-024): on a net without ν-joins, independent branches cost about the sum of their state spaces instead of the product. Safety properties there try the linear bound first (VER-015). Fixes: declare a budget so the coloured Route A encoder can take the query, reduce places shared between parallel branches, or push independent work into separate subnet instances.
7. **Multi-token production into one output place in one firing.** The proved over-approximation fixes the abstract gain at one token per branch place. Producing several is outside the proof and is a live route to a false `Proven` on `PlaceBound`.
8. **A net with an incomplete sink list.** Under the strict `DeadlockFree` every resting
   place you failed to declare reads as a stranded token. The failure is loud and the
   fix is to finish the list, but it will look like a design bug until you do.
9. **Priority-dependent safety.** The SMT encoder never encodes priorities and Route B is priority-blind unless you opt into `CONFLICT` semantics (NU-052). If your argument is "the high-priority transition always wins", either opt in or make the exclusion structural.

## 6. Design choices that keep proofs cheap

- **Bound everything structurally.** A permit place consumed on entry and returned on exit *is* a P-invariant (`inFlight + permits = k`) and hands you a `PlaceBound` for free.
- **Prefer `one()` and `exactly(n)`.** Reserve `all()` and `at_least(m)` for places whose counts no proof depends on. If you must drain a queue, drain it into a place that no invariant needs to weigh.
- **Keep reset arcs on scratch and side places**, never on resource-counting places.
- **Declare sink places** for every intended resting state.
- **Declare environment places to the verifier** and pick a mode that models injection.
- **Declare the ν budget place** and keep the mint-to-join fragment clean (see `nu-nets.md`).
- **Use subnet instances rather than one shared place set** to keep interleavings and name pools apart. Isolation by renaming is free at run time and much cheaper to verify.
- **Verify subnets in isolation first** (MOD-051 wraps each input port in an environment place), then re-verify the flat composed net. Composition guarantees the flat result matches a hand-written equivalent (MOD-050), so an isolated proof is real evidence, not a rehearsal.
- **Turn on the semiflow option** when a bound on a loop with a reset arc comes back `Unknown`.
- **Enable `CONFLICT` priority semantics only when a spurious stall traces to priority blindness.** Its side conditions matter: strictly higher priority, real competition for a shared consumed place (a place holding enough tokens for both demands is not a conflict), ready no later by class-relative readiness, and the higher-priority transition must actually be able to fire, so a name-disabled join must not pre-empt a drain.

## 7. Reading a verdict

**`Proven`** means the *model* has the property under the stated hypotheses. It is not a claim about your action code, and it never will be. What connects model to executor is a separate, machine-checked argument (see `lean/README.md` in the repo) covering the untimed abstraction, token conservation in one precompiled firing, backend refinement in the immediate fragment, and ready-queue ordering. That argument deliberately does not yet cover real-valued time, the async action plumbing, or the full ν match cache.

**`Violated`** on Route A may be spurious, because the abstraction is value-blind. Read the counterexample trace before believing it. Ask: does this trace require an action to route somewhere it never routes? If yes, the model is under-specified. Fix the model (usually by making the choice structural), do not argue with the verifier.

A `Violated` from the enumeration route is a different animal: the graph path *is* a firing sequence, so the trace is ordered and real, and it reports `counterexampleConfirmed: true`. Check `result.route` before deciding how much to doubt a counterexample.

And say which of the three you have. A property you did not run is "not checked", not "fine". A net nobody proved anything about is unverified, however carefully it was read: that is the whole reason this machinery exists.

A `Violated` from a **truncated** graph (enumeration, Route B, or the timed check) is just as real: every explored class is reachable. The report says the graph was truncated at `N` classes and that the violation was found in the explored prefix. What a truncated graph never gives you is `Proven`.

**`counterexampleTiming`** says what a `Violated` means for a *timed* net: `UNTIMED_NET` (every transition immediate, timing cannot matter), `UNTIMED_ABSTRACTION` (the trace comes from the untimed abstraction and was not checked under timing), `TIMED_EXACT` (Route B on a timed net), and, with the opt-in `timedCounterexampleCheck(true)` (VER-023): `TIMED_CONFIRMED` (the timed state-class graph reaches a violation; the trace is replaced by its shortest path), `SPURIOUS_UNDER_TIMING` (the timed graph closed and nothing violates: the property holds under timing only) or `TIMED_UNDECIDED` (the timed graph was truncated with no violation in its prefix, or the total budget ran out). **The check never changes the verdict**: a `SPURIOUS_UNDER_TIMING` result is still `Violated`, because the untimed claim is the contract. Two limits: the check does not run with environment places or match transitions, and the timed graph is **priority-blind**, so a `TIMED_CONFIRMED` trace can be one the executor's priority order never schedules (a low-priority transition winning a race a higher-priority one always takes). If a safety argument rests on priority, make it structural.

**`Unknown`** is information, not failure. Read `attempts`, not the report text: each entry says which route gave up and why, and an entry that hit a limit names it (`nuMaxClasses=100000`, `timeoutMs=30000`), so the first fix is often raising that one limit. The reason string names every attempt too. The common causes map to fixes: truncation (bound something, split the net, or declare a budget; with a budget place already declared, the truncation reason names the places with the highest token counts instead, usually a place fed without limit), vacuity (`Ignore` mode with env places registered), a lost invariant (turn on semiflows, or move the draining arc), an in-flight split the verifier cannot express (section 2a), an environment place outside the `Bounded(k)` premises (section 4), an undeclared or misspelled mint (`mintTransitions`), and a spent budget: `totalBudget(ms)` caps the whole `verify()` call in wall-clock time, and a cancellation (`signal(abortSignal)` in TypeScript, a cancel token in Rust and Python, thread interrupt in Java) stops it; either returns `Unknown` naming the budget or the cancellation, kills the solver process, and never produces a verdict it would not otherwise have. A graph stopped this way is not a truncation: nothing is read from its prefix.

**But rule out the clock first, because it looks exactly like the others.** A proof that needs four minutes reports the same `Unknown` as one that needs forever. One team read a monotone, reproducible wall between 16 and 20 nodes across three fixtures as a capability limit; a larger budget walked straight through it, and every one of those nets proved, at 35 s, 277 s and 410 s. Three consecutive `Unknown`s are no evidence at all when they share a timeout. Vary the budget before characterising anything, and when you record a limit, record which budget produced it.

## 8. Wiring proofs into the build

Treat a property as a test, from the first commit, not as a milestone at the end.

- **Prove subnets in isolation as they are written.** Fast, and the failure names one component.
  `verifyOpenNet(subnet, contract)` (VER-022) checks a subnet against a whole contract: arrivals
  (`arrive`, `arriveAtMost`), count clauses at quiescence (`expect`), `rest` places, designed
  `terminal`s that waive lower bounds, `environment` transitions for neighbours that answer, and
  termination. The verdict is untimed; a subnet with ν-joins skips the state-class graph and goes
  to SMT. Composing the subnet proofs into a whole-net guarantee is still your argument.
- **Prove the whole net too.** Composition can create deadlocks that neither part had, which is the entire reason composed systems are hard.
- **Assert the verdict, not the absence of an exception.** A test that passes on `Unknown` proves nothing, and it will pass forever after a change silently destroys an invariant. Assert `Proven` explicitly.
- **Give each query a solver budget and treat a timeout as a red test**, then fix it by changing the net, not by raising the budget. A proof that needs 15 seconds today needs forever after the next feature.
- **Keep the counterexample.** When a property first fails, the trace is the design review.
- **Re-prove on every change to the net.** Nets are code. The proof is the test suite for the part of the behaviour tests cannot cover: the interleavings you did not think of.

## 9. Verifier knobs and what they promise

Every one of these changes what a verdict *means*. Set them explicitly, never by inheriting a default.

**`semiflowInvariants`.** Decisive on one shape and pure cost on another, so decide by shape
rather than by habit. It is off by default; turn it on deliberately.

*The setting to reach for first is `'auto'`,* which applies the rule below for you in a single
pass: it computes and unions the semiflows exactly when the basis lost a law to the H1 guard,
and skips them otherwise. Prefer it to deciding by hand: the fact it keys on is one the
pipeline already has, and reading it yourself means running the pipeline twice.

*One exception, and it bites reporting rather than proving.* `'auto'` decides whether the
semiflows would strengthen the **encoding**, not whether they would show up in the invariant list
you read back. A complete basis spans every conservation law, but it is the *signed* basis, and a
law it spans need not appear in it **non-negatively**; only the Farkas enumeration gives you
that form. So if you harvest invariants and search them by shape ("a non-negative law weighting
the budget place and every running place"), `'auto'` can leave you empty-handed on a net that
plainly has the law. Ask for the union explicitly on that run. `'auto'` for verification,
explicit `true` for harvesting.

*When it is the biggest lever you have.* If the null-space basis is **deficient**, the encoder is
working with most of the net's conservation laws missing, and IC3 has to rediscover them. That
happens when a consume-all / `atLeast(n)` / reset arc sits on a busy place: the exact gate drops
every basis row whose support touches it. On one production net the same query went from 50
minutes to `Unknown` to **15 seconds to `Proven`** with this flag as the only change. Diagnose it
from the report: `Dropped invariant:` / `Dropped semiflow:` lines naming a consume-all or reset
place mean your basis is deficient and this option is worth trying.

*When it is the whole bill and buys nothing.* If the basis is already complete and the net is
**branchy**, the minimal semiflows are exponential in the branching: `k` independent diamonds in
series have `2^k` of them. Measured on a join-heavy workflow of 81 nodes and 870 places: the
option accounted for **130 seconds of a 132-second run**, against 2.6 seconds with it off, and
what it added was **one invariant** that moved no verdict on any fixture in that suite. Before
that cost was bounded it exhausted the heap outright and aborted the process, which is how it
came to look mandatory. If your net has many parallel branches and no dropped-law lines in the
report, leave it off.

*What it never promises.* Where the minimal set is exponential the survivors are an arbitrary
truncation of it, so enabling the option means "try harder", not "this answer is now
trustworthy". A `Proven` is equally sound either way, and an `Unknown` with the option on is not
evidence that no such law exists.

**`sinkPlaces`.** This is the design surface of a deadlock-freedom claim: what you list is what
you are promising is a legitimate place to stop. Write the list before you write the assertion.
It helps to split it into "state that outlives a unit of work" and "final outcomes of a unit
of work", because the second group is the one that changes when you add a feature. The list binds
both ways under `DeadlockFree`: an undeclared resting place is a violation,
and an over-declared one silently excuses a token. It is read by `TerminatesAtSink` too, with the
opposite polarity, so never copy a sink list between the two properties without re-reading it.

**`sinkPlacesWhen(marker, ...places)`.** The conditional half of the sink list ([VER-014]): the
named places may hold a token *while the marker holds one*. Use it for designed stops that
do not end the run, such as a halt or pause marker under which the work it interrupted legitimately stays where it was
delivered. The marker itself is at rest whenever it is marked; declarations for one marker
accumulate, and for several markers they union, so a place excused by both `halt` and `pause`
is stranded only when both are unmarked. Without it, every workflow that can halt mid-flight
reports a "violation" at the halt, and the solver is right about the question as asked. Read
by every route that decides `DeadlockFree`; `TerminatesAtSink` ignores it.

```ts
SmtVerifier.forNet(net).property(deadlockFree())
  .sinkPlaces(...rest)                     // may always rest
  .sinkPlacesWhen(halt, ...haltRest)       // may rest once the run halted
  .sinkPlacesWhen(pause, ...pauseRest)     // may rest while paused
```

**`stateEquation`.** The lever for *quiescence* proofs on pipeline-shaped nets ([VER-016]). The
encoding carries one firing counter per transition and states the marking equation
`M = M0 + C·n` in every rule, so every linear consequence of it (the equality laws, the
decreasing laws, and the mixed-sign *ordering* laws ("both join slots armed means every upstream
stage has run")) is a fact Spacer reads rather than a lemma it must invent. A `deadlockFree`
under conditional sinks on a 50-place agent net went from `Unknown` at 120 s to `Proven` in 1.5 s
with this flag alone. Off by default: it grows the state and slows the search for a genuine
counterexample by about 1.5×, so turn it on for the proofs and leave it off for witness hunting.

**`stateEquationPhase` / `firingBound`.** The pre-Spacer phases of section 2, on by default. Turn
both off (`.stateEquationPhase(false).firingBound(false)`) only to pin a test to Spacer's
certificate or replay. Not the same switch as `stateEquation`, which adds counters *inside* the
Spacer encoding. "No firing bound" is not evidence of a loop: a round that only an inhibitor stops
has no ranking, and routing the re-entry through a place of its own usually gives it one.

**The linear state-equation bound** ([VER-015]) needs no knob: for `placeBound`, `mutualExclusion`
and `unreachable` the verifier first asks one linear query whether a weighting `y ≥ 0, y·C ≤ 0`
puts the violating markings above `y·M0`, and if so reports `PROVEN (structural)` with the bound
spelled out, re-checked in exact integer arithmetic. It is the proof IC3 does not find on a
pipeline one stage before a join. `linearBound(false)` forces the fixpoint path when you want its
certificate.

**`enumerationMaxClasses`.** The enumeration route's budget, default 50 000, `0` to disable. It is a
performance knob and not a semantic one: past it the route declines and the SMT pipeline answers,
so it cannot cost you a verdict. Set it to `0` if you enumerate the state space yourself before
calling libpetri, or if you specifically want to exercise the solver path (which is why the
library's own solver tests set it).

**`budgetPlaces`.** Name every place whose consumption gates a fresh-name mint. It is **not validated**: a name that fails to resolve silently degrades the verdict to `Unknown`, which is indistinguishable from an honest one unless you check the route.

**`mintTransitions`** (`mint_transitions`, Rust also `mint_transition`). Names the transitions whose action writes a name it minted with `freshName()` in that firing into every coloured place it writes: match keys, declared carriers and relay targets alike. A transition that consumes a declared budget place is declared already; use this for a mint that consumes none. When Route B declines a net only because a writer is undeclared, the report names it and points here. Validated at every entry point with the reason `declared mint transition 'x' not in the net (NU-010)`: Java throws where it is declared; TypeScript throws on a verifier and answers `Unknown` from `verifyOpenNet`; Rust answers `Unknown` from `verify` and `verify_open_net` and panics in `encode_scripts`; Python answers `Unknown` from `verify`, raises `ValueError` from `encode_smt_scripts`, and raises `TypeError` for a bare string where a list belongs.

**`carrierPlaces`.** Validated, and it throws. It names the intermediate places threading a minted name through to the join, so the branches share one colour instead of each minting independently. Keep the list in one constant and filter it against the net's places so that slice nets still work.

**`environmentMode`.** Always set it. `bounded(k)` is sound within its premises (section 4) and states what you know; `alwaysAvailable` is the honest default for an open input; `ignore` with declared environment places is refused as vacuous. Defaults have changed between releases, and inheriting one silently changes what your verdict means.

**`nuMaxClasses`** is a route selector as much as a cap. A large cap lets the state-class route run to exhaustion (and can take the process with it). A deliberately tiny cap makes it truncate at once so the verifier defers to the coloured IC3 route, which is sometimes exactly what you want for a whole-net quiescence query.

**Conflict priority semantics** prunes interleavings where a low-priority drain steals from a high-priority consumer. Reach for it only when a spurious stall traces to priority blindness, and remember that priority blindness is a *feature* for quiescence: admitting more behaviour than the executor is what makes the proof carry. It splits every pruner and its feeders (section 2a); when one cannot be split, as a ν-join cannot, the pruning is off and the report says so.

**`restTransitions`** (`rest_transitions`, VER-026). Names the transitions of the verified net that model a step of the *host*: the next user turn, a poll, a restart. Each fires only at a marking whose arcs enable no unlisted transition, whatever its timing, so work that outlives the answer finishes before the next turn begins. That closes the state space of a session that never ends, where the plain net lets turns pile up. Listed transitions do not hold each other back, and a marking that enables one is not at rest.
- **It is a promise about the host.** The host injects only when the executor is quiescent, no action is in flight and nothing it injected is still queued. The report states this and the verifier cannot check it, so test it on the host. An event that can arrive in the middle of a turn is an environment place, never a listed transition.
- **List every step the host can take at rest.** An unlisted `stop: answer → done` beside a listed `next: answer → in` is enabled wherever `next` is. `next` then never fires, and the `Proven` covers one turn. If the host never takes a step, leave it out of the net.
- **What is refused.** A listed transition must be immediate and no ν-join, and no unlisted one may have `deadline` or `window` timing: the answer is `Unknown` and names the transition. A listed transition that writes a coloured place keeps the net off the ν routes, since a host may send one name twice. `verifyOpenNet` rejects the option.
- **Read the note "never fires the rest transition".** The closed graph has no turn that begins with that step, so the `Proven` says nothing about one. Only a route that closes its state graph writes the note: when a solver route answers, check with `unreachable` on a place only the second turn marks.

**`assumeNoReaping`** and **`assumeAtomicFiring`** each trade soundness for the executor you have against a stronger verdict for one you promise. `assumeNoReaping(true)` promises an on-time executor that reaps nothing and fires nothing late, and on Route B also actions that take no time. `assumeAtomicFiring(true)` promises that no tested output is written by an action in flight (section 2a). Both put an `ASSUMPTION:` line in the report; quote it with the verdict.

## 10. Assertion discipline

**Never write `assertFalse(result.isViolated())`.** It is false for `Unknown` too, so a proof lost to a timeout passes silently and the test becomes vacuous forever after. Write a small assertion helper and use it everywhere:

- `assertProven(result, message)` fails on `Violated` **and** on every undetermined verdict, with a message naming the two real remedies: raise the budget, or reduce the net.
- When the exact route matters (because a budget-place typo would otherwise degrade to a plausible-looking `Unknown`), also assert the result's route, or `byName`, rather than report text.
- `assertProvenOrDeferred(result, allowedReason, message)` accepts an `Unknown` only when the reason string contains a specific named deferral, so a timeout cannot masquerade as an expected limitation.

**The ratchet pattern**, for a property that is architecturally undecidable today: assert both directions. Fail on `Violated`. Fail on `Proven` with a message saying "promote this to a real proof and delete this ratchet". Accept only `Unknown`. Its lifecycle is the point: in the system these notes come from, a ratchet existed, fired when a later library release made the property decidable, the claim was promoted, and the ratchet was deleted.

**When a claim is still undecided, delete the test and write down what remains unproven and why it is not load-bearing.** Two such claims survived in that system, both relational with no separating linear law. The documentation records that neither can cause a deadlock: what is unproven is the correctness of a choice, not liveness.

**Budgets are ceilings, not costs.** A converging proof spends only what it needs, so a generous timeout is free in the green case. Size it from the *contended* worst case: one proof measured 7 seconds in isolation on four cores and 284 seconds inside the full suite on the same four cores, a 38x amplification from competing solver processes. Leave roughly a quarter of the cores idle, and cap the processor count each fork sees so it does not size its garbage collector from all of them. Heap matters for solver convergence, not only for state spaces: a query that converged in 7 to 17 seconds with a 4 GB heap blew a 60 second budget with 2 GB.

**Never judge a verification change by pass or fail alone.** Diff the per-query durations and treat "converged at almost exactly the timeout" as a regression, even on a green build.

## 11. When a query does not close

Work down this ladder, in order. The early rungs are cheap and the later ones are honest.

1. Turn on semiflow invariants.
2. **Fix the net, not the query.** Most of the hard-won fixes in `patterns.md` section 15 came from this rung: a fake `Xor` decided by hidden action state, a consumer-less marker accumulating one token per miss, a correlation name taken from a read arc.
3. Force a different route (the class cap, or declaring a budget so the coloured route can take the query).
4. Shrink the net to a slice. Declare the interface place as a sink in the producing slice and as a seed in the consuming slice.
5. Raise the timeout or the heap.
6. Delete the test and document the gap.

## 12. Whole net versus slices

Slices are fast, local signal. Build them from the *same* subnet composition calls as production, so they cannot drift.

**Do not present chained slice proofs as the guarantee.** The system these notes come from tried, then retracted it in its own documentation, for reasons that generalise: the slices were not a partition (one orchestrator subnet sat in two of them), around thirty places appeared in two slices outside the declared interface, each proof started from a hand-written marking rather than from every reachable state, and every slice net was closed. A concrete leak: one place was a declared sink in two slices while its only drain lived in a third.

**The whole-net proof from the production start marking is the guarantee.** Phase-scoped claims are useful, but nothing proves that a set of phase entry states covers every reachable session state.

## 13. State-class analysis: what is sound under a cap

- "A goal marking was reached" is sound at **any** cap: a witness found is a real witness.
- "The graph is complete" (boundedness) is sound: exceeding the cap returns incomplete and fails loudly.
- **Universal claims over the enumerated classes are unsound under a binding cap.** Use the SMT route for those.
- A goal place list is a **disjunction**. A conjunctive claim needs you to walk the graph yourself.
- The state-class graph is priority-blind and name-blind. On a correlated net, the name-blind graph is a sound instrument for boundedness (it over-approximates, so boundedness there implies boundedness in reality), but name-blind deadlock freedom on a correlated net is **not** sound.
- Its environment handling never consumes environment tokens, so it cannot prove that an environment cell clears. Use the SMT route with a bounded environment mode for that.
- **The enumeration budget behaves differently from `nuMaxClasses`, and the difference is the point.**
  Exceeding `nuMaxClasses` yields `Unknown` (or hands a bounded quiescence query to Route A);
  exceeding `enumerationMaxClasses` yields nothing at all: the route declines and the SMT pipeline
  answers. Either way a violation already inside the explored prefix is reported as `Violated`.
  So a small enumeration budget costs you the fast path, never a verdict. If you already enumerate the state space yourself before calling
  libpetri, set it to `0`: a second enumeration under a smaller budget can only re-explore and
  decline, which one consumer measured at 17 s to 101 s across their suite.

## 13a. `verify()` throws on a bug, and that is deliberate

A verification failure (a dead solver, an exhausted budget, a truncated search) becomes an
`Unknown` verdict with a reason. A **programming** failure does not: since the 5.1 wave a
`TypeError` or `ReferenceError` propagates out of `verify()` instead of being laundered into a
verdict. A `RangeError` still becomes a verdict, because a deep net overflowing the stack is
exactly the capacity limit `Unknown` exists to report.

This matters if you wrap `verify()` in a broad `catch`. One consumer's `catch` was written for
"the solver died" and quietly acquired "any bug in this module" as a second meaning; once both
arrived as `Unknown`, a stale dependency turned into a suite of silently missing proofs with a
well-formed report. Catch the failure you mean. A bug should reach you as a bug.

The same reasoning fixed a related trap: a property naming a place the net does not declare is now
refused with `Unknown` **before any route runs**. Every route answers such a property vacuously in
its own way, so a refusal placed inside one of them was not a refusal at all.

## 14. Proofs do not test action code

A proof verifies topology. It never executes an action. Two guards close that gap:

- **A missing output write for a newly added arc is a runtime violation, not a test failure.** Treat adding an arc and updating the action as one atomic change.
- **A failed transition is logged, not thrown.** Every executor-level test should collect the net's events and assert that no transition failed, otherwise an assertion can pass green while an action blew up and its branch silently defaulted.

Two smaller habits worth copying: match transition names by suffix in tests, because composition prefixes them; and assert relative rather than adjacent ordering, because concurrency makes interleaving legitimate. Also add one configuration-sanity test asserting that every declared environment place resolves to a place in the composed net. Otherwise injection succeeds, the token lands nowhere, and the feature stops working with no error at all.
