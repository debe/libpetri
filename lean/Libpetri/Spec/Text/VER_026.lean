import Libpetri.Spec.Text

requirement_text VER_026
  id "VER-026"
  title "Rest Transitions"
  priority SHOULD
  kind B
  body r#"A session does not end: when a turn is over, the host takes its answer and puts the next input on an environment place, and it does so only once the net is at rest. A net can model that step as a transition, for example `turn:next: answer → userIn`. An untimed verifier fires it as soon as its arcs allow, also while transitions of the last turn are still enabled. The tokens of two turns then mix, which gives violations no run has and state spaces that never close.

The option `restTransitions` (`rest_transitions`) of the verifier names such transitions. It is empty by default, and it changes only the verifier: no executor reads it.

**The guard.** A listed transition fires only at rest. The verified net is the net the routes read, after the rewrites of [VER-006], [VER-004] and [EXEC-042].

A transition of the verified net *blocks* when it is neither listed nor an injection or decline step of the `Arrivals` closure ([VER-006]). In the name-blind pipeline a ν-join does not block either (see *ν-nets* below).

⟦s1|*While* a transition that blocks is enabled, whatever its timing, the verifier *shall* not fire a listed transition.⟧

⟦s2|*While* no transition that blocks is enabled, the verifier *shall* treat every enabled listed transition as able to fire, whether or not another listed transition is enabled.⟧

What follows from the guard:

- An action in flight that the split of [VER-004] models blocks a listed transition, because its completion step is enabled.
- An arrival that has not happened blocks nothing. A token that has arrived blocks a listed transition when it enables an unlisted one. Under `AlwaysAvailable` and `Bounded(k)` too, an environment place enables a transition here by the tokens it holds, not by those it could be given. Quiescence reads it the other way ([VER-006]), so the quiescence predicate is not the guard.
- A `delayed` or `exact` transition blocks from the moment its arcs are satisfied, so the host waits for its timer.
- An unlisted transition that is always enabled, such as a heartbeat, blocks for ever, and the verdict then speaks of one turn only.
- So does an unlisted step of the host that takes the same tokens as a listed one. With `stop: answer → done` unlisted beside a listed `next: answer → in`, `stop` is enabled wherever `next` is, `next` never fires, and a violation in the second turn is missed. A caller lists every step the host can take at rest, and leaves out of the net a step the host never takes.

The listed transition is what models the arrival of the next input. The place it writes the input to is therefore an ordinary place of the call. Registered as an environment place, it would also receive tokens in the middle of a turn, and under `Bounded(k)` no route runs ([VER-006] AC3).

⟦s3|A marking that enables a listed transition *shall* not count as quiescent ([VER-002]).⟧

**The host.** A listed transition is one step of the host with no action behind it, as an arrival is.

⟦s4|The verifier *shall* not split a listed transition ([VER-004]), also when some transition tests one of its output places non-monotonically.⟧

A firing takes the inputs and deposits every output in one step. The verdict speaks for a host that keeps this premise at the marking where it fires a listed transition, which is the marking the tokens enter:

1. its arcs enable no unlisted transition;
2. no action is in flight, whether or not [VER-004] splits its transition;
3. no token accepted from outside before it is still waiting to enter.

⟦s5|*While* the host fires a listed transition only where the premise holds and `assumeAtomicFiring` is not set and the split succeeds, *where* no firing fails, no action publishes an output before it completes and every other token from outside is one the environment mode models ([VER-006]), every marking the executor reaches from the initial marking, with each action in flight of a transition that is not split completed with one of its outcomes, *shall* be reachable in the verified net under the guard.⟧ A host may wait for more than the premise asks. A host that waits for less can reach a marking the verdict does not cover. The verifier cannot check the host.

The sentence above speaks of runs of the verified net, in which the listed transition occurs. A host may run a net without it, and without other transitions that only keep the model's books, and inject the token itself. A `Proven` of a property of the marking (`PlaceBound`, `BranchPlaceBound`, `Unreachable`, `MutualExclusion`) covers that host when each of its runs, with every injection read as a firing of a listed transition, is a run of the verified net with a host that keeps the premise. That is for the caller to show, as it is for any property that reads a place only the model has. A `Violated` may show a run this host never makes. A quiescence verdict says less about such a host: the marking where its executor rests at the end of a turn can enable the listed transition, is then not quiescent, and is not checked.

⟦s6|*While* rest transitions are listed, the report *shall* name them, state the premise and say that only a route that closes its graph reports a listed transition that never fires.⟧

**What cannot be listed.**

⟦s7|*If* a listed name is not the name of a transition of the net, *then* the verifier *shall* reject the configuration, naming it.⟧

⟦s8|*While* rest transitions are listed, *if* a listed transition is not `immediate` or is a ν-join ([NU-020]), or an unlisted transition has a `deadline` or `window` timing, *then* the verifier *shall* answer `Unknown` on every route, naming the transition.⟧ A late executor can reap such an unlisted transition and stop at a marking that still enables it ([TIME-013]), where a host that reads the stop as rest would break the premise. The refusal does not depend on `assumeNoReaping`.

⟦s9|*If* rest transitions are listed for a verification against an open-net contract ([VER-022]), *then* the verifier *shall* reject the configuration.⟧ `SubnetDef.verify` ([MOD-051]) takes the option and hands the names to the verifier as they are, so they are names of the net it builds.

**ν-nets.** Rest reads names where the route does: a ν-join whose inputs hold tokens but share no name is not enabled ([NU-020]).

⟦s10|*While* a route reads names ([NU-050] Route A and Route B), a ν-join *shall* block a listed transition only when it is enabled with an eligible name.⟧

⟦s11|*While* the name-blind pipeline ([NU-050]) decides a net with ν-joins, no ν-join *shall* block a listed transition.⟧ The pipeline sees counts only. A join enabled by its counts and not by a name would hold back a step the host takes.

⟦s12|*If* the counterexample of the name-blind pipeline fires a listed transition at a marking whose counts enable a ν-join, *then* the verifier *shall* answer `Unknown`, naming both, unless Route B decides the property.⟧ When it fires no ν-join either, the run is a run of the net with its names.

⟦s13|No route *shall* read a listed transition as a mint ([NU-010]), also when it is declared one or takes a token of a budget place.⟧ Two inputs of a host may carry one name. This takes precedence over [NU-010] and [NU-040].

⟦s14|*If* a listed transition writes a coloured place ([NU-051]), *then* the ν routes *shall* decline, naming the place.⟧ This reason comes before that of an undeclared mint. A listed transition that resets or reads a coloured place leaves the fragment of Route A as any other does ([NU-050]).

⟦s15|*While* rest transitions are listed, environment places are registered and the mode is `AlwaysAvailable` or `Bounded(k)`, *if* an unlisted transition has an input, read or inhibitor arc on one, *then* Route B *shall* decline, naming the place.⟧ Route B does not count the tokens of such a place ([VER-006] AC8), so it cannot tell whether the transition blocks. `Arrivals` has no such limit.

⟦s16|*While* conflict priority applies ([NU-052]), a listed transition *shall* neither prune a transition nor be pruned.⟧

**The routes.**

⟦s17|Every route *shall* apply the guard or answer `Unknown` with a reason, except that a route may answer `Proven` from the net without the guard.⟧ The guard only removes firings. So a proof that ignores it stands: the linear bound ([VER-015]), the P-invariants ([VER-005]), the siphon and trap check ([VER-020]), and the `Proven` of the state equation ([VER-016], [VER-018]) and of the firing bound ([VER-019]). The guard itself is needed in the graph routes, the fixpoint encodings, the bounded runs of [VER-019] and [VER-025], which share one script, the witness search of [VER-018] and the replay of a counterexample.

⟦s22|*When* a certificate found under the guard is checked, the check *shall* read the step relation under the guard.⟧

⟦s23|*While* rest transitions are listed, the timed counterexample check ([VER-023]) *shall* report only a trace that fires each listed transition where the guard allows it.⟧

⟦s18|*When* a route answers `Violated`, the counterexample *shall* fire each listed transition only where the guard allows it, unless `counterexampleConfirmed` is `false` ([VER-003]).⟧

⟦s19|*While* rest transitions are listed and the stubborn-set reduction applies ([VER-024]), the enumeration route *shall* select the stubborn set among the unlisted transitions at a class that enables one of them, and *shall* expand every enabled listed transition at a class that enables none.⟧ The listed transitions are left out before the set is chosen. A set chosen among all transitions and filtered afterwards can lose a dead marking.

⟦s20|*While* rest transitions are listed and the `Arrivals` closure has an injection or decline step, the enumeration route *shall* build the full graph, also for a property and a setting for which [VER-024] reduces it.⟧

⟦s21|*While* rest transitions are listed, the key of the state-space cache ([VER-017]) *shall* also include the listed transitions and the injection and decline steps of the `Arrivals` closure, or the verifier *shall* not use the cache.⟧ Without the second part, a query on the closed net itself, where those steps block, could share a graph with one where they do not.

⟦s24|*While* rest transitions are listed, *when* a graph route closes its graph and no edge of it fires a transition of a listed name, the report *shall* give that name.⟧ Such a `Proven` is right and speaks of one turn only.

**Reading the other requirements.** While rest transitions are listed, a run, a reachable marking and an executor run in the other verification requirements are those under the guard, by a host that keeps the premise. Where one of their sentences says which transitions a route fires, expands, splits, prunes or reads as mints, this requirement takes precedence for the listed ones. With no transition listed, nothing here applies.

**Acceptance Criteria:**
1. For `a: in → y + ans`, `c: y →` (no output) and `next: ans → in` from `{in: 1}`, `PlaceBound(y, 1)` is `Violated` without the option, by a trace that fires `next` while `c` is enabled, and `Proven` with `restTransitions(next)`, where the enumeration route closes with 3 classes.
2. With no transition listed, verdicts, reports, scripts and class counts are those of a verifier without the option.
3. For `u: p → q` with an asynchronous action, `w: q + s → bad`, `v: q → t` (in this order) and `next: r → s` from `{p: 1, r: 1}`, `Unreachable(bad)` is `Proven` with `restTransitions(next)`. A host that injects while `u` runs breaks the premise, and its executor marks `bad`. The report states the premise.
4. Two listed transitions enabled together can fire in either order.
5. An unknown name is rejected; a listed ν-join, a listed transition with a delay and an unlisted `deadline` transition, also under `assumeNoReaping`, each give `Unknown` naming the transition.
6. On a ν-net where a join holds tokens of two different names, a listed transition fires on Route A, on Route B and in the name-blind pipeline.
7. `restTransitions` with the state-space cache: a query with the option never reads a graph built without it, nor the reverse. A query on a net with `Arrivals` and one on its closure given as a closed net do not share a graph.
8. **With an environment place.** The net of criterion 1 with `k: abort + reset(in) →` and the environment place `abort` under `Bounded(1)`: the enumeration route does not apply, and an SMT route answers `PlaceBound(y, 1)` with `Violated` without the option and `Proven` with it. `next` stays atomic although `k` resets its output place `in`.
9. **The guard is not the quiescence predicate.** For `start: e → x` and `next: done → z` with `next` listed, from `{done: 1}` and the environment place `e` under `AlwaysAvailable`, `Unreachable(z)` is `Violated`.
10. With every phase before the fixpoint query off, criterion 1 is `Proven` and its certificate check passes.
11. For a net that forks into `k` chains, answers and goes on with `next`, where each chain starts a step that outlives the answer, `deadlockFree` with the reduction has the verdict of the full guarded graph, in fewer classes.
12. With an unlisted `tick: clock → clock` and one token on `clock`, the enumeration route proves criterion 1 and its report names `next` as never fired. Without `tick` it does not.
13. For `a: in → answer + turns`, `next: answer → in` and `stop: answer → done` from `{in: 1}`, `PlaceBound(turns, 1)` is `Violated` with `restTransitions(next, stop)`. With `next` alone listed it is `Proven`, and the enumeration route names `next` as never fired.

**Depends on:** [VER-002], [VER-003], [VER-004], [VER-006], [VER-017], [VER-018], [VER-019], [VER-022], [VER-023], [VER-024], [VER-025], [MOD-051], [NU-010], [NU-020], [NU-040], [NU-050], [NU-051], [NU-052], [EXEC-042], [TIME-013]

**Test derivation:** For each route, a net whose verdict the option changes: confirm the verdict with it, and that the test fails when the route ignores it. Vary the route, the kind of property (safety and quiescence) and the environment mode (none, `AlwaysAvailable`, `Bounded(k)`, `Arrivals`) independently: the guard, the refusals and the reduction branch on each. For the premise, run a net on both executors with a host that injects at rest and record each marking an injected token enters."#
