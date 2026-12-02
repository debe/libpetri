import Libpetri.Spec.Text

requirement_text NU_050
  id "NU-050"
  title "Exact Verification of Matched Transitions"
  priority MAY
  kind B
  body r#"The untimed encoder is value-blind ([VER-004]). For ν-nets this is
relaxed under a carve-out: a matched transition's **name equality** is encoded
**exactly** rather than name-blind, so a counterexample that silently equates two
*different* names (criterion **#1** below) is ruled out. The name dimension is the
projection declared at the match ([NU-001]) — the analyzer treats it as
name-symmetric.

The exactness goal MAY be realized by either of two routes:

- **Route A — bounded name-colouring** (the budget made literal). Names are
  modeled as a finite set of `k` **colours**, where `k` is the colour-slot bound of
  [NU-053], at least the number of live names: each coloured place becomes `k`
  per-colour counts, a mint introduces a *globally fresh* colour, and a join
  consumes the **same** colour from every correlated input, so no counterexample
  equates two different names. ⟦s1|It stays in linear arithmetic, and its `Proven` is
  sound while the declared mints and the coloured consumers keep their contracts
  ([NU-010], [NU-051]).⟧ It applies to the **mint → matched-join fragment**: coloured
  places (the matched inputs) are produced only by minting forks and consumed only by
  matched joins, each mint is declared ([NU-010]), **a colour-slot bound exists**
  ([NU-053]), and coloured places carry no inhibitor, read, reset or consume-all arc. A net outside this
  fragment, including one with no colour-slot bound, falls back to the name-blind
  pipeline under the rules of *The name-blind fallback* below (criterion #1 then holds only
  where the exact route was taken).
- **Route B — SCG name-partition** (implemented). A **state-class-graph quotient
  partitioned by name relations**: each correlation token carries an abstract,
  interchangeable name-*symbol*, a matched join fires only on a name shared by
  every correlated input, and the graph is quotiented under name-permutation
  symmetry (the canonical key abstracts the symbol identities, which is what keeps
  it finite without a budget). This generalises the exactness **beyond the bounded
  fragment** — to budget-less but structurally name-bounded nets, to **name × time**
  (the DBM firing zone rides alongside the name partition), and to **quiescence**
  (deadlock / joined-or-dead-lettered, decided over the name-aware terminal
  classes). It is sound for every executor run, and complete for the free-choice
  name semantics the graph explores ([VER-012]) whenever the symbolic graph closes
  within the class bound; an unbounded live-name pool surfaces as graph truncation,
  which never yields `Proven`. The alternative
  realization — equality over an uninterpreted **name sort** (EUF) in the CHC
  encoder — is not taken (the SMT path is untimed, and Spacer over an
  uninterpreted sort is poorly supported).

When the live correlation-name pool is **not bounded** — no budget ([NU-040]) and
no structural bound the name-partition quotient (Route B) can discover — the
verifier MUST NOT return an unsound verdict (criterion **#2** below, mirroring the
`Ignore`-mode discipline of [VER-006]); under Route B this appears as state-class-graph
truncation, and the verdict is `Unknown` unless the prefix rule below finds a violating class.

**The verdict on a built graph.** Route B reads its verdict off the classes its build stored,
in discovery order, by the prefix rule of [VER-012] AC3.

⟦s2|*If* the build of the Route B graph is stopped, because it runs out of total budget or is cancelled ([VER-013]), *then* Route B *shall* answer `Unknown`, whatever classes the build stored.⟧

⟦s3|*If* the build is not stopped and a stored class violates a safety property, or an expanded class at which the net rests violates a quiescence property, *then* Route B *shall* answer `Violated`, also when the graph does not close.⟧

⟦s4|*If* Route B answers `Violated`, *then* the class its counterexample ends at *shall* violate the property: a stored class for a safety property, an expanded class at which the net rests for a quiescence property.⟧

⟦s5|*If* the build is not stopped and no class violates the property, *then* Route B *shall* answer `Proven` when the graph closes and `Unknown` when it does not.⟧

*If* the Route B graph does not close, *then* Route B *shall not* answer `Proven`.

**The reason of a truncation.** ⟦s24|*When* Route B answers `Unknown` because its graph reached the class bound, the reason *shall* name the class-bound option with its value as `<option>=<value>`, the option spelled as the implementation's verifier spells it (`nu_max_classes` in Rust and Python, `nuMaxClasses` in Java and TypeScript).⟧ ⟦s25|*If* no budget place is declared, *then* that reason *shall* advise declaring one.⟧ ⟦s26|*If* a budget place is declared, *then* that reason *shall not* advise declaring one, and *shall* name the places with the highest token counts in the classes the build stored, at most three, each with the highest count it holds in a stored class, the highest first and equal counts in code-point order of the place name.⟧ The counts are evidence of where the graph grew, not a claim that a place is unbounded: a budget place bounds the live names, and a place that collects tokens without limit keeps the graph open all the same.

Under modelled injection ([VER-006]) Route B treats an environment place as an inexhaustible
input and so cannot observe its count or the names injected into it; it declines (`Unknown`)
when a verdict would depend on them ([VER-006] AC8).

On a timed net Route B gives a matched join a clock only while one name-symbol is present in
every correlated input, because the executor enables the join only then ([NU-020]). A join whose
inputs hold tokens but share no name has no clock, so its latest bound constrains no other
firing. The clock-restart rule of [TIME-012] reads the name layer too: a firing after which no
name is present in every correlated input restarts the join's clock, even when the inputs still
hold tokens, and a join whose inputs come to share a name starts a fresh clock then. ⟦s6|This holds with
and without the latest-bound relaxation for a late executor ([TIME-013]).⟧

⟦s7|*While* a transition is not enabled with an eligible name ([NU-020], [NU-022]), Route B *shall* hold no clock for it, even when its inputs hold the tokens its arcs require but no name is present in every correlated input.⟧

⟦s8|*When* a transition fires and another transition `j` holds a clock and is not enabled with an eligible name ([NU-020], [NU-022]) in the intermediate marking ([TIME-012]), Route B *shall* take `j`'s clock away, even when `j`'s inputs still hold tokens, and *shall* give `j` a fresh clock if the firing leaves `j` enabled with an eligible name.⟧

⟦s9|*When* a transition fires and another transition `j` holds a clock and is enabled with an eligible name ([NU-020], [NU-022]) before the firing, in the intermediate marking and after the firing, Route B *shall* keep `j`'s clock.⟧

⟦s10|*When* a firing leaves a transition `j` enabled with an eligible name ([NU-020], [NU-022]) and `j` held no clock before it, Route B *shall* start `j`'s clock at that firing.⟧

⟦s11|*When* a transition fires, Route B *shall* take its clock away and *shall* give it a fresh clock if the firing leaves it enabled with an eligible name ([NU-020], [NU-022]).⟧

⟦s12|*While* time passes, Route B *shall* keep the marking and the start of the clock of every transition enabled with an eligible name ([NU-020], [NU-022]), and *shall* advance the clock reading by the time that passed.⟧

⟦s13|Route B *shall* fire a transition only when it holds a clock that has run for at least the transition's earliest bound ([TIME-001]), and *shall* leave the clock reading unchanged at a firing.⟧

⟦s14|Route B reads every coloured token through one name.⟧ ⟦s15|It assumes that each key and relay
projection reading a coloured place returns the name its writer put there: the name a mint
stamped, or the name a relay or consumer carried over.⟧ The analysis cannot inspect a projection,
so this is a contract on the net, like the mint contract of [NU-010]. Two projections that read
one place differently, or a projection that returns no name for a written token, fall outside
it.

⟦s16|Both routes read a coloured write as a fresh name only for a declared mint ([NU-010]), and as
the consumed name only for a coloured consumer ([NU-051]).⟧ A write the executor makes on timeout
is read by what it is: a forward carries the consumed token's name and a unit token has none.
Where no role reads a coloured write faithfully, the net is outside both routes.

**Soundness.** Both routes are sound against the untimed executor, with no environment place,
while the projections and the actions keep the contracts above.

⟦s17|*If* the coloured places start empty, every transition is in the fragment for its role, every key and relay projection reads the name its writer put there, and every declared mint and coloured consumer keeps its contract ([NU-010], [NU-051]), *then* Route B *shall* answer `Proven` for a safety property only if no marking the untimed executor reaches violates it.⟧

⟦s18|*If* in addition every correlated input takes at least one token, *then* Route B *shall* answer `Proven` for a quiescence property only if no marking the untimed executor reaches and rests at violates it.⟧

⟦s19|*If* Route A builds its plan with the colour-slot bound of [NU-053], every key and relay projection reads the name its writer put there, and every declared mint and coloured consumer keeps its contract, *then* a `Proven` of the coloured encoding of a safety property *shall* hold of every marking the untimed executor reaches.⟧

⟦s20|*If* in addition no transition of the net is reapable, *then* a `Proven` of the coloured encoding of a quiescence property *shall* hold of every marking the untimed executor reaches and rests at.⟧

**The name-blind fallback.** Where neither route decides, the verifier answers through the
*name-blind pipeline* ([VER-001]): every phase of the SMT pipeline that reads the flat net, the
linear bound of [VER-015], the bounded witness phase of [VER-025] and the fixpoint query without
the name-coloured encoding among them. It reads a matched transition as its counts. Elsewhere
this spec calls it the sound over-approximation; it is sound through the two rules below, and it
over-approximates the ν semantics only on a net without a key drain.

A matched transition takes its off-key inputs first in first out, whatever their names
([NU-020]), and a fixed count of the chosen name from each key input that is `one` or
`exactly(n)`, so the flat net can fire it from the same counts and leaves the same counts. An
input of a matched transition that is `atLeast(n)` or `all` on one of its key places, a **key
drain**, is different: the executor takes every token of the chosen name from the place and leaves
the tokens of other names there, while the flat net empties the place. The flat net then loses
tokens the executor keeps, so a marking the executor reaches can be unreachable in the flat net,
and a name-blind `Proven` can be false. Neither route takes a net with a key drain: Route B's
fragment classifier gives a key drain no role ([NU-051]), and Route A's fragment has no
consume-all arc on a coloured place, which every key place is.

⟦s21|*If* the name-blind pipeline proves a property of a net with a key drain, *then* the verifier *shall* answer `Unknown` instead, with a reason that names the transition and the key place of every key drain of the net.⟧

A name-blind `Violated` can be spurious too: its run may fire a matched transition on tokens of
two different names, which the executor never does (criterion #1). A run that fires no matched
transition is a run of the net whatever the names, since every other transition takes its inputs
first in first out.

On a net with match transitions, the name-blind pipeline decides only a reachability-safety
property with a declared budget place. For any other property, or without a budget place, Route B
is tried before the pipeline runs, and every verdict of the pipeline is `Unknown` with the reason
of its case: the property depends on quiescence, which a join that fires on any names distorts,
or the fresh names are unbounded ([NU-040]). For a `Proven` of a net with a key drain, the
key-drain reason above comes first. The rules below are for the case the pipeline decides.

⟦s22|*When* the name-blind pipeline answers `Violated` for a reachability-safety property of a net with match transitions and a declared budget place, and Route B has not been tried in the verification call, the verifier *shall* try Route B, and *shall* answer Route B's verdict, with Route B's counterexample, when Route B answers `Proven` or `Violated`.⟧

⟦s23|*If* the name-blind pipeline answers `Violated` for a reachability-safety property of a net with match transitions and a declared budget place, and Route B does not answer `Proven` or `Violated` in the verification call, *then* the verifier *shall* answer `Unknown`, with a reason that names the matched transitions the counterexample fires, unless the counterexample fires no matched transition.⟧ A `Violated` without a counterexample counts as one that fires a matched transition. The reason also says why Route B did not decide.

An `Unknown` of that case is not final either. Route A and the name-blind pipeline give up on
nets whose Route B graph can still close: the fixpoint query times out, no solver can be started,
or the verifier refuses the verdict a phase answered.

⟦s27|*When* the verification call of a reachability-safety property of a net with match transitions, a declared budget place and no key drain would answer `Unknown`, Route B has not been tried in the call and the call is not stopped ([VER-013]), the verifier *shall* try Route B, and *shall* answer Route B's verdict, with Route B's counterexample, when Route B answers `Proven` or `Violated`.⟧

⟦s28|*If* Route B, tried for such an `Unknown`, answers neither `Proven` nor `Violated`, *then* the verifier *shall* answer `Unknown`, with a reason that gives the reason of that `Unknown` and why Route B did not decide.⟧

A refusal before every route is not such an `Unknown`: an unresolved property place or a verified
net that cannot be built ([VER-003]), or a mint or carrier declaration that names nothing in the
net ([NU-010], [NU-051]). Route B never decides a net with a key drain ([NU-051]), so the
key-drain `Unknown` above stands.

The two rules on a name-blind `Violated` do not apply to a verdict of Route A's coloured encoding
or of Route B, and the rule on an `Unknown` does not apply to one of Route B. Under `Ignore`
with environment places registered, a `Proven` of Route B is downgraded as [VER-006] says, so
Route B does not decide there.

**Acceptance Criteria:**
1. (**NU-050 #1**) A property whose counterexample requires two *different* names
   to be equal is not reported on the exact path, unlike the value-blind
   over-approximation.
2. (**NU-050 #2**) An unbounded-fresh-name net without a budget place never yields
   `Proven`: its Route B graph does not close, and the verdict is `Unknown` unless a stored
   class violates the property, in which case it is `Violated` by the prefix rule of
   [VER-012] AC3.
3. Two forks mint one name each into the two inputs of a join with `window(0, 5)`, and a
   watchdog marks `BAD` at `delayed(10)`. Route B reports `unreachable(BAD)` violated, on time
   and late: the join is never enabled, so its deadline does not hold back the watchdog.
4. A join at `delayed(10)` is count-enabled from 1 ms and first shares a name at 5 ms. Route B
   lets it fire at 15 ms at the earliest.
5. **A key drain.** `F1: go1, budget → A, B` and `F2: go2, budget → A, ready` are declared mints;
   `J` takes `atLeast(1)` from `A`, one token from `B` and one from `ready`, keys `A` and `B` by
   name and marks `done`; `G: A, done → X`. From one token on `go1`, one on `go2` and two on
   `budget`, under EXTENDED, with no carrier place and atomic firing: `placeBound(X, 0)` is never
   `Proven`. With `budget` declared a budget place it is `Unknown`, with a reason that names `J`
   and `A`. The executor marks `X` (`F1`, `F2`, `J` on the name of `F1`, `G` on the token of `F2`
   that `J` left on `A`), and the flat net never does.
6. **A refuted counterexample.** `F1: job, budget → A` and `F2: job2, budget → B` are declared
   mints, and `J: A, B → budget, done` keys `A` and `B` by name. `job` and `job2` are
   environment places under `AlwaysAvailable` or `Bounded(1)`, `budget` starts with two tokens,
   EXTENDED, no carrier place. With and without `budget` declared a budget place,
   `placeBound(done, 0)` is `Proven` by Route B: the two mints never share a name, so `J` never
   fires, and the name-blind run that fires `J` on two names is not reported.
7. **A truncation with a budget place.** `F: budget → A, B` is a declared mint, `J: A, B → budget`
   keys `A` and `B` by name, and `S: tick → tick, spill` adds a token to `spill` at every firing.
   `budget` and `tick` start with one token each, EXTENDED, no carrier place, a class bound of 50.
   `nameAligned([A, B])` is `Unknown` from Route B. With `budget` declared a budget place, the
   reason contains `nu_max_classes=50` (`nuMaxClasses=50` in Java and TypeScript), names `spill`
   and does not advise declaring a budget place; without it, the reason advises declaring one.
8. **A budgeted `Unknown` goes to Route B.** The net of AC6 with `budget` declared a budget place,
   verified with no usable `z3` executable: the pipeline cannot send its queries, and
   `placeBound(done, 0)` is `Proven` by Route B.
9. **Both reasons.** The net of AC7 with `budget` declared a budget place, verified with no usable
   `z3` executable: `placeBound(A, 1)` is `Unknown`, and its reason gives both the missing solver
   and Route B's truncation at `nu_max_classes=50`, naming `spill`.

**Depends on:** [VER-001], [VER-003], [VER-004], [VER-006], [VER-012], [VER-013], [VER-015], [NU-001], [NU-010], [NU-020], [NU-040], [NU-051], [NU-053], [TIME-001], [TIME-012], [TIME-013]
**Test derivation:** Encode a join whose spurious untimed counterexample equates
two distinct correlation ids; verify the exact carve-out (Route A bounded
name-colouring) eliminates it, while a same-name join still reaches its merge. Run the nets of
AC5 to AC9 in every implementation, the Python binding included."#
