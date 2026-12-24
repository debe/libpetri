# `lean/` — machine-checked soundness: verifier abstraction + precompiled hot loop

A Lean 4 development with two axes.

**Axis 1 (original): is the SMT verifier's untimed abstraction actually an
over-approximation of the executor's semantics?** Every false-`Proven` bug in
the project's history — `667e67d`, `a4038f5`, `c23cd9e` (NU-052), `98b9297`
(VER-006), NU-051 — is a case where it was not. That failure mode is the worst
one available: the verifier answering "safe" about an unsafe net.

**Axis 2 (this extension): is the precompiled executor's hot loop correct?**
`PrecompiledBackend` (flat ring-buffer token pool, opcode-stream consumption,
two-level bitmaps) must be observationally identical to the `BitmapBackend`
reference. The development models the flat pool at full fidelity and proves
token conservation ("no missing tokens") plus a per-cycle backend refinement.
The original scope note said engine bugs were "runtime plumbing no proof of the
firing rule can reach" — that remains true of the *async* plumbing (sync-throw
containment, `Out.Timeout` context lifetime, cross-thread `marking()`), but the
backend seam turned out to be exactly provable territory: four real
Bitmap/Precompiled divergences (ready-order tie-break, read-vs-reset ordering,
duplicate-input-place panic, unknown-place token drop) sat in code the
differential suite never reached, and each is retrodicted here.

## Build

```bash
cd lean
lake exe cache get          # once per Mathlib bump: prebuilt Mathlib oleans
lake build
```

Toolchain is pinned in `lean-toolchain` (Lean 4.32.2), and Mathlib in `lakefile.toml` at the
matching tag. Mathlib replaces hand-rolled machinery (`Relation.ReflTransGen`, `Finset.sum`,
sortedness lemmas) and carries the proofs under `Libpetri/Novel/`. Import individual Mathlib
modules, never `Mathlib` as a whole: CI fetches only the cached oleans of the imported modules
(`scripts/lean-ci-deps.sh`) and never builds Mathlib. CI then runs `lake build`, a
`sorry`/`admit` grep, a `#print axioms` check on the headline theorems, and the proof-graph
freshness check.

## Proof-dependency graph

[`graph/`](graph/README.md) maps every theorem to the declarations it depends on, per spec
requirement. **[Open the interactive graph](https://libpetri.org/proof-graph/)** (generated into
`docs/proof-graph/index.html`, served by GitHub Pages).

## What is proved

`Libpetri/Soundness.lean` — **Proposition 1**, `α(R(N)) ⊆ R(N̂)`
(`theory/verification-preserving-neural-substitution.typ`, where it is a proof
sketch). `proposition_one` is the reachability statement; `prop1_step` is the
simulation lemma carrying it.

It holds under two side conditions, and **the shipped encoder checks neither**.
Both are shown necessary by a concrete decidable counterexample, so neither is
proof bureaucracy:

### Finding 1 — a consume-all arc must be unguarded — **resolved by removing guards**

`GuardFreeConsumeAll`, witness `guard_hypothesis_is_necessary`.

**Status: discharged.** Input guards have since been deleted from Rust and TypeScript
(they were already absent from Java, and `IO-006` had tombstoned them in 2026-02 —
the implementations were drift from an unfinished breaking change). With no per-arc
predicate left, `GuardFreeConsumeAll` holds vacuously for every net that can now be
built, so Proposition 1 applies unconditionally on this axis and the encoder has
nothing left to be blind to.

The model below is kept deliberately: it is the evidence that motivated the removal,
and the record of what the abstraction could *not* have been made sound against.

`net_flattener.rs` never inspects an input arc's guard, so the encoder emits
`m'_i = post[i]` — place emptied — for every `In::All` / `In::AtLeast` place
(`firing_conditions`, `smt_encoder.rs`). The executor consumes only
guard-*matching* tokens (`BitmapBackend::consume_for_firing` in `bitmap_backend.rs`,
`remove_matching`), so guard-failing tokens survive the firing.

Concretely: place holds `[1, 2]`, guard accepts only `1`. The executor leaves
one token; the abstraction says zero. The abstract successor is *smaller* than
the concrete one, which is how `PlaceBound` gets a false `Proven`.

It was reachable through the documented API in Rust (`all_guarded`) and TypeScript
(`all(place, guard)`), with Python inheriting Rust's. **Java was never affected** —
its `Arc.In` records carried no guard field, because `6558113` had already removed
them there. So this was a two-verifier gap, not three.

### Finding 2 — an action writes at most one token per output place

`UnitOutput`, witness `unit_output_hypothesis_is_necessary`.

`validate_out_spec` (`executor_core/output.rs`) is a **set-membership**
check — it verifies *which* places the action wrote to, never how many tokens
it wrote to each. So an action satisfying `Out::Place(p)` may write any number
of tokens to `p`, while `flatten_with_reapable` (`net_flattener.rs`) fixes the abstract gain at one
token per branch place (`all_places` returns a `HashSet`).

Neither paper states this condition. Paper A's Assumption W1 ("observationally
pure with respect to the marking") constrains side channels, not output
multiplicity, so it does not imply it.

## What is proved — axis 2, the precompiled hot loop

`Libpetri/RingArith.lean` + `Libpetri/Ring.lean` — the flat token pool at
full fidelity (`token_pool` + `place_offset`/`ring_head`/`ring_tail`/
`ring_capacity`/`token_counts`, including `grow_ring_static`'s
block-append-and-leak). `Pool.WF` is RB1–RB3 (ring well-formedness, slot
occupancy — what makes `ring_remove_first`'s `.unwrap()` total — and block
disjointness); `Pool.proj` is the refinement map onto per-place FIFO lists
(`materialize_marking`). Every ring primitive carries a WF-preservation and a
projection-effect lemma: `removeFirst` pops the head, `addLast` appends
through the grow path (`growRing_proj_self` = RB5's grow half), `peekFirst` is `head?`, and
`removeMatching_some` is RB6 — both compaction slides remove exactly the
first predicate match and preserve survivor order.

`Libpetri/Compile.lean` + `Libpetri/Conservation.lean` — the compiled consume
program (`compile_consume_ops`, inputs then RESET tail, the
`reset_ops_start` boundary) and its interpreter. **`token_conservation`** is
the headline "no missing tokens" theorem: over one firing, every place's
pre-fire queue is *exactly* `delivered ++ reset-destroyed ++ survivors` as a
list equality — nothing lost, nothing duplicated, order preserved.
`consume_faithful` (IO-007 prefix delivery), `produceAll_spec` (EXEC-020
tail append), and reads-as-`head?` complete the FR group.

`Libpetri/Enablement.lean` — the presence bitmap and the dirty set.
`fireConsume_dirty_sound` is CONC-005's load-bearing fact: any state change
that can flip another transition's enablement marks it dirty, because
`canEnable` reads only touched places, a firing changes only consumption
places, and `affected_transitions` covers every toucher. `disable_frame`
shows the EXEC-003 loser path is sound *without* marking dirty;
`updateEnablement_sync` shows the dirty scan restores exact enablement.

`Libpetri/Refinement.lean` — **`precompiled_refines_bitmap_immediate`**: on
the untimed/immediate fragment (the production fast path), any number of
executor cycles keeps the precompiled backend's materialized marking equal to
the reference backend's `Marking`, with identical firing decisions — actions
abstracted to a pure emission function whose inputs are proven identical
(`inputs_bag_rel` / `reads_bag_rel`), so equal outputs are derived, not
assumed.

`Libpetri/Sched.lean` — the general (timed / multi-priority) ready path with
abstract `Nat` clocks. The canonical order `(priority DESC, enabled_at ASC,
tid ASC)` is a strict total order on distinct tids, so a sorted permutation
of the ready set is *unique* (`eq_of_perm_of_sorted`) — which is why fix
(a)'s `sort_unstable_by` is deterministic — and
`collect_ready_general_refines` forces the post-fix per-level drain
(`LevelBlocks`, RQ1–RQ4) and the reference's stable sort onto the same list.
The full timed-cycle refinement (deadlines, TIME-012 restarts) remains
future work; only the ready-collection phase — where divergence (a) lived —
is covered.

## What is proved — the verifier's strengthening and the ν graph's interning

`Libpetri/StateEquation.lean` — [VER-016]. **`rows_hold`**: with one firing
counter per flat transition, every non-injected place satisfies its row on
every reachable `(M, n)`: `m_p = M0_p + C_p·n` where no consume-all or reset arc
clears `p`, and `m_p ≤ M0_p + C_p·n` where one does (AC2), because a clearing
firing's guard needs `m_p ≥ pre`. **`state_equation_reach_eq`**: conjoining
those rows and every gate-validated P-invariant into the transition rules
reaches the same augmented states. `equality_row_is_unsound_on_a_clearing_place`
is why the clearing row is `≤`. The certificate check over `(M, n)` (AC3) is
not modelled.

`Libpetri/Strengthening.lean` also proves **`quiescent_count_clause_exact`**
([VER-002] AC8): the `QuiescentCount` arm's `Bad` is exactly quiescence ∧
((Σ < min ∧ every waiver empty) ∨ Σ > max), so its `false` fallbacks hide no
violation. Quiescence itself (`encode_quiescent`) is a parameter, not a model.

`Libpetri/Semiflow.lean` — two corollaries of `Strengthening.lean`.
**`semiflow_union_sound`** ([VER-007]): conjoining the gate-validated
P-semiflows alongside the null-space basis preserves the abstract reachable
set, so the `semiflowInvariants` option is pure strengthening — it can close a
proof IC3 could not, never manufacture one. `semiflow_gate_is_necessary` is
the reminder that the semiflow source must pass the *same* gate (a Farkas row
is semi-positive and `y·C = 0` by construction, and `yUnit` is exactly such a
row on `netAll`). **`vacuous_colour_layer`** ([NU-053] AC6): at colour-slot
bound `k = 0` every place a covering semiflow weights is empty on the whole
reachable set, so every mint, join and coloured consumer is dead and the
zero-slot coloured encoding — which emits no rule for them — is exact rather
than a fallback. That is the semiflow bound `build_plan` read before the LP
bound; the shipped bound has the twin `vacuous_colour_layer_lp`
(`Novel/RouteA/SlotBound.lean`).

`Libpetri/Interning.lean` — hash-consing in `NameStateClassGraph.build`.
**`interned_keys_eq`** / `interned_edges_eq` ([VER-012]): under
key-equivariance of the successor step, exploring from any key-preserving
representative reaches the same canonical keys and the same `(key, label,
key)` edges as exploring from the states themselves — the memory change is
semantics-free. `equivariance_is_necessary` is the witness that a step reading
a datum the key hides loses a reachable class; it is the shape of the
`ready_earliest` hole that made the base intern key carry the earliest-ready
times alongside marking and zone.

## What is retrodicted

The acceptance criterion for this spike: the model must have enough resolution
to see defects that really happened, not just restate the paper.

`Libpetri/Priority.lean` — **`c23cd9e` (NU-052)**. `PrioritySemantics::Conflict`
*removes* transitions from the analysed relation, so it can only lose behaviour;
Paper A step 4 states priorities are not encoded, so Theorem 2 never covers this
mode. `preFixPrune` (before the `willFire` guard) and `postFixPrune` (shipped)
are separated by `willFire_guard_is_necessary`: a base-enabled but name-disabled
ν join out-competes the orphan drain, so the pre-fix condition prunes a firing
the executor really does perform. `inFlight_guard_is_necessary` does the same for the
[VER-004] guard added on 2026-09-30: a pruner whose earlier firing is still in
flight pre-empts nothing, since Java and TypeScript do not start it again.

`Libpetri/Retrodict.lean` — **`98b9297` (VER-006)**.
`envless_reach_is_trivial` proves that without the injection rule the reachable
set is exactly `{M₀}`, so `false_proven_without_injection` establishes
`PlaceBound(p₁, 0)` vacuously; `injection_reaches_violation` shows the bound is
violated once `encode_injection_rule`'s injection rule is present.

`Libpetri/RetrodictExec.lean` — **the four backend divergences** (pre-fix
commit `1bdf586`), each with a concrete minimal witness:
`tid_order_diverges` (ready order by tid instead of enablement time),
`read_reset_order_diverges` (reads peeked after resets drained),
`canEnable_insufficient_for_totality` (duplicate input arcs pass
`cardinality_check` yet the second `ring_remove_first` unwraps `None`), and
`unknown_place_drop` (pre-fix `produce_token` was the identity for unknown
places — a token lost without trace). None was reachable by the differential
suite before the fixes' new tests.

## Scope

**In:** untimed fragment, all five arc kinds, input cardinalities, XOR
flattening, environment places, conflict-priority pruning; and (axis 2) the
flat ring-buffer pool at full fidelity, the consume opcode program, the
presence/dirty bit machinery, the immediate-fragment backend refinement, and
the general-path ready ordering with abstract `Nat` clocks. Six later
modules extend both axes:

- `TimedCycle.lean`: the TIME-013 ruling. A reaped transition stays disabled
  until a token on one of its input places changes (`bb_reaped_stays_disabled`,
  `reaped_rearms_on_touch`), in both backends. `deadline_reap_dirty_diverges`
  is kept as the retrodiction of the precompiled re-arm the ruling removed.
- `MatchCache.lean` — `match_cache_lockstep` at queue-contents granularity
  under the fast-path eligibility gate, plus a necessity witness per conjunct.
- `StateEquation.lean` — the [VER-016] rows hold on every reachable
  augmented state, so conjoining them is sound; the clearing-place row must
  be `≤`.
- `Strengthening.lean` — P-invariant strengthening preserves the abstract
  reachable set under H1/H2/H3′. H1 is what shipped the consume-all/reset
  guard now in all three validators.
- `Semiflow.lean` — `semiflow_union_sound`: the gate-validated P-semiflows
  may be conjoined alongside the basis ([VER-007]); `vacuous_colour_layer`:
  the `k = 0` plan of the semiflow bound is exact ([NU-053] AC6;
  `vacuous_colour_layer_lp` is the twin for the LP bound).
- `Interning.lean` — `interned_keys_eq`: hash-consing the ν graph's base
  class and name layer reaches the same quotient graph, given
  key-equivariance of the successor step; `equivariance_is_necessary`
  witnesses the hypothesis.

**Out:** real-valued time; the full timed-cycle refinement between the two
backends (the TIME-013 reap is modelled on one control cell in
`TimedCycle.lean`, and of the cycle only the ready-collection phase is
covered); the timed state-class graph beyond the premises `Novel/TimedScg/`
states (its successor zones and millisecond grid are modelled there); the
async loop and action plumbing (actions are pure emission functions here;
the start and completion of a firing are modelled only as the verifier reads
them, untimed, in `Novel/InFlight.lean`, which also leaves out priorities and
`ctx.flush()`); ν-match `best()` selection and tie-break (NU-022 AC2 stays a
differential-test claim; `MatchCache.lean` covers queue contents only); the
u64 word packing and two-level summaries (bit/set granularity only; PERF-042
AC4 pins the words differentially); the u32 opcode encoding (FR4 is proven
on the structured op stream); the ν-budget retrodiction `a4038f5` (the ν name
layer itself is modelled by `Novel/RouteA/` and `Novel/RouteB/`, which
retrodict `667e67d` and discharge the equivariance `Interning.lean` assumes);
Lemma 0 quiescence; extraction to the four implementations.

`Libpetri/Novel/` holds Mathlib-based proofs on models of the Rust
functions. Two discharge properties the files above assume: `canonical_key`
is a complete invariant of the symbol-renaming orbit (`CanonicalKey.lean`),
and every row the Farkas enumeration returns is a semiflow (`Farkas.lean`;
env-injector columns not modelled). They are not yet wired into the
hypotheses of `Interning.lean` and `Semiflow.lean`. The other four stand
alone:

- `Enumeration.lean` — `net_enumeration_exact` ([VER-017]): a closed
  breadth-first class exploration discovers exactly the reachable markings,
  so the modelled route's verdict is sound and complete. It carries over to
  the shipped route under two assumed premises: on an immediate-only net
  `compute_successor` yields exactly the `fireA` successors, and the class
  `canonical_key` is marking equality. Environment injection, the state-space
  cache and the counterexample path are not modelled.
- `Commoner.lean` — `commoner` ([VER-020] AC2): in an ordinary net, if every
  nonempty siphon contains an initially marked trap, no reachable marking is
  dead. `ordinary_is_necessary` (AC3) and `marked_trap_is_necessary` witness
  the arc-weight guard (`commoner_applies`) and the marked-trap test in
  `structural_check`. The siphon and trap fixpoints themselves are not
  verified.
- `Dbm.lean` — `empty_iff_flagged` ([VER-011] AC2): in-place Floyd–Warshall
  followed by the negative-diagonal check flags a zone empty exactly when it
  has no solution (exact rationals, a finite reference row, tolerance 0; the
  shipped `1e-9` tolerance can only miss an emptiness); `sat_permD` (AC4)
  covers clock reordering.
- `ResetArc.lean` — `reset_arc_semantics` ([CORE-034]): a reset arc never
  affects enablement and leaves its place holding only what the firing
  produced (token counts; tokens a same-pass action deposited, which survive
  a reset per EXEC-003 AC5, are not modelled).

Seventeen more roots import the rest of `Libpetri/Novel/` into `Libpetri.lean`:

- `ForwardDeposit.lean` ([IO-013], [IO-014], [IO-016]): a timeout forward
  deposits one token per token consumed, so a flat row may deposit more than
  one token in a place; Proposition 1 holds over such rows
  (`forward_reachability_simulated`).
- `Seam.lean` ([VER-001], [CORE-072]): the flat index is a list of declared
  names, and a CHC `Proven` is a statement about the caller's marking
  (`chc_proven_sound`).
- `LinearBound.lean` ([VER-015]): every weighting the shipped check accepts
  proves the property (`linear_bound_sound`).
- `TerminalRewrite.lean` ([EXEC-042]): the terminal rewrite reaches exactly
  the strict-stop markings for atomic firings (`terminal_rewrite_exact`), and
  only over-approximates them with environment places.
- `ReapingVsUntimed.lean` ([VER-004] AC3, [TIME-013]): the witness that
  reaping breaks the untimed quiescence verdict (`reaping_refutes_ver004_ac3`),
  while every marking property still transfers.
- `Certificate.lean`: the three IC3/PDR certificate checks prove the verdict
  (`vc_sound`), and what they cannot catch (`vc_blind_to_seam`).
- `TimedScg.lean` ([VER-010], [VER-011], [VER-023], [TIME-012], [TIME-013]):
  the timed state-class successor is sound for the Time Petri net semantics
  (`successor_sound`), and the graph with latest bounds dropped covers a late
  executor that reaps (`late_run_sound`).
- `SiphonSearch.lean` ([VER-020]): the siphon search and trap contraction
  decide what Commoner's theorem needs (`structural_check_sound`).
- `FiringBound.lean` ([VER-019]): a ranking bounds every run
  (`ranking_bounds_runs`), and the bounded model check is exact at each
  depth (`bmc_complete`).
- `Pairwise.lean` ([VER-002]): pairwise mutual exclusion is violated iff two
  entries are marked (`any_pairsOf_iff`).
- `TransferRows.lean` ([IO-014], [VER-017]): drained forwards are
  marking-dependent rows the graph routes decide exactly
  (`transfer_reachability_simulated`).
- `ReapAware.lean` ([VER-002], [VER-004], [TIME-013]): reap-aware quiescence
  is sound for every timed run of either backend (`rest_sound`,
  `reap_aware_ac3`).

- `RouteA.lean` ([NU-050], [NU-053]): the name-coloured encoding covers every
  ν run for any colour-slot bound (`coloured_simulates`). `build_plan` is
  modelled with the declared-mint and timeout-write gates of [NU-010]
  (`RouteA/Plan.lean`), and the shipped consumer rule, which nets a self-loop,
  needs no self-loop premise (`routeA_safety_sound_shipped`). The slot bound
  `k` is the floor of a linear program's optimum, found by an untrusted exact
  simplex in each implementation; only the checker that re-validates its
  weighting is modelled (`RouteA/SlotBound.lean`, `checkCover_sound`), so a
  plan from the shipped `build_plan` meets the premises whatever the simplex
  answered (`buildPlan_premisesS`, `routeA_safety_sound_plan`).
- `RouteB.lean` ([NU-050], [NU-052]): the name-partition graph's `Proven` holds
  for the untimed, environment-free executor. The shipped `classify` and the
  builders' checks discharge the distinct-key and positive-count premises
  (`classifyS_inFragment`, `builderOK_posKeys`). `RouteB/Aligned.lean`
  ([NU-055]) extends this to the first property that reads the name layer:
  a `Proven` of `NameAligned` or `QuiescentNameAligned` on a list of
  coloured places means all tokens in them together carry one name
  (`routeB_untimed_nameAligned_sound`,
  `routeB_untimed_quiescentNameAligned_sound`). The predicate depends only on
  which places the list holds (`alignedAll_congr_mem`), reads only the class
  key (`alignedAll_key_inv`) and ignores an uncoloured member
  (`alignedAll_uncoloured`), which is why that query must not prove.
- `EnvSemantics.lean` ([VER-006], [VER-022]): injection, the `Bounded(k)`
  guard, the relaxed quiescence check and `Arrivals`. `verify_net` now checks
  the two `Bounded(k)` premises (`EnvSemantics/Premise.lean`).
- `InFlight.lean` ([VER-004], [EXEC-042]): the in-flight split net covers
  every interleaving of action starts and completions, the actions a
  terminal stop abandons included (`split_covers_executor`,
  `split_safety_sound`, `split_rest_sound`), for any split set that contains
  the transitions with a tested output. A `QuiescentCount` lower bound also
  needs every depositor into its counted and waiver places split
  (`quiescent_count_stop_sound`, `terminal_stop_witness`). An atomic run
  suffices when no output is tested non-monotonically
  (`atomic_covers_executor`).
- `RestTransitions.lean` and `RestTransitions/` ([VER-026]): the guard that
  fires a listed transition only at rest covers every run of a host that keeps
  the premise, actions in flight and environment steps included. `Stubborn`:
  the two-phase reduction keeps every dead marking. `RouteA`, `RouteB`,
  `NameBlind`: the guard on nets with ν-joins. `Witness`: one net per condition
  on which dropping it gives a wrong answer. Not proven: names together with
  actions in flight on Routes A and B, injections of `AlwaysAvailable` and
  `Bounded(k)` on Route B (only the guard is shown exact there), and that the
  rows of a net rewritten by the split are the split steps of the model.

The immediate-fragment refinement also idealizes the EXEC-003 recheck the same
way on both sides — `pcRecheck` and `bbRecheck` both re-read the *live*
marking — which is why divergence #5 fell outside the proven correspondence.
That idealization now elides more than it did when the note was first written.
Since the EXEC-003 AC3/AC4 work the shipped recheck differs from live twice
over: presence comes from a fire-pass snapshot copied from live once per pass
and thereafter only *cleared* per place by `update_bitmap_after_consumption`
(never re-published, which is the fix for #5), and the counting checks run
with `pre_deposit = true`, subtracting the pass's `deposit_delta` so that a
token a same-pass synchronous action deposited satisfies no cardinality gate
and defers any ν-join on that place wholesale. Both backends implement the
snapshot and the delta in lockstep, so the equal-idealization argument still
holds and the refinement theorem still says what it says — but the model would
not see a divergence in *either* half. An explicit snapshot-and-delta recheck
model remains future work, now with two things to model rather than one.

EXEC-003 AC5 adds a third, on the *consume* side. A draining arc (`all()`,
`atLeast(n)`, a reset) firing later in a pass now takes `drainable(p, live)`
tokens — `live` minus what a same-pass synchronous action deposited — instead
of `live`. The consume model (`Conservation.lean`, `Compile.lean`,
`Basic.lean`) has no notion of a pass, so its drain arms are that function's
`drainable == live` case; its header names the excluded case in as many words,
and `token_conservation` / `consume_faithful` are stated there, not weakened.
`Refinement.lean` is the one model here whose fold *does* carry a same-pass
deposit, and it drains to the live count on both sides, so this is again an
equal idealization: the refinement theorem stands, and would again not see a
divergence. The same explicit model would close all three.

**Modelling assumptions**, each stated in the source where used:

- At most one input arc per place per transition (`specAt`). The flattener sums
  `required_count` over duplicates; nets with two input arcs on one place are
  outside the model.
- Concrete firing is specified at token-count granularity (`alphaFireC`,
  `StepC`), which is all `α` observes.

## Fidelity

A model that drifts from the encoder proves nothing about the encoder. Every
definition carries a doc comment naming the exact shipped function it models.
If one of those functions changes, this development is wrong until the comment
is rechecked: that is the maintenance obligation this directory adds. Code is
cited by name only, never by line number, because a line number goes stale as
soon as the code above it moves; `scripts/no-line-hints.py` rejects one in any
Lean file, this README or the spec.

### Fidelity check

That obligation is mechanized. `fidelity.toml` pins every modeled Rust item —
one `[[pin]]` per function (or type, where the type itself is what is modeled)
with the Lean modules that model it — and `fidelity.lock` records a SHA-256 of
each pinned item's current source span, doc comments and attributes included.
`scripts/lean-fidelity-check.py` re-hashes the pins against the lock, and runs
a citation guard:

- **file coverage** — every `.rs` file cited in a Lean doc comment (every
  `.lean` file under `Libpetri/`, subdirectories included) must have at
  least one pin. This is per *file*, not per item: a comment that starts
  modelling a second function in an already-pinned file is not caught here, so
  add the pin by hand.

`RetrodictExec.lean`'s pre-fix citations (commit `1bdf586`) are historical and
have no pins of their own.

The recovery workflow is printed by the script on every failure; the short form
is re-verify the Lean model against the named Rust item, then
`--update` and commit the lock with the Lean fixes.

### Coverage annotations

A theorem that proves part of a spec requirement says so itself, with the
`@[evidence cites "ID" "fragment"]` attribute (`Libpetri/Spec/Registry.lean`):
the ID is the requirement, the fragment scopes the claim to what the theorem
actually proves. A theorem that supports several IDs carries the attribute once
per ID, comma-separated in one `@[…]`:
`@[evidence cites "EXEC-010" "…", evidence cites "EXEC-013" "…"]`.

The attribute checks the claim where it is written: the tagged constant must be
a theorem declared in the same module, under `Libpetri`, the ID must have the
shape of a spec ID and the fragment must hold a letter or digit.

`spec-tools/Report.lean` (`lake env lean spec-tools/Report.lean`, run from
`lean/`) collects the tags into `report/proof-coverage.json`, one entry per
theorem sorted by module and name, IDs in attribute order. It imports every
Libpetri module directly, so no tag is missed;
`scripts/lean-module-coverage-check.py` fails CI when a module is missing from
its imports. The file is generated: never edit it; CI regenerates it with
`report/requirements.{md,json}` and fails on a difference.
`scripts/spec-coverage-matrix.py` reads it, checks that every ID is active in
`report/spec.json` and regenerates `spec/coverage-matrix.md` under `--update`;
without it the script verifies instead, which is what CI runs.

After adding or editing a `cites` tag, run the steps in this order, since each
reads the output of the one before: `lake build`, then
`lake env lean spec-tools/Report.lean` from `lean/`, then
`python3 scripts/spec-coverage-matrix.py --update` and
`bash scripts/regen-proof-graph.sh` (which runs `lake build` and `Report.lean`
itself). `--update` alone reads the committed `proof-coverage.json`, so the
matrix stays on the old tags and CI fails the report freshness step.

### The spec text lives in Lean

Every file of `spec/*.md` except `coverage-matrix.md` (written by
`scripts/spec-coverage-matrix.py`) is generated from Lean: never edit one, edit its Lean source.
Its first line, an HTML comment, names the source.

- `Libpetri/Spec/Text/<ID>.lean` holds one requirement's text (`requirement_text`, defined in
  `Libpetri/Spec/Text.lean`): ID, title, priority, kind, an optional status, and the body as
  raw markdown in a raw string (`r#"…"#`). A normative span of the body is marked
  `⟦s1|…⟧`; the markdown shows it without the markers. The body's `**Depends on:**` line is the
  one place a dependency is written.
- `Libpetri/Spec/Text/Chapter/Ch<NN>.lean` holds a chapter (`spec_chapter "NN-name.md" scope
  "…"`): markdown chunks (`md r#"…"#`) and requirement texts (`req PERF_001`) in order. The
  `scope` is the chapter's cell in the index's Spec Files table.
- `Libpetri/Spec/Text/Chapter/Ch00.lean` is the index. Its prose is markdown chunks; every table
  and count is a generated block (`table files`, `table tombstones`, `table crossref`,
  `table priorities`) that `Libpetri/Spec/Generate.lean` computes from the chapters and the
  requirement texts: the per-file and total counts of active requirements, the tombstones (texts
  with `status Removed`), each requirement's title, priority and the IDs of its
  `**Depends on:**` line, and the priority distribution.
- `Libpetri/Spec/Text/Chapter/Glossary.lean` is `spec/glossary.md`: markdown chunks and one
  `term "Name" r#"…"#` per entry. A Lean docstring names an entry instead of copying it:
  `Glossary: *Place* (spec/glossary.md)`.
- The runtime ledger, `spec/runtime-defects.md`, is typed declarations
  (`Libpetri/Spec/Ledger.lean`): `runtime_defect RD_NN` (one module per entry under
  `Libpetri/Spec/Ledger/`), `unbuilt_requirement UB_NN` (`Ledger/Unbuilt.lean`) and
  `ledger_divergence` (`Ledger/Divergences.lean`), rendered by the generated blocks of
  `Text/Chapter/Ledger.lean`. Each command checks at build time that every spec ID it names is a
  requirement text (an unbuilt entry's a `Proposed` one), that every Lean name of a defect's
  evidence, written `⟪name⟫`, is a declaration (the entry module imports the modules that declare
  them), that the runtimes are known and that the status is `open`, `fixed, unreleased` or
  `fixed in <version>`.
- A requirement block names spans of its text with `covers PERF_030.s1, PERF_030.s2`. Each
  reference resolves at build time to the span with its line breaks joined into spaces; an
  unknown text or label is a build error. The resolved strings are the block's quotes. The
  statement hash, and with it the sign-off, covers those, the block's reading, assumptions and
  statement, and the whole requirement text (title, priority, kind, status and body as the spec
  shows it): editing any sentence of a requirement changes the hash of every block of it. A `source verbatim` block cannot copy its text with `quote "…"` (a
  build error); `quote` is for `source proposed`, wording the spec text does not hold yet, and
  only for an ID listed in `proposedIds` (`Libpetri/Spec/Generate.lean`, empty today).

After editing a text, a chapter, a term or a ledger entry, run `lake build` and then
`lake env lean spec-tools/Render.lean` from `lean/`, which rewrites every `spec/*.md` declared in
Lean; then regenerate the report as above. Before it writes, Render checks the whole program:
every requirement text is listed by exactly one chapter, every `**Depends on:**` ID is a
requirement text, every `RD-NN` and `UB-NN` a Lean source under `Libpetri/` names is a ledger
entry, and every `Glossary: *…* (spec/glossary.md)` reference names a term. CI renders and fails
when a generated file differs from the committed one.

Nothing outside Lean parses the generated markdown. `Libpetri/Spec/Markdown.lean` is the one
reader of it: it cuts a rendered chapter into requirement sections (a `#### ID:` heading to the
next heading of level 1 to 4), a section into chunks and fields (paragraphs, acceptance criteria,
notes, `**Depends on:**`, test derivation) and into units and sentences. Two commands of
`Libpetri/Spec/Generate.lean` use it:

- `#write_spec_json`, run by `spec-tools/Report.lean`, writes `report/spec.json`: the numbered
  chapters with their `##` sections, every requirement (ID, title, priority, kind, status, file,
  line, section, body, labelled spans, and the fields read back, mentions included), the glossary
  terms and the ledger entries. The spec site (`spec-site/`) and
  `scripts/spec-coverage-matrix.py` read it; the index's Depends On column uses the same reading.
  CI's report freshness step covers it.
- `#audit_spec`, run by `spec-tools/Audit.lean` after `#audit_axioms`, checks the requirement
  blocks against the text as the chapters show it, one `SPEC <rule>` line per finding:
  `uncovered` (a sentence with *shall*, or a numbered acceptance criterion `ACn`, of an ID with a
  verbatim block that no block covers and no `assumes` line of the ID states, or names as `ACn`),
  `span-not-sentence` (a covered span that is not a whole sentence, sentence run or bullet of the
  rendered section, say one inside an HTML comment), `kind-mismatch` and `kind-missing` (the
  text's kind is no block's kind, or a kind B, F or T without a block), `citation-inactive` (an
  `@[evidence cites]` of a removed or unknown ID), `id-inactive`, `evidence-missing` (no evidence,
  kind B without `holds` and `nonvacuous`, no `forbids` or `mutant`), `source-file`,
  `no-heading`, `duplicate-heading`, `proposed-not-allowed`, `unknown-id` and `no-blocks`.
  A sentence is cut at `.`, `!` or `?` before a space and an upper-case letter, digit, quote or
  bracket, after emphasis markers are dropped and whitespace is collapsed.

Nothing in `theory/` is edited by this development; the papers are read-only
reference for the theorem statements.
