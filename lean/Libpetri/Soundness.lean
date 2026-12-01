/-
# Proposition 1 — the abstraction is an over-approximation

`theory/verification-preserving-neural-substitution.typ` Proposition 1:
`α(R(N)) ⊆ R(N̂)`. Every false-`Proven` bug in the project's history is a
violation of this statement for the shipped encoder.

The theorem below is proved under two side conditions the encoder does **not**
check, `GuardFreeConsumeAll` and `UnitOutput`. `guard_hypothesis_is_necessary`
and `unit_output_hypothesis_is_necessary` exhibit concrete nets showing neither
can be dropped — so each is a real gap in the shipped verifier, not proof
bureaucracy.
-/
import Libpetri.Basic
import Mathlib.Logic.Relation
import Libpetri.Spec.Registry

namespace Libpetri

/-! ## A flat transition is a transition together with one outcome

`flatten` (through `flatten_with_reapable` in `net_flattener.rs`) emits one `FlatTransition` per way a firing
can end (`branch_outcomes::outcomes`), all sharing the same `pre`. For a branch the
action writes, that is exactly the set of places that receive one token. The
timeout outcome of a `ForwardInput` batch deposits more than one token in a place;
`Novel/ForwardDeposit.lean` generalises this file to such rows
(`forward_reachability_simulated`). -/
abbrev FlatTransition := Transition × List PlaceId

/-- A net, post-flattening. -/
abbrev FlatNet := List FlatTransition

/-- Both side conditions, over a whole net. -/
def WellFormed (net : FlatNet) : Prop :=
  ∀ ft ∈ net, InputsDistinctPlaces ft.1 ∧ GuardFreeConsumeAll ft.1

/-! ## Helper lemmas -/

private theorem len_filter_le {α : Type} (g : α → Bool) :
    ∀ l : List α, (l.filter g).length ≤ l.length
  | [] => by simp
  | x :: xs => by
    simp only [List.filter]
    cases hg : g x with
    | true => simpa using len_filter_le g xs
    | false => exact Nat.le_trans (len_filter_le g xs) (Nat.le_succ _)

/-- A guard can only ever hide tokens, never invent them. -/
theorem matchCount_le (m : CMarking) (s : InSpec) :
    matchCount m s ≤ (m s.place).length := by
  unfold matchCount
  cases s.guard with
  | none => exact Nat.le_refl _
  | some g => exact len_filter_le g _

/-- `specAt` really does return a spec belonging to the transition, sitting on
the place asked for. -/
theorem specAt_sound {t : Transition} {p : PlaceId} {s : InSpec}
    (h : specAt t p = some s) : s ∈ t.inputs ∧ s.place = p := by
  unfold specAt at h
  exact ⟨List.mem_of_find?_eq_some h, by
    have := List.find?_some h
    simpa using this⟩

/-! ## The simulation lemma

This is the whole content of Proposition 1: one concrete firing is matched by
one abstract firing of the corresponding flat transition. -/

theorem prop1_step
    (m : CMarking) (t : Transition) (prod : PlaceId → Nat) (br : List PlaceId)
    (hGuard : GuardFreeConsumeAll t)
    (hProd : UnitOutput prod br)
    (hEn : enabledC m t = true) :
    enabledA (alpha m) t = true ∧ alphaFireC m t prod = fireA (alpha m) t br := by
  constructor
  · -- Enablement transfers because `matchCount ≤ length`: the abstract guard is
    -- strictly weaker, which is the safe direction.
    unfold enabledC at hEn
    unfold enabledA
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hEn ⊢
    obtain ⟨⟨hIn, hInh⟩, hRd⟩ := hEn
    refine ⟨⟨fun s hs => ?_, fun p hp => ?_⟩, fun p hp => ?_⟩
    · exact Nat.le_trans (hIn s hs) (matchCount_le m s)
    · exact hInh p hp
    · exact hRd p hp
  · -- Effect transfers place by place.
    funext p
    unfold alphaFireC fireA
    by_cases hR : t.resets.contains p = true
    · simp only [hR, if_pos]
      exact hProd p
    · simp only [hR, if_neg, Bool.not_eq_true] at *
      by_cases hCA : consumeAllAt t p = true
      · -- Consume-all place. The encoder claims the place is emptied; that is
        -- only true when the arc is unguarded, which `hGuard` supplies.
        simp only [hCA, if_pos]
        unfold consumedAt
        unfold consumeAllAt at hCA
        cases hs : specAt t p with
        | none => rw [hs] at hCA; simp at hCA
        | some s =>
          rw [hs] at hCA
          obtain ⟨hmem, hplace⟩ := specAt_sound hs
          have hg : s.guard = none := hGuard s hmem hCA
          have hall : consumeCount m s = (m p).length := by
            simp [consumeCount, hCA, matchCount, hg, hplace]
          show ((m p).length - consumeCount m s) + prod p = post br p
          rw [hall, Nat.sub_self, Nat.zero_add]
          exact hProd p
      · -- Ordinary place: `m'_p = m_p - pre[p] + post[p]`.
        simp only [hCA, if_neg, Bool.not_eq_true]
        unfold consumedAt pre alpha
        cases hs : specAt t p with
        | none =>
          show ((m p).length - 0) + prod p = ((m p).length - 0) + post br p
          rw [hProd p]
        | some s =>
          have hCA' : s.card.consumesAll = false := by
            unfold consumeAllAt at hCA
            rw [hs] at hCA
            simpa using hCA
          show ((m p).length - consumeCount m s) + prod p
             = ((m p).length - s.card.required) + post br p
          rw [show consumeCount m s = s.card.required by
                simp [consumeCount, hCA'], hProd p]

/-! ## Proposition 1 over reachability

`StepC` specifies a concrete firing at the granularity `α` observes: it is
enabled, and its effect on token counts is `alphaFireC`. That is exactly what
`consume_for_firing` + `produce_token` establish. -/

structure StepC (m : CMarking) (ft : FlatTransition)
    (prod : PlaceId → Nat) (m' : CMarking) : Prop where
  enabled : enabledC m ft.1 = true
  unit    : UnitOutput prod ft.2
  effect  : alpha m' = alphaFireC m ft.1 prod

/-- One concrete step of `net`: some transition of the net fires as a `StepC`. -/
def StepCRel (net : FlatNet) (m m' : CMarking) : Prop :=
  ∃ ft ∈ net, ∃ prod, StepC m ft prod m'

/-- Concrete reachability `R(N)`: the reflexive-transitive closure of `StepCRel`. -/
def ReachC (net : FlatNet) (m0 : CMarking) : CMarking → Prop :=
  Relation.ReflTransGen (StepCRel net) m0

theorem ReachC.init {net : FlatNet} {m0 : CMarking} : ReachC net m0 m0 :=
  Relation.ReflTransGen.refl

theorem ReachC.step {net : FlatNet} {m0 m m' : CMarking} {ft : FlatTransition}
    {prod : PlaceId → Nat} (h : ReachC net m0 m) (hmem : ft ∈ net)
    (hs : StepC m ft prod m') : ReachC net m0 m' :=
  Relation.ReflTransGen.tail h ⟨ft, hmem, prod, hs⟩

/-- Induction over `ReachC` with the cases of the former inductive
(`induction h using ReachC.rec' with | init | step`). -/
@[elab_as_elim, induction_eliminator]
theorem ReachC.rec' {net : FlatNet} {m0 : CMarking}
    {motive : (m : CMarking) → ReachC net m0 m → Prop}
    (init : motive m0 ReachC.init)
    (step : ∀ {m m' ft prod} (hr : ReachC net m0 m) (hmem : ft ∈ net)
      (hs : StepC m ft prod m'), motive m hr → motive m' (ReachC.step hr hmem hs))
    {m : CMarking} (h : ReachC net m0 m) : motive m h := by
  induction h with
  | refl => exact init
  | tail hr hst ih =>
    obtain ⟨ft, hmem, prod, hs⟩ := hst
    exact step hr hmem hs ih

/-- One abstract step of `net`: an enabled transition of the net fires. -/
def StepARel (net : FlatNet) (a a' : AMarking) : Prop :=
  ∃ ft ∈ net, enabledA a ft.1 = true ∧ a' = fireA a ft.1 ft.2

/-- Abstract reachability `R(N̂)` — the least fixpoint of the CHC rules
(`encode_net` in `smt_encoder.rs`, the body of `encode`, seeds it with `M₀`
and adds one rule per flat transition through `encode_transition_rule`). This is the options-off path;
the firing counters of `EncodeOptions::state_equation` ([VER-016]) are
`StateEquation.lean`'s. -/
def ReachA (net : FlatNet) (a0 : AMarking) : AMarking → Prop :=
  Relation.ReflTransGen (StepARel net) a0

theorem ReachA.init {net : FlatNet} {a0 : AMarking} : ReachA net a0 a0 :=
  Relation.ReflTransGen.refl

theorem ReachA.step {net : FlatNet} {a0 a : AMarking} {ft : FlatTransition}
    (h : ReachA net a0 a) (hmem : ft ∈ net) (hen : enabledA a ft.1 = true) :
    ReachA net a0 (fireA a ft.1 ft.2) :=
  Relation.ReflTransGen.tail h ⟨ft, hmem, hen, rfl⟩

/-- Induction over `ReachA` with the cases of the former inductive
(`induction h using ReachA.rec' with | init | step`). -/
@[elab_as_elim, induction_eliminator]
theorem ReachA.rec' {net : FlatNet} {a0 : AMarking}
    {motive : (a : AMarking) → ReachA net a0 a → Prop}
    (init : motive a0 ReachA.init)
    (step : ∀ {a ft} (hr : ReachA net a0 a) (hmem : ft ∈ net)
      (hen : enabledA a ft.1 = true),
      motive a hr → motive (fireA a ft.1 ft.2) (ReachA.step hr hmem hen))
    {a : AMarking} (h : ReachA net a0 a) : motive a h := by
  induction h with
  | refl => exact init
  | tail hr hst ih =>
    obtain ⟨ft, hmem, hen, rfl⟩ := hst
    exact step hr hmem hen ih

/-- **Proposition 1.** `α(R(N)) ⊆ R(N̂)`, for unit-output steps: `StepC` requires
`UnitOutput`, so every row is read as a set of places receiving one token each. A timeout forward
row that deposits `k ≥ 2` tokens in one place is outside it; `Novel/ForwardDeposit.lean` is
Proposition 1 for such rows (`rows_reachability_simulated`, `forward_reachability_simulated`),
with the integer post `fireAD`. -/
@[evidence cites "VER-004" "abstraction soundness alpha(R(N)) subset R(N-hat) on the untimed flat fragment, under the GuardFreeConsumeAll and UnitOutput side conditions; the CHC encoder is modelled, not extracted. GuardFreeConsumeAll holds of every flat row, which carries no guard since the IO-006 guard removal, but not of every net: a key drain of a ν-net (an atLeast or all input on a match key) is a consume-all arc guarded by the chosen name, and there the flat net does not over-approximate the net, so the verifier refuses a name-blind Proven (NU-050, NU_050_fallback line 1, nu050_keyDrain_not_overapprox)"]
theorem proposition_one
    {net : FlatNet} {m0 m : CMarking}
    (hWF : WellFormed net) (h : ReachC net m0 m) :
    ReachA net (alpha m0) (alpha m) := by
  induction h using ReachC.rec' with
  | init => exact ReachA.init
  | step hr hmem hstep ih =>
    rename_i m1 m2 ft prod
    obtain ⟨_, hGuard⟩ := hWF ft hmem
    obtain ⟨hEn, hUnit, hEff⟩ := hstep
    obtain ⟨hEnA, hFire⟩ := prop1_step m1 ft.1 prod ft.2 hGuard hUnit hEn
    rw [hEff, hFire]
    exact ReachA.step ih hmem hEnA

/-!
## Necessity of the two side conditions

Each counterexample is a complete net plus a reachable concrete marking whose
`α`-image the abstract relation cannot produce. Both are decided by `decide`,
so they are checked, not asserted.
-/

section Counterexamples

/-- A guard that accepts only colour `1`. -/
def guardIsOne : Guard := fun c => c == 1

/-- `t` drains place 0 with a *guarded* `In::All`, producing nothing. -/
def tGuardedAll : Transition :=
  { name := "drain"
  , inputs := [{ place := 0, card := .all, guard := some guardIsOne }]
  , inhibitors := [], reads := [], resets := [] }

/-- Place 0 holds one matching token (`1`) and one non-matching token (`2`). -/
def mGuarded : CMarking := fun p => if p == 0 then [1, 2] else []

theorem guarded_all_is_enabled : enabledC mGuarded tGuardedAll = true := by decide

/-- **Finding 1: a guarded consume-all arc. Discharged for flat rows by deleting guards, back on ν-nets as the key drain.**

The executor consumed only the guard-matching token, so place 0 still held one
token after the firing. The encoder emits `m'_0 = post[0] = 0` for every
`consume_all` place (`firing_conditions` in `smt_encoder.rs`), because
`net_flattener.rs` never inspects the guard. The abstract successor is
therefore *smaller* than the
concrete one — an under-approximation, which is precisely how a
`PlaceBound(p₀, 0)` query gets a false `Proven`.

This theorem motivated removing input guards (`IO-006`, tombstoned 2026-02,
carried through in Rust and TypeScript). The removal discharges `GuardFreeConsumeAll`
for every flat row, not for every net: the per-token predicate has returned as the
ν match key. A matched transition with an `atLeast` or `all` input on one of its key
places, a **key drain** ([NU-050]), takes every token of the chosen name at run time,
which is this guarded consume-all with the chosen name as the guard, while the
flattener empties the place. `nu050_keyDrain_not_overapprox` (`NU_050_fallback.lean`)
is this counterexample on a buildable ν-net. The flattener is not taught about it;
instead the verifier refuses every name-blind `Proven` of a net with a key drain
(`NU_050_fallback`, line 1). -/
@[evidence cites "VER-004" "necessity of the guard-free side condition: concrete counterexample where a guarded consume-all arc makes the untimed abstraction unsound. The IO-006 guard removal discharges it for every flat row; a key drain of a ν-net (an atLeast or all input on a match key, guarded by the chosen name) is this counterexample on a buildable net (nu050_keyDrain_not_overapprox), and the verifier refuses a name-blind Proven there (NU-050, NU_050_fallback line 1)"]
theorem guard_hypothesis_is_necessary :
    alphaFireC mGuarded tGuardedAll (fun _ => 0) 0 = 1
    ∧ fireA (alpha mGuarded) tGuardedAll [] 0 = 0 := by
  constructor <;> decide

/-- `t` moves one token from place 0 to place 1. -/
def tSimple : Transition :=
  { name := "move"
  , inputs := [{ place := 0, card := .one, guard := none }]
  , inhibitors := [], reads := [], resets := [] }

def mSimple : CMarking := fun p => if p == 0 then [7] else []

/-- An action that writes *two* tokens to its single output place. -/
def prodDouble : PlaceId → Nat := fun p => if p == 1 then 2 else 0

/-- **Finding 2.** `validate_out_spec` (`executor_core/output.rs`) compares
place SETS and never token counts, so this action is accepted: the produced set
is `{p₁}`, which is exactly what `Out::Place(p₁)` claims. (The [IO-015]
exact-explanation rewrite tightened WHICH place sets conform — a claim must now
equal the produced set — but the two tokens this action writes to place 1 remain
invisible to it, so the finding stands unchanged.) The encoder fixes the gain at one token per
branch place an action writes (`flatten_with_reapable` in `net_flattener.rs`). Again the concrete
successor escapes the abstract relation. (A `ForwardInput` timeout batch is not an
action write: the flattener deposits its full count, `Novel/ForwardDeposit.lean`.) -/
@[evidence cites "VER-004" "necessity of the unit-output side condition: validate_out_spec checks place membership, never multiplicity, while the encoder fixes the abstract gain at one token per branch place — the hypothesis remains unchecked by the shipped encoder"]
theorem unit_output_hypothesis_is_necessary :
    alphaFireC mSimple tSimple prodDouble 1 = 2
    ∧ fireA (alpha mSimple) tSimple [1] 1 = 1 := by
  constructor <;> decide

end Counterexamples

end Libpetri
