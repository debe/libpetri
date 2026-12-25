import Libpetri.Novel.RestTransitions
import Libpetri.Novel.LinearBound
import Libpetri.Novel.RouteA.Simulate
import Libpetri.Reference.NuLink
import Libpetri.Spec.Req.NU_050_fallback
import Libpetri.StateEquation

set_option autoImplicit false

/-!
# Rest transitions on a ν-net the name-blind pipeline decides ([VER-026] s11, s12, s17, s18)

A ν-join whose inputs hold tokens without a common name is not enabled ([NU-020]), so it does not
keep a host from firing a listed transition. The name-blind pipeline sees counts only and cannot
tell that join from an enabled one. This module proves the two halves of what the pipeline does
about it, and that a proof which ignores the guard stands.

## The model

* The names are those of the reference ν firing `RefNuFire` (`Reference/Nu.lean`), at flat place
  ids, over queue markings. `NuGStep` is **the name-aware guarded net**: an unlisted transition of
  `U` or an environment transition of `E` fires as `RefNuFire` says; a listed one of `L` fires so
  only at `NuRest`, where no transition of `U` is ν-enabled. `K` is a contract on the tokens an
  action emits (a mint writes a fresh name, for example); `live` is the strict stop and `cap` the
  gate of an environment transition, both read on counts.
* The flat net is `GStep` of `RestTransitions.lean` over the rows of the transitions
  (`rowsAll`: one row per deposit outcome). There is no second guarded relation: **a join that
  blocks nothing is an environment row**. `U` splits into `plain U`, which blocks, and `joins U`,
  whose rows stand beside those of `E` (`blindCap` lets them fire freely).
* `Confirmed` is a step of a counterexample that s12 leaves alone: it fires no join, and it fires
  a listed transition only where no unlisted transition, joins included, is enabled by its counts.

## Results

* `blind_covers_nu` (s11): on a net without a key drain the flat guarded net reaches the counts of
  every marking a name-aware guarded run reaches. `blind_safety_sound`: so a name-blind `Proven`
  of a property of the counts holds of every such marking.
* `blind_covers_executor` (s11 with actions in flight): the same over the in-flight model, for a
  host that waits for the unlisted transitions other than joins and for every action in flight.
* `confirmed_is_nu_run` (s12, s18): a run of `Confirmed` steps is a run of the name-aware guarded
  net, whatever contract the emissions keep. `confirmed_quiescent_nu`: a dead end of it is dead in
  the ν-net. `blind_step_cases`: every step of the flat guarded net is `Confirmed`, or fires a
  join, or fires a listed transition at counts that enable a join. The last two are the ones
  [NU-050] and s12 turn into `Unknown`.
* `guarded_sub_split`, `guarded_sub_unguarded`, `nuGuarded_sub` (s17): the guard only removes
  firings. `unguarded_proven_sound` is the consequence for any method, and
  `guarded_linear_bound`, `guarded_p_invariant` and `guarded_state_equation` spell it out for
  [VER-015], [VER-005] and [VER-016].
* `join_in_guard_false_proven` and `name_blind_violated_spurious` are one net from two markings
  with the same counts. In the first the join holds two names, and a flat guard that keeps the
  join loses a marking the ν-net reaches. In the second it holds one name, and a flat run that
  fires no join marks what the ν-net never marks. No guard on counts is right for both.

## The Rust

`rest_transitions.rs::blocking_rows` leaves the joins out when the route does not read names, so
`smt_encoder.rs::encode_at_rest` holds no conjunct for one. `smt_verifier.rs::rest_fired_past_join`
finds the step of a replayed run that is not `Confirmed` because of the counts of a join;
`name_blind_violated` then answers `Unknown` unless Route B decides.

## Not modelled

* Time and priorities, as in `InFlight.lean`.
* Names together with actions in flight. `NuGStep` fires atomically. `blind_covers_executor` has
  actions in flight and reads counts: that the start of a ν-join takes from every place what
  `startA` takes is `nuFire_row` for the whole firing, and has no separate proof for the start.
* A quiescence `Proven`. A marking that is dead by names can be alive by counts, so the flat net
  covers the marking and not its rest; [NU-050] answers `Unknown` there with or without the guard.
* Drained forwards (`FixedFwd`), which every flat route refuses.
-/

namespace Libpetri.Novel.RestTransitions.NameBlind

open Libpetri Libpetri.Spec Libpetri.Reference Libpetri.Reference.Link Libpetri.Reference.NuLink
open Libpetri.Novel.Seam Libpetri.Novel.ForwardDeposit Libpetri.Novel.InFlight
open Libpetri.Novel.RestTransitions

/-- A ν transition at flat place ids. -/
abbrev NuT := Libpetri.Spec.NuTrans PlaceId (KeyFn Colour ℕ)

/-- A queue marking of named tokens. -/
abbrev NuM := QMarking PlaceId (Stamped Colour)

/-- A flat row of `InFlight.lean` (`Libpetri.Row` is the state equation's). -/
abbrev FlatRow := InFlight.Row

/-! ## The flat rows of a ν transition -/

/-- The flat rows of a transition: one per deposit outcome, its match forgotten. A transition
without an output spec has the one empty outcome. -/
def rowsOf (t : NuT) : List FlatRow :=
  match t.base.out with
  | none => [(toTransition t.base.core, [])]
  | some o => (fixedRows (toTransition t.base.core) (toOutSpec o)).map
      fun d => (toTransition t.base.core, d)

/-- The flat rows of a list of transitions. -/
def rowsAll (X : List NuT) : List FlatRow := X.flatMap rowsOf

/-- Every forward of the transition draws from a `One` or `Exactly` input. The flat routes refuse
any other forward, which has no row. -/
def FixedFwd (t : NuT) : Prop :=
  ∀ o, t.base.out = some o → FixedForwards (toTransition t.base.core) (toOutSpec o)

/-- The transitions without a match: the ones that block a listed transition by their counts. -/
def plain (U : List NuT) : List NuT := U.filter fun t => t.mspec.isNone

/-- The ν-joins. -/
def joins (U : List NuT) : List NuT := U.filter fun t => t.mspec.isSome

theorem rowsOf_fst {t : NuT} {r : FlatRow} (h : r ∈ rowsOf t) : r.1 = toTransition t.base.core := by
  unfold rowsOf at h
  split at h
  · rw [List.mem_singleton.mp h]
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    rfl

theorem enabledA_toTransition (m : AMarking) (t : NTransition PlaceId) :
    enabledA m (toTransition t) = enabledNA m t := by
  have h := enabledC_toTransition (lift m) t
  rwa [enabledC_guardFree (guardNone_toTransition t), alpha_lift] at h

theorem fireNC_eq_fireAD {m : AMarking} {t : NTransition PlaceId} (hen : enabledNA m t = true)
    (d : List PlaceId) : fireNC m t (depProd d) = fireAD m (toTransition t) d := by
  have henC : enabledC (lift m) (toTransition t) = true := by
    rw [enabledC_toTransition, alpha_lift]; exact hen
  have h := (prop1_step_deposit (lift m) (toTransition t) d (guardFree_toTransition t) henC).2
  rwa [alphaFireC_toTransition, alpha_lift] at h

/-- Every outcome of a transition is one of its rows, up to order. -/
theorem outcome_row {t : NuT} (hF : FixedFwd t) {m : AMarking} {ch : Choice} {d : List PlaceId}
    (h : Reference.deposit (nconsumed m t.base.core) t.base.out ch = some d) :
    ∃ r ∈ rowsOf t, r.2.Perm d := by
  unfold rowsOf
  cases ho : t.base.out with
  | none =>
    rw [ho] at h
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    cases ch with
    | action i => cases i <;> simp_all [Reference.deposit]
    | timedOut j => simp [Reference.deposit] at h
  | some o =>
    rw [ho, ← deposit_toOutSpec] at h
    have hc : nconsumed m t.base.core = consumedAt (lift m) (toTransition t.base.core) := by
      funext p; rw [consumedAt_toTransition, alpha_lift]
    rw [hc] at h
    obtain ⟨r, hr, hp⟩ := deposit_mem_fixedRows (hF o ho) h
    exact ⟨(_, r), List.mem_map.mpr ⟨r, hr, rfl⟩, hp⟩

/-- Every row of a transition is one of its outcomes. -/
theorem row_outcome {t : NuT} (hF : FixedFwd t) (m : AMarking) {r : FlatRow} (h : r ∈ rowsOf t) :
    ∃ ch, Reference.deposit (nconsumed m t.base.core) t.base.out ch = some r.2 := by
  unfold rowsOf at h
  cases ho : t.base.out with
  | none =>
    rw [ho] at h
    rw [List.mem_singleton.mp h]
    exact ⟨.action 0, rfl⟩
  | some o =>
    rw [ho] at h
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
    obtain ⟨ch, hch⟩ := fixedRows_mem_deposit (m := lift m) (hF o ho) hd
    refine ⟨ch, ?_⟩
    rw [← deposit_toOutSpec]
    have hc : nconsumed m t.base.core = consumedAt (lift m) (toTransition t.base.core) := by
      funext p; rw [consumedAt_toTransition, alpha_lift]
    rw [hc]; exact hch

/-! ## One ν firing, counted -/

/-- No correlated input of the transition drains its place. -/
def NoKeyDrain (t : NuT) : Prop := ∀ p ∈ (msOf t).keyPlaces, drainsAt t.base.core p = false

/-- `keyDrains` ([NU-050]) empty is `NoKeyDrain` of every transition. -/
theorem noKeyDrain_of_keyDrains {X : List NuT} (h : keyDrains X = []) : ∀ t ∈ X, NoKeyDrain t := by
  intro t ht p hp
  unfold keyDrains at h
  have h0 := List.flatMap_eq_nil_iff.mp h t ht
  cases hm : t.mspec with
  | none => simp [msOf, hm, MatchSpec.keyPlaces] at hp
  | some ms =>
    have hmo : msOf t = ms := by simp [msOf, hm]
    rw [hmo] at hp
    rw [hm] at h0
    simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff] at h0
    have h1 := h0 p hp
    unfold drainsAt
    cases hs : nspecAt t.base.core p with
    | none => rfl
    | some s => rw [hs] at h1; simpa using h1

/-- **A ν firing is a firing of a flat row.** Without a key drain the firing takes from each place
as many tokens as the flat row does, whichever name it joins on. -/
theorem nuFire_row {t : NuT} (hK : NoKeyDrain t) (hF : FixedFwd t) {M M' : NuM} {c : Option ℕ}
    {δ : QDelivered PlaceId (Stamped Colour)} {e : List (PlaceId × Stamped Colour)}
    (h : RefNuFire t M c δ e M') :
    ∃ r ∈ rowsOf t, enabledA (qCount M) r.1 = true ∧ qCount M' = fireAD (qCount M) r.1 r.2 := by
  have key : enabledNA (qCount M) t.base.core = true ∧
      (∃ ch, Reference.deposit (nconsumed (qCount M) t.base.core) t.base.out ch
        = some (e.map Prod.fst)) ∧
      qCount M' = fireNC (qCount M) t.base.core (depProd (e.map Prod.fst)) := by
    cases hm : t.mspec with
    | none =>
      obtain ⟨-, hq⟩ := (refNuFire_restrictsTo t hm M c δ e M').1 h
      exact hq.fires
    | some ms =>
      obtain ⟨n, rfl, hs, hen, hdep, -, -, rfl⟩ := (refNuFire_matched hm M c δ e M').1 h
      have hmo : msOf t = ms := by simp [msOf, hm]
      have hel : Elig t M n := fun k hk =>
        ((elig_of_eligible (refSelect_eq_some_iff.1 hs).1).2 k (hmo ▸ hk)).2
      refine ⟨hen, ?_, ?_⟩
      · rw [← hmo, corrTake_eq hK, ← qCount_eq_alpha] at hdep
        exact hdep
      · funext p
        have hl := length_nuPost (t := t) (M := M) (n := n) ms p
        rw [← hmo, nuInputs_length hK hen hel p, ← qCount_eq_alpha, hmo] at hl
        simp only [qCount, qAppend_apply, List.length_append, qEmittedTo_length, fireNC, depProd,
          nuConsume]
        by_cases hr : p ∈ t.base.core.resets
        · simp [hr]
        · simp only [hr, if_false, hl]
  obtain ⟨hen, ⟨ch, hch⟩, heff⟩ := key
  obtain ⟨r, hr, hp⟩ := outcome_row hF hch
  refine ⟨r, hr, by rw [rowsOf_fst hr, enabledA_toTransition]; exact hen, ?_⟩
  rw [heff, fireNC_eq_fireAD hen, rowsOf_fst hr]
  funext p
  simp [fireAD, hp.count_eq]

/-- A contract on what a firing emits: `K t M e` allows the action of `t`, fired from `M`, to
emit `e`. -/
abbrev Emits := NuT → NuM → List (PlaceId × Stamped Colour) → Prop

/-- `t` fires from `M` to `M'`, its action keeping `K`. -/
def NuFires (K : Emits) (t : NuT) (M M' : NuM) : Prop :=
  ∃ c δ e, K t M e ∧ RefNuFire t M c δ e M'

/-- **The contract leaves every outcome open**: whichever branch or timeout outcome a transition
of `X` takes, some emission on its places keeps `K`. The mint contract is one (`offers_mint`). An
action that never writes one of its declared branches breaks it. -/
def Offers (K : Emits) (X : List NuT) : Prop :=
  ∀ t ∈ X, ∀ (M : NuM) ch d,
    Reference.deposit (nconsumed (qCount M) t.base.core) t.base.out ch = some d →
      ∃ e, K t M e ∧ e.map Prod.fst = d

/-- With no contract every outcome is open. -/
theorem offers_any (X : List NuT) : Offers (fun _ _ _ => True) X :=
  fun _ _ _ _ d _ => ⟨d.map fun p => (p, ⟨0, 0⟩), trivial, by simp [Function.comp_def]⟩

/-- The mint contract ([NU-010]) leaves every outcome open: some name is on no coloured place. -/
theorem offers_mint (co : List PlaceId) (nameOf : Colour → ℕ) (hsurj : ∀ n, ∃ v, nameOf v = n)
    (X : List NuT) :
    Offers (fun t M e => NuContract co nameOf .mint t M (qDelivered M t.base) e) X := by
  intro t _ M ch d _
  obtain ⟨f, hf⟩ := Infinite.exists_notMem_finset
    (co.flatMap fun p => (M p).map fun x => nameOf x.val).toFinset
  obtain ⟨v, hv⟩ := hsurj f
  refine ⟨d.map fun p => (p, ⟨v, 0⟩), ⟨f, fun p hp x hx he => hf ?_, fun x hx _ => ?_⟩,
    by simp [Function.comp_def]⟩
  · rw [List.mem_toFinset]
    exact List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨x, hx, he⟩⟩
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
    exact hv

/-- **A flat row of a transition without a match is a ν firing**, with an emission that keeps the
contract. -/
theorem row_nuFires {K : Emits} {X : List NuT} (hO : Offers K X) {t : NuT} (ht : t ∈ X)
    (hm : t.mspec = none) (hF : FixedFwd t) {M : NuM} {r : FlatRow} (hr : r ∈ rowsOf t)
    (hen : enabledA (qCount M) r.1 = true) :
    ∃ M', NuFires K t M M' ∧ qCount M' = fireAD (qCount M) r.1 r.2 := by
  rw [rowsOf_fst hr, enabledA_toTransition] at hen
  obtain ⟨ch, hch⟩ := row_outcome hF (qCount M) hr
  obtain ⟨e, he, hed⟩ := hO t ht M ch r.2 hch
  refine ⟨qFire M t.base e, ⟨none, qDelivered M t.base, e, he,
    (refNuFire_restrictsTo t hm _ _ _ _ _).2 ⟨rfl, hen, ⟨ch, by rw [hed]; exact hch⟩, rfl, rfl⟩⟩, ?_⟩
  rw [qCount_qFire, hed, fireNC_eq_fireAD hen, rowsOf_fst hr]

/-! ## The name-aware guarded net -/

/-- **Name-aware rest**: no transition of `U` is ν-enabled ([NU-020]). -/
def NuRest (U : List NuT) (M : NuM) : Prop := ∀ t ∈ U, ¬ NuEnabled t M

/-- **The name-aware guarded net.** Unlisted (`U`) and environment (`E`) transitions fire as the
reference says; a listed transition (`L`) fires so only at name-aware rest. An environment
transition blocks nothing. -/
inductive NuGStep (U L E : List NuT) (K : Emits) (live : AMarking → Prop)
    (cap : AMarking → String → Prop) (M M' : NuM) : Prop
  | net (t : NuT) (ht : t ∈ U) (hl : live (qCount M)) (hf : NuFires K t M M')
  | env (t : NuT) (ht : t ∈ E) (hl : live (qCount M)) (hc : cap (qCount M) t.base.core.name)
      (hf : NuFires K t M M')
  | listed (t : NuT) (ht : t ∈ L) (hl : live (qCount M)) (hrest : NuRest U M)
      (hf : NuFires K t M M')

/-- Reachability of the name-aware guarded net. -/
def NuGReach (U L E : List NuT) (K : Emits) (live : AMarking → Prop)
    (cap : AMarking → String → Prop) : NuM → NuM → Prop :=
  Relation.ReflTransGen (NuGStep U L E K live cap)

/-- The gate of the name-blind net: a join row fires freely, an environment row under `cap`. -/
def blindCap (J : List FlatRow) (cap : AMarking → FlatRow → Prop) : AMarking → FlatRow → Prop :=
  fun a r => r ∈ J ∨ cap a r

/-- A gate by transition name, read on rows. -/
def rowCap (cap : AMarking → String → Prop) : AMarking → FlatRow → Prop := fun a r => cap a r.1.name

/-- At name-aware rest no transition without a match is enabled by its counts. -/
theorem atRest_of_nuRest {U : List NuT} {M : NuM} (h : NuRest U M) :
    AtRest (rowsAll (plain U)) ⟨qCount M, []⟩ := by
  refine ⟨rfl, fun r hr => ?_⟩
  obtain ⟨t, ht, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨htU, hn⟩ := List.mem_filter.mp ht
  by_contra hne
  have hen : enabledA (qCount M) r.1 = true := by simpa using hne
  rw [rowsOf_fst hr, enabledA_toTransition] at hen
  exact h t htU ⟨hen, fun ms hms => by rw [hms] at hn; cases hn⟩

/-- Where no row of `U`, joins included, is enabled by its counts, the ν-net is at rest. -/
theorem nuRest_of_atRest {U : List NuT} (hF : ∀ t ∈ U, FixedFwd t) {M : NuM} {pend : List String}
    (h : AtRest (rowsAll U) ⟨qCount M, pend⟩) : NuRest U M := by
  intro t ht hen
  obtain ⟨ch, d, hd⟩ := exists_deposit (nconsumed (qCount M) t.base.core) t.base.out
  obtain ⟨r, hr, -⟩ := outcome_row (hF t ht) hd
  have h0 := h.2 r (List.mem_flatMap.mpr ⟨t, ht, hr⟩)
  rw [rowsOf_fst hr, enabledA_toTransition] at h0
  exact Bool.false_ne_true (h0.symm.trans hen.1)

/-! ## (a) The name-blind net covers the name-aware one -/

/-- **With the joins out of the guard, the flat guarded net covers every name-aware guarded
run.** At a listed firing no unlisted transition is ν-enabled; one without a match is then not
enabled by its counts either, and the joins do not count.

Hypotheses a real net can violate: no key drain among the unlisted transitions
(`nu050_keyDrain_not_overapprox` is the counterexample, with no transition listed at all); a
listed or environment transition carries no match (s8 refuses a listed ν-join); every forward
draws from a fixed input. -/
@[evidence cites "VER-026" "with the nu-joins out of the guard the flat guarded net reaches the counts of every marking a run of the reference nu firing reaches whose listed firings are at name-aware rest, on a net without a key drain and without a drained forward; atomic firings, untimed, no priorities"]
theorem blind_covers_nu {U L E : List NuT} {K : Emits} {live : AMarking → Prop}
    {cap : AMarking → String → Prop} (hkd : keyDrains U = [])
    (hm : ∀ t ∈ L ++ E, t.mspec = none) (hF : ∀ t ∈ U ++ L ++ E, FixedFwd t) {M0 M : NuM}
    (h : NuGReach U L E K live cap M0 M) :
    GReach (rowsAll (plain U)) (rowsAll L) (rowsAll (joins U) ++ rowsAll E) (fun _ => false) live
      (blindCap (rowsAll (joins U)) (rowCap cap)) (qCount M0) ⟨qCount M, []⟩ := by
  have hdrain : ∀ t : NuT, t.mspec = none → NoKeyDrain t := fun t ht p hp => by
    simp [msOf, ht, MatchSpec.keyPlaces] at hp
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail M1 M2 _ hstep ih =>
    refine Relation.ReflTransGen.tail ih ?_
    cases hstep with
    | net t ht hl hf =>
      obtain ⟨_, _, _, -, hf⟩ := hf
      obtain ⟨r, hr, hen, heff⟩ := nuFire_row (noKeyDrain_of_keyDrains hkd t ht)
        (hF t (by simp [ht])) hf
      rw [heff]
      cases hms : t.mspec with
      | none =>
        exact GStep.net _ _ (SStep.atomic ⟨qCount M1, []⟩ r
          (List.mem_flatMap.mpr ⟨t, List.mem_filter.mpr ⟨ht, by simp [hms]⟩, hr⟩) rfl hl hen)
      | some ms =>
        have hJ : r ∈ rowsAll (joins U) :=
          List.mem_flatMap.mpr ⟨t, List.mem_filter.mpr ⟨ht, by simp [hms]⟩, hr⟩
        exact GStep.env ⟨qCount M1, []⟩ r (List.mem_append_left _ hJ) hl (Or.inl hJ) hen
    | env t ht hl hc hf =>
      obtain ⟨_, _, _, -, hf⟩ := hf
      obtain ⟨r, hr, hen, heff⟩ := nuFire_row (hdrain t (hm t (by simp [ht])))
        (hF t (by simp [ht])) hf
      rw [heff]
      exact GStep.env ⟨qCount M1, []⟩ r
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, hr⟩)) hl
        (Or.inr (by unfold rowCap; rw [rowsOf_fst hr]; exact hc)) hen
    | listed t ht hl hrest hf =>
      obtain ⟨_, _, _, -, hf⟩ := hf
      obtain ⟨r, hr, hen, heff⟩ := nuFire_row (hdrain t (hm t (by simp [ht])))
        (hF t (by simp [ht])) hf
      rw [heff]
      exact GStep.listed ⟨qCount M1, []⟩ r (List.mem_flatMap.mpr ⟨t, ht, hr⟩) hl
        (atRest_of_nuRest hrest) hen

/-- **A name-blind `Proven` under the guard is sound**: a property of the counts that no state of
the flat guarded net violates holds at every marking of the name-aware guarded net. The hypotheses
are those of `blind_covers_nu`. `bad` reads one marking; a quiescence property is not one, since
it also asks which transitions are enabled. -/
@[evidence cites "VER-026" "a name-blind Proven of a property of the token counts, read from the flat guarded net without nu-joins in the guard, holds at every marking a name-aware guarded run reaches; no key drain, no drained forward; not a quiescence property"]
theorem blind_safety_sound {U L E : List NuT} {K : Emits} {live : AMarking → Prop}
    {cap : AMarking → String → Prop} (hkd : keyDrains U = [])
    (hm : ∀ t ∈ L ++ E, t.mspec = none) (hF : ∀ t ∈ U ++ L ++ E, FixedFwd t) {M0 : NuM}
    {bad : AMarking → Prop}
    (hproven : ∀ x, GReach (rowsAll (plain U)) (rowsAll L) (rowsAll (joins U) ++ rowsAll E)
      (fun _ => false) live (blindCap (rowsAll (joins U)) (rowCap cap)) (qCount M0) x → ¬ bad x.a)
    {M : NuM} (h : NuGReach U L E K live cap M0 M) : ¬ bad (qCount M) :=
  hproven _ (blind_covers_nu hkd hm hF h)

/-- **The same with actions in flight.** `B` are the rows of the unlisted transitions without a
match, `J` those of the ν-joins, `E` the environment rows. The host injects where no action is in
flight and no row of `B` is enabled; a row of `J` may be enabled by its counts, since the host
knows that its tokens share no name. The executor side fires a join on its counts, which only adds
runs. The joins are not split, which `hJ` states: the verifier refuses to split one and answers
`Unknown` when [VER-004] asks for it. -/
@[evidence cites "VER-026" "with actions in flight: a host that waits for every unlisted transition but the nu-joins, and for every action in flight, reaches only states the guarded split net without nu-joins in the guard covers; read on counts, nu-joins not split, untimed, no priorities"]
theorem blind_covers_executor {B J L E : List FlatRow} {sp : String → Bool} {live : AMarking → Prop}
    {cap : AMarking → FlatRow → Prop} {opn : XState → Prop} {a0 : AMarking}
    (hF : Fits (B ++ J) E sp live cap) (hJ : ∀ r ∈ J, sp r.1.name = false)
    (hopn : ∀ s, opn s → AtRest B s) {s : XState}
    (h : HReach (B ++ J) L E live cap opn a0 s) :
    ∀ ds, Completes (B ++ J) (s.pend.filter fun t => !sp t) ds →
      GReach B L (J ++ E) sp live (blindCap J cap) a0 ⟨addAll s.a ds, s.pend.filter sp⟩ := by
  have hnil : ∀ {ds : List FlatRow}, Completes (B ++ J) (([] : List String).filter fun t => !sp t) ds →
      ds = [] := fun hds => by
    have h0 : (List.map (fun r : FlatRow => r.1.name) _) = [] := List.perm_nil.mp (by simpa using hds.1)
    exact List.map_eq_nil_iff.mp h0
  let T : XState → Prop := fun x =>
    GReach B L (J ++ E) sp live (blindCap J cap) a0 x ∧ ∀ t ∈ x.pend, sp t = true
  have hT : ∀ x y, T x → SStep (B ++ J) sp live x y → T y := by
    rintro x y ⟨hx, hp⟩ hxy
    cases hxy with
    | atomic r hr hsp hl hen =>
      refine ⟨Relation.ReflTransGen.tail hx ?_, hp⟩
      rcases List.mem_append.mp hr with hr | hr
      · exact GStep.net _ _ (SStep.atomic x r hr hsp hl hen)
      · exact GStep.env x r (List.mem_append_left _ hr) hl (Or.inl hr) hen
    | start r hr hsp hl hen =>
      rcases List.mem_append.mp hr with hr | hr
      · refine ⟨Relation.ReflTransGen.tail hx (GStep.net _ _ (SStep.start x r hr hsp hl hen)), ?_⟩
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hsp
        · exact hp t ht
      · rw [hJ r hr] at hsp; cases hsp
    | complete r hr hl hin =>
      rcases List.mem_append.mp hr with hr | hr
      · exact ⟨Relation.ReflTransGen.tail hx (GStep.net _ _ (SStep.complete x r hr hl hin)),
          fun t ht => hp t (List.mem_of_mem_erase ht)⟩
      · have := hp _ hin
        rw [hJ r hr] at this; cases this
  suffices H : ∀ ds, Completes (B ++ J) (s.pend.filter fun t => !sp t) ds →
      T ⟨addAll s.a ds, s.pend.filter sp⟩ from fun ds hds => (H ds hds).1
  induction h with
  | refl =>
    intro ds hds
    rw [hnil hds, addAll_nil]
    exact ⟨Relation.ReflTransGen.refl, by simp⟩
  | @tail s1 s2 _ hstep ih =>
    cases hstep with
    | net _ h => exact split_step_covers hF.names hF.crit hF.live hT h ih
    | env e he hl hc hen =>
      intro ds hds
      have hns := completes_nonsplit hds
      obtain ⟨hen', hfire⟩ := env_addAll (hF.envMono e he) ds hen
      have hstep' := GStep.env (U := B) (L := L) (sp := sp) (cap := blindCap J cap)
        ⟨addAll s1.a ds, s1.pend.filter sp⟩ e (List.mem_append_right J he)
        (live_addAll hF.live hns hl) (Or.inr (cap_addAll (hF.envCap e he) hns hc)) hen'
      simp only [hfire] at hstep'
      obtain ⟨hprev, hp⟩ := ih ds hds
      exact ⟨Relation.ReflTransGen.tail hprev hstep', hp⟩
    | host r hr hl ho hen =>
      intro ds hds
      obtain ⟨hp, hdis⟩ := hopn s1 ho
      simp only [hp] at hds ih ⊢
      have hprev := ih [] ⟨by simp, fun _ h => absurd h List.not_mem_nil⟩
      rw [hnil hds, addAll_nil]
      rw [addAll_nil] at hprev
      exact ⟨Relation.ReflTransGen.tail hprev.1
        (GStep.listed (E := J ++ E) (sp := sp) (cap := blindCap J cap) ⟨s1.a, []⟩ r hr hl
          ⟨rfl, hdis⟩ hen), by simp⟩

/-- `blind_covers_executor` for a `Proven`: an upward-closed property of the counts (a place
bound, an unreachable marked set, a mutual exclusion) proven under the guard without the joins
holds at every state of the executor with its host, an action in flight or not. -/
@[evidence cites "VER-026" "a Proven of an upward-closed property under the guard without nu-joins holds at every state, actions in flight included, of the executor with a host that waits for every unlisted transition but the nu-joins; read on counts, nu-joins not split"]
theorem blind_executor_safety_sound {B J L E : List FlatRow} {sp : String → Bool}
    {live : AMarking → Prop} {cap : AMarking → FlatRow → Prop} {opn : XState → Prop}
    {a0 : AMarking} (hF : Fits (B ++ J) E sp live cap) (hJ : ∀ r ∈ J, sp r.1.name = false)
    (hopn : ∀ s, opn s → AtRest B s) {bad : AMarking → Prop} (hup : UpClosed bad)
    (hproven : ∀ x, GReach B L (J ++ E) sp live (blindCap J cap) a0 x → ¬ bad x.a) {s : XState}
    (h : HReach (B ++ J) L E live cap opn a0 s) : ¬ bad s.a := by
  intro hb
  obtain ⟨ds, hds⟩ := completes_exists (rows := B ++ J) (L := s.pend.filter fun t => !sp t)
    (fun t ht => host_pend_has_row h t (List.mem_filter.mp ht).1)
  exact hproven _ (blind_covers_executor hF hJ hopn h ds hds) (hup _ _ (le_addAll s.a ds) hb)

/-! ## (b) The counterexamples s12 leaves -/

/-- **A confirmed step** of a name-blind counterexample over the rows `B` (no match), `J` (joins),
`L` (listed) and `E` (environment): it fires a row of `B` or `E`, or it starts where no row of `B`
or `J` is enabled by its counts, and fires a row of `B`, `L` or `E` there. It never fires a join,
and it fires a listed row only where the counts enable no join. -/
def Confirmed (B J L E : List FlatRow) (live : AMarking → Prop) (cap : AMarking → FlatRow → Prop)
    (s s' : XState) : Prop :=
  GStep B [] E (fun _ => false) live cap s s' ∨
    (AtRest (B ++ J) s ∧ GStep B L E (fun _ => false) live cap s s')

/-- **What s12 and [NU-050] have to refuse, exactly.** A step of the flat guarded net is
confirmed, or fires a join, or fires a listed row at counts that enable a join. -/
@[evidence cites "VER-026" "the s12 check is exhaustive: a step of the name-blind guarded net from a state with nothing in flight fires no nu-join and no listed transition at counts that enable one, or it is one of the two the verifier answers Unknown for"]
theorem blind_step_cases {B J L E : List FlatRow} {live : AMarking → Prop}
    {cap : AMarking → FlatRow → Prop} {s s' : XState} (hp : s.pend = [])
    (h : GStep B L (J ++ E) (fun _ => false) live (blindCap J cap) s s') :
    Confirmed B J L E live cap s s' ∨
      (∃ r ∈ J, enabledA s.a r.1 = true ∧ s' = ⟨fireAD s.a r.1 r.2, s.pend⟩) ∨
      (∃ r ∈ L, ∃ j ∈ J, enabledA s.a j.1 = true ∧ enabledA s.a r.1 = true ∧
        s' = ⟨fireAD s.a r.1 r.2, s.pend⟩) := by
  cases h with
  | net _ h => exact Or.inl (Or.inl (GStep.net _ _ h))
  | env r hr hl hc hen =>
    by_cases hJ : r ∈ J
    · exact Or.inr (Or.inl ⟨r, hJ, hen, rfl⟩)
    · exact Or.inl (Or.inl (GStep.env s r ((List.mem_append.mp hr).resolve_left hJ) hl
        (hc.resolve_left hJ) hen))
  | listed r hr hl hrest hen =>
    by_cases hj : ∃ j ∈ J, enabledA s.a j.1 = true
    · obtain ⟨j, hj, hjen⟩ := hj
      exact Or.inr (Or.inr ⟨r, hr, j, hj, hjen, hen, rfl⟩)
    · refine Or.inl (Or.inr ⟨⟨hp, fun u hu => ?_⟩, GStep.listed s r hr hl hrest hen⟩)
      rcases List.mem_append.mp hu with hu | hu
      · exact hrest.2 u hu
      · by_contra hne
        exact hj ⟨u, hu, by simpa using hne⟩

/-- A confirmed step is a step of the flat guarded net. -/
theorem confirmed_sub {B J L E : List FlatRow} {live : AMarking → Prop}
    {cap : AMarking → FlatRow → Prop}
    {s s' : XState} (h : Confirmed B J L E live cap s s') :
    GStep B L (J ++ E) (fun _ => false) live (blindCap J cap) s s' := by
  have hE : ∀ {L' : List FlatRow}, (∀ r ∈ L', r ∈ L) → GStep B L' E (fun _ => false) live cap s s' →
      GStep B L (J ++ E) (fun _ => false) live (blindCap J cap) s s' := by
    intro L' hL h
    cases h with
    | net _ h => exact GStep.net _ _ h
    | env r hr hl hc hen => exact GStep.env s r (List.mem_append_right _ hr) hl (Or.inr hc) hen
    | listed r hr hl hrest hen => exact GStep.listed s r (hL r hr) hl hrest hen
  rcases h with h | ⟨-, h⟩
  · exact hE (fun r hr => absurd hr List.not_mem_nil) h
  · exact hE (fun r hr => hr) h

/-- **A confirmed counterexample is a run of the ν-net under the name-aware guard.** No join
fires, so names decide nothing about what the steps take or leave; and where no join is enabled by
its counts, none is enabled by a name, so each listed firing is at name-aware rest. The run exists
for every contract `K` on the emissions that leaves each outcome open (`Offers`), so also for a
net whose mints write fresh names.

Hypotheses a real net can violate: a listed or environment transition with a match (s8 refuses the
first); a drained forward; an action that never takes one of its declared outcomes, on which every
`Violated` of the verifier can be spurious, listed transitions or not. A key drain does no harm
here. -/
@[evidence cites "VER-026" "a name-blind counterexample that fires no nu-join and fires each listed transition only where the counts enable no nu-join is, step for step on counts, a run of the reference nu firing whose listed firings are at name-aware rest; every declared outcome must be one the action can take, no drained forward; atomic firings, untimed"]
theorem confirmed_is_nu_run {U L E : List NuT} {K : Emits} {live : AMarking → Prop}
    {cap : AMarking → String → Prop} (hO : Offers K (plain U ++ L ++ E))
    (hm : ∀ t ∈ L ++ E, t.mspec = none) (hF : ∀ t ∈ U ++ L ++ E, FixedFwd t) {M0 : NuM}
    {x : XState}
    (h : Relation.ReflTransGen (Confirmed (rowsAll (plain U)) (rowsAll (joins U)) (rowsAll L)
      (rowsAll E) live (rowCap cap)) ⟨qCount M0, []⟩ x) :
    ∃ M, NuGReach U L E K live cap M0 M ∧ x = ⟨qCount M, []⟩ := by
  -- one step of either half of `Confirmed`, the listed case left to a premise
  have step : ∀ {L' : List FlatRow} {M : NuM} {y : XState},
      (∀ r ∈ L', r ∈ rowsAll L ∧ NuRest U M) →
      GStep (rowsAll (plain U)) L' (rowsAll E) (fun _ => false) live (rowCap cap)
        ⟨qCount M, []⟩ y →
      ∃ M', NuGStep U L E K live cap M M' ∧ y = ⟨qCount M', []⟩ := by
    intro L' M y hL hstep
    cases hstep with
    | net _ h =>
      cases h with
      | start r _ hsp _ _ => cases hsp
      | complete r _ _ hin => exact absurd hin List.not_mem_nil
      | atomic r hr _ hl hen =>
        obtain ⟨t, ht, hr⟩ := List.mem_flatMap.mp hr
        obtain ⟨htU, hn⟩ := List.mem_filter.mp ht
        obtain ⟨M', hf, heff⟩ := row_nuFires hO (t := t) (by simp [ht])
          (Option.isNone_iff_eq_none.mp hn) (hF t (by simp [htU])) hr hen
        exact ⟨M', .net t htU hl hf, by rw [heff]⟩
    | env r hr hl hc hen =>
      obtain ⟨t, ht, hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨M', hf, heff⟩ := row_nuFires hO (t := t) (by simp [ht]) (hm t (by simp [ht]))
        (hF t (by simp [ht])) hr hen
      refine ⟨M', .env t ht hl ?_ hf, by rw [heff]⟩
      unfold rowCap at hc
      rwa [rowsOf_fst hr] at hc
    | listed r hr hl _ hen =>
      obtain ⟨hr, hrest⟩ := hL r hr
      obtain ⟨t, ht, hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨M', hf, heff⟩ := row_nuFires hO (t := t) (by simp [ht]) (hm t (by simp [ht]))
        (hF t (by simp [ht])) hr hen
      exact ⟨M', .listed t ht hl hrest hf, by rw [heff]⟩
  induction h with
  | refl => exact ⟨M0, Relation.ReflTransGen.refl, rfl⟩
  | @tail y z _ hstep ih =>
    obtain ⟨M, hM, rfl⟩ := ih
    have : ∃ M', NuGStep U L E K live cap M M' ∧ z = ⟨qCount M', []⟩ := by
      rcases hstep with hstep | ⟨hrest, hstep⟩
      · exact step (fun r hr => absurd hr List.not_mem_nil) hstep
      · refine step (fun r hr => ⟨hr, ?_⟩) hstep
        refine nuRest_of_atRest (fun t ht => hF t (by simp [ht])) ⟨hrest.1, fun r hr => ?_⟩
        obtain ⟨t, ht, hr⟩ := List.mem_flatMap.mp hr
        refine hrest.2 r (List.mem_append.mpr ?_)
        cases hms : t.mspec with
        | none =>
          exact Or.inl (List.mem_flatMap.mpr ⟨t, List.mem_filter.mpr ⟨ht, by simp [hms]⟩, hr⟩)
        | some ms =>
          exact Or.inr (List.mem_flatMap.mpr ⟨t, List.mem_filter.mpr ⟨ht, by simp [hms]⟩, hr⟩)
    obtain ⟨M', hs, rfl⟩ := this
    exact ⟨M', Relation.ReflTransGen.tail hM hs, rfl⟩

/-- **The same for a quiescence property**: when the confirmed run ends where no transition,
listed ones and joins included, is enabled by its counts, the marking of the ν run enables none
by its names either. The hypotheses are those of `confirmed_is_nu_run`. -/
@[evidence cites "VER-026" "a confirmed name-blind counterexample that ends at a marking whose counts enable no transition, listed ones included, is a name-aware guarded run to a marking where no transition is enabled by name; hypotheses of confirmed_is_nu_run"]
theorem confirmed_quiescent_nu {U L E : List NuT} {K : Emits} {live : AMarking → Prop}
    {cap : AMarking → String → Prop} (hO : Offers K (plain U ++ L ++ E))
    (hm : ∀ t ∈ L ++ E, t.mspec = none) (hF : ∀ t ∈ U ++ L ++ E, FixedFwd t) {M0 : NuM}
    {x : XState}
    (h : Relation.ReflTransGen (Confirmed (rowsAll (plain U)) (rowsAll (joins U)) (rowsAll L)
      (rowsAll E) live (rowCap cap)) ⟨qCount M0, []⟩ x)
    (hdead : AtRest (rowsAll (U ++ L)) x) :
    ∃ M, NuGReach U L E K live cap M0 M ∧ x.a = qCount M ∧ NuRest (U ++ L) M := by
  obtain ⟨M, hM, rfl⟩ := confirmed_is_nu_run hO hm hF h
  exact ⟨M, hM, rfl, nuRest_of_atRest (fun t ht => hF t (List.mem_append_left _ ht)) hdead⟩

/-! ## (c) The guard only removes firings -/

/-- **Every state of the guarded split net is a state of the split net without the guard**, where
the listed and the environment transitions are ordinary ones. `hsp` holds because the verifier
never splits a listed transition (s4) and an injection has no action. -/
@[evidence cites "VER-026" "the guard only removes firings: every state the guarded split net reaches is reached by the split net in which listed and environment transitions fire freely, when neither is split; untimed"]
theorem guarded_sub_split {U L E : List FlatRow} {sp : String → Bool} {live : AMarking → Prop}
    {cap : AMarking → FlatRow → Prop} {a0 : AMarking} (hsp : ∀ r ∈ L ++ E, sp r.1.name = false)
    {x : XState} (h : GReach U L E sp live cap a0 x) : SReach (U ++ L ++ E) sp live a0 x := by
  refine Relation.ReflTransGen.lift id (fun s s' hs => ?_) _ _ h
  have hU : ∀ r ∈ U, r ∈ U ++ L ++ E := fun r hr => by simp [hr]
  cases hs with
  | net _ h =>
    cases h with
    | atomic r hr h1 hl hen => exact .atomic s r (hU r hr) h1 hl hen
    | start r hr h1 hl hen => exact .start s r (hU r hr) h1 hl hen
    | complete r hr hl hin => exact .complete s r (hU r hr) hl hin
  | env r hr hl _ hen => exact .atomic s r (by simp [hr]) (hsp r (by simp [hr])) hl hen
  | listed r hr hl _ hen => exact .atomic s r (by simp [hr]) (hsp r (by simp [hr])) hl hen

/-- The injection of one token into `p` (`AlwaysAvailable`, [VER-006]) as a row. -/
def injRow (p : PlaceId) : FlatRow :=
  ({ name := "", inputs := [], inhibitors := [], reads := [], resets := [] }, [p])

/-- **Every marking of the guarded flat net is a marking of the flat net without the guard**, the
relation `ReachADInj` the flat routes over-approximate: `envs` are the places the mode injects
into, `E` the other environment rows. `U` are the rows of the verified net, so for a net [VER-004]
has split they are the rows of the split net, each completion step among them. -/
@[evidence cites "VER-026" "the guard only removes firings: every marking the guarded flat net reaches is in ReachADInj of the same rows without the guard, injections included; untimed"]
theorem guarded_sub_unguarded {U L E : List FlatRow} {envs : List PlaceId} {live : AMarking → Prop}
    {cap : AMarking → FlatRow → Prop} {a0 : AMarking} {x : XState}
    (h : GReach U L (E ++ envs.map injRow) (fun _ => false) live cap a0 x) :
    x.pend = [] ∧ ReachADInj (U ++ L ++ E) envs a0 x.a := by
  induction h with
  | refl => exact ⟨rfl, Relation.ReflTransGen.refl⟩
  | @tail s s' _ hs ih =>
    obtain ⟨hp, hr0⟩ := ih
    have fire : ∀ r ∈ U ++ L ++ E, enabledA s.a r.1 = true →
        ReachADInj (U ++ L ++ E) envs a0 (fireAD s.a r.1 r.2) := fun r hr hen =>
      Relation.ReflTransGen.tail hr0 (Or.inl ⟨r, hr, hen, rfl⟩)
    cases hs with
    | net _ h =>
      cases h with
      | atomic r hr _ _ hen => exact ⟨hp, fire r (by simp [hr]) hen⟩
      | start r _ h1 _ _ => cases h1
      | complete r _ _ hin => rw [hp] at hin; exact absurd hin List.not_mem_nil
    | listed r hr _ _ hen => exact ⟨hp, fire r (by simp [hr]) hen⟩
    | env r hr _ _ hen =>
      rcases List.mem_append.mp hr with hr | hr
      · exact ⟨hp, fire r (by simp [hr]) hen⟩
      · obtain ⟨p, hpe, rfl⟩ := List.mem_map.mp hr
        refine ⟨hp, Relation.ReflTransGen.tail hr0 (Or.inr ⟨p, hpe, ?_⟩)⟩
        funext q
        by_cases hq : q = p
        · subst hq
          simp [fireAD, injRow, consumeAllAt, specAt, pre]
        · simp [fireAD, injRow, consumeAllAt, specAt, pre, hq, Ne.symm hq]

/-- `guarded_sub_unguarded` on a closed net. -/
theorem guarded_sub_closed {U L E : List FlatRow} {live : AMarking → Prop}
    {cap : AMarking → FlatRow → Prop} {a0 : AMarking} {x : XState}
    (h : GReach U L E (fun _ => false) live cap a0 x) : ReachAD (U ++ L ++ E) a0 x.a := by
  refine Relation.ReflTransGen.lift id (fun a b hab => ?_) _ _
    (guarded_sub_unguarded (envs := []) (by simpa using h)).2
  exact hab.resolve_right fun ⟨p, hp, _⟩ => absurd hp List.not_mem_nil

/-- **A `Proven` that ignores the guard stands**, whatever method found it. `Over` is the set the
method over-approximates the markings with: that it contains every marking of the net without the
guard is the soundness of the method without the option. `bad` is any predicate of a marking. A
marking is dead by the same test in both nets, a listed transition counting as any other
(`guarded_quiescent_iff`), so `bad` may ask for a dead marking: the siphon and trap check
([VER-020]) and the state-equation phase of a quiescence property are covered. -/
@[evidence cites "VER-026" "a Proven read from any over-approximation of the reachable markings of the net without the guard holds of every marking the guarded net reaches: the reason the linear bound, the P-invariants, the siphon and trap check, the state equation and the firing bound may ignore the guard; the soundness of each method without the option is its own theorem"]
theorem unguarded_proven_sound {U L E : List FlatRow} {envs : List PlaceId} {live : AMarking → Prop}
    {cap : AMarking → FlatRow → Prop} {a0 : AMarking} {Over bad : AMarking → Prop}
    (hover : ∀ a, ReachADInj (U ++ L ++ E) envs a0 a → Over a) (hproven : ProvenFor Over bad)
    {x : XState} (h : GReach U L (E ++ envs.map injRow) (fun _ => false) live cap a0 x) :
    ¬ bad x.a :=
  hproven _ (hover _ (guarded_sub_unguarded h).2)

/-- **The linear bound under the guard** ([VER-015]): a weighting the shipped check accepts over
all rows, listed ones included, excludes the demand from every marking of the guarded net. -/
@[evidence cites "VER-026" "a weighting check_linear_bound_exact accepts over all rows, listed ones included and no guard read, excludes the demand from every marking the guarded net reaches, injections included"]
theorem guarded_linear_bound {U L E : List FlatRow} {envs : List PlaceId} {live : AMarking → Prop}
    {cap : AMarking → FlatRow → Prop} {a0 d : AMarking} {y : Weight} {n : Nat}
    (hc : LinearBound.ShippedCheckD (U ++ L ++ E) envs a0 d y n) {x : XState}
    (h : GReach U L (E ++ envs.map injRow) (fun _ => false) live cap a0 x) :
    ¬ LinearBound.Covers d x.a n :=
  LinearBound.linear_bound_sound_rows hc _ (guarded_sub_unguarded h).2

/-- **A P-invariant holds under the guard** ([VER-005]): a law every row keeps, listed rows
included, has its initial value at every marking of the guarded net. Closed net: under an injection
the law must weight no injected place, and then `unguarded_proven_sound` applies. -/
@[evidence cites "VER-026" "a P-invariant validated over all rows, listed ones included, keeps its initial value at every marking the guarded net reaches; closed net"]
theorem guarded_p_invariant {U L E : List FlatRow} {live : AMarking → Prop}
    {cap : AMarking → FlatRow → Prop} {a0 : AMarking} {y : Weight} {n : Nat}
    (hl : ∀ r ∈ U ++ L ++ E, ZeroOnNonlinear y r.1 n ∧ LinearBound.dotIncD y r n = 0) {x : XState}
    (h : GReach U L E (fun _ => false) live cap a0 x) : dot y x.a n = dot y a0 n :=
  Libpetri.Novel.RouteA.laws_conserved hl (guarded_sub_closed h)

/-- **The state equation holds under the guard** ([VER-016]): some firing counts of all rows,
listed ones included, solve the row of every place outside `envs` at every marking of the guarded
net. `envs` are the places the mode injects into. Such a place has no row in the equation: an
injection adds a token no firing count accounts for, so its row can have no solution. If the rows of
the other places have no solution at a bad marking, the guarded net does not reach it. `hnd`: a row
deposits at most one token into a place, which is how `StateEquation.lean` reads a row; a timeout
that forwards several tokens is outside it. -/
@[evidence cites "VER-026" "firing counts of all rows, listed ones included and no guard read, solve the state-equation row of every non-injected place at every marking the guarded net reaches, so infeasibility of those rows keeps a Proven; nothing is claimed for the row of an injected place; a firing deposits at most one token per place"]
theorem guarded_state_equation {U L E : List FlatRow} {envs : List PlaceId} {live : AMarking → Prop}
    {cap : AMarking → FlatRow → Prop} {a0 : AMarking} (hnd : ∀ r ∈ U ++ L ++ E, r.2.Nodup) {x : XState}
    (h : GReach U L (E ++ envs.map injRow) (fun _ => false) live cap a0 x) :
    ∃ n : Counters, ∀ p, p ∉ envs → Libpetri.Row (U ++ L ++ E) a0 x.a n p := by
  have key : ∀ a, ReachADInj (U ++ L ++ E) envs a0 a → ReachAInj (U ++ L ++ E) envs a0 a := by
    intro a ha
    induction ha with
    | refl => exact ReachAInj.init
    | tail _ hs ih =>
      rcases hs with ⟨r, hr, hen, rfl⟩ | ⟨p, hp, rfl⟩
      · rw [fireAD_eq_fireA (hnd r hr)]
        exact ReachAInj.step ih hr hen
      · exact ReachAInj.inject ih hp
  obtain ⟨n, hn⟩ := counters_exist (key _ (guarded_sub_unguarded h).2)
  exact ⟨n, rows_hold hn⟩

/-- **The guard only removes firings on the ν-net too**: a name-aware guarded run is a run of the
reference ν-net with every transition firing freely, so a `Proven` of a route that reads names and
ignores the guard stands as well. -/
@[evidence cites "VER-026" "every marking a name-aware guarded run reaches is reached by the reference nu net without the guard, so a Proven of a name-reading route that ignores the guard stands"]
theorem nuGuarded_sub {U L E : List NuT} {K : Emits} {live : AMarking → Prop}
    {cap : AMarking → String → Prop} {M0 M : NuM} (h : NuGReach U L E K live cap M0 M) :
    RefNuReach (U ++ L ++ E) M0 M := by
  refine Relation.ReflTransGen.lift id (fun M M' hs => ?_) _ _ h
  cases hs with
  | net t ht _ hf => obtain ⟨c, δ, e, -, hf⟩ := hf; exact ⟨t, by simp [ht], c, δ, e, hf⟩
  | env t ht _ _ hf => obtain ⟨c, δ, e, -, hf⟩ := hf; exact ⟨t, by simp [ht], c, δ, e, hf⟩
  | listed t ht _ _ hf => obtain ⟨c, δ, e, -, hf⟩ := hf; exact ⟨t, by simp [ht], c, δ, e, hf⟩

/-! ## Witnesses

Places: `A` 0, `B` 1, `ans` 2, `x` 3. `join: A, B →` keyed on both, `next: ans → x` listed. The
property is `MutualExclusion(A, x)`: `x` is never marked beside a token on `A`. -/

/-- `join`. -/
def wJoin : NuT :=
  { base := { core := { name := "join", inputs := [⟨0, .one⟩, ⟨1, .one⟩], inhibitors := [],
                        reads := [], resets := [] }, out := none },
    mspec := some { keys := [(0, some), (1, some)] } }

/-- `next`, the listed transition. -/
def wNext : NuT :=
  { base := { core := { name := "next", inputs := [⟨2, .one⟩], inhibitors := [], reads := [],
                        resets := [] }, out := some (.place 3) } }

/-- `A` holds name 1, `B` name 2: the join is enabled by its counts and by no name. -/
def wTwo : NuM := fun p =>
  if p = 0 then [⟨1, 0⟩] else if p = 1 then [⟨2, 1⟩] else if p = 2 then [⟨0, 2⟩] else []

/-- `A` and `B` hold name 1: the join is enabled. -/
def wOne : NuM := fun p =>
  if p = 0 then [⟨1, 0⟩] else if p = 1 then [⟨1, 1⟩] else if p = 2 then [⟨0, 2⟩] else []

/-- `A` and `x` marked together. -/
def wBad (a : AMarking) : Prop := 1 ≤ a 0 ∧ 1 ≤ a 3

/-- Any emission, no stop, no gate. -/
abbrev wAny : Emits := fun _ _ _ => True

/-- The two markings have the same counts, so no name-blind verifier can tell them apart. -/
theorem w_same_counts : qCount wTwo = qCount wOne := by
  funext p
  simp only [qCount, wTwo, wOne]
  split_ifs <;> rfl

theorem w_noKeyDrain : keyDrains [wJoin] = [] := by decide

theorem w_fixed : ∀ t ∈ [wJoin] ++ [wNext] ++ [], FixedFwd t := by
  intro t ht o ho
  simp only [List.append_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at ht
  rcases ht with rfl | rfl
  · cases ho
  · cases ho
    intro src hs
    simp [toOutSpec, ForwardDeposit.forwardSources] at hs

theorem rows_wJoin : rowsAll [wJoin] = [(toTransition wJoin.base.core, [])] := rfl

theorem rows_wNext : rowsAll [wNext] = [(toTransition wNext.base.core, [3])] := rfl

/-- **A join in the flat guard gives a false `Proven`** (why s11 takes it out). `A` and `B` hold
two names. The ν-net is at rest, the host fires `next`, and `A` and `x` are marked together. The
flat guard that reads every unlisted transition, the join included, holds `next` back until the
join has emptied `A`, and never marks both. The net has no key drain. -/
@[evidence cites "VER-026" "necessity of s11: on a join over two different names a flat guard that keeps the nu-join never marks A and x together, while the nu net fires the listed transition at name-aware rest and does, so the name-blind Proven would be false"]
theorem join_in_guard_false_proven :
    (∃ M, NuGReach [wJoin] [wNext] [] wAny (fun _ => True) (fun _ _ => True) wTwo M ∧
        wBad (qCount M)) ∧
      keyDrains [wJoin] = [] ∧
      ∀ x, GReach (rowsAll [wJoin]) (rowsAll [wNext]) [] (fun _ => false) (fun _ => True)
        (fun _ _ => True) (qCount wTwo) x → ¬ wBad x.a := by
  refine ⟨⟨qFire wTwo wNext.base [(3, ⟨0, 3⟩)], Relation.ReflTransGen.single ?_, ?_⟩,
    w_noKeyDrain, ?_⟩
  · refine .listed wNext (by simp) trivial ?_ ⟨none, _, _, trivial,
      (refNuFire_restrictsTo wNext rfl _ _ _ _ _).2 ⟨rfl, by decide, ⟨.action 0, rfl⟩, rfl, rfl⟩⟩
    intro t ht hen
    rw [List.mem_singleton.mp ht] at hen
    obtain ⟨n, hn⟩ := hen.2 _ rfl
    simp only [eligible, matchIn, wTwo, stamps, reqAt, wJoin, nspecAt, Card.required] at hn
    by_cases h1 : 1 = n
    · subst h1; revert hn; decide
    · simp [h1] at hn
  · constructor <;> decide
  · suffices H : ∀ x, GReach (rowsAll [wJoin]) (rowsAll [wNext]) [] (fun _ => false)
        (fun _ => True) (fun _ _ => True) (qCount wTwo) x →
        (x.a 0 = 1 ∧ x.a 1 = 1 ∧ x.a 3 = 0) ∨ x.a 0 = 0 by
      rintro x hx ⟨h0, h3⟩
      rcases H x hx with ⟨-, -, h⟩ | h <;> omega
    intro x hx
    induction hx with
    | refl => exact Or.inl ⟨rfl, rfl, rfl⟩
    | tail _ hs ih =>
      cases hs with
      | net _ h =>
        cases h with
        | start r _ h1 _ _ => cases h1
        | complete r hr _ _ =>
          rw [rows_wJoin] at hr
          rw [List.mem_singleton.mp hr]
          simpa [addD] using ih
        | atomic r hr _ _ hen =>
          rw [rows_wJoin] at hr
          rw [List.mem_singleton.mp hr] at hen ⊢
          right
          simp [enabledA, toTransition, wJoin, toInSpec, Card.required] at hen
          simp [fireAD, consumeAllAt, specAt, pre, toTransition, wJoin, toInSpec, Card.required,
            Card.consumesAll]
          omega
      | env r hr _ _ _ => exact absurd hr List.not_mem_nil
      | listed r hr _ hrest hen =>
        have hj := hrest.2 (toTransition wJoin.base.core, []) (by simp [rows_wJoin])
        rw [rows_wNext] at hr
        rw [List.mem_singleton.mp hr]
        right
        simp [enabledA, toTransition, wJoin, toInSpec, Card.required] at hj
        simp [fireAD, consumeAllAt, specAt, pre, toTransition, wNext, toInSpec]
        omega

/-- **Without s12 a name-blind `Violated` can be spurious.** `A` and `B` hold one name. The flat
net without joins in the guard fires `next` and marks `A` and `x` together, by a run that fires no
join, so the rule of [NU-050] on joins in the run lets it pass. In the ν-net the join is enabled,
`next` waits for it, and the two are never marked together. -/
@[evidence cites "VER-026" "necessity of s12: a flat counterexample that fires no nu-join but fires a listed transition where the counts enable one marks A and x together, while the join is enabled by name and the nu net under the guard never does"]
theorem name_blind_violated_spurious :
    (∃ x, GReach (rowsAll (plain [wJoin])) (rowsAll [wNext]) [] (fun _ => false) (fun _ => True)
        (fun _ _ => True) (qCount wOne) x ∧ wBad x.a) ∧
      ∀ M, NuGReach [wJoin] [wNext] [] wAny (fun _ => True) (fun _ _ => True) wOne M →
        ¬ wBad (qCount M) := by
  constructor
  · refine ⟨_, Relation.ReflTransGen.single (GStep.listed ⟨qCount wOne, []⟩
      (toTransition wNext.base.core, [3]) (by simp [rows_wNext]) trivial
      ⟨rfl, fun r hr => absurd hr (by simp [plain, wJoin, rowsAll])⟩ (by decide)), ?_⟩
    constructor <;> decide
  · suffices H : ∀ M, NuGReach [wJoin] [wNext] [] wAny (fun _ => True) (fun _ _ => True) wOne M →
        M = wOne ∨ qCount M 0 = 0 by
      rintro M hM ⟨h0, h3⟩
      rcases H M hM with rfl | h
      · revert h3; decide
      · omega
    intro M hM
    induction hM with
    | refl => exact Or.inl rfl
    | @tail M1 M2 _ hs ih =>
      right
      cases hs with
      | env t ht _ _ _ => exact absurd ht List.not_mem_nil
      | net t ht _ hf =>
        rw [List.mem_singleton.mp ht] at hf
        obtain ⟨_, _, _, -, hf⟩ := hf
        obtain ⟨r, hr, hen, heff⟩ := nuFire_row (noKeyDrain_of_keyDrains w_noKeyDrain _ (by simp))
          (w_fixed _ (by simp)) hf
        have hr' : r = (toTransition wJoin.base.core, []) := List.mem_singleton.mp hr
        subst hr'
        rw [heff]
        have h1 : qCount M1 0 ≤ 1 := by
          rcases ih with rfl | h
          · decide
          · omega
        simp [fireAD, consumeAllAt, specAt, pre, toTransition, wJoin, toInSpec, Card.required,
          Card.consumesAll]
        omega
      | listed t ht _ hrest hf =>
        rcases ih with rfl | ih
        · refine absurd ⟨by decide, fun ms hms => ⟨1, ?_⟩⟩ (hrest wJoin (by simp))
          cases hms
          decide
        · rw [List.mem_singleton.mp ht] at hf
          obtain ⟨_, _, _, -, hf⟩ := hf
          obtain ⟨r, hr, hen, heff⟩ := nuFire_row
            (fun p hp => by simp [msOf, wNext, MatchSpec.keyPlaces] at hp) (w_fixed _ (by simp)) hf
          have hr' : r = (toTransition wNext.base.core, [3]) := List.mem_singleton.mp hr
          subst hr'
          rw [heff]
          simp [fireAD, consumeAllAt, specAt, pre, toTransition, wNext, toInSpec, ih]

end Libpetri.Novel.RestTransitions.NameBlind
