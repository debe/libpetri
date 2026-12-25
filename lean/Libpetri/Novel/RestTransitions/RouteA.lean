import Libpetri.Novel.RouteA.Shipped
import Libpetri.Spec.Registry

/-!
# Rest transitions on Route A ([VER-026], [NU-050])

Route A encodes a correlation name as one of `k` colours (`Novel/RouteA/`). This module adds the
guard of [VER-026] to the rule of every **listed** row and proves that the guarded encoding covers
every ν run whose listed firings happen at rest, so that a `Proven` under the guard speaks for a
host that fires a listed transition only there.

## The model

* `Roles`: which source transitions are listed, and which are injection or decline steps of the
  `Arrivals` closure ([VER-006]). Every other transition **blocks** (`Roles.blocks`). The closure
  is a rewrite of the net, so its steps are ordinary rows here; they never block. Roles read the
  source transition of a row, so all rows of one transition have one role.
* `AtRestNu ρ rows m`, rest on the ν side: no blocking row is enabled (`NuDead` of the blocking
  rows). A ν-join is enabled only with an eligible name (`NuEnabled`, [NU-020]).
* `RestNu`: ν reachability where a listed row fires only at `AtRestNu`.
* `HostNu`: the net with its host. A blocking row or a closure step is a `NuStep`. A listed row
  is a `HostFire`: the count effect of the row, on a coloured place the removal of the oldest
  tokens it consumes, and nothing said about the names the host writes.
* `RestE ρ E`: the encoding with the guard. The guard is the strict quiescence predicate `DeadE`
  of `Model.lean`, taken over the blocking rows only (`Enc.blocking`). No new predicate is needed:
  "no blocking row is enabled in any colour" is what `DeadE` says of those rows.

## Results

* `rest_guard_exact`: at a state that represents a ν-reachable marking, the guard holds exactly
  when the marking is at rest. One direction loses no firing of the host; the other makes an
  enabled unlisted transition block, a mint included, because the checked slot bound always leaves
  it a free colour.
* `rest_simulates`: the guarded encoding covers every guarded ν run.
* `hostNu_restNu`: a run of the net with its host is a guarded ν run.
* `restA_safety_sound`, `restA_quiescence_sound`, and the `_plan` versions from the plan the
  shipped `build_plan` returns: the two `Proven` transfers.
* `listed_row_shape`: what a listed row may do to a coloured place. It is never a mint.
* `Witness`: a join that holds two different names. Its counts enable it, the listed transition
  still fires, and the encoding follows.

## The Rust

`name_coloured_encoder.rs::encode_coloured_at_rest` is the guard, one conjunct per
`rest_transitions.rs::blocking_rows` row with the joins kept, and `encode_coloured` adds it to every
rule of a listed row. `rest_transitions.rs::rest_coloured_write` is the decline.

## Listed rows and coloured places

A listed row that writes no coloured place and is no join is `untouched`, or it consumes **one**
token of **one** coloured place and drops its name (`consume inp []`). `build_plan` accepts the
second only in EXTENDED mode ([NU-051]). A listed row may **not** reset, consume-all, inhibit or
read a coloured place: `build_plan` refuses such an arc on every row (`NoTestArcs`), so a host
step that clears the coloured places at the end of a turn takes the net out of Route A. A listed
row may do all of this on uncoloured places.

If a listed row wrote a coloured place it would be read as a mint, whose ν semantics is a **fresh**
name (P1 of `Model.lean`). A host may write one name twice, so `HostFire` would not be a `NuStep`
and the transfer would fail. That is why the route declines.

## What is not modelled

* Time, priorities and conflict pruning ([NU-052]). Where the executor rests although a transition
  is enabled (a reaped deadline, [TIME-013]) the verdict of [VER-026] is `Unknown`, so the strict
  predicate suffices: `deadERs_eq_deadE`.
* Actions in flight, with names. The rows are those of the net after the rewrite of [VER-004], so
  a `complete:<t>` row of the split blocks like any other. That the executor with an *unsplit*
  action in flight is covered is proved name-blind in `Novel/RestTransitions.lean`; here a
  transition fires in one step (P6 of `Model.lean`).
* The configuration checks: that listed transitions are immediate, no join and exist. The no-join
  and no-coloured-write conditions are hypotheses (`ListedOK`).
* A Route A counterexample. `rest_guard_exact` speaks of encoding states that represent a
  ν-reachable marking, not of every state the encoding reaches.
-/

set_option autoImplicit false

namespace Libpetri.Novel.RestTransitions.RouteA

open Libpetri
open Libpetri.Novel.ForwardDeposit
open Libpetri.Novel.LinearBound
open Libpetri.Novel.RouteA

/-! ## The guard, on both sides -/

/-- Which source transitions are listed (`rest_transitions`), and which are injection or decline
steps of the `Arrivals` closure. -/
structure Roles where
  listed : Transition → Bool
  closure : Transition → Bool

/-- A transition blocks a listed one when it is neither listed nor a closure step. -/
def Roles.blocks (ρ : Roles) (t : Transition) : Bool := !ρ.listed t && !ρ.closure t

/-- The rows that block. -/
def blockers (ρ : Roles) (rows : List CRow) : List CRow := rows.filter fun r => ρ.blocks r.t

/-- **Rest on the ν side**: no blocking row is enabled, a join only with an eligible name. -/
def AtRestNu (ρ : Roles) (rows : List CRow) (m : CMarking) : Prop := NuDead (blockers ρ rows) m

/-- One guarded ν step: a listed row fires only at rest. -/
def RestNuStep (ρ : Roles) (C : List PlaceId) (rows : List CRow) (m m' : CMarking) : Prop :=
  ∃ r ∈ rows, NuStep C r m m' ∧ (ρ.listed r.t = true → AtRestNu ρ rows m)

/-- Guarded ν reachability. -/
def RestNu (ρ : Roles) (C : List PlaceId) (rows : List CRow) (m0 : CMarking) : CMarking → Prop :=
  Relation.ReflTransGen (RestNuStep ρ C rows) m0

/-- The encoding of the blocking rows alone, whose `DeadE` is the guard. -/
def blocking (ρ : Roles) (E : Enc) : Enc := { E with rows := blockers ρ E.rows }

/-- One rule of the guarded encoding: the rule of a listed row carries, as one more guard, that no
blocking row is enabled in any colour. -/
def RestEStep (ρ : Roles) (E : Enc) (e e' : EState) : Prop :=
  ∃ r ∈ E.rows, EStep E r e e' ∧ (ρ.listed r.t = true → DeadE (blocking ρ E) e)

/-- `Reachable` of the guarded encoding. -/
def RestE (ρ : Roles) (E : Enc) : EState → Prop :=
  Relation.ReflTransGen (RestEStep ρ E) (e0 E)

/-- The guard only removes firings: a state of the guarded encoding is a state of the unguarded
one, so a `Proven` of the unguarded encoding stands. -/
theorem restE_reachE {ρ : Roles} {E : Enc} {e : EState} (h : RestE ρ E e) : ReachE E e :=
  Relation.ReflTransGen.lift id (fun _ _ ⟨r, hr, hs, _⟩ => ⟨r, hr, hs⟩) _ _ h

theorem restNu_reachNu {ρ : Roles} {C : List PlaceId} {rows : List CRow} {m0 m : CMarking}
    (h : RestNu ρ C rows m0 m) : ReachNu C rows m0 m :=
  Relation.ReflTransGen.lift id (fun _ _ ⟨r, hr, hs, _⟩ => ⟨r, hr, hs⟩) _ _ h

theorem mem_blockers {ρ : Roles} {rows : List CRow} {r : CRow} :
    r ∈ blockers ρ rows ↔ r ∈ rows ∧ ρ.blocks r.t = true := List.mem_filter

/-- **A marking at rest satisfies the guard**, at every state that represents it. A join without
an eligible name is disabled in every colour because the colour assignment is injective
(`dead_transfer`). -/
theorem guard_of_rest {ρ : Roles} {E : Enc} {m : CMarking} {e : EState} {σ : Name → Nat}
    (hok : ∀ r ∈ E.rows, ClassOK E.C r) (hu : ∀ r ∈ E.rows, Unguarded r.t)
    (hd : ∀ r ∈ E.rows, InputsDistinctPlaces r.t) (hsim : Sim E.C E.k m e σ)
    (h : AtRestNu ρ E.rows m) : DeadE (blocking ρ E) e :=
  dead_transfer (E := blocking ρ E) (fun r hr => hok r (mem_blockers.mp hr).1)
    (fun r hr => hu r (mem_blockers.mp hr).1) (fun r hr => hd r (mem_blockers.mp hr).1) hsim h

/-! ## The simulation -/

/-- **The guarded encoding covers every guarded ν run**: each marking reached with listed firings
only at rest is represented by a state the guarded encoding reaches.

Hypotheses a real net could violate: no input arc has a guard (`hu`, P5 of `Model.lean`), no two
input arcs of a transition name one place (`hd`), and the plan premises `P`. -/
@[evidence cites "VER-026" "Route A: the coloured encoding whose listed rows carry the guard that no blocking row is enabled in any colour covers every nu run that fires a listed row only where no blocking row is enabled, a join counting as enabled only with an eligible name; untimed, no priorities, transitions fire in one step"]
theorem rest_simulates {ρ : Roles} {E : Enc} {m0 : CMarking} (P : Premises E m0)
    (hu : ∀ r ∈ E.rows, Unguarded r.t) (hd : ∀ r ∈ E.rows, InputsDistinctPlaces r.t)
    {m : CMarking} (h : RestNu ρ E.C E.rows m0 m) :
    ∃ e σ, RestE ρ E e ∧ Sim E.C E.k m e σ := by
  induction h with
  | refl => exact ⟨e0 E, fun _ => 0, Relation.ReflTransGen.refl, sim_init P⟩
  | tail hr hs ih =>
    obtain ⟨e, σ, he, hsim⟩ := ih
    obtain ⟨r, hrm, hstep, hg⟩ := hs
    obtain ⟨e', σ', hE, hsim'⟩ := coloured_step P (restNu_reachNu hr) hsim hrm hstep
    exact ⟨e', σ', Relation.ReflTransGen.tail he
      ⟨r, hrm, hE, fun hl => guard_of_rest P.classOK hu hd hsim (hg hl)⟩, hsim'⟩

/-! ## The guard is exact -/

/-- A ν-enabled row has a ν step. -/
theorem nuStep_of_enabled {C : List PlaceId} {r : CRow} {m : CMarking} (hok : ClassOK C r)
    (hG : GuardFreeConsumeAll r.t) (hen : NuEnabled m r) : ∃ m', NuStep C r m m' := by
  obtain ⟨hEnA, hFire⟩ := prop1_step_deposit m r.t r.d hG hen.1
  -- A name-level effect with the right token counts on the coloured places is a step.
  have build : ∀ g : CMarking,
      (∀ p ∈ C, (g p).length = (m p).length - pre r.t p + r.d.count p) →
      (∀ m', (∀ p ∈ C, m' p = g p) → NameEffect C r.cls m m') → ∃ m', NuStep C r m m' := by
    intro g hlen hnames
    refine ⟨fun p => if p ∈ C then g p
      else List.replicate (alphaFireC m r.t (fun p => r.d.count p) p) 0, hen.1, ?_,
      hnames _ fun p hp => if_pos hp⟩
    funext p
    by_cases hp : p ∈ C
    · have harc := hok.arcs p hp
      rw [hFire]
      show (if p ∈ C then g p else _).length = _
      rw [if_pos hp, hlen p hp]
      unfold fireAD
      rw [if_neg (by rw [harc.1]; exact Bool.false_ne_true),
        if_neg (by rw [harc.2.1]; exact Bool.false_ne_true)]
      rfl
    · show (if p ∈ C then g p else _).length = _
      rw [if_neg hp, List.length_replicate]
  obtain ⟨t, d, cls⟩ := r
  have hshape := hok.shape
  cases cls with
  | untouched =>
    exact build m (fun p hp => by have := hshape p hp; simp only at *; omega) fun _ h => h
  | mint outs =>
    obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset (live C m).toFinset
    refine build (fun p => if p ∈ outs then m p ++ [v] else m p) (fun p hp => ?_)
      fun m' h => ⟨v, fun q hq hvq => hv (List.mem_toFinset.mpr (mem_live.mpr ⟨q, hq, hvq⟩)), h⟩
    obtain ⟨h1, h2⟩ := hshape.2.2 p hp
    simp only at h1 h2 ⊢
    rw [h1, h2]
    split <;> simp
  | join ins rel =>
    obtain ⟨v, hv⟩ := hen.2
    refine build (fun p => (if p ∈ ins then (m p).erase v else m p) ++
      (if p ∈ rel then [v] else [])) (fun p hp => ?_) fun m' h => ⟨v, hv, h⟩
    obtain ⟨h1, h2⟩ := hshape.2.2.2 p hp
    simp only at h1 h2 ⊢
    rw [h1, h2, List.length_append]
    by_cases hi : p ∈ ins
    · rw [if_pos hi, if_pos hi, List.length_erase_of_mem (hv p hi)]
      split <;> simp
    · rw [if_neg hi, if_neg hi]
      split <;> simp
  | consume inp outs =>
    have hle := pre_le_of_enabledA hEnA inp
    have h1 := (hshape.2.2 inp hshape.1).1
    simp only [if_true] at h1 hle
    rw [h1] at hle
    obtain ⟨v, hv⟩ := List.exists_mem_of_length_pos (l := m inp) hle
    refine build (fun p => (if p = inp then (m p).erase v else m p) ++
      (if p ∈ outs then [v] else [])) (fun p hp => ?_) fun m' h => ⟨v, hv, h⟩
    obtain ⟨h1, h2⟩ := hshape.2.2 p hp
    simp only at h1 h2 ⊢
    rw [h1, h2, List.length_append]
    by_cases hi : p = inp
    · subst hi
      rw [if_pos rfl, if_pos rfl, List.length_erase_of_mem hv]
      split <;> simp
    · rw [if_neg hi, if_neg hi]
      split <;> simp

/-- A row whose rule can fire is not disabled. -/
theorem not_disabled_of_estep {E : Enc} {r : CRow} {e e' : EState} (h : EStep E r e e') :
    ¬ (uDisabled E.C e r.t ∨ colDisabled E.C E.k r.cls e.s) := by
  obtain ⟨⟨hin, hinh, hrd⟩, _, hs, _⟩ := h
  rintro ((⟨p, hp, h⟩ | ⟨p, hp, h⟩ | ⟨p, hp, h⟩) | hc)
  · have := hin p hp; omega
  · have := hinh p hp; omega
  · have := hrd p hp; omega
  · obtain ⟨t, d, cls⟩ := r
    cases cls with
    | untouched => exact hc
    | mint outs =>
      obtain ⟨c, hck, hfree, _⟩ := hs
      obtain ⟨q, hq, h1⟩ := hc c hck
      have := hfree q hq; omega
    | join ins rel =>
      obtain ⟨c, hck, hkeys, _⟩ := hs
      obtain ⟨p, hp, h0⟩ := hc c hck
      have := hkeys p hp; omega
    | consume inp outs =>
      obtain ⟨c, hck, h1, _⟩ := hs
      have := hc c hck; omega

/-- **The guard is exact.** At every state that represents a ν-reachable marking, the guard on a
listed row holds exactly when no blocking transition is enabled there, a ν-join counting as enabled
only with an eligible name.

Read from right to left, the guard refuses no firing the host may make. Read from left to right,
an enabled blocking transition holds a listed one back. For a mint that needs the slot bound: a
mint whose counts enable it always finds a colour no live name holds.

It speaks of states that represent a marking. The encoding is proved to cover the ν runs, not to
reach nothing else, so this does not show that a counterexample of the route is a real run. -/
@[evidence cites "VER-026" "Route A: at every encoding state that represents a nu-reachable marking, the guard on a listed row holds exactly when no blocking row is enabled there, a nu-join only with an eligible name and a mint whenever its counts enable it; not a claim about encoding states that represent no reachable marking"]
theorem rest_guard_exact {ρ : Roles} {E : Enc} {m0 : CMarking} (P : Premises E m0)
    (hu : ∀ r ∈ E.rows, Unguarded r.t) (hd : ∀ r ∈ E.rows, InputsDistinctPlaces r.t)
    {m : CMarking} (h : ReachNu E.C E.rows m0 m) {e : EState} {σ : Name → Nat}
    (hsim : Sim E.C E.k m e σ) : DeadE (blocking ρ E) e ↔ AtRestNu ρ E.rows m := by
  refine ⟨fun hdead r hr hen => ?_, guard_of_rest P.classOK hu hd hsim⟩
  have hrE := (mem_blockers.mp hr).1
  obtain ⟨m', hstep⟩ := nuStep_of_enabled (P.classOK r hrE) (P.guardFree r hrE) hen
  obtain ⟨e', _, hE, _⟩ := coloured_step P h hsim hrE hstep
  exact not_disabled_of_estep hE (hdead r hr)

/-! ## The host -/

/-- What [VER-026] asks of a listed row on Route A: it writes no coloured place (else the route
declines) and it is no ν-join (else the verifier answers `Unknown`). -/
structure ListedOK (C : List PlaceId) (r : CRow) : Prop where
  noWrite : ∀ p ∈ C, r.d.count p = 0
  noJoin : ∀ ins rel, r.cls ≠ .join ins rel

/-- **The shape of a listed row.** It touches no coloured place, or it consumes one token of one
coloured place and drops its name. It is never a mint, declared or not and whatever budget place
it takes from: a mint row has a coloured output. It has no reset, consume-all, inhibitor or read
arc on a coloured place, because no row the plan accepts has one. -/
@[evidence cites "VER-026" "Route A: a row of an accepted plan that writes no coloured place and is no join is untouched or a drain of one token of one coloured place, never a mint, and has no reset, consume-all, inhibitor or read arc on a coloured place"]
theorem listed_row_shape {C : List PlaceId} {r : CRow} (hok : ClassOK C r) (hl : ListedOK C r) :
    ((r.cls = .untouched ∧ ∀ p ∈ C, pre r.t p = 0) ∨
      ∃ inp ∈ C, r.cls = .consume inp [] ∧ ∀ p ∈ C, pre r.t p = if p = inp then 1 else 0) ∧
      NoTestArcs C r.t := by
  refine ⟨?_, hok.arcs⟩
  have hshape := hok.shape
  have hw := hl.noWrite
  have hj := hl.noJoin
  obtain ⟨t, d, cls⟩ := r
  cases cls with
  | untouched => exact Or.inl ⟨rfl, fun p hp => (hshape p hp).1⟩
  | mint outs =>
    obtain ⟨hne, hout, hp⟩ := hshape
    obtain ⟨o, ho⟩ := List.exists_mem_of_ne_nil outs hne
    have h1 := (hp o (hout o ho)).2
    rw [if_pos ho] at h1
    have h0 := hw o (hout o ho)
    simp only at h0 h1
    omega
  | join ins rel => exact absurd rfl (hj ins rel)
  | consume inp outs =>
    obtain ⟨hin, hout, hp⟩ := hshape
    have : outs = [] := List.eq_nil_iff_forall_not_mem.mpr fun o ho => by
      have h1 := (hp o (hout o ho)).2
      rw [if_pos ho] at h1
      have h0 := hw o (hout o ho)
      simp only at h0 h1
      omega
    subst this
    exact Or.inr ⟨inp, hin, rfl, fun p hpC => (hp p hpC).1⟩

/-- **A step of the host** that a listed row stands for: the row's arcs are satisfied, its counts
apply, and from each coloured place the oldest tokens it consumes are gone. Nothing is said about
the values or names the host writes. -/
structure HostFire (C : List PlaceId) (r : CRow) (m m' : CMarking) : Prop where
  enabled : enabledC m r.t = true
  counts : alpha m' = alphaFireC m r.t (fun p => r.d.count p)
  coloured : ∀ p ∈ C, m' p = (m p).drop (pre r.t p)

/-- A host step of a listed row is a ν step of the row, whatever names the host writes. -/
theorem nuStep_of_hostFire {C : List PlaceId} {r : CRow} {m m' : CMarking} (hok : ClassOK C r)
    (hl : ListedOK C r) (hG : GuardFreeConsumeAll r.t) (h : HostFire C r m m') :
    NuStep C r m m' := by
  refine ⟨h.enabled, h.counts, ?_⟩
  have hEnA := (prop1_step_deposit m r.t r.d hG h.enabled).1
  rcases (listed_row_shape hok hl).1 with ⟨hc, hp⟩ | ⟨inp, hin, hc, hp⟩
  · rw [hc]
    intro p hpC
    rw [h.coloured p hpC, hp p hpC, List.drop_zero]
  · rw [hc]
    have hle := pre_le_of_enabledA hEnA inp
    rw [hp inp hin, if_pos rfl] at hle
    cases hm : m inp with
    | nil => simp [alpha, hm] at hle
    | cons v l =>
      refine ⟨v, by rw [hm]; exact List.mem_cons_self, fun p hpC => ?_⟩
      rw [h.coloured p hpC, hp p hpC]
      by_cases hi : p = inp
      · subst hi
        simp [hm]
      · simp [hi]

/-- One step of the net with its host: a transition that is not listed fires (a step of the
`Arrivals` closure included), or the host fires a listed one at rest. -/
def HostNuStep (ρ : Roles) (C : List PlaceId) (rows : List CRow) (m m' : CMarking) : Prop :=
  ∃ r ∈ rows, (ρ.listed r.t = false ∧ NuStep C r m m') ∨
    (ρ.listed r.t = true ∧ AtRestNu ρ rows m ∧ HostFire C r m m')

/-- Reachability of the net with a host that fires a listed transition only at rest. -/
def HostNu (ρ : Roles) (C : List PlaceId) (rows : List CRow) (m0 : CMarking) : CMarking → Prop :=
  Relation.ReflTransGen (HostNuStep ρ C rows) m0

/-- **A run with a host that keeps the premise is a guarded ν run.** -/
theorem hostNu_restNu {ρ : Roles} {C : List PlaceId} {rows : List CRow} {m0 m : CMarking}
    (hok : ∀ r ∈ rows, ClassOK C r) (hG : ∀ r ∈ rows, GuardFreeConsumeAll r.t)
    (hl : ∀ r ∈ rows, ρ.listed r.t = true → ListedOK C r) (h : HostNu ρ C rows m0 m) :
    RestNu ρ C rows m0 m := by
  refine Relation.ReflTransGen.lift id (fun a b hs => ?_) _ _ h
  obtain ⟨r, hr, ⟨hn, hs⟩ | ⟨hy, hrest, hs⟩⟩ := hs
  · exact ⟨r, hr, hs, fun hc => by rw [hn] at hc; cases hc⟩
  · exact ⟨r, hr, nuStep_of_hostFire (hok r hr) (hl r hr hy) (hG r hr) hs, fun _ => hrest⟩

/-! ## The encoding as shipped -/

theorem blockers_shipped {ρ : Roles} {rows : List CRow} :
    blockers ρ (rows.map CRow.shipped) = (blockers ρ rows).map CRow.shipped := by
  unfold blockers
  rw [List.filter_map]
  rfl

theorem atRestNu_shipped {ρ : Roles} {rows : List CRow} {m : CMarking}
    (h : AtRestNu ρ rows m) : AtRestNu ρ (rows.map CRow.shipped) m := by
  unfold AtRestNu
  rw [blockers_shipped]
  exact nuDead_shipped h

theorem restNu_shipped {ρ : Roles} {C : List PlaceId} {rows : List CRow} {m0 m : CMarking}
    (h : RestNu ρ C rows m0 m) : RestNu ρ C (rows.map CRow.shipped) m0 m := by
  refine Relation.ReflTransGen.lift id (fun a b hs => ?_) _ _ h
  obtain ⟨r, hr, hs, hg⟩ := hs
  exact ⟨r.shipped, List.mem_map_of_mem hr, nuStep_shipped.mpr hs,
    fun hl => atRestNu_shipped (hg hl)⟩

/-- **Every marking of the net with its host is represented by a state the shipped guarded
encoding reaches.** -/
theorem host_simulates {ρ : Roles} {E : Enc} {m0 : CMarking} (P : PremisesS E m0)
    (hu : ∀ r ∈ E.rows, Unguarded r.t) (hd : ∀ r ∈ E.rows, InputsDistinctPlaces r.t)
    (hl : ∀ r ∈ E.rows, ρ.listed r.t = true → ListedOK E.C r) {m : CMarking}
    (h : HostNu ρ E.C E.rows m0 m) :
    ∃ e σ, RestE ρ E.shipped e ∧ Sim E.C E.k m e σ := by
  refine rest_simulates (premises_shipped P) (fun r hr => ?_) (fun r hr => ?_)
    (restNu_shipped (hostNu_restNu P.classOK P.guardFree hl h))
  · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
    exact hu r0 hr0
  · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
    exact hd r0 hr0

/-- **A safety `Proven` of the guarded Route A holds in every turn of the session.** No reachable
state of the shipped guarded encoding has a bad aggregate, so no marking of the net with its host
is bad.

Premises a real host or net could violate: the host fires a listed transition only at rest
(`HostNu`); a listed row writes no coloured place and is no join (`hl`, checked by the route); no
guard on an input arc (`hu`); no two input arcs of a transition on one place (`hd`); and the mint
and relay contracts P1 to P3 of `Model.lean` for the transitions that are **not** listed. -/
@[evidence cites "VER-026" "Route A: a safety Proven of the shipped coloured encoding with the rest guard on listed rows holds at every marking of the net with a host that fires listed transitions only where no blocking transition is enabled with an eligible name, whatever names the host writes to uncoloured places; untimed, transitions fire in one step"]
theorem restA_safety_sound {ρ : Roles} {E : Enc} {m0 : CMarking} (P : PremisesS E m0)
    (hu : ∀ r ∈ E.rows, Unguarded r.t) (hd : ∀ r ∈ E.rows, InputsDistinctPlaces r.t)
    (hl : ∀ r ∈ E.rows, ρ.listed r.t = true → ListedOK E.C r) {Bad : AMarking → Prop}
    (hproven : ∀ e, RestE ρ E.shipped e → ¬ Bad (agg E.C E.k e)) :
    ∀ m, HostNu ρ E.C E.rows m0 m → ¬ Bad (alpha m) := by
  intro m h hbad
  obtain ⟨e, σ, he, hsim⟩ := host_simulates P hu hd hl h
  exact hproven e he (agg_of_sim hsim ▸ hbad)

/-- **A quiescence `Proven` of the guarded Route A covers every marking where nothing is
enabled.** `DeadE` counts **every** row, the listed ones too, so a marking that enables a listed
transition is not quiescent. The premises are those of `restA_safety_sound`. With no reapable row,
which [VER-026] asks for, `DeadE` is the predicate the shipped encoder emits
(`deadERs_eq_deadE`). -/
@[evidence cites "VER-026" "Route A: a quiescence Proven of the shipped coloured encoding with the rest guard on listed rows holds at every marking of the net with such a host where no transition, listed ones included, is enabled; untimed, transitions fire in one step"]
theorem restA_quiescence_sound {ρ : Roles} {E : Enc} {m0 : CMarking} (P : PremisesS E m0)
    (hu : ∀ r ∈ E.rows, Unguarded r.t) (hd : ∀ r ∈ E.rows, InputsDistinctPlaces r.t)
    (hl : ∀ r ∈ E.rows, ρ.listed r.t = true → ListedOK E.C r) {Q : AMarking → Prop}
    (hproven : ∀ e, RestE ρ E.shipped e → ¬ (DeadE E.shipped e ∧ Q (agg E.C E.k e))) :
    ∀ m, HostNu ρ E.C E.rows m0 m → ¬ (NuDead E.rows m ∧ Q (alpha m)) := by
  intro m h ⟨hdead, hq⟩
  obtain ⟨e, σ, he, hsim⟩ := host_simulates P hu hd hl h
  refine hproven e he ⟨dead_transfer (premises_shipped P).classOK (fun r hr => ?_)
    (fun r hr => ?_) hsim (nuDead_shipped hdead), agg_of_sim hsim ▸ hq⟩
  · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
    exact hu r0 hr0
  · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
    exact hd r0 hr0

/-- With no reapable row the shipped quiescence predicate is the strict one. [VER-026] answers
`Unknown` when an unlisted transition has a `deadline` or `window` timing or a listed one
is not `immediate`, so no row is reapable where the guard applies. -/
theorem deadERs_eq_deadE {E : Enc} {R : List String} {e : EState}
    (h : ∀ r ∈ E.rows, reapT R r.t = false) : DeadERs E R e ↔ DeadE E e := by
  rw [deadERs_iff]
  exact ⟨fun hd r hr => (hd r hr).resolve_left (by simp [h r hr]),
    deadE_reaping _⟩

/-- **Safety, from the plan the shipped `build_plan` returns**, whatever its simplex answered. The
premises are those of `restA_safety_sound`. -/
theorem restA_safety_sound_plan {ρ : Roles} {n : Nat} {C : List PlaceId} {ext : Bool}
    {ans : Option (Nat × Weight)} {src : List SrcRow} {k : Nat} {rows : List CRow}
    {m0 : CMarking} {invs : List Weight}
    (h : buildPlan n C ext (alpha m0) ans src = some (k, rows))
    (hnd : C.Nodup) (hC : ∀ p ∈ C, p < n) (hG : ∀ s ∈ src, GuardFreeConsumeAll s.t)
    (hinv : ∀ y ∈ invs, ∀ s ∈ src, ZeroOnNonlinear y s.t n ∧ dotIncD y s.flat n = 0)
    (hu : ∀ r ∈ rows, Unguarded r.t) (hd : ∀ r ∈ rows, InputsDistinctPlaces r.t)
    (hl : ∀ r ∈ rows, ρ.listed r.t = true → ListedOK C r) {Bad : AMarking → Prop}
    (hproven : ∀ e, RestE ρ (Enc.shipped ⟨C, k, n, rows, invs, alpha m0⟩) e →
      ¬ Bad (agg C k e)) :
    ∀ m, HostNu ρ C rows m0 m → ¬ Bad (alpha m) :=
  restA_safety_sound (buildPlan_premisesS h hnd hC hG hinv) hu hd hl hproven

/-- **Quiescence, from the plan the shipped `build_plan` returns.** The premises are those of
`restA_safety_sound`. -/
theorem restA_quiescence_sound_plan {ρ : Roles} {n : Nat} {C : List PlaceId} {ext : Bool}
    {ans : Option (Nat × Weight)} {src : List SrcRow} {k : Nat} {rows : List CRow}
    {m0 : CMarking} {invs : List Weight}
    (h : buildPlan n C ext (alpha m0) ans src = some (k, rows))
    (hnd : C.Nodup) (hC : ∀ p ∈ C, p < n) (hG : ∀ s ∈ src, GuardFreeConsumeAll s.t)
    (hinv : ∀ y ∈ invs, ∀ s ∈ src, ZeroOnNonlinear y s.t n ∧ dotIncD y s.flat n = 0)
    (hu : ∀ r ∈ rows, Unguarded r.t) (hd : ∀ r ∈ rows, InputsDistinctPlaces r.t)
    (hl : ∀ r ∈ rows, ρ.listed r.t = true → ListedOK C r) {Q : AMarking → Prop}
    (hproven : ∀ e, RestE ρ (Enc.shipped ⟨C, k, n, rows, invs, alpha m0⟩) e →
      ¬ (DeadE (Enc.shipped ⟨C, k, n, rows, invs, alpha m0⟩) e ∧ Q (agg C k e))) :
    ∀ m, HostNu ρ C rows m0 m → ¬ (NuDead rows m ∧ Q (alpha m)) :=
  restA_quiescence_sound (buildPlan_premisesS h hnd hC hG hinv) hu hd hl hproven

/-! ## The witness: a join that holds two names does not block -/

namespace Witness

open Libpetri.Novel.RouteA.Retro

/-! Places: `0 = p`, `1 = q` (one mint each), `2 = a`, `3 = b` (the join's keys), `4 = done`,
`5 = answer`, `6 = userIn`. -/

/-- `mintA : p → a`, `mintB : q → b`, `join : a, b → done` and the listed `next : answer →
userIn`. -/
def rMA : CRow := ⟨mkT "mintA" [0], [2], .mint [2]⟩
def rMB : CRow := ⟨mkT "mintB" [1], [3], .mint [3]⟩
def rJ : CRow := ⟨mkT "join" [2, 3], [4], .join [2, 3] []⟩
def rN : CRow := ⟨mkT "next" [5], [6], .untouched⟩
def rows : List CRow := [rMA, rMB, rJ, rN]

def C : List PlaceId := [2, 3]

/-- The rows as `build_plan` receives them. -/
def src : List SrcRow :=
  [⟨mkT "mintA" [0], [2], none, true, []⟩, ⟨mkT "mintB" [1], [3], none, true, []⟩,
    ⟨mkT "join" [2, 3], [4], some ⟨[2, 3], []⟩, false, []⟩, ⟨mkT "next" [5], [6], none, false, []⟩]

/-- `next` is listed; there is no `Arrivals` closure. -/
def ρ : Roles := ⟨fun t => t.name == "next", fun _ => false⟩

def m0 : CMarking := mk [[0], [0], [], [], [], [0]]
def m1 : CMarking := mk [[], [0], [1], [], [], [0]]
def m2 : CMarking := mk [[], [], [1], [2], [], [0]]
def m3 : CMarking := mk [[], [], [1], [2], [], [], [0]]

/-- One unit on each budget and each key. -/
def y : Weight := fun p => if p ≤ 3 then 1 else 0

/-- `build_plan` accepts the net with two colours. -/
theorem plan : buildPlan 7 C false (alpha m0) (some (1, y)) src = some (2, rows) := by rfl

theorem rows_mkT : ∀ r ∈ rows, ∃ name ins, r.t = mkT name ins := by
  intro r hr
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩

theorem premises : PremisesS ⟨C, 2, 7, rows, [], alpha m0⟩ m0 := by
  refine buildPlan_premisesS plan (by decide) (by decide) (fun s hs => ?_) (by simp)
  simp only [src, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> exact guardFree_mkT _ _

theorem listed_ok : ∀ r ∈ rows, ρ.listed r.t = true → ListedOK C r := by
  intro r hr hl
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact absurd hl (by decide)
  · exact absurd hl (by decide)
  · exact absurd hl (by decide)
  · exact ⟨by decide, fun _ _ h => by cases h⟩

/-- At `m2` the join holds the names `1` and `2`: its counts enable it, no name does. -/
theorem join_counts_enabled : enabledC m2 rJ.t = true ∧ ¬ NuEnabled m2 rJ := by
  refine ⟨by decide, fun h => ?_⟩
  obtain ⟨v, hv⟩ := h.2
  have h2 : v ∈ [1] := hv 2 (by simp)
  have h3 : v ∈ [2] := hv 3 (by simp)
  exact absurd ((List.mem_singleton.mp h2).symm.trans (List.mem_singleton.mp h3)) (by decide)

theorem rest_m2 : AtRestNu ρ rows m2 := by
  have hb : blockers ρ rows = [rMA, rMB, rJ] := rfl
  intro r hr
  rw [hb] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact fun h => absurd h.1 (by decide)
  · exact fun h => absurd h.1 (by decide)
  · exact join_counts_enabled.2

theorem run : HostNu ρ C rows m0 m3 := by
  have s1 : NuStep C rMA m0 m1 :=
    ⟨by decide, counts_mk 7 (by decide) (by decide) (by decide) (by decide) (by decide),
      ⟨1, by decide, by decide⟩⟩
  have s2 : NuStep C rMB m1 m2 :=
    ⟨by decide, counts_mk 7 (by decide) (by decide) (by decide) (by decide) (by decide),
      ⟨2, by decide, by decide⟩⟩
  have s3 : HostFire C rN m2 m3 :=
    ⟨by decide, counts_mk 7 (by decide) (by decide) (by decide) (by decide) (by decide),
      by decide⟩
  exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.single
    ⟨rMA, by simp [rows], Or.inl ⟨by decide, s1⟩⟩)
    ⟨rMB, by simp [rows], Or.inl ⟨by decide, s2⟩⟩)
    ⟨rN, by simp [rows], Or.inr ⟨by decide, rest_m2, s3⟩⟩

/-- **A join that holds two different names does not block on Route A, and an enabled mint does.**
`build_plan` accepts the net. At `m2` the counts enable the join and no name does; the host fires
`next` there, and the shipped guarded encoding reaches a state with `userIn` marked. A guard that
read the join's counts would hold `next` back at `m2` and lose this firing. At
the initial marking both mints are enabled, so it is not at rest although `next` is enabled. -/
@[evidence cites "VER-026" "Route A, acceptance criterion 6: on a net build_plan accepts, where a join holds tokens of two different names and only its counts enable it, a listed transition fires and the guarded encoding reaches the marking; at the initial marking the enabled mints block it"]
theorem two_names_do_not_block :
    buildPlan 7 C false (alpha m0) (some (1, y)) src = some (2, rows) ∧
      enabledC m2 rJ.t = true ∧ ¬ NuEnabled m2 rJ ∧ HostNu ρ C rows m0 m3 ∧ alpha m3 6 = 1 ∧
      (∃ e, RestE ρ (Enc.shipped ⟨C, 2, 7, rows, [], alpha m0⟩) e ∧ agg C 2 e 6 = 1) ∧
      NuEnabled m0 rN ∧ ¬ AtRestNu ρ rows m0 := by
  refine ⟨plan, join_counts_enabled.1, join_counts_enabled.2, run, rfl, ?_,
    ⟨by decide, trivial⟩, fun h => h rMA ?_ ⟨by decide, trivial⟩⟩
  · obtain ⟨e, σ, he, hsim⟩ := host_simulates premises
      (fun r hr => by obtain ⟨n, i, h⟩ := rows_mkT r hr; rw [h]; exact ReapW.unguarded_mkT n i)
      (fun r hr => by obtain ⟨n, i, h⟩ := rows_mkT r hr; rw [h]; exact ReapW.distinct_mkT n i)
      listed_ok run
    exact ⟨e, he, congrFun (agg_of_sim hsim) 6⟩
  · exact mem_blockers.mpr ⟨by simp [rows], by decide⟩

end Witness

end Libpetri.Novel.RestTransitions.RouteA
