import Libpetri.Novel.RouteB.Retrodict

/-!
# Rest transitions on Route B: the guard on the name-partition graph ([VER-026], [NU-050])

`rest_transitions` names steps of the **host**. Route B may fire a listed transition only in a
class where no unlisted transition is enabled, and a ν-join counts as enabled there only when it
has an eligible name. This module adds the guard to the step of `RouteB/Graph.lean` and carries
the end-to-end theorems of `RouteB/Sound.lean` over to it.

## The model

The transitions of the verified net are two lists: `N`, the unlisted ones, the injection and
decline steps of the `Arrivals` closure ([VER-006]) included, and `L`, the listed ones. `waits T`
marks the closure's steps; the rest of `N` are the `blockers`.

* `restAt`: no blocker is base-enabled with `nameEnabled`, the gate Route B already hands
  `compute_successor_gated`. Timing is not read: a base-enabled transition blocks from the moment
  its arcs are satisfied.
* `guardedSucc`: the successors of the unlisted net as `succ` gives them, and, where `restAt`
  holds, those of the listed net under no priority semantics. So the [NU-052] prune is computed
  over `N` alone (a listed transition prunes nothing) and is not applied to `L` (a listed
  transition is not pruned).
* `RestStepC`, **the untimed executor with its host**: a `NuStepC` of `N`, or, where `opn` says
  the host steps, a `NuStepC` of `L` under the role `.ordinary`, whose contract is `True`: nothing
  is assumed about the names a host writes.

The host premise is `∀ m, opn m → ExecQuiescent (blockers N waits) m`: at the marking the host
steps from, the executor can fire no unlisted transition, a ν-join being able to fire only with a
name `select_match_name` accepts.

## Results

* `restAt_key`: classes with one canonical key agree on the guard, so
  **`guardedB_equivariant`** holds and interning stays sound (`guarded_interned_keys_eq`).
* `restAt_iff_execQuiescent`: on the class of an executor marking the guard is exactly the host
  premise.
* **`rest_step_simulates_exec`**, **`rest_reach_simulated`**: the guarded graph covers every run.
* **`rest_routeB_safety_sound`**, **`rest_routeB_quiescence_sound`**: a `Proven` of the guarded
  graph holds for the executor with its host.
* `listed_enabled_has_succ`: at rest, an enabled listed transition is an edge of the class, so the
  class is not quiescent.
* `dominated_append_left`, `rest_not_dominated`, `prune_with_listed_loses`: conflict priority.
* `classifyS_listed_not_mint`: with no coloured output ([VER-026] s14) `classify` never answers
  `Mint`, declared or not (s13).
* **`fresh_host_name_loses_join`**: with a coloured output and the mint reading, the graph loses a
  join the executor fires.
* `env_restAt_of_exec`, **`env_fed_blocker_loses_listed`**: the environment rule (s15).

## The Rust

`name_state_class_graph.rs::build_until` skips a listed transition where an enabled one blocks
(`rest_transitions.rs::RestGuard`); its list of enabled transitions is already gated by
`name_enabled`. `priority_dominated` skips a listed pruner. A listed transition it is asked about is
at rest, where only listed ones and arrival or decline steps are enabled, and those take from no
place a listed transition takes from. `rest_coloured_write` and `rest_environment_test` are the
declines.

## Not modelled

The scope is that of `RouteB/Sound.lean`: untimed, atomic firings, one total name projection, the
contracts and the priority premise of `NuStepC` for the unlisted transitions. An action in flight
does not exist here, so the second and third clause of the host premise (nothing in flight, no
accepted token waiting) have no counterpart; `RestTransitions.lean` proves them, name-blind. The
end-to-end theorems have no injection under `AlwaysAvailable` or `Bounded(k)`: for those modes
only the guard is shown exact, not the graph sound (the gap `RouteB/Retrodict.lean` states). The
step and the equivariance are for an abstract base, so they cover the timed class; a simulation of
a timed executor is not proved. That the verifier declines as the two `find?` definitions
below say is a rule for the implementations, not a fact about one.
-/

set_option autoImplicit false

namespace Libpetri.Novel.RestTransitions.RouteB

open Libpetri
open Libpetri.Novel.CanonicalKey
open Libpetri.Novel.ForwardDeposit
open Libpetri.Novel.RouteB
open Libpetri.Novel.TransferRows (consumedA consumedAt_eq_consumedA)

/-! ## The guarded step -/

/-- The unlisted transitions that block a listed one: all but the steps of the `Arrivals`
closure. -/
def blockers (N : List NuTrans) (waits : NuTrans → Bool) : List NuTrans :=
  N.filter fun T => !waits T

section Graph

variable {co : List PlaceId} {β : Type} (base : BaseLayer β) (N L : List NuTrans)
  (waits : NuTrans → Bool) (role : NuTrans → Role) (conflict : Bool)

/-- **The guard**: no blocker is enabled, a ν-join only with an eligible name. -/
def restAt (S : NState co β) : Bool :=
  (blockers N waits).all fun T =>
    !(base.enabled S.b T.base && nameEnabled (role T) S.m S.bound)

/-- One expansion under the guard. The listed net is expanded without the [NU-052] prune, and the
prune of the unlisted net does not see it. -/
def guardedSucc (c : ℕ) (S : NState co β) : List (String × NState co β) :=
  succ base N role conflict c S ++
    if restAt base N waits role S then succ base L role false c S else []

/-- Route B with rest transitions, as an `Interning.lean` explorer with the key of `routeB`. -/
noncomputable def guardedB : Explorer (NState co β) (β × List (List (ℕ ×ₗ ℕ))) String where
  key := keyOf
  bound S := S.bound
  succ := guardedSucc base N L waits role conflict

variable {base N L waits role conflict}

/-- The guard reads a class through the enablement of the blockers and the key of the name layer,
also across two base layers. -/
theorem restAt_congr {base' : BaseLayer β} {S S' : NState co β}
    (hb : ∀ T ∈ blockers N waits, base.enabled S.b T.base = base'.enabled S'.b T.base)
    (hm : canonicalKey S.m = canonicalKey S'.m) :
    restAt base N waits role S = restAt base' N waits role S' := by
  obtain ⟨σ, hσ⟩ := canonicalKey_complete (liveSet_finite S.supp) (liveSet_finite S'.supp) hm
  unfold restAt
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  refine forall₂_congr fun T hT => ?_
  rw [hb T hT, nameEnabled_comp (role T) hσ S.supp S'.supp]

/-- **The guard is well defined on state classes**: two classes with one canonical key, that is
one base and name layers that differ by a renaming, agree on it. -/
@[evidence cites "VER-026" "on Route B the rest guard, which counts a nu-join as enabled only with an eligible name, is invariant under renaming, so classes with one canonical key agree on it"]
theorem restAt_key {S S' : NState co β} (h : keyOf S = keyOf S') :
    restAt base N waits role S = restAt base N waits role S' := by
  obtain ⟨hb, hm⟩ := Prod.mk.inj h
  exact restAt_congr (fun T _ => by rw [hb]) hm

/-- **The guarded step is key-equivariant**, for an abstract base: the hypothesis of
`Interning.lean`, so the class dedup and the interning of Route B stay sound under the guard. -/
@[evidence cites "VER-026" "the Route B step under the rest guard gives classes with one key the same labelled successor keys, for any base layer, the timed one included"]
theorem guardedB_equivariant :
    (guardedB (co := co) base N L waits role conflict).Equivariant := by
  constructor
  intro a b c c' hk ha hb
  change ((guardedSucc base N L waits role conflict c a).map
      (routeB base N role conflict).keyed).Perm
    ((guardedSucc base N L waits role conflict c' b).map (routeB base N role conflict).keyed)
  unfold guardedSucc
  rw [restAt_key hk, List.map_append, List.map_append]
  refine List.Perm.append (routeB_equivariant.key_succ a b c c' hk ha hb) ?_
  split
  · exact (routeB_equivariant (base := base) (net := L) (role := role)
      (conflict := false)).key_succ a b c c' hk ha hb
  · exact List.Perm.refl _

/-- Hash-consing reaches the same keys as the plain guarded exploration ([VER-012]). -/
theorem guarded_interned_keys_eq (rep : NState co β → NState co β)
    (hrep : ∀ s, keyOf (rep s) = keyOf s) (a0 : NState co β) :
    ∀ k, (∃ s, Explorer.Reach (guardedB base N L waits role conflict) a0 s ∧ keyOf s = k) ↔
      (∃ s, Explorer.ReachI (guardedB base N L waits role conflict) rep a0 s ∧ keyOf s = k) :=
  Explorer.interned_keys_eq guardedB_equivariant rep hrep a0

/-- **Where a blocker is enabled, no listed transition fires.** -/
@[evidence cites "VER-026" "in a Route B class that enables an unlisted transition, a nu-join only with an eligible name, the guarded expansion is that of the unlisted net"]
theorem busy_expands_unlisted {S : NState co β} (h : restAt base N waits role S = false) (c : ℕ) :
    guardedSucc base N L waits role conflict c S = succ base N role conflict c S := by
  simp [guardedSucc, h]

/-- An unpruned firing is an edge, for every branch outcome and every name successor. -/
theorem mem_succ_of {net : List NuTrans} {S : NState co β} {T : NuTrans} (hT : T ∈ net)
    (hen : base.enabled S.b T.base = true) {d : Row} (hd : d ∈ T.rows) {b' : β}
    (hf : base.fire S.b T.base d = some b') {c : ℕ} {M' : NM co}
    (hM : M' ∈ nameSuccs co (role T) S.m d.places S.bound c) :
    ∃ S' : NState co β, (T.base.name, S') ∈ succ base net role false c S ∧ S'.b = b' ∧
      S'.m = M' := by
  refine ⟨⟨b', M', max S.bound (c + 1), nameSuccs_supp S.supp M' hM⟩, ?_, rfl, rfl⟩
  unfold succ
  refine List.mem_flatMap.mpr ⟨T, List.mem_filter.mpr ⟨hT, hen⟩, ?_⟩
  rw [if_neg (by simp)]
  refine List.mem_flatMap.mpr ⟨d, hd, ?_⟩
  rw [hf]
  exact List.mem_map.mpr ⟨⟨M', hM⟩, List.mem_attach _ _, rfl⟩

/-- **At rest every enabled listed transition fires**, whatever its priority and whatever other
listed transition is enabled: each branch outcome with each name successor is an edge. -/
@[evidence cites "VER-026" "in a Route B class at rest every branch outcome of every enabled listed transition is an edge, whether or not another listed transition is enabled and whatever the priorities"]
theorem rest_expands_every_listed {S : NState co β} (h : restAt base N waits role S = true)
    {T : NuTrans} (hT : T ∈ L) (hen : base.enabled S.b T.base = true) {d : Row}
    (hd : d ∈ T.rows) {b' : β} (hf : base.fire S.b T.base d = some b') {c : ℕ} {M' : NM co}
    (hM : M' ∈ nameSuccs co (role T) S.m d.places S.bound c) :
    ∃ S' : NState co β, (T.base.name, S') ∈ guardedSucc base N L waits role conflict c S ∧
      S'.b = b' ∧ S'.m = M' := by
  obtain ⟨S', hS', hr⟩ := mem_succ_of (role := role) hT hen hd hf hM
  refine ⟨S', ?_, hr⟩
  unfold guardedSucc
  rw [if_pos h]
  exact List.mem_append_right _ hS'

/-! ## Conflict priority -/

/-- **The priority premise survives.** `NuStepC` assumes of each firing that the prune does not
call it dominated. An executor that meets this over the whole net `N ++ L` meets it over `N`: the
guarded graph drops the listed pruners, so it asks less. -/
@[evidence cites "VER-026" "the NU-052 premise over the unlisted net follows from the premise over the whole net: leaving the listed transitions out as pruners only weakens what is assumed of the executor"]
theorem dominated_append_left {S : NState co β} {T : NuTrans}
    (h : dominated base (N ++ L) role S T = false) : dominated base N role S T = false := by
  unfold dominated at h ⊢
  rw [List.filter_append, List.any_append, Bool.or_eq_false_iff] at h
  exact h.1

/-- At rest no blocker dominates anything: a pruner must be enabled and `will_fire`, which is what
the guard rules out. So a listed transition is never pruned by a blocker where it may fire. -/
@[evidence cites "VER-026" "where the rest guard holds, the NU-052 prune over the unlisted transitions that block removes nothing, so not pruning a listed transition loses no reduction there"]
theorem rest_not_dominated {S : NState co β} (h : restAt base N waits role S = true)
    (T : NuTrans) : dominated base (blockers N waits) role S T = false := by
  by_contra hne
  rw [Bool.not_eq_false] at hne
  unfold dominated at hne
  obtain ⟨H, hH, hd⟩ := List.any_eq_true.mp hne
  obtain ⟨hHN, hen⟩ := List.mem_filter.mp hH
  simp only [Bool.and_eq_true] at hd
  have hwf : willFire co (role H) S.m S.bound = true := hd.1.2
  have hr := List.all_eq_true.mp h H hHN
  have hne' : nameEnabled (role H) S.m S.bound = true := by
    cases hrole : role H with
    | join _ _ => rw [hrole] at hwf; exact hwf
    | ordinary => rfl
    | mint => rfl
    | consume _ => rfl
  rw [hen, hne'] at hr
  exact absurd hr (by decide)

/-- What a successor is, names included. -/
theorem mem_succ_full {net : List NuTrans} {c : ℕ} {S : NState co β} {l : String}
    {s : NState co β} (h : (l, s) ∈ succ base net role conflict c S) :
    ∃ T ∈ net, base.enabled S.b T.base = true ∧ ∃ d ∈ T.rows,
      base.fire S.b T.base d = some s.b ∧
      s.m ∈ nameSuccs co (role T) S.m d.places S.bound c := by
  unfold succ at h
  obtain ⟨T, hTf, hT⟩ := List.mem_flatMap.mp h
  obtain ⟨hTn, hen⟩ := List.mem_filter.mp hTf
  refine ⟨T, hTn, hen, ?_⟩
  split at hT
  · exact absurd hT List.not_mem_nil
  obtain ⟨d, hd, hmem⟩ := List.mem_flatMap.mp hT
  refine ⟨d, hd, ?_⟩
  split at hmem
  · exact absurd hmem List.not_mem_nil
  · rename_i b' hf
    obtain ⟨M', -, he⟩ := List.mem_map.mp hmem
    rw [← (Prod.mk.inj he).2]
    exact ⟨hf, M'.2⟩

theorem mem_guardedSucc {c : ℕ} {S : NState co β} {ly : String × NState co β}
    (h : ly ∈ guardedSucc base N L waits role conflict c S) :
    ly ∈ succ base N role conflict c S ∨
      (restAt base N waits role S = true ∧ ly ∈ succ base L role false c S) := by
  unfold guardedSucc at h
  rcases List.mem_append.mp h with h | h
  · exact Or.inl h
  · split at h
    · exact Or.inr ⟨by assumption, h⟩
    · exact absurd h List.not_mem_nil

end Graph

/-! ## What a listed transition may write -/

/-- **The decline of s14**: a coloured place some listed transition writes, a drained forward
included. -/
def colouredByHost (col : PlaceId → Bool) (L : List NuTrans) : Option PlaceId :=
  (L.flatMap fun T => T.rows.flatMap Row.places).find? col

/-- Where the verifier does not decline, no listed transition writes a coloured place. -/
theorem colouredByHost_none {co : List PlaceId} {col : PlaceId → Bool}
    (hcol : ∀ p, col p = (idx co p).isSome) {L : List NuTrans} (h : colouredByHost col L = none) :
    ∀ T ∈ L, ∀ r ∈ T.rows, ∀ p ∈ r.places, idx co p = none := by
  intro T hT r hr p hp
  have := List.find?_eq_none.mp h p
    (List.mem_flatMap.mpr ⟨T, hT, List.mem_flatMap.mpr ⟨r, hr, hp⟩⟩)
  exact idx_none_of_col hcol (by simpa using this)

/-- **A listed transition is never a mint** once s14 holds: `classify` answers `Mint` only for a
transition that writes a coloured place, so neither the declaration nor a budget place, which is
what `declared` stands for, makes it one. -/
@[evidence cites "VER-026" "when no listed transition writes a coloured place, classify gives none the Mint role, also when it is declared a mint or takes from a budget place"]
theorem classifyS_listed_not_mint {col : PlaceId → Bool} {L : List NuTrans}
    (h : colouredByHost col L = none) {T : NuTrans} (hT : T ∈ L) (mode : Mode) (declared : Bool)
    (tw : List (PlaceId × TW)) : classifyS col mode declared tw T ≠ some Role.mint := by
  intro hS
  have h1 := classifyS_sub hS
  have hno : (T.rows.any fun r => r.places.any col) = false := by
    by_contra hne
    rw [Bool.not_eq_false] at hne
    obtain ⟨r, hr, hp⟩ := List.any_eq_true.mp hne
    obtain ⟨p, hp, hc⟩ := List.any_eq_true.mp hp
    exact List.find?_eq_none.mp h p
      (List.mem_flatMap.mpr ⟨T, hT, List.mem_flatMap.mpr ⟨r, hr, hp⟩⟩) hc
  unfold classifyT at h1
  cases hk : T.keys with
  | some ks =>
    rw [hk] at h1
    simp only at h1
    generalize (if mode = .extended then T.relays else []) = rel at h1
    split_ifs at h1
    obtain ⟨_, _, hc⟩ := Option.map_eq_some_iff.mp h1
    cases hc
  | none =>
    rw [hk] at h1
    simp only [hno] at h1
    split_ifs at h1
    all_goals first
      | contradiction
      | (split at h1 <;> first | cases h1 | (split at h1 <;> cases h1))

/-! ## The executor with its host -/

section Exec

variable (co : List PlaceId) (nameOf : Colour → ℕ) (N L : List NuTrans)
  (role : NuTrans → Role) (conflict : Bool) (opn : CMarking → Prop)

/-- **One step of the untimed executor with its host.** The host step is a `NuStepC` of the listed
net with the role `.ordinary`, whose contract is `True`, and without priorities: the host may write
any name and choose any enabled listed transition. -/
def RestStepC (m m' : CMarking) : Prop :=
  NuStepC co nameOf N role conflict m m' ∨
    (opn m ∧ NuStepC co nameOf L (fun _ => Role.ordinary) false m m')

variable {co nameOf N L role conflict opn} {waits : NuTrans → Bool}

/-- **Without a coloured output there is nothing to assume about the host's names**: every
contract holds of a firing that writes no name. -/
theorem host_step_contract (hout : ∀ T ∈ L, ∀ r ∈ T.rows, ∀ p ∈ r.places, idx co p = none)
    (hco : co.Nodup) {m m' : CMarking}
    (h : NuStepC co nameOf L (fun _ => Role.ordinary) false m m') :
    NuStepC co nameOf L role false m m' := by
  obtain ⟨T, hT, r, hr, hen, heff, ⟨n, hss, wr, h1, h2, h3, h4, h5, -, h7⟩, -⟩ := h
  have hwr : ∀ i, wr i = [] := fun i => by
    rw [← List.length_eq_zero_iff, h4 i]
    exact resolve_count_off (fun hp => by
      have := hout T hT r hr _ hp
      rw [idx_get hco] at this
      exact absurd this (by simp)) _
  refine ⟨T, hT, r, hr, hen, heff, ⟨n, hss, wr, h1, h2, h3, h4, h5, ?_, h7⟩,
    fun h => absurd h (by decide)⟩
  cases role T with
  | ordinary => trivial
  | join _ _ => trivial
  | mint =>
    exact ⟨nameBound co nameOf m, nameLayer_supp co nameOf m _ (Nat.le_refl _),
      fun i w hw => absurd hw (by rw [hwr i]; exact List.not_mem_nil)⟩
  | consume _ => exact fun i w hw => absurd hw (by rw [hwr i]; exact List.not_mem_nil)

/-- **The guard's name test is the executor's.** `nameEnabled` holds on the view of a marking
exactly when `select_match_name` accepts some name. The direction from the graph to the executor
needs `PosKeys`, which the builder enforces. -/
theorem nameEnabled_iff_selectable {T : NuTrans} {r : Role} (hfr : InFragment co T r)
    (hpos : PosKeys r) (m : CMarking) :
    nameEnabled r (view co nameOf m).m (view co nameOf m).bound = true ↔
      ∀ ks, T.keys = some ks → ∃ n, Selectable co T (nameLayer co nameOf m) n := by
  cases r with
  | ordinary => simp [nameEnabled, hfr.2.1]
  | mint => simp [nameEnabled, hfr.2.1]
  | consume _ => simp [nameEnabled, hfr.2.1]
  | join cin rel =>
    obtain ⟨-, ks, hks, hmem, -, hcin, -⟩ := hfr
    have hreq : ∀ pr ∈ cin, keyReq T pr.1 = pr.2 := fun pr hpr => by
      obtain ⟨-, s, hs, hc⟩ := hcin pr hpr
      exact keyReq_of T hs hc
    change (List.range (nameBound co nameOf m)).any (joinEnab co cin (nameLayer co nameOf m)) = true ↔ _
    rw [any_range_iff (joinEnab_live cin) (nameLayer_supp co nameOf m)]
    constructor
    · rintro ⟨n, hn⟩ _ _
      refine ⟨n, fun ks' hks' => ?_⟩
      rw [hks] at hks'
      cases hks'
      cases cin with
      | nil => simp [joinEnab] at hn
      | cons pr0 rest =>
        refine ⟨fun he => ?_, fun p hp => ?_⟩
        · have := (hmem pr0.1).mpr (by simp)
          rw [he] at this
          exact absurd this List.not_mem_nil
        · obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp ((hmem p).mp hp)
          simp only [joinEnab, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hn
          rw [hreq pr hpr]
          exact ⟨Nat.le_trans (hpos _ _ rfl pr hpr) (hn.2 pr hpr), hn.2 pr hpr⟩
    · intro h
      obtain ⟨n, hn⟩ := h ks hks
      obtain ⟨hne, hn⟩ := hn ks hks
      have hcne : cin ≠ [] := fun he => by
        obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil ks hne
        have := (hmem p).mp hp
        rw [he] at this
        simp at this
      refine ⟨n, ?_⟩
      rw [joinEnab_eq_all_of_pos hcne (hpos _ _ rfl), List.all_eq_true]
      intro pr hpr
      have := (hn pr.1 ((hmem pr.1).mpr (List.mem_map_of_mem hpr))).2
      rw [hreq pr hpr] at this
      exact decide_eq_true this

/-- **On the class of an executor marking the guard is the host premise**: it holds exactly when
the executor can fire no blocker. `PosKeys` and unguarded inputs are facts of every built net. -/
@[evidence cites "VER-026" "on the Route B class of an executor marking the rest guard holds exactly when the executor can fire no unlisted transition that blocks, a nu-join being fireable only with a name the runtime match accepts; environment-free"]
theorem restAt_iff_execQuiescent (hfr : ∀ T ∈ N, InFragment co T (role T))
    (hpos : ∀ T ∈ N, PosKeys (role T)) (hG : ∀ T ∈ N, GuardFree T.base)
    {S : NState co AMarking} {m : CMarking} (hS : keyOf S = keyOf (view co nameOf m)) :
    restAt untimedBase N waits role S = true ↔
      ExecQuiescent (co := co) (nameOf := nameOf) (net := blockers N waits) m := by
  rw [restAt_key hS]
  unfold restAt
  rw [List.all_eq_true]
  refine forall₂_congr fun T hT => ?_
  have hTN : T ∈ N := (List.mem_filter.mp hT).1
  have hb : untimedBase.enabled (view co nameOf m).b T.base = enabledC m T.base := by
    refine Bool.eq_iff_iff.mpr ⟨enabledC_of_enabledA (hG T hTN), fun h => ?_⟩
    exact (prop1_step_deposit m T.base [] (guardFree_consumeAll (hG T hTN)) h).1
  rw [hb, Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true,
    nameEnabled_iff_selectable (hfr T hTN) (hpos T hTN) m]
  rfl

/-- **Every step of the executor with its host is an edge of the guarded graph.** The unlisted
half is `name_step_simulates_exec` over `N`, which is where the priority premise of `NuStepC` is
used, over `N` alone. The listed half is the same theorem over `L` without priorities, and the
host premise is what opens the guard. -/
theorem rest_step_simulates_exec (hco : co.Nodup) (hfr : ∀ T ∈ N ++ L, InFragment co T (role T))
    (hpos : ∀ T ∈ N, PosKeys (role T)) (hG : ∀ T ∈ N ++ L, GuardFree T.base)
    (hout : ∀ T ∈ L, ∀ r ∈ T.rows, ∀ p ∈ r.places, idx co p = none)
    (hopn : ∀ m, opn m →
      ExecQuiescent (co := co) (nameOf := nameOf) (net := blockers N waits) m)
    {S : NState co AMarking} {m m' : CMarking} (hS : keyOf S = keyOf (view co nameOf m))
    (h : RestStepC co nameOf N L role conflict opn m m') :
    ∃ l S', (l, S') ∈ guardedSucc untimedBase N L waits role conflict S.bound S ∧
      keyOf S' = keyOf (view co nameOf m') := by
  have hfN := fun T hT => hfr T (List.mem_append_left L hT)
  have hGN := fun T hT => hG T (List.mem_append_left L hT)
  rcases h with h | ⟨ho, h⟩
  · obtain ⟨l, S', hm, hk⟩ := name_step_simulates_exec hco hfN hGN hS h
    exact ⟨l, S', List.mem_append_left _ hm, hk⟩
  · obtain ⟨l, S', hm, hk⟩ := name_step_simulates_exec hco
      (fun T hT => hfr T (List.mem_append_right N hT))
      (fun T hT => hG T (List.mem_append_right N hT)) hS (host_step_contract hout hco h)
    refine ⟨l, S', List.mem_append_right _ ?_, hk⟩
    rw [if_pos ((restAt_iff_execQuiescent hfN hpos hGN hS).mpr (hopn m ho))]
    exact hm

/-- **The guarded Route B graph covers every run of a host that keeps the premise.** Every marking
the untimed executor with its host reaches has a class with its key in the guarded graph.

Hypotheses a real net or host could violate: `hopn`, the host premise, which the verifier cannot
check; `hout`, no listed transition writes a coloured place (the verifier declines otherwise,
`colouredByHost`); `hfr`, `hG`, `hpos`, what `classify` and the builders establish; and, inside
`NuStepC`, one total name projection `nameOf`, the action contracts of the unlisted transitions
and, when `conflict` is set, their priority premise: an executor that fires an unlisted transition
the [NU-052] prune calls dominated is not covered. Untimed, atomic firings, no injection beside
the steps of the `Arrivals` closure in `N`. -/
@[evidence cites "VER-026" "on Route B, untimed, every marking the executor reaches with a host that fires a listed transition only where no unlisted transition is enabled, a nu-join only with an eligible name, has a class in the guarded graph; atomic firings, no injection beside the arrival steps, arrival steps never block, every transition in the Route B fragment, no listed transition writes a coloured place (the coloured-output rule declines such a net), the host may write any uncoloured token; built into the executor step, not proved: the action contracts and, under CONFLICT, the NU-052 priority premise of the unlisted transitions, and one total name projection"]
theorem rest_reach_simulated (hco : co.Nodup) (hfr : ∀ T ∈ N ++ L, InFragment co T (role T))
    (hpos : ∀ T ∈ N, PosKeys (role T)) (hG : ∀ T ∈ N ++ L, GuardFree T.base)
    (hout : ∀ T ∈ L, ∀ r ∈ T.rows, ∀ p ∈ r.places, idx co p = none)
    (hopn : ∀ m, opn m →
      ExecQuiescent (co := co) (nameOf := nameOf) (net := blockers N waits) m)
    {S0 : NState co AMarking} {m0 m : CMarking} (h0 : keyOf S0 = keyOf (view co nameOf m0))
    (h : Relation.ReflTransGen (RestStepC co nameOf N L role conflict opn) m0 m) :
    ∃ S, Explorer.Reach (guardedB untimedBase N L waits role conflict) S0 S ∧
      keyOf S = keyOf (view co nameOf m) := by
  induction h with
  | refl => exact ⟨S0, Explorer.Reach.init, h0⟩
  | tail _ hs ih =>
    obtain ⟨S, hR, hk⟩ := ih
    obtain ⟨l, S', hmem, hk'⟩ := rest_step_simulates_exec hco hfr hpos hG hout hopn hk hs
    exact ⟨S', Explorer.Reach.step (E := guardedB untimedBase N L waits role conflict) hR le_rfl
      hmem, hk'⟩

/-- **A safety `Proven` of the guarded graph holds for the executor with its host**, for any class
predicate that reads the name layer only through the key. The hypotheses are those of
`rest_reach_simulated`, the host premise `hopn` first among them, and coloured places that start
empty (`hempty`), which Route B requires of every net. Its limits carry over: firings are atomic, so
a marking the executor passes through while an action is in flight is not covered, and nothing is
injected beside the steps of the `Arrivals` closure in `N`. -/
@[evidence cites "VER-026" "a safety Proven of a closed guarded Route B graph holds at every marking the untimed executor reaches with a host that fires a listed transition only where no unlisted transition is enabled, a nu-join only with an eligible name, for properties of counts and of name alignment; atomic firings, no injection beside the arrival steps, coloured places initially empty, every transition in the Route B fragment, no listed transition writes a coloured place (the coloured-output rule declines such a net); built into the executor step, not proved: the action contracts and, under CONFLICT, the NU-052 priority premise of the unlisted transitions, and one total name projection"]
theorem rest_routeB_safety_sound (hco : co.Nodup)
    (hfr : ∀ T ∈ N ++ L, InFragment co T (role T)) (hpos : ∀ T ∈ N, PosKeys (role T))
    (hG : ∀ T ∈ N ++ L, GuardFree T.base)
    (hout : ∀ T ∈ L, ∀ r ∈ T.rows, ∀ p ∈ r.places, idx co p = none)
    (hopn : ∀ m, opn m →
      ExecQuiescent (co := co) (nameOf := nameOf) (net := blockers N waits) m)
    {bad : NState co AMarking → Bool} (hbad : ∀ a b, keyOf a = keyOf b → bad a = bad b)
    {maxClasses : ℕ} {cut : ℕ → Bool} {stopBad : NState co AMarking → Bool} {stopAt : Bool}
    {fuel : ℕ} {m0 : CMarking} (hempty : ∀ i : Fin co.length, m0 co[i.1] = [])
    (hP : Decide.verdict (guardedB untimedBase N L waits role conflict)
      (Decide.build (guardedB untimedBase N L waits role conflict) maxClasses cut stopBad stopAt
        fuel (initState co (alpha m0))) (.safety bad) = .proven)
    {m : CMarking}
    (hR : Relation.ReflTransGen (RestStepC co nameOf N L role conflict opn) m0 m) :
    bad (view co nameOf m) = false := by
  obtain ⟨S, hS, hk⟩ := rest_reach_simulated hco hfr hpos hG hout hopn (init_key hempty) hR
  have := Decide.complete_proven_safety (guardedB_equivariant (co := co)) hbad hP S hS
  rwa [hbad _ _ hk] at this

/-- **A quiescence `Proven` of the guarded graph holds for the executor with its host.** The
executor rests at a marking when every transition it can fire, listed ones included, is reapable
([TIME-013]); a marking that enables a listed transition is no rest, as the listed transitions are
`immediate` and so never in `reap`. Hypotheses and limits as in `rest_routeB_safety_sound`, with
`PosKeys` for the listed transitions too. -/
@[evidence cites "VER-026" "a quiescence Proven of a closed guarded Route B graph holds at every marking the untimed executor reaches and rests at with a host that fires a listed transition only where no unlisted transition is enabled, a nu-join only with an eligible name, rest meaning that no transition, listed or not, can fire unless it is reapable; atomic firings, no injection beside the arrival steps, coloured places initially empty, every transition in the Route B fragment, no listed transition writes a coloured place (the coloured-output rule declines such a net); built into the executor step, not proved: the action contracts and, under CONFLICT, the NU-052 priority premise of the unlisted transitions, and one total name projection"]
theorem rest_routeB_quiescence_sound (hco : co.Nodup)
    (hfr : ∀ T ∈ N ++ L, InFragment co T (role T)) (hpos : ∀ T ∈ N ++ L, PosKeys (role T))
    (hG : ∀ T ∈ N ++ L, GuardFree T.base)
    (hout : ∀ T ∈ L, ∀ r ∈ T.rows, ∀ p ∈ r.places, idx co p = none)
    (hopn : ∀ m, opn m →
      ExecQuiescent (co := co) (nameOf := nameOf) (net := blockers N waits) m)
    {bad : NState co AMarking → Bool} (hbad : ∀ a b, keyOf a = keyOf b → bad a = bad b)
    {reap : String → Bool} {maxClasses : ℕ} {cut : ℕ → Bool}
    {stopBad : NState co AMarking → Bool} {stopAt : Bool} {fuel : ℕ} {m0 : CMarking}
    (hempty : ∀ i : Fin co.length, m0 co[i.1] = [])
    (hP : Decide.verdict (guardedB untimedBase N L waits role conflict)
      (Decide.build (guardedB untimedBase N L waits role conflict) maxClasses cut stopBad stopAt
        fuel (initState co (alpha m0))) (.quiescence bad reap) = .proven)
    {m : CMarking}
    (hR : Relation.ReflTransGen (RestStepC co nameOf N L role conflict opn) m0 m)
    (hrest : ExecRests (co := co) (nameOf := nameOf) (net := N ++ L) reap m) :
    bad (view co nameOf m) = false := by
  have hl : ∀ T ∈ N, T ∈ N ++ L := fun _ h => List.mem_append_left L h
  have hr : ∀ T ∈ L, T ∈ N ++ L := fun _ h => List.mem_append_right N h
  obtain ⟨S, hS, hk⟩ := rest_reach_simulated hco hfr (fun T h => hpos T (hl T h)) hG hout hopn
    (init_key hempty) hR
  have hsucc : ∀ ly ∈ guardedSucc untimedBase N L waits role conflict S.bound S,
      reap ly.1 = true := by
    intro ly hly
    rcases mem_guardedSucc hly with h | ⟨-, h⟩
    · exact exec_rests_succ_reap (fun T h => hfr T (hl T h)) (fun T h => hpos T (hl T h))
        (fun T h => hG T (hl T h)) hk (fun T h => hrest T (hl T h)) S.bound ly h
    · exact exec_rests_succ_reap (fun T h => hfr T (hr T h)) (fun T h => hpos T (hr T h))
        (fun T h => hG T (hr T h)) hk (fun T h => hrest T (hr T h)) S.bound ly h
  have := Decide.complete_proven_quiescence (guardedB_equivariant (co := co)) hbad hP S hS
    ⟨S.bound, Nat.le_refl _, hsucc⟩
  rwa [hbad _ _ hk] at this

/-- An enabled transition that is no join has a name successor on every branch. -/
theorem nameSuccs_ne_nil (hco : co.Nodup) {T : NuTrans} {r : Role} (hfr : InFragment co T r)
    (hk : T.keys = none) {m : CMarking} (hen : enabledA (alpha m) T.base = true) (d : Deposit)
    (c : ℕ) : ∃ M', M' ∈ nameSuccs co r (nameLayer co nameOf m) d (nameBound co nameOf m) c := by
  cases r with
  | ordinary => exact ⟨_, List.mem_singleton_self _⟩
  | mint => exact ⟨_, List.mem_singleton_self _⟩
  | join _ _ =>
    obtain ⟨-, ks, hks, -⟩ := hfr
    rw [hk] at hks; cases hks
  | consume inp =>
    obtain ⟨-, -, s, hs, hsp, hc⟩ := hfr
    obtain ⟨hsin, hsc⟩ := List.mem_filter.mp (hs ▸ List.mem_singleton_self s)
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hsc
    have hreq : s.card.required = 1 := by
      rcases hc with ⟨h, -⟩ | h <;> rw [h] <;> rfl
    simp only [enabledA, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hen
    have h1 := hen.1.1 s hsin
    rw [hreq] at h1
    obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)
    have hres : resident co inp (nameLayer co nameOf m) (nameOf x) = true := by
      unfold resident
      rw [← hsp, ← get_of_idx hi, cnt_get hco]
      simp only [bne_iff_ne, ne_eq, nameLayer, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      rw [get_of_idx hi]
      exact fun h => h x hx (by simp)
    obtain ⟨u, hu, -⟩ := (dsig_transversal (M := nameLayer co nameOf m)
      (E := resident co inp (nameLayer co nameOf m)) (B := nameBound co nameOf m)
      (fun s hs => lt_of_live (nameLayer_supp co nameOf m) (resident_live inp _ s hs))).cover _
        hres
    exact ⟨_, List.mem_map_of_mem hu⟩

/-- **A marking that enables a listed transition is not quiescent**: where the executor can fire
no blocker, the class has an edge labelled with the listed transition. Where it can fire one, the
marking is not at rest and [NU-052] decides which edge the class has. -/
@[evidence cites "VER-026" "on Route B a class whose marking enables a listed transition and no unlisted one has an edge of that listed transition, so it does not count as quiescent; the transition is no nu-join"]
theorem listed_enabled_has_succ (hco : co.Nodup)
    (hfr : ∀ T ∈ N, InFragment co T (role T)) (hpos : ∀ T ∈ N, PosKeys (role T))
    (hG : ∀ T ∈ N, GuardFree T.base) {m : CMarking}
    (hq : ExecQuiescent (co := co) (nameOf := nameOf) (net := blockers N waits) m)
    {T : NuTrans} (hT : T ∈ L) (hTf : InFragment co T (role T)) (hTk : T.keys = none)
    (hTr : T.rows ≠ []) (hen : enabledA (alpha m) T.base = true) (c : ℕ) :
    ∃ S', (T.base.name, S') ∈
      guardedSucc untimedBase N L waits role conflict c (view co nameOf m) := by
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hTr
  obtain ⟨M', hM'⟩ := nameSuccs_ne_nil (nameOf := nameOf) hco hTf hTk hen d.places c
  obtain ⟨S', hS', -⟩ := rest_expands_every_listed (base := untimedBase) (N := N) (L := L)
    (conflict := conflict) (S := view co nameOf m)
    ((restAt_iff_execQuiescent hfr hpos hG rfl).mpr hq) hT hen hd rfl hM'
  exact ⟨S', hS'⟩

end Exec

/-! ## Environment places -/

section Env

variable {co : List PlaceId} {N : List NuTrans} {role : NuTrans → Role} {waits : NuTrans → Bool}

/-- **The decline of s15**: an environment place some blocker takes from, reads or inhibits. -/
def envFedBlocker (envs : List PlaceId) (B : List NuTrans) : Option PlaceId :=
  envs.find? fun p => B.any fun T =>
    T.base.inputs.any (fun s => s.place == p) || T.base.reads.contains p
      || T.base.inhibitors.contains p

/-- Off the environment places, `AlwaysAvailable` changes no enablement and no environment count
is read. -/
theorem envBase_enabled_eq {envs : List PlaceId} {a a' : AMarking} {t : Transition}
    (hi : ∀ s ∈ t.inputs, s.place ∉ envs) (hr : ∀ p ∈ t.reads, p ∉ envs)
    (hh : ∀ p ∈ t.inhibitors, p ∉ envs) (hag : ∀ p, p ∉ envs → a p = a' p) :
    (envBase envs).enabled a t = enabledA a' t := by
  apply Bool.eq_iff_iff.mpr
  simp only [envBase, enabledA, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, List.contains_iff_mem, beq_iff_eq]
  refine and_congr (and_congr (forall₂_congr fun s hs => ?_) (forall₂_congr fun p hp => ?_))
    (forall₂_congr fun p hp => ?_)
  · rw [hag _ (hi s hs)]; exact or_iff_right (hi s hs)
  · rw [hag p (hh p hp)]
  · rw [hag p (hr p hp)]; exact or_iff_right (hr p hp)

/-- **With the decline the guard is exact under `AlwaysAvailable`.** Take a class whose counts
agree with the executor's outside the environment places and whose name layer has the executor's
key. When no blocker takes from, reads or inhibits an environment place, the guard holds there
exactly when the executor can fire no blocker, whatever tokens the environment has put in.
`Bounded(k)` is the same to Route B, which counts no such token. This is about the guard only. The
theorem that the graph covers a run with injections is not proved (see the module header). -/
@[evidence cites "VER-026" "when no unlisted transition has an input, read or inhibitor arc on an environment place, the rest guard of Route B under AlwaysAvailable agrees with the executor for every number of environment tokens; the guard only, not coverage of runs with injections"]
theorem env_restAt_of_exec {nameOf : Colour → ℕ} {envs : List PlaceId}
    (henv : envFedBlocker envs (blockers N waits) = none)
    (hfr : ∀ T ∈ N, InFragment co T (role T)) (hpos : ∀ T ∈ N, PosKeys (role T))
    (hG : ∀ T ∈ N, GuardFree T.base) {S : NState co AMarking} {m : CMarking}
    (hb : ∀ p, p ∉ envs → S.b p = alpha m p)
    (hm : canonicalKey S.m = canonicalKey (nameLayer co nameOf m)) :
    restAt (envBase envs) N waits role S = true ↔
      ExecQuiescent (co := co) (nameOf := nameOf) (net := blockers N waits) m := by
  rw [← restAt_iff_execQuiescent hfr hpos hG (S := view co nameOf m) rfl]
  rw [restAt_congr (base' := untimedBase) (S' := view co nameOf m) (fun T hT => ?_) hm]
  have hno : ∀ p ∈ envs, ¬ (T.base.inputs.any (fun s => s.place == p) || T.base.reads.contains p
      || T.base.inhibitors.contains p) = true := fun p hp h =>
    List.find?_eq_none.mp henv p hp (List.any_eq_true.mpr ⟨T, hT, h⟩)
  refine envBase_enabled_eq (fun s hs he => hno _ he ?_) (fun p hp he => hno _ he ?_)
    (fun p hp he => hno _ he ?_) hb
  · simp only [Bool.or_eq_true, List.any_eq_true]
    exact Or.inl (Or.inl ⟨s, hs, by simp⟩)
  · rw [List.contains_iff_mem.mpr hp]; simp
  · rw [List.contains_iff_mem.mpr hp]; simp

end Env

/-! ## Witnesses -/

/-- An ordinary transition with one-token inputs and one branch outcome. -/
def tr (name : String) (ins : List PlaceId) (out : Deposit) (prio : Int := 0) : NuTrans where
  base := { name, inputs := ins.map inOne, inhibitors := [], reads := [], resets := [],
            priority := prio }
  rows := [⟨out, []⟩]
  keys := none
  relays := []

/-! ### A join without a name does not block -/

namespace Nameless

/-- The host step `next : 5 → 6`. -/
def next : NuTrans := tr "next" [5] [6]

/-- Name `0` in `A`, name `1` in `B`, one token in `5`. -/
def m : CMarking := fun p => if p = 0 then [0] else if p = 1 then [1] else if p = 5 then [0] else []

def role (T : NuTrans) : Role :=
  if T.base.name = "J" then .join [(0, 1), (1, 1)] [] else .ordinary

/-- **A join that holds two different names does not block.** `J : A, B → OUT` is enabled by its
counts and has no eligible name; the only edge of the class is the listed `next`. A guard that
read counts would leave the class without a successor, a stall the executor does not have. -/
@[evidence cites "VER-026" "a nu-join whose inputs hold tokens of two different names does not hold back a listed transition on Route B, though its counts enable it"]
theorem nameless_join_does_not_block :
    untimedBase.enabled (view WF.co id m).b WF.tJ.base = true ∧
    restAt untimedBase [WF.tJ] (fun _ => false) role (view WF.co id m) = true ∧
    (guardedSucc untimedBase [WF.tJ] [next] (fun _ => false) role true (view WF.co id m).bound
      (view WF.co id m)).map Prod.fst = ["next"] := by
  decide

end Nameless

/-! ### Conflict priority must not see the listed transitions -/

namespace Prune

/-- Two listed transitions and an unlisted one compete for place `0`. `H` has the highest
priority. `D` also needs place `3`. -/
def tH : NuTrans := tr "H" [0] [1] 10
def tK : NuTrans := tr "K" [0] [2]
def tD : NuTrans := tr "D" [0, 3] [4]

/-- What a build would do that computes the prune over the whole net and then drops the listed
firings the guard forbids. -/
def wholePrune (c : ℕ) (S : NState [] AMarking) : List (String × NState [] AMarking) :=
  (succ untimedBase [tD, tH, tK] (fun _ => .ordinary) true c S).filter fun ly =>
    ly.1 == "D" || restAt untimedBase [tD] (fun _ => false) (fun _ => .ordinary) S

/-- One token in `0`, and one in `3` when `busy`. -/
def S (busy : Bool) : NState [] AMarking :=
  initState [] fun p => if p = 0 then 1 else if p = 3 && busy then 1 else 0

/-- **Both halves of s16 are needed.** Busy: `H` may not fire while `D` is enabled, and if it also
pruned `D` the class would have no successor, a false rest. At rest: the host may take `K`, and if
`H` pruned it that firing would be lost. The guarded step has every edge. No place is coloured, as
the names play no part. -/
@[evidence cites "VER-026" "if the NU-052 prune saw the listed transitions, a listed one would prune the only unlisted firing it must wait for and give a false rest, and would hide another listed transition the host may take; the guarded step keeps both edges"]
theorem prune_with_listed_loses :
    (wholePrune 0 (S true)).map Prod.fst = [] ∧
    (guardedSucc untimedBase [tD] [tH, tK] (fun _ => false) (fun _ => .ordinary) true 0
      (S true)).map Prod.fst = ["D"] ∧
    (wholePrune 0 (S false)).map Prod.fst = ["H"] ∧
    (guardedSucc untimedBase [tD] [tH, tK] (fun _ => false) (fun _ => .ordinary) true 0
      (S false)).map Prod.fst = ["H", "K"] := by
  decide

end Prune

/-! ### A name of the host read as fresh -/

namespace Fresh

/-- Coloured `A = 0`, `B = 1`; the host's sources `2` and `3`; the join's output `OUT = 4`. -/
def co : List PlaceId := [0, 1]

/-- The two host steps, each bringing one named token in. -/
def hA : NuTrans := tr "hA" [2] [0]
def hB : NuTrans := tr "hB" [3] [1]

/-- The unlisted join `J : A, B → OUT`. -/
def tJ : NuTrans := { tr "J" [0, 1] [4] with keys := some [0, 1] }

/-- The reading s13 forbids: a host step is a `Mint`. -/
def role (T : NuTrans) : Role :=
  if T.base.name = "J" then .join [(0, 1), (1, 1)] [] else .mint

def m0 : CMarking := fun p => if p = 2 then [0] else if p = 3 then [0] else []
def m1 : CMarking := fun p => if p = 0 then [0] else if p = 3 then [0] else []
def m2 : CMarking := fun p => if p = 0 then [0] else if p = 1 then [0] else []
def m3 : CMarking := fun p => if p = 4 then [0] else []

/-- The host steps only where the join has no eligible name: here, where `B` is empty. -/
def opn (m : CMarking) : Prop := m = m0 ∨ m = m1

theorem inFragment : ∀ T ∈ [tJ] ++ [hA, hB], InFragment co T (role T) := by
  intro T hT
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hT
  rcases hT with rfl | rfl | rfl
  · refine ⟨⟨by decide, by decide, by decide⟩, [0, 1], rfl, fun p => by simp, by decide,
      ?_, by decide, by decide, by decide⟩
    intro pr hpr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpr
    rcases hpr with rfl | rfl
    · exact ⟨by decide, inOne 0, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨by decide, inOne 1, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨⟨by decide, by decide, by decide⟩, rfl, by decide⟩
  · exact ⟨⟨by decide, by decide, by decide⟩, rfl, by decide⟩

theorem premise : ∀ m, opn m →
    ExecQuiescent (co := co) (nameOf := id) (net := blockers [tJ] fun _ => false) m := by
  intro m hm T hT hen
  have : T = tJ := by simpa [blockers] using hT
  subst this
  rcases hm with rfl | rfl <;> exact absurd hen.1 (by decide)

/-- A marking that holds only name `0` in the coloured places. -/
theorem zero_layer {m : CMarking} (h0 : ∀ i : Fin co.length, ∀ c ∈ m co[i.1], c = 0) (u : ℕ)
    (i : Fin co.length) :
    nameLayer co id m u i = if u = 0 then (m co[i.1]).length else 0 := by
  unfold nameLayer
  split
  · rename_i hu
    subst hu
    rw [List.filter_eq_self.mpr fun c hc => by simp [h0 i c hc]]
  · rename_i hu
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro c hc
    simp [h0 i c hc, Ne.symm hu]

theorem step_A : NuStepC co id [hA, hB] (fun _ => Role.ordinary) false m0 m1 := by
  refine ⟨hA, by simp, ⟨[0], []⟩, by simp [hA, tr], by decide, ?_, ?_, fun h => by cases h⟩
  · funext p
    rcases p with _ | _ | _ | _ | p <;>
      simp [alpha, alphaFireC, m0, m1, consumedAt, specAt, hA, tr, inOne, consumeCount,
        Card.consumesAll, Card.required, Row.resolve]
  · refine ⟨0, [[0]], fun i => if i.1 = 0 then [0] else [], fun h => by simp [hA, tr] at h, ?_, ?_,
      ?_, fun h => by simp [hA, tr] at h, trivial, ?_⟩
    · exact List.Forall₂.cons (by simp [SpecTakes, isKey, hA, tr, inOne, Card.consumesAll,
        Card.required]) List.Forall₂.nil
    · intro i u
      fin_cases i <;> simp [rmvList, inOne, hA, tr, co]
    · intro i; fin_cases i <;> decide
    · funext u i
      rw [zero_layer (by decide), zero_layer (by decide)]
      fin_cases i <;> rcases eq_or_ne u 0 with rfl | hu <;>
        first
        | (simp [rmvList, m0, m1, inOne, hA, tr, co]; done)
        | simp [rmvList, inOne, hA, tr, co, hu, Ne.symm hu]

theorem step_B : NuStepC co id [hA, hB] (fun _ => Role.ordinary) false m1 m2 := by
  refine ⟨hB, by simp, ⟨[1], []⟩, by simp [hB, tr], by decide, ?_, ?_, fun h => by cases h⟩
  · funext p
    rcases p with _ | _ | _ | _ | p <;>
      simp [alpha, alphaFireC, m1, m2, consumedAt, specAt, hB, tr, inOne, consumeCount,
        Card.consumesAll, Card.required, Row.resolve]
  · refine ⟨0, [[0]], fun i => if i.1 = 1 then [0] else [], fun h => by simp [hB, tr] at h, ?_, ?_,
      ?_, fun h => by simp [hB, tr] at h, trivial, ?_⟩
    · exact List.Forall₂.cons (by simp [SpecTakes, isKey, hB, tr, inOne, Card.consumesAll,
        Card.required]) List.Forall₂.nil
    · intro i u
      fin_cases i <;> simp [rmvList, inOne, hB, tr, co]
    · intro i; fin_cases i <;> decide
    · funext u i
      rw [zero_layer (by decide), zero_layer (by decide)]
      fin_cases i <;> rcases eq_or_ne u 0 with rfl | hu <;>
        first
        | (simp [rmvList, m1, m2, inOne, hB, tr, co]; done)
        | simp [rmvList, inOne, hB, tr, co, hu, Ne.symm hu]

theorem step_J : NuStepC co id [tJ] role false m2 m3 := by
  refine ⟨tJ, by simp, ⟨[4], []⟩, by simp [tJ, tr], by decide, ?_, ?_, fun h => by cases h⟩
  · funext p
    rcases p with _ | _ | _ | _ | _ | p <;>
      simp [alpha, alphaFireC, m2, m3, consumedAt, specAt, tJ, tr, inOne, consumeCount,
        Card.consumesAll, Card.required, Row.resolve]
  · refine ⟨0, [[0], [0]], fun _ => [], ?_, ?_, ?_, ?_, ?_, trivial, ?_⟩
    · intro _ ks hks
      cases hks
      refine ⟨by simp, fun p hp => ?_⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl <;> exact ⟨by decide, by decide⟩
    · exact List.Forall₂.cons (by simp [SpecTakes, isKey, tJ, tr, inOne, Card.consumesAll,
        Card.required]) (List.Forall₂.cons (by simp [SpecTakes, isKey, tJ, tr, inOne,
          Card.consumesAll, Card.required]) List.Forall₂.nil)
    · intro i u
      rw [zero_layer (by decide)]
      fin_cases i <;> rcases eq_or_ne u 0 with rfl | hu <;>
        first
        | (simp [rmvList, m2, inOne, tJ, tr, co]; done)
        | simp [rmvList, inOne, tJ, tr, co, hu, Ne.symm hu]
    · intro i; fin_cases i <;> decide
    · intro _ i hi; simp [tJ, tr] at hi
    · funext u i
      rw [zero_layer (by decide), zero_layer (by decide)]
      fin_cases i <;> rcases eq_or_ne u 0 with rfl | hu <;>
        first
        | (simp [rmvList, m2, m3, inOne, tJ, tr, co]; done)
        | simp [rmvList, inOne, tJ, tr, co, hu, Ne.symm hu]

/-- The executor with its host marks `OUT`: the host brings name `0` twice. -/
theorem exec_joins :
    Relation.ReflTransGen (RestStepC co id [tJ] [hA, hB] role false opn) m0 m3 :=
  .tail (.tail (.tail .refl (Or.inr ⟨Or.inl rfl, step_A⟩)) (Or.inr ⟨Or.inr rfl, step_B⟩))
    (Or.inl step_J)

/-- With the mint reading no class has one name in both `A` and `B`. -/
def Apart (S : NState co AMarking) : Prop :=
  S.b 4 = 0 ∧ ∀ s, cnt co S.m s 0 = 0 ∨ cnt co S.m s 1 = 0

theorem apart_mint {S s : NState co AMarking} {c : ℕ} (hc : S.bound ≤ c) (h : Apart S)
    {q : PlaceId} (hq : q = 0 ∨ q = 1) (hm : s.m = mintStep co (colOut co [q]) c S.m) (u : ℕ) :
    cnt co s.m u 0 = 0 ∨ cnt co s.m u 1 = 0 := by
  have hL : colOut co [q] = [q] := by rcases hq with rfl | rfl <;> decide
  have hval : ∀ i : Fin co.length, cnt co s.m u co[i.1] =
      cnt co S.m u co[i.1] + if u = c ∧ co[i.1] ∈ [q] then 1 else 0 := fun i => by
    rw [cnt_get (by decide), cnt_get (by decide), hm]
    unfold mintStep
    rw [hL]
    exact foldl_add_apply (by decide) c [q] (by simp) S.m u i
  have h0 := hval ⟨0, by decide⟩
  have h1 := hval ⟨1, by decide⟩
  change cnt co s.m u 0 = cnt co S.m u 0 + if u = c ∧ (0 : PlaceId) ∈ [q] then 1 else 0 at h0
  change cnt co s.m u 1 = cnt co S.m u 1 + if u = c ∧ (1 : PlaceId) ∈ [q] then 1 else 0 at h1
  by_cases hu : u = c
  · have hf : ∀ i : Fin co.length, cnt co S.m u co[i.1] = 0 := fun i => by
      rw [cnt_get (by decide)]; exact S.supp u (by omega) i
    have f0 : cnt co S.m u 0 = 0 := hf ⟨0, by decide⟩
    have f1 : cnt co S.m u 1 = 0 := hf ⟨1, by decide⟩
    rcases hq with rfl | rfl
    · right; rw [h1, f1]; simp
    · left; rw [h0, f0]; simp
  · rw [h0, h1]
    simpa [hu] using h.2 u

/-- The guarded graph with the mint reading never marks `OUT`. -/
theorem graph_never_joins {S : NState co AMarking}
    (h : Explorer.Reach (guardedB untimedBase [tJ] [hA, hB] (fun _ => false) role false)
      (initState co (alpha m0)) S) : Apart S := by
  induction h with
  | init =>
    refine ⟨rfl, fun s => Or.inl ?_⟩
    exact cnt_get (co := co) (by decide) _ s ⟨0, by decide⟩
  | @step a c l s _ hb hmem ih =>
    rcases mem_guardedSucc hmem with h | ⟨-, h⟩
    · obtain ⟨T, hT, -, d, hd, -, hm⟩ := mem_succ_full h
      have hT : T = tJ := by simpa using hT
      subst hT
      obtain ⟨x, hx, -⟩ := List.mem_map.mp hm
      have hj := (mem_dsig_range hx).2
      simp only [joinEnab, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        decide_eq_true_eq] at hj
      rcases ih.2 x with h0 | h1 <;> omega
    · obtain ⟨T, hT, -, d, hd, hf, hm⟩ := mem_succ_full h
      have hf' := Option.some.inj hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
      rcases hT with rfl | rfl
      · have hd : d = ⟨[0], []⟩ := by simpa [hA, tr] using hd
        subst hd
        refine ⟨?_, apart_mint hb ih (Or.inl rfl) (List.mem_singleton.mp hm)⟩
        rw [← hf']
        simp [fireAD, hA, tr, inOne, consumeAllAt, specAt, pre, Row.resolve, ih.1]
      · have hd : d = ⟨[1], []⟩ := by simpa [hB, tr] using hd
        subst hd
        refine ⟨?_, apart_mint hb ih (Or.inr rfl) (List.mem_singleton.mp hm)⟩
        rw [← hf']
        simp [fireAD, hB, tr, inOne, consumeAllAt, specAt, pre, Row.resolve, ih.1]

/-- **Reading a host's name as fresh loses a reachable join.** Two host steps bring in name `0`,
one into `A`, one into `B`, and the unlisted `J` joins them. Every fragment premise and the host
premise hold. With the listed transitions read as mints no class of the guarded graph marks `OUT`,
so `Unreachable(OUT)` would be `Proven`. The s14 rule declines the net, naming `A`. -/
@[evidence cites "VER-026" "two host steps that bring in one name let the executor fire a join that the guarded Route B graph never fires when it reads the listed transitions as mints, with every other premise met; the coloured-output rule declines the net"]
theorem fresh_host_name_loses_join :
    (∀ T ∈ [tJ] ++ [hA, hB], InFragment co T (role T)) ∧
    (∀ m, opn m →
      ExecQuiescent (co := co) (nameOf := id) (net := blockers [tJ] fun _ => false) m) ∧
    (∃ m, Relation.ReflTransGen (RestStepC co id [tJ] [hA, hB] role false opn) m0 m ∧
      alpha m 4 = 1) ∧
    (∀ S, Explorer.Reach (guardedB untimedBase [tJ] [hA, hB] (fun _ => false) role false)
      (initState co (alpha m0)) S → S.b 4 = 0) ∧
    colouredByHost (fun p => co.contains p) [hA, hB] = some 0 :=
  ⟨inFragment, premise, ⟨m3, exec_joins, rfl⟩, fun _ h => (graph_never_joins h).1, by decide⟩

end Fresh

/-! ### An environment-fed transition read as always enabled -/

namespace EnvFed

/-- The unlisted `T : E → P` with `E = 2` an environment place, an idle ν-join, and the listed
`next : 5 → 6`. -/
def next : NuTrans := Nameless.next

def m : CMarking := fun p => if p = 5 then [0] else []
def m' : CMarking := fun p => if p = 6 then [0] else []

theorem host_step : NuStepC Ignore.co id [next] (fun _ => Role.ordinary) false m m' := by
  refine ⟨next, by simp, ⟨[6], []⟩, by simp [next, Nameless.next, tr], by decide, ?_, ?_,
    fun h => by cases h⟩
  · funext p
    rcases p with _ | _ | _ | _ | _ | _ | _ | p <;>
      simp [alpha, alphaFireC, m, m', consumedAt, specAt, next, Nameless.next, tr, inOne,
        consumeCount, Card.consumesAll, Card.required, Row.resolve]
  · refine ⟨0, [[0]], fun _ => [], fun h => by simp [next, Nameless.next, tr] at h, ?_, ?_, ?_,
      fun h => by simp [next, Nameless.next, tr] at h, trivial, ?_⟩
    · exact List.Forall₂.cons (by simp [SpecTakes, isKey, next, Nameless.next, tr, inOne,
        Card.consumesAll, Card.required]) List.Forall₂.nil
    · intro i u
      fin_cases i <;> simp [rmvList, inOne, next, Nameless.next, tr, Ignore.co]
    · intro i; fin_cases i <;> decide
    · funext u i
      fin_cases i <;> simp [rmvList, nameLayer, m, m', inOne, next, Nameless.next, tr, Ignore.co]

/-- While the environment is silent the executor can fire neither `T` nor the join. -/
theorem premise : ExecQuiescent (co := Ignore.co) (nameOf := id)
    (net := blockers Ignore.net fun _ => false) m := by
  intro T hT hen
  have hT : T = Ignore.tT ∨ T = Ignore.tJ := by simpa [blockers, Ignore.net] using hT
  rcases hT with rfl | rfl <;> exact absurd hen.1 (by decide)

theorem graph_no_next {S0 S : NState Ignore.co AMarking} (h0 : S0.b 6 = 0)
    (h : Explorer.Reach
      (guardedB (envBase [2]) Ignore.net [next] (fun _ => false) Ignore.role false) S0 S) :
    S.b 6 = 0 := by
  induction h with
  | init => exact h0
  | @step a c l s _ _ hmem ih =>
    rcases mem_guardedSucc hmem with h | ⟨hr, -⟩
    · obtain ⟨T, hT, -, d, hd, hf, -⟩ := mem_succ_full h
      have hf' := Option.some.inj hf
      have hT : T = Ignore.tT ∨ T = Ignore.tJ := by simpa [Ignore.net] using hT
      rcases hT with rfl | rfl
      · have hd : d = ⟨[3], []⟩ := by simpa [Ignore.tT] using hd
        subst hd
        rw [← hf']
        simp [fireAD, Ignore.tT, inOne, consumeAllAt, specAt, pre, Row.resolve, ih]
      · have hd : d = ⟨[4], []⟩ := by simpa [Ignore.tJ] using hd
        subst hd
        rw [← hf']
        simp [fireAD, Ignore.tJ, inOne, consumeAllAt, specAt, pre, Row.resolve, ih]
    · have := List.all_eq_true.mp hr Ignore.tT (by simp [blockers, Ignore.net])
      exact absurd this (by simp [envBase, Ignore.tT, inOne, nameEnabled, Ignore.role])

/-- **An environment-fed transition read as always enabled loses a listed firing.** Under
`AlwaysAvailable` the unlisted `T : E → P` counts as enabled in every class, so the guard never
opens and no class marks the output of `next`. With no token in `E` the executor can fire nothing,
the host premise holds, and the host fires `next`. The s15 rule declines the net, naming `E`. -/
@[evidence cites "VER-026" "under AlwaysAvailable an unlisted transition fed by an environment place counts as enabled in every Route B class, so the guard loses a listed firing the host makes while the environment is silent; the environment rule declines the net"]
theorem env_fed_blocker_loses_listed :
    ExecQuiescent (co := Ignore.co) (nameOf := id) (net := blockers Ignore.net fun _ => false) m ∧
    RestStepC Ignore.co id Ignore.net [next] Ignore.role false (fun x => x = m) m m' ∧
    alpha m' 6 = 1 ∧
    (∀ S, Explorer.Reach
      (guardedB (envBase [2]) Ignore.net [next] (fun _ => false) Ignore.role false)
      (initState Ignore.co (alpha m)) S → S.b 6 = 0) ∧
    envFedBlocker [2] (blockers Ignore.net fun _ => false) = some 2 :=
  ⟨premise, Or.inr ⟨rfl, host_step⟩, rfl, fun _ h => graph_no_next rfl h, by decide⟩

end EnvFed

end Libpetri.Novel.RestTransitions.RouteB
