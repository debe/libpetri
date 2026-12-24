import Libpetri.Reference.Decide

/-!
# Exploring a net with rest transitions ([VER-026])

A listed transition fires only at rest: at a marking that enables no transition outside the list
`L`, whatever its timing. This file is `Decide.lean` for that step relation. The corpus nets are
closed and have no ν-join, so every unlisted transition blocks. Quiescence is unchanged: a marking
that enables a listed transition is not quiescent.

* **`mem_restSucc_iff`**: the executable successor list is the guarded one-step relation.
* **`rest_explored_eq_reachable`**, **`restVerdict_proven_iff`**, **`restVerdict_violated_run`**,
  **`restReplayViolates_iff`**: the headlines of `Decide.lean` for guarded runs.
* **`restVerdict_nil`**, **`restExplore_nil`**: with nothing listed, both are the reference's own.
-/

namespace Libpetri.Reference

open Libpetri Libpetri.Novel.Seam

variable {K : Type} [LinearOrder K]

/-! ## The guarded step -/

/-- **At rest** ([VER-026]): no transition outside `L` is enabled by its arcs. -/
def WorkDone {N : Type} (net : Net N) (L : List String) (m : N → Nat) : Prop :=
  ∀ t ∈ net.transitions, t.core.name ∉ L → enabledNA m t.core = false

/-- One labelled step under the guard: a listed label steps only at rest. -/
def RestStep {N : Type} [DecidableEq N] (net : Net N) (L : List String) (l : String)
    (m m' : N → Nat) : Prop :=
  LStep net l m m' ∧ (l ∈ L → WorkDone net L m)

/-- The markings reachable under the guard. -/
def RestReach {N : Type} [DecidableEq N] (net : Net N) (L : List String) (m0 : N → Nat) :
    (N → Nat) → Prop :=
  Relation.ReflTransGen (fun a b => ∃ l, RestStep net L l a b) m0

/-- A firing sequence under the guard. -/
inductive RestRun {N : Type} [DecidableEq N] (net : Net N) (L : List String) :
    List String → (N → Nat) → (N → Nat) → Prop
  | nil (m : N → Nat) : RestRun net L [] m m
  | cons {l : String} {ls : List String} {m m1 m2 : N → Nat} :
      RestStep net L l m m1 → RestRun net L ls m1 m2 → RestRun net L (l :: ls) m m2

/-- `WorkDone`, evaluated. -/
def workDoneB (net : Net K) (L : List String) (m : Marking K) : Bool :=
  net.transitions.all fun t => decide (t.core.name ∈ L) || !enabledNA (get m) t.core

/-- **The guarded successor function.** -/
def restSucc (net : Net K) (L : List String) (m : Marking K) : List (String × Marking K) :=
  let rest := workDoneB net L m
  (succ net m).filter fun e => !decide (e.1 ∈ L) || rest

theorem workDoneB_iff (net : Net K) (L : List String) (m : Marking K) :
    workDoneB net L m = true ↔ WorkDone net L (get m) := by
  simp only [workDoneB, WorkDone, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true']
  exact forall_congr' fun t => forall_congr' fun _ => or_iff_not_imp_left

theorem mem_restSucc {net : Net K} {L : List String} {m : Marking K} {e : String × Marking K} :
    e ∈ restSucc net L m ↔ e ∈ succ net m ∧ (e.1 ∈ L → WorkDone net L (get m)) := by
  simp only [restSucc, List.mem_filter, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    workDoneB_iff]
  exact and_congr Iff.rfl (by tauto)

theorem restSucc_sound {net : Net K} {L : List String} {m : Marking K} (hc : Canon m)
    {l : String} {m' : Marking K} (h : (l, m') ∈ restSucc net L m) :
    Canon m' ∧ RestStep net L l (get m) (get m') := by
  obtain ⟨hs, hg⟩ := mem_restSucc.mp h
  exact ⟨(mem_succ hc hs).1, (mem_succ hc hs).2, hg⟩

theorem restSucc_complete {net : Net K} {L : List String} {m : Marking K} (hc : Canon m)
    {l : String} {f : K → Nat} (h : RestStep net L l (get m) f) :
    ∃ m', (l, m') ∈ restSucc net L m ∧ get m' = f := by
  obtain ⟨m', hm, hg⟩ := succ_complete hc h.1
  exact ⟨m', mem_restSucc.mpr ⟨hm, h.2⟩, hg⟩

/-- On canonical markings the guarded successor list is exactly the guarded step. -/
theorem mem_restSucc_iff {net : Net K} {L : List String} {m m' : Marking K} (hc : Canon m)
    (hc' : Canon m') (l : String) :
    (l, m') ∈ restSucc net L m ↔ RestStep net L l (get m) (get m') :=
  mem_restSucc.trans (and_congr (mem_succ_iff hc hc' l) Iff.rfl)

/-- With nothing listed, the successors are the reference's own. -/
theorem restSucc_nil (net : Net K) : restSucc net [] = succ net := by
  funext m
  simp [restSucc]

/-! ## Reachability over canonical markings -/

theorem rest_reach_sound {net : Net K} {L : List String} {m0 : Marking K} (hc : Canon m0)
    {y : Marking K} (h : Search.Reach (restSucc net L) m0 y) :
    Canon y ∧ RestReach net L (get m0) (get y) := by
  induction h with
  | refl => exact ⟨hc, Relation.ReflTransGen.refl⟩
  | tail _ hs ih =>
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
    obtain ⟨hc', hl⟩ := restSucc_sound ih.1 (l := e.1) (m' := e.2) he
    exact ⟨hc', Relation.ReflTransGen.tail ih.2 ⟨e.1, hl⟩⟩

theorem rest_reach_complete {net : Net K} {L : List String} {m0 : Marking K} (hc : Canon m0)
    {f : K → Nat} (h : RestReach net L (get m0) f) :
    ∃ y, Canon y ∧ get y = f ∧ Search.Reach (restSucc net L) m0 y := by
  induction h with
  | refl => exact ⟨m0, hc, rfl, Relation.ReflTransGen.refl⟩
  | tail _ hs ih =>
    obtain ⟨y, hcy, rfl, hr⟩ := ih
    obtain ⟨l, hl⟩ := hs
    obtain ⟨m', hm, hg⟩ := restSucc_complete hcy hl
    exact ⟨m', (restSucc_sound hcy hm).1, hg,
      Relation.ReflTransGen.tail hr (List.mem_map.mpr ⟨(l, m'), hm, rfl⟩)⟩

/-! ## Replaying a trace -/

/-- Every marking one guarded step labelled `l` from one of `ms`. -/
def restStepLabel (net : Net K) (L : List String) (l : String) (ms : List (Marking K)) :
    List (Marking K) :=
  (ms.flatMap fun m =>
    (restSucc net L m).filterMap fun e => if e.1 = l then some e.2 else none).foldl addNew []

/-- Every marking the labels `tr` lead to under the guard from one of `ms`. -/
def restReplay (net : Net K) (L : List String) :
    List String → List (Marking K) → List (Marking K)
  | [], ms => ms
  | l :: ls, ms => restReplay net L ls (restStepLabel net L l ms)

/-- Some guarded firing sequence labelled `tr` ends in a violating marking. -/
def restReplayViolates (net : Net K) (L : List String) (φ : Property K) (m0 : Marking K)
    (tr : List String) : Bool :=
  (restReplay net L tr [m0]).any (violatesB net φ)

theorem mem_restStepLabel {net : Net K} {L : List String} {l : String} {ms : List (Marking K)}
    {y : Marking K} : y ∈ restStepLabel net L l ms ↔ ∃ m ∈ ms, (l, y) ∈ restSucc net L m := by
  unfold restStepLabel
  rw [mem_foldl_addNew]
  simp only [List.mem_flatMap, List.mem_filterMap, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨m, hm, e, he, hy⟩
    split at hy
    · rename_i hl
      obtain rfl := Option.some.inj hy
      exact ⟨m, hm, by rw [← hl]; exact he⟩
    · exact absurd hy (by simp)
  · rintro ⟨m, hm, hy⟩
    exact ⟨m, hm, (l, y), hy, by simp⟩

theorem restRun_nil_eq {net : Net K} {L : List String} {a b : K → Nat}
    (h : RestRun net L [] a b) : a = b := by
  cases h; rfl

theorem restRun_cons_inv {net : Net K} {L : List String} {l : String} {ls : List String}
    {a b : K → Nat} (h : RestRun net L (l :: ls) a b) :
    ∃ a1, RestStep net L l a a1 ∧ RestRun net L ls a1 b := by
  cases h with
  | cons hs hr => exact ⟨_, hs, hr⟩

theorem restReplay_canon {net : Net K} {L : List String} :
    ∀ (tr : List String) (ms : List (Marking K)),
      (∀ m ∈ ms, Canon m) → ∀ y ∈ restReplay net L tr ms, Canon y
  | [], _, h => h
  | l :: ls, ms, h => by
    apply restReplay_canon ls
    intro y hy
    obtain ⟨m, hm, hs⟩ := mem_restStepLabel.mp hy
    exact (restSucc_sound (h m hm) hs).1

/-- **The guarded replay is exact.** -/
theorem mem_restReplay_iff {net : Net K} {L : List String} :
    ∀ (tr : List String) (ms : List (Marking K)),
      (∀ m ∈ ms, Canon m) → ∀ {y : Marking K}, Canon y →
        (y ∈ restReplay net L tr ms ↔ ∃ m ∈ ms, RestRun net L tr (get m) (get y))
  | [], ms, hms, y, hy => by
    simp only [restReplay]
    constructor
    · intro h; exact ⟨y, h, RestRun.nil _⟩
    · rintro ⟨m, hm, hr⟩
      have := ext (hms m hm) hy (fun q => congrFun (restRun_nil_eq hr) q)
      exact this ▸ hm
  | l :: ls, ms, hms, y, hy => by
    have hms' : ∀ m ∈ restStepLabel net L l ms, Canon m := fun m hm => by
      obtain ⟨m', hm', hs⟩ := mem_restStepLabel.mp hm
      exact (restSucc_sound (hms m' hm') hs).1
    simp only [restReplay]
    rw [mem_restReplay_iff ls _ hms' hy]
    constructor
    · rintro ⟨m1, hm1, hr⟩
      obtain ⟨m, hm, hs⟩ := mem_restStepLabel.mp hm1
      exact ⟨m, hm, RestRun.cons (restSucc_sound (hms m hm) hs).2 hr⟩
    · rintro ⟨m, hm, hr⟩
      obtain ⟨a1, hs, hr'⟩ := restRun_cons_inv hr
      obtain ⟨m1, hm1, hg⟩ := restSucc_complete (hms m hm) hs
      exact ⟨m1, mem_restStepLabel.mpr ⟨m, hm, hm1⟩, hg ▸ hr'⟩

theorem restRun_canon {net : Net K} {L : List String} :
    ∀ {tr : List String} {m : Marking K} {f : K → Nat},
      Canon m → RestRun net L tr (get m) f → ∃ y, Canon y ∧ get y = f
  | [], m, f, hc, h => ⟨m, hc, restRun_nil_eq h⟩
  | l :: ls, m, f, hc, h => by
    obtain ⟨a1, hs, hr⟩ := restRun_cons_inv h
    obtain ⟨m1, hm1, hg⟩ := restSucc_complete hc hs
    exact restRun_canon (restSucc_sound hc hm1).1 (hg ▸ hr)

/-- **The guarded replay check is exact**: it accepts `tr` iff some guarded firing sequence
labelled `tr` from `m0` ends in a marking violating `φ`. -/
theorem restReplayViolates_iff {net : Net K} {L : List String} {m0 : Marking K} (hc : Canon m0)
    (φ : Property K) (tr : List String) :
    restReplayViolates net L φ m0 tr = true ↔
      ∃ f, RestRun net L tr (get m0) f ∧ Violates net φ f := by
  have h1 : ∀ m ∈ [m0], Canon m := by simpa using hc
  unfold restReplayViolates
  rw [List.any_eq_true]
  constructor
  · rintro ⟨y, hy, hv⟩
    have hcy := restReplay_canon tr [m0] h1 y hy
    obtain ⟨m, hm, hr⟩ := (mem_restReplay_iff tr [m0] h1 hcy).mp hy
    rw [List.mem_singleton.mp hm] at hr
    exact ⟨_, hr, (violatesB_iff net φ hcy).mp hv⟩
  · rintro ⟨f, hr, hv⟩
    obtain ⟨y, hcy, rfl⟩ := restRun_canon hc hr
    exact ⟨y, (mem_restReplay_iff tr [m0] h1 hcy).mpr ⟨m0, by simp, hr⟩,
      (violatesB_iff net φ hcy).mpr hv⟩

theorem restReplay_nil (net : Net K) : ∀ (tr : List String) (ms : List (Marking K)),
    restReplay net [] tr ms = replay net tr ms
  | [], _ => rfl
  | l :: ls, ms => by
    simp only [restReplay, replay, restStepLabel, stepLabel, restSucc_nil]
    exact restReplay_nil net ls _

/-! ## The exploration and the verdict -/

variable [Hashable K]

/-- The exploration of `net` from `m0` under the guard, at most `cap` markings. -/
def restExplore (net : Net K) (L : List String) (cap : Nat) (m0 : Marking K) :
    Search.Seen (Marking K) × Bool :=
  Search.explore (restSucc net L) cap m0

/-- **With nothing listed, the exploration is the reference's own.** -/
theorem restExplore_nil (net : Net K) (cap : Nat) (m0 : Marking K) :
    restExplore net [] cap m0 = exploreNet net cap m0 := by
  rw [restExplore, exploreNet, restSucc_nil]

theorem rest_explored_sound {net : Net K} {L : List String} {cap : Nat} {m0 : Marking K}
    (hc : Canon m0) {y : Marking K} (hy : y ∈ (restExplore net L cap m0).1) :
    Canon y ∧ RestReach net L (get m0) (get y) :=
  rest_reach_sound hc (Search.explore_reach hy)

/-- When the exploration completes, it discovered exactly the markings reachable under the
guard. -/
theorem rest_explored_eq_reachable {net : Net K} {L : List String} {cap : Nat} {m0 : Marking K}
    (hc : Canon m0) (h : (restExplore net L cap m0).2 = true) :
    (∀ y, y ∈ (restExplore net L cap m0).1 → Canon y) ∧
    ∀ f : K → Nat, (∃ y, y ∈ (restExplore net L cap m0).1 ∧ get y = f) ↔
      RestReach net L (get m0) f := by
  refine ⟨fun y hy => (rest_explored_sound hc hy).1, fun f => ⟨?_, fun hf => ?_⟩⟩
  · rintro ⟨y, hy, rfl⟩
    exact (rest_explored_sound hc hy).2
  · obtain ⟨y, _, hg, hr⟩ := rest_reach_complete hc hf
    exact ⟨y, (Search.explore_complete_iff h y).mpr hr, hg⟩

/-- The verdict read off an exploration `r` of `net` from `m0` under the guard. -/
def restVerdict (net : Net K) (L : List String) (φ : Property K) (m0 : Marking K) (cap : Nat)
    (r : Search.Seen (Marking K) × Bool) : Verdict :=
  match r.1.keys.filter (violatesB net φ) with
  | [] => if r.2 then .proven else .unknown (if cap ≤ r.1.size then "cap" else "fuel")
  | z :: zs =>
    let depth := Search.depthOf r.1
    let best := zs.foldl (fun b y => if depth y < depth b then y else b) z
    let tr := Search.traceTo r.1 (r.1.size + 1) best []
    if restReplayViolates net L φ m0 tr then .violated tr
    else .unknown "internal: the recorded path does not replay"

/-- **With nothing listed, the verdict is the reference's own.** -/
theorem restVerdict_nil (net : Net K) (φ : Property K) (m0 : Marking K) (cap : Nat)
    (r : Search.Seen (Marking K) × Bool) :
    restVerdict net [] φ m0 cap r = verdict net φ m0 cap r := by
  unfold restVerdict verdict restReplayViolates replayViolates
  simp only [restReplay_nil]
  cases r.1.keys.filter (violatesB net φ) <;> rfl

/-- The verdict is `proven` iff the exploration completed and no marking reachable under the
guard violates the property. -/
theorem restVerdict_proven_iff {net : Net K} {L : List String} {cap : Nat} {m0 : Marking K}
    (hc : Canon m0) (φ : Property K) :
    restVerdict net L φ m0 cap (restExplore net L cap m0) = .proven ↔
      (restExplore net L cap m0).2 = true ∧
        ∀ f, RestReach net L (get m0) f → ¬ Violates net φ f := by
  unfold restVerdict
  split
  · rename_i hbad
    have hnone : ∀ y, y ∈ (restExplore net L cap m0).1 → violatesB net φ y = false := by
      intro y hy
      cases hv : violatesB net φ y with
      | false => rfl
      | true =>
        have : y ∈ (restExplore net L cap m0).1.keys.filter (violatesB net φ) :=
          List.mem_filter.mpr ⟨Std.HashMap.mem_keys.mpr hy, hv⟩
        rw [hbad] at this
        exact absurd this List.not_mem_nil
    split
    · rename_i hcomp
      refine ⟨fun _ => ⟨hcomp, fun f hf hv => ?_⟩, fun _ => rfl⟩
      obtain ⟨y, hy, rfl⟩ := ((rest_explored_eq_reachable hc hcomp).2 f).mpr hf
      have := (violatesB_iff net φ (rest_explored_sound hc hy).1).mpr hv
      rw [hnone y hy] at this
      exact Bool.false_ne_true this
    · rename_i hcomp
      simp only [reduceCtorEq, false_iff, not_and]
      intro h
      exact absurd h hcomp
  · rename_i z zs hbad
    have hz : z ∈ (restExplore net L cap m0).1.keys.filter (violatesB net φ) := by
      rw [hbad]; exact List.mem_cons_self
    obtain ⟨hzk, hzv⟩ := List.mem_filter.mp hz
    obtain ⟨hcz, hrz⟩ := rest_explored_sound hc (Std.HashMap.mem_keys.mp hzk)
    constructor
    · intro h
      simp only at h
      split at h
      · exact absurd h (by simp)
      · exact absurd h (by simp)
    · rintro ⟨_, h⟩
      exact absurd ((violatesB_iff net φ hcz).mp hzv) (h _ hrz)

/-- A `violated` verdict's trace is a guarded firing sequence from the initial marking that ends
in a marking violating the property. -/
theorem restVerdict_violated_run {net : Net K} {L : List String} {φ : Property K}
    {m0 : Marking K} {cap : Nat} {r : Search.Seen (Marking K) × Bool} (hc : Canon m0)
    {tr : List String} (h : restVerdict net L φ m0 cap r = .violated tr) :
    ∃ f, RestRun net L tr (get m0) f ∧ Violates net φ f := by
  unfold restVerdict at h
  split at h
  · split at h <;> simp at h
  · simp only at h
    split at h
    · rename_i hr
      obtain rfl := Verdict.violated.inj h
      exact (restReplayViolates_iff hc φ _).mp hr
    · simp at h

end Libpetri.Reference
