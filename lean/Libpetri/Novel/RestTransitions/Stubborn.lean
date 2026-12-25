import Libpetri.Novel.RestTransitions
import Libpetri.Novel.Stubborn

/-!
# Rest transitions and the stubborn-set reduction ([VER-026], [VER-024])

With rest transitions listed, the enumeration route builds a **guarded** graph: a listed row fires
only where no unlisted row is enabled. The reduction of [VER-024] is proven for the unguarded
graph. This module proves the two-phase selection of [VER-026] exact for quiescence over the
guarded graph, and gives small nets on which other selections are wrong.

## The model

The rows are two lists, `U` (unlisted) and `L` (listed), read on one marking each, as in
`Stubborn.lean`. A graph is a choice of rows to expand per marking (`StepRed`, `succReduced`).

* `phase U L sel`: `sel a` at a marking `a` that enables a row of `U`, all of `L` elsewhere.
* `guarded U L = phase U L (fun _ => U)`: the guarded graph.
* `phase U L stub`, for a `StubbornFamily U stub`: the two-phase reduced graph. The stubborn set is
  chosen among `U` alone, so its (D1) dependents and (D2) increasers and decreasers are rows of `U`:
  no listed row fires before every row of `U` is disabled.

## Results

* `greach_iff_guarded`: the guarded graph is `GReach` of `RestTransitions.lean` when no transition
  is split.
* `rest_reduced_preserves_dead`, `rest_reduced_reach_sound`, `rest_reducedQuiescent_iff_dead`: the
  reduced graph reaches every dead marking the guarded graph reaches, reaches nothing else, and
  has no successor exactly at a dead marking.
* `rest_reduced_enumeration_exact_quiescence`, `rest_closure_enumeration_exact_quiescence`: the
  breadth-first build over the reduced successors decides every quiescence predicate exactly when
  it closes, for any stubborn family and for the closure the route computes.
* `one_set_loses_dead`, `one_set_false_rest`: one stubborn set over `U ++ L` with the dependency of
  [VER-024], filtered by the guard, loses a dead marking and reports a rest that is none.

## Why `Arrivals` needs the full graph

Under `Arrivals` the closure adds rows `E` (arrive, decline) that are neither unlisted nor listed:
they fire at any marking and block no listed row. The proof above cuts a run at its firings of
listed rows and reduces each segment, which works because a segment ends at a marking dead for
every row the segment may fire. With arrivals a segment may fire rows of `U ++ E` but ends at a
marking dead for `U` only. Both ways to extend the selection lose a dead marking:

* `arrivals_joint_set_loses_dead`: a stubborn set over `E ++ U` where a row of `U` is enabled, and
  every row of `L ++ E` elsewhere. An arrival can enable an unlisted row, which then blocks a
  listed row. The dependency of [VER-024] does not see that conflict of the arrival with the
  listed row.
* `arrivals_unlisted_set_loses_dead`: a stubborn set over `U` there, arrivals left for later. The
  arrival that wins a conflict comes too late.

The witnesses use one mandatory arrival, `Arrivals(1, 1)`, whose closure has no decline row.

## The Rust

`state_class_graph.rs::build_core` is `phase`: it asks `StubbornSets::select` only in a class that
enables a blocking transition, and `stubborn_sets.rs::StubbornSets` leaves the listed transitions out
of the net before it computes a footprint. `SmtVerifier::stubborn_enumeration` builds the full graph
when `Arrivals` adds steps.

## Not modelled

Class identity, timing, priorities, names (ν-joins) and drained forwards, as in `Stubborn.lean`; a
`deadline` or `window` unlisted transition is refused by the rule. A split transition
([VER-004]) is two rows of `U` with an in-flight place between them; that the rows of the rewritten
net are the `sp`-steps of `GStep` is not proven here (`greach_iff_guarded` covers no split). The
route selects transitions with all their outcomes; here a set is a set of rows.
-/

set_option autoImplicit false

namespace Libpetri.Novel.RestTransitions

open Libpetri Libpetri.Novel.ForwardDeposit Libpetri.Novel.Enumeration Libpetri.Novel.Stubborn

/-! ## The guarded graph and the two-phase selection -/

/-- **Two phases.** Where a row of `U` is enabled expand `sel a`, elsewhere every row of `L`. -/
def phase (U L : List Stubborn.Row) (sel : AMarking → List Stubborn.Row) (a : AMarking) :
    List Stubborn.Row :=
  if U.any (fun r => enabledA a r.1) then sel a else L

/-- **The guarded graph**: an unlisted row fires when enabled, a listed row when enabled and no
unlisted row is. -/
def guarded (U L : List Stubborn.Row) : AMarking → List Stubborn.Row := phase U L fun _ => U

theorem phase_dead {U L : List Stubborn.Row} {sel : AMarking → List Stubborn.Row} {a : AMarking}
    (h : Dead U a) : phase U L sel a = L := by
  have : (U.any fun r => enabledA a r.1) = false := by
    rw [List.any_eq_false]; exact fun r hr => by simp [h r hr]
  simp [phase, this]

theorem phase_live {U L : List Stubborn.Row} {sel : AMarking → List Stubborn.Row} {a : AMarking}
    (h : ∃ r ∈ U, enabledA a r.1 = true) : phase U L sel a = sel a := by
  have : (U.any fun r => enabledA a r.1) = true := List.any_eq_true.mpr h
  simp [phase, this]

theorem dead_or_live (U : List Stubborn.Row) (a : AMarking) :
    Dead U a ∨ ∃ r ∈ U, enabledA a r.1 = true := by
  by_cases h : ∃ r ∈ U, enabledA a r.1 = true
  · exact Or.inr h
  · exact Or.inl fun r hr => by
      rw [Bool.eq_false_iff]; exact fun he => h ⟨r, hr, he⟩

/-- The guarded step, spelled out: an enabled unlisted row, or an enabled listed row at a marking
that enables no unlisted row. -/
theorem guarded_step_iff {U L : List Stubborn.Row} {a b : AMarking} :
    StepRed (guarded U L) a b ↔ StepAD U a b ∨ (Dead U a ∧ StepAD L a b) := by
  rcases dead_or_live U a with h | h
  · rw [StepRed, guarded, phase_dead h]
    refine ⟨fun hs => Or.inr ⟨h, hs⟩, ?_⟩
    rintro (⟨r, hr, he, -⟩ | ⟨-, hs⟩)
    · rw [h r hr] at he; cases he
    · exact hs
  · rw [StepRed, guarded, phase_live h]
    refine ⟨Or.inl, ?_⟩
    rintro (hs | ⟨hd, -⟩)
    · exact hs
    · obtain ⟨r, hr, he⟩ := h
      rw [hd r hr] at he; cases he

/-- **The guarded graph is the guarded split net of `RestTransitions.lean`** when no transition is
split, no step is gated and there are no environment rows. The terminal gate of [EXEC-042] is then
read as inhibitor arcs of the rows. -/
theorem greach_iff_guarded {U L : List Stubborn.Row} {a0 : AMarking} {s : InFlight.XState} :
    GReach U L [] (fun _ => false) (fun _ => True) (fun _ _ => True) a0 s ↔
      s.pend = [] ∧ Relation.ReflTransGen (StepRed (guarded U L)) a0 s.a := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨rfl, Relation.ReflTransGen.refl⟩
    | tail _ hstep ih =>
      obtain ⟨hp, hr⟩ := ih
      cases hstep with
      | net _ h =>
        cases h with
        | atomic r hr' _ _ hen =>
          exact ⟨hp, hr.tail (guarded_step_iff.mpr (Or.inl ⟨r, hr', hen, rfl⟩))⟩
        | start r _ hsp _ _ => cases hsp
        | complete r _ _ hin => rw [hp] at hin; exact absurd hin List.not_mem_nil
      | env e he _ _ _ => exact absurd he List.not_mem_nil
      | listed r hr' _ hrest hen =>
        exact ⟨hp, hr.tail (guarded_step_iff.mpr (Or.inr ⟨hrest.2, r, hr', hen, rfl⟩))⟩
  · obtain ⟨a, pend⟩ := s
    rintro ⟨rfl, h⟩
    refine Relation.ReflTransGen.lift (fun x => (⟨x, []⟩ : InFlight.XState)) ?_ _ _ h
    intro x y hxy
    rcases guarded_step_iff.mp hxy with ⟨r, hr, hen, rfl⟩ | ⟨hd, r, hr, hen, rfl⟩
    · exact GStep.net _ _ (InFlight.SStep.atomic ⟨x, []⟩ r hr rfl trivial hen)
    · exact GStep.listed ⟨x, []⟩ r hr trivial ⟨rfl, hd⟩ hen

/-! ## The two-phase reduction is exact for quiescence -/

/-- A run of the stubborn selection among `U` is a run of the two-phase graph: a step of it fires
an enabled row of `U`, so the first phase applies. -/
theorem stub_run_phase {U L : List Stubborn.Row} {stub : AMarking → List Stubborn.Row}
    (hF : StubbornFamily U stub) {a b : AMarking}
    (h : Relation.ReflTransGen (StepRed stub) a b) :
    Relation.ReflTransGen (StepRed (phase U L stub)) a b := by
  refine Relation.ReflTransGen.lift id ?_ _ _ h
  rintro x y ⟨r, hr, hen, rfl⟩
  show StepAD (phase U L stub x) x _
  rw [phase_live ⟨r, hF.sub x r hr, hen⟩]
  exact ⟨r, hr, hen, rfl⟩

/-- **Every dead marking the guarded graph reaches is reachable in the two-phase reduced graph.**
The run is cut at its firings of listed rows. Each of them happens at a marking dead for `U`, so
each segment between two of them is a run of `U` to a marking dead for `U`, which
`stubborn_preserves_dead` reproduces by reduced steps. At its end the reduced graph expands every
enabled listed row, also the one the run fires. -/
@[evidence cites "VER-026" "the two-phase selection loses no dead marking: every marking that enables no row, listed or not, and that the guarded graph reaches is reached by firing a stubborn set of the unlisted rows where one of them is enabled and every enabled listed row elsewhere; untimed, name-blind, no environment rows, rows and not transitions"]
theorem rest_reduced_preserves_dead {U L : List Stubborn.Row}
    {stub : AMarking → List Stubborn.Row} (hF : StubbornFamily U stub) {a0 d : AMarking}
    (hreach : Relation.ReflTransGen (StepRed (guarded U L)) a0 d) (hd : Dead (U ++ L) d) :
    Relation.ReflTransGen (StepRed (phase U L stub)) a0 d := by
  suffices h : ∃ m, ReachAD U a0 m ∧ Dead U m ∧
      Relation.ReflTransGen (StepRed (phase U L stub)) m d by
    obtain ⟨m, h1, h2, h3⟩ := h
    exact (stub_run_phase hF (stubborn_preserves_dead hF h1 h2)).trans h3
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨d, Relation.ReflTransGen.refl, fun r hr => hd r (List.mem_append_left _ hr),
      Relation.ReflTransGen.refl⟩
  | @head a b hstep _ ih =>
    obtain ⟨m, h1, h2, h3⟩ := ih
    rcases guarded_step_iff.mp hstep with hU | ⟨hdead, hL⟩
    · exact ⟨m, Relation.ReflTransGen.head hU h1, h2, h3⟩
    · refine ⟨a, Relation.ReflTransGen.refl, hdead, Relation.ReflTransGen.head ?_
        ((stub_run_phase hF (stubborn_preserves_dead hF h1 h2)).trans h3)⟩
      show StepAD (phase U L stub a) a b
      rw [phase_dead hdead]
      exact hL

/-- **Every marking the reduced graph reaches, dead or not, is reachable in the guarded graph**: a
reduced step is a guarded step, so a reduced counterexample fires each listed row at rest. -/
@[evidence cites "VER-026" "each step of the two-phase reduced graph is a step of the guarded graph, so a trace of the reduced graph fires a listed row only where no unlisted row is enabled; untimed, name-blind, no environment rows"]
theorem rest_reduced_reach_sound {U L : List Stubborn.Row}
    {stub : AMarking → List Stubborn.Row} (hF : StubbornFamily U stub) {a0 a : AMarking}
    (h : Relation.ReflTransGen (StepRed (phase U L stub)) a0 a) :
    Relation.ReflTransGen (StepRed (guarded U L)) a0 a := by
  refine Relation.ReflTransGen.lift id ?_ _ _ h
  intro x y hxy
  rcases dead_or_live U x with hd | hl
  · rw [StepRed, phase_dead hd] at hxy
    exact guarded_step_iff.mpr (Or.inr ⟨hd, hxy⟩)
  · rw [StepRed, phase_live hl] at hxy
    exact guarded_step_iff.mpr (Or.inl (stepRed_stepAD hF hxy))

/-- **A marking has no reduced successor exactly when no row is enabled**, listed rows included. -/
@[evidence cites "VER-026" "a class of the two-phase reduced graph has no successor exactly when no row is enabled at it, listed rows included; no environment rows"]
theorem rest_reducedQuiescent_iff_dead {U L : List Stubborn.Row}
    {stub : AMarking → List Stubborn.Row} (hF : StubbornFamily U stub) (a : AMarking) :
    (∀ b, ¬ StepRed (phase U L stub) a b) ↔ Dead (U ++ L) a := by
  rcases dead_or_live U a with hd | hl
  · simp only [StepRed, phase_dead hd]
    constructor
    · intro h r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact hd r hr
      · rw [Bool.eq_false_iff]; exact fun he => h _ ⟨r, hr, he, rfl⟩
    · rintro h b ⟨r, hr, he, -⟩
      rw [h r (List.mem_append_right _ hr)] at he; cases he
  · simp only [StepRed, phase_live hl]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨r, hr, he⟩ := hl
      rw [(reducedQuiescent_iff_dead hF a).mp h r hr] at he; cases he
    · exact (reducedQuiescent_iff_dead hF a).mpr fun r hr => h r (List.mem_append_left _ hr)

/-- The full selection is stubborn wherever a row is enabled, so the guarded graph is itself a
two-phase graph. -/
theorem full_family (U : List Stubborn.Row) : StubbornFamily U fun _ => U where
  sub _ _ h := h
  stubborn a h := by
    refine ⟨h, fun _ _ _ u hu _ => hu, fun r _ hdis => ?_⟩
    obtain ⟨b, p, -, h1, h2⟩ := firstBlocker_sound a r.1 hdis
    cases b with
    | true =>
      rcases h1 rfl with ⟨s, hs, hsp, hlt⟩ | ⟨hp, h0⟩
      · subst hsp; exact Or.inl ⟨s, hs, hlt, fun _ hu _ => hu⟩
      · exact Or.inr (Or.inl ⟨p, hp, h0, fun _ hu _ => hu⟩)
    | false =>
      obtain ⟨hp, hpos⟩ := h2 rfl
      exact Or.inr (Or.inr ⟨p, hp, hpos, fun _ hu _ => hu⟩)

/-! ## The reduced enumeration -/

/-- **The two-phase enumeration decides quiescence exactly.** If the breadth-first build over the
reduced successors closes, every class is reachable in the guarded graph, its classes without a
successor are exactly the dead markings the guarded graph reaches, and a predicate read off those
classes is `Proven` exactly when no dead marking of the guarded graph is bad. -/
@[evidence cites "VER-026" "when the [VER-017] build over the two-phase successors closes, its quiescent classes are exactly the dead markings the guarded graph reaches, so a quiescence property is decided exactly; class key taken as marking equality, no environment rows, rows and not transitions"]
theorem rest_reduced_enumeration_exact_quiescence {U L : List Stubborn.Row}
    {stub : AMarking → List Stubborn.Row} (hF : StubbornFamily U stub) [DecidableEq AMarking]
    {maxClasses fuel : Nat} {a0 : AMarking}
    (h : (build (succReduced (phase U L stub)) maxClasses fuel a0).2 = true)
    (bad : AMarking → Bool) :
    (∀ a ∈ (build (succReduced (phase U L stub)) maxClasses fuel a0).1,
      Relation.ReflTransGen (StepRed (guarded U L)) a0 a) ∧
    (∀ a, (a ∈ (build (succReduced (phase U L stub)) maxClasses fuel a0).1 ∧
        succReduced (phase U L stub) a = []) ↔
      (Relation.ReflTransGen (StepRed (guarded U L)) a0 a ∧ Dead (U ++ L) a)) ∧
    (proven (fun a => (succReduced (phase U L stub) a).isEmpty && bad a)
        (build (succReduced (phase U L stub)) maxClasses fuel a0).1 = true ↔
      ∀ a, Relation.ReflTransGen (StepRed (guarded U L)) a0 a → Dead (U ++ L) a →
        bad a = false) := by
  have hnil : ∀ a, succReduced (phase U L stub) a = [] ↔ Dead (U ++ L) a := fun a => by
    rw [← rest_reducedQuiescent_iff_dead hF a, List.eq_nil_iff_forall_not_mem]
    exact forall_congr' fun b => not_congr (succReduced_iff_step _ a b)
  have hsound : ∀ a ∈ (build (succReduced (phase U L stub)) maxClasses fuel a0).1,
      Relation.ReflTransGen (StepRed (guarded U L)) a0 a := fun a ha =>
    rest_reduced_reach_sound hF ((reach_succReduced_iff _ a0 a).mp (build_reach a ha))
  have hq : ∀ a, (a ∈ (build (succReduced (phase U L stub)) maxClasses fuel a0).1 ∧
        succReduced (phase U L stub) a = []) ↔
      (Relation.ReflTransGen (StepRed (guarded U L)) a0 a ∧ Dead (U ++ L) a) := fun a => by
    rw [hnil]
    exact ⟨fun ⟨ha, hd⟩ => ⟨hsound a ha, hd⟩, fun ⟨hr, hd⟩ =>
      ⟨(run_complete_iff_reach h a).mpr
        ((reach_succReduced_iff _ a0 a).mpr (rest_reduced_preserves_dead hF hr hd)), hd⟩⟩
  refine ⟨hsound, hq, ?_⟩
  unfold proven
  rw [List.all_eq_true]
  constructor
  · intro hall a hr hd
    have hmem := (hq a).mpr ⟨hr, hd⟩
    simpa [hmem.2] using hall a hmem.1
  · intro hall a ha
    cases hn : succReduced (phase U L stub) a with
    | nil => simp [hall a ((hq a).mp ⟨ha, hn⟩).1 ((hq a).mp ⟨ha, hn⟩).2]
    | cons _ _ => simp [hn]

/-- **The reduced and the full guarded graph agree on quiescent classes** when both close, so every
quiescence property gets the same verdict from either. -/
theorem rest_reduced_full_same_quiescent {U L : List Stubborn.Row}
    {stub : AMarking → List Stubborn.Row} (hF : StubbornFamily U stub) [DecidableEq AMarking]
    {maxR fuelR maxG fuelG : Nat} {a0 : AMarking}
    (hR : (build (succReduced (phase U L stub)) maxR fuelR a0).2 = true)
    (hG : (build (succReduced (guarded U L)) maxG fuelG a0).2 = true) (a : AMarking) :
    (a ∈ (build (succReduced (phase U L stub)) maxR fuelR a0).1 ∧
        succReduced (phase U L stub) a = []) ↔
      (a ∈ (build (succReduced (guarded U L)) maxG fuelG a0).1 ∧
        succReduced (guarded U L) a = []) :=
  ((rest_reduced_enumeration_exact_quiescence hF hR fun _ => true).2.1 a).trans
    ((rest_reduced_enumeration_exact_quiescence (full_family U) hG fun _ => true).2.1 a).symm

/-- **The closure of the route, run over the unlisted rows, gives the same verdict.** Any sound
blocker and any seed that is an enabled row of `U` wherever `U` has one are covered. -/
@[evidence cites "VER-026" "the closure of [VER-024] computed over the unlisted rows alone, from any enabled unlisted seed, gives a two-phase enumeration that decides quiescence of the guarded graph exactly when it closes; no environment rows, rows and not transitions"]
theorem rest_closure_enumeration_exact_quiescence {U L : List Stubborn.Row} {blk : Blocker}
    (hblk : BlockerSound blk) {seedOf : AMarking → Nat} {fuel : Nat}
    (hseed : ∀ a, (∃ r ∈ U, enabledA a r.1 = true) →
      ∃ r, U[seedOf a]? = some r ∧ enabledA a r.1 = true)
    (hfuel : U.length + 1 ≤ fuel) [DecidableEq AMarking] {maxClasses bfuel : Nat}
    {a0 : AMarking}
    (h : (build (succReduced (phase U L (closureStub U blk seedOf fuel))) maxClasses bfuel
      a0).2 = true)
    (bad : AMarking → Bool) :
    proven (fun a => (succReduced (phase U L (closureStub U blk seedOf fuel)) a).isEmpty && bad a)
        (build (succReduced (phase U L (closureStub U blk seedOf fuel))) maxClasses bfuel
          a0).1 = true ↔
      ∀ a, Relation.ReflTransGen (StepRed (guarded U L)) a0 a → Dead (U ++ L) a → bad a = false :=
  (rest_reduced_enumeration_exact_quiescence (closure_family hblk hseed hfuel) h bad).2.2

/-! ## Finite windows, for the witnesses -/

/-- The marking with the listed counts, 0 beyond them. -/
def mkA (l : List Nat) : AMarking := fun p => l.getD p 0

/-- The counts of the first `n` places. -/
def window (n : Nat) (a : AMarking) : List Nat := (List.range n).map a

theorem window_mkA (l : List Nat) : window l.length (mkA l) = l := by
  apply List.ext_getElem
  · simp [window]
  · intro i h1 h2
    simp [window, mkA, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem mkA_window {n : Nat} {a : AMarking} (h : ∀ p, n ≤ p → a p = 0) :
    mkA (window n a) = a := by
  funext p
  by_cases hp : p < n
  · simp [mkA, window, List.getD_eq_getElem?_getD, hp]
  · simp [mkA, window, List.getD_eq_getElem?_getD, hp, h p (Nat.le_of_not_lt hp)]

/-- A row that writes only places below `n` keeps a window marking a window marking. -/
theorem fire_mkA {l : List Nat} {r : Stubborn.Row} (h : ∀ p ∈ writes r, p < l.length) :
    fireAD (mkA l) r.1 r.2 = mkA (window l.length (fireAD (mkA l) r.1 r.2)) := by
  refine (mkA_window fun p hp => ?_).symm
  rw [fire_unwritten fun hw => absurd (h p hw) (Nat.not_lt.mpr hp)]
  simp [mkA, List.getD_eq_getElem?_getD, List.getElem?_eq_none hp]

/-- The windows of the successors of a window marking under a selection. -/
def succW (sel : AMarking → List Stubborn.Row) (l : List Nat) : List (List Nat) :=
  (succReduced sel (mkA l)).map (window l.length)

/-- `W` is closed under the selection, and the selected rows write inside the window. -/
def closedW (sel : AMarking → List Stubborn.Row) (n : Nat) (W : List (List Nat)) : Bool :=
  W.all fun l => l.length == n && (succW sel l).all (W.contains ·) &&
    (sel (mkA l)).all fun r => (writes r).all fun p => decide (p < n)

/-- Every marking a selection reaches from a closed window set is one of the set. -/
theorem reach_closedW {sel : AMarking → List Stubborn.Row} {n : Nat} {W : List (List Nat)}
    (hW : closedW sel n W = true) {l0 : List Nat} (h0 : l0 ∈ W) {b : AMarking}
    (h : Relation.ReflTransGen (StepRed sel) (mkA l0) b) :
    window n b ∈ W ∧ b = mkA (window n b) := by
  simp only [closedW, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.contains_iff_mem] at hW
  suffices hs : ∃ l ∈ W, b = mkA l by
    obtain ⟨l, hl, rfl⟩ := hs
    have hlen := (hW l hl).1.1
    rw [← hlen, window_mkA]
    exact ⟨hl, rfl⟩
  induction h with
  | refl => exact ⟨l0, h0, rfl⟩
  | tail _ hs ih =>
    obtain ⟨l, hl, rfl⟩ := ih
    obtain ⟨⟨hlen, hsucc⟩, hwr⟩ := hW l hl
    have hmem := hsucc _ (List.mem_map_of_mem ((succReduced_iff_step sel _ _).mpr hs))
    obtain ⟨r, hr, -, rfl⟩ := hs
    exact ⟨_, hmem, fire_mkA fun p hp => hlen ▸ hwr r hr p hp⟩

/-- A run of a selection, checked window by window. -/
def runW (sel : AMarking → List Stubborn.Row) : List Nat → List (List Nat) → Bool
  | _, [] => true
  | l, m :: ms => (succW sel l).contains m && ((sel (mkA l)).all fun r =>
      (writes r).all fun p => decide (p < l.length)) && runW sel m ms

theorem runW_reach {sel : AMarking → List Stubborn.Row} :
    ∀ (ms : List (List Nat)) (l : List Nat), runW sel l ms = true →
      Relation.ReflTransGen (StepRed sel) (mkA l) (mkA (ms.getLastD l))
  | [], _, _ => Relation.ReflTransGen.refl
  | m :: ms, l, h => by
    simp only [runW, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨⟨hm, hwr⟩, hrest⟩ := h
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
    have hs := (succReduced_iff_step sel _ _).mp hb
    have hbw : mkA (window l.length b) = b := by
      obtain ⟨r, hr, -, rfl⟩ := hs
      exact (fire_mkA fun p hp => hwr r hr p hp).symm
    have htail := runW_reach ms _ hrest
    rw [List.getLastD_cons]
    refine Relation.ReflTransGen.head ?_ htail
    rw [hbw]
    exact hs

/-- A plain transition with one row: one token from each place of `ins`, one into each of `out`. -/
def plainRow (name : String) (ins out : List PlaceId) : Stubborn.Row :=
  ({ name, inputs := ins.map fun p => ⟨p, .one, none⟩, inhibitors := [], reads := [],
     resets := [] }, out)

/-- The first enabled row, as a seed. -/
def firstSeed (rows : List Stubborn.Row) (a : AMarking) : Nat :=
  rows.findIdx fun r => enabledA a r.1

/-- The closure of the first enabled row. -/
def firstStub (rows : List Stubborn.Row) : AMarking → List Stubborn.Row :=
  closureStub rows firstBlocker (firstSeed rows) (rows.length + 1)

/-- It is a stubborn set in the sense of [VER-024] at every marking with an enabled row. -/
theorem firstStub_family (rows : List Stubborn.Row) : StubbornFamily rows (firstStub rows) := by
  refine closure_family firstBlocker_sound (fun a h => ?_) (Nat.le_refl _)
  have hlt : firstSeed rows a < rows.length := List.findIdx_lt_length_of_exists h
  exact ⟨rows[firstSeed rows a], List.getElem?_eq_getElem hlt,
    List.findIdx_getElem (w := hlt)⟩

/-! ## One stubborn set over all rows is wrong -/

/-- The naive selection: one stubborn set over all rows, of which the rows the guard forbids are
dropped. `listed` tells the listed transitions by name, as the option does. -/
def oneSet (rows : List Stubborn.Row) (listed : String → Bool)
    (stub : AMarking → List Stubborn.Row) (a : AMarking) : List Stubborn.Row :=
  let U := rows.filter fun r => !listed r.1.name
  (stub a).filter fun r => !listed r.1.name || !(U.any fun u => enabledA a u.1)

/-- Every row the naive selection fires is one the guarded graph fires. -/
theorem oneSet_guarded {rows : List Stubborn.Row} {listed : String → Bool}
    {stub : AMarking → List Stubborn.Row} (hsub : ∀ a, ∀ r ∈ stub a, r ∈ rows) {a b : AMarking}
    (h : StepRed (oneSet rows listed stub) a b) :
    StepRed (guarded (rows.filter fun r => !listed r.1.name)
      (rows.filter fun r => listed r.1.name)) a b := by
  obtain ⟨r, hr, hen, rfl⟩ := h
  obtain ⟨hr, hg⟩ := List.mem_filter.mp hr
  rw [guarded_step_iff]
  cases hl : listed r.1.name with
  | false => exact Or.inl ⟨r, List.mem_filter.mpr ⟨hsub a r hr, by simp [hl]⟩, hen, rfl⟩
  | true =>
    refine Or.inr ⟨fun u hu => ?_, r, List.mem_filter.mpr ⟨hsub a r hr, hl⟩, hen, rfl⟩
    simp only [hl, Bool.not_true, Bool.false_or, Bool.not_eq_true', List.any_eq_false] at hg
    exact Bool.eq_false_iff.mpr (hg u hu)

/-- Places `p = 0`, `r = 1`, `x = 2`, `s = 3`, `bad = 4`. Unlisted `u: x + r → bad`. -/
def uO : Stubborn.Row := plainRow "u" [2, 1] [4]
/-- Listed `a: p → x`. -/
def aO : Stubborn.Row := plainRow "a" [0] [2]
/-- Listed `b: r → s`. -/
def bO : Stubborn.Row := plainRow "b" [1] [3]
def rowsO : List Stubborn.Row := [uO, aO, bO]
def listedO (n : String) : Bool := n == "a" || n == "b"

/-- **One stubborn set over `U ++ L` loses a dead marking.** From `{p: 1, r: 1}` the set of `a` is
`{a, u}`: `a` and `b` share no place, so [VER-024] calls them independent. Only `a` is expanded.
It enables `u`, the guard now holds `b` back, and the one end is `{bad: 1}`. In the guarded graph
`b` may fire first, and `{x: 1, s: 1}` is dead and reachable. The set is stubborn at every marking
(`firstStub_family`), so only the guard breaks the reduction: firing `a` can disable `b` through
it, which no footprint shows. The set of `b` has two enabled rows, so the choice of the fewest is
the losing one. The two-phase graph keeps the marking (`rest_reduced_preserves_dead`). -/
@[evidence cites "VER-026" "on u: x + r -> bad with listed a: p -> x and b: r -> s from {p: 1, r: 1}, one stubborn set over all rows under the plain dependency of [VER-024], filtered by the guard, never reaches the dead marking {x: 1, s: 1} that the guarded graph reaches; it is the closure with the fewest enabled rows at the initial marking"]
theorem one_set_loses_dead :
    StubbornFamily rowsO (firstStub rowsO) ∧
    Relation.ReflTransGen (StepRed (guarded [uO] [aO, bO])) (mkA [1, 1, 0, 0, 0])
      (mkA [0, 0, 1, 1, 0]) ∧
    Dead rowsO (mkA [0, 0, 1, 1, 0]) ∧
    ¬ Relation.ReflTransGen (StepRed (oneSet rowsO listedO (firstStub rowsO)))
      (mkA [1, 1, 0, 0, 0]) (mkA [0, 0, 1, 1, 0]) ∧
    closure rowsO firstBlocker (mkA [1, 1, 0, 0, 0]) (firstSeed rowsO (mkA [1, 1, 0, 0, 0])) 4 =
      [1, 0] ∧
    2 ∈ closure rowsO firstBlocker (mkA [1, 1, 0, 0, 0]) 2 4 ∧
    1 ∈ closure rowsO firstBlocker (mkA [1, 1, 0, 0, 0]) 2 4 := by
  refine ⟨firstStub_family _, ?_, by unfold Dead; decide, fun h => ?_, by decide, by decide,
    by decide⟩
  · exact runW_reach [[1, 0, 0, 1, 0], [0, 0, 1, 1, 0]] _ (by decide)
  · have := (reach_closedW (n := 5) (W := [[1, 1, 0, 0, 0], [0, 1, 1, 0, 0], [0, 0, 0, 0, 1]])
      (by decide) (by decide) h).1
    revert this
    decide

/-- Listed `next: r → s`, unlisted `u: p → q`, on places `p = 0`, `q = 1`, `r = 2`, `s = 3`. -/
def rowsR : List Stubborn.Row := [plainRow "next" [2] [3], plainRow "u" [0] [1]]

/-- **One stubborn set over `U ++ L` reports a rest that is none.** From `{p: 1, r: 1}` the set of
the listed `next` is `{next}`, the guard drops it, and the marking has no successor although `u`
is enabled. -/
@[evidence cites "VER-026" "on u: p -> q with listed next: r -> s from {p: 1, r: 1}, a stubborn set over all rows can hold the listed row alone; the guard drops it and the class has no successor although u is enabled"]
theorem one_set_false_rest :
    StubbornFamily rowsR (firstStub rowsR) ∧
    (∀ b, ¬ StepRed (oneSet rowsR (· == "next") (firstStub rowsR)) (mkA [1, 0, 1, 0]) b) ∧
    ¬ Dead rowsR (mkA [1, 0, 1, 0]) := by
  refine ⟨firstStub_family _, fun b hb => ?_, by unfold Dead; decide⟩
  obtain ⟨r, hr, -⟩ := hb
  have : (oneSet rowsR (· == "next") (firstStub rowsR) (mkA [1, 0, 1, 0])).length = 0 := by decide
  rw [List.eq_nil_of_length_eq_zero this] at hr
  exact absurd hr List.not_mem_nil

/-! ## Arrivals need the full graph -/

/-- The guarded graph with environment rows `E`: they fire at any marking and block nothing. -/
def guardedE (U L E : List Stubborn.Row) : AMarking → List Stubborn.Row :=
  phase U (L ++ E) fun _ => E ++ U

/-- A step of `guardedE` is a step of `GStep` with those environment rows, ungated and with no
transition split, and the reverse. -/
theorem guardedE_step_iff {U L E : List Stubborn.Row} {a b : AMarking} :
    StepRed (guardedE U L E) a b ↔
      GStep U L E (fun _ => false) (fun _ => True) (fun _ _ => True) ⟨a, []⟩ ⟨b, []⟩ := by
  constructor
  · rintro ⟨r, hr, hen, rfl⟩
    have hE : r ∈ E → GStep U L E (fun _ => false) (fun _ => True) (fun _ _ => True) ⟨a, []⟩
        ⟨fireAD a r.1 r.2, []⟩ := fun he => GStep.env ⟨a, []⟩ r he trivial trivial hen
    rcases dead_or_live U a with hd | hl
    · rw [guardedE, phase_dead hd] at hr
      rcases List.mem_append.mp hr with hr | hr
      · exact GStep.listed ⟨a, []⟩ r hr trivial ⟨rfl, hd⟩ hen
      · exact hE hr
    · rw [guardedE, phase_live hl] at hr
      rcases List.mem_append.mp hr with hr | hr
      · exact hE hr
      · exact GStep.net _ _ (InFlight.SStep.atomic ⟨a, []⟩ r hr rfl trivial hen)
  · intro h
    show StepAD (guardedE U L E a) a b
    cases h with
    | net _ h =>
      cases h with
      | atomic r hr _ _ hen =>
        rw [guardedE, phase_live ⟨r, hr, hen⟩]
        exact ⟨r, List.mem_append_right _ hr, hen, rfl⟩
      | complete _ _ _ hin => exact absurd hin List.not_mem_nil
    | env r he _ _ hen =>
      rcases dead_or_live U a with hd | hl
      · rw [guardedE, phase_dead hd]
        exact ⟨r, List.mem_append_right _ he, hen, rfl⟩
      · rw [guardedE, phase_live hl]
        exact ⟨r, List.mem_append_left _ he, hen, rfl⟩
    | listed r hr _ hrest hen =>
      rw [guardedE, phase_dead hrest.2]
      exact ⟨r, List.mem_append_left _ hr, hen, rfl⟩

/-- The arrival `b → e` of one token, on places `p = 0`, `r = 1`, `b = 2`, `e = 3`, `q = 4`,
`s = 5`, `bad = 6`. -/
def arrJ : Stubborn.Row := plainRow "arrive" [2] [3]
/-- Unlisted `u: p → q`. -/
def uJ : Stubborn.Row := plainRow "u" [0] [4]
/-- Unlisted `j: e + r → bad`. -/
def jJ : Stubborn.Row := plainRow "j" [3, 1] [6]
/-- Listed `next: r → s`. -/
def nextJ : Stubborn.Row := plainRow "next" [1] [5]

/-- **A stubborn set over arrivals and unlisted rows loses a dead marking.** From
`{p: 1, r: 1, b: 1}`, where `b` is the arrival still to come, the set of `arrive` is
`{arrive, j}`. Expanding `arrive` alone enables `j`, which holds `next` back until it has taken
`r`: every run ends with `bad` marked. In the guarded graph `u` fires, then `next` at rest, and the
arrival comes last: `{e: 1, q: 1, s: 1}` is dead and reachable. `next` is no row of the set's net,
and [VER-024] would call it independent of `arrive`. -/
@[evidence cites "VER-026" "on arrive: b -> e, u: p -> q, j: e + r -> bad with listed next: r -> s from {p: 1, r: 1, b: 1}, a stubborn set over arrivals and unlisted rows where an unlisted row is enabled, with every listed row and arrival elsewhere, never reaches the dead marking {e: 1, q: 1, s: 1} that the guarded graph reaches"]
theorem arrivals_joint_set_loses_dead :
    StubbornFamily ([arrJ] ++ [uJ, jJ]) (firstStub ([arrJ] ++ [uJ, jJ])) ∧
    Relation.ReflTransGen (StepRed (guardedE [uJ, jJ] [nextJ] [arrJ]))
      (mkA [1, 1, 1, 0, 0, 0, 0]) (mkA [0, 0, 0, 1, 1, 1, 0]) ∧
    Dead [arrJ, uJ, jJ, nextJ] (mkA [0, 0, 0, 1, 1, 1, 0]) ∧
    ¬ Relation.ReflTransGen
      (StepRed (phase [uJ, jJ] ([nextJ] ++ [arrJ]) (firstStub ([arrJ] ++ [uJ, jJ]))))
      (mkA [1, 1, 1, 0, 0, 0, 0]) (mkA [0, 0, 0, 1, 1, 1, 0]) := by
  refine ⟨firstStub_family _, ?_, by unfold Dead; decide, fun h => ?_⟩
  · exact runW_reach [[0, 1, 1, 0, 1, 0, 0], [0, 0, 1, 0, 1, 1, 0], [0, 0, 0, 1, 1, 1, 0]] _
      (by decide)
  · have := (reach_closedW (n := 7) (W := [[1, 1, 1, 0, 0, 0, 0], [1, 1, 0, 1, 0, 0, 0],
      [0, 1, 0, 1, 1, 0, 0], [0, 0, 0, 0, 1, 0, 1]]) (by decide) (by decide) h).1
    revert this
    decide

/-- The arrival `b → e`, on places `p = 0`, `b = 1`, `e = 2`, `q = 3`, `bad = 4`, `s = 5`. -/
def arrC : Stubborn.Row := plainRow "arrive" [1] [2]
/-- Unlisted `u: p → q`. -/
def uC : Stubborn.Row := plainRow "u" [0] [3]
/-- Unlisted `w: e + p → bad`. -/
def wC : Stubborn.Row := plainRow "w" [2, 0] [4]
/-- Listed `next: q → s`. -/
def nextC : Stubborn.Row := plainRow "next" [3] [5]

/-- **A stubborn set over the unlisted rows alone loses a dead marking under arrivals.** From
`{p: 1, b: 1}` only `u` is enabled among the unlisted rows, and expanding it takes `p` before the
arrival can enable `w`. The guarded graph reaches the dead marking `{bad: 1}` by the arrival, then
`w`. -/
@[evidence cites "VER-026" "on arrive: b -> e, u: p -> q, w: e + p -> bad with listed next: q -> s from {p: 1, b: 1}, a stubborn set over the unlisted rows where one is enabled, with every listed row and arrival elsewhere, never reaches the dead marking {bad: 1} that the guarded graph reaches"]
theorem arrivals_unlisted_set_loses_dead :
    StubbornFamily [uC, wC] (firstStub [uC, wC]) ∧
    Relation.ReflTransGen (StepRed (guardedE [uC, wC] [nextC] [arrC]))
      (mkA [1, 1, 0, 0, 0, 0]) (mkA [0, 0, 0, 0, 1, 0]) ∧
    Dead [arrC, uC, wC, nextC] (mkA [0, 0, 0, 0, 1, 0]) ∧
    ¬ Relation.ReflTransGen (StepRed (phase [uC, wC] ([nextC] ++ [arrC]) (firstStub [uC, wC])))
      (mkA [1, 1, 0, 0, 0, 0]) (mkA [0, 0, 0, 0, 1, 0]) := by
  refine ⟨firstStub_family _, ?_, by unfold Dead; decide, fun h => ?_⟩
  · exact runW_reach [[1, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0]] _ (by decide)
  · have := (reach_closedW (n := 6) (W := [[1, 1, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0],
      [0, 0, 1, 1, 0, 0], [0, 1, 0, 0, 0, 1], [0, 0, 1, 0, 0, 1]]) (by decide) (by decide) h).1
    revert this
    decide

end Libpetri.Novel.RestTransitions
