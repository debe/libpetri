import Libpetri.Spec.Registry
import Libpetri.Spec.Ears
import Libpetri.Novel.RestTransitions.Stubborn
import Libpetri.Novel.RestTransitions.Witness
import Libpetri.Spec.Text.VER_026

set_option linter.missingDocs true

/-!
# VER-026: Rest transitions (`spec/07-verification.md`)

A listed transition is a step of the host and fires only at rest. Three blocks:

* `VER_026`, the guard and the host: a step relation `R` of the verified net and the predicate `Q`
  "this marking counts as quiescent". The reference is `GStep` of `Novel/RestTransitions.lean`.
* `VER_026_select`, which rows the enumeration route expands at a marking. The reference is
  `ver026Select`, the two-phase selection of `Novel/RestTransitions/Stubborn.lean`.
* `VER_026_config`, which configurations are refused and which nets the ν routes decline.

The rows carry no names and no timing. The sentences on ν-nets are proven in
`Novel/RestTransitions/RouteA.lean`, `RouteB.lean` and `NameBlind.lean` and cited there.
-/

namespace Libpetri.Spec

open Libpetri (AMarking Transition enabledA)
open Libpetri.Novel.ForwardDeposit (fireAD)
open Libpetri.Novel.InFlight Libpetri.Novel.RestTransitions

/-! ## The guard and the host -/

/-- An atomic row: a transition with the deposit of one outcome. -/
abbrev RestRow : Type := Transition × List Libpetri.PlaceId

/-- A step relation of the verified net: from the unlisted rows, the listed rows, the environment
rows, the split set, the terminal gate and the cap of the environment steps, the steps between
states (marking and actions in flight). The shape of `GStep`. -/
abbrev RestStepRel : Type :=
  List RestRow → List RestRow → List RestRow → (String → Bool) → (AMarking → Prop) → (AMarking → RestRow → Prop) →
    XState → XState → Prop

/-- Whether a state counts as quiescent, from the unlisted and the listed rows. -/
abbrev RestQuiet : Type := List RestRow → List RestRow → XState → Prop

/-- **The reference step relation**: the guarded split net. -/
def ver026Step : RestStepRel := GStep

/-- **The reference quiescence**: nothing in flight and no row enabled, listed rows included. -/
def ver026Quiet : RestQuiet := fun U L s => s.pend = [] ∧ ∀ r ∈ U ++ L, enabledA s.a r.1 = false

/- The reference step relation and quiescence are the witness of VER-026's `holds` theorem. -/
#spec_witness ver026Step
#spec_witness ver026Quiet

requirement VER_026
  id "VER-026"
  title "Rest Transitions: the guard and the host"
  kind B
  scope "every route of the verifier that applies the guard, all implementations"
  source verbatim "spec/07-verification.md"
  covers VER_026.s1, VER_026.s2, VER_026.s3, VER_026.s4, VER_026.s5
  reading "Every step of R is a step of the split net over the unlisted rows, an enabled environment step, or the firing of an enabled listed row, in one step, at a state with nothing in flight that enables no unlisted row."
          "Every step of the split net over the unlisted rows and every enabled environment step is a step of R."
          "At a state with nothing in flight that enables no unlisted row, every enabled listed row fires in R, in one step."
          "A state that enables a listed row is not quiescent."
          "For every net that fits the split and every host that injects only at rest: for each state the executor reaches with that host, and each completion of the actions in flight that are not split, R reaches the marking with those outputs deposited."
  assumes "The model is atomic rows (transition and deposit) in three lists: U the rows that block, L the listed rows, E the environment steps. A state is a marking and the actions in flight. In the verified net an action in flight that is split is an enabled completion step, so 'nothing in flight' in line 1 is part of s1 and no clause of its own."
          "Fits states what the split and the environment mode promise: the criterion of VER-004 for the rows not split, environment steps that only take and add tokens, and a cap that a deposit of a row not split does not close (under Bounded(k) no transition deposits into an environment place). It asks nothing of the listed rows, which is s4: line 1 has no step that starts a listed row and completes it later."
          "Line 5 states the executor with its host as HStep: an action starts and completes apart, a listed row fires in one step where the host injects. The third clause of the premise is that the premise holds at the marking the token enters; queued_token_witness shows the need. No firing fails and no action publishes early, as in VER-004. Timing, priorities and names are not modelled, so line 5 covers more runs than a timed executor has. No theorem combines names with actions in flight, beyond the name-blind one (blind_covers_executor)."
          "Whatever its timing, in s1, is that line 1 reads the arcs of a row only. That a delayed or exact transition blocks before its earliest time is a corpus test."
          "*While* rest transitions are listed, the report *shall* name them, state the premise and say that only a route that closes its graph reports a listed transition that never fires. Not in the model: the text of the report, a corpus test."
          "*While* a route reads names ([NU-050] Route A and Route B), a ν-join *shall* block a listed transition only when it is enabled with an eligible name. Not in this model, whose rows carry no names. Cited: on Route B restAt_key and restAt_iff_execQuiescent, on Route A rest_guard_exact."
          "*While* the name-blind pipeline ([NU-050]) decides a net with ν-joins, no ν-join *shall* block a listed transition. Not in this model, whose rows carry no names. Cited: blind_covers_nu and blind_covers_executor; join_in_guard_false_proven shows the need."
          "*If* the counterexample of the name-blind pipeline fires a listed transition at a marking whose counts enable a ν-join, *then* the verifier *shall* answer `Unknown`, naming both, unless Route B decides the property. Not in this model. Cited: blind_step_cases (the two cases are all there is) and confirmed_is_nu_run; name_blind_violated_spurious shows the need."
          "No route *shall* read a listed transition as a mint ([NU-010]), also when it is declared one or takes a token of a budget place. Not in this model. Cited: classifyS_listed_not_mint (Route B) and listed_row_shape (Route A); fresh_host_name_loses_join shows the need."
          "*While* conflict priority applies ([NU-052]), a listed transition *shall* neither prune a transition nor be pruned. Not in this model, which has no priorities. Cited: dominated_append_left and rest_not_dominated; prune_with_listed_loses shows the need."
          "Every route *shall* apply the guard or answer `Unknown` with a reason, except that a route may answer `Proven` from the net without the guard. That a proof may ignore the guard is cited: guarded_sub_split and unguarded_proven_sound, with guarded_linear_bound, guarded_p_invariant and guarded_state_equation. That every other route applies the guard is a corpus test per route."
          "*When* a route answers `Violated`, the counterexample *shall* fire each listed transition only where the guard allows it, unless `counterexampleConfirmed` is `false` ([VER-003]). A run of R fires a listed row only at rest by line 1. That a route reports such a run is a corpus test per route."
          "*While* rest transitions are listed, the key of the state-space cache ([VER-017]) *shall* also include the listed transitions and the injection and decline steps of the `Arrivals` closure, or the verifier *shall* not use the cache. Not in the model: a corpus test (AC7)."
          "*When* a certificate found under the guard is checked, the check *shall* read the step relation under the guard. Not in the model: the certificate check reads SMT-LIB text (AC10)."
          "*While* rest transitions are listed, the timed counterexample check ([VER-023]) *shall* report only a trace that fires each listed transition where the guard allows it. Not in the model: a corpus test per implementation."
          "*While* rest transitions are listed, *when* a graph route closes its graph and no edge of it fires a transition of a listed name, the report *shall* give that name. Not in the model: the text of the report, a corpus test (AC12)."
          "AC1 is VER_026_nonvacuous (3 reachable states, y at most 1) with VER_026_forbids_noGuard (y reaches 2 without the guard)."
          "AC2, AC7, AC10, AC12 and AC13 are corpus tests per implementation."
          "AC3 is in_flight_witness: a host that ignores the action in flight marks bad, and no guarded run does. The report's text is a corpus test."
          "AC4 is line 3, which asks nothing of the other listed rows (VER_026_forbids_oneListed)."
          "AC5 is VER_026_config. AC6 is two_names_do_not_block (Route A), nameless_join_does_not_block (Route B) and blind_covers_nu (name-blind)."
          "AC8: that next stays atomic although k resets in is reset_listed_witness, on another net; the verdicts are a corpus test."
          "AC9 is arrival_blocks_witness on another net: an injection that is always enabled does not hold the listed row back."
          "AC11 is VER_026_select; the class counts are a corpus test."
  signoff "2026-12-25 e2336d82a57970cc ai"
  statement : RestStepRel → RestQuiet → Prop :=
    fun R Q =>
      (∀ U L E sp live cap s s', R U L E sp live cap s s' →
        SStep U sp live s s' ∨
        (∃ e ∈ E, live s.a ∧ cap s.a e ∧ enabledA s.a e.1 = true ∧
          s' = ⟨fireAD s.a e.1 e.2, s.pend⟩) ∨
        (∃ r ∈ L, live s.a ∧ (s.pend = [] ∧ ∀ u ∈ U, enabledA s.a u.1 = false) ∧
          enabledA s.a r.1 = true ∧ s' = ⟨fireAD s.a r.1 r.2, s.pend⟩)) ∧
      (∀ U L E sp live cap s s',
        (SStep U sp live s s' ∨
          ∃ e ∈ E, live s.a ∧ cap s.a e ∧ enabledA s.a e.1 = true ∧
            s' = ⟨fireAD s.a e.1 e.2, s.pend⟩) → R U L E sp live cap s s') ∧
      (∀ U L E sp live cap s, ∀ r ∈ L, live s.a → s.pend = [] →
        (∀ u ∈ U, enabledA s.a u.1 = false) → enabledA s.a r.1 = true →
          R U L E sp live cap s ⟨fireAD s.a r.1 r.2, s.pend⟩) ∧
      (∀ U L s, ∀ r ∈ L, enabledA s.a r.1 = true → ¬ Q U L s) ∧
      (∀ U L E sp live cap (opn : XState → Prop) a0, Fits U E sp live cap →
        (∀ s, opn s → s.pend = [] ∧ ∀ u ∈ U, enabledA s.a u.1 = false) →
        ∀ s, HReach U L E live cap opn a0 s →
          ∀ ds, Completes U (s.pend.filter fun t => !sp t) ds →
            Relation.ReflTransGen (R U L E sp live cap) ⟨a0, []⟩ ⟨addAll s.a ds, s.pend.filter sp⟩)

/- The pinned readable form of this block: a change to the formula shows up as a diff here. -/
/--
info: def Libpetri.Spec.VER_026 : RestStepRel → RestQuiet → Prop :=
fun R Q =>
  (∀ (U L E : List RestRow) (sp : String → Bool) (live : AMarking → Prop) (cap : AMarking → RestRow → Prop)
      (s s' : XState),
      R U L E sp live cap s s' →
        SStep U sp live s s' ∨
          (∃ e ∈ E, live s.a ∧ cap s.a e ∧ enabledA s.a e.1 = true ∧ s' = { a := fireAD s.a e.1 e.2, pend := s.pend }) ∨
            ∃ r ∈ L,
              live s.a ∧
                (s.pend = [] ∧ ∀ u ∈ U, enabledA s.a u.1 = false) ∧
                  enabledA s.a r.1 = true ∧ s' = { a := fireAD s.a r.1 r.2, pend := s.pend }) ∧
    (∀ (U : List Novel.InFlight.Row) (L E : List RestRow) (sp : String → Bool) (live : AMarking → Prop)
        (cap : AMarking → RestRow → Prop) (s s' : XState),
        (SStep U sp live s s' ∨
            ∃ e ∈ E,
              live s.a ∧ cap s.a e ∧ enabledA s.a e.1 = true ∧ s' = { a := fireAD s.a e.1 e.2, pend := s.pend }) →
          R U L E sp live cap s s') ∧
      (∀ (U L E : List RestRow) (sp : String → Bool) (live : AMarking → Prop) (cap : AMarking → RestRow → Prop)
          (s : XState),
          ∀ r ∈ L,
            live s.a →
              s.pend = [] →
                (∀ u ∈ U, enabledA s.a u.1 = false) →
                  enabledA s.a r.1 = true → R U L E sp live cap s { a := fireAD s.a r.1 r.2, pend := s.pend }) ∧
        (∀ (U L : List RestRow) (s : XState), ∀ r ∈ L, enabledA s.a r.1 = true → ¬Q U L s) ∧
          ∀ (U L E : List Novel.InFlight.Row) (sp : String → Bool) (live : AMarking → Prop)
            (cap : AMarking → Novel.InFlight.Row → Prop) (opn : XState → Prop) (a0 : AMarking),
            Fits U E sp live cap →
              (∀ (s : XState), opn s → s.pend = [] ∧ ∀ u ∈ U, enabledA s.a u.1 = false) →
                ∀ (s : XState),
                  HReach U L E live cap opn a0 s →
                    ∀ (ds : List Novel.InFlight.Row),
                      Completes U (List.filter (fun t => !sp t) s.pend) ds →
                        Relation.ReflTransGen (R U L E sp live cap) { a := a0, pend := [] }
                          { a := addAll s.a ds, pend := List.filter sp s.pend }
-/
#guard_msgs in #print VER_026


/-- The guarded split net satisfies VER-026: its steps are the three cases by definition, and it
covers the executor with its host by `rest_covers_executor`. -/
@[evidence holds VER_026]
theorem VER_026_reference : VER_026 ver026Step ver026Quiet := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro U L E sp live cap s s' h
    cases h with
    | net _ h => exact Or.inl h
    | env e he hl hc hen => exact Or.inr (Or.inl ⟨e, he, hl, hc, hen, rfl⟩)
    | listed r hr hl hrest hen => exact Or.inr (Or.inr ⟨r, hr, hl, hrest, hen, rfl⟩)
  · rintro U L E sp live cap s s' (h | ⟨e, he, hl, hc, hen, rfl⟩)
    · exact GStep.net _ _ h
    · exact GStep.env s e he hl hc hen
  · intro U L E sp live cap s r hr hl hp hU hen
    exact GStep.listed s r hr hl ⟨hp, hU⟩ hen
  · intro U L s r hr hen hq
    rw [hq.2 r (List.mem_append_right _ hr)] at hen
    cases hen
  · intro U L E sp live cap opn a0 hF hopn s h ds hds
    exact rest_covers_executor hF hopn h ds hds

/-- **The statement fixes the steps**: every relation that satisfies VER-026 is the guarded split
net. -/
theorem VER_026_exact {R : RestStepRel} {Q : RestQuiet} (h : VER_026 R Q)
    {U L E : List RestRow} {sp : String → Bool} {live : AMarking → Prop} {cap : AMarking → RestRow → Prop}
    {s s' : XState} : R U L E sp live cap s s' ↔ GStep U L E sp live cap s s' := by
  constructor
  · intro hs
    rcases h.1 _ _ _ _ _ _ _ _ hs with h | ⟨e, he, hl, hc, hen, rfl⟩ | ⟨r, hr, hl, hrest, hen, rfl⟩
    · exact GStep.net _ _ h
    · exact GStep.env s e he hl hc hen
    · exact GStep.listed s r hr hl hrest hen
  · intro hs
    cases hs with
    | net _ h' => exact h.2.1 _ _ _ _ _ _ _ _ (Or.inl h')
    | env e he hl hc hen => exact h.2.1 _ _ _ _ _ _ _ _ (Or.inr ⟨e, he, hl, hc, hen, rfl⟩)
    | listed r hr hl hrest hen => exact h.2.2.1 _ _ _ _ _ _ _ r hr hl hrest.1 hrest.2 hen

/-- The same for runs. -/
theorem VER_026_reach {R : RestStepRel} {Q : RestQuiet} (h : VER_026 R Q)
    {U L E : List RestRow} {sp : String → Bool} {live : AMarking → Prop} {cap : AMarking → RestRow → Prop}
    {s s' : XState} (hr : Relation.ReflTransGen (R U L E sp live cap) s s') :
    Relation.ReflTransGen (GStep U L E sp live cap) s s' :=
  Relation.ReflTransGen.lift id (fun _ _ hs => (VER_026_exact h).mp hs) _ _ hr

open Witness

/-- **Non-vacuous (AC1).** On `a: in → y + ans`, `c: y →`, `next: ans → in` from `{in: 1}` the
reference reaches exactly 3 states, `y` holds at most one token in each, and the state `{ans: 1}`
that enables only `next` is not quiescent. -/
@[evidence nonvacuous VER_026]
theorem VER_026_nonvacuous :
    Fits rowsT [] spNone liveW capAny ∧
      (∃ l : List XState, l.length = 3 ∧ l.Nodup ∧
        ∀ s, Relation.ReflTransGen (ver026Step rowsT listedT [] spNone liveW capAny) ⟨a0T, []⟩ s ↔
          s ∈ l) ∧
      (∀ s, Relation.ReflTransGen (ver026Step rowsT listedT [] spNone liveW capAny) ⟨a0T, []⟩ s →
        s.a 1 ≤ 1) ∧
      ¬ ver026Quiet rowsT listedT ⟨a2T, []⟩ ∧ ver026Quiet rowsT [] ⟨a2T, []⟩ := by
  refine ⟨fitsT, guarded_turn_three, guarded_turn_bound, ?_, ⟨rfl, by decide⟩⟩
  exact VER_026_reference.2.2.2.1 rowsT listedT ⟨a2T, []⟩ (nextT, [0]) (by simp [listedT])
    (by decide)

/-- A verifier without the guard: a listed row is one more unlisted row. -/
def ver026_noGuard : RestStepRel := fun U L E sp live cap =>
  GStep (U ++ L) [] E sp live cap

/-- **✗ No guard.** `y` reaches 2 on the net of AC1. -/
@[evidence forbids VER_026]
theorem VER_026_forbids_noGuard (Q : RestQuiet) : ¬ VER_026 ver026_noGuard Q := by
  intro h
  obtain ⟨x, hx, h2⟩ := unguarded_two
  have := guarded_turn_bound x (VER_026_reach h hx)
  omega

/-- A verifier whose guard counts the environment steps. -/
def ver026_arrivalsBlock : RestStepRel := fun U L E sp live cap s s' =>
  SStep U sp live s s' ∨
  (∃ e ∈ E, live s.a ∧ cap s.a e ∧ enabledA s.a e.1 = true ∧
    s' = ⟨fireAD s.a e.1 e.2, s.pend⟩) ∨
  ∃ r ∈ L, live s.a ∧ AtRest (U ++ E) s ∧ enabledA s.a r.1 = true ∧
    s' = ⟨fireAD s.a r.1 r.2, s.pend⟩

/-- **✗ A possible arrival blocks.** With an injection that is always enabled the listed row never
fires, although the host may inject. -/
@[evidence forbids VER_026]
theorem VER_026_forbids_arrivalsBlock (Q : RestQuiet) : ¬ VER_026 ver026_arrivalsBlock Q := by
  intro h
  have hs := h.2.2.1 rowsA listedA envA spNone liveW capAny ⟨a0A, []⟩ (nextA, [2])
    (by simp [listedA]) trivial rfl (by decide) (by decide)
  rcases hs with hs | ⟨e, he, -, -, -, hs⟩ | ⟨r, -, -, hrest, -⟩
  · generalize (⟨fireAD a0A nextA [2], []⟩ : XState) = x at hs
    cases hs with
    | atomic r hr _ _ hen =>
      rw [List.mem_singleton.mp hr] at hen
      revert hen
      decide
    | start r hr _ _ hen =>
      rw [List.mem_singleton.mp hr] at hen
      revert hen
      decide
    | complete r _ _ hin => exact absurd hin List.not_mem_nil
  · rw [List.mem_singleton.mp he] at hs
    have := congrFun (congrArg XState.a hs) 2
    revert this
    decide
  · exact never_rest_with_arrivals _ hrest

/-- A verifier that lets only the first enabled listed row fire. -/
def ver026_oneListed : RestStepRel := fun U L E sp live cap =>
  GStep U (L.take 1) E sp live cap

/-- **✗ One listed row holds back another.** With `c` and `next` listed and `{y: 1, ans: 1}`, only
`c` may fire. -/
@[evidence forbids VER_026]
theorem VER_026_forbids_oneListed (Q : RestQuiet) : ¬ VER_026 ver026_oneListed Q := by
  intro h
  have hs : GStep [] [(cT, [])] [] spNone liveW capAny ⟨a1T, []⟩ ⟨fireAD a1T nextT [0], []⟩ :=
    h.2.2.1 [] [(cT, []), (nextT, [0])] [] spNone liveW capAny ⟨a1T, []⟩ (nextT, [0]) (by simp)
      trivial rfl (by simp) (by decide)
  generalize hx : (⟨fireAD a1T nextT [0], []⟩ : XState) = x at hs
  cases hs with
  | net _ hs =>
    cases hs with
    | atomic r hr _ _ _ => exact absurd hr List.not_mem_nil
    | start r hr _ _ _ => exact absurd hr List.not_mem_nil
    | complete r hr _ _ => exact absurd hr List.not_mem_nil
  | env e he _ _ _ => exact absurd he List.not_mem_nil
  | listed r hr _ _ _ =>
    rw [List.mem_singleton.mp hr] at hx
    have := congrFun (congrArg XState.a hx) 0
    revert this
    decide

/-- A verifier that calls a state quiescent where no unlisted row is enabled. -/
def ver026_quietUnlisted : RestQuiet := fun U _ s => AtRest U s

/-- **✗ Rest counts as quiescent.** The end of a turn, where the host injects next, would be a
deadlock. -/
@[evidence forbids VER_026]
theorem VER_026_forbids_quietUnlisted (R : RestStepRel) : ¬ VER_026 R ver026_quietUnlisted := by
  intro h
  exact h.2.2.2.1 rowsT listedT ⟨a2T, []⟩ (nextT, [0]) (by simp [listedT]) (by decide)
    ⟨rfl, by decide⟩

/-! ## The rows the enumeration route expands -/

/-- What the enumeration route expands at a marking, from the unlisted rows, the listed rows, the
steps of the `Arrivals` closure and the stubborn set chosen among the unlisted rows. -/
abbrev RestSelect : Type :=
  List RestRow → List RestRow → List RestRow → (AMarking → List RestRow) → AMarking → List RestRow

/-- **The reference selection**: two phases, and the full guarded graph under `Arrivals`. -/
def ver026Select : RestSelect := fun U L E stub =>
  if E = [] then phase U L stub else guardedE U L E

/- The reference selection is the witness of the block's `holds` theorem. -/
#spec_witness ver026Select

requirement VER_026_select
  id "VER-026"
  title "Rest Transitions: what the enumeration route expands"
  kind F
  scope "the enumeration route of VER-017 for a quiescence property with the reduction of VER-024 on, all implementations"
  source verbatim "spec/07-verification.md"
  covers VER_026.s19, VER_026.s20
  reading "Without arrival steps, a marking that enables an unlisted row expands the stubborn set chosen among the unlisted rows."
          "Without arrival steps, a marking that enables no unlisted row expands the listed rows, all of them."
          "With arrival steps and a listed row, a marking that enables an unlisted row expands every unlisted row and every arrival step."
          "With arrival steps and a listed row, a marking that enables no unlisted row expands every listed row and every arrival step."
          "Without arrival steps, for every stubborn family over the unlisted rows, every marking that enables no row and that the guarded graph reaches is reached by the expanded rows."
  assumes "A set of rows is expanded by firing each row of it that is enabled (StepRed). The route picks transitions with all their outcomes; here a set is a set of rows. With no transition listed and arrival steps the block says nothing: the net is then a closed net like any other, and VER-024 applies."
          "That the reduced graph reaches nothing else is rest_reduced_reach_sound; that the build then decides quiescence is rest_reduced_enumeration_exact_quiescence. The Arrivals sentence is a restriction and not a need that is proven here: arrivals_joint_set_loses_dead and arrivals_unlisted_set_loses_dead refute two selections, and another could be exact."
  signoff "2026-12-25 fff25bbfe00f2601 ai"
  statement : RestSelect → Prop :=
    fun S =>
      (∀ U L stub a, (∃ r ∈ U, enabledA a r.1 = true) → S U L [] stub a = stub a) ∧
      (∀ U L stub a, (∀ r ∈ U, enabledA a r.1 = false) → S U L [] stub a = L) ∧
      (∀ U L E stub a, L ≠ [] → E ≠ [] → (∃ r ∈ U, enabledA a r.1 = true) →
        ∀ r, r ∈ S U L E stub a ↔ r ∈ U ∨ r ∈ E) ∧
      (∀ U L E stub a, L ≠ [] → E ≠ [] → (∀ r ∈ U, enabledA a r.1 = false) →
        ∀ r, r ∈ S U L E stub a ↔ r ∈ L ∨ r ∈ E) ∧
      (∀ U L stub a0 d, Novel.Stubborn.StubbornFamily U stub →
        Relation.ReflTransGen (Novel.Stubborn.StepRed (guarded U L)) a0 d →
        (∀ r ∈ U ++ L, enabledA d r.1 = false) →
          Relation.ReflTransGen (Novel.Stubborn.StepRed (S U L [] stub)) a0 d)

/- The pinned readable form of this block: a change to the formula shows up as a diff here. -/
/--
info: def Libpetri.Spec.VER_026_select : RestSelect → Prop :=
fun S =>
  (∀ (U L : List RestRow) (stub : AMarking → List RestRow) (a : AMarking),
      (∃ r ∈ U, enabledA a r.1 = true) → S U L [] stub a = stub a) ∧
    (∀ (U L : List RestRow) (stub : AMarking → List RestRow) (a : AMarking),
        (∀ r ∈ U, enabledA a r.1 = false) → S U L [] stub a = L) ∧
      (∀ (U L E : List RestRow) (stub : AMarking → List RestRow) (a : AMarking),
          L ≠ [] → E ≠ [] → (∃ r ∈ U, enabledA a r.1 = true) → ∀ (r : RestRow), r ∈ S U L E stub a ↔ r ∈ U ∨ r ∈ E) ∧
        (∀ (U L E : List RestRow) (stub : AMarking → List RestRow) (a : AMarking),
            L ≠ [] → E ≠ [] → (∀ r ∈ U, enabledA a r.1 = false) → ∀ (r : RestRow), r ∈ S U L E stub a ↔ r ∈ L ∨ r ∈ E) ∧
          ∀ (U L : List Novel.Stubborn.Row) (stub : AMarking → List Novel.Stubborn.Row) (a0 d : AMarking),
            Novel.Stubborn.StubbornFamily U stub →
              Relation.ReflTransGen (Novel.Stubborn.StepRed (guarded U L)) a0 d →
                (∀ r ∈ U ++ L, enabledA d r.1 = false) →
                  Relation.ReflTransGen (Novel.Stubborn.StepRed (S U L [] stub)) a0 d
-/
#guard_msgs in #print VER_026_select


/-- The two-phase selection satisfies the block; the last line is `rest_reduced_preserves_dead`. -/
@[evidence holds VER_026_select]
theorem VER_026_select_reference : VER_026_select ver026Select := by
  refine ⟨fun U L stub a h => ?_, fun U L stub a h => ?_, fun U L E stub a _ hE h r => ?_,
    fun U L E stub a _ hE h r => ?_, fun U L stub a0 d hF hr hd => ?_⟩
  · rw [ver026Select, if_pos rfl]; exact phase_live h
  · rw [ver026Select, if_pos rfl]; exact phase_dead h
  · rw [ver026Select, if_neg hE, guardedE, phase_live h, List.mem_append, or_comm]
  · rw [ver026Select, if_neg hE, guardedE, phase_dead h, List.mem_append]
  · have : ver026Select U L [] stub = phase U L stub := by rw [ver026Select, if_pos rfl]
    rw [this]
    exact rest_reduced_preserves_dead hF hr hd

/-- A selection that expands the first listed row only. -/
def ver026_selectFirst : RestSelect := fun U L _ stub => phase U (L.take 1) stub

/-- **✗ A stubborn set of one among the listed rows.** -/
@[evidence forbids VER_026_select]
theorem VER_026_select_forbids_first : ¬ VER_026_select ver026_selectFirst := by
  intro h
  have := h.2.1 [] [(cT, []), (nextT, [0])] (fun _ => []) a1T (by simp)
  revert this
  rw [ver026_selectFirst, phase_dead (fun _ h => absurd h List.not_mem_nil)]
  intro this
  have := congrArg List.length this
  simp at this

/-- A selection that reduces under `Arrivals` too and takes the arrivals only at rest. -/
def ver026_selectArrivals : RestSelect := fun U L E stub => phase U (L ++ E) stub

/-- **✗ The reduction under `Arrivals`**: the arrivals are left out where an unlisted row is
enabled. -/
@[evidence forbids VER_026_select]
theorem VER_026_select_forbids_arrivals : ¬ VER_026_select ver026_selectArrivals := by
  intro h
  have hl : ∃ r ∈ rowsT, enabledA a0T r.1 = true := ⟨(aT, [1, 2]), by simp [rowsT], by decide⟩
  have := (h.2.2.1 rowsT listedT envT (fun _ => []) a0T (by simp [listedT]) (by simp [envT]) hl
    (injT, [0])).mpr
    (Or.inr (by simp [envT]))
  rw [ver026_selectArrivals, phase_live hl] at this
  exact absurd this List.not_mem_nil

/-! ## What is refused -/

/-- The firing interval of a transition, by its constructor. -/
inductive RestTiming
  /-- No constraint. -/
  | immediate
  /-- Fires no earlier than a delay. -/
  | delayed
  /-- Fires at one instant, late when the executor is late. -/
  | exact
  /-- Reaped past its latest bound. -/
  | deadline
  /-- Reaped past its latest bound. -/
  | window
  deriving DecidableEq

/-- What the refusals read of a transition. -/
structure RestTrans where
  /-- Its name. -/
  name : String
  /-- Its timing. -/
  timing : RestTiming
  /-- Whether it is a ν-join ([NU-020]). -/
  join : Bool
  /-- A coloured place it writes ([NU-051]), if any. -/
  coloured : Option String
  /-- An environment place on which it has an input, read or inhibitor arc, if any. -/
  envArc : Option String
  deriving DecidableEq

/-- What the refusals read of a call. -/
structure RestCall where
  /-- The transitions of the net. -/
  net : List RestTrans
  /-- The option. -/
  listed : List String
  /-- Whether the call verifies against an open-net contract ([VER-022]). -/
  openNet : Bool
  /-- Whether environment places are registered under `AlwaysAvailable` or `Bounded(k)`. -/
  inexhaustible : Bool

/-- The answer of the configuration check. -/
inductive RestAnswer
  /-- The configuration is rejected for this name. -/
  | unknownName (n : String)
  /-- The configuration is rejected: an open-net contract. -/
  | openNet
  /-- `Unknown` on every route, naming this transition. -/
  | unknown (n : String)
  /-- The routes run. -/
  | run
  deriving DecidableEq

/-- The routes that read names. -/
inductive NuRoute
  /-- Route A, the coloured encoding. -/
  | A
  /-- Route B, the name state-class graph. -/
  | B
  deriving DecidableEq

/-- Whether a transition makes the configuration `Unknown`, given the option. -/
def restRefused (listed : List String) (t : RestTrans) : Bool :=
  if listed.contains t.name then t.timing != .immediate || t.join
  else t.timing == .deadline || t.timing == .window

/-- **The reference configuration check.** -/
def ver026Check : RestCall → RestAnswer := fun c =>
  if c.listed = [] then .run
  else match c.listed.find? fun n => !(c.net.any fun t => t.name == n) with
    | some n => .unknownName n
    | none => if c.openNet then .openNet else match c.net.find? (restRefused c.listed) with
      | some t => .unknown t.name
      | none => .run

/-- **The reference decline** of a route that reads names: the place it names, if it declines. -/
def ver026Decline : NuRoute → RestCall → Option String := fun ρ c =>
  match c.net.findSome? fun t => if c.listed.contains t.name then t.coloured else none with
  | some p => some p
  | none =>
    if ρ = .B ∧ c.inexhaustible = true ∧ c.listed ≠ [] then
      c.net.findSome? fun t => if c.listed.contains t.name then none else t.envArc
    else none

/- The reference check and decline are the witness of the block's `holds` theorem. -/
#spec_witness ver026Check
#spec_witness ver026Decline

requirement VER_026_config
  id "VER-026"
  title "Rest Transitions: what is refused"
  kind F
  scope "the configuration check of the verifier and the ν routes, all implementations"
  source verbatim "spec/07-verification.md"
  covers VER_026.s7, VER_026.s8, VER_026.s9, VER_026.s14, VER_026.s15
  reading "With no transition listed, nothing is refused and no route declines."
          "With an open-net contract, the configuration is rejected, for the contract or for an unknown name."
          "With an unknown name, the configuration is rejected, naming a listed name the net does not have, also with an open-net contract."
          "Otherwise, with a transition listed: the answer is Unknown and names a refused transition when there is one, and the routes run when there is none. Refused are a listed transition that is not immediate or is a ν-join, and an unlisted one with a deadline or a window."
          "A route that reads names declines for a place only when a listed transition writes that coloured place, or, on Route B under AlwaysAvailable or Bounded(k), when an unlisted transition has an input, read or inhibitor arc on that environment place."
          "It does decline when there is such a place."
  assumes "A call with an open-net contract and an unknown name is rejected for the name: s7 asks for the name and s9 only for a rejection. The texts of the reasons are corpus tests. That Unknown is the answer of every route is the place of the check: before the routes. That no option changes the check (assumeNoReaping) is read off its input, which has no such field."
          "The transitions of the model have distinct names, so the name of a refused transition finds it. Two transitions of one name (CORE-021) are listed and refused together; that is not in the model. A transition carries at most one coloured and one environment place here: which of several the reason names is open."
          "Why Route B declines is env_fed_blocker_loses_listed and why a coloured output does is fresh_host_name_loses_join."
  signoff "2026-12-25 457088106853ee75 ai"
  statement : (RestCall → RestAnswer) → (NuRoute → RestCall → Option String) → Prop :=
    fun C D =>
      (∀ c, c.listed = [] → C c = .run ∧ ∀ ρ, D ρ c = none) ∧
      (∀ c, c.listed ≠ [] → c.openNet = true →
        C c = .openNet ∨ ∃ n ∈ c.listed, (∀ t ∈ c.net, t.name ≠ n) ∧ C c = .unknownName n) ∧
      (∀ c, (∃ n ∈ c.listed, ∀ t ∈ c.net, t.name ≠ n) →
        ∃ n ∈ c.listed, (∀ t ∈ c.net, t.name ≠ n) ∧ C c = .unknownName n) ∧
      (∀ c, c.listed ≠ [] → c.openNet = false → (∀ n ∈ c.listed, ∃ t ∈ c.net, t.name = n) →
        ((∃ t ∈ c.net, C c = .unknown t.name ∧
            ((t.name ∈ c.listed ∧ (t.timing ≠ .immediate ∨ t.join = true)) ∨
              (t.name ∉ c.listed ∧ (t.timing = .deadline ∨ t.timing = .window)))) ∨
          (C c = .run ∧ ∀ t ∈ c.net,
            (t.name ∈ c.listed → t.timing = .immediate ∧ t.join = false) ∧
              (t.name ∉ c.listed → t.timing ≠ .deadline ∧ t.timing ≠ .window)))) ∧
      (∀ ρ c p, D ρ c = some p →
        (∃ t ∈ c.net, t.name ∈ c.listed ∧ t.coloured = some p) ∨
          (ρ = .B ∧ c.inexhaustible = true ∧ ∃ t ∈ c.net, t.name ∉ c.listed ∧ t.envArc = some p)) ∧
      (∀ ρ c, c.listed ≠ [] →
        ((∃ t ∈ c.net, t.name ∈ c.listed ∧ t.coloured ≠ none) ∨
          (ρ = .B ∧ c.inexhaustible = true ∧ ∃ t ∈ c.net, t.name ∉ c.listed ∧ t.envArc ≠ none)) →
        D ρ c ≠ none)

/- The pinned readable form of this block: a change to the formula shows up as a diff here. -/
/--
info: def Libpetri.Spec.VER_026_config : (RestCall → RestAnswer) → (NuRoute → RestCall → Option String) → Prop :=
fun C D =>
  (∀ (c : RestCall), c.listed = [] → C c = RestAnswer.run ∧ ∀ (ρ : NuRoute), D ρ c = none) ∧
    (∀ (c : RestCall),
        c.listed ≠ [] →
          c.openNet = true →
            C c = RestAnswer.openNet ∨ ∃ n ∈ c.listed, (∀ t ∈ c.net, t.name ≠ n) ∧ C c = RestAnswer.unknownName n) ∧
      (∀ (c : RestCall),
          (∃ n ∈ c.listed, ∀ t ∈ c.net, t.name ≠ n) →
            ∃ n ∈ c.listed, (∀ t ∈ c.net, t.name ≠ n) ∧ C c = RestAnswer.unknownName n) ∧
        (∀ (c : RestCall),
            c.listed ≠ [] →
              c.openNet = false →
                (∀ n ∈ c.listed, ∃ t ∈ c.net, t.name = n) →
                  (∃ t ∈ c.net,
                      C c = RestAnswer.unknown t.name ∧
                        (t.name ∈ c.listed ∧ (t.timing ≠ RestTiming.immediate ∨ t.join = true) ∨
                          t.name ∉ c.listed ∧ (t.timing = RestTiming.deadline ∨ t.timing = RestTiming.window))) ∨
                    C c = RestAnswer.run ∧
                      ∀ t ∈ c.net,
                        (t.name ∈ c.listed → t.timing = RestTiming.immediate ∧ t.join = false) ∧
                          (t.name ∉ c.listed → t.timing ≠ RestTiming.deadline ∧ t.timing ≠ RestTiming.window)) ∧
          (∀ (ρ : NuRoute) (c : RestCall) (p : String),
              D ρ c = some p →
                (∃ t ∈ c.net, t.name ∈ c.listed ∧ t.coloured = some p) ∨
                  ρ = NuRoute.B ∧ c.inexhaustible = true ∧ ∃ t ∈ c.net, t.name ∉ c.listed ∧ t.envArc = some p) ∧
            ∀ (ρ : NuRoute) (c : RestCall),
              c.listed ≠ [] →
                ((∃ t ∈ c.net, t.name ∈ c.listed ∧ t.coloured ≠ none) ∨
                    ρ = NuRoute.B ∧ c.inexhaustible = true ∧ ∃ t ∈ c.net, t.name ∉ c.listed ∧ t.envArc ≠ none) →
                  D ρ c ≠ none
-/
#guard_msgs in #print VER_026_config


/-- A refused transition, spelled out. -/
theorem restRefused_iff {l : List String} {t : RestTrans} : restRefused l t = true ↔
    (t.name ∈ l ∧ (t.timing ≠ .immediate ∨ t.join = true)) ∨
      (t.name ∉ l ∧ (t.timing = .deadline ∨ t.timing = .window)) := by
  by_cases h : t.name ∈ l <;> simp [restRefused, h]

/-- The reference check rejects an unknown name, naming one. -/
theorem ver026Check_unknown {c : RestCall}
    (h : ∃ n ∈ c.listed, ∀ t ∈ c.net, t.name ≠ n) :
    ∃ n ∈ c.listed, (∀ t ∈ c.net, t.name ≠ n) ∧ ver026Check c = .unknownName n := by
  obtain ⟨n, hn, hne⟩ := h
  have hl : c.listed ≠ [] := List.ne_nil_of_mem hn
  cases hf : c.listed.find? fun n => !(c.net.any fun t => t.name == n) with
  | none =>
    have := List.find?_eq_none.mp hf n hn
    simp only [Bool.not_eq_true', Bool.not_eq_false, List.any_eq_true, beq_iff_eq] at this
    obtain ⟨t, ht, he⟩ := this
    exact absurd he (hne t ht)
  | some k =>
    refine ⟨k, List.mem_of_find?_eq_some hf, ?_, by simp [ver026Check, hl, hf]⟩
    have := List.find?_some hf
    simpa using this

/-- The reference check and decline satisfy the block. -/
@[evidence holds VER_026_config]
theorem VER_026_config_reference : VER_026_config ver026Check ver026Decline := by
  refine ⟨fun c h => ⟨by simp [ver026Check, h], fun ρ => ?_⟩, fun c hl ho => ?_,
    fun _ h => ver026Check_unknown h,
    fun c hl ho hk => ?_, fun ρ c p h => ?_, fun ρ c hl h => ?_⟩
  · have : (c.net.findSome? fun t => if c.listed.contains t.name then t.coloured else none) = none :=
      List.findSome?_eq_none_iff.mpr fun t _ => by simp [h]
    unfold ver026Decline
    rw [this]
    simp [h]
  · cases hf : c.listed.find? fun n => !(c.net.any fun t => t.name == n) with
    | none => exact Or.inl (by simp [ver026Check, hl, ho, hf])
    | some k =>
      refine Or.inr (ver026Check_unknown ⟨k, List.mem_of_find?_eq_some hf, ?_⟩)
      simpa using List.find?_some hf
  · have hf : (c.listed.find? fun n => !(c.net.any fun t => t.name == n)) = none :=
      List.find?_eq_none.mpr fun n hn => by
        obtain ⟨t, ht, he⟩ := hk n hn
        simpa using ⟨t, ht, he⟩
    cases hg : c.net.find? (restRefused c.listed) with
    | some t =>
      exact Or.inl ⟨t, List.mem_of_find?_eq_some hg, by simp [ver026Check, hl, ho, hf, hg],
        restRefused_iff.mp (List.find?_some hg)⟩
    | none =>
      refine Or.inr ⟨by simp [ver026Check, hl, ho, hf, hg], fun t ht => ?_⟩
      have hn := fun hc => List.find?_eq_none.mp hg t ht (restRefused_iff.mpr hc)
      refine ⟨fun hm => ⟨by_contra fun h1 => hn (Or.inl ⟨hm, Or.inl h1⟩), ?_⟩,
        fun hm => ⟨fun h1 => hn (Or.inr ⟨hm, Or.inl h1⟩), fun h1 => hn (Or.inr ⟨hm, Or.inr h1⟩)⟩⟩
      exact Bool.eq_false_iff.mpr fun h1 => hn (Or.inl ⟨hm, Or.inr h1⟩)
  · unfold ver026Decline at h
    split at h
    · next q hq =>
      cases h
      obtain ⟨t, ht, he⟩ := List.exists_of_findSome?_eq_some hq
      by_cases hm : t.name ∈ c.listed
      · exact Or.inl ⟨t, ht, hm, by simpa [hm] using he⟩
      · simp [hm] at he
    · split at h
      · next hc =>
        obtain ⟨t, ht, he⟩ := List.exists_of_findSome?_eq_some h
        by_cases hm : t.name ∈ c.listed
        · simp [hm] at he
        · exact Or.inr ⟨hc.1, hc.2.1, t, ht, hm, by simpa [hm] using he⟩
      · cases h
  · unfold ver026Decline
    split
    · simp
    · next hq =>
      rcases h with ⟨t, ht, hm, hc⟩ | ⟨hρ, hi, t, ht, hm, hc⟩
      · have := List.findSome?_eq_none_iff.mp hq t ht
        simp [hm] at this
        exact absurd this hc
      · rw [if_pos ⟨hρ, hi, hl⟩]
        intro hn
        have := List.findSome?_eq_none_iff.mp hn t ht
        simp [hm] at this
        exact absurd this hc

/-- An immediate transition with nothing to refuse. -/
def restPlain (n : String) : RestTrans := ⟨n, .immediate, false, none, none⟩

/-- **AC5, and what is not refused**: the configuration check on small calls. -/
theorem ver026_ac5 :
    ver026Check ⟨[restPlain "a"], ["b"], false, false⟩ = .unknownName "b" ∧
      ver026Check ⟨[restPlain "a", { restPlain "b" with join := true }], ["b"], false, false⟩ =
        .unknown "b" ∧
      ver026Check ⟨[restPlain "a", { restPlain "b" with timing := .delayed }], ["b"], false, false⟩ =
        .unknown "b" ∧
      ver026Check ⟨[{ restPlain "a" with timing := .deadline }, restPlain "b"], ["b"], false, false⟩ =
        .unknown "a" ∧
      ver026Check ⟨[{ restPlain "a" with timing := .delayed },
        { restPlain "c" with timing := .exact }, restPlain "b"], ["b"], false, false⟩ = .run ∧
      ver026Check ⟨[restPlain "b"], ["b"], true, false⟩ = .openNet ∧
      ver026Check ⟨[restPlain "a"], ["b"], true, false⟩ = .unknownName "b" := by
  decide

/-- A check that lets an unlisted deadline pass. -/
def ver026_ignoresReaping : RestCall → RestAnswer := fun c =>
  match ver026Check c with
  | .unknown n => if c.listed.contains n then .unknown n else .run
  | r => r

/-- **✗ An unlisted deadline passes.** A late executor stops where the deadline is reaped, and a
host that reads the stop as rest injects there. -/
@[evidence forbids VER_026_config]
theorem VER_026_config_forbids_ignoresReaping (D : NuRoute → RestCall → Option String) :
    ¬ VER_026_config ver026_ignoresReaping D := by
  intro h
  have := h.2.2.2.1
    ⟨[{ restPlain "a" with timing := .deadline }, restPlain "b"], ["b"], false, false⟩
    (by simp) rfl (by simp [restPlain])
  rcases this with ⟨t, -, ht, -⟩ | ⟨-, ht⟩
  · have hr : ver026_ignoresReaping
        ⟨[{ restPlain "a" with timing := .deadline }, restPlain "b"], ["b"], false, false⟩ =
          .run := by decide
    rw [hr] at ht
    cases ht
  · exact ((ht _ List.mem_cons_self).2 (by simp [restPlain])).1 rfl

/-- A decline that asks only about coloured outputs. -/
def ver026_ignoresEnv : NuRoute → RestCall → Option String := fun _ c =>
  ver026Decline .A c

/-- **✗ Route B reads an environment place it does not count.** -/
@[evidence forbids VER_026_config]
theorem VER_026_config_forbids_ignoresEnv (C : RestCall → RestAnswer) :
    ¬ VER_026_config C ver026_ignoresEnv := by
  intro h
  exact h.2.2.2.2.2 .B
    ⟨[{ restPlain "a" with envArc := some "e" }, restPlain "b"], ["b"], false, true⟩ (by simp)
    (Or.inr ⟨rfl, rfl, _, List.mem_cons_self, by simp [restPlain], by simp⟩) (by decide)

end Libpetri.Spec
