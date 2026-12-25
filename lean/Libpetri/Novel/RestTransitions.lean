import Libpetri.Novel.InFlight

/-!
# Rest transitions: a host step that waits for rest ([VER-026])

`rest_transitions` names transitions that stand for a step of the **host**, not of the net: the
host takes a turn's answer and injects the next input, and it does so only at rest. The verifier
fires a listed transition only where no unlisted transition is enabled. This module proves that
the guard loses no run of a host that keeps the premise, over the in-flight model of
`InFlight.lean`.

## The model

The rows of the net are three lists: `U`, the unlisted transitions; `L`, the listed ones; `E`,
the environment steps (an injection of `AlwaysAvailable` or `Bounded(k)`, or an arrival or a
decline of the `Arrivals` closure, [VER-006]), each gated by `cap` (the cap of `Bounded(k)`).

* `HStep`, **the executor with its host**: a step of the executor over `U` (`XStep`: actions start
  and complete apart), an environment step, or a host step, which fires a row of `L` in one step
  where `opn` says the host injects.
* `GStep`, **the guarded split net**: a step of the split net over `U` (`SStep`), an environment
  step, or a firing of a row of `L` at a state `AtRest`.
* `AtRest U s`: no row of `U` is enabled and nothing is in flight. In the split net the second
  half is no extra clause: `inflight:<t>` marked enables `complete:<t>`, an unlisted transition.
  `E` does not occur in it: a possible arrival never blocks a listed transition.

The host premise is `∀ s, opn s → AtRest U s`: at the marking the injected token enters, no
unlisted transition is enabled, no action (split or not) is in flight. That the marking is the one
the token *enters* is the third clause of the premise: an accepted token queued ahead of it has
landed by then. A host may be stricter; the hypothesis is one implication.

## The Rust

`rest_transitions.rs` holds the guard: `RestGuard::blocks` decides which list a transition is in,
`mark_rest_rows` marks each flat row, and `rest_refusal` refuses what cannot be listed.
`smt_verifier.rs::with_in_flight` leaves every listed transition atomic. The guard is read by the
flat encoding (`smt_encoder.rs::encode_at_rest`), by the bounded run
(`bounded_run.rs::encode_bounded_run`, one guard per step) and by every search and replay that takes
flat steps (`abstract_replay.rs::RestFiring`).
-/

namespace Libpetri.Novel.RestTransitions

open Libpetri Libpetri.Novel.ForwardDeposit Libpetri.Novel.InFlight

/-- No row of `U` is enabled and no action is in flight. -/
def AtRest (U : List Row) (s : XState) : Prop :=
  s.pend = [] ∧ ∀ r ∈ U, enabledA s.a r.1 = false

/-- **The executor with its host and its environment.** `opn` says where the host injects. -/
inductive HStep (U L E : List Row) (live : AMarking → Prop) (cap : AMarking → Row → Prop)
    (opn : XState → Prop) : XState → XState → Prop
  | net (s s' : XState) (h : XStep U live s s') : HStep U L E live cap opn s s'
  | env (s : XState) (e : Row) (he : e ∈ E) (hl : live s.a) (hc : cap s.a e)
      (hen : enabledA s.a e.1 = true) :
      HStep U L E live cap opn s ⟨fireAD s.a e.1 e.2, s.pend⟩
  | host (s : XState) (r : Row) (hr : r ∈ L) (hl : live s.a) (ho : opn s)
      (hen : enabledA s.a r.1 = true) :
      HStep U L E live cap opn s ⟨fireAD s.a r.1 r.2, s.pend⟩

/-- **The guarded split net**: a listed row fires only at rest. -/
inductive GStep (U L E : List Row) (sp : String → Bool) (live : AMarking → Prop)
    (cap : AMarking → Row → Prop) : XState → XState → Prop
  | net (s s' : XState) (h : SStep U sp live s s') : GStep U L E sp live cap s s'
  | env (s : XState) (e : Row) (he : e ∈ E) (hl : live s.a) (hc : cap s.a e)
      (hen : enabledA s.a e.1 = true) :
      GStep U L E sp live cap s ⟨fireAD s.a e.1 e.2, s.pend⟩
  | listed (s : XState) (r : Row) (hr : r ∈ L) (hl : live s.a) (hrest : AtRest U s)
      (hen : enabledA s.a r.1 = true) :
      GStep U L E sp live cap s ⟨fireAD s.a r.1 r.2, s.pend⟩

def HReach (U L E : List Row) (live : AMarking → Prop) (cap : AMarking → Row → Prop)
    (opn : XState → Prop) (a0 : AMarking) : XState → Prop :=
  Relation.ReflTransGen (HStep U L E live cap opn) ⟨a0, []⟩

def GReach (U L E : List Row) (sp : String → Bool) (live : AMarking → Prop)
    (cap : AMarking → Row → Prop) (a0 : AMarking) : XState → Prop :=
  Relation.ReflTransGen (GStep U L E sp live cap) ⟨a0, []⟩

/-- What the net and its environment must satisfy, for the split set `sp`: the criterion of
[VER-004] over the unlisted rows, and environment steps that only take and add tokens and stay
allowed when an unsplit action deposits (under `Bounded(k)`: no transition deposits into an
environment place, [VER-006] AC3). Nothing is asked of the listed rows: their outputs may be
inhibited, reset or drained, and they may reset or inhibit any place. -/
structure Fits (U E : List Row) (sp : String → Bool) (live : AMarking → Prop)
    (cap : AMarking → Row → Prop) : Prop where
  names : NamesUnique U
  crit : ∀ r ∈ U, sp r.1.name = false → Untested U r.2
  live : ∀ r ∈ U, sp r.1.name = false → ∀ a, live a → live (addD a r.2)
  envMono : ∀ e ∈ E, ∀ p, MonoAt e.1 p
  envCap : ∀ e ∈ E, ∀ r ∈ U, sp r.1.name = false → ∀ a, cap a e → cap (addD a r.2) e

theorem cap_addAll {U : List Row} {sp : String → Bool} {cap : AMarking → Row → Prop} {e : Row}
    (h : ∀ r ∈ U, sp r.1.name = false → ∀ a, cap a e → cap (addD a r.2) e) {ds : List Row}
    (hds : ∀ r ∈ ds, r ∈ U ∧ sp r.1.name = false) :
    ∀ {a : AMarking}, cap a e → cap (addAll a ds) e := by
  induction ds with
  | nil => intro a ha; rw [addAll_nil]; exact ha
  | cons r ds ih =>
    intro a ha
    rw [addAll_cons]
    obtain ⟨hr, hsp⟩ := hds r List.mem_cons_self
    exact ih (fun x hx => hds x (List.mem_cons_of_mem r hx)) (h r hr hsp a ha)

/-- An environment step commutes with every pending deposit. -/
theorem env_addAll {e : Row} (hm : ∀ p, MonoAt e.1 p) {a : AMarking} (ds : List Row)
    (hen : enabledA a e.1 = true) :
    enabledA (addAll a ds) e.1 = true ∧
      fireAD (addAll a ds) e.1 e.2 = addAll (fireAD a e.1 e.2) ds := by
  have hu : ∀ r ∈ ds, Untested [e] r.2 := fun r _ u hu p _ => by
    rw [List.mem_singleton.mp hu]; exact hm p
  have hrow : ∃ d, (e.1, d) ∈ [e] := ⟨e.2, List.mem_singleton.mpr rfl⟩
  refine ⟨enabledA_addAll hu hrow hen, ?_⟩
  rw [fireAD_eq_addD_startA, startA_addAll hu hrow hen, addD_addAll, ← fireAD_eq_addD_startA]

/-- **The guarded split net covers every run of a host that keeps the premise.** For every state
of the executor with its host and every completion `ds` of the unsplit actions in flight, the
guarded split net reaches that marking with `ds` deposited. At a host step nothing is in flight,
so the two markings are equal and the guard holds in the one because the premise holds in the
other. -/
@[evidence cites "VER-026" "the guard loses no run: every state the executor reaches with a host that fires a listed transition only where no unlisted transition is enabled and no action is in flight is covered by the guarded split net, environment steps included; untimed, no priorities, name-blind"]
theorem rest_covers_executor {U L E : List Row} {sp : String → Bool} {live : AMarking → Prop}
    {cap : AMarking → Row → Prop} {opn : XState → Prop} {a0 : AMarking}
    (hF : Fits U E sp live cap) (hopn : ∀ s, opn s → AtRest U s) {s : XState}
    (h : HReach U L E live cap opn a0 s) :
    ∀ ds, Completes U (s.pend.filter fun t => !sp t) ds →
      GReach U L E sp live cap a0 ⟨addAll s.a ds, s.pend.filter sp⟩ := by
  have hnil : ∀ {ds : List Row}, Completes U (([] : List String).filter fun t => !sp t) ds →
      ds = [] := fun hds => by
    have h0 : (List.map (fun r : Row => r.1.name) _) = [] := List.perm_nil.mp (by simpa using hds.1)
    exact List.map_eq_nil_iff.mp h0
  induction h with
  | refl =>
    intro ds hds
    rw [hnil hds, addAll_nil]
    exact Relation.ReflTransGen.refl
  | @tail s1 s2 _ hstep ih =>
    cases hstep with
    | net _ h =>
      exact split_step_covers hF.names hF.crit hF.live
        (fun _ _ hx hxy => Relation.ReflTransGen.tail hx (GStep.net _ _ hxy)) h ih
    | env e he hl hc hen =>
      intro ds hds
      have hns := completes_nonsplit hds
      obtain ⟨hen', hfire⟩ := env_addAll (hF.envMono e he) ds hen
      have hstep' := GStep.env (U := U) (L := L) (sp := sp) ⟨addAll s1.a ds, s1.pend.filter sp⟩ e he
        (live_addAll hF.live hns hl) (cap_addAll (hF.envCap e he) hns hc) hen'
      simp only [hfire] at hstep'
      exact Relation.ReflTransGen.tail (ih ds hds) hstep'
    | host r hr hl ho hen =>
      intro ds hds
      obtain ⟨hp, hdis⟩ := hopn s1 ho
      simp only [hp] at hds ih ⊢
      have hprev := ih [] ⟨by simp, fun _ h => absurd h List.not_mem_nil⟩
      rw [hnil hds, addAll_nil]
      rw [addAll_nil] at hprev
      exact Relation.ReflTransGen.tail hprev
        (GStep.listed (E := E) (sp := sp) (cap := cap) ⟨s1.a, []⟩ r hr hl ⟨rfl, hdis⟩ hen)

/-- Every action in flight has a row of `U`: a host or an environment step starts none. -/
theorem host_pend_has_row {U L E : List Row} {live : AMarking → Prop}
    {cap : AMarking → Row → Prop} {opn : XState → Prop} {a0 : AMarking} {s : XState}
    (h : HReach U L E live cap opn a0 s) : ∀ t ∈ s.pend, ∃ r ∈ U, r.1.name = t := by
  induction h with
  | refl => intro t ht; exact absurd ht List.not_mem_nil
  | tail _ hstep ih =>
    cases hstep with
    | net _ h =>
      intro t ht
      cases h with
      | start r hr _ _ =>
        rcases List.mem_cons.mp ht with rfl | ht
        · exact ⟨r, hr, rfl⟩
        · exact ih t ht
      | complete r _ _ _ => exact ih t (List.mem_of_mem_erase ht)
    | env _ _ _ _ _ => exact ih
    | host _ _ _ _ _ => exact ih

/-- **A safety `Proven` under the guard holds at every state the executor reaches**, in every turn
of the session, an action in flight or not. -/
@[evidence cites "VER-026" "a Proven of an upward-closed marking property of the guarded split net holds at every state of the executor with a host that keeps the premise"]
theorem rest_safety_sound {U L E : List Row} {sp : String → Bool} {live : AMarking → Prop}
    {cap : AMarking → Row → Prop} {opn : XState → Prop} {a0 : AMarking}
    (hF : Fits U E sp live cap) (hopn : ∀ s, opn s → AtRest U s) {bad : AMarking → Prop}
    (hup : UpClosed bad) (hproven : ∀ x, GReach U L E sp live cap a0 x → ¬ bad x.a) {s : XState}
    (h : HReach U L E live cap opn a0 s) : ¬ bad s.a := by
  intro hb
  obtain ⟨ds, hds⟩ := completes_exists (rows := U) (L := s.pend.filter fun t => !sp t)
    (fun t ht => host_pend_has_row h t (List.mem_filter.mp ht).1)
  exact hproven _ (rest_covers_executor hF hopn h ds hds) (hup _ _ (le_addAll s.a ds) hb)

/-- **Where nothing is in flight, the executor's state is a state of the guarded split net**, so a
quiescence `Proven` under the guard covers every rest of the session. -/
@[evidence cites "VER-026" "a rest of the executor with a host that keeps the premise is a reachable state of the guarded split net, so a quiescence Proven under the guard covers it"]
theorem rest_rest_sound {U L E : List Row} {sp : String → Bool} {live : AMarking → Prop}
    {cap : AMarking → Row → Prop} {opn : XState → Prop} {a0 : AMarking}
    (hF : Fits U E sp live cap) (hopn : ∀ s, opn s → AtRest U s) {a : AMarking}
    (h : HReach U L E live cap opn a0 ⟨a, []⟩) : GReach U L E sp live cap a0 ⟨a, []⟩ := by
  have := rest_covers_executor hF hopn h [] ⟨by simp, fun _ h => absurd h List.not_mem_nil⟩
  rw [addAll_nil] at this
  exact this

/-- **Rest is unchanged.** Without environment steps, a state of the guarded split net has no
successor exactly when nothing is in flight and no transition, listed or not, is enabled: a
marking that enables only a listed transition is not quiescent, and the guard adds no rest.

Three limits. The environment is empty (`E = []`): an injection that may still happen is a
successor of a marking that enables no transition. `hl` says that the strict stop at a terminal
marking has not happened: where `live` fails, no step is left, although a transition may be
enabled. `hpend` says that every action in flight belongs to a row of `U`: an action without one
could not complete, and the state would have no successor with that action in flight. -/
@[evidence cites "VER-026" "without environment steps, at a marking where the net has not stopped at a terminal place, and with every action in flight belonging to an unlisted transition: a state has no successor under the guard exactly when nothing is in flight and no transition is enabled, listed ones included; untimed, no priorities, name-blind"]
theorem guarded_quiescent_iff {U L : List Row} {sp : String → Bool}
    {cap : AMarking → Row → Prop} {live : AMarking → Prop} {s : XState} (hl : live s.a)
    (hpend : ∀ t ∈ s.pend, ∃ r ∈ U, r.1.name = t) :
    (∀ s', ¬ GStep U L [] sp live cap s s') ↔
      s.pend = [] ∧ ∀ r ∈ U ++ L, enabledA s.a r.1 = false := by
  constructor
  · intro h
    have hp : s.pend = [] := by
      cases hq : s.pend with
      | nil => rfl
      | cons t ts =>
        have ht : t ∈ s.pend := by rw [hq]; exact List.mem_cons_self
        obtain ⟨r, hr, hrt⟩ := hpend t ht
        exact absurd (GStep.net _ _ (SStep.complete s r hr hl (hrt ▸ ht))) (h _)
    have hU : ∀ r ∈ U, enabledA s.a r.1 = false := fun r hr => by
      by_contra hne
      have hen : enabledA s.a r.1 = true := by simpa using hne
      cases hsp : sp r.1.name with
      | true => exact h _ (GStep.net _ _ (SStep.start s r hr hsp hl hen))
      | false => exact h _ (GStep.net _ _ (SStep.atomic s r hr hsp hl hen))
    refine ⟨hp, fun r hr => ?_⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact hU r hr
    · by_contra hne
      exact h _ (GStep.listed s r hr hl ⟨hp, hU⟩ (by simpa using hne))
  · rintro ⟨hp, hdis⟩ s' hstep
    cases hstep with
    | net _ h =>
      cases h with
      | atomic r hr _ _ hen => rw [hdis r (List.mem_append_left _ hr)] at hen; cases hen
      | start r hr _ _ hen => rw [hdis r (List.mem_append_left _ hr)] at hen; cases hen
      | complete r _ _ hin => rw [hp] at hin; exact absurd hin List.not_mem_nil
    | env e he _ _ _ => exact absurd he List.not_mem_nil
    | listed r hr _ _ hen => rw [hdis r (List.mem_append_right _ hr)] at hen; cases hen

end Libpetri.Novel.RestTransitions
