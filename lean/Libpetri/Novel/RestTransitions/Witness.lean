import Libpetri.Novel.RestTransitions

/-!
# Rest transitions: each condition is needed ([VER-026])

`RestTransitions.lean` proves that the guarded split net covers every run of a host that keeps
the premise. This module shows on small nets that no part of the rule can go: for each condition
of the premise and for the guard, one net on which dropping only that condition changes the
answer. No net has a terminal place (`liveW`), and every net satisfies `Fits`, so for a condition of
the premise the host is the only hypothesis of `rest_covers_executor` that fails.

## Results

* `in_flight_witness` (premise, clause 2): `u: p → q`, `v: q → t`, `w: q + s → bad`,
  `next: r → s`. The host `idleOpn` looks only at the arcs of the unlisted transitions. It fires
  `next` while `u` runs, and the executor marks `bad`. The guard never does, for any split set,
  the empty one included: the clause is needed for an action whose transition is not split.
* `queued_token_witness` (premise, clause 3): `a: in → y + ans`, `c: y →`, `next: ans → in`,
  and the environment place `in` under `Bounded(1)`. The host finds the net at rest, a token
  accepted earlier lands, then the host's own token enters: `in` holds two tokens. Under the
  guard it never does.
* `arrival_blocks_witness` (the guard leaves arrivals out): `v: x →`, `next: r → s` and an
  injection into `x` that is always enabled. A guard that counts the injection as an unlisted
  transition never fires `next`, and the marking of `s`, which a host that keeps the premise
  reaches, is lost.
* `no_guard_witness` (the guard is needed): `a: in → y + ans`, `c: y →`, `next: ans → in` from
  `{in: 1}`. Without the guard `y` reaches 2. Under it `y` never does, no host that keeps the
  premise makes it so, and the guarded net has exactly three reachable markings (AC1).
* `reset_listed_witness` (a listed transition is never split): `next: ans → in`, where an
  unlisted `abort` resets `in` and an unlisted `idle` inhibits on it. The criterion of [VER-004]
  fails as soon as `next` is read as an unlisted row, and yet nothing has to be split when it is
  listed: `Fits` does not mention the listed rows.

## How the variants are modelled

No step relation is copied. A host that breaks a clause is `HStep` with a weaker `opn`, or (a
queued token) `HStep` steps in sequence. A guard that counts arrivals is `GStep` with the
environment rows moved into the unlisted ones, and a net without the guard is `GStep` with the
listed rows moved there.

## Not modelled

* Timing, priorities and colours, as in `RestTransitions.lean`.
* The event queue of the executor. `QueuedStep` states only its effect: the marking the host
  checked is not the marking its token enters, because one environment step came between.
-/

namespace Libpetri.Novel.RestTransitions.Witness

open Libpetri Libpetri.Novel.ForwardDeposit Libpetri.Novel.InFlight
open Libpetri.Novel.RestTransitions

/-! ## Helpers for concrete nets -/

/-- No transition is split. -/
def spNone : String → Bool := fun _ => false

/-- No bound on the environment steps (`AlwaysAvailable`). -/
def capAny : AMarking → Row → Prop := fun _ _ => True

instance (t : Transition) (p : PlaceId) : Decidable (MonoAt t p) := by
  unfold MonoAt; infer_instance

theorem untested_of_mem {rows : List Row} {d : Deposit}
    (h : ∀ u ∈ rows, ∀ p ∈ d, MonoAt u.1 p) : Untested rows d :=
  fun u hu p hp => h u hu p (List.count_pos_iff.mp hp)

theorem namesUnique_of_nodup {rows : List Row} (h : (rows.map fun r => r.1.name).Nodup) :
    NamesUnique rows :=
  fun _ hr _ hr' he => congrArg Prod.fst (List.inj_on_of_nodup_map h hr hr' he)

/-- A transition without inhibitors, resets and draining inputs tests every place
monotonically. -/
theorem monoAt_all {t : Transition} (hi : t.inhibitors = []) (hr : t.resets = [])
    (hc : ∀ s ∈ t.inputs, s.card.consumesAll = false) (p : PlaceId) : MonoAt t p := by
  refine ⟨by simp [hi], by simp [hr], ?_⟩
  unfold consumeAllAt
  cases hs : specAt t p with
  | none => rfl
  | some s => exact hc s (List.mem_of_find?_eq_some hs)

/-- An input of one token. -/
abbrev one (p : PlaceId) : InSpec := ⟨p, .one, none⟩

/-- `Fits` on a net where nothing is split and every marking is live. -/
theorem fits_of_mem {U E : List Row} {cap : AMarking → Row → Prop}
    (hn : (U.map fun r => r.1.name).Nodup)
    (hu : ∀ r ∈ U, ∀ u ∈ U, ∀ p ∈ r.2, MonoAt u.1 p) (he : ∀ e ∈ E, ∀ p, MonoAt e.1 p)
    (hc : ∀ e ∈ E, ∀ r ∈ U, ∀ a, cap a e → cap (addD a r.2) e) :
    Fits U E spNone liveW cap where
  names := namesUnique_of_nodup hn
  crit := fun r hr _ => untested_of_mem (hu r hr)
  live := fun _ _ _ _ _ => trivial
  envMono := he
  envCap := fun e h r hr _ => hc e h r hr

/-! ## An action in flight that is not split -/

section InFlightAction

/-- Places: `p = 0`, `q = 1`, `r = 2`, `s = 3`, `t = 4`, `bad = 5`. `u : p → q`. -/
def uI : Transition :=
  { name := "u", inputs := [one 0], inhibitors := [], reads := [], resets := [] }

/-- `v : q → t`. -/
def vI : Transition :=
  { name := "v", inputs := [one 1], inhibitors := [], reads := [], resets := [] }

/-- `w : q + s → bad`. -/
def wI : Transition :=
  { name := "w", inputs := [one 1, one 3], inhibitors := [], reads := [], resets := [] }

/-- `next : r → s`, listed. -/
def nextI : Transition :=
  { name := "next", inputs := [one 2], inhibitors := [], reads := [], resets := [] }

def rowsI : List Row := [(uI, [1]), (vI, [4]), (wI, [5])]

def listedI : List Row := [(nextI, [3])]

def a0I : AMarking := fun x => if x = 0 ∨ x = 2 then 1 else 0

/-- **The premise without its second clause**: no unlisted transition is enabled, and an action
in flight goes unnoticed. -/
def idleOpn (U : List Row) (s : XState) : Prop := ∀ r ∈ U, enabledA s.a r.1 = false

/-- `idleOpn` drops exactly one clause of the premise. -/
theorem atRest_iff_idleOpn (U : List Row) (s : XState) :
    AtRest U s ↔ s.pend = [] ∧ idleOpn U s := Iff.rfl

theorem fitsI : Fits rowsI [] spNone liveW capAny :=
  fits_of_mem (by decide) (by decide) (by simp) (by simp)

/-- **The host that ignores the action reaches `bad`**: `u` starts, `next` fires, `u`
completes, `w` runs. -/
theorem idle_host_marks_bad :
    ∃ s, HReach rowsI listedI [] liveW capAny (idleOpn rowsI) a0I s ∧ s.a 5 = 1 := by
  have h1 := HStep.net (L := listedI) (E := []) (cap := capAny) (opn := idleOpn rowsI) _ _
    (XStep.start (rows := rowsI) (live := liveW) ⟨a0I, []⟩ (uI, [1]) (by simp [rowsI]) trivial
      (by decide))
  have h2 := HStep.host (U := rowsI) (L := listedI) (E := []) (live := liveW) (cap := capAny)
    (opn := idleOpn rowsI) ⟨startA a0I uI, ["u"]⟩ (nextI, [3]) (by simp [listedI]) trivial
    (by unfold idleOpn; decide) (by decide)
  have h3 := HStep.net (L := listedI) (E := []) (cap := capAny) (opn := idleOpn rowsI) _ _
    (XStep.complete (rows := rowsI) (live := liveW)
      ⟨fireAD (startA a0I uI) nextI [3], ["u"]⟩ (uI, [1]) (by simp [rowsI]) trivial (by decide))
  have h4 := HStep.net (L := listedI) (E := []) (cap := capAny) (opn := idleOpn rowsI) _ _
    (XStep.start (rows := rowsI) (live := liveW)
      ⟨addD (fireAD (startA a0I uI) nextI [3]) [1], []⟩ (wI, [5]) (by simp [rowsI]) trivial
      (by decide))
  have h5 := HStep.net (L := listedI) (E := []) (cap := capAny) (opn := idleOpn rowsI) _ _
    (XStep.complete (rows := rowsI) (live := liveW)
      ⟨startA (addD (fireAD (startA a0I uI) nextI [3]) [1]) wI, ["w"]⟩ (wI, [5])
      (by simp [rowsI]) trivial (by decide))
  exact ⟨_, ((((Relation.ReflTransGen.single h1).tail h2).tail h3).tail h4).tail h5, by decide⟩

/-- Under the guard, a marked `s` means that the turn of `u` is over. -/
theorem guarded_never_badI (sp : String → Bool) :
    ∀ x, GReach rowsI listedI [] sp liveW capAny a0I x → x.a 5 = 0 := by
  suffices H : ∀ x, GReach rowsI listedI [] sp liveW capAny a0I x →
      x.a 5 = 0 ∧ "w" ∉ x.pend ∧ (x.a 3 = 0 ∨ x.a 0 = 0 ∧ x.a 1 = 0 ∧ "u" ∉ x.pend) from
    fun x h => (H x h).1
  intro x h
  induction h with
  | refl => exact ⟨by decide, by simp, Or.inl (by decide)⟩
  | @tail x y _ hst ih =>
    obtain ⟨h5, hw, hs⟩ := ih
    cases hst with
    | net _ h =>
      cases h with
      | atomic r hr _ _ hen =>
        simp only [rowsI, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;>
          simp [enabledA, uI, vI, wI, Card.required] at hen <;>
          simp [fireAD, uI, vI, wI, consumeAllAt, pre, specAt, Card.consumesAll,
            Card.required, h5, hw] <;> omega
      | start r hr _ _ hen =>
        simp only [rowsI, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;>
          simp [enabledA, uI, vI, wI, Card.required] at hen <;>
          simp [startA, fireAD, uI, vI, wI, consumeAllAt, pre, specAt, Card.consumesAll,
            Card.required, h5, hw] <;> omega
      | complete r hr _ hp =>
        have her : ∀ n, n ∉ x.pend → n ∉ x.pend.erase r.1.name :=
          fun n hn hm => hn (List.mem_of_mem_erase hm)
        refine ⟨?_, her _ hw, ?_⟩
        · simp only [rowsI, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · simp [addD, h5]
          · simp [addD, h5]
          · exact absurd hp hw
        · simp only [rowsI, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · rcases hs with hs | ⟨_, _, hu⟩
            · exact Or.inl (by simp [addD, hs])
            · exact absurd hp hu
          · rcases hs with hs | ⟨h0, h1, hu⟩
            · exact Or.inl (by simp [addD, hs])
            · exact Or.inr ⟨by simp [addD, h0], by simp [addD, h1], her _ hu⟩
          · exact absurd hp hw
    | env _ he _ _ _ => exact absurd he List.not_mem_nil
    | listed r hr _ hrest hen =>
      simp only [listedI, List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr
      obtain ⟨hpe, hdis⟩ := hrest
      have hu := hdis (uI, [1]) (by simp [rowsI])
      have hv := hdis (vI, [4]) (by simp [rowsI])
      simp [enabledA, uI, vI, Card.required] at hu hv
      simp [fireAD, nextI, consumeAllAt, pre, specAt, h5, hpe, hu, hv]

/-- **The second clause of the premise is needed**, also for an action whose transition is not
split. The net fits with nothing split. A host that keeps the premise never marks `bad`. The host
`idleOpn`, which drops only the clause on actions in flight, does. No run of the guarded net
does, for any split set. -/
@[evidence cites "VER-026" "the clause on actions in flight is needed: on u: p -> q, v: q -> t, w: q + s -> bad, next: r -> s with nothing split, a host that ignores the running u and keeps the rest of the premise reaches bad, which no guarded run and no host that keeps the premise does; one concrete net, untimed"]
theorem in_flight_witness :
    Fits rowsI [] spNone liveW capAny ∧
      (∀ s, AtRest rowsI s ↔ s.pend = [] ∧ idleOpn rowsI s) ∧
      (∃ s, HReach rowsI listedI [] liveW capAny (idleOpn rowsI) a0I s ∧ s.a 5 = 1) ∧
      (∀ sp x, GReach rowsI listedI [] sp liveW capAny a0I x → x.a 5 = 0) ∧
      ∀ s, HReach rowsI listedI [] liveW capAny (AtRest rowsI) a0I s → s.a 5 = 0 := by
  refine ⟨fitsI, atRest_iff_idleOpn rowsI, idle_host_marks_bad, guarded_never_badI, ?_⟩
  intro s hs
  have := rest_safety_sound (bad := fun a => 1 ≤ a 5) fitsI (fun _ h => h)
    (fun a b hab h => le_trans h (hab 5))
    (fun x hx => by have := guarded_never_badI spNone x hx; omega) hs
  omega

end InFlightAction

/-! ## The turn net: no guard at all -/

section Turn

/-- Places: `in = 0`, `y = 1`, `ans = 2`. `a : in → y + ans`. -/
def aT : Transition :=
  { name := "a", inputs := [one 0], inhibitors := [], reads := [], resets := [] }

/-- `c : y →`, no output. -/
def cT : Transition :=
  { name := "c", inputs := [one 1], inhibitors := [], reads := [], resets := [] }

/-- `next : ans → in`, listed. -/
def nextT : Transition :=
  { name := "next", inputs := [one 2], inhibitors := [], reads := [], resets := [] }

def rowsT : List Row := [(aT, [1, 2]), (cT, [])]

def listedT : List Row := [(nextT, [0])]

/-- `{in: 1}`. -/
def a0T : AMarking := fun x => if x = 0 then 1 else 0

/-- `{y: 1, ans: 1}`. -/
def a1T : AMarking := fun x => if x = 1 ∨ x = 2 then 1 else 0

/-- `{ans: 1}`. -/
def a2T : AMarking := fun x => if x = 2 then 1 else 0

theorem fitsT : Fits rowsT [] spNone liveW capAny :=
  fits_of_mem (by decide) (by decide) (by simp) (by simp)

theorem fire_a : fireAD a0T aT [1, 2] = a1T := by
  funext p
  rcases p with _ | _ | _ | p <;>
    simp [fireAD, a0T, a1T, aT, consumeAllAt, pre, specAt, Card.consumesAll, Card.required]

theorem fire_c : fireAD a1T cT [] = a2T := by
  funext p
  rcases p with _ | _ | _ | p <;>
    simp [fireAD, a1T, a2T, cT, consumeAllAt, pre, specAt, Card.consumesAll, Card.required]

theorem fire_next : fireAD a2T nextT [0] = a0T := by
  funext p
  rcases p with _ | _ | _ | p <;>
    simp [fireAD, a2T, a0T, nextT, consumeAllAt, pre, specAt, Card.consumesAll, Card.required]

/-- **The reachable states of the guarded turn net.** -/
theorem guarded_turn_reach (s : XState) :
    GReach rowsT listedT [] spNone liveW capAny a0T s ↔
      s ∈ ([⟨a0T, []⟩, ⟨a1T, []⟩, ⟨a2T, []⟩] : List XState) := by
  constructor
  · intro h
    induction h with
    | refl => simp
    | @tail x y _ hst ih =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ih ⊢
      cases hst with
      | net _ h =>
        cases h with
        | atomic r hr _ _ hen =>
          simp only [rowsT, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> rcases ih with rfl | rfl | rfl
          · exact Or.inr (Or.inl (by simp only [fire_a]))
          · exact absurd hen (by decide)
          · exact absurd hen (by decide)
          · exact absurd hen (by decide)
          · exact Or.inr (Or.inr (by simp only [fire_c]))
          · exact absurd hen (by decide)
        | start r _ hsp _ _ => exact absurd hsp (by simp [spNone])
        | complete r _ _ hp => rcases ih with rfl | rfl | rfl <;> simp at hp
      | env _ he _ _ _ => exact absurd he List.not_mem_nil
      | listed r hr _ hrest hen =>
        simp only [listedT, List.mem_cons, List.not_mem_nil, or_false] at hr
        subst hr
        rcases ih with rfl | rfl | rfl
        · exact absurd hen (by decide)
        · exact absurd (hrest.2 (cT, []) (by simp [rowsT])) (by decide)
        · exact Or.inl (by simp only [fire_next])
  · have h1 : GStep rowsT listedT [] spNone liveW capAny ⟨a0T, []⟩ ⟨a1T, []⟩ := by
      have := GStep.net (L := listedT) (E := []) (cap := capAny) _ _
        (SStep.atomic (rows := rowsT) (sp := spNone) (live := liveW) ⟨a0T, []⟩ (aT, [1, 2])
          (by simp [rowsT]) rfl trivial (by decide))
      simpa only [fire_a] using this
    have h2 : GStep rowsT listedT [] spNone liveW capAny ⟨a1T, []⟩ ⟨a2T, []⟩ := by
      have := GStep.net (L := listedT) (E := []) (cap := capAny) _ _
        (SStep.atomic (rows := rowsT) (sp := spNone) (live := liveW) ⟨a1T, []⟩ (cT, [])
          (by simp [rowsT]) rfl trivial (by decide))
      simpa only [fire_c] using this
    intro h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single h1
    · exact (Relation.ReflTransGen.single h1).tail h2

/-- The three markings are different. -/
theorem turn_states_nodup : ([⟨a0T, []⟩, ⟨a1T, []⟩, ⟨a2T, []⟩] : List XState).Nodup := by
  have h01 : a0T ≠ a1T := fun h => absurd (congrFun h 0) (by decide)
  have h02 : a0T ≠ a2T := fun h => absurd (congrFun h 0) (by decide)
  have h12 : a1T ≠ a2T := fun h => absurd (congrFun h 1) (by decide)
  simp [h01, h02, h12]

/-- **Exactly three states are reachable under the guard** (AC1). -/
theorem guarded_turn_three :
    ∃ l : List XState, l.length = 3 ∧ l.Nodup ∧
      ∀ s, GReach rowsT listedT [] spNone liveW capAny a0T s ↔ s ∈ l :=
  ⟨_, rfl, turn_states_nodup, guarded_turn_reach⟩

/-- **Without the guard `y` reaches 2**: `next` fires while `c` is enabled, and `a` fires again.
The listed row is read here as one more unlisted row. -/
theorem unguarded_two :
    ∃ x, GReach (rowsT ++ listedT) [] [] spNone liveW capAny a0T x ∧ x.a 1 = 2 := by
  have h1 := GStep.net (L := []) (E := []) (cap := capAny) _ _
    (SStep.atomic (rows := rowsT ++ listedT) (sp := spNone) (live := liveW) ⟨a0T, []⟩
      (aT, [1, 2]) (by simp [rowsT]) rfl trivial (by decide))
  have h2 := GStep.net (L := []) (E := []) (cap := capAny) _ _
    (SStep.atomic (rows := rowsT ++ listedT) (sp := spNone) (live := liveW)
      ⟨fireAD a0T aT [1, 2], []⟩ (nextT, [0]) (by simp [listedT]) rfl trivial (by decide))
  have h3 := GStep.net (L := []) (E := []) (cap := capAny) _ _
    (SStep.atomic (rows := rowsT ++ listedT) (sp := spNone) (live := liveW)
      ⟨fireAD (fireAD a0T aT [1, 2]) nextT [0], []⟩ (aT, [1, 2]) (by simp [rowsT]) rfl trivial
      (by decide))
  exact ⟨_, ((Relation.ReflTransGen.single h1).tail h2).tail h3, by decide⟩

theorem guarded_turn_bound (x : XState)
    (h : GReach rowsT listedT [] spNone liveW capAny a0T x) : x.a 1 ≤ 1 := by
  have := (guarded_turn_reach x).mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl <;> decide

/-- **The guard is needed.** On the net of AC1 the unguarded net puts two tokens in `y`. That
violation is false: no host that keeps the premise gets there. The guarded net keeps `y ≤ 1` and
has exactly three reachable states, each with nothing in flight, so three markings. The number is
that of the net with nothing split, which is what [VER-004] asks here. -/
@[evidence cites "VER-026" "AC1 on a: in -> y + ans, c: y -> (nothing), next: ans -> in from {in: 1}: y reaches 2 without the guard, never under it, never on the executor with a host that keeps the premise, and the guarded net has exactly 3 reachable markings; untimed markings of the model, not the class count of an implementation"]
theorem no_guard_witness :
    Fits rowsT [] spNone liveW capAny ∧
      (∃ x, GReach (rowsT ++ listedT) [] [] spNone liveW capAny a0T x ∧ x.a 1 = 2) ∧
      (∀ x, GReach rowsT listedT [] spNone liveW capAny a0T x → x.a 1 ≤ 1) ∧
      (∀ s, HReach rowsT listedT [] liveW capAny (AtRest rowsT) a0T s → s.a 1 ≤ 1) ∧
      ∃ l : List XState, l.length = 3 ∧ l.Nodup ∧
        ∀ s, GReach rowsT listedT [] spNone liveW capAny a0T s ↔ s ∈ l := by
  refine ⟨fitsT, unguarded_two, guarded_turn_bound, ?_, guarded_turn_three⟩
  intro s hs
  have := rest_safety_sound (bad := fun a => 2 ≤ a 1) fitsT (fun _ h => h)
    (fun a b hab h => le_trans h (hab 1))
    (fun x hx => by have := guarded_turn_bound x hx; omega) hs
  omega

/-! ## A queued token that enters before the host's token -/

/-- The environment injects into `in`. -/
def injT : Transition :=
  { name := "inject:in", inputs := [], inhibitors := [], reads := [], resets := [] }

def envT : List Row := [(injT, [0])]

/-- `Bounded(1)` on `in`. -/
def capT : AMarking → Row → Prop := fun a _ => a 0 < 1

theorem fitsQ : Fits rowsT envT spNone liveW capT := by
  refine fits_of_mem (by decide) (by decide) ?_ ?_
  · intro e he
    rw [List.mem_singleton.mp he]
    exact monoAt_all rfl rfl (by simp [injT])
  · intro e _ r hr a ha
    simp only [rowsT, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simpa [capT, addD] using ha

/-- **A host that checks rest and ignores the queue.** It does what a host that keeps the premise
does, and also: the premise holds at the state `s` it checks, one environment step lands (the
token accepted before), then its own step fires at the state that results. The two single steps
are `HStep`s of a net with only environment rows, and with only listed rows. -/
def QueuedStep (U L E : List Row) (live : AMarking → Prop) (cap : AMarking → Row → Prop)
    (s s' : XState) : Prop :=
  HStep U L E live cap (AtRest U) s s' ∨
    ∃ s1, AtRest U s ∧ HStep [] [] E live cap (fun _ => False) s s1 ∧
      HStep [] L [] live cap (fun _ => True) s1 s'

/-- **The host that ignores the queue puts two tokens in `in`.** -/
theorem queued_host_two :
    ∃ s, Relation.ReflTransGen (QueuedStep rowsT listedT envT liveW capT) ⟨a2T, []⟩ s ∧
      s.a 0 = 2 := by
  have he := HStep.env (U := []) (L := []) (E := envT) (live := liveW) (cap := capT)
    (opn := fun _ => False) ⟨a2T, []⟩ (injT, [0]) (by simp [envT]) trivial
    (by unfold capT; decide) (by decide)
  have hh := HStep.host (U := []) (L := listedT) (E := []) (live := liveW) (cap := capT)
    (opn := fun _ => True) ⟨fireAD a2T injT [0], []⟩ (nextT, [0]) (by simp [listedT]) trivial
    trivial (by decide)
  exact ⟨_, Relation.ReflTransGen.single (Or.inr ⟨_, ⟨rfl, by decide⟩, he, hh⟩), by decide⟩

theorem guarded_queue_bound (sp : String → Bool) :
    ∀ x, GReach rowsT listedT envT sp liveW capT a2T x → x.a 0 ≤ 1 := by
  intro x h
  induction h with
  | refl => decide
  | @tail x y _ hst ih =>
    cases hst with
    | net _ h =>
      cases h with
      | atomic r hr _ _ _ =>
        simp only [rowsT, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;>
          simp [fireAD, aT, cT, consumeAllAt, pre, specAt, Card.consumesAll, Card.required] <;>
          omega
      | start r hr _ _ _ =>
        simp only [rowsT, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;>
          simp [startA, fireAD, aT, cT, consumeAllAt, pre, specAt, Card.consumesAll,
            Card.required] <;> omega
      | complete r hr _ _ =>
        simp only [rowsT, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> simpa [addD] using ih
    | env e he _ hc _ =>
      rw [List.mem_singleton.mp he]
      simp only [capT] at hc
      simp [fireAD, injT, consumeAllAt, pre, specAt]
      omega
    | listed r hr _ hrest _ =>
      rw [List.mem_singleton.mp hr]
      have ha := hrest.2 (aT, [1, 2]) (by simp [rowsT])
      simp [enabledA, aT, Card.required] at ha
      simp [fireAD, nextT, consumeAllAt, pre, specAt, ha]

/-- **The third clause of the premise is needed.** The host checks at a marking where the first
two clauses hold, a token accepted before lands in `in`, and the host's token enters on top of
it. The next input then stands beside one the net has not taken, which no guarded run shows, for
any split set. A host that keeps the premise at the marking entered never gets there.

At the marking entered `a` is enabled: that is how the queued token shows, and the host does not
see it, because it read the arcs before the token landed. The order counts here because both
tokens go to `in`: after the host's step the injection is no longer allowed, `in` is full. An
environment step that can also follow the host's step with the same effect would do no harm. -/
@[evidence cites "VER-026" "the clause on tokens still waiting is needed: on a: in -> y + ans, c: y -> (nothing), next: ans -> in with in under Bounded(1), a host that finds the net at rest and whose token enters after one queued token reaches in = 2, which no guarded run and no host that keeps the premise at the marking entered does; the queue is modelled by its effect, one environment step between check and entry"]
theorem queued_token_witness :
    Fits rowsT envT spNone liveW capT ∧
      (∃ s, Relation.ReflTransGen (QueuedStep rowsT listedT envT liveW capT) ⟨a2T, []⟩ s ∧
        s.a 0 = 2) ∧
      (∀ sp x, GReach rowsT listedT envT sp liveW capT a2T x → x.a 0 ≤ 1) ∧
      ∀ s, HReach rowsT listedT envT liveW capT (AtRest rowsT) a2T s → s.a 0 ≤ 1 := by
  refine ⟨fitsQ, queued_host_two, guarded_queue_bound, ?_⟩
  intro s hs
  have := rest_safety_sound (bad := fun a => 2 ≤ a 0) fitsQ (fun _ h => h)
    (fun a b hab h => le_trans h (hab 0))
    (fun x hx => by have := guarded_queue_bound spNone x hx; omega) hs
  omega

end Turn

/-! ## A possible arrival does not block -/

section Arrival

/-- Places: `x = 0` (environment), `r = 1`, `s = 2`. `v : x →`, no output. -/
def vA : Transition :=
  { name := "v", inputs := [one 0], inhibitors := [], reads := [], resets := [] }

/-- `next : r → s`, listed. -/
def nextA : Transition :=
  { name := "next", inputs := [one 1], inhibitors := [], reads := [], resets := [] }

/-- The injection of `AlwaysAvailable` into `x`. -/
def injA : Transition :=
  { name := "inject:x", inputs := [], inhibitors := [], reads := [], resets := [] }

def rowsA : List Row := [(vA, [])]

def listedA : List Row := [(nextA, [2])]

def envA : List Row := [(injA, [0])]

def a0A : AMarking := fun x => if x = 1 then 1 else 0

theorem fitsA : Fits rowsA envA spNone liveW capAny := by
  refine fits_of_mem (by decide) (by decide) ?_ (fun _ _ _ _ _ _ => trivial)
  intro e he
  rw [List.mem_singleton.mp he]
  exact monoAt_all rfl rfl (by simp [injA])

/-- A host that keeps the premise marks `s`. -/
theorem host_marks_s :
    ∃ s, HReach rowsA listedA envA liveW capAny (AtRest rowsA) a0A s ∧ s.a 2 = 1 := by
  have h := HStep.host (U := rowsA) (L := listedA) (E := envA) (live := liveW) (cap := capAny)
    (opn := AtRest rowsA) ⟨a0A, []⟩ (nextA, [2]) (by simp [listedA]) trivial
    ⟨rfl, by decide⟩ (by decide)
  exact ⟨_, Relation.ReflTransGen.single h, by decide⟩

/-- With the injection counted, no state is at rest. -/
theorem never_rest_with_arrivals (s : XState) : ¬ AtRest (rowsA ++ envA) s := by
  intro h
  have := h.2 (injA, [0]) (by simp [envA])
  simp [enabledA, injA] at this

/-- **With the injection counted as an unlisted transition, `s` is never marked.** -/
theorem blocked_never_s (sp : String → Bool) :
    ∀ x, GReach (rowsA ++ envA) listedA [] sp liveW capAny a0A x → x.a 2 = 0 := by
  intro x h
  induction h with
  | refl => decide
  | @tail x y _ hst ih =>
    cases hst with
    | net _ h =>
      cases h with
      | atomic r hr _ _ _ =>
        simp only [rowsA, envA, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;>
          simp [fireAD, vA, injA, consumeAllAt, pre, specAt, ih]
      | start r hr _ _ _ =>
        simp only [rowsA, envA, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;>
          simp [startA, fireAD, vA, injA, consumeAllAt, pre, specAt, ih]
      | complete r hr _ _ =>
        simp only [rowsA, envA, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> simp [addD, ih]
    | env _ he _ _ _ => exact absurd he List.not_mem_nil
    | listed _ _ _ hrest _ => exact absurd hrest (never_rest_with_arrivals x)

/-- **The guard must leave arrivals out.** With the always enabled injection among the unlisted
rows, the listed row never fires at any state. `s` then looks unreachable, for any split set,
although a host that keeps the premise marks it. The guard of the rule, which leaves the injection
out, reaches it. The injection has no cap (`AlwaysAvailable`), so moving its row changes the guard
and nothing else when it is not split. -/
@[evidence cites "VER-026" "a possible arrival must not block: on v: x -> (nothing), next: r -> s with an always enabled injection into x, a guard that counts the injection never fires next and loses the marking of s, which a host that keeps the premise reaches and the guard of the rule covers; AlwaysAvailable, one concrete net"]
theorem arrival_blocks_witness :
    Fits rowsA envA spNone liveW capAny ∧
      (∀ s, ¬ AtRest (rowsA ++ envA) s) ∧
      (∃ s, HReach rowsA listedA envA liveW capAny (AtRest rowsA) a0A s ∧ s.a 2 = 1) ∧
      (∀ sp x, GReach (rowsA ++ envA) listedA [] sp liveW capAny a0A x → x.a 2 = 0) ∧
      ∃ x, GReach rowsA listedA envA spNone liveW capAny a0A x ∧ x.a 2 = 1 := by
  refine ⟨fitsA, never_rest_with_arrivals, host_marks_s, blocked_never_s, ?_⟩
  have h := GStep.listed (U := rowsA) (L := listedA) (E := envA) (sp := spNone) (live := liveW)
    (cap := capAny) ⟨a0A, []⟩ (nextA, [2]) (by simp [listedA]) trivial ⟨rfl, by decide⟩
    (by decide)
  exact ⟨_, Relation.ReflTransGen.single h, by decide⟩

end Arrival

/-! ## A listed row whose output is reset and inhibited -/

section ResetOutput

/-- Places: `in = 0`, `ans = 1`, `stop = 2`, `aborted = 3`, `quiet = 4`, `pool = 5` (arrivals
still to come). `turn : in → ans`. -/
def turnR : Transition :=
  { name := "turn", inputs := [one 0], inhibitors := [], reads := [], resets := [] }

/-- `abort : stop → aborted`, and it resets `in`. -/
def abortR : Transition :=
  { name := "abort", inputs := [one 2], inhibitors := [], reads := [], resets := [0] }

/-- `idle : aborted, inhibitor in → quiet`. -/
def idleR : Transition :=
  { name := "idle", inputs := [one 3], inhibitors := [0], reads := [], resets := [] }

/-- `next : ans → in`, listed. -/
def nextR : Transition :=
  { name := "next", inputs := [one 1], inhibitors := [], reads := [], resets := [] }

/-- An arrival of the `Arrivals` closure: `pool → stop`. -/
def arriveR : Transition :=
  { name := "arrive:stop", inputs := [one 5], inhibitors := [], reads := [], resets := [] }

def rowsR : List Row := [(turnR, [1]), (abortR, [3]), (idleR, [4])]

def listedR : List Row := [(nextR, [0])]

def envR : List Row := [(arriveR, [2])]

def a0R : AMarking := fun x => if x = 1 ∨ x = 5 then 1 else 0

/-- Nothing has to be split. -/
theorem fitsR : Fits rowsR envR spNone liveW capAny := by
  refine fits_of_mem (by decide) (by decide) ?_ (fun _ _ _ _ _ _ => trivial)
  intro e he
  rw [List.mem_singleton.mp he]
  exact monoAt_all rfl rfl (by simp [arriveR, Card.consumesAll])

/-- `next` read as an unlisted row fails the criterion of [VER-004]. -/
theorem not_fits_unlisted : ¬ Fits (rowsR ++ listedR) envR spNone liveW capAny := by
  intro h
  exact absurd (h.crit (nextR, [0]) (by simp [listedR]) rfl (abortR, [3]) (by simp [rowsR]) 0
    (by decide)) (by decide)

/-- The abort takes away the input the host has just put in. -/
theorem abort_resets_input :
    ∃ s, HReach rowsR listedR envR liveW capAny (AtRest rowsR) a0R s ∧
      s.a 3 = 1 ∧ s.a 0 = 0 ∧ s.a 1 = 0 ∧ s.pend = [] := by
  have h1 := HStep.host (U := rowsR) (L := listedR) (E := envR) (live := liveW) (cap := capAny)
    (opn := AtRest rowsR) ⟨a0R, []⟩ (nextR, [0]) (by simp [listedR]) trivial ⟨rfl, by decide⟩
    (by decide)
  have h2 := HStep.env (U := rowsR) (L := listedR) (E := envR) (live := liveW) (cap := capAny)
    (opn := AtRest rowsR) ⟨fireAD a0R nextR [0], []⟩ (arriveR, [2]) (by simp [envR]) trivial
    trivial (by decide)
  have h3 := HStep.net (L := listedR) (E := envR) (cap := capAny) (opn := AtRest rowsR) _ _
    (XStep.start (rows := rowsR) (live := liveW)
      ⟨fireAD (fireAD a0R nextR [0]) arriveR [2], []⟩ (abortR, [3]) (by simp [rowsR]) trivial
      (by decide))
  have h4 := HStep.net (L := listedR) (E := envR) (cap := capAny) (opn := AtRest rowsR) _ _
    (XStep.complete (rows := rowsR) (live := liveW)
      ⟨startA (fireAD (fireAD a0R nextR [0]) arriveR [2]) abortR, ["abort"]⟩ (abortR, [3])
      (by simp [rowsR]) trivial (by decide))
  exact ⟨_, (((Relation.ReflTransGen.single h1).tail h2).tail h3).tail h4, by decide, by decide,
    by decide, by decide⟩

/-- **A listed row is never split, whatever tests its output.** Unlisted rows reset (`abort`) and
inhibit (`idle`) the place `next` writes, so the criterion of [VER-004] would split `next` as an
unlisted row. Listed, it stays one step and nothing is split: `rest_covers_executor` holds from
the same `Fits` for every list `L` of listed rows, every initial marking and every host that keeps
the premise. The run in which the abort resets the input the host has just put in exists, so the
statement is not empty. -/
@[evidence cites "VER-026" "a listed transition is not split although unlisted transitions reset and inhibit its output: on turn: in -> ans, abort: stop -> aborted (resets in), idle: aborted, inhibitor in -> quiet with an arrival of stop, nothing is split and the guarded net covers every run of a host that keeps the premise, for every choice of listed rows; the criterion fails when next is read as unlisted"]
theorem reset_listed_witness :
    (¬ Untested [(abortR, [3])] [0] ∧ ¬ Untested [(idleR, [4])] [0]) ∧
      ¬ Fits (rowsR ++ listedR) envR spNone liveW capAny ∧
      (∃ s, HReach rowsR listedR envR liveW capAny (AtRest rowsR) a0R s ∧
        s.a 3 = 1 ∧ s.a 0 = 0 ∧ s.a 1 = 0 ∧ s.pend = []) ∧
      ∀ (L : List Row) (opn : XState → Prop) (a0 : AMarking), (∀ s, opn s → AtRest rowsR s) →
        ∀ s, HReach rowsR L envR liveW capAny opn a0 s → ∀ ds, Completes rowsR s.pend ds →
          GReach rowsR L envR spNone liveW capAny a0 ⟨addAll s.a ds, []⟩ := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, not_fits_unlisted, abort_resets_input, ?_⟩
  · exact absurd (h _ List.mem_cons_self 0 (by decide)) (by decide)
  · exact absurd (h _ List.mem_cons_self 0 (by decide)) (by decide)
  · intro L opn a0 hopn s hs ds hds
    have hf : s.pend.filter spNone = [] := by simp [spNone]
    have := rest_covers_executor fitsR hopn hs ds (by simpa [spNone] using hds)
    rwa [hf] at this

end ResetOutput

end Libpetri.Novel.RestTransitions.Witness
