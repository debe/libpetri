import Libpetri.Spec.Registry
import Libpetri.Spec.Ears
import Libpetri.Spec.Glossary
import Libpetri.Reference.Link
import Libpetri.Spec.Text.VER_001

set_option linter.missingDocs true

/-!
# VER-001: transitions are identified by name (`spec/07-verification.md`)

The verifier refuses a net in which two transitions share a name before any route runs. The
requirement is a predicate over a gate `G : NameGate N A`: `G routes net` is what the verifier
answers for the verified net `net` when its routes would answer `routes net`, either a refusal
that names a transition or the routes' own answer. The witness is `refNameGate`
(`shared_names.rs` `shared_name_refusal`, read by `smt_verifier.rs` `pipeline`).
-/

namespace Libpetri.Spec

open Libpetri Libpetri.Reference

/-- A name gate: from the answer the routes would give and the verified net, either a refusal
(`.inl t`, which names the transition name `t`) or an answer. -/
abbrev NameGate (N A : Type) : Type := (Reference.Net N → A) → Reference.Net N → String ⊕ A

/-- The transition names of a net, in the transition order. -/
def transitionNames {N : Type} (net : Reference.Net N) : List String :=
  net.transitions.map (fun t => t.core.name)

/-- `t` is the first name of `names` that occurs more than once. -/
def FirstShared (names : List String) (t : String) : Prop :=
  ∃ pre post, names = pre ++ t :: post ∧ 1 < names.count t ∧
    ∀ u ∈ pre, names.count u ≤ 1

/-- **The reference gate** (`shared_name_refusal`): the first name that occurs more than once
refuses the net; without one the routes answer. -/
def refNameGate {N A : Type} : NameGate N A := fun routes net =>
  match (transitionNames net).find? (fun n => decide (1 < (transitionNames net).count n)) with
  | some t => .inl t
  | none => .inr (routes net)

#spec_witness refNameGate

/-! ## VER-001, transition names -/

requirement VER_001_names
  id "VER-001"
  title "SMT Verification Pipeline"
  kind F
  scope "every verification route, all implementations"
  source verbatim "spec/07-verification.md"
  covers VER_001.s7, VER_001.s8
  reading "For every net the routes would read, whatever they would answer:"
          "if two transitions of the net share a name, the verifier refuses the net and names the first transition, in the transition order, whose name another transition has;"
          "if the transition names are unique, the answer is the routes' own."
  assumes "The refusal is the verdict Unknown with route Unavailable and the reason text of the implementations; the text is kind N and pinned by the shared fixtures. 'On every route' is the quantifier over routes: the refusal does not depend on what the routes would answer."
          "Line 1 speaks of a net that reached the gate. A check that runs before it (a stop, an unresolved property place, an unknown declaration) answers Unknown too, with its own reason, which the last clause of the first quoted sentence allows; no line states those checks."
          "Line 2 speaks of this gate only. A net with unique names can still be refused by another rule (VER-003 line 4, VER-004, VER-006, VER-026), which here is part of the routes' answer."
          "The net is the verified net after the rewrites. That the open-net route, encodeScripts and the liveness analysis apply the same gate is test evidence."
          "AC6 is line 1, checked on its transition names by VER_001_names_nonvacuous; the Unknown of the implementations is the shared-name cases of rest-fixtures.json."
  signoff "2026-12-25 f1622f21b0f9662e ai"
  statement : ∀ {N A : Type}, NameGate N A → Prop :=
    fun G =>
      (∀ routes net, ¬ (transitionNames net).Nodup →
        ∃ t, FirstShared (transitionNames net) t ∧ G routes net = .inl t) ∧
      (∀ routes net, (transitionNames net).Nodup → G routes net = .inr (routes net))

/- The pinned readable form of the block: a change to the formula shows up as a diff here. -/
/--
info: def Libpetri.Spec.VER_001_names : {N A : Type} → NameGate N A → Prop :=
fun {N A} G =>
  (∀ (routes : Reference.Net N → A) (net : Reference.Net N),
      ¬(transitionNames net).Nodup → ∃ t, FirstShared (transitionNames net) t ∧ G routes net = Sum.inl t) ∧
    ∀ (routes : Reference.Net N → A) (net : Reference.Net N),
      (transitionNames net).Nodup → G routes net = Sum.inr (routes net)
-/
#guard_msgs in #print VER_001_names

/-! ## The reference satisfies the block -/

/-- **The reference gate satisfies the block.** -/
@[evidence holds VER_001_names]
theorem VER_001_names_reference {N A : Type} : VER_001_names (refNameGate (N := N) (A := A)) := by
  refine ⟨fun routes net h => ?_, fun routes net h => ?_⟩
  · unfold refNameGate
    cases hf : (transitionNames net).find?
        (fun n => decide (1 < (transitionNames net).count n)) with
    | none =>
      refine absurd (List.nodup_iff_count_le_one.mpr fun a => ?_) h
      by_cases ha : a ∈ transitionNames net
      · simpa using List.find?_eq_none.mp hf a ha
      · simp [List.count_eq_zero_of_not_mem ha]
    | some t =>
      obtain ⟨ht, pre, post, heq, hb⟩ := List.find?_eq_some_iff_append.mp hf
      exact ⟨t, ⟨pre, post, heq, by simpa using ht, fun u hu => by simpa using hb u hu⟩, rfl⟩
  · unfold refNameGate
    have hf : (transitionNames net).find?
        (fun n => decide (1 < (transitionNames net).count n)) = none :=
      List.find?_eq_none.mpr fun a _ => by
        simpa using List.nodup_iff_count_le_one.mp h a
    rw [hf]

/-! ## Examples -/

/-- A transition that has only a name. -/
def ver001_named (name : String) : Trans Nat :=
  { core := { name := name, inputs := [], inhibitors := [], reads := [], resets := [] }
    out := none }

/-- The net of transitions with these names. -/
def ver001_netOf (names : List String) : Reference.Net Nat :=
  { places := [], transitions := names.map ver001_named }

/-- The names of the AC6 net are refused and name `j`; renamed apart, the routes answer. -/
@[evidence nonvacuous VER_001_names]
theorem VER_001_names_nonvacuous :
    refNameGate (fun _ => true) (ver001_netOf ["j", "j", "k"]) = .inl "j" ∧
      refNameGate (fun _ => true) (ver001_netOf ["a", "k", "j", "j", "k"]) = .inl "k" ∧
      refNameGate (fun _ => true) (ver001_netOf ["j1", "j2", "k"]) = .inr true := by
  decide

/-- A verifier without the gate. -/
def ver001_noGate : NameGate Nat Bool := fun routes net => .inr (routes net)

/-- ✗ A verifier that lets its routes answer such a net violates the block. -/
@[evidence forbids VER_001_names]
theorem VER_001_names_forbids_noGate : ¬ VER_001_names ver001_noGate := by
  intro h
  obtain ⟨t, -, ht⟩ := h.1 (fun _ => true) (ver001_netOf ["j", "j"]) (by decide)
  exact absurd ht (by simp [ver001_noGate])

/-- ✗ A verifier that refuses every net violates the block. -/
@[evidence forbids VER_001_names]
theorem VER_001_names_forbids_refuseAll :
    ¬ VER_001_names (fun _ _ => .inl "j" : NameGate Nat Bool) := by
  intro h
  exact absurd (h.2 (fun _ => true) (ver001_netOf ["j"]) (by decide)) (by simp)

end Libpetri.Spec
