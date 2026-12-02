import Libpetri.Spec.Registry
import Libpetri.Reference.Nu
import Libpetri.Reference.Link
import Libpetri.Soundness
import Libpetri.Spec.Text.NU_050

set_option linter.missingDocs true
set_option autoImplicit false

/-!
# NU-050, the name-blind fallback (`spec/12-nu-nets.md`)

The fifth block of NU-050, beside `NU_050_prefix`, `NU_050_soundB` and `NU_050_soundA`
(`NU_050.lean`) and `NU_050_timed` (`NU_050_timed.lean`): what the verifier answers when neither
exact route decides and the name-blind pipeline does.

* A **key drain** is an `atLeast` or `all` input of a matched transition on one of its key places
  (`keyDrains`). The executor takes every token of the chosen name from the place and leaves the
  other names' tokens; the flat encoding empties the place (`fireA`, `consumeAllAt`). The flat net
  is then no over-approximation of the ν net, and a name-blind `Proven` can be false.
  `nu050_keyDrain_not_overapprox` proves it on the net of AC5: the reference ν executor
  (`RefNuFire`) marks `X`, and no marking of the flat net (`ReachA`) does.
* A name-blind `Violated` of a reachability-safety property of a net with match transitions and a
  declared budget place goes to Route B when Route B has not been tried; otherwise it stays
  `Violated` only when its run fires no matched transition. Any other property, or a net without a
  budget place, is the case `d = false`: the pipeline decides nothing there, and the verifier
  answers `Unknown` with the reason of that case, which the block does not constrain.
* An `Unknown` the call would end with in that case, from Route A, the name-blind pipeline or a
  refusal of a verdict one of their phases answered, goes to Route B too, on a net without a key
  drain, when Route B has not been tried; Route B's `Proven` or `Violated` decides, and anything
  else leaves the `Unknown` (line 4).

The shipped fallback is `name_fragment.rs::key_drains` (`keyDrains`), the key-drain refusal in
`smt_verifier.rs::apply_nu_guard` (line 1) and `smt_verifier.rs::name_blind_violated` (lines 2
and 3), all pinned in `fidelity.toml`, and the Route B run on an `Unknown` in
`smt_verifier.rs::verify_net` (lines 2 and 4).

The block is a predicate over an abstract fallback `G : FallbackFn`, from the net's transitions,
whether the pipeline decides the property (`d`), the name-blind pipeline's verdict, whether Route B was tried earlier in the call, and what Route B
answers when it is tried now, to the verdict. The witness is `refFallback`.
-/

namespace Libpetri.Spec

open Libpetri Libpetri.Reference Libpetri.Novel.Seam

/-! ## The terms -/

section Terms
variable {N K : Type}

/-- **The key drains of a net**: per matched transition, in net order, each key place whose input
arc consumes all (`atLeast`, `all`), paired with the transition's name. -/
def keyDrains [DecidableEq N] (X : List (NuTrans N K)) : List (String × N) :=
  X.flatMap fun t =>
    match t.mspec with
    | none => []
    | some ms =>
      (ms.keyPlaces.filter fun p =>
        match nspecAt t.base.core p with
        | some s => s.card.consumesAll
        | none => false).map fun p => (t.base.core.name, p)

/-- The names of the matched transitions of a net, in net order. -/
def matchedNames (X : List (NuTrans N K)) : List String :=
  (X.filter fun t => t.mspec.isSome).map fun t => t.base.core.name

/-- The net has match transitions. -/
def hasMatch (X : List (NuTrans N K)) : Bool := X.any fun t => t.mspec.isSome

/-- Whether a counterexample fires a matched transition: a run (`some`, the transition names in
firing order) when one of its steps is matched; no run (`none`) always. -/
def firesMatched (X : List (NuTrans N K)) : Option (List String) → Bool
  | none => true
  | some ts => ts.any fun t => decide (t ∈ matchedNames X)

/-- The matched transitions a counterexample fires, in firing order; none for a missing run. -/
def firedMatched (X : List (NuTrans N K)) : Option (List String) → List String
  | none => []
  | some ts => ts.filter fun t => decide (t ∈ matchedNames X)

/-- What a reason names for the key drains: each drain's transition and its key place. -/
def drainNames [DecidableEq N] [ToString N] (X : List (NuTrans N K)) : List String :=
  (keyDrains X).flatMap fun d => [d.1, toString d.2]

end Terms

/-- The name-blind pipeline's verdict: `Violated` carries its counterexample's transition names
in firing order, `none` when it has none. -/
inductive NbVerdict where
  /-- The pipeline proved the property. -/
  | proven
  /-- The pipeline found a violation, with its counterexample when it has one. -/
  | violated (trace : Option (List String))
  /-- The call would answer `Unknown` after Route A and the name-blind pipeline: any of their
  phases gave up (the coloured encoding of Route A included), no solver could be started, or the
  verifier refused the verdict a phase answered (the `Ignore` downgrade of [VER-006] included). -/
  | unknown
  deriving DecidableEq, Repr

/-- What Route B answers when it is tried: a decision, or none (declined, not applicable,
truncated, stopped, or a `Proven` downgraded under `Ignore`). -/
inductive BAnswer where
  /-- Route B proved the property. -/
  | proven
  /-- Route B found a violation, with its run. -/
  | violated (trace : List String)
  /-- Route B did not decide. -/
  | undecided
  deriving DecidableEq, Repr

/-- The verdict the verifier answers: `Unknown` carries the names its reason mentions. -/
inductive FbVerdict where
  /-- `Proven`. -/
  | proven
  /-- `Violated`, with the counterexample when there is one. -/
  | violated (trace : Option (List String))
  /-- `Unknown`, with the names its reason mentions. -/
  | unknown (names : List String)
  deriving DecidableEq, Repr

/-- A fallback: `G N K X d nb tried b` is the verdict on the net `X` when `d` says the property is
a reachability-safety property with a budget place declared, the name-blind pipeline answers
`nb`, `tried` says Route B was tried earlier in the call, and `b` is what Route B answers when it
is tried now. -/
abbrev FallbackFn : Type 1 :=
  ∀ (N K : Type) [DecidableEq N] [ToString N], List (NuTrans N K) → Bool → NbVerdict → Bool →
    BAnswer → FbVerdict

/-- **The reference fallback**: a name-blind `Proven` stands only on a net without a key drain;
on a net with match transitions, every name-blind verdict of a property the pipeline does not
decide (`d = false`) is `Unknown`, and a name-blind `Violated` of one it decides takes Route B's
decision when Route B is tried now and decides, and otherwise stands only when its run fires no
matched transition. An `Unknown` of a property the pipeline decides, on a net without a key
drain, takes Route B's decision when Route B is tried now and decides, and stays `Unknown`
otherwise. -/
def refFallback : FallbackFn := fun _ _ _ _ X d nb tried b =>
  match nb with
  | .proven =>
    if !(keyDrains X).isEmpty then .unknown (drainNames X)
    else if hasMatch X && !d then .unknown []
    else .proven
  | .unknown =>
    if hasMatch X && d && (keyDrains X).isEmpty then
      match (if tried then BAnswer.undecided else b) with
      | .proven => .proven
      | .violated tb => .violated (some tb)
      | .undecided => .unknown []
    else .unknown []
  | .violated tr =>
    if hasMatch X then
      if d then
        match (if tried then BAnswer.undecided else b) with
        | .proven => .proven
        | .violated tb => .violated (some tb)
        | .undecided => if firesMatched X tr then .unknown (firedMatched X tr) else .violated tr
      else .unknown []
    else .violated tr

/- The reference fallback is the witness model of NU-050's fallback block. -/
#spec_witness refFallback

/-! ## NU-050: the name-blind fallback -/

requirement NU_050_fallback
  id "NU-050"
  title "Exact Verification of Matched Transitions: the name-blind fallback"
  kind B
  scope "every verifier, on a net with match transitions, when the name-blind pipeline answers"
  source verbatim "spec/12-nu-nets.md"
  covers NU_050.s21, NU_050.s22, NU_050.s23, NU_050.s27, NU_050.s28
  reading "For every net X (its transitions with their match specifications), every property kind d, every answer of Route B and whether Route B was tried earlier in the call: if the name-blind pipeline answers Proven and X has a key drain (keyDrains X is not empty), G answers Unknown with a reason that names the transition and the key place of every key drain."
          "If X has match transitions, the property is a reachability-safety property with a budget place declared (d = true), the name-blind pipeline answers Violated and Route B was not tried earlier, then G answers Proven when Route B now answers Proven, and Violated with Route B's run when Route B now answers Violated; the same holds when the call would answer Unknown instead of Violated and X has no key drain."
          "If X has match transitions, d = true, the name-blind pipeline answers Violated, Route B was tried earlier or now answers neither Proven nor Violated, and the counterexample fires a matched transition or there is none, then G answers Unknown with a reason that names every matched transition the counterexample fires."
          "If the call would answer Unknown, and X has no match transition, or d = false, or X has a key drain, or Route B was tried earlier, or Route B now answers neither Proven nor Violated, then G answers Unknown."
  assumes "The model is a function from the net, whether the property is a reachability-safety property with a budget place declared (d), the name-blind pipeline's verdict (NbVerdict: Proven, Violated with the counterexample's transition names in firing order or none, Unknown, which stands for any Unknown the call would end with after Route A and the name-blind pipeline, see below), whether Route B was tried earlier in the call, and what Route B answers when it is tried now (BAnswer: Proven, Violated with its run, or undecided), to the verdict (FbVerdict). An Unknown's reason is read as the list of names it mentions; its words are not specified. A place is named by its toString. The witness is refFallback."
          "The name-blind pipeline (VER-001: the linear bound of VER-015, the bounded witness phase of VER-025, the fixpoint query without the name-coloured encoding, and the phases before it) is an input: which phase answered is not modelled, so line 1 refuses its Proven whatever the method. A verdict of Route A's coloured encoding or of Route B is not an input of G; neither rule applies to it. Route B under Ignore with environment places registered, whose Proven VER-006 downgrades, is the answer undecided."
          "The input Unknown is NU_050.s27's 'would answer Unknown' on a call that did not try Route B: any phase of Route A or of the name-blind pipeline that gave up (the coloured fixpoint query of NU-053 included, its timeout and a missing solver among them) and every refusal of a verdict one of their phases answered (the Ignore downgrade of VER-006, the certificate check, the replay refutation), but not the key-drain refusal of line 1, whose Unknown stands since 'Route B never decides a net with a key drain' (line 4, the key-drain disjunct). 'A refusal before every route is not such an Unknown' (an unresolved property place or a verified net that cannot be built, VER-003; a mint or carrier declaration that names nothing in the net, NU-010 and NU-051) is a call G is not asked about: those refusals return before any route (VER-003's block, line 3 and line 4). 'The call is not stopped' (VER-013) is the stop of runPipeline: a stopped call ends with the stop's reason before Route B is entered, which is VER-013's block, not a line here; the model reads Route B's answer as given. Line 4 also asks Unknown when X has no match transition or d = false, where s27 does not apply: the shipped dispatch then answers the Unknown the pipeline gave. 'With a reason that gives the reason of that Unknown and why Route B did not decide' is report text: line 4 asks only Unknown. The rule on an Unknown 'does not apply to one of Route B': Route B's own Unknown is tried = true."
          "'Has not been tried in the verification call' and 'Route B has not been tried in the call' are tried = false. When Route B was tried earlier and decided, the pipeline was never reached, so G is not asked; G is still defined there (lines 3 and 4 ask Unknown), which no shipped dispatch observes. 'With Route B's counterexample' is line 2's Violated carrying Route B's run. The sentence 'A Violated without a counterexample counts as one that fires a matched transition' is firesMatched X none = true in line 3. 'The reason also says why Route B did not decide' is report text, not modelled."
          "The paragraph before s22 (with d = false the pipeline decides nothing: Unknown with the reason of the case, quiescence or unbounded names, the key-drain reason first for a Proven) has no shall sentence and is not a line; refFallback answers Unknown there, and which reason the dispatch gives is checked by the regression tests (kind Q). Line 3 asks nothing of a counterexample that fires no matched transition: s23 says Unknown 'unless the counterexample fires no matched transition', so such a Violated stands. Why it may stand: every transition that is not matched takes its inputs first in first out whatever their names (NU-020), so a run of them is a run of the net; that is the flat firing of VER-004's Proposition 1 (proposition_one), cited there, not re-proven here."
          "Why line 1 is needed is nu050_keyDrain_not_overapprox, below: on the net of AC5 the reference ν executor (RefNuFire, RefNuReach) marks X, while no marking the flat net reaches (ReachA over fireA) marks it, so the flat net does not over-approximate the ν net and a name-blind Proven of placeBound(X, 0) is false. nu050_keyDrain_step isolates the step: the ν join leaves the token of the other name on A, the flat fire relation empties A. It is the guarded consume-all counterexample of Soundness.lean (guard_hypothesis_is_necessary) with the chosen name as the guard. That neither route takes a key drain is not this block: Route B's is NU-051's key drain exclusion (NU_051.s13, the block NU_051_keyDrain over Novel.RouteB.keyCount, which refuses an atLeast or all key in both modes), Route A's is the fragment of NU-050's Route A bullet (coloured places carry no consume-all arc; Novel.RouteA.arcsOK, Rust name_coloured_encoder.rs build_plan)."
          "AC5 (the key-drain net: F1, F2 mint, J drains its key A with atLeast(1), G marks X; placeBound(X, 0) never Proven, Unknown naming J and A with a budget place) is line 1 with NU_050_fallback_nonvacuous (keyDrains is [(J, A)] and the reason names both) and nu050_keyDrain_not_overapprox (the executor marks X, the flat net never does). That the shipped pipeline proves the property before the fallback, and that without a budget place the answer is the same Unknown naming J and A (the key-drain refusal of line 1 comes before the unbounded-name downgrade), are the dispatch's, checked by the regression tests in every language (kind Q)."
          "AC6 (two mints that never share a name, a join keyed on both, environment places under AlwaysAvailable or Bounded(1); placeBound(done, 0) Proven by Route B with and without a budget place) is line 2 with NU_050_fallback_nonvacuous: a name-blind Violated whose run fires J, with d = true and Route B not yet tried and answering Proven, gives Proven. Without a budget place Route B is tried before the pipeline and proves the property, so G is not asked. That Route B in fact proves this net is Route B's soundness and completeness (NU_050_soundB, VER-012), checked by the regression tests (kind Q)."
          "AC8 (the net of AC6 with budget declared a budget place and no usable z3: placeBound(done, 0) Proven by Route B) is line 2's Unknown half with NU_050_fallback_nonvacuous: the call would answer Unknown, Route B was not tried, AC6's net has no key drain, and Route B answering Proven gives Proven. That a missing solver leaves the pipeline Unknown is VER-013's (the solver resolution), and that Route B proves the net is the regression tests' (kind Q). AC9 (the net of AC7 with budget declared and no usable z3: placeBound(A, 1) Unknown, its reason giving the missing solver and Route B's truncation at nu_max_classes=50 naming spill) is line 4 with Route B undecided (NU_050_fallback_nonvacuous, the undecided conjunct); the two reasons are report text checked by the regression tests (kind Q). AC7 is NU_050_prefix's (the reason of a truncation)."
  signoff "2026-12-02 9727b7019c7a02ba"
  statement : FallbackFn → Prop :=
    fun G => ∀ (N K : Type) [DecidableEq N] [ToString N] (X : List (NuTrans N K)),
      (keyDrains X ≠ [] → ∀ d tried b, ∃ r, G N K X d .proven tried b = .unknown r ∧
        ∀ k ∈ keyDrains X, k.1 ∈ r ∧ toString k.2 ∈ r) ∧
      (hasMatch X = true →
        (∀ tr, G N K X true (.violated tr) false .proven = .proven ∧
          ∀ tb, G N K X true (.violated tr) false (.violated tb) = .violated (some tb)) ∧
        (keyDrains X = [] → G N K X true .unknown false .proven = .proven ∧
          ∀ tb, G N K X true .unknown false (.violated tb) = .violated (some tb))) ∧
      (hasMatch X = true → ∀ tr tried b, (tried = true ∨ b = .undecided) →
        firesMatched X tr = true →
        ∃ r, G N K X true (.violated tr) tried b = .unknown r ∧ ∀ t ∈ firedMatched X tr, t ∈ r) ∧
      (∀ d tried b, (hasMatch X = false ∨ d = false ∨ keyDrains X ≠ [] ∨ tried = true ∨
          b = .undecided) → ∃ r, G N K X d .unknown tried b = .unknown r)

/-! ### The reference -/

/-- The reference meets the four lines. -/
@[evidence holds NU_050_fallback]
theorem NU_050_fallback_reference : NU_050_fallback refFallback := by
  intro N K _ _ X
  have hne : keyDrains X ≠ [] → (keyDrains X).isEmpty = false := fun hd => by
    cases h : keyDrains X with
    | nil => exact absurd h hd
    | cons _ _ => rfl
  refine ⟨fun hd d tried b => ?_, fun hm => ⟨fun tr => ?_, fun hk => ?_⟩,
    fun hm tr tried b hb hf => ?_, fun d tried b h => ⟨[], ?_⟩⟩
  · refine ⟨drainNames X, ?_, fun k hk => ?_⟩
    · simp only [refFallback, hne hd, Bool.not_false, if_true]
    · refine ⟨List.mem_flatMap.2 ⟨k, hk, by simp⟩, List.mem_flatMap.2 ⟨k, hk, by simp⟩⟩
  · simp [refFallback, hm]
  · simp [refFallback, hm, hk]
  · refine ⟨firedMatched X tr, ?_, fun _ h => h⟩
    have hu : (if tried then BAnswer.undecided else b) = .undecided := by
      rcases hb with rfl | rfl <;> simp
    simp [refFallback, hm, hu, hf]
  · rcases h with h | rfl | h | rfl | rfl
    · simp [refFallback, h]
    · simp [refFallback]
    · simp [refFallback, hne h]
    · simp [refFallback]
    · simp [refFallback]

/-! ### Wrong fallbacks -/

/-- The fallback before this rule: every name-blind verdict passes as it is. -/
def nu050_passThrough : FallbackFn := fun _ _ _ _ _ _ nb _ _ =>
  match nb with
  | .proven => .proven
  | .violated tr => .violated tr
  | .unknown => .unknown []

/-- A fallback that refuses a key drain's `Proven` but never asks Route B. -/
def nu050_noRouteB : FallbackFn := fun N K _ _ X d nb tried _ =>
  refFallback N K X d nb tried .undecided

/-- The fallback before the rule on an `Unknown`: only a name-blind `Violated` goes to Route B, and
every `Unknown` is final. -/
def nu050_violatedOnly : FallbackFn := fun N K _ _ X d nb tried b =>
  match nb with
  | .unknown => .unknown []
  | _ => refFallback N K X d nb tried b

/-- A fallback that hands an `Unknown` to Route B even when Route B was tried earlier. -/
def nu050_routeBTwice : FallbackFn := fun N K _ _ X d nb _ b =>
  refFallback N K X d nb false b

/-- A fallback that asks Route B but keeps every `Violated` it does not decide. -/
def nu050_keepViolated : FallbackFn := fun N K _ _ X d nb tried b =>
  match nb with
  | .violated tr =>
    match (if tried then BAnswer.undecided else b) with
    | .proven => .proven
    | .violated tb => .violated (some tb)
    | .undecided => .violated tr
  | _ => refFallback N K X d nb tried b

/-! ## The nets of AC5 and AC6 -/

/-! Places of AC5: `go1` 0, `go2` 1, `budget` 2, `A` 3, `B` 4, `ready` 5, `done` 6, `X` 7. A
token's value is its name, and every key reads it as is. -/

/-- `F1: go1, budget → A, B`, a mint. -/
def fbF1 : NTransition PlaceId :=
  { name := "F1", inputs := [⟨0, .one⟩, ⟨2, .one⟩], inhibitors := [], reads := [], resets := [] }

/-- `F2: go2, budget → A, ready`, a mint. -/
def fbF2 : NTransition PlaceId :=
  { name := "F2", inputs := [⟨1, .one⟩, ⟨2, .one⟩], inhibitors := [], reads := [], resets := [] }

/-- `J`: `atLeast(1)` from `A`, one from `B`, one from `ready`, into `done`. -/
def fbJ : NTransition PlaceId :=
  { name := "J", inputs := [⟨3, .atLeast 1⟩, ⟨4, .one⟩, ⟨5, .one⟩], inhibitors := [], reads := [],
    resets := [] }

/-- `G: A, done → X`. -/
def fbG : NTransition PlaceId :=
  { name := "G", inputs := [⟨3, .one⟩, ⟨6, .one⟩], inhibitors := [], reads := [], resets := [] }

/-- `J`'s match: `A` and `B` by name. -/
def fbMs : MatchSpec PlaceId (KeyFn Nat Nat) := { keys := [(3, some), (4, some)] }

/-- The ν transitions of AC5. -/
def fbTF1 : NuTrans PlaceId (KeyFn Nat Nat) := { base := { core := fbF1, out := some (.and (.place 3) (.place 4)) } }
/-- See `fbTF1`. -/
def fbTF2 : NuTrans PlaceId (KeyFn Nat Nat) := { base := { core := fbF2, out := some (.and (.place 3) (.place 5)) } }
/-- See `fbTF1`. -/
def fbTJ : NuTrans PlaceId (KeyFn Nat Nat) := { base := { core := fbJ, out := some (.place 6) }, mspec := some fbMs }
/-- See `fbTF1`. -/
def fbTG : NuTrans PlaceId (KeyFn Nat Nat) := { base := { core := fbG, out := some (.place 7) } }

/-- The net of AC5. -/
def fbNet : List (NuTrans PlaceId (KeyFn Nat Nat)) := [fbTF1, fbTF2, fbTJ, fbTG]

/-- AC5's initial marking: one token on `go1`, one on `go2`, two on `budget`. -/
def fbM0 : QMarking PlaceId (Stamped Nat) := fun p =>
  if p = 0 then [⟨0, 0⟩] else if p = 1 then [⟨0, 1⟩] else if p = 2 then [⟨0, 2⟩, ⟨0, 3⟩] else []

/-- `F1` mints name 10 onto `A` and `B`. -/
def fbE1 : List (PlaceId × Stamped Nat) := [(3, ⟨10, 4⟩), (4, ⟨10, 5⟩)]
/-- `F2` mints name 11 onto `A` and `ready`. -/
def fbE2 : List (PlaceId × Stamped Nat) := [(3, ⟨11, 6⟩), (5, ⟨11, 7⟩)]
/-- `J` marks `done`. -/
def fbE3 : List (PlaceId × Stamped Nat) := [(6, ⟨0, 8⟩)]
/-- `G` marks `X`. -/
def fbE4 : List (PlaceId × Stamped Nat) := [(7, ⟨0, 9⟩)]

/-- After `F1`. -/
def fbM1 : QMarking PlaceId (Stamped Nat) := qFire fbM0 fbTF1.base fbE1
/-- After `F2`. -/
def fbM2 : QMarking PlaceId (Stamped Nat) := qFire fbM1 fbTF2.base fbE2
/-- After `J` on name 10: the token of name 11 stays on `A`. -/
def fbM3 : QMarking PlaceId (Stamped Nat) := qAppend (nuConsume fbMs fbTJ fbM2 10) fbE3
/-- After `G`. -/
def fbM4 : QMarking PlaceId (Stamped Nat) := qFire fbM3 fbTG.base fbE4

/-- The flat net of AC5 (`flatten`: one row per transition, each with its one branch). -/
def fbFlat : FlatNet :=
  [(Link.toTransition fbF1, [3, 4]), (Link.toTransition fbF2, [3, 5]),
   (Link.toTransition fbJ, [6]), (Link.toTransition fbG, [7])]

/-- A firing of a transition of the net without a match is a step, by its queue semantics. -/
private theorem fb_qstep (t : NuTrans PlaceId (KeyFn Nat Nat)) (hmem : t ∈ fbNet)
    (ht : t.mspec = none) (M : QMarking PlaceId (Stamped Nat)) (e : List (PlaceId × Stamped Nat))
    (hen : enabledNA (qCount M) t.base.core = true)
    (hdep : ∃ ch, deposit (nconsumed (qCount M) t.base.core) t.base.out ch = some (e.map Prod.fst)) :
    RefNuStep fbNet M (qFire M t.base e) := by
  refine ⟨t, hmem, none, qDelivered M t.base, e, ?_⟩
  unfold RefNuFire
  rw [ht]
  unfold RefQFire
  exact ⟨rfl, hen, hdep, rfl, rfl⟩

/-- **The executor marks `X`.** `F1` mints 10, `F2` mints 11, `J` joins on 10 and drains only
the tokens of 10 from `A`, and `G` fires on the token of 11 that `J` left there. -/
theorem nu050_keyDrain_nu_run : RefNuReach fbNet fbM0 fbM4 ∧ qCount fbM4 7 = 1 := by
  have s1 : RefNuStep fbNet fbM0 fbM1 :=
    fb_qstep fbTF1 (by simp [fbNet]) rfl fbM0 fbE1 (by decide) ⟨.action 0, rfl⟩
  have s2 : RefNuStep fbNet fbM1 fbM2 :=
    fb_qstep fbTF2 (by simp [fbNet]) rfl fbM1 fbE2 (by decide) ⟨.action 0, rfl⟩
  have s3 : RefNuStep fbNet fbM2 fbM3 := by
    refine ⟨fbTJ, by simp [fbNet], some 10, nuDelivered fbMs fbTJ fbM2 10, fbE3, ?_⟩
    refine (refNuFire_matched (ms := fbMs) rfl _ _ _ _ _).2
      ⟨10, rfl, ?_, ?_, ⟨.action 0, rfl⟩, ?_, rfl, rfl⟩
    · decide
    · decide
    · intro r hr
      simp [fbMs] at hr
  have s4 : RefNuStep fbNet fbM3 fbM4 :=
    fb_qstep fbTG (by simp [fbNet]) rfl fbM3 fbE4 (by decide) ⟨.action 0, rfl⟩
  refine ⟨?_, by decide⟩
  exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail
    (Relation.ReflTransGen.single s1) s2) s3) s4

/-- **The step.** From the same counts, `J` on name 10 leaves one token on `A` (the token of 11),
while the flat fire relation empties `A`. -/
theorem nu050_keyDrain_step :
    qCount fbM3 3 = 1 ∧ fireA (qCount fbM2) (Link.toTransition fbJ) [6] 3 = 0 := by
  constructor <;> decide

/-- The invariant of the flat net of AC5: `go1` (or `go2`), the arm it feeds, `done` and `X` hold
one token between them, `done` marked means `A` is empty, and `X` is empty. -/
def fbInv (a : AMarking) : Prop :=
  a 0 + a 4 + a 6 + a 7 ≤ 1 ∧ a 1 + a 5 + a 6 + a 7 ≤ 1 ∧ (a 6 = 0 ∨ a 3 = 0) ∧ a 7 = 0

/-- **The flat net never marks `X`.** Its `J` empties `A`, and after `J` neither mint can fire. -/
theorem nu050_keyDrain_flat : ∀ a, ReachA fbFlat (qCount fbM0) a → a 7 = 0 := by
  intro a h
  suffices fbInv a from this.2.2.2
  induction h using ReachA.rec' with
  | init =>
    unfold fbInv
    refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
  | step _ hmem hen ih =>
    rename_i a' ft
    obtain ⟨h1, h2, h3, h4⟩ := ih
    simp only [fbFlat, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;>
      simp [enabledA, fbInv, fireA, consumeAllAt, specAt, pre, post, Link.toTransition,
        Link.toInSpec, fbF1, fbF2, fbJ, fbG, Card.required, Card.consumesAll] at hen ⊢ <;>
      omega

/-- **A key drain breaks the over-approximation.** On the net of AC5 the reference ν executor
reaches a marking with a token on `X`, and the flat net reaches none. -/
@[evidence cites "NU-050" "A key drain: an atLeast or all input of a matched transition on one of its key places. The executor takes only the chosen name's tokens and leaves the other names' tokens, the flat net empties the place, so a marking the executor reaches can be unreachable in the flat net and a name-blind Proven can be false (the net of AC5: the reference ν executor marks X, the flat net never does)."]
theorem nu050_keyDrain_not_overapprox :
    (∃ M, RefNuReach fbNet fbM0 M ∧ 1 ≤ qCount M 7) ∧
      ∀ a, ReachA fbFlat (qCount fbM0) a → a 7 = 0 :=
  ⟨⟨fbM4, nu050_keyDrain_nu_run.1, by rw [nu050_keyDrain_nu_run.2]⟩, nu050_keyDrain_flat⟩

/-! Places of AC6: `job` 0, `job2` 1, `budget` 2, `A` 3, `B` 4, `done` 5. -/

/-- `J: A, B → budget, done`, keyed on `A` and `B`. -/
def fbJ6 : NuTrans PlaceId (KeyFn Nat Nat) :=
  { base := { core := { name := "J", inputs := [⟨3, .one⟩, ⟨4, .one⟩], inhibitors := [], reads := [],
                        resets := [] },
              out := some (.and (.place 2) (.place 5)) },
    mspec := some { keys := [(3, some), (4, some)] } }

/-- The net of AC6. -/
def fbNet6 : List (NuTrans PlaceId (KeyFn Nat Nat)) :=
  [{ base := { core := { name := "F1", inputs := [⟨0, .one⟩, ⟨2, .one⟩], inhibitors := [], reads := [],
                         resets := [] }, out := some (.place 3) } },
   { base := { core := { name := "F2", inputs := [⟨1, .one⟩, ⟨2, .one⟩], inhibitors := [], reads := [],
                         resets := [] }, out := some (.place 4) } },
   fbJ6]

/-- **The lines bite on the nets of AC5, AC6 and AC8.** AC5's only key drain is `J` on `A`, and
the reference turns a name-blind `Proven` into `Unknown` naming both, and keeps an `Unknown` there
whatever Route B would answer. AC6 has no key drain; a name-blind `Violated` whose run fires `F1`,
`F2` and the matched `J` is Route B's `Proven` when Route B is tried and proves, and `Unknown`
naming `J` when Route B does not decide. AC8 is AC6's net left `Unknown` by the pipeline: Route
B's `Proven` decides it, and an undecided Route B keeps the `Unknown` (AC9's shape). -/
@[evidence nonvacuous NU_050_fallback]
theorem NU_050_fallback_nonvacuous :
    keyDrains fbNet = [("J", 3)] ∧
    refFallback PlaceId (KeyFn Nat Nat) fbNet true .proven false .undecided = .unknown ["J", "3"] ∧
    keyDrains fbNet6 = [] ∧
    refFallback PlaceId (KeyFn Nat Nat) fbNet6 true (.violated (some ["F1", "F2", "J"])) false
      .proven = .proven ∧
    refFallback PlaceId (KeyFn Nat Nat) fbNet6 true (.violated (some ["F1", "F2", "J"])) false
      .undecided = .unknown ["J"] ∧
    refFallback PlaceId (KeyFn Nat Nat) fbNet6 true (.violated (some ["F1"])) false .undecided =
      .violated (some ["F1"]) ∧
    refFallback PlaceId (KeyFn Nat Nat) fbNet6 true .unknown false .proven = .proven ∧
    refFallback PlaceId (KeyFn Nat Nat) fbNet6 true .unknown false .undecided = .unknown [] ∧
    refFallback PlaceId (KeyFn Nat Nat) fbNet true .unknown false .proven = .unknown [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Passing a key drain's name-blind `Proven` through, as the verifier did before, breaks line 1
on the net of AC5. -/
@[evidence forbids NU_050_fallback]
theorem NU_050_fallback_forbids_passThrough : ¬ NU_050_fallback nu050_passThrough := by
  intro h
  obtain ⟨r, hr, -⟩ := (h PlaceId (KeyFn Nat Nat) fbNet).1 (by decide) true false .undecided
  simp [nu050_passThrough] at hr

/-- Never asking Route B breaks line 2 on the net of AC6: the name-blind `Violated` whose run
joins two names stays `Unknown` where Route B proves the property. -/
@[evidence forbids NU_050_fallback]
theorem NU_050_fallback_forbids_noRouteB : ¬ NU_050_fallback nu050_noRouteB := by
  intro h
  have := (((h PlaceId (KeyFn Nat Nat) fbNet6).2.1 (by decide)).1 (some ["F1", "F2", "J"])).1
  revert this
  decide

/-- Keeping every `Unknown` final, as the verifier did before, breaks line 2 on the net of AC8:
the `Unknown` the pipeline leaves stays `Unknown` where Route B proves the property. -/
@[evidence forbids NU_050_fallback]
theorem NU_050_fallback_forbids_violatedOnly : ¬ NU_050_fallback nu050_violatedOnly := by
  intro h
  have := ((((h PlaceId (KeyFn Nat Nat) fbNet6).2.1 (by decide)).2 (by decide))).1
  revert this
  decide

/-- Handing an `Unknown` to Route B a second time breaks line 4 on the net of AC6: Route B was
tried earlier, so its `Proven` now is not the verdict. -/
@[evidence forbids NU_050_fallback]
theorem NU_050_fallback_forbids_routeBTwice : ¬ NU_050_fallback nu050_routeBTwice := by
  intro h
  obtain ⟨r, hr⟩ := (h PlaceId (KeyFn Nat Nat) fbNet6).2.2.2 true true .proven
    (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hp : nu050_routeBTwice PlaceId (KeyFn Nat Nat) fbNet6 true .unknown true .proven = .proven := by
    decide
  rw [hp] at hr
  cases hr

/-- Keeping a `Violated` Route B does not decide breaks line 3 on the net of AC6. -/
@[evidence forbids NU_050_fallback]
theorem NU_050_fallback_forbids_keepViolated : ¬ NU_050_fallback nu050_keepViolated := by
  intro h
  obtain ⟨r, hr, -⟩ := (h PlaceId (KeyFn Nat Nat) fbNet6).2.2.1 (by decide) (some ["F1", "F2", "J"])
    false .undecided (Or.inr rfl) (by decide)
  simp [nu050_keepViolated] at hr

end Libpetri.Spec
