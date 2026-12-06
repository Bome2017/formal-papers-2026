module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaofeng Zhou, Guangyu Hu, Hongce Zhang,
   Wei Zhang, "A-IC3: Learning-Guided Adaptive Inductive Generalization for Hardware Model
   Checking", arXiv:2604.21688, https://arxiv.org/abs/2604.21688. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Boolean Transition Systems, IC3 Frames, and Inductive Generalization

Formalizes Section 2.1 ("Transition Systems and IC3/PDR") and Section 2.2 ("Inductive
Generalization and CTG-Based Methods") of Zhou, Hu, Zhang, and Zhang (`arXiv:2604.21688`,
`main.tex`, lines 204–308).

## Main definitions

- `BoolTransitionSystem`: Boolean transition system `⟨V, T(V, V'), I(V)⟩` (`main.tex:208-212`)
  bridged to `Cslib.LTS (V → Bool) Unit`.
- `Cube`, `Cube.eval`, `Cube.negate`, `Clause.negate`, `Frame`, `Frame.holds`: clauses,
  cubes, negation duality, and CNF frames built on `Cslib.Logic.PL.{Literal, Clause, CNF}`
  (`main.tex:213-217, 236-240`).
- `IsInductiveInvariant`: inductive invariant conditions of Equation (1) (`eq:inv`,
  `main.tex:224-231`).
- `IsIC3FrameSeq`: IC3 frame sequence invariants of Equation (2) (`eq:frames`,
  `main.tex:241-250`) combining the standing initialization `F₀ ≡ I` (`main.tex:241`) with
  monotonicity, relative transition over-approximation, and property safety.
- `IsLiteralEq2FrameSeq`: literal Equation (2) condition using `F₀(V) → I(V)` (`main.tex:245`)
  without `I(V) → F₀(V)`.
- `IsInductiveRelative`, `IsGeneralization`, `addClauseUpTo`, `pushClauseAt`: relative
  inductiveness, literal-dropping CTI generalization, blocking, and clause propagation
  (`main.tex:259-290`).

## Main results

- `isInductiveInvariant_overapprox` and `isInductiveInvariant_sound`: any inductive invariant
  over-approximates all reachable states and proves safety (`main.tex:232-234`).
- `exists_inductiveInvariant_iff_isSafe`: safety is equivalent to existence of an inductive
  invariant.
- `ic3FrameSeq_overapprox_reachableWithin`, `ic3FrameSeq_mono`, and
  `ic3FrameSeq_inductiveInvariant_of_equiv`: frame over-approximation, monotonicity, and
  inductive-invariant certification upon adjacent frame coincidence `F_k ≡ F_{k+1}`
  (`main.tex:251-255`).
- `literalEq2_not_sound`: concrete counterexample showing `F₀(V) → I(V)` (`main.tex:245`)
  without `I(V) → F₀(V)` does not certify safety on adjacent frame coincidence.
- `generalization_excludes_cti`, `generalization_blocks_superset`,
  `addClauseUpTo_preserves_ic3FrameSeq`, `pushClauseAt_preserves_ic3FrameSeq`, and
  `ic3FrameSeq_exists_adjacent_equiv`: soundness of CTI generalization, blocking, propagation,
  and finite-state frame stabilization.
-/

public section

namespace Papers.arxiv_2604_21688

open Cslib Cslib.Logic.PL

/-- A Boolean transition system `⟨V, T(V, V'), I(V)⟩` over state variables `V`
(`main.tex:208-212`). States are Boolean valuations `V → Bool`. -/
@[ext]
structure BoolTransitionSystem (V : Type*) where
  /-- Initial-state set `I(V)`. -/
  initSet : Set (V → Bool)
  /-- Transition relation `T(V, V')`. -/
  transSet : Set ((V → Bool) × (V → Bool))

namespace BoolTransitionSystem

variable {V : Type*} (sys : BoolTransitionSystem V)

/-- Initial-state predicate `I(V)` (`s ∈ sys.initSet`). -/
def init (s : V → Bool) : Prop :=
  s ∈ sys.initSet

/-- Transition relation `T(V, V')` (`(s, s') ∈ sys.transSet`). -/
def trans (s s' : V → Bool) : Prop :=
  (s, s') ∈ sys.transSet

/-- Characterization of `sys.init s` via membership in `sys.initSet`. -/
theorem init_def (s : V → Bool) : sys.init s ↔ s ∈ sys.initSet :=
  Iff.rfl

/-- Characterization of `sys.trans s s'` via membership in `sys.transSet`. -/
theorem trans_def (s s' : V → Bool) : sys.trans s s' ↔ (s, s') ∈ sys.transSet :=
  Iff.rfl

/-- Underlying unlabelled `Cslib.LTS` (with `Unit` labels) induced by `sys.trans`. -/
def toLTS : LTS (V → Bool) Unit where
  Tr s _ s' := sys.trans s s'

/-- `s` is reachable from an initial state in at most `k` transitions (`main.tex:251-252`). -/
def ReachableWithin (k : ℕ) (s : V → Bool) : Prop :=
  ∃ s₀, sys.init s₀ ∧ ∃ μs : List Unit, μs.length ≤ k ∧ sys.toLTS.MTr s₀ μs s

/-- `s` is reachable from an initial state in finitely many transitions (`main.tex:232-234`). -/
def Reachable (s : V → Bool) : Prop :=
  ∃ s₀, sys.init s₀ ∧ sys.toLTS.CanReach s₀ s

/-- Safety of `sys` with respect to safety property `P(V)`: every reachable state satisfies `P`
(`main.tex:218-219, 232-234`). -/
def IsSafe (P : (V → Bool) → Prop) : Prop :=
  ∀ s, sys.Reachable s → P s

/-- Initial states are reachable in `0` steps. -/
theorem reachableWithin_zero_of_init {s : V → Bool} (h : sys.init s) :
    sys.ReachableWithin 0 s :=
  ⟨s, h, [], Nat.le_refl 0, LTS.MTr.refl⟩

/-- Bounded reachability is monotone in the step bound `k`. -/
theorem reachableWithin_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {s : V → Bool}
    (h : sys.ReachableWithin k₁ s) : sys.ReachableWithin k₂ s := by
  obtain ⟨s₀, h₀, μs, hlen, hmtr⟩ := h
  exact ⟨s₀, h₀, μs, le_trans hlen hk, hmtr⟩

/-- Taking one transition increments the bounded-reachability horizon by `1`. -/
theorem reachableWithin_step {k : ℕ} {s s' : V → Bool} (h : sys.ReachableWithin k s)
    (ht : sys.trans s s') : sys.ReachableWithin (k + 1) s' := by
  obtain ⟨s₀, h₀, μs, hlen, hmtr⟩ := h
  refine ⟨s₀, h₀, μs ++ [()], ?_, hmtr.stepR sys.toLTS ht⟩
  simp only [List.length_append, List.length_singleton]
  omega

/-- Every initial state is reachable. -/
theorem reachable_of_init {s : V → Bool} (h : sys.init s) : sys.Reachable s :=
  ⟨s, h, LTS.CanReach.refl sys.toLTS s⟩

/-- Reachability is closed under single transitions. -/
theorem reachable_step {s s' : V → Bool} (h : sys.Reachable s) (ht : sys.trans s s') :
    sys.Reachable s' := by
  obtain ⟨s₀, h₀, μs, hmtr⟩ := h
  exact ⟨s₀, h₀, μs ++ [()], hmtr.stepR sys.toLTS ht⟩

/-- Reachability is the union of bounded reachabilities over all horizons `k : ℕ`. -/
theorem reachable_iff_exists_reachableWithin {s : V → Bool} :
    sys.Reachable s ↔ ∃ k, sys.ReachableWithin k s := by
  constructor
  · rintro ⟨s₀, h₀, μs, hmtr⟩
    exact ⟨μs.length, s₀, h₀, μs, Nat.le_refl _, hmtr⟩
  · rintro ⟨_, s₀, h₀, μs, _, hmtr⟩
    exact ⟨s₀, h₀, μs, hmtr⟩

/-- `Cslib.LTS.TrInv` on `sys.toLTS` coincides with transition invariance under `sys.trans`. -/
theorem trInv_toLTS_iff (p : (V → Bool) → Prop) :
    sys.toLTS.TrInv p ↔ ∀ s s', sys.trans s s' → p s → p s' := by
  constructor
  · intro h s s' ht hs
    exact h s () s' ht hs
  · intro h s _ s' ht hs
    exact h s s' ht hs

end BoolTransitionSystem

/-- A cube is a conjunction of propositional literals over `V` (`main.tex:215-217`),
represented as a list of `Cslib.Logic.PL.Literal V`. -/
abbrev Cube (V : Type*) : Type _ := List (Literal V)

/-- Evaluate a cube `s` as the conjunction of its literals under state valuation `σ`. -/
def Cube.eval {V : Type*} (σ : V → Bool) (s : Cube V) : Bool :=
  s.all (Literal.eval σ)

/-- Negate a cube `s` into a clause `¬s` by negating each literal (`main.tex:215-217`). -/
def Cube.negate {V : Type*} (s : Cube V) : Clause V :=
  s.map Std.Sat.Literal.negate

/-- Negate a clause `c` into a cube `¬c` by negating each literal (`main.tex:215-217`). -/
def Clause.negate {V : Type*} (c : Clause V) : Cube V :=
  c.map Std.Sat.Literal.negate

/-- Empty cube evaluates to `true`. -/
@[simp]
theorem cube_eval_nil {V : Type*} (σ : V → Bool) : Cube.eval σ ([] : Cube V) = true := by
  simp [Cube.eval]

/-- Evaluation of a cons cube splits as Boolean conjunction. -/
@[simp]
theorem cube_eval_cons {V : Type*} (σ : V → Bool) (l : Literal V) (s : Cube V) :
    Cube.eval σ (l :: s) = (Literal.eval σ l && Cube.eval σ s) := by
  simp [Cube.eval]

/-- A cube holds at `σ` iff every literal in the cube evaluates to `true` at `σ`. -/
theorem cube_eval_eq_true_iff {V : Type*} (σ : V → Bool) (s : Cube V) :
    Cube.eval σ s = true ↔ ∀ l ∈ s, Literal.eval σ l = true := by
  simp [Cube.eval]

/-- De Morgan duality: negating a cube yields a clause whose evaluation is the Boolean negation
of the cube (`main.tex:215-217`). -/
theorem clause_eval_negate_cube {V : Type*} (σ : V → Bool) (s : Cube V) :
    (Cube.negate s).eval σ = !(Cube.eval σ s) := by
  induction s with
  | nil =>
    simp [Cube.negate, Clause.eval_nil]
  | cons l t ih =>
    simp only [Cube.negate, List.map_cons, Clause.eval_cons, Literal.eval_negate,
      cube_eval_cons, Bool.not_and]
    rw [← Cube.negate, ih]

/-- De Morgan duality: negating a clause yields a cube whose evaluation is the Boolean negation
of the clause (`main.tex:215-217`). -/
theorem cube_eval_negate_clause {V : Type*} (σ : V → Bool) (c : Clause V) :
    Cube.eval σ (Clause.negate c) = !(c.eval σ) := by
  induction c with
  | nil =>
    simp [Clause.negate, Clause.eval_nil]
  | cons l t ih =>
    simp only [Clause.negate, List.map_cons, cube_eval_cons, Literal.eval_negate,
      Clause.eval_cons, Bool.not_or]
    rw [← Clause.negate, ih]

/-- Negating a cube twice returns the original cube. -/
@[simp]
theorem clause_negate_cube_negate {V : Type*} (s : Cube V) :
    Clause.negate (Cube.negate s) = s := by
  simp [Clause.negate, Cube.negate, Function.comp_def, Cslib.Logic.PL.negate_negate]

/-- Negating a clause twice returns the original clause. -/
@[simp]
theorem cube_negate_clause_negate {V : Type*} (c : Clause V) :
    Cube.negate (Clause.negate c) = c := by
  simp [Clause.negate, Cube.negate, Function.comp_def, Cslib.Logic.PL.negate_negate]

/-- An IC3 frame `Fᵢ = c₁ ∧ ⋯ ∧ c_{nᵢ}` is a CNF formula (`main.tex:236-240`). -/
abbrev Frame (V : Type*) : Type _ := CNF V

/-- Semantic satisfaction of a frame `F` at Boolean state `σ`. -/
def Frame.holds {V : Type*} (F : Frame V) (σ : V → Bool) : Prop :=
  F.eval σ = true

/-- A state satisfies a frame iff it satisfies every clause in the frame. -/
theorem frame_holds_iff {V : Type*} (F : Frame V) (σ : V → Bool) :
    Frame.holds F σ ↔ ∀ c ∈ F, c.eval σ = true :=
  CNF.eval_eq_true_iff σ F

/-- Adding a clause `c` to a frame conjoins `c` to its semantics. -/
theorem frame_holds_cons_iff {V : Type*} (c : Clause V) (F : Frame V) (σ : V → Bool) :
    Frame.holds (c :: F) σ ↔ c.eval σ = true ∧ Frame.holds F σ := by
  simp [Frame.holds, CNF.eval_cons]

/-- Equation (1) (`eq:inv`, `main.tex:224-231`): `inv` is an inductive invariant of `sys`
proving safety property `P`. -/
structure IsInductiveInvariant {V : Type*} (sys : BoolTransitionSystem V)
    (P inv : (V → Bool) → Prop) : Prop where
  /-- Initiation: `I(V) → INV(V)` (`main.tex:227`). -/
  init_imp : ∀ s, sys.init s → inv s
  /-- Consecution: `INV(V) ∧ T(V, V') → INV(V')` (`main.tex:228`). -/
  consecution : ∀ s s', inv s → sys.trans s s' → inv s'
  /-- Safety: `INV(V) → P(V)` (`main.tex:229`). -/
  safe : ∀ s, inv s → P s

/-- Any inductive invariant over-approximates all reachable states (`main.tex:232-233`). -/
theorem isInductiveInvariant_overapprox {V : Type*} {sys : BoolTransitionSystem V}
    {P inv : (V → Bool) → Prop} (hinv : IsInductiveInvariant sys P inv) {s : V → Bool}
    (hr : sys.Reachable s) : inv s := by
  obtain ⟨s₀, h₀, μs, hmtr⟩ := hr
  have htr : sys.toLTS.TrInv inv :=
    (sys.trInv_toLTS_iff inv).mpr fun a b ht ha ↦ hinv.consecution a b ha ht
  exact LTS.mtrInv_of_trInv htr s₀ μs s hmtr (hinv.init_imp s₀ h₀)

/-- Soundness of inductive invariants (`main.tex:232-234`): existence of an inductive invariant
satisfying Equation (1) proves safety `P`. -/
theorem isInductiveInvariant_sound {V : Type*} {sys : BoolTransitionSystem V}
    {P inv : (V → Bool) → Prop} (hinv : IsInductiveInvariant sys P inv) : sys.IsSafe P :=
  fun _ hr ↦ hinv.safe _ (isInductiveInvariant_overapprox hinv hr)

/-- Completeness of inductive invariants: a system is safe iff an inductive invariant exists
(witnessed by `sys.Reachable`). -/
theorem exists_inductiveInvariant_iff_isSafe {V : Type*} (sys : BoolTransitionSystem V)
    (P : (V → Bool) → Prop) :
    (∃ inv, IsInductiveInvariant sys P inv) ↔ sys.IsSafe P := by
  constructor
  · rintro ⟨_, hinv⟩
    exact isInductiveInvariant_sound hinv
  · intro hsafe
    refine ⟨sys.Reachable, ?_⟩
    exact
      { init_imp := fun _ h ↦ sys.reachable_of_init h
        consecution := fun _ _ hr ht ↦ sys.reachable_step hr ht
        safe := hsafe }

/-- IC3 frame sequence `F₀, …, F_N` (`main.tex:241-250`) combining the standing initialization
`F₀ ≡ I(V)` (`main.tex:241, 245`) with monotonicity, transition over-approximation, and
property safety. -/
structure IsIC3FrameSeq {V : Type*} (sys : BoolTransitionSystem V)
    (P : (V → Bool) → Prop) (N : ℕ) (F : Fin (N + 1) → Frame V) : Prop where
  /-- Exact initial-frame characterization `F₀(V) ↔ I(V)` (`main.tex:241, 245`). -/
  init_iff : ∀ s, Frame.holds (F 0) s ↔ sys.init s
  /-- Monotonicity `Fᵢ(V) → Fᵢ₊₁(V)` for all `i < N` (`main.tex:246`). -/
  step_mono : ∀ (i : ℕ) (hi : i < N) (s : V → Bool),
    Frame.holds (F ⟨i, by omega⟩) s → Frame.holds (F ⟨i + 1, by omega⟩) s
  /-- Transition over-approximation `Fᵢ(V) ∧ T(V, V') → Fᵢ₊₁(V')` (`main.tex:247`). -/
  step_trans : ∀ (i : ℕ) (hi : i < N) (s s' : V → Bool),
    Frame.holds (F ⟨i, by omega⟩) s → sys.trans s s' → Frame.holds (F ⟨i + 1, by omega⟩) s'
  /-- Property safety `Fᵢ(V) → P(V)` for all `i ≤ N` (`main.tex:248`). -/
  safe : ∀ (i : Fin (N + 1)) (s : V → Bool), Frame.holds (F i) s → P s

/-- Monotonicity across arbitrary indices `i ≤ j` (`main.tex:252-253`). -/
theorem ic3FrameSeq_mono {V : Type*} {sys : BoolTransitionSystem V} {P : (V → Bool) → Prop}
    {N : ℕ} {F : Fin (N + 1) → Frame V} (hF : IsIC3FrameSeq sys P N F)
    {i j : Fin (N + 1)} (hij : i ≤ j) {s : V → Bool}
    (hs : Frame.holds (F i) s) : Frame.holds (F j) s := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  have aux : ∀ m (hm : m < N + 1), i ≤ m → Frame.holds (F ⟨m, hm⟩) s := by
    intro m
    induction m with
    | zero =>
      intro hm him
      have heq : i = 0 := Nat.eq_zero_of_le_zero him
      subst heq
      exact hs
    | succ m ih =>
      intro hm him
      rcases Nat.eq_or_lt_of_le him with rfl | hlt
      · exact hs
      · have hle : i ≤ m := Nat.lt_succ_iff.mp hlt
        exact hF.step_mono m (by omega) s (ih (by omega) hle)
  exact aux j hj hij

/-- Every frame `Fᵢ` over-approximates all states reachable from `I` in at most `i` transitions
(`main.tex:251-252`). -/
theorem ic3FrameSeq_overapprox_reachableWithin {V : Type*} {sys : BoolTransitionSystem V}
    {P : (V → Bool) → Prop} {N : ℕ} {F : Fin (N + 1) → Frame V}
    (hF : IsIC3FrameSeq sys P N F) (i : Fin (N + 1)) {s : V → Bool}
    (hr : sys.ReachableWithin i.val s) : Frame.holds (F i) s := by
  obtain ⟨s₀, h₀, μs, hlen, hmtr⟩ := hr
  have aux : ∀ (l : List Unit) (t : V → Bool), sys.toLTS.MTr s₀ l t →
      ∀ (hl : l.length ≤ N), Frame.holds (F ⟨l.length, by omega⟩) t := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro t hm _
      cases hm
      exact (hF.init_iff s₀).mpr h₀
    | append_singleton xs u ih =>
      intro t hm hl
      obtain ⟨m, hmx, hmu⟩ := LTS.MTr.split hm
      have ht : sys.trans m t := LTS.MTr.single_invert sys.toLTS m u t hmu
      have hxs : xs.length < N := by
        simp only [List.length_append, List.length_singleton] at hl
        omega
      have hm_holds : Frame.holds (F ⟨xs.length, by omega⟩) m := ih m hmx (by omega)
      have hstep := hF.step_trans xs.length hxs m t hm_holds ht
      simpa only [List.length_append, List.length_singleton] using hstep
  have hlenN : μs.length ≤ N := le_trans hlen (Nat.lt_succ_iff.mp i.isLt)
  have hcur : Frame.holds (F ⟨μs.length, by omega⟩) s := aux μs s hmtr hlenN
  exact ic3FrameSeq_mono hF (Fin.mk_le_mk.mpr hlen) hcur

/-- Fixed-point certification (`main.tex:254-255`): when two adjacent frames coincide
(`F_k ≡ F_{k+1}`), `F_k` is an inductive invariant satisfying Equation (1), and `sys` is safe. -/
theorem ic3FrameSeq_inductiveInvariant_of_equiv {V : Type*} {sys : BoolTransitionSystem V}
    {P : (V → Bool) → Prop} {N : ℕ} {F : Fin (N + 1) → Frame V}
    (hF : IsIC3FrameSeq sys P N F) (k : ℕ) (hk : k < N)
    (heq : ∀ s, Frame.holds (F ⟨k + 1, by omega⟩) s → Frame.holds (F ⟨k, by omega⟩) s) :
    IsInductiveInvariant sys P (Frame.holds (F ⟨k, by omega⟩)) :=
  { init_imp := fun s hs ↦
      ic3FrameSeq_mono hF (Fin.mk_le_mk.mpr (Nat.zero_le k)) ((hF.init_iff s).mpr hs)
    consecution := fun s s' hs ht ↦ heq s' (hF.step_trans k hk s s' hs ht)
    safe := hF.safe ⟨k, by omega⟩ }

/-- Corollary (`main.tex:254-255`): adjacent frame coincidence certifies safety `sys.IsSafe P`. -/
theorem ic3FrameSeq_safe_of_equiv {V : Type*} {sys : BoolTransitionSystem V}
    {P : (V → Bool) → Prop} {N : ℕ} {F : Fin (N + 1) → Frame V}
    (hF : IsIC3FrameSeq sys P N F) (k : ℕ) (hk : k < N)
    (heq : ∀ s, Frame.holds (F ⟨k + 1, by omega⟩) s → Frame.holds (F ⟨k, by omega⟩) s) :
    sys.IsSafe P :=
  isInductiveInvariant_sound (ic3FrameSeq_inductiveInvariant_of_equiv hF k hk heq)

/-- Literal Equation (2) (`main.tex:245-248`) read in isolation with `F₀(V) → I(V)` instead of
`I(V) → F₀(V)`. -/
structure IsLiteralEq2FrameSeq {V : Type*} (sys : BoolTransitionSystem V)
    (P : (V → Bool) → Prop) (N : ℕ) (F : Fin (N + 1) → Frame V) : Prop where
  /-- Literal line 245 direction `F₀(V) → I(V)`. -/
  frame0_imp_init : ∀ s, Frame.holds (F 0) s → sys.init s
  /-- Monotonicity `Fᵢ(V) → Fᵢ₊₁(V)` for `i < N`. -/
  step_mono : ∀ (i : ℕ) (hi : i < N) (s : V → Bool),
    Frame.holds (F ⟨i, by omega⟩) s → Frame.holds (F ⟨i + 1, by omega⟩) s
  /-- Transition condition `Fᵢ(V) ∧ T(V, V') → Fᵢ₊₁(V')`. -/
  step_trans : ∀ (i : ℕ) (hi : i < N) (s s' : V → Bool),
    Frame.holds (F ⟨i, by omega⟩) s → sys.trans s s' → Frame.holds (F ⟨i + 1, by omega⟩) s'
  /-- Property safety `Fᵢ(V) → P(V)`. -/
  safe : ∀ (i : Fin (N + 1)) (s : V → Bool), Frame.holds (F i) s → P s

/-- Counterexample showing that reading Equation (2) (`main.tex:245`) with `F₀(V) → I(V)` alone
(omitting `I(V) → F₀(V)` from `main.tex:241`) fails both safety certification and Equation (1)
even when `F₀ ≡ F₁`: an unsatisfiable frame `[[]]` satisfies all four clauses vacuously on an
unsafe 2-bit system. -/
theorem literalEq2_not_sound :
    ∃ (sys : BoolTransitionSystem (Fin 2)) (P : (Fin 2 → Bool) → Prop)
      (F : Fin 2 → Frame (Fin 2)),
      (∃ s, sys.init s) ∧
      IsLiteralEq2FrameSeq sys P 1 F ∧
      (∀ s, Frame.holds (F 0) s ↔ Frame.holds (F 1) s) ∧
      ¬sys.IsSafe P ∧
      ¬IsInductiveInvariant sys P (Frame.holds (F 0)) := by
  let sys : BoolTransitionSystem (Fin 2) :=
    { initSet := {s | s 0 = false ∧ s 1 = true}
      transSet := ∅ }
  let P : (Fin 2 → Bool) → Prop := fun s ↦ s 1 = false
  let F : Fin 2 → Frame (Fin 2) := fun _ ↦ [[]]
  have hno : ∀ i s, ¬Frame.holds (F i) s := by
    intro i s h
    simp [F, Frame.holds, CNF.eval_cons, Clause.eval_nil] at h
  refine ⟨sys, P, F, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun j ↦ j.val == 1, rfl, rfl⟩
  · exact
      { frame0_imp_init := fun s hs ↦ False.elim (hno 0 s hs)
        step_mono := fun i hi s hs ↦ False.elim (hno ⟨i, by omega⟩ s hs)
        step_trans := fun i hi s _ hs _ ↦ False.elim (hno ⟨i, by omega⟩ s hs)
        safe := fun i s hs ↦ False.elim (hno i s hs) }
  · intro s
    exact ⟨fun h ↦ False.elim (hno 0 s h), fun h ↦ False.elim (hno 1 s h)⟩
  · intro hsafe
    have hr : sys.Reachable (fun j ↦ j.val == 1) := sys.reachable_of_init ⟨rfl, rfl⟩
    have hp := hsafe (fun j ↦ j.val == 1) hr
    exact Bool.noConfusion hp
  · intro hinv
    have h0 := hinv.init_imp (fun j ↦ j.val == 1) ⟨rfl, rfl⟩
    exact hno 0 (fun j ↦ j.val == 1) h0

/-- A clause `c` is inductive relative to predicate `F` for `sys` (`main.tex:263, 277-278`):
it holds on all initial states and is preserved across transitions from `F ∧ c`. -/
structure IsInductiveRelative {V : Type*} (sys : BoolTransitionSystem V)
    (F : (V → Bool) → Prop) (c : Clause V) : Prop where
  /-- `I(V) → c(V)`. -/
  init_imp : ∀ s, sys.init s → c.eval s = true
  /-- `F(V) ∧ c(V) ∧ T(V, V') → c(V')`. -/
  consecution : ∀ s s', F s → c.eval s = true → sys.trans s s' → c.eval s' = true

/-- Clause `c` is a literal-dropping generalization of CTI cube `s` (`main.tex:275-278`):
every literal of `c` belongs to the negated cube `¬s`. -/
def IsGeneralization {V : Type*} (s : Cube V) (c : Clause V) : Prop :=
  ∀ l ∈ c, l ∈ Cube.negate s

/-- Characterization of `IsGeneralization` in terms of membership in `s`: every literal in `c`
is the negation of a literal in `s`. -/
theorem isGeneralization_iff {V : Type*} (s : Cube V) (c : Clause V) :
    IsGeneralization s c ↔ ∀ l ∈ c, Std.Sat.Literal.negate l ∈ s := by
  constructor
  · intro h l hl
    have hmem : l ∈ s.map Std.Sat.Literal.negate := h l hl
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hmem
    simpa only [Cslib.Logic.PL.negate_negate] using hm
  · intro h l hl
    exact List.mem_map.mpr ⟨Std.Sat.Literal.negate l, h l hl, Cslib.Logic.PL.negate_negate l⟩

/-- Dropping literals strengthens a clause: if `c₁ ⊆ c₂`, every state satisfying `c₁` satisfies
`c₂`, so `c₁` blocks a weakly larger set of states (`main.tex:279, 297-298`). -/
theorem clause_eval_of_subset {V : Type*} {c₁ c₂ : Clause V} (hsub : ∀ l ∈ c₁, l ∈ c₂)
    {σ : V → Bool} (h₁ : c₁.eval σ = true) : c₂.eval σ = true := by
  rw [Clause.eval_eq_true_iff] at h₁ ⊢
  obtain ⟨l, hl, hsat⟩ := h₁
  exact ⟨l, hsub l hl, hsat⟩

/-- Any generalization `c` of a CTI cube `s` blocks every state satisfying `s`
(`main.tex:262-263, 276-278`). -/
theorem generalization_excludes_cti {V : Type*} {s : Cube V} {c : Clause V}
    (hgen : IsGeneralization s c) {σ : V → Bool} (hcti : Cube.eval σ s = true) :
    c.eval σ = false := by
  by_contra hc
  have hc' : c.eval σ = true := by
    cases h : c.eval σ
    · exact False.elim (hc h)
    · rfl
  have hneg : (Cube.negate s).eval σ = true := clause_eval_of_subset hgen hc'
  rw [clause_eval_negate_cube, hcti] at hneg
  exact Bool.noConfusion hneg

/-- Every generalization `c` of cube `s` blocks a superset of the states blocked by `¬s`. -/
theorem generalization_blocks_superset {V : Type*} {s : Cube V} {c : Clause V}
    (hgen : IsGeneralization s c) :
    {σ : V → Bool | (Cube.negate s).eval σ = false} ⊆ {σ : V → Bool | c.eval σ = false} := by
  intro σ hσ
  have hcube : Cube.eval σ s = true := by
    have h := clause_eval_negate_cube σ s
    rw [hσ] at h
    cases hc : Cube.eval σ s
    · rw [hc] at h; exact Bool.noConfusion h
    · rfl
  exact generalization_excludes_cti hgen hcube

/-- Add a blocking clause `c` to frames `F₁, …, F_k` (leaving `F₀` and `F_{k+1}, …, F_N` intact),
modeling IC3's **Block** frame refinement (`main.tex:259-264`). -/
def addClauseUpTo {V : Type*} {N : ℕ} (F : Fin (N + 1) → Frame V) (k : Fin (N + 1))
    (c : Clause V) : Fin (N + 1) → Frame V :=
  fun j ↦ if 0 < j.val ∧ j.val ≤ k.val then c :: F j else F j

/-- At indices `1 ≤ j ≤ k`, `addClauseUpTo F k c` prepends `c` to `F j`. -/
theorem addClauseUpTo_of_mem {V : Type*} {N : ℕ} (F : Fin (N + 1) → Frame V) (k j : Fin (N + 1))
    (c : Clause V) (hj : 0 < j.val ∧ j.val ≤ k.val) :
    addClauseUpTo F k c j = c :: F j := by
  simp [addClauseUpTo, hj]

/-- Outside indices `1 ≤ j ≤ k`, `addClauseUpTo F k c` leaves `F j` unchanged. -/
theorem addClauseUpTo_of_not_mem {V : Type*} {N : ℕ} (F : Fin (N + 1) → Frame V)
    (k j : Fin (N + 1)) (c : Clause V) (hj : ¬(0 < j.val ∧ j.val ≤ k.val)) :
    addClauseUpTo F k c j = F j := by
  simp only [addClauseUpTo, hj, ↓reduceIte]

/-- Soundness of IC3's **Block** step (`main.tex:259-264`): adding a clause `c` inductive
relative to `F_{k-1}` (`1 ≤ k ≤ N`) to frames `F₁, …, F_k` preserves all IC3 frame invariants. -/
theorem addClauseUpTo_preserves_ic3FrameSeq {V : Type*} {sys : BoolTransitionSystem V}
    {P : (V → Bool) → Prop} {N : ℕ} {F : Fin (N + 1) → Frame V}
    (hF : IsIC3FrameSeq sys P N F) {k : Fin (N + 1)} (hk : 0 < k.val) {c : Clause V}
    (hrel : IsInductiveRelative sys (Frame.holds (F ⟨k.val - 1, by omega⟩)) c) :
    IsIC3FrameSeq sys P N (addClauseUpTo F k c) := by
  refine
    { init_iff := fun s ↦ ?_
      step_mono := fun i hi s hs ↦ ?_
      step_trans := fun i hi s s' hs ht ↦ ?_
      safe := fun j s hs ↦ ?_ }
  · rw [addClauseUpTo_of_not_mem F k 0 c (by simp)]
    exact hF.init_iff s
  · by_cases hnext : 0 < i + 1 ∧ i + 1 ≤ k.val
    · rw [addClauseUpTo_of_mem F k ⟨i + 1, by omega⟩ c hnext, frame_holds_cons_iff]
      by_cases hcur : 0 < i ∧ i ≤ k.val
      · rw [addClauseUpTo_of_mem F k ⟨i, by omega⟩ c hcur, frame_holds_cons_iff] at hs
        exact ⟨hs.1, hF.step_mono i hi s hs.2⟩
      · have hi0 : i = 0 := by omega
        subst hi0
        rw [addClauseUpTo_of_not_mem F k ⟨0, by omega⟩ c hcur] at hs
        exact ⟨hrel.init_imp s ((hF.init_iff s).mp hs), hF.step_mono 0 hi s hs⟩
    · rw [addClauseUpTo_of_not_mem F k ⟨i + 1, by omega⟩ c hnext]
      by_cases hcur : 0 < i ∧ i ≤ k.val
      · rw [addClauseUpTo_of_mem F k ⟨i, by omega⟩ c hcur, frame_holds_cons_iff] at hs
        exact hF.step_mono i hi s hs.2
      · rw [addClauseUpTo_of_not_mem F k ⟨i, by omega⟩ c hcur] at hs
        exact hF.step_mono i hi s hs
  · by_cases hnext : 0 < i + 1 ∧ i + 1 ≤ k.val
    · rw [addClauseUpTo_of_mem F k ⟨i + 1, by omega⟩ c hnext, frame_holds_cons_iff]
      have hle : (⟨i, by omega⟩ : Fin (N + 1)) ≤ ⟨k.val - 1, by omega⟩ :=
        Fin.mk_le_mk.mpr (by omega)
      by_cases hcur : 0 < i ∧ i ≤ k.val
      · rw [addClauseUpTo_of_mem F k ⟨i, by omega⟩ c hcur, frame_holds_cons_iff] at hs
        have hFk : Frame.holds (F ⟨k.val - 1, by omega⟩) s := ic3FrameSeq_mono hF hle hs.2
        exact ⟨hrel.consecution s s' hFk hs.1 ht, hF.step_trans i hi s s' hs.2 ht⟩
      · have hi0 : i = 0 := by omega
        subst hi0
        rw [addClauseUpTo_of_not_mem F k ⟨0, by omega⟩ c hcur] at hs
        have hcs : c.eval s = true := hrel.init_imp s ((hF.init_iff s).mp hs)
        have hFk : Frame.holds (F ⟨k.val - 1, by omega⟩) s := ic3FrameSeq_mono hF hle hs
        exact ⟨hrel.consecution s s' hFk hcs ht, hF.step_trans 0 hi s s' hs ht⟩
    · rw [addClauseUpTo_of_not_mem F k ⟨i + 1, by omega⟩ c hnext]
      by_cases hcur : 0 < i ∧ i ≤ k.val
      · rw [addClauseUpTo_of_mem F k ⟨i, by omega⟩ c hcur, frame_holds_cons_iff] at hs
        exact hF.step_trans i hi s s' hs.2 ht
      · rw [addClauseUpTo_of_not_mem F k ⟨i, by omega⟩ c hcur] at hs
        exact hF.step_trans i hi s s' hs ht
  · by_cases hj : 0 < j.val ∧ j.val ≤ k.val
    · rw [addClauseUpTo_of_mem F k j c hj, frame_holds_cons_iff] at hs
      exact hF.safe j s hs.2
    · rw [addClauseUpTo_of_not_mem F k j c hj] at hs
      exact hF.safe j s hs

/-- Push a clause `c` from frame `F_k` into frame `F_{k+1}` (`main.tex:259, 479`), modeling
IC3's **Propagate** / `PushClause` operation. -/
def pushClauseAt {V : Type*} {N : ℕ} (F : Fin (N + 1) → Frame V) (k : ℕ)
    (c : Clause V) : Fin (N + 1) → Frame V :=
  fun j ↦ if j.val = k + 1 then c :: F j else F j

/-- At index `k + 1`, `pushClauseAt F k c` prepends `c` to `F (k + 1)`. -/
theorem pushClauseAt_eq {V : Type*} {N : ℕ} (F : Fin (N + 1) → Frame V) (k : ℕ)
    (j : Fin (N + 1)) (c : Clause V) (hj : j.val = k + 1) :
    pushClauseAt F k c j = c :: F j := by
  simp [pushClauseAt, hj]

/-- At indices `j ≠ k + 1`, `pushClauseAt F k c` leaves `F j` unchanged. -/
theorem pushClauseAt_ne {V : Type*} {N : ℕ} (F : Fin (N + 1) → Frame V) (k : ℕ)
    (j : Fin (N + 1)) (c : Clause V) (hj : j.val ≠ k + 1) :
    pushClauseAt F k c j = F j := by
  simp [pushClauseAt, hj]

/-- Soundness of IC3's **Propagate** / `PushClause` step (`main.tex:259, 479`): if `c` holds on
`F_k` and `F_k ∧ T → c'`, pushing `c` into `F_{k+1}` preserves all IC3 frame invariants. -/
theorem pushClauseAt_preserves_ic3FrameSeq {V : Type*} {sys : BoolTransitionSystem V}
    {P : (V → Bool) → Prop} {N : ℕ} {F : Fin (N + 1) → Frame V}
    (hF : IsIC3FrameSeq sys P N F) {k : ℕ} (hk : k < N) {c : Clause V}
    (hhold : ∀ s, Frame.holds (F ⟨k, by omega⟩) s → c.eval s = true)
    (hpush : ∀ s s', Frame.holds (F ⟨k, by omega⟩) s → sys.trans s s' → c.eval s' = true) :
    IsIC3FrameSeq sys P N (pushClauseAt F k c) := by
  refine
    { init_iff := fun s ↦ ?_
      step_mono := fun i hi s hs ↦ ?_
      step_trans := fun i hi s s' hs ht ↦ ?_
      safe := fun j s hs ↦ ?_ }
  · rw [pushClauseAt_ne F k 0 c (by simp)]
    exact hF.init_iff s
  · by_cases hnext : i + 1 = k + 1
    · have hik : i = k := by omega
      subst hik
      rw [pushClauseAt_ne F i ⟨i, by omega⟩ c (by simp)] at hs
      rw [pushClauseAt_eq F i ⟨i + 1, by omega⟩ c rfl, frame_holds_cons_iff]
      exact ⟨hhold s hs, hF.step_mono i hi s hs⟩
    · rw [pushClauseAt_ne F k ⟨i + 1, by omega⟩ c hnext]
      by_cases hcur : i = k + 1
      · rw [pushClauseAt_eq F k ⟨i, by omega⟩ c hcur, frame_holds_cons_iff] at hs
        exact hF.step_mono i hi s hs.2
      · rw [pushClauseAt_ne F k ⟨i, by omega⟩ c hcur] at hs
        exact hF.step_mono i hi s hs
  · by_cases hnext : i + 1 = k + 1
    · have hik : i = k := by omega
      subst hik
      rw [pushClauseAt_ne F i ⟨i, by omega⟩ c (by simp)] at hs
      rw [pushClauseAt_eq F i ⟨i + 1, by omega⟩ c rfl, frame_holds_cons_iff]
      exact ⟨hpush s s' hs ht, hF.step_trans i hi s s' hs ht⟩
    · rw [pushClauseAt_ne F k ⟨i + 1, by omega⟩ c hnext]
      by_cases hcur : i = k + 1
      · rw [pushClauseAt_eq F k ⟨i, by omega⟩ c hcur, frame_holds_cons_iff] at hs
        exact hF.step_trans i hi s s' hs.2 ht
      · rw [pushClauseAt_ne F k ⟨i, by omega⟩ c hcur] at hs
        exact hF.step_trans i hi s s' hs ht
  · by_cases hj : j.val = k + 1
    · rw [pushClauseAt_eq F k j c hj, frame_holds_cons_iff] at hs
      exact hF.safe j s hs.2
    · rw [pushClauseAt_ne F k j c hj] at hs
      exact hF.safe j s hs

/-- Finite-state frame stabilization (pigeonhole principle): over a finite state-variable set `V`,
any IC3 frame sequence of depth `N > 2 ^ |V|` must contain two semantically equivalent adjacent
frames `F_k ≡ F_{k+1}`, hence certifies an inductive invariant and safety (`main.tex:251-255`). -/
theorem ic3FrameSeq_exists_adjacent_equiv {V : Type*} [Fintype V]
    {sys : BoolTransitionSystem V} {P : (V → Bool) → Prop} {N : ℕ}
    {F : Fin (N + 1) → Frame V} (hF : IsIC3FrameSeq sys P N F)
    (hN : 2 ^ Fintype.card V < N) :
    ∃ (k : ℕ) (hk : k < N),
      (∀ s, Frame.holds (F ⟨k, by omega⟩) s ↔ Frame.holds (F ⟨k + 1, by omega⟩) s) ∧
      IsInductiveInvariant sys P (Frame.holds (F ⟨k, by omega⟩)) := by
  classical
  let satSet : Fin (N + 1) → Finset (V → Bool) :=
    fun i ↦ Finset.univ.filter fun s ↦ (F i).eval s = true
  have hsub : ∀ (i : ℕ) (hi : i < N),
      satSet ⟨i, by omega⟩ ⊆ satSet ⟨i + 1, by omega⟩ := by
    intro i hi s hs
    simp only [satSet, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact hF.step_mono i hi s hs
  by_contra hnone
  have hstrict : ∀ (i : ℕ) (hi : i < N),
      (satSet ⟨i, by omega⟩).card + 1 ≤ (satSet ⟨i + 1, by omega⟩).card := by
    intro i hi
    have hssub : satSet ⟨i, by omega⟩ ⊂ satSet ⟨i + 1, by omega⟩ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub i hi, ?_⟩
      intro heq
      have hiff : ∀ s, Frame.holds (F ⟨i, by omega⟩) s ↔
          Frame.holds (F ⟨i + 1, by omega⟩) s := by
        intro s
        have hmem := Finset.ext_iff.mp heq s
        simpa only [satSet, Finset.mem_filter, Finset.mem_univ, true_and, Frame.holds] using hmem
      have hinv := ic3FrameSeq_inductiveInvariant_of_equiv hF i hi fun s h ↦ (hiff s).mpr h
      exact hnone ⟨i, hi, hiff, hinv⟩
    exact Finset.card_lt_card hssub
  have hlb : ∀ (m : ℕ) (hm : m ≤ N), m ≤ (satSet ⟨m, by omega⟩).card := by
    intro m
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := hstrict m (by omega)
      omega
  have hN_le : N ≤ (satSet ⟨N, by omega⟩).card := hlb N (le_refl N)
  have hcard_le : (satSet ⟨N, by omega⟩).card ≤ 2 ^ Fintype.card V := by
    calc (satSet ⟨N, by omega⟩).card
        ≤ (Finset.univ : Finset (V → Bool)).card := Finset.card_le_univ _
      _ = Fintype.card (V → Bool) := Finset.card_univ
      _ = 2 ^ Fintype.card V := by simp [Fintype.card_bool]
  omega

end Papers.arxiv_2604_21688
