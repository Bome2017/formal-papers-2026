module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehwan Kim, "Closure Atlases and
   Local-to-Global Obstructions in Finite Closure Systems", arXiv:2606.24909 (v1),
   https://arxiv.org/abs/2606.24909. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24909.TruthSpaces
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Data.Set.Card

/-!
# Decision Decompositions and Four-Valued Summaries

Formalizes the decision-decomposition section (`sec:decision-decompositions`) of Jaehwan Kim,
*Closure Atlases and Local-to-Global Obstructions in Finite Closure Systems*
(`arXiv:2606.24909v1`), verified under standard Lean axioms.

## Main declarations

* `posRegion`, `negRegion`, `bothRegion`, `undecRegion`, `fourRegionDecomp`: the four-region
  decision decomposition `D_4(a) = (P_a, N_a, B_a, U_a)` for a pair `(a, aBar)`.
* `IsOppositeSeparatedAt`, `IsOppositeSeparatedOn`: local opposite-separation (`B_a = ∅`) and
  its extension to families of formal-opposite pairs.
* `fourRegionDecomp_union_eq_univ`, `truthRegion_eq_posRegion_union_bothRegion`,
  `truthRegion_opposite_eq_negRegion_union_bothRegion`, `oppositeSeparatedAt_reduction`:
  disjoint partition identities and reduction to the positive-negative-undecided trichotomy.
* `DecisionState`, `decisionState`, `decisionSignature`, `decisionNormSignature`, `decisionDist`,
  `decisionPseudoMetricSpace`: the four-valued state map, finite cardinality signatures,
  normalized signatures, and the Hamming-induced pseudometric on formal-opposite pairs.
* `example_nonempty_both_region`, `example_signature_not_complete`,
  `example_decisionDist_zero_distinct`: finite closure examples demonstrating a nonempty
  both-region, equal signatures with maximal Hamming distance, and vanishing distance on
  distinct pairs.

## Source correspondence

* Definition `def:four-region-decomposition`: `posRegion`, `negRegion`, `bothRegion`,
  `undecRegion`, `fourRegionDecomp`.
* Definition `def:opposite-separation`: `IsOppositeSeparatedAt`, `IsOppositeSeparatedOn`.
* Remark (Partition and opposite-separated reduction): `disjoint_*`,
  `fourRegionDecomp_union_eq_univ`, `truthRegion_eq_posRegion_union_bothRegion`,
  `truthRegion_opposite_eq_negRegion_union_bothRegion`, `oppositeSeparatedAt_reduction`.
* Definition `def:decision-summaries`: `DecisionState`, `decisionState`, `decisionSignature`,
  `decisionSignature_sum_eq`, `decisionNormSignature`, `decisionNormSignature_sum_eq_one`,
  `decisionDist`.
* Remark (Pseudometric status of `d_4`): `decisionPseudoMetricSpace`, `decisionDist_self`,
  `decisionDist_comm`, `decisionDist_triangle`, `decisionDist_eq_zero_iff_state`,
  `decisionDist_eq_zero_iff_decomp`.
* Example `ex:nonempty-both-region`: `PairSent`, `example_nonempty_both_region`.
* Example `ex:signature-not-complete`: `FourSent`, `twoIndexAssign`,
  `example_signature_not_complete`, `example_decisionDist_zero_distinct`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_24909

section Core

variable {α I : Type*} {cl : ClosureOperator (Set α)}

/-- The positive decision region `P_a = V_X(a) \ V_X(aBar)` consisting of indices whose closed
theory contains `a` but not `aBar`. -/
def posRegion (τ : I → cl.Closeds) (a aBar : α) : Set I :=
  truthRegion τ a \ truthRegion τ aBar

/-- Definitional equality for `posRegion`. -/
theorem posRegion_def (τ : I → cl.Closeds) (a aBar : α) :
    posRegion τ a aBar = truthRegion τ a \ truthRegion τ aBar := by
  rfl

@[simp]
theorem mem_posRegion_iff {τ : I → cl.Closeds} {a aBar : α} {i : I} :
    i ∈ posRegion τ a aBar ↔ a ∈ (τ i : Set α) ∧ aBar ∉ (τ i : Set α) := by
  simp [posRegion]

/-- The negative decision region `N_a = V_X(aBar) \ V_X(a)` consisting of indices whose closed
theory contains `aBar` but not `a`. -/
def negRegion (τ : I → cl.Closeds) (a aBar : α) : Set I :=
  truthRegion τ aBar \ truthRegion τ a

/-- Definitional equality for `negRegion`. -/
theorem negRegion_def (τ : I → cl.Closeds) (a aBar : α) :
    negRegion τ a aBar = truthRegion τ aBar \ truthRegion τ a := by
  rfl

@[simp]
theorem mem_negRegion_iff {τ : I → cl.Closeds} {a aBar : α} {i : I} :
    i ∈ negRegion τ a aBar ↔ aBar ∈ (τ i : Set α) ∧ a ∉ (τ i : Set α) := by
  simp [negRegion]

/-- The both-region `B_a = V_X(a) ∩ V_X(aBar)` consisting of indices whose closed theory contains
both `a` and `aBar`. -/
def bothRegion (τ : I → cl.Closeds) (a aBar : α) : Set I :=
  truthRegion τ a ∩ truthRegion τ aBar

/-- Definitional equality for `bothRegion`. -/
theorem bothRegion_def (τ : I → cl.Closeds) (a aBar : α) :
    bothRegion τ a aBar = truthRegion τ a ∩ truthRegion τ aBar := by
  rfl

@[simp]
theorem mem_bothRegion_iff {τ : I → cl.Closeds} {a aBar : α} {i : I} :
    i ∈ bothRegion τ a aBar ↔ a ∈ (τ i : Set α) ∧ aBar ∈ (τ i : Set α) := by
  simp [bothRegion]

/-- The undecided region `U_a = I \ (V_X(a) ∪ V_X(aBar))` consisting of indices whose closed
theory contains neither `a` nor `aBar`. -/
def undecRegion (τ : I → cl.Closeds) (a aBar : α) : Set I :=
  Set.univ \ (truthRegion τ a ∪ truthRegion τ aBar)

/-- Definitional equality for `undecRegion`. -/
theorem undecRegion_def (τ : I → cl.Closeds) (a aBar : α) :
    undecRegion τ a aBar = Set.univ \ (truthRegion τ a ∪ truthRegion τ aBar) := by
  rfl

/-- Complement form of `undecRegion`. -/
theorem undecRegion_eq_compl (τ : I → cl.Closeds) (a aBar : α) :
    undecRegion τ a aBar = (truthRegion τ a ∪ truthRegion τ aBar)ᶜ := by
  ext i
  simp [undecRegion]

@[simp]
theorem mem_undecRegion_iff {τ : I → cl.Closeds} {a aBar : α} {i : I} :
    i ∈ undecRegion τ a aBar ↔ a ∉ (τ i : Set α) ∧ aBar ∉ (τ i : Set α) := by
  simp [undecRegion]

/-- The four-region decision decomposition `D_4(a) = (P_a, N_a, B_a, U_a)`. -/
def fourRegionDecomp (τ : I → cl.Closeds) (a aBar : α) :
    Set I × Set I × Set I × Set I :=
  (posRegion τ a aBar, negRegion τ a aBar, bothRegion τ a aBar, undecRegion τ a aBar)

/-- Definitional equality for `fourRegionDecomp`. -/
theorem fourRegionDecomp_def (τ : I → cl.Closeds) (a aBar : α) :
    fourRegionDecomp τ a aBar =
      (posRegion τ a aBar, negRegion τ a aBar, bothRegion τ a aBar, undecRegion τ a aBar) := by
  rfl

/-- An indexed truth space `τ` is opposite-separated at `(a, aBar)` if `B_a = ∅`. -/
def IsOppositeSeparatedAt (τ : I → cl.Closeds) (a aBar : α) : Prop :=
  bothRegion τ a aBar = ∅

/-- Definitional characterization of `IsOppositeSeparatedAt`. -/
theorem isOppositeSeparatedAt_def (τ : I → cl.Closeds) (a aBar : α) :
    IsOppositeSeparatedAt τ a aBar ↔ bothRegion τ a aBar = ∅ :=
  Iff.rfl

@[simp]
theorem isOppositeSeparatedAt_iff {τ : I → cl.Closeds} {a aBar : α} :
    IsOppositeSeparatedAt τ a aBar ↔ bothRegion τ a aBar = ∅ :=
  Iff.rfl

/-- Equivalent elementwise characterization of opposite-separation: no indexed closed theory
contains both `a` and `aBar`. -/
theorem isOppositeSeparatedAt_iff_forall (τ : I → cl.Closeds) (a aBar : α) :
    IsOppositeSeparatedAt τ a aBar ↔
      ∀ i : I, ¬ (a ∈ (τ i : Set α) ∧ aBar ∈ (τ i : Set α)) := by
  simp [Set.eq_empty_iff_forall_notMem]

/-- An indexed truth space `τ` is opposite-separated on a family `pairs` of formal-opposite pairs
if it is opposite-separated at every pair in `pairs`. -/
def IsOppositeSeparatedOn (τ : I → cl.Closeds) (pairs : Set (α × α)) : Prop :=
  ∀ p ∈ pairs, IsOppositeSeparatedAt τ p.1 p.2

/-- Definitional characterization of `IsOppositeSeparatedOn`. -/
theorem isOppositeSeparatedOn_def (τ : I → cl.Closeds) (pairs : Set (α × α)) :
    IsOppositeSeparatedOn τ pairs ↔ ∀ p ∈ pairs, IsOppositeSeparatedAt τ p.1 p.2 :=
  Iff.rfl

@[simp]
theorem isOppositeSeparatedOn_iff {τ : I → cl.Closeds} {pairs : Set (α × α)} :
    IsOppositeSeparatedOn τ pairs ↔ ∀ p ∈ pairs, bothRegion τ p.1 p.2 = ∅ :=
  Iff.rfl

/-- `P_a` and `N_a` are disjoint. -/
theorem disjoint_posRegion_negRegion (τ : I → cl.Closeds) (a aBar : α) :
    Disjoint (posRegion τ a aBar) (negRegion τ a aBar) := by
  rw [Set.disjoint_left]
  intro i hiP hiN
  simp only [mem_posRegion_iff, mem_negRegion_iff] at hiP hiN
  exact hiN.2 hiP.1

/-- `P_a` and `B_a` are disjoint. -/
theorem disjoint_posRegion_bothRegion (τ : I → cl.Closeds) (a aBar : α) :
    Disjoint (posRegion τ a aBar) (bothRegion τ a aBar) := by
  rw [Set.disjoint_left]
  intro i hiP hiB
  simp only [mem_posRegion_iff, mem_bothRegion_iff] at hiP hiB
  exact hiP.2 hiB.2

/-- `P_a` and `U_a` are disjoint. -/
theorem disjoint_posRegion_undecRegion (τ : I → cl.Closeds) (a aBar : α) :
    Disjoint (posRegion τ a aBar) (undecRegion τ a aBar) := by
  rw [Set.disjoint_left]
  intro i hiP hiU
  simp only [mem_posRegion_iff, mem_undecRegion_iff] at hiP hiU
  exact hiU.1 hiP.1

/-- `N_a` and `B_a` are disjoint. -/
theorem disjoint_negRegion_bothRegion (τ : I → cl.Closeds) (a aBar : α) :
    Disjoint (negRegion τ a aBar) (bothRegion τ a aBar) := by
  rw [Set.disjoint_left]
  intro i hiN hiB
  simp only [mem_negRegion_iff, mem_bothRegion_iff] at hiN hiB
  exact hiN.2 hiB.1

/-- `N_a` and `U_a` are disjoint. -/
theorem disjoint_negRegion_undecRegion (τ : I → cl.Closeds) (a aBar : α) :
    Disjoint (negRegion τ a aBar) (undecRegion τ a aBar) := by
  rw [Set.disjoint_left]
  intro i hiN hiU
  simp only [mem_negRegion_iff, mem_undecRegion_iff] at hiN hiU
  exact hiU.2 hiN.1

/-- `B_a` and `U_a` are disjoint. -/
theorem disjoint_bothRegion_undecRegion (τ : I → cl.Closeds) (a aBar : α) :
    Disjoint (bothRegion τ a aBar) (undecRegion τ a aBar) := by
  rw [Set.disjoint_left]
  intro i hiB hiU
  simp only [mem_bothRegion_iff, mem_undecRegion_iff] at hiB hiU
  exact hiU.1 hiB.1

/-- The four regions cover the index type: `P_a ∪ N_a ∪ B_a ∪ U_a = univ`. -/
theorem fourRegionDecomp_union_eq_univ (τ : I → cl.Closeds) (a aBar : α) :
    posRegion τ a aBar ∪ negRegion τ a aBar ∪
      bothRegion τ a aBar ∪ undecRegion τ a aBar = Set.univ := by
  ext i
  simp only [Set.mem_union, mem_posRegion_iff, mem_negRegion_iff, mem_bothRegion_iff,
    mem_undecRegion_iff, Set.mem_univ, iff_true]
  tauto

/-- Positive truth-region partition: `V_X(a) = P_a ∪ B_a`. -/
theorem truthRegion_eq_posRegion_union_bothRegion (τ : I → cl.Closeds) (a aBar : α) :
    truthRegion τ a = posRegion τ a aBar ∪ bothRegion τ a aBar := by
  ext i
  simp only [mem_truthRegion_iff, Set.mem_union, mem_posRegion_iff, mem_bothRegion_iff]
  tauto

/-- Formal-opposite truth-region partition: `V_X(aBar) = N_a ∪ B_a`. -/
theorem truthRegion_opposite_eq_negRegion_union_bothRegion (τ : I → cl.Closeds) (a aBar : α) :
    truthRegion τ aBar = negRegion τ a aBar ∪ bothRegion τ a aBar := by
  ext i
  simp only [mem_truthRegion_iff, Set.mem_union, mem_negRegion_iff, mem_bothRegion_iff]
  tauto

/-- Under opposite-separation at `(a, aBar)`, `P_a = V_X(a)`. -/
theorem posRegion_eq_truthRegion_of_isOppositeSeparatedAt {τ : I → cl.Closeds} {a aBar : α}
    (h : IsOppositeSeparatedAt τ a aBar) :
    posRegion τ a aBar = truthRegion τ a := by
  rw [truthRegion_eq_posRegion_union_bothRegion (τ := τ) (a := a) (aBar := aBar),
    (isOppositeSeparatedAt_def τ a aBar).mp h, Set.union_empty]

/-- Under opposite-separation at `(a, aBar)`, `N_a = V_X(aBar)`. -/
theorem negRegion_eq_truthRegion_of_isOppositeSeparatedAt {τ : I → cl.Closeds} {a aBar : α}
    (h : IsOppositeSeparatedAt τ a aBar) :
    negRegion τ a aBar = truthRegion τ aBar := by
  rw [truthRegion_opposite_eq_negRegion_union_bothRegion (τ := τ) (a := a) (aBar := aBar),
    (isOppositeSeparatedAt_def τ a aBar).mp h, Set.union_empty]

/-- Opposite-separation at `(a, aBar)` is equivalent to disjointness of `V_X(a)` and
`V_X(aBar)`. -/
theorem disjoint_truthRegion_iff_isOppositeSeparatedAt (τ : I → cl.Closeds) (a aBar : α) :
    Disjoint (truthRegion τ a) (truthRegion τ aBar) ↔ IsOppositeSeparatedAt τ a aBar := by
  rw [Set.disjoint_iff_inter_eq_empty, ← bothRegion_def, isOppositeSeparatedAt_def]

/-- Under opposite-separation at `(a, aBar)`, the decomposition reduces to the
positive-negative-undecided trichotomy `P_a ∪ N_a ∪ U_a = univ`. -/
theorem trichotomy_of_isOppositeSeparatedAt {τ : I → cl.Closeds} {a aBar : α}
    (h : IsOppositeSeparatedAt τ a aBar) :
    posRegion τ a aBar ∪ negRegion τ a aBar ∪ undecRegion τ a aBar = Set.univ := by
  have hunion := fourRegionDecomp_union_eq_univ τ a aBar
  rwa [(isOppositeSeparatedAt_def τ a aBar).mp h, Set.union_empty] at hunion

/-- Bundled opposite-separated reduction: when `B_a = ∅`, the regions `(P_a, N_a, U_a)` form
a disjoint trichotomy of `I`, with `P_a = V_X(a)`, `N_a = V_X(aBar)`, and `V_X(a)` disjoint
from `V_X(aBar)`. -/
theorem oppositeSeparatedAt_reduction {τ : I → cl.Closeds} {a aBar : α}
    (h : IsOppositeSeparatedAt τ a aBar) :
    posRegion τ a aBar ∪ negRegion τ a aBar ∪ undecRegion τ a aBar = Set.univ ∧
    posRegion τ a aBar = truthRegion τ a ∧
    negRegion τ a aBar = truthRegion τ aBar ∧
    Disjoint (truthRegion τ a) (truthRegion τ aBar) :=
  ⟨trichotomy_of_isOppositeSeparatedAt h,
    posRegion_eq_truthRegion_of_isOppositeSeparatedAt h,
    negRegion_eq_truthRegion_of_isOppositeSeparatedAt h,
    (disjoint_truthRegion_iff_isOppositeSeparatedAt τ a aBar).mpr h⟩

/-- The four decision states `{+, -, ±, 0}` classifying membership in `(a, aBar)`. -/
inductive DecisionState : Type
  | pos
  | neg
  | both
  | undec
  deriving DecidableEq, Repr

instance : Fintype DecisionState where
  elems := {.pos, .neg, .both, .undec}
  complete x := by cases x <;> simp

/-- The four-valued decision state type has cardinality `4`. -/
theorem card_decisionState : Fintype.card DecisionState = 4 := by
  decide

/-- The four-valued decision state function `δ_a^(4) : I → {+, -, ±, 0}` mapping each index
to the region (`P_a`, `N_a`, `B_a`, or `U_a`) containing it. -/
noncomputable def decisionState (τ : I → cl.Closeds) (a aBar : α) (i : I) : DecisionState := by
  classical
  exact if a ∈ (τ i : Set α) then
    if aBar ∈ (τ i : Set α) then .both else .pos
  else
    if aBar ∈ (τ i : Set α) then .neg else .undec

@[simp]
theorem decisionState_eq_pos_iff {τ : I → cl.Closeds} {a aBar : α} {i : I} :
    decisionState τ a aBar i = .pos ↔ a ∈ (τ i : Set α) ∧ aBar ∉ (τ i : Set α) := by
  classical
  dsimp [decisionState]
  split_ifs <;> simp_all

@[simp]
theorem decisionState_eq_neg_iff {τ : I → cl.Closeds} {a aBar : α} {i : I} :
    decisionState τ a aBar i = .neg ↔ aBar ∈ (τ i : Set α) ∧ a ∉ (τ i : Set α) := by
  classical
  dsimp [decisionState]
  split_ifs <;> simp_all

@[simp]
theorem decisionState_eq_both_iff {τ : I → cl.Closeds} {a aBar : α} {i : I} :
    decisionState τ a aBar i = .both ↔ a ∈ (τ i : Set α) ∧ aBar ∈ (τ i : Set α) := by
  classical
  dsimp [decisionState]
  split_ifs <;> simp_all

@[simp]
theorem decisionState_eq_undec_iff {τ : I → cl.Closeds} {a aBar : α} {i : I} :
    decisionState τ a aBar i = .undec ↔ a ∉ (τ i : Set α) ∧ aBar ∉ (τ i : Set α) := by
  classical
  dsimp [decisionState]
  split_ifs <;> simp_all

/-- Region membership form of `decisionState_eq_pos_iff`. -/
theorem decisionState_eq_pos_iff_mem (τ : I → cl.Closeds) (a aBar : α) (i : I) :
    decisionState τ a aBar i = .pos ↔ i ∈ posRegion τ a aBar := by
  simp

/-- Region membership form of `decisionState_eq_neg_iff`. -/
theorem decisionState_eq_neg_iff_mem (τ : I → cl.Closeds) (a aBar : α) (i : I) :
    decisionState τ a aBar i = .neg ↔ i ∈ negRegion τ a aBar := by
  simp

/-- Region membership form of `decisionState_eq_both_iff`. -/
theorem decisionState_eq_both_iff_mem (τ : I → cl.Closeds) (a aBar : α) (i : I) :
    decisionState τ a aBar i = .both ↔ i ∈ bothRegion τ a aBar := by
  simp

/-- Region membership form of `decisionState_eq_undec_iff`. -/
theorem decisionState_eq_undec_iff_mem (τ : I → cl.Closeds) (a aBar : α) (i : I) :
    decisionState τ a aBar i = .undec ↔ i ∈ undecRegion τ a aBar := by
  simp

/-- Two pairs have equal four-valued decision state functions if and only if they have the same
four-region decision decomposition. -/
theorem decisionState_eq_iff_fourRegionDecomp (τ : I → cl.Closeds) (a aBar b bBar : α) :
    decisionState τ a aBar = decisionState τ b bBar ↔
      fourRegionDecomp τ a aBar = fourRegionDecomp τ b bBar := by
  constructor
  · intro h
    have hP : posRegion τ a aBar = posRegion τ b bBar := by
      ext i
      rw [← decisionState_eq_pos_iff_mem, h, decisionState_eq_pos_iff_mem]
    have hN : negRegion τ a aBar = negRegion τ b bBar := by
      ext i
      rw [← decisionState_eq_neg_iff_mem, h, decisionState_eq_neg_iff_mem]
    have hB : bothRegion τ a aBar = bothRegion τ b bBar := by
      ext i
      rw [← decisionState_eq_both_iff_mem, h, decisionState_eq_both_iff_mem]
    have hU : undecRegion τ a aBar = undecRegion τ b bBar := by
      ext i
      rw [← decisionState_eq_undec_iff_mem, h, decisionState_eq_undec_iff_mem]
    simp only [fourRegionDecomp, hP, hN, hB, hU]
  · intro h
    simp only [fourRegionDecomp, Prod.mk.injEq] at h
    rcases h with ⟨hP, hN, hB, hU⟩
    funext i
    cases hs : decisionState τ a aBar i with
    | pos =>
      have hi : i ∈ posRegion τ b bBar := hP ▸ (decisionState_eq_pos_iff_mem τ a aBar i).mp hs
      exact ((decisionState_eq_pos_iff_mem τ b bBar i).mpr hi).symm
    | neg =>
      have hi : i ∈ negRegion τ b bBar := hN ▸ (decisionState_eq_neg_iff_mem τ a aBar i).mp hs
      exact ((decisionState_eq_neg_iff_mem τ b bBar i).mpr hi).symm
    | both =>
      have hi : i ∈ bothRegion τ b bBar := hB ▸ (decisionState_eq_both_iff_mem τ a aBar i).mp hs
      exact ((decisionState_eq_both_iff_mem τ b bBar i).mpr hi).symm
    | undec =>
      have hi : i ∈ undecRegion τ b bBar := hU ▸ (decisionState_eq_undec_iff_mem τ a aBar i).mp hs
      exact ((decisionState_eq_undec_iff_mem τ b bBar i).mpr hi).symm

/-- The four-region decision signature `σ_4(a) = (|P_a|, |N_a|, |B_a|, |U_a|)`. -/
noncomputable def decisionSignature (τ : I → cl.Closeds) (a aBar : α) :
    ℕ × ℕ × ℕ × ℕ :=
  ((posRegion τ a aBar).ncard, (negRegion τ a aBar).ncard,
    (bothRegion τ a aBar).ncard, (undecRegion τ a aBar).ncard)

/-- Definitional equality for `decisionSignature`. -/
theorem decisionSignature_def (τ : I → cl.Closeds) (a aBar : α) :
    decisionSignature τ a aBar =
      ((posRegion τ a aBar).ncard, (negRegion τ a aBar).ncard,
        (bothRegion τ a aBar).ncard, (undecRegion τ a aBar).ncard) := by
  rfl

/-- The cardinalities of the four regions sum to `|I|`. -/
theorem decisionSignature_sum_eq [Finite I] (τ : I → cl.Closeds) (a aBar : α) :
    (posRegion τ a aBar).ncard + (negRegion τ a aBar).ncard +
      (bothRegion τ a aBar).ncard + (undecRegion τ a aBar).ncard = Nat.card I := by
  have hPN : Disjoint (posRegion τ a aBar) (negRegion τ a aBar) :=
    disjoint_posRegion_negRegion τ a aBar
  have hPNB : Disjoint (posRegion τ a aBar ∪ negRegion τ a aBar) (bothRegion τ a aBar) :=
    Disjoint.union_left (disjoint_posRegion_bothRegion τ a aBar)
      (disjoint_negRegion_bothRegion τ a aBar)
  have hPNBU :
      Disjoint (posRegion τ a aBar ∪ negRegion τ a aBar ∪ bothRegion τ a aBar)
        (undecRegion τ a aBar) :=
    Disjoint.union_left
      (Disjoint.union_left (disjoint_posRegion_undecRegion τ a aBar)
        (disjoint_negRegion_undecRegion τ a aBar))
      (disjoint_bothRegion_undecRegion τ a aBar)
  calc
    (posRegion τ a aBar).ncard + (negRegion τ a aBar).ncard +
        (bothRegion τ a aBar).ncard + (undecRegion τ a aBar).ncard
      = (posRegion τ a aBar ∪ negRegion τ a aBar).ncard +
          (bothRegion τ a aBar).ncard + (undecRegion τ a aBar).ncard := by
          rw [Set.ncard_union_eq hPN]
    _ = (posRegion τ a aBar ∪ negRegion τ a aBar ∪ bothRegion τ a aBar).ncard +
          (undecRegion τ a aBar).ncard := by
          rw [Set.ncard_union_eq hPNB]
    _ = (posRegion τ a aBar ∪ negRegion τ a aBar ∪
          bothRegion τ a aBar ∪ undecRegion τ a aBar).ncard := by
          rw [Set.ncard_union_eq hPNBU]
    _ = (Set.univ : Set I).ncard := by rw [fourRegionDecomp_union_eq_univ]
    _ = Nat.card I := Set.ncard_univ I

/-- The normalized four-region decision signature
`(|P_a|/|I|, |N_a|/|I|, |B_a|/|I|, |U_a|/|I|)`. -/
noncomputable def decisionNormSignature (τ : I → cl.Closeds) (a aBar : α) :
    ℚ × ℚ × ℚ × ℚ :=
  ((posRegion τ a aBar).ncard / (Nat.card I : ℚ),
    (negRegion τ a aBar).ncard / (Nat.card I : ℚ),
    (bothRegion τ a aBar).ncard / (Nat.card I : ℚ),
    (undecRegion τ a aBar).ncard / (Nat.card I : ℚ))

/-- Definitional equality for `decisionNormSignature`. -/
theorem decisionNormSignature_def (τ : I → cl.Closeds) (a aBar : α) :
    decisionNormSignature τ a aBar =
      ((posRegion τ a aBar).ncard / (Nat.card I : ℚ),
        (negRegion τ a aBar).ncard / (Nat.card I : ℚ),
        (bothRegion τ a aBar).ncard / (Nat.card I : ℚ),
        (undecRegion τ a aBar).ncard / (Nat.card I : ℚ)) := by
  rfl

/-- When `I` is nonempty and finite, the four normalized signature entries sum to `1`. -/
theorem decisionNormSignature_sum_eq_one [Finite I] [Nonempty I]
    (τ : I → cl.Closeds) (a aBar : α) :
    let σ := decisionNormSignature τ a aBar
    σ.1 + σ.2.1 + σ.2.2.1 + σ.2.2.2 = 1 := by
  have hcard : (Nat.card I : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨‹_›, ‹_›⟩)
  have hsum :
      ((posRegion τ a aBar).ncard : ℚ) + (negRegion τ a aBar).ncard +
        (bothRegion τ a aBar).ncard + (undecRegion τ a aBar).ncard = Nat.card I := by
    exact_mod_cast decisionSignature_sum_eq τ a aBar
  dsimp [decisionNormSignature]
  rw [← add_div, ← add_div, ← add_div, hsum, div_self hcard]

/-- The decision distance `d_4((a, aBar), (b, bBar))` defined as the Hamming distance between
the four-valued decision state functions `δ_a^(4)` and `δ_b^(4)`. -/
noncomputable def decisionDist [Fintype I] (τ : I → cl.Closeds) (p q : α × α) : ℕ :=
  hammingDist (decisionState τ p.1 p.2) (decisionState τ q.1 q.2)

/-- Definitional equality for `decisionDist`. -/
theorem decisionDist_def [Fintype I] (τ : I → cl.Closeds) (p q : α × α) :
    decisionDist τ p q = hammingDist (decisionState τ p.1 p.2) (decisionState τ q.1 q.2) := by
  rfl

/-- Explicit cardinality characterization `d_4(p, q) = |{i ∈ I : δ_p^(4)(i) ≠ δ_q^(4)(i)}|`. -/
theorem decisionDist_eq_card_filter [Fintype I] (τ : I → cl.Closeds) (p q : α × α) :
    decisionDist τ p q =
      (Finset.univ.filter fun i : I ↦
        decisionState τ p.1 p.2 i ≠ decisionState τ q.1 q.2 i).card := by
  rfl

/-- The pseudometric space on formal-opposite pairs `α × α` induced by pulling back the Hamming
metric on `I → DecisionState` along `(a, aBar) ↦ δ_(a, aBar)^(4)`. Kept as a `def` rather than a
global `instance`. -/
@[instance_reducible]
noncomputable def decisionPseudoMetricSpace [Fintype I] (τ : I → cl.Closeds) :
    PseudoMetricSpace (α × α) :=
  PseudoMetricSpace.induced
    (fun p : α × α ↦ Hamming.toHamming (decisionState τ p.1 p.2)) inferInstance

/-- The real-valued distance of `decisionPseudoMetricSpace τ` equals
`(decisionDist τ p q : ℝ)`. -/
theorem decisionPseudoMetricSpace_dist [Fintype I] (τ : I → cl.Closeds) (p q : α × α) :
    @dist (α × α) (decisionPseudoMetricSpace τ).toDist p q = (decisionDist τ p q : ℝ) := by
  rfl

@[simp]
theorem decisionDist_self [Fintype I] (τ : I → cl.Closeds) (p : α × α) :
    decisionDist τ p p = 0 :=
  hammingDist_self _

theorem decisionDist_comm [Fintype I] (τ : I → cl.Closeds) (p q : α × α) :
    decisionDist τ p q = decisionDist τ q p :=
  hammingDist_comm _ _

theorem decisionDist_triangle [Fintype I] (τ : I → cl.Closeds) (p q r : α × α) :
    decisionDist τ p r ≤ decisionDist τ p q + decisionDist τ q r :=
  hammingDist_triangle _ _ _

/-- `d_4(p, q) = 0` if and only if the decision state functions agree. -/
theorem decisionDist_eq_zero_iff_state [Fintype I] (τ : I → cl.Closeds) (p q : α × α) :
    decisionDist τ p q = 0 ↔ decisionState τ p.1 p.2 = decisionState τ q.1 q.2 :=
  hammingDist_eq_zero

/-- `d_4(p, q) = 0` if and only if the four-region decision decompositions agree. -/
theorem decisionDist_eq_zero_iff_decomp [Fintype I] (τ : I → cl.Closeds) (p q : α × α) :
    decisionDist τ p q = 0 ↔ fourRegionDecomp τ p.1 p.2 = fourRegionDecomp τ q.1 q.2 :=
  (decisionDist_eq_zero_iff_state τ p q).trans
    (decisionState_eq_iff_fourRegionDecomp τ p.1 p.2 q.1 q.2)

end Core

section Examples

/-- Two-element alphabet `{a, aBar}` for `ex:nonempty-both-region`. -/
inductive PairSent : Type
  | a
  | aBar
  deriving DecidableEq, Repr

instance : Fintype PairSent where
  elems := {.a, .aBar}
  complete x := by cases x <;> simp

/-- Closed theory `∅` of the identity closure on `PairSent`. -/
def pairClosedEmpty : (ClosureOperator.id (Set PairSent)).Closeds :=
  ⟨∅, trivial⟩

@[simp]
theorem coe_pairClosedEmpty : (pairClosedEmpty : Set PairSent) = ∅ := by rfl

/-- Closed theory `{a}` of the identity closure on `PairSent`. -/
def pairClosedA : (ClosureOperator.id (Set PairSent)).Closeds :=
  ⟨{.a}, trivial⟩

@[simp]
theorem coe_pairClosedA : (pairClosedA : Set PairSent) = {.a} := by rfl

/-- Closed theory `{aBar}` of the identity closure on `PairSent`. -/
def pairClosedABar : (ClosureOperator.id (Set PairSent)).Closeds :=
  ⟨{.aBar}, trivial⟩

@[simp]
theorem coe_pairClosedABar : (pairClosedABar : Set PairSent) = {.aBar} := by rfl

/-- Closed theory `{a, aBar}` of the identity closure on `PairSent`. -/
def pairClosedBoth : (ClosureOperator.id (Set PairSent)).Closeds :=
  ⟨{.a, .aBar}, trivial⟩

@[simp]
theorem coe_pairClosedBoth : (pairClosedBoth : Set PairSent) = {.a, .aBar} := by rfl

private lemma pairClosedEmpty_ne_pairClosedA : pairClosedEmpty ≠ pairClosedA := by
  intro h
  have := congrArg (fun T : (ClosureOperator.id (Set PairSent)).Closeds ↦
    PairSent.a ∈ (T : Set PairSent)) h
  simp at this

private lemma pairClosedEmpty_ne_pairClosedABar : pairClosedEmpty ≠ pairClosedABar := by
  intro h
  have := congrArg (fun T : (ClosureOperator.id (Set PairSent)).Closeds ↦
    PairSent.aBar ∈ (T : Set PairSent)) h
  simp at this

private lemma pairClosedEmpty_ne_pairClosedBoth : pairClosedEmpty ≠ pairClosedBoth := by
  intro h
  have := congrArg (fun T : (ClosureOperator.id (Set PairSent)).Closeds ↦
    PairSent.a ∈ (T : Set PairSent)) h
  simp at this

private lemma pairClosedA_ne_pairClosedABar : pairClosedA ≠ pairClosedABar := by
  intro h
  have := congrArg (fun T : (ClosureOperator.id (Set PairSent)).Closeds ↦
    PairSent.a ∈ (T : Set PairSent)) h
  simp at this

private lemma pairClosedA_ne_pairClosedBoth : pairClosedA ≠ pairClosedBoth := by
  intro h
  have := congrArg (fun T : (ClosureOperator.id (Set PairSent)).Closeds ↦
    PairSent.aBar ∈ (T : Set PairSent)) h
  simp at this

private lemma pairClosedABar_ne_pairClosedBoth : pairClosedABar ≠ pairClosedBoth := by
  intro h
  have := congrArg (fun T : (ClosureOperator.id (Set PairSent)).Closeds ↦
    PairSent.a ∈ (T : Set PairSent)) h
  simp at this

/-- Nonempty both-region example (`ex:nonempty-both-region`): in the full indexed truth space of
the identity closure on `{a, aBar}`, every subset is closed, `B_a = {{a, aBar}}` is nonempty, and
the space is not opposite-separated at `(a, aBar)`. -/
theorem example_nonempty_both_region :
    let τ : (ClosureOperator.id (Set PairSent)).Closeds →
        (ClosureOperator.id (Set PairSent)).Closeds := id
    (∀ T : (ClosureOperator.id (Set PairSent)).Closeds,
      T = pairClosedEmpty ∨ T = pairClosedA ∨ T = pairClosedABar ∨ T = pairClosedBoth) ∧
    truthRegion τ .a = {pairClosedA, pairClosedBoth} ∧
    truthRegion τ .aBar = {pairClosedABar, pairClosedBoth} ∧
    posRegion τ .a .aBar = {pairClosedA} ∧
    negRegion τ .a .aBar = {pairClosedABar} ∧
    bothRegion τ .a .aBar = {pairClosedBoth} ∧
    undecRegion τ .a .aBar = {pairClosedEmpty} ∧
    (bothRegion τ .a .aBar).Nonempty ∧
    ¬ IsOppositeSeparatedAt τ .a .aBar := by
  dsimp only
  let τ : (ClosureOperator.id (Set PairSent)).Closeds →
      (ClosureOperator.id (Set PairSent)).Closeds := id
  have hclass : ∀ T : (ClosureOperator.id (Set PairSent)).Closeds,
      T = pairClosedEmpty ∨ T = pairClosedA ∨ T = pairClosedABar ∨ T = pairClosedBoth := by
    intro T
    by_cases ha : PairSent.a ∈ (T : Set PairSent) <;>
      by_cases hab : PairSent.aBar ∈ (T : Set PairSent)
    · right; right; right; ext x; cases x <;> simpa using ‹_›
    · right; left; ext x; cases x <;> simpa using ‹_›
    · right; right; left; ext x; cases x <;> simpa using ‹_›
    · left; ext x; cases x <;> simpa using ‹_›
  have hVa : truthRegion τ .a = {pairClosedA, pairClosedBoth} := by
    ext T
    rcases hclass T with rfl | rfl | rfl | rfl
    · simp [τ, pairClosedEmpty_ne_pairClosedA, pairClosedEmpty_ne_pairClosedBoth]
    · simp [τ]
    · simp [τ, pairClosedA_ne_pairClosedABar.symm, pairClosedABar_ne_pairClosedBoth]
    · simp [τ]
  have hVaBar : truthRegion τ .aBar = {pairClosedABar, pairClosedBoth} := by
    ext T
    rcases hclass T with rfl | rfl | rfl | rfl
    · simp [τ, pairClosedEmpty_ne_pairClosedABar, pairClosedEmpty_ne_pairClosedBoth]
    · simp [τ, pairClosedA_ne_pairClosedABar, pairClosedA_ne_pairClosedBoth]
    · simp [τ]
    · simp [τ]
  have hP : posRegion τ .a .aBar = {pairClosedA} := by
    ext T
    rcases hclass T with rfl | rfl | rfl | rfl
    · simp [τ, pairClosedEmpty_ne_pairClosedA]
    · simp [τ]
    · simp [τ, pairClosedA_ne_pairClosedABar.symm]
    · simp [τ, pairClosedA_ne_pairClosedBoth.symm]
  have hN : negRegion τ .a .aBar = {pairClosedABar} := by
    ext T
    rcases hclass T with rfl | rfl | rfl | rfl
    · simp [τ, pairClosedEmpty_ne_pairClosedABar]
    · simp [τ, pairClosedA_ne_pairClosedABar]
    · simp [τ]
    · simp [τ, pairClosedABar_ne_pairClosedBoth.symm]
  have hB : bothRegion τ .a .aBar = {pairClosedBoth} := by
    ext T
    rcases hclass T with rfl | rfl | rfl | rfl
    · simp [τ, pairClosedEmpty_ne_pairClosedBoth]
    · simp [τ, pairClosedA_ne_pairClosedBoth]
    · simp [τ, pairClosedABar_ne_pairClosedBoth]
    · simp [τ]
  have hU : undecRegion τ .a .aBar = {pairClosedEmpty} := by
    ext T
    rcases hclass T with rfl | rfl | rfl | rfl
    · simp [τ]
    · simp [τ, pairClosedEmpty_ne_pairClosedA.symm]
    · simp [τ, pairClosedEmpty_ne_pairClosedABar.symm]
    · simp [τ, pairClosedEmpty_ne_pairClosedBoth.symm]
  refine ⟨hclass, hVa, hVaBar, hP, hN, hB, hU, ?_, ?_⟩
  · rw [hB]
    exact Set.singleton_nonempty _
  · rw [isOppositeSeparatedAt_def, hB]
    exact Set.singleton_ne_empty _

/-- Four-element alphabet `{a, aBar, b, bBar}` for `ex:signature-not-complete`. -/
inductive FourSent : Type
  | a
  | aBar
  | b
  | bBar
  deriving DecidableEq, Repr

instance : Fintype FourSent where
  elems := {.a, .aBar, .b, .bBar}
  complete x := by cases x <;> simp

/-- Closed theory `{a, bBar}` assigned to index `false` (`i₁`). -/
def twoIndexClosedFalse : (ClosureOperator.id (Set FourSent)).Closeds :=
  ⟨{.a, .bBar}, trivial⟩

@[simp]
theorem coe_twoIndexClosedFalse : (twoIndexClosedFalse : Set FourSent) = {.a, .bBar} := by rfl

/-- Closed theory `{aBar, b}` assigned to index `true` (`i₂`). -/
def twoIndexClosedTrue : (ClosureOperator.id (Set FourSent)).Closeds :=
  ⟨{.aBar, .b}, trivial⟩

@[simp]
theorem coe_twoIndexClosedTrue : (twoIndexClosedTrue : Set FourSent) = {.aBar, .b} := by rfl

/-- Two-index truth-space assignment `τ(false) = {a, bBar}` and `τ(true) = {aBar, b}` over
`ClosureOperator.id (Set FourSent)`. -/
def twoIndexAssign : Bool → (ClosureOperator.id (Set FourSent)).Closeds
  | false => twoIndexClosedFalse
  | true => twoIndexClosedTrue

@[simp]
theorem twoIndexAssign_false : twoIndexAssign false = twoIndexClosedFalse := by rfl

@[simp]
theorem twoIndexAssign_true : twoIndexAssign true = twoIndexClosedTrue := by rfl

/-- Signatures do not determine decompositions (`ex:signature-not-complete`): both `(a, aBar)` and
`(b, bBar)` have signature `(1, 1, 0, 0)`, yet their decision state functions disagree at both
indices and `d_4((a, aBar), (b, bBar)) = 2`. -/
theorem example_signature_not_complete :
    posRegion twoIndexAssign .a .aBar = {false} ∧
    negRegion twoIndexAssign .a .aBar = {true} ∧
    bothRegion twoIndexAssign .a .aBar = ∅ ∧
    undecRegion twoIndexAssign .a .aBar = ∅ ∧
    posRegion twoIndexAssign .b .bBar = {true} ∧
    negRegion twoIndexAssign .b .bBar = {false} ∧
    bothRegion twoIndexAssign .b .bBar = ∅ ∧
    undecRegion twoIndexAssign .b .bBar = ∅ ∧
    decisionSignature twoIndexAssign .a .aBar = (1, 1, 0, 0) ∧
    decisionSignature twoIndexAssign .b .bBar = (1, 1, 0, 0) ∧
    (∀ i : Bool,
      decisionState twoIndexAssign .a .aBar i ≠ decisionState twoIndexAssign .b .bBar i) ∧
    decisionDist twoIndexAssign (.a, .aBar) (.b, .bBar) = 2 := by
  have hPa : posRegion twoIndexAssign .a .aBar = {false} := by
    ext i; cases i <;> simp
  have hNa : negRegion twoIndexAssign .a .aBar = {true} := by
    ext i; cases i <;> simp
  have hBa : bothRegion twoIndexAssign .a .aBar = ∅ := by
    ext i; cases i <;> simp
  have hUa : undecRegion twoIndexAssign .a .aBar = ∅ := by
    ext i; cases i <;> simp
  have hPb : posRegion twoIndexAssign .b .bBar = {true} := by
    ext i; cases i <;> simp
  have hNb : negRegion twoIndexAssign .b .bBar = {false} := by
    ext i; cases i <;> simp
  have hBb : bothRegion twoIndexAssign .b .bBar = ∅ := by
    ext i; cases i <;> simp
  have hUb : undecRegion twoIndexAssign .b .bBar = ∅ := by
    ext i; cases i <;> simp
  have hsigA : decisionSignature twoIndexAssign .a .aBar = (1, 1, 0, 0) := by
    rw [decisionSignature_def, hPa, hNa, hBa, hUa]
    simp
  have hsigB : decisionSignature twoIndexAssign .b .bBar = (1, 1, 0, 0) := by
    rw [decisionSignature_def, hPb, hNb, hBb, hUb]
    simp
  have hdis : ∀ i : Bool,
      decisionState twoIndexAssign .a .aBar i ≠ decisionState twoIndexAssign .b .bBar i := by
    intro i
    have haFalse : decisionState twoIndexAssign .a .aBar false = .pos := by simp
    have haTrue : decisionState twoIndexAssign .a .aBar true = .neg := by simp
    have hbFalse : decisionState twoIndexAssign .b .bBar false = .neg := by simp
    have hbTrue : decisionState twoIndexAssign .b .bBar true = .pos := by simp
    cases i
    · rw [haFalse, hbFalse]; decide
    · rw [haTrue, hbTrue]; decide
  have hdist : decisionDist twoIndexAssign (.a, .aBar) (.b, .bBar) = 2 := by
    rw [decisionDist_eq_card_filter, Finset.filter_eq_self.mpr (fun i _ ↦ hdis i)]
    decide
  exact ⟨hPa, hNa, hBa, hUa, hPb, hNb, hBb, hUb, hsigA, hsigB, hdis, hdist⟩

/-- Witness that `decisionDist` can vanish on distinct formal-opposite pairs: in `twoIndexAssign`,
`(a, aBar) ≠ (bBar, b)` yet their four-valued state functions agree and `d_4 = 0`. -/
theorem example_decisionDist_zero_distinct :
    ((FourSent.a, FourSent.aBar) : FourSent × FourSent) ≠ (FourSent.bBar, FourSent.b) ∧
    decisionDist twoIndexAssign (.a, .aBar) (.bBar, .b) = 0 ∧
    @dist (FourSent × FourSent) (decisionPseudoMetricSpace twoIndexAssign).toDist
      (.a, .aBar) (.bBar, .b) = 0 := by
  have hne :
      ((FourSent.a, FourSent.aBar) : FourSent × FourSent) ≠ (FourSent.bBar, FourSent.b) := by
    decide
  have hstate :
      decisionState twoIndexAssign .a .aBar = decisionState twoIndexAssign .bBar .b := by
    funext i
    have haFalse : decisionState twoIndexAssign .a .aBar false = .pos := by simp
    have haTrue : decisionState twoIndexAssign .a .aBar true = .neg := by simp
    have hbbFalse : decisionState twoIndexAssign .bBar .b false = .pos := by simp
    have hbbTrue : decisionState twoIndexAssign .bBar .b true = .neg := by simp
    cases i
    · rw [haFalse, hbbFalse]
    · rw [haTrue, hbbTrue]
  have hdist : decisionDist twoIndexAssign (.a, .aBar) (.bBar, .b) = 0 :=
    (decisionDist_eq_zero_iff_state twoIndexAssign (.a, .aBar) (.bBar, .b)).mpr hstate
  refine ⟨hne, hdist, ?_⟩
  rw [decisionPseudoMetricSpace_dist, hdist, Nat.cast_zero]

end Examples

end Papers.arxiv_2606_24909
