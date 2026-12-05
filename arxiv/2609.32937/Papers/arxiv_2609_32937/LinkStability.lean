module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Mubayi, "Sharper Zarankiewicz and
   Diagonal Bipartite Ramsey Bounds", arXiv:2609.32937, https://arxiv.org/abs/2609.32937.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32937.FullLinkInequality

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Link Density Stability Bounds

This module formalizes under standard Lean axioms the degree-variance, four-cycle,
full-link edge-count error, and link-density stability estimates for bipartite graphs
`J : SimpleGraph (L ⊕ R)` with positive bipartite edge density.

## Main declarations

- `leftDegreeSqError`, `rightDegreeSqError`: sums of squared degree deviations from average
  degrees on `L` and `R`, with upper bounds in terms of `leftIrregularity`, `rightIrregularity`,
  and `logGain`.
- `sum_commonNeighborsCount_sq_eq`: four-cycle / full-link edge-sum identity.
- `bipAdjInd`, `centeredCodegree`, `fourCycleError`: centered adjacency entries, centered
  codegrees, and the fourth-power rectangular error `fourCycleError`, with the upper bound
  `fourCycleError_le`.
- `linkEdgeError`: full-link edge-count error, with pointwise bounds, exact expansion, squared-sum
  bound `sum_linkEdgeError_sq_le`, and signed edge-sum bound `sum_bipEdges_linkEdgeError_le`.
- `edgeExpectation_fullLinkDensity_sub_nonneg`, `edgeExpectation_fullLinkDensity_sub_le`,
  `edgeExpectation_fullLinkDensity_sub_sq_le`: first-moment and second-moment stability bounds
  for `fullLinkDensity J i j - bipDensity J` in terms of `bipDensity J` and `logGain J`.

## Source correspondence

All declarations correspond to Section 5 of
`bipartite_ramsey.tex`:

- `\label{eq:centered}`, `\label{lem:degree-errors}`: `leftDegreeSqError`, `rightDegreeSqError`,
  `leftDegreeSqError_le`, `rightDegreeSqError_le`, `card_mul_degreeSqError_le`.
- `\label{eq:four-cycle-count}`, `\label{lem:fourth}`:
  `sum_commonNeighborsCount_sq_eq`, `bipAdjInd`, `centeredCodegree`, `fourCycleError`,
  `fourCycleError_le_irregularity`, `fourCycleError_le`.
- `\label{eq:T}`, `\label{lem:numerator}`: `linkEdgeError`,
  `fullLinkDensity_sub_bipDensity_eq`, `abs_linkEdgeError_le_deg_mul`,
  `abs_linkEdgeError_le_card_mul`, `sum_linkEdgeError_sq_le`,
  `sum_bipEdges_linkEdgeError_le`.
- `\label{lem:stability}`,
  `\label{eq:meanfinal}`: `edgeExpectation_fullLinkDensity_sub_sq_le_2980`,
  `edgeExpectation_fullLinkDensity_sub_le_185`, `edgeExpectation_fullLinkDensity_sub_nonneg`,
  `edgeExpectation_fullLinkDensity_sub_le`, `edgeExpectation_fullLinkDensity_sub_sq_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2609_32937

/-! ### 1. Positivity Helpers and Degree Variance Bounds -/

section DegreeVariance

private lemma bipEdges_nonempty_of_bipDensity_pos {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) : (bipEdges J).Nonempty :=
  (bipDensity_pos_iff J).mp hJ

private lemma card_bipEdges_pos_of_bipDensity_pos {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) : (0 : ℝ) < (#(bipEdges J) : ℝ) :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr (bipEdges_nonempty_of_bipDensity_pos hJ))

private lemma card_left_pos_of_bipDensity_pos {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) : (0 : ℝ) < (Fintype.card L : ℝ) :=
  let ⟨⟨i, _⟩, _⟩ := bipEdges_nonempty_of_bipDensity_pos hJ
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)

private lemma card_right_pos_of_bipDensity_pos {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) : (0 : ℝ) < (Fintype.card R : ℝ) :=
  let ⟨⟨_, j⟩, _⟩ := bipEdges_nonempty_of_bipDensity_pos hJ
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨j⟩)

private lemma sum_bipEdges_eq_sum_sum_rightNeighbors {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (f : L → R → ℝ) :
    ∑ p ∈ bipEdges J, f p.1 p.2 = ∑ i : L, ∑ j ∈ rightNeighbors J i, f i j := by
  classical
  rw [bipEdges_def, Finset.sum_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [rightNeighbors_def, Finset.sum_filter]

private lemma sum_bipEdges_eq_sum_sum_leftNeighbors {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (f : L → R → ℝ) :
    ∑ p ∈ bipEdges J, f p.1 p.2 = ∑ j : R, ∑ i ∈ leftNeighbors J j, f i j := by
  classical
  rw [bipEdges_def, Finset.sum_filter, Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [leftNeighbors_def, Finset.sum_filter]

private lemma sum_bipEdges_left {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (f : L → ℝ) :
    ∑ p ∈ bipEdges J, f p.1 = ∑ i : L, (leftDeg J i : ℝ) * f i := by
  classical
  rw [bipEdges_def, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter, ← rightNeighbors_def]
  dsimp only; rw [Finset.sum_const, nsmul_eq_mul, leftDeg_def]

private lemma sum_bipEdges_right {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (g : R → ℝ) :
    ∑ p ∈ bipEdges J, g p.2 = ∑ j : R, (rightDeg J j : ℝ) * g j := by
  classical
  rw [bipEdges_def, Finset.sum_filter, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_filter, ← leftNeighbors_def]
  dsimp only; rw [Finset.sum_const, nsmul_eq_mul, rightDeg_def]

/-- Sum of squared degree deviations on the left vertex class `L`. -/
noncomputable def leftDegreeSqError {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) : ℝ :=
  ∑ i : L, ((leftDeg J i : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ)) ^ 2

/-- Definitional unfolding of `leftDegreeSqError`. -/
lemma leftDegreeSqError_def {L R : Type*} [Fintype L] [Fintype R] (J : SimpleGraph (L ⊕ R)) :
    leftDegreeSqError J =
      ∑ i : L, ((leftDeg J i : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ)) ^ 2 := rfl

/-- Sum of squared degree deviations on the right vertex class `R`. -/
noncomputable def rightDegreeSqError {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) : ℝ :=
  ∑ j : R, ((rightDeg J j : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card R : ℝ)) ^ 2

/-- Definitional unfolding of `rightDegreeSqError`. -/
lemma rightDegreeSqError_def {L R : Type*} [Fintype L] [Fintype R] (J : SimpleGraph (L ⊕ R)) :
    rightDegreeSqError J =
      ∑ j : R, ((rightDeg J j : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card R : ℝ)) ^ 2 := rfl

/-- Nonnegativity of `leftDegreeSqError`. -/
theorem leftDegreeSqError_nonneg {L R : Type*} [Fintype L] [Fintype R] (J : SimpleGraph (L ⊕ R)) :
    0 ≤ leftDegreeSqError J := by
  rw [leftDegreeSqError_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `rightDegreeSqError`. -/
theorem rightDegreeSqError_nonneg {L R : Type*} [Fintype L] [Fintype R] (J : SimpleGraph (L ⊕ R)) :
    0 ≤ rightDegreeSqError J := by
  rw [rightDegreeSqError_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Crude bound `leftDegreeSqError J ≤ |L| * |R| ^ 2`. -/
theorem leftDegreeSqError_le_card_mul_sq {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) :
    leftDegreeSqError J ≤ (Fintype.card L : ℝ) * (Fintype.card R : ℝ) ^ 2 := by
  rw [leftDegreeSqError_def]
  have havg : (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ) ≤ (Fintype.card R : ℝ) := by
    by_cases hL : Fintype.card L = 0
    · simp [hL]
    · have hLpos : (0 : ℝ) < (Fintype.card L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)
      rw [div_le_iff₀ hLpos, mul_comm]; exact_mod_cast card_bipEdges_le_mul J
  have hterm : ∀ i : L, ((leftDeg J i : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ)) ^ 2 ≤
      (Fintype.card R : ℝ) ^ 2 := fun i ↦ by
    have hi : (leftDeg J i : ℝ) ≤ (Fintype.card R : ℝ) := by exact_mod_cast leftDeg_le_card J i
    have habs : |(leftDeg J i : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ)| ≤
        (Fintype.card R : ℝ) :=
      abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (leftDeg J i)],
        by linarith [show (0 : ℝ) ≤ (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ) by positivity]⟩
    exact sq_le_sq.mpr (habs.trans (le_abs_self _))
  exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans (by simp)

private lemma deg_sq_error_le {ι : Type*} [Fintype ι] (d : ι → ℕ) (e m n : ℝ)
    (he : 0 < e) (hm : 0 < m) (hle : ∀ x : ι, (d x : ℝ) ≤ n) (havg : e / m ≤ n) :
    ∑ x : ι, ((d x : ℝ) - e / m) ^ 2 ≤ 2 * n * ∑ x : ι, psi (d x : ℝ) (e / m) := by
  have havg_pos : 0 < e / m := div_pos he hm
  calc ∑ x : ι, ((d x : ℝ) - e / m) ^ 2
      ≤ ∑ x : ι, 2 * n * psi (d x : ℝ) (e / m) := Finset.sum_le_sum fun x _ ↦
        sq_sub_le_two_mul_psi (Nat.cast_nonneg _) (hle x) havg_pos.le havg
          fun h ↦ (havg_pos.ne' h).elim
    _ = 2 * n * ∑ x : ι, psi (d x : ℝ) (e / m) := by rw [← Finset.mul_sum]

/-- Upper bound on `leftDegreeSqError` in terms of `leftIrregularity`. -/
theorem leftDegreeSqError_le {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) :
    leftDegreeSqError J ≤ 2 * (Fintype.card R : ℝ) * (#(bipEdges J) : ℝ) * leftIrregularity J := by
  have he := card_bipEdges_pos_of_bipDensity_pos hJ
  have hm := card_left_pos_of_bipDensity_pos hJ
  have havg : (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ) ≤ (Fintype.card R : ℝ) := by
    rw [div_le_iff₀ hm, mul_comm]; exact_mod_cast card_bipEdges_le_mul J
  have h := deg_sq_error_le (leftDeg J) (#(bipEdges J) : ℝ) (Fintype.card L : ℝ)
    (Fintype.card R : ℝ) he hm (fun i ↦ by exact_mod_cast leftDeg_le_card J i) havg
  rw [← leftDegreeSqError_def] at h
  rw [leftIrregularity_def]; calc leftDegreeSqError J ≤ _ := h
    _ = _ := by field_simp

/-- Upper bound on `rightDegreeSqError` in terms of `rightIrregularity`. -/
theorem rightDegreeSqError_le {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) :
    rightDegreeSqError J ≤
      2 * (Fintype.card L : ℝ) * (#(bipEdges J) : ℝ) * rightIrregularity J := by
  have he := card_bipEdges_pos_of_bipDensity_pos hJ
  have hn := card_right_pos_of_bipDensity_pos hJ
  have havg : (#(bipEdges J) : ℝ) / (Fintype.card R : ℝ) ≤ (Fintype.card L : ℝ) := by
    rw [div_le_iff₀ hn]; exact_mod_cast card_bipEdges_le_mul J
  have h := deg_sq_error_le (rightDeg J) (#(bipEdges J) : ℝ) (Fintype.card R : ℝ)
    (Fintype.card L : ℝ) he hn (fun j ↦ by exact_mod_cast rightDeg_le_card J j) havg
  rw [← rightDegreeSqError_def] at h
  rw [rightIrregularity_def]; calc rightDegreeSqError J ≤ _ := h
    _ = _ := by field_simp

/-- Combined bound on `|L| * leftDegreeSqError J + |R| * rightDegreeSqError J` via `logGain J`. -/
theorem card_mul_degreeSqError_le {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) :
    (Fintype.card L : ℝ) * leftDegreeSqError J + (Fintype.card R : ℝ) * rightDegreeSqError J ≤
      2 * (Fintype.card L : ℝ) * (Fintype.card R : ℝ) * (#(bipEdges J) : ℝ) * logGain J := by
  have hm : (0 : ℝ) ≤ (Fintype.card L : ℝ) := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ (Fintype.card R : ℝ) := Nat.cast_nonneg _
  have hL := mul_le_mul_of_nonneg_left (leftDegreeSqError_le hJ) hm
  have hR := mul_le_mul_of_nonneg_left (rightDegreeSqError_le hJ) hn
  have hSLR : leftIrregularity J + rightIrregularity J ≤ logGain J := by
    have hSC := commonIrregularity_nonneg hJ
    linarith [leftIrregularity_add_rightIrregularity_add_commonIrregularity_le_logGain hJ]
  have he : (0 : ℝ) ≤ (#(bipEdges J) : ℝ) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hSLR (by positivity :
    0 ≤ 2 * (Fintype.card L : ℝ) * (Fintype.card R : ℝ) * (#(bipEdges J) : ℝ))
  linarith

end DegreeVariance

/-! ### 2. Four-Cycle Identity, Centered Codegrees, and Fourth-Power Error -/

section FourCycleError

/-- Four-cycle counting identity relating the sum of squared common-neighbor counts to the sum of
full-link edge counts. -/
theorem sum_commonNeighborsCount_sq_eq {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) :
    ∑ i : L, ∑ i' : L, (commonNeighborsCount J i i') ^ 2 =
      ∑ p ∈ bipEdges J, #(bipEdgesBetween J (leftNeighbors J p.2) (rightNeighbors J p.1)) := by
  classical
  simp_rw [card_bipEdgesBetween_fullLink_eq_sum_commonNeighborsCount]
  rw [bipEdges_def, Finset.sum_filter, Fintype.sum_prod_type]
  have hleft : ∀ i : L, (∑ j : R, if J.Adj (.inl i) (.inr j) then
        ∑ i' ∈ leftNeighbors J j, commonNeighborsCount J i i' else 0) =
      ∑ i' : L, ∑ j : R, if J.Adj (.inl i) (.inr j) ∧ J.Adj (.inl i') (.inr j) then
        commonNeighborsCount J i i' else 0 := fun i ↦ by
    have hinner : ∀ j : R, (if J.Adj (.inl i) (.inr j) then
          ∑ i' ∈ leftNeighbors J j, commonNeighborsCount J i i' else 0) =
        ∑ i' : L, if J.Adj (.inl i) (.inr j) ∧ J.Adj (.inl i') (.inr j) then
          commonNeighborsCount J i i' else 0 := fun j ↦ by
      rw [leftNeighbors_def, Finset.sum_filter]
      by_cases hij : J.Adj (.inl i) (.inr j)
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hij).elim)]
        exact Finset.sum_congr rfl fun i' _ ↦ by simp [hij]
      · simp [hij]
    simp_rw [hinner]; exact Finset.sum_comm
  simp_rw [hleft]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
  have hset : commonRightNeighbors J i i' =
      Finset.univ.filter fun j : R ↦ J.Adj (.inl i) (.inr j) ∧ J.Adj (.inl i') (.inr j) := by
    ext j; simp
  rw [← Finset.sum_filter, ← hset, Finset.sum_const, smul_eq_mul, ← commonNeighborsCount_def, sq]

/-- Bipartite adjacency indicator `A_{ij} ∈ {0, 1}` for `i : L` and `j : R`. -/
noncomputable def bipAdjInd {L R : Type*} (J : SimpleGraph (L ⊕ R)) (i : L) (j : R) : ℝ := by
  classical exact if J.Adj (.inl i) (.inr j) then 1 else 0

/-- Definitional unfolding of `bipAdjInd`. -/
lemma bipAdjInd_def {L R : Type*} (J : SimpleGraph (L ⊕ R)) (i : L) (j : R) :
    bipAdjInd J i j = by classical exact if J.Adj (.inl i) (.inr j) then 1 else 0 := rfl

private lemma bipAdjInd_sq {L R : Type*} (J : SimpleGraph (L ⊕ R)) (i : L) (j : R) :
    (bipAdjInd J i j) ^ 2 = bipAdjInd J i j := by
  classical rw [bipAdjInd_def]; split_ifs <;> norm_num

private lemma sum_bipAdjInd_right {L R : Type*} [Fintype R] (J : SimpleGraph (L ⊕ R)) (i : L) :
    ∑ j : R, bipAdjInd J i j = (leftDeg J i : ℝ) := by
  classical
  simp_rw [bipAdjInd_def]; rw [leftDeg_def, rightNeighbors_def, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> norm_num

private lemma sum_bipAdjInd_left {L R : Type*} [Fintype L] (J : SimpleGraph (L ⊕ R)) (j : R) :
    ∑ i : L, bipAdjInd J i j = (rightDeg J j : ℝ) := by
  classical
  simp_rw [bipAdjInd_def]; rw [rightDeg_def, leftNeighbors_def, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> norm_num

private lemma sum_bipAdjInd_mul {L R : Type*} [Fintype R] (J : SimpleGraph (L ⊕ R)) (i i' : L) :
    ∑ j : R, bipAdjInd J i j * bipAdjInd J i' j = (commonNeighborsCount J i i' : ℝ) := by
  classical
  have hset : commonRightNeighbors J i i' =
      Finset.univ.filter fun j : R ↦ J.Adj (.inl i) (.inr j) ∧ J.Adj (.inl i') (.inr j) := by
    ext j; simp
  simp_rw [bipAdjInd_def]; rw [commonNeighborsCount_def, hset, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : J.Adj (.inl i) (.inr j) <;> by_cases hi'j : J.Adj (.inl i') (.inr j) <;>
    simp [hij, hi'j]

/-- Centered codegree `B_{ii'} = C_{ii'} - ρ d(i) - ρ d(i') + ρ^2 |R|`. -/
noncomputable def centeredCodegree {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i i' : L) : ℝ :=
  (commonNeighborsCount J i i' : ℝ) - bipDensity J * (leftDeg J i : ℝ) -
    bipDensity J * (leftDeg J i' : ℝ) + (bipDensity J) ^ 2 * (Fintype.card R : ℝ)

/-- Definitional unfolding of `centeredCodegree`. -/
lemma centeredCodegree_def {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i i' : L) :
    centeredCodegree J i i' =
      (commonNeighborsCount J i i' : ℝ) - bipDensity J * (leftDeg J i : ℝ) -
        bipDensity J * (leftDeg J i' : ℝ) + (bipDensity J) ^ 2 * (Fintype.card R : ℝ) := rfl

/-- Symmetry of `centeredCodegree` in its left-vertex arguments. -/
theorem centeredCodegree_comm {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i i' : L) :
    centeredCodegree J i i' = centeredCodegree J i' i := by
  rw [centeredCodegree_def, centeredCodegree_def, commonNeighborsCount_comm]; ring

/-- Expansion of `centeredCodegree J i i'` as a sum of products of centered adjacency entries. -/
theorem centeredCodegree_eq_sum_sub {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i i' : L) :
    centeredCodegree J i i' =
      ∑ j : R, (bipAdjInd J i j - bipDensity J) * (bipAdjInd J i' j - bipDensity J) := by
  have hexp : ∀ j : R, (bipAdjInd J i j - bipDensity J) * (bipAdjInd J i' j - bipDensity J) =
      bipAdjInd J i j * bipAdjInd J i' j - bipDensity J * bipAdjInd J i j -
        bipDensity J * bipAdjInd J i' j + (bipDensity J) ^ 2 := fun j ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_bipAdjInd_mul, sum_bipAdjInd_right, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    centeredCodegree_def]
  ring

/-- Fourth-power rectangular error `R_4 = ∑ i, ∑ i', (centeredCodegree J i i') ^ 2`. -/
noncomputable def fourCycleError {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) : ℝ :=
  ∑ i : L, ∑ i' : L, (centeredCodegree J i i') ^ 2

/-- Definitional unfolding of `fourCycleError`. -/
lemma fourCycleError_def {L R : Type*} [Fintype L] [Fintype R] (J : SimpleGraph (L ⊕ R)) :
    fourCycleError J = ∑ i : L, ∑ i' : L, (centeredCodegree J i i') ^ 2 := rfl

/-- Nonnegativity of `fourCycleError`. -/
theorem fourCycleError_nonneg {L R : Type*} [Fintype L] [Fintype R] (J : SimpleGraph (L ⊕ R)) :
    0 ≤ fourCycleError J := by
  rw [fourCycleError_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Expansion of `fourCycleError` as the centered four-cycle sum over `L × L × R × R`. -/
theorem fourCycleError_eq_quadruple_sum {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) :
    fourCycleError J = ∑ i : L, ∑ i' : L, ∑ j : R, ∑ j' : R,
      (bipAdjInd J i j - bipDensity J) * (bipAdjInd J i' j - bipDensity J) *
        (bipAdjInd J i' j' - bipDensity J) * (bipAdjInd J i j' - bipDensity J) := by
  rw [fourCycleError_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [centeredCodegree_eq_sum_sub, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j' _ ↦ by ring

private lemma sum_weighted_codegree_diff_sq_le {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) :
    ∑ i : L, ∑ i' : L, ((commonNeighborsCount J i i' : ℝ) -
        ((#(bipEdges J) : ℝ) / (Fintype.card R : ℝ)) * weightedCommonNeighbors J i i') ^ 2 ≤
      (Fintype.card R : ℝ) * rightDegreeSqError J := by
  classical
  have hn := card_right_pos_of_bipDensity_pos hJ
  let Rpos : Finset R := Finset.univ.filter fun j : R ↦ 0 < rightDeg J j
  let w : R → ℝ := fun j ↦ 1 - ((#(bipEdges J) : ℝ) / (Fintype.card R : ℝ)) / (rightDeg J j : ℝ)
  have hK : ∀ i i' : L, (commonNeighborsCount J i i' : ℝ) -
        ((#(bipEdges J) : ℝ) / (Fintype.card R : ℝ)) * weightedCommonNeighbors J i i' =
      ∑ j ∈ Rpos, if j ∈ commonRightNeighbors J i i' then w j else 0 := fun i i' ↦ by
    have hcard : (#(commonRightNeighbors J i i') : ℝ) =
        ∑ _j ∈ commonRightNeighbors J i i', (1 : ℝ) := by simp
    rw [commonNeighborsCount_def, hcard, weightedCommonNeighbors_def, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    have hsub : ∑ j ∈ commonRightNeighbors J i i', ((1 : ℝ) - ((#(bipEdges J) : ℝ) /
        (Fintype.card R : ℝ)) * ((1 : ℝ) / (rightDeg J j : ℝ))) =
        ∑ j ∈ commonRightNeighbors J i i', w j :=
      Finset.sum_congr rfl fun j _ ↦ by dsimp [w]; ring
    rw [hsub, ← Finset.sum_filter]; congr 1; ext j; simp only [Finset.mem_filter]
    exact ⟨fun hj ↦ ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j,
      rightDeg_pos_of_adj ((mem_commonRightNeighbors_iff J i i' j).mp hj).1⟩, hj⟩, fun h ↦ h.2⟩
  have hsq_sum : (∑ i : L, ∑ i' : L,
        (∑ j ∈ Rpos, if j ∈ commonRightNeighbors J i i' then w j else 0) ^ 2) =
      ∑ j ∈ Rpos, ∑ j' ∈ Rpos, w j * w j' * (commonLeftNeighborsCount J j j' : ℝ) ^ 2 := by
    have hexp : ∀ i i' : L, (∑ j ∈ Rpos, if j ∈ commonRightNeighbors J i i' then w j else 0) ^ 2 =
        ∑ j ∈ Rpos, ∑ j' ∈ Rpos, (if j ∈ commonRightNeighbors J i i' then w j else 0) *
          (if j' ∈ commonRightNeighbors J i i' then w j' else 0) := fun i i' ↦ by
      rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    simp_rw [hexp]
    have hswap1 : ∀ i : L, (∑ i' : L, ∑ j ∈ Rpos, ∑ j' ∈ Rpos,
          (if j ∈ commonRightNeighbors J i i' then w j else 0) *
            (if j' ∈ commonRightNeighbors J i i' then w j' else 0)) =
        ∑ j ∈ Rpos, ∑ j' ∈ Rpos, ∑ i' : L, (if j ∈ commonRightNeighbors J i i' then w j else 0) *
          (if j' ∈ commonRightNeighbors J i i' then w j' else 0) := fun _ ↦ by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    simp_rw [hswap1]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j' _ ↦ ?_
    have hfactor : ∀ i i' : L, (if j ∈ commonRightNeighbors J i i' then w j else 0) *
          (if j' ∈ commonRightNeighbors J i i' then w j' else 0) =
        w j * w j' * ((if i ∈ commonLeftNeighbors J j j' then (1 : ℝ) else 0) *
          (if i' ∈ commonLeftNeighbors J j j' then (1 : ℝ) else 0)) := fun i i' ↦ by
      by_cases hij : J.Adj (.inl i) (.inr j) <;> by_cases hi'j : J.Adj (.inl i') (.inr j) <;>
        by_cases hij' : J.Adj (.inl i) (.inr j') <;>
        by_cases hi'j' : J.Adj (.inl i') (.inr j') <;> simp [hij, hi'j, hij', hi'j']
    simp_rw [hfactor, ← Finset.mul_sum, ← Finset.sum_mul]
    have hcard : ∑ i : L, (if i ∈ commonLeftNeighbors J j j' then (1 : ℝ) else 0) =
        (commonLeftNeighborsCount J j j' : ℝ) := by
      rw [commonLeftNeighborsCount_def, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard, sq]
  have hterm_le : ∀ j ∈ Rpos, ∀ j' ∈ Rpos,
      w j * w j' * (commonLeftNeighborsCount J j j' : ℝ) ^ 2 ≤
        |(rightDeg J j : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card R : ℝ)| *
          |(rightDeg J j' : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card R : ℝ)| := by
    intro j hj j' hj'
    have hC_le : (commonLeftNeighborsCount J j j' : ℝ) ^ 2 ≤
        (rightDeg J j : ℝ) * (rightDeg J j' : ℝ) := by
      rw [sq]; exact mul_le_mul (by exact_mod_cast commonLeftNeighborsCount_le_rightDeg_left J j j')
        (by exact_mod_cast commonLeftNeighborsCount_le_rightDeg_right J j j')
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hwabs : ∀ x ∈ Rpos, |w x| * (rightDeg J x : ℝ) =
        |(rightDeg J x : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card R : ℝ)| := fun x hx ↦ by
      have hdx : (0 : ℝ) < (rightDeg J x : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp hx).2
      calc |w x| * (rightDeg J x : ℝ) = |w x| * |(rightDeg J x : ℝ)| := by rw [abs_of_pos hdx]
        _ = |w x * (rightDeg J x : ℝ)| := (abs_mul _ _).symm
        _ = _ := by congr 1; dsimp [w]; field_simp
    have h1 : w j * w j' * (commonLeftNeighborsCount J j j' : ℝ) ^ 2 ≤
        |w j| * |w j'| * ((rightDeg J j : ℝ) * (rightDeg J j' : ℝ)) := by
      refine (mul_le_mul_of_nonneg_right (le_abs_self (w j * w j')) (sq_nonneg _)).trans ?_
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hC_le (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    calc w j * w j' * (commonLeftNeighborsCount J j j' : ℝ) ^ 2
        ≤ (|w j| * (rightDeg J j : ℝ)) * (|w j'| * (rightDeg J j' : ℝ)) := by linarith
      _ = _ := by rw [hwabs j hj, hwabs j' hj']
  have hcs := sq_sum_le_card_mul_sum_sq (s := Rpos)
    (f := fun j ↦ |(rightDeg J j : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card R : ℝ)|)
  simp only [sq_abs] at hcs
  have hDR_sub : ∑ j ∈ Rpos, ((rightDeg J j : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card R : ℝ)) ^ 2 ≤
      rightDegreeSqError J := by
    rw [rightDegreeSqError_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  calc ∑ i : L, ∑ i' : L, ((commonNeighborsCount J i i' : ℝ) -
        ((#(bipEdges J) : ℝ) / (Fintype.card R : ℝ)) * weightedCommonNeighbors J i i') ^ 2
      = ∑ j ∈ Rpos, ∑ j' ∈ Rpos, w j * w j' * (commonLeftNeighborsCount J j j' : ℝ) ^ 2 := by
        simp_rw [hK]; exact hsq_sum
    _ ≤ (∑ j ∈ Rpos, |(rightDeg J j : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card R : ℝ)|) ^ 2 := by
        calc _ ≤ ∑ j ∈ Rpos, ∑ j' ∈ Rpos,
                |(rightDeg J j : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card R : ℝ)| *
                  |(rightDeg J j' : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card R : ℝ)| :=
              Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun j' hj' ↦ hterm_le j hj j' hj'
          _ = _ := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    _ ≤ (Fintype.card R : ℝ) * rightDegreeSqError J :=
        hcs.trans (mul_le_mul (by exact_mod_cast Finset.card_le_univ Rpos) hDR_sub
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hn.le)

private lemma sum_weighted_hat_diff_sq_le {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) :
    ∑ i : L, ∑ i' : L, (((#(bipEdges J) : ℝ) / (Fintype.card R : ℝ)) *
          weightedCommonNeighbors J i i' -
        (leftDeg J i : ℝ) * (leftDeg J i' : ℝ) / (Fintype.card R : ℝ)) ^ 2 ≤
      4 * (#(bipEdges J) : ℝ) ^ 2 * commonIrregularity J +
        4 * (Fintype.card R : ℝ) * rightDegreeSqError J := by
  have he := card_bipEdges_pos_of_bipDensity_pos hJ; have hn := card_right_pos_of_bipDensity_pos hJ
  let c : ℝ := (#(bipEdges J) : ℝ) / (Fintype.card R : ℝ)
  let Chat : L → L → ℝ := fun i i' ↦ c * weightedCommonNeighbors J i i'
  let Btgt : L → L → ℝ := fun i i' ↦ (leftDeg J i : ℝ) * (leftDeg J i' : ℝ) / (Fintype.card R : ℝ)
  have hpsi_sum : ∑ i : L, ∑ i' : L, psi (Chat i i') (Btgt i i') =
      ((#(bipEdges J) : ℝ) ^ 2 / (Fintype.card R : ℝ)) * commonIrregularity J := by
    have hterm : ∀ i i' : L, psi (Chat i i') (Btgt i i') = c * psi (weightedCommonNeighbors J i i')
        ((leftDeg J i : ℝ) * (leftDeg J i' : ℝ) / (#(bipEdges J) : ℝ)) := fun i i' ↦ by
      rw [← show c * ((leftDeg J i : ℝ) * (leftDeg J i' : ℝ) / (#(bipEdges J) : ℝ)) =
        Btgt i i' by dsimp [c, Btgt]; field_simp]
      exact psi_mul_left c _ _
    simp_rw [hterm, ← Finset.mul_sum, commonIrregularity_def]; dsimp [c]; field_simp
  have hterm_bound : ∀ i i' : L, (Chat i i' - Btgt i i') ^ 2 ≤
      4 * (Fintype.card R : ℝ) * psi (Chat i i') (Btgt i i') +
        4 * ((commonNeighborsCount J i i' : ℝ) - Chat i i') ^ 2 := fun i i' ↦ by
    have hChat_nn : 0 ≤ Chat i i' := mul_nonneg (div_nonneg he.le hn.le)
      (weightedCommonNeighbors_nonneg J i i')
    have hBtgt_le : Btgt i i' ≤ 2 * (Fintype.card R : ℝ) := by
      have hdiv : Btgt i i' ≤ (Fintype.card R : ℝ) := by
        dsimp [Btgt]; rw [div_le_iff₀ hn]
        exact mul_le_mul (by exact_mod_cast leftDeg_le_card J i)
          (by exact_mod_cast leftDeg_le_card J i') (Nat.cast_nonneg _) hn.le
      linarith
    have hzero_Chat : Btgt i i' = 0 → Chat i i' = 0 := fun hzero ↦ by
      have hmul : (leftDeg J i : ℝ) * (leftDeg J i' : ℝ) = 0 :=
        (div_eq_zero_iff.mp hzero).resolve_right hn.ne'
      dsimp [Chat]
      rcases mul_eq_zero.mp hmul with hi | hi'
      · rw [weightedCommonNeighbors_eq_zero_of_leftDeg_eq_zero_left
          (Nat.cast_eq_zero.mp hi) i', mul_zero]
      · rw [weightedCommonNeighbors_eq_zero_of_leftDeg_eq_zero_right i
          (Nat.cast_eq_zero.mp hi'), mul_zero]
    have hpsi_nn := psi_nonneg_of_zero hChat_nn (by positivity) hzero_Chat
    by_cases hsmall : Chat i i' ≤ 2 * (Fintype.card R : ℝ)
    · linarith [sq_sub_le_two_mul_psi hChat_nn hsmall (by positivity : 0 ≤ Btgt i i')
        hBtgt_le hzero_Chat, show 0 ≤ 4 * ((commonNeighborsCount J i i' : ℝ) - Chat i i') ^ 2 by
        positivity]
    · push Not at hsmall
      have hC_le : (commonNeighborsCount J i i' : ℝ) ≤ (Fintype.card R : ℝ) := by
        exact_mod_cast commonNeighborsCount_le_card J i i'
      have h1 : (Chat i i' / 2) ^ 2 ≤ ((commonNeighborsCount J i i' : ℝ) - Chat i i') ^ 2 := by
        nlinarith
      nlinarith [mul_nonneg (by positivity : 0 ≤ 4 * (Fintype.card R : ℝ)) hpsi_nn,
        show 0 ≤ Btgt i i' by positivity]
  calc ∑ i : L, ∑ i' : L, (Chat i i' - Btgt i i') ^ 2
      ≤ ∑ i : L, ∑ i' : L, (4 * (Fintype.card R : ℝ) * psi (Chat i i') (Btgt i i') +
          4 * ((commonNeighborsCount J i i' : ℝ) - Chat i i') ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun i' _ ↦ hterm_bound i i'
    _ = 4 * (Fintype.card R : ℝ) * (∑ i : L, ∑ i' : L, psi (Chat i i') (Btgt i i')) +
          4 * ∑ i : L, ∑ i' : L, ((commonNeighborsCount J i i' : ℝ) - Chat i i') ^ 2 := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 4 * (#(bipEdges J) : ℝ) ^ 2 * commonIrregularity J +
          4 * (Fintype.card R : ℝ) * rightDegreeSqError J := by
        rw [hpsi_sum]
        have hK_sum := sum_weighted_codegree_diff_sq_le hJ
        have hleft_eq : 4 * (Fintype.card R : ℝ) *
            (((#(bipEdges J) : ℝ) ^ 2 / (Fintype.card R : ℝ)) * commonIrregularity J) =
            4 * (#(bipEdges J) : ℝ) ^ 2 * commonIrregularity J := by field_simp
        rw [hleft_eq]; linarith

private lemma sum_common_sub_deg_prod_sq_le {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) :
    ∑ i : L, ∑ i' : L, ((commonNeighborsCount J i i' : ℝ) -
        (leftDeg J i : ℝ) * (leftDeg J i' : ℝ) / (Fintype.card R : ℝ)) ^ 2 ≤
      8 * (#(bipEdges J) : ℝ) ^ 2 * commonIrregularity J +
        10 * (Fintype.card R : ℝ) * rightDegreeSqError J := by
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    Finset.sum_le_sum fun i' (_ : i' ∈ Finset.univ) ↦ show ((commonNeighborsCount J i i' : ℝ) -
        (leftDeg J i : ℝ) * (leftDeg J i' : ℝ) / (Fintype.card R : ℝ)) ^ 2 ≤
      2 * ((commonNeighborsCount J i i' : ℝ) -
          ((#(bipEdges J) : ℝ) / (Fintype.card R : ℝ)) * weightedCommonNeighbors J i i') ^ 2 +
        2 * (((#(bipEdges J) : ℝ) / (Fintype.card R : ℝ)) * weightedCommonNeighbors J i i' -
          (leftDeg J i : ℝ) * (leftDeg J i' : ℝ) / (Fintype.card R : ℝ)) ^ 2 by
      nlinarith [sq_nonneg (((commonNeighborsCount J i i' : ℝ) -
        ((#(bipEdges J) : ℝ) / (Fintype.card R : ℝ)) * weightedCommonNeighbors J i i') -
        (((#(bipEdges J) : ℝ) / (Fintype.card R : ℝ)) * weightedCommonNeighbors J i i' -
          (leftDeg J i : ℝ) * (leftDeg J i' : ℝ) / (Fintype.card R : ℝ)))]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  linarith [sum_weighted_codegree_diff_sq_le hJ, sum_weighted_hat_diff_sq_le hJ]

/-- Irregularity-and-degree-variance upper bound for `fourCycleError`. -/
theorem fourCycleError_le_irregularity {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) :
    fourCycleError J ≤
      16 * (#(bipEdges J) : ℝ) ^ 2 * commonIrregularity J +
        20 * (Fintype.card R : ℝ) * rightDegreeSqError J +
        2 * (leftDegreeSqError J) ^ 2 / (Fintype.card R : ℝ) ^ 2 := by
  have hm := card_left_pos_of_bipDensity_pos hJ
  have hn := card_right_pos_of_bipDensity_pos hJ
  have hsplit : ∀ i i' : L, centeredCodegree J i i' =
      ((commonNeighborsCount J i i' : ℝ) -
        (leftDeg J i : ℝ) * (leftDeg J i' : ℝ) / (Fintype.card R : ℝ)) +
      (((leftDeg J i : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ)) *
        ((leftDeg J i' : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ))) /
        (Fintype.card R : ℝ) := fun i i' ↦ by
    rw [centeredCodegree_def, bipDensity_def]; field_simp; ring
  have hterm : ∀ i i' : L, (centeredCodegree J i i') ^ 2 ≤
      2 * ((commonNeighborsCount J i i' : ℝ) -
        (leftDeg J i : ℝ) * (leftDeg J i' : ℝ) / (Fintype.card R : ℝ)) ^ 2 +
      2 * ((((leftDeg J i : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ)) *
        ((leftDeg J i' : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ))) /
        (Fintype.card R : ℝ)) ^ 2 := fun i i' ↦ by
    rw [hsplit i i']
    nlinarith [sq_nonneg (((commonNeighborsCount J i i' : ℝ) -
      (leftDeg J i : ℝ) * (leftDeg J i' : ℝ) / (Fintype.card R : ℝ)) -
      (((leftDeg J i : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ)) *
        ((leftDeg J i' : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ))) /
        (Fintype.card R : ℝ))]
  have hDL_sq : ∑ i : L, ∑ i' : L, ((((leftDeg J i : ℝ) - (#(bipEdges J) : ℝ) /
      (Fintype.card L : ℝ)) * ((leftDeg J i' : ℝ) - (#(bipEdges J) : ℝ) /
      (Fintype.card L : ℝ))) / (Fintype.card R : ℝ)) ^ 2 =
      (leftDegreeSqError J) ^ 2 / (Fintype.card R : ℝ) ^ 2 := by
    have hrew : ∀ i i' : L, ((((leftDeg J i : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ)) *
        ((leftDeg J i' : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ))) /
        (Fintype.card R : ℝ)) ^ 2 =
        (((leftDeg J i : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ)) ^ 2 *
          ((leftDeg J i' : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ)) ^ 2) /
          (Fintype.card R : ℝ) ^ 2 := fun i i' ↦ by ring
    simp_rw [hrew, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul, ← leftDegreeSqError_def,
      sq]
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    Finset.sum_le_sum fun i' (_ : i' ∈ Finset.univ) ↦ hterm i i'
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  rw [← fourCycleError_def, hDL_sq, ← mul_div_assoc] at h1
  linarith [sum_common_sub_deg_prod_sq_le hJ]

/-- Upper bound `fourCycleError J ≤ 60 * |L|^2 * |R|^2 * logGain J`. -/
theorem fourCycleError_le {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) :
    fourCycleError J ≤
      60 * (Fintype.card L : ℝ) ^ 2 * (Fintype.card R : ℝ) ^ 2 * logGain J := by
  have hm := card_left_pos_of_bipDensity_pos hJ
  have hn := card_right_pos_of_bipDensity_pos hJ
  have he_le : (#(bipEdges J) : ℝ) ≤ (Fintype.card L : ℝ) * (Fintype.card R : ℝ) := by
    exact_mod_cast card_bipEdges_le_mul J
  have hpr : (Fintype.card L : ℝ) * (Fintype.card R : ℝ) * (#(bipEdges J) : ℝ) ≤
      (Fintype.card L : ℝ) ^ 2 * (Fintype.card R : ℝ) ^ 2 := by nlinarith [mul_nonneg hm.le hn.le]
  have hterm1 : 16 * (#(bipEdges J) : ℝ) ^ 2 * commonIrregularity J ≤
      16 * (Fintype.card L : ℝ) ^ 2 * (Fintype.card R : ℝ) ^ 2 * logGain J := by
    have he2 : (#(bipEdges J) : ℝ) ^ 2 ≤ (Fintype.card L : ℝ) ^ 2 * (Fintype.card R : ℝ) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (#(bipEdges J))]
    exact (mul_le_mul_of_nonneg_right (by linarith) (commonIrregularity_nonneg hJ)).trans
      (mul_le_mul_of_nonneg_left (commonIrregularity_le_logGain hJ) (by positivity))
  have hterm2 : 20 * (Fintype.card R : ℝ) * rightDegreeSqError J ≤
      40 * (Fintype.card L : ℝ) ^ 2 * (Fintype.card R : ℝ) ^ 2 * logGain J := by
    have h1 := mul_le_mul_of_nonneg_left (rightDegreeSqError_le hJ)
      (by positivity : 0 ≤ 20 * (Fintype.card R : ℝ))
    have h2 := mul_le_mul hpr (rightIrregularity_le_logGain hJ)
      (rightIrregularity_nonneg hJ) (by positivity)
    linarith
  have hterm3 : 2 * (leftDegreeSqError J) ^ 2 / (Fintype.card R : ℝ) ^ 2 ≤
      4 * (Fintype.card L : ℝ) ^ 2 * (Fintype.card R : ℝ) ^ 2 * logGain J := by
    have h1 : (leftDegreeSqError J) ^ 2 ≤ ((Fintype.card L : ℝ) * (Fintype.card R : ℝ) ^ 2) *
        (2 * (Fintype.card R : ℝ) * (#(bipEdges J) : ℝ) * leftIrregularity J) := by
      rw [sq]; exact mul_le_mul (leftDegreeSqError_le_card_mul_sq J) (leftDegreeSqError_le hJ)
        (leftDegreeSqError_nonneg J) (by positivity)
    have hdiv : 2 * (leftDegreeSqError J) ^ 2 / (Fintype.card R : ℝ) ^ 2 ≤
        4 * (Fintype.card L : ℝ) * (Fintype.card R : ℝ) * (#(bipEdges J) : ℝ) *
          leftIrregularity J := by rw [div_le_iff₀ (sq_pos_of_pos hn)]; linarith
    have h2 := mul_le_mul hpr (leftIrregularity_le_logGain hJ)
      (leftIrregularity_nonneg hJ) (by positivity)
    exact hdiv.trans (by linarith)
  linarith [fourCycleError_le_irregularity hJ]

end FourCycleError

/-! ### 3. Full-Link Edge-Count Errors -/

section LinkEdgeErrors

/-- Full-link edge-count error `T_{ij} = e_J(N_J(j), N_J(i)) - ρ * d(i) * d(j)`. -/
noncomputable def linkEdgeError {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i : L) (j : R) : ℝ :=
  (#(bipEdgesBetween J (leftNeighbors J j) (rightNeighbors J i)) : ℝ) -
    bipDensity J * (leftDeg J i : ℝ) * (rightDeg J j : ℝ)

/-- Definitional unfolding of `linkEdgeError`. -/
lemma linkEdgeError_def {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i : L) (j : R) :
    linkEdgeError J i j =
      (#(bipEdgesBetween J (leftNeighbors J j) (rightNeighbors J i)) : ℝ) -
        bipDensity J * (leftDeg J i : ℝ) * (rightDeg J j : ℝ) :=
  rfl

/-- Exact formula `fullLinkDensity J i j - bipDensity J = linkEdgeError J i j / (d(i) * d(j))`
on every bipartite edge `J.Adj (.inl i) (.inr j)`. -/
theorem fullLinkDensity_sub_bipDensity_eq {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} {i : L} {j : R} (h : J.Adj (.inl i) (.inr j)) :
    fullLinkDensity J i j - bipDensity J =
      linkEdgeError J i j / ((leftDeg J i : ℝ) * (rightDeg J j : ℝ)) := by
  have hdi : (0 : ℝ) < (leftDeg J i : ℝ) := Nat.cast_pos.mpr (leftDeg_pos_of_adj h)
  have hdj : (0 : ℝ) < (rightDeg J j : ℝ) := Nat.cast_pos.mpr (rightDeg_pos_of_adj h)
  rw [fullLinkDensity_eq, linkEdgeError_def]
  field_simp

/-- Pointwise degree-product bound `|linkEdgeError J i j| ≤ d(i) * d(j)`. -/
theorem abs_linkEdgeError_le_deg_mul {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i : L) (j : R) :
    |linkEdgeError J i j| ≤ (leftDeg J i : ℝ) * (rightDeg J j : ℝ) := by
  have hle : (#(bipEdgesBetween J (leftNeighbors J j) (rightNeighbors J i)) : ℝ) ≤
      (leftDeg J i : ℝ) * (rightDeg J j : ℝ) := by
    have h : #(bipEdgesBetween J (leftNeighbors J j) (rightNeighbors J i)) ≤
        rightDeg J j * leftDeg J i := by
      rw [rightDeg_def, leftDeg_def]
      exact card_bipEdgesBetween_le_mul J (leftNeighbors J j) (rightNeighbors J i)
    have h' := (Nat.cast_le (α := ℝ)).mpr h; push_cast at h'; linarith
  have h0 : (0 : ℝ) ≤ (#(bipEdgesBetween J (leftNeighbors J j) (rightNeighbors J i)) : ℝ) :=
    Nat.cast_nonneg _
  have hprod_nn : 0 ≤ (leftDeg J i : ℝ) * (rightDeg J j : ℝ) := by positivity
  have hrho0 := bipDensity_nonneg J
  have hterm1 : bipDensity J * (leftDeg J i : ℝ) * (rightDeg J j : ℝ) ≤
      (leftDeg J i : ℝ) * (rightDeg J j : ℝ) := by
    rw [mul_assoc]; exact mul_le_of_le_one_left hprod_nn (bipDensity_le_one J)
  have hterm0 : 0 ≤ bipDensity J * (leftDeg J i : ℝ) * (rightDeg J j : ℝ) := by positivity
  rw [linkEdgeError_def, abs_le]; exact ⟨by linarith, by linarith⟩

/-- Pointwise vertex-class bound `|linkEdgeError J i j| ≤ |L| * |R|`. -/
theorem abs_linkEdgeError_le_card_mul {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i : L) (j : R) :
    |linkEdgeError J i j| ≤ (Fintype.card L : ℝ) * (Fintype.card R : ℝ) := by
  have hmul : (leftDeg J i : ℝ) * (rightDeg J j : ℝ) ≤
      (Fintype.card L : ℝ) * (Fintype.card R : ℝ) := by
    rw [mul_comm (Fintype.card L : ℝ)]
    exact mul_le_mul (by exact_mod_cast leftDeg_le_card J i)
      (by exact_mod_cast rightDeg_le_card J j) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact (abs_linkEdgeError_le_deg_mul J i j).trans hmul

private noncomputable def xiError {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i : L) : ℝ :=
  ∑ j ∈ rightNeighbors J i, ((rightDeg J j : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card R : ℝ))

private noncomputable def etaError {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (j : R) : ℝ :=
  ∑ i ∈ leftNeighbors J j, ((leftDeg J i : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ))

private noncomputable def codegreeAdjTerm {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i : L) (j : R) : ℝ :=
  ∑ i' : L, centeredCodegree J i i' * (bipAdjInd J i' j - bipDensity J)

private lemma sum_bipEdges_eq_sum_bipAdjInd {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (f : L → R → ℝ) :
    ∑ p ∈ bipEdges J, f p.1 p.2 = ∑ i : L, ∑ j : R, bipAdjInd J i j * f i j := by
  classical
  rw [bipEdges_def, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [bipAdjInd_def]; split_ifs <;> simp

private lemma sum_commonNeighborsCount_right {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i : L) :
    ∑ i' : L, (commonNeighborsCount J i i' : ℝ) =
      ∑ j ∈ rightNeighbors J i, (rightDeg J j : ℝ) := by
  classical
  simp_rw [← sum_bipAdjInd_mul]; rw [Finset.sum_comm]
  have hrow : ∀ j : R, (∑ i' : L, bipAdjInd J i j * bipAdjInd J i' j) =
      if J.Adj (.inl i) (.inr j) then (rightDeg J j : ℝ) else 0 := fun j ↦ by
    rw [← Finset.mul_sum, sum_bipAdjInd_left, bipAdjInd_def]; split_ifs <;> simp
  simp_rw [hrow, ← Finset.sum_filter]; congr 1

private lemma sum_centeredCodegree_right {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i : L) : ∑ i' : L, centeredCodegree J i i' = xiError J i := by
  have hm : (Fintype.card L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  by_cases hR : Fintype.card R = 0
  · have : IsEmpty R := Fintype.card_eq_zero_iff.mp hR
    have hRN : rightNeighbors J i = ∅ := Finset.eq_empty_of_isEmpty _
    have hCR : ∀ i', commonNeighborsCount J i i' = 0 := fun i' ↦
      (commonNeighborsCount_eq_zero_iff J i i').mpr (Finset.eq_empty_of_isEmpty _)
    simp [centeredCodegree_def, xiError, hRN, leftDeg_def, hCR]
  · have hn : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR
    have hsum_deg : ∑ i' : L, (leftDeg J i' : ℝ) = (#(bipEdges J) : ℝ) := by
      exact_mod_cast sum_leftDeg_eq_card_bipEdges J
    have he_eq := card_bipEdges_eq_bipDensity_mul J
    simp_rw [centeredCodegree_def, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, sum_commonNeighborsCount_right, hsum_deg, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rw [xiError, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← leftDeg_def, he_eq]
    field_simp; ring

private lemma sum_centeredCodegree_left {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i' : L) :
    ∑ i : L, centeredCodegree J i i' = xiError J i' := by
  simp_rw [centeredCodegree_comm J _ i']; exact sum_centeredCodegree_right J i'

private lemma linkEdgeError_eq {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i : L) (j : R) :
    linkEdgeError J i j =
      bipDensity J * xiError J i + bipDensity J * etaError J j + codegreeAdjTerm J i j := by
  classical
  have hm : (Fintype.card L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  have hn : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨j⟩).ne'
  have he_eq := card_bipEdges_eq_bipDensity_mul J
  have hcodeg_ind : ∑ i' : L, centeredCodegree J i i' * bipAdjInd J i' j =
      ∑ i' ∈ leftNeighbors J j, centeredCodegree J i i' := by
    have hterm : ∀ i' : L, centeredCodegree J i i' * bipAdjInd J i' j =
        if J.Adj (.inl i') (.inr j) then centeredCodegree J i i' else 0 := fun i' ↦ by
      rw [bipAdjInd_def]; split_ifs <;> simp
    simp_rw [hterm, ← Finset.sum_filter]; congr 1
  have hcodeg_exp : codegreeAdjTerm J i j =
      (∑ i' ∈ leftNeighbors J j, centeredCodegree J i i') - bipDensity J * xiError J i := by
    rw [codegreeAdjTerm]
    have hexp : ∀ i' : L, centeredCodegree J i i' * (bipAdjInd J i' j - bipDensity J) =
        centeredCodegree J i i' * bipAdjInd J i' j - bipDensity J * centeredCodegree J i i' :=
      fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, hcodeg_ind, sum_centeredCodegree_right]
  have hsumC : ∑ i' ∈ leftNeighbors J j, (commonNeighborsCount J i i' : ℝ) =
      (#(bipEdgesBetween J (leftNeighbors J j) (rightNeighbors J i)) : ℝ) := by
    exact_mod_cast (card_bipEdgesBetween_fullLink_eq_sum_commonNeighborsCount J i j).symm
  have hsum_B : ∑ i' ∈ leftNeighbors J j, centeredCodegree J i i' =
      (#(bipEdgesBetween J (leftNeighbors J j) (rightNeighbors J i)) : ℝ) -
        bipDensity J * (leftDeg J i : ℝ) * (rightDeg J j : ℝ) - bipDensity J * etaError J j := by
    simp_rw [centeredCodegree_def, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, ← rightDeg_def, hsumC]
    rw [etaError, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← rightDeg_def, he_eq]
    field_simp; ring
  rw [hcodeg_exp, hsum_B, linkEdgeError_def]; ring

private lemma sum_neighbor_dev_sq_le {A B : Type*} [Fintype A] [Fintype B]
    (N : A → Finset B) (dB : B → ℕ) (dev : B → ℝ) (S : ℝ)
    (hN : ∀ a : A, #(N a) ≤ Fintype.card B) (hdB : ∀ b : B, dB b ≤ Fintype.card A)
    (hswap : ∑ a : A, ∑ b ∈ N a, dev b ^ 2 = ∑ b : B, (dB b : ℝ) * dev b ^ 2)
    (hS : ∑ b : B, dev b ^ 2 ≤ S) :
    ∑ a : A, (∑ b ∈ N a, dev b) ^ 2 ≤ (Fintype.card A : ℝ) * (Fintype.card B : ℝ) * S := by
  have hterm : ∀ a : A, (∑ b ∈ N a, dev b) ^ 2 ≤ (Fintype.card B : ℝ) * ∑ b ∈ N a, dev b ^ 2 :=
    fun a ↦ (sq_sum_le_card_mul_sum_sq (s := N a) (f := dev)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hN a)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hdeg_le : ∑ b : B, (dB b : ℝ) * dev b ^ 2 ≤ (Fintype.card A : ℝ) * S :=
    (Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (hdB b)) (sq_nonneg _)).trans
      (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg _))
  calc ∑ a : A, (∑ b ∈ N a, dev b) ^ 2
      ≤ (Fintype.card B : ℝ) * ∑ a : A, ∑ b ∈ N a, dev b ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun a _ ↦ hterm a
    _ ≤ (Fintype.card A : ℝ) * (Fintype.card B : ℝ) * S := by
        rw [hswap]; linarith [mul_le_mul_of_nonneg_left hdeg_le (Nat.cast_nonneg (α := ℝ)
          (Fintype.card B))]

private lemma sum_xiError_sq_le {L R : Type*} [Fintype L] [Fintype R] (J : SimpleGraph (L ⊕ R)) :
    ∑ i : L, (xiError J i) ^ 2 ≤
      (Fintype.card L : ℝ) * (Fintype.card R : ℝ) * rightDegreeSqError J := by
  refine sum_neighbor_dev_sq_le (rightNeighbors J) (rightDeg J)
    (fun j ↦ (rightDeg J j : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card R : ℝ))
    (rightDegreeSqError J) (fun i ↦ by rw [← leftDeg_def]; exact leftDeg_le_card J i)
    (rightDeg_le_card J) ?_ (by rw [rightDegreeSqError_def])
  rw [← sum_bipEdges_eq_sum_sum_rightNeighbors J
    (fun _ j ↦ ((rightDeg J j : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card R : ℝ)) ^ 2)]
  exact sum_bipEdges_right J
    (fun j ↦ ((rightDeg J j : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card R : ℝ)) ^ 2)

private lemma sum_etaError_sq_le {L R : Type*} [Fintype L] [Fintype R] (J : SimpleGraph (L ⊕ R)) :
    ∑ j : R, (etaError J j) ^ 2 ≤
      (Fintype.card L : ℝ) * (Fintype.card R : ℝ) * leftDegreeSqError J := by
  have h := sum_neighbor_dev_sq_le (leftNeighbors J) (leftDeg J)
    (fun i ↦ (leftDeg J i : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ))
    (leftDegreeSqError J) (fun j ↦ by rw [← rightDeg_def]; exact rightDeg_le_card J j)
    (leftDeg_le_card J) ?_ (by rw [leftDegreeSqError_def])
  · change ∑ j : R, (∑ i ∈ leftNeighbors J j,
      ((leftDeg J i : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ))) ^ 2 ≤ _
    simpa only [mul_comm (Fintype.card R : ℝ) (Fintype.card L : ℝ)] using h
  · rw [← sum_bipEdges_eq_sum_sum_leftNeighbors J
      (fun i _ ↦ ((leftDeg J i : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ)) ^ 2)]
    exact sum_bipEdges_left J
      (fun i ↦ ((leftDeg J i : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ)) ^ 2)

private lemma sum_bipAdjInd_sub_sq_le {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) :
    ∑ j : R, ∑ i : L, (bipAdjInd J i j - bipDensity J) ^ 2 ≤
      (Fintype.card L : ℝ) * (Fintype.card R : ℝ) := by
  have hexp : ∀ i : L, ∀ j : R, (bipAdjInd J i j - bipDensity J) ^ 2 =
      bipAdjInd J i j - 2 * bipDensity J * bipAdjInd J i j + (bipDensity J) ^ 2 := fun i j ↦ by
    have hsq := bipAdjInd_sq J i j
    linarith [show (bipAdjInd J i j - bipDensity J) ^ 2 =
      (bipAdjInd J i j) ^ 2 - 2 * bipDensity J * bipAdjInd J i j + (bipDensity J) ^ 2 by ring]
  have hsumA : ∑ j : R, ∑ i : L, bipAdjInd J i j = (#(bipEdges J) : ℝ) := by
    simp_rw [sum_bipAdjInd_left]; exact_mod_cast sum_rightDeg_eq_card_bipEdges J
  have hval : ∑ j : R, ∑ i : L, (bipAdjInd J i j - bipDensity J) ^ 2 =
      (#(bipEdges J) : ℝ) * (1 - bipDensity J) := by
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumA,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_bipEdges_eq_bipDensity_mul J]
    ring
  rw [hval]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [bipDensity_nonneg J])).trans
    (by exact_mod_cast card_bipEdges_le_mul J)

private lemma sum_codegreeAdjTerm_sq_le {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) :
    ∑ i : L, ∑ j : R, (codegreeAdjTerm J i j) ^ 2 ≤
      (Fintype.card L : ℝ) * (Fintype.card R : ℝ) * fourCycleError J := by
  have hcs : ∀ i : L, ∀ j : R, (codegreeAdjTerm J i j) ^ 2 ≤
      (∑ i' : L, (centeredCodegree J i i') ^ 2) *
        (∑ i' : L, (bipAdjInd J i' j - bipDensity J) ^ 2) := fun i j ↦
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i' ↦ centeredCodegree J i i') (fun i' ↦ bipAdjInd J i' j - bipDensity J)
  calc ∑ i : L, ∑ j : R, (codegreeAdjTerm J i j) ^ 2
      ≤ ∑ i : L, ∑ j : R, (∑ i' : L, (centeredCodegree J i i') ^ 2) *
          (∑ i' : L, (bipAdjInd J i' j - bipDensity J) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hcs i j
    _ = fourCycleError J * (∑ j : R, ∑ i' : L, (bipAdjInd J i' j - bipDensity J) ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← fourCycleError_def]
    _ ≤ (Fintype.card L : ℝ) * (Fintype.card R : ℝ) * fourCycleError J := by
        linarith [mul_le_mul_of_nonneg_left (sum_bipAdjInd_sub_sq_le J) (fourCycleError_nonneg J)]

/-- Sum of squared full-link edge-count errors `∑ i, ∑ j, T_{ij}^2 ≤ 186 * |L|^3 * |R|^3 * δ`. -/
theorem sum_linkEdgeError_sq_le {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) :
    ∑ i : L, ∑ j : R, (linkEdgeError J i j) ^ 2 ≤
      186 * (Fintype.card L : ℝ) ^ 3 * (Fintype.card R : ℝ) ^ 3 * logGain J := by
  have hm := card_left_pos_of_bipDensity_pos hJ; have hn := card_right_pos_of_bipDensity_pos hJ
  have he_le : (#(bipEdges J) : ℝ) ≤ (Fintype.card L : ℝ) * (Fintype.card R : ℝ) := by
    exact_mod_cast card_bipEdges_le_mul J
  have hrho1 : bipDensity J ≤ 1 := bipDensity_le_one J; have hrho0 := bipDensity_nonneg J
  have hpoint : ∀ i : L, ∀ j : R, (linkEdgeError J i j) ^ 2 ≤
      3 * (bipDensity J) ^ 2 * (xiError J i) ^ 2 +
        3 * (bipDensity J) ^ 2 * (etaError J j) ^ 2 + 3 * (codegreeAdjTerm J i j) ^ 2 := by
    intro i j; rw [linkEdgeError_eq]
    nlinarith [sq_nonneg (bipDensity J * xiError J i - bipDensity J * etaError J j),
      sq_nonneg (bipDensity J * etaError J j - codegreeAdjTerm J i j),
      sq_nonneg (codegreeAdjTerm J i j - bipDensity J * xiError J i)]
  have hsum_step : ∑ i : L, ∑ j : R, (linkEdgeError J i j) ^ 2 ≤
      3 * (bipDensity J) ^ 2 * ((Fintype.card R : ℝ) * ∑ i : L, (xiError J i) ^ 2 +
        (Fintype.card L : ℝ) * ∑ j : R, (etaError J j) ^ 2) +
      3 * ∑ i : L, ∑ j : R, (codegreeAdjTerm J i j) ^ 2 := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hpoint i j
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum] at h1
    have h2 : ∑ _i : L, ∑ j : R, 3 * (bipDensity J) ^ 2 * (etaError J j) ^ 2 =
        3 * (bipDensity J) ^ 2 * ((Fintype.card L : ℝ) * ∑ j : R, (etaError J j) ^ 2) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]; ring
    linarith
  have h1 : (Fintype.card R : ℝ) * ∑ i : L, (xiError J i) ^ 2 +
      (Fintype.card L : ℝ) * ∑ j : R, (etaError J j) ^ 2 ≤
      2 * (Fintype.card L : ℝ) ^ 2 * (Fintype.card R : ℝ) ^ 2 * (#(bipEdges J) : ℝ) *
        logGain J := by
    linarith [mul_le_mul_of_nonneg_left (sum_xiError_sq_le J) hn.le,
      mul_le_mul_of_nonneg_left (sum_etaError_sq_le J) hm.le,
      mul_le_mul_of_nonneg_left (card_mul_degreeSqError_le hJ) (mul_nonneg hm.le hn.le)]
  have hquad : 3 * (bipDensity J) ^ 2 * ((Fintype.card R : ℝ) * ∑ i : L, (xiError J i) ^ 2 +
      (Fintype.card L : ℝ) * ∑ j : R, (etaError J j) ^ 2) ≤
      6 * (Fintype.card L : ℝ) ^ 3 * (Fintype.card R : ℝ) ^ 3 * logGain J := by
    have hdelta := logGain_nonneg hJ
    have hpr : (bipDensity J) ^ 2 * (#(bipEdges J) : ℝ) ≤
        (Fintype.card L : ℝ) * (Fintype.card R : ℝ) :=
      (mul_le_mul_of_nonneg_right (by nlinarith : (bipDensity J) ^ 2 ≤ 1)
        (Nat.cast_nonneg _)).trans (by simpa using he_le)
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * (bipDensity J) ^ 2)
    calc _ ≤ 6 * (Fintype.card L : ℝ) ^ 2 * (Fintype.card R : ℝ) ^ 2 *
            ((bipDensity J) ^ 2 * (#(bipEdges J) : ℝ)) * logGain J := by linarith
      _ ≤ 6 * (Fintype.card L : ℝ) ^ 2 * (Fintype.card R : ℝ) ^ 2 *
            ((Fintype.card L : ℝ) * (Fintype.card R : ℝ)) * logGain J := by gcongr
      _ = _ := by ring
  linarith [mul_le_mul_of_nonneg_left ((sum_codegreeAdjTerm_sq_le J).trans
    (mul_le_mul_of_nonneg_left (fourCycleError_le hJ) (mul_nonneg hm.le hn.le)))
    (by norm_num : (0 : ℝ) ≤ 3)]

private lemma sum_mul_sub_avg_eq_sum_sq {ι : Type*} [Fintype ι] (d : ι → ℝ) (c : ℝ)
    (hc : ∑ x : ι, d x = (Fintype.card ι : ℝ) * c) :
    ∑ x : ι, d x * (d x - c) = ∑ x : ι, (d x - c) ^ 2 := by
  have hzero : ∑ x : ι, c * (d x - c) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hc, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, sub_self, mul_zero]
  calc ∑ x : ι, d x * (d x - c) = ∑ x : ι, d x * (d x - c) - ∑ x : ι, c * (d x - c) := by
        rw [hzero, sub_zero]
    _ = ∑ x : ι, (d x - c) ^ 2 := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private noncomputable def mixedDegError {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) : ℝ :=
  ∑ p ∈ bipEdges J, ((leftDeg J p.1 : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ)) *
    ((rightDeg J p.2 : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card R : ℝ))

private lemma mixedDegError_eq_left {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) : mixedDegError J =
      ∑ i : L, ((leftDeg J i : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ)) * xiError J i := by
  rw [mixedDegError, sum_bipEdges_eq_sum_sum_rightNeighbors J
    (fun i j ↦ ((leftDeg J i : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ)) *
      ((rightDeg J j : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card R : ℝ)))]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [xiError, Finset.mul_sum]

private lemma sum_xiError_eq {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) :
    ∑ i : L, xiError J i = rightDegreeSqError J := by
  have hn := card_right_pos_of_bipDensity_pos hJ
  have hc : ∑ j : R, (rightDeg J j : ℝ) =
      (Fintype.card R : ℝ) * ((#(bipEdges J) : ℝ) / (Fintype.card R : ℝ)) := by
    rw [mul_div_cancel₀ _ hn.ne']; exact_mod_cast sum_rightDeg_eq_card_bipEdges J
  simp_rw [xiError]
  rw [← sum_bipEdges_eq_sum_sum_rightNeighbors J
    (fun _ j ↦ (rightDeg J j : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card R : ℝ)),
    sum_bipEdges_right J (fun j ↦ (rightDeg J j : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card R : ℝ)),
    rightDegreeSqError_def]
  exact sum_mul_sub_avg_eq_sum_sq _ _ hc

private lemma sum_etaError_eq {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) :
    ∑ j : R, etaError J j = leftDegreeSqError J := by
  have hm := card_left_pos_of_bipDensity_pos hJ
  have hc : ∑ i : L, (leftDeg J i : ℝ) =
      (Fintype.card L : ℝ) * ((#(bipEdges J) : ℝ) / (Fintype.card L : ℝ)) := by
    rw [mul_div_cancel₀ _ hm.ne']; exact_mod_cast sum_leftDeg_eq_card_bipEdges J
  simp_rw [etaError]
  rw [← sum_bipEdges_eq_sum_sum_leftNeighbors J
    (fun i _ ↦ (leftDeg J i : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ)),
    sum_bipEdges_left J (fun i ↦ (leftDeg J i : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ)),
    leftDegreeSqError_def]
  exact sum_mul_sub_avg_eq_sum_sq _ _ hc

private lemma sum_bipEdges_codegreeAdjTerm {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) :
    ∑ p ∈ bipEdges J, codegreeAdjTerm J p.1 p.2 =
      fourCycleError J + bipDensity J * mixedDegError J := by
  have hm := card_left_pos_of_bipDensity_pos hJ; have hn := card_right_pos_of_bipDensity_pos hJ
  rw [sum_bipEdges_eq_sum_bipAdjInd]; simp_rw [codegreeAdjTerm, Finset.mul_sum]
  have hswap1 : ∀ i : L, (∑ j : R, ∑ i' : L,
        bipAdjInd J i j * (centeredCodegree J i i' * (bipAdjInd J i' j - bipDensity J))) =
      ∑ i' : L, centeredCodegree J i i' *
        ∑ j : R, (bipAdjInd J i j * bipAdjInd J i' j - bipDensity J * bipAdjInd J i j) := fun i ↦ by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i' _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hswap1, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_bipAdjInd_mul,
    sum_bipAdjInd_right]
  have hsplit : ∀ i i' : L, (commonNeighborsCount J i i' : ℝ) - bipDensity J * (leftDeg J i : ℝ) =
      centeredCodegree J i i' +
        bipDensity J * ((leftDeg J i' : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ)) :=
    fun i i' ↦ by rw [centeredCodegree_def, bipDensity_def]; field_simp; ring
  simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
  have hsecond : (∑ i : L, ∑ i' : L, centeredCodegree J i i' *
        (bipDensity J * ((leftDeg J i' : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ)))) =
      bipDensity J * mixedDegError J := by
    rw [Finset.sum_comm]
    have hinner : ∀ i' : L, (∑ i : L, centeredCodegree J i i' *
        (bipDensity J * ((leftDeg J i' : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ)))) =
        bipDensity J * (((leftDeg J i' : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ)) *
          xiError J i') := fun i' ↦ by rw [← Finset.sum_mul, sum_centeredCodegree_left]; ring
    simp_rw [hinner, ← Finset.mul_sum, mixedDegError_eq_left]
  simp_rw [← sq]; rw [← fourCycleError_def, hsecond]

/-- Signed edge-sum bound `∑ p ∈ bipEdges J, linkEdgeError J p.1 p.2 ≤ 65 * |L|^2 * |R|^2 * δ`. -/
theorem sum_bipEdges_linkEdgeError_le {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) :
    ∑ p ∈ bipEdges J, linkEdgeError J p.1 p.2 ≤
      65 * (Fintype.card L : ℝ) ^ 2 * (Fintype.card R : ℝ) ^ 2 * logGain J := by
  have hm := card_left_pos_of_bipDensity_pos hJ; have hn := card_right_pos_of_bipDensity_pos hJ
  have he_le : (#(bipEdges J) : ℝ) ≤ (Fintype.card L : ℝ) * (Fintype.card R : ℝ) := by
    exact_mod_cast card_bipEdges_le_mul J
  have hrho0 := bipDensity_nonneg J; have hrho1 := bipDensity_le_one J
  have hsum_xi : ∑ p ∈ bipEdges J, xiError J p.1 =
      ((#(bipEdges J) : ℝ) / (Fintype.card L : ℝ)) * rightDegreeSqError J + mixedDegError J := by
    rw [sum_bipEdges_left, mixedDegError_eq_left, ← sum_xiError_eq hJ, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum_eta : ∑ p ∈ bipEdges J, etaError J p.2 =
      ((#(bipEdges J) : ℝ) / (Fintype.card R : ℝ)) * leftDegreeSqError J + mixedDegError J := by
    rw [sum_bipEdges_right, mixedDegError, sum_bipEdges_eq_sum_sum_leftNeighbors J
      (fun i j ↦ ((leftDeg J i : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ)) *
        ((rightDeg J j : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card R : ℝ)))]
    have heta_eq : ∑ j : R, ((rightDeg J j : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card R : ℝ)) *
        etaError J j = ∑ j : R, ∑ i ∈ leftNeighbors J j,
          ((leftDeg J i : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ)) *
            ((rightDeg J j : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card R : ℝ)) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [etaError, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [← heta_eq, ← sum_etaError_eq hJ, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum_T : ∑ p ∈ bipEdges J, linkEdgeError J p.1 p.2 =
      (bipDensity J) ^ 2 * ((Fintype.card L : ℝ) * leftDegreeSqError J +
        (Fintype.card R : ℝ) * rightDegreeSqError J) +
        3 * bipDensity J * mixedDegError J + fourCycleError J := by
    rw [Finset.sum_congr rfl fun p _ ↦ linkEdgeError_eq J p.1 p.2]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum_xi, hsum_eta, sum_bipEdges_codegreeAdjTerm hJ, bipDensity_def]; field_simp; ring
  have hgamma_sq : (mixedDegError J) ^ 2 ≤ ((Fintype.card L : ℝ) * leftDegreeSqError J) *
      ((Fintype.card R : ℝ) * rightDegreeSqError J) := by
    rw [mixedDegError_eq_left]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : L ↦ (leftDeg J i : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ))
      (fun i : L ↦ xiError J i)
    rw [← leftDegreeSqError_def] at hcs
    linarith [hcs.trans (mul_le_mul_of_nonneg_left (sum_xiError_sq_le J)
      (leftDegreeSqError_nonneg J))]
  have hgamma_abs : mixedDegError J ≤ ((Fintype.card L : ℝ) * leftDegreeSqError J +
      (Fintype.card R : ℝ) * rightDegreeSqError J) / 2 :=
    le_of_sq_le_sq (hgamma_sq.trans (by
      nlinarith [sq_nonneg ((Fintype.card L : ℝ) * leftDegreeSqError J -
        (Fintype.card R : ℝ) * rightDegreeSqError J)]))
      (div_nonneg (add_nonneg (mul_nonneg hm.le (leftDegreeSqError_nonneg J))
        (mul_nonneg hn.le (rightDegreeSqError_nonneg J))) zero_le_two)
  have hdeg := card_mul_degreeSqError_le hJ; have hdelta_nn := logGain_nonneg hJ
  have hpr : (Fintype.card L : ℝ) * (Fintype.card R : ℝ) * (#(bipEdges J) : ℝ) ≤
      (Fintype.card L : ℝ) ^ 2 * (Fintype.card R : ℝ) ^ 2 := by nlinarith [mul_nonneg hm.le hn.le]
  have hterm1 : (bipDensity J) ^ 2 * ((Fintype.card L : ℝ) * leftDegreeSqError J +
      (Fintype.card R : ℝ) * rightDegreeSqError J) ≤
      2 * (Fintype.card L : ℝ) ^ 2 * (Fintype.card R : ℝ) ^ 2 * logGain J := by
    have h1 := mul_le_mul (by nlinarith : (bipDensity J) ^ 2 ≤ 1) hdeg
      (add_nonneg (mul_nonneg hm.le (leftDegreeSqError_nonneg J))
        (mul_nonneg hn.le (rightDegreeSqError_nonneg J))) zero_le_one
    linarith [mul_le_mul_of_nonneg_right (by linarith :
      2 * (Fintype.card L : ℝ) * (Fintype.card R : ℝ) * (#(bipEdges J) : ℝ) ≤
        2 * (Fintype.card L : ℝ) ^ 2 * (Fintype.card R : ℝ) ^ 2) hdelta_nn]
  have hterm2 : 3 * bipDensity J * mixedDegError J ≤
      3 * (Fintype.card L : ℝ) ^ 2 * (Fintype.card R : ℝ) ^ 2 * logGain J := by
    have h1 := mul_le_mul_of_nonneg_left (by linarith : mixedDegError J ≤
      (Fintype.card L : ℝ) * (Fintype.card R : ℝ) * (#(bipEdges J) : ℝ) * logGain J)
      (by positivity : 0 ≤ 3 * bipDensity J)
    linarith [mul_le_mul (by linarith : 3 * bipDensity J ≤ 3)
      (mul_le_mul_of_nonneg_right hpr hdelta_nn) (by positivity) (by norm_num)]
  linarith [fourCycleError_le hJ]

end LinkEdgeErrors

/-! ### 4. Link Density Stability -/

section LinkStability

private noncomputable def badEdges {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) : Finset (L × R) := by
  classical
  exact (bipEdges J).filter fun p ↦
    (leftDeg J p.1 : ℝ) < (#(bipEdges J) : ℝ) / (2 * (Fintype.card L : ℝ)) ∨
      (rightDeg J p.2 : ℝ) < (#(bipEdges J) : ℝ) / (2 * (Fintype.card R : ℝ))

private noncomputable def goodEdges {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) : Finset (L × R) := by
  classical
  exact (bipEdges J).filter fun p ↦
    ¬ ((leftDeg J p.1 : ℝ) < (#(bipEdges J) : ℝ) / (2 * (Fintype.card L : ℝ)) ∨
      (rightDeg J p.2 : ℝ) < (#(bipEdges J) : ℝ) / (2 * (Fintype.card R : ℝ)))

private lemma badEdges_subset {L R : Type*} [Fintype L] [Fintype R] (J : SimpleGraph (L ⊕ R)) :
    badEdges J ⊆ bipEdges J := by
  classical exact Finset.filter_subset _ _

private lemma sum_badEdges_add_goodEdges {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (f : L × R → ℝ) :
    (∑ p ∈ badEdges J, f p) + (∑ p ∈ goodEdges J, f p) = ∑ p ∈ bipEdges J, f p := by
  classical
  rw [badEdges, goodEdges]
  exact Finset.sum_filter_add_sum_filter_not _ _ _

private lemma sum_deg_lt_half_avg_le {ι : Type*} [Fintype ι] (d : ι → ℕ)
    (e m S : ℝ) (he : 0 < e) (hm : 0 < m) (hsq : ∑ x : ι, ((d x : ℝ) - e / m) ^ 2 ≤ S) :
    ∑ x ∈ Finset.univ.filter (fun x : ι ↦ (d x : ℝ) < e / (2 * m)), (d x : ℝ) ≤
      2 * m * S / e := by
  let B : Finset ι := Finset.univ.filter fun x : ι ↦ (d x : ℝ) < e / (2 * m)
  have havg2 : 0 < e / (2 * m) := by positivity
  have hdeg_le : ∑ x ∈ B, (d x : ℝ) ≤ (#B : ℝ) * (e / (2 * m)) :=
    (Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2.le).trans (by simp [nsmul_eq_mul])
  have hsq_ge : (#B : ℝ) * (e / (2 * m)) ^ 2 ≤ S := by
    have hsub : ∑ x ∈ B, ((d x : ℝ) - e / m) ^ 2 ≤ S :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ sq_nonneg _).trans hsq
    have hterm : ∑ _x ∈ B, (e / (2 * m)) ^ 2 ≤ ∑ x ∈ B, ((d x : ℝ) - e / m) ^ 2 :=
      Finset.sum_le_sum fun x hx ↦ by
        have hlt := (Finset.mem_filter.mp hx).2
        nlinarith [Nat.cast_nonneg (α := ℝ) (d x), show e / m = 2 * (e / (2 * m)) by ring]
    simp only [Finset.sum_const, nsmul_eq_mul] at hterm; linarith
  have hmul : (∑ x ∈ B, (d x : ℝ)) * (e / (2 * m)) ≤ S :=
    (mul_le_mul_of_nonneg_right hdeg_le havg2.le).trans (by nlinarith)
  exact ((le_div_iff₀ havg2).mpr hmul).trans_eq (by field_simp)

private lemma card_badEdges_le {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) :
    (#(badEdges J) : ℝ) ≤ 4 * (Fintype.card L : ℝ) * (Fintype.card R : ℝ) * logGain J := by
  classical
  have he := card_bipEdges_pos_of_bipDensity_pos hJ
  have hm := card_left_pos_of_bipDensity_pos hJ; have hn := card_right_pos_of_bipDensity_pos hJ
  let Lbad := Finset.univ.filter fun i : L ↦
    (leftDeg J i : ℝ) < (#(bipEdges J) : ℝ) / (2 * (Fintype.card L : ℝ))
  let Rbad := Finset.univ.filter fun j : R ↦
    (rightDeg J j : ℝ) < (#(bipEdges J) : ℝ) / (2 * (Fintype.card R : ℝ))
  have hsum_bad : (#(badEdges J) : ℝ) ≤
      (∑ i ∈ Lbad, (leftDeg J i : ℝ)) + (∑ j ∈ Rbad, (rightDeg J j : ℝ)) := by
    have h2 : (#(badEdges J) : ℝ) ≤ ∑ p ∈ bipEdges J,
        ((if p.1 ∈ Lbad then (1 : ℝ) else 0) + (if p.2 ∈ Rbad then (1 : ℝ) else 0)) := by
      have h1 : (#(badEdges J) : ℝ) = ∑ _p ∈ badEdges J, (1 : ℝ) := by simp
      rw [h1]
      refine (Finset.sum_le_sum fun p hp ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (badEdges_subset J) fun _ _ _ ↦ by positivity)
      rcases (Finset.mem_filter.mp hp).2 with hL | hR
      · have hmem : p.1 ∈ Lbad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩
        simp [hmem]; split_ifs <;> norm_num
      · have hmem : p.2 ∈ Rbad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩
        simp [hmem]; split_ifs <;> norm_num
    rw [Finset.sum_add_distrib, sum_bipEdges_left J (fun i ↦ if i ∈ Lbad then (1 : ℝ) else 0),
      sum_bipEdges_right J (fun j ↦ if j ∈ Rbad then (1 : ℝ) else 0)] at h2
    have hL_eq : ∑ i : L, (leftDeg J i : ℝ) * (if i ∈ Lbad then (1 : ℝ) else 0) =
        ∑ i ∈ Lbad, (leftDeg J i : ℝ) := by
      simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]; congr 1; ext i; simp
    have hR_eq : ∑ j : R, (rightDeg J j : ℝ) * (if j ∈ Rbad then (1 : ℝ) else 0) =
        ∑ j ∈ Rbad, (rightDeg J j : ℝ) := by
      simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]; congr 1; ext j; simp
    linarith
  have hL_b := sum_deg_lt_half_avg_le (leftDeg J) (#(bipEdges J) : ℝ) (Fintype.card L : ℝ)
    (leftDegreeSqError J) he hm (by rw [leftDegreeSqError_def])
  have hR_b := sum_deg_lt_half_avg_le (rightDeg J) (#(bipEdges J) : ℝ) (Fintype.card R : ℝ)
    (rightDegreeSqError J) he hn (by rw [rightDegreeSqError_def])
  have hdiv : 2 * ((Fintype.card L : ℝ) * leftDegreeSqError J +
      (Fintype.card R : ℝ) * rightDegreeSqError J) / (#(bipEdges J) : ℝ) ≤
      4 * (Fintype.card L : ℝ) * (Fintype.card R : ℝ) * logGain J := by
    rw [div_le_iff₀ he]; linarith [card_mul_degreeSqError_le hJ]
  linarith [show 2 * (Fintype.card L : ℝ) * leftDegreeSqError J / (#(bipEdges J) : ℝ) +
    2 * (Fintype.card R : ℝ) * rightDegreeSqError J / (#(bipEdges J) : ℝ) =
    2 * ((Fintype.card L : ℝ) * leftDegreeSqError J +
      (Fintype.card R : ℝ) * rightDegreeSqError J) / (#(bipEdges J) : ℝ) by ring]

private lemma edgeExpectation_le_of_sum_le {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) (f : L → R → ℝ) (C : ℝ)
    (hf : ∑ p ∈ bipEdges J, f p.1 p.2 ≤
      C * (bipDensity J) ^ (-4 : ℤ) * (Fintype.card L : ℝ) * (Fintype.card R : ℝ) * logGain J) :
    edgeExpectation J f ≤ C * (bipDensity J) ^ (-5 : ℤ) * logGain J := by
  have he := card_bipEdges_pos_of_bipDensity_pos hJ
  rw [edgeExpectation_def, div_le_iff₀ he, card_bipEdges_eq_bipDensity_mul J]
  rw [show (-4 : ℤ) = -(4 : ℕ) from rfl, zpow_neg, zpow_natCast] at hf
  rw [show (-5 : ℤ) = -(5 : ℕ) from rfl, zpow_neg, zpow_natCast]
  linarith [show C * ((bipDensity J) ^ 5)⁻¹ * logGain J *
      (bipDensity J * (Fintype.card L : ℝ) * (Fintype.card R : ℝ)) =
      C * ((bipDensity J) ^ 4)⁻¹ * (Fintype.card L : ℝ) * (Fintype.card R : ℝ) * logGain J by
    field_simp [hJ.ne']]

private lemma deg_prod_ge_of_mem_goodEdges {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) {p : L × R} (hp : p ∈ goodEdges J) :
    (bipDensity J) ^ 2 * (Fintype.card L : ℝ) * (Fintype.card R : ℝ) / 4 ≤
      (leftDeg J p.1 : ℝ) * (rightDeg J p.2 : ℝ) := by
  classical
  have hm := card_left_pos_of_bipDensity_pos hJ; have hn := card_right_pos_of_bipDensity_pos hJ
  have hnot := (Finset.mem_filter.mp hp).2; push Not at hnot
  have he_eq := card_bipEdges_eq_bipDensity_mul J
  have hd1 : bipDensity J * (Fintype.card R : ℝ) / 2 ≤ (leftDeg J p.1 : ℝ) := by
    have h1 := hnot.1; rw [he_eq] at h1
    linarith [show bipDensity J * (Fintype.card L : ℝ) * (Fintype.card R : ℝ) /
      (2 * (Fintype.card L : ℝ)) = bipDensity J * (Fintype.card R : ℝ) / 2 by field_simp]
  have hd2 : bipDensity J * (Fintype.card L : ℝ) / 2 ≤ (rightDeg J p.2 : ℝ) := by
    have h2 := hnot.2; rw [he_eq] at h2
    linarith [show bipDensity J * (Fintype.card L : ℝ) * (Fintype.card R : ℝ) /
      (2 * (Fintype.card R : ℝ)) = bipDensity J * (Fintype.card L : ℝ) / 2 by field_simp]
  linarith [mul_le_mul hd1 hd2 (by positivity) (Nat.cast_nonneg _),
    show (bipDensity J * (Fintype.card R : ℝ) / 2) * (bipDensity J * (Fintype.card L : ℝ) / 2) =
      (bipDensity J) ^ 2 * (Fintype.card L : ℝ) * (Fintype.card R : ℝ) / 4 by ring]

/-- Quantitative second-moment link-density stability bound with constant `2980`. -/
theorem edgeExpectation_fullLinkDensity_sub_sq_le_2980 {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) :
    edgeExpectation J (fun i j ↦ (fullLinkDensity J i j - bipDensity J) ^ 2) ≤
      2980 * (bipDensity J) ^ (-5 : ℤ) * logGain J := by
  classical
  have hm := card_left_pos_of_bipDensity_pos hJ
  have hn := card_right_pos_of_bipDensity_pos hJ
  have hz4' : (bipDensity J) ^ (-4 : ℤ) = ((bipDensity J) ^ 4)⁻¹ := by
    rw [show (-4 : ℤ) = -(4 : ℕ) from rfl, zpow_neg, zpow_natCast]
  have hz4 : 1 ≤ (bipDensity J) ^ (-4 : ℤ) := by
    rw [hz4']; exact (one_le_inv₀ (pow_pos hJ 4)).mpr (pow_le_one₀ hJ.le (bipDensity_le_one J))
  have hsplit := sum_badEdges_add_goodEdges J
    (fun p ↦ (fullLinkDensity J p.1 p.2 - bipDensity J) ^ 2)
  have hbad_sum : ∑ p ∈ badEdges J, (fullLinkDensity J p.1 p.2 - bipDensity J) ^ 2 ≤
      4 * (Fintype.card L : ℝ) * (Fintype.card R : ℝ) * logGain J := by
    have h1 : ∑ p ∈ badEdges J, (fullLinkDensity J p.1 p.2 - bipDensity J) ^ 2 ≤
        ∑ _p ∈ badEdges J, (1 : ℝ) := Finset.sum_le_sum fun p _ ↦ by
      have hq0 := fullLinkDensity_nonneg J p.1 p.2; have hq1 := fullLinkDensity_le_one J p.1 p.2
      nlinarith [bipDensity_nonneg J, bipDensity_le_one J]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    exact h1.trans (card_badEdges_le hJ)
  let D0 : ℝ := (bipDensity J) ^ 2 * (Fintype.card L : ℝ) * (Fintype.card R : ℝ) / 4
  have hD0_pos : 0 < D0 := by positivity
  have hgood_sum : ∑ p ∈ goodEdges J, (fullLinkDensity J p.1 p.2 - bipDensity J) ^ 2 ≤
      2976 * (bipDensity J) ^ (-4 : ℤ) * (Fintype.card L : ℝ) * (Fintype.card R : ℝ) *
        logGain J := by
    have hterm : ∀ p ∈ goodEdges J,
        (fullLinkDensity J p.1 p.2 - bipDensity J) ^ 2 ≤ (linkEdgeError J p.1 p.2) ^ 2 / D0 ^ 2 :=
      fun p hp ↦ by
        have hadj := (mem_bipEdges_iff J p).mp (Finset.mem_filter.mp hp).1
        rw [fullLinkDensity_sub_bipDensity_eq hadj, div_pow]
        have hd_ge := deg_prod_ge_of_mem_goodEdges hJ hp
        have hd_sq : D0 ^ 2 ≤ ((leftDeg J p.1 : ℝ) * (rightDeg J p.2 : ℝ)) ^ 2 := by
          dsimp [D0] at hd_ge ⊢; exact pow_le_pow_left₀ (by positivity) hd_ge 2
        exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hD0_pos) hd_sq
    have hsum_univ : ∑ p ∈ goodEdges J, (linkEdgeError J p.1 p.2) ^ 2 / D0 ^ 2 ≤
        (∑ i : L, ∑ j : R, (linkEdgeError J i j) ^ 2) / D0 ^ 2 := by
      rw [← Finset.sum_div,
        ← Fintype.sum_prod_type (f := fun p : L × R ↦ (linkEdgeError J p.1 p.2) ^ 2)]
      exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _)
        (sq_nonneg _)
    have hdiv_T := div_le_div_of_nonneg_right (sum_linkEdgeError_sq_le hJ) (sq_nonneg D0)
    have heq : (186 * (Fintype.card L : ℝ) ^ 3 * (Fintype.card R : ℝ) ^ 3 * logGain J) / D0 ^ 2 =
        2976 * (bipDensity J) ^ (-4 : ℤ) * (Fintype.card L : ℝ) * (Fintype.card R : ℝ) *
          logGain J := by rw [hz4']; dsimp [D0]; field_simp; ring
    exact (Finset.sum_le_sum hterm).trans (hsum_univ.trans (by linarith))
  refine edgeExpectation_le_of_sum_le hJ _ 2980 ?_
  have hbad' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz4
    (by norm_num : (0 : ℝ) ≤ 4)) (mul_nonneg (mul_nonneg hm.le hn.le) (logGain_nonneg hJ))
  linarith

/-- Quantitative first-moment link-density stability upper bound with constant `185`. -/
theorem edgeExpectation_fullLinkDensity_sub_le_185 {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) :
    edgeExpectation J (fun i j ↦ fullLinkDensity J i j - bipDensity J) ≤
      185 * (bipDensity J) ^ (-5 : ℤ) * logGain J := by
  classical
  have hm := card_left_pos_of_bipDensity_pos hJ; have hn := card_right_pos_of_bipDensity_pos hJ
  have hrho1 : bipDensity J ≤ 1 := bipDensity_le_one J; have hdelta := logGain_nonneg hJ
  have hz4' : (bipDensity J) ^ (-4 : ℤ) = ((bipDensity J) ^ 4)⁻¹ := by
    rw [show (-4 : ℤ) = -(4 : ℕ) from rfl, zpow_neg, zpow_natCast]
  have hz2' : (bipDensity J) ^ (-2 : ℤ) = ((bipDensity J) ^ 2)⁻¹ := by
    rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast]
  have h1_le_z4 : 1 ≤ (bipDensity J) ^ (-4 : ℤ) := by
    rw [hz4']; exact (one_le_inv₀ (pow_pos hJ 4)).mpr (pow_le_one₀ hJ.le hrho1)
  have hz2_le_z4 : (bipDensity J) ^ (-2 : ℤ) ≤ (bipDensity J) ^ (-4 : ℤ) := by
    have hrho2 : (bipDensity J) ^ 2 ≤ 1 := by nlinarith
    rw [hz2', hz4']; exact inv_anti₀ (pow_pos hJ 4) (by nlinarith [sq_nonneg (bipDensity J)])
  have hsplit := sum_badEdges_add_goodEdges J (fun p ↦ fullLinkDensity J p.1 p.2 - bipDensity J)
  have hbad_sum : ∑ p ∈ badEdges J, (fullLinkDensity J p.1 p.2 - bipDensity J) ≤
      4 * (Fintype.card L : ℝ) * (Fintype.card R : ℝ) * logGain J := by
    have h1 : ∑ p ∈ badEdges J, (fullLinkDensity J p.1 p.2 - bipDensity J) ≤
        ∑ _p ∈ badEdges J, (1 : ℝ) := Finset.sum_le_sum fun p _ ↦ by
      linarith [fullLinkDensity_le_one J p.1 p.2, bipDensity_nonneg J]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1; exact h1.trans (card_badEdges_le hJ)
  let M0 : ℝ := (bipDensity J) ^ 2 * (Fintype.card L : ℝ) * (Fintype.card R : ℝ)
  have hM0_pos : 0 < M0 := by positivity
  have hgood_split : ∑ p ∈ goodEdges J, (fullLinkDensity J p.1 p.2 - bipDensity J) =
      (∑ p ∈ goodEdges J, linkEdgeError J p.1 p.2) / M0 +
        ∑ p ∈ goodEdges J, linkEdgeError J p.1 p.2 *
          (1 / ((leftDeg J p.1 : ℝ) * (rightDeg J p.2 : ℝ)) - 1 / M0) := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [fullLinkDensity_sub_bipDensity_eq ((mem_bipEdges_iff J p).mp (Finset.mem_filter.mp hp).1)]
    ring
  have hmain_T : (∑ p ∈ goodEdges J, linkEdgeError J p.1 p.2) / M0 ≤
      69 * (bipDensity J) ^ (-2 : ℤ) * (Fintype.card L : ℝ) * (Fintype.card R : ℝ) *
        logGain J := by
    have hsdiff := eq_sub_of_add_eq'
      (sum_badEdges_add_goodEdges J (fun p ↦ linkEdgeError J p.1 p.2))
    have hneg_bad : -(∑ p ∈ badEdges J, linkEdgeError J p.1 p.2) ≤
        4 * (Fintype.card L : ℝ) ^ 2 * (Fintype.card R : ℝ) ^ 2 * logGain J := by
      have h1 : ∑ p ∈ badEdges J, (-linkEdgeError J p.1 p.2) ≤
          ∑ _p ∈ badEdges J, (Fintype.card L : ℝ) * (Fintype.card R : ℝ) :=
        Finset.sum_le_sum fun p _ ↦ (neg_le_abs _).trans (abs_linkEdgeError_le_card_mul J p.1 p.2)
      rw [Finset.sum_neg_distrib, Finset.sum_const, nsmul_eq_mul] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_right (card_badEdges_le hJ) (by positivity)).trans_eq
        (by ring))
    have hnum := add_le_add (sum_bipEdges_linkEdgeError_le hJ) hneg_bad
    have hdiv := div_le_div_of_nonneg_right (by linarith :
      ∑ p ∈ goodEdges J, linkEdgeError J p.1 p.2 ≤
        69 * (Fintype.card L : ℝ) ^ 2 * (Fintype.card R : ℝ) ^ 2 * logGain J) hM0_pos.le
    linarith [show (69 * (Fintype.card L : ℝ) ^ 2 * (Fintype.card R : ℝ) ^ 2 * logGain J) / M0 =
      69 * (bipDensity J) ^ (-2 : ℤ) * (Fintype.card L : ℝ) * (Fintype.card R : ℝ) * logGain J by
        rw [hz2']; dsimp [M0]; field_simp]
  have hrem_T : ∑ p ∈ goodEdges J, linkEdgeError J p.1 p.2 *
        (1 / ((leftDeg J p.1 : ℝ) * (rightDeg J p.2 : ℝ)) - 1 / M0) ≤
      112 * (bipDensity J) ^ (-4 : ℤ) * (Fintype.card L : ℝ) * (Fintype.card R : ℝ) *
        logGain J := by
    let err : L × R → ℝ := fun p ↦
      (Fintype.card L : ℝ) * |(leftDeg J p.1 : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ)| +
        (Fintype.card R : ℝ) * |(rightDeg J p.2 : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card R : ℝ)|
    have hpoint : ∀ p ∈ goodEdges J, linkEdgeError J p.1 p.2 *
          (1 / ((leftDeg J p.1 : ℝ) * (rightDeg J p.2 : ℝ)) - 1 / M0) ≤
        (4 / M0 ^ 2) * (|linkEdgeError J p.1 p.2| * err p) := fun p hp ↦ by
      have hd_ge := deg_prod_ge_of_mem_goodEdges hJ hp
      have hd_pos : 0 < (leftDeg J p.1 : ℝ) * (rightDeg J p.2 : ℝ) :=
        (by positivity : 0 < M0 / 4).trans_le hd_ge
      have he_eq := card_bipEdges_eq_bipDensity_mul J
      have hrho_n : bipDensity J * (Fintype.card R : ℝ) =
          (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ) := by rw [he_eq]; field_simp
      have hrho_m : bipDensity J * (Fintype.card L : ℝ) =
          (#(bipEdges J) : ℝ) / (Fintype.card R : ℝ) := by rw [he_eq]; field_simp
      have hnum_abs : |M0 - (leftDeg J p.1 : ℝ) * (rightDeg J p.2 : ℝ)| ≤ err p := by
        rw [show M0 - (leftDeg J p.1 : ℝ) * (rightDeg J p.2 : ℝ) =
            (bipDensity J * (Fintype.card L : ℝ)) *
              (bipDensity J * (Fintype.card R : ℝ) - (leftDeg J p.1 : ℝ)) +
            (leftDeg J p.1 : ℝ) * (bipDensity J * (Fintype.card L : ℝ) - (rightDeg J p.2 : ℝ)) by
          dsimp [M0]; ring]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_pos (mul_pos hJ hm), ← hrho_n, abs_sub_comm]
          exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
        · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), ← hrho_m, abs_sub_comm]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast leftDeg_le_card J p.1) (abs_nonneg _)
      have hinv_diff :
          |1 / ((leftDeg J p.1 : ℝ) * (rightDeg J p.2 : ℝ)) - 1 / M0| ≤ (4 / M0 ^ 2) * err p := by
        rw [show 1 / ((leftDeg J p.1 : ℝ) * (rightDeg J p.2 : ℝ)) - 1 / M0 =
            (M0 - (leftDeg J p.1 : ℝ) * (rightDeg J p.2 : ℝ)) /
              ((leftDeg J p.1 : ℝ) * (rightDeg J p.2 : ℝ) * M0) by
          rw [div_sub_div _ _ hd_pos.ne' hM0_pos.ne']; ring,
          abs_div, abs_of_pos (mul_pos hd_pos hM0_pos)]
        have hden : M0 ^ 2 / 4 ≤ (leftDeg J p.1 : ℝ) * (rightDeg J p.2 : ℝ) * M0 := by nlinarith
        exact (div_le_div₀ (by dsimp [err]; positivity) hnum_abs (by positivity) hden).trans_eq
          (by ring)
      calc linkEdgeError J p.1 p.2 *
              (1 / ((leftDeg J p.1 : ℝ) * (rightDeg J p.2 : ℝ)) - 1 / M0)
          ≤ |linkEdgeError J p.1 p.2| *
              |1 / ((leftDeg J p.1 : ℝ) * (rightDeg J p.2 : ℝ)) - 1 / M0| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ _ := by
            linarith [mul_le_mul_of_nonneg_left hinv_diff (abs_nonneg (linkEdgeError J p.1 p.2))]
    have herr_sq : ∑ p : L × R, (err p) ^ 2 ≤
        4 * (Fintype.card L : ℝ) ^ 3 * (Fintype.card R : ℝ) ^ 3 * logGain J := by
      have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ show (err p) ^ 2 ≤
          2 * (Fintype.card L : ℝ) ^ 2 *
            ((leftDeg J p.1 : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ)) ^ 2 +
          2 * (Fintype.card R : ℝ) ^ 2 *
            ((rightDeg J p.2 : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card R : ℝ)) ^ 2 by
        dsimp [err]
        have hsq := sq_abs ((leftDeg J p.1 : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ))
        have hsq' := sq_abs ((rightDeg J p.2 : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card R : ℝ))
        nlinarith [sq_nonneg ((Fintype.card L : ℝ) *
          |(leftDeg J p.1 : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ)| -
          (Fintype.card R : ℝ) *
            |(rightDeg J p.2 : ℝ) - (#(bipEdges J) : ℝ) / (Fintype.card R : ℝ)|)]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hsum
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum] at hsum
      rw [← leftDegreeSqError_def, ← rightDegreeSqError_def] at hsum
      have he_le : (#(bipEdges J) : ℝ) ≤ (Fintype.card L : ℝ) * (Fintype.card R : ℝ) := by
        exact_mod_cast card_bipEdges_le_mul J
      have h1 := mul_le_mul_of_nonneg_left (card_mul_degreeSqError_le hJ) (by positivity :
        0 ≤ 2 * (Fintype.card L : ℝ) * (Fintype.card R : ℝ))
      have hpr : (Fintype.card L : ℝ) * (Fintype.card R : ℝ) * (#(bipEdges J) : ℝ) ≤
          (Fintype.card L : ℝ) ^ 2 * (Fintype.card R : ℝ) ^ 2 := by
        nlinarith [mul_nonneg hm.le hn.le]
      rw [Fintype.sum_prod_type]
      calc ∑ i : L, ∑ j : R, (err (i, j)) ^ 2
          ≤ 4 * (Fintype.card L : ℝ) * (Fintype.card R : ℝ) *
              ((Fintype.card L : ℝ) * (Fintype.card R : ℝ) * (#(bipEdges J) : ℝ)) * logGain J := by
            linarith
        _ ≤ 4 * (Fintype.card L : ℝ) * (Fintype.card R : ℝ) *
              ((Fintype.card L : ℝ) ^ 2 * (Fintype.card R : ℝ) ^ 2) * logGain J := by gcongr
        _ = _ := by ring
    have hcs_sum : ∑ p : L × R, |linkEdgeError J p.1 p.2| * err p ≤
        28 * (Fintype.card L : ℝ) ^ 3 * (Fintype.card R : ℝ) ^ 3 * logGain J := by
      have hT_sq : ∑ p : L × R, |linkEdgeError J p.1 p.2| ^ 2 ≤
          186 * (Fintype.card L : ℝ) ^ 3 * (Fintype.card R : ℝ) ^ 3 * logGain J := by
        simp_rw [sq_abs, Fintype.sum_prod_type]; exact sum_linkEdgeError_sq_le hJ
      have hprod := (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (L × R))
        (fun p ↦ |linkEdgeError J p.1 p.2|) err).trans
        (mul_le_mul hT_sq herr_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
      have h744 : (186 * (Fintype.card L : ℝ) ^ 3 * (Fintype.card R : ℝ) ^ 3 * logGain J) *
          (4 * (Fintype.card L : ℝ) ^ 3 * (Fintype.card R : ℝ) ^ 3 * logGain J) ≤
          (28 * (Fintype.card L : ℝ) ^ 3 * (Fintype.card R : ℝ) ^ 3 * logGain J) ^ 2 := by
        nlinarith [sq_nonneg ((Fintype.card L : ℝ) ^ 3 * (Fintype.card R : ℝ) ^ 3 * logGain J)]
      exact le_of_sq_le_sq (hprod.trans h744) (by positivity)
    calc ∑ p ∈ goodEdges J, linkEdgeError J p.1 p.2 *
            (1 / ((leftDeg J p.1 : ℝ) * (rightDeg J p.2 : ℝ)) - 1 / M0)
        ≤ ∑ p ∈ goodEdges J, (4 / M0 ^ 2) * (|linkEdgeError J p.1 p.2| * err p) :=
          Finset.sum_le_sum hpoint
      _ ≤ ∑ p : L × R, (4 / M0 ^ 2) * (|linkEdgeError J p.1 p.2| * err p) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
            mul_nonneg (by positivity) (mul_nonneg (abs_nonneg _) (by dsimp [err]; positivity))
      _ ≤ (4 / M0 ^ 2) * (28 * (Fintype.card L : ℝ) ^ 3 * (Fintype.card R : ℝ) ^ 3 *
            logGain J) := by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hcs_sum (by positivity)
      _ = _ := by rw [hz4']; dsimp [M0]; field_simp; ring
  refine edgeExpectation_le_of_sum_le hJ _ 185 ?_
  have hmn_delta : 0 ≤ (Fintype.card L : ℝ) * (Fintype.card R : ℝ) * logGain J :=
    mul_nonneg (mul_nonneg hm.le hn.le) hdelta
  have hbad' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1_le_z4
    (by norm_num : (0 : ℝ) ≤ 4)) hmn_delta
  have hmain' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz2_le_z4
    (by norm_num : (0 : ℝ) ≤ 69)) hmn_delta
  linarith

/-- First-moment nonnegativity `0 ≤ edgeExpectation J (fun i j ↦ fullLinkDensity J i j - ρ)`. -/
theorem edgeExpectation_fullLinkDensity_sub_nonneg {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) :
    0 ≤ edgeExpectation J (fun i j ↦ fullLinkDensity J i j - bipDensity J) := by
  have hne := bipEdges_nonempty_of_bipDensity_pos hJ
  have hqpos : ∀ p ∈ bipEdges J, 0 < fullLinkDensity J p.1 p.2 := fun p hp ↦
    fullLinkDensity_pos_of_adj ((mem_bipEdges_iff J p).mp hp)
  have hjensen := avg_log_le_log_avg hne hqpos
  change edgeExpectation J (fun i j ↦ Real.log (fullLinkDensity J i j)) ≤
    Real.log (edgeExpectation J (fun i j ↦ fullLinkDensity J i j)) at hjensen
  have hlog_eq := edgeExpectation_log_fullLinkDensity hJ
  have hdelta := logGain_nonneg hJ
  have hexp_pos : 0 < edgeExpectation J (fun i j ↦ fullLinkDensity J i j) := by
    rw [edgeExpectation_def]
    exact div_pos (Finset.sum_pos hqpos hne) (card_bipEdges_pos_of_bipDensity_pos hJ)
  have hle : bipDensity J ≤ edgeExpectation J (fun i j ↦ fullLinkDensity J i j) :=
    (Real.log_le_log_iff hJ hexp_pos).mp (by linarith)
  rw [edgeExpectation_sub, edgeExpectation_const hne]; linarith

/-- First-moment stability upper bound with Paper constant `10^4` in `zpow` form. -/
theorem edgeExpectation_fullLinkDensity_sub_le {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) :
    edgeExpectation J (fun i j ↦ fullLinkDensity J i j - bipDensity J) ≤
      (10 : ℝ) ^ 4 * (bipDensity J) ^ (-5 : ℤ) * logGain J := by
  nlinarith [edgeExpectation_fullLinkDensity_sub_le_185 hJ,
    mul_nonneg (zpow_nonneg hJ.le (-5 : ℤ)) (logGain_nonneg hJ)]

/-- First-moment stability upper bound in division form `10^4 * logGain J / (bipDensity J) ^ 5`. -/
theorem edgeExpectation_fullLinkDensity_sub_le_div {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) :
    edgeExpectation J (fun i j ↦ fullLinkDensity J i j - bipDensity J) ≤
      (10 : ℝ) ^ 4 * logGain J / (bipDensity J) ^ 5 := by
  have h := edgeExpectation_fullLinkDensity_sub_le hJ
  rw [show (-5 : ℤ) = -(5 : ℕ) from rfl, zpow_neg, zpow_natCast] at h
  linarith [show (10 : ℝ) ^ 4 * ((bipDensity J) ^ 5)⁻¹ * logGain J =
    (10 : ℝ) ^ 4 * logGain J / (bipDensity J) ^ 5 by ring]

/-- Second-moment stability upper bound with Paper constant `10^4` in `zpow` form. -/
theorem edgeExpectation_fullLinkDensity_sub_sq_le {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) :
    edgeExpectation J (fun i j ↦ (fullLinkDensity J i j - bipDensity J) ^ 2) ≤
      (10 : ℝ) ^ 4 * (bipDensity J) ^ (-5 : ℤ) * logGain J := by
  nlinarith [edgeExpectation_fullLinkDensity_sub_sq_le_2980 hJ,
    mul_nonneg (zpow_nonneg hJ.le (-5 : ℤ)) (logGain_nonneg hJ)]

/-- Second-moment stability upper bound in division form `10^4 * logGain J / (bipDensity J) ^ 5`. -/
theorem edgeExpectation_fullLinkDensity_sub_sq_le_div {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) :
    edgeExpectation J (fun i j ↦ (fullLinkDensity J i j - bipDensity J) ^ 2) ≤
      (10 : ℝ) ^ 4 * logGain J / (bipDensity J) ^ 5 := by
  have h := edgeExpectation_fullLinkDensity_sub_sq_le hJ
  rw [show (-5 : ℤ) = -(5 : ℕ) from rfl, zpow_neg, zpow_natCast] at h
  linarith [show (10 : ℝ) ^ 4 * ((bipDensity J) ^ 5)⁻¹ * logGain J =
    (10 : ℝ) ^ 4 * logGain J / (bipDensity J) ^ 5 by ring]

end LinkStability

end Papers.arxiv_2609_32937
