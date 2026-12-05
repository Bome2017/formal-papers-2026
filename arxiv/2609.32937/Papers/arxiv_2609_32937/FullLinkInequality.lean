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

public import Papers.arxiv_2609_32937.Defs
public import Papers.arxiv_2609_32937.ScalarInequalities

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Full-Link Logarithmic Inequality

This module formalizes under standard Lean axioms the full-link logarithmic inequality and
quantitative irregularity bounds for bipartite graphs `J : SimpleGraph (L ⊕ R)` with positive
bipartite edge density.

## Main declarations

- `logGain`: the logarithmic gain $\delta$ measuring the average excess of $\log q_{ij}$ over
  $\log \rho$.
- `commonRightNeighbors`, `commonNeighborsCount`, `commonLeftNeighbors`,
  `commonLeftNeighborsCount`, `weightedCommonNeighbors`: common neighbor finsets, counts
  $C_{ii'}$, and degree-weighted common-neighbor sums $W_{ii'}$, with symmetry, row-sum,
  total-sum, and full-link edge-count identities.
- `leftIrregularity`, `rightIrregularity`, `commonIrregularity`: the three Bregman
  irregularity sums $S_L$, $S_R$, $S_C$ and their nonnegativity.
- `leftIrregularity_add_rightIrregularity_add_commonIrregularity_le_logGain`,
  `logGain_nonneg`: the quantitative inequality $0 \le S_L + S_R + S_C \le \delta$.
- `log_bipDensity_mul_harmonicMean_le_edgeExpectation`,
  `edgeExpectation_log_harmonicMean_mul_rpow_ge`,
  `edgeExpectation_log_harmonicMean_mul_pow_ge`: the harmonic-mean class-size bound and
  full-link logarithmic expectation inequalities.

## Source correspondence

All declarations correspond to Section 3 of
`bipartite_ramsey.tex`:

- `\label{eq:delta}`: `logGain`, `edgeExpectation_log_fullLinkDensity`.
- `\label{eq:common-neighbour-sums}`, `\label{eq:weighted-codegree-sums}`:
  `commonRightNeighbors`, `commonNeighborsCount`, `weightedCommonNeighbors`,
  `sum_weightedCommonNeighbors_right`, `sum_weightedCommonNeighbors`.
- `\label{eq:three-sums}`: `leftIrregularity`, `rightIrregularity`, `commonIrregularity`.
- `\label{lem:log}`, `\label{eq:edge-log}`:
  `leftIrregularity_add_rightIrregularity_add_commonIrregularity_le_logGain`,
  `log_bipDensity_mul_harmonicMean_le_edgeExpectation`,
  `edgeExpectation_log_harmonicMean_mul_rpow_ge`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2609_32937

/-! ### 1. Positivity and Summation Helpers -/

private lemma bipEdges_nonempty_of_bipDensity_pos {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) : (bipEdges J).Nonempty :=
  (bipDensity_pos_iff J).mp hJ

private lemma card_bipEdges_pos_of_bipDensity_pos {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) : (0 : ℝ) < (#(bipEdges J) : ℝ) :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr (bipEdges_nonempty_of_bipDensity_pos hJ))

private lemma card_left_pos_of_bipDensity_pos {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) : (0 : ℝ) < (Fintype.card L : ℝ) := by
  obtain ⟨⟨i, _⟩, _⟩ := bipEdges_nonempty_of_bipDensity_pos hJ
  exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)

private lemma card_right_pos_of_bipDensity_pos {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) : (0 : ℝ) < (Fintype.card R : ℝ) := by
  obtain ⟨⟨_, j⟩, _⟩ := bipEdges_nonempty_of_bipDensity_pos hJ
  exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨j⟩)

private lemma sum_bipEdges_eq_sum_sum_rightNeighbors {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (f : L → R → ℝ) :
    ∑ p ∈ bipEdges J, f p.1 p.2 = ∑ i : L, ∑ j ∈ rightNeighbors J i, f i j := by
  classical
  rw [bipEdges_def, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rightNeighbors_def, Finset.sum_filter]

private lemma sum_bipEdges_left {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (f : L → ℝ) :
    ∑ p ∈ bipEdges J, f p.1 = ∑ i : L, (leftDeg J i : ℝ) * f i := by
  classical
  rw [bipEdges_def, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter, show Finset.univ.filter (fun j : R ↦ J.Adj (.inl i) (.inr j)) =
    rightNeighbors J i from by rw [rightNeighbors_def]]
  dsimp only
  rw [Finset.sum_const, nsmul_eq_mul, leftDeg_def]

private lemma sum_bipEdges_right {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (g : R → ℝ) :
    ∑ p ∈ bipEdges J, g p.2 = ∑ j : R, (rightDeg J j : ℝ) * g j := by
  classical
  rw [bipEdges_def, Finset.sum_filter, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_filter, show Finset.univ.filter (fun i : L ↦ J.Adj (.inl i) (.inr j)) =
    leftNeighbors J j from by rw [leftNeighbors_def]]
  dsimp only
  rw [Finset.sum_const, nsmul_eq_mul, rightDeg_def]

/-! ### 2. Logarithmic Gain -/

section LogGain

/-- Logarithmic gain `edgeExpectation J (fun i j ↦ log (fullLinkDensity J i j / bipDensity J))`,
measuring the average excess of the full-link log densities over `log (bipDensity J)`. -/
noncomputable def logGain {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) : ℝ :=
  edgeExpectation J (fun i j ↦ Real.log (fullLinkDensity J i j / bipDensity J))

/-- Definitional unfolding of `logGain`. -/
lemma logGain_def {L R : Type*} [Fintype L] [Fintype R] (J : SimpleGraph (L ⊕ R)) :
    logGain J =
      edgeExpectation J (fun i j ↦ Real.log (fullLinkDensity J i j / bipDensity J)) :=
  rfl

/-- Relating `logGain J` to `edgeExpectation J (fun i j ↦ Real.log (fullLinkDensity J i j))`:
when `0 < bipDensity J`, the latter equals `Real.log (bipDensity J) + logGain J`. -/
theorem edgeExpectation_log_fullLinkDensity {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) :
    edgeExpectation J (fun i j ↦ Real.log (fullLinkDensity J i j)) =
      Real.log (bipDensity J) + logGain J := by
  have hne : (bipEdges J).Nonempty := bipEdges_nonempty_of_bipDensity_pos hJ
  have hdiff : logGain J =
      edgeExpectation J (fun i j ↦ Real.log (fullLinkDensity J i j)) -
        edgeExpectation J (fun _ _ ↦ Real.log (bipDensity J)) := by
    rw [logGain_def, ← edgeExpectation_sub, edgeExpectation_def, edgeExpectation_def]
    congr 1
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hq : 0 < fullLinkDensity J p.1 p.2 :=
      fullLinkDensity_pos_of_adj ((mem_bipEdges_iff J p).mp hp)
    exact Real.log_div hq.ne' hJ.ne'
  rw [edgeExpectation_const hne] at hdiff
  linarith

end LogGain

/-! ### 3. Common Neighbors and Weighted Common-Neighbor Sums -/

section CommonNeighbors

/-- Set of common right neighbors of `i, i' : L` in `J`. -/
noncomputable def commonRightNeighbors {L R : Type*} [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i i' : L) : Finset R := by
  classical exact rightNeighbors J i ∩ rightNeighbors J i'

/-- Definitional unfolding of `commonRightNeighbors`. -/
lemma commonRightNeighbors_def {L R : Type*} [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i i' : L) :
    commonRightNeighbors J i i' =
      by classical exact rightNeighbors J i ∩ rightNeighbors J i' :=
  rfl

/-- Membership characterization for `commonRightNeighbors`. -/
@[simp, grind =]
theorem mem_commonRightNeighbors_iff {L R : Type*} [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i i' : L) (j : R) :
    j ∈ commonRightNeighbors J i i' ↔
      J.Adj (.inl i) (.inr j) ∧ J.Adj (.inl i') (.inr j) := by
  classical simp [commonRightNeighbors]

/-- Symmetry of `commonRightNeighbors`. -/
theorem commonRightNeighbors_comm {L R : Type*} [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i i' : L) :
    commonRightNeighbors J i i' = commonRightNeighbors J i' i := by
  ext j; simp [and_comm]

/-- Self-intersection identity `commonRightNeighbors J i i = rightNeighbors J i`. -/
theorem commonRightNeighbors_self {L R : Type*} [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i : L) :
    commonRightNeighbors J i i = rightNeighbors J i := by
  ext j; simp

/-- `commonRightNeighbors J i i'` is a subset of `rightNeighbors J i`. -/
theorem commonRightNeighbors_subset_left {L R : Type*} [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i i' : L) :
    commonRightNeighbors J i i' ⊆ rightNeighbors J i := by
  intro j hj
  exact (mem_rightNeighbors_iff J i j).mpr ((mem_commonRightNeighbors_iff J i i' j).mp hj).1

/-- `commonRightNeighbors J i i'` is a subset of `rightNeighbors J i'`. -/
theorem commonRightNeighbors_subset_right {L R : Type*} [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i i' : L) :
    commonRightNeighbors J i i' ⊆ rightNeighbors J i' := by
  intro j hj
  exact (mem_rightNeighbors_iff J i' j).mpr ((mem_commonRightNeighbors_iff J i i' j).mp hj).2

/-- Number of common right neighbors of `i, i' : L` in `J`. -/
noncomputable def commonNeighborsCount {L R : Type*} [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i i' : L) : ℕ :=
  #(commonRightNeighbors J i i')

/-- Definitional unfolding of `commonNeighborsCount`. -/
lemma commonNeighborsCount_def {L R : Type*} [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i i' : L) :
    commonNeighborsCount J i i' = #(commonRightNeighbors J i i') :=
  rfl

/-- Symmetry of `commonNeighborsCount`. -/
theorem commonNeighborsCount_comm {L R : Type*} [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i i' : L) :
    commonNeighborsCount J i i' = commonNeighborsCount J i' i := by
  rw [commonNeighborsCount_def, commonNeighborsCount_def, commonRightNeighbors_comm]

/-- Diagonal evaluation `commonNeighborsCount J i i = leftDeg J i`. -/
theorem commonNeighborsCount_self {L R : Type*} [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i : L) :
    commonNeighborsCount J i i = leftDeg J i := by
  rw [commonNeighborsCount_def, commonRightNeighbors_self, leftDeg_def]

/-- Upper bound `commonNeighborsCount J i i' ≤ leftDeg J i`. -/
theorem commonNeighborsCount_le_leftDeg_left {L R : Type*} [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i i' : L) :
    commonNeighborsCount J i i' ≤ leftDeg J i := by
  rw [commonNeighborsCount_def, leftDeg_def]
  exact Finset.card_le_card (commonRightNeighbors_subset_left J i i')

/-- Upper bound `commonNeighborsCount J i i' ≤ leftDeg J i'`. -/
theorem commonNeighborsCount_le_leftDeg_right {L R : Type*} [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i i' : L) :
    commonNeighborsCount J i i' ≤ leftDeg J i' := by
  rw [commonNeighborsCount_comm]; exact commonNeighborsCount_le_leftDeg_left J i' i

/-- Upper bound `commonNeighborsCount J i i' ≤ Fintype.card R`. -/
theorem commonNeighborsCount_le_card {L R : Type*} [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i i' : L) :
    commonNeighborsCount J i i' ≤ Fintype.card R := by
  rw [commonNeighborsCount_def]; exact Finset.card_le_univ _

/-- Any witness in `commonRightNeighbors J i i'` forces `0 < commonNeighborsCount J i i'`. -/
theorem commonNeighborsCount_pos_of_mem_commonRightNeighbors {L R : Type*} [Fintype R]
    {J : SimpleGraph (L ⊕ R)} {i i' : L} {j : R} (hj : j ∈ commonRightNeighbors J i i') :
    0 < commonNeighborsCount J i i' :=
  Finset.card_pos.mpr ⟨j, hj⟩

/-- Equivalence `commonNeighborsCount J i i' = 0 ↔ commonRightNeighbors J i i' = ∅`. -/
theorem commonNeighborsCount_eq_zero_iff {L R : Type*} [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i i' : L) :
    commonNeighborsCount J i i' = 0 ↔ commonRightNeighbors J i i' = ∅ := by
  rw [commonNeighborsCount_def, Finset.card_eq_zero]

/-- Set of common left neighbors of `j, j' : R` in `J`. -/
noncomputable def commonLeftNeighbors {L R : Type*} [Fintype L]
    (J : SimpleGraph (L ⊕ R)) (j j' : R) : Finset L := by
  classical exact leftNeighbors J j ∩ leftNeighbors J j'

/-- Definitional unfolding of `commonLeftNeighbors`. -/
lemma commonLeftNeighbors_def {L R : Type*} [Fintype L]
    (J : SimpleGraph (L ⊕ R)) (j j' : R) :
    commonLeftNeighbors J j j' =
      by classical exact leftNeighbors J j ∩ leftNeighbors J j' :=
  rfl

/-- Membership characterization for `commonLeftNeighbors`. -/
@[simp, grind =]
theorem mem_commonLeftNeighbors_iff {L R : Type*} [Fintype L]
    (J : SimpleGraph (L ⊕ R)) (j j' : R) (i : L) :
    i ∈ commonLeftNeighbors J j j' ↔
      J.Adj (.inl i) (.inr j) ∧ J.Adj (.inl i) (.inr j') := by
  classical simp [commonLeftNeighbors]

/-- Symmetry of `commonLeftNeighbors`. -/
theorem commonLeftNeighbors_comm {L R : Type*} [Fintype L]
    (J : SimpleGraph (L ⊕ R)) (j j' : R) :
    commonLeftNeighbors J j j' = commonLeftNeighbors J j' j := by
  ext i; simp [and_comm]

/-- Self-intersection identity `commonLeftNeighbors J j j = leftNeighbors J j`. -/
theorem commonLeftNeighbors_self {L R : Type*} [Fintype L]
    (J : SimpleGraph (L ⊕ R)) (j : R) :
    commonLeftNeighbors J j j = leftNeighbors J j := by
  ext i; simp

/-- `commonLeftNeighbors J j j'` is a subset of `leftNeighbors J j`. -/
theorem commonLeftNeighbors_subset_left {L R : Type*} [Fintype L]
    (J : SimpleGraph (L ⊕ R)) (j j' : R) :
    commonLeftNeighbors J j j' ⊆ leftNeighbors J j := by
  intro i hi
  exact (mem_leftNeighbors_iff J i j).mpr ((mem_commonLeftNeighbors_iff J j j' i).mp hi).1

/-- `commonLeftNeighbors J j j'` is a subset of `leftNeighbors J j'`. -/
theorem commonLeftNeighbors_subset_right {L R : Type*} [Fintype L]
    (J : SimpleGraph (L ⊕ R)) (j j' : R) :
    commonLeftNeighbors J j j' ⊆ leftNeighbors J j' := by
  intro i hi
  exact (mem_leftNeighbors_iff J i j').mpr ((mem_commonLeftNeighbors_iff J j j' i).mp hi).2

/-- Number of common left neighbors of `j, j' : R` in `J`. -/
noncomputable def commonLeftNeighborsCount {L R : Type*} [Fintype L]
    (J : SimpleGraph (L ⊕ R)) (j j' : R) : ℕ :=
  #(commonLeftNeighbors J j j')

/-- Definitional unfolding of `commonLeftNeighborsCount`. -/
lemma commonLeftNeighborsCount_def {L R : Type*} [Fintype L]
    (J : SimpleGraph (L ⊕ R)) (j j' : R) :
    commonLeftNeighborsCount J j j' = #(commonLeftNeighbors J j j') :=
  rfl

/-- Symmetry of `commonLeftNeighborsCount`. -/
theorem commonLeftNeighborsCount_comm {L R : Type*} [Fintype L]
    (J : SimpleGraph (L ⊕ R)) (j j' : R) :
    commonLeftNeighborsCount J j j' = commonLeftNeighborsCount J j' j := by
  rw [commonLeftNeighborsCount_def, commonLeftNeighborsCount_def, commonLeftNeighbors_comm]

/-- Diagonal evaluation `commonLeftNeighborsCount J j j = rightDeg J j`. -/
theorem commonLeftNeighborsCount_self {L R : Type*} [Fintype L]
    (J : SimpleGraph (L ⊕ R)) (j : R) :
    commonLeftNeighborsCount J j j = rightDeg J j := by
  rw [commonLeftNeighborsCount_def, commonLeftNeighbors_self, rightDeg_def]

/-- Upper bound `commonLeftNeighborsCount J j j' ≤ rightDeg J j`. -/
theorem commonLeftNeighborsCount_le_rightDeg_left {L R : Type*} [Fintype L]
    (J : SimpleGraph (L ⊕ R)) (j j' : R) :
    commonLeftNeighborsCount J j j' ≤ rightDeg J j := by
  rw [commonLeftNeighborsCount_def, rightDeg_def]
  exact Finset.card_le_card (commonLeftNeighbors_subset_left J j j')

/-- Upper bound `commonLeftNeighborsCount J j j' ≤ rightDeg J j'`. -/
theorem commonLeftNeighborsCount_le_rightDeg_right {L R : Type*} [Fintype L]
    (J : SimpleGraph (L ⊕ R)) (j j' : R) :
    commonLeftNeighborsCount J j j' ≤ rightDeg J j' := by
  rw [commonLeftNeighborsCount_comm]; exact commonLeftNeighborsCount_le_rightDeg_left J j' j

/-- Upper bound `commonLeftNeighborsCount J j j' ≤ Fintype.card L`. -/
theorem commonLeftNeighborsCount_le_card {L R : Type*} [Fintype L]
    (J : SimpleGraph (L ⊕ R)) (j j' : R) :
    commonLeftNeighborsCount J j j' ≤ Fintype.card L := by
  rw [commonLeftNeighborsCount_def]; exact Finset.card_le_univ _

/-- Degree-weighted common-neighbor sum
`∑ j ∈ commonRightNeighbors J i i', (1 : ℝ) / (rightDeg J j : ℝ)` for `i, i' : L`. -/
noncomputable def weightedCommonNeighbors {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i i' : L) : ℝ :=
  ∑ j ∈ commonRightNeighbors J i i', (1 : ℝ) / (rightDeg J j : ℝ)

/-- Definitional unfolding of `weightedCommonNeighbors`. -/
lemma weightedCommonNeighbors_def {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i i' : L) :
    weightedCommonNeighbors J i i' =
      ∑ j ∈ commonRightNeighbors J i i', (1 : ℝ) / (rightDeg J j : ℝ) :=
  rfl

/-- Symmetry of `weightedCommonNeighbors`. -/
theorem weightedCommonNeighbors_comm {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i i' : L) :
    weightedCommonNeighbors J i i' = weightedCommonNeighbors J i' i := by
  rw [weightedCommonNeighbors_def, weightedCommonNeighbors_def, commonRightNeighbors_comm]

/-- Nonnegativity of `weightedCommonNeighbors`. -/
theorem weightedCommonNeighbors_nonneg {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i i' : L) :
    0 ≤ weightedCommonNeighbors J i i' := by
  rw [weightedCommonNeighbors_def]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Characterization of when `weightedCommonNeighbors J i i' = 0`. -/
theorem weightedCommonNeighbors_eq_zero_iff {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i i' : L) :
    weightedCommonNeighbors J i i' = 0 ↔ commonRightNeighbors J i i' = ∅ := by
  rw [weightedCommonNeighbors_def]
  constructor
  · intro hzero
    have hterm :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by positivity).mp hzero
    refine Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ ?_
    have hpos : (0 : ℝ) < (1 : ℝ) / (rightDeg J j : ℝ) := by
      have hadj := ((mem_commonRightNeighbors_iff J i i' j).mp hj).1
      have hdeg : 0 < rightDeg J j := rightDeg_pos_of_adj hadj
      positivity
    exact hpos.ne' (hterm j hj)
  · intro hempty; rw [hempty, Finset.sum_empty]

/-- Positivity characterization of `weightedCommonNeighbors`. -/
theorem weightedCommonNeighbors_pos_iff {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i i' : L) :
    0 < weightedCommonNeighbors J i i' ↔ (commonRightNeighbors J i i').Nonempty := by
  constructor
  · intro hpos
    rw [Finset.nonempty_iff_ne_empty, ne_eq, ← weightedCommonNeighbors_eq_zero_iff]
    exact hpos.ne'
  · intro hne
    have hneq : weightedCommonNeighbors J i i' ≠ 0 := by
      rw [ne_eq, weightedCommonNeighbors_eq_zero_iff]
      exact Finset.nonempty_iff_ne_empty.mp hne
    exact lt_of_le_of_ne (weightedCommonNeighbors_nonneg J i i') (Ne.symm hneq)

/-- If `j ∈ commonRightNeighbors J i i'`, then `0 < weightedCommonNeighbors J i i'`. -/
theorem weightedCommonNeighbors_pos_of_mem_commonRightNeighbors {L R : Type*}
    [Fintype L] [Fintype R] {J : SimpleGraph (L ⊕ R)} {i i' : L} {j : R}
    (hj : j ∈ commonRightNeighbors J i i') :
    0 < weightedCommonNeighbors J i i' :=
  (weightedCommonNeighbors_pos_iff J i i').mpr ⟨j, hj⟩

/-- Upper bound `weightedCommonNeighbors J i i' ≤ commonNeighborsCount J i i'`. -/
theorem weightedCommonNeighbors_le_commonNeighborsCount {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i i' : L) :
    weightedCommonNeighbors J i i' ≤ (commonNeighborsCount J i i' : ℝ) := by
  rw [weightedCommonNeighbors_def, commonNeighborsCount_def]
  calc ∑ j ∈ commonRightNeighbors J i i', (1 : ℝ) / (rightDeg J j : ℝ)
      ≤ ∑ _j ∈ commonRightNeighbors J i i', (1 : ℝ) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hdeg : (1 : ℝ) ≤ (rightDeg J j : ℝ) := by
          exact_mod_cast rightDeg_pos_of_adj ((mem_commonRightNeighbors_iff J i i' j).mp hj).1
        exact div_le_one_of_le₀ hdeg (by positivity)
    _ = (#(commonRightNeighbors J i i') : ℝ) := by simp

/-- Upper bound `weightedCommonNeighbors J i i' ≤ leftDeg J i`. -/
theorem weightedCommonNeighbors_le_leftDeg_left {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i i' : L) :
    weightedCommonNeighbors J i i' ≤ (leftDeg J i : ℝ) :=
  (weightedCommonNeighbors_le_commonNeighborsCount J i i').trans
    (by exact_mod_cast commonNeighborsCount_le_leftDeg_left J i i')

/-- If `leftDeg J i = 0`, then `weightedCommonNeighbors J i i' = 0`. -/
theorem weightedCommonNeighbors_eq_zero_of_leftDeg_eq_zero_left {L R : Type*}
    [Fintype L] [Fintype R] {J : SimpleGraph (L ⊕ R)} {i : L} (hi : leftDeg J i = 0) (i' : L) :
    weightedCommonNeighbors J i i' = 0 := by
  have hle := weightedCommonNeighbors_le_leftDeg_left J i i'
  have hnn := weightedCommonNeighbors_nonneg J i i'
  rw [hi, Nat.cast_zero] at hle
  linarith

/-- If `leftDeg J i' = 0`, then `weightedCommonNeighbors J i i' = 0`. -/
theorem weightedCommonNeighbors_eq_zero_of_leftDeg_eq_zero_right {L R : Type*}
    [Fintype L] [Fintype R] {J : SimpleGraph (L ⊕ R)} (i : L) {i' : L}
    (hi' : leftDeg J i' = 0) :
    weightedCommonNeighbors J i i' = 0 := by
  rw [weightedCommonNeighbors_comm]
  exact weightedCommonNeighbors_eq_zero_of_leftDeg_eq_zero_left hi' i

private lemma sum_commonRightNeighbors_eq_ite {L R : Type*} [Fintype R]
    (J : SimpleGraph (L ⊕ R)) [DecidableRel J.Adj] (i i' : L) (f : R → ℝ) :
    ∑ j ∈ commonRightNeighbors J i i', f j =
      ∑ j : R, if J.Adj (.inl i) (.inr j) ∧ J.Adj (.inl i') (.inr j) then f j else 0 := by
  have hset : commonRightNeighbors J i i' =
      Finset.univ.filter fun j : R ↦ J.Adj (.inl i) (.inr j) ∧ J.Adj (.inl i') (.inr j) := by
    ext j; simp
  rw [hset, Finset.sum_filter]

/-- Row-sum identity for `weightedCommonNeighbors`:
`∑ i' : L, weightedCommonNeighbors J i i' = (leftDeg J i : ℝ)`. -/
theorem sum_weightedCommonNeighbors_right {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i : L) :
    ∑ i' : L, weightedCommonNeighbors J i i' = (leftDeg J i : ℝ) := by
  classical
  simp_rw [weightedCommonNeighbors_def, sum_commonRightNeighbors_eq_ite]
  rw [Finset.sum_comm]
  have hrow : ∀ j : R,
      (∑ i' : L,
        if J.Adj (.inl i) (.inr j) ∧ J.Adj (.inl i') (.inr j) then
          (1 : ℝ) / (rightDeg J j : ℝ)
        else 0) = if J.Adj (.inl i) (.inr j) then 1 else 0 := by
    intro j
    by_cases hij : J.Adj (.inl i) (.inr j)
    · have hinner : (∑ i' : L,
          if J.Adj (.inl i) (.inr j) ∧ J.Adj (.inl i') (.inr j) then
            (1 : ℝ) / (rightDeg J j : ℝ)
          else 0) =
          ∑ _i' ∈ leftNeighbors J j, (1 : ℝ) / (rightDeg J j : ℝ) := by
        rw [leftNeighbors_def, Finset.sum_filter]
        exact Finset.sum_congr rfl fun i' _ ↦ by
          by_cases hi'j : J.Adj (.inl i') (.inr j) <;> simp [hij, hi'j]
      rw [hinner, Finset.sum_const, nsmul_eq_mul, ← rightDeg_def]
      have hpos : (0 : ℝ) < (rightDeg J j : ℝ) :=
        Nat.cast_pos.mpr (rightDeg_pos_of_adj hij)
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hij).elim)]
      field_simp
    · simp [hij]
  simp_rw [hrow, ← Finset.sum_filter]
  have hf : Finset.univ.filter (fun j : R ↦ J.Adj (.inl i) (.inr j)) = rightNeighbors J i := by
    rw [rightNeighbors_def]
  rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one, leftDeg_def]

/-- Column-sum identity for `weightedCommonNeighbors`:
`∑ i : L, weightedCommonNeighbors J i i' = (leftDeg J i' : ℝ)`. -/
theorem sum_weightedCommonNeighbors_left {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i' : L) :
    ∑ i : L, weightedCommonNeighbors J i i' = (leftDeg J i' : ℝ) := by
  simp_rw [weightedCommonNeighbors_comm J _ i']
  exact sum_weightedCommonNeighbors_right J i'

/-- Double-sum identity `∑ i : L, ∑ i' : L, weightedCommonNeighbors J i i' = #(bipEdges J)`. -/
theorem sum_sum_weightedCommonNeighbors {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) :
    ∑ i : L, ∑ i' : L, weightedCommonNeighbors J i i' = (#(bipEdges J) : ℝ) := by
  simp_rw [sum_weightedCommonNeighbors_right]
  exact_mod_cast sum_leftDeg_eq_card_bipEdges J

/-- Product-sum identity `∑ p : L × L, weightedCommonNeighbors J p.1 p.2 = #(bipEdges J)`. -/
theorem sum_weightedCommonNeighbors {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) :
    ∑ p : L × L, weightedCommonNeighbors J p.1 p.2 = (#(bipEdges J) : ℝ) := by
  rw [Fintype.sum_prod_type]
  exact sum_sum_weightedCommonNeighbors J

/-- Total sum of the degree-product baseline `(leftDeg J i * leftDeg J i') / #(bipEdges J)`
equals `#(bipEdges J)` when `(bipEdges J).Nonempty`. -/
theorem sum_leftDeg_mul_leftDeg_div_card_bipEdges {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : (bipEdges J).Nonempty) :
    ∑ i : L, ∑ i' : L, ((leftDeg J i : ℝ) * (leftDeg J i' : ℝ)) / (#(bipEdges J) : ℝ) =
      (#(bipEdges J) : ℝ) := by
  have he : (0 : ℝ) < (#(bipEdges J) : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hJ)
  have hsum : ∑ i : L, (leftDeg J i : ℝ) = (#(bipEdges J) : ℝ) := by
    exact_mod_cast sum_leftDeg_eq_card_bipEdges J
  calc ∑ i : L, ∑ i' : L, ((leftDeg J i : ℝ) * (leftDeg J i' : ℝ)) / (#(bipEdges J) : ℝ)
      = ∑ i : L, ((leftDeg J i : ℝ) * (∑ i' : L, (leftDeg J i' : ℝ))) / (#(bipEdges J) : ℝ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_div, ← Finset.mul_sum]
    _ = ((#(bipEdges J) : ℝ) * (#(bipEdges J) : ℝ)) / (#(bipEdges J) : ℝ) := by
        simp_rw [hsum, ← Finset.sum_div, ← Finset.sum_mul, hsum]
    _ = (#(bipEdges J) : ℝ) := by
        field_simp

/-- Edge count of the full link `fullLink J i j` expressed as the sum of common-neighbor counts
`∑ i' ∈ leftNeighbors J j, commonNeighborsCount J i i'`. -/
theorem card_bipEdgesBetween_fullLink_eq_sum_commonNeighborsCount {L R : Type*}
    [Fintype L] [Fintype R] (J : SimpleGraph (L ⊕ R)) (i : L) (j : R) :
    #(bipEdgesBetween J (leftNeighbors J j) (rightNeighbors J i)) =
      ∑ i' ∈ leftNeighbors J j, commonNeighborsCount J i i' := by
  classical
  rw [card_bipEdgesBetween_eq_sum_left]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [commonNeighborsCount_def]
  congr 1
  ext j'
  simp

end CommonNeighbors

/-! ### 4. The Three Irregularity Sums -/

section IrregularitySums

/-- Left degree irregularity sum
`(1 / #(bipEdges J)) * ∑ i : L, psi (leftDeg J i) (#(bipEdges J) / |L|)`. -/
noncomputable def leftIrregularity {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) : ℝ :=
  (1 / (#(bipEdges J) : ℝ)) *
    ∑ i : L, psi (leftDeg J i : ℝ) ((#(bipEdges J) : ℝ) / (Fintype.card L : ℝ))

/-- Definitional unfolding of `leftIrregularity`. -/
lemma leftIrregularity_def {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) :
    leftIrregularity J =
      (1 / (#(bipEdges J) : ℝ)) *
        ∑ i : L, psi (leftDeg J i : ℝ) ((#(bipEdges J) : ℝ) / (Fintype.card L : ℝ)) :=
  rfl

/-- Right degree irregularity sum
`(1 / #(bipEdges J)) * ∑ j : R, psi (rightDeg J j) (#(bipEdges J) / |R|)`. -/
noncomputable def rightIrregularity {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) : ℝ :=
  (1 / (#(bipEdges J) : ℝ)) *
    ∑ j : R, psi (rightDeg J j : ℝ) ((#(bipEdges J) : ℝ) / (Fintype.card R : ℝ))

/-- Definitional unfolding of `rightIrregularity`. -/
lemma rightIrregularity_def {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) :
    rightIrregularity J =
      (1 / (#(bipEdges J) : ℝ)) *
        ∑ j : R, psi (rightDeg J j : ℝ) ((#(bipEdges J) : ℝ) / (Fintype.card R : ℝ)) :=
  rfl

/-- Weighted common-neighbor irregularity sum
`(1 / #(bipEdges J)) * ∑ i : L, ∑ i' : L,
  psi (weightedCommonNeighbors J i i') ((leftDeg J i * leftDeg J i') / #(bipEdges J))`. -/
noncomputable def commonIrregularity {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) : ℝ :=
  (1 / (#(bipEdges J) : ℝ)) *
    ∑ i : L, ∑ i' : L,
      psi (weightedCommonNeighbors J i i')
        (((leftDeg J i : ℝ) * (leftDeg J i' : ℝ)) / (#(bipEdges J) : ℝ))

/-- Definitional unfolding of `commonIrregularity`. -/
lemma commonIrregularity_def {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) :
    commonIrregularity J =
      (1 / (#(bipEdges J) : ℝ)) *
        ∑ i : L, ∑ i' : L,
          psi (weightedCommonNeighbors J i i')
            (((leftDeg J i : ℝ) * (leftDeg J i' : ℝ)) / (#(bipEdges J) : ℝ)) :=
  rfl

/-- Nonnegativity of `leftIrregularity J` when `0 < bipDensity J`. -/
theorem leftIrregularity_nonneg {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) :
    0 ≤ leftIrregularity J := by
  have he : (0 : ℝ) < (#(bipEdges J) : ℝ) := card_bipEdges_pos_of_bipDensity_pos hJ
  have hm : (0 : ℝ) < (Fintype.card L : ℝ) := card_left_pos_of_bipDensity_pos hJ
  rw [leftIrregularity_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
  exact psi_nonneg (Nat.cast_nonneg _) (div_pos he hm)

/-- Nonnegativity of `rightIrregularity J` when `0 < bipDensity J`. -/
theorem rightIrregularity_nonneg {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) :
    0 ≤ rightIrregularity J := by
  have he : (0 : ℝ) < (#(bipEdges J) : ℝ) := card_bipEdges_pos_of_bipDensity_pos hJ
  have hn : (0 : ℝ) < (Fintype.card R : ℝ) := card_right_pos_of_bipDensity_pos hJ
  rw [rightIrregularity_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ?_)
  exact psi_nonneg (Nat.cast_nonneg _) (div_pos he hn)

/-- Nonnegativity of `commonIrregularity J` when `0 < bipDensity J`. -/
theorem commonIrregularity_nonneg {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) :
    0 ≤ commonIrregularity J := by
  have he : (0 : ℝ) < (#(bipEdges J) : ℝ) := card_bipEdges_pos_of_bipDensity_pos hJ
  rw [commonIrregularity_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun i' _ ↦ ?_)
  refine psi_nonneg_of_zero (weightedCommonNeighbors_nonneg J i i') (by positivity) ?_
  intro hzero
  have hmul : (leftDeg J i : ℝ) * (leftDeg J i' : ℝ) = 0 :=
    (div_eq_zero_iff.mp hzero).resolve_right he.ne'
  rcases mul_eq_zero.mp hmul with hi | hi'
  · exact weightedCommonNeighbors_eq_zero_of_leftDeg_eq_zero_left
      (Nat.cast_eq_zero.mp hi) i'
  · exact weightedCommonNeighbors_eq_zero_of_leftDeg_eq_zero_right i
      (Nat.cast_eq_zero.mp hi')

end IrregularitySums

/-! ### 5. The Full-Link Inequality -/

section FullLinkInequality

private noncomputable def leftEntropy {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) : ℝ :=
  (1 / (#(bipEdges J) : ℝ)) * ∑ i : L, (leftDeg J i : ℝ) * Real.log (leftDeg J i : ℝ)

private noncomputable def rightEntropy {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) : ℝ :=
  (1 / (#(bipEdges J) : ℝ)) * ∑ j : R, (rightDeg J j : ℝ) * Real.log (rightDeg J j : ℝ)

private lemma leftIrregularity_eq_leftEntropy_sub {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) :
    leftIrregularity J =
      leftEntropy J - Real.log ((#(bipEdges J) : ℝ) / (Fintype.card L : ℝ)) := by
  have he : (0 : ℝ) < (#(bipEdges J) : ℝ) := card_bipEdges_pos_of_bipDensity_pos hJ
  have hm : (0 : ℝ) < (Fintype.card L : ℝ) := card_left_pos_of_bipDensity_pos hJ
  let t : ℝ := (#(bipEdges J) : ℝ) / (Fintype.card L : ℝ)
  have ht : 0 < t := div_pos he hm
  have hterm : ∀ i : L,
      psi (leftDeg J i : ℝ) t =
        (leftDeg J i : ℝ) * Real.log (leftDeg J i : ℝ) -
          (leftDeg J i : ℝ) * Real.log t - (leftDeg J i : ℝ) + t := by
    intro i
    by_cases hi : leftDeg J i = 0
    · simp [hi, psi_zero_left]
    · exact psi_pos_eq (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi)) ht
  have hsum_deg : ∑ i : L, (leftDeg J i : ℝ) = (#(bipEdges J) : ℝ) := by
    exact_mod_cast sum_leftDeg_eq_card_bipEdges J
  have hsum_t : ∑ _i : L, t = (#(bipEdges J) : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [t]
    field_simp
  rw [leftIrregularity_def]
  change (1 / (#(bipEdges J) : ℝ)) * ∑ i : L, psi (leftDeg J i : ℝ) t = _
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hsum_deg, hsum_t, leftEntropy]
  field_simp
  ring

private lemma rightIrregularity_eq_rightEntropy_sub {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) :
    rightIrregularity J =
      rightEntropy J - Real.log ((#(bipEdges J) : ℝ) / (Fintype.card R : ℝ)) := by
  have he : (0 : ℝ) < (#(bipEdges J) : ℝ) := card_bipEdges_pos_of_bipDensity_pos hJ
  have hn : (0 : ℝ) < (Fintype.card R : ℝ) := card_right_pos_of_bipDensity_pos hJ
  let t : ℝ := (#(bipEdges J) : ℝ) / (Fintype.card R : ℝ)
  have ht : 0 < t := div_pos he hn
  have hterm : ∀ j : R,
      psi (rightDeg J j : ℝ) t =
        (rightDeg J j : ℝ) * Real.log (rightDeg J j : ℝ) -
          (rightDeg J j : ℝ) * Real.log t - (rightDeg J j : ℝ) + t := by
    intro j
    by_cases hj : rightDeg J j = 0
    · simp [hj, psi_zero_left]
    · exact psi_pos_eq (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)) ht
  have hsum_deg : ∑ j : R, (rightDeg J j : ℝ) = (#(bipEdges J) : ℝ) := by
    exact_mod_cast sum_rightDeg_eq_card_bipEdges J
  have hsum_t : ∑ _j : R, t = (#(bipEdges J) : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [t]
    field_simp
  rw [rightIrregularity_def]
  change (1 / (#(bipEdges J) : ℝ)) * ∑ j : R, psi (rightDeg J j : ℝ) t = _
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hsum_deg, hsum_t, rightEntropy]
  field_simp
  ring

private lemma commonIrregularity_eq_weighted_entropy {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) :
    commonIrregularity J =
      (1 / (#(bipEdges J) : ℝ)) *
        (∑ i : L, ∑ i' : L,
          weightedCommonNeighbors J i i' * Real.log (weightedCommonNeighbors J i i')) +
        Real.log (#(bipEdges J) : ℝ) - 2 * leftEntropy J := by
  have he : (0 : ℝ) < (#(bipEdges J) : ℝ) := card_bipEdges_pos_of_bipDensity_pos hJ
  have hne : (bipEdges J).Nonempty := bipEdges_nonempty_of_bipDensity_pos hJ
  have hterm : ∀ i i' : L,
      psi (weightedCommonNeighbors J i i')
          (((leftDeg J i : ℝ) * (leftDeg J i' : ℝ)) / (#(bipEdges J) : ℝ)) =
        weightedCommonNeighbors J i i' * Real.log (weightedCommonNeighbors J i i') +
          weightedCommonNeighbors J i i' * Real.log (#(bipEdges J) : ℝ) -
          weightedCommonNeighbors J i i' * Real.log (leftDeg J i : ℝ) -
          weightedCommonNeighbors J i i' * Real.log (leftDeg J i' : ℝ) -
          weightedCommonNeighbors J i i' +
          ((leftDeg J i : ℝ) * (leftDeg J i' : ℝ)) / (#(bipEdges J) : ℝ) := by
    intro i i'
    by_cases hW : weightedCommonNeighbors J i i' = 0
    · simp [hW, psi_zero_left]
    · have hWpos : 0 < weightedCommonNeighbors J i i' :=
        lt_of_le_of_ne (weightedCommonNeighbors_nonneg J i i') (Ne.symm hW)
      obtain ⟨j, hj⟩ := (weightedCommonNeighbors_pos_iff J i i').mp hWpos
      have hadj := (mem_commonRightNeighbors_iff J i i' j).mp hj
      have hdi : (0 : ℝ) < (leftDeg J i : ℝ) :=
        Nat.cast_pos.mpr (leftDeg_pos_of_adj hadj.1)
      have hdi' : (0 : ℝ) < (leftDeg J i' : ℝ) :=
        Nat.cast_pos.mpr (leftDeg_pos_of_adj hadj.2)
      have ht : (0 : ℝ) < ((leftDeg J i : ℝ) * (leftDeg J i' : ℝ)) / (#(bipEdges J) : ℝ) :=
        by positivity
      rw [psi_pos_eq hWpos ht, Real.log_div (mul_pos hdi hdi').ne' he.ne',
        Real.log_mul hdi.ne' hdi'.ne']
      ring
  have hsum_log_i :
      (∑ i : L, ∑ i' : L, weightedCommonNeighbors J i i' * Real.log (leftDeg J i : ℝ)) =
        (#(bipEdges J) : ℝ) * leftEntropy J := by
    simp_rw [← Finset.sum_mul, sum_weightedCommonNeighbors_right, leftEntropy]
    field_simp
  have hsum_log_i' :
      (∑ i : L, ∑ i' : L, weightedCommonNeighbors J i i' * Real.log (leftDeg J i' : ℝ)) =
        (#(bipEdges J) : ℝ) * leftEntropy J := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, sum_weightedCommonNeighbors_left, leftEntropy]
    field_simp
  have hsum_W_log_e :
      (∑ i : L, ∑ i' : L, weightedCommonNeighbors J i i' * Real.log (#(bipEdges J) : ℝ)) =
        (#(bipEdges J) : ℝ) * Real.log (#(bipEdges J) : ℝ) := by
    simp_rw [← Finset.sum_mul, sum_sum_weightedCommonNeighbors]
  rw [commonIrregularity_def]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsum_W_log_e, hsum_log_i, hsum_log_i', sum_sum_weightedCommonNeighbors,
    sum_leftDeg_mul_leftDeg_div_card_bipEdges hne]
  field_simp
  ring

private lemma weighted_log_commonNeighborsCount_ge_pair {L R : Type*} [Fintype L] [Fintype R]
    (J : SimpleGraph (L ⊕ R)) (i i' : L) :
    weightedCommonNeighbors J i i' * Real.log (weightedCommonNeighbors J i i') +
        ∑ j ∈ commonRightNeighbors J i i',
          Real.log (rightDeg J j : ℝ) / (rightDeg J j : ℝ) ≤
      weightedCommonNeighbors J i i' * Real.log (commonNeighborsCount J i i' : ℝ) := by
  by_cases hW : weightedCommonNeighbors J i i' = 0
  · have hempty : commonRightNeighbors J i i' = ∅ :=
      (weightedCommonNeighbors_eq_zero_iff J i i').mp hW
    simp [hW, hempty]
  · have hWpos : 0 < weightedCommonNeighbors J i i' :=
      lt_of_le_of_ne (weightedCommonNeighbors_nonneg J i i') (Ne.symm hW)
    set S := commonRightNeighbors J i i'
    have hS : S.Nonempty := (weightedCommonNeighbors_pos_iff J i i').mp hWpos
    have hCpos : (0 : ℝ) < (commonNeighborsCount J i i' : ℝ) := by
      obtain ⟨j, hj⟩ := hS
      exact Nat.cast_pos.mpr (commonNeighborsCount_pos_of_mem_commonRightNeighbors hj)
    let lam : R → ℝ := fun j ↦ (1 : ℝ) / ((rightDeg J j : ℝ) * weightedCommonNeighbors J i i')
    let x : R → ℝ := fun j ↦ (rightDeg J j : ℝ)
    have hlam_nn : ∀ j ∈ S, 0 ≤ lam j := fun _ _ ↦ by positivity
    have hlam_sum : ∑ j ∈ S, lam j = 1 := by
      have hlam_eq : ∀ j ∈ S, lam j =
          ((1 : ℝ) / (rightDeg J j : ℝ)) / weightedCommonNeighbors J i i' := fun j _ ↦ by
        dsimp [lam]; ring
      rw [Finset.sum_congr rfl hlam_eq, ← Finset.sum_div, ← weightedCommonNeighbors_def,
        div_self hWpos.ne']
    have hx_pos : ∀ j ∈ S, 0 < x j := fun j hj ↦ by
      exact Nat.cast_pos.mpr (rightDeg_pos_of_adj ((mem_commonRightNeighbors_iff J i i' j).mp hj).1)
    have hjensen := sum_mul_log_le_log_sum hlam_nn hlam_sum hx_pos
    have hRHS : ∑ j ∈ S, lam j * x j = (commonNeighborsCount J i i' : ℝ) /
        weightedCommonNeighbors J i i' := by
      have hterm : ∀ j ∈ S, lam j * x j = 1 / weightedCommonNeighbors J i i' := by
        intro j hj
        have hdj : (rightDeg J j : ℝ) ≠ 0 := (hx_pos j hj).ne'
        dsimp [lam, x]
        field_simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← commonNeighborsCount_def]
      ring
    have hLHS : ∑ j ∈ S, lam j * Real.log (x j) =
        (∑ j ∈ S, Real.log (rightDeg J j : ℝ) / (rightDeg J j : ℝ)) /
          weightedCommonNeighbors J i i' := by
      have hterm : ∀ j ∈ S, lam j * Real.log (x j) =
          (Real.log (rightDeg J j : ℝ) / (rightDeg J j : ℝ)) /
            weightedCommonNeighbors J i i' := fun j _ ↦ by
        dsimp [lam, x]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    rw [hLHS, hRHS, Real.log_div hCpos.ne' hWpos.ne', div_le_iff₀ hWpos] at hjensen
    linarith

private lemma weighted_log_commonNeighborsCount_ge {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) :
    (1 / (#(bipEdges J) : ℝ)) *
        (∑ i : L, ∑ i' : L,
          weightedCommonNeighbors J i i' * Real.log (weightedCommonNeighbors J i i')) +
        rightEntropy J ≤
      (1 / (#(bipEdges J) : ℝ)) *
        ∑ i : L, ∑ i' : L,
          weightedCommonNeighbors J i i' * Real.log (commonNeighborsCount J i i' : ℝ) := by
  classical
  have he : (0 : ℝ) < (#(bipEdges J) : ℝ) := card_bipEdges_pos_of_bipDensity_pos hJ
  have hpair := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    Finset.sum_le_sum fun i' (_ : i' ∈ Finset.univ) ↦
      weighted_log_commonNeighborsCount_ge_pair J i i'
  simp_rw [Finset.sum_add_distrib] at hpair
  have htriple :
      (∑ i : L, ∑ i' : L, ∑ j ∈ commonRightNeighbors J i i',
        Real.log (rightDeg J j : ℝ) / (rightDeg J j : ℝ)) =
        (#(bipEdges J) : ℝ) * rightEntropy J := by
    have hrew : ∀ i i' : L,
        (∑ j ∈ commonRightNeighbors J i i', Real.log (rightDeg J j : ℝ) / (rightDeg J j : ℝ)) =
          ∑ j : R,
            if J.Adj (.inl i) (.inr j) ∧ J.Adj (.inl i') (.inr j) then
              Real.log (rightDeg J j : ℝ) / (rightDeg J j : ℝ)
            else 0 := fun i i' ↦ sum_commonRightNeighbors_eq_ite J i i' _
    simp_rw [hrew]
    rw [Finset.sum_comm]
    have hmid : ∀ i' : L,
        (∑ i : L, ∑ j : R,
          if J.Adj (.inl i) (.inr j) ∧ J.Adj (.inl i') (.inr j) then
            Real.log (rightDeg J j : ℝ) / (rightDeg J j : ℝ)
          else 0) =
          ∑ j : R, ∑ i : L,
            if J.Adj (.inl i) (.inr j) ∧ J.Adj (.inl i') (.inr j) then
              Real.log (rightDeg J j : ℝ) / (rightDeg J j : ℝ)
            else 0 := fun _ ↦ Finset.sum_comm
    simp_rw [hmid]
    rw [Finset.sum_comm]
    have hinner : ∀ j : R,
        (∑ i' : L, ∑ i : L,
          if J.Adj (.inl i) (.inr j) ∧ J.Adj (.inl i') (.inr j) then
            Real.log (rightDeg J j : ℝ) / (rightDeg J j : ℝ)
          else 0) = (rightDeg J j : ℝ) * Real.log (rightDeg J j : ℝ) := by
      intro j
      have hterm : ∀ i' : L,
          (∑ i : L,
            if J.Adj (.inl i) (.inr j) ∧ J.Adj (.inl i') (.inr j) then
              Real.log (rightDeg J j : ℝ) / (rightDeg J j : ℝ)
            else 0) =
            if J.Adj (.inl i') (.inr j) then
              (rightDeg J j : ℝ) * (Real.log (rightDeg J j : ℝ) / (rightDeg J j : ℝ))
            else 0 := by
        intro i'
        by_cases hi'j : J.Adj (.inl i') (.inr j)
        · have hf :
              (∑ i : L,
                if J.Adj (.inl i) (.inr j) ∧ J.Adj (.inl i') (.inr j) then
                  Real.log (rightDeg J j : ℝ) / (rightDeg J j : ℝ)
                else 0) =
                ∑ _i ∈ leftNeighbors J j,
                  Real.log (rightDeg J j : ℝ) / (rightDeg J j : ℝ) := by
            rw [leftNeighbors_def, Finset.sum_filter]
            exact Finset.sum_congr rfl fun i _ ↦ by
              by_cases hij : J.Adj (.inl i) (.inr j) <;> simp [hij, hi'j]
          rw [hf, Finset.sum_const, nsmul_eq_mul, ← rightDeg_def,
            ite_eq_left_iff.mpr (fun h ↦ (h hi'j).elim)]
        · simp [hi'j]
      simp_rw [hterm, ← Finset.sum_filter]
      have hf : Finset.univ.filter (fun i' : L ↦ J.Adj (.inl i') (.inr j)) =
          leftNeighbors J j := by
        rw [leftNeighbors_def]
      rw [hf, Finset.sum_const, nsmul_eq_mul, ← rightDeg_def]
      by_cases hdeg : rightDeg J j = 0
      · simp [hdeg]
      · have hpos : (0 : ℝ) < (rightDeg J j : ℝ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdeg)
        field_simp
    simp_rw [hinner, rightEntropy]
    field_simp
  rw [htriple] at hpair
  have hdiv := div_le_div_of_nonneg_right hpair he.le
  rw [one_div]
  linarith [show (∑ i : L, ∑ i' : L,
      weightedCommonNeighbors J i i' * Real.log (weightedCommonNeighbors J i i') +
      (#(bipEdges J) : ℝ) * rightEntropy J) / (#(bipEdges J) : ℝ) =
      (#(bipEdges J) : ℝ)⁻¹ * ∑ i : L, ∑ i' : L,
        weightedCommonNeighbors J i i' * Real.log (weightedCommonNeighbors J i i') +
        rightEntropy J by field_simp,
    show (∑ i : L, ∑ i' : L,
      weightedCommonNeighbors J i i' * Real.log (commonNeighborsCount J i i' : ℝ)) /
        (#(bipEdges J) : ℝ) =
      (#(bipEdges J) : ℝ)⁻¹ * ∑ i : L, ∑ i' : L,
        weightedCommonNeighbors J i i' * Real.log (commonNeighborsCount J i i' : ℝ) by ring]

private lemma edgeExpectation_log_fullLinkDensity_ge {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) :
    (1 / (#(bipEdges J) : ℝ)) *
        (∑ i : L, ∑ i' : L,
          weightedCommonNeighbors J i i' * Real.log (commonNeighborsCount J i i' : ℝ)) -
        leftEntropy J ≤
      edgeExpectation J (fun i j ↦ Real.log (fullLinkDensity J i j)) := by
  classical
  have he : (0 : ℝ) < (#(bipEdges J) : ℝ) := card_bipEdges_pos_of_bipDensity_pos hJ
  have hedge : ∀ p ∈ bipEdges J,
      (∑ i' ∈ leftNeighbors J p.2, Real.log (commonNeighborsCount J p.1 i' : ℝ)) /
          (rightDeg J p.2 : ℝ) -
        Real.log (leftDeg J p.1 : ℝ) ≤ Real.log (fullLinkDensity J p.1 p.2) := by
    intro ⟨i, j⟩ hij
    have hadj : J.Adj (.inl i) (.inr j) := (mk_mem_bipEdges_iff J i j).mp hij
    have hdi : (0 : ℝ) < (leftDeg J i : ℝ) := Nat.cast_pos.mpr (leftDeg_pos_of_adj hadj)
    have hdj : (0 : ℝ) < (rightDeg J j : ℝ) := Nat.cast_pos.mpr (rightDeg_pos_of_adj hadj)
    have hNj : (leftNeighbors J j).Nonempty := ⟨i, (mem_leftNeighbors_iff J i j).mpr hadj⟩
    have hCpos : ∀ i' ∈ leftNeighbors J j, (0 : ℝ) < (commonNeighborsCount J i i' : ℝ) := by
      intro i' hi'
      have hadj' := (mem_leftNeighbors_iff J i' j).mp hi'
      have hjmem : j ∈ commonRightNeighbors J i i' :=
        (mem_commonRightNeighbors_iff J i i' j).mpr ⟨hadj, hadj'⟩
      exact Nat.cast_pos.mpr (commonNeighborsCount_pos_of_mem_commonRightNeighbors hjmem)
    have havg := avg_log_le_log_avg hNj hCpos
    have hsumC_pos : 0 < (∑ i' ∈ leftNeighbors J j, (commonNeighborsCount J i i' : ℝ)) /
        (rightDeg J j : ℝ) := by
      have : 0 < ∑ i' ∈ leftNeighbors J j, (commonNeighborsCount J i i' : ℝ) :=
        Finset.sum_pos (fun i' hi' ↦ hCpos i' hi') hNj
      exact div_pos this hdj
    have hq_eq : fullLinkDensity J i j =
        ((∑ i' ∈ leftNeighbors J j, (commonNeighborsCount J i i' : ℝ)) /
          (rightDeg J j : ℝ)) / (leftDeg J i : ℝ) := by
      rw [fullLinkDensity_eq, card_bipEdgesBetween_fullLink_eq_sum_commonNeighborsCount,
        Nat.cast_sum]
      field_simp
    rw [hq_eq, Real.log_div hsumC_pos.ne' hdi.ne']
    rw [← rightDeg_def] at havg
    linarith
  have hsum_le := Finset.sum_le_sum hedge
  rw [Finset.sum_sub_distrib] at hsum_le
  have hsum_deg :
      ∑ p ∈ bipEdges J, Real.log (leftDeg J p.1 : ℝ) =
        (#(bipEdges J) : ℝ) * leftEntropy J := by
    rw [sum_bipEdges_left J (fun i ↦ Real.log (leftDeg J i : ℝ)), leftEntropy]
    field_simp
  have hsum_C :
      (∑ p ∈ bipEdges J,
        (∑ i' ∈ leftNeighbors J p.2, Real.log (commonNeighborsCount J p.1 i' : ℝ)) /
          (rightDeg J p.2 : ℝ)) =
        ∑ i : L, ∑ i' : L,
          weightedCommonNeighbors J i i' * Real.log (commonNeighborsCount J i i' : ℝ) := by
    rw [sum_bipEdges_eq_sum_sum_rightNeighbors J (fun i j ↦
      (∑ i' ∈ leftNeighbors J j, Real.log (commonNeighborsCount J i i' : ℝ)) /
        (rightDeg J j : ℝ))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hterm : ∀ j : R,
        (∑ i' ∈ leftNeighbors J j, Real.log (commonNeighborsCount J i i' : ℝ)) /
            (rightDeg J j : ℝ) =
          ∑ i' : L,
            if J.Adj (.inl i') (.inr j) then
              ((1 : ℝ) / (rightDeg J j : ℝ)) * Real.log (commonNeighborsCount J i i' : ℝ)
            else 0 := by
      intro j
      rw [Finset.sum_div, leftNeighbors_def, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      split_ifs <;> ring
    rw [rightNeighbors_def, Finset.sum_filter]
    have hite : ∀ j : R,
        (if J.Adj (.inl i) (.inr j) then
          (∑ i' ∈ leftNeighbors J j, Real.log (commonNeighborsCount J i i' : ℝ)) /
            (rightDeg J j : ℝ)
        else 0) =
          ∑ i' : L,
            if J.Adj (.inl i) (.inr j) ∧ J.Adj (.inl i') (.inr j) then
              ((1 : ℝ) / (rightDeg J j : ℝ)) * Real.log (commonNeighborsCount J i i' : ℝ)
            else 0 := by
      intro j
      by_cases hij : J.Adj (.inl i) (.inr j)
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hij).elim), hterm j]
        exact Finset.sum_congr rfl fun i' _ ↦ by simp [hij]
      · simp [hij]
    simp_rw [hite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [weightedCommonNeighbors_def, Finset.sum_mul, sum_commonRightNeighbors_eq_ite]
  rw [hsum_deg, hsum_C] at hsum_le
  have hdiv := div_le_div_of_nonneg_right hsum_le he.le
  rw [sub_div, mul_div_cancel_left₀ _ he.ne'] at hdiv
  change _ ≤ edgeExpectation J (fun i j ↦ Real.log (fullLinkDensity J i j)) at hdiv
  simpa only [one_div, inv_mul_eq_div] using hdiv

/-- Quantitative full-link inequality: when `0 < bipDensity J`, the logarithmic gain
`logGain J` upper-bounds the sum of the three Bregman irregularity quantities
`leftIrregularity J + rightIrregularity J + commonIrregularity J`. -/
theorem leftIrregularity_add_rightIrregularity_add_commonIrregularity_le_logGain
    {L R : Type*} [Fintype L] [Fintype R] {J : SimpleGraph (L ⊕ R)}
    (hJ : 0 < bipDensity J) :
    leftIrregularity J + rightIrregularity J + commonIrregularity J ≤ logGain J := by
  have he : (0 : ℝ) < (#(bipEdges J) : ℝ) := card_bipEdges_pos_of_bipDensity_pos hJ
  have hm : (0 : ℝ) < (Fintype.card L : ℝ) := card_left_pos_of_bipDensity_pos hJ
  have hn : (0 : ℝ) < (Fintype.card R : ℝ) := card_right_pos_of_bipDensity_pos hJ
  have h1 := edgeExpectation_log_fullLinkDensity_ge hJ
  have h2 := weighted_log_commonNeighborsCount_ge hJ
  have hSL := leftIrregularity_eq_leftEntropy_sub hJ
  have hSR := rightIrregularity_eq_rightEntropy_sub hJ
  have hSC := commonIrregularity_eq_weighted_entropy hJ
  have hdelta := edgeExpectation_log_fullLinkDensity hJ
  have hlog_em : Real.log ((#(bipEdges J) : ℝ) / (Fintype.card L : ℝ)) =
      Real.log (#(bipEdges J) : ℝ) - Real.log (Fintype.card L : ℝ) :=
    Real.log_div he.ne' hm.ne'
  have hlog_en : Real.log ((#(bipEdges J) : ℝ) / (Fintype.card R : ℝ)) =
      Real.log (#(bipEdges J) : ℝ) - Real.log (Fintype.card R : ℝ) :=
    Real.log_div he.ne' hn.ne'
  have hlog_rho : Real.log (bipDensity J) =
      Real.log (#(bipEdges J) : ℝ) - Real.log (Fintype.card L : ℝ) -
        Real.log (Fintype.card R : ℝ) := by
    rw [bipDensity_def, Real.log_div he.ne' (mul_pos hm hn).ne',
      Real.log_mul hm.ne' hn.ne']
    ring
  linarith

/-- Nonnegativity of `logGain J` when `0 < bipDensity J`. -/
theorem logGain_nonneg {L R : Type*} [Fintype L] [Fintype R] {J : SimpleGraph (L ⊕ R)}
    (hJ : 0 < bipDensity J) : 0 ≤ logGain J := by
  have hSL := leftIrregularity_nonneg hJ
  have hSR := rightIrregularity_nonneg hJ
  have hSC := commonIrregularity_nonneg hJ
  have hle := leftIrregularity_add_rightIrregularity_add_commonIrregularity_le_logGain hJ
  linarith

/-- Upper bound `leftIrregularity J ≤ logGain J` when `0 < bipDensity J`. -/
theorem leftIrregularity_le_logGain {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) :
    leftIrregularity J ≤ logGain J := by
  have hSR := rightIrregularity_nonneg hJ
  have hSC := commonIrregularity_nonneg hJ
  linarith [leftIrregularity_add_rightIrregularity_add_commonIrregularity_le_logGain hJ]

/-- Upper bound `rightIrregularity J ≤ logGain J` when `0 < bipDensity J`. -/
theorem rightIrregularity_le_logGain {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) :
    rightIrregularity J ≤ logGain J := by
  have hSL := leftIrregularity_nonneg hJ
  have hSC := commonIrregularity_nonneg hJ
  linarith [leftIrregularity_add_rightIrregularity_add_commonIrregularity_le_logGain hJ]

/-- Upper bound `commonIrregularity J ≤ logGain J` when `0 < bipDensity J`. -/
theorem commonIrregularity_le_logGain {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) :
    commonIrregularity J ≤ logGain J := by
  have hSL := leftIrregularity_nonneg hJ
  have hSR := rightIrregularity_nonneg hJ
  linarith [leftIrregularity_add_rightIrregularity_add_commonIrregularity_le_logGain hJ]

/-- Simplification `bipDensity J * harmonicMean |L| |R| = 2 * #(bipEdges J) / (|L| + |R|)`
when `0 < bipDensity J`. -/
theorem bipDensity_mul_harmonicMean_eq {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hJ : 0 < bipDensity J) :
    bipDensity J * harmonicMean (Fintype.card L) (Fintype.card R) =
      2 * (#(bipEdges J) : ℝ) / ((Fintype.card L : ℝ) + (Fintype.card R : ℝ)) := by
  have hm : (0 : ℝ) < (Fintype.card L : ℝ) := card_left_pos_of_bipDensity_pos hJ
  have hn : (0 : ℝ) < (Fintype.card R : ℝ) := card_right_pos_of_bipDensity_pos hJ
  rw [bipDensity_def, harmonicMean_of_pos hm hn]
  field_simp

/-- Harmonic-mean class-size lower bound:
`Real.log (bipDensity J * harmonicMean |L| |R|) ≤
  edgeExpectation J (fun i j ↦ Real.log (harmonicMean (rightDeg J j) (leftDeg J i)))`. -/
theorem log_bipDensity_mul_harmonicMean_le_edgeExpectation
    {L R : Type*} [Fintype L] [Fintype R] {J : SimpleGraph (L ⊕ R)}
    (hJ : 0 < bipDensity J) :
    Real.log (bipDensity J * harmonicMean (Fintype.card L) (Fintype.card R)) ≤
      edgeExpectation J (fun i j ↦ Real.log (harmonicMean (rightDeg J j) (leftDeg J i))) := by
  have hne : (bipEdges J).Nonempty := bipEdges_nonempty_of_bipDensity_pos hJ
  have he : (0 : ℝ) < (#(bipEdges J) : ℝ) := card_bipEdges_pos_of_bipDensity_pos hJ
  have hxpos : ∀ p ∈ bipEdges J, 0 < harmonicMean (rightDeg J p.2) (leftDeg J p.1) := by
    intro ⟨i, j⟩ hij
    have hadj := (mk_mem_bipEdges_iff J i j).mp hij
    exact harmonicMean_pos_iff.mpr
      ⟨Nat.cast_pos.mpr (rightDeg_pos_of_adj hadj),
        Nat.cast_pos.mpr (leftDeg_pos_of_adj hadj)⟩
  have hjensen := neg_log_avg_inv_le_avg_log hne hxpos
  have hinv_sum :
      (∑ p ∈ bipEdges J, (harmonicMean (rightDeg J p.2) (leftDeg J p.1))⁻¹) =
        ((∑ p ∈ bipEdges J, (rightDeg J p.2 : ℝ)⁻¹) +
          (∑ p ∈ bipEdges J, (leftDeg J p.1 : ℝ)⁻¹)) / 2 := by
    have hterm : ∀ p ∈ bipEdges J,
        (harmonicMean (rightDeg J p.2) (leftDeg J p.1))⁻¹ =
          ((rightDeg J p.2 : ℝ)⁻¹ + (leftDeg J p.1 : ℝ)⁻¹) / 2 := by
      intro ⟨i, j⟩ hij
      have hadj := (mk_mem_bipEdges_iff J i j).mp hij
      exact inv_harmonicMean (Nat.cast_pos.mpr (rightDeg_pos_of_adj hadj))
        (Nat.cast_pos.mpr (leftDeg_pos_of_adj hadj))
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_add_distrib]
  have hinv_left : (∑ p ∈ bipEdges J, (leftDeg J p.1 : ℝ)⁻¹) ≤ (Fintype.card L : ℝ) := by
    rw [sum_bipEdges_left J (fun i ↦ (leftDeg J i : ℝ)⁻¹)]
    have hterm : ∀ i : L, (leftDeg J i : ℝ) * (leftDeg J i : ℝ)⁻¹ ≤ (1 : ℝ) := fun i ↦ by
      by_cases h0 : leftDeg J i = 0
      · simp [h0]
      · have hpos : (0 : ℝ) < (leftDeg J i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        rw [mul_inv_cancel₀ hpos.ne']
    calc ∑ i : L, (leftDeg J i : ℝ) * (leftDeg J i : ℝ)⁻¹
        ≤ ∑ _i : L, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (Fintype.card L : ℝ) := by simp
  have hinv_right : (∑ p ∈ bipEdges J, (rightDeg J p.2 : ℝ)⁻¹) ≤ (Fintype.card R : ℝ) := by
    rw [sum_bipEdges_right J (fun j ↦ (rightDeg J j : ℝ)⁻¹)]
    have hterm : ∀ j : R, (rightDeg J j : ℝ) * (rightDeg J j : ℝ)⁻¹ ≤ (1 : ℝ) := fun j ↦ by
      by_cases h0 : rightDeg J j = 0
      · simp [h0]
      · have hpos : (0 : ℝ) < (rightDeg J j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        rw [mul_inv_cancel₀ hpos.ne']
    calc ∑ j : R, (rightDeg J j : ℝ) * (rightDeg J j : ℝ)⁻¹
        ≤ ∑ _j : R, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (Fintype.card R : ℝ) := by simp
  have havg_pos :
      0 < (∑ p ∈ bipEdges J, (harmonicMean (rightDeg J p.2) (leftDeg J p.1))⁻¹) /
        (#(bipEdges J) : ℝ) :=
    div_pos (Finset.sum_pos (fun p hp ↦ inv_pos.mpr (hxpos p hp)) hne) he
  have havg_le :
      (∑ p ∈ bipEdges J, (harmonicMean (rightDeg J p.2) (leftDeg J p.1))⁻¹) /
          (#(bipEdges J) : ℝ) ≤
        (bipDensity J * harmonicMean (Fintype.card L) (Fintype.card R))⁻¹ := by
    rw [bipDensity_mul_harmonicMean_eq hJ, inv_div, hinv_sum]
    rw [div_div, mul_comm 2 (#(bipEdges J) : ℝ)]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hlog_le :
      Real.log (bipDensity J * harmonicMean (Fintype.card L) (Fintype.card R)) ≤
        -Real.log ((∑ p ∈ bipEdges J, (harmonicMean (rightDeg J p.2) (leftDeg J p.1))⁻¹) /
          (#(bipEdges J) : ℝ)) := by
    rw [← neg_neg (Real.log (bipDensity J * harmonicMean (Fintype.card L) (Fintype.card R))),
      ← Real.log_inv]
    exact neg_le_neg (Real.log_le_log havg_pos havg_le)
  exact hlog_le.trans hjensen

/-- Full-link logarithmic expectation inequality for real exponent `r ≥ 0`:
`Real.log (harmonicMean |L| |R| * (bipDensity J) ^ (r + 1)) + r * logGain J ≤
  edgeExpectation J (fun i j ↦ Real.log (harmonicMean (rightDeg J j) (leftDeg J i) *
    (fullLinkDensity J i j) ^ r))`. -/
theorem edgeExpectation_log_harmonicMean_mul_rpow_ge
    {L R : Type*} [Fintype L] [Fintype R] {J : SimpleGraph (L ⊕ R)}
    (hJ : 0 < bipDensity J) {r : ℝ} (hr : 0 ≤ r) :
    Real.log (harmonicMean (Fintype.card L) (Fintype.card R) * (bipDensity J) ^ (r + 1)) +
        r * logGain J ≤
      edgeExpectation J
        (fun i j ↦ Real.log (harmonicMean (rightDeg J j) (leftDeg J i) *
          (fullLinkDensity J i j) ^ r)) := by
  have hm : (0 : ℝ) < (Fintype.card L : ℝ) := card_left_pos_of_bipDensity_pos hJ
  have hn : (0 : ℝ) < (Fintype.card R : ℝ) := card_right_pos_of_bipDensity_pos hJ
  have hH : 0 < harmonicMean (Fintype.card L) (Fintype.card R) :=
    harmonicMean_pos_iff.mpr ⟨hm, hn⟩
  have hLHS :
      Real.log (harmonicMean (Fintype.card L) (Fintype.card R) * (bipDensity J) ^ (r + 1)) +
          r * logGain J =
        Real.log (bipDensity J * harmonicMean (Fintype.card L) (Fintype.card R)) +
          r * (Real.log (bipDensity J) + logGain J) := by
    rw [Real.rpow_add hJ r 1, Real.rpow_one,
      show harmonicMean (Fintype.card L) (Fintype.card R) * ((bipDensity J) ^ r * bipDensity J) =
        (bipDensity J * harmonicMean (Fintype.card L) (Fintype.card R)) * (bipDensity J) ^ r by
        ring,
      Real.log_mul (mul_pos hJ hH).ne' (Real.rpow_pos_of_pos hJ r).ne',
      Real.log_rpow hJ r]
    ring
  have hRHS :
      edgeExpectation J
          (fun i j ↦ Real.log (harmonicMean (rightDeg J j) (leftDeg J i) *
            (fullLinkDensity J i j) ^ r)) =
        edgeExpectation J (fun i j ↦ Real.log (harmonicMean (rightDeg J j) (leftDeg J i))) +
          r * edgeExpectation J (fun i j ↦ Real.log (fullLinkDensity J i j)) := by
    rw [← edgeExpectation_mul_const, ← edgeExpectation_add, edgeExpectation_def,
      edgeExpectation_def]
    congr 1
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hadj := (mem_bipEdges_iff J p).mp hp
    have hHp : 0 < harmonicMean (rightDeg J p.2) (leftDeg J p.1) :=
      harmonicMean_pos_iff.mpr
        ⟨Nat.cast_pos.mpr (rightDeg_pos_of_adj hadj),
          Nat.cast_pos.mpr (leftDeg_pos_of_adj hadj)⟩
    have hqp : 0 < fullLinkDensity J p.1 p.2 := fullLinkDensity_pos_of_adj hadj
    rw [Real.log_mul hHp.ne' (Real.rpow_pos_of_pos hqp r).ne', Real.log_rpow hqp r]
  have hbase := log_bipDensity_mul_harmonicMean_le_edgeExpectation hJ
  have hlink_le : Real.log (bipDensity J) + logGain J ≤
      edgeExpectation J (fun i j ↦ Real.log (fullLinkDensity J i j)) :=
    (edgeExpectation_log_fullLinkDensity hJ).ge
  have hr_mul := mul_le_mul_of_nonneg_left hlink_le hr
  rw [hLHS, hRHS]
  linarith

/-- Natural-exponent specialization of `edgeExpectation_log_harmonicMean_mul_rpow_ge`. -/
theorem edgeExpectation_log_harmonicMean_mul_pow_ge
    {L R : Type*} [Fintype L] [Fintype R] {J : SimpleGraph (L ⊕ R)}
    (hJ : 0 < bipDensity J) (k : ℕ) :
    Real.log (harmonicMean (Fintype.card L) (Fintype.card R) * (bipDensity J) ^ (k + 1)) +
        (k : ℝ) * logGain J ≤
      edgeExpectation J
        (fun i j ↦ Real.log (harmonicMean (rightDeg J j) (leftDeg J i) *
          (fullLinkDensity J i j) ^ k)) := by
  have h := edgeExpectation_log_harmonicMean_mul_rpow_ge hJ (Nat.cast_nonneg k)
  simpa only [← Nat.cast_add_one, Real.rpow_natCast] using h

/-- Dropped-gain corollary of the full-link logarithmic expectation inequality for real
exponent `r ≥ 0`. -/
theorem log_harmonicMean_mul_bipDensity_rpow_le_edgeExpectation
    {L R : Type*} [Fintype L] [Fintype R] {J : SimpleGraph (L ⊕ R)}
    (hJ : 0 < bipDensity J) {r : ℝ} (hr : 0 ≤ r) :
    Real.log (harmonicMean (Fintype.card L) (Fintype.card R) * (bipDensity J) ^ (r + 1)) ≤
      edgeExpectation J
        (fun i j ↦ Real.log (harmonicMean (rightDeg J j) (leftDeg J i) *
          (fullLinkDensity J i j) ^ r)) := by
  have hgain : 0 ≤ r * logGain J := mul_nonneg hr (logGain_nonneg hJ)
  linarith [edgeExpectation_log_harmonicMean_mul_rpow_ge hJ hr]

/-- Dropped-gain natural-exponent corollary of the full-link logarithmic expectation
inequality. -/
theorem log_harmonicMean_mul_bipDensity_pow_le_edgeExpectation
    {L R : Type*} [Fintype L] [Fintype R] {J : SimpleGraph (L ⊕ R)}
    (hJ : 0 < bipDensity J) (k : ℕ) :
    Real.log (harmonicMean (Fintype.card L) (Fintype.card R) * (bipDensity J) ^ (k + 1)) ≤
      edgeExpectation J
        (fun i j ↦ Real.log (harmonicMean (rightDeg J j) (leftDeg J i) *
          (fullLinkDensity J i j) ^ k)) := by
  have hgain : 0 ≤ (k : ℝ) * logGain J := mul_nonneg (Nat.cast_nonneg k) (logGain_nonneg hJ)
  linarith [edgeExpectation_log_harmonicMean_mul_pow_ge hJ k]

end FullLinkInequality

end Papers.arxiv_2609_32937
