/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Zhang, Jia-Yin Peng, Bing-Zhao Li,
   "Graph Fractional Fourier Transform: A Unified and Efficient Sampling Theory",
   arXiv:2605.26180 (v1), https://arxiv.org/abs/2605.26180v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_26180.Operators
public import TauCeti.Order.Lattice.Submodular

/-!
# Fast Sampling for the Graph Fractional Domain

Localization coverage optimization (MaxCov), clipped greedy marginal scores, sparse operator
support bounds, and the unified greedy vertex-selection framework from Section 5 of *Graph
Fractional Fourier Transform: A Unified and Efficient Sampling Theory* (`arXiv:2605.26180v1`)
under standard Lean axioms.

## Main declarations

* `maxCovParam`, `maxCovObjective`, `maxCovObjective_eq_sum`, `maxCovObjective_insert`,
  `maxCovObjective_antitone_marginal`, `maxCovObjective_submodular`, `isSubmodular_maxCovObjective`,
  `maxCovDynamicObjective`, `maxCovGain_maxCovParam_empty`.
* `maxCovGain`, `maxCovGain_antitone`, `matrixSupportFinset`, `colSupportFinset`,
  `maxCovGain_eq_sum_colSupport`, `sum_card_colSupport_sdiff_le_support_card`.
* `greedySampleStep`, `greedySample`, `greedySampleFrom`, `card_greedySample`,
  `greedySampleStep_mem_sdiff_and_ge`, `greedySampleStep_congr_order`, `greedySample_congr_order`,
  `greedySample_comp_strictMono`, `greedySample_comp_strictAnti`.
* `maxCovGreedySample`, `card_maxCovGreedySample`, `maxCovGreedySample_succ_mem_sdiff_and_ge`,
  `sum_range_maxCovGreedySample_colSupport_le`.

## Source correspondence

* `elsarticle-template.tex`: Section 5 (`\label{FastSampling}`, lines 983–1075), including the
  MaxCov optimization objective (lines 991–1000, Eq. (37)), the greedy positive-part selection
  rule (`\eqref{yopt}`, Eq. (38), lines 1001–1012), the sparsity complexity analysis
  (`\label{Computation}`, Table 2, lines 1014–1040), and the unified greedy sampling procedure
  (`\label{alg01}`, Algorithm 1, lines 1041–1074).

## Formalization Notes

* Line 1000 defines `\epsilon` as the set-dependent average `maxCovParam T S`, under which
  `maxCovGain` vanishes at `S = \emptyset` and `maxCovDynamicObjective` fails submodularity (line
  1039); fixing `\epsilon` restores `TauCeti.IsSubmodular` and diminishing marginal gains. See
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Complex Matrix

namespace Papers.arxiv_2605_26180

/-! ### 1. MaxCov Localization Coverage Parameter and Objective -/

/-- Empirical coverage threshold parameter averaging the column-wise entry magnitudes of a
localization matrix `T` across `S` over the vertex set `V`. -/
def maxCovParam {V : Type*} [Fintype V] (T : Matrix V V ℂ) (S : Finset V) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∑ j ∈ S, ‖T i j‖

/-- Definitional expansion of `maxCovParam`. -/
theorem maxCovParam_def {V : Type*} [Fintype V] (T : Matrix V V ℂ) (S : Finset V) :
    maxCovParam T S = (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∑ j ∈ S, ‖T i j‖ := by
  rw [maxCovParam]

/-- The coverage parameter `maxCovParam T S` is nonnegative. -/
theorem maxCovParam_nonneg {V : Type*} [Fintype V] (T : Matrix V V ℂ) (S : Finset V) :
    0 ≤ maxCovParam T S := by
  rw [maxCovParam_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- The coverage parameter vanishes on the empty sampling set. -/
@[simp]
theorem maxCovParam_empty {V : Type*} [Fintype V] (T : Matrix V V ℂ) :
    maxCovParam T ∅ = 0 := by simp [maxCovParam_def]

/-- Scaling `maxCovParam T S` by `Fintype.card V` recovers the total magnitude sum over `S`. -/
theorem card_mul_maxCovParam {V : Type*} [Fintype V] (T : Matrix V V ℂ) (S : Finset V) :
    (Fintype.card V : ℝ) * maxCovParam T S = ∑ i : V, ∑ j ∈ S, ‖T i j‖ := by
  rw [maxCovParam_def]
  by_cases hV : Nonempty V
  · exact mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) _
  · rw [not_nonempty_iff] at hV; simp

/-- Monotonicity of `maxCovParam` with respect to sampling-set inclusion. -/
theorem maxCovParam_mono {V : Type*} [Fintype V] (T : Matrix V V ℂ) {S₁ S₂ : Finset V}
    (hsub : S₁ ⊆ S₂) : maxCovParam T S₁ ≤ maxCovParam T S₂ := by
  rw [maxCovParam_def, maxCovParam_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _

/-- Uniform pointwise row lower bounds transfer to `maxCovParam` on a nonempty vertex set. -/
theorem le_maxCovParam_of_forall_le {V : Type*} [Fintype V] [Nonempty V] (T : Matrix V V ℂ)
    (S : Finset V) {c : ℝ} (hc : ∀ i : V, c ≤ ∑ j ∈ S, ‖T i j‖) :
    c ≤ maxCovParam T S := by
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (Fintype.card V : ℝ) * c ≤ (Fintype.card V : ℝ) * maxCovParam T S := by
    rw [card_mul_maxCovParam]
    simpa [nsmul_eq_mul] using Finset.card_nsmul_le_sum Finset.univ _ c fun i _ ↦ hc i
  exact le_of_mul_le_mul_left hsum hcard

/-- Uniform pointwise row upper bounds transfer to `maxCovParam` on a nonempty vertex set. -/
theorem maxCovParam_le_of_forall_le {V : Type*} [Fintype V] [Nonempty V] (T : Matrix V V ℂ)
    (S : Finset V) {c : ℝ} (hc : ∀ i : V, ∑ j ∈ S, ‖T i j‖ ≤ c) :
    maxCovParam T S ≤ c := by
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (Fintype.card V : ℝ) * maxCovParam T S ≤ (Fintype.card V : ℝ) * c := by
    rw [card_mul_maxCovParam]
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul Finset.univ _ c fun i _ ↦ hc i
  exact le_of_mul_le_mul_left hsum hcard

/-- Pairwise overlap-penalized localization coverage objective over a sampling set `S`. -/
def maxCovObjective {V : Type*} [Fintype V] [DecidableEq V] (T : Matrix V V ℂ) (ε : ℝ)
    (S : Finset V) : ℝ :=
  ∑ i ∈ S, ∑ v : V, (ε - ∑ j ∈ S.erase i, ‖T v j‖) * ‖T v i‖

/-- Definitional expansion of `maxCovObjective`. -/
theorem maxCovObjective_def {V : Type*} [Fintype V] [DecidableEq V] (T : Matrix V V ℂ) (ε : ℝ)
    (S : Finset V) :
    maxCovObjective T ε S = ∑ i ∈ S, ∑ v : V, (ε - ∑ j ∈ S.erase i, ‖T v j‖) * ‖T v i‖ := by
  rw [maxCovObjective]

/-- Vertex-wise quadratic expansion of `maxCovObjective` separating linear coverage, diagonal
squared norms, and total squared row mass. -/
theorem maxCovObjective_eq_sum {V : Type*} [Fintype V] [DecidableEq V] (T : Matrix V V ℂ)
    (ε : ℝ) (S : Finset V) :
    maxCovObjective T ε S =
      ∑ v : V, (ε * (∑ i ∈ S, ‖T v i‖) + (∑ i ∈ S, ‖T v i‖ ^ 2) - (∑ i ∈ S, ‖T v i‖) ^ 2) := by
  rw [maxCovObjective_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hterm : ∀ i ∈ S, (ε - ∑ j ∈ S.erase i, ‖T v j‖) * ‖T v i‖ =
      ε * ‖T v i‖ + ‖T v i‖ ^ 2 - (∑ j ∈ S, ‖T v j‖) * ‖T v i‖ := fun i hi ↦ by
    have her := Finset.add_sum_erase S (fun j ↦ ‖T v j‖) hi
    have hsub : ∑ j ∈ S.erase i, ‖T v j‖ = (∑ j ∈ S, ‖T v j‖) - ‖T v i‖ := by linarith
    rw [hsub]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, sq]

/-- `maxCovObjective` vanishes on the empty sampling set. -/
@[simp]
theorem maxCovObjective_empty {V : Type*} [Fintype V] [DecidableEq V] (T : Matrix V V ℂ)
    (ε : ℝ) : maxCovObjective T ε ∅ = 0 := by simp [maxCovObjective_def]

/-- `maxCovObjective` on a singleton `{x}` equals `ε` times the `ℓ¹` column norm at `x`. -/
@[simp]
theorem maxCovObjective_singleton {V : Type*} [Fintype V] [DecidableEq V] (T : Matrix V V ℂ)
    (ε : ℝ) (x : V) : maxCovObjective T ε {x} = ε * ∑ v : V, ‖T v x‖ := by
  rw [maxCovObjective_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [Finset.sum_singleton]; ring

/-- Exact discrete marginal gain of `maxCovObjective` upon inserting a new vertex `y ∉ S`. -/
theorem maxCovObjective_insert {V : Type*} [Fintype V] [DecidableEq V] (T : Matrix V V ℂ)
    (ε : ℝ) {S : Finset V} {y : V} (hy : y ∉ S) :
    maxCovObjective T ε (insert y S) - maxCovObjective T ε S =
      ∑ v : V, (ε - 2 * ∑ j ∈ S, ‖T v j‖) * ‖T v y‖ := by
  rw [maxCovObjective_eq_sum, maxCovObjective_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_insert hy, Finset.sum_insert hy]; ring

/-- Diminishing marginal gains for `maxCovObjective`: enlarging `S₁ ⊆ S₂` cannot increase the
marginal gain of inserting `y ∉ S₂`. -/
theorem maxCovObjective_antitone_marginal {V : Type*} [Fintype V] [DecidableEq V]
    (T : Matrix V V ℂ) (ε : ℝ) {S₁ S₂ : Finset V} {y : V} (hsub : S₁ ⊆ S₂) (hy : y ∉ S₂) :
    maxCovObjective T ε (insert y S₂) - maxCovObjective T ε S₂ ≤
      maxCovObjective T ε (insert y S₁) - maxCovObjective T ε S₁ := by
  rw [maxCovObjective_insert T ε hy, maxCovObjective_insert T ε fun h ↦ hy (hsub h)]
  refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ norm_nonneg (T v j)
  linarith

/-- Submodularity of `maxCovObjective` across all finite vertex subsets `S` and `U`. -/
theorem maxCovObjective_submodular {V : Type*} [Fintype V] [DecidableEq V] (T : Matrix V V ℂ)
    (ε : ℝ) (S U : Finset V) :
    maxCovObjective T ε (S ∪ U) + maxCovObjective T ε (S ∩ U) ≤
      maxCovObjective T ε S + maxCovObjective T ε U := by
  simp only [maxCovObjective_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have hlin : ∑ i ∈ S ∪ U, ‖T v i‖ + ∑ i ∈ S ∩ U, ‖T v i‖ =
      ∑ i ∈ S, ‖T v i‖ + ∑ i ∈ U, ‖T v i‖ := Finset.sum_union_inter
  have hsq : ∑ i ∈ S ∪ U, ‖T v i‖ ^ 2 + ∑ i ∈ S ∩ U, ‖T v i‖ ^ 2 =
      ∑ i ∈ S, ‖T v i‖ ^ 2 + ∑ i ∈ U, ‖T v i‖ ^ 2 := Finset.sum_union_inter
  have hS : ∑ i ∈ S ∩ U, ‖T v i‖ ≤ ∑ i ∈ S, ‖T v i‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun _ _ _ ↦ norm_nonneg _
  have hU : ∑ i ∈ S ∩ U, ‖T v i‖ ≤ ∑ i ∈ U, ‖T v i‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ ↦ norm_nonneg _
  have hu : ∑ i ∈ S ∪ U, ‖T v i‖ =
      ∑ i ∈ S, ‖T v i‖ + ∑ i ∈ U, ‖T v i‖ - ∑ i ∈ S ∩ U, ‖T v i‖ := by linarith
  have hqu : ∑ i ∈ S ∪ U, ‖T v i‖ ^ 2 =
      ∑ i ∈ S, ‖T v i‖ ^ 2 + ∑ i ∈ U, ‖T v i‖ ^ 2 - ∑ i ∈ S ∩ U, ‖T v i‖ ^ 2 := by linarith
  rw [hu, hqu]
  nlinarith [mul_nonneg (sub_nonneg.mpr hS) (sub_nonneg.mpr hU)]

/-- Canonical `TauCeti.IsSubmodular` instance for the fixed-threshold objective
`maxCovObjective T ε`. -/
theorem isSubmodular_maxCovObjective {V : Type*} [Fintype V] [DecidableEq V] (T : Matrix V V ℂ)
    (ε : ℝ) : TauCeti.IsSubmodular (maxCovObjective T ε) := by
  rw [TauCeti.isSubmodular_def]
  exact maxCovObjective_submodular T ε

/-- Fixing the empirical parameter to `ε := maxCovParam T S₀` preserves `TauCeti.IsSubmodular`. -/
theorem isSubmodular_maxCovObjective_of_ref {V : Type*} [Fintype V] [DecidableEq V]
    (T : Matrix V V ℂ) (S₀ : Finset V) :
    TauCeti.IsSubmodular (maxCovObjective T (maxCovParam T S₀)) :=
  isSubmodular_maxCovObjective T (maxCovParam T S₀)

/-- Set-dependent MaxCov objective obtained by substituting `ε(S) = maxCovParam T S` at each
subset `S` (Section 5.1, line 1000). -/
def maxCovDynamicObjective {V : Type*} [Fintype V] [DecidableEq V] (T : Matrix V V ℂ)
    (S : Finset V) : ℝ :=
  maxCovObjective T (maxCovParam T S) S

/-- Definitional expansion of `maxCovDynamicObjective`. -/
theorem maxCovDynamicObjective_def {V : Type*} [Fintype V] [DecidableEq V] (T : Matrix V V ℂ)
    (S : Finset V) :
    maxCovDynamicObjective T S = maxCovObjective T (maxCovParam T S) S := by
  rw [maxCovDynamicObjective]

/-- `maxCovDynamicObjective` vanishes on `∅`. -/
@[simp]
theorem maxCovDynamicObjective_empty {V : Type*} [Fintype V] [DecidableEq V] (T : Matrix V V ℂ) :
    maxCovDynamicObjective T ∅ = 0 := by
  simp [maxCovDynamicObjective_def]

/-! ### 2. Clipped Greedy Marginal Score and Sparse Support Bounds -/

/-- Clipped greedy marginal coverage score weighting `‖T v y‖` by the positive part of the
residual coverage slack `ε - ∑ j ∈ S, ‖T v j‖`. -/
def maxCovGain {V : Type*} [Fintype V] (T : Matrix V V ℂ) (ε : ℝ) (S : Finset V) (y : V) : ℝ :=
  ∑ v : V, max 0 (ε - ∑ j ∈ S, ‖T v j‖) * ‖T v y‖

/-- Definitional expansion of `maxCovGain`. -/
theorem maxCovGain_def {V : Type*} [Fintype V] (T : Matrix V V ℂ) (ε : ℝ) (S : Finset V)
    (y : V) : maxCovGain T ε S y = ∑ v : V, max 0 (ε - ∑ j ∈ S, ‖T v j‖) * ‖T v y‖ := by
  rw [maxCovGain]

/-- `maxCovGain` is always nonnegative. -/
theorem maxCovGain_nonneg {V : Type*} [Fintype V] (T : Matrix V V ℂ) (ε : ℝ) (S : Finset V)
    (y : V) : 0 ≤ maxCovGain T ε S y := by
  rw [maxCovGain_def]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (le_max_left 0 _) (norm_nonneg _)

/-- At the initial empty set, `maxCovGain` equals `max 0 ε` times the column `ℓ¹` norm at `y`. -/
@[simp]
theorem maxCovGain_empty {V : Type*} [Fintype V] (T : Matrix V V ℂ) (ε : ℝ) (y : V) :
    maxCovGain T ε ∅ y = max 0 ε * ∑ v : V, ‖T v y‖ := by
  rw [maxCovGain_def, Finset.mul_sum]; simp

/-- Diminishing marginal gains for `maxCovGain`: enlarging `S₁ ⊆ S₂` decreases the residual
coverage weights at all vertices. -/
theorem maxCovGain_antitone {V : Type*} [Fintype V] (T : Matrix V V ℂ) (ε : ℝ)
    {S₁ S₂ : Finset V} (hsub : S₁ ⊆ S₂) (y : V) :
    maxCovGain T ε S₂ y ≤ maxCovGain T ε S₁ y := by
  rw [maxCovGain_def, maxCovGain_def]
  refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right (max_le_max_left 0 ?_)
    (norm_nonneg _)
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ norm_nonneg (T v j)
  linarith

/-- The clipped score `maxCovGain T ε S y` upper-bounds the exact marginal gain of
`maxCovObjective` for any candidate `y ∉ S`. -/
theorem maxCovObjective_insert_sub_le_maxCovGain {V : Type*} [Fintype V] [DecidableEq V]
    (T : Matrix V V ℂ) (ε : ℝ) {S : Finset V} {y : V} (hy : y ∉ S) :
    maxCovObjective T ε (insert y S) - maxCovObjective T ε S ≤ maxCovGain T ε S y := by
  rw [maxCovObjective_insert T ε hy, maxCovGain_def]
  refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hnn : 0 ≤ ∑ j ∈ S, ‖T v j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  exact (by linarith : ε - 2 * ∑ j ∈ S, ‖T v j‖ ≤ ε - ∑ j ∈ S, ‖T v j‖).trans (le_max_right 0 _)

/-- Finite support `(i, j) ∈ V × V` of nonzero entries of a matrix `T : Matrix V V ℂ`. -/
def matrixSupportFinset {V : Type*} [Fintype V] (T : Matrix V V ℂ) : Finset (V × V) := by
  classical exact Finset.univ.filter fun p ↦ T p.1 p.2 ≠ 0

/-- Membership in `matrixSupportFinset T` characterizes nonzero matrix entries. -/
@[simp]
theorem mem_matrixSupportFinset {V : Type*} [Fintype V] (T : Matrix V V ℂ) (p : V × V) :
    p ∈ matrixSupportFinset T ↔ T p.1 p.2 ≠ 0 := by classical simp [matrixSupportFinset]

/-- Finite row support of column `y` of `T : Matrix V V ℂ`. -/
def colSupportFinset {V : Type*} [Fintype V] (T : Matrix V V ℂ) (y : V) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ T v y ≠ 0

/-- Membership in `colSupportFinset T y` characterizes nonzero entries in column `y`. -/
@[simp]
theorem mem_colSupportFinset {V : Type*} [Fintype V] (T : Matrix V V ℂ) (y v : V) :
    v ∈ colSupportFinset T y ↔ T v y ≠ 0 := by classical simp [colSupportFinset]

/-- `maxCovGain T ε S y` restricts to the nonzero column support `colSupportFinset T y`. -/
theorem maxCovGain_eq_sum_colSupport {V : Type*} [Fintype V] (T : Matrix V V ℂ) (ε : ℝ)
    (S : Finset V) (y : V) :
    maxCovGain T ε S y =
      ∑ v ∈ colSupportFinset T y, max 0 (ε - ∑ j ∈ S, ‖T v j‖) * ‖T v y‖ := by
  rw [maxCovGain_def]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
  rw [mem_colSupportFinset, not_not] at hv; simp [hv]

/-- Total number of nonzero entries of `T` equals the sum of column-support cardinalities. -/
theorem card_matrixSupportFinset_eq_sum_card_colSupport {V : Type*} [Fintype V]
    (T : Matrix V V ℂ) :
    (matrixSupportFinset T).card = ∑ y : V, (colSupportFinset T y).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise
    (f := Prod.snd) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter, mem_matrixSupportFinset] at hp
    rw [mem_colSupportFinset, ← hp.2]; exact hp.1
  · intro p₁ hp₁ p₂ hp₂ hfst
    rw [Finset.mem_filter] at hp₁ hp₂
    exact Prod.ext hfst (hp₁.2.trans hp₂.2.symm)
  · intro v hv
    rw [mem_colSupportFinset] at hv
    exact ⟨(v, y), Finset.mem_filter.mpr ⟨(mem_matrixSupportFinset T (v, y)).mpr hv, rfl⟩, rfl⟩

/-- Across all unsampled candidate vertices `y ∈ Finset.univ \ S`, the sum of column-support
sizes is bounded by the total support size `(matrixSupportFinset T).card`. -/
theorem sum_card_colSupport_sdiff_le_support_card {V : Type*} [Fintype V] [DecidableEq V]
    (T : Matrix V V ℂ) (S : Finset V) :
    ∑ y ∈ Finset.univ \ S, (colSupportFinset T y).card ≤ (matrixSupportFinset T).card := by
  rw [card_matrixSupportFinset_eq_sum_card_colSupport]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Over `m` sequential greedy steps `S 0, …, S (m - 1)`, the cumulative column-support
inspections across unsampled candidates are bounded by `m * (matrixSupportFinset T).card`. -/
theorem sum_range_colSupport_sdiff_le_mul_support_card {V : Type*} [Fintype V] [DecidableEq V]
    (T : Matrix V V ℂ) (S : ℕ → Finset V) (m : ℕ) :
    ∑ k ∈ Finset.range m, ∑ y ∈ Finset.univ \ S k, (colSupportFinset T y).card ≤
      m * (matrixSupportFinset T).card := by
  simpa only [Finset.card_range, smul_eq_mul] using
    Finset.sum_le_card_nsmul (Finset.range m)
      (fun k ↦ ∑ y ∈ Finset.univ \ S k, (colSupportFinset T y).card)
      (matrixSupportFinset T).card
      (fun k _ ↦ sum_card_colSupport_sdiff_le_support_card T (S k))

/-! ### 3. Unified Greedy Sampling Selector and MaxCov Instantiation -/

private lemma sdiff_univ_nonempty_iff_card_lt {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) : (Finset.univ \ S).Nonempty ↔ S.card < Fintype.card V := by
  rw [Finset.sdiff_nonempty]
  refine ⟨fun hnot ↦ Finset.card_lt_card ⟨Finset.subset_univ S, hnot⟩, fun hlt hsub ↦ ?_⟩
  have heq : S = Finset.univ := Finset.Subset.antisymm (Finset.subset_univ S) hsub
  rw [heq, Finset.card_univ] at hlt; exact lt_irrefl _ hlt

private lemma choose_congr_pred {α : Sort*} {p₁ p₂ : α → Prop} (hp : p₁ = p₂)
    (h₁ : ∃ x, p₁ x) (h₂ : ∃ x, p₂ x) : h₁.choose = h₂.choose := by subst hp; rfl

/-- Single-step greedy sampling update inserting an unsampled vertex `y ∈ Finset.univ \ S` that
maximizes `score S` when `Finset.univ \ S` is nonempty, and leaving `Finset.univ` fixed. -/
def greedySampleStep {V : Type*} [Fintype V] [DecidableEq V]
    (score : Finset V → V → ℝ) (S : Finset V) : Finset V :=
  if h : (Finset.univ \ S).Nonempty then
    insert (Finset.exists_mem_eq_sup' h (score S)).choose S
  else
    S

/-- Definitional expansion of `greedySampleStep`. -/
theorem greedySampleStep_def {V : Type*} [Fintype V] [DecidableEq V]
    (score : Finset V → V → ℝ) (S : Finset V) :
    greedySampleStep score S =
      if h : (Finset.univ \ S).Nonempty then
        insert (Finset.exists_mem_eq_sup' h (score S)).choose S
      else S := by
  rw [greedySampleStep]

/-- `greedySampleStep` fixes the full vertex set `Finset.univ`. -/
@[simp]
theorem greedySampleStep_univ {V : Type*} [Fintype V] [DecidableEq V]
    (score : Finset V → V → ℝ) :
    greedySampleStep score Finset.univ = Finset.univ := by simp [greedySampleStep_def]

/-- Every greedy update contains the previous sampling set `S`. -/
theorem subset_greedySampleStep {V : Type*} [Fintype V] [DecidableEq V]
    (score : Finset V → V → ℝ) (S : Finset V) : S ⊆ greedySampleStep score S := by
  rw [greedySampleStep_def]; split_ifs
  · exact Finset.subset_insert _ _
  · exact Finset.Subset.rfl

/-- When unsampled vertices exist, `greedySampleStep score S` inserts a maximizer `yOpt` of
`score S` over `Finset.univ \ S`. -/
theorem greedySampleStep_mem_sdiff_and_ge {V : Type*} [Fintype V] [DecidableEq V]
    (score : Finset V → V → ℝ) {S : Finset V} (hS : (Finset.univ \ S).Nonempty) :
    ∃ yOpt ∈ Finset.univ \ S, greedySampleStep score S = insert yOpt S ∧
      ∀ y ∈ Finset.univ \ S, score S y ≤ score S yOpt := by
  have hspec := (Finset.exists_mem_eq_sup' hS (score S)).choose_spec
  refine ⟨(Finset.exists_mem_eq_sup' hS (score S)).choose, hspec.1, ?_, fun y hy ↦ ?_⟩
  · simp [greedySampleStep_def, hS]
  · rw [← hspec.2]; exact Finset.le_sup' (score S) hy

/-- Negating a cost criterion turns `greedySampleStep` into an unsampled-vertex minimizer. -/
theorem greedySampleStep_neg_mem_sdiff_and_le {V : Type*} [Fintype V] [DecidableEq V]
    (cost : Finset V → V → ℝ) {S : Finset V} (hS : (Finset.univ \ S).Nonempty) :
    ∃ yOpt ∈ Finset.univ \ S, greedySampleStep (fun A y ↦ -cost A y) S = insert yOpt S ∧
      ∀ y ∈ Finset.univ \ S, cost S yOpt ≤ cost S y := by
  obtain ⟨yOpt, hyOpt, hstep, hge⟩ := greedySampleStep_mem_sdiff_and_ge (fun A y ↦ -cost A y) hS
  exact ⟨yOpt, hyOpt, hstep, fun y hy ↦ neg_le_neg_iff.mp (hge y hy)⟩

/-- When `yOpt ∈ Finset.univ \ S` strictly dominates all other unsampled candidates under
`score S`, `greedySampleStep score S` equals `insert yOpt S`. -/
theorem greedySampleStep_eq_insert_of_strict_max {V : Type*} [Fintype V] [DecidableEq V]
    (score : Finset V → V → ℝ) {S : Finset V} {yOpt : V} (hyOpt : yOpt ∈ Finset.univ \ S)
    (hmax : ∀ y ∈ Finset.univ \ S, y ≠ yOpt → score S y < score S yOpt) :
    greedySampleStep score S = insert yOpt S := by
  obtain ⟨y', hy', hstep, hge⟩ := greedySampleStep_mem_sdiff_and_ge score ⟨yOpt, hyOpt⟩
  by_cases heq : y' = yOpt
  · rw [hstep, heq]
  · exact absurd (hge yOpt hyOpt) (not_le_of_gt (hmax y' hy' heq))

/-- Whenever `S.card < Fintype.card V`, `greedySampleStep score S` adds exactly one vertex. -/
theorem card_greedySampleStep_of_lt {V : Type*} [Fintype V] [DecidableEq V]
    (score : Finset V → V → ℝ) {S : Finset V} (hS : S.card < Fintype.card V) :
    (greedySampleStep score S).card = S.card + 1 := by
  obtain ⟨yOpt, hyOpt, hstep, _⟩ :=
    greedySampleStep_mem_sdiff_and_ge score ((sdiff_univ_nonempty_iff_card_lt S).mpr hS)
  rw [hstep, Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hyOpt).2]

/-- Iterated unified greedy sampling selector starting from `∅` under state-dependent vertex
score `score`. -/
def greedySample {V : Type*} [Fintype V] [DecidableEq V]
    (score : Finset V → V → ℝ) : ℕ → Finset V
  | 0 => ∅
  | m + 1 => greedySampleStep score (greedySample score m)

/-- Base step `greedySample score 0 = ∅`. -/
@[simp]
theorem greedySample_zero {V : Type*} [Fintype V] [DecidableEq V] (score : Finset V → V → ℝ) :
    greedySample score 0 = ∅ := by rw [greedySample]

/-- Successor step of `greedySample` applies `greedySampleStep`. -/
@[simp]
theorem greedySample_succ {V : Type*} [Fintype V] [DecidableEq V] (score : Finset V → V → ℝ)
    (m : ℕ) : greedySample score (m + 1) = greedySampleStep score (greedySample score m) := by
  rw [greedySample]

/-- Characterization of `greedySample` as `m`-fold iteration of `greedySampleStep` from `∅`. -/
theorem greedySample_eq_iterate {V : Type*} [Fintype V] [DecidableEq V]
    (score : Finset V → V → ℝ) (m : ℕ) :
    greedySample score m = (greedySampleStep score)^[m] ∅ := by
  induction m with
  | zero => simp
  | succ m ih => rw [greedySample_succ, ih, Function.iterate_succ_apply']

/-- The greedy sampling trajectory `m ↦ greedySample score m` is monotone with respect to `⊆`. -/
theorem greedySample_mono {V : Type*} [Fintype V] [DecidableEq V]
    (score : Finset V → V → ℝ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    greedySample score m₁ ⊆ greedySample score m₂ :=
  monotone_nat_of_le_succ (fun m ↦ by rw [greedySample_succ]; exact subset_greedySampleStep _ _) h

/-- After `m` greedy iterations, `(greedySample score m).card` equals `min m (Fintype.card V)`. -/
theorem card_greedySample {V : Type*} [Fintype V] [DecidableEq V]
    (score : Finset V → V → ℝ) (m : ℕ) :
    (greedySample score m).card = min m (Fintype.card V) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [greedySample_succ]
    by_cases hm : m < Fintype.card V
    · have hcard : (greedySample score m).card = m := by rw [ih, min_eq_left (le_of_lt hm)]
      have hlt : (greedySample score m).card < Fintype.card V := by rw [hcard]; exact hm
      rw [card_greedySampleStep_of_lt score hlt, hcard, min_eq_left (Nat.succ_le_of_lt hm)]
    · have hle : Fintype.card V ≤ m := le_of_not_gt hm
      have hcard : (greedySample score m).card = Fintype.card V := by rw [ih, min_eq_right hle]
      have huniv : greedySample score m = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hcard, Finset.card_univ])
      rw [huniv, greedySampleStep_univ, Finset.card_univ, min_eq_right (Nat.le_succ_of_le hle)]

/-- At every step `m < Fintype.card V`, `greedySample score (m + 1)` inserts an optimal unsampled
vertex maximizing `score (greedySample score m)`. -/
theorem greedySample_succ_mem_sdiff_and_ge {V : Type*} [Fintype V] [DecidableEq V]
    (score : Finset V → V → ℝ) {m : ℕ} (hm : m < Fintype.card V) :
    ∃ yOpt ∈ Finset.univ \ greedySample score m,
      greedySample score (m + 1) = insert yOpt (greedySample score m) ∧
        ∀ y ∈ Finset.univ \ greedySample score m,
          score (greedySample score m) y ≤ score (greedySample score m) yOpt := by
  have hlt : (greedySample score m).card < Fintype.card V := by
    rw [card_greedySample, min_eq_left (le_of_lt hm)]; exact hm
  rw [greedySample_succ]
  exact greedySampleStep_mem_sdiff_and_ge score ((sdiff_univ_nonempty_iff_card_lt _).mpr hlt)

/-- Any two vertex scores inducing the same pairwise order on `Finset.univ \ S` produce the exact
same greedy step `greedySampleStep`. -/
theorem greedySampleStep_congr_order {V : Type*} [Fintype V] [DecidableEq V]
    {score₁ score₂ : Finset V → V → ℝ} {S : Finset V}
    (hord : ∀ y₁ ∈ Finset.univ \ S, ∀ y₂ ∈ Finset.univ \ S,
      score₁ S y₁ ≤ score₁ S y₂ ↔ score₂ S y₁ ≤ score₂ S y₂) :
    greedySampleStep score₁ S = greedySampleStep score₂ S := by
  rw [greedySampleStep_def, greedySampleStep_def]
  split_ifs with h
  · congr 1
    refine choose_congr_pred ?_ (Finset.exists_mem_eq_sup' h (score₁ S))
      (Finset.exists_mem_eq_sup' h (score₂ S))
    funext y; apply propext
    refine ⟨fun ⟨hy, hmax⟩ ↦ ⟨hy, le_antisymm ?_ (Finset.le_sup' (score₂ S) hy)⟩,
      fun ⟨hy, hmax⟩ ↦ ⟨hy, le_antisymm ?_ (Finset.le_sup' (score₁ S) hy)⟩⟩
    · refine Finset.sup'_le h (score₂ S) fun z hz ↦ (hord z hz y hy).mp ?_
      rw [← hmax]; exact Finset.le_sup' (score₁ S) hz
    · refine Finset.sup'_le h (score₁ S) fun z hz ↦ (hord z hz y hy).mpr ?_
      rw [← hmax]; exact Finset.le_sup' (score₂ S) hz
  · rfl

/-- Order-equivalent vertex scores along the greedy trajectory produce identical `m`-step
sampling sets `greedySample score₁ m = greedySample score₂ m`. -/
theorem greedySample_congr_order {V : Type*} [Fintype V] [DecidableEq V]
    {score₁ score₂ : Finset V → V → ℝ} {m : ℕ}
    (hord : ∀ k < m, ∀ y₁ ∈ Finset.univ \ greedySample score₁ k,
      ∀ y₂ ∈ Finset.univ \ greedySample score₁ k,
        score₁ (greedySample score₁ k) y₁ ≤ score₁ (greedySample score₁ k) y₂ ↔
          score₂ (greedySample score₁ k) y₁ ≤ score₂ (greedySample score₁ k) y₂) :
    greedySample score₁ m = greedySample score₂ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have heq := ih fun k hk ↦ hord k (Nat.lt_succ_of_lt hk)
    rw [greedySample_succ, greedySample_succ, ← heq]
    exact greedySampleStep_congr_order (hord m (Nat.lt_succ_self m))

/-- Composing a greedy score with any state-dependent strictly increasing transformation preserves
every single-step greedy update. -/
theorem greedySampleStep_comp_strictMono {V : Type*} [Fintype V] [DecidableEq V]
    (score : Finset V → V → ℝ) {φ : Finset V → ℝ → ℝ} (hφ : ∀ S, StrictMono (φ S))
    (S : Finset V) :
    greedySampleStep (fun A y ↦ φ A (score A y)) S = greedySampleStep score S :=
  greedySampleStep_congr_order fun _ _ _ _ ↦ (hφ S).le_iff_le

/-- Composing a greedy score with any state-dependent strictly increasing transformation preserves
the entire greedy sampling trajectory. -/
theorem greedySample_comp_strictMono {V : Type*} [Fintype V] [DecidableEq V]
    (score : Finset V → V → ℝ) {φ : Finset V → ℝ → ℝ} (hφ : ∀ S, StrictMono (φ S)) (m : ℕ) :
    greedySample (fun A y ↦ φ A (score A y)) m = greedySample score m :=
  greedySample_congr_order fun k _ _ _ _ _ ↦ (hφ (greedySample _ k)).le_iff_le

/-- Composing a minimization cost with any state-dependent strictly decreasing transformation
produces the exact same greedy trajectory as negating the cost. -/
theorem greedySample_comp_strictAnti {V : Type*} [Fintype V] [DecidableEq V]
    (cost : Finset V → V → ℝ) {ψ : Finset V → ℝ → ℝ} (hψ : ∀ S, StrictAnti (ψ S)) (m : ℕ) :
    greedySample (fun A y ↦ ψ A (cost A y)) m = greedySample (fun A y ↦ -cost A y) m :=
  greedySample_congr_order fun k _ _ _ _ _ ↦
    (hψ (greedySample _ k)).le_iff_ge.trans neg_le_neg_iff.symm

/-- Under set-dependent `ε(S) = maxCovParam T S`, the initial greedy score at `S₀ = ∅` vanishes
for every vertex `y`. -/
theorem maxCovGain_maxCovParam_empty {V : Type*} [Fintype V] (T : Matrix V V ℂ) (y : V) :
    maxCovGain T (maxCovParam T ∅) ∅ y = 0 := by simp

/-- Iterated unified greedy sampling selector starting from an arbitrary initial set `S₀`. -/
def greedySampleFrom {V : Type*} [Fintype V] [DecidableEq V]
    (score : Finset V → V → ℝ) (S₀ : Finset V) (m : ℕ) : Finset V :=
  (greedySampleStep score)^[m] S₀

/-- Base case `greedySampleFrom score S₀ 0 = S₀`. -/
@[simp]
theorem greedySampleFrom_zero {V : Type*} [Fintype V] [DecidableEq V]
    (score : Finset V → V → ℝ) (S₀ : Finset V) : greedySampleFrom score S₀ 0 = S₀ := by
  rw [greedySampleFrom, Function.iterate_zero_apply]

/-- Successor step `greedySampleFrom score S₀ (m + 1)`. -/
@[simp]
theorem greedySampleFrom_succ {V : Type*} [Fintype V] [DecidableEq V]
    (score : Finset V → V → ℝ) (S₀ : Finset V) (m : ℕ) :
    greedySampleFrom score S₀ (m + 1) = greedySampleStep score (greedySampleFrom score S₀ m) := by
  rw [greedySampleFrom, greedySampleFrom, Function.iterate_succ_apply']

/-- Starting from `∅`, `greedySampleFrom` reduces to `greedySample`. -/
theorem greedySample_eq_greedySampleFrom_empty {V : Type*} [Fintype V] [DecidableEq V]
    (score : Finset V → V → ℝ) (m : ℕ) :
    greedySample score m = greedySampleFrom score ∅ m := by
  rw [greedySample_eq_iterate, greedySampleFrom]

/-- Order-equivalent vertex scores along `greedySampleFrom` yield identical trajectories from any
initial set `S₀`. -/
theorem greedySampleFrom_congr_order {V : Type*} [Fintype V] [DecidableEq V]
    {score₁ score₂ : Finset V → V → ℝ} {S₀ : Finset V} {m : ℕ}
    (hord : ∀ k < m, ∀ y₁ ∈ Finset.univ \ greedySampleFrom score₁ S₀ k,
      ∀ y₂ ∈ Finset.univ \ greedySampleFrom score₁ S₀ k,
        score₁ (greedySampleFrom score₁ S₀ k) y₁ ≤ score₁ (greedySampleFrom score₁ S₀ k) y₂ ↔
          score₂ (greedySampleFrom score₁ S₀ k) y₁ ≤
            score₂ (greedySampleFrom score₁ S₀ k) y₂) :
    greedySampleFrom score₁ S₀ m = greedySampleFrom score₂ S₀ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have heq := ih fun k hk ↦ hord k (Nat.lt_succ_of_lt hk)
    rw [greedySampleFrom_succ, greedySampleFrom_succ, ← heq]
    exact greedySampleStep_congr_order (hord m (Nat.lt_succ_self m))

/-- Fast greedy fractional localization sampling sequence instantiating the unified greedy
selector with `maxCovGain (fracLocalizationMatrix Fα w) ε`. -/
def maxCovGreedySample {V : Type*} [Fintype V] [DecidableEq V]
    (Fα : unitaryGroup V ℂ) (w : V → ℝ) (ε : ℝ) (m : ℕ) : Finset V :=
  greedySample (maxCovGain (fracLocalizationMatrix Fα w) ε) m

/-- Definitional expansion of `maxCovGreedySample`. -/
theorem maxCovGreedySample_def {V : Type*} [Fintype V] [DecidableEq V]
    (Fα : unitaryGroup V ℂ) (w : V → ℝ) (ε : ℝ) (m : ℕ) :
    maxCovGreedySample Fα w ε m =
      greedySample (maxCovGain (fracLocalizationMatrix Fα w) ε) m := by
  rw [maxCovGreedySample]

/-- Initial empty sampling set of `maxCovGreedySample`. -/
@[simp]
theorem maxCovGreedySample_zero {V : Type*} [Fintype V] [DecidableEq V]
    (Fα : unitaryGroup V ℂ) (w : V → ℝ) (ε : ℝ) :
    maxCovGreedySample Fα w ε 0 = ∅ := by simp [maxCovGreedySample_def]

/-- Single-iteration update rule of `maxCovGreedySample`. -/
theorem maxCovGreedySample_succ {V : Type*} [Fintype V] [DecidableEq V]
    (Fα : unitaryGroup V ℂ) (w : V → ℝ) (ε : ℝ) (m : ℕ) :
    maxCovGreedySample Fα w ε (m + 1) =
      greedySampleStep (maxCovGain (fracLocalizationMatrix Fα w) ε)
        (maxCovGreedySample Fα w ε m) := by
  simp [maxCovGreedySample_def]

/-- Monotonicity of `maxCovGreedySample` across greedy iterations. -/
theorem maxCovGreedySample_mono {V : Type*} [Fintype V] [DecidableEq V]
    (Fα : unitaryGroup V ℂ) (w : V → ℝ) (ε : ℝ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    maxCovGreedySample Fα w ε m₁ ⊆ maxCovGreedySample Fα w ε m₂ := by
  rw [maxCovGreedySample_def, maxCovGreedySample_def]; exact greedySample_mono _ h

/-- Cardinality of `maxCovGreedySample Fα w ε m` equals `min m (Fintype.card V)`. -/
theorem card_maxCovGreedySample {V : Type*} [Fintype V] [DecidableEq V]
    (Fα : unitaryGroup V ℂ) (w : V → ℝ) (ε : ℝ) (m : ℕ) :
    (maxCovGreedySample Fα w ε m).card = min m (Fintype.card V) := by
  rw [maxCovGreedySample_def, card_greedySample]

/-- Step-optimality of `maxCovGreedySample`: each step `m < Fintype.card V` inserts an unsampled
vertex maximizing `maxCovGain (fracLocalizationMatrix Fα w) ε`. -/
theorem maxCovGreedySample_succ_mem_sdiff_and_ge {V : Type*} [Fintype V] [DecidableEq V]
    (Fα : unitaryGroup V ℂ) (w : V → ℝ) (ε : ℝ) {m : ℕ} (hm : m < Fintype.card V) :
    ∃ yOpt ∈ Finset.univ \ maxCovGreedySample Fα w ε m,
      maxCovGreedySample Fα w ε (m + 1) = insert yOpt (maxCovGreedySample Fα w ε m) ∧
        ∀ y ∈ Finset.univ \ maxCovGreedySample Fα w ε m,
          maxCovGain (fracLocalizationMatrix Fα w) ε (maxCovGreedySample Fα w ε m) y ≤
            maxCovGain (fracLocalizationMatrix Fα w) ε (maxCovGreedySample Fα w ε m) yOpt := by
  simp only [maxCovGreedySample_def]
  exact greedySample_succ_mem_sdiff_and_ge _ hm

/-- Total column-support evaluations across `m` iterations of `maxCovGreedySample` never exceed
`m` times the number of nonzero entries in `fracLocalizationMatrix Fα w`. -/
theorem sum_range_maxCovGreedySample_colSupport_le {V : Type*} [Fintype V] [DecidableEq V]
    (Fα : unitaryGroup V ℂ) (w : V → ℝ) (ε : ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m,
        ∑ y ∈ Finset.univ \ maxCovGreedySample Fα w ε k,
          (colSupportFinset (fracLocalizationMatrix Fα w) y).card ≤
      m * (matrixSupportFinset (fracLocalizationMatrix Fα w)).card :=
  sum_range_colSupport_sdiff_le_mul_support_card (fracLocalizationMatrix Fα w)
    (maxCovGreedySample Fα w ε) m

end Papers.arxiv_2605_26180
