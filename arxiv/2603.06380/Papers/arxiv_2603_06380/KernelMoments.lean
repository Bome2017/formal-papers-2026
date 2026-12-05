module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Abhisek Ganguly, Santosh Ansumali, and Sauro Succi, "Kinetic-based regularization: Learning spatial
derivatives and PDE applications", arXiv:2603.06380, https://arxiv.org/abs/2603.06380v1. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2603_06380/README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Discrete Moments and Gaussian KBR Lagrange Multipliers

This module formalizes the discrete moment functionals, second-moment error bounds, and
existence and uniqueness of the first-moment Lagrange multiplier for normalized 1D Gaussian
kinetic-based regularization (KBR) kernel weights on a finite stencil `x : ι → ℝ`, reusing
`RadialBasis.gaussianKernel` from
`PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic`.

## Main declarations

* `Papers.arxiv_2603_06380.weightSum`, `Papers.arxiv_2603_06380.firstMoment`,
  `Papers.arxiv_2603_06380.secondMomentError`,
  `Papers.arxiv_2603_06380.IsFirstMomentConsistent`: discrete zeroth and first moments,
  second-moment error $\Theta(x_0)$, and first-moment consistency predicate.
* `Papers.arxiv_2603_06380.secondMomentError_eq_sum_mul_sub_sq`,
  `Papers.arxiv_2603_06380.secondMomentError_eq_sum_sq_sub`,
  `Papers.arxiv_2603_06380.secondMomentError_nonneg`,
  `Papers.arxiv_2603_06380.secondMomentError_pos_of_strictPos`,
  `Papers.arxiv_2603_06380.
    secondMomentError_eq_zero_of_isFirstMomentConsistent_of_nonneg_of_forall_le`,
  `Papers.arxiv_2603_06380.
    secondMomentError_eq_zero_of_isFirstMomentConsistent_of_nonneg_of_forall_ge`,
  `Papers.arxiv_2603_06380.exists_signed_isFirstMomentConsistent_secondMomentError_ne_zero`:
  variance representation, nonnegativity, strict positivity of $\Theta(x_0)$ for non-constant
  stencils, vanishing at extremal nodes under nonnegative weights, and signed weight witnesses.
* `Papers.arxiv_2603_06380.not_isFirstMomentConsistent_of_pos_at_min`,
  `Papers.arxiv_2603_06380.not_isFirstMomentConsistent_of_pos_at_max`: impossibility of positive
  weights matching extremal stencil endpoints.
* `Papers.arxiv_2603_06380.kbrWeightedSum`,
  `Papers.arxiv_2603_06380.kbrWeightedSum_quadratic_norm`,
  `Papers.arxiv_2603_06380.kbrWeightedSum_quadratic`: weighted KBR predictor `∑ i, φ (x i) * P i`
  and its exact quadratic bias expansions.
* `Papers.arxiv_2603_06380.gaussianUnnorm`, `Papers.arxiv_2603_06380.gaussianUnnorm_def`,
  `Papers.arxiv_2603_06380.gaussianKBRWeight`: unnormalized (via `RadialBasis.gaussianKernel`)
  and normalized 1D Gaussian KBR weights.
* `Papers.arxiv_2603_06380.hasDerivAt_firstMoment_gaussianKBRWeight`,
  `Papers.arxiv_2603_06380.strictMono_firstMoment_gaussianKBRWeight`,
  `Papers.arxiv_2603_06380.tendsto_firstMoment_gaussianKBRWeight_atTop`,
  `Papers.arxiv_2603_06380.tendsto_firstMoment_gaussianKBRWeight_atBot`: exact derivative identity
  in terms of `secondMomentError`, strict monotonicity, and asymptotic limits to the stencil
  supremum and infimum.
* `Papers.arxiv_2603_06380.existsUnique_isFirstMomentConsistent_gaussianKBRWeight`,
  `Papers.arxiv_2603_06380.exists_isFirstMomentConsistent_gaussianKBRWeight_iff`,
  `Papers.arxiv_2603_06380.existsUnique_lagrangeMultiplier_gaussianKBRWeight`: existence,
  uniqueness, and open convex hull characterization of the Lagrange multiplier $\tilde{x}$,
  together with strict positivity of $\Theta(x_0)$.
* `Papers.arxiv_2603_06380.gaussianKBRWeight_const_stencil`,
  `Papers.arxiv_2603_06380.secondMomentError_gaussianKBRWeight_const_stencil`: constant-stencil
  degeneracy yielding uniform weights `(Fintype.card ι : ℝ)⁻¹`, first-moment consistency, and
  zero second-moment error.
* `Papers.arxiv_2603_06380.firstMoment_gaussianKBRWeight_offCenter_witness`,
  `Papers.arxiv_2603_06380.lagrangeMultiplier_gaussianKBRWeight_offCenter_witness`: concrete
  3-point witness showing that uncorrected Gaussian weights fail first-moment consistency at
  `x₀ = 1 / 2` while a unique consistent multiplier exists.

## Source correspondence

All references are to `iclr2026_conference.tex`:
* Section 2 (Methodology, lines 83–96) and Appendix A.1 (`\label{asec:secendordercorrection}`,
  lines 274–339): discrete moment consistency, `secondMomentError`,
  and existence/uniqueness of the Lagrange multiplier $\tilde{x}$.
* Appendix A.2 (`\label{asec:explicit}`, lines 343–481):
  uncorrected vs. corrected first-moment predictions and positivity of $\Theta(x_0)$.
* Appendix A.3 (`\label{asec:implicit}`, lines 485–575):
  moment consistency enforcement in the implicit derivative scheme.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_06380

open Filter
open scoped Topology

/-! ### 1. Discrete Moments and Second-Moment Error -/

private lemma exists_ne_of_exists_ne_pair {ι : Type*} {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j)
    (x₀ : ℝ) : ∃ k : ι, x k ≠ x₀ := by
  obtain ⟨i, j, hij⟩ := hx
  have hne : x i ≠ x₀ ∨ x j ≠ x₀ := by
    by_contra hcon
    push Not at hcon
    exact hij (hcon.1.trans hcon.2.symm)
  exact hne.elim (fun hi ↦ ⟨i, hi⟩) (fun hj ↦ ⟨j, hj⟩)

section DiscreteMoments

variable {ι : Type*} [Fintype ι]

/-- Discrete zeroth moment (sum of kernel weights) `∑ i, P i`. -/
def weightSum (P : ι → ℝ) : ℝ := ∑ i, P i

/-- Definitional formula for `weightSum`. -/
theorem weightSum_def (P : ι → ℝ) : weightSum P = ∑ i, P i := rfl

/-- The `weightSum` of the zero weight function is `0`. -/
@[simp, grind =]
theorem weightSum_zero : weightSum (0 : ι → ℝ) = 0 := by
  simp [weightSum_def]

/-- Additivity of `weightSum` in the weight function. -/
@[simp, grind =]
theorem weightSum_add (P Q : ι → ℝ) : weightSum (P + Q) = weightSum P + weightSum Q := by
  simp [weightSum_def, Finset.sum_add_distrib]

/-- Scalar homogeneity of `weightSum` in the weight function. -/
@[simp, grind =]
theorem weightSum_smul (c : ℝ) (P : ι → ℝ) : weightSum (c • P) = c * weightSum P := by
  simp [weightSum_def, Finset.mul_sum]

/-- Discrete first moment `∑ i, x i * P i` of node positions `x` under weights `P`. -/
def firstMoment (x P : ι → ℝ) : ℝ := ∑ i, x i * P i

/-- Definitional formula for `firstMoment`. -/
theorem firstMoment_def (x P : ι → ℝ) : firstMoment x P = ∑ i, x i * P i := rfl

/-- The `firstMoment` under zero weights is `0`. -/
@[simp, grind =]
theorem firstMoment_zero_right (x : ι → ℝ) : firstMoment x 0 = 0 := by
  simp [firstMoment_def]

/-- The `firstMoment` of a constant node map `fun _ ↦ c` is `c * weightSum P`. -/
@[simp]
theorem firstMoment_const_left (c : ℝ) (P : ι → ℝ) :
    firstMoment (fun _ ↦ c) P = c * weightSum P := by
  simp [firstMoment_def, weightSum_def, Finset.mul_sum]

/-- Additivity of `firstMoment` in the weight function. -/
@[simp, grind =]
theorem firstMoment_add_right (x P Q : ι → ℝ) :
    firstMoment x (P + Q) = firstMoment x P + firstMoment x Q := by
  simp [firstMoment_def, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `firstMoment` in the weight function. -/
@[simp, grind =]
theorem firstMoment_smul_right (x : ι → ℝ) (c : ℝ) (P : ι → ℝ) :
    firstMoment x (c • P) = c * firstMoment x P := by
  simp [firstMoment_def, Finset.mul_sum, mul_left_comm]

/-- Negating the node coordinates negates `firstMoment`. -/
@[simp, grind =]
theorem firstMoment_neg_left (x P : ι → ℝ) : firstMoment (-x) P = -firstMoment x P := by
  simp [firstMoment_def, Finset.sum_neg_distrib]

/-- Second-moment error `∑ i, (x i ^ 2 - x₀ ^ 2) * P i` at evaluation point `x₀`. -/
def secondMomentError (x P : ι → ℝ) (x₀ : ℝ) : ℝ := ∑ i, (x i ^ 2 - x₀ ^ 2) * P i

/-- Definitional formula for `secondMomentError`. -/
theorem secondMomentError_def (x P : ι → ℝ) (x₀ : ℝ) :
    secondMomentError x P x₀ = ∑ i, (x i ^ 2 - x₀ ^ 2) * P i := rfl

/-- The `secondMomentError` under zero weights is `0`. -/
@[simp, grind =]
theorem secondMomentError_zero_right (x : ι → ℝ) (x₀ : ℝ) :
    secondMomentError x 0 x₀ = 0 := by
  simp [secondMomentError_def]

/-- The `secondMomentError` of a constant stencil equal to `x₀` is `0`. -/
@[simp]
theorem secondMomentError_const (x₀ : ℝ) (P : ι → ℝ) :
    secondMomentError (fun _ ↦ x₀) P x₀ = 0 := by
  simp [secondMomentError_def]

/-- First-moment consistency at `x₀`: normalized weights (`weightSum P = 1`) reproducing
the evaluation point (`firstMoment x P = x₀`). -/
def IsFirstMomentConsistent (x P : ι → ℝ) (x₀ : ℝ) : Prop :=
  weightSum P = 1 ∧ firstMoment x P = x₀

/-- Definitional equality for `IsFirstMomentConsistent`. -/
theorem isFirstMomentConsistent_def (x P : ι → ℝ) (x₀ : ℝ) :
    IsFirstMomentConsistent x P x₀ = (weightSum P = 1 ∧ firstMoment x P = x₀) := rfl

/-- Unfolding characterization of `IsFirstMomentConsistent`. -/
@[simp, grind =]
theorem isFirstMomentConsistent_iff (x P : ι → ℝ) (x₀ : ℝ) :
    IsFirstMomentConsistent x P x₀ ↔ weightSum P = 1 ∧ firstMoment x P = x₀ := Iff.rfl

/-- Under normalized weights (`weightSum P = 1`), `secondMomentError x P x₀` equals
`(∑ i, x i ^ 2 * P i) - x₀ ^ 2`. -/
theorem secondMomentError_eq_sum_mul_sub_sq {x P : ι → ℝ} (hsum : weightSum P = 1) (x₀ : ℝ) :
    secondMomentError x P x₀ = (∑ i, x i ^ 2 * P i) - x₀ ^ 2 := by
  rw [secondMomentError_def]
  rw [weightSum_def] at hsum
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one]

/-- Under first-moment consistency at `x₀`, `secondMomentError x P x₀` equals the weighted
squared deviation `∑ i, (x i - x₀) ^ 2 * P i`. -/
theorem secondMomentError_eq_sum_sq_sub {x P : ι → ℝ} {x₀ : ℝ}
    (h : IsFirstMomentConsistent x P x₀) :
    secondMomentError x P x₀ = ∑ i, (x i - x₀) ^ 2 * P i := by
  rcases h with ⟨hsum, hfirst⟩
  rw [weightSum_def] at hsum
  rw [firstMoment_def] at hfirst
  rw [secondMomentError_def]
  have hexpand : ∀ i, (x i - x₀) ^ 2 * P i =
      (x i ^ 2 - x₀ ^ 2) * P i - 2 * x₀ * (x i * P i) + 2 * x₀ ^ 2 * P i := fun i ↦ by ring
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hfirst, hsum]
  ring

/-- Nonnegative first-moment consistent weights have nonnegative second-moment error. -/
theorem secondMomentError_nonneg {x P : ι → ℝ} {x₀ : ℝ}
    (h : IsFirstMomentConsistent x P x₀) (hP : ∀ i, 0 ≤ P i) :
    0 ≤ secondMomentError x P x₀ := by
  rw [secondMomentError_eq_sum_sq_sub h]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (hP i)

/-- Strictly positive first-moment consistent weights on a non-constant stencil `x` have
strictly positive second-moment error `0 < secondMomentError x P x₀`. -/
theorem secondMomentError_pos_of_strictPos {x P : ι → ℝ} {x₀ : ℝ}
    (h : IsFirstMomentConsistent x P x₀) (hP : ∀ i, 0 < P i) (hx : ∃ i j, x i ≠ x j) :
    0 < secondMomentError x P x₀ := by
  rw [secondMomentError_eq_sum_sq_sub h]
  obtain ⟨k, hk⟩ := exists_ne_of_exists_ne_pair hx x₀
  refine Finset.sum_pos' (fun m _ ↦ mul_nonneg (sq_nonneg _) (hP m).le) ⟨k, Finset.mem_univ k, ?_⟩
  exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hk)) (hP k)

/-- Nonnegative first-moment consistent weights force `secondMomentError x Q (x i) = 0`
whenever `x i` is a minimum stencil node (`∀ j, x i ≤ x j`). -/
theorem secondMomentError_eq_zero_of_isFirstMomentConsistent_of_nonneg_of_forall_le
    {x Q : ι → ℝ} {i : ι} (hcons : IsFirstMomentConsistent x Q (x i))
    (hQ : ∀ j, 0 ≤ Q j) (hle : ∀ j, x i ≤ x j) :
    secondMomentError x Q (x i) = 0 := by
  have hlin : ∑ j, (x j - x i) * Q j = 0 := by
    rcases hcons with ⟨hsum, hfirst⟩
    rw [weightSum_def] at hsum; rw [firstMoment_def] at hfirst
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hfirst, hsum]
    ring
  have hterm : ∀ j ∈ Finset.univ, (x j - x i) * Q j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (sub_nonneg.mpr (hle j)) (hQ j)).mp hlin
  rw [secondMomentError_eq_sum_sq_sub hcons]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  calc
    (x j - x i) ^ 2 * Q j = (x j - x i) * ((x j - x i) * Q j) := by ring
    _ = 0 := by rw [hterm j hj, mul_zero]

/-- Nonnegative first-moment consistent weights force `secondMomentError x Q (x i) = 0`
whenever `x i` is a maximum stencil node (`∀ j, x j ≤ x i`). -/
theorem secondMomentError_eq_zero_of_isFirstMomentConsistent_of_nonneg_of_forall_ge
    {x Q : ι → ℝ} {i : ι} (hcons : IsFirstMomentConsistent x Q (x i))
    (hQ : ∀ j, 0 ≤ Q j) (hge : ∀ j, x j ≤ x i) :
    secondMomentError x Q (x i) = 0 := by
  have hlin : ∑ j, (x i - x j) * Q j = 0 := by
    rcases hcons with ⟨hsum, hfirst⟩
    rw [weightSum_def] at hsum; rw [firstMoment_def] at hfirst
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hfirst, hsum]
    ring
  have hterm : ∀ j ∈ Finset.univ, (x i - x j) * Q j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (sub_nonneg.mpr (hge j)) (hQ j)).mp hlin
  rw [secondMomentError_eq_sum_sq_sub hcons]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  calc
    (x j - x i) ^ 2 * Q j = -(x j - x i) * ((x i - x j) * Q j) := by ring
    _ = 0 := by rw [hterm j hj, mul_zero]

/-- On `![0, 1, 2]`, signed weights attain first-moment consistency with nonzero
second-moment error at every stencil node `i : Fin 3`. -/
theorem exists_signed_isFirstMomentConsistent_secondMomentError_ne_zero :
    let x : Fin 3 → ℝ := ![0, 1, 2]
    ∀ i : Fin 3, ∃ q : Fin 3 → ℝ,
      IsFirstMomentConsistent x q (x i) ∧ secondMomentError x q (x i) ≠ 0 := by
  intro x i
  fin_cases i
  · exact ⟨![2, -2, 1], ⟨by norm_num [x, weightSum_def, Fin.sum_univ_three],
      by norm_num [x, firstMoment_def, Fin.sum_univ_three]⟩,
      by norm_num [x, secondMomentError_def, Fin.sum_univ_three]⟩
  · exact ⟨![1, -1, 1], ⟨by norm_num [x, weightSum_def, Fin.sum_univ_three],
      by norm_num [x, firstMoment_def, Fin.sum_univ_three]⟩,
      by norm_num [x, secondMomentError_def, Fin.sum_univ_three]⟩
  · exact ⟨![1, -2, 2], ⟨by norm_num [x, weightSum_def, Fin.sum_univ_three],
      by norm_num [x, firstMoment_def, Fin.sum_univ_three]⟩,
      by norm_num [x, secondMomentError_def, Fin.sum_univ_three]⟩

/-- Strictly positive weights on a non-constant stencil cannot satisfy first-moment consistency
at any point `x₀` satisfying `∀ i, x₀ ≤ x i`. -/
theorem not_isFirstMomentConsistent_of_pos_of_forall_le {x P : ι → ℝ} {x₀ : ℝ}
    (hP : ∀ i, 0 < P i) (hx : ∃ i j, x i ≠ x j) (hle : ∀ i, x₀ ≤ x i) :
    ¬ IsFirstMomentConsistent x P x₀ := by
  intro ⟨hsum, hfirst⟩
  rw [weightSum_def] at hsum
  rw [firstMoment_def] at hfirst
  obtain ⟨k, hk⟩ := exists_ne_of_exists_ne_pair hx x₀
  have hk_gt : x₀ < x k := lt_of_le_of_ne (hle k) hk.symm
  have hpos : 0 < ∑ m, (x m - x₀) * P m :=
    Finset.sum_pos' (fun m _ ↦ mul_nonneg (sub_nonneg.mpr (hle m)) (hP m).le)
      ⟨k, Finset.mem_univ k, mul_pos (sub_pos.mpr hk_gt) (hP k)⟩
  have hzero : ∑ m, (x m - x₀) * P m = 0 := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hfirst, hsum]
    ring
  linarith

/-- Strictly positive weights on a non-constant stencil cannot satisfy first-moment consistency
at any point `x₀` satisfying `∀ i, x i ≤ x₀`. -/
theorem not_isFirstMomentConsistent_of_pos_of_forall_ge {x P : ι → ℝ} {x₀ : ℝ}
    (hP : ∀ i, 0 < P i) (hx : ∃ i j, x i ≠ x j) (hge : ∀ i, x i ≤ x₀) :
    ¬ IsFirstMomentConsistent x P x₀ := by
  intro ⟨hsum, hfirst⟩
  rw [weightSum_def] at hsum
  rw [firstMoment_def] at hfirst
  obtain ⟨k, hk⟩ := exists_ne_of_exists_ne_pair hx x₀
  have hk_lt : x k < x₀ := lt_of_le_of_ne (hge k) hk
  have hpos : 0 < ∑ m, (x₀ - x m) * P m :=
    Finset.sum_pos' (fun m _ ↦ mul_nonneg (sub_nonneg.mpr (hge m)) (hP m).le)
      ⟨k, Finset.mem_univ k, mul_pos (sub_pos.mpr hk_lt) (hP k)⟩
  have hzero : ∑ m, (x₀ - x m) * P m = 0 := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hfirst, hsum]
    ring
  linarith

/-- Strictly positive weights on a non-constant stencil cannot attain first-moment consistency
at the minimum stencil node `Finset.univ.inf' Finset.univ_nonempty x`. -/
theorem not_isFirstMomentConsistent_of_pos_at_min [Nonempty ι] {x P : ι → ℝ}
    (hP : ∀ i, 0 < P i) (hx : ∃ i j, x i ≠ x j) :
    ¬ IsFirstMomentConsistent x P (Finset.univ.inf' Finset.univ_nonempty x) :=
  not_isFirstMomentConsistent_of_pos_of_forall_le hP hx
    fun i ↦ Finset.inf'_le x (Finset.mem_univ i)

/-- Strictly positive weights on a non-constant stencil cannot attain first-moment consistency
at the maximum stencil node `Finset.univ.sup' Finset.univ_nonempty x`. -/
theorem not_isFirstMomentConsistent_of_pos_at_max [Nonempty ι] {x P : ι → ℝ}
    (hP : ∀ i, 0 < P i) (hx : ∃ i j, x i ≠ x j) :
    ¬ IsFirstMomentConsistent x P (Finset.univ.sup' Finset.univ_nonempty x) :=
  not_isFirstMomentConsistent_of_pos_of_forall_ge hP hx
    fun i ↦ Finset.le_sup' x (Finset.mem_univ i)

/-- Weighted KBR predictor `∑ i, φ (x i) * P i` for a scalar field `φ` on stencil `x` with
weights `P`. Gives the uncorrected predictor `φ^{(0)}` when `weightSum P = 1` and the first-order
corrected predictor `φ^{(1)}` when `IsFirstMomentConsistent x P x₀`. -/
def kbrWeightedSum (x : ι → ℝ) (φ : ℝ → ℝ) (P : ι → ℝ) : ℝ :=
  ∑ i, φ (x i) * P i

/-- Definitional formula for `kbrWeightedSum`. -/
theorem kbrWeightedSum_def (x : ι → ℝ) (φ : ℝ → ℝ) (P : ι → ℝ) :
    kbrWeightedSum x φ P = ∑ i, φ (x i) * P i := rfl

/-- `kbrWeightedSum` of the zero function vanishes. -/
@[simp, grind =]
theorem kbrWeightedSum_zero (x : ι → ℝ) (P : ι → ℝ) :
    kbrWeightedSum x (fun _ ↦ 0) P = 0 := by
  simp [kbrWeightedSum_def]

/-- `kbrWeightedSum` of a constant function `c` equals `c * weightSum P`. -/
@[simp]
theorem kbrWeightedSum_const (x : ι → ℝ) (c : ℝ) (P : ι → ℝ) :
    kbrWeightedSum x (fun _ ↦ c) P = c * weightSum P := by
  simp [kbrWeightedSum_def, weightSum_def, Finset.mul_sum]

/-- Additivity of `kbrWeightedSum` in the scalar field `φ`. -/
@[simp]
theorem kbrWeightedSum_add (x : ι → ℝ) (φ ψ : ℝ → ℝ) (P : ι → ℝ) :
    kbrWeightedSum x (fun t ↦ φ t + ψ t) P = kbrWeightedSum x φ P + kbrWeightedSum x ψ P := by
  simp [kbrWeightedSum_def, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `kbrWeightedSum` in the scalar field `φ`. -/
@[simp]
theorem kbrWeightedSum_smul (x : ι → ℝ) (c : ℝ) (φ : ℝ → ℝ) (P : ι → ℝ) :
    kbrWeightedSum x (fun t ↦ c * φ t) P = c * kbrWeightedSum x φ P := by
  simp [kbrWeightedSum_def, Finset.mul_sum, mul_assoc]

/-- Quadratic expansion of `kbrWeightedSum` under normalized weights (`weightSum P = 1`):
`∑ i, (a + b * x_i + c * x_i^2) * P_i = (a + b * x₀ + c * x₀^2) + b * (x̂₀ - x₀) + c * Θ^{(0)}`.
-/
theorem kbrWeightedSum_quadratic_norm {x P : ι → ℝ} (hsum : weightSum P = 1)
    (a b c x₀ : ℝ) :
    kbrWeightedSum x (fun t ↦ a + b * t + c * t ^ 2) P =
      (a + b * x₀ + c * x₀ ^ 2) + b * (firstMoment x P - x₀) +
        c * secondMomentError x P x₀ := by
  rw [kbrWeightedSum_def, weightSum_def] at *; rw [firstMoment_def, secondMomentError_def]
  have hterm : ∀ i, (a + b * x i + c * x i ^ 2) * P i =
      a * P i + b * (x i * P i) + c * ((x i ^ 2 - x₀ ^ 2) * P i) + c * x₀ ^ 2 * P i :=
    fun i ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
  ring

/-- Quadratic expansion of `kbrWeightedSum` under first-moment consistency at `x₀`:
`φ^{(1)}(x₀) = φ(x₀) + c * Θ(x₀)`. -/
theorem kbrWeightedSum_quadratic {x P : ι → ℝ} {x₀ : ℝ}
    (hcons : IsFirstMomentConsistent x P x₀) (a b c : ℝ) :
    kbrWeightedSum x (fun t ↦ a + b * t + c * t ^ 2) P =
      (a + b * x₀ + c * x₀ ^ 2) + c * secondMomentError x P x₀ := by
  rw [kbrWeightedSum_quadratic_norm hcons.1 a b c x₀, hcons.2, sub_self, mul_zero, add_zero]

end DiscreteMoments

/-! ### 2. Normalized Gaussian KBR Kernel Weights and Lagrange Multipliers -/

section GaussianKBR

/-- Unnormalized Gaussian KBR kernel weight `exp(-(x i - xTilde)^2 / θ)` at evaluation
parameter `xTilde` and bandwidth `θ`, defined via `RadialBasis.gaussianKernel`. -/
noncomputable def gaussianUnnorm {ι : Type*} (x : ι → ℝ) (θ xTilde : ℝ) (i : ι) : ℝ :=
  RadialBasis.gaussianKernel (1 / θ) (x i) xTilde

/-- Definitional formula for `gaussianUnnorm`. -/
theorem gaussianUnnorm_def {ι : Type*} (x : ι → ℝ) (θ xTilde : ℝ) (i : ι) :
    gaussianUnnorm x θ xTilde i = Real.exp (-((x i - xTilde) ^ 2) / θ) := by
  rw [gaussianUnnorm, RadialBasis.gaussianKernel_def, Real.norm_eq_abs, sq_abs]
  congr 1
  ring

/-- Negating both the stencil `x` and evaluation parameter `xTilde` preserves
`gaussianUnnorm`. -/
@[simp, grind =]
theorem gaussianUnnorm_neg_left {ι : Type*} (x : ι → ℝ) (θ xTilde : ℝ) (i : ι) :
    gaussianUnnorm (-x) θ (-xTilde) i = gaussianUnnorm x θ xTilde i := by
  simp only [gaussianUnnorm_def, Pi.neg_apply]
  congr 2
  ring

/-- Positivity of the unnormalized Gaussian KBR weight. -/
theorem gaussianUnnorm_pos {ι : Type*} (x : ι → ℝ) (θ xTilde : ℝ) (i : ι) :
    0 < gaussianUnnorm x θ xTilde i := by
  rw [gaussianUnnorm_def]
  exact Real.exp_pos _

/-- Normalized Gaussian KBR kernel weight
`exp(-(x i - xTilde)^2 / θ) / ∑ j, exp(-(x j - xTilde)^2 / θ)`. -/
noncomputable def gaussianKBRWeight {ι : Type*} [Fintype ι] (x : ι → ℝ) (θ xTilde : ℝ)
    (i : ι) : ℝ :=
  gaussianUnnorm x θ xTilde i / ∑ j, gaussianUnnorm x θ xTilde j

/-- Definitional formula for `gaussianKBRWeight`. -/
theorem gaussianKBRWeight_def {ι : Type*} [Fintype ι] (x : ι → ℝ) (θ xTilde : ℝ) (i : ι) :
    gaussianKBRWeight x θ xTilde i =
      gaussianUnnorm x θ xTilde i / ∑ j, gaussianUnnorm x θ xTilde j := rfl

/-- Negating both the stencil `x` and evaluation parameter `xTilde` preserves
`gaussianKBRWeight`. -/
@[simp, grind =]
theorem gaussianKBRWeight_neg_left {ι : Type*} [Fintype ι] (x : ι → ℝ) (θ xTilde : ℝ) :
    gaussianKBRWeight (-x) θ (-xTilde) = gaussianKBRWeight x θ xTilde := by
  ext i
  simp [gaussianKBRWeight_def]

private theorem sum_gaussianUnnorm_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℝ) (θ xTilde : ℝ) :
    0 < ∑ j, gaussianUnnorm x θ xTilde j :=
  Finset.sum_pos (fun j _ ↦ gaussianUnnorm_pos x θ xTilde j) Finset.univ_nonempty

/-- Every normalized Gaussian KBR weight is strictly positive when `ι` is nonempty. -/
theorem gaussianKBRWeight_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℝ) (θ xTilde : ℝ) (i : ι) :
    0 < gaussianKBRWeight x θ xTilde i :=
  div_pos (gaussianUnnorm_pos x θ xTilde i) (sum_gaussianUnnorm_pos x θ xTilde)

/-- The normalized Gaussian KBR weights sum to `1` when `ι` is nonempty. -/
@[simp, grind =]
theorem sum_gaussianKBRWeight_eq_one {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℝ) (θ xTilde : ℝ) :
    ∑ i, gaussianKBRWeight x θ xTilde i = 1 := by
  simp_rw [gaussianKBRWeight_def, ← Finset.sum_div]
  exact div_self (sum_gaussianUnnorm_pos x θ xTilde).ne'

/-- The `weightSum` of normalized Gaussian KBR weights equals `1` when `ι` is nonempty. -/
@[simp, grind =]
theorem weightSum_gaussianKBRWeight {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℝ) (θ xTilde : ℝ) :
    weightSum (gaussianKBRWeight x θ xTilde) = 1 := by
  rw [weightSum_def]
  exact sum_gaussianKBRWeight_eq_one x θ xTilde

private theorem hasDerivAt_gaussianUnnorm {ι : Type*} (x : ι → ℝ) (θ xTilde : ℝ) (i : ι) :
    HasDerivAt (fun t ↦ gaussianUnnorm x θ t i)
      ((2 / θ) * (x i - xTilde) * gaussianUnnorm x θ xTilde i) xTilde := by
  have hsub : HasDerivAt (fun t ↦ x i - t) (-1) xTilde := (hasDerivAt_id xTilde).const_sub (x i)
  have hsq : HasDerivAt (fun t ↦ (x i - t) ^ 2) (2 * (x i - xTilde) ^ 1 * (-1)) xTilde :=
    hsub.pow 2
  have hexp_arg : HasDerivAt (fun t ↦ -((x i - t) ^ 2) / θ)
      (-(2 * (x i - xTilde) ^ 1 * (-1)) / θ) xTilde :=
    hsq.neg.div_const θ
  have hexp := hexp_arg.exp
  have hfn : (fun t ↦ gaussianUnnorm x θ t i) = fun t ↦ Real.exp (-((x i - t) ^ 2) / θ) :=
    funext fun t ↦ gaussianUnnorm_def x θ t i
  have hder : (2 / θ) * (x i - xTilde) * gaussianUnnorm x θ xTilde i =
      Real.exp (-((x i - xTilde) ^ 2) / θ) * (-(2 * (x i - xTilde) ^ 1 * (-1)) / θ) := by
    rw [gaussianUnnorm_def]
    ring
  rw [hfn, hder]
  exact hexp

/-- Derivative of the Gaussian KBR first moment with respect to the Lagrange multiplier
`xTilde` when `ι` is nonempty: `d/dxTilde [firstMoment x (gaussianKBRWeight x θ xTilde)]` equals
`(2 / θ) * secondMomentError x P (firstMoment x P)` where `P = gaussianKBRWeight x θ xTilde`. -/
theorem hasDerivAt_firstMoment_gaussianKBRWeight {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℝ) (θ xTilde : ℝ) :
    HasDerivAt (fun t ↦ firstMoment x (gaussianKBRWeight x θ t))
      ((2 / θ) * secondMomentError x (gaussianKBRWeight x θ xTilde)
        (firstMoment x (gaussianKBRWeight x θ xTilde))) xTilde := by
  let num : ℝ → ℝ := fun t ↦ ∑ i, x i * gaussianUnnorm x θ t i
  let den : ℝ → ℝ := fun t ↦ ∑ j, gaussianUnnorm x θ t j
  let num' : ℝ := ∑ i, x i * ((2 / θ) * (x i - xTilde) * gaussianUnnorm x θ xTilde i)
  let den' : ℝ := ∑ j, (2 / θ) * (x j - xTilde) * gaussianUnnorm x θ xTilde j
  have hnum : HasDerivAt num num' xTilde :=
    HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_gaussianUnnorm x θ xTilde i).const_mul (x i)
  have hden : HasDerivAt den den' xTilde :=
    HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_gaussianUnnorm x θ xTilde j
  have hden_pos : 0 < den xTilde := sum_gaussianUnnorm_pos x θ xTilde
  have hdiv : HasDerivAt (fun t ↦ num t / den t)
      ((num' * den xTilde - num xTilde * den') / den xTilde ^ 2) xTilde :=
    hnum.div hden hden_pos.ne'
  have hfun : (fun t ↦ firstMoment x (gaussianKBRWeight x θ t)) = fun t ↦ num t / den t := by
    ext t
    simp only [firstMoment_def, gaussianKBRWeight_def, num, den]
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
  rw [hfun]
  convert hdiv using 1
  set P := gaussianKBRWeight x θ xTilde
  set m := firstMoment x P
  have hsumP : ∑ i, P i = 1 := sum_gaussianKBRWeight_eq_one x θ xTilde
  have hm_sum : ∑ i, x i * P i = m := rfl
  have hm_eq : num xTilde / den xTilde = m := by
    simp only [m, firstMoment_def, P, gaussianKBRWeight_def, num, den]
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
  have hnum'_div : num' / den xTilde = (2 / θ) * ((∑ i, x i ^ 2 * P i) - xTilde * m) := by
    have hterm : ∀ i, x i * ((2 / θ) * (x i - xTilde) * gaussianUnnorm x θ xTilde i) / den xTilde =
        (2 / θ) * (x i ^ 2 * P i - xTilde * (x i * P i)) := fun i ↦ by
      simp only [P, gaussianKBRWeight_def, den]
      ring
    simp_rw [num', Finset.sum_div, hterm, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hm_sum]
  have hden'_div : den' / den xTilde = (2 / θ) * (m - xTilde) := by
    have hterm : ∀ j, (2 / θ) * (x j - xTilde) * gaussianUnnorm x θ xTilde j / den xTilde =
        (2 / θ) * (x j * P j - xTilde * P j) := fun j ↦ by
      simp only [P, gaussianKBRWeight_def, den]
      ring
    simp_rw [den', Finset.sum_div, hterm, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hm_sum, hsumP]
    ring
  have hsec : secondMomentError x P m = (∑ i, x i ^ 2 * P i) - m ^ 2 := by
    simp_rw [secondMomentError_def, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumP]
    ring
  calc
    (2 / θ) * secondMomentError x P m
        = (2 / θ) * ((∑ i, x i ^ 2 * P i) - m ^ 2) := by rw [hsec]
    _ = num' / den xTilde - (num xTilde / den xTilde) * (den' / den xTilde) := by
        rw [hnum'_div, hden'_div, hm_eq]
        ring
    _ = (num' * den xTilde - num xTilde * den') / den xTilde ^ 2 := by
        field_simp [hden_pos.ne']

/-- For a non-constant stencil `x` and `0 < θ`, the Gaussian KBR first moment map
`xTilde ↦ firstMoment x (gaussianKBRWeight x θ xTilde)` is strictly increasing on `ℝ`. -/
theorem strictMono_firstMoment_gaussianKBRWeight {ι : Type*} [Fintype ι] [Nonempty ι]
    {x : ι → ℝ} {θ : ℝ} (hθ : 0 < θ) (hx : ∃ i j, x i ≠ x j) :
    StrictMono (fun xTilde ↦ firstMoment x (gaussianKBRWeight x θ xTilde)) := by
  refine strictMono_of_hasDerivAt_pos (hasDerivAt_firstMoment_gaussianKBRWeight x θ)
    fun xTilde ↦ ?_
  have hcons : IsFirstMomentConsistent x (gaussianKBRWeight x θ xTilde)
      (firstMoment x (gaussianKBRWeight x θ xTilde)) :=
    ⟨weightSum_gaussianKBRWeight x θ xTilde, rfl⟩
  have hpos := secondMomentError_pos_of_strictPos hcons
    (gaussianKBRWeight_pos x θ xTilde) hx
  exact mul_pos (div_pos two_pos hθ) hpos

private theorem tendsto_gaussianUnnorm_div_atTop {ι : Type*} (x : ι → ℝ) {θ : ℝ} (hθ : 0 < θ)
    {i₀ i : ι} (hlt : x i < x i₀) :
    Tendsto (fun xTilde ↦ gaussianUnnorm x θ xTilde i / gaussianUnnorm x θ xTilde i₀)
      atTop (𝓝 0) := by
  have hexp_eq : ∀ xTilde : ℝ, gaussianUnnorm x θ xTilde i / gaussianUnnorm x θ xTilde i₀ =
      Real.exp (-((x i₀ - x i) * (2 * xTilde - x i₀ - x i)) / θ) := fun xTilde ↦ by
    simp only [gaussianUnnorm_def, ← Real.exp_sub]
    congr 1
    ring
  simp_rw [hexp_eq]
  refine Real.tendsto_exp_atBot.comp ?_
  have hlin : Tendsto (fun xTilde : ℝ ↦ 2 * xTilde - x i₀ - x i) atTop atTop := by
    have h2 : Tendsto (fun xTilde : ℝ ↦ 2 * xTilde) atTop atTop :=
      tendsto_id.const_mul_atTop two_pos
    exact (h2.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
  have hpos : 0 < (x i₀ - x i) / θ := div_pos (sub_pos.mpr hlt) hθ
  have hneg : Tendsto (fun xTilde : ℝ ↦ -((x i₀ - x i) / θ) * (2 * xTilde - x i₀ - x i))
      atTop atBot :=
    hlin.const_mul_atTop_of_neg (neg_lt_zero.mpr hpos)
  convert hneg using 1
  ext xTilde
  ring

/-- As `xTilde → +∞` with `0 < θ`, the Gaussian KBR first moment converges to the maximum stencil
node `Finset.univ.sup' Finset.univ_nonempty x`. -/
theorem tendsto_firstMoment_gaussianKBRWeight_atTop {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℝ) {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun xTilde ↦ firstMoment x (gaussianKBRWeight x θ xTilde)) atTop
      (𝓝 (Finset.univ.sup' Finset.univ_nonempty x)) := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty x
  obtain ⟨i₀, _, hi₀_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  have hi₀ : x i₀ = M := hi₀_eq.symm
  let r : ι → ℝ → ℝ := fun i xTilde ↦ gaussianUnnorm x θ xTilde i / gaussianUnnorm x θ xTilde i₀
  have hrew : ∀ xTilde : ℝ, firstMoment x (gaussianKBRWeight x θ xTilde) =
      (∑ i, x i * r i xTilde) / (∑ i, r i xTilde) := fun xTilde ↦ by
    have h0 : gaussianUnnorm x θ xTilde i₀ ≠ 0 := (gaussianUnnorm_pos x θ xTilde i₀).ne'
    simp only [firstMoment_def, gaussianKBRWeight_def, r]
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
    exact (div_div_div_cancel_right₀ h0 (∑ i, x i * gaussianUnnorm x θ xTilde i)
      (∑ j, gaussianUnnorm x θ xTilde j)).symm
  simp_rw [hrew]
  let limR : ι → ℝ := fun i ↦ if x i = M then 1 else 0
  have hr_lim : ∀ i, Tendsto (r i) atTop (𝓝 (limR i)) := fun i ↦ by
    by_cases hxi : x i = M
    · have heq : r i = fun _ ↦ (1 : ℝ) := by
        ext xTilde
        have hu : gaussianUnnorm x θ xTilde i = gaussianUnnorm x θ xTilde i₀ := by
          simp [gaussianUnnorm_def, hxi, hi₀]
        simp [r, hu, (gaussianUnnorm_pos x θ xTilde i₀).ne']
      simp [limR, hxi, heq]
    · have hlt : x i < x i₀ := by
        rw [hi₀]
        exact lt_of_le_of_ne (Finset.le_sup' x (Finset.mem_univ i)) hxi
      simpa [limR, hxi] using tendsto_gaussianUnnorm_div_atTop x hθ hlt
  have hnum : Tendsto (fun xTilde ↦ ∑ i, x i * r i xTilde) atTop (𝓝 (∑ i, x i * limR i)) :=
    tendsto_finsetSum _ fun i _ ↦ tendsto_const_nhds.mul (hr_lim i)
  have hden : Tendsto (fun xTilde ↦ ∑ i, r i xTilde) atTop (𝓝 (∑ i, limR i)) :=
    tendsto_finsetSum _ fun i _ ↦ hr_lim i
  have hden_pos : 0 < ∑ i, limR i :=
    Finset.sum_pos' (fun i _ ↦ by dsimp [limR]; split_ifs <;> norm_num)
      ⟨i₀, Finset.mem_univ i₀, by simp [limR, hi₀]⟩
  have hratio : (∑ i, x i * limR i) / (∑ i, limR i) = M := by
    have hnum_eq : ∑ i, x i * limR i = (∑ i, limR i) * M := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [limR]
      split_ifs with hxi
      · simp [hxi]
      · simp
    rw [hnum_eq, mul_div_cancel_left₀ M hden_pos.ne']
  have hlim := hnum.div hden hden_pos.ne'
  rw [hratio] at hlim
  exact hlim

/-- As `xTilde → -∞` with `0 < θ`, the Gaussian KBR first moment converges to the minimum stencil
node `Finset.univ.inf' Finset.univ_nonempty x`. -/
theorem tendsto_firstMoment_gaussianKBRWeight_atBot {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℝ) {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun xTilde ↦ firstMoment x (gaussianKBRWeight x θ xTilde)) atBot
      (𝓝 (Finset.univ.inf' Finset.univ_nonempty x)) := by
  have hneg : ∀ xTilde : ℝ, firstMoment x (gaussianKBRWeight x θ xTilde) =
      -firstMoment (-x) (gaussianKBRWeight (-x) θ (-xTilde)) := fun xTilde ↦ by
    rw [firstMoment_neg_left, gaussianKBRWeight_neg_left, neg_neg]
  have hinf : Finset.univ.inf' Finset.univ_nonempty x =
      -Finset.univ.sup' Finset.univ_nonempty (-x) := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (-x)
    have h1 : Finset.univ.inf' Finset.univ_nonempty x ≤ x j :=
      Finset.inf'_le x (Finset.mem_univ j)
    have h2 : (-x) i ≤ Finset.univ.sup' Finset.univ_nonempty (-x) :=
      Finset.le_sup' (-x) (Finset.mem_univ i)
    have hxi : (-x) i = -x i := rfl
    have hxj : (-x) j = -x j := rfl
    linarith
  simp_rw [hneg, hinf]
  exact ((tendsto_firstMoment_gaussianKBRWeight_atTop (-x) hθ).comp
    tendsto_neg_atBot_atTop).neg

/-- Existence and uniqueness of the Lagrange multiplier `xTilde` enforcing
`IsFirstMomentConsistent x (gaussianKBRWeight x θ xTilde) x₀` for `0 < θ` and any `x₀` in the
open convex hull `(min_i x_i, max_i x_i)` of the stencil. -/
theorem existsUnique_isFirstMomentConsistent_gaussianKBRWeight
    {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℝ} {θ x₀ : ℝ}
    (hθ : 0 < θ)
    (hx₀ : x₀ ∈ Set.Ioo (Finset.univ.inf' Finset.univ_nonempty x)
      (Finset.univ.sup' Finset.univ_nonempty x)) :
    ∃! xTilde : ℝ, IsFirstMomentConsistent x (gaussianKBRWeight x θ xTilde) x₀ := by
  let f : ℝ → ℝ := fun xTilde ↦ firstMoment x (gaussianKBRWeight x θ xTilde)
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun xTilde ↦
    (hasDerivAt_firstMoment_gaussianKBRWeight x θ xTilde).continuousAt
  have hivt := isPreconnected_univ.intermediate_value_Ioo
    (l₁ := atBot) (l₂ := atTop) (by simp) (by simp) hcont.continuousOn
    (tendsto_firstMoment_gaussianKBRWeight_atBot x hθ)
    (tendsto_firstMoment_gaussianKBRWeight_atTop x hθ)
  obtain ⟨xTilde, _, hxTilde⟩ := hivt hx₀
  have hx : ∃ i j, x i ≠ x j := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
    refine ⟨i, j, ?_⟩
    have hlt : x i < x j := hi.symm ▸ hj.symm ▸ hx₀.1.trans hx₀.2
    exact hlt.ne
  have hmono : StrictMono f := strictMono_firstMoment_gaussianKBRWeight hθ hx
  refine ⟨xTilde, ⟨weightSum_gaussianKBRWeight x θ xTilde, hxTilde⟩, fun y hy ↦ ?_⟩
  exact hmono.injective (hy.2.trans hxTilde.symm)

/-- Characterization of feasible target points `x₀` for first-moment consistency with
normalized Gaussian KBR weights on a non-constant stencil `x` and `0 < θ`. -/
theorem exists_isFirstMomentConsistent_gaussianKBRWeight_iff
    {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℝ} {θ x₀ : ℝ}
    (hθ : 0 < θ) (hx : ∃ i j, x i ≠ x j) :
    (∃ xTilde : ℝ, IsFirstMomentConsistent x (gaussianKBRWeight x θ xTilde) x₀) ↔
      x₀ ∈ Set.Ioo (Finset.univ.inf' Finset.univ_nonempty x)
        (Finset.univ.sup' Finset.univ_nonempty x) := by
  refine ⟨?_, fun hx₀ ↦ ?_⟩
  · rintro ⟨xTilde, hcons⟩
    have hpos := gaussianKBRWeight_pos x θ xTilde
    refine ⟨lt_of_not_ge fun hle ↦ ?_, lt_of_not_ge fun hge ↦ ?_⟩
    · exact not_isFirstMomentConsistent_of_pos_of_forall_le hpos hx
        (fun i ↦ le_trans hle (Finset.inf'_le x (Finset.mem_univ i))) hcons
    · exact not_isFirstMomentConsistent_of_pos_of_forall_ge hpos hx
        (fun i ↦ le_trans (Finset.le_sup' x (Finset.mem_univ i)) hge) hcons
  · obtain ⟨xTilde, hcons, _⟩ := existsUnique_isFirstMomentConsistent_gaussianKBRWeight hθ hx₀
    exact ⟨xTilde, hcons⟩

/-- Main Lagrange multiplier existence, uniqueness, and positive second-moment error theorem:
for `0 < θ` and any evaluation point `x₀` in the open convex hull
`(Finset.univ.inf' Finset.univ_nonempty x, Finset.univ.sup' Finset.univ_nonempty x)`, there
exists a unique `xTilde : ℝ` satisfying
`IsFirstMomentConsistent x (gaussianKBRWeight x θ xTilde) x₀`,
and its second-moment error `secondMomentError x (gaussianKBRWeight x θ xTilde) x₀` is strictly
positive. -/
theorem existsUnique_lagrangeMultiplier_gaussianKBRWeight
    {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℝ} {θ x₀ : ℝ}
    (hθ : 0 < θ)
    (hx₀ : x₀ ∈ Set.Ioo (Finset.univ.inf' Finset.univ_nonempty x)
      (Finset.univ.sup' Finset.univ_nonempty x)) :
    ∃! xTilde : ℝ, IsFirstMomentConsistent x (gaussianKBRWeight x θ xTilde) x₀ ∧
      0 < secondMomentError x (gaussianKBRWeight x θ xTilde) x₀ := by
  obtain ⟨xTilde, hcons, huniq⟩ := existsUnique_isFirstMomentConsistent_gaussianKBRWeight hθ hx₀
  have hx : ∃ i j, x i ≠ x j := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
    exact ⟨i, j, (hi.symm ▸ hj.symm ▸ hx₀.1.trans hx₀.2).ne⟩
  refine ⟨xTilde, ⟨hcons, secondMomentError_pos_of_strictPos hcons
    (gaussianKBRWeight_pos x θ xTilde) hx⟩, fun y hy ↦ huniq y hy.1⟩

/-- Boundary degeneracy on a constant stencil `x i = c` over a finite index type `ι` with `i : ι`:
all normalized Gaussian KBR weights equal the uniform weight `(Fintype.card ι : ℝ)⁻¹`,
independent of `θ` and `xTilde`. -/
theorem gaussianKBRWeight_const_stencil {ι : Type*} [Fintype ι]
    {x : ι → ℝ} {c : ℝ} (hx : ∀ i, x i = c) (θ xTilde : ℝ) (i : ι) :
    gaussianKBRWeight x θ xTilde i = (Fintype.card ι : ℝ)⁻¹ := by
  have hx_eq : x = fun _ ↦ c := funext hx
  rw [hx_eq, gaussianKBRWeight_def]
  have hsum : (∑ j : ι, gaussianUnnorm (fun _ ↦ c) θ xTilde j) =
      (Fintype.card ι : ℝ) * gaussianUnnorm (fun _ ↦ c) θ xTilde i := by
    simp only [gaussianUnnorm_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum, div_mul_cancel_right₀ (gaussianUnnorm_pos (fun _ ↦ c) θ xTilde i).ne']

/-- Boundary degeneracy of the second-moment error on a constant stencil `x i = c` over a
nonempty finite index type `ι`: for every `θ` and `xTilde`, the normalized Gaussian KBR weights
satisfy `IsFirstMomentConsistent x (gaussianKBRWeight x θ xTilde) c` while
`secondMomentError x (gaussianKBRWeight x θ xTilde) c = 0`, explaining why a non-constant
stencil `∃ i j, x i ≠ x j` is required for `0 < secondMomentError`. -/
theorem secondMomentError_gaussianKBRWeight_const_stencil {ι : Type*} [Fintype ι] [Nonempty ι]
    {x : ι → ℝ} {c : ℝ} (hx : ∀ i, x i = c) (θ xTilde : ℝ) :
    IsFirstMomentConsistent x (gaussianKBRWeight x θ xTilde) c ∧
      secondMomentError x (gaussianKBRWeight x θ xTilde) c = 0 := by
  have hx_eq : x = fun _ ↦ c := funext hx
  rw [hx_eq]
  refine ⟨⟨weightSum_gaussianKBRWeight (fun _ ↦ c) θ xTilde, ?_⟩, secondMomentError_const c _⟩
  rw [firstMoment_const_left, weightSum_gaussianKBRWeight, mul_one]

/-- Concrete off-center witness showing that uncorrected Gaussian KBR weights on `![0, 1, 2]`
with `θ = 1` at `x₀ = 1 / 2` overshoot `1 / 2` (`1 / 2 < firstMoment ...` and hence `≠ 1 / 2`). -/
theorem firstMoment_gaussianKBRWeight_offCenter_witness :
    (1 / 2 : ℝ) <
      firstMoment (![0, 1, 2] : Fin 3 → ℝ) (gaussianKBRWeight ![0, 1, 2] 1 (1 / 2)) ∧
    firstMoment (![0, 1, 2] : Fin 3 → ℝ) (gaussianKBRWeight ![0, 1, 2] 1 (1 / 2)) ≠ 1 / 2 := by
  let x : Fin 3 → ℝ := ![0, 1, 2]
  have hu01 : gaussianUnnorm x 1 (1 / 2) 0 = gaussianUnnorm x 1 (1 / 2) 1 := by
    simp only [gaussianUnnorm_def, x, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 2
    norm_num
  have ha : 0 < gaussianUnnorm x 1 (1 / 2) 0 :=
    gaussianUnnorm_pos x 1 (1 / 2) 0
  have hb : 0 < gaussianUnnorm x 1 (1 / 2) 2 :=
    gaussianUnnorm_pos x 1 (1 / 2) 2
  have hden : ∑ j : Fin 3, gaussianUnnorm x 1 (1 / 2) j =
      2 * gaussianUnnorm x 1 (1 / 2) 0 + gaussianUnnorm x 1 (1 / 2) 2 := by
    rw [Fin.sum_univ_three, hu01]
    ring
  have hnum : ∑ i : Fin 3, x i * gaussianUnnorm x 1 (1 / 2) i =
      gaussianUnnorm x 1 (1 / 2) 0 + 2 * gaussianUnnorm x 1 (1 / 2) 2 := by
    rw [Fin.sum_univ_three]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hu01]
    ring
  have hfm : firstMoment x (gaussianKBRWeight x 1 (1 / 2)) =
      (gaussianUnnorm x 1 (1 / 2) 0 + 2 * gaussianUnnorm x 1 (1 / 2) 2) /
        (2 * gaussianUnnorm x 1 (1 / 2) 0 + gaussianUnnorm x 1 (1 / 2) 2) := by
    simp only [firstMoment_def, gaussianKBRWeight_def]
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
    rw [hnum, hden]
  have hlt : (1 / 2 : ℝ) < firstMoment x (gaussianKBRWeight x 1 (1 / 2)) := by
    rw [hfm, lt_div_iff₀ (by linarith)]
    linarith
  exact ⟨hlt, hlt.ne'⟩

/-- Concrete non-vacuity witness instantiating `existsUnique_lagrangeMultiplier_gaussianKBRWeight`
on the non-constant 3-point stencil `![0, 1, 2]` with `θ = 1` and `x₀ = 1 / 2`. -/
theorem lagrangeMultiplier_gaussianKBRWeight_offCenter_witness :
    ∃! xTilde : ℝ, IsFirstMomentConsistent (![0, 1, 2] : Fin 3 → ℝ)
        (gaussianKBRWeight ![0, 1, 2] 1 xTilde) (1 / 2) ∧
      0 < secondMomentError (![0, 1, 2] : Fin 3 → ℝ)
        (gaussianKBRWeight ![0, 1, 2] 1 xTilde) (1 / 2) := by
  let x : Fin 3 → ℝ := ![0, 1, 2]
  have hinf : Finset.univ.inf' Finset.univ_nonempty x = 0 := by
    apply le_antisymm
    · exact Finset.inf'_le x (Finset.mem_univ 0)
    · rw [Finset.le_inf'_iff]
      intro i _
      fin_cases i <;> simp [x]
  have hsup : Finset.univ.sup' Finset.univ_nonempty x = 2 := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i _
      fin_cases i <;> simp [x]
    · exact Finset.le_sup' x (Finset.mem_univ 2)
  have hx₀ : (1 / 2 : ℝ) ∈ Set.Ioo (Finset.univ.inf' Finset.univ_nonempty x)
      (Finset.univ.sup' Finset.univ_nonempty x) := by
    rw [hinf, hsup]
    constructor <;> norm_num
  exact existsUnique_lagrangeMultiplier_gaussianKBRWeight one_pos hx₀

end GaussianKBR

end Papers.arxiv_2603_06380
