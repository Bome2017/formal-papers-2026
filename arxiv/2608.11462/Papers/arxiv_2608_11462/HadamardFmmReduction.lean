module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Geoga, Michael O'Neil,
   "Linear-cost Polyharmonic Spline Interpolation of Arbitrary Degree", arXiv:2608.11462,
   https://arxiv.org/abs/2608.11462. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.SaddleSystem
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# Hadamard-Product Low-Rank Reductions and 2D Fast Multipole Expansions for Polyharmonic Splines

This module formalizes the fast matrix-vector product reductions and two-dimensional fast
multipole method (FMM) analysis from Section 2 of Geoga and O'Neil,
*"Linear-cost Polyharmonic Spline Interpolation of Arbitrary Degree"* (`arXiv:2608.11462`):

1. **Hadamard-product low-rank matrix-vector reduction**: `hadamard_mul_transpose_mulVec`
   decomposes multiplication by `Matrix.hadamard K (U * Vᵀ)` into `r` diagonal-scaled
   applications of `K`.
2. **Core FMM kernels and explicit low-rank distance factorizations**:
   * `coreLogKernelMatrix` and `coreDistKernelMatrix` for the two-dimensional Laplace and
     Euclidean distance kernels.
   * Explicit 4-term thin-plate spline ($\ell = 2$) factorization `tpsFactorLeft`,
     `tpsFactorRight` and reduction `phsKernelMatrix_two_mulVec_eq_fmm`.
   * Explicit 10-term quartic ($\ell = 4$) factorization `quarticFactorLeft`,
     `quarticFactorRight` and reduction `phsKernelMatrix_four_mulVec_eq_fmm`.
   * General $m$-th squared-distance factorization `evenSqDistFactorLeft`,
     `evenSqDistFactorRight` of size $n \times (m + 1)^2$, rank-$2^{2(\ell - 1)}$ padding
     `exists_sqDistPow_factor_two_pow`, and arbitrary-order FMM reductions
     `phsKernelMatrix_even_mulVec_eq_fmm` (even $\ell \ge 2$ via `coreLogKernelMatrix`) and
     `phsKernelMatrix_odd_mulVec_eq_fmm` (odd $\ell$ via `coreDistKernelMatrix`).
3. **Complex-real logarithm identities, multipole/local series, and truncation bounds**:
   * Planar embedding `planarToComplex` and `log_norm_sub_eq_re_log`.
   * Multipole series `multipoleSeriesTerm`, remainder `multipoleRemainder`, convergence
     `hasSum_multipoleSeriesTerm`, remainder bound `norm_multipoleRemainder_le`, and
     well-separated $< 1 / 2^p$ bound `abs_re_multipoleRemainder_lt_inv_two_pow`.
   * Outgoing expansions (`outgoingTotalCharge`, `outgoingMultipoleCoeff`, `outgoingExpansion`,
     `hasSum_outgoingExpansion`, `abs_re_outgoingExpansion_sub_le`,
     `abs_re_outgoingExpansion_real_sub_le`) and incoming local expansions (`incomingLocalConst`,
     `incomingLocalCoeff`, `incomingExpansion`, `hasSum_incomingExpansion`,
     `abs_re_incomingExpansion_sub_le`, `abs_re_incomingExpansion_real_sub_le`).
4. **Two-dimensional quadtree hierarchy and interaction-list error decay**:
   * `QuadtreeBox` with `sideLength`, `center`, `mem`, `parent`, `adjacent`, and
     `inInteractionList`.
   * Parent containment `quadtreeBox_mem_parent`, well-separated geometry ratio `< 3 / 5`
     (`quadtreeBox_wellSeparated_ratio_le`), and exponential interaction-list error decay
     `quadtree_interaction_multipole_error_le`.
5. **Source discrepancy counterexamples and repaired bounds**:
   * `erratum_multipole_rhs_neg_counterexample` (disproving the inverted denominator $|z/w| - 1$
     and exponent $|z/w|^p$ in the multipole remainder bound, repaired in
     `norm_multipoleRemainder_le`).
   * `erratum_incoming_missing_const_counterexample` (disproving omission of the constant term
     in the incoming local expansion, repaired in `incomingLocalConst`,
     `hasSum_incomingExpansion`, and `abs_re_incomingExpansion_sub_le`).

## Main declarations

* `hadamard_mul_transpose_mulVec`
* `coreLogKernelMatrix`, `coreLogKernelMatrix_def`, `coreLogKernelMatrix_apply`
* `coreDistKernelMatrix`, `coreDistKernelMatrix_def`, `coreDistKernelMatrix_apply`
* `tpsFactorLeft`, `tpsFactorLeft_def`, `tpsFactorLeft_apply`, `tpsFactorRight`,
  `tpsFactorRight_def`, `tpsFactorRight_apply`, `tpsFactorLeft_mul_transpose`,
  `phsKernelMatrix_two_eq_hadamard`, `phsKernelMatrix_two_mulVec_eq_fmm`
* `quarticFactorLeft`, `quarticFactorLeft_def`, `quarticFactorLeft_apply`, `quarticFactorRight`,
  `quarticFactorRight_def`, `quarticFactorRight_apply`, `quarticFactorLeft_mul_transpose`,
  `phsKernelMatrix_four_eq_hadamard`, `phsKernelMatrix_four_mulVec_eq_fmm`
* `evenSqDistFactorLeft`, `evenSqDistFactorLeft_def`, `evenSqDistFactorLeft_apply`,
  `evenSqDistFactorRight`, `evenSqDistFactorRight_def`, `evenSqDistFactorRight_apply`,
  `evenSqDistFactorLeft_mul_transpose`, `exists_sqDistPow_factor_two_pow`,
  `phsKernelMatrix_even_mulVec_eq_fmm`, `exists_phsKernelMatrix_even_mulVec_two_pow`,
  `phsKernelMatrix_odd_mulVec_eq_fmm`
* `planarToComplex`, `planarToComplex_def`, `norm_planarToComplex_sub`,
  `log_norm_sub_eq_re_log`
* `multipoleSeriesTerm`, `multipoleSeriesTerm_def`, `multipoleRemainder`,
  `multipoleRemainder_def`, `hasSum_multipoleSeriesTerm`, `norm_multipoleRemainder_le`,
  `abs_re_multipoleRemainder_lt_inv_two_pow`
* `outgoingTotalCharge`, `outgoingMultipoleCoeff`, `outgoingExpansion`,
  `hasSum_outgoingExpansion`, `abs_re_outgoingExpansion_sub_le`,
  `abs_re_outgoingExpansion_real_sub_le`
* `incomingLocalConst`, `incomingLocalCoeff`, `incomingExpansion`,
  `hasSum_incomingExpansion`, `abs_re_incomingExpansion_sub_le`,
  `abs_re_incomingExpansion_real_sub_le`
* `QuadtreeBox`, `QuadtreeBox.sideLength`, `QuadtreeBox.center`, `QuadtreeBox.mem`,
  `QuadtreeBox.parent`, `QuadtreeBox.adjacent`, `QuadtreeBox.inInteractionList`,
  `quadtreeBox_mem_parent`, `quadtreeBox_wellSeparated_ratio_le`,
  `quadtree_interaction_multipole_error_le`
* `erratum_multipole_rhs_neg_counterexample`, `erratum_incoming_missing_const_counterexample`
-/

@[expose] public section

open Matrix Finset RadialBasis
open scoped Matrix

namespace Papers.arxiv_2608_11462

/-! ### 1. Hadamard-Product Low-Rank Matrix-Vector Reduction -/

section HadamardReduction

/-- Low-rank Hadamard matrix-vector product identity: for any matrix `K : Matrix m n R` and
rank-`r` factored matrix `U * Vᵀ`, multiplying `Matrix.hadamard K (U * Vᵀ)` by `t` decomposes
into `r` diagonal-scaled applications of `K`. -/
theorem hadamard_mul_transpose_mulVec {m n r R : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq m] [DecidableEq n] [CommSemiring R]
    (K : Matrix m n R) (U : Matrix m r R) (V : Matrix n r R) (t : n → R) :
    Matrix.hadamard K (U * Vᵀ) *ᵥ t =
      ∑ l : r, Matrix.diagonal (fun i ↦ U i l) *ᵥ
        (K *ᵥ (Matrix.diagonal (fun j ↦ V j l) *ᵥ t)) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.hadamard_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end HadamardReduction

/-! ### 2. Core FMM Kernel Matrices and Low-Rank Distance Factorizations -/

section KernelFactorizations

/-- The core logarithmic kernel matrix with entries $\log \|x_i - x_j\|$ for $i \ne j$ and $0$ on
the diagonal. -/
noncomputable def coreLogKernelMatrix {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else Real.log ‖x i - x j‖

/-- Definitional formula for `coreLogKernelMatrix`. -/
theorem coreLogKernelMatrix_def {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    coreLogKernelMatrix x =
      Matrix.of fun i j ↦ if i = j then 0 else Real.log ‖x i - x j‖ := rfl

/-- Entry formula for `coreLogKernelMatrix`. -/
@[simp, grind =]
theorem coreLogKernelMatrix_apply {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (i j : Fin n) :
    coreLogKernelMatrix x i j = if i = j then 0 else Real.log ‖x i - x j‖ := rfl

/-- The core Euclidean distance kernel matrix with entries $\|x_i - x_j\|$. -/
noncomputable def coreDistKernelMatrix {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ‖x i - x j‖

/-- Definitional formula for `coreDistKernelMatrix`. -/
theorem coreDistKernelMatrix_def {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    coreDistKernelMatrix x = Matrix.of fun i j ↦ ‖x i - x j‖ := rfl

/-- Entry formula for `coreDistKernelMatrix`. -/
@[simp, grind =]
theorem coreDistKernelMatrix_apply {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (i j : Fin n) :
    coreDistKernelMatrix x i j = ‖x i - x j‖ := rfl

/-- Coordinate expansion of `‖u‖ ^ 2` in `EuclideanSpace ℝ (Fin 2)`. -/
private lemma norm_sq_fin_two (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [Fin.sum_univ_two]

/-- Left $n \times 4$ low-rank factor for squared Euclidean distance in $\mathbb{R}^2$. -/
noncomputable def tpsFactorLeft {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin n) (Fin 4) ℝ :=
  Matrix.of fun i ↦ ![‖x i‖ ^ 2, 1, -2 * x i 0, -2 * x i 1]

/-- Definitional formula for `tpsFactorLeft`. -/
theorem tpsFactorLeft_def {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2)) :
    tpsFactorLeft x = Matrix.of fun i ↦ ![‖x i‖ ^ 2, 1, -2 * x i 0, -2 * x i 1] := rfl

/-- Entry formula for `tpsFactorLeft`. -/
@[simp, grind =]
theorem tpsFactorLeft_apply {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (i : Fin n) (l : Fin 4) :
    tpsFactorLeft x i l = (![‖x i‖ ^ 2, 1, -2 * x i 0, -2 * x i 1] : Fin 4 → ℝ) l := rfl

/-- Right $n \times 4$ low-rank factor for squared Euclidean distance in $\mathbb{R}^2$. -/
noncomputable def tpsFactorRight {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin n) (Fin 4) ℝ :=
  Matrix.of fun j ↦ ![1, ‖x j‖ ^ 2, x j 0, x j 1]

/-- Definitional formula for `tpsFactorRight`. -/
theorem tpsFactorRight_def {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2)) :
    tpsFactorRight x = Matrix.of fun j ↦ ![1, ‖x j‖ ^ 2, x j 0, x j 1] := rfl

/-- Entry formula for `tpsFactorRight`. -/
@[simp, grind =]
theorem tpsFactorRight_apply {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (j : Fin n) (l : Fin 4) :
    tpsFactorRight x j l = (![1, ‖x j‖ ^ 2, x j 0, x j 1] : Fin 4 → ℝ) l := rfl

/-- Explicit 4-term rank-4 factorization of the squared distance matrix in $\mathbb{R}^2$:
`(tpsFactorLeft x * (tpsFactorRight x)ᵀ) i j = ‖x i - x j‖ ^ 2`. -/
theorem tpsFactorLeft_mul_transpose {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (i j : Fin n) :
    (tpsFactorLeft x * (tpsFactorRight x)ᵀ) i j = ‖x i - x j‖ ^ 2 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, tpsFactorLeft_apply,
    tpsFactorRight_apply, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  rw [norm_sq_fin_two (x i), norm_sq_fin_two (x j), norm_sq_fin_two (x i - x j)]
  simp only [PiLp.sub_apply]
  ring

/-- Hadamard factorization of the thin-plate spline ($\ell = 2$) kernel matrix in $\mathbb{R}^2$. -/
theorem phsKernelMatrix_two_eq_hadamard {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2)) :
    phsKernelMatrix 2 x =
      Matrix.hadamard (coreLogKernelMatrix x) (tpsFactorLeft x * (tpsFactorRight x)ᵀ) := by
  ext i j
  simp only [phsKernelMatrix_apply, polyharmonicKernel_def,
    polyharmonicProfile_of_even (by decide : Even 2), Matrix.hadamard_apply,
    coreLogKernelMatrix_apply, tpsFactorLeft_mul_transpose]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, mul_comm]

/-- Thin-plate spline ($\ell = 2$) matrix-vector product reduced to 4 applications of the core
logarithmic kernel matrix `coreLogKernelMatrix x`. -/
theorem phsKernelMatrix_two_mulVec_eq_fmm {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (t : Fin n → ℝ) :
    phsKernelMatrix 2 x *ᵥ t =
      ∑ l : Fin 4, Matrix.diagonal (fun i ↦ tpsFactorLeft x i l) *ᵥ
        (coreLogKernelMatrix x *ᵥ (Matrix.diagonal (fun j ↦ tpsFactorRight x j l) *ᵥ t)) := by
  rw [phsKernelMatrix_two_eq_hadamard, hadamard_mul_transpose_mulVec]

/-- Left $n \times 10$ low-rank factor for fourth-power Euclidean distance in $\mathbb{R}^2$. -/
noncomputable def quarticFactorLeft {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin n) (Fin 10) ℝ :=
  Matrix.of fun i ↦
    ![‖x i‖ ^ 4, 2 * ‖x i‖ ^ 2, 1, -4 * ‖x i‖ ^ 2 * x i 0, -4 * ‖x i‖ ^ 2 * x i 1,
      -4 * x i 0, -4 * x i 1, 4 * (x i 0) ^ 2, 8 * x i 0 * x i 1, 4 * (x i 1) ^ 2]

/-- Definitional formula for `quarticFactorLeft`. -/
theorem quarticFactorLeft_def {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2)) :
    quarticFactorLeft x = Matrix.of fun i ↦
      ![‖x i‖ ^ 4, 2 * ‖x i‖ ^ 2, 1, -4 * ‖x i‖ ^ 2 * x i 0, -4 * ‖x i‖ ^ 2 * x i 1,
        -4 * x i 0, -4 * x i 1, 4 * (x i 0) ^ 2, 8 * x i 0 * x i 1, 4 * (x i 1) ^ 2] := rfl

/-- Entry formula for `quarticFactorLeft`. -/
@[simp, grind =]
theorem quarticFactorLeft_apply {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (i : Fin n) (l : Fin 10) :
    quarticFactorLeft x i l =
      (![‖x i‖ ^ 4, 2 * ‖x i‖ ^ 2, 1, -4 * ‖x i‖ ^ 2 * x i 0, -4 * ‖x i‖ ^ 2 * x i 1,
        -4 * x i 0, -4 * x i 1, 4 * (x i 0) ^ 2, 8 * x i 0 * x i 1,
        4 * (x i 1) ^ 2] : Fin 10 → ℝ) l := rfl

/-- Right $n \times 10$ low-rank factor for fourth-power Euclidean distance in $\mathbb{R}^2$. -/
noncomputable def quarticFactorRight {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin n) (Fin 10) ℝ :=
  Matrix.of fun j ↦
    ![1, ‖x j‖ ^ 2, ‖x j‖ ^ 4, x j 0, x j 1, ‖x j‖ ^ 2 * x j 0, ‖x j‖ ^ 2 * x j 1,
      (x j 0) ^ 2, x j 0 * x j 1, (x j 1) ^ 2]

/-- Definitional formula for `quarticFactorRight`. -/
theorem quarticFactorRight_def {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2)) :
    quarticFactorRight x = Matrix.of fun j ↦
      ![1, ‖x j‖ ^ 2, ‖x j‖ ^ 4, x j 0, x j 1, ‖x j‖ ^ 2 * x j 0, ‖x j‖ ^ 2 * x j 1,
        (x j 0) ^ 2, x j 0 * x j 1, (x j 1) ^ 2] := rfl

/-- Entry formula for `quarticFactorRight`. -/
@[simp, grind =]
theorem quarticFactorRight_apply {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (j : Fin n) (l : Fin 10) :
    quarticFactorRight x j l =
      (![1, ‖x j‖ ^ 2, ‖x j‖ ^ 4, x j 0, x j 1, ‖x j‖ ^ 2 * x j 0, ‖x j‖ ^ 2 * x j 1,
        (x j 0) ^ 2, x j 0 * x j 1, (x j 1) ^ 2] : Fin 10 → ℝ) l := rfl

/-- Explicit 10-term rank-10 factorization of the quartic distance matrix $\|x_i - x_j\|^4$ in
$\mathbb{R}^2$. -/
theorem quarticFactorLeft_mul_transpose {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (i j : Fin n) :
    (quarticFactorLeft x * (quarticFactorRight x)ᵀ) i j = ‖x i - x j‖ ^ 4 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, quarticFactorLeft_apply,
    quarticFactorRight_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  have hpow4 : ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ ^ 4 = ((u 0) ^ 2 + (u 1) ^ 2) ^ 2 := fun u ↦ by
    rw [show ‖u‖ ^ 4 = (‖u‖ ^ 2) ^ 2 by ring, norm_sq_fin_two]
  rw [hpow4 (x i), hpow4 (x j), hpow4 (x i - x j), norm_sq_fin_two (x i), norm_sq_fin_two (x j)]
  simp only [PiLp.sub_apply]
  ring

/-- Hadamard factorization of the quartic ($\ell = 4$) PHS kernel matrix in $\mathbb{R}^2$. -/
theorem phsKernelMatrix_four_eq_hadamard {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2)) :
    phsKernelMatrix 4 x =
      Matrix.hadamard (coreLogKernelMatrix x) (quarticFactorLeft x * (quarticFactorRight x)ᵀ) := by
  ext i j
  simp only [phsKernelMatrix_apply, polyharmonicKernel_def,
    polyharmonicProfile_of_even (by decide : Even 4), Matrix.hadamard_apply,
    coreLogKernelMatrix_apply, quarticFactorLeft_mul_transpose]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, mul_comm]

/-- Quartic ($\ell = 4$) PHS matrix-vector product reduced to 10 applications of the core
logarithmic kernel matrix `coreLogKernelMatrix x`. -/
theorem phsKernelMatrix_four_mulVec_eq_fmm {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (t : Fin n → ℝ) :
    phsKernelMatrix 4 x *ᵥ t =
      ∑ l : Fin 10, Matrix.diagonal (fun i ↦ quarticFactorLeft x i l) *ᵥ
        (coreLogKernelMatrix x *ᵥ
          (Matrix.diagonal (fun j ↦ quarticFactorRight x j l) *ᵥ t)) := by
  rw [phsKernelMatrix_four_eq_hadamard, hadamard_mul_transpose_mulVec]

/-- Planar embedding of `EuclideanSpace ℝ (Fin 2)` into `ℂ`. -/
def planarToComplex (x : EuclideanSpace ℝ (Fin 2)) : ℂ := ⟨x 0, x 1⟩

/-- Definitional formula for `planarToComplex`. -/
theorem planarToComplex_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarToComplex x = ⟨x 0, x 1⟩ := rfl

@[simp, grind =]
theorem planarToComplex_re (x : EuclideanSpace ℝ (Fin 2)) :
    (planarToComplex x).re = x 0 := rfl

@[simp, grind =]
theorem planarToComplex_im (x : EuclideanSpace ℝ (Fin 2)) :
    (planarToComplex x).im = x 1 := rfl

private lemma planarToComplex_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    planarToComplex (x - y) = planarToComplex x - planarToComplex y := by
  apply Complex.ext <;> simp

@[simp, grind =]
theorem norm_planarToComplex (x : EuclideanSpace ℝ (Fin 2)) :
    ‖planarToComplex x‖ = ‖x‖ := by
  rw [Complex.norm_def, EuclideanSpace.norm_eq]
  congr 1
  simp [Complex.normSq_apply, Fin.sum_univ_two, sq]

/-- Isometry between planar Euclidean distance and complex modulus. -/
@[simp, grind =]
theorem norm_planarToComplex_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖planarToComplex x - planarToComplex y‖ = ‖x - y‖ := by
  rw [← planarToComplex_sub, norm_planarToComplex]

/-- Complex-real logarithm identity $\log \|x - y\| = \mathrm{Re}(\log(z_x - z_y))$ for planar
points $x, y \in \mathbb{R}^2$. -/
theorem log_norm_sub_eq_re_log (x y : EuclideanSpace ℝ (Fin 2)) :
    Real.log ‖x - y‖ = (Complex.log (planarToComplex x - planarToComplex y)).re := by
  rw [← norm_planarToComplex_sub, Complex.log_re]

private def sqDistComplexLeft (m : ℕ) (u : EuclideanSpace ℝ (Fin 2)) (a b : ℕ) : ℂ :=
  ((m.choose a * m.choose b : ℕ) : ℂ) *
    (planarToComplex u) ^ a * (star (planarToComplex u)) ^ b

private def sqDistComplexRight (m : ℕ) (v : EuclideanSpace ℝ (Fin 2)) (a b : ℕ) : ℂ :=
  (-planarToComplex v) ^ (m - a) * (-star (planarToComplex v)) ^ (m - b)

private lemma star_sqDistComplexLeft (m : ℕ) (u : EuclideanSpace ℝ (Fin 2)) (a b : ℕ) :
    star (sqDistComplexLeft m u a b) = sqDistComplexLeft m u b a := by
  simp only [sqDistComplexLeft, star_mul, star_natCast, star_pow, star_star, Nat.mul_comm]
  ring

private lemma star_sqDistComplexRight (m : ℕ) (v : EuclideanSpace ℝ (Fin 2)) (a b : ℕ) :
    star (sqDistComplexRight m v a b) = sqDistComplexRight m v b a := by
  simp only [sqDistComplexRight, star_mul, star_pow, star_neg, star_star]

private lemma sum_sqDistComplex_eq (m : ℕ) (u v : EuclideanSpace ℝ (Fin 2)) :
    (∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1),
      sqDistComplexLeft m u a b * sqDistComplexRight m v a b) =
      (((‖u - v‖ ^ 2) ^ m : ℝ) : ℂ) := by
  let z : ℂ := planarToComplex u
  let w : ℂ := planarToComplex v
  have hfact : (∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1),
      sqDistComplexLeft m u a b * sqDistComplexRight m v a b) =
      (∑ a ∈ Finset.range (m + 1), z ^ a * (-w) ^ (m - a) * (m.choose a : ℂ)) *
        (∑ b ∈ Finset.range (m + 1),
          (star z) ^ b * (-star w) ^ (m - b) * (m.choose b : ℂ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [sqDistComplexLeft, sqDistComplexRight, z, w, Nat.cast_mul]
    ring
  rw [hfact, ← add_pow z (-w) m, ← add_pow (star z) (-star w) m]
  have hsub : z + -w = planarToComplex (u - v) := by
    rw [planarToComplex_sub]; ring
  have hstar : star z + -star w = star (planarToComplex (u - v)) := by
    rw [planarToComplex_sub, star_sub]; ring
  have hmul_star : ∀ c : ℂ, c * star c = (Complex.normSq c : ℂ) := fun c ↦ by
    apply Complex.ext <;> simp [Complex.normSq_apply, mul_comm]
  rw [hsub, hstar, ← mul_pow, hmul_star]
  have hnsq : Complex.normSq (planarToComplex (u - v)) = ‖u - v‖ ^ 2 := by
    rw [Complex.normSq_apply, norm_sq_fin_two]
    simp [sq]
  rw [hnsq]
  push_cast
  rfl

/-- Left $n \times (m + 1)^2$ real low-rank factor for the $m$-th power of squared Euclidean
distance $\|x_i - x_j\|^{2m}$ in $\mathbb{R}^2$. -/
def evenSqDistFactorLeft (m : ℕ) {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin n) (Fin (m + 1) × Fin (m + 1)) ℝ :=
  Matrix.of fun i p ↦
    let z : ℂ := planarToComplex (x i)
    let c (a b : ℕ) : ℂ := ((m.choose a * m.choose b : ℕ) : ℂ) * z ^ a * (star z) ^ b
    if p.1 = p.2 then (c p.1 p.2).re
    else if p.1 < p.2 then 2 * (c p.1 p.2).re
    else -2 * (c p.2 p.1).im

/-- Definitional formula for `evenSqDistFactorLeft`. -/
theorem evenSqDistFactorLeft_def (m : ℕ) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) :
    evenSqDistFactorLeft m x = Matrix.of fun i p ↦
      let z : ℂ := planarToComplex (x i)
      let c (a b : ℕ) : ℂ := ((m.choose a * m.choose b : ℕ) : ℂ) * z ^ a * (star z) ^ b
      if p.1 = p.2 then (c p.1 p.2).re
      else if p.1 < p.2 then 2 * (c p.1 p.2).re
      else -2 * (c p.2 p.1).im := rfl

/-- Entry formula for `evenSqDistFactorLeft`. -/
@[simp, grind =]
theorem evenSqDistFactorLeft_apply (m : ℕ) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) (i : Fin n) (p : Fin (m + 1) × Fin (m + 1)) :
    evenSqDistFactorLeft m x i p =
      let z : ℂ := planarToComplex (x i)
      let c (a b : ℕ) : ℂ := ((m.choose a * m.choose b : ℕ) : ℂ) * z ^ a * (star z) ^ b
      if p.1 = p.2 then (c p.1 p.2).re
      else if p.1 < p.2 then 2 * (c p.1 p.2).re
      else -2 * (c p.2 p.1).im := rfl

/-- Right $n \times (m + 1)^2$ real low-rank factor for the $m$-th power of squared Euclidean
distance $\|x_i - x_j\|^{2m}$ in $\mathbb{R}^2$. -/
def evenSqDistFactorRight (m : ℕ) {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin n) (Fin (m + 1) × Fin (m + 1)) ℝ :=
  Matrix.of fun j p ↦
    let w : ℂ := planarToComplex (x j)
    let d (a b : ℕ) : ℂ := (-w) ^ (m - a) * (-star w) ^ (m - b)
    if p.1 = p.2 then (d p.1 p.2).re
    else if p.1 < p.2 then (d p.1 p.2).re
    else (d p.2 p.1).im

/-- Definitional formula for `evenSqDistFactorRight`. -/
theorem evenSqDistFactorRight_def (m : ℕ) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) :
    evenSqDistFactorRight m x = Matrix.of fun j p ↦
      let w : ℂ := planarToComplex (x j)
      let d (a b : ℕ) : ℂ := (-w) ^ (m - a) * (-star w) ^ (m - b)
      if p.1 = p.2 then (d p.1 p.2).re
      else if p.1 < p.2 then (d p.1 p.2).re
      else (d p.2 p.1).im := rfl

/-- Entry formula for `evenSqDistFactorRight`. -/
@[simp, grind =]
theorem evenSqDistFactorRight_apply (m : ℕ) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) (j : Fin n) (p : Fin (m + 1) × Fin (m + 1)) :
    evenSqDistFactorRight m x j p =
      let w : ℂ := planarToComplex (x j)
      let d (a b : ℕ) : ℂ := (-w) ^ (m - a) * (-star w) ^ (m - b)
      if p.1 = p.2 then (d p.1 p.2).re
      else if p.1 < p.2 then (d p.1 p.2).re
      else (d p.2 p.1).im := rfl

private lemma pair_symm_re_eq (m : ℕ) (u v : EuclideanSpace ℝ (Fin 2)) (a b : Fin (m + 1)) :
    (if a = b then (sqDistComplexLeft m u a b).re
      else if a < b then 2 * (sqDistComplexLeft m u a b).re
      else -2 * (sqDistComplexLeft m u b a).im) *
      (if a = b then (sqDistComplexRight m v a b).re
      else if a < b then (sqDistComplexRight m v a b).re
      else (sqDistComplexRight m v b a).im) +
    (if b = a then (sqDistComplexLeft m u b a).re
      else if b < a then 2 * (sqDistComplexLeft m u b a).re
      else -2 * (sqDistComplexLeft m u a b).im) *
      (if b = a then (sqDistComplexRight m v b a).re
      else if b < a then (sqDistComplexRight m v b a).re
      else (sqDistComplexRight m v a b).im) =
    (sqDistComplexLeft m u a b * sqDistComplexRight m v a b).re +
      (sqDistComplexLeft m u b a * sqDistComplexRight m v b a).re := by
  have hstar_re : ∀ c : ℂ, (star c).re = c.re := fun _ ↦ rfl
  have hconj : sqDistComplexLeft m u b a * sqDistComplexRight m v b a =
      star (sqDistComplexLeft m u a b * sqDistComplexRight m v a b) := by
    rw [star_mul, star_sqDistComplexLeft, star_sqDistComplexRight, mul_comm]
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hne : a ≠ b := hab.ne
    have hne' : b ≠ a := hab.ne'
    have hnot : ¬ (b < a) := not_lt.mpr hab.le
    simp only [hne, hne', hab, hnot, ↓reduceIte, hconj, hstar_re, Complex.mul_re]
    ring
  · have himL : (sqDistComplexLeft m u a a).im = 0 :=
      Complex.conj_eq_iff_im.mp (star_sqDistComplexLeft m u a a)
    have himR : (sqDistComplexRight m v a a).im = 0 :=
      Complex.conj_eq_iff_im.mp (star_sqDistComplexRight m v a a)
    simp only [↓reduceIte, Complex.mul_re, himL, himR, mul_zero, sub_zero]
  · have hne : a ≠ b := hba.ne'
    have hne' : b ≠ a := hba.ne
    have hnot : ¬ (a < b) := not_lt.mpr hba.le
    have hconj' : sqDistComplexLeft m u a b * sqDistComplexRight m v a b =
        star (sqDistComplexLeft m u b a * sqDistComplexRight m v b a) := by
      rw [star_mul, star_sqDistComplexLeft, star_sqDistComplexRight, mul_comm]
    simp only [hne, hne', hba, hnot, ↓reduceIte, hconj', hstar_re, Complex.mul_re]
    ring

/-- General rank-$(m + 1)^2$ factorization of $\|x_i - x_j\|^{2m}$ in $\mathbb{R}^2$. -/
theorem evenSqDistFactorLeft_mul_transpose (m : ℕ) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) (i j : Fin n) :
    (evenSqDistFactorLeft m x * (evenSqDistFactorRight m x)ᵀ) i j = (‖x i - x j‖ ^ 2) ^ m := by
  let F : Fin (m + 1) → Fin (m + 1) → ℝ := fun a b ↦
    evenSqDistFactorLeft m x i (a, b) * evenSqDistFactorRight m x j (a, b)
  let G : Fin (m + 1) → Fin (m + 1) → ℝ := fun a b ↦
    (sqDistComplexLeft m (x i) a b * sqDistComplexRight m (x j) a b).re
  have hmul : (evenSqDistFactorLeft m x * (evenSqDistFactorRight m x)ᵀ) i j =
      ∑ a : Fin (m + 1), ∑ b : Fin (m + 1), F a b := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rfl
  have h2 : 2 * (∑ a : Fin (m + 1), ∑ b : Fin (m + 1), F a b) =
      2 * (∑ a : Fin (m + 1), ∑ b : Fin (m + 1), G a b) := by
    calc
      2 * (∑ a : Fin (m + 1), ∑ b : Fin (m + 1), F a b)
          = (∑ a : Fin (m + 1), ∑ b : Fin (m + 1), F a b) +
              (∑ b : Fin (m + 1), ∑ a : Fin (m + 1), F a b) := by
            rw [Finset.sum_comm]; ring
      _ = ∑ a : Fin (m + 1), ∑ b : Fin (m + 1), (F a b + F b a) := by
            simp_rw [← Finset.sum_add_distrib]
      _ = ∑ a : Fin (m + 1), ∑ b : Fin (m + 1), (G a b + G b a) :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
              pair_symm_re_eq m (x i) (x j) a b
      _ = (∑ a : Fin (m + 1), ∑ b : Fin (m + 1), G a b) +
              (∑ b : Fin (m + 1), ∑ a : Fin (m + 1), G a b) := by
            simp_rw [Finset.sum_add_distrib]
      _ = 2 * (∑ a : Fin (m + 1), ∑ b : Fin (m + 1), G a b) := by
            rw [Finset.sum_comm]; ring
  have hFG : (∑ a : Fin (m + 1), ∑ b : Fin (m + 1), F a b) =
      ∑ a : Fin (m + 1), ∑ b : Fin (m + 1), G a b := mul_left_cancel₀ two_ne_zero h2
  rw [hmul, hFG]
  have hsumG : (∑ a : Fin (m + 1), ∑ b : Fin (m + 1), G a b) =
      (∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1),
        sqDistComplexLeft m (x i) a b * sqDistComplexRight m (x j) a b).re := by
    simp only [G, Complex.re_sum]
    rw [Fin.sum_univ_eq_sum_range (fun a ↦ ∑ b : Fin (m + 1),
      (sqDistComplexLeft m (x i) a b * sqDistComplexRight m (x j) a b).re) (m + 1)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    exact Fin.sum_univ_eq_sum_range (fun b ↦
      (sqDistComplexLeft m (x i) a b * sqDistComplexRight m (x j) a b).re) (m + 1)
  rw [hsumG, sum_sqDistComplex_eq]
  rfl

private lemma sq_div_two_add_one_le_two_pow {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (heven : Even ℓ) :
    (ℓ / 2 + 1) * (ℓ / 2 + 1) ≤ 2 ^ (2 * (ℓ - 1)) := by
  obtain ⟨k, rfl⟩ := heven
  have hk : 1 ≤ k := by omega
  have hdiv : (k + k) / 2 = k := by omega
  rw [hdiv]
  have hbase : ∀ m : ℕ, 1 ≤ m → m + 1 ≤ 2 ^ (2 * m - 1) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases m with _ | m
      · norm_num
      · have ih' := ih (by omega)
        have hpow : 2 ^ (2 * (m + 1 + 1) - 1) = 4 * 2 ^ (2 * (m + 1) - 1) := by
          rw [show 2 * (m + 1 + 1) - 1 = (2 * (m + 1) - 1) + 2 by omega, pow_add]
          ring
        omega
  have h1 := hbase k hk
  calc
    (k + 1) * (k + 1) ≤ 2 ^ (2 * k - 1) * 2 ^ (2 * k - 1) := Nat.mul_le_mul h1 h1
    _ = 2 ^ (2 * (k + k - 1)) := by
      rw [← pow_add, show (2 * k - 1) + (2 * k - 1) = 2 * (k + k - 1) by omega]

private lemma exists_pad_mul_transpose {n N : ℕ} {RType : Type*} [Fintype RType]
    (hcard : Fintype.card RType ≤ N) (U V : Matrix (Fin n) RType ℝ) :
    ∃ U' V' : Matrix (Fin n) (Fin N) ℝ, ∀ i j, (U' * V'ᵀ) i j = (U * Vᵀ) i j := by
  classical
  let K : ℕ := Fintype.card RType
  let e : RType ≃ Fin K := Fintype.equivFin RType
  refine ⟨Matrix.of fun i c ↦ if hc : c.1 < K then U i (e.symm ⟨c.1, hc⟩) else 0,
    Matrix.of fun j c ↦ if hc : c.1 < K then V j (e.symm ⟨c.1, hc⟩) else 0,
    fun i j ↦ ?_⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  let f : ℕ → ℝ := fun c ↦ if hc : c < K then U i (e.symm ⟨c, hc⟩) * V j (e.symm ⟨c, hc⟩) else 0
  have hterm : ∀ c : Fin N,
      (if hc : c.1 < K then U i (e.symm ⟨c.1, hc⟩) else 0) *
        (if hc : c.1 < K then V j (e.symm ⟨c.1, hc⟩) else 0) = f c.1 := fun c ↦ by
    dsimp only [f]
    split_ifs <;> simp
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range f N, ← Nat.add_sub_cancel' hcard, Finset.sum_range_add]
  have hzero : ∑ x ∈ Finset.range (N - K), f (K + x) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    dsimp only [f]
    split_ifs with hlt
    · exact absurd hlt (by omega)
    · rfl
  have hhead : ∑ x ∈ Finset.range K, f x =
      ∑ c : Fin K, U i (e.symm c) * V j (e.symm c) := by
    refine Finset.sum_bij' (fun x hx ↦ ⟨x, Finset.mem_range.mp hx⟩)
      (fun c _ ↦ c.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun c _ ↦ Finset.mem_range.mpr c.2) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      fun x hx ↦ ?_
    dsimp only [f]
    have hlt : x < K := Finset.mem_range.mp hx
    split_ifs
    rfl
  rw [hzero, add_zero, hhead]
  exact e.symm.sum_comp fun r ↦ U i r * V j r

/-- Existence of a rank-$2^{2(\ell - 1)}$ real matrix factorization of $\|x_i - x_j\|^\ell$ for
every even order $\ell \ge 2$ in $\mathbb{R}^2$. -/
theorem exists_sqDistPow_factor_two_pow {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (heven : Even ℓ)
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) :
    ∃ U V : Matrix (Fin n) (Fin (2 ^ (2 * (ℓ - 1)))) ℝ,
      ∀ i j, (U * Vᵀ) i j = (‖x i - x j‖ ^ 2) ^ (ℓ / 2) := by
  have hcard : Fintype.card (Fin (ℓ / 2 + 1) × Fin (ℓ / 2 + 1)) ≤ 2 ^ (2 * (ℓ - 1)) := by
    simpa [Fintype.card_prod, Fintype.card_fin] using sq_div_two_add_one_le_two_pow hℓ heven
  obtain ⟨U, V, hUV⟩ := exists_pad_mul_transpose hcard
    (evenSqDistFactorLeft (ℓ / 2) x) (evenSqDistFactorRight (ℓ / 2) x)
  exact ⟨U, V, fun i j ↦ (hUV i j).trans (evenSqDistFactorLeft_mul_transpose (ℓ / 2) x i j)⟩

private lemma phsKernelMatrix_even_eq_hadamard {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (heven : Even ℓ)
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) :
    phsKernelMatrix ℓ x = Matrix.hadamard (coreLogKernelMatrix x)
      (evenSqDistFactorLeft (ℓ / 2) x * (evenSqDistFactorRight (ℓ / 2) x)ᵀ) := by
  ext i j
  simp only [phsKernelMatrix_apply, polyharmonicKernel_def,
    polyharmonicProfile_of_even heven, Matrix.hadamard_apply,
    coreLogKernelMatrix_apply, evenSqDistFactorLeft_mul_transpose]
  have hpow : ‖x i - x j‖ ^ ℓ = (‖x i - x j‖ ^ 2) ^ (ℓ / 2) := by
    rw [← pow_mul, Nat.two_mul_div_two_of_even heven]
  rw [hpow]
  by_cases hij : i = j
  · subst hij
    have hm : ℓ / 2 ≠ 0 := by omega
    simp [zero_pow hm]
  · simp [hij, mul_comm]

/-- Arbitrary even-order ($\ell \ge 2$) PHS matrix-vector product in $\mathbb{R}^2$ reduced to
applications of the core logarithmic kernel matrix `coreLogKernelMatrix x`. -/
theorem phsKernelMatrix_even_mulVec_eq_fmm {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (heven : Even ℓ)
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) (t : Fin n → ℝ) :
    phsKernelMatrix ℓ x *ᵥ t =
      ∑ l : Fin (ℓ / 2 + 1) × Fin (ℓ / 2 + 1),
        Matrix.diagonal (fun i ↦ evenSqDistFactorLeft (ℓ / 2) x i l) *ᵥ
          (coreLogKernelMatrix x *ᵥ
            (Matrix.diagonal (fun j ↦ evenSqDistFactorRight (ℓ / 2) x j l) *ᵥ t)) := by
  rw [phsKernelMatrix_even_eq_hadamard hℓ heven, hadamard_mul_transpose_mulVec]

/-- Rank-$2^{2(\ell - 1)}$ form of the even-order ($\ell \ge 2$) PHS FMM matrix-vector reduction
in $\mathbb{R}^2$. -/
theorem exists_phsKernelMatrix_even_mulVec_two_pow {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (heven : Even ℓ)
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) :
    ∃ U V : Matrix (Fin n) (Fin (2 ^ (2 * (ℓ - 1)))) ℝ, ∀ t : Fin n → ℝ,
      phsKernelMatrix ℓ x *ᵥ t =
        ∑ l : Fin (2 ^ (2 * (ℓ - 1))), Matrix.diagonal (fun i ↦ U i l) *ᵥ
          (coreLogKernelMatrix x *ᵥ (Matrix.diagonal (fun j ↦ V j l) *ᵥ t)) := by
  obtain ⟨U, V, hUV⟩ := exists_sqDistPow_factor_two_pow hℓ heven x
  refine ⟨U, V, fun t ↦ ?_⟩
  have hhad : phsKernelMatrix ℓ x = Matrix.hadamard (coreLogKernelMatrix x) (U * Vᵀ) := by
    rw [phsKernelMatrix_even_eq_hadamard hℓ heven]
    congr 1
    ext i j
    rw [evenSqDistFactorLeft_mul_transpose, hUV]
  rw [hhad, hadamard_mul_transpose_mulVec]

private lemma phsKernelMatrix_odd_eq_hadamard {ℓ n : ℕ} (hodd : Odd ℓ)
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) :
    phsKernelMatrix ℓ x = Matrix.hadamard (coreDistKernelMatrix x)
      (evenSqDistFactorLeft ((ℓ - 1) / 2) x * (evenSqDistFactorRight ((ℓ - 1) / 2) x)ᵀ) := by
  ext i j
  simp only [phsKernelMatrix_apply, polyharmonicKernel_def,
    polyharmonicProfile_of_odd hodd, Matrix.hadamard_apply,
    coreDistKernelMatrix_apply, evenSqDistFactorLeft_mul_transpose]
  have hdecomp : ℓ = 1 + 2 * ((ℓ - 1) / 2) := by
    obtain ⟨k, rfl⟩ := hodd
    omega
  conv_lhs => rw [hdecomp, pow_add, pow_one, pow_mul]

/-- Arbitrary odd-order PHS matrix-vector product in $\mathbb{R}^2$ reduced to applications of
the core Euclidean distance kernel matrix `coreDistKernelMatrix x`. -/
theorem phsKernelMatrix_odd_mulVec_eq_fmm {ℓ n : ℕ} (hodd : Odd ℓ)
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) (t : Fin n → ℝ) :
    phsKernelMatrix ℓ x *ᵥ t =
      ∑ l : Fin ((ℓ - 1) / 2 + 1) × Fin ((ℓ - 1) / 2 + 1),
        Matrix.diagonal (fun i ↦ evenSqDistFactorLeft ((ℓ - 1) / 2) x i l) *ᵥ
          (coreDistKernelMatrix x *ᵥ
            (Matrix.diagonal (fun j ↦ evenSqDistFactorRight ((ℓ - 1) / 2) x j l) *ᵥ t)) := by
  rw [phsKernelMatrix_odd_eq_hadamard hodd, hadamard_mul_transpose_mulVec]

end KernelFactorizations

/-! ### 3. Complex Logarithm Multipole and Local Expansions -/

section MultipoleExpansions

/-- The $k$-th term ($k \ge 0$, corresponding to power $k + 1$) of the multipole expansion of
$-\log(1 - z / w)$: $\frac{1}{k + 1} (z / w)^{k + 1}$. -/
noncomputable def multipoleSeriesTerm (w z : ℂ) (k : ℕ) : ℂ :=
  (1 / ((k + 1 : ℕ) : ℂ)) * (z / w) ^ (k + 1)

/-- Definitional formula for `multipoleSeriesTerm`. -/
theorem multipoleSeriesTerm_def (w z : ℂ) (k : ℕ) :
    multipoleSeriesTerm w z k = (1 / ((k + 1 : ℕ) : ℂ)) * (z / w) ^ (k + 1) := rfl

/-- The $p$-term truncation remainder $\log(1 - z / w) + \sum_{k=0}^{p-1} \frac{1}{k+1}(z/w)^{k+1}$
of the multipole series for $\log(1 - z / w)$. -/
noncomputable def multipoleRemainder (w z : ℂ) (p : ℕ) : ℂ :=
  Complex.log (1 - z / w) + ∑ k ∈ Finset.range p, multipoleSeriesTerm w z k

/-- Definitional formula for `multipoleRemainder`. -/
theorem multipoleRemainder_def (w z : ℂ) (p : ℕ) :
    multipoleRemainder w z p =
      Complex.log (1 - z / w) + ∑ k ∈ Finset.range p, multipoleSeriesTerm w z k := rfl

private lemma norm_div_lt_one_of_norm_lt {w z : ℂ} (hzw : ‖z‖ < ‖w‖) :
    ‖z / w‖ < 1 := by
  have hw : 0 < ‖w‖ := lt_of_le_of_lt (norm_nonneg z) hzw
  rw [norm_div]
  exact (div_lt_one hw).mpr hzw

private lemma neg_one_pow_succ_mul_neg_pow (u : ℂ) (k : ℕ) :
    -((-1 : ℂ) ^ (k + 1 + 1) * (-u) ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) =
      (1 / ((k + 1 : ℕ) : ℂ)) * u ^ (k + 1) := by
  rw [neg_pow u (k + 1)]
  have h1 : (-1 : ℂ) ^ (k + 1 + 1) * (-1 : ℂ) ^ (k + 1) = -1 := by
    rw [← pow_add, show k + 1 + 1 + (k + 1) = 2 * (k + 1) + 1 by ring, pow_add, pow_mul]
    norm_num
  calc
    -((-1 : ℂ) ^ (k + 1 + 1) * ((-1 : ℂ) ^ (k + 1) * u ^ (k + 1)) / ((k + 1 : ℕ) : ℂ))
        = -(((-1 : ℂ) ^ (k + 1 + 1) * (-1 : ℂ) ^ (k + 1)) * u ^ (k + 1)) /
            ((k + 1 : ℕ) : ℂ) := by ring
    _ = -((-1 : ℂ) * u ^ (k + 1)) / ((k + 1 : ℕ) : ℂ) := by rw [h1]
    _ = (1 / ((k + 1 : ℕ) : ℂ)) * u ^ (k + 1) := by ring

/-- Convergence of the multipole Taylor series $\sum_{k=0}^\infty \frac{1}{k+1}(z/w)^{k+1}$ to
$-\log(1 - z / w)$ whenever $\|z\| < \|w\|$. -/
theorem hasSum_multipoleSeriesTerm {w z : ℂ} (hzw : ‖z‖ < ‖w‖) :
    HasSum (multipoleSeriesTerm w z) (-Complex.log (1 - z / w)) := by
  have hlt : ‖-(z / w)‖ < 1 := by
    rw [norm_neg]
    exact norm_div_lt_one_of_norm_lt hzw
  have hlog := (Complex.hasSum_taylorSeries_log hlt).neg
  have h1 : (1 : ℂ) + -(z / w) = 1 - z / w := by ring
  rw [h1] at hlog
  let g : ℕ → ℂ := fun b ↦ -((-1 : ℂ) ^ (b + 1) * (-(z / w)) ^ b / (b : ℂ))
  have hlog' : HasSum g (-Complex.log (1 - z / w) + ∑ i ∈ Finset.range 1, g i) := by
    convert hlog using 1
    simp [g]
  have hshift := (hasSum_nat_add_iff 1).mpr hlog'
  refine hshift.congr_fun fun k ↦ ?_
  rw [multipoleSeriesTerm_def]
  exact (neg_one_pow_succ_mul_neg_pow (z / w) k).symm

/-- Sharp norm bound on the $p$-term multipole truncation remainder for $\|z\| < \|w\|$:
$\|\mathrm{rem}_p\| \le \frac{1}{p + 1} \cdot \frac{1}{1 - \|z / w\|} \cdot \|z / w\|^{p + 1}$. -/
theorem norm_multipoleRemainder_le {w z : ℂ} (hzw : ‖z‖ < ‖w‖) (p : ℕ) :
    ‖multipoleRemainder w z p‖ ≤
      (1 / ((p + 1 : ℕ) : ℝ)) * (1 / (1 - ‖z / w‖)) * ‖z / w‖ ^ (p + 1) := by
  have hlt : ‖-(z / w)‖ < 1 := by
    rw [norm_neg]
    exact norm_div_lt_one_of_norm_lt hzw
  have hbound := Complex.norm_log_sub_logTaylor_le p hlt
  have h1 : (1 : ℂ) + -(z / w) = 1 - z / w := by ring
  have htaylor : Complex.logTaylor (p + 1) (-(z / w)) =
      -∑ k ∈ Finset.range p, multipoleSeriesTerm w z k := by
    rw [Complex.logTaylor, Finset.sum_range_succ']
    simp only [zero_add, pow_zero, mul_one, Nat.cast_zero, div_zero, add_zero,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← neg_inj, neg_neg, multipoleSeriesTerm_def]
    simpa using neg_one_pow_succ_mul_neg_pow (z / w) k
  rw [h1, htaylor, sub_neg_eq_add] at hbound
  rw [multipoleRemainder_def]
  refine hbound.trans_eq ?_
  rw [norm_neg]
  push_cast
  ring

private lemma norm_multipoleRemainder_lt_of_div_lt {w z : ℂ} {c : ℝ}
    (hc1 : c < 1) (hzw : ‖z‖ < ‖w‖) (hdiv : ‖z / w‖ < c) (p : ℕ) :
    ‖multipoleRemainder w z p‖ < (1 / (1 - c)) * c ^ (p + 1) := by
  have hrem := norm_multipoleRemainder_le hzw p
  have hp_pos : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos p)
  have hp1 : (1 / ((p + 1 : ℕ) : ℝ)) ≤ 1 := by
    rw [div_le_one hp_pos]
    exact_mod_cast Nat.succ_pos p
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc1
  have h1r_pos : 0 < 1 - ‖z / w‖ := sub_pos.mpr (hdiv.trans hc1)
  have hinv_le : 1 / (1 - ‖z / w‖) ≤ 1 / (1 - c) :=
    one_div_le_one_div_of_le h1c_pos (sub_le_sub_left hdiv.le 1)
  have hpow_lt : ‖z / w‖ ^ (p + 1) < c ^ (p + 1) :=
    pow_lt_pow_left₀ hdiv (norm_nonneg _) (Nat.succ_ne_zero p)
  have hprod1 : (1 / ((p + 1 : ℕ) : ℝ)) * (1 / (1 - ‖z / w‖)) ≤ 1 / (1 - c) := by
    calc
      (1 / ((p + 1 : ℕ) : ℝ)) * (1 / (1 - ‖z / w‖))
          ≤ 1 * (1 / (1 - c)) :=
        mul_le_mul hp1 hinv_le (one_div_pos.mpr h1r_pos).le zero_le_one
      _ = 1 / (1 - c) := one_mul _
  calc
    ‖multipoleRemainder w z p‖
        ≤ ((1 / ((p + 1 : ℕ) : ℝ)) * (1 / (1 - ‖z / w‖))) * ‖z / w‖ ^ (p + 1) := hrem
    _ ≤ (1 / (1 - c)) * ‖z / w‖ ^ (p + 1) :=
        mul_le_mul_of_nonneg_right hprod1 (by positivity)
    _ < (1 / (1 - c)) * c ^ (p + 1) :=
        mul_lt_mul_of_pos_left hpow_lt (one_div_pos.mpr h1c_pos)

private lemma norm_multipoleRemainder_half_lt {w z : ℂ} (hwz : 2 * ‖z‖ < ‖w‖) (p : ℕ) :
    ‖multipoleRemainder w z p‖ < 1 / (2 : ℝ) ^ p := by
  have hw_pos : 0 < ‖w‖ := by linarith [norm_nonneg z]
  have hzw : ‖z‖ < ‖w‖ := by linarith [norm_nonneg z]
  have hdiv : ‖z / w‖ < 1 / 2 := by
    rw [norm_div, div_lt_div_iff₀ hw_pos two_pos]
    linarith
  have hlt := norm_multipoleRemainder_lt_of_div_lt (c := 1 / 2) (by norm_num) hzw hdiv p
  have hval : (1 / (1 - (1 / 2 : ℝ))) * (1 / 2 : ℝ) ^ (p + 1) = 1 / (2 : ℝ) ^ p := by
    rw [pow_succ, one_div ((2 : ℝ) ^ p), ← inv_pow,
      show (1 / (1 - (1 / 2 : ℝ))) = 2 by norm_num,
      show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
    ring
  exact hlt.trans_eq hval

/-- Well-separated error bound: when $2 \|z\| < \|w\|$, the real part of the $p$-term multipole
remainder is strictly bounded by $1 / 2^p$ for every $p \in \mathbb{N}$. -/
theorem abs_re_multipoleRemainder_lt_inv_two_pow {w z : ℂ} (hwz : 2 * ‖z‖ < ‖w‖) (p : ℕ) :
    |(multipoleRemainder w z p).re| < 1 / (2 : ℝ) ^ p :=
  (Complex.abs_re_le_norm _).trans_lt (norm_multipoleRemainder_half_lt hwz p)

private lemma log_sub_eq_add_log_one_sub_div {w z : ℂ} (hzw : ‖z‖ < ‖w‖)
    (harg : Complex.arg w + Complex.arg (1 - z / w) ∈ Set.Ioc (-Real.pi) Real.pi) :
    Complex.log (w - z) = Complex.log w + Complex.log (1 - z / w) := by
  have hw0 : w ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg z) hzw)
  have h10 : 1 - z / w ≠ 0 := by
    intro h
    have heq : z / w = 1 := (sub_eq_zero.mp h).symm
    have hlt := norm_div_lt_one_of_norm_lt hzw
    rw [heq, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hmul : w - z = w * (1 - z / w) := by
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hw0]
  rw [hmul, Complex.log_mul hw0 h10 harg]

private lemma re_log_sub_eq_re_add_re_log_one_sub_div {w z : ℂ} (hzw : ‖z‖ < ‖w‖) :
    (Complex.log (w - z)).re = (Complex.log w).re + (Complex.log (1 - z / w)).re := by
  have hw0 : w ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg z) hzw)
  have h10 : 1 - z / w ≠ 0 := by
    intro h
    have heq : z / w = 1 := (sub_eq_zero.mp h).symm
    have hlt := norm_div_lt_one_of_norm_lt hzw
    rw [heq, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hmul : w - z = w * (1 - z / w) := by
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hw0]
  rw [Complex.log_re, Complex.log_re, Complex.log_re, hmul, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr hw0) (norm_ne_zero_iff.mpr h10)]

/-- Total source strength $Q = \sum_{j=0}^{N-1} q_j$ of an outgoing multipole expansion. -/
def outgoingTotalCharge {N : ℕ} (q : Fin N → ℂ) : ℂ :=
  ∑ j, q j

/-- Definitional formula for `outgoingTotalCharge`. -/
theorem outgoingTotalCharge_def {N : ℕ} (q : Fin N → ℂ) :
    outgoingTotalCharge q = ∑ j, q j := rfl

/-- The $(k + 1)$-st outgoing multipole coefficient
$a_{k+1} = \sum_{j=0}^{N-1} q_j \frac{z_j^{k+1}}{k+1}$. -/
noncomputable def outgoingMultipoleCoeff {N : ℕ} (q z : Fin N → ℂ) (k : ℕ) : ℂ :=
  ∑ j, q j * (z j ^ (k + 1) / ((k + 1 : ℕ) : ℂ))

/-- Definitional formula for `outgoingMultipoleCoeff`. -/
theorem outgoingMultipoleCoeff_def {N : ℕ} (q z : Fin N → ℂ) (k : ℕ) :
    outgoingMultipoleCoeff q z k = ∑ j, q j * (z j ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) := rfl

/-- The $p$-term truncated outgoing multipole expansion
$Q \log w - \sum_{k=0}^{p-1} a_{k+1} / w^{k+1}$ evaluated at target $w$. -/
noncomputable def outgoingExpansion {N : ℕ} (q z : Fin N → ℂ) (p : ℕ) (w : ℂ) : ℂ :=
  outgoingTotalCharge q * Complex.log w -
    ∑ k ∈ Finset.range p, outgoingMultipoleCoeff q z k / w ^ (k + 1)

/-- Definitional formula for `outgoingExpansion`. -/
theorem outgoingExpansion_def {N : ℕ} (q z : Fin N → ℂ) (p : ℕ) (w : ℂ) :
    outgoingExpansion q z p w =
      outgoingTotalCharge q * Complex.log w -
        ∑ k ∈ Finset.range p, outgoingMultipoleCoeff q z k / w ^ (k + 1) := rfl

private lemma outgoing_term_eq_sum {N : ℕ} (q z : Fin N → ℂ) (w : ℂ) (k : ℕ) :
    outgoingMultipoleCoeff q z k / w ^ (k + 1) =
      ∑ j, q j * multipoleSeriesTerm w (z j) k := by
  rw [outgoingMultipoleCoeff_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [multipoleSeriesTerm_def, div_pow]
  ring

private lemma outgoing_sub_eq {N : ℕ} (q z : Fin N → ℂ) (p : ℕ) (w : ℂ) :
    outgoingExpansion q z p w - ∑ j, q j * (Complex.log w + Complex.log (1 - z j / w)) =
      -∑ j, q j * multipoleRemainder w (z j) p := by
  rw [outgoingExpansion_def, outgoingTotalCharge_def, Finset.sum_mul]
  simp_rw [outgoing_term_eq_sum]
  rw [Finset.sum_comm]
  simp_rw [multipoleRemainder_def, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  simp only [sub_eq_add_neg, neg_add, add_assoc, add_left_comm, add_comm,
    add_neg_cancel_left]

private lemma outgoing_real_sub_eq {N : ℕ} (q : Fin N → ℝ) (z : Fin N → ℂ) (p : ℕ) (w : ℂ) :
    (outgoingExpansion (fun j ↦ (q j : ℂ)) z p w).re -
        ∑ j, q j * ((Complex.log w).re + (Complex.log (1 - z j / w)).re) =
      -∑ j, q j * (multipoleRemainder w (z j) p).re := by
  rw [outgoingExpansion_def, outgoingTotalCharge_def, Finset.sum_mul]
  simp_rw [outgoing_term_eq_sum]
  rw [Finset.sum_comm]
  simp only [Complex.sub_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, multipoleRemainder_def, Complex.add_re, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  simp only [sub_eq_add_neg, neg_add, add_assoc, add_left_comm, add_comm,
    add_neg_cancel_left]

/-- Infinite-series convergence of the outgoing multipole expansion when $\|z_j\| < \|w\|$ for all
sources $j$. -/
theorem hasSum_outgoingExpansion {N : ℕ} (q z : Fin N → ℂ) {w : ℂ}
    (hzw : ∀ j, ‖z j‖ < ‖w‖)
    (harg : ∀ j, Complex.arg w + Complex.arg (1 - z j / w) ∈ Set.Ioc (-Real.pi) Real.pi) :
    HasSum (fun k : ℕ ↦ outgoingMultipoleCoeff q z k / w ^ (k + 1))
      (outgoingTotalCharge q * Complex.log w - ∑ j, q j * Complex.log (w - z j)) := by
  have hsum : HasSum (fun k : ℕ ↦ ∑ j, q j * multipoleSeriesTerm w (z j) k)
      (∑ j, q j * (-Complex.log (1 - z j / w))) :=
    hasSum_sum fun j _ ↦ (hasSum_multipoleSeriesTerm (hzw j)).mul_left (q j)
  have hlim : (∑ j, q j * (-Complex.log (1 - z j / w))) =
      outgoingTotalCharge q * Complex.log w - ∑ j, q j * Complex.log (w - z j) := by
    rw [outgoingTotalCharge_def, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [log_sub_eq_add_log_one_sub_div (hzw j) (harg j)]
    ring
  rw [hlim] at hsum
  exact hsum.congr_fun fun k ↦ outgoing_term_eq_sum q z w k

/-- Error bound for the truncated $p$-term outgoing multipole expansion when all sources satisfy
$\|z_j\| \le R$ and $2 R < \|w\|$. -/
theorem abs_re_outgoingExpansion_sub_le {N : ℕ} (q z : Fin N → ℂ) {w : ℂ} {R : ℝ}
    (hR : ∀ j, ‖z j‖ ≤ R) (hw : 2 * R < ‖w‖)
    (harg : ∀ j, Complex.arg w + Complex.arg (1 - z j / w) ∈ Set.Ioc (-Real.pi) Real.pi)
    (p : ℕ) :
    |(outgoingExpansion q z p w - ∑ j, q j * Complex.log (w - z j)).re| ≤
      (1 / (2 : ℝ) ^ p) * ∑ j, ‖q j‖ := by
  have hzw : ∀ j, ‖z j‖ < ‖w‖ := fun j ↦ by linarith [norm_nonneg (z j), hR j]
  have hlog : (∑ j, q j * Complex.log (w - z j)) =
      ∑ j, q j * (Complex.log w + Complex.log (1 - z j / w)) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [log_sub_eq_add_log_one_sub_div (hzw j) (harg j)]
  rw [hlog, outgoing_sub_eq, Complex.neg_re, abs_neg]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [norm_mul, mul_comm (1 / (2 : ℝ) ^ p)]
  exact mul_le_mul_of_nonneg_left
    (norm_multipoleRemainder_half_lt (by linarith [hR j]) p).le (norm_nonneg _)

/-- Unconditional branch-free error bound for evaluating the real logarithmic potential
$\sum_{j=0}^{N-1} q_j \log \|w - z_j\|$ via the real part of the $p$-term outgoing multipole
expansion when $q_j \in \mathbb{R}$, $\|z_j\| \le R$, and $2 R < \|w\|$. -/
theorem abs_re_outgoingExpansion_real_sub_le {N : ℕ} (q : Fin N → ℝ) (z : Fin N → ℂ)
    {w : ℂ} {R : ℝ} (hR : ∀ j, ‖z j‖ ≤ R) (hw : 2 * R < ‖w‖) (p : ℕ) :
    |(outgoingExpansion (fun j ↦ (q j : ℂ)) z p w).re -
        ∑ j, q j * Real.log ‖w - z j‖| ≤
      (1 / (2 : ℝ) ^ p) * ∑ j, |q j| := by
  have hzw : ∀ j, ‖z j‖ < ‖w‖ := fun j ↦ by linarith [norm_nonneg (z j), hR j]
  have hlog : (∑ j, q j * Real.log ‖w - z j‖) =
      ∑ j, q j * ((Complex.log w).re + (Complex.log (1 - z j / w)).re) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [← Complex.log_re, re_log_sub_eq_re_add_re_log_one_sub_div (hzw j)]
  rw [hlog, outgoing_real_sub_eq, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [abs_mul, mul_comm (1 / (2 : ℝ) ^ p)]
  exact mul_le_mul_of_nonneg_left
    (abs_re_multipoleRemainder_lt_inv_two_pow (by linarith [hR j]) p).le (abs_nonneg _)

/-- Constant term $b_0 = \sum_{i=0}^{M-1} q_i \log w_i$ of the incoming local expansion. -/
noncomputable def incomingLocalConst {M : ℕ} (q w : Fin M → ℂ) : ℂ :=
  ∑ i, q i * Complex.log (w i)

/-- Definitional formula for `incomingLocalConst`. -/
theorem incomingLocalConst_def {M : ℕ} (q w : Fin M → ℂ) :
    incomingLocalConst q w = ∑ i, q i * Complex.log (w i) := rfl

/-- The $(k + 1)$-st incoming local expansion coefficient
$b_{k+1} = \sum_{i=0}^{M-1} \frac{q_i}{(k + 1) w_i^{k+1}}$. -/
noncomputable def incomingLocalCoeff {M : ℕ} (q w : Fin M → ℂ) (k : ℕ) : ℂ :=
  ∑ i, q i / (((k + 1 : ℕ) : ℂ) * w i ^ (k + 1))

/-- Definitional formula for `incomingLocalCoeff`. -/
theorem incomingLocalCoeff_def {M : ℕ} (q w : Fin M → ℂ) (k : ℕ) :
    incomingLocalCoeff q w k = ∑ i, q i / (((k + 1 : ℕ) : ℂ) * w i ^ (k + 1)) := rfl

/-- The $p$-term truncated incoming local expansion
$b_0 - \sum_{k=0}^{p-1} b_{k+1} z^{k+1}$ evaluated at target $z$. -/
noncomputable def incomingExpansion {M : ℕ} (q w : Fin M → ℂ) (p : ℕ) (z : ℂ) : ℂ :=
  incomingLocalConst q w - ∑ k ∈ Finset.range p, incomingLocalCoeff q w k * z ^ (k + 1)

/-- Definitional formula for `incomingExpansion`. -/
theorem incomingExpansion_def {M : ℕ} (q w : Fin M → ℂ) (p : ℕ) (z : ℂ) :
    incomingExpansion q w p z =
      incomingLocalConst q w -
        ∑ k ∈ Finset.range p, incomingLocalCoeff q w k * z ^ (k + 1) := rfl

private lemma incoming_term_eq_sum {M : ℕ} (q w : Fin M → ℂ) (z : ℂ) (k : ℕ) :
    incomingLocalCoeff q w k * z ^ (k + 1) =
      ∑ i, q i * multipoleSeriesTerm (w i) z k := by
  rw [incomingLocalCoeff_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [multipoleSeriesTerm_def, div_pow]
  ring

private lemma incoming_sub_eq {M : ℕ} (q w : Fin M → ℂ) (p : ℕ) (z : ℂ) :
    incomingExpansion q w p z - ∑ i, q i * (Complex.log (w i) + Complex.log (1 - z / w i)) =
      -∑ i, q i * multipoleRemainder (w i) z p := by
  rw [incomingExpansion_def, incomingLocalConst_def]
  simp_rw [incoming_term_eq_sum]
  rw [Finset.sum_comm]
  simp_rw [multipoleRemainder_def, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  simp only [sub_eq_add_neg, neg_add, add_assoc, add_left_comm, add_comm,
    add_neg_cancel_left]

private lemma incoming_real_sub_eq {M : ℕ} (q : Fin M → ℝ) (w : Fin M → ℂ) (p : ℕ) (z : ℂ) :
    (incomingExpansion (fun i ↦ (q i : ℂ)) w p z).re -
        ∑ i, q i * ((Complex.log (w i)).re + (Complex.log (1 - z / w i)).re) =
      -∑ i, q i * (multipoleRemainder (w i) z p).re := by
  rw [incomingExpansion_def, incomingLocalConst_def]
  simp_rw [incoming_term_eq_sum]
  rw [Finset.sum_comm]
  simp only [Complex.sub_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, multipoleRemainder_def, Complex.add_re, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  simp only [sub_eq_add_neg, neg_add, add_assoc, add_left_comm, add_comm,
    add_neg_cancel_left]

/-- Infinite-series convergence of the incoming local expansion when $\|z\| < \|w_i\|$ for all
far-field sources $i$. -/
theorem hasSum_incomingExpansion {M : ℕ} (q w : Fin M → ℂ) {z : ℂ}
    (hzw : ∀ i, ‖z‖ < ‖w i‖)
    (harg : ∀ i, Complex.arg (w i) + Complex.arg (1 - z / w i) ∈ Set.Ioc (-Real.pi) Real.pi) :
    HasSum (fun k : ℕ ↦ incomingLocalCoeff q w k * z ^ (k + 1))
      (incomingLocalConst q w - ∑ i, q i * Complex.log (w i - z)) := by
  have hsum : HasSum (fun k : ℕ ↦ ∑ i, q i * multipoleSeriesTerm (w i) z k)
      (∑ i, q i * (-Complex.log (1 - z / w i))) :=
    hasSum_sum fun i _ ↦ (hasSum_multipoleSeriesTerm (hzw i)).mul_left (q i)
  have hlim : (∑ i, q i * (-Complex.log (1 - z / w i))) =
      incomingLocalConst q w - ∑ i, q i * Complex.log (w i - z) := by
    rw [incomingLocalConst_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [log_sub_eq_add_log_one_sub_div (hzw i) (harg i)]
    ring
  rw [hlim] at hsum
  exact hsum.congr_fun fun k ↦ incoming_term_eq_sum q w z k

/-- Error bound for the truncated $p$-term incoming local expansion when $\|z\| \le R$ and
$2 R < \|w_i\|$ for all $i$. -/
theorem abs_re_incomingExpansion_sub_le {M : ℕ} (q w : Fin M → ℂ) {z : ℂ} {R : ℝ}
    (hR : ‖z‖ ≤ R) (hw : ∀ i, 2 * R < ‖w i‖)
    (harg : ∀ i, Complex.arg (w i) + Complex.arg (1 - z / w i) ∈ Set.Ioc (-Real.pi) Real.pi)
    (p : ℕ) :
    |(incomingExpansion q w p z - ∑ i, q i * Complex.log (w i - z)).re| ≤
      (1 / (2 : ℝ) ^ p) * ∑ i, ‖q i‖ := by
  have hzw : ∀ i, ‖z‖ < ‖w i‖ := fun i ↦ by linarith [norm_nonneg z, hw i]
  have hlog : (∑ i, q i * Complex.log (w i - z)) =
      ∑ i, q i * (Complex.log (w i) + Complex.log (1 - z / w i)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [log_sub_eq_add_log_one_sub_div (hzw i) (harg i)]
  rw [hlog, incoming_sub_eq, Complex.neg_re, abs_neg]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [norm_mul, mul_comm (1 / (2 : ℝ) ^ p)]
  exact mul_le_mul_of_nonneg_left
    (norm_multipoleRemainder_half_lt (by linarith [hw i]) p).le (norm_nonneg _)

/-- Unconditional branch-free error bound for evaluating the real logarithmic potential
$\sum_{i=0}^{M-1} q_i \log \|w_i - z\|$ via the real part of the $p$-term incoming local
expansion when $q_i \in \mathbb{R}$, $\|z\| \le R$, and $2 R < \|w_i\|$. -/
theorem abs_re_incomingExpansion_real_sub_le {M : ℕ} (q : Fin M → ℝ) (w : Fin M → ℂ)
    {z : ℂ} {R : ℝ} (hR : ‖z‖ ≤ R) (hw : ∀ i, 2 * R < ‖w i‖) (p : ℕ) :
    |(incomingExpansion (fun i ↦ (q i : ℂ)) w p z).re -
        ∑ i, q i * Real.log ‖w i - z‖| ≤
      (1 / (2 : ℝ) ^ p) * ∑ i, |q i| := by
  have hzw : ∀ i, ‖z‖ < ‖w i‖ := fun i ↦ by linarith [norm_nonneg z, hw i]
  have hlog : (∑ i, q i * Real.log ‖w i - z‖) =
      ∑ i, q i * ((Complex.log (w i)).re + (Complex.log (1 - z / w i)).re) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [← Complex.log_re, re_log_sub_eq_re_add_re_log_one_sub_div (hzw i)]
  rw [hlog, incoming_real_sub_eq, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [abs_mul, mul_comm (1 / (2 : ℝ) ^ p)]
  exact mul_le_mul_of_nonneg_left
    (abs_re_multipoleRemainder_lt_inv_two_pow (by linarith [hw i]) p).le (abs_nonneg _)

end MultipoleExpansions

/-! ### 4. Two-Dimensional Quadtree Hierarchy and Interaction-List Error Bound -/

section QuadtreeHierarchy

/-- A dyadic square box $[i_x 2^{-l}, (i_x + 1) 2^{-l}] \times [i_y 2^{-l}, (i_y + 1) 2^{-l}]$
at refinement level `level` in a two-dimensional quadtree. -/
@[ext]
structure QuadtreeBox where
  /-- Nonnegative dyadic refinement level $l$ (side length $2^{-l}$). -/
  level : ℕ
  /-- Horizontal dyadic grid index $i_x$. -/
  ix : ℤ
  /-- Vertical dyadic grid index $i_y$. -/
  iy : ℤ
  deriving DecidableEq, Repr

/-- Side length $2^{-\mathrm{level}}$ of a quadtree box. -/
noncomputable def QuadtreeBox.sideLength (B : QuadtreeBox) : ℝ :=
  (1 / 2 : ℝ) ^ B.level

/-- Definitional formula for `QuadtreeBox.sideLength`. -/
theorem QuadtreeBox.sideLength_def (B : QuadtreeBox) :
    B.sideLength = (1 / 2 : ℝ) ^ B.level := rfl

private lemma quadtreeBox_sideLength_pos (B : QuadtreeBox) : 0 < B.sideLength := by
  rw [QuadtreeBox.sideLength_def]
  positivity

/-- Euclidean center $((i_x + \tfrac{1}{2}) 2^{-l}, (i_y + \tfrac{1}{2}) 2^{-l})$ of a quadtree
box in $\mathbb{R}^2$. -/
noncomputable def QuadtreeBox.center (B : QuadtreeBox) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    ![((B.ix : ℝ) + 1 / 2) * B.sideLength, ((B.iy : ℝ) + 1 / 2) * B.sideLength]

@[simp, grind =]
theorem QuadtreeBox.center_zero (B : QuadtreeBox) :
    B.center 0 = ((B.ix : ℝ) + 1 / 2) * B.sideLength := rfl

@[simp, grind =]
theorem QuadtreeBox.center_one (B : QuadtreeBox) :
    B.center 1 = ((B.iy : ℝ) + 1 / 2) * B.sideLength := rfl

/-- Closed-square membership predicate for a point in `EuclideanSpace ℝ (Fin 2)` inside a
`QuadtreeBox`. -/
def QuadtreeBox.mem (B : QuadtreeBox) (x : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (B.ix : ℝ) * B.sideLength ≤ x 0 ∧ x 0 ≤ ((B.ix : ℝ) + 1) * B.sideLength ∧
    (B.iy : ℝ) * B.sideLength ≤ x 1 ∧ x 1 ≤ ((B.iy : ℝ) + 1) * B.sideLength

instance : Membership (EuclideanSpace ℝ (Fin 2)) QuadtreeBox where
  mem B x := B.mem x

@[simp, grind =]
theorem QuadtreeBox.mem_iff (B : QuadtreeBox) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ B ↔
      (B.ix : ℝ) * B.sideLength ≤ x 0 ∧ x 0 ≤ ((B.ix : ℝ) + 1) * B.sideLength ∧
        (B.iy : ℝ) * B.sideLength ≤ x 1 ∧ x 1 ≤ ((B.iy : ℝ) + 1) * B.sideLength :=
  Iff.rfl

private lemma quadtreeBox_mem_iff_abs_sub_center (B : QuadtreeBox)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ B ↔
      |x 0 - B.center 0| ≤ B.sideLength / 2 ∧ |x 1 - B.center 1| ≤ B.sideLength / 2 := by
  rw [QuadtreeBox.mem_iff, QuadtreeBox.center_zero, QuadtreeBox.center_one, abs_sub_le_iff,
    abs_sub_le_iff]
  constructor
  · rintro ⟨h0l, h0u, h1l, h1u⟩
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Parent box of a quadtree box at level `B.level - 1`. -/
def QuadtreeBox.parent (B : QuadtreeBox) : QuadtreeBox :=
  { level := B.level - 1, ix := B.ix / 2, iy := B.iy / 2 }

/-- Definitional formula for `QuadtreeBox.parent`. -/
theorem QuadtreeBox.parent_def (B : QuadtreeBox) :
    B.parent = { level := B.level - 1, ix := B.ix / 2, iy := B.iy / 2 } := rfl

/-- Same-level adjacency predicate (colleagues, including self-adjacency): two boxes at the same
level are adjacent when their integer grid coordinates differ by at most `1` in each axis. -/
def QuadtreeBox.adjacent (B₁ B₂ : QuadtreeBox) : Prop :=
  B₁.level = B₂.level ∧ |B₁.ix - B₂.ix| ≤ 1 ∧ |B₁.iy - B₂.iy| ≤ 1

@[simp, grind =]
theorem QuadtreeBox.adjacent_iff (B₁ B₂ : QuadtreeBox) :
    B₁.adjacent B₂ ↔ B₁.level = B₂.level ∧ |B₁.ix - B₂.ix| ≤ 1 ∧ |B₁.iy - B₂.iy| ≤ 1 :=
  Iff.rfl

/-- Interaction-list predicate: `B₂` belongs to the interaction list of `B₁` if both lie at the
same positive level, their parents are adjacent, and `B₁` and `B₂` are not adjacent. -/
def QuadtreeBox.inInteractionList (B₁ B₂ : QuadtreeBox) : Prop :=
  0 < B₁.level ∧ B₁.level = B₂.level ∧ B₁.parent.adjacent B₂.parent ∧ ¬ B₁.adjacent B₂

@[simp, grind =]
theorem QuadtreeBox.inInteractionList_iff (B₁ B₂ : QuadtreeBox) :
    B₁.inInteractionList B₂ ↔
      0 < B₁.level ∧ B₁.level = B₂.level ∧ B₁.parent.adjacent B₂.parent ∧ ¬ B₁.adjacent B₂ :=
  Iff.rfl

private lemma int_ediv_mul_le (k : ℤ) {s : ℝ} (hs : 0 ≤ s) :
    ((k / 2 : ℤ) : ℝ) * (2 * s) ≤ (k : ℝ) * s ∧
      ((k : ℝ) + 1) * s ≤ (((k / 2 : ℤ) : ℝ) + 1) * (2 * s) := by
  have h1 : (2 * ((k / 2 : ℤ) : ℝ)) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 * (k / 2) ≤ k)
  have h2 : ((k : ℝ) + 1) ≤ (2 * (((k / 2 : ℤ) : ℝ) + 1)) := by
    exact_mod_cast (by omega : k + 1 ≤ 2 * (k / 2 + 1))
  rw [show ((k / 2 : ℤ) : ℝ) * (2 * s) = (2 * ((k / 2 : ℤ) : ℝ)) * s by ring,
    show (((k / 2 : ℤ) : ℝ) + 1) * (2 * s) = (2 * (((k / 2 : ℤ) : ℝ) + 1)) * s by ring]
  exact ⟨mul_le_mul_of_nonneg_right h1 hs, mul_le_mul_of_nonneg_right h2 hs⟩

/-- Every point in a refined quadtree box `B` (`0 < B.level`) belongs to `B.parent`. -/
theorem quadtreeBox_mem_parent {B : QuadtreeBox} (hB : 0 < B.level)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ B) : x ∈ B.parent := by
  have hs : B.parent.sideLength = 2 * B.sideLength := by
    rw [QuadtreeBox.sideLength_def, QuadtreeBox.sideLength_def, QuadtreeBox.parent_def]
    dsimp only
    conv_rhs => rw [show B.level = (B.level - 1) + 1 by omega, pow_add]
    ring
  rw [QuadtreeBox.mem_iff] at hx ⊢
  rw [hs, QuadtreeBox.parent_def]
  dsimp only
  have hs_nonneg : 0 ≤ B.sideLength := (quadtreeBox_sideLength_pos B).le
  obtain ⟨hxl, hxu⟩ := int_ediv_mul_le B.ix hs_nonneg
  obtain ⟨hyl, hyu⟩ := int_ediv_mul_le B.iy hs_nonneg
  exact ⟨hxl.trans hx.1, hx.2.1.trans hxu, hyl.trans hx.2.2.1, hx.2.2.2.trans hyu⟩

private lemma norm_sub_center_le_of_mem {B : QuadtreeBox} {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ B) :
    ‖u - B.center‖ ≤ (Real.sqrt 2 / 2) * B.sideLength := by
  obtain ⟨h0, h1⟩ := (quadtreeBox_mem_iff_abs_sub_center B u).mp hu
  have hs_nonneg : 0 ≤ B.sideLength := (quadtreeBox_sideLength_pos B).le
  have hsq0 : (u 0 - B.center 0) ^ 2 ≤ (B.sideLength / 2) ^ 2 := by
    rw [← sq_abs (u 0 - B.center 0)]
    exact pow_le_pow_left₀ (abs_nonneg _) h0 2
  have hsq1 : (u 1 - B.center 1) ^ 2 ≤ (B.sideLength / 2) ^ 2 := by
    rw [← sq_abs (u 1 - B.center 1)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hnorm_sq : ‖u - B.center‖ ^ 2 ≤ ((Real.sqrt 2 / 2) * B.sideLength) ^ 2 := by
    rw [norm_sq_fin_two (u - B.center)]
    simp only [PiLp.sub_apply]
    have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc
      (u 0 - B.center 0) ^ 2 + (u 1 - B.center 1) ^ 2
          ≤ (B.sideLength / 2) ^ 2 + (B.sideLength / 2) ^ 2 := add_le_add hsq0 hsq1
      _ = (Real.sqrt 2) ^ 2 / 4 * B.sideLength ^ 2 := by rw [hsqrt2]; ring
      _ = ((Real.sqrt 2 / 2) * B.sideLength) ^ 2 := by ring
  exact (abs_le_of_sq_le_sq' hnorm_sq (by positivity)).2

private lemma two_mul_sideLength_le_norm_center_sub {B₁ B₂ : QuadtreeBox}
    (hlvl : B₁.level = B₂.level) (hadj : ¬ B₁.adjacent B₂) :
    2 * B₁.sideLength ≤ ‖B₂.center - B₁.center‖ := by
  have hs_eq : B₂.sideLength = B₁.sideLength := by
    simp only [QuadtreeBox.sideLength_def, hlvl]
  have hs_nonneg : 0 ≤ B₁.sideLength := (quadtreeBox_sideLength_pos B₁).le
  rw [QuadtreeBox.adjacent_iff] at hadj
  have habs_x : |B₂.ix - B₁.ix| = |B₁.ix - B₂.ix| := abs_sub_comm _ _
  have habs_y : |B₂.iy - B₁.iy| = |B₁.iy - B₂.iy| := abs_sub_comm _ _
  have hsep : 2 ≤ |B₂.ix - B₁.ix| ∨ 2 ≤ |B₂.iy - B₁.iy| := by omega
  have hnorm_sq : (2 * B₁.sideLength) ^ 2 ≤ ‖B₂.center - B₁.center‖ ^ 2 := by
    rw [norm_sq_fin_two (B₂.center - B₁.center)]
    simp only [PiLp.sub_apply, QuadtreeBox.center_zero, QuadtreeBox.center_one, hs_eq]
    have hcx : (((B₂.ix : ℝ) + 1 / 2) * B₁.sideLength -
        ((B₁.ix : ℝ) + 1 / 2) * B₁.sideLength) ^ 2 =
        ((B₂.ix - B₁.ix : ℤ) : ℝ) ^ 2 * B₁.sideLength ^ 2 := by
      push_cast; ring
    have hcy : (((B₂.iy : ℝ) + 1 / 2) * B₁.sideLength -
        ((B₁.iy : ℝ) + 1 / 2) * B₁.sideLength) ^ 2 =
        ((B₂.iy - B₁.iy : ℤ) : ℝ) ^ 2 * B₁.sideLength ^ 2 := by
      push_cast; ring
    rw [hcx, hcy]
    rcases hsep with hxsep | hysep
    · have h4 : (4 : ℝ) ≤ ((B₂.ix - B₁.ix : ℤ) : ℝ) ^ 2 := by
        have hle : (2 : ℝ) ≤ |((B₂.ix - B₁.ix : ℤ) : ℝ)| := by exact_mod_cast hxsep
        rw [← sq_abs ((B₂.ix - B₁.ix : ℤ) : ℝ)]
        nlinarith
      nlinarith [sq_nonneg B₁.sideLength, sq_nonneg ((B₂.iy - B₁.iy : ℤ) : ℝ)]
    · have h4 : (4 : ℝ) ≤ ((B₂.iy - B₁.iy : ℤ) : ℝ) ^ 2 := by
        have hle : (2 : ℝ) ≤ |((B₂.iy - B₁.iy : ℤ) : ℝ)| := by exact_mod_cast hysep
        rw [← sq_abs ((B₂.iy - B₁.iy : ℤ) : ℝ)]
        nlinarith
      nlinarith [sq_nonneg B₁.sideLength, sq_nonneg ((B₂.ix - B₁.ix : ℤ) : ℝ)]
  exact (abs_le_of_sq_le_sq' hnorm_sq (norm_nonneg _)).2

/-- Well-separated quadtree geometry bound: for any two non-adjacent same-level boxes `B₁, B₂`
and points `z ∈ B₁`, `w ∈ B₂`, we have `‖z - B₁.center‖ ≤ (Real.sqrt 2 / 2) * B₁.sideLength`,
`(2 - Real.sqrt 2 / 2) * B₁.sideLength ≤ ‖w - B₁.center‖`, and the separation ratio
`‖z - B₁.center‖ / ‖w - B₁.center‖ < 3 / 5`. -/
theorem quadtreeBox_wellSeparated_ratio_le {B₁ B₂ : QuadtreeBox}
    (hlvl : B₁.level = B₂.level) (hadj : ¬ B₁.adjacent B₂)
    {z w : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ B₁) (hw : w ∈ B₂) :
    ‖z - B₁.center‖ ≤ (Real.sqrt 2 / 2) * B₁.sideLength ∧
      (2 - Real.sqrt 2 / 2) * B₁.sideLength ≤ ‖w - B₁.center‖ ∧
      ‖z - B₁.center‖ / ‖w - B₁.center‖ < 3 / 5 := by
  have hz_le : ‖z - B₁.center‖ ≤ (Real.sqrt 2 / 2) * B₁.sideLength :=
    norm_sub_center_le_of_mem hz
  have hs_eq : B₂.sideLength = B₁.sideLength := by
    simp only [QuadtreeBox.sideLength_def, hlvl]
  have hw2_le : ‖w - B₂.center‖ ≤ (Real.sqrt 2 / 2) * B₁.sideLength := by
    simpa [hs_eq] using norm_sub_center_le_of_mem hw
  have hc_ge : 2 * B₁.sideLength ≤ ‖B₂.center - B₁.center‖ :=
    two_mul_sideLength_le_norm_center_sub hlvl hadj
  have htri : ‖B₂.center - B₁.center‖ ≤ ‖w - B₂.center‖ + ‖w - B₁.center‖ := by
    calc
      ‖B₂.center - B₁.center‖ = ‖(B₂.center - w) + (w - B₁.center)‖ := by
        congr 1; abel
      _ ≤ ‖B₂.center - w‖ + ‖w - B₁.center‖ := norm_add_le _ _
      _ = ‖w - B₂.center‖ + ‖w - B₁.center‖ := by rw [norm_sub_rev]
  have hw1_ge : (2 - Real.sqrt 2 / 2) * B₁.sideLength ≤ ‖w - B₁.center‖ := by
    linarith
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hs_pos : 0 < B₁.sideLength := quadtreeBox_sideLength_pos B₁
  have hz_lt : ‖z - B₁.center‖ < (3 / 4) * B₁.sideLength := by
    have hlt1 : (Real.sqrt 2 / 2) * B₁.sideLength < (3 / 4) * B₁.sideLength := by
      nlinarith
    exact hz_le.trans_lt hlt1
  have hw_gt : (5 / 4) * B₁.sideLength < ‖w - B₁.center‖ := by
    have hlt2 : (5 / 4) * B₁.sideLength < (2 - Real.sqrt 2 / 2) * B₁.sideLength := by
      nlinarith
    exact hlt2.trans_le hw1_ge
  have hw_pos : 0 < ‖w - B₁.center‖ := lt_trans (by positivity) hw_gt
  have hratio : ‖z - B₁.center‖ / ‖w - B₁.center‖ < 3 / 5 := by
    rw [div_lt_iff₀ hw_pos]
    nlinarith
  exact ⟨hz_le, hw1_ge, hratio⟩

/-- Exponential error decay $(3 / 5)^{p + 1}$ for evaluating the logarithmic potential of sources
in a quadtree box `B₁` at a target in any interaction-list box `B₂` via the $p$-term outgoing
multipole expansion centered at `B₁.center`. -/
theorem quadtree_interaction_multipole_error_le {N : ℕ} {B₁ B₂ : QuadtreeBox}
    (hinter : B₁.inInteractionList B₂) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ B₂)
    {y : Fin N → EuclideanSpace ℝ (Fin 2)} (hy : ∀ j, y j ∈ B₁)
    (q : Fin N → ℝ) (p : ℕ) :
    |(outgoingExpansion (fun j ↦ (q j : ℂ))
        (fun j ↦ planarToComplex (y j - B₁.center)) p
        (planarToComplex (x - B₁.center))).re -
        ∑ j, q j * Real.log ‖x - y j‖| ≤
      (5 / 2 : ℝ) * (3 / 5 : ℝ) ^ (p + 1) * ∑ j, |q j| := by
  rw [QuadtreeBox.inInteractionList_iff] at hinter
  obtain ⟨_, hlvl, _, hadj⟩ := hinter
  let w : ℂ := planarToComplex (x - B₁.center)
  let z : Fin N → ℂ := fun j ↦ planarToComplex (y j - B₁.center)
  have hsep : ∀ j, ‖z j‖ < ‖w‖ ∧ ‖z j / w‖ < 3 / 5 := fun j ↦ by
    obtain ⟨_, hw_ge, hratio⟩ := quadtreeBox_wellSeparated_ratio_le hlvl hadj (hy j) hx
    have hw_pos : 0 < ‖w‖ := by
      have hsqrt2_lt : Real.sqrt 2 < 3 / 2 :=
        (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      have hs_pos : 0 < B₁.sideLength := quadtreeBox_sideLength_pos B₁
      rw [norm_planarToComplex]
      have h54 : (5 / 4) * B₁.sideLength < ‖x - B₁.center‖ := by nlinarith
      exact lt_trans (by positivity) h54
    have hdiv : ‖z j / w‖ < 3 / 5 := by
      simpa [z, w, norm_div, norm_planarToComplex] using hratio
    have hlt : ‖z j‖ < ‖w‖ := by
      rw [norm_div, div_lt_iff₀ hw_pos] at hdiv
      linarith
    exact ⟨hlt, hdiv⟩
  have hlog : (∑ j, q j * Real.log ‖x - y j‖) =
      ∑ j, q j * ((Complex.log w).re + (Complex.log (1 - z j / w)).re) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub_xy : w - z j = planarToComplex (x - y j) := by
      simp only [w, z, ← planarToComplex_sub]
      congr 1
      abel
    rw [← norm_planarToComplex (x - y j), ← hsub_xy, ← Complex.log_re,
      re_log_sub_eq_re_add_re_log_one_sub_div (hsep j).1]
  rw [hlog, outgoing_real_sub_eq, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [abs_mul, mul_comm ((5 / 2 : ℝ) * (3 / 5 : ℝ) ^ (p + 1))]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hrem_lt := norm_multipoleRemainder_lt_of_div_lt (c := 3 / 5)
    (by norm_num) (hsep j).1 (hsep j).2 p
  have h52 : (1 / (1 - (3 / 5 : ℝ))) * (3 / 5 : ℝ) ^ (p + 1) =
      (5 / 2 : ℝ) * (3 / 5 : ℝ) ^ (p + 1) := by ring
  exact (Complex.abs_re_le_norm _).trans (hrem_lt.le.trans_eq h52)

end QuadtreeHierarchy

/-! ### 5. Source Discrepancy Counterexamples -/

section ErrataCounterexamples

/-- Counterexample to the source paper's multipole remainder bound expression
$\frac{1}{p+1} \cdot \frac{1}{|z/w| - 1} \cdot |z/w|^p$: at $p = 1$, $w = 3$, $z = 1$, the
convergence condition $\|z\| < \|w\|$ holds, yet the right-hand side evaluates to $-1/4 < 0$ while
the true remainder norm is nonnegative (and bounded by `norm_multipoleRemainder_le`). -/
theorem erratum_multipole_rhs_neg_counterexample :
    let p : ℕ := 1
    let w : ℂ := 3
    let z : ℂ := 1
    ‖z‖ < ‖w‖ ∧
      (1 / ((p + 1 : ℕ) : ℝ)) * (1 / (‖z / w‖ - 1)) * ‖z / w‖ ^ p = -1 / 4 ∧
      (1 / ((p + 1 : ℕ) : ℝ)) * (1 / (‖z / w‖ - 1)) * ‖z / w‖ ^ p < 0 ∧
      ¬ (‖multipoleRemainder w z p‖ ≤
        (1 / ((p + 1 : ℕ) : ℝ)) * (1 / (‖z / w‖ - 1)) * ‖z / w‖ ^ p) := by
  intro p w z
  have hnorm : ‖z‖ < ‖w‖ := by norm_num [z, w]
  have hrhs : (1 / ((p + 1 : ℕ) : ℝ)) * (1 / (‖z / w‖ - 1)) * ‖z / w‖ ^ p = -1 / 4 := by
    norm_num [p, w, z]
  have hneg : (1 / ((p + 1 : ℕ) : ℝ)) * (1 / (‖z / w‖ - 1)) * ‖z / w‖ ^ p < 0 := by
    linarith
  have hnot : ¬ (‖multipoleRemainder w z p‖ ≤
      (1 / ((p + 1 : ℕ) : ℝ)) * (1 / (‖z / w‖ - 1)) * ‖z / w‖ ^ p) := by
    linarith [norm_nonneg (multipoleRemainder w z p)]
  exact ⟨hnorm, hrhs, hneg, hnot⟩

/-- Counterexample to omitting the constant term $b_0 = \sum_{i=1}^M \tilde{q}_i \log w_i$ in the
incoming local expansion: at $M = 1$, $w = ![2]$, $q = ![1]$, $z = 0$, the separation condition
$\|z\| < \|w_0\|$ holds, yet the true potential has real part $\log 2 \ne 0$ whereas every
positive-power partial sum $-\sum_{k=0}^{p-1} b_{k+1} z^{k+1}$ vanishes at $z = 0$ (repaired by
`incomingLocalConst`, `hasSum_incomingExpansion`, and `abs_re_incomingExpansion_sub_le`). -/
theorem erratum_incoming_missing_const_counterexample :
    let M : ℕ := 1
    let w : Fin M → ℂ := ![2]
    let q : Fin M → ℂ := ![1]
    let z : ℂ := 0
    ‖z‖ < ‖w 0‖ ∧
      (∑ i : Fin M, q i * Complex.log (w i - z)).re = Real.log 2 ∧
      (Complex.log (w 0 - z)).re = Real.log 2 ∧
      (Complex.log (w 0 - z)).re ≠ 0 ∧
      ∀ p : ℕ, (-∑ k ∈ Finset.range p, incomingLocalCoeff q w k * z ^ (k + 1)).re = 0 := by
  intro M w q z
  have hnorm : ‖z‖ < ‖w 0‖ := by norm_num [z, w]
  have hlog : (Complex.log (w 0 - z)).re = Real.log 2 := by
    simp [w, z, Complex.log_re]
  have hsum : (∑ i : Fin M, q i * Complex.log (w i - z)).re = Real.log 2 := by
    simp [M, w, q, z, Complex.log_re]
  have hne : (Complex.log (w 0 - z)).re ≠ 0 := by
    rw [hlog]
    exact (Real.log_pos (by norm_num)).ne'
  have hvan : ∀ p : ℕ,
      (-∑ k ∈ Finset.range p, incomingLocalCoeff q w k * z ^ (k + 1)).re = 0 := by
    intro p
    simp [z]
  exact ⟨hnorm, hsum, hlog, hne, hvan⟩

end ErrataCounterexamples

end Papers.arxiv_2608_11462
