

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Li, "Conjecture About Arbitrary
   Even-Order Convexity of $w$-Optimization of the Split CIF", arXiv:2606.27260,
   https://arxiv.org/abs/2606.27260. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Matrix Curve Calculus, Trace Positivity, and Rational Extension

This module develops the differential and smoothness calculus for matrix curves, cyclic list-product
trace identities, square-root sandwich even-power trace positivity, and the Loewner positivity,
monotonicity, and smooth rational extension at $t = 0$ of $t \mapsto (t^{-1} A + B)^{-1}$ needed
for the Split Covariance Intersection Filter (Split CIF) $w$-optimization problem.

## Main declarations

- **Matrix curve inversion and log-determinant calculus**:
  `Papers.arxiv_2606_27260.SplitCif.hasDerivAt_matrix_inv`,
  `Papers.arxiv_2606_27260.SplitCif.deriv_matrix_inv`,
  `Papers.arxiv_2606_27260.SplitCif.contDiffAt_matrix_inv`,
  `Papers.arxiv_2606_27260.SplitCif.contDiffOn_matrix_inv`,
  `Papers.arxiv_2606_27260.SplitCif.hasDerivAt_log_det_matrix`,
  `Papers.arxiv_2606_27260.SplitCif.deriv_log_det_matrix`,
  `Papers.arxiv_2606_27260.SplitCif.contDiffAt_log_det_matrix`,
  `Papers.arxiv_2606_27260.SplitCif.contDiffOn_log_det_matrix`,
  `Papers.arxiv_2606_27260.SplitCif.trace_list_prod_rotate`,
  `Papers.arxiv_2606_27260.SplitCif.trace_list_prod_rotate_drop`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_matrix_trace`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDerivWithin_matrix_trace`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDerivWithin_Icc_eq_iteratedDeriv_of_ext`.
- **Square-root sandwich and even-power trace positivity**:
  `Papers.arxiv_2606_27260.SplitCif.trace_mul_pow_eq_sqrt_sandwich`,
  `Papers.arxiv_2606_27260.SplitCif.sqrt_inv_mul_pow_mul_sqrt`,
  `Papers.arxiv_2606_27260.SplitCif.mul_pow_mul_eq_sqrt_sandwich`,
  `Papers.arxiv_2606_27260.SplitCif.posSemidef_sqrt_sandwich_pow_even`,
  `Papers.arxiv_2606_27260.SplitCif.posSemidef_mul_pow_even_mul`,
  `Papers.arxiv_2606_27260.SplitCif.trace_mul_pow_even_nonneg`,
  `Papers.arxiv_2606_27260.SplitCif.trace_mul_pow_even_mul_nonneg`.
- **Positivity, monotonicity, and rational extension of `t ↦ (t⁻¹ • A + B)⁻¹`**:
  `Papers.arxiv_2606_27260.SplitCif.posDef_add_smul_of_pos_left`,
  `Papers.arxiv_2606_27260.SplitCif.posDef_inv_smul_add_of_pos`,
  `Papers.arxiv_2606_27260.SplitCif.le_inv_smul_add_of_mem_Ioc`,
  `Papers.arxiv_2606_27260.SplitCif.exists_contDiffOn_ext_inv_smul_add`,
  `Papers.arxiv_2606_27260.SplitCif.tendsto_inv_smul_add_zero_left`,
  `Papers.arxiv_2606_27260.SplitCif.posSemidef_limUnder_inv_smul_add`,
  `Papers.arxiv_2606_27260.SplitCif.tendsto_inv_smul_add_zero_right`.

## Source correspondence

- `LI_Hao_CAEOCWO.tex`:
  - `\label{eq:GF_lemmas}`: `Papers.arxiv_2606_27260.SplitCif.hasDerivAt_log_det_matrix`,
    `Papers.arxiv_2606_27260.SplitCif.hasDerivAt_matrix_inv`,
    `Papers.arxiv_2606_27260.SplitCif.trace_list_prod_rotate`,
    `Papers.arxiv_2606_27260.SplitCif.trace_list_prod_rotate_drop`.
  - `\label{eq:defineP}`, `\label{eq:P_pos_def}`:
    `Papers.arxiv_2606_27260.SplitCif.posDef_inv_smul_add_of_pos`,
    `Papers.arxiv_2606_27260.SplitCif.le_inv_smul_add_of_mem_Ioc`,
    `Papers.arxiv_2606_27260.SplitCif.exists_contDiffOn_ext_inv_smul_add`,
    `Papers.arxiv_2606_27260.SplitCif.tendsto_inv_smul_add_zero_left`,
    `Papers.arxiv_2606_27260.SplitCif.posSemidef_limUnder_inv_smul_add`,
    `Papers.arxiv_2606_27260.SplitCif.tendsto_inv_smul_add_zero_right`.
  - `\label{eq:P_2ndSpecial_dif_general}`, `\label{eq:P_2ndSpecial_dif_general_tr}`:
    `Papers.arxiv_2606_27260.SplitCif.sqrt_inv_mul_pow_mul_sqrt`,
    `Papers.arxiv_2606_27260.SplitCif.mul_pow_mul_eq_sqrt_sandwich`,
    `Papers.arxiv_2606_27260.SplitCif.posSemidef_sqrt_sandwich_pow_even`,
    `Papers.arxiv_2606_27260.SplitCif.posSemidef_mul_pow_even_mul`,
    `Papers.arxiv_2606_27260.SplitCif.trace_mul_pow_even_nonneg`,
    `Papers.arxiv_2606_27260.SplitCif.trace_mul_pow_even_mul_nonneg`.
-/

public section

noncomputable section

open scoped Matrix.Norms.Operator ContDiff Topology MatrixOrder

namespace Papers.arxiv_2606_27260.SplitCif

/-! ### Matrix Curve Inversion and Log-Det Calculus -/

private def traceCLM (ι : Type*) [Fintype ι] : Matrix ι ι ℝ →L[ℝ] ℝ :=
  ⟨Matrix.traceLinearMap ι ℝ ℝ, continuous_id.matrix_trace⟩

section MatrixCurveCalculus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Derivative of the inverse along a differentiable square matrix curve `t ↦ (M t)⁻¹` at any
point where `(M w).det ≠ 0`. -/
theorem hasDerivAt_matrix_inv {M : ℝ → Matrix ι ι ℝ} {M' : Matrix ι ι ℝ} {w : ℝ}
    (hM : HasDerivAt M M' w) (hdet : (M w).det ≠ 0) :
    HasDerivAt (fun t ↦ (M t)⁻¹) (-(M w)⁻¹ * M' * (M w)⁻¹) w := by
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det (M w)).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hinv := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq w hM hu
  have hfun : (fun t ↦ (M t)⁻¹) = fun t ↦ Ring.inverse (M t) :=
    funext fun t ↦ Matrix.nonsing_inv_eq_ringInverse (M t)
  rw [hfun]
  refine hinv.congr_deriv ?_
  change -((↑u⁻¹ : Matrix ι ι ℝ) * M' * (↑u⁻¹ : Matrix ι ι ℝ)) = -(M w)⁻¹ * M' * (M w)⁻¹
  rw [Matrix.coe_units_inv, hu, Matrix.neg_mul, Matrix.neg_mul]

/-- Value of `deriv (fun t ↦ (M t)⁻¹) w` for a curve differentiable at `w` with `(M w).det ≠ 0`.
-/
theorem deriv_matrix_inv {M : ℝ → Matrix ι ι ℝ} {w : ℝ}
    (hM : DifferentiableAt ℝ M w) (hdet : (M w).det ≠ 0) :
    deriv (fun t ↦ (M t)⁻¹) w = -(M w)⁻¹ * deriv M w * (M w)⁻¹ :=
  (hasDerivAt_matrix_inv hM.hasDerivAt hdet).deriv

/-- `C^n` regularity of matrix curve inversion at a point where `(M w).det ≠ 0`. -/
theorem contDiffAt_matrix_inv {n : ℕ∞ω} {M : ℝ → Matrix ι ι ℝ} {w : ℝ}
    (hM : ContDiffAt ℝ n M w) (hdet : (M w).det ≠ 0) :
    ContDiffAt ℝ n (fun t ↦ (M t)⁻¹) w := by
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det (M w)).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hring : ContDiffAt ℝ n Ring.inverse (M w) := hu ▸ contDiffAt_ringInverse ℝ u
  have hfun : (fun t ↦ (M t)⁻¹) = Ring.inverse ∘ M :=
    funext fun t ↦ Matrix.nonsing_inv_eq_ringInverse (M t)
  rw [hfun]
  exact hring.comp w hM

/-- `C^n` regularity of matrix curve inversion on a set where `(M w).det ≠ 0`. -/
theorem contDiffOn_matrix_inv {n : ℕ∞ω} {M : ℝ → Matrix ι ι ℝ} {s : Set ℝ}
    (hM : ContDiffOn ℝ n M s) (hdet : ∀ w ∈ s, (M w).det ≠ 0) :
    ContDiffOn ℝ n (fun t ↦ (M t)⁻¹) s := by
  intro w hw
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det (M w)).mpr (isUnit_iff_ne_zero.mpr (hdet w hw))
  have hring : ContDiffAt ℝ n Ring.inverse (M w) := hu ▸ contDiffAt_ringInverse ℝ u
  have hfun : (fun t ↦ (M t)⁻¹) = Ring.inverse ∘ M :=
    funext fun t ↦ Matrix.nonsing_inv_eq_ringInverse (M t)
  rw [hfun]
  exact hring.comp_contDiffWithinAt w (hM w hw)

/-- Derivative of `t ↦ Real.log (M t).det` along a differentiable matrix curve at an invertible
value. -/
theorem hasDerivAt_log_det_matrix {M : ℝ → Matrix ι ι ℝ} {M' : Matrix ι ι ℝ} {w : ℝ}
    (hM : HasDerivAt M M' w) (hdet : (M w).det ≠ 0) :
    HasDerivAt (fun t ↦ Real.log (M t).det) ((M w)⁻¹ * M').trace w :=
  ((Matrix.hasFDerivAt_log_det_of_det_ne_zero hdet).comp_hasDerivAt w hM).congr_deriv rfl

/-- Value of `deriv (fun t ↦ Real.log (M t).det) w` at an invertible point of a differentiable
matrix curve. -/
theorem deriv_log_det_matrix {M : ℝ → Matrix ι ι ℝ} {w : ℝ}
    (hM : DifferentiableAt ℝ M w) (hdet : (M w).det ≠ 0) :
    deriv (fun t ↦ Real.log (M t).det) w = ((M w)⁻¹ * deriv M w).trace :=
  (hasDerivAt_log_det_matrix hM.hasDerivAt hdet).deriv

/-- `C^n` regularity of `t ↦ Real.log (M t).det` at a point where `(M w).det ≠ 0`. -/
theorem contDiffAt_log_det_matrix {n : ℕ∞ω} {M : ℝ → Matrix ι ι ℝ} {w : ℝ}
    (hM : ContDiffAt ℝ n M w) (hdet : (M w).det ≠ 0) :
    ContDiffAt ℝ n (fun t ↦ Real.log (M t).det) w :=
  ((Matrix.contDiff_det.contDiffAt (x := M w)).comp w hM).log hdet

/-- `C^n` regularity of `t ↦ Real.log (M t).det` on a set where `(M w).det ≠ 0`. -/
theorem contDiffOn_log_det_matrix {n : ℕ∞ω} {M : ℝ → Matrix ι ι ℝ} {s : Set ℝ}
    (hM : ContDiffOn ℝ n M s) (hdet : ∀ w ∈ s, (M w).det ≠ 0) :
    ContDiffOn ℝ n (fun t ↦ Real.log (M t).det) s := fun w hw ↦
  ((Matrix.contDiff_det.contDiffAt (x := M w)).comp_contDiffWithinAt w (hM w hw)).log (hdet w hw)

/-- Cyclic trace shift by one factor in a list product of square matrices. -/
theorem trace_list_prod_rotate (A : Matrix ι ι ℝ) (L : List (Matrix ι ι ℝ)) :
    (A :: L).prod.trace = (L ++ [A]).prod.trace := by
  rw [List.prod_cons, List.prod_append, List.prod_singleton, Matrix.trace_mul_comm]

/-- Cyclic trace rotation of a list product of square matrices at an arbitrary split index `k`. -/
theorem trace_list_prod_rotate_drop (L : List (Matrix ι ι ℝ)) (k : ℕ) :
    L.prod.trace = (L.drop k ++ L.take k).prod.trace := by
  conv_lhs => rw [← List.take_append_drop k L]
  rw [List.prod_append, List.prod_append, Matrix.trace_mul_comm]

end MatrixCurveCalculus

section MatrixCurveTrace

variable {ι : Type*} [Fintype ι]

/-- Iterated derivatives commute with the matrix trace on `C^n` matrix curves. -/
theorem iteratedDeriv_matrix_trace {n : ℕ} {M : ℝ → Matrix ι ι ℝ} {w : ℝ}
    (hM : ContDiffAt ℝ n M w) :
    iteratedDeriv n (fun t ↦ (M t).trace) w = (iteratedDeriv n M w).trace := by
  have hcomp := congrArg
    (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ ℝ) ℝ ↦ L fun _ ↦ 1)
    ((traceCLM ι).iteratedFDeriv_comp_left hM (i := n) le_rfl)
  rw [iteratedDeriv, iteratedDeriv]
  exact hcomp

/-- Iterated derivatives within a unique-diff domain commute with the matrix trace. -/
theorem iteratedDerivWithin_matrix_trace {n : ℕ} {M : ℝ → Matrix ι ι ℝ} {s : Set ℝ} {w : ℝ}
    (hs : UniqueDiffOn ℝ s) (hw : w ∈ s) (hM : ContDiffWithinAt ℝ n M s w) :
    iteratedDerivWithin n (fun t ↦ (M t).trace) s w = (iteratedDerivWithin n M s w).trace := by
  have hcomp := congrArg
    (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ ℝ) ℝ ↦ L fun _ ↦ 1)
    ((traceCLM ι).iteratedFDerivWithin_comp_left hM hs hw (i := n) le_rfl)
  rw [iteratedDerivWithin, iteratedDerivWithin]
  exact hcomp

end MatrixCurveTrace

/-- On a nontrivial closed interval `[a, b]`, the iterated derivative within `[a, b]` of any
function agreeing on `[a, b]` with a `C^m` function `g` equals `iteratedDeriv m g w`. -/
theorem iteratedDerivWithin_Icc_eq_iteratedDeriv_of_ext {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E} {a b : ℝ} (hab : a < b)
    {m : ℕ} {w : ℝ} (hw : w ∈ Set.Icc a b) (heq : ∀ t ∈ Set.Icc a b, f t = g t)
    (hg : ContDiffAt ℝ m g w) :
    iteratedDerivWithin m f (Set.Icc a b) w = iteratedDeriv m g w := by
  rw [iteratedDerivWithin_congr heq hw]
  exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hg hw

/-! ### Square-Root Sandwich and Even-Power Trace Positivity -/

section SqrtSandwich

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Cyclic trace equivalence between `(P * A) ^ m` and the square-root sandwich
`(CFC.sqrt P * A * CFC.sqrt P) ^ m` for positive-semidefinite `P`. -/
theorem trace_mul_pow_eq_sqrt_sandwich {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (A : Matrix ι ι ℝ) (m : ℕ) :
    ((P * A) ^ m).trace = ((CFC.sqrt P * A * CFC.sqrt P) ^ m).trace := by
  have hsq : CFC.sqrt P * CFC.sqrt P = P := CFC.sqrt_mul_sqrt_self P hP.nonneg
  calc ((P * A) ^ m).trace
      = ((CFC.sqrt P * (CFC.sqrt P * A)) ^ m).trace := by
          rw [← Matrix.mul_assoc, hsq]
    _ = (((CFC.sqrt P * A) * CFC.sqrt P) ^ m).trace :=
          Matrix.trace_mul_pow_comm (CFC.sqrt P) (CFC.sqrt P * A) m

/-- Conjugation identity
`(CFC.sqrt P⁻¹) * (P * A) ^ m * CFC.sqrt P = (CFC.sqrt P * A * CFC.sqrt P) ^ m` for
positive-definite `P`. -/
theorem sqrt_inv_mul_pow_mul_sqrt {P : Matrix ι ι ℝ} (hP : P.PosDef)
    (A : Matrix ι ι ℝ) (m : ℕ) :
    CFC.sqrt P⁻¹ * (P * A) ^ m * CFC.sqrt P = (CFC.sqrt P * A * CFC.sqrt P) ^ m := by
  set S := CFC.sqrt P
  have hSsq : S * S = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hSunit : IsUnit S := hP.isStrictlyPositive.isUnit_cfcSqrt P
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
  have hSinv_l : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hSdet
  have hSinv_r : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hSdet
  rw [← hP.posSemidef.inv_sqrt]
  change S⁻¹ * (P * A) ^ m * S = (S * A * S) ^ m
  induction m with
  | zero => simp [hSinv_l]
  | succ k ih =>
      calc S⁻¹ * (P * A) ^ (k + 1) * S
          = (S⁻¹ * (P * A) ^ k * S) * (S⁻¹ * (P * A) * S) := by
              rw [pow_succ]
              simp only [Matrix.mul_assoc]
              congr 2
              rw [← Matrix.mul_assoc S S⁻¹, hSinv_r, Matrix.one_mul]
        _ = (S * A * S) ^ k * (S * A * S) := by
              rw [ih, ← hSsq]
              congr 1
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc S⁻¹ S, hSinv_l, Matrix.one_mul]
        _ = (S * A * S) ^ (k + 1) := (pow_succ _ _).symm

/-- Sandwich factorization
`(P * A) ^ m * P = CFC.sqrt P * (CFC.sqrt P * A * CFC.sqrt P) ^ m * CFC.sqrt P` for
positive-semidefinite `P`. -/
theorem mul_pow_mul_eq_sqrt_sandwich {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (A : Matrix ι ι ℝ) (m : ℕ) :
    (P * A) ^ m * P = CFC.sqrt P * (CFC.sqrt P * A * CFC.sqrt P) ^ m * CFC.sqrt P := by
  set S := CFC.sqrt P
  have hSsq : S * S = P := CFC.sqrt_mul_sqrt_self P hP.nonneg
  induction m with
  | zero => simp [hSsq]
  | succ k ih =>
      calc (P * A) ^ (k + 1) * P
          = (P * A) * ((P * A) ^ k * P) := by rw [pow_succ', Matrix.mul_assoc]
        _ = (S * S * A) * (S * (S * A * S) ^ k * S) := by rw [ih, hSsq]
        _ = S * ((S * A * S) * (S * A * S) ^ k) * S := by simp only [Matrix.mul_assoc]
        _ = S * (S * A * S) ^ (k + 1) * S := by rw [← pow_succ']

/-- Any even power of the square-root sandwich `(CFC.sqrt P * A * CFC.sqrt P) ^ (2 * k)` is
positive semidefinite when `A` is Hermitian. -/
theorem posSemidef_sqrt_sandwich_pow_even (P : Matrix ι ι ℝ) {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (k : ℕ) :
    ((CFC.sqrt P * A * CFC.sqrt P) ^ (2 * k)).PosSemidef := by
  set M := CFC.sqrt P * A * CFC.sqrt P
  have hM : M.IsHermitian := Matrix.isHermitian_sqrt_mul_mul_sqrt P hA
  have hM2 : (M ^ 2).PosSemidef := by
    rw [sq]
    simpa only [hM.eq] using Matrix.posSemidef_conjTranspose_mul_self M
  simpa only [pow_mul] using hM2.pow k

/-- For positive-semidefinite `P` and Hermitian `A`, `(P * A) ^ (2 * k) * P` is positive
semidefinite. -/
theorem posSemidef_mul_pow_even_mul {P A : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (hA : A.IsHermitian) (k : ℕ) :
    ((P * A) ^ (2 * k) * P).PosSemidef := by
  rw [mul_pow_mul_eq_sqrt_sandwich hP A (2 * k)]
  have hS : (CFC.sqrt P).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  simpa only [hS.eq] using
    (posSemidef_sqrt_sandwich_pow_even P hA k).mul_mul_conjTranspose_same (CFC.sqrt P)

/-- Trace nonnegativity of even powers `(P * A) ^ (2 * k)` for `P.PosSemidef` and `A.IsHermitian`.
-/
theorem trace_mul_pow_even_nonneg {P A : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (hA : A.IsHermitian) (k : ℕ) :
    0 ≤ ((P * A) ^ (2 * k)).trace := by
  rw [trace_mul_pow_eq_sqrt_sandwich hP A (2 * k)]
  exact (posSemidef_sqrt_sandwich_pow_even P hA k).trace_nonneg

/-- Trace nonnegativity of `(P * A) ^ (2 * k) * P` for `P.PosSemidef` and `A.IsHermitian`. -/
theorem trace_mul_pow_even_mul_nonneg {P A : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (hA : A.IsHermitian) (k : ℕ) :
    0 ≤ ((P * A) ^ (2 * k) * P).trace :=
  (posSemidef_mul_pow_even_mul hP hA k).trace_nonneg

end SqrtSandwich

/-! ### Positivity, Monotonicity, and Smooth Rational Extension of `t ↦ (t⁻¹ • A + B)⁻¹` -/

section RationalExtension

section Order

variable {ι : Type*}

/-- Positive definiteness of `t • A + B` for all `t > 0` when `A`, `B` are positive semidefinite
and `A + B` is positive definite. -/
theorem posDef_add_smul_of_pos_left {A B : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hAB : (A + B).PosDef) {t : ℝ} (ht : 0 < t) :
    (t • A + B).PosDef := by
  let c : ℝ := min t 1
  have hc_pos : 0 < c := lt_min ht zero_lt_one
  have hdecomp : t • A + B = c • (A + B) + ((t - c) • A + (1 - c) • B) := by module
  rw [hdecomp]
  exact (hAB.smul hc_pos).add_posSemidef
    ((hA.smul (sub_nonneg.mpr (min_le_left t 1))).add
      (hB.smul (sub_nonneg.mpr (min_le_right t 1))))

/-- Positive definiteness of `w⁻¹ • A + B` for `w > 0` when `A`, `B` are positive semidefinite and
`A + B` is positive definite. -/
theorem posDef_inv_smul_add_of_pos {A B : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hAB : (A + B).PosDef) {w : ℝ} (hw : 0 < w) :
    (w⁻¹ • A + B).PosDef :=
  posDef_add_smul_of_pos_left hA hB hAB (inv_pos.mpr hw)

/-- Loewner lower bound `A + B ≤ w⁻¹ • A + B` for positive-semidefinite `A` and `w ∈ (0, 1]`. -/
theorem le_inv_smul_add_of_mem_Ioc {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (B : Matrix ι ι ℝ)
    {w : ℝ} (hw : w ∈ Set.Ioc 0 1) :
    A + B ≤ w⁻¹ • A + B := by
  rw [Matrix.le_iff]
  have hsub : (w⁻¹ • A + B) - (A + B) = (w⁻¹ - 1) • A := by module
  rw [hsub]
  exact hA.smul (sub_nonneg.mpr ((one_le_inv₀ hw.1).mpr hw.2))

end Order

section SmoothExt

private lemma unitary_mul_transpose_self {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℝ) :
    (U : Matrix n n ℝ) * (U : Matrix n n ℝ).transpose = 1 := by
  simpa only [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose,
    Unitary.coe_star] using Unitary.coe_mul_star_self U

private lemma unitary_transpose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℝ) :
    (U : Matrix n n ℝ).transpose * (U : Matrix n n ℝ) = 1 := by
  simpa only [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose,
    Unitary.coe_star] using Unitary.coe_star_mul_self U

private lemma diagonal_reindex_sumCompl {ι : Type*} [DecidableEq ι] (lam : ι → ℝ) :
    let e : {i : ι // lam i = 0} ⊕ {i : ι // lam i ≠ 0} ≃ ι :=
      Equiv.sumCompl (fun i ↦ lam i = 0)
    (Matrix.diagonal lam).reindex e.symm e.symm =
      Matrix.fromBlocks 0 0 0 (Matrix.diagonal (fun j : {i : ι // lam i ≠ 0} ↦ lam j.1)) := by
  intro e
  ext (i | i) (j | j)
  · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, e, Equiv.sumCompl_apply_inl]
    by_cases hij : i = j
    · subst hij; simp [i.2]
    · simp [Subtype.coe_ne_coe.mpr hij]
  · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, e, Equiv.sumCompl_apply_inl,
      Equiv.sumCompl_apply_inr]
    exact Matrix.diagonal_apply_ne _ fun h ↦ j.2 (h ▸ i.2)
  · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, e, Equiv.sumCompl_apply_inr,
      Equiv.sumCompl_apply_inl]
    exact Matrix.diagonal_apply_ne _ fun h ↦ i.2 (h ▸ j.2)
  · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      Matrix.fromBlocks_apply₂₂, e, Equiv.sumCompl_apply_inr]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Subtype.coe_ne_coe.mpr hij]

private lemma posDef_toBlocks₁₁_of_diagonal_add {ι : Type*} [DecidableEq ι]
    {lam : ι → ℝ} {Q : Matrix ι ι ℝ} (hDQ : (Matrix.diagonal lam + Q).PosDef) :
    let e : {i : ι // lam i = 0} ⊕ {i : ι // lam i ≠ 0} ≃ ι :=
      Equiv.sumCompl (fun i ↦ lam i = 0)
    (Q.reindex e.symm e.symm).toBlocks₁₁.PosDef := by
  intro e
  have hre : ((Matrix.diagonal lam + Q).reindex e.symm e.symm).PosDef :=
    hDQ.submatrix e.injective
  have hsub : (Q.reindex e.symm e.symm).toBlocks₁₁ =
      ((Matrix.diagonal lam + Q).reindex e.symm e.symm).submatrix Sum.inl Sum.inl := by
    ext i j
    simp only [Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.reindex_apply, Equiv.symm_symm,
      Matrix.submatrix_apply, Matrix.add_apply, e, Equiv.sumCompl_apply_inl]
    by_cases hij : i = j
    · subst hij; simp [i.2]
    · simp [Subtype.coe_ne_coe.mpr hij]
  rw [hsub]
  exact hre.submatrix Sum.inl_injective

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma spectral_diag_add_posDef
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hAB : (A + B).PosDef) :
    let lam := hA.isHermitian.eigenvalues
    let U : Matrix ι ι ℝ := hA.isHermitian.eigenvectorUnitary
    let Q : Matrix ι ι ℝ := U.transpose * B * U
    U * U.transpose = 1 ∧ U.transpose * U = 1 ∧
      A = U * Matrix.diagonal lam * U.transpose ∧ B = U * Q * U.transpose ∧
      (Matrix.diagonal lam + Q).PosDef := by
  intro lam U Q
  have hU_mul : U * U.transpose = 1 := unitary_mul_transpose_self hA.isHermitian.eigenvectorUnitary
  have hU_mul' : U.transpose * U = 1 := unitary_transpose_mul_self hA.isHermitian.eigenvectorUnitary
  have hU_unit : IsUnit U :=
    (Matrix.isUnit_iff_isUnit_det U).mpr (Matrix.isUnit_det_of_right_inverse hU_mul)
  have hA_spec : A = U * Matrix.diagonal lam * U.transpose := by
    have hs := hA.isHermitian.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hs
  have hB_eq : B = U * Q * U.transpose := by
    calc B = (U * U.transpose) * B * (U * U.transpose) := by
          rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
      _ = U * Q * U.transpose := by simp only [Q, Matrix.mul_assoc]
  have hDQ_pd : (Matrix.diagonal lam + Q).PosDef := by
    have hconj : (U.conjTranspose * (A + B) * U).PosDef :=
      hAB.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hU_unit)
    have hEq : U.conjTranspose * (A + B) * U = Matrix.diagonal lam + Q := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_add, Matrix.add_mul]
      conv_lhs =>
        lhs
        rw [hA_spec]
        simp only [Matrix.mul_assoc]
        rw [hU_mul', Matrix.mul_one, ← Matrix.mul_assoc, hU_mul', Matrix.one_mul]
    rwa [hEq] at hconj
  exact ⟨hU_mul, hU_mul', hA_spec, hB_eq, hDQ_pd⟩

/-- Smooth rational extension of `t ↦ (t⁻¹ • A + B)⁻¹` across `t = 0`: there exist `δ > 0` and
a `C^⊤` curve `F : ℝ → Matrix ι ι ℝ` on `Set.Ioi (-δ)` that is Hermitian on `Set.Ioi (-δ)`,
positive semidefinite on `Set.Ici 0`, and agrees with `(t⁻¹ • A + B)⁻¹` for `t > 0`. -/
theorem exists_contDiffOn_ext_inv_smul_add {A B : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hAB : (A + B).PosDef) :
    ∃ δ > 0, ∃ F : ℝ → Matrix ι ι ℝ,
      ContDiffOn ℝ ⊤ F (Set.Ioi (-δ)) ∧
        (∀ t ∈ Set.Ioi (-δ), (F t).IsHermitian) ∧
        (∀ t ∈ Set.Ici 0, (F t).PosSemidef) ∧
        (∀ t > 0, F t = (t⁻¹ • A + B)⁻¹) := by
  let lam : ι → ℝ := hA.isHermitian.eigenvalues
  let U : Matrix ι ι ℝ := hA.isHermitian.eigenvectorUnitary
  let Q : Matrix ι ι ℝ := U.transpose * B * U
  obtain ⟨hU_mul, hU_mul', hA_spec, hB_eq, hDQ_pd⟩ := spectral_diag_add_posDef hA hAB
  let ι₀ := {i : ι // lam i = 0}
  let ι₁ := {i : ι // lam i ≠ 0}
  let e : ι₀ ⊕ ι₁ ≃ ι := Equiv.sumCompl (fun i ↦ lam i = 0)
  let D : Matrix ι₁ ι₁ ℝ := Matrix.diagonal (fun j : ι₁ ↦ lam j.1)
  have hdiag_re : (Matrix.diagonal lam).reindex e.symm e.symm = Matrix.fromBlocks 0 0 0 D :=
    diagonal_reindex_sumCompl lam
  have hD_pd : D.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro j
    exact lt_of_le_of_ne (hA.eigenvalues_nonneg j.1) j.2.symm
  let Qtilde : Matrix (ι₀ ⊕ ι₁) (ι₀ ⊕ ι₁) ℝ := Q.reindex e.symm e.symm
  let Q₁₁ : Matrix ι₀ ι₀ ℝ := Qtilde.toBlocks₁₁
  let Q₁₂ : Matrix ι₀ ι₁ ℝ := Qtilde.toBlocks₁₂
  let Q₂₁ : Matrix ι₁ ι₀ ℝ := Qtilde.toBlocks₂₁
  let Q₂₂ : Matrix ι₁ ι₁ ℝ := Qtilde.toBlocks₂₂
  have hQ₁₁_pd : Q₁₁.PosDef := posDef_toBlocks₁₁_of_diagonal_add hDQ_pd
  let L₀ : Matrix (ι₀ ⊕ ι₁) (ι₀ ⊕ ι₁) ℝ := Matrix.fromBlocks 1 0 0 0
  let L₁ : Matrix (ι₀ ⊕ ι₁) (ι₀ ⊕ ι₁) ℝ := Matrix.fromBlocks 0 0 0 1
  let L (t : ℝ) : Matrix (ι₀ ⊕ ι₁) (ι₀ ⊕ ι₁) ℝ := L₀ + t • L₁
  let M₀ : Matrix (ι₀ ⊕ ι₁) (ι₀ ⊕ ι₁) ℝ := Matrix.fromBlocks Q₁₁ Q₁₂ 0 D
  let M₁ : Matrix (ι₀ ⊕ ι₁) (ι₀ ⊕ ι₁) ℝ := Matrix.fromBlocks 0 0 Q₂₁ Q₂₂
  let M (t : ℝ) : Matrix (ι₀ ⊕ ι₁) (ι₀ ⊕ ι₁) ℝ := M₀ + t • M₁
  have hL_eq (t : ℝ) : L t = Matrix.fromBlocks 1 0 0 (t • 1) := by
    simp [L, L₀, L₁, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
  have hM_eq (t : ℝ) : M t = Matrix.fromBlocks Q₁₁ Q₁₂ (t • Q₂₁) (D + t • Q₂₂) := by
    simp [M, M₀, M₁, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
  have hM0_det : (M 0).det ≠ 0 := by
    have h0 : M 0 = Matrix.fromBlocks Q₁₁ Q₁₂ 0 D := by simp [M, M₀]
    rw [h0, Matrix.det_fromBlocks_zero₂₁]
    exact mul_ne_zero hQ₁₁_pd.det_pos.ne' hD_pd.det_pos.ne'
  have hM_cont : Continuous (fun t : ℝ ↦ (M t).det) :=
    (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
  have hnhds : {t : ℝ | (M t).det ≠ 0} ∈ 𝓝 (0 : ℝ) :=
    isOpen_ne.preimage hM_cont |>.mem_nhds hM0_det
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hM_det : ∀ t ∈ Set.Ioo (-δ) δ, (M t).det ≠ 0 := fun t ht ↦
    hδ_ball (by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using ht)
  let Ptilde (t : ℝ) : Matrix (ι₀ ⊕ ι₁) (ι₀ ⊕ ι₁) ℝ :=
    (t⁻¹ • Matrix.diagonal lam + Q).reindex e.symm e.symm
  have hPtilde_mul (t : ℝ) : U * (Ptilde t).reindex e e * U.transpose = t⁻¹ • A + B := by
    have hre : (Ptilde t).reindex e e = t⁻¹ • Matrix.diagonal lam + Q := by
      simp [Ptilde]
    rw [hre, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← hA_spec, ← hB_eq]
  have hLP (t : ℝ) (ht : t ≠ 0) : L t * Ptilde t = M t := by
    have hPt_blocks : Ptilde t = Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ (t⁻¹ • D + Q₂₂) := by
      have hre_add :
          Ptilde t = t⁻¹ • (Matrix.diagonal lam).reindex e.symm e.symm + Qtilde := by
        change (Matrix.reindexLinearEquiv ℝ ℝ e.symm e.symm)
            (t⁻¹ • Matrix.diagonal lam + Q) =
          t⁻¹ • (Matrix.reindexLinearEquiv ℝ ℝ e.symm e.symm) (Matrix.diagonal lam) + Qtilde
        rw [map_add, map_smul]
        rfl
      rw [hre_add, hdiag_re, Matrix.fromBlocks_smul]
      conv_lhs => rhs; rw [← Matrix.fromBlocks_toBlocks Qtilde]
      rw [Matrix.fromBlocks_add]
      simp only [smul_zero, zero_add]
      rfl
    rw [hL_eq, hPt_blocks, hM_eq, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add, Matrix.smul_mul,
      Matrix.mul_add, Matrix.mul_smul, smul_zero, smul_smul, inv_mul_cancel₀ ht, one_smul]
  let Φ : Matrix (ι₀ ⊕ ι₁) (ι₀ ⊕ ι₁) ℝ →L[ℝ] Matrix ι ι ℝ :=
    { toFun := fun X ↦ U * X.reindex e e * U.transpose
      map_add' := fun X Y ↦ by
        change U * Matrix.reindexLinearEquiv ℝ ℝ e e (X + Y) * U.transpose = _
        rw [map_add, Matrix.mul_add, Matrix.add_mul]
        rfl
      map_smul' := fun c X ↦ by
        change U * Matrix.reindexLinearEquiv ℝ ℝ e e (c • X) * U.transpose = _
        rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]
        rfl
      cont :=
        (continuous_const.mul ((continuous_id.matrix_reindex e e))).mul continuous_const }
  let G (t : ℝ) : Matrix ι ι ℝ := Φ ((M t)⁻¹ * L t)
  have hG_eq (t : ℝ) (ht0 : t ≠ 0) (htM : (M t).det ≠ 0) :
      G t = (t⁻¹ • A + B)⁻¹ := by
    symm
    refine Matrix.inv_eq_left_inv ?_
    have hinv_P : ((M t)⁻¹ * L t) * Ptilde t = 1 := by
      rw [Matrix.mul_assoc, hLP t ht0, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr htM)]
    calc G t * (t⁻¹ • A + B)
        = (U * ((M t)⁻¹ * L t).reindex e e * U.transpose) *
            (U * (Ptilde t).reindex e e * U.transpose) := by
            rw [← hPtilde_mul t]; rfl
      _ = U * (((M t)⁻¹ * L t).reindex e e * (Ptilde t).reindex e e) * U.transpose := by
            simp only [Matrix.mul_assoc]
            congr 2
            rw [← Matrix.mul_assoc U.transpose, hU_mul', Matrix.one_mul]
      _ = U * (((M t)⁻¹ * L t) * Ptilde t).reindex e e * U.transpose := by
            simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
      _ = U * 1 * U.transpose := by rw [hinv_P, Matrix.reindex_apply, Matrix.submatrix_one_equiv]
      _ = 1 := by rw [Matrix.mul_one, hU_mul]
  let F (t : ℝ) : Matrix ι ι ℝ := if t ≤ 0 then G t else (t⁻¹ • A + B)⁻¹
  have hF_pos : ∀ t > 0, F t = (t⁻¹ • A + B)⁻¹ := fun t ht ↦ ite_eq_right (not_le.mpr ht)
  have hF_Ioo : ∀ t ∈ Set.Ioo (-δ) δ, F t = G t := fun t ht ↦ by
    by_cases ht0 : t ≤ 0
    · exact ite_eq_left ht0
    · have hgt : 0 < t := lt_of_not_ge ht0
      exact (ite_eq_right ht0).trans (hG_eq t hgt.ne' (hM_det t ht)).symm
  have hF_cd : ContDiffOn ℝ ⊤ F (Set.Ioi (-δ)) := by
    refine contDiffOn_of_locally_contDiffOn fun t ht ↦ ?_
    by_cases htd : t < δ
    · refine ⟨Set.Ioo (-δ) δ, isOpen_Ioo, ⟨ht, htd⟩, ?_⟩
      have hG_cd : ContDiffOn ℝ ⊤ G (Set.Ioo (-δ) δ) := by
        have hM_cd : ContDiff ℝ ⊤ M :=
          contDiff_const.add (contDiff_id.smul contDiff_const)
        have hL_cd : ContDiff ℝ ⊤ L :=
          contDiff_const.add (contDiff_id.smul contDiff_const)
        have hMinv_cd : ContDiffOn ℝ ⊤ (fun s ↦ (M s)⁻¹) (Set.Ioo (-δ) δ) :=
          contDiffOn_matrix_inv hM_cd.contDiffOn hM_det
        exact Φ.contDiff.comp_contDiffOn (hMinv_cd.mul hL_cd.contDiffOn)
      exact hG_cd.congr_mono (fun s hs ↦ hF_Ioo s hs.2) Set.inter_subset_right
    · have hgt : 0 < t := lt_of_lt_of_le hδ_pos (not_lt.mp htd)
      refine ⟨Set.Ioi 0, isOpen_Ioi, hgt, ?_⟩
      have hcurve_cd : ContDiffOn ℝ ⊤ (fun s : ℝ ↦ s⁻¹ • A + B) (Set.Ioi 0) :=
        ((contDiffOn_id.inv fun s hs ↦ (Set.mem_Ioi.mp hs).ne').smul contDiffOn_const).add
          contDiffOn_const
      have hinv_cd : ContDiffOn ℝ ⊤ (fun s : ℝ ↦ (s⁻¹ • A + B)⁻¹) (Set.Ioi 0) :=
        contDiffOn_matrix_inv hcurve_cd fun s hs ↦
          (posDef_inv_smul_add_of_pos hA hB hAB hs).det_pos.ne'
      exact hinv_cd.congr_mono (fun s hs ↦ hF_pos s hs.2) Set.inter_subset_right
  have hF_psd : ∀ t ∈ Set.Ici 0, (F t).PosSemidef := fun t ht ↦ by
    rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | hgt
    · have hcont0 : ContinuousAt F 0 :=
        hF_cd.continuousOn.continuousAt (isOpen_Ioi.mem_nhds (neg_lt_zero.mpr hδ_pos))
      have htend : Filter.Tendsto F (𝓝[>] 0) (𝓝 (F 0)) :=
        hcont0.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), (F s).PosSemidef := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        rw [hF_pos s hs]
        exact (posDef_inv_smul_add_of_pos hA hB hAB hs).inv.posSemidef
      exact isClosed_setOfPred_posSemidef.mem_of_tendsto htend hev
    · rw [hF_pos t hgt]
      exact (posDef_inv_smul_add_of_pos hA hB hAB hgt).inv.posSemidef
  have hF_herm : ∀ t ∈ Set.Ioi (-δ), (F t).IsHermitian := fun t ht ↦ by
    by_cases ht0 : 0 ≤ t
    · exact (hF_psd t ht0).isHermitian
    · have hlt : t < 0 := lt_of_not_ge ht0
      have hmem : t ∈ Set.Ioo (-δ) δ := ⟨ht, hlt.trans hδ_pos⟩
      rw [hF_Ioo t hmem, hG_eq t hlt.ne (hM_det t hmem)]
      exact ((hA.isHermitian.smul (rfl : star t⁻¹ = t⁻¹)).add hB.isHermitian).inv
  exact ⟨δ, hδ_pos, F, hF_cd, hF_herm, hF_psd, hF_pos⟩

/-- Right-hand limit existence for `t ↦ (t⁻¹ • A + B)⁻¹` at `0⁺`, converging to
`Filter.limUnder (𝓝[>] 0) (fun t ↦ (t⁻¹ • A + B)⁻¹)`. -/
theorem tendsto_inv_smul_add_zero_left {A B : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hAB : (A + B).PosDef) :
    Filter.Tendsto (fun t : ℝ ↦ (t⁻¹ • A + B)⁻¹) (𝓝[>] 0)
      (𝓝 (Filter.limUnder (𝓝[>] (0 : ℝ)) (fun t ↦ (t⁻¹ • A + B)⁻¹))) := by
  obtain ⟨δ, hδ, F, hF_cd, _, _, hF_pos⟩ := exists_contDiffOn_ext_inv_smul_add hA hB hAB
  have hcont0 : ContinuousAt F 0 :=
    hF_cd.continuousOn.continuousAt (isOpen_Ioi.mem_nhds (neg_lt_zero.mpr hδ))
  have htendF : Filter.Tendsto F (𝓝[>] 0) (𝓝 (F 0)) :=
    hcont0.tendsto.mono_left nhdsWithin_le_nhds
  have htend : Filter.Tendsto (fun t : ℝ ↦ (t⁻¹ • A + B)⁻¹) (𝓝[>] 0) (𝓝 (F 0)) :=
    htendF.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ hF_pos t ht)
  exact tendsto_nhds_limUnder ⟨F 0, htend⟩

/-- The `0⁺`-limit `Filter.limUnder (𝓝[>] 0) (fun t ↦ (t⁻¹ • A + B)⁻¹)` is positive semidefinite.
-/
theorem posSemidef_limUnder_inv_smul_add {A B : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hAB : (A + B).PosDef) :
    (Filter.limUnder (𝓝[>] (0 : ℝ)) (fun t : ℝ ↦ (t⁻¹ • A + B)⁻¹)).PosSemidef := by
  have htend := tendsto_inv_smul_add_zero_left hA hB hAB
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ((t⁻¹ • A + B)⁻¹).PosSemidef := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (posDef_inv_smul_add_of_pos hA hB hAB ht).inv.posSemidef
  exact isClosed_setOfPred_posSemidef.mem_of_tendsto htend hev

/-- Left-hand limit at `1⁻` for `t ↦ ((1 - t)⁻¹ • A + B)⁻¹`, matching the `0⁺`-limit of
`t ↦ (t⁻¹ • A + B)⁻¹`. -/
theorem tendsto_inv_smul_add_zero_right {A B : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hAB : (A + B).PosDef) :
    Filter.Tendsto (fun t : ℝ ↦ ((1 - t)⁻¹ • A + B)⁻¹) (𝓝[<] 1)
      (𝓝 (Filter.limUnder (𝓝[>] (0 : ℝ)) (fun t : ℝ ↦ (t⁻¹ • A + B)⁻¹))) := by
  have h1sub : Filter.Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : ContinuousAt (fun t : ℝ ↦ 1 - t) 1 := by fun_prop
      simpa only [sub_self] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.mpr ht
  exact (tendsto_inv_smul_add_zero_left hA hB hAB).comp h1sub

end SmoothExt

end RationalExtension

end Papers.arxiv_2606_27260.SplitCif
