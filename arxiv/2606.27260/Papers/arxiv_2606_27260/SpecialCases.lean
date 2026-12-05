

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

public import Papers.arxiv_2606_27260.ConvexityConjecture

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Proof of the Split CIF Even-Order Convexity Conjecture for Special Cases

This module establishes the Split Covariance Intersection Filter (Split CIF) arbitrary
even-order convexity conjecture (`Papers.arxiv_2606_27260.SplitCif.SplitCifLogDetEvenConvexity`
and `Papers.arxiv_2606_27260.SplitCif.SplitCifTraceEvenConvexity`) together with arbitrary
even-order Loewner matrix convexity (`Papers.arxiv_2606_27260.SplitCif.HasMatrixOrderConvexityOn`)
for the two classical special cases:

1. **First Special Case (Kalman Filter Reduction, $\mathbf{P}_{1d} = \mathbf{P}_{2d} =
   \mathbf{0}$)**:
   `splitCifCov 0 P1i 0 P2i w = (P1i⁻¹ + P2i⁻¹)⁻¹` is constant in $w \in \mathbb{R}$, so all
   derivatives of order $m \ge 1$ vanish identically, yielding even-order convexity unconditionally
   and proving `Papers.arxiv_2606_27260.SplitCif.splitCif_first_special_case` under the standing
   positive-definiteness hypotheses.
2. **Second Special Case (Covariance Intersection Reduction, $\mathbf{P}_{1i} = \mathbf{P}_{2i} =
   \mathbf{0}$)**:
   With $\mathbf{A} = \mathbf{P}_{1d}^{-1} - \mathbf{P}_{2d}^{-1}$
   (`Papers.arxiv_2606_27260.SplitCif.splitCifCiA`) and $\mathbf{B} = \mathbf{P}_{2d}^{-1}$
   (`Papers.arxiv_2606_27260.SplitCif.splitCifCiB`), `splitCifCov P1d 0 P2d 0 w =
   (w • A + B)⁻¹` is positive definite throughout $w \in [0, 1]$, yielding explicit inductive
   formulas for all $m$-th-order derivatives of $\mathbf{P}(w)$, $\ln\det\mathbf{P}(w)$, and
   $\mathrm{tr}\{\mathbf{P}(w)\}$, square-root sandwich factorizations at even orders $m = 2k$,
   arbitrary even-order convexity, and
   `Papers.arxiv_2606_27260.SplitCif.splitCif_second_special_case`.
3. **Non-Commuting `Fin 2` Witnesses**:
   `Papers.arxiv_2606_27260.SplitCif.splitCif_special_cases_witness_finTwo` exhibits explicit
   non-diagonal, non-commuting $2 \times 2$ positive-definite matrices instantiating both special
   cases.

## Main declarations

- **First special case (Kalman filter reduction)**:
  `Papers.arxiv_2606_27260.SplitCif.splitCifCov_zero_dependent`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_splitCifCov_zero_dependent`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_splitCifLogDetObj_zero_dependent`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_splitCifTraceObj_zero_dependent`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDerivWithin_splitCifLogDetObj_zero_dependent`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDerivWithin_splitCifTraceObj_zero_dependent`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifLogDetEvenConvexity_zero_dependent`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifTraceEvenConvexity_zero_dependent`,
  `Papers.arxiv_2606_27260.SplitCif.hasMatrixOrderConvexityOn_zero_dependent`,
  `Papers.arxiv_2606_27260.SplitCif.splitCif_first_special_case`.
- **Second special case (Covariance Intersection reduction)**:
  `Papers.arxiv_2606_27260.SplitCif.splitCifCiA`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifCiA_def`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifCiB`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifCiB_def`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifCov_zero_independent`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifCi_linear_posDef`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifCi_linear_det_ne_zero`,
  `Papers.arxiv_2606_27260.SplitCif.deriv_splitCifLogDetObj_zero_independent`,
  `Papers.arxiv_2606_27260.SplitCif.deriv_splitCifCov_zero_independent`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_splitCifCov_zero_independent`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDerivWithin_splitCifCov_zero_independent`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_splitCifLogDetObj_zero_independent`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDerivWithin_splitCifLogDetObj_zero_independent`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_splitCifTraceObj_zero_independent`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDerivWithin_splitCifTraceObj_zero_independent`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_two_splitCifLogDetObj_zero_independent`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_three_splitCifLogDetObj_zero_independent`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_four_splitCifLogDetObj_zero_independent`,
  `Papers.arxiv_2606_27260.SplitCif.deriv_splitCifTraceObj_zero_independent`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_one_splitCifTraceObj_zero_independent`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_two_splitCifTraceObj_zero_independent`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_three_splitCifTraceObj_zero_independent`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_four_splitCifTraceObj_zero_independent`,
  `Papers.arxiv_2606_27260.SplitCif.sqrt_inv_mul_splitCifCov_mul_ciA_pow_even_mul_sqrt`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifCov_mul_ciA_pow_even_mul_eq_sqrt_sandwich`,
  `SplitCif.iteratedDeriv_even_splitCifLogDetObj_zero_independent_eq_sqrt_inv`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_even_splitCifLogDetObj_zero_independent`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_even_splitCifTraceObj_zero_independent`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_even_splitCifCov_zero_independent`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifLogDetEvenConvexity_zero_independent`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifTraceEvenConvexity_zero_independent`,
  `Papers.arxiv_2606_27260.SplitCif.hasMatrixOrderConvexityOn_zero_independent`,
  `Papers.arxiv_2606_27260.SplitCif.splitCif_second_special_case`.
- **Concrete two-dimensional witness**:
  `Papers.arxiv_2606_27260.SplitCif.splitCif_special_cases_witness_finTwo`.

## Source correspondence

- `LI_Hao_CAEOCWO.tex`:
  - `\label{eq:defineP_Pd=0_KF}`: `Papers.arxiv_2606_27260.SplitCif.splitCifCov_zero_dependent`,
    `Papers.arxiv_2606_27260.SplitCif.splitCif_first_special_case`.
  - `\label{eq:P_1stSpecial_dif_general}`:
    `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_splitCifCov_zero_dependent`,
    `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_splitCifLogDetObj_zero_dependent`,
    `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_splitCifTraceObj_zero_dependent`,
    `Papers.arxiv_2606_27260.SplitCif.iteratedDerivWithin_splitCifLogDetObj_zero_dependent`,
    `Papers.arxiv_2606_27260.SplitCif.iteratedDerivWithin_splitCifTraceObj_zero_dependent`,
    `Papers.arxiv_2606_27260.SplitCif.splitCifLogDetEvenConvexity_zero_dependent`,
    `Papers.arxiv_2606_27260.SplitCif.splitCifTraceEvenConvexity_zero_dependent`,
    `Papers.arxiv_2606_27260.SplitCif.hasMatrixOrderConvexityOn_zero_dependent`.
  - `\label{eq:defineP_Pi=0}`: `Papers.arxiv_2606_27260.SplitCif.splitCifCiA`,
    `Papers.arxiv_2606_27260.SplitCif.splitCifCiB`,
    `Papers.arxiv_2606_27260.SplitCif.splitCifCov_zero_independent`,
    `Papers.arxiv_2606_27260.SplitCif.splitCifCi_linear_posDef`,
    `Papers.arxiv_2606_27260.SplitCif.splitCifCi_linear_det_ne_zero`.
  - `\label{eq:P_dif_features}`:
    `Papers.arxiv_2606_27260.SplitCif.deriv_splitCifLogDetObj_zero_independent`,
    `Papers.arxiv_2606_27260.SplitCif.deriv_splitCifCov_zero_independent`.
  - `\label{eq:P_2ndSpecial_dif_general}`:
    `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_splitCifLogDetObj_zero_independent`,
    `Papers.arxiv_2606_27260.SplitCif.iteratedDerivWithin_splitCifLogDetObj_zero_independent`,
    `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_two_splitCifLogDetObj_zero_independent`,
    `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_three_splitCifLogDetObj_zero_independent`,
    `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_four_splitCifLogDetObj_zero_independent`,
    `Papers.arxiv_2606_27260.SplitCif.sqrt_inv_mul_splitCifCov_mul_ciA_pow_even_mul_sqrt`,
    `SplitCif.iteratedDeriv_even_splitCifLogDetObj_zero_independent_eq_sqrt_inv`,
    `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_even_splitCifLogDetObj_zero_independent`,
    `Papers.arxiv_2606_27260.SplitCif.splitCifLogDetEvenConvexity_zero_independent`.
  - `\label{eq:P_2ndSpecial_dif_general_tr}`:
    `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_splitCifCov_zero_independent`,
    `Papers.arxiv_2606_27260.SplitCif.iteratedDerivWithin_splitCifCov_zero_independent`,
    `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_splitCifTraceObj_zero_independent`,
    `Papers.arxiv_2606_27260.SplitCif.iteratedDerivWithin_splitCifTraceObj_zero_independent`,
    `Papers.arxiv_2606_27260.SplitCif.deriv_splitCifTraceObj_zero_independent`,
    `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_one_splitCifTraceObj_zero_independent`,
    `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_two_splitCifTraceObj_zero_independent`,
    `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_three_splitCifTraceObj_zero_independent`,
    `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_four_splitCifTraceObj_zero_independent`,
    `Papers.arxiv_2606_27260.SplitCif.splitCifCov_mul_ciA_pow_even_mul_eq_sqrt_sandwich`,
    `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_even_splitCifTraceObj_zero_independent`,
    `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_even_splitCifCov_zero_independent`,
    `Papers.arxiv_2606_27260.SplitCif.splitCifTraceEvenConvexity_zero_independent`,
    `Papers.arxiv_2606_27260.SplitCif.hasMatrixOrderConvexityOn_zero_independent`,
    `Papers.arxiv_2606_27260.SplitCif.splitCif_second_special_case`.
-/

public section

noncomputable section

open scoped Matrix.Norms.Operator ContDiff Topology MatrixOrder

namespace Papers.arxiv_2606_27260.SplitCif

/-! ### First Special Case: Kalman Filter Reduction (`P1d = 0, P2d = 0`) -/

section FirstSpecialCase

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In the Kalman-filter reduction `P1d = 0, P2d = 0`, the fused Split CIF covariance
`splitCifCov 0 P1i 0 P2i w` is constant in `w` and equals `(P1i⁻¹ + P2i⁻¹)⁻¹`. -/
@[simp, grind =]
theorem splitCifCov_zero_dependent (P1i P2i : Matrix ι ι ℝ) (w : ℝ) :
    splitCifCov 0 P1i 0 P2i w = (P1i⁻¹ + P2i⁻¹)⁻¹ := by
  rw [splitCifCov_def, splitCifInv1_zero_left, splitCifInv2_zero_left]

/-- All derivatives of order `m ≥ 1` of the Kalman-filter covariance curve
`splitCifCov 0 P1i 0 P2i` vanish identically on `ℝ`. -/
theorem iteratedDeriv_splitCifCov_zero_dependent (P1i P2i : Matrix ι ι ℝ)
    {m : ℕ} (hm : 1 ≤ m) (w : ℝ) :
    iteratedDeriv m (splitCifCov 0 P1i 0 P2i) w = 0 := by
  have hfun : splitCifCov 0 P1i 0 P2i = fun _ : ℝ ↦ (P1i⁻¹ + P2i⁻¹)⁻¹ :=
    funext (splitCifCov_zero_dependent P1i P2i)
  rw [hfun, iteratedDeriv_const, ite_eq_right (Nat.ne_of_gt hm)]

/-- All derivatives of order `m ≥ 1` of the Kalman-filter log-determinant objective
`splitCifLogDetObj 0 P1i 0 P2i` vanish identically on `ℝ`. -/
theorem iteratedDeriv_splitCifLogDetObj_zero_dependent (P1i P2i : Matrix ι ι ℝ)
    {m : ℕ} (hm : 1 ≤ m) (w : ℝ) :
    iteratedDeriv m (splitCifLogDetObj 0 P1i 0 P2i) w = 0 := by
  have hfun : splitCifLogDetObj 0 P1i 0 P2i = fun _ : ℝ ↦ Real.log (P1i⁻¹ + P2i⁻¹)⁻¹.det :=
    funext fun t ↦ by rw [splitCifLogDetObj_def, splitCifCov_zero_dependent]
  rw [hfun, iteratedDeriv_const, ite_eq_right (Nat.ne_of_gt hm)]

/-- All derivatives of order `m ≥ 1` of the Kalman-filter trace objective
`splitCifTraceObj 0 P1i 0 P2i` vanish identically on `ℝ`. -/
theorem iteratedDeriv_splitCifTraceObj_zero_dependent (P1i P2i : Matrix ι ι ℝ)
    {m : ℕ} (hm : 1 ≤ m) (w : ℝ) :
    iteratedDeriv m (splitCifTraceObj 0 P1i 0 P2i) w = 0 := by
  have hfun : splitCifTraceObj 0 P1i 0 P2i = fun _ : ℝ ↦ (P1i⁻¹ + P2i⁻¹)⁻¹.trace :=
    funext fun t ↦ by rw [splitCifTraceObj_def, splitCifCov_zero_dependent]
  rw [hfun, iteratedDeriv_const, ite_eq_right (Nat.ne_of_gt hm)]

/-- All `Set.Icc 0 1`-restricted iterated derivatives of order `m ≥ 1` of the Kalman-filter
log-determinant objective `splitCifLogDetObj 0 P1i 0 P2i` vanish identically. -/
theorem iteratedDerivWithin_splitCifLogDetObj_zero_dependent (P1i P2i : Matrix ι ι ℝ)
    {m : ℕ} (hm : 1 ≤ m) (w : ℝ) :
    iteratedDerivWithin m (splitCifLogDetObj 0 P1i 0 P2i) (Set.Icc 0 1) w = 0 := by
  have hfun : splitCifLogDetObj 0 P1i 0 P2i = fun _ : ℝ ↦ Real.log (P1i⁻¹ + P2i⁻¹)⁻¹.det :=
    funext fun t ↦ by rw [splitCifLogDetObj_def, splitCifCov_zero_dependent]
  rw [hfun, iteratedDerivWithin_const, ite_eq_right (Nat.ne_of_gt hm)]

/-- All `Set.Icc 0 1`-restricted iterated derivatives of order `m ≥ 1` of the Kalman-filter trace
objective `splitCifTraceObj 0 P1i 0 P2i` vanish identically. -/
theorem iteratedDerivWithin_splitCifTraceObj_zero_dependent (P1i P2i : Matrix ι ι ℝ)
    {m : ℕ} (hm : 1 ≤ m) (w : ℝ) :
    iteratedDerivWithin m (splitCifTraceObj 0 P1i 0 P2i) (Set.Icc 0 1) w = 0 := by
  have hfun : splitCifTraceObj 0 P1i 0 P2i = fun _ : ℝ ↦ (P1i⁻¹ + P2i⁻¹)⁻¹.trace :=
    funext fun t ↦ by rw [splitCifTraceObj_def, splitCifCov_zero_dependent]
  rw [hfun, iteratedDerivWithin_const, ite_eq_right (Nat.ne_of_gt hm)]

/-- Arbitrary even-order convexity holds for `splitCifLogDetObj 0 P1i 0 P2i` on `(0, 1)` for all
square matrices `P1i, P2i`. -/
theorem splitCifLogDetEvenConvexity_zero_dependent (P1i P2i : Matrix ι ι ℝ) :
    SplitCifLogDetEvenConvexity 0 P1i 0 P2i := by
  rw [splitCifLogDetEvenConvexity_iff]
  intro k hk
  rw [hasOrderConvexityOn_iff]
  intro w _
  rw [iteratedDeriv_splitCifLogDetObj_zero_dependent P1i P2i (by omega) w]

/-- Arbitrary even-order convexity holds for `splitCifTraceObj 0 P1i 0 P2i` on `(0, 1)` for all
square matrices `P1i, P2i`. -/
theorem splitCifTraceEvenConvexity_zero_dependent (P1i P2i : Matrix ι ι ℝ) :
    SplitCifTraceEvenConvexity 0 P1i 0 P2i := by
  rw [splitCifTraceEvenConvexity_iff]
  intro k hk
  rw [hasOrderConvexityOn_iff]
  intro w _
  rw [iteratedDeriv_splitCifTraceObj_zero_dependent P1i P2i (by omega) w]

/-- Matrix-order convexity of every order `m ≥ 1` holds on `(0, 1)` for `splitCifCov 0 P1i 0 P2i`
for all square matrices `P1i, P2i`. -/
theorem hasMatrixOrderConvexityOn_zero_dependent (P1i P2i : Matrix ι ι ℝ)
    {m : ℕ} (hm : 1 ≤ m) :
    HasMatrixOrderConvexityOn (Set.Ioo 0 1) m (splitCifCov 0 P1i 0 P2i) := by
  rw [hasMatrixOrderConvexityOn_iff]
  intro w _
  rw [iteratedDeriv_splitCifCov_zero_dependent P1i P2i hm w]
  exact Matrix.PosSemidef.zero

/-- **First Special Case (Kalman Filter Reduction)**: under the standing positivity hypotheses
`(0 + P1i).PosDef` and `(0 + P2i).PosDef`, both `P1i` and `P2i` are positive definite, the fused
covariance `splitCifCov 0 P1i 0 P2i w` is positive definite throughout `[0, 1]`, and arbitrary
even-order convexity holds for both `splitCifLogDetObj 0 P1i 0 P2i` and
`splitCifTraceObj 0 P1i 0 P2i`. -/
theorem splitCif_first_special_case {P1i P2i : Matrix ι ι ℝ}
    (hP1 : ((0 : Matrix ι ι ℝ) + P1i).PosDef) (hP2 : ((0 : Matrix ι ι ℝ) + P2i).PosDef) :
    P1i.PosDef ∧ P2i.PosDef ∧
      (∀ w ∈ Set.Icc (0 : ℝ) 1, (splitCifCov 0 P1i 0 P2i w).PosDef) ∧
      SplitCifLogDetEvenConvexity 0 P1i 0 P2i ∧
      SplitCifTraceEvenConvexity 0 P1i 0 P2i := by
  have hP1i : P1i.PosDef := by simpa only [zero_add] using hP1
  have hP2i : P2i.PosDef := by simpa only [zero_add] using hP2
  refine ⟨hP1i, hP2i, ?_, splitCifLogDetEvenConvexity_zero_dependent P1i P2i,
    splitCifTraceEvenConvexity_zero_dependent P1i P2i⟩
  intro w hw
  exact splitCifCov_posDef Matrix.PosSemidef.zero hP1i.posSemidef hP1
    Matrix.PosSemidef.zero hP2i.posSemidef hP2 hw

end FirstSpecialCase

/-! ### Second Special Case: Covariance Intersection Reduction (`P1i = 0, P2i = 0`) -/

section SecondSpecialCase

private def traceCLM (ι : Type*) [Fintype ι] : Matrix ι ι ℝ →L[ℝ] ℝ :=
  ⟨Matrix.traceLinearMap ι ℝ ℝ, continuous_id.matrix_trace⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Affine slope matrix $\mathbf{A} = \mathbf{P}_{1d}^{-1} - \mathbf{P}_{2d}^{-1}$ in the
Covariance Intersection reduction $\mathbf{P}(w) = (w \mathbf{A} + \mathbf{B})^{-1}$. -/
def splitCifCiA (P1d P2d : Matrix ι ι ℝ) : Matrix ι ι ℝ := P1d⁻¹ - P2d⁻¹

/-- Definitional expansion of `SplitCif.splitCifCiA`. -/
theorem splitCifCiA_def (P1d P2d : Matrix ι ι ℝ) :
    splitCifCiA P1d P2d = P1d⁻¹ - P2d⁻¹ := by rfl

/-- Affine intercept matrix $\mathbf{B} = \mathbf{P}_{2d}^{-1}$ in the Covariance Intersection
reduction $\mathbf{P}(w) = (w \mathbf{A} + \mathbf{B})^{-1}$. -/
def splitCifCiB (P2d : Matrix ι ι ℝ) : Matrix ι ι ℝ := P2d⁻¹

/-- Definitional expansion of `SplitCif.splitCifCiB`. -/
theorem splitCifCiB_def (P2d : Matrix ι ι ℝ) :
    splitCifCiB P2d = P2d⁻¹ := by rfl

/-- When `P1i = 0, P2i = 0` and `P1d, P2d` are positive definite, `splitCifCov P1d 0 P2d 0 w`
equals `(w • splitCifCiA P1d P2d + splitCifCiB P2d)⁻¹` for every `w : ℝ`. -/
theorem splitCifCov_zero_independent {P1d P2d : Matrix ι ι ℝ}
    (hP1d : P1d.PosDef) (hP2d : P2d.PosDef) (w : ℝ) :
    splitCifCov P1d 0 P2d 0 w = (w • splitCifCiA P1d P2d + splitCifCiB P2d)⁻¹ := by
  rw [splitCifCov_def, splitCifInv1_zero_right_posDef hP1d w,
    splitCifInv2_zero_right_posDef hP2d w, splitCifCiA_def, splitCifCiB_def]
  congr 1
  module

/-- For positive-definite `P1d, P2d` and `w ∈ Set.Icc 0 1`, the affine information matrix
`w • splitCifCiA P1d P2d + splitCifCiB P2d` is positive definite. -/
theorem splitCifCi_linear_posDef {P1d P2d : Matrix ι ι ℝ}
    (hP1d : P1d.PosDef) (hP2d : P2d.PosDef) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    (w • splitCifCiA P1d P2d + splitCifCiB P2d).PosDef := by
  have heq : w • splitCifCiA P1d P2d + splitCifCiB P2d = (1 - w) • P2d⁻¹ + w • P1d⁻¹ := by
    rw [splitCifCiA_def, splitCifCiB_def]
    module
  rw [heq]
  rcases eq_or_lt_of_le hw.1 with rfl | h0
  · simpa only [sub_zero, one_smul, zero_smul, add_zero] using hP2d.inv
  · rcases eq_or_lt_of_le hw.2 with rfl | h1
    · simpa only [sub_self, zero_smul, one_smul, zero_add] using hP1d.inv
    · exact (hP2d.inv.smul (sub_pos.mpr h1)).add (hP1d.inv.smul h0)

/-- For positive-definite `P1d, P2d` and `w ∈ Set.Icc 0 1`, the affine information matrix
`w • splitCifCiA P1d P2d + splitCifCiB P2d` has nonzero determinant. -/
theorem splitCifCi_linear_det_ne_zero {P1d P2d : Matrix ι ι ℝ}
    (hP1d : P1d.PosDef) (hP2d : P2d.PosDef) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    (w • splitCifCiA P1d P2d + splitCifCiB P2d).det ≠ 0 :=
  (splitCifCi_linear_posDef hP1d hP2d hw).det_pos.ne'

private lemma splitCifCiA_isHermitian {P1d P2d : Matrix ι ι ℝ}
    (hP1d : P1d.PosDef) (hP2d : P2d.PosDef) :
    (splitCifCiA P1d P2d).IsHermitian := by
  rw [splitCifCiA_def]
  exact hP1d.inv.isHermitian.sub hP2d.inv.isHermitian

private lemma splitCifCov_zero_independent_posDef {P1d P2d : Matrix ι ι ℝ}
    (hP1d : P1d.PosDef) (hP2d : P2d.PosDef) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    (splitCifCov P1d 0 P2d 0 w).PosDef := by
  rw [splitCifCov_zero_independent hP1d hP2d w]
  exact (splitCifCi_linear_posDef hP1d hP2d hw).inv

private lemma isOpen_affine_det_ne_zero (A B : Matrix ι ι ℝ) :
    IsOpen {t : ℝ | (t • A + B).det ≠ 0} :=
  isOpen_ne.preimage ((continuous_id.smul continuous_const).add continuous_const).matrix_det

private lemma contDiffAt_inv_affine {n : ℕ∞ω} {A B : Matrix ι ι ℝ} {w : ℝ}
    (hw : (w • A + B).det ≠ 0) :
    ContDiffAt ℝ n (fun t : ℝ ↦ (t • A + B)⁻¹) w :=
  contDiffAt_matrix_inv ((contDiff_id.smul contDiff_const).add contDiff_const).contDiffAt hw

private lemma hasDerivAt_inv_affine {A B : Matrix ι ι ℝ} {w : ℝ} (hw : (w • A + B).det ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (t • A + B)⁻¹) (-((w • A + B)⁻¹ * A * (w • A + B)⁻¹)) w := by
  have hlin : HasDerivAt (fun t : ℝ ↦ t • A + B) A w := by
    have h : HasDerivAt (fun t : ℝ ↦ t • A + B) ((1 : ℝ) • A) w :=
      ((hasDerivAt_id w).smul_const A).add_const B
    rwa [one_smul] at h
  simpa only [Matrix.neg_mul] using hasDerivAt_matrix_inv hlin hw

private lemma hasDerivAt_inv_affine_mul_pow (m : ℕ) {A B : Matrix ι ι ℝ} {w : ℝ}
    (hw : (w • A + B).det ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ ((t • A + B)⁻¹ * A) ^ m)
      (-((m : ℝ) • (((w • A + B)⁻¹ * A) ^ (m + 1)))) w := by
  induction m with
  | zero =>
      have h : HasDerivAt (fun _ : ℝ ↦ (1 : Matrix ι ι ℝ)) 0 w := hasDerivAt_const w 1
      simpa only [pow_zero, Nat.cast_zero, zero_smul, neg_zero] using h
  | succ m ih =>
      have h1_raw : HasDerivAt (fun t : ℝ ↦ (t • A + B)⁻¹ * A)
          (-((w • A + B)⁻¹ * A * (w • A + B)⁻¹) * A) w :=
        (hasDerivAt_inv_affine hw).mul_const A
      have h1 : HasDerivAt (fun t : ℝ ↦ (t • A + B)⁻¹ * A)
          (-(((w • A + B)⁻¹ * A) ^ 2)) w := by
        simpa only [Matrix.neg_mul, Matrix.mul_assoc, sq] using h1_raw
      have hmul := ih.mul h1
      refine hmul.congr_deriv ?_
      set X : Matrix ι ι ℝ := (w • A + B)⁻¹ * A
      calc (-((m : ℝ) • X ^ (m + 1))) * X + X ^ m * (-(X ^ 2))
          = -((m : ℝ) • (X ^ (m + 1) * X)) - (X ^ m * X ^ 2) := by
              rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, ← sub_eq_add_neg]
        _ = -((m : ℝ) • X ^ (m + 2)) - X ^ (m + 2) := by
              rw [← pow_succ, ← pow_add]
        _ = -(((m + 1 : ℕ) : ℝ) • X ^ (m + 2)) := by
              rw [Nat.cast_succ, add_smul, one_smul, neg_add, ← sub_eq_add_neg]

private lemma hasDerivAt_inv_affine_mul_pow_mul (m : ℕ) {A B : Matrix ι ι ℝ} {w : ℝ}
    (hw : (w • A + B).det ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ ((t • A + B)⁻¹ * A) ^ m * (t • A + B)⁻¹)
      (-(((m + 1 : ℕ) : ℝ) • (((w • A + B)⁻¹ * A) ^ (m + 1) * (w • A + B)⁻¹))) w := by
  have hmul := (hasDerivAt_inv_affine_mul_pow m hw).mul (hasDerivAt_inv_affine hw)
  refine hmul.congr_deriv ?_
  set P : Matrix ι ι ℝ := (w • A + B)⁻¹
  set X : Matrix ι ι ℝ := P * A
  calc (-((m : ℝ) • X ^ (m + 1))) * P + X ^ m * (-(P * A * P))
      = -((m : ℝ) • (X ^ (m + 1) * P)) - (X ^ m * X * P) := by
          simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_assoc, X,
            ← sub_eq_add_neg]
    _ = -((m : ℝ) • (X ^ (m + 1) * P)) - (X ^ (m + 1) * P) := by rw [← pow_succ]
    _ = -(((m + 1 : ℕ) : ℝ) • (X ^ (m + 1) * P)) := by
          rw [Nat.cast_succ, add_smul, one_smul, neg_add, ← sub_eq_add_neg]

private lemma iteratedDeriv_inv_affine (A B : Matrix ι ι ℝ) (m : ℕ) {w : ℝ}
    (hw : (w • A + B).det ≠ 0) :
    iteratedDeriv m (fun t : ℝ ↦ (t • A + B)⁻¹) w =
      ((-1 : ℝ) ^ m * (m.factorial : ℝ)) • (((w • A + B)⁻¹ * A) ^ m * (w • A + B)⁻¹) := by
  induction m generalizing w with
  | zero => simp
  | succ m ih =>
      have hev : iteratedDeriv m (fun t : ℝ ↦ (t • A + B)⁻¹) =ᶠ[𝓝 w]
          fun t : ℝ ↦ ((-1 : ℝ) ^ m * (m.factorial : ℝ)) •
            (((t • A + B)⁻¹ * A) ^ m * (t • A + B)⁻¹) := by
        filter_upwards [(isOpen_affine_det_ne_zero A B).mem_nhds hw] with t ht
        exact ih ht
      rw [iteratedDeriv_succ, hev.deriv_eq]
      refine Eq.trans (((hasDerivAt_inv_affine_mul_pow_mul m hw).const_smul
        ((-1 : ℝ) ^ m * (m.factorial : ℝ))).deriv) ?_
      rw [smul_neg, smul_smul, ← neg_smul]
      congr 1
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      ring

private lemma hasDerivAt_log_det_inv_affine {A B : Matrix ι ι ℝ} {w : ℝ}
    (hw : (w • A + B).det ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.log (t • A + B)⁻¹.det) (-((w • A + B)⁻¹ * A).trace) w := by
  have hunit : IsUnit (w • A + B)⁻¹ :=
    Matrix.isUnit_nonsing_inv_iff.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hw))
  have hPdet : (w • A + B)⁻¹.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).mp hunit |>.ne_zero
  have hd := hasDerivAt_log_det_matrix (hasDerivAt_inv_affine hw) hPdet
  refine hd.congr_deriv ?_
  have hinv_l : (w • A + B)⁻¹⁻¹ * (w • A + B)⁻¹ = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  calc ((w • A + B)⁻¹⁻¹ * (-((w • A + B)⁻¹ * A * (w • A + B)⁻¹))).trace
      = (-(((w • A + B)⁻¹⁻¹ * (w • A + B)⁻¹) * (A * (w • A + B)⁻¹))).trace := by
          simp only [Matrix.mul_neg, Matrix.mul_assoc]
    _ = (-(A * (w • A + B)⁻¹)).trace := by rw [hinv_l, Matrix.one_mul]
    _ = -((w • A + B)⁻¹ * A).trace := by rw [Matrix.trace_neg, Matrix.trace_mul_comm]

private lemma iteratedDeriv_log_det_inv_affine (A B : Matrix ι ι ℝ) (n : ℕ) {w : ℝ}
    (hw : (w • A + B).det ≠ 0) :
    iteratedDeriv (n + 1) (fun t : ℝ ↦ Real.log (t • A + B)⁻¹.det) w =
      (-1 : ℝ) ^ (n + 1) * (n.factorial : ℝ) * (((w • A + B)⁻¹ * A) ^ (n + 1)).trace := by
  induction n generalizing w with
  | zero =>
      simp only [zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, mul_one, neg_one_mul]
      rw [iteratedDeriv_one]
      exact (hasDerivAt_log_det_inv_affine hw).deriv
  | succ n ih =>
      have hev : iteratedDeriv (n + 1) (fun t : ℝ ↦ Real.log (t • A + B)⁻¹.det) =ᶠ[𝓝 w]
          fun t : ℝ ↦ (-1 : ℝ) ^ (n + 1) * (n.factorial : ℝ) *
            (((t • A + B)⁻¹ * A) ^ (n + 1)).trace := by
        filter_upwards [(isOpen_affine_det_ne_zero A B).mem_nhds hw] with t ht
        exact ih ht
      rw [iteratedDeriv_succ, hev.deriv_eq]
      have htr : HasDerivAt (fun t : ℝ ↦ (((t • A + B)⁻¹ * A) ^ (n + 1)).trace)
          ((-(((n + 1 : ℕ) : ℝ) • (((w • A + B)⁻¹ * A) ^ (n + 2)))).trace) w :=
        (traceCLM ι).hasFDerivAt.comp_hasDerivAt w (hasDerivAt_inv_affine_mul_pow (n + 1) hw)
      have hd := (htr.const_smul ((-1 : ℝ) ^ (n + 1) * (n.factorial : ℝ))).deriv
      change deriv (fun t : ℝ ↦ ((-1 : ℝ) ^ (n + 1) * (n.factorial : ℝ)) •
          (((t • A + B)⁻¹ * A) ^ (n + 1)).trace) w = _ at hd
      simp only [smul_eq_mul] at hd
      rw [hd, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      ring

private lemma contDiffAt_splitCifCov_zero_independent {P1d P2d : Matrix ι ι ℝ}
    (hP1d : P1d.PosDef) (hP2d : P2d.PosDef) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    ContDiffAt ℝ ⊤ (splitCifCov P1d 0 P2d 0) w := by
  have hfun : splitCifCov P1d 0 P2d 0 =
      fun t : ℝ ↦ (t • splitCifCiA P1d P2d + splitCifCiB P2d)⁻¹ :=
    funext (splitCifCov_zero_independent hP1d hP2d)
  rw [hfun]
  exact contDiffAt_inv_affine (splitCifCi_linear_det_ne_zero hP1d hP2d hw)

private lemma contDiffAt_splitCifLogDetObj_zero_independent {P1d P2d : Matrix ι ι ℝ}
    (hP1d : P1d.PosDef) (hP2d : P2d.PosDef) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    ContDiffAt ℝ ⊤ (splitCifLogDetObj P1d 0 P2d 0) w := by
  have hfun : splitCifLogDetObj P1d 0 P2d 0 =
      fun t : ℝ ↦ Real.log (splitCifCov P1d 0 P2d 0 t).det :=
    funext fun t ↦ splitCifLogDetObj_def P1d 0 P2d 0 t
  rw [hfun]
  exact contDiffAt_log_det_matrix (contDiffAt_splitCifCov_zero_independent hP1d hP2d hw)
    (splitCifCov_zero_independent_posDef hP1d hP2d hw).det_pos.ne'

private lemma contDiffAt_splitCifTraceObj_zero_independent {P1d P2d : Matrix ι ι ℝ}
    (hP1d : P1d.PosDef) (hP2d : P2d.PosDef) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    ContDiffAt ℝ ⊤ (splitCifTraceObj P1d 0 P2d 0) w := by
  have hfun : splitCifTraceObj P1d 0 P2d 0 = (traceCLM ι) ∘ (splitCifCov P1d 0 P2d 0) :=
    funext fun t ↦ splitCifTraceObj_def P1d 0 P2d 0 t
  rw [hfun]
  exact (traceCLM ι).contDiff.contDiffAt.comp w
    (contDiffAt_splitCifCov_zero_independent hP1d hP2d hw)

/-- First derivative of the log-determinant objective in the Covariance Intersection reduction:
`deriv (splitCifLogDetObj P1d 0 P2d 0) w = -(splitCifCov P1d 0 P2d 0 w * splitCifCiA P1d P2d).trace`
for every `w ∈ Set.Icc 0 1`. -/
theorem deriv_splitCifLogDetObj_zero_independent {P1d P2d : Matrix ι ι ℝ}
    (hP1d : P1d.PosDef) (hP2d : P2d.PosDef) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    deriv (splitCifLogDetObj P1d 0 P2d 0) w =
      -(splitCifCov P1d 0 P2d 0 w * splitCifCiA P1d P2d).trace := by
  have hfun : splitCifLogDetObj P1d 0 P2d 0 =
      fun t : ℝ ↦ Real.log (t • splitCifCiA P1d P2d + splitCifCiB P2d)⁻¹.det :=
    funext fun t ↦ by rw [splitCifLogDetObj_def, splitCifCov_zero_independent hP1d hP2d t]
  rw [hfun, (hasDerivAt_log_det_inv_affine (splitCifCi_linear_det_ne_zero hP1d hP2d hw)).deriv,
    splitCifCov_zero_independent hP1d hP2d w]

/-- First derivative of the Covariance Intersection covariance curve:
`deriv (splitCifCov P1d 0 P2d 0) w = -(P w * A * P w)` for every `w ∈ Set.Icc 0 1`. -/
theorem deriv_splitCifCov_zero_independent {P1d P2d : Matrix ι ι ℝ}
    (hP1d : P1d.PosDef) (hP2d : P2d.PosDef) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    deriv (splitCifCov P1d 0 P2d 0) w =
      -(splitCifCov P1d 0 P2d 0 w * splitCifCiA P1d P2d * splitCifCov P1d 0 P2d 0 w) := by
  have hfun : splitCifCov P1d 0 P2d 0 =
      fun t : ℝ ↦ (t • splitCifCiA P1d P2d + splitCifCiB P2d)⁻¹ :=
    funext (splitCifCov_zero_independent hP1d hP2d)
  have hd : deriv (fun t : ℝ ↦ (t • splitCifCiA P1d P2d + splitCifCiB P2d)⁻¹) w =
      -((w • splitCifCiA P1d P2d + splitCifCiB P2d)⁻¹ * splitCifCiA P1d P2d *
        (w • splitCifCiA P1d P2d + splitCifCiB P2d)⁻¹) :=
    (hasDerivAt_inv_affine (splitCifCi_linear_det_ne_zero hP1d hP2d hw)).deriv
  rw [hfun, hd]

/-- General `m`-th iterated derivative of `splitCifCov P1d 0 P2d 0` for `w ∈ Set.Icc 0 1`. -/
theorem iteratedDeriv_splitCifCov_zero_independent {P1d P2d : Matrix ι ι ℝ}
    (hP1d : P1d.PosDef) (hP2d : P2d.PosDef) (m : ℕ) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDeriv m (splitCifCov P1d 0 P2d 0) w =
      ((-1 : ℝ) ^ m * (m.factorial : ℝ)) •
        ((splitCifCov P1d 0 P2d 0 w * splitCifCiA P1d P2d) ^ m * splitCifCov P1d 0 P2d 0 w) := by
  have hfun : splitCifCov P1d 0 P2d 0 =
      fun t : ℝ ↦ (t • splitCifCiA P1d P2d + splitCifCiB P2d)⁻¹ :=
    funext (splitCifCov_zero_independent hP1d hP2d)
  conv_lhs => rw [hfun]
  rw [iteratedDeriv_inv_affine _ _ m (splitCifCi_linear_det_ne_zero hP1d hP2d hw),
    ← splitCifCov_zero_independent hP1d hP2d w]

/-- General `m`-th iterated derivative within `Set.Icc 0 1` of `splitCifCov P1d 0 P2d 0` for
`w ∈ Set.Icc 0 1`. -/
theorem iteratedDerivWithin_splitCifCov_zero_independent {P1d P2d : Matrix ι ι ℝ}
    (hP1d : P1d.PosDef) (hP2d : P2d.PosDef) (m : ℕ) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDerivWithin m (splitCifCov P1d 0 P2d 0) (Set.Icc 0 1) w =
      ((-1 : ℝ) ^ m * (m.factorial : ℝ)) •
        ((splitCifCov P1d 0 P2d 0 w * splitCifCiA P1d P2d) ^ m * splitCifCov P1d 0 P2d 0 w) := by
  rw [iteratedDerivWithin_Icc_eq_iteratedDeriv_of_ext zero_lt_one hw (fun _ _ ↦ rfl)
    ((contDiffAt_splitCifCov_zero_independent hP1d hP2d hw).of_le le_top)]
  exact iteratedDeriv_splitCifCov_zero_independent hP1d hP2d m hw

/-- General `m`-th iterated derivative (`m ≥ 1`) of `splitCifLogDetObj P1d 0 P2d 0` for
`w ∈ Set.Icc 0 1`. -/
theorem iteratedDeriv_splitCifLogDetObj_zero_independent {P1d P2d : Matrix ι ι ℝ}
    (hP1d : P1d.PosDef) (hP2d : P2d.PosDef) {m : ℕ} (hm : 1 ≤ m)
    {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDeriv m (splitCifLogDetObj P1d 0 P2d 0) w =
      (-1 : ℝ) ^ m * ((m - 1).factorial : ℝ) *
        ((splitCifCov P1d 0 P2d 0 w * splitCifCiA P1d P2d) ^ m).trace := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  have hfun : splitCifLogDetObj P1d 0 P2d 0 =
      fun t : ℝ ↦ Real.log (t • splitCifCiA P1d P2d + splitCifCiB P2d)⁻¹.det :=
    funext fun t ↦ by rw [splitCifLogDetObj_def, splitCifCov_zero_independent hP1d hP2d t]
  rw [hfun, iteratedDeriv_log_det_inv_affine _ _ n (splitCifCi_linear_det_ne_zero hP1d hP2d hw),
    splitCifCov_zero_independent hP1d hP2d w]
  rfl

/-- General `m`-th iterated derivative (`m ≥ 1`) within `Set.Icc 0 1` of
`splitCifLogDetObj P1d 0 P2d 0` for `w ∈ Set.Icc 0 1`. -/
theorem iteratedDerivWithin_splitCifLogDetObj_zero_independent {P1d P2d : Matrix ι ι ℝ}
    (hP1d : P1d.PosDef) (hP2d : P2d.PosDef) {m : ℕ} (hm : 1 ≤ m)
    {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDerivWithin m (splitCifLogDetObj P1d 0 P2d 0) (Set.Icc 0 1) w =
      (-1 : ℝ) ^ m * ((m - 1).factorial : ℝ) *
        ((splitCifCov P1d 0 P2d 0 w * splitCifCiA P1d P2d) ^ m).trace := by
  rw [iteratedDerivWithin_Icc_eq_iteratedDeriv_of_ext zero_lt_one hw (fun _ _ ↦ rfl)
    ((contDiffAt_splitCifLogDetObj_zero_independent hP1d hP2d hw).of_le le_top)]
  exact iteratedDeriv_splitCifLogDetObj_zero_independent hP1d hP2d hm hw

/-- General `m`-th iterated derivative of `splitCifTraceObj P1d 0 P2d 0` for `w ∈ Set.Icc 0 1`. -/
theorem iteratedDeriv_splitCifTraceObj_zero_independent {P1d P2d : Matrix ι ι ℝ}
    (hP1d : P1d.PosDef) (hP2d : P2d.PosDef) (m : ℕ) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDeriv m (splitCifTraceObj P1d 0 P2d 0) w =
      (-1 : ℝ) ^ m * (m.factorial : ℝ) *
        ((splitCifCov P1d 0 P2d 0 w * splitCifCiA P1d P2d) ^ m *
          splitCifCov P1d 0 P2d 0 w).trace := by
  have hfun : splitCifTraceObj P1d 0 P2d 0 = fun t : ℝ ↦ (splitCifCov P1d 0 P2d 0 t).trace :=
    funext fun t ↦ splitCifTraceObj_def P1d 0 P2d 0 t
  rw [hfun, iteratedDeriv_matrix_trace
      ((contDiffAt_splitCifCov_zero_independent hP1d hP2d hw).of_le le_top),
    iteratedDeriv_splitCifCov_zero_independent hP1d hP2d m hw, Matrix.trace_smul, smul_eq_mul]

/-- General `m`-th iterated derivative within `Set.Icc 0 1` of `splitCifTraceObj P1d 0 P2d 0` for
`w ∈ Set.Icc 0 1`. -/
theorem iteratedDerivWithin_splitCifTraceObj_zero_independent {P1d P2d : Matrix ι ι ℝ}
    (hP1d : P1d.PosDef) (hP2d : P2d.PosDef) (m : ℕ) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDerivWithin m (splitCifTraceObj P1d 0 P2d 0) (Set.Icc 0 1) w =
      (-1 : ℝ) ^ m * (m.factorial : ℝ) *
        ((splitCifCov P1d 0 P2d 0 w * splitCifCiA P1d P2d) ^ m *
          splitCifCov P1d 0 P2d 0 w).trace := by
  rw [iteratedDerivWithin_Icc_eq_iteratedDeriv_of_ext zero_lt_one hw (fun _ _ ↦ rfl)
    ((contDiffAt_splitCifTraceObj_zero_independent hP1d hP2d hw).of_le le_top)]
  exact iteratedDeriv_splitCifTraceObj_zero_independent hP1d hP2d m hw

/-- Second derivative of `splitCifLogDetObj P1d 0 P2d 0` for `w ∈ Set.Icc 0 1`:
`((P w * A) ^ 2).trace`. -/
theorem iteratedDeriv_two_splitCifLogDetObj_zero_independent {P1d P2d : Matrix ι ι ℝ}
    (hP1d : P1d.PosDef) (hP2d : P2d.PosDef) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDeriv 2 (splitCifLogDetObj P1d 0 P2d 0) w =
      ((splitCifCov P1d 0 P2d 0 w * splitCifCiA P1d P2d) ^ 2).trace := by
  rw [iteratedDeriv_splitCifLogDetObj_zero_independent hP1d hP2d (by norm_num) hw]
  norm_num

/-- Third derivative of `splitCifLogDetObj P1d 0 P2d 0` for `w ∈ Set.Icc 0 1`:
`-2 * ((P w * A) ^ 3).trace`. -/
theorem iteratedDeriv_three_splitCifLogDetObj_zero_independent {P1d P2d : Matrix ι ι ℝ}
    (hP1d : P1d.PosDef) (hP2d : P2d.PosDef) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDeriv 3 (splitCifLogDetObj P1d 0 P2d 0) w =
      -2 * ((splitCifCov P1d 0 P2d 0 w * splitCifCiA P1d P2d) ^ 3).trace := by
  rw [iteratedDeriv_splitCifLogDetObj_zero_independent hP1d hP2d (by norm_num) hw]
  norm_num

/-- Fourth derivative of `splitCifLogDetObj P1d 0 P2d 0` for `w ∈ Set.Icc 0 1`:
`6 * ((P w * A) ^ 4).trace`. -/
theorem iteratedDeriv_four_splitCifLogDetObj_zero_independent {P1d P2d : Matrix ι ι ℝ}
    (hP1d : P1d.PosDef) (hP2d : P2d.PosDef) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDeriv 4 (splitCifLogDetObj P1d 0 P2d 0) w =
      6 * ((splitCifCov P1d 0 P2d 0 w * splitCifCiA P1d P2d) ^ 4).trace := by
  rw [iteratedDeriv_splitCifLogDetObj_zero_independent hP1d hP2d (by norm_num) hw]
  norm_num

/-- First derivative of `splitCifTraceObj P1d 0 P2d 0` for `w ∈ Set.Icc 0 1`:
`-(P w * A * P w).trace`. -/
theorem deriv_splitCifTraceObj_zero_independent {P1d P2d : Matrix ι ι ℝ}
    (hP1d : P1d.PosDef) (hP2d : P2d.PosDef) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    deriv (splitCifTraceObj P1d 0 P2d 0) w =
      -(splitCifCov P1d 0 P2d 0 w * splitCifCiA P1d P2d * splitCifCov P1d 0 P2d 0 w).trace := by
  rw [← iteratedDeriv_one, iteratedDeriv_splitCifTraceObj_zero_independent hP1d hP2d 1 hw]
  norm_num

/-- First iterated derivative of `splitCifTraceObj P1d 0 P2d 0` for `w ∈ Set.Icc 0 1`:
`-(P w * A * P w).trace`. -/
theorem iteratedDeriv_one_splitCifTraceObj_zero_independent {P1d P2d : Matrix ι ι ℝ}
    (hP1d : P1d.PosDef) (hP2d : P2d.PosDef) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDeriv 1 (splitCifTraceObj P1d 0 P2d 0) w =
      -(splitCifCov P1d 0 P2d 0 w * splitCifCiA P1d P2d * splitCifCov P1d 0 P2d 0 w).trace := by
  rw [iteratedDeriv_one]
  exact deriv_splitCifTraceObj_zero_independent hP1d hP2d hw

/-- Second iterated derivative of `splitCifTraceObj P1d 0 P2d 0` for `w ∈ Set.Icc 0 1`:
`2 * ((P w * A) ^ 2 * P w).trace`. -/
theorem iteratedDeriv_two_splitCifTraceObj_zero_independent {P1d P2d : Matrix ι ι ℝ}
    (hP1d : P1d.PosDef) (hP2d : P2d.PosDef) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDeriv 2 (splitCifTraceObj P1d 0 P2d 0) w =
      2 * ((splitCifCov P1d 0 P2d 0 w * splitCifCiA P1d P2d) ^ 2 *
        splitCifCov P1d 0 P2d 0 w).trace := by
  rw [iteratedDeriv_splitCifTraceObj_zero_independent hP1d hP2d 2 hw]
  norm_num

/-- Third iterated derivative of `splitCifTraceObj P1d 0 P2d 0` for `w ∈ Set.Icc 0 1`:
`-6 * ((P w * A) ^ 3 * P w).trace`. -/
theorem iteratedDeriv_three_splitCifTraceObj_zero_independent {P1d P2d : Matrix ι ι ℝ}
    (hP1d : P1d.PosDef) (hP2d : P2d.PosDef) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDeriv 3 (splitCifTraceObj P1d 0 P2d 0) w =
      -6 * ((splitCifCov P1d 0 P2d 0 w * splitCifCiA P1d P2d) ^ 3 *
        splitCifCov P1d 0 P2d 0 w).trace := by
  rw [iteratedDeriv_splitCifTraceObj_zero_independent hP1d hP2d 3 hw]
  norm_num

/-- Fourth iterated derivative of `splitCifTraceObj P1d 0 P2d 0` for `w ∈ Set.Icc 0 1`:
`24 * ((P w * A) ^ 4 * P w).trace`. -/
theorem iteratedDeriv_four_splitCifTraceObj_zero_independent {P1d P2d : Matrix ι ι ℝ}
    (hP1d : P1d.PosDef) (hP2d : P2d.PosDef) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDeriv 4 (splitCifTraceObj P1d 0 P2d 0) w =
      24 * ((splitCifCov P1d 0 P2d 0 w * splitCifCiA P1d P2d) ^ 4 *
        splitCifCov P1d 0 P2d 0 w).trace := by
  rw [iteratedDeriv_splitCifTraceObj_zero_independent hP1d hP2d 4 hw]
  norm_num

/-- Square-root conjugation identity in the Covariance Intersection reduction for even powers
`2 * k` at `w ∈ Set.Icc 0 1`:
`CFC.sqrt (P w)⁻¹ * (P w * A) ^ (2 * k) * CFC.sqrt (P w) =
  (CFC.sqrt (P w) * A * CFC.sqrt (P w)) ^ (2 * k)`. -/
theorem sqrt_inv_mul_splitCifCov_mul_ciA_pow_even_mul_sqrt {P1d P2d : Matrix ι ι ℝ}
    (hP1d : P1d.PosDef) (hP2d : P2d.PosDef) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    CFC.sqrt (splitCifCov P1d 0 P2d 0 w)⁻¹ *
        (splitCifCov P1d 0 P2d 0 w * splitCifCiA P1d P2d) ^ (2 * k) *
        CFC.sqrt (splitCifCov P1d 0 P2d 0 w) =
      (CFC.sqrt (splitCifCov P1d 0 P2d 0 w) * splitCifCiA P1d P2d *
        CFC.sqrt (splitCifCov P1d 0 P2d 0 w)) ^ (2 * k) :=
  sqrt_inv_mul_pow_mul_sqrt (splitCifCov_zero_independent_posDef hP1d hP2d hw)
    (splitCifCiA P1d P2d) (2 * k)

/-- Square-root sandwich factorization in the Covariance Intersection reduction for even powers
`2 * k` at `w ∈ Set.Icc 0 1`:
`(P w * A) ^ (2 * k) * P w =
  CFC.sqrt (P w) * (CFC.sqrt (P w) * A * CFC.sqrt (P w)) ^ (2 * k) * CFC.sqrt (P w)`. -/
theorem splitCifCov_mul_ciA_pow_even_mul_eq_sqrt_sandwich {P1d P2d : Matrix ι ι ℝ}
    (hP1d : P1d.PosDef) (hP2d : P2d.PosDef) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    (splitCifCov P1d 0 P2d 0 w * splitCifCiA P1d P2d) ^ (2 * k) *
        splitCifCov P1d 0 P2d 0 w =
      CFC.sqrt (splitCifCov P1d 0 P2d 0 w) *
        (CFC.sqrt (splitCifCov P1d 0 P2d 0 w) * splitCifCiA P1d P2d *
          CFC.sqrt (splitCifCov P1d 0 P2d 0 w)) ^ (2 * k) *
        CFC.sqrt (splitCifCov P1d 0 P2d 0 w) :=
  mul_pow_mul_eq_sqrt_sandwich (splitCifCov_zero_independent_posDef hP1d hP2d hw).posSemidef
    (splitCifCiA P1d P2d) (2 * k)

/-- Even-order (`2 * k`, `k ≥ 1`) derivative of `splitCifLogDetObj P1d 0 P2d 0` expressed via the
conjugated trace `(CFC.sqrt (P w)⁻¹ * (P w * A) ^ (2 * k) * CFC.sqrt (P w)).trace`. -/
theorem iteratedDeriv_even_splitCifLogDetObj_zero_independent_eq_sqrt_inv
    {P1d P2d : Matrix ι ι ℝ} (hP1d : P1d.PosDef) (hP2d : P2d.PosDef)
    {k : ℕ} (hk : 1 ≤ k) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDeriv (2 * k) (splitCifLogDetObj P1d 0 P2d 0) w =
      ((2 * k - 1).factorial : ℝ) *
        (CFC.sqrt (splitCifCov P1d 0 P2d 0 w)⁻¹ *
          (splitCifCov P1d 0 P2d 0 w * splitCifCiA P1d P2d) ^ (2 * k) *
          CFC.sqrt (splitCifCov P1d 0 P2d 0 w)).trace := by
  have hm : 1 ≤ 2 * k := by omega
  rw [iteratedDeriv_splitCifLogDetObj_zero_independent hP1d hP2d hm hw, pow_mul, neg_one_sq,
    one_pow, one_mul, sqrt_inv_mul_splitCifCov_mul_ciA_pow_even_mul_sqrt hP1d hP2d hw k,
    trace_mul_pow_eq_sqrt_sandwich (splitCifCov_zero_independent_posDef hP1d hP2d hw).posSemidef]

/-- Even-order (`2 * k`, `k ≥ 1`) derivative of `splitCifLogDetObj P1d 0 P2d 0` expressed via the
square-root sandwich trace `((CFC.sqrt (P w) * A * CFC.sqrt (P w)) ^ (2 * k)).trace`. -/
theorem iteratedDeriv_even_splitCifLogDetObj_zero_independent
    {P1d P2d : Matrix ι ι ℝ} (hP1d : P1d.PosDef) (hP2d : P2d.PosDef)
    {k : ℕ} (hk : 1 ≤ k) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDeriv (2 * k) (splitCifLogDetObj P1d 0 P2d 0) w =
      ((2 * k - 1).factorial : ℝ) *
        ((CFC.sqrt (splitCifCov P1d 0 P2d 0 w) * splitCifCiA P1d P2d *
          CFC.sqrt (splitCifCov P1d 0 P2d 0 w)) ^ (2 * k)).trace := by
  rw [iteratedDeriv_even_splitCifLogDetObj_zero_independent_eq_sqrt_inv hP1d hP2d hk hw,
    sqrt_inv_mul_splitCifCov_mul_ciA_pow_even_mul_sqrt hP1d hP2d hw k]

/-- Even-order (`2 * k`) derivative of `splitCifTraceObj P1d 0 P2d 0` expressed via the
square-root sandwich trace
`(CFC.sqrt (P w) * (CFC.sqrt (P w) * A * CFC.sqrt (P w)) ^ (2 * k) * CFC.sqrt (P w)).trace`. -/
theorem iteratedDeriv_even_splitCifTraceObj_zero_independent
    {P1d P2d : Matrix ι ι ℝ} (hP1d : P1d.PosDef) (hP2d : P2d.PosDef)
    (k : ℕ) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDeriv (2 * k) (splitCifTraceObj P1d 0 P2d 0) w =
      ((2 * k).factorial : ℝ) *
        (CFC.sqrt (splitCifCov P1d 0 P2d 0 w) *
          (CFC.sqrt (splitCifCov P1d 0 P2d 0 w) * splitCifCiA P1d P2d *
            CFC.sqrt (splitCifCov P1d 0 P2d 0 w)) ^ (2 * k) *
          CFC.sqrt (splitCifCov P1d 0 P2d 0 w)).trace := by
  rw [iteratedDeriv_splitCifTraceObj_zero_independent hP1d hP2d (2 * k) hw, pow_mul, neg_one_sq,
    one_pow, one_mul, splitCifCov_mul_ciA_pow_even_mul_eq_sqrt_sandwich hP1d hP2d hw k]

/-- Even-order (`2 * k`) matrix derivative of `splitCifCov P1d 0 P2d 0` expressed in symmetric
square-root sandwich form
`((2 * k).factorial : ℝ) •
  (CFC.sqrt (P w) * (CFC.sqrt (P w) * A * CFC.sqrt (P w)) ^ (2 * k) * CFC.sqrt (P w))`. -/
theorem iteratedDeriv_even_splitCifCov_zero_independent
    {P1d P2d : Matrix ι ι ℝ} (hP1d : P1d.PosDef) (hP2d : P2d.PosDef)
    (k : ℕ) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDeriv (2 * k) (splitCifCov P1d 0 P2d 0) w =
      ((2 * k).factorial : ℝ) •
        (CFC.sqrt (splitCifCov P1d 0 P2d 0 w) *
          (CFC.sqrt (splitCifCov P1d 0 P2d 0 w) * splitCifCiA P1d P2d *
            CFC.sqrt (splitCifCov P1d 0 P2d 0 w)) ^ (2 * k) *
          CFC.sqrt (splitCifCov P1d 0 P2d 0 w)) := by
  rw [iteratedDeriv_splitCifCov_zero_independent hP1d hP2d (2 * k) hw, pow_mul, neg_one_sq,
    one_pow, one_mul, splitCifCov_mul_ciA_pow_even_mul_eq_sqrt_sandwich hP1d hP2d hw k]

/-- Arbitrary even-order convexity holds for `splitCifLogDetObj P1d 0 P2d 0` on `(0, 1)` whenever
`P1d` and `P2d` are positive definite. -/
theorem splitCifLogDetEvenConvexity_zero_independent {P1d P2d : Matrix ι ι ℝ}
    (hP1d : P1d.PosDef) (hP2d : P2d.PosDef) :
    SplitCifLogDetEvenConvexity P1d 0 P2d 0 := by
  rw [splitCifLogDetEvenConvexity_iff]
  intro k hk
  rw [hasOrderConvexityOn_iff]
  intro w hw
  have hw_icc : w ∈ Set.Icc (0 : ℝ) 1 := ⟨hw.1.le, hw.2.le⟩
  rw [iteratedDeriv_even_splitCifLogDetObj_zero_independent hP1d hP2d hk hw_icc]
  refine mul_nonneg (Nat.cast_nonneg _) ?_
  exact (posSemidef_sqrt_sandwich_pow_even (splitCifCov P1d 0 P2d 0 w)
    (splitCifCiA_isHermitian hP1d hP2d) k).trace_nonneg

/-- Arbitrary even-order convexity holds for `splitCifTraceObj P1d 0 P2d 0` on `(0, 1)` whenever
`P1d` and `P2d` are positive definite. -/
theorem splitCifTraceEvenConvexity_zero_independent {P1d P2d : Matrix ι ι ℝ}
    (hP1d : P1d.PosDef) (hP2d : P2d.PosDef) :
    SplitCifTraceEvenConvexity P1d 0 P2d 0 := by
  rw [splitCifTraceEvenConvexity_iff]
  intro k _
  rw [hasOrderConvexityOn_iff]
  intro w hw
  have hw_icc : w ∈ Set.Icc (0 : ℝ) 1 := ⟨hw.1.le, hw.2.le⟩
  rw [iteratedDeriv_even_splitCifTraceObj_zero_independent hP1d hP2d k hw_icc,
    ← splitCifCov_mul_ciA_pow_even_mul_eq_sqrt_sandwich hP1d hP2d hw_icc k]
  exact mul_nonneg (Nat.cast_nonneg _)
    (trace_mul_pow_even_mul_nonneg (splitCifCov_zero_independent_posDef hP1d hP2d hw_icc).posSemidef
      (splitCifCiA_isHermitian hP1d hP2d) k)

/-- Arbitrary even-order Loewner matrix convexity (`(2 * k)`-th order) holds on `(0, 1)` for
`splitCifCov P1d 0 P2d 0` whenever `P1d` and `P2d` are positive definite. -/
theorem hasMatrixOrderConvexityOn_zero_independent {P1d P2d : Matrix ι ι ℝ}
    (hP1d : P1d.PosDef) (hP2d : P2d.PosDef) (k : ℕ) :
    HasMatrixOrderConvexityOn (Set.Ioo 0 1) (2 * k) (splitCifCov P1d 0 P2d 0) := by
  rw [hasMatrixOrderConvexityOn_iff]
  intro w hw
  have hw_icc : w ∈ Set.Icc (0 : ℝ) 1 := ⟨hw.1.le, hw.2.le⟩
  rw [iteratedDeriv_even_splitCifCov_zero_independent hP1d hP2d k hw_icc,
    ← splitCifCov_mul_ciA_pow_even_mul_eq_sqrt_sandwich hP1d hP2d hw_icc k]
  exact (posSemidef_mul_pow_even_mul
    (splitCifCov_zero_independent_posDef hP1d hP2d hw_icc).posSemidef
    (splitCifCiA_isHermitian hP1d hP2d) k).smul (Nat.cast_nonneg _)

/-- **Second Special Case (Covariance Intersection Reduction)**: under the standing positivity
hypotheses `(P1d + 0).PosDef` and `(P2d + 0).PosDef`, both `P1d` and `P2d` are positive definite,
arbitrary even-order convexity holds for both `splitCifLogDetObj P1d 0 P2d 0` and
`splitCifTraceObj P1d 0 P2d 0`, and `splitCifCov P1d 0 P2d 0` has `(2 * k)`-th-order Loewner
matrix convexity on `(0, 1)` for every `k ≥ 1`. -/
theorem splitCif_second_special_case {P1d P2d : Matrix ι ι ℝ}
    (hP1 : (P1d + (0 : Matrix ι ι ℝ)).PosDef) (hP2 : (P2d + (0 : Matrix ι ι ℝ)).PosDef) :
    P1d.PosDef ∧ P2d.PosDef ∧
      SplitCifLogDetEvenConvexity P1d 0 P2d 0 ∧
      SplitCifTraceEvenConvexity P1d 0 P2d 0 ∧
      ∀ k : ℕ, 1 ≤ k →
        HasMatrixOrderConvexityOn (Set.Ioo 0 1) (2 * k) (splitCifCov P1d 0 P2d 0) := by
  have hP1d : P1d.PosDef := by simpa only [add_zero] using hP1
  have hP2d : P2d.PosDef := by simpa only [add_zero] using hP2
  exact ⟨hP1d, hP2d,
    splitCifLogDetEvenConvexity_zero_independent hP1d hP2d,
    splitCifTraceEvenConvexity_zero_independent hP1d hP2d,
    fun k _ ↦ hasMatrixOrderConvexityOn_zero_independent hP1d hP2d k⟩

end SecondSpecialCase

/-! ### Non-Commuting `Fin 2` Special Case Witnesses -/

section Witnesses

private lemma finTwo_posDef_symm {a b c : ℝ} (ha : 0 < a) (hdet : b ^ 2 < a * c) :
    (Matrix.of ![![a, b], ![b, c]]).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsq : x 0 * (a * x 0 + b * x 1) + x 1 * (b * x 0 + c * x 1) =
        a * (x 0 + b / a * x 1) ^ 2 + (a * c - b ^ 2) / a * x 1 ^ 2 := by
      field_simp [ha.ne']
      ring
    rw [hsq]
    have hnum : 0 < a * c - b ^ 2 := sub_pos.mpr hdet
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> assumption)
      simp only [hx1, mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0)]
      positivity
    · positivity

private lemma finTwo_not_comm_of_entry01 {M N : Matrix (Fin 2) (Fin 2) ℝ}
    (h : (M * N) 0 1 ≠ (N * M) 0 1) : M * N ≠ N * M :=
  fun heq ↦ h (congrFun (congrFun heq 0) 1)

/-- Concrete non-diagonal, non-commuting `Fin 2` witness instantiating both the Kalman-filter
reduction (`P1d = P2d = 0`) and the Covariance Intersection reduction (`P1i = P2i = 0`). -/
theorem splitCif_special_cases_witness_finTwo :
    let P1i : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let P2i : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4, 1], ![1, 2]]
    let P1d : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, -1], ![-1, 2]]
    let P2d : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![5, 1], ![1, 2]]
    P1i.PosDef ∧ P2i.PosDef ∧ P1i 0 1 ≠ 0 ∧ P2i 0 1 ≠ 0 ∧ P1i * P2i ≠ P2i * P1i ∧
      (∀ w ∈ Set.Icc (0 : ℝ) 1, (splitCifCov 0 P1i 0 P2i w).PosDef) ∧
      SplitCifLogDetEvenConvexity 0 P1i 0 P2i ∧ SplitCifTraceEvenConvexity 0 P1i 0 P2i ∧
      P1d.PosDef ∧ P2d.PosDef ∧ P1d 0 1 ≠ 0 ∧ P2d 0 1 ≠ 0 ∧ P1d * P2d ≠ P2d * P1d ∧
      SplitCifLogDetEvenConvexity P1d 0 P2d 0 ∧ SplitCifTraceEvenConvexity P1d 0 P2d 0 ∧
      (∀ k : ℕ, 1 ≤ k →
        HasMatrixOrderConvexityOn (Set.Ioo 0 1) (2 * k) (splitCifCov P1d 0 P2d 0)) := by
  intro P1i P2i P1d P2d
  have hP1i : P1i.PosDef := finTwo_posDef_symm (by norm_num) (by norm_num)
  have hP2i : P2i.PosDef := finTwo_posDef_symm (by norm_num) (by norm_num)
  have hP1d : P1d.PosDef := finTwo_posDef_symm (by norm_num) (by norm_num)
  have hP2d : P2d.PosDef := finTwo_posDef_symm (by norm_num) (by norm_num)
  have hnc_i : P1i * P2i ≠ P2i * P1i := finTwo_not_comm_of_entry01 (by
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, P1i, P2i])
  have hnc_d : P1d * P2d ≠ P2d * P1d := finTwo_not_comm_of_entry01 (by
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, P1d, P2d])
  obtain ⟨_, _, hcov1, hlog1, htr1⟩ :=
    splitCif_first_special_case (by simpa only [zero_add] using hP1i)
      (by simpa only [zero_add] using hP2i)
  obtain ⟨_, _, hlog2, htr2, hmat2⟩ :=
    splitCif_second_special_case (by simpa only [add_zero] using hP1d)
      (by simpa only [add_zero] using hP2d)
  refine ⟨hP1i, hP2i, by norm_num [P1i], by norm_num [P2i], hnc_i, hcov1, hlog1, htr1,
    hP1d, hP2d, by norm_num [P1d], by norm_num [P2d], hnc_d, hlog2, htr2, hmat2⟩

end Witnesses

end Papers.arxiv_2606_27260.SplitCif
