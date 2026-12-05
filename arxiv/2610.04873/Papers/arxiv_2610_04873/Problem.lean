module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip J. Elias, Qiyu Sun, Nader Motee,
   "From Hamilton-Jacobi-Bellman to Riccati via Carleman: The Scalar Case", arXiv:2610.04873
   (v1), https://arxiv.org/abs/2610.04873. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2610_04873.TaylorCoeff

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Scalar Optimal Control Problem, Linearization, and Riccati Equation

This module formalizes the optimal control problem setup, dynamic programming minimization,
quadratic HJB equation, Hamiltonian matrix eigenvalue characterization, and scalar algebraic
Riccati equation from Section 2 of Philip J. Elias, Qiyu Sun, and Nader Motee,
*From Hamilton--Jacobi--Bellman to Riccati via Carleman: The Scalar Case* (`arXiv:2610.04873v1`,
`2026-10-04`).

## Main declarations

* `Papers.«arxiv-2610.04873».costIntegrand`, `Papers.«arxiv-2610.04873».costFunctional`:
  infinite-horizon quadratic-in-control cost integrand and integral.
* `Papers.«arxiv-2610.04873».hjbMinExpr`, `Papers.«arxiv-2610.04873».hjbFeedbackFromDeriv`,
  `Papers.«arxiv-2610.04873».hjbMinVal`, `Papers.«arxiv-2610.04873».hjbResidual`:
  dynamic programming minimization and HJB residual.
* `Papers.«arxiv-2610.04873».isLeast_hjbMinExpr_iff`,
  `Papers.«arxiv-2610.04873».hjbMin_zero_iff_hjbResidual_zero`: equivalence of HJB minimization
  and the quadratic HJB PDE residual.
* `Papers.«arxiv-2610.04873».hamDelta`, `Papers.«arxiv-2610.04873».linearHamiltonian`,
  `Papers.«arxiv-2610.04873».charpoly_linearHamiltonian`,
  `Papers.«arxiv-2610.04873».hasEigenvalue_linearHamiltonian_iff`: linearized Hamiltonian matrix
  and its eigenvalues `±√Δ`.
* `Papers.«arxiv-2610.04873».scalarRiccatiResidual`, `Papers.«arxiv-2610.04873».riccatiRootPos`,
  `Papers.«arxiv-2610.04873».riccatiRootNeg`,
  `Papers.«arxiv-2610.04873».scalarRiccatiResidual_eq_zero_iff`,
  `Papers.«arxiv-2610.04873».closedLoopPole_riccatiRootPos`,
  `Papers.«arxiv-2610.04873».taylorCoeff_hjbResidual_two`: scalar Riccati equation, roots, and
  quadratic Taylor coefficient extraction.

## Source correspondence

* `root.tex`, Section 2 (`\label{sec:problem}`):
  - `\eqref{eqn:costFunctional}`: `costIntegrand`, `costFunctional`.
  - `\eqref{eqn:HJBmin}`–`\eqref{eqn:nonlinearHJB}`: `hjbMinExpr`, `hjbFeedbackFromDeriv`,
    `hjbMinVal`, `hjbResidual`, `isLeast_hjbMinExpr_iff`, `hjbMin_zero_iff_hjbResidual_zero`.
  - `\eqref{g0f1.requirement}`–`\eqref{eqn:scalarRiccati}`: `hamDelta`, `linearHamiltonian`,
    `scalarRiccatiResidual`, `riccatiRootPos`, `riccatiRootNeg`.

## Formalization notes

None in this portion of Section 2.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Interval NNReal

namespace Papers.arxiv_2610_04873

section ProblemHJB

/-- Instantaneous cost integrand `q(x) + r u^2`. -/
def costIntegrand (q : ℝ → ℝ) (r x u : ℝ) : ℝ :=
  q x + r * u ^ 2

theorem costIntegrand_def (q : ℝ → ℝ) (r x u : ℝ) :
    costIntegrand q r x u = q x + r * u ^ 2 :=
  (rfl)

/-- Infinite-horizon quadratic-in-control cost functional `∫_{0}^{∞} (q(x(t)) + r u(t)^2) dt`. -/
noncomputable def costFunctional (q : ℝ → ℝ) (r : ℝ) (x u : ℝ → ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), costIntegrand q r (x t) (u t)

theorem costFunctional_def (q : ℝ → ℝ) (r : ℝ) (x u : ℝ → ℝ) :
    costFunctional q r x u = ∫ t in Set.Ioi (0 : ℝ), (q (x t) + r * (u t) ^ 2) :=
  (rfl)

/-- Expression inside the dynamic programming minimization
`V_x (f(x) + g(x) u) + q(x) + r u^2`. -/
def hjbMinExpr (f g q : ℝ → ℝ) (r x v u : ℝ) : ℝ :=
  v * (f x + g x * u) + q x + r * u ^ 2

theorem hjbMinExpr_def (f g q : ℝ → ℝ) (r x v u : ℝ) :
    hjbMinExpr f g q r x v u = v * (f x + g x * u) + q x + r * u ^ 2 :=
  (rfl)

/-- Optimal feedback formula `-(1 / (2r)) g(x) V_x` from HJB minimization. -/
noncomputable def hjbFeedbackFromDeriv (g : ℝ → ℝ) (r v x : ℝ) : ℝ :=
  -(2 * r)⁻¹ * g x * v

theorem hjbFeedbackFromDeriv_def (g : ℝ → ℝ) (r v x : ℝ) :
    hjbFeedbackFromDeriv g r v x = -(2 * r)⁻¹ * g x * v :=
  (rfl)

/-- Minimized value `v f(x) - (1 / (4r)) (v g(x))^2 + q(x)`. -/
noncomputable def hjbMinVal (f g q : ℝ → ℝ) (r x v : ℝ) : ℝ :=
  v * f x - (4 * r)⁻¹ * (v * g x) ^ 2 + q x

theorem hjbMinVal_def (f g q : ℝ → ℝ) (r x v : ℝ) :
    hjbMinVal f g q r x v = v * f x - (4 * r)⁻¹ * (v * g x) ^ 2 + q x :=
  (rfl)

/-- HJB residual `W(x) f(x) - (1 / (4r)) (W(x) g(x))^2 + q(x)`. -/
noncomputable def hjbResidual (f g q : ℝ → ℝ) (r : ℝ) (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  W x * f x - (4 * r)⁻¹ * (W x * g x) ^ 2 + q x

theorem hjbResidual_def (f g q : ℝ → ℝ) (r : ℝ) (W : ℝ → ℝ) (x : ℝ) :
    hjbResidual f g q r W x = W x * f x - (4 * r)⁻¹ * (W x * g x) ^ 2 + q x :=
  (rfl)

@[simp]
theorem hjbMinVal_eq_hjbResidual (f g q : ℝ → ℝ) (r : ℝ) (W : ℝ → ℝ) (x : ℝ) :
    hjbMinVal f g q r x (W x) = hjbResidual f g q r W x := by
  rw [hjbMinVal_def, hjbResidual_def]

theorem hjbMinExpr_eq_hjbMinVal_add_sq {f g q : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (x v u : ℝ) :
    hjbMinExpr f g q r x v u =
      hjbMinVal f g q r x v + r * (u - hjbFeedbackFromDeriv g r v x) ^ 2 := by
  rw [hjbMinExpr_def, hjbMinVal_def, hjbFeedbackFromDeriv_def]
  field_simp [hr]
  ring

/-- Completing the square for the HJB minimization problem: for `r > 0`, `hjbMinExpr` attains its
unique global minimum at `u = hjbFeedbackFromDeriv g r v x`, with minimum value
`hjbMinVal f g q r x v`. -/
theorem isLeast_hjbMinExpr_iff {f g q : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (x v : ℝ) :
    IsLeast (Set.range (hjbMinExpr f g q r x v)) (hjbMinVal f g q r x v) ∧
      ∀ u, hjbMinExpr f g q r x v u = hjbMinVal f g q r x v ↔
        u = hjbFeedbackFromDeriv g r v x := by
  refine ⟨⟨⟨hjbFeedbackFromDeriv g r v x, ?_⟩, ?_⟩, fun u ↦ ?_⟩
  · rw [hjbMinExpr_eq_hjbMinVal_add_sq hr.ne']
    simp
  · rintro _ ⟨u, rfl⟩
    rw [hjbMinExpr_eq_hjbMinVal_add_sq hr.ne']
    linarith [mul_nonneg hr.le (sq_nonneg (u - hjbFeedbackFromDeriv g r v x))]
  · rw [hjbMinExpr_eq_hjbMinVal_add_sq hr.ne']
    constructor
    · intro hu
      have hsq : (u - hjbFeedbackFromDeriv g r v x) ^ 2 = 0 := by nlinarith
      exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero hsq)
    · intro hu
      subst hu
      simp

/-- Dynamic programming equation `min_u {W(x)(f(x)+g(x)u) + q(x) + r u^2} = 0` holds iff the HJB
residual vanishes at `x`. -/
theorem hjbMin_zero_iff_hjbResidual_zero {f g q : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (W : ℝ → ℝ) (x : ℝ) :
    IsLeast (Set.range (hjbMinExpr f g q r x (W x))) 0 ↔ hjbResidual f g q r W x = 0 := by
  have hleast := (isLeast_hjbMinExpr_iff (f := f) (g := g) (q := q) hr x (W x)).1
  constructor
  · intro h0
    have heq := h0.unique hleast
    simpa [hjbMinVal_eq_hjbResidual] using heq.symm
  · intro hres
    simpa [hjbMinVal_eq_hjbResidual, hres] using hleast

end ProblemHJB

section LinearizationRiccati

/-- Discriminant `Δ = f_1^2 + (1 / r) q_2 g_0^2` of the linearized optimal control problem. -/
noncomputable def hamDelta (f g q : ℝ → ℝ) (r : ℝ) : ℝ :=
  taylorCoeff f 1 ^ 2 + r⁻¹ * taylorCoeff q 2 * taylorCoeff g 0 ^ 2

theorem hamDelta_def (f g q : ℝ → ℝ) (r : ℝ) :
    hamDelta f g q r =
      taylorCoeff f 1 ^ 2 + r⁻¹ * taylorCoeff q 2 * taylorCoeff g 0 ^ 2 :=
  (rfl)

theorem hamDelta_pos {f g q : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hq2 : 0 < taylorCoeff q 2) (hg0 : taylorCoeff g 0 ≠ 0) :
    0 < hamDelta f g q r := by
  rw [hamDelta_def]
  have h2 : 0 < r⁻¹ * taylorCoeff q 2 * taylorCoeff g 0 ^ 2 :=
    mul_pos (mul_pos (inv_pos.2 hr) hq2) (sq_pos_of_ne_zero hg0)
  linarith [sq_nonneg (taylorCoeff f 1)]

/-- `2 × 2` Hamiltonian matrix of the linearized LQ problem `ẋ = f_1 x + g_0 u`, cost
`q_2 x^2 + r u^2`. -/
noncomputable def linearHamiltonian (f g q : ℝ → ℝ) (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => taylorCoeff f 1
    | 0, 1 => -(taylorCoeff g 0 ^ 2 / r)
    | 1, 0 => -taylorCoeff q 2
    | 1, 1 => -taylorCoeff f 1

theorem linearHamiltonian_def (f g q : ℝ → ℝ) (r : ℝ) :
    linearHamiltonian f g q r = Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => taylorCoeff f 1
      | 0, 1 => -(taylorCoeff g 0 ^ 2 / r)
      | 1, 0 => -taylorCoeff q 2
      | 1, 1 => -taylorCoeff f 1 :=
  (rfl)

/-- The characteristic polynomial of `linearHamiltonian f g q r` is `X^2 - Δ`. -/
theorem charpoly_linearHamiltonian {f g q : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0) :
    (linearHamiltonian f g q r).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (hamDelta f g q r) := by
  rw [Matrix.charpoly_fin_two]
  have htr : Matrix.trace (linearHamiltonian f g q r) = 0 := by
    simp [Matrix.trace, Fin.sum_univ_two, linearHamiltonian_def]
  have hdet : (linearHamiltonian f g q r).det = -hamDelta f g q r := by
    rw [Matrix.det_fin_two]
    simp only [linearHamiltonian_def, Matrix.of_apply, hamDelta_def]
    field_simp [hr]
    ring
  rw [htr, hdet]
  simp [sub_eq_add_neg]

/-- The roots of the characteristic polynomial of `linearHamiltonian f g q r` are `±√Δ`. -/
theorem isRoot_charpoly_linearHamiltonian_iff {f g q : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hΔ : 0 ≤ hamDelta f g q r) (μ : ℝ) :
    (linearHamiltonian f g q r).charpoly.IsRoot μ ↔
      μ = Real.sqrt (hamDelta f g q r) ∨ μ = -Real.sqrt (hamDelta f g q r) := by
  rw [charpoly_linearHamiltonian hr, Polynomial.IsRoot.def, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
  have hsq : Real.sqrt (hamDelta f g q r) ^ 2 = hamDelta f g q r := Real.sq_sqrt hΔ
  constructor
  · intro h
    have hmul : (μ - Real.sqrt (hamDelta f g q r)) * (μ + Real.sqrt (hamDelta f g q r)) = 0 := by
      nlinarith
    rcases mul_eq_zero.1 hmul with h1 | h2
    · exact Or.inl (sub_eq_zero.1 h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  · rintro (rfl | rfl) <;> simp [hsq]

/-- The eigenvalues of the Hamiltonian matrix `linearHamiltonian f g q r` are exactly `±√Δ`. -/
theorem hasEigenvalue_linearHamiltonian_iff {f g q : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hΔ : 0 ≤ hamDelta f g q r) (μ : ℝ) :
    Module.End.HasEigenvalue (Matrix.toLin' (linearHamiltonian f g q r)) μ ↔
      μ = Real.sqrt (hamDelta f g q r) ∨ μ = -Real.sqrt (hamDelta f g q r) := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
    isRoot_charpoly_linearHamiltonian_iff hr hΔ μ]

/-- Residual of the scalar algebraic Riccati equation `q_2 + f_1 v - (g_0^2 / (4r)) v^2 = 0`. -/
noncomputable def scalarRiccatiResidual (f g q : ℝ → ℝ) (r v : ℝ) : ℝ :=
  taylorCoeff q 2 + taylorCoeff f 1 * v - taylorCoeff g 0 ^ 2 / (4 * r) * v ^ 2

theorem scalarRiccatiResidual_def (f g q : ℝ → ℝ) (r v : ℝ) :
    scalarRiccatiResidual f g q r v =
      taylorCoeff q 2 + taylorCoeff f 1 * v - taylorCoeff g 0 ^ 2 / (4 * r) * v ^ 2 :=
  (rfl)

/-- Positive root `2 r g_0^{-2} (f_1 + √Δ)` of the scalar Riccati equation. -/
noncomputable def riccatiRootPos (f g q : ℝ → ℝ) (r : ℝ) : ℝ :=
  2 * r * (taylorCoeff g 0)⁻¹ ^ 2 * (taylorCoeff f 1 + Real.sqrt (hamDelta f g q r))

theorem riccatiRootPos_def (f g q : ℝ → ℝ) (r : ℝ) :
    riccatiRootPos f g q r =
      2 * r * (taylorCoeff g 0)⁻¹ ^ 2 * (taylorCoeff f 1 + Real.sqrt (hamDelta f g q r)) :=
  (rfl)

/-- Negative root `2 r g_0^{-2} (f_1 - √Δ)` of the scalar Riccati equation. -/
noncomputable def riccatiRootNeg (f g q : ℝ → ℝ) (r : ℝ) : ℝ :=
  2 * r * (taylorCoeff g 0)⁻¹ ^ 2 * (taylorCoeff f 1 - Real.sqrt (hamDelta f g q r))

theorem riccatiRootNeg_def (f g q : ℝ → ℝ) (r : ℝ) :
    riccatiRootNeg f g q r =
      2 * r * (taylorCoeff g 0)⁻¹ ^ 2 * (taylorCoeff f 1 - Real.sqrt (hamDelta f g q r)) :=
  (rfl)

/-- Characterization of the real roots of the scalar Riccati equation
`q_2 + f_1 v - g_0^2/(4r) v^2 = 0`. -/
theorem scalarRiccatiResidual_eq_zero_iff {f g q : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hg0 : taylorCoeff g 0 ≠ 0) (hΔ : 0 ≤ hamDelta f g q r) (v : ℝ) :
    scalarRiccatiResidual f g q r v = 0 ↔
      v = riccatiRootPos f g q r ∨ v = riccatiRootNeg f g q r := by
  have hfac :
      -(4 * r * (taylorCoeff g 0)⁻¹ ^ 2) * scalarRiccatiResidual f g q r v =
        (v - riccatiRootPos f g q r) * (v - riccatiRootNeg f g q r) := by
    rw [scalarRiccatiResidual_def, riccatiRootPos_def, riccatiRootNeg_def]
    have hsq : Real.sqrt (hamDelta f g q r) ^ 2 = hamDelta f g q r := Real.sq_sqrt hΔ
    have hmul :
        (v - 2 * r * (taylorCoeff g 0)⁻¹ ^ 2 * (taylorCoeff f 1 + Real.sqrt (hamDelta f g q r))) *
          (v - 2 * r * (taylorCoeff g 0)⁻¹ ^ 2 *
            (taylorCoeff f 1 - Real.sqrt (hamDelta f g q r))) =
        v ^ 2 - 4 * r * (taylorCoeff g 0)⁻¹ ^ 2 * taylorCoeff f 1 * v +
          4 * r ^ 2 * (taylorCoeff g 0)⁻¹ ^ 4 *
            (taylorCoeff f 1 ^ 2 - Real.sqrt (hamDelta f g q r) ^ 2) := by
      ring
    rw [hmul, hsq, hamDelta_def]
    field_simp [hr, hg0]
    ring
  have hcne : -(4 * r * (taylorCoeff g 0)⁻¹ ^ 2) ≠ 0 :=
    neg_ne_zero.2 (mul_ne_zero (mul_ne_zero four_ne_zero hr) (pow_ne_zero 2 (inv_ne_zero hg0)))
  constructor
  · intro hv
    have hzero : (v - riccatiRootPos f g q r) * (v - riccatiRootNeg f g q r) = 0 := by
      rw [← hfac, hv, mul_zero]
    rcases mul_eq_zero.1 hzero with h1 | h2
    · exact Or.inl (sub_eq_zero.1 h1)
    · exact Or.inr (sub_eq_zero.1 h2)
  · rintro (rfl | rfl)
    · have h0 : -(4 * r * (taylorCoeff g 0)⁻¹ ^ 2) *
          scalarRiccatiResidual f g q r (riccatiRootPos f g q r) = 0 := by
        rw [hfac, sub_self, zero_mul]
      exact (mul_eq_zero.1 h0).resolve_left hcne
    · have h0 : -(4 * r * (taylorCoeff g 0)⁻¹ ^ 2) *
          scalarRiccatiResidual f g q r (riccatiRootNeg f g q r) = 0 := by
        rw [hfac, sub_self, mul_zero]
      exact (mul_eq_zero.1 h0).resolve_left hcne

/-- Positivity of `riccatiRootPos` and negativity of `riccatiRootNeg` under `r > 0`, `q_2 > 0`,
and `g_0 ≠ 0`. -/
theorem riccatiRootPos_pos_and_riccatiRootNeg_neg {f g q : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hq2 : 0 < taylorCoeff q 2) (hg0 : taylorCoeff g 0 ≠ 0) :
    0 < riccatiRootPos f g q r ∧ riccatiRootNeg f g q r < 0 := by
  have hgap : |taylorCoeff f 1| < Real.sqrt (hamDelta f g q r) := by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    rw [hamDelta_def]
    linarith [mul_pos (mul_pos (inv_pos.2 hr) hq2) (sq_pos_of_ne_zero hg0)]
  have hpre : 0 < 2 * r * (taylorCoeff g 0)⁻¹ ^ 2 :=
    mul_pos (by linarith) (sq_pos_of_ne_zero (inv_ne_zero hg0))
  have hpos1 : 0 < taylorCoeff f 1 + Real.sqrt (hamDelta f g q r) := by
    linarith [neg_abs_le (taylorCoeff f 1)]
  have hneg1 : taylorCoeff f 1 - Real.sqrt (hamDelta f g q r) < 0 := by
    linarith [le_abs_self (taylorCoeff f 1)]
  exact ⟨mul_pos hpre hpos1, mul_neg_of_pos_of_neg hpre hneg1⟩

/-- The stabilizing closed-loop pole of the positive Riccati root is
`f_1 - (g_0^2/(2r)) v_+ = -√Δ`. -/
theorem closedLoopPole_riccatiRootPos {f g q : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hg0 : taylorCoeff g 0 ≠ 0) :
    taylorCoeff f 1 - taylorCoeff g 0 ^ 2 / (2 * r) * riccatiRootPos f g q r =
      -Real.sqrt (hamDelta f g q r) := by
  rw [riccatiRootPos_def]
  field_simp [hr, hg0]
  ring

/-- The coefficient of `x^2` in the HJB residual of an analytic `W` with `W(0) = 0` is the scalar
Riccati residual evaluated at `v = W'(0)`. -/
theorem taylorCoeff_hjbResidual_two {f g q W : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (hq : AnalyticAt ℝ q 0)
    (hW : AnalyticAt ℝ W 0) (hf0 : f 0 = 0) (hW0 : W 0 = 0) :
    taylorCoeff (hjbResidual f g q r W) 2 = scalarRiccatiResidual f g q r (deriv W 0) := by
  have hres : hjbResidual f g q r W =
      fun x ↦ (W x * f x + q x) - (4 * r)⁻¹ * (W x * g x) ^ 2 := by
    ext x; rw [hjbResidual_def]; ring
  have hWf : AnalyticAt ℝ (fun x ↦ W x * f x) 0 := hW.mul hf
  have h1 : AnalyticAt ℝ (fun x ↦ W x * f x + q x) 0 := hWf.add hq
  have h3 : AnalyticAt ℝ (fun x ↦ W x * g x) 0 := hW.mul hg
  have h4 : AnalyticAt ℝ (fun x ↦ (W x * g x) ^ 2) 0 := h3.pow 2
  have h2 : AnalyticAt ℝ (fun x ↦ (4 * r)⁻¹ * (W x * g x) ^ 2) 0 := analyticAt_const.mul h4
  rw [hres, taylorCoeff_sub h1 h2, taylorCoeff_add hWf hq, taylorCoeff_smul h4,
    taylorCoeff_mul hW hf, taylorCoeff_pow h3, sq]
  have hf0' : taylorCoeff f 0 = 0 := by simp [hf0]
  have hW0' : taylorCoeff W 0 = 0 := by simp [hW0]
  have hWg0 : taylorCoeff (fun x ↦ W x * g x) 0 = 0 := by
    rw [taylorCoeff_mul hW hg]; simp [hW0']
  have hWg1 : taylorCoeff (fun x ↦ W x * g x) 1 = deriv W 0 * taylorCoeff g 0 := by
    rw [taylorCoeff_mul hW hg]; simp [Finset.sum_range_succ, hW0']
  have hWg2 : PowerSeries.coeff 2 (TauCeti.taylorSeries (fun x ↦ W x * g x) 0 ^ 2) =
      (deriv W 0 * taylorCoeff g 0) ^ 2 := by
    rw [sq, PowerSeries.coeff_mul]
    simp_rw [← taylorCoeff_def]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ taylorCoeff (fun x ↦ W x * g x) i * taylorCoeff (fun x ↦ W x * g x) j)]
    simp [Finset.sum_range_succ, hWg0, hWg1]; ring
  rw [← sq, hWg2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    tsub_self, Nat.reduceSub, taylorCoeff_one, hW0', hf0', zero_mul, mul_zero, add_zero]
  rw [scalarRiccatiResidual_def, taylorCoeff_one]; field_simp [hr]; ring

end LinearizationRiccati

end Papers.arxiv_2610_04873
