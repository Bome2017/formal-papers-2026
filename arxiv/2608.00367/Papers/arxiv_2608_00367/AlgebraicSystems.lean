module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James M. Hyman, "Sylvester's Theorem and
   Reduced Linear Systems: From Three-Factor Products to Small Dynamical Models",
   arXiv:2608.00367 (v1), https://arxiv.org/abs/2608.00367v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.TransientGrowth.Basic
public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.PhiSeries
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Papers.arxiv_2608_00367.ThreeFactors
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Reduced Algebraic Systems, Resolvent Formula, Analytic Matrix Functions, and Matrix Exponential

This module formalizes Section 7 (including Example 7.3) and Exercises 14.6–14.8 of
`arXiv:2608.00367v1` for a three-factor matrix product `A = T * S * W` and its reduced operators
`B = (W * T) * S` and `C = S * (W * T)`:

* Three-step matrix-vector application `(T * S * W) *ᵥ x = T *ᵥ (S *ᵥ (W *ᵥ x))` without forming
  the full operator.
* Power reduction `A ^ k = T * S * B ^ (k - 1) * W = T * C ^ (k - 1) * S * W` for `k ≥ 1`,
  explicit verifications for `k = 2, 3`, the vector power identity, and the polynomial evaluation
  reduction `p(A) = p(0) • 1 + T * S * (p.divX)(B) * W`.
* The reduced resolvent formula `(μ • 1 - A)⁻¹ = μ⁻¹ • 1 + μ⁻¹ • (T * S * (μ • 1 - B)⁻¹ * W)` for
  `μ ≠ 0` and invertible `μ • 1 - B`, the three-step shifted linear solve and uniqueness, and full
  computational verifications of the two worked `3 × 3` shifted systems.
* Spectral radius equality `ρ(A) = ρ(B) = ρ(C)` via the nonzero shifted-invertibility equivalence,
  Gelfand-formula convergence of matrix power series inside the disk of convergence, the scalar
  difference-quotient expansion `g(z) = (f(z) - f(0)) / z`, and the analytic matrix function
  reduction `f(A) = f(0) • 1 + T * S * g(B) * W`.
* Characterization of `NumericalAnalysis.phiSeries 1`, the reduced matrix exponential identity
  `exp (t • A) = 1 + t • (T * S * φ₁(t • B) * W)`, termwise differentiation of `t ↦ t • φ₁(t • B)`,
  and verification of `(d/dt) exp (t • A) = A * exp (t • A)` directly by differentiating the reduced
  formula.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `threeFactor_mulVec`.
* `threeFactor_pow_sq`, `threeFactor_pow_cube`, `threeFactor_pow_succ`, `threeFactor_pow`,
  `threeFactor_pow_mulVec`, `threeFactor_aeval`, `threeFactor_aeval_mulVec`.
* `reduced_resolvent`, `reduced_shifted_solve`, `worked_shifted_solve_ex`,
  `worked_shifted_solve_exercise`.
* `isUnit_smul_one_sub_mul_comm`, `spectralRadius_mul_comm`, `threeFactor_spectralRadius_eq`,
  `summable_smul_pow_of_spectralRadius_lt`, `summable_shift_smul_pow_of_spectralRadius_lt`,
  `hasDerivAt_powerSeries_zero`, `powerSeries_diffQuot_eq_tsum`,
  `threeFactor_analytic_matrix_fun`, `threeFactor_analytic_matrix_fun_of_reduced`.
* `phiSeries_one_scalar_eq`, `phiSeries_one_scalar_eq_tsum`, `exp_threeFactor_eq`,
  `exp_threeFactor_eq_real`, `threeFactor_mul_exp_eq`, `hasDerivAt_smul_phiSeries_one`,
  `hasDerivAt_exp_threeFactor`.

## Source correspondence

- `hyman2026sylvester.tex` (`arXiv:2608.00367v1`):
  - `\label{eq:apply-step1}`–`\label{eq:apply-step3}`: `threeFactor_mulVec`.
  - `\label{prop:powers}`,
    `\label{ex:powers}`:
    `threeFactor_pow_sq`, `threeFactor_pow_cube`, `threeFactor_pow_succ`, `threeFactor_pow`,
    `threeFactor_pow_mulVec`, `threeFactor_aeval`, `threeFactor_aeval_mulVec`.
  - `\label{thm:resolvent}`,
    `\label{eq:reconstruct-shifted-solve}`:
    `reduced_resolvent`, `reduced_shifted_solve`.
  - `\label{ex:shifted-solve}`, `\label{eq:example-z}`: `worked_shifted_solve_ex`.
  - `\label{ex:shifted-solve-exercise}`: `worked_shifted_solve_exercise`.
  - `\label{prop:matrix-functions}`,
    `\label{eq:matrix-function-reduction}`:
    `threeFactor_spectralRadius_eq`, `summable_smul_pow_of_spectralRadius_lt`,
    `summable_shift_smul_pow_of_spectralRadius_lt`, `hasDerivAt_powerSeries_zero`,
    `powerSeries_diffQuot_eq_tsum`, `threeFactor_analytic_matrix_fun`,
    `threeFactor_analytic_matrix_fun_of_reduced`.
  - `\label{eq:phi1}`, `\label{ex:matrix-exponential}`:
    `phiSeries_one_scalar_eq`, `phiSeries_one_scalar_eq_tsum`, `exp_threeFactor_eq`,
    `exp_threeFactor_eq_real`, `threeFactor_mul_exp_eq`, `hasDerivAt_smul_phiSeries_one`,
    `hasDerivAt_exp_threeFactor`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Polynomial
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_00367

/-! ### Three-Step Matrix–Vector Application -/

section MatrixVectorApply

variable {m n R : Type*} [Fintype m] [Fintype n]

/-- Applying the three-factor product `A = T * S * W` to a vector `x` factors into three steps:
extraction `q = W *ᵥ x`, reduced action `r = S *ᵥ q`, and lifting `T *ᵥ r`. -/
theorem threeFactor_mulVec [Semiring R]
    (T : Matrix m n R) (S : Matrix n n R) (W : Matrix n m R) (x : m → R) :
    (T * S * W) *ᵥ x = T *ᵥ (S *ᵥ (W *ᵥ x)) := by
  simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]

end MatrixVectorApply

/-! ### Powers and Polynomials of Three-Factor Products -/

section PowersAndPolynomials

variable {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [DecidableEq n] in
/-- Direct verification of the reduced power identities at exponent `2`. -/
theorem threeFactor_pow_sq [Semiring R]
    (T : Matrix m n R) (S : Matrix n n R) (W : Matrix n m R) :
    (T * S * W) ^ 2 = T * S * ((W * T) * S) * W ∧
    (T * S * W) ^ 2 = T * (S * (W * T)) * S * W := by
  constructor <;> simp [pow_two, Matrix.mul_assoc]

/-- Direct verification of the reduced power identities at exponent `3`. -/
theorem threeFactor_pow_cube [Semiring R]
    (T : Matrix m n R) (S : Matrix n n R) (W : Matrix n m R) :
    (T * S * W) ^ 3 = T * S * ((W * T) * S) ^ 2 * W ∧
    (T * S * W) ^ 3 = T * (S * (W * T)) ^ 2 * S * W := by
  constructor <;> simp [pow_succ, Matrix.mul_assoc]

/-- **Powers through the reduced matrices** (successor form): for every `k : ℕ`,
`(T * S * W) ^ (k + 1) = T * S * ((W * T) * S) ^ k * W = T * (S * (W * T)) ^ k * S * W`. -/
theorem threeFactor_pow_succ [Semiring R]
    (T : Matrix m n R) (S : Matrix n n R) (W : Matrix n m R) (k : ℕ) :
    (T * S * W) ^ (k + 1) = T * S * ((W * T) * S) ^ k * W ∧
    (T * S * W) ^ (k + 1) = T * (S * (W * T)) ^ k * S * W := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    constructor
    · calc
        (T * S * W) ^ (k + 2) = (T * S * W) ^ (k + 1) * (T * S * W) := pow_succ _ _
        _ = (T * S * ((W * T) * S) ^ k * W) * (T * S * W) := by rw [ih.1]
        _ = T * S * (((W * T) * S) ^ k * ((W * T) * S)) * W := by simp [Matrix.mul_assoc]
        _ = T * S * ((W * T) * S) ^ (k + 1) * W := by rw [← pow_succ]
    · calc
        (T * S * W) ^ (k + 2) = (T * S * W) ^ (k + 1) * (T * S * W) := pow_succ _ _
        _ = (T * (S * (W * T)) ^ k * S * W) * (T * S * W) := by rw [ih.2]
        _ = T * ((S * (W * T)) ^ k * (S * (W * T))) * S * W := by simp [Matrix.mul_assoc]
        _ = T * (S * (W * T)) ^ (k + 1) * S * W := by rw [← pow_succ]

/-- **Powers through the reduced matrices**: for every integer `k ≥ 1`,
`(T * S * W) ^ k = T * S * ((W * T) * S) ^ (k - 1) * W = T * (S * (W * T)) ^ (k - 1) * S * W`. -/
theorem threeFactor_pow [Semiring R]
    (T : Matrix m n R) (S : Matrix n n R) (W : Matrix n m R) {k : ℕ} (hk : 1 ≤ k) :
    (T * S * W) ^ k = T * S * ((W * T) * S) ^ (k - 1) * W ∧
    (T * S * W) ^ k = T * (S * (W * T)) ^ (k - 1) * S * W := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa using threeFactor_pow_succ T S W j

/-- Vector form of the power reduction identity: for `k ≥ 1`, applying `(T * S * W) ^ k` to `x`
extracts `W *ᵥ x`, iterates `B = (W * T) * S` a total of `k - 1` times, and lifts via `T * S`. -/
theorem threeFactor_pow_mulVec [Semiring R]
    (T : Matrix m n R) (S : Matrix n n R) (W : Matrix n m R) {k : ℕ} (hk : 1 ≤ k) (x : m → R) :
    (T * S * W) ^ k *ᵥ x = T *ᵥ (S *ᵥ (((W * T) * S) ^ (k - 1) *ᵥ (W *ᵥ x))) := by
  rw [(threeFactor_pow T S W hk).1]
  simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Polynomial evaluation reduction: for any univariate polynomial `p` over a commutative ring `R`,
`p(T * S * W) = p(0) • 1 + T * S * (p.divX)((W * T) * S) * W`. -/
theorem threeFactor_aeval [CommRing R]
    (T : Matrix m n R) (S : Matrix n n R) (W : Matrix n m R) (p : R[X]) :
    Polynomial.aeval (T * S * W) p =
      p.coeff 0 • (1 : Matrix m m R) +
        T * S * Polynomial.aeval ((W * T) * S) p.divX * W := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, Polynomial.coeff_add, Polynomial.divX_add, add_smul,
      Matrix.mul_add, Matrix.add_mul, ihp, ihq]
    abel
  | monomial k a =>
    cases k with
    | zero =>
      simp [Polynomial.monomial_zero_left, Algebra.algebraMap_eq_smul_one]
    | succ k =>
      have hdiv : (Polynomial.monomial (k + 1) a).divX = Polynomial.monomial k a := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.divX_C_mul, Polynomial.divX_X_pow]
        simp [Polynomial.C_mul_X_pow_eq_monomial]
      have hcoeff : (Polynomial.monomial (k + 1) a).coeff 0 = 0 := by
        simp [Polynomial.coeff_monomial]
      rw [hdiv, hcoeff, zero_smul, zero_add]
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
        Matrix.one_mul, Matrix.mul_smul, (threeFactor_pow_succ T S W k).1]

/-- Vector form of polynomial evaluation through the reduced matrix `B = (W * T) * S`. -/
theorem threeFactor_aeval_mulVec [CommRing R]
    (T : Matrix m n R) (S : Matrix n n R) (W : Matrix n m R) (p : R[X]) (x : m → R) :
    Polynomial.aeval (T * S * W) p *ᵥ x =
      p.coeff 0 • x +
        T *ᵥ (S *ᵥ (Polynomial.aeval ((W * T) * S) p.divX *ᵥ (W *ᵥ x))) := by
  rw [threeFactor_aeval]
  simp [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

end PowersAndPolynomials

/-! ### Shifted Linear Systems and the Reduced Resolvent Formula -/

section ReducedResolvent

variable {m n 𝕜 : Type*} [Field 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Reduced resolvent formula**: if `μ ≠ 0` and `μ • 1 - (W * T) * S` is invertible, then
`μ • 1 - T * S * W` is also invertible and its inverse is
`μ⁻¹ • 1 + μ⁻¹ • (T * S * (μ • 1 - (W * T) * S)⁻¹ * W)`. -/
theorem reduced_resolvent
    (T : Matrix m n 𝕜) (S : Matrix n n 𝕜) (W : Matrix n m 𝕜)
    {μ : 𝕜} (hμ : μ ≠ 0) (hB : IsUnit (μ • (1 : Matrix n n 𝕜) - (W * T) * S)) :
    IsUnit (μ • (1 : Matrix m m 𝕜) - T * S * W) ∧
    (μ • (1 : Matrix m m 𝕜) - T * S * W)⁻¹ =
      μ⁻¹ • (1 : Matrix m m 𝕜) +
        μ⁻¹ • (T * S * (μ • (1 : Matrix n n 𝕜) - (W * T) * S)⁻¹ * W) := by
  let M : Matrix n n 𝕜 := μ • (1 : Matrix n n 𝕜) - (W * T) * S
  let R : Matrix m m 𝕜 := μ⁻¹ • (1 : Matrix m m 𝕜) + μ⁻¹ • (T * S * M⁻¹ * W)
  have hM_mul : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hB)
  have hright : (μ • (1 : Matrix m m 𝕜) - T * S * W) * R = 1 := by
    have hfactor : T * S * M⁻¹ * W - μ⁻¹ • (T * S * W * (T * S * M⁻¹ * W)) =
        μ⁻¹ • (T * S * W) := by
      have h1 : T * S * M⁻¹ * W = μ⁻¹ • (T * S * (μ • (1 : Matrix n n 𝕜)) * M⁻¹ * W) := by
        simp [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hμ]
      calc
        T * S * M⁻¹ * W - μ⁻¹ • (T * S * W * (T * S * M⁻¹ * W))
            = μ⁻¹ • (T * S * (μ • (1 : Matrix n n 𝕜)) * M⁻¹ * W) -
                μ⁻¹ • (T * S * ((W * T) * S) * M⁻¹ * W) := by
              rw [← h1]
              simp only [Matrix.mul_assoc]
        _ = μ⁻¹ • (T * S * (M * M⁻¹) * W) := by
              rw [← smul_sub]
              congr 1
              simp only [M, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = μ⁻¹ • (T * S * W) := by rw [hM_mul, Matrix.mul_one]
    calc
      (μ • (1 : Matrix m m 𝕜) - T * S * W) * R
          = (μ * μ⁻¹) • (1 : Matrix m m 𝕜) + (μ * μ⁻¹) • (T * S * M⁻¹ * W) -
              μ⁻¹ • (T * S * W) - μ⁻¹ • (T * S * W * (T * S * M⁻¹ * W)) := by
            simp only [R, Matrix.mul_add, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.one_mul, Matrix.mul_one, smul_sub, smul_smul, mul_comm μ⁻¹ μ]
            abel
      _ = 1 - μ⁻¹ • (T * S * W) +
            (T * S * M⁻¹ * W - μ⁻¹ • (T * S * W * (T * S * M⁻¹ * W))) := by
            rw [mul_inv_cancel₀ hμ, one_smul, one_smul]
            abel
      _ = 1 - μ⁻¹ • (T * S * W) + μ⁻¹ • (T * S * W) := by rw [hfactor]
      _ = 1 := sub_add_cancel _ _
  have hdet : (μ • (1 : Matrix m m 𝕜) - T * S * W).det ≠ 0 :=
    left_ne_zero_of_mul_eq_one (b := R.det) (by rw [← Matrix.det_mul, hright, Matrix.det_one])
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit, Matrix.inv_eq_right_inv hright⟩

/-- Three-step solution of the shifted system `(μ • 1 - T * S * W) *ᵥ x = b`: solving the reduced
system `(μ • 1 - (W * T) * S) *ᵥ z = W *ᵥ b` and reconstructing
`x = μ⁻¹ • b + μ⁻¹ • ((T * S) *ᵥ z)` produces the unique full-space solution. -/
theorem reduced_shifted_solve
    (T : Matrix m n 𝕜) (S : Matrix n n 𝕜) (W : Matrix n m 𝕜)
    {μ : 𝕜} (hμ : μ ≠ 0) (hB : IsUnit (μ • (1 : Matrix n n 𝕜) - (W * T) * S))
    (b : m → 𝕜) (z : n → 𝕜)
    (hz : (μ • (1 : Matrix n n 𝕜) - (W * T) * S) *ᵥ z = W *ᵥ b) :
    let x := μ⁻¹ • b + μ⁻¹ • ((T * S) *ᵥ z)
    (μ • (1 : Matrix m m 𝕜) - T * S * W) *ᵥ x = b ∧
    ∀ y : m → 𝕜, (μ • (1 : Matrix m m 𝕜) - T * S * W) *ᵥ y = b → y = x := by
  obtain ⟨hA_unit, hA_inv⟩ := reduced_resolvent T S W hμ hB
  let M : Matrix n n 𝕜 := μ • (1 : Matrix n n 𝕜) - (W * T) * S
  have hM_mul : M⁻¹ * M = 1 :=
    Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hB)
  have hz_eq : z = M⁻¹ *ᵥ (W *ᵥ b) := by
    calc
      z = (1 : Matrix n n 𝕜) *ᵥ z := (Matrix.one_mulVec z).symm
      _ = (M⁻¹ * M) *ᵥ z := by rw [hM_mul]
      _ = M⁻¹ *ᵥ (M *ᵥ z) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = M⁻¹ *ᵥ (W *ᵥ b) := by rw [hz]
  have hx_eq : μ⁻¹ • b + μ⁻¹ • ((T * S) *ᵥ z) =
      (μ • (1 : Matrix m m 𝕜) - T * S * W)⁻¹ *ᵥ b := by
    rw [hA_inv, hz_eq]
    simp [M, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hA_mul : (μ • (1 : Matrix m m 𝕜) - T * S * W) *
      (μ • (1 : Matrix m m 𝕜) - T * S * W)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA_unit)
  have hA_mul_left : (μ • (1 : Matrix m m 𝕜) - T * S * W)⁻¹ *
      (μ • (1 : Matrix m m 𝕜) - T * S * W) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA_unit)
  refine ⟨?_, ?_⟩
  · rw [hx_eq, Matrix.mulVec_mulVec, hA_mul, Matrix.one_mulVec]
  · intro y hy
    rw [hx_eq]
    calc
      y = (1 : Matrix m m 𝕜) *ᵥ y := (Matrix.one_mulVec y).symm
      _ = ((μ • (1 : Matrix m m 𝕜) - T * S * W)⁻¹ *
            (μ • (1 : Matrix m m 𝕜) - T * S * W)) *ᵥ y := by rw [hA_mul_left]
      _ = (μ • (1 : Matrix m m 𝕜) - T * S * W)⁻¹ *ᵥ b := by
            rw [← Matrix.mulVec_mulVec, hy]

end ReducedResolvent

/-! ### Worked Shifted Linear System Examples -/

section WorkedShiftedSolves

/-- Verification of the worked shifted solve with `μ = 1` and `b = (1, 2, 0)` through the
`2 × 2` reduced system `(1 - B) *ᵥ z = W *ᵥ b`, together with direct verification against
`workedA`. -/
theorem worked_shifted_solve_ex (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    let b : Fin 3 → 𝕜 := ![1, 2, 0]
    let z : Fin 2 → 𝕜 := ![1 / 3, 4 / 21]
    let x : Fin 3 → 𝕜 := ![1 / 3, 10 / 7, -26 / 21]
    workedW 𝕜 *ᵥ b = ![1, 2] ∧
    (1 : Matrix (Fin 2) (Fin 2) 𝕜) - workedB 𝕜 = Matrix.of ![![3, 0], ![2, 7]] ∧
    ((1 : Matrix (Fin 2) (Fin 2) 𝕜) - workedB 𝕜) *ᵥ z = workedW 𝕜 *ᵥ b ∧
    b + (workedT 𝕜 * workedS 𝕜) *ᵥ z = x ∧
    ((1 : Matrix (Fin 3) (Fin 3) 𝕜) - workedA 𝕜) *ᵥ x = b := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [workedW_def]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · rw [workedB_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · rw [workedB_def, workedW_def]
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three] <;> norm_num
  · rw [workedT_def, workedS_def]
    ext i; fin_cases i <;> simp <;> norm_num
  · rw [workedA_def]
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num

/-- Verification of the worked shifted solve with `μ = 2` and `b = (0, 1, 1)` through the
`2 × 2` reduced system `(2 • 1 - B) *ᵥ z = W *ᵥ b`, together with direct verification against
`workedA`. -/
theorem worked_shifted_solve_exercise (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    let b : Fin 3 → 𝕜 := ![0, 1, 1]
    let z : Fin 2 → 𝕜 := ![0, 1 / 4]
    let x : Fin 3 → 𝕜 := ![0, 1 / 8, 1 / 8]
    workedW 𝕜 *ᵥ b = ![0, 2] ∧
    (2 : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) - workedB 𝕜 = Matrix.of ![![4, 0], ![2, 8]] ∧
    ((2 : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) - workedB 𝕜) *ᵥ z = workedW 𝕜 *ᵥ b ∧
    (2 : 𝕜)⁻¹ • b + (2 : 𝕜)⁻¹ • ((workedT 𝕜 * workedS 𝕜) *ᵥ z) = x ∧
    ((2 : 𝕜) • (1 : Matrix (Fin 3) (Fin 3) 𝕜) - workedA 𝕜) *ᵥ x = b := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [workedW_def]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  · rw [workedB_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · rw [workedB_def, workedW_def]
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]; norm_num
  · rw [workedT_def, workedS_def]
    ext i; fin_cases i <;> simp <;> norm_num
  · rw [workedA_def]
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num

end WorkedShiftedSolves

/-! ### Spectral Radius Equality and Analytic Matrix Functions -/

section AnalyticMatrixFunctions

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Nonzero shifted invertibility equivalence for rectangular matrix products `X * Y` and `Y * X`:
for `μ ≠ 0`, `μ • 1 - X * Y` is invertible if and only if `μ • 1 - Y * X` is invertible. -/
theorem isUnit_smul_one_sub_mul_comm {𝕜 : Type*} [Field 𝕜]
    (X : Matrix m n 𝕜) (Y : Matrix n m 𝕜) {μ : 𝕜} (hμ : μ ≠ 0) :
    IsUnit (μ • (1 : Matrix m m 𝕜) - X * Y) ↔
      IsUnit (μ • (1 : Matrix n n 𝕜) - Y * X) := by
  constructor
  · intro h
    have h' := (reduced_resolvent Y (1 : Matrix m m 𝕜) X hμ (by simpa using h)).1
    simpa using h'
  · intro h
    have h' := (reduced_resolvent X (1 : Matrix n n 𝕜) Y hμ (by simpa using h)).1
    simpa using h'

private lemma spectralRadius_mul_le {p q : Type*} [Fintype p] [Fintype q]
    (U : Matrix p q ℂ) (V : Matrix q p ℂ) :
    spectralRadius ℂ (U * V) ≤ spectralRadius ℂ (V * U) := by
  classical
  rw [spectralRadius_eq_of_unital (U * V), spectralRadius_eq_of_unital (V * U)]
  refine iSup₂_le fun z hz ↦ ?_
  by_cases hz0 : z = 0
  · subst hz0
    simp
  · have hz' : z ∈ spectrum ℂ (V * U) := by
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hz ⊢
      exact (isUnit_smul_one_sub_mul_comm U V hz0).not.mp hz
    exact le_iSup₂_of_le z hz' le_rfl

omit [DecidableEq m] [DecidableEq n] in
/-- Rectangular matrix products `X * Y` and `Y * X` over `ℂ` have the exact same spectral radius. -/
theorem spectralRadius_mul_comm (X : Matrix m n ℂ) (Y : Matrix n m ℂ) :
    spectralRadius ℂ (X * Y) = spectralRadius ℂ (Y * X) :=
  le_antisymm (spectralRadius_mul_le X Y) (spectralRadius_mul_le Y X)

omit [DecidableEq m] [DecidableEq n] in
/-- Over any `RCLike` field `𝕜`, the complexifications of `A = T * S * W`, `B = (W * T) * S`, and
`C = S * (W * T)` all share the exact same spectral radius. -/
theorem threeFactor_spectralRadius_eq {𝕜 : Type*} [RCLike 𝕜]
    (T : Matrix m n 𝕜) (S : Matrix n n 𝕜) (W : Matrix n m 𝕜) :
    spectralRadius ℂ (T * S * W).toComplex =
      spectralRadius ℂ ((W * T) * S).toComplex ∧
    spectralRadius ℂ ((W * T) * S).toComplex =
      spectralRadius ℂ (S * (W * T)).toComplex := by
  constructor
  · calc
      spectralRadius ℂ (T * S * W).toComplex
          = spectralRadius ℂ ((T * S).toComplex * W.toComplex) := by
            rw [Matrix.toComplex_mul]
      _ = spectralRadius ℂ (W.toComplex * (T * S).toComplex) :=
            spectralRadius_mul_comm (T * S).toComplex W.toComplex
      _ = spectralRadius ℂ ((W * T) * S).toComplex := by
            simp [Matrix.toComplex_mul, Matrix.mul_assoc]
  · simp only [Matrix.toComplex_mul]
    exact spectralRadius_mul_comm (W.toComplex * T.toComplex) S.toComplex

private lemma toComplex_pow {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι 𝕜) (k : ℕ) : (A ^ k).toComplex = A.toComplex ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Matrix.toComplex_mul, ih, pow_succ]

private lemma l2_opNorm_pow_le {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι 𝕜) (k : ℕ) :
    open scoped Matrix.Norms.L2Operator in ‖A ^ k‖ ≤ ‖A‖ ^ k := by
  open scoped Matrix.Norms.L2Operator in
  cases k with
  | zero =>
    simpa using (Matrix.l2_opNorm_one_le (n := ι) (𝕜 := 𝕜))
  | succ k =>
    exact norm_pow_le' A (Nat.succ_pos k)

private lemma exists_gelfand_bound_of_spectralRadius_lt {ι 𝕜 : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι 𝕜) (a : ℕ → 𝕜)
    (hρ : spectralRadius ℂ A.toComplex < (FormalMultilinearSeries.ofScalars 𝕜 a).radius) :
    open scoped Matrix.Norms.L2Operator in
    ∃ r : ℝ≥0, ∃ C : ℝ, (0 : ℝ) < r ∧ Summable (fun k : ℕ ↦ ‖a k‖ * (r : ℝ) ^ k) ∧
      ∀ k : ℕ, ‖A ^ k‖ ≤ C * (r : ℝ) ^ k := by
  open scoped Matrix.Norms.L2Operator in
  rw [spectrum.spectralRadius_eq_gelfandRadius] at hρ
  obtain ⟨r, hr_gt, hr_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hρ
  have hr_pos : (0 : ℝ) < (r : ℝ) :=
    NNReal.coe_pos.mpr (ENNReal.coe_pos.mp (lt_of_le_of_lt bot_le hr_gt))
  have hgr : gelfandRadius A.toComplex < (r : ℝ) := by
    rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hr_pos] at hr_gt
  obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt A.toComplex hgr
  have hsum_r : Summable (fun k : ℕ ↦ ‖a k‖ * (r : ℝ) ^ k) := by
    simpa [FormalMultilinearSeries.ofScalars_norm] using
      (FormalMultilinearSeries.ofScalars 𝕜 a).summable_norm_mul_pow hr_lt
  refine ⟨r, C, hr_pos, hsum_r, fun k ↦ ?_⟩
  rw [← Matrix.l2_opNorm_toComplex, toComplex_pow]
  exact hC k

/-- If the convergence radius of the scalar power series `a : ℕ → 𝕜` strictly exceeds the spectral
radius of `A.toComplex`, then the matrix power series `∑ a_k • A ^ k` is summable. -/
theorem summable_smul_pow_of_spectralRadius_lt {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι 𝕜) (a : ℕ → 𝕜)
    (hρ : spectralRadius ℂ A.toComplex < (FormalMultilinearSeries.ofScalars 𝕜 a).radius) :
    Summable (fun k : ℕ ↦ a k • A ^ k) := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨r, C, _, hsum_r, hC⟩ := exists_gelfand_bound_of_spectralRadius_lt A a hρ
  refine Summable.of_norm_bounded (g := fun k ↦ C * (‖a k‖ * (r : ℝ) ^ k))
    (hsum_r.mul_left C) fun k ↦ ?_
  calc
    ‖a k • A ^ k‖ = ‖a k‖ * ‖A ^ k‖ := norm_smul _ _
    _ ≤ ‖a k‖ * (C * (r : ℝ) ^ k) := by gcongr; exact hC k
    _ = C * (‖a k‖ * (r : ℝ) ^ k) := by ring

/-- Under the same spectral-radius bound, the shifted matrix series `∑ a_{k+1} • B ^ k` is also
summable. -/
theorem summable_shift_smul_pow_of_spectralRadius_lt {ι 𝕜 : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] (B : Matrix ι ι 𝕜) (a : ℕ → 𝕜)
    (hρ : spectralRadius ℂ B.toComplex < (FormalMultilinearSeries.ofScalars 𝕜 a).radius) :
    Summable (fun k : ℕ ↦ a (k + 1) • B ^ k) := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨r, C, hr_pos, hsum_r, hC⟩ := exists_gelfand_bound_of_spectralRadius_lt B a hρ
  have hsum_shift : Summable (fun k : ℕ ↦ ‖a (k + 1)‖ * (r : ℝ) ^ (k + 1)) :=
    hsum_r.comp_injective Nat.succ_injective
  refine Summable.of_norm_bounded (g := fun k ↦ (C / (r : ℝ)) * (‖a (k + 1)‖ * (r : ℝ) ^ (k + 1)))
    (hsum_shift.mul_left (C / (r : ℝ))) fun k ↦ ?_
  calc
    ‖a (k + 1) • B ^ k‖ = ‖a (k + 1)‖ * ‖B ^ k‖ := norm_smul _ _
    _ ≤ ‖a (k + 1)‖ * (C * (r : ℝ) ^ k) := by gcongr; exact hC k
    _ = (C / (r : ℝ)) * (‖a (k + 1)‖ * (r : ℝ) ^ (k + 1)) := by
          rw [pow_succ]; field_simp [hr_pos.ne']

/-- A convergent scalar power series `f(z) = ∑ a_k * z ^ k` with positive radius of convergence is
differentiable at `0` with derivative `a 1`. -/
theorem hasDerivAt_powerSeries_zero {𝕜 : Type*} [RCLike 𝕜] (a : ℕ → 𝕜)
    (hR : 0 < (FormalMultilinearSeries.ofScalars 𝕜 a).radius) :
    HasDerivAt (fun z : 𝕜 ↦ ∑' k : ℕ, a k * z ^ k) (a 1) 0 := by
  let p := FormalMultilinearSeries.ofScalars 𝕜 a
  have hsum_eq : p.sum = fun z : 𝕜 ↦ ∑' k : ℕ, a k * z ^ k := by
    funext z
    simp [p, FormalMultilinearSeries.sum, mul_comm]
  have hfps : HasFPowerSeriesAt (fun z : 𝕜 ↦ ∑' k : ℕ, a k * z ^ k) p 0 := by
    rw [← hsum_eq]
    exact (p.hasFPowerSeriesOnBall hR).hasFPowerSeriesAt
  simpa [p, FormalMultilinearSeries.ofScalars_apply_eq] using hfps.hasDerivAt

/-- Scalar difference-quotient expansion: on the open disk of convergence of
`f(z) = ∑ a_k * z ^ k`, the function `g(z) = (f(z) - f(0)) / z` (extended by `f'(0) = a 1` at
`z = 0`) equals the shifted power series `∑ a_{k+1} * z ^ k`. -/
theorem powerSeries_diffQuot_eq_tsum {𝕜 : Type*} [RCLike 𝕜] (a : ℕ → 𝕜) {z : 𝕜}
    (hz : (‖z‖₊ : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars 𝕜 a).radius) :
    let f : 𝕜 → 𝕜 := fun w ↦ ∑' k : ℕ, a k * w ^ k
    deriv f 0 = a 1 ∧
    (if z = 0 then deriv f 0 else (f z - f 0) / z) = ∑' k : ℕ, a (k + 1) * z ^ k := by
  let f : 𝕜 → 𝕜 := fun w ↦ ∑' k : ℕ, a k * w ^ k
  have hR : 0 < (FormalMultilinearSeries.ofScalars 𝕜 a).radius :=
    lt_of_le_of_lt bot_le hz
  have hderiv : deriv f 0 = a 1 := (hasDerivAt_powerSeries_zero a hR).deriv
  refine ⟨hderiv, ?_⟩
  change (if z = 0 then deriv f 0 else (f z - f 0) / z) = ∑' k : ℕ, a (k + 1) * z ^ k
  split_ifs with hz0
  · subst hz0
    rw [hderiv]
    symm
    calc
      (∑' k : ℕ, a (k + 1) * (0 : 𝕜) ^ k) = a (0 + 1) * (0 : 𝕜) ^ 0 := by
        refine tsum_eq_single 0 fun k hk ↦ ?_
        simp [zero_pow hk]
      _ = a 1 := by simp
  · have hmem : z ∈ Metric.eball (0 : 𝕜) (FormalMultilinearSeries.ofScalars 𝕜 a).radius := by
      simpa [Metric.mem_eball, eDist_eq_eNorm_sub, eNorm_eq_nnNorm] using hz
    have hsum : Summable (fun k : ℕ ↦ a k * z ^ k) := by
      have hs := (FormalMultilinearSeries.ofScalars 𝕜 a).summable_norm_apply hmem
      have hs' : Summable (fun k : ℕ ↦ ‖a k * z ^ k‖) := by
        simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hs
      exact hs'.of_norm
    have hf0 : f 0 = a 0 := by
      calc
        f 0 = a 0 * (0 : 𝕜) ^ 0 := by
          refine tsum_eq_single 0 fun k hk ↦ ?_
          simp [zero_pow hk]
        _ = a 0 := by simp
    have hfz : f z = a 0 + (∑' k : ℕ, a (k + 1) * z ^ k) * z := by
      calc
        f z = a 0 * z ^ 0 + ∑' k : ℕ, a (k + 1) * z ^ (k + 1) := hsum.tsum_eq_zero_add
        _ = a 0 + ∑' k : ℕ, (a (k + 1) * z ^ k) * z := by
              simp [pow_succ, mul_assoc]
        _ = a 0 + (∑' k : ℕ, a (k + 1) * z ^ k) * z := by rw [tsum_mul_right]
    rw [hfz, hf0, add_sub_cancel_left, mul_div_cancel_right₀ _ hz0]

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
private lemma continuous_threeFactor_sandwich {𝕜 : Type*} [RCLike 𝕜]
    (T : Matrix m n 𝕜) (S : Matrix n n 𝕜) (W : Matrix n m 𝕜) :
    Continuous (fun M : Matrix n n 𝕜 ↦ T * S * M * W) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [Matrix.mul_apply]
  fun_prop

/-- **Analytic matrix functions**: if a power series `a : ℕ → 𝕜` has convergence radius strictly
exceeding the spectral radius of `A = T * S * W`, then both `∑ a_k • A ^ k` and
`∑ a_{k+1} • B ^ k` converge and satisfy `f(A) = a 0 • 1 + T * S * g(B) * W`. -/
theorem threeFactor_analytic_matrix_fun {𝕜 : Type*} [RCLike 𝕜]
    (T : Matrix m n 𝕜) (S : Matrix n n 𝕜) (W : Matrix n m 𝕜) (a : ℕ → 𝕜)
    (hρ : spectralRadius ℂ (T * S * W).toComplex <
      (FormalMultilinearSeries.ofScalars 𝕜 a).radius) :
    Summable (fun k : ℕ ↦ a k • (T * S * W) ^ k) ∧
    Summable (fun k : ℕ ↦ a (k + 1) • ((W * T) * S) ^ k) ∧
    ∑' k : ℕ, a k • (T * S * W) ^ k =
      a 0 • (1 : Matrix m m 𝕜) +
        T * S * (∑' k : ℕ, a (k + 1) • ((W * T) * S) ^ k) * W := by
  have hρB : spectralRadius ℂ ((W * T) * S).toComplex <
      (FormalMultilinearSeries.ofScalars 𝕜 a).radius := by
    rwa [← (threeFactor_spectralRadius_eq T S W).1]
  have hsumA := summable_smul_pow_of_spectralRadius_lt (T * S * W) a hρ
  have hsumB := summable_shift_smul_pow_of_spectralRadius_lt ((W * T) * S) a hρB
  refine ⟨hsumA, hsumB, ?_⟩
  let L : Matrix n n 𝕜 →+ Matrix m m 𝕜 :=
    { toFun := fun M ↦ T * S * M * W
      map_zero' := by simp
      map_add' := fun M₁ M₂ ↦ by simp [Matrix.mul_add, Matrix.add_mul] }
  have hL_sum : HasSum (fun k : ℕ ↦ a (k + 1) • (T * S * W) ^ (k + 1))
      (T * S * (∑' k : ℕ, a (k + 1) • ((W * T) * S) ^ k) * W) := by
    refine (hsumB.hasSum.map L (continuous_threeFactor_sandwich T S W)).congr_fun fun k ↦ ?_
    change a (k + 1) • (T * S * W) ^ (k + 1) = T * S * (a (k + 1) • ((W * T) * S) ^ k) * W
    rw [(threeFactor_pow_succ T S W k).1]
    simp [Matrix.mul_smul, Matrix.smul_mul]
  calc
    ∑' k : ℕ, a k • (T * S * W) ^ k
        = a 0 • (T * S * W) ^ 0 + ∑' k : ℕ, a (k + 1) • (T * S * W) ^ (k + 1) :=
          hsumA.tsum_eq_zero_add
    _ = a 0 • (1 : Matrix m m 𝕜) +
          T * S * (∑' k : ℕ, a (k + 1) • ((W * T) * S) ^ k) * W := by
          rw [pow_zero, hL_sum.tsum_eq]

/-- Equivalent form of `threeFactor_analytic_matrix_fun` stated with the spectral radius bound on
the reduced matrix `B = (W * T) * S`. -/
theorem threeFactor_analytic_matrix_fun_of_reduced {𝕜 : Type*} [RCLike 𝕜]
    (T : Matrix m n 𝕜) (S : Matrix n n 𝕜) (W : Matrix n m 𝕜) (a : ℕ → 𝕜)
    (hρ : spectralRadius ℂ ((W * T) * S).toComplex <
      (FormalMultilinearSeries.ofScalars 𝕜 a).radius) :
    Summable (fun k : ℕ ↦ a k • (T * S * W) ^ k) ∧
    Summable (fun k : ℕ ↦ a (k + 1) • ((W * T) * S) ^ k) ∧
    ∑' k : ℕ, a k • (T * S * W) ^ k =
      a 0 • (1 : Matrix m m 𝕜) +
        T * S * (∑' k : ℕ, a (k + 1) • ((W * T) * S) ^ k) * W :=
  threeFactor_analytic_matrix_fun T S W a (by rwa [(threeFactor_spectralRadius_eq T S W).1])

end AnalyticMatrixFunctions

/-! ### The `φ₁` Function and Matrix Exponential Reduction -/

section MatrixExponentialReduction

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Closed-form scalar evaluation of `NumericalAnalysis.phiSeries 1`:
`φ₁(z) = 1` at `z = 0` and `φ₁(z) = (exp z - 1) / z` for `z ≠ 0`. -/
theorem phiSeries_one_scalar_eq (z : 𝕜) :
    NumericalAnalysis.phiSeries 1 z =
      if z = 0 then 1 else (NormedSpace.exp z - 1) / z := by
  by_cases hz : z = 0
  · subst hz
    simp
  · rw [ite_eq_right (fun h ↦ absurd h hz), NumericalAnalysis.phiSeries_succ_eq_div 0 hz]
    simp

/-- Power-series representation of `NumericalAnalysis.phiSeries 1` over `𝕜`:
`φ₁(z) = ∑_{k=0}^∞ z ^ k / (k + 1)!`. -/
theorem phiSeries_one_scalar_eq_tsum (z : 𝕜) :
    NumericalAnalysis.phiSeries 1 z = ∑' k : ℕ, ((k + 1).factorial : 𝕜)⁻¹ * z ^ k := by
  simpa [smul_eq_mul] using NumericalAnalysis.phiSeries_eq_tsum 𝕜 1 z

private lemma hasSum_exp_matrix (M : Matrix n n 𝕜) :
    HasSum (fun k : ℕ ↦ (k.factorial : 𝕜)⁻¹ • M ^ k) (NormedSpace.exp M) := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := 𝕜) M
  simpa [NormedSpace.expSeries_apply_eq] using h

private lemma exp_eq_one_add_tsum (M : Matrix n n 𝕜) :
    NormedSpace.exp M = 1 + ∑' k : ℕ, ((k + 1).factorial : 𝕜)⁻¹ • M ^ (k + 1) := by
  have hexp := hasSum_exp_matrix M
  rw [hexp.tsum_eq.symm, hexp.summable.tsum_eq_zero_add]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]

/-- **Matrix exponential reduction**: for any scalar `t : 𝕜`,
`exp (t • (T * S * W)) =`
`1 + t • (T * S * NumericalAnalysis.phiSeries 1 (t • ((W * T) * S)) * W)`. -/
theorem exp_threeFactor_eq
    (T : Matrix m n 𝕜) (S : Matrix n n 𝕜) (W : Matrix n m 𝕜) (t : 𝕜) :
    NormedSpace.exp (t • (T * S * W)) =
      1 + t • (T * S * NumericalAnalysis.phiSeries 1 (t • ((W * T) * S)) * W) := by
  let L : Matrix n n 𝕜 →+ Matrix m m 𝕜 :=
    { toFun := fun M ↦ t • (T * S * M * W)
      map_zero' := by simp
      map_add' := fun M₁ M₂ ↦ by simp [Matrix.mul_add, Matrix.add_mul, smul_add] }
  have hL : HasSum (fun k : ℕ ↦ ((k + 1).factorial : 𝕜)⁻¹ • (t • (T * S * W)) ^ (k + 1))
      (t • (T * S * NumericalAnalysis.phiSeries 1 (t • ((W * T) * S)) * W)) := by
    have h0 := (NumericalAnalysis.hasSum_matrix_phiSeries 1 (t • ((W * T) * S))).map L
      ((continuous_threeFactor_sandwich T S W).const_smul t)
    refine h0.congr_fun fun k ↦ ?_
    change ((k + 1).factorial : 𝕜)⁻¹ • (t • (T * S * W)) ^ (k + 1) =
      t • (T * S * ((((k + 1).factorial : ℚ)⁻¹) • (t • ((W * T) * S)) ^ k) * W)
    rw [← inv_natCast_smul_eq 𝕜 ℚ, smul_pow, smul_pow, (threeFactor_pow_succ T S W k).1]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, pow_succ']
    congr 1; ring
  rw [exp_eq_one_add_tsum, hL.tsum_eq]

/-- Real-time specialization of `exp_threeFactor_eq`. -/
theorem exp_threeFactor_eq_real
    (T : Matrix m n 𝕜) (S : Matrix n n 𝕜) (W : Matrix n m 𝕜) (t : ℝ) :
    NormedSpace.exp ((t : 𝕜) • (T * S * W)) =
      1 + (t : 𝕜) • (T * S * NumericalAnalysis.phiSeries 1 ((t : 𝕜) • ((W * T) * S)) * W) :=
  exp_threeFactor_eq T S W (t : 𝕜)

/-- Algebraic intertwining identity for the matrix exponential of a three-factor product:
`(T * S * W) * exp (t • (T * S * W)) = T * S * exp (t • ((W * T) * S)) * W`. -/
theorem threeFactor_mul_exp_eq
    (T : Matrix m n 𝕜) (S : Matrix n n 𝕜) (W : Matrix n m 𝕜) (t : 𝕜) :
    (T * S * W) * NormedSpace.exp (t • (T * S * W)) =
      T * S * NormedSpace.exp (t • ((W * T) * S)) * W := by
  rw [exp_threeFactor_eq T S W t, Matrix.mul_add, Matrix.mul_one]
  have hterm :
      (T * S * W) * (t • (T * S * NumericalAnalysis.phiSeries 1 (t • ((W * T) * S)) * W)) =
        T * S * (NormedSpace.exp (t • ((W * T) * S)) - 1) * W := by
    calc
      (T * S * W) * (t • (T * S * NumericalAnalysis.phiSeries 1 (t • ((W * T) * S)) * W))
          = T * S * ((t • ((W * T) * S)) *
              NumericalAnalysis.phiSeries 1 (t • ((W * T) * S))) * W := by
            simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = T * S * (NormedSpace.exp (t • ((W * T) * S)) - 1) * W := by
            rw [NumericalAnalysis.matrix_mul_phiSeries_succ 0 (t • ((W * T) * S))]
            simp
  rw [hterm]
  simp [Matrix.mul_sub, Matrix.sub_mul]

/-- Termwise differentiation of the scaled matrix function
`s ↦ (s : 𝕜) • NumericalAnalysis.phiSeries 1 ((s : 𝕜) • B)` yields the matrix exponential
`exp ((t : 𝕜) • B)`. -/
theorem hasDerivAt_smul_phiSeries_one (B : Matrix n n 𝕜) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s : 𝕜) • NumericalAnalysis.phiSeries 1 ((s : 𝕜) • B))
      (NormedSpace.exp ((t : 𝕜) • B)) t := by
  let g : ℕ → ℝ → Matrix n n 𝕜 :=
    fun k s ↦ (s ^ (k + 1) / ((k + 1).factorial : ℝ)) • B ^ k
  let g' : ℕ → ℝ → Matrix n n 𝕜 :=
    fun k s ↦ (s ^ k / (k.factorial : ℝ)) • B ^ k
  let u : ℕ → ℝ := fun k ↦ ((|t| + 1) * ‖B‖) ^ k / (k.factorial : ℝ)
  have hterm_eq : ∀ (s : ℝ) (k : ℕ),
      g k s = (s : 𝕜) • (((k + 1).factorial : 𝕜)⁻¹ • ((s : 𝕜) • B) ^ k) := by
    intro s k
    simp only [g]
    rw [smul_pow, smul_smul, smul_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    congr 1
    push_cast
    rw [pow_succ', div_eq_inv_mul]
    ring
  have hhasSum_g : ∀ s : ℝ,
      HasSum (fun k : ℕ ↦ g k s) ((s : 𝕜) • NumericalAnalysis.phiSeries 1 ((s : 𝕜) • B)) := by
    intro s
    let L : Matrix n n 𝕜 →+ Matrix n n 𝕜 :=
      { toFun := fun M ↦ (s : 𝕜) • M
        map_zero' := smul_zero _
        map_add' := smul_add _ }
    have h0 := (NumericalAnalysis.hasSum_matrix_phiSeries 1 ((s : 𝕜) • B)).map L
      (continuous_id.const_smul (s : 𝕜))
    refine h0.congr_fun fun k ↦ ?_
    change g k s = (s : 𝕜) • ((((k + 1).factorial : ℚ)⁻¹) • ((s : 𝕜) • B) ^ k)
    rw [← inv_natCast_smul_eq 𝕜 ℚ]
    exact hterm_eq s k
  have hfun :
      (fun s : ℝ ↦ (s : 𝕜) • NumericalAnalysis.phiSeries 1 ((s : 𝕜) • B)) =
        fun s : ℝ ↦ ∑' k : ℕ, g k s := by
    funext s
    exact (hhasSum_g s).tsum_eq.symm
  have hderiv_val : ∑' k : ℕ, g' k t = NormedSpace.exp ((t : 𝕜) • B) := by
    have hcongr : (fun k : ℕ ↦ g' k t) =
        fun k : ℕ ↦ (k.factorial : 𝕜)⁻¹ • ((t : 𝕜) • B) ^ k := by
      funext k
      simp only [g']
      rw [smul_pow, smul_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      congr 1
      push_cast
      rw [div_eq_inv_mul, mul_comm]
    rw [hcongr]
    exact (hasSum_exp_matrix ((t : 𝕜) • B)).tsum_eq
  rw [hfun, ← hderiv_val]
  refine hasDerivAt_tsum_of_isPreconnected (u := u) (t := Metric.ball t 1) (y₀ := t)
    (Real.summable_pow_div_factorial _) Metric.isOpen_ball (convex_ball t 1).isPreconnected
    ?_ ?_ (Metric.mem_ball_self zero_lt_one) (hhasSum_g t).summable
    (Metric.mem_ball_self zero_lt_one)
  · intro k s _
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (k + 1) / ((k + 1).factorial : ℝ))
        (s ^ k / (k.factorial : ℝ)) s := by
      have h1 := (hasDerivAt_pow (k + 1) s).div_const ((k + 1).factorial : ℝ)
      refine h1.congr_deriv ?_
      rw [Nat.factorial_succ]
      push_cast
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hk1]
    simpa [g, g'] using hpow.smul_const (B ^ k)
  · intro k s hs
    have hs_abs : |s| ≤ |t| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hs
      have htri : |s| ≤ |s - t| + |t| := by
        simpa [sub_add_cancel] using abs_add_le (s - t) t
      linarith
    calc
      ‖g' k s‖ = ‖s ^ k / (k.factorial : ℝ)‖ * ‖B ^ k‖ := norm_smul _ _
      _ = |s| ^ k / (k.factorial : ℝ) * ‖B ^ k‖ := by
            rw [Real.norm_eq_abs, abs_div, abs_pow,
              abs_of_pos (by positivity : (0 : ℝ) < (k.factorial : ℝ))]
      _ ≤ (|t| + 1) ^ k / (k.factorial : ℝ) * ‖B‖ ^ k := by
            gcongr
            exact l2_opNorm_pow_le B k
      _ = u k := by
            simp only [u, mul_pow]
            ring

omit [DecidableEq n] in
/-- Direct differentiation of the reduced exponential formula
`exp (s • (T * S * W)) = 1 + s • (T * S * φ₁(s • ((W * T) * S)) * W)` verifies the matrix
differential equation `(d/dt) exp (t • A) = A * exp (t • A)`. -/
theorem hasDerivAt_exp_threeFactor
    (T : Matrix m n 𝕜) (S : Matrix n n 𝕜) (W : Matrix n m 𝕜) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : 𝕜) • (T * S * W)))
      ((T * S * W) * NormedSpace.exp ((t : 𝕜) • (T * S * W))) t := by
  classical
  let Φ : Matrix n n 𝕜 →L[ℝ] Matrix m m 𝕜 :=
    { toLinearMap :=
        { toFun := fun M ↦ T * S * M * W
          map_add' := fun M₁ M₂ ↦ by simp [Matrix.mul_add, Matrix.add_mul]
          map_smul' := fun r M ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }
      cont := continuous_threeFactor_sandwich T S W }
  have hfun : (fun s : ℝ ↦ NormedSpace.exp ((s : 𝕜) • (T * S * W))) =
      fun s : ℝ ↦ (1 : Matrix m m 𝕜) +
        Φ ((s : 𝕜) • NumericalAnalysis.phiSeries 1 ((s : 𝕜) • ((W * T) * S))) := by
    funext s
    rw [exp_threeFactor_eq_real T S W s]
    change 1 + (s : 𝕜) •
        (T * S * NumericalAnalysis.phiSeries 1 ((s : 𝕜) • ((W * T) * S)) * W) =
      1 + T * S * ((s : 𝕜) • NumericalAnalysis.phiSeries 1 ((s : 𝕜) • ((W * T) * S))) * W
    simp [Matrix.mul_smul, Matrix.smul_mul]
  rw [hfun]
  have hd : HasDerivAt
      (fun s : ℝ ↦ (1 : Matrix m m 𝕜) +
        Φ ((s : 𝕜) • NumericalAnalysis.phiSeries 1 ((s : 𝕜) • ((W * T) * S))))
      (0 + Φ (NormedSpace.exp ((t : 𝕜) • ((W * T) * S)))) t :=
    (hasDerivAt_const t (1 : Matrix m m 𝕜)).add
      (Φ.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_smul_phiSeries_one ((W * T) * S) t))
  refine hd.congr_deriv ?_
  rw [zero_add]
  exact (threeFactor_mul_exp_eq T S W (t : 𝕜)).symm

end MatrixExponentialReduction

end Papers.arxiv_2608_00367
