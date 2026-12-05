module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vedang M. Deshpande, Raktim Bhattacharya,
   "On Improved Statistical Accuracy of Low-Order Polynomial Chaos Approximations",
   arXiv:2606.07912 (v1), https://arxiv.org/abs/2606.07912. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Cholesky
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2606_07912.StiefelProcrustes

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Matrix.GramFactorization.Uniqueness

/-!
# Polynomial Chaos Moment Identities, Galerkin Projection, and Theorem 1

Establishes the foundational probability-space polynomial chaos expansion (PCE) moment identities,
the unconstrained Galerkin projection (`L²`-optimal) coefficient matrix and its uniqueness from the
Galerkin normal equations, positive semidefiniteness and Cholesky factorization of the target
covariance matrix, and the complete characterization of first- and second-moment-exact PCE
coefficient matrices via row-orthonormal Stiefel matrices.

## Main declarations

* `expectVec`, `secondMomentMatrix`, `covMatrix`, `covMatrix_eq_secondMoment_sub`,
  `posSemidef_covMatrix`, `exists_cholesky_covMatrix`: first two statistical moments and
  semidefinite covariance Cholesky factorization `covMatrix μ f = L * Lᵀ`.
* `pcEval`, `basisGramDiag`, `basisGramMatrix`, `reducedGramMatrix`, `reducedGramInvSqrt`,
  `pcCoeffMatrix`, `expectVec_pcEval`, `secondMomentMatrix_pcEval`: truncated PCE evaluation,
  diagonal basis second-moment matrices, and exact first- and second-moment formulas.
* `galerkinCrossMatrix`, `galerkinCoeff`, `galerkinCoeff_eq_mul_basisGramMatrix_inv`,
  `galerkin_normal_eq_iff`, `integral_error_mul_basis_galerkinCoeff`,
  `galerkinCoeff_unique_of_orth`, `l2ErrorSq_galerkinCoeff_le`: standard Galerkin projection,
  uniqueness from the Galerkin normal equations, and unconstrained `L²` optimality.
* `secondMomentExact_of_stiefel`, `secondMomentExact_minimal`,
  `exists_stiefel_of_secondMomentExact`: complete characterization (sufficiency and necessity for
  `n ≤ N`) of all PCE coefficient matrices matching the first two statistical moments.

## Source correspondence

Corresponds to `acc2026_v2.tex`, Section 2 (`\label{sec:conL2}`,
lines 78–204):
* Surrogate representation and basis orthogonality (`\eqn{pcF}`–`\eqn{gp:W}`): `pcEval`,
  `basisGramDiag`, `basisGramMatrix`, `reducedGramMatrix`, `reducedGramInvSqrt`, `pcCoeffMatrix`.
* Standard Galerkin projection (`\eqn{gp:errProj}`–`\eqn{pcAnalytical}`, line 204):
  `galerkinCrossMatrix`, `galerkinCoeff`, `galerkinCoeff_eq_mul_basisGramMatrix_inv`,
  `galerkin_normal_eq_iff`, `integral_error_mul_basis_galerkinCoeff`,
  `galerkinCoeff_unique_of_orth`, `l2ErrorSq_galerkinCoeff_le`.
* First- and second-moment identities (`\eqn{gp:meanFhat}`–`\eqn{gp:covFhat}`):
  `expectVec_pcEval`, `secondMomentMatrix_pcEval`.
* Covariance positive semidefiniteness and Cholesky factorization (`L L^T = Q`):
  `covMatrix_eq_secondMoment_sub`, `posSemidef_covMatrix`, `exists_cholesky_covMatrix`.
* Second-moment-exact PCE parameterization (`\label{thm:gp1}`, lines 146–203):
  `secondMomentExact_of_stiefel` (sufficiency), `secondMomentExact_minimal` (`N = n, U = I_n`),
  and `exists_stiefel_of_secondMomentExact` (converse for arbitrary `n ≤ N`, without requiring `L`
  invertible).

## Formalization Notes

None for the results in this module.
-/

public section

namespace Papers.arxiv_2606_07912

open Finset MeasureTheory ProbabilityTheory
open scoped Matrix InnerProductSpace

/-! ### 1. Statistical Moments and Cholesky Factorization -/

section Moments

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Mean vector `E[f]` of a vector-valued random variable `f : Ω → Fin n → ℝ` under `μ`. -/
noncomputable def expectVec (μ : Measure Ω) {n : ℕ} (f : Ω → Fin n → ℝ) : Fin n → ℝ :=
  fun k ↦ ∫ ω, f ω k ∂μ

/-- Definitional formula for `expectVec`. -/
theorem expectVec_def (μ : Measure Ω) {n : ℕ} (f : Ω → Fin n → ℝ) :
    expectVec μ f = fun k ↦ ∫ ω, f ω k ∂μ := by rfl

@[simp, grind =]
theorem expectVec_apply (μ : Measure Ω) {n : ℕ} (f : Ω → Fin n → ℝ) (k : Fin n) :
    expectVec μ f k = ∫ ω, f ω k ∂μ := by rfl

/-- Raw second-moment matrix `E[f fᵀ]` with `(k, l)` entry `∫ ω, f ω k * f ω l ∂μ`. -/
noncomputable def secondMomentMatrix (μ : Measure Ω) {n : ℕ} (f : Ω → Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k l ↦ ∫ ω, f ω k * f ω l ∂μ

/-- Definitional formula for `secondMomentMatrix`. -/
theorem secondMomentMatrix_def (μ : Measure Ω) {n : ℕ} (f : Ω → Fin n → ℝ) :
    secondMomentMatrix μ f = Matrix.of fun k l ↦ ∫ ω, f ω k * f ω l ∂μ := by rfl

@[simp, grind =]
theorem secondMomentMatrix_apply (μ : Measure Ω) {n : ℕ} (f : Ω → Fin n → ℝ)
    (k l : Fin n) :
    secondMomentMatrix μ f k l = ∫ ω, f ω k * f ω l ∂μ := by rfl

/-- Covariance matrix `Q = E[(f - E[f])(f - E[f])ᵀ]` of `f` under `μ`. -/
noncomputable def covMatrix (μ : Measure Ω) {n : ℕ} (f : Ω → Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k l ↦ ∫ ω, (f ω k - expectVec μ f k) * (f ω l - expectVec μ f l) ∂μ

/-- Definitional formula for `covMatrix`. -/
theorem covMatrix_def (μ : Measure Ω) {n : ℕ} (f : Ω → Fin n → ℝ) :
    covMatrix μ f =
      Matrix.of fun k l ↦ ∫ ω, (f ω k - expectVec μ f k) * (f ω l - expectVec μ f l) ∂μ := by rfl

@[simp, grind =]
theorem covMatrix_apply (μ : Measure Ω) {n : ℕ} (f : Ω → Fin n → ℝ) (k l : Fin n) :
    covMatrix μ f k l = ∫ ω, (f ω k - expectVec μ f k) * (f ω l - expectVec μ f l) ∂μ := by rfl

/-- Parallel-axis identity `covMatrix μ f = E[f fᵀ] - E[f] E[f]ᵀ` for square-integrable `f`. -/
theorem covMatrix_eq_secondMoment_sub (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    (f : Ω → Fin n → ℝ) (hf : ∀ k, MemLp (fun ω ↦ f ω k) 2 μ) :
    covMatrix μ f = secondMomentMatrix μ f - Matrix.vecMulVec (expectVec μ f) (expectVec μ f) := by
  ext k l
  rw [covMatrix_apply, Matrix.sub_apply, secondMomentMatrix_apply, Matrix.vecMulVec_apply]
  set mk := expectVec μ f k
  set ml := expectVec μ f l
  have hfk : Integrable (fun ω ↦ f ω k) μ := (hf k).integrable one_le_two
  have hfl : Integrable (fun ω ↦ f ω l) μ := (hf l).integrable one_le_two
  have hfkl : Integrable (fun ω ↦ f ω k * f ω l) μ := (hf k).integrable_mul (hf l)
  have hexp : (fun ω ↦ (f ω k - mk) * (f ω l - ml)) =
      fun ω ↦ (f ω k * f ω l - ml * f ω k) - (mk * f ω l - mk * ml) := by
    ext ω; ring
  have hsub1 : Integrable (fun ω ↦ f ω k * f ω l - ml * f ω k) μ :=
    hfkl.sub (hfk.const_mul ml)
  have hsub2 : Integrable (fun ω ↦ mk * f ω l - mk * ml) μ :=
    (hfl.const_mul mk).sub (integrable_const (mk * ml))
  rw [hexp, integral_sub hsub1 hsub2, integral_sub hfkl (hfk.const_mul ml),
    integral_sub (hfl.const_mul mk) (integrable_const (mk * ml)),
    integral_const_mul, integral_const_mul, integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  change (∫ ω, f ω k * f ω l ∂μ) - ml * mk - (mk * ml - mk * ml) =
    (∫ ω, f ω k * f ω l ∂μ) - mk * ml
  ring

/-- The covariance matrix `covMatrix μ f` is positive semidefinite for square-integrable `f`. -/
theorem posSemidef_covMatrix (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    (f : Ω → Fin n → ℝ) (hf : ∀ k, MemLp (fun ω ↦ f ω k) 2 μ) :
    (covMatrix μ f).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext k l
    simp only [Matrix.conjTranspose_apply, star_trivial, covMatrix_apply]
    exact integral_congr_ae (ae_of_all μ fun ω ↦ by ring)
  · have hint : ∀ k l : Fin n,
        Integrable (fun ω ↦ x k * ((f ω k - expectVec μ f k) *
          (f ω l - expectVec μ f l)) * x l) μ := fun k l ↦
      (((hf k).sub (memLp_const _)).integrable_mul
        ((hf l).sub (memLp_const _))).const_mul (x k) |>.mul_const (x l)
    have hsum : dotProduct x (covMatrix μ f *ᵥ x) =
        ∫ ω, (∑ k : Fin n, x k * (f ω k - expectVec μ f k)) ^ 2 ∂μ := by
      simp only [dotProduct, Matrix.mulVec, covMatrix_apply, Finset.mul_sum]
      have hstep : ∀ k l : Fin n,
          x k * ((∫ ω, (f ω k - expectVec μ f k) * (f ω l - expectVec μ f l) ∂μ) * x l) =
            ∫ ω, x k * ((f ω k - expectVec μ f k) * (f ω l - expectVec μ f l)) * x l ∂μ :=
        fun k l ↦ by
          rw [← integral_mul_const, ← integral_const_mul]
          exact congrArg (integral μ) (funext fun ω ↦ by ring)
      refine (Finset.sum_congr rfl fun k _ ↦
        (Finset.sum_congr rfl fun l _ ↦ hstep k l).trans
          (integral_finsetSum Finset.univ fun l _ ↦ hint k l).symm).trans ?_
      rw [← integral_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun l _ ↦ hint k l]
      refine congrArg (integral μ) (funext fun ω ↦ ?_)
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [star_trivial, hsum]
    exact integral_nonneg fun ω ↦ sq_nonneg _

/-- Existence of a lower-triangular Cholesky factor `L` with nonnegative diagonal entries
satisfying `covMatrix μ f = L * Lᵀ`. -/
theorem exists_cholesky_covMatrix (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    (f : Ω → Fin n → ℝ) (hf : ∀ k, MemLp (fun ω ↦ f ω k) 2 μ) :
    ∃ L : Matrix (Fin n) (Fin n) ℝ,
      L.IsLowerTriangular ∧ (∀ i, 0 ≤ L i i) ∧ covMatrix μ f = L * Lᵀ :=
  (posSemidef_covMatrix μ f hf).exists_isLowerTriangular_mul_transpose_self

end Moments

/-! ### 2. Truncated PCE Evaluation, Gram Matrices, and Galerkin Projection -/

section PCEAndGalerkin

/-- Combinatorial identity `(d + κ)! = binom(d + κ, κ) * d! * κ!` giving the number of
`d`-variate basis polynomials of total degree at most `κ` (`(N + 1) = (d + κ)! / (d! κ!)`). -/
theorem pceBasisCount_mul_factorial (d κ : ℕ) :
    Nat.choose (d + κ) κ * (Nat.factorial d * Nat.factorial κ) = Nat.factorial (d + κ) := by
  have h := Nat.add_choose_mul_factorial_mul_factorial d κ
  linarith

/-- Evaluates a truncated polynomial chaos expansion `f_hat(ω) = F *ᵥ Φ(ω)` with coefficient
matrix `F : Matrix (Fin n) (Fin (N + 1)) ℝ` and basis vector `i ↦ φ i ω`. -/
def pcEval {Ω : Type*} {n N : ℕ} (φ : Fin (N + 1) → Ω → ℝ)
    (F : Matrix (Fin n) (Fin (N + 1)) ℝ) (ω : Ω) : Fin n → ℝ :=
  F *ᵥ (fun i ↦ φ i ω)

/-- Definitional formula for `pcEval`. -/
theorem pcEval_def {Ω : Type*} {n N : ℕ} (φ : Fin (N + 1) → Ω → ℝ)
    (F : Matrix (Fin n) (Fin (N + 1)) ℝ) (ω : Ω) :
    pcEval φ F ω = F *ᵥ (fun i ↦ φ i ω) := by rfl

@[simp, grind =]
theorem pcEval_apply {Ω : Type*} {n N : ℕ} (φ : Fin (N + 1) → Ω → ℝ)
    (F : Matrix (Fin n) (Fin (N + 1)) ℝ) (ω : Ω) (k : Fin n) :
    pcEval φ F ω k = ∑ i : Fin (N + 1), F k i * φ i ω := by rfl

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Second moment `E[φ_i^2]` of the `i`-th basis polynomial under `μ`. -/
noncomputable def basisGramDiag (μ : Measure Ω) {N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (i : Fin (N + 1)) : ℝ :=
  ∫ ω, φ i ω ^ 2 ∂μ

/-- Definitional formula for `basisGramDiag`. -/
theorem basisGramDiag_def (μ : Measure Ω) {N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (i : Fin (N + 1)) :
    basisGramDiag μ φ i = ∫ ω, φ i ω ^ 2 ∂μ := by rfl

/-- Diagonal second-moment matrix `W = diag(E[φ_0^2], ..., E[φ_N^2])`. -/
noncomputable def basisGramMatrix (μ : Measure Ω) {N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal (basisGramDiag μ φ)

/-- Definitional formula for `basisGramMatrix`. -/
theorem basisGramMatrix_def (μ : Measure Ω) {N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) :
    basisGramMatrix μ φ = Matrix.diagonal (basisGramDiag μ φ) := by rfl

/-- When the basis `φ` is pairwise orthogonal under `μ`, its full Gram matrix
`E[Φ Φᵀ]` equals the diagonal matrix `W = basisGramMatrix μ φ`. -/
theorem integral_basis_mul_basis_eq_basisGramMatrix (μ : Measure Ω) {N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j → ∫ ω, φ i ω * φ j ω ∂μ = 0) :
    Matrix.of (fun i j : Fin (N + 1) ↦ ∫ ω, φ i ω * φ j ω ∂μ) = basisGramMatrix μ φ := by
  ext i j
  rw [Matrix.of_apply, basisGramMatrix_def, Matrix.diagonal_apply]
  split_ifs with hij
  · subst hij
    simp_rw [basisGramDiag_def, sq]
  · exact hφ_orth i j hij

/-- Reduced `N × N` diagonal second-moment matrix `W₁ = diag(E[φ_1^2], ..., E[φ_N^2])` for
the non-constant basis polynomials. -/
noncomputable def reducedGramMatrix (μ : Measure Ω) {N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun i : Fin N ↦ basisGramDiag μ φ i.succ)

/-- Definitional formula for `reducedGramMatrix`. -/
theorem reducedGramMatrix_def (μ : Measure Ω) {N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) :
    reducedGramMatrix μ φ = Matrix.diagonal (fun i : Fin N ↦ basisGramDiag μ φ i.succ) := by rfl

/-- Principal square root `W₁^{1/2}` of the reduced diagonal second-moment matrix. -/
noncomputable def reducedGramSqrt (μ : Measure Ω) {N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun i : Fin N ↦ Real.sqrt (basisGramDiag μ φ i.succ))

/-- Definitional formula for `reducedGramSqrt`. -/
theorem reducedGramSqrt_def (μ : Measure Ω) {N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) :
    reducedGramSqrt μ φ =
      Matrix.diagonal (fun i : Fin N ↦ Real.sqrt (basisGramDiag μ φ i.succ)) := by rfl

/-- Inverse square root `W₁^{-1/2}` of the reduced diagonal second-moment matrix. -/
noncomputable def reducedGramInvSqrt (μ : Measure Ω) {N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun i : Fin N ↦ (Real.sqrt (basisGramDiag μ φ i.succ))⁻¹)

/-- Definitional formula for `reducedGramInvSqrt`. -/
theorem reducedGramInvSqrt_def (μ : Measure Ω) {N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) :
    reducedGramInvSqrt μ φ =
      Matrix.diagonal (fun i : Fin N ↦ (Real.sqrt (basisGramDiag μ φ i.succ))⁻¹) := by rfl

/-- Assembles the partitioned PCE coefficient matrix `F = [f₀, F₁]` from the zero-order mean
column `f₀ : Fin n → ℝ` and higher-order block `F₁ : Matrix (Fin n) (Fin N) ℝ`. -/
def pcCoeffMatrix {n N : ℕ} (f₀ : Fin n → ℝ) (F₁ : Matrix (Fin n) (Fin N) ℝ) :
    Matrix (Fin n) (Fin (N + 1)) ℝ :=
  Matrix.of fun k j ↦ Fin.cases (f₀ k) (fun i ↦ F₁ k i) j

/-- Definitional formula for `pcCoeffMatrix`. -/
theorem pcCoeffMatrix_def {n N : ℕ} (f₀ : Fin n → ℝ) (F₁ : Matrix (Fin n) (Fin N) ℝ) :
    pcCoeffMatrix f₀ F₁ = Matrix.of fun k j ↦ Fin.cases (f₀ k) (fun i ↦ F₁ k i) j := by rfl

@[simp, grind =]
theorem pcCoeffMatrix_zero {n N : ℕ} (f₀ : Fin n → ℝ) (F₁ : Matrix (Fin n) (Fin N) ℝ)
    (k : Fin n) :
    pcCoeffMatrix f₀ F₁ k 0 = f₀ k := by rfl

@[simp, grind =]
theorem pcCoeffMatrix_succ {n N : ℕ} (f₀ : Fin n → ℝ) (F₁ : Matrix (Fin n) (Fin N) ℝ)
    (k : Fin n) (i : Fin N) :
    pcCoeffMatrix f₀ F₁ k i.succ = F₁ k i := by rfl

/-- Every `n × (N + 1)` matrix splits into its zero-th column and remaining `N` columns. -/
theorem eq_pcCoeffMatrix {n N : ℕ} (F : Matrix (Fin n) (Fin (N + 1)) ℝ) :
    F = pcCoeffMatrix (fun k ↦ F k 0) (Matrix.of fun k (i : Fin N) ↦ F k i.succ) := by
  ext k j
  induction j using Fin.cases with
  | zero => simp
  | succ i => simp

/-- Every coordinate of a truncated PCE surrogate lies in `L²(μ)` when each basis function does. -/
lemma memLp_pcEval (μ : Measure Ω) {n N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (hφ_lp : ∀ i, MemLp (φ i) 2 μ)
    (F : Matrix (Fin n) (Fin (N + 1)) ℝ) (k : Fin n) :
    MemLp (fun ω ↦ pcEval φ F ω k) 2 μ := by
  have hsum : ∀ s : Finset (Fin (N + 1)),
      MemLp (fun ω ↦ ∑ i ∈ s, F k i * φ i ω) 2 μ := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih =>
      simp_rw [Finset.sum_cons]
      exact ((hφ_lp i).const_mul (F k i)).add ih
  simpa only [pcEval_apply] using hsum Finset.univ

/-- `reducedGramSqrt μ φ` squares to `reducedGramMatrix μ φ`. -/
lemma reducedGramSqrt_mul_self (μ : Measure Ω) {N : ℕ} (φ : Fin (N + 1) → Ω → ℝ) :
    reducedGramSqrt μ φ * reducedGramSqrt μ φ = reducedGramMatrix μ φ := by
  ext i j
  rw [reducedGramSqrt, reducedGramMatrix, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
    Matrix.diagonal_apply]
  split_ifs with hij
  · subst hij
    exact Real.mul_self_sqrt (integral_nonneg fun ω ↦ sq_nonneg (φ i.succ ω))
  · rfl

/-- Left inverse identity `W₁^{-1/2} * W₁^{1/2} = 1` when `W₁` has positive diagonal entries. -/
lemma reducedGramInvSqrt_mul_sqrt (μ : Measure Ω) {N : ℕ} (φ : Fin (N + 1) → Ω → ℝ)
    (hW₁ : ∀ i : Fin N, 0 < basisGramDiag μ φ i.succ) :
    reducedGramInvSqrt μ φ * reducedGramSqrt μ φ = 1 := by
  ext i j
  rw [reducedGramInvSqrt, reducedGramSqrt, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
    Matrix.one_apply]
  split_ifs with hij
  · subst hij
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hW₁ i)).ne'
  · rfl

/-- Right inverse identity `W₁^{1/2} * W₁^{-1/2} = 1` when `W₁` has positive diagonal entries. -/
lemma reducedGramSqrt_mul_invSqrt (μ : Measure Ω) {N : ℕ} (φ : Fin (N + 1) → Ω → ℝ)
    (hW₁ : ∀ i : Fin N, 0 < basisGramDiag μ φ i.succ) :
    reducedGramSqrt μ φ * reducedGramInvSqrt μ φ = 1 := by
  ext i j
  rw [reducedGramSqrt, reducedGramInvSqrt, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
    Matrix.one_apply]
  split_ifs with hij
  · subst hij
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hW₁ i)).ne'
  · rfl

/-- Whitening identity `W₁^{-1/2} * W₁ * W₁^{-1/2} = 1` when `W₁` has positive diagonal entries. -/
lemma reducedGramInvSqrt_mul_gram_mul_invSqrt (μ : Measure Ω) {N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (hW₁ : ∀ i : Fin N, 0 < basisGramDiag μ φ i.succ) :
    reducedGramInvSqrt μ φ * reducedGramMatrix μ φ * reducedGramInvSqrt μ φ = 1 := by
  rw [← reducedGramSqrt_mul_self μ φ]
  calc
    reducedGramInvSqrt μ φ * (reducedGramSqrt μ φ * reducedGramSqrt μ φ) *
        reducedGramInvSqrt μ φ
        = (reducedGramInvSqrt μ φ * reducedGramSqrt μ φ) *
            (reducedGramSqrt μ φ * reducedGramInvSqrt μ φ) := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [reducedGramInvSqrt_mul_sqrt μ φ hW₁, reducedGramSqrt_mul_invSqrt μ φ hW₁,
            Matrix.one_mul]

/-- `reducedGramInvSqrt μ φ` squares to `(reducedGramMatrix μ φ)⁻¹`. -/
lemma reducedGramInvSqrt_mul_self (μ : Measure Ω) {N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (hW₁ : ∀ i : Fin N, 0 < basisGramDiag μ φ i.succ) :
    reducedGramInvSqrt μ φ * reducedGramInvSqrt μ φ = (reducedGramMatrix μ φ)⁻¹ := by
  symm
  refine Matrix.inv_eq_left_inv ?_
  calc
    (reducedGramInvSqrt μ φ * reducedGramInvSqrt μ φ) * reducedGramMatrix μ φ
        = reducedGramInvSqrt μ φ *
            (reducedGramInvSqrt μ φ * reducedGramMatrix μ φ * reducedGramInvSqrt μ φ) *
            reducedGramSqrt μ φ := by
          rw [← reducedGramSqrt_mul_self μ φ]
          simp only [Matrix.mul_assoc]
          rw [reducedGramInvSqrt_mul_sqrt μ φ hW₁, Matrix.mul_one]
    _ = 1 := by
          rw [reducedGramInvSqrt_mul_gram_mul_invSqrt μ φ hW₁, Matrix.mul_one,
            reducedGramInvSqrt_mul_sqrt μ φ hW₁]

/-- Exact mean of a truncated PCE surrogate `pcEval φ (pcCoeffMatrix f₀ F₁)`: when `φ 0 = 1`
and `φ` is orthogonal under `μ`, `E[F Φ] = f₀`. -/
theorem expectVec_pcEval (μ : Measure Ω) [IsProbabilityMeasure μ] {n N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1)
    (hφ_lp : ∀ i, MemLp (φ i) 2 μ)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j → ∫ ω, φ i ω * φ j ω ∂μ = 0)
    (f₀ : Fin n → ℝ) (F₁ : Matrix (Fin n) (Fin N) ℝ) :
    expectVec μ (pcEval φ (pcCoeffMatrix f₀ F₁)) = f₀ := by
  ext k
  rw [expectVec_apply]
  have hint : ∀ i : Fin (N + 1),
      Integrable (fun ω ↦ pcCoeffMatrix f₀ F₁ k i * φ i ω) μ :=
    fun i ↦ ((hφ_lp i).integrable one_le_two).const_mul _
  simp_rw [pcEval_apply]
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint i]
  rw [Finset.sum_eq_single (0 : Fin (N + 1))]
  · simp [hφ0, Measure.real]
  · intro i _ hi0
    rw [integral_const_mul]
    have h0i : (0 : Fin (N + 1)) ≠ i := hi0.symm
    have horth := hφ_orth 0 i h0i
    simp_rw [hφ0, one_mul] at horth
    rw [horth, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Exact second-moment matrix of a truncated PCE surrogate:
`secondMomentMatrix μ (pcEval φ F) = F * basisGramMatrix μ φ * Fᵀ`. -/
theorem secondMomentMatrix_pcEval (μ : Measure Ω) {n N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (hφ_lp : ∀ i, MemLp (φ i) 2 μ)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j → ∫ ω, φ i ω * φ j ω ∂μ = 0)
    (F : Matrix (Fin n) (Fin (N + 1)) ℝ) :
    secondMomentMatrix μ (pcEval φ F) = F * basisGramMatrix μ φ * Fᵀ := by
  ext k l
  rw [secondMomentMatrix_apply]
  have hint : ∀ i j : Fin (N + 1),
      Integrable (fun ω ↦ (F k i * F l j) * (φ i ω * φ j ω)) μ := fun i j ↦
    ((hφ_lp i).integrable_mul (hφ_lp j)).const_mul _
  have hrew : (fun ω ↦ pcEval φ F ω k * pcEval φ F ω l) =
      fun ω ↦ ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), (F k i * F l j) * (φ i ω * φ j ω) := by
    ext ω
    simp only [pcEval_apply, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hrew, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  have hinner : ∀ i : Fin (N + 1),
      (∫ ω, ∑ j : Fin (N + 1), (F k i * F l j) * (φ i ω * φ j ω) ∂μ) =
        F k i * basisGramDiag μ φ i * F l i := by
    intro i
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint i j]
    rw [Finset.sum_eq_single i]
    · rw [integral_const_mul, basisGramDiag_def]
      simp_rw [sq]
      ring
    · intro j _ hji
      rw [integral_const_mul, hφ_orth i j hji.symm, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  simp_rw [hinner]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [basisGramMatrix_def, Matrix.mul_diagonal, Matrix.transpose_apply]

/-- Block form of the surrogate second-moment matrix for `F = pcCoeffMatrix f₀ F₁` when `φ 0 = 1`:
`secondMomentMatrix μ (pcEval φ (pcCoeffMatrix f₀ F₁)) = f₀ f₀ᵀ + F₁ * W₁ * F₁ᵀ`. -/
theorem secondMomentMatrix_pcEval_block (μ : Measure Ω) [IsProbabilityMeasure μ] {n N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1) (hφ_lp : ∀ i, MemLp (φ i) 2 μ)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j → ∫ ω, φ i ω * φ j ω ∂μ = 0)
    (f₀ : Fin n → ℝ) (F₁ : Matrix (Fin n) (Fin N) ℝ) :
    secondMomentMatrix μ (pcEval φ (pcCoeffMatrix f₀ F₁)) =
      Matrix.vecMulVec f₀ f₀ + F₁ * reducedGramMatrix μ φ * F₁ᵀ := by
  rw [secondMomentMatrix_pcEval μ φ hφ_lp hφ_orth]
  ext k l
  rw [Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.mul_apply, Fin.sum_univ_succ]
  have h0 : (pcCoeffMatrix f₀ F₁ * basisGramMatrix μ φ) k 0 *
      (pcCoeffMatrix f₀ F₁)ᵀ 0 l = f₀ k * f₀ l := by
    rw [basisGramMatrix_def, Matrix.mul_diagonal, Matrix.transpose_apply, pcCoeffMatrix_zero,
      pcCoeffMatrix_zero]
    have hb0 : basisGramDiag μ φ 0 = 1 := by simp [basisGramDiag_def, hφ0, Measure.real]
    rw [hb0, mul_one]
  have htail : (∑ i : Fin N, (pcCoeffMatrix f₀ F₁ * basisGramMatrix μ φ) k i.succ *
      (pcCoeffMatrix f₀ F₁)ᵀ i.succ l) = (F₁ * reducedGramMatrix μ φ * F₁ᵀ) k l := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [basisGramMatrix_def, reducedGramMatrix_def, Matrix.mul_diagonal, Matrix.mul_diagonal,
      Matrix.transpose_apply, Matrix.transpose_apply, pcCoeffMatrix_succ, pcCoeffMatrix_succ]
  rw [h0, htail]

/-- Cross-moment matrix `R = E[f Φ₁ᵀ]` between `f` and the non-constant basis polynomials
`φ_1, ..., φ_N`. -/
noncomputable def galerkinCrossMatrix (μ : Measure Ω) {n N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (f : Ω → Fin n → ℝ) : Matrix (Fin n) (Fin N) ℝ :=
  Matrix.of fun k (i : Fin N) ↦ ∫ ω, f ω k * φ i.succ ω ∂μ

/-- Definitional formula for `galerkinCrossMatrix`. -/
theorem galerkinCrossMatrix_def (μ : Measure Ω) {n N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (f : Ω → Fin n → ℝ) :
    galerkinCrossMatrix μ φ f = Matrix.of fun k (i : Fin N) ↦ ∫ ω, f ω k * φ i.succ ω ∂μ := by rfl

@[simp, grind =]
theorem galerkinCrossMatrix_apply (μ : Measure Ω) {n N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (f : Ω → Fin n → ℝ) (k : Fin n) (i : Fin N) :
    galerkinCrossMatrix μ φ f k i = ∫ ω, f ω k * φ i.succ ω ∂μ := by rfl

/-- Standard Galerkin projection coefficient matrix `F_GP = [E[f], R W₁⁻¹]`. -/
noncomputable def galerkinCoeff (μ : Measure Ω) {n N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (f : Ω → Fin n → ℝ) : Matrix (Fin n) (Fin (N + 1)) ℝ :=
  pcCoeffMatrix (expectVec μ f) (galerkinCrossMatrix μ φ f * (reducedGramMatrix μ φ)⁻¹)

/-- Definitional formula for `galerkinCoeff`. -/
theorem galerkinCoeff_def (μ : Measure Ω) {n N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (f : Ω → Fin n → ℝ) :
    galerkinCoeff μ φ f =
      pcCoeffMatrix (expectVec μ f) (galerkinCrossMatrix μ φ f * (reducedGramMatrix μ φ)⁻¹) := by
  rfl

/-- Standard Galerkin projection recovers the exact first statistical moment `E[f]` for every
approximation order. -/
theorem expectVec_galerkinCoeff (μ : Measure Ω) [IsProbabilityMeasure μ] {n N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1) (hφ_lp : ∀ i, MemLp (φ i) 2 μ)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j → ∫ ω, φ i ω * φ j ω ∂μ = 0)
    (f : Ω → Fin n → ℝ) :
    expectVec μ (pcEval φ (galerkinCoeff μ φ f)) = expectVec μ f :=
  expectVec_pcEval μ φ hφ0 hφ_lp hφ_orth (expectVec μ f) _

/-- Left inverse identity `W₁⁻¹ * W₁ = 1` when `W₁` has positive diagonal entries. -/
lemma reducedGramMatrix_inv_mul (μ : Measure Ω) {N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (hW₁ : ∀ i : Fin N, 0 < basisGramDiag μ φ i.succ) :
    (reducedGramMatrix μ φ)⁻¹ * reducedGramMatrix μ φ = 1 := by
  have hunit : IsUnit (reducedGramMatrix μ φ).det := by
    rw [reducedGramMatrix_def, Matrix.det_diagonal]
    exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hW₁ i).ne')
  exact Matrix.nonsing_inv_mul _ hunit

/-- Right inverse identity `W₁ * W₁⁻¹ = 1` when `W₁` has positive diagonal entries. -/
lemma reducedGramMatrix_mul_inv (μ : Measure Ω) {N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (hW₁ : ∀ i : Fin N, 0 < basisGramDiag μ φ i.succ) :
    reducedGramMatrix μ φ * (reducedGramMatrix μ φ)⁻¹ = 1 := by
  have hunit : IsUnit (reducedGramMatrix μ φ).det := by
    rw [reducedGramMatrix_def, Matrix.det_diagonal]
    exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hW₁ i).ne')
  exact Matrix.mul_nonsing_inv _ hunit

/-- Full-Gram matrix representation `galerkinCoeff μ φ f = E[f Φᵀ] * W⁻¹` when `φ 0 = 1` and
`W₁` has positive diagonal entries. -/
theorem galerkinCoeff_eq_mul_basisGramMatrix_inv (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n N : ℕ} (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1)
    (hW₁ : ∀ i : Fin N, 0 < basisGramDiag μ φ i.succ)
    (f : Ω → Fin n → ℝ) :
    galerkinCoeff μ φ f =
      (Matrix.of fun k (j : Fin (N + 1)) ↦ ∫ ω, f ω k * φ j ω ∂μ) *
        (basisGramMatrix μ φ)⁻¹ := by
  have hb0 : basisGramDiag μ φ 0 = 1 := by
    simp [basisGramDiag_def, hφ0, Measure.real]
  have hpos_all : ∀ j : Fin (N + 1), 0 < basisGramDiag μ φ j := by
    intro j
    induction j using Fin.cases with
    | zero => rw [hb0]; exact one_pos
    | succ i => exact hW₁ i
  have hW_inv : (basisGramMatrix μ φ)⁻¹ =
      Matrix.diagonal (fun j : Fin (N + 1) ↦ (basisGramDiag μ φ j)⁻¹) := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    rw [basisGramMatrix_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij; exact inv_mul_cancel₀ (hpos_all i).ne'
    · rfl
  have hW₁_inv : (reducedGramMatrix μ φ)⁻¹ =
      Matrix.diagonal (fun i : Fin N ↦ (basisGramDiag μ φ i.succ)⁻¹) := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    rw [reducedGramMatrix_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply]
    split_ifs with hij
    · subst hij; exact inv_mul_cancel₀ (hW₁ i).ne'
    · rfl
  ext k j
  rw [hW_inv, Matrix.mul_diagonal, Matrix.of_apply, galerkinCoeff_def]
  induction j using Fin.cases with
  | zero =>
    simp [hb0, hφ0]
  | succ i =>
    rw [pcCoeffMatrix_succ, hW₁_inv, Matrix.mul_diagonal, galerkinCrossMatrix_apply]

/-- Galerkin orthogonality: for every output component `k` and basis index `j`, the residual
`f_k - (F_GP Φ)_k` is `L²(μ)`-orthogonal to `φ_j`. -/
theorem integral_error_mul_basis_galerkinCoeff (μ : Measure Ω) [IsProbabilityMeasure μ] {n N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1) (hφ_lp : ∀ i, MemLp (φ i) 2 μ)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j → ∫ ω, φ i ω * φ j ω ∂μ = 0)
    (hW₁ : ∀ i : Fin N, 0 < basisGramDiag μ φ i.succ)
    (f : Ω → Fin n → ℝ) (hf : ∀ k, MemLp (fun ω ↦ f ω k) 2 μ)
    (k : Fin n) (j : Fin (N + 1)) :
    ∫ ω, (f ω k - pcEval φ (galerkinCoeff μ φ f) ω k) * φ j ω ∂μ = 0 := by
  have hpc_lp := memLp_pcEval μ φ hφ_lp (galerkinCoeff μ φ f) k
  have hint1 : Integrable (fun ω ↦ f ω k * φ j ω) μ := (hf k).integrable_mul (hφ_lp j)
  have hint2 : Integrable (fun ω ↦ pcEval φ (galerkinCoeff μ φ f) ω k * φ j ω) μ :=
    hpc_lp.integrable_mul (hφ_lp j)
  simp_rw [sub_mul]
  rw [integral_sub hint1 hint2]
  have hint_sum : ∀ i : Fin (N + 1),
      Integrable (fun ω ↦ (galerkinCoeff μ φ f k i) * (φ i ω * φ j ω)) μ :=
    fun i ↦ ((hφ_lp i).integrable_mul (hφ_lp j)).const_mul _
  have hrew : (fun ω ↦ pcEval φ (galerkinCoeff μ φ f) ω k * φ j ω) =
      fun ω ↦ ∑ i : Fin (N + 1), (galerkinCoeff μ φ f k i) * (φ i ω * φ j ω) := by
    ext ω
    simp only [pcEval_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hrew, integral_finsetSum Finset.univ fun i _ ↦ hint_sum i]
  rw [Finset.sum_eq_single j]
  · rw [integral_const_mul]
    have hdiag : (∫ ω, φ j ω * φ j ω ∂μ) = basisGramDiag μ φ j := by
      simp_rw [basisGramDiag_def, sq]
    rw [hdiag]
    induction j using Fin.cases with
    | zero =>
      simp only [galerkinCoeff_def, pcCoeffMatrix_zero, expectVec_apply, hφ0, mul_one]
      have h0 : basisGramDiag μ φ 0 = 1 := by simp [basisGramDiag_def, hφ0, Measure.real]
      rw [h0, mul_one, sub_self]
    | succ m =>
      simp only [galerkinCoeff_def, pcCoeffMatrix_succ]
      have hinv : (galerkinCrossMatrix μ φ f * (reducedGramMatrix μ φ)⁻¹) k m *
          basisGramDiag μ φ m.succ = galerkinCrossMatrix μ φ f k m := by
        have hmul : (galerkinCrossMatrix μ φ f * (reducedGramMatrix μ φ)⁻¹ *
            reducedGramMatrix μ φ) k m = galerkinCrossMatrix μ φ f k m := by
          rw [Matrix.mul_assoc, reducedGramMatrix_inv_mul μ φ hW₁, Matrix.mul_one]
        rw [reducedGramMatrix_def, Matrix.mul_diagonal] at hmul
        exact hmul
      rw [hinv, galerkinCrossMatrix_apply, sub_self]
  · intro i _ hij
    rw [integral_const_mul, hφ_orth i j hij, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Compact Galerkin normal-equation characterization (`\eqn{gp:errProj}`): when `φ 0 = 1` and
`W₁` has positive diagonal entries, `E[f Φᵀ] - F W = 0` holds if and only if
`F = galerkinCoeff μ φ f`. -/
theorem galerkin_normal_eq_iff (μ : Measure Ω) [IsProbabilityMeasure μ] {n N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1)
    (hW₁ : ∀ i : Fin N, 0 < basisGramDiag μ φ i.succ)
    (f : Ω → Fin n → ℝ) (F : Matrix (Fin n) (Fin (N + 1)) ℝ) :
    (Matrix.of fun k (j : Fin (N + 1)) ↦ ∫ ω, f ω k * φ j ω ∂μ) - F * basisGramMatrix μ φ = 0 ↔
      F = galerkinCoeff μ φ f := by
  have hb0 : basisGramDiag μ φ 0 = 1 := by simp [basisGramDiag_def, hφ0, Measure.real]
  have hunit : IsUnit (basisGramMatrix μ φ).det := by
    rw [basisGramMatrix_def, Matrix.det_diagonal]
    refine IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
    induction j using Fin.cases with
    | zero => rw [hb0]; exact one_ne_zero
    | succ i => exact (hW₁ i).ne'
  rw [sub_eq_zero, galerkinCoeff_eq_mul_basisGramMatrix_inv μ φ hφ0 hW₁ f]
  constructor
  · intro h
    calc F = F * (basisGramMatrix μ φ * (basisGramMatrix μ φ)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
      _ = (F * basisGramMatrix μ φ) * (basisGramMatrix μ φ)⁻¹ := by rw [Matrix.mul_assoc]
      _ = (Matrix.of fun k (j : Fin (N + 1)) ↦ ∫ ω, f ω k * φ j ω ∂μ) *
            (basisGramMatrix μ φ)⁻¹ := by rw [← h]
  · intro h
    rw [h, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.mul_one]

/-- Uniqueness of the Galerkin projection solution: a coefficient matrix `F` satisfies the
componentwise residual orthogonality equations `E[(f_k - (F Φ)_k) φ_j] = 0` for all `k, j` if and
only if `F = galerkinCoeff μ φ f`. -/
theorem galerkinCoeff_unique_of_orth (μ : Measure Ω) [IsProbabilityMeasure μ] {n N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1) (hφ_lp : ∀ i, MemLp (φ i) 2 μ)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j → ∫ ω, φ i ω * φ j ω ∂μ = 0)
    (hW₁ : ∀ i : Fin N, 0 < basisGramDiag μ φ i.succ)
    (f : Ω → Fin n → ℝ) (hf : ∀ k, MemLp (fun ω ↦ f ω k) 2 μ)
    (F : Matrix (Fin n) (Fin (N + 1)) ℝ) :
    (∀ k j, ∫ ω, (f ω k - pcEval φ F ω k) * φ j ω ∂μ = 0) ↔ F = galerkinCoeff μ φ f := by
  constructor
  · intro horth
    rw [← galerkin_normal_eq_iff μ φ hφ0 hW₁ f F, sub_eq_zero]
    ext k j
    rw [Matrix.of_apply, basisGramMatrix_def, Matrix.mul_diagonal]
    have hpc_lp := memLp_pcEval μ φ hφ_lp F k
    have hint1 : Integrable (fun ω ↦ f ω k * φ j ω) μ := (hf k).integrable_mul (hφ_lp j)
    have hint2 : Integrable (fun ω ↦ pcEval φ F ω k * φ j ω) μ :=
      hpc_lp.integrable_mul (hφ_lp j)
    have hkj := horth k j
    simp_rw [sub_mul] at hkj
    rw [integral_sub hint1 hint2, sub_eq_zero] at hkj
    rw [hkj]
    have hint_sum : ∀ i : Fin (N + 1),
        Integrable (fun ω ↦ F k i * (φ i ω * φ j ω)) μ :=
      fun i ↦ ((hφ_lp i).integrable_mul (hφ_lp j)).const_mul _
    have hrew : (fun ω ↦ pcEval φ F ω k * φ j ω) =
        fun ω ↦ ∑ i : Fin (N + 1), F k i * (φ i ω * φ j ω) := by
      ext ω
      simp only [pcEval_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hrew, integral_finsetSum Finset.univ fun i _ ↦ hint_sum i, Finset.sum_eq_single j]
    · rw [integral_const_mul, basisGramDiag_def]
      simp_rw [sq]
    · intro i _ hij
      rw [integral_const_mul, hφ_orth i j hij, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rintro rfl k j
    exact integral_error_mul_basis_galerkinCoeff μ φ hφ0 hφ_lp hφ_orth hW₁ f hf k j

/-- Unconstrained `L²` optimality of `galerkinCoeff`: `galerkinCoeff μ φ f` minimizes the mean
squared error `E[‖f - F Φ‖_2^2]` over all `F : Matrix (Fin n) (Fin (N + 1)) ℝ`. -/
theorem l2ErrorSq_galerkinCoeff_le (μ : Measure Ω) [IsProbabilityMeasure μ] {n N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1) (hφ_lp : ∀ i, MemLp (φ i) 2 μ)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j → ∫ ω, φ i ω * φ j ω ∂μ = 0)
    (hW₁ : ∀ i : Fin N, 0 < basisGramDiag μ φ i.succ)
    (f : Ω → Fin n → ℝ) (hf : ∀ k, MemLp (fun ω ↦ f ω k) 2 μ)
    (F : Matrix (Fin n) (Fin (N + 1)) ℝ) :
    ∫ ω, ∑ k : Fin n, (f ω k - pcEval φ (galerkinCoeff μ φ f) ω k) ^ 2 ∂μ ≤
      ∫ ω, ∑ k : Fin n, (f ω k - pcEval φ F ω k) ^ 2 ∂μ := by
  let G := galerkinCoeff μ φ f
  have hcomp : ∀ k : Fin n,
      ∫ ω, (f ω k - pcEval φ G ω k) ^ 2 ∂μ ≤ ∫ ω, (f ω k - pcEval φ F ω k) ^ 2 ∂μ := by
    intro k
    have hg_lp := memLp_pcEval μ φ hφ_lp G k
    have hf_lp := memLp_pcEval μ φ hφ_lp F k
    have herr_lp : MemLp (fun ω ↦ f ω k - pcEval φ G ω k) 2 μ := (hf k).sub hg_lp
    have hdiff_lp : MemLp (fun ω ↦ pcEval φ G ω k - pcEval φ F ω k) 2 μ := hg_lp.sub hf_lp
    have horth_diff : ∫ ω, (f ω k - pcEval φ G ω k) * (pcEval φ G ω k - pcEval φ F ω k) ∂μ = 0 := by
      have hrew : (fun ω ↦ (f ω k - pcEval φ G ω k) * (pcEval φ G ω k - pcEval φ F ω k)) =
          fun ω ↦ ∑ j : Fin (N + 1), (G k j - F k j) * ((f ω k - pcEval φ G ω k) * φ j ω) := by
        ext ω
        simp only [pcEval_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hint_j : ∀ j : Fin (N + 1),
          Integrable (fun ω ↦ (G k j - F k j) * ((f ω k - pcEval φ G ω k) * φ j ω)) μ :=
        fun j ↦ (herr_lp.integrable_mul (hφ_lp j)).const_mul (G k j - F k j)
      rw [hrew, integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [integral_const_mul,
        integral_error_mul_basis_galerkinCoeff μ φ hφ0 hφ_lp hφ_orth hW₁ f hf k j, mul_zero]
    have hint_e2 : Integrable (fun ω ↦ (f ω k - pcEval φ G ω k) ^ 2) μ := by
      simp_rw [sq]; exact herr_lp.integrable_mul herr_lp
    have hint_d2 : Integrable (fun ω ↦ (pcEval φ G ω k - pcEval φ F ω k) ^ 2) μ := by
      simp_rw [sq]; exact hdiff_lp.integrable_mul hdiff_lp
    have hint_cross :
        Integrable (fun ω ↦ 2 * ((f ω k - pcEval φ G ω k) * (pcEval φ G ω k - pcEval φ F ω k))) μ :=
      (herr_lp.integrable_mul hdiff_lp).const_mul 2
    have hadd_int :
        (∫ ω, ((f ω k - pcEval φ G ω k) ^ 2 + (pcEval φ G ω k - pcEval φ F ω k) ^ 2) +
          2 * ((f ω k - pcEval φ G ω k) * (pcEval φ G ω k - pcEval φ F ω k)) ∂μ) =
        ∫ ω, (f ω k - pcEval φ G ω k) ^ 2 ∂μ +
          ∫ ω, (pcEval φ G ω k - pcEval φ F ω k) ^ 2 ∂μ := by
      have h1 := integral_add (hint_e2.add hint_d2) hint_cross
      have h2 := integral_add hint_e2 hint_d2
      dsimp only [Pi.add_apply] at h1 h2
      rw [h1, h2, integral_const_mul, horth_diff, mul_zero, add_zero]
    have hpyth_eq :
        (∫ ω, (f ω k - pcEval φ F ω k) ^ 2 ∂μ) =
          ∫ ω, ((f ω k - pcEval φ G ω k) ^ 2 + (pcEval φ G ω k - pcEval φ F ω k) ^ 2) +
            2 * ((f ω k - pcEval φ G ω k) * (pcEval φ G ω k - pcEval φ F ω k)) ∂μ :=
      congrArg (integral μ) (funext fun ω ↦ by ring)
    rw [hpyth_eq, hadd_int]
    exact le_add_of_nonneg_right (integral_nonneg fun ω ↦ sq_nonneg _)
  have hintG : ∀ k : Fin n, Integrable (fun ω ↦ (f ω k - pcEval φ G ω k) ^ 2) μ := fun k ↦ by
    have hl : MemLp (fun ω ↦ f ω k - pcEval φ G ω k) 2 μ := (hf k).sub (memLp_pcEval μ φ hφ_lp G k)
    simp_rw [sq]; exact hl.integrable_mul hl
  have hintF : ∀ k : Fin n, Integrable (fun ω ↦ (f ω k - pcEval φ F ω k) ^ 2) μ := fun k ↦ by
    have hl : MemLp (fun ω ↦ f ω k - pcEval φ F ω k) 2 μ := (hf k).sub (memLp_pcEval μ φ hφ_lp F k)
    simp_rw [sq]; exact hl.integrable_mul hl
  rw [integral_finsetSum Finset.univ fun k _ ↦ hintG k,
    integral_finsetSum Finset.univ fun k _ ↦ hintF k]
  exact Finset.sum_le_sum fun k _ ↦ hcomp k

/-! ### 3. Complete Characterization of First- and Second-Moment-Exact PCEs -/

/-- **Sufficiency of Stiefel parameterization**: given `L` with `L * Lᵀ = covMatrix μ f` and any
`U : Matrix (Fin n) (Fin N) ℝ` satisfying `U * Uᵀ = 1`, the coefficient matrix
`F = [E[f], L U W₁^{-1/2}]` reproduces both the exact first and second statistical moments of
`f`. -/
theorem secondMomentExact_of_stiefel (μ : Measure Ω) [IsProbabilityMeasure μ] {n N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1) (hφ_lp : ∀ i, MemLp (φ i) 2 μ)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j → ∫ ω, φ i ω * φ j ω ∂μ = 0)
    (hW₁ : ∀ i : Fin N, 0 < basisGramDiag μ φ i.succ)
    (f : Ω → Fin n → ℝ) (hf : ∀ k, MemLp (fun ω ↦ f ω k) 2 μ)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L * Lᵀ = covMatrix μ f)
    {U : Matrix (Fin n) (Fin N) ℝ} (hU : U * Uᵀ = 1) :
    let F := pcCoeffMatrix (expectVec μ f) (L * U * reducedGramInvSqrt μ φ)
    expectVec μ (pcEval φ F) = expectVec μ f ∧
      secondMomentMatrix μ (pcEval φ F) = secondMomentMatrix μ f := by
  refine ⟨expectVec_pcEval μ φ hφ0 hφ_lp hφ_orth _ _, ?_⟩
  rw [secondMomentMatrix_pcEval_block μ φ hφ0 hφ_lp hφ_orth]
  have hW_id := reducedGramInvSqrt_mul_gram_mul_invSqrt μ φ hW₁
  have hsymm : (reducedGramInvSqrt μ φ)ᵀ = reducedGramInvSqrt μ φ := by
    simp [reducedGramInvSqrt_def]
  have hterm : (L * U * reducedGramInvSqrt μ φ) * reducedGramMatrix μ φ *
      (L * U * reducedGramInvSqrt μ φ)ᵀ = L * Lᵀ := by
    calc
      (L * U * reducedGramInvSqrt μ φ) * reducedGramMatrix μ φ *
          (L * U * reducedGramInvSqrt μ φ)ᵀ
          = L * U * (reducedGramInvSqrt μ φ * reducedGramMatrix μ φ *
              reducedGramInvSqrt μ φ) * Uᵀ * Lᵀ := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul, hsymm]
            simp only [Matrix.mul_assoc]
      _ = L * (U * Uᵀ) * Lᵀ := by
            rw [hW_id, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = L * Lᵀ := by rw [hU, Matrix.mul_one]
  rw [hterm, hL, covMatrix_eq_secondMoment_sub μ f hf]
  abel

/-- **Minimal square case (`N = n, U = I_n`)**: `F = [E[f], L W₁^{-1/2}]` reproduces the exact
first and second statistical moments of `f`. -/
theorem secondMomentExact_minimal (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    (φ : Fin (n + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1) (hφ_lp : ∀ i, MemLp (φ i) 2 μ)
    (hφ_orth : ∀ i j : Fin (n + 1), i ≠ j → ∫ ω, φ i ω * φ j ω ∂μ = 0)
    (hW₁ : ∀ i : Fin n, 0 < basisGramDiag μ φ i.succ)
    (f : Ω → Fin n → ℝ) (hf : ∀ k, MemLp (fun ω ↦ f ω k) 2 μ)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L * Lᵀ = covMatrix μ f) :
    let F := pcCoeffMatrix (expectVec μ f) (L * reducedGramInvSqrt μ φ)
    expectVec μ (pcEval φ F) = expectVec μ f ∧
      secondMomentMatrix μ (pcEval φ F) = secondMomentMatrix μ f := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) * (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
    simp
  simpa only [Matrix.mul_one] using
    secondMomentExact_of_stiefel μ φ hφ0 hφ_lp hφ_orth hW₁ f hf hL h1

/-- **Necessity of Stiefel parameterization**: whenever `n ≤ N`, any PCE coefficient matrix `F`
matching both the first and second statistical moments of `f` factors as
`F = [E[f], L U W₁^{-1/2}]` for some `U : Matrix (Fin n) (Fin N) ℝ` with `U * Uᵀ = 1`. -/
theorem exists_stiefel_of_secondMomentExact (μ : Measure Ω) [IsProbabilityMeasure μ] {n N : ℕ}
    (hnN : n ≤ N) (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1)
    (hφ_lp : ∀ i, MemLp (φ i) 2 μ)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j → ∫ ω, φ i ω * φ j ω ∂μ = 0)
    (hW₁ : ∀ i : Fin N, 0 < basisGramDiag μ φ i.succ)
    (f : Ω → Fin n → ℝ) (hf : ∀ k, MemLp (fun ω ↦ f ω k) 2 μ)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L * Lᵀ = covMatrix μ f)
    (F : Matrix (Fin n) (Fin (N + 1)) ℝ)
    (hmean : expectVec μ (pcEval φ F) = expectVec μ f)
    (hsec : secondMomentMatrix μ (pcEval φ F) = secondMomentMatrix μ f) :
    ∃ U : Matrix (Fin n) (Fin N) ℝ, U * Uᵀ = 1 ∧
      F = pcCoeffMatrix (expectVec μ f) (L * U * reducedGramInvSqrt μ φ) := by
  let f₀ : Fin n → ℝ := fun k ↦ F k 0
  let F₁ : Matrix (Fin n) (Fin N) ℝ := Matrix.of fun k (i : Fin N) ↦ F k i.succ
  have hF_split : F = pcCoeffMatrix f₀ F₁ := eq_pcCoeffMatrix F
  have hf₀ : f₀ = expectVec μ f :=
    (expectVec_pcEval μ φ hφ0 hφ_lp hφ_orth f₀ F₁).symm.trans (hF_split ▸ hmean)
  rw [hF_split, hf₀] at hsec
  rw [secondMomentMatrix_pcEval_block μ φ hφ0 hφ_lp hφ_orth] at hsec
  have hF₁W : F₁ * reducedGramMatrix μ φ * F₁ᵀ = L * Lᵀ := by
    have hsub := covMatrix_eq_secondMoment_sub μ f hf
    rw [← hsec, add_sub_cancel_left] at hsub
    exact hsub.symm.trans hL.symm
  let W₁sqrt := reducedGramSqrt μ φ
  let B : Matrix (Fin n) (Fin N) ℝ := F₁ * W₁sqrt
  have hBBt : B * Bᵀ = L * Lᵀ := by
    have hsymm : W₁sqrtᵀ = W₁sqrt := by simp [W₁sqrt, reducedGramSqrt]
    calc
      B * Bᵀ = F₁ * (W₁sqrt * W₁sqrt) * F₁ᵀ := by
        simp only [B, Matrix.transpose_mul, hsymm, Matrix.mul_assoc]
      _ = F₁ * reducedGramMatrix μ φ * F₁ᵀ := by rw [reducedGramSqrt_mul_self]
      _ = L * Lᵀ := hF₁W
  let Lpad : Matrix (Fin n) (Fin N) ℝ := L * stiefelTruncMatrix n N
  have hgram : (Lpadᵀ)ᴴ * Lpadᵀ = (Bᵀ)ᴴ * Bᵀ := by
    simp only [Lpad, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    calc
      L * stiefelTruncMatrix n N * (L * stiefelTruncMatrix n N)ᵀ
          = L * (stiefelTruncMatrix n N * (stiefelTruncMatrix n N)ᵀ) * Lᵀ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = L * Lᵀ := by rw [stiefelTruncMatrix_mul_transpose hnN, Matrix.mul_one]
      _ = B * Bᵀ := hBBt.symm
  obtain ⟨Q, hQ_eq⟩ := TauCeti.conjTranspose_mul_self_eq_iff_exists_unitary_mul.mp hgram
  have hQ_orth : (Q : Matrix (Fin N) (Fin N) ℝ)ᵀ * (Q : Matrix (Fin N) (Fin N) ℝ) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp Q.property
  let U : Matrix (Fin n) (Fin N) ℝ := stiefelTruncMatrix n N * (Q : Matrix (Fin N) (Fin N) ℝ)ᵀ
  have hU_orth : U * Uᵀ = 1 := by
    calc
      U * Uᵀ = stiefelTruncMatrix n N *
          ((Q : Matrix (Fin N) (Fin N) ℝ)ᵀ * (Q : Matrix (Fin N) (Fin N) ℝ)) *
          (stiefelTruncMatrix n N)ᵀ := by
        simp only [U, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = stiefelTruncMatrix n N * (stiefelTruncMatrix n N)ᵀ := by
        rw [hQ_orth, Matrix.mul_one]
      _ = 1 := stiefelTruncMatrix_mul_transpose hnN
  have hLU : L * U = B := by
    have htr := congrArg Matrix.transpose hQ_eq
    simpa only [U, Lpad, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using
      htr.symm
  refine ⟨U, hU_orth, ?_⟩
  rw [hF_split, hf₀]
  congr 1
  calc
    F₁ = F₁ * (W₁sqrt * reducedGramInvSqrt μ φ) := by
      rw [reducedGramSqrt_mul_invSqrt μ φ hW₁, Matrix.mul_one]
    _ = B * reducedGramInvSqrt μ φ := by rw [Matrix.mul_assoc]
    _ = L * U * reducedGramInvSqrt μ φ := by rw [hLU]

end PCEAndGalerkin

end Papers.arxiv_2606_07912
