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

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2606_07912.Collocation

/-!
# Constrained `l₂`-Optimal Polynomial Chaos Expansions

Formalizes standard unconstrained least-squares (LS) polynomial chaos regression (including
uniqueness of the normal-equation minimizer and sample-count necessity `N + 1 ≤ N_p`) and
first- and second-moment-constrained `l₂`-optimal polynomial chaos regression over finite sample
grids (including direct specializations to finite weighted quadrature reference measures on
separate quadrature and regression grids).

## Main declarations

* `empiricalL2ErrorSq`, `lsDesignMatrix`, `lsCrossMatrix`, `lsGramMatrix`, `lsCoeff`,
  `rank_lsGramMatrix_le`, `sample_count_le_of_isUnit_lsGramMatrix`, `posSemidef_lsGramMatrix`,
  `lsCoeff_mul_lsGramMatrix`, `lsCoeff_normal_eq_iff`, `empiricalL2ErrorSq_lsCoeff_excess`,
  `empiricalL2ErrorSq_lsCoeff_le`, `empiricalL2ErrorSq_eq_lsCoeff_iff`:
  standard unconstrained least-squares PCE estimator, rank-based sample-count necessity
  `N + 1 ≤ N_p`, exact quadratic excess trace identity, and global uniqueness and `l₂` optimality.
* `empiricalE0`, `empiricalE1`, `empiricalE2`, `empiricalL2ErrorSq_pcCoeffMatrix_eq_trace`,
  `unconstrainedF1`, `empiricalL2ErrorSq_unconstrainedF1_excess`,
  `empiricalL2ErrorSq_unconstrainedF1_le`:
  centered empirical residual matrices, trace cost decomposition for mean-exact PCEs, and
  unconstrained higher-order block minimizer.
* `paperConstrainedLittleL2Target`, `paperConstrainedLittleL2Stiefel`,
  `paperConstrainedLittleL2Coeff`, `constrainedLittleL2Stiefel`, `constrainedLittleL2Coeff`,
  `paperConstrainedLittleL2Coeff_momentExact`, `constrainedLittleL2Coeff_momentExact`,
  `empiricalL2ErrorSq_stiefel_of_proportional`,
  `constrainedLittleL2Coeff_optimal_of_proportional`,
  `paperConstrainedLittleL2Coeff_optimal_of_proportional_iso`,
  `paperConstrainedLittleL2Coeff_optimal_scalar_of_proportional`,
  `constrainedLittleL2Coeff_momentExact_quadrature`,
  `constrainedLittleL2Coeff_optimal_of_proportional_quadrature`,
  `paperConstrainedLittleL2Coeff_momentExact_quadrature`,
  `paperConstrainedLittleL2Coeff_optimal_of_proportional_iso_quadrature`,
  `paperConstrainedLittleL2Coeff_optimal_scalar_of_proportional_quadrature`:
  both the source formula (under nonsingular `L` and `E₂`) and the general inverse-free
  transpose-based Stiefel solver, first- and second-moment exactness on arbitrary grids for `n ≤ N`,
  global constrained `l₂` optimality under proportional empirical Gram design `E₂ = c • W₁`, and
  explicit specializations to discrete quadrature reference measures (`quadratureMeasure G_quad w`)
  paired with an arbitrary regression grid `grid`.

## Source correspondence

Corresponds to `acc2026_v2.tex` (`arXiv:2606.07912v1`), Section 3
(`\label{sec:conl2}`, lines 371–452):
* Standard least-squares PCE and sample-count bound `N_p ≥ N + 1` (lines 371–382):
  `empiricalL2ErrorSq`, `lsCrossMatrix`, `lsGramMatrix`, `lsCoeff`,
  `sample_count_le_of_isUnit_lsGramMatrix`, `lsCoeff_normal_eq_iff`,
  `empiricalL2ErrorSq_lsCoeff_le`, `empiricalL2ErrorSq_eq_lsCoeff_iff`.
* Moment constraints and separate quadrature vs. regression grids (`\eqn{sc:mean}`, `\eqn{sc:cov}`,
  `\eqn{LS_optim_prob}`, lines 383–400): `mulVec_single_zero_eq_expectVec_iff`,
  `constrainedLittleL2Coeff_momentExact_quadrature`,
  `constrainedLittleL2Coeff_optimal_of_proportional_quadrature`,
  `paperConstrainedLittleL2Coeff_momentExact_quadrature`,
  `paperConstrainedLittleL2Coeff_optimal_of_proportional_iso_quadrature`,
  `paperConstrainedLittleL2Coeff_optimal_scalar_of_proportional_quadrature`.
* Constrained `l₂`-optimal PCE (`\label{thm:bestl2}`, `\eqn{sc:F1}`–`\eqn{sc:svd}`, lines
  402–452): `empiricalE0`, `empiricalE1`, `empiricalE2`, `unconstrainedF1`,
  `paperConstrainedLittleL2Target`, `paperConstrainedLittleL2Stiefel`,
  `paperConstrainedLittleL2Coeff`, `constrainedLittleL2Stiefel`, `constrainedLittleL2Coeff`,
  `paperConstrainedLittleL2Coeff_momentExact`, `constrainedLittleL2Coeff_momentExact`,
  `constrainedLittleL2Coeff_optimal_of_proportional`,
  `paperConstrainedLittleL2Coeff_optimal_of_proportional_iso`,
  `paperConstrainedLittleL2Coeff_optimal_scalar_of_proportional`.

## Formalization Notes

Theorem 3 (`\label{thm:bestl2}`, lines 402–452 of `acc2026_v2.tex`, `arXiv:2606.07912v1`) has two
mathematical discrepancies:
1. **Dimension requirement `n ≤ N`**: Constructing `T = [I_n, 0_{n × (N - n)}]` and ensuring row
   orthonormality `U* U*ᵀ = I_n` (line 451) requires `n ≤ N`, which is omitted from the theorem
   statement (only `N_p ≥ N + 1` is written). Under `n ≤ N`, `constrainedLittleL2Coeff` achieves
   exact first and second statistical moments on arbitrary grids without requiring `N_p ≥ N + 1` or
   invertibility of `L` or `E₂` (and `paperConstrainedLittleL2Coeff` achieves exact moments whenever
   `L` and `E₂` are nonsingular).
2. **Proportional empirical Gram design and `Lᵀ` vs. `L⁻¹`**: In lines 439–448, the proof equates
   the unconstrained minimizer `F₁ = E₁ᵀ E₂⁻¹` (`\eqn{sc:F1}`) with `L U W₁^{-1/2}` to form the
   SVD target `U_hat = L⁻¹ E₁ᵀ E₂⁻¹ W₁^{1/2}` (`\eqn{sc:U1}`). However, substituting
   `F₁ = L U W₁^{-1/2}` directly into `J(F₁) = tr(E₀ - E₁ᵀ F₁ᵀ - F₁ E₁ + F₁ E₂ F₁ᵀ)` yields the
   quadratic term `tr(L U W₁^{-1/2} E₂ W₁^{-1/2} Uᵀ Lᵀ)`. On general grids where `E₂` is not a
   scalar multiple of `W₁`, this quadratic term depends on `U`; when the empirical reduced Gram
   matrix is proportional to the basis Gram matrix (`E₂ = c • W₁` with `c > 0`, e.g. isotropic
   quadrature/Monte Carlo designs), the quadratic term simplifies to `c * tr(L Lᵀ)` independent of
   `U`, and the remaining linear trace term is `-2 * tr((Lᵀ E₁ᵀ W₁^{-1/2}) Uᵀ)`. Consequently,
   `constrainedLittleL2Coeff` (using `Lᵀ E₁ᵀ W₁^{-1/2}`) is globally optimal for any `L` with
   `L Lᵀ = covMatrix μ f`, and `paperConstrainedLittleL2Coeff` (using `L⁻¹ E₁ᵀ E₂⁻¹ W₁^{1/2}`)
   coincides in objective value and is globally optimal whenever additionally `Lᵀ L = c_L • I_n`
   (`c_L > 0`), including every scalar output problem (`n = 1`).
-/

public section

namespace Papers.arxiv_2606_07912

open Finset MeasureTheory
open scoped Matrix

/-! ### 1. Standard Unconstrained Least-Squares (LS) Regression -/

section LeastSquares

/-- Empirical squared `l₂` error `∑_p ‖F Φ(grid_p) - f(grid_p)‖_2^2` of a PCE coefficient matrix
`F` over a finite regression grid `grid : Fin N_p → Ω`. -/
def empiricalL2ErrorSq {Ω : Type*} {n N N_p : ℕ} (φ : Fin (N + 1) → Ω → ℝ)
    (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω) (F : Matrix (Fin n) (Fin (N + 1)) ℝ) : ℝ :=
  ∑ p : Fin N_p, ∑ k : Fin n, (pcEval φ F (grid p) k - f (grid p) k) ^ 2

/-- Definitional formula for `empiricalL2ErrorSq`. -/
theorem empiricalL2ErrorSq_def {Ω : Type*} {n N N_p : ℕ} (φ : Fin (N + 1) → Ω → ℝ)
    (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω) :
    empiricalL2ErrorSq φ f grid =
      fun F ↦ ∑ p : Fin N_p, ∑ k : Fin n, (pcEval φ F (grid p) k - f (grid p) k) ^ 2 := by rfl

@[simp, grind =]
theorem empiricalL2ErrorSq_apply {Ω : Type*} {n N N_p : ℕ} (φ : Fin (N + 1) → Ω → ℝ)
    (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω) (F : Matrix (Fin n) (Fin (N + 1)) ℝ) :
    empiricalL2ErrorSq φ f grid F =
      ∑ p : Fin N_p, ∑ k : Fin n, (pcEval φ F (grid p) k - f (grid p) k) ^ 2 := by rfl

/-- Trace formulation `empiricalL2ErrorSq φ f grid F = tr(∑_p e(grid_p) e(grid_p)ᵀ)` where
`e(ω) = f(ω) - F Φ(ω)`. -/
theorem empiricalL2ErrorSq_eq_trace {Ω : Type*} {n N N_p : ℕ} (φ : Fin (N + 1) → Ω → ℝ)
    (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω) (F : Matrix (Fin n) (Fin (N + 1)) ℝ) :
    empiricalL2ErrorSq φ f grid F =
      (∑ p : Fin N_p, Matrix.vecMulVec
        (fun k ↦ f (grid p) k - pcEval φ F (grid p) k)
        (fun l ↦ f (grid p) l - pcEval φ F (grid p) l)).trace := by
  rw [empiricalL2ErrorSq_apply, Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.vecMulVec_apply]
  ring

/-- Full `(N + 1) × N_p` regression design matrix with `(i, p)` entry `φ i (grid p)`. -/
def lsDesignMatrix {Ω : Type*} {N N_p : ℕ} (φ : Fin (N + 1) → Ω → ℝ)
    (grid : Fin N_p → Ω) : Matrix (Fin (N + 1)) (Fin N_p) ℝ :=
  Matrix.of fun i p ↦ φ i (grid p)

/-- Definitional formula for `lsDesignMatrix`. -/
theorem lsDesignMatrix_def {Ω : Type*} {N N_p : ℕ} (φ : Fin (N + 1) → Ω → ℝ)
    (grid : Fin N_p → Ω) :
    lsDesignMatrix φ grid = Matrix.of fun i p ↦ φ i (grid p) := by rfl

@[simp, grind =]
theorem lsDesignMatrix_apply {Ω : Type*} {N N_p : ℕ} (φ : Fin (N + 1) → Ω → ℝ)
    (grid : Fin N_p → Ω) (i : Fin (N + 1)) (p : Fin N_p) :
    lsDesignMatrix φ grid i p = φ i (grid p) := by rfl

/-- Least-squares empirical cross matrix `H₁ = ∑_p Φ(grid_p) f(grid_p)ᵀ`. -/
def lsCrossMatrix {Ω : Type*} {n N N_p : ℕ} (φ : Fin (N + 1) → Ω → ℝ)
    (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω) : Matrix (Fin (N + 1)) (Fin n) ℝ :=
  ∑ p : Fin N_p, Matrix.vecMulVec (fun i ↦ φ i (grid p)) (f (grid p))

/-- Definitional formula for `lsCrossMatrix`. -/
theorem lsCrossMatrix_def {Ω : Type*} {n N N_p : ℕ} (φ : Fin (N + 1) → Ω → ℝ)
    (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω) :
    lsCrossMatrix φ f grid =
      ∑ p : Fin N_p, Matrix.vecMulVec (fun i ↦ φ i (grid p)) (f (grid p)) := by rfl

@[simp, grind =]
theorem lsCrossMatrix_apply {Ω : Type*} {n N N_p : ℕ} (φ : Fin (N + 1) → Ω → ℝ)
    (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω) (i : Fin (N + 1)) (k : Fin n) :
    lsCrossMatrix φ f grid i k = ∑ p : Fin N_p, φ i (grid p) * f (grid p) k := by
  simp [lsCrossMatrix_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Least-squares empirical Gram matrix `H₂ = ∑_p Φ(grid_p) Φ(grid_p)ᵀ`. -/
def lsGramMatrix {Ω : Type*} {N N_p : ℕ} (φ : Fin (N + 1) → Ω → ℝ)
    (grid : Fin N_p → Ω) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  ∑ p : Fin N_p, Matrix.vecMulVec (fun i ↦ φ i (grid p)) (fun j ↦ φ j (grid p))

/-- Definitional formula for `lsGramMatrix`. -/
theorem lsGramMatrix_def {Ω : Type*} {N N_p : ℕ} (φ : Fin (N + 1) → Ω → ℝ)
    (grid : Fin N_p → Ω) :
    lsGramMatrix φ grid =
      ∑ p : Fin N_p, Matrix.vecMulVec (fun i ↦ φ i (grid p)) (fun j ↦ φ j (grid p)) := by rfl

@[simp, grind =]
theorem lsGramMatrix_apply {Ω : Type*} {N N_p : ℕ} (φ : Fin (N + 1) → Ω → ℝ)
    (grid : Fin N_p → Ω) (i j : Fin (N + 1)) :
    lsGramMatrix φ grid i j = ∑ p : Fin N_p, φ i (grid p) * φ j (grid p) := by
  simp [lsGramMatrix_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Unconstrained least-squares PCE coefficient estimator `F_LS = H₁ᵀ H₂⁻¹`. -/
noncomputable def lsCoeff {Ω : Type*} {n N N_p : ℕ} (φ : Fin (N + 1) → Ω → ℝ)
    (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω) : Matrix (Fin n) (Fin (N + 1)) ℝ :=
  (lsCrossMatrix φ f grid)ᵀ * (lsGramMatrix φ grid)⁻¹

/-- Definitional formula for `lsCoeff`. -/
theorem lsCoeff_def {Ω : Type*} {n N N_p : ℕ} (φ : Fin (N + 1) → Ω → ℝ)
    (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω) :
    lsCoeff φ f grid = (lsCrossMatrix φ f grid)ᵀ * (lsGramMatrix φ grid)⁻¹ := by rfl

/-- Design-matrix factorization `H₂ = Φ * Φᵀ` of `lsGramMatrix`. -/
theorem lsGramMatrix_eq_design_mul_transpose {Ω : Type*} {N N_p : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (grid : Fin N_p → Ω) :
    lsGramMatrix φ grid = lsDesignMatrix φ grid * (lsDesignMatrix φ grid)ᵀ := by
  ext i j
  simp [lsGramMatrix_apply, Matrix.mul_apply]

/-- Rank bound `(lsGramMatrix φ grid).rank ≤ N_p` bounded by the number of regression samples. -/
theorem rank_lsGramMatrix_le {Ω : Type*} {N N_p : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (grid : Fin N_p → Ω) :
    (lsGramMatrix φ grid).rank ≤ N_p := by
  rw [lsGramMatrix_eq_design_mul_transpose]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

/-- Sample-count necessity for invertible unconstrained least-squares regression: nonsingularity
of `H₂ = lsGramMatrix φ grid` implies `N + 1 ≤ N_p`. -/
theorem sample_count_le_of_isUnit_lsGramMatrix {Ω : Type*} {N N_p : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (grid : Fin N_p → Ω)
    (hH₂ : IsUnit (lsGramMatrix φ grid).det) :
    N + 1 ≤ N_p := by
  have hrank : (lsGramMatrix φ grid).rank = N + 1 := by
    simpa using Matrix.rank_of_det_ne_zero hH₂.ne_zero
  exact hrank ▸ rank_lsGramMatrix_le φ grid

private lemma posSemidef_mul_transpose {q p : ℕ} (Φ : Matrix (Fin q) (Fin p) ℝ) :
    (Φ * Φᵀ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp [Matrix.mul_apply, mul_comm]
  · rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    exact Finset.sum_nonneg fun r _ ↦ mul_self_nonneg ((Φᵀ *ᵥ x) r)

/-- `lsGramMatrix φ grid` is positive semidefinite for every basis `φ` and sample grid `grid`. -/
theorem posSemidef_lsGramMatrix {Ω : Type*} {N N_p : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (grid : Fin N_p → Ω) :
    (lsGramMatrix φ grid).PosSemidef := by
  rw [lsGramMatrix_eq_design_mul_transpose]
  exact posSemidef_mul_transpose (lsDesignMatrix φ grid)

private lemma sum_sq_sub_eq_trace_mul_transpose {m q p : ℕ}
    (Y : Matrix (Fin m) (Fin p) ℝ) (Φ : Matrix (Fin q) (Fin p) ℝ)
    (A : Matrix (Fin m) (Fin q) ℝ) :
    (∑ r : Fin p, ∑ k : Fin m, ((A * Φ) k r - Y k r) ^ 2) =
      ((Y * Yᵀ) - (Φ * Yᵀ)ᵀ * Aᵀ - A * (Φ * Yᵀ) + A * (Φ * Φᵀ) * Aᵀ).trace := by
  have hlhs : (∑ r : Fin p, ∑ k : Fin m, ((A * Φ) k r - Y k r) ^ 2) =
      ((A * Φ - Y) * (A * Φ - Y)ᵀ).trace := by
    rw [Matrix.trace, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.transpose_apply, Matrix.sub_apply, sq]
  rw [hlhs]
  congr 1
  calc
    (A * Φ - Y) * (A * Φ - Y)ᵀ
        = (A * Φ - Y) * (Φᵀ * Aᵀ - Yᵀ) := by
          rw [Matrix.transpose_sub, Matrix.transpose_mul]
    _ = (Y * Yᵀ) - (Y * Φᵀ) * Aᵀ - A * (Φ * Yᵀ) + A * (Φ * Φᵀ) * Aᵀ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]
          simp only [Matrix.mul_assoc]
          abel
    _ = (Y * Yᵀ) - (Φ * Yᵀ)ᵀ * Aᵀ - A * (Φ * Yᵀ) + A * (Φ * Φᵀ) * Aᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma quad_excess_matrix_eq {m q : ℕ} (E0 : Matrix (Fin m) (Fin m) ℝ)
    (E1 : Matrix (Fin q) (Fin m) ℝ) (G : Matrix (Fin q) (Fin q) ℝ)
    (hG_symm : Gᵀ = G) (hG : IsUnit G.det) (A : Matrix (Fin m) (Fin q) ℝ) :
    let A0 := E1ᵀ * G⁻¹
    (E0 - E1ᵀ * Aᵀ - A * E1 + A * G * Aᵀ) -
      (E0 - E1ᵀ * A0ᵀ - A0 * E1 + A0 * G * A0ᵀ) =
      (A - A0) * G * (A - A0)ᵀ := by
  intro A0
  have hinv_mul : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hG
  have hmul_inv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hG
  have hGinv_symm : (G⁻¹)ᵀ = G⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hG_symm]
  have hA0_G : A0 * G = E1ᵀ := by
    dsimp [A0]
    rw [Matrix.mul_assoc, hinv_mul, Matrix.mul_one]
  have hG_A0t : G * A0ᵀ = E1 := by
    dsimp [A0]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hGinv_symm, ← Matrix.mul_assoc,
      hmul_inv, Matrix.one_mul]
  have hA0_quad : A0 * G * A0ᵀ = A0 * E1 := by
    rw [Matrix.mul_assoc, hG_A0t]
  have hA0_symm : E1ᵀ * A0ᵀ = A0 * E1 := by
    rw [← hA0_G, Matrix.mul_assoc, hG_A0t]
  symm
  calc
    (A - A0) * G * (A - A0)ᵀ
        = (A * G - A0 * G) * (Aᵀ - A0ᵀ) := by
          rw [Matrix.sub_mul, Matrix.transpose_sub]
    _ = A * G * Aᵀ - A * (G * A0ᵀ) - (A0 * G) * Aᵀ + (A0 * G) * A0ᵀ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]
          simp only [Matrix.mul_assoc]
          abel
    _ = A * G * Aᵀ - A * E1 - E1ᵀ * Aᵀ + E1ᵀ * A0ᵀ := by
          rw [hG_A0t, hA0_G]
    _ = (E0 - E1ᵀ * Aᵀ - A * E1 + A * G * Aᵀ) -
          (E0 - E1ᵀ * A0ᵀ - A0 * E1 + A0 * G * A0ᵀ) := by
          rw [hA0_quad, hA0_symm]
          abel

private lemma trace_mul_gram_mul_transpose_nonneg {m q p : ℕ}
    (D : Matrix (Fin m) (Fin q) ℝ) (Φ : Matrix (Fin q) (Fin p) ℝ) :
    0 ≤ (D * (Φ * Φᵀ) * Dᵀ).trace := by
  have hassoc : D * (Φ * Φᵀ) * Dᵀ = (D * Φ) * (D * Φ)ᵀ := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hassoc, Matrix.trace]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_nonneg fun r _ ↦ mul_self_nonneg ((D * Φ) k r)

/-- Normal equations `F_LS * H₂ = H₁ᵀ` satisfied by `lsCoeff` whenever `H₂` is nonsingular. -/
theorem lsCoeff_mul_lsGramMatrix {Ω : Type*} {n N N_p : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω)
    (hH₂ : IsUnit (lsGramMatrix φ grid).det) :
    lsCoeff φ f grid * lsGramMatrix φ grid = (lsCrossMatrix φ f grid)ᵀ := by
  rw [lsCoeff_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hH₂, Matrix.mul_one]

/-- Uniqueness of the normal-equation solution: when `H₂ = lsGramMatrix φ grid` is nonsingular,
`F * H₂ = H₁ᵀ` holds if and only if `F = lsCoeff φ f grid`. -/
theorem lsCoeff_normal_eq_iff {Ω : Type*} {n N N_p : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω)
    (hH₂ : IsUnit (lsGramMatrix φ grid).det)
    (F : Matrix (Fin n) (Fin (N + 1)) ℝ) :
    F * lsGramMatrix φ grid = (lsCrossMatrix φ f grid)ᵀ ↔ F = lsCoeff φ f grid := by
  constructor
  · intro h
    rw [lsCoeff_def, ← h, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hH₂, Matrix.mul_one]
  · rintro rfl
    exact lsCoeff_mul_lsGramMatrix φ f grid hH₂

/-- Exact quadratic residual identity for standard least-squares regression: for every `F`,
`empiricalL2ErrorSq φ f grid F - empiricalL2ErrorSq φ f grid (lsCoeff φ f grid)` equals
`((F - lsCoeff φ f grid) * lsGramMatrix φ grid * (F - lsCoeff φ f grid)ᵀ).trace`. -/
theorem empiricalL2ErrorSq_lsCoeff_excess {Ω : Type*} {n N N_p : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω)
    (hH₂ : IsUnit (lsGramMatrix φ grid).det)
    (F : Matrix (Fin n) (Fin (N + 1)) ℝ) :
    empiricalL2ErrorSq φ f grid F - empiricalL2ErrorSq φ f grid (lsCoeff φ f grid) =
      ((F - lsCoeff φ f grid) * lsGramMatrix φ grid * (F - lsCoeff φ f grid)ᵀ).trace := by
  let Y : Matrix (Fin n) (Fin N_p) ℝ := Matrix.of fun k p ↦ f (grid p) k
  let Φ : Matrix (Fin (N + 1)) (Fin N_p) ℝ := lsDesignMatrix φ grid
  have hΦ_gram : Φ * Φᵀ = lsGramMatrix φ grid :=
    (lsGramMatrix_eq_design_mul_transpose φ grid).symm
  have hΦ_cross : Φ * Yᵀ = lsCrossMatrix φ f grid := by
    ext i k
    simp [Φ, Y, Matrix.mul_apply, lsCrossMatrix_apply]
  have herr : ∀ A : Matrix (Fin n) (Fin (N + 1)) ℝ,
      empiricalL2ErrorSq φ f grid A =
        ((Y * Yᵀ) - (lsCrossMatrix φ f grid)ᵀ * Aᵀ - A * lsCrossMatrix φ f grid +
          A * lsGramMatrix φ grid * Aᵀ).trace := by
    intro A
    have hsum : empiricalL2ErrorSq φ f grid A =
        ∑ p : Fin N_p, ∑ k : Fin n, ((A * Φ) k p - Y k p) ^ 2 := by
      rw [empiricalL2ErrorSq_apply]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Φ, Y, pcEval_apply, Matrix.mul_apply]
    rw [hsum, sum_sq_sub_eq_trace_mul_transpose Y Φ A, hΦ_gram, hΦ_cross]
  have hsymm : (lsGramMatrix φ grid)ᵀ = lsGramMatrix φ grid := by
    rw [← hΦ_gram, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [herr F, herr (lsCoeff φ f grid), ← Matrix.trace_sub, lsCoeff_def,
    quad_excess_matrix_eq (Y * Yᵀ) (lsCrossMatrix φ f grid) (lsGramMatrix φ grid) hsymm hH₂ F]

/-- Global unconstrained `l₂` optimality of `lsCoeff`: whenever `lsGramMatrix φ grid` is
nonsingular, `lsCoeff φ f grid` minimizes `empiricalL2ErrorSq φ f grid` over all coefficient
matrices `F : Matrix (Fin n) (Fin (N + 1)) ℝ`. -/
theorem empiricalL2ErrorSq_lsCoeff_le {Ω : Type*} {n N N_p : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω)
    (hH₂ : IsUnit (lsGramMatrix φ grid).det)
    (F : Matrix (Fin n) (Fin (N + 1)) ℝ) :
    empiricalL2ErrorSq φ f grid (lsCoeff φ f grid) ≤ empiricalL2ErrorSq φ f grid F := by
  have hexcess := empiricalL2ErrorSq_lsCoeff_excess φ f grid hH₂ F
  rw [lsGramMatrix_eq_design_mul_transpose] at hexcess
  have hnonneg :=
    trace_mul_gram_mul_transpose_nonneg (F - lsCoeff φ f grid) (lsDesignMatrix φ grid)
  linarith

/-- Uniqueness of the unconstrained least-squares minimizer: when `lsGramMatrix φ grid` is
nonsingular, `F` achieves the minimal empirical `l₂` error if and only if `F = lsCoeff φ f grid`. -/
theorem empiricalL2ErrorSq_eq_lsCoeff_iff {Ω : Type*} {n N N_p : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω)
    (hH₂ : IsUnit (lsGramMatrix φ grid).det)
    (F : Matrix (Fin n) (Fin (N + 1)) ℝ) :
    empiricalL2ErrorSq φ f grid F = empiricalL2ErrorSq φ f grid (lsCoeff φ f grid) ↔
      F = lsCoeff φ f grid := by
  constructor
  · intro heq
    set D : Matrix (Fin n) (Fin (N + 1)) ℝ := F - lsCoeff φ f grid
    set Φ : Matrix (Fin (N + 1)) (Fin N_p) ℝ := lsDesignMatrix φ grid
    have htr0 : ((D * Φ) * (D * Φ)ᵀ).trace = 0 := by
      have hexcess := empiricalL2ErrorSq_lsCoeff_excess φ f grid hH₂ F
      rw [heq, sub_self, lsGramMatrix_eq_design_mul_transpose] at hexcess
      have hassoc : D * (Φ * Φᵀ) * Dᵀ = (D * Φ) * (D * Φ)ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [← hassoc]
      exact hexcess.symm
    have hDΦ : D * Φ = 0 := by
      ext k r
      have hsum : ∑ k' : Fin n, ∑ r' : Fin N_p, ((D * Φ) k' r') ^ 2 = 0 := by
        rw [← htr0, Matrix.trace]
        refine Finset.sum_congr rfl fun k' _ ↦ ?_
        rw [Matrix.diag_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun r' _ ↦ ?_
        rw [Matrix.transpose_apply, sq]
      have hk : ∑ r' : Fin N_p, ((D * Φ) k r') ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦
          Finset.sum_nonneg fun r' _ ↦ sq_nonneg _).mp hsum k (Finset.mem_univ k)
      have hr : ((D * Φ) k r) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun r' _ ↦ sq_nonneg _).mp hk r (Finset.mem_univ r)
      exact sq_eq_zero_iff.mp hr
    have hD_gram : D * lsGramMatrix φ grid = 0 := by
      rw [lsGramMatrix_eq_design_mul_transpose, ← Matrix.mul_assoc, hDΦ, Matrix.zero_mul]
    have hD0 : D = 0 := by
      calc D = D * (lsGramMatrix φ grid * (lsGramMatrix φ grid)⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ hH₂, Matrix.mul_one]
        _ = (D * lsGramMatrix φ grid) * (lsGramMatrix φ grid)⁻¹ := (Matrix.mul_assoc _ _ _).symm
        _ = 0 := by rw [hD_gram, Matrix.zero_mul]
    exact sub_eq_zero.mp hD0
  · rintro rfl
    rfl

end LeastSquares

/-! ### 2. Constrained `l₂`-Optimal PCE Problem and Moment-Exact Stiefel Solvers -/

section ConstrainedLittleL2

variable {Ω : Type*}

/-- Reduced `N × N` empirical Gram matrix `E₂ = ∑_p Φ₁(grid_p) Φ₁(grid_p)ᵀ` of the non-constant
basis polynomials over `grid`. -/
def empiricalE2 {N N_p : ℕ} (φ : Fin (N + 1) → Ω → ℝ) (grid : Fin N_p → Ω) :
    Matrix (Fin N) (Fin N) ℝ :=
  ∑ p : Fin N_p, Matrix.vecMulVec
    (fun i : Fin N ↦ φ i.succ (grid p))
    (fun j : Fin N ↦ φ j.succ (grid p))

/-- Definitional formula for `empiricalE2`. -/
theorem empiricalE2_def {N N_p : ℕ} (φ : Fin (N + 1) → Ω → ℝ) (grid : Fin N_p → Ω) :
    empiricalE2 φ grid =
      ∑ p : Fin N_p, Matrix.vecMulVec
        (fun i : Fin N ↦ φ i.succ (grid p))
        (fun j : Fin N ↦ φ j.succ (grid p)) := by rfl

@[simp, grind =]
theorem empiricalE2_apply {N N_p : ℕ} (φ : Fin (N + 1) → Ω → ℝ) (grid : Fin N_p → Ω)
    (i j : Fin N) :
    empiricalE2 φ grid i j = ∑ p : Fin N_p, φ i.succ (grid p) * φ j.succ (grid p) := by
  simp [empiricalE2_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

private def reducedDesignMatrix {N N_p : ℕ} (φ : Fin (N + 1) → Ω → ℝ)
    (grid : Fin N_p → Ω) : Matrix (Fin N) (Fin N_p) ℝ :=
  Matrix.of fun i p ↦ φ i.succ (grid p)

private lemma empiricalE2_eq_reducedDesign_mul_transpose {N N_p : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (grid : Fin N_p → Ω) :
    empiricalE2 φ grid = reducedDesignMatrix φ grid * (reducedDesignMatrix φ grid)ᵀ := by
  ext i j
  simp [empiricalE2_apply, reducedDesignMatrix, Matrix.mul_apply]

/-- `empiricalE2 φ grid` is positive semidefinite for every basis `φ` and grid `grid`. -/
theorem posSemidef_empiricalE2 {N N_p : ℕ} (φ : Fin (N + 1) → Ω → ℝ) (grid : Fin N_p → Ω) :
    (empiricalE2 φ grid).PosSemidef := by
  rw [empiricalE2_eq_reducedDesign_mul_transpose]
  exact posSemidef_mul_transpose (reducedDesignMatrix φ grid)

/-- Rank bound `(empiricalE2 φ grid).rank ≤ N_p` for the reduced empirical Gram matrix. -/
theorem rank_empiricalE2_le {N N_p : ℕ} (φ : Fin (N + 1) → Ω → ℝ) (grid : Fin N_p → Ω) :
    (empiricalE2 φ grid).rank ≤ N_p := by
  rw [empiricalE2_eq_reducedDesign_mul_transpose]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

/-- Nonsingularity of `empiricalE2 φ grid` requires at least `N` regression samples
(`N ≤ N_p`). -/
theorem sample_count_le_of_isUnit_empiricalE2 {N N_p : ℕ} (φ : Fin (N + 1) → Ω → ℝ)
    (grid : Fin N_p → Ω) (hE₂ : IsUnit (empiricalE2 φ grid).det) :
    N ≤ N_p := by
  have hrank : (empiricalE2 φ grid).rank = N := by
    simpa using Matrix.rank_of_det_ne_zero hE₂.ne_zero
  exact hrank ▸ rank_empiricalE2_le φ grid

variable [MeasurableSpace Ω]

/-- Algebraic form `F *ᵥ [1, 0, ..., 0]ᵀ = E[f]` of the first-moment constraint: when `φ 0 = 1`
and `φ` is orthogonal under `μ`, `expectVec μ (pcEval φ F) = expectVec μ f` holds if and only if
`F *ᵥ Pi.single 0 1 = expectVec μ f`. -/
theorem mulVec_single_zero_eq_expectVec_iff (μ : Measure Ω) [IsProbabilityMeasure μ] {n N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1) (hφ_lp : ∀ i, MemLp (φ i) 2 μ)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j → ∫ ω, φ i ω * φ j ω ∂μ = 0)
    (f : Ω → Fin n → ℝ) (F : Matrix (Fin n) (Fin (N + 1)) ℝ) :
    F *ᵥ Pi.single 0 1 = expectVec μ f ↔ expectVec μ (pcEval φ F) = expectVec μ f := by
  have hcol0 : F *ᵥ Pi.single 0 1 = fun k ↦ F k 0 := by
    ext k
    simp [Matrix.mulVec]
  have hexp : expectVec μ (pcEval φ F) = fun k ↦ F k 0 := by
    conv_lhs => rw [eq_pcCoeffMatrix F]
    exact expectVec_pcEval μ φ hφ0 hφ_lp hφ_orth _ _
  rw [hcol0, hexp]

/-- Empirical centered output covariance sum
`E₀ = ∑_p (f(grid_p) - E[f]) (f(grid_p) - E[f])ᵀ`. -/
noncomputable def empiricalE0 {n N_p : ℕ} (μ : Measure Ω) (f : Ω → Fin n → ℝ)
    (grid : Fin N_p → Ω) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ p : Fin N_p, Matrix.vecMulVec
    (fun k ↦ f (grid p) k - expectVec μ f k)
    (fun l ↦ f (grid p) l - expectVec μ f l)

/-- Definitional formula for `empiricalE0`. -/
theorem empiricalE0_def {n N_p : ℕ} (μ : Measure Ω) (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω) :
    empiricalE0 μ f grid =
      ∑ p : Fin N_p, Matrix.vecMulVec
        (fun k ↦ f (grid p) k - expectVec μ f k)
        (fun l ↦ f (grid p) l - expectVec μ f l) := by rfl

@[simp, grind =]
theorem empiricalE0_apply {n N_p : ℕ} (μ : Measure Ω) (f : Ω → Fin n → ℝ)
    (grid : Fin N_p → Ω) (k l : Fin n) :
    empiricalE0 μ f grid k l =
      ∑ p : Fin N_p, (f (grid p) k - expectVec μ f k) * (f (grid p) l - expectVec μ f l) := by
  simp [empiricalE0_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Empirical centered cross matrix `E₁ = ∑_p Φ₁(grid_p) (f(grid_p) - E[f])ᵀ` for the non-constant
basis polynomials `φ_1, ..., φ_N`. -/
noncomputable def empiricalE1 {n N N_p : ℕ} (μ : Measure Ω) (φ : Fin (N + 1) → Ω → ℝ)
    (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω) : Matrix (Fin N) (Fin n) ℝ :=
  ∑ p : Fin N_p, Matrix.vecMulVec
    (fun i : Fin N ↦ φ i.succ (grid p))
    (fun k ↦ f (grid p) k - expectVec μ f k)

/-- Definitional formula for `empiricalE1`. -/
theorem empiricalE1_def {n N N_p : ℕ} (μ : Measure Ω) (φ : Fin (N + 1) → Ω → ℝ)
    (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω) :
    empiricalE1 μ φ f grid =
      ∑ p : Fin N_p, Matrix.vecMulVec
        (fun i : Fin N ↦ φ i.succ (grid p))
        (fun k ↦ f (grid p) k - expectVec μ f k) := by rfl

@[simp, grind =]
theorem empiricalE1_apply {n N N_p : ℕ} (μ : Measure Ω) (φ : Fin (N + 1) → Ω → ℝ)
    (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω) (i : Fin N) (k : Fin n) :
    empiricalE1 μ φ f grid i k =
      ∑ p : Fin N_p, φ i.succ (grid p) * (f (grid p) k - expectVec μ f k) := by
  simp [empiricalE1_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Cost trace decomposition `J(F₁) = tr(E₀ - E₁ᵀ F₁ᵀ - F₁ E₁ + F₁ E₂ F₁ᵀ)` of the empirical
`l₂` error for any partitioned mean-exact PCE matrix `F = [E[f], F₁]` when `φ 0 = 1`. -/
theorem empiricalL2ErrorSq_pcCoeffMatrix_eq_trace {n N N_p : ℕ}
    (μ : Measure Ω) (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1)
    (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω) (F₁ : Matrix (Fin n) (Fin N) ℝ) :
    empiricalL2ErrorSq φ f grid (pcCoeffMatrix (expectVec μ f) F₁) =
      (empiricalE0 μ f grid - (empiricalE1 μ φ f grid)ᵀ * F₁ᵀ -
        F₁ * empiricalE1 μ φ f grid + F₁ * empiricalE2 φ grid * F₁ᵀ).trace := by
  let Y₀ : Matrix (Fin n) (Fin N_p) ℝ := Matrix.of fun k p ↦ f (grid p) k - expectVec μ f k
  let Φ₁ : Matrix (Fin N) (Fin N_p) ℝ := reducedDesignMatrix φ grid
  have hE0 : Y₀ * Y₀ᵀ = empiricalE0 μ f grid := by
    ext k l; simp [Y₀, Matrix.mul_apply, empiricalE0_apply]
  have hE1 : Φ₁ * Y₀ᵀ = empiricalE1 μ φ f grid := by
    ext i k; simp [Φ₁, reducedDesignMatrix, Y₀, Matrix.mul_apply, empiricalE1_apply]
  have hE2 : Φ₁ * Φ₁ᵀ = empiricalE2 φ grid :=
    (empiricalE2_eq_reducedDesign_mul_transpose φ grid).symm
  have hsum : empiricalL2ErrorSq φ f grid (pcCoeffMatrix (expectVec μ f) F₁) =
      ∑ p : Fin N_p, ∑ k : Fin n, ((F₁ * Φ₁) k p - Y₀ k p) ^ 2 := by
    rw [empiricalL2ErrorSq_apply]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pcEval_apply, Fin.sum_univ_succ, pcCoeffMatrix_zero, hφ0 (grid p), mul_one]
    simp only [pcCoeffMatrix_succ, Φ₁, reducedDesignMatrix, Y₀, Matrix.mul_apply, Matrix.of_apply]
    ring
  rw [hsum, sum_sq_sub_eq_trace_mul_transpose Y₀ Φ₁ F₁, hE0, hE1, hE2]

/-- Unconstrained higher-order coefficient block `F₁_unc = E₁ᵀ E₂⁻¹` minimizing the mean-exact
empirical `l₂` cost without second-moment constraints. -/
noncomputable def unconstrainedF1 {n N N_p : ℕ} (μ : Measure Ω) (φ : Fin (N + 1) → Ω → ℝ)
    (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω) : Matrix (Fin n) (Fin N) ℝ :=
  (empiricalE1 μ φ f grid)ᵀ * (empiricalE2 φ grid)⁻¹

/-- Definitional formula for `unconstrainedF1`. -/
theorem unconstrainedF1_def {n N N_p : ℕ} (μ : Measure Ω) (φ : Fin (N + 1) → Ω → ℝ)
    (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω) :
    unconstrainedF1 μ φ f grid = (empiricalE1 μ φ f grid)ᵀ * (empiricalE2 φ grid)⁻¹ := by rfl

/-- Exact quadratic excess trace identity for `unconstrainedF1` over all `F₁ : Matrix (Fin n)
(Fin N) ℝ` whenever `empiricalE2 φ grid` is nonsingular and `φ 0 = 1`. -/
theorem empiricalL2ErrorSq_unconstrainedF1_excess {n N N_p : ℕ}
    (μ : Measure Ω) (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1)
    (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω)
    (hE₂ : IsUnit (empiricalE2 φ grid).det) (F₁ : Matrix (Fin n) (Fin N) ℝ) :
    empiricalL2ErrorSq φ f grid (pcCoeffMatrix (expectVec μ f) F₁) -
        empiricalL2ErrorSq φ f grid
          (pcCoeffMatrix (expectVec μ f) (unconstrainedF1 μ φ f grid)) =
      ((F₁ - unconstrainedF1 μ φ f grid) * empiricalE2 φ grid *
        (F₁ - unconstrainedF1 μ φ f grid)ᵀ).trace := by
  have hsymm : (empiricalE2 φ grid)ᵀ = empiricalE2 φ grid := by
    rw [empiricalE2_eq_reducedDesign_mul_transpose, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  rw [empiricalL2ErrorSq_pcCoeffMatrix_eq_trace μ φ hφ0 f grid F₁,
    empiricalL2ErrorSq_pcCoeffMatrix_eq_trace μ φ hφ0 f grid (unconstrainedF1 μ φ f grid),
    ← Matrix.trace_sub, unconstrainedF1_def,
    quad_excess_matrix_eq (empiricalE0 μ f grid) (empiricalE1 μ φ f grid)
      (empiricalE2 φ grid) hsymm hE₂ F₁]

/-- Unconstrained `F₁`-optimality of `unconstrainedF1 = E₁ᵀ E₂⁻¹` among all mean-exact PCE
coefficient blocks `F₁ : Matrix (Fin n) (Fin N) ℝ`. -/
theorem empiricalL2ErrorSq_unconstrainedF1_le {n N N_p : ℕ}
    (μ : Measure Ω) (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1)
    (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω)
    (hE₂ : IsUnit (empiricalE2 φ grid).det) (F₁ : Matrix (Fin n) (Fin N) ℝ) :
    empiricalL2ErrorSq φ f grid
        (pcCoeffMatrix (expectVec μ f) (unconstrainedF1 μ φ f grid)) ≤
      empiricalL2ErrorSq φ f grid (pcCoeffMatrix (expectVec μ f) F₁) := by
  have hexcess := empiricalL2ErrorSq_unconstrainedF1_excess μ φ hφ0 f grid hE₂ F₁
  rw [empiricalE2_eq_reducedDesign_mul_transpose] at hexcess
  have hnonneg :=
    trace_mul_gram_mul_transpose_nonneg (F₁ - unconstrainedF1 μ φ f grid)
      (reducedDesignMatrix φ grid)
  linarith

/-- SVD target matrix `U_hat = L⁻¹ E₁ᵀ E₂⁻¹ W₁^{1/2}` obtained by equating `L U W₁^{-1/2}` with
the unconstrained higher-order estimator `E₁ᵀ E₂⁻¹`. -/
noncomputable def paperConstrainedLittleL2Target {n N N_p : ℕ} (μ : Measure Ω)
    (φ : Fin (N + 1) → Ω → ℝ) (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω)
    (L : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin N) ℝ :=
  L⁻¹ * (empiricalE1 μ φ f grid)ᵀ * (empiricalE2 φ grid)⁻¹ * reducedGramSqrt μ φ

/-- Definitional formula for `paperConstrainedLittleL2Target`. -/
theorem paperConstrainedLittleL2Target_def {n N N_p : ℕ} (μ : Measure Ω)
    (φ : Fin (N + 1) → Ω → ℝ) (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω)
    (L : Matrix (Fin n) (Fin n) ℝ) :
    paperConstrainedLittleL2Target μ φ f grid L =
      L⁻¹ * (empiricalE1 μ φ f grid)ᵀ * (empiricalE2 φ grid)⁻¹ * reducedGramSqrt μ φ := by rfl

/-- Rectangular Stiefel projection `U* = M₁ [I_n, 0] M₂ᵀ` of `paperConstrainedLittleL2Target`. -/
noncomputable def paperConstrainedLittleL2Stiefel {n N N_p : ℕ} (μ : Measure Ω)
    (φ : Fin (N + 1) → Ω → ℝ) (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω)
    (L : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin N) ℝ :=
  procrustesMaxTrace (paperConstrainedLittleL2Target μ φ f grid L)

/-- Definitional formula for `paperConstrainedLittleL2Stiefel`. -/
theorem paperConstrainedLittleL2Stiefel_def {n N N_p : ℕ} (μ : Measure Ω)
    (φ : Fin (N + 1) → Ω → ℝ) (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω)
    (L : Matrix (Fin n) (Fin n) ℝ) :
    paperConstrainedLittleL2Stiefel μ φ f grid L =
      procrustesMaxTrace (paperConstrainedLittleL2Target μ φ f grid L) := by rfl

/-- Constrained `l₂` PCE coefficient matrix `F = [E[f], L U* W₁^{-1/2}]` built from
`paperConstrainedLittleL2Stiefel`. -/
noncomputable def paperConstrainedLittleL2Coeff {n N N_p : ℕ} (μ : Measure Ω)
    (φ : Fin (N + 1) → Ω → ℝ) (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω)
    (L : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin (N + 1)) ℝ :=
  pcCoeffMatrix (expectVec μ f)
    (L * paperConstrainedLittleL2Stiefel μ φ f grid L * reducedGramInvSqrt μ φ)

/-- Definitional formula for `paperConstrainedLittleL2Coeff`. -/
theorem paperConstrainedLittleL2Coeff_def {n N N_p : ℕ} (μ : Measure Ω)
    (φ : Fin (N + 1) → Ω → ℝ) (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω)
    (L : Matrix (Fin n) (Fin n) ℝ) :
    paperConstrainedLittleL2Coeff μ φ f grid L =
      pcCoeffMatrix (expectVec μ f)
        (L * paperConstrainedLittleL2Stiefel μ φ f grid L * reducedGramInvSqrt μ φ) := by rfl

/-- General transpose-based Stiefel factor `procrustesMaxTrace (Lᵀ * E₁ᵀ * W₁^{-1/2})` maximizing
the linear Stiefel trace term without requiring `L` or `E₂` to be invertible. -/
noncomputable def constrainedLittleL2Stiefel {n N N_p : ℕ} (μ : Measure Ω)
    (φ : Fin (N + 1) → Ω → ℝ) (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω)
    (L : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin N) ℝ :=
  procrustesMaxTrace (Lᵀ * (empiricalE1 μ φ f grid)ᵀ * reducedGramInvSqrt μ φ)

/-- Definitional formula for `constrainedLittleL2Stiefel`. -/
theorem constrainedLittleL2Stiefel_def {n N N_p : ℕ} (μ : Measure Ω)
    (φ : Fin (N + 1) → Ω → ℝ) (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω)
    (L : Matrix (Fin n) (Fin n) ℝ) :
    constrainedLittleL2Stiefel μ φ f grid L =
      procrustesMaxTrace (Lᵀ * (empiricalE1 μ φ f grid)ᵀ * reducedGramInvSqrt μ φ) := by rfl

/-- Constrained `l₂` PCE coefficient matrix `F = [E[f], L U* W₁^{-1/2}]` built from the
transpose-based Stiefel factor `constrainedLittleL2Stiefel`. -/
noncomputable def constrainedLittleL2Coeff {n N N_p : ℕ} (μ : Measure Ω)
    (φ : Fin (N + 1) → Ω → ℝ) (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω)
    (L : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin (N + 1)) ℝ :=
  pcCoeffMatrix (expectVec μ f)
    (L * constrainedLittleL2Stiefel μ φ f grid L * reducedGramInvSqrt μ φ)

/-- Definitional formula for `constrainedLittleL2Coeff`. -/
theorem constrainedLittleL2Coeff_def {n N N_p : ℕ} (μ : Measure Ω)
    (φ : Fin (N + 1) → Ω → ℝ) (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω)
    (L : Matrix (Fin n) (Fin n) ℝ) :
    constrainedLittleL2Coeff μ φ f grid L =
      pcCoeffMatrix (expectVec μ f)
        (L * constrainedLittleL2Stiefel μ φ f grid L * reducedGramInvSqrt μ φ) := by rfl

/-- Row orthonormality `U* U*ᵀ = 1` of `paperConstrainedLittleL2Stiefel` whenever `n ≤ N` and
both `L` and `empiricalE2 φ grid` are nonsingular. -/
theorem paperConstrainedLittleL2Stiefel_mul_transpose {n N N_p : ℕ} (hnN : n ≤ N)
    (μ : Measure Ω) (φ : Fin (N + 1) → Ω → ℝ) (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL_det : IsUnit L.det)
    (hE₂_det : IsUnit (empiricalE2 φ grid).det) :
    L * L⁻¹ = 1 ∧ empiricalE2 φ grid * (empiricalE2 φ grid)⁻¹ = 1 ∧
      paperConstrainedLittleL2Stiefel μ φ f grid L *
        (paperConstrainedLittleL2Stiefel μ φ f grid L)ᵀ = 1 :=
  ⟨Matrix.mul_nonsing_inv L hL_det,
    Matrix.mul_nonsing_inv (empiricalE2 φ grid) hE₂_det,
    procrustesMaxTrace_mul_transpose hnN _⟩

/-- Row orthonormality `U* U*ᵀ = 1` of `constrainedLittleL2Stiefel` whenever `n ≤ N`. -/
theorem constrainedLittleL2Stiefel_mul_transpose {n N N_p : ℕ} (hnN : n ≤ N)
    (μ : Measure Ω) (φ : Fin (N + 1) → Ω → ℝ) (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω)
    (L : Matrix (Fin n) (Fin n) ℝ) :
    constrainedLittleL2Stiefel μ φ f grid L *
      (constrainedLittleL2Stiefel μ φ f grid L)ᵀ = 1 :=
  procrustesMaxTrace_mul_transpose hnN _

/-- Exactness of first and second statistical moments for `paperConstrainedLittleL2Coeff` whenever
`n ≤ N`, `L` and `empiricalE2 φ grid` are nonsingular, and `L * Lᵀ = covMatrix μ f`. -/
theorem paperConstrainedLittleL2Coeff_momentExact (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n N N_p : ℕ} (hnN : n ≤ N) (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1)
    (hφ_lp : ∀ i, MemLp (φ i) 2 μ)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j → ∫ ω, φ i ω * φ j ω ∂μ = 0)
    (hW₁ : ∀ i : Fin N, 0 < basisGramDiag μ φ i.succ)
    (f : Ω → Fin n → ℝ) (hf : ∀ k, MemLp (fun ω ↦ f ω k) 2 μ) (grid : Fin N_p → Ω)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL_det : IsUnit L.det)
    (hE₂_det : IsUnit (empiricalE2 φ grid).det)
    (hL : L * Lᵀ = covMatrix μ f) :
    expectVec μ (pcEval φ (paperConstrainedLittleL2Coeff μ φ f grid L)) = expectVec μ f ∧
      secondMomentMatrix μ (pcEval φ (paperConstrainedLittleL2Coeff μ φ f grid L)) =
        secondMomentMatrix μ f :=
  secondMomentExact_of_stiefel μ φ hφ0 hφ_lp hφ_orth hW₁ f hf hL
    (paperConstrainedLittleL2Stiefel_mul_transpose hnN μ φ f grid hL_det hE₂_det).2.2

/-- Exactness of first and second statistical moments for `constrainedLittleL2Coeff` on arbitrary
regression grids whenever `n ≤ N` and `L * Lᵀ = covMatrix μ f`. -/
theorem constrainedLittleL2Coeff_momentExact (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n N N_p : ℕ} (hnN : n ≤ N) (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1)
    (hφ_lp : ∀ i, MemLp (φ i) 2 μ)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j → ∫ ω, φ i ω * φ j ω ∂μ = 0)
    (hW₁ : ∀ i : Fin N, 0 < basisGramDiag μ φ i.succ)
    (f : Ω → Fin n → ℝ) (hf : ∀ k, MemLp (fun ω ↦ f ω k) 2 μ) (grid : Fin N_p → Ω)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L * Lᵀ = covMatrix μ f) :
    expectVec μ (pcEval φ (constrainedLittleL2Coeff μ φ f grid L)) = expectVec μ f ∧
      secondMomentMatrix μ (pcEval φ (constrainedLittleL2Coeff μ φ f grid L)) =
        secondMomentMatrix μ f :=
  secondMomentExact_of_stiefel μ φ hφ0 hφ_lp hφ_orth hW₁ f hf hL
    (constrainedLittleL2Stiefel_mul_transpose hnN μ φ f grid L)

/-- Under proportional empirical Gram design `empiricalE2 φ grid = c • reducedGramMatrix μ φ`,
the empirical `l₂` error of any Stiefel-parameterized coefficient matrix
`F = [E[f], L U W₁^{-1/2}]` (`U * Uᵀ = 1`) reduces to the affine trace functional
`tr(E₀) + c * tr(L Lᵀ) - 2 * tr((Lᵀ E₁ᵀ W₁^{-1/2}) Uᵀ)`. -/
theorem empiricalL2ErrorSq_stiefel_of_proportional {n N N_p : ℕ}
    (μ : Measure Ω) (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1)
    (hW₁ : ∀ i : Fin N, 0 < basisGramDiag μ φ i.succ)
    (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω) (L : Matrix (Fin n) (Fin n) ℝ)
    {c : ℝ} (hprop : empiricalE2 φ grid = c • reducedGramMatrix μ φ)
    {U : Matrix (Fin n) (Fin N) ℝ} (hU : U * Uᵀ = 1) :
    empiricalL2ErrorSq φ f grid
        (pcCoeffMatrix (expectVec μ f) (L * U * reducedGramInvSqrt μ φ)) =
      (empiricalE0 μ f grid).trace + c * (L * Lᵀ).trace -
        2 * ((Lᵀ * (empiricalE1 μ φ f grid)ᵀ * reducedGramInvSqrt μ φ) * Uᵀ).trace := by
  let W_inv := reducedGramInvSqrt μ φ
  let F₁ := L * U * W_inv
  have hW_symm : W_invᵀ = W_inv := by
    simp [W_inv, reducedGramInvSqrt_def]
  have hquad : F₁ * empiricalE2 φ grid * F₁ᵀ = c • (L * Lᵀ) := by
    rw [hprop, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc
      (L * U * W_inv) * reducedGramMatrix μ φ * (L * U * W_inv)ᵀ
          = L * U * (W_inv * reducedGramMatrix μ φ * W_inv) * Uᵀ * Lᵀ := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul, hW_symm]
            simp only [Matrix.mul_assoc]
      _ = L * (U * Uᵀ) * Lᵀ := by
            rw [reducedGramInvSqrt_mul_gram_mul_invSqrt μ φ hW₁, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = L * Lᵀ := by rw [hU, Matrix.mul_one]
  have hcross₁ : ((empiricalE1 μ φ f grid)ᵀ * F₁ᵀ).trace =
      ((Lᵀ * (empiricalE1 μ φ f grid)ᵀ * W_inv) * Uᵀ).trace := by
    dsimp [F₁]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hW_symm]
    calc
      ((empiricalE1 μ φ f grid)ᵀ * (W_inv * (Uᵀ * Lᵀ))).trace
          = (((empiricalE1 μ φ f grid)ᵀ * W_inv * Uᵀ) * Lᵀ).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Lᵀ * ((empiricalE1 μ φ f grid)ᵀ * W_inv * Uᵀ)).trace :=
            Matrix.trace_mul_comm _ _
      _ = ((Lᵀ * (empiricalE1 μ φ f grid)ᵀ * W_inv) * Uᵀ).trace := by
            simp only [Matrix.mul_assoc]
  have hcross₂ : (F₁ * empiricalE1 μ φ f grid).trace =
      ((Lᵀ * (empiricalE1 μ φ f grid)ᵀ * W_inv) * Uᵀ).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, hcross₁]
  rw [empiricalL2ErrorSq_pcCoeffMatrix_eq_trace μ φ hφ0 f grid F₁,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, hquad, Matrix.trace_smul,
    smul_eq_mul, hcross₁, hcross₂]
  ring

/-- **Global constrained `l₂` optimality of `constrainedLittleL2Coeff` under proportional Gram
design**: when `n ≤ N`, `L * Lᵀ = covMatrix μ f`, and `empiricalE2 φ grid = c • W₁`, the
transpose-based Stiefel estimator `constrainedLittleL2Coeff μ φ f grid L` minimizes
`empiricalL2ErrorSq φ f grid` over all PCE coefficient matrices `F` matching the exact first and
second statistical moments of `f`. -/
theorem constrainedLittleL2Coeff_optimal_of_proportional (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n N N_p : ℕ} (hnN : n ≤ N) (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1)
    (hφ_lp : ∀ i, MemLp (φ i) 2 μ)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j → ∫ ω, φ i ω * φ j ω ∂μ = 0)
    (hW₁ : ∀ i : Fin N, 0 < basisGramDiag μ φ i.succ)
    (f : Ω → Fin n → ℝ) (hf : ∀ k, MemLp (fun ω ↦ f ω k) 2 μ) (grid : Fin N_p → Ω)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L * Lᵀ = covMatrix μ f)
    {c : ℝ} (hprop : empiricalE2 φ grid = c • reducedGramMatrix μ φ)
    (F : Matrix (Fin n) (Fin (N + 1)) ℝ)
    (hmean : expectVec μ (pcEval φ F) = expectVec μ f)
    (hsec : secondMomentMatrix μ (pcEval φ F) = secondMomentMatrix μ f) :
    empiricalL2ErrorSq φ f grid (constrainedLittleL2Coeff μ φ f grid L) ≤
      empiricalL2ErrorSq φ f grid F := by
  obtain ⟨U, hU, rfl⟩ :=
    exists_stiefel_of_secondMomentExact μ hnN φ hφ0 hφ_lp hφ_orth hW₁ f hf hL F hmean hsec
  rw [constrainedLittleL2Coeff_def,
    empiricalL2ErrorSq_stiefel_of_proportional μ φ hφ0 hW₁ f grid L hprop
      (constrainedLittleL2Stiefel_mul_transpose hnN μ φ f grid L),
    empiricalL2ErrorSq_stiefel_of_proportional μ φ hφ0 hW₁ f grid L hprop hU,
    constrainedLittleL2Stiefel_def]
  have htr :=
    trace_mul_transpose_le_procrustesMaxTrace hnN
      (Lᵀ * (empiricalE1 μ φ f grid)ᵀ * reducedGramInvSqrt μ φ) hU
  linarith

/-- Positive scalar rescaling identity for `paperConstrainedLittleL2Target`: when
`empiricalE2 φ grid = c • W₁` (`0 < c`) and `Lᵀ * L = cL • 1` (`0 < cL`),
`paperConstrainedLittleL2Target` equals `(cL⁻¹ * c⁻¹) • (Lᵀ * E₁ᵀ * W₁^{-1/2})`. -/
theorem paperConstrainedLittleL2Target_eq_smul_of_proportional_iso {n N N_p : ℕ}
    (μ : Measure Ω) (φ : Fin (N + 1) → Ω → ℝ)
    (hW₁ : ∀ i : Fin N, 0 < basisGramDiag μ φ i.succ)
    (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω) (L : Matrix (Fin n) (Fin n) ℝ)
    {c cL : ℝ} (hc : 0 < c) (hprop : empiricalE2 φ grid = c • reducedGramMatrix μ φ)
    (hcL : 0 < cL) (hiso : Lᵀ * L = cL • 1) :
    paperConstrainedLittleL2Target μ φ f grid L =
      (cL⁻¹ * c⁻¹) • (Lᵀ * (empiricalE1 μ φ f grid)ᵀ * reducedGramInvSqrt μ φ) := by
  have hLinv : L⁻¹ = cL⁻¹ • Lᵀ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, hiso, smul_smul, inv_mul_cancel₀ hcL.ne', one_smul]
  have hE2inv : (empiricalE2 φ grid)⁻¹ = c⁻¹ • (reducedGramMatrix μ φ)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [hprop, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
      reducedGramMatrix_inv_mul μ φ hW₁]
  have hW_step : (reducedGramMatrix μ φ)⁻¹ * reducedGramSqrt μ φ = reducedGramInvSqrt μ φ := by
    rw [← reducedGramInvSqrt_mul_self μ φ hW₁, Matrix.mul_assoc,
      reducedGramInvSqrt_mul_sqrt μ φ hW₁, Matrix.mul_one]
  rw [paperConstrainedLittleL2Target_def, hLinv, hE2inv]
  calc
    (cL⁻¹ • Lᵀ) * (empiricalE1 μ φ f grid)ᵀ * (c⁻¹ • (reducedGramMatrix μ φ)⁻¹) *
        reducedGramSqrt μ φ
        = (cL⁻¹ • Lᵀ) * (empiricalE1 μ φ f grid)ᵀ *
            (c⁻¹ • ((reducedGramMatrix μ φ)⁻¹ * reducedGramSqrt μ φ)) := by
          simp only [Matrix.mul_assoc, Matrix.smul_mul]
    _ = (cL⁻¹ * c⁻¹) • (Lᵀ * (empiricalE1 μ φ f grid)ᵀ * reducedGramInvSqrt μ φ) := by
          rw [hW_step, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul, mul_comm]

private lemma trace_eq_of_procrustesMaxTrace_pos_smul {n N : ℕ} (hnN : n ≤ N)
    (C : Matrix (Fin n) (Fin N) ℝ) {α : ℝ} (hα : 0 < α) :
    (C * (procrustesMaxTrace (α • C))ᵀ).trace = (C * (procrustesMaxTrace C)ᵀ).trace := by
  have hU₁ : procrustesMaxTrace (α • C) * (procrustesMaxTrace (α • C))ᵀ = 1 :=
    procrustesMaxTrace_mul_transpose hnN (α • C)
  have hU₂ : procrustesMaxTrace C * (procrustesMaxTrace C)ᵀ = 1 :=
    procrustesMaxTrace_mul_transpose hnN C
  have hle₁ : (C * (procrustesMaxTrace (α • C))ᵀ).trace ≤ (C * (procrustesMaxTrace C)ᵀ).trace :=
    trace_mul_transpose_le_procrustesMaxTrace hnN C hU₁
  have hscaled := trace_mul_transpose_le_procrustesMaxTrace hnN (α • C) hU₂
  simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at hscaled
  have hle₂ : (C * (procrustesMaxTrace C)ᵀ).trace ≤ (C * (procrustesMaxTrace (α • C))ᵀ).trace :=
    le_of_mul_le_mul_left hscaled hα
  exact le_antisymm hle₁ hle₂

/-- Under proportional Gram design `E₂ = c • W₁` (`0 < c`) and column-isotropic Cholesky factor
`Lᵀ * L = cL • 1` (`0 < cL`), `paperConstrainedLittleL2Coeff` achieves the exact same empirical
`l₂` error as `constrainedLittleL2Coeff`. -/
theorem paperConstrainedLittleL2Coeff_error_eq_of_proportional_iso {n N N_p : ℕ}
    (hnN : n ≤ N) (μ : Measure Ω) (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1)
    (hW₁ : ∀ i : Fin N, 0 < basisGramDiag μ φ i.succ)
    (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω) (L : Matrix (Fin n) (Fin n) ℝ)
    {c cL : ℝ} (hc : 0 < c) (hprop : empiricalE2 φ grid = c • reducedGramMatrix μ φ)
    (hcL : 0 < cL) (hiso : Lᵀ * L = cL • 1) :
    empiricalL2ErrorSq φ f grid (paperConstrainedLittleL2Coeff μ φ f grid L) =
      empiricalL2ErrorSq φ f grid (constrainedLittleL2Coeff μ φ f grid L) := by
  have hU_paper :
      paperConstrainedLittleL2Stiefel μ φ f grid L *
        (paperConstrainedLittleL2Stiefel μ φ f grid L)ᵀ = 1 := by
    rw [paperConstrainedLittleL2Stiefel_def]
    exact procrustesMaxTrace_mul_transpose hnN _
  rw [paperConstrainedLittleL2Coeff_def, constrainedLittleL2Coeff_def,
    empiricalL2ErrorSq_stiefel_of_proportional μ φ hφ0 hW₁ f grid L hprop hU_paper,
    empiricalL2ErrorSq_stiefel_of_proportional μ φ hφ0 hW₁ f grid L hprop
      (constrainedLittleL2Stiefel_mul_transpose hnN μ φ f grid L),
    paperConstrainedLittleL2Stiefel_def, constrainedLittleL2Stiefel_def,
    paperConstrainedLittleL2Target_eq_smul_of_proportional_iso μ φ hW₁ f grid L hc hprop hcL hiso,
    trace_eq_of_procrustesMaxTrace_pos_smul hnN _ (mul_pos (inv_pos.mpr hcL) (inv_pos.mpr hc))]

/-- **Global constrained `l₂` optimality of `paperConstrainedLittleL2Coeff` under proportional
Gram design and isotropic `L`**: when `n ≤ N`, `L * Lᵀ = covMatrix μ f`, `Lᵀ * L = cL • 1`
(`0 < cL`), and `empiricalE2 φ grid = c • W₁` (`0 < c`), `paperConstrainedLittleL2Coeff` minimizes
`empiricalL2ErrorSq φ f grid` over all moment-exact PCE coefficient matrices `F`. -/
theorem paperConstrainedLittleL2Coeff_optimal_of_proportional_iso
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n N N_p : ℕ} (hnN : n ≤ N) (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1)
    (hφ_lp : ∀ i, MemLp (φ i) 2 μ)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j → ∫ ω, φ i ω * φ j ω ∂μ = 0)
    (hW₁ : ∀ i : Fin N, 0 < basisGramDiag μ φ i.succ)
    (f : Ω → Fin n → ℝ) (hf : ∀ k, MemLp (fun ω ↦ f ω k) 2 μ) (grid : Fin N_p → Ω)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L * Lᵀ = covMatrix μ f)
    {c cL : ℝ} (hc : 0 < c) (hprop : empiricalE2 φ grid = c • reducedGramMatrix μ φ)
    (hcL : 0 < cL) (hiso : Lᵀ * L = cL • 1)
    (F : Matrix (Fin n) (Fin (N + 1)) ℝ)
    (hmean : expectVec μ (pcEval φ F) = expectVec μ f)
    (hsec : secondMomentMatrix μ (pcEval φ F) = secondMomentMatrix μ f) :
    empiricalL2ErrorSq φ f grid (paperConstrainedLittleL2Coeff μ φ f grid L) ≤
      empiricalL2ErrorSq φ f grid F := by
  rw [paperConstrainedLittleL2Coeff_error_eq_of_proportional_iso hnN μ φ hφ0 hW₁ f grid L
    hc hprop hcL hiso]
  exact constrainedLittleL2Coeff_optimal_of_proportional μ hnN φ hφ0 hφ_lp hφ_orth hW₁ f hf
    grid hL hprop F hmean hsec

/-- **Scalar constrained `l₂` optimality of `paperConstrainedLittleL2Coeff` (`n = 1`)**: for every
scalar output random variable (`n = 1`) with nonzero variance (`L ≠ 0`), positive polynomial order
`0 < N`, Cholesky factor `L` satisfying `L * Lᵀ = covMatrix μ f`, and proportional empirical Gram
design `empiricalE2 φ grid = c • W₁` (`0 < c`), `paperConstrainedLittleL2Coeff` is globally
`l₂`-optimal over all first- and second-moment-exact PCE coefficient matrices `F`. -/
theorem paperConstrainedLittleL2Coeff_optimal_scalar_of_proportional
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {N N_p : ℕ} (hN : 0 < N) (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1)
    (hφ_lp : ∀ i, MemLp (φ i) 2 μ)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j → ∫ ω, φ i ω * φ j ω ∂μ = 0)
    (hW₁ : ∀ i : Fin N, 0 < basisGramDiag μ φ i.succ)
    (f : Ω → Fin 1 → ℝ) (hf : ∀ k, MemLp (fun ω ↦ f ω k) 2 μ) (grid : Fin N_p → Ω)
    {L : Matrix (Fin 1) (Fin 1) ℝ} (hL : L * Lᵀ = covMatrix μ f) (hL_ne : L ≠ 0)
    {c : ℝ} (hc : 0 < c) (hprop : empiricalE2 φ grid = c • reducedGramMatrix μ φ)
    (F : Matrix (Fin 1) (Fin (N + 1)) ℝ)
    (hmean : expectVec μ (pcEval φ F) = expectVec μ f)
    (hsec : secondMomentMatrix μ (pcEval φ F) = secondMomentMatrix μ f) :
    empiricalL2ErrorSq φ f grid (paperConstrainedLittleL2Coeff μ φ f grid L) ≤
      empiricalL2ErrorSq φ f grid F := by
  have hL0 : L 0 0 ≠ 0 := by
    intro h0
    apply hL_ne
    ext i j
    fin_cases i
    fin_cases j
    exact h0
  have hcL : 0 < L 0 0 ^ 2 := sq_pos_of_ne_zero hL0
  have hiso : Lᵀ * L = (L 0 0 ^ 2) • 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, sq]
  exact paperConstrainedLittleL2Coeff_optimal_of_proportional_iso μ hN φ hφ0 hφ_lp hφ_orth hW₁
    f hf grid hL hc hprop hcL hiso F hmean hsec

private lemma quadratureMeasure_basis_props [MeasurableSingletonClass Ω]
    {M N : ℕ} (G_quad : Fin M → Ω) (w : Fin M → ℝ) (hw_nonneg : ∀ j, 0 ≤ w j)
    (hw_sum : ∑ j, w j = 1) (φ : Fin (N + 1) → Ω → ℝ)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j →
      ∑ m : Fin M, w m * (φ i (G_quad m) * φ j (G_quad m)) = 0)
    (hW₁ : ∀ i : Fin N, 0 < ∑ m : Fin M, w m * φ i.succ (G_quad m) ^ 2) :
    IsProbabilityMeasure (quadratureMeasure G_quad w) ∧
      (∀ i j : Fin (N + 1), i ≠ j →
        ∫ ω, φ i ω * φ j ω ∂(quadratureMeasure G_quad w) = 0) ∧
      (∀ i : Fin N, 0 < basisGramDiag (quadratureMeasure G_quad w) φ i.succ) := by
  refine ⟨isProbabilityMeasure_quadratureMeasure G_quad w hw_nonneg hw_sum, ?_, ?_⟩
  · intro i j hij
    rw [integral_quadratureMeasure G_quad w hw_nonneg]
    exact hφ_orth i j hij
  · intro i
    rw [basisGramDiag_quadratureMeasure G_quad w hw_nonneg]
    exact hW₁ i

private lemma quadratureMeasure_moment_eqs [MeasurableSingletonClass Ω]
    {M n N : ℕ} (G_quad : Fin M → Ω) (w : Fin M → ℝ) (hw_nonneg : ∀ j, 0 ≤ w j)
    (φ : Fin (N + 1) → Ω → ℝ) (f : Ω → Fin n → ℝ) (F : Matrix (Fin n) (Fin (N + 1)) ℝ)
    (hmean : (fun k ↦ ∑ m : Fin M, w m * pcEval φ F (G_quad m) k) =
      (fun k ↦ ∑ m : Fin M, w m * f (G_quad m) k))
    (hsec : (Matrix.of fun k l ↦ ∑ m : Fin M,
        w m * (pcEval φ F (G_quad m) k * pcEval φ F (G_quad m) l)) =
      (Matrix.of fun k l ↦ ∑ m : Fin M, w m * (f (G_quad m) k * f (G_quad m) l))) :
    expectVec (quadratureMeasure G_quad w) (pcEval φ F) =
        expectVec (quadratureMeasure G_quad w) f ∧
      secondMomentMatrix (quadratureMeasure G_quad w) (pcEval φ F) =
        secondMomentMatrix (quadratureMeasure G_quad w) f := by
  refine ⟨?_, ?_⟩
  · rw [expectVec_quadratureMeasure G_quad w hw_nonneg,
      expectVec_quadratureMeasure G_quad w hw_nonneg]
    exact hmean
  · rw [secondMomentMatrix_quadratureMeasure G_quad w hw_nonneg,
      secondMomentMatrix_quadratureMeasure G_quad w hw_nonneg]
    exact hsec

/-- **Discrete quadrature specialization (moment exactness)** of Theorem 3 (`\label{thm:bestl2}`,
`\eqn{sc:mean}`, `\eqn{sc:cov}`): given a finite quadrature grid `G_quad : Fin M → Ω` with
nonnegative weights `w` summing to `1` defining the reference moments, and a separate regression
grid `grid : Fin N_p → Ω`, `constrainedLittleL2Coeff (quadratureMeasure G_quad w) φ f grid L`
reproduces the exact discrete weighted first and second moments of `f` on `G_quad` whenever
`n ≤ N` and `L * Lᵀ = covMatrix (quadratureMeasure G_quad w) f`. -/
theorem constrainedLittleL2Coeff_momentExact_quadrature [MeasurableSingletonClass Ω]
    {M n N N_p : ℕ} (hnN : n ≤ N)
    (G_quad : Fin M → Ω) (w : Fin M → ℝ) (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1)
    (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j →
      ∑ m : Fin M, w m * (φ i (G_quad m) * φ j (G_quad m)) = 0)
    (hW₁ : ∀ i : Fin N, 0 < ∑ m : Fin M, w m * φ i.succ (G_quad m) ^ 2)
    (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω)
    {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L * Lᵀ = covMatrix (quadratureMeasure G_quad w) f) :
    let F_opt := constrainedLittleL2Coeff (quadratureMeasure G_quad w) φ f grid L
    (fun k ↦ ∑ m : Fin M, w m * pcEval φ F_opt (G_quad m) k) =
      (fun k ↦ ∑ m : Fin M, w m * f (G_quad m) k) ∧
    (Matrix.of fun k l ↦ ∑ m : Fin M,
        w m * (pcEval φ F_opt (G_quad m) k * pcEval φ F_opt (G_quad m) l)) =
      (Matrix.of fun k l ↦ ∑ m : Fin M, w m * (f (G_quad m) k * f (G_quad m) l)) := by
  obtain ⟨_, hφ_orth', hW₁'⟩ :=
    quadratureMeasure_basis_props G_quad w hw_nonneg hw_sum φ hφ_orth hW₁
  have hexact := constrainedLittleL2Coeff_momentExact (quadratureMeasure G_quad w) hnN φ hφ0
    (fun i ↦ memLp_quadratureMeasure G_quad w (φ i)) hφ_orth' hW₁' f
    (fun k ↦ memLp_quadratureMeasure G_quad w (fun ω ↦ f ω k)) grid hL
  refine ⟨?_, ?_⟩
  · rw [← expectVec_quadratureMeasure G_quad w hw_nonneg,
      ← expectVec_quadratureMeasure G_quad w hw_nonneg]
    exact hexact.1
  · rw [← secondMomentMatrix_quadratureMeasure G_quad w hw_nonneg,
      ← secondMomentMatrix_quadratureMeasure G_quad w hw_nonneg]
    exact hexact.2

/-- **Discrete quadrature specialization (global optimality)** of Theorem 3 (`\label{thm:bestl2}`,
`\eqn{sc:mean}`, `\eqn{sc:cov}`, `\eqn{LS_optim_prob}`): when reference moments are computed on a
finite quadrature grid `(G_quad, w)` (nonnegative weights summing to `1`) and regression is
performed on a separate grid `grid : Fin N_p → Ω` satisfying the proportional empirical Gram
condition `empiricalE2 φ grid = c • reducedGramMatrix (quadratureMeasure G_quad w) φ`,
`constrainedLittleL2Coeff (quadratureMeasure G_quad w) φ f grid L` minimizes
`empiricalL2ErrorSq φ f grid` over all coefficient matrices `F` matching the discrete weighted
first and second moments of `f` on `G_quad`. -/
theorem constrainedLittleL2Coeff_optimal_of_proportional_quadrature [MeasurableSingletonClass Ω]
    {M n N N_p : ℕ} (hnN : n ≤ N)
    (G_quad : Fin M → Ω) (w : Fin M → ℝ) (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1)
    (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j →
      ∑ m : Fin M, w m * (φ i (G_quad m) * φ j (G_quad m)) = 0)
    (hW₁ : ∀ i : Fin N, 0 < ∑ m : Fin M, w m * φ i.succ (G_quad m) ^ 2)
    (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω)
    {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L * Lᵀ = covMatrix (quadratureMeasure G_quad w) f)
    {c : ℝ}
    (hprop : empiricalE2 φ grid = c • reducedGramMatrix (quadratureMeasure G_quad w) φ)
    (F : Matrix (Fin n) (Fin (N + 1)) ℝ)
    (hmean : (fun k ↦ ∑ m : Fin M, w m * pcEval φ F (G_quad m) k) =
      (fun k ↦ ∑ m : Fin M, w m * f (G_quad m) k))
    (hsec : (Matrix.of fun k l ↦ ∑ m : Fin M,
        w m * (pcEval φ F (G_quad m) k * pcEval φ F (G_quad m) l)) =
      (Matrix.of fun k l ↦ ∑ m : Fin M, w m * (f (G_quad m) k * f (G_quad m) l))) :
    empiricalL2ErrorSq φ f grid
        (constrainedLittleL2Coeff (quadratureMeasure G_quad w) φ f grid L) ≤
      empiricalL2ErrorSq φ f grid F := by
  obtain ⟨_, hφ_orth', hW₁'⟩ :=
    quadratureMeasure_basis_props G_quad w hw_nonneg hw_sum φ hφ_orth hW₁
  obtain ⟨hmean', hsec'⟩ := quadratureMeasure_moment_eqs G_quad w hw_nonneg φ f F hmean hsec
  exact constrainedLittleL2Coeff_optimal_of_proportional (quadratureMeasure G_quad w) hnN φ hφ0
    (fun i ↦ memLp_quadratureMeasure G_quad w (φ i)) hφ_orth' hW₁' f
    (fun k ↦ memLp_quadratureMeasure G_quad w (fun ω ↦ f ω k)) grid hL hprop F hmean' hsec'

/-- Discrete quadrature specialization (moment exactness) for `paperConstrainedLittleL2Coeff`:
given a finite quadrature grid `G_quad : Fin M → Ω` with nonnegative weights `w` summing to `1`
defining the reference moments, and a separate regression grid `grid : Fin N_p → Ω`,
`paperConstrainedLittleL2Coeff (quadratureMeasure G_quad w) φ f grid L` reproduces the exact
discrete weighted first and second moments of `f` on `G_quad` whenever `n ≤ N`, `L` and
`empiricalE2 φ grid` are nonsingular, and `L * Lᵀ = covMatrix (quadratureMeasure G_quad w) f`. -/
theorem paperConstrainedLittleL2Coeff_momentExact_quadrature [MeasurableSingletonClass Ω]
    {M n N N_p : ℕ} (hnN : n ≤ N)
    (G_quad : Fin M → Ω) (w : Fin M → ℝ) (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1)
    (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j →
      ∑ m : Fin M, w m * (φ i (G_quad m) * φ j (G_quad m)) = 0)
    (hW₁ : ∀ i : Fin N, 0 < ∑ m : Fin M, w m * φ i.succ (G_quad m) ^ 2)
    (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL_det : IsUnit L.det)
    (hE₂_det : IsUnit (empiricalE2 φ grid).det)
    (hL : L * Lᵀ = covMatrix (quadratureMeasure G_quad w) f) :
    let F_opt := paperConstrainedLittleL2Coeff (quadratureMeasure G_quad w) φ f grid L
    (fun k ↦ ∑ m : Fin M, w m * pcEval φ F_opt (G_quad m) k) =
      (fun k ↦ ∑ m : Fin M, w m * f (G_quad m) k) ∧
    (Matrix.of fun k l ↦ ∑ m : Fin M,
        w m * (pcEval φ F_opt (G_quad m) k * pcEval φ F_opt (G_quad m) l)) =
      (Matrix.of fun k l ↦ ∑ m : Fin M, w m * (f (G_quad m) k * f (G_quad m) l)) := by
  obtain ⟨_, hφ_orth', hW₁'⟩ :=
    quadratureMeasure_basis_props G_quad w hw_nonneg hw_sum φ hφ_orth hW₁
  have hexact := paperConstrainedLittleL2Coeff_momentExact (quadratureMeasure G_quad w) hnN φ hφ0
    (fun i ↦ memLp_quadratureMeasure G_quad w (φ i)) hφ_orth' hW₁' f
    (fun k ↦ memLp_quadratureMeasure G_quad w (fun ω ↦ f ω k)) grid hL_det hE₂_det hL
  refine ⟨?_, ?_⟩
  · rw [← expectVec_quadratureMeasure G_quad w hw_nonneg,
      ← expectVec_quadratureMeasure G_quad w hw_nonneg]
    exact hexact.1
  · rw [← secondMomentMatrix_quadratureMeasure G_quad w hw_nonneg,
      ← secondMomentMatrix_quadratureMeasure G_quad w hw_nonneg]
    exact hexact.2

/-- Discrete quadrature specialization (global constrained `l₂` optimality under proportional Gram
design and isotropic `L`) for `paperConstrainedLittleL2Coeff`: when reference moments are computed
on a finite quadrature grid `(G_quad, w)` (nonnegative weights summing to `1`) and regression is
performed on a separate grid `grid : Fin N_p → Ω` satisfying
`empiricalE2 φ grid = c • reducedGramMatrix (quadratureMeasure G_quad w) φ` (`0 < c`) with
`Lᵀ * L = cL • 1` (`0 < cL`),
`paperConstrainedLittleL2Coeff (quadratureMeasure G_quad w) φ f grid L` minimizes
`empiricalL2ErrorSq φ f grid` over all coefficient matrices `F` matching the discrete weighted
first and second moments of `f` on `G_quad`. -/
theorem paperConstrainedLittleL2Coeff_optimal_of_proportional_iso_quadrature
    [MeasurableSingletonClass Ω] {M n N N_p : ℕ} (hnN : n ≤ N)
    (G_quad : Fin M → Ω) (w : Fin M → ℝ) (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1)
    (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j →
      ∑ m : Fin M, w m * (φ i (G_quad m) * φ j (G_quad m)) = 0)
    (hW₁ : ∀ i : Fin N, 0 < ∑ m : Fin M, w m * φ i.succ (G_quad m) ^ 2)
    (f : Ω → Fin n → ℝ) (grid : Fin N_p → Ω)
    {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L * Lᵀ = covMatrix (quadratureMeasure G_quad w) f)
    {c cL : ℝ} (hc : 0 < c)
    (hprop : empiricalE2 φ grid = c • reducedGramMatrix (quadratureMeasure G_quad w) φ)
    (hcL : 0 < cL) (hiso : Lᵀ * L = cL • 1)
    (F : Matrix (Fin n) (Fin (N + 1)) ℝ)
    (hmean : (fun k ↦ ∑ m : Fin M, w m * pcEval φ F (G_quad m) k) =
      (fun k ↦ ∑ m : Fin M, w m * f (G_quad m) k))
    (hsec : (Matrix.of fun k l ↦ ∑ m : Fin M,
        w m * (pcEval φ F (G_quad m) k * pcEval φ F (G_quad m) l)) =
      (Matrix.of fun k l ↦ ∑ m : Fin M, w m * (f (G_quad m) k * f (G_quad m) l))) :
    empiricalL2ErrorSq φ f grid
        (paperConstrainedLittleL2Coeff (quadratureMeasure G_quad w) φ f grid L) ≤
      empiricalL2ErrorSq φ f grid F := by
  obtain ⟨_, hφ_orth', hW₁'⟩ :=
    quadratureMeasure_basis_props G_quad w hw_nonneg hw_sum φ hφ_orth hW₁
  obtain ⟨hmean', hsec'⟩ := quadratureMeasure_moment_eqs G_quad w hw_nonneg φ f F hmean hsec
  exact paperConstrainedLittleL2Coeff_optimal_of_proportional_iso (quadratureMeasure G_quad w) hnN
    φ hφ0 (fun i ↦ memLp_quadratureMeasure G_quad w (φ i)) hφ_orth' hW₁' f
    (fun k ↦ memLp_quadratureMeasure G_quad w (fun ω ↦ f ω k)) grid hL hc hprop hcL hiso F
    hmean' hsec'

/-- Discrete quadrature specialization (scalar constrained `l₂` optimality) for
`paperConstrainedLittleL2Coeff`: for a scalar output (`n = 1`) with `L ≠ 0`, `0 < N`, and
proportional empirical Gram design
`empiricalE2 φ grid = c • reducedGramMatrix (quadratureMeasure G_quad w) φ` (`0 < c`),
`paperConstrainedLittleL2Coeff (quadratureMeasure G_quad w) φ f grid L` minimizes
`empiricalL2ErrorSq φ f grid` over all coefficient matrices `F` matching the discrete weighted
first and second moments of `f` on `G_quad`. -/
theorem paperConstrainedLittleL2Coeff_optimal_scalar_of_proportional_quadrature
    [MeasurableSingletonClass Ω] {M N N_p : ℕ} (hN : 0 < N)
    (G_quad : Fin M → Ω) (w : Fin M → ℝ) (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1)
    (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j →
      ∑ m : Fin M, w m * (φ i (G_quad m) * φ j (G_quad m)) = 0)
    (hW₁ : ∀ i : Fin N, 0 < ∑ m : Fin M, w m * φ i.succ (G_quad m) ^ 2)
    (f : Ω → Fin 1 → ℝ) (grid : Fin N_p → Ω)
    {L : Matrix (Fin 1) (Fin 1) ℝ}
    (hL : L * Lᵀ = covMatrix (quadratureMeasure G_quad w) f) (hL_ne : L ≠ 0)
    {c : ℝ} (hc : 0 < c)
    (hprop : empiricalE2 φ grid = c • reducedGramMatrix (quadratureMeasure G_quad w) φ)
    (F : Matrix (Fin 1) (Fin (N + 1)) ℝ)
    (hmean : (fun k ↦ ∑ m : Fin M, w m * pcEval φ F (G_quad m) k) =
      (fun k ↦ ∑ m : Fin M, w m * f (G_quad m) k))
    (hsec : (Matrix.of fun k l ↦ ∑ m : Fin M,
        w m * (pcEval φ F (G_quad m) k * pcEval φ F (G_quad m) l)) =
      (Matrix.of fun k l ↦ ∑ m : Fin M, w m * (f (G_quad m) k * f (G_quad m) l))) :
    empiricalL2ErrorSq φ f grid
        (paperConstrainedLittleL2Coeff (quadratureMeasure G_quad w) φ f grid L) ≤
      empiricalL2ErrorSq φ f grid F := by
  have hL0 : L 0 0 ≠ 0 := by
    intro h0
    apply hL_ne
    ext i j
    fin_cases i
    fin_cases j
    exact h0
  have hcL : 0 < L 0 0 ^ 2 := sq_pos_of_ne_zero hL0
  have hiso : Lᵀ * L = (L 0 0 ^ 2) • 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, sq]
  exact paperConstrainedLittleL2Coeff_optimal_of_proportional_iso_quadrature hN G_quad w
    hw_nonneg hw_sum φ hφ0 hφ_orth hW₁ f grid hL hc hprop hcL hiso F hmean hsec

end ConstrainedLittleL2

end Papers.arxiv_2606_07912
