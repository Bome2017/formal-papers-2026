module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Vävinggren, Francis Bach,
   André M. H. Teixeira, Dave Zachariah, and Antônio H. Ribeiro, "A Robust Optimization
   Approach to Sparse Principal Component Analysis", arXiv:2606.03553 (v1),
   https://arxiv.org/abs/2606.03553.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.Probability.SpikedSampleCovariance.PopulationCovariance
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2606_03553.Formulation
public import TauCeti.Analysis.Matrix.SampleSecondMoment

/-!
# Spiked Covariance Carriers and Deterministic Estimation Error Bound (`arXiv:2606.03553v1`)

This module formalizes the spiked covariance data model carriers, matrix max-norm and quadratic
form inequalities, quadratic discriminant lemmas, and the deterministic finite-sample estimation
error bound for the Adversarial PCA empirical risk minimizer from David Vävinggren, Francis Bach,
André M. H. Teixeira, Dave Zachariah, and Antônio H. Ribeiro, *A Robust Optimization Approach to
Sparse Principal Component Analysis* (`arXiv:2606.03553v1`).

## Main declarations

* `quadForm`: real matrix quadratic form $v^\top M v$, with linearity in $M$ and
  nonnegativity/positivity under `Matrix.PosSemidef` and `Matrix.PosDef`.
* `empiricalCovMatrix`: empirical sample covariance matrix $\widehat{\Sigma} = \frac{1}{n} X^\top X$
  defined via `Matrix.sampleCovariance` (and bridged to `TauCeti.sampleSecondMoment`), with its
  quadratic form identity and positive semidefiniteness.
* `spikedCovMatrix`, `multiSpikedCovMatrix`, `spectralCovMatrix`: rank-$1$
  (`Matrix.spikedCovariance`), rank-$k$ (`Matrix.multiSpikedCovariance`), and full
  orthogonal-spectral population covariance matrices with positive (semi)definiteness and
  eigenstructure identities.
* `matrixMaxNorm`: entrywise $\ell_\infty$ matrix norm $\|M\|_\infty = \max_{j,k} |M_{jk}|$,
  quadratic-form Hölder inequality $|v^\top M v| \le \|M\|_\infty \|v\|_1^2$, and outer-product
  norm identity $\|u v^\top\|_\infty = \|u\|_\infty \|v\|_\infty$.
* `quad_discriminant_nonpos_of_forall_nonneg`, `quad_discriminant_nonneg_of_exists_nonpos`,
  `quad_shifted_sub_eq`, `quad_shifted_le_of_nonpos`: univariate quadratic discriminant and
  majorization lemmas for $f(x) = x^2 - b x - c$ and $g(x) = x^2 - b^2 - 2c$.
* `meanAdvPCARisk_sub_eq`, `advPCA_discriminant_ineq`, `advPCA_risk_diff_upper_bound`:
  exact algebraic decomposition of $\widehat{\mathcal{R}}_\delta(\beta_*) -
  \widehat{\mathcal{R}}_\delta(\widehat{\beta})$, discriminant nonnegativity inequality, and
  empirical risk difference bound.
* `advPCA_estimation_error_bound`, `advPCA_spiked_estimation_error_bound`,
  `advPCA_spiked_estimation_error_l1_bound`: deterministic upper bounds on the squared
  $\Sigma_*$-norm estimation error $\|\widehat{\beta} - \beta_*\|_{\Sigma_*}^2$.
* `exists_nontrivial_prop6_witness`: explicit $3 \times 3$ non-degenerate intended-domain witness.

## Source correspondence

Corresponds to `main_preprint.tex` (`arXiv:2606.03553v1`),
Section 6 (Proposition 6), Section 7, Appendix A.2, and Appendix B.6:
* Appendix A.2 (lines 691--695) and Section 7 (line 493):
  `spikedCovMatrix`, `spikedCovMatrix_posSemidef`, `spikedCovMatrix_posDef`,
  `spikedCovMatrix_mulVec_self`, `spikedCovMatrix_mulVec_of_dotProduct_eq_zero`,
  `multiSpikedCovMatrix`, `spectralCovMatrix`, `spectralCovMatrix_posSemidef`,
  `spectralCovMatrix_mulVec_col`.
* Section 6 (Proposition 6) and Appendix B.6 (lines 1303, 1353, 1389, 1474):
  `quadForm`, `empiricalCovMatrix`, `quadForm_empiricalCovMatrix`, `matrixMaxNorm`,
  `abs_quadForm_le_matrixMaxNorm_mul_l1_sq`, `quadForm_le_matrixMaxNorm_mul_l1_sq`,
  `matrixMaxNorm_vecMulVec`, `matrixMaxNorm_vecMulVec_self`.
* Appendix B.6 Lemma 2 (lines 1243--1252):
  `quad_discriminant_nonpos_of_forall_nonneg`, `forall_quad_nonneg_iff`,
  `quad_discriminant_nonneg_of_exists_nonpos`, `exists_quad_nonpos_iff`.
* Appendix B.6 discriminant inequality (line 1255): `advPCA_discriminant_ineq`.
* Appendix B.6 Lemma 3 (unlabelled quadratic shift lemma, lines 1258--1281):
  `quad_shifted_sub_eq`, `quad_shifted_le_of_nonpos`,
  `quad_discriminant_nonneg_and_shifted_le_of_nonpos`.
* Proposition 6 (lines 480--485) and Appendix B.6 proof (lines 1209--1305):
  `meanAdvPCARisk_sub_eq`, `advPCA_risk_diff_upper_bound`, `advPCA_estimation_error_bound`,
  `advPCA_spiked_estimation_error_bound`, `advPCA_spiked_estimation_error_l1_bound`.
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2606_03553

/-! ### 1. Quadratic forms and covariance matrix carriers -/

private lemma vecMulVec_mulVec_eq_smul {d : ℕ} (u w v : Fin d → ℝ) :
    Matrix.vecMulVec u w *ᵥ v = (w ⬝ᵥ v) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Real quadratic form $v^\top M v$ associated with a square matrix `M : Matrix (Fin d) (Fin d) ℝ`
and vector `v : Fin d → ℝ`. -/
def quadForm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) : ℝ := v ⬝ᵥ (M *ᵥ v)

/-- Definitional equality for `quadForm`. -/
lemma quadForm_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    quadForm M v = v ⬝ᵥ (M *ᵥ v) := by rfl

@[simp]
lemma quadForm_zero_right {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : quadForm M 0 = 0 := by
  rw [quadForm_def, Matrix.mulVec_zero, dotProduct_zero]

@[simp]
lemma quadForm_one {d : ℕ} (v : Fin d → ℝ) :
    quadForm (1 : Matrix (Fin d) (Fin d) ℝ) v = l2VecNormSq v := by
  rw [quadForm_def, Matrix.one_mulVec, l2VecNormSq_eq_dotProduct]

/-- Additivity of `quadForm` in the matrix argument. -/
lemma quadForm_add {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    quadForm (M + N) v = quadForm M v + quadForm N v := by
  rw [quadForm_def, quadForm_def, quadForm_def, Matrix.add_mulVec, dotProduct_add]

/-- Subtraction identity for `quadForm` in the matrix argument. -/
lemma quadForm_sub {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    quadForm (M - N) v = quadForm M v - quadForm N v := by
  rw [quadForm_def, quadForm_def, quadForm_def, Matrix.sub_mulVec, dotProduct_sub]

/-- Scalar-multiplication homogeneity of `quadForm` in the matrix argument. -/
lemma quadForm_smul_left {d : ℕ} (c : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    quadForm (c • M) v = c * quadForm M v := by
  rw [quadForm_def, quadForm_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Evaluation of `quadForm` on a rank-$1$ outer product `Matrix.vecMulVec u w`. -/
lemma quadForm_vecMulVec {d : ℕ} (u w v : Fin d → ℝ) :
    quadForm (Matrix.vecMulVec u w) v = (v ⬝ᵥ u) * (w ⬝ᵥ v) := by
  rw [quadForm_def, vecMulVec_mulVec_eq_smul, dotProduct_smul, smul_eq_mul, mul_comm]

/-- Nonnegativity of `quadForm M v` when `M` is positive semidefinite. -/
theorem quadForm_nonneg_of_posSemidef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (v : Fin d → ℝ) : 0 ≤ quadForm M v := by
  rw [quadForm_def]; simpa using hM.dotProduct_mulVec_nonneg v

/-- Strict positivity of `quadForm M v` for nonzero `v` when `M` is positive definite. -/
theorem quadForm_pos_of_posDef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) {v : Fin d → ℝ} (hv : v ≠ 0) : 0 < quadForm M v := by
  rw [quadForm_def]; simpa using hM.dotProduct_mulVec_pos hv

/-- Empirical sample covariance matrix $\widehat{\Sigma} = \frac{1}{n} X^\top X$ defined via
`Matrix.sampleCovariance Xᵀ`. -/
def empiricalCovMatrix {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.sampleCovariance Xᵀ

/-- Exact identification of `empiricalCovMatrix X` with `Matrix.sampleCovariance Xᵀ`. -/
lemma empiricalCovMatrix_eq_sampleCovariance {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    empiricalCovMatrix X = Matrix.sampleCovariance Xᵀ := by rfl

/-- Exact identification of `empiricalCovMatrix X` with `TauCeti.sampleSecondMoment X`. -/
lemma empiricalCovMatrix_eq_sampleSecondMoment {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    empiricalCovMatrix X = TauCeti.sampleSecondMoment X := by
  rw [empiricalCovMatrix_eq_sampleCovariance, Matrix.sampleCovariance_eq_sampleSecondMoment]
  rfl

/-- Definitional equality for `empiricalCovMatrix`. -/
lemma empiricalCovMatrix_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    empiricalCovMatrix X = (1 / (n : ℝ)) • (Xᵀ * X) := by
  rw [empiricalCovMatrix_eq_sampleCovariance, Matrix.sampleCovariance_def]
  simp

@[simp]
lemma empiricalCovMatrix_apply {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (j k : Fin d) :
    empiricalCovMatrix X j k = (1 / (n : ℝ)) * ∑ i : Fin n, X i j * X i k := by
  rw [empiricalCovMatrix_def]; simp [Matrix.mul_apply]

/-- Quadratic form of `empiricalCovMatrix X` equals $\frac{1}{n} \|X v\|_2^2$. -/
theorem quadForm_empiricalCovMatrix {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (v : Fin d → ℝ) :
    quadForm (empiricalCovMatrix X) v = (1 / (n : ℝ)) * l2VecNormSq (X *ᵥ v) := by
  rw [empiricalCovMatrix_def, quadForm_smul_left, quadForm_def, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, l2VecNormSq_eq_dotProduct]

/-- Positive semidefiniteness of `empiricalCovMatrix X` inherited from
`Matrix.posSemidef_sampleCovariance`. -/
theorem empiricalCovMatrix_posSemidef {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    (empiricalCovMatrix X).PosSemidef :=
  Matrix.posSemidef_sampleCovariance Xᵀ

/-- Symmetry (`Matrix.IsHermitian`) of `empiricalCovMatrix X` inherited from
`Matrix.isHermitian_sampleCovariance`. -/
theorem empiricalCovMatrix_isHermitian {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    (empiricalCovMatrix X).IsHermitian :=
  Matrix.isHermitian_sampleCovariance Xᵀ

/-- Rank-$1$ spiked population covariance matrix $\Sigma_* = \tau \beta_* \beta_*^\top + I_d$
defined via `Matrix.spikedCovariance 1 τ βStar`. -/
def spikedCovMatrix {d : ℕ} (τ : ℝ) (βStar : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.spikedCovariance 1 τ βStar

/-- Exact identification of `spikedCovMatrix τ βStar` with
`Matrix.spikedCovariance 1 τ βStar`. -/
lemma spikedCovMatrix_eq_spikedCovariance {d : ℕ} (τ : ℝ) (βStar : Fin d → ℝ) :
    spikedCovMatrix τ βStar = Matrix.spikedCovariance 1 τ βStar := by rfl

/-- Definitional equality for `spikedCovMatrix`. -/
lemma spikedCovMatrix_def {d : ℕ} (τ : ℝ) (βStar : Fin d → ℝ) :
    spikedCovMatrix τ βStar = τ • Matrix.vecMulVec βStar βStar + 1 := by
  rw [spikedCovMatrix_eq_spikedCovariance, Matrix.spikedCovariance_def, add_comm]
  simp [star_trivial]

@[simp]
lemma spikedCovMatrix_apply {d : ℕ} (τ : ℝ) (βStar : Fin d → ℝ) (j k : Fin d) :
    spikedCovMatrix τ βStar j k = τ * (βStar j * βStar k) + if j = k then 1 else 0 := by
  rw [spikedCovMatrix_def]; simp [Matrix.vecMulVec_apply, Matrix.one_apply]

/-- Quadratic form of `spikedCovMatrix τ βStar` evaluated at `v`. -/
theorem quadForm_spikedCovMatrix {d : ℕ} (τ : ℝ) (βStar v : Fin d → ℝ) :
    quadForm (spikedCovMatrix τ βStar) v = τ * (βStar ⬝ᵥ v) ^ 2 + l2VecNormSq v := by
  rw [spikedCovMatrix_def, quadForm_add, quadForm_smul_left, quadForm_vecMulVec, quadForm_one,
    dotProduct_comm v βStar, sq]

/-- Symmetry (`Matrix.IsHermitian`) of `spikedCovMatrix τ βStar` inherited from
`Matrix.isHermitian_spikedCovariance`. -/
theorem spikedCovMatrix_isHermitian {d : ℕ} (τ : ℝ) (βStar : Fin d → ℝ) :
    (spikedCovMatrix τ βStar).IsHermitian :=
  Matrix.isHermitian_spikedCovariance 1 τ βStar

/-- Positive semidefiniteness of `spikedCovMatrix τ βStar` for $\tau \ge 0$ inherited from
`Matrix.posSemidef_spikedCovariance`. -/
theorem spikedCovMatrix_posSemidef {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (βStar : Fin d → ℝ) :
    (spikedCovMatrix τ βStar).PosSemidef :=
  Matrix.posSemidef_spikedCovariance zero_le_one
    (add_nonneg zero_le_one (mul_nonneg hτ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))

/-- Strict positive definiteness of `spikedCovMatrix τ βStar` for $\tau \ge 0$ inherited from
`Matrix.posDef_spikedCovariance`. -/
theorem spikedCovMatrix_posDef {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (βStar : Fin d → ℝ) :
    (spikedCovMatrix τ βStar).PosDef :=
  Matrix.posDef_spikedCovariance zero_lt_one
    (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg hτ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))

/-- Principal eigenvector identity for `spikedCovMatrix`: when $\|\beta_*\|_2^2 = 1$,
$(\tau \beta_* \beta_*^\top + I_d) \beta_* = (1 + \tau) \beta_*$. -/
theorem spikedCovMatrix_mulVec_self {d : ℕ} (τ : ℝ) {βStar : Fin d → ℝ}
    (hβ : l2VecNormSq βStar = 1) :
    spikedCovMatrix τ βStar *ᵥ βStar = (1 + τ) • βStar := by
  rw [l2VecNormSq_eq_dotProduct] at hβ
  rw [spikedCovMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec_eq_smul,
    hβ, one_smul, Matrix.one_mulVec, add_smul, one_smul, add_comm]

/-- Ambient unit-eigenvalue identity for `spikedCovMatrix`: for every vector $u$ orthogonal to
$\beta_*$, $(\tau \beta_* \beta_*^\top + I_d) u = u$. -/
theorem spikedCovMatrix_mulVec_of_dotProduct_eq_zero {d : ℕ} (τ : ℝ) {βStar u : Fin d → ℝ}
    (horth : βStar ⬝ᵥ u = 0) : spikedCovMatrix τ βStar *ᵥ u = u := by
  rw [spikedCovMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec_eq_smul,
    horth, zero_smul, smul_zero, zero_add, Matrix.one_mulVec]

/-- Uniqueness of the $(1 + \tau)$-eigenspace of `spikedCovMatrix τ βStar` when $\tau > 0$ and
$\|\beta_*\|_2^2 = 1$: a vector $u$ satisfies $\Sigma_* u = (1 + \tau) u$ if and only if $u$ is a
scalar multiple of $\beta_*$. -/
theorem spikedCovMatrix_mulVec_eq_one_add_smul_iff {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {βStar : Fin d → ℝ} (hβ : l2VecNormSq βStar = 1) (u : Fin d → ℝ) :
    spikedCovMatrix τ βStar *ᵥ u = (1 + τ) • u ↔ u = (βStar ⬝ᵥ u) • βStar := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ by rw [hu, Matrix.mulVec_smul, spikedCovMatrix_mulVec_self τ hβ,
    smul_comm]⟩
  rw [spikedCovMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec_eq_smul,
    Matrix.one_mulVec, smul_smul, add_smul, one_smul, add_comm _ u] at hu
  have hsmul : (τ * (βStar ⬝ᵥ u)) • βStar = τ • u := add_left_cancel hu
  ext i
  have hi : (τ * (βStar ⬝ᵥ u)) * βStar i = τ * u i := by
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun hsmul i
  exact (mul_left_cancel₀ hτ.ne' (by linarith : τ * ((βStar ⬝ᵥ u) * βStar i) = τ * u i)).symm

/-- Multi-spiked population covariance matrix
$\Sigma_* = I_d + \sum_{j=1}^k \tau_j \beta_{*j} \beta_{*j}^\top$ defined via
`Matrix.multiSpikedCovariance`. -/
def multiSpikedCovMatrix {d k : ℕ} (τ : Fin k → ℝ) (BStar : Fin k → Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.multiSpikedCovariance 1 τ (Matrix.of fun i j ↦ BStar j i)

/-- Exact identification of `multiSpikedCovMatrix τ BStar` with
`Matrix.multiSpikedCovariance`. -/
lemma multiSpikedCovMatrix_eq_multiSpikedCovariance {d k : ℕ} (τ : Fin k → ℝ)
    (BStar : Fin k → Fin d → ℝ) :
    multiSpikedCovMatrix τ BStar =
      Matrix.multiSpikedCovariance 1 τ (Matrix.of fun i j ↦ BStar j i) := by rfl

/-- Definitional equality for `multiSpikedCovMatrix`. -/
lemma multiSpikedCovMatrix_def {d k : ℕ} (τ : Fin k → ℝ) (BStar : Fin k → Fin d → ℝ) :
    multiSpikedCovMatrix τ BStar =
      1 + ∑ j : Fin k, τ j • Matrix.vecMulVec (BStar j) (BStar j) := by
  ext i j
  simp [multiSpikedCovMatrix_eq_multiSpikedCovariance, Matrix.multiSpikedCovariance_apply,
    Matrix.one_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Positive semidefiniteness of `multiSpikedCovMatrix τ BStar` when $\tau_j \ge 0$ for all $j$
inherited from `Matrix.posSemidef_multiSpikedCovariance`. -/
theorem multiSpikedCovMatrix_posSemidef {d k : ℕ} {τ : Fin k → ℝ}
    (hτ : ∀ j : Fin k, 0 ≤ τ j) (BStar : Fin k → Fin d → ℝ) :
    (multiSpikedCovMatrix τ BStar).PosSemidef :=
  Matrix.posSemidef_multiSpikedCovariance zero_le_one hτ _

/-- Strict positive definiteness of `multiSpikedCovMatrix τ BStar` when $\tau_j \ge 0$ for all
$j$. -/
theorem multiSpikedCovMatrix_posDef {d k : ℕ} {τ : Fin k → ℝ}
    (hτ : ∀ j : Fin k, 0 ≤ τ j) (BStar : Fin k → Fin d → ℝ) :
    (multiSpikedCovMatrix τ BStar).PosDef := by
  rw [multiSpikedCovMatrix_def]
  refine Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_sum Finset.univ ?_)
  intro j _
  have hvec : (Matrix.vecMulVec (BStar j) (BStar j)).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star (BStar j)
  exact hvec.smul (hτ j)

/-- Full spectral covariance matrix $\Sigma_* = V \mathrm{diag}(\lambda) V^\top$. -/
def spectralCovMatrix {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ := V * Matrix.diagonal lam * Vᵀ

/-- Definitional equality for `spectralCovMatrix`. -/
lemma spectralCovMatrix_def {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ) :
    spectralCovMatrix V lam = V * Matrix.diagonal lam * Vᵀ := by rfl

/-- Symmetry (`Matrix.IsHermitian`) of `spectralCovMatrix V lam`. -/
theorem spectralCovMatrix_isHermitian {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ)
    (lam : Fin d → ℝ) : (spectralCovMatrix V lam).IsHermitian := by
  rw [spectralCovMatrix_def, Matrix.IsHermitian]; simp [Matrix.mul_assoc]

/-- Positive semidefiniteness of `spectralCovMatrix V lam` for nonnegative spectrum
$\lambda_j \ge 0$. -/
theorem spectralCovMatrix_posSemidef {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ)
    {lam : Fin d → ℝ} (hlam : ∀ j : Fin d, 0 ≤ lam j) :
    (spectralCovMatrix V lam).PosSemidef := by
  rw [spectralCovMatrix_def]
  simpa using (Matrix.PosSemidef.diagonal hlam).mul_mul_conjTranspose_same V

/-- Eigenvector identity for the columns of an orthogonal matrix $V \in O(d)$ under
`spectralCovMatrix V lam`. -/
theorem spectralCovMatrix_mulVec_col {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin d) ℝ) (lam : Fin d → ℝ) (j : Fin d) :
    spectralCovMatrix V lam *ᵥ (fun i ↦ V i j) = lam j • (fun i ↦ V i j) := by
  have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hV
  have hcol : Vᵀ *ᵥ (fun i ↦ V i j) = Pi.single j 1 := by
    ext r
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply,
      eq_comm] using congrFun (congrFun hVtV r) j
  rw [spectralCovMatrix_def, ← Matrix.mulVec_mulVec, hcol, ← Matrix.mulVec_mulVec]
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply, mul_comm]

/-! ### 2. Entrywise matrix max-norm and quadratic-form Hölder bound -/

/-- Entrywise $\ell_\infty$ matrix norm $\|M\|_\infty = \max_{j,k} |M_{jk}|$ defined via
`PiLp ⊤` on `Fin m × Fin k`. -/
def matrixMaxNorm {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) : ℝ :=
  ‖WithLp.toLp ⊤ (fun p : Fin m × Fin k ↦ M p.1 p.2)‖

/-- Definitional equality for `matrixMaxNorm`. -/
lemma matrixMaxNorm_def {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) :
    matrixMaxNorm M = ‖WithLp.toLp ⊤ (fun p : Fin m × Fin k ↦ M p.1 p.2)‖ := by rfl

/-- Nonnegativity of `matrixMaxNorm`. -/
lemma matrixMaxNorm_nonneg {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) : 0 ≤ matrixMaxNorm M := by
  rw [matrixMaxNorm_def]; exact norm_nonneg _

@[simp]
lemma matrixMaxNorm_zero {m k : ℕ} : matrixMaxNorm (0 : Matrix (Fin m) (Fin k) ℝ) = 0 := by
  rw [matrixMaxNorm_def, PiLp.norm_toLp]; exact norm_zero

/-- Every entry's absolute value is bounded above by `matrixMaxNorm`. -/
lemma abs_apply_le_matrixMaxNorm {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    (i : Fin m) (j : Fin k) : |M i j| ≤ matrixMaxNorm M := by
  rw [matrixMaxNorm_def, PiLp.norm_toLp, ← Real.norm_eq_abs]
  exact norm_le_pi_norm (fun p : Fin m × Fin k ↦ M p.1 p.2) (i, j)

/-- Characterization of `matrixMaxNorm M ≤ c` for `0 ≤ c`. -/
lemma matrixMaxNorm_le_iff {m k : ℕ} {M : Matrix (Fin m) (Fin k) ℝ} {c : ℝ} (hc : 0 ≤ c) :
    matrixMaxNorm M ≤ c ↔ ∀ (i : Fin m) (j : Fin k), |M i j| ≤ c := by
  rw [matrixMaxNorm_def, PiLp.norm_toLp, pi_norm_le_iff_of_nonneg hc]
  simp only [Prod.forall, Real.norm_eq_abs]

/-- Invariance of `matrixMaxNorm` under matrix transposition. -/
@[simp]
lemma matrixMaxNorm_transpose {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) :
    matrixMaxNorm Mᵀ = matrixMaxNorm M :=
  le_antisymm ((matrixMaxNorm_le_iff (matrixMaxNorm_nonneg M)).mpr fun j i ↦
    abs_apply_le_matrixMaxNorm M i j)
    ((matrixMaxNorm_le_iff (matrixMaxNorm_nonneg Mᵀ)).mpr fun i j ↦
      abs_apply_le_matrixMaxNorm Mᵀ j i)

/-- Invariance of `matrixMaxNorm` under negation. -/
@[simp]
lemma matrixMaxNorm_neg {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) :
    matrixMaxNorm (-M) = matrixMaxNorm M := by
  rw [matrixMaxNorm_def, matrixMaxNorm_def, PiLp.norm_toLp, PiLp.norm_toLp]
  exact norm_neg (fun p : Fin m × Fin k ↦ M p.1 p.2)

/-- Subadditivity (triangle inequality) of `matrixMaxNorm`. -/
lemma matrixMaxNorm_add_le {m k : ℕ} (M N : Matrix (Fin m) (Fin k) ℝ) :
    matrixMaxNorm (M + N) ≤ matrixMaxNorm M + matrixMaxNorm N := by
  rw [matrixMaxNorm_def, matrixMaxNorm_def, matrixMaxNorm_def,
    PiLp.norm_toLp, PiLp.norm_toLp, PiLp.norm_toLp]
  exact norm_add_le (fun p : Fin m × Fin k ↦ M p.1 p.2) (fun p : Fin m × Fin k ↦ N p.1 p.2)

/-- Triangle inequality for `matrixMaxNorm (M - N)`. -/
lemma matrixMaxNorm_sub_le {m k : ℕ} (M N : Matrix (Fin m) (Fin k) ℝ) :
    matrixMaxNorm (M - N) ≤ matrixMaxNorm M + matrixMaxNorm N := by
  rw [sub_eq_add_neg, ← matrixMaxNorm_neg N]; exact matrixMaxNorm_add_le M (-N)

/-- Homogeneity of `matrixMaxNorm` under real scalar multiplication. -/
lemma matrixMaxNorm_smul {m k : ℕ} (c : ℝ) (M : Matrix (Fin m) (Fin k) ℝ) :
    matrixMaxNorm (c • M) = |c| * matrixMaxNorm M := by
  rw [matrixMaxNorm_def, matrixMaxNorm_def, PiLp.norm_toLp, PiLp.norm_toLp, ← Real.norm_eq_abs]
  exact norm_smul c (fun p : Fin m × Fin k ↦ M p.1 p.2)

/-- **Quadratic-form $\ell_\infty$--$\ell_1$ Hölder inequality.** For every square matrix
$M \in \mathbb{R}^{d \times d}$ and vector $\Delta \in \mathbb{R}^d$,
$|\Delta^\top M \Delta| \le \|M\|_\infty \|\Delta\|_1^2$. -/
theorem abs_quadForm_le_matrixMaxNorm_mul_l1_sq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (Δ : Fin d → ℝ) : |quadForm M Δ| ≤ matrixMaxNorm M * l1VecNorm Δ ^ 2 := by
  have hexpand : quadForm M Δ = ∑ i : Fin d, ∑ j : Fin d, Δ i * M i j * Δ j := by
    rw [quadForm_def]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [hexpand, l1VecNorm_def]
  calc |∑ i : Fin d, ∑ j : Fin d, Δ i * M i j * Δ j|
      ≤ ∑ i : Fin d, ∑ j : Fin d, |Δ i * M i j * Δ j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, |Δ i| * matrixMaxNorm M * |Δ j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (abs_apply_le_matrixMaxNorm M i j) (abs_nonneg _))
            (abs_nonneg _)
    _ = matrixMaxNorm M * (∑ i : Fin d, |Δ i|) ^ 2 := by
        rw [sq]; simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- One-sided quadratic-form upper bound $\Delta^\top M \Delta \le \|M\|_\infty \|\Delta\|_1^2$. -/
theorem quadForm_le_matrixMaxNorm_mul_l1_sq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (Δ : Fin d → ℝ) : quadForm M Δ ≤ matrixMaxNorm M * l1VecNorm Δ ^ 2 :=
  (le_abs_self _).trans (abs_quadForm_le_matrixMaxNorm_mul_l1_sq M Δ)

/-- **Outer-product matrix max-norm identity.** For all vectors $u \in \mathbb{R}^m$ and
$v \in \mathbb{R}^k$, $\|u v^\top\|_\infty = \|u\|_\infty \|v\|_\infty$. -/
theorem matrixMaxNorm_vecMulVec {m k : ℕ} (u : Fin m → ℝ) (v : Fin k → ℝ) :
    matrixMaxNorm (Matrix.vecMulVec u v) = lInfVecNorm u * lInfVecNorm v := by
  refine le_antisymm ?_ ?_
  · rw [matrixMaxNorm_le_iff (mul_nonneg (lInfVecNorm_nonneg u) (lInfVecNorm_nonneg v))]
    intro i j; rw [Matrix.vecMulVec_apply, abs_mul]
    exact mul_le_mul (abs_le_lInfVecNorm u i) (abs_le_lInfVecNorm v j)
      (abs_nonneg _) (lInfVecNorm_nonneg u)
  · rcases (lInfVecNorm_nonneg v).eq_or_lt with hv0 | hv_pos
    · rw [← hv0, mul_zero]; exact matrixMaxNorm_nonneg _
    · refine (le_div_iff₀ hv_pos).mp ?_
      rw [lInfVecNorm_le_iff (div_nonneg (matrixMaxNorm_nonneg _) hv_pos.le)]
      intro i
      rcases (abs_nonneg (u i)).eq_or_lt with hui0 | hui_pos
      · rw [← hui0]; exact div_nonneg (matrixMaxNorm_nonneg _) hv_pos.le
      · rw [le_div_iff₀ hv_pos]
        refine (le_div_iff₀' hui_pos).mp ?_
        rw [lInfVecNorm_le_iff (div_nonneg (matrixMaxNorm_nonneg _) hui_pos.le)]
        intro j
        rw [le_div_iff₀ hui_pos, mul_comm, ← abs_mul, ← Matrix.vecMulVec_apply]
        exact abs_apply_le_matrixMaxNorm (Matrix.vecMulVec u v) i j

/-- Symmetric rank-$1$ outer-product max-norm identity
$\|\beta_* \beta_*^\top\|_\infty = \|\beta_*\|_\infty^2$. -/
theorem matrixMaxNorm_vecMulVec_self {d : ℕ} (βStar : Fin d → ℝ) :
    matrixMaxNorm (Matrix.vecMulVec βStar βStar) = lInfVecNorm βStar ^ 2 := by
  rw [matrixMaxNorm_vecMulVec, sq]

/-! ### 3. Univariate quadratic discriminant and majorization lemmas -/

/-- **Quadratic nonnegativity implies nonpositive discriminant.** If $x^2 - b x - c \ge 0$ for all
$x \in \mathbb{R}$, then $b^2 + 4 c \le 0$. -/
theorem quad_discriminant_nonpos_of_forall_nonneg {b c : ℝ}
    (hf : ∀ x : ℝ, 0 ≤ x ^ 2 - b * x - c) : b ^ 2 + 4 * c ≤ 0 := by linarith [hf (b / 2)]

/-- Equivalence between global nonnegativity of $x^2 - b x - c$ and $b^2 + 4c \le 0$. -/
theorem forall_quad_nonneg_iff (b c : ℝ) :
    (∀ x : ℝ, 0 ≤ x ^ 2 - b * x - c) ↔ b ^ 2 + 4 * c ≤ 0 :=
  ⟨quad_discriminant_nonpos_of_forall_nonneg, fun hdisc x ↦ by nlinarith [sq_nonneg (x - b / 2)]⟩

/-- **Sublevel attainment implies nonnegative discriminant.** If there exists $x \in \mathbb{R}$
such that $x^2 - b x - c \le 0$, then $b^2 + 4 c \ge 0$. -/
theorem quad_discriminant_nonneg_of_exists_nonpos {b c : ℝ}
    (hf : ∃ x : ℝ, x ^ 2 - b * x - c ≤ 0) : 0 ≤ b ^ 2 + 4 * c := by
  rcases hf with ⟨x, hx⟩; nlinarith [sq_nonneg (x - b / 2)]

/-- Equivalence between existence of $x$ with $x^2 - b x - c \le 0$ and $b^2 + 4 c \ge 0$. -/
theorem exists_quad_nonpos_iff (b c : ℝ) :
    (∃ x : ℝ, x ^ 2 - b * x - c ≤ 0) ↔ 0 ≤ b ^ 2 + 4 * c :=
  ⟨quad_discriminant_nonneg_of_exists_nonpos, fun hdisc ↦ ⟨b / 2, by linarith⟩⟩

/-- Algebraic difference identity $(x^2 - b x - c) - (x^2 - b^2 - 2c) =
(x - b)^2 - (x^2 - b x - c)$. -/
theorem quad_shifted_sub_eq (b c x : ℝ) :
    (x ^ 2 - b * x - c) - (x ^ 2 - b ^ 2 - 2 * c) =
      (x - b) ^ 2 - (x ^ 2 - b * x - c) := by ring

/-- **Shifted quadratic lower bound on the nonpositive sublevel set.** Whenever
$x^2 - b x - c \le 0$, one has $x^2 - b^2 - 2 c \le x^2 - b x - c$. -/
theorem quad_shifted_le_of_nonpos {b c x : ℝ} (hx : x ^ 2 - b * x - c ≤ 0) :
    x ^ 2 - b ^ 2 - 2 * c ≤ x ^ 2 - b * x - c := by nlinarith [sq_nonneg (x - b)]

/-- Combined discriminant nonnegativity and shifted quadratic bound whenever
$x^2 - b x - c \le 0$. -/
theorem quad_discriminant_nonneg_and_shifted_le_of_nonpos {b c x : ℝ}
    (hx : x ^ 2 - b * x - c ≤ 0) :
    0 ≤ b ^ 2 + 4 * c ∧ x ^ 2 - b ^ 2 - 2 * c ≤ x ^ 2 - b * x - c :=
  ⟨quad_discriminant_nonneg_of_exists_nonpos ⟨x, hx⟩, quad_shifted_le_of_nonpos hx⟩

/-! ### 4. Deterministic estimation error bound for Adversarial PCA -/

private lemma l1VecNorm_sub_le {m : ℕ} (u v : Fin m → ℝ) :
    l1VecNorm u - l1VecNorm v ≤ l1VecNorm (u - v) := by
  rw [l1VecNorm_eq_norm_toLp, l1VecNorm_eq_norm_toLp, l1VecNorm_eq_norm_toLp, sub_le_iff_le_add]
  have hadd : WithLp.toLp 1 u = WithLp.toLp 1 (u - v) + WithLp.toLp 1 v := by ext i; simp
  rw [hadd]; exact norm_add_le _ _

private lemma l1VecNorm_le_sqrt_mul_sqrt_l2VecNormSq {m : ℕ} (v : Fin m → ℝ) :
    l1VecNorm v ≤ √(m : ℝ) * √(l2VecNormSq v) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg m)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [l1VecNorm_def, l2VecNormSq_def]
  simpa [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ |v i|)

/-- Equivalence between minimizing `meanAdvPCARisk` and minimizing `advPCARisk` for $n > 0$. -/
theorem isMinOn_meanAdvPCARisk_iff {n d : ℕ} (hn : 0 < n) (X : Matrix (Fin n) (Fin d) ℝ)
    (α : Fin d → ℝ) (δ : ℝ) (βHat : Fin d → ℝ) :
    IsMinOn (meanAdvPCARisk X α δ) Set.univ βHat ↔ IsMinOn (advPCARisk X α δ) Set.univ βHat := by
  have hc : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hn)
  simp only [isMinOn_univ_iff, meanAdvPCARisk_def, mul_le_mul_iff_right₀ hc]

/-- **Exact algebraic decomposition of the mean empirical Adversarial PCA risk difference.** For
$n > 0$ and any $\alpha, \beta_*, \widehat{\beta} \in \mathbb{R}^d$, `meanAdvPCARisk X α δ βStar -
meanAdvPCARisk X α δ βHat` expands into the empirical $\ell_2$ error, linear projection,
$\ell_1$ cross-term, and squared $\ell_1$ penalty difference. -/
theorem meanAdvPCARisk_sub_eq {n d : ℕ} (hn : 0 < n) (X : Matrix (Fin n) (Fin d) ℝ)
    (α βStar βHat : Fin d → ℝ) (δ : ℝ) :
    meanAdvPCARisk X α δ βStar - meanAdvPCARisk X α δ βHat =
      -(1 / (n : ℝ)) * l2VecNormSq (X *ᵥ (βHat - βStar)) +
        (2 / (n : ℝ)) * ((α - βStar) ⬝ᵥ (Xᵀ *ᵥ (X *ᵥ (βHat - βStar)))) +
        (2 * δ / (n : ℝ)) *
          (l1VecNorm βStar * l1VecNorm (X *ᵥ (α - βStar)) -
            l1VecNorm βHat * l1VecNorm (X *ᵥ (α - βHat))) +
        δ ^ 2 * (l1VecNorm βStar ^ 2 - l1VecNorm βHat ^ 2) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [meanAdvPCARisk_def, meanAdvPCARisk_def, advPCARisk_def, advPCARisk_def,
    ← mul_sub, ← Finset.sum_sub_distrib]
  have hterm : ∀ i : Fin n,
      (|α ⬝ᵥ X i - βStar ⬝ᵥ X i| + δ * l1VecNorm βStar) ^ 2 -
          (|α ⬝ᵥ X i - βHat ⬝ᵥ X i| + δ * l1VecNorm βHat) ^ 2 =
        -((X *ᵥ (βHat - βStar)) i) ^ 2 +
          2 * ((X *ᵥ (α - βStar)) i * (X *ᵥ (βHat - βStar)) i) +
          2 * δ * (l1VecNorm βStar * |(X *ᵥ (α - βStar)) i| -
            l1VecNorm βHat * |(X *ᵥ (α - βHat)) i|) +
          δ ^ 2 * (l1VecNorm βStar ^ 2 - l1VecNorm βHat ^ 2) := fun i ↦ by
    have hu : α ⬝ᵥ X i - βStar ⬝ᵥ X i = (X *ᵥ (α - βStar)) i := by
      simp [Matrix.mulVec, dotProduct, mul_sub, mul_comm, Finset.sum_sub_distrib]
    have hv : α ⬝ᵥ X i - βHat ⬝ᵥ X i = (X *ᵥ (α - βHat)) i := by
      simp [Matrix.mulVec, dotProduct, mul_sub, mul_comm, Finset.sum_sub_distrib]
    have hdiff : (X *ᵥ (α - βHat)) i = (X *ᵥ (α - βStar)) i - (X *ᵥ (βHat - βStar)) i := by
      rw [show α - βHat = (α - βStar) - (βHat - βStar) by abel, Matrix.mulVec_sub, Pi.sub_apply]
    rw [hu, hv]
    linear_combination (norm := ring) sq_abs ((X *ᵥ (α - βStar)) i) -
      sq_abs ((X *ᵥ (α - βHat)) i) -
      ((X *ᵥ (α - βHat)) i + (X *ᵥ (α - βStar)) i - (X *ᵥ (βHat - βStar)) i) * hdiff
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← l2VecNormSq_def, ← l1VecNorm_def, ← l1VecNorm_def,
    show (α - βStar) ⬝ᵥ (Xᵀ *ᵥ (X *ᵥ (βHat - βStar))) =
      ∑ i : Fin n, (X *ᵥ (α - βStar)) i * (X *ᵥ (βHat - βStar)) i by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct]]
  field_simp [hn']

private lemma advPCA_cross_l1_le {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α βStar βHat : Fin d → ℝ) :
    l1VecNorm βStar * l1VecNorm (X *ᵥ (α - βStar)) -
        l1VecNorm βHat * l1VecNorm (X *ᵥ (α - βHat)) ≤
      √(n : ℝ) * l1VecNorm βHat * √(l2VecNormSq (X *ᵥ (βHat - βStar))) +
        l1VecNorm (X *ᵥ (α - βStar)) * (l1VecNorm βStar - l1VecNorm βHat) := by
  have hsub_vec : X *ᵥ (α - βStar) - X *ᵥ (α - βHat) = X *ᵥ (βHat - βStar) := by
    rw [← Matrix.mulVec_sub]; congr 1; abel
  have htri : l1VecNorm (X *ᵥ (α - βStar)) - l1VecNorm (X *ᵥ (α - βHat)) ≤
      √(n : ℝ) * √(l2VecNormSq (X *ᵥ (βHat - βStar))) :=
    (hsub_vec ▸ l1VecNorm_sub_le (X *ᵥ (α - βStar)) (X *ᵥ (α - βHat))).trans
      (l1VecNorm_le_sqrt_mul_sqrt_l2VecNormSq _)
  linarith [mul_le_mul_of_nonneg_left htri (l1VecNorm_nonneg βHat)]

private lemma advPCA_quad_nonpos_of_isMinOn {n d : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 ≤ δ)
    (X : Matrix (Fin n) (Fin d) ℝ) (α βStar : Fin d → ℝ) {βHat : Fin d → ℝ}
    (hmin : IsMinOn (advPCARisk X α δ) Set.univ βHat) :
    let y := (1 / √(n : ℝ)) * √(l2VecNormSq (X *ᵥ (βHat - βStar)))
    let b := 2 * δ * l1VecNorm βHat
    let c := (2 / (n : ℝ)) * ((α - βStar) ⬝ᵥ (Xᵀ *ᵥ (X *ᵥ (βHat - βStar)))) +
      (2 * δ / (n : ℝ)) * l1VecNorm (X *ᵥ (α - βStar)) * (l1VecNorm βStar - l1VecNorm βHat) +
      δ ^ 2 * (l1VecNorm βStar ^ 2 - l1VecNorm βHat ^ 2)
    meanAdvPCARisk X α δ βStar - meanAdvPCARisk X α δ βHat ≤ -(y ^ 2 - b * y - c) ∧
      0 ≤ meanAdvPCARisk X α δ βStar - meanAdvPCARisk X α δ βHat := by
  dsimp only
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hmean_nonneg : 0 ≤ meanAdvPCARisk X α δ βStar - meanAdvPCARisk X α δ βHat := by
    rw [meanAdvPCARisk_def, meanAdvPCARisk_def, ← mul_sub]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (isMinOn_univ_iff.mp hmin βStar))
  refine ⟨?_, hmean_nonneg⟩
  have hy_sq : ((1 / √(n : ℝ)) * √(l2VecNormSq (X *ᵥ (βHat - βStar)))) ^ 2 =
      (1 / (n : ℝ)) * l2VecNormSq (X *ᵥ (βHat - βStar)) := by
    rw [mul_pow, one_div, inv_pow, Real.sq_sqrt hn_pos.le,
      Real.sq_sqrt (l2VecNormSq_nonneg _), one_div]
  have hdiv : (1 / (n : ℝ)) * √(n : ℝ) = 1 / √(n : ℝ) := by
    rw [one_div_mul_eq_div, div_eq_div_iff hn_pos.ne' hsqrt_pos.ne', one_mul,
      Real.mul_self_sqrt hn_pos.le]
  have hby : (2 * δ / (n : ℝ)) *
      (√(n : ℝ) * l1VecNorm βHat * √(l2VecNormSq (X *ᵥ (βHat - βStar)))) =
      (2 * δ * l1VecNorm βHat) *
        ((1 / √(n : ℝ)) * √(l2VecNormSq (X *ᵥ (βHat - βStar)))) := by
    linear_combination 2 * δ * l1VecNorm βHat * √(l2VecNormSq (X *ᵥ (βHat - βStar))) * hdiv
  have hcross := mul_le_mul_of_nonneg_left (advPCA_cross_l1_le X α βStar βHat)
    (div_nonneg (mul_nonneg zero_le_two hδ) hn_pos.le)
  rw [meanAdvPCARisk_sub_eq hn X α βStar βHat δ, hy_sq]
  linarith

/-- **Discriminant nonnegativity inequality for the Adversarial PCA empirical risk minimizer.**
For $n > 0$, $\delta \ge 0$, and any global minimizer $\widehat{\beta}$ of `advPCARisk X α δ`,
the quadratic discriminant associated with $\|X(\widehat{\beta} - \beta_*)\|_2 / \sqrt{n}$ is
nonnegative. -/
theorem advPCA_discriminant_ineq {n d : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 ≤ δ)
    (X : Matrix (Fin n) (Fin d) ℝ) (α βStar : Fin d → ℝ) {βHat : Fin d → ℝ}
    (hmin : IsMinOn (advPCARisk X α δ) Set.univ βHat) :
    0 ≤ (2 / (n : ℝ)) * ((α - βStar) ⬝ᵥ (Xᵀ *ᵥ (X *ᵥ (βHat - βStar)))) +
      (2 * δ / (n : ℝ)) * l1VecNorm (X *ᵥ (α - βStar)) *
        (l1VecNorm βStar - l1VecNorm βHat) +
      δ ^ 2 * l1VecNorm βStar ^ 2 := by
  obtain ⟨hub, hnonneg⟩ := advPCA_quad_nonpos_of_isMinOn hn hδ X α βStar hmin
  have hy : ((1 / √(n : ℝ)) * √(l2VecNormSq (X *ᵥ (βHat - βStar)))) ^ 2 -
      (2 * δ * l1VecNorm βHat) * ((1 / √(n : ℝ)) * √(l2VecNormSq (X *ᵥ (βHat - βStar)))) -
      ((2 / (n : ℝ)) * ((α - βStar) ⬝ᵥ (Xᵀ *ᵥ (X *ᵥ (βHat - βStar)))) +
        (2 * δ / (n : ℝ)) * l1VecNorm (X *ᵥ (α - βStar)) *
          (l1VecNorm βStar - l1VecNorm βHat) +
        δ ^ 2 * (l1VecNorm βStar ^ 2 - l1VecNorm βHat ^ 2)) ≤ 0 := by linarith
  linarith [quad_discriminant_nonneg_of_exists_nonpos ⟨_, hy⟩]

/-- **Mean empirical risk difference upper bound for Adversarial PCA.** For $n > 0$, $\delta \ge 0$,
and any global minimizer $\widehat{\beta}$ of `advPCARisk X α δ`, `meanAdvPCARisk X α δ βStar -
meanAdvPCARisk X α δ βHat` is nonnegative and bounded above after eliminating the linear
$\|X(\widehat{\beta} - \beta_*)\|_2$ cross-term via `quad_shifted_le_of_nonpos`. -/
theorem advPCA_risk_diff_upper_bound {n d : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 ≤ δ)
    (X : Matrix (Fin n) (Fin d) ℝ) (α βStar : Fin d → ℝ) {βHat : Fin d → ℝ}
    (hmin : IsMinOn (advPCARisk X α δ) Set.univ βHat) :
    0 ≤ meanAdvPCARisk X α δ βStar - meanAdvPCARisk X α δ βHat ∧
      meanAdvPCARisk X α δ βStar - meanAdvPCARisk X α δ βHat ≤
        -(1 / (n : ℝ)) * l2VecNormSq (X *ᵥ (βHat - βStar)) +
          (4 / (n : ℝ)) * ((α - βStar) ⬝ᵥ (Xᵀ *ᵥ (X *ᵥ (βHat - βStar)))) +
          (4 * δ / (n : ℝ)) * l1VecNorm (X *ᵥ (α - βStar)) *
            (l1VecNorm βStar - l1VecNorm βHat) +
          2 * δ ^ 2 * (l1VecNorm βStar ^ 2 + l1VecNorm βHat ^ 2) := by
  obtain ⟨hub, hnonneg⟩ := advPCA_quad_nonpos_of_isMinOn hn hδ X α βStar hmin
  set y := (1 / √(n : ℝ)) * √(l2VecNormSq (X *ᵥ (βHat - βStar)))
  set b := 2 * δ * l1VecNorm βHat
  set c := (2 / (n : ℝ)) * ((α - βStar) ⬝ᵥ (Xᵀ *ᵥ (X *ᵥ (βHat - βStar)))) +
    (2 * δ / (n : ℝ)) * l1VecNorm (X *ᵥ (α - βStar)) *
      (l1VecNorm βStar - l1VecNorm βHat) +
    δ ^ 2 * (l1VecNorm βStar ^ 2 - l1VecNorm βHat ^ 2)
  have hshift := quad_shifted_le_of_nonpos (show y ^ 2 - b * y - c ≤ 0 by linarith)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hy_sq : y ^ 2 = (1 / (n : ℝ)) * l2VecNormSq (X *ᵥ (βHat - βStar)) := by
    dsimp only [y]
    rw [mul_pow, one_div, inv_pow, Real.sq_sqrt hn_pos.le,
      Real.sq_sqrt (l2VecNormSq_nonneg _), one_div]
  refine ⟨hnonneg, ?_⟩
  have hb2c : -y ^ 2 + b ^ 2 + 2 * c =
      -(1 / (n : ℝ)) * l2VecNormSq (X *ᵥ (βHat - βStar)) +
        (4 / (n : ℝ)) * ((α - βStar) ⬝ᵥ (Xᵀ *ᵥ (X *ᵥ (βHat - βStar)))) +
        (4 * δ / (n : ℝ)) * l1VecNorm (X *ᵥ (α - βStar)) *
          (l1VecNorm βStar - l1VecNorm βHat) +
        2 * δ ^ 2 * (l1VecNorm βStar ^ 2 + l1VecNorm βHat ^ 2) := by
    rw [hy_sq]; dsimp only [b, c]; ring
  linarith

/-- **Deterministic estimation error bound in a general positive semidefinite covariance norm.**
For any positive semidefinite population covariance matrix `covStar`, sample count $n > 0$, radius
$\delta \ge 0$, fixed vector $\alpha \in \mathbb{R}^d$, true parameter $\beta_* \in \mathbb{R}^d$,
and global minimizer $\widehat{\beta}$ of `advPCARisk X α δ`, `quadForm covStar (βHat - βStar)` is
nonnegative and bounded above by the covariance gap, adversarial projection, $\ell_1$ deviation,
and quadratic $\delta^2$ terms. -/
theorem advPCA_estimation_error_bound {n d : ℕ} {covStar : Matrix (Fin d) (Fin d) ℝ}
    (hcov_psd : covStar.PosSemidef) (hn : 0 < n) {δ : ℝ} (hδ : 0 ≤ δ)
    (X : Matrix (Fin n) (Fin d) ℝ) (α βStar : Fin d → ℝ) {βHat : Fin d → ℝ}
    (hmin : IsMinOn (advPCARisk X α δ) Set.univ βHat) :
    0 ≤ quadForm covStar (βHat - βStar) ∧
      quadForm covStar (βHat - βStar) ≤
        quadForm (covStar - empiricalCovMatrix X) (βHat - βStar) +
          (4 / (n : ℝ)) * ((α - βStar) ⬝ᵥ (Xᵀ *ᵥ (X *ᵥ (βHat - βStar)))) +
          (4 * δ / (n : ℝ)) * l1VecNorm (X *ᵥ (α - βStar)) *
            (l1VecNorm βStar - l1VecNorm βHat) +
          2 * δ ^ 2 * (l1VecNorm βStar ^ 2 + l1VecNorm βHat ^ 2) := by
  obtain ⟨hdiff_nonneg, hdiff_le⟩ := advPCA_risk_diff_upper_bound hn hδ X α βStar hmin
  refine ⟨quadForm_nonneg_of_posSemidef hcov_psd (βHat - βStar), ?_⟩
  have hcov : quadForm (covStar - empiricalCovMatrix X) (βHat - βStar) =
      quadForm covStar (βHat - βStar) - (1 / (n : ℝ)) * l2VecNormSq (X *ᵥ (βHat - βStar)) := by
    rw [quadForm_sub, quadForm_empiricalCovMatrix]
  linarith

/-- **Deterministic estimation error bound under the spiked covariance model.** Specializes
`advPCA_estimation_error_bound` to $\Sigma_* = \tau \beta_* \beta_*^\top + I_d$ for $\tau \ge 0$,
discharging positive semidefiniteness via `spikedCovMatrix_posSemidef`. -/
theorem advPCA_spiked_estimation_error_bound {n d : ℕ} (hn : 0 < n) {τ δ : ℝ}
    (hτ : 0 ≤ τ) (hδ : 0 ≤ δ) (X : Matrix (Fin n) (Fin d) ℝ) (α βStar : Fin d → ℝ)
    {βHat : Fin d → ℝ} (hmin : IsMinOn (advPCARisk X α δ) Set.univ βHat) :
    0 ≤ quadForm (spikedCovMatrix τ βStar) (βHat - βStar) ∧
      quadForm (spikedCovMatrix τ βStar) (βHat - βStar) ≤
        quadForm (spikedCovMatrix τ βStar - empiricalCovMatrix X) (βHat - βStar) +
          (4 / (n : ℝ)) * ((α - βStar) ⬝ᵥ (Xᵀ *ᵥ (X *ᵥ (βHat - βStar)))) +
          (4 * δ / (n : ℝ)) * l1VecNorm (X *ᵥ (α - βStar)) *
            (l1VecNorm βStar - l1VecNorm βHat) +
          2 * δ ^ 2 * (l1VecNorm βStar ^ 2 + l1VecNorm βHat ^ 2) :=
  advPCA_estimation_error_bound (spikedCovMatrix_posSemidef hτ βStar) hn hδ X α βStar hmin

/-- **Spiked covariance estimation error bound with $\ell_\infty$--$\ell_1$ covariance-gap
decoupling.** Upper-bounds the covariance-gap quadratic form in
`advPCA_spiked_estimation_error_bound` by $\|\Sigma_* - \widehat{\Sigma}\|_\infty
\|\widehat{\beta} - \beta_*\|_1^2$. -/
theorem advPCA_spiked_estimation_error_l1_bound {n d : ℕ} (hn : 0 < n) {τ δ : ℝ}
    (hτ : 0 ≤ τ) (hδ : 0 ≤ δ) (X : Matrix (Fin n) (Fin d) ℝ) (α βStar : Fin d → ℝ)
    {βHat : Fin d → ℝ} (hmin : IsMinOn (advPCARisk X α δ) Set.univ βHat) :
    quadForm (spikedCovMatrix τ βStar) (βHat - βStar) ≤
      matrixMaxNorm (spikedCovMatrix τ βStar - empiricalCovMatrix X) *
          l1VecNorm (βHat - βStar) ^ 2 +
        (4 / (n : ℝ)) * ((α - βStar) ⬝ᵥ (Xᵀ *ᵥ (X *ᵥ (βHat - βStar)))) +
        (4 * δ / (n : ℝ)) * l1VecNorm (X *ᵥ (α - βStar)) *
          (l1VecNorm βStar - l1VecNorm βHat) +
        2 * δ ^ 2 * (l1VecNorm βStar ^ 2 + l1VecNorm βHat ^ 2) := by
  linarith [(advPCA_spiked_estimation_error_bound hn hτ hδ X α βStar hmin).2,
    quadForm_le_matrixMaxNorm_mul_l1_sq
      (spikedCovMatrix τ βStar - empiricalCovMatrix X) (βHat - βStar)]

/-! ### 5. Non-degenerate intended-domain witness -/

/-- **Non-degenerate intended-domain witness for the spiked estimation error bound.** On $n = 3$,
$d = 3$ with strictly positive spike strength $\tau > 0$, strictly positive radius $\delta > 0$,
unit-norm spike $\beta_*$, and nonzero global minimizer $\widehat{\beta} \ne \beta_*$ of
`advPCARisk X α δ`, the squared $\Sigma_*$-norm error $\|\widehat{\beta} - \beta_*\|_{\Sigma_*}^2$
is strictly positive and satisfies the deterministic upper bound. -/
theorem exists_nontrivial_prop6_witness :
    ∃ (X : Matrix (Fin 3) (Fin 3) ℝ) (α βStar βHat : Fin 3 → ℝ) (τ δ : ℝ),
      0 < τ ∧ 0 < δ ∧ l2VecNormSq βStar = 1 ∧ βHat ≠ 0 ∧ βHat ≠ βStar ∧
      IsMinOn (advPCARisk X α δ) Set.univ βHat ∧
      0 < quadForm (spikedCovMatrix τ βStar) (βHat - βStar) ∧
      quadForm (spikedCovMatrix τ βStar) (βHat - βStar) ≤
        quadForm (spikedCovMatrix τ βStar - empiricalCovMatrix X) (βHat - βStar) +
          (4 / (3 : ℝ)) * ((α - βStar) ⬝ᵥ (Xᵀ *ᵥ (X *ᵥ (βHat - βStar)))) +
          (4 * δ / (3 : ℝ)) * l1VecNorm (X *ᵥ (α - βStar)) *
            (l1VecNorm βStar - l1VecNorm βHat) +
          2 * δ ^ 2 * (l1VecNorm βStar ^ 2 + l1VecNorm βHat ^ 2) := by
  let X : Matrix (Fin 3) (Fin 3) ℝ := 1
  let α : Fin 3 → ℝ := fun j ↦ if (j : ℕ) = 0 then 3 else 0
  let βStar : Fin 3 → ℝ := fun j ↦ if (j : ℕ) = 0 then 1 else 0
  let βHat : Fin 3 → ℝ := fun j ↦ if (j : ℕ) = 0 then 2 else 0
  let τ : ℝ := 1
  let δ : ℝ := 1 / 2
  have hβStar_norm : l2VecNormSq βStar = 1 := by
    rw [l2VecNormSq_def, Fin.sum_univ_three]; norm_num [βStar]
  have hβHat_ne_zero : βHat ≠ 0 := fun h0 ↦ by simpa [βHat] using congrFun h0 0
  have hβHat_ne_star : βHat ≠ βStar := fun heq ↦ by
    have h0 := congrFun heq 0; norm_num [βHat, βStar] at h0
  have hmin : IsMinOn (advPCARisk X α δ) Set.univ βHat := by
    rw [isMinOn_univ_iff]; intro β
    have hXi : ∀ (i : Fin 3) (v : Fin 3 → ℝ), v ⬝ᵥ X i = v i := by
      intro i v; fin_cases i <;> simp [X, dotProduct, Matrix.one_apply]
    have hHat_val : advPCARisk X α δ βHat = 6 := by
      rw [advPCARisk_def, l1VecNorm_def]; simp_rw [Fin.sum_univ_three]
      simp only [hXi]; norm_num [α, βHat, δ]
    rw [hHat_val, advPCARisk_def, l1VecNorm_def]; simp_rw [Fin.sum_univ_three]
    simp only [hXi]
    have hα0 : α 0 = 3 := rfl
    have hα1 : α 1 = 0 := rfl
    have hα2 : α 2 = 0 := rfl
    rw [hα0, hα1, hα2, zero_sub, zero_sub, abs_neg, abs_neg]
    have hb1 : 0 ≤ |β 1| := abs_nonneg _
    have hb2 : 0 ≤ |β 2| := abs_nonneg _
    have hsq0 : (|3 - β 0| + |β 0| / 2) ^ 2 ≤
        (|3 - β 0| + δ * (|β 0| + |β 1| + |β 2|)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by dsimp only [δ]; linarith) 2
    have hsq1 : (|β 0| / 2) ^ 2 ≤ (|β 1| + δ * (|β 0| + |β 1| + |β 2|)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by dsimp only [δ]; linarith) 2
    have hsq2 : (|β 0| / 2) ^ 2 ≤ (|β 2| + δ * (|β 0| + |β 1| + |β 2|)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by dsimp only [δ]; linarith) 2
    have h1d : 6 ≤ (|3 - β 0| + |β 0| / 2) ^ 2 + (|β 0| / 2) ^ 2 + (|β 0| / 2) ^ 2 := by
      rcases lt_or_ge (β 0) 0 with hlt | hge
      · rw [abs_of_pos (by linarith : 0 < 3 - β 0), abs_of_neg hlt]; nlinarith [sq_nonneg (β 0)]
      · rcases le_or_gt (β 0) 3 with hle3 | hgt3
        · rw [abs_of_nonneg (by linarith : 0 ≤ 3 - β 0), abs_of_nonneg hge]
          nlinarith [sq_nonneg (β 0 - 2)]
        · rw [abs_of_neg (by linarith : 3 - β 0 < 0), abs_of_pos (by linarith : 0 < β 0)]
          nlinarith [sq_nonneg (β 0 - 3)]
    exact h1d.trans (add_le_add (add_le_add hsq0 hsq1) hsq2)
  have hpos : 0 < quadForm (spikedCovMatrix τ βStar) (βHat - βStar) :=
    quadForm_pos_of_posDef (spikedCovMatrix_posDef (by norm_num [τ]) βStar)
      (sub_ne_zero.mpr hβHat_ne_star)
  have hbound := (advPCA_spiked_estimation_error_bound (by decide : 0 < 3)
    (by norm_num [τ] : (0 : ℝ) ≤ τ) (by norm_num [δ] : (0 : ℝ) ≤ δ) X α βStar hmin).2
  exact ⟨X, α, βStar, βHat, τ, δ, by norm_num [τ], by norm_num [δ], hβStar_norm,
    hβHat_ne_zero, hβHat_ne_star, hmin, hpos, by simpa using hbound⟩

end Papers.arxiv_2606_03553

end
