module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaojun Tan, Yuchen Zhao, "Ordinary Least
   Squares is a Special Case of Transformer", arXiv:2604.13656 (v1),
   https://arxiv.org/abs/2604.13656v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13656.SpectralIsomorphism

/-!
# Slow and Fast Memory Dynamics and Distributional Shift Sensitivity

This module formalizes:
1. The analytical one-dimensional specialization (`scalarTransformer`, positive optimum
   $L^* = (\frac{1}{n}\mathbf{X}^{\top}\mathbf{X})^{-1/2} > 0$, closed-form forward pass
   and $(L / L^*)^4$ scaling law, training MSE, relative distance to OLS, and global MSE
   optimality at $L = \pm L^*$).
2. The decoupled slow-and-fast memory analysis (`inContextLinearPrediction`, static OLS
   invariance `staticOlsEstimator_recovery`, the covariate-ratio law
   $\hat{\mathbf{Y}}_z = \mathbf{Z}[\Sigma_x^{-1}\Sigma_z]\boldsymbol{\beta}$, exact recovery
   under $\Sigma_z = \Sigma_x$, and explicit covariate-shift distortion).
3. Non-degenerate intended-domain witnesses (`n = 3, k = 2, m = 3`), including nonzero target
   recovery, distinct-design matching-covariance recovery, noisy-response positive-residual
   optimality, and strict covariate-shift separation.

## Main declarations

- `Papers.arxiv_2604_13656.scalarTransformer`, `Papers.arxiv_2604_13656.scalarOptL`,
  `Papers.arxiv_2604_13656.scalarOptL_pos`,
  `Papers.arxiv_2604_13656.abs_slowMemoryMatrix_eq_scalarOptL`,
  `Papers.arxiv_2604_13656.scalarTransformer_forward_eq`,
  `Papers.arxiv_2604_13656.scalarTransformer_forward_eq_scaled_olsPrediction`,
  `Papers.arxiv_2604_13656.scalarTransformer_forward_opt_eq_olsPrediction`,
  `Papers.arxiv_2604_13656.scalarTransformerMSE`,
  `Papers.arxiv_2604_13656.scalarTransformerRelDist`,
  `Papers.arxiv_2604_13656.scalarTransformerRelDist_opt_eq_zero`,
  `Papers.arxiv_2604_13656.scalarTransformer_mse_opt_isMin`: complete 1D constrained
  parameterization, positive optimum $L^*$, scaling law, MSE, and relative distance to OLS.
- `Papers.arxiv_2604_13656.inContextLinearPrediction`,
  `Papers.arxiv_2604_13656.inContextLinearPrediction_eq_slow_fast`,
  `Papers.arxiv_2604_13656.staticOlsEstimator_recovery`,
  `Papers.arxiv_2604_13656.inContextLinearPrediction_eq_cov_ratio`,
  `Papers.arxiv_2604_13656.inContextLinearPrediction_eq_of_cov_eq`,
  `Papers.arxiv_2604_13656.inContextLinearPrediction_sub_groundTruth`: decoupled slow-fast
  memory factorization, static OLS invariance, covariate-ratio prediction law, matching-covariance
  recovery, and shift distortion.
- `Papers.arxiv_2604_13656.witness_target_ne_zero`,
  `Papers.arxiv_2604_13656.witness_olsTransformer_exact`,
  `Papers.arxiv_2604_13656.witness_noisy_ols_positive_residual`,
  `Papers.arxiv_2604_13656.witness_same_cov_recovery`,
  `Papers.arxiv_2604_13656.witness_covariate_shift_distortion`: concrete $(n=3, k=2, m=3)$
  non-degenerate domain verifications.

## Source correspondence

- `MAIN.tex` (`arXiv:2604.13656v1`, Section 2.3
  `subsec: empirical validation` with Figure 1 `fig: structural_emergence`, and Section 3
  `sec: slow and fast memory`, Equations (9)–(10)).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_13656

open Matrix

/-! ### 1D Constrained OLS-Transformer Parameterization (Section 2.3) -/

/-- One-dimensional constrained OLS-Transformer parameterization:
$\mathbf{W}_{\mathrm{Q}} = \mathbf{W}_{\mathrm{K}} = \mathbf{W}_{\mathrm{V}} = L \mathbf{I}_1$,
$\mathbf{W}_{\mathrm{FFN}} = \mathbf{I}_1$, and
$\mathbf{W}_{\mathrm{P}}(L) = \frac{1}{n} L \mathbf{X}^{\top}\mathbf{Y}$. -/
noncomputable def scalarTransformer {n : ℕ} (L : ℝ) (X : Matrix (Fin n) (Fin 1) ℝ)
    (Y : Matrix (Fin n) (Fin 1) ℝ) : LinearTransformer 1 where
  wq := Matrix.diagonal fun _ ↦ L
  wk := Matrix.diagonal fun _ ↦ L
  wv := Matrix.diagonal fun _ ↦ L
  wffn := 1
  wp := (L / n : ℝ) • (Xᵀ * Y)

@[simp, grind =]
lemma scalarTransformer_wq {n : ℕ} (L : ℝ) (X Y : Matrix (Fin n) (Fin 1) ℝ) :
    (scalarTransformer L X Y).wq = Matrix.diagonal fun _ ↦ L :=
  rfl

@[simp, grind =]
lemma scalarTransformer_wk {n : ℕ} (L : ℝ) (X Y : Matrix (Fin n) (Fin 1) ℝ) :
    (scalarTransformer L X Y).wk = Matrix.diagonal fun _ ↦ L :=
  rfl

@[simp, grind =]
lemma scalarTransformer_wv {n : ℕ} (L : ℝ) (X Y : Matrix (Fin n) (Fin 1) ℝ) :
    (scalarTransformer L X Y).wv = Matrix.diagonal fun _ ↦ L :=
  rfl

@[simp, grind =]
lemma scalarTransformer_wffn {n : ℕ} (L : ℝ) (X Y : Matrix (Fin n) (Fin 1) ℝ) :
    (scalarTransformer L X Y).wffn = 1 :=
  rfl

@[simp, grind =]
lemma scalarTransformer_wp {n : ℕ} (L : ℝ) (X Y : Matrix (Fin n) (Fin 1) ℝ) :
    (scalarTransformer L X Y).wp = (L / n : ℝ) • (Xᵀ * Y) :=
  rfl

/-- Theoretical optimum scalar parameter
$L^* = (\frac{1}{n}\mathbf{X}^{\top}\mathbf{X})^{-1/2}$
for a one-dimensional design matrix `X : Matrix (Fin n) (Fin 1) ℝ`. -/
noncomputable def scalarOptL {n : ℕ} (X : Matrix (Fin n) (Fin 1) ℝ) : ℝ :=
  (Real.sqrt (empiricalCov X (0 : Fin 1) (0 : Fin 1)))⁻¹

/-- Definitional expansion of `scalarOptL`. -/
lemma scalarOptL_def {n : ℕ} (X : Matrix (Fin n) (Fin 1) ℝ) :
    scalarOptL X = (Real.sqrt (empiricalCov X (0 : Fin 1) (0 : Fin 1)))⁻¹ :=
  rfl

/-- Positivity of the scalar empirical variance $(\Sigma_x)_{0,0} > 0$ when `0 < n` and
`X.rank = 1`. -/
theorem empiricalCov_scalar_pos {n : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin 1) ℝ}
    (hX : X.rank = 1) : 0 < empiricalCov X (0 : Fin 1) (0 : Fin 1) :=
  (empiricalCov_posDef hn hX).diag_pos

/-- Positivity $0 < L^*$ of `scalarOptL X` for `0 < n` and `X.rank = 1`. -/
theorem scalarOptL_pos {n : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin 1) ℝ}
    (hX : X.rank = 1) : 0 < scalarOptL X := by
  rw [scalarOptL_def]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (empiricalCov_scalar_pos hn hX))

/-- The square of `scalarOptL X` equals the inverse empirical variance
$(\Sigma_x)_{0,0}^{-1}$. -/
theorem scalarOptL_sq {n : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin 1) ℝ}
    (hX : X.rank = 1) :
    scalarOptL X ^ 2 = (empiricalCov X (0 : Fin 1) (0 : Fin 1))⁻¹ := by
  have hpos : 0 < empiricalCov X (0 : Fin 1) (0 : Fin 1) := empiricalCov_scalar_pos hn hX
  rw [scalarOptL_def, inv_pow, Real.sq_sqrt hpos.le]

/-- Equivalence between `slowMemoryMatrix hn hX 0 0` and `scalarOptL X` up to eigenvector sign:
`|slowMemoryMatrix hn hX 0 0| = scalarOptL X`. -/
theorem abs_slowMemoryMatrix_eq_scalarOptL {n : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin 1) ℝ}
    (hX : X.rank = 1) :
    |slowMemoryMatrix hn hX (0 : Fin 1) (0 : Fin 1)| = scalarOptL X := by
  have hLLt := slowMemoryMatrix_mul_transpose hn hX
  have h00 := congr_fun (congr_fun hLLt (0 : Fin 1)) (0 : Fin 1)
  have hLLt00 : slowMemoryMatrix hn hX (0 : Fin 1) (0 : Fin 1) ^ 2 =
      (empiricalCov X)⁻¹ (0 : Fin 1) (0 : Fin 1) := by
    simpa [Matrix.mul_apply, sq] using h00
  have hinv_eq : (empiricalCov X)⁻¹ (0 : Fin 1) (0 : Fin 1) =
      (empiricalCov X (0 : Fin 1) (0 : Fin 1))⁻¹ := by
    have hmul := Matrix.mul_nonsing_inv (empiricalCov X)
      ((Matrix.isUnit_iff_isUnit_det _).mp (empiricalCov_isUnit hn hX))
    have hmul00 := congr_fun (congr_fun hmul (0 : Fin 1)) (0 : Fin 1)
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.one_apply_eq] at hmul00
    exact eq_inv_of_mul_eq_one_right hmul00
  have hsq : slowMemoryMatrix hn hX (0 : Fin 1) (0 : Fin 1) ^ 2 = scalarOptL X ^ 2 := by
    rw [hLLt00, hinv_eq, scalarOptL_sq hn hX]
  rw [← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_sq (scalarOptL_pos hn hX).le]

private lemma mul_diagonal_one_dim {n : ℕ} (M : Matrix (Fin n) (Fin 1) ℝ) (L : ℝ) :
    M * (Matrix.diagonal fun _ ↦ L) = L • M := by
  ext i j
  fin_cases j
  simp [Matrix.mul_apply, mul_comm]

private lemma one_by_one_mul {m : ℕ} (A : Matrix (Fin 1) (Fin 1) ℝ)
    (B : Matrix (Fin 1) (Fin m) ℝ) :
    A * B = (A (0 : Fin 1) (0 : Fin 1)) • B := by
  ext i j
  fin_cases i
  simp [Matrix.mul_apply]

/-- Closed-form forward pass of the 1D constrained model `scalarTransformer L X Y`:
$\mathrm{Output}_L(\mathbf{X}) =
L^4 (\Sigma_x)_{0,0} \cdot (\frac{1}{n}\mathbf{X}\mathbf{X}^{\top}\mathbf{Y})$. -/
theorem scalarTransformer_forward_eq {n : ℕ} (L : ℝ) (X : Matrix (Fin n) (Fin 1) ℝ)
    (Y : Matrix (Fin n) (Fin 1) ℝ) :
    (scalarTransformer L X Y).forward X =
      (L ^ 4 * empiricalCov X (0 : Fin 1) (0 : Fin 1)) • (((n : ℝ)⁻¹) • (X * Xᵀ * Y)) := by
  have hatt :
      (scalarTransformer L X Y).linearAttention X =
        ((n : ℝ)⁻¹ * L ^ 3) • (X * Xᵀ * X) := by
    rw [LinearTransformer.linearAttention_def, scalarTransformer_wq, scalarTransformer_wk,
      scalarTransformer_wv, mul_diagonal_one_dim, Matrix.transpose_smul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    ring
  rw [LinearTransformer.forward_eq_mul, hatt, scalarTransformer_wffn, Matrix.mul_one,
    scalarTransformer_wp, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hassoc : (X * Xᵀ * X) * (Xᵀ * Y) = X * ((Xᵀ * X) * (Xᵀ * Y)) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, one_by_one_mul (Xᵀ * X) (Xᵀ * Y), Matrix.mul_smul, smul_smul, smul_smul,
    empiricalCov_def, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]
  congr 1
  · ring
  · simp only [Matrix.mul_assoc]

/-- Scaling law for the 1D constrained model: for `0 < n` and `X.rank = 1`,
$\mathrm{Output}_L(\mathbf{X}) = (L / L^*)^4 \cdot \hat{\mathbf{Y}}_{\mathrm{OLS}}$. -/
theorem scalarTransformer_forward_eq_scaled_olsPrediction {n : ℕ} (hn : 0 < n)
    (L : ℝ) {X : Matrix (Fin n) (Fin 1) ℝ} (hX : X.rank = 1)
    (Y : Matrix (Fin n) (Fin 1) ℝ) :
    (scalarTransformer L X Y).forward X = ((L / scalarOptL X) ^ 4) • olsPrediction X Y := by
  have hinv_gram :
      (Xᵀ * X)⁻¹ = (scalarOptL X ^ 2 * (n : ℝ)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have hcov_pos := empiricalCov_scalar_pos hn hX
    have hmul :
        (Xᵀ * X) * ((scalarOptL X ^ 2 * (n : ℝ)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      have hcov00 : (n : ℝ)⁻¹ * (Xᵀ * X) (0 : Fin 1) (0 : Fin 1) =
          empiricalCov X (0 : Fin 1) (0 : Fin 1) := by
        rw [empiricalCov_def, Matrix.smul_apply, smul_eq_mul]
      simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply_eq]
      calc scalarOptL X ^ 2 * (n : ℝ)⁻¹ * (Xᵀ * X) 0 0
          = ((n : ℝ)⁻¹ * (Xᵀ * X) 0 0) * scalarOptL X ^ 2 := by ring
        _ = empiricalCov X 0 0 * (empiricalCov X 0 0)⁻¹ := by
            rw [hcov00, scalarOptL_sq hn hX]
        _ = 1 := mul_inv_cancel₀ hcov_pos.ne'
    exact Matrix.inv_eq_right_inv hmul
  have hols :
      olsPrediction X Y = (scalarOptL X ^ 2) • (((n : ℝ)⁻¹) • (X * Xᵀ * Y)) := by
    rw [olsPrediction_eq, hinv_gram]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, Matrix.mul_assoc]
  rw [scalarTransformer_forward_eq, hols]
  simp only [smul_smul]
  have hcov_ne : empiricalCov X (0 : Fin 1) (0 : Fin 1) ≠ 0 :=
    (empiricalCov_scalar_pos hn hX).ne'
  congr 1
  have hpow4 : scalarOptL X ^ 4 = (scalarOptL X ^ 2) ^ 2 := by ring
  rw [div_pow, hpow4, scalarOptL_sq hn hX]
  field_simp [hcov_ne]

/-- Exact recovery at the theoretical optimum $L = L^*$:
$\mathrm{Output}_{L^*}(\mathbf{X}) = \hat{\mathbf{Y}}_{\mathrm{OLS}}$. -/
theorem scalarTransformer_forward_opt_eq_olsPrediction {n : ℕ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin 1) ℝ} (hX : X.rank = 1) (Y : Matrix (Fin n) (Fin 1) ℝ) :
    (scalarTransformer (scalarOptL X) X Y).forward X = olsPrediction X Y := by
  have hne : scalarOptL X ≠ 0 := (scalarOptL_pos hn hX).ne'
  rw [scalarTransformer_forward_eq_scaled_olsPrediction hn (scalarOptL X) hX Y,
    div_self hne, one_pow, one_smul]

/-- Training Mean Squared Error $\frac{1}{n}\|\mathbf{Y} - \mathrm{Output}_L(\mathbf{X})\|^2$
of the 1D constrained OLS-Transformer. -/
noncomputable def scalarTransformerMSE {n : ℕ} (L : ℝ) (X : Matrix (Fin n) (Fin 1) ℝ)
    (Y : Matrix (Fin n) (Fin 1) ℝ) : ℝ :=
  ((n : ℝ)⁻¹) *
    ∑ i : Fin n, (Y i (0 : Fin 1) - (scalarTransformer L X Y).forward X i (0 : Fin 1)) ^ 2

/-- Unconditional nonnegativity of `scalarTransformerMSE`. -/
lemma scalarTransformerMSE_nonneg {n : ℕ} (L : ℝ) (X Y : Matrix (Fin n) (Fin 1) ℝ) :
    0 ≤ scalarTransformerMSE L X Y := by
  unfold scalarTransformerMSE
  positivity

/-- Relating `scalarTransformerMSE L X Y` to `olsObjective` at the scaled coefficient vector
$(L / L^*)^4 \hat{\boldsymbol{\beta}}$. -/
theorem scalarTransformerMSE_eq_olsObjective {n : ℕ} (hn : 0 < n) (L : ℝ)
    {X : Matrix (Fin n) (Fin 1) ℝ} (hX : X.rank = 1) (Y : Matrix (Fin n) (Fin 1) ℝ) :
    scalarTransformerMSE L X Y =
      ((n : ℝ)⁻¹) * olsObjective X Y (((L / scalarOptL X) ^ 4) • olsEstimator X Y) := by
  unfold scalarTransformerMSE
  rw [olsObjective_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [scalarTransformer_forward_eq_scaled_olsPrediction hn L hX Y, olsPrediction_def,
    Matrix.mul_smul]

/-- Global training-MSE optimality of $L = L^*$: for every $L \in \mathbb{R}$,
$\mathrm{MSE}(L^*) \le \mathrm{MSE}(L)$. -/
theorem scalarTransformer_mse_opt_isMin {n : ℕ} (hn : 0 < n) (L : ℝ)
    {X : Matrix (Fin n) (Fin 1) ℝ} (hX : X.rank = 1) (Y : Matrix (Fin n) (Fin 1) ℝ) :
    scalarTransformerMSE (scalarOptL X) X Y ≤ scalarTransformerMSE L X Y := by
  have hne : scalarOptL X ≠ 0 := (scalarOptL_pos hn hX).ne'
  rw [scalarTransformerMSE_eq_olsObjective hn (scalarOptL X) hX Y,
    scalarTransformerMSE_eq_olsObjective hn L hX Y,
    div_self hne, one_pow, one_smul]
  exact mul_le_mul_of_nonneg_left (olsEstimator_isMinOn hX Y _) (by positivity)

/-- Euclidean norm $\|\mathbf{M}\|_2 = \sqrt{\sum_{i} M_{i,0}^2}$ of an $n \times 1$ column
vector, used to express the relative distance to the OLS benchmark in Figure 1(a). -/
noncomputable def colVecNorm {n : ℕ} (M : Matrix (Fin n) (Fin 1) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, M i (0 : Fin 1) ^ 2)

/-- Relative distance $\|\mathrm{Output}_L(\mathbf{X}) - \hat{\mathbf{Y}}\|_2 /
\|\hat{\mathbf{Y}}\|_2$ between the 1D constrained OLS-Transformer and the OLS benchmark. -/
noncomputable def scalarTransformerRelDist {n : ℕ} (L : ℝ) (X : Matrix (Fin n) (Fin 1) ℝ)
    (Y : Matrix (Fin n) (Fin 1) ℝ) : ℝ :=
  colVecNorm ((scalarTransformer L X Y).forward X - olsPrediction X Y) /
    colVecNorm (olsPrediction X Y)

/-- At $L = L^*$, the relative distance to the OLS benchmark vanishes. -/
theorem scalarTransformerRelDist_opt_eq_zero {n : ℕ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin 1) ℝ} (hX : X.rank = 1) (Y : Matrix (Fin n) (Fin 1) ℝ) :
    scalarTransformerRelDist (scalarOptL X) X Y = 0 := by
  unfold scalarTransformerRelDist colVecNorm
  rw [scalarTransformer_forward_opt_eq_olsPrediction hn hX Y, sub_self]
  simp

/-! ### Decoupled Slow and Fast Memory Dynamics (Section 3) -/

/-- In-context OLS-Transformer prediction
$\hat{\mathbf{Y}}_z = \frac{1}{m}\mathbf{Z}\mathbf{L}\mathbf{L}^{\top}\mathbf{Z}^{\top}\mathbf{Y}_z$
combining slow memory $\mathbf{L}\mathbf{L}^{\top}$ with fast memory
$\frac{1}{m}\mathbf{Z}^{\top}\mathbf{Y}_z$. -/
noncomputable def inContextLinearPrediction {m k : ℕ} (L : Matrix (Fin k) (Fin k) ℝ)
    (Z : Matrix (Fin m) (Fin k) ℝ) (Yz : Matrix (Fin m) (Fin 1) ℝ) :
    Matrix (Fin m) (Fin 1) ℝ :=
  ((m : ℝ)⁻¹) • (Z * L * Lᵀ * Zᵀ * Yz)

/-- Definitional expansion of `inContextLinearPrediction`. -/
lemma inContextLinearPrediction_def {m k : ℕ} (L : Matrix (Fin k) (Fin k) ℝ)
    (Z : Matrix (Fin m) (Fin k) ℝ) (Yz : Matrix (Fin m) (Fin 1) ℝ) :
    inContextLinearPrediction L Z Yz = ((m : ℝ)⁻¹) • (Z * L * Lᵀ * Zᵀ * Yz) :=
  rfl

/-- Slow-memory / fast-memory factorization
$\hat{\mathbf{Y}}_z = \mathbf{Z}(\mathbf{L}\mathbf{L}^{\top})
(\frac{1}{m}\mathbf{Z}^{\top}\mathbf{Y}_z)$. -/
theorem inContextLinearPrediction_eq_slow_fast {m k : ℕ} (L : Matrix (Fin k) (Fin k) ℝ)
    (Z : Matrix (Fin m) (Fin k) ℝ) (Yz : Matrix (Fin m) (Fin 1) ℝ) :
    inContextLinearPrediction L Z Yz = Z * (L * Lᵀ) * (((m : ℝ)⁻¹) • (Zᵀ * Yz)) := by
  rw [inContextLinearPrediction_def]
  simp only [Matrix.mul_smul, Matrix.mul_assoc]

/-- Structural link to `LinearTransformer.forward`: when the inference context $\mathbf{Z}$
shares the training covariance ($\Sigma_z = \Sigma_x$, $0 < m$), keeping slow memory
$\mathbf{W}_{\mathrm{Q}} = \mathbf{W}_{\mathrm{K}} = \mathbf{W}_{\mathrm{V}} = \mathbf{L}$
from $(\mathbf{X}, \mathbf{Y}_x)$ and setting the context head to
$\mathbf{P}_z = \frac{1}{m}\mathbf{L}^{\top}\mathbf{Z}^{\top}\mathbf{Y}_z$ makes
`T_ctx.forward Z` equal `inContextLinearPrediction L Z Yz`. -/
theorem olsTransformer_forward_context_eq_inContext {n m k : ℕ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : X.rank = k)
    {Z : Matrix (Fin m) (Fin k) ℝ} (hcov : empiricalCov Z = empiricalCov X)
    (Yz : Matrix (Fin m) (Fin 1) ℝ) :
    let T_ctx : LinearTransformer k := {
      wq := slowMemoryMatrix hn hX
      wk := slowMemoryMatrix hn hX
      wv := slowMemoryMatrix hn hX
      wffn := 1
      wp := ((m : ℝ)⁻¹) • ((slowMemoryMatrix hn hX)ᵀ * Zᵀ * Yz)
    }
    T_ctx.forward Z = inContextLinearPrediction (slowMemoryMatrix hn hX) Z Yz := by
  intro T_ctx
  have hz_white :
      ((m : ℝ)⁻¹) • ((slowMemoryMatrix hn hX)ᵀ * Zᵀ * Z * slowMemoryMatrix hn hX) = 1 := by
    have hcov_mul :
        ((m : ℝ)⁻¹) • ((slowMemoryMatrix hn hX)ᵀ * Zᵀ * Z * slowMemoryMatrix hn hX) =
          (slowMemoryMatrix hn hX)ᵀ * empiricalCov Z * slowMemoryMatrix hn hX := by
      rw [empiricalCov_def]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [hcov_mul, hcov]
    have hw := slowMemory_isWhitening hn hX
    rw [Matrix.isWhiteningMatrix_iff, Matrix.transpose_transpose] at hw
    exact hw
  calc T_ctx.forward Z
      = (Z * slowMemoryMatrix hn hX) *
          (((m : ℝ)⁻¹) • ((slowMemoryMatrix hn hX)ᵀ * Zᵀ * Z * slowMemoryMatrix hn hX)) *
          (((m : ℝ)⁻¹) • ((slowMemoryMatrix hn hX)ᵀ * Zᵀ * Yz)) := by
        rw [LinearTransformer.forward_def]
        dsimp [T_ctx]
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc]
    _ = (Z * slowMemoryMatrix hn hX) * (1 : Matrix (Fin k) (Fin k) ℝ) *
          (((m : ℝ)⁻¹) • ((slowMemoryMatrix hn hX)ᵀ * Zᵀ * Yz)) := by
        rw [hz_white]
    _ = inContextLinearPrediction (slowMemoryMatrix hn hX) Z Yz := by
        rw [Matrix.mul_one, inContextLinearPrediction_def]
        simp only [Matrix.mul_smul, Matrix.mul_assoc]

/-- Traditional static OLS recovery on noiseless linear data
$\mathbf{Y}_x = \mathbf{X}\boldsymbol{\beta}$:
$\hat{\boldsymbol{\beta}} =
\Sigma_x^{-1}(\frac{1}{n}\mathbf{X}^{\top}\mathbf{Y}_x) = \boldsymbol{\beta}$
and `olsEstimator X Yx = β`. -/
theorem staticOlsEstimator_recovery {n k : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : X.rank = k) (β : Matrix (Fin k) (Fin 1) ℝ) :
    (empiricalCov X)⁻¹ * (((n : ℝ)⁻¹) • (Xᵀ * (X * β))) = β ∧
      olsEstimator X (X * β) = β := by
  refine ⟨?_, ?_⟩
  · have hcov : ((n : ℝ)⁻¹) • (Xᵀ * (X * β)) = empiricalCov X * β := by
      rw [empiricalCov_def]
      simp only [Matrix.smul_mul, Matrix.mul_assoc]
    rw [hcov, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (empiricalCov_isUnit hn hX)),
      Matrix.one_mul]
  · calc olsEstimator X (X * β)
        = ((Xᵀ * X)⁻¹ * (Xᵀ * X)) * β := by
          simp only [olsEstimator_def, Matrix.mul_assoc]
      _ = (1 : Matrix (Fin k) (Fin k) ℝ) * β := by
          rw [Matrix.nonsing_inv_mul _
            ((Matrix.isUnit_iff_isUnit_det _).mp (gram_posDef_of_rank_eq hX).isUnit)]
      _ = β := Matrix.one_mul _

/-- In-context OLS-Transformer covariate-ratio law (Equation (10)): when
$\mathbf{Y}_z = \mathbf{Z}\boldsymbol{\beta}$ and
$\mathbf{L} = \mathrm{slowMemoryMatrix}(\mathbf{X})$,
$\hat{\mathbf{Y}}_z = \mathbf{Z}[\Sigma_x^{-1}\Sigma_z]\boldsymbol{\beta}$. -/
theorem inContextLinearPrediction_eq_cov_ratio {n m k : ℕ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : X.rank = k)
    (Z : Matrix (Fin m) (Fin k) ℝ) (β : Matrix (Fin k) (Fin 1) ℝ) :
    inContextLinearPrediction (slowMemoryMatrix hn hX) Z (Z * β) =
      Z * ((empiricalCov X)⁻¹ * empiricalCov Z) * β := by
  rw [inContextLinearPrediction_eq_slow_fast, slowMemoryMatrix_mul_transpose hn hX]
  have hfast : ((m : ℝ)⁻¹) • (Zᵀ * (Z * β)) = empiricalCov Z * β := by
    rw [empiricalCov_def]
    simp only [Matrix.smul_mul, Matrix.mul_assoc]
  rw [hfast]
  simp only [Matrix.mul_assoc]

/-- Exact in-context recovery under matching covariance: when $\Sigma_z = \Sigma_x$ (with
$0 < n$ and `X.rank = k`), $\Sigma_x^{-1}\Sigma_z = \mathbf{I}_k$ and
$\hat{\mathbf{Y}}_z = \mathbf{Z}\boldsymbol{\beta}$. -/
theorem inContextLinearPrediction_eq_of_cov_eq {n m k : ℕ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : X.rank = k)
    {Z : Matrix (Fin m) (Fin k) ℝ} (hcov : empiricalCov Z = empiricalCov X)
    (β : Matrix (Fin k) (Fin 1) ℝ) :
    inContextLinearPrediction (slowMemoryMatrix hn hX) Z (Z * β) = Z * β := by
  rw [inContextLinearPrediction_eq_cov_ratio hn hX Z β, hcov,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (empiricalCov_isUnit hn hX)),
    Matrix.mul_one]

/-- Explicit linear distortion under covariate shift:
$\hat{\mathbf{Y}}_z - \mathbf{Z}\boldsymbol{\beta} =
\mathbf{Z}[\Sigma_x^{-1}\Sigma_z - \mathbf{I}_k]\boldsymbol{\beta}$. -/
theorem inContextLinearPrediction_sub_groundTruth {n m k : ℕ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : X.rank = k)
    (Z : Matrix (Fin m) (Fin k) ℝ) (β : Matrix (Fin k) (Fin 1) ℝ) :
    inContextLinearPrediction (slowMemoryMatrix hn hX) Z (Z * β) - Z * β =
      Z * ((empiricalCov X)⁻¹ * empiricalCov Z - 1) * β := by
  rw [inContextLinearPrediction_eq_cov_ratio hn hX Z β, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one]

/-! ### Non-Degenerate Intended-Domain Witnesses (`n = 3, k = 2, m = 3`) -/

/-- Non-isotropic full-column-rank training design matrix
$\mathbf{X} \in \mathbb{R}^{3 \times 2}$ with rows $(1, 0), (0, 2), (1, 1)$. -/
def witnessX : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => 2
    | _, 0 => 1
    | _, _ => 1

/-- Ground-truth regression coefficient vector $\boldsymbol{\beta} = (2, -1)^{\top}$. -/
def witnessBeta : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i.val = 0 then 2 else -1

/-- Distinct design matrix $\mathbf{Z}_{\mathrm{same}} = -\mathbf{X} \ne \mathbf{X}$ having
identical empirical covariance $\Sigma_{z,\mathrm{same}} = \Sigma_x$. -/
def witnessZSameCov : Matrix (Fin 3) (Fin 2) ℝ :=
  -witnessX

/-- Shifted-covariance inference design matrix
$\mathbf{Z} \in \mathbb{R}^{3 \times 2}$ with rows $(2, 0), (0, 1), (1, 0)$. -/
def witnessZ : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 2
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => 1
    | _, 0 => 1
    | _, _ => 0

/-- Noisy response vector $\mathbf{Y}_{\mathrm{noisy}} = \mathbf{X}\boldsymbol{\beta} +
(0, 0, 1)^{\top}$ outside the column space of $\mathbf{X}$. -/
def witnessNoisyY : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦
    match i.val with
    | 0 => 2
    | 1 => -2
    | _ => 2

/-- `witnessX` has full column rank (`witnessX.rank = 2`). -/
theorem witnessX_rank_eq_two : witnessX.rank = 2 := by
  change witnessX.rank = Fintype.card (Fin 2)
  rw [Matrix.rank_eq_card_iff_mulVec_injective]
  intro u v huv
  have h0 : (witnessX *ᵥ u) (0 : Fin 3) = (witnessX *ᵥ v) (0 : Fin 3) := congr_fun huv 0
  have h1 : (witnessX *ᵥ u) (1 : Fin 3) = (witnessX *ᵥ v) (1 : Fin 3) := congr_fun huv 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, witnessX, Matrix.of_apply] at h0 h1
  norm_num at h0 h1
  ext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] at * <;> linarith

/-- Non-triviality of the target signal $\mathbf{X}\boldsymbol{\beta} \ne 0$. -/
theorem witness_target_ne_zero : witnessX * witnessBeta ≠ 0 := by
  intro hzero
  have h0 := congr_fun (congr_fun hzero (0 : Fin 3)) (0 : Fin 1)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, witnessX, witnessBeta, Matrix.of_apply,
    Matrix.zero_apply] at h0
  norm_num at h0

/-- Joint non-vacuity verification for the Main Theorem on `(witnessX, witnessNoisyY)`:
the OLS-Transformer forward pass reproduces the exact non-zero-residual OLS projection. -/
theorem witness_olsTransformer_exact :
    (olsTransformer (by decide : 0 < 3) witnessX_rank_eq_two witnessNoisyY).forward witnessX =
      olsPrediction witnessX witnessNoisyY :=
  olsTransformer_forward_eq_olsPrediction (by decide : 0 < 3) witnessX_rank_eq_two witnessNoisyY

/-- Non-degeneracy of the noisy OLS fit: `olsObjective witnessX witnessNoisyY
(olsEstimator witnessX witnessNoisyY) > 0`. -/
theorem witness_noisy_ols_positive_residual :
    0 < olsObjective witnessX witnessNoisyY (olsEstimator witnessX witnessNoisyY) := by
  refine lt_of_le_of_ne (olsObjective_nonneg _ _ _) fun heq ↦ ?_
  have hzero := heq.symm
  rw [olsObjective_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hzero
  have r0 := sq_eq_zero_iff.mp (hzero (0 : Fin 3) (Finset.mem_univ _))
  have r1 := sq_eq_zero_iff.mp (hzero (1 : Fin 3) (Finset.mem_univ _))
  have r2 := sq_eq_zero_iff.mp (hzero (2 : Fin 3) (Finset.mem_univ _))
  simp only [Matrix.mul_apply, Fin.sum_univ_two, witnessX, witnessNoisyY,
    Matrix.of_apply] at r0 r1 r2
  norm_num at r0 r1 r2
  linarith

/-- Joint verification of matching-covariance recovery on distinct designs
`witnessZSameCov ≠ witnessX` with `empiricalCov witnessZSameCov = empiricalCov witnessX`. -/
theorem witness_same_cov_recovery :
    witnessZSameCov ≠ witnessX ∧
      empiricalCov witnessZSameCov = empiricalCov witnessX ∧
      inContextLinearPrediction (slowMemoryMatrix (by decide : 0 < 3) witnessX_rank_eq_two)
        witnessZSameCov (witnessZSameCov * witnessBeta) = witnessZSameCov * witnessBeta := by
  have hne : witnessZSameCov ≠ witnessX := by
    intro heq
    have h00 := congr_fun (congr_fun heq (0 : Fin 3)) (0 : Fin 2)
    simp only [witnessZSameCov, Matrix.neg_apply, witnessX, Matrix.of_apply] at h00
    norm_num at h00
  have hcov : empiricalCov witnessZSameCov = empiricalCov witnessX := by
    simp [witnessZSameCov, empiricalCov_def]
  exact ⟨hne, hcov,
    inContextLinearPrediction_eq_of_cov_eq (by decide : 0 < 3) witnessX_rank_eq_two hcov
      witnessBeta⟩

/-- Joint non-vacuity and separation check for covariate shift: on `(witnessX, witnessZ)`
with $\Sigma_z \ne \Sigma_x$, the in-context OLS-Transformer prediction differs strictly from
$\mathbf{Z}\boldsymbol{\beta}$. -/
theorem witness_covariate_shift_distortion :
    inContextLinearPrediction (slowMemoryMatrix (by decide : 0 < 3) witnessX_rank_eq_two)
      witnessZ (witnessZ * witnessBeta) ≠ witnessZ * witnessBeta := by
  intro heq
  have hcovX_mul :
      empiricalCov witnessX *
        ((empiricalCov witnessX)⁻¹ * empiricalCov witnessZ) = empiricalCov witnessZ := by
    rw [← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp
          (empiricalCov_isUnit (by decide : 0 < 3) witnessX_rank_eq_two)),
      Matrix.one_mul]
  have hratio :
      witnessZ * ((empiricalCov witnessX)⁻¹ * empiricalCov witnessZ) * witnessBeta =
        witnessZ * witnessBeta := by
    rwa [inContextLinearPrediction_eq_cov_ratio (by decide : 0 < 3) witnessX_rank_eq_two
      witnessZ witnessBeta] at heq
  set w : Matrix (Fin 2) (Fin 1) ℝ :=
    ((empiricalCov witnessX)⁻¹ * empiricalCov witnessZ) * witnessBeta - witnessBeta
  have hZw : witnessZ * w = 0 := by
    dsimp [w]
    rw [Matrix.mul_sub]
    simp only [Matrix.mul_assoc] at hratio ⊢
    rw [hratio, sub_self]
  have hw0 : w = 0 := by
    have h0 := congr_fun (congr_fun hZw (0 : Fin 3)) (0 : Fin 1)
    have h1 := congr_fun (congr_fun hZw (1 : Fin 3)) (0 : Fin 1)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, witnessZ, Matrix.of_apply,
      Matrix.zero_apply] at h0 h1
    norm_num at h0 h1
    ext i m
    fin_cases i <;> fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.zero_apply] at * <;>
      linarith
  have hcov_beta : empiricalCov witnessZ * witnessBeta = empiricalCov witnessX * witnessBeta := by
    have h1 : ((empiricalCov witnessX)⁻¹ * empiricalCov witnessZ) * witnessBeta = witnessBeta :=
      sub_eq_zero.mp hw0
    calc empiricalCov witnessZ * witnessBeta
        = (empiricalCov witnessX * ((empiricalCov witnessX)⁻¹ * empiricalCov witnessZ)) *
            witnessBeta := by rw [hcovX_mul]
      _ = empiricalCov witnessX *
            (((empiricalCov witnessX)⁻¹ * empiricalCov witnessZ) * witnessBeta) := by
          rw [Matrix.mul_assoc]
      _ = empiricalCov witnessX * witnessBeta := by rw [h1]
  have h00 := congr_fun (congr_fun hcov_beta (0 : Fin 2)) (0 : Fin 1)
  simp only [empiricalCov_def, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_three, Fin.sum_univ_two, witnessX, witnessZ,
    witnessBeta, Matrix.of_apply, smul_eq_mul] at h00
  norm_num at h00

end Papers.arxiv_2604_13656
