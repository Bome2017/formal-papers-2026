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

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Single-Layer Linear Transformer and Ordinary Least Squares

This module defines the single-layer Linear Transformer architecture and bridges the Ordinary
Least Squares (OLS) linear regression estimator on matrix-column responses
`X : Matrix (Fin n) (Fin k) ℝ`, `Y : Matrix (Fin n) (Fin 1) ℝ` directly to the canonical
`TauCeti` empirical covariance (`Matrix.sampleCovariance`) and `PaperLib` multivariate OLS
(`ProbabilityTheory.gramMatrix`, `ProbabilityTheory.olsObjective`,
`ProbabilityTheory.multipleOlsEstimate`) frameworks.

## Main declarations

- `Papers.arxiv_2604_13656.LinearTransformer`: parameter bundle `(W_Q, W_K, W_V, W_FFN, W_P)`
  of a single-layer Linear Transformer with feature dimension `k`.
- `Papers.arxiv_2604_13656.LinearTransformer.linearAttention`: scaled linear self-attention
  $\frac{1}{n}(\mathbf{X}\mathbf{W}_{\mathrm{Q}})(\mathbf{X}\mathbf{W}_{\mathrm{K}})^{\top}
  (\mathbf{X}\mathbf{W}_{\mathrm{V}})$.
- `Papers.arxiv_2604_13656.LinearTransformer.forward`: forward pass
  $\mathrm{Output}(\mathbf{X})$ through linear attention, feed-forward weights, and output head.
- `Papers.arxiv_2604_13656.empiricalCov`: empirical covariance matrix
  $\Sigma = \frac{1}{n}\mathbf{X}^{\top}\mathbf{X} = \mathrm{sampleCovariance}(\mathbf{X}^{\top})$.
- `Papers.arxiv_2604_13656.olsObjective`, `Papers.arxiv_2604_13656.olsEstimator`,
  `Papers.arxiv_2604_13656.olsPrediction`: squared-error objective, closed-form OLS coefficient
  vector $\hat{\boldsymbol{\beta}} = (\mathbf{X}^{\top}\mathbf{X})^{-1}\mathbf{X}^{\top}\mathbf{Y}$,
  and closed-form OLS prediction $\hat{\mathbf{Y}} = \mathbf{X}\hat{\boldsymbol{\beta}}$,
  delegating optimality and uniqueness to `ProbabilityTheory.multipleOlsEstimate`.

## Source correspondence

- `MAIN.tex` (`arXiv:2604.13656v1`, Section 2.1,
  `subsec: theorem statement`, Equations (1)–(2)).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_13656

open Matrix

/-- Parameter matrices `(W_Q, W_K, W_V, W_FFN, W_P)` of a single-layer Linear Transformer with
feature dimension `k` and scalar output head. -/
@[ext]
structure LinearTransformer (k : ℕ) where
  /-- Query projection matrix $\mathbf{W}_{\mathrm{Q}} \in \mathbb{R}^{k \times k}$. -/
  wq : Matrix (Fin k) (Fin k) ℝ
  /-- Key projection matrix $\mathbf{W}_{\mathrm{K}} \in \mathbb{R}^{k \times k}$. -/
  wk : Matrix (Fin k) (Fin k) ℝ
  /-- Value projection matrix $\mathbf{W}_{\mathrm{V}} \in \mathbb{R}^{k \times k}$. -/
  wv : Matrix (Fin k) (Fin k) ℝ
  /-- Feed-forward network weight matrix $\mathbf{W}_{\mathrm{FFN}} \in \mathbb{R}^{k \times k}$. -/
  wffn : Matrix (Fin k) (Fin k) ℝ
  /-- Output head projection vector $\mathbf{W}_{\mathrm{P}} \in \mathbb{R}^{k \times 1}$. -/
  wp : Matrix (Fin k) (Fin 1) ℝ

namespace LinearTransformer

/-- Linear self-attention mechanism
$\frac{1}{n}(\mathbf{X}\mathbf{W}_{\mathrm{Q}})(\mathbf{X}\mathbf{W}_{\mathrm{K}})^{\top}
(\mathbf{X}\mathbf{W}_{\mathrm{V}})$ without Softmax or layer normalization. -/
noncomputable def linearAttention {n k : ℕ} (T : LinearTransformer k)
    (X : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin n) (Fin k) ℝ :=
  ((n : ℝ)⁻¹) • ((X * T.wq) * (X * T.wk)ᵀ * (X * T.wv))

/-- Definitional expansion of `LinearTransformer.linearAttention`. -/
lemma linearAttention_def {n k : ℕ} (T : LinearTransformer k) (X : Matrix (Fin n) (Fin k) ℝ) :
    T.linearAttention X = ((n : ℝ)⁻¹) • ((X * T.wq) * (X * T.wk)ᵀ * (X * T.wv)) :=
  rfl

/-- Entrywise evaluation of `LinearTransformer.linearAttention`. -/
@[simp, grind =]
lemma linearAttention_apply {n k : ℕ} (T : LinearTransformer k) (X : Matrix (Fin n) (Fin k) ℝ)
    (i : Fin n) (j : Fin k) :
    T.linearAttention X i j =
      (n : ℝ)⁻¹ * (((X * T.wq) * (X * T.wk)ᵀ * (X * T.wv)) i j) :=
  rfl

/-- Forward pass of a single-layer Linear Transformer:
$\mathrm{Output}(\mathbf{X}) = \frac{1}{n}(\mathbf{X}\mathbf{W}_{\mathrm{Q}})
(\mathbf{X}\mathbf{W}_{\mathrm{K}})^{\top}(\mathbf{X}\mathbf{W}_{\mathrm{V}})
\mathbf{W}_{\mathrm{FFN}}\mathbf{W}_{\mathrm{P}}$. -/
noncomputable def forward {n k : ℕ} (T : LinearTransformer k)
    (X : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin n) (Fin 1) ℝ :=
  T.linearAttention X * T.wffn * T.wp

/-- Modular factorization `T.forward X = T.linearAttention X * T.wffn * T.wp`. -/
lemma forward_eq_mul {n k : ℕ} (T : LinearTransformer k) (X : Matrix (Fin n) (Fin k) ℝ) :
    T.forward X = T.linearAttention X * T.wffn * T.wp :=
  rfl

/-- Definitional expansion of `LinearTransformer.forward` in terms of the weight matrices. -/
lemma forward_def {n k : ℕ} (T : LinearTransformer k) (X : Matrix (Fin n) (Fin k) ℝ) :
    T.forward X =
      ((n : ℝ)⁻¹) • ((X * T.wq) * (X * T.wk)ᵀ * (X * T.wv)) * T.wffn * T.wp :=
  rfl

/-- Entrywise evaluation of `LinearTransformer.forward`. -/
@[simp, grind =]
lemma forward_apply {n k : ℕ} (T : LinearTransformer k) (X : Matrix (Fin n) (Fin k) ℝ)
    (i : Fin n) (j : Fin 1) :
    T.forward X i j = (T.linearAttention X * T.wffn * T.wp) i j :=
  rfl

end LinearTransformer

/-- Empirical covariance matrix $\Sigma = \frac{1}{n}\mathbf{X}^{\top}\mathbf{X}$ of a design
matrix $\mathbf{X} \in \mathbb{R}^{n \times k}$, defined via the canonical sample covariance
`Matrix.sampleCovariance Xᵀ`. -/
noncomputable def empiricalCov {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.sampleCovariance Xᵀ

/-- Bridge identity connecting `empiricalCov X` to `Matrix.sampleCovariance Xᵀ`. -/
lemma empiricalCov_eq_sampleCovariance {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) :
    empiricalCov X = Matrix.sampleCovariance Xᵀ :=
  rfl

/-- Algebraic expansion `empiricalCov X = n⁻¹ • (Xᵀ * X)`. -/
lemma empiricalCov_def {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) :
    empiricalCov X = ((n : ℝ)⁻¹) • (Xᵀ * X) := by
  simp [empiricalCov, Matrix.sampleCovariance_def, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose]

/-- Entrywise evaluation of `empiricalCov X`. -/
@[simp, grind =]
lemma empiricalCov_apply {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (a b : Fin k) :
    empiricalCov X a b = (n : ℝ)⁻¹ * ∑ i : Fin n, X i a * X i b := by
  simp [empiricalCov_def, Matrix.mul_apply, smul_eq_mul]

/-- Symmetry of the empirical covariance matrix `empiricalCov X`. -/
theorem empiricalCov_isSymm {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) :
    (empiricalCov X).IsSymm := by
  simpa [empiricalCov, Matrix.isHermitian_iff_isSymm] using
    Matrix.isHermitian_sampleCovariance (Xᵀ)

/-- Positive semidefiniteness of the empirical covariance matrix `empiricalCov X`. -/
theorem empiricalCov_posSemidef {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) :
    (empiricalCov X).PosSemidef := by
  simpa [empiricalCov] using Matrix.posSemidef_sampleCovariance (Xᵀ)

/-- Ordinary Least Squares squared-error objective
$\|\mathbf{Y} - \mathbf{X}\boldsymbol{\beta}\|^2 =
\sum_{i=1}^n (Y_i - (\mathbf{X}\boldsymbol{\beta})_i)^2$, defined via canonical
`ProbabilityTheory.olsObjective`. -/
noncomputable def olsObjective {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (Y : Matrix (Fin n) (Fin 1) ℝ) (β : Matrix (Fin k) (Fin 1) ℝ) : ℝ :=
  ProbabilityTheory.olsObjective X (Y.col 0) (β.col 0)

/-- Bridge identity connecting `olsObjective` to `ProbabilityTheory.olsObjective`. -/
lemma olsObjective_eq_canonical {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (Y : Matrix (Fin n) (Fin 1) ℝ) (β : Matrix (Fin k) (Fin 1) ℝ) :
    olsObjective X Y β = ProbabilityTheory.olsObjective X (Y.col 0) (β.col 0) :=
  rfl

/-- Entrywise sum-of-squares expansion of `olsObjective`. -/
@[simp, grind =]
lemma olsObjective_def {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (Y : Matrix (Fin n) (Fin 1) ℝ) (β : Matrix (Fin k) (Fin 1) ℝ) :
    olsObjective X Y β = ∑ i : Fin n, (Y i (0 : Fin 1) - (X * β) i (0 : Fin 1)) ^ 2 := by
  simp only [olsObjective, ProbabilityTheory.olsObjective_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcol : (X *ᵥ β.col 0) i = (X * β) i (0 : Fin 1) := by
    simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, Matrix.col_apply]
  simp [Matrix.col_apply, hcol]

/-- Unconditional nonnegativity of `olsObjective`. -/
lemma olsObjective_nonneg {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (Y : Matrix (Fin n) (Fin 1) ℝ) (β : Matrix (Fin k) (Fin 1) ℝ) :
    0 ≤ olsObjective X Y β :=
  ProbabilityTheory.olsObjective_nonneg X (Y.col 0) (β.col 0)

/-- Closed-form Ordinary Least Squares coefficient estimator
$\hat{\boldsymbol{\beta}} = (\mathbf{X}^{\top}\mathbf{X})^{-1}\mathbf{X}^{\top}\mathbf{Y}$,
defined as the column-matrix lift of canonical `ProbabilityTheory.multipleOlsEstimate`. -/
noncomputable def olsEstimator {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (Y : Matrix (Fin n) (Fin 1) ℝ) : Matrix (Fin k) (Fin 1) ℝ :=
  Matrix.replicateCol (Fin 1) (ProbabilityTheory.multipleOlsEstimate X (Y.col 0))

/-- Bridge identity relating `olsEstimator` to `ProbabilityTheory.multipleOlsEstimate`. -/
lemma olsEstimator_col_eq {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (Y : Matrix (Fin n) (Fin 1) ℝ) :
    (olsEstimator X Y).col 0 = ProbabilityTheory.multipleOlsEstimate X (Y.col 0) := by
  ext j
  simp [olsEstimator, Matrix.col_apply, Matrix.replicateCol_apply]

/-- Matrix-product formula
$\hat{\boldsymbol{\beta}} = (\mathbf{X}^{\top}\mathbf{X})^{-1}\mathbf{X}^{\top}\mathbf{Y}$
for `olsEstimator`. -/
lemma olsEstimator_def {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (Y : Matrix (Fin n) (Fin 1) ℝ) :
    olsEstimator X Y = (Xᵀ * X)⁻¹ * Xᵀ * Y := by
  ext j m
  fin_cases m
  simp only [olsEstimator, Matrix.replicateCol_apply, ProbabilityTheory.multipleOlsEstimate_def,
    ProbabilityTheory.gramMatrix_def, Matrix.mulVec_mulVec]
  simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, Matrix.col_apply]

/-- Entrywise evaluation of `olsEstimator`. -/
@[simp, grind =]
lemma olsEstimator_apply {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (Y : Matrix (Fin n) (Fin 1) ℝ) (j : Fin k) (m : Fin 1) :
    olsEstimator X Y j m = ProbabilityTheory.multipleOlsEstimate X (Y.col 0) j := by
  simp [olsEstimator, Matrix.replicateCol_apply]

/-- Closed-form Ordinary Least Squares prediction
$\hat{\mathbf{Y}} = \mathbf{X}\hat{\boldsymbol{\beta}} =
\mathbf{X}(\mathbf{X}^{\top}\mathbf{X})^{-1}\mathbf{X}^{\top}\mathbf{Y}$. -/
noncomputable def olsPrediction {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (Y : Matrix (Fin n) (Fin 1) ℝ) : Matrix (Fin n) (Fin 1) ℝ :=
  X * olsEstimator X Y

/-- Definitional expansion of `olsPrediction`. -/
lemma olsPrediction_def {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (Y : Matrix (Fin n) (Fin 1) ℝ) :
    olsPrediction X Y = X * olsEstimator X Y :=
  rfl

/-- Explicit formula $\hat{\mathbf{Y}} =
\mathbf{X}(\mathbf{X}^{\top}\mathbf{X})^{-1}\mathbf{X}^{\top}\mathbf{Y}$ for `olsPrediction`. -/
theorem olsPrediction_eq {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (Y : Matrix (Fin n) (Fin 1) ℝ) :
    olsPrediction X Y = X * (Xᵀ * X)⁻¹ * Xᵀ * Y := by
  simp only [olsPrediction, olsEstimator_def, Matrix.mul_assoc]

/-- Column evaluation of `olsPrediction` via `ProbabilityTheory.multipleOlsEstimate`. -/
@[simp, grind =]
lemma olsPrediction_apply {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (Y : Matrix (Fin n) (Fin 1) ℝ) (i : Fin n) (m : Fin 1) :
    olsPrediction X Y i m = (X *ᵥ ProbabilityTheory.multipleOlsEstimate X (Y.col 0)) i := by
  fin_cases m
  simp [olsPrediction, olsEstimator, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.replicateCol_apply]

/-- Invertibility of the Gram determinant (`IsUnit (ProbabilityTheory.gramMatrix X).det`)
from full column rank `X.rank = k`. -/
theorem isUnit_det_gram_of_rank_eq {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : X.rank = k) : IsUnit (ProbabilityTheory.gramMatrix X).det := by
  have hinj : Function.Injective X.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective X).mp (by simpa using hX)
  exact (ProbabilityTheory.isUnit_det_gramMatrix_iff_injective X).mpr hinj

/-- If `X : Matrix (Fin n) (Fin k) ℝ` has full column rank (`X.rank = k`), then its Gram matrix
$\mathbf{X}^{\top}\mathbf{X}$ is positive definite, via
`ProbabilityTheory.posDef_gramMatrix_iff_injective`. -/
theorem gram_posDef_of_rank_eq {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : X.rank = k) : (Xᵀ * X).PosDef := by
  have hinj : Function.Injective X.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective X).mp (by simpa using hX)
  simpa [ProbabilityTheory.gramMatrix_def] using
    (ProbabilityTheory.posDef_gramMatrix_iff_injective X).mpr hinj

/-- When the sample count `n` is positive and `X` has full column rank (`X.rank = k`), the
empirical covariance matrix $\Sigma = \frac{1}{n}\mathbf{X}^{\top}\mathbf{X}$ is positive
definite. -/
theorem empiricalCov_posDef {n k : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : X.rank = k) : (empiricalCov X).PosDef := by
  have hgram := gram_posDef_of_rank_eq hX
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · exact Matrix.isHermitian_iff_isSymm.mpr (empiricalCov_isSymm X)
  · rw [empiricalCov_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn)) (hgram.dotProduct_mulVec_pos hv)

/-- When `0 < n` and `X.rank = k`, the empirical covariance matrix
$\Sigma = \frac{1}{n}\mathbf{X}^{\top}\mathbf{X}$ is invertible (`IsUnit`). -/
theorem empiricalCov_isUnit {n k : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : X.rank = k) : IsUnit (empiricalCov X) :=
  (empiricalCov_posDef hn hX).isUnit

/-- Normal equations $\mathbf{X}^{\top}\mathbf{X}\hat{\boldsymbol{\beta}} =
\mathbf{X}^{\top}\mathbf{Y}$ satisfied by `olsEstimator` when `X` has full column rank, proved
via `ProbabilityTheory.gramMatrix_mulVec_multipleOlsEstimate`. -/
theorem gram_mul_olsEstimator {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : X.rank = k) (Y : Matrix (Fin n) (Fin 1) ℝ) :
    Xᵀ * X * olsEstimator X Y = Xᵀ * Y := by
  have hnorm :=
    ProbabilityTheory.gramMatrix_mulVec_multipleOlsEstimate (isUnit_det_gram_of_rank_eq hX)
      (Y.col 0)
  ext j m
  fin_cases m
  have hj := congr_fun hnorm j
  simpa [ProbabilityTheory.gramMatrix_def, olsEstimator, Matrix.mul_apply, Matrix.mulVec,
    dotProduct, Matrix.replicateCol_apply, Matrix.col_apply] using hj

/-- Orthogonal (Pythagorean) decomposition of the OLS squared-error objective around
$\hat{\boldsymbol{\beta}} = \mathrm{olsEstimator}(\mathbf{X}, \mathbf{Y})$, proved via
`ProbabilityTheory.olsObjective_eq_add_of_normalEq`. -/
theorem olsObjective_eq_add_residual_sq {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : X.rank = k) (Y : Matrix (Fin n) (Fin 1) ℝ) (β : Matrix (Fin k) (Fin 1) ℝ) :
    olsObjective X Y β =
      olsObjective X Y (olsEstimator X Y) +
        ∑ i : Fin n, (X * (β - olsEstimator X Y)) i (0 : Fin 1) ^ 2 := by
  have hnorm :
      ProbabilityTheory.gramMatrix X *ᵥ (olsEstimator X Y).col 0 = Xᵀ *ᵥ (Y.col 0) := by
    rw [olsEstimator_col_eq]
    exact ProbabilityTheory.gramMatrix_mulVec_multipleOlsEstimate (isUnit_det_gram_of_rank_eq hX)
      (Y.col 0)
  have heq := ProbabilityTheory.olsObjective_eq_add_of_normalEq hnorm (β.col 0)
  rw [olsObjective_eq_canonical, heq, olsObjective_eq_canonical]
  have hsub : ∀ i : Fin n,
      (X *ᵥ (β.col 0 - (olsEstimator X Y).col 0)) i =
        (X * (β - olsEstimator X Y)) i (0 : Fin 1) := fun i ↦ by
    simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, Matrix.col_apply, mul_sub]
  simp_rw [hsub]

/-- Global optimality of `olsEstimator`, proved via
`ProbabilityTheory.olsObjective_multipleOlsEstimate_le`. -/
theorem olsEstimator_isMinOn {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : X.rank = k) (Y : Matrix (Fin n) (Fin 1) ℝ) (β : Matrix (Fin k) (Fin 1) ℝ) :
    olsObjective X Y (olsEstimator X Y) ≤ olsObjective X Y β := by
  rw [olsObjective_eq_canonical, olsObjective_eq_canonical, olsEstimator_col_eq]
  exact ProbabilityTheory.olsObjective_multipleOlsEstimate_le (isUnit_det_gram_of_rank_eq hX)
    (Y.col 0) (β.col 0)

/-- Uniqueness of the OLS minimizer, proved via
`ProbabilityTheory.isMinOn_olsObjective_iff_eq_multipleOlsEstimate`. -/
theorem olsEstimator_unique_minimizer {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : X.rank = k) {Y : Matrix (Fin n) (Fin 1) ℝ} {β : Matrix (Fin k) (Fin 1) ℝ}
    (hmin : olsObjective X Y β ≤ olsObjective X Y (olsEstimator X Y)) :
    β = olsEstimator X Y := by
  have hisMin : IsMinOn (ProbabilityTheory.olsObjective X (Y.col 0)) Set.univ (β.col 0) := by
    intro γ _
    calc ProbabilityTheory.olsObjective X (Y.col 0) (β.col 0)
        = olsObjective X Y β := rfl
      _ ≤ olsObjective X Y (olsEstimator X Y) := hmin
      _ = ProbabilityTheory.olsObjective X (Y.col 0)
            (ProbabilityTheory.multipleOlsEstimate X (Y.col 0)) := by
          rw [olsObjective_eq_canonical, olsEstimator_col_eq]
      _ ≤ ProbabilityTheory.olsObjective X (Y.col 0) γ :=
          ProbabilityTheory.olsObjective_multipleOlsEstimate_le (isUnit_det_gram_of_rank_eq hX)
            (Y.col 0) γ
  have hcol : β.col 0 = ProbabilityTheory.multipleOlsEstimate X (Y.col 0) :=
    (ProbabilityTheory.isMinOn_olsObjective_iff_eq_multipleOlsEstimate
      (isUnit_det_gram_of_rank_eq hX) (Y.col 0) (β.col 0)).mp hisMin
  ext j m
  fin_cases m
  have hj := congr_fun hcol j
  simpa [Matrix.col_apply, olsEstimator_apply] using hj

end Papers.arxiv_2604_13656
