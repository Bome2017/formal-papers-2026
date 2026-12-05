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

public import PaperLib.Statistics.Whitening.Basic
public import Papers.arxiv_2604_13656.LinearTransformer

/-!
# Spectral Construction of the OLS-Transformer Isomorphism

This module formalizes the constructive spectral proof that Ordinary Least Squares (OLS)
regression is a special case of a single-layer Linear Transformer, bridged directly to the
canonical whitening API `Matrix.IsWhiteningMatrix` (`PaperLib.Statistics.Whitening.Basic`).
Given a full-column-rank design matrix `X : Matrix (Fin n) (Fin k) ℝ` with `0 < n` and response
`Y : Matrix (Fin n) (Fin 1) ℝ`, we use the orthogonal eigen-decomposition
$\Sigma = \frac{1}{n}\mathbf{X}^{\top}\mathbf{X} = \mathbf{V}\boldsymbol{\Lambda}\mathbf{V}^{\top}$
to define the slow-memory matrix $\mathbf{L} = \mathbf{V}\boldsymbol{\Lambda}^{-1/2}$ and head
projection $\mathbf{P} = \frac{1}{n}\mathbf{L}^{\top}\mathbf{X}^{\top}\mathbf{Y}$, verify that
$\mathbf{L}^{\top}$ is a whitening matrix for $\Sigma$ (`Matrix.IsWhiteningMatrix`), and prove
that `olsTransformer` computes `olsPrediction X Y` in a single forward pass.

## Main declarations

- `Papers.arxiv_2604_13656.covEigenbasis`, `Papers.arxiv_2604_13656.covEigenvalues`,
  `Papers.arxiv_2604_13656.empiricalCov_spectral_decomp`: orthogonal eigen-decomposition
  $\Sigma = \mathbf{V}\boldsymbol{\Lambda}\mathbf{V}^{\top}$ of the empirical covariance matrix.
- `Papers.arxiv_2604_13656.slowMemoryMatrix`: inverse square-root factor
  $\mathbf{L} = \mathbf{V}\boldsymbol{\Lambda}^{-1/2}$.
- `Papers.arxiv_2604_13656.slowMemory_isWhitening`,
  `Papers.arxiv_2604_13656.slowMemoryMatrix_mul_transpose`,
  `Papers.arxiv_2604_13656.gram_inv_eq_slowMemory`: canonical whitening characterization
  `Matrix.IsWhiteningMatrix (empiricalCov X) (slowMemoryMatrix hn hX)ᵀ`, factorizations
  $\mathbf{L}\mathbf{L}^{\top} = \Sigma^{-1}$ and
  $(\mathbf{X}^{\top}\mathbf{X})^{-1} = \frac{1}{n}\mathbf{L}\mathbf{L}^{\top}$.
- `Papers.arxiv_2604_13656.fastMemoryHead`,
  `Papers.arxiv_2604_13656.olsEstimator_eq_slowMemory_mul_head`: coefficient decomposition
  $\hat{\boldsymbol{\beta}} = \mathbf{L}\mathbf{P}$ with
  $\mathbf{P} = \frac{1}{n}\mathbf{L}^{\top}\mathbf{X}^{\top}\mathbf{Y}$.
- `Papers.arxiv_2604_13656.slowMemory_whitening`: whitening identity
  $\frac{1}{n}\mathbf{L}^{\top}\mathbf{X}^{\top}\mathbf{X}\mathbf{L} = \mathbf{I}_k$.
- `Papers.arxiv_2604_13656.olsTransformer`,
  `Papers.arxiv_2604_13656.olsTransformer_linearAttention_eq`,
  `Papers.arxiv_2604_13656.olsTransformer_forward_eq_olsPrediction`,
  `Papers.arxiv_2604_13656.exists_linearTransformer_eq_olsPrediction`: constructive
  OLS-Transformer configuration and Main Theorem showing
  $\mathrm{Output}(\mathbf{X}) = \hat{\mathbf{Y}}$.

## Source correspondence

- `MAIN.tex` (`arXiv:2604.13656v1`, Section 2.1–2.2,
  `subsec: theorem statement` and `subsec: theoretical proof`, Equations (3)–(8)).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_13656

open Matrix

/-- Orthogonal matrix of eigenvectors $\mathbf{V} \in \mathbb{R}^{k \times k}$ from the
spectral decomposition $\Sigma = \mathbf{V}\boldsymbol{\Lambda}\mathbf{V}^{\top}$ of the
empirical covariance matrix $\Sigma = \frac{1}{n}\mathbf{X}^{\top}\mathbf{X}$. -/
noncomputable def covEigenbasis {n k : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : X.rank = k) : Matrix (Fin k) (Fin k) ℝ :=
  ((empiricalCov_posDef hn hX).isHermitian.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)

/-- Positive eigenvalues $\lambda_1, \ldots, \lambda_k > 0$ of the empirical covariance matrix
$\Sigma = \frac{1}{n}\mathbf{X}^{\top}\mathbf{X}$. -/
noncomputable def covEigenvalues {n k : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : X.rank = k) : Fin k → ℝ :=
  (empiricalCov_posDef hn hX).isHermitian.eigenvalues

/-- Positivity of every eigenvalue $\lambda_i > 0$ of
$\Sigma = \frac{1}{n}\mathbf{X}^{\top}\mathbf{X}$. -/
theorem covEigenvalues_pos {n k : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : X.rank = k) (i : Fin k) : 0 < covEigenvalues hn hX i :=
  (empiricalCov_posDef hn hX).eigenvalues_pos i

/-- Orthogonality $\mathbf{V}^{\top}\mathbf{V} = \mathbf{I}_k$ of `covEigenbasis`. -/
theorem covEigenbasis_transpose_mul_self {n k : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : X.rank = k) : (covEigenbasis hn hX)ᵀ * covEigenbasis hn hX = 1 := by
  have hU := Unitary.coe_star_mul_self (empiricalCov_posDef hn hX).isHermitian.eigenvectorUnitary
  simpa [covEigenbasis, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    using hU

/-- Orthogonality $\mathbf{V}\mathbf{V}^{\top} = \mathbf{I}_k$ of `covEigenbasis`. -/
theorem covEigenbasis_mul_transpose {n k : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : X.rank = k) : covEigenbasis hn hX * (covEigenbasis hn hX)ᵀ = 1 := by
  have hU := Unitary.coe_mul_star_self (empiricalCov_posDef hn hX).isHermitian.eigenvectorUnitary
  simpa [covEigenbasis, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    using hU

/-- Orthogonal eigen-decomposition $\Sigma = \mathbf{V}\boldsymbol{\Lambda}\mathbf{V}^{\top}$
of the empirical covariance matrix $\Sigma = \frac{1}{n}\mathbf{X}^{\top}\mathbf{X}$. -/
theorem empiricalCov_spectral_decomp {n k : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : X.rank = k) :
    empiricalCov X =
      covEigenbasis hn hX * Matrix.diagonal (covEigenvalues hn hX) * (covEigenbasis hn hX)ᵀ := by
  have hspec := (empiricalCov_posDef hn hX).isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  simpa [covEigenbasis, covEigenvalues, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hspec

/-- Slow-memory whitening matrix $\mathbf{L} = \mathbf{V}\boldsymbol{\Lambda}^{-1/2}$ built from
the orthogonal eigen-decomposition $\Sigma = \mathbf{V}\boldsymbol{\Lambda}\mathbf{V}^{\top}$ of
the empirical covariance matrix. -/
noncomputable def slowMemoryMatrix {n k : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : X.rank = k) : Matrix (Fin k) (Fin k) ℝ :=
  covEigenbasis hn hX * Matrix.diagonal (fun i ↦ (Real.sqrt (covEigenvalues hn hX i))⁻¹)

/-- Definitional expansion of `slowMemoryMatrix`. -/
lemma slowMemoryMatrix_def {n k : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : X.rank = k) :
    slowMemoryMatrix hn hX =
      covEigenbasis hn hX * Matrix.diagonal (fun i ↦ (Real.sqrt (covEigenvalues hn hX i))⁻¹) :=
  rfl

/-- Entrywise evaluation of `slowMemoryMatrix`. -/
@[simp, grind =]
lemma slowMemoryMatrix_apply {n k : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : X.rank = k) (i j : Fin k) :
    slowMemoryMatrix hn hX i j =
      covEigenbasis hn hX i j * (Real.sqrt (covEigenvalues hn hX j))⁻¹ := by
  simp [slowMemoryMatrix_def, Matrix.mul_diagonal]

/-- Spectral whitening property: `(slowMemoryMatrix hn hX)ᵀ` satisfies the canonical
`Matrix.IsWhiteningMatrix` condition $\mathbf{L}^{\top}\Sigma\mathbf{L} = \mathbf{I}_k$
for `empiricalCov X`. -/
theorem slowMemory_isWhitening {n k : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : X.rank = k) :
    Matrix.IsWhiteningMatrix (empiricalCov X) (slowMemoryMatrix hn hX)ᵀ := by
  rw [Matrix.isWhiteningMatrix_iff, Matrix.transpose_transpose]
  set V := covEigenbasis hn hX
  set lam := covEigenvalues hn hX
  set dInvSqrt : Fin k → ℝ := fun i ↦ (Real.sqrt (lam i))⁻¹
  rw [empiricalCov_spectral_decomp hn hX]
  calc (slowMemoryMatrix hn hX)ᵀ * (V * Matrix.diagonal lam * Vᵀ) * slowMemoryMatrix hn hX
      = (Matrix.diagonal dInvSqrt)ᵀ * (Vᵀ * V) * Matrix.diagonal lam * (Vᵀ * V) *
          Matrix.diagonal dInvSqrt := by
        simp only [slowMemoryMatrix_def, V, lam, dInvSqrt, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Matrix.diagonal dInvSqrt * Matrix.diagonal lam * Matrix.diagonal dInvSqrt := by
        rw [covEigenbasis_transpose_mul_self hn hX, Matrix.diagonal_transpose, Matrix.mul_one,
          Matrix.mul_one]
    _ = 1 := by
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        have h1 : (fun i ↦ dInvSqrt i * lam i * dInvSqrt i) = (fun _ : Fin k ↦ (1 : ℝ)) := by
          ext i
          have hpos : 0 < lam i := covEigenvalues_pos hn hX i
          have hsq : Real.sqrt (lam i) * Real.sqrt (lam i) = lam i := Real.mul_self_sqrt hpos.le
          have hsqrt_ne : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
          dsimp [dInvSqrt]
          calc (Real.sqrt (lam i))⁻¹ * lam i * (Real.sqrt (lam i))⁻¹
              = (Real.sqrt (lam i))⁻¹ * (Real.sqrt (lam i) * Real.sqrt (lam i)) *
                  (Real.sqrt (lam i))⁻¹ := by rw [hsq]
            _ = ((Real.sqrt (lam i))⁻¹ * Real.sqrt (lam i)) *
                  (Real.sqrt (lam i) * (Real.sqrt (lam i))⁻¹) := by ring
            _ = 1 := by rw [inv_mul_cancel₀ hsqrt_ne, mul_inv_cancel₀ hsqrt_ne, mul_one]
        rw [h1]
        exact Matrix.diagonal_one

/-- Whitening identity $\frac{1}{n}\mathbf{L}^{\top}\mathbf{X}^{\top}\mathbf{X}\mathbf{L} =
\mathbf{I}_k$ derived from `slowMemory_isWhitening`. -/
theorem slowMemory_whitening {n k : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : X.rank = k) :
    ((n : ℝ)⁻¹) • ((slowMemoryMatrix hn hX)ᵀ * Xᵀ * X * slowMemoryMatrix hn hX) = 1 := by
  have hcov_mul :
      ((n : ℝ)⁻¹) • ((slowMemoryMatrix hn hX)ᵀ * Xᵀ * X * slowMemoryMatrix hn hX) =
        (slowMemoryMatrix hn hX)ᵀ * empiricalCov X * slowMemoryMatrix hn hX := by
    rw [empiricalCov_def]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [hcov_mul]
  have hw := slowMemory_isWhitening hn hX
  rw [Matrix.isWhiteningMatrix_iff, Matrix.transpose_transpose] at hw
  exact hw

/-- Inverse covariance factorization $\mathbf{L}\mathbf{L}^{\top} = \Sigma^{-1}$, derived via
the canonical equivalence `Matrix.PosDef.isWhiteningMatrix_iff_transpose_mul_self_eq_inv`. -/
theorem slowMemoryMatrix_mul_transpose {n k : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : X.rank = k) :
    slowMemoryMatrix hn hX * (slowMemoryMatrix hn hX)ᵀ = (empiricalCov X)⁻¹ := by
  have heq :=
    ((empiricalCov_posDef hn hX).isWhiteningMatrix_iff_transpose_mul_self_eq_inv).mp
      (slowMemory_isWhitening hn hX)
  simpa only [Matrix.transpose_transpose] using heq

/-- Inverse Gram matrix factorization
$(\mathbf{X}^{\top}\mathbf{X})^{-1} = \frac{1}{n}\mathbf{L}\mathbf{L}^{\top}$. -/
theorem gram_inv_eq_slowMemory {n k : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : X.rank = k) :
    (Xᵀ * X)⁻¹ = ((n : ℝ)⁻¹) • (slowMemoryMatrix hn hX * (slowMemoryMatrix hn hX)ᵀ) := by
  have hcov : empiricalCov X = ((n : ℝ)⁻¹) • (Xᵀ * X) := empiricalCov_def X
  rw [slowMemoryMatrix_mul_transpose hn hX]
  refine Matrix.inv_eq_right_inv (A := Xᵀ * X) (B := ((n : ℝ)⁻¹) • (empiricalCov X)⁻¹) ?_
  calc (Xᵀ * X) * (((n : ℝ)⁻¹) • (empiricalCov X)⁻¹)
      = (((n : ℝ)⁻¹) • (Xᵀ * X)) * (empiricalCov X)⁻¹ := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = empiricalCov X * (empiricalCov X)⁻¹ := by
        rw [← hcov]
    _ = 1 :=
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (empiricalCov_isUnit hn hX))

/-- Spectral factorization of the OLS prediction:
$\hat{\mathbf{Y}} =
\frac{1}{n}(\mathbf{X}\mathbf{L})(\mathbf{L}^{\top}\mathbf{X}^{\top})\mathbf{Y}$. -/
theorem olsPrediction_eq_slowMemory_factorization {n k : ℕ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : X.rank = k) (Y : Matrix (Fin n) (Fin 1) ℝ) :
    olsPrediction X Y =
      ((n : ℝ)⁻¹) • ((X * slowMemoryMatrix hn hX) * ((slowMemoryMatrix hn hX)ᵀ * Xᵀ) * Y) := by
  rw [olsPrediction_eq, gram_inv_eq_slowMemory hn hX]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- Output head projection vector
$\mathbf{P} = \frac{1}{n}\mathbf{L}^{\top}\mathbf{X}^{\top}\mathbf{Y} \in \mathbb{R}^{k \times 1}$
representing $\hat{\boldsymbol{\beta}}$ in the basis $\mathbf{L}$. -/
noncomputable def fastMemoryHead {n k : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : X.rank = k) (Y : Matrix (Fin n) (Fin 1) ℝ) : Matrix (Fin k) (Fin 1) ℝ :=
  ((n : ℝ)⁻¹) • ((slowMemoryMatrix hn hX)ᵀ * Xᵀ * Y)

/-- Definitional expansion of `fastMemoryHead`. -/
lemma fastMemoryHead_def {n k : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : X.rank = k) (Y : Matrix (Fin n) (Fin 1) ℝ) :
    fastMemoryHead hn hX Y = ((n : ℝ)⁻¹) • ((slowMemoryMatrix hn hX)ᵀ * Xᵀ * Y) :=
  rfl

/-- Entrywise evaluation of `fastMemoryHead`. -/
@[simp, grind =]
lemma fastMemoryHead_apply {n k : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : X.rank = k) (Y : Matrix (Fin n) (Fin 1) ℝ) (j : Fin k) (m : Fin 1) :
    fastMemoryHead hn hX Y j m = (n : ℝ)⁻¹ * (((slowMemoryMatrix hn hX)ᵀ * Xᵀ * Y) j m) :=
  rfl

/-- Decomposition $\hat{\boldsymbol{\beta}} = \mathbf{L}\mathbf{P}$ of the OLS coefficient
vector in the coordinate basis defined by $\mathbf{L}$. -/
theorem olsEstimator_eq_slowMemory_mul_head {n k : ℕ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : X.rank = k) (Y : Matrix (Fin n) (Fin 1) ℝ) :
    olsEstimator X Y = slowMemoryMatrix hn hX * fastMemoryHead hn hX Y := by
  rw [olsEstimator_def, gram_inv_eq_slowMemory hn hX, fastMemoryHead_def]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- Rewriting the OLS prediction as $\hat{\mathbf{Y}} = \mathbf{X}\mathbf{L}\mathbf{P}$. -/
theorem olsPrediction_eq_slowMemory_mul_head {n k : ℕ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : X.rank = k) (Y : Matrix (Fin n) (Fin 1) ℝ) :
    olsPrediction X Y = X * slowMemoryMatrix hn hX * fastMemoryHead hn hX Y := by
  rw [olsPrediction_def, olsEstimator_eq_slowMemory_mul_head hn hX Y, Matrix.mul_assoc]

/-- The OLS-Transformer configuration with $\mathbf{W}_{\mathrm{Q}} = \mathbf{W}_{\mathrm{K}} =
\mathbf{W}_{\mathrm{V}} = \mathbf{L}$, $\mathbf{W}_{\mathrm{FFN}} = \mathbf{I}_k$, and
$\mathbf{W}_{\mathrm{P}} = \mathbf{P}$. -/
noncomputable def olsTransformer {n k : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : X.rank = k) (Y : Matrix (Fin n) (Fin 1) ℝ) : LinearTransformer k where
  wq := slowMemoryMatrix hn hX
  wk := slowMemoryMatrix hn hX
  wv := slowMemoryMatrix hn hX
  wffn := 1
  wp := fastMemoryHead hn hX Y

@[simp, grind =]
lemma olsTransformer_wq {n k : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : X.rank = k) (Y : Matrix (Fin n) (Fin 1) ℝ) :
    (olsTransformer hn hX Y).wq = slowMemoryMatrix hn hX :=
  rfl

@[simp, grind =]
lemma olsTransformer_wk {n k : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : X.rank = k) (Y : Matrix (Fin n) (Fin 1) ℝ) :
    (olsTransformer hn hX Y).wk = slowMemoryMatrix hn hX :=
  rfl

@[simp, grind =]
lemma olsTransformer_wv {n k : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : X.rank = k) (Y : Matrix (Fin n) (Fin 1) ℝ) :
    (olsTransformer hn hX Y).wv = slowMemoryMatrix hn hX :=
  rfl

@[simp, grind =]
lemma olsTransformer_wffn {n k : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : X.rank = k) (Y : Matrix (Fin n) (Fin 1) ℝ) :
    (olsTransformer hn hX Y).wffn = 1 :=
  rfl

@[simp, grind =]
lemma olsTransformer_wp {n k : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : X.rank = k) (Y : Matrix (Fin n) (Fin 1) ℝ) :
    (olsTransformer hn hX Y).wp = fastMemoryHead hn hX Y :=
  rfl

/-- Linear attention identity for the OLS-Transformer configuration:
$\frac{1}{n}(\mathbf{X}\mathbf{L})(\mathbf{L}^{\top}\mathbf{X}^{\top})(\mathbf{X}\mathbf{L}) =
\mathbf{X}\mathbf{L}$. -/
theorem olsTransformer_linearAttention_eq {n k : ℕ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : X.rank = k) (Y : Matrix (Fin n) (Fin 1) ℝ) :
    (olsTransformer hn hX Y).linearAttention X = X * slowMemoryMatrix hn hX := by
  calc (olsTransformer hn hX Y).linearAttention X
      = (X * slowMemoryMatrix hn hX) *
          (((n : ℝ)⁻¹) • ((slowMemoryMatrix hn hX)ᵀ * Xᵀ * X * slowMemoryMatrix hn hX)) := by
        rw [LinearTransformer.linearAttention_def, olsTransformer_wq, olsTransformer_wk,
          olsTransformer_wv, Matrix.transpose_mul]
        simp only [Matrix.mul_smul, Matrix.mul_assoc]
    _ = (X * slowMemoryMatrix hn hX) * (1 : Matrix (Fin k) (Fin k) ℝ) := by
        rw [slowMemory_whitening hn hX]
    _ = X * slowMemoryMatrix hn hX := Matrix.mul_one _

/-- Constructive OLS-Transformer isomorphism: the single-layer forward pass of
`olsTransformer hn hX Y` on `X` equals `olsPrediction X Y`. -/
theorem olsTransformer_forward_eq_olsPrediction {n k : ℕ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : X.rank = k) (Y : Matrix (Fin n) (Fin 1) ℝ) :
    (olsTransformer hn hX Y).forward X = olsPrediction X Y := by
  calc (olsTransformer hn hX Y).forward X
      = (olsTransformer hn hX Y).linearAttention X * (olsTransformer hn hX Y).wffn *
          (olsTransformer hn hX Y).wp :=
        LinearTransformer.forward_eq_mul (olsTransformer hn hX Y) X
    _ = (X * slowMemoryMatrix hn hX) * (1 : Matrix (Fin k) (Fin k) ℝ) *
          fastMemoryHead hn hX Y := by
        rw [olsTransformer_linearAttention_eq hn hX Y, olsTransformer_wffn, olsTransformer_wp]
    _ = X * slowMemoryMatrix hn hX * fastMemoryHead hn hX Y := by
        rw [Matrix.mul_one]
    _ = olsPrediction X Y := (olsPrediction_eq_slowMemory_mul_head hn hX Y).symm

/-- Main Theorem: for any design matrix $\mathbf{X} \in \mathbb{R}^{n \times k}$ of full column
rank with $0 < n$ and any response vector $\mathbf{Y} \in \mathbb{R}^{n \times 1}$, there exists
a single-layer Linear Transformer parameter configuration whose forward pass reproduces the OLS
projection $\hat{\mathbf{Y}} =
\mathbf{X}(\mathbf{X}^{\top}\mathbf{X})^{-1}\mathbf{X}^{\top}\mathbf{Y}$. -/
theorem exists_linearTransformer_eq_olsPrediction {n k : ℕ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : X.rank = k) (Y : Matrix (Fin n) (Fin 1) ℝ) :
    ∃ T : LinearTransformer k, T.forward X = olsPrediction X Y :=
  ⟨olsTransformer hn hX Y, olsTransformer_forward_eq_olsPrediction hn hX Y⟩

end Papers.arxiv_2604_13656
