module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoki Koike, Benjamin Peherstorfer,
   Elizabeth Qian, "Greedy Orthogonal Polynomial Manifolds with Lipschitz Control for
   Dimensionality Reduction and Reduced Modeling", arXiv:2610.33784 (v1),
   https://arxiv.org/abs/2610.33784. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import Papers.arxiv_2610_33784.GroupSoftThreshold
public import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Truncated-SVD Candidate Scoring, Perturbation Bounds, and Non-Vacuity Witness

Formalizes the rank-`s` truncated singular value decomposition implementation of Greedy-OPM:
candidate reduced coordinates, truncated residual Frobenius norm squared, candidate-independent
truncation shift, SVD-only feature-importance formula, the `σ_{s+1}^2 / 2` feature-importance
perturbation bound directly from `Matrix.CompactSVD.IsOrderedThinSVD`, and a concrete
non-degenerate intended-domain witness (`arXiv:2610.33784v1`).

## Main declarations

- **Truncated-SVD candidate representation**:
  `Papers.«arxiv-2610.33784».truncatedSVDMatrix`,
  `Papers.«arxiv-2610.33784».fullDataFromTruncated`,
  `Papers.«arxiv-2610.33784».truncateCompactSVD`,
  `Papers.«arxiv-2610.33784».tailSVDResidual`,
  `Papers.«arxiv-2610.33784».candidateEncoderBasis`,
  `Papers.«arxiv-2610.33784».candidateEncoderBasis_isOrthonormalCols`,
  `Papers.«arxiv-2610.33784».candidateReducedCoords_eq_svd`,
  `Papers.«arxiv-2610.33784».truncatedResidual_frobeniusNormSq_eq_sum`,
  `Papers.«arxiv-2610.33784».fullResidual_frobeniusNormSq_eq_add_perp`,
  `Papers.«arxiv-2610.33784».orderedThinSVD_fullResidual_frobeniusNormSq_eq_add_tail`.
- **SVD-only feature importance & perturbation bound**:
  `Papers.«arxiv-2610.33784».svd_featureImportance_eq`,
  `Papers.«arxiv-2610.33784».featureImportance_sub_truncated_nonneg`,
  `Papers.«arxiv-2610.33784».featureImportance_sub_truncated_le`,
  `Papers.«arxiv-2610.33784».tailSVDResidual_l2_opNorm_le`,
  `Papers.«arxiv-2610.33784».orderedThinSVD_featureImportance_sub_truncated_le`,
  `Papers.«arxiv-2610.33784».dualRootFn_eq_of_featureImportance`,
  `Papers.«arxiv-2610.33784».constrained_obj_eq_sub_sum_featureImportance`.
- **Intended-domain non-vacuity witness**:
  `Papers.«arxiv-2610.33784».exists_greedyOPM_nontrivial_witness`.

## Source correspondence

- `sections/method.tex` (`\label{sec:lipschitz:algorithm}`):
  - Candidate reduced coordinates & residual norm: `candidateEncoderBasis`,
    `candidateReducedCoords_eq_svd`, `truncatedResidual_frobeniusNormSq_eq_sum`,
    `fullResidual_frobeniusNormSq_eq_add_perp`,
    `orderedThinSVD_fullResidual_frobeniusNormSq_eq_add_tail`
  - `\label{eq:svd_feature_importance}`: `svd_featureImportance_eq`,
    `dualRootFn_eq_of_featureImportance`, `constrained_obj_eq_sub_sum_featureImportance`
  - Truncation perturbation bound `≤ σ_{s+1}^2 / 2`: `featureImportance_sub_truncated_nonneg`,
    `featureImportance_sub_truncated_le`, `tailSVDResidual_l2_opNorm_le`,
    `orderedThinSVD_featureImportance_sub_truncated_le`

## Formalization notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal

namespace Papers.arxiv_2610_33784

/-! ### 1. Truncated-SVD candidate evaluation and exact residual shift -/

section TruncatedSVD

variable {N M r s i m : ℕ}

/-- The rank-`s` truncated SVD approximation `S_s = U Σ Wᵀ` evaluated via `Matrix.CompactSVD`. -/
def truncatedSVDMatrix (U : Matrix (Fin N) (Fin s) ℝ) (σ : Fin s → ℝ)
    (W : Matrix (Fin M) (Fin s) ℝ) : Matrix (Fin N) (Fin M) ℝ :=
  ({ U := U, s := σ, V := W : Matrix.CompactSVD N M s }).eval

theorem truncatedSVDMatrix_def (U : Matrix (Fin N) (Fin s) ℝ) (σ : Fin s → ℝ)
    (W : Matrix (Fin M) (Fin s) ℝ) :
    truncatedSVDMatrix U σ W = U * Matrix.diagonal σ * Wᵀ :=
  Matrix.CompactSVD.eval_def _

/-- Full shifted data matrix decomposed as `S = U Σ Wᵀ + S_⊥`. -/
def fullDataFromTruncated (U : Matrix (Fin N) (Fin s) ℝ) (σ : Fin s → ℝ)
    (W : Matrix (Fin M) (Fin s) ℝ) (Sperp : Matrix (Fin N) (Fin M) ℝ) :
    Matrix (Fin N) (Fin M) ℝ :=
  truncatedSVDMatrix U σ W + Sperp

theorem fullDataFromTruncated_def (U : Matrix (Fin N) (Fin s) ℝ) (σ : Fin s → ℝ)
    (W : Matrix (Fin M) (Fin s) ℝ) (Sperp : Matrix (Fin N) (Fin M) ℝ) :
    fullDataFromTruncated U σ W Sperp = truncatedSVDMatrix U σ W + Sperp := by
  rfl

/-- Truncate a `Matrix.CompactSVD N M r` to its leading `s ≤ r` singular triples. -/
def truncateCompactSVD (F : Matrix.CompactSVD N M r) {s : ℕ} (hs : s ≤ r) :
    Matrix.CompactSVD N M s where
  U := F.U.submatrix id (Fin.castLE hs)
  s := F.s ∘ Fin.castLE hs
  V := F.V.submatrix id (Fin.castLE hs)

theorem truncateCompactSVD_U (F : Matrix.CompactSVD N M r) {s : ℕ} (hs : s ≤ r) :
    (truncateCompactSVD F hs).U = F.U.submatrix id (Fin.castLE hs) := by
  rfl

theorem truncateCompactSVD_s (F : Matrix.CompactSVD N M r) {s : ℕ} (hs : s ≤ r) :
    (truncateCompactSVD F hs).s = F.s ∘ Fin.castLE hs := by
  rfl

theorem truncateCompactSVD_V (F : Matrix.CompactSVD N M r) {s : ℕ} (hs : s ≤ r) :
    (truncateCompactSVD F hs).V = F.V.submatrix id (Fin.castLE hs) := by
  rfl

/-- The discarded singular tail `S_⊥ = S - S_s` of a rank-`s` SVD truncation. -/
def tailSVDResidual (F : Matrix.CompactSVD N M r) {s : ℕ} (hs : s ≤ r) :
    Matrix (Fin N) (Fin M) ℝ :=
  F.eval - (truncateCompactSVD F hs).eval

theorem tailSVDResidual_def (F : Matrix.CompactSVD N M r) {s : ℕ} (hs : s ≤ r) :
    tailSVDResidual F hs = F.eval - (truncateCompactSVD F hs).eval := by
  rfl

/-- Candidate encoder basis `V_ι ∈ ℝ^{N × i}` selecting columns `ι : Fin i ↪ Fin s` of `U`. -/
def candidateEncoderBasis (U : Matrix (Fin N) (Fin s) ℝ) (ι : Fin i ↪ Fin s) :
    Matrix (Fin N) (Fin i) ℝ :=
  U.submatrix id ι

theorem candidateEncoderBasis_def (U : Matrix (Fin N) (Fin s) ℝ) (ι : Fin i ↪ Fin s) :
    candidateEncoderBasis U ι = U.submatrix id ι := by
  rfl

/-- Any subset of columns of `U` inherits column orthonormality when `U.IsOrthonormalCols`. -/
theorem candidateEncoderBasis_isOrthonormalCols {U : Matrix (Fin N) (Fin s) ℝ}
    (hU : U.IsOrthonormalCols) (ι : Fin i ↪ Fin s) :
    (candidateEncoderBasis U ι).IsOrthonormalCols := by
  have hUtU : Uᵀ * U = 1 := Matrix.isOrthonormalCols_iff.mp hU
  rw [Matrix.isOrthonormalCols_iff]
  ext a b
  have hab := congr_fun (congr_fun hUtU (ι a)) (ι b)
  simpa [candidateEncoderBasis_def, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply, Matrix.one_apply, ι.injective.eq_iff] using hab

/-- Truncating a compact SVD to `s ≤ r` preserves column orthonormality and nonnegativity of
singular values, giving a compact SVD of `(truncateCompactSVD F hs).eval`. -/
theorem truncateCompactSVD_isCompactSVD {F : Matrix.CompactSVD N M r} {S : Matrix (Fin N) (Fin M) ℝ}
    (hF : F.IsCompactSVD S) {s : ℕ} (hs : s ≤ r) :
    (truncateCompactSVD F hs).IsCompactSVD (truncateCompactSVD F hs).eval := by
  rw [Matrix.CompactSVD.isCompactSVD_def] at hF ⊢
  refine ⟨?_, ?_, fun k ↦ hF.2.2.1 (Fin.castLE hs k), rfl⟩
  · simpa [truncateCompactSVD_U, candidateEncoderBasis_def] using
      candidateEncoderBasis_isOrthonormalCols hF.1 (Fin.castLEEmb hs)
  · simpa [truncateCompactSVD_V, candidateEncoderBasis_def] using
      candidateEncoderBasis_isOrthonormalCols hF.2.1 (Fin.castLEEmb hs)

/-- When `Uᵀ * S_⊥ = 0` and `U.IsOrthonormalCols`, the candidate reduced coordinates
`V_ιᵀ * S` equal `(Σ Wᵀ)_ι` and are independent of the discarded tail `S_⊥`. -/
theorem candidateReducedCoords_eq_svd {U : Matrix (Fin N) (Fin s) ℝ}
    (hU : U.IsOrthonormalCols) (σ : Fin s → ℝ) (W : Matrix (Fin M) (Fin s) ℝ)
    {Sperp : Matrix (Fin N) (Fin M) ℝ} (hUperp : Uᵀ * Sperp = 0)
    (ι : Fin i ↪ Fin s) :
    (candidateEncoderBasis U ι)ᵀ * fullDataFromTruncated U σ W Sperp =
      (Matrix.diagonal σ * Wᵀ).submatrix ι id := by
  have hUtU : Uᵀ * U = 1 := Matrix.isOrthonormalCols_iff.mp hU
  ext a j
  have hperp_row : ∑ r : Fin N, U r (ι a) * Sperp r j = 0 := by
    have := congr_fun (congr_fun hUperp (ι a)) j
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
  have horth_col : ∀ ℓ : Fin s, ∑ r : Fin N, U r (ι a) * U r ℓ = if ι a = ℓ then 1 else 0 := by
    intro ℓ
    have := congr_fun (congr_fun hUtU (ι a)) ℓ
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this
  calc ((candidateEncoderBasis U ι)ᵀ * fullDataFromTruncated U σ W Sperp) a j
      = ∑ r : Fin N, U r (ι a) *
          (∑ ℓ : Fin s, U r ℓ * (σ ℓ * W j ℓ) + Sperp r j) := by
        simp only [fullDataFromTruncated_def, truncatedSVDMatrix_def, candidateEncoderBasis_def,
          Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.submatrix_apply, id_eq, Matrix.diagonal_apply]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        congr 1
        simp [mul_assoc]
    _ = (∑ r : Fin N, U r (ι a) * ∑ ℓ : Fin s, U r ℓ * (σ ℓ * W j ℓ)) +
          ∑ r : Fin N, U r (ι a) * Sperp r j := by
        simp_rw [mul_add, Finset.sum_add_distrib]
    _ = ∑ ℓ : Fin s, (∑ r : Fin N, U r (ι a) * U r ℓ) * (σ ℓ * W j ℓ) := by
        rw [hperp_row, add_zero]
        have h1 :
            ∑ r : Fin N, U r (ι a) * ∑ ℓ : Fin s, U r ℓ * (σ ℓ * W j ℓ) =
              ∑ r : Fin N, ∑ ℓ : Fin s, U r (ι a) * (U r ℓ * (σ ℓ * W j ℓ)) :=
          Finset.sum_congr rfl fun r _ ↦ Finset.mul_sum _ _ _
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
    _ = ∑ ℓ : Fin s, (if ι a = ℓ then 1 else 0) * (σ ℓ * W j ℓ) := by
        refine Finset.sum_congr rfl fun ℓ _ ↦ by rw [horth_col ℓ]
    _ = (Matrix.diagonal σ * Wᵀ).submatrix ι id a j := by
        simp [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.diagonal_apply,
          Matrix.transpose_apply]

/-- Entrywise expansion of the truncated projection residual `E_s = S_s - V_ι (V_ιᵀ S_s)`:
only unselected singular modes `ℓ ∉ range ι` survive. -/
theorem truncatedResidual_apply {U : Matrix (Fin N) (Fin s) ℝ}
    (hU : U.IsOrthonormalCols) (σ : Fin s → ℝ) (W : Matrix (Fin M) (Fin s) ℝ)
    (ι : Fin i ↪ Fin s) (r : Fin N) (j : Fin M) :
    projectionResidual (candidateEncoderBasis U ι) (truncatedSVDMatrix U σ W) r j =
      ∑ ℓ ∈ Finset.univ \ Finset.univ.image ι, U r ℓ * σ ℓ * W j ℓ := by
  have hred := candidateReducedCoords_eq_svd hU σ W (Sperp := 0) (by simp) ι
  simp only [fullDataFromTruncated_def, add_zero] at hred
  rw [projectionResidual_def, Matrix.sub_apply, hred]
  have htrunc : truncatedSVDMatrix U σ W r j = ∑ ℓ : Fin s, U r ℓ * σ ℓ * W j ℓ := by
    simp [truncatedSVDMatrix_def, Matrix.mul_apply, Matrix.diagonal_apply]
  have hproj : (candidateEncoderBasis U ι * (Matrix.diagonal σ * Wᵀ).submatrix ι id) r j =
      ∑ ℓ ∈ Finset.univ.image ι, U r ℓ * σ ℓ * W j ℓ := by
    simp only [Matrix.mul_apply, candidateEncoderBasis_def, Matrix.submatrix_apply, id_eq,
      Matrix.diagonal_apply, Matrix.transpose_apply]
    rw [Finset.sum_image (fun a _ b _ h ↦ ι.injective h)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [mul_assoc]
  rw [htrunc, hproj, ← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image ι))]
  ring

/-- The squared Frobenius norm of the truncated candidate residual equals
`∑_{ℓ ∉ range ι} σ_ℓ^2`. -/
theorem truncatedResidual_frobeniusNormSq_eq_sum {U : Matrix (Fin N) (Fin s) ℝ}
    (hU : U.IsOrthonormalCols) (σ : Fin s → ℝ) {W : Matrix (Fin M) (Fin s) ℝ}
    (hW : W.IsOrthonormalCols) (ι : Fin i ↪ Fin s) :
    ‖projectionResidual (candidateEncoderBasis U ι) (truncatedSVDMatrix U σ W)‖ ^ 2 =
      ∑ ℓ ∈ Finset.univ \ Finset.univ.image ι, (σ ℓ) ^ 2 := by
  have hUtU : Uᵀ * U = 1 := Matrix.isOrthonormalCols_iff.mp hU
  have hWtW : Wᵀ * W = 1 := Matrix.isOrthonormalCols_iff.mp hW
  rw [frobenius_norm_sq_eq_sum]
  simp_rw [truncatedResidual_apply hU σ W ι]
  let Jcomp := Finset.univ \ Finset.univ.image ι
  have horthU : ∀ ℓ₁ ℓ₂ : Fin s, ∑ r : Fin N, U r ℓ₁ * U r ℓ₂ = if ℓ₁ = ℓ₂ then 1 else 0 := by
    intro ℓ₁ ℓ₂
    have := congr_fun (congr_fun hUtU ℓ₁) ℓ₂
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this
  have horthW : ∀ ℓ₁ ℓ₂ : Fin s, ∑ j : Fin M, W j ℓ₁ * W j ℓ₂ = if ℓ₁ = ℓ₂ then 1 else 0 := by
    intro ℓ₁ ℓ₂
    have := congr_fun (congr_fun hWtW ℓ₁) ℓ₂
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this
  have hswap : ∀ r : Fin N,
      ∑ j : Fin M, ∑ ℓ₁ ∈ Jcomp, ∑ ℓ₂ ∈ Jcomp,
        (U r ℓ₁ * U r ℓ₂) * (σ ℓ₁ * σ ℓ₂) * (W j ℓ₁ * W j ℓ₂) =
      ∑ ℓ₁ ∈ Jcomp, ∑ ℓ₂ ∈ Jcomp, ∑ j : Fin M,
        (U r ℓ₁ * U r ℓ₂) * (σ ℓ₁ * σ ℓ₂) * (W j ℓ₁ * W j ℓ₂) := by
    intro r
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ₁ _ ↦ Finset.sum_comm
  calc ∑ r : Fin N, ∑ j : Fin M, (∑ ℓ ∈ Jcomp, U r ℓ * σ ℓ * W j ℓ) ^ 2
      = ∑ r : Fin N, ∑ j : Fin M, ∑ ℓ₁ ∈ Jcomp, ∑ ℓ₂ ∈ Jcomp,
          (U r ℓ₁ * U r ℓ₂) * (σ ℓ₁ * σ ℓ₂) * (W j ℓ₁ * W j ℓ₂) := by
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ℓ₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ₂ _ ↦ by ring
    _ = ∑ ℓ₁ ∈ Jcomp, ∑ ℓ₂ ∈ Jcomp,
          (∑ r : Fin N, U r ℓ₁ * U r ℓ₂) * (σ ℓ₁ * σ ℓ₂) * (∑ j : Fin M, W j ℓ₁ * W j ℓ₂) := by
        simp_rw [hswap]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ₂ _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]
    _ = ∑ ℓ₁ ∈ Jcomp, ∑ ℓ₂ ∈ Jcomp,
          (if ℓ₁ = ℓ₂ then 1 else 0) * (σ ℓ₁ * σ ℓ₂) * (if ℓ₁ = ℓ₂ then 1 else 0) := by
        refine Finset.sum_congr rfl fun ℓ₁ _ ↦ Finset.sum_congr rfl fun ℓ₂ _ ↦ ?_
        rw [horthU ℓ₁ ℓ₂, horthW ℓ₁ ℓ₂]
    _ = ∑ ℓ ∈ Jcomp, (σ ℓ) ^ 2 := by
        refine Finset.sum_congr rfl fun ℓ₁ hℓ₁ ↦ ?_
        rw [Finset.sum_eq_single ℓ₁]
        · simp [sq]
        · intro ℓ₂ _ hne
          rw [ite_eq_right (Ne.symm hne)]
          simp
        · intro hnot
          exact False.elim (hnot hℓ₁)

/-- The full candidate residual equals `E_trunc + S_⊥`. -/
theorem fullResidual_eq_truncatedResidual_add_perp {U : Matrix (Fin N) (Fin s) ℝ}
    (hU : U.IsOrthonormalCols) (σ : Fin s → ℝ) (W : Matrix (Fin M) (Fin s) ℝ)
    {Sperp : Matrix (Fin N) (Fin M) ℝ} (hUperp : Uᵀ * Sperp = 0)
    (ι : Fin i ↪ Fin s) :
    projectionResidual (candidateEncoderBasis U ι) (fullDataFromTruncated U σ W Sperp) =
      projectionResidual (candidateEncoderBasis U ι) (truncatedSVDMatrix U σ W) + Sperp := by
  have hred := candidateReducedCoords_eq_svd hU σ W hUperp ι
  have hred0 := candidateReducedCoords_eq_svd hU σ W (Sperp := 0) (by simp) ι
  simp only [fullDataFromTruncated_def, add_zero] at hred0
  rw [projectionResidual_def, projectionResidual_def, hred, hred0, fullDataFromTruncated_def]
  abel

/-- Truncating to rank `s` shifts every candidate's residual squared norm by the exact same
candidate-independent constant `‖S_⊥‖_F^2`: `‖E_full‖_F^2 = ‖E_trunc‖_F^2 + ‖S_⊥‖_F^2`. -/
theorem fullResidual_frobeniusNormSq_eq_add_perp {U : Matrix (Fin N) (Fin s) ℝ}
    (hU : U.IsOrthonormalCols) (σ : Fin s → ℝ) (W : Matrix (Fin M) (Fin s) ℝ)
    {Sperp : Matrix (Fin N) (Fin M) ℝ} (hUperp : Uᵀ * Sperp = 0)
    (ι : Fin i ↪ Fin s) :
    ‖projectionResidual (candidateEncoderBasis U ι) (fullDataFromTruncated U σ W Sperp)‖ ^ 2 =
      ‖projectionResidual (candidateEncoderBasis U ι) (truncatedSVDMatrix U σ W)‖ ^ 2 +
        ‖Sperp‖ ^ 2 := by
  rw [fullResidual_eq_truncatedResidual_add_perp hU σ W hUperp ι,
    ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have horth :
      ⟪projectionResidual (candidateEncoderBasis U ι) (truncatedSVDMatrix U σ W), Sperp⟫_ℝ = 0 := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    simp_rw [truncatedResidual_apply hU σ W ι]
    have hperp_col : ∀ ℓ : Fin s, ∀ j : Fin M, ∑ r : Fin N, U r ℓ * Sperp r j = 0 := by
      intro ℓ j
      have := congr_fun (congr_fun hUperp ℓ) j
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
    calc ∑ r : Fin N, ∑ j : Fin M,
          (∑ ℓ ∈ Finset.univ \ Finset.univ.image ι, U r ℓ * σ ℓ * W j ℓ) * Sperp r j
        = ∑ j : Fin M, ∑ ℓ ∈ Finset.univ \ Finset.univ.image ι,
            (σ ℓ * W j ℓ) * ∑ r : Fin N, U r ℓ * Sperp r j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
      _ = 0 := by simp [hperp_col]
  have horth' :
      ⟪Sperp, projectionResidual (candidateEncoderBasis U ι) (truncatedSVDMatrix U σ W)⟫_ℝ = 0 := by
    rw [real_inner_comm, horth]
  rw [horth, horth']
  ring

private lemma tailSVDResidual_apply (F : Matrix.CompactSVD N M r) {s : ℕ} (hs : s ≤ r)
    (a : Fin N) (b : Fin M) :
    tailSVDResidual F hs a b =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin r ↦ s ≤ ℓ.1), F.U a ℓ * F.s ℓ * F.V b ℓ := by
  rw [tailSVDResidual_def, Matrix.sub_apply, F.eval_apply,
    (truncateCompactSVD F hs).eval_apply]
  have hsub :
      ∑ k : Fin s, (truncateCompactSVD F hs).U a k * (truncateCompactSVD F hs).s k *
        (truncateCompactSVD F hs).V b k =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin r ↦ ¬s ≤ ℓ.1), F.U a ℓ * F.s ℓ * F.V b ℓ := by
    have himg :
        Finset.univ.filter (fun ℓ : Fin r ↦ ¬s ≤ ℓ.1) =
          Finset.univ.image (Fin.castLEEmb hs) := by
      ext ℓ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, Finset.mem_image,
        Fin.castLEEmb_apply, Fin.ext_iff]
      constructor
      · intro hlt
        exact ⟨⟨ℓ.1, hlt⟩, rfl⟩
      · rintro ⟨k, h⟩
        exact h ▸ k.2
    rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ (Fin.castLEEmb hs).injective h)]
    rfl
  rw [hsub, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ℓ : Fin r ↦ s ≤ ℓ.1)]
  ring

/-- The discarded singular tail `S_⊥` of a rank-`s` SVD truncation is orthogonal to all retained
left singular vectors: `U_sᵀ * S_⊥ = 0`. -/
theorem transpose_mul_tailSVDResidual_eq_zero {F : Matrix.CompactSVD N M r}
    {S : Matrix (Fin N) (Fin M) ℝ} (hF : F.IsCompactSVD S) {s : ℕ} (hs : s ≤ r) :
    (truncateCompactSVD F hs).Uᵀ * tailSVDResidual F hs = 0 := by
  have hUtU : F.Uᵀ * F.U = 1 := Matrix.isOrthonormalCols_iff.mp hF.1
  have horthU : ∀ ℓ₁ ℓ₂ : Fin r, ∑ a : Fin N, F.U a ℓ₁ * F.U a ℓ₂ = if ℓ₁ = ℓ₂ then 1 else 0 := by
    intro ℓ₁ ℓ₂
    have := congr_fun (congr_fun hUtU ℓ₁) ℓ₂
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this
  ext k b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, truncateCompactSVD_U,
    Matrix.submatrix_apply, id_eq, Matrix.zero_apply]
  simp_rw [tailSVDResidual_apply F hs]
  calc ∑ a : Fin N, F.U a (Fin.castLE hs k) *
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin r ↦ s ≤ ℓ.1), F.U a ℓ * F.s ℓ * F.V b ℓ
      = ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin r ↦ s ≤ ℓ.1),
          (∑ a : Fin N, F.U a (Fin.castLE hs k) * F.U a ℓ) * (F.s ℓ * F.V b ℓ) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ by ring
    _ = 0 := by
        refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
        have hge : s ≤ ℓ.1 := (Finset.mem_filter.mp hℓ).2
        have hne : Fin.castLE hs k ≠ ℓ := by
          intro heq
          have hk := k.2
          have : (Fin.castLE hs k).1 = ℓ.1 := congr_arg Fin.val heq
          simp only [Fin.val_castLE] at this
          omega
        rw [horthU, ite_eq_right hne, zero_mul]

/-- The squared Frobenius norm of the discarded singular tail `S_⊥` equals `∑_{ℓ ≥ s} σ_ℓ^2`. -/
theorem tailSVDResidual_frobeniusNormSq_eq_sum {F : Matrix.CompactSVD N M r}
    {S : Matrix (Fin N) (Fin M) ℝ} (hF : F.IsCompactSVD S) {s : ℕ} (hs : s ≤ r) :
    ‖tailSVDResidual F hs‖ ^ 2 =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin r ↦ s ≤ ℓ.1), F.s ℓ ^ 2 := by
  have hUtU : F.Uᵀ * F.U = 1 := Matrix.isOrthonormalCols_iff.mp hF.1
  have hVtV : F.Vᵀ * F.V = 1 := Matrix.isOrthonormalCols_iff.mp hF.2.1
  have horthU : ∀ ℓ₁ ℓ₂ : Fin r, ∑ a : Fin N, F.U a ℓ₁ * F.U a ℓ₂ = if ℓ₁ = ℓ₂ then 1 else 0 := by
    intro ℓ₁ ℓ₂
    have := congr_fun (congr_fun hUtU ℓ₁) ℓ₂
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this
  have horthV : ∀ ℓ₁ ℓ₂ : Fin r, ∑ b : Fin M, F.V b ℓ₁ * F.V b ℓ₂ = if ℓ₁ = ℓ₂ then 1 else 0 := by
    intro ℓ₁ ℓ₂
    have := congr_fun (congr_fun hVtV ℓ₁) ℓ₂
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this
  let Jtail := Finset.univ.filter (fun ℓ : Fin r ↦ s ≤ ℓ.1)
  have hswap : ∀ a : Fin N,
      ∑ b : Fin M, ∑ ℓ₁ ∈ Jtail, ∑ ℓ₂ ∈ Jtail,
        (F.U a ℓ₁ * F.U a ℓ₂) * (F.s ℓ₁ * F.s ℓ₂) * (F.V b ℓ₁ * F.V b ℓ₂) =
      ∑ ℓ₁ ∈ Jtail, ∑ ℓ₂ ∈ Jtail, ∑ b : Fin M,
        (F.U a ℓ₁ * F.U a ℓ₂) * (F.s ℓ₁ * F.s ℓ₂) * (F.V b ℓ₁ * F.V b ℓ₂) := by
    intro a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ₁ _ ↦ Finset.sum_comm
  rw [frobenius_norm_sq_eq_sum]
  simp_rw [tailSVDResidual_apply F hs]
  calc ∑ a : Fin N, ∑ b : Fin M, (∑ ℓ ∈ Jtail, F.U a ℓ * F.s ℓ * F.V b ℓ) ^ 2
      = ∑ a : Fin N, ∑ b : Fin M, ∑ ℓ₁ ∈ Jtail, ∑ ℓ₂ ∈ Jtail,
          (F.U a ℓ₁ * F.U a ℓ₂) * (F.s ℓ₁ * F.s ℓ₂) * (F.V b ℓ₁ * F.V b ℓ₂) := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ℓ₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ₂ _ ↦ by ring
    _ = ∑ ℓ₁ ∈ Jtail, ∑ ℓ₂ ∈ Jtail,
          (∑ a : Fin N, F.U a ℓ₁ * F.U a ℓ₂) * (F.s ℓ₁ * F.s ℓ₂) *
            (∑ b : Fin M, F.V b ℓ₁ * F.V b ℓ₂) := by
        simp_rw [hswap]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ₂ _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
    _ = ∑ ℓ₁ ∈ Jtail, ∑ ℓ₂ ∈ Jtail,
          (if ℓ₁ = ℓ₂ then 1 else 0) * (F.s ℓ₁ * F.s ℓ₂) * (if ℓ₁ = ℓ₂ then 1 else 0) := by
        refine Finset.sum_congr rfl fun ℓ₁ _ ↦ Finset.sum_congr rfl fun ℓ₂ _ ↦ ?_
        rw [horthU ℓ₁ ℓ₂, horthV ℓ₁ ℓ₂]
    _ = ∑ ℓ ∈ Jtail, F.s ℓ ^ 2 := by
        refine Finset.sum_congr rfl fun ℓ₁ hℓ₁ ↦ ?_
        rw [Finset.sum_eq_single ℓ₁]
        · simp [sq]
        · intro ℓ₂ _ hne
          rw [ite_eq_right (Ne.symm hne)]
          simp
        · intro hnot
          exact False.elim (hnot hℓ₁)

/-- End-to-end candidate residual shift directly from a compact SVD `F` of `S`:
`‖E_full‖_F^2 = ‖E_trunc‖_F^2 + ∑_{ℓ ≥ s} σ_ℓ^2`. -/
theorem orderedThinSVD_fullResidual_frobeniusNormSq_eq_add_tail
    {F : Matrix.CompactSVD N M r} {S : Matrix (Fin N) (Fin M) ℝ}
    (hF : F.IsCompactSVD S) {s : ℕ} (hs : s ≤ r) (ι : Fin i ↪ Fin s) :
    ‖projectionResidual (candidateEncoderBasis (truncateCompactSVD F hs).U ι) S‖ ^ 2 =
      ‖projectionResidual (candidateEncoderBasis (truncateCompactSVD F hs).U ι)
        (truncatedSVDMatrix (truncateCompactSVD F hs).U (truncateCompactSVD F hs).s
          (truncateCompactSVD F hs).V)‖ ^ 2 +
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin r ↦ s ≤ ℓ.1), F.s ℓ ^ 2 := by
  have hS :
      S = fullDataFromTruncated (truncateCompactSVD F hs).U (truncateCompactSVD F hs).s
        (truncateCompactSVD F hs).V (tailSVDResidual F hs) := by
    rw [fullDataFromTruncated_def, truncatedSVDMatrix, tailSVDResidual_def,
      add_sub_cancel, hF.2.2.2]
  have hU := (truncateCompactSVD_isCompactSVD hF hs).1
  have hperp := transpose_mul_tailSVDResidual_eq_zero hF hs
  conv_lhs => rw [hS]
  rw [fullResidual_frobeniusNormSq_eq_add_perp hU _ _ hperp ι,
    tailSVDResidual_frobeniusNormSq_eq_sum hF hs]

end TruncatedSVD

/-! ### 2. SVD-only feature importance and truncation perturbation bound -/

section SVDPerturbation

variable {N M s i m : ℕ}

/-- SVD-only evaluation of candidate feature importance without forming any `N × M` matrix:
`a_k(B̄_s^{+j}) = (1 / (2M)) ∑_{ℓ ∉ range ι} (σ_ℓ (W_{:,ℓ})ᵀ q_k)^2`. -/
theorem svd_featureImportance_eq (hM : 0 < M) {U : Matrix (Fin N) (Fin s) ℝ}
    (hU : U.IsOrthonormalCols) (σ : Fin s → ℝ) (W : Matrix (Fin M) (Fin s) ℝ)
    (ι : Fin i ↪ Fin s) (Q : Matrix (Fin m) (Fin M) ℝ) (k : Fin m) :
    featureImportance M
      (optimalCoeffs M
        (projectionResidual (candidateEncoderBasis U ι) (truncatedSVDMatrix U σ W)) Q)
      k =
      (1 / (2 * (M : ℝ))) *
        ∑ ℓ ∈ Finset.univ \ Finset.univ.image ι,
          (σ ℓ * ∑ j : Fin M, W j ℓ * Q k j) ^ 2 := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hUtU : Uᵀ * U = 1 := Matrix.isOrthonormalCols_iff.mp hU
  let Jcomp := Finset.univ \ Finset.univ.image ι
  have horthU : ∀ ℓ₁ ℓ₂ : Fin s, ∑ r : Fin N, U r ℓ₁ * U r ℓ₂ = if ℓ₁ = ℓ₂ then 1 else 0 := by
    intro ℓ₁ ℓ₂
    have := congr_fun (congr_fun hUtU ℓ₁) ℓ₂
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this
  rw [featureImportance_def, optimalCoeffs_def, colVec_smul, norm_smul, Real.norm_eq_abs, abs_div,
    abs_one, Nat.abs_cast, mul_pow, ← inner_self_eq_norm_sq (𝕜 := ℝ), PiLp.inner_apply]
  simp only [colVec_ofLp, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, Matrix.mul_apply,
    Matrix.transpose_apply]
  simp_rw [truncatedResidual_apply hU σ W ι]
  have hsum_r :
      ∑ r : Fin N,
        (∑ j : Fin M, (∑ ℓ ∈ Jcomp, U r ℓ * σ ℓ * W j ℓ) * Q k j) *
          (∑ j : Fin M, (∑ ℓ ∈ Jcomp, U r ℓ * σ ℓ * W j ℓ) * Q k j) =
        ∑ ℓ ∈ Jcomp, (σ ℓ * ∑ j : Fin M, W j ℓ * Q k j) ^ 2 := by
    calc ∑ r : Fin N,
          (∑ j : Fin M, (∑ ℓ ∈ Jcomp, U r ℓ * σ ℓ * W j ℓ) * Q k j) *
            (∑ j : Fin M, (∑ ℓ ∈ Jcomp, U r ℓ * σ ℓ * W j ℓ) * Q k j)
        = ∑ ℓ₁ ∈ Jcomp, ∑ ℓ₂ ∈ Jcomp,
            (∑ r : Fin N, U r ℓ₁ * U r ℓ₂) *
              (σ ℓ₁ * ∑ j : Fin M, W j ℓ₁ * Q k j) *
              (σ ℓ₂ * ∑ j : Fin M, W j ℓ₂ * Q k j) := by
          have hexp : ∀ r : Fin N,
              (∑ j : Fin M, (∑ ℓ ∈ Jcomp, U r ℓ * σ ℓ * W j ℓ) * Q k j) =
                ∑ ℓ ∈ Jcomp, U r ℓ * (σ ℓ * ∑ j : Fin M, W j ℓ * Q k j) := by
            intro r
            have h1 :
                (∑ j : Fin M, (∑ ℓ ∈ Jcomp, U r ℓ * σ ℓ * W j ℓ) * Q k j) =
                  ∑ j : Fin M, ∑ ℓ ∈ Jcomp, U r ℓ * σ ℓ * W j ℓ * Q k j :=
              Finset.sum_congr rfl fun j _ ↦ Finset.sum_mul _ _ _
            rw [h1, Finset.sum_comm]
            refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          have hprod : ∀ r : Fin N,
              (∑ j : Fin M, (∑ ℓ ∈ Jcomp, U r ℓ * σ ℓ * W j ℓ) * Q k j) *
                (∑ j : Fin M, (∑ ℓ ∈ Jcomp, U r ℓ * σ ℓ * W j ℓ) * Q k j) =
              ∑ ℓ₁ ∈ Jcomp, ∑ ℓ₂ ∈ Jcomp,
                (U r ℓ₁ * U r ℓ₂) *
                  (σ ℓ₁ * ∑ j : Fin M, W j ℓ₁ * Q k j) *
                  (σ ℓ₂ * ∑ j : Fin M, W j ℓ₂ * Q k j) := by
            intro r
            rw [hexp r, Finset.sum_mul]
            refine Finset.sum_congr rfl fun ℓ₁ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ℓ₂ _ ↦ by ring
          rw [Finset.sum_congr rfl fun r _ ↦ hprod r, Finset.sum_comm]
          refine Finset.sum_congr rfl fun ℓ₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ℓ₂ _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul]
      _ = ∑ ℓ ∈ Jcomp, (σ ℓ * ∑ j : Fin M, W j ℓ * Q k j) ^ 2 := by
          refine Finset.sum_congr rfl fun ℓ₁ hℓ₁ ↦ ?_
          rw [Finset.sum_eq_single ℓ₁]
          · rw [horthU ℓ₁ ℓ₁]
            simp [sq]
          · intro ℓ₂ _ hne
            rw [horthU ℓ₁ ℓ₂, ite_eq_right (Ne.symm hne)]
            simp
          · intro hnot
            exact False.elim (hnot hℓ₁)
  rw [hsum_r]
  dsimp only [Jcomp]
  field_simp

private lemma featureImportance_sub_truncated_eq {U : Matrix (Fin N) (Fin s) ℝ}
    (hU : U.IsOrthonormalCols) (σ : Fin s → ℝ) (W : Matrix (Fin M) (Fin s) ℝ)
    {Sperp : Matrix (Fin N) (Fin M) ℝ} (hUperp : Uᵀ * Sperp = 0)
    (ι : Fin i ↪ Fin s) (Q : Matrix (Fin m) (Fin M) ℝ) (k : Fin m) :
    featureImportance M
        (optimalCoeffs M (projectionResidual (candidateEncoderBasis U ι)
          (fullDataFromTruncated U σ W Sperp)) Q) k -
      featureImportance M
        (optimalCoeffs M (projectionResidual (candidateEncoderBasis U ι)
          (truncatedSVDMatrix U σ W)) Q) k =
      featureImportance M (optimalCoeffs M Sperp Q) k := by
  let Etrunc := projectionResidual (candidateEncoderBasis U ι) (truncatedSVDMatrix U σ W)
  let Efull := projectionResidual (candidateEncoderBasis U ι) (fullDataFromTruncated U σ W Sperp)
  have hEfull : Efull = Etrunc + Sperp := fullResidual_eq_truncatedResidual_add_perp hU σ W hUperp ι
  have hBfull : optimalCoeffs M Efull Q = optimalCoeffs M Etrunc Q + optimalCoeffs M Sperp Q := by
    ext r j
    simp [Efull, hEfull, optimalCoeffs_def, Matrix.add_mul, mul_add]
  have horth :
      ⟪colVec (optimalCoeffs M Etrunc Q) k, colVec (optimalCoeffs M Sperp Q) k⟫_ℝ = 0 := by
    have hperp_col : ∀ ℓ : Fin s, ∀ j : Fin M, ∑ r : Fin N, U r ℓ * Sperp r j = 0 := by
      intro ℓ j
      have := congr_fun (congr_fun hUperp ℓ) j
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
    rw [PiLp.inner_apply]
    simp only [colVec_ofLp, optimalCoeffs_apply, RCLike.inner_apply, conj_trivial,
      Matrix.mul_apply, Matrix.transpose_apply]
    have hterm : ∀ r : Fin N,
        ((1 / (M : ℝ)) * ∑ j : Fin M, Sperp r j * Q k j) *
          ((1 / (M : ℝ)) * ∑ j : Fin M, Etrunc r j * Q k j) =
        (1 / (M : ℝ)) ^ 2 * ∑ j₁ : Fin M, ∑ j₂ : Fin M,
          ∑ ℓ ∈ Finset.univ \ Finset.univ.image ι,
            (Q k j₁ * Q k j₂ * σ ℓ * W j₂ ℓ) * (U r ℓ * Sperp r j₁) := by
      intro r
      have h1 :
          (∑ j₁ : Fin M, Sperp r j₁ * Q k j₁) * (∑ j₂ : Fin M, Etrunc r j₂ * Q k j₂) =
            ∑ j₁ : Fin M, ∑ j₂ : Fin M,
              ∑ ℓ ∈ Finset.univ \ Finset.univ.image ι,
                (Sperp r j₁ * Q k j₁) * ((U r ℓ * σ ℓ * W j₂ ℓ) * Q k j₂) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
        have he : Etrunc r j₂ =
            ∑ ℓ ∈ Finset.univ \ Finset.univ.image ι, U r ℓ * σ ℓ * W j₂ ℓ :=
          truncatedResidual_apply hU σ W ι r j₂
        rw [he, Finset.sum_mul, Finset.mul_sum]
      calc ((1 / (M : ℝ)) * ∑ j : Fin M, Sperp r j * Q k j) *
            ((1 / (M : ℝ)) * ∑ j : Fin M, Etrunc r j * Q k j)
          = (1 / (M : ℝ)) ^ 2 *
              ((∑ j₁ : Fin M, Sperp r j₁ * Q k j₁) * (∑ j₂ : Fin M, Etrunc r j₂ * Q k j₂)) := by
            ring
        _ = (1 / (M : ℝ)) ^ 2 * ∑ j₁ : Fin M, ∑ j₂ : Fin M,
              ∑ ℓ ∈ Finset.univ \ Finset.univ.image ι,
                (Q k j₁ * Q k j₂ * σ ℓ * W j₂ ℓ) * (U r ℓ * Sperp r j₁) := by
            rw [h1]
            congr 1
            refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
              Finset.sum_congr rfl fun ℓ _ ↦ by ring
    calc ∑ r : Fin N,
          ((1 / (M : ℝ)) * ∑ j : Fin M, Sperp r j * Q k j) *
            ((1 / (M : ℝ)) * ∑ j : Fin M, Etrunc r j * Q k j)
        = (1 / (M : ℝ)) ^ 2 * ∑ j₁ : Fin M, ∑ j₂ : Fin M,
            ∑ ℓ ∈ Finset.univ \ Finset.univ.image ι,
              (Q k j₁ * Q k j₂ * σ ℓ * W j₂ ℓ) * ∑ r : Fin N, U r ℓ * Sperp r j₁ := by
          rw [Finset.sum_congr rfl fun r _ ↦ hterm r, ← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [Finset.mul_sum]
      _ = 0 := by simp [hperp_col]
  have horth' :
      ⟪colVec (optimalCoeffs M Sperp Q) k, colVec (optimalCoeffs M Etrunc Q) k⟫_ℝ = 0 := by
    rw [real_inner_comm, horth]
  have hcol : colVec (optimalCoeffs M Efull Q) k =
      colVec (optimalCoeffs M Etrunc Q) k + colVec (optimalCoeffs M Sperp Q) k := by
    ext r
    simp [hBfull, colVec_ofLp]
  rw [featureImportance_def, featureImportance_def, featureImportance_def,
    hcol, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, horth, horth']
  ring

/-- Truncating to rank `s` never overestimates feature importance:
`a_k(B̄_s^{+j}) ≤ a_k(B̄^{+j})`. -/
theorem featureImportance_sub_truncated_nonneg
    {U : Matrix (Fin N) (Fin s) ℝ} (hU : U.IsOrthonormalCols) (σ : Fin s → ℝ)
    (W : Matrix (Fin M) (Fin s) ℝ) {Sperp : Matrix (Fin N) (Fin M) ℝ}
    (hUperp : Uᵀ * Sperp = 0) (ι : Fin i ↪ Fin s) (Q : Matrix (Fin m) (Fin M) ℝ)
    (k : Fin m) :
    0 ≤ featureImportance M
          (optimalCoeffs M (projectionResidual (candidateEncoderBasis U ι)
            (fullDataFromTruncated U σ W Sperp)) Q) k -
        featureImportance M
          (optimalCoeffs M (projectionResidual (candidateEncoderBasis U ι)
            (truncatedSVDMatrix U σ W)) Q) k := by
  rw [featureImportance_sub_truncated_eq hU σ W hUperp ι Q k]
  exact featureImportance_nonneg M _ k

open scoped Matrix.Norms.L2Operator in
/-- Rank-`s` SVD truncation perturbs candidate feature importance by at most `σ_{s+1}^2 / 2`:
`a_k(B̄^{+j}) - a_k(B̄_s^{+j}) ≤ σ_{s+1}^2 / 2` whenever `‖S_⊥‖_2 ≤ σ_{s+1}` and
`(1/M) Q Qᵀ = I_m`. -/
theorem featureImportance_sub_truncated_le (hM : 0 < M)
    {U : Matrix (Fin N) (Fin s) ℝ} (hU : U.IsOrthonormalCols) (σ : Fin s → ℝ)
    (W : Matrix (Fin M) (Fin s) ℝ) {Sperp : Matrix (Fin N) (Fin M) ℝ}
    (hUperp : Uᵀ * Sperp = 0) (ι : Fin i ↪ Fin s)
    {Q : Matrix (Fin m) (Fin M) ℝ} (hQ : IsEmpiricalOrthonormalFeatures M Q)
    (σTail : ℝ) (hSperp_norm : ‖Sperp‖ ≤ σTail) (k : Fin m) :
    featureImportance M
        (optimalCoeffs M (projectionResidual (candidateEncoderBasis U ι)
          (fullDataFromTruncated U σ W Sperp)) Q) k -
      featureImportance M
        (optimalCoeffs M (projectionResidual (candidateEncoderBasis U ι)
          (truncatedSVDMatrix U σ W)) Q) k ≤
      σTail ^ 2 / 2 := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  rw [featureImportance_sub_truncated_eq hU σ W hUperp ι Q k]
  let qk : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 (fun j ↦ Q k j)
  have hqk_sq : ‖qk‖ ^ 2 = (M : ℝ) := by
    have hQ' := (isEmpiricalOrthonormalFeatures_iff M Q).mp hQ
    have hkk := congr_fun (congr_fun hQ' k) k
    simp only [Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, smul_eq_mul, Matrix.one_apply, ↓reduceIte] at hkk
    rw [← inner_self_eq_norm_sq (𝕜 := ℝ), PiLp.inner_apply]
    simp only [qk, RCLike.inner_apply, conj_trivial]
    have hsum : ∑ j : Fin M, Q k j * Q k j = (M : ℝ) := by
      have := congr_arg ((M : ℝ) * ·) hkk
      rw [← mul_assoc, mul_one_div_cancel hMne, one_mul, mul_one] at this
      exact this
    exact hsum
  have hmul_eq : colVec (optimalCoeffs M Sperp Q) k =
      (1 / (M : ℝ)) • Sperp.toEuclideanLin qk := by
    ext r
    simp [colVec_ofLp, optimalCoeffs_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, qk]
  have hop_bound : ‖Sperp.toEuclideanLin qk‖ ≤ σTail * ‖qk‖ :=
    (Sperp.l2_opNorm_mulVec qk).trans (mul_le_mul_of_nonneg_right hSperp_norm (norm_nonneg qk))
  have hop_sq : ‖Sperp.toEuclideanLin qk‖ ^ 2 ≤ σTail ^ 2 * (M : ℝ) := by
    have h1 : ‖Sperp.toEuclideanLin qk‖ ^ 2 ≤ (σTail * ‖qk‖) ^ 2 := by
      nlinarith [norm_nonneg (Sperp.toEuclideanLin qk), norm_nonneg qk, hSperp_norm]
    rw [mul_pow, hqk_sq] at h1
    exact h1
  have hcol_norm :
      ‖colVec (optimalCoeffs M Sperp Q) k‖ = (1 / (M : ℝ)) * ‖Sperp.toEuclideanLin qk‖ := by
    rw [hmul_eq, norm_smul, Real.norm_eq_abs, abs_div, abs_one, Nat.abs_cast]
  have hcol_sq : ‖colVec (optimalCoeffs M Sperp Q) k‖ ^ 2 ≤ σTail ^ 2 / (M : ℝ) := by
    rw [hcol_norm]
    calc ((1 / (M : ℝ)) * ‖Sperp.toEuclideanLin qk‖) ^ 2
        = (1 / (M : ℝ)) ^ 2 * ‖Sperp.toEuclideanLin qk‖ ^ 2 := by ring
      _ ≤ (1 / (M : ℝ)) ^ 2 * (σTail ^ 2 * (M : ℝ)) :=
          mul_le_mul_of_nonneg_left hop_sq (sq_nonneg _)
      _ = σTail ^ 2 / (M : ℝ) := by field_simp
  rw [featureImportance_def]
  calc ((M : ℝ) / 2) * ‖colVec (optimalCoeffs M Sperp Q) k‖ ^ 2
      ≤ ((M : ℝ) / 2) * (σTail ^ 2 / (M : ℝ)) :=
        mul_le_mul_of_nonneg_left hcol_sq (by positivity)
    _ = σTail ^ 2 / 2 := by field_simp

open scoped Matrix.Norms.L2Operator in
/-- From an ordered thin SVD `F` of `S` (`σ_0 ≥ σ_1 ≥ … ≥ 0`), the Euclidean operator norm of the
rank-`s` discarded tail `S_⊥` is bounded above by the first discarded singular value `σ_s`
(in 1-based indexing, `σ_{s+1}`). -/
theorem tailSVDResidual_l2_opNorm_le {F : Matrix.CompactSVD N M (min N M)}
    {S : Matrix (Fin N) (Fin M) ℝ} (hF : F.IsOrderedThinSVD S) {s : ℕ} (hlt : s < min N M) :
    ‖tailSVDResidual F (le_of_lt hlt)‖ ≤ F.s ⟨s, hlt⟩ := by
  let hs := le_of_lt hlt
  let Jtail := Finset.univ.filter (fun ℓ : Fin (min N M) ↦ s ≤ ℓ.1)
  let u : Fin (min N M) → EuclideanSpace ℝ (Fin N) := fun ℓ ↦ WithLp.toLp 2 (fun a ↦ F.U a ℓ)
  let v : Fin (min N M) → EuclideanSpace ℝ (Fin M) := fun ℓ ↦ WithLp.toLp 2 (fun b ↦ F.V b ℓ)
  have hu_orth : ∀ ℓ₁ ℓ₂ : Fin (min N M), ⟪u ℓ₁, u ℓ₂⟫_ℝ = if ℓ₁ = ℓ₂ then 1 else 0 := by
    intro ℓ₁ ℓ₂
    rw [PiLp.inner_apply]
    simpa [u, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using
      hF.1.dotProduct_col_U ℓ₁ ℓ₂
  have hv_orth : ∀ ℓ₁ ℓ₂ : Fin (min N M), ⟪v ℓ₁, v ℓ₂⟫_ℝ = if ℓ₁ = ℓ₂ then 1 else 0 := by
    intro ℓ₁ ℓ₂
    rw [PiLp.inner_apply]
    simpa [v, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using
      hF.1.dotProduct_col_V ℓ₁ ℓ₂
  have hσ_nonneg : 0 ≤ F.s ⟨s, hlt⟩ := hF.1.2.2.1 ⟨s, hlt⟩
  change ‖(tailSVDResidual F hs).toEuclideanLin.toContinuousLinearMap‖ ≤ F.s ⟨s, hlt⟩
  refine ContinuousLinearMap.opNorm_le_bound _ hσ_nonneg fun x ↦ ?_
  change ‖(tailSVDResidual F hs).toEuclideanLin x‖ ≤ F.s ⟨s, hlt⟩ * ‖x‖
  have hlin_eq :
      (tailSVDResidual F hs).toEuclideanLin x = ∑ ℓ ∈ Jtail, (F.s ℓ * ⟪v ℓ, x⟫_ℝ) • u ℓ := by
    ext a
    have hsum_ofLp :
        (∑ ℓ ∈ Jtail, (F.s ℓ * ⟪v ℓ, x⟫_ℝ) • u ℓ).ofLp a =
          ∑ ℓ ∈ Jtail, ((F.s ℓ * ⟪v ℓ, x⟫_ℝ) • u ℓ).ofLp a := by
      classical
      induction Jtail using Finset.induction_on with
      | empty => simp
      | insert ℓ s hnot ih => simp [Finset.sum_insert hnot, ih]
    rw [hsum_ofLp]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      tailSVDResidual_apply F hs, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, u]
    calc ∑ b : Fin M, (∑ ℓ ∈ Jtail, F.U a ℓ * F.s ℓ * F.V b ℓ) * x.ofLp b
        = ∑ ℓ ∈ Jtail, (F.s ℓ * ∑ b : Fin M, x.ofLp b * F.V b ℓ) * F.U a ℓ := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ ↦ by ring
      _ = ∑ ℓ ∈ Jtail, (F.s ℓ * ⟪v ℓ, x⟫_ℝ) * F.U a ℓ := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [PiLp.inner_apply]
          simp [v, RCLike.inner_apply, conj_trivial]
  have hnorm_sum :
      ‖∑ ℓ ∈ Jtail, (F.s ℓ * ⟪v ℓ, x⟫_ℝ) • u ℓ‖ ^ 2 = ∑ ℓ ∈ Jtail, (F.s ℓ * ⟪v ℓ, x⟫_ℝ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun ℓ₁ hℓ₁ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single ℓ₁]
    · rw [inner_smul_left, inner_smul_right, hu_orth ℓ₁ ℓ₁]
      simp [sq]
    · intro ℓ₂ _ hne
      rw [inner_smul_left, inner_smul_right, hu_orth ℓ₁ ℓ₂, ite_eq_right (Ne.symm hne)]
      simp
    · intro hnot
      exact False.elim (hnot hℓ₁)
  have hbessel : ∑ ℓ : Fin (min N M), ⟪v ℓ, x⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 := by
    let p : EuclideanSpace ℝ (Fin M) := ∑ ℓ : Fin (min N M), ⟪v ℓ, x⟫_ℝ • v ℓ
    let y : EuclideanSpace ℝ (Fin M) := x - p
    have hy_nonneg : 0 ≤ ‖y‖ ^ 2 := sq_nonneg _
    have hinner_px : ⟪p, x⟫_ℝ = ∑ ℓ : Fin (min N M), ⟪v ℓ, x⟫_ℝ ^ 2 := by
      dsimp only [p]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [inner_smul_left, RCLike.conj_to_real]
      ring
    have hinner_xp : ⟪x, p⟫_ℝ = ∑ ℓ : Fin (min N M), ⟪v ℓ, x⟫_ℝ ^ 2 := by
      rw [real_inner_comm, hinner_px]
    have hinner_pp : ⟪p, p⟫_ℝ = ∑ ℓ : Fin (min N M), ⟪v ℓ, x⟫_ℝ ^ 2 := by
      dsimp only [p]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun ℓ₁ _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single ℓ₁]
      · rw [inner_smul_left, inner_smul_right, hv_orth ℓ₁ ℓ₁]
        simp [sq]
      · intro ℓ₂ _ hne
        rw [inner_smul_left, inner_smul_right, hv_orth ℓ₁ ℓ₂, ite_eq_right (Ne.symm hne)]
        simp
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ ℓ₁))
    have hy_sq : ‖y‖ ^ 2 = ‖x‖ ^ 2 - ∑ ℓ : Fin (min N M), ⟪v ℓ, x⟫_ℝ ^ 2 := by
      dsimp only [y]
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, hinner_xp, hinner_px, hinner_pp]
      ring
    linarith
  have hsq_le : ‖(tailSVDResidual F hs).toEuclideanLin x‖ ^ 2 ≤ (F.s ⟨s, hlt⟩ * ‖x‖) ^ 2 := by
    rw [hlin_eq, hnorm_sum]
    calc ∑ ℓ ∈ Jtail, (F.s ℓ * ⟪v ℓ, x⟫_ℝ) ^ 2
        ≤ ∑ ℓ ∈ Jtail, F.s ⟨s, hlt⟩ ^ 2 * ⟪v ℓ, x⟫_ℝ ^ 2 := by
          refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
          have hle_idx : (⟨s, hlt⟩ : Fin (min N M)) ≤ ℓ := (Finset.mem_filter.mp hℓ).2
          have hσ_le : F.s ℓ ≤ F.s ⟨s, hlt⟩ := hF.2 hle_idx
          have hσ_nn : 0 ≤ F.s ℓ := hF.1.2.2.1 ℓ
          have hσ_sq : F.s ℓ ^ 2 ≤ F.s ⟨s, hlt⟩ ^ 2 := by nlinarith
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right hσ_sq (sq_nonneg _)
      _ = F.s ⟨s, hlt⟩ ^ 2 * ∑ ℓ ∈ Jtail, ⟪v ℓ, x⟫_ℝ ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ F.s ⟨s, hlt⟩ ^ 2 * ∑ ℓ : Fin (min N M), ⟪v ℓ, x⟫_ℝ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ sq_nonneg _)
            (sq_nonneg _)
      _ ≤ F.s ⟨s, hlt⟩ ^ 2 * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hbessel (sq_nonneg _)
      _ = (F.s ⟨s, hlt⟩ * ‖x‖) ^ 2 := by ring
  nlinarith [norm_nonneg ((tailSVDResidual F hs).toEuclideanLin x),
    mul_nonneg hσ_nonneg (norm_nonneg x)]

/-- End-to-end truncation perturbation bound directly from an ordered thin SVD `F` of `S`:
truncating `S` to rank `s < min N M` satisfies
`0 ≤ a_k(B̄^{+j}) - a_k(B̄_s^{+j}) ≤ σ_s^2 / 2` (in 1-based indexing, `σ_{s+1}^2 / 2`). -/
theorem orderedThinSVD_featureImportance_sub_truncated_le (hM : 0 < M)
    {F : Matrix.CompactSVD N M (min N M)} {S : Matrix (Fin N) (Fin M) ℝ}
    (hF : F.IsOrderedThinSVD S) {s : ℕ} (hlt : s < min N M)
    (ι : Fin i ↪ Fin s) {Q : Matrix (Fin m) (Fin M) ℝ}
    (hQ : IsEmpiricalOrthonormalFeatures M Q) (k : Fin m) :
    let Fs := truncateCompactSVD F (le_of_lt hlt)
    let aFull := featureImportance M
      (optimalCoeffs M (projectionResidual (candidateEncoderBasis Fs.U ι) S) Q) k
    let aTrunc := featureImportance M
      (optimalCoeffs M (projectionResidual (candidateEncoderBasis Fs.U ι)
        (truncatedSVDMatrix Fs.U Fs.s Fs.V)) Q) k
    0 ≤ aFull - aTrunc ∧ aFull - aTrunc ≤ F.s ⟨s, hlt⟩ ^ 2 / 2 := by
  intro Fs aFull aTrunc
  let hs := le_of_lt hlt
  have hS : S = fullDataFromTruncated Fs.U Fs.s Fs.V (tailSVDResidual F hs) := by
    rw [fullDataFromTruncated_def, truncatedSVDMatrix, tailSVDResidual_def,
      add_sub_cancel, hF.1.2.2.2]
  have hU := (truncateCompactSVD_isCompactSVD hF.1 hs).1
  have hperp := transpose_mul_tailSVDResidual_eq_zero hF.1 hs
  have haFull : aFull =
      featureImportance M (optimalCoeffs M (projectionResidual (candidateEncoderBasis Fs.U ι)
        (fullDataFromTruncated Fs.U Fs.s Fs.V (tailSVDResidual F hs))) Q) k := by
    dsimp only [aFull]
    conv_lhs => rw [hS]
  rw [haFull]
  exact ⟨featureImportance_sub_truncated_nonneg hU Fs.s Fs.V hperp ι Q k,
    featureImportance_sub_truncated_le hM hU Fs.s Fs.V hperp ι hQ (F.s ⟨s, hlt⟩)
      (tailSVDResidual_l2_opNorm_le hF hlt) k⟩

/-- Evaluation of the dual scalar function `ψ(λ)` purely from the feature importance values
`a_k(B̄)` and sensitivities `η_k`, without forming any `N × m` coefficient matrix. -/
theorem dualRootFn_eq_of_featureImportance (hM : 0 < M) (η : Fin m → ℝ)
    (Bbar : Matrix (Fin N) (Fin m) ℝ) (lam : ℝ) :
    dualRootFn η Bbar lam =
      ∑ k : Fin m, η k *
        max (Real.sqrt ((2 / (M : ℝ)) * featureImportance M Bbar k) - lam * η k) 0 := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  rw [dualRootFn_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsqrt : Real.sqrt ((2 / (M : ℝ)) * featureImportance M Bbar k) = ‖colVec Bbar k‖ := by
    rw [featureImportance_def, ← Real.sqrt_sq (norm_nonneg (colVec Bbar k))]
    congr 1
    field_simp
    exact Real.sq_sqrt (sq_nonneg _)
  rw [hsqrt]

/-- Evaluation of the sensitivity-constrained candidate objective `(1/2) ‖E - B̄_P Q‖_F^2`
purely from `‖E‖_F^2`, `{a_k(B̄)}`, `{η_k}`, and `P`, without forming any `N`-dimensional
coefficient matrix. -/
theorem constrained_obj_eq_sub_sum_featureImportance (hM : 0 < M)
    {Q : Matrix (Fin m) (Fin M) ℝ} (hQ : IsEmpiricalOrthonormalFeatures M Q)
    (E : Matrix (Fin N) (Fin M) ℝ) {η : Fin m → ℝ} (hη : ∀ k, 0 ≤ η k) {P : ℝ} :
    (1 / 2 : ℝ) * ‖E - greedyOPMCoeffs η (optimalCoeffs M E Q) P * Q‖ ^ 2 =
      (1 / 2 : ℝ) * ‖E‖ ^ 2 -
        ∑ k : Fin m, max (featureImportance M (optimalCoeffs M E Q) k -
          ((M : ℝ) * (optimalLagrangeMultiplier η (optimalCoeffs M E Q) P * η k) ^ 2) / 2) 0 := by
  set Bbar := optimalCoeffs M E Q
  set lam := optimalLagrangeMultiplier η Bbar P
  have hlam : 0 ≤ lam := optimalLagrangeMultiplier_nonneg hη Bbar
  have hM_half_nonneg : 0 ≤ (M : ℝ) / 2 := div_nonneg (Nat.cast_nonneg M) (by norm_num)
  rw [frobenius_obj_complete_square hM hQ E (greedyOPMCoeffs η Bbar P),
    optimalCoeffs_obj_eq_sub_sum_featureImportance hM hQ E,
    frobenius_norm_sq_eq_sum_colVec (greedyOPMCoeffs η Bbar P - Bbar),
    Finset.mul_sum, sub_add, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcol_sub :
      colVec (greedyOPMCoeffs η Bbar P - Bbar) k =
        groupSoftThresholdCol (η k) lam (colVec Bbar k) - colVec Bbar k := by
    ext r
    simp [colVec_ofLp, greedyOPMCoeffs_def, groupSoftThreshold_def, lam]
  rw [hcol_sub, featureImportance_def, norm_groupSoftThresholdCol_sub_self (hη k) hlam]
  by_cases hle : ‖colVec Bbar k‖ ≤ lam * η k
  · have hsq : ‖colVec Bbar k‖ ^ 2 ≤ (lam * η k) ^ 2 := by
      nlinarith [norm_nonneg (colVec Bbar k)]
    have hle2 : ((M : ℝ) / 2) * ‖colVec Bbar k‖ ^ 2 ≤ ((M : ℝ) * (lam * η k) ^ 2) / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hsq hM_half_nonneg
      linarith
    rw [min_eq_left hle, sub_self, max_eq_right (sub_nonpos.mpr hle2)]
  · push Not at hle
    have hsq : (lam * η k) ^ 2 ≤ ‖colVec Bbar k‖ ^ 2 := by
      nlinarith [mul_nonneg hlam (hη k)]
    have hle2 : ((M : ℝ) * (lam * η k) ^ 2) / 2 ≤ ((M : ℝ) / 2) * ‖colVec Bbar k‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hsq hM_half_nonneg
      linarith
    rw [min_eq_right (le_of_lt hle), max_eq_left (sub_nonneg.mpr hle2)]
    ring

end SVDPerturbation

/-! ### 3. Concrete intended-domain non-vacuity witness -/

section NonVacuityWitness

private def witnessA : ℝ := Real.sqrt 3

private def witnessB : ℝ := Real.sqrt (1 / 2)

private lemma witnessA_sq : witnessA ^ 2 = 3 := Real.sq_sqrt (by positivity)

private lemma witnessB_sq : witnessB ^ 2 = 1 / 2 := Real.sq_sqrt (by positivity)

private def witnessV : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i r ↦ if i.1 = r.1 then 1 else 0

private def witnessS : Matrix (Fin 3) (Fin 6) ℝ :=
  Matrix.of fun i ℓ ↦
    if i = 0 then (if ℓ = 0 ∨ ℓ = 1 then 1 else if ℓ = 2 ∨ ℓ = 3 then -1 else 0)
    else if i = 1 then (if ℓ = 4 then 1 else if ℓ = 5 then -1 else 0)
    else (if ℓ = 0 then 3 else if ℓ = 1 then -3 else if ℓ = 2 ∨ ℓ = 4 then 1 else -1)

private def witnessQ : Matrix (Fin 3) (Fin 6) ℝ :=
  Matrix.of fun k ℓ ↦
    if k = 0 then (if ℓ = 0 then witnessA else if ℓ = 1 then -witnessA else 0)
    else if k = 1 then (if ℓ = 2 then witnessA else if ℓ = 3 then -witnessA else 0)
    else (if ℓ = 4 ∨ ℓ = 5 then -2 * witnessB else witnessB)

private lemma witnessV_val (i : Fin 3) (r : Fin 2) :
    witnessV i r = if i.1 = r.1 then 1 else 0 := by
  rfl

private lemma witnessS_val (i : Fin 3) (ℓ : Fin 6) :
    witnessS i ℓ =
      if i = 0 then (if ℓ = 0 ∨ ℓ = 1 then 1 else if ℓ = 2 ∨ ℓ = 3 then -1 else 0)
      else if i = 1 then (if ℓ = 4 then 1 else if ℓ = 5 then -1 else 0)
      else (if ℓ = 0 then 3 else if ℓ = 1 then -3 else if ℓ = 2 ∨ ℓ = 4 then 1 else -1) := by
  rfl

private lemma witnessQ_val (k : Fin 3) (ℓ : Fin 6) :
    witnessQ k ℓ =
      if k = 0 then (if ℓ = 0 then witnessA else if ℓ = 1 then -witnessA else 0)
      else if k = 1 then (if ℓ = 2 then witnessA else if ℓ = 3 then -witnessA else 0)
      else (if ℓ = 4 ∨ ℓ = 5 then -2 * witnessB else witnessB) := by
  rfl

private lemma witnessE_apply (i : Fin 3) (ℓ : Fin 6) :
    projectionResidual witnessV witnessS i ℓ =
      if i = 2 then witnessS 2 ℓ else 0 := by
  rw [projectionResidual_def, Matrix.sub_apply, Matrix.mul_apply]
  fin_cases i <;> fin_cases ℓ <;>
    simp [witnessV_val, witnessS_val, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Fin.sum_univ_three]

private lemma witnessV_isOrthonormalCols : witnessV.IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext r₁ r₂
  fin_cases r₁ <;> fin_cases r₂ <;> simp [witnessV_val, Matrix.mul_apply, Fin.sum_univ_three]

private lemma witnessQ_isEmpiricalOrthonormalFeatures :
    IsEmpiricalOrthonormalFeatures 6 witnessQ := by
  rw [isEmpiricalOrthonormalFeatures_iff]
  ext k₁ k₂
  fin_cases k₁ <;> fin_cases k₂ <;>
    simp [witnessQ_val, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six,
      mul_pow, ← sq, witnessA_sq, witnessB_sq]
  all_goals norm_num

private lemma witnessQ_mulVec_one : witnessQ *ᵥ (fun _ ↦ 1) = 0 := by
  ext k
  fin_cases k
  · simp [witnessQ_val, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  · simp [witnessQ_val, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  · simp [witnessQ_val, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    ring

private lemma witnessQ_mul_reducedData : witnessQ * (witnessVᵀ * witnessS)ᵀ = 0 := by
  ext k r
  fin_cases k <;> fin_cases r <;>
    simp [witnessQ_val, witnessV_val, witnessS_val, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three, Fin.sum_univ_six]

private lemma witnessBbar_colVec0 :
    colVec (optimalCoeffs 6 (projectionResidual witnessV witnessS) witnessQ) 0 =
      WithLp.toLp 2 ![0, 0, witnessA] := by
  ext i
  simp only [colVec_ofLp, optimalCoeffs_apply, Matrix.mul_apply, Matrix.transpose_apply,
    witnessE_apply, Fin.sum_univ_six]
  fin_cases i
  · simp
  · simp
  · simp [witnessS_val, witnessQ_val]
    ring

private lemma witnessBbar_colVec1 :
    colVec (optimalCoeffs 6 (projectionResidual witnessV witnessS) witnessQ) 1 =
      WithLp.toLp 2 ![0, 0, witnessA / 3] := by
  ext i
  simp only [colVec_ofLp, optimalCoeffs_apply, Matrix.mul_apply, Matrix.transpose_apply,
    witnessE_apply, Fin.sum_univ_six]
  fin_cases i
  · simp
  · simp
  · simp [witnessS_val, witnessQ_val]
    ring

private lemma witnessBbar_colVec2 :
    colVec (optimalCoeffs 6 (projectionResidual witnessV witnessS) witnessQ) 2 = 0 := by
  ext i
  simp only [colVec_ofLp, optimalCoeffs_apply, Matrix.mul_apply, Matrix.transpose_apply,
    witnessE_apply, Fin.sum_univ_six, PiLp.zero_apply]
  fin_cases i <;> simp [witnessS_val, witnessQ_val]

/-- Concrete non-degenerate intended-domain witness (`N = 3`, `n = 2`, `M = 6`, `m = 3`) verifying
that empirical feature orthonormality (`(1/M) Q Qᵀ = I_m`, `Q 1_M = 0`, `Q Ŝᵀ = 0`), encoder
orthonormality (`Vᵀ V = I_n`), non-trivial optimal lifting (`B̄ ≠ 0`, `Vᵀ B̄ = 0`), active
Lipschitz-budget projection (`0 < P < ‖B̄‖_{2,1,η}`, `λ > 0`, `‖B̄_P‖_{2,1,η} = P`, feature
pruning), and the `√(1 + P^2)` convex-domain Lipschitz guarantee are jointly satisfiable. -/
theorem exists_greedyOPM_nontrivial_witness :
    ∃ (V : Matrix (Fin 3) (Fin 2) ℝ) (S : Matrix (Fin 3) (Fin 6) ℝ)
      (Q : Matrix (Fin 3) (Fin 6) ℝ) (η : Fin 3 → ℝ) (P : ℝ),
      V.IsOrthonormalCols ∧
      IsEmpiricalOrthonormalFeatures 6 Q ∧
      Q *ᵥ (fun _ ↦ 1) = 0 ∧
      Q * (Vᵀ * S)ᵀ = 0 ∧
      (∀ k, 0 < η k) ∧
      0 < P ∧
      P < weightedGroupL21Norm η (optimalCoeffs 6 (projectionResidual V S) Q) ∧
      0 < optimalLagrangeMultiplier η (optimalCoeffs 6 (projectionResidual V S) Q) P ∧
      weightedGroupL21Norm η
        (greedyOPMCoeffs η (optimalCoeffs 6 (projectionResidual V S) Q) P) = P ∧
      (∃ k : Fin 3,
        0 < featureImportance 6 (optimalCoeffs 6 (projectionResidual V S) Q) k ∧
        colVec (greedyOPMCoeffs η (optimalCoeffs 6 (projectionResidual V S) Q) P) k = 0) := by
  let η : Fin 3 → ℝ := fun _ ↦ 1
  let Bbar := optimalCoeffs 6 (projectionResidual witnessV witnessS) witnessQ
  have ha_pos : 0 < witnessA := Real.sqrt_pos.mpr (by positivity)
  have hnorm0 : ‖colVec Bbar 0‖ = witnessA := by
    have hsq : ‖colVec Bbar 0‖ ^ 2 = witnessA ^ 2 := by
      rw [witnessBbar_colVec0, ← inner_self_eq_norm_sq (𝕜 := ℝ), PiLp.inner_apply]
      simp [Fin.sum_univ_three]
    nlinarith [norm_nonneg (colVec Bbar 0)]
  have hnorm1 : ‖colVec Bbar 1‖ = witnessA / 3 := by
    have hsq : ‖colVec Bbar 1‖ ^ 2 = (witnessA / 3) ^ 2 := by
      rw [witnessBbar_colVec1, ← inner_self_eq_norm_sq (𝕜 := ℝ), PiLp.inner_apply]
      simp [Fin.sum_univ_three]
    nlinarith [norm_nonneg (colVec Bbar 1)]
  have hnorm2 : ‖colVec Bbar 2‖ = 0 := by rw [witnessBbar_colVec2, norm_zero]
  have hw_eq : weightedGroupL21Norm η Bbar = 4 * witnessA / 3 := by
    simp only [weightedGroupL21Norm_def, η, Fin.sum_univ_three, hnorm0, hnorm1, hnorm2, one_mul]
    ring
  have hlt : 1 < weightedGroupL21Norm η Bbar := by
    have hsq : 1 ^ 2 < (4 * witnessA / 3) ^ 2 := by
      calc 1 ^ 2 = (1 : ℝ) := by norm_num
        _ < 48 / 9 := by norm_num
        _ = 16 * witnessA ^ 2 / 9 := by rw [witnessA_sq]; norm_num
        _ = (4 * witnessA / 3) ^ 2 := by ring
    nlinarith [weightedGroupL21Norm_nonneg (fun _ ↦ zero_le_one) Bbar]
  have hlam_pos : 0 < optimalLagrangeMultiplier η Bbar 1 := by
    rw [optimalLagrangeMultiplier_def, dite_eq_right (not_le.mpr hlt),
      dite_eq_left (zero_lt_one : (0 : ℝ) < 1), dite_eq_left (fun _ ↦ zero_le_one)]
    exact (Classical.choose_spec
      (existsUnique_lagrangeMultiplier (fun _ ↦ zero_le_one) Bbar zero_lt_one hlt).exists).1
  have hfeas : weightedGroupL21Norm η (greedyOPMCoeffs η Bbar 1) = 1 := by
    rw [greedyOPMCoeffs_def, optimalLagrangeMultiplier_def, dite_eq_right (not_le.mpr hlt),
      dite_eq_left (zero_lt_one : (0 : ℝ) < 1), dite_eq_left (fun _ ↦ zero_le_one)]
    have hspec := Classical.choose_spec
      (existsUnique_lagrangeMultiplier (fun _ ↦ zero_le_one) Bbar zero_lt_one hlt).exists
    rw [← dualRootFn_eq_weightedGroupL21Norm (fun _ ↦ zero_le_one) (le_of_lt hspec.1), hspec.2]
  refine ⟨witnessV, witnessS, witnessQ, η, 1,
    witnessV_isOrthonormalCols, witnessQ_isEmpiricalOrthonormalFeatures,
    witnessQ_mulVec_one, witnessQ_mul_reducedData,
    fun _ ↦ zero_lt_one, zero_lt_one, hlt, hlam_pos, hfeas, ?_⟩
  refine ⟨1, ?_, ?_⟩
  · change 0 < featureImportance 6 Bbar 1
    rw [featureImportance_def, hnorm1]
    positivity
  · change colVec (greedyOPMCoeffs η Bbar 1) 1 = 0
    set lam := optimalLagrangeMultiplier η Bbar 1
    have hlam_nonneg : 0 ≤ lam :=
      optimalLagrangeMultiplier_nonneg (fun _ ↦ zero_le_one) Bbar
    have ha_lt_one : witnessA / 3 < 1 := by
      have hsq : (witnessA / 3) ^ 2 < 1 ^ 2 := by
        calc (witnessA / 3) ^ 2 = witnessA ^ 2 / 9 := by ring
          _ = 3 / 9 := by rw [witnessA_sq]
          _ < 1 ^ 2 := by norm_num
      nlinarith
    have hlam_ge : witnessA / 3 ≤ lam := by
      by_contra! hlt_lam
      have hsum := hfeas
      simp only [weightedGroupL21Norm_def, greedyOPMCoeffs_def, colVec_groupSoftThreshold,
        Fin.sum_univ_three] at hsum
      rw [norm_groupSoftThresholdCol (zero_le_one : (0 : ℝ) ≤ 1) hlam_nonneg,
        norm_groupSoftThresholdCol (zero_le_one : (0 : ℝ) ≤ 1) hlam_nonneg,
        norm_groupSoftThresholdCol (zero_le_one : (0 : ℝ) ≤ 1) hlam_nonneg] at hsum
      dsimp only [η] at hsum
      rw [hnorm0, hnorm1, hnorm2] at hsum
      simp only [one_mul, mul_one] at hsum
      have hm0 : max (witnessA - lam) 0 = witnessA - lam := max_eq_left (by linarith)
      have hm1 : max (witnessA / 3 - lam) 0 = witnessA / 3 - lam := max_eq_left (by linarith)
      have hm2 : max (0 - lam) 0 = 0 := max_eq_right (by linarith)
      rw [hm0, hm1, hm2] at hsum
      have hsq2 : 1 ^ 2 < (2 * witnessA / 3) ^ 2 := by
        calc 1 ^ 2 = (1 : ℝ) := by norm_num
          _ < 12 / 9 := by norm_num
          _ = 4 * witnessA ^ 2 / 9 := by rw [witnessA_sq]; norm_num
          _ = (2 * witnessA / 3) ^ 2 := by ring
      have hgt2 : 1 < 2 * witnessA / 3 := by nlinarith
      linarith
    rw [← norm_eq_zero]
    change ‖colVec (greedyOPMCoeffs η Bbar 1) 1‖ = 0
    rw [greedyOPMCoeffs_def, colVec_groupSoftThreshold,
      norm_groupSoftThresholdCol (zero_le_one : (0 : ℝ) ≤ 1) hlam_nonneg]
    simp [hnorm1, max_eq_right (sub_nonpos.mpr hlam_ge)]

end NonVacuityWitness

end Papers.arxiv_2610_33784
