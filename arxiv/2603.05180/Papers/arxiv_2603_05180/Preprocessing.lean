module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Dimitropoulos, Achilleas
   Michalopoulos, Dimitrios Tsitsigkos, Nikos Mamoulis, "CRISP: Correlation-Resilient Indexing
   via Subspace Partitioning", arXiv:2603.05180, https://arxiv.org/abs/2603.05180. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05180.Defs

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Correlation-Aware Preprocessing, Orthogonal Rotation, BQ, and ADSampling (`arXiv:2603.05180`)

Formalization of the preprocessing and distance-estimation primitives of CRISP
(`main.tex`, Sections 3 and 4.1):

## Main results

- `Papers.arxiv_2603_05180.isometry_rotateVec`, `isNearestNeighbor_rotateDataset_iff`,
  `isTopK_rotateDataset_iff`: Orthogonal rotation `x ↦ x · R` is an exact Euclidean isometry
  preserving nearest neighbors and top-`k` sets (`main.tex:275-276`, `321`).
- `Papers.arxiv_2603_05180.sampleCovariance_posSemidef`,
  `sampleCovariance_rotateDataset`: Empirical sample covariance is positive semidefinite and
  transforms by orthogonal conjugation `Rᵀ Σ R` under rotation (`main.tex:314`, `321`).
- `Papers.arxiv_2603_05180.cevCutoff_eq_floor`,
  `cumulativeExplainedVariance_nonneg`, `cumulativeExplainedVariance_le_one`,
  `cevCutoff_div_le_cumulativeExplainedVariance`, `cumulativeExplainedVariance_smul_one`,
  `not_shouldRotate_isotropic`, `cumulativeExplainedVariance_eq_one_of_rank_le`,
  `shouldRotate_of_rank_le`, `cumulativeExplainedVariance_conj_orthogonal`: Exact properties
  of Cumulative Explained Variance (CEV) and CRISP's adaptive rotation trigger (`main.tex:316-324`).
- `Papers.arxiv_2603_05180.partialSqDist_mono`, `partialSqDist_full`,
  `partialSqDist_le_dist_sq`, `adsamplingPrunes_full_implies_dist_gt`: Monotonicity and
  full-dimension safety of ADSampling pruning (Eq. (2), `main.tex:290-294`).
- `Papers.arxiv_2603_05180.bqHammingDist_comm`, `bqHammingDist_triangle`,
  `bqHammingDist_le_dim`: Metric bounds for Binary Quantization Hamming distances (`main.tex:282`).
-/

public section

namespace Papers.arxiv_2603_05180

open scoped Matrix

/-! ### Orthogonal Rotation Isometry and Nearest-Neighbor Preservation -/

private theorem vecMul_dotProduct_vecMul_orthogonal {D : ℕ}
    (R : Matrix.orthogonalGroup (Fin D) ℝ) (x y : Fin D → ℝ) :
    Matrix.vecMul x (R : Matrix (Fin D) (Fin D) ℝ) ⬝ᵥ
      Matrix.vecMul y (R : Matrix (Fin D) (Fin D) ℝ) = x ⬝ᵥ y := by
  have hmul : (R : Matrix (Fin D) (Fin D) ℝ) * (R : Matrix (Fin D) (Fin D) ℝ)ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff.mp R.property)
  calc
    Matrix.vecMul x (R : Matrix (Fin D) (Fin D) ℝ) ⬝ᵥ
        Matrix.vecMul y (R : Matrix (Fin D) (Fin D) ℝ)
        = x ⬝ᵥ ((R : Matrix (Fin D) (Fin D) ℝ) *ᵥ
            Matrix.vecMul y (R : Matrix (Fin D) (Fin D) ℝ)) := by
          rw [Matrix.dotProduct_mulVec]
    _ = x ⬝ᵥ ((R : Matrix (Fin D) (Fin D) ℝ) *ᵥ
            ((R : Matrix (Fin D) (Fin D) ℝ)ᵀ *ᵥ y)) := by
          rw [Matrix.mulVec_transpose]
    _ = x ⬝ᵥ (((R : Matrix (Fin D) (Fin D) ℝ) *
            (R : Matrix (Fin D) (Fin D) ℝ)ᵀ) *ᵥ y) := by
          rw [Matrix.mulVec_mulVec]
    _ = x ⬝ᵥ y := by
          rw [hmul, Matrix.one_mulVec]

/-- Orthogonal rotation commutes with subtraction of Euclidean vectors. -/
theorem rotateVec_sub {D : ℕ} (R : Matrix.orthogonalGroup (Fin D) ℝ)
    (x y : EuclideanSpace ℝ (Fin D)) :
    rotateVec R (x - y) = rotateVec R x - rotateVec R y := by
  ext j
  simp only [rotateVec_apply, PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Orthogonal rotation preserves squared Euclidean norm. -/
theorem norm_rotateVec_sq {D : ℕ} (R : Matrix.orthogonalGroup (Fin D) ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    ‖rotateVec R x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hdot := vecMul_dotProduct_vecMul_orthogonal R x.ofLp x.ofLp
  simp only [Real.norm_eq_abs, sq_abs]
  have h1 : ∑ i : Fin D, (rotateVec R x i) ^ 2 =
      Matrix.vecMul x.ofLp (R : Matrix (Fin D) (Fin D) ℝ) ⬝ᵥ
        Matrix.vecMul x.ofLp (R : Matrix (Fin D) (Fin D) ℝ) := by
    simp only [dotProduct, sq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [rotateVec_apply, Matrix.vecMul, dotProduct]
  have h2 : ∑ i : Fin D, (x i) ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
    simp only [dotProduct, sq]
  rw [h1, h2, hdot]

/-- Orthogonal rotation preserves Euclidean norm. -/
theorem norm_rotateVec {D : ℕ} (R : Matrix.orthogonalGroup (Fin D) ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    ‖rotateVec R x‖ = ‖x‖ := by
  have hsq := norm_rotateVec_sq R x
  nlinarith [norm_nonneg (rotateVec R x), norm_nonneg x]

/-- Orthogonal rotation `x ↦ x · R` preserves pairwise Euclidean (`L²`) distances
(`main.tex:275-276`, `321`). -/
theorem dist_rotateVec {D : ℕ} (R : Matrix.orthogonalGroup (Fin D) ℝ)
    (x y : EuclideanSpace ℝ (Fin D)) :
    dist (rotateVec R x) (rotateVec R y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← rotateVec_sub, norm_rotateVec]

/-- Orthogonal rotation is an exact isometry of `EuclideanSpace ℝ (Fin D)`. -/
theorem isometry_rotateVec {D : ℕ} (R : Matrix.orthogonalGroup (Fin D) ℝ) :
    Isometry (rotateVec R) :=
  Isometry.of_dist_eq (dist_rotateVec R)

/-- Orthogonal rotation preserves the exact nearest-neighbor relation (`main.tex:275`, `321`). -/
theorem isNearestNeighbor_rotateDataset_iff {N D : ℕ}
    (R : Matrix.orthogonalGroup (Fin D) ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin D)) (q : EuclideanSpace ℝ (Fin D)) (iStar : Fin N) :
    IsNearestNeighbor (rotateDataset R X) (rotateVec R q) iStar ↔
      IsNearestNeighbor X q iStar := by
  simp only [isNearestNeighbor_iff, rotateDataset_apply, dist_rotateVec]

/-- Orthogonal rotation preserves unique nearest neighbors. -/
theorem isUniqueNearestNeighbor_rotateDataset_iff {N D : ℕ}
    (R : Matrix.orthogonalGroup (Fin D) ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin D)) (q : EuclideanSpace ℝ (Fin D)) (iStar : Fin N) :
    IsUniqueNearestNeighbor (rotateDataset R X) (rotateVec R q) iStar ↔
      IsUniqueNearestNeighbor X q iStar := by
  simp only [isUniqueNearestNeighbor_iff, rotateDataset_apply, dist_rotateVec]

/-- Orthogonal rotation preserves exact top-`k` nearest-neighbor sets. -/
theorem isTopK_rotateDataset_iff {N D : ℕ}
    (R : Matrix.orthogonalGroup (Fin D) ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin D)) (q : EuclideanSpace ℝ (Fin D))
    (k : ℕ) (S : Finset (Fin N)) :
    IsTopK (rotateDataset R X) (rotateVec R q) k S ↔ IsTopK X q k S := by
  simp only [isTopK_iff, rotateDataset_apply, dist_rotateVec]

/-! ### Empirical Covariance Matrix and Spectral Correlation Check (CEV) -/

/-- The empirical covariance matrix is symmetric (Hermitian over `ℝ`). -/
theorem sampleCovariance_isHermitian {n D : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin D)) :
    (sampleCovariance X).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, star_trivial, sampleCovariance_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The empirical covariance matrix of any finite sample is positive semidefinite
(`main.tex:314`). -/
theorem sampleCovariance_posSemidef {n D : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin D)) :
    (sampleCovariance X).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (sampleCovariance_isHermitian X) ?_
  intro v
  simp only [star_trivial, dotProduct, Matrix.mulVec, sampleCovariance_apply]
  have hsum :
      ∑ a : Fin D, v a * ∑ b : Fin D,
          ((n : ℝ)⁻¹ * ∑ i : Fin n, (X i a - sampleMean X a) * (X i b - sampleMean X b)) * v b =
        (n : ℝ)⁻¹ * ∑ i : Fin n, (∑ a : Fin D, v a * (X i a - sampleMean X a)) ^ 2 := by
    calc
      ∑ a : Fin D, v a * ∑ b : Fin D,
          ((n : ℝ)⁻¹ * ∑ i : Fin n,
            (X i a - sampleMean X a) * (X i b - sampleMean X b)) * v b
          = ∑ a : Fin D, ∑ b : Fin D, ∑ i : Fin n,
              (n : ℝ)⁻¹ *
                ((v a * (X i a - sampleMean X a)) *
                  (v b * (X i b - sampleMean X b))) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
      _ = ∑ a : Fin D, ∑ i : Fin n, ∑ b : Fin D,
              (n : ℝ)⁻¹ *
                ((v a * (X i a - sampleMean X a)) *
                  (v b * (X i b - sampleMean X b))) := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      _ = ∑ i : Fin n, ∑ a : Fin D, ∑ b : Fin D,
              (n : ℝ)⁻¹ *
                ((v a * (X i a - sampleMean X a)) *
                  (v b * (X i b - sampleMean X b))) :=
            Finset.sum_comm
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n, (∑ a : Fin D, v a * (X i a - sampleMean X a)) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
  rw [hsum]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-- Rotating a dataset by `R ∈ O(D)` transforms its sample mean by `R`. -/
theorem sampleMean_rotateDataset {n D : ℕ} (R : Matrix.orthogonalGroup (Fin D) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin D)) :
    sampleMean (rotateDataset R X) = rotateVec R (sampleMean X) := by
  ext j
  simp only [sampleMean_apply, rotateDataset_apply, rotateVec_apply]
  rw [Finset.mul_sum]
  calc
    ∑ i : Fin n, (n : ℝ)⁻¹ * ∑ c : Fin D, X i c * (R : Matrix (Fin D) (Fin D) ℝ) c j
        = ∑ i : Fin n, ∑ c : Fin D,
            ((n : ℝ)⁻¹ * X i c) * (R : Matrix (Fin D) (Fin D) ℝ) c j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          ring
    _ = ∑ c : Fin D, ∑ i : Fin n,
            ((n : ℝ)⁻¹ * X i c) * (R : Matrix (Fin D) (Fin D) ℝ) c j := Finset.sum_comm
    _ = ∑ c : Fin D, ((n : ℝ)⁻¹ * ∑ i : Fin n, X i c) * (R : Matrix (Fin D) (Fin D) ℝ) c j := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]

/-- Rotating a dataset by `R ∈ O(D)` conjugates its empirical covariance matrix to `Rᵀ Σ R`
(`main.tex:321`). -/
theorem sampleCovariance_rotateDataset {n D : ℕ} (R : Matrix.orthogonalGroup (Fin D) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin D)) :
    sampleCovariance (rotateDataset R X) =
      (R : Matrix (Fin D) (Fin D) ℝ)ᵀ * sampleCovariance X *
        (R : Matrix (Fin D) (Fin D) ℝ) := by
  ext a b
  simp only [sampleCovariance_apply, sampleMean_rotateDataset, rotateDataset_apply,
    Matrix.mul_apply, Matrix.transpose_apply]
  have hdiff : ∀ (i : Fin n) (j : Fin D),
      rotateVec R (X i) j - rotateVec R (sampleMean X) j =
        ∑ c : Fin D, (X i c - sampleMean X c) * (R : Matrix (Fin D) (Fin D) ℝ) c j := by
    intro i j
    simp only [rotateVec_apply, ← Finset.sum_sub_distrib, sub_mul]
  simp_rw [hdiff]
  calc
    (n : ℝ)⁻¹ * ∑ i : Fin n,
        (∑ c : Fin D, (X i c - sampleMean X c) * (R : Matrix (Fin D) (Fin D) ℝ) c a) *
          (∑ d : Fin D, (X i d - sampleMean X d) * (R : Matrix (Fin D) (Fin D) ℝ) d b)
        = ∑ i : Fin n, ∑ c : Fin D, ∑ d : Fin D,
            (n : ℝ)⁻¹ * ((X i c - sampleMean X c) * (X i d - sampleMean X d)) *
              (R : Matrix (Fin D) (Fin D) ℝ) c a * (R : Matrix (Fin D) (Fin D) ℝ) d b := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          ring
    _ = ∑ c : Fin D, ∑ i : Fin n, ∑ d : Fin D,
            (n : ℝ)⁻¹ * ((X i c - sampleMean X c) * (X i d - sampleMean X d)) *
              (R : Matrix (Fin D) (Fin D) ℝ) c a * (R : Matrix (Fin D) (Fin D) ℝ) d b :=
          Finset.sum_comm
    _ = ∑ c : Fin D, ∑ d : Fin D, ∑ i : Fin n,
            (n : ℝ)⁻¹ * ((X i c - sampleMean X c) * (X i d - sampleMean X d)) *
              (R : Matrix (Fin D) (Fin D) ℝ) c a * (R : Matrix (Fin D) (Fin D) ℝ) d b := by
          refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm
    _ = ∑ d : Fin D, ∑ c : Fin D, ∑ i : Fin n,
            (n : ℝ)⁻¹ * ((X i c - sampleMean X c) * (X i d - sampleMean X d)) *
              (R : Matrix (Fin D) (Fin D) ℝ) c a * (R : Matrix (Fin D) (Fin D) ℝ) d b :=
          Finset.sum_comm
    _ = ∑ d : Fin D,
          (∑ c : Fin D, (R : Matrix (Fin D) (Fin D) ℝ) c a *
            ((n : ℝ)⁻¹ * ∑ i : Fin n, (X i c - sampleMean X c) * (X i d - sampleMean X d))) *
          (R : Matrix (Fin D) (Fin D) ℝ) d b := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring

/-- `cevCutoff D = D / 5` equals the real floor `⌊0.2 · D⌋` in `main.tex:317`. -/
theorem cevCutoff_eq_floor (D : ℕ) :
    cevCutoff D = ⌊(0.2 : ℝ) * (D : ℝ)⌋₊ := by
  symm
  rw [Nat.floor_eq_iff (by positivity), cevCutoff_eq_div]
  have hmod : 5 * (D / 5) + D % 5 = D := Nat.div_add_mod D 5
  have hlt : D % 5 < 5 := Nat.mod_lt D (by norm_num)
  have hmod_r : (5 : ℝ) * ((D / 5 : ℕ) : ℝ) + ((D % 5 : ℕ) : ℝ) = (D : ℝ) := by
    exact_mod_cast hmod
  have hlt_r : ((D % 5 : ℕ) : ℝ) < 5 := by exact_mod_cast hlt
  have hge_r : (0 : ℝ) ≤ ((D % 5 : ℕ) : ℝ) := Nat.cast_nonneg _
  constructor
  · linarith [hmod_r, hge_r]
  · linarith [hmod_r, hlt_r]

/-- The sum of sorted eigenvalues `eigenvalues₀` equals the matrix trace. -/
theorem sum_eigenvalues₀_eq_trace {D : ℕ} {S : Matrix (Fin D) (Fin D) ℝ} (hS : S.IsHermitian) :
    ∑ j : Fin (Fintype.card (Fin D)), hS.eigenvalues₀ j = S.trace := by
  rw [hS.trace_eq_sum_eigenvalues]
  let e : Fin (Fintype.card (Fin D)) ≃ Fin D := Fintype.equivOfCardEq (Fintype.card_fin _)
  exact Fintype.sum_equiv e (fun j ↦ hS.eigenvalues₀ j) (fun i ↦ hS.eigenvalues i) fun j ↦
    (hS.eigenvalues_apply_equivOfCardEq j).symm

/-- A nonzero positive semidefinite matrix has strictly positive sum of eigenvalues. -/
theorem sum_eigenvalues₀_pos_of_ne_zero {D : ℕ} {S : Matrix (Fin D) (Fin D) ℝ}
    (hS : S.PosSemidef) (hS0 : S ≠ 0) :
    0 < ∑ j : Fin (Fintype.card (Fin D)), hS.isHermitian.eigenvalues₀ j := by
  have hnonneg : 0 ≤ ∑ j : Fin (Fintype.card (Fin D)), hS.isHermitian.eigenvalues₀ j :=
    Finset.sum_nonneg fun j _ ↦ hS.eigenvalues₀_nonneg j
  have hne : ∑ j : Fin (Fintype.card (Fin D)), hS.isHermitian.eigenvalues₀ j ≠ 0 := by
    rw [sum_eigenvalues₀_eq_trace hS.isHermitian]
    exact mt hS.trace_eq_zero_iff.mp hS0
  exact lt_of_le_of_ne hnonneg hne.symm

/-- Cumulative Explained Variance is always nonnegative for a positive semidefinite matrix. -/
theorem cumulativeExplainedVariance_nonneg {D : ℕ} {S : Matrix (Fin D) (Fin D) ℝ}
    (hS : S.PosSemidef) :
    0 ≤ cumulativeExplainedVariance hS := by
  rw [cumulativeExplainedVariance_eq_div]
  exact div_nonneg
    (Finset.sum_nonneg fun i _ ↦ hS.eigenvalues₀_nonneg i)
    (Finset.sum_nonneg fun j _ ↦ hS.eigenvalues₀_nonneg j)

/-- Cumulative Explained Variance is always at most `1` for a positive semidefinite matrix. -/
theorem cumulativeExplainedVariance_le_one {D : ℕ} {S : Matrix (Fin D) (Fin D) ℝ}
    (hS : S.PosSemidef) :
    cumulativeExplainedVariance hS ≤ 1 := by
  rw [cumulativeExplainedVariance_eq_div]
  have hden : 0 ≤ ∑ j : Fin (Fintype.card (Fin D)), hS.isHermitian.eigenvalues₀ j :=
    Finset.sum_nonneg fun j _ ↦ hS.eigenvalues₀_nonneg j
  have hnum_le :
      (∑ i : Fin (Fintype.card (Fin D)) with i.val < cevCutoff D,
        hS.isHermitian.eigenvalues₀ i) ≤
        ∑ j : Fin (Fintype.card (Fin D)), hS.isHermitian.eigenvalues₀ j := by
    refine Finset.sum_le_univ_sum_of_nonneg fun j ↦ hS.eigenvalues₀_nonneg j
  by_cases h0 : ∑ j : Fin (Fintype.card (Fin D)), hS.isHermitian.eigenvalues₀ j = 0
  · simp [h0]
  · exact (div_le_one (lt_of_le_of_ne hden (Ne.symm h0))).mpr hnum_le

/-- Because `eigenvalues₀` are sorted descending, the top `k = ⌊0.2 · D⌋` eigenvalues always
explain at least fraction `k / D` of the total variance (`S ≠ 0`). -/
theorem cevCutoff_div_le_cumulativeExplainedVariance {D : ℕ} {S : Matrix (Fin D) (Fin D) ℝ}
    (hS : S.PosSemidef) (hS0 : S ≠ 0) :
    (cevCutoff D : ℝ) / (D : ℝ) ≤ cumulativeExplainedVariance hS := by
  have hDpos : 0 < D := by
    by_contra hD0
    have hDeq : D = 0 := by omega
    subst hDeq
    apply hS0
    ext i
    exact Fin.elim0 i
  have hden_pos : 0 < ∑ j : Fin (Fintype.card (Fin D)), hS.isHermitian.eigenvalues₀ j :=
    sum_eigenvalues₀_pos_of_ne_zero hS hS0
  rw [cumulativeExplainedVariance_eq_div,
    div_le_div_iff₀ (Nat.cast_pos.mpr hDpos) hden_pos]
  let f := hS.isHermitian.eigenvalues₀
  let A : Finset (Fin (Fintype.card (Fin D))) :=
    Finset.univ.filter fun i ↦ i.val < cevCutoff D
  let B : Finset (Fin (Fintype.card (Fin D))) :=
    Finset.univ.filter fun i ↦ ¬ i.val < cevCutoff D
  have hAB : ∑ j : Fin (Fintype.card (Fin D)), f j = (∑ i ∈ A, f i) + (∑ j ∈ B, f j) := by
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i.val < cevCutoff D) f).symm
  have hcardA : A.card = cevCutoff D := by
    have hk_le : cevCutoff D ≤ Fintype.card (Fin D) := by
      rw [Fintype.card_fin, cevCutoff_eq_div]
      omega
    have hbi : A.card = (Finset.range (cevCutoff D)).card := by
      refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
      · intro i hi
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr hi
      · intro i₁ _ i₂ _ h
        exact Fin.ext h
      · intro m hm
        rw [Finset.mem_range] at hm
        refine ⟨⟨m, lt_of_lt_of_le hm hk_le⟩, ?_, rfl⟩
        simp [A, hm]
    simpa using hbi
  have hcardB : B.card = D - cevCutoff D := by
    have hsumcard := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin (Fintype.card (Fin D))))
      (fun i ↦ i.val < cevCutoff D) (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsumcard
    have htot : (Finset.univ : Finset (Fin (Fintype.card (Fin D)))).card = D := by simp
    change A.card + B.card = (Finset.univ : Finset (Fin (Fintype.card (Fin D)))).card at hsumcard
    omega
  have hcross : (A.card : ℝ) * ∑ j ∈ B, f j ≤ (B.card : ℝ) * ∑ i ∈ A, f i := by
    calc
      (A.card : ℝ) * ∑ j ∈ B, f j
          = ∑ _i ∈ A, ∑ j ∈ B, f j := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ A, ∑ _j ∈ B, f i := by
            refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
            simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi hj
            exact hS.isHermitian.eigenvalues₀_antitone
              (Fin.mk_le_mk.mpr (le_trans (le_of_lt hi) hj))
      _ = (B.card : ℝ) * ∑ i ∈ A, f i := by
            simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have hk_le_D : cevCutoff D ≤ D := by rw [cevCutoff_eq_div]; omega
  have hsub : ((D - cevCutoff D : ℕ) : ℝ) = (D : ℝ) - (cevCutoff D : ℝ) :=
    Nat.cast_sub hk_le_D
  rw [hcardA, hcardB, hsub] at hcross
  rw [hAB]
  change (cevCutoff D : ℝ) * ((∑ i ∈ A, f i) + ∑ j ∈ B, f j) ≤ (∑ i ∈ A, f i) * (D : ℝ)
  linarith

/-- Helper: all sorted eigenvalues of `c • 1` equal `c`. -/
private theorem eigenvalues₀_smul_one {D : ℕ} (c : ℝ)
    (hI : (c • (1 : Matrix (Fin D) (Fin D) ℝ)).IsHermitian)
    (i : Fin (Fintype.card (Fin D))) :
    hI.eigenvalues₀ i = c := by
  have hdiag : c • (1 : Matrix (Fin D) (Fin D) ℝ) = Matrix.diagonal (fun _ : Fin D ↦ c) := by
    ext a b
    by_cases h : a = b <;> simp [h]
  have hchar : (c • (1 : Matrix (Fin D) (Fin D) ℝ)).charpoly =
      ∏ _j : Fin D, (Polynomial.X - Polynomial.C c) := by
    rw [hdiag, Matrix.charpoly_diagonal]
  have hroots : (c • (1 : Matrix (Fin D) (Fin D) ℝ)).charpoly.roots =
      Multiset.replicate D c := by
    rw [hchar, Polynomial.roots_prod]
    · simp [Polynomial.roots_X_sub_C]
    · simp [Polynomial.X_sub_C_ne_zero]
  have hmem : hI.eigenvalues₀ i ∈ Multiset.map (RCLike.ofReal ∘ hI.eigenvalues₀) Finset.univ.val :=
    Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  rw [← hI.roots_charpoly_eq_eigenvalues₀, hroots] at hmem
  exact Multiset.eq_of_mem_replicate hmem

/-- For an isotropic covariance matrix `c • I_D` (`c > 0`, `D > 0`), the Cumulative Explained
Variance equals `⌊0.2 · D⌋ / D`. -/
theorem cumulativeExplainedVariance_smul_one {D : ℕ} (hD : 0 < D) {c : ℝ} (hc : 0 < c)
    (hI : (c • (1 : Matrix (Fin D) (Fin D) ℝ)).PosSemidef) :
    cumulativeExplainedVariance hI = (cevCutoff D : ℝ) / (D : ℝ) := by
  rw [cumulativeExplainedVariance_eq_div]
  have heig : ∀ i, hI.isHermitian.eigenvalues₀ i = c := eigenvalues₀_smul_one c hI.isHermitian
  simp_rw [heig, Finset.sum_const, nsmul_eq_mul]
  have hcardA :
      (Finset.univ.filter fun i : Fin (Fintype.card (Fin D)) ↦ i.val < cevCutoff D).card =
        cevCutoff D := by
    have hk_le : cevCutoff D ≤ Fintype.card (Fin D) := by
      rw [Fintype.card_fin, cevCutoff_eq_div]; omega
    have hbi :
        (Finset.univ.filter fun i : Fin (Fintype.card (Fin D)) ↦ i.val < cevCutoff D).card =
          (Finset.range (cevCutoff D)).card := by
      refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr hi
      · intro i₁ _ i₂ _ h
        exact Fin.ext h
      · intro m hm
        rw [Finset.mem_range] at hm
        refine ⟨⟨m, lt_of_lt_of_le hm hk_le⟩, ?_, rfl⟩
        simp [hm]
    simpa using hbi
  have hcardU : (Finset.univ : Finset (Fin (Fintype.card (Fin D)))).card = D := by simp
  rw [hcardA, hcardU]
  have hcne : c ≠ 0 := ne_of_gt hc
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD)
  field_simp [hcne, hDne]

/-- On an isotropic distribution (`S = c • I_D`, `c > 0`, `D > 0`), CEV is at most `0.2 < 0.85`,
so CRISP bypasses randomized orthogonal rotation (`main.tex:323`). -/
theorem not_shouldRotate_isotropic {D : ℕ} (hD : 0 < D) {c : ℝ} (hc : 0 < c)
    (hI : (c • (1 : Matrix (Fin D) (Fin D) ℝ)).PosSemidef) :
    ¬ shouldRotate hI defaultCevThreshold := by
  rw [shouldRotate_iff, defaultCevThreshold_eq, cumulativeExplainedVariance_smul_one hD hc hI,
    not_lt]
  have hk : (cevCutoff D : ℝ) ≤ (D : ℝ) / 5 := by
    rw [cevCutoff_eq_div]
    have h5 : 5 * (D / 5) ≤ D := Nat.mul_div_le D 5
    have h5r : (5 : ℝ) * ((D / 5 : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast h5
    linarith
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  calc
    (cevCutoff D : ℝ) / (D : ℝ) ≤ ((D : ℝ) / 5) / (D : ℝ) :=
      div_le_div_of_nonneg_right hk (le_of_lt hDpos)
    _ = 1 / 5 := by field_simp [ne_of_gt hDpos]
    _ ≤ 17 / 20 := by norm_num

/-- When variance is concentrated in at most `⌊0.2 · D⌋` principal components
(`S.rank ≤ cevCutoff D`, `S ≠ 0`), CEV equals `1` (`main.tex:321`). -/
theorem cumulativeExplainedVariance_eq_one_of_rank_le {D : ℕ}
    {S : Matrix (Fin D) (Fin D) ℝ} (hS : S.PosSemidef) (hS0 : S ≠ 0)
    (hrank : S.rank ≤ cevCutoff D) :
    cumulativeExplainedVariance hS = 1 := by
  rw [cumulativeExplainedVariance_eq_div]
  have hden_pos : 0 < ∑ j : Fin (Fintype.card (Fin D)), hS.isHermitian.eigenvalues₀ j :=
    sum_eigenvalues₀_pos_of_ne_zero hS hS0
  have hnum_eq :
      (∑ i : Fin (Fintype.card (Fin D)) with i.val < cevCutoff D,
        hS.isHermitian.eigenvalues₀ i) =
        ∑ j : Fin (Fintype.card (Fin D)), hS.isHermitian.eigenvalues₀ j := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact hS.eigenvalues₀_eq_zero_of_rank_le hrank i hi
  rw [hnum_eq, div_self (ne_of_gt hden_pos)]

/-- Low-rank correlated distributions (`S.rank ≤ ⌊0.2 · D⌋`, `S ≠ 0`) always exceed
`τ_CEV = 0.85` and trigger CRISP's variance-redistribution rotation (`main.tex:320-321`). -/
theorem shouldRotate_of_rank_le {D : ℕ}
    {S : Matrix (Fin D) (Fin D) ℝ} (hS : S.PosSemidef) (hS0 : S ≠ 0)
    (hrank : S.rank ≤ cevCutoff D) :
    shouldRotate hS defaultCevThreshold := by
  rw [shouldRotate_iff, defaultCevThreshold_eq,
    cumulativeExplainedVariance_eq_one_of_rank_le hS hS0 hrank]
  norm_num

/-- Orthogonal conjugation preserves positive semidefiniteness of a covariance matrix. -/
theorem posSemidef_conj_orthogonal {D : ℕ} (R : Matrix.orthogonalGroup (Fin D) ℝ)
    {S : Matrix (Fin D) (Fin D) ℝ} (hS : S.PosSemidef) :
    ((R : Matrix (Fin D) (Fin D) ℝ)ᵀ * S * (R : Matrix (Fin D) (Fin D) ℝ)).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS.conjTranspose_mul_mul_same (R : Matrix (Fin D) (Fin D) ℝ)

/-- Orthogonal conjugation `Rᵀ S R` preserves the sorted eigenvalues `eigenvalues₀` and hence
leaves Cumulative Explained Variance and total variance invariant (`main.tex:321`). -/
theorem cumulativeExplainedVariance_conj_orthogonal {D : ℕ}
    (R : Matrix.orthogonalGroup (Fin D) ℝ)
    {S : Matrix (Fin D) (Fin D) ℝ} (hS : S.PosSemidef) :
    cumulativeExplainedVariance (posSemidef_conj_orthogonal R hS) =
      cumulativeExplainedVariance hS := by
  have hS' := posSemidef_conj_orthogonal R hS
  have hchar :
      ((R : Matrix (Fin D) (Fin D) ℝ)ᵀ * S * (R : Matrix (Fin D) (Fin D) ℝ)).charpoly =
        S.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
    have hmul : (R : Matrix (Fin D) (Fin D) ℝ) * (R : Matrix (Fin D) (Fin D) ℝ)ᵀ = 1 := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.mem_unitaryGroup_iff.mp R.property)
    rw [hmul, Matrix.one_mul]
  have heig : hS'.isHermitian.eigenvalues₀ = hS.isHermitian.eigenvalues₀ := by
    rw [← List.ofFn_inj, ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀,
      ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀, hchar]
  simp only [cumulativeExplainedVariance_eq_div, heig]

/-! ### ADSampling Partial Distance and Pruning Safety -/

/-- Partial squared Euclidean distance is nonnegative. -/
theorem partialSqDist_nonneg {D : ℕ} (t : ℕ) (ht : t ≤ D)
    (q x : EuclideanSpace ℝ (Fin D)) :
    0 ≤ partialSqDist t ht q x := by
  rw [partialSqDist_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

/-- Partial squared Euclidean distance is monotone in the prefix length `t`. -/
theorem partialSqDist_mono {D : ℕ} {t₁ t₂ : ℕ} (h₁₂ : t₁ ≤ t₂) (h₂ : t₂ ≤ D)
    (q x : EuclideanSpace ℝ (Fin D)) :
    partialSqDist t₁ (le_trans h₁₂ h₂) q x ≤ partialSqDist t₂ h₂ q x := by
  rw [partialSqDist_eq_sum, partialSqDist_eq_sum]
  have hmap :
      ∑ i : Fin t₁, (q (Fin.castLE (le_trans h₁₂ h₂) i) - x (Fin.castLE (le_trans h₁₂ h₂) i)) ^ 2 =
        ∑ j ∈ (Finset.univ : Finset (Fin t₁)).map
            (Fin.castLEEmb h₁₂),
          (q (Fin.castLE h₂ j) - x (Fin.castLE h₂ j)) ^ 2 := by
    simp [Finset.sum_map]
  rw [hmap]
  exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg _

/-- At full dimensionality `t = D`, `partialSqDist` equals the exact squared Euclidean distance. -/
theorem partialSqDist_full {D : ℕ} (q x : EuclideanSpace ℝ (Fin D)) :
    partialSqDist D le_rfl q x = dist q x ^ 2 := by
  rw [partialSqDist_eq_sum, dist_eq_norm, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Every partial squared distance lower-bounds the full squared Euclidean distance. -/
theorem partialSqDist_le_dist_sq {D : ℕ} (t : ℕ) (ht : t ≤ D)
    (q x : EuclideanSpace ℝ (Fin D)) :
    partialSqDist t ht q x ≤ dist q x ^ 2 := by
  rw [← partialSqDist_full]
  exact partialSqDist_mono ht le_rfl q x

/-- Whenever the ADSampling scaling factor `(t / D) · (1 + ε₀ / √t)² ≥ 1` and `r_k² ≥ 0`,
pruning implies the true squared distance strictly exceeds `r_k²`. -/
theorem adsamplingPrunes_implies_dist_gt_of_factor_ge_one {D t : ℕ} (ht : t ≤ D)
    {eps0 rkSq : ℝ} (hrk : 0 ≤ rkSq)
    (hfac : 1 ≤ ((t : ℝ) / (D : ℝ)) * (1 + eps0 / Real.sqrt (t : ℝ)) ^ 2)
    {q x : EuclideanSpace ℝ (Fin D)}
    (hprune : adsamplingPrunes t ht eps0 rkSq q x) :
    rkSq < dist q x ^ 2 := by
  rw [adsamplingPrunes_iff, adsamplingThreshold_eq] at hprune
  have h1 : rkSq ≤ rkSq * ((t : ℝ) / (D : ℝ)) * (1 + eps0 / Real.sqrt (t : ℝ)) ^ 2 := by
    calc
      rkSq = rkSq * 1 := (mul_one rkSq).symm
      _ ≤ rkSq * (((t : ℝ) / (D : ℝ)) * (1 + eps0 / Real.sqrt (t : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hfac hrk
      _ = rkSq * ((t : ℝ) / (D : ℝ)) * (1 + eps0 / Real.sqrt (t : ℝ)) ^ 2 := by ring
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le hprune (partialSqDist_le_dist_sq t ht q x))

/-- At full dimensionality `t = D > 0` with nonnegative safety margin `ε₀ ≥ 0`, ADSampling
pruning never produces false prunings (`dist q x ^ 2 > r_k²`, `main.tex:291-294`). -/
theorem adsamplingPrunes_full_implies_dist_gt {D : ℕ} (hD : 0 < D)
    {eps0 rkSq : ℝ} (heps : 0 ≤ eps0) (hrk : 0 ≤ rkSq)
    {q x : EuclideanSpace ℝ (Fin D)}
    (hprune : adsamplingPrunes D le_rfl eps0 rkSq q x) :
    rkSq < dist q x ^ 2 := by
  apply adsamplingPrunes_implies_dist_gt_of_factor_ge_one le_rfl hrk _ hprune
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD)
  rw [div_self hDne, one_mul]
  have hge1 : 1 ≤ 1 + eps0 / Real.sqrt (D : ℝ) := by
    have : 0 ≤ eps0 / Real.sqrt (D : ℝ) := div_nonneg heps (Real.sqrt_nonneg _)
    linarith
  nlinarith

/-! ### Binary Quantization Hamming Distance Properties -/

/-- Binary-quantized Hamming distance from a vector to itself is `0`. -/
theorem bqHammingDist_self {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) :
    bqHammingDist x x = 0 := by
  rw [bqHammingDist_eq, hammingDist_self]

/-- Binary-quantized Hamming distance is symmetric. -/
theorem bqHammingDist_comm {D : ℕ} (q x : EuclideanSpace ℝ (Fin D)) :
    bqHammingDist q x = bqHammingDist x q := by
  rw [bqHammingDist_eq, bqHammingDist_eq, hammingDist_comm]

/-- Binary-quantized Hamming distance satisfies the triangle inequality. -/
theorem bqHammingDist_triangle {D : ℕ} (x y z : EuclideanSpace ℝ (Fin D)) :
    bqHammingDist x z ≤ bqHammingDist x y + bqHammingDist y z := by
  rw [bqHammingDist_eq, bqHammingDist_eq, bqHammingDist_eq]
  exact hammingDist_triangle (binaryQuantize x) (binaryQuantize y) (binaryQuantize z)

/-- Binary-quantized Hamming distance is at most the ambient dimension `D`. -/
theorem bqHammingDist_le_dim {D : ℕ} (q x : EuclideanSpace ℝ (Fin D)) :
    bqHammingDist q x ≤ D := by
  rw [bqHammingDist_eq]
  simpa using hammingDist_le_card_fintype (x := binaryQuantize q) (y := binaryQuantize x)

end Papers.arxiv_2603_05180

end
