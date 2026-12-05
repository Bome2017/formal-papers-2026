module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian E. Häggblom, "Gaussian
   Critical-Threshold Instability in Real Phase Retrieval", arXiv:2609.28198,
   https://arxiv.org/abs/2609.28198. Original paper copyright (c) 2026 Christian E. Häggblom,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.GaussianMatrixGram
public import Papers.arxiv_2609_28198.Defs
public import Papers.arxiv_2609_28198.RectHardEdge

import PaperLib.Probability.RandomMatrix.GaussianComparison
import PaperLib.Probability.RandomMatrix.GaussianNormMoments
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2609_28198.Combinatorics
import Papers.arxiv_2609_28198.CriticalThreshold
import Papers.arxiv_2609_28198.SquareHardEdge

/-!
# Overlap Profile Bound and Positive-Probability Gaussian Instability

Formalization of the block-triangular overlap reduction, conditional small-ball estimate,
overlap profile bound, row-norm concentration, and the positive-probability Gaussian instability
theorem for real phase retrieval at the critical measurement threshold.

All results are proved inside `namespace Papers.arxiv_2609_28198` under standard Lean axioms.

## Main declarations

* Lower block-triangular API: `blockLowerTri`, `blockLowerTri_def`, `continuous_blockLowerTri`,
  `measurable_blockLowerTri`, `blockLowerTri_inv`, `spectralNorm_inv_blockLowerTri_sandwich`.
* Overlap profile bounds: `block_inverse_implication`,
  `condBadCompletionProb_eq_integral_blockLowerTri`, `conditional_small_ball`,
  `overlap_profile_bound`.
* Row-norm concentration and positive-probability instability:
  `tendsto_measureReal_maxRowNorm_ge_half_sqrt`, `positive_probability_gaussian_instability`.
-/

public section

open scoped ENNReal InnerProductSpace Matrix Real
open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2609_28198

private lemma measureReal_mono_ae' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {s t : Set α} (h : ∀ᵐ x ∂μ, x ∈ s → x ∈ t) :
    μ.real s ≤ μ.real t :=
  ENNReal.toReal_mono (measure_ne_top μ t) (measure_mono_ae h)

/-! ### 1. Lower Block-Triangular Matrix API -/

section BlockLowerTriangular

/-- Lower block-triangular matrix `[[S, 0], [G₁, G₂]]` of size `(m + s) × (m + s)`. -/
def blockLowerTri {m s : ℕ} (S : Matrix (Fin m) (Fin m) ℝ)
    (G₁ : Matrix (Fin s) (Fin m) ℝ) (G₂ : Matrix (Fin s) (Fin s) ℝ) :
    Matrix (Fin (m + s)) (Fin (m + s)) ℝ :=
  vertStack (horizStack S (0 : Matrix (Fin m) (Fin s) ℝ)) (horizStack G₁ G₂)

/-- Definitional expansion of `blockLowerTri`. -/
theorem blockLowerTri_def {m s : ℕ} (S : Matrix (Fin m) (Fin m) ℝ)
    (G₁ : Matrix (Fin s) (Fin m) ℝ) (G₂ : Matrix (Fin s) (Fin s) ℝ) :
    blockLowerTri S G₁ G₂ =
      vertStack (horizStack S (0 : Matrix (Fin m) (Fin s) ℝ)) (horizStack G₁ G₂) := by
  rfl

/-- Top-left block evaluation of `blockLowerTri`. -/
@[simp] theorem blockLowerTri_castAdd_castAdd {m s : ℕ} (S : Matrix (Fin m) (Fin m) ℝ)
    (G₁ : Matrix (Fin s) (Fin m) ℝ) (G₂ : Matrix (Fin s) (Fin s) ℝ)
    (i j : Fin m) :
    blockLowerTri S G₁ G₂ (Fin.castAdd s i) (Fin.castAdd s j) = S i j := by
  simp [blockLowerTri_def]

/-- Top-right block evaluation of `blockLowerTri`. -/
@[simp] theorem blockLowerTri_castAdd_natAdd {m s : ℕ} (S : Matrix (Fin m) (Fin m) ℝ)
    (G₁ : Matrix (Fin s) (Fin m) ℝ) (G₂ : Matrix (Fin s) (Fin s) ℝ)
    (i : Fin m) (j : Fin s) :
    blockLowerTri S G₁ G₂ (Fin.castAdd s i) (Fin.natAdd m j) = 0 := by
  simp [blockLowerTri_def]

/-- Bottom-left block evaluation of `blockLowerTri`. -/
@[simp] theorem blockLowerTri_natAdd_castAdd {m s : ℕ} (S : Matrix (Fin m) (Fin m) ℝ)
    (G₁ : Matrix (Fin s) (Fin m) ℝ) (G₂ : Matrix (Fin s) (Fin s) ℝ)
    (i : Fin s) (j : Fin m) :
    blockLowerTri S G₁ G₂ (Fin.natAdd m i) (Fin.castAdd s j) = G₁ i j := by
  simp [blockLowerTri_def]

/-- Bottom-right block evaluation of `blockLowerTri`. -/
@[simp] theorem blockLowerTri_natAdd_natAdd {m s : ℕ} (S : Matrix (Fin m) (Fin m) ℝ)
    (G₁ : Matrix (Fin s) (Fin m) ℝ) (G₂ : Matrix (Fin s) (Fin s) ℝ)
    (i j : Fin s) :
    blockLowerTri S G₁ G₂ (Fin.natAdd m i) (Fin.natAdd m j) = G₂ i j := by
  simp [blockLowerTri_def]

/-- `blockLowerTri` is jointly continuous in `(S, G₁, G₂)`. -/
theorem continuous_blockLowerTri {m s : ℕ} :
    Continuous (fun p : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin s) (Fin m) ℝ ×
        Matrix (Fin s) (Fin s) ℝ ↦ blockLowerTri p.1 p.2.1 p.2.2) := by
  have hfun : (fun p : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin s) (Fin m) ℝ ×
        Matrix (Fin s) (Fin s) ℝ ↦ blockLowerTri p.1 p.2.1 p.2.2) =
      (fun q ↦ vertStack q.1 q.2) ∘
        fun p ↦ (horizStack p.1 (0 : Matrix (Fin m) (Fin s) ℝ), horizStack p.2.1 p.2.2) := by
    ext p i j; rfl
  rw [hfun]
  exact continuous_vertStack.comp
    ((continuous_horizStack.comp (continuous_fst.prodMk continuous_const)).prodMk
      (continuous_horizStack.comp continuous_snd))

/-- `blockLowerTri` is jointly measurable in `(S, G₁, G₂)`. -/
theorem measurable_blockLowerTri {m s : ℕ} :
    Measurable (fun p : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin s) (Fin m) ℝ ×
        Matrix (Fin s) (Fin s) ℝ ↦ blockLowerTri p.1 p.2.1 p.2.2) := by
  have hfun : (fun p : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin s) (Fin m) ℝ ×
        Matrix (Fin s) (Fin s) ℝ ↦ blockLowerTri p.1 p.2.1 p.2.2) =
      (fun q ↦ vertStack q.1 q.2) ∘
        fun p ↦ (horizStack p.1 (0 : Matrix (Fin m) (Fin s) ℝ), horizStack p.2.1 p.2.2) := by
    ext p i j; rfl
  rw [hfun]
  exact measurable_vertStack.comp
    ((measurable_horizStack.comp (measurable_fst.prodMk measurable_const)).prodMk
      (measurable_horizStack.comp measurable_snd))

private lemma blockLowerTri_mul {m s : ℕ}
    (S₁ S₂ : Matrix (Fin m) (Fin m) ℝ) (A₁ A₂ : Matrix (Fin s) (Fin m) ℝ)
    (B₁ B₂ : Matrix (Fin s) (Fin s) ℝ) :
    blockLowerTri S₁ A₁ B₁ * blockLowerTri S₂ A₂ B₂ =
      blockLowerTri (S₁ * S₂) (A₁ * S₂ + B₁ * A₂) (B₁ * B₂) := by
  ext i j
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_add]

private lemma blockLowerTri_one {m s : ℕ} :
    blockLowerTri (1 : Matrix (Fin m) (Fin m) ℝ) 0 (1 : Matrix (Fin s) (Fin s) ℝ) = 1 := by
  ext i j
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
  · simp [Matrix.one_apply, Fin.castAdd_inj]
  · have hne : Fin.castAdd s i₁ ≠ Fin.natAdd m j₂ := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv; omega
    simp [hne]
  · have hne : Fin.natAdd m i₂ ≠ Fin.castAdd s j₁ := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv; omega
    simp [hne]
  · simp [Matrix.one_apply, Fin.natAdd_inj]

/-- Block inverse formula for an invertible lower block-triangular matrix. -/
theorem blockLowerTri_inv {m s : ℕ} (S : Matrix (Fin m) (Fin m) ℝ)
    (G₁ : Matrix (Fin s) (Fin m) ℝ) (G₂ : Matrix (Fin s) (Fin s) ℝ)
    (hS : IsUnit S.det) (hG₂ : IsUnit G₂.det) :
    IsUnit (blockLowerTri S G₁ G₂).det ∧
      (blockLowerTri S G₁ G₂)⁻¹ = blockLowerTri S⁻¹ (-(G₂⁻¹ * G₁ * S⁻¹)) G₂⁻¹ := by
  set L := blockLowerTri S G₁ G₂
  set R := blockLowerTri S⁻¹ (-(G₂⁻¹ * G₁ * S⁻¹)) G₂⁻¹
  have hmul : L * R = 1 := by
    rw [blockLowerTri_mul, Matrix.mul_nonsing_inv S hS, Matrix.mul_nonsing_inv G₂ hG₂]
    have hbot : G₁ * S⁻¹ + G₂ * (-(G₂⁻¹ * G₁ * S⁻¹)) = 0 := by
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv G₂ hG₂, Matrix.one_mul, add_neg_cancel]
    rw [hbot, blockLowerTri_one]
  have hL : IsUnit L.det := by
    have hdet : L.det * R.det = 1 := by rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (by rw [hdet]; exact one_ne_zero))
  refine ⟨hL, ?_⟩
  calc L⁻¹ = L⁻¹ * (L * R) := by rw [hmul, Matrix.mul_one]
    _ = (L⁻¹ * L) * R := (Matrix.mul_assoc _ _ _).symm
    _ = R := by rw [Matrix.nonsing_inv_mul L hL, Matrix.one_mul]

private lemma norm_vertStack_toEuclideanLin_sq {m₁ m₂ n : ℕ}
    (A : Matrix (Fin m₁) (Fin n) ℝ) (B : Matrix (Fin m₂) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖(vertStack A B).toEuclideanLin x‖ ^ 2 =
      ‖A.toEuclideanLin x‖ ^ 2 + ‖B.toEuclideanLin x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoord : ((vertStack A B).toEuclideanLin x).ofLp (Fin.castAdd m₂ i) =
        (A.toEuclideanLin x).ofLp i := by
      change ((vertStack A B) *ᵥ x.ofLp) (Fin.castAdd m₂ i) = (A *ᵥ x.ofLp) i
      simp [Matrix.mulVec, dotProduct]
    simp [hcoord]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoord : ((vertStack A B).toEuclideanLin x).ofLp (Fin.natAdd m₁ i) =
        (B.toEuclideanLin x).ofLp i := by
      change ((vertStack A B) *ᵥ x.ofLp) (Fin.natAdd m₁ i) = (B *ᵥ x.ofLp) i
      simp [Matrix.mulVec, dotProduct]
    simp [hcoord]

private lemma spectralNorm_le_vertStack_bot {m₁ m₂ n : ℕ}
    (A : Matrix (Fin m₁) (Fin n) ℝ) (B : Matrix (Fin m₂) (Fin n) ℝ) :
    Matrix.spectralNorm B ≤ Matrix.spectralNorm (vertStack A B) := by
  rw [Matrix.spectralNorm_le_iff (Matrix.spectralNorm_nonneg _)]
  intro x
  have hle : ‖B.toEuclideanLin x‖ ≤ ‖(vertStack A B).toEuclideanLin x‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [norm_vertStack_toEuclideanLin_sq]; nlinarith [sq_nonneg ‖A.toEuclideanLin x‖]
  exact hle.trans (Matrix.norm_toEuclideanLin_le_spectralNorm (vertStack A B) x)

private lemma spectralNorm_vertStack_le {m₁ m₂ n : ℕ}
    (A : Matrix (Fin m₁) (Fin n) ℝ) (B : Matrix (Fin m₂) (Fin n) ℝ) :
    Matrix.spectralNorm (vertStack A B) ≤ Matrix.spectralNorm A + Matrix.spectralNorm B := by
  rw [Matrix.spectralNorm_le_iff
    (add_nonneg (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg _))]
  intro x
  have hle : ‖(vertStack A B).toEuclideanLin x‖ ≤
      ‖A.toEuclideanLin x‖ + ‖B.toEuclideanLin x‖ :=
    (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp <| by
      rw [norm_vertStack_toEuclideanLin_sq]
      nlinarith [norm_nonneg (A.toEuclideanLin x), norm_nonneg (B.toEuclideanLin x)]
  calc ‖(vertStack A B).toEuclideanLin x‖
      ≤ ‖A.toEuclideanLin x‖ + ‖B.toEuclideanLin x‖ := hle
    _ ≤ Matrix.spectralNorm A * ‖x‖ + Matrix.spectralNorm B * ‖x‖ :=
        add_le_add (Matrix.norm_toEuclideanLin_le_spectralNorm A x)
          (Matrix.norm_toEuclideanLin_le_spectralNorm B x)
    _ = (Matrix.spectralNorm A + Matrix.spectralNorm B) * ‖x‖ := (add_mul _ _ _).symm

private lemma mul_horizStack_eq {s m n₁ n₂ : ℕ} (M : Matrix (Fin s) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n₁) ℝ) (B : Matrix (Fin m) (Fin n₂) ℝ) :
    M * horizStack A B = horizStack (M * A) (M * B) := by
  ext i j
  refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j <;> simp [Matrix.mul_apply]

/-- Two-sided spectral-norm sandwich for the inverse of a lower block-triangular matrix:
`‖G₂⁻¹ K‖₂ ≤ ‖L⁻¹‖₂ ≤ ‖G₂⁻¹ K‖₂ + ‖S⁻¹‖₂` where `K = (-G₁ S⁻¹, I_s)`. -/
theorem spectralNorm_inv_blockLowerTri_sandwich {m s : ℕ}
    (S : Matrix (Fin m) (Fin m) ℝ) (G₁ : Matrix (Fin s) (Fin m) ℝ)
    (G₂ : Matrix (Fin s) (Fin s) ℝ) (hS : IsUnit S.det) (hG₂ : IsUnit G₂.det) :
    let L := blockLowerTri S G₁ G₂
    let K := horizStack (-(G₁ * S⁻¹)) (1 : Matrix (Fin s) (Fin s) ℝ)
    Matrix.spectralNorm (G₂⁻¹ * K) ≤ Matrix.spectralNorm L⁻¹ ∧
      Matrix.spectralNorm L⁻¹ ≤ Matrix.spectralNorm (G₂⁻¹ * K) + Matrix.spectralNorm S⁻¹ := by
  dsimp only
  set L := blockLowerTri S G₁ G₂
  set K := horizStack (-(G₁ * S⁻¹)) (1 : Matrix (Fin s) (Fin s) ℝ)
  have hK : G₂⁻¹ * K = horizStack (-(G₂⁻¹ * G₁ * S⁻¹)) G₂⁻¹ := by
    rw [mul_horizStack_eq, Matrix.mul_neg, Matrix.mul_assoc, Matrix.mul_one]
  have hLinv : L⁻¹ = vertStack (horizStack S⁻¹ (0 : Matrix (Fin m) (Fin s) ℝ)) (G₂⁻¹ * K) := by
    rw [(blockLowerTri_inv S G₁ G₂ hS hG₂).2, blockLowerTri_def, hK]
  refine ⟨by rw [hLinv]; exact spectralNorm_le_vertStack_bot _ _, ?_⟩
  rw [hLinv]
  have htop : Matrix.spectralNorm (horizStack S⁻¹ (0 : Matrix (Fin m) (Fin s) ℝ)) ≤
      Matrix.spectralNorm S⁻¹ := by
    have h := spectralNorm_horizStack_le S⁻¹ (0 : Matrix (Fin m) (Fin s) ℝ)
    rwa [Matrix.spectralNorm_zero, add_zero] at h
  linarith [spectralNorm_vertStack_le (horizStack S⁻¹ (0 : Matrix (Fin m) (Fin s) ℝ)) (G₂⁻¹ * K)]

private lemma sigmaMin_pos_of_isUnit_det {m : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A.det) :
    0 < sigmaMin A := by
  refine (sigmaMin_pos_iff hm A).mpr ?_
  have hmul : A.mulVecLin.comp A⁻¹.mulVecLin = LinearMap.id := by
    rw [← Matrix.mulVecLin_mul, Matrix.mul_nonsing_inv A hA, Matrix.mulVecLin_one]
  have hsurj : Function.Surjective A.mulVecLin :=
    Function.RightInverse.surjective (fun x ↦ congrArg (fun f : _ →ₗ[ℝ] _ ↦ f x) hmul)
  rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top]
  simp

private lemma spectralNorm_one_le {s : ℕ} :
    Matrix.spectralNorm (1 : Matrix (Fin s) (Fin s) ℝ) ≤ 1 := by
  rw [Matrix.spectralNorm_le_iff zero_le_one]
  intro x
  have hx : (1 : Matrix (Fin s) (Fin s) ℝ).toEuclideanLin x = x := by
    ext i; change ((1 : Matrix (Fin s) (Fin s) ℝ) *ᵥ x.ofLp) i = x.ofLp i; simp
  rw [hx, one_mul]

/-- Block inverse implication: if `L = [[S, 0], [G₁, G₂]]` has `σ_min(L) ≤ ε` and `σ_min(S) > 2ε`,
then `σ_min(G₂) ≤ 2ε (1 + ‖G₁‖₂ / σ_min(S))`. -/
theorem block_inverse_implication {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s)
    (S : Matrix (Fin m) (Fin m) ℝ) (G₁ : Matrix (Fin s) (Fin m) ℝ)
    (G₂ : Matrix (Fin s) (Fin s) ℝ) (hS : IsUnit S.det) (hG₂ : IsUnit G₂.det)
    {ε : ℝ} (hε : 0 < ε) (hL : sigmaMin (blockLowerTri S G₁ G₂) ≤ ε)
    (hμ : 2 * ε < sigmaMin S) :
    sigmaMin G₂ ≤ 2 * ε * (1 + Matrix.spectralNorm G₁ / sigmaMin S) := by
  set L := blockLowerTri S G₁ G₂
  set K := horizStack (-(G₁ * S⁻¹)) (1 : Matrix (Fin s) (Fin s) ℝ)
  have hL_unit : IsUnit L.det := (blockLowerTri_inv S G₁ G₂ hS hG₂).1
  have hms : 1 ≤ m + s := by omega
  have hL_pos : 0 < sigmaMin L := sigmaMin_pos_of_isUnit_det hms hL_unit
  have hG₂_pos : 0 < sigmaMin G₂ := sigmaMin_pos_of_isUnit_det hs hG₂
  have hLinv := spectralNorm_inv_eq_inv_sigmaMin hms hL_unit
  have hSinv := spectralNorm_inv_eq_inv_sigmaMin hm hS
  have hG₂inv := spectralNorm_inv_eq_inv_sigmaMin hs hG₂
  have hK_le : Matrix.spectralNorm K ≤ 1 + Matrix.spectralNorm G₁ / sigmaMin S := by
    calc Matrix.spectralNorm K
        ≤ Matrix.spectralNorm (-(G₁ * S⁻¹)) +
            Matrix.spectralNorm (1 : Matrix (Fin s) (Fin s) ℝ) := spectralNorm_horizStack_le _ _
      _ = Matrix.spectralNorm (G₁ * S⁻¹) +
            Matrix.spectralNorm (1 : Matrix (Fin s) (Fin s) ℝ) := by rw [Matrix.spectralNorm_neg]
      _ ≤ Matrix.spectralNorm G₁ * Matrix.spectralNorm S⁻¹ + 1 :=
          add_le_add (Matrix.spectralNorm_mul_le G₁ S⁻¹) spectralNorm_one_le
      _ = 1 + Matrix.spectralNorm G₁ / sigmaMin S := by
          rw [hSinv, div_eq_mul_inv, add_comm]
  have hsnd := (spectralNorm_inv_blockLowerTri_sandwich S G₁ G₂ hS hG₂).2
  rw [hLinv, hSinv] at hsnd
  have hmul : Matrix.spectralNorm (G₂⁻¹ * K) ≤
      (sigmaMin G₂)⁻¹ * (1 + Matrix.spectralNorm G₁ / sigmaMin S) :=
    (Matrix.spectralNorm_mul_le G₂⁻¹ K).trans <| by
      rw [hG₂inv]; exact mul_le_mul_of_nonneg_left hK_le (inv_nonneg.mpr hG₂_pos.le)
  have hinvL : ε⁻¹ ≤ (sigmaMin L)⁻¹ := inv_anti₀ hL_pos hL
  have hinvS : (sigmaMin S)⁻¹ < (2 * ε)⁻¹ := inv_strictAnti₀ (by positivity) hμ
  have hdiff : ε⁻¹ - (2 * ε)⁻¹ = (2 * ε)⁻¹ := by field_simp [hε.ne']; ring
  have hhalf : (2 * ε)⁻¹ ≤ (sigmaMin G₂)⁻¹ * (1 + Matrix.spectralNorm G₁ / sigmaMin S) := by
    linarith
  have hres := mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ 2 * ε * sigmaMin G₂)
  have hlhs : 2 * ε * sigmaMin G₂ * (2 * ε)⁻¹ = sigmaMin G₂ := by field_simp [hε.ne']
  have hrhs : 2 * ε * sigmaMin G₂ *
      ((sigmaMin G₂)⁻¹ * (1 + Matrix.spectralNorm G₁ / sigmaMin S)) =
      2 * ε * (1 + Matrix.spectralNorm G₁ / sigmaMin S) := by field_simp [hG₂_pos.ne']
  linarith

private lemma norm_toEuclideanLin_ortho {m n : ℕ} {Q : Matrix (Fin m) (Fin n) ℝ}
    (hQ : Qᵀ * Q = 1) (x : EuclideanSpace ℝ (Fin n)) :
    ‖Q.toEuclideanLin x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hinner := inner_gram_eq_norm_sq Q x
  rw [hQ] at hinner
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x := by
    ext i; change ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp) i = x.ofLp i; simp
  rw [h1, real_inner_self_eq_norm_sq] at hinner
  exact hinner.symm

private lemma sigmaMin_mul_right_ortho {ι : Type*} [Fintype ι] {M M' : ℕ}
    (hM : 1 ≤ M) (hM' : 1 ≤ M') (B : Matrix ι (Fin M) ℝ) (Q : Matrix (Fin M) (Fin M') ℝ)
    (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1) :
    sigmaMin (B * Q) = sigmaMin B := by
  have hmul : ∀ (A : Matrix ι (Fin M) ℝ) (R : Matrix (Fin M) (Fin M') ℝ)
      (x : EuclideanSpace ℝ (Fin M')),
      (A * R).toEuclideanLin x = A.toEuclideanLin (R.toEuclideanLin x) := fun A R x ↦ by
    ext i; change ((A * R) *ᵥ x.ofLp) i = (A *ᵥ (R *ᵥ x.ofLp)) i; rw [Matrix.mulVec_mulVec]
  refine le_antisymm ?_ ?_
  · obtain ⟨y, hy, hBy⟩ := exists_unit_norm_apply_eq_sigmaMin hM B
    let x : EuclideanSpace ℝ (Fin M') := Qᵀ.toEuclideanLin y
    have hx : ‖x‖ = 1 := by
      rw [norm_toEuclideanLin_ortho (by simpa using hQQt) y, hy]
    have hQx : Q.toEuclideanLin x = y := by
      ext i; change (Q *ᵥ (Qᵀ *ᵥ y.ofLp)) i = y.ofLp i
      rw [Matrix.mulVec_mulVec, hQQt, Matrix.one_mulVec]
    calc sigmaMin (B * Q)
        ≤ ‖(B * Q).toEuclideanLin x‖ := sigmaMin_le_norm_apply_of_norm_eq_one (B * Q) hx
      _ = ‖B.toEuclideanLin (Q.toEuclideanLin x)‖ := by rw [hmul]
      _ = sigmaMin B := by rw [hQx, hBy]
  · obtain ⟨x, hx, hBQx⟩ := exists_unit_norm_apply_eq_sigmaMin hM' (B * Q)
    let y : EuclideanSpace ℝ (Fin M) := Q.toEuclideanLin x
    have hy : ‖y‖ = 1 := by rw [norm_toEuclideanLin_ortho hQtQ x, hx]
    calc sigmaMin B
        ≤ ‖B.toEuclideanLin y‖ := sigmaMin_le_norm_apply_of_norm_eq_one B hy
      _ = ‖(B * Q).toEuclideanLin x‖ := by rw [hmul]
      _ = sigmaMin (B * Q) := hBQx

private lemma measurePreserving_splitCols_stdGaussianMatrix (s m₁ m₂ : ℕ) :
    MeasurePreserving
      (fun H : Matrix (Fin s) (Fin (m₁ + m₂)) ℝ ↦
        (H.submatrix id (Fin.castAdd m₂), H.submatrix id (Fin.natAdd m₁)))
      (stdGaussianMatrix s (m₁ + m₂))
      ((stdGaussianMatrix s m₁).prod (stdGaussianMatrix s m₂)) := by
  have htr : ∀ a b : ℕ, MeasurePreserving (Matrix.transpose (m := Fin a) (n := Fin b) (α := ℝ))
      (stdGaussianMatrix a b) (stdGaussianMatrix b a) := fun a b ↦
    ⟨Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
        (measurable_pi_apply i).comp (measurable_pi_apply j),
      map_transpose_stdGaussianMatrix a b⟩
  exact ((htr m₁ s).prod (htr m₂ s)).comp
    ((measurePreserving_splitRows_stdGaussianMatrix m₁ m₂ s).comp (htr s (m₁ + m₂)))

/-- Row-conditioning block-triangular identity: conditioning on a full-row-rank shared block `C`
rotates `[C; G]` to `[[S, 0], [G₁, G₂]]` with `S = rowOrthoLeft h C` and independent standard
Gaussian blocks `G₁` and `G₂`. -/
theorem condBadCompletionProb_eq_integral_blockLowerTri {M s : ℕ} (hs : 1 ≤ s) (hsM : s ≤ M - 1)
    (C : Matrix (Fin (M - s)) (Fin M) ℝ) (hC : (C * Cᵀ).PosDef) (t : ℝ) :
    let h : M - s ≤ M := Nat.sub_le M s
    let S := ProbabilityTheory.rowOrthoLeft h C
    condBadCompletionProb (M := M) (s := s) C t =
      ∫ G₁, (TauCeti.Probability.stdGaussianMatrix s s).real
        {G₂ | sigmaMin (blockLowerTri S G₁ G₂) ≤ t / Real.sqrt (M : ℝ)}
        ∂(TauCeti.Probability.stdGaussianMatrix s (M - s)) := by
  dsimp only
  have h : M - s ≤ M := Nat.sub_le M s
  have hms : M - s + s = M := Nat.sub_add_cancel (by omega : s ≤ M)
  have hM1 : 1 ≤ M := by omega
  have hms1 : 1 ≤ M - s + s := by omega
  let Q : Matrix (Fin M) (Fin M) ℝ := rowOrthoFactor h C
  let S : Matrix (Fin (M - s)) (Fin (M - s)) ℝ := rowOrthoLeft h C
  have hQtQ : Qᵀ * Q = 1 := rowOrthoFactor_mem_orthogonalGroup h C
  have hQQt : Q * Qᵀ = 1 := by
    have hdet : Qᵀ.det * Q.det = 1 := by rw [← Matrix.det_mul, hQtQ, Matrix.det_one]
    have hQu : IsUnit Q.det :=
      isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul (by rw [hdet]; exact one_ne_zero))
    have hQt_eq : Qᵀ = Q⁻¹ := by
      calc Qᵀ = Qᵀ * (Q * Q⁻¹) := by rw [Matrix.mul_nonsing_inv Q hQu, Matrix.mul_one]
        _ = (Qᵀ * Q) * Q⁻¹ := (Matrix.mul_assoc _ _ _).symm
        _ = Q⁻¹ := by rw [hQtQ, Matrix.one_mul]
    rw [hQt_eq, Matrix.mul_nonsing_inv Q hQu]
  let e : Fin (M - s + s) ≃ Fin M := finCongr hms
  let Q' : Matrix (Fin M) (Fin (M - s + s)) ℝ := Q.submatrix id e
  have hQ'tQ' : Q'ᵀ * Q' = 1 := by
    ext i j
    have hmul : (Q'ᵀ * Q') i j = (Qᵀ * Q) (e i) (e j) := by simp [Q', Matrix.mul_apply]
    rw [hmul, hQtQ, Matrix.one_apply, Matrix.one_apply]; simp
  have hQ'Q't : Q' * Q'ᵀ = 1 := by
    ext i j
    have hmul : (Q' * Q'ᵀ) i j = (Q * Qᵀ) i j := by
      simp only [Q', Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
      exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
    rw [hmul, hQQt]
  let φ : Matrix (Fin s) (Fin M) ℝ →
      Matrix (Fin s) (Fin (M - s)) ℝ × Matrix (Fin s) (Fin s) ℝ :=
    fun G ↦ ((G * Q').submatrix id (Fin.castAdd s), (G * Q').submatrix id (Fin.natAdd (M - s)))
  have hmp : MeasurePreserving φ (stdGaussianMatrix s M)
      ((stdGaussianMatrix s (M - s)).prod (stdGaussianMatrix s s)) :=
    (measurePreserving_splitCols_stdGaussianMatrix s (M - s) s).comp
      (measurePreserving_mul_right_stdGaussianMatrix (m := s) hQ'tQ')
  have hblock : ∀ G : Matrix (Fin s) (Fin M) ℝ,
      vertStack C G * Q' = blockLowerTri S (φ G).1 (φ G).2 := by
    intro G
    ext i j
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · have htop : (vertStack C G * Q') (Fin.castAdd s i₁) j = (C * Q) i₁ (e j) := by
        simp [Q', Matrix.mul_apply]
      rw [htop, mul_rowOrthoFactor_eq_block h hC i₁ (e j)]
      refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
      · split_ifs with hlt
        · rw [blockLowerTri_castAdd_castAdd]; congr 1
        · exfalso; exact hlt (by simp [e])
      · split_ifs with hlt
        · exfalso; simp [e] at hlt
        · rw [blockLowerTri_castAdd_natAdd]
    · have hbot : (vertStack C G * Q') (Fin.natAdd (M - s) i₂) j = (G * Q') i₂ j := by
        simp [Matrix.mul_apply]
      rw [hbot]
      refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j <;> simp [φ]
  let E : Set (Matrix (Fin s) (Fin (M - s)) ℝ × Matrix (Fin s) (Fin s) ℝ) :=
    {p | sigmaMin (blockLowerTri S p.1 p.2) ≤ t / Real.sqrt (M : ℝ)}
  have hE : MeasurableSet E :=
    measurableSet_le
      (measurable_sigmaMin.comp
        (measurable_blockLowerTri.comp (measurable_const.prodMk measurable_id)))
      measurable_const
  have hpre : {G : Matrix (Fin s) (Fin M) ℝ |
      sigmaMin (vertStack C G) ≤ t / Real.sqrt (M : ℝ)} = φ ⁻¹' E := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, E]
    rw [← sigmaMin_mul_right_ortho hM1 hms1 (vertStack C G) Q' hQ'tQ' hQ'Q't, hblock G]
  rw [condBadCompletionProb_def, hpre, Measure.real_def,
    hmp.measure_preimage hE.nullMeasurableSet, Measure.prod_apply hE]
  rw [← integral_toReal (measurable_measure_prodMk_left hE).aemeasurable
    (Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _)]
  rfl

end BlockLowerTriangular

/-! ### 2. Conditional Small-Ball and Overlap Profile Bounds -/

section OverlapProfile

private lemma min_one_add_sq_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (min 1 (x + y)) ^ 2 ≤ 2 * x ^ 2 + 2 * min 1 (y ^ 2) := by
  have hmin_nn : 0 ≤ min 1 (x + y) := le_min zero_le_one (by linarith)
  by_cases hy1 : 1 ≤ y
  · rw [min_eq_left (by nlinarith : 1 ≤ y ^ 2)]
    nlinarith [min_le_left (1 : ℝ) (x + y), sq_nonneg x]
  · push Not at hy1
    rw [min_eq_right (by nlinarith : y ^ 2 ≤ 1)]
    nlinarith [min_le_right (1 : ℝ) (x + y), sq_nonneg (x - y)]

/-- Conditional small-ball estimate: there is an absolute constant `C > 0` such that for every
full-row-rank shared block `Cmat ∈ ℝ^{(M - s) × M}` (`1 ≤ s ≤ M - 1`) and `t > 0`,
`q_{Cmat}(t) ≤ C min(1, t √(s / M) (1 + √M / μ_s(Cmat)))`. -/
theorem conditional_small_ball :
    ∃ C > 0, ∀ M s : ℕ, 1 ≤ s → s ≤ M - 1 →
      ∀ Cmat : Matrix (Fin (M - s)) (Fin M) ℝ, (Cmat * Cmatᵀ).PosDef →
      ∀ t : ℝ, 0 < t →
        condBadCompletionProb (M := M) (s := s) Cmat t ≤
          C * min 1 (t * Real.sqrt ((s : ℝ) / (M : ℝ)) *
            (1 + Real.sqrt (M : ℝ) / muRect (M := M) (s := s) Cmat)) := by
  obtain ⟨Cnorm, hCnorm, hnorm⟩ := integral_spectralNorm_rpow_stdGaussianMatrix_le zero_lt_one
  let C : ℝ := 2 * max 1 (2 * Cnorm)
  have hC_ge_two : 2 ≤ C := by linarith [le_max_left (1 : ℝ) (2 * Cnorm)]
  refine ⟨C, by linarith, fun M s hs hsM Cmat hC t ht ↦ ?_⟩
  have hm1 : 1 ≤ M - s := by omega
  have hsub : M - s ≤ M := Nat.sub_le M s
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hsqM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
  have hsqs_pos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hs_pos
  have hsqM_ge1 : 1 ≤ Real.sqrt (M : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ M))
  have hsqs_ge1 : 1 ≤ Real.sqrt (s : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hs)
  set S := rowOrthoLeft hsub Cmat
  set μ := muRect (M := M) (s := s) Cmat
  set ε := t / Real.sqrt (M : ℝ)
  have hε_pos : 0 < ε := div_pos ht hsqM_pos
  have hS_unit : IsUnit S.det := rowOrthoLeft_isUnit_det hsub hC
  have hσS : sigmaMin S = μ := sigmaMin_rowOrthoLeft_eq_muRect hsub hC
  have hμ_pos : 0 < μ := by rw [← hσS]; exact sigmaMin_pos_of_isUnit_det hm1 hS_unit
  set U := t * Real.sqrt ((s : ℝ) / (M : ℝ)) * (1 + Real.sqrt (M : ℝ) / μ)
  have hU_eq : U = ε * Real.sqrt (s : ℝ) * (1 + Real.sqrt (M : ℝ) / μ) := by
    dsimp [U, ε]; rw [Real.sqrt_div (Nat.cast_nonneg s)]; ring
  by_cases hμ_small : μ ≤ 2 * ε
  · have hhalf_le_U : (1 / 2 : ℝ) ≤ U := by
      have h2 : Real.sqrt (M : ℝ) / 2 ≤ ε * (Real.sqrt (M : ℝ) / μ) := by
        rw [mul_div_assoc', le_div_iff₀ hμ_pos]
        have := mul_le_mul_of_nonneg_left hμ_small hsqM_pos.le
        linarith
      have h3 : ε * (Real.sqrt (M : ℝ) / μ) ≤
          ε * Real.sqrt (s : ℝ) * (Real.sqrt (M : ℝ) / μ) := by
        have h := mul_le_mul_of_nonneg_right hsqs_ge1
          (by positivity : 0 ≤ ε * (Real.sqrt (M : ℝ) / μ))
        linarith
      have h4 : ε * Real.sqrt (s : ℝ) * (Real.sqrt (M : ℝ) / μ) ≤ U := by
        rw [hU_eq]; nlinarith [mul_pos hε_pos hsqs_pos]
      linarith
    have hmin_ge : (1 / 2 : ℝ) ≤ min 1 U := le_min (by norm_num) hhalf_le_U
    calc condBadCompletionProb (M := M) (s := s) Cmat t
        ≤ 1 := condBadCompletionProb_le_one Cmat t
      _ ≤ C * min 1 U := by nlinarith
  · push Not at hμ_small
    rw [mul_min_of_nonneg _ _ (by linarith : 0 ≤ C)]
    refine le_min ((condBadCompletionProb_le_one Cmat t).trans (by linarith)) ?_
    rw [condBadCompletionProb_eq_integral_blockLowerTri hs hsM Cmat hC t]
    let μG₁ := stdGaussianMatrix s (M - s)
    let f : Matrix (Fin s) (Fin (M - s)) ℝ → ℝ := fun G₁ ↦
      (stdGaussianMatrix s s).real {G₂ | sigmaMin (blockLowerTri S G₁ G₂) ≤ ε}
    let g : Matrix (Fin s) (Fin (M - s)) ℝ → ℝ := fun G₁ ↦
      2 * ε * Real.sqrt (s : ℝ) * (1 + Matrix.spectralNorm G₁ / μ)
    have hf_meas : Measurable f :=
      ENNReal.measurable_toReal.comp <| measurable_measure_prodMk_left <|
        measurableSet_le
          (measurable_sigmaMin.comp
            (measurable_blockLowerTri.comp (measurable_const.prodMk measurable_id)))
          measurable_const
    have hf_int : Integrable f μG₁ :=
      Integrable.of_bound hf_meas.aestronglyMeasurable 1 <|
        Filter.Eventually.of_forall fun G₁ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, Measure.real_def]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    have hnorm_int : Integrable (fun G₁ : Matrix (Fin s) (Fin (M - s)) ℝ ↦
        Matrix.spectralNorm G₁) μG₁ :=
      (integrable_spectralNorm_rpow_stdGaussianMatrix s (M - s) zero_lt_one).congr
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_one _)
    have hg_int : Integrable g μG₁ :=
      ((integrable_const (1 : ℝ)).add (hnorm_int.div_const μ)).const_mul _
    have hfg : ∀ G₁ : Matrix (Fin s) (Fin (M - s)) ℝ, f G₁ ≤ g G₁ := fun G₁ ↦ by
      have hae : ∀ᵐ G₂ ∂(stdGaussianMatrix s s),
          G₂ ∈ {G₂ | sigmaMin (blockLowerTri S G₁ G₂) ≤ ε} →
          G₂ ∈ {G₂ | sigmaMin G₂ ≤ 2 * ε * (1 + Matrix.spectralNorm G₁ / μ)} := by
        filter_upwards [ae_isUnit_det_stdGaussianMatrix s] with G₂ hG₂ hle
        rw [← hσS]
        exact block_inverse_implication hm1 hs S G₁ G₂ hS_unit hG₂ hε_pos hle (by rwa [hσS])
      have hr_nn : 0 ≤ 2 * ε * (1 + Matrix.spectralNorm G₁ / μ) := by
        have := Matrix.spectralNorm_nonneg G₁; positivity
      calc f G₁
          ≤ (stdGaussianMatrix s s).real
              {G₂ | sigmaMin G₂ ≤ 2 * ε * (1 + Matrix.spectralNorm G₁ / μ)} :=
            measureReal_mono_ae' hae
        _ ≤ gammaCoeff s * (2 * ε * (1 + Matrix.spectralNorm G₁ / μ)) :=
            square_hard_edge_upper hs hr_nn
        _ ≤ Real.sqrt (s : ℝ) * (2 * ε * (1 + Matrix.spectralNorm G₁ / μ)) :=
            mul_le_mul_of_nonneg_right (gammaCoeff_le_sqrt s) hr_nn
        _ = g G₁ := by dsimp [g]; ring
    have hnorm_bd : ∫ G₁, Matrix.spectralNorm G₁ ∂μG₁ ≤ 2 * Cnorm * Real.sqrt (M : ℝ) := by
      have h1 := hnorm s (M - s) (by omega)
      have heq : (∫ G₁, Matrix.spectralNorm G₁ ^ (1 : ℝ) ∂μG₁) =
          ∫ G₁, Matrix.spectralNorm G₁ ∂μG₁ :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ Real.rpow_one _)
      rw [heq, Real.rpow_one] at h1
      have hle_s := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : s ≤ M) : (s : ℝ) ≤ (M : ℝ))
      have hle_m := Real.sqrt_le_sqrt (by exact_mod_cast hsub : ((M - s : ℕ) : ℝ) ≤ (M : ℝ))
      nlinarith
    have hg_eval : ∫ G₁, g G₁ ∂μG₁ =
        2 * ε * Real.sqrt (s : ℝ) * (1 + (∫ G₁, Matrix.spectralNorm G₁ ∂μG₁) / μ) := by
      dsimp [g]
      rw [integral_const_mul, integral_add (integrable_const _) (hnorm_int.div_const μ),
        integral_const, probReal_univ, one_smul, integral_div]
    calc ∫ G₁, f G₁ ∂μG₁
        ≤ 2 * ε * Real.sqrt (s : ℝ) *
            (1 + (∫ G₁, Matrix.spectralNorm G₁ ∂μG₁) / μ) := by
            rw [← hg_eval]; exact integral_mono hf_int hg_int hfg
      _ ≤ 2 * ε * Real.sqrt (s : ℝ) * (1 + 2 * Cnorm * Real.sqrt (M : ℝ) / μ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact add_le_add le_rfl (div_le_div_of_nonneg_right hnorm_bd hμ_pos.le)
      _ ≤ 2 * ε * Real.sqrt (s : ℝ) *
            (max 1 (2 * Cnorm) * (1 + Real.sqrt (M : ℝ) / μ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 : (1 : ℝ) ≤ max 1 (2 * Cnorm) := le_max_left _ _
          have h2 : 2 * Cnorm ≤ max 1 (2 * Cnorm) := le_max_right _ _
          rw [mul_div_assoc]
          nlinarith [div_nonneg hsqM_pos.le hμ_pos.le]
      _ = C * U := by rw [hU_eq]; dsimp [C]; ring

/-- Overlap profile bound: there exist absolute constants `C, c > 0` such that
`q_{M,s}(t) ≤ C t² M / s` for `2 ≤ s ≤ M - 1` and `0 < t ≤ c √(s / M)`, while at the endpoint
`s = 1` for `2 ≤ M` and `0 < t ≤ c / √M`, `q_{M,1}(t) ≤ C t² M log(e / (t √M))`. -/
theorem overlap_profile_bound :
    ∃ C > 0, ∃ c > 0,
      (∀ M s : ℕ, 2 ≤ s → s ≤ M - 1 → ∀ t : ℝ, 0 < t →
          t ≤ c * Real.sqrt ((s : ℝ) / (M : ℝ)) →
        pairOverlapProb M s t ≤ C * t ^ 2 * ((M : ℝ) / (s : ℝ))) ∧
      (∀ M : ℕ, 2 ≤ M → ∀ t : ℝ, 0 < t → t ≤ c / Real.sqrt (M : ℝ) →
        pairOverlapProb M 1 t ≤
          C * t ^ 2 * (M : ℝ) * Real.log (Real.exp 1 / (t * Real.sqrt (M : ℝ)))) := by
  obtain ⟨C₁, hC₁, hcond⟩ := conditional_small_ball
  obtain ⟨C₂, hC₂, c₂, hc₂, htrunc_main, htrunc_s1⟩ := truncated_inverse_moment
  let c : ℝ := min c₂ 1
  have hc_pos : 0 < c := lt_min hc₂ zero_lt_one
  have hc_le_c₂ : c ≤ c₂ := min_le_left _ _
  have hc_le_one : c ≤ 1 := min_le_right _ _
  let C : ℝ := 2 * C₁ ^ 2 * (1 + C₂)
  have hpair_le : ∀ M s : ℕ, 1 ≤ s → s ≤ M - 1 → ∀ t : ℝ, 0 < t →
      pairOverlapProb M s t ≤
        2 * C₁ ^ 2 * (t ^ 2 * ((s : ℝ) / (M : ℝ))) +
          2 * C₁ ^ 2 * ∫ Cmat,
            min 1 ((t * Real.sqrt (s : ℝ)) ^ 2 / (muRect (M := M) (s := s) Cmat) ^ 2)
            ∂(stdGaussianMatrix (M - s) M) := by
    intro M s hs hsM t ht
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hsqM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
    set u := t * Real.sqrt ((s : ℝ) / (M : ℝ))
    set a := t * Real.sqrt (s : ℝ)
    have hu_sq : u ^ 2 = t ^ 2 * ((s : ℝ) / (M : ℝ)) := by
      dsimp [u]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    let μC := stdGaussianMatrix (M - s) M
    have hlhs_int : Integrable (fun Cmat ↦ (condBadCompletionProb (M := M) (s := s) Cmat t) ^ 2)
        μC :=
      Integrable.of_bound
        ((measurable_condBadCompletionProb M s t).pow_const 2).aestronglyMeasurable
        1 <| Filter.Eventually.of_forall fun Cmat ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [condBadCompletionProb_nonneg (M := M) (s := s) Cmat t,
            condBadCompletionProb_le_one (M := M) (s := s) Cmat t]
    have htrunc_int : Integrable (fun Cmat ↦
        min 1 (a ^ 2 / (muRect (M := M) (s := s) Cmat) ^ 2)) μC :=
      Integrable.of_bound
        (measurable_const.min
          (measurable_const.div ((measurable_muRect M s).pow_const 2))).aestronglyMeasurable 1 <|
        Filter.Eventually.of_forall fun Cmat ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (by positivity))]
          exact min_le_left _ _
    have hae : ∀ᵐ Cmat ∂μC,
        (condBadCompletionProb (M := M) (s := s) Cmat t) ^ 2 ≤
          2 * C₁ ^ 2 * u ^ 2 +
            2 * C₁ ^ 2 * min 1 (a ^ 2 / (muRect (M := M) (s := s) Cmat) ^ 2) := by
      filter_upwards [ae_posDef_mul_transpose_stdGaussianMatrix (Nat.sub_le M s)] with Cmat hC
      have hq := hcond M s hs hsM Cmat hC t ht
      have harg : u * (1 + Real.sqrt (M : ℝ) / muRect (M := M) (s := s) Cmat) =
          u + a / muRect (M := M) (s := s) Cmat := by
        dsimp [u, a]; rw [Real.sqrt_div (Nat.cast_nonneg s)]; field_simp [hsqM_pos.ne']
      rw [harg] at hq
      have hsq := mul_self_le_mul_self (condBadCompletionProb_nonneg (M := M) (s := s) Cmat t) hq
      have hmin := min_one_add_sq_le (by positivity : 0 ≤ u)
        (div_nonneg (by positivity : 0 ≤ a) (muRect_nonneg Cmat))
      rw [div_pow] at hmin
      nlinarith [sq_nonneg C₁]
    rw [pairOverlapProb_def]
    calc ∫ Cmat, (condBadCompletionProb (M := M) (s := s) Cmat t) ^ 2 ∂μC
        ≤ ∫ Cmat, (2 * C₁ ^ 2 * u ^ 2 +
            2 * C₁ ^ 2 * min 1 (a ^ 2 / (muRect (M := M) (s := s) Cmat) ^ 2)) ∂μC :=
          integral_mono_ae hlhs_int ((integrable_const _).add (htrunc_int.const_mul _)) hae
      _ = 2 * C₁ ^ 2 * (t ^ 2 * ((s : ℝ) / (M : ℝ))) +
            2 * C₁ ^ 2 * ∫ Cmat, min 1 (a ^ 2 / (muRect (M := M) (s := s) Cmat) ^ 2) ∂μC := by
          rw [integral_add (integrable_const _) (htrunc_int.const_mul _),
            integral_const, probReal_univ, one_smul, integral_const_mul, hu_sq]
  refine ⟨C, by positivity, c, hc_pos, ?_, ?_⟩
  · intro M s hs hsM t ht ht_le
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hs_le_M : (s : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : s ≤ M)
    set a := t * Real.sqrt (s : ℝ)
    have ha_le : a ≤ c₂ * ((s : ℝ) / Real.sqrt (M : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right ht_le (Real.sqrt_nonneg (s : ℝ))
      have h2 : Real.sqrt ((s : ℝ) / (M : ℝ)) * Real.sqrt (s : ℝ) =
          (s : ℝ) / Real.sqrt (M : ℝ) := by
        rw [Real.sqrt_div hs_pos.le, div_mul_eq_mul_div, Real.mul_self_sqrt hs_pos.le]
      rw [mul_assoc, h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hc_le_c₂ (by positivity))
    have htrunc := htrunc_main M s hs hsM a (by positivity) ha_le
    have ha_sq : a ^ 2 * ((M : ℝ) / (s : ℝ) ^ 2) = t ^ 2 * ((M : ℝ) / (s : ℝ)) := by
      dsimp [a]; rw [mul_pow, Real.sq_sqrt hs_pos.le]; field_simp [hs_pos.ne']
    rw [mul_assoc, ha_sq] at htrunc
    have hratio : (s : ℝ) / (M : ℝ) ≤ (M : ℝ) / (s : ℝ) := by
      rw [div_le_div_iff₀ hM_pos hs_pos]; nlinarith
    have h1 := hpair_le M s (by omega) hsM t ht
    have h2C : 0 ≤ 2 * C₁ ^ 2 := by positivity
    have hterm1 : 2 * C₁ ^ 2 * (t ^ 2 * ((s : ℝ) / (M : ℝ))) ≤
        2 * C₁ ^ 2 * (t ^ 2 * ((M : ℝ) / (s : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hratio (sq_nonneg t)) h2C
    have hterm2 := mul_le_mul_of_nonneg_left htrunc h2C
    have hgoal : 2 * C₁ ^ 2 * (t ^ 2 * ((M : ℝ) / (s : ℝ))) +
        2 * C₁ ^ 2 * (C₂ * (t ^ 2 * ((M : ℝ) / (s : ℝ)))) =
        C * t ^ 2 * ((M : ℝ) / (s : ℝ)) := by dsimp [C]; ring
    linarith
  · intro M hM t ht ht_le
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    have hsqM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
    have htrunc := htrunc_s1 M hM t ht
      (ht_le.trans (div_le_div_of_nonneg_right hc_le_c₂ hsqM_pos.le))
    have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 / (t * Real.sqrt (M : ℝ))) := by
      have htsq : t * Real.sqrt (M : ℝ) ≤ 1 := by linarith [(le_div_iff₀ hsqM_pos).mp ht_le]
      have hge : Real.exp 1 ≤ Real.exp 1 / (t * Real.sqrt (M : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith [Real.exp_pos 1]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (Real.exp 1 / (t * Real.sqrt (M : ℝ))) :=
            Real.log_le_log (Real.exp_pos 1) hge
    have h1 := hpair_le M 1 le_rfl (by omega) t ht
    simp only [Nat.cast_one, Real.sqrt_one, mul_one] at h1
    set L := Real.log (Real.exp 1 / (t * Real.sqrt (M : ℝ)))
    have hfirst : t ^ 2 * (1 / (M : ℝ)) ≤ t ^ 2 * (M : ℝ) * L := by
      have hinv_le : 1 / (M : ℝ) ≤ (M : ℝ) := by rw [div_le_iff₀ hM_pos]; nlinarith
      calc t ^ 2 * (1 / (M : ℝ))
          ≤ t ^ 2 * (M : ℝ) * 1 := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left hinv_le (sq_nonneg t)
        _ ≤ t ^ 2 * (M : ℝ) * L := mul_le_mul_of_nonneg_left hlog_ge1 (by positivity)
    have h2C : 0 ≤ 2 * C₁ ^ 2 := by positivity
    have hterm1 := mul_le_mul_of_nonneg_left hfirst h2C
    have hterm2 := mul_le_mul_of_nonneg_left htrunc h2C
    have hgoal : 2 * C₁ ^ 2 * (t ^ 2 * (M : ℝ) * L) +
        2 * C₁ ^ 2 * (C₂ * t ^ 2 * (M : ℝ) * L) = C * t ^ 2 * (M : ℝ) * L := by
      dsimp [C]; ring
    linarith

end OverlapProfile

/-! ### 3. Row-Norm Concentration and Positive-Probability Instability -/

section PositiveProbabilityInstability

private lemma measurePreserving_firstRow_stdGaussianMatrix {N M : ℕ} (hN : 0 < N) :
    MeasurePreserving
      (fun A : Matrix (Fin N) (Fin M) ℝ ↦
        WithLp.toLp 2 (fun p : Fin 1 × Fin M ↦ A ⟨0, hN⟩ p.2))
      (stdGaussianMatrix N M)
      (stdGaussian (EuclideanSpace ℝ (Fin 1 × Fin M))) := by
  let e₀ : Matrix (Fin N) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i.val = 0 then 1 else 0
  have he₀ : e₀ᵀ * e₀ = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, e₀, Matrix.of_apply]
    rw [Finset.sum_eq_single ⟨0, hN⟩]
    · simp
    · intro k _ hk; have hne : k.val ≠ 0 := fun h ↦ hk (Fin.ext h); simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 := (measurePreserving_toEuclidean_stdGaussianMatrix 1 M).comp
    (measurePreserving_transpose_mul_stdGaussianMatrix (n := M) he₀)
  convert h2 using 1
  ext A p; rcases p with ⟨i, j⟩; fin_cases i
  change A ⟨0, hN⟩ j = (e₀ᵀ * A) 0 j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, e₀, Matrix.of_apply]
  rw [Finset.sum_eq_single ⟨0, hN⟩]
  · simp
  · intro k _ hk; have hne : k.val ≠ 0 := fun h ↦ hk (Fin.ext h); simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Row-norm concentration: the probability that a standard Gaussian `(2M - 1) × M` matrix has
maximum row Euclidean norm at least `(1 / 2) √M` tends to `1` as `M → ∞`. -/
theorem tendsto_measureReal_maxRowNorm_ge_half_sqrt :
    Filter.Tendsto
      (fun M : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix (2 * M - 1) M).real
        {A | (1 / 2 : ℝ) * Real.sqrt (M : ℝ) ≤ maxRowNorm A})
      Filter.atTop (nhds 1) := by
  have hlower_tendsto :
      Filter.Tendsto (fun M : ℕ ↦ 1 - Real.exp (-(M : ℝ) / 32)) Filter.atTop (nhds 1) := by
    have hneg : Filter.Tendsto (fun M : ℕ ↦ -(M : ℝ) / 32) Filter.atTop Filter.atBot :=
      (Filter.tendsto_neg_atTop_atBot.comp
        (Filter.Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 1 / 32)
          tendsto_natCast_atTop_atTop)).congr fun M ↦ by simp only [Function.comp_apply]; ring
    simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp hneg)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_tendsto tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 4] with M hM
    have hN : 0 < 2 * M - 1 := by omega
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    let E := EuclideanSpace ℝ (Fin 1 × Fin M)
    let μE : Measure E := stdGaussian E
    let φ : Matrix (Fin (2 * M - 1)) (Fin M) ℝ → E :=
      fun A ↦ WithLp.toLp 2 (fun p : Fin 1 × Fin M ↦ A ⟨0, hN⟩ p.2)
    have hmp := measurePreserving_firstRow_stdGaussianMatrix (M := M) hN
    have hnorm_eq : ∀ A : Matrix (Fin (2 * M - 1)) (Fin M) ℝ,
        ‖φ A‖ = ‖WithLp.toLp 2 (A ⟨0, hN⟩)‖ := fun A ↦
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        simp [φ]
    let S : Set E := {g : E | (1 / 2 : ℝ) * Real.sqrt (M : ℝ) ≤ ‖g‖}
    have hS : MeasurableSet S := measurableSet_le measurable_const measurable_norm
    have hsub : φ ⁻¹' S ⊆ {A | (1 / 2 : ℝ) * Real.sqrt (M : ℝ) ≤ maxRowNorm A} := by
      intro A hA
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S] at hA ⊢
      rw [hnorm_eq A] at hA
      exact hA.trans (norm_row_le_maxRowNorm A ⟨0, hN⟩)
    have hfinrank : Module.finrank ℝ E = M := by
      rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, one_mul]
    have hmean_ge : (3 / 4 : ℝ) * Real.sqrt (M : ℝ) ≤ ∫ y : E, ‖y‖ ∂μE := by
      have hge := integral_norm_stdGaussian_ge (E := E)
      rw [hfinrank] at hge
      have hsq_le : Real.sqrt ((M : ℝ) + 1) ≤ (4 / 3 : ℝ) * Real.sqrt (M : ℝ) :=
        (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp <| by
          rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hM_pos.le]; nlinarith
      have hfrac : (3 / 4 : ℝ) * Real.sqrt (M : ℝ) ≤ (M : ℝ) / Real.sqrt ((M : ℝ) + 1) := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
        calc (3 / 4 : ℝ) * Real.sqrt (M : ℝ) * Real.sqrt ((M : ℝ) + 1)
            ≤ (3 / 4 : ℝ) * Real.sqrt (M : ℝ) * ((4 / 3 : ℝ) * Real.sqrt (M : ℝ)) :=
              mul_le_mul_of_nonneg_left hsq_le (by positivity)
          _ = Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) := by ring
          _ = (M : ℝ) := Real.mul_self_sqrt hM_pos.le
      exact hfrac.trans hge
    have hcompl_sub : Sᶜ ⊆
        {g : E | ‖g‖ - ∫ y : E, ‖y‖ ∂μE ≤ -((1 / 4 : ℝ) * Real.sqrt (M : ℝ))} := by
      intro g hg
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, S] at hg ⊢
      linarith
    have hcompl_le : μE.real Sᶜ ≤ Real.exp (-(M : ℝ) / 32) := by
      calc μE.real Sᶜ
          ≤ μE.real {g : E | ‖g‖ - ∫ y : E, ‖y‖ ∂μE ≤ -((1 / 4 : ℝ) * Real.sqrt (M : ℝ))} :=
            measureReal_mono hcompl_sub
        _ ≤ Real.exp (-(((1 / 4 : ℝ) * Real.sqrt (M : ℝ)) ^ 2) / 2) :=
            measureReal_integral_sub_norm_ge_le_stdGaussian (E := E) (by positivity)
        _ = Real.exp (-(M : ℝ) / 32) := by
            congr 1; rw [mul_pow, Real.sq_sqrt hM_pos.le]; ring
    have hS_ge : 1 - Real.exp (-(M : ℝ) / 32) ≤ μE.real S := by
      linarith [probReal_compl_eq_one_sub (μ := μE) hS]
    calc 1 - Real.exp (-(M : ℝ) / 32)
        ≤ μE.real S := hS_ge
      _ = (stdGaussianMatrix (2 * M - 1) M).real (φ ⁻¹' S) := by
          rw [Measure.real_def, Measure.real_def, hmp.measure_preimage hS.nullMeasurableSet]
      _ ≤ (stdGaussianMatrix (2 * M - 1) M).real
            {A | (1 / 2 : ℝ) * Real.sqrt (M : ℝ) ≤ maxRowNorm A} :=
          measureReal_mono hsub
  · exact Filter.Eventually.of_forall fun M ↦ by
      rw [Measure.real_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

private lemma paley_zygmund_pos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {Z : α → ℝ} (hZ_nn : ∀ x, 0 ≤ Z x)
    (hZ_meas : Measurable Z) (hZ_L2 : MemLp Z 2 μ) :
    (∫ x, Z x ∂μ) ^ 2 ≤ μ.real {x | 0 < Z x} * ∫ x, (Z x) ^ 2 ∂μ := by
  let S : Set α := {x | 0 < Z x}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hZ_meas
  let ind : α → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
  have hZ_int : Integrable Z μ := hZ_L2.integrable one_le_two
  have hZ2_int : Integrable (fun x ↦ (Z x) ^ 2) μ := hZ_L2.integrable_sq
  have hind_int : Integrable ind μ := (integrable_const (1 : ℝ)).indicator hS
  have hquad : ∀ a : ℝ,
      0 ≤ μ.real S * a ^ 2 - 2 * (∫ x, Z x ∂μ) * a + ∫ x, (Z x) ^ 2 ∂μ := by
    intro a
    have hnn : 0 ≤ ∫ x, (Z x - a * ind x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun x ↦ (Z x - a * ind x) ^ 2) =
        fun x ↦ ((Z x) ^ 2 - (2 * a) * Z x) + a ^ 2 * ind x := by
      ext x
      by_cases hx : x ∈ S
      · simp only [ind, Set.indicator_of_mem hx]; ring
      · have h0 : Z x = 0 := le_antisymm (not_lt.mp hx) (hZ_nn x)
        simp only [ind, Set.indicator_of_notMem hx, h0]; ring
    have hsub_int : Integrable (fun x ↦ (Z x) ^ 2 - (2 * a) * Z x) μ :=
      hZ2_int.sub (hZ_int.const_mul (2 * a))
    have heval : ∫ x, (((Z x) ^ 2 - (2 * a) * Z x) + a ^ 2 * ind x) ∂μ =
        (∫ x, (Z x) ^ 2 ∂μ) - (2 * a) * (∫ x, Z x ∂μ) + a ^ 2 * μ.real S := by
      rw [integral_add hsub_int (hind_int.const_mul (a ^ 2)),
        integral_sub hZ2_int (hZ_int.const_mul (2 * a)), integral_const_mul, integral_const_mul]
      simp [ind, integral_indicator_const _ hS]
    rw [hexp, heval] at hnn
    linarith
  set p := μ.real S
  set E₁ := ∫ x, Z x ∂μ
  set E₂ := ∫ x, (Z x) ^ 2 ∂μ
  by_cases hp : p = 0
  · have hE₁ : E₁ = 0 := by
      by_contra hne
      have hpos : 0 < E₁ := lt_of_le_of_ne (integral_nonneg hZ_nn) (Ne.symm hne)
      have hq := hquad ((E₂ + 1) / (2 * E₁))
      rw [hp] at hq
      have hcalc : 2 * E₁ * ((E₂ + 1) / (2 * E₁)) = E₂ + 1 := by field_simp [hpos.ne']
      linarith
    rw [hE₁, hp]; norm_num
  · have hp_pos : 0 < p := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp)
    have hmin := hquad (E₁ / p)
    have hcalc : p * (E₁ / p) ^ 2 - 2 * E₁ * (E₁ / p) + E₂ = E₂ - E₁ ^ 2 / p := by
      field_simp [hp_pos.ne']; ring
    rw [hcalc] at hmin
    have hle := (div_le_iff₀ hp_pos).mp (by linarith : E₁ ^ 2 / p ≤ E₂)
    linarith

private lemma tendsto_sqrt_div_K_M :
    Filter.Tendsto (fun M : ℕ ↦ Real.sqrt (M : ℝ) / (K_M M : ℝ)) Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun M : ℕ ↦ (4 : ℝ) * (M : ℝ) ^ 2 / (4 : ℝ) ^ M)
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun M : ℕ ↦ ((M : ℝ) ^ 2) / (4 : ℝ) ^ M) Filter.atTop (nhds 0) :=
      (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (by norm_num : |(1 / 4 : ℝ)| < 1)).congr
        fun M ↦ by rw [one_div, inv_pow, div_eq_mul_inv]
    simpa [mul_div_assoc] using h1.const_mul 4
  refine squeeze_zero_norm' ?_ hpow
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hK_lo : (4 : ℝ) ^ M / (4 * (M : ℝ)) ≤ (K_M M : ℝ) := (K_M_bounds hM).1
  have hK_pos : (0 : ℝ) < (K_M M : ℝ) := lt_of_lt_of_le (by positivity) hK_lo
  have hsq_le : Real.sqrt (M : ℝ) ≤ (M : ℝ) :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) hM_pos.le).mp <| by
      rw [Real.sq_sqrt hM_pos.le]
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      nlinarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc Real.sqrt (M : ℝ) / (K_M M : ℝ)
      ≤ (M : ℝ) / ((4 : ℝ) ^ M / (4 * (M : ℝ))) :=
        div_le_div₀ hM_pos.le hsq_le (by positivity) hK_lo
    _ = 4 * (M : ℝ) ^ 2 / (4 : ℝ) ^ M := by field_simp

private lemma measurable_maxRowNorm {N M : ℕ} (hN : 0 < N) :
    Measurable (fun A : Matrix (Fin N) (Fin M) ℝ ↦ maxRowNorm A) := by
  have hfun : (fun A : Matrix (Fin N) (Fin M) ℝ ↦ maxRowNorm A) =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
        (fun (k : Fin N) (A : Matrix (Fin N) (Fin M) ℝ) ↦ ‖WithLp.toLp 2 (A k)‖) := by
    ext A; rw [maxRowNorm_eq_sup' hN A, Finset.sup'_apply]
  rw [hfun]
  refine Finset.measurable_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) fun k _ ↦ ?_
  have hnorm : (fun A : Matrix (Fin N) (Fin M) ℝ ↦ ‖WithLp.toLp 2 (A k)‖) =
      fun A ↦ Real.sqrt (∑ j : Fin M, (A k j) ^ 2) := by
    ext A; rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs]
  rw [hnorm]
  exact Real.continuous_sqrt.measurable.comp
    (Finset.measurable_sum _ fun j _ ↦
      ((measurable_pi_apply j).comp (measurable_pi_apply k)).pow_const 2)

/-- Positive-probability Gaussian instability: there exist absolute constants `C > 0`, `p₀ > 0`,
and `M₀ : ℕ` such that for all `M ≥ M₀` and standard Gaussian `A ∈ ℝ^{(2M - 1) × M}`, both
`ω(A) ≤ C / (√M K_M)` and `ω(A) / max_k ‖A_k‖₂ ≤ C / (M K_M)` hold with probability at least
`p₀`. -/
theorem positive_probability_gaussian_instability :
    ∃ C > 0, ∃ p₀ > 0, ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      (TauCeti.Probability.stdGaussianMatrix (2 * M - 1) M).real
        {A | omega A ≤ C / (Real.sqrt (M : ℝ) * (K_M M : ℝ))} ≥ p₀ ∧
      (TauCeti.Probability.stdGaussianMatrix (2 * M - 1) M).real
        {A | omega A / maxRowNorm A ≤ C / ((M : ℝ) * (K_M M : ℝ))} ≥ p₀ := by
  obtain ⟨c₀, hc₀, C₀, hC₀, t₀, ht₀, hsq_tail⟩ := square_tail_two_sided
  obtain ⟨Cov, hCov, cov, hcov, hov_main, hov_s1⟩ := overlap_profile_bound
  obtain ⟨Csum, hCsum, hsum_main⟩ := overlap_summation_main
  obtain ⟨M_s1, hM_s1⟩ := overlap_summation_s1_negligible 1 zero_lt_one 1 zero_lt_one
  let Ctot : ℝ := C₀ + Cov * (1 + Csum)
  have hCtot_pos : 0 < Ctot := by positivity
  let p₁ : ℝ := c₀ ^ 2 / Ctot
  have hp₁_pos : 0 < p₁ := by positivity
  have ht_ev : ∀ᶠ M : ℕ in Filter.atTop,
      Real.sqrt (M : ℝ) / (K_M M : ℝ) < min t₀ cov :=
    tendsto_sqrt_div_K_M.eventually (gt_mem_nhds (lt_min ht₀ hcov))
  have hrow_ev : ∀ᶠ M : ℕ in Filter.atTop,
      1 - p₁ / 2 < (stdGaussianMatrix (2 * M - 1) M).real
        {A | (1 / 2 : ℝ) * Real.sqrt (M : ℝ) ≤ maxRowNorm A} :=
    tendsto_measureReal_maxRowNorm_ge_half_sqrt.eventually
      (lt_mem_nhds (by linarith : 1 - p₁ / 2 < 1))
  have hall_ev : ∀ᶠ M : ℕ in Filter.atTop,
      2 ≤ M ∧ M_s1 ≤ M ∧
        Real.sqrt (M : ℝ) / (K_M M : ℝ) < min t₀ cov ∧
        1 - p₁ / 2 < (stdGaussianMatrix (2 * M - 1) M).real
          {A | (1 / 2 : ℝ) * Real.sqrt (M : ℝ) ≤ maxRowNorm A} :=
    (Filter.eventually_ge_atTop 2).and
      ((Filter.eventually_ge_atTop M_s1).and (ht_ev.and hrow_ev))
  rw [Filter.eventually_atTop] at hall_ev
  obtain ⟨M₀, hM₀⟩ := hall_ev
  refine ⟨2, by norm_num, p₁ / 2, by positivity, M₀, fun M hM ↦ ?_⟩
  obtain ⟨hM2, hMs1, hsq_lt, hrow_gt⟩ := hM₀ M hM
  have hM1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hsqM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
  have hsqM_ge1 : 1 ≤ Real.sqrt (M : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hM1)
  have hK_pos : (0 : ℝ) < (K_M M : ℝ) := lt_of_lt_of_le (by positivity) (K_M_bounds hM1).1
  set t : ℝ := 1 / (K_M M : ℝ)
  have ht_pos : 0 < t := by positivity
  have ht_lt_t₀ : t < t₀ :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right hsqM_ge1 hK_pos.le)
      (lt_of_lt_of_le hsq_lt (min_le_left _ _))
  have ht_le_cov : t ≤ cov / Real.sqrt (M : ℝ) := by
    rw [le_div_iff₀ hsqM_pos, show t * Real.sqrt (M : ℝ) = Real.sqrt (M : ℝ) / (K_M M : ℝ) by
      dsimp [t]; ring]
    exact (lt_of_lt_of_le hsq_lt (min_le_right _ _)).le
  let μ := stdGaussianMatrix (2 * M - 1) M
  have hsq_bds := hsq_tail M hM1 t ht_pos ht_lt_t₀
  have hEZ : c₀ ≤ ∫ A, badMinorCount M t A ∂μ := by
    rw [integral_badMinorCount_eq M t]
    have hmul : (K_M M : ℝ) * (c₀ * t) = c₀ := by dsimp [t]; field_simp [hK_pos.ne']
    linarith [mul_le_mul_of_nonneg_left hsq_bds.1 hK_pos.le]
  have hEZ2 : ∫ A, (badMinorCount M t A) ^ 2 ∂μ ≤ Ctot := by
    rw [integral_badMinorCount_sq_eq hM1 t]
    have hfirst : (K_M M : ℝ) * singleMinorProb M t ≤ C₀ := by
      have hmul : (K_M M : ℝ) * (C₀ * t) = C₀ := by dsimp [t]; field_simp [hK_pos.ne']
      linarith [mul_le_mul_of_nonneg_left hsq_bds.2 hK_pos.le]
    have hIcc : Finset.Icc 1 (M - 1) = insert 1 (Finset.Icc 2 (M - 1)) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp : (1 : ℕ) ∉ Finset.Icc 2 (M - 1))]
    have hs1_term : (overlapCount M 1 : ℝ) * pairOverlapProb M 1 t ≤
        Cov * (K_M M : ℝ) * t ^ 2 := by
      have hq1 := hov_s1 M hM2 t ht_pos ht_le_cov
      have hneg := hM_s1 M hMs1
      dsimp only at hneg
      calc (overlapCount M 1 : ℝ) * pairOverlapProb M 1 t
          ≤ Cov * ((overlapCount M 1 : ℝ) * t ^ 2 * (M : ℝ) *
              Real.log (Real.exp 1 / (t * Real.sqrt (M : ℝ)))) := by
            have := mul_le_mul_of_nonneg_left hq1 (Nat.cast_nonneg (α := ℝ) (overlapCount M 1))
            linarith
        _ ≤ Cov * (1 * (K_M M : ℝ) * t ^ 2) := mul_le_mul_of_nonneg_left hneg hCov.le
        _ = Cov * (K_M M : ℝ) * t ^ 2 := by ring
    have hmain_sum : ∑ s ∈ Finset.Icc 2 (M - 1),
        (overlapCount M s : ℝ) * pairOverlapProb M s t ≤
          Cov * Csum * (K_M M : ℝ) * t ^ 2 := by
      calc ∑ s ∈ Finset.Icc 2 (M - 1), (overlapCount M s : ℝ) * pairOverlapProb M s t
          ≤ ∑ s ∈ Finset.Icc 2 (M - 1),
              (overlapCount M s : ℝ) * (Cov * t ^ 2 * ((M : ℝ) / (s : ℝ))) := by
            refine Finset.sum_le_sum fun s hs ↦ ?_
            rw [Finset.mem_Icc] at hs
            have hsqs : 1 ≤ Real.sqrt (s : ℝ) :=
              Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ s))
            have ht_s : t ≤ cov * Real.sqrt ((s : ℝ) / (M : ℝ)) := by
              rw [Real.sqrt_div (Nat.cast_nonneg s)]
              calc t ≤ cov * (1 / Real.sqrt (M : ℝ)) := by
                    rw [mul_one_div]; exact ht_le_cov
                _ ≤ cov * (Real.sqrt (s : ℝ) / Real.sqrt (M : ℝ)) :=
                    mul_le_mul_of_nonneg_left
                      (div_le_div_of_nonneg_right hsqs hsqM_pos.le) hcov.le
            exact mul_le_mul_of_nonneg_left (hov_main M s hs.1 hs.2 t ht_pos ht_s)
              (Nat.cast_nonneg _)
        _ = Cov * t ^ 2 * ∑ s ∈ Finset.Icc 2 (M - 1),
              (overlapCount M s : ℝ) * ((M : ℝ) / (s : ℝ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ Cov * t ^ 2 * ∑ s ∈ Finset.Icc 1 (M - 1),
              (overlapCount M s : ℝ) * ((M : ℝ) / (s : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg
                (fun s hs ↦ by rw [Finset.mem_Icc] at hs ⊢; omega)
                (fun _ _ _ ↦ by positivity))
              (by positivity)
        _ ≤ Cov * t ^ 2 * (Csum * (K_M M : ℝ)) :=
            mul_le_mul_of_nonneg_left (hsum_main M hM2) (by positivity)
        _ = Cov * Csum * (K_M M : ℝ) * t ^ 2 := by ring
    have hKt2 : (K_M M : ℝ) * ((K_M M : ℝ) * t ^ 2) = 1 := by
      dsimp [t]; field_simp [hK_pos.ne']
    have hsum_bd : (K_M M : ℝ) * ((overlapCount M 1 : ℝ) * pairOverlapProb M 1 t +
        ∑ s ∈ Finset.Icc 2 (M - 1), (overlapCount M s : ℝ) * pairOverlapProb M s t) ≤
          Cov * (1 + Csum) := by
      have h := mul_le_mul_of_nonneg_left (add_le_add hs1_term hmain_sum) hK_pos.le
      calc (K_M M : ℝ) * ((overlapCount M 1 : ℝ) * pairOverlapProb M 1 t +
              ∑ s ∈ Finset.Icc 2 (M - 1), (overlapCount M s : ℝ) * pairOverlapProb M s t)
          ≤ Cov * (1 + Csum) * ((K_M M : ℝ) * ((K_M M : ℝ) * t ^ 2)) := by linarith
        _ = Cov * (1 + Csum) := by rw [hKt2, mul_one]
    dsimp [Ctot]; linarith
  let E_pos : Set (Matrix (Fin (2 * M - 1)) (Fin M) ℝ) := {A | 0 < badMinorCount M t A}
  have hp_pos : p₁ ≤ μ.real E_pos := by
    have hpz := paley_zygmund_pos (badMinorCount_nonneg M t) (measurable_badMinorCount M t)
      (memLp_two_badMinorCount M t)
    have hprod : c₀ ^ 2 ≤ μ.real E_pos * Ctot :=
      (by nlinarith : c₀ ^ 2 ≤ (∫ A, badMinorCount M t A ∂μ) ^ 2).trans
        (hpz.trans (mul_le_mul_of_nonneg_left hEZ2 measureReal_nonneg))
    exact (div_le_iff₀ hCtot_pos).mpr hprod
  have hpos_imp_omega : ∀ᵐ A ∂μ,
      A ∈ E_pos → omega A ≤ 1 / (Real.sqrt (M : ℝ) * (K_M M : ℝ)) := by
    filter_upwards [ae_isFullSpark_stdGaussianMatrix (N := 2 * M - 1) (M := M) (by omega)]
      with A hfs hA
    simp only [Set.mem_ofPred_eq, E_pos] at hA
    rw [badMinorCount_def] at hA
    have hex : ∃ T ∈ (Finset.univ : Finset (Fin (2 * M - 1))).powersetCard M,
        A ∈ badMinorEvent T t := by
      by_contra hall; push Not at hall
      have hzero : ∑ T ∈ (Finset.univ : Finset (Fin (2 * M - 1))).powersetCard M,
          (badMinorEvent T t).indicator (fun _ ↦ (1 : ℝ)) A = 0 :=
        Finset.sum_eq_zero fun T hT ↦ Set.indicator_of_notMem (hall T hT) _
      linarith
    obtain ⟨T, hT, hAT⟩ := hex
    have hred := critical_threshold_reduction hM1 hfs ⟨T, hT⟩
    have homega_le : omega A ≤ sigmaMin (rowSubmatrix A T) := by
      rw [hred.1, hred.2.1, hred.2.2.1]; exact Finset.inf'_le _ hT
    rw [mem_badMinorEvent] at hAT
    have hdiv : t / Real.sqrt (M : ℝ) = 1 / (Real.sqrt (M : ℝ) * (K_M M : ℝ)) := by
      dsimp [t]; field_simp [hsqM_pos.ne', hK_pos.ne']
    linarith
  refine ⟨?_, ?_⟩
  · have hae1 : ∀ᵐ A ∂μ,
        A ∈ E_pos → A ∈ {A | omega A ≤ 2 / (Real.sqrt (M : ℝ) * (K_M M : ℝ))} := by
      filter_upwards [hpos_imp_omega] with A hA hpos
      exact (hA hpos).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
    exact (by linarith : p₁ / 2 ≤ p₁).trans (hp_pos.trans (measureReal_mono_ae' hae1))
  · let F : Set (Matrix (Fin (2 * M - 1)) (Fin M) ℝ) :=
      {A | (1 / 2 : ℝ) * Real.sqrt (M : ℝ) ≤ maxRowNorm A}
    have hF_meas : MeasurableSet F :=
      measurableSet_le measurable_const (measurable_maxRowNorm (M := M) (by omega))
    have hinter_ge : p₁ / 2 ≤ μ.real (E_pos ∩ F) := by
      have hunion := measureReal_union_add_inter (μ := μ) hF_meas (s := E_pos)
      have hunion_le : μ.real (E_pos ∪ F) ≤ 1 := by
        rw [Measure.real_def]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
      linarith
    have hae2 : ∀ᵐ A ∂μ,
        A ∈ E_pos ∩ F → A ∈ {A | omega A / maxRowNorm A ≤ 2 / ((M : ℝ) * (K_M M : ℝ))} := by
      filter_upwards [hpos_imp_omega] with A hA hmem
      calc omega A / maxRowNorm A
          ≤ (1 / (Real.sqrt (M : ℝ) * (K_M M : ℝ))) / ((1 / 2 : ℝ) * Real.sqrt (M : ℝ)) :=
            div_le_div₀ (by positivity) (hA hmem.1) (by positivity) hmem.2
        _ = 2 / ((M : ℝ) * (K_M M : ℝ)) := by
            have hsq := Real.mul_self_sqrt hM_pos.le
            field_simp [hsqM_pos.ne', hK_pos.ne', hM_pos.ne']; linarith
    exact hinter_ge.trans (measureReal_mono_ae' hae2)

end PositiveProbabilityInstability

end Papers.arxiv_2609_28198
