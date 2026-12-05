module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Kamkari, Mohammad Sina Nabizadeh,
   Justin Solomon, "Learning Orthonormal Bases for Function Spaces", arXiv:2605.19959 (v1),
   https://arxiv.org/abs/2605.19959. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2605_19959.Defs

import PaperLib.Analysis.Matrix.SkewSymmetricSpectrum
import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Cayley Lie Integration, Multichannel Spaces, and Stratified Power-Law Index Priors

This module formalizes the numerical Lie-group integration theory, multichannel $L^2$ structure,
and frequency-prior variance-reduction estimators from Section 6
(`neurips_sections/implementation.tex`), Appendix C (`appendix/lie-integration.tex`), and
Appendix D (`appendix/experimental-details.tex`) of Kamkari, Nabizadeh, and Solomon
(`arXiv:2605.19959v1`) under standard Lean axioms:

1. **Cayley Lie integrator vs Euler solvers, Woodbury identity, and Algorithm 3**:
   `det_one_sub_half_smul_pos`, `cayleyStep`, `cayleyStep_mem_orthogonalGroup`, `det_cayleyStep`,
   `inner_cayleyStep`, `norm_cayleyStep`, `forwardEuler_norm_sq`, `forwardEuler_norm_sq_ge`,
   `forwardEuler_norm_sq_gt`, `norm_toEuclideanLin_of_singularVec`,
   `forwardEuler_norm_of_singularVec`, `backwardEuler_norm_sq_le`, `backwardEuler_norm_sq_lt`,
   `backwardEuler_norm_of_singularVec`, `woodbury_one_sub_half_lowRank`,
   `algChangeOfBasisCayleyStep`, `algChangeOfBasisCayleyStep_eq_cayleyStep`,
   `algChangeOfBasisCayleyQuadStep`, `algChangeOfBasisCayleyQuadStep_eq`, and
   `algChangeOfBasisCayleyQuadStep_quad_inner`.
2. **Multichannel Hilbert space $H_C = L^2(\Omega, \mathbb{R}^C)$**:
   `l2_multichannel_inner_eq_sum`, `l2_multichannel_norm_sq_eq_sum`, and
   `inner_multichannel_of_mem_soHS`.
3. **Isotropic power-law index prior and stratified-with-tail Monte-Carlo estimator**:
   `powerLawWeight`, `summable_powerLawWeight`, `powerLawPartition`, `isotropicPowerLawPrior`,
   `tsum_isotropicPowerLawPrior_eq_one`, `unbiased_stratified_tail_estimator`,
   `stratifiedTailEstimator`, `stratifiedTailEstimator_uncorrelated_mean_and_variance`, and
   `exists_stratifiedTailEstimator_witness`.

## Source correspondence

- `neurips_sections/implementation.tex` (`\label{eq:cayley-action}`, `\label{eq:woodbury}`):
  `det_one_sub_half_smul_pos`, `cayleyStep`, `cayleyStep_mem_orthogonalGroup`, `det_cayleyStep`,
  `inner_cayleyStep`, `norm_cayleyStep`, `det_one_sub_half_lowRank_ne_zero`,
  `woodbury_one_sub_half_lowRank`.
- `appendix/lie-integration.tex` (`\label{alg:change-of-basis-cayley}`,
  `\label{appx:cayley-ablation}`): `algChangeOfBasisCayleyStep`,
  `algChangeOfBasisCayleyStep_eq_cayleyStep`, `algChangeOfBasisCayleyQuadStep`,
  `algChangeOfBasisCayleyQuadStep_eq`, `algChangeOfBasisCayleyQuadStep_quad_inner`,
  `l2_multichannel_inner_eq_sum`, `inner_multichannel_of_mem_soHS`, `forwardEuler_norm_sq`,
  `forwardEuler_norm_sq_ge`, `forwardEuler_norm_sq_gt`, `forwardEuler_norm_of_singularVec`,
  `backwardEuler_norm_sq_le`, `backwardEuler_norm_sq_lt`, `backwardEuler_norm_of_singularVec`.
- `appendix/experimental-details.tex` (`\label{eq:isotropic-power-law}`): `powerLawWeight`,
  `summable_powerLawWeight`, `powerLawPartition`, `isotropicPowerLawPrior`,
  `tsum_isotropicPowerLawPrior_eq_one`, `unbiased_stratified_tail_estimator`,
  `stratifiedTailEstimator`, `stratifiedTailEstimator_uncorrelated_mean_and_variance`.
-/

public section

open Filter Finset Matrix MeasureTheory Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2605_19959

/-! ### 1. Cayley Lie Integrator vs Euler Solvers, Woodbury Identity, and Algorithm 3 -/

section CayleyAndWoodbury

private lemma det_one_sub_smul_pos {D : ℕ} {K : Matrix (Fin D) (Fin D) ℝ} (hK : Kᵀ = -K)
    (c : ℝ) : 0 < (1 - c • K).det :=
  Matrix.det_one_sub_pos_of_skew (by rw [transpose_smul, hK, smul_neg])

/-- For any skew-symmetric matrix `K` and time step `Δt`, `0 < (1 - (Δt / 2) • K).det`. -/
theorem det_one_sub_half_smul_pos {D : ℕ} {K : Matrix (Fin D) (Fin D) ℝ} (hK : Kᵀ = -K)
    (Δt : ℝ) : 0 < (1 - (Δt / 2) • K).det := det_one_sub_smul_pos hK (Δt / 2)

/-- **Cayley step matrix (`neurips_sections/implementation.tex`, Eq. 12)**:
$\hat{Q} = (I - \frac{\Delta t}{2} K)^{-1}(I + \frac{\Delta t}{2} K)$. -/
noncomputable def cayleyStep {D : ℕ} (K : Matrix (Fin D) (Fin D) ℝ) (Δt : ℝ) :
    Matrix (Fin D) (Fin D) ℝ := (1 - (Δt / 2) • K)⁻¹ * (1 + (Δt / 2) • K)

/-- Definitional expansion of `cayleyStep`. -/
theorem cayleyStep_def {D : ℕ} (K : Matrix (Fin D) (Fin D) ℝ) (Δt : ℝ) :
    cayleyStep K Δt = (1 - (Δt / 2) • K)⁻¹ * (1 + (Δt / 2) • K) := by unfold cayleyStep; rfl

/-- Left orthogonality identity `(cayleyStep K Δt)ᵀ * cayleyStep K Δt = 1` for skew-symmetric
`K`. -/
theorem cayleyStep_transpose_mul_self {D : ℕ} {K : Matrix (Fin D) (Fin D) ℝ} (hK : Kᵀ = -K)
    (Δt : ℝ) : (cayleyStep K Δt)ᵀ * cayleyStep K Δt = 1 := by
  set c : ℝ := Δt / 2
  set A : Matrix (Fin D) (Fin D) ℝ := 1 - c • K
  set B : Matrix (Fin D) (Fin D) ℝ := 1 + c • K
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr (det_one_sub_smul_pos hK c).ne'
  have hB : IsUnit B.det := isUnit_iff_ne_zero.mpr (by
    rw [show B = 1 - (-c) • K by simp [B, sub_eq_add_neg]]
    exact (det_one_sub_smul_pos hK (-c)).ne')
  have hAt : Aᵀ = B := by simp [A, B, transpose_smul, hK, sub_eq_add_neg]
  have hBt : Bᵀ = A := by simp [A, B, transpose_add, transpose_smul, hK, sub_eq_add_neg]
  have hAB : A * B = B * A := by
    simp only [A, B, mul_add, add_mul, sub_mul, mul_sub, mul_one, one_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]; abel
  have hcomm_inv : A⁻¹ * B = B * A⁻¹ := by
    calc A⁻¹ * B = A⁻¹ * B * (A * A⁻¹) := by rw [Matrix.mul_nonsing_inv A hA, mul_one]
      _ = A⁻¹ * (B * A) * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (A⁻¹ * A) * B * A⁻¹ := by rw [← hAB]; simp only [Matrix.mul_assoc]
      _ = B * A⁻¹ := by rw [Matrix.nonsing_inv_mul A hA, one_mul]
  rw [cayleyStep_def, show (1 - (Δt / 2) • K) = A from rfl, show (1 + (Δt / 2) • K) = B from rfl,
    transpose_mul, transpose_nonsing_inv, hAt, hBt, hcomm_inv]
  calc A * B⁻¹ * (B * A⁻¹) = A * (B⁻¹ * B) * A⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.nonsing_inv_mul B hB, mul_one, Matrix.mul_nonsing_inv A hA]

/-- Right orthogonality identity `cayleyStep K Δt * (cayleyStep K Δt)ᵀ = 1` for skew-symmetric
`K`. -/
theorem cayleyStep_mul_transpose_self {D : ℕ} {K : Matrix (Fin D) (Fin D) ℝ} (hK : Kᵀ = -K)
    (Δt : ℝ) : cayleyStep K Δt * (cayleyStep K Δt)ᵀ = 1 :=
  mul_eq_one_comm.mp (cayleyStep_transpose_mul_self hK Δt)

/-- **Orthogonality of the Cayley integrator (`neurips_sections/implementation.tex`, Eq. 12)**:
for skew-symmetric `K`, `cayleyStep K Δt ∈ Matrix.orthogonalGroup (Fin D) ℝ`. -/
theorem cayleyStep_mem_orthogonalGroup {D : ℕ} {K : Matrix (Fin D) (Fin D) ℝ} (hK : Kᵀ = -K)
    (Δt : ℝ) : cayleyStep K Δt ∈ Matrix.orthogonalGroup (Fin D) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]; exact cayleyStep_mul_transpose_self hK Δt

/-- Determinant `1` (`SO(D)` membership) of `cayleyStep K Δt` for skew-symmetric `K`. -/
theorem det_cayleyStep {D : ℕ} {K : Matrix (Fin D) (Fin D) ℝ} (hK : Kᵀ = -K) (Δt : ℝ) :
    (cayleyStep K Δt).det = 1 := by
  set A : Matrix (Fin D) (Fin D) ℝ := 1 - (Δt / 2) • K
  set B : Matrix (Fin D) (Fin D) ℝ := 1 + (Δt / 2) • K
  have hAdet : 0 < A.det := det_one_sub_half_smul_pos hK Δt
  have hAt : Aᵀ = B := by simp [A, B, transpose_smul, hK, sub_eq_add_neg]
  rw [cayleyStep_def, show (1 - (Δt / 2) • K) = A from rfl, show (1 + (Δt / 2) • K) = B from rfl,
    det_mul, det_nonsing_inv, show B.det = A.det by rw [← hAt, det_transpose],
    Ring.inverse_eq_inv', inv_mul_cancel₀ hAdet.ne']

/-- Exact Euclidean inner-product preservation by `cayleyStep K Δt`. -/
theorem inner_cayleyStep {D : ℕ} {K : Matrix (Fin D) (Fin D) ℝ} (hK : Kᵀ = -K) (Δt : ℝ)
    (u v : EuclideanSpace ℝ (Fin D)) :
    ⟪(cayleyStep K Δt).toEuclideanLin u, (cayleyStep K Δt).toEuclideanLin v⟫_ℝ = ⟪u, v⟫_ℝ := by
  set Q := cayleyStep K Δt
  have hQtQ : Qᵀ * Q = 1 := cayleyStep_transpose_mul_self hK Δt
  have hentry : ∀ j k : Fin D, (∑ i : Fin D, Q i j * Q i k) = (1 : Matrix (Fin D) (Fin D) ℝ) j k :=
    fun j k ↦ by simpa [Matrix.mul_apply, transpose_apply] using congrFun (congrFun hQtQ j) k
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toLpLin_apply, mulVec, dotProduct]
  calc (∑ i : Fin D, (∑ k : Fin D, Q i k * v.ofLp k) * ∑ j : Fin D, Q i j * u.ofLp j) =
        ∑ k : Fin D, ∑ j : Fin D, (∑ i : Fin D, Q i j * Q i k) * (v.ofLp k * u.ofLp j) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ k : Fin D, v.ofLp k * u.ofLp k :=
        Finset.sum_congr rfl fun k _ ↦ by simp [hentry, Matrix.one_apply]

/-- Exact Euclidean norm preservation by `cayleyStep K Δt`. -/
theorem norm_cayleyStep {D : ℕ} {K : Matrix (Fin D) (Fin D) ℝ} (hK : Kᵀ = -K) (Δt : ℝ)
    (v : EuclideanSpace ℝ (Fin D)) : ‖(cayleyStep K Δt).toEuclideanLin v‖ = ‖v‖ := by
  have h := inner_cayleyStep hK Δt v v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg ((cayleyStep K Δt).toEuclideanLin v), norm_nonneg v]

private lemma inner_toEuclideanLin_self_eq_zero {D : ℕ} {K : Matrix (Fin D) (Fin D) ℝ}
    (hK : Kᵀ = -K) (v : EuclideanSpace ℝ (Fin D)) : ⟪v, K.toEuclideanLin v⟫_ℝ = 0 := by
  have hskew : ∀ i j : Fin D, K j i = -K i j := fun i j ↦ by
    simpa [transpose_apply] using congrFun (congrFun hK i) j
  have hsum : (∑ i : Fin D, ∑ j : Fin D, K i j * v.ofLp j * v.ofLp i) =
      -(∑ i : Fin D, ∑ j : Fin D, K i j * v.ofLp j * v.ofLp i) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hskew i j]; ring
  have h0 : (∑ i : Fin D, ∑ j : Fin D, K i j * v.ofLp j * v.ofLp i) = 0 := by linarith
  simpa [PiLp.inner_apply, RCLike.inner_apply, toLpLin_apply, mulVec, dotProduct,
    Finset.sum_mul] using h0

/-- **Forward Euler norm amplification (`appendix/lie-integration.tex`, Sec. C.2)**:
for skew-symmetric `K`, $\|(I + \Delta t\,K) v\|_2^2 = \|v\|_2^2 + \Delta t^2 \|K v\|_2^2$. -/
theorem forwardEuler_norm_sq {D : ℕ} {K : Matrix (Fin D) (Fin D) ℝ} (hK : Kᵀ = -K) (Δt : ℝ)
    (v : EuclideanSpace ℝ (Fin D)) :
    ‖(1 + Δt • K).toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 + Δt ^ 2 * ‖K.toEuclideanLin v‖ ^ 2 := by
  rw [show (1 + Δt • K).toEuclideanLin v = v + Δt • K.toEuclideanLin v by simp [map_add, map_smul],
    norm_add_sq_real, inner_smul_right, inner_toEuclideanLin_self_eq_zero hK v, mul_zero,
    mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Forward Euler norm inequality `‖v‖ ^ 2 ≤ ‖(1 + Δt • K).toEuclideanLin v‖ ^ 2`. -/
theorem forwardEuler_norm_sq_ge {D : ℕ} {K : Matrix (Fin D) (Fin D) ℝ} (hK : Kᵀ = -K) (Δt : ℝ)
    (v : EuclideanSpace ℝ (Fin D)) : ‖v‖ ^ 2 ≤ ‖(1 + Δt • K).toEuclideanLin v‖ ^ 2 := by
  rw [forwardEuler_norm_sq hK Δt v]; nlinarith [sq_nonneg Δt, sq_nonneg ‖K.toEuclideanLin v‖]

/-- Strict Forward Euler norm explosion when `Δt ≠ 0` and `K *ᵥ v.ofLp ≠ 0`. -/
theorem forwardEuler_norm_sq_gt {D : ℕ} {K : Matrix (Fin D) (Fin D) ℝ} (hK : Kᵀ = -K) {Δt : ℝ}
    (hΔt : Δt ≠ 0) {v : EuclideanSpace ℝ (Fin D)} (hKv : K *ᵥ v.ofLp ≠ 0) :
    ‖v‖ ^ 2 < ‖(1 + Δt • K).toEuclideanLin v‖ ^ 2 := by
  rw [forwardEuler_norm_sq hK Δt v]
  have hKv' : K.toEuclideanLin v ≠ 0 := fun h0 ↦
    hKv (by simpa [toLpLin_apply] using congrArg WithLp.ofLp h0)
  linarith [mul_pos (sq_pos_of_ne_zero hΔt) (sq_pos_of_pos (norm_pos_iff.mpr hKv'))]

/-- **Backward Euler norm dissipation (`appendix/lie-integration.tex`, Sec. C.2)**:
for skew-symmetric `K`, $\|(I - \Delta t\,K)^{-1} v\|_2^2 \le \|v\|_2^2$. -/
theorem backwardEuler_norm_sq_le {D : ℕ} {K : Matrix (Fin D) (Fin D) ℝ} (hK : Kᵀ = -K) (Δt : ℝ)
    (v : EuclideanSpace ℝ (Fin D)) : ‖(1 - Δt • K)⁻¹.toEuclideanLin v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  set w := (1 - Δt • K)⁻¹.toEuclideanLin v
  have hunit : IsUnit (1 - Δt • K).det := isUnit_iff_ne_zero.mpr (det_one_sub_smul_pos hK Δt).ne'
  have hw : (1 + (-Δt) • K).toEuclideanLin w = v := WithLp.ofLp_injective 2 (by
    simp only [toLpLin_apply, w, neg_smul, ← sub_eq_add_neg, mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hunit, one_mulVec])
  have hfe := forwardEuler_norm_sq hK (-Δt) w
  rw [hw, neg_sq] at hfe; nlinarith [sq_nonneg Δt, sq_nonneg ‖K.toEuclideanLin w‖]

/-- Strict Backward Euler norm decay when `Δt ≠ 0` and `K *ᵥ v.ofLp ≠ 0`. -/
theorem backwardEuler_norm_sq_lt {D : ℕ} {K : Matrix (Fin D) (Fin D) ℝ} (hK : Kᵀ = -K) {Δt : ℝ}
    (hΔt : Δt ≠ 0) {v : EuclideanSpace ℝ (Fin D)} (hKv : K *ᵥ v.ofLp ≠ 0) :
    ‖(1 - Δt • K)⁻¹.toEuclideanLin v‖ ^ 2 < ‖v‖ ^ 2 := by
  set w := (1 - Δt • K)⁻¹.toEuclideanLin v
  have hunit : IsUnit (1 - Δt • K).det := isUnit_iff_ne_zero.mpr (det_one_sub_smul_pos hK Δt).ne'
  have hw_vec : (1 - Δt • K) *ᵥ w.ofLp = v.ofLp := by
    simp only [toLpLin_apply, w, mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, one_mulVec]
  have hw : (1 + (-Δt) • K).toEuclideanLin w = v :=
    WithLp.ofLp_injective 2 (by simp only [toLpLin_apply, neg_smul, ← sub_eq_add_neg]; exact hw_vec)
  have hKw : K.toEuclideanLin w ≠ 0 := fun h0 ↦ by
    have hKw0 : K *ᵥ w.ofLp = 0 := by simpa [toLpLin_apply] using congrArg WithLp.ofLp h0
    have hwv : w.ofLp = v.ofLp := by simpa [sub_mulVec, one_mulVec, smul_mulVec, hKw0] using hw_vec
    exact hKv (hwv ▸ hKw0)
  have hfe := forwardEuler_norm_sq hK (-Δt) w; rw [hw, neg_sq] at hfe
  linarith [mul_pos (sq_pos_of_ne_zero hΔt) (sq_pos_of_pos (norm_pos_iff.mpr hKw))]

private lemma norm_sq_toEuclideanLin_of_singularVec {D : ℕ} {K : Matrix (Fin D) (Fin D) ℝ}
    {σ : ℝ} {v : EuclideanSpace ℝ (Fin D)} (hv : (Kᵀ * K) *ᵥ v.ofLp = (σ ^ 2) • v.ofLp) :
    ‖K.toEuclideanLin v‖ ^ 2 = σ ^ 2 * ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toLpLin_apply]
  have hdot : (∑ i : Fin D, (K *ᵥ v.ofLp) i * (K *ᵥ v.ofLp) i) =
      dotProduct v.ofLp ((Kᵀ * K) *ᵥ v.ofLp) := by
    change dotProduct (K *ᵥ v.ofLp) (K *ᵥ v.ofLp) = _
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm, Matrix.mulVec_mulVec]
  rw [hdot, hv, dotProduct_smul, smul_eq_mul]; rfl

/-- Norm of `K v` for a right singular vector `v` of `K` with singular value `σ ≥ 0`. -/
theorem norm_toEuclideanLin_of_singularVec {D : ℕ} {K : Matrix (Fin D) (Fin D) ℝ}
    {σ : ℝ} (hσ : 0 ≤ σ) {v : EuclideanSpace ℝ (Fin D)}
    (hv : (Kᵀ * K) *ᵥ v.ofLp = (σ ^ 2) • v.ofLp) : ‖K.toEuclideanLin v‖ = σ * ‖v‖ := by
  have hsq := norm_sq_toEuclideanLin_of_singularVec hv; rw [← mul_pow] at hsq
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg hσ (norm_nonneg _))] at h

/-- **Exact Forward Euler singular-vector amplification factor (`appendix/lie-integration.tex`,
lines 64–66)**: for `Kᵀ = -K` and `(Kᵀ * K) v = σ² v`,
`‖(I + Δt K) v‖₂ = √(1 + (Δt σ)²) ‖v‖₂`. -/
theorem forwardEuler_norm_of_singularVec {D : ℕ} {K : Matrix (Fin D) (Fin D) ℝ}
    (hK : Kᵀ = -K) (Δt σ : ℝ) {v : EuclideanSpace ℝ (Fin D)}
    (hv : (Kᵀ * K) *ᵥ v.ofLp = (σ ^ 2) • v.ofLp) :
    ‖(1 + Δt • K).toEuclideanLin v‖ = Real.sqrt (1 + (Δt * σ) ^ 2) * ‖v‖ := by
  have hsq : ‖(1 + Δt • K).toEuclideanLin v‖ ^ 2 = (1 + (Δt * σ) ^ 2) * ‖v‖ ^ 2 := by
    rw [forwardEuler_norm_sq hK Δt v, norm_sq_toEuclideanLin_of_singularVec hv]; ring
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
    at h

/-- **Exact Backward Euler singular-vector dissipation factor (`appendix/lie-integration.tex`,
lines 67–70)**: for `Kᵀ = -K` and `(Kᵀ * K) v = σ² v`,
`‖(I - Δt K)⁻¹ v‖₂ = ‖v‖₂ / √(1 + (Δt σ)²)`. -/
theorem backwardEuler_norm_of_singularVec {D : ℕ} {K : Matrix (Fin D) (Fin D) ℝ}
    (hK : Kᵀ = -K) (Δt σ : ℝ) {v : EuclideanSpace ℝ (Fin D)}
    (hv : (Kᵀ * K) *ᵥ v.ofLp = (σ ^ 2) • v.ofLp) :
    ‖(1 - Δt • K)⁻¹.toEuclideanLin v‖ = ‖v‖ / Real.sqrt (1 + (Δt * σ) ^ 2) := by
  set A : Matrix (Fin D) (Fin D) ℝ := 1 - Δt • K
  set w : EuclideanSpace ℝ (Fin D) := A⁻¹.toEuclideanLin v
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr (det_one_sub_smul_pos hK Δt).ne'
  have hAw : A *ᵥ w.ofLp = v.ofLp := by
    simp only [toLpLin_apply, w, mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, one_mulVec]
  have hcomm : A * (Kᵀ * K) = (Kᵀ * K) * A := by
    simp only [A, hK, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, smul_neg, Matrix.mul_assoc]
    abel
  have hw_sing : (Kᵀ * K) *ᵥ w.ofLp = (σ ^ 2) • w.ofLp := by
    have hA_eq : A *ᵥ ((Kᵀ * K) *ᵥ w.ofLp) = A *ᵥ ((σ ^ 2) • w.ofLp) := by
      rw [mulVec_mulVec, hcomm, ← mulVec_mulVec, hAw, hv, mulVec_smul, hAw]
    simpa only [mulVec_mulVec, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul,
      one_mulVec] using congrArg (A⁻¹ *ᵥ ·) hA_eq
  have hw_fe : (1 + (-Δt) • K).toEuclideanLin w = v :=
    WithLp.ofLp_injective 2 (by simp only [toLpLin_apply, neg_smul, ← sub_eq_add_neg]; exact hAw)
  have hnorm := forwardEuler_norm_of_singularVec hK (-Δt) σ hw_sing
  rw [hw_fe, show (-Δt * σ) ^ 2 = (Δt * σ) ^ 2 by ring] at hnorm
  exact (eq_div_iff (Real.sqrt_pos.mpr (by positivity)).ne').mpr (by linarith)

private lemma transpose_lowRankSkewGen {r D : ℕ} (U : Matrix (Fin r) (Fin D) ℝ)
    {S : Matrix (Fin r) (Fin r) ℝ} (hS : Sᵀ = -S) : (Uᵀ * S * U)ᵀ = -(Uᵀ * S * U) := by
  simp only [transpose_mul, transpose_transpose, hS, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_assoc]

private lemma transpose_sub_transpose {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) :
    (M - Mᵀ)ᵀ = -(M - Mᵀ) := by rw [transpose_sub, transpose_transpose, neg_sub]

/-- Positive determinant of `1 - (1 / 2 : ℝ) • (U * Uᵀ * S)` for skew-symmetric `S`. -/
theorem det_one_sub_half_lowRank_pos {r D : ℕ} (U : Matrix (Fin r) (Fin D) ℝ)
    {S : Matrix (Fin r) (Fin r) ℝ} (hS : Sᵀ = -S) :
    0 < (1 - (1 / 2 : ℝ) • (U * Uᵀ * S)).det := by
  rw [show (1 / 2 : ℝ) • (U * Uᵀ * S) = U * ((1 / 2 : ℝ) • (Uᵀ * S)) by
      rw [Matrix.mul_smul, Matrix.mul_assoc], Matrix.det_one_sub_mul_comm,
    show ((1 / 2 : ℝ) • (Uᵀ * S)) * U = (1 / 2 : ℝ) • (Uᵀ * S * U) by rw [Matrix.smul_mul]]
  exact det_one_sub_smul_pos (transpose_lowRankSkewGen U hS) (1 / 2)

/-- Invertibility (`det ≠ 0`) of `1 - (1 / 2 : ℝ) • (U * Uᵀ * S)` for skew-symmetric `S`. -/
theorem det_one_sub_half_lowRank_ne_zero {r D : ℕ} (U : Matrix (Fin r) (Fin D) ℝ)
    {S : Matrix (Fin r) (Fin r) ℝ} (hS : Sᵀ = -S) :
    (1 - (1 / 2 : ℝ) • (U * Uᵀ * S)).det ≠ 0 := (det_one_sub_half_lowRank_pos U hS).ne'

/-- **Woodbury identity for low-rank skew-symmetric generators
(`neurips_sections/implementation.tex`, Eq. 14)** for skew-symmetric `S`. -/
theorem woodbury_one_sub_half_lowRank {r D : ℕ} (U : Matrix (Fin r) (Fin D) ℝ)
    {S : Matrix (Fin r) (Fin r) ℝ} (hS : Sᵀ = -S) :
    (1 - (1 / 2 : ℝ) • (Uᵀ * S * U))⁻¹ =
      1 + (1 / 2 : ℝ) • (Uᵀ * S * (1 - (1 / 2 : ℝ) • (U * Uᵀ * S))⁻¹ * U) := by
  set S' : Matrix (Fin r) (Fin r) ℝ := (1 / 2 : ℝ) • S
  set W : Matrix (Fin r) (Fin r) ℝ := 1 - U * Uᵀ * S'
  have hK_eq : (1 / 2 : ℝ) • (Uᵀ * S * U) = Uᵀ * S' * U := by
    simp only [S', Matrix.mul_smul, Matrix.smul_mul]
  have hW_eq : (1 / 2 : ℝ) • (U * Uᵀ * S) = U * Uᵀ * S' := by simp only [S', Matrix.mul_smul]
  have hR_eq : (1 / 2 : ℝ) • (Uᵀ * S * W⁻¹ * U) = Uᵀ * S' * W⁻¹ * U := by
    simp only [S', Matrix.mul_smul, Matrix.smul_mul]
  have hA : IsUnit (1 - Uᵀ * S' * U).det := isUnit_iff_ne_zero.mpr (by
    rw [← hK_eq]; exact (det_one_sub_smul_pos (transpose_lowRankSkewGen U hS) (1 / 2)).ne')
  have hW : IsUnit W.det := isUnit_iff_ne_zero.mpr (by
    dsimp only [W]; rw [← hW_eq]; exact det_one_sub_half_lowRank_ne_zero U hS)
  rw [hK_eq, show (1 - (1 / 2 : ℝ) • (U * Uᵀ * S)) = W by rw [hW_eq], hR_eq]
  have hmul : (1 - Uᵀ * S' * U) * (1 + Uᵀ * S' * W⁻¹ * U) = 1 := by
    have hdiff : Uᵀ * S' * W⁻¹ * U - (Uᵀ * S' * U) * (Uᵀ * S' * W⁻¹ * U) =
        Uᵀ * S' * (W * W⁻¹) * U := by
      dsimp only [W]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc]
    calc (1 - Uᵀ * S' * U) * (1 + Uᵀ * S' * W⁻¹ * U) =
          1 - Uᵀ * S' * U + (Uᵀ * S' * W⁻¹ * U - (Uᵀ * S' * U) * (Uᵀ * S' * W⁻¹ * U)) := by
          simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
      _ = 1 - Uᵀ * S' * U + Uᵀ * S' * U := by
          rw [hdiff, Matrix.mul_nonsing_inv W hW, Matrix.mul_one]
      _ = 1 := sub_add_cancel _ _
  have hinv := congrArg ((1 - Uᵀ * S' * U)⁻¹ * ·) hmul
  rw [mul_one, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA, one_mul] at hinv; exact hinv.symm

/-- Specialization of `woodbury_one_sub_half_lowRank` to `S = M - Mᵀ` (Eqs. 13–14). -/
theorem woodbury_one_sub_half_sub_transpose {r D : ℕ} (U : Matrix (Fin r) (Fin D) ℝ)
    (M : Matrix (Fin r) (Fin r) ℝ) :
    (1 - (1 / 2 : ℝ) • (Uᵀ * (M - Mᵀ) * U))⁻¹ =
      1 + (1 / 2 : ℝ) • (Uᵀ * (M - Mᵀ) * (1 - (1 / 2 : ℝ) • (U * Uᵀ * (M - Mᵀ)))⁻¹ * U) :=
  woodbury_one_sub_half_lowRank U (transpose_sub_transpose M)

/-- **Algorithm 3 algebraic single-step update (`appendix/lie-integration.tex`,
`\label{alg:change-of-basis-cayley}`)** via $G = U U^\top$ and $(I_r - \frac{1}{2} G S)^{-1}$. -/
noncomputable def algChangeOfBasisCayleyStep {r D : ℕ} (U : Matrix (Fin r) (Fin D) ℝ)
    (S : Matrix (Fin r) (Fin r) ℝ) (ϕ : Fin D → ℝ) : Fin D → ℝ :=
  let y : Fin D → ℝ := ϕ + (1 / 2 : ℝ) • (Uᵀ *ᵥ (S *ᵥ (U *ᵥ ϕ)))
  y + (1 / 2 : ℝ) • (Uᵀ *ᵥ (S *ᵥ ((1 - (1 / 2 : ℝ) • ((U * Uᵀ) * S))⁻¹ *ᵥ (U *ᵥ y))))

/-- Definitional expansion of `algChangeOfBasisCayleyStep`. -/
theorem algChangeOfBasisCayleyStep_def {r D : ℕ} (U : Matrix (Fin r) (Fin D) ℝ)
    (S : Matrix (Fin r) (Fin r) ℝ) (ϕ : Fin D → ℝ) :
    algChangeOfBasisCayleyStep U S ϕ =
      (ϕ + (1 / 2 : ℝ) • (Uᵀ *ᵥ (S *ᵥ (U *ᵥ ϕ)))) +
        (1 / 2 : ℝ) • (Uᵀ *ᵥ (S *ᵥ ((1 - (1 / 2 : ℝ) • (U * Uᵀ * S))⁻¹ *ᵥ
          (U *ᵥ (ϕ + (1 / 2 : ℝ) • (Uᵀ *ᵥ (S *ᵥ (U *ᵥ ϕ)))))))) := by
  unfold algChangeOfBasisCayleyStep; rfl

/-- **Exact equivalence of Algorithm 3 and the $D \times D$ Cayley step
(`appendix/lie-integration.tex`, Alg. 3)**. -/
theorem algChangeOfBasisCayleyStep_eq_cayleyStep {r D : ℕ} (U : Matrix (Fin r) (Fin D) ℝ)
    {S : Matrix (Fin r) (Fin r) ℝ} (hS : Sᵀ = -S) (ϕ : Fin D → ℝ) :
    algChangeOfBasisCayleyStep U S ϕ = cayleyStep (Uᵀ * S * U) 1 *ᵥ ϕ := by
  set y : Fin D → ℝ := (1 + (1 / 2 : ℝ) • (Uᵀ * S * U)) *ᵥ ϕ
  have hy : ϕ + (1 / 2 : ℝ) • (Uᵀ *ᵥ (S *ᵥ (U *ᵥ ϕ))) = y := by
    simp only [y, add_mulVec, one_mulVec, smul_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  rw [algChangeOfBasisCayleyStep_def, hy, show y + (1 / 2 : ℝ) •
      (Uᵀ *ᵥ (S *ᵥ ((1 - (1 / 2 : ℝ) • (U * Uᵀ * S))⁻¹ *ᵥ (U *ᵥ y)))) =
      (1 + (1 / 2 : ℝ) • (Uᵀ * S * (1 - (1 / 2 : ℝ) • (U * Uᵀ * S))⁻¹ * U)) *ᵥ y by
    simp only [add_mulVec, one_mulVec, smul_mulVec, mulVec_mulVec, Matrix.mul_assoc],
    ← woodbury_one_sub_half_lowRank U hS]
  simp only [y, cayleyStep_def, one_div, mulVec_mulVec]

/-- Time-step scaling compatibility for Algorithm 3 (`\hat{U} = \sqrt{\Delta t}\,U`). -/
theorem cayleyStep_sqrt_smul {r D : ℕ} (U : Matrix (Fin r) (Fin D) ℝ)
    (S : Matrix (Fin r) (Fin r) ℝ) {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    cayleyStep ((Real.sqrt Δt • U)ᵀ * S * (Real.sqrt Δt • U)) 1 = cayleyStep (Uᵀ * S * U) Δt := by
  have hscale : (Real.sqrt Δt • U)ᵀ * S * (Real.sqrt Δt • U) = Δt • (Uᵀ * S * U) := by
    simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hΔt]
  rw [hscale, cayleyStep_def, cayleyStep_def,
    show ((1 : ℝ) / 2) • (Δt • (Uᵀ * S * U)) = (Δt / 2) • (Uᵀ * S * U) by
      rw [smul_smul]; congr 1; ring]

/-- **Algorithm 3 quadrature-normalized single-step update (`appendix/lie-integration.tex`,
`\label{alg:change-of-basis-cayley}`, lines 22–31)** with explicit $1 / D$ quadrature weights. -/
noncomputable def algChangeOfBasisCayleyQuadStep {r D : ℕ} (U : Matrix (Fin r) (Fin D) ℝ)
    (S : Matrix (Fin r) (Fin r) ℝ) (ϕ : Fin D → ℝ) : Fin D → ℝ :=
  let G : Matrix (Fin r) (Fin r) ℝ := (1 / (D : ℝ)) • (U * Uᵀ)
  let c : Fin r → ℝ := (1 / (D : ℝ)) • (U *ᵥ ϕ)
  let y : Fin D → ℝ := ϕ + (1 / 2 : ℝ) • (Uᵀ *ᵥ (S *ᵥ c))
  let c_tilde : Fin r → ℝ := (1 / (D : ℝ)) • (U *ᵥ y)
  let w : Fin r → ℝ := S *ᵥ ((1 - (1 / 2 : ℝ) • (G * S))⁻¹ *ᵥ c_tilde)
  y + (1 / 2 : ℝ) • (Uᵀ *ᵥ w)

/-- Definitional expansion of `algChangeOfBasisCayleyQuadStep`. -/
theorem algChangeOfBasisCayleyQuadStep_def {r D : ℕ} (U : Matrix (Fin r) (Fin D) ℝ)
    (S : Matrix (Fin r) (Fin r) ℝ) (ϕ : Fin D → ℝ) :
    algChangeOfBasisCayleyQuadStep U S ϕ =
      let G : Matrix (Fin r) (Fin r) ℝ := (1 / (D : ℝ)) • (U * Uᵀ)
      let c : Fin r → ℝ := (1 / (D : ℝ)) • (U *ᵥ ϕ)
      let y : Fin D → ℝ := ϕ + (1 / 2 : ℝ) • (Uᵀ *ᵥ (S *ᵥ c))
      let c_tilde : Fin r → ℝ := (1 / (D : ℝ)) • (U *ᵥ y)
      let w : Fin r → ℝ := S *ᵥ ((1 - (1 / 2 : ℝ) • (G * S))⁻¹ *ᵥ c_tilde)
      y + (1 / 2 : ℝ) • (Uᵀ *ᵥ w) := by unfold algChangeOfBasisCayleyQuadStep; rfl

/-- Positive determinant of the quadrature-weighted Woodbury matrix in Algorithm 3 for `0 < D`
and skew-symmetric `S`. -/
theorem det_algChangeOfBasisCayleyQuad_pos {r D : ℕ} (hD : 0 < D)
    (U : Matrix (Fin r) (Fin D) ℝ) {S : Matrix (Fin r) (Fin r) ℝ} (hS : Sᵀ = -S) :
    0 < (1 - (1 / 2 : ℝ) • (((1 / (D : ℝ)) • (U * Uᵀ)) * S)).det := by
  have hsq : (1 / Real.sqrt D) * (1 / Real.sqrt D) = 1 / (D : ℝ) := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (Nat.cast_pos.mpr hD).le]
  rw [show ((1 / (D : ℝ)) • (U * Uᵀ)) * S =
      ((1 / Real.sqrt D) • U) * ((1 / Real.sqrt D) • U)ᵀ * S by
    simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]]
  exact det_one_sub_half_lowRank_pos ((1 / Real.sqrt D) • U) hS

/-- **Reduction of `algChangeOfBasisCayleyQuadStep` to `algChangeOfBasisCayleyStep`
(`appendix/lie-integration.tex`, lines 22–31)** for `0 < D`. -/
theorem algChangeOfBasisCayleyQuadStep_eq {r D : ℕ} (hD : 0 < D)
    (U : Matrix (Fin r) (Fin D) ℝ) (S : Matrix (Fin r) (Fin r) ℝ) (ϕ : Fin D → ℝ) :
    algChangeOfBasisCayleyQuadStep U S ϕ =
      algChangeOfBasisCayleyStep ((1 / Real.sqrt D) • U) S ϕ := by
  have hsq : (1 / Real.sqrt D) * (1 / Real.sqrt D) = 1 / (D : ℝ) := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (Nat.cast_pos.mpr hD).le]
  rw [algChangeOfBasisCayleyQuadStep_def, algChangeOfBasisCayleyStep_def]
  simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_mulVec, mulVec_smul,
    smul_smul, hsq]

/-- **Exact preservation of the $1 / D$ quadrature inner product by Algorithm 3
(`appendix/lie-integration.tex`, `\label{alg:change-of-basis-cayley}`)** for `0 < D` and
skew-symmetric `S`. -/
theorem algChangeOfBasisCayleyQuadStep_quad_inner {r D : ℕ} (hD : 0 < D)
    (U : Matrix (Fin r) (Fin D) ℝ) {S : Matrix (Fin r) (Fin r) ℝ} (hS : Sᵀ = -S)
    (ϕ₁ ϕ₂ : Fin D → ℝ) :
    (1 / (D : ℝ)) * (∑ j : Fin D,
        algChangeOfBasisCayleyQuadStep U S ϕ₁ j * algChangeOfBasisCayleyQuadStep U S ϕ₂ j) =
      (1 / (D : ℝ)) * ∑ j : Fin D, ϕ₁ j * ϕ₂ j := by
  set U' : Matrix (Fin r) (Fin D) ℝ := (1 / Real.sqrt D) • U
  rw [algChangeOfBasisCayleyQuadStep_eq hD U S ϕ₁, algChangeOfBasisCayleyQuadStep_eq hD U S ϕ₂,
    algChangeOfBasisCayleyStep_eq_cayleyStep U' hS ϕ₁,
    algChangeOfBasisCayleyStep_eq_cayleyStep U' hS ϕ₂]
  have hinner := inner_cayleyStep (transpose_lowRankSkewGen U' hS) 1
    (WithLp.toLp 2 ϕ₂) (WithLp.toLp 2 ϕ₁)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toLpLin_apply] at hinner
  rw [hinner]

end CayleyAndWoodbury

/-! ### 2. Multichannel Hilbert Space $H_C = L^2(\Omega, \mathbb{R}^C)$ -/

section Multichannel

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {C : ℕ}

/-- **Multichannel $L^2$ inner product (`appendix/lie-integration.tex`, Eq. 43)**:
on $H_C = L^2(\Omega, \mathbb{R}^C)$, $\langle f, g \rangle = \sum_{c=1}^C \int f_c(x) g_c(x)$. -/
theorem l2_multichannel_inner_eq_sum (f g : Lp (EuclideanSpace ℝ (Fin C)) 2 μ) :
    ⟪f, g⟫_ℝ = ∑ c : Fin C, ∫ x, f x c * g x c ∂μ := by
  have hcoord : ∀ (h : Lp (EuclideanSpace ℝ (Fin C)) 2 μ) (c : Fin C),
      MemLp (fun x ↦ h x c) 2 μ := fun h c ↦
    (EuclideanSpace.proj c : EuclideanSpace ℝ (Fin C) →L[ℝ] ℝ).comp_memLp' (Lp.memLp h)
  have hint : ∀ c : Fin C, Integrable (fun x ↦ f x c * g x c) μ := fun c ↦
    (hcoord f c).integrable_mul (hcoord g c)
  have heq : (fun x ↦ ⟪f x, g x⟫_ℝ) = fun x ↦ ∑ c : Fin C, f x c * g x c := by
    ext x; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
  rw [L2.inner_def, heq, integral_finsetSum _ fun c _ ↦ hint c]

/-- Squared norm on $H_C = L^2(\Omega, \mathbb{R}^C)$ as a channel sum of spatial $L^2$ energies. -/
theorem l2_multichannel_norm_sq_eq_sum (f : Lp (EuclideanSpace ℝ (Fin C)) 2 μ) :
    ‖f‖ ^ 2 = ∑ c : Fin C, ∫ x, (f x c) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, l2_multichannel_inner_eq_sum]
  exact Finset.sum_congr rfl fun c _ ↦ integral_congr_ae (ae_of_all _ fun x ↦ (sq (f x c)).symm)

/-- Elements of $\mathcal{SO}(HS)$ on $H_C = L^2(\Omega, \mathbb{R}^C)$ preserve the channel-summed
inner product (`appendix/lie-integration.tex`, Sec. C.1). -/
theorem inner_multichannel_of_mem_soHS
    {Q : Lp (EuclideanSpace ℝ (Fin C)) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ (Fin C)) 2 μ}
    (hQ : Q ∈ soHS (Lp (EuclideanSpace ℝ (Fin C)) 2 μ))
    (f g : Lp (EuclideanSpace ℝ (Fin C)) 2 μ) :
    (∑ c : Fin C, ∫ x, (Q f) x c * (Q g) x c ∂μ) = ∑ c : Fin C, ∫ x, f x c * g x c ∂μ := by
  rw [← l2_multichannel_inner_eq_sum, ← l2_multichannel_inner_eq_sum, inner_of_mem_soHS hQ]

end Multichannel

/-! ### 3. Isotropic Power-Law Prior and Stratified-with-Tail Estimator -/

section PowerLawAndStratifiedEstimator

/-- **Isotropic power-law frequency weight (`appendix/experimental-details.tex`, Eq. 46)**:
$w_\alpha(k) = \left(1 + \sum_{j=1}^d k_j^2\right)^{-\alpha}$ for $k \in \mathbb{Z}^d$. -/
noncomputable def powerLawWeight (d : ℕ) (α : ℝ) (k : Fin d → ℤ) : ℝ :=
  (1 + ∑ j : Fin d, ((k j : ℝ) ^ 2)) ^ (-α)

/-- Definitional expansion of `powerLawWeight`. -/
theorem powerLawWeight_def (d : ℕ) (α : ℝ) (k : Fin d → ℤ) :
    powerLawWeight d α k = (1 + ∑ j : Fin d, ((k j : ℝ) ^ 2)) ^ (-α) := by
  unfold powerLawWeight; rfl

/-- `powerLawWeight d α k` is strictly positive for all `d`, `α`, and `k`. -/
theorem powerLawWeight_pos (d : ℕ) (α : ℝ) (k : Fin d → ℤ) : 0 < powerLawWeight d α k := by
  rw [powerLawWeight_def]
  exact Real.rpow_pos_of_pos
    (add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (-α)

private lemma summable_one_add_sq_int_rpow {β : ℝ} (hβ : 1 / 2 < β) :
    Summable (fun m : ℤ ↦ (1 + (m : ℝ) ^ 2) ^ (-β)) := by
  have hβ0 : 0 ≤ β := by linarith
  have hnat : Summable (fun n : ℕ ↦ (1 + (n : ℝ) ^ 2) ^ (-β)) := by
    have hp : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 * β)) :=
      Real.summable_one_div_nat_rpow.mpr (by linarith)
    have h0 : Summable (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun n hn ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_singleton.mpr h) hn
    refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (by positivity) _) (fun n ↦ ?_)
      (hp.add h0)
    by_cases hn : n = 0
    · subst hn
      have hpos : 0 ≤ 1 / (0 : ℝ) ^ (2 * β) := div_nonneg zero_le_one (Real.rpow_nonneg le_rfl _)
      have hlhs : (1 + ((0 : ℕ) : ℝ) ^ 2) ^ (-β) = 1 := by norm_num
      have hrhs : (1 / ((0 : ℕ) : ℝ) ^ (2 * β)) + (if (0 : ℕ) = 0 then (1 : ℝ) else 0) =
          1 / (0 : ℝ) ^ (2 * β) + 1 := by simp
      rw [hlhs, hrhs]; linarith
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [hn, ↓reduceIte, add_zero, one_div]
      rw [Real.rpow_neg (by positivity), ← Real.rpow_neg hn_pos.le,
        show -(2 * β) = (2 : ℝ) * (-β) by ring, Real.rpow_mul hn_pos.le, Real.rpow_two,
        Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) β)
        (Real.rpow_le_rpow (by positivity) (by linarith) hβ0)
  exact Summable.of_nat_of_neg (by simpa using hnat) (by simpa [neg_sq] using hnat)

private lemma summable_prod_fin {f : ℤ → ℝ} (hf0 : ∀ m, 0 ≤ f m) (hf : Summable f) :
    ∀ d : ℕ, Summable (fun k : Fin d → ℤ ↦ ∏ j : Fin d, f (k j))
  | 0 => Summable.of_finite
  | d + 1 => by
      have hmul : Summable (fun p : ℤ × (Fin d → ℤ) ↦ f p.1 * ∏ j : Fin d, f (p.2 j)) :=
        Summable.mul_of_nonneg hf (summable_prod_fin hf0 hf d) (fun _ ↦ hf0 _)
          (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ hf0 _)
      let e : ℤ × (Fin d → ℤ) ≃ (Fin (d + 1) → ℤ) :=
        { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun k ↦ (k 0, Fin.tail k)
          left_inv := fun p ↦ by ext <;> simp, right_inv := fun k ↦ Fin.cons_self_tail k }
      rw [← e.summable_iff]; exact hmul.congr fun p ↦ by simp [e, Fin.prod_univ_succ]

/-- **Summability of the isotropic power-law weights (`appendix/experimental-details.tex`,
Eq. 46)**: for $\alpha > d / 2$, $\sum_{k \in \mathbb{Z}^d} (1 + \|k\|_2^2)^{-\alpha} < \infty$. -/
theorem summable_powerLawWeight {d : ℕ} {α : ℝ} (hα : (d : ℝ) / 2 < α) :
    Summable (powerLawWeight d α) := by
  cases d with
  | zero => exact Summable.of_finite
  | succ n =>
      set N : ℕ := n + 1; have hN_pos : (0 : ℝ) < N := by positivity
      set β : ℝ := α / N
      have hβ : 1 / 2 < β := by dsimp [β]; rw [div_lt_div_iff₀ (by positivity) hN_pos]; linarith
      have hdom : Summable (fun k : Fin N → ℤ ↦ ∏ j : Fin N, (1 + (k j : ℝ) ^ 2) ^ (-β)) :=
        summable_prod_fin (fun _ ↦ Real.rpow_nonneg (by positivity) _)
          (summable_one_add_sq_int_rpow hβ) N
      refine Summable.of_nonneg_of_le (fun k ↦ (powerLawWeight_pos N α k).le) (fun k ↦ ?_) hdom
      set B : ℝ := 1 + ∑ i : Fin N, ((k i : ℝ) ^ 2)
      have hB_pos : 0 < B :=
        add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      rw [← show (∏ _j : Fin N, B ^ (-β)) = powerLawWeight N α k by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
          ← Real.rpow_mul hB_pos.le, show -β * (N : ℝ) = -α by dsimp [β]; field_simp [hN_pos.ne'],
          powerLawWeight_def]]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg hB_pos.le _) fun j _ ↦ ?_
      have hj_le : 1 + (k j : ℝ) ^ 2 ≤ B := by
        dsimp [B]; linarith [Finset.single_le_sum (fun i _ ↦ sq_nonneg (k i : ℝ)) (mem_univ j)]
      rw [Real.rpow_neg hB_pos.le, Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) β)
        (Real.rpow_le_rpow (by positivity) hj_le (by linarith))

/-- Partition function $Z_\alpha = \sum_{k \in \mathbb{Z}^d} (1 + \|k\|_2^2)^{-\alpha}$ (Eq. 46). -/
noncomputable def powerLawPartition (d : ℕ) (α : ℝ) : ℝ := ∑' k : Fin d → ℤ, powerLawWeight d α k

/-- Definitional expansion of `powerLawPartition`. -/
theorem powerLawPartition_def (d : ℕ) (α : ℝ) :
    powerLawPartition d α = ∑' k : Fin d → ℤ, powerLawWeight d α k := by
  unfold powerLawPartition; rfl

/-- Positivity `0 < Z_α` of the isotropic power-law partition function when `α > d / 2`. -/
theorem powerLawPartition_pos {d : ℕ} {α : ℝ} (hα : (d : ℝ) / 2 < α) :
    0 < powerLawPartition d α :=
  (summable_powerLawWeight hα).tsum_pos (fun k ↦ (powerLawWeight_pos d α k).le) 0
    (powerLawWeight_pos d α 0)

/-- **Normalized multichannel isotropic power-law index prior (`appendix/experimental-details.tex`,
Eq. 46)**: $p(k, c) = \frac{1}{C Z_\alpha} (1 + \|k\|_2^2)^{-\alpha}$. -/
noncomputable def isotropicPowerLawPrior (d C : ℕ) (α : ℝ) (kc : (Fin d → ℤ) × Fin C) : ℝ :=
  (1 / ((C : ℝ) * powerLawPartition d α)) * powerLawWeight d α kc.1

/-- Definitional expansion of `isotropicPowerLawPrior`. -/
theorem isotropicPowerLawPrior_def (d C : ℕ) (α : ℝ) (kc : (Fin d → ℤ) × Fin C) :
    isotropicPowerLawPrior d C α kc =
      (1 / ((C : ℝ) * powerLawPartition d α)) * powerLawWeight d α kc.1 := by
  unfold isotropicPowerLawPrior; rfl

/-- For `0 < C` and `α > d / 2`, `isotropicPowerLawPrior d C α` is a probability mass function. -/
theorem tsum_isotropicPowerLawPrior_eq_one {d C : ℕ} {α : ℝ} (hC : 0 < C)
    (hα : (d : ℝ) / 2 < α) :
    (∀ kc, 0 ≤ isotropicPowerLawPrior d C α kc) ∧
      (∑' kc : (Fin d → ℤ) × Fin C, isotropicPowerLawPrior d C α kc) = 1 := by
  have hZ : 0 < powerLawPartition d α := powerLawPartition_pos hα
  have hC_pos : (0 : ℝ) < C := Nat.cast_pos.mpr hC
  refine ⟨fun kc ↦ mul_nonneg (div_nonneg zero_le_one (mul_pos hC_pos hZ).le)
    (powerLawWeight_pos d α kc.1).le, ?_⟩
  have hsum_prod : Summable (isotropicPowerLawPrior d C α) :=
    (Summable.mul_of_nonneg ((summable_powerLawWeight hα).mul_left _)
      (Summable.of_finite (f := fun _ : Fin C ↦ (1 : ℝ)))
      (fun k ↦ mul_nonneg (div_nonneg zero_le_one (mul_pos hC_pos hZ).le)
        (powerLawWeight_pos d α k).le)
      (fun _ ↦ zero_le_one)).congr fun kc ↦ by rw [isotropicPowerLawPrior_def, mul_one]
  rw [hsum_prod.tsum_prod]
  have hinner : ∀ k : Fin d → ℤ, (∑' _c : Fin C, isotropicPowerLawPrior d C α (k, _c)) =
      (1 / powerLawPartition d α) * powerLawWeight d α k := fun k ↦ by
    rw [tsum_fintype]; simp_rw [isotropicPowerLawPrior_def]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hC_pos.ne', hZ.ne']
  simp_rw [hinner]; rw [tsum_mul_left, ← powerLawPartition_def, one_div_mul_cancel hZ.ne']

/-- **Population decomposition of the stratified-with-tail estimator
(`appendix/experimental-details.tex`, Eq. 47)**. -/
theorem unbiased_stratified_tail_estimator {ι : Type*} [DecidableEq ι] {p : ι → ℝ}
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑' i : ι, p i = 1) (S : Finset ι) {f : ι → ℝ}
    (hf : ∃ M : ℝ, ∀ i : ι, |f i| ≤ M) :
    (∑ i ∈ S, p i * f i) + ∑' i : ι, p i * (if i ∈ S then 0 else f i) = ∑' i : ι, p i * f i := by
  have hp : Summable p := by
    by_contra hnot; exact zero_ne_one ((tsum_eq_zero_of_not_summable hnot).symm.trans hp_sum)
  obtain ⟨M, hM⟩ := hf; set B : ℝ := max M 0
  have hhead_raw : HasSum (fun i : ι ↦ if i ∈ S then p i * f i else 0)
      (∑ i ∈ S, if i ∈ S then p i * f i else 0) :=
    hasSum_sum_of_ne_finset_zero fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi
  have hhead_hasSum : HasSum (fun i : ι ↦ if i ∈ S then p i * f i else 0)
      (∑ i ∈ S, p i * f i) := by
    rwa [Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd hi h] at hhead_raw
  have htail_sum : Summable (fun i : ι ↦ p i * (if i ∈ S then 0 else f i)) := by
    refine Summable.of_norm_bounded (hp.mul_left B) fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nonneg i), mul_comm B]
    refine mul_le_mul_of_nonneg_left ?_ (hp_nonneg i)
    split_ifs
    · rw [abs_zero]; exact le_max_right M 0
    · exact (hM i).trans (le_max_left M 0)
  rw [← hhead_hasSum.tsum_eq, ← hhead_hasSum.summable.tsum_add htail_sum]
  exact tsum_congr fun i ↦ by by_cases hi : i ∈ S <;> simp [hi]

/-- **$N_\tau$-sample empirical stratified-with-tail estimator
(`appendix/experimental-details.tex`, Eq. 47, lines 27–31)**. -/
noncomputable def stratifiedTailEstimator {ι Ω_s : Type*} [DecidableEq ι]
    (p f : ι → ℝ) (S : Finset ι) {N : ℕ} (idx : Fin N → Ω_s → ι) (ω : Ω_s) : ℝ :=
  (∑ i ∈ S, p i * f i) + (1 / (N : ℝ)) * ∑ k : Fin N, if idx k ω ∈ S then 0 else f (idx k ω)

/-- Definitional expansion of `stratifiedTailEstimator`. -/
theorem stratifiedTailEstimator_def {ι Ω_s : Type*} [DecidableEq ι]
    (p f : ι → ℝ) (S : Finset ι) {N : ℕ} (idx : Fin N → Ω_s → ι) (ω : Ω_s) :
    stratifiedTailEstimator p f S idx ω =
      (∑ i ∈ S, p i * f i) +
        (1 / (N : ℝ)) * ∑ k : Fin N, if idx k ω ∈ S then 0 else f (idx k ω) := by
  unfold stratifiedTailEstimator; rfl

private lemma integrable_sum_real {ι Ω_s : Type*} [MeasurableSpace Ω_s] {ℙ : Measure Ω_s}
    (s : Finset ι) {F : ι → Ω_s → ℝ} (hF : ∀ i ∈ s, Integrable (F i) ℙ) :
    Integrable (fun ω ↦ ∑ i ∈ s, F i ω) ℙ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      exact ((hF a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))).congr
        (ae_of_all _ fun ω ↦ by simp [Finset.sum_insert ha])

/-- **Unbiasedness and $\sigma_{\mathrm{tail}}^2 / N$ variance scaling of the stratified-with-tail
estimator for uncorrelated tail draws (`appendix/experimental-details.tex`, lines 26–31)**. -/
theorem stratifiedTailEstimator_uncorrelated_mean_and_variance
    {ι Ω_s : Type*} [DecidableEq ι] [MeasurableSpace Ω_s] {ℙ : Measure Ω_s}
    [IsProbabilityMeasure ℙ] (p f : ι → ℝ) (S : Finset ι) {N : ℕ} (hN : 0 < N)
    (idx : Fin N → Ω_s → ι) {μ_tail σ_tail_sq : ℝ}
    (hLp : ∀ k : Fin N, MemLp (fun ω ↦ if idx k ω ∈ S then (0 : ℝ) else f (idx k ω)) 2 ℙ)
    (hmean : ∀ k : Fin N, (∫ ω, (if idx k ω ∈ S then (0 : ℝ) else f (idx k ω)) ∂ℙ) = μ_tail)
    (hvar : ∀ k : Fin N,
      (∫ ω, ((if idx k ω ∈ S then (0 : ℝ) else f (idx k ω)) - μ_tail) ^ 2 ∂ℙ) = σ_tail_sq)
    (horth : ∀ k l : Fin N, k ≠ l →
      (∫ ω, ((if idx k ω ∈ S then (0 : ℝ) else f (idx k ω)) - μ_tail) *
        ((if idx l ω ∈ S then (0 : ℝ) else f (idx l ω)) - μ_tail) ∂ℙ) = 0) :
    (∫ ω, stratifiedTailEstimator p f S idx ω ∂ℙ) = (∑ i ∈ S, p i * f i) + μ_tail ∧
      (∫ ω, (stratifiedTailEstimator p f S idx ω - ((∑ i ∈ S, p i * f i) + μ_tail)) ^ 2 ∂ℙ) =
        σ_tail_sq / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set T : Fin N → Ω_s → ℝ := fun k ω ↦ if idx k ω ∈ S then 0 else f (idx k ω)
  have hT_int : ∀ k : Fin N, Integrable (T k) ℙ := fun k ↦ (hLp k).integrable one_le_two
  refine ⟨?_, ?_⟩
  · simp only [stratifiedTailEstimator_def]
    rw [integral_add (integrable_const _) ((integrable_sum_real _ fun k _ ↦ hT_int k).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_finsetSum _ fun k _ ↦ hT_int k, Finset.sum_congr rfl fun k _ ↦ hmean k,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN_pos.ne']
  · set C : Fin N → Ω_s → ℝ := fun k ω ↦ T k ω - μ_tail
    have hC_lp : ∀ k : Fin N, MemLp (C k) 2 ℙ := fun k ↦ (hLp k).sub (memLp_const μ_tail)
    have hprod_int : ∀ k l : Fin N, Integrable (fun ω ↦ C k ω * C l ω) ℙ := fun k l ↦
      (hC_lp k).integrable_mul (hC_lp l)
    have hdiff : ∀ ω : Ω_s,
        stratifiedTailEstimator p f S idx ω - ((∑ i ∈ S, p i * f i) + μ_tail) =
          (1 / (N : ℝ)) * ∑ k : Fin N, C k ω := fun ω ↦ by
      simp only [stratifiedTailEstimator_def, C, T, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN_pos.ne']; ring
    have hsq : (fun ω : Ω_s ↦
        (stratifiedTailEstimator p f S idx ω - ((∑ i ∈ S, p i * f i) + μ_tail)) ^ 2) =
        fun ω ↦ (1 / (N : ℝ)) ^ 2 * ∑ k : Fin N, ∑ l : Fin N, C k ω * C l ω := by
      ext ω; rw [hdiff ω, mul_pow, sq (∑ k : Fin N, C k ω), Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
    rw [hsq, integral_const_mul,
      integral_finsetSum _ fun k _ ↦ integrable_sum_real _ fun l _ ↦ hprod_int k l]
    have hrow : ∀ k : Fin N, (∫ ω, ∑ l : Fin N, C k ω * C l ω ∂ℙ) = σ_tail_sq := fun k ↦ by
      rw [integral_finsetSum _ fun l _ ↦ hprod_int k l, Finset.sum_eq_single k]
      · simpa [C, T, sq] using hvar k
      · intro l _ hlk; exact horth k l hlk.symm
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [Finset.sum_congr rfl fun k _ ↦ hrow k, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN_pos.ne']

/-- Non-vacuous concrete 2-point Bernoulli product-space witness instantiating
`stratifiedTailEstimator_uncorrelated_mean_and_variance` and `unbiased_stratified_tail_estimator`
with mean `1 / 2` and positive variance `1 / 8`. -/
theorem exists_stratifiedTailEstimator_witness :
    ∃ (ℙ : Measure (Fin 2 × Fin 2)) (_ : IsProbabilityMeasure ℙ),
      let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
      let f : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
      let S : Finset (Fin 2) := {0}
      let idx : Fin 2 → Fin 2 × Fin 2 → Fin 2 := fun k ω ↦ if k = 0 then ω.1 else ω.2
      (∫ ω, stratifiedTailEstimator p f S idx ω ∂ℙ) = (∑' i : Fin 2, p i * f i) ∧
        (∑' i : Fin 2, p i * f i) = 1 / 2 ∧
        (∫ ω, (stratifiedTailEstimator p f S idx ω - ∑' i : Fin 2, p i * f i) ^ 2 ∂ℙ) = 1 / 8 := by
  let ℙ : Measure (Fin 2 × Fin 2) := ((4 : ℝ≥0∞)⁻¹) • Measure.count
  have h4 : (4 : ℝ≥0∞)⁻¹ * 4 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hprob : IsProbabilityMeasure ℙ := ⟨by simp [ℙ, Measure.count_univ, Fintype.card_fin, h4]⟩
  refine ⟨ℙ, hprob, ?_⟩
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 2; let f : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  let S : Finset (Fin 2) := {0}
  let idx : Fin 2 → Fin 2 × Fin 2 → Fin 2 := fun k ω ↦ if k = 0 then ω.1 else ω.2
  have hint_count : ∀ h : Fin 2 × Fin 2 → ℝ, (∫ ω, h ω ∂ℙ) = (1 / 4 : ℝ) * ∑ ω, h ω := fun h ↦ by
    rw [integral_fintype Integrable.of_finite]
    simp only [ℙ, Measure.real_def, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one,
      ENNReal.toReal_inv, show (4 : ℝ≥0∞).toReal = (4 : ℝ) by norm_num, ← Finset.mul_sum, one_div]
  have htsum_pf : (∑' i : Fin 2, p i * f i) = 1 / 2 := by
    rw [tsum_fintype]; norm_num [p, f, Fin.sum_univ_two]
  have hunb := unbiased_stratified_tail_estimator (p := p) (f := f) (fun _ ↦ by norm_num [p])
    (by rw [tsum_fintype]; norm_num [p, Fin.sum_univ_two]) S
    ⟨1, fun i ↦ by fin_cases i <;> norm_num [f]⟩
  have htail : (∑' i : Fin 2, p i * (if i ∈ S then 0 else f i)) = 1 / 2 := by
    rw [tsum_fintype]; norm_num [p, f, S, Fin.sum_univ_two]
  rw [htail] at hunb
  have hmv := stratifiedTailEstimator_uncorrelated_mean_and_variance (ℙ := ℙ) p f S
    (by decide : 0 < 2) idx (μ_tail := 1 / 2) (σ_tail_sq := 1 / 4)
    (fun k ↦ MemLp.of_bound (Measurable.of_discrete.aestronglyMeasurable) 1
      (ae_of_all _ fun ω ↦ by dsimp only [f]; rw [Real.norm_eq_abs]; split_ifs <;> norm_num))
    (fun k ↦ by rw [hint_count]; fin_cases k <;>
      norm_num [idx, f, S, Fintype.sum_prod_type, Fin.sum_univ_two])
    (fun k ↦ by rw [hint_count]; fin_cases k <;>
      norm_num [idx, f, S, Fintype.sum_prod_type, Fin.sum_univ_two])
    (fun k l hkl ↦ by
      rw [hint_count]; fin_cases k <;> fin_cases l
      · exact absurd rfl hkl
      · norm_num [idx, f, S, Fintype.sum_prod_type, Fin.sum_univ_two]
      · norm_num [idx, f, S, Fintype.sum_prod_type, Fin.sum_univ_two]
      · exact absurd rfl hkl)
  rw [hunb] at hmv
  exact ⟨hmv.1, htsum_pf, by rw [hmv.2]; norm_num⟩

end PowerLawAndStratifiedEstimator

end Papers.arxiv_2605_19959
