module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Vergara, "Normal-Direction Energy
   and Fourier Restriction for Convex Planar Curves", arXiv:2609.20643,
   https://arxiv.org/abs/2609.20643. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_20643/README.md.
-/

public import Papers.arxiv_2609_20643.GeneralL4
public import Papers.arxiv_2609_20643.FiniteType

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Nondegenerate Logarithmic Comparison (`cor:nondegenerate-logarithmic-bound`)

This module formalizes Corollary `cor:nondegenerate-logarithmic-bound` (Section 3.2,
`30_direct_general_RGM-EN.tex:312-399`, together with Tomas's circle estimate in
`10_intro_RGM-EN.tex:15-18, 108-121`) of `arXiv:2609.20643`:

- `rotatedLinMap`, `rotatedRect`, and `volume_rotatedRect_eq`: Euclidean plane rotation by an
  orthonormal frame `(unitVec θ₀, normalVec θ₀)` preserving 2D Lebesgue measure and Euclidean norm.
- `ConvexPlanarCurve.nondegenerateFiniteTypeData`, `nondegenerate_terminalScale_asymp`,
  `nondegenerate_logarithmic_bound` (Corollary `cor:nondegenerate-logarithmic-bound` in both global
  `1 + log R` and localized angular-arc `1 + log (1 + δ R^{1/2})` forms, in both `lintegral` and
  `eLpNorm` formulations), and `unitCircle_logarithmic_bound`.

All results are proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open scoped Real ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Set Filter

namespace Papers.arxiv_2609_20643

/-! ### 1. Rotated Planar Rectangles and Measure Preservation -/

/-- Measurable equivalence identifying `EuclideanSpace ℝ (Fin 2)` with `ℝ × ℝ`. -/
noncomputable def planeCoordEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

lemma planeCoordEquiv_apply (p : EuclideanSpace ℝ (Fin 2)) :
    planeCoordEquiv p = (p 0, p 1) := by rfl

lemma planeCoordEquiv_symm_apply (q : ℝ × ℝ) :
    planeCoordEquiv.symm q = planeVec q.1 q.2 := by
  ext i
  fin_cases i <;> simp [planeCoordEquiv, planeVec_def]

lemma measurePreserving_planeCoordEquiv :
    MeasurePreserving planeCoordEquiv volume volume :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2))

/-- Orthogonal frame map `p ↦ (p 0) • unitVec θ₀ + (p 1) • normalVec θ₀` on `ℝ²`. -/
noncomputable def rotatedLinMap (θ₀ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (LinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap (unitVec θ₀)) +
    (LinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap (normalVec θ₀))

lemma rotatedLinMap_apply (θ₀ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rotatedLinMap θ₀ p = (p 0) • unitVec θ₀ + (p 1) • normalVec θ₀ := by rfl

lemma norm_rotatedLinMap_apply (θ₀ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ‖rotatedLinMap θ₀ p‖ = ‖p‖ := by
  have hsq : ‖rotatedLinMap θ₀ p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [norm_sq_fin2, norm_sq_fin2, rotatedLinMap_apply]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitVec_def, normalVec_def,
      planeVec_zero, planeVec_one]
    have hsc := Real.sin_sq_add_cos_sq θ₀
    linear_combination ((p 0) ^ 2 + (p 1) ^ 2) * hsc
  nlinarith [norm_nonneg (rotatedLinMap θ₀ p), norm_nonneg p]

lemma det_rotatedLinMap (θ₀ : ℝ) : (rotatedLinMap θ₀).det = 1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hcol0 : rotatedLinMap θ₀ (b 0) = unitVec θ₀ := by
    ext i; simp [rotatedLinMap_apply, b, EuclideanSpace.basisFun_apply]
  have hcol1 : rotatedLinMap θ₀ (b 1) = normalVec θ₀ := by
    ext i; simp [rotatedLinMap_apply, b, EuclideanSpace.basisFun_apply]
  have hM : ∀ i j : Fin 2, LinearMap.toMatrix b b (rotatedLinMap θ₀) i j =
      (rotatedLinMap θ₀ (b j)) i := fun i j ↦ by simp [LinearMap.toMatrix_apply, b]
  rw [hM 0 0, hM 1 1, hM 0 1, hM 1 0, hcol0, hcol1]
  simp only [unitVec_def, normalVec_def, planeVec_zero, planeVec_one]
  have hsc := Real.sin_sq_add_cos_sq θ₀
  linarith

/-- Planar rectangle `{u • unitVec θ₀ + v • normalVec θ₀ : u ∈ I₁, v ∈ I₂}` in rotated coordinates.
-/
noncomputable def rotatedRect (θ₀ : ℝ) (I₁ I₂ : Set ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  rotatedLinMap θ₀ '' (planeCoordEquiv ⁻¹' (I₁ ×ˢ I₂))

lemma mem_rotatedRect_of_mem {θ₀ u v : ℝ} {I₁ I₂ : Set ℝ} (hu : u ∈ I₁) (hv : v ∈ I₂) :
    u • unitVec θ₀ + v • normalVec θ₀ ∈ rotatedRect θ₀ I₁ I₂ :=
  ⟨planeVec u v, by
    rw [mem_preimage, planeCoordEquiv_apply, planeVec_zero, planeVec_one, mem_prod]
    exact ⟨hu, hv⟩, by simp [rotatedLinMap_apply]⟩

lemma rotatedRect_eq_setOf (θ₀ : ℝ) (I₁ I₂ : Set ℝ) :
    rotatedRect θ₀ I₁ I₂ =
      {x : EuclideanSpace ℝ (Fin 2) |
        ⟪x, unitVec θ₀⟫_ℝ ∈ I₁ ∧ ⟪x, normalVec θ₀⟫_ℝ ∈ I₂} := by
  ext x
  simp only [rotatedRect, mem_image, mem_preimage, mem_prod, mem_ofPred_eq, planeCoordEquiv_apply]
  constructor
  · rintro ⟨p, ⟨hp0, hp1⟩, rfl⟩
    rw [rotatedLinMap_apply]
    have h0 : ⟪(p 0) • unitVec θ₀ + (p 1) • normalVec θ₀, unitVec θ₀⟫_ℝ = p 0 := by
      rw [inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq,
        norm_unitVec, one_pow, inner_normalVec_unitVec]
      simp
    have h1 : ⟪(p 0) • unitVec θ₀ + (p 1) • normalVec θ₀, normalVec θ₀⟫_ℝ = p 1 := by
      rw [inner_add_left, inner_smul_left, inner_smul_left, inner_unitVec_normalVec,
        real_inner_self_eq_norm_sq, norm_normalVec, one_pow]
      simp
    rw [h0, h1]
    exact ⟨hp0, hp1⟩
  · rintro ⟨hx0, hx1⟩
    refine ⟨planeVec ⟪x, unitVec θ₀⟫_ℝ ⟪x, normalVec θ₀⟫_ℝ, ?_, ?_⟩
    · rw [planeVec_zero, planeVec_one]; exact ⟨hx0, hx1⟩
    · rw [rotatedLinMap_apply, planeVec_zero, planeVec_one]
      ext i
      fin_cases i
      · change (⟪x, unitVec θ₀⟫_ℝ • unitVec θ₀ + ⟪x, normalVec θ₀⟫_ℝ • normalVec θ₀) 0 = x 0
        simp only [unitVec_def, normalVec_def, inner_fin2, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, planeVec_zero, planeVec_one]
        have hsc := Real.sin_sq_add_cos_sq θ₀
        linear_combination (x 0) * hsc
      · change (⟪x, unitVec θ₀⟫_ℝ • unitVec θ₀ + ⟪x, normalVec θ₀⟫_ℝ • normalVec θ₀) 1 = x 1
        simp only [unitVec_def, normalVec_def, inner_fin2, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, planeVec_zero, planeVec_one]
        have hsc := Real.sin_sq_add_cos_sq θ₀
        linear_combination (x 1) * hsc

lemma measurableSet_rotatedRect (θ₀ : ℝ) {I₁ I₂ : Set ℝ}
    (hI₁ : MeasurableSet I₁) (hI₂ : MeasurableSet I₂) :
    MeasurableSet (rotatedRect θ₀ I₁ I₂) := by
  rw [rotatedRect_eq_setOf]
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, unitVec θ₀⟫_ℝ) :=
    continuous_id.inner continuous_const
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, normalVec θ₀⟫_ℝ) :=
    continuous_id.inner continuous_const
  exact (hI₁.preimage hc0.measurable).inter (hI₂.preimage hc1.measurable)

lemma volume_rotatedRect_eq (θ₀ : ℝ) (I₁ I₂ : Set ℝ) :
    volume (rotatedRect θ₀ I₁ I₂) = volume I₁ * volume I₂ := by
  rw [rotatedRect, Measure.addHaar_image_linearMap volume (rotatedLinMap θ₀), det_rotatedLinMap]
  simp only [abs_one, ENNReal.ofReal_one]
  have hmp := measurePreserving_planeCoordEquiv
  rw [hmp.measure_preimage_emb planeCoordEquiv.measurableEmbedding, Measure.volume_eq_prod,
    Measure.prod_prod, one_mul]

/-! ### 2. Logarithmic Integral and $L^4$-Norm Helpers -/

private lemma lintegral_ofReal_norm_pow_four_eq_eLpNorm_pow
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℂ}
    (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 4) ∂μ = (eLpNorm g 4 μ) ^ (4 : ℝ) := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (4 : ℝ≥0)) (by norm_num) hg
  rw [show ((4 : ℝ≥0) : ℝ≥0∞) = 4 by rfl, show ((4 : ℝ≥0) : ℝ) = 4 by rfl] at h
  rw [h]
  refine lintegral_congr fun x ↦ ?_
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _)]

private lemma eLpNorm_four_le_of_lintegral_le
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {g : α → ℂ} {f : β → ℂ} {K : ℝ} (hK : 0 < K)
    (hf : AEStronglyMeasurable f ν)
    (hg_if_fin : eLpNorm f 4 ν < ⊤ →
      AEStronglyMeasurable g μ ∧
        ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 4) ∂μ ≤
          ENNReal.ofReal K * ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 4) ∂ν) :
    eLpNorm g 4 μ ≤ ENNReal.ofReal (K ^ (1 / 4 : ℝ)) * eLpNorm f 4 ν := by
  rcases eq_or_lt_of_le (le_top : eLpNorm f 4 ν ≤ ⊤) with htop | hfin
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hK _)).ne']
    exact le_top
  · obtain ⟨hg_aesm, hle⟩ := hg_if_fin hfin
    rw [lintegral_ofReal_norm_pow_four_eq_eLpNorm_pow hg_aesm,
      lintegral_ofReal_norm_pow_four_eq_eLpNorm_pow hf] at hle
    have hr := ENNReal.rpow_le_rpow hle (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hK_rpow : (ENNReal.ofReal K) ^ (1 / 4 : ℝ) = ENNReal.ofReal (K ^ (1 / 4 : ℝ)) :=
      ENNReal.ofReal_rpow_of_pos hK
    rw [← ENNReal.rpow_mul, show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hK_rpow,
      ← ENNReal.rpow_mul, show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at hr
    exact hr

private lemma continuous_normalVec_gc : Continuous normalVec := by
  rw [Metric.continuous_iff]
  intro θ ε₀ hε₀
  refine ⟨ε₀, hε₀, fun φ hφ ↦ ?_⟩
  rw [dist_eq_norm, norm_normalVec_sub]
  have h1 : 2 * |Real.sin ((φ - θ) / 2)| ≤ 2 * |(φ - θ) / 2| :=
    mul_le_mul_of_nonneg_left Real.abs_sin_le_abs two_pos.le
  rw [abs_div, show |(2 : ℝ)| = 2 by norm_num] at h1
  rw [Real.dist_eq] at hφ
  linarith

private lemma normalVec_add_int_mul_two_pi (φ : ℝ) (k : ℤ) :
    normalVec (φ + (k : ℝ) * (2 * Real.pi)) = normalVec φ := by
  rw [normalVec_def, normalVec_def, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

private lemma normalVec_eq_iff (φ ψ : ℝ) :
    normalVec φ = normalVec ψ ↔ ∃ k : ℤ, φ = ψ + (k : ℝ) * (2 * Real.pi) := by
  constructor
  · intro heq
    have hnorm : ‖normalVec φ - normalVec ψ‖ = 0 := by rw [heq, sub_self, norm_zero]
    rw [norm_normalVec_sub] at hnorm
    have hsin : Real.sin ((φ - ψ) / 2) = 0 := by
      have : |Real.sin ((φ - ψ) / 2)| = 0 := by linarith
      exact abs_eq_zero.mp this
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
    refine ⟨k, ?_⟩
    linarith
  · rintro ⟨k, rfl⟩
    exact normalVec_add_int_mul_two_pi ψ k

private lemma normalVec_mem_arc_or_one_le_norm (θ ψ : ℝ) :
    normalVec ψ ∈ normalVec '' Set.Icc (θ - Real.pi / 2) (θ + Real.pi / 2) ∨
      1 ≤ ‖normalVec θ - normalVec ψ‖ := by
  set k : ℤ := ⌊(ψ - θ + Real.pi) / (2 * Real.pi)⌋
  set u : ℝ := ψ - θ - (k : ℝ) * (2 * Real.pi)
  have hpi : 0 < 2 * Real.pi := by positivity
  have hu_lo : -Real.pi ≤ u := by
    have h1 := (le_div_iff₀ hpi).mp (Int.floor_le ((ψ - θ + Real.pi) / (2 * Real.pi)))
    dsimp [u, k] at *; linarith
  have hu_hi : u < Real.pi := by
    have h1 := (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one ((ψ - θ + Real.pi) / (2 * Real.pi)))
    dsimp [u, k] at *; linarith
  have habs_pi : |u| ≤ Real.pi := abs_le.mpr ⟨hu_lo, hu_hi.le⟩
  have hnv : normalVec ψ = normalVec (θ + u) := by
    have hψ : ψ = (θ + u) + (k : ℝ) * (2 * Real.pi) := by dsimp [u]; ring
    rw [hψ, normalVec_add_int_mul_two_pi]
  rcases le_or_gt |u| (Real.pi / 2) with hle | hgt
  · left
    rw [hnv]
    refine ⟨θ + u, ?_, rfl⟩
    rw [abs_le] at hle
    exact ⟨by linarith, by linarith⟩
  · right
    rw [hnv]
    have hbd := (norm_normalVec_sub_bounds (θ₁ := θ) (θ₂ := θ + u)
      (by simpa [sub_add_cancel_left, abs_neg] using habs_pi)).1
    rw [show θ - (θ + u) = -u by ring, abs_neg] at hbd
    have hmul : 1 ≤ (2 / Real.pi) * |u| := by
      have hp := Real.pi_pos
      calc (1 : ℝ) = (2 / Real.pi) * (Real.pi / 2) := by field_simp
        _ ≤ (2 / Real.pi) * |u| := mul_le_mul_of_nonneg_left hgt.le (by positivity)
    exact hmul.trans hbd

private lemma integral_inv_linear_abs_le {c δ ε u₁ u₂ : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε)
    (hu₁ : c - δ ≤ u₁) (h12 : u₁ ≤ u₂) (hu₂ : u₂ ≤ c + δ) :
    ∫ φ in u₁..u₂, ((2 / Real.pi) * |φ - c| + ε)⁻¹ ≤
      Real.pi * Real.log (1 + (2 / Real.pi) * δ / ε) := by
  let g : ℝ → ℝ := fun φ ↦ ((2 / Real.pi) * |φ - c| + ε)⁻¹
  have hg_pos : ∀ φ, 0 < (2 / Real.pi) * |φ - c| + ε := fun φ ↦
    add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (abs_nonneg _)) hε
  have hg_cont : Continuous g :=
    ((continuous_const.mul (continuous_id.sub continuous_const).abs).add continuous_const).inv₀
      fun φ ↦ (hg_pos φ).ne'
  have hg_nn : ∀ φ, 0 ≤ g φ := fun φ ↦ (inv_pos.mpr (hg_pos φ)).le
  have hmono : ∫ φ in u₁..u₂, g φ ≤ ∫ φ in (c - δ)..(c + δ), g φ :=
    intervalIntegral.integral_mono_interval hu₁ h12 hu₂
      (Filter.Eventually.of_forall hg_nn) (hg_cont.intervalIntegrable _ _)
  have hsplit : ∫ φ in (c - δ)..(c + δ), g φ =
      (∫ φ in (c - δ)..c, g φ) + ∫ φ in c..(c + δ), g φ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
  have hright : ∫ φ in c..(c + δ), g φ =
      (Real.pi / 2) * Real.log (1 + (2 / Real.pi) * δ / ε) := by
    let F : ℝ → ℝ := fun φ ↦ (Real.pi / 2) * Real.log ((2 / Real.pi) * (φ - c) + ε)
    have hF_cont : ContinuousOn F (Set.Icc c (c + δ)) := by
      refine continuousOn_const.mul (ContinuousOn.log ?_ ?_)
      · exact ((continuous_const.mul (continuous_id.sub continuous_const)).add
          continuous_const).continuousOn
      · intro φ hφ
        exact (add_pos_of_nonneg_of_pos
          (mul_nonneg (by positivity) (sub_nonneg.mpr hφ.1)) hε).ne'
    have hF_der : ∀ φ ∈ Set.Ioo c (c + δ), HasDerivAt F (g φ) φ := by
      intro φ hφ
      have hd_in : HasDerivAt (fun x ↦ (2 / Real.pi) * (x - c) + ε) (2 / Real.pi) φ := by
        simpa using (((hasDerivAt_id φ).sub_const c).const_mul (2 / Real.pi)).add_const ε
      have hpos_in : (2 / Real.pi) * (φ - c) + ε ≠ 0 :=
        (add_pos_of_nonneg_of_pos
          (mul_nonneg (by positivity) (sub_nonneg.mpr hφ.1.le)) hε).ne'
      have hd := (hd_in.log hpos_in).const_mul (Real.pi / 2)
      have habs : |φ - c| = φ - c := abs_of_nonneg (sub_nonneg.mpr hφ.1.le)
      refine hd.congr_deriv ?_
      dsimp [g]; rw [habs]; have := Real.pi_ne_zero; field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hF_cont hF_der
      (hg_cont.intervalIntegrable _ _)]
    dsimp [F]
    rw [sub_self, mul_zero, zero_add, add_sub_cancel_left, ← mul_sub,
      ← Real.log_div (add_pos_of_nonneg_of_pos (by positivity) hε).ne' hε.ne']
    congr 2; field_simp; ring
  have hleft : ∫ φ in (c - δ)..c, g φ =
      (Real.pi / 2) * Real.log (1 + (2 / Real.pi) * δ / ε) := by
    let F : ℝ → ℝ := fun φ ↦ -(Real.pi / 2) * Real.log ((2 / Real.pi) * (c - φ) + ε)
    have hF_cont : ContinuousOn F (Set.Icc (c - δ) c) := by
      refine continuousOn_const.mul (ContinuousOn.log ?_ ?_)
      · exact ((continuous_const.mul (continuous_const.sub continuous_id)).add
          continuous_const).continuousOn
      · intro φ hφ
        exact (add_pos_of_nonneg_of_pos
          (mul_nonneg (by positivity) (sub_nonneg.mpr hφ.2)) hε).ne'
    have hF_der : ∀ φ ∈ Set.Ioo (c - δ) c, HasDerivAt F (g φ) φ := by
      intro φ hφ
      have hd_in : HasDerivAt (fun x : ℝ ↦ (2 / Real.pi) * (c - x) + ε) (-(2 / Real.pi)) φ := by
        have h1 : HasDerivAt (fun x : ℝ ↦ c - x) (0 - 1) φ :=
          (hasDerivAt_const φ c).sub (hasDerivAt_id φ)
        rw [zero_sub] at h1
        simpa [mul_neg] using (h1.const_mul (2 / Real.pi)).add_const ε
      have hpos_in : (2 / Real.pi) * (c - φ) + ε ≠ 0 :=
        (add_pos_of_nonneg_of_pos
          (mul_nonneg (by positivity) (sub_nonneg.mpr hφ.2.le)) hε).ne'
      have hd := (hd_in.log hpos_in).const_mul (-(Real.pi / 2))
      have habs : |φ - c| = c - φ := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hφ.2.le)]
      refine hd.congr_deriv ?_
      dsimp [g]; rw [habs]; have := Real.pi_ne_zero; field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hF_cont hF_der
      (hg_cont.intervalIntegrable _ _)]
    dsimp [F]
    have hc_sub : c - (c - δ) = δ := by ring
    rw [sub_self, mul_zero, zero_add, hc_sub]
    have hlin : -(Real.pi / 2) * Real.log ε -
        -(Real.pi / 2) * Real.log ((2 / Real.pi) * δ + ε) =
        (Real.pi / 2) * (Real.log ((2 / Real.pi) * δ + ε) - Real.log ε) := by ring
    rw [hlin, ← Real.log_div (add_pos_of_nonneg_of_pos (by positivity) hε).ne' hε.ne']
    congr 2; field_simp; ring
  linarith

private lemma setLIntegral_angle_preimage_interval_le (Γ : ConvexPlanarCurve)
    {c_κ : ℝ} (hc_κ : 0 < c_κ) (hκ_lo : ∀ s ∈ Set.Icc 0 Γ.length, c_κ ≤ Γ.curvature s)
    {c δ ε α β : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε)
    (hα : c - δ ≤ α) (hβ : β ≤ c + δ) :
    ∫⁻ s in {s ∈ Set.Icc 0 Γ.length | Γ.angle s ∈ Set.Icc α β},
        ENNReal.ofReal (((2 / Real.pi) * |Γ.angle s - c| + ε)⁻¹) ≤
      ENNReal.ofReal ((Real.pi / c_κ) * Real.log (1 + (2 / Real.pi) * δ / ε)) := by
  set S := {s ∈ Set.Icc 0 Γ.length | Γ.angle s ∈ Set.Icc α β}
  have hlog_nn : 0 ≤ Real.log (1 + (2 / Real.pi) * δ / ε) := by
    have h1 : 0 ≤ (2 / Real.pi) * δ / ε :=
      div_nonneg (mul_nonneg (by positivity) hδ) hε.le
    exact Real.log_nonneg (by linarith)
  rcases S.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Measure.restrict_empty, lintegral_zero_measure]
    exact zero_le
  · have hS_closed : IsClosed S := by
      let ang_ext : ℝ → ℝ := fun s ↦ Γ.angle (min Γ.length (max 0 s))
      have hang_ext_c : Continuous ang_ext :=
        (Γ.continuousOn_angle.mono Γ.Icc_subset_paramDomain).comp_continuous
          (continuous_const.min (continuous_const.max continuous_id))
          fun _ ↦ ⟨le_min Γ.length_pos.le (le_max_left _ _), min_le_left _ _⟩
      have heq_S : S = Set.Icc 0 Γ.length ∩ ang_ext ⁻¹' Set.Icc α β := by
        ext s; simp only [S, mem_ofPred_eq, mem_inter_iff, mem_preimage]
        refine and_congr_right fun hs ↦ ?_
        simp [ang_ext, max_eq_right hs.1, min_eq_right hs.2]
      rw [heq_S]
      exact isClosed_Icc.inter (isClosed_Icc.preimage hang_ext_c)
    have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed fun _ h ↦ h.1
    obtain ⟨s₁, hs₁_mem, hs₁_min⟩ := hS_comp.exists_isMinOn hne continuousOn_id
    obtain ⟨s₂, hs₂_mem, hs₂_max⟩ := hS_comp.exists_isMaxOn hne continuousOn_id
    have hs₁₂ : s₁ ≤ s₂ := hs₁_min hs₂_mem
    have hS_sub : S ⊆ Set.Icc s₁ s₂ := fun s hs ↦ ⟨hs₁_min hs, hs₂_max hs⟩
    have hIcc_dom : Set.Icc s₁ s₂ ⊆ Γ.paramDomain :=
      (Set.Icc_subset_Icc hs₁_mem.1.1 hs₂_mem.1.2).trans Γ.Icc_subset_paramDomain
    have hIcc_0L : Set.Icc s₁ s₂ ⊆ Set.Icc 0 Γ.length :=
      Set.Icc_subset_Icc hs₁_mem.1.1 hs₂_mem.1.2
    let g : ℝ → ℝ := fun φ ↦ ((2 / Real.pi) * |φ - c| + ε)⁻¹
    have hg_pos : ∀ φ, 0 < (2 / Real.pi) * |φ - c| + ε := fun φ ↦
      add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (abs_nonneg _)) hε
    have hg_cont : Continuous g :=
      ((continuous_const.mul (continuous_id.sub continuous_const).abs).add continuous_const).inv₀
        fun φ ↦ (hg_pos φ).ne'
    have hg_nn : ∀ φ, 0 ≤ g φ := fun φ ↦ (inv_pos.mpr (hg_pos φ)).le
    let G : ℝ → ℝ := fun φ ↦ ∫ u in c..φ, g u
    have hG_der : ∀ φ, HasDerivAt G (g φ) φ := fun φ ↦
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable c φ)
        (hg_cont.stronglyMeasurableAtFilter volume (𝓝 φ)) hg_cont.continuousAt
    have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun φ ↦ (hG_der φ).continuousAt
    have hcomp_cont : ContinuousOn (G ∘ Γ.angle) (Set.Icc s₁ s₂) :=
      hG_cont.comp_continuousOn (Γ.continuousOn_angle.mono hIcc_dom)
    have hcomp_der : ∀ s ∈ Set.Ioo s₁ s₂,
        HasDerivAt (G ∘ Γ.angle) (g (Γ.angle s) * Γ.curvature s) s := by
      intro s hs
      have hs_Icc : s ∈ Set.Icc s₁ s₂ := Set.Ioo_subset_Icc_self hs
      have hd_ang : HasDerivAt Γ.angle (Γ.curvature s) s :=
        ((Γ.hasDerivWithinAt_angle (hIcc_dom hs_Icc)).mono hIcc_dom).hasDerivAt
          (Icc_mem_nhds hs.1 hs.2)
      exact (hG_der (Γ.angle s)).comp s hd_ang
    have hga_cont : ContinuousOn (fun s ↦ g (Γ.angle s)) (Set.Icc s₁ s₂) :=
      hg_cont.comp_continuousOn (Γ.continuousOn_angle.mono hIcc_dom)
    have hfn_cont : ContinuousOn (fun s ↦ g (Γ.angle s) * Γ.curvature s) (Set.Icc s₁ s₂) :=
      hga_cont.mul (Γ.continuousOn_curvature.mono hIcc_dom)
    have hint_ga : IntervalIntegrable (fun s ↦ g (Γ.angle s)) volume s₁ s₂ := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hs₁₂]; exact hga_cont
    have hint_fn : IntervalIntegrable (fun s ↦ g (Γ.angle s) * Γ.curvature s) volume s₁ s₂ := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hs₁₂]; exact hfn_cont
    have hftc : ∫ s in s₁..s₂, g (Γ.angle s) * Γ.curvature s =
        ∫ φ in (Γ.angle s₁)..(Γ.angle s₂), g φ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs₁₂ hcomp_cont hcomp_der hint_fn]
      dsimp [G]
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := volume) c (Γ.angle s₁))
        (hg_cont.intervalIntegrable (μ := volume) (Γ.angle s₁) (Γ.angle s₂))
      linarith
    have hang_12 : Γ.angle s₁ ≤ Γ.angle s₂ :=
      Γ.strictMonoOn_angle.monotoneOn (hIcc_dom ⟨le_rfl, hs₁₂⟩) (hIcc_dom ⟨hs₁₂, le_rfl⟩) hs₁₂
    have hphi_bd := integral_inv_linear_abs_le hδ hε
      (hα.trans hs₁_mem.2.1) hang_12 (hs₂_mem.2.2.trans hβ)
    have hs_bd : ∫ s in s₁..s₂, g (Γ.angle s) ≤
        (Real.pi / c_κ) * Real.log (1 + (2 / Real.pi) * δ / ε) := by
      have hmono : ∫ s in s₁..s₂, g (Γ.angle s) ≤
          ∫ s in s₁..s₂, c_κ⁻¹ * (g (Γ.angle s) * Γ.curvature s) := by
        refine intervalIntegral.integral_mono_on hs₁₂ hint_ga (hint_fn.const_mul c_κ⁻¹) ?_
        intro s hs
        have hκs : c_κ ≤ Γ.curvature s := hκ_lo s (hIcc_0L hs)
        have hgs : 0 ≤ g (Γ.angle s) := hg_nn _
        calc g (Γ.angle s) = c_κ⁻¹ * (g (Γ.angle s) * c_κ) := by field_simp
          _ ≤ c_κ⁻¹ * (g (Γ.angle s) * Γ.curvature s) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hκs hgs) (inv_nonneg.mpr hc_κ.le)
      rw [intervalIntegral.integral_const_mul, hftc] at hmono
      calc ∫ s in s₁..s₂, g (Γ.angle s)
          ≤ c_κ⁻¹ * (Real.pi * Real.log (1 + (2 / Real.pi) * δ / ε)) :=
            hmono.trans (mul_le_mul_of_nonneg_left hphi_bd (inv_nonneg.mpr hc_κ.le))
        _ = (Real.pi / c_κ) * Real.log (1 + (2 / Real.pi) * δ / ε) := by ring
    calc ∫⁻ s in S, ENNReal.ofReal (g (Γ.angle s))
        ≤ ∫⁻ s in Set.Icc s₁ s₂, ENNReal.ofReal (g (Γ.angle s)) := lintegral_mono_set hS_sub
      _ = ENNReal.ofReal (∫ s in Set.Icc s₁ s₂, g (Γ.angle s)) :=
          (ofReal_integral_eq_lintegral_ofReal hga_cont.integrableOn_Icc
            (Filter.Eventually.of_forall fun s ↦ hg_nn _)).symm
      _ = ENNReal.ofReal (∫ s in s₁..s₂, g (Γ.angle s)) := by
          rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs₁₂]
      _ ≤ ENNReal.ofReal ((Real.pi / c_κ) * Real.log (1 + (2 / Real.pi) * δ / ε)) :=
          ENNReal.ofReal_le_ofReal hs_bd

private lemma setLIntegral_angle_arc_le (Γ : ConvexPlanarCurve)
    {c_κ : ℝ} (hc_κ : 0 < c_κ) (hκ_lo : ∀ s ∈ Set.Icc 0 Γ.length, c_κ ≤ Γ.curvature s)
    {θ₀ δ ε ψ_t : ℝ} (hδ0 : 0 ≤ δ) (hδ_pi : δ ≤ Real.pi) (hε : 0 < ε)
    (hψ_t : ψ_t ∈ Set.Icc (θ₀ - δ / 2) (θ₀ + δ / 2)) :
    ∫⁻ s in {s ∈ Set.Icc 0 Γ.length |
        Γ.normal s ∈ normalVec '' Set.Icc (θ₀ - δ / 2) (θ₀ + δ / 2)},
        ENNReal.ofReal ((‖normalVec ψ_t - Γ.normal s‖ + ε)⁻¹) ≤
      ENNReal.ofReal ((3 * Real.pi / c_κ) * Real.log (1 + (2 / Real.pi) * δ / ε)) := by
  set E := {s ∈ Set.Icc 0 Γ.length |
    Γ.normal s ∈ normalVec '' Set.Icc (θ₀ - δ / 2) (θ₀ + δ / 2)}
  set k₀ : ℤ := ⌊(Γ.angle 0 - θ₀ - δ / 2) / (2 * Real.pi)⌋
  let c : Fin 3 → ℝ := fun j ↦ ψ_t + ((k₀ + (j : ℕ) : ℤ) : ℝ) * (2 * Real.pi)
  let I : Fin 3 → Set ℝ := fun j ↦
    {s ∈ Set.Icc 0 Γ.length |
      Γ.angle s ∈ Set.Icc (θ₀ + ((k₀ + (j : ℕ) : ℤ) : ℝ) * (2 * Real.pi) - δ / 2)
        (θ₀ + ((k₀ + (j : ℕ) : ℤ) : ℝ) * (2 * Real.pi) + δ / 2)}
  have hpi2 : 0 < 2 * Real.pi := by positivity
  have hk₀_lo : (k₀ : ℝ) * (2 * Real.pi) ≤ Γ.angle 0 - θ₀ - δ / 2 :=
    (le_div_iff₀ hpi2).mp (Int.floor_le _)
  have hk₀_hi : Γ.angle 0 - θ₀ - δ / 2 < ((k₀ : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ hpi2).mp (Int.lt_floor_add_one _)
  have hcov : E ⊆ ⋃ j : Fin 3, I j := by
    rintro s ⟨hs0L, ⟨ψ, hψ, hnv_eq⟩⟩
    rw [Γ.normal_def] at hnv_eq
    obtain ⟨k, hk⟩ := (normalVec_eq_iff (Γ.angle s) ψ).mp hnv_eq.symm
    have hang_lo : Γ.angle 0 ≤ Γ.angle s :=
      Γ.strictMonoOn_angle.monotoneOn (Γ.Icc_subset_paramDomain ⟨le_rfl, Γ.length_pos.le⟩)
        (Γ.Icc_subset_paramDomain hs0L) hs0L.1
    have hang_hi : Γ.angle s ≤ Γ.angle 0 + 2 * Real.pi := by
      have h1 : Γ.angle s ≤ Γ.angle Γ.length :=
        Γ.strictMonoOn_angle.monotoneOn (Γ.Icc_subset_paramDomain hs0L)
          (Γ.Icc_subset_paramDomain ⟨ Γ.length_pos.le, le_rfl ⟩) hs0L.2
      linarith [Γ.total_turning_le]
    have hk_lo_r : (k₀ : ℝ) * (2 * Real.pi) ≤ (k : ℝ) * (2 * Real.pi) := by
      linarith [hψ.2]
    have hk_ge : k₀ ≤ k := by
      have := le_of_mul_le_mul_right hk_lo_r hpi2
      exact_mod_cast this
    have hk_hi_r : (k : ℝ) * (2 * Real.pi) < ((k₀ : ℝ) + 3) * (2 * Real.pi) := by
      linarith [hψ.1]
    have hk_lt : k < k₀ + 3 := by
      have := lt_of_mul_lt_mul_right hk_hi_r hpi2.le
      exact_mod_cast this
    obtain ⟨m, hm_lt, rfl⟩ : ∃ m < 3, k = k₀ + (m : ℕ) :=
      ⟨(k - k₀).toNat, by omega, by omega⟩
    rw [Set.mem_iUnion]
    refine ⟨⟨m, hm_lt⟩, hs0L, ?_, ?_⟩ <;> (dsimp; linarith [hψ.1, hψ.2])
  have hterm : ∀ j : Fin 3,
      ∫⁻ s in I j, ENNReal.ofReal ((‖normalVec ψ_t - Γ.normal s‖ + ε)⁻¹) ≤
        ENNReal.ofReal ((Real.pi / c_κ) * Real.log (1 + (2 / Real.pi) * δ / ε)) := by
    intro j
    have hpw : ∀ s ∈ I j,
        ENNReal.ofReal ((‖normalVec ψ_t - Γ.normal s‖ + ε)⁻¹) ≤
          ENNReal.ofReal (((2 / Real.pi) * |Γ.angle s - c j| + ε)⁻¹) := by
      intro s hs
      apply ENNReal.ofReal_le_ofReal
      have hnv_c : normalVec (c j) = normalVec ψ_t := by
        dsimp [c]; exact normalVec_add_int_mul_two_pi ψ_t _
      rw [← hnv_c, Γ.normal_def]
      have habs : |c j - Γ.angle s| ≤ δ := by
        dsimp [c]; rw [abs_le]
        exact ⟨by linarith [hψ_t.1, hs.2.2], by linarith [hψ_t.2, hs.2.1]⟩
      have hnorm_ge := (norm_normalVec_sub_bounds (θ₁ := c j) (θ₂ := Γ.angle s)
        (habs.trans hδ_pi)).1
      rw [abs_sub_comm] at hnorm_ge
      have hd_pos : 0 < (2 / Real.pi) * |Γ.angle s - c j| + ε :=
        add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (abs_nonneg _)) hε
      exact inv_anti₀ hd_pos (by linarith)
    have hmeas_Ij : MeasurableSet (I j) := by
      let ang_ext : ℝ → ℝ := fun s ↦ Γ.angle (min Γ.length (max 0 s))
      have hang_ext_c : Continuous ang_ext :=
        (Γ.continuousOn_angle.mono Γ.Icc_subset_paramDomain).comp_continuous
          (continuous_const.min (continuous_const.max continuous_id))
          fun _ ↦ ⟨le_min Γ.length_pos.le (le_max_left _ _), min_le_left _ _⟩
      have heq_Ij : I j = Set.Icc 0 Γ.length ∩ ang_ext ⁻¹'
          Set.Icc (θ₀ + ((k₀ + (j : ℕ) : ℤ) : ℝ) * (2 * Real.pi) - δ / 2)
            (θ₀ + ((k₀ + (j : ℕ) : ℤ) : ℝ) * (2 * Real.pi) + δ / 2) := by
        ext s; simp only [I, mem_ofPred_eq, mem_inter_iff, mem_preimage]
        refine and_congr_right fun hs ↦ ?_
        simp [ang_ext, max_eq_right hs.1, min_eq_right hs.2]
      rw [heq_Ij]
      exact (isClosed_Icc.inter (isClosed_Icc.preimage hang_ext_c)).measurableSet
    refine (setLIntegral_mono' hmeas_Ij hpw).trans ?_
    exact setLIntegral_angle_preimage_interval_le Γ hc_κ hκ_lo hδ0 hε
      (by dsimp [c]; linarith [hψ_t.2]) (by dsimp [c]; linarith [hψ_t.1])
  have hcov3 : E ⊆ I 0 ∪ (I 1 ∪ I 2) := by
    intro s hs
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov hs)
    fin_cases j
    · exact Or.inl hj
    · exact Or.inr (Or.inl hj)
    · exact Or.inr (Or.inr hj)
  set B_one := ENNReal.ofReal ((Real.pi / c_κ) * Real.log (1 + (2 / Real.pi) * δ / ε))
  calc ∫⁻ s in E, ENNReal.ofReal ((‖normalVec ψ_t - Γ.normal s‖ + ε)⁻¹)
      ≤ ∫⁻ s in I 0 ∪ (I 1 ∪ I 2),
          ENNReal.ofReal ((‖normalVec ψ_t - Γ.normal s‖ + ε)⁻¹) := lintegral_mono_set hcov3
    _ ≤ (∫⁻ s in I 0, ENNReal.ofReal ((‖normalVec ψ_t - Γ.normal s‖ + ε)⁻¹)) +
          ((∫⁻ s in I 1, ENNReal.ofReal ((‖normalVec ψ_t - Γ.normal s‖ + ε)⁻¹)) +
            ∫⁻ s in I 2, ENNReal.ofReal ((‖normalVec ψ_t - Γ.normal s‖ + ε)⁻¹)) :=
        (lintegral_union_le _ _ _).trans (add_le_add le_rfl (lintegral_union_le _ _ _))
    _ ≤ B_one + (B_one + B_one) := add_le_add (hterm 0) (add_le_add (hterm 1) (hterm 2))
    _ = ENNReal.ofReal ((3 * Real.pi / c_κ) * Real.log (1 + (2 / Real.pi) * δ / ε)) := by
        have h2pi_nn : (0 : ℝ) ≤ 2 / Real.pi := by positivity
        have hdiv_nn : 0 ≤ (2 / Real.pi) * δ / ε := div_nonneg (mul_nonneg h2pi_nn hδ0) hε.le
        have hlog_nn : 0 ≤ Real.log (1 + (2 / Real.pi) * δ / ε) :=
          Real.log_nonneg (by linarith)
        have hB_nn : 0 ≤ (Real.pi / c_κ) * Real.log (1 + (2 / Real.pi) * δ / ε) := by positivity
        dsimp [B_one]
        rw [← ENNReal.ofReal_add hB_nn hB_nn, ← ENNReal.ofReal_add hB_nn (by positivity)]
        congr 1; ring


/-! ### 3. Nondegenerate Curvature and Logarithmic Bounds (`cor:nondegenerate-logarithmic-bound`) -/

namespace ConvexPlanarCurve

/-- Canonical quantitative finite-type data with `nStar = 0`, `mStar = 0`, and `nFlat = 0` for any
curve whose scalar curvature is bounded above and below by positive constants. -/
noncomputable def nondegenerateFiniteTypeData (Γ : ConvexPlanarCurve) {c_κ C_κ : ℝ}
    (hc_κ : 0 < c_κ) (hκ : ∀ ξ ∈ Γ.carrier, c_κ ≤ Γ.curvatureAt ξ ∧ Γ.curvatureAt ξ ≤ C_κ) :
    Γ.QuantitativeFiniteTypeData where
  nStar := 0
  mStar := 0
  rFt := Γ.length / 8
  aFt := max 1 (max c_κ⁻¹ C_κ)
  rFt_pos := div_pos Γ.length_pos (by norm_num)
  eight_mul_rFt_le := by linarith
  one_le_aFt := le_max_left _ _
  nFlat := 0
  nFlat_le := le_rfl
  flatPoint := Fin.elim0
  order := Fin.elim0
  flatPoint_mem := fun j ↦ Fin.elim0 j
  zeroSet_eq := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.range_eq_empty, Set.mem_empty_iff_false, iff_false, not_and]
    intro hξ
    linarith [(hκ ξ hξ).1]
  pairwiseDisjoint_balls := fun i ↦ Fin.elim0 i
  order_bounds := fun j ↦ Fin.elim0 j
  curvature_near_flat := fun j ↦ Fin.elim0 j
  curvature_away := by
    intro ξ hξ _
    have hb := hκ ξ hξ
    have ha_ge_inv : c_κ⁻¹ ≤ max 1 (max c_κ⁻¹ C_κ) :=
      (le_max_left _ _).trans (le_max_right _ _)
    have ha_pos : 0 < max 1 (max c_κ⁻¹ C_κ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hlo : (max 1 (max c_κ⁻¹ C_κ))⁻¹ ≤ c_κ := by
      simpa using inv_anti₀ (inv_pos.mpr hc_κ) ha_ge_inv
    exact ⟨hlo.trans hb.1, hb.2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

private lemma curvature_bounds_paramDomain (Γ : ConvexPlanarCurve) {c_κ C_κ : ℝ}
    (hκ : ∀ ξ ∈ Γ.carrier, c_κ ≤ Γ.curvatureAt ξ ∧ Γ.curvatureAt ξ ≤ C_κ) :
    ∀ t ∈ Γ.paramDomain, c_κ ≤ Γ.curvature t ∧ Γ.curvature t ≤ C_κ := by
  intro t ht
  by_cases hc : Γ.isClosed = true
  · set q : ℤ := ⌊t / Γ.length⌋
    set t₀ := t - (q : ℝ) * Γ.length
    have ht₀ : t₀ ∈ Set.Icc 0 Γ.length := by
      have h1 : (q : ℝ) * Γ.length ≤ t := (le_div_iff₀ Γ.length_pos).mp (Int.floor_le _)
      have h2 : t < ((q : ℝ) + 1) * Γ.length :=
        (div_lt_iff₀ Γ.length_pos).mp (Int.lt_floor_add_one _)
      exact ⟨by linarith, by linarith⟩
    have hper : ∀ k : ℤ, ∀ u : ℝ, Γ.curvature (u + (k : ℝ) * Γ.length) = Γ.curvature u := by
      intro k
      induction k using Int.induction_on with
      | zero => intro u; simp
      | succ n ih =>
        intro u
        rw [show u + (((n : ℤ) + 1 : ℤ) : ℝ) * Γ.length =
          (u + ((n : ℤ) : ℝ) * Γ.length) + Γ.length by push_cast; ring,
          Γ.periodic_curvature hc, ih]
      | pred n ih =>
        intro u
        have h1 := Γ.periodic_curvature hc (u + ((-(n : ℤ) - 1 : ℤ) : ℝ) * Γ.length)
        rw [show u + ((-(n : ℤ) - 1 : ℤ) : ℝ) * Γ.length + Γ.length =
          u + ((-(n : ℤ) : ℤ) : ℝ) * Γ.length by push_cast; ring, ih] at h1
        exact h1.symm
    have heq : Γ.curvature t = Γ.curvature t₀ := by
      have h := hper q t₀
      rwa [show t₀ + (q : ℝ) * Γ.length = t by dsimp [t₀]; ring] at h
    rw [heq, ← Γ.curvatureAt_pos ht₀]
    exact hκ _ (by rw [carrier_def]; exact ⟨t₀, ht₀, rfl⟩)
  · have hcf : Γ.isClosed = false := Bool.eq_false_iff.mpr hc
    have htI : t ∈ Set.Icc 0 Γ.length := by simpa [paramDomain_def, hcf] using ht
    rw [← Γ.curvatureAt_pos htI]
    exact hκ _ (by rw [carrier_def]; exact ⟨t, htI, rfl⟩)

/-- Uniform parabolic comparability $r_R(\xi) \asymp R^{-1/2}$ and $\rho_R(\xi) \asymp R^{-1/2}$
under two-sided positive curvature bounds. -/
theorem nondegenerate_terminalScale_asymp (Γ : ConvexPlanarCurve) {c_κ C_κ : ℝ}
    (hc_κ : 0 < c_κ) (hκ : ∀ ξ ∈ Γ.carrier, c_κ ≤ Γ.curvatureAt ξ ∧ Γ.curvatureAt ξ ≤ C_κ) :
    ∃ c_s C_s c_ρ C_ρ : ℝ, 0 < c_s ∧ 0 < C_s ∧ 0 < c_ρ ∧ 0 < C_ρ ∧
      ∀ {R : ℝ}, 1 ≤ R → ∀ ξ ∈ Γ.carrier,
        (c_s * R ^ (-(1 / 2 : ℝ)) ≤ Γ.terminalScale R ξ ∧
          Γ.terminalScale R ξ ≤ C_s * R ^ (-(1 / 2 : ℝ))) ∧
        (c_ρ * R ^ (-(1 / 2 : ℝ)) ≤ Γ.terminalCutoff R ξ ∧
          Γ.terminalCutoff R ξ ≤ C_ρ * R ^ (-(1 / 2 : ℝ))) := by
  have h0_mem : Γ.pos 0 ∈ Γ.carrier := by
    rw [carrier_def]; exact ⟨0, ⟨le_rfl, Γ.length_pos.le⟩, rfl⟩
  have hC_κ_pos : 0 < C_κ :=
    lt_of_lt_of_le hc_κ ((hκ _ h0_mem).1.trans (hκ _ h0_mem).2)
  have hT_pos : 0 < Γ.terminalThreshold := by linarith [Γ.one_le_terminalThreshold]
  have hκ_dom := Γ.curvature_bounds_paramDomain hκ
  have hturn_bd : ∀ ξ ∈ Γ.carrier, ∀ r : ℝ, 0 < r → r ≤ Γ.structuralRadius →
      c_κ * r ^ 2 ≤ Γ.terminalProd ξ r ∧ Γ.terminalProd ξ r ≤ 2 * C_κ * r ^ 2 := by
    intro ξ hξ r hr0 hr_st
    set t := Γ.paramOf ξ
    have ht : t ∈ Set.Icc 0 Γ.length := Γ.paramOf_mem_Icc hξ
    rw [terminalProd_def, ← Γ.pos_paramOf hξ,
      Γ.turningMeasure_intrinsicBall_toReal_eq ht hr0.le (by linarith)]
    have hint_bd : ∀ a b : ℝ, a ∈ Γ.paramDomain → b ∈ Γ.paramDomain → a ≤ b →
        c_κ * (b - a) ≤ Γ.angle b - Γ.angle a ∧ Γ.angle b - Γ.angle a ≤ C_κ * (b - a) := by
      intro a b ha hb hab
      rw [← Γ.integral_curvature_eq_angle_sub ha hb hab]
      have hIcc : Set.Icc a b ⊆ Γ.paramDomain := by
        rw [paramDomain_def] at ha hb ⊢
        split_ifs at ha hb ⊢
        · exact subset_univ _
        · exact Set.Icc_subset_Icc ha.1 hb.2
      have hint_c : IntervalIntegrable Γ.curvature volume a b := by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hab]; exact Γ.continuousOn_curvature.mono hIcc
      have h1 := intervalIntegral.integral_mono_on hab (intervalIntegrable_const) hint_c
        fun u hu ↦ (hκ_dom u (hIcc hu)).1
      have h2 := intervalIntegral.integral_mono_on hab hint_c (intervalIntegrable_const)
        fun u hu ↦ (hκ_dom u (hIcc hu)).2
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1 h2
      exact ⟨by linarith, by linarith⟩
    split_ifs with hc
    · have hdom : ∀ u, u ∈ Γ.paramDomain := by simp [paramDomain_def, hc]
      have hb := hint_bd (t - r) (t + r) (hdom _) (hdom _) (by linarith)
      constructor <;> nlinarith
    · set a := max 0 (t - r)
      set b := min Γ.length (t + r)
      have hrL : 2 * r ≤ Γ.length := by linarith [Γ.eight_mul_structuralRadius_le]
      have ha_dom : a ∈ Γ.paramDomain :=
        Γ.Icc_subset_paramDomain ⟨le_max_left _ _, max_le Γ.length_pos.le (by linarith [ht.2])⟩
      have hb_dom : b ∈ Γ.paramDomain :=
        Γ.Icc_subset_paramDomain ⟨le_min Γ.length_pos.le (by linarith [ht.1]), min_le_left _ _⟩
      have hba_lo : r ≤ b - a := by
        rcases le_or_gt (t - r) 0 with h1 | h1
        · rw [show a = 0 from max_eq_left h1, show b = t + r from min_eq_right (by linarith)]
          linarith [ht.1]
        · rw [show a = t - r from max_eq_right h1.le]
          rcases le_or_gt (t + r) Γ.length with h2 | h2
          · rw [show b = t + r from min_eq_right h2]; linarith
          · rw [show b = Γ.length from min_eq_left h2.le]; linarith [ht.2]
      have hba_hi : b - a ≤ 2 * r := by
        linarith [min_le_right Γ.length (t + r), le_max_right 0 (t - r)]
      have hb_int := hint_bd a b ha_dom hb_dom (by linarith)
      have h1 : c_κ * r ≤ Γ.angle b - Γ.angle a :=
        (mul_le_mul_of_nonneg_left hba_lo hc_κ.le).trans hb_int.1
      have h2 : Γ.angle b - Γ.angle a ≤ 2 * C_κ * r :=
        hb_int.2.trans ((mul_le_mul_of_nonneg_left hba_hi hC_κ_pos.le).trans_eq (by ring))
      exact ⟨(mul_le_mul_of_nonneg_left h1 hr0.le).trans_eq' (by ring),
        (mul_le_mul_of_nonneg_left h2 hr0.le).trans_eq (by ring)⟩
  set c_s := Real.sqrt ((2 * C_κ * Γ.terminalThreshold)⁻¹)
  set C_s := Real.sqrt c_κ⁻¹
  have hc_s : 0 < c_s := Real.sqrt_pos.mpr (by positivity)
  have hC_s : 0 < C_s := Real.sqrt_pos.mpr (by positivity)
  refine ⟨c_s, C_s, C_s⁻¹, c_s⁻¹, hc_s, hC_s, inv_pos.mpr hC_s, inv_pos.mpr hc_s,
    fun {R} hR ξ hξ ↦ ?_⟩
  have hRpos : 0 < R := by linarith
  have hRhalf_pos : 0 < R ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hRpos _
  have hRhalf_sq : (R ^ (-(1 / 2 : ℝ))) ^ 2 = R⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hRpos.le,
      show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  set r := Γ.terminalScale R ξ
  have hr_pos : 0 < r := Γ.terminalScale_pos R hξ
  have hr_st : r ≤ Γ.structuralRadius := Γ.terminalScale_le_structuralRadius R hξ
  have htb := hturn_bd ξ hξ r hr_pos hr_st
  have hpa := Γ.terminalProd_terminalScale_asymp hR hξ
  have hrs_lo : c_s * R ^ (-(1 / 2 : ℝ)) ≤ r := by
    have hsq : (c_s * R ^ (-(1 / 2 : ℝ))) ^ 2 ≤ r ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), hRhalf_sq]
      have h1 : Γ.terminalThreshold⁻¹ * R⁻¹ ≤ 2 * C_κ * r ^ 2 := hpa.1.trans htb.2
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2 * C_κ)⁻¹)
      calc (2 * C_κ * Γ.terminalThreshold)⁻¹ * R⁻¹
          = (2 * C_κ)⁻¹ * (Γ.terminalThreshold⁻¹ * R⁻¹) := by field_simp
        _ ≤ (2 * C_κ)⁻¹ * (2 * C_κ * r ^ 2) := hm
        _ = r ^ 2 := by field_simp
    nlinarith [mul_pos hc_s hRhalf_pos]
  have hrs_hi : r ≤ C_s * R ^ (-(1 / 2 : ℝ)) := by
    have hsq : r ^ 2 ≤ (C_s * R ^ (-(1 / 2 : ℝ))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), hRhalf_sq]
      have h1 : c_κ * r ^ 2 ≤ R⁻¹ := htb.1.trans hpa.2
      have hm := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc_κ.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hc_κ.ne', one_mul] at hm
    nlinarith [mul_pos hC_s hRhalf_pos]
  refine ⟨⟨hrs_lo, hrs_hi⟩, ?_, ?_⟩
  · rw [terminalCutoff_def, ← hRhalf_sq, sq]
    calc C_s⁻¹ * R ^ (-(1 / 2 : ℝ))
        = (R ^ (-(1 / 2 : ℝ)) * R ^ (-(1 / 2 : ℝ))) / (C_s * R ^ (-(1 / 2 : ℝ))) := by field_simp
      _ ≤ (R ^ (-(1 / 2 : ℝ)) * R ^ (-(1 / 2 : ℝ))) / r :=
          div_le_div_of_nonneg_left (by positivity) hr_pos hrs_hi
  · rw [terminalCutoff_def, ← hRhalf_sq, sq]
    calc (R ^ (-(1 / 2 : ℝ)) * R ^ (-(1 / 2 : ℝ))) / r
        ≤ (R ^ (-(1 / 2 : ℝ)) * R ^ (-(1 / 2 : ℝ))) / (c_s * R ^ (-(1 / 2 : ℝ))) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hc_s hRhalf_pos) hrs_lo
      _ = c_s⁻¹ * R ^ (-(1 / 2 : ℝ)) := by field_simp

end ConvexPlanarCurve

namespace ConvexPlanarCurve

private lemma generalEnergy_le_of_row_bound (Γ : ConvexPlanarCurve) {R ε B : ℝ}
    (hε : 0 < ε) (hB : 0 ≤ B)
    (hcut_lo : ∀ ξ ∈ Γ.carrier, ε ≤ Γ.terminalCutoff R ξ)
    {S : Set ℝ} (hS_meas : MeasurableSet S) (hS_sub : S ⊆ Set.Icc 0 Γ.length)
    (hrow : ∀ t ∈ S,
      ∫⁻ s in S, ENNReal.ofReal ((‖Γ.normal t - Γ.normal s‖ + ε)⁻¹) ≤ ENNReal.ofReal B)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : AEStronglyMeasurable f Γ.surfaceMeasure)
    (hf_supp : ∀ t ∈ Set.Icc 0 Γ.length, t ∉ S → f (Γ.pos t) = 0) :
    Γ.generalEnergy R f ≤
      ENNReal.ofReal (2 * B) * ∫⁻ ξ, ENNReal.ofReal (‖f ξ‖ ^ 4) ∂Γ.surfaceMeasure := by
  classical
  have hf_comp : AEStronglyMeasurable (fun t ↦ f (Γ.pos t))
      (volume.restrict (Set.Icc 0 Γ.length)) := by
    have hf' : AEStronglyMeasurable f
        (Measure.map Γ.pos (volume.restrict (Set.Icc 0 Γ.length))) := by
      rwa [← Γ.arcLengthMeasure_def, ← Γ.surfaceMeasure_def]
    have hae : AEMeasurable Γ.pos (volume.restrict (Set.Icc 0 Γ.length)) := by
      simpa [Γ.arcLengthMeasure_def] using Γ.aemeasurable_pos
    exact hf'.comp_aemeasurable hae
  let fm : ℝ → ℂ := S.indicator (hf_comp.mk (fun t ↦ f (Γ.pos t)))
  have hfm_meas : Measurable fm :=
    hf_comp.stronglyMeasurable_mk.measurable.indicator hS_meas
  have hfm_ae : (fun t ↦ f (Γ.pos t)) =ᵐ[volume.restrict (Set.Icc 0 Γ.length)] fm := by
    filter_upwards [hf_comp.ae_eq_mk, ae_restrict_mem measurableSet_Icc] with t hmk ht
    by_cases htS : t ∈ S
    · simp [fm, Set.indicator_of_mem htS, hmk]
    · simp [fm, Set.indicator_of_notMem htS, hf_supp t ht htS]
  let nm : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Γ.normal (min Γ.length (max 0 t))
  have hnm_cont : Continuous nm :=
    (Γ.continuousOn_normal.mono Γ.Icc_subset_paramDomain).comp_continuous
      (continuous_const.min (continuous_const.max continuous_id))
      fun _ ↦ ⟨le_min Γ.length_pos.le (le_max_left _ _), min_le_left _ _⟩
  have hnm_eq : ∀ t ∈ Set.Icc 0 Γ.length, nm t = Γ.normal t := fun t ht ↦ by
    simp [nm, max_eq_right ht.1, min_eq_right ht.2]
  let K : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    if p.1 ∈ S ∧ p.2 ∈ S then
      ENNReal.ofReal ((‖nm p.1 - nm p.2‖ + ε)⁻¹)
    else 0
  have hK_meas : Measurable K := by
    have hbase : Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal ((‖nm p.1 - nm p.2‖ + ε)⁻¹)) :=
      Measurable.ennreal_ofReal
        ((((hnm_cont.measurable.comp measurable_fst).sub
          (hnm_cont.measurable.comp measurable_snd)).norm.add measurable_const).inv)
    exact Measurable.ite (hS_meas.prod hS_meas) hbase (measurable_const (a := (0 : ℝ≥0∞)))
  have hK_symm : ∀ t s, K (t, s) = K (s, t) := fun t s ↦ by
    dsimp [K]
    simp only [and_comm, norm_sub_rev]
  have hrow_K : ∀ t, ∫⁻ s, K (t, s) ≤ ENNReal.ofReal B := by
    intro t
    by_cases htS : t ∈ S
    · have heq : (fun s ↦ K (t, s)) =
          S.indicator (fun s ↦ ENNReal.ofReal ((‖nm t - nm s‖ + ε)⁻¹)) := by
        ext s; dsimp [K]
        by_cases hsS : s ∈ S
        · simp [htS, hsS]
        · simp [hsS]
      rw [heq, lintegral_indicator hS_meas]
      have hcongr : ∫⁻ s in S, ENNReal.ofReal ((‖nm t - nm s‖ + ε)⁻¹) =
          ∫⁻ s in S, ENNReal.ofReal ((‖Γ.normal t - Γ.normal s‖ + ε)⁻¹) := by
        refine setLIntegral_congr_fun hS_meas fun s hs ↦ ?_
        rw [hnm_eq t (hS_sub htS), hnm_eq s (hS_sub hs)]
      rw [hcongr]
      exact hrow t htS
    · have heq : (fun s ↦ K (t, s)) = 0 := by
        ext s; simp [K, htS]
      rw [heq, Pi.zero_def, lintegral_zero]
      exact zero_le
  have hstep1 : Γ.generalEnergy R f ≤
      ∫⁻ t, ∫⁻ s, (ENNReal.ofReal (‖fm t‖ ^ 4) * K (t, s) +
        ENNReal.ofReal (‖fm s‖ ^ 4) * K (t, s)) := by
    rw [Γ.generalEnergy_eq_param_lintegral hf]
    have hae_le : ∀ᵐ t ∂volume.restrict (Set.Icc 0 Γ.length),
        ∫⁻ s in Set.Icc 0 Γ.length,
          ENNReal.ofReal (‖f (Γ.pos t)‖ ^ 2 * ‖f (Γ.pos s)‖ ^ 2 /
            (‖Γ.normal t - Γ.normal s‖ +
              max (Γ.terminalCutoff R (Γ.pos t)) (Γ.terminalCutoff R (Γ.pos s)))) ≤
          ∫⁻ s, (ENNReal.ofReal (‖fm t‖ ^ 4) * K (t, s) +
            ENNReal.ofReal (‖fm s‖ ^ 4) * K (t, s)) := by
      filter_upwards [hfm_ae, ae_restrict_mem measurableSet_Icc] with t hft ht
      refine (lintegral_mono_ae ?_).trans (setLIntegral_le_lintegral _ _)
      filter_upwards [hfm_ae, ae_restrict_mem measurableSet_Icc] with s hfs hs
      rw [hft, hfs]
      by_cases hts : t ∈ S ∧ s ∈ S
      · have hKer : K (t, s) = ENNReal.ofReal ((‖Γ.normal t - Γ.normal s‖ + ε)⁻¹) := by
          simp only [K, hts.1, hts.2, and_self, ↓reduceIte, hnm_eq t ht, hnm_eq s hs]
        rw [hKer, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hsq_sum : ‖fm t‖ ^ 2 * ‖fm s‖ ^ 2 ≤ ‖fm t‖ ^ 4 + ‖fm s‖ ^ 4 := by
          nlinarith [sq_nonneg (‖fm t‖ ^ 2 - ‖fm s‖ ^ 2)]
        have hcut_t : ε ≤ Γ.terminalCutoff R (Γ.pos t) :=
          hcut_lo _ (by rw [carrier_def]; exact ⟨t, ht, rfl⟩)
        have hmax_ge : ε ≤ max (Γ.terminalCutoff R (Γ.pos t)) (Γ.terminalCutoff R (Γ.pos s)) :=
          hcut_t.trans (le_max_left _ _)
        have hden_pos : 0 < ‖Γ.normal t - Γ.normal s‖ + ε :=
          add_pos_of_nonneg_of_pos (norm_nonneg _) hε
        calc ‖fm t‖ ^ 2 * ‖fm s‖ ^ 2 /
              (‖Γ.normal t - Γ.normal s‖ +
                max (Γ.terminalCutoff R (Γ.pos t)) (Γ.terminalCutoff R (Γ.pos s)))
            ≤ ‖fm t‖ ^ 2 * ‖fm s‖ ^ 2 / (‖Γ.normal t - Γ.normal s‖ + ε) :=
              div_le_div_of_nonneg_left (by positivity) hden_pos (by linarith)
          _ ≤ (‖fm t‖ ^ 4 + ‖fm s‖ ^ 4) / (‖Γ.normal t - Γ.normal s‖ + ε) :=
              div_le_div_of_nonneg_right hsq_sum hden_pos.le
          _ = ‖fm t‖ ^ 4 * (‖Γ.normal t - Γ.normal s‖ + ε)⁻¹ +
              ‖fm s‖ ^ 4 * (‖Γ.normal t - Γ.normal s‖ + ε)⁻¹ := by ring
      · rcases not_and_or.mp hts with hnt | hns
        · have hz : fm t = 0 := Set.indicator_of_notMem hnt _
          simp [hz]
        · have hz : fm s = 0 := Set.indicator_of_notMem hns _
          simp [hz]
    exact (lintegral_mono_ae hae_le).trans (setLIntegral_le_lintegral _ _)
  have hm1 : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (‖fm p.1‖ ^ 4) * K p) :=
    (Measurable.ennreal_ofReal ((hfm_meas.comp measurable_fst).norm.pow_const 4)).mul hK_meas
  have hm2 : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (‖fm p.2‖ ^ 4) * K p) :=
    (Measurable.ennreal_ofReal ((hfm_meas.comp measurable_snd).norm.pow_const 4)).mul hK_meas
  have hsplit : (∫⁻ t, ∫⁻ s, (ENNReal.ofReal (‖fm t‖ ^ 4) * K (t, s) +
        ENNReal.ofReal (‖fm s‖ ^ 4) * K (t, s))) =
      (∫⁻ t, ∫⁻ s, ENNReal.ofReal (‖fm t‖ ^ 4) * K (t, s)) +
        ∫⁻ s, ∫⁻ t, ENNReal.ofReal (‖fm s‖ ^ 4) * K (s, t) := by
    have h1 : ∀ t, (∫⁻ s, (ENNReal.ofReal (‖fm t‖ ^ 4) * K (t, s) +
          ENNReal.ofReal (‖fm s‖ ^ 4) * K (t, s))) =
        (∫⁻ s, ENNReal.ofReal (‖fm t‖ ^ 4) * K (t, s)) +
          ∫⁻ s, ENNReal.ofReal (‖fm s‖ ^ 4) * K (t, s) := fun t ↦
      lintegral_add_left' (hm1.comp ( measurable_const.prodMk measurable_id )).aemeasurable _
    simp_rw [h1]
    rw [lintegral_add_left' (hm1.lintegral_prod_right').aemeasurable,
      MeasureTheory.lintegral_lintegral_swap
        (f := fun t s ↦ ENNReal.ofReal (‖fm s‖ ^ 4) * K (t, s)) hm2.aemeasurable]
    congr 1
    refine lintegral_congr fun s ↦ lintegral_congr fun t ↦ ?_
    rw [hK_symm]
  have hhalf : (∫⁻ t, ∫⁻ s, ENNReal.ofReal (‖fm t‖ ^ 4) * K (t, s)) ≤
      ENNReal.ofReal B * ∫⁻ ξ, ENNReal.ofReal (‖f ξ‖ ^ 4) ∂Γ.surfaceMeasure := by
    have hpull : ∀ t, (∫⁻ s, ENNReal.ofReal (‖fm t‖ ^ 4) * K (t, s)) =
        ENNReal.ofReal (‖fm t‖ ^ 4) * ∫⁻ s, K (t, s) := fun t ↦
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    simp_rw [hpull]
    have hle_B : (∫⁻ t, ENNReal.ofReal (‖fm t‖ ^ 4) * ∫⁻ s, K (t, s)) ≤
        ∫⁻ t, ENNReal.ofReal B * ENNReal.ofReal (‖fm t‖ ^ 4) := by
      refine lintegral_mono fun t ↦ ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hrow_K t) zero_le
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hle_B
    have hfm_supp : (∫⁻ t, ENNReal.ofReal (‖fm t‖ ^ 4)) ≤
        ∫⁻ t in Set.Icc 0 Γ.length, ENNReal.ofReal (‖f (Γ.pos t)‖ ^ 4) := by
      have hind_eq : (fun t ↦ ENNReal.ofReal (‖fm t‖ ^ 4)) =
          (Set.Icc 0 Γ.length).indicator (fun t ↦ ENNReal.ofReal (‖fm t‖ ^ 4)) := by
        ext t
        by_cases ht : t ∈ Set.Icc 0 Γ.length
        · simp [Set.indicator_of_mem ht]
        · have htS : t ∉ S := fun h ↦ ht (hS_sub h)
          have hz : fm t = 0 := Set.indicator_of_notMem htS _
          simp [Set.indicator_of_notMem ht, hz]
      rw [hind_eq, lintegral_indicator measurableSet_Icc]
      refine (lintegral_congr_ae ?_).le
      filter_upwards [hfm_ae] with t hft
      rw [hft]
    have hsurf : ∫⁻ ξ, ENNReal.ofReal (‖f ξ‖ ^ 4) ∂Γ.surfaceMeasure =
        ∫⁻ t in Set.Icc 0 Γ.length, ENNReal.ofReal (‖f (Γ.pos t)‖ ^ 4) := by
      have hae4 : AEMeasurable (fun t ↦ ENNReal.ofReal (‖f (Γ.pos t)‖ ^ 4))
          Γ.arcLengthMeasure := by
        rw [arcLengthMeasure_def]
        exact (hf_comp.norm.pow 4).aemeasurable.ennreal_ofReal
      exact Γ.lintegral_surfaceMeasure_eq hae4
    rw [hsurf]
    exact hle_B.trans (mul_le_mul_of_nonneg_left hfm_supp zero_le)
  calc Γ.generalEnergy R f
      ≤ (∫⁻ t, ∫⁻ s, ENNReal.ofReal (‖fm t‖ ^ 4) * K (t, s)) +
          ∫⁻ s, ∫⁻ t, ENNReal.ofReal (‖fm s‖ ^ 4) * K (s, t) := hstep1.trans_eq hsplit
    _ ≤ ENNReal.ofReal B * (∫⁻ ξ, ENNReal.ofReal (‖f ξ‖ ^ 4) ∂Γ.surfaceMeasure) +
          ENNReal.ofReal B * ∫⁻ ξ, ENNReal.ofReal (‖f ξ‖ ^ 4) ∂Γ.surfaceMeasure :=
        add_le_add hhalf hhalf
    _ = ENNReal.ofReal (2 * B) * ∫⁻ ξ, ENNReal.ofReal (‖f ξ‖ ^ 4) ∂Γ.surfaceMeasure := by
        rw [← add_mul, ← ENNReal.ofReal_add hB hB, two_mul]

/-- Corollary `cor:nondegenerate-logarithmic-bound`: under uniform positive curvature bounds
$0 < c_\kappa \le \kappa \le C_\kappa$, both the global $(1 + \log R)$ bound and the angularly
localized $(1 + \log(1 + \delta R^{1/2}))$ bound hold for $\mathcal{E}_R^\Gamma(f)$ and
$\|E_\Gamma f\|_{L^4(B(x_0, R))}$. -/
theorem nondegenerate_logarithmic_bound (Γ : ConvexPlanarCurve) {c_κ C_κ : ℝ}
    (hc_κ : 0 < c_κ) (hκ : ∀ ξ ∈ Γ.carrier, c_κ ≤ Γ.curvatureAt ξ ∧ Γ.curvatureAt ξ ≤ C_κ) :
    ∃ C_log > 0, ∀ {R : ℝ}, 1 ≤ R → ∀ (x₀ : EuclideanSpace ℝ (Fin 2))
      {f : EuclideanSpace ℝ (Fin 2) → ℂ},
      AEStronglyMeasurable f Γ.surfaceMeasure →
      (Γ.generalEnergy R f ≤
        ENNReal.ofReal (C_log * (1 + Real.log R)) *
          ∫⁻ ξ, ENNReal.ofReal (‖f ξ‖ ^ 4) ∂Γ.surfaceMeasure) ∧
      (∫⁻ x in Metric.ball x₀ R, ENNReal.ofReal (‖Γ.extensionOp f x‖ ^ 4) ≤
        ENNReal.ofReal (C_log * (1 + Real.log R)) *
          ∫⁻ ξ, ENNReal.ofReal (‖f ξ‖ ^ 4) ∂Γ.surfaceMeasure) ∧
      (eLpNorm (Γ.extensionOp f) 4 (volume.restrict (Metric.ball x₀ R)) ≤
        ENNReal.ofReal ((C_log * (1 + Real.log R)) ^ (1 / 4 : ℝ)) *
          eLpNorm f 4 Γ.surfaceMeasure) ∧
      (∀ {θ₀ δ : ℝ}, 0 ≤ δ → δ ≤ 1 →
        (∀ ξ ∈ Γ.carrier, f ξ ≠ 0 →
          Γ.gaussMap ξ ∈ normalVec '' Set.Icc (θ₀ - δ / 2) (θ₀ + δ / 2)) →
        (Γ.generalEnergy R f ≤
          ENNReal.ofReal (C_log * (1 + Real.log (1 + δ * R ^ (1 / 2 : ℝ)))) *
            ∫⁻ ξ, ENNReal.ofReal (‖f ξ‖ ^ 4) ∂Γ.surfaceMeasure) ∧
        (∫⁻ x in Metric.ball x₀ R, ENNReal.ofReal (‖Γ.extensionOp f x‖ ^ 4) ≤
          ENNReal.ofReal (C_log * (1 + Real.log (1 + δ * R ^ (1 / 2 : ℝ)))) *
            ∫⁻ ξ, ENNReal.ofReal (‖f ξ‖ ^ 4) ∂Γ.surfaceMeasure) ∧
        (eLpNorm (Γ.extensionOp f) 4 (volume.restrict (Metric.ball x₀ R)) ≤
          ENNReal.ofReal ((C_log * (1 + Real.log (1 + δ * R ^ (1 / 2 : ℝ)))) ^ (1 / 4 : ℝ)) *
            eLpNorm f 4 Γ.surfaceMeasure)) := by
  let T := Γ.nondegenerateFiniteTypeData hc_κ hκ
  obtain ⟨D, _, hD⟩ := Γ.isLocallyDoubling_of_quantitativeFiniteTypeData T
  obtain ⟨C_ball, hC_ball_pos, hball⟩ := Γ.direct_general_ball hD
  obtain ⟨_, _, c_ρ, _, _, _, hc_ρ_pos, _, hscale⟩ := Γ.nondegenerate_terminalScale_asymp hc_κ hκ
  have hκ_lo : ∀ s ∈ Set.Icc 0 Γ.length, c_κ ≤ Γ.curvature s :=
    fun s hs ↦ (Γ.curvature_bounds_paramDomain hκ s (Γ.Icc_subset_paramDomain hs)).1
  set M_glob := 2 * max 1 (2 / c_ρ)
  have hM_glob_ge1 : 1 ≤ M_glob := by
    have : (1 : ℝ) ≤ max 1 (2 / c_ρ) := le_max_left _ _
    dsimp [M_glob]; linarith
  set B_glob_c := 2 * ((3 * Real.pi / c_κ) * (1 + Real.log M_glob) + Γ.length)
  set M_loc := max 1 ((2 / Real.pi) * c_ρ⁻¹)
  have hM_loc_ge1 : 1 ≤ M_loc := le_max_left _ _
  set B_loc_c := 2 * ((3 * Real.pi / c_κ) * (1 + Real.log M_loc))
  set C_base := max B_glob_c B_loc_c
  have h3pi : 0 < 3 * Real.pi / c_κ := div_pos (by positivity) hc_κ
  have hC_base_pos : 0 < C_base := by
    have hlog_nn : 0 ≤ Real.log M_glob := Real.log_nonneg hM_glob_ge1
    have h1m : 0 < 1 + Real.log M_glob := by linarith
    have hmul : 0 < (3 * Real.pi / c_κ) * (1 + Real.log M_glob) := mul_pos h3pi h1m
    have hb_pos : 0 < B_glob_c := by
      have hL := Γ.length_pos
      dsimp [B_glob_c]
      linarith
    exact lt_of_lt_of_le hb_pos (le_max_left _ _)
  set C_log := max 1 C_ball * C_base
  have hC_log_pos : 0 < C_log := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hC_base_pos
  refine ⟨C_log, hC_log_pos, fun {R} hR x₀ {f} hf ↦ ?_⟩
  have hRpos : 0 < R := by linarith
  set ε := c_ρ * R ^ (-(1 / 2 : ℝ))
  have hε_pos : 0 < ε := mul_pos hc_ρ_pos (Real.rpow_pos_of_pos hRpos _)
  have hcut_lo : ∀ ξ ∈ Γ.carrier, ε ≤ Γ.terminalCutoff R ξ :=
    fun ξ hξ ↦ (hscale hR ξ hξ).2.1
  have hinv_rpow : (R ^ (-(1 / 2 : ℝ)))⁻¹ = R ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_neg hRpos.le, inv_inv]
  have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg hR
  have h1logR : 0 < 1 + Real.log R := by linarith
  -- Global energy bound
  have hE_glob : Γ.generalEnergy R f ≤
      ENNReal.ofReal (C_base * (1 + Real.log R)) *
        ∫⁻ ξ, ENNReal.ofReal (‖f ξ‖ ^ 4) ∂Γ.surfaceMeasure := by
    have hB_nn : 0 ≤ ((3 * Real.pi / c_κ) * (1 + Real.log M_glob) + Γ.length) *
        (1 + Real.log R) := by
      have hlm : 0 ≤ Real.log M_glob := Real.log_nonneg hM_glob_ge1
      have h1m : 0 < 1 + Real.log M_glob := by linarith
      exact mul_nonneg (add_nonneg (mul_nonneg h3pi.le h1m.le) Γ.length_pos.le) h1logR.le
    have hrow_glob : ∀ t ∈ Set.Icc 0 Γ.length,
        ∫⁻ s in Set.Icc 0 Γ.length, ENNReal.ofReal ((‖Γ.normal t - Γ.normal s‖ + ε)⁻¹) ≤
          ENNReal.ofReal (((3 * Real.pi / c_κ) * (1 + Real.log M_glob) + Γ.length) *
            (1 + Real.log R)) := by
      intro t ht
      set A_t := {s ∈ Set.Icc 0 Γ.length |
        Γ.normal s ∈ normalVec '' Set.Icc (Γ.angle t - Real.pi / 2) (Γ.angle t + Real.pi / 2)}
      set B_t := Set.Icc 0 Γ.length \ A_t
      have hcov : Set.Icc 0 Γ.length ⊆ A_t ∪ B_t := fun s hs ↦ by
        by_cases h : s ∈ A_t
        · exact Or.inl h
        · exact Or.inr ⟨hs, h⟩
      have hAt_bd : ∫⁻ s in A_t, ENNReal.ofReal ((‖Γ.normal t - Γ.normal s‖ + ε)⁻¹) ≤
          ENNReal.ofReal ((3 * Real.pi / c_κ) * (1 + Real.log M_glob) * (1 + Real.log R)) := by
        rw [Γ.normal_def t]
        have harc := setLIntegral_angle_arc_le Γ hc_κ hκ_lo
          (θ₀ := Γ.angle t) (δ := Real.pi) (ε := ε) (ψ_t := Γ.angle t)
          Real.pi_pos.le le_rfl hε_pos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        refine harc.trans (ENNReal.ofReal_le_ofReal ?_)
        have harg : 1 + (2 / Real.pi) * Real.pi / ε ≤ M_glob * R := by
          rw [div_mul_cancel₀ _ Real.pi_ne_zero]
          have h2e : 2 / ε = (2 / c_ρ) * R ^ (1 / 2 : ℝ) := by
            dsimp [ε]; rw [div_mul_eq_div_div, div_eq_mul_inv, hinv_rpow]
          rw [h2e]
          have hrh : R ^ (1 / 2 : ℝ) ≤ R := by
            simpa using Real.rpow_le_rpow_of_exponent_le hR (by norm_num : (1 / 2 : ℝ) ≤ 1)
          have hm1 : 2 / c_ρ ≤ max 1 (2 / c_ρ) := le_max_right _ _
          have hm2 : (1 : ℝ) ≤ max 1 (2 / c_ρ) := le_max_left _ _
          dsimp [M_glob]
          nlinarith [Real.rpow_pos_of_pos hRpos (1 / 2 : ℝ)]
        have hlog_le : Real.log (1 + (2 / Real.pi) * Real.pi / ε) ≤
            (1 + Real.log M_glob) * (1 + Real.log R) := by
          have h1 := Real.log_le_log (by positivity) harg
          rw [Real.log_mul (by linarith) hRpos.ne'] at h1
          have hlm : 0 ≤ Real.log M_glob := Real.log_nonneg hM_glob_ge1
          nlinarith
        exact (mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans_eq (by ring)
      have hBt_bd : ∫⁻ s in B_t, ENNReal.ofReal ((‖Γ.normal t - Γ.normal s‖ + ε)⁻¹) ≤
          ENNReal.ofReal (Γ.length * (1 + Real.log R)) := by
        have hpw : ∀ s ∈ B_t,
            ENNReal.ofReal ((‖Γ.normal t - Γ.normal s‖ + ε)⁻¹) ≤ 1 := by
          intro s hs
          rw [← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          have hor := normalVec_mem_arc_or_one_le_norm (Γ.angle t) (Γ.angle s)
          rcases hor with hmem | hge1
          · rw [← Γ.normal_def s] at hmem
            exact (hs.2 ⟨hs.1, hmem⟩).elim
          · rw [← Γ.normal_def t, ← Γ.normal_def s] at hge1
            exact inv_le_one_of_one_le₀ (by linarith)
        have hAt_closed : IsClosed A_t := by
          have himg_cl : IsClosed (normalVec '' Set.Icc (Γ.angle t - Real.pi / 2)
              (Γ.angle t + Real.pi / 2)) :=
            (isCompact_Icc.image continuous_normalVec_gc).isClosed
          let nm_ext : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ Γ.normal (min Γ.length (max 0 s))
          have hnm_ext_c : Continuous nm_ext :=
            (Γ.continuousOn_normal.mono Γ.Icc_subset_paramDomain).comp_continuous
              (continuous_const.min (continuous_const.max continuous_id))
              fun _ ↦ ⟨le_min Γ.length_pos.le (le_max_left _ _), min_le_left _ _⟩
          have heq_At : A_t = Set.Icc 0 Γ.length ∩ nm_ext ⁻¹'
              (normalVec '' Set.Icc (Γ.angle t - Real.pi / 2) (Γ.angle t + Real.pi / 2)) := by
            ext s; simp only [A_t, mem_ofPred_eq, mem_inter_iff, mem_preimage]
            refine and_congr_right fun hs ↦ ?_
            simp [nm_ext, max_eq_right hs.1, min_eq_right hs.2]
          rw [heq_At]
          exact isClosed_Icc.inter (himg_cl.preimage hnm_ext_c)
        have hBt_meas : MeasurableSet B_t := measurableSet_Icc.diff hAt_closed.measurableSet
        calc ∫⁻ s in B_t, ENNReal.ofReal ((‖Γ.normal t - Γ.normal s‖ + ε)⁻¹)
            ≤ ∫⁻ _s in B_t, (1 : ℝ≥0∞) := setLIntegral_mono' hBt_meas hpw
          _ ≤ ∫⁻ _s in Set.Icc 0 Γ.length, (1 : ℝ≥0∞) := lintegral_mono_set Set.sdiff_subset
          _ = ENNReal.ofReal Γ.length := by
              rw [setLIntegral_one, Real.volume_Icc, sub_zero]
          _ ≤ ENNReal.ofReal (Γ.length * (1 + Real.log R)) :=
              ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right Γ.length_pos.le (by linarith))
      calc ∫⁻ s in Set.Icc 0 Γ.length, ENNReal.ofReal ((‖Γ.normal t - Γ.normal s‖ + ε)⁻¹)
          ≤ ∫⁻ s in A_t ∪ B_t, ENNReal.ofReal ((‖Γ.normal t - Γ.normal s‖ + ε)⁻¹) :=
            lintegral_mono_set hcov
        _ ≤ (∫⁻ s in A_t, ENNReal.ofReal ((‖Γ.normal t - Γ.normal s‖ + ε)⁻¹)) +
              ∫⁻ s in B_t, ENNReal.ofReal ((‖Γ.normal t - Γ.normal s‖ + ε)⁻¹) :=
            lintegral_union_le _ _ _
        _ ≤ ENNReal.ofReal ((3 * Real.pi / c_κ) * (1 + Real.log M_glob) * (1 + Real.log R)) +
              ENNReal.ofReal (Γ.length * (1 + Real.log R)) := add_le_add hAt_bd hBt_bd
        _ = ENNReal.ofReal (((3 * Real.pi / c_κ) * (1 + Real.log M_glob) + Γ.length) *
              (1 + Real.log R)) := by
            have hlm : 0 ≤ Real.log M_glob := Real.log_nonneg hM_glob_ge1
            have h1m : 0 < 1 + Real.log M_glob := by linarith
            rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg h3pi.le h1m.le) h1logR.le)
              (mul_nonneg Γ.length_pos.le h1logR.le)]
            congr 1; ring
    have h1 := Γ.generalEnergy_le_of_row_bound hε_pos hB_nn hcut_lo measurableSet_Icc Subset.rfl
      hrow_glob hf (fun _ ht hnot ↦ (hnot ht).elim)
    refine h1.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
    have hbg : B_glob_c ≤ C_base := le_max_left _ _
    dsimp [B_glob_c] at hbg
    nlinarith
  have hE_glob_C : Γ.generalEnergy R f ≤
      ENNReal.ofReal (C_log * (1 + Real.log R)) *
        ∫⁻ ξ, ENNReal.ofReal (‖f ξ‖ ^ 4) ∂Γ.surfaceMeasure := by
    refine hE_glob.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
    have h1 : 1 ≤ max 1 C_ball := le_max_left _ _
    dsimp [C_log]
    nlinarith [mul_nonneg hC_base_pos.le (by linarith : 0 ≤ 1 + Real.log R)]
  have hB_glob_C : ∫⁻ x in Metric.ball x₀ R, ENNReal.ofReal (‖Γ.extensionOp f x‖ ^ 4) ≤
      ENNReal.ofReal (C_log * (1 + Real.log R)) *
        ∫⁻ ξ, ENNReal.ofReal (‖f ξ‖ ^ 4) ∂Γ.surfaceMeasure := by
    calc ∫⁻ x in Metric.ball x₀ R, ENNReal.ofReal (‖Γ.extensionOp f x‖ ^ 4)
        ≤ ENNReal.ofReal C_ball * Γ.generalEnergy R f := hball hR x₀ hf
      _ ≤ ENNReal.ofReal C_ball *
            (ENNReal.ofReal (C_base * (1 + Real.log R)) *
              ∫⁻ ξ, ENNReal.ofReal (‖f ξ‖ ^ 4) ∂Γ.surfaceMeasure) :=
          mul_le_mul_of_nonneg_left hE_glob zero_le
      _ = ENNReal.ofReal (C_ball * C_base * (1 + Real.log R)) *
            ∫⁻ ξ, ENNReal.ofReal (‖f ξ‖ ^ 4) ∂Γ.surfaceMeasure := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hC_ball_pos.le, mul_assoc]
      _ ≤ ENNReal.ofReal (C_log * (1 + Real.log R)) *
            ∫⁻ ξ, ENNReal.ofReal (‖f ξ‖ ^ 4) ∂Γ.surfaceMeasure := by
          refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
          have h1 : C_ball ≤ max 1 C_ball := le_max_right _ _
          dsimp [C_log]
          nlinarith [mul_nonneg hC_base_pos.le (by linarith : 0 ≤ 1 + Real.log R)]
  have hf_int_of_l4 : eLpNorm f 4 Γ.surfaceMeasure < ⊤ → Integrable f Γ.surfaceMeasure := by
    intro hfin
    have hmem4 : MemLp f 4 Γ.surfaceMeasure := hfin
    have : IsFiniteMeasure Γ.surfaceMeasure := Γ.isFiniteMeasure_surfaceMeasure
    exact hmem4.integrable (by norm_num)
  have hLp_glob : eLpNorm (Γ.extensionOp f) 4 (volume.restrict (Metric.ball x₀ R)) ≤
      ENNReal.ofReal ((C_log * (1 + Real.log R)) ^ (1 / 4 : ℝ)) *
        eLpNorm f 4 Γ.surfaceMeasure := by
    refine eLpNorm_four_le_of_lintegral_le (mul_pos hC_log_pos h1logR) hf
      fun hfin ↦ ⟨?_, hB_glob_C⟩
    exact (Γ.continuous_extensionOp (hf_int_of_l4 hfin)).aestronglyMeasurable
  refine ⟨hE_glob_C, hB_glob_C, hLp_glob, fun {θ₀ δ} hδ0 hδ1 hsupp ↦ ?_⟩
  have hlog_loc_nn : 0 ≤ Real.log (1 + δ * R ^ (1 / 2 : ℝ)) :=
    Real.log_nonneg (by linarith [mul_nonneg hδ0 (Real.rpow_nonneg hRpos.le (1 / 2 : ℝ))])
  have h1log_loc : 0 < 1 + Real.log (1 + δ * R ^ (1 / 2 : ℝ)) := by linarith
  have hE_loc : Γ.generalEnergy R f ≤
      ENNReal.ofReal (C_base * (1 + Real.log (1 + δ * R ^ (1 / 2 : ℝ)))) *
        ∫⁻ ξ, ENNReal.ofReal (‖f ξ‖ ^ 4) ∂Γ.surfaceMeasure := by
    set E_arc := {s ∈ Set.Icc 0 Γ.length |
      Γ.normal s ∈ normalVec '' Set.Icc (θ₀ - δ / 2) (θ₀ + δ / 2)}
    have hE_closed : IsClosed E_arc := by
      have himg_cl : IsClosed (normalVec '' Set.Icc (θ₀ - δ / 2) (θ₀ + δ / 2)) :=
        (isCompact_Icc.image continuous_normalVec_gc).isClosed
      let nm_ext : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ Γ.normal (min Γ.length (max 0 s))
      have hnm_ext_c : Continuous nm_ext :=
        (Γ.continuousOn_normal.mono Γ.Icc_subset_paramDomain).comp_continuous
          (continuous_const.min (continuous_const.max continuous_id))
          fun _ ↦ ⟨le_min Γ.length_pos.le (le_max_left _ _), min_le_left _ _⟩
      have heq_Ea : E_arc = Set.Icc 0 Γ.length ∩ nm_ext ⁻¹'
          (normalVec '' Set.Icc (θ₀ - δ / 2) (θ₀ + δ / 2)) := by
        ext s; simp only [E_arc, mem_ofPred_eq, mem_inter_iff, mem_preimage]
        refine and_congr_right fun hs ↦ ?_
        simp [nm_ext, max_eq_right hs.1, min_eq_right hs.2]
      rw [heq_Ea]
      exact isClosed_Icc.inter (himg_cl.preimage hnm_ext_c)
    have hB_nn : 0 ≤ ((3 * Real.pi / c_κ) * (1 + Real.log M_loc)) *
        (1 + Real.log (1 + δ * R ^ (1 / 2 : ℝ))) := by
      have hlm : 0 ≤ Real.log M_loc := Real.log_nonneg hM_loc_ge1
      have h1ml : 0 < 1 + Real.log M_loc := by linarith
      exact mul_nonneg (mul_nonneg h3pi.le h1ml.le) h1log_loc.le
    have hrow_loc : ∀ t ∈ E_arc,
        ∫⁻ s in E_arc, ENNReal.ofReal ((‖Γ.normal t - Γ.normal s‖ + ε)⁻¹) ≤
          ENNReal.ofReal (((3 * Real.pi / c_κ) * (1 + Real.log M_loc)) *
            (1 + Real.log (1 + δ * R ^ (1 / 2 : ℝ)))) := by
      rintro t ⟨_, ⟨ψ_t, hψ_t, hnv_t⟩⟩
      rw [← hnv_t]
      have harc := setLIntegral_angle_arc_le Γ hc_κ hκ_lo hδ0
        (hδ1.trans (by linarith [Real.two_le_pi])) hε_pos hψ_t
      refine harc.trans (ENNReal.ofReal_le_ofReal ?_)
      have harg : 1 + (2 / Real.pi) * δ / ε ≤ M_loc * (1 + δ * R ^ (1 / 2 : ℝ)) := by
        have hde : (2 / Real.pi) * δ / ε =
            ((2 / Real.pi) * c_ρ⁻¹) * (δ * R ^ (1 / 2 : ℝ)) := by
          dsimp [ε]
          rw [div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv, hinv_rpow]
          ring
        rw [hde]
        have hm1 : 1 ≤ M_loc := hM_loc_ge1
        have hm2 : (2 / Real.pi) * c_ρ⁻¹ ≤ M_loc := le_max_right _ _
        nlinarith [mul_nonneg hδ0 (Real.rpow_nonneg hRpos.le (1 / 2 : ℝ))]
      have hlog_le : Real.log (1 + (2 / Real.pi) * δ / ε) ≤
          (1 + Real.log M_loc) * (1 + Real.log (1 + δ * R ^ (1 / 2 : ℝ))) := by
        have h1 := Real.log_le_log (by positivity) harg
        rw [Real.log_mul (by linarith)
          (by positivity : 1 + δ * R ^ (1 / 2 : ℝ) ≠ 0)] at h1
        have hlm : 0 ≤ Real.log M_loc := Real.log_nonneg hM_loc_ge1
        nlinarith
      exact (mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans_eq (by ring)
    have hf_supp_E : ∀ t ∈ Set.Icc 0 Γ.length, t ∉ E_arc → f (Γ.pos t) = 0 := by
      intro t ht hnot
      by_contra hnz
      apply hnot
      refine ⟨ht, ?_⟩
      rw [← Γ.gaussMap_pos ht]
      exact hsupp _ (by rw [carrier_def]; exact ⟨t, ht, rfl⟩) hnz
    have h1 := Γ.generalEnergy_le_of_row_bound hε_pos hB_nn hcut_lo hE_closed.measurableSet
      (fun _ h ↦ h.1) hrow_loc hf hf_supp_E
    refine h1.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
    have hbl : B_loc_c ≤ C_base := le_max_right _ _
    dsimp [B_loc_c] at hbl
    nlinarith
  have hE_loc_C : Γ.generalEnergy R f ≤
      ENNReal.ofReal (C_log * (1 + Real.log (1 + δ * R ^ (1 / 2 : ℝ)))) *
        ∫⁻ ξ, ENNReal.ofReal (‖f ξ‖ ^ 4) ∂Γ.surfaceMeasure := by
    refine hE_loc.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
    have h1 : 1 ≤ max 1 C_ball := le_max_left _ _
    dsimp [C_log]
    nlinarith [mul_nonneg hC_base_pos.le
      (by linarith : 0 ≤ 1 + Real.log (1 + δ * R ^ (1 / 2 : ℝ)))]
  have hB_loc_C : ∫⁻ x in Metric.ball x₀ R, ENNReal.ofReal (‖Γ.extensionOp f x‖ ^ 4) ≤
      ENNReal.ofReal (C_log * (1 + Real.log (1 + δ * R ^ (1 / 2 : ℝ)))) *
        ∫⁻ ξ, ENNReal.ofReal (‖f ξ‖ ^ 4) ∂Γ.surfaceMeasure := by
    calc ∫⁻ x in Metric.ball x₀ R, ENNReal.ofReal (‖Γ.extensionOp f x‖ ^ 4)
        ≤ ENNReal.ofReal C_ball * Γ.generalEnergy R f := hball hR x₀ hf
      _ ≤ ENNReal.ofReal C_ball *
            (ENNReal.ofReal (C_base * (1 + Real.log (1 + δ * R ^ (1 / 2 : ℝ)))) *
              ∫⁻ ξ, ENNReal.ofReal (‖f ξ‖ ^ 4) ∂Γ.surfaceMeasure) :=
          mul_le_mul_of_nonneg_left hE_loc zero_le
      _ = ENNReal.ofReal (C_ball * C_base * (1 + Real.log (1 + δ * R ^ (1 / 2 : ℝ)))) *
            ∫⁻ ξ, ENNReal.ofReal (‖f ξ‖ ^ 4) ∂Γ.surfaceMeasure := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hC_ball_pos.le, mul_assoc]
      _ ≤ ENNReal.ofReal (C_log * (1 + Real.log (1 + δ * R ^ (1 / 2 : ℝ)))) *
            ∫⁻ ξ, ENNReal.ofReal (‖f ξ‖ ^ 4) ∂Γ.surfaceMeasure := by
          refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
          have h1 : C_ball ≤ max 1 C_ball := le_max_right _ _
          dsimp [C_log]
          nlinarith [mul_nonneg hC_base_pos.le
            (by linarith : 0 ≤ 1 + Real.log (1 + δ * R ^ (1 / 2 : ℝ)))]
  have hLp_loc : eLpNorm (Γ.extensionOp f) 4 (volume.restrict (Metric.ball x₀ R)) ≤
      ENNReal.ofReal ((C_log * (1 + Real.log (1 + δ * R ^ (1 / 2 : ℝ)))) ^ (1 / 4 : ℝ)) *
        eLpNorm f 4 Γ.surfaceMeasure := by
    refine eLpNorm_four_le_of_lintegral_le (mul_pos hC_log_pos h1log_loc) hf
      fun hfin ↦ ⟨?_, hB_loc_C⟩
    exact (Γ.continuous_extensionOp (hf_int_of_l4 hfin)).aestronglyMeasurable
  exact ⟨hE_loc_C, hB_loc_C, hLp_loc⟩

end ConvexPlanarCurve

/-- Specialization of Corollary `cor:nondegenerate-logarithmic-bound` to `unitCircleCurve`,
recovering Tomas's local endpoint estimate $\|E_{\mathbb{S}^1} f\|_{L^4(B(x_0, R))} \lesssim
(1 + \log R)^{1/4} \|f\|_4$ (`10_intro_RGM-EN.tex:15-18`). -/
theorem unitCircle_logarithmic_bound :
    ∃ C_cir > 0, ∀ {R : ℝ}, 1 ≤ R → ∀ (x₀ : EuclideanSpace ℝ (Fin 2))
      {f : EuclideanSpace ℝ (Fin 2) → ℂ},
      AEStronglyMeasurable f unitCircleCurve.surfaceMeasure →
      eLpNorm (unitCircleCurve.extensionOp f) 4 (volume.restrict (Metric.ball x₀ R)) ≤
        ENNReal.ofReal ((C_cir * (1 + Real.log R)) ^ (1 / 4 : ℝ)) *
          eLpNorm f 4 unitCircleCurve.surfaceMeasure := by
  have hκ : ∀ ξ ∈ unitCircleCurve.carrier,
      1 ≤ unitCircleCurve.curvatureAt ξ ∧ unitCircleCurve.curvatureAt ξ ≤ 1 := by
    intro ξ hξ
    rw [ConvexPlanarCurve.carrier_def] at hξ
    rcases hξ with ⟨t, ht, rfl⟩
    rw [unitCircleCurve.curvatureAt_pos ht, unitCircleCurve_curvature]
    exact ⟨le_rfl, le_rfl⟩
  obtain ⟨C_log, hC_pos, h⟩ := unitCircleCurve.nondegenerate_logarithmic_bound zero_lt_one hκ
  exact ⟨C_log, hC_pos, fun {R} hR x₀ {f} hf ↦ (h hR x₀ hf).2.2.1⟩


end Papers.arxiv_2609_20643
