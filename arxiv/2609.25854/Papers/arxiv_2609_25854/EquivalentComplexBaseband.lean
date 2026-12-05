module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans Georg Brachtendorf, Kai Bittner, "A
   Multirate Transient Simulation Technique for Circuits described by Integro-Differential
   Equations", arXiv:2609.25854, https://arxiv.org/abs/2609.25854. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25854.HilbertAndBasebandSignal
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Multiplication

/-!
# Equivalent Complex Baseband LTI Systems and Multirate Compatibility

This module formalizes Section 6.2 (and re-exports Section 6.1 via `HilbertAndBasebandSignal`) of
Hans Georg Brachtendorf and Kai Bittner, *A Multirate Transient Simulation Technique for Circuits
described by Integro-Differential Equations* (`arXiv:2609.25854`), under standard Lean axioms.

## Main declarations

* `ecbFilterFreq`, `ecbImpulseL2`, `l1ConvL2`, `conv_L2_eq_fourierInv_mul`: baseband LTI filter
  multiplier `(1/2)(1 + sign(ω + ω₀)) H(ω + ω₀)`, `L¹ ⋆ L² → L²` convolution, Parseval `L² ⋆ L²`
  convolution identity, and the scalar baseband convolution theorem (`y_BB = h_BB ⋆ x_BB`).
* `FrobMat`, `cOpMatEquivFrob`, `fourierOp`, `hilbertOpL2`, `ecbImpulseOpL2`: Frobenius
  identification for `COpMat N` and the matrix/vector baseband convolution theorem.
* `ae_fourier_ecbSignalL2_eq_zero_of_lt`, `coeFn_fourier_ecbConvVec_eq_angFourier_shift`,
  `ae_modulated_causal_conv_L2_eq_ecbConvVec`, `angFourier_modulated_causal_conv_ecb_eq`,
  `ae_modulated_causal_conv_eq_ecbConvVec`: compatibility with the `(eq.8)` `k = 1` multirate
  transfer identity in frequency and time domains.
* `EcbWitness`, `ecbWitness`: non-degenerate `N = 2` MIMO witness at `ω₀ = 1` with causal
  `L¹ ∩ L²` matrix kernel and Gaussian-modulated cosine RF signal.

## Source correspondence

* Section 6.2 (LTI systems, Remark 6.2, Theorem at lines 685–689): `ecbFilterFreq`,
  `ecbImpulseL2`, `coeFn_fourier_ecbConv_eq_filter`, `coeFn_fourier_ecbConv_eq_mul`,
  `ae_ecbConv_eq_conv`, `continuous_ecbConv`, `ecbImpulseOpL2`,
  `coeFn_fourier_ecbConvVec_eq_filter`, `coeFn_fourier_ecbConvVec_eq_mul`,
  `ae_ecbConvVec_eq_conv`.
* Section 6.2 compatibility with `(eq.8)` at `k = 1` (lines 695–699):
  `ecbFilterFreq_eq_shift_of_gt`, `ae_fourier_ecbSignalL2_eq_zero_of_lt`,
  `coeFn_fourier_ecbConvVec_eq_angFourier_shift`, `ae_modulated_causal_conv_L2_eq_ecbConvVec`,
  `angFourier_modulated_causal_conv_ecb_eq`, `ae_modulated_causal_conv_eq_ecbConvVec`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_25854

open MeasureTheory Filter Topology
open scoped Convolution ENNReal FourierTransform RealInnerProductSpace SchwartzMap

/-! ### Equivalent complex baseband LTI filter multipliers and impulse responses -/

/-- Baseband LTI transfer multiplier `(1/2)(1 + sign(ω + ω₀)) H_RF(ω + ω₀)`. -/
def ecbFilterFreq {E : Type*} [SMul ℂ E] (ω₀ : ℝ) (H_RF : ℝ → E) (ω : ℝ) : E :=
  ((2 : ℂ)⁻¹ * ((1 + Real.sign (ω + ω₀) : ℝ) : ℂ)) • H_RF (ω + ω₀)

lemma ecbFilterFreq_def {E : Type*} [SMul ℂ E] (ω₀ : ℝ) (H_RF : ℝ → E) :
    ecbFilterFreq ω₀ H_RF =
      fun ω : ℝ ↦ ((2 : ℂ)⁻¹ * ((1 + Real.sign (ω + ω₀) : ℝ) : ℂ)) • H_RF (ω + ω₀) := rfl

@[simp, grind =]
lemma ecbFilterFreq_apply {E : Type*} [SMul ℂ E] (ω₀ : ℝ) (H_RF : ℝ → E) (ω : ℝ) :
    ecbFilterFreq ω₀ H_RF ω =
      ((2 : ℂ)⁻¹ * ((1 + Real.sign (ω + ω₀) : ℝ) : ℂ)) • H_RF (ω + ω₀) := rfl

/-- Above `-ω₀`, the ECB baseband filter equals the shifted RF transfer function `H_RF(ω + ω₀)`. -/
theorem ecbFilterFreq_eq_shift_of_gt {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (ω₀ : ℝ) (H_RF : ℝ → E) {ω : ℝ} (hω : -ω₀ < ω) :
    ecbFilterFreq ω₀ H_RF ω = H_RF (ω + ω₀) := by
  have hpos : 0 < ω + ω₀ := by linarith
  rw [ecbFilterFreq_apply, Real.sign_of_pos hpos]
  norm_num

/-- Below `-ω₀`, the ECB baseband filter vanishes identically. -/
theorem ecbFilterFreq_eq_zero_of_lt {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (ω₀ : ℝ) (H_RF : ℝ → E) {ω : ℝ} (hω : ω < -ω₀) :
    ecbFilterFreq ω₀ H_RF ω = 0 := by
  have hneg : ω + ω₀ < 0 := by linarith
  rw [ecbFilterFreq_apply, Real.sign_of_neg hneg]
  norm_num

/-- Pointwise algebraic identity at every frequency `ω ≠ -ω₀` (scalar case):
`H_BB(ω) X_BB(ω) = Y_BB(ω)`. -/
theorem ecbFilterFreq_mul_ecbSignalFreq_of_ne (ω₀ : ℝ) (H_RF X_RF : ℝ → ℂ)
    {ω : ℝ} (hω : ω ≠ -ω₀) :
    ecbFilterFreq ω₀ H_RF ω *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * analyticMultiplierPos (ω + ω₀) * X_RF (ω + ω₀)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * analyticMultiplierPos (ω + ω₀) *
        (H_RF (ω + ω₀) * X_RF (ω + ω₀)) := by
  have hne : ω + ω₀ ≠ 0 := by intro h; apply hω; linarith
  rw [ecbFilterFreq_apply, smul_eq_mul, analyticMultiplierPos_apply]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp [Real.sign_of_neg hlt]
  · simp [Real.sign_of_pos hgt]; ring

/-- Pointwise algebraic identity at every frequency `ω ≠ -ω₀` (operator/vector case). -/
theorem ecbFilterFreq_apply_ecbSignalFreq_of_ne {N : ℕ} (ω₀ : ℝ)
    (H_RF : ℝ → COpMat N) (X_RF : ℝ → CStateVec N) {ω : ℝ} (hω : ω ≠ -ω₀) :
    ecbFilterFreq ω₀ H_RF ω
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (analyticMultiplierPos (ω + ω₀) • X_RF (ω + ω₀))) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (analyticMultiplierPos (ω + ω₀) • H_RF (ω + ω₀) (X_RF (ω + ω₀))) := by
  have hne : ω + ω₀ ≠ 0 := by intro h; apply hω; linarith
  rw [ecbFilterFreq_apply, smul_apply, analyticMultiplierPos_apply]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp [Real.sign_of_neg hlt]
  · simp only [Real.sign_of_pos hgt, map_smul, smul_smul]
    norm_num

/-- Baseband impulse response transformation `h_BB(t) = (1/2)(h_RF(t) + j H{h_RF}(t)) e^{-j ω₀ t}`
on `L²(ℝ, F)`. -/
def ecbImpulseL2 (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (ω₀ : ℝ) : Lp F 2 (volume : Measure ℝ) →L[ℂ] Lp F 2 (volume : Measure ℝ) :=
  (2 : ℂ)⁻¹ • (modulateL2 F (-ω₀) ∘L analyticSignalPosL2 F)

lemma ecbImpulseL2_def (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (ω₀ : ℝ) :
    ecbImpulseL2 F ω₀ = (2 : ℂ)⁻¹ • (modulateL2 F (-ω₀) ∘L analyticSignalPosL2 F) := rfl

@[simp, grind =]
lemma ecbImpulseL2_apply (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (ω₀ : ℝ) (h : Lp F 2 (volume : Measure ℝ)) :
    ecbImpulseL2 F ω₀ h = (2 : ℂ)⁻¹ • modulateL2 F (-ω₀) (analyticSignalPosL2 F h) := rfl

theorem coeFn_fourier_ecbImpulseL2 (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (ω₀ : ℝ) (h : Lp F 2 (volume : Measure ℝ)) :
    (𝓕 (ecbImpulseL2 F ω₀ h) : Lp F 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ ((2 : ℂ)⁻¹ * analyticMultiplierPos (2 * Real.pi * ξ + ω₀)) •
        (𝓕 h : Lp F 2 (volume : Measure ℝ)) (ξ + ω₀ / (2 * Real.pi)) := by
  rw [ecbImpulseL2_apply, FourierSMul.fourier_smul]
  have htr := (measurePreserving_add_right (volume : Measure ℝ)
    (ω₀ / (2 * Real.pi))).quasiMeasurePreserving.ae (coeFn_fourier_analyticSignalPosL2 F h)
  filter_upwards [Lp.coeFn_smul (2 : ℂ)⁻¹
      (𝓕 (modulateL2 F (-ω₀) (analyticSignalPosL2 F h)) : Lp F 2 (volume : Measure ℝ)),
    coeFn_fourier_modulateL2 F ω₀ (analyticSignalPosL2 F h), htr] with ξ h₁ h₂ h₃
  rw [h₁, Pi.smul_apply, h₂, h₃, smul_smul]
  have harg : 2 * Real.pi * (ξ + ω₀ / (2 * Real.pi)) = 2 * Real.pi * ξ + ω₀ := by
    field_simp [Real.two_pi_pos.ne']
  rw [← harg, analyticMultiplierPos_twoPi_mul]

/-- Angular-frequency Fourier characterization of `ecbImpulseL2` for `h ∈ L¹ ∩ L²`. -/
theorem coeFn_fourier_ecbImpulseL2_toLp (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (ω₀ : ℝ) {h : ℝ → F}
    (hh₁ : Integrable h volume) (hh₂ : MemLp h 2 volume) :
    (𝓕 (ecbImpulseL2 F ω₀ (hh₂.toLp h)) : Lp F 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ ecbFilterFreq ω₀ (angFourier h) (2 * Real.pi * ξ) := by
  have htr := (measurePreserving_add_right (volume : Measure ℝ)
    (ω₀ / (2 * Real.pi))).quasiMeasurePreserving.ae (hh₁.coeFn_fourier_toLp hh₂)
  filter_upwards [coeFn_fourier_ecbImpulseL2 F ω₀ (hh₂.toLp h), htr] with ξ h₁ h₂
  rw [h₁, h₂, ecbFilterFreq_apply, analyticMultiplierPos_apply, angFourier_def]
  have harg : (2 * Real.pi * ξ + ω₀) / (2 * Real.pi) = ξ + ω₀ / (2 * Real.pi) := by
    field_simp [Real.two_pi_pos.ne']
  rw [harg]

/-! ### `L¹ ⋆ L² → L²` convolution and `L² ⋆ L²` Parseval convolution identity -/

lemma memLp_l1ConvL2 {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃) {h : ℝ → E₁} (hh₁ : Integrable h volume)
    (x : Lp E₂ 2 (volume : Measure ℝ)) : MemLp (h ⋆[B, volume] ⇑x) 2 volume :=
  (eLpNorm_convolution_le B hh₁.aestronglyMeasurable (Lp.aestronglyMeasurable x)
    (by norm_num)).trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top
      (memLp_one_iff_integrable.mpr hh₁).eLpNorm_lt_top) (Lp.eLpNorm_lt_top x))

/-- Convolution of an `L¹` kernel `h` with an `L²` signal `x` as an element of `L²`. -/
def l1ConvL2 {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃) (h : ℝ → E₁) (hh₁ : Integrable h volume)
    (x : Lp E₂ 2 (volume : Measure ℝ)) : Lp E₃ 2 (volume : Measure ℝ) :=
  (memLp_l1ConvL2 B hh₁ x).toLp (h ⋆[B, volume] ⇑x)

lemma l1ConvL2_def {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃) (h : ℝ → E₁) (hh₁ : Integrable h volume)
    (x : Lp E₂ 2 (volume : Measure ℝ)) :
    l1ConvL2 B h hh₁ x = (memLp_l1ConvL2 B hh₁ x).toLp (h ⋆[B, volume] ⇑x) := rfl

lemma coeFn_l1ConvL2 {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃) (h : ℝ → E₁) (hh₁ : Integrable h volume)
    (x : Lp E₂ 2 (volume : Measure ℝ)) :
    (l1ConvL2 B h hh₁ x : ℝ → E₃) =ᵐ[volume] (h ⋆[B, volume] ⇑x) :=
  (memLp_l1ConvL2 B hh₁ x).coeFn_toLp

private lemma ae_integrable_convolution_of_memLp_two {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₃]
    [NormedSpace ℂ E₃] (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃) {h : ℝ → E₁} (hh₁ : Integrable h volume)
    (x : Lp E₂ 2 (volume : Measure ℝ)) :
    ∀ᵐ t ∂volume, Integrable (fun s : ℝ ↦ B (h s) (x (t - s))) volume := by
  have hf : AEMeasurable (fun s : ℝ ↦ ‖h s‖ₑ) volume := hh₁.aestronglyMeasurable.eNorm
  have hg : AEMeasurable (fun s : ℝ ↦ ‖x s‖ₑ) volume := (Lp.aestronglyMeasurable x).eNorm
  let f' := hf.mk (fun s : ℝ ↦ ‖h s‖ₑ)
  let g' := hg.mk (fun s : ℝ ↦ ‖x s‖ₑ)
  have hf' : AEMeasurable f' volume := hf.measurable_mk.aemeasurable
  have hg' : AEMeasurable g' volume := hg.measurable_mk.aemeasurable
  have hsq := MeasureTheory.lintegral_lconvolution_sq_le (μ := volume) hf' hg'
  have hfin : (∫⁻ s : ℝ, f' s) ^ 2 * ∫⁻ t : ℝ, g' t ^ 2 < ⊤ := by
    have hh_fin : ∫⁻ s : ℝ, f' s < ⊤ := by
      rw [← lintegral_congr_ae hf.ae_eq_mk]
      simpa [eLpNorm_one_eq_lintegral_eNorm hh₁.aestronglyMeasurable] using
        (memLp_one_iff_integrable.mpr hh₁).eLpNorm_lt_top
    have hx_fin : ∫⁻ t : ℝ, g' t ^ 2 < ⊤ := by
      have hpow : (fun t : ℝ ↦ ‖x t‖ₑ ^ 2) =ᵐ[volume] fun t : ℝ ↦ g' t ^ 2 :=
        hg.ae_eq_mk.mono fun t (ht : ‖x t‖ₑ = g' t) ↦ by dsimp only; rw [ht]
      rw [← lintegral_congr_ae hpow]
      simpa [ENNReal.rpow_natCast] using
        lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by norm_num) ENNReal.ofNat_ne_top
          (Lp.memLp x).eLpNorm_lt_top
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top hh_fin) hx_fin
  have hmeas_conv : Measurable (f' ⋆ₗ[volume] g') := by
    have heq : (f' ⋆ₗ[volume] g') = fun t : ℝ ↦ ∫⁻ s : ℝ, f' s * g' (-s + t) ∂volume :=
      funext fun t ↦ MeasureTheory.lconvolution_def
    rw [heq]
    exact (hf.measurable_mk.comp measurable_fst |>.mul (hg.measurable_mk.comp
      (measurable_neg.comp measurable_fst |>.add measurable_snd))).lintegral_prod_left'
  have hae : ∀ᵐ t ∂volume, (f' ⋆ₗ[volume] g') t ^ 2 < ⊤ :=
    ae_lt_top (hmeas_conv.pow_const 2) (hsq.trans_lt hfin).ne
  filter_upwards [hae] with t ht
  have hlt : (f' ⋆ₗ[volume] g') t < ⊤ := by
    by_contra hge
    rw [not_lt, top_le_iff] at hge
    rw [hge] at ht
    simp at ht
  have hqt := (Measure.measurePreserving_sub_left (volume : Measure ℝ) t).quasiMeasurePreserving
  refine ⟨B.aestronglyMeasurable_comp₂ hh₁.aestronglyMeasurable
    ((Lp.aestronglyMeasurable x).comp_quasiMeasurePreserving hqt), ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  refine (lintegral_mono fun s ↦ B.le_opENorm₂ (h s) (x (t - s))).trans_lt ?_
  have heq : ∫⁻ s : ℝ, ‖h s‖ₑ * ‖x (t - s)‖ₑ ∂volume = (f' ⋆ₗ[volume] g') t := by
    rw [MeasureTheory.lconvolution_def]
    refine lintegral_congr_ae ?_
    filter_upwards [hf.ae_eq_mk, hqt.ae hg.ae_eq_mk] with s hs₁ hs₂
    rw [hs₁, hs₂, neg_add_eq_sub]
  have hmul : (∫⁻ s : ℝ, ‖B‖ₑ * ‖h s‖ₑ * ‖x (t - s)‖ₑ ∂volume) =
      ‖B‖ₑ * ∫⁻ s : ℝ, ‖h s‖ₑ * ‖x (t - s)‖ₑ ∂volume := by
    simp_rw [mul_assoc]
    exact lintegral_const_mul' ‖B‖ₑ (fun s ↦ ‖h s‖ₑ * ‖x (t - s)‖ₑ) eNorm_ne_top
  rw [hmul, heq]
  exact ENNReal.mul_lt_top eNorm_lt_top hlt

/-- Bundled continuous linear convolution operator `x ↦ h ⋆ x` from `L²(ℝ, E₂)` to
`L²(ℝ, E₃)` for `h ∈ L¹(ℝ, E₁)`. -/
def l1ConvL2CLM {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃) (h : ℝ → E₁) (hh₁ : Integrable h volume) :
    Lp E₂ 2 (volume : Measure ℝ) →L[ℂ] Lp E₃ 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := l1ConvL2 B h hh₁
      map_add' := fun x y ↦ by
        apply Lp.ext
        filter_upwards [coeFn_l1ConvL2 B h hh₁ (x + y), coeFn_l1ConvL2 B h hh₁ x,
          coeFn_l1ConvL2 B h hh₁ y, Lp.coeFn_add (l1ConvL2 B h hh₁ x) (l1ConvL2 B h hh₁ y),
          ae_integrable_convolution_of_memLp_two B hh₁ x,
          ae_integrable_convolution_of_memLp_two B hh₁ y] with t hxy hx hy hadd hix hiy
        rw [hxy, hadd, Pi.add_apply, hx, hy, convolution_def, convolution_def, convolution_def]
        have hpt : (fun s : ℝ ↦ B (h s) ((x + y : Lp E₂ 2 volume) (t - s))) =ᵐ[volume]
            fun s : ℝ ↦ B (h s) (x (t - s)) + B (h s) (y (t - s)) := by
          have ha := (Measure.measurePreserving_sub_left (volume : Measure ℝ)
            t).quasiMeasurePreserving.ae (Lp.coeFn_add x y)
          filter_upwards [ha] with s hs
          rw [hs, Pi.add_apply, map_add]
        rw [integral_congr_ae hpt, integral_add hix hiy]
      map_smul' := fun c x ↦ by
        apply Lp.ext
        filter_upwards [coeFn_l1ConvL2 B h hh₁ (c • x), coeFn_l1ConvL2 B h hh₁ x,
          Lp.coeFn_smul c (l1ConvL2 B h hh₁ x)] with t hcx hx hsm
        rw [hcx, RingHom.id_apply, hsm, Pi.smul_apply, hx, convolution_def, convolution_def,
          ← integral_smul]
        refine integral_congr_ae ?_
        have ha := (Measure.measurePreserving_sub_left (volume : Measure ℝ)
          t).quasiMeasurePreserving.ae (Lp.coeFn_smul c x)
        filter_upwards [ha] with s hs
        rw [hs, Pi.smul_apply, map_smul] }
    (‖B‖ * ∫ t : ℝ, ‖h t‖) fun x ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, l1ConvL2_def, Lp.norm_toLp]
      have hbd := eLpNorm_convolution_le B hh₁.aestronglyMeasurable (Lp.aestronglyMeasurable x)
        (p := 2) (by norm_num)
      have hfin : eLpNorm (h ⋆[B, volume] ⇑x) 2 volume ≤
          ENNReal.ofReal ((‖B‖ * ∫ t : ℝ, ‖h t‖) * ‖x‖) := by
        refine hbd.trans ?_
        have h1 : eLpNorm h 1 volume = ENNReal.ofReal (∫ t : ℝ, ‖h t‖) := by
          rw [eLpNorm_one_eq_lintegral_eNorm hh₁.aestronglyMeasurable,
            ← ofReal_integral_norm_eq_lintegral_eNorm hh₁]
        have h2 : ENNReal.ofReal ‖x‖ = eLpNorm (⇑x) 2 volume := by
          rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top x).ne]
        rw [h1, ← h2, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg B),
          ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg B) (integral_nonneg fun _ ↦ norm_nonneg _))]
      rw [Lp.norm_def]
      exact ENNReal.toReal_le_of_le_ofReal
        (mul_nonneg (mul_nonneg (norm_nonneg B) (integral_nonneg fun _ ↦ norm_nonneg _))
          (norm_nonneg x)) hfin

lemma l1ConvL2CLM_apply {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃) (h : ℝ → E₁) (hh₁ : Integrable h volume)
    (x : Lp E₂ 2 (volume : Measure ℝ)) : l1ConvL2CLM B h hh₁ x = l1ConvL2 B h hh₁ x := by
  simp [l1ConvL2CLM]

/-- Fourier transform of `L¹ ⋆ L²` convolution:
`𝓕 (h ⋆[B] x) ξ = B (𝓕 h ξ) (𝓕 x ξ)` a.e. -/
theorem coeFn_fourier_l1ConvL2 {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [CompleteSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [InnerProductSpace ℂ E₃] [CompleteSpace E₃]
    (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃) {h : ℝ → E₁} (hh₁ : Integrable h volume)
    (x : Lp E₂ 2 (volume : Measure ℝ)) :
    (𝓕 (l1ConvL2 B h hh₁ x) : Lp E₃ 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ B (𝓕 h ξ) ((𝓕 x : Lp E₂ 2 (volume : Measure ℝ)) ξ) := by
  have hA : Continuous (fun g : Lp E₂ 2 (volume : Measure ℝ) ↦
      (𝓕 (l1ConvL2CLM B h hh₁ g) : Lp E₃ 2 (volume : Measure ℝ))) :=
    (FourierTransform.fourierCLM ℂ (Lp E₃ 2 volume)).continuous.comp
      (l1ConvL2CLM B h hh₁).continuous
  have hB : Continuous (fun g : Lp E₂ 2 (volume : Measure ℝ) ↦
      (𝓕 g : Lp E₂ 2 (volume : Measure ℝ))) :=
    (FourierTransform.fourierCLM ℂ (Lp E₂ 2 volume)).continuous
  obtain ⟨φ, hae₁, hae₂⟩ := exists_schwartz_seq_ae_pair _ _ hA hB x
  have hsch : ∀ᵐ ξ ∂volume, ∀ m : ℕ,
      ((𝓕 (l1ConvL2 B h hh₁ ((φ m).toLp 2 (volume : Measure ℝ))) :
        Lp E₃ 2 (volume : Measure ℝ)) : ℝ → E₃) ξ =
        B (𝓕 h ξ) (((𝓕 ((φ m).toLp 2 (volume : Measure ℝ)) :
          Lp E₂ 2 (volume : Measure ℝ)) : ℝ → E₂) ξ) := by
    refine ae_all_iff.mpr fun m ↦ ?_
    set ψ : 𝓢(ℝ, E₂) := φ m
    have hconv_eq : (h ⋆[B, volume] ⇑(ψ.toLp 2 (volume : Measure ℝ))) = h ⋆[B, volume] ⇑ψ := by
      funext t
      refine integral_congr_ae ?_
      have ha := (Measure.measurePreserving_sub_left (volume : Measure ℝ)
        t).quasiMeasurePreserving.ae (ψ.coeFn_toLp 2 volume)
      filter_upwards [ha] with s hs
      rw [hs]
    have hconv_int : Integrable (h ⋆[B, volume] ⇑ψ) volume :=
      hh₁.integrable_convolution B ψ.integrable
    have hconv_mem2 : MemLp (h ⋆[B, volume] ⇑ψ) 2 volume := by
      simpa only [hconv_eq] using memLp_l1ConvL2 B hh₁ (ψ.toLp 2 volume)
    have hlp_eq : l1ConvL2 B h hh₁ (ψ.toLp 2 (volume : Measure ℝ)) =
        hconv_mem2.toLp (h ⋆[B, volume] ⇑ψ) := by
      apply Lp.ext
      filter_upwards [coeFn_l1ConvL2 B h hh₁ (ψ.toLp 2 volume), hconv_mem2.coeFn_toLp]
        with t ht₁ ht₂
      rw [ht₁, hconv_eq, ht₂]
    have h1 := hconv_int.coeFn_fourier_toLp hconv_mem2
    rw [← hlp_eq] at h1
    have h3 : ((𝓕 (ψ.toLp 2 (volume : Measure ℝ)) : Lp E₂ 2 (volume : Measure ℝ)) : ℝ → E₂)
        =ᵐ[volume] 𝓕 (⇑ψ) := by
      rw [SchwartzMap.toLp_fourier_eq]
      exact (𝓕 ψ).coeFn_toLp 2 volume
    filter_upwards [h1, h3] with ξ hξ₁ hξ₃
    rw [hξ₁, Real.fourier_bilin_convolution_eq B hh₁ ψ.integrable ξ, hξ₃]
  filter_upwards [hae₁, hae₂, hsch] with ξ hξ₁ hξ₂ hξs
  simp only [l1ConvL2CLM_apply] at hξ₁
  refine tendsto_nhds_unique hξ₁ ?_
  have hlim : Tendsto
      (fun m ↦ B (𝓕 h ξ) (((𝓕 ((φ m).toLp 2 (volume : Measure ℝ)) :
        Lp E₂ 2 (volume : Measure ℝ)) : ℝ → E₂) ξ))
      atTop (𝓝 (B (𝓕 h ξ) (((𝓕 x : Lp E₂ 2 (volume : Measure ℝ)) : ℝ → E₂) ξ))) :=
    ((B (𝓕 h ξ)).continuous.tendsto _).comp hξ₂
  exact hlim.congr fun m ↦ (hξs m).symm

private def subLeftLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (t : ℝ) :
    Lp E 2 (volume : Measure ℝ) →L[ℂ] Lp E 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦
        ((Lp.memLp g).comp_measurePreserving (Measure.measurePreserving_sub_left volume t)).toLp
          (⇑g ∘ fun y : ℝ ↦ t - y)
      map_add' := fun g₁ g₂ ↦ by
        apply Lp.ext
        have m1 := (Lp.memLp g₁).comp_measurePreserving
          (Measure.measurePreserving_sub_left volume t)
        have m2 := (Lp.memLp g₂).comp_measurePreserving
          (Measure.measurePreserving_sub_left volume t)
        have m12 := (Lp.memLp (g₁ + g₂)).comp_measurePreserving
          (Measure.measurePreserving_sub_left volume t)
        have hadd := (Measure.measurePreserving_sub_left (volume : Measure ℝ)
          t).quasiMeasurePreserving.ae (Lp.coeFn_add g₁ g₂)
        filter_upwards [m1.coeFn_toLp, m2.coeFn_toLp, m12.coeFn_toLp,
          Lp.coeFn_add (m1.toLp (⇑g₁ ∘ fun y : ℝ ↦ t - y)) (m2.toLp (⇑g₂ ∘ fun y : ℝ ↦ t - y)),
          hadd] with y a1 a2 a12 a3 a4
        rw [a12, a3, Pi.add_apply, a1, a2]
        exact a4
      map_smul' := fun c g ↦ by
        apply Lp.ext
        have m1 := (Lp.memLp g).comp_measurePreserving
          (Measure.measurePreserving_sub_left volume t)
        have mc := (Lp.memLp (c • g)).comp_measurePreserving
          (Measure.measurePreserving_sub_left volume t)
        have hsm := (Measure.measurePreserving_sub_left (volume : Measure ℝ)
          t).quasiMeasurePreserving.ae (Lp.coeFn_smul c g)
        filter_upwards [m1.coeFn_toLp, mc.coeFn_toLp,
          Lp.coeFn_smul c (m1.toLp (⇑g ∘ fun y : ℝ ↦ t - y)), hsm] with y a1 a2 a3 a4
        rw [a2, RingHom.id_apply, a3, Pi.smul_apply, a1]
        exact a4 }
    1 fun g ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, one_mul, Lp.norm_toLp]
      have hg : eLpNorm (⇑g ∘ fun y : ℝ ↦ t - y) 2 volume = eLpNorm (⇑g) 2 volume :=
        eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable g)
          (Measure.measurePreserving_sub_left volume t)
      rw [hg, ← Lp.norm_def]

private lemma coeFn_subLeftLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (t : ℝ) (g : Lp E 2 (volume : Measure ℝ)) :
    (subLeftLp t g : ℝ → E) =ᵐ[volume] fun y : ℝ ↦ g (t - y) :=
  ((Lp.memLp g).comp_measurePreserving (Measure.measurePreserving_sub_left volume t)).coeFn_toLp

private lemma memLp_fourierChar_top (t : ℝ) :
    MemLp (fun ξ : ℝ ↦ (𝐞 ⟪ξ, t⟫ : ℂ)) ∞ volume := by
  have hcont : Continuous (fun ξ : ℝ ↦ (𝐞 ⟪ξ, t⟫ : ℂ)) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_inner (𝕜 := ℝ).comp (continuous_id.prodMk continuous_const)))
  exact memLp_top_of_bound hcont.aestronglyMeasurable 1
    (Eventually.of_forall fun ξ : ℝ ↦ by simp [Circle.norm_coe])

private def charMulLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (t : ℝ) :
    Lp E 2 (volume : Measure ℝ) →L[ℂ] Lp E 2 (volume : Measure ℝ) :=
  Lp.multiplicationOperator ((memLp_fourierChar_top t).toLp _)

private lemma coeFn_charMulLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (t : ℝ) (g : Lp E 2 (volume : Measure ℝ)) :
    (charMulLp t g : ℝ → E) =ᵐ[volume] fun ξ : ℝ ↦ (𝐞 ⟪ξ, t⟫ : ℂ) • g ξ := by
  rw [charMulLp]
  filter_upwards [Lp.multiplicationOperator_ae ((memLp_fourierChar_top t).toLp _) g,
    (memLp_fourierChar_top t).coeFn_toLp] with ξ h₁ h₂
  rw [h₁, h₂]

/-- **Parseval convolution identity on `L² × L²`**: for all `f ∈ L²(ℝ, E₁)`, `g ∈ L²(ℝ, E₂)`,
and every `t : ℝ`, `(f ⋆[B] g) t = 𝓕⁻ (fun ξ ↦ B (𝓕 f ξ) (𝓕 g ξ)) t`. -/
theorem conv_L2_eq_fourierInv_mul {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℂ E₁] [CompleteSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    [CompleteSpace E₂] [NormedAddCommGroup E₃] [InnerProductSpace ℂ E₃] [CompleteSpace E₃]
    (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃) (f : Lp E₁ 2 (volume : Measure ℝ))
    (g : Lp E₂ 2 (volume : Measure ℝ)) (t : ℝ) :
    ((⇑f : ℝ → E₁) ⋆[B, volume] (⇑g : ℝ → E₂)) t =
      𝓕⁻ (fun ξ : ℝ ↦ B ((𝓕 f : Lp E₁ 2 (volume : Measure ℝ)) ξ)
        ((𝓕 g : Lp E₂ 2 (volume : Measure ℝ)) ξ)) t := by
  have hLHS : ∀ (u : Lp E₁ 2 (volume : Measure ℝ)) (v : Lp E₂ 2 (volume : Measure ℝ)),
      ((⇑u : ℝ → E₁) ⋆[B, volume] (⇑v : ℝ → E₂)) t =
        B.lpPairing volume 2 2 u (subLeftLp t v) := fun u v ↦ by
    rw [B.lpPairing_eq_integral, convolution_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_subLeftLp t v] with y hy
    rw [hy]
  have hRHS : ∀ (u : Lp E₁ 2 (volume : Measure ℝ)) (v : Lp E₂ 2 (volume : Measure ℝ)),
      𝓕⁻ (fun ξ : ℝ ↦ B ((𝓕 u : Lp E₁ 2 (volume : Measure ℝ)) ξ)
          ((𝓕 v : Lp E₂ 2 (volume : Measure ℝ)) ξ)) t =
        B.lpPairing volume 2 2 (𝓕 u : Lp E₁ 2 (volume : Measure ℝ))
          (charMulLp t (𝓕 v : Lp E₂ 2 (volume : Measure ℝ))) := fun u v ↦ by
    rw [B.lpPairing_eq_integral, Real.fourierInv_eq]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_charMulLp t (𝓕 v : Lp E₂ 2 (volume : Measure ℝ))] with ξ hξ
    rw [hξ, map_smul]
    rfl
  rw [hLHS f g, hRHS f g]
  have hstep1 : ∀ (φ : 𝓢(ℝ, E₁)) (v : Lp E₂ 2 (volume : Measure ℝ)),
      B.lpPairing volume 2 2 (φ.toLp 2 volume) (subLeftLp t v) =
        B.lpPairing volume 2 2 (𝓕 (φ.toLp 2 volume) : Lp E₁ 2 volume)
          (charMulLp t (𝓕 v : Lp E₂ 2 volume)) := fun φ v ↦ by
    refine DenseRange.induction_on
      (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := E₂) (p := 2) (μ := volume)
        ENNReal.ofNat_ne_top) v ?_ fun ψ ↦ ?_
    · refine isClosed_eq ?_ ?_
      · exact (B.lpPairing volume 2 2 (φ.toLp 2 volume)).continuous.comp (subLeftLp t).continuous
      · exact (B.lpPairing volume 2 2 (𝓕 (φ.toLp 2 volume) : Lp E₁ 2 volume)).continuous.comp
          ((charMulLp t).continuous.comp
            (FourierTransform.fourierCLM ℂ (Lp E₂ 2 volume)).continuous)
    · rw [SchwartzMap.toLpCLM_apply, ← hLHS, ← hRHS]
      have hconv_pt : ((⇑(φ.toLp 2 volume) : ℝ → E₁) ⋆[B, volume] ⇑(ψ.toLp 2 volume)) t =
          (⇑φ ⋆[B, volume] ⇑ψ) t := by
        rw [convolution_def, convolution_def]
        refine integral_congr_ae ?_
        have hψs := (Measure.measurePreserving_sub_left (volume : Measure ℝ)
          t).quasiMeasurePreserving.ae (ψ.coeFn_toLp 2 volume)
        filter_upwards [φ.coeFn_toLp 2 volume, hψs] with y h₁ h₂
        rw [h₁, h₂]
      have hF_pt : 𝓕⁻ (fun ξ : ℝ ↦
            B ((𝓕 (φ.toLp 2 volume) : Lp E₁ 2 volume) ξ)
              ((𝓕 (ψ.toLp 2 volume) : Lp E₂ 2 volume) ξ)) t =
          𝓕⁻ (fun ξ : ℝ ↦ B (𝓕 (⇑φ) ξ) (𝓕 (⇑ψ) ξ)) t := by
        rw [Real.fourierInv_eq, Real.fourierInv_eq]
        refine integral_congr_ae ?_
        have hφF : ((𝓕 (φ.toLp 2 volume) : Lp E₁ 2 volume) : ℝ → E₁) =ᵐ[volume] 𝓕 (⇑φ) := by
          rw [SchwartzMap.toLp_fourier_eq]; exact (𝓕 φ).coeFn_toLp 2 volume
        have hψF : ((𝓕 (ψ.toLp 2 volume) : Lp E₂ 2 volume) : ℝ → E₂) =ᵐ[volume] 𝓕 (⇑ψ) := by
          rw [SchwartzMap.toLp_fourier_eq]; exact (𝓕 ψ).coeFn_toLp 2 volume
        filter_upwards [hφF, hψF] with ξ h₁ h₂
        rw [h₁, h₂]
      rw [hconv_pt, hF_pt, ← SchwartzMap.convolution_apply B φ ψ t]
      have hfin := FourierPair.fourierInv_fourier_eq (F := 𝓢(ℝ, E₃))
        (SchwartzMap.convolution B φ ψ)
      have hfin_t := congrArg (fun u : 𝓢(ℝ, E₃) ↦ u t) hfin
      have hpair : 𝓕⁻ (⇑(SchwartzMap.pairing B (𝓕 φ) (𝓕 ψ))) t =
          𝓕⁻ (fun ξ : ℝ ↦ B (𝓕 (⇑φ) ξ) (𝓕 (⇑ψ) ξ)) t := by
        rw [Real.fourierInv_eq, Real.fourierInv_eq]
        refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
        simp only [SchwartzMap.pairing_apply_apply, SchwartzMap.fourier_coe]
      rw [← hpair]
      simpa only [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_convolution] using hfin_t.symm
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := E₁) (p := 2) (μ := volume)
      ENNReal.ofNat_ne_top) f ?_ fun φ ↦ ?_
  · refine isClosed_eq ?_ ?_
    · exact (B.lpPairing volume 2 2).flip (subLeftLp t g) |>.continuous
    · exact ((B.lpPairing volume 2 2).flip
        (charMulLp t (𝓕 g : Lp E₂ 2 volume))).continuous.comp
        (FourierTransform.fourierCLM ℂ (Lp E₁ 2 volume)).continuous
  · exact hstep1 φ g

/-- Continuity of the `L² ⋆ L²` convolution `(⇑f ⋆[B, volume] ⇑g)`. -/
theorem continuous_conv_L2 {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℂ E₁] [CompleteSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    [CompleteSpace E₂] [NormedAddCommGroup E₃] [InnerProductSpace ℂ E₃] [CompleteSpace E₃]
    (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃) (f : Lp E₁ 2 (volume : Measure ℝ))
    (g : Lp E₂ 2 (volume : Measure ℝ)) :
    Continuous ((⇑f : ℝ → E₁) ⋆[B, volume] (⇑g : ℝ → E₂)) := by
  have hfun : ((⇑f : ℝ → E₁) ⋆[B, volume] (⇑g : ℝ → E₂)) =
      𝓕⁻ (fun ξ : ℝ ↦ B ((𝓕 f : Lp E₁ 2 volume) ξ) ((𝓕 g : Lp E₂ 2 volume) ξ)) :=
    funext (conv_L2_eq_fourierInv_mul B f g)
  rw [hfun]
  have hint : Integrable (fun ξ : ℝ ↦
      B ((𝓕 f : Lp E₁ 2 volume) ξ) ((𝓕 g : Lp E₂ 2 volume) ξ)) volume := by
    have hv := L1.integrable_coeFn (B.holderL volume 2 2 1 (𝓕 f : Lp E₁ 2 volume)
      (𝓕 g : Lp E₂ 2 volume))
    rw [ContinuousLinearMap.holderL_apply_apply] at hv
    exact hv.congr (B.coeFn_holder (p := 2) (q := 2) (r := 1)
      (𝓕 f : Lp E₁ 2 volume) (𝓕 g : Lp E₂ 2 volume))
  exact hint.continuous_fourierInv

private lemma ae_eq_conv_of_fourier_eq_bilin {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℂ E₁] [CompleteSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    [CompleteSpace E₂] [NormedAddCommGroup E₃] [InnerProductSpace ℂ E₃] [CompleteSpace E₃]
    (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃) (f : Lp E₁ 2 (volume : Measure ℝ))
    (g : Lp E₂ 2 (volume : Measure ℝ)) (y : Lp E₃ 2 (volume : Measure ℝ))
    (hy : (𝓕 y : Lp E₃ 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ B ((𝓕 f : Lp E₁ 2 volume) ξ) ((𝓕 g : Lp E₂ 2 volume) ξ)) :
    ∀ᵐ t ∂volume, (y : ℝ → E₃) t = ((⇑f : ℝ → E₁) ⋆[B, volume] (⇑g : ℝ → E₂)) t := by
  let v : Lp E₃ 1 (volume : Measure ℝ) := B.holder 1 (𝓕 f : Lp E₁ 2 volume) (𝓕 g : Lp E₂ 2 volume)
  have hdist : 𝓕 (y : 𝓢'(ℝ, E₃)) = (v : 𝓢'(ℝ, E₃)) := by
    ext φ
    rw [Lp.fourier_toTemperedDistribution_eq, Lp.toTemperedDistribution_apply,
      Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hy, B.coeFn_holder (p := 2) (q := 2) (r := 1)
      (𝓕 f : Lp E₁ 2 volume) (𝓕 g : Lp E₂ 2 volume)] with ξ h₁ h₂
    rw [h₁, ← h₂]
  have hae := Lp.ae_eq_fourierInv_of_fourier_eq hdist
  filter_upwards [hae] with t ht
  rw [ht, conv_L2_eq_fourierInv_mul B f g t, Real.fourierInv_eq, Real.fourierInv_eq]
  refine integral_congr_ae ?_
  filter_upwards [B.coeFn_holder (p := 2) (q := 2) (r := 1)
    (𝓕 f : Lp E₁ 2 volume) (𝓕 g : Lp E₂ 2 volume)] with ξ hξ
  rw [hξ]

/-! ### Baseband LTI convolution theorem (scalar case) -/

/-- Frequency-domain multiplier form of baseband LTI convolution (scalar case):
the ECB output signal `y_BB` of `y_RF = h_RF ⋆ x_RF` satisfies
`Y_BB(ω) = H_BB(ω) X_BB(ω)` a.e. -/
theorem coeFn_fourier_ecbConv_eq_filter (ω₀ : ℝ) {h_RF : ℝ → ℂ}
    (hh₁ : Integrable h_RF volume) (x_RF : Lp ℂ 2 (volume : Measure ℝ)) :
    (𝓕 (ecbSignalL2 ℂ ω₀ (l1ConvL2 (ContinuousLinearMap.mul ℂ ℂ) h_RF hh₁ x_RF)) :
      Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ ecbFilterFreq ω₀ (angFourier h_RF) (2 * Real.pi * ξ) *
        (𝓕 (ecbSignalL2 ℂ ω₀ x_RF) : Lp ℂ 2 (volume : Measure ℝ)) ξ := by
  have hy_conv := (measurePreserving_add_right (volume : Measure ℝ)
    (ω₀ / (2 * Real.pi))).quasiMeasurePreserving.ae
    (coeFn_fourier_l1ConvL2 (ContinuousLinearMap.mul ℂ ℂ) hh₁ x_RF)
  filter_upwards [coeFn_fourier_ecbSignalL2 ℂ ω₀
      (l1ConvL2 (ContinuousLinearMap.mul ℂ ℂ) h_RF hh₁ x_RF),
    coeFn_fourier_ecbSignalL2 ℂ ω₀ x_RF, hy_conv,
    Measure.ae_ne (volume : Measure ℝ) (-ω₀ / (2 * Real.pi))] with ξ hy hx hc hne
  rw [hy, hx, hc]
  simp only [ContinuousLinearMap.mul_apply', smul_eq_mul]
  have harg : (2 * Real.pi * ξ + ω₀) / (2 * Real.pi) = ξ + ω₀ / (2 * Real.pi) := by
    field_simp [Real.two_pi_pos.ne']
  have hne' : 2 * Real.pi * ξ ≠ -ω₀ := by
    intro h
    apply hne
    field_simp [Real.two_pi_pos.ne'] at h ⊢
    linarith
  have hmul := ecbFilterFreq_mul_ecbSignalFreq_of_ne ω₀ (angFourier h_RF)
    (fun ω ↦ (𝓕 x_RF : Lp ℂ 2 (volume : Measure ℝ)) (ω / (2 * Real.pi))) hne'
  rw [angFourier_def, harg] at hmul
  simpa only [angFourier_def, harg, mul_assoc] using hmul.symm

/-- Frequency-domain `L²` product form of baseband LTI convolution (scalar case):
`𝓕 y_BB ξ = 𝓕 h_BB ξ * 𝓕 x_BB ξ` a.e. -/
theorem coeFn_fourier_ecbConv_eq_mul (ω₀ : ℝ) {h_RF : ℝ → ℂ}
    (hh₁ : Integrable h_RF volume) (hh₂ : MemLp h_RF 2 volume)
    (x_RF : Lp ℂ 2 (volume : Measure ℝ)) :
    (𝓕 (ecbSignalL2 ℂ ω₀ (l1ConvL2 (ContinuousLinearMap.mul ℂ ℂ) h_RF hh₁ x_RF)) :
      Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ (𝓕 (ecbImpulseL2 ℂ ω₀ (hh₂.toLp h_RF)) : Lp ℂ 2 (volume : Measure ℝ)) ξ *
        (𝓕 (ecbSignalL2 ℂ ω₀ x_RF) : Lp ℂ 2 (volume : Measure ℝ)) ξ := by
  filter_upwards [coeFn_fourier_ecbConv_eq_filter ω₀ hh₁ x_RF,
    coeFn_fourier_ecbImpulseL2_toLp ℂ ω₀ hh₁ hh₂] with ξ h₁ h₂
  rw [h₁, h₂]

/-- Time-domain baseband LTI convolution identity (scalar case):
`y_BB(t) = (h_BB ⋆ x_BB)(t)` a.e. -/
theorem ae_ecbConv_eq_conv (ω₀ : ℝ) {h_RF : ℝ → ℂ} (hh₁ : Integrable h_RF volume)
    (hh₂ : MemLp h_RF 2 volume) (x_RF : Lp ℂ 2 (volume : Measure ℝ)) :
    ∀ᵐ t ∂volume,
      (ecbSignalL2 ℂ ω₀ (l1ConvL2 (ContinuousLinearMap.mul ℂ ℂ) h_RF hh₁ x_RF) : ℝ → ℂ) t =
        ((⇑(ecbImpulseL2 ℂ ω₀ (hh₂.toLp h_RF)) : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
          (⇑(ecbSignalL2 ℂ ω₀ x_RF) : ℝ → ℂ)) t :=
  ae_eq_conv_of_fourier_eq_bilin (ContinuousLinearMap.mul ℂ ℂ)
    (ecbImpulseL2 ℂ ω₀ (hh₂.toLp h_RF)) (ecbSignalL2 ℂ ω₀ x_RF)
    (ecbSignalL2 ℂ ω₀ (l1ConvL2 (ContinuousLinearMap.mul ℂ ℂ) h_RF hh₁ x_RF))
    (coeFn_fourier_ecbConv_eq_mul ω₀ hh₁ hh₂ x_RF)

/-- Continuity of the scalar baseband convolution `h_BB ⋆ x_BB`. -/
theorem continuous_ecbConv (ω₀ : ℝ) {h_RF : ℝ → ℂ} (hh₂ : MemLp h_RF 2 volume)
    (x_RF : Lp ℂ 2 (volume : Measure ℝ)) :
    Continuous ((⇑(ecbImpulseL2 ℂ ω₀ (hh₂.toLp h_RF)) : ℝ → ℂ) ⋆[
      ContinuousLinearMap.mul ℂ ℂ, volume]
      (⇑(ecbSignalL2 ℂ ω₀ x_RF) : ℝ → ℂ)) :=
  continuous_conv_L2 (ContinuousLinearMap.mul ℂ ℂ)
    (ecbImpulseL2 ℂ ω₀ (hh₂.toLp h_RF)) (ecbSignalL2 ℂ ω₀ x_RF)

/-! ### Matrix / Operator `COpMat N` Frobenius identification and baseband convolution -/

/-- Frobenius Euclidean space `ℂ^{N × N}` isomorphic to `COpMat N`. -/
abbrev FrobMat (N : ℕ) := EuclideanSpace ℂ (Fin N × Fin N)

/-- Continuous linear equivalence between operator matrices `COpMat N` and the Frobenius Hilbert
space `FrobMat N = EuclideanSpace ℂ (Fin N × Fin N)`. -/
def cOpMatEquivFrob {N : ℕ} : COpMat N ≃L[ℂ] FrobMat N :=
  let e : COpMat N ≃ₗ[ℂ] FrobMat N :=
    { toFun := fun A ↦ WithLp.toLp 2 (fun p : Fin N × Fin N ↦
        ((Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)).symm A) p.1 p.2)
      invFun := fun v ↦
        Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (Matrix.of fun i j ↦ v (i, j))
      left_inv := fun A ↦ by
        dsimp only
        have hM : Matrix.of (fun i j ↦
              ((Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)).symm A) i j) =
            (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)).symm A := by
          ext i j; rfl
        rw [hM]
        exact (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)).apply_symm_apply A
      right_inv := fun v ↦ by
        ext ⟨i, j⟩
        have hM : (Matrix.of fun a b ↦ v (a, b)) =
            (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)).symm
              (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (Matrix.of fun a b ↦ v (a, b))) :=
          ((Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)).symm_apply_apply _).symm
        change ((Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)).symm
          (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (Matrix.of fun a b ↦ v (a, b)))) i j =
            v (i, j)
        rw [← hM]
        rfl
      map_add' := fun A B ↦ by ext ⟨i, j⟩; simp
      map_smul' := fun c A ↦ by ext ⟨i, j⟩; simp }
  have : FiniteDimensional ℂ (COpMat N) := e.symm.finiteDimensional
  { e with
    continuous_toFun := e.toLinearMap.continuous_of_finiteDimensional
    continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }

lemma cOpMatEquivFrob_apply {N : ℕ} (A : COpMat N) (p : Fin N × Fin N) :
    cOpMatEquivFrob A p = ((Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)).symm A) p.1 p.2 := rfl

lemma cOpMatEquivFrob_symm_apply {N : ℕ} (v : FrobMat N) :
    cOpMatEquivFrob.symm v =
      Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (Matrix.of fun i j ↦ v (i, j)) := rfl

private lemma cOpMatEquivFrob_fourier {N : ℕ} {H : ℝ → COpMat N}
    (hH : Integrable H volume) (ξ : ℝ) :
    cOpMatEquivFrob (𝓕 H ξ) = 𝓕 (fun t ↦ cOpMatEquivFrob (H t)) ξ := by
  rw [Real.fourier_eq, Real.fourier_eq]
  have hint : Integrable (fun t : ℝ ↦ 𝐞 (-⟪t, ξ⟫) • H t) volume :=
    (Real.fourierIntegral_convergent_iff ξ).mpr hH
  have hcomm := (cOpMatEquivFrob (N := N)).toContinuousLinearMap.integral_comp_comm hint
  change (cOpMatEquivFrob (N := N)).toContinuousLinearMap (∫ v : ℝ, 𝐞 (-⟪v, ξ⟫) • H v) =
    ∫ v : ℝ, 𝐞 (-⟪v, ξ⟫) • (cOpMatEquivFrob (N := N)).toContinuousLinearMap (H v)
  rw [← hcomm]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [Circle.smul_def, map_smul]

/-- Operator-valued `L²` Fourier transform on `Lp (COpMat N) 2 volume` via `cOpMatEquivFrob`. -/
def fourierOp {N : ℕ} (H : Lp (COpMat N) 2 (volume : Measure ℝ)) :
    Lp (COpMat N) 2 (volume : Measure ℝ) :=
  cOpMatEquivFrob.symm.toContinuousLinearMap.compLpL 2 volume
    (𝓕 (cOpMatEquivFrob.toContinuousLinearMap.compLpL 2 volume H) : Lp (FrobMat N) 2 volume)

lemma fourierOp_def {N : ℕ} (H : Lp (COpMat N) 2 (volume : Measure ℝ)) :
    fourierOp H = cOpMatEquivFrob.symm.toContinuousLinearMap.compLpL 2 volume
      (𝓕 (cOpMatEquivFrob.toContinuousLinearMap.compLpL 2 volume H) : Lp (FrobMat N) 2 volume) :=
  rfl

/-- Hilbert transform on operator-valued `L²` kernels `Lp (COpMat N) 2 volume`. -/
def hilbertOpL2 {N : ℕ} :
    Lp (COpMat N) 2 (volume : Measure ℝ) →L[ℂ] Lp (COpMat N) 2 (volume : Measure ℝ) :=
  cOpMatEquivFrob.symm.toContinuousLinearMap.compLpL 2 volume ∘L
    hilbertL2 (FrobMat N) ∘L
    cOpMatEquivFrob.toContinuousLinearMap.compLpL 2 volume

lemma hilbertOpL2_def (N : ℕ) :
    hilbertOpL2 (N := N) =
      cOpMatEquivFrob.symm.toContinuousLinearMap.compLpL 2 volume ∘L
        hilbertL2 (FrobMat N) ∘L
        cOpMatEquivFrob.toContinuousLinearMap.compLpL 2 volume := rfl

/-- Analytic signal operator `H + j H{H}` on `Lp (COpMat N) 2 volume`. -/
def analyticSignalPosOpL2 {N : ℕ} :
    Lp (COpMat N) 2 (volume : Measure ℝ) →L[ℂ] Lp (COpMat N) 2 (volume : Measure ℝ) :=
  ContinuousLinearMap.id ℂ (Lp (COpMat N) 2 (volume : Measure ℝ)) +
    Complex.I • hilbertOpL2 (N := N)

/-- ECB impulse-response operator on `Lp (COpMat N) 2 volume`. -/
def ecbImpulseOpCLM {N : ℕ} (ω₀ : ℝ) :
    Lp (COpMat N) 2 (volume : Measure ℝ) →L[ℂ] Lp (COpMat N) 2 (volume : Measure ℝ) :=
  (2 : ℂ)⁻¹ • (modulateL2 (COpMat N) (-ω₀) ∘L analyticSignalPosOpL2)

/-- Equivalent baseband impulse-response `h_BB ∈ L²(ℝ, COpMat N)` of a real kernel `h ∈ L²`. -/
def ecbImpulseOpL2 {N : ℕ} (ω₀ : ℝ) (h : ℝ → OpMat N) (hh₂ : MemLp h 2 volume) :
    Lp (COpMat N) 2 (volume : Measure ℝ) :=
  ecbImpulseOpCLM ω₀ ((opMatToComplexCLM.comp_memLp' hh₂).toLp (opMatToComplex ∘ h))

lemma ecbImpulseOpL2_def {N : ℕ} (ω₀ : ℝ) (h : ℝ → OpMat N) (hh₂ : MemLp h 2 volume) :
    ecbImpulseOpL2 ω₀ h hh₂ =
      ecbImpulseOpCLM ω₀ ((opMatToComplexCLM.comp_memLp' hh₂).toLp (opMatToComplex ∘ h)) := rfl

private lemma compLpL_cOpMatEquivFrob_ecbImpulseOpCLM {N : ℕ} (ω₀ : ℝ)
    (H : Lp (COpMat N) 2 (volume : Measure ℝ)) :
    (cOpMatEquivFrob (N := N)).toContinuousLinearMap.compLpL 2 volume (ecbImpulseOpCLM ω₀ H) =
      ecbImpulseL2 (FrobMat N) ω₀
        ((cOpMatEquivFrob (N := N)).toContinuousLinearMap.compLpL 2 volume H) := by
  have he : ∀ K : Lp (FrobMat N) 2 (volume : Measure ℝ),
      (cOpMatEquivFrob (N := N)).toContinuousLinearMap.compLpL 2 (volume : Measure ℝ)
        ((cOpMatEquivFrob (N := N)).symm.toContinuousLinearMap.compLpL 2 (volume : Measure ℝ) K) =
        K := fun K ↦ by
      apply Lp.ext
      filter_upwards [(cOpMatEquivFrob (N := N)).toContinuousLinearMap.coeFn_compLpL
          ((cOpMatEquivFrob (N := N)).symm.toContinuousLinearMap.compLpL 2
            (volume : Measure ℝ) K),
        (cOpMatEquivFrob (N := N)).symm.toContinuousLinearMap.coeFn_compLpL K] with t h₁ h₂
      rw [h₁, h₂, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply]
  have hm := congrArg (fun T ↦ T (analyticSignalPosOpL2 H))
    (compLpL_modulateL2 (cOpMatEquivFrob (N := N)).toContinuousLinearMap (-ω₀))
  simp only [ContinuousLinearMap.comp_apply] at hm
  rw [ecbImpulseOpCLM, smul_apply, ContinuousLinearMap.comp_apply, map_smul, hm, ecbImpulseL2_apply]
  congr 2
  rw [analyticSignalPosOpL2, add_apply, ContinuousLinearMap.id_apply, smul_apply, map_add,
    map_smul, analyticSignalPosL2_apply]
  congr 2
  rw [hilbertOpL2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, he]

/-- Fourier characterization of `ecbImpulseOpL2`: `𝓕 h_BB = H_BB(ω)` a.e. -/
theorem coeFn_fourierOp_ecbImpulseOpL2 {N : ℕ} (ω₀ : ℝ) {h : ℝ → OpMat N}
    (hh₁ : Integrable h volume) (hh₂ : MemLp h 2 volume) :
    (fourierOp (ecbImpulseOpL2 ω₀ h hh₂) : ℝ → COpMat N) =ᵐ[volume]
      fun ξ : ℝ ↦ ecbFilterFreq ω₀ (angFourier (opMatToComplex ∘ h)) (2 * Real.pi * ξ) := by
  have hc₁ : Integrable (opMatToComplex ∘ h) volume := opMatToComplexCLM.integrable_comp hh₁
  have hf₁ : Integrable (fun t ↦ cOpMatEquivFrob (opMatToComplex (h t))) volume :=
    (cOpMatEquivFrob (N := N)).toContinuousLinearMap.integrable_comp hc₁
  have hf₂ : MemLp (fun t ↦ cOpMatEquivFrob (opMatToComplex (h t))) 2 volume :=
    (cOpMatEquivFrob (N := N)).toContinuousLinearMap.comp_memLp'
      (opMatToComplexCLM.comp_memLp' hh₂)
  have hcomp_eq : (cOpMatEquivFrob (N := N)).toContinuousLinearMap.compLpL 2 volume
      ((opMatToComplexCLM.comp_memLp' hh₂).toLp (opMatToComplex ∘ h)) =
      hf₂.toLp (fun t ↦ cOpMatEquivFrob (opMatToComplex (h t))) := by
    apply Lp.ext
    filter_upwards [(cOpMatEquivFrob (N := N)).toContinuousLinearMap.coeFn_compLpL
        ((opMatToComplexCLM.comp_memLp' hh₂).toLp (opMatToComplex ∘ h)),
      MemLp.coeFn_toLp (f := opMatToComplex ∘ h) (opMatToComplexCLM.comp_memLp' hh₂),
      hf₂.coeFn_toLp] with t h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    rfl
  rw [fourierOp_def, ecbImpulseOpL2_def, compLpL_cOpMatEquivFrob_ecbImpulseOpCLM, hcomp_eq]
  filter_upwards [(cOpMatEquivFrob (N := N)).symm.toContinuousLinearMap.coeFn_compLpL
      (𝓕 (ecbImpulseL2 (FrobMat N) ω₀
        (hf₂.toLp (fun t ↦ cOpMatEquivFrob (opMatToComplex (h t))))) : Lp (FrobMat N) 2 volume),
    coeFn_fourier_ecbImpulseL2_toLp (FrobMat N) ω₀ hf₁ hf₂] with ξ h₁ h₂
  rw [h₁, h₂, ContinuousLinearEquiv.coe_coe, ecbFilterFreq_apply, ecbFilterFreq_apply, map_smul]
  congr 1
  rw [angFourier_def, angFourier_def]
  have hf' := cOpMatEquivFrob_fourier hc₁ ((2 * Real.pi * ξ + ω₀) / (2 * Real.pi))
  change (cOpMatEquivFrob (N := N)).symm (𝓕 (fun t ↦ cOpMatEquivFrob ((opMatToComplex ∘ h) t))
      ((2 * Real.pi * ξ + ω₀) / (2 * Real.pi))) =
    𝓕 (opMatToComplex ∘ h) ((2 * Real.pi * ξ + ω₀) / (2 * Real.pi))
  rw [← hf', ContinuousLinearEquiv.symm_apply_apply]

/-- Frequency-domain multiplier form of baseband LTI convolution (matrix/vector case):
`Y_BB(ω) = H_BB(ω) X_BB(ω)` a.e. -/
theorem coeFn_fourier_ecbConvVec_eq_filter {N : ℕ} (ω₀ : ℝ) {h : ℝ → OpMat N}
    (hh₁ : Integrable h volume) (x_RF : Lp (CStateVec N) 2 (volume : Measure ℝ)) :
    (𝓕 (ecbSignalL2 (CStateVec N) ω₀
        (l1ConvL2 (ContinuousLinearMap.id ℂ (COpMat N)) (opMatToComplex ∘ h)
          (opMatToComplexCLM.integrable_comp hh₁) x_RF)) :
      Lp (CStateVec N) 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ ecbFilterFreq ω₀ (angFourier (opMatToComplex ∘ h)) (2 * Real.pi * ξ)
        ((𝓕 (ecbSignalL2 (CStateVec N) ω₀ x_RF) : Lp (CStateVec N) 2 (volume : Measure ℝ)) ξ) := by
  have hy_conv := (measurePreserving_add_right (volume : Measure ℝ)
    (ω₀ / (2 * Real.pi))).quasiMeasurePreserving.ae
    (coeFn_fourier_l1ConvL2 (ContinuousLinearMap.id ℂ (COpMat N)) (h := opMatToComplex ∘ h)
      (opMatToComplexCLM.integrable_comp hh₁) x_RF)
  filter_upwards [coeFn_fourier_ecbSignalL2 (CStateVec N) ω₀
      (l1ConvL2 (ContinuousLinearMap.id ℂ (COpMat N)) (opMatToComplex ∘ h)
        (opMatToComplexCLM.integrable_comp hh₁) x_RF),
    coeFn_fourier_ecbSignalL2 (CStateVec N) ω₀ x_RF, hy_conv,
    Measure.ae_ne (volume : Measure ℝ) (-ω₀ / (2 * Real.pi))] with ξ hy hx hc hne
  rw [hy, hx, hc]
  simp only [ContinuousLinearMap.id_apply]
  have harg : (2 * Real.pi * ξ + ω₀) / (2 * Real.pi) = ξ + ω₀ / (2 * Real.pi) := by
    field_simp [Real.two_pi_pos.ne']
  have hne' : 2 * Real.pi * ξ ≠ -ω₀ := by
    intro h
    apply hne
    field_simp [Real.two_pi_pos.ne'] at h ⊢
    linarith
  have hm := ecbFilterFreq_apply_ecbSignalFreq_of_ne ω₀
    (angFourier (opMatToComplex ∘ h))
    (fun ω ↦ (𝓕 x_RF : Lp (CStateVec N) 2 (volume : Measure ℝ)) (ω / (2 * Real.pi))) hne'
  rw [angFourier_def, harg] at hm
  simpa only [angFourier_def, harg] using hm.symm

/-- Frequency-domain `L²` product form of baseband LTI convolution (matrix/vector case):
`𝓕 y_BB ξ = (fourierOp h_BB ξ) (𝓕 x_BB ξ)` a.e. -/
theorem coeFn_fourier_ecbConvVec_eq_mul {N : ℕ} (ω₀ : ℝ) {h : ℝ → OpMat N}
    (hh₁ : Integrable h volume) (hh₂ : MemLp h 2 volume)
    (x_RF : Lp (CStateVec N) 2 (volume : Measure ℝ)) :
    (𝓕 (ecbSignalL2 (CStateVec N) ω₀
        (l1ConvL2 (ContinuousLinearMap.id ℂ (COpMat N)) (opMatToComplex ∘ h)
          (opMatToComplexCLM.integrable_comp hh₁) x_RF)) :
      Lp (CStateVec N) 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ (fourierOp (ecbImpulseOpL2 ω₀ h hh₂) : ℝ → COpMat N) ξ
        ((𝓕 (ecbSignalL2 (CStateVec N) ω₀ x_RF) : Lp (CStateVec N) 2 (volume : Measure ℝ)) ξ) := by
  filter_upwards [coeFn_fourier_ecbConvVec_eq_filter ω₀ hh₁ x_RF,
    coeFn_fourierOp_ecbImpulseOpL2 ω₀ hh₁ hh₂] with ξ h₁ h₂
  rw [h₁, h₂]

/-- Time-domain baseband LTI convolution identity (matrix/vector case):
`y_BB(t) = (h_BB ⋆[id] x_BB)(t)` a.e. -/
theorem ae_ecbConvVec_eq_conv {N : ℕ} (ω₀ : ℝ) {h : ℝ → OpMat N}
    (hh₁ : Integrable h volume) (hh₂ : MemLp h 2 volume)
    (x_RF : Lp (CStateVec N) 2 (volume : Measure ℝ)) :
    ∀ᵐ t ∂volume,
      (ecbSignalL2 (CStateVec N) ω₀
        (l1ConvL2 (ContinuousLinearMap.id ℂ (COpMat N)) (opMatToComplex ∘ h)
          (opMatToComplexCLM.integrable_comp hh₁) x_RF) : ℝ → CStateVec N) t =
        ((⇑(ecbImpulseOpL2 ω₀ h hh₂) : ℝ → COpMat N) ⋆[ContinuousLinearMap.id ℂ (COpMat N), volume]
          (⇑(ecbSignalL2 (CStateVec N) ω₀ x_RF) : ℝ → CStateVec N)) t := by
  let h_BB := ecbImpulseOpL2 ω₀ h hh₂
  let h_frob : Lp (FrobMat N) 2 (volume : Measure ℝ) :=
    cOpMatEquivFrob.toContinuousLinearMap.compLpL 2 volume h_BB
  let B_frob : FrobMat N →L[ℂ] CStateVec N →L[ℂ] CStateVec N :=
    ContinuousLinearMap.id ℂ (COpMat N) ∘L cOpMatEquivFrob.symm.toContinuousLinearMap
  let x_BB := ecbSignalL2 (CStateVec N) ω₀ x_RF
  let y_BB := ecbSignalL2 (CStateVec N) ω₀
    (l1ConvL2 (ContinuousLinearMap.id ℂ (COpMat N)) (opMatToComplex ∘ h)
      (opMatToComplexCLM.integrable_comp hh₁) x_RF)
  have hy_frob : (𝓕 y_BB : Lp (CStateVec N) 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ B_frob ((𝓕 h_frob : Lp (FrobMat N) 2 (volume : Measure ℝ)) ξ)
        ((𝓕 x_BB : Lp (CStateVec N) 2 (volume : Measure ℝ)) ξ) := by
    have hf : (fourierOp h_BB : ℝ → COpMat N) =ᵐ[volume]
        fun ξ ↦ cOpMatEquivFrob.symm ((𝓕 h_frob : Lp (FrobMat N) 2 volume) ξ) :=
      cOpMatEquivFrob.symm.toContinuousLinearMap.coeFn_compLpL _
    filter_upwards [coeFn_fourier_ecbConvVec_eq_mul ω₀ hh₁ hh₂ x_RF, hf] with ξ h₁ h₂
    rw [h₁, h₂]
    rfl
  have hae := ae_eq_conv_of_fourier_eq_bilin B_frob h_frob x_BB y_BB hy_frob
  have hconv_eq : ((⇑h_frob : ℝ → FrobMat N) ⋆[B_frob, volume] (⇑x_BB : ℝ → CStateVec N)) =
      ((⇑h_BB : ℝ → COpMat N) ⋆[ContinuousLinearMap.id ℂ (COpMat N), volume]
        (⇑x_BB : ℝ → CStateVec N)) := by
    funext t
    rw [convolution_def, convolution_def]
    refine integral_congr_ae ?_
    filter_upwards [cOpMatEquivFrob.toContinuousLinearMap.coeFn_compLpL h_BB] with s hs
    dsimp only [B_frob, h_frob]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe, hs, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
    rfl
  filter_upwards [hae] with t ht
  rw [ht, hconv_eq]

/-- Continuity of the matrix/vector baseband convolution `h_BB ⋆[id] x_BB`. -/
theorem continuous_ecbConvVec {N : ℕ} (ω₀ : ℝ) {h : ℝ → OpMat N} (hh₂ : MemLp h 2 volume)
    (x_RF : Lp (CStateVec N) 2 (volume : Measure ℝ)) :
    Continuous ((⇑(ecbImpulseOpL2 ω₀ h hh₂) : ℝ → COpMat N) ⋆[
      ContinuousLinearMap.id ℂ (COpMat N), volume]
      (⇑(ecbSignalL2 (CStateVec N) ω₀ x_RF) : ℝ → CStateVec N)) := by
  let h_BB := ecbImpulseOpL2 ω₀ h hh₂
  let h_frob : Lp (FrobMat N) 2 (volume : Measure ℝ) :=
    cOpMatEquivFrob.toContinuousLinearMap.compLpL 2 volume h_BB
  let B_frob : FrobMat N →L[ℂ] CStateVec N →L[ℂ] CStateVec N :=
    ContinuousLinearMap.id ℂ (COpMat N) ∘L cOpMatEquivFrob.symm.toContinuousLinearMap
  have hconv_eq : ((⇑h_BB : ℝ → COpMat N) ⋆[ContinuousLinearMap.id ℂ (COpMat N), volume]
      (⇑(ecbSignalL2 (CStateVec N) ω₀ x_RF) : ℝ → CStateVec N)) =
      ((⇑h_frob : ℝ → FrobMat N) ⋆[B_frob, volume]
        (⇑(ecbSignalL2 (CStateVec N) ω₀ x_RF) : ℝ → CStateVec N)) := by
    funext t
    rw [convolution_def, convolution_def]
    refine integral_congr_ae ?_
    filter_upwards [cOpMatEquivFrob.toContinuousLinearMap.coeFn_compLpL h_BB] with s hs
    dsimp only [B_frob, h_frob]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe, hs, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
    rfl
  rw [hconv_eq]
  exact continuous_conv_L2 B_frob h_frob (ecbSignalL2 (CStateVec N) ω₀ x_RF)

/-! ### Compatibility with the `k = 1` multirate transfer identity -/

/-- For frequencies below `-ω₀` (`2π ξ + ω₀ < 0`), the Fourier transform of `ecbSignalL2`
vanishes almost everywhere. -/
theorem ae_fourier_ecbSignalL2_eq_zero_of_lt (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (ω₀ : ℝ) (x : Lp F 2 (volume : Measure ℝ)) :
    ∀ᵐ ξ ∂volume, 2 * Real.pi * ξ + ω₀ < 0 →
      (𝓕 (ecbSignalL2 F ω₀ x) : Lp F 2 (volume : Measure ℝ)) ξ = 0 := by
  filter_upwards [coeFn_fourier_ecbSignalL2 F ω₀ x] with ξ hξ hlt
  rw [hξ, analyticMultiplierPos_neg hlt, zero_smul, smul_zero]

/-- Frequency-domain compatibility with the single-mode modulated transfer identity:
`𝓕 y_BB ξ = H(2π ξ + ω₀) (𝓕 x_BB ξ)` a.e. -/
theorem coeFn_fourier_ecbConvVec_eq_angFourier_shift {N : ℕ} (ω₀ : ℝ) {h : ℝ → OpMat N}
    (hh₁ : Integrable h volume) (x_RF : Lp (CStateVec N) 2 (volume : Measure ℝ)) :
    (𝓕 (ecbSignalL2 (CStateVec N) ω₀
        (l1ConvL2 (ContinuousLinearMap.id ℂ (COpMat N)) (opMatToComplex ∘ h)
          (opMatToComplexCLM.integrable_comp hh₁) x_RF)) :
      Lp (CStateVec N) 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ angFourier (opMatToComplex ∘ h) (2 * Real.pi * ξ + ω₀)
        ((𝓕 (ecbSignalL2 (CStateVec N) ω₀ x_RF) : Lp (CStateVec N) 2 (volume : Measure ℝ)) ξ) := by
  filter_upwards [coeFn_fourier_ecbConvVec_eq_filter ω₀ hh₁ x_RF,
    ae_fourier_ecbSignalL2_eq_zero_of_lt (CStateVec N) ω₀ x_RF,
    Measure.ae_ne (volume : Measure ℝ) (-ω₀ / (2 * Real.pi))] with ξ h₁ hlt hne
  rw [h₁]
  have hne' : 2 * Real.pi * ξ ≠ -ω₀ := by
    intro heq
    apply hne
    field_simp [Real.two_pi_pos.ne'] at heq ⊢
    linarith
  rcases lt_or_gt_of_ne hne' with hlt_w | hgt_w
  · have hx0 : (𝓕 (ecbSignalL2 (CStateVec N) ω₀ x_RF) :
        Lp (CStateVec N) 2 (volume : Measure ℝ)) ξ = 0 := hlt (by linarith)
    rw [hx0, map_zero, map_zero]
  · rw [ecbFilterFreq_eq_shift_of_gt ω₀ (angFourier (opMatToComplex ∘ h)) hgt_w]

/-- Time-domain `L²` compatibility with the modulated causal convolution at unit carrier index:
`τ ↦ ∫_0^∞ e^{-j ω₀ τ'} h(τ') x_BB(τ - τ') dτ'` agrees a.e. with `y_BB`. -/
theorem ae_modulated_causal_conv_L2_eq_ecbConvVec {N : ℕ} (ω₀ : ℝ) {h : ℝ → OpMat N}
    (hc : IsCausal h) (hh₁ : Integrable h volume)
    (x_RF : Lp (CStateVec N) 2 (volume : Measure ℝ)) :
    (fun τ : ℝ ↦ ∫ τ' in Set.Ici (0 : ℝ),
        Complex.exp (-Complex.I * 1 * (ω₀ : ℂ) * (τ' : ℂ)) •
          opMatToComplex (h τ') ((ecbSignalL2 (CStateVec N) ω₀ x_RF) (τ - τ'))) =ᵐ[volume]
      (ecbSignalL2 (CStateVec N) ω₀
        (l1ConvL2 (ContinuousLinearMap.id ℂ (COpMat N)) (opMatToComplex ∘ h)
          (opMatToComplexCLM.integrable_comp hh₁) x_RF) : ℝ → CStateVec N) := by
  let hmod : ℝ → COpMat N := fun τ' ↦
    Complex.exp (-Complex.I * 1 * (ω₀ : ℂ) * (τ' : ℂ)) • opMatToComplex (h τ')
  have hh_c : Integrable (opMatToComplex ∘ h) volume := opMatToComplexCLM.integrable_comp hh₁
  have hhmod_int : Integrable hmod volume := by
    have hcont : Continuous (fun τ' : ℝ ↦ Complex.exp (-Complex.I * 1 * (ω₀ : ℂ) * (τ' : ℂ))) := by
      fun_prop
    refine hh_c.norm.mono' (hcont.aestronglyMeasurable.smul hh_c.aestronglyMeasurable)
      (.of_forall fun τ' ↦ ?_)
    have harg : -Complex.I * 1 * (ω₀ : ℂ) * (τ' : ℂ) = ((-(ω₀ * τ') : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [norm_smul, harg, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact le_rfl
  let lhsLp := l1ConvL2 (ContinuousLinearMap.id ℂ (COpMat N)) hmod hhmod_int
    (ecbSignalL2 (CStateVec N) ω₀ x_RF)
  let rhsLp := ecbSignalL2 (CStateVec N) ω₀
    (l1ConvL2 (ContinuousLinearMap.id ℂ (COpMat N)) (opMatToComplex ∘ h)
      (opMatToComplexCLM.integrable_comp hh₁) x_RF)
  have hFeq : (𝓕 lhsLp : Lp (CStateVec N) 2 (volume : Measure ℝ)) = 𝓕 rhsLp := by
    apply Lp.ext
    filter_upwards [coeFn_fourier_l1ConvL2 (ContinuousLinearMap.id ℂ (COpMat N)) (h := hmod)
        hhmod_int (ecbSignalL2 (CStateVec N) ω₀ x_RF),
      coeFn_fourier_ecbConvVec_eq_angFourier_shift ω₀ hh₁ x_RF] with ξ h₁ h₂
    rw [h₁, h₂]
    simp only [ContinuousLinearMap.id_apply]
    have hshift : 𝓕 hmod ξ = angFourier (opMatToComplex ∘ h) (2 * Real.pi * ξ + ω₀) := by
      rw [← angFourier_twoPi_mul hmod ξ]
      have hmod_eq : hmod = fun t : ℝ ↦
          Complex.exp (-Complex.I * ↑(1 : ℤ) * (ω₀ : ℂ) * (t : ℂ)) • opMatToComplex (h t) := by
        funext t
        simp [hmod]
      rw [hmod_eq]
      simpa only [Function.comp_def, Int.cast_one, one_mul] using
        angFourier_modulated_impulse h ω₀ 1 (2 * Real.pi * ξ)
    rw [hshift]
  have hLpEq : lhsLp = rhsLp := (Lp.fourierTransformₗᵢ ℝ (CStateVec N)).injective hFeq
  have hconv_eq : (fun τ : ℝ ↦ ∫ τ' in Set.Ici (0 : ℝ),
        Complex.exp (-Complex.I * 1 * (ω₀ : ℂ) * (τ' : ℂ)) •
          opMatToComplex (h τ') ((ecbSignalL2 (CStateVec N) ω₀ x_RF) (τ - τ'))) =
      (hmod ⋆[ContinuousLinearMap.id ℂ (COpMat N), volume]
        (⇑(ecbSignalL2 (CStateVec N) ω₀ x_RF) : ℝ → CStateVec N)) := by
    funext τ
    simp only [convolution_def, ContinuousLinearMap.id_apply, hmod, smul_apply]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := Set.Ici 0)
      fun τ' hτ' ↦ ?_
    simp [hc τ' (lt_of_not_ge hτ')]
  rw [hconv_eq]
  have hLpEq' : (lhsLp : ℝ → CStateVec N) = (rhsLp : ℝ → CStateVec N) :=
    congrArg (fun u : Lp (CStateVec N) 2 volume ↦ (u : ℝ → CStateVec N)) hLpEq
  filter_upwards [coeFn_l1ConvL2 (ContinuousLinearMap.id ℂ (COpMat N)) hmod hhmod_int
    (ecbSignalL2 (CStateVec N) ω₀ x_RF)] with τ hτ
  rw [← hτ, hLpEq']

/-- Time-domain `L¹ ∩ L²` compatibility with `angFourier_modulated_causal_conv` at unit
carrier index: if `x_BB_fun ∈ L¹ ∩ L²` represents `x_BB`, its modulated causal convolution
satisfies the shifted frequency-domain transfer identity. -/
theorem angFourier_modulated_causal_conv_ecb_eq {N : ℕ} (ω₀ : ℝ) {h : ℝ → OpMat N}
    (hc : IsCausal h) (hh₁ : Integrable h volume)
    {x_BB_fun : ℝ → CStateVec N} (hx_int : Integrable x_BB_fun volume) (ω : ℝ) :
    angFourier (fun τ : ℝ ↦ ∫ τ' in Set.Ici (0 : ℝ),
        Complex.exp (-Complex.I * 1 * (ω₀ : ℂ) * (τ' : ℂ)) •
          opMatToComplex (h τ') (x_BB_fun (τ - τ'))) ω =
      angFourier (opMatToComplex ∘ h) (ω + ω₀) (angFourier x_BB_fun ω) := by
  simpa only [Function.comp_def, Int.cast_one, mul_one, one_mul] using
    angFourier_modulated_causal_conv hc hh₁ hx_int ω₀ 1 ω

/-- Almost-everywhere congruence between modulated causal convolution of an `x_BB`
representative and the filtered baseband output `y_BB`. -/
theorem ae_modulated_causal_conv_eq_ecbConvVec {N : ℕ} (ω₀ : ℝ) {h : ℝ → OpMat N}
    (hc : IsCausal h) (hh₁ : Integrable h volume) (x_RF : Lp (CStateVec N) 2 (volume : Measure ℝ))
    {x_BB_fun : ℝ → CStateVec N} (hx_ae : x_BB_fun =ᵐ[volume]
      (ecbSignalL2 (CStateVec N) ω₀ x_RF : ℝ → CStateVec N)) :
    (fun τ : ℝ ↦ ∫ τ' in Set.Ici (0 : ℝ),
        Complex.exp (-Complex.I * 1 * (ω₀ : ℂ) * (τ' : ℂ)) •
          opMatToComplex (h τ') (x_BB_fun (τ - τ'))) =ᵐ[volume]
      (ecbSignalL2 (CStateVec N) ω₀
        (l1ConvL2 (ContinuousLinearMap.id ℂ (COpMat N)) (opMatToComplex ∘ h)
          (opMatToComplexCLM.integrable_comp hh₁) x_RF) : ℝ → CStateVec N) := by
  have hpt : (fun τ : ℝ ↦ ∫ τ' in Set.Ici (0 : ℝ),
        Complex.exp (-Complex.I * 1 * (ω₀ : ℂ) * (τ' : ℂ)) •
          opMatToComplex (h τ') (x_BB_fun (τ - τ'))) =
      fun τ : ℝ ↦ ∫ τ' in Set.Ici (0 : ℝ),
        Complex.exp (-Complex.I * 1 * (ω₀ : ℂ) * (τ' : ℂ)) •
          opMatToComplex (h τ') ((ecbSignalL2 (CStateVec N) ω₀ x_RF) (τ - τ')) := by
    funext τ
    refine setIntegral_congr_ae measurableSet_Ici ?_
    have ha := (Measure.measurePreserving_sub_left (volume : Measure ℝ)
      τ).quasiMeasurePreserving.ae hx_ae
    filter_upwards [ha] with τ' hτ' _
    rw [hτ']
  rw [hpt]
  exact ae_modulated_causal_conv_L2_eq_ecbConvVec ω₀ hc hh₁ x_RF

/-! ### Non-degenerate `N = 2` MIMO benchmark witness -/

/-- Non-degenerate Equivalent Complex Baseband witness verifying joint consistency of causality,
`L¹ ∩ L²` kernel integrability, real-valued `L²` RF signals, equal power, exact inverse
reconstruction, baseband convolution, and modulated causal-convolution compatibility. -/
structure EcbWitness (N : ℕ) (ω₀ : ℝ) where
  /-- Matrix impulse response kernel `h : ℝ → OpMat N`. -/
  kernel : ℝ → OpMat N
  /-- Causality of `kernel` (`h t = 0` for `t < 0`). -/
  causal : IsCausal kernel
  /-- `L¹` integrability of `kernel`. -/
  kernel_integrable : Integrable kernel volume
  /-- `L²` membership of `kernel`. -/
  kernel_memLp2 : MemLp kernel 2 volume
  /-- Vector-valued RF input signal in `L²(ℝ, ℂ^N)`. -/
  xRF : Lp (CStateVec N) 2 (volume : Measure ℝ)
  /-- Real-valuedness of `xRF` almost everywhere. -/
  xRF_real : IsRealValuedL2C xRF
  /-- Non-vanishing of `kernel` at `t = 0`. -/
  kernel_nontrivial : kernel 0 ≠ 0
  /-- Non-vanishing of `xRF` in `L²`. -/
  xRF_nontrivial : xRF ≠ 0
  /-- Nonzero carrier frequency `ω₀ ≠ 0`. -/
  carrier_nonzero : ω₀ ≠ 0
  /-- Equal `L²` norm of `x_BB` and `x_RF`. -/
  equal_power : ‖ecbSignalL2 (CStateVec N) ω₀ xRF‖ = ‖xRF‖
  /-- Almost-everywhere inverse RF reconstruction from `x_BB`. -/
  inverse_ae : ∀ᵐ t ∂volume,
    realToComplex (rfSignalFromEcbVecL2 ω₀ (ecbSignalL2 (CStateVec N) ω₀ xRF) t) = xRF t
  /-- Baseband LTI convolution identity `y_BB = h_BB ⋆ x_BB` almost everywhere. -/
  baseband_conv_ae : ∀ᵐ t ∂volume,
    (ecbSignalL2 (CStateVec N) ω₀
      (l1ConvL2 (ContinuousLinearMap.id ℂ (COpMat N)) (opMatToComplex ∘ kernel)
        (opMatToComplexCLM.integrable_comp kernel_integrable) xRF) : ℝ → CStateVec N) t =
      ((⇑(ecbImpulseOpL2 ω₀ kernel kernel_memLp2) : ℝ → COpMat N) ⋆[
        ContinuousLinearMap.id ℂ (COpMat N), volume]
        (⇑(ecbSignalL2 (CStateVec N) ω₀ xRF) : ℝ → CStateVec N)) t
  /-- Continuity of the baseband convolution `h_BB ⋆ x_BB`. -/
  baseband_conv_continuous : Continuous
    ((⇑(ecbImpulseOpL2 ω₀ kernel kernel_memLp2) : ℝ → COpMat N) ⋆[
      ContinuousLinearMap.id ℂ (COpMat N), volume]
      (⇑(ecbSignalL2 (CStateVec N) ω₀ xRF) : ℝ → CStateVec N))
  /-- Compatibility with the unit-mode modulated causal convolution almost everywhere. -/
  eq8_k1_ae : (fun τ : ℝ ↦ ∫ τ' in Set.Ici (0 : ℝ),
      Complex.exp (-Complex.I * 1 * (ω₀ : ℂ) * (τ' : ℂ)) •
        opMatToComplex (kernel τ') ((ecbSignalL2 (CStateVec N) ω₀ xRF) (τ - τ'))) =ᵐ[volume]
    (ecbSignalL2 (CStateVec N) ω₀
      (l1ConvL2 (ContinuousLinearMap.id ℂ (COpMat N)) (opMatToComplex ∘ kernel)
        (opMatToComplexCLM.integrable_comp kernel_integrable) xRF) : ℝ → CStateVec N)

/-- Explicit non-degenerate `N = 2` witness at `ω₀ = 1` with causal Gaussian-damped
non-diagonal/non-symmetric `2 × 2` kernel and Gaussian-modulated cosine RF waveform. -/
noncomputable def ecbWitness : EcbWitness 2 1 :=
  let Amat : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 1], ![0, 3]]
  let Aop : OpMat 2 := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) Amat
  let h0 : ℝ → OpMat 2 := fun t ↦ if 0 ≤ t then Real.exp (-t ^ 2) • Aop else 0
  let v0 : StateVec 2 := WithLp.toLp 2 ![1, -1]
  let x0 : ℝ → StateVec 2 := fun t ↦ (Real.exp (-t ^ 2) * Real.cos t) • v0
  have hh_meas : StronglyMeasurable h0 :=
    StronglyMeasurable.ite measurableSet_Ici (by fun_prop) stronglyMeasurable_const
  have hh_int : Integrable h0 volume := by
    refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).mul_const ‖Aop‖).mono'
      hh_meas.aestronglyMeasurable (.of_forall fun t ↦ ?_)
    dsimp only [h0]
    split_ifs
    · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul, one_mul]
    · simp only [norm_zero]
      positivity
  have hh_mem2 : MemLp h0 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hh_meas.aestronglyMeasurable]
    refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)).mul_const (‖Aop‖ ^ 2)).mono'
      (hh_meas.norm.pow 2).aestronglyMeasurable (.of_forall fun t ↦ ?_)
    dsimp only [h0]
    split_ifs
    · rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        mul_pow, ← Real.exp_nat_mul]
      have harg : (2 : ℝ) * (-t ^ 2) = -2 * t ^ 2 := by ring
      rw [Nat.cast_ofNat, harg]
    · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
  have hx_cont : Continuous x0 := by fun_prop
  have hx_mem2 : MemLp x0 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hx_cont.aestronglyMeasurable]
    refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)).mul_const (‖v0‖ ^ 2)).mono'
      (hx_cont.norm.pow 2).aestronglyMeasurable (.of_forall fun t ↦ ?_)
    dsimp only [x0]
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, mul_pow, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
    have harg : (2 : ℝ) * (-t ^ 2) = -2 * t ^ 2 := by ring
    rw [Nat.cast_ofNat, harg]
    have hcos : |Real.cos t| ^ 2 ≤ 1 := by
      nlinarith [Real.abs_cos_le_one t, abs_nonneg (Real.cos t)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (Real.exp_pos _).le hcos) (sq_nonneg _)
  let xRF : Lp (CStateVec 2) 2 (volume : Measure ℝ) :=
    (realToComplex.comp_memLp' hx_mem2).toLp (realToComplex ∘ x0)
  have hx_real : IsRealValuedL2C xRF := by
    filter_upwards [MemLp.coeFn_toLp (f := realToComplex ∘ x0)
      (realToComplex.comp_memLp' hx_mem2)] with t ht j
    rw [ht]
    simp
  have hx_ne : xRF ≠ 0 := by
    intro hz
    have hae : (realToComplex ∘ x0) =ᵐ[volume] 0 := by
      filter_upwards [MemLp.coeFn_toLp (f := realToComplex ∘ x0)
        (realToComplex.comp_memLp' hx_mem2),
        Lp.coeFn_zero (CStateVec 2) 2 volume] with t ht₁ ht₂
      change (xRF : ℝ → CStateVec 2) t = (realToComplex ∘ x0) t at ht₁
      rw [← ht₁, hz, ht₂, Pi.zero_apply]
    have hpos : (0 : ENNReal) < volume (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) := by
      rw [Real.volume_Ioo]
      norm_num
    have hsub : Set.Ioo (-1 / 2 : ℝ) (1 / 2) ⊆ {t : ℝ | (realToComplex ∘ x0) t ≠ 0} := by
      intro t ht_mem ht_zero
      have h0 : x0 t 0 = 0 := by
        have hre := congrArg (fun v : CStateVec 2 ↦ (v 0).re) ht_zero
        simpa using hre
      have hcos : 0 < Real.cos t := by
        apply Real.cos_pos_of_mem_Ioo
        have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
        constructor <;> linarith [ht_mem.1, ht_mem.2]
      have hval : x0 t 0 = Real.exp (-t ^ 2) * Real.cos t := by simp [x0, v0]
      rw [hval] at h0
      exact (mul_pos (Real.exp_pos _) hcos).ne' h0
    have hvol0 : volume (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) = 0 :=
      measure_mono_null hsub (ae_iff.mp hae)
    exact hpos.ne' hvol0
  have hk0_ne : h0 0 ≠ 0 := fun hz ↦ by
    have hval : (h0 0) (WithLp.toLp 2 ![1, 0]) 0 = 2 := by
      change (if (0 : ℝ) ≤ 0 then Real.exp (-0 ^ 2) • Aop else 0) (WithLp.toLp 2 ![1, 0]) 0 = 2
      split_ifs with h0le
      · simp only [neg_zero, zero_pow (by norm_num : 2 ≠ 0), Real.exp_zero, one_smul, Aop]
        rw [Matrix.toEuclideanCLM_toLp]
        simp [Amat, Matrix.mulVec, dotProduct]
      · exact absurd le_rfl h0le
    have hz0 := congrArg (fun f : OpMat 2 ↦ f (WithLp.toLp 2 ![1, 0]) 0) hz
    rw [hval] at hz0
    norm_num at hz0
  have hc : IsCausal h0 := fun t ht ↦ by simp [h0, not_le.mpr ht]
  { kernel := h0
    causal := hc
    kernel_integrable := hh_int
    kernel_memLp2 := hh_mem2
    xRF := xRF
    xRF_real := hx_real
    kernel_nontrivial := hk0_ne
    xRF_nontrivial := hx_ne
    carrier_nonzero := one_ne_zero
    equal_power := norm_ecbSignalL2_of_isRealValuedC 1 hx_real
    inverse_ae := ae_rfSignalFromEcbVecL2_ecbSignalL2 1 hx_real
    baseband_conv_ae := ae_ecbConvVec_eq_conv 1 hh_int hh_mem2 xRF
    baseband_conv_continuous := continuous_ecbConvVec 1 hh_mem2 xRF
    eq8_k1_ae := ae_modulated_causal_conv_L2_eq_ecbConvVec 1 hc hh_int xRF }

end Papers.arxiv_2609_25854
