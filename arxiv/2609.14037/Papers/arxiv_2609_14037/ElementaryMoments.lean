module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waqas Khalid, Chiew Foong Kwong, David
   Chieng, Qianyu Liu, "Beam Squint and Aperture--Bandwidth Limitations in Wideband RIS-Assisted
   THz Links", arXiv:2609.14037 (v1), https://arxiv.org/abs/2609.14037v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# Canonical Channel Probability Space and Elementary Moments

This module formalizes the probabilistic foundations of the wideband RIS-assisted THz channel
model from Khalid et al., *Beam Squint and Aperture--Bandwidth Limitations in Wideband
RIS-Assisted THz Links* (`arXiv:2609.14037v1`, Sections II and III-A):

1. **Rayleigh amplitude bridge**: for `Ω > 0`, `‖Z 0‖` of `Z ~ CN(0, Ω)` on `Fin 1 → ℂ`
   follows `TauCeti.Probability.weibullMeasure 2 √Ω`.
2. **Canonical product probability space** (`channelMeasure`): an `N`-element `Measure.pi`
   product space whose elementwise components are independent `g_n ~ CN(0, Ω_g)`,
   `h_n ~ CN(0, Ω_h)` (`TauCeti.Probability.properComplexGaussianMeasure`), and
   `ε_n ~ U[-Δ_B, Δ_B]` (`TauCeti.Probability.uniformMeasure`) with `Δ_B = π / 2^B`.
3. **Double-Rayleigh moments** (`doubleRayleighMoment`, eq. `(10)`): `μ_r = E[X_n^r]` and exact
   values for `r = 1, 2, 3, 4`.
4. **Phase-error characteristic coefficients** (`phaseErrorChar`, eq. `(11)`):
   `q_ℓ = E[e^{j ℓ ε_n}] = sinc(ℓ Δ_B)` via `TauCeti.Probability.charFun_uniformMeasure`,
   and the continuous-phase limit `q_ℓ → 1` as `B → ∞`.
5. **Central mixed moments** (`alphaParam`, `xiParam`, `zetaParam`, `tParam`, `uParam`,
   eq. `(13)`): exact expectations of `Y_n = X_n e^{j ε_n}` and `Ytilde_n = Y_n - α` up to
   fourth order, proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_14037

open MeasureTheory ProbabilityTheory Real
open scoped ComplexOrder ENNReal Matrix Topology

/-! ### Section 1: Scalar Proper Complex Gaussian and Rayleigh Amplitude Law -/

private def scalarComplexCov (Omega : ℝ) : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.of fun _ _ ↦ (Omega : ℂ)

private theorem posDef_scalarComplexCov {Omega : ℝ} (hOmega : 0 < Omega) :
    (scalarComplexCov Omega).PosDef := by
  have heq : scalarComplexCov Omega = Matrix.diagonal fun _ : Fin 1 ↦ (Omega : ℂ) := by
    ext i j; fin_cases i; fin_cases j; simp [scalarComplexCov]
  rw [heq]
  exact Matrix.PosDef.diagonal fun _ ↦ Complex.pos_iff.mpr ⟨hOmega, rfl⟩

private theorem properComplexGaussianPDF_scalar {Omega : ℝ} (hOmega : 0 < Omega)
    (z : Fin 1 → ℂ) :
    TauCeti.Probability.properComplexGaussianPDF 0 (scalarComplexCov Omega) z =
      ENNReal.ofReal (Real.exp (-(‖z 0‖ ^ 2 / Omega)) / (Real.pi * Omega)) := by
  have hC := posDef_scalarComplexCov hOmega
  have hinv : (scalarComplexCov Omega)⁻¹ = scalarComplexCov Omega⁻¹ := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i; fin_cases j
    simp [scalarComplexCov, Matrix.mul_apply, hOmega.ne']
  have hdet : (scalarComplexCov Omega).det = (Omega : ℂ) := by
    simp [scalarComplexCov, Matrix.det_unique]
  rw [TauCeti.Probability.properComplexGaussianPDF_eq_ofReal]
  dsimp only
  rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef 0 z hC]
  have hquad : (star (z - 0) ⬝ᵥ Matrix.mulVec (scalarComplexCov Omega)⁻¹ (z - 0)).re =
      ‖z 0‖ ^ 2 / Omega := by
    rw [sub_zero, hinv]
    have hdot : star z ⬝ᵥ Matrix.mulVec (scalarComplexCov Omega⁻¹) z =
        ((Omega⁻¹ : ℝ) : ℂ) * (z 0 * starRingEnd ℂ (z 0)) := by
      simp [scalarComplexCov, dotProduct, Matrix.mulVec]; ring
    rw [hdot, Complex.mul_conj']
    norm_cast; ring
  rw [hquad, hdet]
  simp [pow_one, mul_comm]

/-- For `Ω > 0`, the modulus `‖Z 0‖` of a scalar proper complex Gaussian `Z ~ CN(0, Ω)`
follows the Rayleigh law `weibullMeasure 2 (Real.sqrt Ω)`. -/
theorem hasLaw_norm_eval_zero_of_properComplexGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Fin 1 → ℂ}
    {Omega : ℝ} (hOmega : 0 < Omega)
    (hZ : HasLaw Z
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (Matrix.of fun _ _ : Fin 1 ↦ (Omega : ℂ))) P) :
    HasLaw (fun ω ↦ ‖Z ω 0‖) (TauCeti.Probability.weibullMeasure 2 (Real.sqrt Omega)) P := by
  change HasLaw ((fun z : Fin 1 → ℂ ↦ ‖z 0‖) ∘ Z)
    (TauCeti.Probability.weibullMeasure 2 (Real.sqrt Omega)) P
  have hm : Measurable (fun z : Fin 1 → ℂ ↦ ‖z 0‖) :=
    (continuous_norm.comp (continuous_apply 0)).measurable
  refine HasLaw.comp ⟨hm.aemeasurable, ?_⟩ hZ
  have hC := posDef_scalarComplexCov hOmega
  have hlam : 0 < Real.sqrt Omega := Real.sqrt_pos.mpr hOmega
  change (TauCeti.Probability.properComplexGaussianMeasure 0 (scalarComplexCov Omega)).map
    (fun z : Fin 1 → ℂ ↦ ‖z 0‖) = TauCeti.Probability.weibullMeasure 2 (Real.sqrt Omega)
  ext s hs
  rw [Measure.map_apply hm hs,
    TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity 0 hC,
    withDensity_apply _ (hs.preimage hm), ← lintegral_indicator (hs.preimage hm)]
  let F : ℂ → ℝ≥0∞ := fun w ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) ‖w‖ *
    ENNReal.ofReal (Real.exp (-(‖w‖ ^ 2 / Omega)) / (Real.pi * Omega))
  let G : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal r * (s.indicator (fun _ ↦ (1 : ℝ≥0∞)) r *
    ENNReal.ofReal (Real.exp (-(r ^ 2 / Omega)) / (Real.pi * Omega)))
  have hG_meas : Measurable G := (measurable_id.ennreal_ofReal).mul
    ((measurable_const.indicator hs).mul (Measurable.ennreal_ofReal (by fun_prop)))
  let e := MeasurableEquiv.funUnique (Fin 1) ℂ
  calc
    ∫⁻ z : Fin 1 → ℂ, ((fun z : Fin 1 → ℂ ↦ ‖z 0‖) ⁻¹' s).indicator
        (TauCeti.Probability.properComplexGaussianPDF 0 (scalarComplexCov Omega)) z ∂volume
        = ∫⁻ z : Fin 1 → ℂ, F (z 0) ∂volume := by
          refine lintegral_congr fun z ↦ ?_
          by_cases hz : ‖z 0‖ ∈ s <;> simp [F, hz, properComplexGaussianPDF_scalar hOmega z]
    _ = ∫⁻ w : ℂ, F w ∂volume := by
          rw [← (volume_preserving_funUnique (Fin 1) ℂ).lintegral_comp_emb e.measurableEmbedding F]
          exact lintegral_congr fun z ↦ by simp
    _ = ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal p.1 * F (Complex.polarCoord.symm p) ∂volume := by
          simpa [Complex.polarCoord_target, smul_eq_mul] using
            (Complex.lintegral_comp_polarCoord_symm F).symm
    _ = ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, G p.1 ∂volume := by
          refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
          simp [F, G, abs_of_pos hp.1]
    _ = ∫⁻ r in Set.Ioi (0 : ℝ), G r * ENNReal.ofReal (2 * Real.pi) ∂volume := by
          rw [Measure.volume_eq_prod,
            setLIntegral_prod (fun p : ℝ × ℝ ↦ G p.1) (hG_meas.comp measurable_fst).aemeasurable]
          refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
          dsimp only
          rw [setLIntegral_const, Real.volume_Ioo]
          congr 2; ring
    _ = ∫⁻ r in Set.Ioi (0 : ℝ), s.indicator (fun _ ↦ (1 : ℝ≥0∞)) r *
          TauCeti.Probability.weibullPDF 2 (Real.sqrt Omega) r ∂volume := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
          have hr0 : 0 < r := hr
          rw [TauCeti.Probability.weibullPDF_of_pos two_pos hlam hr0]
          by_cases hmem : r ∈ s
          · simp only [G, Set.indicator_of_mem hmem, one_mul]
            have hnonneg : 0 ≤ r * (Real.exp (-(r ^ 2 / Omega)) / (Real.pi * Omega)) := by
              positivity
            rw [← ENNReal.ofReal_mul hr0.le, ← ENNReal.ofReal_mul hnonneg]
            congr 1
            have h2sub : (2 : ℝ) - 1 = 1 := by norm_num
            rw [h2sub, Real.rpow_one, Real.rpow_ofNat, div_pow, Real.sq_sqrt hOmega.le]
            field_simp [Real.pi_ne_zero, hOmega.ne', hlam.ne']
            rw [Real.sq_sqrt hOmega.le]
          · simp [G, Set.indicator_of_notMem hmem]
    _ = ∫⁻ r : ℝ, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) r *
          TauCeti.Probability.weibullPDF 2 (Real.sqrt Omega) r ∂volume := by
          rw [← lintegral_indicator measurableSet_Ioi]
          refine lintegral_congr fun r ↦ ?_
          by_cases hr : 0 < r
          · simp [hr]
          · simp [hr, TauCeti.Probability.weibullPDF_of_nonpos (not_lt.mp hr)]
    _ = TauCeti.Probability.weibullMeasure 2 (Real.sqrt Omega) s := by
          rw [TauCeti.Probability.weibullMeasure_def, withDensity_apply _ hs,
            ← lintegral_indicator hs]
          exact lintegral_congr fun r ↦ by by_cases hr : r ∈ s <;> simp [hr]

/-- Integrability of every natural power of `‖Z 0‖` when `Z ~ CN(0, Ω)` (`Ω > 0`). -/
theorem integrable_norm_eval_zero_pow_of_properComplexGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Fin 1 → ℂ}
    {Omega : ℝ} (hOmega : 0 < Omega)
    (hZ : HasLaw Z
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (Matrix.of fun _ _ : Fin 1 ↦ (Omega : ℂ))) P)
    (r : ℕ) :
    Integrable (fun ω ↦ ‖Z ω 0‖ ^ r) P :=
  (hasLaw_norm_eval_zero_of_properComplexGaussian hOmega hZ).integrable_comp
    (f := fun y : ℝ ↦ y ^ r)
    (TauCeti.Probability.integrable_pow_weibullMeasure 2 (Real.sqrt Omega) r)

/-- Exact `r`-th raw moment of `‖Z 0‖` when `Z ~ CN(0, Ω)` (`Ω > 0`). -/
theorem integral_norm_eval_zero_pow_of_properComplexGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Fin 1 → ℂ}
    {Omega : ℝ} (hOmega : 0 < Omega)
    (hZ : HasLaw Z
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (Matrix.of fun _ _ : Fin 1 ↦ (Omega : ℂ))) P)
    (r : ℕ) :
    ∫ ω, ‖Z ω 0‖ ^ r ∂P = Omega ^ ((r : ℝ) / 2) * Real.Gamma (1 + (r : ℝ) / 2) := by
  have hW := hasLaw_norm_eval_zero_of_properComplexGaussian hOmega hZ
  change P[(fun y : ℝ ↦ y ^ r) ∘ (fun ω ↦ ‖Z ω 0‖)] = _
  rw [hW.integral_comp (by fun_prop),
    TauCeti.Probability.integral_pow_weibullMeasure two_pos (Real.sqrt_pos.mpr hOmega) r,
    Real.pow_sqrt_eq_rpow hOmega.le r]

/-! ### Section 2: Canonical Product Probability Space -/

/-- Phase-quantization half-width `Δ_B = π / 2^B` for `B`-bit RIS phase control. -/
def quantizationHalfWidth (B : ℕ) : ℝ := Real.pi / (2 : ℝ) ^ B

theorem quantizationHalfWidth_def (B : ℕ) :
    quantizationHalfWidth B = Real.pi / (2 : ℝ) ^ B := by rfl

@[simp]
theorem quantizationHalfWidth_pos (B : ℕ) : 0 < quantizationHalfWidth B := by
  rw [quantizationHalfWidth_def]; positivity

theorem neg_quantizationHalfWidth_lt (B : ℕ) :
    -quantizationHalfWidth B < quantizationHalfWidth B := by
  linarith [quantizationHalfWidth_pos B]

theorem quantizationHalfWidth_le_pi (B : ℕ) : quantizationHalfWidth B ≤ Real.pi := by
  rw [quantizationHalfWidth_def]
  exact div_le_self Real.pi_pos.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))

/-- As `B → ∞`, the quantization half-width `Δ_B = π / 2^B` tends to `0`. -/
theorem tendsto_quantizationHalfWidth :
    Filter.Tendsto quantizationHalfWidth Filter.atTop (𝓝 0) := by
  have hpow : Filter.Tendsto (fun B : ℕ ↦ (2⁻¹ : ℝ) ^ B) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hmul : Filter.Tendsto (fun B : ℕ ↦ Real.pi * (2⁻¹ : ℝ) ^ B) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := Real.pi)).mul hpow
  refine hmul.congr fun B ↦ ?_
  rw [quantizationHalfWidth_def, div_eq_mul_inv, inv_pow]

/-- Single-element sample space `(g_n, h_n, ε_n) ∈ (Fin 1 → ℂ) × (Fin 1 → ℂ) × ℝ`. -/
abbrev ChannelElementSample : Type := (Fin 1 → ℂ) × (Fin 1 → ℂ) × ℝ

/-- Product sample space for an `N`-element RIS link. -/
abbrev ChannelSample (N : ℕ) : Type := Fin N → ChannelElementSample

/-- Single-element product measure `CN(0, Ω_g) ⊗ CN(0, Ω_h) ⊗ U[-Δ_B, Δ_B]`. -/
def channelElementMeasure (B : ℕ) (Omega_g Omega_h : ℝ) : Measure ChannelElementSample :=
  (TauCeti.Probability.properComplexGaussianMeasure 0
      (Matrix.of fun _ _ : Fin 1 ↦ (Omega_g : ℂ))).prod
    ((TauCeti.Probability.properComplexGaussianMeasure 0
        (Matrix.of fun _ _ : Fin 1 ↦ (Omega_h : ℂ))).prod
      (TauCeti.Probability.uniformMeasure
        (-quantizationHalfWidth B) (quantizationHalfWidth B)))

theorem channelElementMeasure_def (B : ℕ) (Omega_g Omega_h : ℝ) :
    channelElementMeasure B Omega_g Omega_h =
      (TauCeti.Probability.properComplexGaussianMeasure 0
          (Matrix.of fun _ _ : Fin 1 ↦ (Omega_g : ℂ))).prod
        ((TauCeti.Probability.properComplexGaussianMeasure 0
            (Matrix.of fun _ _ : Fin 1 ↦ (Omega_h : ℂ))).prod
          (TauCeti.Probability.uniformMeasure
            (-quantizationHalfWidth B) (quantizationHalfWidth B))) := by rfl

private instance instIsProbabilityMeasure_uniformQuant (B : ℕ) :
    IsProbabilityMeasure
      (TauCeti.Probability.uniformMeasure (-quantizationHalfWidth B) (quantizationHalfWidth B)) :=
  TauCeti.Probability.isProbabilityMeasure_uniformMeasure (neg_quantizationHalfWidth_lt B)

instance isProbabilityMeasure_channelElementMeasure (B : ℕ) (Omega_g Omega_h : ℝ) :
    IsProbabilityMeasure (channelElementMeasure B Omega_g Omega_h) := by
  rw [channelElementMeasure_def]; infer_instance

/-- Canonical `N`-element independent product probability measure via `Measure.pi`. -/
def channelMeasure (N B : ℕ) (Omega_g Omega_h : ℝ) : Measure (ChannelSample N) :=
  Measure.pi fun _ : Fin N ↦ channelElementMeasure B Omega_g Omega_h

theorem channelMeasure_def (N B : ℕ) (Omega_g Omega_h : ℝ) :
    channelMeasure N B Omega_g Omega_h =
      Measure.pi fun _ : Fin N ↦ channelElementMeasure B Omega_g Omega_h := by rfl

instance isProbabilityMeasure_channelMeasure (N B : ℕ) (Omega_g Omega_h : ℝ) :
    IsProbabilityMeasure (channelMeasure N B Omega_g Omega_h) := by
  rw [channelMeasure_def]; infer_instance

/-- Hop-1 complex Gaussian random vector at RIS element `n`. -/
def hopOneVec (N : ℕ) (n : Fin N) (ω : ChannelSample N) : Fin 1 → ℂ := (ω n).1

/-- Scalar hop-1 complex fading coefficient `g_n` at RIS element `n`. -/
def hopOne (N : ℕ) (n : Fin N) (ω : ChannelSample N) : ℂ := (ω n).1 0

/-- Hop-2 complex Gaussian random vector at RIS element `n`. -/
def hopTwoVec (N : ℕ) (n : Fin N) (ω : ChannelSample N) : Fin 1 → ℂ := (ω n).2.1

/-- Scalar hop-2 complex fading coefficient `h_n` at RIS element `n`. -/
def hopTwo (N : ℕ) (n : Fin N) (ω : ChannelSample N) : ℂ := (ω n).2.1 0

/-- Phase-quantization error `ε_n` at RIS element `n`. -/
def phaseError (N : ℕ) (n : Fin N) (ω : ChannelSample N) : ℝ := (ω n).2.2

/-- Double-Rayleigh cascaded amplitude `X_n = |g_n| |h_n|` at RIS element `n` (eq. `(7)`). -/
def doubleRayleighAmp (N : ℕ) (n : Fin N) (ω : ChannelSample N) : ℝ :=
  ‖hopOne N n ω‖ * ‖hopTwo N n ω‖

@[simp]
theorem hopOneVec_apply (N : ℕ) (n : Fin N) (ω : ChannelSample N) :
    hopOneVec N n ω = (ω n).1 := by rfl

@[simp]
theorem hopOne_apply (N : ℕ) (n : Fin N) (ω : ChannelSample N) :
    hopOne N n ω = (ω n).1 0 := by rfl

@[simp]
theorem hopTwoVec_apply (N : ℕ) (n : Fin N) (ω : ChannelSample N) :
    hopTwoVec N n ω = (ω n).2.1 := by rfl

@[simp]
theorem hopTwo_apply (N : ℕ) (n : Fin N) (ω : ChannelSample N) :
    hopTwo N n ω = (ω n).2.1 0 := by rfl

@[simp]
theorem phaseError_apply (N : ℕ) (n : Fin N) (ω : ChannelSample N) :
    phaseError N n ω = (ω n).2.2 := by rfl

@[simp]
theorem doubleRayleighAmp_apply (N : ℕ) (n : Fin N) (ω : ChannelSample N) :
    doubleRayleighAmp N n ω = ‖hopOne N n ω‖ * ‖hopTwo N n ω‖ := by rfl

theorem doubleRayleighAmp_nonneg (N : ℕ) (n : Fin N) (ω : ChannelSample N) :
    0 ≤ doubleRayleighAmp N n ω := by
  simp only [doubleRayleighAmp_apply]; positivity

@[fun_prop]
theorem measurable_hopOneVec (N : ℕ) (n : Fin N) : Measurable (hopOneVec N n) := by
  change Measurable fun ω : ChannelSample N ↦ (ω n).1
  exact measurable_fst.comp (measurable_pi_apply n)

@[fun_prop]
theorem measurable_hopOne (N : ℕ) (n : Fin N) : Measurable (hopOne N n) := by
  change Measurable fun ω : ChannelSample N ↦ (ω n).1 0
  exact (measurable_pi_apply 0).comp (measurable_hopOneVec N n)

@[fun_prop]
theorem measurable_hopTwoVec (N : ℕ) (n : Fin N) : Measurable (hopTwoVec N n) := by
  change Measurable fun ω : ChannelSample N ↦ (ω n).2.1
  exact measurable_fst.comp (measurable_snd.comp (measurable_pi_apply n))

@[fun_prop]
theorem measurable_hopTwo (N : ℕ) (n : Fin N) : Measurable (hopTwo N n) := by
  change Measurable fun ω : ChannelSample N ↦ (ω n).2.1 0
  exact (measurable_pi_apply 0).comp (measurable_hopTwoVec N n)

@[fun_prop]
theorem measurable_phaseError (N : ℕ) (n : Fin N) : Measurable (phaseError N n) := by
  change Measurable fun ω : ChannelSample N ↦ (ω n).2.2
  exact measurable_snd.comp (measurable_snd.comp (measurable_pi_apply n))

@[fun_prop]
theorem measurable_doubleRayleighAmp (N : ℕ) (n : Fin N) : Measurable (doubleRayleighAmp N n) := by
  change Measurable fun ω : ChannelSample N ↦ ‖hopOne N n ω‖ * ‖hopTwo N n ω‖
  exact (continuous_norm.measurable.comp (measurable_hopOne N n)).mul
    (continuous_norm.measurable.comp (measurable_hopTwo N n))

private theorem measurePreserving_eval_channelMeasure
    (N B : ℕ) (Omega_g Omega_h : ℝ) (n : Fin N) :
    MeasurePreserving (fun ω : ChannelSample N ↦ ω n)
      (channelMeasure N B Omega_g Omega_h) (channelElementMeasure B Omega_g Omega_h) := by
  rw [channelMeasure_def]
  exact measurePreserving_eval (fun _ : Fin N ↦ channelElementMeasure B Omega_g Omega_h) n

/-- Marginal law of hop-1 vector `g_n ~ CN(0, Ω_g)` on the canonical product space. -/
theorem hasLaw_hopOneVec (N B : ℕ) (Omega_g Omega_h : ℝ) (n : Fin N) :
    HasLaw (hopOneVec N n)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (Matrix.of fun _ _ : Fin 1 ↦ (Omega_g : ℂ)))
      (channelMeasure N B Omega_g Omega_h) := by
  have h1 : MeasurePreserving (Prod.fst : ChannelElementSample → Fin 1 → ℂ)
      (channelElementMeasure B Omega_g Omega_h)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (Matrix.of fun _ _ : Fin 1 ↦ (Omega_g : ℂ))) := by
    rw [channelElementMeasure_def]; exact measurePreserving_fst
  exact (h1.comp (measurePreserving_eval_channelMeasure N B Omega_g Omega_h n)).hasLaw

/-- Marginal law of hop-2 vector `h_n ~ CN(0, Ω_h)` on the canonical product space. -/
theorem hasLaw_hopTwoVec (N B : ℕ) (Omega_g Omega_h : ℝ) (n : Fin N) :
    HasLaw (hopTwoVec N n)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (Matrix.of fun _ _ : Fin 1 ↦ (Omega_h : ℂ)))
      (channelMeasure N B Omega_g Omega_h) := by
  have h1 : MeasurePreserving (fun x : ChannelElementSample ↦ x.2.1)
      (channelElementMeasure B Omega_g Omega_h)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (Matrix.of fun _ _ : Fin 1 ↦ (Omega_h : ℂ))) := by
    rw [channelElementMeasure_def]; exact measurePreserving_fst.comp measurePreserving_snd
  exact (h1.comp (measurePreserving_eval_channelMeasure N B Omega_g Omega_h n)).hasLaw

/-- Marginal law of phase error `ε_n ~ U[-Δ_B, Δ_B]` on the canonical product space. -/
theorem hasLaw_phaseError (N B : ℕ) (Omega_g Omega_h : ℝ) (n : Fin N) :
    HasLaw (phaseError N n)
      (TauCeti.Probability.uniformMeasure (-quantizationHalfWidth B) (quantizationHalfWidth B))
      (channelMeasure N B Omega_g Omega_h) := by
  have h1 : MeasurePreserving (fun x : ChannelElementSample ↦ x.2.2)
      (channelElementMeasure B Omega_g Omega_h)
      (TauCeti.Probability.uniformMeasure
        (-quantizationHalfWidth B) (quantizationHalfWidth B)) := by
    rw [channelElementMeasure_def]; exact measurePreserving_snd.comp measurePreserving_snd
  exact (h1.comp (measurePreserving_eval_channelMeasure N B Omega_g Omega_h n)).hasLaw

/-- Marginal Rayleigh law of hop-1 modulus `‖g_n‖` when `Ω_g > 0`. -/
theorem hasLaw_norm_hopOne (N B : ℕ) {Omega_g : ℝ} (hg : 0 < Omega_g) (Omega_h : ℝ)
    (n : Fin N) :
    HasLaw (fun ω ↦ ‖hopOne N n ω‖) (TauCeti.Probability.weibullMeasure 2 (Real.sqrt Omega_g))
      (channelMeasure N B Omega_g Omega_h) := by
  simpa [hopOne_apply, hopOneVec_apply] using
    hasLaw_norm_eval_zero_of_properComplexGaussian hg (hasLaw_hopOneVec N B Omega_g Omega_h n)

/-- Marginal Rayleigh law of hop-2 modulus `‖h_n‖` when `Ω_h > 0`. -/
theorem hasLaw_norm_hopTwo (N B : ℕ) (Omega_g : ℝ) {Omega_h : ℝ} (hh : 0 < Omega_h)
    (n : Fin N) :
    HasLaw (fun ω ↦ ‖hopTwo N n ω‖) (TauCeti.Probability.weibullMeasure 2 (Real.sqrt Omega_h))
      (channelMeasure N B Omega_g Omega_h) := by
  simpa [hopTwo_apply, hopTwoVec_apply] using
    hasLaw_norm_eval_zero_of_properComplexGaussian hh (hasLaw_hopTwoVec N B Omega_g Omega_h n)

/-- Mutual independence of the per-element sample triples `(g_n, h_n, ε_n)` across `n : Fin N`. -/
theorem iIndepFun_channelElement (N B : ℕ) (Omega_g Omega_h : ℝ) :
    iIndepFun (fun (n : Fin N) (ω : ChannelSample N) ↦ ω n)
      (channelMeasure N B Omega_g Omega_h) := by
  rw [channelMeasure_def]
  exact iIndepFun_pi (X := fun _ : Fin N ↦ id) fun _ ↦ aemeasurable_id

private theorem indepFun_comp_measurePreserving {Ω Ω' α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} {ν : Measure Ω'} {φ : Ω → Ω'} (hφ : MeasurePreserving φ P ν)
    {f : Ω' → α} {g : Ω' → β} (hf : Measurable f) (hg : Measurable g) (hfg : f ⟂ᵢ[ν] g) :
    (f ∘ φ) ⟂ᵢ[P] (g ∘ φ) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hfg ⊢
  intro s t hs ht
  rw [Set.preimage_comp, Set.preimage_comp, ← Set.preimage_inter,
    hφ.measure_preimage ((hs.preimage hf).inter (ht.preimage hg)).nullMeasurableSet,
    hφ.measure_preimage (hs.preimage hf).nullMeasurableSet,
    hφ.measure_preimage (ht.preimage hg).nullMeasurableSet]
  exact hfg s t hs ht

private theorem indepFun_prod_assoc {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃] :
    (fun x : α × β × γ ↦ (x.1, x.2.1)) ⟂ᵢ[μ₁.prod (μ₂.prod μ₃)] (fun x ↦ x.2.2) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have hcalc (u : Set γ) (hu : MeasurableSet u) :
      (μ₁.prod (μ₂.prod μ₃)) {x : α × β × γ | (x.1, x.2.1) ∈ s ∧ x.2.2 ∈ u} =
        (∫⁻ a : α, μ₂ {b : β | (a, b) ∈ s} ∂μ₁) * μ₃ u := by
    have hAu : MeasurableSet {x : α × β × γ | (x.1, x.2.1) ∈ s ∧ x.2.2 ∈ u} :=
      (hs.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).inter
        (hu.preimage (measurable_snd.comp measurable_snd))
    rw [Measure.prod_apply hAu]
    have hpt (a : α) :
        (μ₂.prod μ₃) (Prod.mk a ⁻¹' {x : α × β × γ | (x.1, x.2.1) ∈ s ∧ x.2.2 ∈ u}) =
          μ₂ {b : β | (a, b) ∈ s} * μ₃ u := by
      have hpre : Prod.mk a ⁻¹' {x : α × β × γ | (x.1, x.2.1) ∈ s ∧ x.2.2 ∈ u} =
          {b : β | (a, b) ∈ s} ×ˢ u := by ext p; simp
      rw [hpre, Measure.prod_prod]
    simp_rw [hpt]
    exact lintegral_mul_const _ (measurable_measure_prodMk_left hs)
  have h1 : (fun x : α × β × γ ↦ (x.1, x.2.1)) ⁻¹' s =
      {x : α × β × γ | (x.1, x.2.1) ∈ s ∧ x.2.2 ∈ Set.univ} := by ext x; simp
  have h3 : (μ₁.prod (μ₂.prod μ₃)) ((fun x : α × β × γ ↦ x.2.2) ⁻¹' t) = μ₃ t :=
    (measurePreserving_snd.comp measurePreserving_snd).measure_preimage ht.nullMeasurableSet
  change (μ₁.prod (μ₂.prod μ₃)) {x : α × β × γ | (x.1, x.2.1) ∈ s ∧ x.2.2 ∈ t} = _
  rw [hcalc t ht, h1, hcalc Set.univ MeasurableSet.univ, measure_univ, mul_one, h3]

/-- Within each element `n`, hop-1 `g_n` and hop-2 `h_n` are independent. -/
theorem indepFun_hopOne_hopTwo (N B : ℕ) (Omega_g Omega_h : ℝ) (n : Fin N) :
    (hopOne N n) ⟂ᵢ[channelMeasure N B Omega_g Omega_h] (hopTwo N n) := by
  have hind : (fun x : ChannelElementSample ↦ x.1) ⟂ᵢ[channelElementMeasure B Omega_g Omega_h]
      (fun x ↦ x.2) := by
    rw [channelElementMeasure_def]; exact indepFun_prod measurable_id measurable_id
  have hind' := hind.comp (measurable_pi_apply 0) ((measurable_pi_apply 0).comp measurable_fst)
  have hf : Measurable (fun x : ChannelElementSample ↦ x.1 0) :=
    (measurable_pi_apply 0).comp measurable_fst
  have hg : Measurable (fun x : ChannelElementSample ↦ x.2.1 0) :=
    (measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)
  have h1 : hopOne N n = (fun x : ChannelElementSample ↦ x.1 0) ∘ (fun ω ↦ ω n) := by
    ext ω; simp [hopOne_apply]
  have h2 : hopTwo N n = (fun x : ChannelElementSample ↦ x.2.1 0) ∘ (fun ω ↦ ω n) := by
    ext ω; simp [hopTwo_apply]
  rw [h1, h2]
  exact indepFun_comp_measurePreserving
    (measurePreserving_eval_channelMeasure N B Omega_g Omega_h n) hf hg hind'

/-- Within each element `n`, the Rayleigh amplitudes `‖g_n‖` and `‖h_n‖` are independent. -/
theorem indepFun_norm_hopOne_norm_hopTwo (N B : ℕ) (Omega_g Omega_h : ℝ) (n : Fin N) :
    (fun ω ↦ ‖hopOne N n ω‖) ⟂ᵢ[channelMeasure N B Omega_g Omega_h]
      (fun ω ↦ ‖hopTwo N n ω‖) :=
  (indepFun_hopOne_hopTwo N B Omega_g Omega_h n).comp
    continuous_norm.measurable continuous_norm.measurable

/-- Within each element `n`, `(g_n, h_n)` and the phase error `ε_n` are independent. -/
theorem indepFun_hops_phaseError (N B : ℕ) (Omega_g Omega_h : ℝ) (n : Fin N) :
    (fun ω ↦ (hopOneVec N n ω, hopTwoVec N n ω)) ⟂ᵢ[channelMeasure N B Omega_g Omega_h]
      (phaseError N n) := by
  have hind : (fun x : ChannelElementSample ↦ (x.1, x.2.1))
      ⟂ᵢ[channelElementMeasure B Omega_g Omega_h] (fun x ↦ x.2.2) := by
    rw [channelElementMeasure_def]; exact indepFun_prod_assoc _ _ _
  have hf : Measurable (fun x : ChannelElementSample ↦ (x.1, x.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hg : Measurable (fun x : ChannelElementSample ↦ x.2.2) :=
    measurable_snd.comp measurable_snd
  have h1 : (fun ω ↦ (hopOneVec N n ω, hopTwoVec N n ω)) =
      (fun x : ChannelElementSample ↦ (x.1, x.2.1)) ∘ (fun ω ↦ ω n) := by
    ext ω <;> simp [hopOneVec_apply, hopTwoVec_apply]
  have h2 : phaseError N n = (fun x : ChannelElementSample ↦ x.2.2) ∘ (fun ω ↦ ω n) := by
    ext ω; simp [phaseError_apply]
  rw [h1, h2]
  exact indepFun_comp_measurePreserving
    (measurePreserving_eval_channelMeasure N B Omega_g Omega_h n) hf hg hind

/-- Within each element `n`, `X_n = ‖g_n‖ ‖h_n‖` and the phase error `ε_n` are independent. -/
theorem indepFun_doubleRayleighAmp_phaseError (N B : ℕ) (Omega_g Omega_h : ℝ) (n : Fin N) :
    (doubleRayleighAmp N n) ⟂ᵢ[channelMeasure N B Omega_g Omega_h] (phaseError N n) := by
  have hmeas : Measurable (fun p : (Fin 1 → ℂ) × (Fin 1 → ℂ) ↦ ‖p.1 0‖ * ‖p.2 0‖) :=
    (continuous_norm.measurable.comp ((measurable_pi_apply 0).comp measurable_fst)).mul
      (continuous_norm.measurable.comp ((measurable_pi_apply 0).comp measurable_snd))
  have hcomp := (indepFun_hops_phaseError N B Omega_g Omega_h n).comp hmeas measurable_id
  have h1 : doubleRayleighAmp N n =
      (fun p : (Fin 1 → ℂ) × (Fin 1 → ℂ) ↦ ‖p.1 0‖ * ‖p.2 0‖) ∘
        (fun ω ↦ (hopOneVec N n ω, hopTwoVec N n ω)) := by
    ext ω
    simp [doubleRayleighAmp_apply, hopOne_apply, hopTwo_apply, hopOneVec_apply, hopTwoVec_apply]
  rw [h1]
  exact hcomp

/-! ### Section 3: Double-Rayleigh Moments (eq. 10) -/

/-- The `r`-th moment `μ_r = (Ω_g Ω_h)^{r/2} Γ(1 + r/2)^2` of `X_n = |g_n| |h_n|` (eq. `(10)`). -/
def doubleRayleighMoment (Omega_g Omega_h : ℝ) (r : ℕ) : ℝ :=
  (Omega_g * Omega_h) ^ ((r : ℝ) / 2) * (Real.Gamma (1 + (r : ℝ) / 2)) ^ 2

theorem doubleRayleighMoment_def (Omega_g Omega_h : ℝ) (r : ℕ) :
    doubleRayleighMoment Omega_g Omega_h r =
      (Omega_g * Omega_h) ^ ((r : ℝ) / 2) * (Real.Gamma (1 + (r : ℝ) / 2)) ^ 2 := by rfl

theorem doubleRayleighMoment_pos {Omega_g Omega_h : ℝ} (hg : 0 < Omega_g) (hh : 0 < Omega_h)
    (r : ℕ) : 0 < doubleRayleighMoment Omega_g Omega_h r := by
  rw [doubleRayleighMoment_def]
  have h1 : 0 < (Omega_g * Omega_h) ^ ((r : ℝ) / 2) := Real.rpow_pos_of_pos (mul_pos hg hh) _
  have h2 : 0 < Real.Gamma (1 + (r : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

@[simp]
theorem doubleRayleighMoment_zero (Omega_g Omega_h : ℝ) :
    doubleRayleighMoment Omega_g Omega_h 0 = 1 := by simp [doubleRayleighMoment_def]

/-- Exact first moment `μ_1 = (π / 4) √(Ω_g Ω_h)` (eq. `(10)`). -/
theorem doubleRayleighMoment_one (Omega_g Omega_h : ℝ) :
    doubleRayleighMoment Omega_g Omega_h 1 = (Real.pi / 4) * Real.sqrt (Omega_g * Omega_h) := by
  rw [doubleRayleighMoment_def]
  have hG : Real.Gamma (1 + (1 : ℝ) / 2) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [add_comm (1 : ℝ) (1 / 2 : ℝ), Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  rw [Nat.cast_one, hG, mul_pow, Real.sq_sqrt Real.pi_pos.le, ← Real.sqrt_eq_rpow]; ring

/-- Exact second moment `μ_2 = Ω_g Ω_h` (eq. `(10)`). -/
theorem doubleRayleighMoment_two (Omega_g Omega_h : ℝ) :
    doubleRayleighMoment Omega_g Omega_h 2 = Omega_g * Omega_h := by
  rw [doubleRayleighMoment_def]
  have hG : Real.Gamma (1 + ((2 : ℕ) : ℝ) / 2) = 1 := by norm_num
  rw [hG]; norm_num

private theorem rpow_three_halves (x : ℝ) : x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sqrt_eq_zero_of_nonpos hx.le, mul_zero, Real.rpow_def_of_neg hx]
    have hcos : Real.cos ((3 / 2 : ℝ) * Real.pi) = 0 := by
      have harg : (3 / 2 : ℝ) * Real.pi = Real.pi + Real.pi / 2 := by ring
      rw [harg, Real.cos_add_pi_div_two, Real.sin_pi, neg_zero]
    rw [hcos, mul_zero]
  · norm_num
  · have hadd : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
    rw [hadd, Real.rpow_add hx, Real.rpow_one, ← Real.sqrt_eq_rpow]

/-- Exact third moment `μ_3 = (9 π / 16) (Ω_g Ω_h)^{3/2}` (eq. `(10)`). -/
theorem doubleRayleighMoment_three (Omega_g Omega_h : ℝ) :
    doubleRayleighMoment Omega_g Omega_h 3 =
      (9 * Real.pi / 16) * (Omega_g * Omega_h) ^ ((3 : ℝ) / 2) := by
  rw [doubleRayleighMoment_def]
  have hG1 : Real.Gamma (1 + (1 : ℝ) / 2) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [add_comm (1 : ℝ) (1 / 2 : ℝ), Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hG3 : Real.Gamma (1 + ((3 : ℕ) : ℝ) / 2) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
    have heq : (1 : ℝ) + ((3 : ℕ) : ℝ) / 2 = (1 + (1 : ℝ) / 2) + 1 := by norm_num
    rw [heq, Real.Gamma_add_one (by norm_num), hG1]; ring
  rw [hG3, mul_pow, Real.sq_sqrt Real.pi_pos.le]; norm_num; ring

/-- Third moment expressed with `Real.sqrt`: `μ_3 = (9 π / 16) (Ω_g Ω_h) √(Ω_g Ω_h)`. -/
theorem doubleRayleighMoment_three_eq_mul_sqrt (Omega_g Omega_h : ℝ) :
    doubleRayleighMoment Omega_g Omega_h 3 =
      (9 * Real.pi / 16) * ((Omega_g * Omega_h) * Real.sqrt (Omega_g * Omega_h)) := by
  rw [doubleRayleighMoment_three, rpow_three_halves]

/-- Exact fourth moment `μ_4 = 4 (Ω_g Ω_h)^2` (eq. `(10)`). -/
theorem doubleRayleighMoment_four (Omega_g Omega_h : ℝ) :
    doubleRayleighMoment Omega_g Omega_h 4 = 4 * (Omega_g * Omega_h) ^ 2 := by
  rw [doubleRayleighMoment_def]
  have hG : Real.Gamma (1 + ((4 : ℕ) : ℝ) / 2) = 2 := by
    have heq : (1 : ℝ) + ((4 : ℕ) : ℝ) / 2 = (2 : ℕ) + 1 := by norm_num
    rw [heq, Real.Gamma_nat_eq_factorial]; norm_num
  have hpow : ((4 : ℕ) : ℝ) / 2 = ((2 : ℕ) : ℝ) := by norm_num
  rw [hG, hpow, Real.rpow_natCast]; ring

/-- Integrability of `X_n^r` under the canonical product measure (`Ω_g, Ω_h > 0`). -/
theorem integrable_doubleRayleighAmp_pow
    (N B : ℕ) {Omega_g Omega_h : ℝ} (hg : 0 < Omega_g) (hh : 0 < Omega_h)
    (n : Fin N) (r : ℕ) :
    Integrable (fun ω ↦ doubleRayleighAmp N n ω ^ r) (channelMeasure N B Omega_g Omega_h) := by
  have hind : (fun ω ↦ ‖hopOne N n ω‖ ^ r) ⟂ᵢ[channelMeasure N B Omega_g Omega_h]
      (fun ω ↦ ‖hopTwo N n ω‖ ^ r) :=
    (indepFun_norm_hopOne_norm_hopTwo N B Omega_g Omega_h n).comp
      (continuous_pow r).measurable (continuous_pow r).measurable
  have hg_int := (hasLaw_norm_hopOne N B hg Omega_h n).integrable_comp
    (TauCeti.Probability.integrable_pow_weibullMeasure 2 (Real.sqrt Omega_g) r)
  have hh_int := (hasLaw_norm_hopTwo N B Omega_g hh n).integrable_comp
    (TauCeti.Probability.integrable_pow_weibullMeasure 2 (Real.sqrt Omega_h) r)
  have heq : (fun ω ↦ ‖hopOne N n ω‖ ^ r) * (fun ω ↦ ‖hopTwo N n ω‖ ^ r) =
      fun ω ↦ doubleRayleighAmp N n ω ^ r := by
    ext ω; simp [doubleRayleighAmp_apply, mul_pow]
  rw [← heq]
  exact hind.integrable_mul hg_int hh_int

/-- Exact expectation `E[(‖g_n‖ ‖h_n‖)^r] = μ_r` on the canonical product space (eq. `(10)`). -/
theorem integral_doubleRayleighAmp_pow
    (N B : ℕ) {Omega_g Omega_h : ℝ} (hg : 0 < Omega_g) (hh : 0 < Omega_h)
    (n : Fin N) (r : ℕ) :
    ∫ ω, doubleRayleighAmp N n ω ^ r ∂channelMeasure N B Omega_g Omega_h =
      doubleRayleighMoment Omega_g Omega_h r := by
  have hind : (fun ω ↦ ‖hopOne N n ω‖ ^ r) ⟂ᵢ[channelMeasure N B Omega_g Omega_h]
      (fun ω ↦ ‖hopTwo N n ω‖ ^ r) :=
    (indepFun_norm_hopOne_norm_hopTwo N B Omega_g Omega_h n).comp
      (continuous_pow r).measurable (continuous_pow r).measurable
  have hm1 : AEStronglyMeasurable (fun ω ↦ ‖hopOne N n ω‖ ^ r)
      (channelMeasure N B Omega_g Omega_h) :=
    ((continuous_norm.measurable.comp (measurable_hopOne N n)).pow_const r).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun ω ↦ ‖hopTwo N n ω‖ ^ r)
      (channelMeasure N B Omega_g Omega_h) :=
    ((continuous_norm.measurable.comp (measurable_hopTwo N n)).pow_const r).aestronglyMeasurable
  simp_rw [doubleRayleighAmp_apply, mul_pow]
  rw [hind.integral_fun_mul_eq_mul_integral hm1 hm2]
  have hg_mom : (channelMeasure N B Omega_g Omega_h)[fun ω ↦ ‖hopOne N n ω‖ ^ r] =
      Omega_g ^ ((r : ℝ) / 2) * Real.Gamma (1 + (r : ℝ) / 2) := by
    simpa [hopOne_apply, hopOneVec_apply] using
      integral_norm_eval_zero_pow_of_properComplexGaussian hg
        (hasLaw_hopOneVec N B Omega_g Omega_h n) r
  have hh_mom : (channelMeasure N B Omega_g Omega_h)[fun ω ↦ ‖hopTwo N n ω‖ ^ r] =
      Omega_h ^ ((r : ℝ) / 2) * Real.Gamma (1 + (r : ℝ) / 2) := by
    simpa [hopTwo_apply, hopTwoVec_apply] using
      integral_norm_eval_zero_pow_of_properComplexGaussian hh
        (hasLaw_hopTwoVec N B Omega_g Omega_h n) r
  rw [hg_mom, hh_mom, doubleRayleighMoment_def, Real.mul_rpow hg.le hh.le]; ring

/-! ### Section 4: Phase-Error Characteristic Coefficients (eq. 11) -/

/-- Phase-error characteristic coefficient `q_ℓ = sinc(ℓ Δ_B)` (eq. `(11)`). -/
def phaseErrorChar (B ell : ℕ) : ℝ :=
  Real.sinc ((ell : ℝ) * quantizationHalfWidth B)

theorem phaseErrorChar_def (B ell : ℕ) :
    phaseErrorChar B ell = Real.sinc ((ell : ℝ) * quantizationHalfWidth B) := by rfl

@[simp]
theorem phaseErrorChar_zero (B : ℕ) : phaseErrorChar B 0 = 1 := by simp [phaseErrorChar_def]

@[simp]
theorem phaseErrorChar_zero_bits (ell : ℕ) :
    phaseErrorChar 0 ell = if ell = 0 then 1 else 0 := by
  rw [phaseErrorChar_def, quantizationHalfWidth_def]
  simp only [pow_zero, div_one]
  by_cases h : ell = 0
  · simp [h]
  · have hne : (ell : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr h) Real.pi_ne_zero
    rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h, Real.sinc_of_ne_zero hne,
      Real.sin_nat_mul_pi, zero_div]

theorem phaseErrorChar_eq_sin_div (B : ℕ) {ell : ℕ} (hell : ell ≠ 0) :
    phaseErrorChar B ell =
      Real.sin ((ell : ℝ) * quantizationHalfWidth B) /
        ((ell : ℝ) * quantizationHalfWidth B) := by
  rw [phaseErrorChar_def]
  exact Real.sinc_of_ne_zero
    (mul_ne_zero (Nat.cast_ne_zero.mpr hell) (quantizationHalfWidth_pos B).ne')

theorem phaseErrorChar_eq_ite (B ell : ℕ) :
    phaseErrorChar B ell =
      if ell = 0 then 1
      else if B = 0 then 0
      else Real.sin ((ell : ℝ) * (Real.pi / (2 : ℝ) ^ B)) /
        ((ell : ℝ) * (Real.pi / (2 : ℝ) ^ B)) := by
  by_cases hell : ell = 0
  · subst hell; simp
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hell]
    by_cases hB : B = 0
    · subst hB; simp [hell]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hB]
      simpa [quantizationHalfWidth_def] using phaseErrorChar_eq_sin_div B hell

theorem abs_phaseErrorChar_le_one (B ell : ℕ) : |phaseErrorChar B ell| ≤ 1 := by
  rw [phaseErrorChar_def]; exact Real.abs_sinc_le_one _

theorem phaseErrorChar_le_one (B ell : ℕ) : phaseErrorChar B ell ≤ 1 := by
  rw [phaseErrorChar_def]; exact Real.sinc_le_one _

theorem phaseErrorChar_pos_one {B : ℕ} (hB : 1 ≤ B) : 0 < phaseErrorChar B 1 := by
  rw [phaseErrorChar_def, Nat.cast_one, one_mul]
  apply Real.sinc_pos
  rw [abs_of_pos (quantizationHalfWidth_pos B), quantizationHalfWidth_def]
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ B := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
    _ ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) hB
  have hle : Real.pi / (2 : ℝ) ^ B ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hpow
  linarith [Real.pi_pos]

theorem phaseErrorChar_nonneg_two {B : ℕ} (hB : 1 ≤ B) : 0 ≤ phaseErrorChar B 2 := by
  by_cases h1 : B = 1
  · subst h1
    rw [phaseErrorChar_eq_sin_div 1 (by norm_num), quantizationHalfWidth_def]
    have harg : ((2 : ℕ) : ℝ) * (Real.pi / (2 : ℝ) ^ 1) = Real.pi := by norm_num; ring
    rw [harg, Real.sin_pi, zero_div]
  · have h2 : 2 ≤ B := by omega
    rw [phaseErrorChar_def, Nat.cast_ofNat]
    apply (Real.sinc_pos _).le
    rw [abs_of_pos (mul_pos (by norm_num) (quantizationHalfWidth_pos B)), quantizationHalfWidth_def]
    have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ B := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) h2
    have hle : (2 : ℝ) * (Real.pi / (2 : ℝ) ^ B) ≤ Real.pi / 2 := by
      calc (2 : ℝ) * (Real.pi / (2 : ℝ) ^ B) ≤ 2 * (Real.pi / 4) := by gcongr
      _ = Real.pi / 2 := by ring
    linarith [Real.pi_pos]

/-- Continuous-phase limit `lim_{B → ∞} q_ℓ = 1` for every `ℓ : ℕ` (lines 315–316). -/
theorem tendsto_phaseErrorChar (ell : ℕ) :
    Filter.Tendsto (fun B : ℕ ↦ phaseErrorChar B ell) Filter.atTop (𝓝 1) := by
  have harg : Filter.Tendsto (fun B : ℕ ↦ (ell : ℝ) * quantizationHalfWidth B)
      Filter.atTop (𝓝 ((ell : ℝ) * 0)) :=
    tendsto_const_nhds.mul tendsto_quantizationHalfWidth
  rw [mul_zero] at harg
  have ht := Real.continuous_sinc.continuousAt.tendsto.comp harg
  rw [Real.sinc_zero] at ht
  exact ht.congr (fun B ↦ (phaseErrorChar_def B ell).symm)

/-- Characteristic-function evaluation on `uniformMeasure (-Δ_B) Δ_B` for arbitrary `t : ℝ`. -/
theorem integral_exp_real_mul_I_uniformMeasure (B : ℕ) (t : ℝ) :
    ∫ e, Complex.exp (Complex.I * (t : ℂ) * (e : ℂ))
        ∂TauCeti.Probability.uniformMeasure (-quantizationHalfWidth B) (quantizationHalfWidth B) =
      (Real.sinc (t * quantizationHalfWidth B) : ℂ) := by
  have hab := neg_quantizationHalfWidth_lt B
  have hΔ := quantizationHalfWidth_pos B
  by_cases ht : t = 0
  · subst ht; simp [integral_const]
  · have hcf :
        charFun (TauCeti.Probability.uniformMeasure
            (-quantizationHalfWidth B) (quantizationHalfWidth B)) t =
          ∫ e, Complex.exp (Complex.I * (t : ℂ) * (e : ℂ))
            ∂TauCeti.Probability.uniformMeasure
              (-quantizationHalfWidth B) (quantizationHalfWidth B) := by
      rw [charFun_apply_real]
      refine integral_congr_ae (ae_of_all _ fun e ↦ ?_)
      apply congr_arg Complex.exp
      ring
    rw [← hcf, TauCeti.Probability.charFun_uniformMeasure hab ht]
    have hexp1 : Complex.exp (Complex.I * (quantizationHalfWidth B : ℂ) * (t : ℂ)) =
        Complex.cos ((t * quantizationHalfWidth B : ℝ) : ℂ) +
          Complex.sin ((t * quantizationHalfWidth B : ℝ) : ℂ) * Complex.I := by
      have harg : Complex.I * (quantizationHalfWidth B : ℂ) * (t : ℂ) =
          ((t * quantizationHalfWidth B : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_mul_I]
    have hexp2 : Complex.exp (Complex.I * ((-quantizationHalfWidth B : ℝ) : ℂ) * (t : ℂ)) =
        Complex.cos ((t * quantizationHalfWidth B : ℝ) : ℂ) -
          Complex.sin ((t * quantizationHalfWidth B : ℝ) : ℂ) * Complex.I := by
      have harg : Complex.I * ((-quantizationHalfWidth B : ℝ) : ℂ) * (t : ℂ) =
          (-((t * quantizationHalfWidth B : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
    rw [hexp1, hexp2, Real.sinc_of_ne_zero (mul_ne_zero ht hΔ.ne'),
      (Complex.ofReal_sin _).symm]
    push_cast
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    have hΔC : (quantizationHalfWidth B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
    field_simp [htC, hΔC, Complex.I_ne_zero]; ring

/-- Characteristic expectation `E[e^{j ℓ ε}] = q_ℓ` on `uniformMeasure (-Δ_B) Δ_B` (eq. `(11)`). -/
theorem integral_exp_nat_mul_I_uniformMeasure (B ell : ℕ) :
    ∫ e, Complex.exp (Complex.I * (ell : ℂ) * (e : ℂ))
        ∂TauCeti.Probability.uniformMeasure (-quantizationHalfWidth B) (quantizationHalfWidth B) =
      (phaseErrorChar B ell : ℂ) := by
  simpa [phaseErrorChar_def] using integral_exp_real_mul_I_uniformMeasure B (ell : ℝ)

/-- Signed integer harmonic `E[e^{j m ε}] = q_{|m|}` on `uniformMeasure (-Δ_B) Δ_B`. -/
theorem integral_exp_int_mul_I_uniformMeasure (B : ℕ) (m : ℤ) :
    ∫ e, Complex.exp (Complex.I * (m : ℂ) * (e : ℂ))
        ∂TauCeti.Probability.uniformMeasure (-quantizationHalfWidth B) (quantizationHalfWidth B) =
      (phaseErrorChar B m.natAbs : ℂ) := by
  have hsinc : Real.sinc ((m : ℝ) * quantizationHalfWidth B) =
      Real.sinc ((m.natAbs : ℝ) * quantizationHalfWidth B) := by
    rcases Int.natAbs_eq m with hpos | hneg
    · have hcast : (m : ℝ) = (m.natAbs : ℝ) := by rw [hpos]; simp
      rw [hcast]
    · have hcast : (m : ℝ) = -(m.natAbs : ℝ) := by rw [hneg]; simp
      rw [hcast, neg_mul, Real.sinc_neg]
  simpa [phaseErrorChar_def, hsinc] using integral_exp_real_mul_I_uniformMeasure B (m : ℝ)

/-- Signed integer harmonic `E[e^{j m ε_n}] = q_{|m|}` on the canonical product space. -/
theorem integral_exp_int_mul_I_phaseError (N B : ℕ) (Omega_g Omega_h : ℝ)
    (n : Fin N) (m : ℤ) :
    ∫ ω, Complex.exp (Complex.I * (m : ℂ) * (phaseError N n ω : ℂ))
        ∂channelMeasure N B Omega_g Omega_h =
      (phaseErrorChar B m.natAbs : ℂ) := by
  have hLaw := hasLaw_phaseError N B Omega_g Omega_h n
  let f : ℝ → ℂ := fun e ↦ Complex.exp (Complex.I * (m : ℂ) * (e : ℂ))
  change (channelMeasure N B Omega_g Omega_h)[f ∘ phaseError N n] = _
  rw [hLaw.integral_comp (Continuous.aestronglyMeasurable (by fun_prop))]
  exact integral_exp_int_mul_I_uniformMeasure B m

/-! ### Section 5: Elementwise Complex Channel and Central Mixed Moments (eq. 13) -/

/-- Moment parameter `α = μ_1 q_1` (eq. `(13)`). -/
def alphaParam (B : ℕ) (Omega_g Omega_h : ℝ) : ℝ :=
  doubleRayleighMoment Omega_g Omega_h 1 * phaseErrorChar B 1

/-- Moment parameter `ξ = μ_2 - α^2` (eq. `(13)`). -/
def xiParam (B : ℕ) (Omega_g Omega_h : ℝ) : ℝ :=
  doubleRayleighMoment Omega_g Omega_h 2 - (alphaParam B Omega_g Omega_h) ^ 2

/-- Moment parameter `ζ = μ_2 q_2 - α^2` (eq. `(13)`). -/
def zetaParam (B : ℕ) (Omega_g Omega_h : ℝ) : ℝ :=
  doubleRayleighMoment Omega_g Omega_h 2 * phaseErrorChar B 2 - (alphaParam B Omega_g Omega_h) ^ 2

/-- Moment parameter `t = μ_3 q_1 - α μ_2 q_2 - 2 α μ_2 + 2 α^3` (eq. `(13)`). -/
def tParam (B : ℕ) (Omega_g Omega_h : ℝ) : ℝ :=
  doubleRayleighMoment Omega_g Omega_h 3 * phaseErrorChar B 1 -
    alphaParam B Omega_g Omega_h * doubleRayleighMoment Omega_g Omega_h 2 * phaseErrorChar B 2 -
    2 * alphaParam B Omega_g Omega_h * doubleRayleighMoment Omega_g Omega_h 2 +
    2 * (alphaParam B Omega_g Omega_h) ^ 3

/-- Moment parameter `u = μ_4 - 4 α μ_3 q_1 + 2 α^2 μ_2 q_2 + 4 α^2 μ_2 - 3 α^4` (eq. `(13)`). -/
def uParam (B : ℕ) (Omega_g Omega_h : ℝ) : ℝ :=
  doubleRayleighMoment Omega_g Omega_h 4 -
    4 * alphaParam B Omega_g Omega_h * doubleRayleighMoment Omega_g Omega_h 3 *
      phaseErrorChar B 1 +
    2 * (alphaParam B Omega_g Omega_h) ^ 2 * doubleRayleighMoment Omega_g Omega_h 2 *
      phaseErrorChar B 2 +
    4 * (alphaParam B Omega_g Omega_h) ^ 2 * doubleRayleighMoment Omega_g Omega_h 2 -
    3 * (alphaParam B Omega_g Omega_h) ^ 4

theorem alphaParam_def (B : ℕ) (Omega_g Omega_h : ℝ) :
    alphaParam B Omega_g Omega_h =
      doubleRayleighMoment Omega_g Omega_h 1 * phaseErrorChar B 1 := by rfl

theorem xiParam_def (B : ℕ) (Omega_g Omega_h : ℝ) :
    xiParam B Omega_g Omega_h =
      doubleRayleighMoment Omega_g Omega_h 2 - (alphaParam B Omega_g Omega_h) ^ 2 := by rfl

theorem zetaParam_def (B : ℕ) (Omega_g Omega_h : ℝ) :
    zetaParam B Omega_g Omega_h =
      doubleRayleighMoment Omega_g Omega_h 2 * phaseErrorChar B 2 -
        (alphaParam B Omega_g Omega_h) ^ 2 := by rfl

theorem tParam_def (B : ℕ) (Omega_g Omega_h : ℝ) :
    tParam B Omega_g Omega_h =
      doubleRayleighMoment Omega_g Omega_h 3 * phaseErrorChar B 1 -
        alphaParam B Omega_g Omega_h * doubleRayleighMoment Omega_g Omega_h 2 *
          phaseErrorChar B 2 -
        2 * alphaParam B Omega_g Omega_h * doubleRayleighMoment Omega_g Omega_h 2 +
        2 * (alphaParam B Omega_g Omega_h) ^ 3 := by rfl

theorem uParam_def (B : ℕ) (Omega_g Omega_h : ℝ) :
    uParam B Omega_g Omega_h =
      doubleRayleighMoment Omega_g Omega_h 4 -
        4 * alphaParam B Omega_g Omega_h * doubleRayleighMoment Omega_g Omega_h 3 *
          phaseErrorChar B 1 +
        2 * (alphaParam B Omega_g Omega_h) ^ 2 * doubleRayleighMoment Omega_g Omega_h 2 *
          phaseErrorChar B 2 +
        4 * (alphaParam B Omega_g Omega_h) ^ 2 * doubleRayleighMoment Omega_g Omega_h 2 -
        3 * (alphaParam B Omega_g Omega_h) ^ 4 := by rfl

/-- Strict positivity `ξ > 0` whenever `Ω_g, Ω_h > 0`. -/
theorem xiParam_pos (B : ℕ) {Omega_g Omega_h : ℝ} (hg : 0 < Omega_g) (hh : 0 < Omega_h) :
    0 < xiParam B Omega_g Omega_h := by
  rw [xiParam_def, alphaParam_def, doubleRayleighMoment_one, doubleRayleighMoment_two]
  have hmul : 0 < Omega_g * Omega_h := mul_pos hg hh
  have hsq : (Real.sqrt (Omega_g * Omega_h)) ^ 2 = Omega_g * Omega_h := Real.sq_sqrt hmul.le
  have hq : phaseErrorChar B 1 ^ 2 ≤ 1 := by
    have h := abs_le.mp (abs_phaseErrorChar_le_one B 1)
    nlinarith
  have hpi : Real.pi ^ 2 < 16 := by have := Real.pi_lt_four; nlinarith [Real.pi_pos]
  have hterm : Real.pi ^ 2 / 16 * (Omega_g * Omega_h) * phaseErrorChar B 1 ^ 2 ≤
      Real.pi ^ 2 / 16 * (Omega_g * Omega_h) :=
    mul_le_of_le_one_right (by positivity) hq
  have h1 : (Real.pi / 4 * Real.sqrt (Omega_g * Omega_h) * phaseErrorChar B 1) ^ 2 =
      Real.pi ^ 2 / 16 * (Omega_g * Omega_h) * phaseErrorChar B 1 ^ 2 := by
    rw [mul_pow, mul_pow, hsq]; ring
  rw [h1]
  have hpos : 0 < (1 - Real.pi ^ 2 / 16) * (Omega_g * Omega_h) := mul_pos (by linarith) hmul
  linarith

/-- Elementwise complex channel variable `Y_n = X_n e^{j ε_n}` (Proof of Lemma 1). -/
def elementChannel (N : ℕ) (n : Fin N) (ω : ChannelSample N) : ℂ :=
  (doubleRayleighAmp N n ω : ℂ) * Complex.exp (Complex.I * (phaseError N n ω : ℂ))

/-- Centered elementwise variable `Ytilde_n = Y_n - α` (Proof of Lemma 1). -/
def centeredElementChannel (N B : ℕ) (Omega_g Omega_h : ℝ) (n : Fin N)
    (ω : ChannelSample N) : ℂ :=
  elementChannel N n ω - (alphaParam B Omega_g Omega_h : ℂ)

@[simp]
theorem elementChannel_apply (N : ℕ) (n : Fin N) (ω : ChannelSample N) :
    elementChannel N n ω =
      (doubleRayleighAmp N n ω : ℂ) * Complex.exp (Complex.I * (phaseError N n ω : ℂ)) := by rfl

@[simp]
theorem centeredElementChannel_apply (N B : ℕ) (Omega_g Omega_h : ℝ) (n : Fin N)
    (ω : ChannelSample N) :
    centeredElementChannel N B Omega_g Omega_h n ω =
      elementChannel N n ω - (alphaParam B Omega_g Omega_h : ℂ) := by rfl

@[fun_prop]
theorem measurable_elementChannel (N : ℕ) (n : Fin N) : Measurable (elementChannel N n) := by
  change Measurable fun ω : ChannelSample N ↦
    (doubleRayleighAmp N n ω : ℂ) * Complex.exp (Complex.I * (phaseError N n ω : ℂ))
  exact (Complex.continuous_ofReal.measurable.comp (measurable_doubleRayleighAmp N n)).mul
    (Complex.continuous_exp.measurable.comp
      (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp (measurable_phaseError N n))))

@[fun_prop]
theorem measurable_centeredElementChannel (N B : ℕ) (Omega_g Omega_h : ℝ) (n : Fin N) :
    Measurable (centeredElementChannel N B Omega_g Omega_h n) := by
  change Measurable fun ω : ChannelSample N ↦
    elementChannel N n ω - (alphaParam B Omega_g Omega_h : ℂ)
  exact (measurable_elementChannel N n).sub measurable_const

/-- Mutual independence of `Y_n` across elements `n : Fin N`. -/
theorem iIndepFun_elementChannel (N B : ℕ) (Omega_g Omega_h : ℝ) :
    iIndepFun (fun (n : Fin N) ↦ elementChannel N n) (channelMeasure N B Omega_g Omega_h) := by
  let g : ChannelElementSample → ℂ := fun x ↦
    ((‖x.1 0‖ * ‖x.2.1 0‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (x.2.2 : ℂ))
  have hg : Measurable g :=
    (Complex.continuous_ofReal.measurable.comp
      ((continuous_norm.measurable.comp ((measurable_pi_apply 0).comp measurable_fst)).mul
        (continuous_norm.measurable.comp
          ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd))))).mul
      (Complex.continuous_exp.measurable.comp
        (measurable_const.mul
          (Complex.continuous_ofReal.measurable.comp (measurable_snd.comp measurable_snd))))
  exact (iIndepFun_channelElement N B Omega_g Omega_h).comp (fun _ ↦ g) (fun _ ↦ hg)

/-- Mutual independence of centered `Ytilde_n` across elements `n : Fin N`. -/
theorem iIndepFun_centeredElementChannel (N B : ℕ) (Omega_g Omega_h : ℝ) :
    iIndepFun (fun (n : Fin N) ↦ centeredElementChannel N B Omega_g Omega_h n)
      (channelMeasure N B Omega_g Omega_h) :=
  (iIndepFun_elementChannel N B Omega_g Omega_h).comp
    (fun _ y ↦ y - (alphaParam B Omega_g Omega_h : ℂ))
    (fun _ ↦ measurable_id.sub measurable_const)

private theorem integral_ofReal_complex {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) :
    ∫ ω, (f ω : ℂ) ∂μ = ((∫ ω, f ω ∂μ : ℝ) : ℂ) := by
  simpa using integral_ofReal (𝕜 := ℂ) (μ := μ) (f := f)

private theorem integral_real_of_integral_ofReal_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} {c : ℝ}
    (h : ∫ ω, (f ω : ℂ) ∂μ = (c : ℂ)) : ∫ ω, f ω ∂μ = c :=
  Complex.ofReal_injective ((integral_ofReal_complex μ f).symm.trans h)

/-- Integrability of every mixed monomial `X_n^r e^{j m ε_n}` (`r : ℕ`, `m : ℤ`). -/
theorem integrable_doubleRayleighAmp_pow_mul_exp
    (N B : ℕ) {Omega_g Omega_h : ℝ} (hg : 0 < Omega_g) (hh : 0 < Omega_h)
    (n : Fin N) (r : ℕ) (m : ℤ) :
    Integrable
      (fun ω ↦ (doubleRayleighAmp N n ω : ℂ) ^ r *
        Complex.exp (Complex.I * (m : ℂ) * (phaseError N n ω : ℂ)))
      (channelMeasure N B Omega_g Omega_h) := by
  have hm : AEStronglyMeasurable
      (fun ω ↦ (doubleRayleighAmp N n ω : ℂ) ^ r *
        Complex.exp (Complex.I * (m : ℂ) * (phaseError N n ω : ℂ)))
      (channelMeasure N B Omega_g Omega_h) :=
    (((Complex.continuous_ofReal.measurable.comp
          (measurable_doubleRayleighAmp N n)).pow_const r).mul
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul
            (Complex.continuous_ofReal.measurable.comp
              (measurable_phaseError N n))))).aestronglyMeasurable
  refine (integrable_doubleRayleighAmp_pow N B hg hh n r).mono' hm (ae_of_all _ fun ω ↦ ?_)
  have hexp : ‖Complex.exp (Complex.I * (m : ℂ) * (phaseError N n ω : ℂ))‖ = 1 := by
    have harg : Complex.I * (m : ℂ) * (phaseError N n ω : ℂ) =
        (((m : ℝ) * phaseError N n ω : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, hexp, mul_one, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (doubleRayleighAmp_nonneg N n ω)]

/-- Mixed expectation `E[X_n^r e^{j m ε_n}] = μ_r q_{|m|}` (`r : ℕ`, `m : ℤ`). -/
theorem integral_doubleRayleighAmp_pow_mul_exp
    (N B : ℕ) {Omega_g Omega_h : ℝ} (hg : 0 < Omega_g) (hh : 0 < Omega_h)
    (n : Fin N) (r : ℕ) (m : ℤ) :
    ∫ ω, (doubleRayleighAmp N n ω : ℂ) ^ r *
        Complex.exp (Complex.I * (m : ℂ) * (phaseError N n ω : ℂ))
      ∂channelMeasure N B Omega_g Omega_h =
      (doubleRayleighMoment Omega_g Omega_h r : ℂ) * (phaseErrorChar B m.natAbs : ℂ) := by
  have hind : (fun ω ↦ (doubleRayleighAmp N n ω : ℂ) ^ r)
      ⟂ᵢ[channelMeasure N B Omega_g Omega_h]
      (fun ω ↦ Complex.exp (Complex.I * (m : ℂ) * (phaseError N n ω : ℂ))) :=
    (indepFun_doubleRayleighAmp_phaseError N B Omega_g Omega_h n).comp
      ((continuous_pow r).comp Complex.continuous_ofReal).measurable
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable
  have hm1 : AEStronglyMeasurable (fun ω ↦ (doubleRayleighAmp N n ω : ℂ) ^ r)
      (channelMeasure N B Omega_g Omega_h) :=
    ((Complex.continuous_ofReal.measurable.comp
      (measurable_doubleRayleighAmp N n)).pow_const r).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable
      (fun ω ↦ Complex.exp (Complex.I * (m : ℂ) * (phaseError N n ω : ℂ)))
      (channelMeasure N B Omega_g Omega_h) :=
    (Complex.continuous_exp.measurable.comp
      (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp
          (measurable_phaseError N n)))).aestronglyMeasurable
  rw [hind.integral_fun_mul_eq_mul_integral hm1 hm2]
  have h1 : (channelMeasure N B Omega_g Omega_h)[fun ω ↦ (doubleRayleighAmp N n ω : ℂ) ^ r] =
      (doubleRayleighMoment Omega_g Omega_h r : ℂ) := by
    have hpow : (fun ω ↦ (doubleRayleighAmp N n ω : ℂ) ^ r) =
        fun ω ↦ ((doubleRayleighAmp N n ω ^ r : ℝ) : ℂ) := by ext ω; push_cast; rfl
    change ∫ ω, (doubleRayleighAmp N n ω : ℂ) ^ r ∂channelMeasure N B Omega_g Omega_h = _
    rw [hpow, integral_ofReal_complex, integral_doubleRayleighAmp_pow N B hg hh n r]
  rw [h1, integral_exp_int_mul_I_phaseError N B Omega_g Omega_h n m]

private theorem integrable_list_mixTerm (N B : ℕ) {Omega_g Omega_h : ℝ}
    (hg : 0 < Omega_g) (hh : 0 < Omega_h) (n : Fin N) :
    ∀ L : List (ℂ × ℕ × ℤ),
      Integrable (fun ω ↦ (L.map fun t ↦ t.1 * ((doubleRayleighAmp N n ω : ℂ) ^ t.2.1 *
          Complex.exp (Complex.I * (t.2.2 : ℂ) * (phaseError N n ω : ℂ)))).sum)
        (channelMeasure N B Omega_g Omega_h)
  | [] => by simp
  | t :: ts => by
      simp only [List.map_cons, List.sum_cons]
      exact ((integrable_doubleRayleighAmp_pow_mul_exp N B hg hh n t.2.1 t.2.2).const_mul
        t.1).add (integrable_list_mixTerm N B hg hh n ts)

private theorem integral_list_mixTerm (N B : ℕ) {Omega_g Omega_h : ℝ}
    (hg : 0 < Omega_g) (hh : 0 < Omega_h) (n : Fin N) :
    ∀ L : List (ℂ × ℕ × ℤ),
      ∫ ω, (L.map fun t ↦ t.1 * ((doubleRayleighAmp N n ω : ℂ) ^ t.2.1 *
          Complex.exp (Complex.I * (t.2.2 : ℂ) * (phaseError N n ω : ℂ)))).sum
        ∂channelMeasure N B Omega_g Omega_h =
        (L.map fun t ↦ t.1 * ((doubleRayleighMoment Omega_g Omega_h t.2.1 : ℂ) *
          (phaseErrorChar B t.2.2.natAbs : ℂ))).sum
  | [] => by simp
  | t :: ts => by
      simp only [List.map_cons, List.sum_cons]
      have ht := (integrable_doubleRayleighAmp_pow_mul_exp N B hg hh n t.2.1 t.2.2).const_mul t.1
      have hts := integrable_list_mixTerm N B hg hh n ts
      rw [integral_add ht hts, integral_const_mul,
        integral_doubleRayleighAmp_pow_mul_exp N B hg hh n t.2.1 t.2.2,
        integral_list_mixTerm N B hg hh n ts]

private theorem conj_elementChannel (N : ℕ) (n : Fin N) (ω : ChannelSample N) :
    starRingEnd ℂ (elementChannel N n ω) =
      (doubleRayleighAmp N n ω : ℂ) *
        Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * (phaseError N n ω : ℂ)) := by
  rw [elementChannel_apply, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2; push_cast; simp [Complex.conj_I]

private theorem exp_int_mul_I_mul_exp (m1 m2 : ℤ) (e : ℝ) :
    Complex.exp (Complex.I * (m1 : ℂ) * (e : ℂ)) *
        Complex.exp (Complex.I * (m2 : ℂ) * (e : ℂ)) =
      Complex.exp (Complex.I * ((m1 + m2 : ℤ) : ℂ) * (e : ℂ)) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- Integrability of `‖Ytilde_n‖^k` for every `k : ℕ` (`Ω_g, Ω_h > 0`). -/
theorem integrable_norm_centeredElementChannel_pow
    (N B : ℕ) {Omega_g Omega_h : ℝ} (hg : 0 < Omega_g) (hh : 0 < Omega_h)
    (n : Fin N) (k : ℕ) :
    Integrable (fun ω ↦ ‖centeredElementChannel N B Omega_g Omega_h n ω‖ ^ k)
      (channelMeasure N B Omega_g Omega_h) := by
  have hdom : Integrable
      (fun ω ↦ (2 : ℝ) ^ k * (doubleRayleighAmp N n ω ^ k + |alphaParam B Omega_g Omega_h| ^ k))
      (channelMeasure N B Omega_g Omega_h) :=
    ((integrable_doubleRayleighAmp_pow N B hg hh n k).add (integrable_const _)).const_mul _
  refine hdom.mono' ((continuous_norm.measurable.comp
      (measurable_centeredElementChannel N B Omega_g Omega_h n)).pow_const k).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
  have hnorm : ‖centeredElementChannel N B Omega_g Omega_h n ω‖ ≤
      doubleRayleighAmp N n ω + |alphaParam B Omega_g Omega_h| := by
    rw [centeredElementChannel_apply, elementChannel_apply]
    have hexp : ‖Complex.exp (Complex.I * (phaseError N n ω : ℂ))‖ = 1 := by
      have harg : Complex.I * (phaseError N n ω : ℂ) = (phaseError N n ω : ℂ) * Complex.I :=
        mul_comm _ _
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    calc ‖(doubleRayleighAmp N n ω : ℂ) * Complex.exp (Complex.I * (phaseError N n ω : ℂ)) -
            (alphaParam B Omega_g Omega_h : ℂ)‖
        ≤ ‖(doubleRayleighAmp N n ω : ℂ) * Complex.exp (Complex.I * (phaseError N n ω : ℂ))‖ +
            ‖(alphaParam B Omega_g Omega_h : ℂ)‖ := norm_sub_le _ _
      _ = doubleRayleighAmp N n ω + |alphaParam B Omega_g Omega_h| := by
          rw [norm_mul, hexp, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (doubleRayleighAmp_nonneg N n ω), Real.norm_eq_abs]
  have hle : doubleRayleighAmp N n ω + |alphaParam B Omega_g Omega_h| ≤
      2 * max (doubleRayleighAmp N n ω) |alphaParam B Omega_g Omega_h| := by
    linarith [le_max_left (doubleRayleighAmp N n ω) |alphaParam B Omega_g Omega_h|,
      le_max_right (doubleRayleighAmp N n ω) |alphaParam B Omega_g Omega_h|]
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) k)]
  calc ‖centeredElementChannel N B Omega_g Omega_h n ω‖ ^ k
      ≤ (doubleRayleighAmp N n ω + |alphaParam B Omega_g Omega_h|) ^ k :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm k
    _ ≤ (2 * max (doubleRayleighAmp N n ω) |alphaParam B Omega_g Omega_h|) ^ k :=
        pow_le_pow_left₀ (add_nonneg (doubleRayleighAmp_nonneg N n ω) (abs_nonneg _)) hle k
    _ = (2 : ℝ) ^ k * (max (doubleRayleighAmp N n ω) |alphaParam B Omega_g Omega_h|) ^ k :=
        mul_pow _ _ _
    _ ≤ (2 : ℝ) ^ k * (doubleRayleighAmp N n ω ^ k + |alphaParam B Omega_g Omega_h| ^ k) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total (doubleRayleighAmp N n ω) |alphaParam B Omega_g Omega_h| with h | h
        · rw [max_eq_right h]; linarith [pow_nonneg (doubleRayleighAmp_nonneg N n ω) k]
        · rw [max_eq_left h]; linarith [pow_nonneg (abs_nonneg (alphaParam B Omega_g Omega_h)) k]

/-- `E[Y_n] = α`. -/
theorem integral_elementChannel
    (N B : ℕ) {Omega_g Omega_h : ℝ} (hg : 0 < Omega_g) (hh : 0 < Omega_h) (n : Fin N) :
    ∫ ω, elementChannel N n ω ∂channelMeasure N B Omega_g Omega_h =
      (alphaParam B Omega_g Omega_h : ℂ) := by
  have heq : (fun ω ↦ elementChannel N n ω) = fun ω ↦ (doubleRayleighAmp N n ω : ℂ) ^ 1 *
      Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (phaseError N n ω : ℂ)) := by
    ext ω; simp [elementChannel_apply]
  rw [heq, integral_doubleRayleighAmp_pow_mul_exp N B hg hh n 1 1]
  simp [alphaParam_def]

/-- `E[Ytilde_n] = 0` (Proof of Lemma 1). -/
theorem integral_centeredElementChannel
    (N B : ℕ) {Omega_g Omega_h : ℝ} (hg : 0 < Omega_g) (hh : 0 < Omega_h) (n : Fin N) :
    ∫ ω, centeredElementChannel N B Omega_g Omega_h n ω
        ∂channelMeasure N B Omega_g Omega_h = 0 := by
  have hint : Integrable (elementChannel N n) (channelMeasure N B Omega_g Omega_h) :=
    (integrable_doubleRayleighAmp_pow_mul_exp N B hg hh n 1 1).congr
      (ae_of_all _ fun ω ↦ by simp [elementChannel_apply])
  simp_rw [centeredElementChannel_apply]
  rw [integral_sub hint (integrable_const _), integral_elementChannel N B hg hh n, integral_const]
  simp

/-- `E[|Ytilde_n|^2] = ξ` (Proof of Lemma 1, eq. `(13)`). -/
theorem integral_norm_sq_centeredElementChannel
    (N B : ℕ) {Omega_g Omega_h : ℝ} (hg : 0 < Omega_g) (hh : 0 < Omega_h) (n : Fin N) :
    ∫ ω, ‖centeredElementChannel N B Omega_g Omega_h n ω‖ ^ 2
        ∂channelMeasure N B Omega_g Omega_h =
      xiParam B Omega_g Omega_h := by
  refine integral_real_of_integral_ofReal_eq ?_
  let a : ℂ := (alphaParam B Omega_g Omega_h : ℂ)
  let L : List (ℂ × ℕ × ℤ) := [(1, 2, 0), (-a, 1, 1), (-a, 1, -1), (a ^ 2, 0, 0)]
  have hexp : ∀ ω, ((‖centeredElementChannel N B Omega_g Omega_h n ω‖ ^ 2 : ℝ) : ℂ) =
      (L.map fun t ↦ t.1 * ((doubleRayleighAmp N n ω : ℂ) ^ t.2.1 *
        Complex.exp (Complex.I * (t.2.2 : ℂ) * (phaseError N n ω : ℂ)))).sum := by
    intro ω
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, centeredElementChannel_apply, map_sub,
      Complex.conj_ofReal, conj_elementChannel, elementChannel_apply]
    set Xc : ℂ := (doubleRayleighAmp N n ω : ℂ)
    set e1 : ℂ := Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (phaseError N n ω : ℂ))
    set em1 : ℂ := Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * (phaseError N n ω : ℂ))
    have he0 : e1 * em1 = 1 := by dsimp only [e1, em1]; rw [exp_int_mul_I_mul_exp]; simp
    have he1 : Complex.exp (Complex.I * (phaseError N n ω : ℂ)) = e1 := by simp [e1]
    simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, he1,
      pow_zero, pow_one, one_mul, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero]
    change (Xc * e1 - a) * (Xc * em1 - a) = _
    calc (Xc * e1 - a) * (Xc * em1 - a)
        = Xc ^ 2 * (e1 * em1) + (-a) * (Xc * e1) + (-a) * (Xc * em1) + a ^ 2 := by ring
      _ = _ := by rw [he0]; simp [e1, em1]; ring
  simp_rw [hexp]
  rw [integral_list_mixTerm N B hg hh n L]
  simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    doubleRayleighMoment_zero, Int.natAbs_zero, phaseErrorChar_zero, Int.natAbs_one,
    Int.natAbs_neg, a, xiParam_def, alphaParam_def]
  push_cast; ring

/-- Complex-valued covariance form `E[Ytilde_n * conj(Ytilde_n)] = (ξ : ℂ)`. -/
theorem integral_centeredElementChannel_mul_conj
    (N B : ℕ) {Omega_g Omega_h : ℝ} (hg : 0 < Omega_g) (hh : 0 < Omega_h) (n : Fin N) :
    ∫ ω, centeredElementChannel N B Omega_g Omega_h n ω *
        starRingEnd ℂ (centeredElementChannel N B Omega_g Omega_h n ω)
        ∂channelMeasure N B Omega_g Omega_h =
      (xiParam B Omega_g Omega_h : ℂ) := by
  have heq : (fun ω ↦ centeredElementChannel N B Omega_g Omega_h n ω *
      starRingEnd ℂ (centeredElementChannel N B Omega_g Omega_h n ω)) =
      fun ω ↦ ((‖centeredElementChannel N B Omega_g Omega_h n ω‖ ^ 2 : ℝ) : ℂ) := by
    ext ω; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [heq, integral_ofReal_complex, integral_norm_sq_centeredElementChannel N B hg hh n]

/-- `E[Ytilde_n^2] = ζ` (Proof of Lemma 1, eq. `(13)`). -/
theorem integral_sq_centeredElementChannel
    (N B : ℕ) {Omega_g Omega_h : ℝ} (hg : 0 < Omega_g) (hh : 0 < Omega_h) (n : Fin N) :
    ∫ ω, (centeredElementChannel N B Omega_g Omega_h n ω) ^ 2
        ∂channelMeasure N B Omega_g Omega_h =
      (zetaParam B Omega_g Omega_h : ℂ) := by
  let a : ℂ := (alphaParam B Omega_g Omega_h : ℂ)
  let L : List (ℂ × ℕ × ℤ) := [(1, 2, 2), (-(2 * a), 1, 1), (a ^ 2, 0, 0)]
  have hexp : ∀ ω, (centeredElementChannel N B Omega_g Omega_h n ω) ^ 2 =
      (L.map fun t ↦ t.1 * ((doubleRayleighAmp N n ω : ℂ) ^ t.2.1 *
        Complex.exp (Complex.I * (t.2.2 : ℂ) * (phaseError N n ω : ℂ)))).sum := by
    intro ω
    rw [centeredElementChannel_apply, elementChannel_apply]
    set Xc : ℂ := (doubleRayleighAmp N n ω : ℂ)
    set e1 : ℂ := Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (phaseError N n ω : ℂ))
    have hsq : e1 ^ 2 = Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * (phaseError N n ω : ℂ)) := by
      rw [sq]; exact exp_int_mul_I_mul_exp 1 1 (phaseError N n ω)
    have he1 : Complex.exp (Complex.I * (phaseError N n ω : ℂ)) = e1 := by simp [e1]
    simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, he1,
      pow_zero, pow_one, one_mul, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ← hsq]
    change (Xc * e1 - a) ^ 2 = _
    simp [e1]; ring
  simp_rw [hexp]
  rw [integral_list_mixTerm N B hg hh n L]
  have hn2 : (2 : ℤ).natAbs = 2 := rfl
  simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    doubleRayleighMoment_zero, Int.natAbs_zero, phaseErrorChar_zero, Int.natAbs_one, hn2, a,
    zetaParam_def, alphaParam_def]
  push_cast; ring

/-- Conjugate second central moment `E[conj(Ytilde_n)^2] = ζ`. -/
theorem integral_sq_conj_centeredElementChannel
    (N B : ℕ) {Omega_g Omega_h : ℝ} (hg : 0 < Omega_g) (hh : 0 < Omega_h) (n : Fin N) :
    ∫ ω, (starRingEnd ℂ (centeredElementChannel N B Omega_g Omega_h n ω)) ^ 2
        ∂channelMeasure N B Omega_g Omega_h =
      (zetaParam B Omega_g Omega_h : ℂ) := by
  have heq : (fun ω ↦ (starRingEnd ℂ (centeredElementChannel N B Omega_g Omega_h n ω)) ^ 2) =
      fun ω ↦ starRingEnd ℂ ((centeredElementChannel N B Omega_g Omega_h n ω) ^ 2) := by
    ext ω; simp [map_pow]
  rw [heq, integral_conj, integral_sq_centeredElementChannel N B hg hh n, Complex.conj_ofReal]

/-- `E[Ytilde_n^2 conj(Ytilde_n)] = t` (Proof of Lemma 1, eq. `(13)`). -/
theorem integral_sq_mul_conj_centeredElementChannel
    (N B : ℕ) {Omega_g Omega_h : ℝ} (hg : 0 < Omega_g) (hh : 0 < Omega_h) (n : Fin N) :
    ∫ ω, (centeredElementChannel N B Omega_g Omega_h n ω) ^ 2 *
        starRingEnd ℂ (centeredElementChannel N B Omega_g Omega_h n ω)
        ∂channelMeasure N B Omega_g Omega_h =
      (tParam B Omega_g Omega_h : ℂ) := by
  let a : ℂ := (alphaParam B Omega_g Omega_h : ℂ)
  let L : List (ℂ × ℕ × ℤ) :=
    [(1, 3, 1), (-a, 2, 2), (-(2 * a), 2, 0), (2 * a ^ 2, 1, 1), (a ^ 2, 1, -1), (-a ^ 3, 0, 0)]
  have hexp : ∀ ω, (centeredElementChannel N B Omega_g Omega_h n ω) ^ 2 *
        starRingEnd ℂ (centeredElementChannel N B Omega_g Omega_h n ω) =
      (L.map fun t ↦ t.1 * ((doubleRayleighAmp N n ω : ℂ) ^ t.2.1 *
        Complex.exp (Complex.I * (t.2.2 : ℂ) * (phaseError N n ω : ℂ)))).sum := by
    intro ω
    rw [centeredElementChannel_apply, map_sub, Complex.conj_ofReal, conj_elementChannel,
      elementChannel_apply]
    set Xc : ℂ := (doubleRayleighAmp N n ω : ℂ)
    set e1 : ℂ := Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (phaseError N n ω : ℂ))
    set em1 : ℂ := Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * (phaseError N n ω : ℂ))
    have he0 : e1 * em1 = 1 := by dsimp only [e1, em1]; rw [exp_int_mul_I_mul_exp]; simp
    have hsq : e1 ^ 2 = Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * (phaseError N n ω : ℂ)) := by
      rw [sq]; exact exp_int_mul_I_mul_exp 1 1 (phaseError N n ω)
    have he1 : Complex.exp (Complex.I * (phaseError N n ω : ℂ)) = e1 := by simp [e1]
    simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, he1,
      pow_zero, pow_one, one_mul, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ← hsq]
    change (Xc * e1 - a) ^ 2 * (Xc * em1 - a) = _
    calc (Xc * e1 - a) ^ 2 * (Xc * em1 - a)
        = Xc ^ 3 * e1 * (e1 * em1) - a * Xc ^ 2 * e1 ^ 2 - 2 * a * Xc ^ 2 * (e1 * em1) +
            2 * a ^ 2 * Xc * e1 + a ^ 2 * Xc * em1 - a ^ 3 := by ring
      _ = _ := by rw [he0]; simp [e1, em1]; ring
  simp_rw [hexp]
  rw [integral_list_mixTerm N B hg hh n L]
  have hn2 : (2 : ℤ).natAbs = 2 := rfl
  simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    doubleRayleighMoment_zero, Int.natAbs_zero, phaseErrorChar_zero, Int.natAbs_one,
    Int.natAbs_neg, hn2, a, tParam_def, alphaParam_def]
  push_cast; ring

/-- `E[|Ytilde_n|^4] = u` (Proof of Lemma 1, eq. `(13)`). -/
theorem integral_norm_pow_four_centeredElementChannel
    (N B : ℕ) {Omega_g Omega_h : ℝ} (hg : 0 < Omega_g) (hh : 0 < Omega_h) (n : Fin N) :
    ∫ ω, ‖centeredElementChannel N B Omega_g Omega_h n ω‖ ^ 4
        ∂channelMeasure N B Omega_g Omega_h =
      uParam B Omega_g Omega_h := by
  refine integral_real_of_integral_ofReal_eq ?_
  let a : ℂ := (alphaParam B Omega_g Omega_h : ℂ)
  let L : List (ℂ × ℕ × ℤ) :=
    [(1, 4, 0), (-(2 * a), 3, 1), (-(2 * a), 3, -1), (a ^ 2, 2, 2), (a ^ 2, 2, -2),
      (4 * a ^ 2, 2, 0), (-(2 * a ^ 3), 1, 1), (-(2 * a ^ 3), 1, -1), (a ^ 4, 0, 0)]
  have hexp : ∀ ω, ((‖centeredElementChannel N B Omega_g Omega_h n ω‖ ^ 4 : ℝ) : ℂ) =
      (L.map fun t ↦ t.1 * ((doubleRayleighAmp N n ω : ℂ) ^ t.2.1 *
        Complex.exp (Complex.I * (t.2.2 : ℂ) * (phaseError N n ω : ℂ)))).sum := by
    intro ω
    have hnorm4 : ((‖centeredElementChannel N B Omega_g Omega_h n ω‖ ^ 4 : ℝ) : ℂ) =
        (centeredElementChannel N B Omega_g Omega_h n ω *
          starRingEnd ℂ (centeredElementChannel N B Omega_g Omega_h n ω)) ^ 2 := by
      have hsq : ((‖centeredElementChannel N B Omega_g Omega_h n ω‖ ^ 2 : ℝ) : ℂ) =
          centeredElementChannel N B Omega_g Omega_h n ω *
            starRingEnd ℂ (centeredElementChannel N B Omega_g Omega_h n ω) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
      rw [← hsq]; push_cast; ring
    rw [hnorm4, centeredElementChannel_apply, map_sub, Complex.conj_ofReal, conj_elementChannel,
      elementChannel_apply]
    set Xc : ℂ := (doubleRayleighAmp N n ω : ℂ)
    set e1 : ℂ := Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (phaseError N n ω : ℂ))
    set em1 : ℂ := Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * (phaseError N n ω : ℂ))
    have he0 : e1 * em1 = 1 := by dsimp only [e1, em1]; rw [exp_int_mul_I_mul_exp]; simp
    have hsq : e1 ^ 2 = Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * (phaseError N n ω : ℂ)) := by
      rw [sq]; exact exp_int_mul_I_mul_exp 1 1 (phaseError N n ω)
    have hmsq : em1 ^ 2 =
        Complex.exp (Complex.I * ((-2 : ℤ) : ℂ) * (phaseError N n ω : ℂ)) := by
      rw [sq]; exact exp_int_mul_I_mul_exp (-1) (-1) (phaseError N n ω)
    have he1 : Complex.exp (Complex.I * (phaseError N n ω : ℂ)) = e1 := by simp [e1]
    simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, he1,
      pow_zero, pow_one, one_mul, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      ← hsq, ← hmsq]
    change ((Xc * e1 - a) * (Xc * em1 - a)) ^ 2 = _
    calc ((Xc * e1 - a) * (Xc * em1 - a)) ^ 2
        = (Xc ^ 2 * (e1 * em1) - a * Xc * e1 - a * Xc * em1 + a ^ 2) ^ 2 := by ring
      _ = (Xc ^ 2 - a * Xc * e1 - a * Xc * em1 + a ^ 2) ^ 2 := by rw [he0, mul_one]
      _ = Xc ^ 4 - 2 * a * Xc ^ 3 * e1 - 2 * a * Xc ^ 3 * em1 + a ^ 2 * Xc ^ 2 * e1 ^ 2 +
            a ^ 2 * Xc ^ 2 * em1 ^ 2 + 2 * a ^ 2 * Xc ^ 2 * (e1 * em1) + 2 * a ^ 2 * Xc ^ 2 -
            2 * a ^ 3 * Xc * e1 - 2 * a ^ 3 * Xc * em1 + a ^ 4 := by ring
      _ = _ := by rw [he0]; simp [e1, em1]; ring
  simp_rw [hexp]
  rw [integral_list_mixTerm N B hg hh n L]
  have hn2 : (2 : ℤ).natAbs = 2 := rfl
  have hnm2 : (-2 : ℤ).natAbs = 2 := rfl
  simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    doubleRayleighMoment_zero, Int.natAbs_zero, phaseErrorChar_zero, Int.natAbs_one,
    Int.natAbs_neg, hn2, hnm2, a, uParam_def, alphaParam_def]
  push_cast; ring

end Papers.arxiv_2609_14037

end
