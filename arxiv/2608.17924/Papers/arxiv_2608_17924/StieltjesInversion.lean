module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Abreu, Chahana Nagesh, "From
   complex-step differentiation to a general reconstruction framework", arXiv:2608.17924,
   https://arxiv.org/abs/2608.17924. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2608_17924.UpperHalfPlanePoisson
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Density

/-!
# Stieltjes Transform, Poisson Regularization, and Stieltjes Inversion
Formalization of `CS_Stieltjes_V0.tex` (`arXiv:2608.17924`),
Section 5.1 (`eq.Stieltjes_Transform`, `eq.Stieltjes_Inverse_Formula`).

## Main declarations
* `stieltjesTransform`, `stieltjesTransform_eq_integral`, `continuous_stieltjesKernel`,
  `continuous_stieltjesKernel_re`, `continuous_stieltjesKernel_im`, `integrable_stieltjesKernel`,
  `integrable_stieltjesKernel_re`, `integrable_stieltjesKernel_im`,
  `analyticOnNhd_stieltjesTransform`, `differentiableOn_stieltjesTransform`,
  `stieltjesTransform_conj`, `im_stieltjesTransform_pos`, `im_stieltjesTransform_withDensity`,
  `re_stieltjesTransform_withDensity`
* `measurePoissonDensity`, `poissonRegularizedMeasure`, `measurePoissonDensity_nonneg`,
  `im_stieltjesTransform_eq_pi_mul_measurePoissonDensity`, `integrable_measurePoissonDensity`,
  `integral_measurePoissonDensity`, `isFiniteMeasure_poissonRegularizedMeasure`,
  `isProbabilityMeasure_poissonRegularizedMeasure`, `setIntegral_measurePoissonDensity`,
  `rnDeriv_poissonRegularizedMeasure`, `toReal_rnDeriv_poissonRegularizedMeasure`
* `stieltjesTransform_jump_div_two_I`, `tendsto_stieltjesInversion_general`,
  `tendsto_stieltjesInversion_jump_general`, `measureReal_Ioc_eq_Ioo_of_no_atoms`,
  `measureReal_Icc_eq_Ioo_of_no_atoms`, `measureReal_poissonRegularizedMeasure_Ioc`,
  `tendsto_stieltjesInversion_of_no_atoms`, `tendsto_stieltjesInversion_jump_of_no_atoms`,
  `tendsto_poissonRegularizedMeasure_Ioc_of_no_atoms`, `ext_of_im_stieltjesTransform`,
  `ext_of_stieltjesTransform`

## Source correspondence
* Definition 5.1, `\label{eq.Stieltjes_Transform}` (`CS_Stieltjes_V0.tex:989-1000`):
  `stieltjesTransform`, `stieltjesTransform_eq_integral`, `analyticOnNhd_stieltjesTransform`,
  `stieltjesTransform_conj`, `im_stieltjesTransform_pos`,
  `stieltjesTransform_withDensity_eq_uhpHolomorphicReconstruction`.
* Definition 5.2, `\label{eq.Stieltjes_Inverse_Formula}` and Poisson regularization
  (`CS_Stieltjes_V0.tex:1003-1028`): `measurePoissonDensity`, `poissonRegularizedMeasure`,
  `im_stieltjesTransform_eq_pi_mul_measurePoissonDensity`,
  `measurePoissonDensity_eq_inv_pi_mul_im_stieltjesTransform`,
  `toReal_rnDeriv_poissonRegularizedMeasure`, `stieltjesTransform_jump_div_two_I`,
  `tendsto_stieltjesInversion_general`, `tendsto_stieltjesInversion_of_no_atoms`,
  `tendsto_stieltjesInversion_jump_of_no_atoms`, `ext_of_stieltjesTransform`.

-/

public section

noncomputable section

namespace Papers.arxiv_2608_17924

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal

section StieltjesTransform
/-- The Stieltjes transform `S_μ(z) = ∫ (t - z)⁻¹ dμ(t)` of a measure `μ` on `ℝ`, defined via
Mathlib's canonical `MeasureTheory.resolventTransform`. -/
def stieltjesTransform (μ : Measure ℝ) (z : ℂ) : ℂ :=
  MeasureTheory.resolventTransform μ z
/-- Definitional bridge between `stieltjesTransform` and `MeasureTheory.resolventTransform`. -/
theorem stieltjesTransform_def (μ : Measure ℝ) (z : ℂ) :
    stieltjesTransform μ z = MeasureTheory.resolventTransform μ z := by rfl

private lemma resolvent_real_eq_inv_sub (z : ℂ) (t : ℝ) :
    resolvent z t = ((t : ℂ) - z)⁻¹ := by
  simp [resolvent, Ring.inverse_eq_inv']
/-- The Stieltjes transform of the zero measure vanishes identically. -/
@[simp] theorem stieltjesTransform_zero_measure (z : ℂ) :
    stieltjesTransform (0 : Measure ℝ) z = 0 := by
  simp [stieltjesTransform_def]
/-- The Stieltjes transform of a Dirac point mass `δ_t` is `(t - z)⁻¹`. -/
@[simp] theorem stieltjesTransform_dirac (t : ℝ) (z : ℂ) :
    stieltjesTransform (Measure.dirac t) z = ((t : ℂ) - z)⁻¹ := by
  rw [stieltjesTransform_def, resolventTransform_dirac, resolvent_real_eq_inv_sub]
/-- Explicit integral formula `S_μ(z) = ∫ t, ((t : ℂ) - z)⁻¹ ∂μ`. -/
theorem stieltjesTransform_eq_integral (μ : Measure ℝ) (z : ℂ) :
    stieltjesTransform μ z = ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂μ := by
  rw [stieltjesTransform_def, resolventTransform_apply]
  exact integral_congr_ae (ae_of_all _ (resolvent_real_eq_inv_sub z))

private lemma sub_ne_zero_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) (t : ℝ) :
    (t : ℂ) - z ≠ 0 :=
  fun h ↦ hz (by simpa using congrArg Complex.im h)
/-- For `z ∈ ℂ \ ℝ`, the Stieltjes kernel `t ↦ ((t : ℂ) - z)⁻¹` is continuous on `ℝ`. -/
theorem continuous_stieltjesKernel {z : ℂ} (hz : z.im ≠ 0) :
    Continuous (fun t : ℝ ↦ ((t : ℂ) - z)⁻¹) :=
  (Complex.continuous_ofReal.sub continuous_const).inv₀ (sub_ne_zero_of_im_ne_zero hz)
/-- For `z ∈ ℂ \ ℝ`, the real part `t ↦ (((t : ℂ) - z)⁻¹).re` is continuous on `ℝ`. -/
theorem continuous_stieltjesKernel_re {z : ℂ} (hz : z.im ≠ 0) :
    Continuous (fun t : ℝ ↦ (((t : ℂ) - z)⁻¹).re) :=
  Complex.continuous_re.comp (continuous_stieltjesKernel hz)
/-- For `z ∈ ℂ \ ℝ`, the imaginary part `t ↦ (((t : ℂ) - z)⁻¹).im` is continuous on `ℝ`. -/
theorem continuous_stieltjesKernel_im {z : ℂ} (hz : z.im ≠ 0) :
    Continuous (fun t : ℝ ↦ (((t : ℂ) - z)⁻¹).im) :=
  Complex.continuous_im.comp (continuous_stieltjesKernel hz)

/-- For `z ∈ ℂ \ ℝ` and any finite measure `μ` on `ℝ`, `t ↦ ((t : ℂ) - z)⁻¹` is `μ`-integrable. -/
theorem integrable_stieltjesKernel {μ : Measure ℝ} [IsFiniteMeasure μ] {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun t : ℝ ↦ ((t : ℂ) - z)⁻¹) μ :=
  (MeasureTheory.integrable_resolvent_of_im_ne_zero (μ := μ) hz).congr
    (ae_of_all _ (resolvent_real_eq_inv_sub z))
/-- For `z ∈ ℂ \ ℝ` and finite `μ`, the real part `t ↦ (((t : ℂ) - z)⁻¹).re` is `μ`-integrable. -/
theorem integrable_stieltjesKernel_re {μ : Measure ℝ} [IsFiniteMeasure μ] {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun t : ℝ ↦ (((t : ℂ) - z)⁻¹).re) μ :=
  (integrable_stieltjesKernel hz).re
/-- For `z ∈ ℂ \ ℝ` and finite `μ`, the imaginary part `t ↦ (((t : ℂ) - z)⁻¹).im` is
`μ`-integrable. -/
theorem integrable_stieltjesKernel_im {μ : Measure ℝ} [IsFiniteMeasure μ] {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun t : ℝ ↦ (((t : ℂ) - z)⁻¹).im) μ :=
  (integrable_stieltjesKernel hz).im

/-- Real part of `stieltjesTransform μ z` for `z ∈ ℂ \ ℝ` and finite `μ`. -/
theorem re_stieltjesTransform {μ : Measure ℝ} [IsFiniteMeasure μ] {z : ℂ} (hz : z.im ≠ 0) :
    (stieltjesTransform μ z).re =
      ∫ t : ℝ, (t - z.re) / ((t - z.re) ^ 2 + z.im ^ 2) ∂μ := by
  rw [stieltjesTransform_eq_integral]
  have hre := (integral_re (integrable_stieltjesKernel (μ := μ) hz)).symm
  rw [RCLike.re_eq_complex_re] at hre
  rw [hre]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp [Complex.inv_re, Complex.normSq_apply, sq]
/-- Imaginary part of `stieltjesTransform μ z` for finite `μ`. -/
theorem im_stieltjesTransform {μ : Measure ℝ} [IsFiniteMeasure μ] (z : ℂ) :
    (stieltjesTransform μ z).im =
      ∫ t : ℝ, z.im / ((t - z.re) ^ 2 + z.im ^ 2) ∂μ := by
  rw [stieltjesTransform_def, MeasureTheory.im_resolventTransform]
/-- Uniform bound `‖S_μ(z)‖ ≤ |Im z|⁻¹ * μ(ℝ)` away from the real axis. -/
theorem norm_stieltjesTransform_le {μ : Measure ℝ} [IsFiniteMeasure μ] {z : ℂ} (hz : z.im ≠ 0) :
    ‖stieltjesTransform μ z‖ ≤ |z.im|⁻¹ * μ.real Set.univ := by
  rw [stieltjesTransform_def]
  exact MeasureTheory.norm_resolventTransform_le hz

private lemma notMem_support_image_of_im_ne_zero (μ : Measure ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    z ∉ algebraMap ℝ ℂ '' μ.support := by
  rintro ⟨t, _, rfl⟩
  exact hz (by simp)
/-- Complex derivative `S_μ'(z) = ∫ ((t : ℂ) - z)⁻² dμ(t)` for `z ∈ ℂ \ ℝ` and finite `μ`. -/
theorem hasDerivAt_stieltjesTransform {μ : Measure ℝ} [IsFiniteMeasure μ] {z : ℂ} (hz : z.im ≠ 0) :
    HasDerivAt (stieltjesTransform μ) (∫ t : ℝ, ((t : ℂ) - z)⁻¹ ^ 2 ∂μ) z := by
  rw [show stieltjesTransform μ = MeasureTheory.resolventTransform μ from
    funext (stieltjesTransform_def μ)]
  simp_rw [← resolvent_real_eq_inv_sub z]
  exact MeasureTheory.hasDerivAt_resolventTransform z (notMem_support_image_of_im_ne_zero μ hz)
/-- Holomorphicity (`DifferentiableOn ℂ`) of `stieltjesTransform μ` on `ℂ \ ℝ`. -/
theorem differentiableOn_stieltjesTransform {μ : Measure ℝ} [IsFiniteMeasure μ] :
    DifferentiableOn ℂ (stieltjesTransform μ) {z : ℂ | z.im ≠ 0} :=
  fun _ hz ↦ (hasDerivAt_stieltjesTransform hz).differentiableAt.differentiableWithinAt
/-- Analyticity (`AnalyticOnNhd ℂ`) of `stieltjesTransform μ` on `ℂ \ ℝ`. -/
theorem analyticOnNhd_stieltjesTransform {μ : Measure ℝ} [IsFiniteMeasure μ] :
    AnalyticOnNhd ℂ (stieltjesTransform μ) {z : ℂ | z.im ≠ 0} :=
  differentiableOn_stieltjesTransform.analyticOnNhd (isOpen_ne.preimage Complex.continuous_im)
/-- Holomorphicity of `stieltjesTransform μ` on `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem differentiableOn_stieltjesTransform_upperHalfPlane {μ : Measure ℝ} [IsFiniteMeasure μ] :
    DifferentiableOn ℂ (stieltjesTransform μ) UpperHalfPlane.upperHalfPlaneSet :=
  differentiableOn_stieltjesTransform.mono fun _ hz ↦ ne_of_gt hz
/-- Analyticity of `stieltjesTransform μ` on `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem analyticOnNhd_stieltjesTransform_upperHalfPlane {μ : Measure ℝ} [IsFiniteMeasure μ] :
    AnalyticOnNhd ℂ (stieltjesTransform μ) UpperHalfPlane.upperHalfPlaneSet :=
  differentiableOn_stieltjesTransform_upperHalfPlane.analyticOnNhd
    UpperHalfPlane.isOpen_upperHalfPlaneSet

/-- Schwarz reflection symmetry `S_μ(conj z) = conj (S_μ(z))`. -/
@[simp] theorem stieltjesTransform_conj (μ : Measure ℝ) (z : ℂ) :
    stieltjesTransform μ (conj z) = conj (stieltjesTransform μ z) := by
  rw [stieltjesTransform_def, stieltjesTransform_def, Measure.resolventTransform_conj]
/-- Nonnegativity of `Im S_μ(z)` on the closed upper half-plane `{z | 0 ≤ z.im}` for finite `μ`. -/
theorem im_stieltjesTransform_nonneg {μ : Measure ℝ} [IsFiniteMeasure μ] {z : ℂ} (hz : 0 ≤ z.im) :
    0 ≤ (stieltjesTransform μ z).im := by
  rw [im_stieltjesTransform]
  exact integral_nonneg fun t ↦ div_nonneg hz (by positivity)
/-- Herglotz strict positivity `0 < Im S_μ(z)` on `{z | 0 < z.im}` for nonzero finite `μ`. -/
theorem im_stieltjesTransform_pos {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {z : ℂ} (hz : 0 < z.im) :
    0 < (stieltjesTransform μ z).im := by
  rw [stieltjesTransform_def]
  exact MeasureTheory.im_resolventTransform_pos hμ hz

/-- Bridge to upper half-plane holomorphic reconstruction: for nonnegative `u₀ ∈ L¹(ℝ)` and
`Im z > 0`, the Stieltjes transform of `u₀(t) dt` equals `π i F(z)` where
`F = uhpHolomorphicReconstruction u₀`. -/
theorem stieltjesTransform_withDensity_eq_uhpHolomorphicReconstruction {u₀ : ℝ → ℝ}
    (hu₀ : Integrable u₀ volume) (hu₀_nn : 0 ≤ᵐ[volume] u₀)
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    stieltjesTransform (volume.withDensity (fun t ↦ ENNReal.ofReal (u₀ t))) z =
      (Real.pi : ℂ) * Complex.I * uhpHolomorphicReconstruction u₀ z := by
  rw [stieltjesTransform_eq_integral,
    TauCeti.Probability.integral_withDensity_ofReal hu₀.aemeasurable hu₀_nn,
    uhpHolomorphicReconstruction_eq_integral hu₀ hz, ← mul_assoc,
    show (Real.pi : ℂ) * Complex.I * (Complex.I / (Real.pi : ℂ)) = -1 by
      field_simp [Real.pi_ne_zero]; simp,
    neg_one_mul, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [Complex.real_smul, show (t : ℂ) - z = -(z - (t : ℂ)) by ring, inv_neg]
  ring
/-- For nonnegative `u₀ ∈ L¹(ℝ)` and `ε > 0`, `Im S_{u₀ dt}(x + iε) = π U(x, ε)` where
`U = uhpPoissonIntegral u₀`. -/
theorem im_stieltjesTransform_withDensity {u₀ : ℝ → ℝ} (hu₀ : Integrable u₀ volume)
    (hu₀_nn : 0 ≤ᵐ[volume] u₀) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (stieltjesTransform (volume.withDensity (fun t ↦ ENNReal.ofReal (u₀ t)))
      ((x : ℂ) + (ε : ℂ) * Complex.I)).im = Real.pi * uhpPoissonIntegral u₀ x ε := by
  have hz : (x : ℂ) + (ε : ℂ) * Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet := by simpa using hε
  rw [stieltjesTransform_withDensity_eq_uhpHolomorphicReconstruction hu₀ hu₀_nn hz]
  simp
/-- For nonnegative `u₀ ∈ L¹(ℝ)` and `ε > 0`, `Re S_{u₀ dt}(x + iε) = -π V(x, ε)` where
`V = uhpConjPoissonIntegral u₀`. -/
theorem re_stieltjesTransform_withDensity {u₀ : ℝ → ℝ} (hu₀ : Integrable u₀ volume)
    (hu₀_nn : 0 ≤ᵐ[volume] u₀) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (stieltjesTransform (volume.withDensity (fun t ↦ ENNReal.ofReal (u₀ t)))
      ((x : ℂ) + (ε : ℂ) * Complex.I)).re = -Real.pi * uhpConjPoissonIntegral u₀ x ε := by
  have hz : (x : ℂ) + (ε : ℂ) * Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet := by simpa using hε
  rw [stieltjesTransform_withDensity_eq_uhpHolomorphicReconstruction hu₀ hu₀_nn hz]
  simp [neg_mul]
end StieltjesTransform

section PoissonRegularization
/-- Poisson regularization density `(dμ_ε / dx)(x) = ∫ P_ε(x - t) dμ(t)` of a measure `μ` on `ℝ`. -/
def measurePoissonDensity (μ : Measure ℝ) (ε x : ℝ) : ℝ :=
  ∫ t : ℝ, uhpPoissonKernel ε (x - t) ∂μ
/-- Definitional formula for `measurePoissonDensity`. -/
theorem measurePoissonDensity_def (μ : Measure ℝ) (ε x : ℝ) :
    measurePoissonDensity μ ε x = ∫ t : ℝ, uhpPoissonKernel ε (x - t) ∂μ := by rfl
/-- Poisson-regularized measure `μ_ε` on `ℝ` with Lebesgue density `measurePoissonDensity μ ε`. -/
def poissonRegularizedMeasure (μ : Measure ℝ) (ε : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (measurePoissonDensity μ ε x))
/-- Definitional formula for `poissonRegularizedMeasure`. -/
theorem poissonRegularizedMeasure_def (μ : Measure ℝ) (ε : ℝ) :
    poissonRegularizedMeasure μ ε =
      volume.withDensity (fun x ↦ ENNReal.ofReal (measurePoissonDensity μ ε x)) := by rfl

/-- For finite `μ` and `ε > 0`, `Im S_μ(x + iε) = π (dμ_ε / dx)(x)` where
`dμ_ε / dx = measurePoissonDensity μ ε`. -/
theorem im_stieltjesTransform_eq_pi_mul_measurePoissonDensity {μ : Measure ℝ} [IsFiniteMeasure μ]
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    (stieltjesTransform μ ((x : ℂ) + (ε : ℂ) * Complex.I)).im =
      Real.pi * measurePoissonDensity μ ε x := by
  have hz : ((x : ℂ) + (ε : ℂ) * Complex.I).im ≠ 0 := by simpa using hε.ne'
  have him := (integral_im (integrable_stieltjesKernel (μ := μ) hz)).symm
  rw [RCLike.im_eq_complex_im] at him
  rw [stieltjesTransform_eq_integral, him, measurePoissonDensity_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp only [Complex.inv_im, Complex.normSq_apply, sq, Complex.sub_re, Complex.ofReal_re,
    Complex.add_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
    mul_one, sub_zero, add_zero, Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add,
    zero_sub, neg_neg, uhpPoissonKernel_eq_div]
  have hden : (t - x) * (t - x) + -ε * -ε = (x - t) * (x - t) + ε * ε := by ring
  rw [hden]
  field_simp [Real.pi_ne_zero]

/-- Normalized Poisson-regularization identity `π⁻¹ Im S_μ(x + iε) = (dμ_ε / dx)(x)` for finite
`μ` and `ε > 0`. -/
theorem measurePoissonDensity_eq_inv_pi_mul_im_stieltjesTransform {μ : Measure ℝ}
    [IsFiniteMeasure μ] {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    Real.pi⁻¹ * (stieltjesTransform μ ((x : ℂ) + (ε : ℂ) * Complex.I)).im =
      measurePoissonDensity μ ε x := by
  rw [im_stieltjesTransform_eq_pi_mul_measurePoissonDensity hε x,
    inv_mul_cancel_left₀ Real.pi_ne_zero]

/-- Nonnegativity of `measurePoissonDensity μ ε` for `ε ≥ 0`. -/
theorem measurePoissonDensity_nonneg (μ : Measure ℝ) {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) :
    0 ≤ measurePoissonDensity μ ε x := by
  rw [measurePoissonDensity_def]
  exact integral_nonneg fun t ↦ uhpPoissonKernel_nonneg hε (x - t)

/-- Continuity of `x ↦ measurePoissonDensity μ ε x` for finite `μ` and `ε > 0`. -/
theorem continuous_measurePoissonDensity {μ : Measure ℝ} [IsFiniteMeasure μ] {ε : ℝ}
    (hε : 0 < ε) :
    Continuous (measurePoissonDensity μ ε) := by
  have hline : Continuous (fun x : ℝ ↦ (x : ℂ) + (ε : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have hS : Continuous (fun x : ℝ ↦ stieltjesTransform μ ((x : ℂ) + (ε : ℂ) * Complex.I)) :=
    differentiableOn_stieltjesTransform.continuousOn.comp_continuous hline fun x ↦ by
      simpa using hε.ne'
  have him : Continuous (fun x : ℝ ↦
      Real.pi⁻¹ * (stieltjesTransform μ ((x : ℂ) + (ε : ℂ) * Complex.I)).im) :=
    continuous_const.mul (Complex.continuous_im.comp hS)
  exact him.congr (measurePoissonDensity_eq_inv_pi_mul_im_stieltjesTransform hε)

private lemma integrable_poissonKernel_sub_prod {μ : Measure ℝ} [IsFiniteMeasure μ]
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun p : ℝ × ℝ ↦ uhpPoissonKernel ε (p.1 - p.2)) (volume.prod μ) := by
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ uhpPoissonKernel ε (p.1 - p.2)) (volume.prod μ) :=
    ((continuous_uhpPoissonKernel hε.ne').comp
      (continuous_fst.sub continuous_snd)).aestronglyMeasurable
  rw [integrable_prod_iff' hmeas]
  refine ⟨ae_of_all _ fun t ↦ (integrable_uhpPoissonKernel hε).comp_sub_right t, ?_⟩
  have hnorm : (fun t : ℝ ↦ ∫ x : ℝ, ‖uhpPoissonKernel ε (x - t)‖) = fun _ ↦ (1 : ℝ) := by
    ext t
    simp_rw [Real.norm_of_nonneg (uhpPoissonKernel_nonneg hε.le _)]
    rw [integral_sub_right_eq_self (uhpPoissonKernel ε) t, integral_uhpPoissonKernel hε]
  rw [hnorm]
  exact integrable_const 1

/-- For finite `μ` and `ε > 0`, `measurePoissonDensity μ ε` is Lebesgue-integrable on `ℝ`. -/
theorem integrable_measurePoissonDensity {μ : Measure ℝ} [IsFiniteMeasure μ] {ε : ℝ}
    (hε : 0 < ε) :
    Integrable (measurePoissonDensity μ ε) volume :=
  (integrable_poissonKernel_sub_prod (μ := μ) hε).integral_prod_left

/-- Total mass conservation `∫ x, measurePoissonDensity μ ε x = μ.real Set.univ` for `ε > 0`. -/
theorem integral_measurePoissonDensity {μ : Measure ℝ} [IsFiniteMeasure μ] {ε : ℝ}
    (hε : 0 < ε) :
    ∫ x : ℝ, measurePoissonDensity μ ε x = μ.real Set.univ := by
  simp only [measurePoissonDensity_def]
  rw [integral_integral_swap (integrable_poissonKernel_sub_prod (μ := μ) hε)]
  simp_rw [integral_sub_right_eq_self (uhpPoissonKernel ε), integral_uhpPoissonKernel hε,
    integral_const, smul_eq_mul, mul_one]

/-- For finite `μ` and `ε > 0`, the regularized measure `poissonRegularizedMeasure μ ε`
is finite. -/
theorem isFiniteMeasure_poissonRegularizedMeasure {μ : Measure ℝ} [IsFiniteMeasure μ] {ε : ℝ}
    (hε : 0 < ε) :
    IsFiniteMeasure (poissonRegularizedMeasure μ ε) :=
  isFiniteMeasure_withDensity_ofReal (integrable_measurePoissonDensity hε).2

/-- For any measurable set `s ⊆ ℝ` and `ε > 0`, `(poissonRegularizedMeasure μ ε).real s` equals
the Lebesgue set integral `∫ x in s, measurePoissonDensity μ ε x`. -/
theorem setIntegral_measurePoissonDensity {μ : Measure ℝ} [IsFiniteMeasure μ] {ε : ℝ}
    (hε : 0 < ε) {s : Set ℝ} (hs : MeasurableSet s) :
    (poissonRegularizedMeasure μ ε).real s = ∫ x in s, measurePoissonDensity μ ε x := by
  rw [poissonRegularizedMeasure_def, measureReal_def, withDensity_apply _ hs,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (measurePoissonDensity_nonneg μ hε.le))
      (continuous_measurePoissonDensity hε).aestronglyMeasurable.restrict]

/-- Total real mass `(poissonRegularizedMeasure μ ε).real Set.univ = μ.real Set.univ` (`ε > 0`). -/
theorem measureReal_poissonRegularizedMeasure_univ {μ : Measure ℝ} [IsFiniteMeasure μ] {ε : ℝ}
    (hε : 0 < ε) :
    (poissonRegularizedMeasure μ ε).real Set.univ = μ.real Set.univ := by
  rw [setIntegral_measurePoissonDensity hε MeasurableSet.univ, Measure.restrict_univ,
    integral_measurePoissonDensity hε]

/-- When `μ` is a probability measure and `ε > 0`, `poissonRegularizedMeasure μ ε` is also a
probability measure. -/
theorem isProbabilityMeasure_poissonRegularizedMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ε : ℝ} (hε : 0 < ε) :
    IsProbabilityMeasure (poissonRegularizedMeasure μ ε) :=
  isProbabilityMeasure_iff_real.mpr
    (by rw [measureReal_poissonRegularizedMeasure_univ hε]; simp [measureReal_def])

/-- `ℝ≥0∞`-valued Radon--Nikodym derivative of `poissonRegularizedMeasure μ ε` with respect to
Lebesgue measure (`ε > 0`). -/
theorem rnDeriv_poissonRegularizedMeasure {μ : Measure ℝ} [IsFiniteMeasure μ] {ε : ℝ}
    (hε : 0 < ε) :
    (poissonRegularizedMeasure μ ε).rnDeriv volume =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (measurePoissonDensity μ ε x) :=
  Measure.rnDeriv_withDensity volume (continuous_measurePoissonDensity hε).measurable.ennreal_ofReal

/-- Real-valued Radon--Nikodym derivative
`((dμ_ε / dx).toReal) =ᵐ[volume] measurePoissonDensity μ ε` for finite `μ` and `ε > 0`. -/
theorem toReal_rnDeriv_poissonRegularizedMeasure {μ : Measure ℝ} [IsFiniteMeasure μ] {ε : ℝ}
    (hε : 0 < ε) :
    (fun x ↦ ((poissonRegularizedMeasure μ ε).rnDeriv volume x).toReal) =ᵐ[volume]
      measurePoissonDensity μ ε :=
  (rnDeriv_poissonRegularizedMeasure (μ := μ) hε).mono fun x hx ↦ by
    dsimp only at hx ⊢
    rw [hx, ENNReal.toReal_ofReal (measurePoissonDensity_nonneg μ hε.le x)]

end PoissonRegularization

section StieltjesInversion

/-- Complex jump identity across the real axis:
`(S_μ(x + iε) - S_μ(x - iε)) / (2i) = Im S_μ(x + iε)`. -/
theorem stieltjesTransform_jump_div_two_I (μ : Measure ℝ) (x ε : ℝ) :
    (stieltjesTransform μ ((x : ℂ) + (ε : ℂ) * Complex.I) -
        stieltjesTransform μ ((x : ℂ) - (ε : ℂ) * Complex.I)) / (2 * Complex.I) =
      (((stieltjesTransform μ ((x : ℂ) + (ε : ℂ) * Complex.I)).im : ℝ) : ℂ) := by
  have hconj : (x : ℂ) - (ε : ℂ) * Complex.I = conj ((x : ℂ) + (ε : ℂ) * Complex.I) := by
    simp [sub_eq_add_neg]
  rw [hconj, stieltjesTransform_conj]
  set w : ℂ := stieltjesTransform μ ((x : ℂ) + (ε : ℂ) * Complex.I)
  apply (div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)).mpr
  exact Complex.ext (by simp) (by simp; ring)

/-- General Stieltjes inversion formula with half-weight at atoms: for finite `μ` and `a < b`,
`π⁻¹ ∫_{a..b} Im S_μ(x + iε) dx → μ(a, b) + (μ{a} + μ{b}) / 2` as `ε → 0⁺`. -/
theorem tendsto_stieltjesInversion_general {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a < b) :
    Tendsto
      (fun ε : ℝ ↦ Real.pi⁻¹ *
        ∫ x in a..b, (stieltjesTransform μ ((x : ℂ) + (ε : ℂ) * Complex.I)).im)
      (𝓝[>] 0) (𝓝 (μ.real (Ioo a b) + (μ.real {a} + μ.real {b}) / 2)) := by
  simpa only [stieltjesTransform_def] using
    MeasureTheory.tendsto_intervalIntegral_im_resolventTransform (μ := μ) hab

/-- Complex-jump general Stieltjes inversion formula with half-weight at atoms (`a < b`). -/
theorem tendsto_stieltjesInversion_jump_general {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a < b) :
    Tendsto
      (fun ε : ℝ ↦ (Real.pi : ℂ)⁻¹ * ∫ x in a..b,
        (stieltjesTransform μ ((x : ℂ) + (ε : ℂ) * Complex.I) -
          stieltjesTransform μ ((x : ℂ) - (ε : ℂ) * Complex.I)) / (2 * Complex.I))
      (𝓝[>] 0) (𝓝 ((μ.real (Ioo a b) + (μ.real {a} + μ.real {b}) / 2 : ℝ) : ℂ)) := by
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_stieltjesInversion_general (μ := μ) hab)
  refine hc.congr fun ε ↦ ?_
  dsimp only [Function.comp_def]
  simp_rw [stieltjesTransform_jump_div_two_I, intervalIntegral.integral_of_le hab.le,
    integral_complex_ofReal]
  push_cast
  rfl

/-- When `b` is not an atom of `μ` (`μ {b} = 0`) and `a < b`,
`μ.real (Ioc a b) = μ.real (Ioo a b)`. -/
theorem measureReal_Ioc_eq_Ioo_of_no_atoms {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a < b) (hb : μ {b} = 0) :
    μ.real (Ioc a b) = μ.real (Ioo a b) := by
  rw [← Ioo_union_right hab, measureReal_union (by simp) (measurableSet_singleton b)]
  simp [measureReal_def, hb]

/-- When `a` and `b` are not atoms of `μ` and `a < b`, `μ.real (Icc a b) = μ.real (Ioo a b)`. -/
theorem measureReal_Icc_eq_Ioo_of_no_atoms {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a < b) (ha : μ {a} = 0) (hb : μ {b} = 0) :
    μ.real (Icc a b) = μ.real (Ioo a b) := by
  rw [← Ico_union_right hab.le, ← Ioo_union_left hab,
    measureReal_union (by simp [hab.ne']) (measurableSet_singleton b),
    measureReal_union (by simp) (measurableSet_singleton a)]
  simp [measureReal_def, ha, hb]

/-- For finite `μ` and `ε > 0`, `(poissonRegularizedMeasure μ ε).real (Ioc a b)` equals
`π⁻¹ ∫_{x ∈ Ioo a b} Im S_μ(x + iε) dx`. -/
theorem measureReal_poissonRegularizedMeasure_Ioc {μ : Measure ℝ} [IsFiniteMeasure μ]
    (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (poissonRegularizedMeasure μ ε).real (Ioc a b) =
      Real.pi⁻¹ * ∫ x in Ioo a b, (stieltjesTransform μ ((x : ℂ) + (ε : ℂ) * Complex.I)).im := by
  rw [setIntegral_measurePoissonDensity hε measurableSet_Ioc, integral_Ioc_eq_integral_Ioo]
  simp_rw [← measurePoissonDensity_eq_inv_pi_mul_im_stieltjesTransform hε]
  rw [integral_const_mul]

/-- Stieltjes inversion formula in imaginary-part form: when `a < b` and neither `a` nor `b` is an
atom of `μ`, `π⁻¹ ∫_{Ioo a b} Im S_μ(x + iε) dx → μ((a, b])` as `ε → 0⁺`. -/
theorem tendsto_stieltjesInversion_of_no_atoms {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a < b) (ha : μ {a} = 0) (hb : μ {b} = 0) :
    Tendsto
      (fun ε : ℝ ↦ Real.pi⁻¹ *
        ∫ x in Ioo a b, (stieltjesTransform μ ((x : ℂ) + (ε : ℂ) * Complex.I)).im)
      (𝓝[>] 0) (𝓝 (μ.real (Ioc a b))) := by
  have hgen := tendsto_stieltjesInversion_general (μ := μ) hab
  have ha0 : μ.real {a} = 0 := by simp [measureReal_def, ha]
  have hb0 : μ.real {b} = 0 := by simp [measureReal_def, hb]
  rw [ha0, hb0, add_zero, zero_div, add_zero, ← measureReal_Ioc_eq_Ioo_of_no_atoms hab hb] at hgen
  refine hgen.congr fun ε ↦ ?_
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]

/-- Stieltjes inversion formula in complex-jump form: when `a < b` and neither `a` nor `b` is an
atom of `μ`, `π⁻¹ ∫_{Ioo a b} (S_μ(x + iε) - S_μ(x - iε)) / (2i) dx → μ((a, b])` as `ε → 0⁺`. -/
theorem tendsto_stieltjesInversion_jump_of_no_atoms {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a < b) (ha : μ {a} = 0) (hb : μ {b} = 0) :
    Tendsto
      (fun ε : ℝ ↦ (Real.pi : ℂ)⁻¹ * ∫ x in Ioo a b,
        (stieltjesTransform μ ((x : ℂ) + (ε : ℂ) * Complex.I) -
          stieltjesTransform μ ((x : ℂ) - (ε : ℂ) * Complex.I)) / (2 * Complex.I))
      (𝓝[>] 0) (𝓝 (μ.real (Ioc a b) : ℂ)) := by
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_stieltjesInversion_of_no_atoms hab ha hb)
  refine hc.congr fun ε ↦ ?_
  dsimp only [Function.comp_def]
  simp_rw [stieltjesTransform_jump_div_two_I, integral_complex_ofReal]
  push_cast
  rfl

/-- Weak convergence on atom-free intervals `(a, b]`: for finite `μ`, `a < b`, `μ {a} = 0`, and
`μ {b} = 0`, `(poissonRegularizedMeasure μ ε).real (Ioc a b) → μ.real (Ioc a b)` as `ε → 0⁺`. -/
theorem tendsto_poissonRegularizedMeasure_Ioc_of_no_atoms {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a < b) (ha : μ {a} = 0) (hb : μ {b} = 0) :
    Tendsto (fun ε : ℝ ↦ (poissonRegularizedMeasure μ ε).real (Ioc a b))
      (𝓝[>] 0) (𝓝 (μ.real (Ioc a b))) :=
  (tendsto_stieltjesInversion_of_no_atoms hab ha hb).congr'
    (eventually_of_mem self_mem_nhdsWithin fun _ hε ↦
      (measureReal_poissonRegularizedMeasure_Ioc a b hε).symm)

/-- Uniqueness of finite measures on `ℝ` from the imaginary part of their Stieltjes transform on
the upper half-plane. -/
theorem ext_of_im_stieltjesTransform {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ z : ℂ, 0 < z.im → (stieltjesTransform μ z).im = (stieltjesTransform ν z).im) :
    μ = ν :=
  Measure.ext_of_im_resolventTransform h

/-- Uniqueness of finite measures on `ℝ` from their Stieltjes transform on the upper half-plane. -/
theorem ext_of_stieltjesTransform {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ z : ℂ, 0 < z.im → stieltjesTransform μ z = stieltjesTransform ν z) :
    μ = ν :=
  Measure.ext_of_resolventTransform h

end StieltjesInversion

end Papers.arxiv_2608_17924
