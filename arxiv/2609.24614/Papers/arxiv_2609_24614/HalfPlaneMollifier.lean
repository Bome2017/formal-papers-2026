module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangfu Cao, Li He, Shuqing Zhang,
   "Compactness of Toeplitz Operators on the Bergman Space", arXiv:2609.24614 (2026-09-23),
   https://arxiv.org/abs/2609.24614. Original paper copyright (c) 2026 Guangfu Cao, Li He,
   Shuqing Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_24614.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Calculus.BumpFunction.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Two-Scale Schwartz Regularization on the Upper Half-Plane: Kernels, Disk Averages & Smoothness

This module formalizes the kernels, two-scale regularization, vanishing disk-average preservation,
and $C^\infty$ regularity on $\mathbb{H} = \mathbb{R} \times (0, \infty)$ from Guangfu Cao,
Li He, and Shuqing Zhang, *Compactness of Toeplitz Operators on the Bergman Space*
(`arXiv:2609.24614`):

1. **Horizontal Schwartz kernel & radial mollifier**: construction of
   $\psi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ with $\int_{\mathbb{R}} \psi = 1$ and
   compactly supported Fourier transform, together with $\eta \in C_c^\infty(-1, 1)$ nonnegative
   with $\int_{\mathbb{R}} \eta = 1$, and their rescaled families
   $\psi_\varepsilon(x) = \varepsilon^{-1}\psi(x/\varepsilon)$ and
   $\eta_\delta(s) = \delta^{-1}\eta(s/\delta)$.
2. **Two-scale mollification**: horizontal convolution $F_\varepsilon(x, t)$ and scale-averaged
   regularization
   $G(x, t) = \int_{\mathbb{R}} \eta_\delta(s) F_\varepsilon(e^s x, e^s t)\,\mathrm{d}s$.
3. **Preservation of vanishing disk averages**: invariance of zero Euclidean disk averages
   $B((x, t), qt) \subset \mathbb{H}$ under horizontal translations and positive dilations.
4. **Smoothness on the upper half-plane**: $G \in C^\infty(\mathbb{H})$ via differentiation under
   the integral sign.

## Source correspondence

* `arXiv:2609.24614`:
  - Section 3.2 (`\label{lem:halfplane-unique}`, `\label{eq:halfplane-zero}`,
    `\label{eq:single-regularize}`, `\label{eq:single-smooth-kernel}`):
    `horizSchwartzKernel`, `horizKernelRescaled`, `radialMollifier`, `radialMollifierRescaled`,
    `horizMollify`, `halfPlaneMollify`, `setIntegral_horizMollify_disk_eq_zero`,
    `setIntegral_halfPlaneMollify_disk_eq_zero`, `contDiffOn_halfPlaneMollify`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real FourierTransform SchwartzMap

namespace Papers.arxiv_2609_24614

/-! ### 1. Horizontal Schwartz Kernel and Radial Mollifier -/

section Kernels

private def freqCutoffBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def freqCutoffSchwartz : 𝓢(ℝ, ℂ) :=
  HasCompactSupport.toSchwartzMap
    (f := fun ξ : ℝ ↦ ((freqCutoffBump ξ : ℝ) : ℂ))
    (freqCutoffBump.hasCompactSupport.comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp freqCutoffBump.contDiff)

/-- Horizontal Schwartz kernel $\psi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ with unit integral
and Fourier transform supported in $[-1, 1]$. -/
def horizSchwartzKernel : 𝓢(ℝ, ℂ) := 𝓕⁻ freqCutoffSchwartz

/-- The Fourier transform of `horizSchwartzKernel` vanishes outside `[-1, 1]`. -/
theorem fourier_horizSchwartzKernel_eq_zero {ξ : ℝ} (hξ : 1 < |ξ|) :
    𝓕 (horizSchwartzKernel : ℝ → ℂ) ξ = 0 := by
  change (𝓕 horizSchwartzKernel : 𝓢(ℝ, ℂ)) ξ = 0
  rw [horizSchwartzKernel, FourierTransform.fourier_fourierInv_eq]
  change ((freqCutoffBump ξ : ℝ) : ℂ) = 0
  have hdist : freqCutoffBump.rOut ≤ dist ξ 0 := by
    rw [Real.dist_eq, sub_zero]; exact hξ.le
  rw [freqCutoffBump.zero_of_le_dist hdist, Complex.ofReal_zero]

/-- The horizontal Schwartz kernel `horizSchwartzKernel` has integral `1`. -/
theorem integral_horizSchwartzKernel : ∫ x : ℝ, horizSchwartzKernel x = 1 := by
  have h0 : 𝓕 (horizSchwartzKernel : ℝ → ℂ) 0 = ∫ x : ℝ, horizSchwartzKernel x := by
    rw [Real.fourier_real_eq]; simp
  rw [← h0]
  change (𝓕 horizSchwartzKernel : 𝓢(ℝ, ℂ)) 0 = 1
  rw [horizSchwartzKernel, FourierTransform.fourier_fourierInv_eq]
  change ((freqCutoffBump 0 : ℝ) : ℂ) = 1
  rw [freqCutoffBump.one_of_mem_closedBall (mem_closedBall_self freqCutoffBump.rIn_pos.le),
    Complex.ofReal_one]

/-- Rescaled horizontal Schwartz kernel
$\psi_\varepsilon(x) = \varepsilon^{-1}\psi(x/\varepsilon)$. -/
@[expose] def horizKernelRescaled (ε x : ℝ) : ℂ :=
  ((ε⁻¹ : ℝ) : ℂ) * horizSchwartzKernel (x / ε)

theorem horizKernelRescaled_def (ε x : ℝ) :
    horizKernelRescaled ε x = ((ε⁻¹ : ℝ) : ℂ) * horizSchwartzKernel (x / ε) := rfl

@[simp]
theorem horizKernelRescaled_apply (ε x : ℝ) :
    horizKernelRescaled ε x = ((ε⁻¹ : ℝ) : ℂ) * horizSchwartzKernel (x / ε) := rfl

/-- Continuity of `horizKernelRescaled ε` for every `ε : ℝ`. -/
theorem continuous_horizKernelRescaled (ε : ℝ) : Continuous (horizKernelRescaled ε) := by
  rw [funext (horizKernelRescaled_def ε)]
  exact continuous_const.mul (horizSchwartzKernel.continuous.comp (continuous_id.div_const ε))

/-- Integrability of `horizKernelRescaled ε` on `ℝ` for every `ε : ℝ`. -/
theorem integrable_horizKernelRescaled (ε : ℝ) : Integrable (horizKernelRescaled ε) := by
  by_cases hε : ε = 0
  · subst hε
    have h0 : horizKernelRescaled 0 = fun _ : ℝ ↦ (0 : ℂ) := by ext x; simp
    rw [h0]; exact integrable_zero _ _ _
  · have hcomp : Integrable (fun x : ℝ ↦ (horizSchwartzKernel : ℝ → ℂ) (ε⁻¹ * x)) :=
      horizSchwartzKernel.integrable.comp_mul_left' (inv_ne_zero hε)
    have heq : horizKernelRescaled ε =
        fun x : ℝ ↦ ((ε⁻¹ : ℝ) : ℂ) * (horizSchwartzKernel : ℝ → ℂ) (ε⁻¹ * x) := by
      ext x; simp [div_eq_inv_mul]
    rw [heq]; exact hcomp.const_mul ((ε⁻¹ : ℝ) : ℂ)

/-- For `ε > 0`, `horizKernelRescaled ε` integrates to `1`. -/
theorem integral_horizKernelRescaled {ε : ℝ} (hε : 0 < ε) :
    ∫ x : ℝ, horizKernelRescaled ε x = 1 := by
  simp_rw [horizKernelRescaled_def, div_eq_inv_mul]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun x : ℝ ↦ horizSchwartzKernel x) ε⁻¹,
    inv_inv, abs_of_pos hε, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hε.ne'), one_mul, integral_horizSchwartzKernel]

/-- For `ε > 0`, the Fourier transform of `horizKernelRescaled ε` vanishes for `ε⁻¹ < |ξ|`. -/
theorem fourier_horizKernelRescaled_eq_zero {ε : ℝ} (hε : 0 < ε) {ξ : ℝ} (hξ : ε⁻¹ < |ξ|) :
    𝓕 (horizKernelRescaled ε) ξ = 0 := by
  rw [Real.fourier_real_eq]
  have hcomp :
      (∫ v : ℝ, Real.fourierChar (-(v * ξ)) • horizKernelRescaled ε v) =
        ∫ v : ℝ, (ε⁻¹ : ℝ) •
          (Real.fourierChar (-((ε⁻¹ * v) * (ε * ξ))) • horizSchwartzKernel (ε⁻¹ * v)) := by
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    dsimp only
    have harg : -((ε⁻¹ * v) * (ε * ξ)) = -(v * ξ) := by field_simp [hε.ne']
    rw [horizKernelRescaled_def, div_eq_inv_mul, harg, Circle.smul_def, Circle.smul_def,
      Complex.real_smul, Complex.ofReal_inv]
    ring
  rw [hcomp, integral_smul,
    Measure.integral_comp_mul_left
      (fun u : ℝ ↦ Real.fourierChar (-(u * (ε * ξ))) • horizSchwartzKernel u) ε⁻¹,
    inv_inv, abs_of_pos hε, ← smul_assoc, smul_eq_mul, inv_mul_cancel₀ hε.ne', one_smul,
    ← Real.fourier_real_eq]
  apply fourier_horizSchwartzKernel_eq_zero
  rw [abs_mul, abs_of_pos hε]
  exact (inv_lt_iff_one_lt_mul₀' hε).mp hξ

private def radialBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private lemma integral_radialBump_pos : 0 < ∫ s : ℝ, radialBump s := by
  have hint : Integrable (fun s : ℝ ↦ radialBump s) :=
    radialBump.continuous.integrable_of_hasCompactSupport radialBump.hasCompactSupport
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ radialBump.nonneg) hint,
    radialBump.support_eq, Real.volume_ball]
  exact ENNReal.ofReal_pos.mpr (by linarith [radialBump.rOut_pos])

/-- Smooth nonnegative radial mollifier $\eta \in C_c^\infty(-1, 1)$ with integral `1`. -/
def radialMollifier (s : ℝ) : ℝ :=
  (∫ u : ℝ, radialBump u)⁻¹ * radialBump s

/-- `radialMollifier` is smooth (`ContDiff ℝ (⊤ : ℕ∞)`). -/
theorem contDiff_radialMollifier : ContDiff ℝ (⊤ : ℕ∞) radialMollifier :=
  contDiff_const.mul radialBump.contDiff

/-- `radialMollifier` has compact support. -/
theorem hasCompactSupport_radialMollifier : HasCompactSupport radialMollifier :=
  radialBump.hasCompactSupport.mul_left

/-- The topological support of `radialMollifier` is contained in `Ioo (-1) 1`. -/
theorem tsupport_radialMollifier_subset : tsupport radialMollifier ⊆ Ioo (-1 : ℝ) 1 := by
  intro s hs
  have hs1 : s ∈ tsupport (fun u : ℝ ↦ radialBump u) :=
    tsupport_smul_subset_right (fun _ : ℝ ↦ (∫ u : ℝ, radialBump u)⁻¹)
      (fun u : ℝ ↦ radialBump u) hs
  have hr : radialBump.rOut = 1 / 2 := rfl
  rw [radialBump.tsupport_eq, hr, mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le] at hs1
  exact ⟨by linarith [hs1.1], by linarith [hs1.2]⟩

/-- `radialMollifier` is pointwise nonnegative. -/
theorem radialMollifier_nonneg (s : ℝ) : 0 ≤ radialMollifier s :=
  mul_nonneg (inv_nonneg.mpr integral_radialBump_pos.le) radialBump.nonneg

/-- `radialMollifier` integrates to `1` over `ℝ`. -/
theorem integral_radialMollifier : ∫ s : ℝ, radialMollifier s = 1 := by
  simp_rw [radialMollifier]; rw [integral_const_mul, inv_mul_cancel₀ integral_radialBump_pos.ne']

/-- Rescaled radial mollifier $\eta_\delta(s) = \delta^{-1}\eta(s/\delta)$. -/
@[expose] def radialMollifierRescaled (δ s : ℝ) : ℝ :=
  δ⁻¹ * radialMollifier (s / δ)

theorem radialMollifierRescaled_def (δ s : ℝ) :
    radialMollifierRescaled δ s = δ⁻¹ * radialMollifier (s / δ) := rfl

@[simp]
theorem radialMollifierRescaled_apply (δ s : ℝ) :
    radialMollifierRescaled δ s = δ⁻¹ * radialMollifier (s / δ) := rfl

/-- `radialMollifierRescaled δ` is smooth for every `δ : ℝ`. -/
theorem contDiff_radialMollifierRescaled (δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (radialMollifierRescaled δ) := by
  rw [funext (radialMollifierRescaled_def δ)]
  exact contDiff_const.mul (contDiff_radialMollifier.comp (contDiff_id.div_const δ))

/-- For `δ > 0`, `radialMollifierRescaled δ` has compact support. -/
theorem hasCompactSupport_radialMollifierRescaled {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (radialMollifierRescaled δ) := by
  let hHomeo : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ δ⁻¹ (inv_ne_zero hδ.ne')
  have hcomp : HasCompactSupport (radialMollifier ∘ hHomeo) :=
    hasCompactSupport_radialMollifier.comp_homeomorph hHomeo
  have heq : radialMollifierRescaled δ = fun s : ℝ ↦ δ⁻¹ * (radialMollifier ∘ hHomeo) s := by
    ext s; simp only [radialMollifierRescaled_def, Function.comp_apply, div_eq_inv_mul]; rfl
  rw [heq]; exact hcomp.mul_left

/-- For `δ > 0`, `tsupport (radialMollifierRescaled δ) ⊆ Ioo (-δ) δ`. -/
theorem tsupport_radialMollifierRescaled_subset {δ : ℝ} (hδ : 0 < δ) :
    tsupport (radialMollifierRescaled δ) ⊆ Ioo (-δ) δ := by
  intro s hs
  rw [funext (radialMollifierRescaled_def δ)] at hs
  have hs1 : s ∈ tsupport (fun u : ℝ ↦ radialMollifier (u / δ)) :=
    tsupport_smul_subset_right (fun _ : ℝ ↦ δ⁻¹) (fun u : ℝ ↦ radialMollifier (u / δ)) hs
  have hs2 : s / δ ∈ tsupport radialMollifier :=
    tsupport_comp_subset_preimage radialMollifier (continuous_id.div_const δ) hs1
  have hmem := tsupport_radialMollifier_subset hs2
  rw [mem_Ioo, div_lt_iff₀ hδ, lt_div_iff₀ hδ] at hmem
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- For `δ > 0`, `radialMollifierRescaled δ` is pointwise nonnegative. -/
theorem radialMollifierRescaled_nonneg {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    0 ≤ radialMollifierRescaled δ s := by
  rw [radialMollifierRescaled_def]
  exact mul_nonneg (inv_nonneg.mpr hδ.le) (radialMollifier_nonneg _)

/-- For `δ > 0`, `radialMollifierRescaled δ` integrates to `1`. -/
theorem integral_radialMollifierRescaled {δ : ℝ} (hδ : 0 < δ) :
    ∫ s : ℝ, radialMollifierRescaled δ s = 1 := by
  simp_rw [radialMollifierRescaled_def, div_eq_inv_mul]
  rw [integral_const_mul, Measure.integral_comp_mul_left radialMollifier δ⁻¹,
    inv_inv, abs_of_pos hδ, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul,
    integral_radialMollifier]

end Kernels

/-! ### 2. Two-Scale Upper Half-Plane Regularization -/

section Mollification

/-- Horizontal Schwartz mollification
$F_\varepsilon(x, t) = \int_{\mathbb{R}} \psi_\varepsilon(b) F(x - b, t)\,\mathrm{d}b$. -/
@[expose] def horizMollify (F : Lp ℂ ∞ upperHalfPlaneMeasure) (ε : ℝ) (p : ℝ × ℝ) : ℂ :=
  ∫ b : ℝ, horizKernelRescaled ε b * (F : ℝ × ℝ → ℂ) (p.1 - b, p.2)

theorem horizMollify_def (F : Lp ℂ ∞ upperHalfPlaneMeasure) (ε : ℝ) (p : ℝ × ℝ) :
    horizMollify F ε p = ∫ b : ℝ, horizKernelRescaled ε b * (F : ℝ × ℝ → ℂ) (p.1 - b, p.2) := rfl

@[simp]
theorem horizMollify_apply (F : Lp ℂ ∞ upperHalfPlaneMeasure) (ε x t : ℝ) :
    horizMollify F ε (x, t) =
      ∫ b : ℝ, horizKernelRescaled ε b * (F : ℝ × ℝ → ℂ) (x - b, t) := rfl

/-- Scale-averaged two-scale regularization
$G(x, t) = \int_{\mathbb{R}} \eta_\delta(s) F_\varepsilon(e^s x, e^s t)\,\mathrm{d}s$. -/
@[expose] def halfPlaneMollify (F : Lp ℂ ∞ upperHalfPlaneMeasure) (ε δ : ℝ) (p : ℝ × ℝ) : ℂ :=
  ∫ s : ℝ, ((radialMollifierRescaled δ s : ℝ) : ℂ) *
    horizMollify F ε (Real.exp s * p.1, Real.exp s * p.2)

theorem halfPlaneMollify_def (F : Lp ℂ ∞ upperHalfPlaneMeasure) (ε δ : ℝ) (p : ℝ × ℝ) :
    halfPlaneMollify F ε δ p =
      ∫ s : ℝ, ((radialMollifierRescaled δ s : ℝ) : ℂ) *
        horizMollify F ε (Real.exp s * p.1, Real.exp s * p.2) := rfl

@[simp]
theorem halfPlaneMollify_apply (F : Lp ℂ ∞ upperHalfPlaneMeasure) (ε δ x t : ℝ) :
    halfPlaneMollify F ε δ (x, t) =
      ∫ s : ℝ, ((radialMollifierRescaled δ s : ℝ) : ℂ) *
        horizMollify F ε (Real.exp s * x, Real.exp s * t) := rfl

end Mollification

/-! ### 3. Preservation of Vanishing Disk Averages -/

section DiskAveragePreservation

/-- Product integrability criterion on `μ.prod ν` from a separable almost-everywhere bound
`‖f (x, y)‖ ≤ g₁ x * g₂ y`. -/
theorem integrable_prod_of_ae_bound {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite ν] [NormedAddCommGroup E]
    {f : α × β → E} (hsm : StronglyMeasurable f) {g₁ : α → ℝ} {g₂ : β → ℝ}
    (hg₁ : Integrable g₁ μ) (hg₂ : Integrable g₂ ν) (hg₁_nn : ∀ x : α, 0 ≤ g₁ x)
    (hbound : ∀ x : α, ∀ᵐ y : β ∂ν, ‖f (x, y)‖ ≤ g₁ x * g₂ y) :
    Integrable f (μ.prod ν) := by
  rw [integrable_prod_iff hsm.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun x ↦ ?_, ?_⟩
  · refine (hg₂.const_mul (g₁ x)).mono'
      (hsm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
    filter_upwards [hbound x] with y hy; exact hy
  · refine (hg₁.norm.mul_const (∫ y : β, g₂ y ∂ν)).mono'
      (StronglyMeasurable.norm hsm).integral_prod_right'.aestronglyMeasurable ?_
    refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hint_x : Integrable (fun y : β ↦ ‖f (x, y)‖) ν :=
      (hg₂.const_mul (g₁ x)).mono'
        (StronglyMeasurable.norm
          (hsm.comp_measurable (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        (by filter_upwards [hbound x] with y hy; rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hy)
    calc ∫ y : β, ‖f (x, y)‖ ∂ν
        ≤ ∫ y : β, g₁ x * g₂ y ∂ν := integral_mono_ae hint_x (hg₂.const_mul _) (hbound x)
      _ = g₁ x * ∫ y : β, g₂ y ∂ν := integral_const_mul _ _
      _ = ‖g₁ x‖ * ∫ y : β, g₂ y ∂ν := by rw [Real.norm_of_nonneg (hg₁_nn x)]

/-- Fubini integrability on `μD.prod volume` for a finite measure `μD` on `ℝ × ℝ`. -/
theorem integrable_disk_prod {E : Type*} [NormedAddCommGroup E]
    {μD : Measure (ℝ × ℝ)} [IsFiniteMeasure μD]
    {K : (ℝ × ℝ) × ℝ → E} (hsm : StronglyMeasurable K)
    {w : ℝ → ℝ} (hw_int : Integrable w) (hw_nn : ∀ y : ℝ, 0 ≤ w y) {C : ℝ}
    (hbound : ∀ y : ℝ, ∀ᵐ p : ℝ × ℝ ∂μD, ‖K (p, y)‖ ≤ w y * C) :
    Integrable K (μD.prod volume) :=
  (integrable_prod_of_ae_bound (hsm.comp_measurable measurable_swap) hw_int
    (integrable_const C) hw_nn hbound).swap

/-- Restricting `upperHalfPlaneMeasure` to a measurable subset of `upperHalfPlaneSet` agrees with
restricting `volume`. -/
theorem upperHalfPlaneMeasure_restrict_eq {S : Set (ℝ × ℝ)}
    (hS_meas : MeasurableSet S) (hS : S ⊆ upperHalfPlaneSet) :
    upperHalfPlaneMeasure.restrict S = volume.restrict S := by
  rw [upperHalfPlaneMeasure_def, Measure.restrict_restrict hS_meas, inter_eq_left.mpr hS]

private lemma upperHalfPlaneMeasure_eq_prod :
    upperHalfPlaneMeasure = (volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ))) := by
  rw [upperHalfPlaneMeasure_def, upperHalfPlaneSet_def, Measure.volume_eq_prod,
    ← Measure.prod_restrict univ (Ioi (0 : ℝ)), Measure.restrict_univ]

private lemma upperHalfPlaneDisk_subset_box (x t r : ℝ) (hr : 0 ≤ r) :
    upperHalfPlaneDisk x t r ⊆ Icc (x - r) (x + r) ×ˢ Icc (t - r) (t + r) := by
  intro p hp
  rw [mem_upperHalfPlaneDisk_iff] at hp
  have h1 : |p.1 - x| ≤ r := by
    rw [← sq_le_sq₀ (abs_nonneg _) hr, sq_abs]; nlinarith [sq_nonneg (p.2 - t)]
  have h2 : |p.2 - t| ≤ r := by
    rw [← sq_le_sq₀ (abs_nonneg _) hr, sq_abs]; nlinarith [sq_nonneg (p.1 - x)]
  rw [abs_le] at h1 h2
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma upperHalfPlaneMeasure_disk_lt_top {x t r : ℝ} (hr : 0 ≤ r) :
    upperHalfPlaneMeasure (upperHalfPlaneDisk x t r) < ⊤ :=
  (measure_mono (upperHalfPlaneDisk_subset_box x t r hr)).trans_lt <|
    (by rw [upperHalfPlaneMeasure_def]; exact Measure.restrict_apply_le _ _ :
      upperHalfPlaneMeasure (Icc (x - r) (x + r) ×ˢ Icc (t - r) (t + r)) ≤
        volume (Icc (x - r) (x + r) ×ˢ Icc (t - r) (t + r))).trans_lt
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top

/-- For almost every vertical height `t > 0`, `‖F (u, t)‖ ≤ ‖F‖` for almost every `u : ℝ`. -/
theorem ae_norm_le_of_upperHalfPlane (F : Lp ℂ ∞ upperHalfPlaneMeasure) :
    ∀ᵐ t : ℝ ∂volume.restrict (Ioi (0 : ℝ)), ∀ᵐ u : ℝ, ‖(F : ℝ × ℝ → ℂ) (u, t)‖ ≤ ‖F‖ := by
  have h : ∀ᵐ p : ℝ × ℝ ∂(volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ))),
      ‖(F : ℝ × ℝ → ℂ) p‖ ≤ ‖F‖ := by
    rw [← upperHalfPlaneMeasure_eq_prod]; exact Lp.ae_norm_le_norm_top F
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)

/-- Left reflection-translation `b ↦ x - b` preserves Lebesgue measure on `ℝ`. -/
theorem measurePreserving_sub_left_real (x : ℝ) :
    MeasurePreserving (fun b : ℝ ↦ x - b) volume volume := by
  have h : (fun b : ℝ ↦ x - b) = (fun u : ℝ ↦ x + u) ∘ Neg.neg := by ext b; simp [sub_eq_add_neg]
  rw [h]; exact (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)

private lemma quasiMeasurePreserving_mul_left_real {a : ℝ} (ha : a ≠ 0) :
    QuasiMeasurePreserving (fun x : ℝ ↦ a * x) volume volume where
  aemeasurable := (measurable_const.mul measurable_id).aemeasurable
  absolutelyContinuous := Measure.AbsolutelyContinuous.mk fun s hs_meas hs0 ↦ by
    have hm : Measurable (fun x : ℝ ↦ a * x) := measurable_const.mul measurable_id
    rw [Measure.map_apply hm hs_meas, Real.volume_preimage_mul_left ha, hs0, mul_zero]

/-- Integrability of the horizontal convolution integrand at a bounded slice `t`. -/
theorem integrable_horizMollify_slice (F : Lp ℂ ∞ upperHalfPlaneMeasure) (ε x t : ℝ)
    (ht : ∀ᵐ u : ℝ, ‖(F : ℝ × ℝ → ℂ) (u, t)‖ ≤ ‖F‖) :
    Integrable (fun b : ℝ ↦ horizKernelRescaled ε b * (F : ℝ × ℝ → ℂ) (x - b, t)) := by
  have hsm : StronglyMeasurable
      (fun b : ℝ ↦ horizKernelRescaled ε b * (F : ℝ × ℝ → ℂ) (x - b, t)) :=
    (continuous_horizKernelRescaled ε).stronglyMeasurable.mul
      ((Lp.stronglyMeasurable F).comp_measurable
        ((measurable_const.sub measurable_id).prodMk measurable_const))
  refine ((integrable_horizKernelRescaled ε).norm.mul_const ‖F‖).mono' hsm.aestronglyMeasurable ?_
  filter_upwards [(measurePreserving_sub_left_real x).quasiMeasurePreserving.ae ht] with b hb
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)

/-- Pointwise bound on `horizMollify F ε (x, t)` on any slice `t` where `F (·, t)` is a.e.
bounded by `‖F‖`. -/
theorem norm_horizMollify_le_of_slice (F : Lp ℂ ∞ upperHalfPlaneMeasure) (ε x t : ℝ)
    (ht : ∀ᵐ u : ℝ, ‖(F : ℝ × ℝ → ℂ) (u, t)‖ ≤ ‖F‖) :
    ‖horizMollify F ε (x, t)‖ ≤ ‖F‖ * ∫ b : ℝ, ‖horizKernelRescaled ε b‖ := by
  rw [horizMollify_apply]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ b : ℝ, ‖horizKernelRescaled ε b * (F : ℝ × ℝ → ℂ) (x - b, t)‖
      ≤ ∫ b : ℝ, ‖horizKernelRescaled ε b‖ * ‖F‖ := by
        refine integral_mono_ae (integrable_horizMollify_slice F ε x t ht).norm
          ((integrable_horizKernelRescaled ε).norm.mul_const ‖F‖) ?_
        filter_upwards [(measurePreserving_sub_left_real x).quasiMeasurePreserving.ae ht] with b hb
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = ‖F‖ * ∫ b : ℝ, ‖horizKernelRescaled ε b‖ := by rw [integral_mul_const, mul_comm]

/-- Strong measurability of `horizMollify F ε` on `ℝ × ℝ`. -/
theorem stronglyMeasurable_horizMollify (F : Lp ℂ ∞ upperHalfPlaneMeasure) (ε : ℝ) :
    StronglyMeasurable (horizMollify F ε) := by
  rw [funext (horizMollify_def F ε)]
  exact (((continuous_horizKernelRescaled ε).stronglyMeasurable.comp_measurable measurable_fst).mul
    ((Lp.stronglyMeasurable F).comp_measurable
      (((measurable_fst.comp measurable_snd).sub measurable_fst).prodMk
        (measurable_snd.comp measurable_snd)))).integral_prod_left'

/-- Almost-everywhere upper bound on the dilated horizontal mollification
`horizMollify F ε (e^s x, e^s t)` with respect to `upperHalfPlaneMeasure`. -/
theorem ae_norm_horizMollify_scale_le (F : Lp ℂ ∞ upperHalfPlaneMeasure) (ε s : ℝ) :
    ∀ᵐ p : ℝ × ℝ ∂upperHalfPlaneMeasure,
      ‖horizMollify F ε (Real.exp s * p.1, Real.exp s * p.2)‖ ≤
        ‖F‖ * ∫ b : ℝ, ‖horizKernelRescaled ε b‖ := by
  have hes : 0 < Real.exp s := Real.exp_pos s
  have hae_t := ae_norm_le_of_upperHalfPlane F
  have hscale_t : ∀ᵐ v : ℝ ∂volume.restrict (Ioi (0 : ℝ)),
      ∀ᵐ u : ℝ, ‖(F : ℝ × ℝ → ℂ) (u, Real.exp s * v)‖ ≤ ‖F‖ := by
    rw [ae_restrict_iff' measurableSet_Ioi] at hae_t ⊢
    filter_upwards [(quasiMeasurePreserving_mul_left_real hes.ne').ae hae_t] with v hv hv_pos
    exact hv (mul_pos hes hv_pos)
  have hprod : ∀ᵐ p : ℝ × ℝ ∂(volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ))),
      ‖horizMollify F ε (Real.exp s * p.1, Real.exp s * p.2)‖ ≤
        ‖F‖ * ∫ b : ℝ, ‖horizKernelRescaled ε b‖ := by
    refine (Measure.ae_prod_iff_ae_ae
      (measurableSet_le ((stronglyMeasurable_horizMollify F ε).comp_measurable
        ((measurable_const.mul measurable_fst).prodMk
          (measurable_const.mul measurable_snd))).norm.measurable
        measurable_const)).mpr (Eventually.of_forall fun u ↦ ?_)
    filter_upwards [hscale_t] with v hv
    exact norm_horizMollify_le_of_slice F ε (Real.exp s * u) (Real.exp s * v) hv
  rwa [← upperHalfPlaneMeasure_eq_prod] at hprod

private lemma setIntegral_horizShift_disk_eq (F : Lp ℂ ∞ upperHalfPlaneMeasure) (b x t r : ℝ)
    (ht : 0 < t) (hr0 : 0 ≤ r) (hrt : r ≤ t) :
    ∫ p in upperHalfPlaneDisk x t r, (F : ℝ × ℝ → ℂ) (p.1 - b, p.2) ∂upperHalfPlaneMeasure =
      ∫ q in upperHalfPlaneDisk (x - b) t r, (F : ℝ × ℝ → ℂ) q ∂upperHalfPlaneMeasure := by
  let T : ℝ × ℝ ≃ᵐ ℝ × ℝ := (MeasurableEquiv.subRight b).prodCongr (MeasurableEquiv.refl ℝ)
  have hmp : MeasurePreserving T volume volume :=
    (measurePreserving_sub_right volume b).prod (MeasurePreserving.id volume)
  have hpre : T ⁻¹' upperHalfPlaneDisk (x - b) t r = upperHalfPlaneDisk x t r := by
    ext p; change (p.1 - b - (x - b)) ^ 2 + (p.2 - t) ^ 2 < r ^ 2 ↔ _
    rw [mem_upperHalfPlaneDisk_iff]; ring_nf
  let f : ℝ × ℝ → ℂ := (F : ℝ × ℝ → ℂ)
  change ∫ p in upperHalfPlaneDisk x t r, f (p.1 - b, p.2) ∂upperHalfPlaneMeasure =
    ∫ q in upperHalfPlaneDisk (x - b) t r, f q ∂upperHalfPlaneMeasure
  rw [upperHalfPlaneMeasure_restrict_eq (measurableSet_upperHalfPlaneDisk _ _ _)
      (upperHalfPlaneDisk_subset_upperHalfPlane ht hr0 hrt),
    upperHalfPlaneMeasure_restrict_eq (measurableSet_upperHalfPlaneDisk _ _ _)
      (upperHalfPlaneDisk_subset_upperHalfPlane ht hr0 hrt), ← hpre]
  exact hmp.setIntegral_preimage_emb T.measurableEmbedding f _

/-- Horizontal Schwartz mollification preserves vanishing Euclidean disk averages. -/
theorem setIntegral_horizMollify_disk_eq_zero (F : Lp ℂ ∞ upperHalfPlaneMeasure) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1)
    (hF : ∀ x : ℝ, ∀ t > 0,
      ∫ p in upperHalfPlaneDisk x t (q * t), (F : ℝ × ℝ → ℂ) p ∂upperHalfPlaneMeasure = 0)
    (ε x : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ p in upperHalfPlaneDisk x t (q * t), horizMollify F ε p ∂upperHalfPlaneMeasure = 0 := by
  let μD : Measure (ℝ × ℝ) := upperHalfPlaneMeasure.restrict (upperHalfPlaneDisk x t (q * t))
  have hr0 : 0 ≤ q * t := mul_nonneg hq0.le ht.le
  have hrt : q * t ≤ t := mul_le_of_le_one_left ht.le hq1.le
  have : IsFiniteMeasure μD := ⟨by
    rw [Measure.restrict_apply_univ]; exact upperHalfPlaneMeasure_disk_lt_top hr0⟩
  have hsm : StronglyMeasurable
      (fun pb : (ℝ × ℝ) × ℝ ↦
        horizKernelRescaled ε pb.2 * (F : ℝ × ℝ → ℂ) (pb.1.1 - pb.2, pb.1.2)) :=
    ((continuous_horizKernelRescaled ε).stronglyMeasurable.comp_measurable measurable_snd).mul
      ((Lp.stronglyMeasurable F).comp_measurable
        (((measurable_fst.comp measurable_fst).sub measurable_snd).prodMk
          (measurable_snd.comp measurable_fst)))
  have hbound : ∀ b : ℝ, ∀ᵐ p : ℝ × ℝ ∂μD,
      ‖horizKernelRescaled ε b * (F : ℝ × ℝ → ℂ) (p.1 - b, p.2)‖ ≤
        ‖horizKernelRescaled ε b‖ * ‖F‖ := by
    intro b
    rw [ae_restrict_iff' (measurableSet_upperHalfPlaneDisk _ _ _)]
    have hmp : MeasurePreserving
        ((MeasurableEquiv.subRight b).prodCongr (MeasurableEquiv.refl ℝ))
        upperHalfPlaneMeasure upperHalfPlaneMeasure := by
      rw [upperHalfPlaneMeasure_eq_prod]
      exact (measurePreserving_sub_right volume b).prod
        (MeasurePreserving.id (volume.restrict (Ioi 0)))
    filter_upwards [hmp.quasiMeasurePreserving.ae (Lp.ae_norm_le_norm_top F)] with p hp _
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)
  have hint_prod := integrable_disk_prod hsm (integrable_horizKernelRescaled ε).norm
    (fun _ ↦ norm_nonneg _) hbound
  change ∫ p : ℝ × ℝ, horizMollify F ε p ∂μD = 0
  simp_rw [horizMollify_def]
  rw [integral_integral_swap hint_prod]
  have hzero : ∀ b : ℝ,
      ∫ p : ℝ × ℝ, horizKernelRescaled ε b * (F : ℝ × ℝ → ℂ) (p.1 - b, p.2) ∂μD = 0 := fun b ↦ by
    rw [integral_const_mul, setIntegral_horizShift_disk_eq F b x t (q * t) ht hr0 hrt,
      hF (x - b) t ht, mul_zero]
  simp_rw [hzero, integral_zero]

/-- Isotropic dilation `p ↦ (c * p.1, c * p.2)` preserves Lebesgue integrability on `ℝ × ℝ`. -/
theorem integrable_prod_scale {E : Type*} [NormedAddCommGroup E]
    {h : ℝ × ℝ → E} (hh : Integrable h) {c : ℝ} (hc : 0 < c) :
    Integrable (fun p : ℝ × ℝ ↦ h (c * p.1, c * p.2)) := by
  have hh_prod0 : Integrable h (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
  have hh_prod := hh_prod0
  rw [integrable_prod_iff hh.aestronglyMeasurable] at hh_prod
  have hqmp : QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ (c * p.1, c * p.2)) volume volume := by
    refine ⟨((measurable_const.mul measurable_fst).prodMk
      (measurable_const.mul measurable_snd)).aemeasurable, ?_⟩
    have hm : Measurable (fun x : ℝ ↦ c * x) := measurable_const.mul measurable_id
    rw [Measure.volume_eq_prod,
      show (fun p : ℝ × ℝ ↦ (c * p.1, c * p.2)) =
        Prod.map (fun x ↦ c * x) (fun y ↦ c * y) from rfl, ← Measure.map_prod_map _ _ hm hm]
    exact (quasiMeasurePreserving_mul_left_real hc.ne').absolutelyContinuous.prod
      (quasiMeasurePreserving_mul_left_real hc.ne').absolutelyContinuous
  have hsm_s :
      AEStronglyMeasurable (fun p : ℝ × ℝ ↦ h (c * p.1, c * p.2)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact hh.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
  rw [Measure.volume_eq_prod, integrable_prod_iff hsm_s]
  refine ⟨?_, ?_⟩
  · filter_upwards [(quasiMeasurePreserving_mul_left_real hc.ne').ae hh_prod.1] with x hx
    exact hx.comp_mul_left' hc.ne'
  · refine ((hh_prod.2.comp_mul_left' hc.ne').const_mul c⁻¹).mono'
      (hsm_s.norm.integral_prod_right') ?_
    filter_upwards [(quasiMeasurePreserving_mul_left_real hc.ne').ae hh_prod.1] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      Measure.integral_comp_mul_left (fun y : ℝ ↦ ‖h (c * x, y)‖) c,
      abs_of_pos (inv_pos.mpr hc), smul_eq_mul]

/-- Change-of-variables formula for isotropic dilation `p ↦ (c * p.1, c * p.2)` on `ℝ × ℝ`. -/
theorem integral_prod_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ × ℝ → E} (hh : Integrable h) {c : ℝ} (hc : 0 < c) :
    ∫ p : ℝ × ℝ, h (c * p.1, c * p.2) = (c⁻¹ ^ 2) • ∫ q : ℝ × ℝ, h q := by
  have hh_prod0 : Integrable h (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
  have hint_scale : Integrable (fun p : ℝ × ℝ ↦ h (c * p.1, c * p.2)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact integrable_prod_scale hh hc
  rw [Measure.volume_eq_prod, integral_prod _ hint_scale, integral_prod _ hh_prod0]
  conv_lhs =>
    enter [2, x]
    rw [Measure.integral_comp_mul_left (fun y : ℝ ↦ h (c * x, y)) c, abs_of_pos (inv_pos.mpr hc)]
  rw [integral_smul, Measure.integral_comp_mul_left (fun x : ℝ ↦ ∫ y : ℝ, h (x, y)) c,
    abs_of_pos (inv_pos.mpr hc), ← smul_assoc, smul_eq_mul, ← sq]

private lemma setIntegral_scale_disk_eq {g : ℝ × ℝ → ℂ} (hg : StronglyMeasurable g)
    {C : ℝ} (hC : ∀ᵐ p : ℝ × ℝ ∂upperHalfPlaneMeasure, ‖g p‖ ≤ C)
    (s x t r : ℝ) (ht : 0 < t) (hr0 : 0 ≤ r) (hrt : r ≤ t) :
    ∫ p in upperHalfPlaneDisk x t r, g (Real.exp s * p.1, Real.exp s * p.2) ∂upperHalfPlaneMeasure =
      (Real.exp s)⁻¹ ^ 2 •
        ∫ q in upperHalfPlaneDisk (Real.exp s * x) (Real.exp s * t) (Real.exp s * r),
          g q ∂upperHalfPlaneMeasure := by
  have hes : 0 < Real.exp s := Real.exp_pos s
  let D1 := upperHalfPlaneDisk x t r
  let D2 := upperHalfPlaneDisk (Real.exp s * x) (Real.exp s * t) (Real.exp s * r)
  have hsub2 := upperHalfPlaneDisk_subset_upperHalfPlane (x := Real.exp s * x)
    (mul_pos hes ht) (mul_nonneg hes.le hr0) (mul_le_mul_of_nonneg_left hrt hes.le)
  have hmem : ∀ p : ℝ × ℝ, (Real.exp s * p.1, Real.exp s * p.2) ∈ D2 ↔ p ∈ D1 := fun p ↦ by
    simp only [D1, D2, mem_upperHalfPlaneDisk_iff]
    rw [show (Real.exp s * p.1 - Real.exp s * x) ^ 2 + (Real.exp s * p.2 - Real.exp s * t) ^ 2 =
        Real.exp s ^ 2 * ((p.1 - x) ^ 2 + (p.2 - t) ^ 2) by ring,
      show (Real.exp s * r) ^ 2 = Real.exp s ^ 2 * r ^ 2 by ring,
      mul_lt_mul_iff_of_pos_left (sq_pos_of_pos hes)]
  rw [upperHalfPlaneMeasure_restrict_eq (measurableSet_upperHalfPlaneDisk _ _ _)
      (upperHalfPlaneDisk_subset_upperHalfPlane ht hr0 hrt),
    upperHalfPlaneMeasure_restrict_eq (measurableSet_upperHalfPlaneDisk _ _ _) hsub2,
    ← integral_indicator (measurableSet_upperHalfPlaneDisk _ _ _),
    ← integral_indicator (measurableSet_upperHalfPlaneDisk _ _ _)]
  have hind_eq :
      (fun p : ℝ × ℝ ↦ D1.indicator (fun q ↦ g (Real.exp s * q.1, Real.exp s * q.2)) p) =
        fun p : ℝ × ℝ ↦ D2.indicator g (Real.exp s * p.1, Real.exp s * p.2) := by
    ext p; by_cases hp : p ∈ D1
    · rw [indicator_of_mem hp, indicator_of_mem ((hmem p).mpr hp)]
    · rw [indicator_of_notMem hp, indicator_of_notMem (fun h ↦ hp ((hmem p).mp h))]
  rw [hind_eq]
  have hint_D2 : Integrable (D2.indicator g) := by
    have hbox : IntegrableOn (fun _ : ℝ × ℝ ↦ max C 0)
        (Icc (Real.exp s * x - Real.exp s * r) (Real.exp s * x + Real.exp s * r) ×ˢ
          Icc (Real.exp s * t - Real.exp s * r) (Real.exp s * t + Real.exp s * r)) volume :=
      integrableOn_const (hs := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)
        (hC := ENNReal.coe_ne_top)
    refine (hbox.integrable_indicator (measurableSet_Icc.prod measurableSet_Icc)).mono'
      (hg.indicator (measurableSet_upperHalfPlaneDisk _ _ _)).aestronglyMeasurable ?_
    rw [upperHalfPlaneMeasure_def, ae_restrict_iff' measurableSet_upperHalfPlaneSet] at hC
    filter_upwards [hC] with p hp
    by_cases hpD : p ∈ D2
    · rw [indicator_of_mem hpD,
        indicator_of_mem (upperHalfPlaneDisk_subset_box _ _ _ (mul_nonneg hes.le hr0) hpD)]
      exact (hp (hsub2 hpD)).trans (le_max_left _ _)
    · rw [indicator_of_notMem hpD, norm_zero]; exact indicator_nonneg (fun _ _ ↦ le_max_right _ _) _
  exact integral_prod_scale hint_D2 hes

/-- Two-scale regularization `halfPlaneMollify F ε δ` preserves vanishing Euclidean disk
averages. -/
theorem setIntegral_halfPlaneMollify_disk_eq_zero (F : Lp ℂ ∞ upperHalfPlaneMeasure) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1)
    (hF : ∀ x : ℝ, ∀ t > 0,
      ∫ p in upperHalfPlaneDisk x t (q * t), (F : ℝ × ℝ → ℂ) p ∂upperHalfPlaneMeasure = 0)
    (ε : ℝ) {δ : ℝ} (hδ : 0 < δ) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ p in upperHalfPlaneDisk x t (q * t), halfPlaneMollify F ε δ p ∂upperHalfPlaneMeasure = 0 := by
  let μD : Measure (ℝ × ℝ) := upperHalfPlaneMeasure.restrict (upperHalfPlaneDisk x t (q * t))
  have hr0 : 0 ≤ q * t := mul_nonneg hq0.le ht.le
  have hrt : q * t ≤ t := mul_le_of_le_one_left ht.le hq1.le
  have : IsFiniteMeasure μD := ⟨by
    rw [Measure.restrict_apply_univ]; exact upperHalfPlaneMeasure_disk_lt_top hr0⟩
  have hsm_Fε := stronglyMeasurable_horizMollify F ε
  let Cψ : ℝ := ∫ b : ℝ, ‖horizKernelRescaled ε b‖
  have hbound_Fε : ∀ᵐ p : ℝ × ℝ ∂upperHalfPlaneMeasure, ‖horizMollify F ε p‖ ≤ ‖F‖ * Cψ := by
    simpa only [zero_mul, Real.exp_zero, one_mul] using ae_norm_horizMollify_scale_le F ε 0
  have hsm : StronglyMeasurable
      (fun ps : (ℝ × ℝ) × ℝ ↦ ((radialMollifierRescaled δ ps.2 : ℝ) : ℂ) *
        horizMollify F ε (Real.exp ps.2 * ps.1.1, Real.exp ps.2 * ps.1.2)) :=
    ((Complex.continuous_ofReal.comp
      (contDiff_radialMollifierRescaled δ).continuous).stronglyMeasurable.comp_measurable
        measurable_snd).mul
      (hsm_Fε.comp_measurable
        (((Real.measurable_exp.comp measurable_snd).mul (measurable_fst.comp measurable_fst)).prodMk
          ((Real.measurable_exp.comp measurable_snd).mul (measurable_snd.comp measurable_fst))))
  have hint_η : Integrable (fun s : ℝ ↦ ‖radialMollifierRescaled δ s‖) :=
    ((contDiff_radialMollifierRescaled δ).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_radialMollifierRescaled hδ)).norm
  have hbound : ∀ s : ℝ, ∀ᵐ p : ℝ × ℝ ∂μD,
      ‖((radialMollifierRescaled δ s : ℝ) : ℂ) *
        horizMollify F ε (Real.exp s * p.1, Real.exp s * p.2)‖ ≤
          ‖radialMollifierRescaled δ s‖ * (‖F‖ * Cψ) := by
    intro s
    rw [ae_restrict_iff' (measurableSet_upperHalfPlaneDisk _ _ _)]
    filter_upwards [ae_norm_horizMollify_scale_le F ε s] with p hp _
    rw [norm_mul, Complex.norm_real]; exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)
  have hint_prod := integrable_disk_prod hsm hint_η (fun _ ↦ norm_nonneg _) hbound
  change ∫ p : ℝ × ℝ, halfPlaneMollify F ε δ p ∂μD = 0
  simp_rw [halfPlaneMollify_def]
  rw [integral_integral_swap hint_prod]
  have hzero : ∀ s : ℝ,
      ∫ p : ℝ × ℝ, ((radialMollifierRescaled δ s : ℝ) : ℂ) *
        horizMollify F ε (Real.exp s * p.1, Real.exp s * p.2) ∂μD = 0 := fun s ↦ by
    rw [integral_const_mul,
      setIntegral_scale_disk_eq hsm_Fε hbound_Fε s x t (q * t) ht hr0 hrt,
      show Real.exp s * (q * t) = q * (Real.exp s * t) by ring,
      setIntegral_horizMollify_disk_eq_zero F hq0 hq1 hF ε (Real.exp s * x)
        (mul_pos (Real.exp_pos s) ht),
      smul_zero, mul_zero]
  simp_rw [hzero, integral_zero]

end DiskAveragePreservation

/-! ### 4. Smoothness on the Upper Half-Plane -/

section SmoothnessAndDerivatives

/-- The `k`-th Schwartz derivative of `horizSchwartzKernel`. -/
@[expose] def horizSchwartzDeriv (k : ℕ) : 𝓢(ℝ, ℂ) :=
  (SchwartzMap.derivCLM ℝ ℂ)^[k] horizSchwartzKernel

theorem horizSchwartzDeriv_def (k : ℕ) :
    horizSchwartzDeriv k = (SchwartzMap.derivCLM ℝ ℂ)^[k] horizSchwartzKernel := rfl

/-- If `tsupport f ⊆ S` and `x ∉ S`, then `f x = 0`. -/
theorem notMem_tsupport_eq_zero {f : ℝ → ℝ} {S : Set ℝ}
    (hsub : tsupport f ⊆ S) {x : ℝ} (hx : x ∉ S) : f x = 0 := by
  by_contra hne
  exact hx (hsub (subset_tsupport f (Function.mem_support.mpr hne)))

private lemma horizSchwartzDeriv_apply (k : ℕ) :
    (horizSchwartzDeriv k : ℝ → ℂ) = iteratedDeriv k (horizSchwartzKernel : ℝ → ℂ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [horizSchwartzDeriv_def, Function.iterate_succ_apply', iteratedDeriv_succ, ← ih]
    ext x; rfl

/-- Scaling formula for iterated derivatives of `horizKernelRescaled ε`. -/
theorem iteratedDeriv_horizKernelRescaled (ε : ℝ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (horizKernelRescaled ε) x =
      ((ε⁻¹ : ℝ) : ℂ) ^ (k + 1) * horizSchwartzDeriv k (x / ε) := by
  induction k generalizing x with
  | zero => simp [horizSchwartzDeriv_def]
  | succ k ih =>
    rw [iteratedDeriv_succ, funext ih]
    have hd0 : HasDerivAt (horizSchwartzDeriv k : ℝ → ℂ)
        (deriv (horizSchwartzDeriv k : ℝ → ℂ) (x / ε)) (x / ε) :=
      (horizSchwartzDeriv k).differentiableAt.hasDerivAt
    have hd : HasDerivAt (fun z : ℝ ↦ ((ε⁻¹ : ℝ) : ℂ) ^ (k + 1) * horizSchwartzDeriv k (z / ε))
        (((ε⁻¹ : ℝ) : ℂ) ^ (k + 1) * ((1 / ε : ℝ) • deriv (horizSchwartzDeriv k : ℝ → ℂ) (x / ε)))
        x :=
      (hd0.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id' x).div_const ε)).const_mul
        (((ε⁻¹ : ℝ) : ℂ) ^ (k + 1))
    rw [hd.deriv]
    have hsucc : (horizSchwartzDeriv (k + 1) : ℝ → ℂ) (x / ε) =
        deriv (horizSchwartzDeriv k : ℝ → ℂ) (x / ε) := by
      rw [horizSchwartzDeriv_apply, iteratedDeriv_succ, ← horizSchwartzDeriv_apply]
    simp only [hsucc, Complex.real_smul, Complex.ofReal_inv, pow_succ, one_div]
    ring

private lemma integrable_iteratedDeriv_horizKernel {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    Integrable (iteratedDeriv k (horizKernelRescaled ε)) := by
  have heq : iteratedDeriv k (horizKernelRescaled ε) =
      fun x : ℝ ↦ ((ε⁻¹ : ℝ) : ℂ) ^ (k + 1) * (horizSchwartzDeriv k : ℝ → ℂ) (ε⁻¹ * x) := by
    ext x; rw [iteratedDeriv_horizKernelRescaled, div_eq_inv_mul]
  rw [heq]
  exact ((horizSchwartzDeriv k).integrable.comp_mul_left' (inv_ne_zero hε.ne')).const_mul _

private lemma decay_sq_iteratedDeriv_horizKernel {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∃ C > 0, ∀ z : ℝ, (1 + z ^ 2) * ‖iteratedDeriv k (horizKernelRescaled ε) z‖ ≤ C := by
  rcases SchwartzMap.decay (horizSchwartzDeriv k) 0 0 with ⟨C0, _, h0⟩
  rcases SchwartzMap.decay (horizSchwartzDeriv k) 2 0 with ⟨C2, _, h2⟩
  let scale : ℝ := |ε⁻¹| ^ (k + 1)
  have hscale : 0 < scale := pow_pos (abs_pos.mpr (inv_ne_zero hε.ne')) _
  refine ⟨scale * (C0 + ε ^ 2 * C2), mul_pos hscale (by positivity), fun z ↦ ?_⟩
  have h0u : ‖horizSchwartzDeriv k (z / ε)‖ ≤ C0 := by
    simpa [norm_iteratedFDeriv_zero] using h0 (z / ε)
  have h2u : (z / ε) ^ 2 * ‖horizSchwartzDeriv k (z / ε)‖ ≤ C2 := by
    have := h2 (z / ε); rwa [Real.norm_eq_abs, sq_abs, norm_iteratedFDeriv_zero] at this
  rw [iteratedDeriv_horizKernelRescaled, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hz2 : z ^ 2 * ‖horizSchwartzDeriv k (z / ε)‖ ≤ ε ^ 2 * C2 := by
    rw [show z ^ 2 = ε ^ 2 * (z / ε) ^ 2 by field_simp [hε.ne'], mul_assoc]
    exact mul_le_mul_of_nonneg_left h2u (sq_nonneg ε)
  have hsum : (1 + z ^ 2) * ‖horizSchwartzDeriv k (z / ε)‖ ≤ C0 + ε ^ 2 * C2 := by
    linarith [show (1 + z ^ 2) * ‖horizSchwartzDeriv k (z / ε)‖ =
      ‖horizSchwartzDeriv k (z / ε)‖ + z ^ 2 * ‖horizSchwartzDeriv k (z / ε)‖ by ring]
  calc (1 + z ^ 2) * (scale * ‖horizSchwartzDeriv k (z / ε)‖)
      = scale * ((1 + z ^ 2) * ‖horizSchwartzDeriv k (z / ε)‖) := by ring
    _ ≤ scale * (C0 + ε ^ 2 * C2) := mul_le_mul_of_nonneg_left hsum hscale.le

/-- Horizontal convolution of the `k`-th derivative of `horizKernelRescaled ε` with the slice
`y ↦ F (y, v)`. -/
@[expose] def horizSliceDeriv (F : Lp ℂ ∞ upperHalfPlaneMeasure) (ε : ℝ) (k : ℕ) (v u : ℝ) : ℂ :=
  ∫ y : ℝ, iteratedDeriv k (horizKernelRescaled ε) (u - y) * (F : ℝ × ℝ → ℂ) (y, v)

theorem horizSliceDeriv_def (F : Lp ℂ ∞ upperHalfPlaneMeasure) (ε : ℝ) (k : ℕ) (v u : ℝ) :
    horizSliceDeriv F ε k v u =
      ∫ y : ℝ, iteratedDeriv k (horizKernelRescaled ε) (u - y) * (F : ℝ × ℝ → ℂ) (y, v) := rfl

@[simp]
theorem horizSliceDeriv_apply (F : Lp ℂ ∞ upperHalfPlaneMeasure) (ε : ℝ) (k : ℕ) (v u : ℝ) :
    horizSliceDeriv F ε k v u =
      ∫ y : ℝ, iteratedDeriv k (horizKernelRescaled ε) (u - y) * (F : ℝ × ℝ → ℂ) (y, v) := rfl

/-- At `k = 0`, `horizSliceDeriv F ε 0 v u` equals `horizMollify F ε (u, v)`. -/
theorem horizSliceDeriv_zero_eq (F : Lp ℂ ∞ upperHalfPlaneMeasure) (ε v u : ℝ) :
    horizSliceDeriv F ε 0 v u = horizMollify F ε (u, v) := by
  rw [horizSliceDeriv_def, horizMollify_apply]
  simp only [iteratedDeriv_zero]
  have h := integral_sub_left_eq_self
    (fun b : ℝ ↦ horizKernelRescaled ε (u - b) * (F : ℝ × ℝ → ℂ) (b, v)) volume u
  simpa [sub_sub_cancel] using h.symm

/-- Continuity of `iteratedDeriv k (horizKernelRescaled ε)`. -/
theorem continuous_iteratedDeriv_horizKernel (ε : ℝ) (k : ℕ) :
    Continuous (iteratedDeriv k (horizKernelRescaled ε)) := by
  rw [funext (iteratedDeriv_horizKernelRescaled ε k)]
  exact continuous_const.mul ((horizSchwartzDeriv k).continuous.comp (continuous_id.div_const ε))

/-- Uniform slice bound on `horizSliceDeriv F ε k v u`. -/
theorem norm_horizSliceDeriv_le (F : Lp ℂ ∞ upperHalfPlaneMeasure) {ε : ℝ} (hε : 0 < ε)
    (k : ℕ) {v : ℝ} (hv : ∀ᵐ y : ℝ, ‖(F : ℝ × ℝ → ℂ) (y, v)‖ ≤ ‖F‖) (u : ℝ) :
    ‖horizSliceDeriv F ε k v u‖ ≤ ‖F‖ * ∫ b : ℝ, ‖iteratedDeriv k (horizKernelRescaled ε) b‖ := by
  rw [horizSliceDeriv_def]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hsm : StronglyMeasurable
      (fun y : ℝ ↦ iteratedDeriv k (horizKernelRescaled ε) (u - y) * (F : ℝ × ℝ → ℂ) (y, v)) :=
    ((continuous_iteratedDeriv_horizKernel ε k).comp
      (continuous_const.sub continuous_id)).stronglyMeasurable.mul
      ((Lp.stronglyMeasurable F).comp_measurable (measurable_id.prodMk measurable_const))
  have hint_b : Integrable (fun y : ℝ ↦ ‖iteratedDeriv k (horizKernelRescaled ε) (u - y)‖ * ‖F‖) :=
    ((measurePreserving_sub_left_real u).integrable_comp_emb
      (MeasurableEquiv.subLeft u).measurableEmbedding |>.mpr
        (integrable_iteratedDeriv_horizKernel hε k).norm).mul_const ‖F‖
  have hint_a : Integrable
      (fun y : ℝ ↦ ‖iteratedDeriv k (horizKernelRescaled ε) (u - y) * (F : ℝ × ℝ → ℂ) (y, v)‖) := by
    refine hint_b.mono' (StronglyMeasurable.norm hsm).aestronglyMeasurable ?_
    filter_upwards [hv] with y hy
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
    exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  calc ∫ y : ℝ, ‖iteratedDeriv k (horizKernelRescaled ε) (u - y) * (F : ℝ × ℝ → ℂ) (y, v)‖
      ≤ ∫ y : ℝ, ‖iteratedDeriv k (horizKernelRescaled ε) (u - y)‖ * ‖F‖ := by
        refine integral_mono_ae hint_a hint_b ?_
        filter_upwards [hv] with y hy
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
    _ = ‖F‖ * ∫ b : ℝ, ‖iteratedDeriv k (horizKernelRescaled ε) b‖ := by
        rw [integral_mul_const, mul_comm,
          integral_sub_left_eq_self (fun b ↦ ‖iteratedDeriv k (horizKernelRescaled ε) b‖) volume u]

/-- Horizontal differentiability of `horizSliceDeriv F ε k v`. -/
theorem hasDerivAt_horizSliceDeriv (F : Lp ℂ ∞ upperHalfPlaneMeasure) {ε : ℝ} (hε : 0 < ε)
    (k : ℕ) {v : ℝ} (hv : ∀ᵐ y : ℝ, ‖(F : ℝ × ℝ → ℂ) (y, v)‖ ≤ ‖F‖) (u : ℝ) :
    HasDerivAt (horizSliceDeriv F ε k v) (horizSliceDeriv F ε (k + 1) v u) u := by
  rcases decay_sq_iteratedDeriv_horizKernel hε (k + 1) with ⟨C, _, hdecay⟩
  let R0 : ℝ := 2 * (1 + (|u| + 1) ^ 2) * C * ‖F‖
  have hF_meas : ∀ w : ℝ, AEStronglyMeasurable
      (fun y : ℝ ↦ iteratedDeriv k (horizKernelRescaled ε) (w - y) * (F : ℝ × ℝ → ℂ) (y, v))
      volume := fun _ ↦
    (((continuous_iteratedDeriv_horizKernel ε k).comp
      (continuous_const.sub continuous_id)).stronglyMeasurable.mul
      ((Lp.stronglyMeasurable F).comp_measurable
        (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  have hF_int : Integrable
      (fun y : ℝ ↦ iteratedDeriv k (horizKernelRescaled ε) (u - y) * (F : ℝ × ℝ → ℂ) (y, v)) := by
    have hb : Integrable (fun y : ℝ ↦ ‖iteratedDeriv k (horizKernelRescaled ε) (u - y)‖ * ‖F‖) :=
      ((measurePreserving_sub_left_real u).integrable_comp_emb
        (MeasurableEquiv.subLeft u).measurableEmbedding |>.mpr
          (integrable_iteratedDeriv_horizKernel hε k).norm).mul_const ‖F‖
    refine hb.mono' (hF_meas u) ?_
    filter_upwards [hv] with y hy
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  have hF'_meas : AEStronglyMeasurable
      (fun y : ℝ ↦ iteratedDeriv (k + 1) (horizKernelRescaled ε) (u - y) * (F : ℝ × ℝ → ℂ) (y, v))
      volume :=
    (((continuous_iteratedDeriv_horizKernel ε (k + 1)).comp
      (continuous_const.sub continuous_id)).stronglyMeasurable.mul
      ((Lp.stronglyMeasurable F).comp_measurable
        (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  have hbound : ∀ᵐ y : ℝ, ∀ w ∈ Ioo (u - 1) (u + 1),
      ‖iteratedDeriv (k + 1) (horizKernelRescaled ε) (w - y) * (F : ℝ × ℝ → ℂ) (y, v)‖ ≤
        R0 * (1 + y ^ 2)⁻¹ := by
    filter_upwards [hv] with y hy w hw
    have hw_abs : |w| ≤ |u| + 1 := by
      rw [mem_Ioo] at hw; rw [abs_le]
      exact ⟨by linarith [neg_abs_le u], by linarith [le_abs_self u]⟩
    have hy_sq : 1 + y ^ 2 ≤ 2 * (1 + (|u| + 1) ^ 2) * (1 + (w - y) ^ 2) := by
      have h1 : y ^ 2 ≤ 2 * (w - y) ^ 2 + 2 * w ^ 2 := by nlinarith [sq_nonneg (2 * w - y)]
      have h2 : w ^ 2 ≤ (|u| + 1) ^ 2 := by nlinarith [abs_nonneg w, sq_abs w]
      nlinarith [sq_nonneg (w - y)]
    rw [norm_mul]
    calc ‖iteratedDeriv (k + 1) (horizKernelRescaled ε) (w - y)‖ * ‖(F : ℝ × ℝ → ℂ) (y, v)‖
        ≤ ‖iteratedDeriv (k + 1) (horizKernelRescaled ε) (w - y)‖ * ‖F‖ :=
          mul_le_mul_of_nonneg_left hy (norm_nonneg _)
      _ ≤ (C * (1 + (w - y) ^ 2)⁻¹) * ‖F‖ := by
          gcongr; rw [le_mul_inv_iff₀ (by positivity), mul_comm]; exact hdecay (w - y)
      _ ≤ R0 * (1 + y ^ 2)⁻¹ := by
          rw [le_mul_inv_iff₀ (by positivity)]
          have hC1 : (1 + (w - y) ^ 2)⁻¹ * (1 + (w - y) ^ 2) = 1 := inv_mul_cancel₀ (by positivity)
          have hstep : C * (1 + (w - y) ^ 2)⁻¹ * ‖F‖ * (1 + y ^ 2) ≤
              C * ‖F‖ * (2 * (1 + (|u| + 1) ^ 2)) := by
            calc C * (1 + (w - y) ^ 2)⁻¹ * ‖F‖ * (1 + y ^ 2)
                ≤ C * (1 + (w - y) ^ 2)⁻¹ * ‖F‖ *
                    (2 * (1 + (|u| + 1) ^ 2) * (1 + (w - y) ^ 2)) := by gcongr
              _ = C * ‖F‖ * (2 * (1 + (|u| + 1) ^ 2)) *
                    ((1 + (w - y) ^ 2)⁻¹ * (1 + (w - y) ^ 2)) := by ring
              _ = C * ‖F‖ * (2 * (1 + (|u| + 1) ^ 2)) := by rw [hC1, mul_one]
          linarith [show R0 = C * ‖F‖ * (2 * (1 + (|u| + 1) ^ 2)) by simp [R0]; ring]
  have hdiff : ∀ᵐ y : ℝ, ∀ w ∈ Ioo (u - 1) (u + 1),
      HasDerivAt
        (fun z ↦ iteratedDeriv k (horizKernelRescaled ε) (z - y) * (F : ℝ × ℝ → ℂ) (y, v))
        (iteratedDeriv (k + 1) (horizKernelRescaled ε) (w - y) * (F : ℝ × ℝ → ℂ) (y, v)) w := by
    refine Eventually.of_forall fun y w _ ↦ ?_
    have hd0 : HasDerivAt (iteratedDeriv k (horizKernelRescaled ε))
        (iteratedDeriv (k + 1) (horizKernelRescaled ε) (w - y)) (w - y) := by
      rw [iteratedDeriv_succ]
      have hdiff_k : DifferentiableAt ℝ (iteratedDeriv k (horizKernelRescaled ε)) (w - y) := by
        rw [funext (iteratedDeriv_horizKernelRescaled ε k)]
        exact (((horizSchwartzDeriv k).differentiableAt).comp (w - y)
          (differentiableAt_id.div_const ε)).const_mul _
      exact hdiff_k.hasDerivAt
    have hdc := (hd0.hasFDerivAt.comp_hasDerivAt w ((hasDerivAt_id' w).sub_const y)).mul_const
      ((F : ℝ × ℝ → ℂ) (y, v))
    simpa [Function.comp_def] using hdc
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall hF_meas) hF_int hF'_meas hbound
    (integrable_inv_one_add_sq.const_mul R0) hdiff).2

private lemma contDiff_horizSliceDeriv (F : Lp ℂ ∞ upperHalfPlaneMeasure) {ε : ℝ} (hε : 0 < ε)
    {v : ℝ} (hv : ∀ᵐ y : ℝ, ‖(F : ℝ × ℝ → ℂ) (y, v)‖ ≤ ‖F‖) :
    ContDiff ℝ (⊤ : ℕ∞) (horizSliceDeriv F ε 0 v) ∧
      ∀ k : ℕ, iteratedDeriv k (horizSliceDeriv F ε 0 v) = horizSliceDeriv F ε k v := by
  have hk : ∀ k : ℕ, iteratedDeriv k (horizSliceDeriv F ε 0 v) = horizSliceDeriv F ε k v := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      ext u; exact (hasDerivAt_horizSliceDeriv F hε k hv u).deriv
  refine ⟨contDiff_of_differentiable_iteratedDeriv fun m _ ↦ ?_, hk⟩
  rw [hk m]
  exact fun u ↦ (hasDerivAt_horizSliceDeriv F hε m hv u).differentiableAt

private lemma halfPlaneMollify_eq_vIntegral (F : Lp ℂ ∞ upperHalfPlaneMeasure) (ε δ x : ℝ)
    {t : ℝ} (ht : 0 < t) :
    halfPlaneMollify F ε δ (x, t) =
      ∫ v in Ioi (0 : ℝ),
        ((radialMollifierRescaled δ (Real.log (v / t)) * v⁻¹ : ℝ) : ℂ) *
          horizSliceDeriv F ε 0 v ((v / t) * x) := by
  have himg : (fun s : ℝ ↦ Real.exp s * t) '' univ = Ioi (0 : ℝ) := by
    ext v; simp only [mem_image, mem_univ, true_and, mem_Ioi]
    refine ⟨?_, fun hv ↦ ⟨Real.log (v / t), ?_⟩⟩
    · rintro ⟨s, rfl⟩; exact mul_pos (Real.exp_pos s) ht
    · rw [Real.exp_log (div_pos hv ht), div_mul_cancel₀ _ ht.ne']
  have hinj : InjOn (fun s : ℝ ↦ Real.exp s * t) univ := fun _ _ _ _ h ↦
    Real.exp_injective (mul_right_cancel₀ ht.ne' h)
  have hderiv : ∀ s ∈ (univ : Set ℝ),
      HasDerivWithinAt (fun u : ℝ ↦ Real.exp u * t) (Real.exp s * t) univ s := fun s _ ↦
    ((Real.hasDerivAt_exp s).mul_const t).hasDerivWithinAt
  rw [halfPlaneMollify_apply, ← himg,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv hinj,
    Measure.restrict_univ]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  have hes : 0 < Real.exp s * t := mul_pos (Real.exp_pos s) ht
  rw [abs_of_pos hes, mul_div_cancel_right₀ _ ht.ne', Real.log_exp, horizSliceDeriv_zero_eq,
    Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_inv,
    ← mul_assoc, ← mul_assoc]
  have hcancel : ((Real.exp s : ℝ) : ℂ) * (t : ℂ) *
      (((Real.exp s : ℝ) : ℂ) * (t : ℂ))⁻¹ = 1 :=
    mul_inv_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero s))
      (Complex.ofReal_ne_zero.mpr ht.ne'))
  rw [Complex.ofReal_mul, mul_inv]
  linear_combination -((radialMollifierRescaled δ s : ℝ) : ℂ) *
    horizMollify F ε (Real.exp s * x, Real.exp s * t) * hcancel

private lemma halfPlaneMollify_eq_Icc_vIntegral (F : Lp ℂ ∞ upperHalfPlaneMeasure) (ε : ℝ) {δ : ℝ}
    (hδ : 0 < δ) {a b : ℝ} (ha : 0 < a) {x t : ℝ} (ht : t ∈ Ioo a b) :
    halfPlaneMollify F ε δ (x, t) =
      ∫ v in Icc (a * Real.exp (-δ)) (b * Real.exp δ),
        ((radialMollifierRescaled δ (Real.log (v / t)) * v⁻¹ : ℝ) : ℂ) *
          horizSliceDeriv F ε 0 v ((v / t) * x) := by
  have ht0 : 0 < t := lt_trans ha ht.1
  rw [halfPlaneMollify_eq_vIntegral F ε δ x ht0, ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  by_cases hv : 0 < v
  · rw [indicator_of_mem hv]
    by_cases hvIcc : v ∈ Icc (a * Real.exp (-δ)) (b * Real.exp δ)
    · rw [indicator_of_mem hvIcc]
    · rw [indicator_of_notMem hvIcc]
      have hnot : radialMollifierRescaled δ (Real.log (v / t)) = 0 := by
        refine notMem_tsupport_eq_zero (tsupport_radialMollifierRescaled_subset hδ) fun hIoo ↦ ?_
        rw [mem_Ioo, Real.lt_log_iff_exp_lt (div_pos hv ht0),
          Real.log_lt_iff_lt_exp (div_pos hv ht0), lt_div_iff₀ ht0, div_lt_iff₀ ht0] at hIoo
        exact hvIcc ⟨by nlinarith [ht.1, Real.exp_pos (-δ)], by nlinarith [ht.2, Real.exp_pos δ]⟩
      rw [hnot, zero_mul, Complex.ofReal_zero, zero_mul]
  · rw [indicator_of_notMem hv, indicator_of_notMem]
    intro hmem; linarith [mul_pos ha (Real.exp_pos (-δ)), hmem.1]

private lemma exists_bound_iteratedFDeriv_slice {G : (ℝ × ℝ) × ℝ → ℂ} {U' : Set (ℝ × ℝ)}
    {Kv' : Set ℝ} {KU : Set (ℝ × ℝ)} {Kv : Set ℝ} (hU' : IsOpen U') (hKv' : IsOpen Kv')
    (hKU : IsCompact KU) (hKv : IsCompact Kv) (hKU_sub : KU ⊆ U') (hKv_sub : Kv ⊆ Kv')
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G (U' ×ˢ Kv')) (j : ℕ) :
    ∃ M > 0, ∀ q ∈ KU, ∀ v ∈ Kv, ‖iteratedFDeriv ℝ j (fun r ↦ G (r, v)) q‖ ≤ M := by
  have hW : IsOpen (U' ×ˢ Kv') := hU'.prod hKv'
  have hcont : ContinuousOn (fun pv : (ℝ × ℝ) × ℝ ↦ ‖iteratedFDeriv ℝ j G pv‖) (KU ×ˢ Kv) := by
    refine ContinuousOn.norm ?_
    have h1 := ContDiffOn.continuousOn_iteratedFDerivWithin hG (m := j)
      (WithTop.coe_le_coe.mpr le_top) hW.uniqueDiffOn
    exact (h1.mono (Set.prod_mono hKU_sub hKv_sub)).congr fun pv hpv ↦
      (iteratedFDerivWithin_of_isOpen j hW (Set.prod_mono hKU_sub hKv_sub hpv)).symm
  rcases (hKU.prod hKv).exists_bound_of_continuousOn hcont with ⟨M0, hM0⟩
  refine ⟨max M0 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun q hq v hv ↦ ?_⟩
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × ℝ := ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ
  let Wv : Set ((ℝ × ℝ) × ℝ) := (fun pv : (ℝ × ℝ) × ℝ ↦ (pv.1, pv.2 + v)) ⁻¹' (U' ×ˢ Kv')
  have hWv_open : IsOpen Wv :=
    hW.preimage (continuous_fst.prodMk (continuous_snd.add continuous_const))
  have hGv : ContDiffOn ℝ (⊤ : ℕ∞) (fun pv : (ℝ × ℝ) × ℝ ↦ G (pv.1, pv.2 + v)) Wv :=
    hG.comp ((contDiff_fst (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ)).prodMk
      ((contDiff_snd (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ)).add contDiff_const)).contDiffOn
      (fun _ hpv ↦ hpv)
  have hq_pre : q ∈ L ⁻¹' Wv := by
    change (q, (0 : ℝ) + v) ∈ U' ×ˢ Kv'; rw [zero_add]; exact ⟨hKU_sub hq, hKv_sub hv⟩
  have hiter := L.iteratedFDerivWithin_comp_right hGv
    hWv_open.uniqueDiffOn (hWv_open.preimage L.continuous).uniqueDiffOn hq_pre
    (i := j) (WithTop.coe_le_coe.mpr le_top)
  have hnorm_le : ‖iteratedFDeriv ℝ j (fun r ↦ G (r, v)) q‖ ≤ ‖iteratedFDeriv ℝ j G (q, v)‖ := by
    have hcomp_eq : (fun r ↦ G (r, v)) = (fun pv : (ℝ × ℝ) × ℝ ↦ G (pv.1, pv.2 + v)) ∘ L := by
      ext r; simp [L]
    rw [← iteratedFDerivWithin_of_isOpen j (hWv_open.preimage L.continuous) hq_pre, hcomp_eq, hiter]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hprod_le : (∏ _ : Fin j, ‖L‖) ≤ 1 := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ (ℝ × ℝ) ℝ)
    have hshift : iteratedFDerivWithin ℝ j (fun pv : (ℝ × ℝ) × ℝ ↦ G (pv.1, pv.2 + v)) Wv (L q) =
        iteratedFDeriv ℝ j G (q, v) := by
      rw [iteratedFDerivWithin_of_isOpen j hWv_open hq_pre,
        show (fun pv : (ℝ × ℝ) × ℝ ↦ G (pv.1, pv.2 + v)) =
          fun pv : (ℝ × ℝ) × ℝ ↦ G (pv + ((0 : ℝ × ℝ), v)) from by ext pv; simp [Prod.add_def],
        iteratedFDeriv_comp_add_right]
      simp [L]
    rw [hshift]
    exact mul_le_of_le_one_right (norm_nonneg _) hprod_le
  have hM0_qv := hM0 (q, v) ⟨hq, hv⟩
  rw [norm_norm] at hM0_qv
  exact hnorm_le.trans (hM0_qv.trans (le_max_left _ _))

private lemma aestronglyMeasurable_iteratedFDeriv_slice {Φ : (ℝ × ℝ) → ℝ → ℂ} {U : Set (ℝ × ℝ)}
    {Kv : Set ℝ} (hU : IsOpen U) (hmeas0 : ∀ q ∈ U, AEStronglyMeasurable (Φ q) (volume.restrict Kv))
    (hae_cd : ∀ᵐ v : ℝ ∂volume.restrict Kv, ContDiffOn ℝ (⊤ : ℕ∞) (fun r ↦ Φ r v) U)
    (q : ℝ × ℝ) (hq : q ∈ U) (i : ℕ) :
    AEStronglyMeasurable (fun v ↦ iteratedFDeriv ℝ i (fun r ↦ Φ r v) q) (volume.restrict Kv) := by
  induction i generalizing q with
  | zero =>
    have heq : (fun v ↦ iteratedFDeriv ℝ 0 (fun r ↦ Φ r v) q) =
        (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) ℂ).symm ∘ (fun v ↦ Φ q v) := by
      ext v; simp [iteratedFDeriv_zero_eq_comp]
    rw [heq]
    exact (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) ℂ).symm.continuous.comp_aestronglyMeasurable
      (hmeas0 q hq)
  | succ i ih =>
    let L1 := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) ↦ ℝ × ℝ) ℂ).symm
    obtain ⟨r0, hr0_pos, hr0_ball⟩ := Metric.isOpen_iff.mp hU q hq
    obtain ⟨N0, _⟩ := exists_nat_gt (r0⁻¹)
    have hdir : ∀ e : ℝ × ℝ, ‖e‖ ≤ 1 →
        AEStronglyMeasurable
          (fun v ↦ fderiv ℝ (fun r ↦ iteratedFDeriv ℝ i (fun s ↦ Φ s v) r) q e)
          (volume.restrict Kv) := by
      intro e he
      let seq : ℕ → ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ ℝ × ℝ) ℂ :=
        fun n v ↦ ((n + N0 + 1 : ℝ) •
          (iteratedFDeriv ℝ i (fun r ↦ Φ r v) (q + ((n + N0 + 1 : ℝ)⁻¹ • e)) -
            iteratedFDeriv ℝ i (fun r ↦ Φ r v) q))
      have hseq : ∀ n : ℕ, AEStronglyMeasurable (seq n) (volume.restrict Kv) := by
        intro n
        have hn_pos : (0 : ℝ) < (n + N0 + 1 : ℝ) := by positivity
        have hq_mem : q + ((n + N0 + 1 : ℝ)⁻¹ • e) ∈ U := by
          refine hr0_ball ?_
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
          have hinv : (n + N0 + 1 : ℝ)⁻¹ < r0 := by
            rw [inv_lt_comm₀ hn_pos hr0_pos]
            have hcast : (N0 : ℝ) ≤ (n + N0 + 1 : ℝ) := by
              exact_mod_cast (by omega : N0 ≤ n + N0 + 1)
            linarith
          calc (n + N0 + 1 : ℝ)⁻¹ * ‖e‖ ≤ (n + N0 + 1 : ℝ)⁻¹ * 1 :=
                mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hn_pos.le)
            _ < r0 := by linarith
        exact ((ih (q + ((n + N0 + 1 : ℝ)⁻¹ • e)) hq_mem).sub (ih q hq)).const_smul
          (n + N0 + 1 : ℝ)
      refine aestronglyMeasurable_of_tendsto_ae Filter.atTop hseq ?_
      filter_upwards [hae_cd] with v hv
      have hfd : HasFDerivAt (iteratedFDeriv ℝ i (fun s ↦ Φ s v))
          (fderiv ℝ (iteratedFDeriv ℝ i (fun s ↦ Φ s v)) q) q :=
        (((hv.contDiffAt (hU.mem_nhds hq)).iteratedFDeriv_right
          (m := 1) (i := i) (by simp)).differentiableAt (by simp)).hasFDerivAt
      have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ •
          (iteratedFDeriv ℝ i (fun r ↦ Φ r v) (q + t • e) -
            iteratedFDeriv ℝ i (fun r ↦ Φ r v) q))
          (𝓝[≠] 0) (𝓝 (fderiv ℝ (fun r ↦ iteratedFDeriv ℝ i (fun s ↦ Φ s v) r) q e)) := by
        have hd0 : HasDerivAt (fun t : ℝ ↦ q + t • e) e 0 := by
          simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add q
        have hfd0 : HasFDerivAt (fun r ↦ iteratedFDeriv ℝ i (fun s ↦ Φ s v) r)
            (fderiv ℝ (fun r ↦ iteratedFDeriv ℝ i (fun s ↦ Φ s v) r) q) (q + (0 : ℝ) • e) := by
          simpa using hfd
        simpa [Function.comp_def] using (hfd0.comp_hasDerivAt 0 hd0).tendsto_slope_zero
      have ht_tend : Tendsto (fun n : ℕ ↦ ((n + N0 + 1 : ℝ)⁻¹)) Filter.atTop (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n ↦ inv_ne_zero (by positivity)⟩
        simpa [Function.comp_def, add_assoc] using tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right Filter.atTop (N0 + 1 : ℝ) tendsto_natCast_atTop_atTop)
      simpa [seq, Function.comp_def, inv_inv] using hlim.comp ht_tend
    let Φ_lin :
        ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ ℝ × ℝ) ℂ ×
          ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ ℝ × ℝ) ℂ →L[ℝ]
            ((ℝ × ℝ) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ ℝ × ℝ) ℂ) :=
      (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ)
        (ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ ℝ × ℝ) ℂ)
        (ContinuousLinearMap.fst ℝ ℝ ℝ)).coprod
        (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ)
          (ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ ℝ × ℝ) ℂ)
          (ContinuousLinearMap.snd ℝ ℝ ℝ))
    have hdecomp : ∀ v : ℝ,
        iteratedFDeriv ℝ (i + 1) (fun r ↦ Φ r v) q =
          L1 (Φ_lin
            (fderiv ℝ (fun r ↦ iteratedFDeriv ℝ i (fun s ↦ Φ s v) r) q (1, 0),
              fderiv ℝ (fun r ↦ iteratedFDeriv ℝ i (fun s ↦ Φ s v) r) q (0, 1))) := by
      intro v
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
      congr 1
      refine ContinuousLinearMap.ext fun h ↦ ?_
      have hh : h = h.1 • ((1 : ℝ), (0 : ℝ)) + h.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hh, map_add, map_smul, map_smul]
      simp [Φ_lin]
    rw [funext hdecomp]
    exact (L1.continuous.comp Φ_lin.continuous).comp_aestronglyMeasurable
      ((hdir (1, 0) (by simp [Prod.norm_def])).prodMk (hdir (0, 1) (by simp [Prod.norm_def])))

private lemma slice_leibniz_faadi_bound {w : ℝ × ℝ → ℂ} {g : ℝ × ℝ → ℝ} {H : ℝ → ℂ}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hw : ContDiffOn ℝ (⊤ : ℕ∞) w U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    {Cη Carg CH : ℕ → ℝ} (hCarg_pos : ∀ k, 0 < Carg k)
    (hw_le : ∀ j q, q ∈ U → ‖iteratedFDeriv ℝ j w q‖ ≤ Cη j)
    (hg_le : ∀ k q, q ∈ U → ‖iteratedFDeriv ℝ k g q‖ ≤ Carg k)
    (hH_le : ∀ k x, ‖iteratedDeriv k H x‖ ≤ CH k) (q : ℝ × ℝ) (hq : q ∈ U) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun r ↦ w r * H (g r)) q‖ ≤
      ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * Cη j *
        ((Nat.factorial (i - j) : ℝ) * (∑ k ∈ Finset.range (i - j + 1), CH k) *
          (Finset.sup' (Finset.Icc 1 (max (i - j) 1))
            ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_right _ _⟩⟩
            (fun k ↦ (Carg k) ^ (1 / (k : ℝ)) + 1)) ^ (i - j)) := by
  rw [← iteratedFDerivWithin_of_isOpen i hU hq]
  refine (norm_iteratedFDerivWithin_mul_le hw (hH.comp_contDiffOn hg)
    hU.uniqueDiffOn hq (WithTop.coe_le_coe.mpr le_top)).trans ?_
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [iteratedFDerivWithin_of_isOpen j hU hq, iteratedFDerivWithin_of_isOpen (i - j) hU hq]
  let Darg := Finset.sup' (Finset.Icc 1 (max (i - j) 1))
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_right _ _⟩⟩ (fun k ↦ (Carg k) ^ (1 / (k : ℝ)) + 1)
  have hle_comp : ‖iteratedFDeriv ℝ (i - j) (H ∘ g) q‖ ≤
      (Nat.factorial (i - j) : ℝ) * (∑ k ∈ Finset.range (i - j + 1), CH k) * Darg ^ (i - j) := by
    rw [← iteratedFDerivWithin_of_isOpen (i - j) hU hq]
    refine norm_iteratedFDerivWithin_comp_le hH.contDiffOn hg
      (WithTop.coe_le_coe.mpr le_top) uniqueDiffOn_univ hU.uniqueDiffOn (mapsTo_univ g U) hq ?_ ?_
    · intro k hk
      rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact (hH_le k (g q)).trans (Finset.single_le_sum
        (fun m _ ↦ le_trans (norm_nonneg _) (hH_le m (g q)))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
    · intro k hk1 hk2
      rw [iteratedFDerivWithin_of_isOpen k hU hq]
      have hk_mem : k ∈ Finset.Icc 1 (max (i - j) 1) :=
        Finset.mem_Icc.mpr ⟨hk1, le_trans hk2 (le_max_left _ _)⟩
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hbase : (Carg k) ^ (1 / (k : ℝ)) ≤ Darg :=
        le_trans (le_add_of_nonneg_right zero_le_one)
          (Finset.le_sup' (fun k ↦ (Carg k) ^ (1 / (k : ℝ)) + 1) hk_mem)
      calc ‖iteratedFDeriv ℝ k g q‖ ≤ Carg k := hg_le k q hq
        _ = ((Carg k) ^ (1 / (k : ℝ))) ^ k := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (hCarg_pos k).le,
              one_div_mul_cancel hk_pos.ne', Real.rpow_one]
        _ ≤ Darg ^ k := by gcongr; exact Real.rpow_nonneg (hCarg_pos k).le _
  have hCη_nn : 0 ≤ Cη j := le_trans (norm_nonneg _) (hw_le j q hq)
  calc (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j w q‖ * ‖iteratedFDeriv ℝ (i - j) (H ∘ g) q‖
      ≤ (i.choose j : ℝ) * Cη j * ‖iteratedFDeriv ℝ (i - j) (H ∘ g) q‖ := by
        have := hw_le j q hq; gcongr
    _ ≤ (i.choose j : ℝ) * Cη j *
          ((Nat.factorial (i - j) : ℝ) * (∑ k ∈ Finset.range (i - j + 1), CH k) *
            Darg ^ (i - j)) := by gcongr

private lemma contDiffOn_compact_vIntegral {U : Set (ℝ × ℝ)} {Kv : Set ℝ}
    (hU : IsOpen U) (hKv : IsCompact Kv) (Φ : (ℝ × ℝ) → ℝ → ℂ) (bound : ℕ → ℝ)
    (hmeas0 : ∀ q ∈ U, AEStronglyMeasurable (Φ q) (volume.restrict Kv))
    (hae_cd : ∀ᵐ v : ℝ ∂volume.restrict Kv, ContDiffOn ℝ (⊤ : ℕ∞) (fun r ↦ Φ r v) U)
    (hae_bound : ∀ᵐ v : ℝ ∂volume.restrict Kv,
      ∀ q ∈ U, ∀ i : ℕ, ‖iteratedFDeriv ℝ i (fun r ↦ Φ r v) q‖ ≤ bound i) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ ↦ ∫ v in Kv, Φ q v) U := by
  have hae_ft : ∀ᵐ v : ℝ ∂volume.restrict Kv,
      HasFTaylorSeriesUpToOn (⊤ : ℕ∞) (fun q ↦ Φ q v)
        (fun q m ↦ iteratedFDeriv ℝ m (fun r ↦ Φ r v) q) U := by
    filter_upwards [hae_cd] with v hv
    refine ⟨fun x _ ↦ by simp [iteratedFDeriv_zero_eq_comp], fun m _ x hx ↦ ?_,
      fun m _ ↦ (hv.continuousOn_iteratedFDerivWithin
        (WithTop.coe_le_coe.mpr le_top) hU.uniqueDiffOn).congr fun x hx ↦
          (iteratedFDerivWithin_of_isOpen m hU hx).symm⟩
    have hfd := (((hv.contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right
      (m := 1) (i := m) (by simp)).differentiableAt (by simp)).hasFDerivAt
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    change HasFDerivWithinAt _
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ ℝ × ℝ) ℂ)
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ ℝ × ℝ) ℂ).symm _)) _ _
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hfd.hasFDerivWithinAt
  exact (hasFTaylorSeriesUpToOn_integral_of_le_bound (μ := volume.restrict Kv)
    (bound := fun i _ ↦ bound i) hU
    (fun q hq i _ ↦ aestronglyMeasurable_iteratedFDeriv_slice hU hmeas0 hae_cd q hq i)
    (by filter_upwards [hae_bound] with v hv x hx i _ using hv x hx i)
    (fun i _ ↦ integrableOn_const (hs := hKv.measure_lt_top.ne) (C := bound i))
    hae_ft).contDiffOn

private lemma contDiffOn_logRatio_kernels (δ : ℝ) (U' : Set (ℝ × ℝ)) (Kv' : Set ℝ)
    (hpv_t : ∀ pv ∈ U' ×ˢ Kv', 0 < pv.1.2) (hpv_v : ∀ pv ∈ U' ×ˢ Kv', 0 < pv.2) :
    ContDiffOn ℝ (⊤ : ℕ∞)
        (fun pv : (ℝ × ℝ) × ℝ ↦
          ((radialMollifierRescaled δ (Real.log (pv.2 / pv.1.2)) * pv.2⁻¹ : ℝ) : ℂ))
        (U' ×ˢ Kv') ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun pv : (ℝ × ℝ) × ℝ ↦ (pv.2 / pv.1.2) * pv.1.1)
        (U' ×ˢ Kv') := by
  have hdiv : ContDiffOn ℝ (⊤ : ℕ∞) (fun pv : (ℝ × ℝ) × ℝ ↦ pv.2 / pv.1.2) (U' ×ˢ Kv') :=
    (contDiff_snd (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ)).contDiffOn.div
      ((contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp
        (contDiff_fst (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ))).contDiffOn
      (fun pv hpv ↦ (hpv_t pv hpv).ne')
  refine ⟨?_, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp_contDiffOn
      (((contDiff_radialMollifierRescaled δ).comp_contDiffOn
        (hdiv.log (fun pv hpv ↦ (div_pos (hpv_v pv hpv) (hpv_t pv hpv)).ne'))).mul
        ((contDiff_snd (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ)).contDiffOn.inv
          (fun pv hpv ↦ (hpv_v pv hpv).ne')))
  · exact hdiv.mul ((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp
      (contDiff_fst (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ))).contDiffOn

/-- The two-scale regularization `halfPlaneMollify F ε δ` is $C^\infty$ on `upperHalfPlaneSet`. -/
theorem contDiffOn_halfPlaneMollify (F : Lp ℂ ∞ upperHalfPlaneMeasure) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) : ContDiffOn ℝ (⊤ : ℕ∞) (halfPlaneMollify F ε δ) upperHalfPlaneSet := by
  intro p0 hp0
  rw [mem_upperHalfPlaneSet_iff] at hp0
  let a : ℝ := p0.2 / 2
  let b : ℝ := p0.2 + 1
  let U : Set (ℝ × ℝ) := Ioo (-|p0.1| - 1) (|p0.1| + 1) ×ˢ Ioo a b
  let U' : Set (ℝ × ℝ) := Ioo (-|p0.1| - 2) (|p0.1| + 2) ×ˢ Ioo (a / 2) (b + 1)
  let KU : Set (ℝ × ℝ) := Icc (-|p0.1| - 1) (|p0.1| + 1) ×ˢ Icc a b
  let Kv : Set ℝ := Icc (a * Real.exp (-δ)) (b * Real.exp δ)
  let Kv' : Set ℝ := Ioo (a * Real.exp (-δ) / 2) (b * Real.exp δ + 1)
  have ha : 0 < a := half_pos hp0
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hU'_open : IsOpen U' := isOpen_Ioo.prod isOpen_Ioo
  have hKv'_open : IsOpen Kv' := isOpen_Ioo
  have hKU_comp : IsCompact KU := isCompact_Icc.prod isCompact_Icc
  have hKv_comp : IsCompact Kv := isCompact_Icc
  have hp0U : p0 ∈ U := ⟨⟨by linarith [neg_abs_le p0.1], by linarith [le_abs_self p0.1]⟩,
    ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩⟩
  have hU_KU : U ⊆ KU := Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hKU_U' : KU ⊆ U' := Set.prod_mono
    (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hKv_Kv' : Kv ⊆ Kv' := fun v hv ↦
    ⟨by linarith [mul_pos ha (Real.exp_pos (-δ)), hv.1], by linarith [hv.2]⟩
  obtain ⟨hη_cd, harg_cd⟩ := contDiffOn_logRatio_kernels δ U' Kv'
    (fun pv hpv ↦ lt_trans (half_pos ha) hpv.1.2.1)
    (fun pv hpv ↦ lt_trans (half_pos (mul_pos ha (Real.exp_pos (-δ)))) hpv.2.1)
  have hargC_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun pv : (ℝ × ℝ) × ℝ ↦ (((pv.2 / pv.1.2) * pv.1.1 : ℝ) : ℂ)) (U' ×ˢ Kv') :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn harg_cd
  have harg_bound : ∀ m : ℕ, ∃ Carg > 0, ∀ q ∈ KU, ∀ v ∈ Kv,
      ‖iteratedFDeriv ℝ m (fun r : ℝ × ℝ ↦ (v / r.2) * r.1) q‖ ≤ Carg := fun m ↦ by
    rcases exists_bound_iteratedFDeriv_slice hU'_open hKv'_open hKU_comp hKv_comp
      hKU_U' hKv_Kv' hargC_cd m with ⟨M, hM, hle⟩
    refine ⟨M, hM, fun q hq v hv ↦ ?_⟩
    have hcd_q : ContDiffAt ℝ (⊤ : ℕ∞) (fun r : ℝ × ℝ ↦ (v / r.2) * r.1) q :=
      (harg_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun r hr ↦ ⟨hr, hKv_Kv' hv⟩)).contDiffAt (hU'_open.mem_nhds (hKU_U' hq))
    rw [← Complex.ofRealLI.norm_iteratedFDeriv_comp_left hcd_q (WithTop.coe_le_coe.mpr le_top)]
    exact hle q hq v hv
  choose Cη _ hCη_le using fun j ↦
    exists_bound_iteratedFDeriv_slice hU'_open hKv'_open hKU_comp hKv_comp hKU_U' hKv_Kv' hη_cd j
  choose Carg hCarg hCarg_le using harg_bound
  let CH : ℕ → ℝ := fun k ↦ ‖F‖ * ∫ b : ℝ, ‖iteratedDeriv k (horizKernelRescaled ε) b‖
  let bound : ℕ → ℝ := fun i ↦ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * Cη j *
    ((Nat.factorial (i - j) : ℝ) * (∑ k ∈ Finset.range (i - j + 1), CH k) *
      (Finset.sup' (Finset.Icc 1 (max (i - j) 1))
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_right _ _⟩⟩
        (fun k ↦ (Carg k) ^ (1 / (k : ℝ)) + 1)) ^ (i - j))
  let Φ : (ℝ × ℝ) → ℝ → ℂ := fun q v ↦
    ((radialMollifierRescaled δ (Real.log (v / q.2)) * v⁻¹ : ℝ) : ℂ) *
      horizSliceDeriv F ε 0 v ((v / q.2) * q.1)
  have hae_v : ∀ᵐ v : ℝ ∂volume.restrict Kv,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun r ↦ Φ r v) U ∧
        ∀ q ∈ U, ∀ i : ℕ, ‖iteratedFDeriv ℝ i (fun r ↦ Φ r v) q‖ ≤ bound i := by
    have hae0 := ae_norm_le_of_upperHalfPlane F
    rw [ae_restrict_iff' measurableSet_Icc]
    rw [ae_restrict_iff' measurableSet_Ioi] at hae0
    filter_upwards [hae0] with v hv hvKv
    have hv0 : 0 < v := lt_of_lt_of_le (mul_pos ha (Real.exp_pos (-δ))) hvKv.1
    rcases contDiff_horizSliceDeriv F hε (hv hv0) with ⟨hcd_H, hderiv_H⟩
    have hη_v : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun r : ℝ × ℝ ↦ ((radialMollifierRescaled δ (Real.log (v / r.2)) * v⁻¹ : ℝ) : ℂ)) U :=
      (hη_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun r hr ↦ ⟨hr, hKv_Kv' hvKv⟩)).mono (hU_KU.trans hKU_U')
    have harg_v : ContDiffOn ℝ (⊤ : ℕ∞) (fun r : ℝ × ℝ ↦ (v / r.2) * r.1) U :=
      (harg_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun r hr ↦ ⟨hr, hKv_Kv' hvKv⟩)).mono (hU_KU.trans hKU_U')
    refine ⟨hη_v.mul (hcd_H.comp_contDiffOn harg_v), fun q hq i ↦ ?_⟩
    exact slice_leibniz_faadi_bound hU_open hη_v harg_v hcd_H hCarg
      (fun j r hr ↦ hCη_le j r (hU_KU hr) v hvKv) (fun k r hr ↦ hCarg_le k r (hU_KU hr) v hvKv)
      (fun k y ↦ by rw [hderiv_H k]; exact norm_horizSliceDeriv_le F hε k (hv hv0) y)
      q hq i
  have hmeas0 : ∀ q ∈ U, AEStronglyMeasurable (Φ q) (volume.restrict Kv) := fun q _ ↦ by
    have hsm_H : StronglyMeasurable (fun v : ℝ ↦ horizSliceDeriv F ε 0 v ((v / q.2) * q.1)) :=
      (((continuous_iteratedDeriv_horizKernel ε 0).stronglyMeasurable.comp_measurable
        ((by fun_prop : Measurable (fun v : ℝ ↦ (v / q.2) * q.1)).comp measurable_snd
          |>.sub measurable_fst)).mul (Lp.stronglyMeasurable F)).integral_prod_left'
    have hsm_η : StronglyMeasurable
        (fun v : ℝ ↦ ((radialMollifierRescaled δ (Real.log (v / q.2)) * v⁻¹ : ℝ) : ℂ)) :=
      (Complex.measurable_ofReal.comp
        (((contDiff_radialMollifierRescaled δ).continuous.measurable.comp
          (Real.measurable_log.comp (measurable_id.div_const q.2))).mul
            measurable_inv)).stronglyMeasurable
    exact (hsm_η.mul hsm_H).aestronglyMeasurable.restrict
  have hcd_int := contDiffOn_compact_vIntegral hU_open hKv_comp Φ bound hmeas0
    (by filter_upwards [hae_v] with v hv using hv.1)
    (by filter_upwards [hae_v] with v hv using hv.2)
  have hcd_U : ContDiffOn ℝ (⊤ : ℕ∞) (halfPlaneMollify F ε δ) U :=
    hcd_int.congr fun p hp ↦ halfPlaneMollify_eq_Icc_vIntegral F ε hδ ha (x := p.1) hp.2
  exact (hcd_U.contDiffAt (hU_open.mem_nhds hp0U)).contDiffWithinAt

end SmoothnessAndDerivatives

end Papers.arxiv_2609_24614
