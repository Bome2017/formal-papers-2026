module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Poland, Gordon Rogelberg, "Maximally
   heavy dynamics in the causal diamond", arXiv:2603.28853 (v1),
   https://arxiv.org/abs/2603.28853v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LargeDeviations.GartnerEllisSupport
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2603_28853.Defs

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Convolution Condition, Coherent State Decomposition, and Coherent State Rate Functions

This module formalizes finite-dimension pullback symmetries, Gaussian smoothing kernels, the Fourier
convolution theorem, the Gaussian-smoothed measure convolution condition, the canonical coherent
state kernel and positive radial monomial decomposition, asymptotic torus equivalence of exact and
coherent-state correlators, and global and $\alpha$-local coherent-state rate functions from
`arXiv:2603.28853v1`, under standard Lean axioms.

## Main declarations

- `gaussian1D`, `gaussian2D`, `convolution_theorem`: Gaussian kernels and Fourier convolution.
- `gaussianSmoothDensity`, `HasConvolutionCondition`, `charFun_tendsto_of_convolutionCondition`,
  `tendsto_rescaledMeasure_of_convolutionCondition`: smoothed measure densities and $L^1$ condition.
- `coherentStateKernel`, `coherentRadialCoeff`, `coherentSelfDualWeight`,
  `coherentStateCorrelatorRho`, `coherentStateOPEMeasure`, `coherentState_asymptotic_equivalence`:
  canonical kernel uniqueness, positive radial series, OPE measure, and torus equivalence.
- `coherentStateRateFn_eq_supportFunction_convexHull`, `coherentStateRateFn_eq_supportFunction`,
  `tendsto_coherentStateRateFn_of_isCompact_support`,
  `IsClassicalMeasure.tendsto_coherentStateRateFn`, `coherentStateRateFn_mono_of_convexHull_subset`,
  `IsClassicalMeasure.tendsto_alphaLocal_coherentStateRateFn`: support-function bridge and rate
  limits.

## Source correspondence

- `\label{pointwiseconvergence1}`, `\label{convthm}`, `\label{convolutioncond}`,
  `\label{pointwiseasymptoticconvergence}`, `\label{convolutioncondproof}`: `gaussian1D`,
  `gaussian2D`, `convolution_theorem`, `gaussianSmoothDensity`, `HasConvolutionCondition`,
  `charFun_tendsto_of_convolutionCondition`.
- `\label{coherentstatedecomp}`, `\label{psidecomp}`, `\label{decompconst}`,
  `\label{nuhbarexact}`, `\label{cohstatedecompthm}`, `\label{cohstatevsexact}`,
  `\label{cohstatedecompthmproof}`: `coherentStateKernel`, `coherentRadialCoeff`,
  `coherentSelfDualWeight`, `coherentStateCorrelatorRho`, `coherentStateOPEMeasure`,
  `coherentState_asymptotic_equivalence`.
- `\label{ratefunctioncompute}`, `\label{corollaryofcohstateratefunction}`,
  `\label{localratefunctions}`: `coherentStateRateFn_eq_supportFunction_convexHull`,
  `IsClassicalMeasure.tendsto_coherentStateRateFn`, `coherentStateRateFn_mono_of_convexHull_subset`,
  `IsClassicalMeasure.tendsto_alphaLocal_coherentStateRateFn`.
-/

public section

namespace Papers.arxiv_2603_28853

open Filter Function MeasureTheory Polynomial Real Set TopologicalSpace Topology
open scoped Real InnerProductSpace ENNReal FourierTransform Convolution

/-! ### 1. Pullback measure symmetries, Gaussian kernels, and the convolution theorem -/

/-- Rescaled anti-diagonal reflection $\mathcal{R}_\Delta(\boldsymbol{h}) =
(\sqrt{2}\Delta - h_1, \sqrt{2}\Delta - h_0)$ on $\mathbb{R}^2$. -/
noncomputable def reflRDim (Δ : ℝ) (h : R2) : R2 :=
  vec2 (Real.sqrt 2 * Δ - h 1) (Real.sqrt 2 * Δ - h 0)
theorem reflRDim_def (Δ : ℝ) :
    reflRDim Δ = fun h : R2 ↦ vec2 (Real.sqrt 2 * Δ - h 1) (Real.sqrt 2 * Δ - h 0) := by rfl
@[simp, grind =] theorem reflRDim_apply (Δ : ℝ) (h : R2) :
    reflRDim Δ h = vec2 (Real.sqrt 2 * Δ - h 1) (Real.sqrt 2 * Δ - h 0) := by rfl
theorem reflRDim_zero_coord (Δ : ℝ) (h : R2) :
    reflRDim Δ h 0 = Real.sqrt 2 * Δ - h 1 := by rw [reflRDim_apply, vec2_zero]
theorem reflRDim_one_coord (Δ : ℝ) (h : R2) :
    reflRDim Δ h 1 = Real.sqrt 2 * Δ - h 0 := by rw [reflRDim_apply, vec2_one]
theorem continuous_reflRDim (Δ : ℝ) : Continuous (reflRDim Δ) :=
  Continuous.vec2_mk (continuous_const.sub (PiLp.continuous_apply 2 _ 1))
    (continuous_const.sub (PiLp.continuous_apply 2 _ 0))
theorem measurable_reflRDim (Δ : ℝ) : Measurable (reflRDim Δ) := (continuous_reflRDim Δ).measurable

/-- Compact support $\mathrm{supp}(\mu_\Delta) \subseteq [0, \sqrt{2}\Delta]^2$ of the
finite-dimension pullback of a classical measure. -/
theorem IsClassicalMeasure.pullbackMeasure_support_subset {ν : ProbabilityMeasure R2}
    (hν : IsClassicalMeasure ν) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    (pullbackMeasure ν Δ).support ⊆
      {h : R2 | h 0 ∈ Set.Icc 0 (Real.sqrt 2 * Δ) ∧ h 1 ∈ Set.Icc 0 (Real.sqrt 2 * Δ)} := by
  obtain ⟨hν_supp, _, _⟩ := isClassicalMeasure_iff.mp hν
  have hcl : IsClosed
      {h : R2 | h 0 ∈ Set.Icc 0 (Real.sqrt 2 * Δ) ∧ h 1 ∈ Set.Icc 0 (Real.sqrt 2 * Δ)} :=
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))
  apply Measure.support_subset_of_isClosed hcl
  rw [mem_ae_iff, pullbackMeasure_def,
    Measure.map_apply (continuous_const_smul Δ).measurable hcl.measurableSet.compl]
  refine measure_mono_null ?_ hν_supp; intro η hη hsq
  rw [mem_classicalSquare_iff] at hsq; apply hη
  simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, Set.mem_Icc]
  exact ⟨⟨mul_nonneg hΔ hsq.1.1, by nlinarith [hsq.1.2]⟩,
    ⟨mul_nonneg hΔ hsq.2.1, by nlinarith [hsq.2.2]⟩⟩

/-- Chiral symmetry $\mathcal{C}_\sharp \mu_\Delta = \mu_\Delta$ of the pullback measure. -/
theorem IsClassicalMeasure.pullbackMeasure_chiral {ν : ProbabilityMeasure R2}
    (hν : IsClassicalMeasure ν) (Δ : ℝ) :
    (pullbackMeasure ν Δ).map chiralSwap = pullbackMeasure ν Δ := by
  obtain ⟨_, _, hν_chiral⟩ := isClassicalMeasure_iff.mp hν
  rw [pullbackMeasure_def,
    Measure.map_map measurable_chiralSwap (continuous_const_smul Δ).measurable,
    show chiralSwap ∘ (fun η : R2 ↦ Δ • η) = (fun η : R2 ↦ Δ • η) ∘ chiralSwap from
      funext (chiralSwap_smul Δ),
    ← Measure.map_map (continuous_const_smul Δ).measurable measurable_chiralSwap, hν_chiral]

/-- Reflection symmetry $(\mathcal{R}_\Delta)_\sharp \mu_\Delta = \mu_\Delta$ of the pullback. -/
theorem IsClassicalMeasure.pullbackMeasure_refl {ν : ProbabilityMeasure R2}
    (hν : IsClassicalMeasure ν) (Δ : ℝ) :
    (pullbackMeasure ν Δ).map (reflRDim Δ) = pullbackMeasure ν Δ := by
  obtain ⟨_, hν_refl, _⟩ := isClassicalMeasure_iff.mp hν
  have hcomm : reflRDim Δ ∘ (fun η : R2 ↦ Δ • η) = (fun η : R2 ↦ Δ • η) ∘ reflR := by
    ext η i; fin_cases i <;> simp [reflRDim_apply, mul_sub, mul_comm]
  rw [pullbackMeasure_def,
    Measure.map_map (measurable_reflRDim Δ) (continuous_const_smul Δ).measurable, hcomm,
    ← Measure.map_map (continuous_const_smul Δ).measurable measurable_reflR, hν_refl]

/-- Characteristic function $\phi_{\mu_\Delta}(\boldsymbol{\xi}) =
\phi_\nu(\Delta \boldsymbol{\xi})$ for the pullback measure. -/
theorem integral_exp_pullbackMeasure (ν : ProbabilityMeasure R2) (Δ : ℝ) (ξ : R2) :
    (∫ h : R2, Complex.exp (Complex.I * (2 * Real.pi * ⟪ξ, h⟫_ℝ)) ∂(pullbackMeasure ν Δ)) =
      charFunClassical ν (Δ • ξ) := by
  rw [pullbackMeasure_def, charFunClassical_def,
    integral_map (continuous_const_smul Δ).measurable.aemeasurable
      (by fun_prop : Continuous _).aestronglyMeasurable]
  congr 1 with η; rw [inner_smul_right, inner_smul_left]; simp

/-- Pointwise convergence $\lim_{n \to \infty} \phi_{\nu_n}(\tilde{\boldsymbol{t}}) =
\phi_\nu(\tilde{\boldsymbol{t}})$ under weak convergence $\nu_n \Rightarrow \nu$. -/
theorem tendsto_charFunRescaled_of_tendsto_rescaledMeasure {H : HeavyingSequence}
    {ν : ProbabilityMeasure R2}
    (hw : Filter.Tendsto (fun n ↦ (H.corr n).rescaledMeasure) Filter.atTop (𝓝 ν)) (t : R2) :
    Filter.Tendsto (fun n ↦ (H.corr n).charFunRescaled t) Filter.atTop
      (𝓝 (charFunClassical ν t)) := by
  simpa only [CrossingCorrelator.charFunRescaled_eq_charFun, charFunClassical_eq_charFun] using
    (MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hw) ((2 * Real.pi) • t)

/-- Normalized one-dimensional Gaussian kernel $\Lambda_\sigma(\xi)$. -/
noncomputable def gaussian1D (σ ξ : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-ξ ^ 2 / (2 * σ ^ 2))
theorem gaussian1D_def (σ : ℝ) :
    gaussian1D σ = fun ξ ↦ (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-ξ ^ 2 / (2 * σ ^ 2)) :=
  by rfl
@[simp, grind =] theorem gaussian1D_apply (σ ξ : ℝ) :
    gaussian1D σ ξ =
      (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-ξ ^ 2 / (2 * σ ^ 2)) := by rfl

/-- Normalized two-dimensional isotropic Gaussian kernel $\boldsymbol{\Lambda}_\sigma$. -/
noncomputable def gaussian2D (σ : ℝ) (ξ : R2) : ℝ :=
  (2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-‖ξ‖ ^ 2 / (2 * σ ^ 2))
theorem gaussian2D_def (σ : ℝ) :
    gaussian2D σ = fun ξ : R2 ↦ (2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-‖ξ‖ ^ 2 / (2 * σ ^ 2)) := by
  rfl
@[simp, grind =] theorem gaussian2D_apply (σ : ℝ) (ξ : R2) :
    gaussian2D σ ξ = (2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-‖ξ‖ ^ 2 / (2 * σ ^ 2)) := by rfl

/-- Tensor-product factorization $\boldsymbol{\Lambda}_\sigma(\boldsymbol{\xi}) =
\Lambda_\sigma(\xi_0) \Lambda_\sigma(\xi_1)$. -/
theorem gaussian2D_eq_mul_gaussian1D {σ : ℝ} (hσ : σ ≠ 0) (ξ : R2) :
    gaussian2D σ ξ = gaussian1D σ (ξ 0) * gaussian1D σ (ξ 1) := by
  rw [gaussian2D_apply, gaussian1D_apply, gaussian1D_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq_norm : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := by rw [r2_norm_eq, Real.sq_sqrt (by positivity)]
  have hinv : (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ =
      (2 * Real.pi * σ ^ 2)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  have hexp : Real.exp (-ξ 0 ^ 2 / (2 * σ ^ 2)) * Real.exp (-ξ 1 ^ 2 / (2 * σ ^ 2)) =
      Real.exp (-‖ξ‖ ^ 2 / (2 * σ ^ 2)) := by
    rw [← Real.exp_add, hsq_norm]; congr 1
    have hden : 2 * σ ^ 2 ≠ 0 := by positivity
    field_simp [hden]; ring
  rw [← hinv, ← hexp]; ring

theorem gaussian2D_nonneg (σ : ℝ) (ξ : R2) : 0 ≤ gaussian2D σ ξ := by
  have hpi : 0 < Real.pi := Real.pi_pos; rw [gaussian2D_apply]; positivity
theorem gaussian2D_pos {σ : ℝ} (hσ : 0 < σ) (ξ : R2) : 0 < gaussian2D σ ξ := by
  have hpi : 0 < Real.pi := Real.pi_pos; rw [gaussian2D_apply]; positivity
theorem gaussian2D_neg (σ : ℝ) (ξ : R2) : gaussian2D σ (-ξ) = gaussian2D σ ξ := by
  rw [gaussian2D_apply, gaussian2D_apply, norm_neg]
theorem continuous_gaussian2D (σ : ℝ) : Continuous (gaussian2D σ) := by
  rw [gaussian2D_def]; fun_prop

/-- Lebesgue integrability of `gaussian2D σ` on $\mathbb{R}^2$ for $\sigma > 0$. -/
theorem integrable_gaussian2D {σ : ℝ} (hσ : 0 < σ) : Integrable (gaussian2D σ) volume := by
  have hb : 0 < (((2 * σ ^ 2)⁻¹ : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have hre : Integrable (fun ξ : R2 ↦ (Complex.exp (-(((2 * σ ^ 2)⁻¹ : ℝ) : ℂ) * ‖ξ‖ ^ 2)).re)
      volume := by
    simpa using (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
      (ι := Fin 2) hb 0 0).re
  have heq : gaussian2D σ = fun ξ : R2 ↦ (2 * Real.pi * σ ^ 2)⁻¹ *
      (Complex.exp (-(((2 * σ ^ 2)⁻¹ : ℝ) : ℂ) * ‖ξ‖ ^ 2)).re := by
    ext ξ; rw [gaussian2D_apply]; congr 1
    rw [show -(((2 * σ ^ 2)⁻¹ : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2 = ((-‖ξ‖ ^ 2 / (2 * σ ^ 2) : ℝ) : ℂ) by
      push_cast; ring, Complex.exp_ofReal_re]
  rw [heq]; exact hre.const_mul _

/-- Unit mass $\int_{\mathbb{R}^2} \boldsymbol{\Lambda}_\sigma(\boldsymbol{\xi}) \,
d\boldsymbol{\xi} = 1$ for $\sigma > 0$. -/
theorem integral_gaussian2D {σ : ℝ} (hσ : 0 < σ) : ∫ ξ : R2, gaussian2D σ ξ = 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hb : 0 < (2 * σ ^ 2)⁻¹ := by positivity
  rw [show (fun ξ : R2 ↦ gaussian2D σ ξ) =
      fun ξ : R2 ↦ (2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-(2 * σ ^ 2)⁻¹ * ‖ξ‖ ^ 2) by
      ext ξ; rw [gaussian2D_apply]; congr 2; ring,
    integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm hb,
    show Module.finrank ℝ R2 = 2 from finrank_euclideanSpace_fin]
  norm_num; have hne : 2 * Real.pi * σ ^ 2 ≠ 0 := by positivity
  field_simp [hne]

/-- Fourier transform $\mathcal{F}[\boldsymbol{\Lambda}_\sigma](\boldsymbol{t}) =
e^{-2\pi^2 \sigma^2 \|\boldsymbol{t}\|^2}$ on $\mathbb{R}^2$. -/
theorem fourier_gaussian2D {σ : ℝ} (hσ : 0 < σ) (t : R2) :
    𝓕 (fun ξ : R2 ↦ (gaussian2D σ ξ : ℂ)) t =
      Complex.exp (-((2 * Real.pi ^ 2 * σ ^ 2 * ‖t‖ ^ 2 : ℝ) : ℂ)) := by
  set b : ℂ := (((2 * σ ^ 2)⁻¹ : ℝ) : ℂ)
  have hb : 0 < b.re := by simp only [b, Complex.ofReal_re]; positivity
  have hfun : (fun ξ : R2 ↦ (gaussian2D σ ξ : ℂ)) =
      (((2 * Real.pi * σ ^ 2)⁻¹ : ℝ) : ℂ) • fun ξ : R2 ↦ Complex.exp (-b * ‖ξ‖ ^ 2) := by
    ext ξ; simp only [gaussian2D_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_exp, b]; congr 2; push_cast; ring
  have hsmul :
      𝓕 ((((2 * Real.pi * σ ^ 2)⁻¹ : ℝ) : ℂ) • fun ξ : R2 ↦ Complex.exp (-b * ‖ξ‖ ^ 2)) t =
        (((2 * Real.pi * σ ^ 2)⁻¹ : ℝ) : ℂ) * 𝓕 (fun ξ : R2 ↦ Complex.exp (-b * ‖ξ‖ ^ 2)) t := by
    change VectorFourier.fourierIntegral _ _ _ _ t = _
    rw [VectorFourier.fourierIntegral_const_smul]; rfl
  rw [hfun, hsmul, fourier_gaussian_innerProductSpace hb t,
    show (Module.finrank ℝ R2 : ℂ) / 2 = 1 by
      rw [show Module.finrank ℝ R2 = 2 from finrank_euclideanSpace_fin]; norm_num,
    Complex.cpow_one]
  have hne_σ : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have hne_pi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpre : (((2 * Real.pi * σ ^ 2)⁻¹ : ℝ) : ℂ) * ((Real.pi : ℂ) / b) = 1 := by
    simp only [b]; push_cast; field_simp [hne_σ, hne_pi]
  rw [← mul_assoc, hpre, one_mul]; congr 1; simp only [b]; push_cast; field_simp [hne_σ]

/-- Inverse Fourier transform $\mathcal{F}^{-1}[\boldsymbol{\Lambda}_\sigma](\boldsymbol{t}) =
e^{-2\pi^2 \sigma^2 \|\boldsymbol{t}\|^2}$ on $\mathbb{R}^2$. -/
theorem fourierInv_gaussian2D {σ : ℝ} (hσ : 0 < σ) (t : R2) :
    𝓕⁻ (fun ξ : R2 ↦ (gaussian2D σ ξ : ℂ)) t =
      Complex.exp (-((2 * Real.pi ^ 2 * σ ^ 2 * ‖t‖ ^ 2 : ℝ) : ℂ)) := by
  rw [Real.fourierInv_eq_fourier_neg, fourier_gaussian2D hσ (-t), norm_neg]

/-- Fourier convolution identity $\mathcal{F}[f * g](\boldsymbol{\xi}) =
\mathcal{F}[f](\boldsymbol{\xi}) \cdot \mathcal{F}[g](\boldsymbol{\xi})$ on $\mathbb{R}^d$. -/
theorem fourier_convolution_eq {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) ξ = 𝓕 f ξ * 𝓕 g ξ :=
  Real.fourier_mul_convolution_eq hf hg ξ

/-- Inverse Fourier convolution identity $\mathcal{F}^{-1}[f * g](\boldsymbol{\xi}) =
\mathcal{F}^{-1}[f](\boldsymbol{\xi}) \cdot \mathcal{F}^{-1}[g](\boldsymbol{\xi})$. -/
theorem fourierInv_convolution_eq {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕⁻ (f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) ξ = 𝓕⁻ f ξ * 𝓕⁻ g ξ := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_mul_convolution_eq hf hg (-ξ),
    ← Real.fourierInv_eq_fourier_neg, ← Real.fourierInv_eq_fourier_neg]

/-- Dual multiplication identity $f(\boldsymbol{t}) \cdot g(\boldsymbol{t}) =
\mathcal{F}^{-1}[\mathcal{F}[f] * \mathcal{F}[g]](\boldsymbol{t})$ on $\mathbb{R}^d$. -/
theorem fourierInv_fourier_convolution_eq {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf_cont : Continuous f) (hg_cont : Continuous g) (hf : Integrable f volume)
    (hg : Integrable g volume) (h𝓕f : Integrable (𝓕 f) volume) (h𝓕g : Integrable (𝓕 g) volume)
    (t : EuclideanSpace ℝ (Fin d)) :
    𝓕⁻ (𝓕 f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] 𝓕 g) t = f t * g t := by
  rw [fourierInv_convolution_eq h𝓕f h𝓕g t, hf_cont.fourierInv_fourier_eq hf h𝓕f,
    hg_cont.fourierInv_fourier_eq hg h𝓕g]

/-- Convolution theorem on $\mathbb{R}^d$: Fourier transform sends convolution to pointwise
multiplication, and inverse Fourier transform of frequency convolution recovers the product. -/
theorem convolution_theorem {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf_cont : Continuous f) (hg_cont : Continuous g) (hf : Integrable f volume)
    (hg : Integrable g volume) (h𝓕f : Integrable (𝓕 f) volume) (h𝓕g : Integrable (𝓕 g) volume)
    (ξ t : EuclideanSpace ℝ (Fin d)) :
    𝓕 (f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) ξ = 𝓕 f ξ * 𝓕 g ξ ∧
      f t * g t = 𝓕⁻ (𝓕 f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] 𝓕 g) t :=
  ⟨fourier_convolution_eq hf hg ξ,
    (fourierInv_fourier_convolution_eq hf_cont hg_cont hf hg h𝓕f h𝓕g t).symm⟩

/-! ### 2. Gaussian-smoothed measure convolution and the convolution condition -/

/-- Smooth $L^1(\mathbb{R}^2)$ density $(\boldsymbol{\Lambda}_\sigma * \mu)(\boldsymbol{x}) =
\int \boldsymbol{\Lambda}_\sigma(\boldsymbol{x} - \boldsymbol{y}) \, d\mu(\boldsymbol{y})$ obtained
by convolving the two-dimensional Gaussian kernel with a Borel measure $\mu$. -/
noncomputable def gaussianSmoothDensity (σ : ℝ) (μ : Measure R2) (x : R2) : ℝ :=
  ∫ y : R2, gaussian2D σ (x - y) ∂μ
theorem gaussianSmoothDensity_def (σ : ℝ) (μ : Measure R2) :
    gaussianSmoothDensity σ μ = fun x : R2 ↦ ∫ y : R2, gaussian2D σ (x - y) ∂μ := by rfl
@[simp, grind =] theorem gaussianSmoothDensity_apply (σ : ℝ) (μ : Measure R2) (x : R2) :
    gaussianSmoothDensity σ μ x = ∫ y : R2, gaussian2D σ (x - y) ∂μ := by rfl
theorem gaussianSmoothDensity_nonneg (σ : ℝ) (μ : Measure R2) (x : R2) :
    0 ≤ gaussianSmoothDensity σ μ x :=
  integral_nonneg fun y ↦ gaussian2D_nonneg σ (x - y)

/-- When $\mu$ has an a.e.-nonnegative measurable Lebesgue density $f$, `gaussianSmoothDensity`
coincides pointwise with standard function convolution $\boldsymbol{\Lambda}_\sigma * f$. -/
theorem gaussianSmoothDensity_withDensity_eq_convolution (σ : ℝ) {f : R2 → ℝ}
    (hf_meas : AEMeasurable f volume) (hf_nn : 0 ≤ᵐ[volume] f) (x : R2) :
    gaussianSmoothDensity σ (volume.withDensity (fun y ↦ ENNReal.ofReal (f y))) x =
      (gaussian2D σ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) x := by
  rw [gaussianSmoothDensity_apply,
    integral_withDensity_eq_integral_toReal_smul₀ hf_meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    MeasureTheory.convolution_def]
  have hcongr : (fun y : R2 ↦ (ENNReal.ofReal (f y)).toReal • gaussian2D σ (x - y)) =ᵐ[volume]
      fun y : R2 ↦ gaussian2D σ (x - y) * f y := by
    filter_upwards [hf_nn] with y hy; rw [ENNReal.toReal_ofReal hy, smul_eq_mul, mul_comm]
  rw [integral_congr_ae hcongr,
    ← integral_sub_left_eq_self (fun y : R2 ↦ gaussian2D σ (x - y) * f y) volume x]
  congr 1 with y; simp only [sub_sub_cancel, ContinuousLinearMap.mul_apply']

private lemma integrable_gaussian2D_sub_measure (σ : ℝ) (μ : Measure R2) [IsFiniteMeasure μ]
    (x : R2) : Integrable (fun y : R2 ↦ gaussian2D σ (x - y)) μ := by
  refine (integrable_const ((2 * Real.pi * σ ^ 2)⁻¹)).mono'
    ((continuous_gaussian2D σ).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (gaussian2D_nonneg σ (x - y)), gaussian2D_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  exact mul_le_of_le_one_right (by positivity) (Real.exp_zero ▸ Real.exp_le_exp.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

private lemma integrable_gaussian2D_prod {σ : ℝ} (hσ : 0 < σ) (μ : Measure R2)
    [IsFiniteMeasure μ] :
    Integrable (fun p : R2 × R2 ↦ gaussian2D σ (p.1 - p.2)) (volume.prod μ) := by
  have hcont : Continuous (fun p : R2 × R2 ↦ gaussian2D σ (p.1 - p.2)) :=
    (continuous_gaussian2D σ).comp (continuous_fst.sub continuous_snd)
  rw [MeasureTheory.integrable_prod_iff' hcont.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun y ↦ (integrable_gaussian2D hσ).comp_sub_right y, ?_⟩
  rw [show (fun y : R2 ↦ ∫ x : R2, ‖gaussian2D σ (x - y)‖) = fun _ : R2 ↦ (1 : ℝ) by
    ext y; rw [funext fun x ↦ Real.norm_of_nonneg (gaussian2D_nonneg σ (x - y)),
      integral_sub_right_eq_self (gaussian2D σ) y, integral_gaussian2D hσ]]
  exact integrable_const (1 : ℝ)

/-- Lebesgue integrability of `gaussianSmoothDensity σ μ` for $\sigma > 0$ and any finite Borel
measure $\mu$ on $\mathbb{R}^2$. -/
theorem integrable_gaussianSmoothDensity {σ : ℝ} (hσ : 0 < σ) (μ : Measure R2)
    [IsFiniteMeasure μ] : Integrable (gaussianSmoothDensity σ μ) volume :=
  (integrable_gaussian2D_prod hσ μ).integral_prod_left

/-- Total Lebesgue integral of `gaussianSmoothDensity σ μ` equals $\mu(\mathbb{R}^2)$ for
$\sigma > 0$. -/
theorem integral_gaussianSmoothDensity {σ : ℝ} (hσ : 0 < σ) (μ : Measure R2)
    [IsFiniteMeasure μ] : ∫ x : R2, gaussianSmoothDensity σ μ x = μ.real Set.univ := by
  simp only [gaussianSmoothDensity_apply]
  rw [MeasureTheory.integral_integral_swap (integrable_gaussian2D_prod hσ μ)]
  simp only [integral_sub_right_eq_self (gaussian2D σ), integral_gaussian2D hσ, integral_const,
    smul_eq_mul, mul_one]

/-- Inverse Fourier transform of the Gaussian-smoothed density of a finite measure $\mu$ factors
into the Gaussian frequency envelope times the characteristic integral of $\mu$. -/
theorem fourierInv_gaussianSmoothDensity {σ : ℝ} (hσ : 0 < σ) (μ : Measure R2)
    [IsFiniteMeasure μ] (ξ : R2) :
    𝓕⁻ (fun x : R2 ↦ (gaussianSmoothDensity σ μ x : ℂ)) ξ =
      Complex.exp (-((2 * Real.pi ^ 2 * σ ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
        ∫ y : R2, Complex.exp (Complex.I * (2 * Real.pi * ⟪ξ, y⟫_ℝ)) ∂μ := by
  rw [Real.fourierInv_eq']
  have hprod_int : Integrable (fun p : R2 × R2 ↦
      Complex.exp (((2 * Real.pi * ⟪p.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        (gaussian2D σ (p.1 - p.2) : ℂ)) (volume.prod μ) := by
    have hcg := (continuous_gaussian2D σ).comp (continuous_fst.sub continuous_snd)
    refine (integrable_gaussian2D_prod hσ μ).mono'
      (by fun_prop : Continuous _).aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (gaussian2D_nonneg σ (p.1 - p.2))]
  have hstep1 : (∫ x : R2, Complex.exp (((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) •
      (gaussianSmoothDensity σ μ x : ℂ)) =
      ∫ x : R2, ∫ y : R2, Complex.exp (((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        (gaussian2D σ (x - y) : ℂ) ∂μ := by
    congr 1 with x
    have hofReal : (gaussianSmoothDensity σ μ x : ℂ) = ∫ y : R2, (gaussian2D σ (x - y) : ℂ) ∂μ :=
      gaussianSmoothDensity_apply σ μ x ▸
        (Complex.ofRealCLM.integral_comp_comm (integrable_gaussian2D_sub_measure σ μ x)).symm
    rw [smul_eq_mul, hofReal, ← integral_const_mul]
  rw [hstep1, MeasureTheory.integral_integral_swap hprod_int]
  have hinner (y : R2) :
      (∫ x : R2, Complex.exp (((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        (gaussian2D σ (x - y) : ℂ)) =
      Complex.exp (Complex.I * (2 * Real.pi * ⟪ξ, y⟫_ℝ)) *
        Complex.exp (-((2 * Real.pi ^ 2 * σ ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
    rw [← integral_add_right_eq_self (fun x : R2 ↦
      Complex.exp (((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        (gaussian2D σ (x - y) : ℂ)) y,
      show (fun x : R2 ↦ Complex.exp (((2 * Real.pi * ⟪x + y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          (gaussian2D σ (x + y - y) : ℂ)) =
        fun x : R2 ↦ Complex.exp (Complex.I * (2 * Real.pi * ⟪ξ, y⟫_ℝ)) *
          (Complex.exp (((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • (gaussian2D σ x : ℂ)) by
        ext x; rw [add_sub_cancel_right, smul_eq_mul, ← mul_assoc, ← Complex.exp_add,
          inner_add_left, real_inner_comm y ξ]; congr 2; push_cast; ring,
      integral_const_mul, ← Real.fourierInv_eq', fourierInv_gaussian2D hσ ξ]
  simp_rw [hinner]; rw [integral_mul_const, mul_comm]

/-- Inverse Fourier transform of the difference of two Gaussian-smoothed finite measures. -/
theorem fourierInv_gaussianSmoothDensity_sub {σ : ℝ} (hσ : 0 < σ) (μ₁ μ₂ : Measure R2)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (ξ : R2) :
    𝓕⁻ (fun x : R2 ↦ ((gaussianSmoothDensity σ μ₁ x - gaussianSmoothDensity σ μ₂ x : ℝ) : ℂ)) ξ =
      Complex.exp (-((2 * Real.pi ^ 2 * σ ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
        ((∫ y : R2, Complex.exp (Complex.I * (2 * Real.pi * ⟪ξ, y⟫_ℝ)) ∂μ₁) -
          ∫ y : R2, Complex.exp (Complex.I * (2 * Real.pi * ⟪ξ, y⟫_ℝ)) ∂μ₂) := by
  have hi (μ : Measure R2) [IsFiniteMeasure μ] :
      Integrable (fun x : R2 ↦ 𝐞 ⟪x, ξ⟫_ℝ • (gaussianSmoothDensity σ μ x : ℂ)) volume := by
    simpa only [inner_neg_right, neg_neg] using
      (Real.fourierIntegral_convergent_iff (V := R2) (-ξ)).mpr
        (integrable_gaussianSmoothDensity hσ μ).ofReal
  have hsub : 𝓕⁻ (fun x : R2 ↦
      ((gaussianSmoothDensity σ μ₁ x - gaussianSmoothDensity σ μ₂ x : ℝ) : ℂ)) ξ =
      𝓕⁻ (fun x : R2 ↦ (gaussianSmoothDensity σ μ₁ x : ℂ)) ξ -
        𝓕⁻ (fun x : R2 ↦ (gaussianSmoothDensity σ μ₂ x : ℂ)) ξ := by
    rw [Real.fourierInv_eq, Real.fourierInv_eq, Real.fourierInv_eq, ← integral_sub (hi μ₁) (hi μ₂)]
    congr 1 with x; rw [Complex.ofReal_sub, smul_sub]
  rw [hsub, fourierInv_gaussianSmoothDensity hσ μ₁ ξ, fourierInv_gaussianSmoothDensity hσ μ₂ ξ,
    mul_sub]

/-- Pointwise frequency bound $e^{-2\pi^2 \sigma^2 \|\boldsymbol{\xi}\|^2}
|\phi_{\mu_1}(\boldsymbol{\xi}) - \phi_{\mu_2}(\boldsymbol{\xi})| \le
\|\boldsymbol{\Lambda}_\sigma * (\mu_1 - \mu_2)\|_{L^1(\mathbb{R}^2)}$. -/
theorem exp_mul_norm_charIntegral_sub_le_l1 {σ : ℝ} (hσ : 0 < σ) (μ₁ μ₂ : Measure R2)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (ξ : R2) :
    Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * ‖ξ‖ ^ 2) *
        ‖(∫ y : R2, Complex.exp (Complex.I * (2 * Real.pi * ⟪ξ, y⟫_ℝ)) ∂μ₁) -
          ∫ y : R2, Complex.exp (Complex.I * (2 * Real.pi * ⟪ξ, y⟫_ℝ)) ∂μ₂‖ ≤
      ∫ x : R2, |gaussianSmoothDensity σ μ₁ x - gaussianSmoothDensity σ μ₂ x| := by
  set f : R2 → ℂ := fun x ↦ ((gaussianSmoothDensity σ μ₁ x - gaussianSmoothDensity σ μ₂ x : ℝ) : ℂ)
  have hle : ‖𝓕⁻ f ξ‖ ≤ ∫ x : R2, ‖f x‖ :=
    Real.fourierInv_eq_fourier_neg f ξ ▸ Real.norm_fourier_le_integral_norm f (-ξ)
  rw [fourierInv_gaussianSmoothDensity_sub hσ μ₁ μ₂ ξ, norm_mul, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, Complex.norm_of_nonneg (Real.exp_pos _).le,
    show (fun x : R2 ↦ ‖f x‖) =
      fun x : R2 ↦ |gaussianSmoothDensity σ μ₁ x - gaussianSmoothDensity σ μ₂ x| by
      ext x; dsimp only [f]; rw [Complex.norm_real, Real.norm_eq_abs]] at hle
  convert hle using 3; ring

/-- The $\alpha$-scale $L^1(\mathbb{R}^2)$ *convolution condition*. -/
def HasConvolutionCondition (H : HeavyingSequence) (ν : ProbabilityMeasure R2) (α : ℝ) : Prop :=
  Filter.Tendsto (fun n ↦ ∫ x : R2,
    |gaussianSmoothDensity ((H.dim n) ^ (1 - α)) ((H.corr n).baseMeasure : Measure R2) x -
      gaussianSmoothDensity ((H.dim n) ^ (1 - α)) (pullbackMeasure ν (H.dim n)) x|)
    Filter.atTop (𝓝 0)
theorem hasConvolutionCondition_def (H : HeavyingSequence) (ν : ProbabilityMeasure R2) (α : ℝ) :
    HasConvolutionCondition H ν α = Filter.Tendsto (fun n ↦ ∫ x : R2,
      |gaussianSmoothDensity ((H.dim n) ^ (1 - α)) ((H.corr n).baseMeasure : Measure R2) x -
        gaussianSmoothDensity ((H.dim n) ^ (1 - α)) (pullbackMeasure ν (H.dim n)) x|)
      Filter.atTop (𝓝 0) := by rfl
@[simp, grind =] theorem hasConvolutionCondition_iff {H : HeavyingSequence}
    {ν : ProbabilityMeasure R2} {α : ℝ} :
    HasConvolutionCondition H ν α ↔ Filter.Tendsto (fun n ↦ ∫ x : R2,
      |gaussianSmoothDensity ((H.dim n) ^ (1 - α)) ((H.corr n).baseMeasure : Measure R2) x -
        gaussianSmoothDensity ((H.dim n) ^ (1 - α)) (pullbackMeasure ν (H.dim n)) x|)
      Filter.atTop (𝓝 0) := by rfl

private lemma tendsto_const_mul_rpow_dim (H : HeavyingSequence) (c p : ℝ) (hp : p < 0) :
    Filter.Tendsto (fun n ↦ c * (H.dim n) ^ p) Filter.atTop (𝓝 0) := by
  have hr : Filter.Tendsto (fun n ↦ (H.dim n) ^ p) Filter.atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (neg_pos.mpr hp)).comp H.dim_tendsto).congr fun n ↦ by
      dsimp; rw [neg_neg]
  simpa using hr.const_mul c

/-- Under `HasConvolutionCondition H ν α`, asymptotic characteristic-function agreement holds for
every $\tilde{\boldsymbol{t}} \in \mathbb{R}^2$ and every $\beta < \alpha$. -/
theorem charFun_tendsto_of_convolutionCondition {H : HeavyingSequence} {ν : ProbabilityMeasure R2}
    {α β : ℝ} (hconv : HasConvolutionCondition H ν α) (hβ : β < α) (t : R2) :
    Filter.Tendsto (fun n ↦ (H.corr n).charFunRescaled ((H.dim n) ^ β • t) -
      charFunClassical ν ((H.dim n) ^ β • t)) Filter.atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  set L : ℕ → ℝ := fun n ↦ ∫ x : R2,
    |gaussianSmoothDensity ((H.dim n) ^ (1 - α)) ((H.corr n).baseMeasure : Measure R2) x -
      gaussianSmoothDensity ((H.dim n) ^ (1 - α)) (pullbackMeasure ν (H.dim n)) x|
  have hexp_one : Filter.Tendsto
      (fun n ↦ Real.exp (2 * Real.pi ^ 2 * ‖t‖ ^ 2 * (H.dim n) ^ (2 * (β - α))))
      Filter.atTop (𝓝 1) :=
    Real.exp_zero ▸ Real.continuous_exp.continuousAt.tendsto.comp
      (tendsto_const_mul_rpow_dim H (2 * Real.pi ^ 2 * ‖t‖ ^ 2) (2 * (β - α)) (by linarith))
  have hupper : Filter.Tendsto
      (fun n ↦ Real.exp (2 * Real.pi ^ 2 * ‖t‖ ^ 2 * (H.dim n) ^ (2 * (β - α))) * L n)
      Filter.atTop (𝓝 0) := by
    have hm := hexp_one.mul (hasConvolutionCondition_iff.mp hconv); rwa [mul_zero] at hm
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hupper
  have hΔ_pos : 0 < H.dim n := H.dim_pos n
  set σ : ℝ := (H.dim n) ^ (1 - α)
  set ξ : R2 := (H.dim n) ^ (β - 1) • t
  have hbound := exp_mul_norm_charIntegral_sub_le_l1 (Real.rpow_pos_of_pos hΔ_pos (1 - α))
    ((H.corr n).baseMeasure : Measure R2) (pullbackMeasure ν (H.dim n)) ξ
  have hchar₁ : (∫ y : R2, Complex.exp (Complex.I * (2 * Real.pi * ⟪ξ, y⟫_ℝ))
      ∂((H.corr n).baseMeasure : Measure R2)) =
      (H.corr n).charFunRescaled ((H.dim n) ^ β • t) := by
    rw [CrossingCorrelator.charFunRescaled_eq_integral_baseMeasure]; congr 1 with h
    have hscale : ⟪ξ, h⟫_ℝ = ⟪(H.dim n) ^ β • t, h⟫_ℝ / H.dim n := by
      rw [inner_smul_left, inner_smul_left]; simp only [conj_trivial, div_eq_mul_inv]
      rw [mul_right_comm, ← Real.rpow_neg_one, ← Real.rpow_add hΔ_pos, sub_eq_add_neg]
    rw [hscale]; push_cast; ring_nf
  have hchar₂ : (∫ y : R2, Complex.exp (Complex.I * (2 * Real.pi * ⟪ξ, y⟫_ℝ))
      ∂(pullbackMeasure ν (H.dim n))) = charFunClassical ν ((H.dim n) ^ β • t) := by
    rw [integral_exp_pullbackMeasure, smul_smul]
    nth_rw 1 [← Real.rpow_one (H.dim n)]
    rw [← Real.rpow_add hΔ_pos, show 1 + (β - 1) = β by ring]
  have hexp_arg : -2 * Real.pi ^ 2 * σ ^ 2 * ‖ξ‖ ^ 2 =
      -(2 * Real.pi ^ 2 * ‖t‖ ^ 2 * (H.dim n) ^ (2 * (β - α))) := by
    have hnorm_ξ : ‖ξ‖ ^ 2 = ((H.dim n) ^ (β - 1)) ^ 2 * ‖t‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hΔ_pos _).le, mul_pow]
    have hpow_prod : σ ^ 2 * ((H.dim n) ^ (β - 1)) ^ 2 = (H.dim n) ^ (2 * (β - α)) := by
      rw [← mul_pow, ← Real.rpow_add hΔ_pos, ← Real.rpow_natCast, ← Real.rpow_mul hΔ_pos.le]
      congr 1; push_cast; ring
    rw [hnorm_ξ, show -2 * Real.pi ^ 2 * σ ^ 2 * (((H.dim n) ^ (β - 1)) ^ 2 * ‖t‖ ^ 2) =
      -(2 * Real.pi ^ 2 * ‖t‖ ^ 2 * (σ ^ 2 * ((H.dim n) ^ (β - 1)) ^ 2)) by ring, hpow_prod]
  rw [hchar₁, hchar₂, hexp_arg] at hbound
  set A : ℝ := 2 * Real.pi ^ 2 * ‖t‖ ^ 2 * (H.dim n) ^ (2 * (β - α))
  calc ‖(H.corr n).charFunRescaled ((H.dim n) ^ β • t) - charFunClassical ν ((H.dim n) ^ β • t)‖
      = Real.exp A * (Real.exp (-A) * ‖(H.corr n).charFunRescaled ((H.dim n) ^ β • t) -
          charFunClassical ν ((H.dim n) ^ β • t)‖) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp A * L n := mul_le_mul_of_nonneg_left hbound (Real.exp_pos A).le

/-- When `HasConvolutionCondition H ν α` holds for $\alpha > 0$, evaluating at $\beta = 0 < \alpha$
and applying Lévy's continuity theorem yields weak convergence $\nu_n \Rightarrow \nu$. -/
theorem tendsto_rescaledMeasure_of_convolutionCondition {H : HeavyingSequence}
    {ν : ProbabilityMeasure R2} {α : ℝ} (hα : 0 < α) (hconv : HasConvolutionCondition H ν α) :
    Filter.Tendsto (fun n ↦ (H.corr n).rescaledMeasure) Filter.atTop (𝓝 ν) := by
  rw [MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_charFun]; intro u
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have ht := charFun_tendsto_of_convolutionCondition hconv hα ((2 * Real.pi)⁻¹ • u)
  rw [show (fun n ↦ MeasureTheory.charFun ((H.corr n).rescaledMeasure : Measure R2) u) =
      fun n ↦ (H.corr n).charFunRescaled ((2 * Real.pi)⁻¹ • u) by
      ext n; rw [CrossingCorrelator.charFunRescaled_eq_charFun, smul_smul, mul_inv_cancel₀ hpi,
        one_smul],
    show MeasureTheory.charFun (ν : Measure R2) u = charFunClassical ν ((2 * Real.pi)⁻¹ • u) by
      rw [charFunClassical_eq_charFun, smul_smul, mul_inv_cancel₀ hpi, one_smul]]
  simpa [Real.rpow_zero, one_smul] using
    ht.add (tendsto_const_nhds (x := charFunClassical ν ((2 * Real.pi)⁻¹ • u)))

/-! ### 3. Canonical coherent state kernel, radial monomial expansion, and torus equivalence -/

/-- Canonical coherent-state kernel $\psi(h; \chi) = \chi^{h / \sqrt{2}}$. -/
noncomputable def coherentStateKernel (h χ : ℝ) : ℝ := χ ^ (h / Real.sqrt 2)
theorem coherentStateKernel_def :
    coherentStateKernel = fun h χ : ℝ ↦ χ ^ (h / Real.sqrt 2) := by rfl
@[simp, grind =] theorem coherentStateKernel_apply (h χ : ℝ) :
    coherentStateKernel h χ = χ ^ (h / Real.sqrt 2) := by rfl
theorem coherentStateKernel_zero_left (χ : ℝ) : coherentStateKernel 0 χ = 1 := by
  rw [coherentStateKernel_apply, zero_div, Real.rpow_zero]

/-- Term-by-term reflection-to-crossing identity
$\psi(\sqrt{2}\Delta - h; \chi) = \chi^\Delta \psi(h; \chi^{-1})$ for $\chi > 0$. -/
theorem coherentStateKernel_crossing (Δ h : ℝ) {χ : ℝ} (hχ : 0 < χ) :
    coherentStateKernel (Real.sqrt 2 * Δ - h) χ = χ ^ Δ * coherentStateKernel h χ⁻¹ := by
  rw [coherentStateKernel_apply, coherentStateKernel_apply, Real.inv_rpow hχ.le,
    ← Real.rpow_neg hχ.le, ← Real.rpow_add hχ]
  congr 1; have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'; field_simp [h2]; ring

/-- Uniqueness of the canonical coherent-state kernel: any dimension-independent kernel
$\psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ satisfying term-by-term crossing for all
$\Delta > 0$ and $\psi(0; \chi) = 1$ for all $\chi > 0$ equals $\chi^{h / \sqrt{2}}$ on
$\mathbb{R} \times (0, \infty)$. -/
theorem coherentStateKernel_unique {ψ : ℝ → ℝ → ℝ}
    (hcross : ∀ Δ > 0, ∀ h : ℝ, ∀ χ > 0, ψ (Real.sqrt 2 * Δ - h) χ = χ ^ Δ * ψ h χ⁻¹)
    (hzero : ∀ χ > 0, ψ 0 χ = 1) (h : ℝ) {χ : ℝ} (hχ : 0 < χ) :
    ψ h χ = coherentStateKernel h χ := by
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have h2ne : Real.sqrt 2 ≠ 0 := h2pos.ne'
  have hpos_case : ∀ u > 0, ∀ y > 0, ψ u y = y ^ (u / Real.sqrt 2) := by
    intro u hu y hy
    have hc := hcross (u / Real.sqrt 2) (div_pos hu h2pos) 0 y hy
    rw [show Real.sqrt 2 * (u / Real.sqrt 2) - 0 = u by field_simp [h2ne]; ring,
      hzero y⁻¹ (inv_pos.mpr hy), mul_one] at hc
    exact hc
  rcases lt_trichotomy 0 h with hh | rfl | hh
  · rw [coherentStateKernel_apply]; exact hpos_case h hh χ hχ
  · rw [coherentStateKernel_zero_left]; exact hzero χ hχ
  · set h₁ : ℝ := Real.sqrt 2 - h
    have hc := hcross 1 one_pos h₁ χ hχ
    rw [show Real.sqrt 2 * 1 - h₁ = h by dsimp [h₁]; ring,
      hpos_case h₁ (by dsimp [h₁]; linarith) χ⁻¹ (inv_pos.mpr hχ),
      Real.inv_rpow hχ.le, ← Real.rpow_neg hχ.le, ← Real.rpow_add hχ] at hc
    rw [coherentStateKernel_apply, hc]; congr 1; dsimp [h₁]; field_simp [h2ne]; ring

/-- Radial monomial expansion coefficient
$c_k(a) = 4^a (2a)_k / k!$ of $\chi(\rho)^a = \sum_{k=0}^\infty c_k(a) \rho^{a + k}$. -/
noncomputable def coherentRadialCoeff (a : ℝ) (k : ℕ) : ℝ :=
  4 ^ a * (ascPochhammer ℝ k).eval (2 * a) / (k.factorial : ℝ)
theorem coherentRadialCoeff_def :
    coherentRadialCoeff = fun (a : ℝ) (k : ℕ) ↦
      4 ^ a * (ascPochhammer ℝ k).eval (2 * a) / (k.factorial : ℝ) := by rfl
@[simp, grind =] theorem coherentRadialCoeff_apply (a : ℝ) (k : ℕ) :
    coherentRadialCoeff a k =
      4 ^ a * (ascPochhammer ℝ k).eval (2 * a) / (k.factorial : ℝ) := by rfl
theorem coherentRadialCoeff_zero_right (a : ℝ) : coherentRadialCoeff a 0 = 4 ^ a := by
  simp [coherentRadialCoeff_apply, ascPochhammer_zero]

private lemma ascPochhammer_eval_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    0 ≤ (ascPochhammer ℝ k).eval x := by
  induction k with
  | zero => simp [ascPochhammer_zero]
  | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_nonneg ih (by positivity)

/-- Nonnegativity $c_k(a) \ge 0$ of all radial monomial coefficients for $a \ge 0$. -/
theorem coherentRadialCoeff_nonneg {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    0 ≤ coherentRadialCoeff a k := by
  rw [coherentRadialCoeff_apply]
  exact div_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) a)
    (ascPochhammer_eval_nonneg (by linarith) k)) (Nat.cast_nonneg _)

/-- Gamma-function representation $c_k(a) = \frac{4^a \Gamma(2a + k)}{\Gamma(2a) k!}$ for
$a > 0$. -/
theorem coherentRadialCoeff_eq_gamma {a : ℝ} (ha : 0 < a) (k : ℕ) :
    coherentRadialCoeff a k =
      4 ^ a * Real.Gamma (2 * a + k) / (Real.Gamma (2 * a) * (k.factorial : ℝ)) := by
  have hp : (ascPochhammer ℝ k).eval (2 * a) * Real.Gamma (2 * a) = Real.Gamma (2 * a + k) := by
    induction k with
    | zero => simp [ascPochhammer_zero]
    | succ k ih =>
      rw [ascPochhammer_succ_eval, mul_right_comm, ih, Nat.cast_succ, ← add_assoc,
        Real.Gamma_add_one (by positivity : 2 * a + (k : ℝ) ≠ 0), mul_comm]
  have hGne : Real.Gamma (2 * a) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [coherentRadialCoeff_apply, ← hp]; field_simp [hGne]

private lemma ascPochhammer_eval_ofReal (x : ℝ) (k : ℕ) :
    (ascPochhammer ℂ k).eval (x : ℂ) = (((ascPochhammer ℝ k).eval x : ℝ) : ℂ) := by
  induction k with
  | zero => simp [ascPochhammer_zero]
  | succ k ih => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]; push_cast; rfl

private lemma one_sub_mem_slitPlane_of_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (by
    have h1 : ‖z‖ < 1 := by simpa using hz
    have h2 : z.re ≤ ‖z‖ := (le_abs_self z.re).trans (Complex.abs_re_le_norm z)
    simp only [Complex.sub_re, Complex.one_re]; linarith))

private lemma iteratedDeriv_one_sub_cpow (p : ℂ) (k : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    iteratedDeriv k (fun w : ℂ ↦ (1 - w) ^ (-p)) z =
      (ascPochhammer ℂ k).eval p * (1 - z) ^ (-(p + (k : ℂ))) := by
  induction k generalizing z with
  | zero => simp [ascPochhammer_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (fun w : ℂ ↦ (1 - w) ^ (-p)) =ᶠ[𝓝 z]
        fun w : ℂ ↦ (ascPochhammer ℂ k).eval p * (1 - w) ^ (-(p + (k : ℂ))) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw; exact ih hw
    have hd_sub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1 : ℂ) z :=
      ((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id' z)).congr_deriv (by ring)
    have hd_pow := (hd_sub.cpow_const (one_sub_mem_slitPlane_of_ball hz)
      (c := -(p + (k : ℂ)))).const_mul ((ascPochhammer ℂ k).eval p)
    rw [hev.deriv_eq, hd_pow.deriv, ascPochhammer_succ_eval, Nat.cast_succ,
      show -(p + (k : ℂ)) - 1 = -(p + ((k : ℂ) + 1)) by ring]
    ring

/-- Convergent radial monomial expansion
$\chi(r)^a = \sum_{k = 0}^\infty c_k(a) \, r^{a + k}$ for all $a \in \mathbb{R}$ and
$r \in (0, 1)$. -/
theorem hasSum_coherentRadialCoeff (a : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    HasSum (fun k : ℕ ↦ coherentRadialCoeff a k * r ^ (a + k)) (chiOfRho r ^ a) := by
  set p : ℂ := ((2 * a : ℝ) : ℂ)
  set f : ℂ → ℂ := fun w ↦ (1 - w) ^ (-p)
  have hdiff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) := fun w hw ↦
    (((hasDerivAt_const w (1 : ℂ)).sub (hasDerivAt_id' w)).cpow_const
      (one_sub_mem_slitPlane_of_ball hw)).differentiableAt.differentiableWithinAt
  have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact hr.2
  have hre := Complex.reCLM.hasSum (Complex.hasSum_taylorSeries_on_ball hdiff hr_ball)
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr.2
  have hf_val : (f (r : ℂ)).re = (1 - r) ^ (-2 * a) := by
    dsimp only [f, p]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_neg,
      ← Complex.ofReal_cpow h1mr_pos.le, Complex.ofReal_re]
    congr 1; ring
  have hterm : ∀ k : ℕ,
      (((k.factorial : ℂ)⁻¹ • ((r : ℂ) - 0) ^ k • iteratedDeriv k f 0 : ℂ)).re =
        ((ascPochhammer ℝ k).eval (2 * a) / (k.factorial : ℝ)) * r ^ k := by
    intro k
    rw [iteratedDeriv_one_sub_cpow p k (Metric.mem_ball_self one_pos)]
    simp only [sub_zero, Complex.one_cpow, mul_one, p, ascPochhammer_eval_ofReal, smul_eq_mul]
    rw [show ((k.factorial : ℂ)⁻¹ *
        ((r : ℂ) ^ k * (((ascPochhammer ℝ k).eval (2 * a) : ℝ) : ℂ))) =
      ((((ascPochhammer ℝ k).eval (2 * a) / (k.factorial : ℝ)) * r ^ k : ℝ) : ℂ) by
      push_cast; ring, Complex.ofReal_re]
  change HasSum (fun k : ℕ ↦
    (((k.factorial : ℂ)⁻¹ • ((r : ℂ) - 0) ^ k • iteratedDeriv k f 0 : ℂ)).re)
    (f (r : ℂ)).re at hre
  simp_rw [hterm, hf_val] at hre
  have hmul := hre.mul_left (4 ^ a * r ^ a)
  have hchi : 4 ^ a * r ^ a * (1 - r) ^ (-2 * a) = chiOfRho r ^ a := by
    rw [chiOfRho_apply, Real.div_rpow (by linarith [hr.1]) (sq_nonneg (1 - r)),
      Real.mul_rpow (by norm_num) hr.1.le, ← Real.rpow_natCast (1 - r) 2,
      ← Real.rpow_mul h1mr_pos.le, div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
    congr 2; push_cast; ring
  rw [hchi] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  rw [coherentRadialCoeff_apply]
  have hrpow : r ^ a * r ^ k = r ^ (a + (k : ℝ)) := by
    rw [← Real.rpow_natCast r k, ← Real.rpow_add hr.1]
  rw [← hrpow]; ring

/-- Coherent-state correlator $\tilde{\mathcal{G}}_\Delta(r_1, r_2) = \int
\chi(r_1)^{\Delta \eta_0 / \sqrt{2}} \chi(r_2)^{\Delta \eta_1 / \sqrt{2}} \,
d\nu(\boldsymbol{\eta})$ in radial coordinates on $(0, 1)^2$. -/
noncomputable def coherentStateCorrelatorRho (ν : ProbabilityMeasure R2) (Δ r₁ r₂ : ℝ) : ℝ :=
  ∫ η : R2, chiOfRho r₁ ^ (Δ * η 0 / Real.sqrt 2) * chiOfRho r₂ ^ (Δ * η 1 / Real.sqrt 2)
    ∂(ν : Measure R2)
theorem coherentStateCorrelatorRho_def (ν : ProbabilityMeasure R2) (Δ r₁ r₂ : ℝ) :
    coherentStateCorrelatorRho ν Δ r₁ r₂ =
      ∫ η : R2, chiOfRho r₁ ^ (Δ * η 0 / Real.sqrt 2) * chiOfRho r₂ ^ (Δ * η 1 / Real.sqrt 2)
        ∂(ν : Measure R2) := by rfl
@[simp] theorem coherentStateCorrelatorRho_selfDual (ν : ProbabilityMeasure R2) (Δ : ℝ) :
    coherentStateCorrelatorRho ν Δ rhoStar rhoStar = 1 := by
  rw [coherentStateCorrelatorRho_def, chiOfRho_rhoStar]; simp

/-- Compatibility $\tilde{\mathcal{G}}_\Delta(\boldsymbol{x}) =
\tilde{\mathcal{G}}_\Delta(\rho(x_0), \rho(x_1))$ between logarithmic and radial coordinates. -/
theorem coherentStateCorrelatorX_eq_rho (ν : ProbabilityMeasure R2) (Δ : ℝ) (x : R2) :
    coherentStateCorrelatorX ν Δ x =
      coherentStateCorrelatorRho ν Δ (rhoOfX (x 0)) (rhoOfX (x 1)) := by
  rw [coherentStateCorrelatorX_def, coherentStateCorrelatorRho_def, chiOfRho_rhoOfX,
    chiOfRho_rhoOfX]
  congr 1 with η
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.rpow_def_of_pos (Real.exp_pos _),
    Real.log_exp, Real.log_exp, ← Real.exp_add, r2_inner_eq]
  congr 1; ring

/-- Exact $s$-$t$ crossing symmetry of `coherentStateCorrelatorRho` on $(0, 1)^2$ for any classical
measure $\nu$. -/
theorem IsClassicalMeasure.coherentStateCorrelatorRho_crossing {ν : ProbabilityMeasure R2}
    (hν : IsClassicalMeasure ν) (Δ : ℝ) {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo 0 1)
    (hr₂ : r₂ ∈ Set.Ioo 0 1) :
    coherentStateCorrelatorRho ν Δ r₁ r₂ =
      (chiOfRho r₁ * chiOfRho r₂) ^ Δ *
        coherentStateCorrelatorRho ν Δ (rhoHat r₁) (rhoHat r₂) := by
  have hx := hν.coherentStateCorrelatorX_crossing Δ (vec2 (xOfRho r₁) (xOfRho r₂))
  rw [coherentStateCorrelatorX_eq_rho, coherentStateCorrelatorX_eq_rho, vec2_neg, vec2_zero,
    vec2_one, vec2_zero, vec2_one, rhoOfX_xOfRho hr₁, rhoOfX_xOfRho hr₂, ← rhoHat_rhoOfX,
    ← rhoHat_rhoOfX, rhoOfX_xOfRho hr₁, rhoOfX_xOfRho hr₂] at hx
  rw [hx]; congr 1
  rw [xOfRho_apply, xOfRho_apply, ← Real.log_mul (chiOfRho_pos hr₁).ne' (chiOfRho_pos hr₂).ne',
    Real.rpow_def_of_pos (mul_pos (chiOfRho_pos hr₁) (chiOfRho_pos hr₂)), mul_comm]

/-- Self-dual coherent-state lattice weight $w_k(a) = c_k(a) \, \rho_*^{a + k}$ summing to $1$
over $k \in \mathbb{N}$. -/
noncomputable def coherentSelfDualWeight (a : ℝ) (k : ℕ) : ℝ :=
  coherentRadialCoeff a k * rhoStar ^ (a + (k : ℝ))
theorem coherentSelfDualWeight_def :
    coherentSelfDualWeight = fun (a : ℝ) (k : ℕ) ↦
      coherentRadialCoeff a k * rhoStar ^ (a + (k : ℝ)) := by rfl
theorem coherentSelfDualWeight_apply (a : ℝ) (k : ℕ) :
    coherentSelfDualWeight a k = coherentRadialCoeff a k * rhoStar ^ (a + (k : ℝ)) := by rfl
theorem hasSum_coherentSelfDualWeight (a : ℝ) : HasSum (coherentSelfDualWeight a) 1 := by
  have hs := hasSum_coherentRadialCoeff a rhoStar_mem_Ioo
  rwa [chiOfRho_rhoStar, Real.one_rpow] at hs
theorem coherentSelfDualWeight_nonneg {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    0 ≤ coherentSelfDualWeight a k :=
  mul_nonneg (coherentRadialCoeff_nonneg ha k) (Real.rpow_nonneg rhoStar_pos.le _)

/-- Nonnegative rescaled spectral exponent $\max(0, \Delta u / \sqrt{2})$. -/
noncomputable def coherentExpCoord (Δ u : ℝ) : ℝ := max 0 (Δ * u / Real.sqrt 2)
theorem coherentExpCoord_def :
    coherentExpCoord = fun Δ u : ℝ ↦ max 0 (Δ * u / Real.sqrt 2) := by rfl
theorem coherentExpCoord_apply (Δ u : ℝ) :
    coherentExpCoord Δ u = max 0 (Δ * u / Real.sqrt 2) := by rfl

/-- Canonical base OPE Borel measure on $\mathbb{R}^2_+$ encoding the positive radial monomial
decomposition of `coherentStateCorrelatorRho ν Δ`. -/
noncomputable def coherentStateOPEMeasure (ν : ProbabilityMeasure R2) (Δ : ℝ) : Measure R2 :=
  Measure.sum fun p : ℕ × ℕ ↦
    ((ν : Measure R2).withDensity fun η ↦
      ENNReal.ofReal (coherentSelfDualWeight (coherentExpCoord Δ (η 0)) p.1 *
        coherentSelfDualWeight (coherentExpCoord Δ (η 1)) p.2)).map
      (fun η ↦ vec2 (coherentExpCoord Δ (η 0) + p.1) (coherentExpCoord Δ (η 1) + p.2))
theorem coherentStateOPEMeasure_def (ν : ProbabilityMeasure R2) (Δ : ℝ) :
    coherentStateOPEMeasure ν Δ = Measure.sum fun p : ℕ × ℕ ↦
      ((ν : Measure R2).withDensity fun η ↦
        ENNReal.ofReal (coherentSelfDualWeight (coherentExpCoord Δ (η 0)) p.1 *
          coherentSelfDualWeight (coherentExpCoord Δ (η 1)) p.2)).map
        (fun η ↦ vec2 (coherentExpCoord Δ (η 0) + p.1) (coherentExpCoord Δ (η 1) + p.2)) := by rfl

private lemma measurable_ascPochhammer_eval (k : ℕ) :
    Measurable (fun x : ℝ ↦ (ascPochhammer ℝ k).eval x) := by
  induction k with
  | zero => simp [ascPochhammer_zero]
  | succ k ih =>
    simp_rw [ascPochhammer_succ_eval]; exact ih.mul (measurable_id.add measurable_const)

private lemma continuous_coherentExpCoord (Δ : ℝ) (i : Fin 2) :
    Continuous (fun η : R2 ↦ coherentExpCoord Δ (η i)) := by
  simp only [coherentExpCoord_apply]
  exact continuous_const.max
    ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i)).div_const _)

private lemma measurable_coherentTerm (Δ r : ℝ) (i : Fin 2) (k : ℕ) :
    Measurable (fun η : R2 ↦ coherentRadialCoeff (coherentExpCoord Δ (η i)) k *
      r ^ (coherentExpCoord Δ (η i) + k)) := by
  have ha := (continuous_coherentExpCoord Δ i).measurable
  have hp := (measurable_ascPochhammer_eval k).comp (ha.const_mul 2)
  simp only [coherentRadialCoeff_apply]
  exact (((measurable_const.pow ha).mul hp).div_const _).mul
    (measurable_const.pow (ha.add measurable_const))

private lemma measurable_coherentSelfDualWeight (Δ : ℝ) (i : Fin 2) (k : ℕ) :
    Measurable (fun η : R2 ↦ coherentSelfDualWeight (coherentExpCoord Δ (η i)) k) :=
  measurable_coherentTerm Δ rhoStar i k

private lemma measurable_coherentShiftMap (Δ : ℝ) (p : ℕ × ℕ) :
    Measurable
      (fun η : R2 ↦ vec2 (coherentExpCoord Δ (η 0) + p.1) (coherentExpCoord Δ (η 1) + p.2)) :=
  (Continuous.vec2_mk ((continuous_coherentExpCoord Δ 0).add continuous_const)
    ((continuous_coherentExpCoord Δ 1).add continuous_const)).measurable

private lemma tsum_ofReal_prod_eq {f g : ℕ → ℝ} (hf_nn : ∀ k, 0 ≤ f k) (hg_nn : ∀ k, 0 ≤ g k)
    {sf sg : ℝ} (hsf : 0 ≤ sf) (hf : HasSum f sf) (hg : HasSum g sg) :
    (∑' p : ℕ × ℕ, ENNReal.ofReal (f p.1 * g p.2)) = ENNReal.ofReal (sf * sg) := by
  have hmul (p : ℕ × ℕ) :
      ENNReal.ofReal (f p.1 * g p.2) = ENNReal.ofReal (f p.1) * ENNReal.ofReal (g p.2) :=
    ENNReal.ofReal_mul (hf_nn p.1)
  have hg_sum : (∑' b : ℕ, ENNReal.ofReal (g b)) = ENNReal.ofReal sg := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hg_nn hg.summable, hg.tsum_eq]
  have hf_sum : (∑' a : ℕ, ENNReal.ofReal (f a)) = ENNReal.ofReal sf := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hf_nn hf.summable, hf.tsum_eq]
  simp_rw [hmul]; rw [tsum_prod']
  simp_rw [ENNReal.tsum_mul_left, hg_sum]
  rw [ENNReal.tsum_mul_right, hf_sum, ← ENNReal.ofReal_mul hsf]

/-- `coherentStateOPEMeasure ν Δ` is a Borel probability measure on $\mathbb{R}^2$. -/
instance instIsProbabilityMeasureCoherentStateOPEMeasure (ν : ProbabilityMeasure R2) (Δ : ℝ) :
    IsProbabilityMeasure (coherentStateOPEMeasure ν Δ) := by
  constructor
  rw [coherentStateOPEMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  set wp : ℕ × ℕ → R2 → ℝ≥0∞ := fun p η ↦
    ENNReal.ofReal (coherentSelfDualWeight (coherentExpCoord Δ (η 0)) p.1 *
      coherentSelfDualWeight (coherentExpCoord Δ (η 1)) p.2)
  have hterm (p : ℕ × ℕ) : (((ν : Measure R2).withDensity fun η ↦
      ENNReal.ofReal (coherentSelfDualWeight (coherentExpCoord Δ (η 0)) p.1 *
        coherentSelfDualWeight (coherentExpCoord Δ (η 1)) p.2)).map
      (fun η ↦ vec2 (coherentExpCoord Δ (η 0) + p.1) (coherentExpCoord Δ (η 1) + p.2))) Set.univ =
      ∫⁻ η : R2, wp p η ∂(ν : Measure R2) := by
    rw [Measure.map_apply (measurable_coherentShiftMap Δ p) MeasurableSet.univ, Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [hterm]
  have hmeas_p : ∀ p : ℕ × ℕ, AEMeasurable (wp p) (ν : Measure R2) := fun p ↦
    ((measurable_coherentSelfDualWeight Δ 0 p.1).mul
      (measurable_coherentSelfDualWeight Δ 1 p.2)).ennreal_ofReal.aemeasurable
  rw [← MeasureTheory.lintegral_tsum hmeas_p]
  have hsum_one (η : R2) : (∑' p : ℕ × ℕ, wp p η) = 1 := by
    have ha₀ : 0 ≤ coherentExpCoord Δ (η 0) := by rw [coherentExpCoord_apply]; exact le_max_left 0 _
    have ha₁ : 0 ≤ coherentExpCoord Δ (η 1) := by rw [coherentExpCoord_apply]; exact le_max_left 0 _
    rw [tsum_ofReal_prod_eq (coherentSelfDualWeight_nonneg ha₀) (coherentSelfDualWeight_nonneg ha₁)
      zero_le_one (hasSum_coherentSelfDualWeight _) (hasSum_coherentSelfDualWeight _),
      mul_one, ENNReal.ofReal_one]
  simp_rw [hsum_one]; simp

/-- Support of `coherentStateOPEMeasure ν Δ` is contained in $\mathbb{R}^2_+$. -/
theorem coherentStateOPEMeasure_support_nonneg (ν : ProbabilityMeasure R2) (Δ : ℝ) :
    coherentStateOPEMeasure ν Δ NonnegQuadrantᶜ = 0 := by
  rw [coherentStateOPEMeasure_def, Measure.sum_apply _ measurableSet_nonnegQuadrant.compl]
  have hzero (p : ℕ × ℕ) : (((ν : Measure R2).withDensity fun η ↦
      ENNReal.ofReal (coherentSelfDualWeight (coherentExpCoord Δ (η 0)) p.1 *
        coherentSelfDualWeight (coherentExpCoord Δ (η 1)) p.2)).map
      (fun η ↦ vec2 (coherentExpCoord Δ (η 0) + p.1) (coherentExpCoord Δ (η 1) + p.2)))
      NonnegQuadrantᶜ = 0 := by
    rw [Measure.map_apply (measurable_coherentShiftMap Δ p) measurableSet_nonnegQuadrant.compl,
      show (fun η : R2 ↦ vec2 (coherentExpCoord Δ (η 0) + p.1) (coherentExpCoord Δ (η 1) + p.2)) ⁻¹'
        NonnegQuadrantᶜ = ∅ by
        ext η; simp only [Set.mem_preimage, Set.mem_compl_iff, mem_nonnegQuadrant_iff, vec2_zero,
          vec2_one, coherentExpCoord_apply, Set.mem_empty_iff_false, iff_false, not_not]
        exact ⟨add_nonneg (le_max_left 0 _) (Nat.cast_nonneg _),
          add_nonneg (le_max_left 0 _) (Nat.cast_nonneg _)⟩, measure_empty]
  simp_rw [hzero]; simp

/-- Positive radial monomial decomposition of `coherentStateCorrelatorRho`: for any classical
measure $\nu$ and $\Delta \ge 0$, `coherentStateCorrelatorRho ν Δ r₁ r₂` equals the radial monomial
integral against the probability measure `coherentStateOPEMeasure ν Δ` on $\mathbb{R}^2_+$. -/
theorem IsClassicalMeasure.coherentStateCorrelatorRho_eq_integral_opeMeasure
    {ν : ProbabilityMeasure R2} (hν : IsClassicalMeasure ν) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo 0 1) (hr₂ : r₂ ∈ Set.Ioo 0 1) :
    coherentStateCorrelatorRho ν Δ r₁ r₂ =
      ∫ h : R2, (r₁ / rhoStar) ^ (h 0) * (r₂ / rhoStar) ^ (h 1)
        ∂(coherentStateOPEMeasure ν Δ) := by
  obtain ⟨hν_supp, _, _⟩ := isClassicalMeasure_iff.mp hν
  have hg_meas : Measurable (fun h : R2 ↦ (r₁ / rhoStar) ^ (h 0) * (r₂ / rhoStar) ^ (h 1)) :=
    (measurable_const.pow (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable).mul
      (measurable_const.pow (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable)
  have hg_nn (h : R2) : 0 ≤ (r₁ / rhoStar) ^ (h 0) * (r₂ / rhoStar) ^ (h 1) :=
    mul_nonneg (Real.rpow_nonneg (div_pos hr₁.1 rhoStar_pos).le _)
      (Real.rpow_nonneg (div_pos hr₂.1 rhoStar_pos).le _)
  have hf_meas : Measurable (fun η : R2 ↦
      chiOfRho r₁ ^ (Δ * η 0 / Real.sqrt 2) * chiOfRho r₂ ^ (Δ * η 1 / Real.sqrt 2)) :=
    (measurable_const.pow
      (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).const_mul Δ).div_const _).measurable).mul
      (measurable_const.pow
        (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).const_mul Δ).div_const _).measurable)
  have hf_nn (η : R2) :
      0 ≤ chiOfRho r₁ ^ (Δ * η 0 / Real.sqrt 2) * chiOfRho r₂ ^ (Δ * η 1 / Real.sqrt 2) :=
    mul_nonneg (Real.rpow_nonneg (chiOfRho_pos hr₁).le _)
      (Real.rpow_nonneg (chiOfRho_pos hr₂).le _)
  rw [coherentStateCorrelatorRho_def,
    MeasureTheory.integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf_nn)
      hf_meas.aestronglyMeasurable,
    MeasureTheory.integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg_nn)
      hg_meas.aestronglyMeasurable]
  congr 1; rw [coherentStateOPEMeasure_def, MeasureTheory.lintegral_sum_measure]
  set termF : ℕ × ℕ → R2 → ℝ≥0∞ := fun p η ↦ ENNReal.ofReal
    ((coherentRadialCoeff (coherentExpCoord Δ (η 0)) p.1 * r₁ ^ (coherentExpCoord Δ (η 0) + p.1)) *
      (coherentRadialCoeff (coherentExpCoord Δ (η 1)) p.2 * r₂ ^ (coherentExpCoord Δ (η 1) + p.2)))
  have hterm (p : ℕ × ℕ) :
      (∫⁻ h : R2, ENNReal.ofReal ((r₁ / rhoStar) ^ (h 0) * (r₂ / rhoStar) ^ (h 1))
        ∂(((ν : Measure R2).withDensity fun η ↦
          ENNReal.ofReal (coherentSelfDualWeight (coherentExpCoord Δ (η 0)) p.1 *
            coherentSelfDualWeight (coherentExpCoord Δ (η 1)) p.2)).map
          (fun η ↦ vec2 (coherentExpCoord Δ (η 0) + p.1) (coherentExpCoord Δ (η 1) + p.2)))) =
      ∫⁻ η : R2, termF p η ∂(ν : Measure R2) := by
    have hd_meas : Measurable (fun η : R2 ↦ ENNReal.ofReal
        (coherentSelfDualWeight (coherentExpCoord Δ (η 0)) p.1 *
          coherentSelfDualWeight (coherentExpCoord Δ (η 1)) p.2)) :=
      ((measurable_coherentSelfDualWeight Δ 0 p.1).mul
        (measurable_coherentSelfDualWeight Δ 1 p.2)).ennreal_ofReal
    have hg_comp : Measurable (fun η : R2 ↦ ENNReal.ofReal
        ((r₁ / rhoStar) ^ (vec2 (coherentExpCoord Δ (η 0) + p.1)
            (coherentExpCoord Δ (η 1) + p.2) 0) *
          (r₂ / rhoStar) ^ (vec2 (coherentExpCoord Δ (η 0) + p.1)
            (coherentExpCoord Δ (η 1) + p.2) 1))) :=
      hg_meas.ennreal_ofReal.comp (measurable_coherentShiftMap Δ p)
    rw [lintegral_map hg_meas.ennreal_ofReal (measurable_coherentShiftMap Δ p),
      MeasureTheory.lintegral_withDensity_eq_lintegral_mul (ν : Measure R2) hd_meas hg_comp]
    congr 1 with η; simp only [Pi.mul_apply, vec2_zero, vec2_one, termF]
    have ha₀ : 0 ≤ coherentExpCoord Δ (η 0) := by rw [coherentExpCoord_apply]; exact le_max_left 0 _
    have ha₁ : 0 ≤ coherentExpCoord Δ (η 1) := by rw [coherentExpCoord_apply]; exact le_max_left 0 _
    rw [← ENNReal.ofReal_mul (mul_nonneg (coherentSelfDualWeight_nonneg ha₀ p.1)
      (coherentSelfDualWeight_nonneg ha₁ p.2))]
    congr 1
    have hcancel (a r : ℝ) (k : ℕ) (hr_pos : 0 < r) :
        coherentSelfDualWeight a k * (r / rhoStar) ^ (a + (k : ℝ)) =
          coherentRadialCoeff a k * r ^ (a + (k : ℝ)) := by
      rw [coherentSelfDualWeight_apply, mul_assoc,
        ← Real.mul_rpow rhoStar_pos.le (div_pos hr_pos rhoStar_pos).le,
        mul_div_cancel₀ _ rhoStar_ne_zero]
    rw [mul_mul_mul_comm, hcancel _ r₁ p.1 hr₁.1, hcancel _ r₂ p.2 hr₂.1]
  simp_rw [hterm]
  have hmeas_p : ∀ p : ℕ × ℕ, AEMeasurable (termF p) (ν : Measure R2) := fun p ↦
    ((measurable_coherentTerm Δ r₁ 0 p.1).mul
      (measurable_coherentTerm Δ r₂ 1 p.2)).ennreal_ofReal.aemeasurable
  rw [← MeasureTheory.lintegral_tsum hmeas_p]
  refine lintegral_congr_ae ?_
  filter_upwards [mem_ae_iff.mpr hν_supp] with η hη
  rw [mem_classicalSquare_iff] at hη; dsimp only [termF]
  have ha₀ : 0 ≤ Δ * η 0 / Real.sqrt 2 := div_nonneg (mul_nonneg hΔ hη.1.1) (Real.sqrt_nonneg 2)
  have ha₁ : 0 ≤ Δ * η 1 / Real.sqrt 2 := div_nonneg (mul_nonneg hΔ hη.2.1) (Real.sqrt_nonneg 2)
  have h0 : coherentExpCoord Δ (η 0) = Δ * η 0 / Real.sqrt 2 := by
    rw [coherentExpCoord_apply]; exact max_eq_right ha₀
  have h1 : coherentExpCoord Δ (η 1) = Δ * η 1 / Real.sqrt 2 := by
    rw [coherentExpCoord_apply]; exact max_eq_right ha₁
  rw [h0, h1]
  exact (tsum_ofReal_prod_eq
    (fun k ↦ mul_nonneg (coherentRadialCoeff_nonneg ha₀ k) (Real.rpow_nonneg hr₁.1.le _))
    (fun k ↦ mul_nonneg (coherentRadialCoeff_nonneg ha₁ k) (Real.rpow_nonneg hr₂.1.le _))
    (Real.rpow_nonneg (chiOfRho_pos hr₁).le _)
    (hasSum_coherentRadialCoeff _ hr₁) (hasSum_coherentRadialCoeff _ hr₂)).symm

private noncomputable def torusHalfDenom (θ : ℝ) : ℂ :=
  (Real.cos (θ / 2) : ℂ) - Complex.I * ((Real.sqrt 2 * Real.sin (θ / 2) : ℝ) : ℂ)

private lemma torusHalfDenom_re (θ : ℝ) : (torusHalfDenom θ).re = Real.cos (θ / 2) := by
  simp only [torusHalfDenom, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero]

private lemma torusHalfDenom_im (θ : ℝ) :
    (torusHalfDenom θ).im = -(Real.sqrt 2 * Real.sin (θ / 2)) := by
  simp only [torusHalfDenom, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, one_mul, zero_add, zero_sub]

private lemma one_le_normSq_torusHalfDenom (θ : ℝ) :
    1 ≤ Complex.normSq (torusHalfDenom θ) := by
  rw [Complex.normSq_apply, torusHalfDenom_re, torusHalfDenom_im]
  nlinarith [Real.cos_sq_add_sin_sq (θ / 2), Real.sq_sqrt two_pos.le, sq_nonneg (Real.sin (θ / 2))]

private lemma one_le_norm_torusHalfDenom (θ : ℝ) : 1 ≤ ‖torusHalfDenom θ‖ := by
  rw [Complex.norm_def]; exact Real.le_sqrt_of_sq_le (by simpa using one_le_normSq_torusHalfDenom θ)

private lemma torusHalfDenom_ne_zero (θ : ℝ) : torusHalfDenom θ ≠ 0 := by
  intro h; have h1 := one_le_norm_torusHalfDenom θ; rw [h, norm_zero] at h1; linarith

private lemma chiOfRhoComplex_torus_eq (θ : ℝ) :
    chiOfRhoComplex (rhoStar * Complex.exp (Complex.I * θ)) = (torusHalfDenom θ ^ 2)⁻¹ := by
  set u : ℂ := (Real.cos (θ / 2) : ℂ) + Complex.I * (Real.sin (θ / 2) : ℂ)
  have hu : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) = u := by
    rw [mul_comm, Complex.exp_mul_I]
    simp only [u, Complex.ofReal_cos, Complex.ofReal_sin, mul_comm Complex.I]
  have hu2 : Complex.exp (Complex.I * (θ : ℂ)) = u ^ 2 := by
    rw [← hu, sq, ← Complex.exp_add]; congr 1; push_cast; ring
  have hcs := Real.cos_sq_add_sin_sq (θ / 2)
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hden_factor : 1 - (rhoStar : ℂ) * u ^ 2 =
      ((2 * (Real.sqrt 2 - 1) : ℝ) : ℂ) * u * torusHalfDenom θ := by
    apply Complex.ext
    · simp only [u, sq, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.add_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im,
        Complex.mul_im, torusHalfDenom_re, torusHalfDenom_im, rhoStar_def]
      linear_combination -hcs - 2 * Real.sin (θ / 2) ^ 2 * hr2
    · simp only [u, sq, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.add_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im,
        Complex.mul_re, torusHalfDenom_re, torusHalfDenom_im, rhoStar_def]
      linear_combination 2 * Real.cos (θ / 2) * Real.sin (θ / 2) * hr2
  have hsq : (1 - (rhoStar : ℂ) * u ^ 2) ^ 2 =
      4 * (rhoStar : ℂ) * u ^ 2 * torusHalfDenom θ ^ 2 := by
    rw [hden_factor, rhoStar_eq_sq]; push_cast; ring
  have hq_ne : torusHalfDenom θ ≠ 0 := torusHalfDenom_ne_zero θ
  have hu2_ne : u ^ 2 ≠ 0 := hu2 ▸ Complex.exp_ne_zero _
  have hu_ne : u ≠ 0 := fun h ↦ hu2_ne (by rw [h, zero_pow two_ne_zero])
  have hr_ne : (rhoStar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr rhoStar_ne_zero
  rw [chiOfRhoComplex_apply, hu2, hsq]; field_simp [hq_ne, hu_ne, hr_ne]

private lemma norm_chiOfRhoComplex_torus_cpow_le_one (θ : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ‖chiOfRhoComplex (rhoStar * Complex.exp (Complex.I * θ)) ^ (a : ℂ)‖ ≤ 1 := by
  rw [chiOfRhoComplex_torus_eq]
  set w : ℂ := (torusHalfDenom θ ^ 2)⁻¹
  have hq_norm : 1 ≤ ‖torusHalfDenom θ‖ := one_le_norm_torusHalfDenom θ
  have hw_pos : 0 < ‖w‖ := by simp only [w, norm_inv, norm_pow]; positivity
  have hw_le : ‖w‖ ≤ 1 := by
    simp only [w, norm_inv, norm_pow]; exact inv_le_one_of_one_le₀ (by nlinarith)
  rw [Complex.cpow_def_of_ne_zero (norm_pos_iff.mp hw_pos), Complex.norm_exp, Complex.mul_re,
    Complex.log_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ← Real.exp_zero]
  exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hw_pos.le hw_le) ha)

private lemma chiOfRhoComplex_torus_mem_slitPlane {θ : ℝ} (hθ : |θ| ≤ 1) :
    chiOfRhoComplex (rhoStar * Complex.exp (Complex.I * θ)) ∈ Complex.slitPlane := by
  rw [chiOfRhoComplex_torus_eq, Complex.mem_slitPlane_iff]; left
  have hnsq_pos : 0 < Complex.normSq (torusHalfDenom θ ^ 2) :=
    Complex.normSq_pos.mpr (pow_ne_zero 2 (torusHalfDenom_ne_zero θ))
  have hsin_le : |Real.sin (θ / 2)| ≤ 1 / 2 := by
    calc |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
      _ = |θ| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 1 / 2 := by linarith
  have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ 1 / 4 := by have hb := abs_le.mp hsin_le; nlinarith
  have hre_pos : 0 < (torusHalfDenom θ ^ 2).re := by
    rw [sq, Complex.mul_re, torusHalfDenom_re, torusHalfDenom_im]
    nlinarith [Real.cos_sq_add_sin_sq (θ / 2), Real.sq_sqrt two_pos.le]
  rw [Complex.inv_re]; exact div_pos hre_pos hnsq_pos

private lemma norm_chiOfRhoComplex_torus_cpow_sub_exp_le {θ : ℝ} (hθ : |θ| ≤ 1) {a : ℝ}
    (ha : 0 ≤ a) :
    ‖chiOfRhoComplex (rhoStar * Complex.exp (Complex.I * θ)) ^ (a : ℂ) -
        Complex.exp (Complex.I * ((Real.sqrt 2 * a * θ : ℝ) : ℂ))‖ ≤
      (1 / 2) * a * θ ^ 2 := by
  set w : ℝ → ℂ := fun τ ↦ chiOfRhoComplex (rhoStar * Complex.exp (Complex.I * τ))
  set F : ℝ → ℂ := fun τ ↦ w τ ^ (a : ℂ) *
    Complex.exp (-Complex.I * ((Real.sqrt 2 * a * τ : ℝ) : ℂ))
  set F' : ℝ → ℂ := fun τ ↦ -((a : ℂ) * (Real.sin (τ / 2) : ℂ) / torusHalfDenom τ) * F τ
  have hF0 : F 0 = 1 := by simp [F, w, chiOfRhoComplex_ofReal]
  have hnorm_eq : ‖w θ ^ (a : ℂ) - Complex.exp (Complex.I * ((Real.sqrt 2 * a * θ : ℝ) : ℂ))‖ =
      ‖F θ - F 0‖ := by
    rw [hF0]
    have hexp_norm : ‖Complex.exp (Complex.I * ((Real.sqrt 2 * a * θ : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hmul_id : (F θ - 1) * Complex.exp (Complex.I * ((Real.sqrt 2 * a * θ : ℝ) : ℂ)) =
        w θ ^ (a : ℂ) - Complex.exp (Complex.I * ((Real.sqrt 2 * a * θ : ℝ) : ℂ)) := by
      dsimp only [F]
      rw [sub_mul, one_mul, mul_assoc, ← Complex.exp_add,
        show -Complex.I * ((Real.sqrt 2 * a * θ : ℝ) : ℂ) +
          Complex.I * ((Real.sqrt 2 * a * θ : ℝ) : ℂ) = 0 by ring,
        Complex.exp_zero, mul_one]
    rw [← hmul_id, norm_mul, hexp_norm, mul_one]
  rw [hnorm_eq]
  have hmem_abs : ∀ τ ∈ Set.uIcc 0 θ, |τ| ≤ |θ| := fun τ hτ ↦ by
    rcases Set.mem_uIcc.mp hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
    · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
  have hderiv : ∀ τ ∈ Set.uIcc 0 θ, HasDerivWithinAt F (F' τ) (Set.uIcc 0 θ) τ := by
    intro τ hτ
    have hd_half : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2 : ℝ) τ :=
      ((hasDerivAt_id' τ).div_const 2).congr_deriv (by ring)
    have hd_cos_r : HasDerivAt (fun s : ℝ ↦ Real.cos (s / 2)) (-(Real.sin (τ / 2) / 2)) τ :=
      hd_half.cos.congr_deriv (by ring)
    have hd_sin_r : HasDerivAt (fun s : ℝ ↦ Real.sqrt 2 * Real.sin (s / 2))
        (Real.sqrt 2 * Real.cos (τ / 2) / 2) τ :=
      (hd_half.sin.const_mul (Real.sqrt 2)).congr_deriv (by ring)
    obtain ⟨q', hd_q, hq'_def⟩ : ∃ q' : ℂ, HasDerivAt torusHalfDenom q' τ ∧
        q' = -((Real.sin (τ / 2) : ℂ) / 2) -
          Complex.I * ((Real.sqrt 2 : ℂ) * (Real.cos (τ / 2) : ℂ) / 2) :=
      ⟨_, (hd_cos_r.ofReal_comp.sub (hd_sin_r.ofReal_comp.const_mul Complex.I)).congr_deriv (by
        simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul,
          Complex.ofReal_ofNat]), rfl⟩
    have hq_ne : torusHalfDenom τ ≠ 0 := torusHalfDenom_ne_zero τ
    have hq2_ne : torusHalfDenom τ ^ 2 ≠ 0 := pow_ne_zero 2 hq_ne
    have hd_w : HasDerivAt w (-(2 * torusHalfDenom τ * q') / (torusHalfDenom τ ^ 2) ^ 2) τ := by
      rw [show w = fun s ↦ (torusHalfDenom s ^ 2)⁻¹ from funext chiOfRhoComplex_torus_eq]
      exact ((hd_q.pow 2).inv hq2_ne).congr_deriv (by dsimp; ring)
    have hslit : w τ ∈ Complex.slitPlane :=
      chiOfRhoComplex_torus_mem_slitPlane ((hmem_abs τ hτ).trans hθ)
    have hd_wa : HasDerivAt (fun s : ℝ ↦ w s ^ (a : ℂ))
        (((a : ℂ) * w τ ^ ((a : ℂ) - 1) * 1) *
          (-(2 * torusHalfDenom τ * q') / (torusHalfDenom τ ^ 2) ^ 2)) τ :=
      ((hasDerivAt_id' (w τ)).cpow_const hslit (c := (a : ℂ))).comp τ hd_w
    have hd_lin_r : HasDerivAt (fun s : ℝ ↦ Real.sqrt 2 * a * s) (Real.sqrt 2 * a) τ :=
      ((hasDerivAt_id' τ).const_mul (Real.sqrt 2 * a)).congr_deriv (by ring)
    have hd_exp : HasDerivAt
        (fun s : ℝ ↦ Complex.exp (-Complex.I * ((Real.sqrt 2 * a * s : ℝ) : ℂ)))
        ((-Complex.I * ((Real.sqrt 2 : ℂ) * (a : ℂ))) *
          Complex.exp (-Complex.I * ((Real.sqrt 2 * a * τ : ℝ) : ℂ))) τ :=
      ((Complex.hasDerivAt_exp _).comp τ (hd_lin_r.ofReal_comp.const_mul (-Complex.I))).congr_deriv
        (by simp only [Complex.ofReal_mul]; ring)
    refine ((hd_wa.mul hd_exp).congr_deriv ?_).hasDerivWithinAt
    have hw_eq : w τ = (torusHalfDenom τ ^ 2)⁻¹ := chiOfRhoComplex_torus_eq τ
    have hw_ne : w τ ≠ 0 := hw_eq ▸ inv_ne_zero hq2_ne
    have hcpow_split : w τ ^ (a : ℂ) = w τ ^ ((a : ℂ) - 1) * w τ := by
      calc w τ ^ (a : ℂ) = w τ ^ ((a : ℂ) - 1 + 1) := by rw [sub_add_cancel]
        _ = w τ ^ ((a : ℂ) - 1) * w τ := by rw [Complex.cpow_add _ _ hw_ne, Complex.cpow_one]
    have hratio : -(2 * torusHalfDenom τ * q') / (torusHalfDenom τ ^ 2) ^ 2 =
        w τ * (-2 * q' / torusHalfDenom τ) := by rw [hw_eq]; field_simp [hq_ne]
    have hkey : -2 * q' - Complex.I * (Real.sqrt 2 : ℂ) * torusHalfDenom τ =
        -(Real.sin (τ / 2) : ℂ) := by
      have hr2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt two_pos.le
      rw [hq'_def]; dsimp only [torusHalfDenom]; rw [Complex.ofReal_mul]
      linear_combination (Real.sin (τ / 2) : ℂ) * Complex.I ^ 2 * hr2 +
        2 * (Real.sin (τ / 2) : ℂ) * Complex.I_sq
    dsimp only [F', F]
    rw [mul_one, hratio, show (a : ℂ) * w τ ^ ((a : ℂ) - 1) * (w τ * (-2 * q' / torusHalfDenom τ)) =
      (a : ℂ) * (w τ ^ ((a : ℂ) - 1) * w τ) * (-2 * q' / torusHalfDenom τ) by ring,
      ← hcpow_split]
    field_simp [hq_ne]
    linear_combination (a : ℂ) * w τ ^ (a : ℂ) * hkey
  have hbound : ∀ τ ∈ Set.uIcc 0 θ, ‖F' τ‖ ≤ (1 / 2) * a * |θ| := by
    intro τ hτ
    have hτ_le : |τ| ≤ |θ| := hmem_abs τ hτ
    dsimp only [F', F]
    have hnorm_F : ‖w τ ^ (a : ℂ) *
        Complex.exp (-Complex.I * ((Real.sqrt 2 * a * τ : ℝ) : ℂ))‖ ≤ 1 := by
      rw [norm_mul, show -Complex.I * ((Real.sqrt 2 * a * τ : ℝ) : ℂ) =
        ((-Real.sqrt 2 * a * τ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact norm_chiOfRhoComplex_torus_cpow_le_one τ ha
    have hsin_div : ‖(a : ℂ) * (Real.sin (τ / 2) : ℂ) / torusHalfDenom τ‖ ≤ (1 / 2) * a * |θ| := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha, Complex.norm_real,
        Real.norm_eq_abs]
      calc a * |Real.sin (τ / 2)| / ‖torusHalfDenom τ‖
          ≤ a * |Real.sin (τ / 2)| / 1 := div_le_div_of_nonneg_left
            (mul_nonneg ha (abs_nonneg _)) one_pos (one_le_norm_torusHalfDenom τ)
        _ ≤ a * (|τ| / 2) := by
            rw [div_one]; exact mul_le_mul_of_nonneg_left
              (Real.abs_sin_le_abs.trans_eq
                (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)])) ha
        _ ≤ (1 / 2) * a * |θ| := by nlinarith
    rw [norm_mul, norm_neg]
    exact (mul_le_mul hsin_div hnorm_F (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  exact (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_uIcc 0 θ)
    Set.left_mem_uIcc Set.right_mem_uIcc).trans_eq
    (by rw [sub_zero, Real.norm_eq_abs, ← sq_abs]; ring)

/-- Asymptotic agreement $\lim_{n \to \infty} (\tilde{\mathcal{G}}_{\Delta_n}(\Delta_n^\beta
\tilde{\boldsymbol{t}}) - \phi_\nu(\Delta_n^\beta \tilde{\boldsymbol{t}})) = 0$ along the self-dual
torus fiber for any classical measure $\nu$ and $\beta < 1 / 2$. -/
theorem IsClassicalMeasure.coherentStateTorus_sub_charFunClassical_tendsto
    {ν : ProbabilityMeasure R2} (hν : IsClassicalMeasure ν) (H : HeavyingSequence)
    {β : ℝ} (hβ : β < 1 / 2) (t : R2) :
    Filter.Tendsto
      (fun n ↦ coherentStateCorrelatorTorus ν (H.dim n) ((H.dim n) ^ β • t) -
        charFunClassical ν ((H.dim n) ^ β • t))
      Filter.atTop (𝓝 0) := by
  obtain ⟨hν_supp, _, _⟩ := isClassicalMeasure_iff.mp hν
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hθ (i : Fin 2) : ∀ᶠ n in Filter.atTop, |2 * Real.pi * t i * (H.dim n) ^ (β - 1)| ≤ 1 := by
    have h := (continuous_abs.tendsto 0).comp
      (tendsto_const_mul_rpow_dim H (2 * Real.pi * t i) (β - 1) (by linarith))
    rw [abs_zero] at h; exact h.eventually (ge_mem_nhds one_pos)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_const_mul_rpow_dim H (2 * Real.pi ^ 2 * ‖t‖ ^ 2) (2 * β - 1) (by linarith))
  filter_upwards [hθ 0, hθ 1] with n hn0 hn1
  set Δ := H.dim n
  have hΔ_pos : 0 < Δ := H.dim_pos n
  set θ₀ : ℝ := 2 * Real.pi * t 0 * Δ ^ (β - 1)
  set θ₁ : ℝ := 2 * Real.pi * t 1 * Δ ^ (β - 1)
  have hθ_eq (i : Fin 2) :
      2 * (Real.pi : ℂ) * (((Δ ^ β • t) i : ℝ) : ℂ) / (Δ : ℂ) =
        ((2 * Real.pi * t i * Δ ^ (β - 1) : ℝ) : ℂ) := by
    have hr : 2 * Real.pi * (Δ ^ β • t) i / Δ = 2 * Real.pi * t i * Δ ^ (β - 1) := by
      simp only [PiLp.smul_apply, smul_eq_mul, div_eq_mul_inv]
      have hp : Δ ^ β * Δ⁻¹ = Δ ^ (β - 1) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hΔ_pos, sub_eq_add_neg]
      rw [show 2 * Real.pi * (Δ ^ β * t i) * Δ⁻¹ = 2 * Real.pi * t i * (Δ ^ β * Δ⁻¹) by ring, hp]
    exact (by push_cast; rfl : (((2 * Real.pi * (Δ ^ β • t) i / Δ : ℝ) : ℂ)) = _).symm.trans
      (congrArg Complex.ofReal hr)
  rw [coherentStateCorrelatorTorus_def, charFunClassical_def, hθ_eq 0, hθ_eq 1]
  set w₀ : ℂ := chiOfRhoComplex (rhoStar * Complex.exp (Complex.I * θ₀))
  set w₁ : ℂ := chiOfRhoComplex (rhoStar * Complex.exp (Complex.I * θ₁))
  have hint1 : Integrable (fun η : R2 ↦
      w₀ ^ ((Δ * η 0 / Real.sqrt 2 : ℝ) : ℂ) * w₁ ^ ((Δ * η 1 / Real.sqrt 2 : ℝ) : ℂ))
      (ν : Measure R2) := by
    have hc (i : Fin 2) : Continuous (fun η : R2 ↦ ((Δ * η i / Real.sqrt 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).const_mul Δ).div_const _)
    have hw (θ : ℝ) : chiOfRhoComplex (rhoStar * Complex.exp (Complex.I * θ)) ≠ 0 :=
      chiOfRhoComplex_torus_eq θ ▸ inv_ne_zero (pow_ne_zero 2 (torusHalfDenom_ne_zero θ))
    have hcont : Continuous (fun η : R2 ↦
        w₀ ^ ((Δ * η 0 / Real.sqrt 2 : ℝ) : ℂ) * w₁ ^ ((Δ * η 1 / Real.sqrt 2 : ℝ) : ℂ)) := by
      rw [show (fun η : R2 ↦
            w₀ ^ ((Δ * η 0 / Real.sqrt 2 : ℝ) : ℂ) * w₁ ^ ((Δ * η 1 / Real.sqrt 2 : ℝ) : ℂ)) =
          fun η : R2 ↦ Complex.exp (Complex.log w₀ * ((Δ * η 0 / Real.sqrt 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.log w₁ * ((Δ * η 1 / Real.sqrt 2 : ℝ) : ℂ)) by
        ext η; rw [Complex.cpow_def_of_ne_zero (hw θ₀), Complex.cpow_def_of_ne_zero (hw θ₁)]]
      exact (Complex.continuous_exp.comp (continuous_const.mul (hc 0))).mul
        (Complex.continuous_exp.comp (continuous_const.mul (hc 1)))
    refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [mem_ae_iff.mpr hν_supp] with η hη
    rw [mem_classicalSquare_iff] at hη; rw [norm_mul]
    exact (mul_le_mul
      (norm_chiOfRhoComplex_torus_cpow_le_one θ₀
        (div_nonneg (mul_nonneg hΔ_pos.le hη.1.1) (Real.sqrt_nonneg 2)))
      (norm_chiOfRhoComplex_torus_cpow_le_one θ₁
        (div_nonneg (mul_nonneg hΔ_pos.le hη.2.1) (Real.sqrt_nonneg 2)))
      (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hint2 : Integrable (fun η : R2 ↦
      Complex.exp (Complex.I * (2 * Real.pi * ⟪Δ ^ β • t, η⟫_ℝ))) (ν : Measure R2) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop : Continuous _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun η ↦ ?_)
    rw [show Complex.I * (2 * (Real.pi : ℂ) * (⟪Δ ^ β • t, η⟫_ℝ : ℂ)) =
      ((2 * Real.pi * ⟪Δ ^ β • t, η⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [← integral_sub hint1 hint2]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae (hint1.sub hint2).norm
      (integrable_const (2 * Real.pi ^ 2 * ‖t‖ ^ 2 * Δ ^ (2 * β - 1))) ?_).trans_eq (by simp))
  filter_upwards [mem_ae_iff.mpr hν_supp] with η hη
  rw [mem_classicalSquare_iff] at hη
  set a₀ : ℝ := Δ * η 0 / Real.sqrt 2
  set a₁ : ℝ := Δ * η 1 / Real.sqrt 2
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have ha₀ : 0 ≤ a₀ := div_nonneg (mul_nonneg hΔ_pos.le hη.1.1) h2pos.le
  have ha₁ : 0 ≤ a₁ := div_nonneg (mul_nonneg hΔ_pos.le hη.2.1) h2pos.le
  have ha₀_le : a₀ ≤ Δ := by dsimp [a₀]; rw [div_le_iff₀ h2pos]; nlinarith [hη.1.2]
  have ha₁_le : a₁ ≤ Δ := by dsimp [a₁]; rw [div_le_iff₀ h2pos]; nlinarith [hη.2.2]
  set z₀ : ℂ := w₀ ^ (a₀ : ℂ)
  set z₁ : ℂ := w₁ ^ (a₁ : ℂ)
  set e₀ : ℂ := Complex.exp (Complex.I * ((Real.sqrt 2 * a₀ * θ₀ : ℝ) : ℂ))
  set e₁ : ℂ := Complex.exp (Complex.I * ((Real.sqrt 2 * a₁ * θ₁ : ℝ) : ℂ))
  have he_prod : e₀ * e₁ = Complex.exp (Complex.I * (2 * Real.pi * ⟪Δ ^ β • t, η⟫_ℝ)) := by
    dsimp only [e₀, e₁, a₀, a₁, θ₀, θ₁]
    rw [← Complex.exp_add, r2_inner_eq]; simp only [PiLp.smul_apply, smul_eq_mul]
    have hp : Δ * Δ ^ (β - 1) = Δ ^ β := by
      nth_rw 1 [← Real.rpow_one Δ]; rw [← Real.rpow_add hΔ_pos]; ring_nf
    have h2ne : Real.sqrt 2 ≠ 0 := h2pos.ne'
    have hreal : Real.sqrt 2 * (Δ * η 0 / Real.sqrt 2) * (2 * Real.pi * t 0 * Δ ^ (β - 1)) +
        Real.sqrt 2 * (Δ * η 1 / Real.sqrt 2) * (2 * Real.pi * t 1 * Δ ^ (β - 1)) =
        2 * Real.pi * (Δ ^ β * t 0 * η 0 + Δ ^ β * t 1 * η 1) := by
      field_simp [h2ne]; rw [← hp]; ring
    congr 1; trans Complex.I * (((Real.sqrt 2 * (Δ * η 0 / Real.sqrt 2) *
        (2 * Real.pi * t 0 * Δ ^ (β - 1)) + Real.sqrt 2 * (Δ * η 1 / Real.sqrt 2) *
        (2 * Real.pi * t 1 * Δ ^ (β - 1)) : ℝ)) : ℂ)
    · push_cast; ring
    · rw [hreal]; push_cast; ring
  simp only [Pi.sub_apply]
  rw [← he_prod]
  have hz₀_le : ‖z₀‖ ≤ 1 := norm_chiOfRhoComplex_torus_cpow_le_one θ₀ ha₀
  have he₁_le : ‖e₁‖ ≤ 1 := by
    dsimp only [e₁]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hb₀ := norm_chiOfRhoComplex_torus_cpow_sub_exp_le hn0 ha₀
  have hb₁ := norm_chiOfRhoComplex_torus_cpow_sub_exp_le hn1 ha₁
  have hsq_norm : ‖t‖ ^ 2 = t 0 ^ 2 + t 1 ^ 2 := by rw [r2_norm_eq, Real.sq_sqrt (by positivity)]
  have hp2 : Δ * (Δ ^ (β - 1)) ^ 2 = Δ ^ (2 * β - 1) := by
    rw [← Real.rpow_natCast (Δ ^ (β - 1)) 2, ← Real.rpow_mul hΔ_pos.le]
    nth_rw 1 [← Real.rpow_one Δ]; rw [← Real.rpow_add hΔ_pos]; congr 1; push_cast; ring
  calc ‖z₀ * z₁ - e₀ * e₁‖
      ≤ ‖z₀‖ * ‖z₁ - e₁‖ + ‖z₀ - e₀‖ * ‖e₁‖ := by
        rw [show z₀ * z₁ - e₀ * e₁ = z₀ * (z₁ - e₁) + (z₀ - e₀) * e₁ by ring, ← norm_mul,
          ← norm_mul]
        exact norm_add_le _ _
    _ ≤ 1 * ((1 / 2) * a₁ * θ₁ ^ 2) + ((1 / 2) * a₀ * θ₀ ^ 2) * 1 := by gcongr
    _ ≤ (1 / 2) * Δ * θ₁ ^ 2 + (1 / 2) * Δ * θ₀ ^ 2 := by nlinarith [sq_nonneg θ₀, sq_nonneg θ₁]
    _ = 2 * Real.pi ^ 2 * ‖t‖ ^ 2 * Δ ^ (2 * β - 1) := by
        dsimp only [θ₀, θ₁]; rw [hsq_norm, ← hp2]; ring

/-- Additive asymptotic equivalence $\lim_{n \to \infty} (\mathcal{G}_n(\Delta_n^\beta
\tilde{\boldsymbol{t}}) - \tilde{\mathcal{G}}_{\Delta_n}(\Delta_n^\beta \tilde{\boldsymbol{t}})) =
0$ between the exact heavying correlator and the coherent-state correlator along the self-dual torus
fiber whenever `HasConvolutionCondition H ν (1 / 2)` holds and $\beta < 1 / 2$. -/
theorem coherentState_asymptotic_equivalence {H : HeavyingSequence} {ν : ProbabilityMeasure R2}
    (hν : IsClassicalMeasure ν) (hconv : HasConvolutionCondition H ν (1 / 2))
    {β : ℝ} (hβ : β < 1 / 2) (t : R2) :
    Filter.Tendsto
      (fun n ↦ (H.corr n).charFunRescaled ((H.dim n) ^ β • t) -
        coherentStateCorrelatorTorus ν (H.dim n) ((H.dim n) ^ β • t))
      Filter.atTop (𝓝 0) := by
  have hsub := (charFun_tendsto_of_convolutionCondition hconv hβ t).sub
    (hν.coherentStateTorus_sub_charFunClassical_tendsto H hβ t)
  rw [sub_zero] at hsub
  exact hsub.congr fun n ↦ by ring

/-! ### 4. Global and $\alpha$-local coherent state rate functions -/

/-- Support-function representation $\tilde{\lambda}_\nu(\boldsymbol{x}) =
h_{\mathrm{conv}(\mathrm{supp}\,\nu)}(\boldsymbol{x} / \sqrt{2})$. -/
theorem coherentStateRateFn_eq_supportFunction_convexHull (ν : ProbabilityMeasure R2) (x : R2) :
    coherentStateRateFn ν x =
      ProbabilityTheory.supportFunction (convexHull ℝ (ν : Measure R2).support)
        ((Real.sqrt 2)⁻¹ • x) := by
  rw [coherentStateRateFn_def, ProbabilityTheory.supportFunction_apply]
  congr 1 with y; simp [inner_smul_left, div_eq_inv_mul]

/-- By Bauer's maximum principle (`supportFunction_convexHull`), for any boundedly supported
probability measure $\nu$, $\tilde{\lambda}_\nu(\boldsymbol{x})$ equals the support function of
$\mathrm{supp}(\nu)$ at $\boldsymbol{x} / \sqrt{2}$. -/
theorem coherentStateRateFn_eq_supportFunction {ν : ProbabilityMeasure R2}
    (hbdd : Bornology.IsBounded (ν : Measure R2).support) (x : R2) :
    coherentStateRateFn ν x =
      ProbabilityTheory.supportFunction (ν : Measure R2).support ((Real.sqrt 2)⁻¹ • x) := by
  rw [coherentStateRateFn_eq_supportFunction_convexHull,
    ProbabilityTheory.supportFunction_convexHull
      (Measure.nonempty_support (IsProbabilityMeasure.ne_zero (ν : Measure R2))) hbdd]

theorem IsClassicalMeasure.coherentStateRateFn_eq_supportFunction {ν : ProbabilityMeasure R2}
    (hν : IsClassicalMeasure ν) (x : R2) :
    coherentStateRateFn ν x =
      ProbabilityTheory.supportFunction (ν : Measure R2).support ((Real.sqrt 2)⁻¹ • x) :=
  Papers.arxiv_2603_28853.coherentStateRateFn_eq_supportFunction
    hν.isCompact_support.isBounded x

/-- Heavy-limit rate function $\lim_{\Delta \to \infty} \Delta^{-1} \log
\tilde{\mathcal{G}}_\Delta(\boldsymbol{x}) = \tilde{\lambda}_\nu(\boldsymbol{x})$ for any
compactly supported probability measure $\nu$ on $\mathbb{R}^2$. -/
theorem tendsto_coherentStateRateFn_of_isCompact_support {ν : ProbabilityMeasure R2}
    (hcpt : IsCompact (ν : Measure R2).support) (x : R2) :
    Filter.Tendsto (fun Δ : ℝ ↦ Δ⁻¹ * Real.log (coherentStateCorrelatorX ν Δ x))
      Filter.atTop (𝓝 (coherentStateRateFn ν x)) := by
  set K : Set R2 := (ν : Measure R2).support
  set θ : R2 := (Real.sqrt 2)⁻¹ • x
  set M : ℝ := coherentStateRateFn ν x
  have hKne : K.Nonempty := Measure.nonempty_support (IsProbabilityMeasure.ne_zero (ν : Measure R2))
  have hM_eq : M = ProbabilityTheory.supportFunction K θ :=
    coherentStateRateFn_eq_supportFunction hcpt.isBounded x
  obtain ⟨η₀, hη₀_mem, hη₀_eq⟩ := ProbabilityTheory.exists_mem_supportFunction_eq hKne hcpt θ
  have hinner_θ (η : R2) : ⟪θ, η⟫_ℝ = ⟪x, η⟫_ℝ / Real.sqrt 2 := by
    rw [inner_smul_left]; simp [div_eq_inv_mul]
  obtain ⟨B, hB⟩ := hcpt.isBounded.exists_norm_le
  have hint (Δ : ℝ) :
      Integrable (fun η : R2 ↦ Real.exp (Δ * ⟪x, η⟫_ℝ / Real.sqrt 2)) (ν : Measure R2) := by
    refine (integrable_const (Real.exp (|Δ| * ‖x‖ * max B 0))).mono'
      (by fun_prop : Continuous _).aestronglyMeasurable ?_
    filter_upwards [mem_ae_iff.mpr Measure.measure_compl_support] with η hη
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; apply Real.exp_le_exp.mpr
    have h2_ge : (1 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num)
    refine (le_abs_self _).trans ?_
    rw [abs_div, abs_mul, abs_of_pos (Real.sqrt_pos.mpr two_pos)]
    calc |Δ| * |⟪x, η⟫_ℝ| / Real.sqrt 2
        ≤ |Δ| * |⟪x, η⟫_ℝ| / 1 := div_le_div_of_nonneg_left (by positivity) one_pos h2_ge
      _ ≤ |Δ| * (‖x‖ * max B 0) := by
          rw [div_one]; exact mul_le_mul_of_nonneg_left
            ((abs_real_inner_le_norm x η).trans (mul_le_mul_of_nonneg_left
              ((hB η hη).trans (le_max_left B 0)) (norm_nonneg x))) (abs_nonneg _)
      _ = |Δ| * ‖x‖ * max B 0 := by ring
  rw [Metric.tendsto_atTop]; intro ε hε
  set r : ℝ := (ε / 2) * Real.sqrt 2 / (‖x‖ + 1)
  have hr_pos : 0 < r := div_pos (mul_pos (half_pos hε) (Real.sqrt_pos.mpr two_pos))
    (by linarith [norm_nonneg x])
  have hball_ne : (ν : Measure R2) (Metric.ball η₀ r) ≠ 0 := fun h0 ↦
    Measure.support_subset_of_isClosed Metric.isOpen_ball.isClosed_compl
      (mem_ae_iff.mpr (by rwa [compl_compl])) hη₀_mem (Metric.mem_ball_self hr_pos)
  have hball_pos : 0 < (ν : Measure R2).real (Metric.ball η₀ r) :=
    ENNReal.toReal_pos hball_ne (measure_ne_top (ν : Measure R2) _)
  have hlog_zero : Filter.Tendsto
      (fun Δ : ℝ ↦ Δ⁻¹ * Real.log ((ν : Measure R2).real (Metric.ball η₀ r)))
      Filter.atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.mul_const (Real.log ((ν : Measure R2).real _))
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlog_zero) (ε / 2) (half_pos hε)
  refine ⟨max 1 N₁, fun Δ hΔ ↦ ?_⟩
  have hΔ_pos : 0 < Δ := zero_lt_one.trans_le ((le_max_left 1 N₁).trans hΔ)
  have hupper : coherentStateCorrelatorX ν Δ x ≤ Real.exp (Δ * M) := by
    rw [coherentStateCorrelatorX_def]
    refine (integral_mono_ae (hint Δ) (integrable_const (Real.exp (Δ * M))) ?_).trans_eq (by simp)
    filter_upwards [mem_ae_iff.mpr Measure.measure_compl_support] with η hη
    exact Real.exp_le_exp.mpr ((mul_div_assoc Δ _ _).symm ▸ mul_le_mul_of_nonneg_left
      (hinner_θ η ▸ hM_eq ▸ ProbabilityTheory.le_supportFunction hcpt.isBounded hη) hΔ_pos.le)
  have hlower : (ν : Measure R2).real (Metric.ball η₀ r) * Real.exp (Δ * (M - ε / 2)) ≤
      coherentStateCorrelatorX ν Δ x := by
    rw [coherentStateCorrelatorX_def]
    refine le_trans ?_ (setIntegral_le_integral (hint Δ)
      (Filter.Eventually.of_forall fun η ↦ (Real.exp_pos _).le) (s := Metric.ball η₀ r))
    rw [← show ∫ _ : R2 in Metric.ball η₀ r, Real.exp (Δ * (M - ε / 2)) ∂(ν : Measure R2) =
      (ν : Measure R2).real (Metric.ball η₀ r) * Real.exp (Δ * (M - ε / 2)) by simp [Measure.real]]
    refine setIntegral_mono_on (integrable_const _).integrableOn (hint Δ).integrableOn
      Metric.isOpen_ball.measurableSet fun η hη ↦ Real.exp_le_exp.mpr ?_
    rw [Metric.mem_ball, dist_eq_norm] at hη
    have hdiff : |⟪x, η⟫_ℝ / Real.sqrt 2 - M| ≤ ε / 2 := by
      rw [show M = ⟪x, η₀⟫_ℝ / Real.sqrt 2 by rw [← hinner_θ, hη₀_eq, hM_eq],
        ← sub_div, ← inner_sub_right, abs_div, abs_of_pos (Real.sqrt_pos.mpr two_pos)]
      calc |⟪x, η - η₀⟫_ℝ| / Real.sqrt 2
          ≤ ((‖x‖ + 1) * r) / Real.sqrt 2 := div_le_div_of_nonneg_right
              ((abs_real_inner_le_norm x _).trans (by nlinarith [hη.le, norm_nonneg x, hr_pos.le]))
              (Real.sqrt_nonneg 2)
        _ = ε / 2 := by
            dsimp only [r]
            have hne1 : ‖x‖ + 1 ≠ 0 := by linarith [norm_nonneg x]
            have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
            field_simp [hne1, hne2]
    exact (mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hdiff).1]) hΔ_pos.le).trans_eq
      (mul_div_assoc Δ _ _).symm
  have hcorr_pos : 0 < coherentStateCorrelatorX ν Δ x :=
    (mul_pos hball_pos (Real.exp_pos _)).trans_le hlower
  have hlog_up : Δ⁻¹ * Real.log (coherentStateCorrelatorX ν Δ x) ≤ M :=
    (mul_le_mul_of_nonneg_left (Real.log_le_log hcorr_pos hupper)
      (inv_nonneg.mpr hΔ_pos.le)).trans_eq (by rw [Real.log_exp, inv_mul_cancel_left₀ hΔ_pos.ne'])
  have hlog_low : M - ε / 2 + Δ⁻¹ * Real.log ((ν : Measure R2).real (Metric.ball η₀ r)) ≤
      Δ⁻¹ * Real.log (coherentStateCorrelatorX ν Δ x) := by
    calc M - ε / 2 + Δ⁻¹ * Real.log ((ν : Measure R2).real (Metric.ball η₀ r))
        = Δ⁻¹ * Real.log ((ν : Measure R2).real (Metric.ball η₀ r) *
            Real.exp (Δ * (M - ε / 2))) := by
          rw [Real.log_mul hball_pos.ne' (Real.exp_pos _).ne', Real.log_exp, mul_add,
            inv_mul_cancel_left₀ hΔ_pos.ne', add_comm]
      _ ≤ Δ⁻¹ * Real.log (coherentStateCorrelatorX ν Δ x) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (mul_pos hball_pos (Real.exp_pos _)) hlower)
            (inv_nonneg.mpr hΔ_pos.le)
  have hN := hN₁ Δ ((le_max_right 1 N₁).trans hΔ)
  rw [Real.dist_eq, sub_zero] at hN; rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(abs_lt.mp hN).1], by linarith⟩

/-- Heavy-limit coherent-state rate function $\lim_{\Delta \to \infty} \Delta^{-1}
\log \tilde{\mathcal{G}}_\Delta(\boldsymbol{x}) = \tilde{\lambda}_\nu(\boldsymbol{x})$ for any
classical measure $\nu$. -/
theorem IsClassicalMeasure.tendsto_coherentStateRateFn {ν : ProbabilityMeasure R2}
    (hν : IsClassicalMeasure ν) (x : R2) :
    Filter.Tendsto (fun Δ : ℝ ↦ Δ⁻¹ * Real.log (coherentStateCorrelatorX ν Δ x))
      Filter.atTop (𝓝 (coherentStateRateFn ν x)) :=
  tendsto_coherentStateRateFn_of_isCompact_support hν.isCompact_support x

/-- Monotonicity of coherent-state rate functions under convex-hull inclusion. -/
theorem coherentStateRateFn_mono_of_convexHull_subset {ν₁ ν₂ : ProbabilityMeasure R2}
    (hbdd₂ : Bornology.IsBounded (ν₂ : Measure R2).support)
    (hsub : convexHull ℝ (ν₁ : Measure R2).support ⊆ convexHull ℝ (ν₂ : Measure R2).support)
    (x : R2) : coherentStateRateFn ν₁ x ≤ coherentStateRateFn ν₂ x := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hbdd₂
  rw [coherentStateRateFn_eq_supportFunction_convexHull,
    coherentStateRateFn_eq_supportFunction_convexHull]
  exact ProbabilityTheory.supportFunction_mono hsub
    (Measure.nonempty_support (IsProbabilityMeasure.ne_zero (ν₁ : Measure R2))).convexHull
    (Metric.isBounded_closedBall.subset (convexHull_min hR (convex_closedBall 0 R))) _

/-- Monotonicity of coherent-state rate functions for classical measures under convex-hull
inclusion $\mathrm{conv}(\mathrm{supp}(\nu_1)) \subseteq \mathrm{conv}(\mathrm{supp}(\nu_2))$. -/
theorem IsClassicalMeasure.coherentStateRateFn_mono {ν₁ ν₂ : ProbabilityMeasure R2}
    (hν₂ : IsClassicalMeasure ν₂)
    (hsub : convexHull ℝ (ν₁ : Measure R2).support ⊆ convexHull ℝ (ν₂ : Measure R2).support)
    (x : R2) : coherentStateRateFn ν₁ x ≤ coherentStateRateFn ν₂ x :=
  coherentStateRateFn_mono_of_convexHull_subset hν₂.isCompact_support.isBounded hsub x

/-- Exact scale invariance $\tilde{\mathcal{G}}_\Delta(\Delta^{-\alpha} \tilde{\boldsymbol{x}}) =
\tilde{\mathcal{G}}_{\Delta^{1-\alpha}}(\tilde{\boldsymbol{x}})$ for $\Delta > 0$. -/
theorem coherentStateCorrelatorX_rescale (ν : ProbabilityMeasure R2) {Δ : ℝ} (hΔ : 0 < Δ)
    (α : ℝ) (x : R2) :
    coherentStateCorrelatorX ν Δ ((Δ ^ α)⁻¹ • x) =
      coherentStateCorrelatorX ν (Δ ^ (1 - α)) x := by
  rw [coherentStateCorrelatorX_def, coherentStateCorrelatorX_def]
  congr 1 with η; rw [inner_smul_left]; simp only [conj_trivial]
  rw [← mul_assoc, ← Real.rpow_neg hΔ.le]
  nth_rw 1 [← Real.rpow_one Δ]; rw [← Real.rpow_add hΔ, sub_eq_add_neg]

/-- The $\alpha$-local coherent-state rate function equals
$\tilde{\lambda}_\nu(\tilde{\boldsymbol{x}})$ for every compactly supported probability measure
$\nu$ and every $\alpha < 1$. -/
theorem tendsto_alphaLocal_coherentStateRateFn_of_isCompact_support {ν : ProbabilityMeasure R2}
    (hcpt : IsCompact (ν : Measure R2).support) {α : ℝ} (hα : α < 1) (x : R2) :
    Filter.Tendsto
      (fun Δ : ℝ ↦ (Δ ^ (1 - α))⁻¹ * Real.log (coherentStateCorrelatorX ν Δ ((Δ ^ α)⁻¹ • x)))
      Filter.atTop (𝓝 (coherentStateRateFn ν x)) := by
  refine ((tendsto_coherentStateRateFn_of_isCompact_support hcpt x).comp
    (tendsto_rpow_atTop (sub_pos.mpr hα))).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with Δ hΔ
  dsimp only [Function.comp_apply]; rw [coherentStateCorrelatorX_rescale ν hΔ α x]

/-- The $\alpha$-local coherent-state rate function equals
$\tilde{\lambda}_\nu(\tilde{\boldsymbol{x}})$ for every classical measure $\nu$ and $\alpha < 1$. -/
theorem IsClassicalMeasure.tendsto_alphaLocal_coherentStateRateFn {ν : ProbabilityMeasure R2}
    (hν : IsClassicalMeasure ν) {α : ℝ} (hα : α < 1) (x : R2) :
    Filter.Tendsto
      (fun Δ : ℝ ↦ (Δ ^ (1 - α))⁻¹ * Real.log (coherentStateCorrelatorX ν Δ ((Δ ^ α)⁻¹ • x)))
      Filter.atTop (𝓝 (coherentStateRateFn ν x)) :=
  tendsto_alphaLocal_coherentStateRateFn_of_isCompact_support hν.isCompact_support hα x

end Papers.arxiv_2603_28853
