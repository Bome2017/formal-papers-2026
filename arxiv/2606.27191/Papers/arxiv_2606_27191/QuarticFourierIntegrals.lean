module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Terence L. J. Harris, Pertti Mattila, "On
   the parabolic Hausdorff dimension of orthogonal projections", arXiv:2606.27191,
   https://arxiv.org/abs/2606.27191. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2606_27191.ParabolicPotentials

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Gamma Subordination and Distributional Fourier Identity for the Quartic Kernel

Foundational harmonic analysis of the anisotropic quartic homogeneous kernel
$f_{n, s}(x, t) = (\|x\|^4 + t^2)^{-s/4}$ on $\mathbb{R}^n \times \mathbb{R}$ for $n \ge 1$ and
$0 < s < n + 2$ under standard Lean axioms: the Schwartz heat-quartic profile
$e^{-\|x\|^4 - t^2}$ and its real cosine Fourier transform `realFourierH1`, definition of
`quarticFourierKernel` via Gamma subordination, local integrability of $f_{n, s}$, and the
Schwartz distributional Fourier transform identity $\int f_{n, s} (\mathcal{F}f) =
\int \widehat{f_{n, s}} f$.

## Main declarations

- `Papers.arxiv_2606_27191.realFourierH1`, `Papers.arxiv_2606_27191.quarticFourierKernel`
- `Papers.arxiv_2606_27191.realFourierH1Schwartz`, `Papers.arxiv_2606_27191.anisoScaleCLM`
- `Papers.arxiv_2606_27191.locallyIntegrable_quarticKernel`,
  `Papers.arxiv_2606_27191.integral_quarticKernel_mul_fourier`

## Source correspondence

- `main.tex` (`arXiv:2606.27191`): Section 6, Remark 6.1
  (`\label{gressmanstein}`, `lines 797–803`) and `lines 648–650`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2606_27191

open Complex Filter Function MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal FourierTransform InnerProductSpace NNReal SchwartzMap

/-! ### 1. Subordinated Heat-Quartic Schwartz Profile and `quarticFourierKernel` -/

section Defs

/-- Real cosine Fourier transform of the heat-quartic profile
$H_{n, 1}(x, t) = e^{-\|x\|^4 - t^2}$ on $\mathbb{R}^n \times \mathbb{R}$. -/
def realFourierH1 {n : ℕ} (ζ : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin n) × ℝ,
    Real.cos (2 * Real.pi * (⟪z.1, ζ.1⟫_ℝ + z.2 * ζ.2)) * Real.exp (-‖z.1‖ ^ 4 - z.2 ^ 2)

/-- Unfolding identity for `realFourierH1`. -/
theorem realFourierH1_def {n : ℕ} (ζ : EuclideanSpace ℝ (Fin n) × ℝ) :
    realFourierH1 ζ = ∫ z : EuclideanSpace ℝ (Fin n) × ℝ,
      Real.cos (2 * Real.pi * (⟪z.1, ζ.1⟫_ℝ + z.2 * ζ.2)) *
        Real.exp (-‖z.1‖ ^ 4 - z.2 ^ 2) := by rfl

/-- Evaluation of `realFourierH1` on a frequency pair `(ξ, τ)`. -/
@[simp, grind =]
theorem realFourierH1_apply {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    realFourierH1 (ξ, τ) = ∫ z : EuclideanSpace ℝ (Fin n) × ℝ,
      Real.cos (2 * Real.pi * (⟪z.1, ξ⟫_ℝ + z.2 * τ)) * Real.exp (-‖z.1‖ ^ 4 - z.2 ^ 2) := by rfl

/-- Real-valued Fourier kernel $\widehat{f_{n, s}}(\xi, \tau)$ of the anisotropic quartic
homogeneous potential $f_{n, s}(x, t) = (\|x\|^4 + t^2)^{-s/4}$, defined via Gamma subordination
over $\mu \in (0, \infty)$. -/
def quarticFourierKernel {n : ℕ} (s : ℝ) (ζ : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  (4 / Real.Gamma (s / 4)) *
    ∫ μ in Ioi (0 : ℝ), μ ^ ((n : ℝ) + 1 - s) * realFourierH1 (μ • ζ.1, μ ^ 2 * ζ.2)

/-- Unfolding identity for `quarticFourierKernel`. -/
theorem quarticFourierKernel_def {n : ℕ} (s : ℝ) (ζ : EuclideanSpace ℝ (Fin n) × ℝ) :
    quarticFourierKernel s ζ = (4 / Real.Gamma (s / 4)) *
      ∫ μ in Ioi (0 : ℝ), μ ^ ((n : ℝ) + 1 - s) * realFourierH1 (μ • ζ.1, μ ^ 2 * ζ.2) := by rfl

/-- Evaluation of `quarticFourierKernel` on a frequency pair `(ξ, τ)`. -/
@[simp, grind =]
theorem quarticFourierKernel_apply {n : ℕ} (s : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    quarticFourierKernel s (ξ, τ) = (4 / Real.Gamma (s / 4)) *
      ∫ μ in Ioi (0 : ℝ), μ ^ ((n : ℝ) + 1 - s) * realFourierH1 (μ • ξ, μ ^ 2 * τ) := by rfl

private abbrev SpaceTimeL2 (n : ℕ) := WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)

private lemma norm_sq_spaceTimeL2 {n : ℕ} (z : SpaceTimeL2 n) :
    ‖z‖ ^ 2 = ‖z.ofLp.1‖ ^ 2 + z.ofLp.2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, real_inner_self_eq_norm_sq,
    RCLike.inner_apply, conj_trivial]; ring

private lemma quartic_exp_le_gaussian {n : ℕ} (z : SpaceTimeL2 n) :
    Real.exp (-‖z.ofLp.1‖ ^ 4 - z.ofLp.2 ^ 2) ≤ Real.exp 1 * Real.exp (-(1 : ℝ) * ‖z‖ ^ 2) := by
  rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; rw [norm_sq_spaceTimeL2]
  nlinarith [sq_nonneg (‖z.ofLp.1‖ ^ 2 - 1 / 2)]

private lemma hasTemperateGrowth_quarticPhase (n : ℕ) :
    (fun z : SpaceTimeL2 n ↦ -((‖z.ofLp.1‖ ^ 4 + z.ofLp.2 ^ 2 : ℝ) : ℂ)).HasTemperateGrowth := by
  let p₁ := WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ
  let p₂ := WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ
  have hf_real : (fun z : SpaceTimeL2 n ↦ ‖z.ofLp.1‖ ^ 4 + z.ofLp.2 ^ 2).HasTemperateGrowth := by
    rw [show (fun z : SpaceTimeL2 n ↦ ‖z.ofLp.1‖ ^ 4 + z.ofLp.2 ^ 2) =
      fun z ↦ (‖p₁ z‖ ^ 2) ^ 2 + (p₂ z) ^ 2 by
        ext z; change ‖z.ofLp.1‖ ^ 4 + z.ofLp.2 ^ 2 = (‖z.ofLp.1‖ ^ 2) ^ 2 + z.ofLp.2 ^ 2; ring]
    exact (((hasTemperateGrowth_norm_sq _).comp p₁.hasTemperateGrowth).pow 2).add
      (p₂.hasTemperateGrowth.pow 2)
  exact (Complex.hasTemperateGrowth_ofReal.comp hf_real).neg

private def quarticHeatSchwartz (n : ℕ) : 𝓢(SpaceTimeL2 n, ℂ) where
  toFun z := cexp (-((‖z.ofLp.1‖ ^ 4 + z.ofLp.2 ^ 2 : ℝ) : ℂ))
  smooth' := contDiff_exp.comp (hasTemperateGrowth_quarticPhase n).1
  decay' k m := by
    set f : SpaceTimeL2 n → ℂ := fun z ↦ -((‖z.ofLp.1‖ ^ 4 + z.ofLp.2 ^ 2 : ℝ) : ℂ)
    have hf := hasTemperateGrowth_quarticPhase n
    obtain ⟨k₁, C₁, _, h₁⟩ := hf.norm_iteratedFDeriv_le_uniform m
    set M := k + k₁ * m; have hb1 : 0 < (1 : ℂ).re := by simp
    refine ⟨(Nat.factorial m : ℝ) * (1 + C₁) ^ m * Real.exp 1 *
      ((Nat.factorial M : ℝ) / ((1 : ℂ).re / 2) ^ M * Real.exp (1 : ℂ).re), fun z ↦ ?_⟩
    have hfz : ‖cexp (f z)‖ ≤ Real.exp 1 * Real.exp (-(1 : ℂ).re * ‖z‖ ^ 2) := by
      rw [Complex.norm_exp, show (f z).re = -‖z.ofLp.1‖ ^ 4 - z.ofLp.2 ^ 2 by dsimp [f]; ring]
      simpa using quartic_exp_le_gaussian z
    have h1z : 0 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    have hD : ∀ i, 1 ≤ i → i ≤ m →
        ‖iteratedFDeriv ℝ i f z‖ ≤ ((1 + C₁) * (1 + ‖z‖) ^ k₁) ^ i := fun i _ him ↦
      (h₁ i him z).trans <| (mul_le_mul_of_nonneg_right (by linarith)
        (pow_nonneg h1z k₁)).trans <| le_self_pow₀ (one_le_mul_of_one_le_of_one_le
          (by linarith) (one_le_pow₀ (by linarith [norm_nonneg z]))) (by omega)
    have hstep : ‖iteratedFDeriv ℝ m (fun z ↦ cexp (f z)) z‖ ≤ (Nat.factorial m : ℝ) *
        (Real.exp 1 * Real.exp (-(1 : ℂ).re * ‖z‖ ^ 2)) * ((1 + C₁) * (1 + ‖z‖) ^ k₁) ^ m :=
      (norm_iteratedFDeriv_comp_le contDiff_exp hf.1 (mod_cast le_top) z
        (fun i _ ↦ (TauCeti.norm_iteratedFDeriv_real_cexp i (f z)).le) hD).trans (by gcongr)
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) (by linarith : ‖z‖ ≤ 1 + ‖z‖) k) hstep
      (norm_nonneg _) (pow_nonneg h1z k)).trans ?_
    rw [show (1 + ‖z‖) ^ k * ((Nat.factorial m : ℝ) *
        (Real.exp 1 * Real.exp (-(1 : ℂ).re * ‖z‖ ^ 2)) * ((1 + C₁) * (1 + ‖z‖) ^ k₁) ^ m) =
        (Nat.factorial m : ℝ) * (1 + C₁) ^ m * Real.exp 1 *
          ((1 + ‖z‖) ^ M * Real.exp (-(1 : ℂ).re * ‖z‖ ^ 2)) by
      simp only [M, mul_pow, ← pow_mul, pow_add]; ring]
    exact mul_le_mul_of_nonneg_left
      (TauCeti.one_add_pow_mul_exp_neg_mul_sq_le hb1 M) (by positivity)

private lemma quarticHeatSchwartz_apply {n : ℕ} (z : SpaceTimeL2 n) :
    quarticHeatSchwartz n z = (Real.exp (-‖z.ofLp.1‖ ^ 4 - z.ofLp.2 ^ 2) : ℂ) := by
  change cexp (-((‖z.ofLp.1‖ ^ 4 + z.ofLp.2 ^ 2 : ℝ) : ℂ)) = _
  rw [← ofReal_neg, ← ofReal_exp]; congr 2; ring

/-- Integrability of the heat-quartic profile $e^{-\|x\|^4 - t^2}$ on $\mathbb{R}^n \times
\mathbb{R}$. -/
theorem integrable_quarticHeat_prod (n : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
      Real.exp (-‖z.1‖ ^ 4 - z.2 ^ 2)) volume := by
  have hmp := WithLp.volume_preserving_toLp (U := EuclideanSpace ℝ (Fin n)) (V := ℝ)
  refine ((hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 _).measurableEmbedding).mpr
    (quarticHeatSchwartz n).integrable.norm).congr (ae_of_all _ fun z ↦ ?_)
  simp only [Function.comp_apply, quarticHeatSchwartz_apply, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- Real part of `cexp (Complex.ofReal θ * I) * (r : ℂ)` is `Real.cos θ * r`. -/
theorem re_cexp_mul_I_mul_ofReal (θ r : ℝ) :
    (cexp (Complex.ofReal θ * I) * (r : ℂ)).re = Real.cos θ * r := by
  rw [Complex.exp_mul_I, add_mul, ← ofReal_cos, ← ofReal_sin]
  simp only [add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, I_re, I_im,
    mul_one, zero_mul, add_zero]

private lemma fourier_quarticHeatSchwartz_eq {n : ℕ} (ζ : SpaceTimeL2 n) :
    𝓕 (quarticHeatSchwartz n) ζ = (realFourierH1 ζ.ofLp : ℂ) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  have hmp := WithLp.volume_preserving_symm_measurableEquiv_toLp_prod
    (U := EuclideanSpace ℝ (Fin n)) (V := ℝ)
  set g : EuclideanSpace ℝ (Fin n) × ℝ → ℂ := fun z ↦
    cexp (↑(-2 * Real.pi * (⟪z.1, ζ.ofLp.1⟫_ℝ + z.2 * ζ.ofLp.2)) * I) *
      (Real.exp (-‖z.1‖ ^ 4 - z.2 ^ 2) : ℂ)
  have heq : (∫ v : SpaceTimeL2 n,
      cexp (↑(-2 * Real.pi * ⟪v, ζ⟫_ℝ) * I) • quarticHeatSchwartz n v) = ∫ z, g z := by
    rw [← hmp.integral_comp (MeasurableEquiv.toLp 2 _).symm.measurableEmbedding]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    change cexp (↑(-2 * Real.pi * ⟪v, ζ⟫_ℝ) * I) * quarticHeatSchwartz n v = g v.ofLp
    dsimp only [g]
    rw [quarticHeatSchwartz_apply, WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial]
    congr 2; congr 1; apply congrArg Complex.ofReal; ring
  have hg_int : Integrable g volume := (integrable_quarticHeat_prod n).mono'
    (by dsimp [g]; fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun z ↦ by
      dsimp [g]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])
  rw [heq]; apply Complex.ext
  · change RCLike.re (∫ z, g z) = RCLike.re (realFourierH1 ζ.ofLp : ℂ)
    rw [← integral_re hg_int, RCLike.re_to_complex, ofReal_re, realFourierH1_def]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only [g]
    rw [RCLike.re_to_complex, re_cexp_mul_I_mul_ofReal, ← Real.cos_neg]; congr 2; ring
  · change RCLike.im (∫ z, g z) = RCLike.im (realFourierH1 ζ.ofLp : ℂ)
    rw [← integral_im hg_int, RCLike.im_to_complex, ofReal_im]
    set h_odd : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun z ↦
      Real.sin (-2 * Real.pi * (⟪z.1, ζ.ofLp.1⟫_ℝ + z.2 * ζ.ofLp.2)) *
        Real.exp (-‖z.1‖ ^ 4 - z.2 ^ 2)
    have hg_im : ∀ z, RCLike.im (g z) = h_odd z := fun z ↦ by
      dsimp only [g, h_odd]
      rw [RCLike.im_to_complex, Complex.exp_mul_I, add_mul, ← ofReal_cos, ← ofReal_sin]
      simp only [add_im, mul_im, ofReal_re, ofReal_im, mul_zero, add_zero, I_re, I_im,
        mul_one, zero_mul, zero_add]
    simp_rw [hg_im]
    let negEquiv := Homeomorph.prodCongr (Homeomorph.neg (EuclideanSpace ℝ (Fin n)))
      (Homeomorph.neg ℝ)
    have hmp_neg : MeasurePreserving negEquiv volume volume :=
      (Measure.measurePreserving_neg volume).prod (Measure.measurePreserving_neg volume)
    have hanti : ∀ z, h_odd (negEquiv z) = -h_odd z := fun z ↦ by
      change Real.sin (-2 * Real.pi * (⟪-z.1, ζ.ofLp.1⟫_ℝ + -z.2 * ζ.ofLp.2)) *
          Real.exp (-‖-z.1‖ ^ 4 - (-z.2) ^ 2) = -h_odd z
      dsimp only [h_odd]
      rw [inner_neg_left, norm_neg, even_two.neg_pow, ← neg_mul, ← Real.sin_neg]; congr 2; ring
    have hsum : ∫ z, h_odd z = -(∫ z, h_odd z) :=
      (hmp_neg.integral_comp negEquiv.measurableEmbedding h_odd).symm.trans
        ((integral_congr_ae (ae_of_all _ hanti)).trans (integral_neg h_odd))
    linarith

/-- Schwartz-space realization of `realFourierH1` on $\mathbb{R}^n \times \mathbb{R}$. -/
def realFourierH1Schwartz (n : ℕ) : 𝓢(EuclideanSpace ℝ (Fin n) × ℝ, ℝ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).symm
    (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.reCLM (𝓕 (quarticHeatSchwartz n)))

/-- Pointwise evaluation of `realFourierH1Schwartz` coincides with `realFourierH1`. -/
theorem realFourierH1Schwartz_apply {n : ℕ} (ζ : EuclideanSpace ℝ (Fin n) × ℝ) :
    realFourierH1Schwartz n ζ = realFourierH1 ζ := by
  change Complex.re (𝓕 (quarticHeatSchwartz n) (WithLp.toLp 2 ζ)) = realFourierH1 ζ
  rw [fourier_quarticHeatSchwartz_eq]; simp

/-- Coercion of `realFourierH1Schwartz n` to a function equals `realFourierH1`. -/
theorem coe_realFourierH1Schwartz (n : ℕ) :
    (realFourierH1Schwartz n : (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ) = realFourierH1 :=
  funext realFourierH1Schwartz_apply

end Defs

/-! ### 2. Gamma Subordination, Local Integrability, and Distributional Fourier Identity -/

section DistributionalFourier

/-- Anisotropic parabolic dilation $(x, t) \mapsto (\mu x, \mu^2 t)$ as a continuous linear map
on $\mathbb{R}^n \times \mathbb{R}$. -/
def anisoScaleCLM (n : ℕ) (μ : ℝ) :
    (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ) :=
  (μ • ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).prod
    ((μ ^ 2) • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ)

/-- Unfolding identity for `anisoScaleCLM`. -/
theorem anisoScaleCLM_def (n : ℕ) (μ : ℝ) :
    anisoScaleCLM n μ = (μ • ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).prod
      ((μ ^ 2) • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ) := by rfl

/-- Evaluation of `anisoScaleCLM` on `(x, t)`. -/
@[simp]
theorem anisoScaleCLM_apply {n : ℕ} (μ : ℝ) (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    anisoScaleCLM n μ z = (μ • z.1, μ ^ 2 * z.2) := by rfl

private def anisoScaleCLE (n : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    (EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse (anisoScaleCLM n μ) (anisoScaleCLM n μ⁻¹)
    (fun z ↦ by
      have hμ0 := hμ.ne'
      ext <;> [simp [inv_smul_smul₀ hμ0]; (simp [anisoScaleCLM_apply]; field_simp)])
    (fun z ↦ by
      have hμ0 := hμ.ne'
      ext <;> [simp [smul_inv_smul₀ hμ0]; (simp [anisoScaleCLM_apply]; field_simp)])

@[simp]
private lemma anisoScaleCLE_apply {n : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    anisoScaleCLE n hμ z = (μ • z.1, μ ^ 2 * z.2) := rfl

private lemma lintegral_comp_anisoScale {n : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g (anisoScaleCLE n hμ z) ∂volume =
      ENNReal.ofReal ((μ ^ (n + 2))⁻¹) * ∫⁻ z, g z ∂volume := by
  have hmeas := hg.comp (anisoScaleCLE n hμ).continuous.measurable
  change ∫⁻ z, g (anisoScaleCLE n hμ z) ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).prod
    (volume : Measure ℝ)) = _
  rw [lintegral_prod (fun z ↦ g (anisoScaleCLE n hμ z)) hmeas.aemeasurable]
  simp_rw [anisoScaleCLE_apply]
  have h1 : ∀ x : EuclideanSpace ℝ (Fin n),
      (∫⁻ t : ℝ, g (μ • x, μ ^ 2 * t)) = ENNReal.ofReal ((μ ^ 2)⁻¹) * ∫⁻ t : ℝ, g (μ • x, t) :=
    fun x ↦ by
      simpa [finrank_self, abs_of_pos (inv_pos.mpr (pow_pos hμ 2))] using
        Measure.lintegral_comp_smul (μ := (volume : Measure ℝ)) (fun t : ℝ ↦ g (μ • x, t))
          (r := μ ^ 2) (pow_ne_zero 2 hμ.ne')
  simp_rw [h1]
  have hgm : Measurable fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ g (μ • p.1, p.2) :=
    hg.comp (((measurable_const_smul μ).comp measurable_fst).prodMk measurable_snd)
  rw [lintegral_const_mul _ hgm.lintegral_prod_right']
  have h2 := Measure.lintegral_comp_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (fun x : EuclideanSpace ℝ (Fin n) ↦ ∫⁻ t : ℝ, g (x, t)) (r := μ) hμ.ne'
  rw [finrank_euclideanSpace, Fintype.card_fin, abs_of_pos (inv_pos.mpr (pow_pos hμ n))] at h2
  rw [h2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; · congr 1; rw [← mul_inv, mul_comm (μ ^ 2), ← pow_add]
  · exact (lintegral_prod _ hg.aemeasurable).symm

private lemma map_anisoScaleCLE_volume {n : ℕ} {μ : ℝ} (hμ : 0 < μ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n) × ℝ)).map (anisoScaleCLE n hμ) =
      ENNReal.ofReal ((μ ^ (n + 2))⁻¹) • volume := by
  ext s hs
  rw [Measure.map_apply (anisoScaleCLE n hμ).continuous.measurable hs, smul_apply, smul_eq_mul,
    ← lintegral_indicator_one hs, ← lintegral_comp_anisoScale hμ (measurable_one.indicator hs)]
  exact (lintegral_indicator_one (hs.preimage (anisoScaleCLE n hμ).continuous.measurable)).symm

private lemma integrable_comp_anisoScale {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {μ : ℝ} (hμ : 0 < μ) {g : EuclideanSpace ℝ (Fin n) × ℝ → E} (hg : Integrable g volume) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ g (μ • z.1, μ ^ 2 * z.2)) volume := by
  have hg_smul : Integrable g ((volume : Measure (EuclideanSpace ℝ (Fin n) × ℝ)).map
      (anisoScaleCLE n hμ)) := by
    rw [map_anisoScaleCLE_volume hμ]; exact hg.smul_measure ENNReal.ofReal_ne_top
  exact (integrable_map_measure hg_smul.1
    (anisoScaleCLE n hμ).continuous.measurable.aemeasurable).mp hg_smul

private lemma integral_comp_anisoScale {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : ℝ} (hμ : 0 < μ) {g : EuclideanSpace ℝ (Fin n) × ℝ → E}
    (hg : AEStronglyMeasurable g volume) :
    ∫ z : EuclideanSpace ℝ (Fin n) × ℝ, g (μ • z.1, μ ^ 2 * z.2) =
      (μ ^ (n + 2))⁻¹ • ∫ z : EuclideanSpace ℝ (Fin n) × ℝ, g z := by
  change ∫ z, g (anisoScaleCLE n hμ z) = _
  rw [← integral_map (anisoScaleCLE n hμ).continuous.measurable.aemeasurable
    (hg.mono_ac (by rw [map_anisoScaleCLE_volume hμ]; exact Measure.smul_absolutelyContinuous)),
    map_anisoScaleCLE_volume hμ, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]

/-- Positivity of the anisotropic quartic norm $\|x\|^4 + t^2$ away from $(0, 0)$. -/
theorem quartic_pos_of_ne_zero {n : ℕ} {z : EuclideanSpace ℝ (Fin n) × ℝ} (hz : z ≠ 0) :
    0 < ‖z.1‖ ^ 4 + z.2 ^ 2 := by
  by_contra hle; push Not at hle
  have h1 : ‖z.1‖ ^ 4 = 0 := by nlinarith [pow_nonneg (norm_nonneg z.1) 4, sq_nonneg z.2]
  have h2 : z.2 ^ 2 = 0 := by nlinarith [pow_nonneg (norm_nonneg z.1) 4, sq_nonneg z.2]
  exact hz (Prod.ext (norm_eq_zero.mp ((pow_eq_zero_iff (by norm_num)).mp h1))
    (sq_eq_zero_iff.mp h2))

private lemma quarticKernel_eq_subordinated_integral {n : ℕ} {s : ℝ} (hs0 : 0 < s)
    {z : EuclideanSpace ℝ (Fin n) × ℝ} (hz : z ≠ 0) :
    quarticKernel s z = (4 / Real.Gamma (s / 4)) * ∫ μ in Ioi (0 : ℝ),
      μ ^ (-s - 1) * Real.exp (-‖μ⁻¹ • z.1‖ ^ 4 - (μ⁻¹ ^ 2 * z.2) ^ 2) := by
  have hQ : 0 < ‖z.1‖ ^ 4 + z.2 ^ 2 := quartic_pos_of_ne_zero hz
  have hsub := MeasureTheory.integral_comp_rpow_Ioi
    (fun t : ℝ ↦ t ^ (s / 4 - 1) * Real.exp (-((‖z.1‖ ^ 4 + z.2 ^ 2) * t)))
    (p := (-4 : ℝ)) (by norm_num)
  have hGamma := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := s / 4) (r := ‖z.1‖ ^ 4 + z.2 ^ 2)
    (by positivity) hQ
  have hrpow : (1 / (‖z.1‖ ^ 4 + z.2 ^ 2)) ^ (s / 4) = quarticKernel s z := by
    rw [quarticKernel_def, one_div, Real.inv_rpow hQ.le, ← Real.rpow_neg hQ.le]; congr 1; ring
  have hsub' : (∫ μ in Ioi (0 : ℝ),
      4 * (μ ^ (-s - 1) * Real.exp (-‖μ⁻¹ • z.1‖ ^ 4 - (μ⁻¹ ^ 2 * z.2) ^ 2))) =
      quarticKernel s z * Real.Gamma (s / 4) := by
    rw [← hrpow, ← hGamma, ← hsub]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ ↦ ?_; rw [mem_Ioi] at hμ
    simp only [smul_eq_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    rw [show (μ ^ (-4 : ℝ)) ^ (s / 4 - 1) = μ ^ (4 - s) by
        rw [← Real.rpow_mul hμ.le]; congr 1; ring,
      show -((‖z.1‖ ^ 4 + z.2 ^ 2) * μ ^ (-4 : ℝ)) = -‖μ⁻¹ • z.1‖ ^ 4 - (μ⁻¹ ^ 2 * z.2) ^ 2 by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμ), mul_pow, mul_pow,
          show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hμ.le, Real.rpow_natCast]
        have := hμ.ne'; field_simp; ring,
      ← show μ ^ ((-4 : ℝ) - 1) * μ ^ (4 - s) = μ ^ (-s - 1) by
        rw [← Real.rpow_add hμ]; congr 1; ring]; ring
  rw [integral_const_mul] at hsub'
  have hG0 : Real.Gamma (s / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [div_mul_eq_mul_div, hsub', mul_div_cancel_right₀ _ hG0]

private lemma integrableOn_Ioc_rpow_of_gt {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun μ : ℝ ↦ μ ^ p) (Ioc 0 1) volume := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact intervalIntegral.intervalIntegrable_rpow' hp

/-- Integrability on $(0, \infty)$ of a nonnegative measurable function dominated by
$C_1 \mu^p$ on $(0, 1]$ ($p > -1$) and $C_2 \mu^q$ on $(1, \infty)$ ($q < -1$). -/
theorem integrableOn_Ioi_rpow_split {p q : ℝ} (hp : -1 < p) (hq : q < -1)
    (g : ℝ → ℝ) (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hg_nn : ∀ μ > 0, 0 ≤ g μ) (C₁ C₂ : ℝ)
    (h1 : ∀ μ ∈ Ioc (0 : ℝ) 1, g μ ≤ C₁ * μ ^ p)
    (h2 : ∀ μ ∈ Ioi (1 : ℝ), g μ ≤ C₂ * μ ^ q) :
    IntegrableOn g (Ioi 0) volume := by
  rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
  refine IntegrableOn.union ?_ ?_
  · refine ((integrableOn_Ioc_rpow_of_gt hp).const_mul C₁).mono'
      (hg_meas.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with μ hμ
    rw [Real.norm_of_nonneg (hg_nn μ hμ.1)]; exact h1 μ hμ
  · refine ((integrableOn_Ioi_rpow_of_lt hq zero_lt_one).const_mul C₂).mono'
      (hg_meas.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with μ hμ
    rw [Real.norm_of_nonneg (hg_nn μ (zero_lt_one.trans hμ))]; exact h2 μ hμ

private lemma lintegral_anisoSubordinated_lt_top {n : ℕ} {p q : ℝ} (hp : -1 < p) (hq : q < -1)
    (hpq : p - q = (n : ℝ) + 2) {H ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hH_meas : Measurable H) (hH_nn : ∀ w, 0 ≤ H w) (hH_int : Integrable H volume)
    {M_H : ℝ} (hMH : 0 ≤ M_H) (hH_bdd : ∀ w, H w ≤ M_H)
    (hψ_meas : Measurable ψ) (hψ_nn : ∀ z, 0 ≤ ψ z) (hψ_int : Integrable ψ volume)
    {M_ψ : ℝ} (hMψ : 0 ≤ M_ψ) (hψ_bdd : ∀ z, ψ z ≤ M_ψ) :
    (∫⁻ μ in Ioi (0 : ℝ), ∫⁻ z : EuclideanSpace ℝ (Fin n) × ℝ,
      ENNReal.ofReal (μ ^ q * H (μ⁻¹ • z.1, μ⁻¹ ^ 2 * z.2) * ψ z) ∂volume) < ⊤ := by
  set I_H : ℝ := ∫ w, H w; set I_ψ : ℝ := ∫ z, ψ z
  have hIH_nn : 0 ≤ I_H := integral_nonneg hH_nn; have hIψ_nn : 0 ≤ I_ψ := integral_nonneg hψ_nn
  set B : ℝ → ℝ := fun μ ↦ if μ ≤ 1 then M_ψ * I_H * μ ^ p else M_H * I_ψ * μ ^ q
  have hB_meas : Measurable B := Measurable.ite measurableSet_Iic
    (measurable_const.mul (measurable_id.pow_const p))
    (measurable_const.mul (measurable_id.pow_const q))
  have hB_int := integrableOn_Ioi_rpow_split hp hq B hB_meas.aestronglyMeasurable
    (fun μ _ ↦ by dsimp [B]; split_ifs <;> positivity) (M_ψ * I_H) (M_H * I_ψ)
    (fun μ hμ ↦ by dsimp only [B]; simp [hμ.2])
    (fun μ hμ ↦ by dsimp only [B]; simp [not_le.mpr hμ])
  refine lt_of_le_of_lt ?_ ((lintegral_ofReal_le_lintegral_eNorm B).trans_lt hB_int.2)
  refine setLIntegral_mono (Measurable.ennreal_ofReal hB_meas) fun μ hμ ↦ ?_
  rw [mem_Ioi] at hμ
  have hinner_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
      μ ^ q * H (μ⁻¹ • z.1, μ⁻¹ ^ 2 * z.2) * ψ z) volume := by
    refine (hψ_int.const_mul (μ ^ q * M_H)).mono' ((measurable_const.mul (hH_meas.comp
      (((measurable_const_smul _).comp measurable_fst).prodMk
        (measurable_const.mul measurable_snd)))).mul hψ_meas).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hμ.le _) (hH_nn _))
      (hψ_nn z))]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hH_bdd _) (Real.rpow_nonneg hμ.le _)) (hψ_nn z)
  rw [← ofReal_integral_eq_lintegral_ofReal hinner_int
    (ae_of_all _ fun z ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg hμ.le _) (hH_nn _)) (hψ_nn z))]
  apply ENNReal.ofReal_le_ofReal; dsimp [B]; split_ifs with hle
  · have hstep := integral_mono hinner_int
      ((integrable_comp_anisoScale (inv_pos.mpr hμ) hH_int).const_mul (μ ^ q * M_ψ)) fun z ↦ by
      have := mul_le_mul_of_nonneg_left (hψ_bdd z)
        (mul_nonneg (Real.rpow_nonneg hμ.le q) (hH_nn (μ⁻¹ • z.1, μ⁻¹ ^ 2 * z.2)))
      linarith
    rw [integral_const_mul, integral_comp_anisoScale (inv_pos.mpr hμ) hH_int.1,
      smul_eq_mul] at hstep
    have hpow : μ ^ q * ((μ⁻¹) ^ (n + 2))⁻¹ = μ ^ p := by
      rw [inv_pow, inv_inv, ← Real.rpow_natCast, ← Real.rpow_add hμ]; congr 1; push_cast; linarith
    exact hstep.trans_eq (by rw [show μ ^ q * M_ψ * (((μ⁻¹) ^ (n + 2))⁻¹ * I_H) =
      M_ψ * I_H * (μ ^ q * ((μ⁻¹) ^ (n + 2))⁻¹) by ring, hpow])
  · have hstep := integral_mono hinner_int (hψ_int.const_mul (μ ^ q * M_H)) fun z ↦
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hH_bdd _) (Real.rpow_nonneg hμ.le _))
        (hψ_nn z)
    rw [integral_const_mul] at hstep; exact hstep.trans_eq (by ring)

private lemma ae_ne_zero_spaceTimeProd (n : ℕ) :
    ∀ᵐ z : EuclideanSpace ℝ (Fin n) × ℝ ∂volume, z ≠ 0 := by
  rw [ae_iff]
  have : {z : EuclideanSpace ℝ (Fin n) × ℝ | ¬z ≠ 0} =
      ({0} : Set (EuclideanSpace ℝ (Fin n))) ×ˢ ({0} : Set ℝ) := by ext z; simp [Prod.ext_iff]
  change ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod (volume : Measure ℝ)) _ = 0
  rw [this, Measure.prod_prod, Real.volume_singleton, mul_zero]

private lemma measurable_subord_profile (n : ℕ) (s : ℝ) :
    Measurable fun p : ℝ × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
      p.1 ^ (-s - 1) * Real.exp (-‖p.1⁻¹ • p.2.1‖ ^ 4 - (p.1⁻¹ ^ 2 * p.2.2) ^ 2) :=
  (measurable_fst.pow_const _).mul <| Real.measurable_exp.comp <|
    (((measurable_norm.comp (measurable_fst.inv.smul
      (measurable_fst.comp measurable_snd))).pow_const 4).neg).sub
      (((measurable_fst.inv.pow_const 2).mul (measurable_snd.comp measurable_snd)).pow_const 2)

/-- Integrability of $f_{n, s}(z)\,\psi(z)$ against Lebesgue measure on $\mathbb{R}^n \times
\mathbb{R}$ when $0 < s < n + 2$ and $\psi \ge 0$ is measurable, bounded, and integrable. -/
theorem integrable_quarticKernel_mul_of_bdd_integrable {n : ℕ} {s : ℝ}
    (hs0 : 0 < s) (hsn : s < (n : ℝ) + 2) {ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hψ_meas : Measurable ψ) (hψ_nn : ∀ z, 0 ≤ ψ z) (hψ_int : Integrable ψ volume)
    {M : ℝ} (hM0 : 0 ≤ M) (hψ_bdd : ∀ z, ψ z ≤ M) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ quarticKernel s z * ψ z) volume := by
  have hfin := lintegral_anisoSubordinated_lt_top (p := (n : ℝ) + 1 - s) (q := -s - 1)
    (by linarith) (by linarith) (by ring) (by fun_prop : Continuous _).measurable
    (fun _ ↦ (Real.exp_pos _).le) (integrable_quarticHeat_prod n) zero_le_one
    (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ Real.exp_le_one_iff.mpr
      (by nlinarith [pow_nonneg (norm_nonneg w.1) 4, sq_nonneg w.2]))
    hψ_meas hψ_nn hψ_int hM0 hψ_bdd
  have hmeas_joint := Measurable.ennreal_ofReal
    ((measurable_subord_profile n s).mul (hψ_meas.comp measurable_snd))
  rw [lintegral_lintegral_swap hmeas_joint.aemeasurable] at hfin
  have hmeas_qk : Measurable (quarticKernel (n := n) s) := by
    rw [funext (quarticKernel_def s)]
    exact (((measurable_norm.comp measurable_fst).pow_const 4).add
      (measurable_snd.pow_const 2)).pow_const _
  refine ⟨(hmeas_qk.mul hψ_meas).aestronglyMeasurable, ?_⟩
  have hae_le : ∀ᵐ z : EuclideanSpace ℝ (Fin n) × ℝ ∂volume,
      ‖quarticKernel s z * ψ z‖ₑ ≤ ENNReal.ofReal (4 / Real.Gamma (s / 4)) *
        ∫⁻ μ in Ioi (0 : ℝ), ENNReal.ofReal (μ ^ (-s - 1) *
          Real.exp (-‖μ⁻¹ • z.1‖ ^ 4 - (μ⁻¹ ^ 2 * z.2) ^ 2) * ψ z) := by
    filter_upwards [ae_ne_zero_spaceTimeProd n] with z hz
    have hqk_nn : 0 ≤ quarticKernel s z := by rw [quarticKernel_def]; positivity
    rw [Real.eNorm_eq_ofReal (mul_nonneg hqk_nn (hψ_nn z)),
      quarticKernel_eq_subordinated_integral hs0 hz, mul_assoc, ← integral_mul_const,
      ENNReal.ofReal_mul (div_nonneg (by norm_num) (Real.Gamma_pos_of_pos (by positivity)).le)]
    gcongr; exact TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt (lintegral_mono_ae hae_le) ?_
  have hmeas_int : Measurable (fun a : EuclideanSpace ℝ (Fin n) × ℝ ↦
      ∫⁻ μ in Ioi (0 : ℝ), ENNReal.ofReal (μ ^ (-s - 1) *
        Real.exp (-‖μ⁻¹ • a.1‖ ^ 4 - (μ⁻¹ ^ 2 * a.2) ^ 2) * ψ a)) :=
    hmeas_joint.lintegral_prod_left'
  rw [lintegral_const_mul _ hmeas_int]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

/-- For $0 < s < n + 2$, the quartic homogeneous kernel $f_{n, s}$ is locally integrable with
respect to Lebesgue measure on $\mathbb{R}^n \times \mathbb{R}$. -/
theorem locallyIntegrable_quarticKernel {n : ℕ} {s : ℝ} (hs0 : 0 < s)
    (hsn : s < (n : ℝ) + 2) :
    LocallyIntegrable (quarticKernel (n := n) s) volume := by
  rw [locallyIntegrable_iff]; intro K hK
  have hmeas_K : MeasurableSet K := hK.isClosed.measurableSet
  let oneR : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := 1
  have hψ_int : Integrable (K.indicator oneR) volume :=
    (integrable_indicator_iff hmeas_K).mpr (integrableOn_const hK.measure_lt_top.ne)
  have hint := integrable_quarticKernel_mul_of_bdd_integrable hs0 hsn
    (measurable_one.indicator hmeas_K)
    (fun z ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z) hψ_int zero_le_one
    (fun z ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) z)
  rw [← integrable_indicator_iff hmeas_K]
  exact hint.congr (ae_of_all _ fun z ↦ by by_cases hz : z ∈ K <;> simp [hz])

private def anisoScaleL2CLM (n : ℕ) (μ : ℝ) : SpaceTimeL2 n →L[ℝ] SpaceTimeL2 n :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).symm : _ →L[ℝ] _) ∘L
    anisoScaleCLM n μ ∘L
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ) : _ →L[ℝ] _)

private def anisoScaleL2CLE (n : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    SpaceTimeL2 n ≃L[ℝ] SpaceTimeL2 n :=
  ContinuousLinearEquiv.equivOfInverse (anisoScaleL2CLM n μ) (anisoScaleL2CLM n μ⁻¹)
    (fun z ↦ by
      have hμ0 := hμ.ne'; apply WithLp.ofLp_injective; ext
      · simp [anisoScaleL2CLM, inv_smul_smul₀ hμ0]
      · change μ⁻¹ ^ 2 * (μ ^ 2 * z.ofLp.2) = z.ofLp.2; field_simp)
    (fun z ↦ by
      have hμ0 := hμ.ne'; apply WithLp.ofLp_injective; ext
      · simp [anisoScaleL2CLM, smul_inv_smul₀ hμ0]
      · change μ ^ 2 * (μ⁻¹ ^ 2 * z.ofLp.2) = z.ofLp.2; field_simp)

private lemma fourier_comp_anisoScaleL2 {n : ℕ} {μ : ℝ} (hμ : 0 < μ) (ζ : SpaceTimeL2 n) :
    𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (anisoScaleL2CLE n (inv_pos.mpr hμ)) (quarticHeatSchwartz n)) ζ =
      ((μ ^ ((n : ℝ) + 2) * realFourierH1 (μ • ζ.ofLp.1, μ ^ 2 * ζ.ofLp.2) : ℝ) : ℂ) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  have hmp := WithLp.volume_preserving_symm_measurableEquiv_toLp_prod
    (U := EuclideanSpace ℝ (Fin n)) (V := ℝ)
  set g_w : EuclideanSpace ℝ (Fin n) × ℝ → ℂ := fun w ↦
    cexp (Complex.ofReal (-2 * Real.pi * (⟪w.1, μ • ζ.ofLp.1⟫_ℝ + w.2 * (μ ^ 2 * ζ.ofLp.2))) *
      I) * (Real.exp (-‖w.1‖ ^ 4 - w.2 ^ 2) : ℂ)
  have hgw_cont : Continuous g_w := by dsimp [g_w]; fun_prop
  have heq1 : (∫ v : SpaceTimeL2 n, cexp (Complex.ofReal (-2 * Real.pi * ⟪v, ζ⟫_ℝ) * I) •
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (anisoScaleL2CLE n (inv_pos.mpr hμ)) (quarticHeatSchwartz n)) v) =
      ∫ z : EuclideanSpace ℝ (Fin n) × ℝ, g_w (μ⁻¹ • z.1, μ⁻¹ ^ 2 * z.2) := by
    rw [← hmp.integral_comp (MeasurableEquiv.toLp 2 _).symm.measurableEmbedding]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    have hv_app : (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (anisoScaleL2CLE n (inv_pos.mpr hμ)) (quarticHeatSchwartz n)) v =
        quarticHeatSchwartz n (WithLp.toLp 2 (μ⁻¹ • v.ofLp.1, μ⁻¹ ^ 2 * v.ofLp.2)) := rfl
    change cexp (Complex.ofReal (-2 * Real.pi * ⟪v, ζ⟫_ℝ) * I) * _ =
      g_w (μ⁻¹ • v.ofLp.1, μ⁻¹ ^ 2 * v.ofLp.2)
    dsimp only [g_w]
    rw [hv_app, quarticHeatSchwartz_apply, WithLp.prod_inner_apply, RCLike.inner_apply,
      conj_trivial, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have := hμ.ne'; congr 2; congr 1; apply congrArg Complex.ofReal; field_simp
  rw [heq1, integral_comp_anisoScale (inv_pos.mpr hμ) hgw_cont.aestronglyMeasurable]
  have hfour := fourier_quarticHeatSchwartz_eq (WithLp.toLp 2 (μ • ζ.ofLp.1, μ ^ 2 * ζ.ofLp.2))
  rw [SchwartzMap.fourier_coe, Real.fourier_eq'] at hfour
  have hfour' : ∫ w, g_w w = (realFourierH1 (μ • ζ.ofLp.1, μ ^ 2 * ζ.ofLp.2) : ℂ) := by
    rw [← hfour, ← hmp.integral_comp (MeasurableEquiv.toLp 2 _).symm.measurableEmbedding]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    change g_w v.ofLp = cexp (Complex.ofReal (-2 * Real.pi *
      ⟪v, WithLp.toLp 2 (μ • ζ.ofLp.1, μ ^ 2 * ζ.ofLp.2)⟫_ℝ) * I) * quarticHeatSchwartz n v
    dsimp only [g_w]
    rw [quarticHeatSchwartz_apply, WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial]
    congr 2; congr 1; apply congrArg Complex.ofReal; ring
  rw [hfour', Complex.real_smul, inv_pow, inv_inv, ← Real.rpow_natCast]; push_cast; rfl

private lemma integrable_norm_toLp {n : ℕ} (g : 𝓢(SpaceTimeL2 n, ℂ)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ ‖g (WithLp.toLp 2 z)‖) volume := by
  have he : (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ ‖g (WithLp.toLp 2 z)‖) =
      (fun w : SpaceTimeL2 n ↦ ‖g w‖) ∘ (MeasurableEquiv.toLp 2 _) := rfl
  rw [he]
  exact ((WithLp.volume_preserving_toLp
    (U := EuclideanSpace ℝ (Fin n)) (V := ℝ)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding).mpr g.integrable.norm

private lemma real_integral_mul_const_complex (g : ℝ → ℝ) (c : ℂ) :
    ((∫ μ in Ioi (0 : ℝ), g μ : ℝ) : ℂ) * c = ∫ μ in Ioi (0 : ℝ), (g μ : ℂ) * c := by
  symm; rw [MeasureTheory.integral_mul_const]; exact congrArg (· * c) integral_ofReal

/-- Schwartz distributional Fourier transform identity on
`WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)`: for $0 < s < n + 2$ and every Schwartz test function
$f$, $\int f_{n, s}(z) (\mathcal{F}f)(z)\,dz =
\int \widehat{f_{n, s}}(\zeta) f(\zeta)\,d\zeta$. -/
theorem integral_quarticKernel_mul_fourier {n : ℕ} {s : ℝ} (hs0 : 0 < s)
    (hsn : s < (n : ℝ) + 2) (f : 𝓢(WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ), ℂ)) :
    ∫ z : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ),
      (quarticKernel s z.ofLp : ℂ) * SchwartzMap.fourierTransformCLM ℂ f z =
      ∫ ζ : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ),
        (quarticFourierKernel s ζ.ofLp : ℂ) * f ζ := by
  rw [SchwartzMap.fourierTransformCLM_apply]
  have hmp := WithLp.volume_preserving_symm_measurableEquiv_toLp_prod
    (U := EuclideanSpace ℝ (Fin n)) (V := ℝ)
  have hmp_to : MeasurePreserving (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin n) × ℝ))
      volume volume :=
    WithLp.volume_preserving_toLp (U := EuclideanSpace ℝ (Fin n)) (V := ℝ)
  let cL := (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).symm
  set F_lhs : ℝ × (EuclideanSpace ℝ (Fin n) × ℝ) → ℂ := fun p ↦
    ((p.1 ^ (-s - 1) * Real.exp (-‖p.1⁻¹ • p.2.1‖ ^ 4 - (p.1⁻¹ ^ 2 * p.2.2) ^ 2) : ℝ) : ℂ) *
      (𝓕 f) (WithLp.toLp 2 p.2)
  have hF_lhs_int : Integrable F_lhs ((volume.restrict (Ioi 0)).prod volume) := by
    have hψ_meas : Measurable fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
        ‖(𝓕 f) (WithLp.toLp 2 z)‖ := ((𝓕 f).continuous.norm.comp cL.continuous).measurable
    have hfin := lintegral_anisoSubordinated_lt_top (p := (n : ℝ) + 1 - s) (q := -s - 1)
      (by linarith) (by linarith) (by ring) (by fun_prop : Continuous _).measurable
      (fun _ ↦ (Real.exp_pos _).le) (integrable_quarticHeat_prod n) zero_le_one
      (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ Real.exp_le_one_iff.mpr
        (by nlinarith [pow_nonneg (norm_nonneg w.1) 4, sq_nonneg w.2]))
      hψ_meas (fun _ ↦ norm_nonneg _) (integrable_norm_toLp (𝓕 f)) (apply_nonneg _ _)
      (fun z ↦ SchwartzMap.norm_le_seminorm ℂ (𝓕 f) (WithLp.toLp 2 z))
    have hmeas : Measurable F_lhs :=
      (Complex.continuous_ofReal.measurable.comp (measurable_subord_profile n s)).mul
        (((𝓕 f).continuous.comp cL.continuous).measurable.comp measurable_snd)
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hmeas.eNorm.aemeasurable]
    refine lt_of_le_of_lt (setLIntegral_mono (Measurable.ennreal_ofReal
      ((measurable_subord_profile n s).mul (hψ_meas.comp measurable_snd))).lintegral_prod_right'
      fun μ hμ ↦ lintegral_mono fun z ↦ ?_) hfin
    rw [mem_Ioi] at hμ; rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal; dsimp [F_lhs]
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hμ.le _) (Real.exp_pos _).le)]
  set F_rhs : ℝ × (EuclideanSpace ℝ (Fin n) × ℝ) → ℂ := fun p ↦
    ((p.1 ^ ((n : ℝ) + 1 - s) * realFourierH1 (p.1 • p.2.1, p.1 ^ 2 * p.2.2) : ℝ) : ℂ) *
      f (WithLp.toLp 2 p.2)
  have hF_rhs_int : Integrable F_rhs ((volume.restrict (Ioi 0)).prod volume) := by
    have hH1_int : Integrable (fun w ↦ |realFourierH1 (n := n) w|) volume := by
      refine (integrable_norm_toLp (𝓕 (quarticHeatSchwartz n))).congr (ae_of_all _ fun w ↦ ?_)
      change ‖(𝓕 (quarticHeatSchwartz n)) (WithLp.toLp 2 w)‖ = |realFourierH1 w|
      rw [fourier_quarticHeatSchwartz_eq, Complex.norm_real, Real.norm_eq_abs]
    have hH1_meas : Measurable fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ |realFourierH1 w| := by
      rw [← coe_realFourierH1Schwartz]; exact (realFourierH1Schwartz n).continuous.norm.measurable
    have hf_norm_meas : Measurable fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
        ‖f (WithLp.toLp 2 z)‖ := (f.continuous.norm.comp cL.continuous).measurable
    have hfin := lintegral_anisoSubordinated_lt_top (p := (n : ℝ) + 1 - s) (q := -s - 1)
      (by linarith) (by linarith) (by ring) hf_norm_meas (fun _ ↦ norm_nonneg _)
      (integrable_norm_toLp f) (apply_nonneg _ _)
      (fun ζ ↦ SchwartzMap.norm_le_seminorm ℂ f (WithLp.toLp 2 ζ))
      hH1_meas (fun _ ↦ abs_nonneg _) hH1_int (apply_nonneg _ _)
      (fun w ↦ by simpa [realFourierH1Schwartz_apply] using
        SchwartzMap.norm_le_seminorm ℝ (realFourierH1Schwartz n) w)
    have hmeas : Measurable F_rhs :=
      (Complex.continuous_ofReal.measurable.comp ((measurable_fst.pow_const _).mul (by
        rw [← coe_realFourierH1Schwartz]
        exact (realFourierH1Schwartz n).continuous.measurable.comp
          ((measurable_fst.smul (measurable_fst.comp measurable_snd)).prodMk
            ((measurable_fst.pow_const 2).mul (measurable_snd.comp measurable_snd)))))).mul
        ((f.continuous.comp cL.continuous).measurable.comp measurable_snd)
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hmeas.eNorm.aemeasurable]
    have hjoint := Measurable.ennreal_ofReal (((measurable_fst.pow_const (-s - 1)).mul
      (hf_norm_meas.comp (((measurable_fst.inv.smul (measurable_fst.comp measurable_snd))).prodMk
        ((measurable_fst.inv.pow_const 2).mul (measurable_snd.comp measurable_snd))))).mul
      (hH1_meas.comp measurable_snd))
    refine lt_of_le_of_lt (setLIntegral_mono hjoint.lintegral_prod_right' fun μ hμ ↦ ?_) hfin
    rw [mem_Ioi] at hμ
    set g_μ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ≥0∞ := fun w ↦
      ENNReal.ofReal (‖f (WithLp.toLp 2 (μ⁻¹ • w.1, μ⁻¹ ^ 2 * w.2))‖ * |realFourierH1 w|)
    have hg_meas : Measurable g_μ := Measurable.ennreal_ofReal ((hf_norm_meas.comp
      (((measurable_const_smul _).comp measurable_fst).prodMk
        (measurable_const.mul measurable_snd))).mul hH1_meas)
    have hlhs_eq : (∫⁻ ζ, ‖F_rhs (μ, ζ)‖ₑ) =
        ENNReal.ofReal (μ ^ ((n : ℝ) + 1 - s)) * ∫⁻ ζ, g_μ (anisoScaleCLE n hμ ζ) := by
      rw [← lintegral_const_mul (ENNReal.ofReal (μ ^ ((n : ℝ) + 1 - s)))
        (f := fun ζ ↦ g_μ (anisoScaleCLE n hμ ζ))
        (hg_meas.comp (anisoScaleCLE n hμ).continuous.measurable)]
      refine lintegral_congr fun ζ ↦ ?_
      rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _)]; dsimp [F_rhs, g_μ]
      rw [show (μ⁻¹ • (μ • ζ.1), μ⁻¹ ^ 2 * (μ ^ 2 * ζ.2)) = ζ by
          have hμ0 := hμ.ne'; ext <;> [simp [inv_smul_smul₀ hμ0]; (dsimp; field_simp)],
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg hμ.le _), ← ENNReal.ofReal_mul (Real.rpow_nonneg hμ.le _)]
      congr 1; ring
    rw [hlhs_eq, lintegral_comp_anisoScale hμ hg_meas, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hμ.le _), ← lintegral_const_mul _ hg_meas]
    refine le_of_eq (lintegral_congr fun w ↦ ?_); dsimp [g_μ]
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_neg hμ.le, ← Real.rpow_add hμ, mul_assoc]
    congr 2; push_cast; ring
  have hlhs : ∫ z : SpaceTimeL2 n, (quarticKernel s z.ofLp : ℂ) * (𝓕 f) z =
      ((4 / Real.Gamma (s / 4) : ℝ) : ℂ) * ∫ μ in Ioi (0 : ℝ), ∫ z, F_lhs (μ, z) := by
    have hcmp : (∫ z : SpaceTimeL2 n, (quarticKernel s z.ofLp : ℂ) * (𝓕 f) z) =
        ∫ z : EuclideanSpace ℝ (Fin n) × ℝ,
          (quarticKernel s z : ℂ) * (𝓕 f) (WithLp.toLp 2 z) :=
      (hmp_to.integral_comp (MeasurableEquiv.toLp 2 _).measurableEmbedding
        (fun w : SpaceTimeL2 n ↦ (quarticKernel s w.ofLp : ℂ) * (𝓕 f) w)).symm
    rw [hcmp, integral_integral_swap hF_lhs_int, ← integral_const_mul]
    refine integral_congr_ae ?_; filter_upwards [ae_ne_zero_spaceTimeProd n] with z hz
    rw [quarticKernel_eq_subordinated_integral hs0 hz, ofReal_mul, mul_assoc,
      real_integral_mul_const_complex]
  have hrhs : ∫ ζ : SpaceTimeL2 n, (quarticFourierKernel s ζ.ofLp : ℂ) * f ζ =
      ((4 / Real.Gamma (s / 4) : ℝ) : ℂ) * ∫ μ in Ioi (0 : ℝ), ∫ ζ, F_rhs (μ, ζ) := by
    have hcmp : (∫ ζ : SpaceTimeL2 n, (quarticFourierKernel s ζ.ofLp : ℂ) * f ζ) =
        ∫ ζ : EuclideanSpace ℝ (Fin n) × ℝ,
          (quarticFourierKernel s ζ : ℂ) * f (WithLp.toLp 2 ζ) :=
      (hmp_to.integral_comp (MeasurableEquiv.toLp 2 _).measurableEmbedding
        (fun w : SpaceTimeL2 n ↦ (quarticFourierKernel s w.ofLp : ℂ) * f w)).symm
    rw [hcmp, integral_integral_swap hF_rhs_int, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
    change (quarticFourierKernel s ζ : ℂ) * f (WithLp.toLp 2 ζ) = _
    rw [quarticFourierKernel_def, ofReal_mul, mul_assoc, real_integral_mul_const_complex]
  rw [hlhs, hrhs]; congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ ↦ ?_
  rw [mem_Ioi] at hμ
  let H_μ : 𝓢(SpaceTimeL2 n, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (anisoScaleL2CLE n (inv_pos.mpr hμ)) (quarticHeatSchwartz n)
  have h1 : (∫ z, F_lhs (μ, z)) =
      ((μ ^ (-s - 1) : ℝ) : ℂ) * ∫ z : SpaceTimeL2 n, H_μ z * (𝓕 f) z := by
    rw [← hmp.integral_comp (MeasurableEquiv.toLp 2 _).symm.measurableEmbedding,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    change F_lhs (μ, v.ofLp) = ((μ ^ (-s - 1) : ℝ) : ℂ) * (H_μ v * (𝓕 f) v)
    have : H_μ v =
        quarticHeatSchwartz n (WithLp.toLp 2 (μ⁻¹ • v.ofLp.1, μ⁻¹ ^ 2 * v.ofLp.2)) := rfl
    rw [this, quarticHeatSchwartz_apply]; dsimp only [F_lhs]; push_cast; ring
  have h2 : (∫ ζ, F_rhs (μ, ζ)) =
      ((μ ^ (-s - 1) : ℝ) : ℂ) * ∫ ζ : SpaceTimeL2 n, (𝓕 H_μ) ζ * f ζ := by
    rw [← hmp.integral_comp (MeasurableEquiv.toLp 2 _).symm.measurableEmbedding,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
    change ((μ ^ ((n : ℝ) + 1 - s) * realFourierH1 (μ • ζ.ofLp.1, μ ^ 2 * ζ.ofLp.2) : ℝ) : ℂ) *
      f ζ = ((μ ^ (-s - 1) : ℝ) : ℂ) * ((𝓕 H_μ) ζ * f ζ)
    rw [fourier_comp_anisoScaleL2 hμ ζ,
      ← show μ ^ (-s - 1) * μ ^ ((n : ℝ) + 2) = μ ^ ((n : ℝ) + 1 - s) by
        rw [← Real.rpow_add hμ]; congr 1; ring]
    push_cast; ring
  rw [h1, h2, SchwartzMap.integral_fourier_mul_eq H_μ f]

end DistributionalFourier

end Papers.arxiv_2606_27191
