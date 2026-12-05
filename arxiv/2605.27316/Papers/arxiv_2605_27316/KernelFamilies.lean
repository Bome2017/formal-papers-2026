module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kukyoung Jang, Taehyun Cho, Junrui Zhang,
   Ping Xu, Kyungjae Lee, "Probabilistic Smoothing with Ratio-Monotone Transforms for Global
   Optimization", arXiv:2605.27316 (v1), https://arxiv.org/abs/2605.27316. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_27316.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Logistic.Basic
public import PaperLib.Probability.Distributions.HyperbolicSecant.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian, Logistic, and Hyperbolic Secant Smoothing Kernels

This module develops shared second-order regularity and symmetry/unimodality helpers and verifies
Assumptions 4.1–4.2 (`IsFisherRegularKernel`, `IsSymmUnimodalKernel`) and
`IsStrictPosDecreasingKernel` for the standard Gaussian, Logistic, and Scaled Hyperbolic Secant
smoothing kernels of Table 1 in `arXiv:2605.27316v1`. All results are proved under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2605.27316».contDiff_two_of_hasDerivAt`,
  `Papers.«arxiv-2605.27316».iteratedDeriv_two_eq`,
  `Papers.«arxiv-2605.27316».integrable_and_integral_abs_iteratedDeriv_two_of_even`,
  `Papers.«arxiv-2605.27316».symmUnimodal_of_deriv_neg`,
  `Papers.«arxiv-2605.27316».strictPosDecreasing_of_deriv_neg`: shared kernel-regularity and
  unimodality calculus helpers.
- `Papers.«arxiv-2605.27316».gaussianK`,
  `Papers.«arxiv-2605.27316».isFisherRegularKernel_gaussian`,
  `Papers.«arxiv-2605.27316».isSymmUnimodalKernel_gaussian`,
  `Papers.«arxiv-2605.27316».isStrictPosDecreasingKernel_gaussian`: standard Gaussian kernel with
  `I = 1` and `K = 4 / √(2π e)`.
- `Papers.«arxiv-2605.27316».logisticK`,
  `Papers.«arxiv-2605.27316».isFisherRegularKernel_logistic`,
  `Papers.«arxiv-2605.27316».isSymmUnimodalKernel_logistic`,
  `Papers.«arxiv-2605.27316».isStrictPosDecreasingKernel_logistic`: standard Logistic kernel with
  `I = 1 / 3` and `K = 2 / (3 √3)`.
- `Papers.«arxiv-2605.27316».scaledHyperbolicSecantPDF`,
  `Papers.«arxiv-2605.27316».isFisherRegularKernel_scaledHyperbolicSecant`,
  `Papers.«arxiv-2605.27316».isSymmUnimodalKernel_scaledHyperbolicSecant`,
  `Papers.«arxiv-2605.27316».isStrictPosDecreasingKernel_scaledHyperbolicSecant`: scaled
  hyperbolic secant kernel with `I = π² / 8` and `K = π / 2`.

## Source correspondence

- `arXiv:2605.27316v1`, Section 4 (Table 1 `\label{tab:kernels}`, `\label{asm:p-score}`,
  `\label{asm:p-sym-uni}`).
-/

public section

namespace Papers.arxiv_2605_27316

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped Topology NNReal

/-! ### Shared Second-Order Regularity and Unimodality Helpers -/

section KernelHelpers

/-- Twice continuous differentiability from explicit first and second derivative functions. -/
lemma contDiff_two_of_hasDerivAt {f f' f'' : ℝ → ℝ}
    (h1 : ∀ x, HasDerivAt f (f' x) x) (h2 : ∀ x, HasDerivAt f' (f'' x) x)
    (hc : Continuous f'') : ContDiff ℝ 2 f := by
  have hf' : deriv f = f' := funext fun x ↦ (h1 x).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (h1 x).differentiableAt, by simp, ?_⟩
  rw [hf', contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (h2 x).differentiableAt, ?_⟩
  rw [show deriv f' = f'' from funext fun x ↦ (h2 x).deriv]
  exact hc

/-- Evaluation of `iteratedDeriv 2 f` from explicit first and second derivatives. -/
lemma iteratedDeriv_two_eq {f f' f'' : ℝ → ℝ}
    (h1 : ∀ x, HasDerivAt f (f' x) x) (h2 : ∀ x, HasDerivAt f' (f'' x) x) (x : ℝ) :
    iteratedDeriv 2 f x = f'' x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv f = f' from funext fun y ↦ (h1 y).deriv]
  exact (h2 x).deriv

private lemma deriv_even_neg {p : ℝ → ℝ} (hp : Differentiable ℝ p)
    (heven : ∀ z, p (-z) = p z) (z : ℝ) : deriv p (-z) = -deriv p z := by
  have h1 : HasDerivAt (fun t ↦ p (-t)) (deriv p (-z) * (-1)) z :=
    (hp (-z)).hasDerivAt.comp z (hasDerivAt_neg z)
  have h2 : HasDerivAt (fun t ↦ p (-t)) (deriv p z) z := by simpa [heven] using (hp z).hasDerivAt
  linarith [h1.unique h2]

private lemma iteratedDeriv_two_even {p : ℝ → ℝ} (hp : ContDiff ℝ 2 p)
    (heven : ∀ z, p (-z) = p z) (z : ℝ) : iteratedDeriv 2 p (-z) = iteratedDeriv 2 p z := by
  have hd : Differentiable ℝ p := hp.differentiable (by simp)
  have hp11 : ContDiff ℝ (1 + 1) p := hp
  have hd' : Differentiable ℝ (deriv p) :=
    ((contDiff_succ_iff_deriv.mp hp11).2.2).differentiable (by simp)
  have h1 : HasDerivAt (fun t ↦ deriv p (-t)) (deriv (deriv p) (-z) * (-1)) z :=
    (hd' (-z)).hasDerivAt.comp z (hasDerivAt_neg z)
  have h2 : HasDerivAt (fun t ↦ deriv p (-t)) (-deriv (deriv p) z) z := by
    rw [show (fun t ↦ deriv p (-t)) = fun t ↦ -deriv p t from funext (deriv_even_neg hd heven)]
    exact (hd' z).hasDerivAt.fun_neg
  rw [iteratedDeriv_succ, iteratedDeriv_one]; linarith [h1.unique h2]

/-- Total variation `∫ |p''|` of a symmetric `C^2` kernel with a single inflection point `a > 0`
equals `-4 * p'(a)`. -/
lemma integrable_and_integral_abs_iteratedDeriv_two_of_even {p : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hp : ContDiff ℝ 2 p) (heven : ∀ z, p (-z) = p z)
    (hneg : ∀ z ∈ Ioo 0 a, iteratedDeriv 2 p z ≤ 0)
    (hpos : ∀ z ∈ Ioi a, 0 ≤ iteratedDeriv 2 p z)
    (htend : Tendsto (deriv p) atTop (𝓝 0)) :
    Integrable (fun z ↦ |iteratedDeriv 2 p z|) volume ∧
      ∫ z : ℝ, |iteratedDeriv 2 p z| = -4 * deriv p a := by
  have hd : Differentiable ℝ p := hp.differentiable (by simp)
  have hp11 : ContDiff ℝ (1 + 1) p := hp
  have hd' : Differentiable ℝ (deriv p) :=
    ((contDiff_succ_iff_deriv.mp hp11).2.2).differentiable (by simp)
  have hcont2 : Continuous (iteratedDeriv 2 p) := hp.continuous_iteratedDeriv 2 le_rfl
  have hderiv2 : ∀ z, HasDerivAt (deriv p) (iteratedDeriv 2 p z) z := fun z ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hd' z).hasDerivAt
  have hzero : deriv p 0 = 0 := by
    have h := deriv_even_neg hd heven 0; simp only [neg_zero] at h; linarith
  have hae_a : EqOn (fun z ↦ |iteratedDeriv 2 p z|) (iteratedDeriv 2 p) (Ioi a) :=
    fun z hz ↦ abs_of_nonneg (hpos z hz)
  have hint_a : IntegrableOn (fun z ↦ |iteratedDeriv 2 p z|) (Ioi a) :=
    (integrableOn_Ioi_deriv_of_nonneg' (fun z _ ↦ hderiv2 z) hpos htend).congr_fun hae_a.symm
      measurableSet_Ioi
  have hval_a : ∫ z in Ioi a, |iteratedDeriv 2 p z| = -deriv p a := by
    rw [setIntegral_congr_fun measurableSet_Ioi hae_a]
    simpa using integral_Ioi_of_hasDerivAt_of_nonneg' (fun z _ ↦ hderiv2 z) hpos htend
  have hint_0a : IntegrableOn (fun z ↦ |iteratedDeriv 2 p z|) (Ioc 0 a) :=
    (continuous_abs.comp hcont2).integrableOn_Ioc
  have hval_0a : ∫ z in Ioc 0 a, |iteratedDeriv 2 p z| = -deriv p a := by
    rw [← setIntegral_congr_set Ioo_ae_eq_Ioc,
      setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ abs_of_nonpos (hneg z hz),
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ha.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ (hderiv2 z).fun_neg)
        (hcont2.neg.intervalIntegrable 0 a), hzero]; ring
  have hint_pos : IntegrableOn (fun z ↦ |iteratedDeriv 2 p z|) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi ha.le]; exact hint_0a.union hint_a
  have hval_pos : ∫ z in Ioi 0, |iteratedDeriv 2 p z| = -2 * deriv p a := by
    rw [← Ioc_union_Ioi_eq_Ioi ha.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_0a hint_a, hval_0a, hval_a]
    ring
  have heven_abs : ∀ z, |iteratedDeriv 2 p (-z)| = |iteratedDeriv 2 p z| := fun z ↦ by
    rw [iteratedDeriv_two_even hp heven z]
  have hint_neg : IntegrableOn (fun z ↦ |iteratedDeriv 2 p z|) (Iic 0) :=
    ((by simpa [show Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio 0 by ext x; simp] using
      hint_pos.comp_neg (s := Ioi (0 : ℝ)) :
      IntegrableOn (fun z ↦ |iteratedDeriv 2 p (-z)|) (Iio 0)).congr_fun
      (fun z _ ↦ heven_abs z) measurableSet_Iio).congr_set_ae Iio_ae_eq_Iic.symm
  have hval_neg : ∫ z in Iic 0, |iteratedDeriv 2 p z| = -2 * deriv p a := by
    rw [setIntegral_congr_fun measurableSet_Iic fun z _ ↦ (heven_abs z).symm,
      integral_comp_neg_Iic (f := fun x ↦ |iteratedDeriv 2 p x|), neg_zero, hval_pos]
  refine ⟨?_, ?_⟩
  · rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hint_neg.union hint_pos
  · rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_neg hint_pos,
      hval_neg, hval_pos]; ring

private lemma integrable_and_integral_of_hasDerivAt_of_nonneg {F f : ℝ → ℝ} {lbot ltop : ℝ}
    (hderiv : ∀ z, HasDerivAt F (f z) z) (hnn : ∀ z, 0 ≤ f z)
    (hbot : Tendsto F atBot (𝓝 lbot)) (htop : Tendsto F atTop (𝓝 ltop)) :
    Integrable f volume ∧ ∫ z : ℝ, f z = ltop - lbot := by
  have hint_pos := integrableOn_Ioi_deriv_of_nonneg' (a := (0 : ℝ))
    (fun z _ ↦ hderiv z) (fun z _ ↦ hnn z) htop
  have hGderiv : ∀ z, HasDerivAt (fun t ↦ -F (-t)) (f (-z)) z := fun z ↦
    (((hderiv (-z)).comp z (hasDerivAt_neg z) :
      HasDerivAt (fun t ↦ F (-t)) (f (-z) * (-1)) z).fun_neg).congr_deriv (by ring)
  have hint_neg_raw := integrableOn_Ioi_deriv_of_nonneg' (a := (0 : ℝ))
    (fun z _ ↦ hGderiv z) (fun z _ ↦ hnn (-z)) ((hbot.comp tendsto_neg_atTop_atBot).neg)
  have hint_neg : IntegrableOn f (Iic 0) :=
    (by simpa [show Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio 0 by ext x; simp] using
      hint_neg_raw.comp_neg (s := Ioi (0 : ℝ)) : IntegrableOn f (Iio 0)).congr_set_ae
      Iio_ae_eq_Iic.symm
  have hint : Integrable f volume := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]; exact hint_neg.union hint_pos
  exact ⟨hint, integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop⟩

/-- Constructor for `IsSymmUnimodalKernel` from evenness, negative derivative on `(0, ∞)`, and
vanishing at `+∞`. -/
lemma symmUnimodal_of_deriv_neg {p : ℝ → ℝ} (heven : ∀ z, p (-z) = p z)
    (hneg : ∀ z, 0 < z → deriv p z < 0) (htend : Tendsto p atTop (𝓝 0)) :
    IsSymmUnimodalKernel p := by
  rw [isSymmUnimodalKernel_iff]; exact ⟨heven, fun z hz ↦ (hneg z hz).le, htend⟩

/-- Constructor for `IsStrictPosDecreasingKernel` from strict positivity, continuity, and negative
derivative on `(0, ∞)`. -/
lemma strictPosDecreasing_of_deriv_neg {p : ℝ → ℝ} (hpos : ∀ z, 0 < p z)
    (hcont : Continuous p) (hneg : ∀ z, 0 < z → deriv p z < 0) :
    IsStrictPosDecreasingKernel p := by
  rw [isStrictPosDecreasingKernel_iff]
  exact ⟨hpos, strictAntiOn_of_deriv_neg (convex_Ici 0) hcont.continuousOn fun x hx ↦
    hneg x (by rwa [interior_Ici] at hx)⟩

end KernelHelpers

/-! ### Standard Gaussian Kernel -/

section GaussianKernel

/-- Curvature variation constant `K = 4 / √(2π e)` for the standard Gaussian kernel. -/
noncomputable def gaussianK : ℝ := 4 / Real.sqrt (2 * Real.pi * Real.exp 1)

lemma gaussianK_def : gaussianK = 4 / Real.sqrt (2 * Real.pi * Real.exp 1) := by rfl

private lemma gaussianPDFReal_std_eq (z : ℝ) :
    gaussianPDFReal 0 1 z = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) := by
  simp [gaussianPDFReal_def]

private lemma hasDerivAt_gaussianPDFReal_std (z : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-z * gaussianPDFReal 0 1 z) z := by
  have hfun : gaussianPDFReal 0 1 =
      fun t ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) :=
    funext gaussianPDFReal_std_eq
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-z) z :=
    (((hasDerivAt_pow 2 z).fun_neg).div_const 2).congr_deriv (by ring)
  exact (h1.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr_deriv (by ring)

private lemma hasDerivAt_deriv_gaussianPDFReal_std (z : ℝ) :
    HasDerivAt (fun t ↦ -t * gaussianPDFReal 0 1 t) ((z ^ 2 - 1) * gaussianPDFReal 0 1 z) z :=
  ((hasDerivAt_id' z).fun_neg.fun_mul (hasDerivAt_gaussianPDFReal_std z)).congr_deriv (by ring)

/-- Standard Gaussian satisfies Assumption 4.1 (`IsFisherRegularKernel`) with `I = 1` and
`K = 4 / √(2π e)`. -/
theorem isFisherRegularKernel_gaussian :
    IsFisherRegularKernel (gaussianPDFReal 0 1) 1 gaussianK := by
  rw [isFisherRegularKernel_iff]
  have hcont : Continuous (gaussianPDFReal 0 1) := by
    have hfun : gaussianPDFReal 0 1 =
        fun t ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) :=
      funext gaussianPDFReal_std_eq
    rw [hfun]; fun_prop
  have hC2 : ContDiff ℝ 2 (gaussianPDFReal 0 1) :=
    contDiff_two_of_hasDerivAt hasDerivAt_gaussianPDFReal_std
      hasDerivAt_deriv_gaussianPDFReal_std (((continuous_pow 2).sub continuous_const).mul hcont)
  have hscore_eq : (fun z : ℝ ↦ (deriv (gaussianPDFReal 0 1) z) ^ 2 / gaussianPDFReal 0 1 z) =
      fun z : ℝ ↦ gaussianPDFReal 0 1 z * z ^ 2 := by
    ext z; rw [(hasDerivAt_gaussianPDFReal_std z).deriv]
    field_simp [(gaussianPDFReal_pos 0 1 z one_ne_zero).ne']
  have hint_score : Integrable
      (fun z : ℝ ↦ (deriv (gaussianPDFReal 0 1) z) ^ 2 / gaussianPDFReal 0 1 z) volume := by
    rw [hscore_eq]
    have hsq : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) := by
      simpa [id] using (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
    exact ((integrable_withDensity_iff_integrable_smul₀'
      (measurable_gaussianPDF 0 1).aemeasurable
      (Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)).mp
      (by rwa [← gaussianReal_of_var_ne_zero 0 one_ne_zero])).congr
      (Eventually.of_forall fun z ↦ by simp [toReal_gaussianPDF, smul_eq_mul])
  have hval_score :
      ∫ z : ℝ, (deriv (gaussianPDFReal 0 1) z) ^ 2 / gaussianPDFReal 0 1 z = 1 := by
    rw [hscore_eq]
    have h := integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1)
      (f := fun z : ℝ ↦ z ^ 2) one_ne_zero
    simp only [smul_eq_mul] at h; rw [← h, integral_sq_gaussianReal 0 1]; norm_num
  have htend' : Tendsto (deriv (gaussianPDFReal 0 1)) atTop (𝓝 0) := by
    rw [show deriv (gaussianPDFReal 0 1) = fun t ↦ -t * gaussianPDFReal 0 1 t from
      funext fun t ↦ (hasDerivAt_gaussianPDFReal_std t).deriv]
    have hsub : Tendsto (fun t : ℝ ↦ (t / 2) * Real.exp (-(t / 2))) atTop (𝓝 0) :=
      (by simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 :
        Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0)).comp
        (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    refine squeeze_zero_norm'
      (a := fun t ↦ (Real.sqrt (2 * Real.pi))⁻¹ * (2 * ((t / 2) * Real.exp (-(t / 2))))) ?_
      (by simpa using (hsub.const_mul 2).const_mul (Real.sqrt (2 * Real.pi))⁻¹)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ t),
      abs_of_nonneg (gaussianPDFReal_nonneg 0 1 t), gaussianPDFReal_std_eq]
    have hexp : Real.exp (-t ^ 2 / 2) ≤ Real.exp (-(t / 2)) := Real.exp_le_exp.mpr (by nlinarith)
    have hnn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    calc t * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2))
        = (Real.sqrt (2 * Real.pi))⁻¹ * (t * Real.exp (-t ^ 2 / 2)) := by ring
      _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (t * Real.exp (-(t / 2))) := by gcongr
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * (2 * ((t / 2) * Real.exp (-(t / 2)))) := by ring
  have h2eq := iteratedDeriv_two_eq hasDerivAt_gaussianPDFReal_std
    hasDerivAt_deriv_gaussianPDFReal_std
  have hKpair := integrable_and_integral_abs_iteratedDeriv_two_of_even (a := 1) zero_lt_one hC2
    (fun z ↦ by simp [gaussianPDFReal_std_eq])
    (fun z hz ↦ by
      rw [h2eq]; exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [hz.1, hz.2])
        (gaussianPDFReal_nonneg 0 1 z))
    (fun z hz ↦ by
      rw [h2eq]; exact mul_nonneg (by nlinarith [hz.out]) (gaussianPDFReal_nonneg 0 1 z)) htend'
  have hKeq : -4 * deriv (gaussianPDFReal 0 1) 1 = gaussianK := by
    rw [(hasDerivAt_gaussianPDFReal_std 1).deriv, gaussianPDFReal_std_eq, gaussianK_def,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      show Real.exp (-(1 : ℝ) ^ 2 / 2) = (Real.sqrt (Real.exp 1))⁻¹ by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_neg]; congr 1; ring]
    field_simp
  refine ⟨hC2, gaussianPDFReal_nonneg 0 1, integrable_gaussianPDFReal 0 1,
    integral_gaussianPDFReal_eq_one 0 one_ne_zero, zero_le_one, hint_score, hval_score,
    by rw [gaussianK_def]; positivity, hKpair.1, hKpair.2.trans hKeq⟩

private lemma deriv_gaussianPDFReal_std_neg {z : ℝ} (hz : 0 < z) :
    deriv (gaussianPDFReal 0 1) z < 0 := by
  rw [(hasDerivAt_gaussianPDFReal_std z).deriv]
  exact mul_neg_of_neg_of_pos (by linarith) (gaussianPDFReal_pos 0 1 z one_ne_zero)

/-- Standard Gaussian satisfies Assumption 4.2 (`IsSymmUnimodalKernel`). -/
theorem isSymmUnimodalKernel_gaussian : IsSymmUnimodalKernel (gaussianPDFReal 0 1) :=
  symmUnimodal_of_deriv_neg (fun z ↦ by simp [gaussianPDFReal_std_eq])
    (fun _ hz ↦ deriv_gaussianPDFReal_std_neg hz)
    (by
      rw [show gaussianPDFReal 0 1 = fun t ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)
        from funext gaussianPDFReal_std_eq]
      have h1 : Tendsto (fun t : ℝ ↦ -t ^ 2 / 2) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const
          (by norm_num : (0 : ℝ) < 2))).congr fun _ ↦ by simp [neg_div]
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (Real.sqrt (2 * Real.pi))⁻¹)

/-- Standard Gaussian is strictly positive and strictly decreasing on `[0, ∞)`. -/
theorem isStrictPosDecreasingKernel_gaussian :
    IsStrictPosDecreasingKernel (gaussianPDFReal 0 1) :=
  strictPosDecreasing_of_deriv_neg (fun z ↦ gaussianPDFReal_pos 0 1 z one_ne_zero)
    (by
      rw [show gaussianPDFReal 0 1 = fun t ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)
        from funext gaussianPDFReal_std_eq]; fun_prop)
    (fun _ hz ↦ deriv_gaussianPDFReal_std_neg hz)

end GaussianKernel

/-! ### Standard Logistic Kernel -/

section LogisticKernel

/-- Curvature variation constant `K = 2 / (3 √3)` for the standard logistic kernel. -/
noncomputable def logisticK : ℝ := 2 / (3 * Real.sqrt 3)

lemma logisticK_def : logisticK = 2 / (3 * Real.sqrt 3) := by rfl

private lemma logisticPDFReal_std_eq (z : ℝ) :
    logisticPDFReal 0 1 z = Real.sigmoid z * (1 - Real.sigmoid z) := by
  simpa using logisticPDFReal_eq_sigmoid zero_lt_one 0 z

private lemma hasDerivAt_logisticPDFReal_std (z : ℝ) :
    HasDerivAt (logisticPDFReal 0 1)
      (Real.sigmoid z * (1 - Real.sigmoid z) * (1 - 2 * Real.sigmoid z)) z := by
  rw [show logisticPDFReal 0 1 = fun t ↦ Real.sigmoid t * (1 - Real.sigmoid t) from
    funext logisticPDFReal_std_eq]
  have hs := Real.hasDerivAt_sigmoid z
  exact (hs.fun_mul (hs.const_sub 1)).congr_deriv (by ring)

private lemma hasDerivAt_deriv_logisticPDFReal_std (z : ℝ) :
    HasDerivAt (fun t ↦ Real.sigmoid t * (1 - Real.sigmoid t) * (1 - 2 * Real.sigmoid t))
      (Real.sigmoid z * (1 - Real.sigmoid z) *
        (1 - 6 * Real.sigmoid z + 6 * (Real.sigmoid z) ^ 2)) z := by
  have hs := Real.hasDerivAt_sigmoid z
  exact ((hs.fun_mul (hs.const_sub 1)).fun_mul
    ((hs.const_mul 2).const_sub 1)).congr_deriv (by ring)

/-- Standard logistic satisfies Assumption 4.1 (`IsFisherRegularKernel`) with `I = 1 / 3` and
`K = 2 / (3 √3)`. -/
theorem isFisherRegularKernel_logistic :
    IsFisherRegularKernel (logisticPDFReal 0 1) (1 / 3) logisticK := by
  rw [isFisherRegularKernel_iff]
  have hC2 : ContDiff ℝ 2 (logisticPDFReal 0 1) :=
    contDiff_two_of_hasDerivAt hasDerivAt_logisticPDFReal_std
      hasDerivAt_deriv_logisticPDFReal_std (by fun_prop)
  have hmass : ∫ z : ℝ, logisticPDFReal 0 1 z = 1 := by
    simpa using integral_of_hasDerivAt_of_tendsto
      (fun z ↦ by simpa using hasDerivAt_sigmoid_logisticPDFReal zero_lt_one 0 z)
      (integrable_logisticPDFReal 0 1) Real.tendsto_sigmoid_atBot Real.tendsto_sigmoid_atTop
  have hscore_eq : (fun z : ℝ ↦ (deriv (logisticPDFReal 0 1) z) ^ 2 / logisticPDFReal 0 1 z) =
      fun z : ℝ ↦ Real.sigmoid z * (1 - Real.sigmoid z) * (1 - 2 * Real.sigmoid z) ^ 2 := by
    ext z; rw [(hasDerivAt_logisticPDFReal_std z).deriv, logisticPDFReal_std_eq]
    field_simp [(Real.sigmoid_pos z).ne', (sub_pos.mpr (Real.sigmoid_lt_one z)).ne']
  have hIpair := integrable_and_integral_of_hasDerivAt_of_nonneg
    (F := fun t ↦ -((1 - 2 * Real.sigmoid t) ^ 3) / 6)
    (f := fun z ↦ Real.sigmoid z * (1 - Real.sigmoid z) * (1 - 2 * Real.sigmoid z) ^ 2)
    (lbot := -(1 / 6)) (ltop := 1 / 6)
    (fun z ↦ ((((Real.hasDerivAt_sigmoid z).const_mul 2).const_sub 1).pow 3).fun_neg.div_const 6
      |>.congr_deriv (by ring))
    (fun z ↦ mul_nonneg
      (mul_nonneg (Real.sigmoid_nonneg z) (sub_nonneg.mpr (Real.sigmoid_le_one z))) (sq_nonneg _))
    (by convert (((tendsto_const_nhds (x := (1 : ℝ))).sub
      (Real.tendsto_sigmoid_atBot.const_mul 2)).pow 3).neg.div_const 6 using 1; norm_num)
    (by convert (((tendsto_const_nhds (x := (1 : ℝ))).sub
      (Real.tendsto_sigmoid_atTop.const_mul 2)).pow 3).neg.div_const 6 using 1; norm_num)
  set u0 : ℝ := (3 + Real.sqrt 3) / 6
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_lt : Real.sqrt 3 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set a : ℝ := Real.log (u0 / (1 - u0))
  have ha_pos : 0 < a := Real.log_pos ((one_lt_div (by simp only [u0]; linarith)).mpr
    (by simp only [u0]; linarith))
  have hsig_a : Real.sigmoid a = u0 :=
    Real.sigmoid_log_div_one_sub (by simp only [u0]; linarith) (by simp only [u0]; linarith)
  have h2eq := iteratedDeriv_two_eq hasDerivAt_logisticPDFReal_std
    hasDerivAt_deriv_logisticPDFReal_std
  have hpoly : ∀ u : ℝ, 1 - 6 * u + 6 * u ^ 2 =
      6 * (u - (3 - Real.sqrt 3) / 6) * (u - u0) := fun u ↦ by
    simp only [u0]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have htend' : Tendsto (deriv (logisticPDFReal 0 1)) atTop (𝓝 0) := by
    rw [show deriv (logisticPDFReal 0 1) =
        fun t ↦ Real.sigmoid t * (1 - Real.sigmoid t) * (1 - 2 * Real.sigmoid t) from
      funext fun t ↦ (hasDerivAt_logisticPDFReal_std t).deriv]
    simpa using (Real.tendsto_sigmoid_atTop.mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub Real.tendsto_sigmoid_atTop)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (Real.tendsto_sigmoid_atTop.const_mul 2))
  have hKpair := integrable_and_integral_abs_iteratedDeriv_two_of_even ha_pos hC2
    (fun z ↦ by rw [logisticPDFReal_std_eq, logisticPDFReal_std_eq, Real.sigmoid_neg]; ring)
    (fun z hz ↦ by
      rw [h2eq, hpoly]
      have hgt : (1 / 2 : ℝ) < Real.sigmoid z := by
        simpa [Real.sigmoid_zero] using Real.sigmoid_lt hz.1
      have hlt : Real.sigmoid z < u0 := by simpa [hsig_a] using Real.sigmoid_lt hz.2
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (Real.sigmoid_nonneg z) (sub_nonneg.mpr (Real.sigmoid_le_one z)))
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)))
    (fun z hz ↦ by
      rw [h2eq, hpoly]
      have hgt : u0 < Real.sigmoid z := by simpa [hsig_a] using Real.sigmoid_lt hz.out
      exact mul_nonneg
        (mul_nonneg (Real.sigmoid_nonneg z) (sub_nonneg.mpr (Real.sigmoid_le_one z)))
        (mul_nonneg (by simp only [u0] at hgt; linarith) (by linarith))) htend'
  have hKeq : -4 * deriv (logisticPDFReal 0 1) a = logisticK := by
    rw [(hasDerivAt_logisticPDFReal_std a).deriv, hsig_a, logisticK_def]
    simp only [u0]; field_simp [hsqrt3_pos.ne']
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  refine ⟨hC2, logisticPDFReal_nonneg 0 1, integrable_logisticPDFReal 0 1, hmass,
    by norm_num, by rw [hscore_eq]; exact hIpair.1, by rw [hscore_eq, hIpair.2]; norm_num,
    by rw [logisticK_def]; positivity, hKpair.1, hKpair.2.trans hKeq⟩

private lemma deriv_logisticPDFReal_std_neg {z : ℝ} (hz : 0 < z) :
    deriv (logisticPDFReal 0 1) z < 0 := by
  rw [(hasDerivAt_logisticPDFReal_std z).deriv]
  have hgt : (1 / 2 : ℝ) < Real.sigmoid z := by simpa [Real.sigmoid_zero] using Real.sigmoid_lt hz
  exact mul_neg_of_pos_of_neg
    (mul_pos (Real.sigmoid_pos z) (sub_pos.mpr (Real.sigmoid_lt_one z))) (by linarith)

/-- Standard logistic satisfies Assumption 4.2 (`IsSymmUnimodalKernel`). -/
theorem isSymmUnimodalKernel_logistic : IsSymmUnimodalKernel (logisticPDFReal 0 1) :=
  symmUnimodal_of_deriv_neg
    (fun z ↦ by rw [logisticPDFReal_std_eq, logisticPDFReal_std_eq, Real.sigmoid_neg]; ring)
    (fun _ hz ↦ deriv_logisticPDFReal_std_neg hz)
    (by
      rw [show logisticPDFReal 0 1 = fun t ↦ Real.sigmoid t * (1 - Real.sigmoid t) from
        funext logisticPDFReal_std_eq]
      simpa using Real.tendsto_sigmoid_atTop.mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub Real.tendsto_sigmoid_atTop))

/-- Standard logistic is strictly positive and strictly decreasing on `[0, ∞)`. -/
theorem isStrictPosDecreasingKernel_logistic :
    IsStrictPosDecreasingKernel (logisticPDFReal 0 1) :=
  strictPosDecreasing_of_deriv_neg (logisticPDFReal_pos zero_lt_one 0)
    (by
      rw [show logisticPDFReal 0 1 = fun t ↦ Real.sigmoid t * (1 - Real.sigmoid t) from
        funext logisticPDFReal_std_eq]; fun_prop)
    (fun _ hz ↦ deriv_logisticPDFReal_std_neg hz)

end LogisticKernel

/-! ### Scaled Hyperbolic Secant Kernel -/

section HyperbolicSecantKernel

/-- Scaled hyperbolic secant density `p(z) = (1 / 2) * sech(π z / 2)` from Table 1. -/
noncomputable def scaledHyperbolicSecantPDF (z : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * (Real.cosh (Real.pi * z / 2))⁻¹

lemma scaledHyperbolicSecantPDF_def :
    scaledHyperbolicSecantPDF = fun z ↦ (2 : ℝ)⁻¹ * (Real.cosh (Real.pi * z / 2))⁻¹ := by rfl

@[simp]
lemma scaledHyperbolicSecantPDF_apply (z : ℝ) :
    scaledHyperbolicSecantPDF z = (2 : ℝ)⁻¹ * (Real.cosh (Real.pi * z / 2))⁻¹ := by rfl

lemma scaledHyperbolicSecantPDF_eq_hyperbolicSecantPDFReal (z : ℝ) :
    scaledHyperbolicSecantPDF z = (Real.pi / 2) * hyperbolicSecantPDFReal (Real.pi * z / 2) := by
  rw [scaledHyperbolicSecantPDF_apply, hyperbolicSecantPDFReal_def]
  field_simp [Real.pi_pos.ne', (Real.cosh_pos _).ne']

private lemma hasDerivAt_scaledHyperbolicSecantPDF (z : ℝ) :
    HasDerivAt scaledHyperbolicSecantPDF
      (-(Real.pi / 4) * Real.sinh (Real.pi * z / 2) / Real.cosh (Real.pi * z / 2) ^ 2) z := by
  rw [scaledHyperbolicSecantPDF_def]
  have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * t / 2) (Real.pi / 2) z :=
    (((hasDerivAt_id' z).const_mul Real.pi).div_const 2).congr_deriv (by ring)
  exact ((hlin.cosh.fun_inv (Real.cosh_pos _).ne').const_mul (2 : ℝ)⁻¹).congr_deriv (by ring)

private lemma hasDerivAt_sinh_div_cosh_sq (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sinh (Real.pi * t / 2) / Real.cosh (Real.pi * t / 2) ^ 2)
      ((Real.pi / 2) * (1 - Real.sinh (Real.pi * z / 2) ^ 2) /
        Real.cosh (Real.pi * z / 2) ^ 3) z := by
  have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * t / 2) (Real.pi / 2) z :=
    (((hasDerivAt_id' z).const_mul Real.pi).div_const 2).congr_deriv (by ring)
  refine (hlin.sinh.fun_div (hlin.cosh.fun_pow 2)
    (pow_ne_zero 2 (Real.cosh_pos _).ne')).congr_deriv ?_
  field_simp [(Real.cosh_pos (Real.pi * z / 2)).ne']
  linear_combination
    (Real.cosh (Real.pi * z / 2)) * Real.cosh_sq_sub_sinh_sq (Real.pi * z / 2)

private lemma hasDerivAt_deriv_scaledHyperbolicSecantPDF (z : ℝ) :
    HasDerivAt
      (fun t ↦ -(Real.pi / 4) * Real.sinh (Real.pi * t / 2) / Real.cosh (Real.pi * t / 2) ^ 2)
      ((Real.pi ^ 2 / 8) * (Real.sinh (Real.pi * z / 2) ^ 2 - 1) /
        Real.cosh (Real.pi * z / 2) ^ 3) z := by
  rw [show (fun t ↦ -(Real.pi / 4) * Real.sinh (Real.pi * t / 2) /
        Real.cosh (Real.pi * t / 2) ^ 2) =
      fun t ↦ -(Real.pi / 4) * (Real.sinh (Real.pi * t / 2) /
        Real.cosh (Real.pi * t / 2) ^ 2) from funext fun _ ↦ by ring]
  exact ((hasDerivAt_sinh_div_cosh_sq z).const_mul (-(Real.pi / 4))).congr_deriv (by ring)

private lemma tendsto_inv_cosh_atTop : Tendsto (fun u : ℝ ↦ (Real.cosh u)⁻¹) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun u : ℝ ↦ 2 * Real.exp (-u)) ?_
    (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul 2)
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.cosh_pos u))]
  have hle : Real.exp u / 2 ≤ Real.cosh u := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-u)]
  calc (Real.cosh u)⁻¹ ≤ (Real.exp u / 2)⁻¹ := inv_anti₀ (by positivity) hle
    _ = 2 * Real.exp (-u) := by rw [Real.exp_neg]; field_simp

private lemma tendsto_sinh_div_cosh_sq_atTop :
    Tendsto (fun u : ℝ ↦ Real.sinh u / Real.cosh u ^ 2) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun u : ℝ ↦ (Real.cosh u)⁻¹) ?_ tendsto_inv_cosh_atTop
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos (Real.cosh_pos u))]
  have habs : |Real.sinh u| ≤ Real.cosh u := abs_le.mpr
    ⟨by rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos u],
     by rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-u)]⟩
  calc |Real.sinh u| / Real.cosh u ^ 2
      ≤ Real.cosh u / Real.cosh u ^ 2 := div_le_div_of_nonneg_right habs (sq_nonneg _)
    _ = (Real.cosh u)⁻¹ := by field_simp [(Real.cosh_pos u).ne']

/-- Scaled hyperbolic secant density satisfies Assumption 4.1 (`IsFisherRegularKernel`) with
exact `I = π² / 8` and exact `K = π / 2`. -/
theorem isFisherRegularKernel_scaledHyperbolicSecant :
    IsFisherRegularKernel scaledHyperbolicSecantPDF (Real.pi ^ 2 / 8) (Real.pi / 2) := by
  rw [isFisherRegularKernel_iff]
  have hpi2_pos : 0 < Real.pi / 2 := by positivity
  have hC2 : ContDiff ℝ 2 scaledHyperbolicSecantPDF :=
    contDiff_two_of_hasDerivAt hasDerivAt_scaledHyperbolicSecantPDF
      hasDerivAt_deriv_scaledHyperbolicSecantPDF
      (Continuous.div (by fun_prop) (by fun_prop) fun z ↦ pow_ne_zero 3 (Real.cosh_pos _).ne')
  have hscale : scaledHyperbolicSecantPDF =
      fun z ↦ (Real.pi / 2) * hyperbolicSecantPDFReal ((Real.pi / 2) * z) := by
    ext z; rw [scaledHyperbolicSecantPDF_eq_hyperbolicSecantPDFReal]; ring_nf
  have hint_p : Integrable scaledHyperbolicSecantPDF volume := by
    rw [hscale]
    exact (integrable_hyperbolicSecantPDFReal.comp_mul_left' hpi2_pos.ne').const_mul _
  have hmass : ∫ z : ℝ, scaledHyperbolicSecantPDF z = 1 := by
    rw [hscale, integral_const_mul, Measure.integral_comp_mul_left _ (Real.pi / 2),
      integral_hyperbolicSecantPDFReal, abs_inv, abs_of_pos hpi2_pos, smul_eq_mul, mul_one,
      mul_inv_cancel₀ hpi2_pos.ne']
  have hscore_pt : ∀ z, (deriv scaledHyperbolicSecantPDF z) ^ 2 / scaledHyperbolicSecantPDF z =
      (Real.pi ^ 2 / 8) * Real.sinh (Real.pi * z / 2) ^ 2 / Real.cosh (Real.pi * z / 2) ^ 3 := by
    intro z; rw [(hasDerivAt_scaledHyperbolicSecantPDF z).deriv, scaledHyperbolicSecantPDF_apply]
    field_simp [(Real.cosh_pos (Real.pi * z / 2)).ne']; ring
  have hint_score : Integrable (fun z : ℝ ↦ (deriv scaledHyperbolicSecantPDF z) ^ 2 /
      scaledHyperbolicSecantPDF z) volume := by
    rw [show (fun z ↦ (deriv scaledHyperbolicSecantPDF z) ^ 2 / scaledHyperbolicSecantPDF z) = _
      from funext hscore_pt]
    refine (hint_p.const_mul (Real.pi ^ 2 / 4)).mono'
      (Continuous.div (by fun_prop) (by fun_prop)
        fun z ↦ pow_ne_zero 3 (Real.cosh_pos _).ne').aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    have hc_pos := Real.cosh_pos (Real.pi * z / 2)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), scaledHyperbolicSecantPDF_apply]
    have hsinh_le : Real.sinh (Real.pi * z / 2) ^ 2 ≤ Real.cosh (Real.pi * z / 2) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq (Real.pi * z / 2)]
    calc (Real.pi ^ 2 / 8) * Real.sinh (Real.pi * z / 2) ^ 2 / Real.cosh (Real.pi * z / 2) ^ 3
        ≤ (Real.pi ^ 2 / 8) * Real.cosh (Real.pi * z / 2) ^ 2 /
            Real.cosh (Real.pi * z / 2) ^ 3 := by gcongr
      _ = Real.pi ^ 2 / 4 * ((2 : ℝ)⁻¹ * (Real.cosh (Real.pi * z / 2))⁻¹) := by
          field_simp [hc_pos.ne']; ring
  have hlin_top : Tendsto (fun t : ℝ ↦ Real.pi * t / 2) atTop atTop :=
    (tendsto_id.const_mul_atTop Real.pi_pos).atTop_div_const (by norm_num)
  have hlin_bot : Tendsto (fun t : ℝ ↦ Real.pi * t / 2) atBot atBot :=
    (tendsto_id.const_mul_atBot Real.pi_pos).atBot_div_const (by norm_num)
  have hbot_sh : Tendsto (fun u : ℝ ↦ Real.sinh u / Real.cosh u ^ 2) atBot (𝓝 0) := by
    simpa [Function.comp_def, Real.sinh_neg, Real.cosh_neg, neg_div] using
      (tendsto_sinh_div_cosh_sq_atTop.comp tendsto_neg_atBot_atTop).neg
  have hval_score : ∫ z : ℝ, (deriv scaledHyperbolicSecantPDF z) ^ 2 /
      scaledHyperbolicSecantPDF z = Real.pi ^ 2 / 8 := by
    have hderiv_diff : ∀ z, HasDerivAt
        (fun t ↦ (Real.pi / 8) * (Real.sinh (Real.pi * t / 2) / Real.cosh (Real.pi * t / 2) ^ 2))
        ((Real.pi ^ 2 / 8) * scaledHyperbolicSecantPDF z -
          (deriv scaledHyperbolicSecantPDF z) ^ 2 / scaledHyperbolicSecantPDF z) z := fun z ↦
      ((hasDerivAt_sinh_div_cosh_sq z).const_mul (Real.pi / 8)).congr_deriv (by
        rw [hscore_pt z, scaledHyperbolicSecantPDF_apply]
        field_simp [(Real.cosh_pos (Real.pi * z / 2)).ne']
        nlinarith [Real.cosh_sq_sub_sinh_sq (Real.pi * z / 2)])
    have hzero := integral_of_hasDerivAt_of_tendsto hderiv_diff
      ((hint_p.const_mul _).sub hint_score)
      (by simpa using (hbot_sh.comp hlin_bot).const_mul (Real.pi / 8))
      (by simpa using (tendsto_sinh_div_cosh_sq_atTop.comp hlin_top).const_mul (Real.pi / 8))
    rw [sub_self, integral_sub (hint_p.const_mul _) hint_score, integral_const_mul, hmass,
      mul_one] at hzero; linarith
  set u0 : ℝ := Real.log (1 + Real.sqrt 2)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hu0_pos : 0 < u0 := Real.log_pos (by linarith)
  have hsinh_u0 : Real.sinh u0 = 1 := by
    rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp [(by positivity : 1 + Real.sqrt 2 ≠ 0)]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hcosh_u0_sq : Real.cosh u0 ^ 2 = 2 := by
    have h := Real.cosh_sq_sub_sinh_sq u0; rw [hsinh_u0] at h; linarith
  set a : ℝ := 2 / Real.pi * u0
  have ha_mul : Real.pi * a / 2 = u0 := by simp only [a]; field_simp [Real.pi_pos.ne']
  have h2eq := iteratedDeriv_two_eq hasDerivAt_scaledHyperbolicSecantPDF
    hasDerivAt_deriv_scaledHyperbolicSecantPDF
  have htend' : Tendsto (deriv scaledHyperbolicSecantPDF) atTop (𝓝 0) := by
    rw [show deriv scaledHyperbolicSecantPDF = fun t ↦
        -(Real.pi / 4) * (Real.sinh (Real.pi * t / 2) / Real.cosh (Real.pi * t / 2) ^ 2) from
      funext fun t ↦ by rw [(hasDerivAt_scaledHyperbolicSecantPDF t).deriv]; ring]
    simpa using (tendsto_sinh_div_cosh_sq_atTop.comp hlin_top).const_mul (-(Real.pi / 4))
  have hKpair := integrable_and_integral_abs_iteratedDeriv_two_of_even (a := a)
    (mul_pos (div_pos (by norm_num) Real.pi_pos) hu0_pos) hC2
    (fun z ↦ by simp [scaledHyperbolicSecantPDF_apply, neg_div, Real.cosh_neg])
    (fun z hz ↦ by
      rw [h2eq]
      have hpos : 0 < Real.sinh (Real.pi * z / 2) := Real.sinh_pos_iff.mpr (by positivity [hz.1])
      have hlt : Real.sinh (Real.pi * z / 2) < 1 := by
        rw [← hsinh_u0, ← ha_mul]; exact Real.sinh_strictMono (by gcongr; exact hz.2)
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith))
        (pow_nonneg (Real.cosh_pos _).le 3))
    (fun z hz ↦ by
      rw [h2eq]
      have hgt : 1 < Real.sinh (Real.pi * z / 2) := by
        rw [← hsinh_u0, ← ha_mul]; exact Real.sinh_strictMono (by gcongr; exact hz.out)
      exact div_nonneg (mul_nonneg (by positivity) (by nlinarith))
        (pow_nonneg (Real.cosh_pos _).le 3)) htend'
  have hKeq : -4 * deriv scaledHyperbolicSecantPDF a = Real.pi / 2 := by
    rw [(hasDerivAt_scaledHyperbolicSecantPDF a).deriv, ha_mul, hsinh_u0, hcosh_u0_sq]; ring
  refine ⟨hC2, fun z ↦ by rw [scaledHyperbolicSecantPDF_apply]; positivity, hint_p, hmass,
    by positivity, hint_score, hval_score, by positivity, hKpair.1, hKpair.2.trans hKeq⟩

private lemma deriv_scaledHyperbolicSecantPDF_neg {z : ℝ} (hz : 0 < z) :
    deriv scaledHyperbolicSecantPDF z < 0 := by
  rw [(hasDerivAt_scaledHyperbolicSecantPDF z).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by linarith [Real.pi_pos]) (Real.sinh_pos_iff.mpr (by positivity)))
    (sq_pos_of_pos (Real.cosh_pos _))

/-- Scaled hyperbolic secant satisfies Assumption 4.2 (`IsSymmUnimodalKernel`). -/
theorem isSymmUnimodalKernel_scaledHyperbolicSecant :
    IsSymmUnimodalKernel scaledHyperbolicSecantPDF :=
  symmUnimodal_of_deriv_neg
    (fun z ↦ by simp [scaledHyperbolicSecantPDF_apply, neg_div, Real.cosh_neg])
    (fun _ hz ↦ deriv_scaledHyperbolicSecantPDF_neg hz)
    (by
      rw [scaledHyperbolicSecantPDF_def]
      simpa using (tendsto_inv_cosh_atTop.comp
        ((tendsto_id.const_mul_atTop Real.pi_pos).atTop_div_const (by norm_num))).const_mul _)

/-- Scaled hyperbolic secant is strictly positive and strictly decreasing on `[0, ∞)`. -/
theorem isStrictPosDecreasingKernel_scaledHyperbolicSecant :
    IsStrictPosDecreasingKernel scaledHyperbolicSecantPDF :=
  strictPosDecreasing_of_deriv_neg (fun z ↦ by rw [scaledHyperbolicSecantPDF_apply]; positivity)
    (by
      rw [scaledHyperbolicSecantPDF_def]
      exact continuous_const.mul (Continuous.inv₀ (by fun_prop) fun z ↦ (Real.cosh_pos _).ne'))
    (fun _ hz ↦ deriv_scaledHyperbolicSecantPDF_neg hz)

end HyperbolicSecantKernel

end Papers.arxiv_2605_27316
