module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Cheng, Baixiang Wu, Jun Xian, "Stable
   phase retrieval from short-time linear canonical transforms of signals in Gaussian
   shift-invariant spaces", arXiv:2605.07842, https://arxiv.org/abs/2605.07842. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Distribution.SchwartzSpace.FourierContourShift
public import Papers.arxiv_2605_07842.JacobiTheta

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Fourier.Continuous

/-!
# Explicit Dual Generators, Contour-Shift Decay, and Shift-Sum Bounds

This module establishes the explicit dual generators `φ̃_ξ` and `φ̃`, their Fourier transforms
(Proposition 2.2 / Lemma A.1), and Cauchy contour-shift exponential decay (Eq. (21)) via
`Complex.integral_mul_exp_shift_im_of_differentiableOn` for `arXiv:2605.07842`.

## Main declarations

* `continuous_lambdaFun`, `lambdaFun_neg`, `fourierInv_lambdaFun_eq_fourier`,
  `fourierInv_lambdaFun_im_eq_zero`, `norm_lambdaFun_le`, `integrable_lambdaFun`,
  `memLp_two_lambdaFun`, `memLp_two_fourierInv_lambdaFun`
* `dualTensorGaussian`, `dualTensorGaussian_im_eq_zero`, `memLp_two_dualTensorGaussian`,
  `dualGaussian`, `dualGaussian_im_eq_zero`, `memLp_two_dualGaussian`
* `dualDecayRate`, `dualDecayRate_pos`, `thetaStripLower`, `thetaStripLower_spec`,
  `dualDecayConst`, `dualDecayConst_pos`, `norm_fourierInv_lambdaFun_le`,
  `integrable_fourierInv_lambdaFun`, `integrable_dualTensorGaussian`, `integrable_dualGaussian`,
  `norm_dualTensorGaussian_le`, `norm_dualGaussian_le`
* `fourier_dualTensorGaussian`, `fourier_dualGaussian`

## Source correspondence

Corresponds to Section 2 (Subsection 2.2, Proposition 2.2, Eq. (10)--(11)), Section 4 (Eq. (21)),
and Appendix A.1 (Lemma A.1) of `stlct_pr_arXiv.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal FourierTransform Real InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2605_07842

/-! ### Explicit Dual Generators `φ̃_ξ` and `φ̃` and `L¹`/`L²` Regularity -/

/-- Explicit dual generator `φ̃_ξ` of `φ_ξ` with step `β / 2`:
`φ̃_ξ(t) = √2 exp(ξ² / (4 σ²)) (𝓕⁻¹ Λ)(t - ξ / 2)`. -/
def dualTensorGaussian (σ β ξ t : ℝ) : ℂ :=
  ((Real.sqrt 2 * Real.exp (ξ ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) *
    (𝓕⁻ (lambdaFun σ β)) (t - ξ / 2)

theorem dualTensorGaussian_def (σ β ξ t : ℝ) :
    dualTensorGaussian σ β ξ t =
      ((Real.sqrt 2 * Real.exp (ξ ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) *
        (𝓕⁻ (lambdaFun σ β)) (t - ξ / 2) := by rfl

@[simp, grind =]
theorem dualTensorGaussian_apply (σ β ξ t : ℝ) :
    dualTensorGaussian σ β ξ t =
      ((Real.sqrt 2 * Real.exp (ξ ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) *
        (𝓕⁻ (lambdaFun σ β)) (t - ξ / 2) := by rfl

/-- Explicit dual generator `φ̃` of the Gaussian generator `φ` with step `β`, realized via
`dualTensorGaussian (√2 * σ) (2 * β) 0`. -/
def dualGaussian (σ β t : ℝ) : ℂ :=
  dualTensorGaussian (Real.sqrt 2 * σ) (2 * β) 0 t

theorem dualGaussian_def (σ β t : ℝ) :
    dualGaussian σ β t = dualTensorGaussian (Real.sqrt 2 * σ) (2 * β) 0 t := by rfl

@[simp, grind =]
theorem dualGaussian_apply (σ β t : ℝ) :
    dualGaussian σ β t = dualTensorGaussian (Real.sqrt 2 * σ) (2 * β) 0 t := by rfl

/-- Continuity of `lambdaFun σ β` on `ℝ` for `σ > 0` and `β > 0`. -/
@[fun_prop]
theorem continuous_lambdaFun {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    Continuous (lambdaFun σ β) := by
  have hc0 : 0 < Real.exp (-β ^ 2 / (8 * σ ^ 2)) := Real.exp_pos _
  have hc1 : Real.exp (-β ^ 2 / (8 * σ ^ 2)) < 1 :=
    Real.exp_lt_one_iff.mpr (by rw [neg_div, neg_lt_zero]; positivity)
  have hden_cont : Continuous (fun t : ℝ ↦ jacobiThetaThree ((Real.pi * β * t / 2 : ℝ) : ℂ)
      (Real.exp (-β ^ 2 / (8 * σ ^ 2)))) :=
    (differentiable_jacobiThetaThree hc0 hc1).continuous.comp (by fun_prop)
  have hfn : lambdaFun σ β = fun t : ℝ ↦
      ((Real.exp (-Real.pi ^ 2 * σ ^ 2 * t ^ 2) : ℝ) : ℂ) /
        jacobiThetaThree ((Real.pi * β * t / 2 : ℝ) : ℂ) (Real.exp (-β ^ 2 / (8 * σ ^ 2))) := by
    funext t; rw [lambdaFun_apply, show (β / 2 * Real.pi * t : ℝ) = Real.pi * β * t / 2 by ring]
  rw [hfn]
  exact Continuous.div (by fun_prop) hden_cont fun t ↦
    jacobiThetaThree_ne_zero_of_real (Real.pi * β * t / 2) hc0 hc1

/-- Evenness `lambdaFun σ β (-t) = lambdaFun σ β t`. -/
theorem lambdaFun_neg (σ β t : ℝ) :
    lambdaFun σ β (-t) = lambdaFun σ β t := by
  rw [lambdaFun_apply, lambdaFun_apply]
  have h1 : -Real.pi ^ 2 * σ ^ 2 * (-t) ^ 2 = -Real.pi ^ 2 * σ ^ 2 * t ^ 2 := by ring
  have h2 : jacobiThetaThree ((β / 2 * Real.pi * (-t) : ℝ) : ℂ) (Real.exp (-β ^ 2 / (8 * σ ^ 2))) =
      jacobiThetaThree ((β / 2 * Real.pi * t : ℝ) : ℂ) (Real.exp (-β ^ 2 / (8 * σ ^ 2))) := by
    rw [jacobiThetaThree_apply, jacobiThetaThree_apply, ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    rw [Equiv.neg_apply, Int.natAbs_neg]; congr 2; push_cast; ring
  rw [h1, h2]

/-- Fourier and inverse Fourier transforms of `lambdaFun σ β` coincide everywhere:
`𝓕⁻ (lambdaFun σ β) t = 𝓕 (lambdaFun σ β) t`. -/
theorem fourierInv_lambdaFun_eq_fourier (σ β t : ℝ) :
    (𝓕⁻ (lambdaFun σ β)) t = 𝓕 (lambdaFun σ β) t := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_eq', Real.fourier_eq',
    ← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  dsimp only; simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  rw [lambdaFun_neg]; congr 2; push_cast; ring

/-- Reality of `(𝓕⁻ (lambdaFun σ β)) t` for all `σ, β, t : ℝ`. -/
theorem fourierInv_lambdaFun_im_eq_zero (σ β t : ℝ) :
    ((𝓕⁻ (lambdaFun σ β)) t).im = 0 := by
  rw [← Complex.conj_eq_iff_im, fourierInv_lambdaFun_eq_fourier, Real.fourier_eq',
    ← integral_conj, ← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  dsimp only
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial, map_mul, ← Complex.exp_conj]
  rw [lambdaFun_neg, Complex.conj_eq_iff_im.mpr (lambdaFun_im_eq_zero σ β s)]
  congr 1; congr 1
  simp only [Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

/-- Reality of `dualTensorGaussian σ β ξ t`. -/
theorem dualTensorGaussian_im_eq_zero (σ β ξ t : ℝ) :
    (dualTensorGaussian σ β ξ t).im = 0 := by
  rw [dualTensorGaussian_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    fourierInv_lambdaFun_im_eq_zero, mul_zero, zero_mul, add_zero]

/-- Conjugate invariance of `dualTensorGaussian σ β ξ t`. -/
theorem star_dualTensorGaussian (σ β ξ t : ℝ) :
    star (dualTensorGaussian σ β ξ t) = dualTensorGaussian σ β ξ t := by
  rw [Complex.star_def, Complex.conj_eq_iff_im.mpr (dualTensorGaussian_im_eq_zero σ β ξ t)]

/-- Reality of `dualGaussian σ β t`. -/
theorem dualGaussian_im_eq_zero (σ β t : ℝ) :
    (dualGaussian σ β t).im = 0 :=
  dualTensorGaussian_im_eq_zero _ _ _ _

/-- Pointwise Gaussian upper bound for `lambdaFun σ β`. -/
theorem norm_lambdaFun_le {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (t : ℝ) :
    ‖lambdaFun σ β t‖ ≤
      (jacobiThetaThree ((Real.pi / 2 : ℝ) : ℂ) (Real.exp (-β ^ 2 / (8 * σ ^ 2)))).re⁻¹ *
        Real.exp (-Real.pi ^ 2 * σ ^ 2 * t ^ 2) := by
  let c : ℝ := Real.exp (-β ^ 2 / (8 * σ ^ 2))
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : c < 1 := Real.exp_lt_one_iff.mpr (by rw [neg_div, neg_lt_zero]; positivity)
  have hm0 : 0 < (jacobiThetaThree ((Real.pi / 2 : ℝ) : ℂ) c).re :=
    jacobiThetaThree_re_pos (Real.pi / 2) hc0 hc1
  have hle := jacobiThetaThree_pi_div_two_le (Real.pi * β * t / 2) hc0 hc1
  have hden_norm : (jacobiThetaThree ((Real.pi / 2 : ℝ) : ℂ) c).re ≤
      ‖jacobiThetaThree ((Real.pi * β * t / 2 : ℝ) : ℂ) c‖ := by
    have hre_le := Complex.abs_re_le_norm (jacobiThetaThree ((Real.pi * β * t / 2 : ℝ) : ℂ) c)
    rw [abs_of_pos (hm0.trans_le hle)] at hre_le
    exact hle.trans hre_le
  rw [lambdaFun_apply, show (β / 2 * Real.pi * t : ℝ) = Real.pi * β * t / 2 by ring,
    norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hm0 hden_norm) (Real.exp_nonneg _)

/-- `L¹(ℝ)` integrability of `lambdaFun σ β` for `σ > 0` and `β > 0`. -/
theorem integrable_lambdaFun {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    Integrable (lambdaFun σ β) volume := by
  have hb : (0 : ℝ) < Real.pi ^ 2 * σ ^ 2 := by positivity
  have hdom := (integrable_exp_neg_mul_sq hb).const_mul
    (jacobiThetaThree ((Real.pi / 2 : ℝ) : ℂ) (Real.exp (-β ^ 2 / (8 * σ ^ 2)))).re⁻¹
  refine hdom.mono' (continuous_lambdaFun hσ hβ).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  simpa only [neg_mul] using norm_lambdaFun_le hσ hβ t

/-- `L²(ℝ)` membership of `lambdaFun σ β` for `σ > 0` and `β > 0`. -/
theorem memLp_two_lambdaFun {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    MemLp (lambdaFun σ β) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm
    (continuous_lambdaFun hσ hβ).aestronglyMeasurable).mpr ?_
  let mθ : ℝ := (jacobiThetaThree ((Real.pi / 2 : ℝ) : ℂ) (Real.exp (-β ^ 2 / (8 * σ ^ 2)))).re
  have hb : (0 : ℝ) < 2 * Real.pi ^ 2 * σ ^ 2 := by positivity
  have hdom : Integrable (fun t : ℝ ↦ mθ⁻¹ ^ 2 * Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2) * t ^ 2))
      volume := (integrable_exp_neg_mul_sq hb).const_mul _
  refine hdom.mono' ((continuous_lambdaFun hσ hβ).norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hle : ‖lambdaFun σ β t‖ ^ 2 ≤
      (mθ⁻¹ * Real.exp (-Real.pi ^ 2 * σ ^ 2 * t ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_lambdaFun_le hσ hβ t) 2
  refine hle.trans_eq ?_
  rw [mul_pow, ← Real.exp_nat_mul]; congr 1; congr 1; norm_num; ring

/-- `L²(ℝ)` membership of `𝓕 (lambdaFun σ β)` for `σ > 0` and `β > 0`. -/
theorem memLp_two_fourier_lambdaFun {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    MemLp (𝓕 (lambdaFun σ β)) 2 volume :=
  (integrable_lambdaFun hσ hβ).memLp_fourier_two (memLp_two_lambdaFun hσ hβ)

/-- `L²(ℝ)` membership of `𝓕⁻ (lambdaFun σ β)` for `σ > 0` and `β > 0`. -/
theorem memLp_two_fourierInv_lambdaFun {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    MemLp (𝓕⁻ (lambdaFun σ β)) 2 volume := by
  have hfn : (𝓕⁻ (lambdaFun σ β)) = 𝓕 (lambdaFun σ β) :=
    funext (fourierInv_lambdaFun_eq_fourier σ β)
  rw [hfn]
  exact memLp_two_fourier_lambdaFun hσ hβ

/-- `L²(ℝ)` membership of `dualTensorGaussian σ β ξ` for `σ > 0`, `β > 0`, and `ξ : ℝ`. -/
theorem memLp_two_dualTensorGaussian {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (ξ : ℝ) :
    MemLp (dualTensorGaussian σ β ξ) 2 volume := by
  have hsh : MemLp (fun t : ℝ ↦ (𝓕⁻ (lambdaFun σ β)) (t - ξ / 2)) 2 volume :=
    (memLp_two_fourierInv_lambdaFun hσ hβ).comp_measurePreserving
      (measurePreserving_sub_right volume (ξ / 2))
  have hfn : dualTensorGaussian σ β ξ = fun t : ℝ ↦
      ((Real.sqrt 2 * Real.exp (ξ ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) *
        (𝓕⁻ (lambdaFun σ β)) (t - ξ / 2) :=
    funext fun t ↦ dualTensorGaussian_apply σ β ξ t
  rw [hfn]
  exact hsh.const_mul ((Real.sqrt 2 * Real.exp (ξ ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ)

/-- `L²(ℝ)` membership of `dualGaussian σ β` for `σ > 0` and `β > 0`. -/
theorem memLp_two_dualGaussian {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    MemLp (dualGaussian σ β) 2 volume :=
  memLp_two_dualTensorGaussian (by positivity) (by positivity) 0

/-! ### Exponential Decay of `𝓕⁻¹ Λ`, `φ̃_ξ`, and `φ̃` (Eq. (21)) -/

/-- Decay rate `ν(σ, β) = β / (16 σ²)` for the dual generator (Eq. (21)). -/
def dualDecayRate (σ β : ℝ) : ℝ := β / (16 * σ ^ 2)

theorem dualDecayRate_def (σ β : ℝ) : dualDecayRate σ β = β / (16 * σ ^ 2) := by rfl

/-- Strict positivity of `dualDecayRate σ β` for `σ > 0` and `β > 0`. -/
theorem dualDecayRate_pos {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    0 < dualDecayRate σ β := by rw [dualDecayRate_def]; positivity

/-- Uniform strip lower bound `m_θ(σ, β) > 0` for `ϑ₃((β / 2) π z, exp(-β² / (8 σ²)))`
on the strip `|z.im| ≤ β / (16 π σ²)`. -/
def thetaStripLower (σ β : ℝ) : ℝ :=
  stripThetaConst (Real.exp (-β ^ 2 / (8 * σ ^ 2)))

theorem thetaStripLower_def (σ β : ℝ) :
    thetaStripLower σ β = stripThetaConst (Real.exp (-β ^ 2 / (8 * σ ^ 2))) := by rfl

/-- Strict positivity and strip lower-bound property of `thetaStripLower σ β`. -/
theorem thetaStripLower_spec {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    0 < thetaStripLower σ β ∧
      ∀ z : ℂ, |z.im| ≤ β / (16 * Real.pi * σ ^ 2) →
        thetaStripLower σ β ≤
          ‖jacobiThetaThree ((Real.pi * β / 2 : ℝ) * z) (Real.exp (-β ^ 2 / (8 * σ ^ 2)))‖ := by
  let c : ℝ := Real.exp (-β ^ 2 / (8 * σ ^ 2))
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : c < 1 := Real.exp_lt_one_iff.mpr (by rw [neg_div, neg_lt_zero]; positivity)
  have hlog : -Real.log c / 4 = β ^ 2 / (32 * σ ^ 2) := by
    dsimp only [c]; rw [Real.log_exp]; ring
  obtain ⟨hmpos, hm⟩ := norm_jacobiThetaThree_strip_pos hc0 hc1
  refine ⟨hmpos, fun z hz ↦ hm ((Real.pi * β / 2 : ℝ) * z) ?_⟩
  have him : ((Real.pi * β / 2 : ℝ) * z).im = (Real.pi * β / 2) * z.im := by simp
  rw [him, abs_mul, abs_of_pos (by positivity), hlog]
  calc (Real.pi * β / 2) * |z.im|
      ≤ (Real.pi * β / 2) * (β / (16 * Real.pi * σ ^ 2)) :=
        mul_le_mul_of_nonneg_left hz (by positivity)
    _ = β ^ 2 / (32 * σ ^ 2) := by field_simp [Real.pi_ne_zero]; ring

/-- Explicit amplitude constant `K(σ, β)` in the exponential decay bound
`‖(𝓕⁻¹ Λ)(t)‖ ≤ K(σ, β) exp(-ν(σ, β) |t|)` (Eq. (21)). -/
def dualDecayConst (σ β : ℝ) : ℝ :=
  Real.exp (β ^ 2 / (1024 * σ ^ 2)) / (Real.sqrt Real.pi * σ * thetaStripLower σ β)

theorem dualDecayConst_def (σ β : ℝ) :
    dualDecayConst σ β =
      Real.exp (β ^ 2 / (1024 * σ ^ 2)) / (Real.sqrt Real.pi * σ * thetaStripLower σ β) := by
  rfl

/-- Strict positivity of `dualDecayConst σ β` for `σ > 0` and `β > 0`. -/
theorem dualDecayConst_pos {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    0 < dualDecayConst σ β := by
  rw [dualDecayConst_def]
  exact div_pos (Real.exp_pos _) (mul_pos (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) hσ)
    (thetaStripLower_spec hσ hβ).1)

private lemma integrable_exp_neg_mul_abs {ν : ℝ} (hν : 0 < ν) :
    Integrable (fun t : ℝ ↦ Real.exp (-ν * |t|)) volume := by
  have h1 : Integrable (fun t : ℝ ↦ (Set.Iic (0 : ℝ)).indicator (fun x ↦ Real.exp (ν * x)) t)
      volume := (integrable_indicator_iff measurableSet_Iic).mpr (integrableOn_exp_mul_Iic hν 0)
  have h2 : Integrable (fun t : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator (fun x ↦ Real.exp (-ν * x)) t)
      volume := (integrable_indicator_iff measurableSet_Ioi).mpr
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hν) 0)
  refine (h1.add h2).congr (Eventually.of_forall fun t ↦ ?_)
  dsimp only [Pi.add_apply]
  by_cases ht : t ≤ 0
  · simp [ht, abs_of_nonpos ht]
  · have ht' : 0 < t := lt_of_not_ge ht
    simp [ht, ht', abs_of_pos ht']

/-- **Exponential decay of `𝓕⁻¹ Λ` (Eq. (21))**: for all `σ > 0`, `β > 0`, and `t : ℝ`,
`‖(𝓕⁻¹ Λ)(t)‖ ≤ K(σ, β) exp(-ν(σ, β) |t|)`. -/
theorem norm_fourierInv_lambdaFun_le {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (t : ℝ) :
    ‖(𝓕⁻ (lambdaFun σ β)) t‖ ≤ dualDecayConst σ β * Real.exp (-dualDecayRate σ β * |t|) := by
  let c : ℝ := Real.exp (-β ^ 2 / (8 * σ ^ 2))
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : c < 1 := Real.exp_lt_one_iff.mpr (by rw [neg_div, neg_lt_zero]; positivity)
  let Y : ℝ := β / (16 * Real.pi * σ ^ 2)
  have hY : 0 < Y := by positivity
  let y₀ : ℝ := β / (32 * Real.pi * σ ^ 2)
  have hy₀_pos : 0 < y₀ := by positivity
  have hy₀_lt : y₀ ≤ Y := by
    dsimp only [y₀, Y]
    exact div_le_div_of_nonneg_left hβ.le (by positivity)
      (by nlinarith [Real.pi_pos, sq_pos_of_pos hσ])
  obtain ⟨hmθ_pos, hmθ_bound⟩ := thetaStripLower_spec hσ hβ
  let mθ : ℝ := thetaStripLower σ β
  let η : ℝ := if 0 ≤ t then y₀ else -y₀
  have hη_abs : |η| = y₀ := by dsimp only [η]; split_ifs <;> simp [abs_of_pos hy₀_pos]
  have hy_mem_le {y : ℝ} (hy : y ∈ Set.uIcc 0 η) : |y| ≤ y₀ := by
    rw [← hη_abs]
    rcases Set.mem_uIcc.mp hy with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h1)]; exact h1
    · rw [abs_of_nonpos h0, abs_of_nonpos (h1.trans h0)]; linarith
  have hlam_diff : DifferentiableOn ℂ (complexLambda σ β) (Set.univ ×ℂ Set.uIcc 0 η) := by
    intro z hz
    have hzim : |z.im| ≤ Y := (hy_mem_le (Complex.mem_reProdIm.mp hz).2).trans hy₀_lt
    have hden_ne : jacobiThetaThree ((Real.pi * β / 2 : ℝ) * z) c ≠ 0 :=
      norm_pos_iff.mp (hmθ_pos.trans_le (hmθ_bound z hzim))
    have hnum_diff : DifferentiableAt ℂ
        (fun w : ℂ ↦ Complex.exp (-Real.pi ^ 2 * (σ : ℂ) ^ 2 * w ^ 2)) z := by fun_prop
    have hden_diff : DifferentiableAt ℂ
        (fun w : ℂ ↦ jacobiThetaThree ((Real.pi * β / 2 : ℝ) * w) c) z :=
      (differentiable_jacobiThetaThree hc0 hc1).differentiableAt.comp z (by fun_prop)
    have heq : complexLambda σ β = fun w : ℂ ↦
        Complex.exp (-Real.pi ^ 2 * (σ : ℂ) ^ 2 * w ^ 2) /
          jacobiThetaThree ((Real.pi * β / 2 : ℝ) * w) c :=
      funext fun w ↦ complexLambda_apply σ β w
    rw [heq]
    exact (hnum_diff.div hden_diff hden_ne).differentiableWithinAt
  have hline_norm (x y : ℝ) (hy : |y| ≤ y₀) :
      ‖complexLambda σ β ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        (Real.exp (Real.pi ^ 2 * σ ^ 2 * y ^ 2) / mθ) *
          Real.exp (-Real.pi ^ 2 * σ ^ 2 * x ^ 2) := by
    let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    have hzim : |z.im| ≤ Y := by
      have him : z.im = y := by dsimp only [z]; simp
      rw [him]; exact hy.trans hy₀_lt
    have hden : mθ ≤ ‖jacobiThetaThree ((Real.pi * β / 2 : ℝ) * z) c‖ := hmθ_bound z hzim
    have hnum : ‖Complex.exp (-Real.pi ^ 2 * (σ : ℂ) ^ 2 * z ^ 2)‖ =
        Real.exp (Real.pi ^ 2 * σ ^ 2 * y ^ 2) * Real.exp (-Real.pi ^ 2 * σ ^ 2 * x ^ 2) := by
      have hexp : -Real.pi ^ 2 * (σ : ℂ) ^ 2 * z ^ 2 =
          ((Real.pi ^ 2 * σ ^ 2 * y ^ 2 + (-Real.pi ^ 2 * σ ^ 2 * x ^ 2) : ℝ) : ℂ) +
          ((-2 * Real.pi ^ 2 * σ ^ 2 * x * y : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [z, sq] <;> ring
      rw [hexp, Complex.exp_add, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
        Real.exp_add]
    rw [complexLambda_apply, norm_div, hnum]
    calc Real.exp (Real.pi ^ 2 * σ ^ 2 * y ^ 2) * Real.exp (-Real.pi ^ 2 * σ ^ 2 * x ^ 2) /
          ‖jacobiThetaThree ((Real.pi * β / 2 : ℝ) * z) c‖
        = (Real.exp (Real.pi ^ 2 * σ ^ 2 * y ^ 2) /
            ‖jacobiThetaThree ((Real.pi * β / 2 : ℝ) * z) c‖) *
            Real.exp (-Real.pi ^ 2 * σ ^ 2 * x ^ 2) := by ring
      _ ≤ (Real.exp (Real.pi ^ 2 * σ ^ 2 * y ^ 2) / mθ) *
            Real.exp (-Real.pi ^ 2 * σ ^ 2 * x ^ 2) := by
          gcongr
  let a : ℝ := Real.pi ^ 2 * σ ^ 2
  have ha : 0 < a := by positivity
  let C : ℝ := (Real.exp (a * y₀ ^ 2) / mθ) * (1 + 1 / a)
  have hbound : ∀ x : ℝ, ∀ y ∈ Set.uIcc 0 η,
      ‖complexLambda σ β ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / (1 + x ^ 2) := by
    intro x y hy
    have hy0 := hy_mem_le hy
    have hy2 : y ^ 2 ≤ y₀ ^ 2 := by rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg _) hy0 2
    have h1x2 : (1 + x ^ 2) * Real.exp (-a * x ^ 2) ≤ 1 + 1 / a := by
      have hexp_ge : a * x ^ 2 + 1 ≤ Real.exp (a * x ^ 2) := Real.add_one_le_exp (a * x ^ 2)
      have hx2_le : x ^ 2 * Real.exp (-a * x ^ 2) ≤ 1 / a := by
        have hm1 : (a * x ^ 2) * Real.exp (-a * x ^ 2) ≤ 1 := by
          calc (a * x ^ 2) * Real.exp (-a * x ^ 2)
              ≤ (a * x ^ 2 + 1) * Real.exp (-a * x ^ 2) :=
                mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
            _ ≤ Real.exp (a * x ^ 2) * Real.exp (-a * x ^ 2) :=
                mul_le_mul_of_nonneg_right hexp_ge (Real.exp_nonneg _)
            _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        rw [le_div_iff₀ ha]
        linarith [show x ^ 2 * Real.exp (-a * x ^ 2) * a = (a * x ^ 2) * Real.exp (-a * x ^ 2) by
          ring]
      have h1_le : Real.exp (-a * x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
      linarith [show (1 + x ^ 2) * Real.exp (-a * x ^ 2) =
        Real.exp (-a * x ^ 2) + x ^ 2 * Real.exp (-a * x ^ 2) by ring]
    have hexp_le : Real.exp (-a * x ^ 2) ≤ (1 + 1 / a) / (1 + x ^ 2) :=
      (le_div_iff₀ (by positivity : 0 < 1 + x ^ 2)).mpr
        (by linarith [mul_comm (1 + x ^ 2) (Real.exp (-a * x ^ 2))])
    have hline_a : ‖complexLambda σ β ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        (Real.exp (a * y ^ 2) / mθ) * Real.exp (-a * x ^ 2) := by
      dsimp only [a]; convert hline_norm x y hy0 using 3; ring
    calc ‖complexLambda σ β ((x : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ (Real.exp (a * y ^ 2) / mθ) * Real.exp (-a * x ^ 2) := hline_a
      _ ≤ (Real.exp (a * y₀ ^ 2) / mθ) * Real.exp (-a * x ^ 2) := by gcongr
      _ ≤ (Real.exp (a * y₀ ^ 2) / mθ) * ((1 + 1 / a) / (1 + x ^ 2)) := by gcongr
      _ = C / (1 + x ^ 2) := by dsimp only [C]; ring
  have hshift := Complex.integral_mul_exp_shift_im_of_differentiableOn hlam_diff hbound (x := t)
  have hinv_eq : (𝓕⁻ (lambdaFun σ β)) t =
      ∫ x : ℝ, complexLambda σ β ((x : ℂ) + (η : ℂ) * Complex.I) *
        Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * ((x : ℂ) + (η : ℂ) * Complex.I)) := by
    have hlhs : (𝓕⁻ (lambdaFun σ β)) t =
        ∫ x : ℝ, complexLambda σ β (x : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (x : ℂ)) := by
      rw [Real.fourierInv_eq']
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [complexLambda_ofReal, smul_eq_mul, RCLike.inner_apply, conj_trivial, mul_comm]
      congr 2; push_cast; ring
    exact hlhs.trans hshift
  rw [hinv_eq]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hline_prod (x : ℝ) :
      ‖complexLambda σ β ((x : ℂ) + (η : ℂ) * Complex.I) *
          Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * ((x : ℂ) + (η : ℂ) * Complex.I))‖ ≤
        (Real.exp (-2 * Real.pi * t * η + a * η ^ 2) / mθ) * Real.exp (-a * x ^ 2) := by
    have hexp_norm :
        ‖Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * ((x : ℂ) + (η : ℂ) * Complex.I))‖ =
          Real.exp (-2 * Real.pi * t * η) := by
      have harg : 2 * Real.pi * Complex.I * (t : ℂ) * ((x : ℂ) + (η : ℂ) * Complex.I) =
          ((-2 * Real.pi * t * η : ℝ) : ℂ) + ((2 * Real.pi * t * x : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [harg, Complex.exp_add, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hline_η : ‖complexLambda σ β ((x : ℂ) + (η : ℂ) * Complex.I)‖ ≤
        (Real.exp (a * η ^ 2) / mθ) * Real.exp (-a * x ^ 2) := by
      dsimp only [a]; convert hline_norm x η (hη_abs ▸ le_rfl) using 3; ring
    rw [norm_mul, hexp_norm]
    calc ‖complexLambda σ β ((x : ℂ) + (η : ℂ) * Complex.I)‖ * Real.exp (-2 * Real.pi * t * η)
        ≤ ((Real.exp (a * η ^ 2) / mθ) * Real.exp (-a * x ^ 2)) *
            Real.exp (-2 * Real.pi * t * η) :=
          mul_le_mul_of_nonneg_right hline_η (Real.exp_nonneg _)
      _ = (Real.exp (-2 * Real.pi * t * η + a * η ^ 2) / mθ) * Real.exp (-a * x ^ 2) := by
          rw [Real.exp_add]; ring
  have hint_g : Integrable (fun x : ℝ ↦ Real.exp (-a * x ^ 2)) volume := by
    simpa only [neg_mul] using integrable_exp_neg_mul_sq ha
  have hline_const :
      (∫ x : ℝ, ‖complexLambda σ β ((x : ℂ) + (η : ℂ) * Complex.I) *
          Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * ((x : ℂ) + (η : ℂ) * Complex.I))‖) ≤
        (Real.exp (-2 * Real.pi * t * η + a * η ^ 2) / mθ) *
          ∫ x : ℝ, Real.exp (-a * x ^ 2) := by
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hint_g.const_mul _) (Eventually.of_forall hline_prod)
  have hgauss : ∫ x : ℝ, Real.exp (-a * x ^ 2) = 1 / (Real.sqrt Real.pi * σ) := by
    have hg0 := integral_gaussian a
    have hpi_eq : Real.pi / a = (Real.sqrt Real.pi * σ)⁻¹ ^ 2 := by
      dsimp only [a]; rw [inv_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
      field_simp [Real.pi_ne_zero]
    simpa only [neg_mul] using hg0 |>.trans (by rw [hpi_eq, Real.sqrt_sq (by positivity), one_div])
  have htη : -2 * Real.pi * t * η = -dualDecayRate σ β * |t| := by
    dsimp only [η, y₀]; rw [dualDecayRate_def]
    split_ifs with ht
    · rw [abs_of_nonneg ht]; field_simp [Real.pi_ne_zero]; ring
    · rw [abs_of_neg (not_le.mp ht)]; field_simp [Real.pi_ne_zero]; ring
  have hη2 : a * η ^ 2 = β ^ 2 / (1024 * σ ^ 2) := by
    have hsq : η ^ 2 = y₀ ^ 2 := by rw [← sq_abs η, hη_abs]
    rw [hsq]; dsimp only [a, y₀]; field_simp [Real.pi_ne_zero]; ring
  refine hline_const.trans_eq ?_
  rw [htη, hη2, Real.exp_add, hgauss, dualDecayConst_def]
  ring

/-- `L¹(ℝ)` integrability of `𝓕⁻ (lambdaFun σ β)` for all `σ > 0` and `β > 0`. -/
theorem integrable_fourierInv_lambdaFun {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    Integrable (𝓕⁻ (lambdaFun σ β)) volume := by
  have hcont := (integrable_lambdaFun hσ hβ).continuous_fourierInv
  have hdom : Integrable (fun t : ℝ ↦
      dualDecayConst σ β * Real.exp (-dualDecayRate σ β * |t|)) volume :=
    (integrable_exp_neg_mul_abs (dualDecayRate_pos hσ hβ)).const_mul _
  exact hdom.mono' hcont.aestronglyMeasurable
    (Eventually.of_forall (norm_fourierInv_lambdaFun_le hσ hβ))

/-- `L¹(ℝ)` integrability of `dualTensorGaussian σ β ξ` for all `σ > 0`, `β > 0`, and `ξ : ℝ`. -/
theorem integrable_dualTensorGaussian {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (ξ : ℝ) :
    Integrable (dualTensorGaussian σ β ξ) volume := by
  have hfn : dualTensorGaussian σ β ξ = fun t : ℝ ↦
      ((Real.sqrt 2 * Real.exp (ξ ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) *
        (𝓕⁻ (lambdaFun σ β)) (t - ξ / 2) :=
    funext fun t ↦ dualTensorGaussian_apply σ β ξ t
  rw [hfn]
  exact ((integrable_fourierInv_lambdaFun hσ hβ).comp_sub_right (ξ / 2)).const_mul _

/-- `L¹(ℝ)` integrability of `dualGaussian σ β` for all `σ > 0` and `β > 0`. -/
theorem integrable_dualGaussian {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    Integrable (dualGaussian σ β) volume :=
  integrable_dualTensorGaussian (by positivity) (by positivity) 0

/-- Pointwise exponential decay of `dualTensorGaussian σ β ξ` (Eq. (21)):
`‖φ̃_ξ(t)‖ ≤ √2 K(σ, β) exp(ξ² / (4 σ²)) exp(-ν(σ, β) |t - ξ / 2|)`. -/
theorem norm_dualTensorGaussian_le {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (ξ t : ℝ) :
    ‖dualTensorGaussian σ β ξ t‖ ≤
      Real.sqrt 2 * dualDecayConst σ β * Real.exp (ξ ^ 2 / (4 * σ ^ 2)) *
        Real.exp (-dualDecayRate σ β * |t - ξ / 2|) := by
  rw [dualTensorGaussian_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc Real.sqrt 2 * Real.exp (ξ ^ 2 / (4 * σ ^ 2)) * ‖(𝓕⁻ (lambdaFun σ β)) (t - ξ / 2)‖
      ≤ Real.sqrt 2 * Real.exp (ξ ^ 2 / (4 * σ ^ 2)) *
          (dualDecayConst σ β * Real.exp (-dualDecayRate σ β * |t - ξ / 2|)) :=
        mul_le_mul_of_nonneg_left (norm_fourierInv_lambdaFun_le hσ hβ (t - ξ / 2)) (by positivity)
    _ = Real.sqrt 2 * dualDecayConst σ β * Real.exp (ξ ^ 2 / (4 * σ ^ 2)) *
          Real.exp (-dualDecayRate σ β * |t - ξ / 2|) := by ring

/-- Pointwise exponential decay of `dualGaussian σ β`. -/
theorem norm_dualGaussian_le {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (t : ℝ) :
    ‖dualGaussian σ β t‖ ≤
      Real.sqrt 2 * dualDecayConst (Real.sqrt 2 * σ) (2 * β) *
        Real.exp (-dualDecayRate (Real.sqrt 2 * σ) (2 * β) * |t|) := by
  simpa [dualGaussian_apply] using
    norm_dualTensorGaussian_le (by positivity : 0 < Real.sqrt 2 * σ)
      (by positivity : 0 < 2 * β) 0 t

/-! ### Exact Fourier Transforms of Dual Generators (Proposition 2.2 / Lemma A.1) -/

/-- Exact Fourier transform of `𝓕⁻ (lambdaFun σ β)`:
`𝓕 (𝓕⁻ (lambdaFun σ β)) = lambdaFun σ β` everywhere on `ℝ`. -/
theorem fourier_fourierInv_lambdaFun {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    𝓕 (𝓕⁻ (lambdaFun σ β)) = lambdaFun σ β := by
  have hfn : (𝓕⁻ (lambdaFun σ β)) = 𝓕 (lambdaFun σ β) :=
    funext (fourierInv_lambdaFun_eq_fourier σ β)
  have hft1 : Integrable (𝓕 (lambdaFun σ β)) volume :=
    hfn ▸ integrable_fourierInv_lambdaFun hσ hβ
  have hinv := (continuous_lambdaFun hσ hβ).fourierInv_fourier_eq
    (integrable_lambdaFun hσ hβ) hft1
  funext γ
  rw [hfn]
  have hneg := congrFun hinv (-γ)
  rw [Real.fourierInv_eq_fourier_neg, neg_neg] at hneg
  exact hneg.trans (lambdaFun_neg σ β γ)

/-- Exact Fourier transform of `dualTensorGaussian σ β ξ` (Proposition 2.2 / Lemma A.1):
`𝓕 (dualTensorGaussian σ β ξ) γ = Gabor.dualMultiplier φ_ξ (β / 2) γ`. -/
theorem fourier_dualTensorGaussian {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (ξ γ : ℝ) :
    𝓕 (dualTensorGaussian σ β ξ) γ =
      Gabor.dualMultiplier (tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) ξ) (β / 2) γ := by
  let c₀ : ℂ := ((Real.sqrt 2 * Real.exp (ξ ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ)
  have hft : 𝓕 (dualTensorGaussian σ β ξ) γ =
      c₀ * Complex.exp (-2 * Real.pi * Complex.I * ((ξ / 2 : ℝ) : ℂ) * (γ : ℂ)) *
        𝓕 (𝓕⁻ (lambdaFun σ β)) γ := by
    rw [show dualTensorGaussian σ β ξ = fun t : ℝ ↦ c₀ * (𝓕⁻ (lambdaFun σ β)) (t - ξ / 2) from
      funext fun t ↦ dualTensorGaussian_apply σ β ξ t, Real.fourier_eq', Real.fourier_eq',
      ← integral_add_right_eq_self _ (ξ / 2), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only; simp only [add_sub_cancel_right, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    have harg : Complex.exp (↑(-2 * Real.pi * (γ * (t + ξ / 2))) * Complex.I) =
        Complex.exp (-2 * Real.pi * Complex.I * ((ξ / 2 : ℝ) : ℂ) * (γ : ℂ)) *
          Complex.exp (↑(-2 * Real.pi * (γ * t)) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc Complex.exp (↑(-2 * Real.pi * (γ * (t + ξ / 2))) * Complex.I) *
          (c₀ * 𝓕⁻ (lambdaFun σ β) t)
        = (Complex.exp (-2 * Real.pi * Complex.I * ((ξ / 2 : ℝ) : ℂ) * (γ : ℂ)) *
            Complex.exp (↑(-2 * Real.pi * (γ * t)) * Complex.I)) *
            (c₀ * 𝓕⁻ (lambdaFun σ β) t) := by rw [harg]
      _ = c₀ * Complex.exp (-2 * Real.pi * Complex.I * ((ξ / 2 : ℝ) : ℂ) * (γ : ℂ)) *
            (Complex.exp (↑(-2 * Real.pi * (γ * t)) * Complex.I) * 𝓕⁻ (lambdaFun σ β) t) := by
          ring
  rw [hft, fourier_fourierInv_lambdaFun hσ hβ, Gabor.dualMultiplier_apply]
  have hc0 : 0 < Real.exp (-β ^ 2 / (8 * σ ^ 2)) := Real.exp_pos _
  have hc1 : Real.exp (-β ^ 2 / (8 * σ ^ 2)) < 1 :=
    Real.exp_lt_one_iff.mpr (by rw [neg_div, neg_lt_zero]; positivity)
  have hpsi_pos :
      0 < Gabor.periodizationPsi (tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) ξ) (β / 2) γ := by
    rw [periodizationPsi_tensorGaussian hσ hβ ξ γ]
    exact mul_pos (mul_pos (by positivity) (Real.exp_pos _))
      (jacobiThetaThree_re_pos (Real.pi * β * γ / 2) hc0 hc1)
  rw [ite_eq_right (fun h0 ↦ False.elim (hpsi_pos.ne' h0)), fourier_tensorGaussian hσ ξ γ,
    periodizationPsi_tensorGaussian hσ hβ ξ γ, lambdaFun_apply]
  have hrt2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hrtpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hσ' : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have hβ' : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hth_eq :
      ((jacobiThetaThree ((Real.pi : ℂ) * (β : ℂ) * (γ : ℂ) / 2)
        (Real.exp (-β ^ 2 / (8 * σ ^ 2)))).re : ℂ) =
      jacobiThetaThree ((Real.pi : ℂ) * (β : ℂ) * (γ : ℂ) / 2)
        (Real.exp (-β ^ 2 / (8 * σ ^ 2))) := by
    rw [show ((Real.pi : ℂ) * (β : ℂ) * (γ : ℂ) / 2) = ((Real.pi * β * γ / 2 : ℝ) : ℂ) by
      push_cast; ring]
    exact Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (jacobiThetaThree_im_eq_zero _ _))
  have hth_arg : ((β : ℂ) / 2 * (Real.pi : ℂ) * (γ : ℂ)) =
      ((Real.pi : ℂ) * (β : ℂ) * (γ : ℂ) / 2) := by ring
  dsimp only [c₀]; push_cast; rw [hth_arg, hth_eq]; field_simp [hrt2, hrtpi, hσ', hβ']
  rw [← Complex.exp_add, show (↑π : ℂ) * (↑γ : ℂ) * (↑β : ℂ) / 2 =
    (↑π : ℂ) * (↑β : ℂ) * (↑γ : ℂ) / 2 by ring]
  congr 2; ring

/-- Exact Fourier transform of `dualGaussian σ β`:
`𝓕 (dualGaussian σ β) γ = Gabor.dualMultiplier (fun s ↦ (gaussianGen σ s : ℂ)) β γ`. -/
theorem fourier_dualGaussian {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (γ : ℝ) :
    𝓕 (dualGaussian σ β) γ =
      Gabor.dualMultiplier (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) β γ := by
  have hσ2 : 0 < Real.sqrt 2 * σ := by positivity
  have hβ2 : 0 < 2 * β := by positivity
  have hpsi_pos :
      0 < Gabor.periodizationPsi (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) β γ := by
    rw [periodizationPsi_gaussian hσ hβ γ]
    have hc0 : 0 < Real.exp (-β ^ 2 / (4 * σ ^ 2)) := Real.exp_pos _
    have hc1 : Real.exp (-β ^ 2 / (4 * σ ^ 2)) < 1 :=
      Real.exp_lt_one_iff.mpr (by rw [neg_div, neg_lt_zero]; positivity)
    exact mul_pos (by positivity) (jacobiThetaThree_re_pos (Real.pi * β * γ) hc0 hc1)
  have hpsi_tensor :
      0 < Gabor.periodizationPsi
        (tensorProd (fun s : ℝ ↦ (gaussianGen (Real.sqrt 2 * σ) s : ℂ)) 0) ((2 * β) / 2) γ := by
    rw [periodizationPsi_tensorGaussian hσ2 hβ2 0 γ]
    have hc0 : 0 < Real.exp (-(2 * β) ^ 2 / (8 * (Real.sqrt 2 * σ) ^ 2)) := Real.exp_pos _
    have hc1 : Real.exp (-(2 * β) ^ 2 / (8 * (Real.sqrt 2 * σ) ^ 2)) < 1 :=
      Real.exp_lt_one_iff.mpr (by rw [neg_div, neg_lt_zero]; positivity)
    exact mul_pos (mul_pos (by positivity) (Real.exp_pos _))
      (jacobiThetaThree_re_pos (Real.pi * (2 * β) * γ / 2) hc0 hc1)
  rw [show dualGaussian σ β = dualTensorGaussian (Real.sqrt 2 * σ) (2 * β) 0 from rfl,
    fourier_dualTensorGaussian hσ2 hβ2 0 γ, Gabor.dualMultiplier_apply, Gabor.dualMultiplier_apply,
    ite_eq_right (fun h0 ↦ False.elim (hpsi_tensor.ne' h0)),
    ite_eq_right (fun h0 ↦ False.elim (hpsi_pos.ne' h0)),
    fourier_tensorGaussian hσ2 0 γ, periodizationPsi_tensorGaussian hσ2 hβ2 0 γ,
    fourier_gaussianGen hσ γ, periodizationPsi_gaussian hσ hβ γ]
  have hsq2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hth_eq : -(2 * β) ^ 2 / (8 * (Real.sqrt 2 * σ) ^ 2) = -β ^ 2 / (4 * σ ^ 2) := by
    rw [mul_pow, mul_pow, hsq2]; ring
  have harg_eq : Real.pi * (2 * β) * γ / 2 = Real.pi * β * γ := by ring
  have hre_ne : (jacobiThetaThree ((Real.pi * β * γ : ℝ) : ℂ)
      (Real.exp (-β ^ 2 / (4 * σ ^ 2)))).re ≠ 0 := by
    have hc0 : 0 < Real.exp (-β ^ 2 / (4 * σ ^ 2)) := Real.exp_pos _
    have hc1 : Real.exp (-β ^ 2 / (4 * σ ^ 2)) < 1 :=
      Real.exp_lt_one_iff.mpr (by rw [neg_div, neg_lt_zero]; positivity)
    exact (jacobiThetaThree_re_pos (Real.pi * β * γ) hc0 hc1).ne'
  rw [hth_eq, harg_eq]
  simp only [zero_pow (by decide : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero, mul_one, mul_zero,
    Complex.ofReal_zero]
  have hrt2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hrtpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hσ' : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have hβ' : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hth' : ((jacobiThetaThree ((Real.pi * β * γ : ℝ) : ℂ)
      (Real.exp (-β ^ 2 / (4 * σ ^ 2)))).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hre_ne
  have h2rt : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul zero_le_two _
  have hsq2C : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast hsq2
  have hexp2 : -2 * (Real.pi : ℂ) ^ 2 * (σ : ℂ) ^ 2 * (γ : ℂ) ^ 2 =
      -Real.pi ^ 2 * ((Real.sqrt 2 * σ : ℝ) : ℂ) ^ 2 * (γ : ℂ) ^ 2 := by
    push_cast; rw [mul_pow, hsq2C]; ring
  push_cast
  rw [h2rt]
  push_cast
  rw [hexp2]
  field_simp [hrt2, hrtpi, hσ', hβ', hth']
  rw [← Complex.exp_add]; congr 2; push_cast; ring

end Papers.arxiv_2605_07842
