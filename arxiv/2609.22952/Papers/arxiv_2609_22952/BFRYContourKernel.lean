module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nomvelo Karabo Sibisi, Sibusiso Sibisi,
   "Representation-free Densities of Ratios and Powers of Stable Variables", arXiv:2609.22952,
   https://arxiv.org/abs/2609.22952. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# BFRY Stieltjes Kernel Contour Integral

Formalizes the BFRY Stieltjes kernel contour integral $J_\alpha(r)$ needed for Proposition 6
(`prop:freeBFRYDensity`) in Sibisi and Sibisi, *Representation-free Densities of Ratios and Powers
of Stable Variables* (`arXiv:2609.22952`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_22952.bfryKernelIntegrand`,
  `Papers.arxiv_2609_22952.integrableOn_bfryKernelIntegrand`,
  `Papers.arxiv_2609_22952.bfryKernelIntegral_eq`,
  `Papers.arxiv_2609_22952.bfryKernelIntegral_one`: BFRY Stieltjes kernel $J_\alpha(r)$ on
  `(0, ∞)` and its exact evaluation for `r > 0` (`r ≠ 1` and `r = 1`).
-/

public section

namespace Papers.arxiv_2609_22952

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

/-- Integrand of the BFRY Stieltjes kernel $J_\alpha(r)$. -/
def bfryKernelIntegrand (α r w : ℝ) : ℝ :=
  (r + w)⁻¹ * ((Real.sin (Real.pi * α) / Real.pi) * w ^ (α - 1) /
    (w ^ (2 * α) - 2 * w ^ α * Real.cos (Real.pi * α) + 1))

/-- Definitional unfolding of `bfryKernelIntegrand`. -/
theorem bfryKernelIntegrand_def (α r : ℝ) :
    bfryKernelIntegrand α r = fun w ↦
      (r + w)⁻¹ * ((Real.sin (Real.pi * α) / Real.pi) * w ^ (α - 1) /
        (w ^ (2 * α) - 2 * w ^ α * Real.cos (Real.pi * α) + 1)) := by rfl

/-- Evaluation lemma for `bfryKernelIntegrand`. -/
@[simp]
theorem bfryKernelIntegrand_apply (α r w : ℝ) :
    bfryKernelIntegrand α r w =
      (r + w)⁻¹ * ((Real.sin (Real.pi * α) / Real.pi) * w ^ (α - 1) /
        (w ^ (2 * α) - 2 * w ^ α * Real.cos (Real.pi * α) + 1)) := by rfl

private lemma sin_pi_mul_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < Real.sin (Real.pi * α) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα0) (mul_lt_of_lt_one_right Real.pi_pos hα1)

private lemma bfryQuad_ge_sin_sq (α x : ℝ) :
    Real.sin (Real.pi * α) ^ 2 ≤ x ^ 2 - 2 * x * Real.cos (Real.pi * α) + 1 := by
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi * α), sq_nonneg (x - Real.cos (Real.pi * α))]

private lemma exp_rpow_eq (x a : ℝ) : (Real.exp x) ^ a = Real.exp (a * x) := by
  rw [← Real.exp_mul, mul_comm]

private lemma bfryExpIntegrand_eq (α r x : ℝ) :
    Real.exp x * bfryKernelIntegrand α r (Real.exp x) =
      (Real.sin (Real.pi * α) / Real.pi) * ((r + Real.exp x)⁻¹ * Real.exp (α * x) /
        (Real.exp (2 * α * x) - 2 * Real.exp (α * x) * Real.cos (Real.pi * α) + 1)) := by
  have h1 : Real.exp ((α - 1) * x) * Real.exp x = Real.exp (α * x) := by
    rw [← Real.exp_add]; congr 1; ring
  let d := Real.exp (2 * α * x) - 2 * Real.exp (α * x) * Real.cos (Real.pi * α) + 1
  rw [bfryKernelIntegrand_apply, exp_rpow_eq, exp_rpow_eq, exp_rpow_eq]
  change Real.exp x * ((r + Real.exp x)⁻¹ * (Real.sin (Real.pi * α) / Real.pi *
    Real.exp ((α - 1) * x) / d)) = _
  rw [show Real.exp x * ((r + Real.exp x)⁻¹ * (Real.sin (Real.pi * α) / Real.pi *
      Real.exp ((α - 1) * x) / d)) = (Real.sin (Real.pi * α) / Real.pi) *
      ((r + Real.exp x)⁻¹ * (Real.exp ((α - 1) * x) * Real.exp x) / d) by ring, h1]

private lemma integrable_bfryExpIntegrand {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 < r) :
    Integrable (fun x ↦ Real.exp x * bfryKernelIntegrand α r (Real.exp x)) := by
  let g : ℝ → ℝ := fun x ↦ Real.exp x * bfryKernelIntegrand α r (Real.exp x)
  have hs := sin_pi_mul_pos hα0 hα1
  have hquad (x : ℝ) : Real.sin (Real.pi * α) ^ 2 ≤
      Real.exp (2 * α * x) - 2 * Real.exp (α * x) * Real.cos (Real.pi * α) + 1 := by
    rw [show Real.exp (2 * α * x) = Real.exp (α * x) ^ 2 by rw [← Real.exp_nat_mul]; congr 1; ring]
    exact bfryQuad_ge_sin_sq α (Real.exp (α * x))
  have hden (x : ℝ) :
      0 < Real.exp (2 * α * x) - 2 * Real.exp (α * x) * Real.cos (Real.pi * α) + 1 :=
    lt_of_lt_of_le (sq_pos_of_pos hs) (hquad x)
  have hg_cont : Continuous g := by
    change Continuous fun x ↦ Real.exp x * bfryKernelIntegrand α r (Real.exp x)
    simp_rw [bfryExpIntegrand_eq]
    exact Continuous.mul continuous_const <| ((continuous_const.add Real.continuous_exp).inv₀
      (fun x ↦ (add_pos hr (Real.exp_pos x)).ne') |>.mul (by fun_prop)).div (by fun_prop)
      fun x ↦ (hden x).ne'
  have hg_nn (x : ℝ) : 0 ≤ g x := by
    dsimp [g]; rw [bfryExpIntegrand_eq]; exact mul_nonneg (div_nonneg hs.le Real.pi_pos.le)
      (div_nonneg (mul_nonneg (inv_nonneg.mpr (by linarith [Real.exp_pos x]))
        (Real.exp_pos _).le) (hden x).le)
  let c₀ : ℝ := (Real.sin (Real.pi * α) / Real.pi) * (Real.sin (Real.pi * α) ^ 2)⁻¹
  have hc₀ : 0 ≤ c₀ := by dsimp [c₀]; positivity
  have h_bd (x : ℝ) : g x ≤ c₀ * (r + Real.exp x)⁻¹ * Real.exp (α * x) := by
    have h1 : g x ≤ (Real.sin (Real.pi * α) / Real.pi) * ((r + Real.exp x)⁻¹ * Real.exp (α * x) /
        Real.sin (Real.pi * α) ^ 2) := by
      dsimp [g]; rw [bfryExpIntegrand_eq]; gcongr; exact hquad x
    exact h1.trans_eq (by dsimp [c₀]; ring)
  have hg_iic : IntegrableOn g (Iic 0) := by
    refine ((integrableOn_exp_mul_Iic hα0 0).const_mul (c₀ * r⁻¹)).mono'
      hg_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x _
    rw [Real.norm_of_nonneg (hg_nn x)]
    have h1 : (r + Real.exp x)⁻¹ ≤ r⁻¹ := inv_anti₀ hr (by linarith [Real.exp_pos x])
    exact (h_bd x).trans (by rw [mul_assoc c₀, mul_assoc c₀]; gcongr)
  have hg_ioi : IntegrableOn g (Ioi 0) := by
    refine ((integrableOn_exp_mul_Ioi (a := α - 1) (by linarith) 0).const_mul c₀).mono'
      hg_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    rw [Real.norm_of_nonneg (hg_nn x)]
    have h1 : (r + Real.exp x)⁻¹ ≤ Real.exp (-x) :=
      (Real.exp_neg x).symm ▸ inv_anti₀ (Real.exp_pos x) (by linarith)
    have hexp : Real.exp (-x) * Real.exp (α * x) = Real.exp ((α - 1) * x) := by
      rw [← Real.exp_add]; congr 1; ring
    exact (h_bd x).trans (by rw [mul_assoc c₀, ← hexp]; gcongr)
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hg_iic.union hg_ioi

/-- Integrability of the BFRY Stieltjes kernel on `(0, ∞)`. -/
theorem integrableOn_bfryKernelIntegrand {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 < r) :
    IntegrableOn (bfryKernelIntegrand α r) (Ioi 0) :=
  (integrable_comp_exp (bfryKernelIntegrand α r)).mp (integrable_bfryExpIntegrand hα0 hα1 hr)

private noncomputable def cexp₁ : ℂ → ℂ := dslope Complex.exp 0
private noncomputable def cexp₂ : ℂ → ℂ := dslope cexp₁ 0

private lemma cexp₁_zero : cexp₁ 0 = 1 := by
  rw [cexp₁, dslope_same, Complex.deriv_exp, Complex.exp_zero]

private lemma continuous_cexp₁ : Continuous cexp₁ :=
  continuous_iff_continuousAt.mpr fun z ↦
    ((by fun_prop : AnalyticAt ℂ Complex.exp z).dslope 0).continuousAt

private lemma continuousAt_cexp₂ : ContinuousAt cexp₂ 0 :=
  (((by fun_prop : AnalyticAt ℂ Complex.exp 0).dslope 0).dslope 0).continuousAt

private lemma mul_cexp₁ (z : ℂ) : z * cexp₁ z = Complex.exp z - 1 := by
  dsimp [cexp₁]; simpa using sub_smul_dslope Complex.exp 0 z

private lemma sq_mul_cexp₂ (z : ℂ) : z ^ 2 * cexp₂ z = Complex.exp z - 1 - z := by
  have h : z * cexp₂ z = cexp₁ z - 1 := by
    dsimp [cexp₂]; simpa [cexp₁_zero] using sub_smul_dslope cexp₁ 0 z
  rw [show z ^ 2 * cexp₂ z = z * (z * cexp₂ z) by ring, h, mul_sub, mul_one, mul_cexp₁]

private lemma cexp_alpha_eq_one_of_abs_im_le_pi {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {z : ℂ} (hz : |z.im| ≤ Real.pi) : Complex.exp ((α : ℂ) * z) = 1 ↔ z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
  have him : α * z.im = (k : ℝ) * (2 * Real.pi) := by
    have := congr_arg Complex.im hk; simp at this; linarith
  have hk0 : k = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h2 : |(k : ℝ)| * (2 * Real.pi) = α * |z.im| := by
      rw [← abs_of_pos (by positivity : 0 < 2 * Real.pi), ← abs_mul, ← him, abs_mul,
        abs_of_pos hα0]
    nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hz hα0.le,
      mul_le_mul_of_nonneg_right hα1 Real.pi_pos.le]
  exact (mul_eq_zero.mp (by simp [hk, hk0])).resolve_left (Complex.ofReal_ne_zero.mpr hα0.ne')

private lemma ofReal_sub_cexp_eq_zero_of_abs_im_le_pi {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : |z.im| ≤ Real.pi) : (r : ℂ) - Complex.exp z = 0 ↔ z = (Real.log r : ℂ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, ← Complex.ofReal_exp, Real.exp_log hr, sub_self]⟩
  have hdiff : Complex.exp ((1 : ℂ) * (z - (Real.log r : ℂ))) = 1 := by
    rw [one_mul, Complex.exp_sub, (sub_eq_zero.mp h).symm, ← Complex.ofReal_exp, Real.exp_log hr,
      div_self (Complex.ofReal_ne_zero.mpr hr.ne')]
  exact sub_eq_zero.mp ((cexp_alpha_eq_one_of_abs_im_le_pi zero_lt_one le_rfl
    (z := z - (Real.log r : ℂ)) (by simpa using hz)).mp (by simpa using hdiff))

private lemma rpow_ne_one_of_ne_one {α r : ℝ} (hα0 : 0 < α) (hr : 0 < r) (hr1 : r ≠ 1) :
    r ^ α ≠ 1 := fun h ↦ hr1 <| by
  have h1 := congr_arg (fun x : ℝ ↦ x ^ α⁻¹) h
  rwa [← Real.rpow_mul hr.le, mul_inv_cancel₀ hα0.ne', Real.rpow_one, Real.one_rpow] at h1

private lemma one_sub_ofReal_rpow_ne_zero {α r : ℝ} (hα0 : 0 < α) (hr : 0 < r) (hr1 : r ≠ 1) :
    (1 - ((r ^ α : ℝ) : ℂ)) ≠ 0 := fun h ↦
  rpow_ne_one_of_ne_one hα0 hr hr1 (by exact_mod_cast (sub_eq_zero.mp h).symm)

private lemma re_add_im_ne {r x : ℝ} (y : ℝ) (hx : max 1 (|Real.log r| + 1) ≤ |x|) :
    (x : ℂ) + (y : ℂ) * I ≠ 0 ∧ (x : ℂ) + (y : ℂ) * I ≠ (Real.log r : ℂ) :=
  ⟨fun h ↦ by
      have hre := congr_arg Complex.re h; simp only [Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
        sub_self, add_zero, Complex.zero_re] at hre
      rw [hre, abs_zero] at hx; linarith [le_max_left 1 (|Real.log r| + 1)],
   fun h ↦ by
      have hre := congr_arg Complex.re h; simp only [Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
        sub_self, add_zero] at hre
      rw [hre] at hx; linarith [le_max_right 1 (|Real.log r| + 1)]⟩

private noncomputable def bfryContourG (α r : ℝ) (z : ℂ) : ℂ :=
  ((r : ℂ) - Complex.exp z)⁻¹ * (1 - Complex.exp ((α : ℂ) * z))⁻¹ -
    ((1 - ((r ^ α : ℝ) : ℂ)) * ((r : ℂ) - Complex.exp z))⁻¹ -
    (((α * (r - 1) : ℝ) : ℂ) * (1 - Complex.exp z))⁻¹

private noncomputable def bfryContourG0 (α r : ℝ) : ℂ :=
  (((r : ℂ) - 1) * ((α : ℂ) ^ 2 * cexp₂ 0 - (α : ℂ) * cexp₂ 0) -
      (α : ℂ) * cexp₁ 0 * cexp₁ 0) /
    (((r : ℂ) - 1) * (α : ℂ) ^ 2 * ((r : ℂ) - 1) * cexp₁ 0 * cexp₁ 0) -
    ((1 - ((r ^ α : ℝ) : ℂ)) * ((r : ℂ) - 1))⁻¹

private noncomputable def bfryContourGr (α r : ℝ) : ℂ :=
  -(((α : ℂ) * ((r ^ α : ℝ) : ℂ) / (r : ℂ))) / (1 - ((r ^ α : ℝ) : ℂ)) ^ 2 -
    (((α * (r - 1) : ℝ) : ℂ) * (1 - (r : ℂ)))⁻¹

private noncomputable def bfryContourGExt (α r : ℝ) (z : ℂ) : ℂ :=
  if z = 0 then bfryContourG0 α r
  else if z = (Real.log r : ℂ) then bfryContourGr α r else bfryContourG α r z

private lemma bfryContourGExt_of_ne {α r : ℝ} {z : ℂ} (hz0 : z ≠ 0)
    (hzr : z ≠ (Real.log r : ℂ)) : bfryContourGExt α r z = bfryContourG α r z := by
  simp [bfryContourGExt, hz0, hzr]

private lemma bfryContourG_differentiableAt {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr : 0 < r) (hr1 : r ≠ 1) {z : ℂ} (hz_im : |z.im| ≤ Real.pi)
    (hz0 : z ≠ 0) (hzr : z ≠ (Real.log r : ℂ)) : DifferentiableAt ℂ (bfryContourG α r) z := by
  have hre : (r : ℂ) - Complex.exp z ≠ 0 :=
    fun h ↦ hzr ((ofReal_sub_cexp_eq_zero_of_abs_im_le_pi hr hz_im).mp h)
  have hae : 1 - Complex.exp ((α : ℂ) * z) ≠ 0 := fun h ↦
    hz0 ((cexp_alpha_eq_one_of_abs_im_le_pi hα0 hα1.le hz_im).mp (sub_eq_zero.mp h).symm)
  have he1 : 1 - Complex.exp z ≠ 0 := fun h ↦
    hz0 ((cexp_alpha_eq_one_of_abs_im_le_pi zero_lt_one le_rfl hz_im).mp
      (by simpa using (sub_eq_zero.mp h).symm))
  have hαr : ((α * (r - 1) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero hα0.ne' (sub_ne_zero.mpr hr1))
  refine (((((differentiableAt_const _).sub Complex.differentiableAt_exp).inv hre).mul
    (((differentiableAt_const _).sub (Complex.differentiableAt_exp.comp z
      ((differentiableAt_const _).mul differentiableAt_id))).inv hae)).sub
    (((differentiableAt_const _).mul
      ((differentiableAt_const _).sub Complex.differentiableAt_exp)).inv
      (mul_ne_zero (one_sub_ofReal_rpow_ne_zero hα0 hr hr1) hre))).sub
    (((differentiableAt_const _).mul
      ((differentiableAt_const _).sub Complex.differentiableAt_exp)).inv (mul_ne_zero hαr he1))

private lemma bfryContourG_tendsto_zero {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 < r)
    (hr1 : r ≠ 1) : Tendsto (bfryContourG α r) (𝓝[≠] 0) (𝓝 (bfryContourG0 α r)) := by
  let num : ℂ → ℂ := fun z ↦ ((r : ℂ) - 1) * ((α : ℂ) ^ 2 * cexp₂ ((α : ℂ) * z) -
    (α : ℂ) * cexp₂ z) - (α : ℂ) * cexp₁ z * cexp₁ ((α : ℂ) * z)
  let den : ℂ → ℂ := fun z ↦
    ((r : ℂ) - Complex.exp z) * (α : ℂ) ^ 2 * ((r : ℂ) - 1) * cexp₁ ((α : ℂ) * z) * cexp₁ z
  let phi : ℂ → ℂ := fun z ↦
    num z / den z - ((1 - ((r ^ α : ℝ) : ℂ)) * ((r : ℂ) - Complex.exp z))⁻¹
  have hc2a : ContinuousAt (fun z : ℂ ↦ cexp₂ ((α : ℂ) * z)) 0 :=
    continuousAt_cexp₂.comp_of_eq (continuousAt_const.mul continuousAt_id) (mul_zero _)
  have hc1a : ContinuousAt (fun z : ℂ ↦ cexp₁ ((α : ℂ) * z)) 0 :=
    (continuous_cexp₁.comp (continuous_const.mul continuous_id)).continuousAt
  have hr1c : (r : ℂ) - 1 ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hr1
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0.ne'
  have hden0 : den 0 ≠ 0 := by
    dsimp [den]; simp only [Complex.exp_zero, mul_zero, cexp₁_zero, mul_one]
    exact mul_ne_zero (mul_ne_zero hr1c (pow_ne_zero 2 hαc)) hr1c
  have hphi_cont : ContinuousAt phi 0 :=
    (((continuousAt_const.mul ((continuousAt_const.mul hc2a).sub
        (continuousAt_const.mul continuousAt_cexp₂))).sub
      ((continuousAt_const.mul continuous_cexp₁.continuousAt).mul hc1a)).div
      (((((continuousAt_const.sub Complex.continuous_exp.continuousAt).mul continuousAt_const).mul
        continuousAt_const).mul hc1a).mul continuous_cexp₁.continuousAt) hden0).sub
      (ContinuousAt.inv₀ (continuousAt_const.mul
        (continuousAt_const.sub Complex.continuous_exp.continuousAt))
        (by simpa using mul_ne_zero (one_sub_ofReal_rpow_ne_zero hα0 hr hr1) hr1c))
  have heq : ∀ᶠ z in 𝓝[≠] 0, bfryContourG α r z = phi z := by
    have hrne : ∀ᶠ z in 𝓝 (0 : ℂ), (r : ℂ) - Complex.exp z ≠ 0 :=
      (continuousAt_const.sub Complex.continuous_exp.continuousAt).eventually_ne
        (by simpa using hr1c)
    filter_upwards [eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 Real.pi_pos), nhdsWithin_le_nhds hrne] with
      z hz0 hzb hrz
    have hz_im : |z.im| ≤ Real.pi :=
      (Complex.abs_im_le_norm z).trans (by simpa using (Metric.mem_ball.mp hzb).le)
    have hae : 1 - Complex.exp ((α : ℂ) * z) ≠ 0 := fun h ↦
      hz0 ((cexp_alpha_eq_one_of_abs_im_le_pi hα0 hα1.le hz_im).mp (sub_eq_zero.mp h).symm)
    have he1 : 1 - Complex.exp z ≠ 0 := fun h ↦
      hz0 ((cexp_alpha_eq_one_of_abs_im_le_pi zero_lt_one le_rfl hz_im).mp
        (by simpa using (sub_eq_zero.mp h).symm))
    have h1z : 1 - Complex.exp z = -(z * cexp₁ z) := by rw [mul_cexp₁]; ring
    have h1az : 1 - Complex.exp ((α : ℂ) * z) = -((α : ℂ) * z * cexp₁ ((α : ℂ) * z)) := by
      rw [mul_cexp₁]; ring
    have hnum_id : (α : ℂ) * ((r : ℂ) - 1) * (1 - Complex.exp z) -
        ((r : ℂ) - Complex.exp z) * (1 - Complex.exp ((α : ℂ) * z)) = z ^ 2 * num z := by
      calc _ = ((r : ℂ) - 1) * ((Complex.exp ((α : ℂ) * z) - 1 - (α : ℂ) * z) -
              (α : ℂ) * (Complex.exp z - 1 - z)) +
            (Complex.exp z - 1) * (1 - Complex.exp ((α : ℂ) * z)) := by ring
        _ = ((r : ℂ) - 1) * (((α : ℂ) * z) ^ 2 * cexp₂ ((α : ℂ) * z) -
              (α : ℂ) * (z ^ 2 * cexp₂ z)) +
            (z * cexp₁ z) * (-((α : ℂ) * z * cexp₁ ((α : ℂ) * z))) := by
            rw [sq_mul_cexp₂, sq_mul_cexp₂, mul_cexp₁, h1az]
        _ = z ^ 2 * num z := by dsimp [num]; ring
    have hden_id : ((r : ℂ) - Complex.exp z) * (1 - Complex.exp ((α : ℂ) * z)) *
        ((α : ℂ) * ((r : ℂ) - 1) * (1 - Complex.exp z)) = z ^ 2 * den z := by
      dsimp [den]; rw [h1z, h1az]; ring
    dsimp [bfryContourG, phi]
    rw [show ((α * (r - 1) : ℝ) : ℂ) = (α : ℂ) * ((r : ℂ) - 1) by push_cast; ring, ← mul_inv,
      ← one_div (((r : ℂ) - Complex.exp z) * (1 - Complex.exp ((α : ℂ) * z))),
      ← one_div ((α : ℂ) * ((r : ℂ) - 1) * (1 - Complex.exp z)), sub_right_comm,
      div_sub_div _ _ (mul_ne_zero hrz hae) (mul_ne_zero (mul_ne_zero hαc hr1c) he1),
      mul_one, one_mul, hnum_id, hden_id,
      mul_div_mul_left _ _ (pow_ne_zero 2 (hz0 : (z : ℂ) ≠ 0))]
  rw [← (by simp [phi, num, den, bfryContourG0] : phi 0 = bfryContourG0 α r)]
  exact hphi_cont.continuousWithinAt.tendsto.congr' (heq.mono fun _ h ↦ h.symm)

private lemma bfryContourG_tendsto_log {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 < r)
    (hr1 : r ≠ 1) :
    Tendsto (bfryContourG α r) (𝓝[≠] (Real.log r : ℂ)) (𝓝 (bfryContourGr α r)) := by
  let z₀ : ℂ := (Real.log r : ℂ)
  have hz0_ne : z₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one hr hr1)
  have h1 : Complex.exp z₀ = (r : ℂ) := by rw [← Complex.ofReal_exp, Real.exp_log hr]
  have hα_exp : Complex.exp ((α : ℂ) * z₀) = ((r ^ α : ℝ) : ℂ) := by
    rw [show (α : ℂ) * z₀ = ((α * Real.log r : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Real.rpow_def_of_pos hr, mul_comm]
  have hd1 : HasDerivAt (fun z : ℂ ↦ Complex.exp ((α : ℂ) * z))
      ((α : ℂ) * ((r ^ α : ℝ) : ℂ)) z₀ :=
    ((Complex.hasDerivAt_exp ((α : ℂ) * z₀)).comp z₀
      ((hasDerivAt_id z₀).const_mul (α : ℂ))).congr_deriv (by rw [hα_exp]; ring)
  have hd2 : HasDerivAt Complex.exp (r : ℂ) z₀ := by simpa [h1] using Complex.hasDerivAt_exp z₀
  have hra := one_sub_ofReal_rpow_ne_zero hα0 hr hr1
  have hlim1 : Tendsto (fun z : ℂ ↦
      -(slope (fun z : ℂ ↦ Complex.exp ((α : ℂ) * z)) z₀ z / slope Complex.exp z₀ z) /
        ((1 - Complex.exp ((α : ℂ) * z)) * (1 - ((r ^ α : ℝ) : ℂ)))) (𝓝[≠] z₀)
      (𝓝 (-(((α : ℂ) * ((r ^ α : ℝ) : ℂ) / (r : ℂ))) / (1 - ((r ^ α : ℝ) : ℂ)) ^ 2)) :=
    (((hasDerivAt_iff_tendsto_slope.mp hd1).div (hasDerivAt_iff_tendsto_slope.mp hd2)
      (Complex.ofReal_ne_zero.mpr hr.ne')).neg).div
      (by simpa [hα_exp, sq] using
        (by fun_prop : ContinuousAt (fun z : ℂ ↦ (1 - Complex.exp ((α : ℂ) * z)) *
          (1 - ((r ^ α : ℝ) : ℂ))) z₀).continuousWithinAt.tendsto) (pow_ne_zero 2 hra)
  have h1rc : (1 - (r : ℂ)) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hr1.symm
  have hden2 : ((α * (r - 1) : ℝ) : ℂ) * (1 - (r : ℂ)) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero hα0.ne' (sub_ne_zero.mpr hr1))) h1rc
  have hlim2 : Tendsto (fun z : ℂ ↦ (((α * (r - 1) : ℝ) : ℂ) * (1 - Complex.exp z))⁻¹)
      (𝓝[≠] z₀) (𝓝 ((((α * (r - 1) : ℝ) : ℂ) * (1 - (r : ℂ)))⁻¹)) := by
    have hc : ContinuousAt (fun z : ℂ ↦ (((α * (r - 1) : ℝ) : ℂ) * (1 - Complex.exp z))⁻¹) z₀ :=
      ContinuousAt.inv₀ (by fun_prop) (by simpa only [h1] using hden2)
    simpa only [h1] using hc.continuousWithinAt.tendsto
  have heq : ∀ᶠ z in 𝓝[≠] z₀, bfryContourG α r z =
      -(slope (fun z : ℂ ↦ Complex.exp ((α : ℂ) * z)) z₀ z / slope Complex.exp z₀ z) /
        ((1 - Complex.exp ((α : ℂ) * z)) * (1 - ((r ^ α : ℝ) : ℂ))) -
      (((α * (r - 1) : ℝ) : ℂ) * (1 - Complex.exp z))⁻¹ := by
    filter_upwards [eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ Real.pi_pos),
      nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz0_ne),
      nhdsWithin_le_nhds ((continuousAt_const.sub Complex.continuous_exp.continuousAt).eventually_ne
        (by simpa [h1] using h1rc))] with z hzz₀ hzb hz0' _
    have hz_im : |z.im| ≤ Real.pi := by
      have h1' := Complex.abs_im_le_norm (z - z₀)
      simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, z₀] at h1'
      exact h1'.trans (by simpa [dist_eq_norm] using (Metric.mem_ball.mp hzb).le)
    have hre : (r : ℂ) - Complex.exp z ≠ 0 :=
      fun h ↦ hzz₀ ((ofReal_sub_cexp_eq_zero_of_abs_im_le_pi hr hz_im).mp h)
    have hae : 1 - Complex.exp ((α : ℂ) * z) ≠ 0 := fun h ↦
      hz0' ((cexp_alpha_eq_one_of_abs_im_le_pi hα0 hα1.le hz_im).mp (sub_eq_zero.mp h).symm)
    dsimp [bfryContourG]; rw [slope_def_field, slope_def_field]; simp only [h1, hα_exp]
    rw [show Complex.exp z - (r : ℂ) = -((r : ℂ) - Complex.exp z) by ring]
    field_simp [hre, hae, hra, sub_ne_zero.mpr hzz₀]; ring
  exact (hlim1.sub hlim2).congr' (heq.mono fun _ h ↦ h.symm)

private lemma bfryContourGExt_continuousOn {α r R : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr : 0 < r) (hr1 : r ≠ 1) :
    ContinuousOn (bfryContourGExt α r) (uIcc (-R) R ×ℂ uIcc (-Real.pi) Real.pi) := by
  have to_ca {a : ℂ} (ht : Tendsto (bfryContourGExt α r) (𝓝[≠] a) (𝓝 (bfryContourGExt α r a))) :
      ContinuousAt (bfryContourGExt α r) a := by
    rw [ContinuousAt, ← nhdsWithin_univ, show (univ : Set ℂ) = insert a {a}ᶜ by ext; simp [em],
      nhdsWithin_insert, tendsto_sup]
    exact ⟨tendsto_pure_nhds _ a, ht⟩
  intro z hz
  have hz_im : |z.im| ≤ Real.pi := by
    have hmem := (Complex.mem_reProdIm.mp hz).2
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hmem; exact abs_le.mpr hmem
  have hlog : (Real.log r : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one hr hr1)
  by_cases hz0 : z = 0
  · subst hz0
    have hev : bfryContourGExt α r =ᶠ[𝓝[≠] (0 : ℂ)] bfryContourG α r :=
      (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (isOpen_ne.mem_nhds hlog.symm))).mono
        fun _ h ↦ bfryContourGExt_of_ne h.1 h.2
    exact (to_ca (by simpa [bfryContourGExt] using
      (bfryContourG_tendsto_zero hα0 hα1 hr hr1).congr' hev.symm)).continuousWithinAt
  · by_cases hzr : z = (Real.log r : ℂ)
    · subst hzr
      have hev : bfryContourGExt α r =ᶠ[𝓝[≠] (Real.log r : ℂ)] bfryContourG α r :=
        (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (isOpen_ne.mem_nhds hlog))).mono
          fun _ h ↦ bfryContourGExt_of_ne h.2 h.1
      exact (to_ca (by simpa [bfryContourGExt, hlog] using
        (bfryContourG_tendsto_log hα0 hα1 hr hr1).congr' hev.symm)).continuousWithinAt
    · have hev : bfryContourGExt α r =ᶠ[𝓝 z] bfryContourG α r :=
        Filter.Eventually.mono (Filter.inter_mem (isOpen_ne.mem_nhds hz0)
          (isOpen_ne.mem_nhds hzr)) fun _ h ↦ bfryContourGExt_of_ne h.1 h.2
      exact ((bfryContourG_differentiableAt hα0 hα1 hr hr1 hz_im hz0 hzr).continuousAt.congr
        hev.symm).continuousWithinAt

private lemma bfryContourGExt_horz_jump {α r x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    bfryContourGExt α r (x - Real.pi * I) - bfryContourGExt α r (x + Real.pi * I) =
      (-2 * Real.pi * I) * (Real.exp x * bfryKernelIntegrand α r (Real.exp x) : ℂ) := by
  have hpi := Real.pi_ne_zero
  have hne (y : ℝ) (hy : y ≠ 0) :
      (x : ℂ) + (y : ℂ) * I ≠ 0 ∧ (x : ℂ) + (y : ℂ) * I ≠ (Real.log r : ℂ) :=
    ⟨fun h ↦ hy (by simpa using congr_arg Complex.im h),
      fun h ↦ hy (by simpa using congr_arg Complex.im h)⟩
  rw [show (x : ℂ) - Real.pi * I = (x : ℂ) + ((-Real.pi : ℝ) : ℂ) * I by push_cast; ring,
    bfryContourGExt_of_ne (hne _ (neg_ne_zero.mpr hpi)).1 (hne _ (neg_ne_zero.mpr hpi)).2,
    bfryContourGExt_of_ne (hne _ hpi).1 (hne _ hpi).2]
  dsimp [bfryContourG]
  let e : ℂ := (Real.exp (α * x) : ℂ)
  let c : ℂ := (Real.cos (Real.pi * α) : ℂ)
  let s : ℂ := (Real.sin (Real.pi * α) : ℂ)
  have hexpm : Complex.exp ((x : ℂ) + (-Real.pi : ℝ) * I) = -(Real.exp x : ℂ) := by
    rw [Complex.exp_add, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I,
      Complex.ofReal_exp]; ring
  have hexpp : Complex.exp ((x : ℂ) + Real.pi * I) = -(Real.exp x : ℂ) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I, Complex.ofReal_exp]; ring
  have hexpam : Complex.exp ((α : ℂ) * ((x : ℂ) + (-Real.pi : ℝ) * I)) = e * (c - I * s) := by
    dsimp [e, c, s]; rw [show (α : ℂ) * ((x : ℂ) + (-Real.pi : ℝ) * I) =
      ((α * x : ℝ) : ℂ) + ((-(Real.pi * α) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_add,
      Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]; push_cast; ring
  have hexpap : Complex.exp ((α : ℂ) * ((x : ℂ) + Real.pi * I)) = e * (c + I * s) := by
    dsimp [e, c, s]; rw [show (α : ℂ) * ((x : ℂ) + Real.pi * I) =
      ((α * x : ℝ) : ℂ) + ((Real.pi * α : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_add,
      Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  rw [hexpm, hexpp, hexpam, hexpap]
  have hs := sin_pi_mul_pos hα0 hα1
  have hden (t : ℝ) (ht : t ≠ 0) : 1 - e * (c + (t : ℂ) * (I * s)) ≠ 0 := fun h ↦ by
    rw [show 1 - e * (c + (t : ℂ) * (I * s)) =
        ((1 - Real.exp (α * x) * Real.cos (Real.pi * α) : ℝ) : ℂ) +
          ((-t * Real.exp (α * x) * Real.sin (Real.pi * α) : ℝ) : ℂ) * I by
      dsimp [e, c, s]; push_cast; ring] at h
    have him := congr_arg Complex.im h
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add, Complex.zero_im] at him
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ht) (Real.exp_pos _).ne') hs.ne' him
  have hm_den : 1 - e * (c - I * s) ≠ 0 := by
    simpa [sub_eq_add_neg, neg_mul] using hden (-1) (by norm_num)
  have hexp2 : e ^ 2 = (Real.exp (2 * α * x) : ℂ) := by
    dsimp [e]; exact_mod_cast (by rw [← Real.exp_nat_mul]; congr 1; ring :
      Real.exp (α * x) ^ 2 = Real.exp (2 * α * x))
  have hsc : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]; exact_mod_cast Real.cos_sq_add_sin_sq (Real.pi * α)
  have hprod : (1 - e * (c - I * s)) * (1 - e * (c + I * s)) =
      (Real.exp (2 * α * x) : ℂ) - 2 * e * c + 1 := by
    rw [show (1 - e * (c - I * s)) * (1 - e * (c + I * s)) =
        1 - 2 * e * c + e ^ 2 * (c ^ 2 - I ^ 2 * s ^ 2) by ring, Complex.I_sq, neg_one_mul,
      sub_neg_eq_add, hsc, mul_one, hexp2]; ring
  have hinv : (1 - e * (c - I * s))⁻¹ - (1 - e * (c + I * s))⁻¹ =
      (-2 * I * e * s) / ((Real.exp (2 * α * x) : ℂ) - 2 * e * c + 1) := by
    rw [inv_sub_inv hm_den (by simpa using hden 1 one_ne_zero), hprod]; ring
  rw [← Complex.ofReal_mul, bfryExpIntegrand_eq]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_inv, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [show (r : ℂ) - -(Real.exp x : ℂ) = (r : ℂ) + (Real.exp x : ℂ) by ring,
    show ∀ a₁ a₂ b c₀ : ℂ, (a₁ - b - c₀) - (a₂ - b - c₀) = a₁ - a₂ from fun _ _ _ _ ↦ by ring,
    ← mul_sub, hinv]
  dsimp [e, c, s]; field_simp [Complex.ofReal_ne_zero.mpr hpi]

private lemma tendsto_inv_exp_sub {a : ℝ} (ha : 0 < a) (c0 : ℝ) :
    Tendsto (fun R : ℝ ↦ (Real.exp (a * R) - c0)⁻¹) atTop (𝓝 0) :=
  Tendsto.inv_tendsto_atTop (tendsto_atTop.mpr fun b ↦
    ((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)).eventually_ge_atTop
      (b + c0)).mono fun _ hx ↦ by dsimp at hx; linarith)

private lemma norm_sub_inv_le {a b : ℂ} {m : ℝ} (hm : 0 < m) (h : m ≤ ‖a‖ - ‖b‖) :
    ‖a - b‖⁻¹ ≤ m⁻¹ :=
  inv_anti₀ hm (h.trans (norm_sub_norm_le a b))

private lemma norm_sub_inv_sub_inv_le {a b : ℂ} {m : ℝ} (hm : 0 < m) (ha : 0 < ‖a‖)
    (h : m ≤ ‖a‖ - ‖b‖) : ‖(a - b)⁻¹ - a⁻¹‖ ≤ ‖b‖ / (m * ‖a‖) := by
  have hab : a - b ≠ 0 := fun h0 ↦ by
    have := h.trans (norm_sub_norm_le a b); rw [h0, norm_zero] at this; linarith
  rw [inv_sub_inv hab (norm_ne_zero_iff.mp ha.ne'), sub_sub_cancel, norm_div, norm_mul]
  exact div_le_div_of_nonneg_left (norm_nonneg b) (mul_pos hm ha)
    (mul_le_mul_of_nonneg_right (h.trans (norm_sub_norm_le a b)) ha.le)

private lemma bfryContourGExt_right_tendsto {α r : ℝ} (hα0 : 0 < α) (hr : 0 < r) (hr1 : r ≠ 1) :
    Tendsto (fun R : ℝ ↦ ∫ y in -Real.pi..Real.pi, bfryContourGExt α r (R + y * I))
      atTop (𝓝 0) := by
  let c1 : ℝ := |1 - r ^ α|⁻¹; let c2 : ℝ := |α * (r - 1)|⁻¹
  let B : ℝ → ℝ := fun R ↦ ((Real.exp R - r)⁻¹ * (Real.exp (α * R) - 1)⁻¹ +
    c1 * (Real.exp R - r)⁻¹ + c2 * (Real.exp R - 1)⁻¹) * (2 * Real.pi)
  have h1 : Tendsto (fun R : ℝ ↦ (Real.exp R - r)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_exp_sub one_pos r
  have h3 : Tendsto (fun R : ℝ ↦ (Real.exp R - 1)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_exp_sub one_pos 1
  have hB0 : Tendsto B atTop (𝓝 0) := by
    simpa [B] using ((((h1.mul (tendsto_inv_exp_sub hα0 1)).add (h1.const_mul c1)).add
      (h3.const_mul c2)).mul_const (2 * Real.pi))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hB0)
  filter_upwards [Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (r + 1)),
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hα0)).eventually
      (eventually_ge_atTop 2), eventually_ge_atTop (max 1 (|Real.log r| + 1))] with
    R hRr hRa hRm
  have hRa' : 2 ≤ Real.exp (α * R) := hRa
  have hnorm_le : ∀ y ∈ uIoc (-Real.pi) Real.pi, ‖bfryContourGExt α r (R + y * I)‖ ≤
      (Real.exp R - r)⁻¹ * (Real.exp (α * R) - 1)⁻¹ + c1 * (Real.exp R - r)⁻¹ +
        c2 * (Real.exp R - 1)⁻¹ := fun y _ ↦ by
    have hne := re_add_im_ne (r := r) (x := R) y (hRm.trans (le_abs_self R))
    rw [bfryContourGExt_of_ne hne.1 hne.2, bfryContourG]
    set z : ℂ := (R : ℂ) + (y : ℂ) * I
    have hz : ‖Complex.exp z‖ = Real.exp R := by rw [Complex.norm_exp]; simp [z]
    have hza : ‖Complex.exp ((α : ℂ) * z)‖ = Real.exp (α * R) := by
      rw [Complex.norm_exp]; simp [z]
    have h1' : ‖(r : ℂ) - Complex.exp z‖⁻¹ ≤ (Real.exp R - r)⁻¹ := by
      rw [norm_sub_rev]
      exact norm_sub_inv_le (by linarith) (by rw [hz, Complex.norm_of_nonneg hr.le])
    have h2' : ‖1 - Complex.exp ((α : ℂ) * z)‖⁻¹ ≤ (Real.exp (α * R) - 1)⁻¹ := by
      rw [norm_sub_rev]; exact norm_sub_inv_le (by linarith) (by rw [hza, norm_one])
    have h3' : ‖1 - Complex.exp z‖⁻¹ ≤ (Real.exp R - 1)⁻¹ := by
      rw [norm_sub_rev]; exact norm_sub_inv_le (by linarith) (by rw [hz, norm_one])
    have hc1 : ‖1 - ((r ^ α : ℝ) : ℂ)‖⁻¹ = c1 := by dsimp [c1]; exact_mod_cast rfl
    have hc2 : ‖((α * (r - 1) : ℝ) : ℂ)‖⁻¹ = c2 := by rw [Complex.norm_real, Real.norm_eq_abs]
    have h12 : ‖((r : ℂ) - Complex.exp z)⁻¹ * (1 - Complex.exp ((α : ℂ) * z))⁻¹‖ ≤
        (Real.exp R - r)⁻¹ * (Real.exp (α * R) - 1)⁻¹ := by
      rw [norm_mul, norm_inv, norm_inv]
      exact mul_le_mul h1' h2' (inv_nonneg.mpr (norm_nonneg _)) (inv_nonneg.mpr (by linarith))
    have h3a : ‖((1 - ((r ^ α : ℝ) : ℂ)) * ((r : ℂ) - Complex.exp z))⁻¹‖ ≤
        c1 * (Real.exp R - r)⁻¹ := by rw [norm_inv, norm_mul, mul_inv, hc1]; gcongr
    have h3b : ‖(((α * (r - 1) : ℝ) : ℂ) * (1 - Complex.exp z))⁻¹‖ ≤
        c2 * (Real.exp R - 1)⁻¹ := by rw [norm_inv, norm_mul, mul_inv, hc2]; gcongr
    exact ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans (by gcongr)
  calc ‖∫ y in -Real.pi..Real.pi, bfryContourGExt α r (R + y * I)‖
      ≤ _ * |Real.pi - (-Real.pi)| := intervalIntegral.norm_integral_le_of_norm_le_const hnorm_le
    _ = B R := by
        rw [abs_of_nonneg (by linarith [Real.pi_pos] : 0 ≤ Real.pi - (-Real.pi))]; dsimp [B]; ring

private lemma bfryContourGExt_left_tendsto {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 < r)
    (hr1 : r ≠ 1) :
    Tendsto (fun R : ℝ ↦ ∫ y in -Real.pi..Real.pi, bfryContourGExt α r (-R + y * I))
      atTop (𝓝 ((2 * Real.pi : ℂ) *
        (-(((r ^ (α - 1) / (1 - r ^ α) + (α * (r - 1))⁻¹ : ℝ) : ℂ))))) := by
  let L : ℂ := -(((r ^ (α - 1) / (1 - r ^ α) + (α * (r - 1))⁻¹ : ℝ) : ℂ))
  have hL_eq : L = (r : ℂ)⁻¹ - ((1 - ((r ^ α : ℝ) : ℂ)) * (r : ℂ))⁻¹ -
      (((α * (r - 1) : ℝ) : ℂ))⁻¹ := by
    have hralg : r ^ (α - 1) = r ^ α / r := by rw [Real.rpow_sub hr, Real.rpow_one]
    dsimp [L]; push_cast; rw [hralg]; push_cast
    have hr1c : (r : ℂ) - 1 ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hr1
    field_simp [Complex.ofReal_ne_zero.mpr hr.ne', one_sub_ofReal_rpow_ne_zero hα0 hr hr1,
      Complex.ofReal_ne_zero.mpr hα0.ne', hr1c]; ring
  let c1 : ℝ := |1 - r ^ α|⁻¹; let c2 : ℝ := |α * (r - 1)|⁻¹
  let M : ℝ → ℝ := fun R ↦ (2 * r⁻¹ * (2 * Real.exp (-R) / r + Real.exp (-α * R)) +
    c1 * (2 * Real.exp (-R) / r ^ 2) + c2 * (2 * Real.exp (-R))) * (2 * Real.pi)
  have he1 : Tendsto (fun R : ℝ ↦ Real.exp (-R)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have he2 : Tendsto (fun R : ℝ ↦ Real.exp (-α * R)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -α < 0))
  have hM0 : Tendsto M atTop (𝓝 0) := by
    simpa [M] using (((tendsto_const_nhds.mul (((he1.const_mul 2).div_const r).add he2)).add
      (((he1.const_mul 2).div_const (r ^ 2)).const_mul c1)).add
      ((he1.const_mul 2).const_mul c2)).mul_const (2 * Real.pi)
  have hdiff : Tendsto (fun R : ℝ ↦
      (∫ y in -Real.pi..Real.pi, bfryContourGExt α r (-R + y * I)) -
        (2 * Real.pi : ℂ) * L) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hM0)
    filter_upwards [he1.eventually (eventually_le_nhds (lt_min (half_pos hr) one_half_pos)),
      he2.eventually (eventually_le_nhds one_half_pos),
      eventually_ge_atTop (max 1 (|Real.log r| + 1))] with R hRe1 hRe2 hRm
    have hRe_r := hRe1.trans (min_le_left _ _); have hRe_1 := hRe1.trans (min_le_right _ _)
    have hconst : (∫ _ in -Real.pi..Real.pi, L) = (2 * Real.pi : ℂ) * L := by
      rw [intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul, Complex.real_smul]
      push_cast; rfl
    have hc_rect : ContinuousOn (fun y : ℝ ↦ bfryContourGExt α r (-R + y * I))
        (uIcc (-Real.pi) Real.pi) :=
      (bfryContourGExt_continuousOn (R := R) hα0 hα1 hr hr1).comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
        fun y hy ↦ ⟨by simp, by simp [hy]⟩
    rw [← hconst,
      ← intervalIntegral.integral_sub hc_rect.intervalIntegrable intervalIntegrable_const]
    have hnorm_le : ∀ y ∈ uIoc (-Real.pi) Real.pi,
        ‖bfryContourGExt α r (-R + y * I) - L‖ ≤
          2 * r⁻¹ * (2 * Real.exp (-R) / r + Real.exp (-α * R)) +
            c1 * (2 * Real.exp (-R) / r ^ 2) + c2 * (2 * Real.exp (-R)) := fun y _ ↦ by
      have hne := re_add_im_ne (r := r) (x := -R) y
        (by rw [abs_neg]; exact hRm.trans (le_abs_self R))
      rw [show (-R : ℂ) + (y : ℂ) * I = ((-R : ℝ) : ℂ) + (y : ℂ) * I by push_cast; rfl,
        bfryContourGExt_of_ne hne.1 hne.2, bfryContourG, hL_eq]
      set eR := Complex.exp (((-R : ℝ) : ℂ) + (y : ℂ) * I)
      set eaR := Complex.exp ((α : ℂ) * (((-R : ℝ) : ℂ) + (y : ℂ) * I))
      have heR : ‖eR‖ = Real.exp (-R) := by rw [Complex.norm_exp]; simp
      have heaR : ‖eaR‖ = Real.exp (-α * R) := by rw [Complex.norm_exp]; simp [neg_mul]
      have hnr : ‖(r : ℂ)‖ = r := Complex.norm_of_nonneg hr.le
      have hd_one {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) : ‖(1 - w)⁻¹ - 1‖ ≤ 2 * ‖w‖ := by
        have h := norm_sub_inv_sub_inv_le (a := (1 : ℂ)) (b := w) one_half_pos
          (by simp) (by rw [norm_one]; linarith)
        rw [inv_one, norm_one, mul_one] at h; exact h.trans_eq (by ring)
      have hd_r : ‖((r : ℂ) - eR)⁻¹ - (r : ℂ)⁻¹‖ ≤ 2 * Real.exp (-R) / r ^ 2 := by
        have h := norm_sub_inv_sub_inv_le (a := (r : ℂ)) (b := eR) (half_pos hr)
          (by rw [hnr]; exact hr) (by rw [hnr, heR]; linarith)
        rw [heR, hnr] at h; exact h.trans_eq (by ring)
      have hi_a : ‖(1 - eaR)⁻¹‖ ≤ 2 := by
        rw [norm_inv]; exact (norm_sub_inv_le one_half_pos
          (by rw [norm_one, heaR]; linarith)).trans_eq (by norm_num)
      have hc1 : ‖1 - ((r ^ α : ℝ) : ℂ)‖⁻¹ = c1 := by dsimp [c1]; exact_mod_cast rfl
      have hc2 : ‖((α * (r - 1) : ℝ) : ℂ)‖⁻¹ = c2 := by rw [Complex.norm_real, Real.norm_eq_abs]
      have hd1 : ‖((r : ℂ) - eR)⁻¹ * (1 - eaR)⁻¹ - (r : ℂ)⁻¹‖ ≤
          2 * r⁻¹ * (2 * Real.exp (-R) / r + Real.exp (-α * R)) := by
        calc _ = ‖(((r : ℂ) - eR)⁻¹ - (r : ℂ)⁻¹) * (1 - eaR)⁻¹ +
              (r : ℂ)⁻¹ * ((1 - eaR)⁻¹ - 1)‖ := by ring_nf
          _ ≤ ‖((r : ℂ) - eR)⁻¹ - (r : ℂ)⁻¹‖ * ‖(1 - eaR)⁻¹‖ +
                ‖(r : ℂ)⁻¹‖ * ‖(1 - eaR)⁻¹ - 1‖ := (norm_add_le _ _).trans (by simp)
          _ ≤ (2 * Real.exp (-R) / r ^ 2) * 2 + r⁻¹ * (2 * Real.exp (-α * R)) := by
              have hd_a := hd_one (heaR.symm ▸ hRe2)
              have hi_a' : ‖1 - eaR‖⁻¹ ≤ 2 := by simpa only [norm_inv] using hi_a
              rw [heaR] at hd_a; simp only [norm_inv, hnr]; gcongr
          _ = _ := by ring
      have hd2 : ‖((1 - ((r ^ α : ℝ) : ℂ)) * ((r : ℂ) - eR))⁻¹ -
          ((1 - ((r ^ α : ℝ) : ℂ)) * (r : ℂ))⁻¹‖ ≤ c1 * (2 * Real.exp (-R) / r ^ 2) := by
        rw [show ((1 - ((r ^ α : ℝ) : ℂ)) * ((r : ℂ) - eR))⁻¹ -
          ((1 - ((r ^ α : ℝ) : ℂ)) * (r : ℂ))⁻¹ =
          (1 - ((r ^ α : ℝ) : ℂ))⁻¹ * (((r : ℂ) - eR)⁻¹ - (r : ℂ)⁻¹) by simp only [mul_inv]; ring,
          norm_mul, norm_inv, hc1]; gcongr
      have hd3 : ‖(((α * (r - 1) : ℝ) : ℂ) * (1 - eR))⁻¹ - (((α * (r - 1) : ℝ) : ℂ))⁻¹‖ ≤
          c2 * (2 * Real.exp (-R)) := by
        rw [show (((α * (r - 1) : ℝ) : ℂ) * (1 - eR))⁻¹ - (((α * (r - 1) : ℝ) : ℂ))⁻¹ =
          (((α * (r - 1) : ℝ) : ℂ))⁻¹ * ((1 - eR)⁻¹ - 1) by simp only [mul_inv]; ring,
          norm_mul, norm_inv, hc2]
        have hd_1 := hd_one (heR.symm ▸ hRe_1)
        rw [heR] at hd_1; gcongr
      have hsub3 (a₁ b₁ a₂ b₂ a₃ b₃ : ℂ) :
          ‖(a₁ - a₂ - a₃) - (b₁ - b₂ - b₃)‖ ≤ ‖a₁ - b₁‖ + ‖a₂ - b₂‖ + ‖a₃ - b₃‖ := by
        rw [show (a₁ - a₂ - a₃) - (b₁ - b₂ - b₃) = (a₁ - b₁) - (a₂ - b₂) - (a₃ - b₃) by ring]
        exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      exact (hsub3 _ _ _ _ _ _).trans (by gcongr)
    calc ‖∫ y in -Real.pi..Real.pi, (bfryContourGExt α r (-R + y * I) - L)‖
        ≤ _ * |Real.pi - (-Real.pi)| := intervalIntegral.norm_integral_le_of_norm_le_const hnorm_le
      _ = M R := by
          rw [abs_of_nonneg (by linarith [Real.pi_pos] : 0 ≤ Real.pi - (-Real.pi))]; dsimp [M]; ring
  convert hdiff.add_const ((2 * Real.pi : ℂ) * L) using 1
  · ext R; ring
  · congr 1; dsimp [L]; push_cast; ring

/-- Value of the BFRY Stieltjes kernel contour integral for $r > 0$, $r \neq 1$. -/
theorem bfryKernelIntegral_eq {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 < r) (hr1 : r ≠ 1) :
    ∫ w in Ioi 0, bfryKernelIntegrand α r w = r ^ (α - 1) / (1 - r ^ α) + (α * (r - 1))⁻¹ := by
  let g : ℝ → ℝ := fun x ↦ Real.exp x * bfryKernelIntegrand α r (Real.exp x)
  have hg_int : Integrable g := integrable_bfryExpIntegrand hα0 hα1 hr
  have hJ_lim : Tendsto (fun R : ℝ ↦ ∫ x in -R..R, (g x : ℂ)) atTop
      (𝓝 ((∫ x : ℝ, g x : ℝ) : ℂ)) := by
    have htC := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (intervalIntegral_tendsto_integral hg_int tendsto_neg_atTop_atBot tendsto_id)
    have hcongr : (fun R : ℝ ↦ ((∫ x in -R..R, g x : ℝ) : ℂ)) =
        fun R : ℝ ↦ ∫ x in -R..R, (g x : ℂ) := funext fun R ↦ by
      rw [← Complex.ofRealCLM_apply]
      exact (Complex.ofRealCLM.intervalIntegral_comp_comm
        hg_int.integrableOn.intervalIntegrable).symm
    simpa [Function.comp_def, hcongr] using htC
  have hhorz_lim : Tendsto (fun R : ℝ ↦
      (∫ x in -R..R, bfryContourGExt α r (x - Real.pi * I)) -
        (∫ x in -R..R, bfryContourGExt α r (x + Real.pi * I))) atTop
      (𝓝 ((-2 * Real.pi * I) * ((∫ x : ℝ, g x : ℝ) : ℂ))) := by
    have heq : ∀ R : ℝ, (∫ x in -R..R, bfryContourGExt α r (x - Real.pi * I)) -
          (∫ x in -R..R, bfryContourGExt α r (x + Real.pi * I)) =
          (-2 * Real.pi * I) * ∫ x in -R..R, (g x : ℂ) := fun R ↦ by
      have hc (y : ℝ) (hy : |y| ≤ Real.pi) :
          ContinuousOn (fun x : ℝ ↦ bfryContourGExt α r (x + y * I)) (uIcc (-R) R) :=
        (bfryContourGExt_continuousOn (R := R) hα0 hα1 hr hr1).comp
          (Complex.continuous_ofReal.add continuous_const).continuousOn
          fun x hx ↦ ⟨by simpa using hx, by
            simp [uIcc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi), abs_le.mp hy]⟩
      have hm := hc (-Real.pi) (by simp [abs_of_pos Real.pi_pos])
      simp only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at hm
      rw [← intervalIntegral.integral_sub hm.intervalIntegrable
        (hc Real.pi (by simp [abs_of_pos Real.pi_pos])).intervalIntegrable]
      simp_rw [bfryContourGExt_horz_jump hα0 hα1, intervalIntegral.integral_const_mul]; simp [g]
    simp_rw [heq]; exact hJ_lim.const_mul (-2 * Real.pi * I)
  have hrect_zero : ∀ᶠ R : ℝ in atTop,
      (∫ x in -R..R, bfryContourGExt α r (x - Real.pi * I)) -
        (∫ x in -R..R, bfryContourGExt α r (x + Real.pi * I)) +
        I • (∫ y in -Real.pi..Real.pi, bfryContourGExt α r (R + y * I)) -
        I • (∫ y in -Real.pi..Real.pi, bfryContourGExt α r (-R + y * I)) = 0 := by
    filter_upwards [eventually_gt_atTop (max 0 |Real.log r|)] with R _
    let s : Set ℂ := {0, (Real.log r : ℂ)}
    have hdiff : ∀ z ∈ Ioo (min (-R : ℂ).re R) (max (-R : ℂ).re R) ×ℂ
        Ioo (min (-Real.pi) Real.pi) (max (-Real.pi) Real.pi) \ s,
        DifferentiableAt ℂ (bfryContourGExt α r) z := fun z ⟨⟨_, hzim⟩, hzs⟩ ↦ by
      have hz0 : z ≠ 0 := fun h ↦ hzs (by simp [s, h])
      have hzr : z ≠ (Real.log r : ℂ) := fun h ↦ hzs (by simp [s, h])
      have hz_im : |z.im| ≤ Real.pi := by
        rw [min_eq_left (by linarith [Real.pi_pos]),
          max_eq_right (by linarith [Real.pi_pos])] at hzim
        exact abs_le.mpr ⟨hzim.1.le, hzim.2.le⟩
      exact (bfryContourG_differentiableAt hα0 hα1 hr hr1 hz_im hz0 hzr).congr_of_eventuallyEq
        (Filter.Eventually.mono (Filter.inter_mem (isOpen_ne.mem_nhds hz0)
          (isOpen_ne.mem_nhds hzr)) fun _ h ↦ bfryContourGExt_of_ne h.1 h.2)
    simpa [sub_eq_add_neg, add_assoc] using
      Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
        (bfryContourGExt α r) (-R - Real.pi * I) (R + Real.pi * I) s
        ((Set.countable_singleton _).insert _)
        (by simpa using bfryContourGExt_continuousOn (R := R) hα0 hα1 hr hr1) (by simpa using hdiff)
  have hzero := tendsto_nhds_unique
    ((hhorz_lim.add ((bfryContourGExt_right_tendsto hα0 hr hr1).const_smul I)).sub
      ((bfryContourGExt_left_tendsto hα0 hα1 hr hr1).const_smul I))
    (tendsto_const_nhds.congr' (hrect_zero.mono fun _ h ↦ h.symm))
  have hC : ((∫ x : ℝ, g x : ℝ) : ℂ) =
      ((r ^ (α - 1) / (1 - r ^ α) + (α * (r - 1))⁻¹ : ℝ) : ℂ) := by
    apply mul_left_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero] :
      (-2 * (Real.pi : ℂ) * I) ≠ 0)
    rw [show I • ((2 * (Real.pi : ℂ)) * -((r ^ (α - 1) / (1 - r ^ α) +
        (α * (r - 1))⁻¹ : ℝ) : ℂ)) = (-2 * (Real.pi : ℂ) * I) *
        ((r ^ (α - 1) / (1 - r ^ α) + (α * (r - 1))⁻¹ : ℝ) : ℂ) by
      rw [smul_eq_mul]; ring] at hzero
    rw [← sub_eq_zero, ← hzero]; ring
  rw [(integral_comp_exp (bfryKernelIntegrand α r)).symm]; exact_mod_cast hC

/-- Value of the BFRY Stieltjes kernel integral at $r = 1$. -/
theorem bfryKernelIntegral_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∫ w in Ioi 0, bfryKernelIntegrand α 1 w = (1 - α) / (2 * α) := by
  have hcont : Tendsto (fun r : ℝ ↦ ∫ w in Ioi 0, bfryKernelIntegrand α r w) (𝓝 1)
      (𝓝 (∫ w in Ioi 0, bfryKernelIntegrand α 1 w)) := by
    refine tendsto_integral_filter_of_dominated_convergence (bfryKernelIntegrand α (1 / 2))
      ?_ ?_ (integrableOn_bfryKernelIntegrand hα0 hα1 one_half_pos) ?_
    · filter_upwards [eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1)] with r hr
      exact (integrableOn_bfryKernelIntegrand hα0 hα1 (by linarith)).aestronglyMeasurable
    · filter_upwards [eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1)] with r hr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 0 < w)
      have hs := sin_pi_mul_pos hα0 hα1
      have hden : 0 < w ^ (2 * α) - 2 * w ^ α * Real.cos (Real.pi * α) + 1 := by
        rw [show 2 * α = α * 2 by ring, Real.rpow_mul hw.le, Real.rpow_two]
        exact lt_of_lt_of_le (sq_pos_of_pos hs) (bfryQuad_ge_sin_sq α (w ^ α))
      have hnn : 0 ≤ bfryKernelIntegrand α r w := by
        rw [bfryKernelIntegrand_apply]
        exact mul_nonneg (inv_nonneg.mpr (by linarith)) (div_nonneg (mul_nonneg
          (div_nonneg hs.le Real.pi_pos.le) (Real.rpow_nonneg hw.le _)) hden.le)
      rw [Real.norm_of_nonneg hnn, bfryKernelIntegrand_apply, bfryKernelIntegrand_apply]; gcongr
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 0 < w)
      simp_rw [bfryKernelIntegrand_apply]
      exact (((continuousAt_id.add continuousAt_const).inv₀
        (by change (1 : ℝ) + w ≠ 0; linarith)).mul continuousAt_const).tendsto
  let f : ℝ → ℝ := fun r ↦ α * (r - 1) * r ^ (α - 1) + (1 - r ^ α)
  let f' : ℝ → ℝ := fun r ↦ α * (α - 1) * (r - 1) * r ^ (α - 2)
  let g : ℝ → ℝ := fun r ↦ α * (r - 1) * (1 - r ^ α)
  let g' : ℝ → ℝ := fun r ↦ α * (1 - r ^ α) - α ^ 2 * (r - 1) * r ^ (α - 1)
  have hF_eq : ∀ᶠ r in 𝓝[≠] (1 : ℝ), (∫ w in Ioi 0, bfryKernelIntegrand α r w) = f r / g r := by
    filter_upwards [eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_gt_nhds one_pos)] with r hr1 hr0
    rw [bfryKernelIntegral_eq hα0 hα1 hr0 hr1]
    have hra : 1 - r ^ α ≠ 0 := sub_ne_zero.mpr (rpow_ne_one_of_ne_one hα0 hr0 hr1).symm
    dsimp [f, g]; field_simp [hra, hα0.ne', sub_ne_zero.mpr hr1]
  have hf_der : ∀ᶠ r in 𝓝[≠] (1 : ℝ), HasDerivAt f (f' r) r := by
    filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds one_pos)] with r hr0
    have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ (α - 1)) ((α - 1) * r ^ (α - 2)) r := by
      simpa [show α - 1 - 1 = α - 2 by ring] using
        Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hr0.ne')
    exact (((((hasDerivAt_id r).sub_const 1 |>.const_mul α).mul hd1).add
      ((hasDerivAt_const r 1).sub (Real.hasDerivAt_rpow_const (Or.inl hr0.ne'))))).congr_deriv
      (by dsimp [f']; ring)
  have hg_der : ∀ᶠ r in 𝓝[≠] (1 : ℝ), HasDerivAt g (g' r) r := by
    filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds one_pos)] with r hr0
    exact (((hasDerivAt_id r).sub_const 1 |>.const_mul α).mul
      ((hasDerivAt_const r 1).sub (Real.hasDerivAt_rpow_const (Or.inl hr0.ne')))).congr_deriv
      (by dsimp [g']; ring)
  have hsl : Tendsto (fun r : ℝ ↦ (r ^ α - 1) / (r - 1)) (𝓝[≠] 1) (𝓝 α) := by
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ α) α 1 := by
      simpa using Real.hasDerivAt_rpow_const (p := α) (Or.inl one_ne_zero)
    exact (hasDerivAt_iff_tendsto_slope.mp hd).congr fun r ↦ by rw [slope_def_field, Real.one_rpow]
  have hg_ratio : Tendsto (fun r : ℝ ↦ -((r ^ α - 1) / (r - 1)) - α * r ^ (α - 1))
      (𝓝[≠] 1) (𝓝 (-2 * α)) := by
    have hc_α : ContinuousAt (fun r : ℝ ↦ α * r ^ (α - 1)) 1 := by
      fun_prop (disch := exact Or.inl one_ne_zero)
    have hα_lim : Tendsto (fun r : ℝ ↦ α * r ^ (α - 1)) (𝓝[≠] 1) (𝓝 α) := by
      simpa using hc_α.continuousWithinAt.tendsto
    have ht := hsl.neg.sub hα_lim
    rwa [show -α - α = -2 * α by ring] at ht
  have hg'_ne : ∀ᶠ r in 𝓝[≠] (1 : ℝ), g' r ≠ 0 := by
    filter_upwards [eventually_mem_nhdsWithin,
      hg_ratio.eventually_ne (by linarith : (-2 * α : ℝ) ≠ 0)] with r hr1 hqr
    rw [show g' r = α * (r - 1) * (-((r ^ α - 1) / (r - 1)) - α * r ^ (α - 1)) by
      dsimp [g']; field_simp [sub_ne_zero.mpr hr1]; ring]
    exact mul_ne_zero (mul_ne_zero hα0.ne' (sub_ne_zero.mpr hr1)) hqr
  have hdiv : Tendsto (fun r : ℝ ↦ f' r / g' r) (𝓝[≠] 1) (𝓝 ((1 - α) / (2 * α))) := by
    have hc : ContinuousAt (fun r : ℝ ↦ (α - 1) * r ^ (α - 2)) 1 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const 1 (α - 2) (Or.inl one_ne_zero))
    have hc_lim : Tendsto (fun r : ℝ ↦ (α - 1) * r ^ (α - 2)) (𝓝[≠] 1) (𝓝 (α - 1)) := by
      simpa using hc.continuousWithinAt.tendsto
    have hq := hc_lim.div hg_ratio (by linarith)
    rw [show (α - 1) / (-2 * α) = (1 - α) / (2 * α) by field_simp [hα0.ne']; ring] at hq
    exact hq.congr' (eventually_mem_nhdsWithin.mono fun r hr1 ↦ by
      dsimp [f', g']; field_simp [hα0.ne', sub_ne_zero.mpr hr1]; ring)
  have hfc : ContinuousAt f 1 := by fun_prop (disch := exact Or.inl one_ne_zero)
  have hgc : ContinuousAt g 1 := by fun_prop (disch := exact Or.inl one_ne_zero)
  exact tendsto_nhds_unique (hcont.mono_left nhdsWithin_le_nhds)
    ((HasDerivAt.lhopital_zero_nhdsNE hf_der hg_der hg'_ne
      (by simpa [f] using hfc.continuousWithinAt.tendsto)
      (by simpa [g] using hgc.continuousWithinAt.tendsto) hdiv).congr'
      (hF_eq.mono fun _ h ↦ h.symm))


end

end Papers.arxiv_2609_22952
