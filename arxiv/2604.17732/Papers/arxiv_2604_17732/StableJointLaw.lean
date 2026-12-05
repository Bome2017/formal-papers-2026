module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Michael Grabchak, "Exact Simulation from Tempered Stable Distributions with Infinite
Variation ($\alpha\ge1$)", arXiv:2604.17732 (v1), https://arxiv.org/abs/2604.17732v1.
Original paper copyright (c) 2026 Michael Grabchak, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See Papers/arxiv_2604_17732/README.md.
-/

public import Papers.arxiv_2604_17732.ZolotarevIntegral
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Bivariate Stable Density and Joint Probability Measure

This module formalizes the bivariate joint density $f^*(x, \theta)$ and probability measure
`stableJointMeasure` on $\mathbb{R} \times \mathbb{R}$ for the infinite-variation fully
left-skewed $\alpha$-stable distribution ($\alpha \in [1, 2)$), proving that its first and second
marginals are `leftStableMeasure α 1` and $\mathrm{Uniform}(-\pi / 2, \pi / 2)$ respectively.

## Main declarations

- `stableJointPDFReal`, `stableJointPDFReal_def`, `stableJointMeasure`,
  `stableJointMeasure_def`: bivariate joint density $f^*(x, \theta)$ and joint probability
  measure on $\mathbb{R} \times \mathbb{R}$ for $\alpha \in [1, 2)$.
- `stableJointPDFReal_nonneg`, `measurable_stableJointPDFReal`: nonnegativity and joint Borel
  measurability of `stableJointPDFReal`.
- `integral_stableJointPDFReal_snd_of_ne_zero`, `integral_stableJointPDFReal_snd_one`:
  integrating $f^*(x, \theta)$ over $\theta \in \mathbb{R}$ recovers `leftStablePDFReal α 1 x`.
- `integrable_stableJointPDFReal`, `integral_stableJointPDFReal`,
  `isProbabilityMeasure_stableJointMeasure`: product-Lebesgue integrability, total mass $1$, and
  probability measure instance for `stableJointMeasure`.
- `stableJointMeasure_map_fst_eq_leftStableMeasure`, `stableJointMeasure_map_snd_eq_uniform`:
  identification of the first marginal with `leftStableMeasure α 1` and the second marginal with
  $\mathrm{Uniform}(-\pi / 2, \pi / 2)$.

## Source correspondence

- `SimInfVar.tex`:
  - Section 2.1 (lines 133--140): `stableJointPDFReal`, `stableJointMeasure`, and marginal
    density properties for $\alpha \in (1, 2)$.
  - Section 2.2 (lines 270--273): `stableJointPDFReal`, `stableJointMeasure`, and marginal
    density properties for $\alpha = 1$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_17732

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

/-! ### Bivariate Joint Density and Measure for $\alpha \in [1, 2)$ -/

section BivariateStableDensity

/-- Bivariate joint density $f^*(x, \theta)$ on $\mathbb{R} \times \mathbb{R}$ for the
infinite-variation fully left-skewed $\alpha$-stable law ($\alpha \in [1, 2)$) and auxiliary
uniform angle $\theta \in (-\pi / 2, \pi / 2)$, vanishing outside the support. -/
@[expose] def stableJointPDFReal (α x θ : ℝ) : ℝ :=
  if α ∈ Ioo 1 2 then
    if 0 < x ∧ θ ∈ Ioo (-zolotarevTheta0 α) (Real.pi / 2) then
      (1 / Real.pi) * (α / (α - 1)) * |x| ^ (1 / (α - 1)) * zolotarevV α θ *
        Real.exp (-x ^ (α / (α - 1)) * zolotarevV α θ)
    else if x < 0 ∧ θ ∈ Ioo (-Real.pi / 2) (-zolotarevTheta0 α) then
      (1 / Real.pi) * (α / (α - 1)) * |x| ^ (1 / (α - 1)) * zolotarevV α θ *
        Real.exp (-|x| ^ (α / (α - 1)) * zolotarevV α θ)
    else 0
  else if α = 1 then
    if θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) then
      (1 / 2) * Real.exp (Real.pi * x / 2) * zolotarevV1 θ *
        Real.exp (-Real.exp (Real.pi * x / 2) * zolotarevV1 θ)
    else 0
  else 0

/-- Bivariate joint probability measure on $\mathbb{R} \times \mathbb{R}$ with Lebesgue density
`stableJointPDFReal α`. -/
@[expose] def stableJointMeasure (α : ℝ) : Measure (ℝ × ℝ) :=
  (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (stableJointPDFReal α p.1 p.2))

theorem stableJointPDFReal_def (α x θ : ℝ) : stableJointPDFReal α x θ =
    if α ∈ Ioo 1 2 then
      if 0 < x ∧ θ ∈ Ioo (-zolotarevTheta0 α) (Real.pi / 2) then
        (1 / Real.pi) * (α / (α - 1)) * |x| ^ (1 / (α - 1)) * zolotarevV α θ *
          Real.exp (-x ^ (α / (α - 1)) * zolotarevV α θ)
      else if x < 0 ∧ θ ∈ Ioo (-Real.pi / 2) (-zolotarevTheta0 α) then
        (1 / Real.pi) * (α / (α - 1)) * |x| ^ (1 / (α - 1)) * zolotarevV α θ *
          Real.exp (-|x| ^ (α / (α - 1)) * zolotarevV α θ)
      else 0
    else if α = 1 then
      if θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) then
        (1 / 2) * Real.exp (Real.pi * x / 2) * zolotarevV1 θ *
          Real.exp (-Real.exp (Real.pi * x / 2) * zolotarevV1 θ)
      else 0
    else 0 := rfl

theorem stableJointMeasure_def (α : ℝ) : stableJointMeasure α =
    (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (stableJointPDFReal α p.1 p.2)) := rfl
private lemma stableJointPDFReal_eq_indicator_pos {α x : ℝ} (hα : α ∈ Ioo 1 2) (hx : 0 < x) :
    (fun θ : ℝ ↦ stableJointPDFReal α x θ) =
      (Ioo (-zolotarevTheta0 α) (Real.pi / 2)).indicator (fun θ ↦ (1 / Real.pi) * (α / (α - 1)) *
        |x| ^ (1 / (α - 1)) * zolotarevV α θ * Real.exp (-x ^ (α / (α - 1)) * zolotarevV α θ)) := by
  ext θ; rw [stableJointPDFReal_def]
  by_cases hθ : θ ∈ Ioo (-zolotarevTheta0 α) (Real.pi / 2) <;>
    simp only [Set.indicator_apply, hα, hx, hx.not_gt, hθ, true_and, and_false, false_and,
      ↓reduceIte]
private lemma stableJointPDFReal_eq_indicator_neg {α x : ℝ} (hα : α ∈ Ioo 1 2) (hx : x < 0) :
    (fun θ : ℝ ↦ stableJointPDFReal α x θ) =
      (Ioo (-Real.pi / 2) (-zolotarevTheta0 α)).indicator (fun θ ↦ (1 / Real.pi) * (α / (α - 1)) *
        |x| ^ (1 / (α - 1)) * zolotarevV α θ *
        Real.exp (-|x| ^ (α / (α - 1)) * zolotarevV α θ)) := by
  ext θ; rw [stableJointPDFReal_def]
  by_cases hθ : θ ∈ Ioo (-Real.pi / 2) (-zolotarevTheta0 α) <;>
    simp only [Set.indicator_apply, hα, hx, hx.not_gt, hθ, false_and, true_and, and_false,
      ↓reduceIte]
private lemma stableJointPDFReal_eq_indicator_one (x : ℝ) :
    (fun θ : ℝ ↦ stableJointPDFReal 1 x θ) =
      (Ioo (-Real.pi / 2) (Real.pi / 2)).indicator (fun θ ↦ (1 / 2) * Real.exp (Real.pi * x / 2) *
        zolotarevV1 θ * Real.exp (-Real.exp (Real.pi * x / 2) * zolotarevV1 θ)) := by
  ext θ; rw [stableJointPDFReal_def]; have h1 : (1 : ℝ) ∉ Ioo 1 2 := by norm_num
  by_cases hθ : θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) <;>
    simp only [Set.indicator_apply, h1, hθ, ↓reduceIte]

/-- Nonnegativity of `stableJointPDFReal` everywhere on $\mathbb{R} \times \mathbb{R}$. -/
theorem stableJointPDFReal_nonneg (α x θ : ℝ) : 0 ≤ stableJointPDFReal α x θ := by
  rw [stableJointPDFReal_def]; split_ifs with hα hpos hneg h1 hθ <;> try exact le_rfl
  · have hV := zolotarevV_nonneg hα ⟨(by linarith [zolotarevTheta0_lt_pi_div_two hα] :
      -Real.pi / 2 ≤ -zolotarevTheta0 α).trans hpos.2.1.le, hpos.2.2.le⟩
    have hα1 : 0 < α - 1 := sub_pos.mpr hα.1
    have hα0 : 0 < α := zero_lt_one.trans hα.1; positivity
  · have hV := zolotarevV_nonneg hα
      ⟨hneg.2.1.le, hneg.2.2.le.trans (by linarith [zolotarevTheta0_pos hα, Real.pi_pos])⟩
    have hα1 : 0 < α - 1 := sub_pos.mpr hα.1
    have hα0 : 0 < α := zero_lt_one.trans hα.1; positivity
  · have hV := zolotarevV1_nonneg (Ioo_subset_Icc_self hθ); positivity

/-- Joint Borel measurability of `stableJointPDFReal α` on $\mathbb{R} \times \mathbb{R}$. -/
@[fun_prop] theorem measurable_stableJointPDFReal (α : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ stableJointPDFReal α p.1 p.2) := by
  have hV : Measurable (fun θ ↦ zolotarevV α θ) := by
    simp_rw [zolotarevV_def]
    exact Measurable.ite (measurableSet_singleton _) measurable_const (by fun_prop)
  have hV1 : Measurable zolotarevV1 := by
    rw [show zolotarevV1 = fun θ ↦ if θ = Real.pi / 2 then 2 / (Real.pi * Real.exp 1)
        else (1 - 2 / Real.pi * θ) / Real.cos θ *
          Real.exp ((θ - Real.pi / 2) * (Real.sin θ / Real.cos θ)) by
      ext θ; rw [zolotarevV1_def, Real.tan_eq_sin_div_cos] ]
    exact Measurable.ite (measurableSet_singleton _) measurable_const (by fun_prop)
  unfold stableJointPDFReal; split_ifs with hα h1
  · exact Measurable.ite ((measurableSet_Ioi.preimage measurable_fst).inter
      (measurableSet_Ioo.preimage measurable_snd)) (by fun_prop)
      (Measurable.ite ((measurableSet_Iio.preimage measurable_fst).inter
        (measurableSet_Ioo.preimage measurable_snd)) (by fun_prop) measurable_const)
  · exact Measurable.ite (measurableSet_Ioo.preimage measurable_snd) (by fun_prop) measurable_const
  · exact measurable_const

/-- Integrating `stableJointPDFReal α x θ` over $\theta$ recovers `leftStablePDFReal α 1 x` for
$\alpha \in (1, 2)$ and $x \ne 0$. -/
theorem integral_stableJointPDFReal_snd_of_ne_zero {α x : ℝ} (hα : α ∈ Ioo 1 2) (hx : x ≠ 0) :
    ∫ θ, stableJointPDFReal α x θ = leftStablePDFReal α 1 x := by
  rcases hx.lt_or_gt with hxn | hxp
  · rw [stableJointPDFReal_eq_indicator_neg hα hxn, integral_indicator measurableSet_Ioo,
      leftStablePDFReal_eq_integral_zolotarev_of_neg hα hxn]
    simp_rw [mul_assoc ((1 / Real.pi) * (α / (α - 1)) * |x| ^ (1 / (α - 1)))]
    rw [integral_const_mul]
  · rw [stableJointPDFReal_eq_indicator_pos hα hxp, integral_indicator measurableSet_Ioo,
      leftStablePDFReal_eq_integral_zolotarev_of_pos hα hxp]
    simp_rw [mul_assoc ((1 / Real.pi) * (α / (α - 1)) * |x| ^ (1 / (α - 1)))]
    rw [integral_const_mul]

/-- Integrating `stableJointPDFReal 1 x θ` over $\theta$ recovers `leftStablePDFReal 1 1 x` for
all $x \in \mathbb{R}$. -/
theorem integral_stableJointPDFReal_snd_one (x : ℝ) :
    ∫ θ, stableJointPDFReal 1 x θ = leftStablePDFReal 1 1 x := by
  rw [stableJointPDFReal_eq_indicator_one x, integral_indicator measurableSet_Ioo,
    leftStablePDFReal_one_eq_integral_zolotarev x]
  simp_rw [mul_assoc ((1 / 2) * Real.exp (Real.pi * x / 2))]; rw [integral_const_mul]
private lemma integrableOn_mul_exp_neg_mul {V : ℝ → ℝ} {a b c : ℝ} (hc : 0 < c)
    (hcont : ContinuousOn V (Ioo a b)) (hnn : ∀ θ ∈ Ioo a b, 0 ≤ V θ) :
    IntegrableOn (fun θ ↦ V θ * Real.exp (-c * V θ)) (Ioo a b) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp [Real.volume_Ioo]⟩
  refine IntegrableOn.mono_set (Integrable.mono' (integrable_const (1 / c))
    ((hcont.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul hcont))).aestronglyMeasurable measurableSet_Ioo) ?_) subset_rfl
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  have hle : c * V θ ≤ Real.exp (c * V θ) := by linarith [Real.add_one_le_exp (c * V θ)]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnn θ hθ) (Real.exp_pos _).le), neg_mul,
    Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hc]; nlinarith
private lemma integrable_indicator_const_mul_exp {V : ℝ → ℝ} {a b c K : ℝ} (hc : 0 < c)
    (hcont : ContinuousOn V (Ioo a b)) (hnn : ∀ θ ∈ Ioo a b, 0 ≤ V θ) :
    Integrable ((Ioo a b).indicator fun θ ↦ K * V θ * Real.exp (-c * V θ)) :=
  (IntegrableOn.integrable_indicator
    ((integrableOn_mul_exp_neg_mul hc hcont hnn).const_mul K) measurableSet_Ioo).congr
    (ae_of_all _ fun θ ↦ by simp only [Set.indicator_apply]; split_ifs <;> ring)
private lemma integrable_norm_snd_of_eq {α : ℝ}
    (hmarg : ∀ᵐ x, ∫ θ, stableJointPDFReal α x θ = leftStablePDFReal α 1 x) :
    Integrable (fun x ↦ ∫ θ, ‖stableJointPDFReal α x θ‖) := by
  refine (integrable_leftStablePDFReal α 1).congr ?_; filter_upwards [hmarg] with x hx
  rw [← hx]; exact integral_congr_ae (ae_of_all _ fun θ ↦
    (Real.norm_of_nonneg (stableJointPDFReal_nonneg α x θ)).symm)

/-- Product-Lebesgue integrability of `stableJointPDFReal α` on $\mathbb{R} \times \mathbb{R}$. -/
theorem integrable_stableJointPDFReal (α : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ stableJointPDFReal α p.1 p.2) := by
  rw [Measure.volume_eq_prod]; by_cases hα : α ∈ Ioo 1 2
  · rw [integrable_prod_iff (measurable_stableJointPDFReal α).aestronglyMeasurable]
    refine ⟨?_, integrable_norm_snd_of_eq (Filter.Eventually.mono
      (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))
      fun x hx ↦ integral_stableJointPDFReal_snd_of_ne_zero hα hx)⟩
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
    rcases (mem_compl_singleton_iff.mp hx).lt_or_gt with hxn | hxp
    · rw [stableJointPDFReal_eq_indicator_neg hα hxn]
      exact integrable_indicator_const_mul_exp (Real.rpow_pos_of_pos (abs_pos.mpr hxn.ne)
        (α / (α - 1))) (continuousOn_zolotarevV_left hα) (fun θ hθ ↦ zolotarevV_nonneg hα
          ⟨hθ.1.le, hθ.2.le.trans (by linarith [zolotarevTheta0_pos hα, Real.pi_pos])⟩)
    · rw [stableJointPDFReal_eq_indicator_pos hα hxp]
      exact integrable_indicator_const_mul_exp (Real.rpow_pos_of_pos hxp (α / (α - 1)))
        ((continuousOn_zolotarevV_right hα).mono Ioo_subset_Ioc_self)
        (fun θ hθ ↦ zolotarevV_nonneg hα ⟨(by linarith [zolotarevTheta0_lt_pi_div_two hα] :
          -Real.pi / 2 ≤ -zolotarevTheta0 α).trans hθ.1.le, hθ.2.le⟩)
  · rcases eq_or_ne α 1 with rfl | hne1
    · rw [integrable_prod_iff (measurable_stableJointPDFReal 1).aestronglyMeasurable]
      exact ⟨ae_of_all _ fun x ↦ by
        rw [stableJointPDFReal_eq_indicator_one x]
        exact integrable_indicator_const_mul_exp (Real.exp_pos (Real.pi * x / 2))
          (continuousOn_zolotarevV1.mono Ioo_subset_Ioc_self)
          (fun θ hθ ↦ zolotarevV1_nonneg (Ioo_subset_Icc_self hθ)),
        integrable_norm_snd_of_eq (ae_of_all _ integral_stableJointPDFReal_snd_one)⟩
    · rw [show (fun p : ℝ × ℝ ↦ stableJointPDFReal α p.1 p.2) = 0 by
        ext p; simp only [Pi.zero_apply, stableJointPDFReal_def, hα, hne1, ↓reduceIte] ]
      exact integrable_zero _ _ _
private lemma integrable_stableJointPDFReal_prod (α : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ stableJointPDFReal α p.1 p.2) (volume.prod volume) :=
  (Measure.volume_eq_prod (α := ℝ) (β := ℝ)) ▸ integrable_stableJointPDFReal α

/-- Total integral of `stableJointPDFReal α` over $\mathbb{R} \times \mathbb{R}$ equals $1$ for
all $\alpha \in [1, 2)$. -/
theorem integral_stableJointPDFReal {α : ℝ} (hα : α ∈ Ico 1 2) :
    ∫ p : ℝ × ℝ, stableJointPDFReal α p.1 p.2 = 1 := by
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ (integrable_stableJointPDFReal_prod α)]
  rcases eq_or_lt_of_le hα.1 with rfl | hgt
  · simp_rw [integral_stableJointPDFReal_snd_one]
    exact integral_leftStablePDFReal (by norm_num) one_pos
  · rw [integral_congr_ae (Filter.Eventually.mono (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))
      fun x hx ↦ integral_stableJointPDFReal_snd_of_ne_zero ⟨hgt, hα.2⟩ hx)]
    exact integral_leftStablePDFReal ⟨zero_lt_one.trans hgt, hα.2⟩ one_pos

/-- For $\alpha \in [1, 2)$, `stableJointMeasure α` is a probability measure on
$\mathbb{R} \times \mathbb{R}$. -/
theorem isProbabilityMeasure_stableJointMeasure {α : ℝ} (hα : α ∈ Ico 1 2) :
    IsProbabilityMeasure (stableJointMeasure α) :=
  ⟨by rw [stableJointMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_stableJointPDFReal_prod α)
      (ae_of_all _ fun p ↦ stableJointPDFReal_nonneg α p.1 p.2),
    ← Measure.volume_eq_prod, integral_stableJointPDFReal hα, ENNReal.ofReal_one]⟩
private lemma withDensity_map_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → ℝ} {g : β → ℝ} {proj : α → β}
    (hproj : Measurable proj) (hf : Integrable f μ) (hf_nn : ∀ p, 0 ≤ f p)
    (hg : Integrable g ν) (hg_nn : ∀ y, 0 ≤ g y)
    (hset : ∀ s, MeasurableSet s → ∫ p in proj ⁻¹' s, f p ∂μ = ∫ y in s, g y ∂ν) :
    (μ.withDensity fun p ↦ ENNReal.ofReal (f p)).map proj =
      ν.withDensity fun y ↦ ENNReal.ofReal (g y) := by
  ext s hs
  rw [Measure.map_apply hproj hs, withDensity_apply _ (hproj hs), withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrableOn (ae_of_all _ hf_nn),
    ← ofReal_integral_eq_lintegral_ofReal hg.integrableOn (ae_of_all _ hg_nn), hset s hs]
private lemma withDensity_prod_map_fst_eq {f : ℝ × ℝ → ℝ} {g : ℝ → ℝ}
    (hf : Integrable f (volume.prod volume)) (hf_nn : ∀ p, 0 ≤ f p)
    (hg : Integrable g) (hg_nn : ∀ x, 0 ≤ g x) (hmarg : ∀ᵐ x, ∫ y, f (x, y) = g x) :
    ((volume.prod volume).withDensity fun p ↦ ENNReal.ofReal (f p)).map Prod.fst =
      volume.withDensity fun x ↦ ENNReal.ofReal (g x) := by
  refine withDensity_map_eq measurable_fst hf hf_nn hg hg_nn fun s hs ↦ ?_
  rw [← integral_indicator (measurable_fst hs),
    MeasureTheory.integral_prod _ (hf.indicator (measurable_fst hs)), ← integral_indicator hs]
  simp_rw [show ∀ x : ℝ, (∫ y, (Prod.fst ⁻¹' s).indicator f (x, y)) =
      s.indicator (fun x ↦ ∫ y, f (x, y)) x from fun x ↦ by by_cases hx : x ∈ s <;> simp [hx] ]
  refine integral_congr_ae ?_; filter_upwards [hmarg] with x hx
  by_cases hxs : x ∈ s <;> simp [hxs, hx]
private lemma withDensity_prod_map_snd_eq {f : ℝ × ℝ → ℝ} {g : ℝ → ℝ}
    (hf : Integrable f (volume.prod volume)) (hf_nn : ∀ p, 0 ≤ f p)
    (hg : Integrable g) (hg_nn : ∀ y, 0 ≤ g y) (hmarg : ∀ᵐ y, ∫ x, f (x, y) = g y) :
    ((volume.prod volume).withDensity fun p ↦ ENNReal.ofReal (f p)).map Prod.snd =
      volume.withDensity fun y ↦ ENNReal.ofReal (g y) := by
  refine withDensity_map_eq measurable_snd hf hf_nn hg hg_nn fun s hs ↦ ?_
  rw [← integral_indicator (measurable_snd hs),
    MeasureTheory.integral_prod_symm _ (hf.indicator (measurable_snd hs)), ← integral_indicator hs]
  simp_rw [show ∀ y : ℝ, (∫ x, (Prod.snd ⁻¹' s).indicator f (x, y)) =
      s.indicator (fun y ↦ ∫ x, f (x, y)) y from fun y ↦ by by_cases hy : y ∈ s <;> simp [hy] ]
  refine integral_congr_ae ?_; filter_upwards [hmarg] with y hy
  by_cases hys : y ∈ s <;> simp [hys, hy]

/-- The first marginal of `stableJointMeasure α` is `leftStableMeasure α 1` for
$\alpha \in [1, 2)$. -/
theorem stableJointMeasure_map_fst_eq_leftStableMeasure {α : ℝ} (hα : α ∈ Ico 1 2) :
    (stableJointMeasure α).map Prod.fst = leftStableMeasure α 1 := by
  rw [stableJointMeasure_def, leftStableMeasure_eq_withDensity]
  refine withDensity_prod_map_fst_eq (integrable_stableJointPDFReal_prod α)
    (fun p ↦ stableJointPDFReal_nonneg α p.1 p.2) (integrable_leftStablePDFReal α 1)
    (leftStablePDFReal_nonneg α 1) ?_
  rcases eq_or_lt_of_le hα.1 with rfl | hgt
  · exact ae_of_all _ integral_stableJointPDFReal_snd_one
  · exact Filter.Eventually.mono (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))
      fun x hx ↦ integral_stableJointPDFReal_snd_of_ne_zero ⟨hgt, hα.2⟩ hx
private lemma integral_rpow_mul_exp_neg_rpow {p V : ℝ} (hp : 0 < p) (hV : 0 < V) :
    ∫ x in Ioi (0 : ℝ), p * x ^ (p - 1) * V * Real.exp (-V * x ^ p) = 1 := by
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg (g := fun x ↦ -Real.exp (-V * x ^ p))
    ((Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.rpow_const fun _ ↦ Or.inr hp.le))).neg.continuousWithinAt)
    (fun x hx ↦ (((Real.hasDerivAt_rpow_const
      (Or.inl hx.ne')).const_mul (-V)).exp.neg).congr_deriv (by ring))
    (fun x hx ↦ by have := Real.rpow_pos_of_pos hx (p - 1); positivity)
    (by simpa using (Real.tendsto_exp_atBot.comp
      ((tendsto_rpow_atTop hp).const_mul_atTop_of_neg (neg_lt_zero.mpr hV))).neg)]
  simp [Real.zero_rpow hp.ne']
private lemma integral_rpow_const_div_pi {α W : ℝ} (hα : 1 < α) (hW : 0 < W) :
    ∫ x in Ioi (0 : ℝ), (1 / Real.pi) * (α / (α - 1)) * x ^ (1 / (α - 1)) * W *
      Real.exp (-W * x ^ (α / (α - 1))) = Real.pi⁻¹ := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have h1 := integral_rpow_mul_exp_neg_rpow (div_pos (zero_lt_one.trans hα) hα1) hW
  rw [show α / (α - 1) - 1 = 1 / (α - 1) by field_simp [hα1.ne']; ring] at h1
  rw [show ∫ x in Ioi (0 : ℝ), (1 / Real.pi) * (α / (α - 1)) * x ^ (1 / (α - 1)) * W *
        Real.exp (-W * x ^ (α / (α - 1))) = (1 / Real.pi) * ∫ x in Ioi (0 : ℝ),
        (α / (α - 1)) * x ^ (1 / (α - 1)) * W * Real.exp (-W * x ^ (α / (α - 1))) by
      rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring), h1]; ring
private lemma integral_stableJointPDFReal_fst_of_mem {α θ : ℝ} (hα : α ∈ Ico 1 2)
    (hθ : θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) (hθ₀ : θ ≠ -zolotarevTheta0 α) :
    ∫ x, stableJointPDFReal α x θ = Real.pi⁻¹ := by
  rcases eq_or_lt_of_le hα.1 with rfl | hgt
  · let V := zolotarevV1 θ; have hV : 0 < V := zolotarevV1_pos ⟨hθ.1, hθ.2.le⟩
    have h1n : (1 : ℝ) ∉ Ioo 1 2 := by norm_num
    have h_exp : ∫ y : ℝ, (1 / 2) * Real.exp y * V * Real.exp (-Real.exp y * V) = 1 / 2 := by
      rw [show ∫ y : ℝ, (1 / 2) * Real.exp y * V * Real.exp (-Real.exp y * V) =
            (1 / 2) * ∫ y : ℝ, Real.exp y • (V * Real.exp (-V * Real.exp y)) by
          rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun y ↦ by
            dsimp only; rw [smul_eq_mul, show -Real.exp y * V = -V * Real.exp y by ring]; ring),
        integral_comp_exp (fun t : ℝ ↦ V * Real.exp (-V * t)),
        show ∫ t in Ioi (0 : ℝ), V * Real.exp (-V * t) = 1 by
          rw [← integral_rpow_mul_exp_neg_rpow one_pos hV]; congr 1; ext t
          simp only [sub_self, Real.rpow_zero, Real.rpow_one, one_mul], mul_one]
    rw [show (fun x : ℝ ↦ stableJointPDFReal 1 x θ) = fun x : ℝ ↦ (1 / 2) *
          Real.exp ((Real.pi / 2) * x) * V * Real.exp (-Real.exp ((Real.pi / 2) * x) * V) by
          ext x; simp only [stableJointPDFReal_def, h1n, hθ, ↓reduceIte, V]
          rw [show Real.pi * x / 2 = (Real.pi / 2) * x by ring],
        MeasureTheory.Measure.integral_comp_mul_left (g := fun y : ℝ ↦
          (1 / 2) * Real.exp y * V * Real.exp (-Real.exp y * V)) (Real.pi / 2),
        h_exp, abs_of_pos (inv_pos.mpr Real.pi_div_two_pos), smul_eq_mul]
    field_simp [Real.pi_ne_zero]
  · have hα' : α ∈ Ioo 1 2 := ⟨hgt, hα.2⟩; let V := zolotarevV α θ
    rcases lt_or_gt_of_ne hθ₀ with hlt | hgt0
    · have hmem : θ ∈ Ioo (-Real.pi / 2) (-zolotarevTheta0 α) := ⟨hθ.1, hlt⟩
      have hnot_r : θ ∉ Ioo (-zolotarevTheta0 α) (Real.pi / 2) := fun h ↦ by linarith [h.1, hlt]
      rw [show (fun x : ℝ ↦ stableJointPDFReal α x θ) = (Iio (0 : ℝ)).indicator (fun x : ℝ ↦
            (1 / Real.pi) * (α / (α - 1)) * (-x) ^ (1 / (α - 1)) * V *
              Real.exp (-V * (-x) ^ (α / (α - 1)))) by
            ext x; simp only [Set.indicator_apply, Set.mem_Iio, stableJointPDFReal_def, hα']
            by_cases hxn : x < 0
            · simp only [hxn, hxn.not_gt, hmem, false_and, true_and, ↓reduceIte, abs_of_neg hxn, V]
              congr 1; rw [show -(-x) ^ (α / (α - 1)) * V = -V * (-x) ^ (α / (α - 1)) by ring]
            · simp only [hxn, hnot_r, and_false, false_and, ↓reduceIte],
          integral_indicator measurableSet_Iio, ← integral_Iic_eq_integral_Iio,
          integral_comp_neg_Iic (0 : ℝ) (fun x : ℝ ↦ (1 / Real.pi) * (α / (α - 1)) *
            x ^ (1 / (α - 1)) * V * Real.exp (-V * x ^ (α / (α - 1)))), neg_zero]
      exact integral_rpow_const_div_pi hgt (zolotarevV_pos_of_mem_Ioo_left hα' ⟨hθ.1, hlt⟩)
    · have hmem : θ ∈ Ioo (-zolotarevTheta0 α) (Real.pi / 2) := ⟨hgt0, hθ.2⟩
      have hnot_l : θ ∉ Ioo (-Real.pi / 2) (-zolotarevTheta0 α) := fun h ↦ by linarith [h.2, hgt0]
      rw [show (fun x : ℝ ↦ stableJointPDFReal α x θ) = (Ioi (0 : ℝ)).indicator (fun x : ℝ ↦
            (1 / Real.pi) * (α / (α - 1)) * x ^ (1 / (α - 1)) * V *
              Real.exp (-V * x ^ (α / (α - 1)))) by
            ext x; simp only [Set.indicator_apply, Set.mem_Ioi, stableJointPDFReal_def, hα']
            by_cases hxp : 0 < x
            · simp only [hxp, hmem, true_and, ↓reduceIte, abs_of_pos hxp, V]
              congr 1; rw [show -x ^ (α / (α - 1)) * V = -V * x ^ (α / (α - 1)) by ring]
            · simp only [hxp, hnot_l, and_false, false_and, ↓reduceIte],
          integral_indicator measurableSet_Ioi]
      exact integral_rpow_const_div_pi hgt (zolotarevV_pos_of_mem_Ioc_right hα' ⟨hgt0, hθ.2.le⟩)

/-- The second marginal of `stableJointMeasure α` is `Uniform(-π / 2, π / 2)` for
$\alpha \in [1, 2)$. -/
theorem stableJointMeasure_map_snd_eq_uniform {α : ℝ} (hα : α ∈ Ico 1 2) :
    (stableJointMeasure α).map Prod.snd =
      TauCeti.Probability.uniformMeasure (-Real.pi / 2) (Real.pi / 2) := by
  have hunif_eq : TauCeti.Probability.uniformPDFReal (-Real.pi / 2) (Real.pi / 2) =
      (Ioc (-Real.pi / 2) (Real.pi / 2)).indicator
        (fun _ ↦ (Real.pi / 2 - (-Real.pi / 2))⁻¹) := by
    ext θ; by_cases hθ : θ ∈ Ioc (-Real.pi / 2) (Real.pi / 2)
    · rw [TauCeti.Probability.uniformPDFReal_of_mem hθ, indicator_of_mem hθ]
    · rw [TauCeti.Probability.uniformPDFReal_of_notMem hθ, indicator_of_notMem hθ]
  rw [stableJointMeasure_def, TauCeti.Probability.uniformMeasure_eq_withDensity]
  simp_rw [TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal]
  refine withDensity_prod_map_snd_eq (integrable_stableJointPDFReal_prod α)
    (fun p ↦ stableJointPDFReal_nonneg α p.1 p.2)
    (hunif_eq ▸ (integrableOn_const (by simp [Real.volume_Ioc])).integrable_indicator
      measurableSet_Ioc)
    (fun θ ↦ hunif_eq ▸ indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr (by linarith [Real.pi_pos])) θ)
    ?_
  filter_upwards [Filter.Eventually.and (compl_mem_ae_iff.mpr (measure_singleton (Real.pi / 2)))
    (compl_mem_ae_iff.mpr (measure_singleton (-zolotarevTheta0 α)))] with θ ⟨hne_pi, hne_θ₀⟩
  by_cases hθ_mem : θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)
  · rw [integral_stableJointPDFReal_fst_of_mem hα hθ_mem hne_θ₀,
      TauCeti.Probability.uniformPDFReal_of_mem ⟨hθ_mem.1, hθ_mem.2.le⟩]; congr 1; ring
  · rw [TauCeti.Probability.uniformPDFReal_of_notMem fun h ↦
      hθ_mem ⟨h.1, lt_of_le_of_ne h.2 hne_pi⟩,
      show (fun x : ℝ ↦ stableJointPDFReal α x θ) = 0 by
        ext x; simp only [Pi.zero_apply, stableJointPDFReal_def]
        split_ifs with hα' hpos hneg h1 <;> try rfl
        · exact absurd hpos.2 (fun h ↦ hθ_mem ⟨(by linarith [zolotarevTheta0_lt_pi_div_two hα'] :
            -Real.pi / 2 < -zolotarevTheta0 α).trans h.1, h.2⟩)
        · exact absurd hneg.2 (fun h ↦ hθ_mem ⟨h.1, h.2.trans (by
            linarith [zolotarevTheta0_pos hα', Real.pi_pos] : -zolotarevTheta0 α < Real.pi / 2)⟩)]
    exact integral_zero ℝ ℝ

end BivariateStableDensity

end Papers.arxiv_2604_17732

end
