module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rhitankar Bandyopadhyay and Malay Ghosh,
"Asymptotic Minimax Estimation under Global--Local Priors", arXiv:2607.29498 (v1),
https://arxiv.org/abs/2607.29498. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2607_29498.InverseGammaLemmas
public import Papers.arxiv_2607_29498.Risk

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Asymptotic Minimaxity and Posterior Contraction under Inverse-Gamma Variance Priors

This module formalizes the null-coordinate Gaussian exponential-quadratic moment bound, the
Gaussian tail moment bound, Theorem 3, and Theorem 4 of `arXiv:2607.29498v1` ("Asymptotic
Minimax Estimation under Global--Local
Priors" by Rhitankar Bandyopadhyay and Malay Ghosh).

## Main declarations

- **Null-coordinate Gaussian moment bound**:
  `integral_sq_mul_exp_gaussianReal_le`.
- **Gaussian tail moment bound**:
  `setIntegral_abs_rpow_gaussianReal_le`.
- **Theorem 3**:
  `thm_ig1`.
- **Theorem 4**:
  `thm_ig2`.
- **Joint non-vacuity witness**:
  `inverse_gamma_theorems_hypotheses_nonvacuous`.

## Source correspondence

Read against `main.tex` (`arXiv:2607.29498v1`, Sections 3 & 5):

- Null-coordinate Gaussian exponential-quadratic moment bound (`\label{eq:t1-ig-2}`, line 639):
  `integral_sq_mul_exp_gaussianReal_le`.
- Gaussian tail moment bound (`\label{eq:t1-ig-10}`, lines 707–709):
  `setIntegral_abs_rpow_gaussianReal_le`.
- Theorem 3 (`\label{thm:ig1}`, lines 175–188): `thm_ig1`.
- Theorem 4 (`\label{thm:ig2}`, lines 197–206): `thm_ig2`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2607_29498

/-! ### 1. Gaussian Moment Bounds (`\label{eq:t1-ig-2}` and `\label{eq:t1-ig-10}`) -/

section GaussianMoments

private lemma gaussianPDFReal_mul_sq_mul_exp_eq {α β σ₀Sq : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hσ0 : 0 < σ₀Sq) (hsub : σ₀Sq < β / α) :
    let r : ℝ := 1 - α * σ₀Sq / β
    let v₁ : ℝ := σ₀Sq / r
    0 < r ∧ 0 < v₁ ∧
      ∀ x : ℝ, gaussianPDFReal 0 (Real.toNNReal σ₀Sq) x *
        (x ^ 2 * Real.exp (α * x ^ 2 / (2 * β))) =
      r ^ (-(1 / 2 : ℝ)) * (gaussianPDFReal 0 (Real.toNNReal v₁) x * x ^ 2) := by
  have hασ : α * σ₀Sq < β := (lt_div_iff₀' hα).mp hsub
  let r : ℝ := 1 - α * σ₀Sq / β
  have hr_pos : 0 < r := sub_pos.mpr ((div_lt_one hβ).mpr hασ)
  let v₁ : ℝ := σ₀Sq / r
  have hv₁_pos : 0 < v₁ := div_pos hσ0 hr_pos
  refine ⟨hr_pos, hv₁_pos, fun x ↦ ?_⟩
  rw [gaussianPDFReal_def, gaussianPDFReal_def,
    Real.coe_toNNReal _ hσ0.le, Real.coe_toNNReal _ hv₁_pos.le]
  dsimp only []
  rw [sub_zero]
  have hsqrt : (√(2 * Real.pi * σ₀Sq))⁻¹ = r ^ (-(1 / 2 : ℝ)) * (√(2 * Real.pi * v₁))⁻¹ := by
    have hsq_v1 : (√(2 * Real.pi * v₁))⁻¹ = (√(2 * Real.pi * σ₀Sq))⁻¹ * r ^ (1 / 2 : ℝ) := by
      have hprod : 2 * Real.pi * v₁ = (2 * Real.pi * σ₀Sq) * r⁻¹ := by
        dsimp only [v₁]; field_simp [hr_pos.ne']
      rw [hprod, Real.sqrt_mul (by positivity), mul_inv, Real.sqrt_inv, inv_inv,
        Real.sqrt_eq_rpow r]
    rw [hsq_v1, mul_left_comm (r ^ (-(1 / 2 : ℝ))), ← Real.rpow_add hr_pos]
    norm_num
  have hexp : Real.exp (-(x ^ 2) / (2 * σ₀Sq)) * Real.exp (α * x ^ 2 / (2 * β)) =
      Real.exp (-(x ^ 2) / (2 * v₁)) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [v₁, r]
    field_simp [hσ0.ne', hβ.ne', hr_pos.ne']
    ring
  calc (√(2 * Real.pi * σ₀Sq))⁻¹ * Real.exp (-(x ^ 2) / (2 * σ₀Sq)) *
        (x ^ 2 * Real.exp (α * x ^ 2 / (2 * β)))
      = (√(2 * Real.pi * σ₀Sq))⁻¹ *
          (Real.exp (-(x ^ 2) / (2 * σ₀Sq)) * Real.exp (α * x ^ 2 / (2 * β))) * x ^ 2 := by ring
    _ = r ^ (-(1 / 2 : ℝ)) * ((√(2 * Real.pi * v₁))⁻¹ *
          Real.exp (-(x ^ 2) / (2 * v₁)) * x ^ 2) := by rw [hsqrt, hexp]; ring

private lemma integrable_sq_mul_exp_gaussianReal {α β σ₀Sq : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hσ0 : 0 < σ₀Sq) (hsub : σ₀Sq < β / α) :
    Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (α * x ^ 2 / (2 * β)))
      (gaussianReal 0 (Real.toNNReal σ₀Sq)) := by
  obtain ⟨hr_pos, hv₁_pos, hpt⟩ := gaussianPDFReal_mul_sq_mul_exp_eq hα hβ hσ0 hsub
  let r : ℝ := 1 - α * σ₀Sq / β
  let v₁ : ℝ := σ₀Sq / r
  have hv₀_ne : Real.toNNReal σ₀Sq ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr hσ0)
  have hv₁_ne : Real.toNNReal v₁ ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr hv₁_pos)
  have hv₁_int : Integrable (fun x : ℝ ↦ gaussianPDFReal 0 (Real.toNNReal v₁) x * x ^ 2) := by
    have h2 := (memLp_id_gaussianReal 2 (μ := (0 : ℝ)) (v := Real.toNNReal v₁)).integrable_sq
    rw [gaussianReal_of_var_ne_zero _ hv₁_ne,
      integrable_withDensity_iff (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h2
    refine h2.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [id]
    rw [toReal_gaussianPDF, mul_comm]
  rw [gaussianReal_of_var_ne_zero _ hv₀_ne,
    integrable_withDensity_iff (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (hv₁_int.const_mul (r ^ (-(1 / 2 : ℝ)))).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only []
  rw [toReal_gaussianPDF]
  have hx := hpt x
  dsimp only [r, v₁]
  linarith

/-- **Null-Coordinate Gaussian Exponential-Quadratic Moment Bound (`\label{eq:t1-ig-2}`,
`main.tex` line 639)**: when `0 < α`, `0 < β`, `0 < σMaxSq`, and `σMaxSq < β / α`, there exists
`K₁ > 0` such that `∫ x, x ^ 2 * Real.exp (α * x ^ 2 / (2 * β)) ∂(gaussianReal 0 (toNNReal σ₀Sq))
≤ K₁` uniformly over all `σ₀Sq ∈ Ioc 0 σMaxSq`. -/
theorem integral_sq_mul_exp_gaussianReal_le {α β σMaxSq : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hσMax : 0 < σMaxSq) (hsub : σMaxSq < β / α) :
    ∃ K₁ > 0, ∀ σ₀Sq ∈ Ioc (0 : ℝ) σMaxSq,
      ∫ x, x ^ 2 * Real.exp (α * x ^ 2 / (2 * β))
          ∂(gaussianReal 0 (Real.toNNReal σ₀Sq)) ≤ K₁ := by
  have hαMax : α * σMaxSq < β := (lt_div_iff₀' hα).mp hsub
  let c₀ : ℝ := 1 - α * σMaxSq / β
  have hc₀_pos : 0 < c₀ := sub_pos.mpr ((div_lt_one hβ).mpr hαMax)
  refine ⟨σMaxSq * c₀ ^ (-(3 / 2 : ℝ)), mul_pos hσMax (Real.rpow_pos_of_pos hc₀_pos _),
    fun σ₀Sq ⟨hσ0, hσMax'⟩ ↦ ?_⟩
  have hσ_sub : σ₀Sq < β / α := hσMax'.trans_lt hsub
  obtain ⟨hr_pos, hv₁_pos, hpt⟩ := gaussianPDFReal_mul_sq_mul_exp_eq hα hβ hσ0 hσ_sub
  let r : ℝ := 1 - α * σ₀Sq / β
  let v₁ : ℝ := σ₀Sq / r
  have hr_ge : c₀ ≤ r := by
    dsimp only [c₀, r]
    linarith [div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hσMax' hα.le) hβ.le]
  have hv₀_ne : Real.toNNReal σ₀Sq ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr hσ0)
  have hv₁_ne : Real.toNNReal v₁ ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr hv₁_pos)
  rw [integral_gaussianReal_eq_integral_smul hv₀_ne]
  have hpt_smul : (fun x : ℝ ↦ gaussianPDFReal 0 (Real.toNNReal σ₀Sq) x •
      (x ^ 2 * Real.exp (α * x ^ 2 / (2 * β)))) =
      fun x : ℝ ↦ r ^ (-(1 / 2 : ℝ)) * (gaussianPDFReal 0 (Real.toNNReal v₁) x • x ^ 2) := by
    ext x
    rw [smul_eq_mul, smul_eq_mul]
    exact hpt x
  rw [hpt_smul, integral_const_mul, ← integral_gaussianReal_eq_integral_smul hv₁_ne,
    integral_sq_gaussianReal, Real.coe_toNNReal _ hv₁_pos.le, zero_pow two_ne_zero, add_zero]
  have hval : r ^ (-(1 / 2 : ℝ)) * v₁ = σ₀Sq * r ^ (-(3 / 2 : ℝ)) := by
    calc r ^ (-(1 / 2 : ℝ)) * v₁
        = σ₀Sq * (r ^ (-(1 / 2 : ℝ)) * r ^ (-1 : ℝ)) := by
            dsimp only [v₁]; rw [div_eq_mul_inv, Real.rpow_neg_one]; ring
      _ = σ₀Sq * r ^ (-(3 / 2 : ℝ)) := by
            rw [← Real.rpow_add hr_pos]; congr 2; norm_num
  have hr_pow_le : r ^ (-(3 / 2 : ℝ)) ≤ c₀ ^ (-(3 / 2 : ℝ)) := by
    rw [show -(3 / 2 : ℝ) = -(3 / 2) by ring, Real.rpow_neg hr_pos.le, Real.rpow_neg hc₀_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hc₀_pos _)
      (Real.rpow_le_rpow hc₀_pos.le hr_ge (by norm_num))
  rw [hval]
  exact mul_le_mul hσMax' hr_pow_le (Real.rpow_nonneg hr_pos.le _) hσMax.le

/-- **Gaussian Tail Moment Bound (`\label{eq:t1-ig-10}`, `main.tex` lines 707–709)**:
for `a + 1 < α`, `0 < σ₀Sq`, `1 ≤ b`, and `2 * |θ₀| ≤ b`,
`∫ x in {x : ℝ | b < |x|}, |x| ^ (2 * a - 2 * α + 2) ∂(gaussianReal θ₀ (toNNReal σ₀Sq)) ≤
  √2 * b ^ (2 * (a - α + 1)) * Real.exp (-b ^ 2 / (16 * σ₀Sq))`. -/
theorem setIntegral_abs_rpow_gaussianReal_le {a α σ₀Sq θ₀ b : ℝ}
    (hα : a + 1 < α) (hσ : 0 < σ₀Sq) (hb1 : 1 ≤ b) (hbθ : 2 * |θ₀| ≤ b) :
    ∫ x in {x : ℝ | b < |x|}, |x| ^ (2 * a - 2 * α + 2)
        ∂(gaussianReal θ₀ (Real.toNNReal σ₀Sq)) ≤
      √2 * b ^ (2 * (a - α + 1)) * Real.exp (-b ^ 2 / (16 * σ₀Sq)) := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb1
  let v₂ : ℝ := 2 * σ₀Sq
  have hv₂_pos : 0 < v₂ := by dsimp only [v₂]; positivity
  have hv₀_ne : Real.toNNReal σ₀Sq ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr hσ)
  have hS_meas : MeasurableSet {x : ℝ | b < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hset_wd : ∫ x in {x : ℝ | b < |x|}, |x| ^ (2 * a - 2 * α + 2)
      ∂(gaussianReal θ₀ (Real.toNNReal σ₀Sq)) =
      ∫ x in {x : ℝ | b < |x|},
        (gaussianPDF θ₀ (Real.toNNReal σ₀Sq) x).toReal • |x| ^ (2 * a - 2 * α + 2) := by
    rw [gaussianReal_of_var_ne_zero _ hv₀_ne, ← integral_indicator hS_meas,
      ← integral_indicator hS_meas,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ {x : ℝ | b < |x|} <;> simp [hx]
  rw [hset_wd]
  let C_tail : ℝ := √2 * b ^ (2 * (a - α + 1)) * Real.exp (-b ^ 2 / (16 * σ₀Sq))
  have hC_nn : 0 ≤ C_tail := by dsimp only [C_tail]; positivity
  have hint_rhs : IntegrableOn (fun x : ℝ ↦ C_tail * gaussianPDFReal θ₀ (Real.toNNReal v₂) x)
      {x : ℝ | b < |x|} :=
    ((integrable_gaussianPDFReal θ₀ (Real.toNNReal v₂)).const_mul C_tail).integrableOn
  have hpt : ∀ x ∈ {x : ℝ | b < |x|},
      (gaussianPDF θ₀ (Real.toNNReal σ₀Sq) x).toReal • |x| ^ (2 * a - 2 * α + 2) ≤
        C_tail * gaussianPDFReal θ₀ (Real.toNNReal v₂) x := by
    intro x hx
    have hbx : b < |x| := hx
    have hx0 : 0 < |x| := hb0.trans hbx
    rw [smul_eq_mul, toReal_gaussianPDF, gaussianPDFReal_def, gaussianPDFReal_def,
      Real.coe_toNNReal _ hσ.le, Real.coe_toNNReal _ hv₂_pos.le]
    dsimp only []
    have hpow_le : |x| ^ (2 * a - 2 * α + 2) ≤ b ^ (2 * (a - α + 1)) := by
      have hexp : 2 * a - 2 * α + 2 = -(2 * (α - a - 1)) := by ring
      have hexp_b : 2 * (a - α + 1) = -(2 * (α - a - 1)) := by ring
      rw [hexp, hexp_b, Real.rpow_neg hx0.le, Real.rpow_neg hb0.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hb0 _) (Real.rpow_le_rpow hb0.le hbx.le (by linarith))
    have hdiff_ge : b / 2 ≤ |x - θ₀| := by
      have htri : |x| - |θ₀| ≤ |x - θ₀| := abs_sub_abs_le_abs_sub x θ₀
      linarith
    have hsq_ge : b ^ 2 / 4 ≤ (x - θ₀) ^ 2 := by
      have h1 : (b / 2) ^ 2 ≤ |x - θ₀| ^ 2 := pow_le_pow_left₀ (by positivity) hdiff_ge 2
      rw [sq_abs] at h1
      linarith
    have hexp_le : Real.exp (-(x - θ₀) ^ 2 / (2 * σ₀Sq)) ≤
        Real.exp (-b ^ 2 / (16 * σ₀Sq)) * Real.exp (-(x - θ₀) ^ 2 / (2 * v₂)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hdiv : b ^ 2 / (16 * σ₀Sq) ≤ (x - θ₀) ^ 2 / (4 * σ₀Sq) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hσ]
      have hid : -(x - θ₀) ^ 2 / (2 * σ₀Sq) =
          -(x - θ₀) ^ 2 / (4 * σ₀Sq) + -(x - θ₀) ^ 2 / (2 * v₂) := by
        dsimp only [v₂]; field_simp [hσ.ne']; ring
      rw [neg_div, neg_div] at hid ⊢
      linarith
    have hpre : (√(2 * Real.pi * σ₀Sq))⁻¹ = √2 * (√(2 * Real.pi * v₂))⁻¹ := by
      have hprod : 2 * Real.pi * v₂ = 2 * (2 * Real.pi * σ₀Sq) := by dsimp only [v₂]; ring
      rw [hprod, Real.sqrt_mul zero_le_two, mul_inv, mul_comm (√2)⁻¹]
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
    calc (√(2 * Real.pi * σ₀Sq))⁻¹ * Real.exp (-(x - θ₀) ^ 2 / (2 * σ₀Sq)) *
          |x| ^ (2 * a - 2 * α + 2)
        ≤ (√2 * (√(2 * Real.pi * v₂))⁻¹) *
            (Real.exp (-b ^ 2 / (16 * σ₀Sq)) * Real.exp (-(x - θ₀) ^ 2 / (2 * v₂))) *
            b ^ (2 * (a - α + 1)) := by
          rw [hpre]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by positivity))
            hpow_le (Real.rpow_nonneg hx0.le _) (by positivity)
      _ = C_tail * ((√(2 * Real.pi * v₂))⁻¹ * Real.exp (-(x - θ₀) ^ 2 / (2 * v₂))) := by
          dsimp only [C_tail]; ring
  calc ∫ x in {x : ℝ | b < |x|},
        (gaussianPDF θ₀ (Real.toNNReal σ₀Sq) x).toReal • |x| ^ (2 * a - 2 * α + 2)
      ≤ ∫ x in {x : ℝ | b < |x|}, C_tail * gaussianPDFReal θ₀ (Real.toNNReal v₂) x :=
        setIntegral_mono_on ?_ hint_rhs hS_meas hpt
    _ = C_tail * ∫ x in {x : ℝ | b < |x|}, gaussianPDFReal θ₀ (Real.toNNReal v₂) x :=
        integral_const_mul C_tail _
    _ ≤ C_tail * ∫ x, gaussianPDFReal θ₀ (Real.toNNReal v₂) x :=
        mul_le_mul_of_nonneg_left (setIntegral_le_integral
          (integrable_gaussianPDFReal θ₀ (Real.toNNReal v₂))
          (ae_of_all _ fun _ ↦ gaussianPDFReal_nonneg _ _ _)) hC_nn
    _ = √2 * b ^ (2 * (a - α + 1)) * Real.exp (-b ^ 2 / (16 * σ₀Sq)) := by
        rw [integral_gaussianPDFReal_eq_one _ (ne_of_gt (Real.toNNReal_pos.mpr hv₂_pos)), mul_one]
  refine hint_rhs.mono' ?_ ?_
  · have hm_pdf : Measurable fun x : ℝ ↦ (gaussianPDF θ₀ (Real.toNNReal σ₀Sq) x).toReal := by
      simp_rw [toReal_gaussianPDF]
      exact measurable_gaussianPDFReal _ _
    exact (hm_pdf.smul (continuous_abs.measurable.pow_const _)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hS_meas] with x hx
    have hnn : 0 ≤ (gaussianPDF θ₀ (Real.toNNReal σ₀Sq) x).toReal •
        |x| ^ (2 * a - 2 * α + 2) := by
      rw [smul_eq_mul]
      exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (abs_nonneg x) _)
    rw [Real.norm_of_nonneg hnn]
    exact hpt x hx

end GaussianMoments

/-! ### 2. Null and Non-Null Coordinate Risk Bounds (`\label{eq:t1-ig-2}`–`\label{eq:t1-ig-10}`) -/

section CoordinateRiskBounds

/-- **Null-Coordinate Risk Bound (`\label{eq:t1-ig-2}`, `main.tex` lines 633–642)** -/
private lemma null_coord_risk_le {πLam πSig : Measure ℝ}
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig]
    (hLam : ∀ᵐ v ∂πLam, 0 < v) (hSig : ∀ᵐ s ∂πSig, 0 < s)
    {α β η C₁ τ σ₀Sq : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (_hC₁ : 0 < C₁)
    (hτ0 : 0 < τ) (hσ0 : 0 < σ₀Sq) (hσ_lt : σ₀Sq < β / α)
    (hlem1 : ∀ x : ℝ, ∫ q, (1 - shrinkageKappa τ q.1.1)
      ∂(globalLocalPosterior πLam πSig τ x) ≤
      C₁ * τ ^ (2 * η) * Real.exp (α * x ^ 2 / (2 * β))) :
    coordFrequentistRisk πLam πSig τ 0 σ₀Sq ≤
      C₁ * τ ^ (2 * η) * ∫ x, x ^ 2 * Real.exp (α * x ^ 2 / (2 * β))
        ∂(gaussianReal 0 (Real.toNNReal σ₀Sq)) := by
  rw [coordFrequentistRisk_def]
  let μ := gaussianReal 0 (Real.toNNReal σ₀Sq)
  let w : ℝ → ℝ := fun x ↦ ∫ q, (1 - shrinkageKappa τ q.1.1)
    ∂(globalLocalPosterior πLam πSig τ x)
  have hm_in : Measurable fun q : (ℝ × ℝ) × ℝ ↦ 1 - shrinkageKappa τ q.1.1 :=
    measurable_const.sub ((measurable_const.add (measurable_fst.fst.mul_const (τ ^ 2))).inv)
  have hw_bounds : ∀ x, 0 ≤ w x ∧ w x ≤ 1 := fun x ↦ by
    have hmem := ae_shrinkageKappa_mem_Icc_globalLocalPosterior (πSig := πSig) hLam τ x
    have hint_w : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ 1 - shrinkageKappa τ q.1.1)
        (globalLocalPosterior πLam πSig τ x) := by
      refine Integrable.of_mem_Icc 0 1 hm_in.aemeasurable ?_
      filter_upwards [hmem] with q ⟨hq0, hq1⟩
      exact ⟨by linarith, by linarith⟩
    refine ⟨integral_nonneg_of_ae (hmem.mono fun _ h ↦ sub_nonneg.mpr h.2), ?_⟩
    calc w x ≤ ∫ _, (1 : ℝ) ∂(globalLocalPosterior πLam πSig τ x) := by
          refine integral_mono_ae hint_w (integrable_const 1) ?_
          filter_upwards [hmem] with q ⟨hq0, _⟩
          linarith
      _ = 1 := by simp
  have hint_lhs : Integrable (fun x : ℝ ↦
      (globalLocalBayesEstimator πLam πSig τ x - 0) ^ 2)
      μ := integrable_bayesEstimator_sub_sq hLam hSig hτ0 0 σ₀Sq
  have hint_rhs : Integrable (fun x : ℝ ↦
      (C₁ * τ ^ (2 * η)) * (x ^ 2 * Real.exp (α * x ^ 2 / (2 * β)))) μ :=
    (integrable_sq_mul_exp_gaussianReal hα hβ hσ0 hσ_lt).const_mul _
  rw [← integral_const_mul]
  refine integral_mono hint_lhs hint_rhs fun x ↦ ?_
  rw [sub_zero, globalLocalBayesEstimator_eq_mul_shrinkage hLam hSig hτ0 x]
  change (w x * x) ^ 2 ≤ (C₁ * τ ^ (2 * η)) * (x ^ 2 * Real.exp (α * x ^ 2 / (2 * β)))
  have hw_sq : (w x * x) ^ 2 ≤ w x * x ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [(hw_bounds x).1, (hw_bounds x).2]) (sq_nonneg x)
  calc (w x * x) ^ 2 ≤ w x * x ^ 2 := hw_sq
    _ ≤ (C₁ * τ ^ (2 * η) * Real.exp (α * x ^ 2 / (2 * β))) * x ^ 2 :=
        mul_le_mul_of_nonneg_right (hlem1 x) (sq_nonneg x)
    _ = (C₁ * τ ^ (2 * η)) * (x ^ 2 * Real.exp (α * x ^ 2 / (2 * β))) := by ring

/-- **Non-Null Shrinkage Moment Bound (`\label{eq:t1-ig-7}`–`\label{eq:t1-ig-10}`)** -/
private lemma nonzero_coord_shrinkage_moment_le {πLam πSig : Measure ℝ}
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig]
    (hLam : ∀ᵐ v ∂πLam, 0 < v)
    {a α C₂ C₃ τ σ₀Sq σMaxSq θ₀ b : ℝ}
    (hα : a + 1 < α) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃)
    (hτ0 : 0 < τ) (hσ0 : 0 < σ₀Sq) (hσMax : σ₀Sq ≤ σMaxSq) (hb1 : 1 ≤ b) (hbθ : 2 * |θ₀| ≤ b)
    (hlem2 : ∀ x : ℝ, x ≠ 0 →
      ∫ q, (if (1 / 2 : ℝ) < shrinkageKappa τ q.1.1 then shrinkageKappa τ q.1.1 else 0)
        ∂(globalLocalPosterior πLam πSig τ x) ≤
      C₂ * τ ^ (-2 * a) * |x| ^ (2 * a - 2 * α - 1) * (1 + √2 * |x|))
    (hlem3 : ∀ x : ℝ, x ≠ 0 →
      ∫ q, (if shrinkageKappa τ q.1.1 ≤ (1 / 2 : ℝ) then shrinkageKappa τ q.1.1 else 0)
        ∂(globalLocalPosterior πLam πSig τ x) ≤
      C₃ / x ^ 2) :
    ∫ x, (∫ q, shrinkageKappa τ q.1.1 ∂(globalLocalPosterior πLam πSig τ x)) * x ^ 2
        ∂(gaussianReal θ₀ (Real.toNNReal σ₀Sq)) ≤
      C₃ + b ^ 2 + C₂ * (1 + √2) * √2 * τ ^ (-2 * a) *
        b ^ (2 * (a - α + 1)) * Real.exp (-b ^ 2 / (16 * σMaxSq)) := by
  let μ := gaussianReal θ₀ (Real.toNNReal σ₀Sq)
  let κbar : ℝ → ℝ := fun x ↦ ∫ q, shrinkageKappa τ q.1.1
    ∂(globalLocalPosterior πLam πSig τ x)
  have hm_in : Measurable fun q : (ℝ × ℝ) × ℝ ↦ shrinkageKappa τ q.1.1 :=
    (measurable_const.add (measurable_fst.fst.mul_const (τ ^ 2))).inv
  have hκ_meas : Measurable κbar :=
    (hm_in.stronglyMeasurable.integral_kernel
      (κ := globalLocalPosterior πLam πSig τ)).measurable
  have hκ_bounds : ∀ x, 0 ≤ κbar x ∧ κbar x ≤ 1 := fun x ↦ by
    have hmem := ae_shrinkageKappa_mem_Icc_globalLocalPosterior (πSig := πSig) hLam τ x
    have hint_k : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ shrinkageKappa τ q.1.1)
        (globalLocalPosterior πLam πSig τ x) :=
      Integrable.of_mem_Icc 0 1 hm_in.aemeasurable hmem
    refine ⟨integral_nonneg_of_ae (hmem.mono fun _ h ↦ h.1), ?_⟩
    calc κbar x ≤ ∫ _, (1 : ℝ) ∂(globalLocalPosterior πLam πSig τ x) :=
          integral_mono_of_nonneg (hmem.mono fun _ h ↦ h.1) (integrable_const 1)
            (hmem.mono fun _ h ↦ h.2)
      _ = 1 := by simp
  have hint_main : Integrable (fun x ↦ κbar x * x ^ 2) μ := by
    refine (memLp_id_gaussianReal 2).integrable_sq.mono'
      (hκ_meas.mul (measurable_id.pow_const 2)).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (hκ_bounds x).1 (sq_nonneg x))]
    exact mul_le_of_le_one_left (sq_nonneg x) (hκ_bounds x).2
  let S₁ : Set ℝ := {x : ℝ | |x| ≤ b}
  let S₂ : Set ℝ := {x : ℝ | b < |x|}
  have hS₁_meas : MeasurableSet S₁ := measurableSet_le continuous_abs.measurable measurable_const
  have hS₂_meas : MeasurableSet S₂ := measurableSet_lt measurable_const continuous_abs.measurable
  have hdisj : Disjoint S₁ S₂ := disjoint_left.mpr fun x hx1 hx2 ↦
    not_lt_of_ge (show |x| ≤ b from hx1) (show b < |x| from hx2)
  have hunion : S₁ ∪ S₂ = univ := by ext x; simp [S₁, S₂, le_or_gt]
  have hsplit : ∫ x, κbar x * x ^ 2 ∂μ =
      (∫ x in S₁, κbar x * x ^ 2 ∂μ) + ∫ x in S₂, κbar x * x ^ 2 ∂μ := by
    rw [← setIntegral_univ, ← hunion]
    exact setIntegral_union hdisj hS₂_meas hint_main.integrableOn hint_main.integrableOn
  have hS₁_le : ∫ x in S₁, κbar x * x ^ 2 ∂μ ≤ b ^ 2 := by
    calc ∫ x in S₁, κbar x * x ^ 2 ∂μ
        ≤ ∫ _ in S₁, b ^ 2 ∂μ := by
          refine setIntegral_mono_on hint_main.integrableOn (integrable_const _).integrableOn
            hS₁_meas fun x hx ↦ ?_
          have hx_sq : x ^ 2 ≤ b ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg x) hx 2
          exact (mul_le_of_le_one_left (sq_nonneg x) (hκ_bounds x).2).trans hx_sq
      _ ≤ ∫ _, b ^ 2 ∂μ :=
          setIntegral_le_integral (integrable_const _) (ae_of_all _ fun _ ↦ sq_nonneg b)
      _ = b ^ 2 := by simp
  have hS₂_le : ∫ x in S₂, κbar x * x ^ 2 ∂μ ≤
      C₃ + C₂ * (1 + √2) * √2 * τ ^ (-2 * a) *
        b ^ (2 * (a - α + 1)) * Real.exp (-b ^ 2 / (16 * σMaxSq)) := by
    let g_tail : ℝ → ℝ := fun x ↦
      C₃ + (C₂ * (1 + √2) * τ ^ (-2 * a)) * |x| ^ (2 * a - 2 * α + 2)
    have hint_rpow_S₂ : IntegrableOn (fun x : ℝ ↦ |x| ^ (2 * a - 2 * α + 2)) S₂ μ := by
      refine (integrable_const (1 : ℝ)).integrableOn.mono'
        (continuous_abs.measurable.pow_const _).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hS₂_meas] with x hx
      have hbx : b < |x| := hx
      have hx_ge1 : 1 ≤ |x| := hb1.trans hbx.le
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
      exact Real.rpow_le_one_of_one_le_of_nonpos hx_ge1 (by linarith)
    have hint_g : IntegrableOn g_tail S₂ μ :=
      (integrable_const C₃).integrableOn.add (hint_rpow_S₂.const_mul _)
    have hpt_S₂ : ∀ x ∈ S₂, κbar x * x ^ 2 ≤ g_tail x := by
      intro x hx
      have hbx : b < |x| := hx
      have hx_ge1 : 1 ≤ |x| := hb1.trans hbx.le
      have hx_abs_pos : 0 < |x| := zero_lt_one.trans_le hx_ge1
      have hx_ne : x ≠ 0 := abs_pos.mp hx_abs_pos
      have hmem := ae_shrinkageKappa_mem_Icc_globalLocalPosterior (πSig := πSig) hLam τ x
      have hint_k : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ shrinkageKappa τ q.1.1)
          (globalLocalPosterior πLam πSig τ x) :=
        Integrable.of_mem_Icc 0 1 hm_in.aemeasurable hmem
      have hint_gt : Integrable (fun q : (ℝ × ℝ) × ℝ ↦
          if (1 / 2 : ℝ) < shrinkageKappa τ q.1.1 then shrinkageKappa τ q.1.1 else 0)
          (globalLocalPosterior πLam πSig τ x) := by
        refine Integrable.of_mem_Icc 0 1
          (Measurable.ite (measurableSet_lt measurable_const hm_in) hm_in
            measurable_const).aemeasurable ?_
        filter_upwards [hmem] with q ⟨hq0, hq1⟩
        split_ifs <;> exact ⟨by linarith, by linarith⟩
      have hint_le : Integrable (fun q : (ℝ × ℝ) × ℝ ↦
          if shrinkageKappa τ q.1.1 ≤ (1 / 2 : ℝ) then shrinkageKappa τ q.1.1 else 0)
          (globalLocalPosterior πLam πSig τ x) := by
        refine Integrable.of_mem_Icc 0 1
          (Measurable.ite (measurableSet_le hm_in measurable_const) hm_in
            measurable_const).aemeasurable ?_
        filter_upwards [hmem] with q ⟨hq0, hq1⟩
        split_ifs <;> exact ⟨by linarith, by linarith⟩
      have hκ_split : κbar x =
          (∫ q, (if (1 / 2 : ℝ) < shrinkageKappa τ q.1.1 then shrinkageKappa τ q.1.1 else 0)
            ∂(globalLocalPosterior πLam πSig τ x)) +
          (∫ q, (if shrinkageKappa τ q.1.1 ≤ (1 / 2 : ℝ) then shrinkageKappa τ q.1.1 else 0)
            ∂(globalLocalPosterior πLam πSig τ x)) := by
        rw [← integral_add hint_gt hint_le]
        refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
        by_cases hq : (1 / 2 : ℝ) < shrinkageKappa τ q.1.1
        · have hnot : ¬(shrinkageKappa τ q.1.1 ≤ 1 / 2) := not_le.mpr hq
          simp only [hq, hnot, ↓reduceIte, add_zero]
        · have hle : shrinkageKappa τ q.1.1 ≤ 1 / 2 := le_of_not_gt hq
          simp only [hq, hle, ↓reduceIte, zero_add]
      have hκ_le : κbar x ≤
          C₂ * τ ^ (-2 * a) * |x| ^ (2 * a - 2 * α - 1) * (1 + √2 * |x|) + C₃ / x ^ 2 := by
        rw [hκ_split]
        exact add_le_add (hlem2 x hx_ne) (hlem3 x hx_ne)
      have hx2_eq : x ^ 2 = |x| ^ (2 : ℝ) := by
        rw [← sq_abs, ← Real.rpow_natCast |x| 2]
        norm_num
      have hpow_term : |x| ^ (2 * a - 2 * α - 1) * (1 + √2 * |x|) * x ^ 2 ≤
          (1 + √2) * |x| ^ (2 * a - 2 * α + 2) := by
        rw [hx2_eq]
        have hp1 : |x| ^ (2 * a - 2 * α - 1) * |x| ^ (2 : ℝ) = |x| ^ (2 * a - 2 * α + 1) := by
          rw [← Real.rpow_add hx_abs_pos]; congr 1; ring
        have hp2 : |x| ^ (2 * a - 2 * α - 1) * |x| * |x| ^ (2 : ℝ) =
            |x| ^ (2 * a - 2 * α + 2) := by
          conv_lhs => lhs; rhs; rw [← Real.rpow_one |x|]
          rw [← Real.rpow_add hx_abs_pos, ← Real.rpow_add hx_abs_pos]
          congr 1; ring
        have hmono : |x| ^ (2 * a - 2 * α + 1) ≤ |x| ^ (2 * a - 2 * α + 2) :=
          Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
        calc |x| ^ (2 * a - 2 * α - 1) * (1 + √2 * |x|) * |x| ^ (2 : ℝ)
            = |x| ^ (2 * a - 2 * α - 1) * |x| ^ (2 : ℝ) +
                √2 * (|x| ^ (2 * a - 2 * α - 1) * |x| * |x| ^ (2 : ℝ)) := by ring
          _ = |x| ^ (2 * a - 2 * α + 1) + √2 * |x| ^ (2 * a - 2 * α + 2) := by rw [hp1, hp2]
          _ ≤ |x| ^ (2 * a - 2 * α + 2) + √2 * |x| ^ (2 * a - 2 * α + 2) :=
              add_le_add_left hmono _
          _ = (1 + √2) * |x| ^ (2 * a - 2 * α + 2) := by ring
      calc κbar x * x ^ 2
          ≤ (C₂ * τ ^ (-2 * a) * |x| ^ (2 * a - 2 * α - 1) * (1 + √2 * |x|) + C₃ / x ^ 2) *
              x ^ 2 := mul_le_mul_of_nonneg_right hκ_le (sq_nonneg x)
        _ = (C₃ / x ^ 2) * x ^ 2 +
              (C₂ * τ ^ (-2 * a)) * (|x| ^ (2 * a - 2 * α - 1) * (1 + √2 * |x|) * x ^ 2) := by
            ring
        _ ≤ C₃ + (C₂ * τ ^ (-2 * a)) * ((1 + √2) * |x| ^ (2 * a - 2 * α + 2)) := by
            rw [div_mul_cancel₀ _ (sq_pos_of_ne_zero hx_ne).ne']
            exact add_le_add_right
              (mul_le_mul_of_nonneg_left hpow_term
                (mul_nonneg hC₂.le (Real.rpow_nonneg hτ0.le _))) _
        _ = g_tail x := by dsimp only [g_tail]; ring
    have hexp_mon : Real.exp (-b ^ 2 / (16 * σ₀Sq)) ≤ Real.exp (-b ^ 2 / (16 * σMaxSq)) := by
      refine Real.exp_le_exp.mpr ?_
      have hdiv : b ^ 2 / (16 * σMaxSq) ≤ b ^ 2 / (16 * σ₀Sq) :=
        div_le_div_of_nonneg_left (sq_nonneg b) (by positivity) (by linarith)
      rw [neg_div, neg_div]
      linarith
    calc ∫ x in S₂, κbar x * x ^ 2 ∂μ
        ≤ ∫ x in S₂, g_tail x ∂μ :=
          setIntegral_mono_on hint_main.integrableOn hint_g hS₂_meas hpt_S₂
      _ = (∫ _ in S₂, C₃ ∂μ) +
            (C₂ * (1 + √2) * τ ^ (-2 * a)) * ∫ x in S₂, |x| ^ (2 * a - 2 * α + 2) ∂μ := by
          dsimp only [g_tail]
          rw [integral_add (integrable_const C₃).integrableOn (hint_rpow_S₂.const_mul _),
            integral_const_mul]
      _ ≤ (∫ _, C₃ ∂μ) + (C₂ * (1 + √2) * τ ^ (-2 * a)) *
            (√2 * b ^ (2 * (a - α + 1)) * Real.exp (-b ^ 2 / (16 * σ₀Sq))) :=
          add_le_add
            (setIntegral_le_integral (integrable_const C₃) (ae_of_all _ fun _ ↦ hC₃.le))
            (mul_le_mul_of_nonneg_left
              (setIntegral_abs_rpow_gaussianReal_le hα hσ0 hb1 hbθ) (by positivity))
      _ ≤ C₃ + (C₂ * (1 + √2) * τ ^ (-2 * a)) *
            (√2 * b ^ (2 * (a - α + 1)) * Real.exp (-b ^ 2 / (16 * σMaxSq))) := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
          exact add_le_add_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp_mon (by positivity)) (by positivity)) _
      _ = C₃ + C₂ * (1 + √2) * √2 * τ ^ (-2 * a) *
            b ^ (2 * (a - α + 1)) * Real.exp (-b ^ 2 / (16 * σMaxSq)) := by ring
  linarith

/-- Per-coordinate risk bound for nonzero coordinates in `thm_ig1`. -/
private lemma nonzero_coord_risk_le {πLam πSig : Measure ℝ}
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig]
    (hLam : ∀ᵐ v ∂πLam, 0 < v) (hSig : ∀ᵐ s ∂πSig, 0 < s)
    {a α C₂ C₃ τ σ₀Sq σMaxSq θ₀ b M_cut u_n : ℝ}
    (hα : a + 1 < α) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃)
    (hτ0 : 0 < τ) (hσ0 : 0 < σ₀Sq) (hσMax : σ₀Sq ≤ σMaxSq)
    (hb1 : 1 ≤ b) (hbθ : 2 * |θ₀| ≤ b) (hb_sq : b ^ 2 = M_cut * Real.log u_n)
    (htail_kill : τ ^ (-2 * a) * Real.exp (-b ^ 2 / (16 * σMaxSq)) ≤ 1)
    (hlog1 : 1 ≤ Real.log u_n)
    (hlem2 : ∀ x : ℝ, x ≠ 0 →
      ∫ q, (if (1 / 2 : ℝ) < shrinkageKappa τ q.1.1 then shrinkageKappa τ q.1.1 else 0)
        ∂(globalLocalPosterior πLam πSig τ x) ≤
      C₂ * τ ^ (-2 * a) * |x| ^ (2 * a - 2 * α - 1) * (1 + √2 * |x|))
    (hlem3 : ∀ x : ℝ, x ≠ 0 →
      ∫ q, (if shrinkageKappa τ q.1.1 ≤ (1 / 2 : ℝ) then shrinkageKappa τ q.1.1 else 0)
        ∂(globalLocalPosterior πLam πSig τ x) ≤
      C₃ / x ^ 2) :
    coordFrequentistRisk πLam πSig τ θ₀ σ₀Sq ≤
      (2 * σMaxSq + 2 * (C₃ + M_cut + C₂ * (1 + √2) * √2)) * Real.log u_n := by
  have hb_pow_le1 : b ^ (2 * (a - α + 1)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hb1 (by linarith)
  have hmom := nonzero_coord_shrinkage_moment_le hLam hα hC₂ hC₃ hτ0 hσ0 hσMax hb1 hbθ
    hlem2 hlem3
  have htail_bd : C₂ * (1 + √2) * √2 * τ ^ (-2 * a) *
      b ^ (2 * (a - α + 1)) * Real.exp (-b ^ 2 / (16 * σMaxSq)) ≤ C₂ * (1 + √2) * √2 := by
    calc C₂ * (1 + √2) * √2 * τ ^ (-2 * a) *
          b ^ (2 * (a - α + 1)) * Real.exp (-b ^ 2 / (16 * σMaxSq))
        = (C₂ * (1 + √2) * √2) *
            (τ ^ (-2 * a) * Real.exp (-b ^ 2 / (16 * σMaxSq))) *
            b ^ (2 * (a - α + 1)) := by ring
      _ ≤ (C₂ * (1 + √2) * √2) * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left htail_kill (by positivity))
            hb_pow_le1 (Real.rpow_nonneg (zero_le_one.trans hb1) _) (by positivity)
      _ = C₂ * (1 + √2) * √2 := by ring
  have hmom_le : ∫ x, (∫ q, shrinkageKappa τ q.1.1 ∂(globalLocalPosterior πLam πSig τ x)) * x ^ 2
      ∂(gaussianReal θ₀ (Real.toNNReal σ₀Sq)) ≤
      (C₃ + M_cut + C₂ * (1 + √2) * √2) * Real.log u_n := by
    calc ∫ x, (∫ q, shrinkageKappa τ q.1.1 ∂(globalLocalPosterior πLam πSig τ x)) * x ^ 2
          ∂(gaussianReal θ₀ (Real.toNNReal σ₀Sq))
        ≤ C₃ + M_cut * Real.log u_n + C₂ * (1 + √2) * √2 := by linarith [hmom, hb_sq, htail_bd]
      _ ≤ C₃ * Real.log u_n + M_cut * Real.log u_n + (C₂ * (1 + √2) * √2) * Real.log u_n := by
          nlinarith [hC₃, hlog1, (by positivity : 0 ≤ C₂ * (1 + √2) * √2)]
      _ = (C₃ + M_cut + C₂ * (1 + √2) * √2) * Real.log u_n := by ring
  have hsqrt_le : 2 * √σ₀Sq * √(∫ x, (∫ q, shrinkageKappa τ q.1.1
      ∂(globalLocalPosterior πLam πSig τ x)) * x ^ 2 ∂(gaussianReal θ₀ (Real.toNNReal σ₀Sq))) ≤
      σ₀Sq + ∫ x, (∫ q, shrinkageKappa τ q.1.1 ∂(globalLocalPosterior πLam πSig τ x)) * x ^ 2
        ∂(gaussianReal θ₀ (Real.toNNReal σ₀Sq)) := by
    let A_s := √σ₀Sq
    let B_s := √(∫ x, (∫ q, shrinkageKappa τ q.1.1 ∂(globalLocalPosterior πLam πSig τ x)) * x ^ 2
      ∂(gaussianReal θ₀ (Real.toNNReal σ₀Sq)))
    have hA2 : A_s ^ 2 = σ₀Sq := Real.sq_sqrt hσ0.le
    have hB2 : B_s ^ 2 = ∫ x, (∫ q, shrinkageKappa τ q.1.1
        ∂(globalLocalPosterior πLam πSig τ x)) * x ^ 2 ∂(gaussianReal θ₀ (Real.toNNReal σ₀Sq)) := by
      refine Real.sq_sqrt (integral_nonneg fun x ↦ mul_nonneg ?_ (sq_nonneg x))
      have hmem := ae_shrinkageKappa_mem_Icc_globalLocalPosterior (πSig := πSig) hLam τ x
      exact integral_nonneg_of_ae (hmem.mono fun _ h ↦ h.1)
    nlinarith [sq_nonneg (A_s - B_s), hA2, hB2]
  have hrisk := coordFrequentistRisk_le_sqrt_bound hLam hSig hτ0 θ₀ hσ0.le
  have hσMax_pos : 0 < σMaxSq := hσ0.trans_le hσMax
  calc coordFrequentistRisk πLam πSig τ θ₀ σ₀Sq
      ≤ 2 * σ₀Sq + 2 * ∫ x, (∫ q, shrinkageKappa τ q.1.1
          ∂(globalLocalPosterior πLam πSig τ x)) * x ^ 2
            ∂(gaussianReal θ₀ (Real.toNNReal σ₀Sq)) := by linarith
    _ ≤ 2 * (σMaxSq * Real.log u_n) +
          2 * ((C₃ + M_cut + C₂ * (1 + √2) * √2) * Real.log u_n) := by
        nlinarith [hσMax, hlog1, hσMax_pos, hmom_le]
    _ = (2 * σMaxSq + 2 * (C₃ + M_cut + C₂ * (1 + √2) * √2)) * Real.log u_n := by ring

end CoordinateRiskBounds

/-! ### 3. Main Theorems: Asymptotic Minimaxity and Contraction -/

section MainTheorems

/-- **Theorem 3 (`\label{thm:ig1}`, `main.tex` lines 175–188)**:
under `IsGlobalLocalScalePrior a K M L`, `a + 1 < α`, `α < a + 2`, `0 < β`,
`0 < η < min a (1 / 2)`, `q n > 0` with `q n / n → 0`, bounded error variances
`0 < σ₀Sq n i ≤ σMaxSq < β / α`, bounded signal amplitudes `|θ₀ i| ≤ ΘMax`, and
`τ n = (q n / n) ^ ((1 / (2 * η)) * (1 + ε n))` with `ε n ≥ 0` and `ε n → 0`, the total
frequentist risk over `nearlyBlackSet n (q n)` achieves the asymptotic minimax rate
`O(q n * Real.log (n / q n))`. -/
theorem thm_ig1 {a K M : ℝ} {L : ℝ → ℝ} (hprior : IsGlobalLocalScalePrior a K M L)
    {α β η : ℝ} [IsProbabilityMeasure (localScaleMeasure a K L)]
    [IsProbabilityMeasure (inverseGammaMeasure α β)]
    (hα1 : a + 1 < α) (hβ : 0 < β)
    (hη0 : 0 < η) (hη : η < min a (1 / 2))
    {q : ℕ → ℝ} (hq_pos : ∀ᶠ n in atTop, 0 < q n ∧ q n < n)
    (hq_lim : Tendsto (fun n ↦ q n / n) atTop (𝓝 0))
    {σ₀Sq : (n : ℕ) → Fin n → ℝ}
    (hσ_bdd : ∃ σMaxSq > 0, σMaxSq < β / α ∧ ∀ n i, 0 < σ₀Sq n i ∧ σ₀Sq n i ≤ σMaxSq)
    {ΘMax : ℝ} (hΘMax : 0 < ΘMax)
    {ε : ℕ → ℝ} (hε_nn : ∀ᶠ n in atTop, 0 ≤ ε n) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    ∃ C > 0, ∀ᶠ n in atTop, ∀ θ₀ ∈ nearlyBlackSet n (q n), (∀ i, |θ₀ i| ≤ ΘMax) →
      totalFrequentistRisk n (localScaleMeasure a K L) (inverseGammaMeasure α β)
          ((q n / n) ^ ((1 / (2 * η)) * (1 + ε n))) θ₀ (σ₀Sq n) /
        (q n * Real.log (n / q n)) ≤ C := by
  have ha0 : 0 < a := hprior.a_pos
  have hα0 : 0 < α := by linarith
  have h2Θ_pos : 0 < 2 * ΘMax := mul_pos two_pos hΘMax
  obtain ⟨σMaxSq, hσMax_pos, hσMax_lt, hσ_bounds⟩ := hσ_bdd
  obtain ⟨C₁, hC₁_pos, hlem1⟩ := lem_ig1 hprior hα0 hβ hη0 hη
  obtain ⟨K₁, hK₁_pos, hK₁⟩ := integral_sq_mul_exp_gaussianReal_le hα0 hβ hσMax_pos hσMax_lt
  obtain ⟨C₂, hC₂_pos, hlem2⟩ := lem_ig2 hprior hα1 hβ (u := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨C₃, hC₃_pos, hlem3⟩ := lem_ig3 hprior hα1 hβ (u := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨M_cut, hM_cut_def⟩ : ∃ x : ℝ, x = 16 * σMaxSq * (a / η + 2) + 1 := ⟨_, rfl⟩
  have hM_cut_pos : 0 < M_cut := by rw [hM_cut_def]; positivity
  obtain ⟨C_nz_mom, hC_nz_mom_def⟩ : ∃ x : ℝ, x = C₃ + M_cut + C₂ * (1 + √2) * √2 := ⟨_, rfl⟩
  have hC_nz_mom_pos : 0 < C_nz_mom := by rw [hC_nz_mom_def]; positivity
  obtain ⟨C_nz, hC_nz_def⟩ : ∃ x : ℝ, x = 2 * σMaxSq + 2 * C_nz_mom := ⟨_, rfl⟩
  have hC_nz_pos : 0 < C_nz := by rw [hC_nz_def]; positivity
  obtain ⟨C_tot, hC_tot_def⟩ : ∃ x : ℝ, x = C₁ * K₁ + C_nz := ⟨_, rfl⟩
  refine ⟨C_tot, by rw [hC_tot_def]; positivity, ?_⟩
  have hr_gt0 : ∀ᶠ n in atTop, 0 < q n / (n : ℝ) :=
    hq_pos.mono fun n ⟨hq0, hqn⟩ ↦ div_pos hq0 (by linarith)
  have hu_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) / q n) atTop atTop := by
    have hinv := (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_lim
      hr_gt0).inv_tendsto_nhdsGT_zero
    refine hinv.congr fun n ↦ ?_
    simp [inv_div]
  have hlog_lim : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) / q n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hu_lim
  have hε_small : ∀ᶠ n in atTop, ε n ≤ η / (2 * a) :=
    ((tendsto_order.mp hε_lim).2 (η / (2 * a)) (by positivity)).mono fun _ h ↦ h.le
  have hlog_ge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log ((n : ℝ) / q n) :=
    tendsto_atTop.mp hlog_lim 1
  have hlog_cut1 : ∀ᶠ n : ℕ in atTop, 1 ≤ M_cut * Real.log ((n : ℝ) / q n) :=
    tendsto_atTop.mp (hlog_lim.const_mul_atTop hM_cut_pos) 1
  have hlog_cutθ : ∀ᶠ n : ℕ in atTop, (2 * ΘMax) ^ 2 ≤ M_cut * Real.log ((n : ℝ) / q n) :=
    tendsto_atTop.mp (hlog_lim.const_mul_atTop hM_cut_pos) ((2 * ΘMax) ^ 2)
  filter_upwards [hq_pos, hε_nn, hε_small, hlog_ge1, hlog_cut1, hlog_cutθ] with
    n ⟨hq0, hqn⟩ hε0 hε_le hlog1 hb_ge1 hb_geθ
  have hn_pos : 0 < (n : ℝ) := by linarith
  obtain ⟨r_n, hr_def⟩ : ∃ x : ℝ, x = q n / (n : ℝ) := ⟨_, rfl⟩
  have hr0 : 0 < r_n := by rw [hr_def]; exact div_pos hq0 hn_pos
  have hr1 : r_n < 1 := by rw [hr_def]; exact (div_lt_one hn_pos).mpr hqn
  obtain ⟨u_n, hu_def⟩ : ∃ x : ℝ, x = (n : ℝ) / q n := ⟨_, rfl⟩
  have hu_pos : 0 < u_n := by rw [hu_def]; exact div_pos hn_pos hq0
  have hu_ge1 : 1 ≤ u_n := by rw [hu_def]; exact (one_le_div hq0).mpr hqn.le
  have hlog1' : 1 ≤ Real.log u_n := by rwa [hu_def]
  obtain ⟨τ_n, hτ_def⟩ : ∃ x : ℝ, x = r_n ^ ((1 / (2 * η)) * (1 + ε n)) := ⟨_, rfl⟩
  have hτ0 : 0 < τ_n := by rw [hτ_def]; exact Real.rpow_pos_of_pos hr0 _
  have hτ1 : τ_n < 1 := by rw [hτ_def]; exact Real.rpow_lt_one hr0.le hr1 (by positivity)
  have hτ_eta : τ_n ^ (2 * η) ≤ r_n := by
    rw [hτ_def, ← Real.rpow_mul hr0.le, show (1 / (2 * η)) * (1 + ε n) * (2 * η) = 1 + ε n by
      field_simp [hη0.ne']]
    calc r_n ^ (1 + ε n) ≤ r_n ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le (by linarith)
      _ = r_n := Real.rpow_one r_n
  obtain ⟨b, hb_def⟩ : ∃ x : ℝ, x = √(M_cut * Real.log u_n) := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by
    rw [hb_def, hu_def, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hb_ge1
  have hbθ_all : 2 * ΘMax ≤ b := by
    rw [hb_def, hu_def, ← Real.sqrt_sq h2Θ_pos.le]; exact Real.sqrt_le_sqrt hb_geθ
  have hb_sq : b ^ 2 = M_cut * Real.log u_n := by
    rw [hb_def]; exact Real.sq_sqrt (by positivity)
  have htail_kill : τ_n ^ (-2 * a) * Real.exp (-b ^ 2 / (16 * σMaxSq)) ≤ 1 := by
    have hτ_u : τ_n ^ (-2 * a) = u_n ^ ((a / η) * (1 + ε n)) := by
      have hur : r_n = u_n⁻¹ := by rw [hr_def, hu_def, inv_div]
      rw [hτ_def, ← Real.rpow_mul hr0.le, hur, Real.inv_rpow hu_pos.le, ← Real.rpow_neg hu_pos.le]
      congr 1; field_simp [hη0.ne']
    have hexp_u : Real.exp (-b ^ 2 / (16 * σMaxSq)) = u_n ^ (-(M_cut / (16 * σMaxSq))) := by
      rw [hb_sq, Real.rpow_def_of_pos hu_pos]
      congr 1; ring
    rw [hτ_u, hexp_u, ← Real.rpow_add hu_pos]
    have hexp_nonpos : (a / η) * (1 + ε n) + -(M_cut / (16 * σMaxSq)) ≤ 0 := by
      have h1 : (a / η) * (1 + ε n) ≤ a / η + 1 / 2 := by
        have hmul := mul_le_mul_of_nonneg_left hε_le (div_nonneg ha0.le hη0.le)
        have hcancel : (a / η) * (η / (2 * a)) = 1 / 2 := by field_simp [ha0.ne', hη0.ne']
        linarith
      have h2 : a / η + 2 ≤ M_cut / (16 * σMaxSq) := by
        rw [hM_cut_def, le_div_iff₀ (by positivity)]
        linarith
      linarith
    exact Real.rpow_le_one_of_one_le_of_nonpos hu_ge1 hexp_nonpos
  intro θ₀ hθ₀ hθ_amp
  have hLam := IsGlobalLocalScalePrior.ae_pos_localScaleMeasure a K L
  have hSig := ae_pos_inverseGammaMeasure α β
  rw [← hr_def, totalFrequentistRisk_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ θ₀ i = 0)]
  have hzero_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ θ₀ i = 0),
      coordFrequentistRisk (localScaleMeasure a K L) (inverseGammaMeasure α β)
        τ_n (θ₀ i) (σ₀Sq n i) ≤ C₁ * K₁ * (q n * Real.log u_n) := by
    have hcoord : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ θ₀ i = 0),
        coordFrequentistRisk (localScaleMeasure a K L) (inverseGammaMeasure α β)
          τ_n (θ₀ i) (σ₀Sq n i) ≤ C₁ * K₁ * r_n := by
      intro i hi
      have hθi : θ₀ i = 0 := (Finset.mem_filter.mp hi).2
      rw [hθi]
      obtain ⟨hσi0, hσiMax⟩ := hσ_bounds n i
      have h1 := null_coord_risk_le hLam hSig hα0 hβ hC₁_pos hτ0 hσi0 (hσiMax.trans_lt hσMax_lt)
        (hlem1 τ_n ⟨hτ0, hτ1⟩)
      have h2 := hK₁ (σ₀Sq n i) ⟨hσi0, hσiMax⟩
      calc coordFrequentistRisk (localScaleMeasure a K L) (inverseGammaMeasure α β)
            τ_n 0 (σ₀Sq n i)
          ≤ C₁ * τ_n ^ (2 * η) * ∫ x, x ^ 2 * Real.exp (α * x ^ 2 / (2 * β))
              ∂(gaussianReal 0 (Real.toNNReal (σ₀Sq n i))) := h1
        _ ≤ C₁ * τ_n ^ (2 * η) * K₁ := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (C₁ * K₁) * τ_n ^ (2 * η) := by ring
        _ ≤ C₁ * K₁ * r_n := mul_le_mul_of_nonneg_left hτ_eta (by positivity)
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ θ₀ i = 0),
          coordFrequentistRisk (localScaleMeasure a K L) (inverseGammaMeasure α β)
            τ_n (θ₀ i) (σ₀Sq n i)
        ≤ ∑ _ ∈ Finset.univ.filter (fun i : Fin n ↦ θ₀ i = 0), (C₁ * K₁ * r_n) :=
          Finset.sum_le_sum hcoord
      _ = ((Finset.univ.filter (fun i : Fin n ↦ θ₀ i = 0)).card : ℝ) * (C₁ * K₁ * r_n) := by simp
      _ ≤ (n : ℝ) * (C₁ * K₁ * r_n) :=
          mul_le_mul_of_nonneg_right
            ((Nat.cast_le.mpr (Finset.card_le_univ _)).trans_eq (by simp)) (by positivity)
      _ = C₁ * K₁ * q n := by rw [hr_def]; field_simp [hn_pos.ne']
      _ ≤ C₁ * K₁ * (q n * Real.log u_n) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hq0.le hlog1') (by positivity)
  have hnz_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬θ₀ i = 0),
      coordFrequentistRisk (localScaleMeasure a K L) (inverseGammaMeasure α β)
        τ_n (θ₀ i) (σ₀Sq n i) ≤ C_nz * (q n * Real.log u_n) := by
    have hcoord : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬θ₀ i = 0),
        coordFrequentistRisk (localScaleMeasure a K L) (inverseGammaMeasure α β)
          τ_n (θ₀ i) (σ₀Sq n i) ≤ C_nz * Real.log u_n := by
      intro i _
      obtain ⟨hσi0, hσiMax⟩ := hσ_bounds n i
      have hbθi : 2 * |θ₀ i| ≤ b := (mul_le_mul_of_nonneg_left (hθ_amp i) zero_le_two).trans hbθ_all
      have h1 := nonzero_coord_risk_le hLam hSig hα1 hC₂_pos hC₃_pos hτ0 hσi0 hσiMax
        hb1 hbθi hb_sq htail_kill hlog1' (hlem2 τ_n ⟨hτ0, hτ1⟩) (hlem3 τ_n ⟨hτ0, hτ1⟩)
      rwa [← hC_nz_mom_def, ← hC_nz_def] at h1
    have hcard_le : ((Finset.univ.filter (fun i : Fin n ↦ ¬θ₀ i = 0)).card : ℝ) ≤ q n := by
      simpa [mem_nearlyBlackSet_iff] using hθ₀
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬θ₀ i = 0),
          coordFrequentistRisk (localScaleMeasure a K L) (inverseGammaMeasure α β)
            τ_n (θ₀ i) (σ₀Sq n i)
        ≤ ∑ _ ∈ Finset.univ.filter (fun i : Fin n ↦ ¬θ₀ i = 0), (C_nz * Real.log u_n) :=
          Finset.sum_le_sum hcoord
      _ = ((Finset.univ.filter (fun i : Fin n ↦ ¬θ₀ i = 0)).card : ℝ) * (C_nz * Real.log u_n) := by
          simp
      _ ≤ q n * (C_nz * Real.log u_n) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = C_nz * (q n * Real.log u_n) := by ring
  have hden_pos : 0 < q n * Real.log u_n := by positivity
  rw [← hu_def, ← hτ_def, div_le_iff₀ hden_pos]
  calc (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ θ₀ i = 0),
          coordFrequentistRisk (localScaleMeasure a K L) (inverseGammaMeasure α β)
            τ_n (θ₀ i) (σ₀Sq n i)) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬θ₀ i = 0),
          coordFrequentistRisk (localScaleMeasure a K L) (inverseGammaMeasure α β)
            τ_n (θ₀ i) (σ₀Sq n i)
      ≤ C₁ * K₁ * (q n * Real.log u_n) + C_nz * (q n * Real.log u_n) := add_le_add hzero_sum hnz_sum
    _ = C_tot * (q n * Real.log u_n) := by rw [hC_tot_def]; ring

/-- **Theorem 4 (`\label{thm:ig2}`, `main.tex` lines 197–206)**:
under the assumptions of Theorem 3 (`thm_ig1`) and `M_n n → ∞`, the sum of tail probabilities
`∑ i : Fin n, P_{θ₀ᵢ, σ₀ᵢ²}[(θ̂_i - θ₀ᵢ)² > M_n * q_n * log(n / q_n)]` converges to `0`
uniformly over `θ₀ ∈ nearlyBlackSet n (q n)` with `|θ₀ i| ≤ ΘMax`. -/
theorem thm_ig2 {a K M : ℝ} {L : ℝ → ℝ} (hprior : IsGlobalLocalScalePrior a K M L)
    {α β η : ℝ} [IsProbabilityMeasure (localScaleMeasure a K L)]
    [IsProbabilityMeasure (inverseGammaMeasure α β)]
    (hα1 : a + 1 < α) (hβ : 0 < β)
    (hη0 : 0 < η) (hη : η < min a (1 / 2))
    {q : ℕ → ℝ} (hq_pos : ∀ᶠ n in atTop, 0 < q n ∧ q n < n)
    (hq_lim : Tendsto (fun n ↦ q n / n) atTop (𝓝 0))
    {σ₀Sq : (n : ℕ) → Fin n → ℝ}
    (hσ_bdd : ∃ σMaxSq > 0, σMaxSq < β / α ∧ ∀ n i, 0 < σ₀Sq n i ∧ σ₀Sq n i ≤ σMaxSq)
    {ΘMax : ℝ} (hΘMax : 0 < ΘMax)
    {ε : ℕ → ℝ} (hε_nn : ∀ᶠ n in atTop, 0 ≤ ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    {M_n : ℕ → ℝ} (hM_lim : Tendsto M_n atTop atTop) :
    Tendsto (fun n ↦ sSup {s : ℝ | ∃ θ₀ ∈ nearlyBlackSet n (q n), (∀ i, |θ₀ i| ≤ ΘMax) ∧
      s = ∑ i : Fin n, (gaussianReal (θ₀ i) (Real.toNNReal (σ₀Sq n i))).real
        {x : ℝ | M_n n * q n * Real.log (n / q n) <
          (globalLocalBayesEstimator (localScaleMeasure a K L) (inverseGammaMeasure α β)
            ((q n / n) ^ ((1 / (2 * η)) * (1 + ε n))) x - θ₀ i) ^ 2}}) atTop (𝓝 0) := by
  obtain ⟨C, hC_pos, hthm1⟩ := thm_ig1 hprior hα1 hβ hη0 hη hq_pos hq_lim hσ_bdd hΘMax
    hε_nn hε_lim
  have hLam := IsGlobalLocalScalePrior.ae_pos_localScaleMeasure a K L
  have hSig := ae_pos_inverseGammaMeasure α β
  have hr_gt0 : ∀ᶠ n in atTop, 0 < q n / (n : ℝ) :=
    hq_pos.mono fun n ⟨hq0, hqn⟩ ↦ div_pos hq0 (by linarith)
  have hu_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) / q n) atTop atTop := by
    have hinv := (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_lim
      hr_gt0).inv_tendsto_nhdsGT_zero
    exact hinv.congr fun n ↦ by simp [inv_div]
  have hlog_ge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log ((n : ℝ) / q n) :=
    tendsto_atTop.mp (Real.tendsto_log_atTop.comp hu_lim) 1
  have hM_ge1 : ∀ᶠ n in atTop, 1 ≤ M_n n := tendsto_atTop.mp hM_lim 1
  have hupper_lim : Tendsto (fun n : ℕ ↦ C / M_n n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hM_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
  · filter_upwards [hq_pos] with n ⟨hq0, _⟩
    let S := {s : ℝ | ∃ θ₀ ∈ nearlyBlackSet n (q n), (∀ i, |θ₀ i| ≤ ΘMax) ∧
      s = ∑ i : Fin n, (gaussianReal (θ₀ i) (Real.toNNReal (σ₀Sq n i))).real
        {x : ℝ | M_n n * q n * Real.log (n / q n) <
          (globalLocalBayesEstimator (localScaleMeasure a K L) (inverseGammaMeasure α β)
            ((q n / n) ^ ((1 / (2 * η)) * (1 + ε n))) x - θ₀ i) ^ 2}}
    have h0_mem : ∑ i : Fin n, (gaussianReal ((0 : Fin n → ℝ) i)
        (Real.toNNReal (σ₀Sq n i))).real
        {x : ℝ | M_n n * q n * Real.log (n / q n) <
          (globalLocalBayesEstimator (localScaleMeasure a K L) (inverseGammaMeasure α β)
            ((q n / n) ^ ((1 / (2 * η)) * (1 + ε n))) x - (0 : Fin n → ℝ) i) ^ 2} ∈ S :=
      ⟨0, zero_mem_nearlyBlackSet n hq0.le, fun _ ↦ by simp [hΘMax.le], rfl⟩
    have hbdd : BddAbove S := ⟨(n : ℝ), by
      rintro s ⟨θ₀, _, _, rfl⟩
      calc ∑ i : Fin n, (gaussianReal (θ₀ i) (Real.toNNReal (σ₀Sq n i))).real _
          ≤ ∑ _ : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ measureReal_le_one
        _ = (n : ℝ) := by simp⟩
    exact (Finset.sum_nonneg fun i _ ↦ measureReal_nonneg).trans (le_csSup hbdd h0_mem)
  · filter_upwards [hq_pos, hlog_ge1, hM_ge1, hthm1] with n ⟨hq0, hqn⟩ hlog1 hM1 hrisk_bd
    have hn_pos : 0 < (n : ℝ) := by linarith
    let τ_n : ℝ := (q n / n) ^ ((1 / (2 * η)) * (1 + ε n))
    have hτ0 : 0 < τ_n := Real.rpow_pos_of_pos (div_pos hq0 hn_pos) _
    let thresh : ℝ := M_n n * q n * Real.log (n / q n)
    have hthresh_pos : 0 < thresh := by dsimp only [thresh]; positivity
    refine csSup_le ?_ ?_
    · exact ⟨_, ⟨0, zero_mem_nearlyBlackSet n hq0.le, fun _ ↦ by simp [hΘMax.le], rfl⟩⟩
    · rintro s ⟨θ₀, hθ₀, hθ_amp, rfl⟩
      have hcoord_markov : ∀ i : Fin n,
          (gaussianReal (θ₀ i) (Real.toNNReal (σ₀Sq n i))).real
            {x : ℝ | thresh < (globalLocalBayesEstimator (localScaleMeasure a K L)
              (inverseGammaMeasure α β) τ_n x - θ₀ i) ^ 2} ≤
          coordFrequentistRisk (localScaleMeasure a K L) (inverseGammaMeasure α β)
            τ_n (θ₀ i) (σ₀Sq n i) / thresh := by
        intro i
        let μ_i := gaussianReal (θ₀ i) (Real.toNNReal (σ₀Sq n i))
        let f_i : ℝ → ℝ := fun x ↦ (globalLocalBayesEstimator (localScaleMeasure a K L)
          (inverseGammaMeasure α β) τ_n x - θ₀ i) ^ 2
        have hint_i : Integrable f_i μ_i :=
          integrable_bayesEstimator_sub_sq hLam hSig hτ0 (θ₀ i) (σ₀Sq n i)
        have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
          hint_i thresh
        have hsub_meas : μ_i.real {x : ℝ | thresh < f_i x} ≤ μ_i.real {x : ℝ | thresh ≤ f_i x} :=
          measureReal_mono (fun x hx ↦ le_of_lt (show thresh < f_i x from hx))
        rw [measureReal_def] at hsub_meas
        have hmul_le : thresh * μ_i.real {x : ℝ | thresh < f_i x} ≤
            coordFrequentistRisk (localScaleMeasure a K L) (inverseGammaMeasure α β)
              τ_n (θ₀ i) (σ₀Sq n i) := by
          rw [coordFrequentistRisk_def]
          calc thresh * μ_i.real {x : ℝ | thresh < f_i x}
              ≤ thresh * (μ_i {x : ℝ | thresh ≤ f_i x}).toReal :=
                mul_le_mul_of_nonneg_left hsub_meas hthresh_pos.le
            _ ≤ ∫ x, f_i x ∂μ_i := hmark
        exact (le_div_iff₀' hthresh_pos).mpr hmul_le
      have hsum_le : ∑ i : Fin n, (gaussianReal (θ₀ i) (Real.toNNReal (σ₀Sq n i))).real
          {x : ℝ | thresh < (globalLocalBayesEstimator (localScaleMeasure a K L)
            (inverseGammaMeasure α β) τ_n x - θ₀ i) ^ 2} ≤
          totalFrequentistRisk n (localScaleMeasure a K L) (inverseGammaMeasure α β)
            τ_n θ₀ (σ₀Sq n) / thresh := by
        rw [totalFrequentistRisk_def, Finset.sum_div]
        exact Finset.sum_le_sum fun i _ ↦ hcoord_markov i
      have hrate := hrisk_bd θ₀ hθ₀ hθ_amp
      have hqlog_pos : 0 < q n * Real.log (n / q n) := by positivity
      calc ∑ i : Fin n, (gaussianReal (θ₀ i) (Real.toNNReal (σ₀Sq n i))).real
            {x : ℝ | thresh < (globalLocalBayesEstimator (localScaleMeasure a K L)
              (inverseGammaMeasure α β) τ_n x - θ₀ i) ^ 2}
          ≤ totalFrequentistRisk n (localScaleMeasure a K L) (inverseGammaMeasure α β)
              τ_n θ₀ (σ₀Sq n) / thresh := hsum_le
        _ = (totalFrequentistRisk n (localScaleMeasure a K L) (inverseGammaMeasure α β)
              τ_n θ₀ (σ₀Sq n) / (q n * Real.log (n / q n))) / M_n n := by
            dsimp only [thresh]; field_simp [(by linarith : M_n n ≠ 0), hqlog_pos.ne']
        _ ≤ C / M_n n := div_le_div_of_nonneg_right hrate (by linarith)

/-- Joint non-vacuity witness for `thm_ig1` and `thm_ig2`: the horseshoe prior
(`a = 1 / 2`, `K = π⁻¹`, `M = 1`, `L = horseshoeSlowlyVarying`) with inverse-gamma error
variance prior `InvGamma(2, 1)`, `η = 1 / 8`, `q n = 1`, `σ₀Sq n i = 1 / 4`, `ΘMax = 1`,
`ε n = 0`, and `M_n n = n + 1` satisfies all standing hypotheses simultaneously. -/
theorem inverse_gamma_theorems_hypotheses_nonvacuous :
    let a : ℝ := 1 / 2
    let K : ℝ := Real.pi⁻¹
    let M : ℝ := 1
    let L : ℝ → ℝ := horseshoeSlowlyVarying
    let α : ℝ := 2
    let β : ℝ := 1
    let η : ℝ := 1 / 8
    let q : ℕ → ℝ := fun _ ↦ 1
    let σ₀Sq : (n : ℕ) → Fin n → ℝ := fun _ _ ↦ 1 / 4
    let ΘMax : ℝ := 1
    let ε : ℕ → ℝ := fun _ ↦ 0
    let M_n : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    IsGlobalLocalScalePrior a K M L ∧
    IsProbabilityMeasure (localScaleMeasure a K L) ∧
    IsProbabilityMeasure (inverseGammaMeasure α β) ∧
    a + 1 < α ∧ 0 < β ∧ 0 < η ∧ η < min a (1 / 2) ∧
    (∀ᶠ n in atTop, 0 < q n ∧ q n < n) ∧
    Tendsto (fun n ↦ q n / n) atTop (𝓝 0) ∧
    (∃ σMaxSq > 0, σMaxSq < β / α ∧ ∀ n i, 0 < σ₀Sq n i ∧ σ₀Sq n i ≤ σMaxSq) ∧
    0 < ΘMax ∧
    (∀ᶠ n in atTop, 0 ≤ ε n) ∧
    Tendsto ε atTop (𝓝 0) ∧
    Tendsto M_n atTop atTop := by
  refine ⟨isGlobalLocalScalePrior_horseshoe,
    isGlobalLocalScalePrior_horseshoe.isProbabilityMeasure_localScaleMeasure,
    isProbabilityMeasure_inverseGammaMeasure (by norm_num) (by norm_num),
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_,
    ⟨1 / 4, by norm_num, by norm_num, fun _ _ ↦ ⟨by norm_num, le_rfl⟩⟩,
    by norm_num, Eventually.of_forall fun _ ↦ le_rfl, tendsto_const_nhds, ?_⟩
  · filter_upwards [eventually_gt_atTop 1] with n hn
    exact ⟨zero_lt_one, by exact_mod_cast hn⟩
  · exact tendsto_one_div_atTop_nhds_zero_nat
  · exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop

end MainTheorems

end Papers.arxiv_2607_29498
