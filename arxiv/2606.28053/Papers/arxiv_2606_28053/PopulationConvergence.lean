module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajita Chandak, Kathryn Dullerud, "Global
   convergence analysis of mixtures of Exponential densities", arXiv:2606.28053 (v1),
   https://arxiv.org/abs/2606.28053v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28053.Model

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Population EM Contraction and Global Convergence Rate

This module formalizes the monotonicity, fixed-point, partial-derivative, linear contraction, and
iteration-complexity analysis of the population Expectation-Maximization (EM) operator
$f(\beta, \mu) = \mathbb{E}_\mu[g(X, \beta)]$ for balanced two-component mixtures of exponential
densities $P_{\beta^*} = \frac{1}{2}\mathrm{Exp}(\beta^*) + \frac{1}{2}\mathrm{Exp}(\beta^*/\alpha)$
with $\alpha > 1$ and $\beta^* > 0$.

## Main declarations

* `lem_f_fixed_point`, `lem_f_strictMonoOn_left`, `monotoneOn_popEMOperator_left`,
  `popEMOperator_mem_Ioo`: structural properties of $f(\beta, \mu)$ (`Lemma lem:f_properties`).
* `popEMDeriv2`, `hasDerivAt_popEMOperator_right`, `lem_partial_deriv`: exact partial derivative
  $\partial f(\beta, \mu) / \partial \mu$ (`eq:partial_f`), differentiation under the integral sign,
  and uniform sharp lower bound $\partial f(\beta, \mu) / \partial \mu \ge \kappa_\alpha$
  (`Lemma lem:partial_deriv`).
* `eleven_lt_alphaMax`, `alphaMax_lt_twelve`, `kappaAlpha_pos_of_mem_Ioo`, `kappaAlpha_lt_one`:
  characterization of the contraction regime $\alpha \in (1, \alpha_{\max})$ with
  $\alpha_{\max} \in (11, 12)$ where $\kappa_\alpha \in (0, 1)$.
* `thm_pop_recursion`: one-step linear contraction
  $|\beta_{t+1} - \beta^*| \le (1 - \kappa_\alpha)|\beta_t - \beta^*|$
  (`Theorem thm:pop_recursion`).
* `cor_pop_conv`: geometric convergence rate and $\varepsilon$-accuracy iteration bound
  (`Corollary cor:pop_conv`).

## Source correspondence

* `main.tex` (`arXiv:2606.28053v1`):
  * `\label{lem:f_properties}`, `\label{eq:f}`: `lem_f_fixed_point`, `lem_f_strictMonoOn_left`.
  * `\label{lem:partial_deriv}`, `\label{eq:partial_f}`: `popEMDeriv2`,
    `hasDerivAt_popEMOperator_right`, `lem_partial_deriv`.
  * `\label{thm:pop_recursion}`: `thm_pop_recursion`.
  * `\label{cor:pop_conv}`: `cor_pop_conv`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_28053

/-! ### Integral Representation and Structural Properties (`Lemma lem:f_properties`) -/

private def mixDensityIoi (α μ x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Real.exp (-x / μ) / μ + α * Real.exp (-x * α / μ) / μ)

private lemma mixDensityIoi_pos {α μ x : ℝ} (hα : 0 < α) (hμ : 0 < μ) :
    0 < mixDensityIoi α μ x := by
  unfold mixDensityIoi
  positivity

private lemma integrable_mixDensityIoi_mul {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    {f : ℝ → ℝ} (hf : Integrable f (expMixMeasure α μ)) :
    IntegrableOn (fun x ↦ mixDensityIoi α μ x * f x) (Set.Ioi 0) volume := by
  have hr : ∀ z, 0 < balancedSimplex.weights z → 0 < expMixRates α μ z :=
    fun z _ ↦ expMixRates_pos hα hμ z
  have hcomp := (TauCeti.Probability.integrable_hyperexponentialMeasure_iff hr).mp
    (by simpa only [expMixMeasure_def] using hf)
  have h1 : IntegrableOn (fun x ↦ (μ⁻¹ * Real.exp (-(μ⁻¹ * x))) * f x) (Set.Ioi 0) volume := by
    simpa [smul_eq_mul] using
      (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi (inv_pos.mpr hμ) f).mp
        (hcomp true (by simp))
  have h0 : IntegrableOn (fun x ↦ ((α * μ⁻¹) * Real.exp (-((α * μ⁻¹) * x))) * f x)
      (Set.Ioi 0) volume := by
    simpa [smul_eq_mul] using
      (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi
        (mul_pos hα (inv_pos.mpr hμ)) f).mp (hcomp false (by simp))
  have hsum : IntegrableOn (fun x ↦
      (1 / 2 : ℝ) * ((μ⁻¹ * Real.exp (-(μ⁻¹ * x))) * f x) +
        (1 / 2 : ℝ) * (((α * μ⁻¹) * Real.exp (-((α * μ⁻¹) * x))) * f x))
      (Set.Ioi 0) volume :=
    (h1.const_mul (1 / 2 : ℝ)).add (h0.const_mul (1 / 2 : ℝ))
  refine hsum.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only [mixDensityIoi]
  have he1 : -(μ⁻¹ * x) = -x / μ := by ring
  have he0 : -((α * μ⁻¹) * x) = -x * α / μ := by ring
  rw [he1, he0, div_eq_mul_inv, div_eq_mul_inv]
  ring

private lemma integral_expMixMeasure_eq_integral_Ioi {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    {f : ℝ → ℝ} (hf : Integrable f (expMixMeasure α μ)) :
    ∫ x, f x ∂expMixMeasure α μ = ∫ x in Set.Ioi 0, mixDensityIoi α μ x * f x := by
  have hr : ∀ z, 0 < balancedSimplex.weights z → 0 < expMixRates α μ z :=
    fun z _ ↦ expMixRates_pos hα hμ z
  have hcomp := (TauCeti.Probability.integrable_hyperexponentialMeasure_iff hr).mp
    (by simpa only [expMixMeasure_def] using hf)
  have h1 : IntegrableOn (fun x ↦ (μ⁻¹ * Real.exp (-(μ⁻¹ * x))) * f x) (Set.Ioi 0) volume := by
    simpa [smul_eq_mul] using
      (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi (inv_pos.mpr hμ) f).mp
        (hcomp true (by simp))
  have h0 : IntegrableOn (fun x ↦ ((α * μ⁻¹) * Real.exp (-((α * μ⁻¹) * x))) * f x)
      (Set.Ioi 0) volume := by
    simpa [smul_eq_mul] using
      (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi
        (mul_pos hα (inv_pos.mpr hμ)) f).mp (hcomp false (by simp))
  rw [expMixMeasure_def, TauCeti.Probability.integral_hyperexponentialMeasure hr
      (by simpa only [expMixMeasure_def] using hf), Fintype.sum_bool]
  simp only [balancedSimplex_weights, expMixRates_true, expMixRates_false, NNReal.coe_div,
    NNReal.coe_one, NNReal.coe_ofNat, smul_eq_mul]
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi (inv_pos.mpr hμ) f,
    TauCeti.Probability.integral_expMeasure_eq_integral_Ioi (mul_pos hα (inv_pos.mpr hμ)) f]
  simp only [smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (h1.const_mul (1 / 2 : ℝ)) (h0.const_mul (1 / 2 : ℝ))]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  dsimp only [mixDensityIoi]
  have he1 : -(μ⁻¹ * x) = -x / μ := by ring
  have he0 : -((α * μ⁻¹) * x) = -x * α / μ := by ring
  rw [he1, he0, div_eq_mul_inv, div_eq_mul_inv]
  ring

private lemma integrable_id_expMixMeasure {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) :
    Integrable (fun x : ℝ ↦ x) (expMixMeasure α μ) := by
  have hr : ∀ z, 0 < balancedSimplex.weights z → 0 < expMixRates α μ z :=
    fun z _ ↦ expMixRates_pos hα hμ z
  rw [expMixMeasure_def, TauCeti.Probability.integrable_hyperexponentialMeasure_iff hr]
  intro z _
  simpa using TauCeti.Probability.integrable_pow_expMeasure (hr z (by simp)) 1

private lemma integrable_mul_bayesResponsibility {α β μ : ℝ} (hα : 1 < α) (hβ : 0 < β)
    (hμ : 0 < μ) :
    Integrable (fun x : ℝ ↦ x * bayesResponsibility α β x) (expMixMeasure α μ) := by
  refine (integrable_id_expMixMeasure (by linarith) hμ).norm.mono' ?_ ?_
  · refine (measurable_id.mul (Measurable.inv (measurable_const.add
      (measurable_const.mul (Real.measurable_exp.comp
        ((measurable_const.mul measurable_id).div_const β)))))).aestronglyMeasurable
  · filter_upwards [ae_pos_expMixMeasure α μ] with x hx
    have hb := bayesResponsibility_bounds hα hβ hx.le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hx,
      abs_of_nonneg (le_trans (by positivity) hb.1)]
    exact mul_le_of_le_one_right hx.le hb.2

private lemma integrable_emKernel_expMixMeasure {α β μ : ℝ} (hα : 1 < α) (hβ : 0 < β)
    (hμ : 0 < μ) :
    Integrable (emKernel α β) (expMixMeasure α μ) := by
  have hfn : emKernel α β = fun x ↦ α * x - (α - 1) * (x * bayesResponsibility α β x) := by
    ext x; rw [emKernel_def]; ring
  rw [hfn]
  exact ((integrable_id_expMixMeasure (by linarith) hμ).const_mul α).sub
    ((integrable_mul_bayesResponsibility hα hβ hμ).const_mul (α - 1))

/-- **Lemma (`lem:f_properties`, item 1)**: Every $\beta > 0$ is a fixed point of the population EM
operator, i.e., $f(\beta, \beta) = \beta$ for $\alpha > 1$. -/
theorem lem_f_fixed_point {α β : ℝ} (hα : 1 < α) (hβ : 0 < β) :
    popEMOperator α β β = β := by
  have hα_pos : 0 < α := by linarith
  rw [popEMOperator_eq_split hα hβ hβ, integral_id_expMixMeasure hα_pos hβ,
    integral_expMixMeasure_eq_integral_Ioi hα_pos hβ
      (integrable_mul_bayesResponsibility hα hβ hβ)]
  have hint_id :
      ∫ x in Set.Ioi (0 : ℝ), mixDensityIoi α β x * (x * bayesResponsibility α β x) =
        (1 / 2 : ℝ) * β := by
    have hcongr :
        ∫ x in Set.Ioi (0 : ℝ), mixDensityIoi α β x * (x * bayesResponsibility α β x) =
          ∫ x in Set.Ioi (0 : ℝ), (1 / 2 : ℝ) * ((β⁻¹ * Real.exp (-(β⁻¹ * x))) * x) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      unfold mixDensityIoi
      rw [bayesResponsibility_def]
      have hden : 1 + α * Real.exp ((1 - α) * x / β) ≠ 0 := by
        have := mul_pos hα_pos (Real.exp_pos ((1 - α) * x / β))
        linarith
      have hexp_split : Real.exp (-x * α / β) =
          Real.exp (-x / β) * Real.exp ((1 - α) * x / β) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hexp_inv : -(β⁻¹ * x) = -x / β := by ring
      rw [hexp_split, hexp_inv]
      field_simp [hden, hβ.ne']
    have hexp_int : ∫ x in Set.Ioi (0 : ℝ), (β⁻¹ * Real.exp (-(β⁻¹ * x))) * x = β := by
      have h := TauCeti.Probability.integral_expMeasure_eq_integral_Ioi
        (inv_pos.mpr hβ) (fun x : ℝ ↦ x)
      rw [TauCeti.Probability.integral_id_expMeasure (inv_pos.mpr hβ), inv_inv] at h
      simpa only [smul_eq_mul] using h.symm
    rw [hcongr, integral_const_mul, hexp_int]
  rw [hint_id]
  field_simp [hα_pos.ne']
  ring

/-- **Lemma (`lem:f_properties`, item 2)**: For $\alpha > 1$ and $\mu > 0$, the population EM
operator $\beta \mapsto f(\beta, \mu)$ is strictly increasing on $(0, \infty)$. -/
theorem lem_f_strictMonoOn_left {α μ : ℝ} (hα : 1 < α) (hμ : 0 < μ) :
    StrictMonoOn (fun β ↦ popEMOperator α β μ) (Set.Ioi 0) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  dsimp only
  have hα_pos : 0 < α := by linarith
  have hint1 : IntegrableOn (fun x ↦ mixDensityIoi α μ x * emKernel α β₁ x) (Set.Ioi 0) volume :=
    integrable_mixDensityIoi_mul hα_pos hμ (integrable_emKernel_expMixMeasure hα hβ₁ hμ)
  have hint2 : IntegrableOn (fun x ↦ mixDensityIoi α μ x * emKernel α β₂ x) (Set.Ioi 0) volume :=
    integrable_mixDensityIoi_mul hα_pos hμ (integrable_emKernel_expMixMeasure hα hβ₂ hμ)
  rw [← sub_pos, popEMOperator_def, popEMOperator_def,
    integral_expMixMeasure_eq_integral_Ioi hα_pos hμ (integrable_emKernel_expMixMeasure hα hβ₂ hμ),
    integral_expMixMeasure_eq_integral_Ioi hα_pos hμ (integrable_emKernel_expMixMeasure hα hβ₁ hμ),
    ← integral_sub hint2 hint1]
  have hpos_pt : ∀ x ∈ Set.Ioi (0 : ℝ),
      0 < mixDensityIoi α μ x * emKernel α β₂ x - mixDensityIoi α μ x * emKernel α β₁ x := by
    intro x (hx : 0 < x)
    have hdens : 0 < mixDensityIoi α μ x := mixDensityIoi_pos hα_pos hμ
    have hexp_lt : Real.exp ((1 - α) * x / β₁) < Real.exp ((1 - α) * x / β₂) := by
      refine Real.exp_lt_exp.mpr ?_
      have hneg : (1 - α) * x < 0 := mul_neg_of_neg_of_pos (by linarith) hx
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_lt_mul_of_neg_left (inv_strictAnti₀ hβ₁ hlt) hneg
    have hresp_lt : bayesResponsibility α β₂ x < bayesResponsibility α β₁ x := by
      rw [bayesResponsibility_def, bayesResponsibility_def]
      have hden_pos : 0 < 1 + α * Real.exp ((1 - α) * x / β₁) := by
        have := mul_pos hα_pos (Real.exp_pos ((1 - α) * x / β₁))
        linarith
      exact inv_strictAnti₀ hden_pos (by nlinarith)
    have hkern_lt : emKernel α β₁ x < emKernel α β₂ x := by
      rw [emKernel_def, emKernel_def]
      have hax : 0 < (α - 1) * x := mul_pos (by linarith) hx
      nlinarith
    nlinarith
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ (hpos_pt x hx).le) (hint2.sub hint1)]
  have hsupp : Function.support
      (fun x ↦ mixDensityIoi α μ x * emKernel α β₂ x - mixDensityIoi α μ x * emKernel α β₁ x) ∩
      Set.Ioi 0 = Set.Ioi 0 := by
    ext x
    simp only [mem_inter_iff, Function.mem_support, ne_eq, and_iff_right_iff_imp]
    intro hx
    exact (hpos_pt x hx).ne'
  rw [hsupp, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- Monotonicity corollary of `lem_f_strictMonoOn_left`: $\beta \mapsto f(\beta, \mu)$ is monotone
on $(0, \infty)$. -/
theorem monotoneOn_popEMOperator_left {α μ : ℝ} (hα : 1 < α) (hμ : 0 < μ) :
    MonotoneOn (fun β ↦ popEMOperator α β μ) (Set.Ioi 0) :=
  (lem_f_strictMonoOn_left hα hμ).monotoneOn

/-- For $\alpha > 1$, $\beta > 0$, and $\mu > 0$, the population EM operator satisfies
$\frac{(\alpha + 1)\mu}{2\alpha} < f(\beta, \mu) < \frac{(\alpha + 1)\mu}{2}$. -/
theorem popEMOperator_mem_Ioo {α β μ : ℝ} (hα : 1 < α) (hβ : 0 < β) (hμ : 0 < μ) :
    popEMOperator α β μ ∈ Set.Ioo ((α + 1) * μ / (2 * α)) ((α + 1) * μ / 2) := by
  have hα_pos : 0 < α := by linarith
  have hmean : ∫ x, x ∂expMixMeasure α μ = (α + 1) * μ / (2 * α) :=
    integral_id_expMixMeasure hα_pos hμ
  have hint_id : IntegrableOn (fun x ↦ mixDensityIoi α μ x * x) (Set.Ioi 0) volume :=
    integrable_mixDensityIoi_mul hα_pos hμ (integrable_id_expMixMeasure hα_pos hμ)
  have hint_resp : IntegrableOn (fun x ↦ mixDensityIoi α μ x * (x * bayesResponsibility α β x))
      (Set.Ioi 0) volume :=
    integrable_mixDensityIoi_mul hα_pos hμ (integrable_mul_bayesResponsibility hα hβ hμ)
  have hresp_int_Ioo :
      ∫ x in Set.Ioi (0 : ℝ), mixDensityIoi α μ x * (x * bayesResponsibility α β x) ∈
        Set.Ioo ((1 + α)⁻¹ * ((α + 1) * μ / (2 * α))) ((α + 1) * μ / (2 * α)) := by
    have hmean_Ioi :
        ∫ x in Set.Ioi (0 : ℝ), mixDensityIoi α μ x * x = (α + 1) * μ / (2 * α) := by
      rw [← integral_expMixMeasure_eq_integral_Ioi hα_pos hμ
        (integrable_id_expMixMeasure hα_pos hμ), hmean]
    constructor
    · rw [← sub_pos, ← hmean_Ioi, ← integral_const_mul,
        ← integral_sub hint_resp (hint_id.const_mul _)]
      have hpt : ∀ x ∈ Set.Ioi (0 : ℝ),
          0 < mixDensityIoi α μ x * (x * bayesResponsibility α β x) -
            (1 + α)⁻¹ * (mixDensityIoi α μ x * x) := by
        intro x (hx : 0 < x)
        have hdens : 0 < mixDensityIoi α μ x := mixDensityIoi_pos hα_pos hμ
        have hresp_gt : (1 + α)⁻¹ < bayesResponsibility α β x := by
          rw [bayesResponsibility_def]
          have hexp_lt : Real.exp ((1 - α) * x / β) < 1 :=
            Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
              (mul_neg_of_neg_of_pos (by linarith) hx) hβ)
          have hden_pos : 0 < 1 + α * Real.exp ((1 - α) * x / β) := by
            have := mul_pos hα_pos (Real.exp_pos ((1 - α) * x / β))
            linarith
          exact inv_strictAnti₀ hden_pos (by nlinarith)
        have hmul : 0 < mixDensityIoi α μ x * x := mul_pos hdens hx
        have hdiff : mixDensityIoi α μ x * (x * bayesResponsibility α β x) -
            (1 + α)⁻¹ * (mixDensityIoi α μ x * x) =
            (mixDensityIoi α μ x * x) * (bayesResponsibility α β x - (1 + α)⁻¹) := by ring
        rw [hdiff]
        exact mul_pos hmul (sub_pos.mpr hresp_gt)
      rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ (hpt x hx).le)
        (hint_resp.sub (hint_id.const_mul _))]
      have hsupp : Function.support (fun x ↦ mixDensityIoi α μ x * (x * bayesResponsibility α β x) -
          (1 + α)⁻¹ * (mixDensityIoi α μ x * x)) ∩ Set.Ioi 0 = Set.Ioi 0 := by
        ext x
        simp only [mem_inter_iff, Function.mem_support, ne_eq, and_iff_right_iff_imp]
        intro hx
        exact (hpt x hx).ne'
      rw [hsupp, Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    · rw [← sub_pos, ← hmean_Ioi, ← integral_sub hint_id hint_resp]
      have hpt : ∀ x ∈ Set.Ioi (0 : ℝ),
          0 < mixDensityIoi α μ x * x - mixDensityIoi α μ x * (x * bayesResponsibility α β x) := by
        intro x (hx : 0 < x)
        have hdens : 0 < mixDensityIoi α μ x := mixDensityIoi_pos hα_pos hμ
        have hresp_lt : bayesResponsibility α β x < 1 :=
          (bayesResponsibility_mem_Ioo hα_pos β x).2
        have hdiff : mixDensityIoi α μ x * x -
            mixDensityIoi α μ x * (x * bayesResponsibility α β x) =
            (mixDensityIoi α μ x * x) * (1 - bayesResponsibility α β x) := by ring
        rw [hdiff]
        exact mul_pos (mul_pos hdens hx) (sub_pos.mpr hresp_lt)
      rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ (hpt x hx).le)
        (hint_id.sub hint_resp)]
      have hsupp : Function.support (fun x ↦ mixDensityIoi α μ x * x -
          mixDensityIoi α μ x * (x * bayesResponsibility α β x)) ∩ Set.Ioi 0 = Set.Ioi 0 := by
        ext x
        simp only [mem_inter_iff, Function.mem_support, ne_eq, and_iff_right_iff_imp]
        intro hx
        exact (hpt x hx).ne'
      rw [hsupp, Real.volume_Ioi]
      exact ENNReal.zero_lt_top
  rw [popEMOperator_eq_split hα hβ hμ, hmean,
    integral_expMixMeasure_eq_integral_Ioi hα_pos hμ (integrable_mul_bayesResponsibility hα hβ hμ)]
  constructor
  · nlinarith [hresp_int_Ioo.2]
  · have hup1 : α * ((α + 1) * μ / (2 * α)) -
        (α - 1) * ((1 + α)⁻¹ * ((α + 1) * μ / (2 * α))) = (α ^ 2 + 1) * μ / (2 * α) := by
      field_simp [hα_pos.ne', (by linarith : 1 + α ≠ 0)]
      ring
    have hup2 : (α ^ 2 + 1) * μ / (2 * α) < (α + 1) * μ / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    nlinarith [hresp_int_Ioo.1]

/-- Strict positivity of `popEMOperator α β μ` for $\alpha > 1$, $\beta > 0$, and $\mu > 0$. -/
theorem popEMOperator_pos {α β μ : ℝ} (hα : 1 < α) (hβ : 0 < β) (hμ : 0 < μ) :
    0 < popEMOperator α β μ :=
  lt_trans (by positivity) (popEMOperator_mem_Ioo hα hβ hμ).1

/-- Lower bound $\mu / 2 < f(\beta, \mu)$ for $\alpha > 1$, $\beta > 0$, and $\mu > 0$. -/
theorem half_lt_popEMOperator {α β μ : ℝ} (hα : 1 < α) (hβ : 0 < β) (hμ : 0 < μ) :
    μ / 2 < popEMOperator α β μ := by
  have h1 : μ / 2 < (α + 1) * μ / (2 * α) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact lt_trans h1 (popEMOperator_mem_Ioo hα hβ hμ).1

/-! ### Partial Derivative with Respect to Second Argument (`Lemma lem:partial_deriv`) -/

/-- Partial derivative $\frac{\partial f(\beta, \mu)}{\partial \mu}$ of the population EM
operator with respect to its second argument (`eq:partial_f`):
$$\frac{\partial f(\beta, \mu)}{\partial \mu} = \frac{\alpha + 1}{2} - \frac{\alpha - 1}{2}
\int_0^\infty x \left[\frac{e^{-x/\mu}}{\mu^2}\left(\frac{x}{\mu} - 1\right) +
\frac{\alpha e^{-\alpha x/\mu}}{\mu^2}\left(\frac{\alpha x}{\mu} - 1\right)\right]
\left(1 + \alpha e^{(1-\alpha)x/\beta}\right)^{-1}\,dx.$$ -/
def popEMDeriv2 (α β μ : ℝ) : ℝ :=
  (α + 1) / 2 -
    ((α - 1) / 2) *
      ∫ x in Set.Ioi (0 : ℝ),
        x * (Real.exp (-x / μ) / μ ^ 2 * (x / μ - 1) +
          α * Real.exp (-x * α / μ) / μ ^ 2 * (α * x / μ - 1)) *
          bayesResponsibility α β x

/-- Definitional expansion of `popEMDeriv2`. -/
lemma popEMDeriv2_def (α β μ : ℝ) :
    popEMDeriv2 α β μ =
      (α + 1) / 2 -
        ((α - 1) / 2) *
          ∫ x in Set.Ioi (0 : ℝ),
            x * (Real.exp (-x / μ) / μ ^ 2 * (x / μ - 1) +
              α * Real.exp (-x * α / μ) / μ ^ 2 * (α * x / μ - 1)) *
              bayesResponsibility α β x := rfl

private lemma integrableOn_exp_neg_mul_pow {r : ℝ} (hr : 0 < r) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * Real.exp (-(r * x))) (Set.Ioi 0) volume := by
  have hint : IntegrableOn (fun x : ℝ ↦ (r * Real.exp (-(r * x))) * x ^ n) (Set.Ioi 0) volume := by
    simpa [smul_eq_mul] using
      (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr
        (fun x : ℝ ↦ x ^ n)).mp (TauCeti.Probability.integrable_pow_expMeasure hr n)
  have hcongr : IntegrableOn (fun x : ℝ ↦ r⁻¹ * ((r * Real.exp (-(r * x))) * x ^ n))
      (Set.Ioi 0) volume :=
    hint.const_mul r⁻¹
  refine hcongr.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  field_simp [hr.ne']

private lemma hasDerivAt_exp_div_param {c x m : ℝ} (hm : m ≠ 0) :
    HasDerivAt (fun t ↦ Real.exp (-x * c / t) / t)
      (Real.exp (-x * c / m) / m ^ 2 * (c * x / m - 1)) m := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -x * c / t) (-(-x * c) / m ^ 2) m := by
    have hinv : HasDerivAt (fun t : ℝ ↦ (-x * c) * t⁻¹) ((-x * c) * (-(m ^ 2)⁻¹)) m :=
      (hasDerivAt_inv hm).const_mul (-x * c)
    have hfun : (fun t : ℝ ↦ (-x * c) * t⁻¹) = (fun t : ℝ ↦ -x * c / t) := by
      ext t; rw [div_eq_mul_inv]
    rw [hfun] at hinv
    refine hinv.congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-x * c / t))
      (Real.exp (-x * c / m) * (-(-x * c) / m ^ 2)) m :=
    Real.hasDerivAt_exp _ |>.comp m h1
  have h3 : HasDerivAt (fun t : ℝ ↦ Real.exp (-x * c / t) / t)
      ((Real.exp (-x * c / m) * (-(-x * c) / m ^ 2) * m - Real.exp (-x * c / m) * 1) / m ^ 2) m :=
    h2.div (hasDerivAt_id m) hm
  refine h3.congr_deriv ?_
  field_simp [hm]

/-- Differentiation under the integral sign for $\mu \mapsto f(\beta, \mu)$ at every $\mu > 0$. -/
theorem hasDerivAt_popEMOperator_right {α β μ : ℝ} (hα : 1 < α) (hβ : 0 < β) (hμ : 0 < μ) :
    HasDerivAt (fun m ↦ popEMOperator α β m) (popEMDeriv2 α β μ) μ := by
  have hα_pos : 0 < α := by linarith
  let F : ℝ → ℝ → ℝ := fun m x ↦
    x * (Real.exp (-x / m) / m + α * Real.exp (-x * α / m) / m) * bayesResponsibility α β x
  let F' : ℝ → ℝ → ℝ := fun m x ↦
    x * (Real.exp (-x / m) / m ^ 2 * (x / m - 1) +
      α * Real.exp (-x * α / m) / m ^ 2 * (α * x / m - 1)) * bayesResponsibility α β x
  have h_eq : ∀ᶠ m in 𝓝 μ,
      popEMOperator α β m = ((α + 1) / 2) * m - ((α - 1) / 2) * ∫ x in Set.Ioi (0 : ℝ), F m x := by
    filter_upwards [eventually_gt_nhds hμ] with m hm
    rw [popEMOperator_eq_split hα hβ hm, integral_id_expMixMeasure hα_pos hm,
      integral_expMixMeasure_eq_integral_Ioi hα_pos hm
        (integrable_mul_bayesResponsibility hα hβ hm)]
    have hlin : α * ((α + 1) * m / (2 * α)) = ((α + 1) / 2) * m := by
      field_simp [hα_pos.ne']
    have hint_eq :
        ∫ x in Set.Ioi (0 : ℝ), mixDensityIoi α m x * (x * bayesResponsibility α β x) =
          (1 / 2 : ℝ) * ∫ x in Set.Ioi (0 : ℝ), F m x := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      dsimp only [F, mixDensityIoi]
      ring
    rw [hlin, hint_eq]
    ring
  have hs : Set.Ioo (μ / 2) (2 * μ) ∈ 𝓝 μ :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ᶠ m in 𝓝 μ, AEStronglyMeasurable (F m) (volume.restrict (Set.Ioi 0)) := by
    refine Filter.Eventually.of_forall fun m ↦ ?_
    have hm1 : Measurable (fun x : ℝ ↦ Real.exp (-x / m) / m + α * Real.exp (-x * α / m) / m) :=
      ((Real.measurable_exp.comp ((measurable_id.neg).div_const m)).div_const m).add
        ((measurable_const.mul (Real.measurable_exp.comp
          (((measurable_id.neg).mul_const α).div_const m))).div_const m)
    have hmr : Measurable (fun x : ℝ ↦ bayesResponsibility α β x) :=
      Measurable.inv (measurable_const.add (measurable_const.mul (Real.measurable_exp.comp
        ((measurable_const.mul measurable_id).div_const β))))
    exact ((measurable_id.mul hm1).mul hmr).aestronglyMeasurable
  have hF_int : Integrable (F μ) (volume.restrict (Set.Ioi 0)) := by
    have h : IntegrableOn
        (fun x ↦ (2 : ℝ) * (mixDensityIoi α μ x * (x * bayesResponsibility α β x)))
        (Set.Ioi 0) volume :=
      (integrable_mixDensityIoi_mul hα_pos hμ
        (integrable_mul_bayesResponsibility hα hβ hμ)).const_mul 2
    refine h.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only [F, mixDensityIoi]
    ring
  have hF'_meas : AEStronglyMeasurable (F' μ) (volume.restrict (Set.Ioi 0)) := by
    have hm1 : Measurable (fun x : ℝ ↦
        Real.exp (-x / μ) / μ ^ 2 * (x / μ - 1) +
          α * Real.exp (-x * α / μ) / μ ^ 2 * (α * x / μ - 1)) :=
      (((Real.measurable_exp.comp ((measurable_id.neg).div_const μ)).div_const (μ ^ 2)).mul
        ((measurable_id.div_const μ).sub measurable_const)).add
        (((measurable_const.mul (Real.measurable_exp.comp
          (((measurable_id.neg).mul_const α).div_const μ))).div_const (μ ^ 2)).mul
          (((measurable_const.mul measurable_id).div_const μ).sub measurable_const))
    have hmr : Measurable (fun x : ℝ ↦ bayesResponsibility α β x) :=
      Measurable.inv (measurable_const.add (measurable_const.mul (Real.measurable_exp.comp
        ((measurable_const.mul measurable_id).div_const β))))
    exact ((measurable_id.mul hm1).mul hmr).aestronglyMeasurable
  let r0 : ℝ := (2 * μ)⁻¹
  have hr0 : 0 < r0 := inv_pos.mpr (by linarith)
  let C : ℝ := (4 / μ ^ 2) * ((2 / μ) + α * (2 * α / μ)) + (4 / μ ^ 2) * (1 + α)
  let bound : ℝ → ℝ := fun x ↦
    C * (x ^ 2 * Real.exp (-(r0 * x)) + x * Real.exp (-(r0 * x)))
  have h_bound : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), ∀ m ∈ Set.Ioo (μ / 2) (2 * μ),
      ‖F' m x‖ ≤ bound x := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 0 < x) m hm ↦ ?_
    have hm_pos : 0 < m := by linarith [hm.1]
    have hm_inv : m⁻¹ ≤ 2 / μ := by
      have hrew : 2 / μ = (μ / 2)⁻¹ := by field_simp [hμ.ne']
      rw [hrew]
      exact inv_anti₀ (by positivity) hm.1.le
    have hm_sq_inv : (m ^ 2)⁻¹ ≤ 4 / μ ^ 2 := by
      have hsq : (μ / 2) ^ 2 ≤ m ^ 2 := by nlinarith [hm.1]
      have hinv : (m ^ 2)⁻¹ ≤ ((μ / 2) ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq
      have hrew : ((μ / 2) ^ 2)⁻¹ = 4 / μ ^ 2 := by field_simp [hμ.ne']; norm_num
      linarith
    have hexp1 : Real.exp (-x / m) ≤ Real.exp (-(r0 * x)) := by
      refine Real.exp_le_exp.mpr ?_
      dsimp only [r0]
      have h1 : x * (2 * μ)⁻¹ ≤ x * m⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ hm_pos hm.2.le) hx.le
      linarith [show -x / m = -(x * m⁻¹) by ring, show -((2 * μ)⁻¹ * x) = -(x * (2 * μ)⁻¹) by ring]
    have hexp2 : Real.exp (-x * α / m) ≤ Real.exp (-(r0 * x)) := by
      refine Real.exp_le_exp.mpr ?_
      dsimp only [r0]
      have h1 : x * (2 * μ)⁻¹ ≤ x * m⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ hm_pos hm.2.le) hx.le
      have h2 : x * m⁻¹ ≤ α * (x * m⁻¹) := le_mul_of_one_le_left (by positivity) hα.le
      linarith [show -x * α / m = -(α * (x * m⁻¹)) by ring,
        show -((2 * μ)⁻¹ * x) = -(x * (2 * μ)⁻¹) by ring]
    have habs1 : |x / m - 1| ≤ (2 / μ) * x + 1 := by
      rw [abs_le]
      have h1 : 0 ≤ x / m := div_nonneg hx.le hm_pos.le
      have h2 : 0 ≤ (2 / μ) * x := by positivity
      have h3 : x / m ≤ (2 / μ) * x := by
        rw [div_eq_mul_inv]
        calc x * m⁻¹ = m⁻¹ * x := mul_comm _ _
          _ ≤ (2 / μ) * x := mul_le_mul_of_nonneg_right hm_inv hx.le
      exact ⟨by linarith, by linarith⟩
    have habs2 : |α * x / m - 1| ≤ (2 * α / μ) * x + 1 := by
      rw [abs_le]
      have h1 : 0 ≤ α * x / m := by positivity
      have h2 : 0 ≤ (2 * α / μ) * x := by positivity
      have h3 : α * x / m ≤ (2 * α / μ) * x := by
        rw [div_eq_mul_inv]
        have hxm : m⁻¹ * x ≤ (2 / μ) * x := mul_le_mul_of_nonneg_right hm_inv hx.le
        calc α * x * m⁻¹ = α * (m⁻¹ * x) := by ring
          _ ≤ α * ((2 / μ) * x) := mul_le_mul_of_nonneg_left hxm hα_pos.le
          _ = (2 * α / μ) * x := by ring
      exact ⟨by linarith, by linarith⟩
    have hresp_abs : |bayesResponsibility α β x| ≤ 1 := by
      have hb := bayesResponsibility_mem_Ioo hα_pos β x
      rw [abs_of_pos hb.1]
      exact hb.2.le
    have hterm1 : |Real.exp (-x / m) / m ^ 2 * (x / m - 1)| ≤
        (4 / μ ^ 2) * ((2 / μ) * x + 1) * Real.exp (-(r0 * x)) := by
      rw [abs_mul, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos (sq_pos_of_pos hm_pos)]
      have hdiv : Real.exp (-x / m) / m ^ 2 ≤ Real.exp (-(r0 * x)) * (4 / μ ^ 2) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul hexp1 hm_sq_inv (by positivity) (by positivity)
      calc Real.exp (-x / m) / m ^ 2 * |x / m - 1|
          ≤ (Real.exp (-(r0 * x)) * (4 / μ ^ 2)) * ((2 / μ) * x + 1) :=
            mul_le_mul hdiv habs1 (abs_nonneg _) (by positivity)
        _ = (4 / μ ^ 2) * ((2 / μ) * x + 1) * Real.exp (-(r0 * x)) := by ring
    have hterm2 : |α * Real.exp (-x * α / m) / m ^ 2 * (α * x / m - 1)| ≤
        α * (4 / μ ^ 2) * ((2 * α / μ) * x + 1) * Real.exp (-(r0 * x)) := by
      rw [abs_mul, abs_div, abs_mul, abs_of_pos hα_pos, abs_of_pos (Real.exp_pos _),
        abs_of_pos (sq_pos_of_pos hm_pos)]
      have hdiv : α * Real.exp (-x * α / m) / m ^ 2 ≤
          α * (Real.exp (-(r0 * x)) * (4 / μ ^ 2)) := by
        rw [div_eq_mul_inv, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hexp2 hm_sq_inv (by positivity) (by positivity)) hα_pos.le
      calc α * Real.exp (-x * α / m) / m ^ 2 * |α * x / m - 1|
          ≤ (α * (Real.exp (-(r0 * x)) * (4 / μ ^ 2))) * ((2 * α / μ) * x + 1) :=
            mul_le_mul hdiv habs2 (abs_nonneg _) (by positivity)
        _ = α * (4 / μ ^ 2) * ((2 * α / μ) * x + 1) * Real.exp (-(r0 * x)) := by ring
    rw [Real.norm_eq_abs]
    dsimp only [F', bound, C]
    have hsum_abs : |Real.exp (-x / m) / m ^ 2 * (x / m - 1) +
        α * Real.exp (-x * α / m) / m ^ 2 * (α * x / m - 1)| ≤
        ((4 / μ ^ 2) * ((2 / μ) * x + 1) + α * (4 / μ ^ 2) * ((2 * α / μ) * x + 1)) *
          Real.exp (-(r0 * x)) := by
      linarith [abs_add_le (Real.exp (-x / m) / m ^ 2 * (x / m - 1))
        (α * Real.exp (-x * α / m) / m ^ 2 * (α * x / m - 1))]
    have hmul_r : |x * (Real.exp (-x / m) / m ^ 2 * (x / m - 1) +
        α * Real.exp (-x * α / m) / m ^ 2 * (α * x / m - 1)) * bayesResponsibility α β x| ≤
        x * (((4 / μ ^ 2) * ((2 / μ) * x + 1) + α * (4 / μ ^ 2) * ((2 * α / μ) * x + 1)) *
          Real.exp (-(r0 * x))) := by
      rw [abs_mul, abs_mul, abs_of_pos hx]
      calc x * |Real.exp (-x / m) / m ^ 2 * (x / m - 1) +
            α * Real.exp (-x * α / m) / m ^ 2 * (α * x / m - 1)| * |bayesResponsibility α β x|
          ≤ (x * (((4 / μ ^ 2) * ((2 / μ) * x + 1) + α * (4 / μ ^ 2) * ((2 * α / μ) * x + 1)) *
            Real.exp (-(r0 * x)))) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsum_abs hx.le) hresp_abs
              (abs_nonneg _) (by positivity)
        _ = x * (((4 / μ ^ 2) * ((2 / μ) * x + 1) + α * (4 / μ ^ 2) * ((2 * α / μ) * x + 1)) *
            Real.exp (-(r0 * x))) := mul_one _
    have h_expand : x * (((4 / μ ^ 2) * ((2 / μ) * x + 1) +
        α * (4 / μ ^ 2) * ((2 * α / μ) * x + 1)) * Real.exp (-(r0 * x))) =
        ((4 / μ ^ 2) * ((2 / μ) + α * (2 * α / μ))) * (x ^ 2 * Real.exp (-(r0 * x))) +
          ((4 / μ ^ 2) * (1 + α)) * (x * Real.exp (-(r0 * x))) := by ring
    have hA : 0 ≤ (4 / μ ^ 2) * ((2 / μ) + α * (2 * α / μ)) := by positivity
    have hB : 0 ≤ (4 / μ ^ 2) * (1 + α) := by positivity
    have hU : 0 ≤ x ^ 2 * Real.exp (-(r0 * x)) := by positivity
    have hV : 0 ≤ x * Real.exp (-(r0 * x)) := by positivity
    calc |x * (Real.exp (-x / m) / m ^ 2 * (x / m - 1) +
            α * Real.exp (-x * α / m) / m ^ 2 * (α * x / m - 1)) * bayesResponsibility α β x|
        ≤ ((4 / μ ^ 2) * ((2 / μ) + α * (2 * α / μ))) * (x ^ 2 * Real.exp (-(r0 * x))) +
            ((4 / μ ^ 2) * (1 + α)) * (x * Real.exp (-(r0 * x))) :=
          h_expand ▸ hmul_r
      _ ≤ ((4 / μ ^ 2) * ((2 / μ) + α * (2 * α / μ)) + (4 / μ ^ 2) * (1 + α)) *
            (x ^ 2 * Real.exp (-(r0 * x)) + x * Real.exp (-(r0 * x))) := by nlinarith
  have h_bound_int : Integrable bound (volume.restrict (Set.Ioi 0)) := by
    have h2 : IntegrableOn (fun x : ℝ ↦ x ^ 2 * Real.exp (-(r0 * x))) (Set.Ioi 0) volume :=
      integrableOn_exp_neg_mul_pow hr0 2
    have h1 : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-(r0 * x))) (Set.Ioi 0) volume := by
      simpa only [pow_one] using integrableOn_exp_neg_mul_pow hr0 1
    exact (h2.add h1).const_mul C
  have h_diff : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), ∀ m ∈ Set.Ioo (μ / 2) (2 * μ),
      HasDerivAt (fun t ↦ F t x) (F' m x) m := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x _ m hm ↦ ?_
    have hm_ne : m ≠ 0 := by linarith [hm.1]
    have hd1 : HasDerivAt (fun t ↦ Real.exp (-x / t) / t)
        (Real.exp (-x / m) / m ^ 2 * (x / m - 1)) m := by
      simpa only [mul_one, one_mul] using (hasDerivAt_exp_div_param (c := 1) (x := x) hm_ne)
    have hd2 : HasDerivAt (fun t ↦ α * (Real.exp (-x * α / t) / t))
        (α * (Real.exp (-x * α / m) / m ^ 2 * (α * x / m - 1))) m :=
      (hasDerivAt_exp_div_param (c := α) (x := x) hm_ne).const_mul α
    have hdsum := ((hd1.add hd2).const_mul x).mul_const (bayesResponsibility α β x)
    have hdsum' := HasDerivAt.congr_of_eventuallyEq (f₁ := fun t ↦ F t x) hdsum
      (Filter.Eventually.of_forall fun t ↦ by dsimp only [F, Pi.add_apply]; ring)
    refine hdsum'.congr_deriv ?_
    dsimp only [F']
    ring
  have h_int_deriv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hF_meas hF_int hF'_meas h_bound h_bound_int h_diff
  have h_total : HasDerivAt
      (fun m ↦ ((α + 1) / 2) * m - ((α - 1) / 2) * ∫ x in Set.Ioi (0 : ℝ), F m x)
      (popEMDeriv2 α β μ) μ := by
    have hlin : HasDerivAt (fun m : ℝ ↦ ((α + 1) / 2) * m) ((α + 1) / 2) μ := by
      simpa using (hasDerivAt_id μ).const_mul ((α + 1) / 2)
    have hsub := hlin.sub (h_int_deriv.2.const_mul ((α - 1) / 2))
    refine hsub.congr_deriv ?_
    rw [popEMDeriv2_def]
  exact h_total.congr_of_eventuallyEq h_eq

private def stdDerivKernel (r x : ℝ) : ℝ :=
  x * (r ^ 2 * Real.exp (-(r * x))) * (r * x - 1)

private lemma integrableOn_stdDerivKernel {r : ℝ} (hr : 0 < r) :
    IntegrableOn (stdDerivKernel r) (Set.Ioi 0) volume := by
  have h2 : IntegrableOn (fun x : ℝ ↦ r ^ 3 * (x ^ 2 * Real.exp (-(r * x))))
      (Set.Ioi 0) volume :=
    (integrableOn_exp_neg_mul_pow hr 2).const_mul (r ^ 3)
  have h1' : IntegrableOn (fun x : ℝ ↦ r ^ 2 * (x ^ 1 * Real.exp (-(r * x))))
      (Set.Ioi 0) volume :=
    (integrableOn_exp_neg_mul_pow hr 1).const_mul (r ^ 2)
  have h1 : IntegrableOn (fun x : ℝ ↦ r ^ 2 * (x * Real.exp (-(r * x))))
      (Set.Ioi 0) volume := by
    simpa only [pow_one] using h1'
  refine (h2.sub h1).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only [stdDerivKernel, Pi.sub_apply]
  ring

private lemma integral_Ioi_stdDerivKernel {r : ℝ} (hr : 0 < r) :
    ∫ x in Set.Ioi (0 : ℝ), stdDerivKernel r x = 1 := by
  have h2 : IntegrableOn (fun x : ℝ ↦ r ^ 3 * (x ^ 2 * Real.exp (-(r * x))))
      (Set.Ioi 0) volume :=
    (integrableOn_exp_neg_mul_pow hr 2).const_mul (r ^ 3)
  have h1' : IntegrableOn (fun x : ℝ ↦ r ^ 2 * (x ^ 1 * Real.exp (-(r * x))))
      (Set.Ioi 0) volume :=
    (integrableOn_exp_neg_mul_pow hr 1).const_mul (r ^ 2)
  have h1 : IntegrableOn (fun x : ℝ ↦ r ^ 2 * (x * Real.exp (-(r * x))))
      (Set.Ioi 0) volume := by
    simpa only [pow_one] using h1'
  have hcongr : ∫ x in Set.Ioi (0 : ℝ), stdDerivKernel r x =
      ∫ x in Set.Ioi (0 : ℝ),
        (r ^ 3 * (x ^ 2 * Real.exp (-(r * x))) - r ^ 2 * (x * Real.exp (-(r * x)))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    dsimp only [stdDerivKernel]
    ring
  rw [hcongr, integral_sub h2 h1, integral_const_mul, integral_const_mul]
  have hint2 : ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-(r * x)) = 2 / r ^ 3 := by
    have h := TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr (fun x : ℝ ↦ x ^ 2)
    rw [TauCeti.Probability.integral_sq_expMeasure hr] at h
    have hrew : ∫ x in Set.Ioi (0 : ℝ), (r * Real.exp (-(r * x))) • x ^ 2 =
        r * ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-(r * x)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      simp only [smul_eq_mul]
      ring
    rw [hrew] at h
    have hr_ne : r ≠ 0 := hr.ne'
    calc ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-(r * x))
        = r⁻¹ * (r * ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-(r * x))) :=
          (inv_mul_cancel_left₀ hr_ne _).symm
      _ = r⁻¹ * (2 / r ^ 2) := by rw [← h]
      _ = 2 / r ^ 3 := by field_simp [hr_ne]
  have hint1 : ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-(r * x)) = 1 / r ^ 2 := by
    have h := TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr (fun x : ℝ ↦ x)
    rw [TauCeti.Probability.integral_id_expMeasure hr] at h
    have hrew : ∫ x in Set.Ioi (0 : ℝ), (r * Real.exp (-(r * x))) • x =
        r * ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-(r * x)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      simp only [smul_eq_mul]
      ring
    rw [hrew] at h
    have hr_ne : r ≠ 0 := hr.ne'
    calc ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-(r * x))
        = r⁻¹ * (r * ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-(r * x))) :=
          (inv_mul_cancel_left₀ hr_ne _).symm
      _ = r⁻¹ * r⁻¹ := by rw [← h]
      _ = 1 / r ^ 2 := by field_simp [hr_ne]
  rw [hint2, hint1]
  field_simp [hr.ne']
  ring

private lemma integral_Ioc_stdDerivKernel {r : ℝ} (hr : 0 < r) :
    ∫ x in Set.Ioc 0 r⁻¹, stdDerivKernel r x = 1 - 3 / Real.exp 1 := by
  rw [← intervalIntegral.integral_of_le (inv_nonneg.mpr hr.le)]
  let H : ℝ → ℝ := fun x ↦ (-r ^ 2 * x ^ 2 - r * x - 1) * Real.exp (-(r * x))
  have hH_deriv : ∀ x ∈ Set.uIcc 0 r⁻¹, HasDerivAt H (stdDerivKernel r x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ -r ^ 2 * t ^ 2 - r * t - 1) (-2 * r ^ 2 * x - r) x := by
      have hp : HasDerivAt (fun t : ℝ ↦ -r ^ 2 * t ^ 2) (-r ^ 2 * (2 * x)) x := by
        simpa using (hasDerivAt_pow 2 x).const_mul (-r ^ 2)
      have hl : HasDerivAt (fun t : ℝ ↦ r * t) (r * 1) x := (hasDerivAt_id x).const_mul r
      simpa [mul_assoc, mul_comm, mul_left_comm] using (hp.sub hl).sub_const 1
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(r * t)))
        (Real.exp (-(r * x)) * (-r)) x := by
      have hl : HasDerivAt (fun t : ℝ ↦ -(r * t)) (-r) x := by
        simpa using (((hasDerivAt_id x).const_mul r).neg).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ by simp)
      exact Real.hasDerivAt_exp _ |>.comp x hl
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [stdDerivKernel]
    ring
  have hH_int : IntervalIntegrable (stdDerivKernel r) volume 0 r⁻¹ :=
    (_root_.intervalIntegrable_iff_integrableOn_Ioc_of_le (inv_nonneg.mpr hr.le)).mpr
      ((integrableOn_stdDerivKernel hr).mono_set Set.Ioc_subset_Ioi_self)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv hH_int]
  dsimp only [H]
  have hr_ne : r ≠ 0 := hr.ne'
  have h_top : (-r ^ 2 * (r⁻¹) ^ 2 - r * r⁻¹ - 1) * Real.exp (-(r * r⁻¹)) = -3 / Real.exp 1 := by
    have h1 : -r ^ 2 * (r⁻¹) ^ 2 - r * r⁻¹ - 1 = -3 := by
      field_simp [hr_ne]
      ring
    have h2 : -(r * r⁻¹) = -1 := by field_simp [hr_ne]
    rw [h1, h2, Real.exp_neg]
    ring
  have h_bot : (-r ^ 2 * 0 ^ 2 - r * 0 - 1) * Real.exp (-(r * 0)) = -1 := by simp
  rw [h_top, h_bot]
  ring

private lemma integral_Ioi_stdDerivKernel_mul_bounds {α β r : ℝ} (hα : 1 < α) (hβ : 0 < β)
    (hr : 0 < r) :
    (1 + α)⁻¹ + (α / (1 + α)) * (1 - 3 / Real.exp 1) ≤
        ∫ x in Set.Ioi (0 : ℝ), stdDerivKernel r x * bayesResponsibility α β x ∧
      ∫ x in Set.Ioi (0 : ℝ), stdDerivKernel r x * bayesResponsibility α β x ≤
        1 - (α / (1 + α)) * (1 - 3 / Real.exp 1) := by
  have hα_pos : 0 < α := by linarith
  have h1α_pos : 0 < 1 + α := by linarith
  have hsplit_set : Set.Ioi (0 : ℝ) = Set.Ioc 0 r⁻¹ ∪ Set.Ioi r⁻¹ :=
    (Set.Ioc_union_Ioi_eq_Ioi (inv_nonneg.mpr hr.le)).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) r⁻¹) (Set.Ioi r⁻¹) := Set.Ioc_disjoint_Ioi_same
  have hint_all : IntegrableOn (fun x ↦ stdDerivKernel r x * bayesResponsibility α β x)
      (Set.Ioi 0) volume := by
    have hmeas : Measurable (fun x : ℝ ↦ stdDerivKernel r x * bayesResponsibility α β x) := by
      unfold stdDerivKernel
      have hm1 : Measurable (fun x : ℝ ↦ x * (r ^ 2 * Real.exp (-(r * x))) * (r * x - 1)) :=
        ((measurable_id.mul (measurable_const.mul (Real.measurable_exp.comp
          ((measurable_const.mul measurable_id).neg)))).mul
          ((measurable_const.mul measurable_id).sub measurable_const))
      have hm2 : Measurable (fun x : ℝ ↦ bayesResponsibility α β x) :=
        Measurable.inv (measurable_const.add (measurable_const.mul (Real.measurable_exp.comp
          ((measurable_const.mul measurable_id).div_const β))))
      exact hm1.mul hm2
    refine (integrableOn_stdDerivKernel hr).norm.mono' hmeas.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    have hb := bayesResponsibility_bounds hα hβ hx.le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (le_trans (by positivity) hb.1)]
    exact mul_le_of_le_one_right (abs_nonneg _) hb.2
  have hint_std_Ioc : IntegrableOn (stdDerivKernel r) (Set.Ioc 0 r⁻¹) volume :=
    (integrableOn_stdDerivKernel hr).mono_set Set.Ioc_subset_Ioi_self
  have hint_std_Ioi : IntegrableOn (stdDerivKernel r) (Set.Ioi r⁻¹) volume :=
    (integrableOn_stdDerivKernel hr).mono_set (Set.Ioi_subset_Ioi (inv_nonneg.mpr hr.le))
  have hint_prod_Ioc : IntegrableOn (fun x ↦ stdDerivKernel r x * bayesResponsibility α β x)
      (Set.Ioc 0 r⁻¹) volume :=
    hint_all.mono_set Set.Ioc_subset_Ioi_self
  have hint_prod_Ioi : IntegrableOn (fun x ↦ stdDerivKernel r x * bayesResponsibility α β x)
      (Set.Ioi r⁻¹) volume :=
    hint_all.mono_set (Set.Ioi_subset_Ioi (inv_nonneg.mpr hr.le))
  have h_decomp_prod :
      ∫ x in Set.Ioi (0 : ℝ), stdDerivKernel r x * bayesResponsibility α β x =
        (∫ x in Set.Ioc 0 r⁻¹, stdDerivKernel r x * bayesResponsibility α β x) +
          (∫ x in Set.Ioi r⁻¹, stdDerivKernel r x * bayesResponsibility α β x) := by
    rw [hsplit_set, setIntegral_union hdisj measurableSet_Ioi hint_prod_Ioc hint_prod_Ioi]
  have h_decomp_std :
      ∫ x in Set.Ioi (0 : ℝ), stdDerivKernel r x =
        (∫ x in Set.Ioc 0 r⁻¹, stdDerivKernel r x) +
          (∫ x in Set.Ioi r⁻¹, stdDerivKernel r x) := by
    rw [hsplit_set, setIntegral_union hdisj measurableSet_Ioi hint_std_Ioc hint_std_Ioi]
  have h_Ioc_bounds :
      (∫ x in Set.Ioc 0 r⁻¹, stdDerivKernel r x) ≤
        (∫ x in Set.Ioc 0 r⁻¹, stdDerivKernel r x * bayesResponsibility α β x) ∧
      (∫ x in Set.Ioc 0 r⁻¹, stdDerivKernel r x * bayesResponsibility α β x) ≤
        (1 + α)⁻¹ * (∫ x in Set.Ioc 0 r⁻¹, stdDerivKernel r x) := by
    constructor
    · refine setIntegral_mono_on hint_std_Ioc hint_prod_Ioc measurableSet_Ioc fun x hx ↦ ?_
      have hb := bayesResponsibility_bounds hα hβ hx.1.le
      have hnonpos : stdDerivKernel r x ≤ 0 := by
        unfold stdDerivKernel
        have hrx : r * x - 1 ≤ 0 := by
          have : r * x ≤ 1 := by
            calc r * x ≤ r * r⁻¹ := mul_le_mul_of_nonneg_left hx.2 hr.le
              _ = 1 := mul_inv_cancel₀ hr.ne'
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg hx.1.le (mul_nonneg (sq_nonneg r) (Real.exp_pos _).le)) hrx
      nlinarith [hb.2]
    · rw [← integral_const_mul]
      refine setIntegral_mono_on hint_prod_Ioc (hint_std_Ioc.const_mul _) measurableSet_Ioc
        fun x hx ↦ ?_
      have hb := bayesResponsibility_bounds hα hβ hx.1.le
      have hnonpos : stdDerivKernel r x ≤ 0 := by
        unfold stdDerivKernel
        have hrx : r * x - 1 ≤ 0 := by
          have : r * x ≤ 1 := by
            calc r * x ≤ r * r⁻¹ := mul_le_mul_of_nonneg_left hx.2 hr.le
              _ = 1 := mul_inv_cancel₀ hr.ne'
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg hx.1.le (mul_nonneg (sq_nonneg r) (Real.exp_pos _).le)) hrx
      nlinarith [hb.1]
  have h_Ioi_bounds :
      (1 + α)⁻¹ * (∫ x in Set.Ioi r⁻¹, stdDerivKernel r x) ≤
        (∫ x in Set.Ioi r⁻¹, stdDerivKernel r x * bayesResponsibility α β x) ∧
      (∫ x in Set.Ioi r⁻¹, stdDerivKernel r x * bayesResponsibility α β x) ≤
        (∫ x in Set.Ioi r⁻¹, stdDerivKernel r x) := by
    constructor
    · rw [← integral_const_mul]
      refine setIntegral_mono_on (hint_std_Ioi.const_mul _) hint_prod_Ioi measurableSet_Ioi
        fun x (hx : r⁻¹ < x) ↦ ?_
      have hx_pos : 0 < x := lt_trans (inv_pos.mpr hr) hx
      have hb := bayesResponsibility_bounds hα hβ hx_pos.le
      have hnonneg : 0 ≤ stdDerivKernel r x := by
        unfold stdDerivKernel
        have hrx : 0 ≤ r * x - 1 := by
          have : 1 ≤ r * x := by
            calc 1 = r * r⁻¹ := (mul_inv_cancel₀ hr.ne').symm
              _ ≤ r * x := mul_le_mul_of_nonneg_left hx.le hr.le
          linarith
        exact mul_nonneg (mul_nonneg hx_pos.le (mul_nonneg (sq_nonneg r) (Real.exp_pos _).le)) hrx
      nlinarith [hb.1]
    · refine setIntegral_mono_on hint_prod_Ioi hint_std_Ioi measurableSet_Ioi
        fun x (hx : r⁻¹ < x) ↦ ?_
      have hx_pos : 0 < x := lt_trans (inv_pos.mpr hr) hx
      have hb := bayesResponsibility_bounds hα hβ hx_pos.le
      have hnonneg : 0 ≤ stdDerivKernel r x := by
        unfold stdDerivKernel
        have hrx : 0 ≤ r * x - 1 := by
          have : 1 ≤ r * x := by
            calc 1 = r * r⁻¹ := (mul_inv_cancel₀ hr.ne').symm
              _ ≤ r * x := mul_le_mul_of_nonneg_left hx.le hr.le
          linarith
        exact mul_nonneg (mul_nonneg hx_pos.le (mul_nonneg (sq_nonneg r) (Real.exp_pos _).le)) hrx
      nlinarith [hb.2]
  have hall_val : ∫ x in Set.Ioi (0 : ℝ), stdDerivKernel r x = 1 :=
    integral_Ioi_stdDerivKernel hr
  have hioc_val : ∫ x in Set.Ioc 0 r⁻¹, stdDerivKernel r x = 1 - 3 / Real.exp 1 :=
    integral_Ioc_stdDerivKernel hr
  have h1_sub : 1 - (1 + α)⁻¹ = α / (1 + α) := by
    field_simp [h1α_pos.ne']
    ring
  constructor
  · rw [h_decomp_prod]
    have h1 : (∫ x in Set.Ioc 0 r⁻¹, stdDerivKernel r x) +
        (1 + α)⁻¹ * (∫ x in Set.Ioi r⁻¹, stdDerivKernel r x) =
        (1 + α)⁻¹ + (α / (1 + α)) * (1 - 3 / Real.exp 1) := by
      have hioi : ∫ x in Set.Ioi r⁻¹, stdDerivKernel r x = 1 - (1 - 3 / Real.exp 1) := by
        linarith [h_decomp_std, hall_val, hioc_val]
      rw [hioc_val, hioi]
      have : (1 - 3 / Real.exp 1) + (1 + α)⁻¹ * (1 - (1 - 3 / Real.exp 1)) =
          (1 + α)⁻¹ + (1 - (1 + α)⁻¹) * (1 - 3 / Real.exp 1) := by ring
      rw [this, h1_sub]
    linarith [h_Ioc_bounds.1, h_Ioi_bounds.1]
  · rw [h_decomp_prod]
    have h2 : (1 + α)⁻¹ * (∫ x in Set.Ioc 0 r⁻¹, stdDerivKernel r x) +
        (∫ x in Set.Ioi r⁻¹, stdDerivKernel r x) =
        1 - (α / (1 + α)) * (1 - 3 / Real.exp 1) := by
      have hioi : ∫ x in Set.Ioi r⁻¹, stdDerivKernel r x = 1 - (1 - 3 / Real.exp 1) := by
        linarith [h_decomp_std, hall_val, hioc_val]
      rw [hioc_val, hioi]
      have : (1 + α)⁻¹ * (1 - 3 / Real.exp 1) + (1 - (1 - 3 / Real.exp 1)) =
          1 - (1 - (1 + α)⁻¹) * (1 - 3 / Real.exp 1) := by ring
      rw [this, h1_sub]
    linarith [h_Ioc_bounds.2, h_Ioi_bounds.2]

private lemma popEMDeriv2_integral_bounds {α β μ : ℝ} (hα : 1 < α) (hβ : 0 < β) (hμ : 0 < μ) :
    1 - 3 / Real.exp 1 + α⁻¹ ≤
        ∫ x in Set.Ioi (0 : ℝ),
          x * (Real.exp (-x / μ) / μ ^ 2 * (x / μ - 1) +
            α * Real.exp (-x * α / μ) / μ ^ 2 * (α * x / μ - 1)) *
            bayesResponsibility α β x ∧
      ∫ x in Set.Ioi (0 : ℝ),
        x * (Real.exp (-x / μ) / μ ^ 2 * (x / μ - 1) +
          α * Real.exp (-x * α / μ) / μ ^ 2 * (α * x / μ - 1)) *
          bayesResponsibility α β x ≤
        3 / Real.exp 1 + α⁻¹ := by
  have hα_pos : 0 < α := by linarith
  have h1α_pos : 0 < 1 + α := by linarith
  let r₁ : ℝ := μ⁻¹
  let r₂ : ℝ := α * μ⁻¹
  have hr₁ : 0 < r₁ := inv_pos.mpr hμ
  have hr₂ : 0 < r₂ := mul_pos hα_pos hr₁
  have hint_prod (r : ℝ) (hr : 0 < r) :
      IntegrableOn (fun x ↦ stdDerivKernel r x * bayesResponsibility α β x)
        (Set.Ioi 0) volume := by
    have hmeas : Measurable (fun x : ℝ ↦ stdDerivKernel r x * bayesResponsibility α β x) := by
      unfold stdDerivKernel
      have hm1 : Measurable (fun x : ℝ ↦ x * (r ^ 2 * Real.exp (-(r * x))) * (r * x - 1)) :=
        ((measurable_id.mul (measurable_const.mul (Real.measurable_exp.comp
          ((measurable_const.mul measurable_id).neg)))).mul
          ((measurable_const.mul measurable_id).sub measurable_const))
      have hm2 : Measurable (fun x : ℝ ↦ bayesResponsibility α β x) :=
        Measurable.inv (measurable_const.add (measurable_const.mul (Real.measurable_exp.comp
          ((measurable_const.mul measurable_id).div_const β))))
      exact hm1.mul hm2
    refine (integrableOn_stdDerivKernel hr).norm.mono' hmeas.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    have hb := bayesResponsibility_bounds hα hβ hx.le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (le_trans (by positivity) hb.1)]
    exact mul_le_of_le_one_right (abs_nonneg _) hb.2
  have hsplit_int :
      ∫ x in Set.Ioi (0 : ℝ),
        x * (Real.exp (-x / μ) / μ ^ 2 * (x / μ - 1) +
          α * Real.exp (-x * α / μ) / μ ^ 2 * (α * x / μ - 1)) *
          bayesResponsibility α β x =
        (∫ x in Set.Ioi (0 : ℝ), stdDerivKernel r₁ x * bayesResponsibility α β x) +
          α⁻¹ * ∫ x in Set.Ioi (0 : ℝ), stdDerivKernel r₂ x * bayesResponsibility α β x := by
    rw [← integral_const_mul, ← integral_add (hint_prod r₁ hr₁) ((hint_prod r₂ hr₂).const_mul α⁻¹)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    dsimp only [stdDerivKernel, r₁, r₂]
    have he1 : -(μ⁻¹ * x) = -x / μ := by ring
    have he2 : -(α * μ⁻¹ * x) = -x * α / μ := by ring
    rw [he1, he2]
    field_simp [hα_pos.ne', hμ.ne']
  have hb1 := integral_Ioi_stdDerivKernel_mul_bounds hα hβ hr₁
  have hb2 := integral_Ioi_stdDerivKernel_mul_bounds hα hβ hr₂
  have h_id_lo :
      ((1 + α)⁻¹ + (α / (1 + α)) * (1 - 3 / Real.exp 1)) +
        α⁻¹ * ((1 + α)⁻¹ + (α / (1 + α)) * (1 - 3 / Real.exp 1)) =
      1 - 3 / Real.exp 1 + α⁻¹ := by
    field_simp [hα_pos.ne', h1α_pos.ne']
    ring
  have h_id_hi :
      (1 - (α / (1 + α)) * (1 - 3 / Real.exp 1)) +
        α⁻¹ * (1 - (α / (1 + α)) * (1 - 3 / Real.exp 1)) =
      3 / Real.exp 1 + α⁻¹ := by
    field_simp [hα_pos.ne', h1α_pos.ne']
    ring
  rw [hsplit_int]
  constructor
  · have hmul : α⁻¹ * ((1 + α)⁻¹ + (α / (1 + α)) * (1 - 3 / Real.exp 1)) ≤
        α⁻¹ * ∫ x in Set.Ioi (0 : ℝ), stdDerivKernel r₂ x * bayesResponsibility α β x :=
      mul_le_mul_of_nonneg_left hb2.1 (inv_nonneg.mpr hα_pos.le)
    linarith [hb1.1]
  · have hmul : α⁻¹ * ∫ x in Set.Ioi (0 : ℝ), stdDerivKernel r₂ x * bayesResponsibility α β x ≤
        α⁻¹ * (1 - (α / (1 + α)) * (1 - 3 / Real.exp 1)) :=
      mul_le_mul_of_nonneg_left hb2.2 (inv_nonneg.mpr hα_pos.le)
    linarith [hb1.2]

/-- **Lemma (`lem:partial_deriv`)**: For all $\alpha > 1$, $\beta > 0$, and $\mu > 0$,
$$\frac{\partial f(\beta, \mu)}{\partial \mu} \ge \kappa_\alpha
= \frac{\alpha + 1}{2} - \frac{\alpha - 1}{2}\left(\frac{3}{e} + \frac{1}{\alpha}\right).$$ -/
theorem lem_partial_deriv {α β μ : ℝ} (hα : 1 < α) (hβ : 0 < β) (hμ : 0 < μ) :
    kappaAlpha α ≤ popEMDeriv2 α β μ := by
  rw [kappaAlpha_def, popEMDeriv2_def]
  have hb := (popEMDeriv2_integral_bounds hα hβ hμ).2
  nlinarith

/-- Upper bound on the partial derivative $\frac{\partial f(\beta, \mu)}{\partial \mu}$ for
$\alpha > 1$, $\beta > 0$, and $\mu > 0$. -/
theorem popEMDeriv2_le {α β μ : ℝ} (hα : 1 < α) (hβ : 0 < β) (hμ : 0 < μ) :
    popEMDeriv2 α β μ ≤ (α + 1) / 2 + (α ^ 2 - 1) / (2 * α) * (3 / Real.exp 1 - 1) := by
  have hα_pos : 0 < α := by linarith
  have he_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have h3e_pos : 0 < 3 / Real.exp 1 - 1 := by
    rw [sub_pos, one_lt_div (Real.exp_pos 1)]
    exact he_lt
  rw [popEMDeriv2_def]
  have hb := (popEMDeriv2_integral_bounds hα hβ hμ).1
  have hstep1 : (α + 1) / 2 - ((α - 1) / 2) *
      (∫ x in Set.Ioi (0 : ℝ),
        x * (Real.exp (-x / μ) / μ ^ 2 * (x / μ - 1) +
          α * Real.exp (-x * α / μ) / μ ^ 2 * (α * x / μ - 1)) *
          bayesResponsibility α β x) ≤
      (α + 1) / 2 - ((α - 1) / 2) * (1 - 3 / Real.exp 1 + α⁻¹) := by
    nlinarith
  have hstep2 : (α + 1) / 2 - ((α - 1) / 2) * (1 - 3 / Real.exp 1 + α⁻¹) ≤
      (α + 1) / 2 + (α ^ 2 - 1) / (2 * α) * (3 / Real.exp 1 - 1) := by
    have hid : ((α + 1) / 2 + (α ^ 2 - 1) / (2 * α) * (3 / Real.exp 1 - 1)) -
        ((α + 1) / 2 - ((α - 1) / 2) * (1 - 3 / Real.exp 1 + α⁻¹)) =
        ((α - 1) / (2 * α)) * (3 / Real.exp 1) := by
      field_simp [hα_pos.ne']
      ring
    have hnonneg : 0 ≤ ((α - 1) / (2 * α)) * (3 / Real.exp 1) := by
      have : 0 ≤ (α - 1) / (2 * α) := div_nonneg (by linarith) (by positivity)
      exact mul_nonneg this (by positivity)
    linarith
  exact le_trans hstep1 hstep2

/-! ### Admissibility Interval `(1, alphaMax)` for Contraction Parameter `kappaAlpha` -/

private lemma exp_one_sub_bounds :
    (0.2817181714 : ℝ) < 3 - Real.exp 1 ∧ 3 - Real.exp 1 < (0.2817181717 : ℝ) := by
  constructor <;> linarith [Real.exp_one_gt_d9, Real.exp_one_lt_d9]

/-- Numerical lower bound $\alpha_{\max} > 11$. -/
theorem eleven_lt_alphaMax : (11 : ℝ) < alphaMax := by
  have he := exp_one_sub_bounds
  have hden_pos : 0 < 2 * (3 - Real.exp 1) := by linarith [he.1]
  rw [alphaMax_def, lt_div_iff₀ hden_pos]
  have h_lhs_lt : (11 : ℝ) * (2 * (3 - Real.exp 1)) - 3 < 3.2 := by linarith [he.2]
  have h_disc_gt : (3.2 : ℝ) ^ 2 < 9 + 4 * (3 - Real.exp 1) * Real.exp 1 := by
    nlinarith [he.1, Real.exp_one_gt_d9]
  have h_sqrt : (11 : ℝ) * (2 * (3 - Real.exp 1)) - 3 <
      Real.sqrt (9 + 4 * (3 - Real.exp 1) * Real.exp 1) := by
    refine lt_of_lt_of_le h_lhs_lt ?_
    exact (Real.lt_sqrt_of_sq_lt h_disc_gt).le
  linarith

/-- Numerical upper bound $\alpha_{\max} < 12$. -/
theorem alphaMax_lt_twelve : alphaMax < (12 : ℝ) := by
  have he := exp_one_sub_bounds
  have hden_pos : 0 < 2 * (3 - Real.exp 1) := by linarith [he.1]
  rw [alphaMax_def, div_lt_iff₀ hden_pos]
  have h_rhs_gt : (3.76 : ℝ) < 12 * (2 * (3 - Real.exp 1)) - 3 := by linarith [he.1]
  have h_disc_lt : 9 + 4 * (3 - Real.exp 1) * Real.exp 1 < (3.76 : ℝ) ^ 2 := by
    nlinarith [he.2, Real.exp_one_lt_d9]
  have h_sqrt : Real.sqrt (9 + 4 * (3 - Real.exp 1) * Real.exp 1) <
      12 * (2 * (3 - Real.exp 1)) - 3 := by
    refine lt_trans ((Real.sqrt_lt' (by positivity)).mpr h_disc_lt) h_rhs_gt
  linarith

/-- For every $\alpha \in (1, \alpha_{\max})$, the contraction parameter $\kappa_\alpha$ is
strictly positive. -/
theorem kappaAlpha_pos_of_mem_Ioo {α : ℝ} (hα : 1 < α) (hα_max : α < alphaMax) :
    0 < kappaAlpha α := by
  have hα_pos : 0 < α := by linarith
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have h3e_pos : 0 < 3 - Real.exp 1 := by linarith [Real.exp_one_lt_d9]
  let D : ℝ := 9 + 4 * (3 - Real.exp 1) * Real.exp 1
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have h_upper : 2 * (3 - Real.exp 1) * α - 3 < Real.sqrt D := by
    rw [alphaMax_def, lt_div_iff₀ (by positivity)] at hα_max
    dsimp only [D]
    linarith
  have h_lower : -(Real.sqrt D) < 2 * (3 - Real.exp 1) * α - 3 := by
    have hsqrt_gt : 3 < Real.sqrt D := by
      refine Real.lt_sqrt_of_sq_lt ?_
      dsimp only [D]
      nlinarith
    have : 0 < 2 * (3 - Real.exp 1) * α := by positivity
    linarith
  have h_sq_lt : (2 * (3 - Real.exp 1) * α - 3) ^ 2 < D := by
    have habs : |2 * (3 - Real.exp 1) * α - 3| < Real.sqrt D := abs_lt.mpr ⟨h_lower, h_upper⟩
    have hsq : |2 * (3 - Real.exp 1) * α - 3| ^ 2 < (Real.sqrt D) ^ 2 :=
      pow_lt_pow_left₀ habs (abs_nonneg _) two_ne_zero
    rwa [sq_abs, Real.sq_sqrt hD_pos.le] at hsq
  have h_quad_pos : 0 < -(3 - Real.exp 1) * α ^ 2 + 3 * α + Real.exp 1 := by
    have h_factor : 4 * (3 - Real.exp 1) * (-(3 - Real.exp 1) * α ^ 2 + 3 * α + Real.exp 1) =
        D - (2 * (3 - Real.exp 1) * α - 3) ^ 2 := by
      dsimp only [D]
      ring
    nlinarith
  rw [kappaAlpha_def]
  have h_num : (α + 1) / 2 - (α - 1) / 2 * (3 / Real.exp 1 + α⁻¹) =
      (-(3 - Real.exp 1) * α ^ 2 + 3 * α + Real.exp 1) / (2 * Real.exp 1 * α) := by
    field_simp [he_pos.ne', hα_pos.ne']
    ring
  rw [h_num]
  exact div_pos h_quad_pos (by positivity)

/-- For every $\alpha > 1$, the contraction parameter satisfies $\kappa_\alpha < 1$. -/
theorem kappaAlpha_lt_one {α : ℝ} (hα : 1 < α) : kappaAlpha α < 1 := by
  have hα_pos : 0 < α := by linarith
  have he_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have h3e_pos : 0 < 3 / Real.exp 1 - 1 := by
    rw [sub_pos, one_lt_div (Real.exp_pos 1)]
    exact he_lt
  rw [kappaAlpha_def, ← sub_pos]
  have h_id : 1 - ((α + 1) / 2 - (α - 1) / 2 * (3 / Real.exp 1 + α⁻¹)) =
      ((α - 1) / 2) * ((3 / Real.exp 1 - 1) + α⁻¹) := by ring
  rw [h_id]
  exact mul_pos (by linarith) (by positivity)

/-! ### Population Contraction and Convergence (`thm:pop_recursion`, `cor:pop_conv`) -/

/-- Positivity of all population EM iterates $\beta_t > 0$ when $\alpha > 1$, $\beta^* > 0$,
and $\beta_0 > 0$. -/
theorem popEMIterate_pos {α βstar β₀ : ℝ} (hα : 1 < α) (hβstar : 0 < βstar) (hβ₀ : 0 < β₀)
    (t : ℕ) :
    0 < popEMIterate α βstar β₀ t := by
  induction t with
  | zero => simpa using hβ₀
  | succ t ih =>
    rw [popEMIterate_succ]
    exact popEMOperator_pos hα ih hβstar

/-- **Theorem (`thm:pop_recursion`)**: For $\alpha > 1$, $\beta^* > 0$, $\beta_0 > 0$, and every
$t \in \mathbb{N}$, the population EM recursion satisfies
$$|\beta_{t+1} - \beta^*| \le (1 - \kappa_\alpha)|\beta_t - \beta^*|.$$ -/
theorem thm_pop_recursion {α βstar β₀ : ℝ} (hα : 1 < α) (hβstar : 0 < βstar) (hβ₀ : 0 < β₀)
    (t : ℕ) :
    |popEMIterate α βstar β₀ (t + 1) - βstar| ≤
      (1 - kappaAlpha α) * |popEMIterate α βstar β₀ t - βstar| := by
  set βt := popEMIterate α βstar β₀ t
  have hβt : 0 < βt := popEMIterate_pos hα hβstar hβ₀ t
  rw [popEMIterate_succ]
  change |popEMOperator α βt βstar - βstar| ≤ (1 - kappaAlpha α) * |βt - βstar|
  rcases lt_trichotomy βt βstar with hlt | heq | hgt
  · have h_next_lt : popEMOperator α βt βstar < βstar := by
      calc popEMOperator α βt βstar
          < popEMOperator α βstar βstar :=
            lem_f_strictMonoOn_left hα hβstar hβt hβstar hlt
        _ = βstar := lem_f_fixed_point hα hβstar
    have h_diff : ∀ m ∈ Set.Icc βt βstar,
        HasDerivAt (fun x ↦ popEMOperator α βt x) (popEMDeriv2 α βt m) m :=
      fun m hm ↦ hasDerivAt_popEMOperator_right hα hβt (lt_of_lt_of_le hβt hm.1)
    have h_cont : ContinuousOn (fun x ↦ popEMOperator α βt x) (Set.Icc βt βstar) :=
      fun m hm ↦ (h_diff m hm).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x ↦ popEMOperator α βt x)
      (fun x ↦ popEMDeriv2 α βt x) hlt h_cont (fun m hm ↦ h_diff m (Set.Ioo_subset_Icc_self hm))
    have hc_pos : 0 < c := lt_trans hβt hc.1
    have hkap : kappaAlpha α ≤ popEMDeriv2 α βt c := lem_partial_deriv hα hβt hc_pos
    have h_eq : popEMOperator α βt βstar - βt = popEMDeriv2 α βt c * (βstar - βt) := by
      have hne : βstar - βt ≠ 0 := sub_ne_zero.mpr hlt.ne'
      rw [lem_f_fixed_point hα hβt] at hslope
      field_simp [hne] at hslope
      linarith
    rw [abs_of_neg (sub_neg.mpr h_next_lt), abs_of_neg (sub_neg.mpr hlt)]
    nlinarith
  · rw [heq, lem_f_fixed_point hα hβstar, sub_self, abs_zero, mul_zero]
  · have h_next_gt : βstar < popEMOperator α βt βstar := by
      calc βstar
          = popEMOperator α βstar βstar := (lem_f_fixed_point hα hβstar).symm
        _ < popEMOperator α βt βstar :=
            lem_f_strictMonoOn_left hα hβstar hβstar hβt hgt
    have h_diff : ∀ m ∈ Set.Icc βstar βt,
        HasDerivAt (fun x ↦ popEMOperator α βt x) (popEMDeriv2 α βt m) m :=
      fun m hm ↦ hasDerivAt_popEMOperator_right hα hβt (lt_of_lt_of_le hβstar hm.1)
    have h_cont : ContinuousOn (fun x ↦ popEMOperator α βt x) (Set.Icc βstar βt) :=
      fun m hm ↦ (h_diff m hm).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x ↦ popEMOperator α βt x)
      (fun x ↦ popEMDeriv2 α βt x) hgt h_cont (fun m hm ↦ h_diff m (Set.Ioo_subset_Icc_self hm))
    have hc_pos : 0 < c := lt_trans hβstar hc.1
    have hkap : kappaAlpha α ≤ popEMDeriv2 α βt c := lem_partial_deriv hα hβt hc_pos
    have h_eq : βt - popEMOperator α βt βstar = popEMDeriv2 α βt c * (βt - βstar) := by
      have hne : βt - βstar ≠ 0 := sub_ne_zero.mpr hgt.ne'
      rw [lem_f_fixed_point hα hβt] at hslope
      field_simp [hne] at hslope
      linarith
    rw [abs_of_pos (sub_pos.mpr h_next_gt), abs_of_pos (sub_pos.mpr hgt)]
    nlinarith

/-- Geometric error bound $|\beta_t - \beta^*| \le (1 - \kappa_\alpha)^t |\beta_0 - \beta^*|$
obtained by iterating `thm_pop_recursion`. -/
theorem popEMIterate_dist_le {α βstar β₀ : ℝ} (hα : 1 < α) (hβstar : 0 < βstar) (hβ₀ : 0 < β₀)
    (t : ℕ) :
    |popEMIterate α βstar β₀ t - βstar| ≤ (1 - kappaAlpha α) ^ t * |β₀ - βstar| := by
  have hnonneg : 0 ≤ 1 - kappaAlpha α := sub_nonneg.mpr (kappaAlpha_lt_one hα).le
  induction t with
  | zero => simp
  | succ t ih =>
    calc |popEMIterate α βstar β₀ (t + 1) - βstar|
        ≤ (1 - kappaAlpha α) * |popEMIterate α βstar β₀ t - βstar| :=
          thm_pop_recursion hα hβstar hβ₀ t
      _ ≤ (1 - kappaAlpha α) * ((1 - kappaAlpha α) ^ t * |β₀ - βstar|) :=
          mul_le_mul_of_nonneg_left ih hnonneg
      _ = (1 - kappaAlpha α) ^ (t + 1) * |β₀ - βstar| := by ring

/-- **Corollary (`cor:pop_conv`)**: Under the conditions of `Theorem thm:pop_recursion` with
$\alpha \in (1, \alpha_{\max})$ and $\varepsilon > 0$, for every $t \in \mathbb{N}$ satisfying
$$t \ge \frac{\log(|\beta_0 - \beta^*| / \varepsilon)}{\log((1 - \kappa_\alpha)^{-1})},$$
we have $|\beta_t - \beta^*| \le \varepsilon$. -/
theorem cor_pop_conv {α βstar β₀ ε : ℝ} (hα : 1 < α) (hα_max : α < alphaMax)
    (hβstar : 0 < βstar) (hβ₀ : 0 < β₀) (hε : 0 < ε) (t : ℕ)
    (ht : Real.log (|β₀ - βstar| / ε) / Real.log ((1 - kappaAlpha α)⁻¹) ≤ t) :
    |popEMIterate α βstar β₀ t - βstar| ≤ ε := by
  have hgeom := popEMIterate_dist_le hα hβstar hβ₀ t
  rcases eq_or_lt_of_le (abs_nonneg (β₀ - βstar)) with h0 | hpos
  · rw [← h0, mul_zero] at hgeom
    exact le_trans hgeom hε.le
  · set ρ := 1 - kappaAlpha α
    have hρ_pos : 0 < ρ := sub_pos.mpr (kappaAlpha_lt_one hα)
    have hρ_lt_one : ρ < 1 := sub_lt_self 1 (kappaAlpha_pos_of_mem_Ioo hα hα_max)
    have hinv_gt_one : 1 < ρ⁻¹ := (one_lt_inv₀ hρ_pos).mpr hρ_lt_one
    have hlog_pos : 0 < Real.log ρ⁻¹ := Real.log_pos hinv_gt_one
    have hlog_le : Real.log (|β₀ - βstar| / ε) ≤ Real.log ((ρ⁻¹) ^ t) := by
      rw [Real.log_pow]
      exact (div_le_iff₀ hlog_pos).mp ht
    have hexp_le : |β₀ - βstar| / ε ≤ (ρ⁻¹) ^ t := by
      have h1 := Real.exp_le_exp.mpr hlog_le
      rwa [Real.exp_log (div_pos hpos hε), Real.exp_log (pow_pos (inv_pos.mpr hρ_pos) t)] at h1
    have hmul : ρ ^ t * |β₀ - βstar| ≤ ε := by
      rw [inv_pow] at hexp_le
      have hpow_pos : 0 < ρ ^ t := pow_pos hρ_pos t
      have h1 : |β₀ - βstar| ≤ ε * (ρ ^ t)⁻¹ := by
        simpa only [mul_comm] using (div_le_iff₀ hε).mp hexp_le
      have h2 : ρ ^ t * |β₀ - βstar| ≤ ρ ^ t * (ε * (ρ ^ t)⁻¹) :=
        mul_le_mul_of_nonneg_left h1 hpow_pos.le
      have h3 : ρ ^ t * (ε * (ρ ^ t)⁻¹) = ε := by field_simp [hpow_pos.ne']
      linarith
    exact le_trans hgeom hmul

end Papers.arxiv_2606_28053
