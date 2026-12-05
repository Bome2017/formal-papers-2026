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

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Formalization Notes Counterexamples on Genuine Mixture Carriers

This module constructs explicit, compiling counterexamples on the genuine canonical exponential
mixture carrier `expMixMeasure` demonstrating the necessity of the missing conditions repaired in
our formalization of Chandak and Dullerud (`arXiv:2606.28053v1`):

1. `erratum_moment_concentration_counterexample`: for every candidate universal constant
   $C_\theta > 0$, the sub-Gaussian-only empirical second-moment tail bound in
   `Lemma lem:moment_concentration` (`main.tex:1524-1528`, omitting the large-deviation
   $(\delta/n)^2$ term of sub-Weibull($1/2$) concentration) fails at $n = 1$, $\alpha = 2$,
   $\beta = 1$ for sufficiently large $\delta > 0$.
2. `erratum_empirical_bound_uniform_const_counterexample`: for every candidate universal constant
   $C > 0$, the $(\alpha, \beta_0/\beta^*)$-free finite-sample EM bound in
   `Theorem thm:empirical_bound` (`main.tex:604-608`) fails at $t = 1$, $n = 1$, $\beta^* = 1$,
   $\gamma = 1/4$ for sufficiently large $\alpha = \beta_0 > 1$.
3. `erratum_empirical_rate_unrestricted_alpha_counterexample`: without the admissibility constraint
   $\alpha < \alpha_{\max}$ in `Corollary cor:empirical_rate` (`main.tex:640-644`), taking
   $\alpha = 20 > 1$, $\beta^* = 1$, $\beta_0 = 100$, and $\varepsilon = 1/10$ yields
   $\kappa_{20} < 0$ and $(1 - \kappa_{20})^{-1} < 1$, so $t = 0$ satisfies the iteration
   threshold while $|\hat{\beta}_0 - \beta^*| = 99$ violates the claimed bound for all
   sufficiently large $n$.

## Main declarations

* `erratum_moment_concentration_counterexample`: counterexample to literal
  `Lemma lem:moment_concentration`.
* `erratum_empirical_bound_uniform_const_counterexample`: counterexample to literal
  `Theorem thm:empirical_bound`.
* `erratum_empirical_rate_unrestricted_alpha_counterexample`: counterexample to literal
  `Corollary cor:empirical_rate`.

## Source correspondence

* `main.tex` (`arXiv:2606.28053v1`):
  * `\label{lem:moment_concentration}` (`main.tex:1520-1531`):
    `erratum_moment_concentration_counterexample`.
  * `\label{thm:empirical_bound}` (`main.tex:597-609`):
    `erratum_empirical_bound_uniform_const_counterexample`.
  * `\label{cor:empirical_rate}` (`main.tex:640-653`):
    `erratum_empirical_rate_unrestricted_alpha_counterexample`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_28053

/-! ### Helper Lemmas for Single-Sample Laws and Exact Tail Probabilities -/

private lemma iIndepFun_fin_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : Fin 1 → Ω → ℝ) : iIndepFun X P := by
  rw [ProbabilityTheory.iIndepFun_iff]
  intro s f' _
  rcases Finset.eq_empty_or_nonempty s with rfl | ⟨i, hi⟩
  · simp
  · have hs : s = {0} := by
      ext j
      simp only [Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim j 0, fun h ↦ h ▸ Subsingleton.elim 0 i ▸ hi⟩
    subst hs
    simp

private lemma isExpMixSample_single {α β : ℝ} (hα : 1 < α) (hβ : 0 < β) :
    let _ : IsProbabilityMeasure (expMixMeasure α β) :=
      isProbabilityMeasure_expMixMeasure (by linarith) hβ
    IsExpMixSample α β 1 (fun _ : Fin 1 ↦ (id : ℝ → ℝ)) (expMixMeasure α β) := by
  let _ : IsProbabilityMeasure (expMixMeasure α β) :=
    isProbabilityMeasure_expMixMeasure (by linarith) hβ
  exact
    { beta_pos := hβ
      alpha_gt_one := hα
      indep := iIndepFun_fin_one _
      hasLaw := fun _ ↦ ⟨aemeasurable_id, Measure.map_id⟩ }

private lemma measureReal_Ioi_expMixMeasure {α β u : ℝ} (hα : 0 < α) (hβ : 0 < β) (hu : 0 ≤ u) :
    (expMixMeasure α β).real (Set.Ioi u) =
      (1 / 2 : ℝ) * Real.exp (-(β⁻¹ * u)) + (1 / 2 : ℝ) * Real.exp (-(α * β⁻¹ * u)) := by
  have hr1 : 0 < β⁻¹ := inv_pos.mpr hβ
  have hr0 : 0 < α * β⁻¹ := mul_pos hα hr1
  let _ := ProbabilityTheory.isProbabilityMeasure_expMeasure hr1
  let _ := ProbabilityTheory.isProbabilityMeasure_expMeasure hr0
  rw [expMixMeasure_eq hα hβ, Measure.real_def, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))
      (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def,
    TauCeti.Probability.measureReal_Ioi_expMeasure hr1 u,
    TauCeti.Probability.measureReal_Ioi_expMeasure hr0 u, ite_eq_left hu, ite_eq_left hu]
  norm_num

private lemma measureReal_Ioc_zero_expMixMeasure {α β u : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hu : 0 ≤ u) :
    (expMixMeasure α β).real (Set.Ioc 0 u) =
      1 - ((1 / 2 : ℝ) * Real.exp (-(β⁻¹ * u)) + (1 / 2 : ℝ) * Real.exp (-(α * β⁻¹ * u))) := by
  let _ := isProbabilityMeasure_expMixMeasure hα hβ
  have hdiff : Set.Ioc (0 : ℝ) u = Set.Ioi 0 \ Set.Ioi u := by
    ext x
    simp only [Set.mem_Ioc, Set.mem_sdiff, Set.mem_Ioi, not_lt]
  have hsub : Set.Ioi u ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi hu
  rw [hdiff, Measure.real_def, measure_sdiff hsub measurableSet_Ioi.nullMeasurableSet
    (measure_ne_top _ _), ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top _ _),
    ← Measure.real_def, ← Measure.real_def,
    measureReal_Ioi_expMixMeasure hα hβ le_rfl, measureReal_Ioi_expMixMeasure hα hβ hu]
  norm_num

private lemma measureReal_Ioc_one_two_expMixMeasure {α : ℝ} (hα : 0 < α) :
    (1 / 12 : ℝ) ≤ (expMixMeasure α 1).real (Set.Ioc 1 2) := by
  let _ := isProbabilityMeasure_expMixMeasure hα zero_lt_one
  have hdiff : Set.Ioc (1 : ℝ) 2 = Set.Ioi 1 \ Set.Ioi 2 := by
    ext x
    simp only [Set.mem_Ioc, Set.mem_sdiff, Set.mem_Ioi, not_lt]
  have hsub : Set.Ioi (2 : ℝ) ⊆ Set.Ioi 1 := Set.Ioi_subset_Ioi (by norm_num)
  rw [hdiff, Measure.real_def, measure_sdiff hsub measurableSet_Ioi.nullMeasurableSet
    (measure_ne_top _ _), ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top _ _),
    ← Measure.real_def, ← Measure.real_def,
    measureReal_Ioi_expMixMeasure hα zero_lt_one zero_le_one,
    measureReal_Ioi_expMixMeasure hα zero_lt_one zero_le_two]
  simp only [inv_one, one_mul, mul_one]
  have hexp_α : Real.exp (-(α * 2)) ≤ Real.exp (-α) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp1_gt : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp1_lt : Real.exp 1 < 3 := by
    linarith [Real.exp_one_lt_d9]
  have hexp_neg1_gt : (1 / 3 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (Real.exp_pos 1) hexp1_lt
  have hexp_neg1_lt : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ zero_lt_two hexp1_gt
  have hexp_neg2_eq : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by
    rw [← Real.exp_add]
    norm_num
  rw [hexp_neg2_eq]
  nlinarith

private lemma popEMIterate_one_ge_of_ge_24 {α : ℝ} (hα : 24 ≤ α) :
    α / 24 ≤ popEMIterate α 1 α 1 := by
  have hα_pos : 0 < α := by linarith
  have hα_gt_one : 1 < α := by linarith
  rw [popEMIterate_succ, popEMIterate_zero, popEMOperator_def]
  let _ := isProbabilityMeasure_expMixMeasure hα_pos zero_lt_one
  have hmeas_g : Measurable (emKernel α α) :=
    (measurable_const.mul measurable_id).sub ((measurable_const.mul measurable_id).mul
      (Measurable.inv (measurable_const.add (measurable_const.mul (Real.measurable_exp.comp
        ((measurable_const.mul measurable_id).div_const α))))))
  have hr : ∀ z, 0 < balancedSimplex.weights z → 0 < expMixRates α 1 z :=
    fun z _ ↦ expMixRates_pos hα_pos zero_lt_one z
  have hint_id : Integrable (fun x : ℝ ↦ x) (expMixMeasure α 1) := by
    rw [expMixMeasure_def, TauCeti.Probability.integrable_hyperexponentialMeasure_iff hr]
    intro z _
    simpa using TauCeti.Probability.integrable_pow_expMeasure (hr z (by simp)) 1
  have hint_g : Integrable (emKernel α α) (expMixMeasure α 1) := by
    refine (hint_id.norm.const_mul α).mono' hmeas_g.aestronglyMeasurable ?_
    filter_upwards [ae_pos_expMixMeasure α 1] with x hx
    have hb := emKernel_bounds hα_gt_one hα_pos hx.le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hx hb.1), abs_of_pos hx]
    exact hb.2
  have hnonneg : 0 ≤ᵐ[expMixMeasure α 1] emKernel α α := by
    filter_upwards [ae_pos_expMixMeasure α 1] with x hx
    exact (emKernel_pos hα_gt_one hα_pos hx).le
  have hset_le : ∫ x in Set.Ioc 1 2, emKernel α α x ∂expMixMeasure α 1 ≤
      ∫ x, emKernel α α x ∂expMixMeasure α 1 :=
    MeasureTheory.setIntegral_le_integral hint_g hnonneg
  have hexp1_lt : Real.exp 1 < 3 := by
    linarith [Real.exp_one_lt_d9]
  have hexp2_lt : Real.exp 2 < 9 := by
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [h2]
    nlinarith [Real.exp_pos 1]
  have hpt : ∀ x ∈ Set.Ioc (1 : ℝ) 2, α / 2 ≤ emKernel α α x := by
    intro x hx
    have hx1 : 1 < x := hx.1
    have hx2 : x ≤ 2 := hx.2
    have harg : -2 ≤ (1 - α) * x / α := by
      rw [le_div_iff₀ hα_pos]
      nlinarith
    have hexp_ge : Real.exp (-2) ≤ Real.exp ((1 - α) * x / α) :=
      Real.exp_le_exp.mpr harg
    have hprod_ge : 2 ≤ α * Real.exp ((1 - α) * x / α) := by
      have hmul : α * Real.exp (-2) ≤ α * Real.exp ((1 - α) * x / α) :=
        mul_le_mul_of_nonneg_left hexp_ge hα_pos.le
      have h2_le : 2 ≤ α * Real.exp (-2) := by
        rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos 2)]
        linarith
      linarith
    have hresp_le : bayesResponsibility α α x ≤ 1 / 2 := by
      rw [bayesResponsibility_def, inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    rw [emKernel_def]
    have hterm_le : (α - 1) * x * bayesResponsibility α α x ≤ (α - 1) * x * (1 / 2) :=
      mul_le_mul_of_nonneg_left hresp_le (by positivity)
    nlinarith
  have hconst_int : ∫ _ in Set.Ioc (1 : ℝ) 2, (α / 2) ∂expMixMeasure α 1 ≤
      ∫ x in Set.Ioc 1 2, emKernel α α x ∂expMixMeasure α 1 := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
      hint_g.integrableOn measurableSet_Ioc hpt
  rw [setIntegral_const, smul_eq_mul] at hconst_int
  have hmeas_ge := measureReal_Ioc_one_two_expMixMeasure hα_pos
  have hmul_ge : (α / 2) * (1 / 12) ≤ (expMixMeasure α 1).real (Set.Ioc 1 2) * (α / 2) := by
    nlinarith
  linarith

/-! ### Counterexample 1: Sub-Gaussian Moment Concentration (`lem:moment_concentration`) -/

/-- **Erratum 1 counterexample (`lem:moment_concentration`)**: For every candidate universal
constant $C_\theta > 0$, taking $n = 1$, $\alpha = 2 > 1$, $\beta = 1 > 0$, and $X_0 = \mathrm{id}$
under $P = P_{2, 1}$, there exists $\delta > 0$ such that the sub-Gaussian tail bound
$|X_0^2 - \mathbb{E}[X^2]| \le 4 C_\theta \beta^2 \max\{1, \alpha^{-2}\} \sqrt{\delta / n}$
fails with probability strictly greater than $e^{-\delta}$. -/
theorem erratum_moment_concentration_counterexample {Cθ : ℝ} (hCθ : 0 < Cθ) :
    ∃ (hP : IsProbabilityMeasure (expMixMeasure 2 1)),
      @IsExpMixSample 2 1 1 ℝ inferInstance (fun _ : Fin 1 ↦ id) (expMixMeasure 2 1) hP ∧
      ∃ δ : ℝ, 0 < δ ∧
        Real.exp (-δ) <
          (expMixMeasure 2 1).real
            {x : ℝ |
              4 * Cθ * (1 : ℝ) ^ 2 * max 1 ((2 : ℝ)⁻¹ ^ 2) * Real.sqrt (δ / 1) <
                |(1 : ℝ)⁻¹ * (x ^ 2) - ∫ y, y ^ 2 ∂expMixMeasure 2 1|} := by
  let hP : IsProbabilityMeasure (expMixMeasure 2 1) :=
    isProbabilityMeasure_expMixMeasure (by norm_num) (by norm_num)
  refine ⟨hP, isExpMixSample_single (by norm_num) (by norm_num), ?_⟩
  set M : ℝ := max 1 Cθ
  have hM_ge_one : 1 ≤ M := le_max_left 1 Cθ
  have hCθ_le_M : Cθ ≤ M := le_max_right 1 Cθ
  set δ : ℝ := (4 * M + 4) ^ 2
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, ?_⟩
  have hsqrt_δ : Real.sqrt δ = 4 * M + 4 :=
    Real.sqrt_sq (by linarith)
  have hmom : ∫ y, y ^ 2 ∂expMixMeasure 2 1 = 5 / 4 := by
    rw [integral_sq_expMixMeasure (by norm_num) (by norm_num)]
    norm_num
  have hmax : max (1 : ℝ) ((2 : ℝ)⁻¹ ^ 2) = 1 :=
    max_eq_left (by norm_num)
  set u : ℝ := Real.sqrt (5 / 4 + 4 * Cθ * Real.sqrt δ)
  have hu_nonneg : 0 ≤ u := Real.sqrt_nonneg _
  have hu_sq : u ^ 2 = 5 / 4 + 4 * Cθ * Real.sqrt δ :=
    Real.sq_sqrt (by positivity)
  have hsub : Set.Ioi u ⊆
      {x : ℝ |
        4 * Cθ * (1 : ℝ) ^ 2 * max 1 ((2 : ℝ)⁻¹ ^ 2) * Real.sqrt (δ / 1) <
          |(1 : ℝ)⁻¹ * (x ^ 2) - ∫ y, y ^ 2 ∂expMixMeasure 2 1|} := by
    intro x hx
    simp only [Set.mem_Ioi] at hx
    simp only [Set.mem_ofPred_eq, hmom, hmax, one_pow, mul_one, div_one, inv_one, one_mul]
    have hx_sq : u ^ 2 < x ^ 2 := by nlinarith
    have hdiff : 4 * Cθ * Real.sqrt δ < x ^ 2 - 5 / 4 := by linarith
    exact lt_of_lt_of_le hdiff (le_abs_self _)
  have hmono : (expMixMeasure 2 1).real (Set.Ioi u) ≤
      (expMixMeasure 2 1).real
        {x : ℝ |
          4 * Cθ * (1 : ℝ) ^ 2 * max 1 ((2 : ℝ)⁻¹ ^ 2) * Real.sqrt (δ / 1) <
            |(1 : ℝ)⁻¹ * (x ^ 2) - ∫ y, y ^ 2 ∂expMixMeasure 2 1|} :=
    measureReal_mono hsub (measure_ne_top _ _)
  have htail : (1 / 2 : ℝ) * Real.exp (-u) ≤ (expMixMeasure 2 1).real (Set.Ioi u) := by
    rw [measureReal_Ioi_expMixMeasure (by norm_num) (by norm_num) hu_nonneg]
    simp only [inv_one, one_mul]
    have hnonneg2 : 0 ≤ (1 / 2 : ℝ) * Real.exp (-(2 * u)) := by positivity
    linarith
  have hu_le : u ≤ 4 * M + 2 := by
    have harg_le : 5 / 4 + 4 * Cθ * Real.sqrt δ ≤ (4 * M + 2) ^ 2 := by
      rw [hsqrt_δ]
      nlinarith
    calc
      u = Real.sqrt (5 / 4 + 4 * Cθ * Real.sqrt δ) := rfl
      _ ≤ Real.sqrt ((4 * M + 2) ^ 2) := Real.sqrt_le_sqrt harg_le
      _ = 4 * M + 2 := Real.sqrt_sq (by linarith)
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  have hexp_lt : Real.exp (-δ) < (1 / 2 : ℝ) * Real.exp (-u) := by
    have hhalf_eq : (1 / 2 : ℝ) * Real.exp (-u) = Real.exp (-(u + Real.log 2)) := by
      rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log zero_lt_two]
      ring
    rw [hhalf_eq]
    apply Real.exp_lt_exp.mpr
    have hquad : 4 * M + 3 < δ := by
      dsimp only [δ]
      nlinarith
    linarith
  linarith

/-! ### Counterexample 2: Universal Constant in Finite-Sample EM Bound (`thm:empirical_bound`) -/

/-- **Erratum 2 counterexample (`thm:empirical_bound`)**: For every candidate universal constant
$C > 0$, there exist separation ratio $\alpha > 1$, true scale $\beta^* = 1 > 0$, initial value
$\beta_0 > 0$, failure probability $\gamma \in (0, 1)$, and sample size $n = 1$ under
$P = P_{\alpha, 1}$ such that at iteration $t = 1$, the $\alpha$- and $(\beta_0/\beta^*)$-free
concentration bound
$|\hat{\beta}_1 - \beta_1| \le C \beta^* (\sqrt{\log(2/\gamma)/n} + \log(2/\gamma)/n)$
fails with probability strictly greater than $\gamma$. -/
theorem erratum_empirical_bound_uniform_const_counterexample {C : ℝ} (hC : 0 < C) :
    ∃ α β₀ γ : ℝ, 1 < α ∧ 0 < β₀ ∧ γ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∃ (hP : IsProbabilityMeasure (expMixMeasure α 1)),
        @IsExpMixSample α 1 1 ℝ inferInstance (fun _ : Fin 1 ↦ id) (expMixMeasure α 1) hP ∧
        γ <
          (expMixMeasure α 1).real
            {x : ℝ |
              C * 1 * (Real.sqrt (Real.log (2 / γ) / 1) + Real.log (2 / γ) / 1) <
                |empiricalEMIterate α (fun _ : Fin 1 ↦ x) β₀ 1 - popEMIterate α 1 β₀ 1|} := by
  set B : ℝ := C * (Real.sqrt (Real.log 8) + Real.log 8)
  have hB_pos : 0 < B := by
    have hlog8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
    positivity
  set α : ℝ := max 24 (24 * (B + 2))
  have hα_ge_B : 24 * (B + 2) ≤ α := le_max_right 24 (24 * (B + 2))
  have hα_ge_24 : 24 ≤ α := le_max_left 24 (24 * (B + 2))
  have hα_gt_one : 1 < α := by linarith
  have hα_pos : 0 < α := by linarith
  let hP : IsProbabilityMeasure (expMixMeasure α 1) :=
    isProbabilityMeasure_expMixMeasure hα_pos zero_lt_one
  refine ⟨α, α, 1 / 4, hα_gt_one, hα_pos, ⟨by norm_num, by norm_num⟩, hP,
    isExpMixSample_single hα_gt_one zero_lt_one, ?_⟩
  have hpop_ge : α / 24 ≤ popEMIterate α 1 α 1 :=
    popEMIterate_one_ge_of_ge_24 hα_ge_24
  have hB_lt : B < α / 24 - 1 := by
    linarith
  have hsub : Set.Ioc (0 : ℝ) (1 / α) ⊆
      {x : ℝ |
        C * 1 * (Real.sqrt (Real.log (2 / (1 / 4 : ℝ)) / 1) + Real.log (2 / (1 / 4 : ℝ)) / 1) <
          |empiricalEMIterate α (fun _ : Fin 1 ↦ x) α 1 - popEMIterate α 1 α 1|} := by
    intro x hx
    simp only [Set.mem_Ioc] at hx
    simp only [Set.mem_ofPred_eq, mul_one, div_one]
    have h2div : (2 : ℝ) / (1 / 4) = 8 := by norm_num
    rw [h2div]
    have hemp_eq : empiricalEMIterate α (fun _ : Fin 1 ↦ x) α 1 = emKernel α α x := by
      simp [empiricalEMIterate_succ, empiricalEMIterate_zero, empiricalEMStep_def]
    rw [hemp_eq]
    have hemp_le : emKernel α α x ≤ 1 := by
      calc
        emKernel α α x ≤ α * x := (emKernel_bounds hα_gt_one hα_pos hx.1.le).2
        _ ≤ α * (1 / α) := mul_le_mul_of_nonneg_left hx.2 hα_pos.le
        _ = 1 := mul_one_div_cancel hα_pos.ne'
    have hgap : α / 24 - 1 ≤ |emKernel α α x - popEMIterate α 1 α 1| := by
      have hneg : α / 24 - 1 ≤ -(emKernel α α x - popEMIterate α 1 α 1) := by linarith
      exact le_trans hneg (neg_le_abs _)
    exact lt_of_lt_of_le hB_lt hgap
  have hmono : (expMixMeasure α 1).real (Set.Ioc 0 (1 / α)) ≤
      (expMixMeasure α 1).real
        {x : ℝ |
          C * 1 * (Real.sqrt (Real.log (2 / (1 / 4 : ℝ)) / 1) + Real.log (2 / (1 / 4 : ℝ)) / 1) <
            |empiricalEMIterate α (fun _ : Fin 1 ↦ x) α 1 - popEMIterate α 1 α 1|} :=
    measureReal_mono hsub (measure_ne_top _ _)
  have hmeas_gt : (1 / 4 : ℝ) < (expMixMeasure α 1).real (Set.Ioc 0 (1 / α)) := by
    rw [measureReal_Ioc_zero_expMixMeasure hα_pos zero_lt_one (by positivity)]
    simp only [inv_one, one_mul, mul_one]
    have hcancel : -(α * (1 / α)) = -1 := by
      rw [mul_one_div_cancel hα_pos.ne']
    rw [hcancel]
    have hexp_le_one : Real.exp (-(1 / α)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hexp1_gt : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hexp_neg1_lt : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ zero_lt_two hexp1_gt
    linarith
  exact lt_of_lt_of_le hmeas_gt hmono

/-! ### Counterexample 3: Omission of $\alpha < \alpha_{\max}$ in Rate Corollary
(`cor:empirical_rate`) -/

/-- **Erratum 3 counterexample (`cor:empirical_rate`)**: Without the admissibility condition
$\alpha < \alpha_{\max}$, taking $\alpha = 20 > 1$, $\beta^* = 1 > 0$, $\beta_0 = 100 > 0$, and
$\varepsilon = 1/10 > 0$, we have $\kappa_{20} < 0$ and $(1 - \kappa_{20})^{-1} < 1$, so $t = 0$
satisfies the iteration threshold
$\log(|\beta_0 - \beta^*|/\varepsilon) / \log((1 - \kappa_{20})^{-1}) \le t$. Yet for every
candidate constant $C > 0$ and confidence level $\gamma \in (0, 1)$, there exists $N \ge 1$ such
that for every sample size $n \ge N$ and every sample $x \in \mathbb{R}^n$,
$|\hat{\beta}_0 - \beta^*| = 99 > C \beta^* (\sqrt{\log(2/\gamma)/n} + \log(2/\gamma)/n) +
\varepsilon$ deterministically (and hence with probability $1 > 1 - \gamma$ under any
`IsExpMixSample 20 1 n X P`). -/
theorem erratum_empirical_rate_unrestricted_alpha_counterexample :
    kappaAlpha 20 < 0 ∧
      (1 - kappaAlpha 20)⁻¹ < 1 ∧
      Real.log (|(100 : ℝ) - 1| / (1 / 10)) / Real.log ((1 - kappaAlpha 20)⁻¹) ≤ (0 : ℕ) ∧
      ∀ {C γ : ℝ}, 0 < C → γ ∈ Set.Ioo (0 : ℝ) 1 →
        ∃ N : ℕ, 1 ≤ N ∧ ∀ {n : ℕ}, N ≤ n →
          (∀ x : Fin n → ℝ,
            C * 1 * (Real.sqrt (Real.log (2 / γ) / n) + Real.log (2 / γ) / n) + (1 / 10 : ℝ) <
              |empiricalEMIterate 20 x 100 0 - 1|) ∧
          ∀ {Ω : Type*} [MeasurableSpace Ω] {X : Fin n → Ω → ℝ} {P : Measure Ω}
            [IsProbabilityMeasure P],
            IsExpMixSample 20 1 n X P →
            1 - γ <
              P.real
                {ω : Ω |
                  C * 1 * (Real.sqrt (Real.log (2 / γ) / n) + Real.log (2 / γ) / n) +
                      (1 / 10 : ℝ) <
                    |empiricalEMIterate 20 (fun i ↦ X i ω) 100 0 - 1|} := by
  have hexp1_lt : Real.exp 1 < 28 / 10 := by
    linarith [Real.exp_one_lt_d9]
  have hkappa_neg : kappaAlpha 20 < 0 := by
    rw [kappaAlpha_def]
    have hdiv_gt : (15 / 14 : ℝ) < 3 / Real.exp 1 := by
      rw [lt_div_iff₀ (Real.exp_pos 1)]
      linarith
    linarith
  have hinv_lt_one : (1 - kappaAlpha 20)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    exact Or.inr (by linarith)
  have hinv_pos : 0 < (1 - kappaAlpha 20)⁻¹ :=
    inv_pos.mpr (by linarith)
  have ht_le_zero :
      Real.log (|(100 : ℝ) - 1| / (1 / 10)) / Real.log ((1 - kappaAlpha 20)⁻¹) ≤ (0 : ℕ) := by
    rw [Nat.cast_zero]
    have hnum_gt_one : 1 < |(100 : ℝ) - 1| / (1 / 10) := by
      norm_num
    have hlog_num_pos : 0 < Real.log (|(100 : ℝ) - 1| / (1 / 10)) :=
      Real.log_pos hnum_gt_one
    have hlog_den_neg : Real.log ((1 - kappaAlpha 20)⁻¹) < 0 :=
      Real.log_neg hinv_pos hinv_lt_one
    exact (div_neg_of_pos_of_neg hlog_num_pos hlog_den_neg).le
  refine ⟨hkappa_neg, hinv_lt_one, ht_le_zero, ?_⟩
  intro C γ hC hγ
  have hlog_pos : 0 < Real.log (2 / γ) := by
    apply Real.log_pos
    rw [one_lt_div hγ.1]
    linarith [hγ.2]
  set K : ℝ := C * (Real.sqrt (Real.log (2 / γ)) + Real.log (2 / γ))
  have hK_pos : 0 < K := by positivity
  set N : ℕ := max 1 (Nat.ceil ((K / 98) ^ 2) + 1)
  refine ⟨N, le_max_left 1 _, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsqrt_n_ge_one : 1 ≤ Real.sqrt n := by
    rw [Real.le_sqrt zero_le_one hn_pos.le]
    exact_mod_cast hn1
  have hsqrt_n_pos : 0 < Real.sqrt n := by linarith
  have hsqrt_n_gt : K / 98 < Real.sqrt n := by
    have hceil_lt : (K / 98) ^ 2 < n := by
      have h1 : Nat.ceil ((K / 98) ^ 2) + 1 ≤ n :=
        le_trans (le_max_right 1 _) hn
      have h2 : (Nat.ceil ((K / 98) ^ 2) : ℝ) + 1 ≤ n := by exact_mod_cast h1
      linarith [Nat.le_ceil ((K / 98) ^ 2)]
    rw [← Real.sqrt_sq (by positivity : 0 ≤ K / 98)]
    exact Real.sqrt_lt_sqrt (by positivity) hceil_lt
  have hdet : ∀ x : Fin n → ℝ,
      C * 1 * (Real.sqrt (Real.log (2 / γ) / n) + Real.log (2 / γ) / n) + (1 / 10 : ℝ) <
        |empiricalEMIterate 20 x 100 0 - 1| := by
    intro x
    rw [empiricalEMIterate_zero]
    have hsqrt_div :
        Real.sqrt (Real.log (2 / γ) / n) = Real.sqrt (Real.log (2 / γ)) / Real.sqrt n :=
      Real.sqrt_div hlog_pos.le n
    have hdiv_le : Real.log (2 / γ) / n ≤ Real.log (2 / γ) / Real.sqrt n := by
      apply div_le_div_of_nonneg_left hlog_pos.le hsqrt_n_pos
      calc
        Real.sqrt n = 1 * Real.sqrt n := (one_mul _).symm
        _ ≤ Real.sqrt n * Real.sqrt n :=
          mul_le_mul_of_nonneg_right hsqrt_n_ge_one hsqrt_n_pos.le
        _ = n := Real.mul_self_sqrt hn_pos.le
    have hterm_le :
        C * 1 * (Real.sqrt (Real.log (2 / γ) / n) + Real.log (2 / γ) / n) ≤ K / Real.sqrt n := by
      rw [mul_one, hsqrt_div]
      have hsum_le :
          Real.sqrt (Real.log (2 / γ)) / Real.sqrt n + Real.log (2 / γ) / n ≤
            (Real.sqrt (Real.log (2 / γ)) + Real.log (2 / γ)) / Real.sqrt n := by
        rw [add_div]
        linarith
      calc
        C * (Real.sqrt (Real.log (2 / γ)) / Real.sqrt n + Real.log (2 / γ) / n) ≤
            C * ((Real.sqrt (Real.log (2 / γ)) + Real.log (2 / γ)) / Real.sqrt n) :=
          mul_le_mul_of_nonneg_left hsum_le hC.le
        _ = K / Real.sqrt n := by
          dsimp only [K]
          ring
    have hK_div_lt : K / Real.sqrt n < 98 := by
      rw [div_lt_iff₀ hsqrt_n_pos]
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 98)] at hsqrt_n_gt
      linarith
    have habs_eq : |(100 : ℝ) - 1| = 99 := by norm_num
    linarith
  refine ⟨hdet, ?_⟩
  intro Ω _ X P _ _
  have huniv :
      {ω : Ω |
        C * 1 * (Real.sqrt (Real.log (2 / γ) / n) + Real.log (2 / γ) / n) + (1 / 10 : ℝ) <
          |empiricalEMIterate 20 (fun i ↦ X i ω) 100 0 - 1|} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact hdet (fun i ↦ X i ω)
  rw [huniv, probReal_univ]
  linarith [hγ.1]

end Papers.arxiv_2606_28053
