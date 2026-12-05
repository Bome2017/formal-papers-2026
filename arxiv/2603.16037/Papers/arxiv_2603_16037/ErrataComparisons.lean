module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stathis Chadjiconstantinidis, Apostolos
   Bozikas, "On the cumulative residual interval entropy of doubly truncated random variables",
   arXiv:2603.16037, https://arxiv.org/abs/2603.16037. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16037.Errata

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Probability.Cdf
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Source Discrepancy Counterexamples: Section 4 Comparisons

Compiling counterexamples under standard Lean axioms for published claims in Section 4 of
Chadjiconstantinidis and Bozikas (`arXiv:2603.16037`):

1. **Theorem 8(ii) (`ArXiv.tex` L1052–1056)**: `X = uniformMeasure 0 1` (`betaMeasure 1 1`) vs
   `Y = betaMeasure 10 1` satisfy $h_{Y,1} \le h_{X,1}$ on $D_X \cap D_Y$ and $m_{X,1}(\cdot,
   \tau_2)$ decreasing in $x$, yet $H(Y; 0, 1) < H(X; 0, 1)$.
2. **Proposition 8 (`ArXiv.tex` L1078–1091)**: missing $m_X(\tau_2)$ factor in $h_{X_e,1}$
   (`expMeasure (1/2)` at $(1, 2)$), and failure of $H(X_e) \le H(X)$ in both truncated and
   untruncated settings for the `IsIFR` law `betaMeasure 10 1`.
3. **Proposition 9 & Theorem 8(i) (`ArXiv.tex` L1047–1050, L1100–1107)**: `betaMeasure 10 1` vs
   its proportional-odds tilt at $p = 1/20$ satisfy $h_{X,1} \le h_{X^{(p)},1}$ everywhere, yet
   $H(X; 0, 1) < H(X^{(p)}; 0, 1)$ and $\mathcal{E}(X) < \mathcal{E}(X^{(p)})$, demonstrating
   that MRL monotonicity (`IsIMRL` / increasing $m_{X,1}$) cannot be dropped (while global
   truncated increasing $m_{X,1}(\cdot, \tau_2)$ up to $\tau_2$ is itself vacuous by
   `not_monotoneOn_dtMrl_of_continuous`).
-/

public section

namespace Papers.arxiv_2603_16037

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Shared Beta and Integration Helpers -/

section Helpers

private lemma beta_one_right_pos' {c : ℝ} (hc : 0 < c) : 0 < ProbabilityTheory.beta c 1 :=
  ProbabilityTheory.beta_pos hc zero_lt_one

private lemma betaMeasure_one_Iio_zero' {c : ℝ} (hc : 0 < c) :
    betaMeasure c 1 (Set.Iio 0) = 0 := by
  have _ := isProbabilityMeasureBeta hc zero_lt_one
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_mem_Ioo_betaMeasure c 1] with x hx
  exact not_lt.mpr hx.1.le

private lemma survivalFun_beta_one_eq_of_one_le' {c x : ℝ} (hc : 0 < c) (hx : 1 ≤ x) :
    survivalFun (betaMeasure c 1) x = 0 := by
  have _ := isProbabilityMeasureBeta hc zero_lt_one
  have h1 : survivalFun (betaMeasure c 1) 1 = 0 := by
    rw [survivalFun_betaMeasure_one hc zero_le_one le_rfl, one_rpow, sub_self]
  exact le_antisymm (h1 ▸ antitone_survivalFun _ hx) (survivalFun_nonneg _ x)

private lemma mem_intervalDomain_beta_one' {c τ₁ τ₂ : ℝ} (hc : 0 < c) (h0 : 0 ≤ τ₁)
    (h12 : τ₁ < τ₂) (h1 : τ₂ ≤ 1) : (τ₁, τ₂) ∈ intervalDomain (betaMeasure c 1) := by
  rw [mem_intervalDomain_iff, cdf_betaMeasure_one_right hc ⟨h0, h12.le.trans h1⟩,
    cdf_betaMeasure_one_right hc ⟨h0.trans h12.le, h1⟩]
  exact rpow_lt_rpow h0 h12 hc

private lemma dtMpl_beta_one_zero_one' {c : ℝ} (hc : 0 < c) :
    dtMpl (betaMeasure c 1) 0 1 = 1 - c / (c + 1) := by
  have _ := isProbabilityMeasureBeta hc zero_lt_one
  have hdom := mem_intervalDomain_beta_one' hc le_rfl zero_lt_one le_rfl
  have hS01 : survivalFun (betaMeasure c 1) 0 - survivalFun (betaMeasure c 1) 1 = 1 := by
    rw [survivalFun_betaMeasure_one hc le_rfl zero_le_one,
      survivalFun_betaMeasure_one hc zero_le_one le_rfl, zero_rpow hc.ne', one_rpow, sub_zero,
      sub_self, sub_zero]
  have hIoc1 : betaMeasure c 1 (Set.Ioc 0 1) = 1 := by
    rw [← ENNReal.toReal_eq_one_iff, ← measureReal_def,
      Measure.measureReal_Ioc_eq_cdf_sub _ zero_le_one,
      cdf_betaMeasure_one_right hc ⟨zero_le_one, le_rfl⟩,
      cdf_betaMeasure_one_right hc ⟨le_rfl, zero_le_one⟩, one_rpow, zero_rpow hc.ne', sub_zero]
  have htrunc : truncIntervalMeasure (betaMeasure c 1) 0 1 = betaMeasure c 1 := by
    rw [truncIntervalMeasure_def, ProbabilityTheory.cond, hIoc1, inv_one, one_smul]
    refine Measure.restrict_eq_self_of_ae_mem ?_
    filter_upwards [ae_mem_Ioo_betaMeasure c 1] with x hx
    exact ⟨hx.1, hx.2.le⟩
  have hmean : dtMean (betaMeasure c 1) 0 1 = c / (c + 1) := by
    rw [dtMean_def, htrunc]
    exact integral_id_betaMeasure hc zero_lt_one
  linarith [dtMean_eq_sub_dtMpl hdom]

private lemma crie_zero_one_eq_cre (μ : Measure ℝ) (hS0 : survivalFun μ 0 = 1)
    (hS1 : survivalFun μ 1 = 0) (hdom : (0, 1) ∈ intervalDomain μ) :
    crie μ 0 1 = cre μ := by
  have h0 : ∀ x ∈ Set.Ioi (1 : ℝ), Real.negMulLog (survivalFun μ x) = 0 := fun x hx ↦ by
    have hSx : survivalFun μ x = 0 :=
      le_antisymm (hS1 ▸ antitone_survivalFun μ (mem_Ioi.mp hx).le) (survivalFun_nonneg μ x)
    rw [hSx, Real.negMulLog_zero]
  have hi1 : IntegrableOn (fun x ↦ Real.negMulLog (survivalFun μ x)) (Set.Ioc 0 1) := by
    simpa only [hS0, hS1, sub_zero, div_one] using integrableOn_crie_integrand hdom
  have hi2 : IntegrableOn (fun x ↦ Real.negMulLog (survivalFun μ x)) (Set.Ioi 1) :=
    (integrableOn_zero (μ := volume) (s := Set.Ioi 1)).congr_fun
      (fun x hx ↦ (h0 x hx).symm) measurableSet_Ioi
  rw [cre_def, ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hi1 hi2,
    setIntegral_eq_zero_of_forall_eq_zero h0, add_zero, crie_def]
  exact setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by simp only [hS0, hS1, sub_zero, div_one]

private lemma crie_beta_one_zero_one_eq_cre' {c : ℝ} (hc : 0 < c) :
    crie (betaMeasure c 1) 0 1 = cre (betaMeasure c 1) := by
  have _ := isProbabilityMeasureBeta hc zero_lt_one
  refine crie_zero_one_eq_cre (betaMeasure c 1) ?_ ?_
    (mem_intervalDomain_beta_one' hc le_rfl zero_lt_one le_rfl)
  · rw [survivalFun_betaMeasure_one hc le_rfl zero_le_one, zero_rpow hc.ne', sub_zero]
  · rw [survivalFun_betaMeasure_one hc zero_le_one le_rfl, one_rpow, sub_self]

private lemma mem_intervalDomain_expMeasure_cmp {r τ₁ τ₂ : ℝ} (hr : 0 < r) (hτ₁ : 0 ≤ τ₁)
    (hτ : τ₁ < τ₂) : (τ₁, τ₂) ∈ intervalDomain (expMeasure r) := by
  rw [mem_intervalDomain_iff, cdf_expMeasure_eq hr, cdf_expMeasure_eq hr, ite_eq_left hτ₁,
    ite_eq_left (hτ₁.trans hτ.le)]
  linarith [Real.exp_lt_exp.mpr (by nlinarith : -(r * τ₂) < -(r * τ₁))]

end Helpers

/-! ### 1. Theorem 8(ii) Counterexample (`ArXiv.tex` L1052–1056) -/

section Theorem8Erratum

private lemma isLikelihoodRatioDominated_beta1_beta10 :
    IsLikelihoodRatioDominated (betaPDFReal 1 1) (betaPDFReal 10 1) := by
  rw [isLikelihoodRatioDominated_iff]
  refine ⟨betaPDFReal_nonneg zero_lt_one zero_lt_one,
    betaPDFReal_nonneg (by norm_num) zero_lt_one, fun x y hxy ↦ ?_⟩
  by_cases hx : 0 < x ∧ x < 1
  · by_cases hy : 0 < y ∧ y < 1
    · rw [betaPDFReal, betaPDFReal, betaPDFReal, betaPDFReal,
        ite_eq_left hy, ite_eq_left hx, ite_eq_left hx, ite_eq_left hy]
      simp only [sub_self, rpow_zero, mul_one, show (10 : ℝ) - 1 = 9 by norm_num]
      have hpos1 : 0 ≤ 1 / ProbabilityTheory.beta 1 1 :=
        one_div_nonneg.mpr (beta_one_right_pos' zero_lt_one).le
      have hpos10 : 0 ≤ 1 / ProbabilityTheory.beta 10 1 :=
        one_div_nonneg.mpr (beta_one_right_pos' (by norm_num)).le
      have hpow : x ^ (9 : ℝ) ≤ y ^ (9 : ℝ) := rpow_le_rpow hx.1.le hxy (by norm_num)
      nlinarith [mul_nonneg hpos1 hpos10]
    · rw [betaPDFReal, ite_eq_right hy, zero_mul]
      exact mul_nonneg (betaPDFReal_nonneg zero_lt_one zero_lt_one x)
        (betaPDFReal_nonneg (by norm_num) zero_lt_one y)
  · rw [show betaPDFReal 10 1 x = 0 from by rw [betaPDFReal, ite_eq_right hx], mul_zero]
    exact mul_nonneg (betaPDFReal_nonneg zero_lt_one zero_lt_one x)
      (betaPDFReal_nonneg (by norm_num) zero_lt_one y)

private lemma dtMrl_uniform01_eq_of_nonneg {x τ₂ : ℝ} (hx : 0 ≤ x)
    (hdom : (x, τ₂) ∈ intervalDomain (uniformMeasure 0 1)) :
    dtMrl (uniformMeasure 0 1) x τ₂ = (min τ₂ 1 - x) / 2 := by
  have _ := isProbabilityMeasure_uniformMeasure zero_lt_one
  have hx1 : x < 1 := by
    by_contra h1
    have hc1 : cdf (uniformMeasure 0 1) x = 1 := by
      rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one x,
        ite_eq_right (not_le.mpr (zero_lt_one.trans_le (not_lt.mp h1))),
        ite_eq_left (not_lt.mp h1)]
    rw [mem_intervalDomain_iff, hc1] at hdom
    linarith [cdf_le_one (uniformMeasure 0 1) τ₂]
  have hmin_gt : x < min τ₂ 1 := lt_min (lt_of_mem_intervalDomain hdom) hx1
  have hmin_le : min τ₂ 1 ≤ 1 := min_le_right _ _
  have hSmin : survivalFun (uniformMeasure 0 1) (min τ₂ 1) =
      survivalFun (uniformMeasure 0 1) τ₂ := by
    rcases le_or_gt τ₂ 1 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h.le, survivalFun_def, survivalFun_def,
        TauCeti.Probability.cdf_uniformMeasure zero_lt_one 1,
        TauCeti.Probability.cdf_uniformMeasure zero_lt_one τ₂,
        ite_eq_right (not_le.mpr zero_lt_one), ite_eq_left le_rfl,
        ite_eq_right (not_le.mpr (zero_lt_one.trans h)), ite_eq_left h.le]
  have hS0_ge1 : ∀ u ∈ Set.Ioc (min τ₂ 1) τ₂,
      survivalFun (uniformMeasure 0 1) u = survivalFun (uniformMeasure 0 1) τ₂ := fun u hu ↦ by
    rcases le_or_gt τ₂ 1 with h | h
    · exfalso; rw [min_eq_left h] at hu; linarith [hu.1, hu.2]
    · rw [min_eq_right h.le] at hu
      rw [survivalFun_def, survivalFun_def,
        TauCeti.Probability.cdf_uniformMeasure zero_lt_one u,
        TauCeti.Probability.cdf_uniformMeasure zero_lt_one τ₂,
        ite_eq_right (not_le.mpr (zero_lt_one.trans hu.1)), ite_eq_left hu.1.le,
        ite_eq_right (not_le.mpr (zero_lt_one.trans h)), ite_eq_left h.le]
  have hi_ratio := integrableOn_ratio_Ioc (uniformMeasure 0 1) x τ₂
  have hsplit : ∫ u in Set.Ioc x τ₂,
      (survivalFun (uniformMeasure 0 1) u - survivalFun (uniformMeasure 0 1) τ₂) /
        (survivalFun (uniformMeasure 0 1) x - survivalFun (uniformMeasure 0 1) τ₂) =
      ∫ u in Set.Ioc x (min τ₂ 1),
        (survivalFun (uniformMeasure 0 1) u - survivalFun (uniformMeasure 0 1) τ₂) /
          (survivalFun (uniformMeasure 0 1) x - survivalFun (uniformMeasure 0 1) τ₂) := by
    have hzero : ∫ u in Set.Ioc (min τ₂ 1) τ₂,
        (survivalFun (uniformMeasure 0 1) u - survivalFun (uniformMeasure 0 1) τ₂) /
          (survivalFun (uniformMeasure 0 1) x - survivalFun (uniformMeasure 0 1) τ₂) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by rw [hS0_ge1 u hu, sub_self, zero_div]
    rw [← Set.Ioc_union_Ioc_eq_Ioc hmin_gt.le (min_le_left τ₂ 1),
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hi_ratio.mono_set (Set.Ioc_subset_Ioc_right (min_le_left τ₂ 1)))
        (hi_ratio.mono_set (Set.Ioc_subset_Ioc_left hmin_gt.le)), hzero, add_zero]
  have hdom_min : (x, min τ₂ 1) ∈ intervalDomain (uniformMeasure 0 1) := by
    have hc1 : cdf (uniformMeasure 0 1) x = x := by
      rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one x]
      rcases hx.eq_or_lt with rfl | hxp
      · simp
      · rw [ite_eq_right (not_le.mpr hxp), ite_eq_right (not_le.mpr hx1)]; simp
    have hc2 : cdf (uniformMeasure 0 1) (min τ₂ 1) = min τ₂ 1 := by
      rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one (min τ₂ 1),
        ite_eq_right (not_le.mpr (hx.trans_lt hmin_gt))]
      split_ifs with h1
      · linarith [hmin_le]
      · simp
    rw [mem_intervalDomain_iff, hc1, hc2]
    exact hmin_gt
  rw [dtMrl_eq_integral_ratio hdom, hsplit]
  have hcongr : ∫ u in Set.Ioc x (min τ₂ 1),
      (survivalFun (uniformMeasure 0 1) u - survivalFun (uniformMeasure 0 1) τ₂) /
        (survivalFun (uniformMeasure 0 1) x - survivalFun (uniformMeasure 0 1) τ₂) =
      ∫ u in Set.Ioc x (min τ₂ 1),
        (survivalFun (uniformMeasure 0 1) u - survivalFun (uniformMeasure 0 1) (min τ₂ 1)) /
          (survivalFun (uniformMeasure 0 1) x - survivalFun (uniformMeasure 0 1) (min τ₂ 1)) :=
    setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by rw [hSmin]
  rw [hcongr, ← dtMrl_eq_integral_ratio hdom_min]
  exact dtMrl_uniformMeasure hx hmin_gt hmin_le

/-- Theorem 8(ii) (`ArXiv.tex` L1052–1056) counterexample: `X = uniformMeasure 0 1`
(`= betaMeasure 1 1`) and `Y = betaMeasure 10 1` satisfy $h_{Y,1} \le h_{X,1}$ everywhere on
$D_X \cap D_Y$ and $m_{X,1}(\cdot, \tau_2)$ decreasing in $x \ge 0$, yet `crie Y 0 1 < crie X 0 1`
(violating the printed `H(X; 0, 1) ≤ H(Y; 0, 1)`). -/
theorem erratum_thm8_ii :
    let X := uniformMeasure 0 1
    let Y := betaMeasure 10 1
    (∀ τ₁ τ₂, (τ₁, τ₂) ∈ intervalDomain X ∩ intervalDomain Y →
      genFailureRate Y (betaPDFReal 10 1) τ₁ τ₂ ≤ genFailureRate X (betaPDFReal 1 1) τ₁ τ₂) ∧
    (∀ τ₂, AntitoneOn (fun x ↦ dtMrl X x τ₂) {x | 0 ≤ x ∧ (x, τ₂) ∈ intervalDomain X}) ∧
    (0, 1) ∈ intervalDomain X ∩ intervalDomain Y ∧
    crie Y 0 1 < crie X 0 1 := by
  dsimp only
  have _ := isProbabilityMeasure_uniformMeasure zero_lt_one
  have _ := isProbabilityMeasureBeta (by norm_num : (0 : ℝ) < 10) zero_lt_one
  have hX_wd : uniformMeasure 0 1 =
      volume.withDensity fun x ↦ ENNReal.ofReal (betaPDFReal 1 1 x) := by
    rw [← betaMeasure_one_one, betaMeasure_eq_withDensity_ofReal]
  have hY_wd : betaMeasure 10 1 =
      volume.withDensity fun x ↦ ENNReal.ofReal (betaPDFReal 10 1 x) :=
    betaMeasure_eq_withDensity_ofReal 10 1
  have hX_dom : (0, 1) ∈ intervalDomain (uniformMeasure 0 1) := by
    rw [← betaMeasure_one_one]
    exact mem_intervalDomain_beta_one' zero_lt_one le_rfl zero_lt_one le_rfl
  have hY_dom : (0, 1) ∈ intervalDomain (betaMeasure 10 1) :=
    mem_intervalDomain_beta_one' (by norm_num) le_rfl zero_lt_one le_rfl
  refine ⟨fun τ₁ τ₂ h ↦ ?_, fun τ₂ x hx y hy hxy ↦ ?_, ⟨hX_dom, hY_dom⟩, ?_⟩
  · exact genFailureRate_le_of_isLikelihoodRatioDominated hY_wd
      (measurable_betaPDFReal 10 1).aemeasurable
      (ae_of_all _ (betaPDFReal_nonneg (by norm_num) zero_lt_one))
      hX_wd (measurable_betaPDFReal 1 1).aemeasurable
      (ae_of_all _ (betaPDFReal_nonneg zero_lt_one zero_lt_one))
      isLikelihoodRatioDominated_beta1_beta10 h.2 h.1
  · dsimp only
    rw [dtMrl_uniform01_eq_of_nonneg hx.1 hx.2, dtMrl_uniform01_eq_of_nonneg hy.1 hy.2]
    linarith
  · have hcrieY : crie (betaMeasure 10 1) 0 1 ≤ 1 / 11 := by
      have h1 := crie_le_dtMpl hY_dom
      rw [dtMpl_beta_one_zero_one' (by norm_num)] at h1
      linarith
    have hcrieX : crie (uniformMeasure 0 1) 0 1 = 1 / 4 := by
      rw [crie_uniformMeasure le_rfl zero_lt_one le_rfl]
      norm_num
    linarith

end Theorem8Erratum

/-! ### 2. Proposition 8 Counterexamples (`ArXiv.tex` L1078–1091) -/

section Proposition8Erratum

/-- Proposition 8 (`ArXiv.tex` L1087) misprint check: omitting the factor $m_X(\tau_2)$ in
$h_{X_e,1}(x,\tau_2)$ fails on `expMeasure (1/2)` at $(1, 2)$. -/
theorem erratum_prop8_missing_mrl_factor :
    let μ := expMeasure (1 / 2)
    genFailureRate (equilibriumMeasure μ) (equilibriumPDFReal μ) 1 2 ≠
      (meanResidualLife μ 1 - survivalFun μ 2 / survivalFun μ 1)⁻¹ := by
  dsimp only
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have _ := isProbabilityMeasure_expMeasure hr
  have h0 : expMeasure (1 / 2) (Set.Iio 0) = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr ((ae_pos_expMeasure (1 / 2)).mono fun _ hx ↦ not_lt.mpr hx.le)
  have hint : Integrable id (expMeasure (1 / 2)) :=
    (integrable_pow_expMeasure hr 1).congr (ae_of_all _ fun x ↦ by simp)
  have hmean : 0 < ∫ y, y ∂(expMeasure (1 / 2)) := by
    rw [integral_id_expMeasure hr]; norm_num
  have hdom := mem_intervalDomain_expMeasure_cmp hr zero_le_one one_lt_two
  rw [genFailureRate_equilibriumMeasure_eq h0 hint hmean zero_lt_one hdom,
    meanResidualLife_expMeasure hr zero_le_one, meanResidualLife_expMeasure hr zero_le_two,
    survivalFun_expMeasure_of_nonneg hr zero_le_one,
    survivalFun_expMeasure_of_nonneg hr zero_le_two]
  intro heq
  have hm_eq := inv_injective heq
  norm_num at hm_eq

private lemma isIFR_betaMeasure_ten : IsIFR (betaMeasure 10 1) := by
  have hc : (0 : ℝ) < 10 := by norm_num
  rw [isIFR_iff]
  intro s t δ hs hst hδ
  rcases hδ.eq_or_lt with rfl | hδ_pos
  · simp [mul_comm]
  rcases le_or_gt 1 (t + δ) with h1 | htδ
  · rw [survivalFun_beta_one_eq_of_one_le' hc h1, zero_mul]
    exact mul_nonneg (survivalFun_nonneg _ _) (survivalFun_nonneg _ _)
  · have ht1 : t < 1 := by linarith
    have hs1 : s < 1 := hst.trans_lt ht1
    have hsδ1 : s + δ < 1 := by linarith
    let φ : ℝ → ℝ := fun x ↦ Real.log (1 - (x + δ) ^ 10) - Real.log (1 - x ^ 10)
    have hD_pos : ∀ x ∈ Set.Ico 0 (1 - δ), 0 < 1 - (x + δ) ^ 10 ∧ 0 < 1 - x ^ 10 := by
      intro x hx
      have hx1 : x < 1 := by linarith [hx.2]
      have hxδ1 : x + δ < 1 := by linarith [hx.2]
      exact ⟨sub_pos.mpr (pow_lt_one₀ (by linarith [hx.1]) hxδ1 (by norm_num)),
        sub_pos.mpr (pow_lt_one₀ hx.1 hx1 (by norm_num))⟩
    have hcont : ContinuousOn φ (Set.Ico 0 (1 - δ)) := by
      refine ContinuousOn.sub ?_ ?_
      · exact (continuous_const.sub ((continuous_id.add continuous_const).pow 10)).continuousOn.log
          fun x hx ↦ (hD_pos x hx).1.ne'
      · exact (continuous_const.sub (continuous_pow 10)).continuousOn.log
          fun x hx ↦ (hD_pos x hx).2.ne'
    have hderiv_at : ∀ x ∈ Set.Ioo 0 (1 - δ),
        HasDerivAt φ ((-10 * (x + δ) ^ 9 / (1 - (x + δ) ^ 10)) -
          (-10 * x ^ 9 / (1 - x ^ 10))) x := fun x hx ↦ by
      have hp := hD_pos x ⟨hx.1.le, hx.2⟩
      have hd1 : HasDerivAt (fun z : ℝ ↦ 1 - (z + δ) ^ 10) (-10 * (x + δ) ^ 9) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_id' x).add_const δ).pow 10)).congr_deriv
          (by ring)
      have hd2 : HasDerivAt (fun z : ℝ ↦ 1 - z ^ 10) (-10 * x ^ 9) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id' x).pow 10)).congr_deriv (by ring)
      exact (hd1.log hp.1.ne').sub (hd2.log hp.2.ne')
    have hanti : AntitoneOn φ (Set.Ico 0 (1 - δ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ico 0 (1 - δ)) hcont ?_ fun x hx ↦ ?_
      · rw [interior_Ico]
        exact fun x hx ↦ (hderiv_at x hx).differentiableAt.differentiableWithinAt
      · rw [interior_Ico] at hx
        rw [(hderiv_at x hx).deriv]
        have hp := hD_pos x ⟨hx.1.le, hx.2⟩
        have hx0 : 0 ≤ x := hx.1.le
        have hnum : 10 * x ^ 9 ≤ 10 * (x + δ) ^ 9 := by gcongr; linarith [hδ_pos]
        have hden : 1 - (x + δ) ^ 10 ≤ 1 - x ^ 10 := by
          have hpow : x ^ 10 ≤ (x + δ) ^ 10 := by gcongr; linarith [hδ_pos]
          linarith
        have hfrac : 10 * x ^ 9 / (1 - x ^ 10) ≤ 10 * (x + δ) ^ 9 / (1 - (x + δ) ^ 10) :=
          div_le_div₀ (by positivity) hnum hp.1 hden
        have hid : -10 * (x + δ) ^ 9 / (1 - (x + δ) ^ 10) - -10 * x ^ 9 / (1 - x ^ 10) =
            10 * x ^ 9 / (1 - x ^ 10) - 10 * (x + δ) ^ 9 / (1 - (x + δ) ^ 10) := by ring
        linarith
    have hφ_le := hanti ⟨hs, by linarith⟩ ⟨hs.trans hst, by linarith⟩ hst
    have hSs : 0 < 1 - s ^ 10 := sub_pos.mpr (pow_lt_one₀ hs hs1 (by norm_num))
    have hSt : 0 < 1 - t ^ 10 := sub_pos.mpr (pow_lt_one₀ (hs.trans hst) ht1 (by norm_num))
    have hSsδ : 0 < 1 - (s + δ) ^ 10 :=
      sub_pos.mpr (pow_lt_one₀ (by linarith) hsδ1 (by norm_num))
    have hStδ : 0 < 1 - (t + δ) ^ 10 :=
      sub_pos.mpr (pow_lt_one₀ (by linarith) htδ (by norm_num))
    have hlog_le : Real.log ((1 - (t + δ) ^ 10) / (1 - t ^ 10)) ≤
        Real.log ((1 - (s + δ) ^ 10) / (1 - s ^ 10)) := by
      dsimp only [φ] at hφ_le
      rw [Real.log_div hStδ.ne' hSt.ne', Real.log_div hSsδ.ne' hSs.ne']
      exact hφ_le
    have hquot : (1 - (t + δ) ^ 10) / (1 - t ^ 10) ≤ (1 - (s + δ) ^ 10) / (1 - s ^ 10) := by
      have h1 := Real.exp_le_exp.mpr hlog_le
      rwa [Real.exp_log (div_pos hStδ hSt), Real.exp_log (div_pos hSsδ hSs)] at h1
    rw [div_le_div_iff₀ hSt hSs] at hquot
    rw [survivalFun_betaMeasure_one hc (by linarith) htδ.le,
      survivalFun_betaMeasure_one hc hs hs1.le,
      survivalFun_betaMeasure_one hc (by linarith) hsδ1.le,
      survivalFun_betaMeasure_one hc (hs.trans hst) ht1.le]
    simpa only [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hquot

private lemma survivalFun_equilibrium_beta10 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    survivalFun (equilibriumMeasure (betaMeasure 10 1)) x =
      1 - (11 / 10 : ℝ) * x + (1 / 10 : ℝ) * x ^ 11 := by
  have hc : (0 : ℝ) < 10 := by norm_num
  have _ := isProbabilityMeasureBeta hc zero_lt_one
  have h0 := betaMeasure_one_Iio_zero' hc
  have hint' : Integrable id (betaMeasure 10 1) :=
    (integrable_pow_betaMeasure (α := 10) (β := 1) hc zero_lt_one 1).congr
      (ae_of_all _ fun x ↦ by simp)
  have hmean_eq : ∫ y, y ∂(betaMeasure 10 1) = 10 / 11 := by
    rw [integral_id_betaMeasure hc zero_lt_one]; norm_num
  have hmean : 0 < ∫ y, y ∂(betaMeasure 10 1) := by rw [hmean_eq]; norm_num
  have hsplit : ∫ u in Set.Ioi x, survivalFun (betaMeasure 10 1) u =
      ∫ u in Set.Ioc x 1, (1 - u ^ 10) := by
    have hz : ∫ u in Set.Ioi (1 : ℝ), survivalFun (betaMeasure 10 1) u = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦
        survivalFun_beta_one_eq_of_one_le' hc (mem_Ioi.mp hu).le
    have hcongr : ∫ u in Set.Ioc x 1, survivalFun (betaMeasure 10 1) u =
        ∫ u in Set.Ioc x 1, (1 - u ^ 10) :=
      setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
        rw [survivalFun_betaMeasure_one hc (hx0.trans hu.1.le) hu.2,
          show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [← Set.Ioc_union_Ioi_eq_Ioi hx1, setIntegral_union Set.Ioc_disjoint_Ioi_same
      measurableSet_Ioi (integrableOn_survivalFun_Ioc _ x 1) (integrableOn_survivalFun_Ioi hint' 1),
      hz, add_zero, hcongr]
  have hint_poly : ∫ u in Set.Ioc x 1, (1 - u ^ 10 : ℝ) = (1 - x) - (1 - x ^ 11) / 11 := by
    rw [← intervalIntegral.integral_of_le hx1]
    have hd : ∀ u ∈ Set.uIcc x 1, HasDerivAt (fun z : ℝ ↦ z - z ^ 11 / 11) (1 - u ^ 10) u :=
      fun u _ ↦ ((hasDerivAt_id' u).sub (((hasDerivAt_id' u).pow 11).div_const 11)).congr_deriv
        (by simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub (continuous_pow 10)).intervalIntegrable x 1)]
    ring
  rw [survivalFun_equilibriumMeasure h0 hint' hmean hx0, hsplit, hint_poly, hmean_eq]
  ring

private lemma cre_equilibrium_beta10_eq_crie :
    let ν := equilibriumMeasure (betaMeasure 10 1)
    IsProbabilityMeasure ν ∧ (0, 1) ∈ intervalDomain ν ∧ crie ν 0 1 = cre ν := by
  have hc : (0 : ℝ) < 10 := by norm_num
  have _ := isProbabilityMeasureBeta hc zero_lt_one
  have h0 := betaMeasure_one_Iio_zero' hc
  have hint' : Integrable id (betaMeasure 10 1) :=
    (integrable_pow_betaMeasure (α := 10) (β := 1) hc zero_lt_one 1).congr
      (ae_of_all _ fun x ↦ by simp)
  have hmean : 0 < ∫ y, y ∂(betaMeasure 10 1) := by
    rw [integral_id_betaMeasure hc zero_lt_one]; norm_num
  have hprob := (equilibriumMeasure_eq_withDensity_ofReal h0 hint' hmean).1
  have hS0 : survivalFun (equilibriumMeasure (betaMeasure 10 1)) 0 = 1 := by
    rw [survivalFun_equilibrium_beta10 le_rfl zero_le_one]; norm_num
  have hS1 : survivalFun (equilibriumMeasure (betaMeasure 10 1)) 1 = 0 := by
    rw [survivalFun_equilibrium_beta10 zero_le_one le_rfl]; norm_num
  have hdom : (0, 1) ∈ intervalDomain (equilibriumMeasure (betaMeasure 10 1)) := by
    rw [mem_intervalDomain_iff]
    rw [survivalFun_def] at hS0 hS1
    linarith
  exact ⟨hprob, hdom, crie_zero_one_eq_cre _ hS0 hS1 hdom⟩

/-- Proposition 8 (`ArXiv.tex` L1078–1091) counterexample: `μ = betaMeasure 10 1` satisfies
`IsIFR μ` and $h_{\mu,1}(\cdot, \tau_2)$ increasing on $[0, \tau_2)$ for all $\tau_2 \le 1$, yet
both the truncated and untruncated inequalities fail: `crie μ 0 1 < crie (equilibriumMeasure μ) 0 1`
and `cre μ < cre (equilibriumMeasure μ)`. -/
theorem erratum_prop8_truncated_and_untruncated :
    let μ := betaMeasure 10 1
    IsIFR μ ∧
    (∀ τ₂ ≤ 1, MonotoneOn (fun x ↦ genFailureRate μ (betaPDFReal 10 1) x τ₂) (Set.Ico 0 τ₂)) ∧
    crie μ 0 1 < crie (equilibriumMeasure μ) 0 1 ∧
    cre μ < cre (equilibriumMeasure μ) := by
  dsimp only
  have hc : (0 : ℝ) < 10 := by norm_num
  have _ := isProbabilityMeasureBeta hc zero_lt_one
  obtain ⟨hprob_e, hdom_e, heq_e⟩ := cre_equilibrium_beta10_eq_crie
  have hS0 : survivalFun (equilibriumMeasure (betaMeasure 10 1)) 0 = 1 := by
    rw [survivalFun_equilibrium_beta10 le_rfl zero_le_one]; norm_num
  have hS1 : survivalFun (equilibriumMeasure (betaMeasure 10 1)) 1 = 0 := by
    rw [survivalFun_equilibrium_beta10 zero_le_one le_rfl]; norm_num
  have hμ_ub : crie (betaMeasure 10 1) 0 1 ≤ 1 / 11 := by
    have h1 := crie_le_dtMpl (mem_intervalDomain_beta_one' hc le_rfl zero_lt_one le_rfl)
    rw [dtMpl_beta_one_zero_one' hc] at h1
    linarith
  have hμ_cre : crie (betaMeasure 10 1) 0 1 = cre (betaMeasure 10 1) :=
    crie_beta_one_zero_one_eq_cre' hc
  set ν := equilibriumMeasure (betaMeasure 10 1)
  have hprod_int : IntegrableOn (fun x ↦ survivalFun ν x * cdf ν x) (Set.Ioc 0 1) :=
    (integrableOn_Ioc_bdd (C := 1) ((measurable_survivalFun ν).mul
      (monotone_cdf ν).measurable).aestronglyMeasurable fun x _ ↦
        ⟨mul_nonneg (survivalFun_nonneg ν x) (cdf_nonneg ν x), by
          nlinarith [survivalFun_nonneg ν x, survivalFun_le_one ν x,
            cdf_nonneg ν x, cdf_le_one ν x]⟩)
  have hpt : ∀ x ∈ Set.Ioc (0 : ℝ) (10 / 11),
      (1 - (11 / 10 : ℝ) * x) * x ≤ survivalFun ν x * cdf ν x := fun x hx ↦ by
    have hx1 : x ≤ 1 := hx.2.trans (by norm_num)
    have hS_ge : 1 - (11 / 10 : ℝ) * x ≤ survivalFun ν x := by
      dsimp only [ν]; rw [survivalFun_equilibrium_beta10 hx.1.le hx1]
      linarith [pow_nonneg hx.1.le 11]
    have hF_ge : x ≤ cdf ν x := by
      have hS := survivalFun_equilibrium_beta10 hx.1.le hx1
      change survivalFun ν x = _ at hS
      rw [survivalFun_def] at hS
      have hxpow : x ^ 11 ≤ x := by
        simpa only [pow_one] using pow_le_pow_of_le_one hx.1.le hx1 (by norm_num : 1 ≤ 11)
      linarith
    exact mul_le_mul hS_ge hF_ge hx.1.le (survivalFun_nonneg ν x)
  have hint_poly : ∫ x in Set.Ioc (0 : ℝ) (10 / 11), (1 - (11 / 10 : ℝ) * x) * x = 50 / 363 := by
    rw [← intervalIntegral.integral_of_le (by norm_num)]
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (10 / 11),
        HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2 - 11 / 30 * z ^ 3) ((1 - (11 / 10 : ℝ) * x) * x) x :=
      fun x _ ↦ ((((hasDerivAt_id' x).pow 2).div_const 2).sub
        (((hasDerivAt_id' x).pow 3).const_mul (11 / 30))).congr_deriv (by simp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((continuous_const.sub (continuous_const.mul continuous_id)).mul
        continuous_id).intervalIntegrable 0 (10 / 11))]
    norm_num
  have hlb_50 : (50 / 363 : ℝ) ≤ crie ν 0 1 := by
    have htr := integral_survivalFun_mul_cdf_truncIntervalMeasure_le_crie hdom_e
    have hsub := setIntegral_mono_set hprod_int (ae_restrict_of_forall_mem measurableSet_Ioc
      fun x _ ↦ mul_nonneg (survivalFun_nonneg ν x) (cdf_nonneg ν x))
      (Eventually.of_forall (Set.Ioc_subset_Ioc_right (by norm_num : (10 / 11 : ℝ) ≤ 1)))
    have hcongr_tr : ∫ x in Set.Ioc 0 1,
        survivalFun (truncIntervalMeasure ν 0 1) x * cdf (truncIntervalMeasure ν 0 1) x =
        ∫ x in Set.Ioc 0 1, survivalFun ν x * cdf ν x :=
      setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
        have hS_eq : survivalFun (truncIntervalMeasure ν 0 1) x = survivalFun ν x := by
          rw [survivalFun_truncIntervalMeasure_of_mem_Icc hdom_e ⟨hx.1.le, hx.2⟩]
          simp only [hS0, hS1, sub_zero, div_one]
        have hcdf_eq : (cdf (truncIntervalMeasure ν 0 1) x : ℝ) = cdf ν x := by
          have hs1 := survivalFun_def (truncIntervalMeasure ν 0 1) x
          have hs2 := survivalFun_def ν x
          linarith
        rw [hS_eq, hcdf_eq]
    have hmono_poly : ∫ x in Set.Ioc (0 : ℝ) (10 / 11), (1 - (11 / 10 : ℝ) * x) * x ≤
        ∫ x in Set.Ioc (0 : ℝ) (10 / 11), survivalFun ν x * cdf ν x :=
      setIntegral_mono_on
        ((by fun_prop : ContinuousOn (fun x : ℝ ↦ (1 - (11 / 10 : ℝ) * x) * x)
          (Set.Icc 0 (10 / 11))).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (hprod_int.mono_set (Set.Ioc_subset_Ioc_right (by norm_num))) measurableSet_Ioc hpt
    linarith
  exact ⟨isIFR_betaMeasure_ten, fun _ hτ₂ ↦ monotoneOn_genFailureRate_betaMeasure_one (by norm_num)
    hτ₂, by linarith, by linarith⟩

end Proposition8Erratum

/-! ### 3. Proposition 9 & Theorem 8(i) Counterexample (`ArXiv.tex` L1047–1050, L1100–1107) -/

section Proposition9Erratum

private noncomputable def g4 (u : ℝ) : ℝ :=
  u * ((1 - u) + (1 - u) ^ 2 / 2 + (1 - u) ^ 3 / 3 + (1 - u) ^ 4 / 4)

private lemma g4_le_negMulLog {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : g4 u ≤ Real.negMulLog u := by
  rcases hu0.eq_or_lt with rfl | hup
  · simp [g4]
  · set v := 1 - u
    have hv0 : 0 ≤ v := by linarith
    have hv1 : v < 1 := by linarith
    let k : ℝ → ℝ := fun t ↦ -Real.log (1 - t) - (t + t ^ 2 / 2 + t ^ 3 / 3 + t ^ 4 / 4)
    have hcont : ContinuousOn k (Set.Ico 0 1) := by
      refine ContinuousOn.sub ?_ (by fun_prop)
      exact ((continuous_const.sub continuous_id).continuousOn.log
        fun t ht ↦ by change 1 - t ≠ 0; linarith [ht.2]).neg
    have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt k ((1 - t)⁻¹ - (1 + t + t ^ 2 + t ^ 3)) t := fun t ht ↦ by
      have h1 : HasDerivAt (fun z : ℝ ↦ -Real.log (1 - z)) (1 - t)⁻¹ t := by
        have hd := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).log
          (by linarith [ht.2] : 1 - t ≠ 0)
        exact (hd.neg.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
          (by simp [neg_div, one_div])
      have h2 : HasDerivAt (fun z : ℝ ↦ z + z ^ 2 / 2 + z ^ 3 / 3 + z ^ 4 / 4)
          (1 + t + t ^ 2 + t ^ 3) t := by
        have d1 := hasDerivAt_id' t
        have d2 := ((hasDerivAt_id' t).pow 2).div_const 2
        have d3 := ((hasDerivAt_id' t).pow 3).div_const 3
        have d4 := ((hasDerivAt_id' t).pow 4).div_const 4
        exact (((d1.add d2).add d3).add d4).congr_deriv (by simp)
      exact h1.sub h2
    have hmono : MonotoneOn k (Set.Ico 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) hcont ?_ fun t ht ↦ ?_
      · rw [interior_Ico]
        exact fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt
      · rw [interior_Ico] at ht
        rw [(hderiv t ht).deriv]
        have h1t : 0 < 1 - t := sub_pos.mpr ht.2
        have hid : (1 - t)⁻¹ - (1 + t + t ^ 2 + t ^ 3) = t ^ 4 / (1 - t) := by
          field_simp [h1t.ne']; ring
        rw [hid]
        exact div_nonneg (pow_nonneg ht.1.le 4) h1t.le
    have hk0 : k 0 = 0 := by simp [k]
    have hkv := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hv0, hv1⟩ hv0
    rw [hk0] at hkv
    have hlog : v + v ^ 2 / 2 + v ^ 3 / 3 + v ^ 4 / 4 ≤ -Real.log u := by
      dsimp only [k] at hkv
      have huv : 1 - v = u := by dsimp [v]; ring
      rw [huv] at hkv
      linarith
    rw [g4, Real.negMulLog_def]
    dsimp only
    rw [show -u * Real.log u = u * (-Real.log u) by ring]
    exact mul_le_mul_of_nonneg_left hlog hu0

private lemma concaveOn_g4 : ConcaveOn ℝ (Set.Icc 0 1) g4 := by
  let g4' : ℝ → ℝ := fun u ↦
    -1 + (1 - u) + (1 - u) ^ 2 / 2 + (1 - u) ^ 3 / 3 + 5 * (1 - u) ^ 4 / 4
  let g4'' : ℝ → ℝ := fun u ↦ -1 - (1 - u) - (1 - u) ^ 2 - 5 * (1 - u) ^ 3
  have hd1 : ∀ u : ℝ, HasDerivAt g4 (g4' u) u := fun u ↦ by
    have h1u : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) u :=
      ((hasDerivAt_id' u).neg.const_add 1).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ sub_eq_add_neg 1 z)
    have hp1 := h1u
    have hp2 := ((h1u.pow 2).div_const 2)
    have hp3 := ((h1u.pow 3).div_const 3)
    have hp4 := ((h1u.pow 4).div_const 4)
    have hg_eq : g4 = fun z ↦
        z * ((1 - z) + (1 - z) ^ 2 / 2 + (1 - z) ^ 3 / 3 + (1 - z) ^ 4 / 4) := rfl
    rw [hg_eq]
    refine ((hasDerivAt_id' u).mul (((hp1.add hp2).add hp3).add hp4)).congr_deriv ?_
    simp only [g4', Pi.add_apply, Pi.pow_apply]
    ring
  have hderiv_eq : deriv g4 = g4' := funext fun u ↦ (hd1 u).deriv
  have hd2 : ∀ u : ℝ, HasDerivAt g4' (g4'' u) u := fun u ↦ by
    have h1u : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) u :=
      ((hasDerivAt_id' u).neg.const_add 1).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ sub_eq_add_neg 1 z)
    have hp2 := ((h1u.pow 2).div_const 2)
    have hp3 := ((h1u.pow 3).div_const 3)
    have hp4 := (((h1u.pow 4).const_mul 5).div_const 4)
    refine ((((hasDerivAt_const u (-1 : ℝ)).add h1u).add hp2).add hp3).add hp4 |>.congr_deriv ?_
    dsimp only [g4'']
    ring
  refine concaveOn_of_deriv2_nonpos (convex_Icc 0 1)
    (fun u _ ↦ (hd1 u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hd1 u).differentiableAt.differentiableWithinAt)
    (by rw [hderiv_eq]; exact fun u _ ↦ (hd2 u).differentiableAt.differentiableWithinAt)
    fun u hu ↦ ?_
  rw [interior_Icc] at hu
  change deriv (deriv g4) u ≤ 0
  rw [hderiv_eq, (hd2 u).deriv]
  dsimp only [g4'']
  have h1u : 0 ≤ 1 - u := by linarith [hu.2]
  nlinarith [pow_nonneg h1u 2, pow_nonneg h1u 3]

private lemma g4_min_le_of_mem_Icc {y₁ y₂ y : ℝ} (hy₁ : y₁ ∈ Set.Icc (0 : ℝ) 1)
    (hy₂ : y₂ ∈ Set.Icc (0 : ℝ) 1) (h1y : y₁ ≤ y) (hy2 : y ≤ y₂) :
    min (g4 y₁) (g4 y₂) ≤ g4 y := by
  rcases h1y.eq_or_lt with rfl | _
  · exact min_le_left _ _
  rcases hy2.eq_or_lt with rfl | _
  · exact min_le_right _ _
  have hne : y₂ - y₁ ≠ 0 := by linarith
  set t := (y - y₁) / (y₂ - y₁)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hcomb : (1 - t) • y₁ + t • y₂ = y := by
    simp only [smul_eq_mul, t]; field_simp [hne]; ring
  have hc := concaveOn_g4.2 hy₁ hy₂ (by linarith : 0 ≤ 1 - t) ht0 (by ring : (1 - t) + t = 1)
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hc
  have hm : min (g4 y₁) (g4 y₂) ≤ (1 - t) * g4 y₁ + t * g4 y₂ := by
    calc min (g4 y₁) (g4 y₂)
        = (1 - t) * min (g4 y₁) (g4 y₂) + t * min (g4 y₁) (g4 y₂) := by ring
      _ ≤ (1 - t) * g4 y₁ + t * g4 y₂ :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith))
            (mul_le_mul_of_nonneg_left (min_le_right _ _) ht0)
  exact hm.trans hc

private lemma negMulLog_one_sub_le_taylor3 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.negMulLog (1 - t) ≤ t - t ^ 2 / 2 - t ^ 3 / 6 := by
  rcases ht1.eq_or_lt with rfl | ht_lt
  · simp; norm_num
  let h1 : ℝ → ℝ := fun z ↦ -z - z ^ 2 / 2 - Real.log (1 - z)
  have hc1 : ContinuousOn h1 (Set.Ico 0 1) :=
    (by fun_prop : ContinuousOn (fun z : ℝ ↦ -z - z ^ 2 / 2) _).sub
      ((continuous_const.sub continuous_id).continuousOn.log
        fun z hz ↦ by change 1 - z ≠ 0; linarith [hz.2])
  have hd1 : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt h1 (-1 - z + (1 - z)⁻¹) z := fun z hz ↦ by
    have d0 : HasDerivAt (fun w : ℝ ↦ -w - w ^ 2 / 2) (-1 - z) z :=
      ((hasDerivAt_id' z).neg.sub (((hasDerivAt_id' z).pow 2).div_const 2)).congr_deriv (by simp)
    have dlog : HasDerivAt (fun w : ℝ ↦ Real.log (1 - w)) (-(1 - z)⁻¹) z := by
      have hd := ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id' z)).log
        (by linarith [hz.2] : 1 - z ≠ 0)
      simpa [neg_div] using hd
    exact (d0.sub dlog).congr_deriv (by ring)
  have h1_nonneg : ∀ z ∈ Set.Ico (0 : ℝ) 1, 0 ≤ h1 z := by
    have hm1 : MonotoneOn h1 (Set.Ico 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) hc1 ?_ fun z hz ↦ ?_
      · rw [interior_Ico]
        exact fun z hz ↦ (hd1 z hz).differentiableAt.differentiableWithinAt
      · rw [interior_Ico] at hz
        rw [(hd1 z hz).deriv]
        have h1z : 0 < 1 - z := sub_pos.mpr hz.2
        rw [show -1 - z + (1 - z)⁻¹ = z ^ 2 / (1 - z) by field_simp [h1z.ne']; ring]
        exact div_nonneg (sq_nonneg z) h1z.le
    intro z hz
    have h0 := hm1 ⟨le_rfl, zero_lt_one⟩ hz hz.1
    simpa [h1] using h0
  let h : ℝ → ℝ := fun z ↦ (z - z ^ 2 / 2 - z ^ 3 / 6) - Real.negMulLog (1 - z)
  have hcont : ContinuousOn h (Set.Ico 0 1) :=
    (by fun_prop : ContinuousOn (fun z : ℝ ↦ z - z ^ 2 / 2 - z ^ 3 / 6) _).sub
      (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id)).continuousOn
  have hd : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt h (h1 z) z := fun z hz ↦ by
    have dp : HasDerivAt (fun w : ℝ ↦ w - w ^ 2 / 2 - w ^ 3 / 6) (1 - z - z ^ 2 / 2) z :=
      (((hasDerivAt_id' z).sub (((hasDerivAt_id' z).pow 2).div_const 2)).sub
        (((hasDerivAt_id' z).pow 3).div_const 6)).congr_deriv (by simp; ring)
    have dl : HasDerivAt (fun w : ℝ ↦ -(1 - w) * Real.log (1 - w))
        (Real.log (1 - z) + 1) z := by
      have d1 : HasDerivAt (fun w : ℝ ↦ -(1 - w)) 1 z := by
        have dsub : HasDerivAt (fun w : ℝ ↦ w - 1) 1 z :=
          ((hasDerivAt_id' z).sub (hasDerivAt_const z (1 : ℝ))).congr_deriv (by simp)
        exact dsub.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by ring)
      have d2 : HasDerivAt (fun w : ℝ ↦ Real.log (1 - w)) (-(1 - z)⁻¹) z := by
        have hd' := ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id' z)).log
          (by linarith [hz.2] : 1 - z ≠ 0)
        simpa [neg_div] using hd'
      refine (d1.mul d2).congr_deriv ?_
      have h1z : 1 - z ≠ 0 := by linarith [hz.2]
      field_simp [h1z]
    have heq : h = fun w ↦ (w - w ^ 2 / 2 - w ^ 3 / 6) - (-(1 - w) * Real.log (1 - w)) :=
      funext fun w ↦ by dsimp only [h]; rw [Real.negMulLog_def]
    rw [heq]
    exact (dp.sub dl).congr_deriv (by dsimp only [h1]; ring)
  have hm : MonotoneOn h (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) hcont ?_ fun z hz ↦ ?_
    · rw [interior_Ico]
      exact fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt
    · rw [interior_Ico] at hz
      rw [(hd z hz).deriv]
      exact h1_nonneg z ⟨hz.1.le, hz.2⟩
  have hht := hm ⟨le_rfl, zero_lt_one⟩ ⟨ht0, ht_lt⟩ ht0
  have hh0 : h 0 = 0 := by simp [h]
  rw [hh0] at hht
  dsimp only [h] at hht
  linarith

private noncomputable def Snu10 (x : ℝ) : ℝ :=
  (1 / 20 : ℝ) * (1 - x ^ 10) / (1 - (1 - 1 / 20 : ℝ) * (1 - x ^ 10))

private lemma Snu10_eq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    survivalFun (propOddsMeasure (betaMeasure 10 1) (betaPDFReal 10 1) (1 / 20)) x = Snu10 x := by
  have hc : (0 : ℝ) < 10 := by norm_num
  have _ := isProbabilityMeasureBeta hc zero_lt_one
  rw [survivalFun_propOddsMeasure (betaMeasure_eq_withDensity_ofReal 10 1)
    (measurable_betaPDFReal 10 1).aemeasurable
    (ae_of_all _ (betaPDFReal_nonneg hc zero_lt_one)) (by norm_num) (by norm_num) x,
    survivalFun_betaMeasure_one hc hx0 hx1,
    show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Snu10]

private noncomputable def propOddsLB : List ℝ → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => min (g4 (Snu10 a)) (g4 (Snu10 b)) * (b - a) + propOddsLB (b :: rest)

private lemma propOddsLB_le_integral (ν : Measure ℝ)
    (hS_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1, survivalFun ν x = Snu10 x) :
    ∀ pts : List ℝ, pts.Pairwise (· ≤ ·) → (∀ p ∈ pts, p ∈ Set.Icc (0 : ℝ) 1) →
      propOddsLB pts ≤ ∫ x in Set.Ioc (0 : ℝ) 1, Real.negMulLog (survivalFun ν x) := by
  intro pts hpair hmem
  have hint : IntegrableOn (fun x ↦ Real.negMulLog (survivalFun ν x)) (Set.Ioc 0 1) :=
    integrableOn_Ioc_bdd (C := 1)
      (Real.continuous_negMulLog.measurable.comp (measurable_survivalFun ν)).aestronglyMeasurable
      fun x _ ↦ ⟨Real.negMulLog_nonneg (survivalFun_nonneg ν x) (survivalFun_le_one ν x),
        (Real.negMulLog_le_one_sub_self (survivalFun_nonneg ν x)).trans (by
          linarith [survivalFun_nonneg ν x])⟩
  have hrec : ∀ l : List ℝ, l.Pairwise (· ≤ ·) → (∀ p ∈ l, p ∈ Set.Icc (0 : ℝ) 1) →
      ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      (∀ p ∈ l, a ≤ p ∧ p ≤ b) →
      propOddsLB l ≤ ∫ x in Set.Ioc a b, Real.negMulLog (survivalFun ν x) := by
    intro l
    induction l with
    | nil =>
        intro _ _ a b _ _ _
        simp only [propOddsLB]
        exact setIntegral_nonneg measurableSet_Ioc fun x _ ↦
          Real.negMulLog_nonneg (survivalFun_nonneg ν x) (survivalFun_le_one ν x)
    | cons u rest ih =>
        cases rest with
        | nil =>
            intro _ _ a b _ _ _
            simp only [propOddsLB]
            exact setIntegral_nonneg measurableSet_Ioc fun x _ ↦
              Real.negMulLog_nonneg (survivalFun_nonneg ν x) (survivalFun_le_one ν x)
        | cons v tail =>
            intro hp hm a b ha hb hsub
            rw [List.pairwise_cons] at hp
            have huv : u ≤ v := hp.1 v List.mem_cons_self
            have hau : a ≤ u := (hsub u List.mem_cons_self).1
            have hvb : v ≤ b := (hsub v (List.mem_cons_of_mem u List.mem_cons_self)).2
            have hu_mem := hm u List.mem_cons_self
            have hv_mem := hm v (List.mem_cons_of_mem u List.mem_cons_self)
            have hstep : min (g4 (Snu10 u)) (g4 (Snu10 v)) * (v - u) ≤
                ∫ x in Set.Ioc u v, Real.negMulLog (survivalFun ν x) := by
              have hc := setIntegral_mono_on
                (integrableOn_const (hs := measure_Ioc_lt_top.ne)
                  (C := min (g4 (Snu10 u)) (g4 (Snu10 v))))
                (hint.mono_set (Set.Ioc_subset_Ioc hu_mem.1 hv_mem.2)) measurableSet_Ioc
                fun x hx ↦ ?_
              · simpa only [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le huv,
                  mul_comm (v - u)] using hc
              · have hx01 : x ∈ Set.Icc (0 : ℝ) 1 :=
                  ⟨hu_mem.1.trans hx.1.le, hx.2.trans hv_mem.2⟩
                have hSu : survivalFun ν u ∈ Set.Icc (0 : ℝ) 1 :=
                  ⟨survivalFun_nonneg ν u, survivalFun_le_one ν u⟩
                have hSv : survivalFun ν v ∈ Set.Icc (0 : ℝ) 1 :=
                  ⟨survivalFun_nonneg ν v, survivalFun_le_one ν v⟩
                have hgm := g4_min_le_of_mem_Icc hSv hSu
                  (antitone_survivalFun ν hx.2) (antitone_survivalFun ν hx.1.le)
                rw [min_comm, hS_eq u hu_mem, hS_eq v hv_mem] at hgm
                exact hgm.trans (g4_le_negMulLog (survivalFun_nonneg ν x) (survivalFun_le_one ν x))
            have htail := ih hp.2 (fun p hp' ↦ hm p (List.mem_cons_of_mem u hp')) v b hv_mem hb
              fun p hp' ↦ by
                have hp_cons := List.mem_cons_of_mem u hp'
                have hv_le : v ≤ p := by
                  rcases List.mem_cons.mp hp' with rfl | htl
                  · exact le_rfl
                  · exact (List.pairwise_cons.mp hp.2).1 p htl
                exact ⟨hv_le, (hsub p hp_cons).2⟩
            have hi_sub : IntegrableOn (fun x ↦ Real.negMulLog (survivalFun ν x)) (Set.Ioc a b) :=
              hint.mono_set (Set.Ioc_subset_Ioc ha.1 hb.2)
            have hi_ab : ∫ x in Set.Ioc u b, Real.negMulLog (survivalFun ν x) ≤
                ∫ x in Set.Ioc a b, Real.negMulLog (survivalFun ν x) :=
              setIntegral_mono_set hi_sub (ae_restrict_of_forall_mem measurableSet_Ioc fun x _ ↦
                Real.negMulLog_nonneg (survivalFun_nonneg ν x) (survivalFun_le_one ν x))
                (Eventually.of_forall (Set.Ioc_subset_Ioc_left hau))
            have hunion : ∫ x in Set.Ioc u b, Real.negMulLog (survivalFun ν x) =
                (∫ x in Set.Ioc u v, Real.negMulLog (survivalFun ν x)) +
                  ∫ x in Set.Ioc v b, Real.negMulLog (survivalFun ν x) := by
              rw [← Set.Ioc_union_Ioc_eq_Ioc huv hvb]
              exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
                (hint.mono_set (Set.Ioc_subset_Ioc hu_mem.1 hv_mem.2))
                (hint.mono_set (Set.Ioc_subset_Ioc hv_mem.1 hb.2))
            rw [propOddsLB]
            linarith
  exact hrec pts hpair hmem 0 1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ hmem

/-- Proposition 9 & Theorem 8(i) (`ArXiv.tex` L1047–1050, L1100–1107) sensitivity counterexample:
`μ = betaMeasure 10 1` (`IsIFR`, decreasing $m_{X,1}$) vs its proportional-odds tilt
`ν = propOddsMeasure μ (betaPDFReal 10 1) (1 / 20)` satisfy $h_{\mu,1} \le h_{\nu,1}$ everywhere
on $D_\mu \cap D_\nu$, yet `crie μ 0 1 < crie ν 0 1` and `cre μ < cre ν`, showing MRL
monotonicity (`IsIMRL` / increasing $m_{X,1}$) cannot be omitted (while global truncated increasing
$m_{X,1}(\cdot, \tau_2)$ up to $\tau_2$ is itself vacuous by `not_monotoneOn_dtMrl_of_continuous`).
-/
theorem erratum_prop9_and_thm8_i :
    let μ := betaMeasure 10 1
    let ν := propOddsMeasure μ (betaPDFReal 10 1) (1 / 20)
    (0, 1) ∈ intervalDomain μ ∩ intervalDomain ν ∧
    (∀ x τ₂, (x, τ₂) ∈ intervalDomain μ ∩ intervalDomain ν →
      genFailureRate μ (betaPDFReal 10 1) x τ₂ ≤
        genFailureRate ν (propOddsPDFReal μ (betaPDFReal 10 1) (1 / 20)) x τ₂) ∧
    crie μ 0 1 < crie ν 0 1 ∧
    cre μ < cre ν := by
  dsimp only
  have hc : (0 : ℝ) < 10 := by norm_num
  have _ := isProbabilityMeasureBeta hc zero_lt_one
  have hμ := betaMeasure_eq_withDensity_ofReal 10 1
  have hfm : AEMeasurable (betaPDFReal 10 1) := (measurable_betaPDFReal 10 1).aemeasurable
  have hfnn : 0 ≤ᵐ[volume] betaPDFReal 10 1 := ae_of_all _ (betaPDFReal_nonneg hc zero_lt_one)
  have _ : IsProbabilityMeasure (propOddsMeasure (betaMeasure 10 1) (betaPDFReal 10 1) (1 / 20)) :=
    isProbabilityMeasure_propOddsMeasure hμ hfm hfnn (by norm_num) (by norm_num)
  set μ := betaMeasure 10 1
  set ν := propOddsMeasure μ (betaPDFReal 10 1) (1 / 20)
  have hSν0 : survivalFun ν 0 = 1 := by
    rw [Snu10_eq le_rfl zero_le_one, Snu10]; norm_num
  have hSν1 : survivalFun ν 1 = 0 := by
    rw [Snu10_eq zero_le_one le_rfl, Snu10]; norm_num
  have hdom_μ : (0, 1) ∈ intervalDomain μ :=
    mem_intervalDomain_beta_one' hc le_rfl zero_lt_one le_rfl
  have hdom_ν : (0, 1) ∈ intervalDomain ν := by
    rw [mem_intervalDomain_iff]
    rw [survivalFun_def] at hSν0 hSν1
    linarith
  have hμ_ub : cre μ ≤ 442 / 7161 := by
    rw [← crie_beta_one_zero_one_eq_cre' hc, crie_def]
    have hS0 : survivalFun μ 0 = 1 := by
      rw [survivalFun_betaMeasure_one hc le_rfl zero_le_one]; norm_num
    have hS1 : survivalFun μ 1 = 0 := by
      rw [survivalFun_betaMeasure_one hc zero_le_one le_rfl]; norm_num
    have hpt : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
        Real.negMulLog ((survivalFun μ x - survivalFun μ 1) / (survivalFun μ 0 - survivalFun μ 1)) ≤
          x ^ 10 - x ^ 20 / 2 - x ^ 30 / 6 := fun x hx ↦ by
      simp only [hS0, hS1, sub_zero, div_one]
      rw [survivalFun_betaMeasure_one hc hx.1.le hx.2,
        show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h10 := negMulLog_one_sub_le_taylor3 (pow_nonneg hx.1.le 10)
        (pow_le_one₀ hx.1.le hx.2)
      simpa only [← pow_mul] using h10
    have hint_poly : ∫ x in Set.Ioc (0 : ℝ) 1, (x ^ 10 - x ^ 20 / 2 - x ^ 30 / 6 : ℝ) =
        442 / 7161 := by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun z : ℝ ↦ z ^ 11 / 11 - z ^ 21 / 42 - z ^ 31 / 186)
            (x ^ 10 - x ^ 20 / 2 - x ^ 30 / 6) x := fun x _ ↦
        ((((hasDerivAt_id' x).pow 11).div_const 11).sub
          (((hasDerivAt_id' x).pow 21).div_const 42)).sub
          (((hasDerivAt_id' x).pow 31).div_const 186) |>.congr_deriv (by simp; ring)
      have hc_poly : Continuous (fun x : ℝ ↦ x ^ 10 - x ^ 20 / 2 - x ^ 30 / 6) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc_poly.intervalIntegrable 0 1)]
      norm_num
    have hm := setIntegral_mono_on (integrableOn_crie_integrand hdom_μ)
      ((by fun_prop : ContinuousOn (fun x : ℝ ↦ x ^ 10 - x ^ 20 / 2 - x ^ 30 / 6)
        (Set.Icc 0 1)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      measurableSet_Ioc hpt
    linarith
  have hcrie_ν_eq_cre : crie ν 0 1 = cre ν := crie_zero_one_eq_cre ν hSν0 hSν1 hdom_ν
  have hν_lb : (442 / 7161 : ℝ) < cre ν := by
    let pts : List ℝ := [1 / 2, 5 / 8, 7 / 10, 3 / 4, 4 / 5, 17 / 20, 9 / 10, 19 / 20]
    have hpair : pts.Pairwise (· ≤ ·) := by
      dsimp only [pts]; repeat' (constructor <;> [norm_num; skip])
      exact List.Pairwise.nil
    have hmem : ∀ p ∈ pts, p ∈ Set.Icc (0 : ℝ) 1 := by
      intro p hp; dsimp only [pts] at hp
      rcases List.mem_cons.mp hp with rfl | hp; · norm_num
      rcases List.mem_cons.mp hp with rfl | hp; · norm_num
      rcases List.mem_cons.mp hp with rfl | hp; · norm_num
      rcases List.mem_cons.mp hp with rfl | hp; · norm_num
      rcases List.mem_cons.mp hp with rfl | hp; · norm_num
      rcases List.mem_cons.mp hp with rfl | hp; · norm_num
      rcases List.mem_cons.mp hp with rfl | hp; · norm_num
      rcases List.mem_cons.mp hp with rfl | hp; · norm_num
      cases hp
    have hlb := propOddsLB_le_integral ν (fun x hx ↦ Snu10_eq hx.1 hx.2) pts hpair hmem
    have hnum : (442 / 7161 : ℝ) < propOddsLB pts := by
      dsimp only [pts, propOddsLB, g4, Snu10]
      norm_num
    rw [← hcrie_ν_eq_cre, crie_def]
    have hcongr : ∫ x in Set.Ioc 0 1,
        Real.negMulLog ((survivalFun ν x - survivalFun ν 1) / (survivalFun ν 0 - survivalFun ν 1)) =
        ∫ x in Set.Ioc 0 1, Real.negMulLog (survivalFun ν x) :=
      setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by
        simp only [hSν0, hSν1, sub_zero, div_one]
    linarith
  refine ⟨⟨hdom_μ, hdom_ν⟩, fun x τ₂ h ↦ ?_, ?_, ?_⟩
  · exact genFailureRate_le_propOddsMeasure hμ hfm hfnn (by norm_num) (by norm_num)
      (betaPDFReal_nonneg hc zero_lt_one x) h.1
  · rw [crie_beta_one_zero_one_eq_cre' hc, hcrie_ν_eq_cre]; linarith
  · linarith

end Proposition9Erratum

end Papers.arxiv_2603_16037
