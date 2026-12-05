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

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Cdf
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Counterexamples for Section 5 Monotonicity and Bounds

Compiling counterexamples under standard Lean axioms for published claims in Section 5 of
Chadjiconstantinidis and Bozikas (`arXiv:2603.16037`):

1. **Theorem 10 (`ArXiv.tex` L1279–1312)**: increasing convex $\varphi(x) = x^3 + x/100$ on
   $[0, \infty)$ maps the `IsDCRIE` law `uniformMeasure 0 1` to a non-`IsDCRIE` distribution.
2. **Theorem 11 & Corollary 10 (`ArXiv.tex` L1315–1338)**: `expMeasure 1` violates the DCRIE
   bound $H \ge 1 / h_{X,1}$ at $(0, 1)$, and `lomaxMeasure 1 1` is locally `IsICRIEOn` on
   $[0, 1]$ at $\tau_2 = 100000$ while violating $H \le 1 / h_{X,1}$ at $(0, 100000)$.
-/

public section

namespace Papers.arxiv_2603_16037

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Theorem 10 Convex Transformation Counterexample (`ArXiv.tex` L1279–1312) -/

section Theorem10Erratum

private lemma integral_pow_mul_log_zero_one (n : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ n * Real.log x = -(1 : ℝ) / ((n : ℝ) + 1) ^ 2 := by
  let F : ℝ → ℝ := fun x ↦ x ^ (n + 1) / ((n : ℝ) + 1) * (Real.log x - 1 / ((n : ℝ) + 1))
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hi_log : IntervalIntegrable (fun x : ℝ ↦ x ^ n * Real.log x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hlog := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1))
    refine hlog.norm.mono'
      ((continuous_pow n).measurable.mul Real.measurable_log).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hx.1.le n)]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hx.1.le hx.2)
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (x ^ n * Real.log x) x := fun x hx ↦ by
    have hd1 : HasDerivAt (fun z : ℝ ↦ z ^ (n + 1) / ((n : ℝ) + 1)) (x ^ n) x := by
      have hp := ((hasDerivAt_id' x).pow (n + 1)).div_const ((n : ℝ) + 1)
      refine hp.congr_deriv ?_
      simp [hn1]
    have hd2 : HasDerivAt (fun z : ℝ ↦ Real.log z - 1 / ((n : ℝ) + 1)) x⁻¹ x :=
      (Real.hasDerivAt_log hx.1.ne').sub_const _
    refine (hd1.mul hd2).congr_deriv ?_
    have hpow : x ^ (n + 1) * x⁻¹ = x ^ n := by
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ hx.1.ne', mul_one]
    have hmul : x ^ (n + 1) / ((n : ℝ) + 1) * x⁻¹ = x ^ n / ((n : ℝ) + 1) := by
      rw [div_mul_eq_mul_div, hpow]
    rw [hmul]; ring
  have hlim0 : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ),
        F x = (x ^ n / ((n : ℝ) + 1)) * (x * Real.log x) - x ^ (n + 1) / ((n : ℝ) + 1) ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with x _
      dsimp only [F]; rw [pow_succ]; field_simp [hn1]
    have hlim_rhs : Tendsto (fun x : ℝ ↦
        (x ^ n / ((n : ℝ) + 1)) * (x * Real.log x) - x ^ (n + 1) / ((n : ℝ) + 1) ^ 2)
        (𝓝 (0 : ℝ)) (𝓝 0) := by
      have hmul_log : Tendsto (fun x : ℝ ↦ x * Real.log x) (𝓝 0) (𝓝 0) := by
        simpa only [zero_mul] using Real.continuous_mul_log.tendsto 0
      have h1 : Tendsto (fun x : ℝ ↦ x ^ n / ((n : ℝ) + 1)) (𝓝 0) (𝓝 (0 ^ n / ((n : ℝ) + 1))) :=
        ((continuous_pow n).div_const _).tendsto 0
      have h2 : Tendsto (fun x : ℝ ↦ x ^ (n + 1) / ((n : ℝ) + 1) ^ 2) (𝓝 0) (𝓝 0) := by
        convert ((continuous_pow (n + 1)).div_const (((n : ℝ) + 1) ^ 2)).tendsto 0
        simp
      simpa only [mul_zero, sub_zero] using (h1.mul hmul_log).sub h2
    exact (hlim_rhs.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun _ h ↦ h.symm)
  have hlim1 : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 (-(1 : ℝ) / ((n : ℝ) + 1) ^ 2)) := by
    have hc : ContinuousWithinAt F (Set.Iio 1) 1 := by
      refine (((continuous_pow (n + 1)).div_const _).continuousWithinAt).mul ?_
      exact ((Real.continuousAt_log (by norm_num)).continuousWithinAt).sub continuousWithinAt_const
    have hval : F 1 = -(1 : ℝ) / ((n : ℝ) + 1) ^ 2 := by
      dsimp only [F]; simp only [one_pow, Real.log_one, zero_sub]; field_simp [hn1]
    simpa only [hval] using hc.tendsto
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv hi_log hlim0
    hlim1]
  ring

/-- Theorem 10 (`ArXiv.tex` L1279–1312) counterexample: `μ = uniformMeasure 0 1` is `IsDCRIE`, and
`φ x = x^3 + x / 100` is strictly increasing, continuous, $C^1$ with continuous derivative, and
convex on $[0, ∞)$, yet `μ.map φ` is NOT `IsDCRIE` (`dtMrl < crie` at $(0, 101/100)$). -/
theorem erratum_thm10_convex_not_dcrie :
    let μ := uniformMeasure 0 1
    let φ : ℝ → ℝ := fun x ↦ x ^ 3 + x / 100
    let φ' : ℝ → ℝ := fun x ↦ 3 * x ^ 2 + 1 / 100
    IsDCRIE μ ∧ StrictMono φ ∧ ConvexOn ℝ (Set.Ici 0) φ ∧ Continuous φ' ∧
      (∀ x, HasDerivAt φ (φ' x) x) ∧ ¬ IsDCRIE (μ.map φ) := by
  dsimp only
  have _ := isProbabilityMeasure_uniformMeasure zero_lt_one
  have _ : NullSingletonClass (uniformMeasure 0 1) := ⟨fun x ↦ by
    rw [TauCeti.Probability.uniformMeasure_eq_withDensity,
      withDensity_apply _ (measurableSet_singleton x)]
    simp⟩
  let φ : ℝ → ℝ := fun x ↦ x ^ 3 + x / 100
  let φ' : ℝ → ℝ := fun x ↦ 3 * x ^ 2 + 1 / 100
  have hφ_mono : StrictMono φ := fun x y hxy ↦
    add_lt_add (Odd.strictMono_pow (by decide : Odd 3) hxy) (by linarith)
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_deriv : ∀ x, HasDerivAt φ (φ' x) x := fun x ↦
    (((hasDerivAt_id' x).pow 3).add ((hasDerivAt_id' x).div_const 100)).congr_deriv
      (by simp [φ'])
  have hφ_conv : ConvexOn ℝ (Set.Ici 0) φ :=
    ((convexOn_pow 3).add ((convexOn_id (convex_Ici 0)).smul
      (by norm_num : (0 : ℝ) ≤ 1 / 100))).congr fun x _ ↦ by dsimp [φ]; ring
  have hφ_surj : Surjective φ := by
    intro y
    let M : ℝ := max 1 (100 * |y|)
    have hM1 : 1 ≤ M := le_max_left _ _
    have hMy : 100 * |y| ≤ M := le_max_right _ _
    have hbot : φ (-M) ≤ y := by
      have h1 : (-M) ^ 3 ≤ 0 := by
        have hM0 : 0 ≤ M := by linarith
        nlinarith [sq_nonneg M]
      have h2 : -M / 100 ≤ -|y| := by linarith
      dsimp only [φ]
      linarith [neg_abs_le y]
    have htop : y ≤ φ M := by
      have h1 : 0 ≤ M ^ 3 := by positivity
      have h2 : |y| ≤ M / 100 := by linarith
      dsimp only [φ]
      linarith [le_abs_self y]
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hφ_cont.continuousOn
      ⟨hbot, htop⟩
    exact ⟨x, hx⟩
  let e : ℝ ≃o ℝ := hφ_mono.orderIsoOfSurjective φ hφ_surj
  let φ_inv : ℝ → ℝ := e.symm
  have hleft : LeftInverse φ_inv φ := e.left_inv
  have hright : RightInverse φ_inv φ := e.right_inv
  have hinv0 : φ_inv 0 = 0 := by simpa [φ] using hleft 0
  have hinv101 : φ_inv (101 / 100) = 1 := by
    simpa [φ, show (1 : ℝ) ^ 3 + 1 / 100 = 101 / 100 by norm_num] using hleft 1
  have hc_map : ∀ y : ℝ,
      cdf ((uniformMeasure 0 1).map φ) y = cdf (uniformMeasure 0 1) (φ_inv y) := by
    intro y
    have _ : IsProbabilityMeasure ((uniformMeasure 0 1).map φ) :=
      (Measure.isProbabilityMeasure_map_iff hφ_cont.aemeasurable).mpr inferInstance
    have hpre : φ ⁻¹' Set.Iic y = Set.Iic (φ_inv y) := Set.ext fun x ↦ by
      simp only [mem_preimage, mem_Iic]
      calc φ x ≤ y ↔ φ x ≤ φ (φ_inv y) := by rw [hright y]
        _ ↔ x ≤ φ_inv y := hφ_mono.le_iff_le
    rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def,
      Measure.map_apply hφ_cont.measurable measurableSet_Iic, hpre]
  have hdom : (0, (101 / 100 : ℝ)) ∈ intervalDomain ((uniformMeasure 0 1).map φ) := by
    rw [mem_intervalDomain_iff, hc_map, hc_map, hinv0, hinv101,
      TauCeti.Probability.cdf_uniformMeasure zero_lt_one 0,
      TauCeti.Probability.cdf_uniformMeasure zero_lt_one 1]
    norm_num
  have h0_unif : (uniformMeasure 0 1) (Set.Iio 0) = 0 := by
    have _ := isProbabilityMeasure_uniformMeasure zero_lt_one
    rw [← measureReal_eq_zero_iff (measure_ne_top _ _)]
    have hle := measureReal_mono (μ := uniformMeasure 0 1) (Iio_subset_Iic_self (a := (0 : ℝ)))
    rw [← cdf_eq_real, TauCeti.Probability.cdf_uniformMeasure zero_lt_one 0, ite_eq_left le_rfl]
      at hle
    exact le_antisymm hle measureReal_nonneg
  have hcrie_val : crie ((uniformMeasure 0 1).map φ) 0 (101 / 100) = 41 / 150 := by
    rw [crie_map_eq_integral_deriv h0_unif (hφ_mono.strictMonoOn (Set.Ici 0))
      hφ_cont.continuousOn hφ_cont.measurable (le_of_eq hinv0.symm) (hright 0)
      (by rw [hinv101]; norm_num) (hright (101 / 100))
      (fun x _ ↦ (hφ_deriv x).hasDerivWithinAt),
      hinv0, hinv101, ← intervalIntegral.integral_of_le zero_le_one]
    have hS0 : survivalFun (uniformMeasure 0 1) 0 = 1 := by
      rw [survivalFun_def, TauCeti.Probability.cdf_uniformMeasure zero_lt_one 0]; norm_num
    have hS1 : survivalFun (uniformMeasure 0 1) 1 = 0 := by
      rw [survivalFun_def, TauCeti.Probability.cdf_uniformMeasure zero_lt_one 1]; norm_num
    have hcongr1 : ∫ x in (0 : ℝ)..1,
        φ' x * Real.negMulLog
          ((survivalFun (uniformMeasure 0 1) x - survivalFun (uniformMeasure 0 1) 1) /
            (survivalFun (uniformMeasure 0 1) 0 - survivalFun (uniformMeasure 0 1) 1)) =
        ∫ x in (0 : ℝ)..1, φ' x * Real.negMulLog (1 - x) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ ?_)
      rw [uIoc_of_le zero_le_one] at hx
      rcases hx.2.eq_or_lt with rfl | hx2
      · simp only [hS0, hS1, sub_zero, sub_self, zero_div, Real.negMulLog_zero, mul_zero]
      · simp only [hS0, hS1, sub_zero, div_one, survivalFun_def,
          TauCeti.Probability.cdf_uniformMeasure zero_lt_one x,
          ite_eq_right (not_le.mpr hx.1), ite_eq_right (not_le.mpr hx2)]
    rw [hcongr1]
    have hsub : ∫ x in (0 : ℝ)..1, φ' x * Real.negMulLog (1 - x) =
        ∫ u in (0 : ℝ)..1, φ' (1 - u) * Real.negMulLog u := by
      have h := (intervalIntegral.integral_comp_sub_left
        (fun x ↦ φ' x * Real.negMulLog (1 - x)) 1 (a := 0) (b := 1)).symm
      simpa only [sub_zero, sub_self, sub_sub_cancel] using h
    rw [hsub]
    have hlog := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1))
    have hi1 : IntervalIntegrable (fun u : ℝ ↦ u ^ 1 * Real.log u) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine hlog.norm.mono'
        ((continuous_pow 1).measurable.mul Real.measurable_log).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [pow_one, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg hu.1.le]
      exact mul_le_of_le_one_left (abs_nonneg _) hu.2
    have hi2 : IntervalIntegrable (fun u : ℝ ↦ u ^ 2 * Real.log u) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine hlog.norm.mono'
        ((continuous_pow 2).measurable.mul Real.measurable_log).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u)]
      exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hu.1.le hu.2)
    have hi3 : IntervalIntegrable (fun u : ℝ ↦ u ^ 3 * Real.log u) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine hlog.norm.mono'
        ((continuous_pow 3).measurable.mul Real.measurable_log).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hu.1.le 3)]
      exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hu.1.le hu.2)
    have hexp : (fun u : ℝ ↦ φ' (1 - u) * Real.negMulLog u) =
        fun u ↦ (-(301 / 100 : ℝ) * (u ^ 1 * Real.log u) + 6 * (u ^ 2 * Real.log u)) +
          (-3 : ℝ) * (u ^ 3 * Real.log u) := by
      ext u; dsimp only [φ']; rw [Real.negMulLog_def]; dsimp; ring
    rw [hexp, intervalIntegral.integral_add ((hi1.const_mul _).add (hi2.const_mul _))
        (hi3.const_mul _),
      intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      integral_pow_mul_log_zero_one 1, integral_pow_mul_log_zero_one 2,
      integral_pow_mul_log_zero_one 3]
    norm_num
  have hdtMrl_val : dtMrl ((uniformMeasure 0 1).map φ) 0 (101 / 100) = 51 / 200 := by
    have _ : IsProbabilityMeasure ((uniformMeasure 0 1).map φ) :=
      (Measure.isProbabilityMeasure_map_iff hφ_cont.aemeasurable).mpr inferInstance
    have hIoc1 : ((uniformMeasure 0 1).map φ) (Set.Ioc 0 (101 / 100)) = 1 := by
      rw [← ENNReal.toReal_eq_one_iff, ← measureReal_def,
        Measure.measureReal_Ioc_eq_cdf_sub _ (by norm_num), hc_map, hc_map, hinv0, hinv101,
        TauCeti.Probability.cdf_uniformMeasure zero_lt_one 0,
        TauCeti.Probability.cdf_uniformMeasure zero_lt_one 1]
      norm_num
    have htrunc : truncIntervalMeasure ((uniformMeasure 0 1).map φ) 0 (101 / 100) =
        (uniformMeasure 0 1).map φ := by
      rw [truncIntervalMeasure_def, ProbabilityTheory.cond, hIoc1, inv_one, one_smul]
      refine Measure.restrict_eq_self_of_ae_mem ?_
      rw [ae_iff]
      have hc0 : ((uniformMeasure 0 1).map φ).real (Set.Ioc 0 (101 / 100))ᶜ = 0 := by
        rw [probReal_compl_eq_one_sub measurableSet_Ioc, measureReal_def, hIoc1]; norm_num
      rwa [← measureReal_eq_zero_iff (measure_ne_top _ _)]
    have hmean : dtMean ((uniformMeasure 0 1).map φ) 0 (101 / 100) = 51 / 200 := by
      have himap : ∫ x : ℝ, x ∂((uniformMeasure 0 1).map φ) = ∫ x : ℝ, φ x ∂(uniformMeasure 0 1) :=
        integral_map hφ_cont.aemeasurable (continuous_id.aestronglyMeasurable :
          AEStronglyMeasurable (fun x : ℝ ↦ x) _)
      rw [dtMean_def, htrunc, himap,
        TauCeti.Probability.integral_uniformMeasure zero_le_one, sub_zero, inv_one, one_smul]
      have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun z : ℝ ↦ z ^ 4 / 4 + z ^ 2 / 200) (φ x) x := fun x _ ↦
        ((((hasDerivAt_id' x).pow 4).div_const 4).add
          (((hasDerivAt_id' x).pow 2).div_const 200)).congr_deriv (by dsimp [φ]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hφ_cont.intervalIntegrable 0 1)]
      norm_num
    linarith [dtMean_eq_add_dtMrl hdom]
  refine ⟨?_, hφ_mono, hφ_conv, by fun_prop, hφ_deriv, fun hdcrie ↦ ?_⟩
  · rw [← betaMeasure_one_one]
    exact isDCRIE_betaMeasure_one le_rfl
  · have _ : IsProbabilityMeasure ((uniformMeasure 0 1).map φ) :=
      (Measure.isProbabilityMeasure_map_iff hφ_cont.aemeasurable).mpr inferInstance
    have _ : NullSingletonClass ((uniformMeasure 0 1).map φ) := ⟨fun y ↦ by
      rw [Measure.map_apply hφ_cont.measurable (measurableSet_singleton y),
        show φ ⁻¹' {y} = {φ_inv y} from Set.ext fun x ↦
          ⟨fun hx ↦ (hleft x).symm.trans (congrArg φ_inv hx),
           fun hx ↦ (congrArg φ hx).trans (hright y)⟩]
      rw [TauCeti.Probability.uniformMeasure_eq_withDensity,
        withDensity_apply _ (measurableSet_singleton _)]
      simp⟩
    have h0 : ((uniformMeasure 0 1).map φ) (Set.Iio 0) = 0 := by
      rw [Measure.map_apply hφ_cont.measurable measurableSet_Iio,
        show φ ⁻¹' Set.Iio 0 = Set.Iio 0 from Set.ext fun x ↦ by
          change φ x < 0 ↔ x < 0
          conv_lhs => rw [show (0 : ℝ) = φ 0 by simp [φ]]
          exact hφ_mono.lt_iff_lt]
      rw [measure_eq_zero_iff_ae_notMem, ← betaMeasure_one_one]
      filter_upwards [ae_mem_Ioo_betaMeasure 1 1] with x hx
      exact not_lt.mpr hx.1.le
    have hinv_cont : Continuous φ_inv :=
      (show Monotone φ_inv from fun y₁ y₂ hy ↦ hφ_mono.le_iff_le.mp
        (by rw [hright y₁, hright y₂]; exact hy)).continuous_of_surjective hleft.surjective
    have hderiv_cdf : ∀ t > 0, (∃ τ₂, (t, τ₂) ∈ intervalDomain ((uniformMeasure 0 1).map φ)) →
        HasDerivAt (cdf ((uniformMeasure 0 1).map φ)) (1 / φ' (φ_inv t)) t ∧
          0 < 1 / φ' (φ_inv t) := by
      intro t ht ⟨τ₂, hτ₂⟩
      have hx0 : 0 < φ_inv t := hφ_mono.lt_iff_lt.mp (by rw [hright t]; simpa [φ] using ht)
      have hx1 : φ_inv t < 1 := by
        by_contra h1
        have hlt1 := hτ₂
        rw [mem_intervalDomain_iff, hc_map, hc_map] at hlt1
        have hc1 : cdf (uniformMeasure 0 1) (φ_inv t) = 1 := by
          rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one (φ_inv t),
            ite_eq_right (not_le.mpr (zero_lt_one.trans_le (not_lt.mp h1))),
            ite_eq_left (not_lt.mp h1)]
        linarith [cdf_le_one (uniformMeasure 0 1) (φ_inv τ₂)]
      have hφ'_pos : 0 < φ' (φ_inv t) := by dsimp [φ']; positivity
      have hinv_d : HasDerivAt φ_inv (φ' (φ_inv t))⁻¹ t :=
        HasDerivAt.of_local_left_inverse hinv_cont.continuousAt (hφ_deriv (φ_inv t))
          hφ'_pos.ne' (Eventually.of_forall hright)
      have hcdf_d : HasDerivAt (cdf (uniformMeasure 0 1)) 1 (φ_inv t) :=
        (hasDerivAt_id' (φ_inv t)).congr_of_eventuallyEq
          (eventually_of_mem (Ioo_mem_nhds hx0 hx1) fun x hx ↦ by
            simp only [TauCeti.Probability.cdf_uniformMeasure zero_lt_one x,
              ite_eq_right (not_le.mpr hx.1), ite_eq_right (not_le.mpr hx.2), sub_zero,
              div_one])
      have hcomp := (hcdf_d.comp t hinv_d).congr_of_eventuallyEq (Eventually.of_forall hc_map)
      refine ⟨hcomp.congr_deriv (by simp [one_div]), by positivity⟩
    have hle := (isDCRIE_iff_crie_le_dtMrl h0 hderiv_cdf).mp hdcrie 0 (101 / 100) hdom
    linarith

end Theorem10Erratum

/-! ### 2. Theorem 11 & Corollary 10 Counterexamples (`ArXiv.tex` L1315–1338) -/

section Theorem11AndCor10Errata

private lemma expMeasure_eq_withDensity_ofReal_mono {r : ℝ} :
    expMeasure r = volume.withDensity fun x ↦ ENNReal.ofReal (exponentialPDFReal r x) := by
  rw [TauCeti.Probability.expMeasure_eq_withDensity]; rfl

/-- Theorem 11 & Corollary 10 DCRIE branch (`ArXiv.tex` L1315–1338) counterexample:
`expMeasure 1` is `IsDCRIE`, yet `crie (expMeasure 1) 0 1 < (genFailureRate ... 0 1)⁻¹`
(violating the printed `H(X; τ₁, τ₂) ≥ 1 / h_{X,1}(τ₁, τ₂)`). -/
theorem erratum_thm11_cor10_dcrie :
    IsDCRIE (expMeasure 1) ∧
    (0, 1) ∈ intervalDomain (expMeasure 1) ∧
    crie (expMeasure 1) 0 1 < (genFailureRate (expMeasure 1) (exponentialPDFReal 1) 0 1)⁻¹ := by
  have _ := isProbabilityMeasure_expMeasure zero_lt_one
  have hdom : (0, 1) ∈ intervalDomain (expMeasure 1) := by
    rw [mem_intervalDomain_iff, cdf_expMeasure_eq zero_lt_one, cdf_expMeasure_eq zero_lt_one,
      ite_eq_left le_rfl, ite_eq_left zero_le_one]
    linarith [Real.exp_lt_exp.mpr (by norm_num : -(1 * (1 : ℝ)) < -(1 * 0))]
  have hcrie_le : crie (expMeasure 1) 0 1 ≤ dtMrl (expMeasure 1) 0 1 :=
    crie_le_dtMrl_of_antitoneOn_dtMrl expMeasure_eq_withDensity_ofReal_mono
      (measurable_exponentialPDFReal 1).aemeasurable
      (ae_of_all _ (exponentialPDFReal_nonneg zero_lt_one)) hdom
      ((antitoneOn_dtMrl_expMeasure zero_lt_one).mono fun x hx ↦ hx)
  set a : ℝ := Real.exp (-1)
  have ha_pos : 0 < a := Real.exp_pos (-1)
  have ha_lt1 : a < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h1a : 0 < 1 - a := sub_pos.mpr ha_lt1
  have hS0 : survivalFun (expMeasure 1) 0 = 1 := by
    rw [survivalFun_expMeasure_of_nonneg zero_lt_one le_rfl, mul_zero, Real.exp_zero]
  have hS1 : survivalFun (expMeasure 1) 1 = a := by
    rw [survivalFun_expMeasure_of_nonneg zero_lt_one zero_le_one, neg_one_mul]
  have hdt_val : dtMrl (expMeasure 1) 0 1 = (1 - 2 * a) / (1 - a) := by
    rw [dtMrl_eq_integral_ratio hdom, hS0, hS1, integral_div,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hcongr : ∫ x in (0 : ℝ)..1, (survivalFun (expMeasure 1) x - a) =
        ∫ x in (0 : ℝ)..1, (Real.exp (-x) - a) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le zero_le_one] at hx
        rw [survivalFun_expMeasure_of_nonneg zero_lt_one hx.1, neg_one_mul]
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun z : ℝ ↦ -Real.exp (-z) - a * z)
        (Real.exp (-x) - a) x := fun x _ ↦
      ((((hasDerivAt_id' x).neg.exp).neg).sub ((hasDerivAt_id' x).const_mul a)).congr_deriv
        (by simp)
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp continuous_neg).sub continuous_const |>.intervalIntegrable 0 1)]
    simp only [neg_zero, Real.exp_zero, mul_zero, sub_zero, mul_one]
    have he1 : Real.exp (-1) = a := rfl
    rw [he1]; field_simp [h1a.ne']; ring
  have hgfr_inv : (genFailureRate (expMeasure 1) (exponentialPDFReal 1) 0 1)⁻¹ = 1 - a := by
    have hf0 : exponentialPDFReal 1 0 = 1 := by
      have h := exponentialPDF_of_nonneg (r := (1 : ℝ)) le_rfl
      rw [exponentialPDF, ENNReal.ofReal_eq_ofReal_iff (exponentialPDFReal_nonneg zero_lt_one 0)
        (by norm_num)] at h
      simpa using h
    rw [genFailureRate_def, hf0, hS0, hS1, one_div, inv_inv]
  have hlt : (1 - 2 * a) / (1 - a) < 1 - a := by
    rw [div_lt_iff₀ h1a]
    nlinarith [sq_pos_of_pos h1a, sq_pos_of_pos ha_pos]
  exact ⟨isDCRIE_expMeasure zero_lt_one, hdom, by linarith⟩

private lemma lomax1_survivalFun {x : ℝ} (hx : 0 ≤ x) :
    survivalFun (lomaxMeasure 1 1) x = 1 / (1 + x) := by
  simpa only [rpow_one, add_comm] using survivalFun_lomaxMeasure zero_lt_one zero_lt_one hx

private lemma lomax1_mem_intervalDomain {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (t, (100000 : ℝ)) ∈ intervalDomain (lomaxMeasure 1 1) := by
  have _ := isProbabilityMeasure_lomaxMeasure zero_lt_one zero_lt_one
  have hSt := lomax1_survivalFun ht.1
  have hS100 := lomax1_survivalFun (by norm_num : (0 : ℝ) ≤ 100000)
  rw [survivalFun_def] at hSt hS100
  rw [mem_intervalDomain_iff]
  have : 1 / (100001 : ℝ) < 1 / (1 + t) := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith [ht.1])]
    linarith [ht.2]
  linarith

private lemma lomax1_integral_bounds {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    2 < (∫ x in Set.Ioc t 100000,
        (survivalFun (lomaxMeasure 1 1) x - survivalFun (lomaxMeasure 1 1) 100000) /
          (survivalFun (lomaxMeasure 1 1) t - survivalFun (lomaxMeasure 1 1) 100000)) ∧
    ∫ x in Set.Ioc t 100000,
        ((survivalFun (lomaxMeasure 1 1) x - survivalFun (lomaxMeasure 1 1) 100000) /
          (survivalFun (lomaxMeasure 1 1) t - survivalFun (lomaxMeasure 1 1) 100000)) *
        (Real.log
          ((survivalFun (lomaxMeasure 1 1) x - survivalFun (lomaxMeasure 1 1) 100000) /
            (survivalFun (lomaxMeasure 1 1) t - survivalFun (lomaxMeasure 1 1) 100000)) + 1) ≤
      0 := by
  have _ := isProbabilityMeasure_lomaxMeasure zero_lt_one zero_lt_one
  let μ := lomaxMeasure 1 1
  have hdom := lomax1_mem_intervalDomain ht
  let U : ℝ → ℝ := fun x ↦
    (survivalFun μ x - survivalFun μ 100000) / (survivalFun μ t - survivalFun μ 100000)
  have hU_int : IntegrableOn U (Set.Ioc t 100000) := integrableOn_ratio_Ioc μ t 100000
  have hU_log_int : IntegrableOn (fun x ↦ -(U x * (Real.log (U x) + 1))) (Set.Ioc t 100000) := by
    have heq : (fun x ↦ -(U x * (Real.log (U x) + 1))) = fun x ↦ Real.negMulLog (U x) - U x := by
      ext x; rw [Real.negMulLog_def]; dsimp; ring
    rw [heq]
    exact (integrableOn_crie_integrand hdom).sub hU_int
  have hden_ge : (99999 / 200002 : ℝ) ≤ survivalFun μ t - survivalFun μ 100000 := by
    change (99999 / 200002 : ℝ) ≤
      survivalFun (lomaxMeasure 1 1) t - survivalFun (lomaxMeasure 1 1) 100000
    rw [lomax1_survivalFun ht.1, lomax1_survivalFun (by norm_num)]
    have hle : (1 / 2 : ℝ) ≤ 1 / (1 + t) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith [ht.1])]; linarith [ht.2]
    linarith
  have hden_le : survivalFun μ t - survivalFun μ 100000 ≤ 1 := by
    change survivalFun (lomaxMeasure 1 1) t - survivalFun (lomaxMeasure 1 1) 100000 ≤ 1
    linarith [survivalFun_le_one (lomaxMeasure 1 1) t, survivalFun_nonneg (lomaxMeasure 1 1) 100000]
  have hden_pos : 0 < survivalFun μ t - survivalFun μ 100000 := by linarith
  have he_lt : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have he4 : Real.exp 4 < 50000 / 501 := by
    rw [show (4 : ℝ) = ↑(4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    have h1 : (Real.exp 1) ^ 4 < (2.72 : ℝ) ^ 4 := by gcongr
    linarith [show (2.72 : ℝ) ^ 4 < 50000 / 501 by norm_num]
  have hlog4 : 4 < Real.log (50000 / 501) := (Real.lt_log_iff_exp_lt (by norm_num)).mpr he4
  have he5 : Real.exp 5 < 250 := by
    rw [show (5 : ℝ) = ↑(5 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    have h1 : (Real.exp 1) ^ 5 < (2.72 : ℝ) ^ 5 := by gcongr
    linarith [show (2.72 : ℝ) ^ 5 < 250 by norm_num]
  have hS100 : survivalFun μ 100000 = 1 / 100001 := by
    simpa only [show (1 : ℝ) + 100000 = 100001 by norm_num] using
      @lomax1_survivalFun 100000 (by norm_num)
  have hU_500_49999 : ∀ x ∈ Set.Ioc (500 : ℝ) 49999,
      1 / (2 * (1 + x)) ≤ U x ∧ U x ≤ 1 / 250 := fun x hx ↦ by
    have hx0 : 0 ≤ x := by linarith [hx.1]
    have hSx : survivalFun μ x = 1 / (1 + x) := by
      change survivalFun (lomaxMeasure 1 1) x = _
      exact lomax1_survivalFun hx0
    have hnum_lb : 1 / (2 * (1 + x)) ≤ survivalFun μ x - survivalFun μ 100000 := by
      rw [hSx, hS100, div_sub_div _ _ (by linarith) (by norm_num),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hx.2]
    have hlb : 1 / (2 * (1 + x)) ≤ U x := by
      dsimp only [U]
      rw [le_div_iff₀ hden_pos]
      exact (mul_le_of_le_one_right (by positivity) hden_le).trans hnum_lb
    have hnum_ub : survivalFun μ x - survivalFun μ 100000 ≤ 1 / 501 - 1 / 100001 := by
      rw [hSx, hS100]
      have : 1 / (1 + x) ≤ 1 / 501 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith [hx.1]
      linarith
    have hub : U x ≤ 1 / 250 := by
      dsimp only [U]
      rw [div_le_iff₀ hden_pos]
      have h1 : (1 / 501 - 1 / 100001 : ℝ) ≤ (1 / 250) * (99999 / 200002) := by norm_num
      exact hnum_ub.trans (h1.trans (mul_le_mul_of_nonneg_left hden_ge (by norm_num)))
    exact ⟨hlb, hub⟩
  have hc_inv : ContinuousOn (fun x : ℝ ↦ (1 : ℝ) / (2 * (1 + x))) (Set.Icc 500 49999) :=
    continuousOn_const.div (continuousOn_const.mul (continuousOn_const.add continuousOn_id))
      fun x hx ↦ by change 2 * (1 + x) ≠ 0; linarith [hx.1]
  have hint_log500 : ∫ x in Set.Ioc (500 : ℝ) 49999, (1 / (2 * (1 + x)) : ℝ) =
      (1 / 2) * Real.log (50000 / 501) := by
    rw [← intervalIntegral.integral_of_le (by norm_num)]
    have hc : ∀ x ∈ Set.uIcc (500 : ℝ) 49999,
        HasDerivAt (fun z : ℝ ↦ (1 / 2) * Real.log (1 + z)) (1 / (2 * (1 + x))) x := fun x hx ↦ by
      rw [uIcc_of_le (by norm_num)] at hx
      have h1x : 1 + x ≠ 0 := by linarith [hx.1]
      refine (((hasDerivAt_id' x).const_add (1 : ℝ)).log h1x |>.const_mul (1 / 2)).congr_deriv ?_
      simp [div_eq_mul_inv, mul_comm]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hc (by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by norm_num)]
      exact hc_inv)]
    rw [← mul_sub, ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have hsub500 : Set.Ioc (500 : ℝ) 49999 ⊆ Set.Ioc t 100000 :=
    Set.Ioc_subset_Ioc (ht.2.trans (by norm_num)) (by norm_num)
  have h1a : 2 < ∫ x in Set.Ioc t 100000, U x := by
    have hpos_U : ∀ x ∈ Set.Ioc t 100000, 0 ≤ U x := fun x hx ↦
      (ratio_mem_Icc hdom ⟨hx.1.le, hx.2⟩).1
    have hm1 : ∫ x in Set.Ioc (500 : ℝ) 49999, 1 / (2 * (1 + x)) ≤
        ∫ x in Set.Ioc (500 : ℝ) 49999, U x :=
      setIntegral_mono_on (hc_inv.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (hU_int.mono_set hsub500) measurableSet_Ioc fun x hx ↦ (hU_500_49999 x hx).1
    have hm2 : ∫ x in Set.Ioc (500 : ℝ) 49999, U x ≤ ∫ x in Set.Ioc t 100000, U x :=
      setIntegral_mono_set hU_int (ae_restrict_of_forall_mem measurableSet_Ioc hpos_U)
        (Eventually.of_forall hsub500)
    linarith
  have ht6 : t ≤ 6 := ht.2.trans (by norm_num)
  have hsub_t6 : Set.Ioc t 6 ⊆ Set.Ioc t 100000 := Set.Ioc_subset_Ioc le_rfl (by norm_num)
  have hsub_6_500 : Set.Ioc (6 : ℝ) 500 ⊆ Set.Ioc t 100000 :=
    Set.Ioc_subset_Ioc ht6 (by norm_num)
  have hsub_49999 : Set.Ioc (49999 : ℝ) 100000 ⊆ Set.Ioc t 100000 :=
    Set.Ioc_subset_Ioc (ht.2.trans (by norm_num)) le_rfl
  have h_t6 : -6 ≤ ∫ x in Set.Ioc t 6, -(U x * (Real.log (U x) + 1)) := by
    have hm := setIntegral_mono_on
      (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (-1 : ℝ)))
      (hU_log_int.mono_set hsub_t6) measurableSet_Ioc fun x hx ↦ by
        obtain ⟨hu0, hu1⟩ := ratio_mem_Icc hdom ⟨hx.1.le, hx.2.trans (by norm_num)⟩
        rcases hu0.eq_or_lt with h0 | hu_pos
        · have hUx0 : U x = 0 := h0.symm
          rw [hUx0]; norm_num
        · have hlog : Real.log (U x) ≤ 0 := Real.log_nonpos hu0 hu1
          nlinarith
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ht6] at hm
    linarith [ht.1]
  have h_ge6_nonneg : ∀ x ∈ Set.Ioc (6 : ℝ) 100000, 0 ≤ -(U x * (Real.log (U x) + 1)) := by
    intro x hx
    have hSx : survivalFun μ x = 1 / (1 + x) := lomax1_survivalFun (by linarith [hx.1])
    have hUx_ub : U x ≤ Real.exp (-1) := by
      have hnum : survivalFun μ x - survivalFun μ 100000 ≤ 1 / 7 - 1 / 100001 := by
        rw [hSx, hS100]
        have : 1 / (1 + x) ≤ 1 / 7 := by
          rw [div_le_div_iff₀ (by linarith [hx.1]) (by norm_num)]; linarith [hx.1]
        linarith
      have hub : U x ≤ 1 / 3 := by
        dsimp only [U]; rw [div_le_iff₀ hden_pos]
        exact hnum.trans ((by norm_num : (1 / 7 - 1 / 100001 : ℝ) ≤ 1 / 3 * (99999 / 200002)).trans
          (mul_le_mul_of_nonneg_left hden_ge (by norm_num)))
      have he1 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos 1)]
        linarith
      exact hub.trans he1
    obtain ⟨hu0, _⟩ := ratio_mem_Icc hdom ⟨ht6.trans hx.1.le, hx.2⟩
    rcases hu0.eq_or_lt with h0 | hu_pos
    · have hUx0 : U x = 0 := h0.symm
      rw [hUx0]; norm_num
    · have hlog : Real.log (U x) ≤ -1 := (Real.log_le_iff_le_exp hu_pos).mpr hUx_ub
      nlinarith
  have h_6_500 : 0 ≤ ∫ x in Set.Ioc (6 : ℝ) 500, -(U x * (Real.log (U x) + 1)) :=
    setIntegral_nonneg measurableSet_Ioc fun x hx ↦
      h_ge6_nonneg x ⟨hx.1, hx.2.trans (by norm_num)⟩
  have h_49999 : 0 ≤ ∫ x in Set.Ioc (49999 : ℝ) 100000, -(U x * (Real.log (U x) + 1)) :=
    setIntegral_nonneg measurableSet_Ioc fun x hx ↦
      h_ge6_nonneg x ⟨by linarith [hx.1], hx.2⟩
  have h_500 : 8 < ∫ x in Set.Ioc (500 : ℝ) 49999, -(U x * (Real.log (U x) + 1)) := by
    have hm := setIntegral_mono_on
      ((hc_inv.const_mul (4 : ℝ)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (hU_log_int.mono_set hsub500) measurableSet_Ioc fun x hx ↦ by
        obtain ⟨hlb, hub⟩ := hU_500_49999 x hx
        have hpos_lb : 0 < 1 / (2 * (1 + x)) := by have hx5 : 500 < x := hx.1; positivity
        have hU_pos : 0 < U x := hpos_lb.trans_le hlb
        have hUx_exp : U x ≤ Real.exp (-5) :=
          hub.trans (by
            rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos 5)]; linarith)
        have hlog : Real.log (U x) ≤ -5 := (Real.log_le_iff_le_exp hU_pos).mpr hUx_exp
        change 4 * (1 / (2 * (1 + x))) ≤ -(U x * (Real.log (U x) + 1))
        nlinarith
    rw [integral_const_mul, hint_log500] at hm
    linarith
  have hsplit1 : ∫ x in Set.Ioc t 100000, -(U x * (Real.log (U x) + 1)) =
      (∫ x in Set.Ioc t 6, -(U x * (Real.log (U x) + 1))) +
        ∫ x in Set.Ioc 6 100000, -(U x * (Real.log (U x) + 1)) := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc ht6 (by norm_num)]
    exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hU_log_int.mono_set hsub_t6) (hU_log_int.mono_set (Set.Ioc_subset_Ioc ht6 le_rfl))
  have hsplit2 : ∫ x in Set.Ioc (6 : ℝ) 100000, -(U x * (Real.log (U x) + 1)) =
      (∫ x in Set.Ioc (6 : ℝ) 500, -(U x * (Real.log (U x) + 1))) +
        ∫ x in Set.Ioc (500 : ℝ) 100000, -(U x * (Real.log (U x) + 1)) := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc (a := (6 : ℝ)) (b := 500) (c := 100000)
      (by norm_num) (by norm_num)]
    exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hU_log_int.mono_set hsub_6_500)
      (hU_log_int.mono_set (Set.Ioc_subset_Ioc (ht6.trans (by norm_num)) le_rfl))
  have hsplit3 : ∫ x in Set.Ioc (500 : ℝ) 100000, -(U x * (Real.log (U x) + 1)) =
      (∫ x in Set.Ioc (500 : ℝ) 49999, -(U x * (Real.log (U x) + 1))) +
        ∫ x in Set.Ioc (49999 : ℝ) 100000, -(U x * (Real.log (U x) + 1)) := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc (a := (500 : ℝ)) (b := 49999) (c := 100000)
      (by norm_num) (by norm_num)]
    exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hU_log_int.mono_set hsub500) (hU_log_int.mono_set hsub_49999)
  rw [integral_neg] at hsplit1
  refine ⟨h1a, ?_⟩
  linarith

/-- Theorem 11 & Corollary 10 ICRIE branch (`ArXiv.tex` L1315–1338) counterexample:
`lomaxMeasure 1 1` is locally `IsICRIEOn` on `[0, 1]` at `τ₂ = 100000`, yet
`(genFailureRate ... 0 100000)⁻¹ < crie (lomaxMeasure 1 1) 0 100000` (violating
`H(X; τ₁, τ₂) ≤ 1 / h_{X,1}(τ₁, τ₂)`). -/
theorem erratum_thm11_cor10_icrie :
    let μ := lomaxMeasure 1 1
    let f : ℝ → ℝ := fun x ↦ paretoPDFReal 1 1 (x + 1)
    IsICRIEOn μ (Set.Icc 0 1) 100000 ∧
      (0, 100000) ∈ intervalDomain μ ∧
      (genFailureRate μ f 0 100000)⁻¹ < crie μ 0 100000 := by
  dsimp only
  have _ := isProbabilityMeasure_lomaxMeasure zero_lt_one zero_lt_one
  have _ := nullSingletonClass_of_eq_withDensity
    (lomaxMeasure_eq_withDensity_ofReal (lam := 1) (α := 1))
  let μ := lomaxMeasure 1 1
  let f : ℝ → ℝ := fun x ↦ paretoPDFReal 1 1 (x + 1)
  have hicrie : IsICRIEOn μ (Set.Icc 0 1) 100000 := by
    refine monotoneOn_crie_left_of_dtMrl_le_crie (convex_Icc 0 1)
      (fun _ ht ↦ lomax1_mem_intervalDomain ht)
      (Measure.continuous_cdf_of_noAtoms μ).continuousOn (f := f) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      have hev : cdf μ =ᶠ[𝓝 t] fun x ↦ 1 - 1 / (1 + x) :=
        eventually_of_mem (Ioi_mem_nhds ht.1) fun x hx ↦ by
          have hS := lomax1_survivalFun (mem_Ioi.mp hx).le
          change survivalFun μ x = _ at hS
          rw [survivalFun_def] at hS
          linarith
      have hd : HasDerivAt (fun x : ℝ ↦ 1 - 1 / (1 + x)) (1 / (1 + t) ^ 2) t := by
        have h1 : HasDerivAt (fun x : ℝ ↦ 1 / (1 + x)) (-1 / (1 + t) ^ 2) t := by
          have hinv := ((hasDerivAt_id' t).const_add (1 : ℝ)).inv (by linarith [ht.1])
          refine (hinv.congr_of_eventuallyEq
            (Eventually.of_forall fun x ↦ one_div (1 + x))).congr_deriv ?_
          ring
        exact ((hasDerivAt_const t (1 : ℝ)).sub h1).congr_deriv (by ring)
      refine hd.congr_of_eventuallyEq hev |>.congr_deriv ?_
      dsimp only [f]; rw [paretoPDFReal, ite_eq_left (by linarith [ht.1])]
      rw [show -((1 : ℝ) + 1) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg,
        zpow_two]
      ring
    · intro t ht
      have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
      exact (dtMrl_le_crie_iff_integral_nonpos (lomax1_mem_intervalDomain ht_icc)).mpr
        (lomax1_integral_bounds ht_icc).2
  have hdom0 := lomax1_mem_intervalDomain ⟨le_rfl, zero_le_one⟩
  have hbounds0 := lomax1_integral_bounds ⟨le_rfl, zero_le_one⟩
  have hdt0 : 2 < dtMrl μ 0 100000 := by
    rw [dtMrl_eq_integral_ratio hdom0]
    exact hbounds0.1
  have hle0 : dtMrl μ 0 100000 ≤ crie μ 0 100000 :=
    (dtMrl_le_crie_iff_integral_nonpos hdom0).mpr hbounds0.2
  have hgfr0 : (genFailureRate μ f 0 100000)⁻¹ = 100000 / 100001 := by
    have hf0 : f 0 = 1 := by
      dsimp only [f]; rw [paretoPDFReal, ite_eq_left (by norm_num)]; norm_num
    rw [genFailureRate_def, hf0, lomax1_survivalFun le_rfl, lomax1_survivalFun (by norm_num)]
    norm_num
  refine ⟨hicrie, hdom0, by linarith⟩

end Theorem11AndCor10Errata

end Papers.arxiv_2603_16037
