module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jieming Kong, Karthyek Murthy, "Multiunit
   I.I.D. Prophet Inequalities via Extreme Value Asymptotics", arXiv:2602.18756,
   https://arxiv.org/abs/2602.18756. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2602_18756.Defs
public import Papers.arxiv_2602_18756.EVTQuantiles
public import Papers.arxiv_2602_18756.Recursions
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import PaperLib.Probability.ExtremeValue.DomainsOfAttraction.Frechet
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import TauCeti.Data.Fin.Tuple.OrderStatistic
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Rescaled Beta Kernel, Gamma/Digamma Integrals, and the Finite-Mean `γ = 1` Counterexample

Change-of-variables representation for Beta order-statistic quantile integrals, asymptotic limits
and uniform exponential domination for the rescaled Beta density, Gamma and digamma improper
integrals, the single-unit prophet survival-integral formula, and basic properties of the
finite-mean `γ = 1` counterexample `logSqParetoMeasure` (`arXiv:2602.18756`).
-/

public section

namespace Papers.arxiv_2602_18756

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability
open scoped BigOperators

/-! ### 1. Rescaled Beta Order-Statistic Expectation Kernel and Gamma/Digamma Integrals -/

theorem beta_nat_add_one {r n : ℕ} (hr : 0 < r) (hrn : r ≤ n) :
    ProbabilityTheory.beta (r : ℝ) ((n - r + 1 : ℕ) : ℝ) =
      Real.Gamma r * (Nat.factorial (n - r) : ℝ) / (Nat.factorial n : ℝ) := by
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hb0 : (0 : ℝ) < ((n - r + 1 : ℕ) : ℝ) := by positivity
  rw [ProbabilityTheory.beta_eq_betaIntegralReal _ _ hr0 hb0,
    Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa using hr0) (by simpa using hb0)]
  have hsum : r + (n - r + 1) = n + 1 := by omega
  have hG1 : Complex.Gamma ((r : ℝ) : ℂ) = (Real.Gamma r : ℂ) := Complex.Gamma_ofReal r
  have hG2 : Complex.Gamma ((((n - r + 1 : ℕ) : ℝ) : ℂ)) =
      (Real.Gamma ((n - r + 1 : ℕ) : ℝ) : ℂ) := Complex.Gamma_ofReal _
  have hG3 : Complex.Gamma (((r : ℝ) : ℂ) + (((n - r + 1 : ℕ) : ℝ) : ℂ)) =
      (Real.Gamma ((n + 1 : ℕ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add, Complex.Gamma_ofReal]
    congr 2
    exact_mod_cast hsum
  rw [hG1, hG2, hG3, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
  have hfnr : Real.Gamma ((n - r + 1 : ℕ) : ℝ) = (Nat.factorial (n - r) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Real.Gamma_nat_eq_factorial (n - r)
  have hfn : Real.Gamma ((n + 1 : ℕ) : ℝ) = (Nat.factorial n : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Real.Gamma_nat_eq_factorial n
  rw [hfnr, hfn]

theorem integral_betaMeasure_comp_one_div_eq (g : ℝ → ℝ) {r n : ℕ} (hr : 0 < r)
    (hrn : r ≤ n) :
    ∫ u, g (1 / u) ∂betaMeasure (r : ℝ) ((n - r + 1 : ℕ) : ℝ) =
      ∫ y in Set.Ioo (0 : ℝ) n,
        ((Nat.factorial n : ℝ) / ((Nat.factorial (n - r) : ℝ) * (n : ℝ) ^ r)) *
          (y ^ ((r : ℝ) - 1) / Real.Gamma r) * (1 - y / n) ^ (n - r) * g (n / y) := by
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hb0 : (0 : ℝ) < ((n - r + 1 : ℕ) : ℝ) := by positivity
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (hr.trans_le hrn)
  have hGamma_ne : Real.Gamma (r : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hr0).ne'
  rw [integral_betaMeasure_eq_one_div_beta_smul hr0 hb0, smul_eq_mul, ← integral_const_mul]
  have himg : (fun u : ℝ ↦ (n : ℝ) * u) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) n := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      exact ⟨mul_pos hn0 hu0, by nlinarith⟩
    · rintro ⟨hy0, hyn⟩
      exact ⟨y / n, ⟨div_pos hy0 hn0, (div_lt_one hn0).mpr hyn⟩, mul_div_cancel₀ y hn0.ne'⟩
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun u : ℝ ↦ (n : ℝ) * u) (n : ℝ) (Set.Ioo (0 : ℝ) 1) u := fun u _ ↦ by
    simpa only [mul_one] using ((hasDerivAt_id' u).const_mul (n : ℝ)).hasDerivWithinAt
  have hcov := integral_image_eq_integral_abs_deriv_smul (s := Set.Ioo (0 : ℝ) 1)
    (f := fun u : ℝ ↦ (n : ℝ) * u) (f' := fun _ ↦ (n : ℝ)) measurableSet_Ioo
    hderiv (fun u _ v _ huv ↦ mul_left_cancel₀ hn0.ne' huv)
    (fun y ↦ ((Nat.factorial n : ℝ) / ((Nat.factorial (n - r) : ℝ) * (n : ℝ) ^ r)) *
      (y ^ ((r : ℝ) - 1) / Real.Gamma r) * (1 - y / n) ^ (n - r) * g (n / y))
  rw [himg] at hcov
  rw [hcov]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  rw [smul_eq_mul, abs_of_pos hn0, beta_nat_add_one hr hrn]
  have hu0 : 0 < u := hu.1
  have hnrpow : ((n : ℝ) * u) ^ ((r : ℝ) - 1) = (n : ℝ) ^ ((r : ℝ) - 1) * u ^ ((r : ℝ) - 1) :=
    Real.mul_rpow hn0.le hu0.le
  have hnpow : (n : ℝ) * (n : ℝ) ^ ((r : ℝ) - 1) = (n : ℝ) ^ r := by
    rw [Real.rpow_sub hn0 (r : ℝ) 1, Real.rpow_one, Real.rpow_natCast]
    field_simp [hn0.ne']
  have hsub : 1 - (n : ℝ) * u / n = 1 - u := by
    rw [mul_div_cancel_left₀ _ hn0.ne']
  have harg : (n : ℝ) / ((n : ℝ) * u) = 1 / u := by
    field_simp [hn0.ne', hu0.ne']
  have hrpow_nr : (1 - u) ^ (((n - r + 1 : ℕ) : ℝ) - 1) = (1 - u) ^ (n - r) := by
    rw [show (((n - r + 1 : ℕ) : ℝ) - 1) = ((n - r : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rw [hnrpow, hsub, harg, hrpow_nr]
  have hfac_nr : (Nat.factorial (n - r) : ℝ) ≠ 0 := by positivity
  have hfac_n : (Nat.factorial n : ℝ) ≠ 0 := by positivity
  calc
    (1 / (Real.Gamma r * (Nat.factorial (n - r) : ℝ) / (Nat.factorial n : ℝ))) *
        (u ^ ((r : ℝ) - 1) * (1 - u) ^ (n - r) * g (1 / u))
      = ((Nat.factorial n : ℝ) / (Real.Gamma r * (Nat.factorial (n - r) : ℝ))) *
          (u ^ ((r : ℝ) - 1) * (1 - u) ^ (n - r) * g (1 / u)) := by rw [one_div_div]
    _ = (n : ℝ) *
          (((Nat.factorial n : ℝ) / ((Nat.factorial (n - r) : ℝ) * (n : ℝ) ^ r)) *
            ((n : ℝ) ^ ((r : ℝ) - 1) * u ^ ((r : ℝ) - 1) / Real.Gamma r) *
            (1 - u) ^ (n - r) * g (1 / u)) := by
          rw [← hnpow]
          field_simp [hn0.ne', hGamma_ne, hfac_nr, hfac_n]

theorem integral_quantile_one_sub_betaMeasure_eq (μ : Measure ℝ) {r n : ℕ} (hr : 0 < r)
    (hrn : r ≤ n) :
    ∫ u, μ.quantile (1 - u) ∂betaMeasure (r : ℝ) ((n - r + 1 : ℕ) : ℝ) =
      ∫ y in Set.Ioo (0 : ℝ) n,
        ((Nat.factorial n : ℝ) / ((Nat.factorial (n - r) : ℝ) * (n : ℝ) ^ r)) *
          (y ^ ((r : ℝ) - 1) / Real.Gamma r) * (1 - y / n) ^ (n - r) * evtQuantile μ (n / y) := by
  have hcov := integral_betaMeasure_comp_one_div_eq (evtQuantile μ) hr hrn
  simpa only [evtQuantile_def, one_div_one_div] using hcov

theorem integrable_quantile_one_sub_betaMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    Integrable (fun u : ℝ ↦ μ.quantile (1 - u))
      (betaMeasure (r : ℝ) ((n - r + 1 : ℕ) : ℝ)) := by
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hb0 : (0 : ℝ) < ((n - r + 1 : ℕ) : ℝ) := by positivity
  rw [integrable_betaMeasure_iff hr0 hb0]
  have hq_int : IntegrableOn μ.quantile (Set.Ioo (0 : ℝ) 1) :=
    (Measure.integrableOn_quantile_iff μ).mpr hint
  have himg : (fun u : ℝ ↦ 1 - u) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hy0, hy1⟩
      exact ⟨1 - y, ⟨by linarith, by linarith⟩, by ring⟩
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun u : ℝ ↦ 1 - u) (-1 : ℝ) (Set.Ioo (0 : ℝ) 1) u := fun u _ ↦
    ((hasDerivAt_id' u).const_sub (1 : ℝ)).hasDerivWithinAt
  have hq_comp : IntegrableOn (fun u : ℝ ↦ μ.quantile (1 - u)) (Set.Ioo (0 : ℝ) 1) := by
    have hiff := integrableOn_image_iff_integrableOn_abs_deriv_smul (s := Set.Ioo (0 : ℝ) 1)
      (f := fun u : ℝ ↦ 1 - u) (f' := fun _ ↦ (-1 : ℝ)) measurableSet_Ioo hderiv
      (fun u _ v _ huv ↦ by linarith) μ.quantile
    rw [himg] at hiff
    refine (hiff.mp hq_int).congr_fun (fun u _ ↦ ?_) measurableSet_Ioo
    simp [smul_eq_mul]
  let c : ℝ := 1 / ProbabilityTheory.beta (r : ℝ) ((n - r + 1 : ℕ) : ℝ)
  have hc_pos : 0 < c := one_div_pos.mpr (ProbabilityTheory.beta_pos hr0 hb0)
  have hdom : Integrable ((Set.Ioo (0 : ℝ) 1).indicator (fun u ↦ c * μ.quantile (1 - u))) := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact Integrable.const_mul hq_comp c
  have hmeas : Measurable (fun u : ℝ ↦
      betaPDFReal (r : ℝ) ((n - r + 1 : ℕ) : ℝ) u • μ.quantile (1 - u)) :=
    (measurable_betaPDFReal _ _).smul
      (μ.measurable_quantile.comp (measurable_const.sub measurable_id))
  refine hdom.mono hmeas.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  rw [smul_eq_mul, Real.norm_eq_abs, abs_mul]
  by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
  · rw [Set.indicator_of_mem hu, Real.norm_eq_abs, abs_mul, abs_of_pos hc_pos]
    have hpdf_eq : betaPDFReal (r : ℝ) ((n - r + 1 : ℕ) : ℝ) u =
        c * u ^ ((r : ℝ) - 1) * (1 - u) ^ (n - r) := by
      have hbeta := betaPDF_of_pos_lt_one (α := (r : ℝ)) (β := ((n - r + 1 : ℕ) : ℝ)) hu.1 hu.2
      have hpow : (1 - u) ^ (((n - r + 1 : ℕ) : ℝ) - 1) = (1 - u) ^ (n - r) := by
        rw [show (((n - r + 1 : ℕ) : ℝ) - 1) = ((n - r : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
      have hnn := betaPDFReal_nonneg hr0 hb0 u
      have hpos_rhs : 0 ≤ c * u ^ ((r : ℝ) - 1) * (1 - u) ^ (n - r) := by
        have h1 : 0 ≤ u := hu.1.le
        have h2 : 0 ≤ 1 - u := (sub_pos.mpr hu.2).le
        positivity
      have heq_enn : ENNReal.ofReal (betaPDFReal (r : ℝ) ((n - r + 1 : ℕ) : ℝ) u) =
          ENNReal.ofReal (c * u ^ ((r : ℝ) - 1) * (1 - u) ^ (n - r)) := by
        change betaPDF (r : ℝ) ((n - r + 1 : ℕ) : ℝ) u = _
        rw [hbeta, hpow, mul_assoc]
      exact (ENNReal.ofReal_eq_ofReal_iff hnn hpos_rhs).mp heq_enn
    have hbd1 : u ^ ((r : ℝ) - 1) ≤ 1 := by
      have hr1 : 0 ≤ (r : ℝ) - 1 := by
        have : (1 : ℝ) ≤ r := by exact_mod_cast hr
        linarith
      exact Real.rpow_le_one hu.1.le hu.2.le hr1
    have hbd2 : (1 - u) ^ (n - r) ≤ 1 :=
      pow_le_one₀ (sub_pos.mpr hu.2).le (by linarith [hu.1])
    have hnn2 : 0 ≤ (1 - u) ^ (n - r) := pow_nonneg (sub_pos.mpr hu.2).le _
    have hpdf_nn : 0 ≤ betaPDFReal (r : ℝ) ((n - r + 1 : ℕ) : ℝ) u := betaPDFReal_nonneg hr0 hb0 u
    have hpdf_le : betaPDFReal (r : ℝ) ((n - r + 1 : ℕ) : ℝ) u ≤ c := by
      rw [hpdf_eq]
      calc c * u ^ ((r : ℝ) - 1) * (1 - u) ^ (n - r)
          ≤ c * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hbd1 hc_pos.le) hbd2 hnn2
            (mul_nonneg hc_pos.le zero_le_one)
        _ = c := by ring
    rw [abs_of_nonneg hpdf_nn]
    exact mul_le_mul_of_nonneg_right hpdf_le (abs_nonneg _)
  · rw [Set.indicator_of_notMem hu, norm_zero]
    have hpdf0 : betaPDFReal (r : ℝ) ((n - r + 1 : ℕ) : ℝ) u = 0 := by
      have hnn := betaPDFReal_nonneg hr0 hb0 u
      have heq_enn : ENNReal.ofReal (betaPDFReal (r : ℝ) ((n - r + 1 : ℕ) : ℝ) u) =
          ENNReal.ofReal 0 := by
        rw [ENNReal.ofReal_zero]
        change betaPDF (r : ℝ) ((n - r + 1 : ℕ) : ℝ) u = 0
        rw [Set.mem_Ioo, not_and, not_lt] at hu
        rcases le_or_gt u 0 with hle | hgt
        · exact betaPDF_eq_zero_of_nonpos hle
        · exact betaPDF_eq_zero_of_one_le (hu hgt)
      exact (ENNReal.ofReal_eq_ofReal_iff hnn le_rfl).mp heq_enn
    rw [hpdf0, abs_zero, zero_mul]

theorem integral_affine_quantile_betaMeasure_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) (a b : ℝ) :
    a * (∫ u, μ.quantile (1 - u) ∂betaMeasure (r : ℝ) ((n - r + 1 : ℕ) : ℝ)) + b =
      ∫ y in Set.Ioo (0 : ℝ) n,
        ((Nat.factorial n : ℝ) / ((Nat.factorial (n - r) : ℝ) * (n : ℝ) ^ r)) *
          (y ^ ((r : ℝ) - 1) / Real.Gamma r) * (1 - y / n) ^ (n - r) *
          (a * evtQuantile μ (n / y) + b) := by
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hb0 : (0 : ℝ) < ((n - r + 1 : ℕ) : ℝ) := by positivity
  have hprob := isProbabilityMeasureBeta hr0 hb0
  have hint_q := integrable_quantile_one_sub_betaMeasure μ hint hr n
  have hconst : b = ∫ _u, b ∂betaMeasure (r : ℝ) ((n - r + 1 : ℕ) : ℝ) := by
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have haff :
      a * (∫ u, μ.quantile (1 - u) ∂betaMeasure (r : ℝ) ((n - r + 1 : ℕ) : ℝ)) + b =
        ∫ u, (a * μ.quantile (1 - u) + b) ∂betaMeasure (r : ℝ) ((n - r + 1 : ℕ) : ℝ) := by
    conv_lhs => rw [hconst, ← integral_const_mul]
    exact (integral_add (hint_q.const_mul a) (integrable_const b)).symm
  have hcov := integral_betaMeasure_comp_one_div_eq (fun t ↦ a * evtQuantile μ t + b) hr hrn
  rw [haff]
  simpa only [evtQuantile_def, one_div_one_div] using hcov

theorem tendsto_one_sub_div_pow_sub (r : ℕ) (y : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 - y / n) ^ (n - r)) atTop (𝓝 (Real.exp (-y))) := by
  have hlim : Tendsto (fun n : ℕ ↦ (1 - y / n) ^ n) atTop (𝓝 (Real.exp (-y))) := by
    simpa only [neg_div, ← sub_eq_add_neg] using Real.tendsto_one_add_div_pow_exp (-y)
  have hbase : Tendsto (fun n : ℕ ↦ 1 - y / n) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hpow : Tendsto (fun n : ℕ ↦ (1 - y / n) ^ r) atTop (𝓝 1) := by
    simpa only [one_pow] using hbase.pow r
  have hdiv := hlim.div hpow one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop r,
    hbase.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hnr hpos
  have hne : (1 - y / n) ^ r ≠ 0 := pow_ne_zero r (by linarith)
  have hsplit : (1 - y / n) ^ n = (1 - y / n) ^ (n - r) * (1 - y / n) ^ r := by
    rw [← pow_add, Nat.sub_add_cancel hnr]
  dsimp only [Pi.div_apply]
  rw [hsplit, mul_div_cancel_right₀ _ hne]

theorem one_sub_div_pow_sub_le_exp {r n : ℕ} (hnr : 2 * r ≤ n) {y : ℝ}
    (hy : y ∈ Set.Ioo (0 : ℝ) n) :
    0 ≤ (1 - y / n) ^ (n - r) ∧ (1 - y / n) ^ (n - r) ≤ Real.exp (-y / 2) := by
  have hn_pos : (0 : ℝ) < n := hy.1.trans hy.2
  have hbase_nn : 0 ≤ 1 - y / n := sub_nonneg.mpr ((div_le_one hn_pos).mpr hy.2.le)
  refine ⟨pow_nonneg hbase_nn _, ?_⟩
  have h1 : 1 - y / n ≤ Real.exp (-y / n) := by
    rw [sub_eq_add_neg, add_comm, ← neg_div]
    exact Real.add_one_le_exp (-y / n)
  have h2 : (1 - y / n) ^ (n - r) ≤ (Real.exp (-y / n)) ^ (n - r) :=
    pow_le_pow_left₀ hbase_nn h1 (n - r)
  rw [← Real.exp_nat_mul] at h2
  refine h2.trans (Real.exp_le_exp.mpr ?_)
  have hnr_cast : (n : ℝ) ≤ 2 * ((n - r : ℕ) : ℝ) := by
    have hnat : n ≤ 2 * (n - r) := by omega
    exact_mod_cast hnat
  have hy_nn : 0 ≤ y := hy.1.le
  rw [show ((n - r : ℕ) : ℝ) * (-y / n) = -(y * (((n - r : ℕ) : ℝ) / n)) by ring,
    show -y / 2 = -(y * (1 / 2)) by ring, neg_le_neg_iff]
  refine mul_le_mul_of_nonneg_left ?_ hy_nn
  rw [le_div_iff₀ hn_pos]
  linarith

private theorem factorial_div_factorial_sub_eq_prod {r n : ℕ} (hrn : r ≤ n) :
    (Nat.factorial n : ℝ) / (Nat.factorial (n - r) : ℝ) =
      ∏ i ∈ Finset.range r, ((n : ℝ) - i) := by
  induction r with
  | zero => simp [Nat.factorial_ne_zero n]
  | succ r ih =>
      have hrn' : r ≤ n := Nat.le_of_succ_le hrn
      rw [Finset.prod_range_succ, ← ih hrn']
      have hsub : n - r = (n - (r + 1)) + 1 := by omega
      have hfac_succ : (Nat.factorial (n - r) : ℝ) =
          ((n : ℝ) - r) * (Nat.factorial (n - (r + 1)) : ℝ) := by
        rw [hsub, Nat.factorial_succ, Nat.cast_mul]
        congr 1
        have heq : (n - (r + 1) + 1 : ℕ) = n - r := by omega
        rw [heq, Nat.cast_sub hrn']
      have hfac1 : (Nat.factorial (n - r) : ℝ) ≠ 0 := by positivity
      have hfac2 : (Nat.factorial (n - (r + 1)) : ℝ) ≠ 0 := by positivity
      have hnr_ne : ((n : ℝ) - r) ≠ 0 := by
        have hlt : r < n := hrn
        have hne : (n : ℝ) ≠ (r : ℝ) := Nat.cast_injective.ne hlt.ne'
        exact sub_ne_zero.mpr hne
      rw [hfac_succ]
      field_simp [hfac1, hfac2, hnr_ne]

private theorem factorial_div_mul_pow_eq_prod {r n : ℕ} (hrn : r ≤ n) (hn : 1 ≤ n) :
    (Nat.factorial n : ℝ) / ((Nat.factorial (n - r) : ℝ) * (n : ℝ) ^ r) =
      ∏ i ∈ Finset.range r, (1 - (i : ℝ) / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← div_div, factorial_div_factorial_sub_eq_prod hrn]
  have hpow : (n : ℝ) ^ r = ∏ _i ∈ Finset.range r, (n : ℝ) := by simp
  rw [hpow, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  field_simp [hn_pos.ne']

private theorem prod_range_nonneg_le_one {r : ℕ} {f : ℕ → ℝ}
    (hf : ∀ i < r, 0 ≤ f i ∧ f i ≤ 1) :
    0 ≤ ∏ i ∈ Finset.range r, f i ∧ ∏ i ∈ Finset.range r, f i ≤ 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
      have hpre := ih fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)
      have hcur := hf r (Nat.lt_succ_self r)
      rw [Finset.prod_range_succ]
      exact ⟨mul_nonneg hpre.1 hcur.1,
        (mul_le_mul_of_nonneg_right hpre.2 hcur.1).trans (by linarith [hcur.2])⟩

private theorem tendsto_prod_range_one (r : ℕ) (f : ℕ → ℕ → ℝ)
    (hf : ∀ i < r, Tendsto (f i) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦ ∏ i ∈ Finset.range r, f i n) atTop (𝓝 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
      have hpre := ih fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)
      have hcur := hf r (Nat.lt_succ_self r)
      simpa only [Finset.prod_range_succ, mul_one] using hpre.mul hcur

theorem factorial_div_mul_pow_le_one {r n : ℕ} (hrn : r ≤ n) (hn : 1 ≤ n) :
    0 ≤ (Nat.factorial n : ℝ) / ((Nat.factorial (n - r) : ℝ) * (n : ℝ) ^ r) ∧
      (Nat.factorial n : ℝ) / ((Nat.factorial (n - r) : ℝ) * (n : ℝ) ^ r) ≤ 1 := by
  rw [factorial_div_mul_pow_eq_prod hrn hn]
  refine prod_range_nonneg_le_one fun i hi ↦ ?_
  have hi_lt : i < n := hi.trans_le hrn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hi_le : (i : ℝ) ≤ n := by exact_mod_cast hi_lt.le
  exact ⟨sub_nonneg.mpr ((div_le_one hn_pos).mpr hi_le),
    sub_le_self 1 (div_nonneg (Nat.cast_nonneg i) hn_pos.le)⟩

theorem tendsto_factorial_div_mul_pow (r : ℕ) :
    Tendsto
      (fun n : ℕ ↦ (Nat.factorial n : ℝ) / ((Nat.factorial (n - r) : ℝ) * (n : ℝ) ^ r))
      atTop (𝓝 1) := by
  have hprod : Tendsto (fun n : ℕ ↦ ∏ i ∈ Finset.range r, (1 - (i : ℝ) / n)) atTop (𝓝 1) :=
    tendsto_prod_range_one r (fun i n ↦ 1 - (i : ℝ) / n) fun i _ ↦ by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (max r 1)] with n hn
  exact (factorial_div_mul_pow_eq_prod ((le_max_left r 1).trans hn)
    ((le_max_right r 1).trans hn)).symm

theorem integrableOn_rpow_mul_exp_neg_half_Ioi {α : ℝ} (hα : -1 < α) :
    IntegrableOn (fun y : ℝ ↦ y ^ α * Real.exp (-y / 2)) (Set.Ioi 0) := by
  have hG : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ ((α + 1) - 1)) (Set.Ioi 0) :=
    Real.GammaIntegral_convergent (by linarith)
  have hcomp :
      IntegrableOn (fun y : ℝ ↦ Real.exp (-((1 / 2 : ℝ) * y)) * ((1 / 2 : ℝ) * y) ^ ((α + 1) - 1))
        (Set.Ioi 0) := by
    rw [show (0 : ℝ) = (1 / 2 : ℝ) * 0 by norm_num] at hG
    exact (integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ ↦ Real.exp (-x) * x ^ ((α + 1) - 1)) 0 (by norm_num : (0 : ℝ) < 1 / 2)).mpr hG
  have hmul :
      IntegrableOn (fun y : ℝ ↦ (1 / 2 : ℝ) ^ (-α) *
          (Real.exp (-((1 / 2 : ℝ) * y)) * ((1 / 2 : ℝ) * y) ^ ((α + 1) - 1)))
        (Set.Ioi 0) :=
    Integrable.const_mul hcomp ((1 / 2 : ℝ) ^ (-α))
  refine hmul.congr_fun (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
  dsimp only
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  rw [show (α + 1) - 1 = α by ring, Real.mul_rpow hhalf hy.le,
    show -((1 / 2 : ℝ) * y) = -y / 2 by ring,
    show (1 / 2 : ℝ) ^ (-α) * (Real.exp (-y / 2) * ((1 / 2 : ℝ) ^ α * y ^ α)) =
      ((1 / 2 : ℝ) ^ (-α) * (1 / 2 : ℝ) ^ α) * (y ^ α * Real.exp (-y / 2)) by ring,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), neg_add_cancel, Real.rpow_zero, one_mul]

theorem integral_rpow_mul_exp_neg_Ioi {γ : ℝ} (hγ : γ < 1) {r : ℕ} (hr : 1 ≤ r) :
    ∫ y in Set.Ioi (0 : ℝ), y ^ ((r : ℝ) - 1 - γ) * Real.exp (-y) = Real.Gamma ((r : ℝ) - γ) := by
  have hs : 0 < (r : ℝ) - γ := by
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  rw [Real.Gamma_eq_integral hs]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [mul_comm, show (r : ℝ) - γ - 1 = (r : ℝ) - 1 - γ by ring]

theorem integral_neg_log_mul_rpow_exp_neg_div_gamma {r : ℕ} (hr : 1 ≤ r) :
    ∫ y in Set.Ioi (0 : ℝ), (-Real.log y) * y ^ ((r : ℝ) - 1) * Real.exp (-y) / Real.Gamma r =
      -Real.digamma r := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hd := (Real.hasDerivAt_Gamma_of_pos hr_pos).deriv
  rw [Real.digamma_def, logDeriv_apply, hd, ← neg_div, ← integral_neg, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  ring

theorem digamma_natCast {r : ℕ} (hr : 1 ≤ r) :
    Real.digamma (r : ℝ) = (harmonic (r - 1) : ℝ) - Real.eulerMascheroniConstant := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [Nat.succ_sub_one, Real.digamma_def, logDeriv_apply, Nat.cast_succ,
    (Real.hasDerivAt_Gamma_nat m).deriv, Real.Gamma_nat_eq_factorial m]
  have hfac : (Nat.factorial m : ℝ) ≠ 0 := by positivity
  field_simp [hfac]
  ring

/-! ### 2. Single-Unit Prophet Survival Formula and `logSqParetoMeasure` -/

theorem prophetValue_one_eq_integral_survivalFun (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) {n : ℕ} (hn : 1 ≤ n) :
    prophetValue μ n 1 = ∫ x in Set.Ioi 0, (1 - (1 - survivalFun μ x) ^ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let π : Measure (Fin (m + 1) → ℝ) := Measure.pi fun _ ↦ μ
  let M : (Fin (m + 1) → ℝ) → ℝ := prophetSampleSum (m + 1) 1
  have hM_eq : ∀ x, M x = Finset.univ.sup' Finset.univ_nonempty x := fun x ↦ by
    dsimp [M]
    rw [prophetSampleSum_def, Finset.sum_eq_single ⟨0, by omega⟩
      (fun j _ hj ↦ absurd (Fin.ext (by have := j.isLt; omega)) hj)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hidx : (⟨m + 1 - 1 - 0, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp)
    rw [hidx]
    exact TauCeti.orderStatistic_last x
  have hM_meas : Measurable M := by
    have hfun : M = Finset.univ.sup' Finset.univ_nonempty (fun i x ↦ x i) := by
      ext x
      rw [hM_eq, Finset.sup'_apply]
    rw [hfun]
    exact Finset.measurable_sup' Finset.univ_nonempty fun i _ ↦ measurable_pi_apply i
  have hM_int : Integrable M π := by
    have hdom : Integrable (fun x : Fin (m + 1) → ℝ ↦ ∑ i : Fin (m + 1), |x i|) π :=
      integrable_finsetSum Finset.univ fun i _ ↦
        (measurePreserving_eval (fun _ : Fin (m + 1) ↦ μ) i).integrable_comp_of_integrable
          hint.abs
    refine hdom.mono' hM_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [hM_eq, Real.norm_eq_abs]
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
    rw [hi]
    exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)
  let ν : Measure ℝ := π.map M
  have hprob_ν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hM_meas.aemeasurable).mpr inferInstance
  have hν0 : ν (Set.Iio 0) = 0 := by
    rw [Measure.map_apply hM_meas measurableSet_Iio]
    have hae : ∀ᵐ x ∂π, ∀ i : Fin (m + 1), 0 ≤ x i := by
      rw [ae_all_iff]
      intro i
      rw [ae_iff]
      have hpre : {x : Fin (m + 1) → ℝ | ¬ (0 ≤ x i)} = Function.eval i ⁻¹' Set.Iio 0 := by
        ext x; simp
      rw [hpre, (measurePreserving_eval (fun _ : Fin (m + 1) ↦ μ) i).measure_preimage
        measurableSet_Iio.nullMeasurableSet, h0]
    rw [show M ⁻¹' Set.Iio 0 = {x | ¬ (0 ≤ M x)} by ext x; simp, ← ae_iff]
    filter_upwards [hae] with x hx
    rw [hM_eq]
    exact le_trans (hx 0) (Finset.le_sup' x (Finset.mem_univ 0))
  have hν_int : Integrable id ν :=
    (integrable_map_measure aestronglyMeasurable_id hM_meas.aemeasurable).mpr hM_int
  have hpv : prophetValue μ (m + 1) 1 = ∫ y, y ∂ν := by
    rw [prophetValue_def]
    exact (integral_map hM_meas.aemeasurable aestronglyMeasurable_id).symm
  rw [hpv, ← integral_survivalFun_Ioi_zero_eq_integral hν0 hν_int]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [survivalFun_def, cdf_eq_real, Measure.real, Measure.map_apply hM_meas measurableSet_Iic]
  have hpre : M ⁻¹' Set.Iic t = Set.univ.pi (fun _ : Fin (m + 1) ↦ Set.Iic t) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_pi, Set.mem_univ, forall_true_left,
      hM_eq]
    rw [Finset.sup'_le_iff]
    simp
  rw [hpre, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, ← measureReal_def, ← cdf_eq_real, survivalFun_def, sub_sub_cancel]

/-- Tail density of the finite-mean `γ = 1` distribution `logSqParetoMeasure`:
`e * (log x + 2) / (x^2 * (log x)^3)` for `x > e`, and `0` otherwise. -/
noncomputable def logSqParetoPDFReal (x : ℝ) : ℝ :=
  if Real.exp 1 < x then Real.exp 1 * (Real.log x + 2) / (x ^ 2 * Real.log x ^ 3) else 0

theorem logSqParetoPDFReal_def (x : ℝ) :
    logSqParetoPDFReal x =
      if Real.exp 1 < x then Real.exp 1 * (Real.log x + 2) / (x ^ 2 * Real.log x ^ 3) else 0 := by
  rfl

/-- Heavy-tailed distribution with survival function `S(x) = e / (x * (log x)^2)` on `[e, ∞)`,
giving a finite mean `2 * e` despite having extreme-value index `γ = 1`. -/
noncomputable def logSqParetoMeasure : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (logSqParetoPDFReal x)

theorem logSqParetoMeasure_def :
    logSqParetoMeasure =
      volume.withDensity fun x ↦
        ENNReal.ofReal
          (if Real.exp 1 < x then
            Real.exp 1 * (Real.log x + 2) / (x ^ 2 * Real.log x ^ 3)
          else 0) := by
  rfl

theorem logSqParetoPDFReal_nonneg (x : ℝ) : 0 ≤ logSqParetoPDFReal x := by
  rw [logSqParetoPDFReal_def]
  split_ifs with hx
  · have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr one_pos).trans hx
    have hlog : 0 < Real.log x := Real.log_pos hx1
    positivity
  · exact le_rfl

theorem measurable_logSqParetoPDFReal : Measurable logSqParetoPDFReal := by
  have hfun : logSqParetoPDFReal = fun x ↦
      if Real.exp 1 < x then Real.exp 1 * (Real.log x + 2) / (x ^ 2 * Real.log x ^ 3) else 0 :=
    funext logSqParetoPDFReal_def
  rw [hfun]
  exact Measurable.ite measurableSet_Ioi
    ((measurable_const.mul (Real.measurable_log.add measurable_const)).div
      ((measurable_id.pow_const 2).mul (Real.measurable_log.pow_const 3))) measurable_const

private theorem hasDerivAt_neg_logSqTail {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun t : ℝ ↦ -(Real.exp 1 / (t * Real.log t ^ 2)))
      (Real.exp 1 * (Real.log x + 2) / (x ^ 2 * Real.log x ^ 3)) x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hden : x * Real.log x ^ 2 ≠ 0 := by positivity
  have hden_deriv :
      HasDerivAt (fun t : ℝ ↦ t * Real.log t ^ 2)
        (1 * Real.log x ^ 2 + x * (2 * Real.log x ^ (2 - 1) * x⁻¹)) x :=
    (hasDerivAt_id x).mul ((Real.hasDerivAt_log hx0.ne').pow 2)
  have hquo := ((hasDerivAt_const x (Real.exp 1)).div hden_deriv hden).neg
  refine hquo.congr_deriv ?_
  simp only [pow_one, Nat.add_one_sub_one]
  field_simp [hx0.ne', hlog.ne']
  ring

private theorem tendsto_neg_logSqTail_atTop :
    Tendsto (fun t : ℝ ↦ -(Real.exp 1 / (t * Real.log t ^ 2))) atTop (𝓝 0) := by
  have hlog_sq : Tendsto (fun t : ℝ ↦ Real.log t ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp Real.tendsto_log_atTop
  have hden : Tendsto (fun t : ℝ ↦ t * Real.log t ^ 2) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀ hlog_sq
  simpa only [neg_zero] using (tendsto_const_nhds.div_atTop hden).neg

private theorem integrableOn_logSqParetoPDFReal_Ioi {a : ℝ} (ha : Real.exp 1 ≤ a) :
    IntegrableOn logSqParetoPDFReal (Set.Ioi a) := by
  have ha1 : 1 < a := (Real.one_lt_exp_iff.mpr one_pos).trans_le ha
  have hcont : ContinuousAt (fun t : ℝ ↦ -(Real.exp 1 / (t * Real.log t ^ 2))) a :=
    (hasDerivAt_neg_logSqTail ha1).continuousAt
  have hint := integrableOn_Ioi_deriv_of_nonneg hcont.continuousWithinAt
    (fun x hx ↦ hasDerivAt_neg_logSqTail (ha1.trans hx))
    (fun x hx ↦ by
      have hx1 : 1 < x := ha1.trans hx
      have hlog : 0 < Real.log x := Real.log_pos hx1
      positivity)
    tendsto_neg_logSqTail_atTop
  refine hint.congr_fun (fun x (hx : a < x) ↦ ?_) measurableSet_Ioi
  rw [logSqParetoPDFReal_def, ite_eq_left_iff.mpr fun h ↦ absurd (ha.trans_lt hx) h]

private theorem integral_logSqParetoPDFReal_Ioi {a : ℝ} (ha : Real.exp 1 ≤ a) :
    ∫ x in Set.Ioi a, logSqParetoPDFReal x = Real.exp 1 / (a * Real.log a ^ 2) := by
  have ha1 : 1 < a := (Real.one_lt_exp_iff.mpr one_pos).trans_le ha
  have hcont : ContinuousAt (fun t : ℝ ↦ -(Real.exp 1 / (t * Real.log t ^ 2))) a :=
    (hasDerivAt_neg_logSqTail ha1).continuousAt
  have hev := integral_Ioi_of_hasDerivAt_of_nonneg hcont.continuousWithinAt
    (fun x hx ↦ hasDerivAt_neg_logSqTail (ha1.trans hx))
    (fun x hx ↦ by
      have hx1 : 1 < x := ha1.trans hx
      have hlog : 0 < Real.log x := Real.log_pos hx1
      positivity)
    tendsto_neg_logSqTail_atTop
  rw [zero_sub, neg_neg] at hev
  rw [← hev]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : a < x) ↦ ?_
  rw [logSqParetoPDFReal_def, ite_eq_left_iff.mpr fun h ↦ absurd (ha.trans_lt hx) h]

private theorem logSqParetoMeasure_Ioi_of_le {a : ℝ} (ha : Real.exp 1 ≤ a) :
    logSqParetoMeasure (Set.Ioi a) = ENNReal.ofReal (Real.exp 1 / (a * Real.log a ^ 2)) := by
  rw [logSqParetoMeasure, withDensity_apply _ measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_logSqParetoPDFReal_Ioi ha)
      (ae_of_all _ fun x ↦ logSqParetoPDFReal_nonneg x),
    integral_logSqParetoPDFReal_Ioi ha]

instance isProbabilityMeasure_logSqParetoMeasure :
    IsProbabilityMeasure logSqParetoMeasure := by
  refine ⟨?_⟩
  have hsplit : (Set.univ : Set ℝ) = Set.Iic (Real.exp 1) ∪ Set.Ioi (Real.exp 1) := by
    ext x; simp
  have hdisj : Disjoint (Set.Iic (Real.exp 1)) (Set.Ioi (Real.exp 1)) :=
    Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ not_lt_of_ge h1 h2
  have hzero : logSqParetoMeasure (Set.Iic (Real.exp 1)) = 0 := by
    rw [logSqParetoMeasure, withDensity_apply _ measurableSet_Iic]
    refine setLIntegral_eq_zero measurableSet_Iic fun x (hx : x ≤ Real.exp 1) ↦ ?_
    dsimp only [Pi.zero_apply]
    rw [logSqParetoPDFReal_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx),
      ENNReal.ofReal_zero]
  rw [hsplit, measure_union hdisj measurableSet_Ioi, hzero, zero_add,
    logSqParetoMeasure_Ioi_of_le le_rfl, Real.log_exp, one_pow, mul_one,
    div_self (Real.exp_ne_zero 1), ENNReal.ofReal_one]

theorem logSqParetoMeasure_Iio_zero : logSqParetoMeasure (Set.Iio 0) = 0 := by
  rw [logSqParetoMeasure, withDensity_apply _ measurableSet_Iio]
  refine setLIntegral_eq_zero measurableSet_Iio fun x (hx : x < 0) ↦ ?_
  dsimp only [Pi.zero_apply]
  have hle : ¬ (Real.exp 1 < x) := not_lt.mpr (hx.le.trans (Real.exp_pos 1).le)
  rw [logSqParetoPDFReal_def, ite_eq_right_iff.mpr fun h ↦ absurd h hle, ENNReal.ofReal_zero]

theorem survivalFun_logSqParetoMeasure (x : ℝ) :
    survivalFun logSqParetoMeasure x =
      if x ≤ Real.exp 1 then 1 else Real.exp 1 / (x * Real.log x ^ 2) := by
  rw [survivalFun_eq_measureReal_Ioi, Measure.real]
  split_ifs with hx
  · have hsub : Set.Ioi (Real.exp 1) ⊆ Set.Ioi x := Set.Ioi_subset_Ioi hx
    have hge1 : logSqParetoMeasure (Set.Ioi (Real.exp 1)) ≤ logSqParetoMeasure (Set.Ioi x) :=
      measure_mono hsub
    have h1 : logSqParetoMeasure (Set.Ioi (Real.exp 1)) = 1 := by
      rw [logSqParetoMeasure_Ioi_of_le le_rfl, Real.log_exp, one_pow, mul_one,
        div_self (Real.exp_ne_zero 1), ENNReal.ofReal_one]
    have hle1 : logSqParetoMeasure (Set.Ioi x) ≤ 1 := prob_le_one
    rw [h1] at hge1
    rw [le_antisymm hle1 hge1, ENNReal.toReal_one]
  · have hgt : Real.exp 1 < x := not_le.mp hx
    have hx0 : 0 < x := (Real.exp_pos 1).trans hgt
    have hlog : 0 < Real.log x := Real.log_pos ((Real.one_lt_exp_iff.mpr one_pos).trans hgt)
    rw [logSqParetoMeasure_Ioi_of_le hgt.le, ENNReal.toReal_ofReal (by positivity)]

theorem continuous_cdf_logSqParetoMeasure : Continuous (cdf logSqParetoMeasure) := by
  have hnull : NullSingletonClass logSqParetoMeasure :=
    ⟨fun x ↦ withDensity_absolutelyContinuous volume _ Real.volume_singleton⟩
  exact Measure.continuous_cdf_of_noAtoms logSqParetoMeasure

theorem rightEndpoint_logSqParetoMeasure : rightEndpoint logSqParetoMeasure = ⊤ := by
  rw [rightEndpoint_eq_top_iff]
  intro x
  rw [← survivalFun_pos_iff_cdf_lt_one, survivalFun_logSqParetoMeasure]
  split_ifs with hx
  · exact one_pos
  · have hgt : Real.exp 1 < x := not_le.mp hx
    have hx0 : 0 < x := (Real.exp_pos 1).trans hgt
    have hlog : 0 < Real.log x := Real.log_pos ((Real.one_lt_exp_iff.mpr one_pos).trans hgt)
    positivity

theorem integrable_id_logSqParetoMeasure : Integrable id logSqParetoMeasure := by
  refine integrable_id_of_integrableOn_survivalFun_Ioi_zero logSqParetoMeasure
    logSqParetoMeasure_Iio_zero ?_
  rw [← Set.Ioc_union_Ioi_eq_Ioi (Real.exp_pos 1).le]
  refine IntegrableOn.union ?_ ?_
  · exact (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).congr_fun
      (fun x hx ↦ ((survivalFun_logSqParetoMeasure x).trans
        (ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h)).symm) measurableSet_Ioc
  · have hint : IntegrableOn (fun t : ℝ ↦ t⁻¹ / Real.log t ^ 2) (Set.Ioi (Real.exp 1)) :=
      integrableOn_inv_div_log_sq_Ioi (Real.one_lt_exp_iff.mpr one_pos)
    refine MeasureTheory.IntegrableOn.congr_fun (Integrable.const_mul hint (Real.exp 1))
      (fun x (hx : Real.exp 1 < x) ↦ ?_) measurableSet_Ioi
    rw [survivalFun_logSqParetoMeasure, ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt.mpr h)]
    ring

theorem integral_id_logSqParetoMeasure :
    ∫ x, x ∂logSqParetoMeasure = 2 * Real.exp 1 := by
  rw [← integral_survivalFun_Ioi_zero_eq_integral logSqParetoMeasure_Iio_zero
    integrable_id_logSqParetoMeasure]
  have h1 : IntegrableOn (survivalFun logSqParetoMeasure) (Set.Ioc 0 (Real.exp 1)) :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).congr_fun
      (fun x hx ↦ ((survivalFun_logSqParetoMeasure x).trans
        (ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h)).symm) measurableSet_Ioc
  have h2 : IntegrableOn (survivalFun logSqParetoMeasure) (Set.Ioi (Real.exp 1)) := by
    refine MeasureTheory.IntegrableOn.congr_fun
      (Integrable.const_mul (integrableOn_inv_div_log_sq_Ioi
        (Real.one_lt_exp_iff.mpr one_pos)) (Real.exp 1))
      (fun x (hx : Real.exp 1 < x) ↦ ?_) measurableSet_Ioi
    rw [survivalFun_logSqParetoMeasure, ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt.mpr h)]
    ring
  rw [← Set.Ioc_union_Ioi_eq_Ioi (Real.exp_pos 1).le,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi h1 h2]
  have hI1 : ∫ x in Set.Ioc 0 (Real.exp 1), survivalFun logSqParetoMeasure x = Real.exp 1 := by
    have heq : ∫ x in Set.Ioc 0 (Real.exp 1), survivalFun logSqParetoMeasure x =
        ∫ _ in Set.Ioc 0 (Real.exp 1), (1 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
        rw [survivalFun_logSqParetoMeasure, ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h]
    rw [heq, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioc_of_le (Real.exp_pos 1).le, sub_zero]
  have hI2 : ∫ x in Set.Ioi (Real.exp 1), survivalFun logSqParetoMeasure x = Real.exp 1 := by
    have heq : ∫ x in Set.Ioi (Real.exp 1), survivalFun logSqParetoMeasure x =
        Real.exp 1 * ∫ x in Set.Ioi (Real.exp 1), x⁻¹ / Real.log x ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : Real.exp 1 < x) ↦ ?_
      rw [survivalFun_logSqParetoMeasure, ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt.mpr h)]
      ring
    rw [heq, integral_inv_div_log_sq_Ioi (Real.one_lt_exp_iff.mpr one_pos), Real.log_exp,
      inv_one, mul_one]
  rw [hI1, hI2]
  ring

theorem inMaxDomainOfAttraction_logSqParetoMeasure :
    InMaxDomainOfAttraction logSqParetoMeasure (generalizedExtremeValueMeasure 0 1 1) := by
  have heq :
      InMaxDomainOfAttraction logSqParetoMeasure (frechetMeasure 1) ↔
        InMaxDomainOfAttraction logSqParetoMeasure (generalizedExtremeValueMeasure 0 1 1) := by
    simpa only [inv_one] using
      inMaxDomainOfAttraction_frechetMeasure_iff_generalizedExtremeValueMeasure
        logSqParetoMeasure one_pos one_pos 0
  rw [← heq, inMaxDomainOfAttraction_frechetMeasure_iff_isRegularlyVarying _ one_pos]
  refine ⟨rightEndpoint_logSqParetoMeasure, ?_⟩
  have hL :
      Asymptotics.IsSlowlyVarying
        (fun x : ℝ ↦ Real.exp 1 * ((Real.log x)⁻¹ * (Real.log x)⁻¹)) :=
    (Asymptotics.isSlowlyVarying_inv_log.mul Asymptotics.isSlowlyVarying_inv_log).const_mul
      (Real.exp_pos 1)
  have hrv : Asymptotics.IsRegularlyVarying
      (fun x : ℝ ↦ x ^ (-1 : ℝ) * (Real.exp 1 * ((Real.log x)⁻¹ * (Real.log x)⁻¹))) (-1) :=
    hL.rpow_mul (-1)
  refine hrv.congr ?_
  filter_upwards [eventually_gt_atTop (Real.exp 1)] with x hx
  have hx0 : 0 < x := (Real.exp_pos 1).trans hx
  rw [survivalFun_logSqParetoMeasure, ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt.mpr h),
    Real.rpow_neg_one]
  ring

end Papers.arxiv_2602_18756
