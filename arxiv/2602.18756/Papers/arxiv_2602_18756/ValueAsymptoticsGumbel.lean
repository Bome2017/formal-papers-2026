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

public import Papers.arxiv_2602_18756.ValueAsymptoticsBasic

import PaperLib.Probability.ExtremeValue.GumbelScaling
import PaperLib.Probability.ExtremeValue.VonMises
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gumbel De Haan Quantile Smoothing and Tail-Integral Transfer

Logarithmically averaged Gumbel quantile sequence `gumbelAvgQuantile`, the smoothed Gumbel
scale/location pair `(V, â)`, and the discrete Gumbel-domain counterexample
`evtQuantile_increment_gumbel_counterexample` refuting literal `lem:quantile-increment`
(`Main.tex:2294–2300`) for `arXiv:2602.18756`, bypassing the false increment claim while preserving
all asymptotic properties (`V(n) = U(n) + o(â(n))`, `n (V(n + 1) - V(n)) / â(n) → 1`, and uniform
tail-integral convergence).

## Main declarations

- `Papers.arxiv_2602_18756.gumbelAvgQuantile`,
  `Papers.arxiv_2602_18756.exists_smooth_gumbel_pair`: logarithmically averaged quantile sequence
  and smoothed Gumbel scale/location pair `(V, â)`.
- `Papers.arxiv_2602_18756.evtQuantile_increment_gumbel_counterexample`: explicit discrete
  Gumbel-domain counterexample where `U(n + 1) - U(n) = 0` infinitely often while
  `0 < gumbelScale μ n`.
-/

public section

namespace Papers.arxiv_2602_18756

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability
open scoped Asymptotics

/-- Logarithmic-average quantile `V_avg(n) = ∫ u in n..(e * n), U(u) / u du`. -/
noncomputable def gumbelAvgQuantile (μ : Measure ℝ) (n : ℕ) : ℝ :=
  ∫ u in (n : ℝ)..(Real.exp 1 * n), evtQuantile μ u / u

theorem gumbelAvgQuantile_def (μ : Measure ℝ) (n : ℕ) :
    gumbelAvgQuantile μ n = ∫ u in (n : ℝ)..(Real.exp 1 * n), evtQuantile μ u / u := by
  rfl

private theorem intervalIntegrable_evtQuantile_div_id (μ : Measure ℝ) {a b : ℝ}
    (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun u : ℝ ↦ evtQuantile μ u / u) volume a b := by
  have hmono : MonotoneOn (evtQuantile μ) (Set.uIcc a b) :=
    (monotoneOn_evtQuantile μ).mono fun _ hu ↦
      ha.trans_le (by rwa [Set.uIcc_of_le hab] at hu : _ ∈ Set.Icc a b).1
  have hU_int : IntervalIntegrable (evtQuantile μ) volume a b :=
    hmono.intervalIntegrable
  have hinv_cont : ContinuousOn (fun u : ℝ ↦ u⁻¹) (Set.uIcc a b) :=
    continuousOn_inv₀.mono fun u hu ↦
      ((zero_lt_one.trans ha).trans_le
        (by rwa [Set.uIcc_of_le hab] at hu : _ ∈ Set.Icc a b).1).ne'
  refine (hU_int.mul_continuousOn hinv_cont).congr_ae ?_
  exact Eventually.of_forall fun u ↦ (div_eq_mul_inv (evtQuantile μ u) u).symm

theorem tendsto_gumbelAvgQuantile_sub_div (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 0)) :
    Tendsto (fun n : ℕ ↦ (gumbelAvgQuantile μ n - evtQuantile μ n) / gumbelScale μ n)
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have hDH := isDeHaan_evtQuantile_gumbel μ hdoa
  have ha_pos := gumbelScale_eventually_pos μ hdoa
  have hlog_int : ∫ t in (1 : ℝ)..Real.exp 1, Real.log t / t = 1 / 2 := by
    have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) (Real.exp 1),
        HasDerivAt (fun s : ℝ ↦ (Real.log s) ^ 2 / 2) (Real.log t / t) t := fun t ht ↦ by
      rw [Set.uIcc_of_le (Real.one_le_exp zero_le_one)] at ht
      have ht0 : t ≠ 0 := (zero_lt_one.trans_le ht.1).ne'
      convert ((Real.hasDerivAt_log ht0).pow 2).div_const 2 using 1
      ring
    have hcont : ContinuousOn (fun t : ℝ ↦ Real.log t / t) (Set.uIcc (1 : ℝ) (Real.exp 1)) := by
      refine ContinuousOn.div (Real.continuousOn_log.mono fun t ht ↦ ?_) continuousOn_id
        fun t ht ↦ ?_
      · rw [Set.uIcc_of_le (Real.one_le_exp zero_le_one)] at ht
        exact (zero_lt_one.trans_le ht.1).ne'
      · rw [Set.uIcc_of_le (Real.one_le_exp zero_le_one)] at ht
        exact (zero_lt_one.trans_le ht.1).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    norm_num [Real.log_exp]
  let F : ℕ → ℝ → ℝ := fun n t ↦
    ((evtQuantile μ ((n : ℝ) * t) - evtQuantile μ n) / gumbelScale μ n) / t
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Set.Ioc 1 (Real.exp 1))) :=
    fun n ↦ (((((measurable_evtQuantile μ).comp (measurable_const.mul measurable_id)).sub
      measurable_const).div_const _).div measurable_id).aestronglyMeasurable.mono_measure
      Measure.restrict_le_self
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually ha_pos)
  let N : ℕ := max N0 2
  have hF_bd : ∀ k : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Ioc 1 (Real.exp 1))), ‖F (k + N) t‖ ≤ 1 := by
    intro k
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    let n := k + N
    have hn_ge2 : (2 : ℕ) ≤ n := (le_max_right N0 2).trans (Nat.le_add_left N k)
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hnt_ge : (n : ℝ) ≤ (n : ℝ) * t :=
      le_mul_of_one_le_right (by positivity) ht.1.le
    have hnt_le : (n : ℝ) * t ≤ Real.exp 1 * (n : ℝ) := by
      have : t ≤ Real.exp 1 := ht.2
      nlinarith [show (0 : ℝ) ≤ n by positivity]
    have hU_lo : evtQuantile μ n ≤ evtQuantile μ ((n : ℝ) * t) :=
      monotoneOn_evtQuantile μ hn1 (hn1.trans_le hnt_ge) hnt_ge
    have hU_hi : evtQuantile μ ((n : ℝ) * t) ≤ evtQuantile μ (Real.exp 1 * n) :=
      monotoneOn_evtQuantile μ (hn1.trans_le hnt_ge) (hn1.trans_le (hnt_ge.trans hnt_le)) hnt_le
    have ha_n : 0 < gumbelScale μ n :=
      hN0 n ((le_max_left N0 2).trans (Nat.le_add_left N k))
    have hnum_nn : 0 ≤ (evtQuantile μ ((n : ℝ) * t) - evtQuantile μ n) / gumbelScale μ n :=
      div_nonneg (sub_nonneg.mpr hU_lo) ha_n.le
    have hnum_le : (evtQuantile μ ((n : ℝ) * t) - evtQuantile μ n) / gumbelScale μ n ≤ 1 := by
      rw [div_le_one ha_n, gumbelScale_def]
      linarith
    have hFt_nn : 0 ≤ F n t := div_nonneg hnum_nn (zero_lt_one.trans ht.1).le
    rw [Real.norm_eq_abs, abs_of_nonneg hFt_nn]
    calc
      F n t ≤ 1 / t := div_le_div_of_nonneg_right hnum_le (zero_lt_one.trans ht.1).le
      _ ≤ 1 := (div_le_one (zero_lt_one.trans ht.1)).mpr ht.1.le
  have hF_lim : ∀ᵐ t ∂(volume.restrict (Set.Ioc 1 (Real.exp 1))),
      Tendsto (fun k : ℕ ↦ F (k + N) t) atTop (𝓝 (Real.log t / t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht.1
    have h1 := ((hDH.tendsto_sub_div_mul_right ht0).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N))).div_const t
    rw [one_mul] at h1
    exact h1.congr fun k ↦ by dsimp [F, Function.comp_apply]
  have hbound_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioc 1 (Real.exp 1)) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hdct := tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ))
    (fun k ↦ hF_meas (k + N)) hbound_int hF_bd hF_lim
  have hrhs_eq : ∫ t in Set.Ioc (1 : ℝ) (Real.exp 1), Real.log t / t = 1 / 2 := by
    rw [← intervalIntegral.integral_of_le (Real.one_le_exp zero_le_one)]
    exact hlog_int
  rw [hrhs_eq] at hdct
  have h_eq_fn : ∀ᶠ n : ℕ in atTop,
      (gumbelAvgQuantile μ n - evtQuantile μ n) / gumbelScale μ n =
        ∫ t in Set.Ioc (1 : ℝ) (Real.exp 1), F n t := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn2 : (2 : ℕ) ≤ n := (le_max_right N0 2).trans hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hn_pos : (0 : ℝ) < n := zero_lt_one.trans hn1
    have han : 0 < gumbelScale μ n := hN0 n ((le_max_left N0 2).trans hn)
    have hle_exp : (n : ℝ) ≤ Real.exp 1 * n :=
      le_mul_of_one_le_left hn_pos.le (Real.one_le_exp zero_le_one)
    have hint1 : IntervalIntegrable (fun u : ℝ ↦ evtQuantile μ u / u) volume n (Real.exp 1 * n) :=
      intervalIntegrable_evtQuantile_div_id μ hn1 hle_exp
    have hint2 :
        IntervalIntegrable (fun u : ℝ ↦ evtQuantile μ n / u) volume n (Real.exp 1 * n) := by
      have hinv : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume (n : ℝ) (Real.exp 1 * n) :=
        (continuousOn_inv₀.mono fun u hu ↦ by
          rw [Set.uIcc_of_le hle_exp] at hu
          exact (hn_pos.trans_le hu.1).ne').intervalIntegrable
      exact (hinv.const_mul (evtQuantile μ n)).congr_ae
        (Eventually.of_forall fun u ↦ (div_eq_mul_inv _ _).symm)
    have hconst_int :
        ∫ u in (n : ℝ)..(Real.exp 1 * n), evtQuantile μ n / u = evtQuantile μ n := by
      have hfun : (fun u : ℝ ↦ evtQuantile μ n / u) = fun u ↦ evtQuantile μ n * u⁻¹ :=
        funext fun u ↦ div_eq_mul_inv _ _
      rw [hfun, intervalIntegral.integral_const_mul,
        integral_inv_of_pos hn_pos (hn_pos.trans_le hle_exp),
        mul_div_cancel_right₀ _ hn_pos.ne', Real.log_exp, mul_one]
    rw [gumbelAvgQuantile_def, ← hconst_int, ← intervalIntegral.integral_sub hint1 hint2,
      ← intervalIntegral.integral_div]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun u : ℝ ↦ (evtQuantile μ u - evtQuantile μ n) / u / gumbelScale μ n)
      (a := (1 : ℝ)) (b := Real.exp 1) hn_pos.ne'
    rw [mul_one, mul_comm (n : ℝ) (Real.exp 1)] at hcomp
    have hcomp_mul := congrArg (fun z : ℝ ↦ (n : ℝ) * z) hcomp
    rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hcomp_mul
    have hsub_eq : (∫ u in (n : ℝ)..(Real.exp 1 * n),
        (evtQuantile μ u - evtQuantile μ n) / u / gumbelScale μ n) =
        ∫ t in (1 : ℝ)..Real.exp 1, F n t := by
      rw [← hcomp_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp [F]
      field_simp [hn_pos.ne', han.ne']
    rw [← intervalIntegral.integral_of_le (Real.one_le_exp zero_le_one), ← hsub_eq]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    ring
  exact ((tendsto_add_atTop_iff_nat N).mp hdct).congr' (h_eq_fn.mono fun _ h ↦ h.symm)

theorem tendsto_mul_gumbelAvgQuantile_diff_div (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 0)) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) * (gumbelAvgQuantile μ (n + 1) - gumbelAvgQuantile μ n) / gumbelScale μ n)
      atTop (𝓝 1) := by
  have hDH := isDeHaan_evtQuantile_gumbel μ hdoa
  have ha_pos := gumbelScale_eventually_pos μ hdoa
  have hn_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (((n + 1 : ℕ) : ℝ) / n)) atTop (𝓝 1) := by
    have hinv_within : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_inv_atTop_zero, (eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦ inv_ne_zero hx.ne'⟩
    have h1 : Tendsto (fun x : ℝ ↦ x * Real.log (1 + x⁻¹)) atTop (𝓝 1) := by
      have hder : HasDerivAt Real.log 1 1 := by simpa using Real.hasDerivAt_log one_ne_zero
      have hlim := hder.tendsto_slope_zero.comp hinv_within
      refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ ?_)
      simp [Function.comp_apply]
    refine (h1.comp tendsto_natCast_atTop_atTop).congr'
      ((eventually_ge_atTop (1 : ℕ)).mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < n := by positivity
    dsimp [Function.comp_apply]
    congr 2
    push_cast
    field_simp [hn_pos.ne']
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := min (ε / 5) (1 / 4)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  let c : ℝ := Real.exp η
  have hc1 : 1 < c := Real.one_lt_exp_iff.mpr hη
  have hlogc : Real.log c = η := Real.log_exp η
  have hlim1 : Tendsto (fun n : ℕ ↦
      (evtQuantile μ (Real.exp 1 * n) - evtQuantile μ n) / gumbelScale μ n) atTop (𝓝 1) := by
    have h := (hDH.tendsto_sub_div (Real.exp_pos 1)).comp tendsto_natCast_atTop_atTop
    rw [one_mul, Real.log_exp] at h
    exact h.congr fun _ ↦ rfl
  have hlim2 : Tendsto (fun n : ℕ ↦
      (evtQuantile μ (c * n) - evtQuantile μ n) / gumbelScale μ n) atTop (𝓝 η) := by
    have h := (hDH.tendsto_sub_div (zero_lt_one.trans hc1)).comp tendsto_natCast_atTop_atTop
    rw [one_mul, hlogc] at h
    exact h.congr fun _ ↦ rfl
  have hlim3 : Tendsto (fun n : ℕ ↦
      (evtQuantile μ (Real.exp 1 * c * n) - evtQuantile μ n) / gumbelScale μ n)
      atTop (𝓝 (1 + η)) := by
    have h := (hDH.tendsto_sub_div (mul_pos (Real.exp_pos 1) (zero_lt_one.trans hc1))).comp
      tendsto_natCast_atTop_atTop
    rw [one_mul, Real.log_mul (Real.exp_ne_zero 1) (zero_lt_one.trans hc1).ne', Real.log_exp,
      hlogc] at h
    exact h.congr fun n ↦ by dsimp [Function.comp_apply]
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually ha_pos)
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp
    (hlim1.eventually (Ioo_mem_nhds (by linarith : 1 - η < 1) (by linarith : 1 < 1 + η)))
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp
    (hlim2.eventually (Ioo_mem_nhds (by linarith : η - η < η) (by linarith : η < η + η)))
  obtain ⟨N3, hN3⟩ := eventually_atTop.mp
    (hlim3.eventually (Ioo_mem_nhds (by linarith : 1 + η - η < 1 + η)
      (by linarith : 1 + η < 1 + η + η)))
  obtain ⟨N4, hN4⟩ := eventually_atTop.mp (hn_log.eventually
    (Ioo_mem_nhds (by linarith : 1 - η < 1) (by linarith : 1 < 1 + η)))
  obtain ⟨N5, hN5⟩ := exists_nat_gt (1 / (c - 1))
  let N : ℕ := max (max N0 N1) (max (max N2 N3) (max N4 (max N5 2)))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn0 : N0 ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn1 : N1 ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn2 : N2 ≤ n :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hn
  have hn3 : N3 ≤ n :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hn
  have hn4 : N4 ≤ n :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _) |>.trans hn
  have hn5 : N5 ≤ n :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _) |>.trans hn
  have hn_ge2 : 2 ≤ n :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _) |>.trans hn
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans hn_gt1
  have han : 0 < gumbelScale μ n := hN0 n hn0
  have hn1_le_cn : (n + 1 : ℝ) ≤ c * n := by
    have : 1 / (c - 1) < n := hN5.trans_le (by exact_mod_cast hn5)
    have := (div_lt_iff₀ (sub_pos.mpr hc1)).mp this
    linarith
  have he_n_ge : (n + 1 : ℝ) ≤ Real.exp 1 * n := by
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn_ge2
    nlinarith
  have hf_int : ∀ a b : ℝ, (n : ℝ) ≤ a → a ≤ b →
      IntervalIntegrable (fun u : ℝ ↦ evtQuantile μ u / u) volume a b := fun a b ha hab ↦
    intervalIntegrable_evtQuantile_div_id μ (hn_gt1.trans_le ha) hab
  have hdiff_eq :
      gumbelAvgQuantile μ (n + 1) - gumbelAvgQuantile μ n =
        (∫ u in (Real.exp 1 * n)..(Real.exp 1 * ((n + 1 : ℕ) : ℝ)), evtQuantile μ u / u) -
          ∫ u in (n : ℝ)..((n + 1 : ℕ) : ℝ), evtQuantile μ u / u := by
    have h1 :
        (∫ u in (n : ℝ)..((n + 1 : ℕ) : ℝ), evtQuantile μ u / u) +
          (∫ u in ((n + 1 : ℕ) : ℝ)..(Real.exp 1 * n), evtQuantile μ u / u) =
          gumbelAvgQuantile μ n := by
      rw [gumbelAvgQuantile_def]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hf_int n (n + 1 : ℕ) le_rfl (by push_cast; linarith))
        (hf_int (n + 1 : ℕ) (Real.exp 1 * n) (by push_cast; linarith)
          (by push_cast; exact he_n_ge))
    have h2 :
        (∫ u in ((n + 1 : ℕ) : ℝ)..(Real.exp 1 * n), evtQuantile μ u / u) +
          (∫ u in (Real.exp 1 * n)..(Real.exp 1 * ((n + 1 : ℕ) : ℝ)), evtQuantile μ u / u) =
          gumbelAvgQuantile μ (n + 1) := by
      rw [gumbelAvgQuantile_def]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hf_int (n + 1 : ℕ) (Real.exp 1 * n) (by push_cast; linarith)
          (by push_cast; exact he_n_ge))
        (hf_int (Real.exp 1 * n) (Real.exp 1 * (n + 1 : ℕ)) (by linarith)
          (mul_le_mul_of_nonneg_left (by push_cast; linarith) (Real.exp_pos 1).le))
    linarith
  have hlog_eq1 : ∫ u in (n : ℝ)..((n + 1 : ℕ) : ℝ), (u⁻¹ : ℝ) =
      Real.log (((n + 1 : ℕ) : ℝ) / n) :=
    integral_inv_of_pos hn_pos (by push_cast; linarith)
  have hlog_eq2 : ∫ u in (Real.exp 1 * n)..(Real.exp 1 * ((n + 1 : ℕ) : ℝ)), (u⁻¹ : ℝ) =
      Real.log (((n + 1 : ℕ) : ℝ) / n) := by
    rw [integral_inv_of_pos (mul_pos (Real.exp_pos 1) hn_pos)
      (mul_pos (Real.exp_pos 1) (by positivity))]
    congr 1
    field_simp [(Real.exp_ne_zero 1), hn_pos.ne']
  have hbox_mono : ∀ {a b lo hi : ℝ}, 1 < a → a ≤ b →
      (∀ u ∈ Set.Icc a b, lo ≤ evtQuantile μ u ∧ evtQuantile μ u ≤ hi) →
      lo * Real.log (b / a) ≤ (∫ u in a..b, evtQuantile μ u / u) ∧
        (∫ u in a..b, evtQuantile μ u / u) ≤ hi * Real.log (b / a) := by
    intro a b lo hi ha hab hbd
    have ha_pos : 0 < a := zero_lt_one.trans ha
    have hinv_int : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume a b :=
      (continuousOn_inv₀.mono fun u hu ↦ by
        rw [Set.uIcc_of_le hab] at hu
        exact (ha_pos.trans_le hu.1).ne').intervalIntegrable
    have hf_ab := intervalIntegrable_evtQuantile_div_id μ ha hab
    have hint_c : ∀ C : ℝ, IntervalIntegrable (fun u : ℝ ↦ C / u) volume a b := fun C ↦
      (hinv_int.const_mul C).congr_ae (Eventually.of_forall fun u ↦ (div_eq_mul_inv C u).symm)
    have hlog : ∫ u in a..b, (u⁻¹ : ℝ) = Real.log (b / a) :=
      integral_inv_of_pos ha_pos (ha_pos.trans_le hab)
    constructor
    · have hle := intervalIntegral.integral_mono_on hab (hint_c lo) hf_ab fun u hu ↦
        div_le_div_of_nonneg_right (hbd u hu).1 (ha_pos.trans_le hu.1).le
      rwa [show (fun u : ℝ ↦ lo / u) = fun u ↦ lo * u⁻¹ by ext u; exact div_eq_mul_inv _ _,
        intervalIntegral.integral_const_mul, hlog] at hle
    · have hle := intervalIntegral.integral_mono_on hab hf_ab (hint_c hi) fun u hu ↦
        div_le_div_of_nonneg_right (hbd u hu).2 (ha_pos.trans_le hu.1).le
      rwa [show (fun u : ℝ ↦ hi / u) = fun u ↦ hi * u⁻¹ by ext u; exact div_eq_mul_inv _ _,
        intervalIntegral.integral_const_mul, hlog] at hle
  have hb1 := hbox_mono hn_gt1 (by push_cast; linarith : (n : ℝ) ≤ (n + 1 : ℕ)) fun u hu ↦ by
    have hu_cn : u ≤ c * n := hu.2.trans (by push_cast; exact hn1_le_cn)
    exact ⟨monotoneOn_evtQuantile μ hn_gt1 (hn_gt1.trans_le hu.1) hu.1,
      monotoneOn_evtQuantile μ (hn_gt1.trans_le hu.1) (hn_gt1.trans_le (hu.1.trans hu_cn)) hu_cn⟩
  have hb2 := hbox_mono
    (hn_gt1.trans_le (le_mul_of_one_le_left hn_pos.le (Real.one_le_exp zero_le_one)))
    (mul_le_mul_of_nonneg_left (by push_cast; linarith : (n : ℝ) ≤ (n + 1 : ℕ))
      (Real.exp_pos 1).le)
    fun u hu ↦ by
      have hu_gt : 1 < u := hn_gt1.trans_le
        ((le_mul_of_one_le_left hn_pos.le (Real.one_le_exp zero_le_one)).trans hu.1)
      have hu_le : u ≤ Real.exp 1 * c * n := hu.2.trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by push_cast; exact hn1_le_cn) (Real.exp_pos 1).le)
      exact ⟨monotoneOn_evtQuantile μ
          (hn_gt1.trans_le (le_mul_of_one_le_left hn_pos.le (Real.one_le_exp zero_le_one)))
          hu_gt hu.1,
        monotoneOn_evtQuantile μ hu_gt (hu_gt.trans_le hu_le) hu_le⟩
  have hlog_eq_e : Real.log ((Real.exp 1 * ((n + 1 : ℕ) : ℝ)) / (Real.exp 1 * n)) =
      Real.log (((n + 1 : ℕ) : ℝ) / n) := by
    congr 1; field_simp [(Real.exp_ne_zero 1), hn_pos.ne']
  rw [hlog_eq_e] at hb2
  have hlog_pos : 0 < Real.log (((n + 1 : ℕ) : ℝ) / n) := by
    apply Real.log_pos; rw [one_lt_div hn_pos]; push_cast; linarith
  have hlo_diff :
      (evtQuantile μ (Real.exp 1 * n) - evtQuantile μ (c * n)) *
        Real.log (((n + 1 : ℕ) : ℝ) / n) ≤
        gumbelAvgQuantile μ (n + 1) - gumbelAvgQuantile μ n := by
    rw [hdiff_eq]; linarith [hb1.2, hb2.1]
  have hhi_diff :
      gumbelAvgQuantile μ (n + 1) - gumbelAvgQuantile μ n ≤
        (evtQuantile μ (Real.exp 1 * c * n) - evtQuantile μ n) *
          Real.log (((n + 1 : ℕ) : ℝ) / n) := by
    rw [hdiff_eq]; linarith [hb1.1, hb2.2]
  have h1_int := hN1 n hn1
  have h2_int := hN2 n hn2
  have h3_int := hN3 n hn3
  have h4_int := hN4 n hn4
  have h_low_rat : 1 - 3 * η ≤
      (evtQuantile μ (Real.exp 1 * n) - evtQuantile μ (c * n)) / gumbelScale μ n := by
    have hsplit : (evtQuantile μ (Real.exp 1 * n) - evtQuantile μ (c * n)) / gumbelScale μ n =
        (evtQuantile μ (Real.exp 1 * n) - evtQuantile μ n) / gumbelScale μ n -
          (evtQuantile μ (c * n) - evtQuantile μ n) / gumbelScale μ n := by ring
    rw [hsplit]
    linarith [h1_int.1, h2_int.2]
  have h_hi_rat :
      (evtQuantile μ (Real.exp 1 * c * n) - evtQuantile μ n) / gumbelScale μ n ≤ 1 + 2 * η := by
    linarith [h3_int.2]
  have h_mul_lo : (1 - 3 * η) * (1 - η) ≤
      (n : ℝ) * (gumbelAvgQuantile μ (n + 1) - gumbelAvgQuantile μ n) / gumbelScale μ n := by
    have h1 : (1 - 3 * η) * ((n : ℝ) * Real.log (((n + 1 : ℕ) : ℝ) / n)) ≤
        (n : ℝ) * (gumbelAvgQuantile μ (n + 1) - gumbelAvgQuantile μ n) / gumbelScale μ n := by
      have hscale :
          ((evtQuantile μ (Real.exp 1 * n) - evtQuantile μ (c * n)) / gumbelScale μ n) *
            ((n : ℝ) * Real.log (((n + 1 : ℕ) : ℝ) / n)) ≤
            (n : ℝ) * (gumbelAvgQuantile μ (n + 1) - gumbelAvgQuantile μ n) /
              gumbelScale μ n := by
        rw [show ((evtQuantile μ (Real.exp 1 * n) - evtQuantile μ (c * n)) / gumbelScale μ n) *
            ((n : ℝ) * Real.log (((n + 1 : ℕ) : ℝ) / n)) =
            (n : ℝ) * ((evtQuantile μ (Real.exp 1 * n) - evtQuantile μ (c * n)) *
              Real.log (((n + 1 : ℕ) : ℝ) / n)) / gumbelScale μ n by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlo_diff hn_pos.le) han.le
      exact (mul_le_mul_of_nonneg_right h_low_rat (mul_nonneg hn_pos.le hlog_pos.le)).trans hscale
    have h2 : (1 - 3 * η) * (1 - η) ≤
        (1 - 3 * η) * ((n : ℝ) * Real.log (((n + 1 : ℕ) : ℝ) / n)) := by
      apply mul_le_mul_of_nonneg_left h4_int.1.le
      have : η ≤ 1 / 4 := min_le_right _ _
      linarith
    exact h2.trans h1
  have h_mul_hi :
      (n : ℝ) * (gumbelAvgQuantile μ (n + 1) - gumbelAvgQuantile μ n) / gumbelScale μ n ≤
        (1 + 2 * η) * (1 + η) := by
    have h1 : (n : ℝ) * (gumbelAvgQuantile μ (n + 1) - gumbelAvgQuantile μ n) / gumbelScale μ n ≤
        ((evtQuantile μ (Real.exp 1 * c * n) - evtQuantile μ n) / gumbelScale μ n) *
          ((n : ℝ) * Real.log (((n + 1 : ℕ) : ℝ) / n)) := by
      rw [show ((evtQuantile μ (Real.exp 1 * c * n) - evtQuantile μ n) / gumbelScale μ n) *
          ((n : ℝ) * Real.log (((n + 1 : ℕ) : ℝ) / n)) =
          (n : ℝ) * ((evtQuantile μ (Real.exp 1 * c * n) - evtQuantile μ n) *
            Real.log (((n + 1 : ℕ) : ℝ) / n)) / gumbelScale μ n by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhi_diff hn_pos.le) han.le
    have h2 : ((evtQuantile μ (Real.exp 1 * c * n) - evtQuantile μ n) / gumbelScale μ n) *
        ((n : ℝ) * Real.log (((n + 1 : ℕ) : ℝ) / n)) ≤ (1 + 2 * η) * (1 + η) :=
      mul_le_mul h_hi_rat h4_int.2.le (mul_nonneg hn_pos.le hlog_pos.le) (by linarith)
    exact h1.trans h2
  have hη_bd1 : 1 - ε < (1 - 3 * η) * (1 - η) := by
    have hη_e : η ≤ ε / 5 := min_le_left _ _
    have hη_sq : 0 ≤ 3 * η ^ 2 := by positivity
    nlinarith
  have hη_bd2 : (1 + 2 * η) * (1 + η) < 1 + ε := by
    have hη_e : η ≤ ε / 5 := min_le_left _ _
    have hη_h : η ≤ 1 / 4 := min_le_right _ _
    have hη_sq : η ^ 2 ≤ (1 / 4) * (ε / 5) := by
      rw [sq]; exact mul_le_mul hη_h hη_e hη.le (by norm_num)
    nlinarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem exists_smooth_gumbel_pair (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 0)) :
    ∃ V aHat : ℕ → ℝ,
      (∀ᶠ n in atTop, 0 < aHat n) ∧
      (fun n : ℕ ↦ gumbelScale μ n) ~[atTop] aHat ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - aHat (n - 1) / aHat n)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (V n - evtQuantile μ n) / aHat n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (V (n + 1) - V n) / aHat n) atTop (𝓝 1) ∧
      (∀ y : ℝ, Tendsto (fun n : ℕ ↦ (n : ℝ) * survivalFun μ (V n + aHat n * y))
        atTop (𝓝 (Real.exp (-y)))) ∧
      (∀ B : ℝ, TendstoUniformlyOn
        (fun (n : ℕ) (y : ℝ) ↦
          ((n : ℝ) / aHat n) * ∫ u in Set.Ioi (V n + aHat n * y), survivalFun μ u)
        (fun y ↦ Real.exp (-y)) atTop (Set.Icc (-B) B)) := by
  obtain ⟨aHat, haHat_pos, ha_eq, haHat_diff⟩ := exists_smooth_equiv_gumbelScale μ hdoa
  let V : ℕ → ℝ := fun n ↦ gumbelAvgQuantile μ n - aHat n / 2
  have ha_pos := tendsto_natCast_atTop_atTop.eventually (gumbelScale_eventually_pos μ hdoa)
  have hrat_lim : Tendsto (fun n : ℕ ↦ gumbelScale μ n / aHat n) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (haHat_pos.mono fun _ h ↦ h.ne')).mp ha_eq
  have hinv_rat : Tendsto (fun n : ℕ ↦ aHat n / gumbelScale μ n) atTop (𝓝 1) := by
    have h1 := hrat_lim.inv₀ one_ne_zero
    rw [inv_one] at h1
    exact h1.congr fun n ↦ by rw [inv_div]
  have hV_sub : Tendsto (fun n : ℕ ↦ (V n - evtQuantile μ n) / aHat n) atTop (𝓝 0) := by
    have h1 := ((tendsto_gumbelAvgQuantile_sub_div μ hdoa).mul hrat_lim).sub_const (1 / 2 : ℝ)
    norm_num at h1
    refine h1.congr' ((ha_pos.and haHat_pos).mono fun n ⟨han, haHn⟩ ↦ ?_)
    dsimp [V]
    field_simp [han.ne', haHn.ne']
    ring
  have hV_sub_a :
      Tendsto (fun n : ℕ ↦ (V n - evtQuantile μ n) / gumbelScale μ n) atTop (𝓝 0) := by
    have h1 := hV_sub.mul hinv_rat
    rw [zero_mul] at h1
    refine h1.congr' ((ha_pos.and haHat_pos).mono fun n ⟨han, haHn⟩ ↦ ?_)
    field_simp [han.ne', haHn.ne']
  have haHat_succ :
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (aHat (n + 1) / aHat n - 1)) atTop (𝓝 0) :=
    Asymptotics.tendsto_mul_div_succ_sub_one_of_tendsto_mul_one_sub_div haHat_pos haHat_diff
  have hV_inc : Tendsto (fun n : ℕ ↦ (n : ℝ) * (V (n + 1) - V n) / aHat n) atTop (𝓝 1) := by
    have h1 := ((tendsto_mul_gumbelAvgQuantile_diff_div μ hdoa).mul hrat_lim).sub
      (haHat_succ.const_mul (1 / 2 : ℝ))
    rw [one_mul, mul_zero, sub_zero] at h1
    refine h1.congr' ((ha_pos.and haHat_pos).mono fun n ⟨han, haHn⟩ ↦ ?_)
    dsimp [V]
    field_simp [han.ne', haHn.ne']
    ring
  have hsurv : ∀ y : ℝ, Tendsto (fun n : ℕ ↦ (n : ℝ) * survivalFun μ (V n + aHat n * y))
      atTop (𝓝 (Real.exp (-y))) := by
    intro y
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    have hcont : ContinuousAt (fun z : ℝ ↦ Real.exp (-z)) y := by fun_prop
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp
      (hcont.eventually (Metric.ball_mem_nhds _ (half_pos hε)))
    have hlo : Real.exp (-y) - ε / 2 < Real.exp (-(y + η / 2)) := by
      have := hball (Metric.mem_ball.mpr (show dist (y + η / 2) y < η by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hη)]; exact half_lt_self hη))
      simp only [Set.mem_ofPred_eq, Real.dist_eq, abs_lt] at this; linarith
    have hhi : Real.exp (-(y - η / 2)) < Real.exp (-y) + ε / 2 := by
      have := hball (Metric.mem_ball.mpr (show dist (y - η / 2) y < η by
        rw [Real.dist_eq, show y - η / 2 - y = -(η / 2) by ring, abs_neg,
          abs_of_pos (half_pos hη)]; exact half_lt_self hη))
      simp only [Set.mem_ofPred_eq, Real.dist_eq, abs_lt] at this; linarith
    have hy_shift : Tendsto
        (fun n : ℕ ↦ (V n - evtQuantile μ n) / gumbelScale μ n + (aHat n / gumbelScale μ n) * y)
        atTop (𝓝 y) := by
      simpa only [zero_add, one_mul] using hV_sub_a.add (hinv_rat.mul_const y)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ha_pos.and (hy_shift.eventually
      (Ioo_mem_nhds (by linarith : y - η / 2 < y) (by linarith : y < y + η / 2))) |>.and
      (((tendsto_gumbel_survival μ hdoa (y + η / 2)).eventually (Ioi_mem_nhds hlo)).and
        ((tendsto_gumbel_survival μ hdoa (y - η / 2)).eventually (Iio_mem_nhds hhi))))
    refine ⟨N, fun n hn ↦ ?_⟩
    rcases hN n hn with ⟨⟨han, hy_lo, hy_hi⟩, hS_lo, hS_hi⟩
    have harg1 : V n + aHat n * y ≤ evtQuantile μ n + gumbelScale μ n * (y + η / 2) := by
      have := mul_le_mul_of_nonneg_left hy_hi.le han.le
      rw [mul_add, mul_div_cancel₀ _ han.ne', ← mul_assoc, mul_div_cancel₀ _ han.ne'] at this
      linarith
    have harg2 : evtQuantile μ n + gumbelScale μ n * (y - η / 2) ≤ V n + aHat n * y := by
      have := mul_le_mul_of_nonneg_left hy_lo.le han.le
      rw [mul_add, mul_div_cancel₀ _ han.ne', ← mul_assoc, mul_div_cancel₀ _ han.ne'] at this
      linarith
    have h1 := mul_le_mul_of_nonneg_left (antitone_survivalFun μ harg1) (Nat.cast_nonneg n)
    have h2 := mul_le_mul_of_nonneg_left (antitone_survivalFun μ harg2) (Nat.cast_nonneg n)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have htail : ∀ B : ℝ, TendstoUniformlyOn
      (fun (n : ℕ) (y : ℝ) ↦
        ((n : ℝ) / aHat n) * ∫ u in Set.Ioi (V n + aHat n * y), survivalFun μ u)
      (fun y ↦ Real.exp (-y)) atTop (Set.Icc (-B) B) := by
    intro B
    by_cases hB : 0 ≤ B
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
        (isCompact_Icc.uniformContinuousOn_of_continuous (by fun_prop :
          ContinuousOn (fun y : ℝ ↦ Real.exp (-y)) (Set.Icc (-(B + 1)) (B + 1))))
        (ε / 3) (by positivity)
      let η : ℝ := min δ 1
      have hη : 0 < η := lt_min hδ zero_lt_one
      have hunif_U := Metric.tendstoUniformlyOn_iff.mp
        (tendstoUniformlyOn_gumbel_tailIntegral μ hdoa (B + 1)) (ε / 3) (by positivity)
      let M_exp : ℝ := Real.exp (B + 1) + ε
      have hM_exp : 0 < M_exp := by positivity
      have hdiff_lim : Tendsto
          (fun n : ℕ ↦ |aHat n / gumbelScale μ n - 1| * (B + 1) +
            |(V n - evtQuantile μ n) / gumbelScale μ n|)
          atTop (𝓝 0) := by
        simpa [sub_self, abs_zero] using
          ((hinv_rat.sub_const 1).abs.mul_const (B + 1)).add hV_sub_a.abs
      filter_upwards [ha_pos, haHat_pos, hunif_U,
        hdiff_lim.eventually (Iio_mem_nhds hη),
        hrat_lim.eventually
          (Metric.ball_mem_nhds 1 (div_pos (div_pos hε (by norm_num : (0 : ℝ) < 3)) hM_exp))]
        with n han haHn hU_unif h_err h_rat y hy
      let y' : ℝ :=
        (V n - evtQuantile μ n) / gumbelScale μ n + (aHat n / gumbelScale μ n) * y
      have hy_abs : |y| ≤ B := abs_le.mpr hy
      have hy'_dist : |y' - y| < η := by
        have hEq : y' - y =
            (aHat n / gumbelScale μ n - 1) * y + (V n - evtQuantile μ n) / gumbelScale μ n := by
          dsimp [y']; ring
        rw [hEq]
        calc
          |(aHat n / gumbelScale μ n - 1) * y + (V n - evtQuantile μ n) / gumbelScale μ n|
            ≤ |aHat n / gumbelScale μ n - 1| * |y| +
                |(V n - evtQuantile μ n) / gumbelScale μ n| := by
              rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ |aHat n / gumbelScale μ n - 1| * (B + 1) +
                |(V n - evtQuantile μ n) / gumbelScale μ n| := by
              gcongr; linarith
          _ < η := h_err
      have hy'_mem : y' ∈ Set.Icc (-(B + 1)) (B + 1) := by
        have := abs_lt.mp (hy'_dist.trans_le (min_le_right δ 1))
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hy_mem : y ∈ Set.Icc (-(B + 1)) (B + 1) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have harg : V n + aHat n * y = evtQuantile μ n + gumbelScale μ n * y' := by
        dsimp [y']
        field_simp [han.ne']
        ring
      let I_n : ℝ :=
        ((n : ℝ) / gumbelScale μ n) *
          ∫ u in Set.Ioi (evtQuantile μ n + gumbelScale μ n * y'), survivalFun μ u
      have hU_bd : |Real.exp (-y') - I_n| < ε / 3 := by
        simpa [I_n, Real.dist_eq] using hU_unif y' hy'_mem
      have hexp_y'_bd : Real.exp (-y') ≤ Real.exp (B + 1) :=
        Real.exp_le_exp.mpr (by linarith [hy'_mem.1])
      have hIn_abs : |I_n| ≤ M_exp := by
        have hIn_nn : 0 ≤ I_n :=
          mul_nonneg (div_nonneg (Nat.cast_nonneg n) han.le)
            (setIntegral_nonneg measurableSet_Ioi fun u _ ↦ survivalFun_nonneg μ u)
        rw [abs_of_nonneg hIn_nn]
        have := (abs_lt.mp hU_bd).1
        dsimp [M_exp]
        linarith
      have h_uc_bd : |Real.exp (-y') - Real.exp (-y)| < ε / 3 := by
        simpa [Real.dist_eq] using huc y' hy'_mem y hy_mem (by
          rw [Real.dist_eq]; exact hy'_dist.trans_le (min_le_left δ 1))
      have h_rat_bd : |(gumbelScale μ n / aHat n - 1) * I_n| < ε / 3 := by
        have h1 : |gumbelScale μ n / aHat n - 1| < ε / 3 / M_exp := by
          simpa [Real.dist_eq] using h_rat
        rw [abs_mul]
        calc
          |gumbelScale μ n / aHat n - 1| * |I_n|
            ≤ |gumbelScale μ n / aHat n - 1| * M_exp :=
              mul_le_mul_of_nonneg_left hIn_abs (abs_nonneg _)
          _ < (ε / 3 / M_exp) * M_exp := mul_lt_mul_of_pos_right h1 hM_exp
          _ = ε / 3 := div_mul_cancel₀ _ hM_exp.ne'
      have hV_eq :
          ((n : ℝ) / aHat n) * ∫ u in Set.Ioi (V n + aHat n * y), survivalFun μ u =
            (gumbelScale μ n / aHat n) * I_n := by
        rw [harg]
        dsimp [I_n]
        field_simp [han.ne', haHn.ne']
      rw [Real.dist_eq, hV_eq]
      have hdecomp :
          Real.exp (-y) - (gumbelScale μ n / aHat n) * I_n =
            (Real.exp (-y) - Real.exp (-y')) + (Real.exp (-y') - I_n) -
              (gumbelScale μ n / aHat n - 1) * I_n := by ring
      rw [hdecomp]
      have htri1 := abs_sub ((Real.exp (-y) - Real.exp (-y')) + (Real.exp (-y') - I_n))
        ((gumbelScale μ n / aHat n - 1) * I_n)
      have htri2 := abs_add_le (Real.exp (-y) - Real.exp (-y')) (Real.exp (-y') - I_n)
      rw [abs_sub_comm (Real.exp (-y)) (Real.exp (-y'))] at htri2
      linarith
    · rw [Set.Icc_eq_empty (by linarith)]
      exact tendstoUniformlyOn_empty
  exact ⟨V, aHat, haHat_pos, ha_eq, haHat_diff, hV_sub, hV_inc, hsurv, htail⟩

private noncomputable def sqrtPlateauWeight (m : ℕ) : ℝ :=
  Real.exp (-Real.sqrt m) - Real.exp (-Real.sqrt (m + 1))

private lemma sqrtPlateauWeight_nonneg (m : ℕ) : 0 ≤ sqrtPlateauWeight m := by
  rw [sqrtPlateauWeight, sub_nonneg, Real.exp_le_exp, neg_le_neg_iff]
  exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)

private noncomputable def sqrtPlateauMeasure : Measure ℝ :=
  Measure.sum fun m : ℕ ↦ ENNReal.ofReal (sqrtPlateauWeight m) • Measure.dirac (Real.sqrt m)

private lemma sum_sqrtPlateauWeight (K N : ℕ) :
    ∑ m ∈ Finset.range N, sqrtPlateauWeight (K + m) =
      Real.exp (-Real.sqrt K) - Real.exp (-Real.sqrt (K + N)) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih, sqrtPlateauWeight]
      push_cast
      ring

private lemma hasSum_ofReal_sqrtPlateauWeight (K : ℕ) :
    HasSum (fun m : ℕ ↦ ENNReal.ofReal (sqrtPlateauWeight (K + m)))
      (ENNReal.ofReal (Real.exp (-Real.sqrt K))) := by
  rw [ENNReal.hasSum_iff_tendsto_nat]
  have hsqrt : Tendsto (fun N : ℕ ↦ Real.sqrt (K + N)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      ((tendsto_natCast_atTop_atTop.comp
        ((tendsto_add_atTop_nat K).congr fun N ↦ Nat.add_comm N K)).congr
        fun N ↦ Nat.cast_add K N)
  have hexp : Tendsto (fun N : ℕ ↦ Real.exp (-Real.sqrt (K + N))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsqrt)
  have hreal : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, sqrtPlateauWeight (K + m)) atTop
      (𝓝 (Real.exp (-Real.sqrt K))) := by
    simpa only [sub_zero] using
      ((tendsto_const_nhds (x := Real.exp (-Real.sqrt K))).sub hexp).congr
        fun N ↦ (sum_sqrtPlateauWeight K N).symm
  refine (ENNReal.tendsto_ofReal hreal).congr fun N ↦ ?_
  exact ENNReal.ofReal_sum_of_nonneg fun m _ ↦ sqrtPlateauWeight_nonneg (K + m)

private lemma tsum_ofReal_sqrtPlateauWeight (K : ℕ) :
    ∑' m : ℕ, ENNReal.ofReal (sqrtPlateauWeight (K + m)) =
      ENNReal.ofReal (Real.exp (-Real.sqrt K)) :=
  (hasSum_ofReal_sqrtPlateauWeight K).tsum_eq

private theorem isProbabilityMeasure_sqrtPlateauMeasure :
    IsProbabilityMeasure sqrtPlateauMeasure := by
  refine isProbabilityMeasure_iff.mpr ?_
  rw [sqrtPlateauMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simpa [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ] using
    tsum_ofReal_sqrtPlateauWeight 0

private theorem sqrtPlateauMeasure_Iio_zero : sqrtPlateauMeasure (Set.Iio 0) = 0 := by
  rw [sqrtPlateauMeasure, Measure.sum_apply _ measurableSet_Iio]
  have hzero : ∀ m : ℕ,
      (ENNReal.ofReal (sqrtPlateauWeight m) • Measure.dirac (Real.sqrt m)) (Set.Iio 0) = 0 :=
    fun m ↦ by
      rw [smul_apply, Measure.dirac_apply' _ measurableSet_Iio,
        Set.indicator_of_notMem (not_lt_of_ge (Real.sqrt_nonneg m)), smul_zero]
  simp only [hzero, tsum_zero]

private lemma sqrtPlateauMeasure_Ioi {x : ℝ} (hx : 0 ≤ x) :
    sqrtPlateauMeasure (Set.Ioi x) = ENNReal.ofReal (Real.exp (-Real.sqrt (⌊x ^ 2⌋₊ + 1))) := by
  rw [sqrtPlateauMeasure, Measure.sum_apply _ measurableSet_Ioi]
  let K : ℕ := ⌊x ^ 2⌋₊ + 1
  rw [show (⌊x ^ 2⌋₊ : ℝ) + 1 = (K : ℝ) by dsimp [K]; push_cast; rfl]
  have hmem : ∀ m : ℕ, Real.sqrt m ∈ Set.Ioi x ↔ K ≤ m := fun m ↦ by
    simp only [Set.mem_Ioi, Real.lt_sqrt hx]
    constructor
    · intro hm
      by_contra! hlt
      have hle : (m : ℝ) ≤ ⌊x ^ 2⌋₊ := by exact_mod_cast Nat.le_of_lt_succ hlt
      linarith [Nat.floor_le (sq_nonneg x)]
    · intro hm
      exact (Nat.lt_floor_add_one (x ^ 2)).trans_le (by exact_mod_cast hm)
  let f : ℕ → ENNReal := fun m ↦
    (ENNReal.ofReal (sqrtPlateauWeight m) • Measure.dirac (Real.sqrt m)) (Set.Ioi x)
  change ∑' m : ℕ, f m = ENNReal.ofReal (Real.exp (-Real.sqrt K))
  have hsupp : ∀ m ∉ Set.range (fun k : ℕ ↦ K + k), f m = 0 := by
    intro m hm
    have hlt : ¬ K ≤ m := fun hle ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
      exact hm ⟨k, rfl⟩
    have hnot : Real.sqrt m ∉ Set.Ioi x := by rwa [hmem m]
    simp [f, smul_apply, Measure.dirac_apply' _ measurableSet_Ioi,
      Set.indicator_of_notMem hnot]
  have hsum : HasSum f (ENNReal.ofReal (Real.exp (-Real.sqrt K))) := by
    refine (Function.Injective.hasSum_iff (fun _ _ h ↦ by omega) hsupp).mp ?_
    refine (hasSum_ofReal_sqrtPlateauWeight K).congr_fun fun k ↦ ?_
    have hk : Real.sqrt ((K : ℝ) + k) ∈ Set.Ioi x := by
      simpa only [Nat.cast_add] using (hmem (K + k)).mpr (Nat.le_add_right K k)
    simp [f, Function.comp_apply, smul_apply, Measure.dirac_apply' _ measurableSet_Ioi,
      Set.indicator_of_mem hk]
  exact hsum.tsum_eq

private lemma survivalFun_sqrtPlateauMeasure {x : ℝ} (hx : 0 ≤ x) :
    survivalFun sqrtPlateauMeasure x = Real.exp (-Real.sqrt (⌊x ^ 2⌋₊ + 1)) := by
  let _ : IsProbabilityMeasure sqrtPlateauMeasure := isProbabilityMeasure_sqrtPlateauMeasure
  rw [survivalFun_eq_measureReal_Ioi, measureReal_def, sqrtPlateauMeasure_Ioi hx,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

private lemma rightEndpoint_sqrtPlateauMeasure : rightEndpoint sqrtPlateauMeasure = ⊤ := by
  refine (rightEndpoint_eq_top_iff sqrtPlateauMeasure).mpr fun x ↦ ?_
  rw [← survivalFun_pos_iff_cdf_lt_one]
  rcases le_or_gt 0 x with hx | hx
  · rw [survivalFun_sqrtPlateauMeasure hx]
    exact Real.exp_pos _
  · have h0 : 0 < survivalFun sqrtPlateauMeasure 0 := by
      rw [survivalFun_sqrtPlateauMeasure le_rfl]
      exact Real.exp_pos _
    exact h0.trans_le (antitone_survivalFun sqrtPlateauMeasure hx.le)

private lemma sqrt_floor_sq_add_one_bounds {u : ℝ} (hu : 1 ≤ u) :
    u ≤ Real.sqrt (⌊u ^ 2⌋₊ + 1) ∧ Real.sqrt (⌊u ^ 2⌋₊ + 1) ≤ u + u⁻¹ := by
  have hu0 : 0 ≤ u := zero_le_one.trans hu
  have h1 : u ^ 2 ≤ (⌊u ^ 2⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one (u ^ 2)).le
  have hlo : u ≤ Real.sqrt (⌊u ^ 2⌋₊ + 1) := by
    simpa [Real.sqrt_sq hu0] using Real.sqrt_le_sqrt h1
  have h2 : (⌊u ^ 2⌋₊ : ℝ) + 1 ≤ (u + u⁻¹) ^ 2 := by
    have hfl : (⌊u ^ 2⌋₊ : ℝ) ≤ u ^ 2 := Nat.floor_le (sq_nonneg u)
    have hprod : u * u⁻¹ = 1 := mul_inv_cancel₀ (zero_lt_one.trans_le hu).ne'
    have hsq_inv : 0 ≤ (u⁻¹) ^ 2 := sq_nonneg u⁻¹
    nlinarith
  have hhi : Real.sqrt (⌊u ^ 2⌋₊ + 1) ≤ u + u⁻¹ := by
    have hnn : 0 ≤ u + u⁻¹ := by positivity
    simpa [Real.sqrt_sq hnn] using Real.sqrt_le_sqrt h2
  exact ⟨hlo, hhi⟩

private lemma hasDeHaanAuxiliaryTail_sqrtPlateauMeasure :
    HasDeHaanAuxiliaryTail sqrtPlateauMeasure (fun _ : ℝ ↦ 1) := by
  rw [hasDeHaanAuxiliaryTail_atTop_iff rightEndpoint_sqrtPlateauMeasure]
  refine ⟨Eventually.of_forall fun _ ↦ zero_lt_one, fun y ↦ ?_⟩
  have h_exp :
      Tendsto (fun t : ℝ ↦ Real.sqrt (⌊t ^ 2⌋₊ + 1) - Real.sqrt (⌊(t + y) ^ 2⌋₊ + 1))
        atTop (𝓝 (-y)) := by
    have hlo : Tendsto (fun t : ℝ ↦ -y - (t + y)⁻¹) atTop (𝓝 (-y)) := by
      have hinv : Tendsto (fun t : ℝ ↦ (t + y)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)
      simpa only [sub_zero] using (tendsto_const_nhds (x := -y)).sub hinv
    have hhi : Tendsto (fun t : ℝ ↦ -y + t⁻¹) atTop (𝓝 (-y)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := -y)).add tendsto_inv_atTop_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop (max 1 (1 - y))] with t ht
      have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
      have hty1 : 1 ≤ t + y := by linarith [(le_max_right (1 : ℝ) (1 - y)).trans ht]
      linarith [(sqrt_floor_sq_add_one_bounds ht1).1, (sqrt_floor_sq_add_one_bounds hty1).2]
    · filter_upwards [eventually_ge_atTop (max 1 (1 - y))] with t ht
      have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
      have hty1 : 1 ≤ t + y := by linarith [(le_max_right (1 : ℝ) (1 - y)).trans ht]
      linarith [(sqrt_floor_sq_add_one_bounds ht1).2, (sqrt_floor_sq_add_one_bounds hty1).1]
  have h_lim := Real.continuous_exp.continuousAt.tendsto.comp h_exp
  refine h_lim.congr' ?_
  filter_upwards [eventually_ge_atTop (max 0 (-y))] with t ht
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
  have hty0 : 0 ≤ t + y := by linarith [(le_max_right (0 : ℝ) (-y)).trans ht]
  dsimp [Function.comp_apply]
  rw [mul_one, survivalFun_sqrtPlateauMeasure hty0, survivalFun_sqrtPlateauMeasure ht0,
    ← Real.exp_sub]
  congr 1
  ring

private theorem inMaxDomainOfAttraction_sqrtPlateauMeasure :
    InMaxDomainOfAttraction sqrtPlateauMeasure (generalizedExtremeValueMeasure 0 1 0) := by
  let _ : IsProbabilityMeasure sqrtPlateauMeasure := isProbabilityMeasure_sqrtPlateauMeasure
  rw [inMaxDomainOfAttraction_generalizedExtremeValueMeasure_zero_iff
    sqrtPlateauMeasure zero_lt_one 0,
    inMaxDomainOfAttraction_gumbelMeasure_iff_exists_hasDeHaanAuxiliaryTail]
  exact ⟨fun _ ↦ 1, hasDeHaanAuxiliaryTail_sqrtPlateauMeasure⟩

private lemma evtQuantile_sqrtPlateauMeasure_Ioc {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : t ∈ Set.Ioc (Real.exp (Real.sqrt m)) (Real.exp (Real.sqrt (m + 1)))) :
    evtQuantile sqrtPlateauMeasure t = Real.sqrt m := by
  let _ : IsProbabilityMeasure sqrtPlateauMeasure := isProbabilityMeasure_sqrtPlateauMeasure
  have hm_pos : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.mpr (by positivity)
  have h1_lt_exp : 1 < Real.exp (Real.sqrt m) := Real.one_lt_exp_iff.mpr hm_pos
  have ht1 : 1 < t := h1_lt_exp.trans ht.1
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hp0 : 0 < 1 - 1 / t := sub_pos.mpr ((div_lt_one ht0).mpr ht1)
  have hp1 : 1 - 1 / t < 1 := sub_lt_self 1 (one_div_pos.mpr ht0)
  have hS_sqrt_m :
      survivalFun sqrtPlateauMeasure (Real.sqrt m) = Real.exp (-Real.sqrt (m + 1)) := by
    rw [survivalFun_sqrtPlateauMeasure (Real.sqrt_nonneg m),
      Real.sq_sqrt (Nat.cast_nonneg m), Nat.floor_natCast]
  have hle : evtQuantile sqrtPlateauMeasure t ≤ Real.sqrt m := by
    rw [evtQuantile_def, Measure.quantile_le_iff _ hp0 hp1]
    have hS_le : survivalFun sqrtPlateauMeasure (Real.sqrt m) ≤ 1 / t := by
      rw [hS_sqrt_m, Real.exp_neg, one_div]
      exact inv_anti₀ ht0 ht.2
    rw [survivalFun_def] at hS_le
    linarith
  have hge : Real.sqrt m ≤ evtQuantile sqrtPlateauMeasure t := by
    by_contra! hlt
    have hq0 : 0 ≤ evtQuantile sqrtPlateauMeasure t :=
      evtQuantile_nonneg sqrtPlateauMeasure sqrtPlateauMeasure_Iio_zero ht1.le
    have hq_sq : (evtQuantile sqrtPlateauMeasure t) ^ 2 < (m : ℝ) := by
      calc (evtQuantile sqrtPlateauMeasure t) ^ 2
          < (Real.sqrt m) ^ 2 := pow_lt_pow_left₀ hlt hq0 (by norm_num)
        _ = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
    have hfl_lt : ⌊(evtQuantile sqrtPlateauMeasure t) ^ 2⌋₊ < m := by
      have h1 : (⌊(evtQuantile sqrtPlateauMeasure t) ^ 2⌋₊ : ℝ) < m :=
        (Nat.floor_le (sq_nonneg _)).trans_lt hq_sq
      exact_mod_cast h1
    have hsqrt_le : Real.sqrt (⌊(evtQuantile sqrtPlateauMeasure t) ^ 2⌋₊ + 1) ≤ Real.sqrt m :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_of_lt hfl_lt)
    have hS_gt : 1 / t < survivalFun sqrtPlateauMeasure (evtQuantile sqrtPlateauMeasure t) := by
      rw [survivalFun_sqrtPlateauMeasure hq0]
      have hexp_lt : 1 / t < Real.exp (-Real.sqrt m) := by
        rw [Real.exp_neg, one_div]
        exact inv_strictAnti₀ (Real.exp_pos _) ht.1
      exact hexp_lt.trans_le (Real.exp_le_exp.mpr (neg_le_neg hsqrt_le))
    have hle_cdf := Measure.le_cdf_quantile sqrtPlateauMeasure hp1
    rw [← evtQuantile_def] at hle_cdf
    rw [survivalFun_def] at hS_gt
    linarith
  exact le_antisymm hle hge

/-- Explicit discrete Gumbel-domain counterexample refuting literal `lem:quantile-increment`
(`Main.tex:2294–2300`): `U(n + 1) - U(n)` vanishes infinitely often while `0 < gumbelScale μ n`. -/
theorem evtQuantile_increment_gumbel_counterexample :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧ Integrable id μ ∧
      InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 0) ∧
      (∀ᶠ n : ℕ in atTop, 0 < gumbelScale μ n) ∧
      (∀ N : ℕ, ∃ n ≥ N, evtQuantile μ (n + 1) - evtQuantile μ n = 0) ∧
      ¬ Tendsto (fun n : ℕ ↦ (evtQuantile μ (n + 1) - evtQuantile μ n) / (gumbelScale μ n / n))
        atTop (𝓝 1) ∧
      ¬ Tendsto (fun n : ℕ ↦ (n : ℝ) * (evtQuantile μ (n + 1) - evtQuantile μ n) / gumbelScale μ n)
        atTop (𝓝 1) := by
  let _ : IsProbabilityMeasure sqrtPlateauMeasure := isProbabilityMeasure_sqrtPlateauMeasure
  have hdoa := inMaxDomainOfAttraction_sqrtPlateauMeasure
  have hint := integrable_id_of_gumbel sqrtPlateauMeasure sqrtPlateauMeasure_Iio_zero hdoa
  have ha_pos : ∀ᶠ n : ℕ in atTop, 0 < gumbelScale sqrtPlateauMeasure n :=
    tendsto_natCast_atTop_atTop.eventually (gumbelScale_eventually_pos sqrtPlateauMeasure hdoa)
  have hzero : ∀ N : ℕ, ∃ n ≥ N,
      evtQuantile sqrtPlateauMeasure (n + 1) - evtQuantile sqrtPlateauMeasure n = 0 := by
    intro N
    let m : ℕ := max (2 * N) 100
    have hm100 : 100 ≤ m := le_max_right _ _
    have hm1 : 1 ≤ m := by omega
    have hm2N : 2 * N ≤ m := le_max_left _ _
    have hmR : (100 : ℝ) ≤ m := by exact_mod_cast hm100
    have hexp_ge : (m : ℝ) / 2 ≤ Real.exp (Real.sqrt m) := by
      have h2 := Real.pow_div_factorial_le_exp (Real.sqrt m) (Real.sqrt_nonneg m) 2
      rw [Real.sq_sqrt (Nat.cast_nonneg m)] at h2
      norm_num at h2
      exact h2
    have hN_le_exp : (N : ℝ) ≤ Real.exp (Real.sqrt m) := by
      have : (2 * N : ℝ) ≤ m := by exact_mod_cast hm2N
      linarith
    let n : ℕ := ⌊Real.exp (Real.sqrt m)⌋₊ + 1
    have hn_ge_N : N ≤ n := by
      have hfl : N ≤ ⌊Real.exp (Real.sqrt m)⌋₊ :=
        (Nat.le_floor_iff (Real.exp_pos _).le).mpr hN_le_exp
      omega
    have hsqrt_sum_pos : 0 < Real.sqrt (m + 1) + Real.sqrt m :=
      add_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))
    have h8sqrt : 8 * Real.sqrt (m + 1) ≤ m := by
      have hsq : (8 * Real.sqrt (m + 1)) ^ 2 ≤ (m : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith
      nlinarith [Real.sqrt_nonneg (m + 1)]
    have hsqrt_le : Real.sqrt m ≤ Real.sqrt (m + 1) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
    have h4sum : 4 * (Real.sqrt (m + 1) + Real.sqrt m) ≤ m := by linarith
    have h2_le_div : 2 ≤ Real.exp (Real.sqrt m) / (Real.sqrt (m + 1) + Real.sqrt m) := by
      rw [le_div_iff₀ hsqrt_sum_pos]
      linarith
    have hsqrt_diff :
        (Real.sqrt (m + 1) - Real.sqrt m) * (Real.sqrt (m + 1) + Real.sqrt m) = 1 := by
      have h1 : Real.sqrt (m + 1) ^ 2 = (m : ℝ) + 1 := Real.sq_sqrt (by positivity)
      have h2 : Real.sqrt m ^ 2 = (m : ℝ) := Real.sq_sqrt (by positivity)
      nlinarith
    have hdiff_eq :
        Real.sqrt (m + 1) - Real.sqrt m = (Real.sqrt (m + 1) + Real.sqrt m)⁻¹ :=
      eq_inv_of_mul_eq_one_left hsqrt_diff
    have hexp_gap : 2 ≤ Real.exp (Real.sqrt (m + 1)) - Real.exp (Real.sqrt m) := by
      have h1 := Real.add_one_le_exp (Real.sqrt (m + 1) - Real.sqrt m)
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at h1
      have h2 : Real.exp (Real.sqrt m) * (Real.sqrt (m + 1) - Real.sqrt m) ≤
          Real.exp (Real.sqrt (m + 1)) - Real.exp (Real.sqrt m) := by linarith
      rw [hdiff_eq, ← div_eq_mul_inv] at h2
      linarith
    have hn_mem :
        (n : ℝ) ∈ Set.Ioc (Real.exp (Real.sqrt m)) (Real.exp (Real.sqrt (m + 1))) := by
      refine ⟨?_, ?_⟩
      · simpa [n] using Nat.lt_floor_add_one (Real.exp (Real.sqrt m))
      · have hfl : (⌊Real.exp (Real.sqrt m)⌋₊ : ℝ) ≤ Real.exp (Real.sqrt m) :=
          Nat.floor_le (Real.exp_pos _).le
        have hn_le : (n : ℝ) ≤ Real.exp (Real.sqrt m) + 1 := by
          dsimp [n]; push_cast; linarith
        linarith
    have hn1_mem :
        ((n : ℝ) + 1) ∈ Set.Ioc (Real.exp (Real.sqrt m)) (Real.exp (Real.sqrt (m + 1))) := by
      refine ⟨hn_mem.1.trans (by linarith), ?_⟩
      have hfl : (⌊Real.exp (Real.sqrt m)⌋₊ : ℝ) ≤ Real.exp (Real.sqrt m) :=
          Nat.floor_le (Real.exp_pos _).le
      have hn_le : (n : ℝ) ≤ Real.exp (Real.sqrt m) + 1 := by
        dsimp [n]; push_cast; linarith
      linarith
    refine ⟨n, hn_ge_N, ?_⟩
    rw [evtQuantile_sqrtPlateauMeasure_Ioc hm1 hn1_mem,
      evtQuantile_sqrtPlateauMeasure_Ioc hm1 hn_mem, sub_self]
  refine ⟨sqrtPlateauMeasure, isProbabilityMeasure_sqrtPlateauMeasure,
    sqrtPlateauMeasure_Iio_zero, hint, hdoa, ha_pos, hzero, ?_, ?_⟩
  · intro hlim
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (Ioi_mem_nhds zero_lt_one))
    obtain ⟨n, hnN, hzn⟩ := hzero N
    have hpos := hN n hnN
    rw [hzn, zero_div] at hpos
    exact lt_irrefl 0 hpos
  · intro hlim
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (Ioi_mem_nhds zero_lt_one))
    obtain ⟨n, hnN, hzn⟩ := hzero N
    have hpos := hN n hnN
    rw [hzn, mul_zero, zero_div] at hpos
    exact lt_irrefl 0 hpos

end Papers.arxiv_2602_18756
