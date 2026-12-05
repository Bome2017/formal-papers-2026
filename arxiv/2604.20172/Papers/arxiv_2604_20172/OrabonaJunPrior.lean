module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhada Agrawal, Aaditya Ramdas, "Cover
   meets Robbins while Betting on Bounded Data: $\ln n$ Regret and Almost Sure $\ln\ln n$
   Regret", arXiv:2604.20172 (v3), https://arxiv.org/abs/2604.20172v3. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20172.BettingSetup

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Symmetric Orabona–Jun Prior, Restricted Mixture Wealth, and General Regret Lemmas

Establishes analytic properties of the symmetric heavy-near-zero Orabona–Jun prior density
`ojPrior` on `[-1, 1]`, the restricted hindsight-optimal wealth `ojOptimalWealth` and optimal bet
`ojOptimalBet`, the mixture wealth `ojMixtureWealth`, and general pathwise regret and optimality
lemmas from Appendix C of `arXiv:2604.20172v3`.

## Main declarations

* Symmetric Orabona–Jun prior: `ojPrior`, `ojPrior_pos_of_abs_le_one`, `ojPrior_nonneg`,
  `measurable_ojPrior`, `ojPrior_antitoneOn_Ioc`, `ojPrior_le_of_abs_le`,
  `ojPrior_integrableOn_Ioc_zero_one`, `ojPrior_integral_Ioc_zero_one`,
  `ojPrior_integrableOn_Icc`, `ojPrior_integral_Icc`.
* Restricted wealth and regret: `ojOptimalWealth`, `ojOptimalBet`, `ojMixtureWealth`,
  `ojMixtureWealth_pos`, `ojRegret`, `ojOptimalWealth_eq_one_of_intrinsicVariance_zero`,
  `ojMixtureWealth_eq_one_of_intrinsicVariance_zero`,
  `ojRegret_eq_zero_of_intrinsicVariance_zero`.
* General regret upper bounds and optimal-bet drift bounds:
  `ojRegret_le_half_log_optimal`, `ojRegret_le_local_quad`, `ojOptimalBet_boundary_drift_le`,
  `ojOptimalBet_interior_bounds`.

## Source correspondence (`Bounded_CR_Appendix.tex`)

* Appendix C (`\label{app:OJ}`, lines 726–738): `ojPrior`,
  `ojOptimalBet`, `ojOptimalWealth`, `ojMixtureWealth`, `ojRegret`, `ojPrior_integral_Icc`.
* Appendix C (`\label{th:bddregretbound_OJ}` general regret ingredients parallel to
  `\label{lem:regbound1}`, and
  `\label{lem:boundryimpliesratiobound}`): `ojRegret_le_half_log_optimal`,
  `ojRegret_le_local_quad`, `ojOptimalBet_boundary_drift_le`, `ojOptimalBet_interior_bounds`.
-/

public section

namespace Papers.arxiv_2604_20172

open Filter Finset MeasureTheory Real Set
open scoped Topology

/-! ### Symmetric Orabona–Jun prior density on `[-1, 1]` -/

/-- Symmetric heavy-near-zero Orabona–Jun prior density on `[-1, 1]` (equal to `0` at `0`). -/
@[expose]
noncomputable def ojPrior (lam : ℝ) : ℝ :=
  if lam = 0 then 0 else robbinsConstant / (2 * |lam| *
    log (6.6 * exp 1 / |lam|) * (log (log (6.6 * exp 1 / |lam|))) ^ 2)

/-- Definitional unfolding of `ojPrior`. -/
theorem ojPrior_def (lam : ℝ) : ojPrior lam = if lam = 0 then 0 else robbinsConstant /
    (2 * |lam| * log (6.6 * exp 1 / |lam|) * (log (log (6.6 * exp 1 / |lam|))) ^ 2) := by rfl

/-- At `0`, `ojPrior 0 = 0`. -/
@[simp]
theorem ojPrior_zero : ojPrior 0 = 0 := by simp [ojPrior_def]

/-- Even symmetry `ojPrior (-lam) = ojPrior lam`. -/
@[simp]
theorem ojPrior_neg (lam : ℝ) : ojPrior (-lam) = ojPrior lam := by
  by_cases h : lam = 0 <;> simp [ojPrior_def, h]

/-- Formula for `ojPrior lam` when `lam ≠ 0`. -/
theorem ojPrior_of_ne_zero {lam : ℝ} (h : lam ≠ 0) : ojPrior lam = robbinsConstant /
    (2 * |lam| * log (6.6 * exp 1 / |lam|) * (log (log (6.6 * exp 1 / |lam|))) ^ 2) := by
  rw [ojPrior_def]
  exact ite_eq_right_iff.mpr fun heq ↦ absurd heq h

/-- Value of `ojPrior` at `1`. -/
theorem ojPrior_one : ojPrior 1 = 1 / (2 * log (6.6 * exp 1) * robbinsConstant) := by
  have := robbinsConstant_pos
  rw [ojPrior_of_ne_zero one_ne_zero, abs_one, div_one, ← robbinsConstant_def]
  field_simp

/-- For `x ∈ (0, 1]`, `1 < log (6.6 * exp 1 / x)`. -/
theorem one_lt_log_six_point_six_mul_exp_div {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    1 < log (6.6 * exp 1 / x) :=
  one_lt_log_six_point_six_mul_exp.trans_le
    (log_le_log (by positivity) (le_div_self (by positivity) hx0 hx1))

/-- Strict positivity of `ojPrior` on `[-1, 1] \ {0}`. -/
theorem ojPrior_pos_of_abs_le_one {lam : ℝ} (hne : lam ≠ 0) (hle : |lam| ≤ 1) :
    0 < ojPrior lam := by
  have h1 := one_lt_log_six_point_six_mul_exp_div (abs_pos.mpr hne) hle
  have := zero_lt_one.trans h1
  have := log_pos h1
  have := robbinsConstant_pos
  rw [ojPrior_of_ne_zero hne]
  positivity

/-- Strict positivity `0 < ojPrior 1`. -/
theorem ojPrior_one_pos : 0 < ojPrior 1 :=
  ojPrior_pos_of_abs_le_one one_ne_zero (by norm_num)

/-- Nonnegativity of `ojPrior` on `[-1, 1]`. -/
theorem ojPrior_nonneg {lam : ℝ} (hle : |lam| ≤ 1) : 0 ≤ ojPrior lam := by
  by_cases h : lam = 0
  · simp [h]
  · exact (ojPrior_pos_of_abs_le_one h hle).le

/-- Borel measurability of `ojPrior`. -/
theorem measurable_ojPrior : Measurable ojPrior := by
  rw [show ojPrior = fun lam ↦ if lam = 0 then 0 else robbinsConstant / (2 * |lam| *
    log (6.6 * exp 1 / |lam|) * (log (log (6.6 * exp 1 / |lam|))) ^ 2) from funext ojPrior_def]
  have hq : Measurable (fun lam : ℝ ↦ 6.6 * exp 1 / |lam|) :=
    measurable_const.div continuous_abs.measurable
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (measurable_const.div
    (((measurable_const.mul continuous_abs.measurable).mul (measurable_log.comp hq)).mul
      ((measurable_log.comp (measurable_log.comp hq)).pow_const 2)))

private lemma hasDerivAt_log_66e_div {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    HasDerivAt (fun t ↦ log (6.6 * exp 1 / t)) (-1 / x) x ∧
      HasDerivAt (fun t ↦ log (log (6.6 * exp 1 / t))) (-1 / (x * log (6.6 * exp 1 / x))) x := by
  have hl1 := (zero_lt_one.trans (one_lt_log_six_point_six_mul_exp_div hx0 hx1)).ne'
  have hd1 : HasDerivAt (fun t ↦ log (6.6 * exp 1 / t)) (-1 / x) x := by
    refine (((hasDerivAt_inv hx0.ne').log (inv_ne_zero hx0.ne')).const_add (log (6.6 * exp 1))
      |>.congr_of_eventuallyEq ?_).congr_deriv (by field_simp [hx0.ne'])
    filter_upwards [Ioi_mem_nhds hx0] with t ht
    rw [div_eq_mul_inv, log_mul (by positivity) (inv_ne_zero (Set.mem_Ioi.mp ht).ne')]
  exact ⟨hd1, (hd1.log hl1).congr_deriv (by field_simp [hx0.ne', hl1])⟩

/-- Radial antitonicity of `ojPrior` on `(0, 1]`. -/
theorem ojPrior_antitoneOn_Ioc : AntitoneOn ojPrior (Ioc 0 1) := by
  have h2lt : 2 < (log (6.6 * exp 1) - 1) * log (log (6.6 * exp 1)) := by
    have h11 : (0.095302 : ℝ) < log (11 / 10) := by
      have hz := abs_log_sub_add_sum_range_le (x := (1 / 11 : ℝ)) (by norm_num) 4
      rw [show log (1 - (1 / 11 : ℝ)) = -log (11 / 10) by
        rw [show (1 - (1 / 11 : ℝ)) = (11 / 10 : ℝ)⁻¹ by norm_num, log_inv],
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 11)] at hz
      simp only [sum_range_succ, Finset.range_zero, sum_empty, zero_add] at hz
      have hbd := (abs_le.mp hz).2
      norm_num at hbd
      linarith
    have hu : (2.88706 : ℝ) < log (6.6 * exp 1) := by
      rw [show (6.6 : ℝ) = 2 * 3 * (11 / 10) by norm_num, log_mul (by norm_num) (by positivity),
        log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num), log_exp]
      linarith [log_two_gt_d9, log_three_gt_d9, h11]
    have hlogc : (1.06023 : ℝ) < log (2.88706 : ℝ) := by
      have hz := abs_log_sub_add_sum_range_le (x := (1 - 2.88706 / 3 : ℝ)) (by norm_num) 3
      rw [show (1 - (1 - 2.88706 / 3 : ℝ)) = 2.88706 / 3 by norm_num,
        log_div (by norm_num) (by norm_num),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 2.88706 / 3)] at hz
      simp only [sum_range_succ, Finset.range_zero, sum_empty, zero_add] at hz
      have hbd := (abs_le.mp hz).1
      norm_num at hbd
      linarith [log_three_gt_d9]
    have := hlogc.trans (log_lt_log (by norm_num) hu)
    nlinarith
  let g : ℝ → ℝ := fun x ↦
    2 * x * log (6.6 * exp 1 / x) * (log (log (6.6 * exp 1 / x))) ^ 2
  have hderiv : ∀ x ∈ Ioc (0 : ℝ) 1, HasDerivAt g (2 * log (log (6.6 * exp 1 / x)) *
      ((log (6.6 * exp 1 / x) - 1) * log (log (6.6 * exp 1 / x)) - 2)) x := fun x hx ↦ by
    obtain ⟨hd1, hd2⟩ := hasDerivAt_log_66e_div hx.1 hx.2
    have hl1 := (zero_lt_one.trans (one_lt_log_six_point_six_mul_exp_div hx.1 hx.2)).ne'
    have h2x : HasDerivAt (fun t ↦ 2 * t) 2 x := by simpa using (hasDerivAt_id' x).const_mul 2
    refine ((h2x.fun_mul hd1).fun_mul (hd2.fun_pow 2)).congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one]
    field_simp [hx.1.ne', hl1]
    ring
  have hg_mono : MonotoneOn g (Ioc 0 1) := monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    fun x hx ↦ by
      have hx' : x ∈ Ioc (0 : ℝ) 1 := interior_subset hx
      rw [(hderiv x hx').deriv]
      have hu := log_le_log (by positivity : (0 : ℝ) < 6.6 * exp 1)
        (le_div_self (by positivity) hx'.1 hx'.2)
      have hlu := log_le_log (zero_lt_one.trans one_lt_log_six_point_six_mul_exp) hu
      have hmul := mul_le_mul (by linarith : log (6.6 * exp 1) - 1 ≤ log (6.6 * exp 1 / x) - 1)
        hlu robbinsConstant_pos.le (by linarith [one_lt_log_six_point_six_mul_exp])
      have hbr : 0 ≤ (log (6.6 * exp 1 / x) - 1) * log (log (6.6 * exp 1 / x)) - 2 := by
        linarith
      have hl2 := (log_pos (one_lt_log_six_point_six_mul_exp_div hx'.1 hx'.2)).le
      positivity
  intro x hx y hy hxy
  rw [ojPrior_of_ne_zero hx.1.ne', ojPrior_of_ne_zero hy.1.ne', abs_of_pos hx.1, abs_of_pos hy.1]
  have h1 := one_lt_log_six_point_six_mul_exp_div hx.1 hx.2
  have := zero_lt_one.trans h1
  have := log_pos h1
  have := hx.1
  exact div_le_div_of_nonneg_left robbinsConstant_pos.le (by positivity) (hg_mono hx hy hxy)

/-- Radial monotonicity `ojPrior y ≤ ojPrior x` when `0 < |x| ≤ |y| ≤ 1`. -/
theorem ojPrior_le_of_abs_le {x y : ℝ} (hx : x ≠ 0) (hxy : |x| ≤ |y|) (hy : |y| ≤ 1) :
    ojPrior y ≤ ojPrior x := by
  have heq : ∀ z : ℝ, ojPrior |z| = ojPrior z := fun z ↦ by
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz]
    · rw [abs_of_nonpos hz, ojPrior_neg]
  simpa only [heq] using ojPrior_antitoneOn_Ioc ⟨abs_pos.mpr hx, hxy.trans hy⟩
    ⟨(abs_pos.mpr hx).trans_le hxy, hy⟩ hxy

private lemma ojPrior_antideriv_prop :
    let F : ℝ → ℝ := fun x ↦
      if 0 < x then robbinsConstant / (2 * log (log (6.6 * exp 1 / x))) else 0
    ContinuousOn F (Icc 0 1) ∧ (∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (ojPrior x) x) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ ojPrior x) := by
  intro F
  have hcont0 : ContinuousWithinAt F (Icc 0 1) 0 := by
    rw [ContinuousWithinAt, show F 0 = 0 by simp [F]]
    have hinv : Tendsto (fun t : ℝ ↦ 6.6 * exp 1 / t) (𝓝[>] 0) atTop := by
      simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity)
    have hlim : Tendsto (fun t : ℝ ↦ robbinsConstant /
        (2 * log (log (6.6 * exp 1 / t)))) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_log_atTop.comp (tendsto_log_atTop.comp hinv)).const_mul_atTop two_pos)
    refine tendsto_iff_forall_eventually_mem.mpr fun s hs ↦ ?_
    rw [eventually_nhdsWithin_iff]
    filter_upwards [eventually_nhdsWithin_iff.mp (hlim.eventually hs)] with t ht hmem
    rcases eq_or_lt_of_le hmem.1 with rfl | ht0
    · simpa [F] using mem_of_mem_nhds hs
    · simpa [F, ht0] using ht ht0
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ojPrior_nonneg (by
    rw [abs_of_pos hx.1]; exact hx.2.le)⟩
  · rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · exact hcont0
    have hl1 := (zero_lt_one.trans (one_lt_log_six_point_six_mul_exp_div hx0 hx.2)).ne'
    have hl2 := (log_pos (one_lt_log_six_point_six_mul_exp_div hx0 hx.2)).ne'
    have hFeq : (fun t ↦ robbinsConstant / (2 * log (log (6.6 * exp 1 / t)))) =ᶠ[𝓝 x] F := by
      filter_upwards [Ioi_mem_nhds hx0] with t ht
      exact (ite_eq_left_iff.mpr fun hn ↦ absurd (Set.mem_Ioi.mp ht) hn).symm
    have hq : 6.6 * exp 1 / x ≠ 0 := div_ne_zero (by positivity) hx0.ne'
    exact ((continuousAt_const.div (continuousAt_const.mul ((ContinuousAt.log (ContinuousAt.log
      (continuousAt_const.div continuousAt_id hx0.ne') hq) hl1)))
      (mul_ne_zero two_ne_zero hl2)).congr hFeq).continuousWithinAt
  · obtain ⟨_, hd2⟩ := hasDerivAt_log_66e_div hx.1 hx.2.le
    have hl1 := (zero_lt_one.trans (one_lt_log_six_point_six_mul_exp_div hx.1 hx.2.le)).ne'
    have hl2 := (log_pos (one_lt_log_six_point_six_mul_exp_div hx.1 hx.2.le)).ne'
    refine (((hasDerivAt_const x robbinsConstant).div (hd2.const_mul 2)
      (mul_ne_zero two_ne_zero hl2)).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds hx.1] with t ht
      exact ite_eq_left_iff.mpr fun hn ↦ absurd (Set.mem_Ioi.mp ht) hn
    · rw [ojPrior_of_ne_zero hx.1.ne', abs_of_pos hx.1]
      field_simp [hx.1.ne', hl1, hl2]
      ring

/-- Integrability of `ojPrior` on `(0, 1]`. -/
theorem ojPrior_integrableOn_Ioc_zero_one : IntegrableOn ojPrior (Ioc 0 1) :=
  have ⟨hc, hd, hp⟩ := ojPrior_antideriv_prop
  intervalIntegral.integrableOn_deriv_of_nonneg hc hd hp

/-- Exact half-interval integral `∫_{(0, 1]} ojPrior = 1 / 2`. -/
theorem ojPrior_integral_Ioc_zero_one : ∫ lam in Ioc (0 : ℝ) 1, ojPrior lam = 1 / 2 := by
  obtain ⟨hc, hd, _⟩ := ojPrior_antideriv_prop
  rw [← intervalIntegral.integral_of_le (μ := volume) zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        ojPrior_integrableOn_Ioc_zero_one)]
  have := robbinsConstant_pos
  simp only [zero_lt_one, ↓reduceIte, div_one, lt_self_iff_false, sub_zero,
    ← robbinsConstant_def]
  field_simp

private lemma ojPrior_int_neg : IntervalIntegrable ojPrior volume (-1) 0 := by
  simpa only [ojPrior_neg, neg_zero] using ((IntervalIntegrable.iff_comp_neg (f := ojPrior)
    (a := 0) (b := 1) (by simp)).mp ((intervalIntegrable_iff_integrableOn_Ioc_of_le
      zero_le_one).mpr ojPrior_integrableOn_Ioc_zero_one)).symm

/-- Integrability of `ojPrior` on `[-1, 1]`. -/
theorem ojPrior_integrableOn_Icc : IntegrableOn ojPrior (Icc (-1 : ℝ) 1) := by
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
    (ojPrior_int_neg.trans ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      ojPrior_integrableOn_Ioc_zero_one))

/-- Unit normalization `∫_{[-1, 1]} ojPrior = 1`. -/
theorem ojPrior_integral_Icc : ∫ lam in Icc (-1 : ℝ) 1, ojPrior lam = 1 := by
  have h01 := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    ojPrior_integrableOn_Ioc_zero_one
  have hI01 : ∫ lam in (0 : ℝ)..1, ojPrior lam = 1 / 2 :=
    (intervalIntegral.integral_of_le zero_le_one).trans ojPrior_integral_Ioc_zero_one
  have hI10 : ∫ lam in (-1 : ℝ)..0, ojPrior lam = 1 / 2 := by
    rw [show ∫ lam in (-1 : ℝ)..0, ojPrior lam = ∫ lam in (0 : ℝ)..1, ojPrior (-lam) from by
      simpa only [neg_zero, neg_neg] using
        (intervalIntegral.integral_comp_neg ojPrior (a := 0) (b := 1)).symm]
    simp_rw [ojPrior_neg]
    exact hI01
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals ojPrior_int_neg h01, hI10, hI01]
  norm_num

/-! ### Restricted hindsight-optimal wealth, optimal bet, mixture wealth, and regret -/

/-- Restricted hindsight-optimal wealth `sup_{λ ∈ [-1, 1]} W_n(λ)`. -/
@[expose]
noncomputable def ojOptimalWealth (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) : ℝ :=
  sSup ((fun lam ↦ singleBetWealth X m₀ lam n) '' Icc (-1 : ℝ) 1)

/-- Definitional unfolding of `ojOptimalWealth`. -/
theorem ojOptimalWealth_def (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) : ojOptimalWealth X m₀ n =
    sSup ((fun lam ↦ singleBetWealth X m₀ lam n) '' Icc (-1 : ℝ) 1) := by rfl

/-- Any fixed bet in `[-1, 1]` achieves wealth at most `ojOptimalWealth`. -/
theorem singleBetWealth_le_ojOptimalWealth {X : ℕ → ℝ} {m₀ lam : ℝ} {n : ℕ}
    (hlam : lam ∈ Icc (-1 : ℝ) 1) : singleBetWealth X m₀ lam n ≤ ojOptimalWealth X m₀ n :=
  le_csSup (isCompact_Icc.bddAbove_image (continuous_singleBetWealth X m₀ n).continuousOn)
    ⟨lam, hlam, rfl⟩

/-- `1 ≤ ojOptimalWealth X m₀ n` since `0 ∈ [-1, 1]` achieves wealth `1`. -/
theorem one_le_ojOptimalWealth (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) : 1 ≤ ojOptimalWealth X m₀ n :=
  (singleBetWealth_zero_bet X m₀ n).symm.trans_le
    (singleBetWealth_le_ojOptimalWealth (by norm_num))

/-- Strict positivity `0 < ojOptimalWealth X m₀ n`. -/
theorem ojOptimalWealth_pos (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) : 0 < ojOptimalWealth X m₀ n :=
  zero_lt_one.trans_le (one_le_ojOptimalWealth X m₀ n)

/-- Initial restricted optimal wealth `ojOptimalWealth X m₀ 0 = 1`. -/
@[simp]
theorem ojOptimalWealth_zero (X : ℕ → ℝ) (m₀ : ℝ) : ojOptimalWealth X m₀ 0 = 1 :=
  le_antisymm (csSup_le ⟨_, ⟨0, by norm_num, rfl⟩⟩ fun _ ⟨_, _, h⟩ ↦ h ▸ by simp)
    (one_le_ojOptimalWealth X m₀ 0)

/-- Existence of a maximizer of `singleBetWealth X m₀ · n` on `[-1, 1]`. -/
theorem exists_isMaxOn_Icc_one (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) : ∃ lam ∈ Icc (-1 : ℝ) 1,
    IsMaxOn (fun y ↦ singleBetWealth X m₀ y n) (Icc (-1 : ℝ) 1) lam :=
  isCompact_Icc.exists_isMaxOn ⟨0, by norm_num, by norm_num⟩
    (continuous_singleBetWealth X m₀ n).continuousOn

/-- Hindsight-optimal bet in `[-1, 1]` maximizing `singleBetWealth X m₀ · n`. -/
@[expose]
noncomputable def ojOptimalBet (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) : ℝ :=
  Classical.choose (exists_isMaxOn_Icc_one X m₀ n)

/-- Definitional unfolding of `ojOptimalBet`. -/
theorem ojOptimalBet_def (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) :
    ojOptimalBet X m₀ n = Classical.choose (exists_isMaxOn_Icc_one X m₀ n) := by rfl

/-- `ojOptimalBet X m₀ n` belongs to `[-1, 1]`. -/
theorem ojOptimalBet_mem (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) :
    ojOptimalBet X m₀ n ∈ Icc (-1 : ℝ) 1 := by
  rw [ojOptimalBet_def]
  exact (Classical.choose_spec (exists_isMaxOn_Icc_one X m₀ n)).1

/-- `ojOptimalBet X m₀ n` maximizes `singleBetWealth X m₀ · n` over `[-1, 1]`. -/
theorem isMaxOn_ojOptimalBet (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) :
    IsMaxOn (fun y ↦ singleBetWealth X m₀ y n) (Icc (-1 : ℝ) 1) (ojOptimalBet X m₀ n) := by
  rw [ojOptimalBet_def]
  exact (Classical.choose_spec (exists_isMaxOn_Icc_one X m₀ n)).2

/-- `singleBetWealth` evaluated at `ojOptimalBet` equals `ojOptimalWealth`. -/
theorem singleBetWealth_ojOptimalBet_eq (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) :
    singleBetWealth X m₀ (ojOptimalBet X m₀ n) n = ojOptimalWealth X m₀ n :=
  le_antisymm (singleBetWealth_le_ojOptimalWealth (ojOptimalBet_mem X m₀ n))
    (csSup_le ⟨_, ⟨0, by norm_num, rfl⟩⟩ fun _ ⟨_, hy, h⟩ ↦ h ▸ isMaxOn_ojOptimalBet X m₀ n hy)

/-- Orabona–Jun restricted mixture wealth `∫_{[-1, 1]} W_n(λ) ojPrior(λ) dλ`. -/
@[expose]
noncomputable def ojMixtureWealth (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) : ℝ :=
  ∫ lam in Icc (-1 : ℝ) 1, singleBetWealth X m₀ lam n * ojPrior lam

/-- Definitional unfolding of `ojMixtureWealth`. -/
theorem ojMixtureWealth_def (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) : ojMixtureWealth X m₀ n =
    ∫ lam in Icc (-1 : ℝ) 1, singleBetWealth X m₀ lam n * ojPrior lam := by rfl

/-- Integrability of `lam ↦ singleBetWealth X m₀ lam n * ojPrior lam` on `[-1, 1]`. -/
theorem integrableOn_singleBetWealth_mul_ojPrior (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) :
    IntegrableOn (fun lam ↦ singleBetWealth X m₀ lam n * ojPrior lam) (Icc (-1 : ℝ) 1) :=
  ojPrior_integrableOn_Icc.continuousOn_mul (continuous_singleBetWealth X m₀ n).continuousOn
    isCompact_Icc

/-- Initial mixture wealth `ojMixtureWealth X m₀ 0 = 1`. -/
@[simp]
theorem ojMixtureWealth_zero (X : ℕ → ℝ) (m₀ : ℝ) : ojMixtureWealth X m₀ 0 = 1 := by
  simp [ojMixtureWealth_def, ojPrior_integral_Icc]

/-- Inclusion `[-1, 1] ⊆ betIntervalInterior m₀` for `m₀ ∈ (0, 1)`. -/
theorem Icc_one_subset_betIntervalInterior {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    Icc (-1 : ℝ) 1 ⊆ betIntervalInterior m₀ := fun _ hlam ↦ by
  rw [mem_betIntervalInterior_iff]
  have := one_lt_one_div hm0 hm1
  have := one_lt_one_div (sub_pos.mpr hm1) (by linarith)
  exact ⟨by linarith [hlam.1], by linarith [hlam.2]⟩

/-- Strict positivity of `singleBetWealth X m₀ lam n` for `lam ∈ [-1, 1]`. -/
theorem singleBetWealth_pos_of_mem_Icc_one {X : ℕ → ℝ} {m₀ lam : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Icc (0 : ℝ) 1)
    (hlam : lam ∈ Icc (-1 : ℝ) 1) : 0 < singleBetWealth X m₀ lam n :=
  singleBetWealth_pos_of_interior hm0 hm1 hX (Icc_one_subset_betIntervalInterior hm0 hm1 hlam)

/-- Strict positivity of `ojMixtureWealth X m₀ n` for `[0, 1]`-valued observations. -/
theorem ojMixtureWealth_pos {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Icc (0 : ℝ) 1) :
    0 < ojMixtureWealth X m₀ n := by
  obtain ⟨lm, hlm, hmin⟩ := isCompact_Icc.exists_isMinOn
    (⟨0, by norm_num⟩ : Set.Nonempty (Icc (-1 : ℝ) 1))
    (continuous_singleBetWealth X m₀ n).continuousOn
  have hle := setIntegral_mono_on
    (ojPrior_integrableOn_Icc.const_mul (singleBetWealth X m₀ lm n))
    (integrableOn_singleBetWealth_mul_ojPrior X m₀ n) measurableSet_Icc fun lam hlam ↦
      mul_le_mul_of_nonneg_right (hmin hlam) (ojPrior_nonneg (abs_le.mpr hlam))
  rw [integral_const_mul, ojPrior_integral_Icc, mul_one] at hle
  exact (singleBetWealth_pos_of_mem_Icc_one hm0 hm1 hX hlm).trans_le hle

/-- Restricted-domain Orabona–Jun regret
`log (ojOptimalWealth X m₀ n) - log (ojMixtureWealth X m₀ n)`. -/
@[expose]
noncomputable def ojRegret (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) : ℝ :=
  log (ojOptimalWealth X m₀ n) - log (ojMixtureWealth X m₀ n)

/-- Definitional unfolding of `ojRegret`. -/
theorem ojRegret_def (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) :
    ojRegret X m₀ n = log (ojOptimalWealth X m₀ n) - log (ojMixtureWealth X m₀ n) := by rfl

/-- Initial regret `ojRegret X m₀ 0 = 0`. -/
@[simp]
theorem ojRegret_zero (X : ℕ → ℝ) (m₀ : ℝ) : ojRegret X m₀ 0 = 0 := by simp [ojRegret_def]

private lemma obs_eq_of_intrinsicVariance_zero {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hV0 : intrinsicVariance X m₀ n = 0) : ∀ i < n, X i = m₀ := fun i hi ↦
  sub_eq_zero.mp (sq_eq_zero_iff.mp (by
    have hle := single_le_sum (f := fun j ↦ (X j - m₀) ^ 2) (fun _ _ ↦ sq_nonneg _)
      (mem_range.mpr hi)
    rw [← intrinsicVariance_def] at hle
    linarith [sq_nonneg (X i - m₀)]))

/-- When `intrinsicVariance X m₀ n = 0`, `ojOptimalWealth X m₀ n = 1`. -/
theorem ojOptimalWealth_eq_one_of_intrinsicVariance_zero {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hV0 : intrinsicVariance X m₀ n = 0) : ojOptimalWealth X m₀ n = 1 := by
  have hX0 := obs_eq_of_intrinsicVariance_zero hV0
  have hW : ∀ t : ℝ, singleBetWealth X m₀ t n = 1 := fun t ↦
    prod_eq_one fun i hi ↦ by simp [hX0 i (mem_range.mp hi)]
  exact le_antisymm (csSup_le ⟨_, ⟨0, by norm_num, rfl⟩⟩ fun _ ⟨t, _, h⟩ ↦ h ▸ (hW t).le)
    (one_le_ojOptimalWealth X m₀ n)

/-- When `intrinsicVariance X m₀ n = 0`, `ojMixtureWealth X m₀ n = 1`. -/
theorem ojMixtureWealth_eq_one_of_intrinsicVariance_zero {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hV0 : intrinsicVariance X m₀ n = 0) : ojMixtureWealth X m₀ n = 1 := by
  have hX0 := obs_eq_of_intrinsicVariance_zero hV0
  have hW : ∀ t : ℝ, singleBetWealth X m₀ t n = 1 := fun t ↦
    prod_eq_one fun i hi ↦ by simp [hX0 i (mem_range.mp hi)]
  simpa [ojMixtureWealth_def, hW] using ojPrior_integral_Icc

/-- When `intrinsicVariance X m₀ n = 0`, `ojRegret X m₀ n = 0`. -/
theorem ojRegret_eq_zero_of_intrinsicVariance_zero {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hV0 : intrinsicVariance X m₀ n = 0) : ojRegret X m₀ n = 0 := by
  rw [ojRegret_def, ojOptimalWealth_eq_one_of_intrinsicVariance_zero hV0,
    ojMixtureWealth_eq_one_of_intrinsicVariance_zero hV0, sub_self]

/-! ### General pathwise regret upper bounds and optimal-bet drift bounds -/

/-- Lower bound on `ojMixtureWealth` from a uniform pointwise lower bound on `(a, b) ⊆ [-1, 1]`. -/
theorem ojMixtureWealth_ge_mul_sub_of_Ioo {X : ℕ → ℝ} {m₀ a b C : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Icc (0 : ℝ) 1) (hle : a ≤ b)
    (hsub : Ioo a b ⊆ Icc (-1 : ℝ) 1)
    (hpt : ∀ t ∈ Ioo a b, C ≤ singleBetWealth X m₀ t n * ojPrior t) :
    C * (b - a) ≤ ojMixtureWealth X m₀ n := by
  have h1 : C * (b - a) = ∫ _ in Ioo a b, C := by
    rw [setIntegral_const, smul_eq_mul, volume_real_Ioo_of_le hle, mul_comm]
  exact h1.trans_le ((setIntegral_mono_on (integrableOn_const (by simp [volume_Ioo]))
    ((integrableOn_singleBetWealth_mul_ojPrior X m₀ n).mono_set hsub) measurableSet_Ioo
      hpt).trans
      (setIntegral_mono_set (integrableOn_singleBetWealth_mul_ojPrior X m₀ n)
        (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦
          mul_nonneg (singleBetWealth_pos_of_mem_Icc_one hm0 hm1 hX ht).le
            (ojPrior_nonneg (abs_le.mpr ht)))
        (Filter.Eventually.of_forall fun _ h ↦ hsub h)))

private lemma sbw_log_deriv {X : ℕ → ℝ} {m₀ t : ℝ} {n : ℕ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hX : ∀ i < n, X i ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (-1 : ℝ) 1) :
    HasDerivAt (fun lam ↦ log (singleBetWealth X m₀ lam n))
      (- ∑ i ∈ range n, (X i - m₀) / (1 - t * (X i - m₀))) t := by
  have ht_int := Icc_one_subset_betIntervalInterior hm0 hm1 ht
  refine HasDerivAt.congr_of_eventuallyEq ?_ (by
    filter_upwards [(isOpen_Ioo : IsOpen (betIntervalInterior m₀)).mem_nhds ht_int] with lam hl
    exact log_singleBetWealth_eq_sum fun i hi ↦
      one_sub_mul_pos_of_interior hm0 hm1 hl (hX i hi))
  have hsum : HasDerivAt (fun lam ↦ ∑ i ∈ range n, log (1 - lam * (X i - m₀)))
      (∑ i ∈ range n, -((X i - m₀) / (1 - t * (X i - m₀)))) t :=
    HasDerivAt.fun_sum fun i hi ↦ by
      have hp := one_sub_mul_pos_of_interior hm0 hm1 ht_int (hX i (mem_range.mp hi))
      have hd1 : HasDerivAt (fun lam ↦ 1 - lam * (X i - m₀)) (-(X i - m₀)) t := by
        simpa using ((hasDerivAt_id' t).mul_const (X i - m₀)).const_sub 1
      exact (hd1.log hp.ne').congr_deriv (by ring)
  simpa only [sum_neg_distrib] using hsum

private lemma ojLogDeriv_deriv {X : ℕ → ℝ} {m₀ t : ℝ} {n : ℕ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hX : ∀ i < n, X i ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (-1 : ℝ) 1) :
    HasDerivAt (fun lam ↦ - ∑ i ∈ range n, (X i - m₀) / (1 - lam * (X i - m₀)))
      (- ∑ i ∈ range n, (X i - m₀) ^ 2 / (1 - t * (X i - m₀)) ^ 2) t := by
  have ht_int := Icc_one_subset_betIntervalInterior hm0 hm1 ht
  have hsum : HasDerivAt (fun lam ↦ ∑ i ∈ range n, (X i - m₀) / (1 - lam * (X i - m₀)))
      (∑ i ∈ range n, (X i - m₀) ^ 2 / (1 - t * (X i - m₀)) ^ 2) t :=
    HasDerivAt.fun_sum fun i hi ↦ by
      have hp := (one_sub_mul_pos_of_interior hm0 hm1 ht_int (hX i (mem_range.mp hi))).ne'
      have hd1 : HasDerivAt (fun lam ↦ 1 - lam * (X i - m₀)) (-(X i - m₀)) t := by
        simpa using ((hasDerivAt_id' t).mul_const (X i - m₀)).const_sub 1
      exact ((hasDerivAt_const t (X i - m₀)).div hd1 hp).congr_deriv
        (by field_simp [hp]; ring)
  exact hsum.fun_neg

/-- First-order stationarity at an interior optimal bet `|ojOptimalBet X m₀ n| < 1`. -/
theorem sum_div_one_sub_ojOptimalBet_eq_zero {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Icc (0 : ℝ) 1)
    (habs : |ojOptimalBet X m₀ n| < 1) :
    ∑ i ∈ range n, (X i - m₀) / (1 - ojOptimalBet X m₀ n * (X i - m₀)) = 0 := by
  have hmem : ojOptimalBet X m₀ n ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp habs
  have hmax : IsLocalMax (fun t ↦ log (singleBetWealth X m₀ t n)) (ojOptimalBet X m₀ n) :=
    Eventually.mono (Ioo_mem_nhds hmem.1 hmem.2) fun _ ht ↦
      log_le_log (singleBetWealth_pos_of_mem_Icc_one hm0 hm1 hX (Ioo_subset_Icc_self ht))
        (isMaxOn_ojOptimalBet X m₀ n (Ioo_subset_Icc_self ht))
  have hneg : - ∑ i ∈ range n, (X i - m₀) / (1 - ojOptimalBet X m₀ n * (X i - m₀)) = 0 :=
    (sbw_log_deriv hm0 hm1 hX (Ioo_subset_Icc_self hmem)).deriv ▸ hmax.deriv_eq_zero
  exact neg_eq_zero.mp hneg

/-- For `m₀ ∈ (0, 1)` and `x ∈ [0, 1]`, `|x - m₀| ≤ 1`. -/
theorem abs_sub_le_one_of_mem_Icc {m₀ x : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hx : x ∈ Icc (0 : ℝ) 1) : |x - m₀| ≤ 1 :=
  abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Strict positivity of every factor `1 - ojOptimalBet X m₀ n * (X i - m₀)` for `i < n`. -/
theorem one_sub_ojOptimalBet_mul_pos {X : ℕ → ℝ} {m₀ : ℝ} {n i : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ j < n, X j ∈ Icc (0 : ℝ) 1) (hi : i < n) :
    0 < 1 - ojOptimalBet X m₀ n * (X i - m₀) :=
  one_sub_mul_pos_of_interior hm0 hm1
    (Icc_one_subset_betIntervalInterior hm0 hm1 (ojOptimalBet_mem X m₀ n)) (hX i hi)

/-- Quadratic lower bound `-t * S_n - t^2 * V_n ≤ log (singleBetWealth X m₀ t n)` for
`|t| ≤ 1 / 2`. -/
theorem log_singleBetWealth_ge_quad_of_abs_le_half {X : ℕ → ℝ} {m₀ t : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Icc (0 : ℝ) 1) (ht : |t| ≤ 1 / 2) :
    -t * partialDrift X m₀ n - t ^ 2 * intrinsicVariance X m₀ n ≤
      log (singleBetWealth X m₀ t n) := by
  have hmem : t ∈ Icc (-1 : ℝ) 1 := abs_le.mp (ht.trans (by norm_num))
  rw [log_singleBetWealth_eq_sum fun i hi ↦ one_sub_mul_pos_of_interior hm0 hm1
    (Icc_one_subset_betIntervalInterior hm0 hm1 hmem) (hX i hi), partialDrift_def,
    intrinsicVariance_def, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun i hi ↦ (log_one_sub_ge_sub_sq ?_).trans_eq' (by ring)
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    (abs_sub_le_one_of_mem_Icc hm0 hm1 (hX i (mem_range.mp hi)))).trans ht

/-- General half-log-optimal upper bound on `ojRegret` when `ojOptimalBet X m₀ n ≠ 0`. -/
theorem ojRegret_le_half_log_optimal {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Icc (0 : ℝ) 1)
    (hne : ojOptimalBet X m₀ n ≠ 0) :
    ojRegret X m₀ n ≤ 1 / 2 * log (ojOptimalWealth X m₀ n) -
      log (|ojOptimalBet X m₀ n| * ojPrior (ojOptimalBet X m₀ n)) := by
  let lam := ojOptimalBet X m₀ n
  let W := ojOptimalWealth X m₀ n
  have hmem := ojOptimalBet_mem X m₀ n
  have hW1 := one_le_ojOptimalWealth X m₀ n
  have hconc : ∀ a ∈ Icc (0 : ℝ) 1, W ^ a ≤ singleBetWealth X m₀ (a * lam) n := fun a ha ↦ by
    have hfac : ∀ i < n, 0 ≤ 1 - lam * (X i - m₀) := fun i hi ↦
      (one_sub_ojOptimalBet_mul_pos hm0 hm1 hX hi).le
    have hrpow : ∀ k ≤ n, (∏ i ∈ range k, (1 - lam * (X i - m₀))) ^ a =
        ∏ i ∈ range k, (1 - lam * (X i - m₀)) ^ a := fun k hk ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [prod_range_succ, prod_range_succ, mul_rpow (prod_nonneg fun i hi ↦
          hfac i ((mem_range.mp hi).trans hk)) (hfac k hk), ih (Nat.le_of_succ_le hk)]
    rw [show W ^ a = ∏ i ∈ range n, (1 - lam * (X i - m₀)) ^ a by
      dsimp only [W]
      rw [← singleBetWealth_ojOptimalBet_eq X m₀ n, singleBetWealth_def, hrpow n le_rfl],
      singleBetWealth_def]
    refine prod_le_prod₀ (fun i hi ↦ rpow_nonneg (hfac i (mem_range.mp hi)) a) fun i hi ↦ ?_
    have hgm := geom_mean_le_arith_mean2_weighted (by linarith [ha.2] : 0 ≤ 1 - a) ha.1
      zero_le_one (hfac i (mem_range.mp hi)) (by ring)
    rw [one_rpow, one_mul] at hgm
    exact hgm.trans_eq (by ring)
  have hsqrt_le : √W ≤ ∫ a in (0 : ℝ)..1, W ^ a := by
    rcases hW1.eq_or_lt with h1 | hgt1
    · dsimp only [W]; rw [← h1]; simp
    · have hl := (log_pos hgt1).ne'
      have hd : ∀ a ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t ↦ W ^ t / log W) (W ^ a) a :=
        fun a _ ↦ by
          rw [show (fun t ↦ W ^ t / log W) = fun t ↦ exp (t * log W) / log W from by
            ext t; rw [rpow_def_of_pos (zero_lt_one.trans hgt1), mul_comm],
            rpow_def_of_pos (zero_lt_one.trans hgt1)]
          refine (((hasDerivAt_id' a).mul_const (log W)).exp.div_const (log W)).congr_deriv ?_
          dsimp only [W]
          field_simp [hl]
      have hcI : IntervalIntegrable (fun t : ℝ ↦ W ^ t) volume 0 1 :=
        (continuousOn_const.rpow continuousOn_id fun _ _ ↦
          Or.inl (zero_lt_one.trans hgt1).ne').intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcI, rpow_one, rpow_zero, ← sub_div]
      exact sqrt_le_sub_one_div_log hgt1
  have h_int_le := hsqrt_le.trans (intervalIntegral.integral_mono_on zero_le_one
    ((continuousOn_const.rpow continuousOn_id fun _ _ ↦
      Or.inl (zero_lt_one.trans_le hW1).ne').intervalIntegrable)
    (((continuous_singleBetWealth X m₀ n).comp
      (continuous_id.mul continuous_const)).intervalIntegrable 0 1) hconc)
  have hp_pos := ojPrior_pos_of_abs_le_one hne (abs_le.mpr hmem)
  have hsub : Ioo (min 0 lam) (max 0 lam) ⊆ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self.trans
    (Icc_subset_Icc (le_min (by norm_num) hmem.1) (max_le (by norm_num) hmem.2))
  have hint_w : ∫ t in Ioo (min 0 lam) (max 0 lam), singleBetWealth X m₀ t n =
      |lam| * ∫ a in (0 : ℝ)..1, singleBetWealth X m₀ (a * lam) n := by
    have hcomp := intervalIntegral.integral_comp_mul_right
      (fun t ↦ singleBetWealth X m₀ t n) hne (a := 0) (b := 1)
    simp only [zero_mul, one_mul, smul_eq_mul] at hcomp
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le min_le_max]
    rcases lt_or_gt_of_ne hne with hn | hp
    · rw [min_eq_right hn.le, max_eq_left hn.le, intervalIntegral.integral_symm, hcomp,
        abs_of_neg hn]
      field_simp [hne]
    · rw [min_eq_left hp.le, max_eq_right hp.le, hcomp, abs_of_pos hp]
      field_simp [hne]
  have hpt_prior : ∀ t ∈ Ioo (min 0 lam) (max 0 lam), ojPrior lam ≤ ojPrior t := fun t ht ↦ by
    rcases lt_or_gt_of_ne hne with hn | hp
    · rw [min_eq_right hn.le, max_eq_left hn.le] at ht
      exact ojPrior_le_of_abs_le ht.2.ne
        (by rw [abs_of_neg ht.2, abs_of_neg hn]; linarith [ht.1]) (abs_le.mpr hmem)
    · rw [min_eq_left hp.le, max_eq_right hp.le] at ht
      exact ojPrior_le_of_abs_le ht.1.ne'
        (by rw [abs_of_pos ht.1, abs_of_pos hp]; exact ht.2.le) (abs_le.mpr hmem)
  have hmix_ge : |lam| * ojPrior lam * √W ≤ ojMixtureWealth X m₀ n :=
    (mul_le_mul_of_nonneg_left h_int_le (by positivity)).trans <|
      (show |lam| * ojPrior lam * ∫ a in (0 : ℝ)..1, singleBetWealth X m₀ (a * lam) n =
          ∫ t in Ioo (min 0 lam) (max 0 lam), singleBetWealth X m₀ t n * ojPrior lam by
        rw [integral_mul_const, hint_w]; ring).trans_le <|
      (setIntegral_mono_on (((continuous_singleBetWealth X m₀ n).continuousOn (s :=
        Icc (min 0 lam) (max 0 lam))).integrableOn_Icc.mono_set Ioo_subset_Icc_self |>.mul_const
        (ojPrior lam)) ((integrableOn_singleBetWealth_mul_ojPrior X m₀ n).mono_set hsub)
        measurableSet_Ioo fun t ht ↦ mul_le_mul_of_nonneg_left (hpt_prior t ht)
          (singleBetWealth_pos_of_mem_Icc_one hm0 hm1 hX (hsub ht)).le).trans <|
        setIntegral_mono_set (integrableOn_singleBetWealth_mul_ojPrior X m₀ n)
          (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦
            mul_nonneg (singleBetWealth_pos_of_mem_Icc_one hm0 hm1 hX ht).le
              (ojPrior_nonneg (abs_le.mpr ht)))
          (Filter.Eventually.of_forall fun _ h ↦ hsub h)
  have hlog := log_le_log (by have := ojOptimalWealth_pos X m₀ n; positivity) hmix_ge
  rw [log_mul (by positivity) (sqrt_pos.mpr (ojOptimalWealth_pos X m₀ n)).ne',
    log_sqrt (ojOptimalWealth_pos X m₀ n).le] at hlog
  rw [ojRegret_def]
  linarith

/-- Local quadratic Taylor upper bound on `ojRegret` at an interior nonzero optimal bet. -/
theorem ojRegret_le_local_quad {X : ℕ → ℝ} {m₀ ρ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Icc (0 : ℝ) 1)
    (habs : |ojOptimalBet X m₀ n| < 1) (hne : ojOptimalBet X m₀ n ≠ 0) (hρ : 0 < ρ) :
    ojRegret X m₀ n ≤
      ρ ^ 2 * intrinsicVariance X m₀ n / (2 * (1 - |ojOptimalBet X m₀ n|) ^ 2) -
        log (min ρ |ojOptimalBet X m₀ n| * ojPrior (ojOptimalBet X m₀ n)) := by
  let lam := ojOptimalBet X m₀ n
  let V := intrinsicVariance X m₀ n
  let M : ℝ := V / (1 - |lam|) ^ 2
  have h1lam : 0 < 1 - |lam| := sub_pos.mpr habs
  let f : ℝ → ℝ := fun t ↦ log (singleBetWealth X m₀ t n)
  let f' : ℝ → ℝ := fun t ↦ - ∑ i ∈ range n, (X i - m₀) / (1 - t * (X i - m₀))
  let h : ℝ → ℝ := fun t ↦ f t - f lam + (M / 2) * (t - lam) ^ 2
  let h' : ℝ → ℝ := fun t ↦ f' t + M * (t - lam)
  have hmem_lam : ∀ u ∈ Icc (-|lam|) |lam|, u ∈ Icc (-1 : ℝ) 1 := fun u hu ↦
    ⟨by linarith [hu.1, habs], by linarith [hu.2, habs]⟩
  have h_h'_mono : MonotoneOn h' (Icc (-|lam|) |lam|) := by
    have hd : ∀ u ∈ Icc (-|lam|) |lam|, HasDerivAt h'
        (- ∑ i ∈ range n, (X i - m₀) ^ 2 / (1 - u * (X i - m₀)) ^ 2 + M) u := fun u hu ↦
      ((ojLogDeriv_deriv hm0 hm1 hX (hmem_lam u hu)).add
        (((hasDerivAt_id' u).sub_const lam).const_mul M)).congr_deriv (by ring)
    refine monotoneOn_of_deriv_nonneg (convex_Icc (-|lam|) |lam|)
      (fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      fun u hu ↦ ?_
    have hu' : u ∈ Icc (-|lam|) |lam| := interior_subset hu
    rw [(hd u hu').deriv]
    have hsum : ∑ i ∈ range n, (X i - m₀) ^ 2 / (1 - u * (X i - m₀)) ^ 2 ≤ M := by
      dsimp only [M, V]
      rw [intrinsicVariance_def, sum_div]
      refine sum_le_sum fun i hi ↦ ?_
      have hmul : |u * (X i - m₀)| ≤ |lam| := by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _)
          (abs_sub_le_one_of_mem_Icc hm0 hm1 (hX i (mem_range.mp hi)))).trans (abs_le.mpr hu')
      exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos h1lam 2)
        (pow_le_pow_left₀ h1lam.le (by linarith [(abs_le.mp hmul).2]) 2)
    linarith
  have hd_h : ∀ u ∈ Icc (-|lam|) |lam|, HasDerivAt h (h' u) u := fun u hu ↦
    ((sbw_log_deriv hm0 hm1 hX (hmem_lam u hu)).sub_const (f lam) |>.add
      (((hasDerivAt_id' u).sub_const lam).pow 2 |>.const_mul (M / 2))).congr_deriv
      (by simp only [Nat.add_one_sub_one, pow_one, mul_one, h', f']; ring)
  have hlm : lam ∈ Icc (-|lam|) |lam| := ⟨neg_abs_le lam, le_abs_self lam⟩
  have hh'_lam : h' lam = 0 := by
    simpa [h', f'] using sum_div_one_sub_ojOptimalBet_eq_zero hm0 hm1 hX habs
  have h_quad : ∀ t, |t| ≤ |lam| → f lam - (M / 2) * (t - lam) ^ 2 ≤ f t := fun t htle ↦ by
    have ht_mem := abs_le.mp htle
    have hh_nn : 0 ≤ h t := by
      rcases le_total t lam with hle | hge
      · have hs := Icc_subset_Icc ht_mem.1 hlm.2
        simpa [h] using (antitoneOn_of_deriv_nonpos (convex_Icc t lam)
          (fun u hu ↦ (hd_h u (hs hu)).continuousAt.continuousWithinAt)
          (fun u hu ↦
            (hd_h u (hs (interior_subset hu))).differentiableAt.differentiableWithinAt)
          fun u hu ↦ (hd_h u (hs (interior_subset hu))).deriv ▸
            ((h_h'_mono (hs (interior_subset hu)) hlm (interior_subset hu).2).trans_eq hh'_lam))
          ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
      · have hs := Icc_subset_Icc hlm.1 ht_mem.2
        simpa [h] using (monotoneOn_of_deriv_nonneg (convex_Icc lam t)
          (fun u hu ↦ (hd_h u (hs hu)).continuousAt.continuousWithinAt)
          (fun u hu ↦
            (hd_h u (hs (interior_subset hu))).differentiableAt.differentiableWithinAt)
          fun u hu ↦ (hd_h u (hs (interior_subset hu))).deriv ▸ (hh'_lam.symm.trans_le
            (h_h'_mono hlm (hs (interior_subset hu)) (interior_subset hu).1)))
          ⟨le_rfl, hge⟩ ⟨hge, le_rfl⟩ hge
    dsimp only [h] at hh_nn
    linarith
  let δ := min ρ |lam|
  have hδ_pos : 0 < δ := lt_min hρ (abs_pos.mpr hne)
  let a := if 0 < lam then lam - δ else lam
  let b := if 0 < lam then lam else lam + δ
  have hab_len : b - a = δ := by by_cases hp : 0 < lam <;> simp [a, b, hp]
  have hIoo : ∀ t ∈ Ioo a b, t ∈ Icc (-1 : ℝ) 1 ∧ t ≠ 0 ∧ |t| ≤ |lam| ∧ |t - lam| ≤ ρ :=
    fun t ht ↦ by
      have hm : lam ∈ Icc (-1 : ℝ) 1 := ojOptimalBet_mem X m₀ n
      have hδl : δ ≤ |lam| := min_le_right ρ |lam|
      have hδρ : δ ≤ ρ := min_le_left ρ |lam|
      by_cases hp : 0 < lam
      · simp only [a, b, hp, ↓reduceIte] at ht
        rw [abs_of_pos hp] at hδl
        have hp0 : 0 < t := by linarith [ht.1, hδl]
        rw [abs_of_nonneg hp0.le, abs_of_pos hp]
        exact ⟨⟨by linarith, ht.2.le.trans hm.2⟩, hp0.ne', ht.2.le,
          abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
      · have hn : lam < 0 := lt_of_le_of_ne (not_lt.mp hp) hne
        simp only [a, b, hp, ↓reduceIte] at ht
        rw [abs_of_neg hn] at hδl
        have hn0 : t < 0 := by linarith [ht.2, hδl]
        rw [abs_of_nonpos hn0.le, abs_of_neg hn]
        exact ⟨⟨hm.1.trans ht.1.le, by linarith⟩, hn0.ne, by linarith [ht.1],
          abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  let C := ojOptimalWealth X m₀ n * exp (-(ρ ^ 2 * V / (2 * (1 - |lam|) ^ 2))) * ojPrior lam
  have hW_lo : C * δ ≤ ojMixtureWealth X m₀ n := by
    rw [← hab_len]
    refine ojMixtureWealth_ge_mul_sub_of_Ioo hm0 hm1 hX (by linarith [hab_len, hδ_pos])
      (fun t ht ↦ (hIoo t ht).1) fun t ht ↦ ?_
    obtain ⟨hmem_t, hne_t, habs_t, hdist_t⟩ := hIoo t ht
    have hq : (M / 2) * (t - lam) ^ 2 ≤ ρ ^ 2 * V / (2 * (1 - |lam|) ^ 2) :=
      (mul_le_mul_of_nonneg_left
        ((sq_abs (t - lam)) ▸ pow_le_pow_left₀ (abs_nonneg _) hdist_t 2)
        (by have := intrinsicVariance_nonneg X m₀ n; dsimp [M]; positivity)).trans_eq
        (by dsimp [M]; field_simp)
    have hexp : ojOptimalWealth X m₀ n * exp (-(ρ ^ 2 * V / (2 * (1 - |lam|) ^ 2))) ≤
        singleBetWealth X m₀ t n := by
      rw [← singleBetWealth_ojOptimalBet_eq X m₀ n,
        ← exp_log (singleBetWealth_pos_of_mem_Icc_one hm0 hm1 hX (ojOptimalBet_mem X m₀ n)),
        ← exp_log (singleBetWealth_pos_of_mem_Icc_one hm0 hm1 hX hmem_t), ← exp_add]
      exact exp_le_exp.mpr (by have := h_quad t habs_t; dsimp [f] at this; linarith)
    exact mul_le_mul hexp
      (ojPrior_le_of_abs_le hne_t habs_t (abs_le.mpr (ojOptimalBet_mem X m₀ n)))
      (ojPrior_nonneg (abs_le.mpr (ojOptimalBet_mem X m₀ n)))
      (singleBetWealth_pos_of_mem_Icc_one hm0 hm1 hX hmem_t).le
  have hp_pos := ojPrior_pos_of_abs_le_one hne (abs_le.mpr (ojOptimalBet_mem X m₀ n))
  have hC_pos : 0 < C := by have := ojOptimalWealth_pos X m₀ n; positivity
  have hlog := log_le_log (mul_pos hC_pos hδ_pos) hW_lo
  rw [log_mul hC_pos.ne' hδ_pos.ne', log_mul (mul_pos (ojOptimalWealth_pos X m₀ n)
      (exp_pos _)).ne' hp_pos.ne', log_mul (ojOptimalWealth_pos X m₀ n).ne' (exp_pos _).ne',
    log_exp] at hlog
  rw [ojRegret_def, log_mul hδ_pos.ne' hp_pos.ne']
  linarith

/-- If `|ojOptimalBet X m₀ n| = 1`, then `intrinsicVariance X m₀ n / 2 ≤ |partialDrift X m₀ n|`. -/
theorem ojOptimalBet_boundary_drift_le {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Icc (0 : ℝ) 1)
    (habs : |ojOptimalBet X m₀ n| = 1) :
    intrinsicVariance X m₀ n / 2 ≤ |partialDrift X m₀ n| := by
  rcases (abs_eq zero_le_one).mp habs with h1 | hm1'
  · have hge0 : 0 ≤ - ∑ i ∈ range n, (X i - m₀) / (1 - (X i - m₀)) := by
      simpa only [one_mul] using ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp
        (sbw_log_deriv hm0 hm1 hX (by norm_num))).mono_left (nhdsLT_le_nhdsNE 1))
        (eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun t ht ↦ by
          have htI : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2.le⟩
          have hle := log_le_log (singleBetWealth_pos_of_mem_Icc_one hm0 hm1 hX htI)
            (isMaxOn_ojOptimalBet X m₀ n htI)
          rw [slope_def_field]; rw [h1] at hle
          exact div_nonneg_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr ht.2.le))
    have hsum1 : intrinsicVariance X m₀ n / 2 ≤
        ∑ i ∈ range n, ((X i - m₀) / (1 - (X i - m₀)) - (X i - m₀)) := by
      rw [intrinsicVariance_def, sum_div]
      refine sum_le_sum fun i hi ↦ ?_
      have hp := one_sub_ojOptimalBet_mul_pos hm0 hm1 hX (mem_range.mp hi)
      rw [h1, one_mul] at hp
      rw [show (X i - m₀) / (1 - (X i - m₀)) - (X i - m₀) =
        (X i - m₀) ^ 2 / (1 - (X i - m₀)) from by field_simp [hp.ne']; ring]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hp (by linarith [(hX i (mem_range.mp hi)).1])
    rw [sum_sub_distrib, ← partialDrift_def] at hsum1
    exact (by linarith : intrinsicVariance X m₀ n / 2 ≤ -partialDrift X m₀ n).trans (neg_le_abs _)
  · have hle0 : - ∑ i ∈ range n, (X i - m₀) / (1 + (X i - m₀)) ≤ 0 := by
      simpa only [neg_one_mul, sub_neg_eq_add] using le_of_tendsto
        ((hasDerivAt_iff_tendsto_slope.mp
          (sbw_log_deriv hm0 hm1 hX (by norm_num))).mono_left (nhdsGT_le_nhdsNE (-1)))
        (eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 0)) fun t ht ↦ by
          have htI : t ∈ Icc (-1 : ℝ) 1 := ⟨ht.1.le, by linarith [ht.2]⟩
          have hle := log_le_log (singleBetWealth_pos_of_mem_Icc_one hm0 hm1 hX htI)
            (isMaxOn_ojOptimalBet X m₀ n htI)
          rw [slope_def_field]; rw [hm1'] at hle
          exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (by linarith [ht.1]))
    have hsum1 : intrinsicVariance X m₀ n / 2 ≤
        ∑ i ∈ range n, ((X i - m₀) - (X i - m₀) / (1 + (X i - m₀))) := by
      rw [intrinsicVariance_def, sum_div]
      refine sum_le_sum fun i hi ↦ ?_
      have hp := one_sub_ojOptimalBet_mul_pos hm0 hm1 hX (mem_range.mp hi)
      rw [hm1', neg_one_mul, sub_neg_eq_add] at hp
      rw [show (X i - m₀) - (X i - m₀) / (1 + (X i - m₀)) =
        (X i - m₀) ^ 2 / (1 + (X i - m₀)) from by field_simp [hp.ne']; ring]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hp (by linarith [(hX i (mem_range.mp hi)).2])
    rw [sum_sub_distrib, ← partialDrift_def] at hsum1
    exact (by linarith : intrinsicVariance X m₀ n / 2 ≤ partialDrift X m₀ n).trans (le_abs_self _)

/-- Two-sided drift-variance sandwich for an interior optimal bet `|ojOptimalBet X m₀ n| < 1`. -/
theorem ojOptimalBet_interior_bounds {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Icc (0 : ℝ) 1)
    (habs : |ojOptimalBet X m₀ n| < 1) :
    |ojOptimalBet X m₀ n| * intrinsicVariance X m₀ n ≤ 2 * |partialDrift X m₀ n| ∧
      |partialDrift X m₀ n| ≤
        |ojOptimalBet X m₀ n| * (intrinsicVariance X m₀ n + |partialDrift X m₀ n|) := by
  let lam := ojOptimalBet X m₀ n
  let Q : ℝ := ∑ i ∈ range n, (X i - m₀) ^ 2 / (1 - lam * (X i - m₀))
  have hp : ∀ i < n, 0 < 1 - lam * (X i - m₀) := fun i hi ↦
    one_sub_ojOptimalBet_mul_pos hm0 hm1 hX hi
  have hQ_nn : 0 ≤ Q := sum_nonneg fun i hi ↦ div_nonneg (sq_nonneg _) (hp i (mem_range.mp hi)).le
  have hS_eq : partialDrift X m₀ n + lam * Q = 0 := by
    have hderiv0 := sum_div_one_sub_ojOptimalBet_eq_zero hm0 hm1 hX habs
    have hsplit : ∑ i ∈ range n, (X i - m₀) / (1 - lam * (X i - m₀)) =
        partialDrift X m₀ n + lam * Q := by
      dsimp only [Q]
      rw [partialDrift_def, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i hi ↦ ?_
      have hi0 := (hp i (mem_range.mp hi)).ne'
      rw [← mul_div_assoc, add_div' _ _ _ hi0, div_eq_div_iff hi0 hi0]
      ring
    linarith
  have hS_abs : |partialDrift X m₀ n| = |lam| * Q := by
    rw [eq_neg_of_add_eq_zero_left hS_eq, abs_neg, abs_mul, abs_of_nonneg hQ_nn]
  have hQ_lo : intrinsicVariance X m₀ n / 2 ≤ Q := by
    dsimp only [Q]
    rw [intrinsicVariance_def, sum_div]
    refine sum_le_sum fun i hi ↦ ?_
    have hi' := mem_range.mp hi
    have hmul : |lam * (X i - m₀)| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        (abs_sub_le_one_of_mem_Icc hm0 hm1 (hX i hi'))).trans habs.le
    exact div_le_div_of_nonneg_left (sq_nonneg _) (hp i hi') (by linarith [(abs_le.mp hmul).1])
  have hQ_hi : Q * (1 - |lam|) ≤ intrinsicVariance X m₀ n := by
    dsimp only [Q]
    rw [intrinsicVariance_def, sum_mul]
    refine sum_le_sum fun i hi ↦ ?_
    have hi' := mem_range.mp hi
    have hmul : |lam * (X i - m₀)| ≤ |lam| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_sub_le_one_of_mem_Icc hm0 hm1 (hX i hi'))
    rw [div_mul_eq_mul_div, div_le_iff₀ (hp i hi')]
    exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hmul).2]) (sq_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left hQ_hi (abs_nonneg lam)
  rw [← mul_assoc, ← hS_abs] at h2
  exact ⟨by rw [hS_abs]; linarith [mul_le_mul_of_nonneg_left hQ_lo (abs_nonneg lam)],
    by linarith⟩

end Papers.arxiv_2604_20172
