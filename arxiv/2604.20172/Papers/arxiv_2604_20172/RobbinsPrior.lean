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

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Modified Robbins Prior Properties and General Regret Bounds

Establishes analytic properties of the modified Robbins prior density `robbinsPrior` and the
general hindsight-regret upper bounds from Section 4 and Appendix A of `arXiv:2604.20172v3`.

## Main declarations

* Prior symmetry, positivity, monotonicity, measurability, and exact mass:
  `robbinsPrior_neg_arg`, `robbinsPrior_pos_of_mem_Ioc`, `robbinsPrior_pos_of_mem_Ico`,
  `robbinsPrior_pos_of_ne_zero`, `robbinsPrior_nonneg`, `measurable_robbinsPrior`,
  `robbinsPrior_mul_abs_eq`, `robbinsPrior_mul_abs_boundary`, `robbinsPrior_antitoneOn_pos`,
  `robbinsPrior_monotoneOn_neg`, `robbinsPrior_ge_of_abs_le`, `robbinsPrior_integrableOn_pos`,
  `robbinsPrior_integral_pos`, `robbinsPrior_integrableOn_neg`, `robbinsPrior_integral_neg`,
  `robbinsPrior_integrableOn_betInterval`, `robbinsPrior_integral_betInterval`.
* Robbins mixture wealth positivity and zero-variance value:
  `singleBetWealth_mul_robbinsPrior_integrableOn`, `robbinsMixtureWealth_zero`,
  `robbinsMixtureWealth_pos`, `robbinsMixtureWealth_eq_one_of_intrinsicVariance_zero`,
  `robbinsMixture_regret_of_intrinsicVariance_zero`.
* General regret upper bounds and log-wealth calculus helpers:
  `robbinsMixture_regret_le_half_log_optimal`, `robbinsMixture_regret_le_local_quad`,
  `logSingleBetWealth`, `logSingleBetWealthDeriv`, `logSingleBetWealthDeriv2`,
  `logSingleBetWealthDeriv_optimalBet_eq_zero`.

## Source correspondence (`arXiv:2604.20172`)

* `Bounded_CR_content_revised.tex` Section 4 (`\label{eq:mixwealthbdd}`, lines 138–146):
  `robbinsPrior` properties, total mass `1`, and zero-variance value `1`.
* `Bounded_CR_Appendix.tex` Appendix A (`\label{lem:regbound1}`, lines 70–93):
  `robbinsMixture_regret_le_half_log_optimal`.
* `Bounded_CR_Appendix.tex` Appendix A (`\label{lem:regbound2.5}`, lines 96–126):
  `robbinsMixture_regret_le_local_quad`.

## Formalization notes

`optimalBet X m₀ n ≠ 0` in `robbinsMixture_regret_le_half_log_optimal` and
`robbinsMixture_regret_le_local_quad` guards `Real.log` at `0` where `robbinsPrior m₀ 0 * |0| = 0`.
-/

public section

namespace Papers.arxiv_2604_20172

open Filter Finset MeasureTheory Real
open scoped Topology

/-! ### Symmetry, positivity, monotonicity, measurability, and integrability of `robbinsPrior` -/

/-- Reflection symmetry `robbinsPrior m₀ (-lam) = robbinsPrior (1 - m₀) lam`. -/
theorem robbinsPrior_neg_arg (m₀ lam : ℝ) :
    robbinsPrior m₀ (-lam) = robbinsPrior (1 - m₀) lam := by
  rcases lt_trichotomy lam 0 with hlt | rfl | hgt
  · rw [robbinsPrior_of_pos (neg_pos.mpr hlt), robbinsPrior_of_neg hlt]
  · simp
  · rw [robbinsPrior_of_neg (neg_lt_zero.mpr hgt), robbinsPrior_of_pos hgt, neg_neg, sub_sub_cancel]

/-- Whenever `exp 1 < x`, one has `1 < log x`. -/
theorem one_lt_log_of_exp_one_lt {x : ℝ} (h : exp 1 < x) : 1 < log x :=
  (log_exp 1).symm.trans_lt (log_lt_log (exp_pos 1) h)

/-- Lower bounds on `6.6 * exp 1 / u` and its iterated logarithms for `u ∈ (0, 1]`. -/
theorem six_point_six_exp_div_gt {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    exp 1 < 6.6 * exp 1 / u ∧ 1 < log (6.6 * exp 1 / u) ∧
      0 < log (log (6.6 * exp 1 / u)) := by
  have hexp_lt : exp 1 < 6.6 * exp 1 / u :=
    (by linarith [exp_pos 1] : exp 1 < 6.6 * _).trans_le
      ((le_div_iff₀ hu0).mpr (mul_le_of_le_one_right (by positivity) hu1))
  have h1_lt := one_lt_log_of_exp_one_lt hexp_lt
  exact ⟨hexp_lt, h1_lt, log_pos h1_lt⟩

/-- Monotonicity of double and triple logarithms above `exp 1`. -/
theorem iterLog_mono {a b : ℝ} (ha : exp 1 < a) (hab : a ≤ b) :
    log (log a) ≤ log (log b) ∧ log (log (log a)) ≤ log (log (log b)) := by
  have hl1 := log_le_log ((exp_pos 1).trans ha) hab
  have hl2 := log_le_log (zero_lt_one.trans (one_lt_log_of_exp_one_lt ha)) hl1
  exact ⟨hl2, log_le_log (log_pos (one_lt_log_of_exp_one_lt ha)) hl2⟩

/-- Strict positivity of `robbinsPrior m₀` on `(0, 1 / (1 - m₀)]`. -/
theorem robbinsPrior_pos_of_mem_Ioc {m₀ lam : ℝ} (hm1 : m₀ < 1)
    (hlam : lam ∈ Set.Ioc 0 (1 / (1 - m₀))) : 0 < robbinsPrior m₀ lam := by
  have hm1_pos : 0 < 1 - m₀ := sub_pos.mpr hm1
  have hu1 : (1 - m₀) * lam ≤ 1 :=
    (mul_le_mul_of_nonneg_left hlam.2 hm1_pos.le).trans_eq (mul_one_div_cancel hm1_pos.ne')
  obtain ⟨_, hl1, hl2⟩ := six_point_six_exp_div_gt (mul_pos hm1_pos hlam.1) hu1
  rw [robbinsPrior_of_pos hlam.1]
  exact div_pos robbinsConstant_pos
    (mul_pos (mul_pos (mul_pos (by norm_num) hlam.1) (zero_lt_one.trans hl1)) (sq_pos_of_pos hl2))

/-- Strict positivity of `robbinsPrior m₀` on `[-1 / m₀, 0)`. -/
theorem robbinsPrior_pos_of_mem_Ico {m₀ lam : ℝ} (hm0 : 0 < m₀)
    (hlam : lam ∈ Set.Ico (-(1 / m₀)) 0) : 0 < robbinsPrior m₀ lam := by
  have hmem : -lam ∈ Set.Ioc 0 (1 / (1 - (1 - m₀))) := by
    rw [sub_sub_cancel]; exact ⟨neg_pos.mpr hlam.2, by linarith [hlam.1]⟩
  simpa only [← robbinsPrior_neg_arg, neg_neg] using
    robbinsPrior_pos_of_mem_Ioc (m₀ := 1 - m₀) (by linarith) hmem

/-- Strict positivity of `robbinsPrior m₀` at nonzero points of `betInterval m₀`. -/
theorem robbinsPrior_pos_of_ne_zero {m₀ lam : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hlam : lam ∈ betInterval m₀) (hne : lam ≠ 0) : 0 < robbinsPrior m₀ lam := by
  rw [mem_betInterval_iff] at hlam
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact robbinsPrior_pos_of_mem_Ico hm0 ⟨hlam.1, hlt⟩
  · exact robbinsPrior_pos_of_mem_Ioc hm1 ⟨hgt, hlam.2⟩

/-- Nonnegativity of `robbinsPrior m₀` on `betInterval m₀`. -/
theorem robbinsPrior_nonneg {m₀ lam : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hlam : lam ∈ betInterval m₀) : 0 ≤ robbinsPrior m₀ lam := by
  by_cases hne : lam = 0
  · subst hne; simp
  · exact (robbinsPrior_pos_of_ne_zero hm0 hm1 hlam hne).le

/-- Borel measurability of `robbinsPrior m₀`. -/
theorem measurable_robbinsPrior (m₀ : ℝ) : Measurable (robbinsPrior m₀) := by
  rw [show robbinsPrior m₀ = fun lam ↦
      if 0 < lam then
        robbinsConstant / (2 * lam * log (6.6 * exp 1 / ((1 - m₀) * lam)) *
          (log (log (6.6 * exp 1 / ((1 - m₀) * lam)))) ^ 2)
      else if lam < 0 then
        robbinsConstant / (2 * (-lam) * log (6.6 * exp 1 / (m₀ * (-lam))) *
          (log (log (6.6 * exp 1 / (m₀ * (-lam))))) ^ 2)
      else 0 from funext (robbinsPrior_def m₀)]
  have hq₁ : Measurable fun lam : ℝ ↦ 6.6 * exp 1 / ((1 - m₀) * lam) :=
    measurable_const.div (measurable_const.mul measurable_id)
  have hq₂ : Measurable fun lam : ℝ ↦ 6.6 * exp 1 / (m₀ * (-lam)) :=
    measurable_const.div (measurable_const.mul measurable_id.neg)
  have hm₁ : Measurable fun lam : ℝ ↦
      robbinsConstant / (2 * lam * log (6.6 * exp 1 / ((1 - m₀) * lam)) *
        (log (log (6.6 * exp 1 / ((1 - m₀) * lam)))) ^ 2) :=
    measurable_const.div ((((measurable_const.mul measurable_id).mul
      (measurable_log.comp hq₁)).mul ((measurable_log.comp (measurable_log.comp hq₁)).pow_const 2)))
  have hm₂ : Measurable fun lam : ℝ ↦
      robbinsConstant / (2 * (-lam) * log (6.6 * exp 1 / (m₀ * (-lam))) *
        (log (log (6.6 * exp 1 / (m₀ * (-lam))))) ^ 2) :=
    measurable_const.div ((((measurable_const.mul measurable_id.neg).mul
      (measurable_log.comp hq₂)).mul ((measurable_log.comp (measurable_log.comp hq₂)).pow_const 2)))
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) hm₁
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) hm₂ measurable_const)

/-- Unified formula for `robbinsPrior m₀ lam * |lam|` in terms of `alphaSide`. -/
theorem robbinsPrior_mul_abs_eq {m₀ lam : ℝ} (hne : lam ≠ 0) :
    robbinsPrior m₀ lam * |lam| =
      robbinsConstant / (2 * log (6.6 * exp 1 / (alphaSide m₀ lam * |lam|)) *
        (log (log (6.6 * exp 1 / (alphaSide m₀ lam * |lam|)))) ^ 2) := by
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · rw [robbinsPrior_of_neg hneg, abs_of_neg hneg, alphaSide_of_neg hneg]
    have hne' := neg_ne_zero.mpr hne; field_simp [hne']
  · rw [robbinsPrior_of_pos hpos, abs_of_pos hpos, alphaSide_of_nonneg hpos.le]; field_simp [hne]

/-- Exact value of `robbinsPrior m₀ lam * |lam|` at `betIntervalBoundary m₀`. -/
theorem robbinsPrior_mul_abs_boundary {m₀ lam : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hlam : lam ∈ betIntervalBoundary m₀) :
    robbinsPrior m₀ lam * |lam| =
      robbinsConstant / (2 * log (6.6 * exp 1) * robbinsConstant ^ 2) := by
  have hne : lam ≠ 0 := by
    rcases mem_betIntervalBoundary_iff.mp hlam with rfl | rfl
    · exact neg_ne_zero.mpr (one_div_pos.mpr hm0).ne'
    · exact (one_div_pos.mpr (sub_pos.mpr hm1)).ne'
  rw [robbinsPrior_mul_abs_eq hne, mul_comm (alphaSide m₀ lam) |lam|,
    abs_mul_alphaSide_eq_one_of_mem_boundary hm0 hm1 hlam, div_one, robbinsConstant_def]

/-- Cubic Taylor bounds on `log (1 - t)` for `t ∈ [0, 1 / 2]`. -/
theorem log_one_sub_cubic_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    -t - t ^ 2 / 2 - t ^ 3 ≤ log (1 - t) ∧ t + t ^ 2 / 2 + t ^ 3 / 3 ≤ -log (1 - t) := by
  have hsub : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2), 1 - u ≠ 0 := fun _ hu ↦ by linarith [hu.2]
  have hlogc : ContinuousOn (fun u : ℝ ↦ log (1 - u)) (Set.Icc 0 (1 / 2)) :=
    (continuous_const.sub continuous_id).continuousOn.log hsub
  let g₁ : ℝ → ℝ := fun u ↦ log (1 - u) + u + u ^ 2 / 2 + u ^ 3
  let g₂ : ℝ → ℝ := fun u ↦ -log (1 - u) - u - u ^ 2 / 2 - u ^ 3 / 3
  have hd₁ : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt g₁ (u ^ 2 * (2 - 3 * u) / (1 - u)) u :=
    fun u hu ↦ ((((((hasDerivAt_id' u).const_sub 1).log (hsub u hu)).add (hasDerivAt_id' u)).add
      ((hasDerivAt_pow 2 u).div_const 2)).add (hasDerivAt_pow 3 u)).congr_deriv (by
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; field_simp [hsub u hu]; ring)
  have hd₂ : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt g₂ (u ^ 3 / (1 - u)) u :=
    fun u hu ↦ ((((((hasDerivAt_id' u).const_sub 1).log (hsub u hu)).neg.sub
      (hasDerivAt_id' u)).sub ((hasDerivAt_pow 2 u).div_const 2)).sub
      ((hasDerivAt_pow 3 u).div_const 3)).congr_deriv (by
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; field_simp [hsub u hu]; ring)
  have hm₁ : MonotoneOn g₁ (Set.Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (((hlogc.add continuousOn_id).add ((continuousOn_id.pow 2).div_const 2)).add
        (continuousOn_id.pow 3))
      (fun u hu ↦ (hd₁ u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      fun u hu ↦ by
        have hu' := interior_subset hu; rw [(hd₁ u hu').deriv]
        have : 0 < 1 - u := by linarith [hu'.2]
        have : 0 ≤ 2 - 3 * u := by linarith [hu'.2]
        positivity
  have hm₂ : MonotoneOn g₂ (Set.Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (((hlogc.neg.sub continuousOn_id).sub ((continuousOn_id.pow 2).div_const 2)).sub
        ((continuousOn_id.pow 3).div_const 3))
      (fun u hu ↦ (hd₂ u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      fun u hu ↦ by
        have hu' := interior_subset hu; rw [(hd₂ u hu').deriv]
        have : 0 < 1 - u := by linarith [hu'.2]
        have : 0 ≤ u := hu'.1
        positivity
  have h₁ := hm₁ ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  have h₂ := hm₂ ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  simp only [g₁, g₂, sub_zero, log_one, add_zero, neg_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at h₁ h₂
  exact ⟨by linarith, by linarith⟩

/-- Numerical lower bounds on `log (6.6 * exp 1)` and `robbinsConstant`. -/
theorem six_point_six_exp_num_bounds :
    2.88705 < log (6.6 * exp 1) ∧ 1.06019 < robbinsConstant ∧
      2 < (log (6.6 * exp 1) - 1) * robbinsConstant := by
  have hlog11 : 1 / 11 + (1 / 11 : ℝ) ^ 2 / 2 + (1 / 11 : ℝ) ^ 3 / 3 ≤
      log ((1 - 1 / 11 : ℝ)⁻¹) := by
    rw [log_inv]; exact (log_one_sub_cubic_bounds (by norm_num) (by norm_num)).2
  have h66_lo : 1.88705 < log 6.6 := by
    rw [show (6.6 : ℝ) = 2 * 3 * (1 - 1 / 11 : ℝ)⁻¹ by norm_num,
      log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num)]
    linarith [log_two_gt_d9, log_three_gt_d9, hlog11]
  have hv_eq : log (6.6 * exp 1) = log 6.6 + 1 := by
    rw [log_mul (by norm_num) (exp_ne_zero 1), log_exp]
  have hv_lt3 : log (6.6 * exp 1) < 3 := by
    have hexp2 : exp 2 = exp 1 * exp 1 := by simpa [one_add_one_eq_two] using exp_add 1 1
    have h66_lt : log 6.6 < 2 :=
      (log_lt_log (by norm_num) (by rw [hexp2]; nlinarith [exp_one_gt_d9])).trans_eq (log_exp 2)
    linarith
  set t : ℝ := 1 - log (6.6 * exp 1) / 3
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have ht_hi : t < 0.03765 := by dsimp only [t]; linarith
  have hlogv_ge : log 3 - t - t ^ 2 / 2 - t ^ 3 ≤ robbinsConstant := by
    have hv3 : log (6.6 * exp 1) = 3 * (1 - t) := by dsimp only [t]; ring
    rw [robbinsConstant_def, hv3, log_mul (by norm_num) (by linarith)]
    linarith [(log_one_sub_cubic_bounds ht0 (by linarith)).1]
  have hpoly : t + t ^ 2 / 2 + t ^ 3 ≤ 0.03842 := by nlinarith [sq_nonneg t]
  have hrc_lo : 1.06019 < robbinsConstant := by linarith [log_three_gt_d9, hlogv_ge, hpoly]
  have hprod : 2 < log 6.6 * robbinsConstant := by nlinarith
  exact ⟨by linarith, hrc_lo, by rwa [show log (6.6 * exp 1) - 1 = log 6.6 by linarith]⟩

private lemma monotoneOn_robbinsDenom :
    MonotoneOn (fun u : ℝ ↦ u * log (6.6 * exp 1 / u) * (log (log (6.6 * exp 1 / u))) ^ 2)
      (Set.Ioc 0 1) := by
  let c : ℝ := 6.6 * exp 1
  have hc_ne : c ≠ 0 := by positivity
  have hderiv : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ x * log (c / x) * (log (log (c / x))) ^ 2)
        (log (log (c / u)) * ((log (c / u) - 1) * log (log (c / u)) - 2)) u := fun u hu ↦ by
    obtain ⟨_, hl1, _⟩ := six_point_six_exp_div_gt hu.1 hu.2
    have hl1_ne : log (c / u) ≠ 0 := by dsimp only [c]; linarith
    have hdu : HasDerivAt (fun x : ℝ ↦ c / x) (c * -(u ^ 2)⁻¹) u :=
      ((hasDerivAt_inv hu.1.ne').const_mul c).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ (div_eq_mul_inv c x).symm)
    have hdl1 : HasDerivAt (fun x ↦ log (c / x)) (-1 / u) u :=
      (hdu.log (div_pos (by positivity) hu.1).ne').congr_deriv (by field_simp [hu.1.ne', hc_ne])
    refine (((hasDerivAt_id u).mul hdl1).mul ((hdl1.log hl1_ne).pow 2)).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.pow_apply, id_eq]; field_simp [hu.1.ne', hl1_ne]; ring
  refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1) ?_ ?_ ?_
  · have hl1 : ContinuousOn (fun x ↦ log (c / x)) (Set.Ioc 0 1) :=
      ContinuousOn.log (continuousOn_const.div continuousOn_id fun _ hx ↦ hx.1.ne')
        fun _ hx ↦ (div_pos (by positivity) hx.1).ne'
    exact (continuousOn_id.mul hl1).mul ((hl1.log fun _ hx ↦ by
      dsimp only [c]; linarith [(six_point_six_exp_div_gt hx.1 hx.2).2.1]).pow 2)
  · exact fun u hu ↦ (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt
  · intro u hu
    have hu' : u ∈ Set.Ioc (0 : ℝ) 1 := interior_subset hu
    rw [(hderiv u hu').deriv]
    obtain ⟨_, _, hl2⟩ := six_point_six_exp_div_gt hu'.1 hu'.2
    have hbase : log c ≤ log (c / u) := log_le_log (by positivity)
      ((le_div_iff₀ hu'.1).mpr (mul_le_of_le_one_right (by positivity) hu'.2))
    have hbase2 : log (log c) ≤ log (log (c / u)) :=
      log_le_log (by dsimp only [c]; linarith [one_lt_log_six_point_six_mul_exp]) hbase
    have h1 : (log c - 1) * log (log c) ≤ (log (c / u) - 1) * log (log (c / u)) :=
      mul_le_mul (by linarith) hbase2 (by dsimp only [c]; exact robbinsConstant_pos.le)
        (by dsimp only [c]; linarith [one_lt_log_six_point_six_mul_exp])
    have h2 : 2 < (log c - 1) * log (log c) := by
      dsimp only [c]; exact six_point_six_exp_num_bounds.2.2
    exact mul_nonneg hl2.le (by linarith)

/-- Radial antitone monotonicity of `robbinsPrior m₀` on `(0, 1 / (1 - m₀)]`. -/
theorem robbinsPrior_antitoneOn_pos {m₀ : ℝ} (hm1 : m₀ < 1) :
    AntitoneOn (robbinsPrior m₀) (Set.Ioc 0 (1 / (1 - m₀))) := by
  intro x hx y hy hxy
  have hm1_pos : 0 < 1 - m₀ := sub_pos.mpr hm1
  have hux : (1 - m₀) * x ∈ Set.Ioc 0 1 := ⟨mul_pos hm1_pos hx.1,
    (mul_le_mul_of_nonneg_left hx.2 hm1_pos.le).trans_eq (mul_one_div_cancel hm1_pos.ne')⟩
  have huy : (1 - m₀) * y ∈ Set.Ioc 0 1 := ⟨mul_pos hm1_pos hy.1,
    (mul_le_mul_of_nonneg_left hy.2 hm1_pos.le).trans_eq (mul_one_div_cancel hm1_pos.ne')⟩
  obtain ⟨_, hl1, hl2⟩ := six_point_six_exp_div_gt hux.1 hux.2
  have hdiv := div_le_div_of_nonneg_left (mul_nonneg hm1_pos.le robbinsConstant_pos.le)
    (mul_pos (mul_pos hux.1 (zero_lt_one.trans hl1)) (sq_pos_of_pos hl2))
    (monotoneOn_robbinsDenom hux huy (mul_le_mul_of_nonneg_left hxy hm1_pos.le))
  have hscale : ∀ z : ℝ, 0 < z → robbinsPrior m₀ z = ((1 - m₀) * robbinsConstant) /
      (2 * (((1 - m₀) * z) * log (6.6 * exp 1 / ((1 - m₀) * z)) *
        (log (log (6.6 * exp 1 / ((1 - m₀) * z)))) ^ 2)) := fun z hz ↦ by
    rw [robbinsPrior_of_pos hz]; field_simp [hm1_pos.ne']
  rw [hscale x hx.1, hscale y hy.1]
  simpa [div_div, mul_comm (2 : ℝ)] using div_le_div_of_nonneg_right hdiv (by norm_num)

/-- Radial monotone growth of `robbinsPrior m₀` on `[-1 / m₀, 0)`. -/
theorem robbinsPrior_monotoneOn_neg {m₀ : ℝ} (hm0 : 0 < m₀) :
    MonotoneOn (robbinsPrior m₀) (Set.Ico (-(1 / m₀)) 0) := by
  intro x hx y hy hxy
  have hx' : -x ∈ Set.Ioc 0 (1 / (1 - (1 - m₀))) := by
    rw [sub_sub_cancel]; exact ⟨neg_pos.mpr hx.2, by linarith [hx.1]⟩
  have hy' : -y ∈ Set.Ioc 0 (1 / (1 - (1 - m₀))) := by
    rw [sub_sub_cancel]; exact ⟨neg_pos.mpr hy.2, by linarith [hy.1]⟩
  simpa only [← robbinsPrior_neg_arg, neg_neg] using
    robbinsPrior_antitoneOn_pos (m₀ := 1 - m₀) (by linarith) hy' hx' (neg_le_neg hxy)

/-- Same-sign radial comparison for `robbinsPrior m₀` on `betInterval m₀`. -/
theorem robbinsPrior_ge_of_abs_le {m₀ lam t : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hlam : lam ∈ betInterval m₀) (ht : t ∈ betInterval m₀) (ht0 : t ≠ 0)
    (hsign : 0 ≤ lam * t) (habs : |t| ≤ |lam|) : robbinsPrior m₀ lam ≤ robbinsPrior m₀ t := by
  rw [mem_betInterval_iff] at hlam ht
  rcases lt_or_gt_of_ne ht0 with hneg | hpos
  · have hlam_neg : lam < 0 := by
      by_contra h
      rcases eq_or_lt_of_le (not_lt.mp h) with rfl | hp
      · exact ht0 (abs_nonpos_iff.mp (habs.trans_eq abs_zero))
      · linarith [mul_neg_of_pos_of_neg hp hneg]
    rw [abs_of_neg hneg, abs_of_neg hlam_neg] at habs
    exact robbinsPrior_monotoneOn_neg hm0 ⟨hlam.1, hlam_neg⟩ ⟨ht.1, hneg⟩ (by linarith)
  · have hlam_pos : 0 < lam := by
      by_contra h
      rcases eq_or_lt_of_le (not_lt.mp h) with rfl | hn
      · exact ht0 (abs_nonpos_iff.mp (habs.trans_eq abs_zero))
      · linarith [mul_neg_of_neg_of_pos hn hpos]
    rw [abs_of_pos hpos, abs_of_pos hlam_pos] at habs
    exact robbinsPrior_antitoneOn_pos hm1 ⟨hpos, ht.2⟩ ⟨hlam_pos, hlam.2⟩ habs

private lemma hasDerivAt_robbinsAntideriv {m₀ lam : ℝ} (hm1 : m₀ < 1)
    (hlam : lam ∈ Set.Ioc 0 (1 / (1 - m₀))) :
    HasDerivAt (fun x ↦ robbinsConstant / (2 * log (log (6.6 * exp 1 / ((1 - m₀) * x)))))
      (robbinsPrior m₀ lam) lam := by
  have hm1_pos : 0 < 1 - m₀ := sub_pos.mpr hm1
  have hu0 : 0 < (1 - m₀) * lam := mul_pos hm1_pos hlam.1
  have hu1 : (1 - m₀) * lam ≤ 1 :=
    (mul_le_mul_of_nonneg_left hlam.2 hm1_pos.le).trans_eq (mul_one_div_cancel hm1_pos.ne')
  obtain ⟨_, hl1, _⟩ := six_point_six_exp_div_gt hu0 hu1
  let c : ℝ := 6.6 * exp 1 / (1 - m₀)
  have hdu : HasDerivAt (fun x : ℝ ↦ 6.6 * exp 1 / ((1 - m₀) * x)) (c * -(lam ^ 2)⁻¹) lam :=
    ((hasDerivAt_inv hlam.1.ne').const_mul c).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by dsimp only [c]; rw [div_mul_eq_div_div, div_eq_mul_inv])
  have hlog1 : HasDerivAt (fun x ↦ log (6.6 * exp 1 / ((1 - m₀) * x))) (-1 / lam) lam :=
    (hdu.log (div_pos (by positivity) hu0).ne').congr_deriv
      (by dsimp only [c]; field_simp [hm1_pos.ne', hlam.1.ne'])
  refine (((hlog1.log (by linarith)).const_mul 2).inv (by positivity)).const_mul
    robbinsConstant |>.congr_deriv ?_
  rw [robbinsPrior_of_pos hlam.1]; field_simp [hlam.1.ne']

private lemma robbinsPrior_pos_integral_data {m₀ : ℝ} (hm1 : m₀ < 1) :
    IntegrableOn (robbinsPrior m₀) (Set.Ioo 0 (1 / (1 - m₀))) ∧
      ∫ lam in Set.Ioo 0 (1 / (1 - m₀)), robbinsPrior m₀ lam = 1 / 2 := by
  have hm1_pos : 0 < 1 - m₀ := sub_pos.mpr hm1
  let b : ℝ := 1 / (1 - m₀)
  have hb_pos : 0 < b := one_div_pos.mpr hm1_pos
  let a : ℕ → ℝ := fun k ↦ b / (k + 2 : ℝ)
  have hcov : AECover (volume.restrict (Set.Ioo 0 b)) atTop (fun k ↦ Set.Ioc (a k) b) :=
    aecover_Ioo_of_Ioc
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      tendsto_const_nhds
  let F : ℝ → ℝ := fun x ↦ robbinsConstant / (2 * log (log (6.6 * exp 1 / ((1 - m₀) * x))))
  have ha_pos : ∀ k : ℕ, 0 < a k := fun k ↦ div_pos hb_pos (by positivity)
  have ha_lt_b : ∀ k : ℕ, a k < b := fun k ↦ div_lt_self hb_pos (by norm_cast; omega)
  have hsub : ∀ k : ℕ, Set.Icc (a k) b ⊆ Set.Ioc 0 b := fun k _ hx ↦
    ⟨(ha_pos k).trans_le hx.1, hx.2⟩
  have hinter : ∀ k : ℕ, Set.Ioc (a k) b ∩ Set.Ioo 0 b = Set.Ioo (a k) b := fun k ↦ by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo]
    exact ⟨fun ⟨⟨h1, _⟩, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le⟩, (ha_pos k).trans h1, h2⟩⟩
  have hcont : ∀ k : ℕ, ContinuousOn (robbinsPrior m₀) (Set.Icc (a k) b) := fun k ↦ by
    have hlog_pos : ∀ x ∈ Set.Icc (a k) b,
        1 < log (6.6 * exp 1 / ((1 - m₀) * x)) ∧
          0 < log (log (6.6 * exp 1 / ((1 - m₀) * x))) := fun x hx ↦ by
      have hx' := hsub k hx
      have hu1 : (1 - m₀) * x ≤ 1 :=
        (mul_le_mul_of_nonneg_left hx'.2 hm1_pos.le).trans_eq (mul_one_div_cancel hm1_pos.ne')
      exact (six_point_six_exp_div_gt (mul_pos hm1_pos hx'.1) hu1).2
    have hl1 : ContinuousOn (fun x ↦ log (6.6 * exp 1 / ((1 - m₀) * x))) (Set.Icc (a k) b) :=
      ContinuousOn.log (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
        fun x hx ↦ (mul_pos hm1_pos ((ha_pos k).trans_le hx.1)).ne')
        fun x hx ↦ (div_pos (by positivity) (mul_pos hm1_pos ((ha_pos k).trans_le hx.1))).ne'
    refine ((continuousOn_const (c := robbinsConstant)).div
      (((continuousOn_const.mul continuousOn_id).mul hl1).mul
        ((hl1.log fun x hx ↦ by linarith [(hlog_pos x hx).1]).pow 2))
      fun x hx ↦ ?_).congr fun x hx ↦ robbinsPrior_of_pos ((ha_pos k).trans_le hx.1)
    exact (mul_pos (mul_pos (mul_pos (by norm_num) ((ha_pos k).trans_le hx.1))
      (zero_lt_one.trans (hlog_pos x hx).1)) (sq_pos_of_pos (hlog_pos x hx).2)).ne'
  have hfi : ∀ k : ℕ, IntegrableOn (robbinsPrior m₀) (Set.Ioc (a k) b)
      (volume.restrict (Set.Ioo 0 b)) := fun k ↦ by
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioc, hinter k,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ((hcont k).intervalIntegrable_of_Icc (ha_lt_b k).le).1
  have hint_val : ∀ k : ℕ, ∫ x in Set.Ioc (a k) b, robbinsPrior m₀ x
      ∂(volume.restrict (Set.Ioo 0 b)) = 1 / 2 - F (a k) := fun k ↦ by
    rw [Measure.restrict_restrict measurableSet_Ioc, hinter k, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (ha_lt_b k).le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx ↦ hasDerivAt_robbinsAntideriv hm1 (hsub k (Set.uIcc_of_le (ha_lt_b k).le ▸ hx)))
        ((hcont k).intervalIntegrable_of_Icc (ha_lt_b k).le)]
    have hFb : F b = 1 / 2 := by
      simp only [F, b, mul_one_div_cancel hm1_pos.ne', div_one, ← robbinsConstant_def]
      field_simp [robbinsConstant_pos.ne']
    change F b - F (a k) = 1 / 2 - F (a k); rw [hFb]
  have hF_tendsto : Tendsto (fun k ↦ F (a k)) atTop (𝓝 0) := by
    have harg : Tendsto (fun k : ℕ ↦ 6.6 * exp 1 / ((1 - m₀) * a k)) atTop atTop := by
      rw [show (fun k : ℕ ↦ 6.6 * exp 1 / ((1 - m₀) * a k)) =
          fun k : ℕ ↦ 6.6 * exp 1 * (k + 2 : ℝ) from by
        ext k; simp only [a, b]; field_simp [hm1_pos.ne']]
      exact Tendsto.const_mul_atTop (by positivity)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num)
      (tendsto_log_atTop.comp (tendsto_log_atTop.comp harg)))
  have htendsto : Tendsto (fun k ↦ ∫ x in Set.Ioc (a k) b, robbinsPrior m₀ x
      ∂(volume.restrict (Set.Ioo 0 b))) atTop (𝓝 (1 / 2)) := by
    simp_rw [hint_val]; simpa only [sub_zero] using tendsto_const_nhds.sub hF_tendsto
  have hnng : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 b)] robbinsPrior m₀ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (robbinsPrior_pos_of_mem_Ioc hm1 ⟨hx.1, hx.2.le⟩).le
  exact ⟨hcov.integrable_of_integral_tendsto_of_nonneg_ae (1 / 2) hfi hnng htendsto,
    hcov.integral_eq_of_tendsto_of_nonneg_ae (1 / 2) hnng hfi htendsto⟩

/-- Integrability of `robbinsPrior m₀` on `(0, 1 / (1 - m₀))`. -/
theorem robbinsPrior_integrableOn_pos {m₀ : ℝ} (hm1 : m₀ < 1) :
    IntegrableOn (robbinsPrior m₀) (Set.Ioo 0 (1 / (1 - m₀))) :=
  (robbinsPrior_pos_integral_data hm1).1

/-- Exact integral `∫_{0}^{1/(1-m₀)} π(λ) dλ = 1 / 2`. -/
theorem robbinsPrior_integral_pos {m₀ : ℝ} (hm1 : m₀ < 1) :
    ∫ lam in Set.Ioo 0 (1 / (1 - m₀)), robbinsPrior m₀ lam = 1 / 2 :=
  (robbinsPrior_pos_integral_data hm1).2

private lemma neg_preimage_Ioo (m₀ : ℝ) :
    Neg.neg ⁻¹' Set.Ioo (-(1 / m₀)) 0 = Set.Ioo 0 (1 / (1 - (1 - m₀))) := by
  ext x; simp only [Set.mem_preimage, Set.mem_Ioo, sub_sub_cancel]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Integrability of `robbinsPrior m₀` on `(-1 / m₀, 0)`. -/
theorem robbinsPrior_integrableOn_neg {m₀ : ℝ} (hm0 : 0 < m₀) :
    IntegrableOn (robbinsPrior m₀) (Set.Ioo (-(1 / m₀)) 0) := by
  have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding (f := robbinsPrior m₀) (s := Set.Ioo (-(1 / m₀)) 0)
  rw [neg_preimage_Ioo] at hmp
  exact hmp.mp (by simpa [Function.comp_def, robbinsPrior_neg_arg] using
    robbinsPrior_integrableOn_pos (m₀ := 1 - m₀) (by linarith))

/-- Exact integral `∫_{-1/m₀}^{0} π(λ) dλ = 1 / 2`. -/
theorem robbinsPrior_integral_neg {m₀ : ℝ} (hm0 : 0 < m₀) :
    ∫ lam in Set.Ioo (-(1 / m₀)) 0, robbinsPrior m₀ lam = 1 / 2 := by
  have heq := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding (robbinsPrior m₀) (Set.Ioo (-(1 / m₀)) 0)
  rw [neg_preimage_Ioo] at heq; simp_rw [robbinsPrior_neg_arg] at heq
  rw [← heq, robbinsPrior_integral_pos (m₀ := 1 - m₀) (by linarith)]

private lemma robbinsPrior_intervalIntegrable_parts {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    IntervalIntegrable (robbinsPrior m₀) volume (-(1 / m₀)) 0 ∧
      IntervalIntegrable (robbinsPrior m₀) volume 0 (1 / (1 - m₀)) := by
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le
      (neg_nonpos.mpr (one_div_nonneg.mpr hm0.le))).mpr ?_,
    (intervalIntegrable_iff_integrableOn_Ioc_of_le
      (one_div_nonneg.mpr (sub_pos.mpr hm1).le)).mpr ?_⟩
  · simpa only [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] using
      robbinsPrior_integrableOn_neg hm0
  · simpa only [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] using
      robbinsPrior_integrableOn_pos hm1

/-- Integrability of `robbinsPrior m₀` on `betInterval m₀`. -/
theorem robbinsPrior_integrableOn_betInterval {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    IntegrableOn (robbinsPrior m₀) (betInterval m₀) := by
  obtain ⟨h1, h2⟩ := robbinsPrior_intervalIntegrable_parts hm0 hm1
  rw [betInterval_def, integrableOn_Icc_iff_integrableOn_Ioc (ha := by simp)]
  exact (h1.trans h2).1

/-- Total mass `∫_{I_{m₀}} π(λ) dλ = 1`. -/
theorem robbinsPrior_integral_betInterval {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    ∫ lam in betInterval m₀, robbinsPrior m₀ lam = 1 := by
  obtain ⟨h1, h2⟩ := robbinsPrior_intervalIntegrable_parts hm0 hm1
  have hle1 : -(1 / m₀) ≤ (0 : ℝ) := neg_nonpos.mpr (one_div_nonneg.mpr hm0.le)
  have hle2 : (0 : ℝ) ≤ 1 / (1 - m₀) := one_div_nonneg.mpr (sub_pos.mpr hm1).le
  rw [betInterval_def, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (hle1.trans hle2),
    ← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    intervalIntegral.integral_of_le hle1, intervalIntegral.integral_of_le hle2,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
    robbinsPrior_integral_neg hm0, robbinsPrior_integral_pos hm1]
  norm_num

/-- Integrability of `lam ↦ W_n(lam) * π(lam)` over `betInterval m₀`. -/
theorem singleBetWealth_mul_robbinsPrior_integrableOn (X : ℕ → ℝ) {m₀ : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (n : ℕ) :
    IntegrableOn (fun lam ↦ singleBetWealth X m₀ lam n * robbinsPrior m₀ lam)
      (betInterval m₀) := by
  obtain ⟨C, hC⟩ := (isCompact_betInterval m₀).exists_bound_of_continuousOn
    (continuous_singleBetWealth X m₀ n).continuousOn
  exact (robbinsPrior_integrableOn_betInterval hm0 hm1).bdd_mul
    (continuous_singleBetWealth X m₀ n).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Icc hC)

/-- At `n = 0`, `robbinsMixtureWealth X m₀ 0 = 1`. -/
@[simp]
theorem robbinsMixtureWealth_zero (X : ℕ → ℝ) {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    robbinsMixtureWealth X m₀ 0 = 1 := by
  rw [robbinsMixtureWealth_def, mixtureWealth_def]
  simp_rw [singleBetWealth_zero, one_mul]
  exact robbinsPrior_integral_betInterval hm0 hm1

/-- Strict positivity of the modified Robbins mixture wealth `robbinsMixtureWealth`. -/
theorem robbinsMixtureWealth_pos {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) : 0 < robbinsMixtureWealth X m₀ n := by
  rw [robbinsMixtureWealth_def, mixtureWealth_def]
  have hint := singleBetWealth_mul_robbinsPrior_integrableOn X hm0 hm1 n
  have hsub : Set.Ioo 0 (1 / (1 - m₀)) ⊆ betInterval m₀ := Set.Ioo_subset_Icc_self.trans
    (Set.Icc_subset_Icc (neg_nonpos.mpr (one_div_nonneg.mpr hm0.le)) le_rfl)
  have hpos_int : 0 < ∫ lam in Set.Ioo 0 (1 / (1 - m₀)),
      singleBetWealth X m₀ lam n * robbinsPrior m₀ lam := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hmeas_pos : 0 < volume (Set.Ioo (0 : ℝ) (1 / (1 - m₀))) := by
        rw [volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (one_div_pos.mpr (sub_pos.mpr hm1)))
      have hsup : Set.Ioo 0 (1 / (1 - m₀)) ⊆
          Function.support (fun lam ↦ singleBetWealth X m₀ lam n * robbinsPrior m₀ lam) :=
        fun lam hlam ↦ (mul_pos (singleBetWealth_pos_of_interior hm0 hm1 hX
          ⟨(neg_lt_zero.mpr (one_div_pos.mpr hm0)).trans hlam.1, hlam.2⟩)
          (robbinsPrior_pos_of_mem_Ioc hm1 ⟨hlam.1, hlam.2.le⟩)).ne'
      exact hmeas_pos.trans_le (measure_mono (Set.subset_inter hsup subset_rfl))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with lam hlam
      exact mul_nonneg (singleBetWealth_nonneg hm0 hm1 hX (hsub hlam))
        (robbinsPrior_nonneg hm0 hm1 (hsub hlam))
    · exact hint.mono_set hsub
  refine hpos_int.trans_le (setIntegral_mono_set hint ?_ hsub.eventuallySubset)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with lam hlam
  exact mul_nonneg (singleBetWealth_nonneg hm0 hm1 hX hlam) (robbinsPrior_nonneg hm0 hm1 hlam)

/-- When `V_n = 0`, every `X_i = m₀` for `i < n` and `robbinsMixtureWealth X m₀ n = 1`. -/
theorem robbinsMixtureWealth_eq_one_of_intrinsicVariance_zero {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hV : intrinsicVariance X m₀ n = 0) :
    robbinsMixtureWealth X m₀ n = 1 := by
  have hsum : ∀ i ∈ range n, X i - m₀ = 0 := fun i hi ↦ sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (X j - m₀)).mp
      (intrinsicVariance_def X m₀ n ▸ hV) i hi)
  have hw : ∀ lam : ℝ, singleBetWealth X m₀ lam n = 1 := fun lam ↦ by
    rw [singleBetWealth_def]; exact prod_eq_one fun i hi ↦ by rw [hsum i hi, mul_zero, sub_zero]
  rw [robbinsMixtureWealth_def, mixtureWealth_def]
  simp_rw [hw, one_mul]; exact robbinsPrior_integral_betInterval hm0 hm1

/-- When `V_n = 0`, `optimalWealth X m₀ n = 1` and `regret (robbinsMixtureWealth X m₀) = 0`. -/
theorem robbinsMixture_regret_of_intrinsicVariance_zero {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hV : intrinsicVariance X m₀ n = 0) :
    regret (robbinsMixtureWealth X m₀) X m₀ n = 0 := by
  have hsum : ∀ i ∈ range n, X i - m₀ = 0 := fun i hi ↦ sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (X j - m₀)).mp
      (intrinsicVariance_def X m₀ n ▸ hV) i hi)
  have hopt : optimalWealth X m₀ n = 1 := by
    refine le_antisymm ?_ (one_le_optimalWealth hm0 hm1 n)
    rw [← singleBetWealth_optimalBet_eq hm0 hm1 n, singleBetWealth_def]
    exact (prod_eq_one fun i hi ↦ by rw [hsum i hi, mul_zero, sub_zero]).le
  rw [regret_def, hopt, robbinsMixtureWealth_eq_one_of_intrinsicVariance_zero hm0 hm1 hV,
    log_one, sub_self]

/-! ### General regret bounds and log-wealth calculus helpers -/

/-- Lower bound on `robbinsMixtureWealth` from a uniform lower bound on an open subinterval. -/
theorem mixtureWealth_ge_len_mul {X : ℕ → ℝ} {m₀ a b c : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1)
    (hab : a ≤ b) (hsub : Set.Ioo a b ⊆ betInterval m₀)
    (hlb : ∀ t ∈ Set.Ioo a b, c ≤ singleBetWealth X m₀ t n * robbinsPrior m₀ t) :
    (b - a) * c ≤ robbinsMixtureWealth X m₀ n := by
  have hint := singleBetWealth_mul_robbinsPrior_integrableOn X hm0 hm1 n
  have hvol : ∫ _t in Set.Ioo a b, c = (b - a) * c := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  rw [robbinsMixtureWealth_def, mixtureWealth_def]
  calc (b - a) * c = ∫ _t in Set.Ioo a b, c := hvol.symm
    _ ≤ ∫ t in Set.Ioo a b, singleBetWealth X m₀ t n * robbinsPrior m₀ t :=
        setIntegral_mono_on
          (integrableOn_const (by rw [volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
          (hint.mono_set hsub) measurableSet_Ioo hlb
    _ ≤ ∫ t in betInterval m₀, singleBetWealth X m₀ t n * robbinsPrior m₀ t :=
        setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦
          mul_nonneg (singleBetWealth_nonneg hm0 hm1 hX ht) (robbinsPrior_nonneg hm0 hm1 ht))
          hsub.eventuallySubset

private lemma singleBetWealth_convex_comb_ge {X : ℕ → ℝ} {m₀ lam a : ℝ} {n : ℕ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hpos : ∀ i < n, 0 < 1 - lam * (X i - m₀)) :
    exp (a * log (singleBetWealth X m₀ lam n)) ≤ singleBetWealth X m₀ (a * lam) n := by
  have hfac : ∀ i < n, 0 < 1 - (a * lam) * (X i - m₀) := fun i hi ↦ by
    rw [show 1 - (a * lam) * (X i - m₀) = (1 - a) * 1 + a * (1 - lam * (X i - m₀)) by ring]
    rcases eq_or_lt_of_le ha0 with rfl | ha_pos
    · norm_num
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ha1) zero_le_one)
        (mul_pos ha_pos (hpos i hi))
  have hw_pos : 0 < singleBetWealth X m₀ (a * lam) n := by
    rw [singleBetWealth_def]; exact prod_pos fun i hi ↦ hfac i (mem_range.mp hi)
  rw [← log_le_log_iff (exp_pos _) hw_pos, log_exp,
    log_singleBetWealth_eq_sum hpos, log_singleBetWealth_eq_sum hfac, mul_sum]
  refine sum_le_sum fun i hi ↦ ?_
  rw [show 1 - (a * lam) * (X i - m₀) = (1 - a) • (1 : ℝ) + a • (1 - lam * (X i - m₀)) by
    simp only [smul_eq_mul]; ring]
  simpa only [log_one, smul_eq_mul, mul_zero, zero_add] using
    _root_.strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr zero_lt_one)
      (Set.mem_Ioi.mpr (hpos i (mem_range.mp hi))) (sub_nonneg.mpr ha1) ha0 (sub_add_cancel 1 a)

private lemma integral_exp_mul_ge_sqrt {w : ℝ} (hw : 1 ≤ w) :
    sqrt w ≤ ∫ a in (0 : ℝ)..1, exp (a * log w) := by
  rcases eq_or_lt_of_le hw with rfl | hw_gt
  · simp
  · have hlog : 0 < log w := log_pos hw_gt
    have hderiv : ∀ a ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ exp (t * log w) / log w) (exp (a * log w)) a := fun a _ ↦
      (((hasDerivAt_id' a).mul_const (log w)).exp.div_const (log w)).congr_deriv
        (by field_simp [hlog.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_id.mul continuous_const).rexp.intervalIntegrable 0 1)]
    simp only [one_mul, exp_log (zero_lt_one.trans hw_gt), zero_mul, exp_zero, ← sub_div]
    exact sqrt_le_sub_one_div_log hw_gt

/-- General half-log-wealth regret upper bound `R_n ≤ (1 / 2) ln W^*_n - ln (π(λ^*_n) |λ^*_n|)`
when `λ^*_n ≠ 0`. -/
theorem robbinsMixture_regret_le_half_log_optimal {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1)
    (hlam : optimalBet X m₀ n ≠ 0) :
    regret (robbinsMixtureWealth X m₀) X m₀ n ≤
      (1 / 2) * log (optimalWealth X m₀ n) -
        log (robbinsPrior m₀ (optimalBet X m₀ n) * |optimalBet X m₀ n|) := by
  set lam := optimalBet X m₀ n
  have hmem : lam ∈ betInterval m₀ := optimalBet_mem hm0 hm1 n
  have hpi_pos : 0 < robbinsPrior m₀ lam := robbinsPrior_pos_of_ne_zero hm0 hm1 hmem hlam
  have hint := singleBetWealth_mul_robbinsPrior_integrableOn X hm0 hm1 n
  have hunit_ge : sqrt (optimalWealth X m₀ n) ≤
      ∫ a in (0 : ℝ)..1, singleBetWealth X m₀ (a * lam) n := by
    refine (integral_exp_mul_ge_sqrt (one_le_optimalWealth hm0 hm1 n)).trans ?_
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuous_id.mul continuous_const).rexp.intervalIntegrable 0 1)
      (((continuous_singleBetWealth X m₀ n).comp
        (continuous_id.mul continuous_const)).intervalIntegrable 0 1) fun a ha ↦ ?_
    rw [← singleBetWealth_optimalBet_eq hm0 hm1 n]
    exact singleBetWealth_convex_comb_ge ha.1 ha.2
      fun i hi ↦ one_sub_optimalBet_mul_pos hm0 hm1 hX hi
  have hI_sub : Set.Ioo (min 0 lam) (max 0 lam) ⊆ betInterval m₀ := fun x hx ↦
    ⟨(le_min (neg_nonpos.mpr (one_div_nonneg.mpr hm0.le))
        (mem_betInterval_iff.mp hmem).1).trans hx.1.le,
      hx.2.le.trans (max_le (one_div_nonneg.mpr (sub_pos.mpr hm1).le)
        (mem_betInterval_iff.mp hmem).2)⟩
  have hpi_ge_on : ∀ x ∈ Set.Ioo (min 0 lam) (max 0 lam),
      robbinsPrior m₀ lam ≤ robbinsPrior m₀ x := fun x hx ↦ by
    refine robbinsPrior_ge_of_abs_le hm0 hm1 hmem (hI_sub hx) ?_ ?_ ?_
    · intro hx0; rw [hx0] at hx
      rcases lt_or_gt_of_ne hlam with hneg | hpos
      · rw [max_eq_left hneg.le] at hx; exact lt_irrefl 0 hx.2
      · rw [min_eq_left hpos.le] at hx; exact lt_irrefl 0 hx.1
    · rcases lt_or_gt_of_ne hlam with hneg | hpos
      · rw [max_eq_left hneg.le] at hx; nlinarith [hx.2]
      · rw [min_eq_left hpos.le] at hx; nlinarith [hx.1]
    · rcases lt_or_gt_of_ne hlam with hneg | hpos
      · rw [min_eq_right hneg.le, max_eq_left hneg.le] at hx
        rw [abs_of_neg hx.2, abs_of_neg hneg]; linarith [hx.1]
      · rw [min_eq_left hpos.le, max_eq_right hpos.le] at hx
        rw [abs_of_pos hx.1, abs_of_pos hpos]; linarith [hx.2]
  have hge1 : robbinsPrior m₀ lam * ∫ x in (min 0 lam)..(max 0 lam), singleBetWealth X m₀ x n ≤
      robbinsMixtureWealth X m₀ n := by
    rw [robbinsMixtureWealth_def, mixtureWealth_def, intervalIntegral.integral_of_le min_le_max,
      integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    refine (setIntegral_mono_on
      ((continuous_const.mul (continuous_singleBetWealth X m₀ n)).integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self)
      (hint.mono_set hI_sub) measurableSet_Ioo fun x hx ↦ by
        simp only [Pi.mul_apply]; rw [mul_comm (robbinsPrior m₀ lam)]
        exact mul_le_mul_of_nonneg_left (hpi_ge_on x hx)
          (singleBetWealth_nonneg hm0 hm1 hX (hI_sub hx))).trans
      (setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦
        mul_nonneg (singleBetWealth_nonneg hm0 hm1 hX hx) (robbinsPrior_nonneg hm0 hm1 hx))
        hI_sub.eventuallySubset)
  have hchg : ∫ x in (min 0 lam)..(max 0 lam), singleBetWealth X m₀ x n =
      |lam| * ∫ a in (0 : ℝ)..1, singleBetWealth X m₀ (a * lam) n := by
    have heq := intervalIntegral.smul_integral_comp_mul_right
      (fun x ↦ singleBetWealth X m₀ x n) lam (a := 0) (b := 1)
    simp only [zero_mul, one_mul, smul_eq_mul] at heq
    rcases lt_or_gt_of_ne hlam with hneg | hpos
    · rw [min_eq_right hneg.le, max_eq_left hneg.le, abs_of_neg hneg,
        intervalIntegral.integral_symm]; nlinarith
    · rw [min_eq_left hpos.le, max_eq_right hpos.le, abs_of_pos hpos]; linarith
  have hW_lb : robbinsPrior m₀ lam * |lam| * sqrt (optimalWealth X m₀ n) ≤
      robbinsMixtureWealth X m₀ n := by
    calc robbinsPrior m₀ lam * |lam| * sqrt (optimalWealth X m₀ n)
        ≤ robbinsPrior m₀ lam * |lam| * ∫ a in (0 : ℝ)..1, singleBetWealth X m₀ (a * lam) n :=
          mul_le_mul_of_nonneg_left hunit_ge (mul_nonneg hpi_pos.le (abs_nonneg lam))
      _ = robbinsPrior m₀ lam * ∫ x in (min 0 lam)..(max 0 lam), singleBetWealth X m₀ x n := by
          rw [mul_assoc, ← hchg]
      _ ≤ robbinsMixtureWealth X m₀ n := hge1
  have hpi_abs : 0 < robbinsPrior m₀ lam * |lam| := mul_pos hpi_pos (abs_pos.mpr hlam)
  have hsq : 0 < sqrt (optimalWealth X m₀ n) := sqrt_pos.mpr (optimalWealth_pos hm0 hm1 n)
  have hlog_le := log_le_log (mul_pos hpi_abs hsq) hW_lb
  rw [log_mul hpi_abs.ne' hsq.ne', log_sqrt (optimalWealth_pos hm0 hm1 n).le] at hlog_le
  rw [regret_def]; linarith

/-- Sum-of-logarithms representation `f_n(λ) = ∑_{i < n} ln (1 - λ (X_i - m₀))`. -/
@[expose]
noncomputable def logSingleBetWealth (X : ℕ → ℝ) (m₀ lam : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, log (1 - lam * (X i - m₀))

/-- Definitional unfolding of `logSingleBetWealth`. -/
theorem logSingleBetWealth_def (X : ℕ → ℝ) (m₀ lam : ℝ) (n : ℕ) :
    logSingleBetWealth X m₀ lam n = ∑ i ∈ range n, log (1 - lam * (X i - m₀)) := by rfl

/-- First derivative `f'_n(λ) = -∑_{i < n} (X_i - m₀) / (1 - λ (X_i - m₀))`. -/
@[expose]
noncomputable def logSingleBetWealthDeriv (X : ℕ → ℝ) (m₀ lam : ℝ) (n : ℕ) : ℝ :=
  -∑ i ∈ range n, (X i - m₀) / (1 - lam * (X i - m₀))

/-- Definitional unfolding of `logSingleBetWealthDeriv`. -/
theorem logSingleBetWealthDeriv_def (X : ℕ → ℝ) (m₀ lam : ℝ) (n : ℕ) :
    logSingleBetWealthDeriv X m₀ lam n =
      -∑ i ∈ range n, (X i - m₀) / (1 - lam * (X i - m₀)) := by rfl

/-- Second derivative `f''_n(λ) = -∑_{i < n} (X_i - m₀)^2 / (1 - λ (X_i - m₀))^2`. -/
@[expose]
noncomputable def logSingleBetWealthDeriv2 (X : ℕ → ℝ) (m₀ lam : ℝ) (n : ℕ) : ℝ :=
  -∑ i ∈ range n, (X i - m₀) ^ 2 / (1 - lam * (X i - m₀)) ^ 2

/-- Definitional unfolding of `logSingleBetWealthDeriv2`. -/
theorem logSingleBetWealthDeriv2_def (X : ℕ → ℝ) (m₀ lam : ℝ) (n : ℕ) :
    logSingleBetWealthDeriv2 X m₀ lam n =
      -∑ i ∈ range n, (X i - m₀) ^ 2 / (1 - lam * (X i - m₀)) ^ 2 := by rfl

/-- Continuity of `logSingleBetWealthDeriv` on any set where all factors stay positive. -/
theorem continuousOn_logSingleBetWealthDeriv {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ} {s : Set ℝ}
    (hs : ∀ t ∈ s, ∀ i < n, 0 < 1 - t * (X i - m₀)) :
    ContinuousOn (fun t ↦ logSingleBetWealthDeriv X m₀ t n) s :=
  (continuousOn_finsetSum (range n) fun i hi ↦
    continuousOn_const.div (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
      fun t ht ↦ (hs t ht i (mem_range.mp hi)).ne').neg

/-- Derivative of `logSingleBetWealth` with respect to the betting fraction `lam`. -/
theorem hasDerivAt_logSingleBetWealth {X : ℕ → ℝ} {m₀ lam : ℝ} {n : ℕ}
    (hpos : ∀ i < n, 0 < 1 - lam * (X i - m₀)) :
    HasDerivAt (fun t ↦ logSingleBetWealth X m₀ t n)
      (logSingleBetWealthDeriv X m₀ lam n) lam := by
  refine (HasDerivAt.fun_sum fun i hi ↦
    ((((hasDerivAt_id' lam).mul_const (X i - m₀)).const_sub 1).log
      (hpos i (mem_range.mp hi)).ne').congr_deriv
      (show -(1 * (X i - m₀)) * (1 - lam * (X i - m₀))⁻¹ =
        -((X i - m₀) / (1 - lam * (X i - m₀))) by rw [div_eq_mul_inv]; ring)).congr_deriv ?_
  simp only [logSingleBetWealthDeriv_def, ← sum_neg_distrib]

/-- Derivative of `logSingleBetWealthDeriv` with respect to the betting fraction `lam`. -/
theorem hasDerivAt_logSingleBetWealthDeriv {X : ℕ → ℝ} {m₀ lam : ℝ} {n : ℕ}
    (hpos : ∀ i < n, 0 < 1 - lam * (X i - m₀)) :
    HasDerivAt (fun t ↦ logSingleBetWealthDeriv X m₀ t n)
      (logSingleBetWealthDeriv2 X m₀ lam n) lam := by
  have hd : ∀ i ∈ range n, HasDerivAt (fun t ↦ (X i - m₀) / (1 - t * (X i - m₀)))
      ((X i - m₀) ^ 2 / (1 - lam * (X i - m₀)) ^ 2) lam := fun i hi ↦ by
    have h1 := (hpos i (mem_range.mp hi)).ne'
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t * (X i - m₀)) (-(X i - m₀)) lam := by
      simpa using ((hasDerivAt_id' lam).mul_const (X i - m₀)).const_sub 1
    exact ((hlin.inv h1).const_mul (X i - m₀)).congr_deriv (by field_simp [h1])
  simpa [logSingleBetWealthDeriv_def, logSingleBetWealthDeriv2_def, neg_one_mul] using
    (HasDerivAt.fun_sum hd).const_mul (-1)

/-- First-order optimality condition `f'_n(λ^*_n) = 0` when `λ^*_n ∈ I^\circ_{m₀}`. -/
theorem logSingleBetWealthDeriv_optimalBet_eq_zero {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1)
    (hint : optimalBet X m₀ n ∈ betIntervalInterior m₀) :
    logSingleBetWealthDeriv X m₀ (optimalBet X m₀ n) n = 0 := by
  set lam := optimalBet X m₀ n
  have hpos : ∀ i < n, 0 < 1 - lam * (X i - m₀) :=
    fun i hi ↦ one_sub_mul_pos_of_interior hm0 hm1 hint (hX i hi)
  have hmax : IsLocalMax (fun t ↦ logSingleBetWealth X m₀ t n) lam := by
    refine Eventually.mono (isOpen_Ioo.mem_nhds hint) fun t ht ↦ ?_
    have ht_pos : ∀ i < n, 0 < 1 - t * (X i - m₀) :=
      fun i hi ↦ one_sub_mul_pos_of_interior hm0 hm1 ht (hX i hi)
    dsimp only
    rw [logSingleBetWealth_def, logSingleBetWealth_def, ← log_singleBetWealth_eq_sum ht_pos,
      ← log_singleBetWealth_eq_sum hpos]
    exact log_le_log (singleBetWealth_pos_of_interior hm0 hm1 hX ht)
      (isMaxOn_optimalBet hm0 hm1 n (betIntervalInterior_subset_betInterval m₀ ht))
  exact hmax.hasDerivAt_eq_zero (hasDerivAt_logSingleBetWealth hpos)

/-- Per-round factor bounds `1 - α_n |λ| ≤ 1 - t (x - m₀) ≤ 1 + β_n |λ|` for `t` between `0`
and `λ`. -/
theorem one_sub_mul_bounds_between {m₀ lam t x : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (min 0 lam) (max 0 lam)) :
    1 - alphaSide m₀ lam * |lam| ≤ 1 - t * (x - m₀) ∧
      1 - t * (x - m₀) ≤ 1 + betaSide m₀ lam * |lam| := by
  rcases le_total 0 lam with hlam0 | hlam0
  · rw [min_eq_left hlam0, max_eq_right hlam0] at ht
    rw [abs_of_nonneg hlam0, alphaSide_of_nonneg hlam0, betaSide_of_nonneg hlam0]
    rcases le_total 0 (x - m₀) with hxm | hxm
    · exact ⟨by nlinarith [ht.2, hx.2], by nlinarith [ht.1, hm0.le, mul_nonneg ht.1 hxm]⟩
    · exact ⟨by nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.1 hxm, sub_pos.mpr hm1],
        by nlinarith [ht.2, hx.1]⟩
  · rcases eq_or_lt_of_le hlam0 with rfl | hlam_neg
    · simp only [min_self, max_self, Set.mem_Icc] at ht; rw [le_antisymm ht.2 ht.1]; simp
    · rw [min_eq_right hlam0, max_eq_left hlam0] at ht
      rw [abs_of_neg hlam_neg, alphaSide_of_neg hlam_neg, betaSide_of_neg hlam_neg]
      rcases le_total (x - m₀) 0 with hxm | hxm
      · exact ⟨by nlinarith [ht.1, hx.1],
          by nlinarith [mul_nonneg_of_nonpos_of_nonpos ht.2 hxm, sub_pos.mpr hm1]⟩
      · exact ⟨by nlinarith [mul_nonpos_of_nonpos_of_nonneg ht.2 hxm, hm0.le],
          by nlinarith [ht.1, hx.2]⟩

private lemma logSingleBetWealth_rem_of_lt {X : ℕ → ℝ} {m₀ a b lam t : ℝ} {n : ℕ}
    (ht_pos : ∀ u ∈ Set.Icc a b, ∀ i < n, 0 < 1 - u * (X i - m₀))
    (hlam_mem : lam ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) (htl : t < lam)
    (hderiv0 : logSingleBetWealthDeriv X m₀ lam n = 0) :
    ∃ d ∈ Set.Icc a b, logSingleBetWealth X m₀ lam n - logSingleBetWealth X m₀ t n =
      (t - lam) ^ 2 / 2 * (-logSingleBetWealthDeriv2 X m₀ d n) := by
  let f : ℝ → ℝ := fun u ↦ logSingleBetWealth X m₀ u n
  let f' : ℝ → ℝ := fun u ↦ logSingleBetWealthDeriv X m₀ u n
  let f'' : ℝ → ℝ := fun u ↦ logSingleBetWealthDeriv2 X m₀ u n
  let g : ℝ → ℝ := fun u ↦ (u - lam) ^ 2 / 2
  have hgd : ∀ u : ℝ, HasDerivAt g (u - lam) u := fun u ↦ by
    simpa [pow_one] using (((hasDerivAt_id' u).sub_const lam).pow 2).div_const 2
  have hgc : ContinuousOn g Set.univ :=
    ((continuousOn_id.sub continuousOn_const).pow 2).div_const 2
  obtain ⟨c, hc, hcm⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' htl
    (continuousOn_of_forall_continuousAt fun u hu ↦
      (hasDerivAt_logSingleBetWealth
        (ht_pos u ⟨ht.1.trans hu.1, hu.2.trans hlam_mem.2⟩)).continuousAt)
    (fun u hu ↦ hasDerivAt_logSingleBetWealth
      (ht_pos u ⟨ht.1.trans hu.1.le, hu.2.le.trans hlam_mem.2⟩))
    g (fun u ↦ u - lam) (hgc.mono (Set.subset_univ _)) (fun u _ ↦ hgd u)
  obtain ⟨d, hd, hdm⟩ := exists_hasDerivAt_eq_slope f' f'' hc.2
    ((continuousOn_logSingleBetWealthDeriv ht_pos).mono
      fun u hu ↦ ⟨(ht.1.trans hc.1.le).trans hu.1, hu.2.trans hlam_mem.2⟩)
    fun u hu ↦ hasDerivAt_logSingleBetWealthDeriv
      (ht_pos u ⟨(ht.1.trans hc.1.le).trans hu.1.le, hu.2.le.trans hlam_mem.2⟩)
  refine ⟨d, ⟨(ht.1.trans hc.1.le).trans hd.1.le, hd.2.le.trans hlam_mem.2⟩, ?_⟩
  have hfc_eq : f' c = (c - lam) * f'' d := by
    rw [hdm, show f' lam = 0 from hderiv0]; field_simp [(sub_pos.mpr hc.2).ne']; ring
  have hcm' : -((t - lam) ^ 2 / 2) * ((c - lam) * f'' d) = (f lam - f t) * (c - lam) := by
    simpa [g, hfc_eq] using hcm
  exact mul_right_cancel₀ (sub_ne_zero.mpr hc.2.ne) (by linarith)

private lemma logSingleBetWealth_second_order_rem {X : ℕ → ℝ} {m₀ a b lam t : ℝ} {n : ℕ}
    (ht_pos : ∀ u ∈ Set.Icc a b, ∀ i < n, 0 < 1 - u * (X i - m₀))
    (hlam_mem : lam ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b)
    (hderiv0 : logSingleBetWealthDeriv X m₀ lam n = 0) :
    ∃ d ∈ Set.Icc a b, logSingleBetWealth X m₀ lam n - logSingleBetWealth X m₀ t n =
      (t - lam) ^ 2 / 2 * (-logSingleBetWealthDeriv2 X m₀ d n) := by
  rcases lt_trichotomy t lam with htl | hteq | hlt
  · exact logSingleBetWealth_rem_of_lt ht_pos hlam_mem ht htl hderiv0
  · rw [hteq]; exact ⟨lam, hlam_mem, by simp⟩
  · have hflip_pos : ∀ u ∈ Set.Icc (-b) (-a), ∀ i < n, 0 < 1 - u * ((1 - X i) - (1 - m₀)) :=
      fun u hu i hi ↦ by
        convert ht_pos (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ i hi using 1; ring
    have hflip_d0 : logSingleBetWealthDeriv (fun i ↦ 1 - X i) (1 - m₀) (-lam) n = 0 := by
      rw [show logSingleBetWealthDeriv (fun i ↦ 1 - X i) (1 - m₀) (-lam) n =
          -logSingleBetWealthDeriv X m₀ lam n from by
        simp only [logSingleBetWealthDeriv_def, neg_neg]; rw [← sum_neg_distrib]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [show (1 - X i) - (1 - m₀) = -(X i - m₀) by ring,
          show 1 - -lam * -(X i - m₀) = 1 - lam * (X i - m₀) by ring, neg_div, neg_neg],
        hderiv0, neg_zero]
    obtain ⟨d', hd', hrem'⟩ := logSingleBetWealth_rem_of_lt hflip_pos
      ⟨neg_le_neg hlam_mem.2, neg_le_neg hlam_mem.1⟩ ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩
      (neg_lt_neg hlt) hflip_d0
    refine ⟨-d', ⟨by linarith [hd'.2], by linarith [hd'.1]⟩, ?_⟩
    have hw_eq : ∀ u : ℝ,
        logSingleBetWealth (fun i ↦ 1 - X i) (1 - m₀) (-u) n = logSingleBetWealth X m₀ u n :=
      fun u ↦ sum_congr rfl fun i _ ↦ by
        congr 1; rw [show (1 - X i) - (1 - m₀) = -(X i - m₀) by ring]; ring
    have hd2_eq : logSingleBetWealthDeriv2 (fun i ↦ 1 - X i) (1 - m₀) d' n =
        logSingleBetWealthDeriv2 X m₀ (-d') n := by
      simp only [logSingleBetWealthDeriv2_def]; congr 1; refine sum_congr rfl fun i _ ↦ ?_
      rw [show ((1 - X i) - (1 - m₀)) ^ 2 = (X i - m₀) ^ 2 by ring,
        show (1 - d' * ((1 - X i) - (1 - m₀))) ^ 2 = (1 - -d' * (X i - m₀)) ^ 2 by ring]
    rw [← hw_eq lam, ← hw_eq t, hrem', hd2_eq]; ring

private lemma local_quad_interval_exists {m₀ lam rho : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hmem : lam ∈ betInterval m₀) (hne : lam ≠ 0) (hrho : 0 < rho) :
    ∃ a b : ℝ, b - a = min rho |lam| ∧ Set.Icc a b ⊆ Set.Icc (min 0 lam) (max 0 lam) ∧
      lam ∈ Set.Icc a b ∧ (∀ t ∈ Set.Icc a b, |t - lam| ≤ rho) ∧
      ∀ t ∈ Set.Ioo a b, robbinsPrior m₀ lam ≤ robbinsPrior m₀ t := by
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine ⟨lam, min 0 (lam + rho), ?_, fun t ht ↦ ?_,
      ⟨le_rfl, le_min hneg.le (by linarith)⟩, fun t ht ↦ abs_le.mpr
        ⟨by linarith [ht.1], by linarith [ht.2, min_le_right 0 (lam + rho)]⟩,
      fun t ht ↦ robbinsPrior_monotoneOn_neg hm0 ⟨(mem_betInterval_iff.mp hmem).1, hneg⟩
        ⟨(mem_betInterval_iff.mp hmem).1.trans ht.1.le, ht.2.trans_le (min_le_left _ _)⟩
        ht.1.le⟩
    · rw [abs_of_neg hneg]; by_cases h : lam + rho ≤ 0
      · rw [min_eq_right h, min_eq_left (by linarith)]; ring
      · rw [min_eq_left (by linarith), min_eq_right (by linarith)]; ring
    · rw [min_eq_right hneg.le, max_eq_left hneg.le]; exact ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  · refine ⟨max 0 (lam - rho), lam, ?_, fun t ht ↦ ?_,
      ⟨max_le hpos.le (by linarith), le_rfl⟩, fun t ht ↦ abs_le.mpr
        ⟨by linarith [ht.1, le_max_right 0 (lam - rho)], by linarith [ht.2]⟩,
      fun t ht ↦ robbinsPrior_antitoneOn_pos hm1
        ⟨(le_max_left 0 (lam - rho)).trans_lt ht.1, ht.2.le.trans (mem_betInterval_iff.mp hmem).2⟩
        ⟨hpos, (mem_betInterval_iff.mp hmem).2⟩ ht.2.le⟩
    · rw [abs_of_pos hpos]; by_cases h : 0 ≤ lam - rho
      · rw [max_eq_right h, min_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), min_eq_right (by linarith)]; ring
    · rw [min_eq_left hpos.le, max_eq_right hpos.le]; exact ⟨(le_max_left _ _).trans ht.1, ht.2⟩

/-- Local second-order regret upper bound around a nonzero interior optimal bet
`λ^*_n ∈ I^\circ_{m₀}` for any radius `rho > 0`. -/
theorem robbinsMixture_regret_le_local_quad {X : ℕ → ℝ} {m₀ rho : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1)
    (hint : optimalBet X m₀ n ∈ betIntervalInterior m₀) (hne : optimalBet X m₀ n ≠ 0)
    (hrho : 0 < rho) :
    regret (robbinsMixtureWealth X m₀) X m₀ n ≤
      rho ^ 2 * intrinsicVariance X m₀ n /
        (2 * (1 - alphaSide m₀ (optimalBet X m₀ n) * |optimalBet X m₀ n|) ^ 2) -
        log (min rho |optimalBet X m₀ n| * robbinsPrior m₀ (optimalBet X m₀ n)) := by
  set lam := optimalBet X m₀ n
  set αs := alphaSide m₀ lam
  have hden_pos : 0 < 1 - αs * |lam| := by
    simpa [mul_comm] using sub_pos.mpr (abs_mul_alphaSide_lt_one_of_mem_interior hm0 hm1 hint)
  have hmem : lam ∈ betInterval m₀ := betIntervalInterior_subset_betInterval m₀ hint
  have hderiv0 := logSingleBetWealthDeriv_optimalBet_eq_zero hm0 hm1 hX hint
  set M : ℝ := intrinsicVariance X m₀ n / (1 - αs * |lam|) ^ 2
  obtain ⟨a, b, hab_len, hI_sub_bet0, hlam_mem, hdist, hpi_lb⟩ :=
    local_quad_interval_exists hm0 hm1 hmem hne hrho
  have hab_lt : a < b := by linarith [lt_min hrho (abs_pos.mpr hne)]
  have hI_sub_int : Set.Icc a b ⊆ betIntervalInterior m₀ := fun t ht ↦ by
    have h0 := hI_sub_bet0 ht
    rw [mem_betIntervalInterior_iff] at hint ⊢
    rcases le_total 0 lam with h0l | hl0
    · rw [min_eq_left h0l, max_eq_right h0l] at h0
      exact ⟨(neg_lt_zero.mpr (one_div_pos.mpr hm0)).trans_le h0.1, h0.2.trans_lt hint.2⟩
    · rw [min_eq_right hl0, max_eq_left hl0] at h0
      exact ⟨hint.1.trans_le h0.1, h0.2.trans_lt (one_div_pos.mpr (sub_pos.mpr hm1))⟩
  have ht_pos : ∀ t ∈ Set.Icc a b, ∀ i < n, 0 < 1 - t * (X i - m₀) :=
    fun t ht i hi ↦ one_sub_mul_pos_of_interior hm0 hm1 (hI_sub_int ht) (hX i hi)
  have hf_lb : ∀ t ∈ Set.Icc a b,
      logSingleBetWealth X m₀ lam n - rho ^ 2 * M / 2 ≤ logSingleBetWealth X m₀ t n :=
    fun t ht ↦ by
      obtain ⟨d, hd, hrem⟩ := logSingleBetWealth_second_order_rem ht_pos hlam_mem ht hderiv0
      have hd_le : -logSingleBetWealthDeriv2 X m₀ d n ≤ M := by
        rw [show M = ∑ i ∈ range n, (X i - m₀) ^ 2 / (1 - αs * |lam|) ^ 2 by
          dsimp only [M]; rw [intrinsicVariance_def, sum_div]]
        simp only [logSingleBetWealthDeriv2_def, neg_neg]
        refine sum_le_sum fun i hi ↦ div_le_div_of_nonneg_left (sq_nonneg _)
          (sq_pos_of_pos hden_pos) (sq_le_sq'
            (by have := ht_pos d hd i (mem_range.mp hi); linarith)
            (one_sub_mul_bounds_between hm0 hm1 (hX i (mem_range.mp hi))
              (hI_sub_bet0 hd)).1)
      have hsq : (t - lam) ^ 2 ≤ rho ^ 2 := by
        rw [← sq_abs (t - lam)]; nlinarith [abs_nonneg (t - lam), hdist t ht]
      have hneg_nn : 0 ≤ -logSingleBetWealthDeriv2 X m₀ d n := by
        simp only [logSingleBetWealthDeriv2_def, neg_neg]; exact sum_nonneg fun _ _ ↦ by positivity
      linarith [mul_le_mul hsq hd_le hneg_nn (sq_nonneg rho)]
  have hW_pos : 0 < optimalWealth X m₀ n := optimalWealth_pos hm0 hm1 n
  have hW_eq_exp : optimalWealth X m₀ n = exp (logSingleBetWealth X m₀ lam n) := by
    rw [← singleBetWealth_optimalBet_eq hm0 hm1 n,
      ← exp_log (singleBetWealth_pos_of_interior hm0 hm1 hX hint),
      log_singleBetWealth_eq_sum
        (fun i hi ↦ one_sub_mul_pos_of_interior hm0 hm1 hint (hX i hi)),
      logSingleBetWealth_def]
  have hI_sub_bet : Set.Ioo a b ⊆ betInterval m₀ :=
    Set.Ioo_subset_Icc_self.trans (hI_sub_int.trans (betIntervalInterior_subset_betInterval m₀))
  have hW_mix_lb : min rho |lam| * robbinsPrior m₀ lam * optimalWealth X m₀ n *
      exp (-(rho ^ 2 * M / 2)) ≤ robbinsMixtureWealth X m₀ n := by
    have hmul := mixtureWealth_ge_len_mul hm0 hm1 hX hab_lt.le hI_sub_bet fun t ht ↦ by
      have ht_cc := Set.Ioo_subset_Icc_self ht
      have hwt : optimalWealth X m₀ n * exp (-(rho ^ 2 * M / 2)) ≤ singleBetWealth X m₀ t n := by
        have hexp : singleBetWealth X m₀ t n = exp (logSingleBetWealth X m₀ t n) := by
          rw [← exp_log (singleBetWealth_pos_of_interior hm0 hm1 hX (hI_sub_int ht_cc)),
            log_singleBetWealth_eq_sum (ht_pos t ht_cc), logSingleBetWealth_def]
        rw [hW_eq_exp, ← exp_add, hexp, exp_le_exp]; linarith [hf_lb t ht_cc]
      exact mul_le_mul hwt (hpi_lb t ht) (robbinsPrior_pos_of_ne_zero hm0 hm1 hmem hne).le
        (singleBetWealth_nonneg hm0 hm1 hX (hI_sub_bet ht))
    rw [hab_len] at hmul
    linarith [show min rho |lam| * robbinsPrior m₀ lam * optimalWealth X m₀ n *
      exp (-(rho ^ 2 * M / 2)) = min rho |lam| * (optimalWealth X m₀ n *
      exp (-(rho ^ 2 * M / 2)) * robbinsPrior m₀ lam) by ring]
  have hmin_pos : 0 < min rho |lam| * robbinsPrior m₀ lam :=
    mul_pos (lt_min hrho (abs_pos.mpr hne)) (robbinsPrior_pos_of_ne_zero hm0 hm1 hmem hne)
  have hlog := log_le_log (mul_pos (mul_pos hmin_pos hW_pos) (exp_pos _)) hW_mix_lb
  rw [log_mul (mul_pos hmin_pos hW_pos).ne' (exp_pos _).ne',
    log_mul hmin_pos.ne' hW_pos.ne', log_exp] at hlog
  rw [regret_def]
  have hM_eq : rho ^ 2 * M / 2 =
      rho ^ 2 * intrinsicVariance X m₀ n / (2 * (1 - αs * |lam|) ^ 2) := by
    dsimp only [M]; field_simp [hden_pos.ne']
  linarith

end Papers.arxiv_2604_20172
