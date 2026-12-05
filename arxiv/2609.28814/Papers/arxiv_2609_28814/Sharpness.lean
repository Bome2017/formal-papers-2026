module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor J. Maciá, "Wiman-Valiron
   inequalities in the unit disk outside sets of finite logarithmic measure", arXiv:2609.28814
   (v3), https://arxiv.org/abs/2609.28814v3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Papers.arxiv_2609_28814.LogMeasure

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sharpness of the Leading Exponent and Necessity of the Boundary Factor

This module formalizes Section 5.1 (Proposition `prop:sharpness` and the necessity of
`(1 - t)⁻¹`) of Víctor J. Maciá's paper *"Wiman-Valiron inequalities in the unit disk outside sets
of finite logarithmic measure"* (`arXiv:2609.28814v3`).

## Main declarations

- `Papers.arxiv_2609_28814.hardyExample`,
  `Papers.arxiv_2609_28814.differentiableOn_hardyExample`,
  `Papers.arxiv_2609_28814.taylorCoeffAtZero_hardyExample`,
  `Papers.arxiv_2609_28814.not_bddAbove_hardyExample`,
  `Papers.arxiv_2609_28814.diskMaxModulus_hardyExample`: the power series
  `f(z) = ∑_{k ≥ 0} exp(√k) z^k` on the open unit disk.
- `Papers.arxiv_2609_28814.maxTerm_hardyExample_bounds`,
  `Papers.arxiv_2609_28814.normGrowthCoeff_hardyExample_isEquivalent`,
  `Papers.arxiv_2609_28814.sum_integral_comparison`,
  `Papers.arxiv_2609_28814.integral_q_eq`,
  `Papers.arxiv_2609_28814.hardyExample_isEquivalent`: maximum-term and full-sum asymptotics
  along `t = exp (-s)` as `s ↓ 0`.
- `Papers.arxiv_2609_28814.diskMaxModulus_hardyExample_isEquivalent`,
  `Papers.arxiv_2609_28814.no_disk_power_exponent_lt_half`,
  `Papers.arxiv_2609_28814.hardyExample_eventually_le_mul_sqrt_log`: Proposition
  `prop:sharpness` and Remark (`L804-813`), showing `M(f, t) ~ 2 √π A(t) √(log A(t))` as `t ↑ 1`,
  ruling out exponents `β < 1 / 2` outside sets of finite logarithmic measure, and noting the
  endpoint bound `M(f, t) ≤ C A(t) √(log A(t))` near `1`.
- `Papers.arxiv_2609_28814.geomUnitDisk`,
  `Papers.arxiv_2609_28814.no_bound_without_inv_one_sub`: necessity of the boundary factor
  `(1 - t)⁻¹` using `f(z) = (1 - z)⁻¹`.

## Source correspondence

- Section 5.1 (`prop:sharpness`, `eq:complete_squares`, `eq:maximum_term_asymptotic`,
  `eq:sharp_count`, L732–800, Remark L804–813): `hardyExample`, `maxTerm_hardyExample_bounds`,
  `normGrowthCoeff_hardyExample_isEquivalent`, `sum_integral_comparison`, `integral_q_eq`,
  `hardyExample_isEquivalent`, `diskMaxModulus_hardyExample_isEquivalent`,
  `no_disk_power_exponent_lt_half`, `hardyExample_eventually_le_mul_sqrt_log`.
- Section 5.1 (necessity of `(1 - t)⁻¹`, L66–68, L802): `geomUnitDisk`,
  `differentiableOn_geomUnitDisk`, `not_bddAbove_geomUnitDisk`, `taylorCoeffAtZero_geomUnitDisk`,
  `maxTerm_geomUnitDisk`, `diskMaxModulus_geomUnitDisk`, `no_bound_without_inv_one_sub`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Asymptotics ENNReal NNReal Real

namespace Papers.arxiv_2609_28814

/-! ### 1. The Hardy-Suleimanov example `∑ exp(√k) z^k` -/

/-- Completing the square (`eq:complete_squares`):
`√u - s * u = 1 / (4 * s) - s * (√u - 1 / (2 * s)) ^ 2` for `s > 0` and `u ≥ 0`. -/
theorem sqrt_sub_mul_eq_complete_square {s u : ℝ} (hs : 0 < s) (hu : 0 ≤ u) :
    Real.sqrt u - s * u = 1 / (4 * s) - s * (Real.sqrt u - 1 / (2 * s)) ^ 2 := by
  rw [sub_sq, Real.sq_sqrt hu]
  field_simp [hs.ne']
  ring

private lemma rpow_neg_three_halves {s : ℝ} (hs : 0 < s) :
    s ^ (-(3 : ℝ) / 2) = 1 / (s * Real.sqrt s) := by
  rw [show (-(3 : ℝ) / 2 : ℝ) = -((1 : ℝ) + 1 / 2) by norm_num, Real.rpow_neg hs.le,
    Real.rpow_add hs, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]

private lemma sqrt_inv_four_sq {s : ℝ} (hs : 0 < s) :
    Real.sqrt (1 / (4 * s ^ 2)) = 1 / (2 * s) := by
  rw [show 1 / (4 * s ^ 2) = (1 / (2 * s)) ^ 2 by ring, Real.sqrt_sq (by positivity)]

/-- The extremal power series `f(z) = ∑_{k ≥ 0} exp(√k) z^k` on the unit disk (`L735`). -/
noncomputable def hardyExample (z : ℂ) : ℂ :=
  ∑' k : ℕ, (Real.exp (Real.sqrt k) : ℂ) * z ^ k

/-- Definitional formula for `hardyExample`. -/
theorem hardyExample_def :
    hardyExample = fun z : ℂ ↦ ∑' k : ℕ, (Real.exp (Real.sqrt k) : ℂ) * z ^ k := by rfl

/-- Evaluation formula for `hardyExample`. -/
theorem hardyExample_apply (z : ℂ) :
    hardyExample z = ∑' k : ℕ, (Real.exp (Real.sqrt k) : ℂ) * z ^ k := by rfl

private lemma summable_exp_sqrt_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ ↦ Real.exp (Real.sqrt k) * r ^ k) := by
  set r₁ : ℝ := (r + 1) / 2
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hr₁_lt : r₁ < 1 := by dsimp [r₁]; linarith
  set s₁ : ℝ := -Real.log r₁
  have hs₁_pos : 0 < s₁ := neg_pos.mpr (Real.log_neg hr₁_pos hr₁_lt)
  have hterm_le : ∀ k : ℕ, Real.exp (Real.sqrt k) * r₁ ^ k ≤ Real.exp (1 / (4 * s₁)) := fun k ↦ by
    have hr₁_pow : r₁ ^ k = Real.exp (-s₁ * k) := by
      have h1 : Real.exp (-s₁) = r₁ := by
        simp only [s₁, neg_neg]
        exact Real.exp_log hr₁_pos
      rw [← h1, ← Real.exp_nat_mul]
      congr 1; ring
    rw [hr₁_pow, ← Real.exp_add, show Real.sqrt k + -s₁ * k = Real.sqrt k - s₁ * k by ring,
      sqrt_sub_mul_eq_complete_square hs₁_pos (Nat.cast_nonneg k)]
    refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ s₁ * (Real.sqrt k - 1 / (2 * s₁)) ^ 2 := by positivity
    linarith
  have hgeo : Summable (fun k : ℕ ↦ Real.exp (1 / (4 * s₁)) * (r / r₁) ^ k) :=
    (summable_geometric_of_lt_one (div_nonneg hr0 hr₁_pos.le)
      ((div_lt_one hr₁_pos).mpr (by dsimp [r₁]; linarith))).mul_left _
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hgeo
  rw [show r ^ k = r₁ ^ k * (r / r₁) ^ k by rw [← mul_pow, mul_div_cancel₀ _ hr₁_pos.ne'],
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hterm_le k) (pow_nonneg (div_nonneg hr0 hr₁_pos.le) k)

/-- Power-series convergence of `hardyExample` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_hardyExample {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ (Real.exp (Real.sqrt k) : ℂ) * z ^ k) (hardyExample z) := by
  have hsum_r : Summable (fun k : ℕ ↦ Real.exp (Real.sqrt k) * ‖z‖ ^ k) :=
    summable_exp_sqrt_mul_pow (norm_nonneg z) (mem_ball_zero_iff.mp hz)
  have hsum_c : Summable (fun k : ℕ ↦ (Real.exp (Real.sqrt k) : ℂ) * z ^ k) :=
    Summable.of_norm <| hsum_r.congr fun k ↦ by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [hardyExample_apply]
  exact hsum_c.hasSum

/-- Real-valued representation of `hardyExample` at a real argument `t : ℝ`. -/
theorem re_hardyExample_ofReal (t : ℝ) :
    (hardyExample (t : ℂ)).re = ∑' k : ℕ, Real.exp (Real.sqrt k) * t ^ k := by
  rw [hardyExample_apply]
  have h : (fun k : ℕ ↦ (Real.exp (Real.sqrt k) : ℂ) * (t : ℂ) ^ k) =
      fun k : ℕ ↦ ((Real.exp (Real.sqrt k) * t ^ k : ℝ) : ℂ) := by
    funext k; push_cast; rfl
  rw [h, ← Complex.ofReal_tsum, Complex.ofReal_re]

/-- `hardyExample` is analytic on the open unit disk `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_hardyExample :
    DifferentiableOn ℂ hardyExample (Metric.ball (0 : ℂ) 1) := by
  let a : ℕ → ℂ := fun k ↦ (Real.exp (Real.sqrt k) : ℂ)
  have hrad : (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
    have hs := summable_exp_sqrt_mul_pow ρ.coe_nonneg (by exact_mod_cast hρ)
    have htend : Tendsto (fun k : ℕ ↦ ‖a k‖ * (ρ : ℝ) ^ k) atTop (𝓝 0) := by
      refine hs.tendsto_atTop_zero.congr fun k ↦ ?_
      simp [a]
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ htend).subset_closedBall 0
    refine FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ ?_
    simpa [FormalMultilinearSeries.ofScalars_norm] using mem_closedBall_zero_iff.mp (hC ⟨n, rfl⟩)
  have heball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
    ext w
    rw [Metric.mem_eball, Metric.mem_ball, edist_dist, dist_eq_norm, sub_zero,
      ENNReal.ofReal_lt_one]
  have hp : HasFPowerSeriesOnBall hardyExample (FormalMultilinearSeries.ofScalars ℂ a) 0 1 :=
    { r_le := hrad
      r_pos := zero_lt_one
      hasSum := fun {y} hy ↦ by
        rw [heball] at hy
        rw [zero_add]
        exact (hasSum_hardyExample hy).congr_fun fun n ↦ by
          rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] }
  rw [← heball]
  exact hp.analyticOnNhd.differentiableOn

/-- The `k`-th Taylor coefficient of `hardyExample` at `0` equals `exp(√k)`. -/
theorem taylorCoeffAtZero_hardyExample (k : ℕ) :
    taylorCoeffAtZero hardyExample k = (Real.exp (Real.sqrt k) : ℂ) :=
  taylorCoeffAtZero_eq_of_hasSum_on_ball one_pos (fun _ hz ↦ hasSum_hardyExample hz) k

/-- `hardyExample` is unbounded on the open unit disk `Metric.ball (0 : ℂ) 1`. -/
theorem not_bddAbove_hardyExample :
    ¬ BddAbove ((fun z ↦ ‖hardyExample z‖) '' Metric.ball (0 : ℂ) 1) := by
  rintro ⟨M, hM⟩
  set N : ℝ := max M 0 + 2
  have hN_pos : 0 < N := by dsimp [N]; positivity
  set t : ℝ := 1 - 1 / N
  have ht0 : 0 ≤ t := by
    have : 1 / N ≤ 1 := div_le_one_of_le₀ (by dsimp [N]; linarith [le_max_right M 0]) hN_pos.le
    dsimp [t]; linarith
  have ht1 : t < 1 := by dsimp [t]; linarith [one_div_pos.mpr hN_pos]
  have hmem : (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht0]; exact ht1
  have hge_geo : (1 - t)⁻¹ ≤ (hardyExample (t : ℂ)).re := by
    rw [re_hardyExample_ofReal, ← tsum_geometric_of_lt_one ht0 ht1]
    refine (summable_geometric_of_lt_one ht0 ht1).tsum_le_tsum (fun k ↦ ?_)
      (summable_exp_sqrt_mul_pow ht0 ht1)
    exact le_mul_of_one_le_left (pow_nonneg ht0 k) (Real.one_le_exp (Real.sqrt_nonneg _))
  have hbd : ‖hardyExample (t : ℂ)‖ ≤ M := hM ⟨(t : ℂ), hmem, rfl⟩
  have hinv_eq : (1 - t)⁻¹ = N := by simp [t]
  linarith [Complex.re_le_norm (hardyExample (t : ℂ)), le_max_left M 0]

/-- For `0 ≤ t < 1`, the maximum modulus of `hardyExample` is `M(f, t) = f(t)`. -/
theorem diskMaxModulus_hardyExample {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    diskMaxModulus hardyExample t = (hardyExample (t : ℂ)).re := by
  have hsphere : ContinuousOn hardyExample (Metric.sphere (0 : ℂ) t) :=
    differentiableOn_hardyExample.continuousOn.mono
      (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball ht1))
  refine le_antisymm ?_ ?_
  · rw [diskMaxModulus_def]
    refine (Complex.circleMaxNorm_le_iff ht0 hsphere).mpr fun z hz ↦ ?_
    have hznorm : ‖z‖ = t := mem_sphere_zero_iff_norm.mp hz
    have hs := hasSum_hardyExample (mem_ball_zero_iff.mpr (hznorm ▸ ht1))
    rw [← hs.tsum_eq, re_hardyExample_ofReal]
    refine (norm_tsum_le_tsum_norm hs.summable.norm).trans_eq ?_
    congr 1 with k
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hznorm]
  · have htmem : (t : ℂ) ∈ Metric.sphere (0 : ℂ) t := by
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg ht0]
    have hnonneg : 0 ≤ (hardyExample (t : ℂ)).re := by
      rw [re_hardyExample_ofReal]
      exact tsum_nonneg fun k ↦ mul_nonneg (Real.exp_pos _).le (pow_nonneg ht0 k)
    have him : (hardyExample (t : ℂ)).im = 0 := by
      rw [hardyExample_apply]
      have h : (fun k : ℕ ↦ (Real.exp (Real.sqrt k) : ℂ) * (t : ℂ) ^ k) =
          fun k : ℕ ↦ ((Real.exp (Real.sqrt k) * t ^ k : ℝ) : ℂ) := by
        funext k; push_cast; rfl
      rw [h, ← Complex.ofReal_tsum, Complex.ofReal_im]
    have hre_c : hardyExample (t : ℂ) = ((hardyExample (t : ℂ)).re : ℂ) :=
      Complex.ext (by simp) him
    have hre_norm : ‖hardyExample (t : ℂ)‖ = (hardyExample (t : ℂ)).re := by
      rw [hre_c, Complex.norm_real, Real.norm_of_nonneg hnonneg, Complex.ofReal_re]
    rw [diskMaxModulus_def, ← hre_norm]
    exact Complex.norm_le_circleMaxNorm hsphere htmem

/-! ### 2. Maximum term and full-sum asymptotics -/

private lemma hardyExample_maxTerm_pos {s : ℝ} (hs : 0 < s) :
    0 < maxTerm hardyExample (Real.exp (-s)) := by
  have h0 := norm_taylorCoeffAtZero_mul_pow_le_maxTerm differentiableOn_hardyExample
    (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)) 0
  rw [taylorCoeffAtZero_hardyExample 0] at h0
  simp only [Nat.cast_zero, Real.sqrt_zero, Real.exp_zero, Complex.ofReal_one, norm_one, pow_zero,
    mul_one] at h0
  linarith

/-- Bounds on `log μ(f, exp(-s))` (`eq:maximum_term_asymptotic` preliminary, L762–768):
for every `s > 0`, `1 / (4 * s) - s ^ 3 ≤ log μ(f, exp(-s)) ≤ 1 / (4 * s)`. -/
theorem maxTerm_hardyExample_bounds {s : ℝ} (hs : 0 < s) :
    1 / (4 * s) - s ^ 3 ≤ Real.log (maxTerm hardyExample (Real.exp (-s))) ∧
      Real.log (maxTerm hardyExample (Real.exp (-s))) ≤ 1 / (4 * s) := by
  have hexp_pos : 0 < Real.exp (-s) := Real.exp_pos _
  have hexp_lt : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
  have hterm_eq : ∀ k : ℕ,
      ‖taylorCoeffAtZero hardyExample k‖ * (Real.exp (-s)) ^ k =
        Real.exp (Real.sqrt k - s * k) := fun k ↦ by
    rw [taylorCoeffAtZero_hardyExample, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  have hmax_pos := hardyExample_maxTerm_pos hs
  refine ⟨?_, ?_⟩
  · set u : ℝ := 1 / (4 * s ^ 2)
    have hu_pos : 0 < u := by positivity
    set k : ℕ := Nat.floor (u + 1 / 2)
    have hdiff_le : |(k : ℝ) - u| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one (u + 1 / 2)],
        by linarith [Nat.floor_le (show 0 ≤ u + 1 / 2 by positivity)]⟩
    have hsqrt_u : Real.sqrt u = 1 / (2 * s) := sqrt_inv_four_sq hs
    have hsum_pos : 0 < Real.sqrt k + Real.sqrt u := by
      linarith [Real.sqrt_nonneg (k : ℝ), Real.sqrt_pos.mpr hu_pos]
    have hsqrt_diff : |Real.sqrt k - Real.sqrt u| ≤ s := by
      have hmul : (Real.sqrt k - Real.sqrt u) * (Real.sqrt k + Real.sqrt u) = (k : ℝ) - u := by
        calc (Real.sqrt k - Real.sqrt u) * (Real.sqrt k + Real.sqrt u)
            = (Real.sqrt k) ^ 2 - (Real.sqrt u) ^ 2 := by ring
          _ = (k : ℝ) - u := by rw [Real.sq_sqrt (Nat.cast_nonneg k), Real.sq_sqrt hu_pos.le]
      rw [show |Real.sqrt k - Real.sqrt u| = |(k : ℝ) - u| / (Real.sqrt k + Real.sqrt u) by
        rw [← hmul, abs_mul, abs_of_pos hsum_pos, mul_div_cancel_right₀ _ hsum_pos.ne']]
      have hden : 1 / (2 * s) ≤ Real.sqrt k + Real.sqrt u := by
        rw [← hsqrt_u]; linarith [Real.sqrt_nonneg (k : ℝ)]
      calc |(k : ℝ) - u| / (Real.sqrt k + Real.sqrt u)
          ≤ (1 / 2) / (1 / (2 * s)) := div_le_div₀ (by positivity) hdiff_le (by positivity) hden
        _ = s := by field_simp [hs.ne']
    have hsq_le : (Real.sqrt k - 1 / (2 * s)) ^ 2 ≤ s ^ 2 := by
      rw [← hsqrt_u, ← sq_abs (Real.sqrt k - Real.sqrt u)]
      exact sq_le_sq' (by linarith [abs_nonneg (Real.sqrt k - Real.sqrt u)]) hsqrt_diff
    have hexp_low : Real.exp (1 / (4 * s) - s ^ 3) ≤
        ‖taylorCoeffAtZero hardyExample k‖ * (Real.exp (-s)) ^ k := by
      rw [hterm_eq k, sqrt_sub_mul_eq_complete_square hs (Nat.cast_nonneg k)]
      refine Real.exp_le_exp.mpr ?_
      linarith [mul_le_mul_of_nonneg_left hsq_le hs.le]
    have hle_max := hexp_low.trans (norm_taylorCoeffAtZero_mul_pow_le_maxTerm
      differentiableOn_hardyExample hexp_pos.le hexp_lt k)
    calc 1 / (4 * s) - s ^ 3
        = Real.log (Real.exp (1 / (4 * s) - s ^ 3)) := (Real.log_exp _).symm
      _ ≤ Real.log (maxTerm hardyExample (Real.exp (-s))) :=
          Real.log_le_log (Real.exp_pos _) hle_max
  · have hmax_le : maxTerm hardyExample (Real.exp (-s)) ≤ Real.exp (1 / (4 * s)) := by
      rw [maxTerm_def]
      refine ciSup_le fun k ↦ ?_
      rw [hterm_eq k, sqrt_sub_mul_eq_complete_square hs (Nat.cast_nonneg k)]
      refine Real.exp_le_exp.mpr ?_
      have hsq : 0 ≤ s * (Real.sqrt k - 1 / (2 * s)) ^ 2 := by positivity
      linarith
    calc Real.log (maxTerm hardyExample (Real.exp (-s)))
        ≤ Real.log (Real.exp (1 / (4 * s))) := Real.log_le_log hmax_pos hmax_le
      _ = 1 / (4 * s) := Real.log_exp _

private lemma tendsto_one_sub_exp_neg_div :
    Tendsto (fun s : ℝ ↦ (1 - Real.exp (-s)) / s) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hderiv : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) 1 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).neg.exp
    simpa using (hasDerivAt_const 0 (1 : ℝ)).fun_sub h1
  have ht := hderiv.tendsto_slope_zero.mono_left
    (nhdsWithin_mono (0 : ℝ) fun _ hs ↦ ne_of_gt (Set.mem_Ioi.mp hs))
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  simp [smul_eq_mul, div_eq_inv_mul]

/-- Asymptotic formula for `A(exp (-s)) = μ(f, exp (-s)) / (1 - exp (-s))` as `s ↓ 0`
(`eq:maximum_term_asymptotic`, L774–776). -/
theorem normGrowthCoeff_hardyExample_isEquivalent :
    (fun s : ℝ ↦ normGrowthCoeff hardyExample (Real.exp (-s))) ~[𝓝[>] (0 : ℝ)]
      fun s ↦ s⁻¹ * Real.exp (1 / (4 * s)) := by
  have hmax_ratio : Tendsto
      (fun s : ℝ ↦ maxTerm hardyExample (Real.exp (-s)) / Real.exp (1 / (4 * s)))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hlow : Tendsto (fun s : ℝ ↦ Real.exp (-s ^ 3)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hc : Tendsto (fun s : ℝ ↦ Real.exp (-s ^ 3)) (𝓝 (0 : ℝ)) (𝓝 1) := by
        simpa using (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-s ^ 3)).tendsto 0
      exact hc.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hexp : Real.exp (1 / (4 * s) - s ^ 3) ≤ maxTerm hardyExample (Real.exp (-s)) := by
        rw [← Real.exp_log (hardyExample_maxTerm_pos hs)]
        exact Real.exp_le_exp.mpr (maxTerm_hardyExample_bounds hs).1
      rw [sub_eq_add_neg, Real.exp_add] at hexp
      exact (le_div_iff₀ (Real.exp_pos _)).mpr (by linarith)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hexp : maxTerm hardyExample (Real.exp (-s)) ≤ Real.exp (1 / (4 * s)) := by
        rw [← Real.exp_log (hardyExample_maxTerm_pos hs)]
        exact Real.exp_le_exp.mpr (maxTerm_hardyExample_bounds hs).2
      exact (div_le_one (Real.exp_pos _)).mpr hexp
  have hdiv := (Asymptotics.isEquivalent_of_tendsto_one hmax_ratio).div
    (Asymptotics.isEquivalent_of_tendsto_one tendsto_one_sub_exp_neg_div)
  refine (hdiv.congr_left ?_).congr_right ?_
  · filter_upwards with s; simp [normGrowthCoeff_def]
  · filter_upwards with s; simp [div_eq_inv_mul, mul_comm]

private lemma integrableOn_q_Ioi {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (Real.sqrt u - s * u)) (Set.Ioi (0 : ℝ)) := by
  have hint_exp : IntegrableOn (fun u : ℝ ↦ Real.exp (1 / (2 * s)) *
      Real.exp (-(s / 2) * u)) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(s / 2) < 0) 0).const_mul _
  refine hint_exp.mono' ?_ ?_
  · exact (Real.continuous_exp.comp
      (Real.continuous_sqrt.sub (continuous_const.mul continuous_id))).continuousOn
      |>.aestronglyMeasurable measurableSet_Ioi
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_
    have hsq : 0 ≤ (s / 2) * (Real.sqrt u - 1 / s) ^ 2 := by positivity
    have hexp_eq : (s / 2) * (Real.sqrt u - 1 / s) ^ 2 =
        (s / 2) * u - Real.sqrt u + 1 / (2 * s) := by
      rw [sub_sq, Real.sq_sqrt (le_of_lt hu)]
      field_simp [hs.ne']
    have hbd : Real.sqrt u - s * u ≤ 1 / (2 * s) - (s / 2) * u := by linarith
    have hle : Real.exp (Real.sqrt u - s * u) ≤
        Real.exp (1 / (2 * s)) * Real.exp (-(s / 2) * u) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    rwa [Real.norm_of_nonneg (Real.exp_pos _).le]

private lemma q_monotoneOn {s : ℝ} (hs : 0 < s) :
    MonotoneOn (fun u : ℝ ↦ Real.exp (Real.sqrt u - s * u))
      (Set.Icc (0 : ℝ) (1 / (4 * s ^ 2))) := by
  intro u₁ hu₁ u₂ hu₂ hu12
  dsimp only
  rw [sqrt_sub_mul_eq_complete_square hs hu₁.1, sqrt_sub_mul_eq_complete_square hs hu₂.1]
  refine Real.exp_le_exp.mpr ?_
  have hsqrt_max : Real.sqrt u₂ ≤ 1 / (2 * s) := by
    rw [← sqrt_inv_four_sq hs]; exact Real.sqrt_le_sqrt hu₂.2
  have h2 : 1 / (2 * s) - Real.sqrt u₂ ≤ 1 / (2 * s) - Real.sqrt u₁ := by
    linarith [Real.sqrt_le_sqrt hu12]
  have hsq : (Real.sqrt u₂ - 1 / (2 * s)) ^ 2 ≤ (Real.sqrt u₁ - 1 / (2 * s)) ^ 2 := by
    rw [show (Real.sqrt u₂ - 1 / (2 * s)) ^ 2 = (1 / (2 * s) - Real.sqrt u₂) ^ 2 by ring,
      show (Real.sqrt u₁ - 1 / (2 * s)) ^ 2 = (1 / (2 * s) - Real.sqrt u₁) ^ 2 by ring]
    exact sq_le_sq' (by linarith) h2
  linarith [mul_le_mul_of_nonneg_left hsq hs.le]

private lemma q_antitoneOn {s : ℝ} (hs : 0 < s) :
    AntitoneOn (fun u : ℝ ↦ Real.exp (Real.sqrt u - s * u)) (Set.Ici (1 / (4 * s ^ 2))) := by
  intro u₁ hu₁ u₂ hu₂ hu12
  have hu₁0 : 0 ≤ u₁ := (by positivity : (0 : ℝ) ≤ 1 / (4 * s ^ 2)).trans hu₁
  have hu₂0 : 0 ≤ u₂ := hu₁0.trans hu12
  dsimp only
  rw [sqrt_sub_mul_eq_complete_square hs hu₁0, sqrt_sub_mul_eq_complete_square hs hu₂0]
  refine Real.exp_le_exp.mpr ?_
  have hsqrt_min : 1 / (2 * s) ≤ Real.sqrt u₁ := by
    rw [← sqrt_inv_four_sq hs]; exact Real.sqrt_le_sqrt hu₁
  have h2 : Real.sqrt u₁ - 1 / (2 * s) ≤ Real.sqrt u₂ - 1 / (2 * s) := by
    linarith [Real.sqrt_le_sqrt hu12]
  have hsq : (Real.sqrt u₁ - 1 / (2 * s)) ^ 2 ≤ (Real.sqrt u₂ - 1 / (2 * s)) ^ 2 :=
    sq_le_sq' (by linarith) h2
  linarith [mul_le_mul_of_nonneg_left hsq hs.le]

/-- Sum-versus-integral bound (`L779–782`): for `q_s u = exp(√u - s * u)` and `s > 0`,
`|f(exp(-s)) - ∫_{0}^∞ q_s(u) du| ≤ 2 * exp(1 / (4 * s))`. -/
theorem sum_integral_comparison {s : ℝ} (hs : 0 < s) :
    |(hardyExample (Real.exp (-s) : ℂ)).re -
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (Real.sqrt u - s * u)| ≤
      2 * Real.exp (1 / (4 * s)) := by
  let q : ℝ → ℝ := fun u ↦ Real.exp (Real.sqrt u - s * u)
  let qn : ℕ → ℝ := fun k ↦ q (k : ℝ)
  let M : ℝ := Real.exp (1 / (4 * s))
  let u₀ : ℝ := 1 / (4 * s ^ 2)
  have hu₀_pos : 0 < u₀ := by positivity
  have hq_cont : Continuous q :=
    Real.continuous_exp.comp (Real.continuous_sqrt.sub (continuous_const.mul continuous_id))
  have hq_le_M : ∀ u ≥ 0, q u ≤ M := fun u hu ↦ by
    simp only [q, M]
    rw [sqrt_sub_mul_eq_complete_square hs hu]
    refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ s * (Real.sqrt u - 1 / (2 * s)) ^ 2 := by positivity
    linarith
  have hint_split : ∀ N : ℕ,
      ∫ u in (0 : ℝ)..(N : ℝ), q u =
        ∑ k ∈ Finset.range N, ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), q u := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← ih]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hq_cont.intervalIntegrable 0 N) (hq_cont.intervalIntegrable N _)).symm
  let m : ℕ := Nat.floor u₀
  have hm_le : (m : ℝ) ≤ u₀ := Nat.floor_le hu₀_pos.le
  have hu₀_lt : u₀ < (m : ℝ) + 1 := Nat.lt_floor_add_one u₀
  have hunit_bounds : ∀ k : ℕ, ∀ a b : ℝ,
      (∀ u ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ), a ≤ q u ∧ q u ≤ b) →
      a ≤ ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), q u ∧
        ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), q u ≤ b := by
    intro k a b hab
    have h1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    refine ⟨?_, ?_⟩
    · calc a = ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), a := by simp
        _ ≤ ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), q u := intervalIntegral.integral_mono_on h1
            intervalIntegrable_const (hq_cont.intervalIntegrable _ _) (fun u hu ↦ (hab u hu).1)
    · calc ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), q u
          ≤ ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), b := intervalIntegral.integral_mono_on h1
            (hq_cont.intervalIntegrable _ _) intervalIntegrable_const (fun u hu ↦ (hab u hu).2)
        _ = b := by simp
  have hbound_lt : ∀ k : ℕ, k < m →
      |qn k - ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), q u| ≤ qn (k + 1) - qn k := by
    intro k hk
    have hk1_le : (k + 1 : ℝ) ≤ u₀ := (by exact_mod_cast hk : (k + 1 : ℝ) ≤ m).trans hm_le
    have h := hunit_bounds k (qn k) (qn (k + 1)) fun u hu ↦ by
      have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; rfl] at hu
      have h_low := q_monotoneOn hs ⟨hk0, (by linarith : (k : ℝ) ≤ k + 1).trans hk1_le⟩
        ⟨hk0.trans hu.1, hu.2.trans hk1_le⟩ hu.1
      have h_high := q_monotoneOn hs ⟨hk0.trans hu.1, hu.2.trans hk1_le⟩ ⟨by positivity, hk1_le⟩
        hu.2
      dsimp only [qn] at h_low h_high ⊢
      push_cast
      exact ⟨h_low, h_high⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hbound_gt : ∀ k : ℕ, m + 1 ≤ k →
      |qn k - ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), q u| ≤ qn k - qn (k + 1) := by
    intro k hk
    have hu₀_le_k : u₀ ≤ (k : ℝ) := by linarith [(by exact_mod_cast hk : (m : ℝ) + 1 ≤ k)]
    have h := hunit_bounds k (qn (k + 1)) (qn k) fun u hu ↦ by
      rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; rfl] at hu
      have h_low := q_antitoneOn hs (hu₀_le_k.trans hu.1) (hu₀_le_k.trans (by linarith)) hu.2
      have h_high := q_antitoneOn hs hu₀_le_k (hu₀_le_k.trans hu.1) hu.1
      dsimp only [qn] at h_low h_high ⊢
      push_cast
      exact ⟨h_low, h_high⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hbound_mid :
      |qn m - ∫ u in (m : ℝ)..((m + 1 : ℕ) : ℝ), q u| ≤ 2 * M - qn m - qn (m + 1) := by
    have h := hunit_bounds m (min (qn m) (qn (m + 1))) M fun u hu ↦ by
      rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; rfl] at hu
      refine ⟨?_, hq_le_M u ((Nat.cast_nonneg m).trans hu.1)⟩
      by_cases hu_le : u ≤ u₀
      · exact (min_le_left _ _).trans
          (q_monotoneOn hs ⟨Nat.cast_nonneg m, hm_le⟩ ⟨(Nat.cast_nonneg m).trans hu.1, hu_le⟩ hu.1)
      · have h_anti := q_antitoneOn hs (not_le.mp hu_le).le hu₀_lt.le hu.2
        dsimp only [qn]
        push_cast
        exact (min_le_right _ _).trans h_anti
    have hqm_le : qn m ≤ M := hq_le_M m (Nat.cast_nonneg m)
    have hqm1_le : qn (m + 1) ≤ M := by
      dsimp only [qn]
      exact hq_le_M ((m + 1 : ℕ) : ℝ) (by positivity)
    rcases le_or_gt (qn m) (∫ u in (m : ℝ)..((m + 1 : ℕ) : ℝ), q u) with hle | hgt
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]
      have : qn (m + 1) ≤ ∫ u in (m : ℝ)..((m + 1 : ℕ) : ℝ), q u := by
        rcases min_cases (qn m) (qn (m + 1)) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      linarith
  have hprefix : ∑ k ∈ Finset.range m, |qn k - ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), q u| ≤
      qn m - qn 0 := by
    refine (Finset.sum_le_sum fun k hk ↦ hbound_lt k (Finset.mem_range.mp hk)).trans_eq ?_
    exact Finset.sum_range_sub qn m
  have htail : ∀ n : ℕ,
      ∑ k ∈ Finset.range (n + (m + 1)), |qn k - ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), q u| ≤
        2 * M - qn 0 - qn (n + (m + 1)) := fun n ↦ by
    induction n with
    | zero =>
      simp only [zero_add, Finset.sum_range_succ]
      linarith [hprefix, hbound_mid]
    | succ n ih =>
      rw [show n + 1 + (m + 1) = (n + (m + 1)) + 1 by omega, Finset.sum_range_succ]
      linarith [ih, hbound_gt (n + (m + 1)) (by omega)]
  have hN_bound : ∀ n : ℕ,
      |∑ k ∈ Finset.range (n + (m + 1)), qn k - ∫ u in (0 : ℝ)..((n + (m + 1) : ℕ) : ℝ), q u| ≤
        2 * M := fun n ↦ by
    rw [hint_split (n + (m + 1)), ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h0 : 0 ≤ qn 0 := (Real.exp_pos _).le
    have hN : 0 ≤ qn (n + (m + 1)) := (Real.exp_pos _).le
    linarith [htail n]
  have hq_pow : ∀ k : ℕ, Real.exp (Real.sqrt k) * (Real.exp (-s)) ^ k = qn k := fun k ↦ by
    simp only [qn, q]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  have hsum_tend : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + (m + 1)), qn k) atTop
      (𝓝 (hardyExample (Real.exp (-s) : ℂ)).re) := by
    have hre : (hardyExample (Real.exp (-s) : ℂ)).re = ∑' k : ℕ, qn k := by
      rw [re_hardyExample_ofReal]
      congr 1 with k; exact hq_pow k
    rw [hre]
    have hs_q : Summable qn := (summable_exp_sqrt_mul_pow (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))).congr hq_pow
    exact hs_q.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat (m + 1))
  have hint_tend : Tendsto (fun n : ℕ ↦ ∫ u in (0 : ℝ)..((n + (m + 1) : ℕ) : ℝ), q u) atTop
      (𝓝 (∫ u in Set.Ioi (0 : ℝ), q u)) :=
    (intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_q_Ioi hs) tendsto_id).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (m + 1)))
  exact le_of_tendsto (hsum_tend.sub hint_tend).abs (Eventually.of_forall hN_bound)

private lemma integral_Ioi_mul_exp_neg_sq (a : ℝ) :
    ∫ w in Set.Ioi a, w * Real.exp (-w ^ 2) = (1 / 2) * Real.exp (-a ^ 2) := by
  have hint : IntegrableOn (fun w : ℝ ↦ w * Real.exp (-w ^ 2)) (Set.Ioi a) :=
    (integrable_mul_exp_neg_mul_sq one_pos).integrableOn.congr_fun
      (fun w _ ↦ by simp) measurableSet_Ioi
  have ht1 := intervalIntegral_tendsto_integral_Ioi a hint tendsto_id
  have hftc : ∀ b : ℝ,
      ∫ w in a..b, w * Real.exp (-w ^ 2) =
        (-(1 / 2) * Real.exp (-b ^ 2)) - (-(1 / 2) * Real.exp (-a ^ 2)) := fun b ↦ by
    have hcont : Continuous (fun w : ℝ ↦ w * Real.exp (-w ^ 2)) := by fun_prop
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun w ↦ -(1 / 2) * Real.exp (-w ^ 2)) (fun x _ ↦ ?_) (hcont.intervalIntegrable a b)
    have hd := (((hasDerivAt_pow 2 x).fun_neg).exp).const_mul (-(1 / 2 : ℝ))
    convert hd using 1; ring
  have ht2 : Tendsto (fun b : ℝ ↦ -(1 / 2) * Real.exp (-b ^ 2) - -(1 / 2) * Real.exp (-a ^ 2))
      atTop (𝓝 ((1 / 2) * Real.exp (-a ^ 2))) := by
    have hexp0 : Tendsto (fun b : ℝ ↦ Real.exp (-b ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr (tendsto_pow_atTop (by norm_num)))
    have h0 := ((tendsto_const_nhds (x := -(1 / 2 : ℝ))).mul hexp0).sub
      (tendsto_const_nhds (x := -(1 / 2) * Real.exp (-a ^ 2)))
    simpa using h0
  exact tendsto_nhds_unique ht1 (ht2.congr fun b ↦ (hftc b).symm)

/-- Exact Gaussian integral identity for `∫_0^∞ q_s(u) du` (`L783–786`):
`∫_0^∞ exp(√u - s u) du = s⁻¹ + s ^ (-3/2) exp(1/(4s)) ∫_{-1/(2√s)}^∞ exp(-w^2) dw`. -/
theorem integral_q_eq {s : ℝ} (hs : 0 < s) :
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (Real.sqrt u - s * u) =
      s⁻¹ + s ^ (-(3 : ℝ) / 2) * Real.exp (1 / (4 * s)) *
        ∫ w in Set.Ioi (-(1 / (2 * Real.sqrt s))), Real.exp (-w ^ 2) := by
  let a : ℝ := -(1 / (2 * Real.sqrt s))
  let φ : ℝ → ℝ := fun w ↦ (w / Real.sqrt s + 1 / (2 * s)) ^ 2
  let φ' : ℝ → ℝ := fun w ↦ 2 * w / s + s ^ (-(3 : ℝ) / 2)
  let q : ℝ → ℝ := fun u ↦ Real.exp (Real.sqrt u - s * u)
  have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hs32 := rpow_neg_three_halves hs
  have hφ_a : φ a = 0 := by
    simp only [φ, a]
    have h0 : -(1 / (2 * Real.sqrt s)) / Real.sqrt s + 1 / (2 * s) = 0 := by
      field_simp [hsqrt_pos.ne', hs.ne']
      rw [Real.sq_sqrt hs.le]; ring
    rw [h0, sq, mul_zero]
  have hφ_img : φ '' Set.Ici a = Set.Ici 0 := by
    ext u; simp only [mem_image, mem_Ici]
    constructor
    · rintro ⟨w, _, rfl⟩; exact sq_nonneg _
    · intro hu
      refine ⟨Real.sqrt s * (Real.sqrt u - 1 / (2 * s)), ?_, ?_⟩
      · have h1 : -(1 / (2 * s)) ≤ Real.sqrt u - 1 / (2 * s) := by linarith [Real.sqrt_nonneg u]
        have h2 := mul_le_mul_of_nonneg_left h1 hsqrt_pos.le
        have h3 : Real.sqrt s * -(1 / (2 * s)) = a := by
          simp only [a]; field_simp [hsqrt_pos.ne', hs.ne']; rw [Real.sq_sqrt hs.le]
        linarith
      · simp only [φ]; rw [mul_div_cancel_left₀ _ hsqrt_pos.ne', sub_add_cancel, Real.sq_sqrt hu]
  have hφ_deriv : ∀ w ∈ Set.Ioi a, HasDerivWithinAt φ (φ' w) (Set.Ioi w) w := fun w _ ↦ by
    have hl : HasDerivAt (fun x : ℝ ↦ x / Real.sqrt s + 1 / (2 * s)) (1 / Real.sqrt s) w := by
      simpa using ((hasDerivAt_id w).div_const (Real.sqrt s)).add_const (1 / (2 * s))
    have h2 : HasDerivAt (fun x : ℝ ↦ (x / Real.sqrt s + 1 / (2 * s)) ^ 2)
        (2 * (w / Real.sqrt s + 1 / (2 * s)) ^ (2 - 1) * (1 / Real.sqrt s)) w :=
      (hasDerivAt_pow 2 _).comp w hl
    simp only [Nat.add_one_sub_one, pow_one] at h2
    convert h2.hasDerivWithinAt using 1
    simp only [φ', hs32]
    field_simp [hsqrt_pos.ne', hs.ne']
    ring_nf; rw [Real.sq_sqrt hs.le]; ring
  have hcomp_eq : ∀ w ∈ Set.Ici a, q (φ w) * φ' w =
      (2 * Real.exp (1 / (4 * s)) / s) * (w * Real.exp (-w ^ 2)) +
        (s ^ (-(3 : ℝ) / 2) * Real.exp (1 / (4 * s))) * Real.exp (-w ^ 2) := fun w hw ↦ by
    have hw_nonneg : 0 ≤ w / Real.sqrt s + 1 / (2 * s) := by
      have ha_eq : a = -(1 / (2 * s)) * Real.sqrt s := by
        simp only [a]; field_simp [hsqrt_pos.ne', hs.ne']; rw [Real.sq_sqrt hs.le]
      have hdiv := div_le_div_of_nonneg_right (show -(1 / (2 * s)) * Real.sqrt s ≤ w from
        ha_eq ▸ hw) hsqrt_pos.le
      rw [mul_div_cancel_right₀ _ hsqrt_pos.ne'] at hdiv; linarith
    have hq_φ : q (φ w) = Real.exp (1 / (4 * s)) * Real.exp (-w ^ 2) := by
      simp only [q]
      rw [sqrt_sub_mul_eq_complete_square hs (sq_nonneg _), Real.sqrt_sq hw_nonneg,
        add_sub_cancel_right, div_pow, Real.sq_sqrt hs.le,
        show s * (w ^ 2 / s) = w ^ 2 by field_simp [hs.ne'], sub_eq_add_neg, Real.exp_add]
    rw [hq_φ]; simp only [φ']; ring
  have hterm1_int : Integrable (fun w : ℝ ↦ (2 * Real.exp (1 / (4 * s)) / s) *
      (w * Real.exp (-w ^ 2))) :=
    ((integrable_mul_exp_neg_mul_sq one_pos).congr
      (Eventually.of_forall fun _ ↦ by simp)).const_mul _
  have hterm2_int : Integrable (fun w : ℝ ↦ (s ^ (-(3 : ℝ) / 2) * Real.exp (1 / (4 * s))) *
      Real.exp (-w ^ 2)) :=
    ((integrable_exp_neg_mul_sq one_pos).congr (Eventually.of_forall fun _ ↦ by simp)).const_mul _
  have hq_int1 : IntegrableOn q (φ '' Set.Ici a) := by
    rw [hφ_img, integrableOn_Ici_iff_integrableOn_Ioi]; exact integrableOn_q_Ioi hs
  have hq_int2 : IntegrableOn (fun w ↦ (q ∘ φ) w * φ' w) (Set.Ici a) :=
    (hterm1_int.add hterm2_int).integrableOn.congr_fun (fun w hw ↦ (hcomp_eq w hw).symm)
      measurableSet_Ici
  have hφ_tend : Tendsto φ atTop atTop := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
    ((tendsto_id.atTop_div_const hsqrt_pos).atTop_add tendsto_const_nhds)
  have hsub := integral_comp_mul_deriv_Ioi
    (by fun_prop : ContinuousOn φ (Set.Ici a))
    hφ_tend hφ_deriv (Real.continuous_exp.comp
      (Real.continuous_sqrt.sub (continuous_const.mul continuous_id))).continuousOn hq_int1 hq_int2
  change (∫ w in Set.Ioi a, (q ∘ φ) w * φ' w) = ∫ u in Set.Ioi (φ a), q u at hsub
  rw [hφ_a] at hsub
  change ∫ u in Set.Ioi (0 : ℝ), q u = _
  have hcongr : ∫ w in Set.Ioi a, (q ∘ φ) w * φ' w =
      ∫ w in Set.Ioi a,
        (2 * Real.exp (1 / (4 * s)) / s) * (w * Real.exp (-w ^ 2)) +
          (s ^ (-(3 : ℝ) / 2) * Real.exp (1 / (4 * s))) * Real.exp (-w ^ 2) :=
    setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ hcomp_eq w hw.le
  rw [← hsub, hcongr,
    integral_add hterm1_int.integrableOn hterm2_int.integrableOn, integral_const_mul,
    integral_const_mul, integral_Ioi_mul_exp_neg_sq a]
  have ha_sq : -a ^ 2 = -(1 / (4 * s)) := by
    simp only [a]; rw [neg_sq, div_pow, one_pow, mul_pow, Real.sq_sqrt hs.le]; ring
  rw [ha_sq]
  have hmul : Real.exp (1 / (4 * s)) * Real.exp (-(1 / (4 * s))) = 1 := by
    rw [← Real.exp_add]; simp
  rw [show (2 * Real.exp (1 / (4 * s)) / s) * ((1 / 2) * Real.exp (-(1 / (4 * s)))) =
      s⁻¹ * (Real.exp (1 / (4 * s)) * Real.exp (-(1 / (4 * s)))) by ring, hmul, mul_one]

/-- Full-sum asymptotic equivalence `f(exp (-s)) ~ √π s^{-3/2} exp(1/(4s))` as `s ↓ 0`
(`L788–790`). -/
theorem hardyExample_isEquivalent :
    (fun s : ℝ ↦ (hardyExample (Real.exp (-s) : ℂ)).re) ~[𝓝[>] (0 : ℝ)]
      fun s ↦ Real.sqrt Real.pi * s ^ (-(3 : ℝ) / 2) * Real.exp (1 / (4 * s)) := by
  let R : ℝ → ℝ := fun s ↦ Real.sqrt Real.pi * s ^ (-(3 : ℝ) / 2) * Real.exp (1 / (4 * s))
  let I : ℝ → ℝ := fun s ↦ ∫ u in Set.Ioi (0 : ℝ), Real.exp (Real.sqrt u - s * u)
  let G : ℝ → ℝ := fun s ↦ ∫ w in Set.Ioi (-(1 / (2 * Real.sqrt s))), Real.exp (-w ^ 2)
  have hG_tend : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt Real.pi)) := by
    rw [← (by simpa using integral_gaussian (1 : ℝ) :
      ∫ w : ℝ, Real.exp (-w ^ 2) = Real.sqrt Real.pi)]
    have hbound_int : Integrable (fun w : ℝ ↦ Real.exp (-w ^ 2)) :=
      (integrable_exp_neg_mul_sq one_pos).congr (Eventually.of_forall fun _ ↦ by simp)
    have hdom : Tendsto (fun s : ℝ ↦ ∫ w : ℝ, Set.indicator
        (Set.Ioi (-(1 / (2 * Real.sqrt s)))) (fun w : ℝ ↦ Real.exp (-w ^ 2)) w)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ w : ℝ, Real.exp (-w ^ 2))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun w : ℝ ↦ Real.exp (-w ^ 2))
        (Eventually.of_forall fun _ ↦ hbound_int.aestronglyMeasurable.indicator measurableSet_Ioi)
        (Eventually.of_forall fun s ↦ ae_of_all _ fun w ↦ by
          rw [Set.indicator_apply]
          split_ifs
          · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          · simp [(Real.exp_pos _).le])
        hbound_int (ae_of_all _ fun w ↦ ?_)
      have ha_bot : Tendsto (fun s : ℝ ↦ -(1 / (2 * Real.sqrt s))) (𝓝[>] (0 : ℝ)) atBot := by
        rw [tendsto_neg_atBot_iff]
        have hsqrt0 : Tendsto (fun s : ℝ ↦ 2 * Real.sqrt s) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
          tendsto_nhdsWithin_iff.mpr ⟨by
            have hc : Tendsto (fun s : ℝ ↦ 2 * Real.sqrt s) (𝓝 (0 : ℝ)) (𝓝 0) := by
              simpa using (Real.continuous_sqrt.tendsto 0).const_mul 2
            exact hc.mono_left nhdsWithin_le_nhds,
            by
              filter_upwards [self_mem_nhdsWithin] with s hs
              exact mul_pos two_pos (Real.sqrt_pos.mpr hs)⟩
        exact (tendsto_inv_nhdsGT_zero.comp hsqrt0).congr fun s ↦ by simp [one_div]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ha_bot.eventually (eventually_lt_atBot w)] with s hs
      exact (Set.indicator_of_mem (Set.mem_Ioi.mpr hs) (fun w : ℝ ↦ Real.exp (-w ^ 2))).symm
    exact hdom.congr fun s ↦ by simp only [G]; rw [integral_indicator measurableSet_Ioi]
  have hratio_tend : Tendsto (fun s : ℝ ↦ (hardyExample (Real.exp (-s) : ℂ)).re / R s)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hsqrt_pi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hR_pos : ∀ s : ℝ, 0 < s → 0 < R s := fun s hs ↦ by simp only [R]; positivity
    have h1 : Tendsto (fun s : ℝ ↦ ((hardyExample (Real.exp (-s) : ℂ)).re - I s) / R s)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have habs : Tendsto (fun s : ℝ ↦ (2 / Real.sqrt Real.pi) * s ^ ((3 : ℝ) / 2))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc : Tendsto (fun s : ℝ ↦ (2 / Real.sqrt Real.pi) * s ^ ((3 : ℝ) / 2))
            (𝓝 (0 : ℝ)) (𝓝 0) := by
          simpa [Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0)] using
            ((by fun_prop : Continuous fun s : ℝ ↦
              (2 / Real.sqrt Real.pi) * s ^ ((3 : ℝ) / 2)).tendsto 0)
        exact hc.mono_left nhdsWithin_le_nhds
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds habs (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hR_pos s hs)]
      refine (div_le_div_of_nonneg_right (sum_integral_comparison hs) (hR_pos s hs).le).trans_eq ?_
      have hmul : s ^ (-(3 : ℝ) / 2) * s ^ ((3 : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add hs]; norm_num
      have hinv : (s ^ (-(3 : ℝ) / 2))⁻¹ = s ^ ((3 : ℝ) / 2) :=
        (eq_inv_of_mul_eq_one_right hmul).symm
      simp only [R]
      rw [div_eq_mul_inv, mul_inv, mul_inv, hinv]
      have hexp_ne : Real.exp (1 / (4 * s)) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hsqrt_pi_pos.ne', hexp_ne]
    have h2 : Tendsto (fun s : ℝ ↦ s⁻¹ / R s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hsqrt_t : Tendsto (fun s : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * Real.sqrt s)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc : Tendsto (fun s : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * Real.sqrt s) (𝓝 (0 : ℝ)) (𝓝 0) := by
          simpa using (Real.continuous_sqrt.tendsto 0).const_mul (Real.sqrt Real.pi)⁻¹
        exact hc.mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_t ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        exact div_nonneg (inv_nonneg.mpr hs.le) (hR_pos s hs).le
      · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        have hexp_ge1 : 1 ≤ Real.exp (1 / (4 * s)) := Real.one_le_exp (by positivity)
        have hpos_den : 0 < Real.sqrt Real.pi * s ^ (-(3 : ℝ) / 2) * 1 := by positivity
        refine (div_le_div_of_nonneg_left (inv_nonneg.mpr hs.le) hpos_den
          (mul_le_mul_of_nonneg_left hexp_ge1 (by positivity))).trans_eq ?_
        rw [mul_one, rpow_neg_three_halves hs]
        field_simp [hsqrt_pi_pos.ne', hs.ne']
    have h3 : Tendsto (fun s : ℝ ↦ G s / Real.sqrt Real.pi) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa [div_self hsqrt_pi_pos.ne'] using hG_tend.div_const (Real.sqrt Real.pi)
    have hsum : Tendsto (fun s : ℝ ↦ ((hardyExample (Real.exp (-s) : ℂ)).re - I s) / R s +
        s⁻¹ / R s + G s / Real.sqrt Real.pi) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa only [zero_add] using (h1.add h2).add h3
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have hIq : I s = s⁻¹ + s ^ (-(3 : ℝ) / 2) * Real.exp (1 / (4 * s)) * G s := integral_q_eq hs
    have hG_div : G s / Real.sqrt Real.pi =
        (s ^ (-(3 : ℝ) / 2) * Real.exp (1 / (4 * s)) * G s) / R s := by
      simp only [R]
      have hexp_ne : Real.exp (1 / (4 * s)) ≠ 0 := (Real.exp_pos _).ne'
      have hs_ne : s ^ (-(3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
      field_simp [hsqrt_pi_pos.ne', hexp_ne, hs_ne]
    rw [hG_div, ← add_div, ← add_div, add_assoc ((hardyExample _).re - I s), ← hIq]
    ring
  exact Asymptotics.isEquivalent_of_tendsto_one hratio_tend

/-! ### 3. Proposition `prop:sharpness` (`eq:sharp_count`) -/

private lemma tendsto_one_sub_nhdsLT_one :
    Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝 (1 : ℝ)) (𝓝 0) := by
      simpa using (by fun_prop : Continuous fun t : ℝ ↦ 1 - t).tendsto 1
    exact hc.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht; exact sub_pos.mpr ht

/-- Exact asymptotic for `M(hardyExample, t)` as `t ↑ 1` (`eq:sharp_count`, L738–740):
`M(f, t) ~ 2 √π A(t) √(log A(t))` along `𝓝[<] 1`. -/
theorem diskMaxModulus_hardyExample_isEquivalent :
    (fun t : ℝ ↦ diskMaxModulus hardyExample t) ~[𝓝[<] (1 : ℝ)]
      fun t ↦ 2 * Real.sqrt Real.pi * normGrowthCoeff hardyExample t *
        Real.sqrt (Real.log (normGrowthCoeff hardyExample t)) := by
  have hlog_A :
      (fun s : ℝ ↦ Real.log (normGrowthCoeff hardyExample (Real.exp (-s)))) ~[𝓝[>] (0 : ℝ)]
        fun s ↦ 1 / (4 * s) := by
    have h1 : Tendsto (fun s : ℝ ↦ 4 * s * Real.log (maxTerm hardyExample (Real.exp (-s))))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hlow : Tendsto (fun s : ℝ ↦ 1 - 4 * s ^ 4) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have hc : Tendsto (fun s : ℝ ↦ 1 - 4 * s ^ 4) (𝓝 (0 : ℝ)) (𝓝 1) := by
          simpa using (by fun_prop : Continuous fun s : ℝ ↦ 1 - 4 * s ^ 4).tendsto 0
        exact hc.mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        have h := mul_le_mul_of_nonneg_left (maxTerm_hardyExample_bounds hs).1
          (by positivity : 0 ≤ 4 * s)
        have heq : 4 * s * (1 / (4 * s) - s ^ 3) = 1 - 4 * s ^ 4 := by field_simp [hs.ne']
        linarith
      · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        have h := mul_le_mul_of_nonneg_left (maxTerm_hardyExample_bounds hs).2
          (by positivity : 0 ≤ 4 * s)
        have heq : 4 * s * (1 / (4 * s)) = 1 := by field_simp [hs.ne']
        linarith
    have h2 : Tendsto (fun s : ℝ ↦ 4 * s * Real.log (1 - Real.exp (-s))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hlog_div : Tendsto (fun s : ℝ ↦ Real.log ((1 - Real.exp (-s)) / s))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa [Function.comp_def] using
          (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_one_sub_exp_neg_div
      have hs0 : Tendsto (fun s : ℝ ↦ 4 * s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc : Tendsto (fun s : ℝ ↦ 4 * s) (𝓝 (0 : ℝ)) (𝓝 0) := by
          simpa using (by fun_prop : Continuous fun s : ℝ ↦ 4 * s).tendsto 0
        exact hc.mono_left nhdsWithin_le_nhds
      have hs_log_s : Tendsto (fun s : ℝ ↦ s * Real.log s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        refine (isLittleO_log_rpow_nhdsGT_zero
          (by norm_num : (-1 : ℝ) < 0)).tendsto_div_nhds_zero.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s _
        rw [Real.rpow_neg_one, div_inv_eq_mul, mul_comm]
      have h1_part : Tendsto (fun s : ℝ ↦ 4 * s * Real.log ((1 - Real.exp (-s)) / s))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by simpa using hs0.mul hlog_div
      have h2_part : Tendsto (fun s : ℝ ↦ 4 * (s * Real.log s)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hs_log_s
      have hsum : Tendsto (fun s : ℝ ↦ 4 * s * Real.log ((1 - Real.exp (-s)) / s) +
          4 * (s * Real.log s)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using h1_part.add h2_part
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      have hden : 0 < 1 - Real.exp (-s) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
      rw [Real.log_div hden.ne' hs.ne']; ring
    have hdiff : Tendsto (fun s : ℝ ↦ 4 * s * Real.log (maxTerm hardyExample (Real.exp (-s))) -
        4 * s * Real.log (1 - Real.exp (-s))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa using h1.sub h2
    refine Asymptotics.isEquivalent_of_tendsto_one (hdiff.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    dsimp only [Pi.div_apply]
    have hden : 0 < 1 - Real.exp (-s) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
    rw [normGrowthCoeff_def, Real.log_div (hardyExample_maxTerm_pos hs).ne' hden.ne']
    field_simp [hs.ne']
  have hsqrt_log_A :
      (fun s : ℝ ↦ Real.sqrt (Real.log (normGrowthCoeff hardyExample (Real.exp (-s)))))
        ~[𝓝[>] (0 : ℝ)] fun s ↦ Real.sqrt (1 / (4 * s)) := by
    have hdiv_tend := (Asymptotics.isEquivalent_iff_tendsto_one (by
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      exact one_div_ne_zero (by positivity))).mp hlog_A
    have hsqrt_tend : Tendsto (fun s : ℝ ↦
        Real.sqrt (Real.log (normGrowthCoeff hardyExample (Real.exp (-s))) / (1 / (4 * s))))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp hdiv_tend
    refine Asymptotics.isEquivalent_of_tendsto_one (hsqrt_tend.congr' ?_)
    filter_upwards [hdiv_tend.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      self_mem_nhdsWithin] with s hs_gt (hs_pos : 0 < s)
    have h4s : 0 < 1 / (4 * s) := one_div_pos.mpr (by positivity)
    have hlog_nn : 0 ≤ Real.log (normGrowthCoeff hardyExample (Real.exp (-s))) :=
      ((div_pos_iff_of_pos_right h4s).mp (lt_trans (by norm_num) hs_gt)).le
    exact Real.sqrt_div hlog_nn _
  have hrhs_s :
      (fun s : ℝ ↦ 2 * Real.sqrt Real.pi * normGrowthCoeff hardyExample (Real.exp (-s)) *
        Real.sqrt (Real.log (normGrowthCoeff hardyExample (Real.exp (-s))))) ~[𝓝[>] (0 : ℝ)]
      fun s ↦ Real.sqrt Real.pi * s ^ (-(3 : ℝ) / 2) * Real.exp (1 / (4 * s)) := by
    refine ((Asymptotics.IsEquivalent.refl.mul
      normGrowthCoeff_hardyExample_isEquivalent).mul hsqrt_log_A).congr_right ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    dsimp only [Pi.mul_apply]
    have hsqrt_4s : Real.sqrt (1 / (4 * s)) = 1 / (2 * Real.sqrt s) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt_4s, rpow_neg_three_halves hs]
    field_simp [hs.ne', (Real.sqrt_pos.mpr hs).ne']
  have hlhs_s : (fun s : ℝ ↦ diskMaxModulus hardyExample (Real.exp (-s))) ~[𝓝[>] (0 : ℝ)]
      fun s ↦ Real.sqrt Real.pi * s ^ (-(3 : ℝ) / 2) * Real.exp (1 / (4 * s)) := by
    refine hardyExample_isEquivalent.congr_left ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (diskMaxModulus_hardyExample (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))).symm
  have hs_tend : Tendsto (fun t : ℝ ↦ -Real.log t) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Tendsto (fun t : ℝ ↦ -Real.log t) (𝓝 (1 : ℝ)) (𝓝 0) := by
        simpa using (Real.continuousAt_log one_ne_zero).tendsto.neg
      exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      exact neg_pos.mpr (Real.log_neg ht.1 ht.2)
  have hcomp := (hlhs_s.trans hrhs_s.symm).comp_tendsto hs_tend
  refine (hcomp.congr_left ?_).congr_right ?_ <;>
    (filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
     simp only [Function.comp_apply, neg_neg, Real.exp_log ht.1])

/-- For `0 ≤ a < 1`, the open interval `(a, 1)` has infinite logarithmic measure. -/
theorem diskLogMeasure_Ioo_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    diskLogMeasure (Set.Ioo a 1) = ⊤ := by
  by_contra hne
  let M : ℝ := (diskLogMeasure (Set.Ioo a 1)).toReal
  have hlim : Tendsto (fun b : ℝ ↦ Real.log ((1 - a) / (1 - b))) (𝓝[<] (1 : ℝ)) atTop :=
    Real.tendsto_log_atTop.comp <| (Tendsto.const_mul_atTop (sub_pos.mpr ha1)
      (tendsto_inv_nhdsGT_zero.comp tendsto_one_sub_nhdsLT_one)).congr fun b ↦ by
      simp [div_eq_mul_inv]
  have hev_mem : ∀ᶠ b in 𝓝[<] (1 : ℝ), b ∈ Set.Ioo a 1 := Ioo_mem_nhdsLT ha1
  obtain ⟨b, hb, hM⟩ := (hev_mem.and (hlim.eventually (eventually_gt_atTop M))).exists
  have hmeas_eq : diskLogMeasure (Set.Ioo a b) = ENNReal.ofReal (Real.log ((1 - a) / (1 - b))) := by
    have hinter₁ : Set.Ioo a b ∩ Set.Ico (0 : ℝ) 1 = Set.Ioo a b :=
      Set.inter_eq_left.mpr fun _ ht ↦ ⟨ha0.trans ht.1.le, ht.2.trans hb.2⟩
    have hinter₂ : Set.Ico a b ∩ Set.Ico (0 : ℝ) 1 = Set.Ico a b :=
      Set.inter_eq_left.mpr fun _ ht ↦ ⟨ha0.trans ht.1, ht.2.trans hb.2⟩
    rw [← diskLogMeasure_Ico ha0 hb.1.le hb.2, diskLogMeasure_apply measurableSet_Ioo,
      diskLogMeasure_apply measurableSet_Ico, hinter₁, hinter₂]
    exact MeasureTheory.setLIntegral_congr Ioo_ae_eq_Ico
  have hle : diskLogMeasure (Set.Ioo a b) ≤ diskLogMeasure (Set.Ioo a 1) :=
    measure_mono (Set.Ioo_subset_Ioo_right hb.2.le)
  rw [hmeas_eq] at hle
  have hlog_nn : 0 ≤ Real.log ((1 - a) / (1 - b)) :=
    Real.log_nonneg ((one_le_div (sub_pos.mpr hb.2)).mpr (by linarith [hb.1]))
  have hto := ENNReal.toReal_mono hne hle
  rw [ENNReal.toReal_ofReal hlog_nn] at hto
  linarith

private lemma absurd_hasFiniteLogMeasure_of_eventually_fail {E : Set ℝ} (hE : HasFiniteLogMeasure E)
    {P : ℝ → Prop} (hfail : ∀ᶠ t in 𝓝[<] (1 : ℝ), P t)
    (hcontra : ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ E, ¬ P t) : False := by
  have hev_mem : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (hev_mem.and hfail))
  let t₂ : ℝ := max 0 (1 - δ / 2)
  have ht₂_0 : 0 ≤ t₂ := le_max_left 0 _
  have ht₂_lt : t₂ < 1 := max_lt zero_lt_one (by linarith)
  have hsub_E : Set.Ioo t₂ 1 ⊆ E := fun t ht ↦ by
    have hdist : dist t 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2), neg_sub]
      have hge : 1 - δ / 2 ≤ t := (le_max_right 0 _).trans ht.1.le
      linarith
    obtain ⟨ht01, hp⟩ := hδ hdist ht.2
    by_contra htE
    exact hcontra t ⟨ht01, htE⟩ hp
  have hle : diskLogMeasure (Set.Ioo t₂ 1) ≤ diskLogMeasure E := measure_mono hsub_E
  rw [diskLogMeasure_Ioo_one ht₂_0 ht₂_lt, top_le_iff] at hle
  exact hE.2.2.ne hle

/-- No universal power exponent `β < 1 / 2` can hold outside a set of finite logarithmic measure
(`prop:sharpness`, L741, L798–799). -/
theorem no_disk_power_exponent_lt_half {β : ℝ} (hβ : β < (1 : ℝ) / 2) (C : ℝ) :
    ¬ ∃ E : Set ℝ, HasFiniteLogMeasure E ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ E,
        diskMaxModulus hardyExample t ≤
          C * normGrowthCoeff hardyExample t * (Real.log (normGrowthCoeff hardyExample t)) ^ β := by
  rintro ⟨E, hE, hbound⟩
  have hne : ∃ k : ℕ, taylorCoeffAtZero hardyExample k ≠ 0 := by
    refine ⟨0, ?_⟩
    rw [taylorCoeffAtZero_hardyExample 0]
    simp
  have hA_top : Tendsto (normGrowthCoeff hardyExample) (𝓝[<] (1 : ℝ)) atTop :=
    tendsto_normGrowthCoeff_atTop differentiableOn_hardyExample hne
  have hlogA_top : Tendsto (fun t : ℝ ↦ Real.log (normGrowthCoeff hardyExample t))
      (𝓝[<] (1 : ℝ)) atTop := Real.tendsto_log_atTop.comp hA_top
  have hev_A_pos := hA_top.eventually (eventually_gt_atTop 0)
  have hev_log_pos := hlogA_top.eventually (eventually_gt_atTop 0)
  have h1 : Tendsto (fun t : ℝ ↦ diskMaxModulus hardyExample t /
      (2 * Real.sqrt Real.pi * normGrowthCoeff hardyExample t *
        Real.sqrt (Real.log (normGrowthCoeff hardyExample t)))) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp diskMaxModulus_hardyExample_isEquivalent
    filter_upwards [hev_A_pos, hev_log_pos] with t hA hL
    have : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have : 0 < Real.sqrt (Real.log (normGrowthCoeff hardyExample t)) := Real.sqrt_pos.mpr hL
    positivity
  have h2 : Tendsto (fun t : ℝ ↦ 2 * Real.sqrt Real.pi *
      (Real.log (normGrowthCoeff hardyExample t)) ^ ((1 : ℝ) / 2 - β)) (𝓝[<] (1 : ℝ)) atTop :=
    Tendsto.const_mul_atTop (mul_pos two_pos (Real.sqrt_pos.mpr Real.pi_pos))
      ((tendsto_rpow_atTop (sub_pos.mpr hβ)).comp hlogA_top)
  have hratio_top : Tendsto (fun t : ℝ ↦ diskMaxModulus hardyExample t /
      (normGrowthCoeff hardyExample t * (Real.log (normGrowthCoeff hardyExample t)) ^ β))
      (𝓝[<] (1 : ℝ)) atTop := by
    refine (h1.pos_mul_atTop one_pos h2).congr' ?_
    filter_upwards [hev_A_pos, hev_log_pos] with t hA hL
    rw [Real.sqrt_eq_rpow (Real.log (normGrowthCoeff hardyExample t)), Real.rpow_sub hL]
    have hsq_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hr1 : 0 < (Real.log (normGrowthCoeff hardyExample t)) ^ ((1 : ℝ) / 2) :=
      Real.rpow_pos_of_pos hL _
    have hr2 : 0 < (Real.log (normGrowthCoeff hardyExample t)) ^ β := Real.rpow_pos_of_pos hL _
    field_simp [hA.ne', hsq_pos.ne', hr1.ne', hr2.ne']
  have hev_fail : ∀ᶠ t in 𝓝[<] (1 : ℝ),
      C * normGrowthCoeff hardyExample t * (Real.log (normGrowthCoeff hardyExample t)) ^ β <
        diskMaxModulus hardyExample t := by
    filter_upwards [hratio_top.eventually (eventually_gt_atTop C), hev_A_pos, hev_log_pos]
      with t ht hA hL
    have hden_pos : 0 < normGrowthCoeff hardyExample t *
        (Real.log (normGrowthCoeff hardyExample t)) ^ β := mul_pos hA (Real.rpow_pos_of_pos hL β)
    linarith [(lt_div_iff₀ hden_pos).mp ht]
  exact absurd_hasFiniteLogMeasure_of_eventually_fail hE hev_fail
    (fun t ht hlt ↦ not_le_of_gt hlt (hbound t ht))

/-- Remark (`wiman_valiron_finite_log_measure.tex:804-813`): from `eq:sharp_count`, `hardyExample`
satisfies `M(f, t) ≤ C * A(t) * √(log (A(t)))` for every `t` sufficiently close to `1`, without
additional iterated-logarithm factors. -/
theorem hardyExample_eventually_le_mul_sqrt_log :
    ∃ C > (0 : ℝ), ∃ t₁ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ t ∈ Set.Ioo t₁ 1,
        1 < normGrowthCoeff hardyExample t ∧
        0 < Real.log (normGrowthCoeff hardyExample t) ∧
        diskMaxModulus hardyExample t ≤
          C * normGrowthCoeff hardyExample t *
            Real.sqrt (Real.log (normGrowthCoeff hardyExample t)) := by
  have hne : ∃ k : ℕ, taylorCoeffAtZero hardyExample k ≠ 0 := by
    refine ⟨0, ?_⟩
    rw [taylorCoeffAtZero_hardyExample 0]
    simp
  have hA_top : Tendsto (normGrowthCoeff hardyExample) (𝓝[<] (1 : ℝ)) atTop :=
    tendsto_normGrowthCoeff_atTop differentiableOn_hardyExample hne
  have hlogA_top : Tendsto (fun t : ℝ ↦ Real.log (normGrowthCoeff hardyExample t))
      (𝓝[<] (1 : ℝ)) atTop := Real.tendsto_log_atTop.comp hA_top
  have hev_A_gt1 := hA_top.eventually (eventually_gt_atTop (1 : ℝ))
  have hev_log_pos := hlogA_top.eventually (eventually_gt_atTop (0 : ℝ))
  have h1 : Tendsto (fun t : ℝ ↦ diskMaxModulus hardyExample t /
      (2 * Real.sqrt Real.pi * normGrowthCoeff hardyExample t *
        Real.sqrt (Real.log (normGrowthCoeff hardyExample t)))) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp diskMaxModulus_hardyExample_isEquivalent
    filter_upwards [hev_A_gt1, hev_log_pos] with t hA hL
    have hA_pos : 0 < normGrowthCoeff hardyExample t := zero_lt_one.trans hA
    have hsq_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hlog_sq_pos : 0 < Real.sqrt (Real.log (normGrowthCoeff hardyExample t)) :=
      Real.sqrt_pos.mpr hL
    positivity
  have hev : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ),
      1 < normGrowthCoeff hardyExample t ∧
      0 < Real.log (normGrowthCoeff hardyExample t) ∧
      diskMaxModulus hardyExample t ≤
        (4 * Real.sqrt Real.pi) * normGrowthCoeff hardyExample t *
          Real.sqrt (Real.log (normGrowthCoeff hardyExample t)) := by
    filter_upwards [h1.eventually (eventually_le_nhds (by norm_num : (1 : ℝ) < 2)),
      hev_A_gt1, hev_log_pos] with t hratio hA hL
    have hA_pos : 0 < normGrowthCoeff hardyExample t := zero_lt_one.trans hA
    have hsq_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hlog_sq_pos : 0 < Real.sqrt (Real.log (normGrowthCoeff hardyExample t)) :=
      Real.sqrt_pos.mpr hL
    have hden_pos : 0 < 2 * Real.sqrt Real.pi * normGrowthCoeff hardyExample t *
        Real.sqrt (Real.log (normGrowthCoeff hardyExample t)) := by positivity
    have hbd := (div_le_iff₀ hden_pos).mp hratio
    refine ⟨hA, hL, hbd.trans_eq (by ring)⟩
  obtain ⟨t₁', ht₁'_lt, ht₁'_ev⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' zero_lt_one).mp hev
  let t₁ : ℝ := max t₁' (1 / 2)
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le (by norm_num) (le_max_right t₁' _)
  have ht₁_lt : t₁ < 1 := max_lt ht₁'_lt (by norm_num)
  refine ⟨4 * Real.sqrt Real.pi, by positivity, t₁, ⟨ht₁_pos, ht₁_lt⟩, fun t ht ↦ ?_⟩
  exact ht₁'_ev ⟨(le_max_left t₁' _).trans_lt ht.1, ht.2⟩

/-! ### 4. Necessity of the boundary factor `(1 - t)⁻¹` -/

/-- The Koebe/geometric function `f(z) = (1 - z)⁻¹` on the unit disk (`L66–68, L802`). -/
noncomputable def geomUnitDisk (z : ℂ) : ℂ :=
  (1 - z)⁻¹

/-- Definitional formula for `geomUnitDisk`. -/
theorem geomUnitDisk_def : geomUnitDisk = fun z : ℂ ↦ (1 - z)⁻¹ := by rfl

/-- Evaluation formula for `geomUnitDisk`. -/
@[simp, grind =]
theorem geomUnitDisk_apply (z : ℂ) : geomUnitDisk z = (1 - z)⁻¹ := by rfl

/-- `geomUnitDisk` is analytic on the open unit disk `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_geomUnitDisk :
    DifferentiableOn ℂ geomUnitDisk (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
  have hne : 1 - z ≠ 0 := fun h0 ↦ by
    have hnorm := mem_ball_zero_iff.mp hz
    rw [(sub_eq_zero.mp h0).symm, norm_one] at hnorm
    linarith
  exact (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).inv hne).differentiableWithinAt

/-- `geomUnitDisk` is unbounded on the open unit disk `Metric.ball (0 : ℂ) 1`. -/
theorem not_bddAbove_geomUnitDisk :
    ¬ BddAbove ((fun z ↦ ‖geomUnitDisk z‖) '' Metric.ball (0 : ℂ) 1) := by
  rintro ⟨M, hM⟩
  set N : ℝ := max M 0 + 2
  have hN_pos : 0 < N := by dsimp [N]; positivity
  set t : ℝ := 1 - 1 / N
  have ht0 : 0 ≤ t := by
    have : 1 / N ≤ 1 := div_le_one_of_le₀ (by dsimp [N]; linarith [le_max_right M 0]) hN_pos.le
    dsimp [t]; linarith
  have ht1 : t < 1 := by dsimp [t]; linarith [one_div_pos.mpr hN_pos]
  have hmem : (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht0]; exact ht1
  have hnorm : ‖geomUnitDisk (t : ℂ)‖ = N := by
    rw [geomUnitDisk_apply, norm_inv, show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr ht1).le]
    simp [t]
  have hbd : ‖geomUnitDisk (t : ℂ)‖ ≤ M := hM ⟨(t : ℂ), hmem, rfl⟩
  linarith [le_max_left M 0]

/-- Every Taylor coefficient of `geomUnitDisk` at `0` equals `1`. -/
theorem taylorCoeffAtZero_geomUnitDisk (k : ℕ) :
    taylorCoeffAtZero geomUnitDisk k = 1 := by
  refine taylorCoeffAtZero_eq_of_hasSum_on_ball (a := fun _ ↦ (1 : ℂ)) one_pos (fun z hz ↦ ?_) k
  simpa [geomUnitDisk_apply] using hasSum_geometric_of_norm_lt_one (mem_ball_zero_iff.mp hz)

/-- For `0 ≤ t < 1`, the maximum term of `geomUnitDisk` is `μ(geomUnitDisk, t) = 1`. -/
theorem maxTerm_geomUnitDisk {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    maxTerm geomUnitDisk t = 1 := by
  rw [maxTerm_def]
  have hbdd : BddAbove (Set.range fun k : ℕ ↦ ‖taylorCoeffAtZero geomUnitDisk k‖ * t ^ k) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [taylorCoeffAtZero_geomUnitDisk, norm_one, one_mul]
    exact pow_le_one₀ ht0 ht1.le
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun k ↦ ?_
    rw [taylorCoeffAtZero_geomUnitDisk, norm_one, one_mul]
    exact pow_le_one₀ ht0 ht1.le
  · have h0 : (1 : ℝ) = ‖taylorCoeffAtZero geomUnitDisk 0‖ * t ^ 0 := by
      rw [taylorCoeffAtZero_geomUnitDisk]; simp
    rw [h0]
    exact le_ciSup hbdd 0

/-- For `0 ≤ t < 1`, the maximum modulus of `geomUnitDisk` is `(1 - t)⁻¹`. -/
theorem diskMaxModulus_geomUnitDisk {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    diskMaxModulus geomUnitDisk t = (1 - t)⁻¹ := by
  have hsphere : ContinuousOn geomUnitDisk (Metric.sphere (0 : ℂ) t) :=
    differentiableOn_geomUnitDisk.continuousOn.mono
      (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball ht1))
  rw [diskMaxModulus_def]
  refine le_antisymm ?_ ?_
  · refine (Complex.circleMaxNorm_le_iff ht0 hsphere).mpr fun z hz ↦ ?_
    have hlow : 1 - t ≤ ‖1 - z‖ := by
      have h := norm_sub_norm_le (1 : ℂ) z
      rw [norm_one, mem_sphere_zero_iff_norm.mp hz] at h
      exact h
    rw [geomUnitDisk_apply, norm_inv]
    exact inv_anti₀ (sub_pos.mpr ht1) hlow
  · have htmem : (t : ℂ) ∈ Metric.sphere (0 : ℂ) t := by
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg ht0]
    have hnorm : ‖geomUnitDisk (t : ℂ)‖ = (1 - t)⁻¹ := by
      rw [geomUnitDisk_apply, norm_inv, show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr ht1).le]
    have hle := Complex.norm_le_circleMaxNorm hsphere htmem
    rwa [hnorm] at hle

/-- Necessity of `(1 - t)⁻¹` (`L802`): no bound
`M(geomUnitDisk, t) ≤ C * μ(geomUnitDisk, t) * (log A(t))^β` can hold outside a set of finite
logarithmic measure. -/
theorem no_bound_without_inv_one_sub (C β : ℝ) :
    ¬ ∃ E : Set ℝ, HasFiniteLogMeasure E ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ E,
        diskMaxModulus geomUnitDisk t ≤
          C * maxTerm geomUnitDisk t * (Real.log (normGrowthCoeff geomUnitDisk t)) ^ β := by
  rintro ⟨E, hE, hbound⟩
  have hlittle : (fun y : ℝ ↦ (Real.log y) ^ β) =o[atTop] fun y : ℝ ↦ y := by
    simpa using isLittleO_log_rpow_rpow_atTop β one_pos
  have hdiv_zero : Tendsto (fun y : ℝ ↦ C * (Real.log y) ^ β / y) atTop (𝓝 0) :=
    ((hlittle.const_mul_left C).tendsto_div_nhds_zero).congr fun _ ↦ by ring
  have hratio_zero : Tendsto (fun t : ℝ ↦ C * (Real.log ((1 - t)⁻¹)) ^ β / (1 - t)⁻¹)
      (𝓝[<] (1 : ℝ)) (𝓝 0) :=
    hdiv_zero.comp (tendsto_inv_nhdsGT_zero.comp tendsto_one_sub_nhdsLT_one)
  have hev_fail : ∀ᶠ t in 𝓝[<] (1 : ℝ), C * (Real.log ((1 - t)⁻¹)) ^ β < (1 - t)⁻¹ := by
    filter_upwards [hratio_zero.eventually (eventually_lt_nhds zero_lt_one),
      Ioo_mem_nhdsLT zero_lt_one] with t ht_lt ht01
    exact (div_lt_one (inv_pos.mpr (sub_pos.mpr ht01.2))).mp ht_lt
  refine absurd_hasFiniteLogMeasure_of_eventually_fail hE hev_fail fun t ht hlt ↦ ?_
  have hM_eq : diskMaxModulus geomUnitDisk t = (1 - t)⁻¹ :=
    diskMaxModulus_geomUnitDisk ht.1.1.le ht.1.2
  have hmu_eq : maxTerm geomUnitDisk t = 1 := maxTerm_geomUnitDisk ht.1.1.le ht.1.2
  have hA_eq : normGrowthCoeff geomUnitDisk t = (1 - t)⁻¹ := by
    rw [normGrowthCoeff_def, hmu_eq, one_div]
  have hbd := hbound t ht
  rw [hM_eq, hmu_eq, mul_one, hA_eq] at hbd
  exact not_le_of_gt hlt hbd

end Papers.arxiv_2609_28814
