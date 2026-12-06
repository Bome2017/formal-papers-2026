module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Johannes Hagel,
"Algebraic Detection of Tube Rupture via a Cubic Discriminant Criterion",
arXiv:2601.10736 (v1), https://arxiv.org/abs/2601.10736.
Original paper copyright (c) 2026 Johannes Hagel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2601_10736.BenchmarkTransitions

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Failure of Base-Period `2π` Sampling Due to Secular Phase Drift

Formalization of the non-periodicity and failure of integer-multiple `2π` stroboscopic sampling
for the second-order perturbative discriminant (`Section 4`, "Conclusions", lines 637--649) of
Johannes Hagel, *Algebraic Detection of Tube Rupture via a Cubic Discriminant Criterion*
(`arXiv:2601.10736v1`).

## Main declarations

- `Papers.arxiv_2601_10736.Dynamics.not_isTimePeriodic_benchmarkDisc`
- `Papers.arxiv_2601_10736.Dynamics.benchmarkDisc_not_two_pi_mul_periodic`
- `Papers.arxiv_2601_10736.Dynamics.benchmarkDisc_two_pi_nat_formula`
- `Papers.arxiv_2601_10736.Dynamics.benchmarkDisc_at_two_pi_nat_unbounded`
- `Papers.arxiv_2601_10736.Dynamics.benchmarkDisc_at_two_pi_nat_not_periodic`

## Source correspondence

From `paper4.tex` (`arXiv:2601.10736v1`, Section 4,
lines 637--649):
- Secular phase drift at second order destroys exact `T`-periodicity of the cubic discriminant
  and causes stroboscopic sampling at integer multiples of `2π` to fail over long integration
  times: `not_isTimePeriodic_benchmarkDisc`, `benchmarkDisc_not_two_pi_mul_periodic`,
  `benchmarkDisc_two_pi_nat_formula`, `benchmarkDisc_at_two_pi_nat_unbounded`,
  `benchmarkDisc_at_two_pi_nat_not_periodic`.
-/

public section

namespace Papers.arxiv_2601_10736.Dynamics

open scoped ContDiff

private lemma trig_even_quarter_pi_sec (m : ℕ) :
    let t : ℝ := (2 * (m : ℝ) + 1 / 4) * Real.pi
    Real.sin t = Real.sqrt 2 / 2 ∧
      Real.cos t = Real.sqrt 2 / 2 ∧
      Real.sin (2 * t) = 1 ∧
      Real.cos (2 * t) = 0 ∧
      Real.sin (3 * t) = Real.sqrt 2 / 2 ∧
      Real.cos (3 * t) = -(Real.sqrt 2 / 2) ∧
      Real.sin (4 * t) = 0 ∧
      Real.cos (4 * t) = -1 := by
  intro t
  have h1 : t = Real.pi / 4 + m * (2 * Real.pi) := by dsimp only [t]; ring
  have h2 : 2 * t = Real.pi / 2 + (2 * m : ℕ) * (2 * Real.pi) := by
    dsimp only [t]; push_cast; ring
  have h3 : 3 * t = (Real.pi - Real.pi / 4) + (3 * m : ℕ) * (2 * Real.pi) := by
    dsimp only [t]; push_cast; ring
  have h4 : 4 * t = Real.pi + (4 * m : ℕ) * (2 * Real.pi) := by
    dsimp only [t]; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_four]
  · rw [h1, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_four]
  · rw [h2, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  · rw [h2, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]
  · rw [h3, Real.sin_add_nat_mul_two_pi, Real.sin_pi_sub, Real.sin_pi_div_four]
  · rw [h3, Real.cos_add_nat_mul_two_pi, Real.cos_pi_sub, Real.cos_pi_div_four]
  · rw [h4, Real.sin_add_nat_mul_two_pi, Real.sin_pi]
  · rw [h4, Real.cos_add_nat_mul_two_pi, Real.cos_pi]

private lemma u_even_quarter_pi_eval_sec (m : ℕ) :
    let t : ℝ := (2 * (m : ℝ) + 1 / 4) * Real.pi
    let u := pertExponent 1 (8 / 100)
    u t = (8 / 100 : ℝ) * ((1 / 6 : ℝ) * Real.sqrt 2 - 1 / 6) +
        (8 / 100 : ℝ) ^ 2 * (-(7 / 288 : ℝ) - (1 / 72 : ℝ) * Real.sqrt 2 + (5 / 96 : ℝ) * t) ∧
      deriv u t = (8 / 100 : ℝ) * ((1 / 6 : ℝ) * Real.sqrt 2) +
        (8 / 100 : ℝ) ^ 2 * ((1 / 24 : ℝ) * Real.sqrt 2 - 23 / 288) ∧
      deriv^[2] u t = (8 / 100 : ℝ) * (-(1 / 6 : ℝ) * Real.sqrt 2 + 2 / 3) +
        (8 / 100 : ℝ) ^ 2 * (-(1 / 24 : ℝ) * Real.sqrt 2 + 1 / 9 - (5 / 24 : ℝ) * t) := by
  intro t u
  obtain ⟨hs1, hc1, hs2, hc2, hs3, hc3, hs4, hc4⟩ := trig_even_quarter_pi_sec m
  change Real.sin t = _ at hs1; change Real.cos t = _ at hc1
  change Real.sin (2 * t) = _ at hs2; change Real.cos (2 * t) = _ at hc2
  change Real.sin (3 * t) = _ at hs3; change Real.cos (3 * t) = _ at hc3
  change Real.sin (4 * t) = _ at hs4; change Real.cos (4 * t) = _ at hc4
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [u]; rw [pertExponent_def, rho1_one, rho2_one, rho1Core_def, rho2Core_def,
      hs1, hs2, hc1, hc2, hc3, hc4]; ring
  · dsimp only [u]; rw [deriv_pertExponent, deriv_rho1, deriv_rho2]
    simp only [Real.one_rpow, one_mul]
    rw [deriv_rho1Core, deriv_rho2Core, hs1, hs2, hs3, hs4, hc1, hc2]; ring
  · dsimp only [u]; rw [deriv2_pertExponent, deriv2_rho1, deriv2_rho2]
    simp only [Real.one_rpow, one_mul]
    rw [deriv2_rho1Core, deriv2_rho2Core, hs1, hs2, hc1, hc2, hc3, hc4]; ring

private lemma discr_asymp_bound {t y a b c d : ℝ}
    (hy_gt : 500 < y)
    (ht2_le : (1 / 90000 : ℝ) * t ^ 2 ≤ (1 / 16 : ℝ) * y)
    (ha_abs : |a| ≤ 3)
    (hb_gt : y ^ 2 < b) (hb_le : b ≤ (1 / 300 : ℝ) * t * y ^ 2)
    (hc_abs : |c| ≤ y)
    (hd_gt : (7 / 24 : ℝ) * y ≤ d) (hd_lt : d ≤ y) :
    18 * a * b * c * d - 4 * b ^ 3 * d + b ^ 2 * c ^ 2 -
      4 * a * c ^ 3 - 27 * a ^ 2 * d ^ 2 < -y := by
  have hy_pos : 0 < y := by linarith
  have hb_nn : 0 ≤ b := by linarith [sq_nonneg y]
  have hd_nn : 0 ≤ d := by linarith
  have hy_le_y7 : y ≤ y ^ 7 := by
    simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ y) (by decide : 1 ≤ 7)
  have h1 : 18 * a * b * c * d ≤ (1 / 16 : ℝ) * y ^ 7 := by
    have hb_le_y3 : b ≤ y ^ 3 := by
      have ht_le_y : (1 / 300 : ℝ) * t ≤ y := by nlinarith only [hy_gt, ht2_le]
      have hmul := mul_le_mul_of_nonneg_right ht_le_y (sq_nonneg y)
      have hpow : y * y ^ 2 = y ^ 3 := by ring
      linarith
    have habcd_abs : |a * b * c * d| ≤ 3 * y ^ 5 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hb_nn, abs_of_nonneg hd_nn]
      have h_ab : |a| * b ≤ 3 * y ^ 3 := mul_le_mul ha_abs hb_le_y3 hb_nn (by norm_num)
      have h_abc : |a| * b * |c| ≤ 3 * y ^ 3 * y :=
        mul_le_mul h_ab hc_abs (abs_nonneg c) (by positivity)
      have h_abcd : |a| * b * |c| * d ≤ 3 * y ^ 3 * y * y :=
        mul_le_mul h_abc hd_lt hd_nn (by positivity)
      have hring : 3 * y ^ 3 * y * y = 3 * y ^ 5 := by ring
      linarith
    have h1_le : 18 * a * b * c * d ≤ 54 * y ^ 5 := by
      have := (abs_le.mp habcd_abs).2; linarith
    have hy2_gt : (54 : ℝ) ≤ (1 / 16 : ℝ) * y ^ 2 := by nlinarith only [hy_gt]
    have hmul : 54 * y ^ 5 ≤ ((1 / 16 : ℝ) * y ^ 2) * y ^ 5 :=
      mul_le_mul_of_nonneg_right hy2_gt (by positivity)
    have hpow : ((1 / 16 : ℝ) * y ^ 2) * y ^ 5 = (1 / 16 : ℝ) * y ^ 7 := by ring
    linarith
  have h2 : -4 * b ^ 3 * d ≤ -(7 / 6 : ℝ) * y ^ 7 := by
    have hb3 : y ^ 6 ≤ b ^ 3 := by
      have h := pow_le_pow_left₀ (sq_nonneg y) hb_gt.le 3
      have hpow : (y ^ 2) ^ 3 = y ^ 6 := by ring
      linarith
    have hmul : 4 * y ^ 6 * ((7 / 24 : ℝ) * y) ≤ 4 * b ^ 3 * d :=
      mul_le_mul (by linarith) hd_gt (by positivity) (by positivity)
    have hring : 4 * y ^ 6 * ((7 / 24 : ℝ) * y) = (7 / 6 : ℝ) * y ^ 7 := by ring
    linarith
  have hbc : b ^ 2 * c ^ 2 ≤ (1 / 16 : ℝ) * y ^ 7 := by
    have hb2 : b ^ 2 ≤ ((1 / 300 : ℝ) * t * y ^ 2) ^ 2 := pow_le_pow_left₀ hb_nn hb_le 2
    have hc2 : c ^ 2 ≤ y ^ 2 := by
      rw [← sq_abs c]; exact pow_le_pow_left₀ (abs_nonneg c) hc_abs 2
    have hmul : b ^ 2 * c ^ 2 ≤ ((1 / 300 : ℝ) * t * y ^ 2) ^ 2 * y ^ 2 :=
      mul_le_mul hb2 hc2 (sq_nonneg c) (by positivity)
    have hring : ((1 / 300 : ℝ) * t * y ^ 2) ^ 2 * y ^ 2 =
        ((1 / 90000 : ℝ) * t ^ 2) * y ^ 6 := by ring
    have hmul2 : ((1 / 90000 : ℝ) * t ^ 2) * y ^ 6 ≤ ((1 / 16 : ℝ) * y) * y ^ 6 :=
      mul_le_mul_of_nonneg_right ht2_le (by positivity)
    have hring2 : ((1 / 16 : ℝ) * y) * y ^ 6 = (1 / 16 : ℝ) * y ^ 7 := by ring
    linarith
  have h3 : -4 * a * c ^ 3 ≤ (1 / 16 : ℝ) * y ^ 7 := by
    have hac3_abs : |a * c ^ 3| ≤ 3 * y ^ 3 := by
      rw [abs_mul, abs_pow]
      have hc3 : |c| ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ (abs_nonneg c) hc_abs 3
      exact mul_le_mul ha_abs hc3 (by positivity) (by norm_num)
    have h3_le : -4 * a * c ^ 3 ≤ 12 * y ^ 3 := by
      have := (abs_le.mp hac3_abs).1; linarith
    have hy4_gt : (12 : ℝ) ≤ (1 / 16 : ℝ) * y ^ 4 := by
      have hy2_gt : (500 : ℝ) ≤ y ^ 2 := by nlinarith only [hy_gt]
      nlinarith only [hy2_gt]
    have hmul : 12 * y ^ 3 ≤ ((1 / 16 : ℝ) * y ^ 4) * y ^ 3 :=
      mul_le_mul_of_nonneg_right hy4_gt (by positivity)
    have hpow : ((1 / 16 : ℝ) * y ^ 4) * y ^ 3 = (1 / 16 : ℝ) * y ^ 7 := by ring
    linarith
  have h4 : -27 * a ^ 2 * d ^ 2 ≤ 0 := by
    linarith [sq_nonneg (a * d), show -27 * a ^ 2 * d ^ 2 = -27 * (a * d) ^ 2 by ring]
  have hsum : 18 * a * b * c * d - 4 * b ^ 3 * d + b ^ 2 * c ^ 2 -
      4 * a * c ^ 3 - 27 * a ^ 2 * d ^ 2 ≤ -(47 / 48 : ℝ) * y ^ 7 := by
    have hcoeff : (1 / 16 : ℝ) * y ^ 7 + -(7 / 6) * y ^ 7 +
        (1 / 16) * y ^ 7 + (1 / 16) * y ^ 7 = -(47 / 48) * y ^ 7 := by ring
    linarith
  have hy2_le_y7 : y ^ 2 ≤ y ^ 7 := by
    simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ y) (by decide : 2 ≤ 7)
  have hdom : y < (47 / 48 : ℝ) * y ^ 7 := by nlinarith only [hy_gt, hy2_le_y7]
  linarith

/-- **Non-Periodicity of `benchmarkDisc` (`paper4.tex`, Section 4, lines 637--649)**:
retaining the full second-order oscillatory and secular terms destroys `T`-periodicity of the
cubic discriminant `t ↦ benchmarkDisc t`. -/
theorem not_isTimePeriodic_benchmarkDisc :
    ¬ IsTimePeriodic (fun q ↦ benchmarkDisc q.2.2) := by
  apply not_isTimePeriodic_of_unbounded 0 0
  · have hcd : ContDiff ℝ ⊤ (pertExponent 1 (8 / 100)) := contDiff_pertExponent 1 (8 / 100)
    have hu : Continuous (pertExponent 1 (8 / 100)) := hcd.continuous
    have hdu : Continuous (deriv (pertExponent 1 (8 / 100))) := hcd.continuous_deriv le_top
    have hd2u : Continuous (deriv^[2] (pertExponent 1 (8 / 100))) := by
      simpa [Function.iterate_succ_apply'] using
        (hcd.of_le (by norm_num : ((2 : WithTop ℕ∞) + 1) ≤ ⊤)).deriv'.continuous_deriv
          (by norm_num)
    rw [show benchmarkDisc = fun t ↦
      let u := pertExponent 1 (8 / 100)
      18 * (-(8 / 3 : ℝ) * Real.exp (-u t / 2)) *
          (-Real.exp (2 * u t) * ((deriv u t) ^ 2 + 2 * deriv^[2] u t + 4)) *
          (Real.exp (u t) * (-(8 / 100 : ℝ) * (deriv u t * Real.cos t + 2 * Real.sin t))) *
          ((1 / 625 : ℝ) * (Real.cos t) ^ 2 + (7 / 24 : ℝ) * Real.exp (u t)) -
        4 * (-Real.exp (2 * u t) * ((deriv u t) ^ 2 + 2 * deriv^[2] u t + 4)) ^ 3 *
          ((1 / 625 : ℝ) * (Real.cos t) ^ 2 + (7 / 24 : ℝ) * Real.exp (u t)) +
        (-Real.exp (2 * u t) * ((deriv u t) ^ 2 + 2 * deriv^[2] u t + 4)) ^ 2 *
          (Real.exp (u t) * (-(8 / 100 : ℝ) * (deriv u t * Real.cos t + 2 * Real.sin t))) ^ 2 -
        4 * (-(8 / 3 : ℝ) * Real.exp (-u t / 2)) *
          (Real.exp (u t) * (-(8 / 100 : ℝ) * (deriv u t * Real.cos t + 2 * Real.sin t))) ^ 3 -
        27 * (-(8 / 3 : ℝ) * Real.exp (-u t / 2)) ^ 2 *
          ((1 / 625 : ℝ) * (Real.cos t) ^ 2 + (7 / 24 : ℝ) * Real.exp (u t)) ^ 2
      from funext benchmarkDisc_formula]
    dsimp only
    fun_prop
  · intro M
    have hpi_gt : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
    have hpi_lt : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
    have hr2_gt : (141421 / 100000 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hr2_lt : Real.sqrt 2 < (141422 / 100000 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    let u := pertExponent 1 (8 / 100)
    have hdu_bound : ∀ m : ℕ,
        let t := (2 * (m : ℝ) + 1 / 4) * Real.pi
        |deriv u t| ≤ 1 / 10 := by
      intro m t
      obtain ⟨_, hdu_eq, _⟩ := u_even_quarter_pi_eval_sec m
      change deriv u t = _ at hdu_eq
      rw [hdu_eq, abs_le]
      constructor <;> linarith
    obtain ⟨m, hm⟩ := exists_nat_gt (|M| + 100000)
    set t : ℝ := (2 * (m : ℝ) + 1 / 4) * Real.pi
    have ht_eq : (2 * (m : ℝ) + 1 / 4) * Real.pi = t := rfl
    have hm_gt : (100000 : ℝ) < (m : ℝ) := by
      have : (0 : ℝ) ≤ |M| := abs_nonneg M
      linarith
    have ht_gt : (600000 : ℝ) < t := by dsimp only [t]; nlinarith
    have ht_gt_M : |M| + 100000 < t := by dsimp only [t]; nlinarith
    obtain ⟨hu_eq, _, hd2u_eq⟩ := u_even_quarter_pi_eval_sec m
    change u t = _ at hu_eq
    change deriv^[2] u t = _ at hd2u_eq
    rw [ht_eq] at hu_eq hd2u_eq
    have hu_gt : (1 / 3000 : ℝ) * t ≤ u t := by rw [hu_eq]; linarith
    have hu_ge_200 : (200 : ℝ) ≤ u t := by linarith
    have hu_pos : 0 < u t := by linarith
    have hd2u_lt : deriv^[2] u t ≤ -(1 / 800 : ℝ) * t := by rw [hd2u_eq]; linarith
    have hd2u_gt : -(1 / 600 : ℝ) * t ≤ deriv^[2] u t := by rw [hd2u_eq]; linarith
    set y : ℝ := Real.exp (u t)
    have hy_pos : 0 < y := Real.exp_pos _
    have hy_quart : (u t) ^ 4 / 24 ≤ y := by
      have hsum := Real.sum_le_exp_of_nonneg hu_pos.le 5
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
        div_one] at hsum
      have h0 : 0 ≤ (1 : ℝ) + u t := by linarith
      have h2 : 0 ≤ (u t) ^ 2 / 2 := by positivity
      have h3 : 0 ≤ (u t) ^ 3 / (Nat.factorial 3 : ℝ) := by positivity
      have h4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
      rw [h4] at hsum
      linarith
    have hy_gt_t2 : (1 / 5400 : ℝ) * t ^ 2 ≤ y := by
      have hu2_gt : (40000 : ℝ) ≤ (u t) ^ 2 := by nlinarith only [hu_ge_200]
      have hut2_gt : (1 / 9000000 : ℝ) * t ^ 2 ≤ (u t) ^ 2 := by nlinarith only [hu_gt, ht_gt]
      have hmul : (40000 : ℝ) * ((1 / 9000000 : ℝ) * t ^ 2) ≤ (u t) ^ 2 * (u t) ^ 2 :=
        mul_le_mul hu2_gt hut2_gt (by positivity) (by positivity)
      have hpow4 : (u t) ^ 4 = (u t) ^ 2 * (u t) ^ 2 := by ring
      linarith
    have hy_gt_500 : (500 : ℝ) < y := by nlinarith only [hy_gt_t2, ht_gt]
    have hy_gt_M : |M| + 500 < y := by nlinarith only [hy_gt_t2, ht_gt, ht_gt_M]
    have hdu_abs : |deriv u t| ≤ 1 / 10 := hdu_bound m
    have hdu_sq_le : (deriv u t) ^ 2 ≤ 1 / 100 := by
      have h1 := (abs_le.mp hdu_abs).1
      have h2 := (abs_le.mp hdu_abs).2
      nlinarith only [h1, h2]
    set B : ℝ := (deriv u t) ^ 2 + 2 * deriv^[2] u t + 4
    have hB_lt_neg1 : B < -1 := by dsimp only [B]; linarith
    have hnegB_le_t : -B ≤ (1 / 300 : ℝ) * t := by
      dsimp only [B]; linarith [sq_nonneg (deriv u t)]
    set e : ℝ := Real.exp (-u t / 2)
    have he_pos : 0 < e := Real.exp_pos _
    have he_le_one : e ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    set C : ℝ := -(8 / 100 : ℝ) * (deriv u t * Real.cos t + 2 * Real.sin t)
    have hC_abs : |C| ≤ 1 := by
      have h1 := Real.neg_one_le_cos t; have h1' := Real.cos_le_one t
      have h2 := Real.neg_one_le_sin t; have h2' := Real.sin_le_one t
      have hdu1 := (abs_le.mp hdu_abs).1; have hdu2 := (abs_le.mp hdu_abs).2
      dsimp only [C]; rw [abs_le]; constructor <;> nlinarith only [h1, h1', h2, h2', hdu1, hdu2]
    set a : ℝ := -(8 / 3 : ℝ) * e
    set b : ℝ := -y ^ 2 * B
    set c : ℝ := y * C
    set d : ℝ := (1 / 625 : ℝ) * (Real.cos t) ^ 2 + (7 / 24 : ℝ) * y
    have ha_abs : |a| ≤ 3 := by dsimp only [a]; rw [abs_le]; constructor <;> linarith
    have hb_gt_y2 : y ^ 2 < b := by
      have h1 : 1 < -B := by linarith
      have hm := mul_lt_mul_of_pos_right h1 (sq_pos_of_pos hy_pos)
      dsimp only [b]; linarith
    have hb_le_ty2 : b ≤ (1 / 300 : ℝ) * t * y ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hnegB_le_t (sq_nonneg y)
      dsimp only [b]; linarith
    have hc_abs : |c| ≤ y := by
      have h1 := (abs_le.mp hC_abs).1; have h2 := (abs_le.mp hC_abs).2
      dsimp only [c]; rw [abs_le]
      constructor <;> nlinarith only [h1, h2, hy_pos]
    have hd_gt : (7 / 24 : ℝ) * y ≤ d := by
      have : 0 ≤ (Real.cos t) ^ 2 := sq_nonneg _
      dsimp only [d]; linarith
    have hd_lt_y : d ≤ y := by
      have h1 := Real.neg_one_le_cos t; have h2 := Real.cos_le_one t
      have hcos2 : (Real.cos t) ^ 2 ≤ 1 := by nlinarith only [h1, h2]
      dsimp only [d]; linarith
    have hy2_eq : Real.exp (2 * u t) = y ^ 2 := by
      dsimp only [y]; rw [sq, ← Real.exp_add, two_mul]
    have hform := benchmarkDisc_formula t
    dsimp only at hform
    have hdisc_lt : benchmarkDisc t < -y := by
      rw [hform, hy2_eq]
      exact discr_asymp_bound hy_gt_500 (by linarith) ha_abs hb_gt_y2 hb_le_ty2 hc_abs hd_gt hd_lt_y
    refine ⟨t, ?_⟩
    have hM : M ≤ |M| := le_abs_self M
    have hdisc_neg : benchmarkDisc t < 0 := by linarith
    rw [abs_of_neg hdisc_neg]
    linarith

/-- **Failure of Integer-Multiple `2π` Sampling (`paper4.tex`, Section 4, lines 637--649)**:
for every nonzero natural number `m`, `benchmarkDisc` is not invariant under translation by
`2 * m * π`. -/
theorem benchmarkDisc_not_two_pi_mul_periodic {m : ℕ} (hm : m ≠ 0) :
    ∃ t : ℝ, benchmarkDisc (t + 2 * (m : ℝ) * Real.pi) ≠ benchmarkDisc t := by
  by_contra! hall
  apply not_isTimePeriodic_benchmarkDisc
  rw [isTimePeriodic_iff]
  refine ⟨2 * (m : ℝ) * Real.pi, ?_, fun _ _ t ↦ hall t⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hpi := Real.pi_pos
  positivity

private lemma trig_two_pi_nat_sec (n : ℕ) :
    let t : ℝ := 2 * (n : ℝ) * Real.pi
    Real.sin t = 0 ∧
      Real.cos t = 1 ∧
      Real.sin (2 * t) = 0 ∧
      Real.cos (2 * t) = 1 ∧
      Real.sin (3 * t) = 0 ∧
      Real.cos (3 * t) = 1 ∧
      Real.sin (4 * t) = 0 ∧
      Real.cos (4 * t) = 1 := by
  intro t
  have h1 : t = 0 + (n : ℕ) * (2 * Real.pi) := by dsimp only [t]; ring
  have h2 : 2 * t = 0 + (2 * n : ℕ) * (2 * Real.pi) := by dsimp only [t]; push_cast; ring
  have h3 : 3 * t = 0 + (3 * n : ℕ) * (2 * Real.pi) := by dsimp only [t]; push_cast; ring
  have h4 : 4 * t = 0 + (4 * n : ℕ) * (2 * Real.pi) := by dsimp only [t]; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1, Real.sin_add_nat_mul_two_pi, Real.sin_zero]
  · rw [h1, Real.cos_add_nat_mul_two_pi, Real.cos_zero]
  · rw [h2, Real.sin_add_nat_mul_two_pi, Real.sin_zero]
  · rw [h2, Real.cos_add_nat_mul_two_pi, Real.cos_zero]
  · rw [h3, Real.sin_add_nat_mul_two_pi, Real.sin_zero]
  · rw [h3, Real.cos_add_nat_mul_two_pi, Real.cos_zero]
  · rw [h4, Real.sin_add_nat_mul_two_pi, Real.sin_zero]
  · rw [h4, Real.cos_add_nat_mul_two_pi, Real.cos_zero]

private lemma u_two_pi_nat_eval_sec (n : ℕ) :
    let t : ℝ := 2 * (n : ℝ) * Real.pi
    let u := pertExponent 1 (8 / 100)
    u t = 0 ∧
      deriv u t = (n : ℝ) * Real.pi / 750 ∧
      deriv^[2] u t = 0 := by
  intro t u
  obtain ⟨hs1, hc1, hs2, hc2, hs3, hc3, hs4, hc4⟩ := trig_two_pi_nat_sec n
  change Real.sin t = _ at hs1; change Real.cos t = _ at hc1
  change Real.sin (2 * t) = _ at hs2; change Real.cos (2 * t) = _ at hc2
  change Real.sin (3 * t) = _ at hs3; change Real.cos (3 * t) = _ at hc3
  change Real.sin (4 * t) = _ at hs4; change Real.cos (4 * t) = _ at hc4
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [u]; rw [pertExponent_def, rho1_one, rho2_one, rho1Core_def, rho2Core_def,
      hs1, hs2, hc1, hc2, hc3, hc4]; ring
  · dsimp only [u]; rw [deriv_pertExponent, deriv_rho1, deriv_rho2]
    simp only [Real.one_rpow, one_mul]
    rw [deriv_rho1Core, deriv_rho2Core, hs1, hs2, hs3, hs4, hc1, hc2]
    dsimp only [t]; ring
  · dsimp only [u]; rw [deriv2_pertExponent, deriv2_rho1, deriv2_rho2]
    simp only [Real.one_rpow, one_mul]
    rw [deriv2_rho1Core, deriv2_rho2Core, hs1, hs2, hc1, hc2, hc3, hc4]; ring

/-- **Exact Stroboscopic Discriminant at Integer Multiples of `2π` (`paper4.tex`, Section 4,
lines 637--649)**: at `t_n = 2 * n * π`, the oscillatory terms vanish while the secular phase
shift contributes `x = n * π / 750` through `u'(t_n) = x`, yielding a polynomial in `x`. -/
theorem benchmarkDisc_two_pi_nat_formula (n : ℕ) :
    let x : ℝ := (n : ℝ) * Real.pi / 750
    let a : ℝ := -(8 / 3 : ℝ)
    let b : ℝ := -(x ^ 2 + 4)
    let c : ℝ := -(8 / 100 : ℝ) * x
    let d : ℝ := 4399 / 15000
    benchmarkDisc (2 * (n : ℝ) * Real.pi) =
      18 * a * b * c * d - 4 * b ^ 3 * d + b ^ 2 * c ^ 2 -
        4 * a * c ^ 3 - 27 * a ^ 2 * d ^ 2 := by
  intro x a b c d
  set t : ℝ := 2 * (n : ℝ) * Real.pi
  obtain ⟨hs1, hc1, _, _, _, _, _, _⟩ := trig_two_pi_nat_sec n
  change Real.sin t = 0 at hs1
  change Real.cos t = 1 at hc1
  obtain ⟨hu_eq, hdu_eq, hd2u_eq⟩ := u_two_pi_nat_eval_sec n
  change pertExponent 1 (8 / 100) t = 0 at hu_eq
  change deriv (pertExponent 1 (8 / 100)) t = x at hdu_eq
  change deriv^[2] (pertExponent 1 (8 / 100)) t = 0 at hd2u_eq
  have hform := benchmarkDisc_formula t
  dsimp only at hform
  rw [hform, hu_eq, hdu_eq, hd2u_eq, hs1, hc1]
  simp only [neg_zero, zero_div, mul_zero, Real.exp_zero]
  dsimp only [a, b, c, d]
  ring

private lemma stroboscopic_poly_bound {x : ℝ} (hx : 10 ≤ x) :
    let a : ℝ := -(8 / 3 : ℝ)
    let b : ℝ := -(x ^ 2 + 4)
    let c : ℝ := -(8 / 100 : ℝ) * x
    let d : ℝ := 4399 / 15000
    x < 18 * a * b * c * d - 4 * b ^ 3 * d + b ^ 2 * c ^ 2 -
      4 * a * c ^ 3 - 27 * a ^ 2 * d ^ 2 := by
  dsimp only
  have hx_pos : 0 < x := by linarith
  have hx2_ge : (100 : ℝ) ≤ x ^ 2 := by nlinarith only [hx]
  have hx3_ge : (1000 : ℝ) ≤ x ^ 3 := by nlinarith only [hx, hx2_ge]
  have hx_x2 : 0 ≤ x * (x ^ 2 + 4) := by positivity
  have h1 : -(2 * (x * (x ^ 2 + 4))) ≤
      18 * -(8 / 3 : ℝ) * -(x ^ 2 + 4) * (-(8 / 100 : ℝ) * x) * (4399 / 15000) := by
    have hcoeff : 18 * (8 / 3 : ℝ) * (8 / 100 : ℝ) * (4399 / 15000) ≤ 2 := by norm_num
    nlinarith only [hcoeff, hx_x2]
  have h2 : x ^ 6 ≤ -4 * (-(x ^ 2 + 4)) ^ 3 * (4399 / 15000) := by
    have hbase : x ^ 2 ≤ x ^ 2 + 4 := by linarith
    have hpow : x ^ 6 ≤ (x ^ 2 + 4) ^ 3 := by
      have h := pow_le_pow_left₀ (sq_nonneg x) hbase 3
      linarith [show (x ^ 2) ^ 3 = x ^ 6 by ring]
    have hm := mul_le_mul_of_nonneg_right hpow (by norm_num : (0 : ℝ) ≤ 4 * (4399 / 15000))
    have hcoeff : (1 : ℝ) ≤ 4 * (4399 / 15000) := by norm_num
    have hx6_nonneg : 0 ≤ x ^ 6 := by positivity
    nlinarith only [hm, hcoeff, hx6_nonneg,
      show -4 * (-(x ^ 2 + 4)) ^ 3 * (4399 / 15000) =
        (x ^ 2 + 4) ^ 3 * (4 * (4399 / 15000)) by ring]
  have hbc : 0 ≤ (-(x ^ 2 + 4)) ^ 2 * (-(8 / 100 : ℝ) * x) ^ 2 := by positivity
  have h3 : -x ^ 3 ≤ -4 * -(8 / 3 : ℝ) * (-(8 / 100 : ℝ) * x) ^ 3 := by
    have hcoeff : 4 * (8 / 3 : ℝ) * (8 / 100 : ℝ) ^ 3 ≤ 1 := by norm_num
    have hx3_nonneg : 0 ≤ x ^ 3 := by positivity
    nlinarith only [hcoeff, hx3_nonneg,
      show -4 * -(8 / 3 : ℝ) * (-(8 / 100 : ℝ) * x) ^ 3 =
        -(4 * (8 / 3 : ℝ) * (8 / 100 : ℝ) ^ 3) * x ^ 3 by ring]
  have h4 : -20 ≤ -27 * (-(8 / 3 : ℝ)) ^ 2 * (4399 / 15000) ^ 2 := by norm_num
  have h2x : 2 * (x * (x ^ 2 + 4)) ≤ 4 * x ^ 3 := by nlinarith only [hx_pos, hx2_ge]
  have hx6_ge : (1000 : ℝ) * x ^ 3 ≤ x ^ 6 := by
    have hx3_nonneg : 0 ≤ x ^ 3 := by positivity
    nlinarith only [hx3_ge, hx3_nonneg, show x ^ 3 * x ^ 3 = x ^ 6 by ring]
  linarith

/-- **Unboundedness of Integer-Multiple `2π` Stroboscopic Sampling (`paper4.tex`, Section 4,
lines 637--649)**: even when stroboscopic sampling is restricted strictly to exact integer
multiples `t_n = 2 * n * π`, the magnitude `|benchmarkDisc (2 * n * π)|` grows unboundedly as
`n → ∞`. -/
theorem benchmarkDisc_at_two_pi_nat_unbounded :
    ∀ M : ℝ, ∃ n : ℕ, M < |benchmarkDisc (2 * (n : ℝ) * Real.pi)| := by
  intro M
  have hpi_gt : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  obtain ⟨n, hn⟩ := exists_nat_gt (250 * (|M| + 10))
  set x : ℝ := (n : ℝ) * Real.pi / 750
  have hn_gt : 250 * (|M| + 10) < (n : ℝ) := by linarith [abs_nonneg M]
  have hx_gt : |M| + 10 < x := by dsimp only [x]; nlinarith
  have hx_ge : 10 ≤ x := by linarith [abs_nonneg M]
  have hform := benchmarkDisc_two_pi_nat_formula n
  dsimp only at hform
  have hdisc_gt : x < benchmarkDisc (2 * (n : ℝ) * Real.pi) := by
    rw [hform]; exact stroboscopic_poly_bound hx_ge
  refine ⟨n, ?_⟩
  have hM : M ≤ |M| := le_abs_self M
  have hdisc_pos : 0 < benchmarkDisc (2 * (n : ℝ) * Real.pi) := by linarith [abs_nonneg M]
  rw [abs_of_pos hdisc_pos]
  linarith

/-- **Non-Periodicity of the Integer-Multiple `2π` Stroboscopic Sequence (`paper4.tex`, Section 4,
lines 637--649)**: for every positive integer `p`, the stroboscopic sequence
`n ↦ benchmarkDisc (2 * n * π)` is not `p`-periodic. -/
theorem benchmarkDisc_at_two_pi_nat_not_periodic {p : ℕ} (hp : p ≠ 0) :
    ∃ n : ℕ, benchmarkDisc (2 * ((n + p : ℕ) : ℝ) * Real.pi) ≠
      benchmarkDisc (2 * (n : ℝ) * Real.pi) := by
  by_contra! hall
  let f : ℕ → ℝ := fun n ↦ benchmarkDisc (2 * (n : ℝ) * Real.pi)
  have hstep : ∀ n : ℕ, f (n + p) = f n := hall
  have hmult : ∀ q r : ℕ, f (q * p + r) = f r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      have hidx : (q + 1) * p + r = (q * p + r) + p := by ring
      rw [hidx, hstep, ih]
  let M : ℝ := ∑ k ∈ Finset.range p, |f k|
  obtain ⟨n, hn⟩ := benchmarkDisc_at_two_pi_nat_unbounded M
  have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
  have hr_lt : n % p < p := Nat.mod_lt n hp_pos
  have hfn_eq : f n = f (n % p) := by
    conv_lhs => rw [← Nat.div_add_mod' n p]
    exact hmult (n / p) (n % p)
  have hle : |f n| ≤ M := by
    change |f n| ≤ ∑ k ∈ Finset.range p, |f k|
    rw [hfn_eq]
    exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (f k)) (Finset.mem_range.mpr hr_lt)
  linarith

end Papers.arxiv_2601_10736.Dynamics

end
