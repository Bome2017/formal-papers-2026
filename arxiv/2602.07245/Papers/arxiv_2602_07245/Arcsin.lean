module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Collins, "Computing with
   Continued Logarithms", arXiv:2602.07245, https://arxiv.org/abs/2602.07245. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07245.Bihomographic

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Inverse Sine on Continued Logarithms

Formalization of Section 3.2 (`Inverse Trigonometric Functions`) of Michael J. Collins,
*Computing with Continued Logarithms* (`arXiv:2602.07245`, 2026):
- Taylor coefficients `t_n = (2n)! / (4^n (n!)^2 (2n+1))`, ratio identity
  `t_n / t_{n-1} = (2n-1)^2 / (2n(2n+1))`, and strict monotonicity `t_{n+1} < t_n`.
- Power series `arcsin x = ∑' n, t_n x^{2n+1}` for `|x| ≤ 1` and bihomographic recurrence
  `M^w_n(y) = 1 + (2n-1)^2 / (2n(2n+1)) w y` (`eq:asinSeries`).
- One-term and `k`-term geometric sandwich bounds (`eq:asinBound` and lines 349–351).
- Common-prefix transfer to `M̂_n = prod_{p_k}(⋯ prod_{p_0}(M_n) ⋯)` and interval contraction.

## Source correspondence
- Section 3.2 (`eq:asinSeries`, `eq:asinBound`): `arcsinCoeff`, `arcsinCoeff_ratio`,
  `arcsinCoeff_strictAnti`, `hasSum_arcsin`, `arcsinStepMatrix`, `arcsinStep`, `arcsinHorner`,
  `arcsinTail`, `tendsto_arcsinHorner`, `arcsinTail_succ`, `arcsin_eq_mul_arcsinTail`,
  `arcsinTail_bounds`, `arcsinTail_multiTerm_bounds`, `arcsinHatMatrix`,
  `arcsinTail_common_prefix_step`, `arcsinTail_termination`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2602_07245

open Real Filter Topology

/-! ### Taylor Coefficients and Power Series of `arcsin` -/

/-- Taylor series coefficient `t_n = (2n)! / (4^n (n!)^2 (2n+1))` of `arcsin(x) / x`. -/
noncomputable def arcsinCoeff (n : ℕ) : ℝ :=
  ((2 * n).factorial : ℝ) / ((4 : ℝ) ^ n * (n.factorial : ℝ) ^ 2 * (2 * (n : ℝ) + 1))

/-- Central binomial weight `c_n = (2n)! / (4^n (n!)^2) = Ring.choose (1/2 + n - 1) n`. -/
noncomputable def centralBinomWeight (n : ℕ) : ℝ :=
  ((2 * n).factorial : ℝ) / ((4 : ℝ) ^ n * (n.factorial : ℝ) ^ 2)

theorem arcsinCoeff_pos (n : ℕ) : 0 < arcsinCoeff n := by
  unfold arcsinCoeff
  have : 0 < (2 * n).factorial := Nat.factorial_pos _
  have : 0 < n.factorial := Nat.factorial_pos _
  positivity

private lemma centralBinomWeight_pos (n : ℕ) : 0 < centralBinomWeight n := by
  unfold centralBinomWeight
  have : 0 < (2 * n).factorial := Nat.factorial_pos _
  have : 0 < n.factorial := Nat.factorial_pos _
  positivity

private lemma centralBinomWeight_succ (n : ℕ) :
    centralBinomWeight (n + 1) =
      centralBinomWeight n * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) := by
  unfold centralBinomWeight
  have hfac2 : ((2 * (n + 1)).factorial : ℝ) =
      ((2 * n + 2 : ℕ) : ℝ) * (((2 * n + 1 : ℕ) : ℝ) * ((2 * n).factorial : ℝ)) := by
    have : (2 * (n + 1)).factorial = (2 * n + 2) * ((2 * n + 1) * (2 * n).factorial) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    exact_mod_cast this
  have hfac1 : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ n
  rw [hfac2, hfac1, pow_succ']
  push_cast
  have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [h4, hnf, hn1]
  ring

/-- Ratio identity `t_n / t_{n-1} = (2n-1)^2 / (2n(2n+1))` for `n ≥ 1` (line 325). -/
theorem arcsinCoeff_ratio {n : ℕ} (hn : 1 ≤ n) :
    arcsinCoeff n / arcsinCoeff (n - 1) =
      ((2 * (n : ℝ) - 1) ^ 2) / (2 * (n : ℝ) * (2 * (n : ℝ) + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_sub_one, arcsinCoeff]
  have hcw :
      (((2 * (m + 1)).factorial : ℝ) / ((4 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ) ^ 2)) =
        (((2 * m).factorial : ℝ) / ((4 : ℝ) ^ m * (m.factorial : ℝ) ^ 2)) *
          ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) := by
    simpa [centralBinomWeight] using centralBinomWeight_succ m
  have hrew1 :
      ((2 * (m + 1)).factorial : ℝ) /
        ((4 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ) ^ 2 * (2 * ((m + 1 : ℕ) : ℝ) + 1)) =
      (((2 * (m + 1)).factorial : ℝ) / ((4 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ) ^ 2)) /
        (2 * ((m + 1 : ℕ) : ℝ) + 1) := by
    rw [div_div]
  have hrew2 :
      ((2 * m).factorial : ℝ) /
        ((4 : ℝ) ^ m * (m.factorial : ℝ) ^ 2 * (2 * (m : ℝ) + 1)) =
      (((2 * m).factorial : ℝ) / ((4 : ℝ) ^ m * (m.factorial : ℝ) ^ 2)) /
        (2 * (m : ℝ) + 1) := by
    rw [div_div]
  rw [hrew1, hrew2, hcw]
  have hcw_pos : 0 < centralBinomWeight m := centralBinomWeight_pos m
  unfold centralBinomWeight at hcw_pos
  push_cast
  field_simp [hcw_pos.ne']
  ring

/-- Strict monotonicity `t_{n+1} < t_n` of the `arcsin(x) / x` Taylor coefficients (line 332). -/
theorem arcsinCoeff_strictAnti : StrictAnti arcsinCoeff := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  have hpos := arcsinCoeff_pos n
  rw [← div_lt_one hpos]
  have hrat := arcsinCoeff_ratio (n := n + 1) (by omega)
  simp only [Nat.succ_sub_one] at hrat
  rw [hrat]
  push_cast
  rw [div_lt_one (by positivity)]
  nlinarith

theorem arcsinCoeff_le {m n : ℕ} (h : m ≤ n) : arcsinCoeff n ≤ arcsinCoeff m :=
  arcsinCoeff_strictAnti.antitone h

private lemma ring_choose_real_succ (t : ℝ) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * Ring.choose t (n + 1) = (t - (n : ℝ)) * Ring.choose t n := by
  have h1 := Ring.choose_eq_smul (a := t) (n := n + 1)
  have h0 := Ring.choose_eq_smul (a := t) (n := n)
  rw [h1, h0, descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
    Polynomial.smeval_X, Polynomial.smeval_natCast, Nat.factorial_succ, Nat.cast_mul, mul_inv,
    smul_eq_mul, smul_eq_mul]
  have hfac : ((n.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hfac, hn1]
  ring

private lemma ring_choose_half_eq_centralBinomWeight (n : ℕ) :
    Ring.choose ((1 / 2 : ℝ) + (n : ℝ) - 1) n = centralBinomWeight n := by
  induction n with
  | zero => simp [centralBinomWeight]
  | succ n ih =>
    have hstep : Ring.choose ((1 / 2 : ℝ) + ((n + 1 : ℕ) : ℝ) - 1) (n + 1) =
        Ring.choose ((1 / 2 : ℝ) + (n : ℝ) - 1) n *
          (((1 / 2 : ℝ) + (n : ℝ)) / ((n : ℝ) + 1)) := by
      have h1 : (1 / 2 : ℝ) + ((n + 1 : ℕ) : ℝ) - 1 = ((1 / 2 : ℝ) + (n : ℝ) - 1) + 1 := by
        push_cast; ring
      rw [h1, Ring.choose_succ_succ]
      have hrec := ring_choose_real_succ ((1 / 2 : ℝ) + (n : ℝ) - 1) n
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hval : Ring.choose ((1 / 2 : ℝ) + (n : ℝ) - 1) (n + 1) =
          (((1 / 2 : ℝ) + (n : ℝ) - 1) - (n : ℝ)) / ((n + 1 : ℕ) : ℝ) *
            Ring.choose ((1 / 2 : ℝ) + (n : ℝ) - 1) n := by
        rw [div_mul_eq_mul_div, eq_div_iff hn1]
        linarith
      rw [hval]
      push_cast
      have hn1' : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn1']
      ring
    rw [hstep, ih, centralBinomWeight_succ]
    congr 1
    have h2n2 : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [div_eq_div_iff hn1 h2n2]
    ring

private lemma hasSum_centralBinomWeight_sq {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ centralBinomWeight n * t ^ (2 * n)) ((Real.sqrt (1 - t ^ 2))⁻¹) := by
  have ht2 : |t ^ 2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg t) ht two_ne_zero
  have hmem : t ^ 2 ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_lt_one.mpr ht2
  have hps := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2 : ℝ)).hasSum hmem
  have h1sub : 0 < 1 - t ^ 2 := by
    have : t ^ 2 < 1 := by nlinarith [abs_lt.mp ht]
    linarith
  have hrpow : 1 / (1 - t ^ 2) ^ (1 / 2 : ℝ) = (Real.sqrt (1 - t ^ 2))⁻¹ := by
    rw [one_div, Real.sqrt_eq_rpow]
  rw [zero_add, hrpow] at hps
  convert hps using 1
  ext n
  simp only [FormalMultilinearSeries.ofScalars, smul_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, ring_choose_half_eq_centralBinomWeight,
    pow_mul]

private lemma arcsin_eq_tsum_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    Real.arcsin x = ∑' n : ℕ, arcsinCoeff n * x ^ (2 * n + 1) := by
  obtain ⟨r, hxr, hr1⟩ : ∃ r : ℝ, |x| < r ∧ r < 1 := exists_between hx
  have hr0 : 0 < r := lt_of_le_of_lt (abs_nonneg x) hxr
  have h_u : Summable (fun n : ℕ ↦ centralBinomWeight n * r ^ (2 * n)) :=
    (hasSum_centralBinomWeight_sq (by rwa [abs_of_pos hr0])).summable
  have hderiv : ∀ y ∈ Metric.ball (0 : ℝ) r,
      HasDerivAt (fun z : ℝ ↦ ∑' n : ℕ, arcsinCoeff n * z ^ (2 * n + 1))
        ((Real.sqrt (1 - y ^ 2))⁻¹) y := by
    intro y hy
    have hy_abs : |y| < r := by simpa [Metric.mem_ball, Real.norm_eq_abs] using hy
    have hy1 : |y| < 1 := lt_trans hy_abs hr1
    rw [← (hasSum_centralBinomWeight_sq hy1).tsum_eq]
    have hzero : Summable (fun n : ℕ ↦ arcsinCoeff n * (0 : ℝ) ^ (2 * n + 1)) := by
      convert (summable_zero : Summable (fun _ : ℕ ↦ (0 : ℝ))) using 1
      ext n
      simp
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun (n : ℕ) (z : ℝ) ↦ arcsinCoeff n * z ^ (2 * n + 1))
      (g' := fun (n : ℕ) (z : ℝ) ↦ centralBinomWeight n * z ^ (2 * n))
      h_u Metric.isOpen_ball
      (convex_ball (0 : ℝ) r).isPreconnected (fun n z _ ↦ ?_) (fun n z hz ↦ ?_)
      (Metric.mem_ball_self hr0) hzero hy
    · have h1 : HasDerivAt (fun w : ℝ ↦ arcsinCoeff n * w ^ (2 * n + 1))
          (arcsinCoeff n * (((2 * n + 1 : ℕ) : ℝ) * z ^ (2 * n))) z := by
        simpa using (hasDerivAt_pow (2 * n + 1) z).const_mul (arcsinCoeff n)
      convert h1 using 1
      unfold arcsinCoeff centralBinomWeight
      push_cast
      have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [h2n1]
    · have hz_abs : |z| ≤ r := (by simpa [Metric.mem_ball, Real.norm_eq_abs] using hz : |z| < r).le
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (centralBinomWeight_pos n)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) hz_abs _)
        (centralBinomWeight_pos n).le
  have hderiv_asin : ∀ y ∈ Metric.ball (0 : ℝ) r,
      HasDerivAt Real.arcsin ((Real.sqrt (1 - y ^ 2))⁻¹) y := by
    intro y hy
    have hy_abs : |y| < r := by simpa [Metric.mem_ball, Real.norm_eq_abs] using hy
    have hy1 : |y| < 1 := lt_trans hy_abs hr1
    rw [abs_lt] at hy1
    simpa [one_div] using Real.hasDerivAt_arcsin hy1.1.ne' hy1.2.ne
  set f : ℝ → ℝ := fun z ↦ (∑' n : ℕ, arcsinCoeff n * z ^ (2 * n + 1)) - Real.arcsin z
  have hf_deriv : ∀ y ∈ Metric.ball (0 : ℝ) r, HasDerivAt f 0 y := by
    intro y hy
    change HasDerivAt ((fun z ↦ ∑' n : ℕ, arcsinCoeff n * z ^ (2 * n + 1)) - Real.arcsin) (0 : ℝ) y
    simpa using (hderiv y hy).sub (hderiv_asin y hy)
  have hf0 : f 0 = 0 := by simp [f]
  have hfx : f x = 0 := by
    rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · have hsub : Set.Icc x 0 ⊆ Metric.ball (0 : ℝ) r := by
        intro z hz
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonpos hz.2]
        have hx_abs : -x < r := by simpa [abs_of_neg hx_neg] using hxr
        linarith [hz.1]
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ (0 : ℝ)) hx_neg
        (fun z hz ↦ (hf_deriv z (hsub hz)).continuousAt.continuousWithinAt)
        (fun z hz ↦ hf_deriv z (hsub ⟨hz.1.le, hz.2.le⟩))
      have hdiff : f 0 - f x = 0 := by
        have hmul := congrArg (· * (0 - x)) hc
        rw [zero_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr hx_neg.ne')] at hmul
        exact hmul.symm
      linarith
    · exact hf0
    · have hsub : Set.Icc 0 x ⊆ Metric.ball (0 : ℝ) r := by
        intro z hz
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hz.1]
        have hx_abs : x < r := by simpa [abs_of_pos hx_pos] using hxr
        linarith [hz.2]
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ (0 : ℝ)) hx_pos
        (fun z hz ↦ (hf_deriv z (hsub hz)).continuousAt.continuousWithinAt)
        (fun z hz ↦ hf_deriv z (hsub ⟨hz.1.le, hz.2.le⟩))
      have hdiff : f x - f 0 = 0 := by
        have hmul := congrArg (· * (x - 0)) hc
        rw [zero_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr hx_pos.ne')] at hmul
        exact hmul.symm
      linarith
  exact (sub_eq_zero.mp hfx).symm

private lemma summable_arcsinCoeff : Summable arcsinCoeff := by
  refine summable_of_sum_range_le (fun n ↦ (arcsinCoeff_pos n).le) (c := Real.pi / 2) fun N ↦ ?_
  have hlim : Tendsto (fun x : ℝ ↦ ∑ n ∈ Finset.range N, arcsinCoeff n * x ^ (2 * n + 1))
      (𝓝[<] 1) (𝓝 (∑ n ∈ Finset.range N, arcsinCoeff n)) := by
    have hcont : Continuous (fun x : ℝ ↦ ∑ n ∈ Finset.range N, arcsinCoeff n * x ^ (2 * n + 1)) :=
      by fun_prop
    simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  have hlim_asin : Tendsto Real.arcsin (𝓝[<] 1) (𝓝 (Real.pi / 2)) := by
    rw [← Real.arcsin_one]
    exact (Real.continuous_arcsin.tendsto 1).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hlim hlim_asin ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
  have hsum_cb := (hasSum_centralBinomWeight_sq hx_abs).summable
  have hsum_x : Summable (fun n : ℕ ↦ arcsinCoeff n * x ^ (2 * n + 1)) := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (arcsinCoeff_pos n).le (pow_nonneg hx.1.le _)) (fun n ↦ ?_) hsum_cb
    have hcoeff_le : arcsinCoeff n ≤ centralBinomWeight n := by
      have heq : arcsinCoeff n = centralBinomWeight n / (2 * (n : ℝ) + 1) := by
        unfold arcsinCoeff centralBinomWeight
        field_simp
      rw [heq]
      have h2n1 : (1 : ℝ) ≤ 2 * (n : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
      exact div_le_self (centralBinomWeight_pos n).le h2n1
    have hpow_le : x ^ (2 * n + 1) ≤ x ^ (2 * n) := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hx.1.le _) hx.2.le
    exact mul_le_mul hcoeff_le hpow_le (pow_nonneg hx.1.le _) (centralBinomWeight_pos n).le
  calc ∑ n ∈ Finset.range N, arcsinCoeff n * x ^ (2 * n + 1)
      ≤ ∑' n : ℕ, arcsinCoeff n * x ^ (2 * n + 1) :=
        hsum_x.sum_le_tsum (Finset.range N)
          (fun n _ ↦ mul_nonneg (arcsinCoeff_pos n).le (pow_nonneg hx.1.le _))
    _ = Real.arcsin x := (arcsin_eq_tsum_of_abs_lt_one hx_abs).symm

/-- Power series expansion `arcsin x = ∑' n, t_n x^{2n+1}` for all `|x| ≤ 1` (line 321). -/
theorem hasSum_arcsin {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun n : ℕ ↦ arcsinCoeff n * x ^ (2 * n + 1)) (Real.arcsin x) := by
  have hsum : Summable (fun n : ℕ ↦ arcsinCoeff n * x ^ (2 * n + 1)) := by
    refine Summable.of_norm_bounded summable_arcsinCoeff fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (arcsinCoeff_pos n)]
    exact mul_le_of_le_one_right (arcsinCoeff_pos n).le (pow_le_one₀ (abs_nonneg x) hx)
  suffices htsum : ∑' n : ℕ, arcsinCoeff n * x ^ (2 * n + 1) = Real.arcsin x from
    htsum ▸ hsum.hasSum
  by_cases hlt : |x| < 1
  · exact (arcsin_eq_tsum_of_abs_lt_one hlt).symm
  · have hcont_sum : ContinuousOn (fun z : ℝ ↦ ∑' n : ℕ, arcsinCoeff n * z ^ (2 * n + 1))
        (Set.Icc (-1) 1) := by
      refine (tendstoUniformlyOn_tsum summable_arcsinCoeff (fun n z hz ↦ ?_)).continuousOn
        (Filter.Frequently.of_forall fun s ↦ by fun_prop)
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (arcsinCoeff_pos n)]
      exact mul_le_of_le_one_right (arcsinCoeff_pos n).le
        (pow_le_one₀ (abs_nonneg z) (abs_le.mpr hz))
    have hcont_asin : ContinuousOn Real.arcsin (Set.Icc (-1) 1) :=
      Real.continuous_arcsin.continuousOn
    have heqOn : Set.EqOn (fun z : ℝ ↦ ∑' n : ℕ, arcsinCoeff n * z ^ (2 * n + 1))
        Real.arcsin (Set.Ioo (-1) 1) :=
      fun z hz ↦ (arcsin_eq_tsum_of_abs_lt_one (abs_lt.mpr hz)).symm
    have hclos : Set.Icc (-1 : ℝ) 1 ⊆ closure (Set.Ioo (-1 : ℝ) 1) := by
      rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    exact heqOn.of_subset_closure hcont_sum hcont_asin Set.Ioo_subset_Icc_self hclos
      (abs_le.mp hx)

/-! ### Bihomographic Recurrence and Tail Series (`eq:asinSeries`) -/

/-- Bihomographic matrix `M_n = (((2n-1)^2, 0, 0, 2n(2n+1)), (0, 0, 0, 2n(2n+1)))` for
`arcsin(x) / x` (line 327). -/
def arcsinStepMatrix (n : ℕ) : Matrix (Fin 2) (Fin 4) ℤ :=
  bihomMat ((2 * (n : ℤ) - 1) ^ 2) 0 0 (2 * (n : ℤ) * (2 * (n : ℤ) + 1))
    0 0 0 (2 * (n : ℤ) * (2 * (n : ℤ) + 1))

/-- Homographic `arcsin` step `M^w_n(y) = 1 + (2n-1)^2 / (2n(2n+1)) w y` (line 325). -/
noncomputable def arcsinStep (n : ℕ) (w y : ℝ) : ℝ :=
  1 + ((2 * (n : ℝ) - 1) ^ 2) / (2 * (n : ℝ) * (2 * (n : ℝ) + 1)) * w * y

@[simp]
theorem bihomEvalZ_arcsinStepMatrix {n : ℕ} (hn : n ≠ 0) (w y : ℝ) :
    bihomEvalZ (arcsinStepMatrix n) w y = arcsinStep n w y := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [arcsinStepMatrix, bihomEvalZ_bihomMat, arcsinStep, Int.cast_pow, Int.cast_sub,
    Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_one, Int.cast_add, Int.cast_zero,
    zero_mul, add_zero, zero_add]
  have hden : 2 * (n : ℝ) * (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- `r`-step Horner composition `M^w_n(M^w_{n+1}(⋯ M^w_{n+r-1}(1) ⋯))`. -/
noncomputable def arcsinHorner : ℕ → ℕ → ℝ → ℝ
  | _, 0, _ => 1
  | n, r + 1, w => arcsinStep n w (arcsinHorner (n + 1) r w)

/-- `r`-step Horner composition with terminal value `K`. -/
noncomputable def arcsinHornerWith : ℕ → ℕ → ℝ → ℝ → ℝ
  | _, 0, _, K => K
  | n, r + 1, w, K => arcsinStep n w (arcsinHornerWith (n + 1) r w K)

/-- Partial-sum expansion of `arcsinHorner n r w` for `n ≥ 1`. -/
theorem arcsinHorner_eq_sum {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (w : ℝ) :
    arcsinHorner n r w =
      1 + ∑ k ∈ Finset.range r, (arcsinCoeff (n + k) / arcsinCoeff (n - 1)) * w ^ (k + 1) := by
  induction r generalizing n with
  | zero => simp [arcsinHorner]
  | succ r ih =>
    rw [arcsinHorner, ih (by omega), arcsinStep, Finset.sum_range_succ']
    have hrat := arcsinCoeff_ratio hn
    have hpos_n : 0 < arcsinCoeff n := arcsinCoeff_pos n
    have hpos_nm1 : 0 < arcsinCoeff (n - 1) := arcsinCoeff_pos (n - 1)
    rw [mul_add, mul_one,
      add_comm (∑ k ∈ Finset.range r,
        (arcsinCoeff (n + (k + 1)) / arcsinCoeff (n - 1)) * w ^ (k + 1 + 1))
        ((arcsinCoeff (n + 0) / arcsinCoeff (n - 1)) * w ^ (0 + 1))]
    congr 2
    · simp [hrat]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hidx : (n + 1) - 1 = n := Nat.succ_sub_one n
      have hidx2 : (n + 1) + k = n + (k + 1) := by omega
      have hcross : arcsinCoeff n * (2 * (n : ℝ) * (2 * (n : ℝ) + 1)) =
          (2 * (n : ℝ) - 1) ^ 2 * arcsinCoeff (n - 1) := by
        rw [div_eq_div_iff hpos_nm1.ne' (by positivity)] at hrat
        exact hrat
      rw [hidx, hidx2, pow_succ']
      field_simp [hpos_n.ne', hpos_nm1.ne']
      calc _ = ((2 * (n : ℝ) - 1) ^ 2 * arcsinCoeff (n - 1)) *
              (arcsinCoeff (n + (k + 1)) * w ^ (k + 2)) := by ring
        _ = (arcsinCoeff n * (2 * (n : ℝ) * (2 * (n : ℝ) + 1))) *
              (arcsinCoeff (n + (k + 1)) * w ^ (k + 2)) := by rw [← hcross]
        _ = _ := by ring

/-- Infinite tail series `a_n(w) = 1 + ∑_{k=1}^∞ (t_{n+k-1} / t_{n-1}) w^k` (`eq:asinSeries`). -/
noncomputable def arcsinTail (n : ℕ) (w : ℝ) : ℝ :=
  1 + ∑' k : ℕ, (arcsinCoeff (n + k) / arcsinCoeff (n - 1)) * w ^ (k + 1)

private lemma summable_arcsinTail_terms (n : ℕ) {w : ℝ} (hw : |w| ≤ 1) :
    Summable (fun k : ℕ ↦ (arcsinCoeff (n + k) / arcsinCoeff (n - 1)) * w ^ (k + 1)) := by
  have hsum_shift : Summable (fun k : ℕ ↦ arcsinCoeff (n + k)) :=
    summable_arcsinCoeff.comp_injective (add_right_injective n)
  have hsum_scaled : Summable (fun k : ℕ ↦ arcsinCoeff (n + k) / arcsinCoeff (n - 1)) :=
    hsum_shift.div_const _
  refine Summable.of_norm_bounded hsum_scaled fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow,
    abs_of_pos (div_pos (arcsinCoeff_pos _) (arcsinCoeff_pos _))]
  exact mul_le_of_le_one_right (div_pos (arcsinCoeff_pos _) (arcsinCoeff_pos _)).le
    (pow_le_one₀ (abs_nonneg w) hw)

/-- Limit of finite Horner compositions equals `arcsinTail n w` (`eq:asinSeries`). -/
theorem tendsto_arcsinHorner {n : ℕ} (hn : 1 ≤ n) {w : ℝ} (hw : |w| ≤ 1) :
    Tendsto (fun r ↦ arcsinHorner n r w) atTop (𝓝 (arcsinTail n w)) := by
  simp_rw [arcsinHorner_eq_sum hn]
  exact tendsto_const_nhds.add (summable_arcsinTail_terms n hw).hasSum.tendsto_sum_nat

/-- Recursive identity `a_n(w) = M^w_n(a_{n+1}(w))` (line 332). -/
theorem arcsinTail_succ {n : ℕ} (hn : 1 ≤ n) {w : ℝ} (hw : |w| ≤ 1) :
    arcsinTail n w = arcsinStep n w (arcsinTail (n + 1) w) := by
  have hlim₁ := tendsto_arcsinHorner hn hw
  have hlim₂ : Tendsto (fun r ↦ arcsinHorner n (r + 1) w) atTop (𝓝 (arcsinTail n w)) :=
    hlim₁.comp (tendsto_add_atTop_nat 1)
  have hlim₃ : Tendsto (fun r ↦ arcsinStep n w (arcsinHorner (n + 1) r w)) atTop
      (𝓝 (arcsinStep n w (arcsinTail (n + 1) w))) := by
    unfold arcsinStep
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_arcsinHorner (by omega) hw))
  exact tendsto_nhds_unique hlim₂ hlim₃

/-- Base identity `arcsin x = x * a_1(x^2)` for `|x| ≤ 1` (line 332). -/
theorem arcsin_eq_mul_arcsinTail {x : ℝ} (hx : |x| ≤ 1) :
    Real.arcsin x = x * arcsinTail 1 (x ^ 2) := by
  by_cases hx0 : x = 0
  · simp [hx0, arcsinTail]
  · have hsum := hasSum_arcsin hx
    have hsum' : HasSum (fun n : ℕ ↦ arcsinCoeff n * x ^ (2 * n + 1))
        ((Real.arcsin x - x) + ∑ n ∈ Finset.range 1, arcsinCoeff n * x ^ (2 * n + 1)) := by
      simpa [Finset.sum_range_one, arcsinCoeff] using hsum
    have hsplit := (hasSum_nat_add_iff 1).mpr hsum'
    have hdiv := hsplit.div_const x
    have hcongr : (fun k : ℕ ↦ (arcsinCoeff (1 + k) / arcsinCoeff 0) * (x ^ 2) ^ (k + 1)) =
        (fun k : ℕ ↦ arcsinCoeff (k + 1) * x ^ (2 * (k + 1) + 1) / x) := by
      ext k
      have hc0 : arcsinCoeff 0 = 1 := by simp [arcsinCoeff]
      have hpow : x ^ (2 * (k + 1) + 1) = x ^ (2 * (k + 1)) * x := pow_succ _ _
      rw [hc0, div_one, Nat.add_comm 1 k, ← pow_mul, hpow,
        mul_div_assoc, mul_div_cancel_right₀ _ hx0]
    rw [arcsinTail, hcongr, hdiv.tsum_eq]
    field_simp [hx0]
    ring

/-! ### Sandwich Bounds, Common-Prefix Transfer, and Termination (`eq:asinBound`) -/

/-- One-term geometric sandwich bounds (`eq:asinBound`, lines 333–335): for `n ≥ 1` and
`0 ≤ w < 1`, `1 + (2n-1)^2 / (2n(2n+1)) w ≤ a_n(w) ≤ 1 + (2n-1)^2 w / (2n(2n+1)(1 - w))`. -/
theorem arcsinTail_bounds {n : ℕ} (hn : 1 ≤ n) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) :
    1 + ((2 * (n : ℝ) - 1) ^ 2) / (2 * (n : ℝ) * (2 * (n : ℝ) + 1)) * w ≤ arcsinTail n w ∧
    arcsinTail n w ≤
      1 + ((2 * (n : ℝ) - 1) ^ 2 * w) / (2 * (n : ℝ) * (2 * (n : ℝ) + 1) * (1 - w)) := by
  have hw_abs : |w| ≤ 1 := abs_le.mpr ⟨by linarith, hw1.le⟩
  have hsum := summable_arcsinTail_terms n hw_abs
  have hratio := arcsinCoeff_ratio hn
  have hpos_nm1 : 0 < arcsinCoeff (n - 1) := arcsinCoeff_pos (n - 1)
  have hgeom : HasSum (fun k : ℕ ↦ w ^ (k + 1)) (w / (1 - w)) := by
    simpa [pow_succ', div_eq_mul_inv] using (hasSum_geometric_of_lt_one hw0 hw1).mul_left w
  have hterm_nonneg : ∀ k : ℕ,
      0 ≤ (arcsinCoeff (n + k) / arcsinCoeff (n - 1)) * w ^ (k + 1) :=
    fun k ↦ mul_nonneg (div_nonneg (arcsinCoeff_pos _).le hpos_nm1.le) (pow_nonneg hw0 _)
  have hterm_le : ∀ k : ℕ,
      (arcsinCoeff (n + k) / arcsinCoeff (n - 1)) * w ^ (k + 1) ≤
        (arcsinCoeff n / arcsinCoeff (n - 1)) * w ^ (k + 1) :=
    fun k ↦ mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (arcsinCoeff_le (by omega)) hpos_nm1.le)
      (pow_nonneg hw0 _)
  have hle0 : (arcsinCoeff (n + 0) / arcsinCoeff (n - 1)) * w ^ (0 + 1) ≤
      ∑' k : ℕ, (arcsinCoeff (n + k) / arcsinCoeff (n - 1)) * w ^ (k + 1) :=
    hsum.le_tsum 0 (fun k _ ↦ hterm_nonneg k)
  have hupper : ∑' k : ℕ, (arcsinCoeff (n + k) / arcsinCoeff (n - 1)) * w ^ (k + 1) ≤
      (arcsinCoeff n / arcsinCoeff (n - 1)) * (w / (1 - w)) := by
    rw [← hgeom.tsum_eq, ← tsum_mul_left]
    exact hsum.tsum_le_tsum hterm_le (hgeom.summable.mul_left _)
  simp only [Nat.add_zero, hratio] at hle0 hupper
  refine ⟨by unfold arcsinTail; linarith, ?_⟩
  unfold arcsinTail
  have hrew : ((2 * (n : ℝ) - 1) ^ 2) / (2 * (n : ℝ) * (2 * (n : ℝ) + 1)) * (w / (1 - w)) =
      ((2 * (n : ℝ) - 1) ^ 2 * w) / (2 * (n : ℝ) * (2 * (n : ℝ) + 1) * (1 - w)) := by
    rw [div_mul_div_comm]
  linarith

/-- Multi-term `k`-step geometric sandwich bounds (lines 349–351) for `n ≥ 1`, `1 ≤ k`, and
`0 < w < 1`. -/
theorem arcsinTail_multiTerm_bounds {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {w : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) :
    1 + ∑ j ∈ Finset.range k, (arcsinCoeff (n + j) / arcsinCoeff (n - 1)) * w ^ (j + 1) <
      arcsinTail n w ∧
    arcsinTail n w <
      1 + (∑ j ∈ Finset.range (k - 1), (arcsinCoeff (n + j) / arcsinCoeff (n - 1)) * w ^ (j + 1)) +
        (arcsinCoeff (n + k - 1) * w ^ k) / (arcsinCoeff (n - 1) * (1 - w)) := by
  have hw_abs : |w| ≤ 1 := abs_le.mpr ⟨by linarith, hw1.le⟩
  have hsum := summable_arcsinTail_terms n hw_abs
  have hpos_nm1 : 0 < arcsinCoeff (n - 1) := arcsinCoeff_pos (n - 1)
  have hlow : 1 + ∑ j ∈ Finset.range k, (arcsinCoeff (n + j) / arcsinCoeff (n - 1)) * w ^ (j + 1) <
      arcsinTail n w := by
    unfold arcsinTail
    rw [← hsum.sum_add_tsum_nat_add k]
    have hrem_sum : Summable (fun j : ℕ ↦
        (arcsinCoeff (n + (j + k)) / arcsinCoeff (n - 1)) * w ^ (j + k + 1)) :=
      (summable_nat_add_iff k).mpr hsum
    have h0_pos : 0 < (arcsinCoeff (n + (0 + k)) / arcsinCoeff (n - 1)) * w ^ (0 + k + 1) := by
      have : 0 < arcsinCoeff (n + (0 + k)) := arcsinCoeff_pos _
      positivity
    have hrem_pos : 0 < ∑' j : ℕ,
        (arcsinCoeff (n + (j + k)) / arcsinCoeff (n - 1)) * w ^ (j + k + 1) :=
      lt_of_lt_of_le h0_pos (hrem_sum.le_tsum 0 fun j _ ↦ by
        have : 0 < arcsinCoeff (n + (j + k)) := arcsinCoeff_pos _
        positivity)
    linarith
  set m := k - 1
  have hmk : m + 1 = k := by omega
  have hnmk : n + k - 1 = n + m := by omega
  have hup : arcsinTail n w <
      1 + (∑ j ∈ Finset.range m, (arcsinCoeff (n + j) / arcsinCoeff (n - 1)) * w ^ (j + 1)) +
        (arcsinCoeff (n + m) * w ^ (m + 1)) / (arcsinCoeff (n - 1) * (1 - w)) := by
    unfold arcsinTail
    rw [← hsum.sum_add_tsum_nat_add m]
    have hrem_sum : Summable (fun j : ℕ ↦
        (arcsinCoeff (n + (j + m)) / arcsinCoeff (n - 1)) * w ^ (j + m + 1)) :=
      (summable_nat_add_iff m).mpr hsum
    have hgeom : HasSum (fun j : ℕ ↦
        (arcsinCoeff (n + m) / arcsinCoeff (n - 1)) * w ^ (j + m + 1))
        ((arcsinCoeff (n + m) * w ^ (m + 1)) / (arcsinCoeff (n - 1) * (1 - w))) := by
      have hg0 : HasSum (fun j : ℕ ↦ w ^ j) ((1 - w)⁻¹) := hasSum_geometric_of_lt_one hw0.le hw1
      have hg1 := hg0.mul_left ((arcsinCoeff (n + m) / arcsinCoeff (n - 1)) * w ^ (m + 1))
      convert hg1 using 1
      · ext j
        rw [show j + m + 1 = (m + 1) + j by omega, pow_add]
        ring
      · rw [div_mul_eq_mul_div, ← div_div, div_eq_mul_inv]
    have hrem_lt :
        ∑' j : ℕ, (arcsinCoeff (n + (j + m)) / arcsinCoeff (n - 1)) * w ^ (j + m + 1) <
          (arcsinCoeff (n + m) * w ^ (m + 1)) / (arcsinCoeff (n - 1) * (1 - w)) := by
      rw [← hgeom.tsum_eq]
      refine hrem_sum.tsum_lt_tsum (i := 1) (fun j ↦ ?_) ?_ hgeom.summable
      · exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (arcsinCoeff_le (by omega)) hpos_nm1.le)
          (pow_nonneg hw0.le _)
      · exact mul_lt_mul_of_pos_right
          (div_lt_div_of_pos_right (arcsinCoeff_strictAnti (by omega)) hpos_nm1)
          (pow_pos hw0 _)
    linarith
  have hup' : arcsinTail n w <
      1 + (∑ j ∈ Finset.range (k - 1), (arcsinCoeff (n + j) / arcsinCoeff (n - 1)) * w ^ (j + 1)) +
        (arcsinCoeff (n + k - 1) * w ^ k) / (arcsinCoeff (n - 1) * (1 - w)) := by
    rw [hnmk, ← hmk]
    exact hup
  exact ⟨hlow, hup'⟩

/-- Transition matrix `M̂_n = prod_{p_k}(⋯ prod_{p_0}(M_n) ⋯)` obtained by emitting the common
continued logarithm prefix `ps = [p_0, …, p_k]` (lines 338–345). -/
def arcsinHatMatrix (n : ℕ) (ps : List (Fin 2)) : Matrix (Fin 2) (Fin 4) ℤ :=
  ps.foldl (fun M p ↦ prodBit p M) (arcsinStepMatrix n)

private lemma bihomEvalZ_foldl_prodBit (ps : List (Fin 2)) (M : Matrix (Fin 2) (Fin 4) ℤ)
    (w y : ℝ)
    (hgt : ∀ i < ps.length, 1 < dynOrbit i (bihomEvalZ M w y))
    (hbit : ∀ (i : ℕ) (hi : i < ps.length), dynCLStream (bihomEvalZ M w y) i = ps[i]) :
    evalDynCLWith ps (bihomEvalZ (ps.foldl (fun N p ↦ prodBit p N) M) w y) =
      bihomEvalZ M w y := by
  induction ps generalizing M with
  | nil => simp [evalDynCLWith_nil]
  | cons p ps ih =>
    set v := bihomEvalZ M w y
    have hv1 : 1 < v := by simpa only [dynOrbit_zero] using hgt 0 (by simp)
    have hbp : dynBit v = p := by
      have h0 : dynCLStream v 0 = p := hbit 0 (by simp)
      simpa only [dynCLStream_def, dynOrbit_zero] using h0
    have hden_ne : bihomDen (M.map (Int.cast : ℤ → ℝ)) w y ≠ 0 := by
      intro h0
      have hv0 : v = 0 := by
        simp only [v, bihomEvalZ_def, bihomEval_def, h0, div_zero]
      linarith
    fin_cases p
    · have hv2 : ¬ (2 ≤ v) := by
        by_contra h2; simp [dynBit_def, h2] at hbp
      have hstep : dynStep v = (v - 1)⁻¹ := (dynStep_of_gt_one_lt_two hv1 (lt_of_not_ge hv2)).2.1
      have heval_step : bihomEvalZ (prodBit 0 M) w y = dynStep v := by
        have hpb : prodBit (0 : Fin 2) M = prod₀ M := rfl
        rw [hpb, bihomEvalZ_def, map_prod₀_int, bihomEval_prod₀ _ hden_ne]
        · exact hstep.symm
        · rw [← bihomEvalZ_def]
          change v ≠ 1
          linarith
      have hrec := ih (prodBit 0 M)
        (fun i hi ↦ by
          rw [heval_step, ← dynOrbit_succ]
          exact hgt (i + 1) (Nat.succ_lt_succ hi))
        (fun i hi ↦ by
          have hb : dynCLStream v (i + 1) = ps[i] := hbit (i + 1) (Nat.succ_lt_succ hi)
          simpa only [dynCLStream_def, dynOrbit_succ, heval_step] using hb)
      simp only [List.foldl_cons, evalDynCLWith_cons, Fin.zero_eta, zero_ne_one, ↓reduceIte]
      rw [hrec, heval_step, hstep, inv_inv]
      ring
    · have hv2 : 2 ≤ v := by
        by_contra h2; simp [dynBit_def, h2] at hbp
      have hstep : dynStep v = v / 2 := by simp [dynStep_def, hv2]
      have heval_step : bihomEvalZ (prodBit 1 M) w y = dynStep v := by
        have hpb : prodBit (1 : Fin 2) M = prod₁ M := rfl
        rw [hpb, bihomEvalZ_def, map_prod₁_int, bihomEval_prod₁]
        exact hstep.symm
      have hrec := ih (prodBit 1 M)
        (fun i hi ↦ by
          rw [heval_step, ← dynOrbit_succ]
          exact hgt (i + 1) (Nat.succ_lt_succ hi))
        (fun i hi ↦ by
          have hb : dynCLStream v (i + 1) = ps[i] := hbit (i + 1) (Nat.succ_lt_succ hi)
          simpa only [dynCLStream_def, dynOrbit_succ, heval_step] using hb)
      simp only [List.foldl_cons, evalDynCLWith_cons, Fin.mk_one, ↓reduceIte]
      rw [hrec, heval_step, hstep]
      ring

/-- Common-prefix transfer for `arcsin` (lines 336–345): if `L ≤ a_n(w) ≤ U` and `L, U` share the
binary continued logarithm prefix `ps`, then `a_n(w)` shares `ps` and the remaining tail is
`M̂_n(w, a_{n+1}(w))`. -/
theorem arcsinTail_common_prefix_step {n : ℕ} (hn : 1 ≤ n) {w L U : ℝ} (hw : |w| ≤ 1)
    (hL : L ≤ arcsinTail n w) (hU : arcsinTail n w ≤ U) (ps : List (Fin 2))
    (hL_gt : ∀ i < ps.length, 1 < dynOrbit i L)
    (hU_gt : ∀ i < ps.length, 1 < dynOrbit i U)
    (hL_bit : ∀ (i : ℕ) (hi : i < ps.length), dynCLStream L i = ps[i])
    (hU_bit : ∀ (i : ℕ) (hi : i < ps.length), dynCLStream U i = ps[i]) :
    (∀ (i : ℕ) (hi : i < ps.length), dynCLStream (arcsinTail n w) i = ps[i]) ∧
    evalDynCLWith ps (bihomEvalZ (arcsinHatMatrix n ps) w (arcsinTail (n + 1) w)) =
      arcsinTail n w := by
  have hprefix := dynCLStream_eq_of_mem_Icc hL hU ps hL_gt hU_gt hL_bit hU_bit
  have hrec : bihomEvalZ (arcsinStepMatrix n) w (arcsinTail (n + 1) w) = arcsinTail n w := by
    rw [bihomEvalZ_arcsinStepMatrix (by omega), arcsinTail_succ hn hw]
  refine ⟨fun i hi ↦ (hprefix i hi).1, ?_⟩
  unfold arcsinHatMatrix
  have hfold := bihomEvalZ_foldl_prodBit ps (arcsinStepMatrix n) w (arcsinTail (n + 1) w)
    (fun i hi ↦ by rw [hrec]; exact (hprefix i hi).2)
    (fun i hi ↦ by rw [hrec]; exact (hprefix i hi).1)
  rwa [hrec] at hfold

/-- One-step interval propagation for `arcsin`: if
`|a_{n+1}(w) - K'| < 2n(2n+1) ε / ((2n-1)^2 w)`, then `|a_n(w) - M^w_n(K')| < ε`. -/
theorem arcsinStep_interval_step {n : ℕ} (hn : 1 ≤ n) {w ε K' : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hbound : |arcsinTail (n + 1) w - K'| <
      (2 * (n : ℝ) * (2 * (n : ℝ) + 1) * ε) / (((2 * (n : ℝ) - 1) ^ 2) * w)) :
    |arcsinTail n w - arcsinStep n w K'| < ε := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2nm1 : 0 < 2 * (n : ℝ) - 1 := by linarith
  have hnum_pos : 0 < 2 * (n : ℝ) * (2 * (n : ℝ) + 1) := by positivity
  have hden_pos : 0 < ((2 * (n : ℝ) - 1) ^ 2) * w := by positivity
  have hw_abs : |w| ≤ 1 := abs_le.mpr ⟨by linarith, hw1⟩
  rw [arcsinTail_succ hn hw_abs]
  have hc_pos : 0 < ((2 * (n : ℝ) - 1) ^ 2) / (2 * (n : ℝ) * (2 * (n : ℝ) + 1)) * w := by
    positivity
  have hdiff : arcsinStep n w (arcsinTail (n + 1) w) - arcsinStep n w K' =
      (((2 * (n : ℝ) - 1) ^ 2) / (2 * (n : ℝ) * (2 * (n : ℝ) + 1)) * w) *
        (arcsinTail (n + 1) w - K') := by
    simp only [arcsinStep]; ring
  rw [hdiff, abs_mul, abs_of_pos hc_pos]
  rw [lt_div_iff₀ hden_pos] at hbound
  calc (((2 * (n : ℝ) - 1) ^ 2) / (2 * (n : ℝ) * (2 * (n : ℝ) + 1)) * w) *
        |arcsinTail (n + 1) w - K'|
      = (|arcsinTail (n + 1) w - K'| * (((2 * (n : ℝ) - 1) ^ 2) * w)) /
          (2 * (n : ℝ) * (2 * (n : ℝ) + 1)) := by ring
    _ < (2 * (n : ℝ) * (2 * (n : ℝ) + 1) * ε) / (2 * (n : ℝ) * (2 * (n : ℝ) + 1)) :=
        div_lt_div_of_pos_right hbound hnum_pos
    _ = ε := mul_div_cancel_left₀ _ hnum_pos.ne'

/-- Termination theorem for `arcsin` (line 316): for any `n ≥ 1`, `0 < w < 1`, and `ε > 0`,
there exists a finite recursion depth `r` and midpoint estimate `K` confining `a_n(w)` within
`< ε`. -/
theorem arcsinTail_termination {n : ℕ} (hn : 1 ≤ n) {w ε : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (hε : 0 < ε) :
    ∃ r : ℕ, |arcsinTail n w - arcsinHornerWith n r w 1| < ε := by
  have hgeom : Tendsto (fun r : ℕ ↦ ε * (w⁻¹) ^ r) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_inv₀ hw0 |>.mpr hw1)).const_mul_atTop hε
  obtain ⟨r, hr⟩ := Filter.eventually_atTop.mp ((tendsto_atTop.mp hgeom) (w / (1 - w) + 1))
  have hprop : ∀ (r m : ℕ) (δ : ℝ), 1 ≤ m → 0 < δ →
      |arcsinTail (m + r) w - 1| < δ * (w⁻¹) ^ r →
      |arcsinTail m w - arcsinHornerWith m r w 1| < δ := by
    intro r
    induction r with
    | zero =>
      intro m δ _ _ h
      simpa [arcsinHornerWith] using h
    | succ r ih =>
      intro m δ hm hδ h
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h2mm1 : 0 < 2 * (m : ℝ) - 1 := by linarith
      rw [arcsinHornerWith]
      apply arcsinStep_interval_step hm hw0 hw1.le
      apply ih (m + 1) _ (by omega) (by positivity)
      have h_eq : m + (r + 1) = (m + 1) + r := by omega
      rw [← h_eq]
      have hfac_ge : (1 : ℝ) ≤ (2 * (m : ℝ) * (2 * (m : ℝ) + 1)) / ((2 * (m : ℝ) - 1) ^ 2) := by
        rw [one_le_div (by positivity)]
        nlinarith
      have hstep_le : δ * (w⁻¹) ^ (r + 1) ≤
          ((2 * (m : ℝ) * (2 * (m : ℝ) + 1) * δ) / (((2 * (m : ℝ) - 1) ^ 2) * w)) *
            (w⁻¹) ^ r := by
        rw [pow_succ']
        have hrew : ((2 * (m : ℝ) * (2 * (m : ℝ) + 1) * δ) / (((2 * (m : ℝ) - 1) ^ 2) * w)) *
            (w⁻¹) ^ r =
            ((2 * (m : ℝ) * (2 * (m : ℝ) + 1)) / ((2 * (m : ℝ) - 1) ^ 2)) *
              (δ * (w⁻¹ * (w⁻¹) ^ r)) := by
          rw [div_eq_mul_inv, mul_inv]
          ring
        rw [hrew]
        exact le_mul_of_one_le_left (by positivity) hfac_ge
      exact lt_of_lt_of_le h hstep_le
  refine ⟨r, hprop r n ε hn hε ?_⟩
  obtain ⟨hge1, hle_up⟩ := arcsinTail_bounds (by omega : 1 ≤ n + r) hw0.le hw1
  have hnr1 : (1 : ℝ) ≤ ((n + r : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + r by omega)
  have h2nrm1 : 0 < 2 * ((n + r : ℕ) : ℝ) - 1 := by linarith
  have hcoeff_lt :
      ((2 * ((n + r : ℕ) : ℝ) - 1) ^ 2) /
        (2 * ((n + r : ℕ) : ℝ) * (2 * ((n + r : ℕ) : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hterm_nonneg : 0 ≤ ((2 * ((n + r : ℕ) : ℝ) - 1) ^ 2) /
      (2 * ((n + r : ℕ) : ℝ) * (2 * ((n + r : ℕ) : ℝ) + 1)) * w := by positivity
  have hpos_w : 0 ≤ w / (1 - w) := div_nonneg hw0.le (by linarith)
  have habs : |arcsinTail (n + r) w - 1| ≤ w / (1 - w) := by
    rw [abs_le]
    refine ⟨by linarith, ?_⟩
    have hrew : ((2 * ((n + r : ℕ) : ℝ) - 1) ^ 2 * w) /
          (2 * ((n + r : ℕ) : ℝ) * (2 * ((n + r : ℕ) : ℝ) + 1) * (1 - w)) =
        (((2 * ((n + r : ℕ) : ℝ) - 1) ^ 2) /
          (2 * ((n + r : ℕ) : ℝ) * (2 * ((n + r : ℕ) : ℝ) + 1))) * (w / (1 - w)) := by
      rw [div_mul_div_comm]
    nlinarith
  exact lt_of_le_of_lt habs (by linarith [hr r le_rfl])

end Papers.arxiv_2602_07245
