module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Le Lan, "On series involving
   $\binom{4k}{k}^{-1}$", arXiv:2609.22304 (v1), https://arxiv.org/abs/2609.22304. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22304.Preliminaries

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Harmonic-Binomial Series Evaluation for $\binom{4k}{k}^{-1}$

This module formalizes Section 4 (`Proof of Theorem 2`) and Theorem 2 of Roman Le Lan,
*On series involving $\binom{4k}{k}^{-1}$*, `arXiv:2609.22304v1`, under standard Lean axioms:

1. **Quadratic polynomial decomposition**: the polynomial $P(X) = 95X^2 - 84X + 16$ in
   $\mathbb{R}[X]$ and its expansion $8P_1 - 5P_2 + 7P_3$ in the quadratic basis from
   `Papers.arxiv_2609_22304.Preliminaries`.
2. **Logarithmic Beta-derivative geometric series exchange**: for $|z| < 256 / 27$, dominated
   convergence commutes summation with integration on $[0, 1]$ for the three families of partial
   derivatives $\partial_y B(3k, y)|_{y=k}$, $\partial_y B(3k - 2, y)|_{y=k+2}$, and
   $\partial_y B(3k - 2, y)|_{y=k+1}$ weighted by $z^k$.
3. **Sub-series decomposition and logarithmic integral reduction**: definitions and summability of
   the Section 4 series $S_1, S_2, S_3, S_4$ at $z = 9/8$, the algebraic relation
   $5S_3 - 7S_4 = S_2$, harmonic index shifts, cancellation of $\frac{4}{3}S_2$, the quartic
   factorization $9t^4 - 9t^3 + 8 = (3t^2 + 3t + 2)(3t^2 - 6t + 4)$, and the evaluation
   $S_1 + S_2 = \frac{3\pi\sqrt{3}}{8}\log 3 + \frac{135}{32}K$.
4. **Main theorem (Theorem 2)**: both the `HasSum` convergence statement and the `tsum` identity
   $$\sum_{k=1}^\infty \frac{(95k^2 - 84k + 16)(H_{4k-1} - H_{k-1}) - 25k + 12}
     {k(3k-1)(3k-2)\binom{4k}{k}}\left(\frac{9}{8}\right)^{k-1}
     = \frac{\pi\sqrt{3}}{3}\log 3 + \frac{15}{4}K.$$

## Main declarations

- `Papers.arxiv_2609_22304.harmonicSeriesPoly`,
  `Papers.arxiv_2609_22304.harmonicSeriesPoly_eq_quadBasis`
- `Papers.arxiv_2609_22304.hasSum_z_pow_mul_deriv_beta_three_mul`,
  `Papers.arxiv_2609_22304.hasSum_z_pow_mul_deriv_beta_three_mul_sub_two_add_two`,
  `Papers.arxiv_2609_22304.hasSum_z_pow_mul_deriv_beta_three_mul_sub_two_add_one`
- `Papers.arxiv_2609_22304.harmonicSeriesS1`, `Papers.arxiv_2609_22304.harmonicSeriesS2`,
  `Papers.arxiv_2609_22304.harmonicSeriesS3`, `Papers.arxiv_2609_22304.harmonicSeriesS4`
- `Papers.arxiv_2609_22304.five_mul_harmonicSeriesS3_sub_seven_mul_harmonicSeriesS4`,
  `Papers.arxiv_2609_22304.harmonic_poly_quartic_factor_poly`,
  `Papers.arxiv_2609_22304.harmonic_poly_quartic_factor`,
  `Papers.arxiv_2609_22304.harmonicSeriesS1_add_harmonicSeriesS2`,
  `Papers.arxiv_2609_22304.harmonicSeriesS2_lt_zero`,
  `Papers.arxiv_2609_22304.harmonicSeriesS1_sub_harmonicSeriesS2_ne`
- `Papers.arxiv_2609_22304.hasSum_harmonic_binomial_series`,
  `Papers.arxiv_2609_22304.tsum_harmonic_binomial_series`,
  `Papers.arxiv_2609_22304.hasSum_ninety_five_harmonic_series`,
  `Papers.arxiv_2609_22304.tsum_ninety_five_harmonic_series`,
  `Papers.arxiv_2609_22304.hasSum_harmonic_binomial_series_nat`,
  `Papers.arxiv_2609_22304.tsum_harmonic_binomial_series_nat`

## Source correspondence

- Theorem 2 (Section 1, lines 58–64; Section 4, lines 239–245):
  `harmonicSeriesPoly`, `hasSum_harmonic_binomial_series`, `tsum_harmonic_binomial_series`,
  `hasSum_ninety_five_harmonic_series`, `tsum_ninety_five_harmonic_series`,
  `hasSum_harmonic_binomial_series_nat`, `tsum_harmonic_binomial_series_nat`.
- Section 4, Equation (4.1) (lines 203–218):
  `harmonicSeriesTermS1`, `harmonicSeriesTermS2`, `harmonicSeriesTermS3`,
  `harmonicSeriesTermS4`, `harmonicSeriesS1`, `harmonicSeriesS2`, `harmonicSeriesS3`,
  `harmonicSeriesS4`, `harmonic_sub_shift_add_one`, `harmonic_sub_shift_four_mul`.
- Section 4, lines 219–238 and Equation (4.2):
  `five_mul_termS3_sub_seven_mul_termS4`,
  `five_mul_harmonicSeriesS3_sub_seven_mul_harmonicSeriesS4`,
  `hasSum_z_pow_mul_deriv_beta_three_mul`,
  `hasSum_z_pow_mul_deriv_beta_three_mul_sub_two_add_two`,
  `hasSum_z_pow_mul_deriv_beta_three_mul_sub_two_add_one`,
  `harmonic_poly_quartic_factor_poly`, `harmonic_poly_quartic_factor`,
  `neg_four_thirds_mul_harmonicSeriesS1`,
  `neg_four_thirds_mul_S1_add_S2`, `neg_four_div_twenty_seven_mul_S1_add_S2`,
  `harmonicSeriesS1_add_harmonicSeriesS2`, `harmonicSeriesS2_lt_zero`,
  `harmonicSeriesS1_sub_harmonicSeriesS2_ne`.
-/

public section

namespace Papers.arxiv_2609_22304

open Filter MeasureTheory Polynomial Set
open scoped Nat Real Topology

/-! ### Quadratic polynomial $P(X) = 95X^2 - 84X + 16$ -/

/-- The quadratic polynomial $P(X) = 95X^2 - 84X + 16$ in $\mathbb{R}[X]$. -/
noncomputable def harmonicSeriesPoly : ℝ[X] := 95 * X ^ 2 - 84 * X + 16

/-- Explicit formula for `harmonicSeriesPoly`. -/
theorem harmonicSeriesPoly_def : harmonicSeriesPoly = 95 * X ^ 2 - 84 * X + 16 := by rfl

/-- Pointwise evaluation of `harmonicSeriesPoly` on $\mathbb{R}$. -/
@[simp, grind =]
theorem eval_harmonicSeriesPoly (x : ℝ) :
    harmonicSeriesPoly.eval x = 95 * x ^ 2 - 84 * x + 16 := by
  simp [harmonicSeriesPoly_def]

/-- Expansion of $P(X) = 95X^2 - 84X + 16$ in the quadratic basis. -/
theorem harmonicSeriesPoly_eq_quadBasis :
    harmonicSeriesPoly = 8 * quadBasisOne - 5 * quadBasisTwo + 7 * quadBasisThree := by
  rw [harmonicSeriesPoly_def]
  exact quad_decomp_ninety_five

/-! ### Logarithmic Beta-derivative geometric series exchange -/

private lemma mul_cube_one_sub_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ t ^ 3 * (1 - t) :=
  mul_nonneg (pow_nonneg ht0 3) (sub_nonneg.mpr ht1)

private lemma mul_cube_one_sub_le (t : ℝ) : t ^ 3 * (1 - t) ≤ 27 / 256 := by
  have h : 0 ≤ (4 * t - 3) ^ 2 * ((4 * t + 1) ^ 2 + 2) := by positivity
  linarith

private lemma abs_mul_cube_one_sub_lt_one {z t : ℝ} (hz : |z| < 256 / 27)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : |z * t ^ 3 * (1 - t)| < 1 := by
  have h1 : 0 ≤ t ^ 3 * (1 - t) := mul_cube_one_sub_nonneg ht0 ht1
  have h2 : t ^ 3 * (1 - t) ≤ 27 / 256 := mul_cube_one_sub_le t
  rw [show z * t ^ 3 * (1 - t) = z * (t ^ 3 * (1 - t)) by ring, abs_mul, abs_of_nonneg h1]
  calc |z| * (t ^ 3 * (1 - t)) ≤ |z| * (27 / 256) := mul_le_mul_of_nonneg_left h2 (abs_nonneg z)
    _ < (256 / 27) * (27 / 256) := by nlinarith
    _ = 1 := by norm_num

private lemma intervalIntegrable_log_one_sub :
    IntervalIntegrable (fun t : ℝ ↦ Real.log (1 - t)) volume 0 1 := by
  simpa using intervalIntegrable_rpow_mul_one_sub_rpow_mul_log
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)

private lemma intervalIntegrable_weighted_log_div {z : ℝ} (hz : |z| < 256 / 27)
    {w : ℝ → ℝ} (hw_cont : ContinuousOn w (Icc 0 1)) :
    IntervalIntegrable
      (fun t : ℝ ↦ z * w t / (1 - z * t ^ 3 * (1 - t)) * Real.log (1 - t)) volume 0 1 := by
  have hden_ne : ∀ t ∈ Icc (0 : ℝ) 1, 1 - z * t ^ 3 * (1 - t) ≠ 0 := fun t ht ↦ by
    have hlt := abs_mul_cube_one_sub_lt_one hz ht.1 ht.2
    linarith [(abs_lt.mp hlt).2]
  have hcont : ContinuousOn (fun t : ℝ ↦ z * w t / (1 - z * t ^ 3 * (1 - t))) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (continuousOn_const.mul hw_cont).div
      (continuousOn_const.sub (((continuousOn_const.mul (continuous_pow 3).continuousOn).mul
        (continuous_const.sub continuous_id).continuousOn))) hden_ne
  exact intervalIntegrable_log_one_sub.continuousOn_mul hcont

private lemma hasSum_weighted_log_integral {z : ℝ} (hz : |z| < 256 / 27)
    {w : ℝ → ℝ} (hw_meas : Measurable w) (hw_bd : ∀ t ∈ Ioo (0 : ℝ) 1, |w t| ≤ 1) :
    HasSum
      (fun m : ℕ ↦ ∫ t in (0 : ℝ)..1,
        z ^ (m + 1) * w t * (t ^ 3 * (1 - t)) ^ m * Real.log (1 - t))
      (∫ t in (0 : ℝ)..1, z * w t / (1 - z * t ^ 3 * (1 - t)) * Real.log (1 - t)) := by
  let r : ℝ := |z| * (27 / 256)
  have hr0 : 0 ≤ r := mul_nonneg (abs_nonneg z) (by norm_num)
  have hr1 : r < 1 := by dsimp [r]; linarith
  let F : ℕ → ℝ → ℝ := fun m t ↦ z ^ (m + 1) * w t * (t ^ 3 * (1 - t)) ^ m * Real.log (1 - t)
  let bound : ℕ → ℝ → ℝ := fun m t ↦ |z| * r ^ m * (-Real.log (1 - t))
  have hF_meas : ∀ m : ℕ, AEStronglyMeasurable (F m) (volume.restrict (uIoc 0 1)) := fun m ↦
    ((Measurable.mul
      (((measurable_const.mul hw_meas).mul (((measurable_id.pow_const 3).mul
        (measurable_const.sub measurable_id)).pow_const m)))
      (measurable_const.sub measurable_id).log)).aestronglyMeasurable
  have hae_ne : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by rw [ae_iff]; simp
  have h_bound : ∀ m : ℕ, ∀ᵐ t ∂volume, t ∈ uIoc 0 1 → ‖F m t‖ ≤ bound m t := fun m ↦ by
    filter_upwards [hae_ne] with t ht1 ht
    rw [uIoc_of_le zero_le_one] at ht
    have ht_oo : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
    have h01 : 0 ≤ t ^ 3 * (1 - t) := mul_cube_one_sub_nonneg ht_oo.1.le ht_oo.2.le
    have hle : t ^ 3 * (1 - t) ≤ 27 / 256 := mul_cube_one_sub_le t
    have h1t : 0 < 1 - t := sub_pos.mpr ht_oo.2
    have hlog_neg : Real.log (1 - t) ≤ 0 := Real.log_nonpos h1t.le (by linarith [ht_oo.1])
    dsimp only [F, bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow,
      abs_of_nonneg h01, abs_of_nonpos hlog_neg, pow_succ']
    have hpow : |z| ^ m * (t ^ 3 * (1 - t)) ^ m ≤ r ^ m := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg z) h01)
        (mul_le_mul_of_nonneg_left hle (abs_nonneg z)) m
    have hprod1 : |z| * |z| ^ m * |w t| ≤ |z| * |z| ^ m * 1 :=
      mul_le_mul_of_nonneg_left (hw_bd t ht_oo) (by positivity)
    have hprod2 : |z| * |z| ^ m * 1 * (t ^ 3 * (1 - t)) ^ m ≤ |z| * r ^ m := by
      rw [mul_one]
      calc |z| * |z| ^ m * (t ^ 3 * (1 - t)) ^ m = |z| * (|z| ^ m * (t ^ 3 * (1 - t)) ^ m) := by
            ring
        _ ≤ |z| * r ^ m := mul_le_mul_of_nonneg_left hpow (abs_nonneg z)
    have hprod3 : |z| * |z| ^ m * |w t| * (t ^ 3 * (1 - t)) ^ m ≤ |z| * r ^ m :=
      (mul_le_mul_of_nonneg_right hprod1 (pow_nonneg h01 m)).trans hprod2
    exact mul_le_mul_of_nonneg_right hprod3 (neg_nonneg.mpr hlog_neg)
  have hbound_sum : ∀ᵐ t ∂volume, t ∈ uIoc 0 1 → Summable fun m : ℕ ↦ bound m t := by
    filter_upwards with t _
    have hsum : Summable (fun m : ℕ ↦ (|z| * (-Real.log (1 - t))) * r ^ m) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left _
    exact hsum.congr fun m ↦ by dsimp [bound]; ring
  have hbound_int : IntervalIntegrable (fun t ↦ ∑' m : ℕ, bound m t) volume 0 1 := by
    have hcongr : (fun t : ℝ ↦ ∑' m : ℕ, bound m t) =
        fun t : ℝ ↦ (|z| * (1 - r)⁻¹) * (-Real.log (1 - t)) := by
      ext t
      have hts : ∑' m : ℕ, bound m t = ∑' m : ℕ, (|z| * (-Real.log (1 - t))) * r ^ m :=
        tsum_congr fun m ↦ by dsimp [bound]; ring
      rw [hts, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]; ring
    rw [hcongr]
    exact intervalIntegrable_log_one_sub.neg.const_mul (|z| * (1 - r)⁻¹)
  have h_lim : ∀ᵐ t ∂volume, t ∈ uIoc 0 1 →
      HasSum (fun m : ℕ ↦ F m t) (z * w t / (1 - z * t ^ 3 * (1 - t)) * Real.log (1 - t)) := by
    filter_upwards with t ht
    rw [uIoc_of_le zero_le_one] at ht
    have hq_lt : |z * t ^ 3 * (1 - t)| < 1 := abs_mul_cube_one_sub_lt_one hz ht.1.le ht.2
    have hgeom := hasSum_geometric_of_abs_lt_one hq_lt
    have hmul := hgeom.mul_left (z * w t * Real.log (1 - t))
    rw [show z * w t * Real.log (1 - t) * (1 - z * t ^ 3 * (1 - t))⁻¹ =
        z * w t / (1 - z * t ^ 3 * (1 - t)) * Real.log (1 - t) by ring] at hmul
    exact hmul.congr_fun (fun m ↦ by
      dsimp only [F]
      rw [pow_succ', show (z * t ^ 3 * (1 - t)) ^ m = z ^ m * (t ^ 3 * (1 - t)) ^ m by
        rw [mul_assoc, mul_pow]]
      ring)
  exact intervalIntegral.hasSum_integral_of_dominated_convergence bound hF_meas h_bound
    hbound_sum hbound_int h_lim

/-- Dominated-convergence geometric series exchange for $\partial_y B(3k, y)|_{y=k}$ with
$|z| < 256 / 27$. -/
theorem hasSum_z_pow_mul_deriv_beta_three_mul {z : ℝ} (hz : |z| < 256 / 27) :
    HasSum
      (fun m : ℕ ↦ z ^ (m + 1) *
        deriv (fun y : ℝ ↦ ProbabilityTheory.beta (3 * (m + 1 : ℝ)) y) (m + 1 : ℝ))
      (∫ t in (0 : ℝ)..1, z * t ^ 2 / (1 - z * t ^ 3 * (1 - t)) * Real.log (1 - t)) := by
  have hsum := hasSum_weighted_log_integral hz (w := fun t : ℝ ↦ t ^ 2)
    (measurable_id.pow_const 2) fun t ht ↦ by
      rw [abs_of_nonneg (sq_nonneg t)]
      nlinarith [ht.1, ht.2]
  refine hsum.congr_fun fun m ↦ ?_
  rw [deriv_beta_right_eq_integral (by positivity) (by positivity),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have he1 : 3 * (m + 1 : ℝ) - 1 = ((3 * m + 2 : ℕ) : ℝ) := by push_cast; ring
  have he2 : (m + 1 : ℝ) - 1 = (m : ℝ) := by ring
  have hpow : (t ^ 3 * (1 - t)) ^ m = t ^ (3 * m) * (1 - t) ^ m := by rw [mul_pow, ← pow_mul]
  rw [he1, he2, Real.rpow_natCast, Real.rpow_natCast, hpow]
  ring

/-- Dominated-convergence geometric series exchange for $\partial_y B(3k - 2, y)|_{y=k+2}$ with
$|z| < 256 / 27$. -/
theorem hasSum_z_pow_mul_deriv_beta_three_mul_sub_two_add_two {z : ℝ} (hz : |z| < 256 / 27) :
    HasSum
      (fun m : ℕ ↦ z ^ (m + 1) *
        deriv (fun y : ℝ ↦ ProbabilityTheory.beta (3 * (m + 1 : ℝ) - 2) y) ((m + 1 : ℝ) + 2))
      (∫ t in (0 : ℝ)..1, z * (1 - t) ^ 2 / (1 - z * t ^ 3 * (1 - t)) * Real.log (1 - t)) := by
  have hsum := hasSum_weighted_log_integral hz (w := fun t : ℝ ↦ (1 - t) ^ 2)
    ((measurable_const.sub measurable_id).pow_const 2) fun t ht ↦ by
      rw [abs_of_nonneg (sq_nonneg (1 - t))]
      nlinarith [ht.1, ht.2]
  refine hsum.congr_fun fun m ↦ ?_
  rw [deriv_beta_right_eq_integral (by linarith : 0 < 3 * (m + 1 : ℝ) - 2) (by positivity),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have he1 : 3 * (m + 1 : ℝ) - 2 - 1 = ((3 * m : ℕ) : ℝ) := by push_cast; ring
  have he2 : ((m + 1 : ℝ) + 2) - 1 = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
  have hpow : (t ^ 3 * (1 - t)) ^ m = t ^ (3 * m) * (1 - t) ^ m := by rw [mul_pow, ← pow_mul]
  rw [he1, he2, Real.rpow_natCast, Real.rpow_natCast, hpow]
  ring

/-- Dominated-convergence geometric series exchange for $\partial_y B(3k - 2, y)|_{y=k+1}$ with
$|z| < 256 / 27$. -/
theorem hasSum_z_pow_mul_deriv_beta_three_mul_sub_two_add_one {z : ℝ} (hz : |z| < 256 / 27) :
    HasSum
      (fun m : ℕ ↦ z ^ (m + 1) *
        deriv (fun y : ℝ ↦ ProbabilityTheory.beta (3 * (m + 1 : ℝ) - 2) y) ((m + 1 : ℝ) + 1))
      (∫ t in (0 : ℝ)..1, z * (1 - t) / (1 - z * t ^ 3 * (1 - t)) * Real.log (1 - t)) := by
  have hsum := hasSum_weighted_log_integral hz (w := fun t : ℝ ↦ 1 - t)
    (measurable_const.sub measurable_id) fun t ht ↦ by
      rw [abs_of_nonneg (sub_nonneg.mpr ht.2.le)]
      linarith [ht.1]
  refine hsum.congr_fun fun m ↦ ?_
  rw [deriv_beta_right_eq_integral (by linarith : 0 < 3 * (m + 1 : ℝ) - 2) (by positivity),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have he1 : 3 * (m + 1 : ℝ) - 2 - 1 = ((3 * m : ℕ) : ℝ) := by push_cast; ring
  have he2 : ((m + 1 : ℝ) + 1) - 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  have hpow : (t ^ 3 * (1 - t)) ^ m = t ^ (3 * m) * (1 - t) ^ m := by rw [mul_pow, ← pow_mul]
  rw [he1, he2, Real.rpow_natCast, Real.rpow_natCast, hpow]
  ring

/-! ### Harmonic shift identities and Section 4 sub-series -/

/-- Harmonic number shift identity: for $k \ge 1$,
$H_{4k - 1} - H_{k - 1} = (H_{4k - 1} - H_{k + 1}) + \frac{1}{k} + \frac{1}{k + 1}$. -/
theorem harmonic_sub_shift_add_one {k : ℕ} (hk : 1 ≤ k) :
    (harmonic (4 * k - 1) : ℝ) - (harmonic (k - 1) : ℝ) =
      ((harmonic (4 * k - 1) : ℝ) - (harmonic (k + 1) : ℝ)) +
        (1 / (k : ℝ) + 1 / ((k : ℝ) + 1)) := by
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  have h1 : (harmonic (k + 1) : ℝ) = (harmonic k : ℝ) + 1 / ((k : ℝ) + 1) := by
    rw [harmonic_succ]; push_cast; ring
  have h2 : (harmonic k : ℝ) = (harmonic (k - 1) : ℝ) + 1 / (k : ℝ) := by
    conv_lhs => rw [hk_eq]
    rw [harmonic_succ, ← hk_eq]; push_cast; ring
  linarith

/-- Harmonic number shift identity: for $k \ge 1$,
$H_{4k - 1} - H_{k - 1} = (H_{4k - 2} - H_k) + \frac{1}{4k - 1} + \frac{1}{k}$. -/
theorem harmonic_sub_shift_four_mul {k : ℕ} (hk : 1 ≤ k) :
    (harmonic (4 * k - 1) : ℝ) - (harmonic (k - 1) : ℝ) =
      ((harmonic (4 * k - 2) : ℝ) - (harmonic k : ℝ)) +
        (1 / (4 * (k : ℝ) - 1) + 1 / (k : ℝ)) := by
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  have h4_eq : 4 * k - 1 = (4 * k - 2) + 1 := by omega
  have h1 : (harmonic (4 * k - 1) : ℝ) =
      (harmonic (4 * k - 2) : ℝ) + 1 / (4 * (k : ℝ) - 1) := by
    conv_lhs => rw [h4_eq]
    rw [harmonic_succ, ← h4_eq, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
      Nat.cast_sub (by omega : 1 ≤ 4 * k)]
    push_cast; ring
  have h2 : (harmonic k : ℝ) = (harmonic (k - 1) : ℝ) + 1 / (k : ℝ) := by
    conv_lhs => rw [hk_eq]
    rw [harmonic_succ, ← hk_eq]; push_cast; ring
  linarith

/-- The $(m + 1)$-th term of the harmonic sub-series $S_1$ with parameter $z = 9 / 8$. -/
noncomputable def harmonicSeriesTermS1 (m : ℕ) : ℝ :=
  let k : ℝ := ((m + 1 : ℕ) : ℝ)
  (harmonicSeriesPoly.eval k * ((harmonic (4 * (m + 1) - 1) : ℝ) - (harmonic m : ℝ))) /
      (k * (3 * k - 1) * (3 * k - 2) * ((4 * (m + 1)).choose (m + 1) : ℝ)) *
    (9 / 8 : ℝ) ^ (m + 1)

/-- Explicit formula for `harmonicSeriesTermS1`. -/
theorem harmonicSeriesTermS1_def (m : ℕ) :
    harmonicSeriesTermS1 m =
      (harmonicSeriesPoly.eval ((m + 1 : ℕ) : ℝ) *
          ((harmonic (4 * (m + 1) - 1) : ℝ) - (harmonic m : ℝ))) /
        (((m + 1 : ℕ) : ℝ) * (3 * ((m + 1 : ℕ) : ℝ) - 1) * (3 * ((m + 1 : ℕ) : ℝ) - 2) *
          ((4 * (m + 1)).choose (m + 1) : ℝ)) *
      (9 / 8 : ℝ) ^ (m + 1) := by rfl

/-- The $(m + 1)$-th term of the rational remainder sub-series $S_2$ with parameter $z = 9 / 8$. -/
noncomputable def harmonicSeriesTermS2 (m : ℕ) : ℝ :=
  let k : ℝ := ((m + 1 : ℕ) : ℝ)
  (-25 * k + 12) / (k * (3 * k - 1) * (3 * k - 2) * ((4 * (m + 1)).choose (m + 1) : ℝ)) *
    (9 / 8 : ℝ) ^ (m + 1)

/-- Explicit formula for `harmonicSeriesTermS2`. -/
theorem harmonicSeriesTermS2_def (m : ℕ) :
    harmonicSeriesTermS2 m =
      (-25 * ((m + 1 : ℕ) : ℝ) + 12) /
        (((m + 1 : ℕ) : ℝ) * (3 * ((m + 1 : ℕ) : ℝ) - 1) * (3 * ((m + 1 : ℕ) : ℝ) - 2) *
          ((4 * (m + 1)).choose (m + 1) : ℝ)) *
      (9 / 8 : ℝ) ^ (m + 1) := by rfl

/-- The $(m + 1)$-th term of the first shift-remainder sub-series $S_3$. -/
noncomputable def harmonicSeriesTermS3 (m : ℕ) : ℝ :=
  let k : ℝ := ((m + 1 : ℕ) : ℝ)
  ((k + 1) * (1 / k + 1 / (k + 1))) /
      ((3 * k - 1) * (3 * k - 2) * ((4 * (m + 1)).choose (m + 1) : ℝ)) *
    (9 / 8 : ℝ) ^ (m + 1)

/-- Explicit formula for `harmonicSeriesTermS3`. -/
theorem harmonicSeriesTermS3_def (m : ℕ) :
    harmonicSeriesTermS3 m =
      ((((m + 1 : ℕ) : ℝ) + 1) * (1 / ((m + 1 : ℕ) : ℝ) + 1 / (((m + 1 : ℕ) : ℝ) + 1))) /
        ((3 * ((m + 1 : ℕ) : ℝ) - 1) * (3 * ((m + 1 : ℕ) : ℝ) - 2) *
          ((4 * (m + 1)).choose (m + 1) : ℝ)) *
      (9 / 8 : ℝ) ^ (m + 1) := by rfl

/-- The $(m + 1)$-th term of the second shift-remainder sub-series $S_4$. -/
noncomputable def harmonicSeriesTermS4 (m : ℕ) : ℝ :=
  let k : ℝ := ((m + 1 : ℕ) : ℝ)
  ((4 * k - 1) * (1 / (4 * k - 1) + 1 / k)) /
      ((3 * k - 1) * (3 * k - 2) * ((4 * (m + 1)).choose (m + 1) : ℝ)) *
    (9 / 8 : ℝ) ^ (m + 1)

/-- Explicit formula for `harmonicSeriesTermS4`. -/
theorem harmonicSeriesTermS4_def (m : ℕ) :
    harmonicSeriesTermS4 m =
      ((4 * ((m + 1 : ℕ) : ℝ) - 1) * (1 / (4 * ((m + 1 : ℕ) : ℝ) - 1) + 1 / ((m + 1 : ℕ) : ℝ))) /
        ((3 * ((m + 1 : ℕ) : ℝ) - 1) * (3 * ((m + 1 : ℕ) : ℝ) - 2) *
          ((4 * (m + 1)).choose (m + 1) : ℝ)) *
      (9 / 8 : ℝ) ^ (m + 1) := by rfl

/-- Sum $S_1$ of the harmonic-binomial series with factor $(9 / 8)^k$. -/
noncomputable def harmonicSeriesS1 : ℝ := ∑' m : ℕ, harmonicSeriesTermS1 m

/-- Explicit series definition of `harmonicSeriesS1`. -/
theorem harmonicSeriesS1_def : harmonicSeriesS1 = ∑' m : ℕ, harmonicSeriesTermS1 m := by rfl

/-- Sum $S_2$ of the rational remainder series with factor $(9 / 8)^k$. -/
noncomputable def harmonicSeriesS2 : ℝ := ∑' m : ℕ, harmonicSeriesTermS2 m

/-- Explicit series definition of `harmonicSeriesS2`. -/
theorem harmonicSeriesS2_def : harmonicSeriesS2 = ∑' m : ℕ, harmonicSeriesTermS2 m := by rfl

/-- Sum $S_3$ of the first shift-remainder series. -/
noncomputable def harmonicSeriesS3 : ℝ := ∑' m : ℕ, harmonicSeriesTermS3 m

/-- Explicit series definition of `harmonicSeriesS3`. -/
theorem harmonicSeriesS3_def : harmonicSeriesS3 = ∑' m : ℕ, harmonicSeriesTermS3 m := by rfl

/-- Sum $S_4$ of the second shift-remainder series. -/
noncomputable def harmonicSeriesS4 : ℝ := ∑' m : ℕ, harmonicSeriesTermS4 m

/-- Explicit series definition of `harmonicSeriesS4`. -/
theorem harmonicSeriesS4_def : harmonicSeriesS4 = ∑' m : ℕ, harmonicSeriesTermS4 m := by rfl

/-- Termwise cancellation identity $5 S_3(m) - 7 S_4(m) = S_2(m)$. -/
theorem five_mul_termS3_sub_seven_mul_termS4 (m : ℕ) :
    5 * harmonicSeriesTermS3 m - 7 * harmonicSeriesTermS4 m = harmonicSeriesTermS2 m := by
  rw [harmonicSeriesTermS3_def, harmonicSeriesTermS4_def, harmonicSeriesTermS2_def]
  have hk0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hk1 : ((m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
  have h4k : 4 * ((m + 1 : ℕ) : ℝ) - 1 ≠ 0 := by linarith
  have hp1 : (((m + 1 : ℕ) : ℝ) + 1) *
      (1 / ((m + 1 : ℕ) : ℝ) + 1 / (((m + 1 : ℕ) : ℝ) + 1)) =
      (2 * ((m + 1 : ℕ) : ℝ) + 1) / ((m + 1 : ℕ) : ℝ) := by
    field_simp [hk0, hk1]; ring
  have hp2 : (4 * ((m + 1 : ℕ) : ℝ) - 1) *
      (1 / (4 * ((m + 1 : ℕ) : ℝ) - 1) + 1 / ((m + 1 : ℕ) : ℝ)) =
      (5 * ((m + 1 : ℕ) : ℝ) - 1) / ((m + 1 : ℕ) : ℝ) := by
    field_simp [hk0, h4k]; ring
  rw [hp1, hp2, div_div, div_div,
    show ((m + 1 : ℕ) : ℝ) * ((3 * ((m + 1 : ℕ) : ℝ) - 1) * (3 * ((m + 1 : ℕ) : ℝ) - 2) *
      ((4 * (m + 1)).choose (m + 1) : ℝ)) =
      ((m + 1 : ℕ) : ℝ) * (3 * ((m + 1 : ℕ) : ℝ) - 1) * (3 * ((m + 1 : ℕ) : ℝ) - 2) *
        ((4 * (m + 1)).choose (m + 1) : ℝ) by ring]
  ring

private lemma beta_three_mul_sub_two_le (m j : ℕ) :
    0 ≤ ProbabilityTheory.beta (3 * (m : ℝ) + 1) ((m : ℝ) + (j : ℝ) + 2) ∧
      ProbabilityTheory.beta (3 * (m : ℝ) + 1) ((m : ℝ) + (j : ℝ) + 2) ≤ (27 / 256 : ℝ) ^ m := by
  have ha : (0 : ℝ) < 3 * (m : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (m : ℝ) + (j : ℝ) + 2 := by positivity
  rw [← TauCeti.integral_rpow_mul_one_sub_rpow ha hb]
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ t ^ ((3 * (m : ℝ) + 1) - 1) * (1 - t) ^ (((m : ℝ) + (j : ℝ) + 2) - 1))
      volume 0 1 :=
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hb ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩
  have hnonneg : ∀ t ∈ Icc (0 : ℝ) 1,
      0 ≤ t ^ ((3 * (m : ℝ) + 1) - 1) * (1 - t) ^ (((m : ℝ) + (j : ℝ) + 2) - 1) := fun t ht ↦
    mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)
  have hle : ∀ t ∈ Icc (0 : ℝ) 1,
      t ^ ((3 * (m : ℝ) + 1) - 1) * (1 - t) ^ (((m : ℝ) + (j : ℝ) + 2) - 1) ≤
        (27 / 256 : ℝ) ^ m := fun t ht ↦ by
    have he1 : (3 * (m : ℝ) + 1) - 1 = ((3 * m : ℕ) : ℝ) := by push_cast; ring
    have he2 : ((m : ℝ) + (j : ℝ) + 2) - 1 = ((m + (j + 1) : ℕ) : ℝ) := by push_cast; ring
    have hpow : (t ^ 3 * (1 - t)) ^ m = t ^ (3 * m) * (1 - t) ^ m := by rw [mul_pow, ← pow_mul]
    rw [he1, he2, Real.rpow_natCast, Real.rpow_natCast, pow_add]
    have h1t0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have h1t1 : (1 - t) ^ (j + 1) ≤ 1 := pow_le_one₀ h1t0 (by linarith [ht.1])
    have hprod : t ^ (3 * m) * ((1 - t) ^ m * (1 - t) ^ (j + 1)) =
        (t ^ 3 * (1 - t)) ^ m * (1 - t) ^ (j + 1) := by
      rw [hpow]; ring
    rw [hprod]
    calc (t ^ 3 * (1 - t)) ^ m * (1 - t) ^ (j + 1)
        ≤ (t ^ 3 * (1 - t)) ^ m * 1 :=
          mul_le_mul_of_nonneg_left h1t1 (pow_nonneg (mul_cube_one_sub_nonneg ht.1 ht.2) m)
      _ = (t ^ 3 * (1 - t)) ^ m := mul_one _
      _ ≤ (27 / 256 : ℝ) ^ m :=
          pow_le_pow_left₀ (mul_cube_one_sub_nonneg ht.1 ht.2) (mul_cube_one_sub_le t) m
  constructor
  · exact intervalIntegral.integral_nonneg zero_le_one hnonneg
  · have hconst : ∫ _t in (0 : ℝ)..1, (27 / 256 : ℝ) ^ m = (27 / 256 : ℝ) ^ m := by
      simp
    calc ∫ t in (0 : ℝ)..1,
          t ^ ((3 * (m : ℝ) + 1) - 1) * (1 - t) ^ (((m : ℝ) + (j : ℝ) + 2) - 1)
        ≤ ∫ _t in (0 : ℝ)..1, (27 / 256 : ℝ) ^ m :=
          intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const hle
      _ = (27 / 256 : ℝ) ^ m := hconst

private lemma summable_beta_shift_remainder (f : ℕ → ℝ) (j : ℕ)
    (hf0 : ∀ m : ℕ, 0 ≤ f m) (hf2 : ∀ m : ℕ, f m ≤ 2) :
    Summable (fun m : ℕ ↦ (3 / 4 : ℝ) *
      ProbabilityTheory.beta (3 * (m : ℝ) + 1) ((m : ℝ) + (j : ℝ) + 2) *
      f m * (9 / 8 : ℝ) ^ (m + 1)) := by
  have hgeom : Summable (fun m : ℕ ↦ (27 / 16 : ℝ) * (243 / 2048 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_norm_bounded hgeom fun m ↦ ?_
  obtain ⟨hb0, hble⟩ := beta_three_mul_sub_two_le m j
  have hnn : 0 ≤ (3 / 4 : ℝ) *
      ProbabilityTheory.beta (3 * (m : ℝ) + 1) ((m : ℝ) + (j : ℝ) + 2) *
      f m * (9 / 8 : ℝ) ^ (m + 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hb0) (hf0 m)) (by positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  calc _ ≤ (3 / 4 : ℝ) * (27 / 256 : ℝ) ^ m * 2 * (9 / 8 : ℝ) ^ (m + 1) := by
        gcongr
        · exact hf0 m
        · exact hf2 m
    _ = (27 / 16 : ℝ) * ((27 / 256 : ℝ) * (9 / 8 : ℝ)) ^ m := by
        rw [pow_succ', mul_pow]; ring
    _ = (27 / 16 : ℝ) * (243 / 2048 : ℝ) ^ m := by norm_num

/-- Summability of the shift-remainder series $S_3$. -/
theorem summable_harmonicSeriesTermS3 : Summable harmonicSeriesTermS3 := by
  have hs := summable_beta_shift_remainder
    (fun m : ℕ ↦ 1 / ((m + 1 : ℕ) : ℝ) + 1 / (((m + 1 : ℕ) : ℝ) + 1)) 1
    (fun m ↦ by positivity) fun m ↦ by
      have hk : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
      linarith [div_le_one_of_le₀ hk (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)),
        div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1)
          (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1)]
  refine hs.congr fun m ↦ ?_
  have hbeta := add_one_div_choose_four_mul_eq_beta (by omega : 1 ≤ m + 1)
  have hbeq : ProbabilityTheory.beta (3 * (m : ℝ) + 1) ((m : ℝ) + (1 : ℕ) + 2) =
      ProbabilityTheory.beta (3 * ((m + 1 : ℕ) : ℝ) - 2) (((m + 1 : ℕ) : ℝ) + 2) := by
    congr 1 <;> push_cast <;> ring
  rw [harmonicSeriesTermS3_def, hbeq, ← hbeta]; ring

/-- Summability of the shift-remainder series $S_4$. -/
theorem summable_harmonicSeriesTermS4 : Summable harmonicSeriesTermS4 := by
  have hs := summable_beta_shift_remainder
    (fun m : ℕ ↦ 1 / (4 * ((m + 1 : ℕ) : ℝ) - 1) + 1 / ((m + 1 : ℕ) : ℝ)) 0
    (fun m ↦ by
      have hk : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
      have h4 : 0 ≤ 4 * ((m + 1 : ℕ) : ℝ) - 1 := by linarith
      positivity) fun m ↦ by
      have hk : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
      have h4 : (1 : ℝ) ≤ 4 * ((m + 1 : ℕ) : ℝ) - 1 := by linarith
      linarith [div_le_one_of_le₀ h4 (by linarith : (0 : ℝ) ≤ 4 * ((m + 1 : ℕ) : ℝ) - 1),
        div_le_one_of_le₀ hk (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ))]
  refine hs.congr fun m ↦ ?_
  have hbeta := four_mul_sub_one_div_choose_four_mul_eq_beta (by omega : 1 ≤ m + 1)
  have hbeq : ProbabilityTheory.beta (3 * (m : ℝ) + 1) ((m : ℝ) + (0 : ℕ) + 2) =
      ProbabilityTheory.beta (3 * ((m + 1 : ℕ) : ℝ) - 2) (((m + 1 : ℕ) : ℝ) + 1) := by
    congr 1 <;> push_cast <;> ring
  rw [harmonicSeriesTermS4_def, hbeq, ← hbeta]; ring

/-- Convergence identity $S_2 = 5 S_3 - 7 S_4$. -/
theorem hasSum_harmonicSeriesTermS2 :
    HasSum harmonicSeriesTermS2 (5 * harmonicSeriesS3 - 7 * harmonicSeriesS4) := by
  have hsum := ((summable_harmonicSeriesTermS3.hasSum.mul_left 5).sub
    (summable_harmonicSeriesTermS4.hasSum.mul_left 7))
  rw [← harmonicSeriesS3_def, ← harmonicSeriesS4_def] at hsum
  exact hsum.congr_fun fun m ↦ (five_mul_termS3_sub_seven_mul_termS4 m).symm

/-- Summability of the rational remainder series $S_2$. -/
theorem summable_harmonicSeriesTermS2 : Summable harmonicSeriesTermS2 :=
  hasSum_harmonicSeriesTermS2.summable

/-- Value relation $5 S_3 - 7 S_4 = S_2$. -/
theorem five_mul_harmonicSeriesS3_sub_seven_mul_harmonicSeriesS4 :
    5 * harmonicSeriesS3 - 7 * harmonicSeriesS4 = harmonicSeriesS2 :=
  hasSum_harmonicSeriesTermS2.tsum_eq.symm.trans harmonicSeriesS2_def.symm

private lemma harmonic_term_one_eq_deriv_beta (m : ℕ) :
    ((harmonic (4 * (m + 1) - 1) : ℝ) - (harmonic m : ℝ)) /
        (((m + 1 : ℕ) : ℝ) * ((4 * (m + 1)).choose (m + 1) : ℝ)) * (9 / 8 : ℝ) ^ (m + 1) =
      -(3 / 4 : ℝ) * ((9 / 8 : ℝ) ^ (m + 1) *
        deriv (fun y : ℝ ↦ ProbabilityTheory.beta (3 * (m + 1 : ℝ)) y) (m + 1 : ℝ)) := by
  have hbeta := one_div_mul_choose_four_mul_eq_beta (by omega : 1 ≤ m + 1)
  have hder := beta_mul_harmonic_sub_eq_neg_deriv_beta_right
    (n := m + 1) (m := 3 * (m + 1)) (by omega) (by omega)
  rw [show m + 1 + 3 * (m + 1) - 1 = 4 * (m + 1) - 1 by omega,
    show m + 1 - 1 = m by omega] at hder
  have h3m : ((3 * (m + 1) : ℕ) : ℝ) = 3 * (m + 1 : ℝ) := by push_cast; ring
  have hm1 : ((m + 1 : ℕ) : ℝ) = (m + 1 : ℝ) := by push_cast; ring
  rw [h3m, hm1] at hder; rw [hm1] at hbeta ⊢
  rw [show ((harmonic (4 * (m + 1) - 1) : ℝ) - (harmonic m : ℝ)) /
        ((m + 1 : ℝ) * ((4 * (m + 1)).choose (m + 1) : ℝ)) * (9 / 8 : ℝ) ^ (m + 1) =
      (1 / ((m + 1 : ℝ) * ((4 * (m + 1)).choose (m + 1) : ℝ))) *
        ((harmonic (4 * (m + 1) - 1) : ℝ) - (harmonic m : ℝ)) * (9 / 8 : ℝ) ^ (m + 1) by ring,
    hbeta, mul_assoc (3 / 4 : ℝ), hder]
  ring

private lemma harmonic_term_two_eq_deriv_beta (m : ℕ) :
    (((m + 1 : ℕ) : ℝ) + 1) *
        ((harmonic (4 * (m + 1) - 1) : ℝ) - (harmonic ((m + 1) + 1) : ℝ)) /
        ((3 * ((m + 1 : ℕ) : ℝ) - 1) * (3 * ((m + 1 : ℕ) : ℝ) - 2) *
          ((4 * (m + 1)).choose (m + 1) : ℝ)) * (9 / 8 : ℝ) ^ (m + 1) =
      -(3 / 4 : ℝ) * ((9 / 8 : ℝ) ^ (m + 1) *
        deriv (fun y : ℝ ↦ ProbabilityTheory.beta (3 * (m + 1 : ℝ) - 2) y) ((m + 1 : ℝ) + 2)) := by
  have hbeta := add_one_div_choose_four_mul_eq_beta (by omega : 1 ≤ m + 1)
  have hder := beta_mul_harmonic_sub_eq_neg_deriv_beta_right
    (n := (m + 1) + 2) (m := 3 * (m + 1) - 2) (by omega) (by omega)
  rw [show (m + 1) + 2 + (3 * (m + 1) - 2) - 1 = 4 * (m + 1) - 1 by omega,
    show (m + 1) + 2 - 1 = (m + 1) + 1 by omega] at hder
  have h3m2 : ((3 * (m + 1) - 2 : ℕ) : ℝ) = 3 * (m + 1 : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ 3 * (m + 1))]; push_cast; ring
  have hm1 : ((m + 1 : ℕ) : ℝ) = (m + 1 : ℝ) := by push_cast; ring
  have hm3 : (((m + 1) + 2 : ℕ) : ℝ) = (m + 1 : ℝ) + 2 := by push_cast; ring
  rw [hm1] at hbeta ⊢; rw [h3m2, hm3] at hder
  rw [show ((m + 1 : ℝ) + 1) *
        ((harmonic (4 * (m + 1) - 1) : ℝ) - (harmonic ((m + 1) + 1) : ℝ)) /
        ((3 * (m + 1 : ℝ) - 1) * (3 * (m + 1 : ℝ) - 2) * ((4 * (m + 1)).choose (m + 1) : ℝ)) *
        (9 / 8 : ℝ) ^ (m + 1) =
      (((m + 1 : ℝ) + 1) / ((3 * (m + 1 : ℝ) - 1) * (3 * (m + 1 : ℝ) - 2) *
        ((4 * (m + 1)).choose (m + 1) : ℝ))) *
        ((harmonic (4 * (m + 1) - 1) : ℝ) - (harmonic ((m + 1) + 1) : ℝ)) *
        (9 / 8 : ℝ) ^ (m + 1) by ring,
    hbeta, mul_assoc (3 / 4 : ℝ), hder]
  ring

private lemma harmonic_term_three_eq_deriv_beta (m : ℕ) :
    (4 * ((m + 1 : ℕ) : ℝ) - 1) *
        ((harmonic (4 * (m + 1) - 2) : ℝ) - (harmonic (m + 1) : ℝ)) /
        ((3 * ((m + 1 : ℕ) : ℝ) - 1) * (3 * ((m + 1 : ℕ) : ℝ) - 2) *
          ((4 * (m + 1)).choose (m + 1) : ℝ)) * (9 / 8 : ℝ) ^ (m + 1) =
      -(3 / 4 : ℝ) * ((9 / 8 : ℝ) ^ (m + 1) *
        deriv (fun y : ℝ ↦ ProbabilityTheory.beta (3 * (m + 1 : ℝ) - 2) y) ((m + 1 : ℝ) + 1)) := by
  have hbeta := four_mul_sub_one_div_choose_four_mul_eq_beta (by omega : 1 ≤ m + 1)
  have hder := beta_mul_harmonic_sub_eq_neg_deriv_beta_right
    (n := (m + 1) + 1) (m := 3 * (m + 1) - 2) (by omega) (by omega)
  rw [show (m + 1) + 1 + (3 * (m + 1) - 2) - 1 = 4 * (m + 1) - 2 by omega,
    show (m + 1) + 1 - 1 = m + 1 by omega] at hder
  have h3m2 : ((3 * (m + 1) - 2 : ℕ) : ℝ) = 3 * (m + 1 : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ 3 * (m + 1))]; push_cast; ring
  have hm1 : ((m + 1 : ℕ) : ℝ) = (m + 1 : ℝ) := by push_cast; ring
  have hm2 : (((m + 1) + 1 : ℕ) : ℝ) = (m + 1 : ℝ) + 1 := by push_cast; ring
  rw [hm1] at hbeta ⊢; rw [h3m2, hm2] at hder
  rw [show (4 * (m + 1 : ℝ) - 1) *
        ((harmonic (4 * (m + 1) - 2) : ℝ) - (harmonic (m + 1) : ℝ)) /
        ((3 * (m + 1 : ℝ) - 1) * (3 * (m + 1 : ℝ) - 2) * ((4 * (m + 1)).choose (m + 1) : ℝ)) *
        (9 / 8 : ℝ) ^ (m + 1) =
      ((4 * (m + 1 : ℝ) - 1) / ((3 * (m + 1 : ℝ) - 1) * (3 * (m + 1 : ℝ) - 2) *
        ((4 * (m + 1)).choose (m + 1) : ℝ))) *
        ((harmonic (4 * (m + 1) - 2) : ℝ) - (harmonic (m + 1) : ℝ)) *
        (9 / 8 : ℝ) ^ (m + 1) by ring,
    hbeta, mul_assoc (3 / 4 : ℝ), hder]
  ring

private lemma harmonicSeriesTermS1_decomp (m : ℕ) :
    harmonicSeriesTermS1 m =
      -(3 / 4 : ℝ) *
          (8 * ((9 / 8 : ℝ) ^ (m + 1) *
            deriv (fun y : ℝ ↦ ProbabilityTheory.beta (3 * (m + 1 : ℝ)) y) (m + 1 : ℝ)) -
          5 * ((9 / 8 : ℝ) ^ (m + 1) *
            deriv (fun y : ℝ ↦ ProbabilityTheory.beta (3 * (m + 1 : ℝ) - 2) y)
              ((m + 1 : ℝ) + 2)) +
          7 * ((9 / 8 : ℝ) ^ (m + 1) *
            deriv (fun y : ℝ ↦ ProbabilityTheory.beta (3 * (m + 1 : ℝ) - 2) y)
              ((m + 1 : ℝ) + 1))) -
        harmonicSeriesTermS2 m := by
  rw [harmonicSeriesTermS1_def, ← five_mul_termS3_sub_seven_mul_termS4,
    harmonicSeriesTermS3_def, harmonicSeriesTermS4_def]
  set k : ℝ := ((m + 1 : ℕ) : ℝ)
  set ch : ℝ := ((4 * (m + 1)).choose (m + 1) : ℝ)
  set d : ℝ := (3 * k - 1) * (3 * k - 2) * ch
  set z : ℝ := (9 / 8 : ℝ) ^ (m + 1)
  have hpoly : harmonicSeriesPoly.eval k =
      8 * ((3 * k - 1) * (3 * k - 2)) - 5 * (k * (k + 1)) + 7 * (k * (4 * k - 1)) := by
    have hp := congrArg (Polynomial.eval k) harmonicSeriesPoly_eq_quadBasis
    simpa [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      eval_quadBasisOne, eval_quadBasisTwo, eval_quadBasisThree] using hp
  have hs1 := harmonic_sub_shift_add_one (by omega : 1 ≤ m + 1)
  have hs2 := harmonic_sub_shift_four_mul (by omega : 1 ≤ m + 1)
  rw [show (m + 1) - 1 = m by omega] at hs1 hs2
  have hk0 : k ≠ 0 := by dsimp [k]; positivity
  have hk_ge : (1 : ℝ) ≤ k := by dsimp [k]; exact_mod_cast (by omega : 1 ≤ m + 1)
  have h3k1 : 3 * k - 1 ≠ 0 := by linarith
  have h3k2 : 3 * k - 2 ≠ 0 := by linarith
  have hch : ch ≠ 0 := by dsimp [ch]; exact Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  let Δ := (harmonic (4 * (m + 1) - 1) : ℝ) - (harmonic m : ℝ)
  have hsplit : harmonicSeriesPoly.eval k * Δ / (k * (3 * k - 1) * (3 * k - 2) * ch) * z =
      8 * (Δ / (k * ch) * z) - 5 * ((k + 1) * Δ / d * z) +
        7 * ((4 * k - 1) * Δ / d * z) := by
    rw [hpoly]; dsimp only [d]; field_simp [hk0, h3k1, h3k2, hch]
  have ht2 : (k + 1) * Δ / d * z =
      (k + 1) * ((harmonic (4 * (m + 1) - 1) : ℝ) - (harmonic ((m + 1) + 1) : ℝ)) / d * z +
      (k + 1) * (1 / k + 1 / (k + 1)) / d * z := by
    dsimp only [Δ]; rw [hs1]; ring
  have ht3 : (4 * k - 1) * Δ / d * z =
      (4 * k - 1) * ((harmonic (4 * (m + 1) - 2) : ℝ) - (harmonic (m + 1) : ℝ)) / d * z +
      (4 * k - 1) * (1 / (4 * k - 1) + 1 / k) / d * z := by
    dsimp only [Δ]; rw [hs2]; ring
  have he1 := harmonic_term_one_eq_deriv_beta m
  have he2 := harmonic_term_two_eq_deriv_beta m
  have he3 := harmonic_term_three_eq_deriv_beta m
  dsimp only [k, ch, d, z, Δ] at hsplit ht2 ht3 ⊢
  rw [hsplit, ht2, ht3, he1, he2, he3]
  ring

private lemma abs_nine_div_eight_lt : |(9 / 8 : ℝ)| < 256 / 27 := by norm_num

/-- Quartic polynomial factorization $9X^4 - 9X^3 + 8 = (3X^2 + 3X + 2)(3X^2 - 6X + 4)$ in
$\mathbb{R}[X]$. -/
theorem harmonic_poly_quartic_factor_poly :
    (9 : ℝ[X]) * X ^ 4 - 9 * X ^ 3 + 8 = (3 * X ^ 2 + 3 * X + 2) * (3 * X ^ 2 - 6 * X + 4) := by
  ring

/-- Quartic polynomial factorization $9t^4 - 9t^3 + 8 = (3t^2 + 3t + 2)(3t^2 - 6t + 4)$. -/
theorem harmonic_poly_quartic_factor (t : ℝ) :
    9 * t ^ 4 - 9 * t ^ 3 + 8 = (3 * t ^ 2 + 3 * t + 2) * (3 * t ^ 2 - 6 * t + 4) := by
  ring

private lemma three_mul_sq_add_three_mul_add_two_pos (t : ℝ) : 0 < 3 * t ^ 2 + 3 * t + 2 := by
  nlinarith [sq_nonneg (2 * t + 1)]

private lemma three_mul_sq_sub_six_mul_add_four_pos (t : ℝ) : 0 < 3 * t ^ 2 - 6 * t + 4 := by
  nlinarith [sq_nonneg (t - 1)]

private lemma hasSum_neg_four_thirds_mul_S1_add_S2 :
    HasSum (fun m : ℕ ↦ -(4 / 3 : ℝ) * (harmonicSeriesTermS1 m + harmonicSeriesTermS2 m))
      (∫ t in (0 : ℝ)..1,
        9 * (3 * t ^ 2 + 3 * t + 2) / (9 * t ^ 4 - 9 * t ^ 3 + 8) * Real.log (1 - t)) := by
  have h1 := (hasSum_z_pow_mul_deriv_beta_three_mul abs_nine_div_eight_lt).mul_left 8
  have h2 := (hasSum_z_pow_mul_deriv_beta_three_mul_sub_two_add_two
    abs_nine_div_eight_lt).mul_left 5
  have h3 := (hasSum_z_pow_mul_deriv_beta_three_mul_sub_two_add_one
    abs_nine_div_eight_lt).mul_left 7
  have hcomb := (h1.sub h2).add h3
  have hi1 : IntervalIntegrable
      (fun t : ℝ ↦ (9 / 8 : ℝ) * t ^ 2 / (1 - (9 / 8 : ℝ) * t ^ 3 * (1 - t)) * Real.log (1 - t))
      volume 0 1 :=
    intervalIntegrable_weighted_log_div abs_nine_div_eight_lt (continuous_pow 2).continuousOn
  have hi2 : IntervalIntegrable
      (fun t : ℝ ↦ (9 / 8 : ℝ) * (1 - t) ^ 2 /
        (1 - (9 / 8 : ℝ) * t ^ 3 * (1 - t)) * Real.log (1 - t))
      volume 0 1 :=
    intervalIntegrable_weighted_log_div abs_nine_div_eight_lt
      ((continuous_const.sub continuous_id).pow 2).continuousOn
  have hi3 : IntervalIntegrable
      (fun t : ℝ ↦ (9 / 8 : ℝ) * (1 - t) /
        (1 - (9 / 8 : ℝ) * t ^ 3 * (1 - t)) * Real.log (1 - t))
      volume 0 1 :=
    intervalIntegrable_weighted_log_div abs_nine_div_eight_lt
      (continuous_const.sub continuous_id).continuousOn
  have hint_eq :
      8 * (∫ t in (0 : ℝ)..1,
          (9 / 8 : ℝ) * t ^ 2 / (1 - (9 / 8 : ℝ) * t ^ 3 * (1 - t)) * Real.log (1 - t)) -
        5 * (∫ t in (0 : ℝ)..1,
          (9 / 8 : ℝ) * (1 - t) ^ 2 / (1 - (9 / 8 : ℝ) * t ^ 3 * (1 - t)) * Real.log (1 - t)) +
        7 * (∫ t in (0 : ℝ)..1,
          (9 / 8 : ℝ) * (1 - t) / (1 - (9 / 8 : ℝ) * t ^ 3 * (1 - t)) * Real.log (1 - t)) =
      ∫ t in (0 : ℝ)..1,
        9 * (3 * t ^ 2 + 3 * t + 2) / (9 * t ^ 4 - 9 * t ^ 3 + 8) * Real.log (1 - t) := by
    rw [← intervalIntegral.integral_const_mul 8, ← intervalIntegral.integral_const_mul 5,
      ← intervalIntegral.integral_const_mul 7,
      ← intervalIntegral.integral_sub (hi1.const_mul 8) (hi2.const_mul 5),
      ← intervalIntegral.integral_add ((hi1.const_mul 8).sub (hi2.const_mul 5)) (hi3.const_mul 7)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hden1 : 1 - (9 / 8 : ℝ) * t ^ 3 * (1 - t) ≠ 0 := by
      have hlt := abs_mul_cube_one_sub_lt_one abs_nine_div_eight_lt ht.1 ht.2
      linarith [(abs_lt.mp hlt).2]
    have hden2 : 9 * t ^ 4 - 9 * t ^ 3 + 8 ≠ 0 := by
      rw [harmonic_poly_quartic_factor]
      exact mul_ne_zero (three_mul_sq_add_three_mul_add_two_pos t).ne'
        (three_mul_sq_sub_six_mul_add_four_pos t).ne'
    field_simp [hden1, hden2]; ring
  rw [hint_eq] at hcomb
  refine hcomb.congr_fun fun m ↦ ?_
  rw [harmonicSeriesTermS1_decomp m]
  ring

/-- Summability of the harmonic sub-series $S_1$. -/
theorem summable_harmonicSeriesTermS1 : Summable harmonicSeriesTermS1 := by
  have h12 : Summable (fun m : ℕ ↦ harmonicSeriesTermS1 m + harmonicSeriesTermS2 m) := by
    have h := (hasSum_neg_four_thirds_mul_S1_add_S2.summable).mul_left (-(3 / 4 : ℝ))
    exact h.congr fun m ↦ by ring
  simpa using h12.sub summable_harmonicSeriesTermS2

/-- Expansion of $-\frac{4}{3} S_1$ into the three Beta-derivative series plus $\frac{4}{3} S_2$. -/
theorem neg_four_thirds_mul_harmonicSeriesS1 :
    -(4 / 3 : ℝ) * harmonicSeriesS1 =
      8 * (∑' m : ℕ, (9 / 8 : ℝ) ^ (m + 1) *
        deriv (fun y : ℝ ↦ ProbabilityTheory.beta (3 * (m + 1 : ℝ)) y) (m + 1 : ℝ)) -
      5 * (∑' m : ℕ, (9 / 8 : ℝ) ^ (m + 1) *
        deriv (fun y : ℝ ↦ ProbabilityTheory.beta (3 * (m + 1 : ℝ) - 2) y) ((m + 1 : ℝ) + 2)) +
      7 * (∑' m : ℕ, (9 / 8 : ℝ) ^ (m + 1) *
        deriv (fun y : ℝ ↦ ProbabilityTheory.beta (3 * (m + 1 : ℝ) - 2) y) ((m + 1 : ℝ) + 1)) +
      (4 / 3 : ℝ) * harmonicSeriesS2 := by
  have hs1 := (hasSum_z_pow_mul_deriv_beta_three_mul
    abs_nine_div_eight_lt).summable.hasSum.mul_left 8
  have hs2 := (hasSum_z_pow_mul_deriv_beta_three_mul_sub_two_add_two
    abs_nine_div_eight_lt).summable.hasSum.mul_left 5
  have hs3 := (hasSum_z_pow_mul_deriv_beta_three_mul_sub_two_add_one
    abs_nine_div_eight_lt).summable.hasSum.mul_left 7
  have hs4 := summable_harmonicSeriesTermS2.hasSum.mul_left (4 / 3 : ℝ)
  have hR := ((hs1.sub hs2).add hs3).add hs4
  have hL := summable_harmonicSeriesTermS1.hasSum.mul_left (-(4 / 3 : ℝ))
  rw [← harmonicSeriesS1_def] at hL
  rw [← harmonicSeriesS2_def] at hR
  exact hL.unique (hR.congr_fun fun m ↦ by rw [harmonicSeriesTermS1_decomp m]; ring)

/-- Integral formula for $-\frac{4}{3}(S_1 + S_2)$. -/
theorem neg_four_thirds_mul_S1_add_S2 :
    -(4 / 3 : ℝ) * (harmonicSeriesS1 + harmonicSeriesS2) =
      ∫ t in (0 : ℝ)..1,
        9 * (3 * t ^ 2 + 3 * t + 2) / (9 * t ^ 4 - 9 * t ^ 3 + 8) * Real.log (1 - t) := by
  have hsum := ((summable_harmonicSeriesTermS1.hasSum.add
    summable_harmonicSeriesTermS2.hasSum).mul_left (-(4 / 3 : ℝ)))
  rw [← harmonicSeriesS1_def, ← harmonicSeriesS2_def] at hsum
  exact hsum.unique hasSum_neg_four_thirds_mul_S1_add_S2

/-- Simplified rational logarithmic integral formula for $-\frac{4}{27}(S_1 + S_2)$. -/
theorem neg_four_div_twenty_seven_mul_S1_add_S2 :
    -(4 / 27 : ℝ) * (harmonicSeriesS1 + harmonicSeriesS2) =
      ∫ t in (0 : ℝ)..1, Real.log (1 - t) / (3 * t ^ 2 - 6 * t + 4) := by
  have h := congrArg (fun x : ℝ ↦ (1 / 9 : ℝ) * x) neg_four_thirds_mul_S1_add_S2
  rw [← intervalIntegral.integral_const_mul] at h
  have hcongr :
      ∫ t in (0 : ℝ)..1,
        (1 / 9 : ℝ) * (9 * (3 * t ^ 2 + 3 * t + 2) / (9 * t ^ 4 - 9 * t ^ 3 + 8) *
          Real.log (1 - t)) =
      ∫ t in (0 : ℝ)..1, Real.log (1 - t) / (3 * t ^ 2 - 6 * t + 4) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [harmonic_poly_quartic_factor t]
    have hp1 : 3 * t ^ 2 + 3 * t + 2 ≠ 0 := (three_mul_sq_add_three_mul_add_two_pos t).ne'
    rw [show (1 / 9 : ℝ) * (9 * (3 * t ^ 2 + 3 * t + 2) /
          ((3 * t ^ 2 + 3 * t + 2) * (3 * t ^ 2 - 6 * t + 4)) * Real.log (1 - t)) =
        (Real.log (1 - t) * (3 * t ^ 2 + 3 * t + 2)) /
          ((3 * t ^ 2 - 6 * t + 4) * (3 * t ^ 2 + 3 * t + 2)) by ring,
      mul_div_mul_right _ _ hp1]
  linarith [h, hcongr]

/-- Closed-form evaluation of the sum $S_1 + S_2$:
$S_1 + S_2 = \frac{3\pi\sqrt{3}}{8}\log 3 + \frac{135}{32}K$. -/
theorem harmonicSeriesS1_add_harmonicSeriesS2 :
    harmonicSeriesS1 + harmonicSeriesS2 =
      (3 * Real.pi * √3 / 8) * Real.log 3 + (135 / 32 : ℝ) * giesekingLValue := by
  have h := neg_four_div_twenty_seven_mul_S1_add_S2.trans integral_log_one_sub_div_quadratic
  linarith

/-- The rational remainder series $S_2$ is strictly negative because every term has negative
numerator $-25k + 12 < 0$ and positive denominator for $k \ge 1$. -/
theorem harmonicSeriesS2_lt_zero : harmonicSeriesS2 < 0 := by
  rw [harmonicSeriesS2_def, summable_harmonicSeriesTermS2.tsum_eq_zero_add]
  have hneg : ∀ m : ℕ, harmonicSeriesTermS2 m < 0 := fun m ↦ by
    rw [harmonicSeriesTermS2_def]
    have hk : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
    have hnum : -25 * ((m + 1 : ℕ) : ℝ) + 12 < 0 := by linarith
    have hch : (0 : ℝ) < ((4 * (m + 1)).choose (m + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hden : 0 < ((m + 1 : ℕ) : ℝ) * (3 * ((m + 1 : ℕ) : ℝ) - 1) *
        (3 * ((m + 1 : ℕ) : ℝ) - 2) * ((4 * (m + 1)).choose (m + 1) : ℝ) :=
      mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) hch
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hnum hden) (by positivity)
  have htail : ∑' j : ℕ, harmonicSeriesTermS2 (j + 1) ≤ 0 :=
    tsum_nonpos fun j ↦ (hneg (j + 1)).le
  linarith [hneg 0]

/-- Because $S_2 < 0$ and $S_1 + S_2 = \frac{3\pi\sqrt{3}}{8}\log 3 + \frac{135}{32}K$, the
difference $S_1 - S_2$ does not equal $\frac{3\pi\sqrt{3}}{8}\log 3 + \frac{135}{32}K$. -/
theorem harmonicSeriesS1_sub_harmonicSeriesS2_ne :
    harmonicSeriesS1 - harmonicSeriesS2 ≠
      (3 * Real.pi * √3 / 8) * Real.log 3 + (135 / 32 : ℝ) * giesekingLValue := by
  intro h
  linarith [harmonicSeriesS1_add_harmonicSeriesS2, harmonicSeriesS2_lt_zero]

/-! ### Main theorem -/

/-- Exact relation between $(8/9)(S_1(k) + S_2(k))$ and the $k$-th term of the harmonic-binomial
series. -/
theorem eight_ninths_mul_S1_add_S2_eq_term (k : ℕ) :
    (8 / 9 : ℝ) * (harmonicSeriesTermS1 k + harmonicSeriesTermS2 k) =
      (harmonicSeriesPoly.eval ((k + 1 : ℕ) : ℝ) *
          ((harmonic (4 * (k + 1) - 1) : ℝ) - (harmonic k : ℝ)) -
          25 * ((k + 1 : ℕ) : ℝ) + 12) /
        (((k + 1 : ℕ) : ℝ) * (3 * ((k + 1 : ℕ) : ℝ) - 1) * (3 * ((k + 1 : ℕ) : ℝ) - 2) *
          ((4 * (k + 1)).choose (k + 1) : ℝ)) *
      (9 / 8 : ℝ) ^ k := by
  rw [harmonicSeriesTermS1_def, harmonicSeriesTermS2_def, pow_succ']
  ring

/-- Convergence and closed-form evaluation of the harmonic-binomial series with polynomial
$P(X) = 95X^2 - 84X + 16$:
$\sum_{k=1}^\infty \frac{P(k)(H_{4k-1}-H_{k-1})-25k+12}{k(3k-1)(3k-2)\binom{4k}{k}}
\left(\frac{9}{8}\right)^{k-1} = \frac{\pi\sqrt{3}}{3}\log 3 + \frac{15}{4}K$. -/
theorem hasSum_harmonic_binomial_series :
    HasSum
      (fun k : ℕ ↦
        (harmonicSeriesPoly.eval ((k + 1 : ℕ) : ℝ) *
            ((harmonic (4 * (k + 1) - 1) : ℝ) - (harmonic k : ℝ)) -
            25 * ((k + 1 : ℕ) : ℝ) + 12) /
          (((k + 1 : ℕ) : ℝ) * (3 * ((k + 1 : ℕ) : ℝ) - 1) * (3 * ((k + 1 : ℕ) : ℝ) - 2) *
            ((4 * (k + 1)).choose (k + 1) : ℝ)) *
        (9 / 8 : ℝ) ^ k)
      ((Real.pi * √3 / 3) * Real.log 3 + (15 / 4 : ℝ) * giesekingLValue) := by
  have hsum := ((summable_harmonicSeriesTermS1.hasSum.add
    summable_harmonicSeriesTermS2.hasSum).mul_left (8 / 9 : ℝ))
  rw [← harmonicSeriesS1_def, ← harmonicSeriesS2_def, harmonicSeriesS1_add_harmonicSeriesS2] at hsum
  rw [show (8 / 9 : ℝ) * ((3 * Real.pi * √3 / 8) * Real.log 3 + (135 / 32 : ℝ) * giesekingLValue) =
      (Real.pi * √3 / 3) * Real.log 3 + (15 / 4 : ℝ) * giesekingLValue by ring] at hsum
  exact hsum.congr_fun fun k ↦ (eight_ninths_mul_S1_add_S2_eq_term k).symm

/-- `tsum` form of the harmonic-binomial series evaluation with `harmonicSeriesPoly`. -/
theorem tsum_harmonic_binomial_series :
    (∑' k : ℕ,
      (harmonicSeriesPoly.eval ((k + 1 : ℕ) : ℝ) *
          ((harmonic (4 * (k + 1) - 1) : ℝ) - (harmonic k : ℝ)) -
          25 * ((k + 1 : ℕ) : ℝ) + 12) /
        (((k + 1 : ℕ) : ℝ) * (3 * ((k + 1 : ℕ) : ℝ) - 1) * (3 * ((k + 1 : ℕ) : ℝ) - 2) *
          ((4 * (k + 1)).choose (k + 1) : ℝ)) *
      (9 / 8 : ℝ) ^ k) =
      (Real.pi * √3 / 3) * Real.log 3 + (15 / 4 : ℝ) * giesekingLValue :=
  hasSum_harmonic_binomial_series.tsum_eq

/-- Convergence and closed-form evaluation of the harmonic-binomial series with expanded
polynomial $95k^2 - 84k + 16$. -/
theorem hasSum_ninety_five_harmonic_series :
    HasSum
      (fun k : ℕ ↦
        ((95 * ((k + 1 : ℕ) : ℝ) ^ 2 - 84 * ((k + 1 : ℕ) : ℝ) + 16) *
            ((harmonic (4 * (k + 1) - 1) : ℝ) - (harmonic k : ℝ)) -
            25 * ((k + 1 : ℕ) : ℝ) + 12) /
          (((k + 1 : ℕ) : ℝ) * (3 * ((k + 1 : ℕ) : ℝ) - 1) * (3 * ((k + 1 : ℕ) : ℝ) - 2) *
            ((4 * (k + 1)).choose (k + 1) : ℝ)) *
        (9 / 8 : ℝ) ^ k)
      ((Real.pi * √3 / 3) * Real.log 3 + (15 / 4 : ℝ) * giesekingLValue) :=
  hasSum_harmonic_binomial_series.congr_fun fun k ↦ by
    rw [eval_harmonicSeriesPoly]

/-- `tsum` form of the harmonic-binomial series evaluation with expanded polynomial
$95k^2 - 84k + 16$. -/
theorem tsum_ninety_five_harmonic_series :
    (∑' k : ℕ,
      ((95 * ((k + 1 : ℕ) : ℝ) ^ 2 - 84 * ((k + 1 : ℕ) : ℝ) + 16) *
          ((harmonic (4 * (k + 1) - 1) : ℝ) - (harmonic k : ℝ)) -
          25 * ((k + 1 : ℕ) : ℝ) + 12) /
        (((k + 1 : ℕ) : ℝ) * (3 * ((k + 1 : ℕ) : ℝ) - 1) * (3 * ((k + 1 : ℕ) : ℝ) - 2) *
          ((4 * (k + 1)).choose (k + 1) : ℝ)) *
      (9 / 8 : ℝ) ^ k) =
      (Real.pi * √3 / 3) * Real.log 3 + (15 / 4 : ℝ) * giesekingLValue :=
  hasSum_ninety_five_harmonic_series.tsum_eq

/-- `1`-indexed `HasSum` form over $k \in \mathbb{N}$ (with zero $k = 0$ term) of the
harmonic-binomial series with `harmonicSeriesPoly`. -/
theorem hasSum_harmonic_binomial_series_nat :
    HasSum
      (fun k : ℕ ↦ if k = 0 then 0 else
        (harmonicSeriesPoly.eval (k : ℝ) *
            ((harmonic (4 * k - 1) : ℝ) - (harmonic (k - 1) : ℝ)) -
            25 * (k : ℝ) + 12) /
          ((k : ℝ) * (3 * (k : ℝ) - 1) * (3 * (k : ℝ) - 2) * ((4 * k).choose k : ℝ)) *
        (9 / 8 : ℝ) ^ (k - 1))
      ((Real.pi * √3 / 3) * Real.log 3 + (15 / 4 : ℝ) * giesekingLValue) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, ↓reduceIte, sub_zero, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, Nat.add_sub_cancel]
  exact hasSum_harmonic_binomial_series

/-- `1`-indexed `tsum` form over $k \in \mathbb{N}$ (with zero $k = 0$ term) of the
harmonic-binomial series with `harmonicSeriesPoly`. -/
theorem tsum_harmonic_binomial_series_nat :
    (∑' k : ℕ, if k = 0 then 0 else
      (harmonicSeriesPoly.eval (k : ℝ) *
          ((harmonic (4 * k - 1) : ℝ) - (harmonic (k - 1) : ℝ)) -
          25 * (k : ℝ) + 12) /
        ((k : ℝ) * (3 * (k : ℝ) - 1) * (3 * (k : ℝ) - 2) * ((4 * k).choose k : ℝ)) *
      (9 / 8 : ℝ) ^ (k - 1)) =
      (Real.pi * √3 / 3) * Real.log 3 + (15 / 4 : ℝ) * giesekingLValue :=
  hasSum_harmonic_binomial_series_nat.tsum_eq

end Papers.arxiv_2609_22304
