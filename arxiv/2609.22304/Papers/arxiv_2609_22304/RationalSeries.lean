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
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rational Series Involving $\binom{4k}{k}^{-1}$ via Euler's Beta Integral

This file formalizes the rational $\binom{4k}{k}^{-1}$ series evaluations under standard Lean
axioms from Roman Le Lan, *On series involving $\binom{4k}{k}^{-1}$* (`arXiv:2609.22304v1`),
covering the general Beta-integral reduction on the convergence disk $|z| < 256 / 27$, the complete
proof of Theorem 1 in Section 3, the motivating identities of Au and Sun recalled in Section 1 and
Section 5, and the open $\pi^2$-series conjecture discussed in Section 5.

## Main declarations

* `Papers.arxiv_2609_22304.cube_mul_one_sub_le`: sharp upper bound
  $t^3(1 - t) \le 27 / 256$ on $[0, 1]$.
* `Papers.arxiv_2609_22304.hasSum_pow_div_mul_choose_four_mul`,
  `Papers.arxiv_2609_22304.hasSum_add_one_mul_pow_div_choose_four_mul`,
  `Papers.arxiv_2609_22304.hasSum_four_mul_sub_one_mul_pow_div_choose_four_mul`, and
  `Papers.arxiv_2609_22304.hasSum_quadratic_pow_div_choose_four_mul`: general dominated
  convergence reductions of rational $\binom{4k}{k}^{-1}$ power series for $|z| < 256 / 27$ to
  rational integrals over $[0, 1]$.
* `Papers.arxiv_2609_22304.section_three_u_sq_add_v_sq`,
  `Papers.arxiv_2609_22304.section_three_u_sq_add_v_sq_ne_add_two`, and
  `Papers.arxiv_2609_22304.integral_neg_three_sq_add_six_sub_two_div`: sum-of-squares
  denominator identity $u(x)^2 + v(x)^2 = 9x^4 - 9x^3 + 1$ (contrasted with $+ 2$) and evaluation
  $\int_0^1 \frac{-3t^2 + 6t - 2}{9t^4 - 9t^3 + 1}\,dt = \frac{4\pi\sqrt{3}}{9}$.
* `Papers.arxiv_2609_22304.hasSum_nine_pow_series`,
  `Papers.arxiv_2609_22304.tsum_nine_pow_series`,
  `Papers.arxiv_2609_22304.hasSum_nine_pow_series_nat`, and
  `Papers.arxiv_2609_22304.tsum_nine_pow_series_nat`: evaluation
  $\sum_{k=1}^\infty \frac{(13k^2 - 15k + 2)9^{k-1}}{k(3k-1)(3k-2)\binom{4k}{k}}
  = \frac{\pi\sqrt{3}}{3}$.
* `Papers.arxiv_2609_22304.au_series_hasSum`, `Papers.arxiv_2609_22304.au_series_tsum`,
  `Papers.arxiv_2609_22304.au_series_hasSum_nat`, `Papers.arxiv_2609_22304.au_series_tsum_nat`,
  `Papers.arxiv_2609_22304.summable_literal_au_series`, and
  `Papers.arxiv_2609_22304.literal_au_series_ne_pi_mul_sqrt_three`: Au's identity
  $\sum_{k=1}^\infty \frac{(35k^2 - 29k + 6)3^k}{k(3k-1)(3k-2)\binom{4k}{k}} = \pi\sqrt{3}$ and
  witness that the literal linear-numerator series does not sum to $\pi\sqrt{3}$.
* `Papers.arxiv_2609_22304.sun_log_two_series_hasSum`,
  `Papers.arxiv_2609_22304.sun_log_two_series_tsum`,
  `Papers.arxiv_2609_22304.sun_log_two_series_hasSum_nat`,
  `Papers.arxiv_2609_22304.sun_log_two_series_tsum_nat`,
  `Papers.arxiv_2609_22304.summable_literal_sun_cubic_series`, and
  `Papers.arxiv_2609_22304.literal_sun_cubic_series_ne_neg_three_mul_log_two`: Sun's identity
  $\sum_{k=1}^\infty \frac{415k^2 - 343k + 62}{k(3k-1)(3k-2)(-8)^k\binom{4k}{k}} = -3\log 2$ and
  witness that the literal cubic-numerator series does not sum to $-3\log 2$.
* `Papers.arxiv_2609_22304.sunPiSqSeriesConjecture`,
  `Papers.arxiv_2609_22304.sunPiSqSeriesConjecture_def`,
  `Papers.arxiv_2609_22304.sunPiSqSeriesConjecture_iff_tsum_eq`, and
  `Papers.arxiv_2609_22304.literal_concluding_series_ne_neg_pi_sq_div_four`: formal statement of
  Sun's open conjecture (4.25) as a `Prop` predicate (including the harmonic factor
  $H_{4k-1} - H_{k-1}$), together with unconditional convergence and proof that the literal
  unweighted rational display in Section 5 does not equal $-\pi^2 / 4$.

## Source correspondence

* Section 1, Equation (1.1) & Section 5 remark: `au_series_hasSum`,
  `au_series_tsum`, `au_series_hasSum_nat`, `au_series_tsum_nat`, `summable_literal_au_series`,
  `literal_au_series_ne_pi_mul_sqrt_three`.
* Section 1, Equation (1.2) & Section 5 remark: `sun_log_two_series_hasSum`,
  `sun_log_two_series_tsum`, `sun_log_two_series_hasSum_nat`, `sun_log_two_series_tsum_nat`,
  `summable_literal_sun_cubic_series`, `literal_sun_cubic_series_ne_neg_three_mul_log_two`.
* Section 1, Theorem 1 & Section 3, Equations (3.1)–(3.2) and Remark (line 184):
  `section_three_u_sq_add_v_sq`, `section_three_u_sq_add_v_sq_ne_add_two`,
  `hasDerivAt_arctan_section_three`, `integral_neg_three_sq_add_six_sub_two_div`,
  `hasSum_nine_pow_series`, `tsum_nine_pow_series`, `hasSum_nine_pow_series_nat`,
  `tsum_nine_pow_series_nat`.
* Section 5, Conjecture 1: `sunPiSqSeriesConjecture`, `sunPiSqSeriesConjecture_def`,
  `summable_literal_concluding_series`, `literal_concluding_series_ne_neg_pi_sq_div_four`.
-/

public section

namespace Papers.arxiv_2609_22304

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### Kernel Bounds and General Beta-Integral Reductions on $|z| < 256 / 27$ -/

/-- On $[0, 1]$, the polynomial kernel $t^3(1 - t)$ is nonnegative and bounded above by $27 / 256$,
attaining its maximum at $t = 3 / 4$ via $27 - 256 t^3(1 - t) = (4t - 3)^2(16t^2 + 8t + 3)$. -/
theorem cube_mul_one_sub_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ t ^ 3 * (1 - t) ∧ t ^ 3 * (1 - t) ≤ 27 / 256 := by
  rcases ht with ⟨ht0, ht1⟩
  refine ⟨mul_nonneg (pow_nonneg ht0 3) (sub_nonneg.mpr ht1), ?_⟩
  have h1 : 0 ≤ (4 * t + 1) ^ 2 := sq_nonneg _
  have hprod : 0 ≤ (4 * t - 3) ^ 2 * (16 * t ^ 2 + 8 * t + 3) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  linarith [show 27 - 256 * (t ^ 3 * (1 - t)) = (4 * t - 3) ^ 2 * (16 * t ^ 2 + 8 * t + 3) by ring]

private lemma abs_mul_cube_mul_one_sub_le {z t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |z * t ^ 3 * (1 - t)| ≤ |z| * (27 / 256) := by
  obtain ⟨h0, hle⟩ := cube_mul_one_sub_le ht
  rw [mul_assoc, abs_mul, abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left hle (abs_nonneg z)

private lemma integral_pow_mul_one_sub_pow_eq_beta (p q : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ p * (1 - t) ^ q =
      ProbabilityTheory.beta ((p : ℝ) + 1) ((q : ℝ) + 1) := by
  simpa only [add_sub_cancel_right, Real.rpow_natCast] using
    TauCeti.integral_rpow_mul_one_sub_rpow
      (a := (p : ℝ) + 1) (b := (q : ℝ) + 1) (by positivity) (by positivity)

private lemma hasSum_integral_mul_geom_kernel {z M : ℝ} (hz : |z| < 256 / 27) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hM0 : 0 ≤ M) (hg_bound : ∀ t ∈ Icc (0 : ℝ) 1, |g t| ≤ M) :
    HasSum (fun k : ℕ ↦ ∫ t in (0 : ℝ)..1, g t * (z * t ^ 3 * (1 - t)) ^ k)
      (∫ t in (0 : ℝ)..1, g t / (1 - z * t ^ 3 * (1 - t))) := by
  let r : ℝ := |z| * (27 / 256)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k _ ↦ M * r ^ k) (fun _ ↦ (hg_cont.mul (by fun_prop)).aestronglyMeasurable) ?_ ?_
    intervalIntegrable_const ?_
  · intro k
    refine ae_of_all _ fun t ht ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    have ht_icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul (hg_bound t ht_icc)
      (pow_le_pow_left₀ (abs_nonneg _) (abs_mul_cube_mul_one_sub_le ht_icc) k)
      (pow_nonneg (abs_nonneg _) k) hM0
  · exact ae_of_all _ fun _ _ ↦ (summable_geometric_of_lt_one hr0 hr1).mul_left M
  · refine ae_of_all _ fun t ht ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    have hlt : |z * t ^ 3 * (1 - t)| < 1 :=
      (abs_mul_cube_mul_one_sub_le ⟨ht.1.le, ht.2⟩).trans_lt hr1
    simpa only [div_eq_mul_inv] using (hasSum_geometric_of_abs_lt_one hlt).mul_left (g t)

/-- First general Beta-integral series reduction: for $|z| < 256 / 27$,
$\sum_{k=0}^\infty \frac{z^{k+1}}{(k+1)\binom{4(k+1)}{k+1}}
  = \frac{3}{4} \int_0^1 \frac{z t^2}{1 - z t^3(1 - t)}\,dt$. -/
theorem hasSum_pow_div_mul_choose_four_mul {z : ℝ} (hz : |z| < 256 / 27) :
    HasSum
      (fun k : ℕ ↦ z ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((4 * (k + 1)).choose (k + 1) : ℝ)))
      ((3 / 4 : ℝ) * ∫ t in (0 : ℝ)..1, z * t ^ 2 / (1 - z * t ^ 3 * (1 - t))) := by
  have hgeom := hasSum_integral_mul_geom_kernel hz (g := fun t ↦ z * t ^ 2) (M := |z|)
    (by fun_prop) (abs_nonneg z) (fun t ht ↦ by
      rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
      exact mul_le_of_le_one_right (abs_nonneg z) (by nlinarith [ht.1, ht.2]))
  refine (hgeom.mul_left (3 / 4 : ℝ)).congr_fun fun k ↦ ?_
  have hint : (∫ t in (0 : ℝ)..1, z * t ^ 2 * (z * t ^ 3 * (1 - t)) ^ k) =
      z ^ (k + 1) * ∫ t in (0 : ℝ)..1, t ^ (3 * k + 2) * (1 - t) ^ k := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [mul_pow, mul_pow, ← pow_mul]; ring
  have hbeta := one_div_mul_choose_four_mul_eq_beta (k := k + 1) (by omega)
  rw [Nat.cast_add, Nat.cast_one] at hbeta
  rw [hint, integral_pow_mul_one_sub_pow_eq_beta (3 * k + 2) k,
    show ((3 * k + 2 : ℕ) : ℝ) + 1 = 3 * ((k : ℝ) + 1) by push_cast; ring,
    show (3 / 4 : ℝ) * (z ^ (k + 1) * ProbabilityTheory.beta (3 * ((k : ℝ) + 1)) ((k : ℝ) + 1)) =
      z ^ (k + 1) * ((3 / 4 : ℝ) * ProbabilityTheory.beta (3 * ((k : ℝ) + 1)) ((k : ℝ) + 1)) by
        ring,
    ← hbeta]
  push_cast; ring

/-- Second general Beta-integral series reduction: for $|z| < 256 / 27$,
$\sum_{k=0}^\infty \frac{(k+2) z^{k+1}}{(3(k+1)-1)(3(k+1)-2)\binom{4(k+1)}{k+1}}
  = \frac{3}{4} \int_0^1 \frac{z (1 - t)^2}{1 - z t^3(1 - t)}\,dt$. -/
theorem hasSum_add_one_mul_pow_div_choose_four_mul {z : ℝ} (hz : |z| < 256 / 27) :
    HasSum
      (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) + 1) * z ^ (k + 1) /
        ((3 * ((k + 1 : ℕ) : ℝ) - 1) * (3 * ((k + 1 : ℕ) : ℝ) - 2) *
          ((4 * (k + 1)).choose (k + 1) : ℝ)))
      ((3 / 4 : ℝ) * ∫ t in (0 : ℝ)..1, z * (1 - t) ^ 2 / (1 - z * t ^ 3 * (1 - t))) := by
  have hgeom := hasSum_integral_mul_geom_kernel hz (g := fun t ↦ z * (1 - t) ^ 2) (M := |z|)
    (by fun_prop) (abs_nonneg z) (fun t ht ↦ by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (1 - t))]
      exact mul_le_of_le_one_right (abs_nonneg z) (by nlinarith [ht.1, ht.2]))
  refine (hgeom.mul_left (3 / 4 : ℝ)).congr_fun fun k ↦ ?_
  have hint : (∫ t in (0 : ℝ)..1, z * (1 - t) ^ 2 * (z * t ^ 3 * (1 - t)) ^ k) =
      z ^ (k + 1) * ∫ t in (0 : ℝ)..1, t ^ (3 * k) * (1 - t) ^ (k + 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [mul_pow, mul_pow, ← pow_mul]; ring
  have hbeta := add_one_div_choose_four_mul_eq_beta (k := k + 1) (by omega)
  rw [Nat.cast_add, Nat.cast_one] at hbeta
  rw [hint, integral_pow_mul_one_sub_pow_eq_beta (3 * k) (k + 2),
    show ((3 * k : ℕ) : ℝ) + 1 = 3 * ((k : ℝ) + 1) - 2 by push_cast; ring,
    show ((k + 2 : ℕ) : ℝ) + 1 = ((k : ℝ) + 1) + 2 by push_cast; ring,
    show (3 / 4 : ℝ) *
        (z ^ (k + 1) * ProbabilityTheory.beta (3 * ((k : ℝ) + 1) - 2) (((k : ℝ) + 1) + 2)) =
      z ^ (k + 1) *
        ((3 / 4 : ℝ) * ProbabilityTheory.beta (3 * ((k : ℝ) + 1) - 2) (((k : ℝ) + 1) + 2)) by ring,
    ← hbeta]
  push_cast; ring

/-- Third general Beta-integral series reduction: for $|z| < 256 / 27$,
$\sum_{k=0}^\infty \frac{(4(k+1) - 1) z^{k+1}}{(3(k+1)-1)(3(k+1)-2)\binom{4(k+1)}{k+1}}
  = \frac{3}{4} \int_0^1 \frac{z (1 - t)}{1 - z t^3(1 - t)}\,dt$. -/
theorem hasSum_four_mul_sub_one_mul_pow_div_choose_four_mul {z : ℝ} (hz : |z| < 256 / 27) :
    HasSum
      (fun k : ℕ ↦ (4 * ((k + 1 : ℕ) : ℝ) - 1) * z ^ (k + 1) /
        ((3 * ((k + 1 : ℕ) : ℝ) - 1) * (3 * ((k + 1 : ℕ) : ℝ) - 2) *
          ((4 * (k + 1)).choose (k + 1) : ℝ)))
      ((3 / 4 : ℝ) * ∫ t in (0 : ℝ)..1, z * (1 - t) / (1 - z * t ^ 3 * (1 - t))) := by
  have hgeom := hasSum_integral_mul_geom_kernel hz (g := fun t ↦ z * (1 - t)) (M := |z|)
    (by fun_prop) (abs_nonneg z) (fun t ht ↦ by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      exact mul_le_of_le_one_right (abs_nonneg z) (by linarith [ht.1]))
  refine (hgeom.mul_left (3 / 4 : ℝ)).congr_fun fun k ↦ ?_
  have hint : (∫ t in (0 : ℝ)..1, z * (1 - t) * (z * t ^ 3 * (1 - t)) ^ k) =
      z ^ (k + 1) * ∫ t in (0 : ℝ)..1, t ^ (3 * k) * (1 - t) ^ (k + 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [mul_pow, mul_pow, ← pow_mul]; ring
  have hbeta := four_mul_sub_one_div_choose_four_mul_eq_beta (k := k + 1) (by omega)
  rw [Nat.cast_add, Nat.cast_one] at hbeta
  rw [hint, integral_pow_mul_one_sub_pow_eq_beta (3 * k) (k + 1),
    show ((3 * k : ℕ) : ℝ) + 1 = 3 * ((k : ℝ) + 1) - 2 by push_cast; ring,
    show ((k + 1 : ℕ) : ℝ) + 1 = ((k : ℝ) + 1) + 1 by push_cast; ring,
    show (3 / 4 : ℝ) *
        (z ^ (k + 1) * ProbabilityTheory.beta (3 * ((k : ℝ) + 1) - 2) (((k : ℝ) + 1) + 1)) =
      z ^ (k + 1) *
        ((3 / 4 : ℝ) * ProbabilityTheory.beta (3 * ((k : ℝ) + 1) - 2) (((k : ℝ) + 1) + 1)) by ring,
    ← hbeta]
  push_cast; ring

/-- General quadratic-numerator Beta-integral reduction: if
$P(X) = \alpha(3X - 1)(3X - 2) + \beta X(X + 1) + \gamma X(4X - 1)$ and $|z| < 256 / 27$, then
$\sum_{k=0}^\infty \frac{P(k + 1)\,z^{k+1}}{(k+1)(3(k+1)-1)(3(k+1)-2)\binom{4(k+1)}{k+1}}
  = \frac{3}{4} \int_0^1
    \frac{z(\alpha t^2 + \beta (1 - t)^2 + \gamma (1 - t))}{1 - z t^3(1 - t)}\,dt$. -/
theorem hasSum_quadratic_pow_div_choose_four_mul {z : ℝ} (hz : |z| < 256 / 27)
    (α β γ : ℝ) {P : ℝ → ℝ}
    (hP : ∀ x : ℝ,
      P x = α * (3 * x - 1) * (3 * x - 2) + β * x * (x + 1) + γ * x * (4 * x - 1)) :
    HasSum
      (fun k : ℕ ↦
        P (k + 1 : ℝ) * z ^ (k + 1) /
          ((k + 1 : ℝ) * (3 * (k + 1 : ℝ) - 1) * (3 * (k + 1 : ℝ) - 2) *
            ((4 * (k + 1)).choose (k + 1) : ℝ)))
      ((3 / 4 : ℝ) *
        ∫ t in (0 : ℝ)..1,
          z * (α * t ^ 2 + β * (1 - t) ^ 2 + γ * (1 - t)) / (1 - z * t ^ 3 * (1 - t))) := by
  have h1 := (hasSum_pow_div_mul_choose_four_mul hz).mul_left α
  have h2 := (hasSum_add_one_mul_pow_div_choose_four_mul hz).mul_left β
  have h3 := (hasSum_four_mul_sub_one_mul_pow_div_choose_four_mul hz).mul_left γ
  have hden_ne : ∀ t ∈ uIcc (0 : ℝ) 1, 1 - z * t ^ 3 * (1 - t) ≠ 0 := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    have hlt : |z * t ^ 3 * (1 - t)| < 1 := (abs_mul_cube_mul_one_sub_le ht).trans_lt (by linarith)
    linarith [(abs_lt.mp hlt).2]
  have hint1 : IntervalIntegrable
      (fun t ↦ α * (z * t ^ 2 / (1 - z * t ^ 3 * (1 - t)))) volume 0 1 :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) hden_ne).const_mul α |>.intervalIntegrable
  have hint2 : IntervalIntegrable
      (fun t ↦ β * (z * (1 - t) ^ 2 / (1 - z * t ^ 3 * (1 - t)))) volume 0 1 :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) hden_ne).const_mul β |>.intervalIntegrable
  have hint3 : IntervalIntegrable
      (fun t ↦ γ * (z * (1 - t) / (1 - z * t ^ 3 * (1 - t)))) volume 0 1 :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) hden_ne).const_mul γ |>.intervalIntegrable
  have hsum : HasSum _ _ := (h1.add h2).add h3
  have hval :
      α * ((3 / 4 : ℝ) * ∫ t in (0 : ℝ)..1, z * t ^ 2 / (1 - z * t ^ 3 * (1 - t))) +
          β * ((3 / 4 : ℝ) * ∫ t in (0 : ℝ)..1, z * (1 - t) ^ 2 / (1 - z * t ^ 3 * (1 - t))) +
          γ * ((3 / 4 : ℝ) * ∫ t in (0 : ℝ)..1, z * (1 - t) / (1 - z * t ^ 3 * (1 - t))) =
        (3 / 4 : ℝ) *
          ∫ t in (0 : ℝ)..1,
            z * (α * t ^ 2 + β * (1 - t) ^ 2 + γ * (1 - t)) / (1 - z * t ^ 3 * (1 - t)) := by
    rw [mul_left_comm α (3 / 4 : ℝ), mul_left_comm β (3 / 4 : ℝ), mul_left_comm γ (3 / 4 : ℝ),
      ← intervalIntegral.integral_const_mul α, ← intervalIntegral.integral_const_mul β,
      ← intervalIntegral.integral_const_mul γ, ← mul_add, ← mul_add,
      ← intervalIntegral.integral_add hint1 hint2,
      ← intervalIntegral.integral_add (hint1.add hint2) hint3]
    congr 1
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hval] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  push_cast at *
  rw [hP (k + 1 : ℝ)]
  have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
  have hm1 : 3 * (k + 1 : ℝ) - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hm2 : 3 * (k + 1 : ℝ) - 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hch : (((4 * (k + 1)).choose (k + 1) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k + 1 ≤ 4 * (k + 1))).ne'
  field_simp

/-! ### Rational Antiderivative Helpers -/

private lemma hasDerivAt_quadratic (a b c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a * t ^ 2 + b * t + c) (2 * a * x + b) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a * t ^ 2) (a * ((2 : ℕ) * x ^ (2 - 1))) x :=
    (hasDerivAt_pow 2 x).const_mul a
  have h2 : HasDerivAt (fun t : ℝ ↦ b * t) (b * 1) x := (hasDerivAt_id' x).const_mul b
  exact ((h1.fun_add h2).add_const c).congr_deriv (by push_cast; ring)

private lemma hasDerivAt_arctan_div {p q p' q' : ℝ → ℝ} {x : ℝ}
    (hp : HasDerivAt p (p' x) x) (hq : HasDerivAt q (q' x) x) (hqx : q x ≠ 0) :
    HasDerivAt (fun t ↦ Real.arctan (p t / q t))
      ((p' x * q x - p x * q' x) / (p x ^ 2 + q x ^ 2)) x := by
  have hcomp := (Real.hasDerivAt_arctan (p x / q x)).comp x (hp.div hq hqx)
  refine hcomp.congr_deriv ?_
  have hsum_pos : 0 < p x ^ 2 + q x ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hqx)
  field_simp [hqx, hsum_pos.ne']; ring

private lemma tendsto_arctan_div_nhdsLT_one {p q : ℝ → ℝ}
    (hp : ContinuousAt p 1) (hq : ContinuousAt q 1) (hp1 : 0 < p 1) (hq1 : q 1 = 0)
    (hq_neg : ∀ x ∈ Ioo (0 : ℝ) 1, q x < 0) :
    Tendsto (fun x ↦ Real.arctan (p x / q x)) (𝓝[<] (1 : ℝ)) (𝓝 (-(Real.pi / 2))) := by
  have hq_lt : Tendsto q (𝓝[<] (1 : ℝ)) (𝓝[<] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [hq1] using hq.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx using hq_neg x hx
  have hdiv : Tendsto (fun x ↦ p x / q x) (𝓝[<] (1 : ℝ)) atBot := by
    simpa only [div_eq_mul_inv, Pi.inv_apply] using
      Filter.Tendsto.pos_mul_atBot hp1
        (hp.tendsto.mono_left nhdsWithin_le_nhds) hq_lt.inv_tendsto_nhdsLT_zero
  exact (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hdiv

/-! ### Evaluation of the $9^{k-1}$ Rational Series -/

/-- Sum-of-squares identity $u(x)^2 + v(x)^2 = 9x^4 - 9x^3 + 1$ for
$u(x) = 3x^2 - \frac{3}{2}x - \frac{1}{2}$ and $v(x) = \frac{\sqrt{3}}{2}(x - 1)$. -/
theorem section_three_u_sq_add_v_sq (x : ℝ) :
    (3 * x ^ 2 - 3 / 2 * x - 1 / 2) ^ 2 + (√3 / 2 * (x - 1)) ^ 2 = 9 * x ^ 4 - 9 * x ^ 3 + 1 := by
  have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination ((x - 1) ^ 2 / 4) * hsq3

/-- For $u(x) = 3x^2 - \frac{3}{2}x - \frac{1}{2}$ and $v(x) = \frac{\sqrt{3}}{2}(x - 1)$, the
sum of squares $u(x)^2 + v(x)^2$ does not identically equal $9x^4 - 9x^3 + 2$ (witnessed at
$x = 0$). -/
theorem section_three_u_sq_add_v_sq_ne_add_two :
    ¬ ∀ x : ℝ, (3 * x ^ 2 - 3 / 2 * x - 1 / 2) ^ 2 + (√3 / 2 * (x - 1)) ^ 2 =
      9 * x ^ 4 - 9 * x ^ 3 + 2 := by
  intro h
  have h0 := h 0
  rw [section_three_u_sq_add_v_sq 0] at h0
  norm_num at h0

/-- Derivative identity for the rational integrand in the $9^{k-1}$ series: for $x < 1$, with
$u(x) = 3x^2 - \frac{3}{2}x - \frac{1}{2}$ and $v(x) = \frac{\sqrt{3}}{2}(x - 1)$,
$\frac{d}{dx}\left(-\frac{2\sqrt{3}}{3}\arctan\frac{u(x)}{v(x)}\right)
  = \frac{-3x^2 + 6x - 2}{9x^4 - 9x^3 + 1}$. -/
theorem hasDerivAt_arctan_section_three {x : ℝ} (hx : x < 1) :
    HasDerivAt
      (fun t ↦
        -(2 * √3 / 3) * Real.arctan ((3 * t ^ 2 - 3 / 2 * t - 1 / 2) / (√3 / 2 * (t - 1))))
      ((-3 * x ^ 2 + 6 * x - 2) / (9 * x ^ 4 - 9 * x ^ 3 + 1)) x := by
  have hp : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2 - 3 / 2 * t - 1 / 2) (6 * x - 3 / 2) x := by
    have hq0 := hasDerivAt_quadratic 3 (-3 / 2) (-1 / 2) x
    rw [show (fun t : ℝ ↦ 3 * t ^ 2 + -3 / 2 * t + -1 / 2) =
      fun t : ℝ ↦ 3 * t ^ 2 - 3 / 2 * t - 1 / 2 by ext t; ring] at hq0
    exact hq0.congr_deriv (by ring)
  have hq : HasDerivAt (fun t : ℝ ↦ √3 / 2 * (t - 1)) (√3 / 2) x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).sub_const (1 : ℝ)).const_mul (√3 / 2)
  have hqx : √3 / 2 * (x - 1) ≠ 0 := mul_ne_zero (by positivity) (sub_ne_zero.mpr hx.ne)
  have harc := (hasDerivAt_arctan_div (p' := fun t ↦ 6 * t - 3 / 2) (q' := fun _ ↦ √3 / 2)
    hp hq hqx).const_mul (-(2 * √3 / 3))
  refine harc.congr_deriv ?_
  have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hden : (3 * x ^ 2 - 3 / 2 * x - 1 / 2) ^ 2 + (√3 / 2 * (x - 1)) ^ 2 =
      9 * x ^ 4 - 9 * x ^ 3 + 1 := by linear_combination ((x - 1) ^ 2 / 4) * hsq3
  rw [hden, ← mul_div_assoc]; congr 1
  linear_combination -((3 * x ^ 2 - 6 * x + 2) / 3) * hsq3

/-- Rational Beta-integral identity for the $9^{k-1}$ series:
$\int_0^1 \frac{-3t^2 + 6t - 2}{9t^4 - 9t^3 + 1}\,dt = \frac{4\pi\sqrt{3}}{9}$. -/
theorem integral_neg_three_sq_add_six_sub_two_div :
    ∫ t in (0 : ℝ)..1, (-3 * t ^ 2 + 6 * t - 2) / (9 * t ^ 4 - 9 * t ^ 3 + 1) =
      4 * Real.pi * √3 / 9 := by
  let F : ℝ → ℝ := fun t ↦
    -(2 * √3 / 3) * Real.arctan ((3 * t ^ 2 - 3 / 2 * t - 1 / 2) / (√3 / 2 * (t - 1)))
  have hden_ne : ∀ t ∈ uIcc (0 : ℝ) 1, 9 * t ^ 4 - 9 * t ^ 3 + 1 ≠ 0 := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    have hle := (cube_mul_one_sub_le ht).2
    have hpos : 0 < 9 * t ^ 4 - 9 * t ^ 3 + 1 := by
      linarith [show 9 * t ^ 4 - 9 * t ^ 3 + 1 = 1 - 9 * (t ^ 3 * (1 - t)) by ring]
    exact hpos.ne'
  have hint : IntervalIntegrable
      (fun t ↦ (-3 * t ^ 2 + 6 * t - 2) / (9 * t ^ 4 - 9 * t ^ 3 + 1)) volume 0 1 :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) hden_ne).intervalIntegrable
  have hF0_cont : ContinuousAt F 0 := by
    dsimp [F]
    have hq0 : √3 / 2 * ((0 : ℝ) - 1) ≠ 0 := mul_ne_zero (by positivity) (by norm_num)
    fun_prop (disch := exact hq0)
  have hF0_val : F 0 = -(2 * √3 / 3) * (Real.pi / 6) := by
    dsimp [F]
    have h3 : (√3 : ℝ) ≠ 0 := by positivity
    rw [show (3 * (0 : ℝ) ^ 2 - 3 / 2 * 0 - 1 / 2) / (√3 / 2 * (0 - 1)) = (√3)⁻¹ by
      field_simp [h3]; ring, Real.arctan_inv_sqrt_three]
  have ha : Tendsto F (𝓝[>] 0) (𝓝 (-(2 * √3 / 3) * (Real.pi / 6))) :=
    hF0_val ▸ hF0_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hb : Tendsto F (𝓝[<] 1) (𝓝 (-(2 * √3 / 3) * -(Real.pi / 2))) :=
    (tendsto_arctan_div_nhdsLT_one (p := fun t ↦ 3 * t ^ 2 - 3 / 2 * t - 1 / 2)
      (q := fun t ↦ √3 / 2 * (t - 1)) (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
      (fun x hx ↦ mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hx.2))).const_mul
      (-(2 * √3 / 3))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun x hx ↦ hasDerivAt_arctan_section_three hx.2) hint ha hb]
  ring

/-- `HasSum` evaluation of the rational $\binom{4k}{k}^{-1}$ series with $9^{k-1}$ weight (settling
a conjecture of Z.-W. Sun, *Acta Math. Sin. (Engl. Ser.)* **42** (2026)):
$\sum_{k=0}^\infty \frac{(13(k+1)^2 - 15(k+1) + 2)\,9^k}{(k+1)(3(k+1)-1)(3(k+1)-2)
  \binom{4(k+1)}{k+1}} = \frac{\pi\sqrt{3}}{3}$. -/
theorem hasSum_nine_pow_series :
    HasSum
      (fun k : ℕ ↦ ((13 * (k + 1 : ℝ) ^ 2 - 15 * (k + 1 : ℝ) + 2) * (9 : ℝ) ^ k) /
        ((k + 1 : ℝ) * (3 * (k + 1 : ℝ) - 1) * (3 * (k + 1 : ℝ) - 2) *
          ((4 * (k + 1)).choose (k + 1) : ℝ)))
      (Real.pi * √3 / 3) := by
  have hquad := hasSum_quadratic_pow_div_choose_four_mul (z := 9) (by norm_num) 1 (-4) 2
    (P := fun x ↦ 13 * x ^ 2 - 15 * x + 2) (fun x ↦ by ring)
  have hscaled := hquad.mul_left (1 / 9 : ℝ)
  have hcongr :
      (∫ t in (0 : ℝ)..1,
          9 * (1 * t ^ 2 + (-4) * (1 - t) ^ 2 + 2 * (1 - t)) / (1 - 9 * t ^ 3 * (1 - t))) =
        9 * ∫ t in (0 : ℝ)..1, (-3 * t ^ 2 + 6 * t - 2) / (9 * t ^ 4 - 9 * t ^ 3 + 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [show 1 - 9 * t ^ 3 * (1 - t) = 9 * t ^ 4 - 9 * t ^ 3 + 1 by ring]; ring
  rw [hcongr, integral_neg_three_sq_add_six_sub_two_div,
    show (1 / 9 : ℝ) * ((3 / 4 : ℝ) * (9 * (4 * Real.pi * √3 / 9))) = Real.pi * √3 / 3 by ring]
    at hscaled
  refine hscaled.congr_fun fun k ↦ ?_
  rw [pow_succ]; ring

/-- Summability of the rational $\binom{4k}{k}^{-1}$ series with $9^{k-1}$ weight. -/
theorem summable_nine_pow_series :
    Summable
      (fun k : ℕ ↦ ((13 * (k + 1 : ℝ) ^ 2 - 15 * (k + 1 : ℝ) + 2) * (9 : ℝ) ^ k) /
        ((k + 1 : ℝ) * (3 * (k + 1 : ℝ) - 1) * (3 * (k + 1 : ℝ) - 2) *
          ((4 * (k + 1)).choose (k + 1) : ℝ))) :=
  hasSum_nine_pow_series.summable

/-- `tsum` evaluation of the rational $\binom{4k}{k}^{-1}$ series with $9^{k-1}$ weight:
$\sum_{k=0}^\infty \frac{(13(k+1)^2 - 15(k+1) + 2)\,9^k}{(k+1)(3(k+1)-1)(3(k+1)-2)
  \binom{4(k+1)}{k+1}} = \frac{\pi\sqrt{3}}{3}$. -/
theorem tsum_nine_pow_series :
    (∑' k : ℕ, ((13 * (k + 1 : ℝ) ^ 2 - 15 * (k + 1 : ℝ) + 2) * (9 : ℝ) ^ k) /
      ((k + 1 : ℝ) * (3 * (k + 1 : ℝ) - 1) * (3 * (k + 1 : ℝ) - 2) *
        ((4 * (k + 1)).choose (k + 1) : ℝ))) = Real.pi * √3 / 3 :=
  hasSum_nine_pow_series.tsum_eq

/-- `1`-indexed `HasSum` form over $k \in \mathbb{N}$ (with zero $k = 0$ term) of the $9^{k-1}$
rational $\binom{4k}{k}^{-1}$ series. -/
theorem hasSum_nine_pow_series_nat :
    HasSum
      (fun k : ℕ ↦ if k = 0 then 0 else
        ((13 * (k : ℝ) ^ 2 - 15 * (k : ℝ) + 2) * (9 : ℝ) ^ (k - 1)) /
          ((k : ℝ) * (3 * (k : ℝ) - 1) * (3 * (k : ℝ) - 2) * ((4 * k).choose k : ℝ)))
      (Real.pi * √3 / 3) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, ↓reduceIte, sub_zero, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  exact hasSum_nine_pow_series

/-- `1`-indexed `tsum` form over $k \in \mathbb{N}$ (with zero $k = 0$ term) of the $9^{k-1}$
rational $\binom{4k}{k}^{-1}$ series. -/
theorem tsum_nine_pow_series_nat :
    (∑' k : ℕ, if k = 0 then 0 else
      ((13 * (k : ℝ) ^ 2 - 15 * (k : ℝ) + 2) * (9 : ℝ) ^ (k - 1)) /
        ((k : ℝ) * (3 * (k : ℝ) - 1) * (3 * (k : ℝ) - 2) * ((4 * k).choose k : ℝ))) =
      Real.pi * √3 / 3 :=
  hasSum_nine_pow_series_nat.tsum_eq

/-! ### Au's Identity ($z = 3$) and Sun's $\log 2$ Identity ($z = -1 / 8$) -/

/-- Rational Beta-integral identity underlying Au's $3^k$ series:
$\int_0^1 \frac{9t^2 - 6t + 6}{3t^4 - 3t^3 + 1}\,dt = \frac{4\pi\sqrt{3}}{3}$. -/
theorem integral_au_rational :
    ∫ t in (0 : ℝ)..1, (9 * t ^ 2 - 6 * t + 6) / (3 * t ^ 4 - 3 * t ^ 3 + 1) =
      4 * Real.pi * √3 / 3 := by
  let F : ℝ → ℝ := fun t ↦
    -2 * √3 * Real.arctan ((√3 / 2 * (3 * t - 1)) / (3 * t ^ 2 - 3 / 2 * t - 3 / 2))
  have hden_ne : ∀ t ∈ uIcc (0 : ℝ) 1, 3 * t ^ 4 - 3 * t ^ 3 + 1 ≠ 0 := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    have hle := (cube_mul_one_sub_le ht).2
    have hpos : 0 < 3 * t ^ 4 - 3 * t ^ 3 + 1 := by
      linarith [show 3 * t ^ 4 - 3 * t ^ 3 + 1 = 1 - 3 * (t ^ 3 * (1 - t)) by ring]
    exact hpos.ne'
  have hint : IntervalIntegrable
      (fun t ↦ (9 * t ^ 2 - 6 * t + 6) / (3 * t ^ 4 - 3 * t ^ 3 + 1)) volume 0 1 :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) hden_ne).intervalIntegrable
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt F ((9 * x ^ 2 - 6 * x + 6) / (3 * x ^ 4 - 3 * x ^ 3 + 1)) x := by
    intro x hx
    have hp : HasDerivAt (fun t : ℝ ↦ √3 / 2 * (3 * t - 1)) (3 * √3 / 2) x :=
      ((((hasDerivAt_id' x).const_mul 3).sub_const (1 : ℝ)).const_mul
        (√3 / 2)).congr_deriv (by ring)
    have hq : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2 - 3 / 2 * t - 3 / 2) (6 * x - 3 / 2) x := by
      have hq0 := hasDerivAt_quadratic 3 (-3 / 2) (-3 / 2) x
      rw [show (fun t : ℝ ↦ 3 * t ^ 2 + -3 / 2 * t + -3 / 2) =
        fun t : ℝ ↦ 3 * t ^ 2 - 3 / 2 * t - 3 / 2 by ext t; ring] at hq0
      exact hq0.congr_deriv (by ring)
    have hq_neg : 3 * x ^ 2 - 3 / 2 * x - 3 / 2 < 0 := by
      rw [show 3 * x ^ 2 - 3 / 2 * x - 3 / 2 = (3 / 2) * (2 * x + 1) * (x - 1) by ring]
      exact mul_neg_of_pos_of_neg (by linarith [hx.1]) (sub_neg.mpr hx.2)
    have harc := (hasDerivAt_arctan_div (p' := fun _ ↦ 3 * √3 / 2) (q' := fun t ↦ 6 * t - 3 / 2)
      hp hq hq_neg.ne).const_mul (-2 * √3)
    refine harc.congr_deriv ?_
    have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hden : (√3 / 2 * (3 * x - 1)) ^ 2 + (3 * x ^ 2 - 3 / 2 * x - 3 / 2) ^ 2 =
        3 * (3 * x ^ 4 - 3 * x ^ 3 + 1) := by linear_combination ((3 * x - 1) ^ 2 / 4) * hsq3
    have hpos : 0 < 3 * x ^ 4 - 3 * x ^ 3 + 1 := by
      have hpos3 : 0 < 3 * (3 * x ^ 4 - 3 * x ^ 3 + 1) := by
        rw [← hden]; exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_neg hq_neg)
      linarith
    rw [hden, ← mul_div_assoc, div_eq_div_iff (mul_ne_zero three_ne_zero hpos.ne') hpos.ne']
    linear_combination ((9 * x ^ 2 - 6 * x + 6) * (3 * x ^ 4 - 3 * x ^ 3 + 1)) * hsq3
  have hF0_cont : ContinuousAt F 0 := by
    dsimp [F]
    have hq0 : (3 * (0 : ℝ) ^ 2 - 3 / 2 * 0 - 3 / 2) ≠ 0 := by norm_num
    fun_prop (disch := exact hq0)
  have hF0_val : F 0 = -2 * √3 * (Real.pi / 6) := by
    dsimp [F]
    have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hne : (√3 : ℝ) ≠ 0 := by positivity
    have harg : (√3 / 2 * (3 * (0 : ℝ) - 1)) / (3 * 0 ^ 2 - 3 / 2 * 0 - 3 / 2) = (√3)⁻¹ := by
      rw [div_eq_iff (by norm_num), eq_comm, inv_mul_eq_iff_eq_mul₀ hne]
      linear_combination (1 / 2 : ℝ) * h3
    rw [harg, Real.arctan_inv_sqrt_three]
  have ha : Tendsto F (𝓝[>] 0) (𝓝 (-2 * √3 * (Real.pi / 6))) :=
    hF0_val ▸ hF0_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hb : Tendsto F (𝓝[<] 1) (𝓝 (-2 * √3 * -(Real.pi / 2))) :=
    (tendsto_arctan_div_nhdsLT_one (p := fun t ↦ √3 / 2 * (3 * t - 1))
      (q := fun t ↦ 3 * t ^ 2 - 3 / 2 * t - 3 / 2)
      (by fun_prop) (by fun_prop) (by positivity) (by norm_num)
      (fun x hx ↦ by
        rw [show 3 * x ^ 2 - 3 / 2 * x - 3 / 2 = (3 / 2) * (2 * x + 1) * (x - 1) by ring]
        exact mul_neg_of_pos_of_neg (by linarith [hx.1]) (sub_neg.mpr hx.2))).const_mul (-2 * √3)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv hint ha hb]
  ring

/-- Au's rational $\binom{4k}{k}^{-1}$ series identity in `HasSum` form (K. C. Au, *J. Symbolic
Comput.* **130** (2025), Article 102421):
$\sum_{k=0}^\infty \frac{(35(k+1)^2 - 29(k+1) + 6)\,3^{k+1}}{(k+1)(3(k+1)-1)(3(k+1)-2)
  \binom{4(k+1)}{k+1}} = \pi\sqrt{3}$. -/
theorem au_series_hasSum :
    HasSum
      (fun k : ℕ ↦ ((35 * (k + 1 : ℝ) ^ 2 - 29 * (k + 1 : ℝ) + 6) * (3 : ℝ) ^ (k + 1)) /
        ((k + 1 : ℝ) * (3 * (k + 1 : ℝ) - 1) * (3 * (k + 1 : ℝ) - 2) *
          ((4 * (k + 1)).choose (k + 1) : ℝ)))
      (Real.pi * √3) := by
  have hquad := hasSum_quadratic_pow_div_choose_four_mul (z := 3) (by norm_num) 3 0 2
    (P := fun x ↦ 35 * x ^ 2 - 29 * x + 6) (fun x ↦ by ring)
  have hcongr :
      (∫ t in (0 : ℝ)..1,
          3 * (3 * t ^ 2 + 0 * (1 - t) ^ 2 + 2 * (1 - t)) / (1 - 3 * t ^ 3 * (1 - t))) =
        ∫ t in (0 : ℝ)..1, (9 * t ^ 2 - 6 * t + 6) / (3 * t ^ 4 - 3 * t ^ 3 + 1) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [show 1 - 3 * t ^ 3 * (1 - t) = 3 * t ^ 4 - 3 * t ^ 3 + 1 by ring]; ring
  rw [hcongr, integral_au_rational,
    show (3 / 4 : ℝ) * (4 * Real.pi * √3 / 3) = Real.pi * √3 by ring] at hquad
  exact hquad

/-- Au's rational $\binom{4k}{k}^{-1}$ series identity in `tsum` form. -/
theorem au_series_tsum :
    (∑' k : ℕ, ((35 * (k + 1 : ℝ) ^ 2 - 29 * (k + 1 : ℝ) + 6) * (3 : ℝ) ^ (k + 1)) /
      ((k + 1 : ℝ) * (3 * (k + 1 : ℝ) - 1) * (3 * (k + 1 : ℝ) - 2) *
        ((4 * (k + 1)).choose (k + 1) : ℝ))) = Real.pi * √3 :=
  au_series_hasSum.tsum_eq

/-- `1`-indexed `HasSum` form over $k \in \mathbb{N}$ (with zero $k = 0$ term) of Au's rational
$\binom{4k}{k}^{-1}$ series identity. -/
theorem au_series_hasSum_nat :
    HasSum
      (fun k : ℕ ↦ if k = 0 then 0 else
        ((35 * (k : ℝ) ^ 2 - 29 * (k : ℝ) + 6) * (3 : ℝ) ^ k) /
          ((k : ℝ) * (3 * (k : ℝ) - 1) * (3 * (k : ℝ) - 2) * ((4 * k).choose k : ℝ)))
      (Real.pi * √3) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, ↓reduceIte, sub_zero, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, Nat.cast_add, Nat.cast_one]
  exact au_series_hasSum

/-- `1`-indexed `tsum` form over $k \in \mathbb{N}$ (with zero $k = 0$ term) of Au's rational
$\binom{4k}{k}^{-1}$ series identity. -/
theorem au_series_tsum_nat :
    (∑' k : ℕ, if k = 0 then 0 else
      ((35 * (k : ℝ) ^ 2 - 29 * (k : ℝ) + 6) * (3 : ℝ) ^ k) /
        ((k : ℝ) * (3 * (k : ℝ) - 1) * (3 * (k : ℝ) - 2) * ((4 * k).choose k : ℝ))) =
      Real.pi * √3 :=
  au_series_hasSum_nat.tsum_eq

/-- Summability of the rational $\binom{4k}{k}^{-1}$ series with linear numerator
$35k - 29k + 6$ and weight $3^k$. -/
theorem summable_literal_au_series :
    Summable
      (fun k : ℕ ↦ ((35 * (k + 1 : ℝ) - 29 * (k + 1 : ℝ) + 6) * (3 : ℝ) ^ (k + 1)) /
        ((k + 1 : ℝ) * (3 * (k + 1 : ℝ) - 1) * (3 * (k + 1 : ℝ) - 2) *
          ((4 * (k + 1)).choose (k + 1) : ℝ))) :=
  (hasSum_quadratic_pow_div_choose_four_mul (z := 3) (by norm_num) 3 21 (-12)
    (P := fun x ↦ 35 * x - 29 * x + 6) (fun x ↦ by ring)).summable

/-- With the linear numerator $35k - 29k + 6$ in place of the quadratic numerator
$35k^2 - 29k + 6$, the convergent $3^k$ rational series is strictly smaller than $\pi\sqrt{3}$
and therefore does not equal $\pi\sqrt{3}$. -/
theorem literal_au_series_ne_pi_mul_sqrt_three :
    (∑' k : ℕ, ((35 * (k + 1 : ℝ) - 29 * (k + 1 : ℝ) + 6) * (3 : ℝ) ^ (k + 1)) /
      ((k + 1 : ℝ) * (3 * (k + 1 : ℝ) - 1) * (3 * (k + 1 : ℝ) - 2) *
        ((4 * (k + 1)).choose (k + 1) : ℝ))) ≠ Real.pi * √3 := by
  let f : ℕ → ℝ := fun k ↦
    ((35 * (k + 1 : ℝ) ^ 2 - 29 * (k + 1 : ℝ) + 6) * (3 : ℝ) ^ (k + 1)) /
      ((k + 1 : ℝ) * (3 * (k + 1 : ℝ) - 1) * (3 * (k + 1 : ℝ) - 2) *
        ((4 * (k + 1)).choose (k + 1) : ℝ))
  let g : ℕ → ℝ := fun k ↦
    ((35 * (k + 1 : ℝ) - 29 * (k + 1 : ℝ) + 6) * (3 : ℝ) ^ (k + 1)) /
      ((k + 1 : ℝ) * (3 * (k + 1 : ℝ) - 1) * (3 * (k + 1 : ℝ) - 2) *
        ((4 * (k + 1)).choose (k + 1) : ℝ))
  change (∑' k : ℕ, g k) ≠ Real.pi * √3
  have hf : Summable f := au_series_hasSum.summable
  have hg : Summable g := summable_literal_au_series
  have hd : Summable (fun k : ℕ ↦ f k - g k) := hf.sub hg
  have hd_nonneg : ∀ k : ℕ, 0 ≤ f k - g k := fun k ↦ by
    dsimp [f, g]
    rw [← sub_div]
    have hnum : 0 ≤ (35 * (k + 1 : ℝ) ^ 2 - 29 * (k + 1 : ℝ) + 6) * (3 : ℝ) ^ (k + 1) -
        (35 * (k + 1 : ℝ) - 29 * (k + 1 : ℝ) + 6) * (3 : ℝ) ^ (k + 1) := by
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have heq : (35 * (k + 1 : ℝ) ^ 2 - 29 * (k + 1 : ℝ) + 6) * (3 : ℝ) ^ (k + 1) -
          (35 * (k + 1 : ℝ) - 29 * (k + 1 : ℝ) + 6) * (3 : ℝ) ^ (k + 1) =
          35 * (k : ℝ) * (k + 1 : ℝ) * (3 : ℝ) ^ (k + 1) := by ring
      rw [heq]; positivity
    have hch : (0 : ℝ) ≤ ((4 * (k + 1)).choose (k + 1) : ℝ) := Nat.cast_nonneg _
    have hden : 0 ≤ (k + 1 : ℝ) * (3 * (k + 1 : ℝ) - 1) * (3 * (k + 1 : ℝ) - 2) *
        ((4 * (k + 1)).choose (k + 1) : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (by linarith [Nat.cast_nonneg (α := ℝ) k]))
        (by linarith [Nat.cast_nonneg (α := ℝ) k])) hch
    exact div_nonneg hnum hden
  have hd1 : f 1 - g 1 = 9 / 16 := by
    dsimp [f, g]
    norm_num [show Nat.choose 8 2 = 28 by decide]
  have hle : f 1 - g 1 ≤ ∑' k : ℕ, (f k - g k) := by
    simpa using hd.sum_le_tsum ({1} : Finset ℕ) (fun i _ ↦ hd_nonneg i)
  rw [hf.tsum_sub hg, show ∑' k : ℕ, f k = Real.pi * √3 from au_series_tsum, hd1] at hle
  linarith

/-- Rational Beta-integral identity underlying Sun's $\log 2$ series:
$\int_0^1 \frac{-(7t^2 + 8t + 16)}{-t^4 + t^3 + 8}\,dt = -4\log 2$. -/
theorem integral_sun_log_two_rational :
    ∫ t in (0 : ℝ)..1, -(7 * t ^ 2 + 8 * t + 16) / (-t ^ 4 + t ^ 3 + 8) = -4 * Real.log 2 := by
  let G : ℝ → ℝ := fun t ↦ 3 * Real.log (2 - t) - Real.log (t ^ 3 + t ^ 2 + 2 * t + 4)
  have hpos_cub : ∀ t : ℝ, 0 ≤ t → 0 < t ^ 3 + t ^ 2 + 2 * t + 4 := fun t ht0 ↦ by
    nlinarith [pow_nonneg ht0 3, sq_nonneg t]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt G (-(7 * t ^ 2 + 8 * t + 16) / (-t ^ 4 + t ^ 3 + 8)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have h2t : 2 - t ≠ 0 := by linarith [ht.2]
    have hcub : 0 < t ^ 3 + t ^ 2 + 2 * t + 4 := hpos_cub t ht.1
    have hd1 : HasDerivAt (fun x : ℝ ↦ 3 * Real.log (2 - x)) (3 * (-1 / (2 - t))) t :=
      (((hasDerivAt_id' t).const_sub (2 : ℝ) |>.congr_deriv (by ring)).log h2t).const_mul 3
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log (x ^ 3 + x ^ 2 + 2 * x + 4))
        ((3 * t ^ 2 + 2 * t + 2) / (t ^ 3 + t ^ 2 + 2 * t + 4)) t := by
      have hc := (hasDerivAt_pow 3 t).fun_add (hasDerivAt_quadratic 1 2 4 t)
      rw [show (fun x : ℝ ↦ x ^ 3 + (1 * x ^ 2 + 2 * x + 4)) =
        fun x : ℝ ↦ x ^ 3 + x ^ 2 + 2 * x + 4 by ext x; ring] at hc
      exact (hc.congr_deriv (by push_cast; ring)).log hcub.ne'
    refine (hd1.fun_sub hd2).congr_deriv ?_
    rw [show -t ^ 4 + t ^ 3 + 8 = (2 - t) * (t ^ 3 + t ^ 2 + 2 * t + 4) by ring,
      ← mul_div_assoc, div_sub_div _ _ h2t hcub.ne',
      div_eq_div_iff (mul_ne_zero h2t hcub.ne') (mul_ne_zero h2t hcub.ne')]; ring
  have hden_ne : ∀ t ∈ uIcc (0 : ℝ) 1, -t ^ 4 + t ^ 3 + 8 ≠ 0 := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    rw [show -t ^ 4 + t ^ 3 + 8 = (2 - t) * (t ^ 3 + t ^ 2 + 2 * t + 4) by ring]
    exact (mul_pos (by linarith [ht.2]) (hpos_cub t ht.1)).ne'
  have hint : IntervalIntegrable
      (fun t ↦ -(7 * t ^ 2 + 8 * t + 16) / (-t ^ 4 + t ^ 3 + 8)) volume 0 1 :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) hden_ne).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [G]
  rw [show (1 : ℝ) ^ 3 + 1 ^ 2 + 2 * 1 + 4 = (2 : ℝ) ^ 3 by norm_num,
    show (0 : ℝ) ^ 3 + 0 ^ 2 + 2 * 0 + 4 = (2 : ℝ) ^ 2 by norm_num,
    show (2 : ℝ) - 1 = 1 by norm_num, show (2 : ℝ) - 0 = 2 by norm_num,
    Real.log_one, Real.log_pow, Real.log_pow]; norm_num; ring

/-- Sun's rational $\binom{4k}{k}^{-1}$ series identity in `HasSum` form (Z.-W. Sun, *Acta Math.
Sin. (Engl. Ser.)* **42** (2026)):
$\sum_{k=0}^\infty \frac{415(k+1)^2 - 343(k+1) + 62}{(k+1)(3(k+1)-1)(3(k+1)-2)(-8)^{k+1}
  \binom{4(k+1)}{k+1}} = -3\log 2$. -/
theorem sun_log_two_series_hasSum :
    HasSum
      (fun k : ℕ ↦ (415 * (k + 1 : ℝ) ^ 2 - 343 * (k + 1 : ℝ) + 62) /
        ((k + 1 : ℝ) * (3 * (k + 1 : ℝ) - 1) * (3 * (k + 1 : ℝ) - 2) *
          (-8 : ℝ) ^ (k + 1) * ((4 * (k + 1)).choose (k + 1) : ℝ)))
      (-3 * Real.log 2) := by
  have hquad := hasSum_quadratic_pow_div_choose_four_mul (z := -1 / 8) (by norm_num) 31 (-24) 40
    (P := fun x ↦ 415 * x ^ 2 - 343 * x + 62) (fun x ↦ by ring)
  have hcongr :
      (∫ t in (0 : ℝ)..1,
          (-1 / 8 : ℝ) * (31 * t ^ 2 + (-24) * (1 - t) ^ 2 + 40 * (1 - t)) /
            (1 - (-1 / 8 : ℝ) * t ^ 3 * (1 - t))) =
        ∫ t in (0 : ℝ)..1, -(7 * t ^ 2 + 8 * t + 16) / (-t ^ 4 + t ^ 3 + 8) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hpos : 0 < -t ^ 4 + t ^ 3 + 8 := by
      have hc : 0 < t ^ 3 + t ^ 2 + 2 * t + 4 := by nlinarith [pow_nonneg ht.1 3, sq_nonneg t]
      rw [show -t ^ 4 + t ^ 3 + 8 = (2 - t) * (t ^ 3 + t ^ 2 + 2 * t + 4) by ring]
      exact mul_pos (by linarith [ht.2]) hc
    rw [show 1 - (-1 / 8 : ℝ) * t ^ 3 * (1 - t) = (-t ^ 4 + t ^ 3 + 8) / 8 by ring]
    field_simp [hpos.ne']; ring
  rw [hcongr, integral_sun_log_two_rational,
    show (3 / 4 : ℝ) * (-4 * Real.log 2) = -3 * Real.log 2 by ring] at hquad
  refine hquad.congr_fun fun k ↦ ?_
  rw [show (-1 / 8 : ℝ) ^ (k + 1) = ((-8 : ℝ) ^ (k + 1))⁻¹ by
    rw [show (-1 / 8 : ℝ) = (-8 : ℝ)⁻¹ by norm_num, inv_pow], ← div_eq_mul_inv, div_div]
  congr 1; ring

/-- Sun's rational $\binom{4k}{k}^{-1}$ series identity in `tsum` form. -/
theorem sun_log_two_series_tsum :
    (∑' k : ℕ, (415 * (k + 1 : ℝ) ^ 2 - 343 * (k + 1 : ℝ) + 62) /
      ((k + 1 : ℝ) * (3 * (k + 1 : ℝ) - 1) * (3 * (k + 1 : ℝ) - 2) *
        (-8 : ℝ) ^ (k + 1) * ((4 * (k + 1)).choose (k + 1) : ℝ))) = -3 * Real.log 2 :=
  sun_log_two_series_hasSum.tsum_eq

/-- `1`-indexed `HasSum` form over $k \in \mathbb{N}$ (with zero $k = 0$ term) of Sun's rational
$\binom{4k}{k}^{-1}$ series identity. -/
theorem sun_log_two_series_hasSum_nat :
    HasSum
      (fun k : ℕ ↦ if k = 0 then 0 else
        (415 * (k : ℝ) ^ 2 - 343 * (k : ℝ) + 62) /
          ((k : ℝ) * (3 * (k : ℝ) - 1) * (3 * (k : ℝ) - 2) *
            (-8 : ℝ) ^ k * ((4 * k).choose k : ℝ)))
      (-3 * Real.log 2) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, ↓reduceIte, sub_zero, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, Nat.cast_add, Nat.cast_one]
  exact sun_log_two_series_hasSum

/-- `1`-indexed `tsum` form over $k \in \mathbb{N}$ (with zero $k = 0$ term) of Sun's rational
$\binom{4k}{k}^{-1}$ series identity. -/
theorem sun_log_two_series_tsum_nat :
    (∑' k : ℕ, if k = 0 then 0 else
      (415 * (k : ℝ) ^ 2 - 343 * (k : ℝ) + 62) /
        ((k : ℝ) * (3 * (k : ℝ) - 1) * (3 * (k : ℝ) - 2) *
          (-8 : ℝ) ^ k * ((4 * k).choose k : ℝ))) = -3 * Real.log 2 :=
  sun_log_two_series_hasSum_nat.tsum_eq

private lemma sun_series_denom_abs_ge_of_le (k : ℕ) {B : ℝ} (hB0 : 0 ≤ B)
    (hpoly : B ≤ (k + 1 : ℝ) * (3 * (k + 1 : ℝ) - 1) * (3 * (k + 1 : ℝ) - 2)) :
    B * (8 : ℝ) ^ (k + 1) ≤ |(k + 1 : ℝ) * (3 * (k + 1 : ℝ) - 1) * (3 * (k + 1 : ℝ) - 2) *
      (-8 : ℝ) ^ (k + 1) * ((4 * (k + 1)).choose (k + 1) : ℝ)| := by
  have hch : (1 : ℝ) ≤ ((4 * (k + 1)).choose (k + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k + 1 ≤ 4 * (k + 1))
  have hm_pos : 0 ≤ (k + 1 : ℝ) * (3 * (k + 1 : ℝ) - 1) * (3 * (k + 1 : ℝ) - 2) :=
    hB0.trans hpoly
  rw [abs_mul, abs_mul, abs_pow, show |(-8 : ℝ)| = 8 by norm_num,
    abs_of_nonneg hm_pos, abs_of_nonneg (by linarith : (0 : ℝ) ≤ _)]
  calc
    B * (8 : ℝ) ^ (k + 1)
      ≤ (k + 1 : ℝ) * (3 * (k + 1 : ℝ) - 1) * (3 * (k + 1 : ℝ) - 2) *
          (8 : ℝ) ^ (k + 1) * 1 := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ ≤ (k + 1 : ℝ) * (3 * (k + 1 : ℝ) - 1) * (3 * (k + 1 : ℝ) - 2) * (8 : ℝ) ^ (k + 1) *
          ((4 * (k + 1)).choose (k + 1) : ℝ) :=
        mul_le_mul_of_nonneg_left hch (mul_nonneg hm_pos (by positivity))

private lemma sun_series_denom_abs_ge (k : ℕ) :
    2 * (k + 1 : ℝ) ^ 3 * (8 : ℝ) ^ (k + 1) ≤
      |(k + 1 : ℝ) * (3 * (k + 1 : ℝ) - 1) * (3 * (k + 1 : ℝ) - 2) *
        (-8 : ℝ) ^ (k + 1) * ((4 * (k + 1)).choose (k + 1) : ℝ)| := by
  let m : ℝ := (k + 1 : ℝ)
  have hm1 : 1 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) k]
  refine sun_series_denom_abs_ge_of_le k (by positivity) ?_
  change 2 * m ^ 3 ≤ m * (3 * m - 1) * (3 * m - 2)
  have hdiff : m * (3 * m - 1) * (3 * m - 2) - 2 * m ^ 3 = m * ((m - 1) * (7 * m - 2)) := by ring
  linarith [mul_nonneg (by linarith : 0 ≤ m) (mul_nonneg (by linarith : 0 ≤ m - 1)
    (by linarith : 0 ≤ 7 * m - 2))]

/-- Summability of the rational $\binom{4k}{k}^{-1}$ series with cubic numerator
$415k^3 - 343k + 62$ and weight $(-8)^{-k}$. -/
theorem summable_literal_sun_cubic_series :
    Summable
      (fun k : ℕ ↦ (415 * (k + 1 : ℝ) ^ 3 - 343 * (k + 1 : ℝ) + 62) /
        ((k + 1 : ℝ) * (3 * (k + 1 : ℝ) - 1) * (3 * (k + 1 : ℝ) - 2) *
          (-8 : ℝ) ^ (k + 1) * ((4 * (k + 1)).choose (k + 1) : ℝ))) := by
  have hgeom : Summable (fun k : ℕ ↦ (415 : ℝ) * (1 / 8 : ℝ) ^ (k + 1)) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (add_left_injective 1)).mul_left 415
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  let m : ℝ := (k + 1 : ℝ)
  have hm1 : 1 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hm0 : 0 < m := by linarith
  have hnum0 : 0 ≤ 415 * m ^ 3 - 343 * m + 62 := by
    have hdiff : 415 * m ^ 3 - 343 * m + 62 = 415 * m * (m ^ 2 - 1) + 72 * m + 62 := by ring
    nlinarith
  have hnum_le : 415 * m ^ 3 - 343 * m + 62 ≤ 830 * m ^ 3 := by nlinarith [pow_nonneg hm0.le 3]
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hnum0]
  calc
    _ ≤ (830 * m ^ 3) / (2 * m ^ 3 * (8 : ℝ) ^ (k + 1)) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) (sun_series_denom_abs_ge k)
    _ = 415 * (1 / 8 : ℝ) ^ (k + 1) := by rw [one_div, inv_pow]; field_simp [hm0.ne']; ring

private lemma choose_four_mul_ge_two_hundred_twenty (j : ℕ) :
    (220 : ℝ) ≤ ((4 * (j + 3)).choose (j + 3) : ℝ) := by
  have hnat : 220 ≤ (4 * (j + 3)).choose (j + 3) := by
    induction j with
    | zero => decide
    | succ j ih =>
      have h1 : (4 * (j + 3)).choose (j + 3) ≤ (4 * (j + 3) + 3).choose (j + 3) :=
        Nat.choose_le_choose (j + 3) (by omega)
      have h2 : (4 * (j + 3) + 3).choose (j + 3) ≤ (4 * (j + 3) + 3).succ.choose (j + 3).succ := by
        rw [Nat.choose_succ_succ]; exact Nat.le_add_right _ _
      have h3 : (4 * (j + 3) + 3).succ.choose (j + 3).succ =
          (4 * (j + 1 + 3)).choose (j + 1 + 3) := by
        congr 1
      exact ih.trans (h1.trans (h2.trans_eq h3))
  exact_mod_cast hnat

/-- With the cubic numerator $415k^3 - 343k + 62$ in place of the quadratic numerator
$415k^2 - 343k + 62$, the convergent $(-8)^{-k}$ rational series is strictly greater than
$-3\log 2$ and therefore does not equal $-3\log 2$. -/
theorem literal_sun_cubic_series_ne_neg_three_mul_log_two :
    (∑' k : ℕ, (415 * (k + 1 : ℝ) ^ 3 - 343 * (k + 1 : ℝ) + 62) /
      ((k + 1 : ℝ) * (3 * (k + 1 : ℝ) - 1) * (3 * (k + 1 : ℝ) - 2) *
        (-8 : ℝ) ^ (k + 1) * ((4 * (k + 1)).choose (k + 1) : ℝ))) ≠ -3 * Real.log 2 := by
  let c : ℕ → ℝ := fun k ↦
    (415 * (k + 1 : ℝ) ^ 3 - 343 * (k + 1 : ℝ) + 62) /
      ((k + 1 : ℝ) * (3 * (k + 1 : ℝ) - 1) * (3 * (k + 1 : ℝ) - 2) *
        (-8 : ℝ) ^ (k + 1) * ((4 * (k + 1)).choose (k + 1) : ℝ))
  let q : ℕ → ℝ := fun k ↦
    (415 * (k + 1 : ℝ) ^ 2 - 343 * (k + 1 : ℝ) + 62) /
      ((k + 1 : ℝ) * (3 * (k + 1 : ℝ) - 1) * (3 * (k + 1 : ℝ) - 2) *
        (-8 : ℝ) ^ (k + 1) * ((4 * (k + 1)).choose (k + 1) : ℝ))
  let d : ℕ → ℝ := fun k ↦ c k - q k
  change (∑' k : ℕ, c k) ≠ -3 * Real.log 2
  have hc : Summable c := summable_literal_sun_cubic_series
  have hq : Summable q := sun_log_two_series_hasSum.summable
  have hd : Summable d := hc.sub hq
  have hd1_sum : Summable (fun j : ℕ ↦ d (j + 1)) := hd.comp_injective (add_left_injective 1)
  have hd2_sum : Summable (fun j : ℕ ↦ d (j + 2)) := hd.comp_injective (add_left_injective 2)
  have hd0 : d 0 = 0 := by dsimp [d, c, q]; norm_num
  have hd1 : d 1 = 83 / 3584 := by
    dsimp [d, c, q]
    norm_num [show Nat.choose 8 2 = 28 by decide]
  have htail_bound : ∀ j : ℕ, |d (j + 2)| ≤ (83 / 264 : ℝ) * (1 / 8 : ℝ) ^ (j + 3) := by
    intro j
    let m : ℝ := ((j + 2 : ℕ) : ℝ) + 1
    have hm3 : 3 ≤ m := by dsimp [m]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hm0 : 0 < m := by linarith
    have hnum_eq : (415 * m ^ 3 - 343 * m + 62) - (415 * m ^ 2 - 343 * m + 62) =
        415 * m ^ 2 * (m - 1) := by ring
    have hnum0 : 0 ≤ 415 * m ^ 2 * (m - 1) :=
      mul_nonneg (by positivity) (by linarith)
    have hnum_le : 415 * m ^ 2 * (m - 1) ≤ 415 * m ^ 3 := by nlinarith
    have hpoly6 : 6 * m ^ 3 ≤ m * (3 * m - 1) * (3 * m - 2) := by
      have hdiff : m * (3 * m - 1) * (3 * m - 2) - 6 * m ^ 3 =
          m * (3 * m * (m - 3) + 2) := by ring
      nlinarith
    have hch220 : (220 : ℝ) ≤ ((4 * (j + 3)).choose (j + 3) : ℝ) :=
      choose_four_mul_ge_two_hundred_twenty j
    have hden_ge : 1320 * m ^ 3 * (8 : ℝ) ^ (j + 3) ≤
        |m * (3 * m - 1) * (3 * m - 2) * (-8 : ℝ) ^ (j + 3) *
          ((4 * (j + 3)).choose (j + 3) : ℝ)| := by
      have hm_pos : 0 ≤ m * (3 * m - 1) * (3 * m - 2) :=
        le_trans (by positivity) hpoly6
      rw [abs_mul, abs_mul, abs_pow, show |(-8 : ℝ)| = 8 by norm_num,
        abs_of_nonneg hm_pos, abs_of_nonneg (by linarith : (0 : ℝ) ≤ _)]
      calc
        1320 * m ^ 3 * (8 : ℝ) ^ (j + 3)
          = (6 * m ^ 3) * (8 : ℝ) ^ (j + 3) * 220 := by ring
        _ ≤ (m * (3 * m - 1) * (3 * m - 2)) * (8 : ℝ) ^ (j + 3) *
              ((4 * (j + 3)).choose (j + 3) : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hpoly6 (by positivity)) hch220
              (by positivity) (mul_nonneg hm_pos (by positivity))
    dsimp [d, c, q]
    rw [← sub_div]
    change |((415 * m ^ 3 - 343 * m + 62) - (415 * m ^ 2 - 343 * m + 62)) /
        (m * (3 * m - 1) * (3 * m - 2) * (-8 : ℝ) ^ (j + 3) *
          ((4 * (j + 3)).choose (j + 3) : ℝ))| ≤ _
    rw [hnum_eq, abs_div, abs_of_nonneg hnum0]
    calc
      _ ≤ (415 * m ^ 3) / (1320 * m ^ 3 * (8 : ℝ) ^ (j + 3)) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = (83 / 264 : ℝ) * (1 / 8 : ℝ) ^ (j + 3) := by
          rw [one_div, inv_pow]; field_simp [hm0.ne']; ring
  have hgeom : HasSum (fun j : ℕ ↦ (83 / 264 : ℝ) * (1 / 8 : ℝ) ^ (j + 3))
      (83 / 118272 : ℝ) := by
    have hg := (hasSum_geometric_of_lt_one (r := (1 / 8 : ℝ)) (by norm_num) (by norm_num)).mul_left
      ((83 / 264 : ℝ) * (1 / 8 : ℝ) ^ 3)
    rw [show (83 / 264 : ℝ) * (1 / 8 : ℝ) ^ 3 * (1 - 1 / 8 : ℝ)⁻¹ = 83 / 118272 by norm_num]
      at hg
    exact hg.congr_fun fun j ↦ by ring
  have htail_le : |(∑' j : ℕ, d (j + 2))| ≤ 83 / 118272 := by
    calc
      |(∑' j : ℕ, d (j + 2))| = ‖∑' j : ℕ, d (j + 2)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' j : ℕ, ‖d (j + 2)‖ := norm_tsum_le_tsum_norm hd2_sum.norm
      _ = ∑' j : ℕ, |d (j + 2)| := by simp_rw [Real.norm_eq_abs]
      _ ≤ ∑' j : ℕ, (83 / 264 : ℝ) * (1 / 8 : ℝ) ^ (j + 3) :=
          Summable.tsum_le_tsum htail_bound hd2_sum.abs hgeom.summable
      _ = 83 / 118272 := hgeom.tsum_eq
  have hd_split : ∑' k : ℕ, d k = d 0 + (d 1 + ∑' j : ℕ, d (j + 2)) := by
    rw [hd.tsum_eq_zero_add, hd1_sum.tsum_eq_zero_add]
  have hd_pos : 0 < ∑' k : ℕ, d k := by
    rw [hd_split, hd0, hd1]
    linarith [(abs_le.mp htail_le).1]
  have hd_eq : ∑' k : ℕ, d k = (∑' k : ℕ, c k) - (-3 * Real.log 2) := by
    dsimp [d]
    rw [hc.tsum_sub hq, show ∑' k : ℕ, q k = -3 * Real.log 2 from sun_log_two_series_tsum]
  linarith

/-! ### Sun's Open $\pi^2$ Series Conjecture and the Unweighted Rational Series -/

/-- Sun's open conjecture (Z.-W. Sun, *Acta Math. Sin. (Engl. Ser.)* **42** (2026)) asserting
that, for $P(X) = 415X^2 - 343X + 62$ and $Q(X) = 581X^2 - 229X - 6$,
$\sum_{k=1}^\infty \frac{P(k)(H_{4k-1} - H_{k-1}) - Q(k)/(4k)}{k(3k-1)(3k-2)(-8)^k\binom{4k}{k}}
  = -\frac{\pi^2}{4}$.
Note that Sun's conjecture weights $P(k)$ by the harmonic difference $H_{4k-1} - H_{k-1}$; see
`literal_concluding_series_ne_neg_pi_sq_div_four` for the unweighted rational series. -/
def sunPiSqSeriesConjecture : Prop :=
  HasSum (fun k : ℕ ↦ ((415 * (k + 1 : ℝ) ^ 2 - 343 * (k + 1 : ℝ) + 62) *
      ((harmonic (4 * (k + 1) - 1) : ℝ) - (harmonic k : ℝ)) -
    (581 * (k + 1 : ℝ) ^ 2 - 229 * (k + 1 : ℝ) - 6) / (4 * (k + 1 : ℝ))) /
    ((k + 1 : ℝ) * (3 * (k + 1 : ℝ) - 1) * (3 * (k + 1 : ℝ) - 2) *
      (-8 : ℝ) ^ (k + 1) * ((4 * (k + 1)).choose (k + 1) : ℝ))) (-Real.pi ^ 2 / 4)

/-- Definitional unfolding of `sunPiSqSeriesConjecture`. -/
theorem sunPiSqSeriesConjecture_def :
    sunPiSqSeriesConjecture ↔
      HasSum (fun k : ℕ ↦ ((415 * (k + 1 : ℝ) ^ 2 - 343 * (k + 1 : ℝ) + 62) *
          ((harmonic (4 * (k + 1) - 1) : ℝ) - (harmonic k : ℝ)) -
        (581 * (k + 1 : ℝ) ^ 2 - 229 * (k + 1 : ℝ) - 6) / (4 * (k + 1 : ℝ))) /
        ((k + 1 : ℝ) * (3 * (k + 1 : ℝ) - 1) * (3 * (k + 1 : ℝ) - 2) *
          (-8 : ℝ) ^ (k + 1) * ((4 * (k + 1)).choose (k + 1) : ℝ))) (-Real.pi ^ 2 / 4) :=
  Iff.rfl

private lemma harmonic_cast_le_nat (n : ℕ) :
    0 ≤ (harmonic n : ℝ) ∧ (harmonic n : ℝ) ≤ (n : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [harmonic_succ]; push_cast
    exact ⟨add_nonneg ih.1 (by positivity), by
      linarith [ih.2, inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m] :
        (1 : ℝ) ≤ (m : ℝ) + 1)]⟩

private lemma sun_unweighted_num_bounds {m : ℝ} (hm1 : 1 ≤ m) :
    0 ≤ (415 * m ^ 2 - 343 * m + 62) - (581 * m ^ 2 - 229 * m - 6) / (4 * m) ∧
      (415 * m ^ 2 - 343 * m + 62) - (581 * m ^ 2 - 229 * m - 6) / (4 * m) ≤ 415 * m ^ 2 := by
  have hm0 : 0 < m := by linarith
  refine ⟨?_, ?_⟩
  · rw [show (415 * m ^ 2 - 343 * m + 62) - (581 * m ^ 2 - 229 * m - 6) / (4 * m) =
        ((m - 1) * (1367 * m ^ 2 + 293 * m * (m - 1) + 184) + 190) / (4 * m) by
      field_simp [hm0.ne']; ring]
    exact div_nonneg (add_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by norm_num))
      (by positivity)
  · nlinarith [div_nonneg (by nlinarith : 0 ≤ 581 * m ^ 2 - 229 * m - 6)
      (by positivity : 0 ≤ 4 * m)]

/-- The harmonic-weighted series in `sunPiSqSeriesConjecture` converges unconditionally in
$\mathbb{R}$. -/
theorem summable_sun_pi_sq_series :
    Summable (fun k : ℕ ↦ ((415 * (k + 1 : ℝ) ^ 2 - 343 * (k + 1 : ℝ) + 62) *
        ((harmonic (4 * (k + 1) - 1) : ℝ) - (harmonic k : ℝ)) -
      (581 * (k + 1 : ℝ) ^ 2 - 229 * (k + 1 : ℝ) - 6) / (4 * (k + 1 : ℝ))) /
      ((k + 1 : ℝ) * (3 * (k + 1 : ℝ) - 1) * (3 * (k + 1 : ℝ) - 2) *
        (-8 : ℝ) ^ (k + 1) * ((4 * (k + 1)).choose (k + 1) : ℝ))) := by
  have hgeom : Summable (fun k : ℕ ↦ (1000 : ℝ) * (1 / 8 : ℝ) ^ (k + 1)) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (add_left_injective 1)).mul_left 1000
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  let m : ℝ := (k + 1 : ℝ)
  have hm1 : 1 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hm0 : 0 < m := by linarith
  have hP_pos : 0 ≤ 415 * m ^ 2 - 343 * m + 62 := by nlinarith
  have hP_le : 415 * m ^ 2 - 343 * m + 62 ≤ 415 * m ^ 2 := by nlinarith
  have hQ_pos : 0 ≤ (581 * m ^ 2 - 229 * m - 6) / (4 * m) :=
    div_nonneg (by nlinarith) (by positivity)
  have hQ_le : (581 * m ^ 2 - 229 * m - 6) / (4 * m) ≤ 146 * m ^ 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨hh1_0, hh1_le⟩ := harmonic_cast_le_nat (4 * (k + 1) - 1)
  obtain ⟨hh2_0, hh2_le⟩ := harmonic_cast_le_nat k
  have hh_abs : |(harmonic (4 * (k + 1) - 1) : ℝ) - (harmonic k : ℝ)| ≤ 4 * m := by
    have h4 : ((4 * (k + 1) - 1 : ℕ) : ℝ) ≤ 4 * m :=
      (Nat.cast_le.mpr (Nat.sub_le _ _)).trans_eq (by dsimp [m]; push_cast; ring)
    have hk_le : (k : ℝ) ≤ 4 * m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) k]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hnum :
      |(415 * m ^ 2 - 343 * m + 62) * ((harmonic (4 * (k + 1) - 1) : ℝ) - (harmonic k : ℝ)) -
        (581 * m ^ 2 - 229 * m - 6) / (4 * m)| ≤ 1806 * m ^ 3 := by
    calc
      _ ≤ |(415 * m ^ 2 - 343 * m + 62) * ((harmonic (4 * (k + 1) - 1) : ℝ) - (harmonic k : ℝ))| +
          |(581 * m ^ 2 - 229 * m - 6) / (4 * m)| := abs_sub _ _
      _ = (415 * m ^ 2 - 343 * m + 62) * |(harmonic (4 * (k + 1) - 1) : ℝ) - (harmonic k : ℝ)| +
          (581 * m ^ 2 - 229 * m - 6) / (4 * m) := by
          rw [abs_mul, abs_of_nonneg hP_pos, abs_of_nonneg hQ_pos]
      _ ≤ (415 * m ^ 2) * (4 * m) + 146 * m ^ 2 := by gcongr
      _ ≤ 1806 * m ^ 3 := by nlinarith
  rw [Real.norm_eq_abs, abs_div]
  calc
    _ ≤ (1806 * m ^ 3) / (2 * m ^ 3 * (8 : ℝ) ^ (k + 1)) :=
        div_le_div₀ (by positivity) hnum (by positivity) (sun_series_denom_abs_ge k)
    _ = 903 * (1 / 8 : ℝ) ^ (k + 1) := by rw [one_div, inv_pow]; field_simp [hm0.ne']; ring
    _ ≤ 1000 * (1 / 8 : ℝ) ^ (k + 1) := by gcongr; norm_num

/-- Equivalence between `sunPiSqSeriesConjecture` (`HasSum` form) and its `tsum` formulation. -/
theorem sunPiSqSeriesConjecture_iff_tsum_eq :
    sunPiSqSeriesConjecture ↔
      (∑' k : ℕ, ((415 * (k + 1 : ℝ) ^ 2 - 343 * (k + 1 : ℝ) + 62) *
          ((harmonic (4 * (k + 1) - 1) : ℝ) - (harmonic k : ℝ)) -
        (581 * (k + 1 : ℝ) ^ 2 - 229 * (k + 1 : ℝ) - 6) / (4 * (k + 1 : ℝ))) /
        ((k + 1 : ℝ) * (3 * (k + 1 : ℝ) - 1) * (3 * (k + 1 : ℝ) - 2) *
          (-8 : ℝ) ^ (k + 1) * ((4 * (k + 1)).choose (k + 1) : ℝ))) = -Real.pi ^ 2 / 4 := by
  rw [sunPiSqSeriesConjecture_def]
  exact ⟨HasSum.tsum_eq, fun h ↦ h ▸ summable_sun_pi_sq_series.hasSum⟩

/-- The unweighted rational series $\sum_{k=1}^\infty
\frac{P(k) - Q(k)/(4k)}{k(3k-1)(3k-2)(-8)^k\binom{4k}{k}}$ (without the harmonic factor
$H_{4k-1} - H_{k-1}$) converges absolutely in $\mathbb{R}$. -/
theorem summable_literal_concluding_series :
    Summable
      (fun k : ℕ ↦ ((415 * (k + 1 : ℝ) ^ 2 - 343 * (k + 1 : ℝ) + 62) -
        (581 * (k + 1 : ℝ) ^ 2 - 229 * (k + 1 : ℝ) - 6) / (4 * (k + 1 : ℝ))) /
        ((k + 1 : ℝ) * (3 * (k + 1 : ℝ) - 1) * (3 * (k + 1 : ℝ) - 2) *
          (-8 : ℝ) ^ (k + 1) * ((4 * (k + 1)).choose (k + 1) : ℝ))) := by
  have hgeom : Summable (fun k : ℕ ↦ (415 : ℝ) * (1 / 8 : ℝ) ^ (k + 1)) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (add_left_injective 1)).mul_left 415
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  let m : ℝ := (k + 1 : ℝ)
  have hm1 : 1 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hm0 : 0 < m := by linarith
  obtain ⟨hnum_pos, hnum_le⟩ := sun_unweighted_num_bounds hm1
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hnum_pos]
  calc
    _ ≤ (830 * m ^ 3) / (2 * m ^ 3 * (8 : ℝ) ^ (k + 1)) :=
        div_le_div₀ (by positivity) (by nlinarith) (by positivity) (sun_series_denom_abs_ge k)
    _ = 415 * (1 / 8 : ℝ) ^ (k + 1) := by rw [one_div, inv_pow]; field_simp [hm0.ne']; ring

/-- Without the harmonic factor $H_{4k-1} - H_{k-1}$ present in Sun's conjecture (see
`sunPiSqSeriesConjecture`), the convergent rational series
$\sum_{k=1}^\infty \frac{(415k^2 - 343k + 62) - (581k^2 - 229k - 6)/(4k)}
{k(3k-1)(3k-2)(-8)^k\binom{4k}{k}}$ is strictly greater than $-2$ (its sum is approximately
$-0.7311$) and therefore does not equal $-\pi^2 / 4 \approx -2.4674$. -/
theorem literal_concluding_series_ne_neg_pi_sq_div_four :
    (∑' k : ℕ, ((415 * (k + 1 : ℝ) ^ 2 - 343 * (k + 1 : ℝ) + 62) -
      (581 * (k + 1 : ℝ) ^ 2 - 229 * (k + 1 : ℝ) - 6) / (4 * (k + 1 : ℝ))) /
      ((k + 1 : ℝ) * (3 * (k + 1 : ℝ) - 1) * (3 * (k + 1 : ℝ) - 2) *
        (-8 : ℝ) ^ (k + 1) * ((4 * (k + 1)).choose (k + 1) : ℝ))) ≠ -Real.pi ^ 2 / 4 := by
  let a : ℕ → ℝ := fun k ↦ ((415 * (k + 1 : ℝ) ^ 2 - 343 * (k + 1 : ℝ) + 62) -
    (581 * (k + 1 : ℝ) ^ 2 - 229 * (k + 1 : ℝ) - 6) / (4 * (k + 1 : ℝ))) /
    ((k + 1 : ℝ) * (3 * (k + 1 : ℝ) - 1) * (3 * (k + 1 : ℝ) - 2) *
      (-8 : ℝ) ^ (k + 1) * ((4 * (k + 1)).choose (k + 1) : ℝ))
  change (∑' k : ℕ, a k) ≠ -Real.pi ^ 2 / 4
  have ha_sum : Summable a := summable_literal_concluding_series
  have ha0 : a 0 = -95 / 128 := by dsimp [a]; norm_num
  have htail_bound : ∀ j : ℕ, |a (j + 1)| ≤ (83 / 2 : ℝ) * (1 / 8 : ℝ) ^ (j + 2) := by
    intro j
    let m : ℝ := ((j + 1 : ℕ) : ℝ) + 1
    have hm2 : 2 ≤ m := by dsimp [m]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hm0 : 0 < m := by linarith
    obtain ⟨hnum_pos, hnum_le⟩ := sun_unweighted_num_bounds (by linarith : 1 ≤ m)
    have hden10 :
        10 * m ^ 2 * (8 : ℝ) ^ (j + 2) ≤
          |m * (3 * m - 1) * (3 * m - 2) * (-8 : ℝ) ^ (j + 2) *
            ((4 * (j + 2)).choose (j + 2) : ℝ)| := by
      refine sun_series_denom_abs_ge_of_le (j + 1) (by positivity) ?_
      change 10 * m ^ 2 ≤ m * (3 * m - 1) * (3 * m - 2)
      have hdiff : m * (3 * m - 1) * (3 * m - 2) - 10 * m ^ 2 = m * ((m - 2) * (9 * m - 1)) := by
        ring
      linarith [mul_nonneg hm0.le (mul_nonneg (by linarith : 0 ≤ m - 2)
        (by linarith : 0 ≤ 9 * m - 1))]
    dsimp [a]; rw [abs_div, abs_of_nonneg hnum_pos]
    calc
      _ ≤ (415 * m ^ 2) / (10 * m ^ 2 * (8 : ℝ) ^ (j + 2)) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden10
      _ = (83 / 2 : ℝ) * (1 / 8 : ℝ) ^ (j + 2) := by
          rw [one_div, inv_pow]; field_simp [hm0.ne']; ring
  have hgeom : HasSum (fun j : ℕ ↦ (83 / 2 : ℝ) * (1 / 8 : ℝ) ^ (j + 2)) (83 / 112 : ℝ) := by
    have hg := (hasSum_geometric_of_lt_one (r := (1 / 8 : ℝ)) (by norm_num) (by norm_num)).mul_left
      ((83 / 2 : ℝ) * (1 / 8 : ℝ) ^ 2)
    rw [show (83 / 2 : ℝ) * (1 / 8 : ℝ) ^ 2 * (1 - 1 / 8 : ℝ)⁻¹ = 83 / 112 by norm_num] at hg
    exact hg.congr_fun fun j ↦ by ring
  have htail_sum : Summable (fun j : ℕ ↦ a (j + 1)) :=
    ha_sum.comp_injective (add_left_injective 1)
  have htail_le : |(∑' j : ℕ, a (j + 1))| ≤ 83 / 112 := by
    calc
      |(∑' j : ℕ, a (j + 1))| = ‖∑' j : ℕ, a (j + 1)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' j : ℕ, ‖a (j + 1)‖ := norm_tsum_le_tsum_norm htail_sum.norm
      _ = ∑' j : ℕ, |a (j + 1)| := by simp_rw [Real.norm_eq_abs]
      _ ≤ ∑' j : ℕ, (83 / 2 : ℝ) * (1 / 8 : ℝ) ^ (j + 2) :=
          Summable.tsum_le_tsum htail_bound htail_sum.abs hgeom.summable
      _ = 83 / 112 := hgeom.tsum_eq
  have hlower : (-1329 / 896 : ℝ) ≤ ∑' k : ℕ, a k := by
    rw [ha_sum.tsum_eq_zero_add, ha0]; linarith [(abs_le.mp htail_le).1]
  have hpi : -Real.pi ^ 2 / 4 < (-9 / 4 : ℝ) := by
    have h3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  linarith

end Papers.arxiv_2609_22304
