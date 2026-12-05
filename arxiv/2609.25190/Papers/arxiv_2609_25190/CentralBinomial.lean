module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Frontczak, "On the Euler transform
   and the floor function", arXiv:2609.25190, https://arxiv.org/abs/2609.25190. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25190.EulerTransform

import PaperLib.Analysis.SpecialFunctions.CentralBinom
import Mathlib.Analysis.Analytic.Binomial

/-!
# Floor-Weighted Euler Transforms Involving Central Binomial Coefficients

This module formalizes Section 3.2 of Robert Frontczak,
*On the Euler transform and the floor function* (`arXiv:2609.25190`), applying the floor-weighted
Euler transformation `Papers.arxiv_2609_25190.floorEulerSum_hasSum` and the repaired limit theorem
`Papers.arxiv_2609_25190.floorEulerSum_limit_hasSum` to central binomial coefficients
`Nat.centralBinom`, proved under standard Lean axioms.

## Main declarations

- `hasSum_centralBinom_mul_pow_real_rpow`, `hasSum_centralBinom_mul_pow_real`,
  `tsum_centralBinom_mul_pow_real`, `hasSum_centralBinom_mul_pow_complex`,
  `tsum_centralBinom_mul_pow_complex`.
- `bin_fl_cbc`, `bin_fl_cbc_real`.
- `sum_floor_choose_centralBinom_div_four_pow`,
  `sum_floor_choose_centralBinom_alt_div_four_pow`.
- `hasSum_floor_centralBinom_p_series_complex`,
  `hasSum_floor_centralBinom_p_series_complex_of_two_le`,
  `tsum_floor_centralBinom_p_series_complex`,
  `hasSum_floor_centralBinom_p_series_real`,
  `tsum_floor_centralBinom_p_series_real`.
- `hasSum_floor_centralBinom_eight_pow`, `tsum_floor_centralBinom_eight_pow`,
  `hasSum_floor_centralBinom_alt_eight_pow`, `tsum_floor_centralBinom_alt_eight_pow`,
  `erratum_p_series_neg_two`.

## Source correspondence

- `arxiv-2609.25190` (`arXiv:2609.25190`, Section 3.2, lines 450–539):
  - Generating function `\eqref{cbc_gf}` (L454): `hasSum_centralBinom_mul_pow_real_rpow`,
    `hasSum_centralBinom_mul_pow_real`, `tsum_centralBinom_mul_pow_real`,
    `hasSum_centralBinom_mul_pow_complex`, `tsum_centralBinom_mul_pow_complex`.
  - Proposition 10 (L457, `\eqref{bin_fl_cbc}`, L459–463): `bin_fl_cbc`, `bin_fl_cbc_real`.
  - Corollary 11 (L493, Eqs L496 and L500): `sum_floor_choose_centralBinom_div_four_pow`,
    `sum_floor_choose_centralBinom_alt_div_four_pow`.
  - Proposition 12 (L511, `\eqref{p_series}`, L514–524):
    `hasSum_floor_centralBinom_p_series_real`, `tsum_floor_centralBinom_p_series_real`,
    `hasSum_floor_centralBinom_p_series_complex`,
    `hasSum_floor_centralBinom_p_series_complex_of_two_le`,
    `tsum_floor_centralBinom_p_series_complex`,
    `hasSum_floor_centralBinom_eight_pow`, `tsum_floor_centralBinom_eight_pow`,
    `hasSum_floor_centralBinom_alt_eight_pow`, `tsum_floor_centralBinom_alt_eight_pow`.

## Formalization Notes

- **Proposition 12, `\eqref{p_series}` (L509–516 and proof L534–535)**: Line 509 introduces a real
  or complex parameter $p$ with $|p| \ge 2$, and lines 534–535 rewrite
  $(\frac{p}{p+1})^{1/2} - (\frac{p}{p-1})^{1/2}$ as
  $\frac{(\sqrt{p-1} - \sqrt{p+1})\sqrt{p}}{\sqrt{(p-1)(p+1)}}$. Under the principal square root,
  this algebraic rewrite holds for real $p > 1$ (`hasSum_floor_centralBinom_p_series_real`),
  whereas at $p = -2$ (`|p| = 2`, specialized in L523/L537) one has
  $\sqrt{p-1}\sqrt{p+1} = i\sqrt{3} \cdot i = -\sqrt{3} \ne \sqrt{3} = \sqrt{(p-1)(p+1)}$, which
  reverses the sign of the second term (`erratum_p_series_neg_two`). Keeping the unsplit principal
  powers `(p / (p + 1)) ^ (1 / 2 : ℂ) - (p / (p - 1)) ^ (1 / 2 : ℂ)` yields a valid closed form on
  all of `1 < ‖p‖` (`hasSum_floor_centralBinom_p_series_complex`), recovering both $p = 2$ (L519)
  and $p = -2$ (L523).
-/

public section

namespace Papers.arxiv_2609_25190

open Filter Finset
open scoped Topology

/-! ### Section 1: Generating Function of Central Binomial Coefficients -/

/-- Real generating series of central binomial coefficients on `|x| < 1 / 4` in fractional-power
form: `∑' n, n.centralBinom * x ^ n = (1 - 4 * x) ^ (-1 / 2 : ℝ)`. -/
theorem hasSum_centralBinom_mul_pow_real_rpow {x : ℝ} (hx : |x| < 1 / 4) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) * x ^ n) ((1 - 4 * x) ^ (-1 / 2 : ℝ)) := by
  have h4x : |4 * x| < 1 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
  refine (Real.hasSum_centralBinomHalf_mul_pow h4x).congr_fun fun n ↦ ?_
  rw [Real.centralBinomHalf_def, mul_pow]; field_simp

/-- Real generating series of central binomial coefficients on `|x| < 1 / 4` in reciprocal
square-root form: `∑' n, n.centralBinom * x ^ n = 1 / √(1 - 4 * x)`. -/
theorem hasSum_centralBinom_mul_pow_real {x : ℝ} (hx : |x| < 1 / 4) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) * x ^ n) (1 / Real.sqrt (1 - 4 * x)) := by
  have hpos : 0 ≤ 1 - 4 * x := by linarith [(abs_lt.mp hx).2]
  have hval : (1 - 4 * x) ^ (-1 / 2 : ℝ) = 1 / Real.sqrt (1 - 4 * x) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hpos, ← Real.sqrt_eq_rpow,
      one_div]
  exact hval ▸ hasSum_centralBinom_mul_pow_real_rpow hx

/-- Evaluated `tsum` form of the real central binomial generating function on `|x| < 1 / 4`. -/
theorem tsum_centralBinom_mul_pow_real {x : ℝ} (hx : |x| < 1 / 4) :
    ∑' n : ℕ, (Nat.centralBinom n : ℝ) * x ^ n = 1 / Real.sqrt (1 - 4 * x) :=
  (hasSum_centralBinom_mul_pow_real hx).tsum_eq

/-- Complex generating series of central binomial coefficients on `‖z‖ < 1 / 4`:
`∑' n, n.centralBinom * z ^ n = (1 - 4 * z) ^ (-1 / 2 : ℂ)`. -/
theorem hasSum_centralBinom_mul_pow_complex {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℂ) * z ^ n) ((1 - 4 * z) ^ (-1 / 2 : ℂ)) := by
  have hball : -4 * z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one, norm_mul,
      show ‖(-4 : ℂ)‖ = 4 by norm_num]
    linarith
  have hs := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (-1 / 2 : ℂ))).hasSum hball
  rw [zero_add, show 1 + -4 * z = 1 - 4 * z by ring] at hs
  refine hs.congr_fun fun n ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  have hch_real :
      Ring.choose (-1 / 2 : ℝ) n = (-1 : ℝ) ^ n * ((Nat.centralBinom n : ℝ) / 4 ^ n) := by
    rw [← Real.centralBinomHalf_def, Real.centralBinomHalf_eq_neg_one_pow_mul_choose,
      ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  have hch_cplx : Ring.choose (-1 / 2 : ℂ) n =
      (-1 : ℂ) ^ n * ((Nat.centralBinom n : ℂ) / 4 ^ n) := by
    have hcast := (Complex.ofReal_choose (-1 / 2 : ℝ) n).symm
    rw [show ((-1 / 2 : ℝ) : ℂ) = (-1 / 2 : ℂ) by push_cast; ring] at hcast
    rw [hcast, hch_real]; push_cast; rfl
  have h4ne : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [hch_cplx, show -4 * z = (-1 : ℂ) * (4 * z) by ring, mul_pow, mul_pow]
  calc (Nat.centralBinom n : ℂ) * z ^ n
      = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * (((Nat.centralBinom n : ℂ) / 4 ^ n) * 4 ^ n) * z ^ n := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, div_mul_cancel₀ _ h4ne]
    _ = (-1 : ℂ) ^ n * ((Nat.centralBinom n : ℂ) / 4 ^ n) * ((-1 : ℂ) ^ n * (4 ^ n * z ^ n)) := by
        ring

/-- Evaluated `tsum` form of the complex central binomial generating function on `‖z‖ < 1 / 4`. -/
theorem tsum_centralBinom_mul_pow_complex {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    ∑' n : ℕ, (Nat.centralBinom n : ℂ) * z ^ n = (1 - 4 * z) ^ (-1 / 2 : ℂ) :=
  (hasSum_centralBinom_mul_pow_complex hz).tsum_eq

/-! ### Section 2: Floor-Weighted Binomial Transform of Central Binomial Coefficients -/

private lemma re_one_sub_pos_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 0 < (1 - w).re := by
  have hle : w.re ≤ ‖w‖ := Complex.re_le_norm w
  simp only [Complex.sub_re, Complex.one_re]; linarith

private lemma mem_slitPlane_one_sub_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) :
    1 - w ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (.inl (re_one_sub_pos_of_norm_lt_one hw))

private lemma div_cpow_of_re_pos {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) (c : ℂ) :
    (v / u) ^ c = v ^ c * u ^ (-c) := by
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv
  have hu_arg : |u.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hu)
  have hv_arg : |v.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hv)
  have hexp : Complex.exp (Complex.log v - Complex.log u) = v / u := by
    rw [Complex.exp_sub, Complex.exp_log hv_ne, Complex.exp_log hu_ne]
  have him_lt : -Real.pi < (Complex.log v - Complex.log u).im := by
    simp only [Complex.sub_im, Complex.log_im]
    linarith [(abs_lt.mp hu_arg).2, (abs_lt.mp hv_arg).1]
  have him_le : (Complex.log v - Complex.log u).im ≤ Real.pi := by
    simp only [Complex.sub_im, Complex.log_im]
    linarith [(abs_lt.mp hu_arg).1, (abs_lt.mp hv_arg).2]
  rw [Complex.cpow_def_of_ne_zero (div_ne_zero hv_ne hu_ne), Complex.cpow_def_of_ne_zero hv_ne,
    Complex.cpow_def_of_ne_zero hu_ne, ← hexp, Complex.log_exp him_lt him_le, sub_mul,
    sub_eq_add_neg, Complex.exp_add, mul_neg]

private lemma inv_cpow_of_re_pos {u : ℂ} (hu : 0 < u.re) (c : ℂ) :
    u ^ (-c) = (u⁻¹) ^ c := by
  have harg : u.arg ≠ Real.pi := fun h ↦ by linarith [(Complex.arg_eq_pi_iff.mp h).1]
  rw [Complex.cpow_neg, Complex.inv_cpow u c harg]

private lemma hasDerivAt_centralBinom_gf {w : ℂ} (hw : ‖w‖ < 1 / 4) :
    HasDerivAt (fun z : ℂ ↦ (1 - 4 * z) ^ (-1 / 2 : ℂ)) (2 * (1 - 4 * w) ^ (-3 / 2 : ℂ)) w := by
  have h4w : ‖4 * w‖ < 1 := by rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]; linarith
  have hlin : HasDerivAt (fun z : ℂ ↦ 1 - 4 * z) (-4) w := by
    simpa using (hasDerivAt_const w (1 : ℂ)).fun_sub ((hasDerivAt_id w).const_mul (4 : ℂ))
  refine (hlin.cpow_const (mem_slitPlane_one_sub_of_norm_lt_one h4w)).congr_deriv ?_
  rw [show (-1 / 2 : ℂ) - 1 = (-3 / 2 : ℂ) by ring]; ring

private lemma choose_neg_three_halves_real (k : ℕ) :
    Ring.choose (-3 / 2 : ℝ) k = (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) * Real.centralBinomHalf k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrec : Ring.choose (-3 / 2 : ℝ) (k + 1) =
        ((-3 / 2 : ℝ) - (k : ℝ)) / ((k : ℝ) + 1) * Ring.choose (-3 / 2 : ℝ) k := by
      rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right,
        Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
        Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_one, Nat.factorial_succ]
      push_cast; simp only [smul_eq_mul]; field_simp
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    rw [hrec, ih, Real.centralBinomHalf_succ, pow_succ]; push_cast; field_simp [hk1]; ring

private lemma hasSum_two_mul_add_one_centralBinom_complex {w : ℂ} (hw : ‖w‖ < 1 / 4) :
    HasSum (fun k : ℕ ↦ (2 * (k : ℂ) + 1) * (Nat.centralBinom k : ℂ) * w ^ k)
      ((1 - 4 * w) ^ (-3 / 2 : ℂ)) := by
  have hball : -4 * w ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one, norm_mul,
      show ‖(-4 : ℂ)‖ = 4 by norm_num]
    linarith
  have hs := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (-3 / 2 : ℂ))).hasSum hball
  rw [zero_add, show 1 + -4 * w = 1 - 4 * w by ring] at hs
  refine hs.congr_fun fun k ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  have hcast := (Complex.ofReal_choose (-3 / 2 : ℝ) k).symm
  rw [show ((-3 / 2 : ℝ) : ℂ) = (-3 / 2 : ℂ) by push_cast; ring] at hcast
  have h4ne : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  rw [hcast, choose_neg_three_halves_real, Real.centralBinomHalf_def]
  push_cast
  rw [show -4 * w = (-1 : ℂ) * (4 * w) by ring, mul_pow, mul_pow]
  calc (2 * (k : ℂ) + 1) * (Nat.centralBinom k : ℂ) * w ^ k
      = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * (2 * (k : ℂ) + 1) *
          (((Nat.centralBinom k : ℂ) / 4 ^ k) * 4 ^ k) * w ^ k := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, div_mul_cancel₀ _ h4ne]
    _ = (-1 : ℂ) ^ k * (2 * (k : ℂ) + 1) * ((Nat.centralBinom k : ℂ) / 4 ^ k) *
          ((-1 : ℂ) ^ k * (4 ^ k * w ^ k)) := by ring

private lemma hasSum_centralBinom_mul_nat_shift_complex {u z : ℂ} (huz : ‖u * z‖ < 1 / 4) :
    HasSum (fun m : ℕ ↦ ((Nat.centralBinom m : ℂ) * (m : ℂ) * u ^ (m - 1)) * z ^ m)
      (2 * z * (1 - 4 * (u * z)) ^ (-3 / 2 : ℂ)) := by
  rw [← hasSum_nat_add_iff' 1, sum_range_one]
  simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero]
  refine ((hasSum_two_mul_add_one_centralBinom_complex huz).mul_left (2 * z)).congr_fun fun k ↦ ?_
  have hcb : ((k + 1 : ℕ) : ℂ) * (Nat.centralBinom (k + 1) : ℂ) =
      2 * (2 * (k : ℂ) + 1) * (Nat.centralBinom k : ℂ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  rw [mul_comm (Nat.centralBinom (k + 1) : ℂ), hcb, Nat.add_sub_cancel, pow_succ, mul_pow]
  ring

private lemma summable_norm_centralBinom_mul_pow {w : ℂ} (hw : ‖w‖ < 1 / 4) :
    Summable (fun k : ℕ ↦ ‖(Nat.centralBinom k : ℂ) * w ^ k‖) :=
  (hasSum_centralBinom_mul_pow_real (x := ‖w‖) (by rwa [abs_norm])).summable.congr fun k ↦ by
    rw [norm_mul, Complex.norm_natCast, norm_pow]

private lemma summable_norm_centralBinom_mul_nat_shift {u z : ℂ} (huz : ‖u * z‖ < 1 / 4) :
    Summable (fun m : ℕ ↦ ‖((Nat.centralBinom m : ℂ) * (m : ℂ) * u ^ (m - 1)) * z ^ m‖) := by
  rw [← summable_nat_add_iff 1]
  have hs1 := hasSum_two_mul_add_one_centralBinom_complex (w := (‖u * z‖ : ℂ))
    (by simpa [Complex.norm_real] using huz)
  have hs_real : Summable (fun k : ℕ ↦ 2 * ‖z‖ * ((2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) *
      ‖u * z‖ ^ k)) := by
    refine ((Complex.hasSum_re hs1).summable.mul_left (2 * ‖z‖)).congr fun k ↦ ?_
    congr 1
    have hcast : (2 * (k : ℂ) + 1) * (Nat.centralBinom k : ℂ) * (‖u * z‖ : ℂ) ^ k =
        (((2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) * ‖u * z‖ ^ k : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  refine hs_real.congr fun k ↦ ?_
  have hcb : ((k + 1 : ℕ) : ℝ) * (Nat.centralBinom (k + 1) : ℝ) =
      2 * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  simp only [Nat.add_sub_cancel, norm_mul, Complex.norm_natCast, norm_pow]
  rw [mul_comm (Nat.centralBinom (k + 1) : ℝ), hcb, pow_succ, mul_pow]; ring

private lemma hasSum_cauchy_pow {a b : ℕ → ℂ} {z A B : ℂ}
    (ha : HasSum (fun k ↦ a k * z ^ k) A) (hb : HasSum (fun m ↦ b m * z ^ m) B)
    (hna : Summable (fun k ↦ ‖a k * z ^ k‖)) (hnb : Summable (fun m ↦ ‖b m * z ^ m‖)) :
    HasSum (fun m ↦ (∑ k ∈ range (m + 1), a k * b (m - k)) * z ^ m) (A * B) := by
  have hc := hasSum_sum_range_mul_of_summable_norm hna hnb
  rw [ha.tsum_eq, hb.tsum_eq] at hc
  refine hc.congr_fun fun m ↦ ?_
  rw [sum_mul]; refine sum_congr rfl fun k hk ↦ ?_
  have hkm : k + (m - k) = m := Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hk))
  calc a k * b (m - k) * z ^ m = a k * b (m - k) * (z ^ k * z ^ (m - k)) := by rw [← pow_add, hkm]
    _ = a k * z ^ k * (b (m - k) * z ^ (m - k)) := by ring

private lemma eq_zero_of_forall_hasSum_pow_zero {d : ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ z : ℂ, ‖z‖ < δ → HasSum (fun n : ℕ ↦ d n * z ^ n) 0) :
    ∀ n : ℕ, d n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let r : ℝ := δ / 2
    have hr_pos : 0 < r := half_pos hδ
    have hr_lt : r < δ := half_lt_self hδ
    have hshift : ∀ z : ℂ, z ≠ 0 → ‖z‖ < δ → HasSum (fun m : ℕ ↦ d (m + n) * z ^ m) 0 := by
      intro z hz_ne hz_lt
      have hs := (hasSum_nat_add_iff' n (f := fun k : ℕ ↦ d k * z ^ k)).mpr (hd z hz_lt)
      rw [sum_eq_zero fun k hk ↦ by rw [ih k (mem_range.mp hk), zero_mul], sub_zero] at hs
      have hmul := hs.mul_left ((z ^ n)⁻¹); rw [mul_zero] at hmul
      exact hmul.congr_fun fun m ↦ by
        have hzne : z ^ n ≠ 0 := pow_ne_zero n hz_ne; rw [pow_add]; field_simp [hzne]
    have hr_tail : Summable (fun m : ℕ ↦ ‖d (m + 1 + n)‖ * r ^ m) := by
      have hs := hshift (r : ℂ) (Complex.ofReal_ne_zero.mpr hr_pos.ne')
        (by rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; exact hr_lt)
      refine (((summable_nat_add_iff 1).mpr (summable_norm_iff.mpr hs.summable)).mul_left r⁻¹).congr
        fun m ↦ ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, pow_succ]
      field_simp [hr_pos.ne']
    by_contra hdn
    have hdn_pos : 0 < ‖d n‖ := norm_pos_iff.mpr hdn
    let C : ℝ := ∑' m : ℕ, ‖d (m + 1 + n)‖ * r ^ m
    have hC_nonneg : 0 ≤ C := tsum_nonneg fun m ↦ by positivity
    let x : ℝ := min (r / 2) (‖d n‖ / (2 * (C + 1)))
    have hx_pos : 0 < x := lt_min (half_pos hr_pos) (by positivity)
    have hx_le_r : x ≤ r := (min_le_left _ _).trans (half_lt_self hr_pos).le
    have hx_lt_δ : x < δ := (min_le_left _ _).trans_lt ((half_lt_self hr_pos).trans hr_lt)
    have hx1 := (hasSum_nat_add_iff' 1 (f := fun m : ℕ ↦ d (m + n) * (x : ℂ) ^ m)).mpr
      (hshift (x : ℂ) (Complex.ofReal_ne_zero.mpr hx_pos.ne')
        (by rw [Complex.norm_real, Real.norm_of_nonneg hx_pos.le]; exact hx_lt_δ))
    rw [sum_range_one, zero_add, pow_zero, mul_one, zero_sub] at hx1
    have hpt : ∀ m : ℕ, ‖d (m + 1 + n) * (x : ℂ) ^ (m + 1)‖ ≤ x * (‖d (m + 1 + n)‖ * r ^ m) :=
      fun m ↦ by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx_pos.le, pow_succ',
          ← mul_left_comm]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx_pos.le hx_le_r m) (norm_nonneg _))
          hx_pos.le
    have hnx : Summable (fun m : ℕ ↦ ‖d (m + 1 + n) * (x : ℂ) ^ (m + 1)‖) :=
      (hr_tail.mul_left x).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt
    have hle1 : ‖d n‖ ≤ ∑' m : ℕ, ‖d (m + 1 + n) * (x : ℂ) ^ (m + 1)‖ := by
      rw [← norm_neg, ← hx1.tsum_eq]; exact norm_tsum_le_tsum_norm hnx
    have hle2 : (∑' m : ℕ, ‖d (m + 1 + n) * (x : ℂ) ^ (m + 1)‖) ≤ x * C := by
      rw [← tsum_mul_left]; exact hnx.tsum_le_tsum hpt (hr_tail.mul_left x)
    have h1 : x * (C + 1) ≤ ‖d n‖ / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq (by field_simp)
    nlinarith

private lemma cbc_euler_rhs_eq {μ l z : ℂ} (hu_re : 0 < (1 - l * z).re)
    (hv1_re : 0 < (1 - (l + 4 * μ) * z).re) (hv2_re : 0 < (1 - (l - 4 * μ) * z).re) :
    μ * z / (2 * (1 - l * z) ^ 2) * (2 * (1 - 4 * (μ * z / (1 - l * z))) ^ (-3 / 2 : ℂ)) -
        1 / 4 * (1 - l * z)⁻¹ *
          ((1 - 4 * (μ * z / (1 - l * z))) ^ (-1 / 2 : ℂ) -
            (1 - 4 * (-μ * z / (1 - l * z))) ^ (-1 / 2 : ℂ)) =
      μ / 2 * ((1 - l * z) ^ (-1 / 2 : ℂ) * (2 * z * (1 - (l + 4 * μ) * z) ^ (-3 / 2 : ℂ))) -
        1 / 4 * ((1 - l * z) ^ (-1 / 2 : ℂ) * (1 - (l + 4 * μ) * z) ^ (-1 / 2 : ℂ) -
          (1 - l * z) ^ (-1 / 2 : ℂ) * (1 - (l - 4 * μ) * z) ^ (-1 / 2 : ℂ)) := by
  have hu_ne : 1 - l * z ≠ 0 := fun h ↦ by simp [h] at hu_re
  have hpow_u2 : ((1 - l * z) ^ 2)⁻¹ * (1 - l * z) ^ (3 / 2 : ℂ) = (1 - l * z) ^ (-1 / 2 : ℂ) := by
    rw [← Complex.cpow_ofNat (1 - l * z) 2, ← Complex.cpow_neg,
      ← Complex.cpow_add _ _ hu_ne]; congr 1; ring
  have hpow_u1 : (1 - l * z)⁻¹ * (1 - l * z) ^ (1 / 2 : ℂ) = (1 - l * z) ^ (-1 / 2 : ℂ) := by
    rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hu_ne]; congr 1; ring
  have harg1 : 1 - 4 * (μ * z / (1 - l * z)) = (1 - (l + 4 * μ) * z) / (1 - l * z) := by
    rw [eq_div_iff hu_ne, sub_mul, mul_assoc, div_mul_cancel₀ _ hu_ne]; ring
  have harg2 : 1 - 4 * (-μ * z / (1 - l * z)) = (1 - (l - 4 * μ) * z) / (1 - l * z) := by
    rw [eq_div_iff hu_ne, sub_mul, mul_assoc, div_mul_cancel₀ _ hu_ne]; ring
  have hd1 := div_cpow_of_re_pos hu_re hv1_re (-3 / 2 : ℂ)
  rw [show -(-3 / 2 : ℂ) = (3 / 2 : ℂ) by ring] at hd1
  have hd2 := div_cpow_of_re_pos hu_re hv1_re (-1 / 2 : ℂ)
  rw [show -(-1 / 2 : ℂ) = (1 / 2 : ℂ) by ring] at hd2
  have hd3 := div_cpow_of_re_pos hu_re hv2_re (-1 / 2 : ℂ)
  rw [show -(-1 / 2 : ℂ) = (1 / 2 : ℂ) by ring] at hd3
  rw [harg1, harg2, hd1, hd2, hd3]
  have ht1 : μ * z / (2 * (1 - l * z) ^ 2) *
      (2 * ((1 - (l + 4 * μ) * z) ^ (-3 / 2 : ℂ) * (1 - l * z) ^ (3 / 2 : ℂ))) =
      μ / 2 * ((1 - l * z) ^ (-1 / 2 : ℂ) * (2 * z * (1 - (l + 4 * μ) * z) ^ (-3 / 2 : ℂ))) := by
    calc μ * z / (2 * (1 - l * z) ^ 2) *
          (2 * ((1 - (l + 4 * μ) * z) ^ (-3 / 2 : ℂ) * (1 - l * z) ^ (3 / 2 : ℂ)))
        = μ * z * (1 - (l + 4 * μ) * z) ^ (-3 / 2 : ℂ) *
            (((1 - l * z) ^ 2)⁻¹ * (1 - l * z) ^ (3 / 2 : ℂ)) := by
          rw [div_eq_mul_inv, mul_inv]; ring
      _ = μ / 2 * ((1 - l * z) ^ (-1 / 2 : ℂ) *
            (2 * z * (1 - (l + 4 * μ) * z) ^ (-3 / 2 : ℂ))) := by rw [hpow_u2]; ring
  have ht2 : (1 - l * z)⁻¹ *
      ((1 - (l + 4 * μ) * z) ^ (-1 / 2 : ℂ) * (1 - l * z) ^ (1 / 2 : ℂ) -
        (1 - (l - 4 * μ) * z) ^ (-1 / 2 : ℂ) * (1 - l * z) ^ (1 / 2 : ℂ)) =
      (1 - l * z) ^ (-1 / 2 : ℂ) * (1 - (l + 4 * μ) * z) ^ (-1 / 2 : ℂ) -
        (1 - l * z) ^ (-1 / 2 : ℂ) * (1 - (l - 4 * μ) * z) ^ (-1 / 2 : ℂ) := by
    linear_combination
      ((1 - (l + 4 * μ) * z) ^ (-1 / 2 : ℂ) - (1 - (l - 4 * μ) * z) ^ (-1 / 2 : ℂ)) * hpow_u1
  rw [ht1, mul_assoc (1 / 4 : ℂ), ht2]

/-- Floor-weighted binomial transform of central binomial coefficients over `ℂ`: for all `1 ≤ n`
and complex parameters `μ, l`, `floorEulerSum n μ l (fun k ↦ k.centralBinom)` expands as a linear
combination of Cauchy convolutions of central binomial coefficients. -/
theorem bin_fl_cbc {n : ℕ} (hn : 1 ≤ n) (μ l : ℂ) :
    floorEulerSum n μ l (fun k ↦ (Nat.centralBinom k : ℂ)) =
      μ * (2 : ℂ) ^ (-2 * (n : ℤ) + 1) *
          ∑ k ∈ range (n + 1),
            (Nat.centralBinom k : ℂ) * (Nat.centralBinom (n - k) : ℂ) *
              ((n - k : ℕ) : ℂ) * l ^ k * (l + 4 * μ) ^ (n - 1 - k) -
        (2 : ℂ) ^ (-(2 * (n : ℤ) + 2)) *
          ∑ k ∈ range (n + 1),
            (Nat.centralBinom k : ℂ) * (Nat.centralBinom (n - k) : ℂ) *
              l ^ k * ((l + 4 * μ) ^ (n - k) - (l - 4 * μ) ^ (n - k)) := by
  let pL : ℕ → ℂ := fun k ↦ (Nat.centralBinom k : ℂ) * (l / 4) ^ k
  let pD : ℕ → ℂ := fun m ↦ (Nat.centralBinom m : ℂ) * (m : ℂ) * ((l + 4 * μ) / 4) ^ (m - 1)
  let pP : ℕ → ℂ := fun m ↦ (Nat.centralBinom m : ℂ) * ((l + 4 * μ) / 4) ^ m
  let pM : ℕ → ℂ := fun m ↦ (Nat.centralBinom m : ℂ) * ((l - 4 * μ) / 4) ^ m
  let rhsSeq : ℕ → ℂ := fun m ↦
    μ / 2 * (∑ k ∈ range (m + 1), pL k * pD (m - k)) -
      1 / 4 * ((∑ k ∈ range (m + 1), pL k * pP (m - k)) -
        ∑ k ∈ range (m + 1), pL k * pM (m - k))
  let M : ℝ := ‖l‖ + 8 * ‖μ‖ + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have heq_seq : ∀ m : ℕ,
      floorEulerSum m μ l (fun k ↦ (Nat.centralBinom k : ℂ)) - rhsSeq m = 0 := by
    refine eq_zero_of_forall_hasSum_pow_zero (δ := 1 / (4 * M)) (by positivity) fun z hz ↦ ?_
    have hMz : M * ‖z‖ < 1 / 4 := by
      linarith [(lt_div_iff₀' (by positivity : 0 < 4 * M)).mp hz]
    have hlz_q : ‖l * z‖ < 1 / 4 := by
      rw [norm_mul]; dsimp [M] at hMz; nlinarith [norm_nonneg μ, norm_nonneg z]
    have hlz_one : ‖l * z‖ < 1 := hlz_q.trans (by norm_num)
    have hμz : ‖μ * z‖ < (1 / 4 : ℝ) * (1 - ‖l * z‖) := by
      rw [norm_mul]; dsimp [M] at hMz; nlinarith [norm_nonneg l, norm_nonneg z]
    have hlpz : ‖(l + 4 * μ) * z‖ < 1 / 4 := by
      have hle : ‖(l + 4 * μ) * z‖ ≤ (‖l‖ + 4 * ‖μ‖) * ‖z‖ := by
        rw [norm_mul, ← show ‖4 * μ‖ = 4 * ‖μ‖ by rw [norm_mul]; norm_num]
        exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg z)
      dsimp [M] at hMz; nlinarith [norm_nonneg μ, norm_nonneg z]
    have hlmz : ‖(l - 4 * μ) * z‖ < 1 / 4 := by
      have hle : ‖(l - 4 * μ) * z‖ ≤ (‖l‖ + 4 * ‖μ‖) * ‖z‖ := by
        rw [norm_mul, ← show ‖4 * μ‖ = 4 * ‖μ‖ by rw [norm_mul]; norm_num]
        exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg z)
      dsimp [M] at hMz; nlinarith [norm_nonneg μ, norm_nonneg z]
    have hw_lt : ‖μ * z / (1 - l * z)‖ < 1 / 4 := by
      have hlz_pos : 0 < 1 - ‖l * z‖ := sub_pos.mpr hlz_one
      have hlow : 1 - ‖l * z‖ ≤ ‖1 - l * z‖ := by
        simpa [norm_one] using norm_sub_norm_le (1 : ℂ) (l * z)
      rw [norm_div]
      exact (div_le_div_of_nonneg_left (norm_nonneg _) hlz_pos hlow).trans_lt
        ((div_lt_iff₀ hlz_pos).mpr hμz)
    have h1 := (floorEulerSum_hasSum (R := 1 / 4) (by norm_num)
      (fun w hw ↦ hasSum_centralBinom_mul_pow_complex hw) hlz_one hμz
      (hasDerivAt_centralBinom_gf hw_lt)).congr_fun fun m ↦ mul_comm _ (z ^ m)
    have hl4z : ‖(l / 4) * z‖ < 1 / 4 := by
      rw [div_mul_eq_mul_div, norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num]; linarith
    have hlp4z : ‖((l + 4 * μ) / 4) * z‖ < 1 / 4 := by
      rw [div_mul_eq_mul_div, norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num]; linarith
    have hlm4z : ‖((l - 4 * μ) / 4) * z‖ < 1 / 4 := by
      rw [div_mul_eq_mul_div, norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num]; linarith
    have hsL : HasSum (fun k : ℕ ↦ pL k * z ^ k) ((1 - l * z) ^ (-1 / 2 : ℂ)) := by
      simpa [pL, mul_pow, mul_assoc, show 4 * (l / 4 * z) = l * z by ring] using
        hasSum_centralBinom_mul_pow_complex hl4z
    have hsP : HasSum (fun m : ℕ ↦ pP m * z ^ m) ((1 - (l + 4 * μ) * z) ^ (-1 / 2 : ℂ)) := by
      simpa [pP, mul_pow, mul_assoc, show 4 * ((l + 4 * μ) / 4 * z) = (l + 4 * μ) * z by ring]
        using hasSum_centralBinom_mul_pow_complex hlp4z
    have hsM : HasSum (fun m : ℕ ↦ pM m * z ^ m) ((1 - (l - 4 * μ) * z) ^ (-1 / 2 : ℂ)) := by
      simpa [pM, mul_pow, mul_assoc, show 4 * ((l - 4 * μ) / 4 * z) = (l - 4 * μ) * z by ring]
        using hasSum_centralBinom_mul_pow_complex hlm4z
    have hsD : HasSum (fun m : ℕ ↦ pD m * z ^ m)
        (2 * z * (1 - (l + 4 * μ) * z) ^ (-3 / 2 : ℂ)) := by
      simpa [pD, show 4 * ((l + 4 * μ) / 4 * z) = (l + 4 * μ) * z by ring] using
        hasSum_centralBinom_mul_nat_shift_complex hlp4z
    have hnL : Summable (fun k : ℕ ↦ ‖pL k * z ^ k‖) :=
      (summable_norm_centralBinom_mul_pow hl4z).congr fun k ↦ by dsimp [pL]; rw [mul_pow]; ring_nf
    have hnP : Summable (fun m : ℕ ↦ ‖pP m * z ^ m‖) :=
      (summable_norm_centralBinom_mul_pow hlp4z).congr fun m ↦ by dsimp [pP]; rw [mul_pow]; ring_nf
    have hnM : Summable (fun m : ℕ ↦ ‖pM m * z ^ m‖) :=
      (summable_norm_centralBinom_mul_pow hlm4z).congr fun m ↦ by dsimp [pM]; rw [mul_pow]; ring_nf
    have hcD := hasSum_cauchy_pow hsL hsD hnL (summable_norm_centralBinom_mul_nat_shift hlp4z)
    have hcP := hasSum_cauchy_pow hsL hsP hnL hnP
    have hcM := hasSum_cauchy_pow hsL hsM hnL hnM
    have h2 : HasSum (fun m : ℕ ↦ rhsSeq m * z ^ m)
        (μ / 2 * ((1 - l * z) ^ (-1 / 2 : ℂ) * (2 * z * (1 - (l + 4 * μ) * z) ^ (-3 / 2 : ℂ))) -
          1 / 4 * ((1 - l * z) ^ (-1 / 2 : ℂ) * (1 - (l + 4 * μ) * z) ^ (-1 / 2 : ℂ) -
            (1 - l * z) ^ (-1 / 2 : ℂ) * (1 - (l - 4 * μ) * z) ^ (-1 / 2 : ℂ))) :=
      (((hcD.mul_left (μ / 2)).sub ((hcP.sub hcM).mul_left (1 / 4)))).congr_fun fun m ↦ by
        dsimp [rhsSeq]; ring
    rw [cbc_euler_rhs_eq (re_one_sub_pos_of_norm_lt_one hlz_one)
      (re_one_sub_pos_of_norm_lt_one (hlpz.trans (by norm_num)))
      (re_one_sub_pos_of_norm_lt_one (hlmz.trans (by norm_num)))] at h1
    simpa [sub_mul, sub_self] using h1.sub h2
  rw [sub_eq_zero.mp (heq_seq n)]
  dsimp only [rhsSeq, pL, pD, pP, pM]
  have h2_pow1 : (1 / 2 : ℂ) * ((4 : ℂ) ^ (n - 1))⁻¹ = (2 : ℂ) ^ (-2 * (n : ℤ) + 1) := by
    have h4 : (4 : ℂ) ^ (n - 1) = (2 : ℂ) ^ (2 * ((n - 1 : ℕ) : ℤ)) := by
      rw [show (4 : ℂ) = (2 : ℂ) ^ (2 : ℕ) by norm_num, ← pow_mul, ← zpow_natCast]
      push_cast; rfl
    rw [h4, Nat.cast_sub hn, ← zpow_neg, show (1 / 2 : ℂ) = (2 : ℂ) ^ (-1 : ℤ) by norm_num,
      ← zpow_add₀ two_ne_zero]; congr 1; ring
  have h2_pow2 : (1 / 4 : ℂ) * ((4 : ℂ) ^ n)⁻¹ = (2 : ℂ) ^ (-(2 * (n : ℤ) + 2)) := by
    have h4 : (4 : ℂ) ^ n = (2 : ℂ) ^ (2 * (n : ℤ)) := by
      rw [show (4 : ℂ) = (2 : ℂ) ^ (2 : ℕ) by norm_num, ← pow_mul, ← zpow_natCast]
      push_cast; rfl
    rw [h4, ← zpow_neg, show (1 / 4 : ℂ) = (2 : ℂ) ^ (-2 : ℤ) by norm_num,
      ← zpow_add₀ two_ne_zero]; congr 1; ring
  have hsum1 : μ / 2 * (∑ k ∈ range (n + 1),
        (Nat.centralBinom k : ℂ) * (l / 4) ^ k *
          ((Nat.centralBinom (n - k) : ℂ) * ((n - k : ℕ) : ℂ) *
            ((l + 4 * μ) / 4) ^ (n - k - 1))) =
      μ * (2 : ℂ) ^ (-2 * (n : ℤ) + 1) *
        ∑ k ∈ range (n + 1),
          (Nat.centralBinom k : ℂ) * (Nat.centralBinom (n - k) : ℂ) *
            ((n - k : ℕ) : ℂ) * l ^ k * (l + 4 * μ) ^ (n - 1 - k) := by
    rw [← h2_pow1, show μ * ((1 / 2 : ℂ) * ((4 : ℂ) ^ (n - 1))⁻¹) =
      (μ / 2) * ((4 : ℂ) ^ (n - 1))⁻¹ by ring, mul_assoc]
    congr 1; rw [mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (mem_range.mp hk)) with rfl | hkn
    · simp
    · have hsub1 : n - k - 1 = n - 1 - k := by omega
      have hadd1 : k + (n - 1 - k) = n - 1 := by omega
      have h4k : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      have h4m : (4 : ℂ) ^ (n - 1 - k) ≠ 0 := pow_ne_zero _ (by norm_num)
      have h4n1 : (4 : ℂ) ^ (n - 1) = (4 : ℂ) ^ k * (4 : ℂ) ^ (n - 1 - k) := by
        rw [← pow_add, hadd1]
      rw [hsub1, div_pow, div_pow, h4n1, mul_inv]; field_simp [h4k, h4m]
  have hsum2 : (1 / 4 : ℂ) *
        ((∑ k ∈ range (n + 1),
            (Nat.centralBinom k : ℂ) * (l / 4) ^ k *
              ((Nat.centralBinom (n - k) : ℂ) * ((l + 4 * μ) / 4) ^ (n - k))) -
          ∑ k ∈ range (n + 1),
            (Nat.centralBinom k : ℂ) * (l / 4) ^ k *
              ((Nat.centralBinom (n - k) : ℂ) * ((l - 4 * μ) / 4) ^ (n - k))) =
      (2 : ℂ) ^ (-(2 * (n : ℤ) + 2)) *
        ∑ k ∈ range (n + 1),
          (Nat.centralBinom k : ℂ) * (Nat.centralBinom (n - k) : ℂ) *
            l ^ k * ((l + 4 * μ) ^ (n - k) - (l - 4 * μ) ^ (n - k)) := by
    rw [← h2_pow2, ← sum_sub_distrib, mul_assoc]
    congr 1; rw [mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hadd : k + (n - k) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hk))
    have h4k : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have h4m : (4 : ℂ) ^ (n - k) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h4n : (4 : ℂ) ^ n = (4 : ℂ) ^ k * (4 : ℂ) ^ (n - k) := by rw [← pow_add, hadd]
    rw [div_pow, div_pow, div_pow, h4n, mul_inv]; field_simp [h4k, h4m]
  rw [hsum1, hsum2]

/-- Real specialization of the floor-weighted binomial transform of central binomial coefficients
for all `1 ≤ n` and `μ, l : ℝ`. -/
theorem bin_fl_cbc_real {n : ℕ} (hn : 1 ≤ n) (μ l : ℝ) :
    floorEulerSum n μ l (fun k ↦ (Nat.centralBinom k : ℝ)) =
      μ * (2 : ℝ) ^ (-2 * (n : ℤ) + 1) *
          ∑ k ∈ range (n + 1),
            (Nat.centralBinom k : ℝ) * (Nat.centralBinom (n - k) : ℝ) *
              ((n - k : ℕ) : ℝ) * l ^ k * (l + 4 * μ) ^ (n - 1 - k) -
        (2 : ℝ) ^ (-(2 * (n : ℤ) + 2)) *
          ∑ k ∈ range (n + 1),
            (Nat.centralBinom k : ℝ) * (Nat.centralBinom (n - k) : ℝ) *
              l ^ k * ((l + 4 * μ) ^ (n - k) - (l - 4 * μ) ^ (n - k)) := by
  apply Complex.ofReal_injective
  have hc := bin_fl_cbc hn (μ : ℂ) (l : ℂ)
  have hlhs : ((floorEulerSum n μ l (fun k ↦ (Nat.centralBinom k : ℝ)) : ℝ) : ℂ) =
      floorEulerSum n (μ : ℂ) (l : ℂ) (fun k ↦ (Nat.centralBinom k : ℂ)) := by
    rw [floorEulerSum_def, floorEulerSum_def]; push_cast; rfl
  rw [hlhs, hc]; push_cast; rfl

/-! ### Section 3: Specializations at `l = ± 4 * μ` -/

/-- Closed form for the floor-weighted central binomial sum
`∑_{k=0}^n C(n, k) C(2k, k) ⌊k / 2⌋ 2 ^ (-2k)` for all `n : ℕ`. -/
theorem sum_floor_choose_centralBinom_div_four_pow (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (Nat.choose n k : ℝ) * (Nat.centralBinom k : ℝ) * ((k / 2 : ℕ) : ℝ) *
          (2 : ℝ) ^ (-2 * (k : ℤ)) =
      (2 : ℝ) ^ (-2 * ((n : ℤ) + 1)) *
        ∑ k ∈ Icc 2 n,
          (Nat.centralBinom k : ℝ) * (Nat.centralBinom (n - k) : ℝ) *
            (2 : ℝ) ^ k * ((k : ℝ) - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hlhs : ∑ k ∈ range (n + 1),
          (Nat.choose n k : ℝ) * (Nat.centralBinom k : ℝ) * ((k / 2 : ℕ) : ℝ) *
            (2 : ℝ) ^ (-2 * (k : ℤ)) =
        floorEulerSum n (1 / 4 : ℝ) 1 (fun k ↦ (Nat.centralBinom k : ℝ)) := by
      rw [floorEulerSum_def]
      refine sum_congr rfl fun k _ ↦ ?_
      have hpow : (2 : ℝ) ^ (-2 * (k : ℤ)) = (1 / 4 : ℝ) ^ k := by
        rw [zpow_mul, zpow_natCast]; norm_num
      rw [hpow, one_pow]; ring
    rw [hlhs, bin_fl_cbc_real hn (1 / 4 : ℝ) 1,
      show (1 : ℝ) + 4 * (1 / 4 : ℝ) = 2 by norm_num,
      show (1 : ℝ) - 4 * (1 / 4 : ℝ) = 0 by norm_num]
    have href1 : (1 / 4 : ℝ) * (2 : ℝ) ^ (-2 * (n : ℤ) + 1) *
          (∑ j ∈ range (n + 1),
            (Nat.centralBinom j : ℝ) * (Nat.centralBinom (n - j) : ℝ) *
              ((n - j : ℕ) : ℝ) * (1 : ℝ) ^ j * (2 : ℝ) ^ (n - 1 - j)) =
        (2 : ℝ) ^ (-2 * ((n : ℤ) + 1)) *
          ∑ k ∈ range (n + 1),
            (Nat.centralBinom k : ℝ) * (Nat.centralBinom (n - k) : ℝ) *
              (k : ℝ) * (2 : ℝ) ^ k := by
      rw [← sum_range_reflect (fun j ↦ (Nat.centralBinom j : ℝ) *
        (Nat.centralBinom (n - j) : ℝ) * ((n - j : ℕ) : ℝ) * (1 : ℝ) ^ j *
        (2 : ℝ) ^ (n - 1 - j)) (n + 1)]
      have hpre : (1 / 4 : ℝ) * (2 : ℝ) ^ (-2 * (n : ℤ) + 1) =
          (2 : ℝ) ^ (-2 * ((n : ℤ) + 1)) * 2 := by
        rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, ← zpow_add₀ two_ne_zero,
          show (2 : ℝ) ^ (-2 * ((n : ℤ) + 1)) * 2 =
            (2 : ℝ) ^ (-2 * ((n : ℤ) + 1)) * (2 : ℝ) ^ (1 : ℤ) by simp,
          ← zpow_add₀ two_ne_zero]; congr 1; ring
      rw [hpre, mul_assoc, mul_sum]; congr 1
      refine sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega, one_pow, mul_one]
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp
      · have h2k : (2 : ℝ) * (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ k := by
          rw [← pow_succ', Nat.sub_add_cancel hk_pos]
        rw [show n - 1 - (n - k) = k - 1 by omega]
        linear_combination (Nat.centralBinom (n - k) : ℝ) * (Nat.centralBinom k : ℝ) *
          (k : ℝ) * h2k
    have href2 : ∑ j ∈ range (n + 1),
          (Nat.centralBinom j : ℝ) * (Nat.centralBinom (n - j) : ℝ) *
            (1 : ℝ) ^ j * ((2 : ℝ) ^ (n - j) - (0 : ℝ) ^ (n - j)) =
        ∑ k ∈ range (n + 1),
          (Nat.centralBinom k : ℝ) * (Nat.centralBinom (n - k) : ℝ) *
            ((2 : ℝ) ^ k - (0 : ℝ) ^ k) := by
      rw [← sum_range_reflect (fun j ↦ (Nat.centralBinom j : ℝ) *
        (Nat.centralBinom (n - j) : ℝ) * (1 : ℝ) ^ j *
        ((2 : ℝ) ^ (n - j) - (0 : ℝ) ^ (n - j))) (n + 1)]
      refine sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega, one_pow]; ring
    rw [href1, href2, show -(2 * (n : ℤ) + 2) = -2 * ((n : ℤ) + 1) by ring, ← mul_sub,
      ← sum_sub_distrib]
    congr 1
    have hsub_icc : Icc 2 n ⊆ range (n + 1) := fun k hk ↦
      mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hk).2)
    rw [← sum_subset hsub_icc]
    · refine sum_congr rfl fun k hk ↦ ?_
      rw [zero_pow (by have := (mem_Icc.mp hk).1; omega : k ≠ 0), sub_zero]; ring
    · intro k hk hnot
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hk_lt2 : k < 2 := by
        by_contra hge; exact hnot (mem_Icc.mpr ⟨not_lt.mp hge, hkn⟩)
      interval_cases k <;> simp

/-- Closed form for the alternating floor-weighted central binomial sum
`∑_{k=0}^n C(n, k) C(2k, k) ⌊k / 2⌋ (-1) ^ k 2 ^ (-2k)` for all `1 ≤ n`. -/
theorem sum_floor_choose_centralBinom_alt_div_four_pow {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ range (n + 1),
        (Nat.choose n k : ℝ) * (Nat.centralBinom k : ℝ) * ((k / 2 : ℕ) : ℝ) *
          (-1 : ℝ) ^ k * (2 : ℝ) ^ (-2 * (k : ℤ)) =
      (2 : ℝ) ^ (-((n : ℤ) + 2)) *
          ∑ k ∈ range (n + 1),
            (Nat.centralBinom k : ℝ) * (Nat.centralBinom (n - k) : ℝ) *
              (2 : ℝ) ^ (-(k : ℤ)) -
        (2 : ℝ) ^ (-(2 * (n : ℤ) + 2)) *
          ((Nat.centralBinom n : ℝ) + 4 * (Nat.centralBinom (n - 1) : ℝ)) := by
  have hlhs : ∑ k ∈ range (n + 1),
        (Nat.choose n k : ℝ) * (Nat.centralBinom k : ℝ) * ((k / 2 : ℕ) : ℝ) *
          (-1 : ℝ) ^ k * (2 : ℝ) ^ (-2 * (k : ℤ)) =
      floorEulerSum n (-1 / 4 : ℝ) 1 (fun k ↦ (Nat.centralBinom k : ℝ)) := by
    rw [floorEulerSum_def]
    refine sum_congr rfl fun k _ ↦ ?_
    have hpow : (-1 : ℝ) ^ k * (2 : ℝ) ^ (-2 * (k : ℤ)) = (-1 / 4 : ℝ) ^ k := by
      rw [zpow_mul, zpow_natCast, ← mul_pow]; congr 1; norm_num
    rw [one_pow, ← hpow]; ring
  rw [hlhs, bin_fl_cbc_real hn (-1 / 4 : ℝ) 1,
    show (1 : ℝ) + 4 * (-1 / 4 : ℝ) = 0 by norm_num,
    show (1 : ℝ) - 4 * (-1 / 4 : ℝ) = 2 by norm_num]
  have hfirst : ∑ k ∈ range (n + 1),
        (Nat.centralBinom k : ℝ) * (Nat.centralBinom (n - k) : ℝ) *
          ((n - k : ℕ) : ℝ) * (1 : ℝ) ^ k * (0 : ℝ) ^ (n - 1 - k) =
      2 * (Nat.centralBinom (n - 1) : ℝ) := by
    rw [sum_eq_single (n - 1)]
    · have hcb1 : Nat.centralBinom 1 = 2 := rfl
      rw [show n - (n - 1) = 1 by omega, hcb1, Nat.sub_self, pow_zero, one_pow]; push_cast; ring
    · intro k hk hne
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (mem_range.mp hk)) with rfl | hlt
      · simp
      · rw [zero_pow (by omega : n - 1 - k ≠ 0), mul_zero]
    · intro hnot; exact False.elim (hnot (mem_range.mpr (by omega)))
  have hsecond_zero : ∑ k ∈ range (n + 1),
        (Nat.centralBinom k : ℝ) * (Nat.centralBinom (n - k) : ℝ) *
          (1 : ℝ) ^ k * (0 : ℝ) ^ (n - k) =
      (Nat.centralBinom n : ℝ) := by
    rw [sum_eq_single n]
    · simp
    · intro k hk hne
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [zero_pow (by omega : n - k ≠ 0), mul_zero]
    · intro hnot; exact False.elim (hnot (mem_range.mpr (Nat.lt_succ_self n)))
  have hsecond_split : ∑ k ∈ range (n + 1),
        (Nat.centralBinom k : ℝ) * (Nat.centralBinom (n - k) : ℝ) *
          (1 : ℝ) ^ k * ((0 : ℝ) ^ (n - k) - (2 : ℝ) ^ (n - k)) =
      (Nat.centralBinom n : ℝ) -
        (2 : ℝ) ^ n * ∑ k ∈ range (n + 1),
          (Nat.centralBinom k : ℝ) * (Nat.centralBinom (n - k) : ℝ) *
            (2 : ℝ) ^ (-(k : ℤ)) := by
    simp_rw [mul_sub]; rw [sum_sub_distrib, hsecond_zero]; congr 1; rw [mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hpow : (2 : ℝ) ^ (n - k) = (2 : ℝ) ^ n * (2 : ℝ) ^ (-(k : ℤ)) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero, Nat.cast_sub hkn]
      ring_nf
    rw [one_pow, mul_one, hpow]; ring
  have hpre1 : (-1 / 4 : ℝ) * (2 : ℝ) ^ (-2 * (n : ℤ) + 1) *
      (2 * (Nat.centralBinom (n - 1) : ℝ)) =
      -(2 : ℝ) ^ (-(2 * (n : ℤ) + 2)) * (4 * (Nat.centralBinom (n - 1) : ℝ)) := by
    have hp : (1 / 4 : ℝ) * (2 : ℝ) ^ (-2 * (n : ℤ) + 1) * 2 =
        (2 : ℝ) ^ (-(2 * (n : ℤ) + 2)) * 4 := by
      rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num,
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_add₀ two_ne_zero,
        show (2 : ℝ) ^ (-2 + (-2 * (n : ℤ) + 1)) * 2 =
          (2 : ℝ) ^ (-2 + (-2 * (n : ℤ) + 1)) * (2 : ℝ) ^ (1 : ℤ) by simp,
        ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]; congr 1; ring
    linear_combination -(Nat.centralBinom (n - 1) : ℝ) * hp
  have hpre2 : (2 : ℝ) ^ (-(2 * (n : ℤ) + 2)) * (2 : ℝ) ^ n = (2 : ℝ) ^ (-((n : ℤ) + 2)) := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; ring
  rw [hfirst, hsecond_split, hpre1]
  linear_combination
    (∑ k ∈ range (n + 1),
      (Nat.centralBinom k : ℝ) * (Nat.centralBinom (n - k) : ℝ) * (2 : ℝ) ^ (-(k : ℤ))) * hpre2

/-! ### Section 4: Scaled Infinite Series, `p = ± 2` Evaluations, and Erratum #4 -/

/-- Repaired complex closed form for the floor-weighted central binomial power series on
`1 < ‖p‖`, using unsplit principal fractional powers. -/
theorem hasSum_floor_centralBinom_p_series_complex {p : ℂ} (hp : 1 < ‖p‖) :
    HasSum
      (fun k : ℕ ↦ (Nat.centralBinom k : ℂ) * ((k / 2 : ℕ) : ℂ) *
        (2 : ℂ) ^ (-2 * (k : ℤ)) * p ^ (-(k : ℤ)))
      (1 / 4 * (1 / p * (p / (p - 1)) ^ (3 / 2 : ℂ) +
        (p / (p + 1)) ^ (1 / 2 : ℂ) - (p / (p - 1)) ^ (1 / 2 : ℂ))) := by
  have hp_pos : 0 < ‖p‖ := zero_lt_one.trans hp
  have hp_ne : p ≠ 0 := norm_ne_zero_iff.mp hp_pos.ne'
  have hinv_lt : ‖1 / p‖ < 1 := by
    rw [norm_div, norm_one]; exact (div_lt_one hp_pos).mpr hp
  have hw_pos : ‖(1 / (4 * p) : ℂ)‖ < 1 / 4 := by
    rw [show (1 / (4 * p) : ℂ) = (1 / 4 : ℂ) * (1 / p) by ring, norm_mul,
      show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]; linarith
  have hw_neg : ‖(-1 / (4 * p) : ℂ)‖ < 1 / 4 := by rwa [neg_div, norm_neg]
  let a : ℕ → ℂ := fun k ↦ (Nat.centralBinom k : ℂ) * (2 : ℂ) ^ (-2 * (k : ℤ)) * p ^ (-(k : ℤ))
  have ha_eq : ∀ k : ℕ, a k = (Nat.centralBinom k : ℂ) * (1 / (4 * p)) ^ k := fun k ↦ by
    dsimp [a]
    have h2 : (2 : ℂ) ^ (-2 * (k : ℤ)) = (1 / 4 : ℂ) ^ k := by
      rw [zpow_mul, zpow_natCast]; norm_num
    have hp_pow : p ^ (-(k : ℤ)) = (1 / p) ^ k := by rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    rw [h2, hp_pow, mul_assoc, ← mul_pow]
    congr 2; ring
  have hf1 : HasSum a ((1 - 1 / p) ^ (-1 / 2 : ℂ)) := by
    have hs := hasSum_centralBinom_mul_pow_complex hw_pos
    rw [show 1 - 4 * (1 / (4 * p)) = 1 - 1 / p by field_simp [hp_ne]] at hs
    exact hs.congr_fun ha_eq
  have hfm1 : HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * a n) ((1 + 1 / p) ^ (-1 / 2 : ℂ)) := by
    have hs := hasSum_centralBinom_mul_pow_complex hw_neg
    rw [show 1 - 4 * (-1 / (4 * p)) = 1 + 1 / p by field_simp [hp_ne]; ring] at hs
    refine hs.congr_fun fun n ↦ ?_
    rw [ha_eq, show (-1 / (4 * p) : ℂ) = (-1 : ℂ) * (1 / (4 * p)) by ring, mul_pow]; ring
  have hdf1 : HasSum (fun n : ℕ ↦ (n : ℂ) * a n) (1 / (2 * p) * (1 - 1 / p) ^ (-3 / 2 : ℂ)) := by
    have hs := hasSum_centralBinom_mul_nat_shift_complex (u := 1) (z := 1 / (4 * p))
      (by simpa using hw_pos)
    rw [one_mul, show 2 * (1 / (4 * p)) * (1 - 4 * (1 / (4 * p))) ^ (-3 / 2 : ℂ) =
        1 / (2 * p) * (1 - 1 / p) ^ (-3 / 2 : ℂ) by
      rw [show 4 * (1 / (4 * p)) = 1 / p by field_simp [hp_ne],
        show (2 : ℂ) * (1 / (4 * p)) = 1 / (2 * p) by field_simp [hp_ne]; ring]] at hs
    exact hs.congr_fun fun n ↦ by rw [one_pow, mul_one, ha_eq]; ring
  have hlim := floorEulerSum_limit_hasSum hf1 hfm1 hdf1
  rw [(floorEulerSum_limit_odd_hasSum hf1 hfm1).tsum_eq] at hlim
  have hre_sub : 0 < (1 - 1 / p).re := re_one_sub_pos_of_norm_lt_one hinv_lt
  have hre_add : 0 < (1 + 1 / p).re := by
    simpa [sub_neg_eq_add] using
      re_one_sub_pos_of_norm_lt_one (w := -(1 / p)) (by rwa [norm_neg])
  have hp1_ne : p - 1 ≠ 0 := fun h ↦ lt_irrefl (1 : ℝ) (by rwa [sub_eq_zero.mp h, norm_one] at hp)
  have hp1_add_ne : p + 1 ≠ 0 := fun h ↦
    lt_irrefl (1 : ℝ) (by rwa [eq_neg_of_add_eq_zero_left h, norm_neg, norm_one] at hp)
  have hinv_sub : (1 - 1 / p)⁻¹ = p / (p - 1) := by field_simp [hp_ne, hp1_ne]
  have hinv_add : (1 + 1 / p)⁻¹ = p / (p + 1) := by field_simp [hp_ne, hp1_add_ne]
  have hc1 : (1 - 1 / p) ^ (-3 / 2 : ℂ) = (p / (p - 1)) ^ (3 / 2 : ℂ) := by
    rw [show (-3 / 2 : ℂ) = -(3 / 2 : ℂ) by ring, inv_cpow_of_re_pos hre_sub, hinv_sub]
  have hc2 : (1 - 1 / p) ^ (-1 / 2 : ℂ) = (p / (p - 1)) ^ (1 / 2 : ℂ) := by
    rw [show (-1 / 2 : ℂ) = -(1 / 2 : ℂ) by ring, inv_cpow_of_re_pos hre_sub, hinv_sub]
  have hc3 : (1 + 1 / p) ^ (-1 / 2 : ℂ) = (p / (p + 1)) ^ (1 / 2 : ℂ) := by
    rw [show (-1 / 2 : ℂ) = -(1 / 2 : ℂ) by ring, inv_cpow_of_re_pos hre_add, hinv_add]
  rw [hc1, hc2, hc3,
    show (1 / 2 : ℂ) * (1 / (2 * p) * (p / (p - 1)) ^ (3 / 2 : ℂ) -
        1 / 2 * ((p / (p - 1)) ^ (1 / 2 : ℂ) - (p / (p + 1)) ^ (1 / 2 : ℂ))) =
      1 / 4 * (1 / p * (p / (p - 1)) ^ (3 / 2 : ℂ) +
        (p / (p + 1)) ^ (1 / 2 : ℂ) - (p / (p - 1)) ^ (1 / 2 : ℂ)) by ring] at hlim
  exact hlim.congr_fun fun k ↦ by dsimp [a]; ring

/-- Specialization of `hasSum_floor_centralBinom_p_series_complex` to the domain `2 ≤ ‖p‖`. -/
theorem hasSum_floor_centralBinom_p_series_complex_of_two_le {p : ℂ} (hp : 2 ≤ ‖p‖) :
    HasSum
      (fun k : ℕ ↦ (Nat.centralBinom k : ℂ) * ((k / 2 : ℕ) : ℂ) *
        (2 : ℂ) ^ (-2 * (k : ℤ)) * p ^ (-(k : ℤ)))
      (1 / 4 * (1 / p * (p / (p - 1)) ^ (3 / 2 : ℂ) +
        (p / (p + 1)) ^ (1 / 2 : ℂ) - (p / (p - 1)) ^ (1 / 2 : ℂ))) :=
  hasSum_floor_centralBinom_p_series_complex (one_lt_two.trans_le hp)

/-- Evaluated `tsum` form of the repaired complex floor-weighted central binomial series on
`1 < ‖p‖`. -/
theorem tsum_floor_centralBinom_p_series_complex {p : ℂ} (hp : 1 < ‖p‖) :
    ∑' k : ℕ, (Nat.centralBinom k : ℂ) * ((k / 2 : ℕ) : ℂ) *
        (2 : ℂ) ^ (-2 * (k : ℤ)) * p ^ (-(k : ℤ)) =
      1 / 4 * (1 / p * (p / (p - 1)) ^ (3 / 2 : ℂ) +
        (p / (p + 1)) ^ (1 / 2 : ℂ) - (p / (p - 1)) ^ (1 / 2 : ℂ)) :=
  (hasSum_floor_centralBinom_p_series_complex hp).tsum_eq

/-- Real closed form for the floor-weighted central binomial power series for `1 < p`:
`∑' k, k.centralBinom * ⌊k / 2⌋ * 2 ^ (-2k) * p ^ (-k)` evaluates to the radical expression in
`√(p - 1)`, `√(p + 1)`, and `√p`. -/
theorem hasSum_floor_centralBinom_p_series_real {p : ℝ} (hp : 1 < p) :
    HasSum
      (fun k : ℕ ↦ (Nat.centralBinom k : ℝ) * ((k / 2 : ℕ) : ℝ) *
        (2 : ℝ) ^ (-2 * (k : ℤ)) * p ^ (-(k : ℤ)))
      (1 / 4 * (1 / p * (p / (p - 1)) ^ (3 / 2 : ℝ) +
        (Real.sqrt (p - 1) - Real.sqrt (p + 1)) * Real.sqrt p /
          Real.sqrt ((p - 1) * (p + 1)))) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp
  have hp_add : 0 < p + 1 := by linarith
  have hnorm : 1 < ‖(p : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hp_pos.le]; exact hp
  have hs := Complex.hasSum_re (hasSum_floor_centralBinom_p_series_complex hnorm)
  have hc1 : ((p : ℂ) / ((p : ℂ) - 1)) ^ (3 / 2 : ℂ) = (((p / (p - 1)) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [show ((p : ℂ) / ((p : ℂ) - 1)) = ((p / (p - 1) : ℝ) : ℂ) by push_cast; rfl,
      show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (div_nonneg hp_pos.le hp_sub.le)]
  have hc2 : (((p : ℂ) / ((p : ℂ) + 1)) ^ (1 / 2 : ℂ)) = (((Real.sqrt (p / (p + 1)) : ℝ) : ℂ)) := by
    rw [show ((p : ℂ) / ((p : ℂ) + 1)) = ((p / (p + 1) : ℝ) : ℂ) by push_cast; rfl,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      Real.sqrt_eq_rpow, ← Complex.ofReal_cpow (div_nonneg hp_pos.le hp_add.le)]
  have hc3 : (((p : ℂ) / ((p : ℂ) - 1)) ^ (1 / 2 : ℂ)) = (((Real.sqrt (p / (p - 1)) : ℝ) : ℂ)) := by
    rw [show ((p : ℂ) / ((p : ℂ) - 1)) = ((p / (p - 1) : ℝ) : ℂ) by push_cast; rfl,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      Real.sqrt_eq_rpow, ← Complex.ofReal_cpow (div_nonneg hp_pos.le hp_sub.le)]
  have hrad : Real.sqrt (p / (p + 1)) - Real.sqrt (p / (p - 1)) =
      (Real.sqrt (p - 1) - Real.sqrt (p + 1)) * Real.sqrt p / Real.sqrt ((p - 1) * (p + 1)) := by
    have hs_sub : Real.sqrt (p - 1) ≠ 0 := (Real.sqrt_pos.mpr hp_sub).ne'
    have hs_add : Real.sqrt (p + 1) ≠ 0 := (Real.sqrt_pos.mpr hp_add).ne'
    rw [Real.sqrt_div hp_pos.le, Real.sqrt_div hp_pos.le, Real.sqrt_mul hp_sub.le]
    field_simp [hs_sub, hs_add]
  have hrhs : (1 / 4 * (1 / (p : ℂ) * ((p : ℂ) / ((p : ℂ) - 1)) ^ (3 / 2 : ℂ) +
        ((p : ℂ) / ((p : ℂ) + 1)) ^ (1 / 2 : ℂ) - ((p : ℂ) / ((p : ℂ) - 1)) ^ (1 / 2 : ℂ))).re =
      1 / 4 * (1 / p * (p / (p - 1)) ^ (3 / 2 : ℝ) +
        (Real.sqrt (p - 1) - Real.sqrt (p + 1)) * Real.sqrt p / Real.sqrt ((p - 1) * (p + 1))) := by
    rw [hc1, hc2, hc3, show (1 / 4 : ℂ) * (1 / (p : ℂ) * ((((p / (p - 1)) ^ (3 / 2 : ℝ) : ℝ) : ℂ)) +
          (((Real.sqrt (p / (p + 1)) : ℝ) : ℂ)) - (((Real.sqrt (p / (p - 1)) : ℝ) : ℂ))) =
        (((1 / 4 * (1 / p * (p / (p - 1)) ^ (3 / 2 : ℝ) +
          (Real.sqrt (p / (p + 1)) - Real.sqrt (p / (p - 1)))) : ℝ) : ℂ)) by push_cast; ring,
      Complex.ofReal_re, hrad]
  rw [hrhs] at hs
  refine hs.congr_fun fun k ↦ ?_
  rw [show (Nat.centralBinom k : ℂ) * ((k / 2 : ℕ) : ℂ) * (2 : ℂ) ^ (-2 * (k : ℤ)) *
      (p : ℂ) ^ (-(k : ℤ)) = (((Nat.centralBinom k : ℝ) * ((k / 2 : ℕ) : ℝ) *
        (2 : ℝ) ^ (-2 * (k : ℤ)) * p ^ (-(k : ℤ)) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]

/-- Evaluated `tsum` form of `hasSum_floor_centralBinom_p_series_real` for `1 < p`. -/
theorem tsum_floor_centralBinom_p_series_real {p : ℝ} (hp : 1 < p) :
    ∑' k : ℕ, (Nat.centralBinom k : ℝ) * ((k / 2 : ℕ) : ℝ) *
        (2 : ℝ) ^ (-2 * (k : ℤ)) * p ^ (-(k : ℤ)) =
      1 / 4 * (1 / p * (p / (p - 1)) ^ (3 / 2 : ℝ) +
        (Real.sqrt (p - 1) - Real.sqrt (p + 1)) * Real.sqrt p /
          Real.sqrt ((p - 1) * (p + 1))) :=
  (hasSum_floor_centralBinom_p_series_real hp).tsum_eq

/-- Evaluation at `p = 2` (`HasSum` form):
`∑' k, k.centralBinom * ⌊k / 2⌋ * 2 ^ (-3k) = 1 / (2 * √2 * √3)`. -/
theorem hasSum_floor_centralBinom_eight_pow :
    HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℝ) * ((k / 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-3 * (k : ℤ)))
      (1 / (2 * Real.sqrt 2 * Real.sqrt 3)) := by
  have hs := hasSum_floor_centralBinom_p_series_real (p := 2) one_lt_two
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h2_32 : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add zero_lt_two, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hval : 1 / 4 * (1 / (2 : ℝ) * ((2 : ℝ) / (2 - 1)) ^ (3 / 2 : ℝ) +
        (Real.sqrt (2 - 1) - Real.sqrt (2 + 1)) * Real.sqrt 2 / Real.sqrt ((2 - 1) * (2 + 1))) =
      1 / (2 * Real.sqrt 2 * Real.sqrt 3) := by
    norm_num [h2_32]; field_simp [hs2.ne', hs3.ne']; nlinarith [Real.mul_self_sqrt zero_le_two]
  rw [hval] at hs
  exact hs.congr_fun fun k ↦ by
    rw [mul_assoc _ ((2 : ℝ) ^ (-2 * (k : ℤ))), ← zpow_add₀ two_ne_zero]; congr 2; ring

/-- Evaluation at `p = 2`:
`∑' k, k.centralBinom * ⌊k / 2⌋ * 2 ^ (-3k) = 1 / (2 * √2 * √3)`. -/
theorem tsum_floor_centralBinom_eight_pow :
    ∑' k : ℕ, (Nat.centralBinom k : ℝ) * ((k / 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-3 * (k : ℤ)) =
      1 / (2 * Real.sqrt 2 * Real.sqrt 3) :=
  hasSum_floor_centralBinom_eight_pow.tsum_eq

private lemma neg_two_div_neg_three_cpow_three_halves :
    ((-2 : ℂ) / (-2 - 1 : ℂ)) ^ (3 / 2 : ℂ) = ((2 * Real.sqrt 2 / (3 * Real.sqrt 3) : ℝ) : ℂ) := by
  have h23 : ((2 / 3 : ℝ) ^ (3 / 2 : ℝ)) = 2 * Real.sqrt 2 / (3 * Real.sqrt 3) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add (by positivity), Real.rpow_one,
      ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_two]; ring
  rw [show (-2 : ℂ) / (-2 - 1 : ℂ) = ((2 / 3 : ℝ) : ℂ) by norm_num,
    show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow (by positivity), h23]

private lemma hasSum_p_series_at_neg_two_complex :
    HasSum
      (fun k : ℕ ↦ (Nat.centralBinom k : ℂ) * ((k / 2 : ℕ) : ℂ) *
        (2 : ℂ) ^ (-2 * (k : ℤ)) * (-2 : ℂ) ^ (-(k : ℤ)))
      (((1 / (2 * Real.sqrt 2) - Real.sqrt 2 / (3 * Real.sqrt 3) : ℝ) : ℂ)) := by
  have hs := hasSum_floor_centralBinom_p_series_complex_of_two_le (p := -2) (by norm_num)
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hc2 : ((-2 : ℂ) / (-2 + 1 : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [show (-2 : ℂ) / (-2 + 1 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      Real.sqrt_eq_rpow, ← Complex.ofReal_cpow zero_le_two]
  have hc3 : ((-2 : ℂ) / (-2 - 1 : ℂ)) ^ (1 / 2 : ℂ) = (((Real.sqrt 2 / Real.sqrt 3 : ℝ) : ℂ)) := by
    rw [show (-2 : ℂ) / (-2 - 1 : ℂ) = ((2 / 3 : ℝ) : ℂ) by norm_num,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Real.sqrt_div zero_le_two, Real.sqrt_eq_rpow, ← Complex.ofReal_cpow (by positivity)]
  have hreal_eq : (1 / 4 : ℝ) * ((1 / (-2 : ℝ)) * (2 * Real.sqrt 2 / (3 * Real.sqrt 3)) +
        Real.sqrt 2 - Real.sqrt 2 / Real.sqrt 3) =
      1 / (2 * Real.sqrt 2) - Real.sqrt 2 / (3 * Real.sqrt 3) := by
    field_simp [hs2.ne', hs3.ne']; nlinarith [Real.mul_self_sqrt zero_le_two]
  have hval : (1 / 4 : ℂ) * (1 / (-2 : ℂ) * ((-2 : ℂ) / (-2 - 1 : ℂ)) ^ (3 / 2 : ℂ) +
        ((-2 : ℂ) / (-2 + 1 : ℂ)) ^ (1 / 2 : ℂ) - ((-2 : ℂ) / (-2 - 1 : ℂ)) ^ (1 / 2 : ℂ)) =
      (((1 / (2 * Real.sqrt 2) - Real.sqrt 2 / (3 * Real.sqrt 3) : ℝ) : ℂ)) := by
    rw [neg_two_div_neg_three_cpow_three_halves, hc2, hc3, ← hreal_eq]; push_cast; ring
  rwa [hval] at hs

/-- Evaluation at `p = -2` (`HasSum` form):
`∑' k, k.centralBinom * ⌊k / 2⌋ * (-1) ^ k * 2 ^ (-3k) = 1 / (2 * √2) - √2 / (3 * √3)`. -/
theorem hasSum_floor_centralBinom_alt_eight_pow :
    HasSum
      (fun k : ℕ ↦ (Nat.centralBinom k : ℝ) * ((k / 2 : ℕ) : ℝ) *
        (-1 : ℝ) ^ k * (2 : ℝ) ^ (-3 * (k : ℤ)))
      (1 / (2 * Real.sqrt 2) - Real.sqrt 2 / (3 * Real.sqrt 3)) := by
  have hs := Complex.hasSum_re hasSum_p_series_at_neg_two_complex
  rw [Complex.ofReal_re] at hs
  refine hs.congr_fun fun k ↦ ?_
  have hneg2 : (-2 : ℂ) ^ (-(k : ℤ)) = (-1 : ℂ) ^ k * (2 : ℂ) ^ (-(k : ℤ)) := by
    have hinv1 : ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k :=
      inv_eq_of_mul_eq_one_right (by rw [← mul_pow, neg_one_mul, neg_neg, one_pow])
    rw [show (-2 : ℂ) = (-1 : ℂ) * 2 by ring, mul_zpow, zpow_neg, zpow_natCast, hinv1]
  have h2pow : (2 : ℂ) ^ (-2 * (k : ℤ)) * (2 : ℂ) ^ (-(k : ℤ)) = (2 : ℂ) ^ (-3 * (k : ℤ)) := by
    rw [← zpow_add₀ two_ne_zero]; congr 1; ring
  rw [show (Nat.centralBinom k : ℂ) * ((k / 2 : ℕ) : ℂ) * (2 : ℂ) ^ (-2 * (k : ℤ)) *
        (-2 : ℂ) ^ (-(k : ℤ)) = (((Nat.centralBinom k : ℝ) * ((k / 2 : ℕ) : ℝ) *
          (-1 : ℝ) ^ k * (2 : ℝ) ^ (-3 * (k : ℤ)) : ℝ) : ℂ) by
      rw [hneg2, show (Nat.centralBinom k : ℂ) * ((k / 2 : ℕ) : ℂ) *
          (2 : ℂ) ^ (-2 * (k : ℤ)) * ((-1 : ℂ) ^ k * (2 : ℂ) ^ (-(k : ℤ))) =
        (Nat.centralBinom k : ℂ) * ((k / 2 : ℕ) : ℂ) * (-1 : ℂ) ^ k *
          ((2 : ℂ) ^ (-2 * (k : ℤ)) * (2 : ℂ) ^ (-(k : ℤ))) by ring, h2pow]; push_cast; rfl,
    Complex.ofReal_re]

/-- Evaluation at `p = -2`:
`∑' k, k.centralBinom * ⌊k / 2⌋ * (-1) ^ k * 2 ^ (-3k) = 1 / (2 * √2) - √2 / (3 * √3)`. -/
theorem tsum_floor_centralBinom_alt_eight_pow :
    ∑' k : ℕ, (Nat.centralBinom k : ℝ) * ((k / 2 : ℕ) : ℝ) *
        (-1 : ℝ) ^ k * (2 : ℝ) ^ (-3 * (k : ℤ)) =
      1 / (2 * Real.sqrt 2) - Real.sqrt 2 / (3 * Real.sqrt 3) :=
  hasSum_floor_centralBinom_alt_eight_pow.tsum_eq

private lemma neg_ofReal_cpow_half {r : ℝ} (hr : 0 ≤ r) :
    (-(r : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt r : ℂ) * Complex.I := by
  rw [← Complex.ofReal_neg, Complex.ofReal_cpow_of_nonpos (neg_nonpos.mpr hr),
    ← Complex.ofReal_neg, neg_neg, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow hr, ← Real.sqrt_eq_rpow]
  congr 1
  rw [show (Real.pi : ℂ) * Complex.I * (((1 / 2 : ℝ) : ℂ)) =
      (((Real.pi / 2 : ℝ) : ℂ)) * Complex.I by push_cast; ring, Complex.exp_mul_I]
  norm_cast; simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- Counterexample at `p = (-2 : ℂ)` (`‖p‖ = 2 ≥ 2`) demonstrating the branch-cut sign discrepancy
between the convergent central binomial series and the radical-factored formula under the principal
complex square root. -/
theorem erratum_p_series_neg_two :
    let p : ℂ := -2
    let rhsLiteral : ℂ :=
      1 / 4 * (1 / p * (p / (p - 1)) ^ (3 / 2 : ℂ) +
        ((p - 1) ^ (1 / 2 : ℂ) - (p + 1) ^ (1 / 2 : ℂ)) * p ^ (1 / 2 : ℂ) /
          ((p - 1) * (p + 1)) ^ (1 / 2 : ℂ))
    2 ≤ ‖p‖ ∧
      HasSum (fun k : ℕ ↦ (Nat.centralBinom k : ℂ) * ((k / 2 : ℕ) : ℂ) *
        (2 : ℂ) ^ (-2 * (k : ℤ)) * p ^ (-(k : ℤ)))
        (((1 / (2 * Real.sqrt 2) - Real.sqrt 2 / (3 * Real.sqrt 3) : ℝ) : ℂ)) ∧
      rhsLiteral = (((Real.sqrt 2 / (6 * Real.sqrt 3) - 1 / (2 * Real.sqrt 2) : ℝ) : ℂ)) ∧
      (((1 / (2 * Real.sqrt 2) - Real.sqrt 2 / (3 * Real.sqrt 3) : ℝ) : ℂ)) ≠ rhsLiteral ∧
      (∑' k : ℕ, (Nat.centralBinom k : ℂ) * ((k / 2 : ℕ) : ℂ) *
          (2 : ℂ) ^ (-2 * (k : ℤ)) * p ^ (-(k : ℤ))) ≠ rhsLiteral := by
  intro p rhsLiteral
  have hp_norm : 2 ≤ ‖p‖ := by dsimp [p]; norm_num
  have hs := hasSum_p_series_at_neg_two_complex
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hc_pm1 : (p - 1) ^ (1 / 2 : ℂ) = (Real.sqrt 3 : ℂ) * Complex.I := by
    dsimp [p]; rw [show (-2 - 1 : ℂ) = -((3 : ℝ) : ℂ) by norm_num]
    exact neg_ofReal_cpow_half (by norm_num)
  have hc_pp1 : (p + 1) ^ (1 / 2 : ℂ) = Complex.I := by
    dsimp [p]; rw [show (-2 + 1 : ℂ) = -((1 : ℝ) : ℂ) by norm_num, neg_ofReal_cpow_half zero_le_one]
    simp
  have hc_p : p ^ (1 / 2 : ℂ) = (Real.sqrt 2 : ℂ) * Complex.I := by
    dsimp [p]; rw [show (-2 : ℂ) = -((2 : ℝ) : ℂ) by norm_num]
    exact neg_ofReal_cpow_half zero_le_two
  have hc_prod : ((p - 1) * (p + 1)) ^ (1 / 2 : ℂ) = (Real.sqrt 3 : ℂ) := by
    dsimp [p]; rw [show ((-2 : ℂ) - 1) * ((-2 : ℂ) + 1) = ((3 : ℝ) : ℂ) by norm_num,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      Real.sqrt_eq_rpow, ← Complex.ofReal_cpow (by norm_num)]
  have hreal_lit : (1 / 4 : ℝ) * ((1 / (-2 : ℝ)) * (2 * Real.sqrt 2 / (3 * Real.sqrt 3)) +
        (-(Real.sqrt 3 - 1) * Real.sqrt 2) / Real.sqrt 3) =
      Real.sqrt 2 / (6 * Real.sqrt 3) - 1 / (2 * Real.sqrt 2) := by
    field_simp [hs2.ne', hs3.ne']; nlinarith [Real.mul_self_sqrt zero_le_two]
  have hrhs_eq : rhsLiteral =
      (((Real.sqrt 2 / (6 * Real.sqrt 3) - 1 / (2 * Real.sqrt 2) : ℝ) : ℂ)) := by
    dsimp only [rhsLiteral]
    rw [show (p / (p - 1)) ^ (3 / 2 : ℂ) = (((2 * Real.sqrt 2 / (3 * Real.sqrt 3) : ℝ) : ℂ)) from
        neg_two_div_neg_three_cpow_three_halves, hc_pm1, hc_pp1, hc_p, hc_prod]
    have hnum : ((Real.sqrt 3 : ℂ) * Complex.I - Complex.I) * ((Real.sqrt 2 : ℂ) * Complex.I) =
        -(((((Real.sqrt 3 - 1) * Real.sqrt 2 : ℝ) : ℂ))) := by
      push_cast
      calc ((Real.sqrt 3 : ℂ) * Complex.I - Complex.I) * ((Real.sqrt 2 : ℂ) * Complex.I)
          = ((Real.sqrt 3 : ℂ) - 1) * (Real.sqrt 2 : ℂ) * (Complex.I * Complex.I) := by ring
        _ = -(((Real.sqrt 3 : ℂ) - 1) * (Real.sqrt 2 : ℂ)) := by rw [Complex.I_mul_I]; ring
    rw [hnum, show (1 / p : ℂ) = ((1 / (-2 : ℝ) : ℝ) : ℂ) by dsimp [p]; push_cast; ring,
      ← hreal_lit]; push_cast; ring
  have hne_real : (1 / (2 * Real.sqrt 2) - Real.sqrt 2 / (3 * Real.sqrt 3) : ℝ) ≠
      Real.sqrt 2 / (6 * Real.sqrt 3) - 1 / (2 * Real.sqrt 2) := fun heq ↦ by
    have hlt13 : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hdiff : (1 / (2 * Real.sqrt 2) - Real.sqrt 2 / (3 * Real.sqrt 3)) -
        (Real.sqrt 2 / (6 * Real.sqrt 3) - 1 / (2 * Real.sqrt 2)) =
        (Real.sqrt 3 - 1) / (Real.sqrt 2 * Real.sqrt 3) := by
      field_simp [hs2.ne', hs3.ne']; rw [Real.sq_sqrt zero_le_two]; ring
    linarith [div_pos (sub_pos.mpr hlt13) (mul_pos hs2 hs3)]
  have hne :
      (((1 / (2 * Real.sqrt 2) - Real.sqrt 2 / (3 * Real.sqrt 3) : ℝ) : ℂ)) ≠ rhsLiteral := by
    rw [hrhs_eq]; exact fun h ↦ hne_real (Complex.ofReal_injective h)
  refine ⟨hp_norm, hs, hrhs_eq, hne, ?_⟩
  rw [hs.tsum_eq]; exact hne

end Papers.arxiv_2609_25190

end
