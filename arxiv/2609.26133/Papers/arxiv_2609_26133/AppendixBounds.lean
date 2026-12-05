module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anish Gupta, "A rate for the average
   vacancy of uniformly random matchings in linear hypergraphs", arXiv:2609.26133,
   https://arxiv.org/abs/2609.26133. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Rigorous Elementary Logarithm and Fractional-Power Enclosures for Appendix A

This module provides certified elementary interval enclosures for `Real.log 2`, `Real.log 5`,
`Real.log 10`, `Real.log (10 ^ m)`, `Real.log (Real.log (10 ^ m))` (`m ∈ {3, 4, 6}`),
`(1 + u) ^ (2 / 3)`, `x ^ (-1 / 3)`, `((10 : ℝ) ^ m) ^ (-4 / 3)`, and `√(exp (-x))` used by the
explicit rate bounds in `Papers/arxiv_2609_26133/Appendix.lean` and
`Papers/arxiv_2609_26133/AppendixChecks.lean`.

## Main declarations

- `Papers.arxiv_2609_26133.log_two_enclosure`, `log_ten_pow_enclosure`,
  `log_log_1e3_enclosure`, `log_log_1e4_enclosure`, `log_log_1e6_enclosure`.
- `Papers.arxiv_2609_26133.log_one_add_enclosure`, `log_one_sub_lower_bound`.
- `Papers.arxiv_2609_26133.rpow_two_thirds_one_add_enclosure`,
  `rpow_neg_one_third_enclosure`, `ten_pow_rpow_neg_four_thirds_eq`,
  `ten_rpow_neg_one_third_enclosure`, `hundred_rpow_neg_one_third_enclosure`,
  `sqrt_exp_neg_le_inv_ten_pow_48`.

## Source correspondence

- `main.tex`, Appendix A and
  Appendix B: elementary transcendental enclosures supporting the
  two-sided rational certifications of `B_⋆`, `B_4`, `κ^(4) L`, and `C^(4) / log L`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2609_26133

section TranscendentalEnclosures

private lemma log_ratio_bounds {r : ℝ} (hr : 1 ≤ r) (n : ℕ) :
    2 * (∑ i ∈ Finset.range n, ((r - 1) / (r + 1)) ^ (2 * i + 1) / (2 * i + 1)) ≤
        Real.log r ∧
      Real.log r ≤
        2 * ((∑ i ∈ Finset.range n, ((r - 1) / (r + 1)) ^ (2 * i + 1) / (2 * i + 1)) +
          ((r - 1) / (r + 1)) ^ (2 * n + 1) / (1 - ((r - 1) / (r + 1)) ^ 2)) := by
  let x : ℝ := (r - 1) / (r + 1)
  have hx0 : 0 ≤ x := div_nonneg (by linarith) (by linarith)
  have hx1 : x < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hr_eq : (1 + x) / (1 - x) = r := by
    have h1mx : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.ne'
    have hrp : r + 1 ≠ 0 := by linarith
    dsimp only [x]; field_simp [h1mx, hrp]; ring
  have hlo := Real.sum_range_le_log_div hx0 hx1 n
  have hhi := Real.log_div_le_sum_range_add hx0 hx1 n
  rw [hr_eq] at hlo hhi
  exact ⟨by linarith, by linarith⟩

/-- Certified `10 ^ (-13)` rational enclosure for `Real.log 2`. -/
theorem log_two_enclosure :
    (6931471805599 / 10 ^ 13 : ℝ) ≤ Real.log 2 ∧
      Real.log 2 ≤ (6931471805600 / 10 ^ 13 : ℝ) := by
  have h1 := log_ratio_bounds (r := (3 / 2 : ℝ)) (by norm_num) 10
  have h2 := log_ratio_bounds (r := (4 / 3 : ℝ)) (by norm_num) 8
  have hlog2 : Real.log (2 : ℝ) = Real.log (3 / 2) + Real.log (4 / 3) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  norm_num [Finset.sum_range_succ] at h1 h2
  rw [hlog2]; exact ⟨by linarith, by linarith⟩

private lemma log_five_enclosure :
    (16094379124340 / 10 ^ 13 : ℝ) ≤ Real.log 5 ∧
      Real.log 5 ≤ (16094379124343 / 10 ^ 13 : ℝ) := by
  have h2 := log_two_enclosure
  have h54 := log_ratio_bounds (r := (5 / 4 : ℝ)) (by norm_num) 7
  have hlog5 : Real.log (5 : ℝ) = 2 * Real.log 2 + Real.log (5 / 4) := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [show (5 : ℝ) = 4 * (5 / 4) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      h4, Real.log_pow]
    norm_num
  norm_num [Finset.sum_range_succ] at h54
  rw [hlog5]; exact ⟨by linarith, by linarith⟩

private lemma log_ten_enclosure :
    (23025850929939 / 10 ^ 13 : ℝ) ≤ Real.log 10 ∧
      Real.log 10 ≤ (23025850929943 / 10 ^ 13 : ℝ) := by
  rw [Real.log_ten_eq]
  exact ⟨by linarith [log_two_enclosure.1, log_five_enclosure.1],
    by linarith [log_two_enclosure.2, log_five_enclosure.2]⟩

/-- Certified rational enclosure for `Real.log ((10 : ℝ) ^ m)`. -/
theorem log_ten_pow_enclosure (m : ℕ) :
    (m : ℝ) * (23025850929939 / 10 ^ 13 : ℝ) ≤ Real.log ((10 : ℝ) ^ m) ∧
      Real.log ((10 : ℝ) ^ m) ≤ (m : ℝ) * (23025850929943 / 10 ^ 13 : ℝ) := by
  rw [Real.log_pow]
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  exact ⟨mul_le_mul_of_nonneg_left log_ten_enclosure.1 hm,
    mul_le_mul_of_nonneg_left log_ten_enclosure.2 hm⟩

/-- Elementary two-sided rational bounds `u / (1 + u) ≤ Real.log (1 + u) ≤ u` for `0 ≤ u`. -/
theorem log_one_add_enclosure {u : ℝ} (hu : 0 ≤ u) :
    u / (1 + u) ≤ Real.log (1 + u) ∧ Real.log (1 + u) ≤ u := by
  have hpos : 0 < 1 + u := by linarith
  have hlo := Real.one_sub_inv_le_log_of_pos hpos
  rw [show 1 - (1 + u)⁻¹ = u / (1 + u) by field_simp [hpos.ne']; ring] at hlo
  have hhi : Real.log (1 + u) ≤ u := by linarith [Real.log_le_sub_one_of_pos hpos]
  exact ⟨hlo, hhi⟩

/-- Elementary lower bound `-t / (1 - t) ≤ Real.log (1 - t)` for `t < 1`. -/
theorem log_one_sub_lower_bound {t : ℝ} (ht1 : t < 1) :
    -t / (1 - t) ≤ Real.log (1 - t) := by
  have hpos : 0 < 1 - t := by linarith
  have h := Real.one_sub_inv_le_log_of_pos hpos
  rwa [show 1 - (1 - t)⁻¹ = -t / (1 - t) by field_simp [hpos.ne']; ring] at h

private lemma log_interval_of_pow_two_ge {y lo hi : ℝ} {k : ℕ}
    (hlo : 0 < lo) (hyl : lo ≤ y) (hyh : y ≤ hi) (hk : (2 : ℝ) ^ k ≤ lo) :
    (k : ℝ) * (6931471805599 / 10 ^ 13 : ℝ) +
        2 * (∑ i ∈ Finset.range 4,
          ((lo / 2 ^ k - 1) / (lo / 2 ^ k + 1)) ^ (2 * i + 1) / (2 * i + 1)) ≤ Real.log y ∧
      Real.log y ≤ (k : ℝ) * (6931471805600 / 10 ^ 13 : ℝ) +
        2 * ((∑ i ∈ Finset.range 4,
            ((hi / 2 ^ k - 1) / (hi / 2 ^ k + 1)) ^ (2 * i + 1) / (2 * i + 1)) +
          ((hi / 2 ^ k - 1) / (hi / 2 ^ k + 1)) ^ 9 /
            (1 - ((hi / 2 ^ k - 1) / (hi / 2 ^ k + 1)) ^ 2)) := by
  have hp2_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h1lo : 1 ≤ lo / (2 : ℝ) ^ k := (one_le_div hp2_pos).mpr hk
  have h1hi : 1 ≤ hi / (2 : ℝ) ^ k :=
    h1lo.trans (div_le_div_of_nonneg_right (hyl.trans hyh) hp2_pos.le)
  have hr_lo := (log_ratio_bounds h1lo 4).1
  have hr_hi := (log_ratio_bounds h1hi 4).2
  have hlog2 := log_two_enclosure
  have hy_pos : 0 < y := hlo.trans_le hyl
  have hy_decomp : Real.log y = (k : ℝ) * Real.log 2 + Real.log (y / (2 : ℝ) ^ k) := by
    rw [Real.log_div hy_pos.ne' hp2_pos.ne', Real.log_pow]; ring
  have hly : Real.log (lo / (2 : ℝ) ^ k) ≤ Real.log (y / (2 : ℝ) ^ k) :=
    Real.log_le_log (div_pos hlo hp2_pos) (div_le_div_of_nonneg_right hyl hp2_pos.le)
  have hyh_log : Real.log (y / (2 : ℝ) ^ k) ≤ Real.log (hi / (2 : ℝ) ^ k) :=
    Real.log_le_log (div_pos hy_pos hp2_pos) (div_le_div_of_nonneg_right hyh hp2_pos.le)
  norm_num at hr_hi
  rw [hy_decomp]
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hlog2.1 hk_nn, hr_lo, hly],
    by linarith [mul_le_mul_of_nonneg_left hlog2.2 hk_nn, hr_hi, hyh_log]⟩

private lemma log_interval_of_pow_two_le {y lo hi : ℝ} {k : ℕ}
    (hlo : 0 < lo) (hyl : lo ≤ y) (hyh : y ≤ hi) (hk : hi ≤ (2 : ℝ) ^ k) :
    (k : ℝ) * (6931471805599 / 10 ^ 13 : ℝ) -
        2 * ((∑ i ∈ Finset.range 4,
            ((2 ^ k / lo - 1) / (2 ^ k / lo + 1)) ^ (2 * i + 1) / (2 * i + 1)) +
          ((2 ^ k / lo - 1) / (2 ^ k / lo + 1)) ^ 9 /
            (1 - ((2 ^ k / lo - 1) / (2 ^ k / lo + 1)) ^ 2)) ≤ Real.log y ∧
      Real.log y ≤ (k : ℝ) * (6931471805600 / 10 ^ 13 : ℝ) -
        2 * (∑ i ∈ Finset.range 4,
          ((2 ^ k / hi - 1) / (2 ^ k / hi + 1)) ^ (2 * i + 1) / (2 * i + 1)) := by
  have hp2_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hy_pos : 0 < y := hlo.trans_le hyl
  have hhi_pos : 0 < hi := hy_pos.trans_le hyh
  have h1hi : 1 ≤ (2 : ℝ) ^ k / hi := (one_le_div hhi_pos).mpr hk
  have h1lo : 1 ≤ (2 : ℝ) ^ k / lo :=
    h1hi.trans (div_le_div_of_nonneg_left hp2_pos.le hlo (hyl.trans hyh))
  have hr_lo := (log_ratio_bounds h1lo 4).2
  have hr_hi := (log_ratio_bounds h1hi 4).1
  have hlog2 := log_two_enclosure
  have hy_decomp : Real.log y = (k : ℝ) * Real.log 2 - Real.log ((2 : ℝ) ^ k / y) := by
    rw [Real.log_div hp2_pos.ne' hy_pos.ne', Real.log_pow]; ring
  have hly : Real.log ((2 : ℝ) ^ k / y) ≤ Real.log ((2 : ℝ) ^ k / lo) :=
    Real.log_le_log (div_pos hp2_pos hy_pos) (div_le_div_of_nonneg_left hp2_pos.le hlo hyl)
  have hyh_log : Real.log ((2 : ℝ) ^ k / hi) ≤ Real.log ((2 : ℝ) ^ k / y) :=
    Real.log_le_log (div_pos hp2_pos hhi_pos) (div_le_div_of_nonneg_left hp2_pos.le hy_pos hyh)
  norm_num at hr_lo
  rw [hy_decomp]
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hlog2.1 hk_nn, hr_lo, hly],
    by linarith [mul_le_mul_of_nonneg_left hlog2.2 hk_nn, hr_hi, hyh_log]⟩

/-- Certified `10 ^ (-8)` rational enclosure for `Real.log (Real.log (10 ^ 3))`. -/
theorem log_log_1e3_enclosure :
    (193264473 / 10 ^ 8 : ℝ) ≤ Real.log (Real.log ((10 : ℝ) ^ 3)) ∧
      Real.log (Real.log ((10 : ℝ) ^ 3)) ≤ (193264474 / 10 ^ 8 : ℝ) := by
  have h10 := log_ten_pow_enclosure 3
  have hlog := log_interval_of_pow_two_le (k := 3) (by norm_num) h10.1 h10.2 (by norm_num)
  norm_num [Finset.sum_range_succ] at hlog; exact ⟨by linarith, by linarith⟩

/-- Certified `10 ^ (-8)` rational enclosure for `Real.log (Real.log (10 ^ 4))`. -/
theorem log_log_1e4_enclosure :
    (222032680 / 10 ^ 8 : ℝ) ≤ Real.log (Real.log ((10 : ℝ) ^ 4)) ∧
      Real.log (Real.log ((10 : ℝ) ^ 4)) ≤ (222032681 / 10 ^ 8 : ℝ) := by
  have h10 := log_ten_pow_enclosure 4
  have hlog := log_interval_of_pow_two_ge (k := 3) (by norm_num) h10.1 h10.2 (by norm_num)
  norm_num [Finset.sum_range_succ] at hlog; exact ⟨by linarith, by linarith⟩

/-- Certified `10 ^ (-8)` rational enclosure for `Real.log (Real.log (10 ^ 6))`. -/
theorem log_log_1e6_enclosure :
    (262579191 / 10 ^ 8 : ℝ) ≤ Real.log (Real.log ((10 : ℝ) ^ 6)) ∧
      Real.log (Real.log ((10 : ℝ) ^ 6)) ≤ (262579192 / 10 ^ 8 : ℝ) := by
  have h10 := log_ten_pow_enclosure 6
  have hlog := log_interval_of_pow_two_le (k := 4) (by norm_num) h10.1 h10.2 (by norm_num)
  norm_num [Finset.sum_range_succ] at hlog; exact ⟨by linarith, by linarith⟩

/-- Algebraic two-sided enclosure for `(1 + u) ^ (2 / 3)` on `[0, 1 / 2]`. -/
theorem rpow_two_thirds_one_add_enclosure {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    1 + (2 / 3 : ℝ) * u - u ^ 2 ≤ (1 + u) ^ (2 / 3 : ℝ) ∧
      (1 + u) ^ (2 / 3 : ℝ) ≤ 1 + (2 / 3 : ℝ) * u := by
  have h1u : 0 ≤ 1 + u := by linarith
  rw [show (1 + u) ^ (2 / 3 : ℝ) = ((1 + u) ^ (2 : ℕ)) ^ (1 / 3 : ℝ) by
    rw [← Real.rpow_natCast (1 + u) 2, ← Real.rpow_mul h1u]; norm_num]
  constructor
  · let p : ℝ := 1 + (2 / 3 : ℝ) * u - u ^ 2
    have hp0 : 0 ≤ p := by dsimp only [p]; nlinarith
    have hcube : p ^ 3 ≤ (1 + u) ^ 2 := by
      have hdiff : (1 + u) ^ 2 - p ^ 3 =
          u ^ 2 * (8 / 3 + 100 / 27 * u - 5 / 3 * u ^ 2 - 2 * u ^ 3 + u ^ 4) := by
        dsimp only [p]; ring
      have hrem : 0 ≤ 8 / 3 + 100 / 27 * u - 5 / 3 * u ^ 2 - 2 * u ^ 3 + u ^ 4 := by
        have hsq : u ^ 2 ≤ 1 / 4 := by nlinarith
        have hcu : u ^ 3 ≤ 1 / 8 := by nlinarith
        nlinarith [sq_nonneg (u ^ 2)]
      linarith [mul_nonneg (sq_nonneg u) hrem]
    have hle := Real.rpow_le_rpow (pow_nonneg hp0 3) hcube (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rwa [show (p ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = p by
      rw [← Real.rpow_natCast p 3, ← Real.rpow_mul hp0]; norm_num] at hle
  · let q : ℝ := 1 + (2 / 3 : ℝ) * u
    have hq0 : 0 ≤ q := by positivity
    have hcube : (1 + u) ^ 2 ≤ q ^ 3 := by
      have hdiff : q ^ 3 - (1 + u) ^ 2 = u ^ 2 * (1 / 3 + 8 / 27 * u) := by
        dsimp only [q]; ring
      linarith [show 0 ≤ u ^ 2 * (1 / 3 + 8 / 27 * u) by positivity]
    have hle := Real.rpow_le_rpow (sq_nonneg _) hcube (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rwa [show (q ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = q by
      rw [← Real.rpow_natCast q 3, ← Real.rpow_mul hq0]; norm_num] at hle

/-- Cube-certificate two-sided enclosure `lo ≤ x ^ (-1 / 3) ≤ hi` for `0 < x`. -/
theorem rpow_neg_one_third_enclosure {x lo hi : ℝ} (hx : 0 < x) (hlo : 0 < lo)
    (h1 : lo ^ 3 * x ≤ 1) (h2 : 1 ≤ hi ^ 3 * x) :
    lo ≤ x ^ (-1 / 3 : ℝ) ∧ x ^ (-1 / 3 : ℝ) ≤ hi := by
  have hhi : 0 < hi := by
    by_contra! hle
    have hpow : hi ^ 3 ≤ 0 := by nlinarith [sq_nonneg hi]
    linarith [mul_nonpos_of_nonpos_of_nonneg hpow hx.le]
  rw [show x ^ (-1 / 3 : ℝ) = (x⁻¹) ^ (1 / 3 : ℝ) by
    rw [show (-1 / 3 : ℝ) = -(1 / 3 : ℝ) by ring, Real.rpow_neg hx.le, Real.inv_rpow hx.le]]
  constructor
  · have hinv : lo ^ 3 ≤ x⁻¹ := by rw [inv_eq_one_div, le_div_iff₀ hx]; exact h1
    have hle := Real.rpow_le_rpow (pow_nonneg hlo.le 3) hinv (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rwa [show (lo ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = lo by
      rw [← Real.rpow_natCast lo 3, ← Real.rpow_mul hlo.le]; norm_num] at hle
  · have hinv : x⁻¹ ≤ hi ^ 3 := by rw [inv_eq_one_div, div_le_iff₀ hx]; exact h2
    have hle := Real.rpow_le_rpow (inv_nonneg.mpr hx.le) hinv (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rwa [show (hi ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = hi by
      rw [← Real.rpow_natCast hi 3, ← Real.rpow_mul hhi.le]; norm_num] at hle

/-- Euclidean-division reduction of `((10 : ℝ) ^ m) ^ (-4 / 3)` when `4 * m = 3 * q + r`. -/
theorem ten_pow_rpow_neg_four_thirds_eq {m q r : ℕ} (h : 4 * m = 3 * q + r) :
    ((10 : ℝ) ^ m) ^ (-4 / 3 : ℝ) = ((10 : ℝ) ^ q)⁻¹ * ((10 : ℝ) ^ r) ^ (-1 / 3 : ℝ) := by
  have h10 : (0 : ℝ) < 10 := by norm_num
  rw [← Real.rpow_natCast (10 : ℝ) m, ← Real.rpow_mul h10.le,
    ← Real.rpow_natCast (10 : ℝ) q, ← Real.rpow_neg h10.le,
    ← Real.rpow_natCast (10 : ℝ) r, ← Real.rpow_mul h10.le, ← Real.rpow_add h10]
  congr 1
  have hm : (4 * m : ℝ) = 3 * (q : ℝ) + (r : ℝ) := by exact_mod_cast h
  linarith

/-- Certified `10 ^ (-8)` rational enclosure for `(10 : ℝ) ^ (-1 / 3)`. -/
theorem ten_rpow_neg_one_third_enclosure :
    (46415888 / 10 ^ 8 : ℝ) ≤ (10 : ℝ) ^ (-1 / 3 : ℝ) ∧
      (10 : ℝ) ^ (-1 / 3 : ℝ) ≤ (46415889 / 10 ^ 8 : ℝ) :=
  rpow_neg_one_third_enclosure (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Certified `10 ^ (-8)` rational enclosure for `((10 : ℝ) ^ 2) ^ (-1 / 3)`. -/
theorem hundred_rpow_neg_one_third_enclosure :
    (21544346 / 10 ^ 8 : ℝ) ≤ ((10 : ℝ) ^ 2) ^ (-1 / 3 : ℝ) ∧
      ((10 : ℝ) ^ 2) ^ (-1 / 3 : ℝ) ≤ (21544347 / 10 ^ 8 : ℝ) :=
  rpow_neg_one_third_enclosure (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Tail bound `√(exp (-x)) ≤ 10 ^ (-48)` whenever `320 ≤ x`. -/
theorem sqrt_exp_neg_le_inv_ten_pow_48 {x : ℝ} (hx : 320 ≤ x) :
    Real.sqrt (Real.exp (-x)) ≤ ((10 : ℝ) ^ 48)⁻¹ := by
  have hsq : Real.sqrt (Real.exp (-x)) = Real.exp (-(x / 2)) := by
    have hpow : Real.exp (-(x / 2)) ^ 2 = Real.exp (-x) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [← hpow, Real.sqrt_sq (Real.exp_pos _).le]
  rw [hsq]
  have hexp_le : Real.exp (-(x / 2)) ≤ Real.exp (-((160 : ℕ) : ℝ)) :=
    Real.exp_le_exp.mpr (by norm_num; linarith)
  have hexp_pow : Real.exp (-((160 : ℕ) : ℝ)) = (Real.exp (-1)) ^ 160 := by
    rw [show (-((160 : ℕ) : ℝ)) = ((160 : ℕ) : ℝ) * (-1 : ℝ) by ring, Real.exp_nat_mul]
  have hhalf_pow : (Real.exp (-1)) ^ 160 ≤ (1 / 2 : ℝ) ^ 160 :=
    pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_neg_one_lt_half.le 160
  exact hexp_le.trans (hexp_pow.symm ▸ hhalf_pow.trans (by norm_num))

end TranscendentalEnclosures

end Papers.arxiv_2609_26133
