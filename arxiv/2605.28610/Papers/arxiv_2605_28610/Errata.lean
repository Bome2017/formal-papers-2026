module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Valtancoli, "On the analytic
   continuation of the Riemann zeta function", arXiv:2605.28610,
   https://arxiv.org/abs/2605.28610. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28610.SeriesIdentity

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Formal Counterexamples and Disproofs for Source Discrepancies

This module formalizes counterexamples and disproofs for the two documented mathematical
discrepancies in Paolo Valtancoli, *On the analytic continuation of the Riemann zeta function*
(`arXiv:2605.28610`, `Riemann.tex`), using only standard Lean axioms.

## Main declarations

* `not_summable_integral_step_of_re_le_one`: for every `p ≥ 1` and `s ∈ ℂ` with
  `0 < \mathrm{Re}\, s ≤ 1`, the unsubtracted step-function integral series
  `\sum_{n=1}^\infty \int_1^\infty (x - n)^{p - 1} \Theta(x - n) / x^{s + p} dx` is not summable
  (with explicit witness `not_summable_integral_step_at_half` at `s = 1 / 2`).
* `not_integrableOn_step_term_of_re_le_zero`: for every `p ≥ 1`, `n : ℕ`, and `s ∈ ℂ` with
  `\mathrm{Re}\, s ≤ 0`, even each individual step-function integrand fails to be integrable on
  `(1, \infty)` (with explicit witness `not_integrableOn_step_term_at_neg_half` at `s = -1 / 2`
  for `p ≥ 2`).
* `not_integrableOn_eq33_first_term`: for every `s ∈ ℂ` with `\mathrm{Re}\, s ≤ 1`, the
  unsubtracted power integrand `x ↦ x / x^{s + 1}` fails to be integrable on `(1, \infty)`
  (with explicit witness `not_integrableOn_eq33_first_term_at_half` at `s = 1 / 2`).
* `deriv_riemannZeta_zero_eq55_corrected`: the corrected order-`4` series formula for `\zeta'(0)`,
  including the factor `1 / 12` multiplying the infinite series.
* `deriv_riemannZeta_zero_ne_eq55_literal`: disproof of the literal `\zeta'(0)` formula in which
  the prefactor `1 / 12` is omitted.

## Source correspondence and errata

* Discrepancy 1: in `Riemann.tex`, equations `(2.2)`–`(2.4)`, `(3.1)`, `(4.1)`, `(5.1)`, `(6.1)`,
  `(7.1)`, `(8.1)`, and `(9.1)` state `\mathrm{Re}\, s > -(p - 1)` on the unsubtracted sum of
  step-function integrals, and equation `(3.3)` states `\mathrm{Re}\, s > 0` on the unsubtracted
  integral `\int_1^\infty x / x^{s + 1} dx`. Those expressions converge only for
  `\mathrm{Re}\, s > 1`; analytic continuation to `\mathrm{Re}\, s > -(p - 1)` (`s ≠ 1`) holds
  after subtracting `f_p(x)` and evaluating its integral analytically
  (`riemannZeta_eq_integral_continuation`).
* Discrepancy 2: in `Riemann.tex`, equation `(5.5)` (line 287) omits the factor `1 / 12` in front
  of the infinite series for `\zeta'(0)` obtained by differentiating equation `(5.4)` at `s = 0`.
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2605_28610

open scoped Nat BigOperators
open MeasureTheory Set Complex

/-! ### Discrepancy 1: Divergence of unsubtracted step-function sums and integrals -/

/-- For every `p ≥ 1` and `s ∈ ℂ` with `0 < \mathrm{Re}\, s ≤ 1`, the unsubtracted step-function
integral series `\sum_{n=1}^\infty \int_1^\infty (x - n)^{p - 1} \Theta(x - n) / x^{s + p} dx`
fails to be summable. -/
theorem not_summable_integral_step_of_re_le_one {p : ℕ} (hp : 1 ≤ p) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re ≤ 1) :
    ¬ Summable (fun n : ℕ ↦ ∫ x in Ioi (1 : ℝ),
      (((x - ((n + 1 : ℕ) : ℝ)) ^ (p - 1) *
        heaviside (x - ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) / (x : ℂ) ^ (s + (p : ℂ))) := by
  intro hsum
  have hmul := hsum.mul_left ((ascPochhammer ℂ p).eval s / ((p - 1)! : ℂ))
  have hdir : Summable (fun n : ℕ ↦ (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) := by
    refine hmul.congr fun n ↦ ?_
    have hc1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hc0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [integral_Ioi_one_heaviside_eq p hc1 s, integral_Ioi_sub_pow_div_cpow hp hc0 hs0]
    simp only [Complex.cpow_neg, one_div]
    push_cast
    rfl
  have hnat : Summable (fun n : ℕ ↦ (1 : ℂ) / (n : ℂ) ^ s) :=
    (summable_nat_add_iff 1).mp hdir
  have hgt : 1 < s.re := Complex.summable_one_div_nat_cpow.mp hnat
  exact (not_lt_of_ge hs1) hgt

/-- Explicit divergence witness at `s = 1 / 2`: for every `p ≥ 1`, `0 < \mathrm{Re}(1 / 2)`
yet the unsubtracted order-`p` step-function integral series is not summable. -/
theorem not_summable_integral_step_at_half {p : ℕ} (hp : 1 ≤ p) :
    ¬ Summable (fun n : ℕ ↦ ∫ x in Ioi (1 : ℝ),
      (((x - ((n + 1 : ℕ) : ℝ)) ^ (p - 1) *
        heaviside (x - ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) /
        (x : ℂ) ^ ((1 / 2 : ℂ) + (p : ℂ))) :=
  not_summable_integral_step_of_re_le_one hp (by norm_num) (by norm_num)

/-- For every `p ≥ 1`, `n : ℕ`, and `s ∈ ℂ` with `\mathrm{Re}\, s ≤ 0`, the individual
step-function integrand `x ↦ (x - (n + 1))^{p - 1} \Theta(x - (n + 1)) / x^{s + p}` is not
integrable on `(1, \infty)`. -/
theorem not_integrableOn_step_term_of_re_le_zero {p : ℕ} (hp : 1 ≤ p) (n : ℕ) {s : ℂ}
    (hs : s.re ≤ 0) :
    ¬ IntegrableOn (fun x : ℝ ↦
      (((x - ((n + 1 : ℕ) : ℝ)) ^ (p - 1) *
        heaviside (x - ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) / (x : ℂ) ^ (s + (p : ℂ)))
      (Ioi (1 : ℝ)) := by
  intro hint
  let c : ℝ := ((n + 1 : ℕ) : ℝ)
  have hc1 : (1 : ℝ) ≤ c := by
    dsimp only [c]
    exact_mod_cast Nat.succ_pos n
  have h2c_ge : (1 : ℝ) ≤ 2 * c := by linarith
  have h2c_pos : (0 : ℝ) < 2 * c := by linarith
  have hint_sub : IntegrableOn (fun x : ℝ ↦
      (((x - c) ^ (p - 1) * heaviside (x - c) : ℝ) : ℂ) / (x : ℂ) ^ (s + (p : ℂ)))
      (Ioi (2 * c)) :=
    hint.mono_set (Ioi_subset_Ioi h2c_ge)
  have hpow_int : IntegrableOn (fun x : ℝ ↦ ((1 / 2 : ℝ) ^ (p - 1)) * x ^ (-1 - s.re))
      (Ioi (2 * c)) := by
    refine hint_sub.norm.mono' ?_ ?_
    · have hcont : ContinuousOn (fun x : ℝ ↦ ((1 / 2 : ℝ) ^ (p - 1)) * x ^ (-1 - s.re))
          (Ioi (2 * c)) :=
        continuousOn_const.mul (continuousOn_id.rpow_const fun x hx ↦
          Or.inl (ne_of_gt (lt_trans h2c_pos hx)))
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hxpos : 0 < x := lt_trans h2c_pos hx
      have hhalf_le : x / 2 ≤ x - c := by linarith [Set.mem_Ioi.mp hx]
      have hsub_nn : 0 ≤ x - c := by linarith
      have hhalf_nn : 0 ≤ x / 2 := by linarith
      have hval_nn : 0 ≤ ((1 / 2 : ℝ) ^ (p - 1)) * x ^ (-1 - s.re) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg (le_of_lt hxpos) _)
      rw [Real.norm_eq_abs, abs_of_nonneg hval_nn, norm_div, Complex.norm_real,
        Real.norm_eq_abs, heaviside_of_nonneg hsub_nn, mul_one,
        abs_of_nonneg (pow_nonneg hsub_nn _),
        Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
      have hre : (s + (p : ℂ)).re = s.re + (p : ℝ) := by simp
      rw [hre]
      have hpow_le : (x / 2) ^ (p - 1) ≤ (x - c) ^ (p - 1) :=
        pow_le_pow_left₀ hhalf_nn hhalf_le (p - 1)
      have hp_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub hp, Nat.cast_one]
      have hdiv_eq : ((1 / 2 : ℝ) ^ (p - 1)) * x ^ (-1 - s.re) =
          (x / 2) ^ (p - 1) / x ^ (s.re + (p : ℝ)) := by
        have hx_rpow : x ^ (-1 - s.re) = x ^ (p - 1) / x ^ (s.re + (p : ℝ)) := by
          rw [← Real.rpow_natCast x (p - 1), ← Real.rpow_sub hxpos, hp_cast]
          congr 1
          ring
        rw [hx_rpow, ← mul_div_assoc, ← mul_pow]
        congr 2
        ring
      rw [hdiv_eq]
      exact div_le_div_of_nonneg_right hpow_le (Real.rpow_nonneg (le_of_lt hxpos) _)
  have hbase_int : IntegrableOn (fun x : ℝ ↦ x ^ (-1 - s.re)) (Ioi (2 * c)) := by
    have hmul : IntegrableOn
        (fun x : ℝ ↦ (2 : ℝ) ^ (p - 1) * (((1 / 2 : ℝ) ^ (p - 1)) * x ^ (-1 - s.re)))
        (Ioi (2 * c)) := hpow_int.const_mul ((2 : ℝ) ^ (p - 1))
    refine hmul.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [← mul_assoc, ← mul_pow]
    norm_num
  have hlt : -1 - s.re < -1 := (integrableOn_Ioi_rpow_iff h2c_pos).mp hbase_int
  linarith

/-- Explicit divergence witness at `s = -1 / 2` for `p ≥ 2`: `-(p - 1) < \mathrm{Re}(-1 / 2)`,
yet even the leading step-function integrand fails to be integrable on `(1, \infty)`. -/
theorem not_integrableOn_step_term_at_neg_half {p : ℕ} (hp : 2 ≤ p) :
    -((p - 1 : ℕ) : ℝ) < (-(1 / 2 : ℂ)).re ∧
    ¬ IntegrableOn (fun x : ℝ ↦
      (((x - (1 : ℝ)) ^ (p - 1) * heaviside (x - (1 : ℝ)) : ℝ) : ℂ) /
        (x : ℂ) ^ (-(1 / 2 : ℂ) + (p : ℂ)))
      (Ioi (1 : ℝ)) := by
  refine ⟨?_, ?_⟩
  · have hp_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp
    rw [hp_cast]
    norm_num
    linarith
  · simpa using not_integrableOn_step_term_of_re_le_zero (p := p) (by omega) 0
      (s := -(1 / 2 : ℂ)) (by norm_num)

/-- For every `s ∈ ℂ` with `\mathrm{Re}\, s ≤ 1`, the unsubtracted power integrand
`x ↦ x / x^{s + 1}` fails to be integrable on `(1, \infty)`. -/
theorem not_integrableOn_eq33_first_term {s : ℂ} (hs : s.re ≤ 1) :
    ¬ IntegrableOn (fun x : ℝ ↦ (x : ℂ) / (x : ℂ) ^ (s + 1)) (Ioi (1 : ℝ)) := by
  intro hint
  have hnorm : IntegrableOn (fun x : ℝ ↦ ‖(x : ℂ) / (x : ℂ) ^ (s + 1)‖) (Ioi (1 : ℝ)) :=
    hint.norm
  have hbase_int : IntegrableOn (fun x : ℝ ↦ x ^ (-s.re)) (Ioi (1 : ℝ)) := by
    refine hnorm.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    have hxpos : 0 < x := lt_trans zero_lt_one hx
    dsimp only
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxpos,
      Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
    have hre : (s + 1).re = s.re + 1 := by simp
    rw [hre]
    calc
      x / x ^ (s.re + 1) = x ^ (1 : ℝ) / x ^ (s.re + 1) := by rw [Real.rpow_one]
      _ = x ^ (1 - (s.re + 1)) := (Real.rpow_sub hxpos 1 (s.re + 1)).symm
      _ = x ^ (-s.re) := by congr 1; ring
  have hlt : -s.re < -1 := (integrableOn_Ioi_rpow_iff zero_lt_one).mp hbase_int
  linarith

/-- Explicit divergence witness at `s = 1 / 2`: `0 < \mathrm{Re}(1 / 2)`, yet the unsubtracted
power integrand `x ↦ x / x^{1 / 2 + 1}` is not integrable on `(1, \infty)`. -/
theorem not_integrableOn_eq33_first_term_at_half :
    0 < (1 / 2 : ℂ).re ∧
    ¬ IntegrableOn (fun x : ℝ ↦ (x : ℂ) / (x : ℂ) ^ ((1 / 2 : ℂ) + 1)) (Ioi (1 : ℝ)) :=
  ⟨by norm_num, not_integrableOn_eq33_first_term (by norm_num)⟩

/-! ### Discrepancy 2: Missing factor `1 / 12` in the order-`4` series for `\zeta'(0)` -/

private lemma bernoulli_three_eq_zero : bernoulli 3 = 0 :=
  bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by omega)

private lemma zetaRationalPoly_four (s : ℂ) :
    zetaRationalPoly 4 s = 1 / 2 + s / 12 := by
  rw [zetaRationalPoly_succ (by omega : 1 ≤ 3), zetaRationalPoly_succ (by omega : 1 ≤ 2),
    zetaRationalPoly_succ (by omega : 1 ≤ 1), zetaRationalPoly_one]
  rw [bernoulli_one, bernoulli_two, bernoulli_three_eq_zero]
  simp only [Nat.sub_self, show 2 - 1 = 1 by rfl, ascPochhammer_zero, ascPochhammer_one,
    Polynomial.eval_one, Polynomial.eval_X, Nat.factorial, Rat.cast_zero, zero_div, zero_mul,
    add_zero]
  push_cast
  ring

private lemma deriv_zetaRationalPoly_four_zero :
    deriv (zetaRationalPoly 4) 0 = 1 / 12 := by
  have hfun : zetaRationalPoly 4 = fun s : ℂ ↦ (1 / 2 : ℂ) + s / 12 :=
    funext zetaRationalPoly_four
  rw [hfun]
  have hd : HasDerivAt (fun s : ℂ ↦ (1 / 2 : ℂ) + s / 12) (1 / 12 : ℂ) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℂ)).div_const (12 : ℂ)).const_add (1 / 2 : ℂ)
    simpa using h1
  exact hd.deriv

private lemma zetaSeriesCoeff_four (k : ℕ) :
    zetaSeriesCoeff 4 k = -(((k : ℚ) - 2) * ((k : ℚ) - 3)) / 12 := by
  rw [zetaSeriesCoeff_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_three_eq_zero]
  rw [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_two_right]
  have hdiv2 : (((k + 1) * k / 2 : ℕ) : ℚ) = ((k : ℚ) + 1) * (k : ℚ) / 2 := by
    have heven : 2 ∣ (k + 1) * k := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨(m + m + 1) * m, by ring⟩
      · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
    have hcast : ((2 * ((k + 1) * k / 2) : ℕ) : ℚ) = (((k + 1) * k : ℕ) : ℚ) := by
      exact_mod_cast Nat.mul_div_cancel' heven
    push_cast at hcast
    linarith
  simp only [Nat.add_sub_cancel, mul_zero, add_zero, hdiv2]
  push_cast
  ring

private lemma riemannZeta_nat_sub_one_eq_ofReal_tsum {k : ℕ} (hk : 2 ≤ k) :
    riemannZeta (k : ℂ) - 1 = ((∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ k : ℝ) : ℂ) := by
  have hk_re : 1 < ((k : ℂ)).re := by
    simp only [Complex.natCast_re]
    exact_mod_cast (show 1 < k by omega)
  rw [← tsum_one_div_nat_add_two_cpow hk_re, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [Complex.cpow_natCast]
  push_cast
  rfl

private lemma riemannZeta_nat_sub_one_re_nonneg {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ (riemannZeta (k : ℂ) - 1).re := by
  rw [riemannZeta_nat_sub_one_eq_ofReal_tsum hk, Complex.ofReal_re]
  exact tsum_nonneg fun n ↦ by positivity

private lemma riemannZeta_four_sub_one_re_pos :
    0 < (riemannZeta ((4 : ℕ) : ℂ) - 1).re := by
  rw [riemannZeta_nat_sub_one_eq_ofReal_tsum (by omega : 2 ≤ 4), Complex.ofReal_re]
  have hsum : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 4) := by
    have h0 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 4) :=
      Real.summable_one_div_nat_pow.mpr (by omega)
    exact h0.comp_injective (add_left_injective 2)
  have hle : (1 : ℝ) / ((0 + 2 : ℕ) : ℝ) ^ 4 ≤
      ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 4 :=
    hsum.le_tsum 0 (fun n _ ↦ by positivity)
  have hpos : (0 : ℝ) < (1 : ℝ) / ((0 + 2 : ℕ) : ℝ) ^ 4 := by norm_num
  exact lt_of_lt_of_le hpos hle

/-- Corrected order-`4` series representation for `\zeta'(0)`, restoring the factor `1 / 12`
multiplying the infinite series. -/
theorem deriv_riemannZeta_zero_eq55_corrected :
    deriv riemannZeta 0 =
      -(11 : ℂ) / 12 -
        (1 / 12 : ℂ) *
          ∑' m : ℕ, (((m + 4 : ℕ) : ℂ) - 2) * (((m + 4 : ℕ) : ℂ) - 3) /
            (((m + 4 : ℕ) : ℂ) * (((m + 4 : ℕ) : ℂ) + 1)) *
            (riemannZeta ((m + 4 : ℕ) : ℂ) - 1) := by
  rw [deriv_riemannZeta_zero_series (p := 4) (by omega), deriv_zetaRationalPoly_four_zero]
  have htsum :
      ∑' m : ℕ, ((zetaSeriesCoeff 4 (4 + m) : ℚ) : ℂ) /
          (((4 + m : ℕ) : ℂ) * (((4 + m : ℕ) : ℂ) + 1)) *
          (riemannZeta ((4 + m : ℕ) : ℂ) - 1) =
        (-(1 / 12 : ℂ)) *
          ∑' m : ℕ, (((m + 4 : ℕ) : ℂ) - 2) * (((m + 4 : ℕ) : ℂ) - 3) /
            (((m + 4 : ℕ) : ℂ) * (((m + 4 : ℕ) : ℂ) + 1)) *
            (riemannZeta ((m + 4 : ℕ) : ℂ) - 1) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [Nat.add_comm 4 m, zetaSeriesCoeff_four]
    push_cast
    ring
  rw [htsum]
  ring

/-- Disproof of the literal order-`4` series formula for `\zeta'(0)` with the prefactor `1 / 12`
omitted: since the infinite series has strictly positive real part, dropping the factor `1 / 12`
cannot equal `\zeta'(0)`. -/
theorem deriv_riemannZeta_zero_ne_eq55_literal :
    deriv riemannZeta 0 ≠
      -(11 : ℂ) / 12 -
        ∑' m : ℕ, (((m + 4 : ℕ) : ℂ) - 2) * (((m + 4 : ℕ) : ℂ) - 3) /
          (((m + 4 : ℕ) : ℂ) * (((m + 4 : ℕ) : ℂ) + 1)) *
          (riemannZeta ((m + 4 : ℕ) : ℂ) - 1) := by
  let term : ℕ → ℂ := fun m ↦
    (((m + 4 : ℕ) : ℂ) - 2) * (((m + 4 : ℕ) : ℂ) - 3) /
      (((m + 4 : ℕ) : ℂ) * (((m + 4 : ℕ) : ℂ) + 1)) *
      (riemannZeta ((m + 4 : ℕ) : ℂ) - 1)
  have hsum_term : Summable term := by
    have h0 := (summable_deriv_riemannZeta_zero_series (p := 4) (by omega)).mul_left (-12 : ℂ)
    refine h0.congr fun m ↦ ?_
    dsimp only [term]
    rw [Nat.add_comm 4 m, zetaSeriesCoeff_four]
    push_cast
    ring
  have hcoeff_re : ∀ m : ℕ,
      (term m).re =
        ((((m + 4 : ℕ) : ℝ) - 2) * (((m + 4 : ℕ) : ℝ) - 3) /
          (((m + 4 : ℕ) : ℝ) * (((m + 4 : ℕ) : ℝ) + 1))) *
          (riemannZeta ((m + 4 : ℕ) : ℂ) - 1).re := by
    intro m
    dsimp only [term]
    have hc : (((m + 4 : ℕ) : ℂ) - 2) * (((m + 4 : ℕ) : ℂ) - 3) /
        (((m + 4 : ℕ) : ℂ) * (((m + 4 : ℕ) : ℂ) + 1)) =
        ((((((m + 4 : ℕ) : ℝ) - 2) * (((m + 4 : ℕ) : ℝ) - 3) /
          (((m + 4 : ℕ) : ℝ) * (((m + 4 : ℕ) : ℝ) + 1)) : ℝ) : ℂ)) := by
      push_cast
      rfl
    rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hterm_re_nn : ∀ m : ℕ, 0 ≤ (term m).re := by
    intro m
    rw [hcoeff_re m]
    refine mul_nonneg ?_ (riemannZeta_nat_sub_one_re_nonneg (by omega))
    have hm4 : (4 : ℝ) ≤ ((m + 4 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ m + 4 by omega)
    exact div_nonneg (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg (by linarith) (by linarith))
  have hterm_zero_pos : 0 < (term 0).re := by
    rw [hcoeff_re 0]
    have hcoeff_pos : (0 : ℝ) <
        ((((0 + 4 : ℕ) : ℝ) - 2) * (((0 + 4 : ℕ) : ℝ) - 3) /
          (((0 + 4 : ℕ) : ℝ) * (((0 + 4 : ℕ) : ℝ) + 1))) := by norm_num
    exact mul_pos hcoeff_pos riemannZeta_four_sub_one_re_pos
  have hsum_re : Summable (fun m : ℕ ↦ (term m).re) :=
    (Complex.reCLM.hasSum hsum_term.hasSum).summable
  have hS_re_pos : 0 < (∑' m : ℕ, term m).re := by
    rw [Complex.re_tsum hsum_term]
    exact lt_of_lt_of_le hterm_zero_pos (hsum_re.le_tsum 0 fun m _ ↦ hterm_re_nn m)
  intro heq
  have hcorr := deriv_riemannZeta_zero_eq55_corrected
  have hS_zero : ∑' m : ℕ, term m = 0 := by
    change deriv riemannZeta 0 = -(11 : ℂ) / 12 - ∑' m : ℕ, term m at heq
    change deriv riemannZeta 0 = -(11 : ℂ) / 12 - (1 / 12 : ℂ) * ∑' m : ℕ, term m at hcorr
    have hmul11 : (11 / 12 : ℂ) * ∑' m : ℕ, term m = 0 := by
      linear_combination heq - hcorr
    exact (mul_eq_zero.mp hmul11).resolve_left (by norm_num)
  rw [hS_zero, Complex.zero_re] at hS_re_pos
  exact lt_irrefl 0 hS_re_pos

end Papers.arxiv_2605_28610
