module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shannon Starr, "Asymptotics of the d'Arcais
   Numbers at Small $k$", arXiv:2601.18599, https://arxiv.org/abs/2601.18599. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18599.DivisorConvolution

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-!
# Euler-Product Prime-Power Series and Midpoint-Convexity Zeta Bounds

This module formalizes the six-factor Riemann zeta cross-ratio and asymptotic limit-inferior
constant governing the small-`k` log-concavity ratio of the normalized d'Arcais coefficients,
establishes the real logarithmic Euler-product prime-power series representation of `\ln \zeta(s)`
for `s > 1`, proves the exact prime-power double-series formula for the logarithm of the zeta
cross-ratio, derives the midpoint-convexity upper bound for `\zeta(s)`, and deduces that the
asymptotic limit-inferior constant strictly exceeds `1` for every integer `k \ge 3`.

## Main declarations

* `Papers.arxiv_2601_18599.zetaCrossRatio`: the six-factor Riemann zeta cross-ratio
  `(\zeta(2k + 2)\zeta(2k - 2) / \zeta(2k)^2) \cdot`
  `(\zeta(2k - 1)^2 / (\zeta(2k - 3)\zeta(2k + 1)))`.
* `Papers.arxiv_2601_18599.alphaLiminfConst`: the asymptotic limit-inferior constant
  `(k / (k - 1)) \cdot \mathrm{zetaCrossRatio}(k)`.
* `Papers.arxiv_2601_18599.log_realZeta_eq_tsum_primes`: double prime-power series expansion
  `\ln \zeta(s) = \sum_p \sum_{r=1}^\infty p^{-sr} / r` for real `s > 1`.
* `Papers.arxiv_2601_18599.log_zetaCrossRatio_eq_neg_tsum`: exact negative double-series
  representation of `\ln(\mathrm{zetaCrossRatio}(k))` for `k \ge 3`.
* `Papers.arxiv_2601_18599.zetaCrossRatio_lt_one`: strict upper bound
  `\mathrm{zetaCrossRatio}(k) < 1` for `k \ge 3`.
* `Papers.arxiv_2601_18599.neg_log_realZeta_lt_log_zetaCrossRatio`: repaired logarithmic lower
  bound `-\ln \zeta(2k - 3) < \ln(\mathrm{zetaCrossRatio}(k))` for `k \ge 3`.
* `Papers.arxiv_2601_18599.inv_realZeta_lt_zetaCrossRatio`: reciprocal zeta lower bound
  `\zeta(2k - 3)^{-1} < \mathrm{zetaCrossRatio}(k)` for `k \ge 3`.
* `Papers.arxiv_2601_18599.neg_tsum_primes_three_ne_neg_log_realZeta_nine` and
  `Papers.arxiv_2601_18599.log_zetaCrossRatio_three_lt_neg_log_realZeta_nine`: explicit `k = 3`
  counterexamples to the `-\ln \zeta(2k + 3)` sign typo in the displayed equation of Appendix C.
* `Papers.arxiv_2601_18599.realZeta_le_one_add_rpow_three_halves`: midpoint-convexity upper bound
  `\zeta(s) \le 1 + (3 / 2)^{1 - s} / (s - 1)` for `s > 1`.
* `Papers.arxiv_2601_18599.realZeta_two_mul_sub_three_le`: specialized upper bound on
  `\zeta(2k - 3)` for `k \ge 3`.
* `Papers.arxiv_2601_18599.div_lt_zetaCrossRatio`: rational lower bound
  `(2k - 4) / (2k - 3) < \mathrm{zetaCrossRatio}(k)` for `k \ge 3`.
* `Papers.arxiv_2601_18599.rat_lower_bound_lt_alphaLiminfConst` and
  `Papers.arxiv_2601_18599.one_lt_alphaLiminfConst`: strict rational lower bound and main strict
  inequality `1 < \mathrm{alphaLiminfConst}(k)` for `k \ge 3`.

## Source correspondence

* `dArcaisSmall.tex`, Section 1, lines 384–391:
  positivity and strict inequality `\mathrm{alphaLiminfConst}(k) > 1` for `k \ge 3`.
* `dArcaisSmall.tex`, Appendix C, lines 826–855: prime-power logarithmic series for the zeta
  cross-ratio, lower bound via
  `\zeta(2k - 3)`, midpoint-convexity integral bound, and rational lower bound exceeding `1`.

## Formalization Notes

* In `dArcaisSmall.tex`, Appendix C, p. 9, lines 836–838
  (`arXiv:2601.18599`), the displayed lower bound writes
  `-\sum_p \sum_{r=1}^\infty p^{-(2k-3)r} / r = -\ln(\zeta(2k + 3))` with `2k + 3` in place of
  `2k - 3` in the argument of `\zeta`, whereas line 842 immediately bounds `\zeta(2k - 3)` and uses
  `\zeta(2k - 3)^{-1}` on line 846. At `k = 3`, both the displayed equality with `-\ln(\zeta(9))`
  and the composite inequality `\ln(\mathrm{zetaCrossRatio}(3)) \ge -\ln(\zeta(9))` fail
  (`neg_tsum_primes_three_ne_neg_log_realZeta_nine` and
  `log_zetaCrossRatio_three_lt_neg_log_realZeta_nine`). Replacing `\zeta(2k + 3)` with the intended
  `\zeta(2k - 3)` yields the sharp strict lower bound proved in
  `tsum_primes_rpow_two_mul_sub_three` and `neg_log_realZeta_lt_log_zetaCrossRatio`, from which all
  subsequent inequalities in Appendix C follow unchanged.
-/

public section

open Filter Set
open scoped Topology Real

namespace Papers.arxiv_2601_18599

/-! ### Zeta cross-ratio and asymptotic limit-inferior constant -/

/-- The six-factor Riemann zeta cross-ratio
`(ζ(2k + 2) ζ(2k - 2) / ζ(2k)^2) * (ζ(2k - 1)^2 / (ζ(2k - 3) ζ(2k + 1)))`
appearing in the asymptotic log-concavity ratio of the normalized d'Arcais numbers for `k ≥ 3`. -/
noncomputable def zetaCrossRatio (k : ℕ) : ℝ :=
  (realZeta (2 * (k : ℝ) + 2) * realZeta (2 * (k : ℝ) - 2) / (realZeta (2 * (k : ℝ))) ^ 2) *
    ((realZeta (2 * (k : ℝ) - 1)) ^ 2 /
      (realZeta (2 * (k : ℝ) - 3) * realZeta (2 * (k : ℝ) + 1)))

theorem zetaCrossRatio_def (k : ℕ) :
    zetaCrossRatio k =
      (realZeta (2 * (k : ℝ) + 2) * realZeta (2 * (k : ℝ) - 2) / (realZeta (2 * (k : ℝ))) ^ 2) *
        ((realZeta (2 * (k : ℝ) - 1)) ^ 2 /
          (realZeta (2 * (k : ℝ) - 3) * realZeta (2 * (k : ℝ) + 1))) := by rfl

/-- The asymptotic limit-inferior constant `(k / (k - 1)) * zetaCrossRatio k` for the consecutive
ratio `α(n, k)^2 / (α(n, k - 1) α(n, k + 1))` when `k ≥ 3`. -/
noncomputable def alphaLiminfConst (k : ℕ) : ℝ :=
  ((k : ℝ) / ((k : ℝ) - 1)) * zetaCrossRatio k

theorem alphaLiminfConst_def (k : ℕ) :
    alphaLiminfConst k = ((k : ℝ) / ((k : ℝ) - 1)) * zetaCrossRatio k := by rfl

private lemma three_le_cast {k : ℕ} (hk : 3 ≤ k) : (3 : ℝ) ≤ (k : ℝ) := by
  exact_mod_cast hk

/-- Positivity `0 < zetaCrossRatio k` for `3 ≤ k`. -/
theorem zetaCrossRatio_pos {k : ℕ} (hk : 3 ≤ k) : 0 < zetaCrossRatio k := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := three_le_cast hk
  have hz_add2 : 0 < realZeta (2 * (k : ℝ) + 2) := realZeta_pos (by linarith)
  have hz_sub2 : 0 < realZeta (2 * (k : ℝ) - 2) := realZeta_pos (by linarith)
  have hz_zero : 0 < realZeta (2 * (k : ℝ)) := realZeta_pos (by linarith)
  have hz_sub1 : 0 < realZeta (2 * (k : ℝ) - 1) := realZeta_pos (by linarith)
  have hz_sub3 : 0 < realZeta (2 * (k : ℝ) - 3) := realZeta_pos (by linarith)
  have hz_add1 : 0 < realZeta (2 * (k : ℝ) + 1) := realZeta_pos (by linarith)
  rw [zetaCrossRatio_def]
  positivity

theorem zetaCrossRatio_ne_zero {k : ℕ} (hk : 3 ≤ k) : zetaCrossRatio k ≠ 0 :=
  (zetaCrossRatio_pos hk).ne'

/-- Positivity `0 < alphaLiminfConst k` for `3 ≤ k`. -/
theorem alphaLiminfConst_pos {k : ℕ} (hk : 3 ≤ k) : 0 < alphaLiminfConst k := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := three_le_cast hk
  have hk_div : 0 < (k : ℝ) / ((k : ℝ) - 1) := div_pos (by linarith) (by linarith)
  exact mul_pos hk_div (zetaCrossRatio_pos hk)

theorem alphaLiminfConst_ne_zero {k : ℕ} (hk : 3 ≤ k) : alphaLiminfConst k ≠ 0 :=
  (alphaLiminfConst_pos hk).ne'

/-- Strict antitonicity of `realZeta` on `(1, ∞)`. -/
theorem strictAntiOn_realZeta : StrictAntiOn realZeta (Ioi (1 : ℝ)) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  rw [mem_Ioi] at hs₁ hs₂
  rw [realZeta_eq_tsum hs₁, realZeta_eq_tsum hs₂]
  refine Summable.tsum_lt_tsum (i := (2 : ℕ+)) ?_ ?_
    (hasSum_realZeta hs₂).summable (hasSum_realZeta hs₁).summable
  · intro n
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast n.pos) (by linarith)
  · exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < ((2 : ℕ+) : ℕ)) (by linarith)

/-- Antitonicity of `realZeta` on `(1, ∞)`. -/
theorem antitoneOn_realZeta : AntitoneOn realZeta (Ioi (1 : ℝ)) :=
  strictAntiOn_realZeta.antitoneOn

/-! ### Logarithmic Euler-product and prime-power double series -/

private lemma prime_rpow_neg_pos (p : Nat.Primes) (s : ℝ) :
    0 < ((p : ℕ) : ℝ) ^ (-s) := by
  have hp : (0 : ℝ) < (p : ℕ) := Nat.cast_pos.mpr p.prop.pos
  exact Real.rpow_pos_of_pos hp (-s)

private lemma prime_rpow_neg_lt_one (p : Nat.Primes) {s : ℝ} (hs : 0 < s) :
    ((p : ℕ) : ℝ) ^ (-s) < 1 := by
  have hp1 : (1 : ℝ) < (p : ℕ) := Nat.one_lt_cast.mpr p.prop.one_lt
  simpa using Real.rpow_lt_rpow_of_exponent_lt hp1 (neg_lt_zero.mpr hs)

private lemma prime_rpow_neg_le_half (p : Nat.Primes) {s : ℝ} (hs : 1 < s) :
    ((p : ℕ) : ℝ) ^ (-s) ≤ 1 / 2 := by
  have hp2 : (2 : ℝ) ≤ (p : ℕ) := Nat.cast_le.mpr p.prop.two_le
  calc ((p : ℕ) : ℝ) ^ (-s)
      ≤ ((p : ℕ) : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ ≤ (2 : ℝ) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), Real.rpow_one,
          Real.rpow_one]
        exact inv_anti₀ (by norm_num) hp2
    _ = 1 / 2 := by norm_num

/-- Power-series expansion `-log(1 - x) = ∑' r : ℕ+, x^r / r` for `|x| < 1`. -/
theorem hasSum_pnat_pow_div_log_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    HasSum (fun r : ℕ+ ↦ x ^ (r : ℕ) / ((r : ℕ) : ℝ)) (-Real.log (1 - x)) := by
  refine (Equiv.pnatEquivNat.hasSum_iff.mpr (Real.hasSum_pow_div_log_of_abs_lt_one hx)).congr_fun
    fun r ↦ ?_
  simp only [Function.comp_apply, Equiv.pnatEquivNat_apply]
  have hr : r.natPred + 1 = (r : ℕ) := Nat.sub_add_cancel r.pos
  have hrc : (r.natPred : ℝ) + 1 = ((r : ℕ) : ℝ) := by exact_mod_cast hr
  rw [hr, hrc]

/-- Identity `-log(1 - x) = ∑' r : ℕ+, x^r / r` for `|x| < 1`. -/
theorem neg_log_one_sub_eq_tsum_pnat {x : ℝ} (hx : |x| < 1) :
    -Real.log (1 - x) = ∑' r : ℕ+, x ^ (r : ℕ) / ((r : ℕ) : ℝ) :=
  (hasSum_pnat_pow_div_log_of_abs_lt_one hx).tsum_eq.symm

/-- For each prime `p` and real `s > 0`, the inner prime-power series sums to
`-log(1 - p^{-s})`. -/
theorem hasSum_pnat_prime_rpow_div (p : Nat.Primes) {s : ℝ} (hs : 0 < s) :
    HasSum (fun r : ℕ+ ↦ ((p : ℕ) : ℝ) ^ (-s * ((r : ℕ) : ℝ)) / ((r : ℕ) : ℝ))
      (-Real.log (1 - ((p : ℕ) : ℝ) ^ (-s))) := by
  have hx0 : 0 < ((p : ℕ) : ℝ) ^ (-s) := prime_rpow_neg_pos p s
  have hx1 : ((p : ℕ) : ℝ) ^ (-s) < 1 := prime_rpow_neg_lt_one p hs
  have habs : |((p : ℕ) : ℝ) ^ (-s)| < 1 := by rwa [abs_of_pos hx0]
  refine (hasSum_pnat_pow_div_log_of_abs_lt_one habs).congr_fun fun r ↦ ?_
  have hp0 : (0 : ℝ) ≤ (p : ℕ) := Nat.cast_nonneg (p : ℕ)
  rw [← Real.rpow_natCast (((p : ℕ) : ℝ) ^ (-s)) (r : ℕ), ← Real.rpow_mul hp0]

private lemma neg_log_one_sub_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 1 / 2) :
    -Real.log (1 - x) ≤ 2 * x := by
  have hpos : 0 < 1 - x := by linarith
  have hinv_pos : 0 < (1 - x)⁻¹ := inv_pos.mpr hpos
  have hlog : Real.log ((1 - x)⁻¹) ≤ (1 - x)⁻¹ - 1 := Real.log_le_sub_one_of_pos hinv_pos
  rw [Real.log_inv] at hlog
  have hfrac : (1 - x)⁻¹ - 1 ≤ 2 * x := by
    rw [inv_eq_one_div, div_sub_one hpos.ne']
    rw [div_le_iff₀ hpos]
    nlinarith
  exact hlog.trans hfrac

/-- Summability over `p : Nat.Primes` of `-log(1 - p^{-s})` for `1 < s`. -/
theorem summable_primes_neg_log_one_sub_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun p : Nat.Primes ↦ -Real.log (1 - ((p : ℕ) : ℝ) ^ (-s))) := by
  have hnat : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-s)) := by
    refine (Real.summable_nat_rpow_inv.mpr hs).congr fun n ↦ ?_
    rw [Real.rpow_neg (Nat.cast_nonneg n)]
  have hprimes_rpow : Summable (fun p : Nat.Primes ↦ 2 * ((p : ℕ) : ℝ) ^ (-s)) :=
    (hnat.comp_injective Nat.Primes.coe_nat_injective).mul_left 2
  refine Summable.of_nonneg_of_le ?_ ?_ hprimes_rpow
  · intro p
    have hx1 : ((p : ℕ) : ℝ) ^ (-s) < 1 := prime_rpow_neg_lt_one p (by linarith)
    have hx0 : 0 ≤ ((p : ℕ) : ℝ) ^ (-s) := (prime_rpow_neg_pos p s).le
    have hlog_nonpos : Real.log (1 - ((p : ℕ) : ℝ) ^ (-s)) ≤ 0 :=
      Real.log_nonpos (by linarith) (by linarith)
    linarith
  · intro p
    exact neg_log_one_sub_le_two_mul (prime_rpow_neg_pos p s).le (prime_rpow_neg_le_half p hs)

/-- Real logarithmic Euler-product formula for `ζ(s)` when `1 < s`:
`log(ζ(s)) = ∑' p : Nat.Primes, (-log(1 - p^{-s}))`. -/
theorem log_realZeta_eq_tsum_euler {s : ℝ} (hs : 1 < s) :
    Real.log (realZeta s) = ∑' p : Nat.Primes, (-Real.log (1 - ((p : ℕ) : ℝ) ^ (-s))) := by
  have hs_re : 1 < ((s : ℂ)).re := by simpa using hs
  have hexp := riemannZeta_eulerProduct_exp_log (s := (s : ℂ)) hs_re
  rw [← ofReal_realZeta hs] at hexp
  have hterm : ∀ p : Nat.Primes,
      -Complex.log (1 - ((p : ℕ) : ℂ) ^ (-(s : ℂ))) =
        (((-Real.log (1 - ((p : ℕ) : ℝ) ^ (-s))) : ℝ) : ℂ) := by
    intro p
    have hp0 : (0 : ℝ) ≤ (p : ℕ) := Nat.cast_nonneg (p : ℕ)
    have hx1 : ((p : ℕ) : ℝ) ^ (-s) < 1 := prime_rpow_neg_lt_one p (by linarith)
    have h1x : 0 ≤ 1 - ((p : ℕ) : ℝ) ^ (-s) := by linarith
    have hcpow : ((p : ℕ) : ℂ) ^ (-(s : ℂ)) = ((((p : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hp0, Complex.ofReal_natCast, Complex.ofReal_neg]
    rw [hcpow, show (1 : ℂ) - ((((p : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ) =
        ((1 - ((p : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log h1x, Complex.ofReal_neg]
  simp_rw [hterm] at hexp
  rw [← Complex.ofReal_tsum, ← Complex.ofReal_exp] at hexp
  have hexp_real :
      Real.exp (∑' p : Nat.Primes, (-Real.log (1 - ((p : ℕ) : ℝ) ^ (-s)))) = realZeta s :=
    Complex.ofReal_injective hexp
  rw [← hexp_real, Real.log_exp]

/-- Prime-power double series representation of `log(ζ(s))` for `1 < s`:
`log(ζ(s)) = ∑' p : Nat.Primes, ∑' r : ℕ+, p^{-s r} / r`. -/
theorem log_realZeta_eq_tsum_primes {s : ℝ} (hs : 1 < s) :
    Real.log (realZeta s) =
      ∑' p : Nat.Primes, ∑' r : ℕ+,
        ((p : ℕ) : ℝ) ^ (-s * ((r : ℕ) : ℝ)) / ((r : ℕ) : ℝ) := by
  rw [log_realZeta_eq_tsum_euler hs]
  refine tsum_congr fun p ↦ ?_
  exact (hasSum_pnat_prime_rpow_div p (by linarith)).tsum_eq.symm

/-! ### Exact prime-power series for `log(zetaCrossRatio k)` -/

/-- Logarithmic decomposition of `zetaCrossRatio k` into a linear combination of six `log(ζ(·))`
values for `3 ≤ k`. -/
theorem log_zetaCrossRatio_eq {k : ℕ} (hk : 3 ≤ k) :
    Real.log (zetaCrossRatio k) =
      Real.log (realZeta (2 * (k : ℝ) + 2)) + Real.log (realZeta (2 * (k : ℝ) - 2)) -
        2 * Real.log (realZeta (2 * (k : ℝ))) + 2 * Real.log (realZeta (2 * (k : ℝ) - 1)) -
        Real.log (realZeta (2 * (k : ℝ) - 3)) - Real.log (realZeta (2 * (k : ℝ) + 1)) := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := three_le_cast hk
  have hz_add2 : 0 < realZeta (2 * (k : ℝ) + 2) := realZeta_pos (by linarith)
  have hz_sub2 : 0 < realZeta (2 * (k : ℝ) - 2) := realZeta_pos (by linarith)
  have hz_zero : 0 < realZeta (2 * (k : ℝ)) := realZeta_pos (by linarith)
  have hz_sub1 : 0 < realZeta (2 * (k : ℝ) - 1) := realZeta_pos (by linarith)
  have hz_sub3 : 0 < realZeta (2 * (k : ℝ) - 3) := realZeta_pos (by linarith)
  have hz_add1 : 0 < realZeta (2 * (k : ℝ) + 1) := realZeta_pos (by linarith)
  rw [zetaCrossRatio_def,
    Real.log_mul (div_pos (mul_pos hz_add2 hz_sub2) (sq_pos_of_pos hz_zero)).ne'
      (div_pos (sq_pos_of_pos hz_sub1) (mul_pos hz_sub3 hz_add1)).ne',
    Real.log_div (mul_pos hz_add2 hz_sub2).ne' (sq_pos_of_pos hz_zero).ne',
    Real.log_div (sq_pos_of_pos hz_sub1).ne' (mul_pos hz_sub3 hz_add1).ne',
    Real.log_mul hz_add2.ne' hz_sub2.ne',
    Real.log_mul hz_sub3.ne' hz_add1.ne',
    Real.log_pow, Real.log_pow]
  ring

private noncomputable def crossRatioSeriesTerm (k : ℕ) (p : Nat.Primes) (r : ℕ+) : ℝ :=
  ((p : ℕ) : ℝ) ^ (-(2 * (k : ℝ) * ((r : ℕ) : ℝ))) / ((r : ℕ) : ℝ) *
    (((p : ℕ) : ℝ) ^ (r : ℕ) - 1) *
    (((p : ℕ) : ℝ) ^ (r : ℕ) - (((p : ℕ) : ℝ) ^ (r : ℕ))⁻¹) ^ 2

private lemma crossRatioSeriesTerm_pos (k : ℕ) (p : Nat.Primes) (r : ℕ+) :
    0 < crossRatioSeriesTerm k p r := by
  dsimp only [crossRatioSeriesTerm]
  have hp1 : (1 : ℝ) < (p : ℕ) := Nat.one_lt_cast.mpr p.prop.one_lt
  have hp_pos : (0 : ℝ) < (p : ℕ) := by linarith
  have hr_pos : (0 : ℝ) < (r : ℕ) := Nat.cast_pos.mpr r.pos
  have hu1 : (1 : ℝ) < ((p : ℕ) : ℝ) ^ (r : ℕ) := one_lt_pow₀ hp1 r.pos.ne'
  have hu_pos : (0 : ℝ) < ((p : ℕ) : ℝ) ^ (r : ℕ) := by linarith
  have hinv_lt1 : (((p : ℕ) : ℝ) ^ (r : ℕ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hu1
  have hw_pos : 0 < ((p : ℕ) : ℝ) ^ (-(2 * (k : ℝ) * ((r : ℕ) : ℝ))) / ((r : ℕ) : ℝ) :=
    div_pos (Real.rpow_pos_of_pos hp_pos _) hr_pos
  have hsub1 : 0 < ((p : ℕ) : ℝ) ^ (r : ℕ) - 1 := by linarith
  have hsub2 : 0 < ((p : ℕ) : ℝ) ^ (r : ℕ) - (((p : ℕ) : ℝ) ^ (r : ℕ))⁻¹ := by linarith
  exact mul_pos (mul_pos hw_pos hsub1) (sq_pos_of_pos hsub2)

private lemma six_rpow_combination_eq (k : ℕ) (p : Nat.Primes) (r : ℕ+) :
    ((p : ℕ) : ℝ) ^ (-(2 * (k : ℝ) + 2) * ((r : ℕ) : ℝ)) / ((r : ℕ) : ℝ) +
      ((p : ℕ) : ℝ) ^ (-(2 * (k : ℝ) - 2) * ((r : ℕ) : ℝ)) / ((r : ℕ) : ℝ) -
      2 * (((p : ℕ) : ℝ) ^ (-(2 * (k : ℝ)) * ((r : ℕ) : ℝ)) / ((r : ℕ) : ℝ)) +
      2 * (((p : ℕ) : ℝ) ^ (-(2 * (k : ℝ) - 1) * ((r : ℕ) : ℝ)) / ((r : ℕ) : ℝ)) -
      ((p : ℕ) : ℝ) ^ (-(2 * (k : ℝ) - 3) * ((r : ℕ) : ℝ)) / ((r : ℕ) : ℝ) -
      ((p : ℕ) : ℝ) ^ (-(2 * (k : ℝ) + 1) * ((r : ℕ) : ℝ)) / ((r : ℕ) : ℝ) =
      -crossRatioSeriesTerm k p r := by
  let P : ℝ := ((p : ℕ) : ℝ)
  have hP_pos : 0 < P := Nat.cast_pos.mpr p.prop.pos
  let R : ℝ := ((r : ℕ) : ℝ)
  let u : ℝ := P ^ (r : ℕ)
  have hu_eq : u = P ^ R := (Real.rpow_natCast P (r : ℕ)).symm
  have hu_pos : 0 < u := pow_pos hP_pos (r : ℕ)
  let A : ℝ := P ^ (-(2 * (k : ℝ) * R))
  have hu2 : P ^ (2 * R) = u ^ 2 := by
    rw [show 2 * R = R * (2 : ℕ) by push_cast; ring, Real.rpow_mul hP_pos.le,
      Real.rpow_natCast, ← hu_eq]
  have hu3 : P ^ (3 * R) = u ^ 3 := by
    rw [show 3 * R = R * (3 : ℕ) by push_cast; ring, Real.rpow_mul hP_pos.le,
      Real.rpow_natCast, ← hu_eq]
  have he1 : P ^ (-(2 * (k : ℝ) + 2) * R) = A * (u ^ 2)⁻¹ := by
    rw [show -(2 * (k : ℝ) + 2) * R = -(2 * (k : ℝ) * R) + -(2 * R) by ring,
      Real.rpow_add hP_pos, show P ^ (-(2 * R)) = (u ^ 2)⁻¹ by rw [Real.rpow_neg hP_pos.le, hu2]]
  have he2 : P ^ (-(2 * (k : ℝ) - 2) * R) = A * u ^ 2 := by
    rw [show -(2 * (k : ℝ) - 2) * R = -(2 * (k : ℝ) * R) + 2 * R by ring,
      Real.rpow_add hP_pos, hu2]
  have he3 : P ^ (-(2 * (k : ℝ)) * R) = A := by
    congr 1; ring
  have he4 : P ^ (-(2 * (k : ℝ) - 1) * R) = A * u := by
    rw [show -(2 * (k : ℝ) - 1) * R = -(2 * (k : ℝ) * R) + R by ring,
      Real.rpow_add hP_pos, ← hu_eq]
  have he5 : P ^ (-(2 * (k : ℝ) - 3) * R) = A * u ^ 3 := by
    rw [show -(2 * (k : ℝ) - 3) * R = -(2 * (k : ℝ) * R) + 3 * R by ring,
      Real.rpow_add hP_pos, hu3]
  have he6 : P ^ (-(2 * (k : ℝ) + 1) * R) = A * u⁻¹ := by
    rw [show -(2 * (k : ℝ) + 1) * R = -(2 * (k : ℝ) * R) + -R by ring,
      Real.rpow_add hP_pos, show P ^ (-R) = u⁻¹ by rw [Real.rpow_neg hP_pos.le, ← hu_eq]]
  change P ^ (-(2 * (k : ℝ) + 2) * R) / R + P ^ (-(2 * (k : ℝ) - 2) * R) / R -
      2 * (P ^ (-(2 * (k : ℝ)) * R) / R) + 2 * (P ^ (-(2 * (k : ℝ) - 1) * R) / R) -
      P ^ (-(2 * (k : ℝ) - 3) * R) / R - P ^ (-(2 * (k : ℝ) + 1) * R) / R =
      -(A / R * (u - 1) * (u - u⁻¹) ^ 2)
  rw [he1, he2, he3, he4, he5, he6]
  have hR_ne : R ≠ 0 := (Nat.cast_pos.mpr r.pos).ne'
  have hu_ne : u ≠ 0 := hu_pos.ne'
  field_simp [hR_ne, hu_ne]
  ring

/-- Exact prime-power double series identity for `log(zetaCrossRatio k)` when `3 ≤ k`:
`log(zetaCrossRatio k) = -∑' p, ∑' r, (p^{-2kr} / r) (p^r - 1) (p^r - p^{-r})^2`. -/
theorem log_zetaCrossRatio_eq_neg_tsum {k : ℕ} (hk : 3 ≤ k) :
    Real.log (zetaCrossRatio k) =
      -∑' p : Nat.Primes, ∑' r : ℕ+,
        ((p : ℕ) : ℝ) ^ (-(2 * (k : ℝ) * ((r : ℕ) : ℝ))) / ((r : ℕ) : ℝ) *
          (((p : ℕ) : ℝ) ^ (r : ℕ) - 1) *
          (((p : ℕ) : ℝ) ^ (r : ℕ) - (((p : ℕ) : ℝ) ^ (r : ℕ))⁻¹) ^ 2 := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := three_le_cast hk
  have hs1 : 1 < 2 * (k : ℝ) + 2 := by linarith
  have hs2 : 1 < 2 * (k : ℝ) - 2 := by linarith
  have hs3 : 1 < 2 * (k : ℝ) := by linarith
  have hs4 : 1 < 2 * (k : ℝ) - 1 := by linarith
  have hs5 : 1 < 2 * (k : ℝ) - 3 := by linarith
  have hs6 : 1 < 2 * (k : ℝ) + 1 := by linarith
  let g (s : ℝ) (p : Nat.Primes) : ℝ := -Real.log (1 - ((p : ℕ) : ℝ) ^ (-s))
  have hg_sum : ∀ {s : ℝ}, 1 < s → Summable (g s) := fun hs ↦
    summable_primes_neg_log_one_sub_rpow hs
  rw [log_zetaCrossRatio_eq hk,
    log_realZeta_eq_tsum_euler hs1, log_realZeta_eq_tsum_euler hs2,
    log_realZeta_eq_tsum_euler hs3, log_realZeta_eq_tsum_euler hs4,
    log_realZeta_eq_tsum_euler hs5, log_realZeta_eq_tsum_euler hs6]
  change (∑' p, g (2 * (k : ℝ) + 2) p) + (∑' p, g (2 * (k : ℝ) - 2) p) -
      2 * (∑' p, g (2 * (k : ℝ)) p) + 2 * (∑' p, g (2 * (k : ℝ) - 1) p) -
      (∑' p, g (2 * (k : ℝ) - 3) p) - (∑' p, g (2 * (k : ℝ) + 1) p) =
      -∑' p : Nat.Primes, ∑' r : ℕ+, crossRatioSeriesTerm k p r
  have hcomb_outer :
      (∑' p, g (2 * (k : ℝ) + 2) p) + (∑' p, g (2 * (k : ℝ) - 2) p) -
        2 * (∑' p, g (2 * (k : ℝ)) p) + 2 * (∑' p, g (2 * (k : ℝ) - 1) p) -
        (∑' p, g (2 * (k : ℝ) - 3) p) - (∑' p, g (2 * (k : ℝ) + 1) p) =
      ∑' p : Nat.Primes,
        (g (2 * (k : ℝ) + 2) p + g (2 * (k : ℝ) - 2) p -
          2 * g (2 * (k : ℝ)) p + 2 * g (2 * (k : ℝ) - 1) p -
          g (2 * (k : ℝ) - 3) p - g (2 * (k : ℝ) + 1) p) := by
    have h12 := (hg_sum hs1).add (hg_sum hs2)
    have h3 := (hg_sum hs3).mul_left 2
    have h123 := h12.sub h3
    have h4 := (hg_sum hs4).mul_left 2
    have h1234 := h123.add h4
    have h12345 := h1234.sub (hg_sum hs5)
    rw [← (hg_sum hs1).tsum_add (hg_sum hs2),
      ← tsum_mul_left, ← h12.tsum_sub h3,
      ← tsum_mul_left, ← h123.tsum_add h4,
      ← h1234.tsum_sub (hg_sum hs5),
      ← h12345.tsum_sub (hg_sum hs6)]
  rw [hcomb_outer, ← tsum_neg]
  refine tsum_congr fun p ↦ ?_
  rw [← tsum_neg]
  let t (s : ℝ) (r : ℕ+) : ℝ := ((p : ℕ) : ℝ) ^ (-s * ((r : ℕ) : ℝ)) / ((r : ℕ) : ℝ)
  have ht_has : ∀ {s : ℝ}, 1 < s → HasSum (t s) (g s p) := fun hs ↦
    hasSum_pnat_prime_rpow_div p (by linarith)
  have h1 := ht_has hs1
  have h2 := ht_has hs2
  have h3 := (ht_has hs3).mul_left 2
  have h4 := (ht_has hs4).mul_left 2
  have h5 := ht_has hs5
  have h6 := ht_has hs6
  have h_inner := ((((h1.add h2).sub h3).add h4).sub h5).sub h6
  rw [← h_inner.tsum_eq]
  refine tsum_congr fun r ↦ ?_
  exact six_rpow_combination_eq k p r

private lemma crossRatioSeriesTerm_lt_sub_three_term (k : ℕ) (p : Nat.Primes) (r : ℕ+) :
    crossRatioSeriesTerm k p r <
      ((p : ℕ) : ℝ) ^ (-((2 * (k : ℝ) - 3) * ((r : ℕ) : ℝ))) / ((r : ℕ) : ℝ) := by
  dsimp only [crossRatioSeriesTerm]
  let P : ℝ := ((p : ℕ) : ℝ)
  have hP1 : 1 < P := Nat.one_lt_cast.mpr p.prop.one_lt
  have hP_pos : 0 < P := by linarith
  let R : ℝ := ((r : ℕ) : ℝ)
  have hR_pos : 0 < R := Nat.cast_pos.mpr r.pos
  let u : ℝ := P ^ (r : ℕ)
  have hu1 : 1 < u := one_lt_pow₀ hP1 r.pos.ne'
  have hu_pos : 0 < u := by linarith
  have hu_inv_pos : 0 < u⁻¹ := inv_pos.mpr hu_pos
  have hu_inv_lt1 : u⁻¹ < 1 := inv_lt_one_of_one_lt₀ hu1
  have hsub1_pos : 0 < u - 1 := by linarith
  have hsub1_lt : u - 1 < u := by linarith
  have hsub2_pos : 0 < u - u⁻¹ := by linarith
  have hsub2_lt : u - u⁻¹ < u := by linarith
  have hsq_lt : (u - u⁻¹) ^ 2 < u ^ 2 :=
    pow_lt_pow_left₀ hsub2_lt hsub2_pos.le (by decide : 2 ≠ 0)
  have hprod_lt : (u - 1) * (u - u⁻¹) ^ 2 < u ^ 3 := by
    calc (u - 1) * (u - u⁻¹) ^ 2
        < u * u ^ 2 := mul_lt_mul'' hsub1_lt hsq_lt hsub1_pos.le (sq_pos_of_pos hsub2_pos).le
      _ = u ^ 3 := by ring
  let w : ℝ := P ^ (-(2 * (k : ℝ) * R)) / R
  have hw_pos : 0 < w := div_pos (Real.rpow_pos_of_pos hP_pos _) hR_pos
  have hrhs : w * u ^ 3 = P ^ (-((2 * (k : ℝ) - 3) * R)) / R := by
    dsimp only [w, u]
    rw [← pow_mul, ← Real.rpow_natCast P ((r : ℕ) * 3), div_mul_eq_mul_div, ← Real.rpow_add hP_pos]
    congr 2
    push_cast
    ring
  calc w * (u - 1) * (u - u⁻¹) ^ 2
      = w * ((u - 1) * (u - u⁻¹) ^ 2) := by ring
    _ < w * u ^ 3 := mul_lt_mul_of_pos_left hprod_lt hw_pos
    _ = P ^ (-((2 * (k : ℝ) - 3) * R)) / R := hrhs

private lemma summable_inner_crossRatioSeriesTerm {k : ℕ} (hk : 3 ≤ k) (p : Nat.Primes) :
    Summable (fun r : ℕ+ ↦ crossRatioSeriesTerm k p r) := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := three_le_cast hk
  have hs : 0 < 2 * (k : ℝ) - 3 := by linarith
  have hmaj : Summable (fun r : ℕ+ ↦
      ((p : ℕ) : ℝ) ^ (-((2 * (k : ℝ) - 3) * ((r : ℕ) : ℝ))) / ((r : ℕ) : ℝ)) := by
    refine (hasSum_pnat_prime_rpow_div p hs).summable.congr fun r ↦ ?_
    rw [neg_mul]
  exact Summable.of_nonneg_of_le (fun r ↦ (crossRatioSeriesTerm_pos k p r).le)
    (fun r ↦ (crossRatioSeriesTerm_lt_sub_three_term k p r).le) hmaj

private lemma summable_outer_crossRatioSeriesTerm {k : ℕ} (hk : 3 ≤ k) :
    Summable (fun p : Nat.Primes ↦ ∑' r : ℕ+, crossRatioSeriesTerm k p r) := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := three_le_cast hk
  have hs : 1 < 2 * (k : ℝ) - 3 := by linarith
  refine Summable.of_nonneg_of_le
    (fun p ↦ tsum_nonneg fun r ↦ (crossRatioSeriesTerm_pos k p r).le)
    (fun p ↦ ?_) (summable_primes_neg_log_one_sub_rpow hs)
  have hmaj_has : HasSum (fun r : ℕ+ ↦
      ((p : ℕ) : ℝ) ^ (-((2 * (k : ℝ) - 3) * ((r : ℕ) : ℝ))) / ((r : ℕ) : ℝ))
      (-Real.log (1 - ((p : ℕ) : ℝ) ^ (-(2 * (k : ℝ) - 3)))) := by
    refine (hasSum_pnat_prime_rpow_div p (by linarith)).congr_fun fun r ↦ ?_
    rw [neg_mul]
  rw [← hmaj_has.tsum_eq]
  exact (summable_inner_crossRatioSeriesTerm hk p).tsum_le_tsum
    (fun r ↦ (crossRatioSeriesTerm_lt_sub_three_term k p r).le) hmaj_has.summable

/-- Strict negativity `log(zetaCrossRatio k) < 0` for `3 ≤ k`. -/
theorem log_zetaCrossRatio_neg {k : ℕ} (hk : 3 ≤ k) :
    Real.log (zetaCrossRatio k) < 0 := by
  rw [log_zetaCrossRatio_eq_neg_tsum hk]
  change -(∑' p : Nat.Primes, ∑' r : ℕ+, crossRatioSeriesTerm k p r) < 0
  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  have h1 : 0 < crossRatioSeriesTerm k p2 1 := crossRatioSeriesTerm_pos k p2 1
  have h_inner : crossRatioSeriesTerm k p2 1 ≤ ∑' r : ℕ+, crossRatioSeriesTerm k p2 r :=
    (summable_inner_crossRatioSeriesTerm hk p2).le_tsum 1
      fun r _ ↦ (crossRatioSeriesTerm_pos k p2 r).le
  have h_outer : (∑' r : ℕ+, crossRatioSeriesTerm k p2 r) ≤
      ∑' p : Nat.Primes, ∑' r : ℕ+, crossRatioSeriesTerm k p r :=
    (summable_outer_crossRatioSeriesTerm hk).le_tsum p2
      fun p _ ↦ tsum_nonneg fun r ↦ (crossRatioSeriesTerm_pos k p r).le
  linarith

/-- Strict upper bound `zetaCrossRatio k < 1` for `3 ≤ k`. -/
theorem zetaCrossRatio_lt_one {k : ℕ} (hk : 3 ≤ k) : zetaCrossRatio k < 1 := by
  have hpos : 0 < zetaCrossRatio k := zetaCrossRatio_pos hk
  have hlog : Real.log (zetaCrossRatio k) < 0 := log_zetaCrossRatio_neg hk
  have hexp := Real.exp_lt_exp.mpr hlog
  rwa [Real.exp_log hpos, Real.exp_zero] at hexp

/-! ### Repaired `-log(ζ(2k - 3))` lower bound -/

/-- Evaluation of the negated prime-power series at exponent `2k - 3`:
`-∑' p, ∑' r, p^{-(2k - 3)r} / r = -log(ζ(2k - 3))` for `3 ≤ k`. -/
theorem tsum_primes_rpow_two_mul_sub_three {k : ℕ} (hk : 3 ≤ k) :
    (-∑' p : Nat.Primes, ∑' r : ℕ+,
        ((p : ℕ) : ℝ) ^ (-((2 * (k : ℝ) - 3) * ((r : ℕ) : ℝ))) / ((r : ℕ) : ℝ)) =
      -Real.log (realZeta (2 * (k : ℝ) - 3)) := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := three_le_cast hk
  have hs : 1 < 2 * (k : ℝ) - 3 := by linarith
  rw [log_realZeta_eq_tsum_primes hs]
  congr 1
  refine tsum_congr fun p ↦ tsum_congr fun r ↦ ?_
  rw [neg_mul]

/-- Sharp repaired logarithmic lower bound `-log(ζ(2k - 3)) < log(zetaCrossRatio k)` for `3 ≤ k`. -/
theorem neg_log_realZeta_lt_log_zetaCrossRatio {k : ℕ} (hk : 3 ≤ k) :
    -Real.log (realZeta (2 * (k : ℝ) - 3)) < Real.log (zetaCrossRatio k) := by
  rw [← tsum_primes_rpow_two_mul_sub_three hk, log_zetaCrossRatio_eq_neg_tsum hk]
  change -(∑' p : Nat.Primes, ∑' r : ℕ+,
      ((p : ℕ) : ℝ) ^ (-((2 * (k : ℝ) - 3) * ((r : ℕ) : ℝ))) / ((r : ℕ) : ℝ)) <
    -(∑' p : Nat.Primes, ∑' r : ℕ+, crossRatioSeriesTerm k p r)
  refine neg_lt_neg ?_
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := three_le_cast hk
  have hs : 1 < 2 * (k : ℝ) - 3 := by linarith
  let B (p : Nat.Primes) (r : ℕ+) : ℝ :=
    ((p : ℕ) : ℝ) ^ (-((2 * (k : ℝ) - 3) * ((r : ℕ) : ℝ))) / ((r : ℕ) : ℝ)
  have hB_has : ∀ p : Nat.Primes,
      HasSum (B p) (-Real.log (1 - ((p : ℕ) : ℝ) ^ (-(2 * (k : ℝ) - 3)))) := by
    intro p
    refine (hasSum_pnat_prime_rpow_div p (by linarith)).congr_fun fun r ↦ ?_
    rw [neg_mul]
  have h_inner_lt : ∀ p : Nat.Primes,
      (∑' r : ℕ+, crossRatioSeriesTerm k p r) < ∑' r : ℕ+, B p r := fun p ↦
    Summable.tsum_lt_tsum (i := 1)
      (fun r ↦ (crossRatioSeriesTerm_lt_sub_three_term k p r).le)
      (crossRatioSeriesTerm_lt_sub_three_term k p 1)
      (summable_inner_crossRatioSeriesTerm hk p) (hB_has p).summable
  have hB_outer_sum : Summable (fun p : Nat.Primes ↦ ∑' r : ℕ+, B p r) := by
    refine (summable_primes_neg_log_one_sub_rpow hs).congr fun p ↦ ?_
    exact (hB_has p).tsum_eq.symm
  exact Summable.tsum_lt_tsum (i := ⟨2, Nat.prime_two⟩)
    (fun p ↦ (h_inner_lt p).le) (h_inner_lt ⟨2, Nat.prime_two⟩)
    (summable_outer_crossRatioSeriesTerm hk) hB_outer_sum

/-- Reciprocal zeta lower bound `ζ(2k - 3)⁻¹ < zetaCrossRatio k` for `3 ≤ k`. -/
theorem inv_realZeta_lt_zetaCrossRatio {k : ℕ} (hk : 3 ≤ k) :
    (realZeta (2 * (k : ℝ) - 3))⁻¹ < zetaCrossRatio k := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := three_le_cast hk
  have hz_pos : 0 < realZeta (2 * (k : ℝ) - 3) := realZeta_pos (by linarith)
  have hcr_pos : 0 < zetaCrossRatio k := zetaCrossRatio_pos hk
  have hexp := Real.exp_lt_exp.mpr (neg_log_realZeta_lt_log_zetaCrossRatio hk)
  rwa [Real.exp_neg, Real.exp_log hz_pos, Real.exp_log hcr_pos] at hexp

/-! ### Midpoint-convexity upper bound for `ζ(s)` -/

private lemma two_mul_rpow_neg_le_add_symm {s c t : ℝ} (hs : 1 < s) (hc : 1 / 2 < c)
    (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    2 * c ^ (-s) ≤ (c - t) ^ (-s) + (c + t) ^ (-s) := by
  let ψ : ℝ → ℝ := fun u ↦ (c - u) ^ (-s) + (c + u) ^ (-s)
  let ψ' : ℝ → ℝ := fun u ↦ s * ((c - u) ^ (-s - 1) - (c + u) ^ (-s - 1))
  have hderiv : ∀ u ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt ψ (ψ' u) u := by
    intro u hu
    have hcu : 0 < c - u := by linarith [hu.2]
    have hcpu : 0 < c + u := by linarith [hu.1]
    have hd1 : HasDerivAt (fun x : ℝ ↦ (c - x) ^ (-s)) ((-s) * (c - u) ^ (-s - 1) * (-1)) u :=
      (Real.hasDerivAt_rpow_const (p := -s) (Or.inl hcu.ne')).comp u
        ((hasDerivAt_id u).const_sub c)
    have hd2 : HasDerivAt (fun x : ℝ ↦ (c + x) ^ (-s)) ((-s) * (c + u) ^ (-s - 1) * 1) u :=
      (Real.hasDerivAt_rpow_const (p := -s) (Or.inl hcpu.ne')).comp u
        ((hasDerivAt_id u).const_add c)
    refine (hd1.add hd2).congr_deriv ?_
    dsimp only [ψ']
    ring
  have hmono : MonotoneOn ψ (Icc 0 (1 / 2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 2))
      (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hderiv u (interior_subset hu)).hasDerivWithinAt) ?_
    intro u hu
    have hu' : u ∈ Icc (0 : ℝ) (1 / 2) := interior_subset hu
    have hcu : 0 < c - u := by linarith [hu'.2]
    have hcpu : 0 < c + u := by linarith [hu'.1]
    have hle_pos : (c - u) ^ (s + 1) ≤ (c + u) ^ (s + 1) :=
      Real.rpow_le_rpow hcu.le (by linarith [hu'.1]) (by linarith)
    have hle_neg : (c + u) ^ (-s - 1) ≤ (c - u) ^ (-s - 1) := by
      rw [show -s - 1 = -(s + 1) by ring, Real.rpow_neg hcpu.le, Real.rpow_neg hcu.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hcu _) hle_pos
    exact mul_nonneg (by linarith) (sub_nonneg.mpr hle_neg)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  have hle := hmono h0 ht ht.1
  simpa [ψ, two_mul] using hle

/-- Midpoint-convexity inequality on `[c - 1/2, c + 1/2]` for `x^{-s}` (`1 < s`, `1/2 < c`):
`c^{-s} ≤ ((c - 1/2)^{1 - s} - (c + 1/2)^{1 - s}) / (s - 1)`. -/
theorem rpow_neg_le_midpoint_sub {s c : ℝ} (hs : 1 < s) (hc : 1 / 2 < c) :
    c ^ (-s) ≤ ((c - 1 / 2) ^ (1 - s) - (c + 1 / 2) ^ (1 - s)) / (s - 1) := by
  have hs1 : s - 1 ≠ 0 := by linarith
  let φ : ℝ → ℝ := fun t ↦ ((c - t) ^ (1 - s) - (c + t) ^ (1 - s)) / (s - 1) - 2 * t * c ^ (-s)
  let φ' : ℝ → ℝ := fun t ↦ (c - t) ^ (-s) + (c + t) ^ (-s) - 2 * c ^ (-s)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt φ (φ' t) t := by
    intro t ht
    have hct : 0 < c - t := by linarith [ht.2]
    have hcpt : 0 < c + t := by linarith [ht.1]
    have hd1 : HasDerivAt (fun x : ℝ ↦ (c - x) ^ (1 - s))
        ((1 - s) * (c - t) ^ (1 - s - 1) * (-1)) t :=
      (Real.hasDerivAt_rpow_const (p := 1 - s) (Or.inl hct.ne')).comp t
        ((hasDerivAt_id t).const_sub c)
    have hd2 : HasDerivAt (fun x : ℝ ↦ (c + x) ^ (1 - s))
        ((1 - s) * (c + t) ^ (1 - s - 1) * 1) t :=
      (Real.hasDerivAt_rpow_const (p := 1 - s) (Or.inl hcpt.ne')).comp t
        ((hasDerivAt_id t).const_add c)
    have hd3 : HasDerivAt (fun x : ℝ ↦ 2 * x * c ^ (-s)) (2 * 1 * c ^ (-s)) t := by
      simpa [mul_assoc] using ((hasDerivAt_id t).const_mul 2).mul_const (c ^ (-s))
    refine (((hd1.sub hd2).div_const (s - 1)).sub hd3).congr_deriv ?_
    dsimp only [φ']
    rw [show 1 - s - 1 = -s by ring]
    field_simp [hs1]
    ring
  have hmono : MonotoneOn φ (Icc 0 (1 / 2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 2))
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    exact sub_nonneg.mpr (two_mul_rpow_neg_le_add_symm hs hc (interior_subset ht))
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have hle := hmono h0 hhalf (by norm_num)
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφh : φ (1 / 2) =
      ((c - 1 / 2) ^ (1 - s) - (c + 1 / 2) ^ (1 - s)) / (s - 1) - c ^ (-s) := by
    dsimp only [φ]
    ring
  linarith

/-- Midpoint-convexity upper bound `ζ(s) ≤ 1 + (3/2)^{1 - s} / (s - 1)` for all real `1 < s`. -/
theorem realZeta_le_one_add_rpow_three_halves {s : ℝ} (hs : 1 < s) :
    realZeta s ≤ 1 + (3 / 2 : ℝ) ^ (1 - s) / (s - 1) := by
  have hsum_nat : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-s)) (realZeta s) := by
    refine (Equiv.pnatEquivNat.symm.hasSum_iff.mpr (hasSum_realZeta hs)).congr_fun fun n ↦ ?_
    simp [Equiv.pnatEquivNat]
  rw [← hsum_nat.tsum_eq, hsum_nat.summable.tsum_eq_zero_add]
  have h0_eq : (((0 : ℕ) : ℝ) + 1) ^ (-s) = 1 := by simp
  rw [h0_eq]
  have hshift : (∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) ^ (-s)) ≤ (3 / 2 : ℝ) ^ (1 - s) / (s - 1) := by
    refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun N ↦ ?_
    let H : ℕ → ℝ := fun m ↦ ((m : ℝ) + 3 / 2) ^ (1 - s) / (s - 1)
    have hstep : ∀ m : ℕ, (((m + 1 : ℕ) : ℝ) + 1) ^ (-s) ≤ H m - H (m + 1) := by
      intro m
      have hm0 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg (m + 1)
      have hc : (1 / 2 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by linarith
      have hmid := rpow_neg_le_midpoint_sub hs hc
      refine hmid.trans_eq ?_
      dsimp only [H]
      rw [show ((m + 1 : ℕ) : ℝ) + 1 - 1 / 2 = (m : ℝ) + 3 / 2 by push_cast; ring,
        show ((m + 1 : ℕ) : ℝ) + 1 + 1 / 2 = ((m + 1 : ℕ) : ℝ) + 3 / 2 by push_cast; ring,
        sub_div]
    calc ∑ m ∈ Finset.range N, (((m + 1 : ℕ) : ℝ) + 1) ^ (-s)
        ≤ ∑ m ∈ Finset.range N, (H m - H (m + 1)) := Finset.sum_le_sum fun m _ ↦ hstep m
      _ = H 0 - H N := Finset.sum_range_sub' H N
      _ ≤ H 0 := by
          have hHN_nonneg : 0 ≤ H N := div_nonneg (by positivity) (by linarith)
          linarith
      _ = (3 / 2 : ℝ) ^ (1 - s) / (s - 1) := by simp [H]
  linarith

/-- Specialization of the midpoint-convexity bound to `s = 2k - 3` for `3 ≤ k`:
`ζ(2k - 3) ≤ 1 + 1 / (2 (k - 2) (3/2)^{2k - 4})`. -/
theorem realZeta_two_mul_sub_three_le {k : ℕ} (hk : 3 ≤ k) :
    realZeta (2 * (k : ℝ) - 3) ≤
      1 + 1 / (2 * ((k : ℝ) - 2) * (3 / 2 : ℝ) ^ (2 * k - 4)) := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := three_le_cast hk
  have hs : 1 < 2 * (k : ℝ) - 3 := by linarith
  refine (realZeta_le_one_add_rpow_three_halves hs).trans_eq ?_
  have hcast : ((2 * k - 4 : ℕ) : ℝ) = 2 * (k : ℝ) - 4 := by
    rw [Nat.cast_sub (by omega : 4 ≤ 2 * k)]
    push_cast
    ring
  have hrpow : (3 / 2 : ℝ) ^ (1 - (2 * (k : ℝ) - 3)) = ((3 / 2 : ℝ) ^ (2 * k - 4))⁻¹ := by
    rw [show 1 - (2 * (k : ℝ) - 3) = -((2 * k - 4 : ℕ) : ℝ) by linarith [hcast],
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3 / 2), Real.rpow_natCast]
  rw [hrpow, show (2 * (k : ℝ) - 3) - 1 = 2 * ((k : ℝ) - 2) by ring, inv_eq_one_div, div_div]
  ring

/-! ### Counterexamples at `k = 3` to the `-log(ζ(2k + 3))` sign typo -/

/-- At `k = 3`, the negated prime-power series `-∑' p, ∑' r, p^{-(2·3 - 3)r} / r` does not equal
`-log(ζ(2·3 + 3))` (since `ζ(3) > ζ(9)`). -/
theorem neg_tsum_primes_three_ne_neg_log_realZeta_nine :
    (-∑' p : Nat.Primes, ∑' r : ℕ+,
        ((p : ℕ) : ℝ) ^ (-((2 * (3 : ℝ) - 3) * ((r : ℕ) : ℝ))) / ((r : ℕ) : ℝ)) ≠
      -Real.log (realZeta (2 * (3 : ℝ) + 3)) := by
  have hlhs : (-∑' p : Nat.Primes, ∑' r : ℕ+,
        ((p : ℕ) : ℝ) ^ (-((2 * (3 : ℝ) - 3) * ((r : ℕ) : ℝ))) / ((r : ℕ) : ℝ)) =
      -Real.log (realZeta (2 * (3 : ℝ) - 3)) := by
    simpa using tsum_primes_rpow_two_mul_sub_three (le_refl 3)
  rw [hlhs]
  have hz9_pos : 0 < realZeta (2 * (3 : ℝ) + 3) := realZeta_pos (by norm_num)
  have hz_lt : realZeta (2 * (3 : ℝ) + 3) < realZeta (2 * (3 : ℝ) - 3) :=
    strictAntiOn_realZeta (by norm_num : (1 : ℝ) < 2 * (3 : ℝ) - 3)
      (by norm_num : (1 : ℝ) < 2 * (3 : ℝ) + 3) (by norm_num)
  have hlog_lt : Real.log (realZeta (2 * (3 : ℝ) + 3)) <
      Real.log (realZeta (2 * (3 : ℝ) - 3)) :=
    Real.log_lt_log hz9_pos hz_lt
  linarith

/-- At `k = 3`, the composite inequality `log(zetaCrossRatio 3) ≥ -log(ζ(2·3 + 3))` is strictly
violated: `log(zetaCrossRatio 3) < -log(ζ(9))`. -/
theorem log_zetaCrossRatio_three_lt_neg_log_realZeta_nine :
    Real.log (zetaCrossRatio 3) < -Real.log (realZeta (2 * (3 : ℝ) + 3)) := by
  have hk3 : 3 ≤ (3 : ℕ) := le_refl 3
  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hterm_2_1 : crossRatioSeriesTerm 3 p2 1 = 9 / 256 := by
    dsimp only [crossRatioSeriesTerm, p2]
    have hexp : -((2 : ℝ) * ((3 : ℕ) : ℝ) * (((1 : ℕ+) : ℕ) : ℝ)) = -((6 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  have h_inner : (9 / 256 : ℝ) ≤ ∑' r : ℕ+, crossRatioSeriesTerm 3 p2 r := by
    rw [← hterm_2_1]
    exact (summable_inner_crossRatioSeriesTerm hk3 p2).le_tsum 1
      fun r _ ↦ (crossRatioSeriesTerm_pos 3 p2 r).le
  have h_outer : (∑' r : ℕ+, crossRatioSeriesTerm 3 p2 r) ≤
      ∑' p : Nat.Primes, ∑' r : ℕ+, crossRatioSeriesTerm 3 p r :=
    (summable_outer_crossRatioSeriesTerm hk3).le_tsum p2
      fun p _ ↦ tsum_nonneg fun r ↦ (crossRatioSeriesTerm_pos 3 p r).le
  have hcr_ub : Real.log (zetaCrossRatio 3) ≤ -(9 / 256 : ℝ) := by
    rw [log_zetaCrossRatio_eq_neg_tsum hk3]
    exact neg_le_neg (h_inner.trans h_outer)
  have hz9_ub : realZeta (2 * (3 : ℝ) + 3) ≤ 1 + 32 / 6561 := by
    have hb := realZeta_le_one_add_rpow_three_halves (s := 2 * (3 : ℝ) + 3) (by norm_num)
    refine hb.trans_eq ?_
    rw [show (1 : ℝ) - (2 * (3 : ℝ) + 3) = -((8 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3 / 2), Real.rpow_natCast]
    norm_num
  have hz9_pos : 0 < realZeta (2 * (3 : ℝ) + 3) := realZeta_pos (by norm_num)
  have hlog9_ub : Real.log (realZeta (2 * (3 : ℝ) + 3)) ≤ 32 / 6561 :=
    (Real.log_le_sub_one_of_pos hz9_pos).trans (by linarith)
  calc Real.log (zetaCrossRatio 3)
      ≤ -(9 / 256 : ℝ) := hcr_ub
    _ < -(32 / 6561 : ℝ) := by norm_num
    _ ≤ -Real.log (realZeta (2 * (3 : ℝ) + 3)) := neg_le_neg hlog9_ub

/-! ### Rational lower bounds and main strict inequality `1 < alphaLiminfConst k` -/

/-- Rational lower bound `(2k - 4) / (2k - 3) < zetaCrossRatio k` for `3 ≤ k`. -/
theorem div_lt_zetaCrossRatio {k : ℕ} (hk : 3 ≤ k) :
    (2 * (k : ℝ) - 4) / (2 * (k : ℝ) - 3) < zetaCrossRatio k := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := three_le_cast hk
  have hpow_ge1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (2 * k - 4) :=
    one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have hden1_pos : 0 < 2 * ((k : ℝ) - 2) := by linarith
  have hden2_ge : 2 * ((k : ℝ) - 2) ≤ 2 * ((k : ℝ) - 2) * (3 / 2 : ℝ) ^ (2 * k - 4) :=
    le_mul_of_one_le_right hden1_pos.le hpow_ge1
  have hfrac_le :
      1 / (2 * ((k : ℝ) - 2) * (3 / 2 : ℝ) ^ (2 * k - 4)) ≤ 1 / (2 * ((k : ℝ) - 2)) :=
    one_div_le_one_div_of_le hden1_pos hden2_ge
  have hzeta_le : realZeta (2 * (k : ℝ) - 3) ≤ (2 * (k : ℝ) - 3) / (2 * (k : ℝ) - 4) := by
    calc realZeta (2 * (k : ℝ) - 3)
        ≤ 1 + 1 / (2 * ((k : ℝ) - 2) * (3 / 2 : ℝ) ^ (2 * k - 4)) :=
          realZeta_two_mul_sub_three_le hk
      _ ≤ 1 + 1 / (2 * ((k : ℝ) - 2)) := by linarith
      _ = (2 * (k : ℝ) - 3) / (2 * (k : ℝ) - 4) := by
          have hne : 2 * (k : ℝ) - 4 ≠ 0 := by linarith
          rw [show 2 * ((k : ℝ) - 2) = 2 * (k : ℝ) - 4 by ring]
          field_simp [hne]
          ring
  have hz_pos : 0 < realZeta (2 * (k : ℝ) - 3) := realZeta_pos (by linarith)
  have hinv_ge : (2 * (k : ℝ) - 4) / (2 * (k : ℝ) - 3) ≤ (realZeta (2 * (k : ℝ) - 3))⁻¹ := by
    have hinv := inv_anti₀ hz_pos hzeta_le
    rwa [inv_div] at hinv
  exact hinv_ge.trans_lt (inv_realZeta_lt_zetaCrossRatio hk)

/-- Strict quadratic rational lower bound
`(2k^2 - 4k) / (2k^2 - 5k + 3) < alphaLiminfConst k` for `3 ≤ k`. -/
theorem rat_lower_bound_lt_alphaLiminfConst {k : ℕ} (hk : 3 ≤ k) :
    (2 * (k : ℝ) ^ 2 - 4 * (k : ℝ)) / (2 * (k : ℝ) ^ 2 - 5 * (k : ℝ) + 3) <
      alphaLiminfConst k := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := three_le_cast hk
  have hk1_pos : 0 < (k : ℝ) - 1 := by linarith
  have hk2_pos : 0 < 2 * (k : ℝ) - 3 := by linarith
  have hfac_pos : 0 < (k : ℝ) / ((k : ℝ) - 1) := div_pos (by linarith) hk1_pos
  have hmul := mul_lt_mul_of_pos_left (div_lt_zetaCrossRatio hk) hfac_pos
  rw [← alphaLiminfConst_def] at hmul
  refine lt_of_eq_of_lt ?_ hmul
  have hden_eq : 2 * (k : ℝ) ^ 2 - 5 * (k : ℝ) + 3 = ((k : ℝ) - 1) * (2 * (k : ℝ) - 3) := by ring
  rw [hden_eq, div_mul_div_comm]
  congr 1
  ring

/-- For `3 ≤ k`, the quadratic rational lower bound satisfies
`1 ≤ (2k^2 - 4k) / (2k^2 - 5k + 3)`. -/
theorem one_le_rat_lower_bound {k : ℕ} (hk : 3 ≤ k) :
    1 ≤ (2 * (k : ℝ) ^ 2 - 4 * (k : ℝ)) / (2 * (k : ℝ) ^ 2 - 5 * (k : ℝ) + 3) := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := three_le_cast hk
  have hden_pos : 0 < 2 * (k : ℝ) ^ 2 - 5 * (k : ℝ) + 3 := by
    have hfac : 2 * (k : ℝ) ^ 2 - 5 * (k : ℝ) + 3 = ((k : ℝ) - 1) * (2 * (k : ℝ) - 3) := by ring
    rw [hfac]
    exact mul_pos (by linarith) (by linarith)
  rw [one_le_div hden_pos]
  linarith

/-- Main strict inequality `1 < alphaLiminfConst k` for every integer `3 ≤ k`. -/
theorem one_lt_alphaLiminfConst {k : ℕ} (hk : 3 ≤ k) :
    1 < alphaLiminfConst k :=
  (one_le_rat_lower_bound hk).trans_lt (rat_lower_bound_lt_alphaLiminfConst hk)

end Papers.arxiv_2601_18599
