module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wadim Zudilin, "A supercongruence fantasy on
   Fibonacci and Lucas (after Guillera)", arXiv:2602.06679 (v1),
   https://arxiv.org/abs/2602.06679v1. Original paper copyright (c) 2026 Wadim Zudilin, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2602_06679.Defs

import PaperLib.Analysis.SpecialFunctions.EllipticIntegral.Clausen
import PaperLib.Analysis.SpecialFunctions.EllipticIntegral.SingularModuliValues
import Papers.arxiv_2602_06679.SequencesAndRecurrences

/-!
# Ramanujan's Golden-Ratio $1/\pi$ Series and Guillera's Fibonacci--Lucas Rationalizations

This module formalizes Ramanujan's 1914 golden-ratio $1/\pi$ hypergeometric series, Guillera's
2020 algebraic-conjugate companion series, convergence-rate bounds comparing their geometric
arguments, counterexamples for the literally printed $45\sqrt{5}$ coefficients versus the repaired
$42\sqrt{5}$ coefficients, and termwise and series-level rationalizations into Guillera's
Fibonacci--Lucas series $S_1(N)$ and $S_2(N)$ from Wadim Zudilin, *A supercongruence fantasy on
Fibonacci and Lucas (after Guillera)*, `arXiv:2602.06679v1`.

## Main declarations

* Geometric argument ordering and termwise convergence comparison:
  `goldenRatio_pow_eight_div_sixty_four_bounds`,
  `abs_ramanujanGoldenPiTerm_lt_abs_guilleraGoldenConjPiTerm`.
* Ramanujan's golden-ratio $1/\pi$ series and $45\sqrt{5}$ discrepancy counterexamples:
  `hasSum_ramanujanGoldenPiTerm`, `summable_ramanujanGoldenPiTerm`, `tsum_ramanujanGoldenPiTerm`,
  `tsum_ramanujan_golden_pi_repaired`, `summable_ramanujanGoldenPiLiteralTerm`,
  `lt_tsum_ramanujanGoldenPiLiteralTerm`, `tsum_ramanujanGoldenPiLiteralTerm_ne`,
  `not_hasSum_ramanujanGoldenPiLiteralTerm`.
* Guillera's conjugate-companion $1/\pi$ series and $-45\sqrt{5}$ discrepancy counterexamples:
  `hasSum_guilleraGoldenConjPiTerm`, `summable_guilleraGoldenConjPiTerm`,
  `tsum_guilleraGoldenConjPiTerm`, `tsum_guillera_golden_conj_pi_repaired`,
  `summable_guilleraGoldenConjPiLiteralTerm`, `tsum_guilleraGoldenConjPiLiteralTerm_lt`,
  `tsum_guilleraGoldenConjPiLiteralTerm_ne`, `not_hasSum_guilleraGoldenConjPiLiteralTerm`.
* Termwise decompositions and Guillera's rationalized Fibonacci--Lucas $1/\pi$ series:
  `ramanujanGoldenPiTerm_eq_s1_s2`, `guilleraGoldenConjPiTerm_eq_s1_s2`,
  `zudilinS1Term_cast_eq_sub`, `zudilinS2Term_cast_eq_neg_add`, `hasSum_zudilinS1Term`,
  `summable_zudilinS1Term`, `tsum_zudilinS1Term`, `tendsto_zudilinS1`,
  `hasSum_guillera_fib_lucas_pi_sqrt_five`, `tsum_guillera_fib_lucas_pi_sqrt_five`,
  `hasSum_zudilinS2Term`, `summable_zudilinS2Term`, `tsum_zudilinS2Term`, `tendsto_zudilinS2`,
  `hasSum_guillera_fib_lucas_pi`, `tsum_guillera_fib_lucas_pi`.

## Source correspondence

* `2026-02-05_fibolucas.tex` (`arXiv:2602.06679v1`):
  * Lines 48--61 (`\label{eq1}` and `\label{eq2}`, convergence of both series and slower
    convergence of `\eqref{eq2}` relative to `\eqref{eq1}`):
    `goldenRatio_pow_eight_div_sixty_four_bounds`,
    `abs_ramanujanGoldenPiTerm_lt_abs_guilleraGoldenConjPiTerm`,
    `hasSum_ramanujanGoldenPiTerm`, `summable_ramanujanGoldenPiTerm`, `tsum_ramanujanGoldenPiTerm`,
    `tsum_ramanujan_golden_pi_repaired`, `summable_ramanujanGoldenPiLiteralTerm`,
    `lt_tsum_ramanujanGoldenPiLiteralTerm`, `tsum_ramanujanGoldenPiLiteralTerm_ne`,
    `not_hasSum_ramanujanGoldenPiLiteralTerm`, `hasSum_guilleraGoldenConjPiTerm`,
    `summable_guilleraGoldenConjPiTerm`, `tsum_guilleraGoldenConjPiTerm`,
    `tsum_guillera_golden_conj_pi_repaired`, `summable_guilleraGoldenConjPiLiteralTerm`,
    `tsum_guilleraGoldenConjPiLiteralTerm_lt`, `tsum_guilleraGoldenConjPiLiteralTerm_ne`,
    `not_hasSum_guilleraGoldenConjPiLiteralTerm`.
  * Lines 61--70 (`\label{eq3}` and `\label{eq4}`, rationalization into Fibonacci and Lucas
    series): `ramanujanGoldenPiTerm_eq_s1_s2`, `guilleraGoldenConjPiTerm_eq_s1_s2`,
    `zudilinS1Term_cast_eq_sub`, `zudilinS2Term_cast_eq_neg_add`, `hasSum_zudilinS1Term`,
    `summable_zudilinS1Term`, `tsum_zudilinS1Term`, `tendsto_zudilinS1`,
    `hasSum_guillera_fib_lucas_pi_sqrt_five`, `tsum_guillera_fib_lucas_pi_sqrt_five`,
    `hasSum_zudilinS2Term`, `summable_zudilinS2Term`, `tsum_zudilinS2Term`, `tendsto_zudilinS2`,
    `hasSum_guillera_fib_lucas_pi`, `tsum_guillera_fib_lucas_pi`.

## Formalization notes

* Statement discrepancy in `\label{eq1}` (line 50) and `\label{eq2}` (line 57): in
  `2026-02-05_fibolucas.tex`, the linear factor of $n\sqrt{5}$ is printed with coefficient $45$,
  namely $(30 + 45\sqrt{5})n + (-1 + 5\sqrt{5})$ in `\eqref{eq1}` and
  $(30 - 45\sqrt{5})n + (-1 - 5\sqrt{5})$ in `\eqref{eq2}`. In Ramanujan (1914, eq. (43)) and
  Guillera (2020), the corresponding coefficient is $42$, matching the rationalized Fibonacci--Lucas
  coefficients $42 L_{8n}$ and $210 F_{8n} = 5 \cdot 42 F_{8n}$ in `\eqref{eq3}` and `\eqref{eq4}`
  (lines 63 and 67). Both series with $42\sqrt{5}$ are proved unconditionally here, while the
  literally printed $45\sqrt{5}$ series are shown to converge to values strictly greater than
  $32/\pi$ and strictly less than $-96/\pi$, respectively.
-/

public section

namespace Papers.arxiv_2602_06679

open PaperLib.EllipticIntegral

/-! ### 1. Ramanujan's golden-ratio $1/\pi$ series and Guillera's conjugate companion -/

/-- Strict ordering $0 < (-1/\varphi)^8 / 64 < \varphi^8 / 64 < 1$ of the hypergeometric
arguments of Ramanujan's golden-ratio $1/\pi$ series and Guillera's conjugate companion,
establishing convergence within $(-1, 1)$ for both series together with slower geometric decay
for the conjugate companion. -/
theorem goldenRatio_pow_eight_div_sixty_four_bounds :
    0 < (-1 / Real.goldenRatio) ^ 8 / 64 ∧
      (-1 / Real.goldenRatio) ^ 8 / 64 < Real.goldenRatio ^ 8 / 64 ∧
      Real.goldenRatio ^ 8 / 64 < 1 := by
  rw [neg_one_div_goldenRatio_eq_goldenConj, goldenConj_pow_eight, goldenRatio_pow_eight]
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h21_lt_47 : 21 * Real.sqrt 5 < 47 := by nlinarith
  have h21_lt_81 : 21 * Real.sqrt 5 < 81 := by nlinarith
  exact ⟨by linarith, by linarith, by linarith⟩

/-- For every `n : ℕ`, Ramanujan's golden-ratio summand is strictly smaller in magnitude than
Guillera's conjugate-companion summand, reflecting the faster convergence of `\eqref{eq1}`
relative to `\eqref{eq2}`. -/
theorem abs_ramanujanGoldenPiTerm_lt_abs_guilleraGoldenConjPiTerm (n : ℕ) :
    |ramanujanGoldenPiTerm n| < |guilleraGoldenConjPiTerm n| := by
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  cases n with
  | zero =>
    rw [ramanujanGoldenPiTerm_zero, guilleraGoldenConjPiTerm_zero]
    have h2_lt : 2 < Real.sqrt 5 := by nlinarith
    rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]
    linarith
  | succ k =>
    set n : ℕ := k + 1
    have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_pos k
    have hs5_lb : (2.2 : ℝ) < Real.sqrt 5 := by nlinarith
    have hs5_ub : Real.sqrt 5 < 2.3 := by nlinarith
    have hconj_pos : 0 < (47 - 21 * Real.sqrt 5) / 2 := by nlinarith
    have hconj_lt : (47 - 21 * Real.sqrt 5) / 2 < 1 := by linarith
    have hconj_pow_eq : |(-1 / Real.goldenRatio) ^ (8 * n)| =
        ((47 - 21 * Real.sqrt 5) / 2) ^ n := by
      rw [neg_one_div_goldenRatio_eq_goldenConj, pow_mul, goldenConj_pow_eight,
        abs_pow, abs_of_pos hconj_pos]
    have hconj_pow_lt : |(-1 / Real.goldenRatio) ^ (8 * n)| < 1 := by
      rw [hconj_pow_eq]
      exact pow_lt_one₀ hconj_pos.le hconj_lt (Nat.succ_ne_zero k)
    have hphi_gt : (46 : ℝ) < (47 + 21 * Real.sqrt 5) / 2 := by linarith
    have hphi_pow_eq : |Real.goldenRatio ^ (8 * n)| =
        ((47 + 21 * Real.sqrt 5) / 2) ^ n := by
      rw [pow_mul, goldenRatio_pow_eight, abs_pow, abs_of_pos (by linarith)]
    have hphi_pow_gt : (46 : ℝ) < |Real.goldenRatio ^ (8 * n)| := by
      rw [hphi_pow_eq]
      calc (46 : ℝ) < ((47 + 21 * Real.sqrt 5) / 2) ^ 1 := by simpa using hphi_gt
        _ ≤ ((47 + 21 * Real.sqrt 5) / 2) ^ n :=
          pow_le_pow_right₀ (by linarith) (Nat.succ_pos k)
    have hlin1_pos : 0 < (30 + 42 * Real.sqrt 5) * (n : ℝ) + (-1 + 5 * Real.sqrt 5) := by
      nlinarith
    have hlin1_lt : (30 + 42 * Real.sqrt 5) * (n : ℝ) + (-1 + 5 * Real.sqrt 5) <
        150 * (n : ℝ) := by
      nlinarith
    have hlin2_neg : (30 - 42 * Real.sqrt 5) * (n : ℝ) + (-1 - 5 * Real.sqrt 5) < 0 := by
      nlinarith
    have hlin2_gt : (60 : ℝ) * (n : ℝ) <
        |(30 - 42 * Real.sqrt 5) * (n : ℝ) + (-1 - 5 * Real.sqrt 5)| := by
      rw [abs_of_neg hlin2_neg]
      nlinarith
    have hchoose_pos : (0 : ℝ) < ((2 * n).choose n : ℝ) ^ 3 := by
      have : 0 < (2 * n).choose n := Nat.choose_pos (by omega)
      positivity
    have hpow2_pos : (0 : ℝ) < (2 : ℝ) ^ (12 * n) := by positivity
    rw [ramanujanGoldenPiTerm_def, guilleraGoldenConjPiTerm_def]
    simp only [abs_mul, abs_div, abs_of_pos hchoose_pos, abs_of_pos hpow2_pos,
      abs_of_pos hlin1_pos]
    have h1 : ((2 * n).choose n : ℝ) ^ 3 *
        ((30 + 42 * Real.sqrt 5) * (n : ℝ) + (-1 + 5 * Real.sqrt 5)) *
        (|(-1 / Real.goldenRatio) ^ (8 * n)| / (2 : ℝ) ^ (12 * n)) <
        ((2 * n).choose n : ℝ) ^ 3 * (150 * (n : ℝ)) * ((1 : ℝ) / (2 : ℝ) ^ (12 * n)) := by
      gcongr
    have h2 : ((2 * n).choose n : ℝ) ^ 3 * (150 * (n : ℝ)) * ((1 : ℝ) / (2 : ℝ) ^ (12 * n)) <
        ((2 * n).choose n : ℝ) ^ 3 * (60 * (n : ℝ)) * ((46 : ℝ) / (2 : ℝ) ^ (12 * n)) := by
      have hcmp : (150 : ℝ) * (n : ℝ) * 1 < 60 * (n : ℝ) * 46 := by nlinarith
      have hc : (0 : ℝ) < ((2 * n).choose n : ℝ) ^ 3 / (2 : ℝ) ^ (12 * n) :=
        div_pos hchoose_pos hpow2_pos
      calc ((2 * n).choose n : ℝ) ^ 3 * (150 * (n : ℝ)) * ((1 : ℝ) / (2 : ℝ) ^ (12 * n))
          = (((2 * n).choose n : ℝ) ^ 3 / (2 : ℝ) ^ (12 * n)) * ((150 : ℝ) * (n : ℝ) * 1) := by
            ring
        _ < (((2 * n).choose n : ℝ) ^ 3 / (2 : ℝ) ^ (12 * n)) * (60 * (n : ℝ) * 46) := by
            gcongr
        _ = ((2 * n).choose n : ℝ) ^ 3 * (60 * (n : ℝ)) * ((46 : ℝ) / (2 : ℝ) ^ (12 * n)) := by
            ring
    have h3 : ((2 * n).choose n : ℝ) ^ 3 * (60 * (n : ℝ)) * ((46 : ℝ) / (2 : ℝ) ^ (12 * n)) <
        ((2 * n).choose n : ℝ) ^ 3 *
          |(30 - 42 * Real.sqrt 5) * (n : ℝ) + (-1 - 5 * Real.sqrt 5)| *
          (|Real.goldenRatio ^ (8 * n)| / (2 : ℝ) ^ (12 * n)) := by
      gcongr
    exact h1.trans (h2.trans h3)

private lemma pow_eight_mul_div_two_pow_twelve_mul (x : ℝ) (n : ℕ) :
    x ^ (8 * n) / (2 : ℝ) ^ (12 * n) = ((x ^ 8 / 64) / 64) ^ n := by
  rw [div_div, show (64 : ℝ) * 64 = (2 : ℝ) ^ 12 by norm_num, div_pow, ← pow_mul, ← pow_mul]

private lemma hasSum_centralBinomCube_linear (a b : ℝ) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ ((2 * n).choose n : ℝ) ^ 3 * (a * (n : ℝ) + b) * (z / 64) ^ n)
      (a * eulerDeriv centralBinomCubeSeries z +
        b * centralBinomCubeSeries z) := by
  have hs1 : HasSum (fun n : ℕ ↦ (n : ℝ) * (((2 * n).choose n : ℝ) ^ 3 * (z / 64) ^ n))
      (eulerDeriv centralBinomCubeSeries z) := by
    rw [eulerDeriv_centralBinomCubeSeries hz]
    exact (summable_mul_centralBinomCubeTerm hz).hasSum
  have hs0 : HasSum (fun n : ℕ ↦ ((2 * n).choose n : ℝ) ^ 3 * (z / 64) ^ n)
      (centralBinomCubeSeries z) := by
    rw [centralBinomCubeSeries_def]
    exact (summable_centralBinomCubeTerm hz).hasSum
  exact ((hs1.mul_left a).add (hs0.mul_left b)).congr_fun fun n ↦ by ring

private lemma hasSum_centralBinomCube_singularModulus (a b : ℝ) {k z : ℝ}
    (hk0 : 0 < k) (hk : k ^ 2 < 1 / 2) (hz_eq : 4 * k ^ 2 * (1 - k ^ 2) = z)
    (hz_abs : |z| < 1) :
    HasSum (fun n : ℕ ↦ ((2 * n).choose n : ℝ) ^ 3 * (a * (n : ℝ) + b) * (z / 64) ^ n)
      (a * (4 / (Real.pi ^ 2 * (1 - 2 * k ^ 2)) *
          (TauCeti.Real.legendreK k * TauCeti.Real.legendreEc k -
            (1 - k ^ 2) * TauCeti.Real.legendreK k ^ 2)) +
        b * (2 / Real.pi * TauCeti.Real.legendreK k) ^ 2) := by
  have h := hasSum_centralBinomCube_linear a b hz_abs
  rwa [← hz_eq, eulerDeriv_centralBinomCubeSeries_four_sq_one_sub_sq_eq_legendre hk0 hk,
    centralBinomCubeSeries_four_sq_one_sub_sq_eq_legendreK hk0.le hk, hz_eq] at h

private lemma pos_tsum_mul_centralBinomCubeTerm {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    0 < ∑' n : ℕ, (n : ℝ) * (((2 * n).choose n : ℝ) ^ 3 * (z / 64) ^ n) := by
  have hs := summable_mul_centralBinomCubeTerm (abs_lt.mpr ⟨by linarith, hz1⟩)
  refine lt_of_lt_of_le ?_ (Summable.le_tsum hs 1 fun k _ ↦ by positivity)
  norm_num
  positivity

/-- **Ramanujan's golden-ratio $1/\pi$ series** (`HasSum` form): `ramanujanGoldenPiTerm` sums
unconditionally to $32 / \pi$. -/
theorem hasSum_ramanujanGoldenPiTerm : HasSum ramanujanGoldenPiTerm (32 / Real.pi) := by
  obtain ⟨hz0, hz_lt, hz2_lt⟩ := goldenRatio_pow_eight_div_sixty_four_bounds
  have hz_abs : |(-1 / Real.goldenRatio) ^ 8 / 64| < 1 :=
    abs_lt.mpr ⟨by linarith, hz_lt.trans hz2_lt⟩
  have hz_eq : 4 * singularModulusFifteen ^ 2 *
      (1 - singularModulusFifteen ^ 2) =
      (-1 / Real.goldenRatio) ^ 8 / 64 := by
    rw [four_mul_sq_one_sub_sq_singularModulusFifteen,
      neg_one_div_goldenRatio_eq_goldenConj]
  have h := hasSum_centralBinomCube_singularModulus
    (30 + 42 * Real.sqrt 5) (-1 + 5 * Real.sqrt 5)
    singularModulusFifteen_pos
    singularModulusFifteen_sq_lt_half hz_eq hz_abs
  rw [legendre_singularModulusFifteen_identity] at h
  exact h.congr_fun fun n ↦ by
    rw [ramanujanGoldenPiTerm_def, pow_eight_mul_div_two_pow_twelve_mul]

/-- Unconditional summability of `ramanujanGoldenPiTerm`. -/
theorem summable_ramanujanGoldenPiTerm : Summable ramanujanGoldenPiTerm :=
  hasSum_ramanujanGoldenPiTerm.summable

/-- `tsum` evaluation $\sum_{n=0}^\infty \mathrm{ramanujanGoldenPiTerm}(n) = 32 / \pi$. -/
theorem tsum_ramanujanGoldenPiTerm :
    (∑' n : ℕ, ramanujanGoldenPiTerm n) = 32 / Real.pi :=
  hasSum_ramanujanGoldenPiTerm.tsum_eq

/-- Explicit inline evaluation of Ramanujan's golden-ratio $1/\pi$ series:
$$\sum_{n=0}^\infty \binom{2n}{n}^3 \bigl((30 + 42\sqrt{5})n + (-1 + 5\sqrt{5})\bigr)
  \frac{(-1/\varphi)^{8n}}{2^{12n}} = \frac{32}{\pi}.$$ -/
theorem tsum_ramanujan_golden_pi_repaired :
    (∑' n : ℕ, ((2 * n).choose n : ℝ) ^ 3 *
      ((30 + 42 * Real.sqrt 5) * (n : ℝ) + (-1 + 5 * Real.sqrt 5)) *
        ((-1 / Real.goldenRatio) ^ (8 * n) / (2 : ℝ) ^ (12 * n))) = 32 / Real.pi := by
  simpa only [ramanujanGoldenPiTerm_def] using tsum_ramanujanGoldenPiTerm

/-- Unconditional summability of the literally printed $45\sqrt{5}$ golden-ratio series
`ramanujanGoldenPiLiteralTerm`. -/
theorem summable_ramanujanGoldenPiLiteralTerm : Summable ramanujanGoldenPiLiteralTerm := by
  obtain ⟨hz0, hz_lt, hz2_lt⟩ := goldenRatio_pow_eight_div_sixty_four_bounds
  have hz_abs : |(-1 / Real.goldenRatio) ^ 8 / 64| < 1 :=
    abs_lt.mpr ⟨by linarith, hz_lt.trans hz2_lt⟩
  exact (hasSum_centralBinomCube_linear (30 + 45 * Real.sqrt 5) (-1 + 5 * Real.sqrt 5)
    hz_abs).summable.congr fun n ↦ by
      rw [ramanujanGoldenPiLiteralTerm_def, pow_eight_mul_div_two_pow_twelve_mul]

/-- The literally printed series with $45\sqrt{5}$ converges to a sum strictly greater than
$32 / \pi$. -/
theorem lt_tsum_ramanujanGoldenPiLiteralTerm :
    32 / Real.pi < ∑' n : ℕ, ramanujanGoldenPiLiteralTerm n := by
  obtain ⟨hz0, hz_lt, hz2_lt⟩ := goldenRatio_pow_eight_div_sixty_four_bounds
  set z : ℝ := (-1 / Real.goldenRatio) ^ 8 / 64
  have hz_pos : 0 < z := hz0
  have hz1 : z < 1 := hz_lt.trans hz2_lt
  have hdiff_sum : Summable
      (fun n : ℕ ↦ 3 * Real.sqrt 5 * ((n : ℝ) * (((2 * n).choose n : ℝ) ^ 3 * (z / 64) ^ n))) :=
    (summable_mul_centralBinomCubeTerm (abs_lt.mpr ⟨by linarith, hz1⟩)).mul_left
      (3 * Real.sqrt 5)
  have hcongr : ∀ n : ℕ, ramanujanGoldenPiLiteralTerm n =
      ramanujanGoldenPiTerm n +
        3 * Real.sqrt 5 * ((n : ℝ) * (((2 * n).choose n : ℝ) ^ 3 * (z / 64) ^ n)) := fun n ↦ by
    rw [ramanujanGoldenPiLiteralTerm_def, ramanujanGoldenPiTerm_def,
      pow_eight_mul_div_two_pow_twelve_mul]
    dsimp only [z]; ring
  rw [tsum_congr hcongr, summable_ramanujanGoldenPiTerm.tsum_add hdiff_sum,
    tsum_ramanujanGoldenPiTerm, tsum_mul_left]
  have hpos : 0 < 3 * Real.sqrt 5 *
      ∑' n : ℕ, (n : ℝ) * (((2 * n).choose n : ℝ) ^ 3 * (z / 64) ^ n) :=
    mul_pos (by positivity) (pos_tsum_mul_centralBinomCubeTerm hz_pos hz1)
  linarith

/-- Statement-discrepancy counterexample: the literally printed $45\sqrt{5}$ golden-ratio series
does not evaluate to $32 / \pi$. -/
theorem tsum_ramanujanGoldenPiLiteralTerm_ne :
    (∑' n : ℕ, ramanujanGoldenPiLiteralTerm n) ≠ 32 / Real.pi :=
  ne_of_gt lt_tsum_ramanujanGoldenPiLiteralTerm

/-- `HasSum` negation for the literally printed $45\sqrt{5}$ golden-ratio series against
$32 / \pi$. -/
theorem not_hasSum_ramanujanGoldenPiLiteralTerm :
    ¬ HasSum ramanujanGoldenPiLiteralTerm (32 / Real.pi) :=
  fun h ↦ tsum_ramanujanGoldenPiLiteralTerm_ne h.tsum_eq

/-- **Guillera's conjugate-companion $1/\pi$ series** (`HasSum` form): `guilleraGoldenConjPiTerm`
sums unconditionally to $-96 / \pi$. -/
theorem hasSum_guilleraGoldenConjPiTerm : HasSum guilleraGoldenConjPiTerm (-96 / Real.pi) := by
  obtain ⟨hz0, hz_lt, hz2_lt⟩ := goldenRatio_pow_eight_div_sixty_four_bounds
  have hz_abs : |Real.goldenRatio ^ 8 / 64| < 1 :=
    abs_lt.mpr ⟨by linarith, hz2_lt⟩
  have hz_eq : 4 * singularModulusFiveThirds ^ 2 *
      (1 - singularModulusFiveThirds ^ 2) =
      Real.goldenRatio ^ 8 / 64 :=
    four_mul_sq_one_sub_sq_singularModulusFiveThirds
  have h := hasSum_centralBinomCube_singularModulus
    (30 - 42 * Real.sqrt 5) (-1 - 5 * Real.sqrt 5)
    singularModulusFiveThirds_pos
    singularModulusFiveThirds_sq_lt_half hz_eq hz_abs
  rw [legendre_singularModulusFiveThirds_identity] at h
  exact h.congr_fun fun n ↦ by
    rw [guilleraGoldenConjPiTerm_def, pow_eight_mul_div_two_pow_twelve_mul]

/-- Unconditional summability of `guilleraGoldenConjPiTerm`. -/
theorem summable_guilleraGoldenConjPiTerm : Summable guilleraGoldenConjPiTerm :=
  hasSum_guilleraGoldenConjPiTerm.summable

/-- `tsum` evaluation $\sum_{n=0}^\infty \mathrm{guilleraGoldenConjPiTerm}(n) = -96 / \pi$. -/
theorem tsum_guilleraGoldenConjPiTerm :
    (∑' n : ℕ, guilleraGoldenConjPiTerm n) = -96 / Real.pi :=
  hasSum_guilleraGoldenConjPiTerm.tsum_eq

/-- Explicit inline evaluation of Guillera's conjugate-companion $1/\pi$ series:
$$\sum_{n=0}^\infty \binom{2n}{n}^3 \bigl((30 - 42\sqrt{5})n + (-1 - 5\sqrt{5})\bigr)
  \frac{\varphi^{8n}}{2^{12n}} = -\frac{96}{\pi}.$$ -/
theorem tsum_guillera_golden_conj_pi_repaired :
    (∑' n : ℕ, ((2 * n).choose n : ℝ) ^ 3 *
      ((30 - 42 * Real.sqrt 5) * (n : ℝ) + (-1 - 5 * Real.sqrt 5)) *
        (Real.goldenRatio ^ (8 * n) / (2 : ℝ) ^ (12 * n))) = -96 / Real.pi := by
  simpa only [guilleraGoldenConjPiTerm_def] using tsum_guilleraGoldenConjPiTerm

/-- Unconditional summability of the literally printed $-45\sqrt{5}$ conjugate-companion series
`guilleraGoldenConjPiLiteralTerm`. -/
theorem summable_guilleraGoldenConjPiLiteralTerm : Summable guilleraGoldenConjPiLiteralTerm := by
  obtain ⟨hz0, hz_lt, hz2_lt⟩ := goldenRatio_pow_eight_div_sixty_four_bounds
  have hz_abs : |Real.goldenRatio ^ 8 / 64| < 1 :=
    abs_lt.mpr ⟨by linarith, hz2_lt⟩
  exact (hasSum_centralBinomCube_linear (30 - 45 * Real.sqrt 5) (-1 - 5 * Real.sqrt 5)
    hz_abs).summable.congr fun n ↦ by
      rw [guilleraGoldenConjPiLiteralTerm_def, pow_eight_mul_div_two_pow_twelve_mul]

/-- The literally printed conjugate-companion series with $-45\sqrt{5}$ converges to a sum strictly
less than $-96 / \pi$. -/
theorem tsum_guilleraGoldenConjPiLiteralTerm_lt :
    (∑' n : ℕ, guilleraGoldenConjPiLiteralTerm n) < -96 / Real.pi := by
  set z : ℝ := Real.goldenRatio ^ 8 / 64
  obtain ⟨hz0, hz_lt, hz1⟩ := goldenRatio_pow_eight_div_sixty_four_bounds
  have hz_pos : 0 < z := hz0.trans hz_lt
  have hdiff_sum : Summable
      (fun n : ℕ ↦ 3 * Real.sqrt 5 * ((n : ℝ) * (((2 * n).choose n : ℝ) ^ 3 * (z / 64) ^ n))) :=
    (summable_mul_centralBinomCubeTerm (abs_lt.mpr ⟨by linarith, hz1⟩)).mul_left
      (3 * Real.sqrt 5)
  have hcongr : ∀ n : ℕ, guilleraGoldenConjPiLiteralTerm n =
      guilleraGoldenConjPiTerm n -
        3 * Real.sqrt 5 * ((n : ℝ) * (((2 * n).choose n : ℝ) ^ 3 * (z / 64) ^ n)) := fun n ↦ by
    rw [guilleraGoldenConjPiLiteralTerm_def, guilleraGoldenConjPiTerm_def,
      pow_eight_mul_div_two_pow_twelve_mul]
    dsimp only [z]; ring
  rw [tsum_congr hcongr, summable_guilleraGoldenConjPiTerm.tsum_sub hdiff_sum,
    tsum_guilleraGoldenConjPiTerm, tsum_mul_left]
  have hpos : 0 < 3 * Real.sqrt 5 *
      ∑' n : ℕ, (n : ℝ) * (((2 * n).choose n : ℝ) ^ 3 * (z / 64) ^ n) :=
    mul_pos (by positivity) (pos_tsum_mul_centralBinomCubeTerm hz_pos hz1)
  linarith

/-- Statement-discrepancy counterexample: the literally printed $-45\sqrt{5}$ conjugate-companion
series does not evaluate to $-96 / \pi$. -/
theorem tsum_guilleraGoldenConjPiLiteralTerm_ne :
    (∑' n : ℕ, guilleraGoldenConjPiLiteralTerm n) ≠ -96 / Real.pi :=
  ne_of_lt tsum_guilleraGoldenConjPiLiteralTerm_lt

/-- `HasSum` negation for the literally printed $-45\sqrt{5}$ conjugate-companion series against
$-96 / \pi$. -/
theorem not_hasSum_guilleraGoldenConjPiLiteralTerm :
    ¬ HasSum guilleraGoldenConjPiLiteralTerm (-96 / Real.pi) :=
  fun h ↦ tsum_guilleraGoldenConjPiLiteralTerm_ne h.tsum_eq

/-! ### 2. Guillera's rationalized Fibonacci--Lucas $1/\pi$ series -/

/-- Termwise decomposition of `ramanujanGoldenPiTerm n` into the rational Fibonacci--Lucas summands
`zudilinS1Term n` and `zudilinS2Term n`:
`ramanujanGoldenPiTerm n = (-zudilinS2Term n + √5 * zudilinS1Term n) / 2`. -/
theorem ramanujanGoldenPiTerm_eq_s1_s2 (n : ℕ) :
    ramanujanGoldenPiTerm n =
      (-(zudilinS2Term n : ℝ) + Real.sqrt 5 * (zudilinS1Term n : ℝ)) / 2 := by
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [ramanujanGoldenPiTerm_def, neg_one_div_goldenRatio_eq_goldenConj,
    goldenConj_pow_eq_fib_lucas, zudilinS1Term_def, zudilinS2Term_def]
  push_cast
  linear_combination
    -(((2 * n).choose n : ℝ) ^ 3 * (42 * (n : ℝ) + 5) * (Nat.fib (8 * n) : ℝ) /
        (2 * (2 : ℝ) ^ (12 * n))) * hs5

/-- Termwise decomposition of `guilleraGoldenConjPiTerm n` into the rational Fibonacci--Lucas
summands `zudilinS1Term n` and `zudilinS2Term n`:
`guilleraGoldenConjPiTerm n = (-zudilinS2Term n - √5 * zudilinS1Term n) / 2`. -/
theorem guilleraGoldenConjPiTerm_eq_s1_s2 (n : ℕ) :
    guilleraGoldenConjPiTerm n =
      (-(zudilinS2Term n : ℝ) - Real.sqrt 5 * (zudilinS1Term n : ℝ)) / 2 := by
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [guilleraGoldenConjPiTerm_def, goldenRatio_pow_eq_fib_lucas,
    zudilinS1Term_def, zudilinS2Term_def]
  push_cast
  linear_combination
    -(((2 * n).choose n : ℝ) ^ 3 * (42 * (n : ℝ) + 5) * (Nat.fib (8 * n) : ℝ) /
        (2 * (2 : ℝ) ^ (12 * n))) * hs5

/-- Rationalization identity expressing `zudilinS1Term n` as the difference of Ramanujan's
golden-ratio summand and Guillera's conjugate-companion summand divided by $\sqrt{5}$. -/
theorem zudilinS1Term_cast_eq_sub (n : ℕ) :
    (zudilinS1Term n : ℝ) =
      (ramanujanGoldenPiTerm n - guilleraGoldenConjPiTerm n) / Real.sqrt 5 := by
  have hs5 : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [ramanujanGoldenPiTerm_eq_s1_s2, guilleraGoldenConjPiTerm_eq_s1_s2]
  field_simp [hs5]
  ring

/-- Rationalization identity expressing `zudilinS2Term n` as the negated sum of Ramanujan's
golden-ratio summand and Guillera's conjugate-companion summand. -/
theorem zudilinS2Term_cast_eq_neg_add (n : ℕ) :
    (zudilinS2Term n : ℝ) = -(ramanujanGoldenPiTerm n + guilleraGoldenConjPiTerm n) := by
  rw [ramanujanGoldenPiTerm_eq_s1_s2, guilleraGoldenConjPiTerm_eq_s1_s2]
  ring

/-- **Guillera's first rational Fibonacci--Lucas series** (`HasSum` form): `(zudilinS1Term n : ℝ)`
sums unconditionally to $128 / (\pi \sqrt{5})$. -/
theorem hasSum_zudilinS1Term :
    HasSum (fun n : ℕ ↦ (zudilinS1Term n : ℝ)) (128 / (Real.pi * Real.sqrt 5)) := by
  have h := (hasSum_ramanujanGoldenPiTerm.sub hasSum_guilleraGoldenConjPiTerm).div_const
    (Real.sqrt 5)
  have hval : (32 / Real.pi - -96 / Real.pi) / Real.sqrt 5 = 128 / (Real.pi * Real.sqrt 5) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  rw [hval] at h
  exact h.congr_fun zudilinS1Term_cast_eq_sub

/-- Unconditional summability of `(zudilinS1Term n : ℝ)`. -/
theorem summable_zudilinS1Term : Summable (fun n : ℕ ↦ (zudilinS1Term n : ℝ)) :=
  hasSum_zudilinS1Term.summable

/-- `tsum` evaluation $\sum_{n=0}^\infty \mathrm{zudilinS1Term}(n) = 128 / (\pi \sqrt{5})$. -/
theorem tsum_zudilinS1Term :
    (∑' n : ℕ, (zudilinS1Term n : ℝ)) = 128 / (Real.pi * Real.sqrt 5) :=
  hasSum_zudilinS1Term.tsum_eq

/-- Convergence of the truncated Fibonacci--Lucas partial sums $S_1(N)$ to
$128 / (\pi \sqrt{5})$ as $N \to \infty$. -/
theorem tendsto_zudilinS1 :
    Filter.Tendsto (fun N : ℕ ↦ (zudilinS1 N : ℝ)) Filter.atTop
      (nhds (128 / (Real.pi * Real.sqrt 5))) := by
  have heq : (fun N : ℕ ↦ (zudilinS1 N : ℝ)) =
      fun N : ℕ ↦ ∑ n ∈ Finset.range N, (zudilinS1Term n : ℝ) :=
    funext fun N ↦ by rw [zudilinS1_def, Rat.cast_sum]
  rw [heq]
  exact hasSum_zudilinS1Term.tendsto_sum_nat

/-- Explicit inline `HasSum` form of Guillera's rational Fibonacci--Lucas series for
$128 / (\pi \sqrt{5})$:
$$\sum_{n=0}^\infty \binom{2n}{n}^3
  \frac{(-30 F_{8n} + 42 L_{8n})n + (F_{8n} + 5 L_{8n})}{2^{12n}}
  = \frac{128}{\pi \sqrt{5}}.$$ -/
theorem hasSum_guillera_fib_lucas_pi_sqrt_five :
    HasSum
      (fun n : ℕ ↦
        ((2 * n).choose n : ℝ) ^ 3 *
          (((-30 * (Nat.fib (8 * n) : ℝ) + 42 * (Nat.lucas (8 * n) : ℝ)) * (n : ℝ) +
              ((Nat.fib (8 * n) : ℝ) + 5 * (Nat.lucas (8 * n) : ℝ))) /
            (2 : ℝ) ^ (12 * n)))
      (128 / (Real.pi * Real.sqrt 5)) := by
  refine hasSum_zudilinS1Term.congr_fun fun n ↦ ?_
  rw [zudilinS1Term_def]
  push_cast
  ring

/-- Explicit inline `tsum` form of Guillera's rational Fibonacci--Lucas series for
$128 / (\pi \sqrt{5})$. -/
theorem tsum_guillera_fib_lucas_pi_sqrt_five :
    (∑' n : ℕ,
      ((2 * n).choose n : ℝ) ^ 3 *
        (((-30 * (Nat.fib (8 * n) : ℝ) + 42 * (Nat.lucas (8 * n) : ℝ)) * (n : ℝ) +
            ((Nat.fib (8 * n) : ℝ) + 5 * (Nat.lucas (8 * n) : ℝ))) /
          (2 : ℝ) ^ (12 * n))) =
      128 / (Real.pi * Real.sqrt 5) :=
  hasSum_guillera_fib_lucas_pi_sqrt_five.tsum_eq

/-- **Guillera's second rational Fibonacci--Lucas series** (`HasSum` form): `(zudilinS2Term n : ℝ)`
sums unconditionally to $64 / \pi$. -/
theorem hasSum_zudilinS2Term :
    HasSum (fun n : ℕ ↦ (zudilinS2Term n : ℝ)) (64 / Real.pi) := by
  have h := (hasSum_ramanujanGoldenPiTerm.add hasSum_guilleraGoldenConjPiTerm).neg
  have hval : -(32 / Real.pi + -96 / Real.pi) = 64 / Real.pi := by ring
  rw [hval] at h
  exact h.congr_fun zudilinS2Term_cast_eq_neg_add

/-- Unconditional summability of `(zudilinS2Term n : ℝ)`. -/
theorem summable_zudilinS2Term : Summable (fun n : ℕ ↦ (zudilinS2Term n : ℝ)) :=
  hasSum_zudilinS2Term.summable

/-- `tsum` evaluation $\sum_{n=0}^\infty \mathrm{zudilinS2Term}(n) = 64 / \pi$. -/
theorem tsum_zudilinS2Term :
    (∑' n : ℕ, (zudilinS2Term n : ℝ)) = 64 / Real.pi :=
  hasSum_zudilinS2Term.tsum_eq

/-- Convergence of the truncated Fibonacci--Lucas partial sums $S_2(N)$ to $64 / \pi$ as
$N \to \infty$. -/
theorem tendsto_zudilinS2 :
    Filter.Tendsto (fun N : ℕ ↦ (zudilinS2 N : ℝ)) Filter.atTop (nhds (64 / Real.pi)) := by
  have heq : (fun N : ℕ ↦ (zudilinS2 N : ℝ)) =
      fun N : ℕ ↦ ∑ n ∈ Finset.range N, (zudilinS2Term n : ℝ) :=
    funext fun N ↦ by rw [zudilinS2_def, Rat.cast_sum]
  rw [heq]
  exact hasSum_zudilinS2Term.tendsto_sum_nat

/-- Explicit inline `HasSum` form of Guillera's rational Fibonacci--Lucas series for $64 / \pi$:
$$\sum_{n=0}^\infty \binom{2n}{n}^3
  \frac{(210 F_{8n} - 30 L_{8n})n + (25 F_{8n} + L_{8n})}{2^{12n}}
  = \frac{64}{\pi}.$$ -/
theorem hasSum_guillera_fib_lucas_pi :
    HasSum
      (fun n : ℕ ↦
        ((2 * n).choose n : ℝ) ^ 3 *
          (((210 * (Nat.fib (8 * n) : ℝ) - 30 * (Nat.lucas (8 * n) : ℝ)) * (n : ℝ) +
              (25 * (Nat.fib (8 * n) : ℝ) + (Nat.lucas (8 * n) : ℝ))) /
            (2 : ℝ) ^ (12 * n)))
      (64 / Real.pi) := by
  refine hasSum_zudilinS2Term.congr_fun fun n ↦ ?_
  rw [zudilinS2Term_def]
  push_cast
  ring

/-- Explicit inline `tsum` form of Guillera's rational Fibonacci--Lucas series for $64 / \pi$. -/
theorem tsum_guillera_fib_lucas_pi :
    (∑' n : ℕ,
      ((2 * n).choose n : ℝ) ^ 3 *
        (((210 * (Nat.fib (8 * n) : ℝ) - 30 * (Nat.lucas (8 * n) : ℝ)) * (n : ℝ) +
            (25 * (Nat.fib (8 * n) : ℝ) + (Nat.lucas (8 * n) : ℝ))) /
          (2 : ℝ) ^ (12 * n))) =
      64 / Real.pi :=
  hasSum_guillera_fib_lucas_pi.tsum_eq

end Papers.arxiv_2602_06679
