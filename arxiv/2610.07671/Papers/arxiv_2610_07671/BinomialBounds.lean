module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Evan Conway and James Harbour,
"The Area Asymptotics of (sn,n)-Dyck Paths", arXiv:2610.07671 (v1),
https://arxiv.org/abs/2610.07671v1. Original paper copyright (c) 2026 Evan Conway
and James Harbour, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Convex.IntegralInequalities
import PaperLib.Probability.CentralLimitTheorem.BinomialLocal
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Large-$n$ Binomial Bounds and Fuss--Catalan Convolution Sum Asymptotics

This module establishes the non-asymptotic binomial bounds, log-convex beta-type kernel
integrals, Hermite--Hadamard quadrature estimates, and large-$n$ asymptotics for the
Fuss--Catalan convolution sum in Evan Conway and James Harbour,
*The Area Asymptotics of $(sn, n)$-Dyck Paths* (`arXiv:2610.07671v1`):

1. **Stănică's Binomial Bounds**: for all $s \ge 1$ and $n \ge 1$,
   $$\frac{1}{\sqrt{2\pi}} \sqrt{\frac{s + 1}{s}} \frac{1}{\sqrt{n}}
     \left(\frac{(s + 1)^{s + 1}}{s^s}\right)^n e^{-\frac{1}{8n}}
     < \binom{(s + 1)n}{n}
     < \frac{1}{\sqrt{2\pi}} \sqrt{\frac{s + 1}{s}} \frac{1}{\sqrt{n}}
     \left(\frac{(s + 1)^{s + 1}}{s^s}\right)^n.$$
2. **Convexity and Exact Beta-Type Integrals**: convexity of $x \mapsto x^{-p}(n - x)^{-q}$ on
   $(0, n)$ and on closed subintervals $[a, b] \subset (0, n)$ for $p, q > 0$, the exact arcsine
   integral $\int_t^{n - t} \frac{dx}{\sqrt{x(n - x)}} = 2\arcsin\sqrt{1 - \frac{t}{n}}
   - 2\arcsin\sqrt{\frac{t}{n}} = \pi - 4\arcsin\sqrt{\frac{t}{n}}$ for $0 < t \le \frac{n}{2}$,
   and the exact rational-radical integral
   $\int_{1/2}^{n - 1/2} \frac{dx}{(x(n - x))^{3/2}} = \frac{8(n - 1)}{n^2 \sqrt{2n - 1}}$
   for $n \ge 2$.
3. **Sharp Upper and Lower Bounds on the Convolution Sum**: for all $s \ge 1$ and $n \ge 2$,
   explicit two-sided bounds on
   $\sum_{k=0}^{n} \binom{(s + 1)k}{k} \binom{(s + 1)(n - k)}{n - k}$ with constants
   $\pi - \frac{5}{\sqrt{n}}$ and $\pi - \frac{2}{\sqrt{n}}$ plus the boundary term
   $2 \binom{(s + 1)n}{n}$.
4. **Large-$n$ Asymptotic Equivalence and Kotesovec's Conjecture**: as $n \to \infty$,
   $$\sum_{k=0}^{n} \binom{(s + 1)k}{k} \binom{(s + 1)(n - k)}{n - k}
     \sim \frac{1}{2} \frac{s + 1}{s} \left(\frac{(s + 1)^{s + 1}}{s^s}\right)^n,$$
   confirming Kotesovec's formula for $\sum_{k=0}^{n} \binom{mk}{k}\binom{m(n - k)}{n - k}$ for
   every $m \ge 2$.

## Main declarations

- `Papers.arxiv_2610_07671.stanica_choose_gt`, `Papers.arxiv_2610_07671.stanica_choose_lt`,
  `Papers.arxiv_2610_07671.stanica_choose_bounds`: Stănică's strict lower, upper, and combined
  non-asymptotic bounds on $\binom{(s + 1)n}{n}$ for $1 \le s$ and $1 \le n$.
- `Papers.arxiv_2610_07671.sum_choose_mul_choose_eq_sum_Ico_add_two_mul`: interior-boundary
  decomposition separating the $k = 0$ and $k = n$ summands of the Fuss--Catalan convolution sum.
- `Papers.arxiv_2610_07671.convexOn_Ioo_rpow_neg_mul_sub_rpow_neg`,
  `Papers.arxiv_2610_07671.convexOn_Icc_rpow_neg_mul_sub_rpow_neg`: convexity of
  $x \mapsto x^{-p}(n - x)^{-q}$ on $(0, n)$ and on $[a, b] \subset (0, n)$ for $p, q > 0$.
- `Papers.arxiv_2610_07671.integral_inv_sqrt_mul_sub_eq_sub_arcsin`,
  `Papers.arxiv_2610_07671.integral_inv_sqrt_mul_sub`,
  `Papers.arxiv_2610_07671.integral_inv_mul_sub_mul_sqrt_mul_sub`: exact evaluations of
  $\int_t^{n - t} \frac{dx}{\sqrt{x(n - x)}}$ and
  $\int_{1/2}^{n - 1/2} \frac{dx}{x(n - x)\sqrt{x(n - x)}}$.
- `Papers.arxiv_2610_07671.sum_choose_mul_choose_lt`,
  `Papers.arxiv_2610_07671.sum_choose_mul_choose_gt`: explicit strict upper and lower bounds on
  $\sum_{k=0}^{n} \binom{(s + 1)k}{k} \binom{(s + 1)(n - k)}{n - k}$ for $1 \le s$ and $2 \le n$.
- `Papers.arxiv_2610_07671.isEquivalent_sum_choose_mul_choose`,
  `Papers.arxiv_2610_07671.isEquivalent_sum_choose_mul_choose_kotesovec`: large-$n$ asymptotic
  equivalence for the Fuss--Catalan convolution sum and Kotesovec's $m \ge 2$ formulation.

## Source correspondence

- `\label{lem:stanica_bounds}`: `Papers.arxiv_2610_07671.stanica_choose_gt`,
  `Papers.arxiv_2610_07671.stanica_choose_lt`,
  `Papers.arxiv_2610_07671.stanica_choose_bounds`.
- `\label{eq:inner_sum}`, `\label{eq:inner_sum_rewritten}`:
  `Papers.arxiv_2610_07671.sum_choose_mul_choose_eq_sum_Ico_add_two_mul`.
- `\label{eq:hermite_hadamard}`, `\label{eq:arcsin_integral}`:
  `Papers.arxiv_2610_07671.convexOn_Ioo_rpow_neg_mul_sub_rpow_neg`,
  `Papers.arxiv_2610_07671.convexOn_Icc_rpow_neg_mul_sub_rpow_neg`,
  `Papers.arxiv_2610_07671.integral_inv_sqrt_mul_sub_eq_sub_arcsin`,
  `Papers.arxiv_2610_07671.integral_inv_sqrt_mul_sub`,
  `Papers.arxiv_2610_07671.integral_inv_mul_sub_mul_sqrt_mul_sub`.
- `\label{lem:inner_sum_upper_bound}`: `Papers.arxiv_2610_07671.sum_choose_mul_choose_lt`.
- `\label{lem:inner_sum_lower_bound}`: `Papers.arxiv_2610_07671.sum_choose_mul_choose_gt`.
- `\label{cor:inner_sum_asymp}`: `Papers.arxiv_2610_07671.isEquivalent_sum_choose_mul_choose`.
- `\label{rem:chess_guy_conjecture}`:
  `Papers.arxiv_2610_07671.isEquivalent_sum_choose_mul_choose_kotesovec`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_07671

open Filter MeasureTheory Set
open scoped Asymptotics Topology

/-! ### Stănică's Binomial Bounds -/

private noncomputable def stanicaMain (s n : ℕ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (((s : ℝ) + 1) / s) * (1 / Real.sqrt n) *
    (((s : ℝ) + 1) ^ (s + 1) / (s : ℝ) ^ s) ^ n

private noncomputable def stirlingRem (m : ℕ) : ℝ :=
  Real.log (Stirling.stirlingSeq m / Real.sqrt Real.pi)

private lemma stanicaMain_pos {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) :
    0 < stanicaMain s n := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpi : 0 < Real.pi := Real.pi_pos
  unfold stanicaMain
  positivity

private lemma stirlingSeq_pos_of_one_le {m : ℕ} (hm : 1 ≤ m) :
    0 < Stirling.stirlingSeq m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact Stirling.stirlingSeq'_pos k

private lemma stirlingRem_pos {m : ℕ} (hm : 1 ≤ m) : 0 < stirlingRem m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hsum := Stirling.log_stirlingSeq_sdiff_hasSum k
  let term : ℕ → ℝ := fun j ↦
    (1 : ℝ) / (2 * ↑(j + 1) + 1) * ((1 / (2 * ↑(k + 1) + 1)) ^ 2) ^ (j + 1)
  have hterm_nn : ∀ j ∉ ({0} : Finset ℕ), 0 ≤ term j := fun j _ ↦ by
    dsimp only [term]; positivity
  have hle : ∑ j ∈ ({0} : Finset ℕ), term j ≤
      Real.log (Stirling.stirlingSeq (k + 1)) - Real.log (Stirling.stirlingSeq (k + 2)) :=
    sum_le_hasSum ({0} : Finset ℕ) hterm_nn hsum
  rw [Finset.sum_singleton] at hle
  have ht0_pos : 0 < term 0 := by dsimp only [term]; positivity
  have hdiff_pos :
      0 < Real.log (Stirling.stirlingSeq (k + 1)) - Real.log (Stirling.stirlingSeq (k + 2)) :=
    lt_of_lt_of_le ht0_pos hle
  have hnn2 : 0 ≤ stirlingRem (k + 2) :=
    Stirling.log_stirlingSeq_div_sqrt_pi_nonneg (by omega)
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hs1_ne : Stirling.stirlingSeq (k + 1) ≠ 0 := (Stirling.stirlingSeq'_pos k).ne'
  have hs2_ne : Stirling.stirlingSeq (k + 2) ≠ 0 := (Stirling.stirlingSeq'_pos (k + 1)).ne'
  unfold stirlingRem at hnn2 ⊢
  rw [Real.log_div hs2_ne hpi_ne] at hnn2
  rw [Real.log_div hs1_ne hpi_ne]
  linarith

private lemma stirlingRem_antitone {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hle : m₁ ≤ m₂) :
    stirlingRem m₂ ≤ stirlingRem m₁ := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hm₁
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' (hm₁.trans hle)
  have hab : a ≤ b := by omega
  have hant : Real.log (Stirling.stirlingSeq (b + 1)) ≤
      Real.log (Stirling.stirlingSeq (a + 1)) :=
    Stirling.log_stirlingSeq'_antitone hab
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have ha_ne : Stirling.stirlingSeq (a + 1) ≠ 0 := (Stirling.stirlingSeq'_pos a).ne'
  have hb_ne : Stirling.stirlingSeq (b + 1) ≠ 0 := (Stirling.stirlingSeq'_pos b).ne'
  unfold stirlingRem
  rw [Real.log_div hb_ne hpi_ne, Real.log_div ha_ne hpi_ne]
  linarith

private lemma factorial_eq_stirlingSeq_mul {m : ℕ} (hm : 1 ≤ m) :
    (m.factorial : ℝ) =
      Real.sqrt Real.pi * Real.exp (stirlingRem m) *
        Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hst_pos : 0 < Stirling.stirlingSeq m := stirlingSeq_pos_of_one_le hm
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hexp : Real.sqrt Real.pi * Real.exp (stirlingRem m) = Stirling.stirlingSeq m := by
    unfold stirlingRem
    rw [Real.exp_log (div_pos hst_pos hpi_pos), mul_div_cancel₀ _ hpi_pos.ne']
  rw [hexp, Stirling.stirlingSeq]
  have hden_pos : 0 < Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m := by positivity
  rw [mul_assoc, div_mul_cancel₀ _ hden_pos.ne']

private lemma choose_succ_mul_eq_stanicaMain_mul_exp {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) :
    (((s + 1) * n).choose n : ℝ) =
      stanicaMain s n *
        Real.exp (stirlingRem ((s + 1) * n) - stirlingRem n - stirlingRem (s * n)) := by
  have hsn : 1 ≤ s * n := Nat.mul_pos hs hn
  have hssn : 1 ≤ (s + 1) * n := Nat.mul_pos (by omega) hn
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hchoose_nat : ((s + 1) * n).choose n * n.factorial * (s * n).factorial =
      ((s + 1) * n).factorial := by
    have hadd : (s + 1) * n = s * n + n := by ring
    rw [hadd, mul_right_comm _ n.factorial (s * n).factorial]
    exact Nat.add_choose_mul_factorial_mul_factorial (s * n) n
  have hchoose_real :
      (((s + 1) * n).choose n : ℝ) * (n.factorial : ℝ) * ((s * n).factorial : ℝ) =
        (((s + 1) * n).factorial : ℝ) := by
    exact_mod_cast hchoose_nat
  have hnfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hsnfac_ne : ((s * n).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (s * n))
  have hdiv : (((s + 1) * n).choose n : ℝ) =
      (((s + 1) * n).factorial : ℝ) / ((n.factorial : ℝ) * ((s * n).factorial : ℝ)) := by
    rw [eq_div_iff (mul_ne_zero hnfac_ne hsnfac_ne)]
    linarith
  rw [hdiv, factorial_eq_stirlingSeq_mul hssn, factorial_eq_stirlingSeq_mul hn,
    factorial_eq_stirlingSeq_mul hsn]
  have hsqrt_num : Real.sqrt (2 * (((s + 1) * n : ℕ) : ℝ)) =
      Real.sqrt ((s : ℝ) + 1) * Real.sqrt (2 * (n : ℝ)) := by
    have hcast : (2 : ℝ) * (((s + 1) * n : ℕ) : ℝ) = ((s : ℝ) + 1) * (2 * (n : ℝ)) := by
      push_cast; ring
    rw [hcast, Real.sqrt_mul (by positivity)]
  have hsqrt_den : Real.sqrt (2 * ((s * n : ℕ) : ℝ)) =
      Real.sqrt 2 * Real.sqrt (s : ℝ) * Real.sqrt (n : ℝ) := by
    have hcast : (2 : ℝ) * ((s * n : ℕ) : ℝ) = 2 * (s : ℝ) * (n : ℝ) := by push_cast; ring
    rw [hcast, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have hpow_num : ((((s + 1) * n : ℕ) : ℝ) / Real.exp 1) ^ ((s + 1) * n) =
      (((s : ℝ) + 1) ^ (s + 1) * (n : ℝ) ^ (s + 1)) ^ n / (Real.exp 1) ^ ((s + 1) * n) := by
    rw [div_pow]
    congr 1
    rw [pow_mul, ← mul_pow]
    push_cast
    ring
  have hpow_den :
      ((n : ℝ) / Real.exp 1) ^ n * (((s * n : ℕ) : ℝ) / Real.exp 1) ^ (s * n) =
        ((s : ℝ) ^ s * (n : ℝ) ^ (s + 1)) ^ n / (Real.exp 1) ^ ((s + 1) * n) := by
    rw [div_pow, div_pow, div_mul_div_comm]
    congr 1
    · rw [pow_mul, ← mul_pow]
      congr 1
      rw [pow_succ]
      push_cast
      rw [mul_pow]
      ring
    · rw [← pow_add]
      congr 1
      ring
  have hsqrt_pi2 : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by positivity) Real.pi
  have hsqrt_s : Real.sqrt (((s : ℝ) + 1) / (s : ℝ)) =
      Real.sqrt ((s : ℝ) + 1) / Real.sqrt (s : ℝ) :=
    Real.sqrt_div (by positivity) (s : ℝ)
  have hexp_comb :
      Real.exp (stirlingRem ((s + 1) * n)) /
          (Real.exp (stirlingRem n) * Real.exp (stirlingRem (s * n))) =
        Real.exp (stirlingRem ((s + 1) * n) - stirlingRem n - stirlingRem (s * n)) := by
    rw [← Real.exp_add, ← Real.exp_sub, sub_sub]
  unfold stanicaMain
  rw [hsqrt_num, hsqrt_den, hsqrt_pi2, hsqrt_s]
  have hp1 :
      Real.sqrt Real.pi * Real.exp (stirlingRem ((s + 1) * n)) *
        (Real.sqrt ((s : ℝ) + 1) * Real.sqrt (2 * (n : ℝ))) *
        ((((s + 1) * n : ℕ) : ℝ) / Real.exp 1) ^ ((s + 1) * n) /
      (Real.sqrt Real.pi * Real.exp (stirlingRem n) * Real.sqrt (2 * (n : ℝ)) *
        ((n : ℝ) / Real.exp 1) ^ n *
        (Real.sqrt Real.pi * Real.exp (stirlingRem (s * n)) *
          (Real.sqrt 2 * Real.sqrt (s : ℝ) * Real.sqrt (n : ℝ)) *
          (((s * n : ℕ) : ℝ) / Real.exp 1) ^ (s * n))) =
      (Real.sqrt ((s : ℝ) + 1) /
        (Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt (s : ℝ) * Real.sqrt (n : ℝ))) *
      (((((s + 1) * n : ℕ) : ℝ) / Real.exp 1) ^ ((s + 1) * n) /
        (((n : ℝ) / Real.exp 1) ^ n * (((s * n : ℕ) : ℝ) / Real.exp 1) ^ (s * n))) *
      (Real.exp (stirlingRem ((s + 1) * n)) /
        (Real.exp (stirlingRem n) * Real.exp (stirlingRem (s * n)))) := by
    have hsq_pi_ne : Real.sqrt Real.pi ≠ 0 := by positivity
    have hsq_2n_ne : Real.sqrt (2 * (n : ℝ)) ≠ 0 := by positivity
    have hsq2_ne : Real.sqrt 2 ≠ 0 := by positivity
    have hsqs_ne : Real.sqrt (s : ℝ) ≠ 0 := by positivity
    have hsqn_ne : Real.sqrt (n : ℝ) ≠ 0 := by positivity
    have hexp_n_ne : Real.exp (stirlingRem n) ≠ 0 := by positivity
    have hexp_sn_ne : Real.exp (stirlingRem (s * n)) ≠ 0 := by positivity
    have hpn_ne : ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := by positivity
    have hpsn_ne : (((s * n : ℕ) : ℝ) / Real.exp 1) ^ (s * n) ≠ 0 := by positivity
    field_simp [hsq_pi_ne, hsq_2n_ne, hsq2_ne, hsqs_ne, hsqn_ne, hexp_n_ne, hexp_sn_ne,
      hpn_ne, hpsn_ne]
  rw [hp1, hpow_num, hpow_den, hexp_comb]
  have hexp_ne : (Real.exp 1) ^ ((s + 1) * n) ≠ 0 := by positivity
  have hn_pow_ne : ((n : ℝ) ^ (s + 1)) ^ n ≠ 0 := by positivity
  have hpow_simp :
      ((((s : ℝ) + 1) ^ (s + 1) * (n : ℝ) ^ (s + 1)) ^ n / (Real.exp 1) ^ ((s + 1) * n)) /
        ((((s : ℝ) ^ s * (n : ℝ) ^ (s + 1)) ^ n) / (Real.exp 1) ^ ((s + 1) * n)) =
      (((s : ℝ) + 1) ^ (s + 1) / (s : ℝ) ^ s) ^ n := by
    rw [div_div_div_cancel_right₀ hexp_ne, mul_pow, mul_pow,
      mul_div_mul_right _ _ hn_pow_ne, ← div_pow]
  rw [hpow_simp]
  ring

private noncomputable def centralBinomSeq (n : ℕ) : ℝ :=
  (((2 * n).choose n : ℝ) * Real.sqrt (Real.pi * (n : ℝ)) / (4 : ℝ) ^ n) *
    Real.exp (1 / (8 * (n : ℝ)))

private lemma centralBinom_succ_mul (n : ℕ) :
    ((2 * (n + 1)).choose (n + 1)) * (n + 1) = 2 * (2 * n + 1) * (2 * n).choose n := by
  have h1 : ((2 * (n + 1)).choose (n + 1)) * (n + 1).factorial * (n + 1).factorial =
      (2 * (n + 1)).factorial := by
    have heq : 2 * (n + 1) = (n + 1) + (n + 1) := by omega
    rw [heq]
    exact Nat.add_choose_mul_factorial_mul_factorial (n + 1) (n + 1)
  have h2 : ((2 * n).choose n) * n.factorial * n.factorial = (2 * n).factorial := by
    have heq : 2 * n = n + n := by omega
    rw [heq]
    exact Nat.add_choose_mul_factorial_mul_factorial n n
  have hfac2 : (2 * (n + 1)).factorial = 2 * (n + 1) * (2 * n + 1) * (2 * n).factorial := by
    have heq : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [heq, Nat.factorial_succ, Nat.factorial_succ]
    ring
  rw [← h2] at hfac2
  rw [Nat.factorial_succ] at h1
  have hprod : ((2 * (n + 1)).choose (n + 1) * (n + 1)) * ((n + 1) * n.factorial * n.factorial) =
      (2 * (2 * n + 1) * (2 * n).choose n) * ((n + 1) * n.factorial * n.factorial) := by
    linarith
  have hpos : 0 < (n + 1) * n.factorial * n.factorial :=
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos n) (Nat.factorial_pos n)) (Nat.factorial_pos n)
  exact Nat.eq_of_mul_eq_mul_right hpos hprod

private lemma centralBinomSeq_succ_lt {n : ℕ} (hn : 1 ≤ n) :
    centralBinomSeq (n + 1) < centralBinomSeq n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hc_pos : (0 : ℝ) < ((2 * n).choose n : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hc1_pos : (0 : ℝ) < ((2 * (n + 1)).choose (n + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hv_pos : 0 < centralBinomSeq n := by unfold centralBinomSeq; positivity
  have hv1_pos : 0 < centralBinomSeq (n + 1) := by unfold centralBinomSeq; positivity
  have hstep_real : (((2 * (n + 1)).choose (n + 1) : ℝ)) * ((n : ℝ) + 1) =
      2 * (2 * (n : ℝ) + 1) * (((2 * n).choose n : ℝ)) := by
    exact_mod_cast centralBinom_succ_mul n
  have hchoose_div : (((2 * (n + 1)).choose (n + 1) : ℝ)) / (((2 * n).choose n : ℝ)) =
      2 * (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) := by
    rw [div_eq_div_iff hc_pos.ne' hn1_pos.ne']
    linarith
  have hratio : centralBinomSeq (n + 1) / centralBinomSeq n =
      ((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) *
        (Real.sqrt (Real.pi * ((n : ℝ) + 1)) / Real.sqrt (Real.pi * (n : ℝ))) *
        Real.exp (-1 / (8 * (n : ℝ) * ((n : ℝ) + 1))) := by
    unfold centralBinomSeq
    push_cast
    rw [pow_succ]
    have hexp :
        Real.exp (1 / (8 * ((n : ℝ) + 1))) / Real.exp (1 / (8 * (n : ℝ))) =
          Real.exp (-1 / (8 * (n : ℝ) * ((n : ℝ) + 1))) := by
      rw [← Real.exp_sub]
      congr 1
      field_simp [hn_pos.ne', hn1_pos.ne']
      ring
    have halg :
        ((((2 * (n + 1)).choose (n + 1) : ℝ) * Real.sqrt (Real.pi * ((n : ℝ) + 1)) /
            ((4 : ℝ) ^ n * 4)) * Real.exp (1 / (8 * ((n : ℝ) + 1)))) /
          ((((2 * n).choose n : ℝ) * Real.sqrt (Real.pi * (n : ℝ)) / (4 : ℝ) ^ n) *
            Real.exp (1 / (8 * (n : ℝ)))) =
        ((((2 * (n + 1)).choose (n + 1) : ℝ) / ((2 * n).choose n : ℝ)) / 4) *
          (Real.sqrt (Real.pi * ((n : ℝ) + 1)) / Real.sqrt (Real.pi * (n : ℝ))) *
          (Real.exp (1 / (8 * ((n : ℝ) + 1))) / Real.exp (1 / (8 * (n : ℝ)))) := by
      have h4_ne : (4 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [hc_pos.ne', h4_ne]
    rw [halg, hchoose_div, hexp]
    have hsq_n_ne : Real.sqrt (Real.pi * (n : ℝ)) ≠ 0 := by positivity
    field_simp [hn1_pos.ne', hsq_n_ne]
    ring
  have hsq : (centralBinomSeq (n + 1) / centralBinomSeq n) ^ 2 =
      (1 + 1 / (4 * (n : ℝ) * ((n : ℝ) + 1))) *
        Real.exp (-(1 / (4 * (n : ℝ) * ((n : ℝ) + 1)))) := by
    rw [hratio]
    simp_rw [mul_pow, div_pow]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
    congr 1
    · field_simp [hpi_pos.ne', hn_pos.ne', hn1_pos.ne']
      ring
    · congr 1
      push_cast
      field_simp [hn_pos.ne', hn1_pos.ne']
      ring
  set t : ℝ := 1 / (4 * (n : ℝ) * ((n : ℝ) + 1))
  have ht_pos : 0 < t := by positivity
  have hsq_lt : (centralBinomSeq (n + 1) / centralBinomSeq n) ^ 2 < 1 := by
    rw [hsq]
    have hexp_lt : 1 + t < Real.exp t := by linarith [Real.add_one_lt_exp ht_pos.ne']
    calc (1 + t) * Real.exp (-t)
        < Real.exp t * Real.exp (-t) := mul_lt_mul_of_pos_right hexp_lt (Real.exp_pos (-t))
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hdiv_pos : 0 < centralBinomSeq (n + 1) / centralBinomSeq n := div_pos hv1_pos hv_pos
  have hdiv_lt : centralBinomSeq (n + 1) / centralBinomSeq n < 1 := by
    nlinarith
  exact (div_lt_one hv_pos).mp hdiv_lt

private lemma centralBinomSeq_add_le {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    centralBinomSeq (n + m) ≤ centralBinomSeq n := by
  induction m with
  | zero => simp
  | succ m ihm =>
    exact (centralBinomSeq_succ_lt (by omega : 1 ≤ n + m)).le.trans ihm

private lemma stanicaMain_one {m : ℕ} (hm : 1 ≤ m) :
    stanicaMain 1 m = (4 : ℝ) ^ m / Real.sqrt (Real.pi * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  unfold stanicaMain
  push_cast
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2) Real.pi,
    Real.sqrt_mul hpi_pos.le (m : ℝ)]
  have h2 : ((1 : ℝ) + 1) / 1 = 2 := by norm_num
  have h4 : ((1 : ℝ) + 1) ^ (1 + 1) / (1 : ℝ) ^ 1 = 4 := by norm_num
  rw [h2, h4]
  field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr hpi_pos).ne',
    (Real.sqrt_pos.mpr hm_pos).ne']

private lemma exp_neg_inv_le_centralBinomSeq {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (-1 / (24 * (m : ℝ))) ≤ centralBinomSeq m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hchoose := choose_succ_mul_eq_stanicaMain_mul_exp (le_rfl : 1 ≤ 1) hm
  have hmain1 := stanicaMain_one hm
  have hv_eq : centralBinomSeq m =
      Real.exp (stirlingRem (2 * m) - 2 * stirlingRem m + 1 / (8 * (m : ℝ))) := by
    unfold centralBinomSeq
    have h11 : (1 + 1) * m = 2 * m := by ring
    have h1m : 1 * m = m := one_mul m
    rw [h11, h1m, hmain1] at hchoose
    rw [hchoose]
    have h4_ne : (4 : ℝ) ^ m ≠ 0 := by positivity
    have hsq_ne : Real.sqrt (Real.pi * (m : ℝ)) ≠ 0 := by positivity
    have hcancel :
        ((4 : ℝ) ^ m / Real.sqrt (Real.pi * (m : ℝ)) *
          Real.exp (stirlingRem (2 * m) - stirlingRem m - stirlingRem m)) *
          Real.sqrt (Real.pi * (m : ℝ)) / (4 : ℝ) ^ m =
          Real.exp (stirlingRem (2 * m) - 2 * stirlingRem m) := by
      have hsub : stirlingRem (2 * m) - stirlingRem m - stirlingRem m =
          stirlingRem (2 * m) - 2 * stirlingRem m := by ring
      rw [hsub]
      field_simp [h4_ne, hsq_ne]
    rw [hcancel, ← Real.exp_add]
  rw [hv_eq]
  apply Real.exp_le_exp.mpr
  have hr2m : 0 ≤ stirlingRem (2 * m) :=
    Stirling.log_stirlingSeq_div_sqrt_pi_nonneg (by omega)
  have hrm : stirlingRem m ≤ 1 / (12 * (m : ℝ)) :=
    Stirling.log_stirlingSeq_div_sqrt_pi_le hm
  have hcomb : -2 * (1 / (12 * (m : ℝ))) + 1 / (8 * (m : ℝ)) = -1 / (24 * (m : ℝ)) := by
    field_simp [hm_pos.ne']
    ring
  linarith

private lemma one_lt_centralBinomSeq {n : ℕ} (hn : 1 ≤ n) : 1 < centralBinomSeq n := by
  have hstep : centralBinomSeq (n + 1) < centralBinomSeq n := centralBinomSeq_succ_lt hn
  suffices hle : 1 ≤ centralBinomSeq (n + 1) from lt_of_le_of_lt hle hstep
  by_contra hlt
  push Not at hlt
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hc1_pos : (0 : ℝ) < ((2 * (n + 1)).choose (n + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hv_pos : 0 < centralBinomSeq (n + 1) := by unfold centralBinomSeq; positivity
  have hlog_neg : Real.log (centralBinomSeq (n + 1)) < 0 := Real.log_neg hv_pos hlt
  set δ : ℝ := -Real.log (centralBinomSeq (n + 1))
  have hδ_pos : 0 < δ := neg_pos.mpr hlog_neg
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (24 * δ))
  have hN_gt : 1 / (24 * δ) < ((n + 1 + m : ℕ) : ℝ) := by
    have hle_m : (m : ℝ) ≤ ((n + 1 + m : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left m (n + 1)
    linarith
  have hN_pos : (0 : ℝ) < ((n + 1 + m : ℕ) : ℝ) := by positivity
  have hinv_lt : 1 / (24 * ((n + 1 + m : ℕ) : ℝ)) < δ := by
    rw [div_lt_iff₀ (by positivity)]
    have hmul := mul_lt_mul_of_pos_left hN_gt (mul_pos (by norm_num : (0 : ℝ) < 24) hδ_pos)
    have hcancel : 24 * δ * (1 / (24 * δ)) = 1 := by field_simp [hδ_pos.ne']
    linarith
  have hexp_gt : centralBinomSeq (n + 1) < Real.exp (-1 / (24 * ((n + 1 + m : ℕ) : ℝ))) := by
    rw [← Real.exp_log hv_pos]
    apply Real.exp_lt_exp.mpr
    have hneg : -δ < -1 / (24 * ((n + 1 + m : ℕ) : ℝ)) := by
      rw [neg_div]; linarith
    simpa [δ] using hneg
  have hlow := exp_neg_inv_le_centralBinomSeq (by omega : 1 ≤ n + 1 + m)
  have hmono := centralBinomSeq_add_le (by omega : 1 ≤ n + 1) m
  linarith

/-- **Stănică's Binomial Lower Bound**: for all integers $s \ge 1$ and $n \ge 1$,
$$\frac{1}{\sqrt{2\pi}} \sqrt{\frac{s + 1}{s}} \frac{1}{\sqrt{n}}
  \left(\frac{(s + 1)^{s + 1}}{s^s}\right)^n e^{-\frac{1}{8n}} < \binom{(s + 1)n}{n}.$$ -/
theorem stanica_choose_gt {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) :
    (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (((s : ℝ) + 1) / s) * (1 / Real.sqrt n) *
        (((s : ℝ) + 1) ^ (s + 1) / (s : ℝ) ^ s) ^ n *
        Real.exp (-1 / (8 * (n : ℝ))) <
      (((s + 1) * n).choose n : ℝ) := by
  rcases eq_or_lt_of_le hs with rfl | hs2
  · have hv := one_lt_centralBinomSeq hn
    unfold centralBinomSeq at hv
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have h11 : (1 + 1) * n = 2 * n := by ring
    change stanicaMain 1 n * Real.exp (-1 / (8 * (n : ℝ))) < _
    rw [h11, stanicaMain_one hn]
    have hexp_pos : 0 < Real.exp (1 / (8 * (n : ℝ))) := Real.exp_pos _
    have hfac_pos : 0 < (4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ)) := by positivity
    have hmul := mul_lt_mul_of_pos_left hv (mul_pos hfac_pos (Real.exp_pos (-1 / (8 * (n : ℝ)))))
    have hrhs :
        (4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ)) * Real.exp (-1 / (8 * (n : ℝ))) *
          ((((2 * n).choose n : ℝ) * Real.sqrt (Real.pi * (n : ℝ)) / (4 : ℝ) ^ n) *
            Real.exp (1 / (8 * (n : ℝ)))) =
        (((2 * n).choose n : ℝ)) := by
      have hexp_cancel : Real.exp (-1 / (8 * (n : ℝ))) * Real.exp (1 / (8 * (n : ℝ))) = 1 := by
        rw [← Real.exp_add]
        have hzero : -1 / (8 * (n : ℝ)) + 1 / (8 * (n : ℝ)) = 0 := by ring
        rw [hzero, Real.exp_zero]
      have h4_ne : (4 : ℝ) ^ n ≠ 0 := by positivity
      have hsq_ne : Real.sqrt (Real.pi * (n : ℝ)) ≠ 0 := by positivity
      calc (4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ)) * Real.exp (-1 / (8 * (n : ℝ))) *
            ((((2 * n).choose n : ℝ) * Real.sqrt (Real.pi * (n : ℝ)) / (4 : ℝ) ^ n) *
              Real.exp (1 / (8 * (n : ℝ))))
          = (((4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ))) *
              (((2 * n).choose n : ℝ) * Real.sqrt (Real.pi * (n : ℝ)) / (4 : ℝ) ^ n)) *
              (Real.exp (-1 / (8 * (n : ℝ))) * Real.exp (1 / (8 * (n : ℝ)))) := by ring
        _ = (((2 * n).choose n : ℝ)) * 1 := by
          rw [hexp_cancel]; congr 1; field_simp [h4_ne, hsq_ne]
        _ = (((2 * n).choose n : ℝ)) := mul_one _
    rw [mul_one, hrhs] at hmul
    exact hmul
  · have hs_ge2 : 2 ≤ s := hs2
    rw [choose_succ_mul_eq_stanicaMain_mul_exp hs hn]
    change stanicaMain s n * Real.exp (-1 / (8 * (n : ℝ))) < _
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (stanicaMain_pos hs hn)
    have hr1 : 0 < stirlingRem ((s + 1) * n) := stirlingRem_pos (Nat.mul_pos (by omega) hn)
    have hrn : stirlingRem n ≤ 1 / (12 * (n : ℝ)) := Stirling.log_stirlingSeq_div_sqrt_pi_le hn
    have hrsn : stirlingRem (s * n) ≤ 1 / (24 * (n : ℝ)) := by
      have hle12 := Stirling.log_stirlingSeq_div_sqrt_pi_le (Nat.mul_pos hs hn)
      have hden : 24 * (n : ℝ) ≤ 12 * ((s * n : ℕ) : ℝ) := by
        push_cast
        have hs_real : (2 : ℝ) ≤ (s : ℝ) := Nat.ofNat_le_cast.mpr hs_ge2
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      exact hle12.trans (one_div_le_one_div_of_le (by positivity) hden)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hcomb : -(1 / (12 * (n : ℝ))) - 1 / (24 * (n : ℝ)) = -1 / (8 * (n : ℝ)) := by
      field_simp [hn_pos.ne']
      ring
    linarith

/-- **Stănică's Binomial Upper Bound**: for all integers $s \ge 1$ and $n \ge 1$,
$$\binom{(s + 1)n}{n} <
  \frac{1}{\sqrt{2\pi}} \sqrt{\frac{s + 1}{s}} \frac{1}{\sqrt{n}}
  \left(\frac{(s + 1)^{s + 1}}{s^s}\right)^n.$$ -/
theorem stanica_choose_lt {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) :
    (((s + 1) * n).choose n : ℝ) <
      (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (((s : ℝ) + 1) / s) * (1 / Real.sqrt n) *
        (((s : ℝ) + 1) ^ (s + 1) / (s : ℝ) ^ s) ^ n := by
  rw [choose_succ_mul_eq_stanicaMain_mul_exp hs hn]
  change _ < stanicaMain s n
  have hmain_pos : 0 < stanicaMain s n := stanicaMain_pos hs hn
  have hr_le : stirlingRem ((s + 1) * n) ≤ stirlingRem (s * n) :=
    stirlingRem_antitone (Nat.mul_pos hs hn) (Nat.mul_le_mul_right n (Nat.le_succ s))
  have hrn_pos : 0 < stirlingRem n := stirlingRem_pos hn
  have hexp_lt :
      Real.exp (stirlingRem ((s + 1) * n) - stirlingRem n - stirlingRem (s * n)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  calc stanicaMain s n *
        Real.exp (stirlingRem ((s + 1) * n) - stirlingRem n - stirlingRem (s * n))
      < stanicaMain s n * 1 := mul_lt_mul_of_pos_left hexp_lt hmain_pos
    _ = stanicaMain s n := mul_one _

/-- **Stănică's Two-Sided Binomial Bounds**: for all integers $s \ge 1$ and $n \ge 1$,
$$\frac{1}{\sqrt{2\pi}} \sqrt{\frac{s + 1}{s}} \frac{1}{\sqrt{n}}
  \left(\frac{(s + 1)^{s + 1}}{s^s}\right)^n e^{-\frac{1}{8n}}
  < \binom{(s + 1)n}{n}
  < \frac{1}{\sqrt{2\pi}} \sqrt{\frac{s + 1}{s}} \frac{1}{\sqrt{n}}
  \left(\frac{(s + 1)^{s + 1}}{s^s}\right)^n.$$ -/
theorem stanica_choose_bounds {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) :
    (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (((s : ℝ) + 1) / s) * (1 / Real.sqrt n) *
        (((s : ℝ) + 1) ^ (s + 1) / (s : ℝ) ^ s) ^ n *
        Real.exp (-1 / (8 * (n : ℝ))) <
      (((s + 1) * n).choose n : ℝ) ∧
    (((s + 1) * n).choose n : ℝ) <
      (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (((s : ℝ) + 1) / s) * (1 / Real.sqrt n) *
        (((s : ℝ) + 1) ^ (s + 1) / (s : ℝ) ^ s) ^ n :=
  ⟨stanica_choose_gt hs hn, stanica_choose_lt hs hn⟩

/-- Separating out the boundary indices $k = 0$ and $k = n$ rewrites the Fuss--Catalan convolution
sum for $n \ge 1$ as the interior sum over $1 \le k < n$ plus $2 \binom{(s + 1)n}{n}$. -/
theorem sum_choose_mul_choose_eq_sum_Ico_add_two_mul (s : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.range (n + 1),
        (((s + 1) * k).choose k : ℝ) * (((s + 1) * (n - k)).choose (n - k) : ℝ)) =
      (∑ k ∈ Finset.Ico 1 n,
        (((s + 1) * k).choose k : ℝ) * (((s + 1) * (n - k)).choose (n - k) : ℝ)) +
      2 * (((s + 1) * n).choose n : ℝ) := by
  rw [Finset.sum_range_succ]
  have hrange : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hnotMem : (0 : ℕ) ∉ Finset.Ico 1 n := by simp
  rw [hrange, Finset.sum_insert hnotMem]
  simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, Nat.sub_self,
    mul_one]
  ring

/-! ### Log-Convexity, Beta-Type Integrals, and Hermite--Hadamard Quadrature -/

/-- For any real exponents $p > 0$ and $q > 0$ and any $n \in \mathbb{R}$, the beta-type kernel
$x \mapsto x^{-p}(n - x)^{-q}$ is convex on the open interval $(0, n)$. -/
theorem convexOn_Ioo_rpow_neg_mul_sub_rpow_neg (n : ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ConvexOn ℝ (Ioo 0 n) (fun x ↦ x ^ (-p) * (n - x) ^ (-q)) := by
  let g : ℝ → ℝ := fun x ↦ -p * Real.log x - q * Real.log (n - x)
  let g' : ℝ → ℝ := fun x ↦ -p * x⁻¹ + q * (n - x)⁻¹
  let g'' : ℝ → ℝ := fun x ↦ p / x ^ 2 + q / (n - x) ^ 2
  have hg_deriv : ∀ x ∈ Ioo 0 n, HasDerivAt g (g' x) x := fun x hx ↦ by
    have hx_ne : x ≠ 0 := hx.1.ne'
    have hnx_ne : n - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    have hd1 : HasDerivAt (fun y : ℝ ↦ -p * Real.log y) (-p * x⁻¹) x :=
      (Real.hasDerivAt_log hx_ne).const_mul (-p)
    have hd_sub : HasDerivAt (fun y : ℝ ↦ n - y) (-1) x :=
      (hasDerivAt_id' x).const_sub n
    have hd2 : HasDerivAt (fun y : ℝ ↦ q * Real.log (n - y)) (-q * (n - x)⁻¹) x := by
      have hlog := (hd_sub.log hnx_ne).const_mul q
      exact hlog.congr_deriv (by ring)
    exact (hd1.sub hd2).congr_deriv (by dsimp only [g']; ring)
  have hg'_deriv : ∀ x ∈ Ioo 0 n, HasDerivAt g' (g'' x) x := fun x hx ↦ by
    have hx_ne : x ≠ 0 := hx.1.ne'
    have hnx_ne : n - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    have hd1 : HasDerivAt (fun y : ℝ ↦ -p * y⁻¹) (p / x ^ 2) x :=
      ((hasDerivAt_inv hx_ne).const_mul (-p)).congr_deriv (by ring)
    have hd_sub : HasDerivAt (fun y : ℝ ↦ n - y) (-1) x :=
      (hasDerivAt_id' x).const_sub n
    have hd2 : HasDerivAt (fun y : ℝ ↦ q * (n - y)⁻¹) (q / (n - x) ^ 2) x :=
      ((hd_sub.inv hnx_ne).const_mul q).congr_deriv (by ring)
    exact hd1.add hd2
  have hg_conv : ConvexOn ℝ (Ioo 0 n) g := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (f' := g') (f'' := g'') (convex_Ioo 0 n)
      (fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt) ?_ ?_ ?_
    · intro x hx
      rw [isOpen_Ioo.interior_eq] at hx ⊢
      exact (hg_deriv x hx).hasDerivWithinAt
    · intro x hx
      rw [isOpen_Ioo.interior_eq] at hx ⊢
      exact (hg'_deriv x hx).hasDerivWithinAt
    · intro x hx
      rw [isOpen_Ioo.interior_eq] at hx
      dsimp only [g'']
      positivity
  have hexp_conv : ConvexOn ℝ (Ioo 0 n) (fun x ↦ Real.exp (g x)) :=
    ⟨convex_Ioo 0 n, fun x hx y hy a b ha hb hab ↦
      (Real.exp_le_exp.mpr (hg_conv.2 hx hy ha hb hab)).trans
        (convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab)⟩
  refine hexp_conv.congr fun x hx ↦ ?_
  have hnx_pos : 0 < n - x := sub_pos.mpr hx.2
  dsimp only [g]
  rw [sub_eq_add_neg, Real.exp_add, Real.rpow_def_of_pos hx.1, Real.rpow_def_of_pos hnx_pos]
  congr 1 <;> ring_nf

/-- For any real exponents $p > 0$ and $q > 0$ and any $0 < a$ and $b < n$, the beta-type kernel
$x \mapsto x^{-p}(n - x)^{-q}$ is convex on the closed interval $[a, b]$. -/
theorem convexOn_Icc_rpow_neg_mul_sub_rpow_neg {n a b p q : ℝ} (ha : 0 < a) (hb : b < n)
    (hp : 0 < p) (hq : 0 < q) :
    ConvexOn ℝ (Icc a b) (fun x ↦ x ^ (-p) * (n - x) ^ (-q)) :=
  (convexOn_Ioo_rpow_neg_mul_sub_rpow_neg n hp hq).subset
    (fun _ hx ↦ ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt hx.2 hb⟩) (convex_Icc a b)

private lemma convexOn_Ioo_inv_sqrt_mul_sub (n : ℝ) :
    ConvexOn ℝ (Ioo 0 n) (fun x ↦ 1 / Real.sqrt (x * (n - x))) := by
  refine (convexOn_Ioo_rpow_neg_mul_sub_rpow_neg n
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)).congr fun x hx ↦ ?_
  dsimp only
  have hnx_pos : 0 < n - x := sub_pos.mpr hx.2
  rw [Real.rpow_neg hx.1.le, Real.rpow_neg hnx_pos.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul hx.1.le]
  ring

private lemma convexOn_Ioo_inv_mul_sub_mul_sqrt_mul_sub (n : ℝ) :
    ConvexOn ℝ (Ioo 0 n) (fun x ↦ 1 / ((x * (n - x)) * Real.sqrt (x * (n - x)))) := by
  refine (convexOn_Ioo_rpow_neg_mul_sub_rpow_neg n
    (show (0 : ℝ) < 3 / 2 by norm_num) (show (0 : ℝ) < 3 / 2 by norm_num)).congr fun x hx ↦ ?_
  dsimp only
  have hnx_pos : 0 < n - x := sub_pos.mpr hx.2
  have hrpow : ∀ y : ℝ, 0 < y → y ^ (-(3 / 2 : ℝ)) = (y * Real.sqrt y)⁻¹ := fun y hy ↦ by
    have hsplit : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [Real.rpow_neg hy.le, hsplit, Real.rpow_add hy, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hrpow x hx.1, hrpow (n - x) hnx_pos, ← mul_inv, one_div, Real.sqrt_mul hx.1.le]
  congr 1
  ring

private lemma sum_Ico_le_integral_of_convexOn_Ioo {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Ioo 0 (n : ℝ)) f) (hcont : ContinuousOn f (Ioo 0 (n : ℝ))) :
    (∑ k ∈ Finset.Ico 1 n, f (k : ℝ)) ≤ ∫ x in (1 / 2 : ℝ)..((n : ℝ) - 1 / 2), f x := by
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) - 1 / 2
  have hsub : ∀ k ∈ Ico 1 n, Icc (a k) (a (k + 1)) ⊆ Ioo 0 (n : ℝ) := by
    intro k hk x hx
    dsimp only [a] at hx
    push_cast at hx
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk.1
    have hkn : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk.2
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hint : ∀ k ∈ Ico 1 n, IntervalIntegrable f volume (a k) (a (k + 1)) := by
    intro k hk
    have hab : a k ≤ a (k + 1) := by dsimp only [a]; push_cast; linarith
    exact (hcont.mono (hsub k hk)).intervalIntegrable_of_Icc hab
  have hsum_int :
      (∑ k ∈ Finset.Ico 1 n, ∫ x in a k..a (k + 1), f x) =
        ∫ x in (1 / 2 : ℝ)..((n : ℝ) - 1 / 2), f x := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals_Ico (μ := volume) (f := f)
      (a := a) (by omega : 1 ≤ n) hint
    have ha1 : a 1 = (1 / 2 : ℝ) := by dsimp only [a]; norm_num
    rw [ha1] at hadj
    exact hadj
  rw [← hsum_int]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk_set : k ∈ Ico 1 n := Finset.mem_Ico.mp hk
  have hab : a k ≤ a (k + 1) := by dsimp only [a]; push_cast; linarith
  have hh := (TauCeti.hermiteHadamard_scaled_bounds hab
    (hconv.subset (hsub k hk_set) (convex_Icc _ _))
    (hcont.mono (hsub k hk_set)).integrableOn_Icc).1
  have hlen : a (k + 1) - a k = 1 := by dsimp only [a]; push_cast; ring
  have hmid : (a k + a (k + 1)) / 2 = (k : ℝ) := by dsimp only [a]; push_cast; ring
  rw [hlen, hmid, one_mul] at hh
  exact hh

private lemma integral_add_endpts_le_sum_Ico_of_convexOn_Ioo {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Ioo 0 (n : ℝ)) f) (hcont : ContinuousOn f (Ioo 0 (n : ℝ))) :
    (∫ x in (1 : ℝ)..((n : ℝ) - 1), f x) + (f 1 + f ((n : ℝ) - 1)) / 2 ≤
      ∑ k ∈ Finset.Ico 1 n, f (k : ℝ) := by
  let a : ℕ → ℝ := fun k ↦ (k : ℝ)
  have hsub : ∀ k ∈ Ico 1 (n - 1), Icc (a k) (a (k + 1)) ⊆ Ioo 0 (n : ℝ) := by
    intro k hk x hx
    dsimp only [a] at hx
    push_cast at hx
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk.1
    have hkn : (k : ℝ) + 1 ≤ (n : ℝ) - 1 := by
      have hk_le : k + 1 ≤ n - 1 := hk.2
      have hcast : ((k + 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hk_le
      have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      push_cast at hcast
      linarith
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hint : ∀ k ∈ Ico 1 (n - 1), IntervalIntegrable f volume (a k) (a (k + 1)) := by
    intro k hk
    have hab : a k ≤ a (k + 1) := by dsimp only [a]; push_cast; linarith
    exact (hcont.mono (hsub k hk)).intervalIntegrable_of_Icc hab
  have hsum_int :
      (∑ k ∈ Finset.Ico 1 (n - 1), ∫ x in a k..a (k + 1), f x) =
        ∫ x in (1 : ℝ)..((n : ℝ) - 1), f x := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals_Ico (μ := volume) (f := f)
      (a := a) (by omega : 1 ≤ n - 1) hint
    have ha1 : a 1 = (1 : ℝ) := by simp [a]
    have han1 : a (n - 1) = (n : ℝ) - 1 := by
      dsimp only [a]; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [ha1, han1] at hadj
    exact hadj
  have htrap :
      (∫ x in (1 : ℝ)..((n : ℝ) - 1), f x) ≤
        ∑ k ∈ Finset.Ico 1 (n - 1), (f (k : ℝ) + f ((k + 1 : ℕ) : ℝ)) / 2 := by
    rw [← hsum_int]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_set : k ∈ Ico 1 (n - 1) := Finset.mem_Ico.mp hk
    have hab : a k ≤ a (k + 1) := by dsimp only [a]; push_cast; linarith
    have hh := (TauCeti.hermiteHadamard_scaled_bounds hab
      (hconv.subset (hsub k hk_set) (convex_Icc _ _))
      (hcont.mono (hsub k hk_set)).integrableOn_Icc).2
    have hlen : a (k + 1) - a k = 1 := by dsimp only [a]; push_cast; ring
    rw [hlen, one_mul] at hh
    exact hh
  have htop : (∑ k ∈ Finset.Ico 1 n, f (k : ℝ)) =
      (∑ k ∈ Finset.Ico 1 (n - 1), f (k : ℝ)) + f ((n : ℝ) - 1) := by
    have hsucc : n - 1 + 1 = n := by omega
    conv_lhs => rw [← hsucc, Finset.sum_Ico_succ_top (by omega : 1 ≤ n - 1)]
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hbot : (∑ k ∈ Finset.Ico 1 n, f (k : ℝ)) =
      f 1 + ∑ k ∈ Finset.Ico 1 (n - 1), f ((k + 1 : ℕ) : ℝ) := by
    have h1 : (∑ k ∈ Finset.Ico 1 n, f (k : ℝ)) =
        f (1 : ℕ) + ∑ k ∈ Finset.Ico 2 n, f (k : ℝ) := by
      rw [← Finset.sum_Ico_consecutive (f := fun k : ℕ ↦ f (k : ℝ)) (by omega : 1 ≤ 2)
        (by omega : 2 ≤ n)]
      have h12 : Finset.Ico 1 2 = ({1} : Finset ℕ) := by ext k; simp
      rw [h12, Finset.sum_singleton]
    have hshift : (∑ k ∈ Finset.Ico 1 (n - 1), f ((k + 1 : ℕ) : ℝ)) =
        ∑ k ∈ Finset.Ico 2 n, f (k : ℝ) := by
      have hs := Finset.sum_Ico_add (fun k : ℕ ↦ f (k : ℝ)) 1 (n - 1) 1
      have h2 : 1 + 1 = 2 := rfl
      have hn1 : n - 1 + 1 = n := by omega
      rw [h2, hn1] at hs
      refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hs
      rw [add_comm]
    rw [h1, Nat.cast_one, hshift]
  have hident :
      (∑ k ∈ Finset.Ico 1 (n - 1), (f (k : ℝ) + f ((k + 1 : ℕ) : ℝ)) / 2) +
          (f 1 + f ((n : ℝ) - 1)) / 2 =
        ∑ k ∈ Finset.Ico 1 n, f (k : ℝ) := by
    have hsplit :
        (∑ k ∈ Finset.Ico 1 (n - 1), (f (k : ℝ) + f ((k + 1 : ℕ) : ℝ)) / 2) =
          ((∑ k ∈ Finset.Ico 1 (n - 1), f (k : ℝ)) +
            ∑ k ∈ Finset.Ico 1 (n - 1), f ((k + 1 : ℕ) : ℝ)) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
    rw [hsplit]
    linarith
  linarith

/-- **Exact Beta-Type Arcsine Integral**: for all $0 < n$ and $0 < t \le \frac{n}{2}$,
$$\int_t^{n - t} \frac{1}{\sqrt{x(n - x)}}\,dx
  = \pi - 4\arcsin\!\left(\sqrt{\frac{t}{n}}\right).$$ -/
theorem integral_inv_sqrt_mul_sub {n t : ℝ} (hn : 0 < n) (ht : 0 < t) (htn : t ≤ n / 2) :
    (∫ x in t..(n - t), 1 / Real.sqrt (x * (n - x))) =
      Real.pi - 4 * Real.arcsin (Real.sqrt (t / n)) := by
  let F : ℝ → ℝ := fun x ↦ Real.arcsin ((2 * x - n) / n)
  let f : ℝ → ℝ := fun x ↦ 1 / Real.sqrt (x * (n - x))
  have ht_le : t ≤ n - t := by linarith
  have hn_ne : n ≠ 0 := hn.ne'
  have hmem_Ioo : ∀ x ∈ uIcc t (n - t), 0 < x ∧ x < n := by
    rw [uIcc_of_le ht_le]
    exact fun x hx ↦ ⟨lt_of_lt_of_le ht hx.1, lt_of_le_of_lt hx.2 (by linarith)⟩
  have hderiv : ∀ x ∈ uIcc t (n - t), HasDerivAt F (f x) x := by
    intro x hx
    obtain ⟨hx_pos, hxn⟩ := hmem_Ioo x hx
    have hnx_pos : 0 < n - x := sub_pos.mpr hxn
    set u : ℝ := (2 * x - n) / n
    have h1u : 1 - u ^ 2 = (2 / n) ^ 2 * (x * (n - x)) := by
      dsimp only [u]; field_simp [hn_ne]; ring
    have h1u_pos : 0 < 1 - u ^ 2 := by rw [h1u]; positivity
    have hu_neg1 : u ≠ -1 := by intro h; rw [h] at h1u_pos; norm_num at h1u_pos
    have hu_pos1 : u ≠ 1 := by intro h; rw [h] at h1u_pos; norm_num at h1u_pos
    have hinner : HasDerivAt (fun y : ℝ ↦ (2 * y - n) / n) (2 / n) x := by
      have hd := (((hasDerivAt_id x).const_mul 2).sub_const n).div_const n
      exact hd.congr_deriv (by ring)
    have harcsin := (Real.hasDerivAt_arcsin hu_neg1 hu_pos1).comp x hinner
    refine harcsin.congr_deriv ?_
    rw [h1u, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hsq_ne : Real.sqrt (x * (n - x)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hx_pos hnx_pos)).ne'
    dsimp only [f]
    field_simp [hn_ne, hsq_ne]
  have hcont_f : ContinuousOn f (uIcc t (n - t)) := by
    refine continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))) fun x hx ↦ ?_
    obtain ⟨hx_pos, hxn⟩ := hmem_Ioo x hx
    exact (Real.sqrt_pos.mpr (mul_pos hx_pos (sub_pos.mpr hxn))).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_f.intervalIntegrable
  change ∫ x in t..(n - t), f x = _
  rw [hftc]
  set s : ℝ := t / n
  have hs_pos : 0 < s := div_pos ht hn
  have hs_half : s ≤ 1 / 2 := by
    dsimp only [s]; rw [div_le_iff₀ hn]; linarith
  have hF_end : F (n - t) - F t = 2 * Real.arcsin (1 - 2 * s) := by
    dsimp only [F, s]
    have h1 : (2 * (n - t) - n) / n = 1 - 2 * (t / n) := by field_simp [hn_ne]; ring
    have h2 : (2 * t - n) / n = -(1 - 2 * (t / n)) := by field_simp [hn_ne]; ring
    rw [h1, h2, Real.arcsin_neg]
    ring
  rw [hF_end]
  set θ : ℝ := Real.arcsin (Real.sqrt s)
  have hsqrt_le : Real.sqrt s ≤ Real.sqrt 2 / 2 := by
    have hhalf_eq : (1 / 2 : ℝ) = (Real.sqrt 2 / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ Real.sqrt 2 / 2 by positivity), ← hhalf_eq]
    exact Real.sqrt_le_sqrt hs_half
  have hsqrt_le1 : Real.sqrt s ≤ 1 := by
    have hs_le1 : s ≤ 1 := by linarith
    simpa using Real.sqrt_le_sqrt hs_le1
  have hθ_nn : 0 ≤ θ := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg s)
  have hθ_le : θ ≤ Real.pi / 4 := by
    dsimp only [θ]
    rw [Real.arcsin_le_iff_le_sin ⟨by linarith [Real.sqrt_nonneg s], hsqrt_le1⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, Real.sin_pi_div_four]
    exact hsqrt_le
  have harcsin_id : Real.arcsin (1 - 2 * s) = Real.pi / 2 - 2 * θ := by
    refine Real.arcsin_eq_of_sin_eq ?_ ⟨by linarith [Real.pi_pos], by linarith⟩
    rw [Real.sin_pi_div_two_sub, Real.cos_two_mul', Real.cos_sq']
    have hsinθ : Real.sin θ = Real.sqrt s :=
      Real.sin_arcsin (by linarith [Real.sqrt_nonneg s]) hsqrt_le1
    rw [hsinθ, Real.sq_sqrt hs_pos.le]
    ring
  rw [harcsin_id]
  ring

/-- **Intermediate Arcsine-Difference Form of the Beta-Type Integral**: for all $0 < n$ and
$0 < t \le \frac{n}{2}$,
$$\int_t^{n - t} \frac{1}{\sqrt{x(n - x)}}\,dx
  = 2\arcsin\!\left(\sqrt{1 - \frac{t}{n}}\right)
  - 2\arcsin\!\left(\sqrt{\frac{t}{n}}\right).$$ -/
theorem integral_inv_sqrt_mul_sub_eq_sub_arcsin {n t : ℝ} (hn : 0 < n) (ht : 0 < t)
    (htn : t ≤ n / 2) :
    (∫ x in t..(n - t), 1 / Real.sqrt (x * (n - x))) =
      2 * Real.arcsin (Real.sqrt (1 - t / n)) - 2 * Real.arcsin (Real.sqrt (t / n)) := by
  rw [integral_inv_sqrt_mul_sub hn ht htn]
  set s : ℝ := t / n
  have hs_pos : 0 < s := div_pos ht hn
  have hs_le1 : s ≤ 1 := by
    dsimp only [s]; rw [div_le_one hn]; linarith
  set θ : ℝ := Real.arcsin (Real.sqrt s)
  have hθ_nn : 0 ≤ θ := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg s)
  have hθ_le : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hsqrt_le1 : Real.sqrt s ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hs_le1
  have hcomp : Real.arcsin (Real.sqrt (1 - s)) = Real.pi / 2 - θ := by
    refine Real.arcsin_eq_of_sin_eq ?_ ⟨by linarith [Real.pi_pos], by linarith⟩
    rw [Real.sin_pi_div_two_sub, Real.cos_arcsin, Real.sq_sqrt hs_pos.le]
  rw [hcomp]
  ring

/-- **Exact Integral of $(x(n - x))^{-3/2}$ on $[1/2, n - 1/2]$**: for every integer $n \ge 2$,
$$\int_{1/2}^{n - 1/2} \frac{1}{x(n - x)\sqrt{x(n - x)}}\,dx
  = \frac{8(n - 1)}{n^2 \sqrt{2n - 1}}.$$ -/
theorem integral_inv_mul_sub_mul_sqrt_mul_sub {n : ℕ} (hn : 2 ≤ n) :
    (∫ x in (1 / 2 : ℝ)..((n : ℝ) - 1 / 2),
        1 / ((x * ((n : ℝ) - x)) * Real.sqrt (x * ((n : ℝ) - x)))) =
      (8 * ((n : ℝ) - 1)) / ((n : ℝ) ^ 2 * Real.sqrt (2 * (n : ℝ) - 1)) := by
  set nr : ℝ := (n : ℝ)
  have hnr_ge2 : (2 : ℝ) ≤ nr := Nat.ofNat_le_cast.mpr hn
  have hnr_pos : 0 < nr := by linarith
  have hnr_ne : nr ≠ 0 := hnr_pos.ne'
  have hab : (1 / 2 : ℝ) ≤ nr - 1 / 2 := by linarith
  let G : ℝ → ℝ := fun x ↦ 2 * (2 * x - nr) / (nr ^ 2 * Real.sqrt (x * (nr - x)))
  let g : ℝ → ℝ := fun x ↦ 1 / ((x * (nr - x)) * Real.sqrt (x * (nr - x)))
  have hmem_Ioo : ∀ x ∈ uIcc (1 / 2 : ℝ) (nr - 1 / 2), 0 < x ∧ x < nr := by
    rw [uIcc_of_le hab]
    exact fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hderiv : ∀ x ∈ uIcc (1 / 2 : ℝ) (nr - 1 / 2), HasDerivAt G (g x) x := by
    intro x hx
    obtain ⟨hx_pos, hxn⟩ := hmem_Ioo x hx
    have hnx_pos : 0 < nr - x := sub_pos.mpr hxn
    have hprod_pos : 0 < x * (nr - x) := mul_pos hx_pos hnx_pos
    have hsq_pos : 0 < Real.sqrt (x * (nr - x)) := Real.sqrt_pos.mpr hprod_pos
    have hd_num : HasDerivAt (fun y : ℝ ↦ 2 * (2 * y - nr)) 4 x := by
      have hd := (((hasDerivAt_id' x).const_mul 2).sub_const nr).const_mul 2
      exact hd.congr_deriv (by ring)
    have hd_quad : HasDerivAt (fun y : ℝ ↦ y * (nr - y)) (nr - 2 * x) x := by
      have hsub : HasDerivAt (fun y : ℝ ↦ nr - y) (-1) x :=
        (hasDerivAt_id' x).const_sub nr
      exact ((hasDerivAt_id' x).mul hsub).congr_deriv (by ring)
    have hd_sqrt : HasDerivAt (fun y : ℝ ↦ Real.sqrt (y * (nr - y)))
        ((nr - 2 * x) / (2 * Real.sqrt (x * (nr - x)))) x :=
      hd_quad.sqrt hprod_pos.ne'
    have hd_den : HasDerivAt (fun y : ℝ ↦ nr ^ 2 * Real.sqrt (y * (nr - y)))
        (nr ^ 2 * ((nr - 2 * x) / (2 * Real.sqrt (x * (nr - x))))) x :=
      hd_sqrt.const_mul (nr ^ 2)
    have hd_quot : HasDerivAt G _ x :=
      hd_num.div hd_den (mul_ne_zero (pow_ne_zero 2 hnr_ne) hsq_pos.ne')
    refine hd_quot.congr_deriv ?_
    have hsq2 : Real.sqrt (x * (nr - x)) ^ 2 = x * (nr - x) := Real.sq_sqrt hprod_pos.le
    dsimp only [g]
    field_simp [hnr_ne, hprod_pos.ne', hsq_pos.ne']
    nlinarith [hsq2]
  have hcont_g : ContinuousOn g (uIcc (1 / 2 : ℝ) (nr - 1 / 2)) := by
    refine continuousOn_const.div ((continuousOn_id.mul
      (continuousOn_const.sub continuousOn_id)).mul (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)))) fun x hx ↦ ?_
    obtain ⟨hx_pos, hxn⟩ := hmem_Ioo x hx
    have hprod_pos : 0 < x * (nr - x) := mul_pos hx_pos (sub_pos.mpr hxn)
    positivity
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_g.intervalIntegrable
  change ∫ x in (1 / 2 : ℝ)..(nr - 1 / 2), g x = _
  rw [hftc]
  dsimp only [G]
  have h2n1_pos : 0 < 2 * nr - 1 := by linarith
  have hsq4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrad_right : Real.sqrt ((nr - 1 / 2) * (nr - (nr - 1 / 2))) =
      Real.sqrt (2 * nr - 1) / 2 := by
    have heq : (nr - 1 / 2) * (nr - (nr - 1 / 2)) = (2 * nr - 1) / 4 := by ring
    rw [heq, Real.sqrt_div h2n1_pos.le, hsq4]
  have hrad_left : Real.sqrt ((1 / 2 : ℝ) * (nr - 1 / 2)) = Real.sqrt (2 * nr - 1) / 2 := by
    have heq : (1 / 2 : ℝ) * (nr - 1 / 2) = (2 * nr - 1) / 4 := by ring
    rw [heq, Real.sqrt_div h2n1_pos.le, hsq4]
  rw [hrad_right, hrad_left]
  have hsq2n1_ne : Real.sqrt (2 * nr - 1) ≠ 0 := (Real.sqrt_pos.mpr h2n1_pos).ne'
  field_simp [hnr_ne, hsq2n1_ne]
  ring

private lemma self_le_arcsin {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : x ≤ Real.arcsin x := by
  have hsin : Real.sin (Real.arcsin x) = x := Real.sin_arcsin (by linarith) hx1
  simpa [hsin] using Real.sin_le (Real.arcsin_nonneg.mpr hx0)

private lemma arcsin_le_pi_mul_sqrt_two_div_four_mul {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ 1 / Real.sqrt 2) :
    Real.arcsin x ≤ (Real.pi * Real.sqrt 2 / 4) * x := by
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set t : ℝ := Real.sqrt 2 * x
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    dsimp only [t]
    calc Real.sqrt 2 * x ≤ Real.sqrt 2 * (1 / Real.sqrt 2) :=
          mul_le_mul_of_nonneg_left hx hsq2_pos.le
      _ = 1 := by field_simp [hsq2_pos.ne']
  have hx_le1 : x ≤ 1 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hinv : 1 / Real.sqrt 2 ≤ 1 := div_le_one_of_le₀ h1 hsq2_pos.le
    linarith
  set y : ℝ := (Real.pi * Real.sqrt 2 / 4) * x
  have hy_eq : y = (1 - t) • (0 : ℝ) + t • (Real.pi / 4) := by
    simp only [smul_eq_mul]; dsimp only [y, t]; ring
  have hy_mem : y ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    have hy0 : 0 ≤ y := by dsimp only [y]; positivity
    have hy_max : y ≤ Real.pi / 4 := by
      have hty : y = t * (Real.pi / 4) := by dsimp only [y, t]; ring
      rw [hty]
      nlinarith [Real.pi_pos]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [Real.arcsin_le_iff_le_sin ⟨by linarith, hx_le1⟩ hy_mem]
  have hconc := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0 : ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
    (show Real.pi / 4 ∈ Icc 0 Real.pi from ⟨by positivity, by linarith [Real.pi_pos]⟩)
    (sub_nonneg.mpr ht1) ht0 (by ring)
  rw [← hy_eq, Real.sin_zero, Real.sin_pi_div_four] at hconc
  simp only [smul_eq_mul, mul_zero, zero_add] at hconc
  have hlhs : t * (Real.sqrt 2 / 2) = x := by
    dsimp only [t]
    calc Real.sqrt 2 * x * (Real.sqrt 2 / 2) = (Real.sqrt 2 ^ 2 / 2) * x := by ring
      _ = x := by rw [hsq2_sq]; ring
  rwa [hlhs] at hconc

private lemma pi_mul_sqrt_two_lt_five : Real.pi * Real.sqrt 2 < 5 := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsq2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq_lt : (Real.pi * Real.sqrt 2) ^ 2 < 25 := by
    rw [mul_pow, hsq2]
    nlinarith
  nlinarith [mul_nonneg hpi_pos.le hsq2_nn]

/-! ### Upper and Lower Bounds on the Fuss--Catalan Convolution Sum -/

private lemma stanicaMain_mul_stanicaMain (s : ℕ) {k m : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hm : 1 ≤ m) :
    stanicaMain s k * stanicaMain s m =
      (1 / (2 * Real.pi)) * (((s : ℝ) + 1) / s) *
        (((s : ℝ) + 1) ^ (s + 1) / (s : ℝ) ^ s) ^ (k + m) *
        (1 / Real.sqrt ((k : ℝ) * (m : ℝ))) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  unfold stanicaMain
  rw [Real.sqrt_mul hk_pos.le (m : ℝ)]
  have hsq_2pi : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  have hsq_s : Real.sqrt (((s : ℝ) + 1) / (s : ℝ)) * Real.sqrt (((s : ℝ) + 1) / (s : ℝ)) =
      ((s : ℝ) + 1) / (s : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  calc (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (((s : ℝ) + 1) / (s : ℝ)) *
          (1 / Real.sqrt (k : ℝ)) * (((s : ℝ) + 1) ^ (s + 1) / (s : ℝ) ^ s) ^ k *
          ((1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (((s : ℝ) + 1) / (s : ℝ)) *
            (1 / Real.sqrt (m : ℝ)) * (((s : ℝ) + 1) ^ (s + 1) / (s : ℝ) ^ s) ^ m)
      = (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi))) *
          (Real.sqrt (((s : ℝ) + 1) / (s : ℝ)) * Real.sqrt (((s : ℝ) + 1) / (s : ℝ))) *
          ((((s : ℝ) + 1) ^ (s + 1) / (s : ℝ) ^ s) ^ k *
            (((s : ℝ) + 1) ^ (s + 1) / (s : ℝ) ^ s) ^ m) *
          (1 / (Real.sqrt (k : ℝ) * Real.sqrt (m : ℝ))) := by ring
    _ = (1 / (2 * Real.pi)) * (((s : ℝ) + 1) / (s : ℝ)) *
          (((s : ℝ) + 1) ^ (s + 1) / (s : ℝ) ^ s) ^ (k + m) *
          (1 / (Real.sqrt (k : ℝ) * Real.sqrt (m : ℝ))) := by
        rw [hsq_2pi, hsq_s, ← pow_add]

private lemma sum_Ico_inv_sqrt_mul_sub_lt {n : ℕ} (hn : 2 ≤ n) :
    (∑ k ∈ Finset.Ico 1 n, 1 / Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ)))) <
      Real.pi - 2 / Real.sqrt (n : ℝ) := by
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  let f : ℝ → ℝ := fun x ↦ 1 / Real.sqrt (x * ((n : ℝ) - x))
  have hcont : ContinuousOn f (Ioo 0 (n : ℝ)) := by
    refine continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))) fun x hx ↦ ?_
    exact (Real.sqrt_pos.mpr (mul_pos hx.1 (sub_pos.mpr hx.2))).ne'
  have hsum_le := sum_Ico_le_integral_of_convexOn_Ioo hn
    (convexOn_Ioo_inv_sqrt_mul_sub (n : ℝ)) hcont
  have hint_eq := integral_inv_sqrt_mul_sub hn_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    (by linarith : (1 / 2 : ℝ) ≤ (n : ℝ) / 2)
  have harg : Real.sqrt ((1 / 2 : ℝ) / (n : ℝ)) = 1 / Real.sqrt (2 * (n : ℝ)) := by
    have hd : (1 / 2 : ℝ) / (n : ℝ) = 1 / (2 * (n : ℝ)) := by ring
    rw [hd, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hx1 : 1 / Real.sqrt (2 * (n : ℝ)) ≤ 1 := by
    have hge1 : (1 : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := by
      simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ 2 * (n : ℝ))
    exact div_le_one_of_le₀ hge1 (by positivity)
  have harcsin_ge : 1 / Real.sqrt (2 * (n : ℝ)) ≤
      Real.arcsin (1 / Real.sqrt (2 * (n : ℝ))) :=
    self_le_arcsin (by positivity) hx1
  have hfour : 4 * (1 / Real.sqrt (2 * (n : ℝ))) = (2 * Real.sqrt 2) / Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (n : ℝ)]
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hsq2_pos.ne', hsqn_pos.ne']
    nlinarith [hsq2]
  have h2sqrt2_gt : (2 : ℝ) < 2 * Real.sqrt 2 := by
    have h1lt2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    linarith
  have hstrict : (2 : ℝ) / Real.sqrt (n : ℝ) < (2 * Real.sqrt 2) / Real.sqrt (n : ℝ) :=
    div_lt_div_of_pos_right h2sqrt2_gt (Real.sqrt_pos.mpr hn_pos)
  rw [hint_eq, harg] at hsum_le
  linarith

/-- **Upper Bound on the Fuss--Catalan Convolution Sum**: for all integers $s \ge 1$ and $n \ge 2$,
$$\sum_{k=0}^{n} \binom{(s + 1)k}{k} \binom{(s + 1)(n - k)}{n - k}
  < \frac{1}{2\pi} \frac{s + 1}{s} \left(\frac{(s + 1)^{s + 1}}{s^s}\right)^n
    \left(\pi - \frac{2}{\sqrt{n}}\right) + 2 \binom{(s + 1)n}{n}.$$ -/
theorem sum_choose_mul_choose_lt {s n : ℕ} (hs : 1 ≤ s) (hn : 2 ≤ n) :
    (∑ k ∈ Finset.range (n + 1),
      (((s + 1) * k).choose k : ℝ) * (((s + 1) * (n - k)).choose (n - k) : ℝ)) <
      (1 / (2 * Real.pi)) * (((s : ℝ) + 1) / s) *
        (((s : ℝ) + 1) ^ (s + 1) / (s : ℝ) ^ s) ^ n *
        (Real.pi - 2 / Real.sqrt n) +
      2 * (((s + 1) * n).choose n : ℝ) := by
  rw [sum_choose_mul_choose_eq_sum_Ico_add_two_mul s (by omega : 1 ≤ n)]
  refine add_lt_add_of_lt_of_le ?_ le_rfl
  set pref : ℝ :=
    (1 / (2 * Real.pi)) * (((s : ℝ) + 1) / s) * (((s : ℝ) + 1) ^ (s + 1) / (s : ℝ) ^ s) ^ n
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpref_pos : 0 < pref := by dsimp only [pref]; positivity
  have hterm_lt :
      (∑ k ∈ Finset.Ico 1 n,
        (((s + 1) * k).choose k : ℝ) * (((s + 1) * (n - k)).choose (n - k) : ℝ)) <
      pref * ∑ k ∈ Finset.Ico 1 n, 1 / Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hn⟩⟩ fun k hk ↦ ?_
    obtain ⟨hk1, hkn⟩ := Finset.mem_Ico.mp hk
    have hnk1 : 1 ≤ n - k := by omega
    have hlt1 := stanica_choose_lt hs hk1
    have hlt2 := stanica_choose_lt hs hnk1
    change (((s + 1) * k).choose k : ℝ) < stanicaMain s k at hlt1
    change (((s + 1) * (n - k)).choose (n - k) : ℝ) < stanicaMain s (n - k) at hlt2
    have hnn1 : (0 : ℝ) ≤ (((s + 1) * k).choose k : ℝ) := Nat.cast_nonneg _
    have hnn2 : (0 : ℝ) ≤ (((s + 1) * (n - k)).choose (n - k) : ℝ) := Nat.cast_nonneg _
    have hprod_lt :
        (((s + 1) * k).choose k : ℝ) * (((s + 1) * (n - k)).choose (n - k) : ℝ) <
          stanicaMain s k * stanicaMain s (n - k) :=
      mul_lt_mul'' hlt1 hlt2 hnn1 hnn2
    have hmain := stanicaMain_mul_stanicaMain s hs hk1 hnk1
    have hk_add : k + (n - k) = n := Nat.add_sub_of_le hkn.le
    have hsub_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn.le
    rw [hk_add, hsub_cast] at hmain
    exact hprod_lt.trans_eq hmain
  exact hterm_lt.trans (mul_lt_mul_of_pos_left (sum_Ico_inv_sqrt_mul_sub_lt hn) hpref_pos)

private lemma sum_Ico_inv_sqrt_sub_three_halves_gt {n : ℕ} (hn : 2 ≤ n) :
    Real.pi - 5 / Real.sqrt (n : ℝ) <
      ∑ k ∈ Finset.Ico 1 n,
        (1 / Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ))) -
          ((n : ℝ) / 8) *
            (1 / (((k : ℝ) * ((n : ℝ) - (k : ℝ))) *
              Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ)))))) := by
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  -- First sum lower bound via trapezoidal Hermite-Hadamard on [1, n - 1]
  let f : ℝ → ℝ := fun x ↦ 1 / Real.sqrt (x * ((n : ℝ) - x))
  have hcont_f : ContinuousOn f (Ioo 0 (n : ℝ)) := by
    refine continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))) fun x hx ↦ ?_
    exact (Real.sqrt_pos.mpr (mul_pos hx.1 (sub_pos.mpr hx.2))).ne'
  have htrap := integral_add_endpts_le_sum_Ico_of_convexOn_Ioo hn
    (convexOn_Ioo_inv_sqrt_mul_sub (n : ℝ)) hcont_f
  have hint_f := integral_inv_sqrt_mul_sub hn_pos zero_lt_one
    (by linarith : (1 : ℝ) ≤ (n : ℝ) / 2)
  have hend_eq : (f 1 + f ((n : ℝ) - 1)) / 2 = 1 / Real.sqrt ((n : ℝ) - 1) := by
    dsimp only [f]
    have h1 : (1 : ℝ) * ((n : ℝ) - 1) = (n : ℝ) - 1 := one_mul _
    have h2 : ((n : ℝ) - 1) * ((n : ℝ) - ((n : ℝ) - 1)) = (n : ℝ) - 1 := by ring
    rw [h1, h2]
    ring
  have hend_ge : 1 / Real.sqrt (n : ℝ) ≤ 1 / Real.sqrt ((n : ℝ) - 1) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith))
      (Real.sqrt_le_sqrt (by linarith))
  have harg1 : Real.sqrt ((1 : ℝ) / (n : ℝ)) = 1 / Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hx_le_inv_sq2 : 1 / Real.sqrt (n : ℝ) ≤ 1 / Real.sqrt 2 :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr two_pos) (Real.sqrt_le_sqrt hn_ge2)
  have harcsin_le := arcsin_le_pi_mul_sqrt_two_div_four_mul
    (show (0 : ℝ) ≤ 1 / Real.sqrt (n : ℝ) by positivity) hx_le_inv_sq2
  have hfirst_ge :
      Real.pi - (Real.pi * Real.sqrt 2 - 1) * (1 / Real.sqrt (n : ℝ)) ≤
        ∑ k ∈ Finset.Ico 1 n, f (k : ℝ) := by
    rw [hint_f, harg1, hend_eq] at htrap
    linarith
  -- Second sum upper bound via midpoint Hermite-Hadamard on [1/2, n - 1/2]
  let g : ℝ → ℝ := fun x ↦ 1 / ((x * ((n : ℝ) - x)) * Real.sqrt (x * ((n : ℝ) - x)))
  have hcont_g : ContinuousOn g (Ioo 0 (n : ℝ)) := by
    refine continuousOn_const.div ((continuousOn_id.mul
      (continuousOn_const.sub continuousOn_id)).mul (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)))) fun x hx ↦ ?_
    have hp : 0 < x * ((n : ℝ) - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
    positivity
  have hmid_g := sum_Ico_le_integral_of_convexOn_Ioo hn
    (convexOn_Ioo_inv_mul_sub_mul_sqrt_mul_sub (n : ℝ)) hcont_g
  have hint_g := integral_inv_mul_sub_mul_sqrt_mul_sub hn
  have hsecond_le :
      ((n : ℝ) / 8) * ∑ k ∈ Finset.Ico 1 n, g (k : ℝ) ≤ 1 / Real.sqrt (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left (hmid_g.trans_eq hint_g)
      (show (0 : ℝ) ≤ (n : ℝ) / 8 by positivity)
    have hsimp : ((n : ℝ) / 8) *
        ((8 * ((n : ℝ) - 1)) / ((n : ℝ) ^ 2 * Real.sqrt (2 * (n : ℝ) - 1))) =
        ((n : ℝ) - 1) / ((n : ℝ) * Real.sqrt (2 * (n : ℝ) - 1)) := by
      have hsq2n1_ne : Real.sqrt (2 * (n : ℝ) - 1) ≠ 0 :=
        (Real.sqrt_pos.mpr (by linarith)).ne'
      field_simp [hn_pos.ne', hsq2n1_ne]
    rw [hsimp] at hmul
    refine hmul.trans ?_
    have hsq_le : Real.sqrt (n : ℝ) ≤ Real.sqrt (2 * (n : ℝ) - 1) :=
      Real.sqrt_le_sqrt (by linarith)
    have hden_pos : 0 < (n : ℝ) * Real.sqrt (2 * (n : ℝ) - 1) := by
      have : 0 < Real.sqrt (2 * (n : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
      positivity
    rw [div_le_div_iff₀ hden_pos hsqn_pos]
    have hprod_ge : (n : ℝ) * Real.sqrt (n : ℝ) ≤ (n : ℝ) * Real.sqrt (2 * (n : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left hsq_le hn_pos.le
    nlinarith
  have hsum_split :
      (∑ k ∈ Finset.Ico 1 n, (f (k : ℝ) - ((n : ℝ) / 8) * g (k : ℝ))) =
        (∑ k ∈ Finset.Ico 1 n, f (k : ℝ)) -
          ((n : ℝ) / 8) * ∑ k ∈ Finset.Ico 1 n, g (k : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  have hpi_sq2 := pi_mul_sqrt_two_lt_five
  have hstrict :
      Real.pi - 5 / Real.sqrt (n : ℝ) <
        Real.pi - (Real.pi * Real.sqrt 2) * (1 / Real.sqrt (n : ℝ)) := by
    have hm := mul_lt_mul_of_pos_right hpi_sq2 (one_div_pos.mpr hsqn_pos)
    rw [div_eq_mul_one_div 5]
    linarith
  change Real.pi - 5 / Real.sqrt (n : ℝ) <
    ∑ k ∈ Finset.Ico 1 n, (f (k : ℝ) - ((n : ℝ) / 8) * g (k : ℝ))
  rw [hsum_split]
  linarith

/-- **Lower Bound on the Fuss--Catalan Convolution Sum**: for all integers $s \ge 1$ and $n \ge 2$,
$$\frac{1}{2\pi} \frac{s + 1}{s} \left(\frac{(s + 1)^{s + 1}}{s^s}\right)^n
  \left(\pi - \frac{5}{\sqrt{n}}\right) + 2 \binom{(s + 1)n}{n}
  < \sum_{k=0}^{n} \binom{(s + 1)k}{k} \binom{(s + 1)(n - k)}{n - k}.$$ -/
theorem sum_choose_mul_choose_gt {s n : ℕ} (hs : 1 ≤ s) (hn : 2 ≤ n) :
    (1 / (2 * Real.pi)) * (((s : ℝ) + 1) / s) *
        (((s : ℝ) + 1) ^ (s + 1) / (s : ℝ) ^ s) ^ n *
        (Real.pi - 5 / Real.sqrt n) +
      2 * (((s + 1) * n).choose n : ℝ) <
    ∑ k ∈ Finset.range (n + 1),
      (((s + 1) * k).choose k : ℝ) * (((s + 1) * (n - k)).choose (n - k) : ℝ) := by
  rw [sum_choose_mul_choose_eq_sum_Ico_add_two_mul s (by omega : 1 ≤ n)]
  refine add_lt_add_of_lt_of_le ?_ le_rfl
  set pref : ℝ :=
    (1 / (2 * Real.pi)) * (((s : ℝ) + 1) / s) * (((s : ℝ) + 1) ^ (s + 1) / (s : ℝ) ^ s) ^ n
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpref_pos : 0 < pref := by dsimp only [pref]; positivity
  have hlow_sum := mul_lt_mul_of_pos_left (sum_Ico_inv_sqrt_sub_three_halves_gt hn) hpref_pos
  refine hlow_sum.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hn⟩⟩ fun k hk ↦ ?_
  obtain ⟨hk1, hkn⟩ := Finset.mem_Ico.mp hk
  have hnk1 : 1 ≤ n - k := by omega
  have hgt1 := stanica_choose_gt hs hk1
  have hgt2 := stanica_choose_gt hs hnk1
  change stanicaMain s k * Real.exp (-1 / (8 * (k : ℝ))) < _ at hgt1
  change stanicaMain s (n - k) * Real.exp (-1 / (8 * ((n - k : ℕ) : ℝ))) < _ at hgt2
  have hlhs1_nn : 0 ≤ stanicaMain s k * Real.exp (-1 / (8 * (k : ℝ))) :=
    mul_nonneg (stanicaMain_pos hs hk1).le (Real.exp_pos _).le
  have hlhs2_nn : 0 ≤ stanicaMain s (n - k) * Real.exp (-1 / (8 * ((n - k : ℕ) : ℝ))) :=
    mul_nonneg (stanicaMain_pos hs hnk1).le (Real.exp_pos _).le
  have hprod_gt := mul_lt_mul'' hgt1 hgt2 hlhs1_nn hlhs2_nn
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hsub_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn.le
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by rw [← hsub_cast]; exact Nat.cast_pos.mpr hnk1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hmain := stanicaMain_mul_stanicaMain s hs hk1 hnk1
  have hk_add : k + (n - k) = n := Nat.add_sub_of_le hkn.le
  rw [hk_add, hsub_cast] at hmain
  have hexp_comb :
      Real.exp (-1 / (8 * (k : ℝ))) * Real.exp (-1 / (8 * ((n - k : ℕ) : ℝ))) =
        Real.exp (-((n : ℝ) / (8 * (k : ℝ) * ((n : ℝ) - (k : ℝ))))) := by
    rw [hsub_cast, ← Real.exp_add]
    congr 1
    field_simp [hk_pos.ne', hnk_pos.ne']
    ring
  have hprod_eq :
      (stanicaMain s k * Real.exp (-1 / (8 * (k : ℝ)))) *
        (stanicaMain s (n - k) * Real.exp (-1 / (8 * ((n - k : ℕ) : ℝ)))) =
      pref * (1 / Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ)))) *
        Real.exp (-((n : ℝ) / (8 * (k : ℝ) * ((n : ℝ) - (k : ℝ))))) := by
    calc (stanicaMain s k * Real.exp (-1 / (8 * (k : ℝ)))) *
          (stanicaMain s (n - k) * Real.exp (-1 / (8 * ((n - k : ℕ) : ℝ))))
        = (stanicaMain s k * stanicaMain s (n - k)) *
            (Real.exp (-1 / (8 * (k : ℝ))) * Real.exp (-1 / (8 * ((n - k : ℕ) : ℝ)))) := by ring
      _ = pref * (1 / Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ)))) *
            Real.exp (-((n : ℝ) / (8 * (k : ℝ) * ((n : ℝ) - (k : ℝ))))) := by
          rw [hmain, hexp_comb]
  rw [hprod_eq] at hprod_gt
  set u : ℝ := (n : ℝ) / (8 * (k : ℝ) * ((n : ℝ) - (k : ℝ)))
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hexp_gt : 1 - u < Real.exp (-u) := by
    have h := Real.add_one_lt_exp (neg_ne_zero.mpr hu_pos.ne')
    linarith
  have hrad_pos : 0 < 1 / Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ))) := by positivity
  have hstep := mul_lt_mul_of_pos_left hexp_gt (mul_pos hpref_pos hrad_pos)
  have halg :
      pref * (1 / Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ)))) * (1 - u) =
        pref * (1 / Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ))) -
          ((n : ℝ) / 8) *
            (1 / (((k : ℝ) * ((n : ℝ) - (k : ℝ))) *
              Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ)))))) := by
    dsimp only [u]
    have hsq_ne : Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ))) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos hk_pos hnk_pos)).ne'
    field_simp [hk_pos.ne', hnk_pos.ne', hsq_ne]
  rw [halg] at hstep
  exact hstep.trans hprod_gt

/-! ### Large-$n$ Asymptotic Equivalence and Kotesovec's Conjecture -/

/-- **Large-$n$ Asymptotics of the Fuss--Catalan Convolution Sum**: for every integer $s \ge 1$,
as $n \to \infty$,
$$\sum_{k=0}^{n} \binom{(s + 1)k}{k} \binom{(s + 1)(n - k)}{n - k}
  \sim \frac{1}{2} \frac{s + 1}{s} \left(\frac{(s + 1)^{s + 1}}{s^s}\right)^n.$$ -/
theorem isEquivalent_sum_choose_mul_choose {s : ℕ} (hs : 1 ≤ s) :
    (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
      (((s + 1) * k).choose k : ℝ) * (((s + 1) * (n - k)).choose (n - k) : ℝ))
      ~[Filter.atTop]
    fun n : ℕ ↦ (1 / 2 : ℝ) * (((s : ℝ) + 1) / s) *
      (((s : ℝ) + 1) ^ (s + 1) / (s : ℝ) ^ s) ^ n := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have htend_inv_sqrt :
      Tendsto (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    have hcomp : Tendsto (fun n : ℕ ↦ Real.sqrt (1 / (n : ℝ))) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [Real.sqrt_zero] at hcomp
    refine hcomp.congr fun n ↦ ?_
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  set cLow : ℝ := 5 / Real.pi
  set cUpp : ℝ := 4 / (Real.sqrt (2 * Real.pi) * Real.sqrt (((s : ℝ) + 1) / s))
  have htend_low :
      Tendsto (fun n : ℕ ↦ 1 - cLow * (1 / Real.sqrt (n : ℝ))) atTop (𝓝 (1 : ℝ)) := by
    simpa using tendsto_const_nhds.sub (htend_inv_sqrt.const_mul cLow)
  have htend_upp :
      Tendsto (fun n : ℕ ↦ 1 + cUpp * (1 / Real.sqrt (n : ℝ))) atTop (𝓝 (1 : ℝ)) := by
    simpa using tendsto_const_nhds.add (htend_inv_sqrt.const_mul cUpp)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_low htend_upp ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    set base : ℝ := ((s : ℝ) + 1) ^ (s + 1) / (s : ℝ) ^ s
    set M : ℝ := (1 / 2 : ℝ) * (((s : ℝ) + 1) / s) * base ^ n
    have hbase_pos : 0 < base := by dsimp only [base]; positivity
    have hM_pos : 0 < M := by dsimp only [M]; positivity
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsqn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hgt := sum_choose_mul_choose_gt hs hn
    have hbd_nn : (0 : ℝ) ≤ 2 * (((s + 1) * n).choose n : ℝ) := by positivity
    have hgt' :
        (1 / (2 * Real.pi)) * (((s : ℝ) + 1) / s) * base ^ n *
          (Real.pi - 5 / Real.sqrt (n : ℝ)) ≤
        ∑ k ∈ Finset.range (n + 1),
          (((s + 1) * k).choose k : ℝ) * (((s + 1) * (n - k)).choose (n - k) : ℝ) := by
      dsimp only [base]; linarith
    have hdiv := div_le_div_of_nonneg_right hgt' hM_pos.le
    have hlhs_eq :
        ((1 / (2 * Real.pi)) * (((s : ℝ) + 1) / s) * base ^ n *
          (Real.pi - 5 / Real.sqrt (n : ℝ))) / M =
        1 - cLow * (1 / Real.sqrt (n : ℝ)) := by
      dsimp only [M, cLow]
      have hbase_ne : base ^ n ≠ 0 := (pow_pos hbase_pos n).ne'
      have hs1_ne : (s : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hpi_pos.ne', hs_pos.ne', hs1_ne, hbase_ne, hsqn_ne]
    rw [hlhs_eq] at hdiv
    exact hdiv
  · filter_upwards [eventually_ge_atTop 2] with n hn
    set base : ℝ := ((s : ℝ) + 1) ^ (s + 1) / (s : ℝ) ^ s
    set M : ℝ := (1 / 2 : ℝ) * (((s : ℝ) + 1) / s) * base ^ n
    have hbase_pos : 0 < base := by dsimp only [base]; positivity
    have hM_pos : 0 < M := by dsimp only [M]; positivity
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hlt := sum_choose_mul_choose_lt hs hn
    have hchoose_lt := stanica_choose_lt hs (by omega : 1 ≤ n)
    have hpi_sub_le : Real.pi - 2 / Real.sqrt (n : ℝ) ≤ Real.pi := by
      have : 0 ≤ 2 / Real.sqrt (n : ℝ) := by positivity
      linarith
    have hfirst_le :
        (1 / (2 * Real.pi)) * (((s : ℝ) + 1) / s) * base ^ n *
          (Real.pi - 2 / Real.sqrt (n : ℝ)) ≤ M := by
      have hpref_nn : 0 ≤ (1 / (2 * Real.pi)) * (((s : ℝ) + 1) / s) * base ^ n := by positivity
      calc (1 / (2 * Real.pi)) * (((s : ℝ) + 1) / s) * base ^ n *
            (Real.pi - 2 / Real.sqrt (n : ℝ))
          ≤ (1 / (2 * Real.pi)) * (((s : ℝ) + 1) / s) * base ^ n * Real.pi :=
            mul_le_mul_of_nonneg_left hpi_sub_le hpref_nn
        _ = M := by dsimp only [M]; field_simp [hpi_pos.ne']
    have htot_le :
        (∑ k ∈ Finset.range (n + 1),
          (((s + 1) * k).choose k : ℝ) * (((s + 1) * (n - k)).choose (n - k) : ℝ)) ≤
        M + 2 * ((1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (((s : ℝ) + 1) / s) *
          (1 / Real.sqrt (n : ℝ)) * base ^ n) := by
      dsimp only [base] at hfirst_le ⊢
      linarith
    have hdiv := div_le_div_of_nonneg_right htot_le hM_pos.le
    have hrhs_eq :
        (M + 2 * ((1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (((s : ℝ) + 1) / s) *
          (1 / Real.sqrt (n : ℝ)) * base ^ n)) / M =
        1 + cUpp * (1 / Real.sqrt (n : ℝ)) := by
      rw [add_div, div_self hM_pos.ne']
      congr 1
      dsimp only [M, cUpp]
      set r : ℝ := Real.sqrt (((s : ℝ) + 1) / s)
      have hbase_ne : base ^ n ≠ 0 := (pow_pos hbase_pos n).ne'
      have hsq_2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
      have hrat_eq : ((s : ℝ) + 1) / s = r ^ 2 := (Real.sq_sqrt (by positivity)).symm
      rw [hrat_eq]
      field_simp [hbase_ne, hsq_2pi_ne, hr_pos.ne', hsqn_pos.ne']
      ring
    rw [hrhs_eq] at hdiv
    exact hdiv

/-- **Kotesovec's Convolution Asymptotic Formula**: for every integer $m \ge 2$, as $n \to \infty$,
$$\sum_{k=0}^{n} \binom{mk}{k} \binom{m(n - k)}{n - k}
  \sim \frac{1}{2} \frac{m}{m - 1} \left(\frac{m^m}{(m - 1)^{m - 1}}\right)^n.$$ -/
theorem isEquivalent_sum_choose_mul_choose_kotesovec {m : ℕ} (hm : 2 ≤ m) :
    (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
      ((m * k).choose k : ℝ) * ((m * (n - k)).choose (n - k) : ℝ))
      ~[Filter.atTop]
    fun n : ℕ ↦ (1 / 2 : ℝ) * ((m : ℝ) / ((m : ℝ) - 1)) *
      ((m : ℝ) ^ m / ((m : ℝ) - 1) ^ (m - 1)) ^ n := by
  have hs : 1 ≤ m - 1 := by omega
  have hm_eq : m - 1 + 1 = m := by omega
  have hcast_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hsub_add : (m : ℝ) - 1 + 1 = (m : ℝ) := sub_add_cancel (m : ℝ) 1
  simpa only [hm_eq, hcast_sub, hsub_add] using isEquivalent_sum_choose_mul_choose hs

end Papers.arxiv_2610_07671
