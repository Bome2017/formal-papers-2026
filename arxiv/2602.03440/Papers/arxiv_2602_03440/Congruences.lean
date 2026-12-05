module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Levent Kargın, Merve Mutluer, "A New
   Expression for the Bernoulli Numbers and its Applications", arXiv:2602.03440,
   https://arxiv.org/abs/2602.03440. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.NumberTheory.Bernoulli
public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import PaperLib.NumberTheory.Supercongruence.PadicCongruence
public import Papers.arxiv_2602_03440.CauchyAndGlaisher
public import Papers.arxiv_2602_03440.Preliminaries

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.NumberTheory.Wilson
import PaperLib.NumberTheory.BernoulliPolynomial.ToddDenominator
import PaperLib.NumberTheory.Supercongruence.Wolstenholme
import Mathlib.Tactic
import Papers.arxiv_2602_03440.Applications
import Papers.arxiv_2602_03440.CumulativeBernoulli

/-!
# Congruences for Cumulative Sums of Bernoulli and Euler Numbers

This module formalizes the congruence, integral, and Cauchy-number applications in Section 2 of
Levent Kargın and Merve Mutluer's *A New Expression for the Bernoulli Numbers and its Applications*
(`arXiv:2602.03440`, `KM-arxiv.tex`, lines 511–859):

1. **Euler number integrality and congruences**: integrality of $2^m E_m(0)$, odd-prime
   $p$-integrality of $E_m(0)$, even-index vanishing $E_{2(m+1)}(0) = 0$, the prime congruence
   $E_p(0) \equiv -\frac{1}{2} \pmod p$, the Euler-number recurrence identity, the repaired
   summation identity for $\sum_{j=0}^{n-1} E_j(0)$ (with counterexample to the printed `- n E_n`
   typo at $n = 2$ and sharpness at $n = 1$), and $\sum_{j=0}^p E_j(0) \equiv \frac{3}{2} \pmod p$.
2. **Cumulative Bernoulli congruences**: the prime expansion for $\sum_{j=0}^p p B_j$, the modulo
   $p^2$ reduction $\sum_{j=0}^p p B_j \equiv (p - 1)! \pmod{p^2}$, the congruence
   $\sum_{j=0}^p p B_j \equiv -1 \pmod p$ (proved both via Stirling/harmonic numbers and via
   von Staudt–Clausen), and $\sum_{j=0}^{p-3} B_j \equiv -1 \pmod p$ for primes $p \ge 5$ (with
   sharpness at $p = 3$).
3. **Integral relation and Cauchy–Bernoulli congruences**: the vanishing integral of $B_n(x)$ on
   $[0, 1]$, the unit-interval integral of ${}_H w_n^{(x)}$ in terms of Cauchy numbers, the
   expansion of $\sum_{j=0}^n \frac{B_j}{n - j + 1}$, the prime identities and modular
   vanishing of the middle Cauchy–Stirling sum, the modulo $p^2$ refinement
   $p \sum_{j=0}^p \frac{B_j}{p - j + 1} \equiv -\frac{p}{2} - c_p \pmod{p^2}$, and
   $p \sum_{j=0}^p \frac{B_j}{p - j + 1} \equiv -1 \pmod p$.

## Main declarations

- `Papers.arxiv_2602_03440.two_pow_mul_euler_eval_zero_int`,
  `Papers.arxiv_2602_03440.isModIntegral_euler_eval_zero`,
  `Papers.arxiv_2602_03440.euler_eval_zero_two_mul_add_two`,
  `Papers.arxiv_2602_03440.euler_eval_zero_prime_modEq_neg_half`,
  `Papers.arxiv_2602_03440.not_sum_euler_eval_zero_typo_at_two`,
  `Papers.arxiv_2602_03440.sum_choose_add_one_mul_euler_eval_zero`,
  `Papers.arxiv_2602_03440.sum_euler_eval_zero_lt`,
  `Papers.arxiv_2602_03440.not_sum_euler_eval_zero_lt_at_one`,
  `Papers.arxiv_2602_03440.sum_euler_eval_zero_eq_of_odd_prime`,
  `Papers.arxiv_2602_03440.sum_euler_eval_zero_modEq`
- `Papers.arxiv_2602_03440.not_sum_bernoulli_sub_three_modEq_neg_one_three`,
  `Papers.arxiv_2602_03440.vonStaudt_prime_mul_bernoulli_even_modEq`,
  `Papers.arxiv_2602_03440.mul_sum_bernoulli_modEq_neg_one_vonStaudt`,
  `Papers.arxiv_2602_03440.mul_sum_bernoulli_eq_prime`,
  `Papers.arxiv_2602_03440.mul_sum_bernoulli_modEq_factorial_pred`,
  `Papers.arxiv_2602_03440.mul_sum_bernoulli_modEq_neg_one`,
  `Papers.arxiv_2602_03440.mul_sum_bernoulli_sub_three_modEq_sq`,
  `Papers.arxiv_2602_03440.sum_bernoulli_Icc_two_sub_three_modEq`,
  `Papers.arxiv_2602_03440.sum_bernoulli_sub_three_modEq_neg_one`
- `Papers.arxiv_2602_03440.intervalIntegral_bernoulli_eq_zero`,
  `Papers.arxiv_2602_03440.sum_choose_mul_bernoulli_div_eq_zero`,
  `Papers.arxiv_2602_03440.intervalIntegral_Hw_eq_sum_cauchyNumber`,
  `Papers.arxiv_2602_03440.cauchyStirlingMidSum`,
  `Papers.arxiv_2602_03440.mul_sum_stirlingSecond_cauchyNumber_harmonic`,
  `Papers.arxiv_2602_03440.isModIntegral_cauchyStirlingMidSum`,
  `Papers.arxiv_2602_03440.cauchyStirlingMidSum_modEq_zero`,
  `Papers.arxiv_2602_03440.sum_bernoulli_div_eq_one_sub_sum_cauchyNumber`,
  `Papers.arxiv_2602_03440.sum_bernoulli_div_eq_one_sub_integral_Hw`,
  `Papers.arxiv_2602_03440.mul_sum_bernoulli_div_eq`,
  `Papers.arxiv_2602_03440.mul_sum_bernoulli_div_modEq_sq`,
  `Papers.arxiv_2602_03440.mul_sum_bernoulli_div_modEq_neg_one`

## Source correspondence

- `KM-arxiv.tex`, Section 2 (lines 511–859):
  - Eq. `\eqref{c1}` (L519): `mul_sum_bernoulli_modEq_neg_one`,
    `mul_sum_bernoulli_modEq_neg_one_vonStaudt`.
  - Eq. `\eqref{c4}` (L521): `sum_bernoulli_sub_three_modEq_neg_one`.
  - Eq. `\eqref{c2}` (L523): `sum_euler_eval_zero_modEq`.
  - Eq. `\eqref{c3}` (L525): `mul_sum_bernoulli_div_modEq_neg_one`.
  - Eq. `\eqref{MC4}` (L585–594): `mul_sum_bernoulli_eq_prime`; L611:
    `mul_sum_bernoulli_modEq_factorial_pred`; L628: `mul_sum_bernoulli_sub_three_modEq_sq`;
    L633: `sum_bernoulli_Icc_two_sub_three_modEq`.
  - L640–670: `sum_choose_add_one_mul_euler_eval_zero`, `sum_euler_eval_zero_lt`,
    `sum_euler_eval_zero_eq_of_odd_prime`, `euler_eval_zero_two_mul_add_two`,
    `two_pow_mul_euler_eval_zero_int`, `isModIntegral_euler_eval_zero`,
    `euler_eval_zero_prime_modEq_neg_half`, `sum_euler_eval_zero_modEq`.
  - L675–706 (incl. Eq. `\eqref{19}`): `intervalIntegral_bernoulli_eq_zero`,
    `sum_choose_mul_bernoulli_div_eq_zero`, `intervalIntegral_Hw_eq_sum_cauchyNumber`,
    `sum_bernoulli_div_eq_one_sub_integral_Hw`, `sum_bernoulli_div_eq_one_sub_sum_cauchyNumber`.
  - Eq. `\eqref{21}` (L755–772), L775–792, Eq. `\eqref{23}` (L795–799), and Remark (L824–857):
    `mul_sum_stirlingSecond_cauchyNumber_harmonic`, `cauchyStirlingMidSum`,
    `isModIntegral_cauchyStirlingMidSum`, `cauchyStirlingMidSum_modEq_zero`,
    `mul_sum_bernoulli_div_eq`, `vonStaudt_prime_mul_bernoulli_even_modEq`,
    `mul_sum_bernoulli_modEq_neg_one_vonStaudt`, `mul_sum_bernoulli_div_modEq_sq`.

## Formalization Notes and formalization notes

- In `KM-arxiv.tex` (`arXiv:2602.03440`), L644 writes
  $\sum_{j=0}^{n-1} E_j = 2 - n E_n - E_{n-1} - \sum_{j=2}^{n-1} \binom{n}{j} E_{j-1}$
  with `- n E_n` instead of `- n` (`- n E_0`), which fails at $n = 2$
  (`not_sum_euler_eval_zero_typo_at_two`: $1/2 \ne 5/2$). Moreover, splitting out both $j = 1$
  and $j = n$ in the repaired formula requires $n \ge 2$ (`sum_euler_eval_zero_lt`), since at
  $n = 1$ those terms coincide (`not_sum_euler_eval_zero_lt_at_one`: $1 \ne 0$). The subsequent
  specialized identity at L648 uses `- p` rather than `- p E_p` for odd primes $p \ge 3$ and is
  unaffected.
- **Formalization notes**: In L621–622, the decomposition of $\sum_{j=0}^p p B_j$ writes $p B_1$
  and $p B_{p-2}$ as separate summands (which coincide when $p = 3$), while the simplified
  identity L623 and congruence L628 hold for all odd primes $p \ge 3$. In L631–635,
  $\sum_{j=2}^{p-3} B_j \equiv -\frac{3}{2} \pmod p$ also holds at $p = 3$ (empty sum
  $0 \equiv -3/2 \pmod 3$), whereas Eq. `\eqref{c4}` ($\sum_{j=0}^{p-3} B_j \equiv -1 \pmod p$)
  requires $p \ge 5$ (`not_sum_bernoulli_sub_three_modEq_neg_one_three`). In L676,
  $\sum_{j=0}^n \binom{n}{j} \frac{B_j}{n - j + 1} = \int_0^1 B_n(x)\,dx = 0$ is stated for
  $n \ge 2$ and generalizes to all $n \ge 1$.
-/

@[expose] public section

namespace Papers.arxiv_2602_03440

open Finset Polynomial

/-! ### Shared Modular and Integrality Helpers -/

private lemma two_coprime_of_odd_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (2 : ℕ).Coprime p :=
  (hp.coprime_iff_not_dvd.mpr fun hd ↦ by
    have := Nat.le_of_dvd (by omega) hd
    omega).symm

private lemma isModIntegral_half {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Rat.IsModIntegral p (1 / 2 : ℚ) :=
  (Rat.isModIntegral_div_two_pow (M := p) (k := 1) 1
    (two_coprime_of_odd_prime hp hp3)).congr (by norm_num)

private lemma isModIntegral_neg_half {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Rat.IsModIntegral p (-1 / 2 : ℚ) :=
  (Rat.isModIntegral_div_two_pow (M := p) (k := 1) (-1)
    (two_coprime_of_odd_prime hp hp3)).congr (by norm_num)

private lemma isModIntegral_bernoulli_of_lt {p i : ℕ} (hp : p.Prime) (hi2 : 2 ≤ i)
    (hip : i < p - 1) : Rat.IsModIntegral p (_root_.bernoulli i) := by
  rcases Nat.even_or_odd i with ⟨k, rfl⟩ | hodd
  · rw [← two_mul] at hi2 hip ⊢
    have hk : 1 ≤ k := by omega
    have hnot : ¬ (p - 1 ∣ 2 * k) := fun hd ↦ by
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hnd : ¬ p ∣ (_root_.bernoulli (2 * k)).den :=
      (Bernoulli.prime_dvd_den_bernoulli_two_mul_iff hp hk).not.mpr hnot
    exact (hp.coprime_iff_not_dvd.mpr hnd).symm
  · rw [_root_.bernoulli_eq_zero_of_odd hodd (by omega)]
    exact Rat.isModIntegral_zero p

/-! ### Euler Number Integrality and Prime Congruence -/

section EulerNumberCongruences

/-- For every $m \in \mathbb{N}$, $2^m E_m(0) \in \mathbb{Z}$. -/
theorem two_pow_mul_euler_eval_zero_int (m : ℕ) :
    ∃ z : ℤ, (2 : ℚ) ^ m * (Polynomial.euler m).eval 0 = (z : ℚ) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero =>
      refine ⟨1, ?_⟩
      simp [Polynomial.euler_zero]
    | succ n =>
      have hdiff := Polynomial.aeval_euler_add_one_add (R := ℚ) (n + 1) 0
      simp only [aeval_def, Algebra.algebraMap_self, eval₂_id, zero_add,
        zero_pow (Nat.succ_ne_zero n), mul_zero] at hdiff
      have happ := Polynomial.aeval_euler_add (R := ℚ) (n + 1) 0 1
      simp only [aeval_def, Algebra.algebraMap_self, eval₂_id, zero_add,
        one_pow, mul_one] at happ
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul] at happ
      have htwo : 2 * (Polynomial.euler (n + 1)).eval 0 =
          -∑ k ∈ Finset.range (n + 1), ((n + 1).choose k : ℚ) * (Polynomial.euler k).eval 0 := by
        linarith
      have hchoose : ∀ k < n + 1, ∃ z : ℤ, (2 : ℚ) ^ k * (Polynomial.euler k).eval 0 = (z : ℚ) :=
        fun k hk ↦ ih k hk
      choose f hf using hchoose
      let g : ℕ → ℤ := fun k ↦ if hk : k < n + 1 then f k hk else 0
      refine ⟨-∑ k ∈ Finset.range (n + 1), ((n + 1).choose k : ℤ) * 2 ^ (n - k) * g k, ?_⟩
      have hmul := congrArg ((2 : ℚ) ^ n * ·) htwo
      have hlhs : (2 : ℚ) ^ n * (2 * (Polynomial.euler (n + 1)).eval 0) =
          (2 : ℚ) ^ (n + 1) * (Polynomial.euler (n + 1)).eval 0 := by
        rw [pow_succ']
        ring
      have hrhs :
          (2 : ℚ) ^ n * (-∑ k ∈ Finset.range (n + 1),
            ((n + 1).choose k : ℚ) * (Polynomial.euler k).eval 0) =
            ((-∑ k ∈ Finset.range (n + 1),
              ((n + 1).choose k : ℤ) * 2 ^ (n - k) * g k : ℤ) : ℚ) := by
        rw [mul_neg, Finset.mul_sum]
        push_cast
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k < n + 1 := Finset.mem_range.mp hk
        have hpow : (2 : ℚ) ^ n = (2 : ℚ) ^ (n - k) * (2 : ℚ) ^ k := by
          rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp hkn)]
        have hfk : (2 : ℚ) ^ k * (Polynomial.euler k).eval 0 = (g k : ℚ) := by
          simp only [g, hkn, ↓reduceDIte]
          exact hf k hkn
        rw [hpow, ← hfk]
        ring
      rw [hlhs, hrhs] at hmul
      exact hmul

/-- For every odd prime $p \ge 3$ and every $m \in \mathbb{N}$, $E_m(0)$ is $p$-integral. -/
theorem isModIntegral_euler_eval_zero {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (m : ℕ) :
    Rat.IsModIntegral p ((Polynomial.euler m).eval 0) := by
  obtain ⟨z, hz⟩ := two_pow_mul_euler_eval_zero_int m
  have h2m : (2 : ℚ) ^ m ≠ 0 := by positivity
  have heq : (Polynomial.euler m).eval 0 = (z : ℚ) / (2 : ℚ) ^ m := by
    rw [← hz]
    field_simp [h2m]
  rw [heq]
  exact Rat.isModIntegral_div_two_pow z (two_coprime_of_odd_prime hp hp3)

/-- Vanishing of even positive-index Euler polynomial values at $0$:
$E_{2(m + 1)}(0) = 0$ for every $m \in \mathbb{N}$. -/
theorem euler_eval_zero_two_mul_add_two (m : ℕ) :
    (Polynomial.euler (2 * (m + 1))).eval 0 = 0 := by
  have h := Polynomial.aeval_euler_zero (R := ℚ) (2 * (m + 1))
  simp only [aeval_def, Algebra.algebraMap_self, eval₂_id, RingHom.id_apply] at h
  have hodd : Odd (2 * (m + 1) + 1) := ⟨m + 1, by omega⟩
  rw [h, _root_.bernoulli_eq_zero_of_odd hodd (by omega), mul_zero]

private lemma sum_alternating_add_eq (f : ℕ → ℚ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (-1 : ℚ) ^ k * (f (k + 1) + f k) = f 0 - (-1 : ℚ) ^ n * f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ (-1 : ℚ) n]
    ring

private lemma sum_alternating_mul_nat_odd (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m + 1), (-1 : ℤ) ^ k * (k : ℤ) = (m : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    have hpow1 : (-1 : ℤ) ^ (2 * m + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    have hpow2 : (-1 : ℤ) ^ (2 * m + 1 + 1) = 1 := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]
      norm_num
    rw [hpow1, hpow2]
    push_cast
    ring

/-- Prime congruence for Euler polynomial values at $0$: for every odd prime $p \ge 3$,
$E_p(0) \equiv -\frac{1}{2} \pmod p$. -/
theorem euler_eval_zero_prime_modEq_neg_half {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Rat.QModEq p ((Polynomial.euler p).eval 0) (-1 / 2) := by
  have : Fact p.Prime := ⟨hp⟩
  have hpOdd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hAdd : Rat.QModEq p ((Polynomial.euler p).eval (p : ℚ)) ((Polynomial.euler p).eval 0) := by
    have happ := Polynomial.aeval_euler_add (R := ℚ) p 0 (p : ℚ)
    simp only [aeval_def, Algebra.algebraMap_self, eval₂_id, zero_add] at happ
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero,
      mul_one] at happ
    rw [happ]
    have htail :
        Rat.QModEq p
          (∑ k ∈ Finset.range p, (p.choose k : ℚ) * (Polynomial.euler k).eval 0 * (p : ℚ) ^ (p - k))
          (∑ _k ∈ Finset.range p, (0 : ℚ)) := by
      refine Rat.QModEq.sum (Finset.range p) fun k hk ↦ ?_
      have hkp : k < p := Finset.mem_range.mp hk
      have hpow : (p : ℚ) ^ (p - k) = (p : ℚ) ^ 1 * (p : ℚ) ^ (p - k - 1) := by
        rw [pow_one, ← pow_succ', show p - k - 1 + 1 = p - k by omega]
      have heq :
          (p.choose k : ℚ) * (Polynomial.euler k).eval 0 * (p : ℚ) ^ (p - k) =
            (p : ℚ) ^ 1 *
              ((p.choose k : ℚ) * (Polynomial.euler k).eval 0 * (p : ℚ) ^ (p - k - 1)) := by
        rw [hpow]
        ring
      have hint :
          Rat.IsModIntegral p
            ((p.choose k : ℚ) * (Polynomial.euler k).eval 0 * (p : ℚ) ^ (p - k - 1)) :=
        ((Rat.isModIntegral_natCast p (p.choose k)).mul
          (isModIntegral_euler_eval_zero hp hp3 k)).mul
          ((Rat.isModIntegral_natCast p p).pow (p - k - 1))
      rw [heq]
      simpa only [pow_one] using
        Rat.qModEq_mul_prime_pow_zero (p := p) (k := 1) (m := 1) hint (le_refl 1)
    have htail0 :
        Rat.QModEq p
          (∑ k ∈ Finset.range p, (p.choose k : ℚ) * (Polynomial.euler k).eval 0 * (p : ℚ) ^ (p - k))
          0 := htail.congr rfl (by simp)
    exact (htail0.add (Rat.QModEq.refl p ((Polynomial.euler p).eval 0))).congr rfl (zero_add _)
  have hTele :
      (Polynomial.euler p).eval 0 + (Polynomial.euler p).eval (p : ℚ) =
        2 * ∑ k ∈ Finset.range p, (-1 : ℚ) ^ k * (k : ℚ) ^ p := by
    have ht := sum_alternating_add_eq (fun k ↦ (Polynomial.euler p).eval (k : ℚ)) p
    have hpow : (-1 : ℚ) ^ p = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hpOdd)
    rw [hpow, Nat.cast_zero, neg_one_mul, sub_neg_eq_add] at ht
    rw [← ht, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hd := Polynomial.aeval_euler_add_one_add (R := ℚ) p (k : ℚ)
    simp only [aeval_def, Algebra.algebraMap_self, eval₂_id] at hd
    rw [Nat.cast_add_one, ← mul_assoc, mul_comm (2 : ℚ) ((-1 : ℚ) ^ k), mul_assoc, hd]
  have hZMod :
      Rat.QModEq p (2 * ∑ k ∈ Finset.range p, (-1 : ℚ) ^ k * (k : ℚ) ^ p) (-1 : ℚ) := by
    have hlhs :
        (2 * ∑ k ∈ Finset.range p, (-1 : ℚ) ^ k * (k : ℚ) ^ p) =
          ((2 * ∑ k ∈ Finset.range p, (-1 : ℤ) ^ k * (k : ℤ) ^ p : ℤ) : ℚ) := by
      push_cast
      rfl
    rw [hlhs, show (-1 : ℚ) = ((-1 : ℤ) : ℚ) by norm_num, Rat.qModEq_intCast_iff,
      Int.modEq_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have hflt :
        (∑ k ∈ Finset.range p, (-1 : ZMod p) ^ k * (k : ZMod p) ^ p) =
          ∑ k ∈ Finset.range p, (-1 : ZMod p) ^ k * (k : ZMod p) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ZMod.pow_card]
    set m := p / 2
    have hpm : p = 2 * m + 1 := by omega
    have hsumZ :
        (∑ k ∈ Finset.range p, (-1 : ZMod p) ^ k * (k : ZMod p)) = (m : ZMod p) := by
      have hz := congrArg (Int.cast : ℤ → ZMod p) (sum_alternating_mul_nat_odd m)
      simpa [hpm] using hz
    rw [hflt, hsumZ]
    have h2m : (2 : ZMod p) * (m : ZMod p) + 1 = 0 := by
      have hcast : ((2 * m + 1 : ℕ) : ZMod p) = (0 : ZMod p) := by
        rw [← hpm, ZMod.natCast_self]
      push_cast at hcast
      exact hcast
    linear_combination -h2m
  have h2E : Rat.QModEq p (2 * (Polynomial.euler p).eval 0) (-1 : ℚ) := by
    have hsum := ((Rat.QModEq.refl p ((Polynomial.euler p).eval 0)).add hAdd).congr
      rfl (by ring : (Polynomial.euler p).eval 0 + (Polynomial.euler p).eval 0 =
        2 * (Polynomial.euler p).eval 0)
    exact hsum.symm.trans (hTele ▸ hZMod)
  exact (h2E.mul_left (isModIntegral_half hp hp3)).congr (by ring) (by ring)

/-- Counterexample showing that replacing $-n$ by $-n E_n(0)$ in the cumulative Euler-number
identity fails at $n = 2$: the left-hand side is $\frac{1}{2}$, whereas the right-hand side is
$\frac{5}{2}$. -/
theorem not_sum_euler_eval_zero_typo_at_two :
    ∑ j ∈ Finset.range 2, (Polynomial.euler j).eval 0 ≠
      2 - 2 * (Polynomial.euler 2).eval 0 - (Polynomial.euler 1).eval 0 -
        ∑ j ∈ Finset.Icc 2 1, ((2 : ℕ).choose j : ℚ) * (Polynomial.euler (j - 1)).eval 0 := by
  rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.Icc_eq_empty (by decide),
    Finset.sum_empty]
  simp [Polynomial.euler_zero, Polynomial.euler_one, Polynomial.euler_two]
  norm_num

/-- Sharpness witness for the $n \ge 2$ condition in `sum_euler_eval_zero_lt`: at $n = 1$,
$\sum_{j=0}^0 E_j(0) = 1 \ne 0 = 2 - 1 - E_0(0)$. -/
theorem not_sum_euler_eval_zero_lt_at_one :
    ∑ j ∈ Finset.range 1, (Polynomial.euler j).eval 0 ≠
      2 - (1 : ℚ) - (Polynomial.euler (1 - 1)).eval 0 -
        ∑ j ∈ Finset.Icc 2 (1 - 1),
          ((1 : ℕ).choose j : ℚ) * (Polynomial.euler (j - 1)).eval 0 := by
  rw [Finset.sum_range_one, Nat.sub_self, Finset.Icc_eq_empty (by decide), Finset.sum_empty]
  simp [Polynomial.euler_zero]
  norm_num

/-- Euler-number binomial recurrence: for every $n \ge 1$,
$\sum_{j=1}^n \left(\binom{n}{j} + 1\right) \frac{E_{j-1}(0)}{2} = 1$. -/
theorem sum_choose_add_one_mul_euler_eval_zero {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 1 n,
      ((n.choose j : ℚ) + 1) * ((Polynomial.euler (j - 1)).eval 0 / 2) = 1 := by
  have h2 := corollary2 hn
  conv_rhs => rw [← h2]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have he := euler_eval_zero_eq (j - 1)
  rw [Nat.sub_add_cancel hj1, show ((j - 1 : ℕ) : ℚ) + 1 = (j : ℚ) by
    rw [Nat.cast_sub hj1, Nat.cast_one]; ring] at he
  have hterm : (Polynomial.euler (j - 1)).eval 0 =
      -(2 * ((2 : ℚ) ^ j - 1) * _root_.bernoulli j / (j : ℚ)) := by
    linarith
  rw [hterm]
  ring

/-- Cumulative Euler-number identity: for every integer $n \ge 2$,
$\sum_{j=0}^{n-1} E_j(0) = 2 - n - E_{n-1}(0) - \sum_{j=2}^{n-1} \binom{n}{j} E_{j-1}(0)$. -/
theorem sum_euler_eval_zero_lt {n : ℕ} (hn : 2 ≤ n) :
    ∑ j ∈ Finset.range n, (Polynomial.euler j).eval 0 =
      2 - (n : ℚ) - (Polynomial.euler (n - 1)).eval 0 -
        ∑ j ∈ Finset.Icc 2 (n - 1), (n.choose j : ℚ) * (Polynomial.euler (j - 1)).eval 0 := by
  have hmul := congrArg (2 * ·) (sum_choose_add_one_mul_euler_eval_zero (by omega : 1 ≤ n))
  rw [Finset.mul_sum] at hmul
  have hlhs :
      (∑ j ∈ Finset.Icc 1 n,
        2 * (((n.choose j : ℚ) + 1) * ((Polynomial.euler (j - 1)).eval 0 / 2))) =
        (∑ j ∈ Finset.Icc 1 n, (n.choose j : ℚ) * (Polynomial.euler (j - 1)).eval 0) +
          ∑ j ∈ Finset.Icc 1 n, (Polynomial.euler (j - 1)).eval 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    ring
  have hreidx :
      (∑ j ∈ Finset.Icc 1 n, (Polynomial.euler (j - 1)).eval 0) =
        ∑ j ∈ Finset.range n, (Polynomial.euler j).eval 0 := by
    refine Finset.sum_bij (fun j _ ↦ j - 1)
      (fun j hj ↦ Finset.mem_range.mpr (by
        have := Finset.mem_Icc.mp hj
        omega))
      (fun a ha b hb hab ↦ by
        have := Finset.mem_Icc.mp ha
        have := Finset.mem_Icc.mp hb
        omega)
      (fun r hr ↦ ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hr⟩, by omega⟩)
      (fun _ _ ↦ rfl)
  have hsplit :
      (∑ j ∈ Finset.Icc 1 n, (n.choose j : ℚ) * (Polynomial.euler (j - 1)).eval 0) =
        (n : ℚ) +
          (∑ j ∈ Finset.Icc 2 (n - 1), (n.choose j : ℚ) * (Polynomial.euler (j - 1)).eval 0) +
          (Polynomial.euler (n - 1)).eval 0 := by
    have hTop :
        (∑ j ∈ Finset.Icc 1 n, (n.choose j : ℚ) * (Polynomial.euler (j - 1)).eval 0) =
          (∑ j ∈ Finset.Icc 1 (n - 1), (n.choose j : ℚ) * (Polynomial.euler (j - 1)).eval 0) +
            (n.choose n : ℚ) * (Polynomial.euler (n - 1)).eval 0 := by
      have hnEq : n = (n - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm
      conv_lhs =>
        arg 1
        rw [hnEq]
      rw [Finset.sum_Icc_succ_top (by omega), ← hnEq]
    have hBot :
        (∑ j ∈ Finset.Icc 1 (n - 1), (n.choose j : ℚ) * (Polynomial.euler (j - 1)).eval 0) =
          (n.choose 1 : ℚ) * (Polynomial.euler 0).eval 0 +
            ∑ j ∈ Finset.Icc 2 (n - 1), (n.choose j : ℚ) * (Polynomial.euler (j - 1)).eval 0 := by
      have hIcc : Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hIcc, Finset.sum_insert (by simp), Nat.sub_self]
    rw [hTop, hBot, Nat.choose_self, Nat.cast_one, one_mul, Nat.choose_one_right,
      Polynomial.euler_zero, Polynomial.eval_one, mul_one]
  rw [hlhs, hreidx, hsplit] at hmul
  linarith

/-- Odd-prime cumulative Euler-number identity: for every odd prime $p \ge 3$,
$\sum_{j=0}^p E_j(0) = 2 + E_p(0) - p - \sum_{j=2}^{p-1} \binom{p}{j} E_{j-1}(0)$. -/
theorem sum_euler_eval_zero_eq_of_odd_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∑ j ∈ Finset.range (p + 1), (Polynomial.euler j).eval 0 =
      2 + (Polynomial.euler p).eval 0 - (p : ℚ) -
        ∑ j ∈ Finset.Icc 2 (p - 1), (p.choose j : ℚ) * (Polynomial.euler (j - 1)).eval 0 := by
  have hpOdd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hEven : p - 1 = 2 * ((p - 3) / 2 + 1) := by omega
  have hEp1 : (Polynomial.euler (p - 1)).eval 0 = 0 := by
    rw [hEven]
    exact euler_eval_zero_two_mul_add_two ((p - 3) / 2)
  rw [Finset.sum_range_succ, sum_euler_eval_zero_lt (by omega : 2 ≤ p), hEp1]
  ring

/-- Congruence for cumulative sums of Euler polynomial values at $0$: for every odd prime
$p \ge 3$, $\sum_{j=0}^p E_j(0) \equiv \frac{3}{2} \pmod p$. -/
theorem sum_euler_eval_zero_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Rat.QModEq p (∑ j ∈ Finset.range (p + 1), (Polynomial.euler j).eval 0) (3 / 2) := by
  rw [sum_euler_eval_zero_eq_of_odd_prime hp hp3]
  have hpMod : Rat.QModEq p (p : ℚ) 0 := by
    simpa only [pow_one, mul_one] using
      Rat.qModEq_mul_prime_pow_zero (p := p) (k := 1) (m := 1) (Rat.isModIntegral_one p)
        (le_refl 1)
  have hMid :
      Rat.QModEq p
        (∑ j ∈ Finset.Icc 2 (p - 1), (p.choose j : ℚ) * (Polynomial.euler (j - 1)).eval 0)
        (∑ _j ∈ Finset.Icc 2 (p - 1), (0 : ℚ)) := by
    refine Rat.QModEq.sum (Finset.Icc 2 (p - 1)) fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjp : j ≤ p - 1 := (Finset.mem_Icc.mp hj).2
    obtain ⟨c, hc⟩ := Nat.Prime.dvd_choose_self hp (by omega : j ≠ 0) (by omega : j < p)
    have hcQ : (p.choose j : ℚ) = (p : ℚ) * (c : ℚ) := by exact_mod_cast hc
    have hInt : Rat.IsModIntegral p ((c : ℚ) * (Polynomial.euler (j - 1)).eval 0) :=
      (Rat.isModIntegral_natCast p c).mul (isModIntegral_euler_eval_zero hp hp3 (j - 1))
    rw [hcQ, mul_assoc, ← pow_one (p : ℚ)]
    simpa only [pow_one] using Rat.qModEq_mul_prime_pow_zero (p := p) (k := 1) (m := 1) hInt
      (le_refl 1)
  have hMid0 :
      Rat.QModEq p
        (∑ j ∈ Finset.Icc 2 (p - 1), (p.choose j : ℚ) * (Polynomial.euler (j - 1)).eval 0) 0 :=
    hMid.congr rfl (by simp)
  have hcomb := (((Rat.QModEq.refl p 2).add (euler_eval_zero_prime_modEq_neg_half hp hp3)).sub
    hpMod).sub hMid0
  exact hcomb.congr rfl (by norm_num)

end EulerNumberCongruences

/-! ### Sharpness and von Staudt–Clausen Proof for Cumulative Bernoulli Sums -/

section CumulativeBernoulliCongruences

/-- Sharpness witness for `sum_bernoulli_sub_three_modEq_neg_one`: at $p = 3$,
$\sum_{j=0}^{3-3} B_j = B_0 = 1 \not\equiv -1 \pmod 3$. -/
theorem not_sum_bernoulli_sub_three_modEq_neg_one_three :
    ¬ Rat.QModEq 3 (∑ j ∈ Finset.range (3 - 2), _root_.bernoulli j) (-1) := by
  norm_num [Rat.qModEq_iff]

/-- Prime-scaling case split from the von Staudt–Clausen theorem: for every prime $p$ and every
$j \ge 1$,
$$p B_{2j} \equiv \begin{cases} -1 \pmod p & \text{if } (p - 1) \mid 2j, \\
0 \pmod p & \text{if } (p - 1) \nmid 2j. \end{cases}$$ -/
theorem vonStaudt_prime_mul_bernoulli_even_modEq {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j) :
    Rat.QModEq p ((p : ℚ) * _root_.bernoulli (2 * j))
      (if p - 1 ∣ 2 * j then (-1 : ℚ) else 0) := by
  by_cases hpk : p - 1 ∣ 2 * j
  · rw [ite_eq_left hpk]
    obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen j
    let S : Finset ℕ := (Finset.range (2 * j + 2)).filter fun q ↦ q.Prime ∧ q - 1 ∣ 2 * j
    have hpMem : p ∈ S := by
      have hle : p - 1 ≤ 2 * j := Nat.le_of_dvd (by omega) hpk
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hpk⟩
    have hsplit : (∑ q ∈ S, (1 : ℚ) / (q : ℚ)) =
        (1 : ℚ) / (p : ℚ) + ∑ q ∈ S.erase p, (1 : ℚ) / (q : ℚ) :=
      (Finset.add_sum_erase S (fun q ↦ (1 : ℚ) / (q : ℚ)) hpMem).symm
    change (z : ℚ) = _root_.bernoulli (2 * j) + ∑ q ∈ S, (1 : ℚ) / (q : ℚ) at hz
    rw [hsplit] at hz
    have hpQ0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have heq : (p : ℚ) * _root_.bernoulli (2 * j) - (-1 : ℚ) =
        (p : ℚ) ^ 1 * ((z : ℚ) - ∑ q ∈ S.erase p, (1 : ℚ) / (q : ℚ)) := by
      rw [pow_one]
      have hmul := congrArg ((p : ℚ) * ·) hz.symm
      field_simp [hpQ0] at hmul ⊢
      linarith
    have hRestInt : Rat.IsModIntegral p ((z : ℚ) - ∑ q ∈ S.erase p, (1 : ℚ) / (q : ℚ)) := by
      refine (Rat.isModIntegral_intCast p z).sub (Rat.isModIntegral_sum _ _ fun q hq ↦ ?_)
      have hqNe : q ≠ p := (Finset.mem_erase.mp hq).1
      have hqP : q.Prime := (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).2.1
      have hCop : q.Coprime p := (Nat.coprime_primes hqP hp).mpr hqNe
      exact (Rat.isModIntegral_one p).div_natCast hqP.ne_zero hCop
    have hZ := Rat.qModEq_mul_prime_pow_zero (p := p) (k := 1) (m := 1) hRestInt (le_refl 1)
    rw [← heq] at hZ
    simpa [Rat.qModEq_iff] using hZ
  · rw [ite_eq_right hpk]
    have hnd : ¬ p ∣ (_root_.bernoulli (2 * j)).den :=
      (Bernoulli.prime_dvd_den_bernoulli_two_mul_iff hp hj).not.mpr hpk
    have hInt : Rat.IsModIntegral p (_root_.bernoulli (2 * j)) :=
      (hp.coprime_iff_not_dvd.mpr hnd).symm
    simpa only [pow_one] using Rat.qModEq_mul_prime_pow_zero (p := p) (k := 1) (m := 1) hInt
      (le_refl 1)

private lemma sum_range_two_mul_add_two_of_odd_zero (g : ℕ → ℚ)
    (hg : ∀ k : ℕ, 1 ≤ k → g (2 * k + 1) = 0) (m : ℕ) :
    ∑ x ∈ Finset.range (2 * m), g (x + 2) = ∑ j ∈ Finset.Icc 1 m, g (2 * j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1),
      show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega, hg (m + 1) (by omega), add_zero,
      show 2 * m + 2 = 2 * (m + 1) by omega]

/-- Alternate proof via the von Staudt–Clausen theorem of the cumulative Bernoulli prime
congruence: for every odd prime $p \ge 3$, $\sum_{j=0}^p p B_j \equiv -1 \pmod p$. -/
theorem mul_sum_bernoulli_modEq_neg_one_vonStaudt {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Rat.QModEq p (∑ j ∈ Finset.range (p + 1), (p : ℚ) * _root_.bernoulli j) (-1) := by
  have hpOdd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hsplit :
      (∑ j ∈ Finset.range (p + 1), (p : ℚ) * _root_.bernoulli j) =
        (p : ℚ) - (p : ℚ) / 2 + (p : ℚ) * _root_.bernoulli (p - 1) +
          ∑ j ∈ Finset.Icc 1 ((p - 3) / 2), (p : ℚ) * _root_.bernoulli (2 * j) := by
    rw [Finset.sum_range_succ, _root_.bernoulli_eq_zero_of_odd (Nat.odd_iff.mpr hpOdd) (by omega),
      mul_zero, add_zero]
    have hrange : Finset.range p = Finset.range ((p - 2) + 1 + 1) := by
      congr 1
      omega
    rw [hrange, Finset.sum_range_succ', Finset.sum_range_succ', _root_.bernoulli_zero,
      _root_.bernoulli_one]
    have hshift :
        (∑ x ∈ Finset.range (p - 2), (p : ℚ) * _root_.bernoulli (x + 2)) =
          (p : ℚ) * _root_.bernoulli (p - 1) +
            ∑ j ∈ Finset.Icc 1 ((p - 3) / 2), (p : ℚ) * _root_.bernoulli (2 * j) := by
      rw [show p - 2 = (p - 3) + 1 by omega, Finset.sum_range_succ,
        show p - 3 + 2 = p - 1 by omega]
      have hmid :
          (∑ x ∈ Finset.range (p - 3), (p : ℚ) * _root_.bernoulli (x + 2)) =
            ∑ j ∈ Finset.Icc 1 ((p - 3) / 2), (p : ℚ) * _root_.bernoulli (2 * j) := by
        conv_lhs => rw [show p - 3 = 2 * ((p - 3) / 2) by omega]
        refine sum_range_two_mul_add_two_of_odd_zero (fun i ↦ (p : ℚ) * _root_.bernoulli i)
          (fun k hk ↦ ?_) ((p - 3) / 2)
        rw [_root_.bernoulli_eq_zero_of_odd ⟨k, rfl⟩ (by omega), mul_zero]
      rw [hmid]
      ring
    simp only [add_assoc] at hshift ⊢
    rw [show (1 : ℕ) + 1 = 2 by rfl, hshift]
    ring
  rw [hsplit]
  have hfront : Rat.QModEq p ((p : ℚ) - (p : ℚ) / 2) 0 := by
    have heq : (p : ℚ) - (p : ℚ) / 2 = (p : ℚ) ^ 1 * (1 / 2 : ℚ) := by
      rw [pow_one]
      ring
    rw [heq]
    simpa only [pow_one] using Rat.qModEq_mul_prime_pow_zero (p := p) (k := 1) (m := 1)
      (isModIntegral_half hp hp3) (le_refl 1)
  have hpred : Rat.QModEq p ((p : ℚ) * _root_.bernoulli (p - 1)) (-1) := by
    have hpEven : p - 1 = 2 * ((p - 1) / 2) := by omega
    have h1 : 1 ≤ (p - 1) / 2 := by omega
    have hvs := vonStaudt_prime_mul_bernoulli_even_modEq hp h1
    rw [← hpEven] at hvs
    simpa using hvs
  have hmid :
      Rat.QModEq p (∑ j ∈ Finset.Icc 1 ((p - 3) / 2), (p : ℚ) * _root_.bernoulli (2 * j)) 0 := by
    have h0 : (0 : ℚ) = ∑ _j ∈ Finset.Icc 1 ((p - 3) / 2), (0 : ℚ) := by simp
    rw [h0]
    refine Rat.QModEq.sum (Finset.Icc 1 ((p - 3) / 2)) fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj2 : j ≤ (p - 3) / 2 := (Finset.mem_Icc.mp hj).2
    have hnot : ¬ p - 1 ∣ 2 * j := fun hd ↦ by
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hvs := vonStaudt_prime_mul_bernoulli_even_modEq hp hj1
    rwa [ite_eq_right hnot] at hvs
  exact (((hfront.add hpred).add hmid).congr rfl (by ring))

/-- Prime expansion for $p \sum_{j=0}^p B_j$: for every odd prime $p \ge 3$,
$$\sum_{j=0}^p p B_j = p^2 - p^3 + p (p!) H_{p-1}^2 + 2 p!\, H_{p-1} + (p - 1)! +
p \sum_{k=2}^{p-1} (-1)^{p-k} \genfrac{\{}{\}}{0pt}{}{p}{k} k!\, H_k^2.$$ -/
theorem mul_sum_bernoulli_eq_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∑ j ∈ Finset.range (p + 1), (p : ℚ) * _root_.bernoulli j =
      (p : ℚ) ^ 2 - (p : ℚ) ^ 3 + (p : ℚ) * (p.factorial : ℚ) * harmonic (p - 1) ^ 2 +
        2 * (p.factorial : ℚ) * harmonic (p - 1) + ((p - 1).factorial : ℚ) +
        (p : ℚ) * ∑ k ∈ Finset.Icc 2 (p - 1),
          (-1 : ℚ) ^ (p - k) * (Nat.stirlingSecond p k : ℚ) * (k.factorial : ℚ) *
            harmonic k ^ 2 := by
  have hpOdd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hpQ0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h14 := sum_bernoulli_eq_sum_stirlingSecond_factorial_harmonic_sq (by omega : 1 ≤ p)
  have hBp1 : (Polynomial.bernoulli p).eval 1 = 0 := by
    rw [Polynomial.bernoulli_eval_one, ← bernoulli_eq_bernoulli'_of_ne_one (by omega : p ≠ 1),
      _root_.bernoulli_eq_zero_of_odd (Nat.odd_iff.mpr hpOdd) (by omega)]
  let g : ℕ → ℚ := fun k ↦
    (-1 : ℚ) ^ (p - k) * (Nat.stirlingSecond p k : ℚ) * (k.factorial : ℚ) * harmonic k ^ 2
  have hsplit : (∑ k ∈ Finset.Icc 1 p, g k) = g 1 + (∑ k ∈ Finset.Icc 2 (p - 1), g k) + g p := by
    have hTop : (∑ k ∈ Finset.Icc 1 p, g k) = (∑ k ∈ Finset.Icc 1 (p - 1), g k) + g p := by
      have hpEq : p = (p - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ p)).symm
      conv_lhs =>
        arg 1
        rw [hpEq]
      rw [Finset.sum_Icc_succ_top (by omega), ← hpEq]
    have hBot : (∑ k ∈ Finset.Icc 1 (p - 1), g k) = g 1 + ∑ k ∈ Finset.Icc 2 (p - 1), g k := by
      have hIcc : Finset.Icc 1 (p - 1) = insert 1 (Finset.Icc 2 (p - 1)) := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hIcc, Finset.sum_insert (by simp)]
    rw [hTop, hBot]
  have hg1 : g 1 = 1 := by
    dsimp only [g]
    have hEven : Even (p - 1) := ⟨(p - 1) / 2, by omega⟩
    have hSt1 : Nat.stirlingSecond p 1 = 1 := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ p)]
      exact Nat.stirlingSecond_one_right (p - 1)
    rw [hEven.neg_one_pow, hSt1, Nat.factorial_one, harmonic_succ, harmonic_zero]
    norm_num
  have hgp :
      g p =
        (p.factorial : ℚ) * harmonic (p - 1) ^ 2 +
          2 * ((p - 1).factorial : ℚ) * harmonic (p - 1) +
          ((p - 1).factorial : ℚ) / (p : ℚ) := by
    dsimp only [g]
    have hHp : harmonic p = harmonic (p - 1) + 1 / (p : ℚ) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ p)]
      rw [harmonic_succ, Nat.sub_add_cancel (by omega : 1 ≤ p), ← one_div]
    have hfac : (p.factorial : ℚ) = (p : ℚ) * ((p - 1).factorial : ℚ) := by
      exact_mod_cast (Nat.mul_factorial_pred hp.ne_zero).symm
    rw [Nat.sub_self, pow_zero, Nat.stirlingSecond_self, Nat.cast_one, one_mul, one_mul, hHp,
      hfac]
    field_simp [hpQ0]
    ring
  change _ = (∑ k ∈ Finset.Icc 1 p, g k) + (Polynomial.bernoulli p).eval 1 + (p : ℚ) -
    (p : ℚ) ^ 2 - 1 at h14
  rw [hBp1, hsplit, hg1, hgp] at h14
  rw [← Finset.mul_sum, h14]
  have hfac : (p.factorial : ℚ) = (p : ℚ) * ((p - 1).factorial : ℚ) := by
    exact_mod_cast (Nat.mul_factorial_pred hp.ne_zero).symm
  dsimp only [g]
  rw [hfac]
  field_simp [hpQ0]
  ring

/-- Modulo $p^2$ reduction of the cumulative Bernoulli sum: for every odd prime $p \ge 3$,
$\sum_{j=0}^p p B_j \equiv (p - 1)! \pmod{p^2}$. -/
theorem mul_sum_bernoulli_modEq_factorial_pred {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Rat.QModEq (p ^ 2) (∑ j ∈ Finset.range (p + 1), (p : ℚ) * _root_.bernoulli j)
      ((p - 1).factorial : ℚ) := by
  rw [mul_sum_bernoulli_eq_prime hp hp3]
  have hHInt : Rat.IsModIntegral p (harmonic (p - 1)) :=
    NumberTheory.isModIntegral_harmonic_of_lt hp (by omega)
  have h12 : Rat.QModEq (p ^ 2) ((p : ℚ) ^ 2 - (p : ℚ) ^ 3) 0 := by
    have heq : (p : ℚ) ^ 2 - (p : ℚ) ^ 3 = (p : ℚ) ^ 2 * (1 - (p : ℚ)) := by ring
    rw [heq]
    exact Rat.qModEq_mul_prime_pow_zero
      ((Rat.isModIntegral_one p).sub (Rat.isModIntegral_natCast p p)) (le_refl 2)
  have h3 :
      Rat.QModEq (p ^ 2) ((p : ℚ) * (p.factorial : ℚ) * harmonic (p - 1) ^ 2) 0 := by
    have hfac : (p.factorial : ℚ) = (p : ℚ) * ((p - 1).factorial : ℚ) := by
      exact_mod_cast (Nat.mul_factorial_pred hp.ne_zero).symm
    have heq :
        (p : ℚ) * (p.factorial : ℚ) * harmonic (p - 1) ^ 2 =
          (p : ℚ) ^ 2 * (((p - 1).factorial : ℚ) * harmonic (p - 1) ^ 2) := by
      rw [hfac]
      ring
    rw [heq]
    exact Rat.qModEq_mul_prime_pow_zero
      ((Rat.isModIntegral_natCast p _).mul (hHInt.pow 2)) (le_refl 2)
  have h4 : Rat.QModEq (p ^ 2) (2 * (p.factorial : ℚ) * harmonic (p - 1)) 0 := by
    have hBab0 : Rat.QModEq (p ^ 1) (harmonic (p - 1)) 0 := by
      simpa only [pow_one] using babbage_harmonic_pred_prime hp hp3
    have hBab := hBab0.mul_prime_pow_modulus (k := 1) (m := 1) (le_refl 1)
    rw [show 1 + 1 = 2 from rfl, pow_one, mul_zero] at hBab
    have hfac : (p.factorial : ℚ) = (p : ℚ) * ((p - 1).factorial : ℚ) := by
      exact_mod_cast (Nat.mul_factorial_pred hp.ne_zero).symm
    have hCoeffInt : Rat.IsModIntegral (p ^ 2) (2 * ((p - 1).factorial : ℚ)) :=
      (Rat.isModIntegral_natCast (p ^ 2) 2).mul (Rat.isModIntegral_natCast (p ^ 2) _)
    have heq :
        2 * (p.factorial : ℚ) * harmonic (p - 1) =
          (2 * ((p - 1).factorial : ℚ)) * ((p : ℚ) * harmonic (p - 1)) := by
      rw [hfac]
      ring
    rw [heq]
    simpa only [mul_zero] using hBab.mul_left hCoeffInt
  have h6 :
      Rat.QModEq (p ^ 2)
        ((p : ℚ) * ∑ k ∈ Finset.Icc 2 (p - 1),
          (-1 : ℚ) ^ (p - k) * (Nat.stirlingSecond p k : ℚ) * (k.factorial : ℚ) *
            harmonic k ^ 2)
        (∑ _k ∈ Finset.Icc 2 (p - 1), (0 : ℚ)) := by
    rw [Finset.mul_sum]
    refine Rat.QModEq.sum (Finset.Icc 2 (p - 1)) fun k hk ↦ ?_
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkp : k ≤ p - 1 := (Finset.mem_Icc.mp hk).2
    obtain ⟨c, hc⟩ := prime_dvd_stirlingSecond hp hk2 hkp
    have hcQ : (Nat.stirlingSecond p k : ℚ) = (p : ℚ) * (c : ℚ) := by exact_mod_cast hc
    have hHkInt : Rat.IsModIntegral p (harmonic k) :=
      NumberTheory.isModIntegral_harmonic_of_lt hp (by omega)
    have hTermInt :
        Rat.IsModIntegral p
          ((-1 : ℚ) ^ (p - k) * (c : ℚ) * (k.factorial : ℚ) * harmonic k ^ 2) :=
      ((((Rat.isModIntegral_one p).neg.pow (p - k)).mul (Rat.isModIntegral_natCast p c)).mul
        (Rat.isModIntegral_natCast p (k.factorial))).mul (hHkInt.pow 2)
    have heq :
        (p : ℚ) * ((-1 : ℚ) ^ (p - k) * (Nat.stirlingSecond p k : ℚ) * (k.factorial : ℚ) *
          harmonic k ^ 2) =
          (p : ℚ) ^ 2 * ((-1 : ℚ) ^ (p - k) * (c : ℚ) * (k.factorial : ℚ) * harmonic k ^ 2) := by
      rw [hcQ]
      ring
    rw [heq]
    exact Rat.qModEq_mul_prime_pow_zero hTermInt (le_refl 2)
  have h60 :
      Rat.QModEq (p ^ 2)
        ((p : ℚ) * ∑ k ∈ Finset.Icc 2 (p - 1),
          (-1 : ℚ) ^ (p - k) * (Nat.stirlingSecond p k : ℚ) * (k.factorial : ℚ) *
            harmonic k ^ 2) 0 := h6.congr rfl (by simp)
  exact ((((h12.add h3).add h4).add (Rat.QModEq.refl (p ^ 2) ((p - 1).factorial : ℚ))).add
    h60).congr rfl (by ring)

/-- Cumulative Bernoulli prime congruence: for every odd prime $p \ge 3$,
$\sum_{j=0}^p p B_j \equiv -1 \pmod p$. -/
theorem mul_sum_bernoulli_modEq_neg_one {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Rat.QModEq p (∑ j ∈ Finset.range (p + 1), (p : ℚ) * _root_.bernoulli j) (-1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hModP := (mul_sum_bernoulli_modEq_factorial_pred hp hp3).of_dvd (dvd_pow_self p two_ne_zero)
  have hWil : Rat.QModEq p ((p - 1).factorial : ℚ) (-1 : ℚ) := by
    rw [show (-1 : ℚ) = ((-1 : ℤ) : ℚ) by norm_num,
      show ((p - 1).factorial : ℚ) = (((p - 1).factorial : ℤ) : ℚ) by push_cast; rfl,
      Rat.qModEq_intCast_iff, Int.modEq_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [ZMod.wilsons_lemma p]
  exact hModP.trans hWil

/-- Intermediate modulo-$p^2$ cumulative Bernoulli congruence: for every odd prime $p \ge 3$,
$\sum_{j=2}^{p-3} p B_j \equiv -\frac{3p}{2} \pmod{p^2}$. -/
theorem mul_sum_bernoulli_sub_three_modEq_sq {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Rat.QModEq (p ^ 2) (∑ j ∈ Finset.Icc 2 (p - 3), (p : ℚ) * _root_.bernoulli j)
      (-3 * (p : ℚ) / 2) := by
  have hpOdd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hsplit :
      ∑ j ∈ Finset.range (p + 1), (p : ℚ) * _root_.bernoulli j =
        (p : ℚ) - (p : ℚ) / 2 + (p : ℚ) * _root_.bernoulli (p - 1) +
          ∑ j ∈ Finset.Icc 2 (p - 3), (p : ℚ) * _root_.bernoulli j := by
    rcases eq_or_lt_of_le hp3 with rfl | hp3lt
    · rw [Finset.Icc_eq_empty (by decide), Finset.sum_empty]
      simp [Finset.sum_range_succ, _root_.bernoulli_eq_zero_of_odd (by decide : Odd 3)]
      ring
    · have hp5 : 5 ≤ p := by omega
      rw [Finset.sum_range_succ, _root_.bernoulli_eq_zero_of_odd (Nat.odd_iff.mpr hpOdd) (by omega),
        mul_zero, add_zero]
      have hrange : Finset.range p = Finset.range ((p - 2) + 1 + 1) := by
        congr 1
        omega
      rw [hrange, Finset.sum_range_succ', Finset.sum_range_succ', _root_.bernoulli_zero,
        _root_.bernoulli_one]
      have hmid :
          ∑ x ∈ Finset.range (p - 2), (p : ℚ) * _root_.bernoulli (x + 2) =
            (p : ℚ) * _root_.bernoulli (p - 1) +
              ∑ j ∈ Finset.Icc 2 (p - 3), (p : ℚ) * _root_.bernoulli j := by
        have hreidx :
            ∑ x ∈ Finset.range (p - 2), (p : ℚ) * _root_.bernoulli (x + 2) =
              ∑ j ∈ Finset.Icc 2 (p - 1), (p : ℚ) * _root_.bernoulli j := by
          refine Finset.sum_bij (fun x _ ↦ x + 2)
            (fun x hx ↦ Finset.mem_Icc.mpr ⟨by omega, by
              have := Finset.mem_range.mp hx
              omega⟩)
            (fun _ _ _ _ h ↦ by omega)
            (fun j hj ↦ ⟨j - 2, Finset.mem_range.mpr (by
              have := Finset.mem_Icc.mp hj
              omega), by
              have := Finset.mem_Icc.mp hj
              omega⟩)
            (fun _ _ ↦ rfl)
        have hTop1 :
            ∑ j ∈ Finset.Icc 2 (p - 1), (p : ℚ) * _root_.bernoulli j =
              (∑ j ∈ Finset.Icc 2 (p - 2), (p : ℚ) * _root_.bernoulli j) +
                (p : ℚ) * _root_.bernoulli (p - 1) := by
          have hpEq : Finset.Icc 2 (p - 1) = Finset.Icc 2 ((p - 2) + 1) := by
            congr 1
            omega
          rw [hpEq, Finset.sum_Icc_succ_top (by omega), show p - 2 + 1 = p - 1 by omega]
        have hTop2 :
            ∑ j ∈ Finset.Icc 2 (p - 2), (p : ℚ) * _root_.bernoulli j =
              (∑ j ∈ Finset.Icc 2 (p - 3), (p : ℚ) * _root_.bernoulli j) +
                (p : ℚ) * _root_.bernoulli (p - 2) := by
          have hpEq : Finset.Icc 2 (p - 2) = Finset.Icc 2 ((p - 3) + 1) := by
            congr 1
            omega
          rw [hpEq, Finset.sum_Icc_succ_top (by omega), show p - 3 + 1 = p - 2 by omega]
        have hp2Odd : Odd (p - 2) := ⟨(p - 3) / 2, by omega⟩
        rw [hreidx, hTop1, hTop2, _root_.bernoulli_eq_zero_of_odd hp2Odd (by omega), mul_zero,
          add_zero, add_comm]
      rw [hmid]
      ring
  have hMod := (mul_sum_bernoulli_modEq_factorial_pred hp hp3).trans
    (glaisher_factorial_modEq_bernoulli hp hp3)
  rw [hsplit] at hMod
  exact (hMod.sub (Rat.QModEq.refl (p ^ 2)
    ((p : ℚ) - (p : ℚ) / 2 + (p : ℚ) * _root_.bernoulli (p - 1)))).congr
    (by ring) (by ring)

/-- Cumulative Bernoulli sum modulo $p$ from $j = 2$ to $p - 3$: for every odd prime $p \ge 3$,
$\sum_{j=2}^{p-3} B_j \equiv -\frac{3}{2} \pmod p$. -/
theorem sum_bernoulli_Icc_two_sub_three_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Rat.QModEq p (∑ j ∈ Finset.Icc 2 (p - 3), _root_.bernoulli j) (-3 / 2) := by
  have hSumInt : Rat.IsModIntegral p (∑ j ∈ Finset.Icc 2 (p - 3), _root_.bernoulli j) := by
    refine Rat.isModIntegral_sum _ _ fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjp : j ≤ p - 3 := (Finset.mem_Icc.mp hj).2
    exact isModIntegral_bernoulli_of_lt hp hj2 (by omega)
  have hRhsInt : Rat.IsModIntegral p (-3 / 2 : ℚ) :=
    (Rat.isModIntegral_div_two_pow (M := p) (k := 1) (-3)
      (two_coprime_of_odd_prime hp hp3)).congr (by norm_num)
  have hSq := mul_sum_bernoulli_sub_three_modEq_sq hp hp3
  rw [sq, ← Finset.mul_sum] at hSq
  have hSq' := hSq.congr rfl (by ring : -3 * (p : ℚ) / 2 = (p : ℚ) * (-3 / 2 : ℚ))
  exact hSq'.cancel_natCast_modulus hp.ne_zero hSumInt hRhsInt

/-- Cumulative Bernoulli congruence: for every prime $p \ge 5$,
$\sum_{j=0}^{p-3} B_j \equiv -1 \pmod p$. -/
theorem sum_bernoulli_sub_three_modEq_neg_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    Rat.QModEq p (∑ j ∈ Finset.range (p - 2), _root_.bernoulli j) (-1) := by
  have hrange : Finset.range (p - 2) = Finset.range ((p - 4) + 1 + 1) := by
    congr 1
    omega
  have hreidx :
      ∑ x ∈ Finset.range (p - 4), _root_.bernoulli (x + 2) =
        ∑ j ∈ Finset.Icc 2 (p - 3), _root_.bernoulli j := by
    refine Finset.sum_bij (fun x _ ↦ x + 2)
      (fun x hx ↦ Finset.mem_Icc.mpr ⟨by omega, by
        have := Finset.mem_range.mp hx
        omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨j - 2, Finset.mem_range.mpr (by
        have := Finset.mem_Icc.mp hj
        omega), by
        have := Finset.mem_Icc.mp hj
        omega⟩)
      (fun _ _ ↦ rfl)
  rw [hrange, Finset.sum_range_succ', Finset.sum_range_succ', _root_.bernoulli_zero,
    _root_.bernoulli_one]
  simp_rw [add_assoc, show (1 : ℕ) + 1 = 2 by rfl] at hreidx ⊢
  rw [hreidx]
  have hMod := (Rat.QModEq.refl p (1 + (-1 / 2 : ℚ))).add
    (sum_bernoulli_Icc_two_sub_three_modEq hp (by omega))
  exact hMod.congr (by ring) (by ring)

end CumulativeBernoulliCongruences

/-! ### Integral Relations, Middle Cauchy Sum, and Eq. (21) -/

section IntegralAndCauchyMidSum

private lemma ratCast_uniformUmbralEval (P : ℚ[X]) :
    ((Polynomial.uniformUmbralEval P : ℚ) : ℝ) =
      Polynomial.uniformUmbralEval (P.map (algebraMap ℚ ℝ)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Rat.cast_add, Polynomial.map_add, hp, hq]
  | monomial n c =>
    simp only [Polynomial.uniformUmbralEval_monomial, Polynomial.map_monomial,
      Algebra.algebraMap_self, eq_ratCast]
    push_cast
    rfl

/-- Unit-interval vanishing of Bernoulli polynomials: for every $n \ge 1$,
$\int_0^1 B_n(x)\,dx = 0$. -/
theorem intervalIntegral_bernoulli_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (0 : ℝ)..1, Polynomial.aeval x (Polynomial.bernoulli n) = 0 := by
  simp_rw [← bernoulliFun_eq_aeval]
  exact integral_bernoulliFun_eq_zero (by omega)

/-- Rational umbral-integral identity for Bernoulli polynomials: for every $n \ge 1$,
$\sum_{j=0}^n \binom{n}{j} \frac{B_j}{n - j + 1} = 0$. -/
theorem sum_choose_mul_bernoulli_div_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℚ) * _root_.bernoulli j / ((n : ℚ) - (j : ℚ) + 1) = 0 := by
  have hsum :
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℚ) * _root_.bernoulli j / ((n : ℚ) - (j : ℚ) + 1) =
        Polynomial.uniformUmbralEval (Polynomial.bernoulli n) := by
    rw [Polynomial.bernoulli, map_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Polynomial.uniformUmbralEval_monomial, Algebra.algebraMap_self, RingHom.id_apply,
      Nat.cast_sub hjn]
    ring
  rw [hsum]
  apply Rat.cast_injective (α := ℝ)
  rw [Rat.cast_zero, ratCast_uniformUmbralEval, Polynomial.uniformUmbralEval_eq_intervalIntegral]
  simp_rw [Polynomial.eval_map_algebraMap]
  exact intervalIntegral_bernoulli_eq_zero hn

/-- Unit-interval integral of ${}_H w_n^{(x)}$ in terms of Cauchy numbers of the first kind:
$\int_0^1 {}_H w_n^{(x)}\,dx = \sum_{k=1}^n \genfrac{\{}{\}}{0pt}{}{n}{k} c_k H_k$. -/
theorem intervalIntegral_Hw_eq_sum_cauchyNumber (n : ℕ) :
    ∫ x in (0 : ℝ)..1, Hw n x =
      ∑ k ∈ Finset.Icc 1 n,
        (Nat.stirlingSecond n k : ℝ) * (cauchyNumber k : ℝ) * (harmonic k : ℝ) := by
  simp_rw [Hw_eq_eval_descPochhammer]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [eq_ratCast]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      ← cauchyNumber_cast_real_eq_integral_descPochhammer]
  · intro k _
    exact (Continuous.intervalIntegrable (by fun_prop) 0 1)

/-- The middle Cauchy–Stirling–harmonic sum
$A(p) = \sum_{k=2}^{p-2} \sum_{j=1}^k \genfrac{\{}{\}}{0pt}{}{p}{k} \genfrac{[}{]}{0pt}{}{k}{j}
\frac{(-1)^{k-j}}{j + 1} H_k$. -/
def cauchyStirlingMidSum (p : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 2 (p - 2), ∑ j ∈ Finset.Icc 1 k,
    (Nat.stirlingSecond p k : ℚ) * (Nat.stirlingFirst k j : ℚ) *
      (-1 : ℚ) ^ (k - j) / ((j : ℚ) + 1) * harmonic k

/-- Definitional unfolding of `cauchyStirlingMidSum`. -/
theorem cauchyStirlingMidSum_def (p : ℕ) :
    cauchyStirlingMidSum p =
      ∑ k ∈ Finset.Icc 2 (p - 2), ∑ j ∈ Finset.Icc 1 k,
        (Nat.stirlingSecond p k : ℚ) * (Nat.stirlingFirst k j : ℚ) *
          (-1 : ℚ) ^ (k - j) / ((j : ℚ) + 1) * harmonic k :=
  rfl

/-- Cauchy-number form of `cauchyStirlingMidSum`:
$A(p) = \sum_{k=2}^{p-2} \genfrac{\{}{\}}{0pt}{}{p}{k} c_k H_k$. -/
theorem cauchyStirlingMidSum_eq_sum_cauchyNumber (p : ℕ) :
    cauchyStirlingMidSum p =
      ∑ k ∈ Finset.Icc 2 (p - 2), (Nat.stirlingSecond p k : ℚ) * cauchyNumber k * harmonic k := by
  rw [cauchyStirlingMidSum_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := by
    have := (Finset.mem_Icc.mp hk).1
    omega
  rw [cauchyNumber_eq_sum_stirlingFirst k hk1, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Expansion of $p \sum_{k=1}^p \genfrac{\{}{\}}{0pt}{}{p}{k} c_k H_k$ for an odd prime
$p \ge 3$ isolating the $k = 1, p - 1, p$ boundary terms from `cauchyStirlingMidSum p`. -/
theorem mul_sum_stirlingSecond_cauchyNumber_harmonic {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (p : ℚ) * ∑ k ∈ Finset.Icc 1 p, (Nat.stirlingSecond p k : ℚ) * cauchyNumber k * harmonic k =
      (p : ℚ) / 2 + (p : ℚ) * cauchyNumber p * harmonic (p - 1) + cauchyNumber p +
        (p : ℚ) * ((p : ℚ) - 1) / 2 * ((p : ℚ) * cauchyNumber (p - 1)) * harmonic (p - 1) +
        (p : ℚ) * cauchyStirlingMidSum p := by
  have hpQ0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let f : ℕ → ℚ := fun k ↦ (Nat.stirlingSecond p k : ℚ) * cauchyNumber k * harmonic k
  have hSplit :
      (∑ k ∈ Finset.Icc 1 p, f k) =
        f 1 + (∑ k ∈ Finset.Icc 2 (p - 2), f k) + f (p - 1) + f p := by
    have hTop : (∑ k ∈ Finset.Icc 1 p, f k) = (∑ k ∈ Finset.Icc 1 (p - 1), f k) + f p := by
      have hpEq : p = (p - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ p)).symm
      rw [hpEq, Finset.sum_Icc_succ_top (by omega)]
      simp
    have hPreTop :
        (∑ k ∈ Finset.Icc 1 (p - 1), f k) = (∑ k ∈ Finset.Icc 1 (p - 2), f k) + f (p - 1) := by
      have hpEq : p - 1 = (p - 2) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ p - 1)).symm
      rw [hpEq, Finset.sum_Icc_succ_top (by omega)]
    have hBot : (∑ k ∈ Finset.Icc 1 (p - 2), f k) = f 1 + ∑ k ∈ Finset.Icc 2 (p - 2), f k := by
      have hIcc : Finset.Icc 1 (p - 2) = insert 1 (Finset.Icc 2 (p - 2)) := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hIcc, Finset.sum_insert (by simp)]
    rw [hTop, hPreTop, hBot]
  have hf1 : f 1 = 1 / 2 := by
    dsimp only [f]
    have hSt1 : Nat.stirlingSecond p 1 = 1 := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ p)]
      exact Nat.stirlingSecond_one_right (p - 1)
    rw [hSt1, cauchyNumber_one, harmonic_succ, harmonic_zero]
    norm_num
  have hfPre :
      f (p - 1) = (p : ℚ) * ((p : ℚ) - 1) / 2 * cauchyNumber (p - 1) * harmonic (p - 1) := by
    dsimp only [f]
    have hStPre : Nat.stirlingSecond p (p - 1) = p.choose 2 := by
      have hpEq : p = (p - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ p)).symm
      conv_lhs =>
        arg 1
        rw [hpEq]
      rw [Nat.stirlingSecond_succ_self_left, ← hpEq]
    have hCh2 : (p.choose 2 : ℚ) = (p : ℚ) * ((p : ℚ) - 1) / 2 := by
      have hNat : 2 * p.choose 2 = p * (p - 1) := by
        simpa [Nat.factorial_two, Nat.descFactorial_succ, Nat.descFactorial_one, mul_comm] using
          (Nat.descFactorial_eq_factorial_mul_choose p 2).symm
      have hQ : (2 : ℚ) * (p.choose 2 : ℚ) = (p : ℚ) * ((p - 1 : ℕ) : ℚ) := by
        exact_mod_cast hNat
      rw [Nat.cast_sub (by omega), Nat.cast_one] at hQ
      linarith
    rw [hStPre, hCh2]
  have hfTop : f p = cauchyNumber p * (harmonic (p - 1) + 1 / (p : ℚ)) := by
    dsimp only [f]
    rw [Nat.stirlingSecond_self, Nat.cast_one, one_mul]
    conv_lhs =>
      arg 2
      rw [← Nat.sub_add_cancel (by omega : 1 ≤ p), harmonic_succ,
        Nat.sub_add_cancel (by omega : 1 ≤ p), ← one_div]
  change (p : ℚ) * ∑ k ∈ Finset.Icc 1 p, f k = _
  rw [hSplit, hf1, hfPre, hfTop, ← cauchyStirlingMidSum_eq_sum_cauchyNumber]
  field_simp [hpQ0]
  ring

/-- For every prime $p$, the middle Cauchy–Stirling sum `cauchyStirlingMidSum p` is $p$-integral. -/
theorem isModIntegral_cauchyStirlingMidSum {p : ℕ} (hp : p.Prime) :
    Rat.IsModIntegral p (cauchyStirlingMidSum p) := by
  rw [cauchyStirlingMidSum_eq_sum_cauchyNumber]
  refine Rat.isModIntegral_sum _ _ fun k hk ↦ ?_
  have hkGe : 2 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkLe : k ≤ p - 2 := (Finset.mem_Icc.mp hk).2
  have hcInt : Rat.IsModIntegral p (cauchyNumber k) :=
    isModIntegral_cauchyNumber_of_add_one_lt hp (by omega)
  have hhInt : Rat.IsModIntegral p (harmonic k) :=
    NumberTheory.isModIntegral_harmonic_of_lt hp (by omega)
  exact ((Rat.isModIntegral_natCast p (Nat.stirlingSecond p k)).mul hcInt).mul hhInt

/-- For every prime $p$, `cauchyStirlingMidSum p` vanishes modulo $p$. -/
theorem cauchyStirlingMidSum_modEq_zero {p : ℕ} (hp : p.Prime) :
    Rat.QModEq p (cauchyStirlingMidSum p) 0 := by
  rw [cauchyStirlingMidSum_eq_sum_cauchyNumber]
  have h0 : (0 : ℚ) = ∑ _k ∈ Finset.Icc 2 (p - 2), (0 : ℚ) := by simp
  rw [h0]
  refine Rat.QModEq.sum (Finset.Icc 2 (p - 2)) fun k hk ↦ ?_
  have hkGe : 2 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkLe : k ≤ p - 2 := (Finset.mem_Icc.mp hk).2
  have hDvd : p ∣ Nat.stirlingSecond p k := prime_dvd_stirlingSecond hp hkGe (by omega)
  obtain ⟨c, hc⟩ := hDvd
  have hcQ : (Nat.stirlingSecond p k : ℚ) = (p : ℚ) * (c : ℚ) := by exact_mod_cast hc
  have hTermInt : Rat.IsModIntegral p ((c : ℚ) * cauchyNumber k * harmonic k) :=
    ((Rat.isModIntegral_natCast p c).mul
      (isModIntegral_cauchyNumber_of_add_one_lt hp (by omega))).mul
      (NumberTheory.isModIntegral_harmonic_of_lt hp (by omega))
  have heq : (Nat.stirlingSecond p k : ℚ) * cauchyNumber k * harmonic k =
      (p : ℚ) ^ 1 * ((c : ℚ) * cauchyNumber k * harmonic k) := by
    rw [hcQ, pow_one]
    ring
  rw [heq]
  simpa only [pow_one] using Rat.qModEq_mul_prime_pow_zero (p := p) (k := 1) (m := 1) hTermInt
    (le_refl 1)

end IntegralAndCauchyMidSum

/-! ### Integral–Cauchy Expansion and Cauchy–Bernoulli Congruences -/

section CauchyBernoulliCongruences

private lemma uniformUmbralEval_Hw_X (n : ℕ) :
    Polynomial.uniformUmbralEval (Hw n (X : ℚ[X])) =
      ∑ k ∈ Finset.Icc 1 n, (Nat.stirlingSecond n k : ℚ) * cauchyNumber k * harmonic k := by
  rw [Hw_def]
  simp_rw [Polynomial.aeval_X_left_apply, Polynomial.algebraMap_eq, ← C_eq_natCast]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc, mul_comm (descPochhammer ℚ k) _, ← mul_assoc, ← map_mul,
    ← Polynomial.smul_eq_C_mul, LinearMap.map_smul, smul_eq_mul, ← cauchyNumber_def]
  ring

/-- Expansion of $\sum_{j=0}^n \frac{B_j}{n - j + 1}$ in terms of Cauchy numbers of the first
kind: for every $n \in \mathbb{N}$,
$$\sum_{j=0}^n \frac{B_j}{n - j + 1} = 1 - (n + 1) \sum_{k=1}^n
\genfrac{\{}{\}}{0pt}{}{n}{k} c_k H_k.$$ -/
theorem sum_bernoulli_div_eq_one_sub_sum_cauchyNumber (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), _root_.bernoulli j / ((n : ℚ) - (j : ℚ) + 1) =
      1 - ((n : ℚ) + 1) *
        ∑ k ∈ Finset.Icc 1 n, (Nat.stirlingSecond n k : ℚ) * cauchyNumber k * harmonic k := by
  cases n with
  | zero => norm_num
  | succ m =>
    set n := m + 1
    have hn : 1 ≤ n := by omega
    have h9 := congrArg Polynomial.uniformUmbralEval
      (sum_choose_sub_one_mul_bernoulli_div_mul_X_pow_eq hn)
    rw [map_sum, map_sub, uniformUmbralEval_Hw_X, ← Polynomial.smul_eq_C_mul, LinearMap.map_smul,
      Polynomial.uniformUmbralEval_X_pow, Algebra.algebraMap_self, RingHom.id_apply,
      smul_eq_mul] at h9
    have hlhs :
        ∑ j ∈ Finset.Icc 1 n,
          Polynomial.uniformUmbralEval
            (C (((n.choose j : ℚ) - 1) * (_root_.bernoulli j / (j : ℚ))) *
              (X : ℚ[X]) ^ (n - j)) =
          ∑ j ∈ Finset.Icc 1 n,
            ((n.choose j : ℚ) - 1) * (_root_.bernoulli j / (j : ℚ)) *
              (1 / ((n : ℚ) - (j : ℚ) + 1)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
      rw [← Polynomial.smul_eq_C_mul, LinearMap.map_smul, Polynomial.uniformUmbralEval_X_pow,
        Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul, Nat.cast_sub hjn]
    rw [hlhs] at h9
    have hmul := congrArg (((n : ℚ) + 1) * ·) h9
    rw [Finset.mul_sum] at hmul
    have hsplit :
        (∑ j ∈ Finset.Icc 1 n,
          ((n : ℚ) + 1) *
            (((n.choose j : ℚ) - 1) * (_root_.bernoulli j / (j : ℚ)) *
              (1 / ((n : ℚ) - (j : ℚ) + 1)))) =
          (∑ j ∈ Finset.Icc 1 n, ((n.choose j : ℚ) - 1) * _root_.bernoulli j / (j : ℚ)) +
            ∑ j ∈ Finset.Icc 1 n,
              ((n.choose j : ℚ) - 1) * _root_.bernoulli j / ((n : ℚ) - (j : ℚ) + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
      have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hden0 : ((n : ℚ) - (j : ℚ) + 1) ≠ 0 := by
        have : (j : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr hjn
        linarith
      field_simp [hj0, hden0]
      ring
    have hm1 := corollary1 hn (m := 1) le_rfl
    simp only [Nat.cast_one, one_pow, one_mul, mul_one, harmonic_succ, harmonic_zero, zero_add,
      inv_one, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, Nat.cast_zero,
      zero_pow (Nat.ne_of_gt hn), div_one, sub_zero] at hm1
    have hsub :
        (∑ j ∈ Finset.Icc 1 n,
          ((n.choose j : ℚ) - 1) * _root_.bernoulli j / ((n : ℚ) - (j : ℚ) + 1)) =
          (∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℚ) * _root_.bernoulli j / ((n : ℚ) - (j : ℚ) + 1)) -
            ∑ j ∈ Finset.range (n + 1), _root_.bernoulli j / ((n : ℚ) - (j : ℚ) + 1) := by
      have hzero :
          (∑ j ∈ Finset.range (n + 1),
            ((n.choose j : ℚ) - 1) * _root_.bernoulli j / ((n : ℚ) - (j : ℚ) + 1)) =
            ∑ j ∈ Finset.Icc 1 n,
              ((n.choose j : ℚ) - 1) * _root_.bernoulli j / ((n : ℚ) - (j : ℚ) + 1) := by
        rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, sub_self, zero_mul,
          zero_div, add_zero]
        refine Finset.sum_bij (fun x _ ↦ x + 1)
          (fun x hx ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos x, Finset.mem_range.mp hx⟩)
          (fun _ _ _ _ h ↦ by omega)
          (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by
            have := Finset.mem_Icc.mp hj
            omega), by
            have := Finset.mem_Icc.mp hj
            omega⟩)
          (fun _ _ ↦ rfl)
      rw [← hzero, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      ring
    rw [hsplit, hm1, hsub, sum_choose_mul_bernoulli_div_eq_zero hn, zero_sub] at hmul
    have hdenN : ((n : ℚ) + 1) ≠ 0 := by positivity
    have hrhs :
        ((n : ℚ) + 1) *
          ((∑ k ∈ Finset.Icc 1 n, (Nat.stirlingSecond n k : ℚ) * cauchyNumber k * harmonic k) -
            harmonic n * (1 / ((n : ℚ) + 1))) =
          ((n : ℚ) + 1) *
            (∑ k ∈ Finset.Icc 1 n, (Nat.stirlingSecond n k : ℚ) * cauchyNumber k * harmonic k) -
            harmonic n := by
      field_simp [hdenN]
    rw [hrhs] at hmul
    linarith

/-- Integral relation for the weighted Bernoulli sum: for every $n \in \mathbb{N}$,
$\sum_{j=0}^n \frac{B_j}{n - j + 1} = 1 - (n + 1) \int_0^1 {}_H w_n^{(x)}\,dx$. -/
theorem sum_bernoulli_div_eq_one_sub_integral_Hw (n : ℕ) :
    ((∑ j ∈ Finset.range (n + 1), _root_.bernoulli j / ((n : ℚ) - (j : ℚ) + 1) : ℚ) : ℝ) =
      1 - ((n : ℝ) + 1) * ∫ x in (0 : ℝ)..1, Hw n x := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (sum_bernoulli_div_eq_one_sub_sum_cauchyNumber n)
  rw [intervalIntegral_Hw_eq_sum_cauchyNumber]
  simpa using h

/-- Exact prime expansion of $p \sum_{j=0}^p \frac{B_j}{p - j + 1}$: for every odd prime
$p \ge 3$,
$$p \sum_{j=0}^p \frac{B_j}{p - j + 1} =
p - \frac{p^2}{2} - \frac{p}{2} - p^2 c_p H_{p-1} - p c_p H_{p-1} - p c_p - c_p -
\frac{p^2(p-1)}{2} p c_{p-1} H_{p-1} - \frac{p(p-1)}{2} p c_{p-1} H_{p-1} - p^2 A(p) -
p A(p).$$ -/
theorem mul_sum_bernoulli_div_eq {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (p : ℚ) * ∑ j ∈ Finset.range (p + 1), _root_.bernoulli j / ((p : ℚ) - (j : ℚ) + 1) =
      (p : ℚ) - (p : ℚ) ^ 2 / 2 - (p : ℚ) / 2 -
        (p : ℚ) ^ 2 * cauchyNumber p * harmonic (p - 1) -
        (p : ℚ) * cauchyNumber p * harmonic (p - 1) -
        (p : ℚ) * cauchyNumber p - cauchyNumber p -
        (p : ℚ) ^ 2 * ((p : ℚ) - 1) / 2 * ((p : ℚ) * cauchyNumber (p - 1)) * harmonic (p - 1) -
        (p : ℚ) * ((p : ℚ) - 1) / 2 * ((p : ℚ) * cauchyNumber (p - 1)) * harmonic (p - 1) -
        (p : ℚ) ^ 2 * cauchyStirlingMidSum p - (p : ℚ) * cauchyStirlingMidSum p := by
  have h19 := sum_bernoulli_div_eq_one_sub_sum_cauchyNumber p
  have h21 := mul_sum_stirlingSecond_cauchyNumber_harmonic hp hp3
  have hmul := congrArg ((p : ℚ) * ·) h19
  have hfac :
      (p : ℚ) * (1 - ((p : ℚ) + 1) *
        ∑ k ∈ Finset.Icc 1 p, (Nat.stirlingSecond p k : ℚ) * cauchyNumber k * harmonic k) =
        (p : ℚ) - ((p : ℚ) + 1) *
          ((p : ℚ) * ∑ k ∈ Finset.Icc 1 p,
            (Nat.stirlingSecond p k : ℚ) * cauchyNumber k * harmonic k) := by
    ring
  rw [hmul, hfac, h21]
  ring

/-- Modulo-$p^2$ Cauchy–Bernoulli congruence: for every odd prime $p \ge 3$,
$p \sum_{j=0}^p \frac{B_j}{p - j + 1} \equiv -\frac{p}{2} - c_p \pmod{p^2}$. -/
theorem mul_sum_bernoulli_div_modEq_sq {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Rat.QModEq (p ^ 2)
      ((p : ℚ) * ∑ j ∈ Finset.range (p + 1), _root_.bernoulli j / ((p : ℚ) - (j : ℚ) + 1))
      (-(p : ℚ) / 2 - cauchyNumber p) := by
  rw [mul_sum_bernoulli_div_eq hp hp3]
  have hHInt : Rat.IsModIntegral p (harmonic (p - 1)) :=
    NumberTheory.isModIntegral_harmonic_of_lt hp (by omega)
  have hCpInt : Rat.IsModIntegral p (cauchyNumber p) := isModIntegral_cauchyNumber_prime hp hp3
  have hMCpInt : Rat.IsModIntegral p ((p : ℚ) * cauchyNumber (p - 1)) :=
    isModIntegral_mul_cauchyNumber_pred_prime hp hp3
  have hHalfInt : Rat.IsModIntegral p (1 / 2 : ℚ) := isModIntegral_half hp hp3
  have hPSubHalfInt : Rat.IsModIntegral p (((p : ℚ) - 1) / 2) := by
    have heq : ((p : ℚ) - 1) / 2 = ((p : ℚ) - 1) * (1 / 2 : ℚ) := by ring
    rw [heq]
    exact ((Rat.isModIntegral_natCast p p).sub (Rat.isModIntegral_one p)).mul hHalfInt
  have hBabSq : Rat.QModEq (p ^ 2) ((p : ℚ) * harmonic (p - 1)) 0 := by
    have h0 : Rat.QModEq (p ^ 1) (harmonic (p - 1)) 0 := by
      simpa only [pow_one] using babbage_harmonic_pred_prime hp hp3
    have h := h0.mul_prime_pow_modulus (k := 1) (m := 1) (le_refl 1)
    simpa only [pow_one, mul_zero] using h
  have hDiffCp : Rat.QModEq (p ^ 2) ((p : ℚ) - (p : ℚ) * cauchyNumber p) 0 := by
    have h0 : Rat.QModEq (p ^ 1) (cauchyNumber p) 1 := by
      simpa only [pow_one] using cauchyNumber_prime_modEq_one hp hp3
    have h := h0.mul_prime_pow_modulus (k := 1) (m := 1) (le_refl 1)
    rw [show 1 + 1 = 2 from rfl, pow_one, mul_one] at h
    exact ((Rat.QModEq.refl (p ^ 2) (p : ℚ)).sub h).congr rfl (sub_self _)
  have hP2Half : Rat.QModEq (p ^ 2) ((p : ℚ) ^ 2 / 2) 0 := by
    rw [div_eq_mul_one_div]
    exact Rat.qModEq_mul_prime_pow_zero hHalfInt (le_refl 2)
  have hP2CpH : Rat.QModEq (p ^ 2) ((p : ℚ) ^ 2 * cauchyNumber p * harmonic (p - 1)) 0 := by
    rw [mul_assoc]
    exact Rat.qModEq_mul_prime_pow_zero (hCpInt.mul hHInt) (le_refl 2)
  have hPCpH : Rat.QModEq (p ^ 2) ((p : ℚ) * cauchyNumber p * harmonic (p - 1)) 0 := by
    have hCpSq : Rat.IsModIntegral (p ^ 2) (cauchyNumber p) :=
      (Rat.isModIntegral_pow_iff (by omega : 1 ≤ 2)).mpr hCpInt
    have heq :
        (p : ℚ) * cauchyNumber p * harmonic (p - 1) =
          cauchyNumber p * ((p : ℚ) * harmonic (p - 1)) := by ring
    rw [heq]
    simpa only [mul_zero] using hBabSq.mul_left hCpSq
  have hP2Pred :
      Rat.QModEq (p ^ 2)
        ((p : ℚ) ^ 2 * ((p : ℚ) - 1) / 2 * ((p : ℚ) * cauchyNumber (p - 1)) * harmonic (p - 1))
        0 := by
    have heq :
        (p : ℚ) ^ 2 * ((p : ℚ) - 1) / 2 * ((p : ℚ) * cauchyNumber (p - 1)) * harmonic (p - 1) =
          (p : ℚ) ^ 2 *
            ((((p : ℚ) - 1) / 2) * ((p : ℚ) * cauchyNumber (p - 1)) * harmonic (p - 1)) := by
      ring
    rw [heq]
    exact Rat.qModEq_mul_prime_pow_zero ((hPSubHalfInt.mul hMCpInt).mul hHInt) (le_refl 2)
  have hPPred :
      Rat.QModEq (p ^ 2)
        ((p : ℚ) * ((p : ℚ) - 1) / 2 * ((p : ℚ) * cauchyNumber (p - 1)) * harmonic (p - 1))
        0 := by
    have hCoeffSq :
        Rat.IsModIntegral (p ^ 2) ((((p : ℚ) - 1) / 2) * ((p : ℚ) * cauchyNumber (p - 1))) :=
      (Rat.isModIntegral_pow_iff (by omega : 1 ≤ 2)).mpr (hPSubHalfInt.mul hMCpInt)
    have heq :
        (p : ℚ) * ((p : ℚ) - 1) / 2 * ((p : ℚ) * cauchyNumber (p - 1)) * harmonic (p - 1) =
          ((((p : ℚ) - 1) / 2) * ((p : ℚ) * cauchyNumber (p - 1))) *
            ((p : ℚ) * harmonic (p - 1)) := by ring
    rw [heq]
    simpa only [mul_zero] using hBabSq.mul_left hCoeffSq
  have hP2A : Rat.QModEq (p ^ 2) ((p : ℚ) ^ 2 * cauchyStirlingMidSum p) 0 :=
    Rat.qModEq_mul_prime_pow_zero (isModIntegral_cauchyStirlingMidSum hp) (le_refl 2)
  have hPA : Rat.QModEq (p ^ 2) ((p : ℚ) * cauchyStirlingMidSum p) 0 := by
    have h0 : Rat.QModEq (p ^ 1) (cauchyStirlingMidSum p) 0 := by
      simpa only [pow_one] using cauchyStirlingMidSum_modEq_zero hp
    have h := h0.mul_prime_pow_modulus (k := 1) (m := 1) (le_refl 1)
    simpa only [pow_one, mul_zero] using h
  have hKeep := Rat.QModEq.refl (p ^ 2) (-(p : ℚ) / 2 - cauchyNumber p)
  have hcomb := (((((((hKeep.add hDiffCp).sub hP2Half).sub hP2CpH).sub hPCpH).sub hP2Pred).sub
    hPPred).sub hP2A).sub hPA
  exact hcomb.congr (by ring) (by ring)

/-- Cauchy–Bernoulli prime congruence: for every odd prime $p \ge 3$,
$p \sum_{j=0}^p \frac{B_j}{p - j + 1} \equiv -1 \pmod p$. -/
theorem mul_sum_bernoulli_div_modEq_neg_one {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Rat.QModEq p
      ((p : ℚ) * ∑ j ∈ Finset.range (p + 1), _root_.bernoulli j / ((p : ℚ) - (j : ℚ) + 1))
      (-1) := by
  have hModP := (mul_sum_bernoulli_div_modEq_sq hp hp3).of_dvd (dvd_pow_self p two_ne_zero)
  have hHalfP : Rat.QModEq p (-(p : ℚ) / 2) 0 := by
    have heq : -(p : ℚ) / 2 = (p : ℚ) ^ 1 * (-1 / 2 : ℚ) := by
      rw [pow_one]
      ring
    rw [heq]
    simpa only [pow_one] using Rat.qModEq_mul_prime_pow_zero (p := p) (k := 1) (m := 1)
      (isModIntegral_neg_half hp hp3) (le_refl 1)
  have hRhs : Rat.QModEq p (-(p : ℚ) / 2 - cauchyNumber p) (-1 : ℚ) :=
    (hHalfP.sub (cauchyNumber_prime_modEq_one hp hp3)).congr rfl (by norm_num)
  exact hModP.trans hRhs

end CauchyBernoulliCongruences

end Papers.arxiv_2602_03440
