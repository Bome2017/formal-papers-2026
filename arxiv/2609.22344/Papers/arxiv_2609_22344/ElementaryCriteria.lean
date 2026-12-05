module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shazali Abdalla Fadul, "A Criterion for
   classifying Elliptic curve that are unsolvable in the set integers", arXiv:2609.22344 (v1),
   https://arxiv.org/abs/2609.22344v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Elementary Prime-Divisor and Sum-of-Two-Squares Obstructions

This module formalizes Section 2 ("The Method of Proof") of Shazali Abdalla Fadul,
*A Criterion for classifying Elliptic curves that are unsolvable in the set integers $\mathbb{Z}^+$*
(`arXiv:2609.22344v1`).

## Main declarations

- `Papers.arxiv_2609_22344.exists_prime_dvd_four_mul_sub_one`: every positive integer of the form
  $n = 4m - 1$ ($m > 0$) admits a prime divisor $p \mid n$ satisfying $p \equiv 3 \pmod 4$ and
  $p \le n$.
- `Papers.arxiv_2609_22344.exists_sq_add_sq_of_forall_prime_dvd_not_mod_four_eq_three`: every
  natural number having no prime factor congruent to $3 \pmod 4$ is a sum of two squares.
- `Papers.arxiv_2609_22344.not_prime_mod_four_eq_three_dvd_sq_add_sq`: if $\alpha \in \mathbb{Z}$
  is nonzero and every prime divisor of $|\alpha|$ is congruent to $1 \pmod 4$, then no prime
  $q \equiv 3 \pmod 4$ divides $y^2 + \alpha^2$ for any $y \in \mathbb{Z}$.
- `Papers.arxiv_2609_22344.criterionPoly`: the auxiliary quadratic polynomial
  $f(x) = A \sum_{j=0}^2 \binom{3}{j} (x + 1)^{2 - j} (-1)^j + B(x - 1) + C$.
- `Papers.arxiv_2609_22344.sq_add_sq_ne_succ_mul_criterionPoly`: under the congruence conditions
  $-3A + C \equiv -1 \pmod 4$ and $A - B + C \equiv -1 \pmod 4$, the equation
  $y^2 + \alpha^2 = (x + 1) f(x)$ has no integer solutions with $x > 1$.

## Source correspondence

- `main__2_.tex` (`\label{thm1}`, lines 96–98):
  `Papers.arxiv_2609_22344.exists_prime_dvd_four_mul_sub_one`.
- `main__2_.tex` (`\label{thm2}`, lines 104–110):
  `Papers.arxiv_2609_22344.exists_sq_add_sq_of_forall_prime_dvd_not_mod_four_eq_three`,
  `Papers.arxiv_2609_22344.eq_sq_add_sq_iff_of_not_isSquare`,
  `Papers.arxiv_2609_22344.not_isSquare_eighteen_and_eq_sq_add_sq`,
  `Papers.arxiv_2609_22344.not_prime_mod_four_eq_three_dvd_sq_add_sq`.
- `main__2_.tex` (`\label{thm3}`, lines 123–136):
  `Papers.arxiv_2609_22344.criterionPoly`, `Papers.arxiv_2609_22344.criterionPoly_eq`,
  `Papers.arxiv_2609_22344.sq_add_sq_ne_succ_mul_criterionPoly`.

## Formalization Notes

- In `\label{thm2}` (`main__2_.tex`, lines 104–110), the backward implication (that a natural
  number with no prime factor of the form $4n - 1$ is a sum of two squares) holds unconditionally,
  whereas the forward implication fails for non-square numbers divisible by an even power of a
  prime $p \equiv 3 \pmod 4$, such as $18 = 3^2 + 3^2$. Both the unconditional backward implication
  and the exact prime-valuation characterization are formalized here.
-/

public section

namespace Papers.arxiv_2609_22344

/-! ### Prime divisors of $4m - 1$ and sums of two squares -/

/-- Every positive integer of the form $n = 4m - 1$ ($m > 0$) has a prime factor $p \mid n$
satisfying $p \equiv 3 \pmod 4$ and $p \le n$. -/
theorem exists_prime_dvd_four_mul_sub_one {m : ℕ} (hm : 0 < m) :
    ∃ p : ℕ, p.Prime ∧ p ∣ 4 * m - 1 ∧ p % 4 = 3 ∧ p ≤ 4 * m - 1 := by
  have haux : ∀ n : ℕ, n % 4 = 3 → ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 4 = 3 ∧ p ≤ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      have hn_pos : 0 < n := by omega
      let p := n.minFac
      have hp_prime : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      have hp_le : p ≤ n := Nat.le_of_dvd hn_pos hp_dvd
      have hp_odd : p % 2 = 1 := by
        by_contra h2
        have hp2 : p = 2 := hp_prime.eq_two_or_odd.resolve_right h2
        rw [hp2] at hp_dvd
        omega
      rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with hp1 | hp3
      · rcases hp_dvd with ⟨q, hq⟩
        have hq_pos : 0 < q := by
          rcases eq_or_ne q 0 with rfl | hq0 <;> omega
        have hq_lt : q < n := by
          have hp_gt : 1 < p := hp_prime.one_lt
          nlinarith
        have hq_mod : q % 4 = 3 := by
          have hp_eq : p = 4 * (p / 4) + 1 := by omega
          have hn_eq : p * q = 4 * ((p / 4) * q) + q := by nth_rw 1 [hp_eq]; ring
          omega
        obtain ⟨r, hr_prime, hr_dvd, hr3, hr_le⟩ := ih q hq_lt hq_mod
        exact ⟨r, hr_prime, dvd_trans hr_dvd ⟨p, by rw [hq, mul_comm]⟩, hr3, hr_le.trans hq_lt.le⟩
      · exact ⟨p, hp_prime, hp_dvd, hp3, hp_le⟩
  exact haux (4 * m - 1) (by omega)

/-- Any natural number $m$ whose prime divisors are all congruent to $1$ or $2$ modulo $4$
(i.e., not of the form $4n - 1$) can be written as $m = a^2 + b^2$ for some $a, b \in \mathbb{N}$.
-/
theorem exists_sq_add_sq_of_forall_prime_dvd_not_mod_four_eq_three {m : ℕ}
    (hm : ∀ p : ℕ, p.Prime → p ∣ m → p % 4 ≠ 3) :
    ∃ a b : ℕ, m = a ^ 2 + b ^ 2 := by
  rw [Nat.eq_sq_add_sq_iff]
  intro q hq hq3
  exact False.elim
    (hm q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq) hq3)

/-- Characterization of sums of two squares for non-square natural numbers $m$: $m = a^2 + b^2$
if and only if every prime factor $q \equiv 3 \pmod 4$ divides $m$ with even $q$-adic valuation. -/
theorem eq_sq_add_sq_iff_of_not_isSquare {m : ℕ} (_hm : ¬ IsSquare m) :
    (∃ a b : ℕ, m = a ^ 2 + b ^ 2) ↔
      ∀ q ∈ m.primeFactors, q % 4 = 3 → Even (padicValNat q m) :=
  Nat.eq_sq_add_sq_iff

/-- Counterexample to the literal forward implication of Theorem 2:
$18 = 3^2 + 3^2$ is not a perfect square and is a sum of two squares, yet it is divisible
by the prime $3 \equiv 3 \pmod 4$. -/
theorem not_isSquare_eighteen_and_eq_sq_add_sq :
    ¬ IsSquare (18 : ℕ) ∧ (∃ a b : ℕ, (18 : ℕ) = a ^ 2 + b ^ 2) ∧
      ∃ p : ℕ, p.Prime ∧ p ∣ 18 ∧ p % 4 = 3 := by
  refine ⟨?_, ⟨3, 3, by norm_num⟩, ⟨3, by decide, by norm_num, by norm_num⟩⟩
  rintro ⟨k, hk⟩
  have : k ≤ 4 := by nlinarith
  interval_cases k <;> omega

private lemma dvd_and_dvd_of_prime_mod_four_eq_three_dvd_sq_add_sq {p : ℕ} (hp : p.Prime)
    (hp3 : p % 4 = 3) {u v : ℤ} (huv : (p : ℤ) ∣ u ^ 2 + v ^ 2) :
    (p : ℤ) ∣ u ∧ (p : ℤ) ∣ v := by
  have : Fact p.Prime := ⟨hp⟩
  have hcast : ((u : ZMod p)) ^ 2 = -((v : ZMod p)) ^ 2 := by
    have hz : ((u ^ 2 + v ^ 2 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 huv
    push_cast at hz
    linear_combination hz
  by_cases hv0 : (v : ZMod p) = 0
  · have hvp : (p : ℤ) ∣ v := (ZMod.intCast_zmod_eq_zero_iff_dvd v p).1 hv0
    have hu0 : (u : ZMod p) = 0 := by
      rw [hv0] at hcast
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
        sq_eq_zero_iff] at hcast
      exact hcast
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd u p).1 hu0, hvp⟩
  · exact absurd hp3 (ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hv0 hcast)

/-- If $\alpha \in \mathbb{Z}$ is nonzero and every prime divisor of $|\alpha|$ satisfies
$p \equiv 1 \pmod 4$, then for every $y \in \mathbb{Z}$, no prime $q \equiv 3 \pmod 4$ divides
$y^2 + \alpha^2$. -/
theorem not_prime_mod_four_eq_three_dvd_sq_add_sq {α : ℤ}
    (hα : ∀ p : ℕ, p.Prime → p ∣ α.natAbs → p % 4 = 1) (y : ℤ)
    {q : ℕ} (hq : q.Prime) (hq3 : q % 4 = 3) :
    ¬ (q : ℤ) ∣ y ^ 2 + α ^ 2 := by
  intro hdvd
  have hqα : (q : ℤ) ∣ α := (dvd_and_dvd_of_prime_mod_four_eq_three_dvd_sq_add_sq hq hq3 hdvd).2
  have hq_nat : q ∣ α.natAbs := Int.ofNat_dvd_left.1 hqα
  have hq1 : q % 4 = 1 := hα q hq hq_nat
  omega

/-! ### Auxiliary polynomial $f(x)$ and main non-divisibility obstruction -/

/-- The auxiliary quadratic polynomial
$f(x) = A \sum_{j=0}^2 \binom{3}{j} (x + 1)^{2 - j} (-1)^j + B(x - 1) + C$. -/
def criterionPoly (A B C x : ℤ) : ℤ :=
  A * (∑ j ∈ Finset.range 3, (Nat.choose 3 j : ℤ) * (x + 1) ^ (2 - j) * (-1 : ℤ) ^ j) +
    B * (x - 1) + C

/-- Definitional unfolding of `criterionPoly`. -/
theorem criterionPoly_def (A B C x : ℤ) :
    criterionPoly A B C x =
      A * (∑ j ∈ Finset.range 3, (Nat.choose 3 j : ℤ) * (x + 1) ^ (2 - j) * (-1 : ℤ) ^ j) +
        B * (x - 1) + C := (rfl)

/-- Expanded quadratic normal form of `criterionPoly`:
$f(x) = A(x^2 - x + 1) + B(x - 1) + C$. -/
@[simp]
theorem criterionPoly_eq (A B C x : ℤ) :
    criterionPoly A B C x = A * (x ^ 2 - x + 1) + B * (x - 1) + C := by
  rw [criterionPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero]
  simp only [Nat.choose, Nat.reduceSub, Nat.sub_zero, Nat.cast_one, zero_add]
  ring

private lemma criterionPoly_four_mul_mod_four (A B C f : ℤ) :
    criterionPoly A B C (4 * f) % 4 = (A - B + C) % 4 := by
  rw [criterionPoly_eq]
  have h_eq : A * ((4 * f) ^ 2 - 4 * f + 1) + B * (4 * f - 1) + C =
      4 * (4 * A * f ^ 2 - A * f + B * f) + (A - B + C) := by ring
  omega

private lemma criterionPoly_four_mul_add_one_mod_four (A B C m : ℤ) :
    criterionPoly A B C (4 * m + 1) % 4 = (-3 * A + C) % 4 := by
  rw [criterionPoly_eq]
  have h_eq : A * ((4 * m + 1) ^ 2 - (4 * m + 1) + 1) + B * (4 * m + 1 - 1) + C =
      4 * (4 * A * m ^ 2 + A * m + A + B * m) + (-3 * A + C) := by ring
  omega

/-- For any integers $A, B, C, \alpha$ with $\alpha > 0$ odd, every prime divisor of $|\alpha|$
congruent to $1 \pmod 4$, $-3A + C \equiv -1 \pmod 4$, and $A - B + C \equiv -1 \pmod 4$, the
equation $y^2 + \alpha^2 = (x + 1) f(x)$ has no integer solutions with $x > 1$. -/
theorem sq_add_sq_ne_succ_mul_criterionPoly {A B C α : ℤ} (hα_pos : 0 < α) (hα_odd : Odd α)
    (hα_primes : ∀ p : ℕ, p.Prime → p ∣ α.natAbs → p % 4 = 1)
    (hAC : (-3 * A + C) % 4 = 3) (hABC : (A - B + C) % 4 = 3)
    {x y : ℤ} (hx : 1 < x) (_hy : 1 ≤ y) :
    y ^ 2 + α ^ 2 ≠ (x + 1) * criterionPoly A B C x := by
  intro heq
  have hpos_lhs : 0 < y ^ 2 + α ^ 2 := by
    have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα_pos
    nlinarith [sq_nonneg y]
  rcases (by omega : x % 4 = 3 ∨ x % 4 = 2 ∨ x % 4 = 0 ∨ x % 4 = 1) with hx3 | hx2 | hx0 | hx1
  · -- Case x = 4m - 1: RHS ≡ 0 (mod 4), whereas y² + α² ≡ 1 or 2 (mod 4) for odd α.
    obtain ⟨c, rfl⟩ := hα_odd
    have hy2_mod : y ^ 2 % 4 = 0 ∨ y ^ 2 % 4 = 1 := by
      rcases (by omega : y % 2 = 0 ∨ y % 2 = 1) with hy0 | hy1
      · left
        have hy_eq : y = 2 * (y / 2) := by omega
        have hy2 : y ^ 2 = 4 * (y / 2) ^ 2 := by nth_rw 1 [hy_eq]; ring
        omega
      · right
        have hy_eq : y = 2 * (y / 2) + 1 := by omega
        have hy2 : y ^ 2 = 4 * ((y / 2) ^ 2 + y / 2) + 1 := by nth_rw 1 [hy_eq]; ring
        omega
    have hα2_eq : (2 * c + 1) ^ 2 = 4 * (c ^ 2 + c) + 1 := by ring
    have hrhs_mod : ((x + 1) * criterionPoly A B C x) % 4 = 0 := by
      have hx_eq : x + 1 = 4 * (x / 4 + 1) := by omega
      rw [hx_eq, mul_assoc]
      omega
    omega
  · -- Case x = 2(2f + 1): x + 1 = 4(f + 1) - 1 has a prime divisor q ≡ 3 (mod 4).
    let m : ℕ := (x / 4 + 1).toNat
    have hm_pos : 0 < m := by omega
    have hx1_eq : x + 1 = ((4 * m - 1 : ℕ) : ℤ) := by omega
    obtain ⟨q, hq_prime, hq_dvd, hq3, _⟩ := exists_prime_dvd_four_mul_sub_one hm_pos
    have hq_dvd_x1 : (q : ℤ) ∣ x + 1 := by
      rw [hx1_eq]
      exact Int.ofNat_dvd.2 hq_dvd
    have hq_dvd_lhs : (q : ℤ) ∣ y ^ 2 + α ^ 2 := by
      rw [heq]
      exact dvd_mul_of_dvd_left hq_dvd_x1 _
    exact not_prime_mod_four_eq_three_dvd_sq_add_sq hα_primes y hq_prime hq3 hq_dvd_lhs
  · -- Case x = 2(2f): f(x) ≡ A - B + C ≡ 3 (mod 4) has a prime divisor q ≡ 3 (mod 4).
    have hf_mod : criterionPoly A B C x % 4 = 3 := by
      have hx_eq : x = 4 * (x / 4) := by omega
      rw [hx_eq, criterionPoly_four_mul_mod_four, hABC]
    have hf_pos : 0 < criterionPoly A B C x := by
      have hx1_pos : 0 < x + 1 := by omega
      nlinarith
    let m : ℕ := (criterionPoly A B C x / 4 + 1).toNat
    have hm_pos : 0 < m := by omega
    have hf_eq : criterionPoly A B C x = ((4 * m - 1 : ℕ) : ℤ) := by omega
    obtain ⟨q, hq_prime, hq_dvd, hq3, _⟩ := exists_prime_dvd_four_mul_sub_one hm_pos
    have hq_dvd_f : (q : ℤ) ∣ criterionPoly A B C x := by
      rw [hf_eq]
      exact Int.ofNat_dvd.2 hq_dvd
    have hq_dvd_lhs : (q : ℤ) ∣ y ^ 2 + α ^ 2 := by
      rw [heq]
      exact dvd_mul_of_dvd_right hq_dvd_f _
    exact not_prime_mod_four_eq_three_dvd_sq_add_sq hα_primes y hq_prime hq3 hq_dvd_lhs
  · -- Case x = 4m + 1: f(x) ≡ -3A + C ≡ 3 (mod 4) has a prime divisor q ≡ 3 (mod 4).
    have hf_mod : criterionPoly A B C x % 4 = 3 := by
      have hx_eq : x = 4 * (x / 4) + 1 := by omega
      rw [hx_eq, criterionPoly_four_mul_add_one_mod_four, hAC]
    have hf_pos : 0 < criterionPoly A B C x := by
      have hx1_pos : 0 < x + 1 := by omega
      nlinarith
    let m : ℕ := (criterionPoly A B C x / 4 + 1).toNat
    have hm_pos : 0 < m := by omega
    have hf_eq : criterionPoly A B C x = ((4 * m - 1 : ℕ) : ℤ) := by omega
    obtain ⟨q, hq_prime, hq_dvd, hq3, _⟩ := exists_prime_dvd_four_mul_sub_one hm_pos
    have hq_dvd_f : (q : ℤ) ∣ criterionPoly A B C x := by
      rw [hf_eq]
      exact Int.ofNat_dvd.2 hq_dvd
    have hq_dvd_lhs : (q : ℤ) ∣ y ^ 2 + α ^ 2 := by
      rw [heq]
      exact dvd_mul_of_dvd_right hq_dvd_f _
    exact not_prime_mod_four_eq_three_dvd_sq_add_sq hα_primes y hq_prime hq3 hq_dvd_lhs

end Papers.arxiv_2609_22344
