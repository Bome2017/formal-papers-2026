module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pagdame Tiebekabe, "The Diophantine
   equation $p^{x}+6^{y}=z^{2n}$: a complete solution for half of the primes", arXiv:2609.09214
   (v1), https://arxiv.org/abs/2609.09214. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09214.RamanujanNagellType

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Proof of the Main Theorem on $p^x + 6^y = z^{2n}$ (`arXiv:2609.09214v1`, Section 4)

This module formalizes Section 4 (`\label{sec:proof}`) of Pagdame Tiebekabe,
*The Diophantine equation $p^{x}+6^{y}=z^{2n}$: a complete solution for half of the primes*
(`arXiv:2609.09214v1`):

1. **Coprime factorization helpers** (`coprime_mul_eq_prime_pow`,
   `coprime_mul_eq_two_three_pow`, `even_y_reduction`, `odd_y_even_x_reduction`): exact
   algebraic reductions splitting $(z^n - 6^m)(z^n + 6^m) = p^x$ and
   $(z^n - p^a)(z^n + p^a) = 6^y$ for primes $p \ge 5$.
2. **Subsection 4.1 ($y = 1$)** (`no_sol_of_y_eq_one`): reduction modulo $p$ forces
   $\left(\frac{6}{p}\right) = 1$, contradicting $\left(\frac{6}{p}\right) = -1$.
3. **Subsection 4.2 ($y$ even)** (`unique_sol_of_y_even`): reduces to $z^n - 6^m = 1$ and
   $p^x = 2 \cdot 6^m + 1$, then applies `no_catalan_with_base_six`,
   `ramanujan_nagell_six_exp_eq_one`, and `two_mul_six_pow_add_one_modEq_24` to isolate
   $(p, n, x, y, z) = (13, 1, 1, 2, 7)$.
4. **Subsection 4.3 ($y \ge 3$ odd and $x$ odd)** (`no_sol_of_y_odd_x_odd`): reduction modulo $p$
   gives $\left(\frac{6^y}{p}\right) = \left(\frac{6}{p}\right)^y = -1$ against the square
   $(z^n)^2$.
5. **Subsection 4.4 ($y \ge 3$ odd and $x$ even)** (`no_sol_of_y_odd_x_even`): splits into
   $p^a = 3^y - 2^{y - 2}$ (ruled out modulo $5$ by `five_dvd_three_pow_sub_two_pow`) and
   $p^a = 2^{y - 2} 3^y - 1$ (ruled out via $p = 53$ for $y = 3$ and $p \equiv 23 \pmod{24}$
   for $y \ge 5$).
6. **Main Theorem 1.1** (`main_theorem`, `main_theorem_iff`, `\label{thm:main}`) and the
   **Branch Reduction for Primes $p \ge 5$** (`prime_five_le_eq_six_branches`).

## Main declarations

- `Papers.«arxiv-2609.09214».coprime_mul_eq_prime_pow`
- `Papers.«arxiv-2609.09214».coprime_mul_eq_two_three_pow`
- `Papers.«arxiv-2609.09214».even_y_reduction`
- `Papers.«arxiv-2609.09214».odd_y_even_x_reduction`
- `Papers.«arxiv-2609.09214».no_sol_of_y_eq_one`
- `Papers.«arxiv-2609.09214».unique_sol_of_y_even`
- `Papers.«arxiv-2609.09214».no_sol_of_y_odd_x_odd`
- `Papers.«arxiv-2609.09214».no_sol_of_y_odd_x_even`
- `Papers.«arxiv-2609.09214».main_theorem`
- `Papers.«arxiv-2609.09214».main_theorem_iff`
- `Papers.«arxiv-2609.09214».prime_five_le_eq_six_branches`

## Source correspondence

- `Tiebekabe-Diophantine-px-6y-z2n.tex`, Section 4 (`\label{sec:proof}`):
  - Subsection 4.1 (`The case y = 1`): `no_sol_of_y_eq_one`.
  - Subsection 4.2 (`The case y even`): `unique_sol_of_y_even`.
  - Subsection 4.3 (`The case y ≥ 3 odd and x odd`): `no_sol_of_y_odd_x_odd`.
  - Subsection 4.4 (`The case y ≥ 3 odd and x even`): `no_sol_of_y_odd_x_even`.
  - Theorem 1.1 (`\label{thm:main}`, `\label{eq:hyp}`): `main_theorem`, `main_theorem_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_09214

/-! ### 1. Coprime Factorization Helpers -/

/-- If $u, v \ge 1$ are coprime natural numbers with $u < v$ and $u v = p^x$ for a prime $p$,
then $u = 1$ and $v = p^x$. -/
theorem coprime_mul_eq_prime_pow {p u v x : ℕ} (hp : p.Prime) (hcop : u.Coprime v)
    (hlt : u < v) (hmul : u * v = p ^ x) :
    u = 1 ∧ v = p ^ x := by
  have hu1 : u = 1 := by
    by_contra hne1
    have hu0 : u ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hmul
      exact pow_ne_zero x hp.ne_zero hmul.symm
    obtain ⟨q, hq_prime, hq_dvd_u⟩ := Nat.exists_prime_and_dvd hne1
    have hq_dvd_px : q ∣ p ^ x := dvd_trans hq_dvd_u ⟨v, hmul.symm⟩
    have hq_eq_p : q = p :=
      (Nat.prime_dvd_prime_iff_eq hq_prime hp).mp (hq_prime.dvd_of_dvd_pow hq_dvd_px)
    have hp_dvd_u : p ∣ u := hq_eq_p ▸ hq_dvd_u
    have hv_ne1 : v ≠ 1 := by omega
    obtain ⟨r, hr_prime, hr_dvd_v⟩ := Nat.exists_prime_and_dvd hv_ne1
    have hr_dvd_px : r ∣ p ^ x := dvd_trans hr_dvd_v ⟨u, by rw [mul_comm, hmul]⟩
    have hr_eq_p : r = p :=
      (Nat.prime_dvd_prime_iff_eq hr_prime hp).mp (hr_prime.dvd_of_dvd_pow hr_dvd_px)
    have hp_dvd_v : p ∣ v := hr_eq_p ▸ hr_dvd_v
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hp_dvd_u, hp_dvd_v⟩ hcop
  refine ⟨hu1, ?_⟩
  rw [hu1, one_mul] at hmul
  exact hmul

/-- If $A, B \ge 1$ are coprime natural numbers with $A < B$ and $A B = 2^{y - 2} 3^y$ for
$y \ge 3$, then either $(A, B) = (1, 2^{y - 2} 3^y)$ or $(A, B) = (2^{y - 2}, 3^y)$. -/
theorem coprime_mul_eq_two_three_pow {A B y : ℕ} (hy3 : 3 ≤ y) (hcop : A.Coprime B)
    (hlt : A < B) (hmul : A * B = 2 ^ (y - 2) * 3 ^ y) :
    (A = 1 ∧ B = 2 ^ (y - 2) * 3 ^ y) ∨ (A = 2 ^ (y - 2) ∧ B = 3 ^ y) := by
  have hprime_dvd : ∀ q : ℕ, q.Prime → q ∣ A * B → q = 2 ∨ q = 3 := by
    intro q hq hq_dvd
    rw [hmul] at hq_dvd
    rcases (Nat.Prime.dvd_mul hq).mp hq_dvd with hq2 | hq3
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hq2))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow hq3))
  by_cases h2A : 2 ∣ A
  · have h2B : ¬ 2 ∣ B := fun h ↦
      Nat.Prime.not_coprime_iff_dvd.mpr ⟨2, Nat.prime_two, h2A, h⟩ hcop
    by_cases h3A : 3 ∣ A
    · exfalso
      have h3B : ¬ 3 ∣ B := fun h ↦
        Nat.Prime.not_coprime_iff_dvd.mpr ⟨3, Nat.prime_three, h3A, h⟩ hcop
      have hB1 : B = 1 := by
        by_contra hne1
        obtain ⟨q, hq, hqB⟩ := Nat.exists_prime_and_dvd hne1
        rcases hprime_dvd q hq (dvd_mul_of_dvd_right hqB A) with rfl | rfl
        · exact h2B hqB
        · exact h3B hqB
      have hpos : 0 < 2 ^ (y - 2) * 3 ^ y := by positivity
      rw [hB1, mul_one] at hmul
      omega
    · right
      have hcop3 : A.Coprime (3 ^ y) :=
        (Nat.prime_three.coprime_iff_not_dvd.mpr h3A).symm.pow_right y
      have hA_dvd2 : A ∣ 2 ^ (y - 2) := hcop3.dvd_of_dvd_mul_right ⟨B, hmul.symm⟩
      have hcop2 : B.Coprime (2 ^ (y - 2)) :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr h2B).symm.pow_right (y - 2)
      have hB_dvd3 : B ∣ 3 ^ y :=
        hcop2.dvd_of_dvd_mul_left ⟨A, by rw [mul_comm B A]; exact hmul.symm⟩
      have hA_eq : A = 2 ^ (y - 2) := by
        apply Nat.dvd_antisymm hA_dvd2
        apply Nat.dvd_of_mul_dvd_mul_right (by positivity : 0 < 3 ^ y)
        rw [← hmul]
        exact Nat.mul_dvd_mul_left A hB_dvd3
      have hB_eq : B = 3 ^ y := by
        apply Nat.mul_left_cancel (by positivity : 0 < 2 ^ (y - 2))
        nth_rw 1 [← hA_eq]
        exact hmul
      exact ⟨hA_eq, hB_eq⟩
  · by_cases h3A : 3 ∣ A
    · exfalso
      have h3B : ¬ 3 ∣ B := fun h ↦
        Nat.Prime.not_coprime_iff_dvd.mpr ⟨3, Nat.prime_three, h3A, h⟩ hcop
      have hcop2 : A.Coprime (2 ^ (y - 2)) :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr h2A).symm.pow_right (y - 2)
      have hA_dvd3 : A ∣ 3 ^ y :=
        hcop2.dvd_of_dvd_mul_left ⟨B, hmul.symm⟩
      have hcop3 : B.Coprime (3 ^ y) :=
        (Nat.prime_three.coprime_iff_not_dvd.mpr h3B).symm.pow_right y
      have hB_dvd2 : B ∣ 2 ^ (y - 2) :=
        hcop3.dvd_of_dvd_mul_right ⟨A, by rw [mul_comm B A]; exact hmul.symm⟩
      have hA_le : A ≤ 3 ^ y := Nat.le_of_dvd (by positivity) hA_dvd3
      have hB_le : B ≤ 2 ^ (y - 2) := Nat.le_of_dvd (by positivity) hB_dvd2
      have h2_lt_3 : 2 ^ (y - 2) < 3 ^ y := by
        calc 2 ^ (y - 2) ≤ 2 ^ y := Nat.pow_le_pow_right (by decide) (by omega)
          _ < 3 ^ y := Nat.pow_lt_pow_left (by decide) (by omega)
      have hA_eq : A = 3 ^ y := by
        apply Nat.dvd_antisymm hA_dvd3
        apply Nat.dvd_of_mul_dvd_mul_right (by positivity : 0 < 2 ^ (y - 2))
        rw [mul_comm (3 ^ y), ← hmul]
        exact Nat.mul_dvd_mul_left A hB_dvd2
      omega
    · left
      have hA1 : A = 1 := by
        by_contra hne1
        obtain ⟨q, hq, hqA⟩ := Nat.exists_prime_and_dvd hne1
        rcases hprime_dvd q hq (dvd_mul_of_dvd_left hqA B) with rfl | rfl
        · exact h2A hqA
        · exact h3A hqA
      refine ⟨hA1, ?_⟩
      rw [hA1, one_mul] at hmul
      exact hmul

/-- Coprime factorization for $y = 2m$ even (`\label{eq:catalanstep}`): if $p \ge 5$ is prime
and $p^x + 6^{2m} = z^{2n}$, then $z^n - 6^m = 1$ and $p^x = 2 \cdot 6^m + 1$. -/
theorem even_y_reduction {p n x m z : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (heq : p ^ x + 6 ^ (2 * m) = z ^ (2 * n)) :
    z ^ n - 6 ^ m = 1 ∧ p ^ x = 2 * 6 ^ m + 1 := by
  have h6m_le : 6 ^ m ≤ z ^ n := by
    by_contra! hlt
    have h6_2m : z ^ (2 * n) < 6 ^ (2 * m) := by
      calc z ^ (2 * n) = (z ^ n) ^ 2 := by rw [mul_comm 2 n, pow_mul]
        _ < (6 ^ m) ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
        _ = 6 ^ (2 * m) := by rw [← pow_mul, mul_comm m 2]
    omega
  have hprod : (z ^ n - 6 ^ m) * (z ^ n + 6 ^ m) = p ^ x := by
    zify [h6m_le]
    have heqZ : (p : ℤ) ^ x + (6 : ℤ) ^ (2 * m) = (z : ℤ) ^ (2 * n) := by exact_mod_cast heq
    calc ((z : ℤ) ^ n - (6 : ℤ) ^ m) * ((z : ℤ) ^ n + (6 : ℤ) ^ m) =
          ((z : ℤ) ^ n) ^ 2 - ((6 : ℤ) ^ m) ^ 2 := by ring
      _ = (z : ℤ) ^ (2 * n) - (6 : ℤ) ^ (2 * m) := by
          rw [← pow_mul, ← pow_mul, mul_comm n 2, mul_comm m 2]
      _ = (p : ℤ) ^ x := by linarith
  have hcop_p6 : p.Coprime 6 := by
    rw [show (6 : ℕ) = 2 * 3 by decide]
    refine Nat.Coprime.mul_right ?_ ?_
    · exact hp.coprime_iff_not_dvd.mpr fun h ↦ by
        have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
        omega
    · exact hp.coprime_iff_not_dvd.mpr fun h ↦ by
        have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h
        omega
  have hcop : (z ^ n - 6 ^ m).Coprime (z ^ n + 6 ^ m) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd (z ^ n - 6 ^ m) (z ^ n + 6 ^ m)
    have hg_dvd_px : g ∣ p ^ x :=
      dvd_trans (Nat.gcd_dvd_left _ _) ⟨z ^ n + 6 ^ m, hprod.symm⟩
    have hg_dvd_2_6m : g ∣ 2 * 6 ^ m := by
      have hdiff : (z ^ n + 6 ^ m) - (z ^ n - 6 ^ m) = 2 * 6 ^ m := by omega
      rw [← hdiff]
      exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have hcop_px : (p ^ x).Coprime (2 * 6 ^ m) := by
      refine Nat.Coprime.pow_left x (Nat.Coprime.mul_right ?_ (hcop_p6.pow_right m))
      exact hp.coprime_iff_not_dvd.mpr fun h ↦ by
        have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
        omega
    exact Nat.eq_one_of_dvd_coprimes hcop_px hg_dvd_px hg_dvd_2_6m
  have hlt : z ^ n - 6 ^ m < z ^ n + 6 ^ m := by
    have : 0 < 6 ^ m := by positivity
    omega
  obtain ⟨hsub1, hadd_px⟩ := coprime_mul_eq_prime_pow hp hcop hlt hprod
  exact ⟨hsub1, by omega⟩

/-- Coprime factorization for $y \ge 3$ odd and $x = 2a$ even (Subsection 4.4): if $p \ge 5$ is
prime, $y \ge 3$ is odd, and $p^{2a} + 6^y = z^{2n}$, then either $p^a = 3^y - 2^{y - 2}$ or
$p^a = 2^{y - 2} 3^y - 1$. -/
theorem odd_y_even_x_reduction {p n a y z : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hy3 : 3 ≤ y)
    (heq : p ^ (2 * a) + 6 ^ y = z ^ (2 * n)) :
    p ^ a = 3 ^ y - 2 ^ (y - 2) ∨ p ^ a = 2 ^ (y - 2) * 3 ^ y - 1 := by
  have hpa_le : p ^ a ≤ z ^ n := by
    by_contra! hlt
    have h_lt : z ^ (2 * n) < p ^ (2 * a) := by
      calc z ^ (2 * n) = (z ^ n) ^ 2 := by rw [mul_comm 2 n, pow_mul]
        _ < (p ^ a) ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
        _ = p ^ (2 * a) := by rw [← pow_mul, mul_comm a 2]
    have hpos : 0 < 6 ^ y := by positivity
    linarith
  have hprod : (z ^ n - p ^ a) * (z ^ n + p ^ a) = 6 ^ y := by
    zify [hpa_le]
    have heqZ : (p : ℤ) ^ (2 * a) + (6 : ℤ) ^ y = (z : ℤ) ^ (2 * n) := by exact_mod_cast heq
    calc ((z : ℤ) ^ n - (p : ℤ) ^ a) * ((z : ℤ) ^ n + (p : ℤ) ^ a) =
          ((z : ℤ) ^ n) ^ 2 - ((p : ℤ) ^ a) ^ 2 := by ring
      _ = (z : ℤ) ^ (2 * n) - (p : ℤ) ^ (2 * a) := by
          rw [← pow_mul, ← pow_mul, mul_comm n 2, mul_comm a 2]
      _ = (6 : ℤ) ^ y := by linarith
  have hp_odd : Odd p := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact Nat.odd_iff.mpr hodd
  have hz_odd : Odd z := by
    by_contra hnot
    obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp hnot
    have hn0 : 2 * n ≠ 0 := by
      by_contra hn0
      rw [hn0, pow_zero] at heq
      have h6_ge : 6 ^ 3 ≤ 6 ^ y := Nat.pow_le_pow_right (by decide) hy3
      have hpa_pos : 0 < p ^ (2 * a) := by positivity
      omega
    have h2_z : 2 ∣ (k + k) ^ (2 * n) := dvd_pow ⟨k, by omega⟩ hn0
    have h2_6 : 2 ∣ 6 ^ y := dvd_pow ⟨3, by decide⟩ (by omega)
    have hsub_pa : p ^ (2 * a) = (k + k) ^ (2 * n) - 6 ^ y := by omega
    have h2_p : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow
      (by rw [hsub_pa]; exact Nat.dvd_sub h2_z h2_6)
    have hp2 : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2_p
    omega
  have h2_sub : 2 ∣ z ^ n - p ^ a := by
    obtain ⟨u, hu⟩ := hz_odd.pow
    obtain ⟨v, hv⟩ := hp_odd.pow
    refine ⟨u - v, ?_⟩
    zify [hpa_le]
    have huZ : ((z ^ n : ℕ) : ℤ) = 2 * (u : ℤ) + 1 := by exact_mod_cast hu
    have hvZ : ((p ^ a : ℕ) : ℤ) = 2 * (v : ℤ) + 1 := by exact_mod_cast hv
    have huv : v ≤ u := by omega
    rw [Nat.cast_sub huv]
    linarith
  have h2_add : 2 ∣ z ^ n + p ^ a :=
    even_iff_two_dvd.mp (hz_odd.pow.add_odd hp_odd.pow)
  set A := (z ^ n - p ^ a) / 2
  set B := (z ^ n + p ^ a) / 2
  have h2A : 2 * A = z ^ n - p ^ a := Nat.mul_div_cancel' h2_sub
  have h2B : 2 * B = z ^ n + p ^ a := Nat.mul_div_cancel' h2_add
  have hAB_mul : A * B = 2 ^ (y - 2) * 3 ^ y := by
    apply Nat.mul_left_cancel (by decide : 0 < 4)
    have hy_eq : y = 2 + (y - 2) := by omega
    have h2y : 2 ^ y = 4 * 2 ^ (y - 2) := by
      rw [hy_eq, pow_add]
      norm_num
    calc 4 * (A * B) = (2 * A) * (2 * B) := by ring
      _ = (z ^ n - p ^ a) * (z ^ n + p ^ a) := by rw [h2A, h2B]
      _ = 6 ^ y := hprod
      _ = 2 ^ y * 3 ^ y := by rw [show (6 : ℕ) = 2 * 3 by decide, mul_pow]
      _ = 4 * (2 ^ (y - 2) * 3 ^ y) := by rw [h2y]; ring
  have hBA_sub : B - A = p ^ a := by omega
  have hAB_lt : A < B := by
    have : 0 < p ^ a := by positivity
    omega
  have hcop_AB : A.Coprime B := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd A B
    have hg_pa : g ∣ p ^ a := by
      rw [← hBA_sub]
      exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have hg_23 : g ∣ 2 ^ (y - 2) * 3 ^ y :=
      dvd_trans (Nat.gcd_dvd_left _ _) ⟨B, hAB_mul.symm⟩
    have hcop_rhs : (p ^ a).Coprime (2 ^ (y - 2) * 3 ^ y) := by
      refine Nat.Coprime.pow_left a (Nat.Coprime.mul_right ?_ ?_)
      · exact Nat.Coprime.pow_right (y - 2)
          (hp.coprime_iff_not_dvd.mpr fun h ↦ by
            have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
            omega)
      · exact Nat.Coprime.pow_right y
          (hp.coprime_iff_not_dvd.mpr fun h ↦ by
            have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h
            omega)
    exact Nat.eq_one_of_dvd_coprimes hcop_rhs hg_pa hg_23
  rcases coprime_mul_eq_two_three_pow hy3 hcop_AB hAB_lt hAB_mul with ⟨hA1, hB⟩ | ⟨hA, hB⟩
  · right
    omega
  · left
    omega

/-! ### 2. The Four Cases of Section 4 -/

/-- **Subsection 4.1 (`The case y = 1`)**: for a prime $p$ with $\left(\frac{6}{p}\right) = -1$
and positive integers $n, x, z \ge 1$, $p^x + 6^1 \ne z^{2n}$. -/
theorem no_sol_of_y_eq_one {p : ℕ} [Fact p.Prime] (hleg : legendreSym p 6 = -1)
    {x z : ℕ} (hx : 1 ≤ x) (n : ℕ) :
    p ^ x + 6 ^ 1 ≠ z ^ (2 * n) := by
  intro heq
  have hp5 : 5 ≤ p := five_le_of_legendreSym_six_eq_neg_one hleg
  have hmod : ((6 : ℤ) : ZMod p) = ((z ^ n : ℕ) : ZMod p) ^ 2 := by
    have hcast : ((p ^ x + 6 : ℕ) : ZMod p) = ((z ^ (2 * n) : ℕ) : ZMod p) := by
      rw [pow_one] at heq
      exact congrArg (Nat.cast (R := ZMod p)) heq
    push_cast at hcast
    have hx0 : x ≠ 0 := by omega
    have hpx0 : ((p : ZMod p) ^ x) = 0 := by rw [ZMod.natCast_self, zero_pow hx0]
    rw [hpx0, zero_add] at hcast
    push_cast
    rw [hcast, mul_comm 2 n, pow_mul]
  have h6_ne0 : ((6 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    rw [← legendreSym.eq_zero_iff] at h0
    omega
  have h1 : legendreSym p 6 = 1 :=
    (legendreSym.eq_one_iff p h6_ne0).mpr ⟨((z ^ n : ℕ) : ZMod p), by rw [← sq]; exact hmod⟩
  omega

/-- **Subsection 4.2 (`The case y even`)**: for a prime $p$ with $\left(\frac{6}{p}\right) = -1$
and positive integers $n, x, y, z \ge 1$ with $y$ even, if $p^x + 6^y = z^{2n}$, then
$(p, n, x, y, z) = (13, 1, 1, 2, 7)$. -/
theorem unique_sol_of_y_even {p : ℕ} [Fact p.Prime] (hleg : legendreSym p 6 = -1)
    {n x y z : ℕ} (hn : 1 ≤ n) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hy_even : Even y)
    (heq : p ^ x + 6 ^ y = z ^ (2 * n)) :
    p = 13 ∧ n = 1 ∧ x = 1 ∧ y = 2 ∧ z = 7 := by
  have hp : p.Prime := Fact.out
  have hp5 : 5 ≤ p := five_le_of_legendreSym_six_eq_neg_one hleg
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hy_even
  have hm1 : 1 ≤ m := by omega
  obtain ⟨hzn_sub, hpx_eq⟩ := even_y_reduction hp hp5 heq
  have hn1 : n = 1 := by
    by_contra hn_ne1
    have hn2 : 2 ≤ n := by omega
    have h6m_le : 1 ≤ 6 ^ m := Nat.one_le_pow m 6 (by decide)
    exact no_catalan_with_base_six hn2 hm1 (by omega : z ^ n = 6 ^ m + 1)
  subst hn1
  have hx1 : x = 1 := ramanujan_nagell_six_exp_eq_one hp5 hx hm1 hpx_eq
  subst hx1
  rw [pow_one] at hpx_eq
  have hm_eq1 : m = 1 := by
    by_contra hm_ne1
    have hm2 : 2 ≤ m := by omega
    have hleg1 := (two_mul_six_pow_add_one_modEq_24 hm2 hpx_eq).2
    omega
  subst hm_eq1
  norm_num at hpx_eq hzn_sub
  exact ⟨hpx_eq, rfl, rfl, rfl, by omega⟩

/-- **Subsection 4.3 (`The case y ≥ 3 odd and x odd`)**: for a prime $p$ with
$\left(\frac{6}{p}\right) = -1$ and odd positive integers $x, y \ge 1$, $p^x + 6^y \ne z^{2n}$. -/
theorem no_sol_of_y_odd_x_odd {p : ℕ} [Fact p.Prime] (hleg : legendreSym p 6 = -1)
    {n x y z : ℕ} (hx : 1 ≤ x) (hy_odd : Odd y)
    (heq : p ^ x + 6 ^ y = z ^ (2 * n)) :
    False := by
  have hp5 : 5 ≤ p := five_le_of_legendreSym_six_eq_neg_one hleg
  have hmod : ((6 ^ y : ℤ) : ZMod p) = ((z ^ n : ℕ) : ZMod p) ^ 2 := by
    have hcast : ((p ^ x + 6 ^ y : ℕ) : ZMod p) = ((z ^ (2 * n) : ℕ) : ZMod p) :=
      congrArg (Nat.cast (R := ZMod p)) heq
    push_cast at hcast
    have hx0 : x ≠ 0 := by omega
    have hpx0 : ((p : ZMod p) ^ x) = 0 := by rw [ZMod.natCast_self, zero_pow hx0]
    rw [hpx0, zero_add] at hcast
    push_cast
    rw [hcast, mul_comm 2 n, pow_mul]
  have h6_ne0 : ((6 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    rw [← legendreSym.eq_zero_iff] at h0
    omega
  have h6y_ne0 : ((6 ^ y : ℤ) : ZMod p) ≠ 0 := by
    push_cast
    have h6_ne0' : (6 : ZMod p) ≠ 0 := by exact_mod_cast h6_ne0
    exact pow_ne_zero y h6_ne0'
  have hleg_sq : legendreSym p (6 ^ y) = 1 :=
    (legendreSym.eq_one_iff p h6y_ne0).mpr ⟨((z ^ n : ℕ) : ZMod p), by rw [← sq]; exact hmod⟩
  have hleg_pow : ∀ m : ℕ, legendreSym p (6 ^ m) = (legendreSym p 6) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, legendreSym.mul, ih]
  rw [hleg_pow y, hleg, hy_odd.neg_one_pow] at hleg_sq
  omega

/-- **Subsection 4.4 (`The case y ≥ 3 odd and x even`)**: for a prime $p$ with
$\left(\frac{6}{p}\right) = -1$, odd $y \ge 3$, and even $x \ge 2$, $p^x + 6^y \ne z^{2n}$. -/
theorem no_sol_of_y_odd_x_even {p : ℕ} [Fact p.Prime] (hleg : legendreSym p 6 = -1)
    {n x y z : ℕ} (hx : 1 ≤ x) (hx_even : Even x) (hy3 : 3 ≤ y) (hy_odd : Odd y)
    (heq : p ^ x + 6 ^ y = z ^ (2 * n)) :
    False := by
  have hp : p.Prime := Fact.out
  have hp5 : 5 ≤ p := five_le_of_legendreSym_six_eq_neg_one hleg
  obtain ⟨a, rfl⟩ := even_iff_two_dvd.mp hx_even
  have ha1 : 1 ≤ a := by omega
  rcases odd_y_even_x_reduction hp hp5 hy3 heq with hcase1 | hcase2
  · have h5_dvd : 5 ∣ p ^ a := by
      rw [hcase1]
      exact five_dvd_three_pow_sub_two_pow hy3 hy_odd
    have hp5_eq : 5 = p :=
      (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp (Nat.prime_five.dvd_of_dvd_pow h5_dvd)
    have hleg5 : @legendreSym 5 ⟨Nat.prime_five⟩ 6 = 1 :=
      (@legendreSym.eq_one_iff 5 ⟨Nat.prime_five⟩ 6 (by decide)).mpr ⟨1, by decide⟩
    subst hp5_eq
    omega
  · by_cases hy3_eq : y = 3
    · subst hy3_eq
      norm_num at hcase2
      have h53_dvd : 53 ∣ p ^ a := ⟨1, by omega⟩
      have hp53 : 53 = p :=
        (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 53) hp).mp
          ((by decide : Nat.Prime 53).dvd_of_dvd_pow h53_dvd)
      have hleg53 : @legendreSym 53 ⟨by decide⟩ 6 = 1 :=
        (@legendreSym.eq_one_iff 53 ⟨by decide⟩ 6 (by decide)).mpr ⟨35, by decide⟩
      subst hp53
      omega
    · have hy5 : 5 ≤ y := by
        obtain ⟨k, rfl⟩ := hy_odd
        omega
      have h24_dvd : 24 ∣ 2 ^ (y - 2) * 3 ^ y := by
        have hy2_split : y - 2 = (y - 5) + 3 := by omega
        have hy_split : y = (y - 1) + 1 := by omega
        rw [hy2_split, pow_add]
        nth_rw 2 [hy_split]
        rw [pow_add]
        exact ⟨2 ^ (y - 5) * 3 ^ (y - 1), by ring⟩
      have hpa_pos : 1 ≤ p ^ a := Nat.one_le_pow a p (by omega)
      have hmod3 : p ^ a % 3 = 2 := by
        obtain ⟨q, hq⟩ := h24_dvd
        omega
      have hmod8 : p ^ a % 8 = 7 := by
        obtain ⟨q, hq⟩ := h24_dvd
        omega
      have ha_odd : Odd a := by
        by_contra hnot
        obtain ⟨b, rfl⟩ := Nat.not_odd_iff_even.mp hnot
        have hp_cop3 : Nat.Coprime p 3 :=
          hp.coprime_iff_not_dvd.mpr fun h ↦ by
            have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h
            omega
        have hsq3 : (p ^ b) ^ 2 % 3 = 1 := by
          have hmod_cases : (p ^ b) % 3 = 1 ∨ (p ^ b) % 3 = 2 := by
            have hne0 : (p ^ b) % 3 ≠ 0 := fun h0 ↦
              Nat.Prime.not_coprime_iff_dvd.mpr
                ⟨3, Nat.prime_three, Nat.dvd_of_mod_eq_zero h0, dvd_rfl⟩ (hp_cop3.pow_left b)
            omega
          rcases hmod_cases with h1 | h2
          · rw [sq, Nat.mul_mod, h1]
          · rw [sq, Nat.mul_mod, h2]
        have hpb : p ^ (b + b) = (p ^ b) ^ 2 := by rw [pow_add, sq]
        rw [hpb] at hmod3
        omega
      have hp_mod3 : p % 3 = 2 := by
        by_contra hne2
        have hne0 : p % 3 ≠ 0 := fun h0 ↦ by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)
          omega
        have hp_mod1 : p % 3 = 1 := by omega
        have hpa1 : p ^ a % 3 = 1 := by
          rw [Nat.pow_mod, hp_mod1, one_pow]
          norm_num
        omega
      have hp_mod8 : p % 8 = 7 := by
        obtain ⟨b, rfl⟩ := ha_odd
        have hp_odd' : p % 2 = 1 := by
          rcases hp.eq_two_or_odd with rfl | hodd
          · omega
          · exact hodd
        have hsq8 : (p ^ 2) % 8 = 1 := by
          have hmod_cases : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
          rcases hmod_cases with h | h | h | h <;> rw [sq, Nat.mul_mod, h]
        have hpow8 : p ^ (2 * b + 1) % 8 = p % 8 := by
          rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hsq8, one_pow]
          simp
        omega
      have hp_mod24 : p % 24 = 23 := by omega
      have hleg1 : legendreSym p 6 = 1 :=
        (legendreSym_six_eq_one_iff hp5).mpr (Or.inr (Or.inr (Or.inr hp_mod24)))
      omega

/-! ### 3. Main Theorem (`\label{thm:main}`) and Branch Reduction -/

/-- **Theorem 1.1 (`\label{thm:main}`, Main theorem)**: let $p$ be a prime number with
$\left(\frac{6}{p}\right) = -1$, and let $n \ge 1$ be an integer. Then the equation
$p^x + 6^y = z^{2n}$ has no solution in positive integers $x, y, z$, with the single exception
$(p, n, x, y, z) = (13, 1, 1, 2, 7)$. -/
theorem main_theorem {p : ℕ} [Fact p.Prime] (hleg : legendreSym p 6 = -1)
    {n x y z : ℕ} (hn : 1 ≤ n) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (heq : p ^ x + 6 ^ y = z ^ (2 * n)) :
    p = 13 ∧ n = 1 ∧ x = 1 ∧ y = 2 ∧ z = 7 := by
  by_cases hy1 : y = 1
  · subst hy1
    exact absurd heq (no_sol_of_y_eq_one hleg hx n)
  · rcases Nat.even_or_odd y with hy_even | hy_odd
    · exact unique_sol_of_y_even hleg hn hx hy hz hy_even heq
    · have hy3 : 3 ≤ y := by
        obtain ⟨k, rfl⟩ := hy_odd
        omega
      rcases Nat.even_or_odd x with hx_even | hx_odd
      · exact False.elim (no_sol_of_y_odd_x_even hleg hx hx_even hy3 hy_odd heq)
      · exact False.elim (no_sol_of_y_odd_x_odd hleg hx hy_odd heq)

/-- Bidirectional characterization for Theorem 1.1 (`\label{thm:main}`): for a prime $p$ with
$\left(\frac{6}{p}\right) = -1$ and positive integers $n, x, y, z \ge 1$,
$p^x + 6^y = z^{2n}$ if and only if $(p, n, x, y, z) = (13, 1, 1, 2, 7)$. -/
theorem main_theorem_iff {p : ℕ} [Fact p.Prime] (hleg : legendreSym p 6 = -1)
    {n x y z : ℕ} (hn : 1 ≤ n) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    p ^ x + 6 ^ y = z ^ (2 * n) ↔ p = 13 ∧ n = 1 ∧ x = 1 ∧ y = 2 ∧ z = 7 := by
  constructor
  · exact main_theorem hleg hn hx hy hz
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    norm_num

/-- Structural branch classification for $p^x + 6^y = z^2$ at an arbitrary prime $p \ge 5$
(used in Problem 8.1, `\label{prob:plus1}`): every solution in positive integers $x, y, z \ge 1$
belongs to one of the four branches of Section 4. -/
theorem prime_five_le_eq_six_branches {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (heq : p ^ x + 6 ^ y = z ^ 2) :
    (y = 1 ∧ z ^ 2 = p ^ x + 6) ∨
      (∃ m : ℕ, 1 ≤ m ∧ y = 2 * m ∧ x = 1 ∧ p = 2 * 6 ^ m + 1 ∧ z = 6 ^ m + 1) ∨
      (3 ≤ y ∧ Odd y ∧ Odd x ∧ IsSquare ((6 : ZMod p) ^ y)) ∨
      (3 ≤ y ∧ Odd y ∧ ∃ a : ℕ, 1 ≤ a ∧ x = 2 * a ∧
        (p ^ a = 3 ^ y - 2 ^ (y - 2) ∨ p ^ a = 2 ^ (y - 2) * 3 ^ y - 1)) := by
  have hp : p.Prime := Fact.out
  have heq2 : p ^ x + 6 ^ y = z ^ (2 * 1) := by simpa using heq
  by_cases hy1 : y = 1
  · left
    subst hy1
    exact ⟨rfl, by omega⟩
  · rcases Nat.even_or_odd y with hy_even | hy_odd
    · right; left
      obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hy_even
      obtain ⟨hz_sub, hpx⟩ := even_y_reduction hp hp5 heq2
      have hm1 : 1 ≤ m := by omega
      have hx1 : x = 1 := ramanujan_nagell_six_exp_eq_one hp5 hx hm1 hpx
      subst hx1
      rw [pow_one] at hpx
      rw [pow_one] at hz_sub
      have h6m_le : 1 ≤ 6 ^ m := Nat.one_le_pow m 6 (by decide)
      exact ⟨m, hm1, rfl, rfl, hpx, by omega⟩
    · have hy3 : 3 ≤ y := by
        obtain ⟨k, rfl⟩ := hy_odd
        omega
      rcases Nat.even_or_odd x with hx_even | hx_odd
      · right; right; right
        obtain ⟨a, rfl⟩ := even_iff_two_dvd.mp hx_even
        exact ⟨hy3, hy_odd, a, by omega, rfl, odd_y_even_x_reduction hp hp5 hy3 heq2⟩
      · right; right; left
        refine ⟨hy3, hy_odd, hx_odd, ⟨(z : ZMod p), ?_⟩⟩
        have hcast : ((p ^ x + 6 ^ y : ℕ) : ZMod p) = ((z ^ 2 : ℕ) : ZMod p) :=
          congrArg (Nat.cast (R := ZMod p)) heq
        push_cast at hcast
        have hx0 : x ≠ 0 := by omega
        have hpx0 : ((p : ZMod p) ^ x) = 0 := by rw [ZMod.natCast_self, zero_pow hx0]
        rw [hpx0, zero_add] at hcast
        rw [hcast, sq]

end Papers.arxiv_2609_09214

end
