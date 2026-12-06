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

public import Papers.arxiv_2609_09214.MainEquation

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Sharpness, Computational Verification, and Open Problems (`arXiv:2609.09214v1`)

This module formalizes Sections 6, 7, and 8 of Pagdame Tiebekabe,
*The Diophantine equation $p^{x}+6^{y}=z^{2n}$: a complete solution for half of the primes*
(`arXiv:2609.09214v1`):

1. **Section 6 (`\label{sec:sharp}`, Sharpness of the Legendre condition)**:
   - Table `\label{tab:sharp}` (`sharpness_table_branches`): five concrete solutions of
     $p^x + 6^y = z^2$ for primes $p$ with $\left(\frac{6}{p}\right) = +1$, realizing every
     branch of the factorization argument in Section 4:
     - $19 + 6 = 5^2$ ($p \equiv 19 \pmod{24}$, branch $y = 1$);
     - $5^4 + 6^3 = 29^2$ ($p \equiv 5 \pmod{24}$, branch $y$ odd, $x$ even,
       $p^a = 3^y - 2^{y - 2}$);
     - $53^2 + 6^3 = 55^2$ ($p \equiv 5 \pmod{24}$, branch $y$ odd, $x$ even,
       $p^a = 2^{y - 2} 3^y - 1$);
     - $73 + 6^4 = 37^2$ ($p \equiv 1 \pmod{24}$, branch $y$ even, $m = 2$);
     - $433 + 6^6 = 217^2$ ($p \equiv 1 \pmod{24}$, branch $y$ even, $m = 3$).
   - One-parameter family $p = (2k + 1)^2 - 6$ (`one_parameter_family_eq`,
     `one_parameter_family_primes` at $p \in \{19, 43, 163, 283\}$).
   - Small primes excluded from Theorem 1.1 (`small_primes_solutions` at $p \in \{2, 3, 5\}$,
     including Sangam's three solutions $(1,1,3), (2,3,15), (6,4,45)$ for $p = 3$).
2. **Section 7 (`\label{sec:comp}`, Computational verification)**:
   - Verification of all 16 solutions of $p^x + 6^y = z^2$ for $p < 500$ and $1 \le x, y \le 60$
     (`computational_sixteen_identities`), together with the first four prime values of
     $2 \cdot 6^m + 1$ from Remark 3.1 (`remark_rn_prime_values`).
3. **Section 8 (`\label{sec:open}`, Open problems)**:
   - Formal statements of Problems 8.1–8.5 (`OpenProblem8_1_ClassificationLegendreOne`,
     `OpenProblem8_2_BaseFiveOddBranch`, `OpenProblem8_3_InfinitelyManySixPrimes`,
     `OpenProblem8_4_OddRightExponent`, `OpenProblem8_5_GeneralTwoQ`) and proof of the
     conditional uniqueness theorem of Problem 8.2 (`openProblem8_2_implies_unique_sol_base_five`).

## Main declarations

- `Papers.«arxiv-2609.09214».sharpness_table_branches`
- `Papers.«arxiv-2609.09214».one_parameter_family_eq`
- `Papers.«arxiv-2609.09214».one_parameter_family_primes`
- `Papers.«arxiv-2609.09214».small_primes_solutions`
- `Papers.«arxiv-2609.09214».computational_sixteen_identities`
- `Papers.«arxiv-2609.09214».remark_rn_prime_values`
- `Papers.«arxiv-2609.09214».OpenProblem8_1_ClassificationLegendreOne`
- `Papers.«arxiv-2609.09214».OpenProblem8_2_BaseFiveOddBranch`
- `Papers.«arxiv-2609.09214».openProblem8_2_implies_unique_sol_base_five`
- `Papers.«arxiv-2609.09214».OpenProblem8_3_InfinitelyManySixPrimes`
- `Papers.«arxiv-2609.09214».OpenProblem8_4_OddRightExponent`
- `Papers.«arxiv-2609.09214».OpenProblem8_5_GeneralTwoQ`

## Source correspondence

- `Tiebekabe-Diophantine-px-6y-z2n.tex`:
  - Section 6 (`\label{sec:sharp}`, Table `\label{tab:sharp}`):
    `sharpness_table_branches`, `one_parameter_family_eq`, `one_parameter_family_primes`,
    `small_primes_solutions`.
  - Section 7 (`\label{sec:comp}`) and Remark 3.1 (`\label{rem:rn}`):
    `computational_sixteen_identities`, `remark_rn_prime_values`.
  - Section 8 (`\label{sec:open}`, Problems 8.1–8.5):
    `OpenProblem8_1_ClassificationLegendreOne`, `OpenProblem8_2_BaseFiveOddBranch`,
    `openProblem8_2_implies_unique_sol_base_five`, `OpenProblem8_3_InfinitelyManySixPrimes`,
    `OpenProblem8_4_OddRightExponent`, `OpenProblem8_5_GeneralTwoQ`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_09214

private theorem legendreSym_six_eq_one_of_mod24 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hmod : p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 19 ∨ p % 24 = 23) :
    @legendreSym p ⟨hp⟩ 6 = 1 :=
  (@legendreSym_six_eq_one_iff p ⟨hp⟩ hp5).mpr hmod

/-! ### 1. Section 6 (`\label{sec:sharp}`): Sharpness Table, One-Parameter Family,
and Small Primes -/

/-- **Table `\label{tab:sharp}`**: the five solutions of $p^x + 6^y = z^2$ for primes $p$ with
$\left(\frac{6}{p}\right) = +1$, realizing each branch of the factorization argument of
Section 4:
1. $19^1 + 6^1 = 5^2$ ($19 \equiv 19 \pmod{24}$, branch $y = 1$);
2. $5^4 + 6^3 = 29^2$ ($5 \equiv 5 \pmod{24}$, branch $y$ odd, $x$ even, $5^2 = 3^3 - 2^1$);
3. $53^2 + 6^3 = 55^2$ ($53 \equiv 5 \pmod{24}$, branch $y$ odd, $x$ even,
   $53^1 = 2^1 \cdot 3^3 - 1$);
4. $73^1 + 6^4 = 37^2$ ($73 \equiv 1 \pmod{24}$, branch $y$ even, $73 = 2 \cdot 6^2 + 1$);
5. $433^1 + 6^6 = 217^2$ ($433 \equiv 1 \pmod{24}$, branch $y$ even, $433 = 2 \cdot 6^3 + 1$). -/
theorem sharpness_table_branches :
    (19 ^ 1 + 6 ^ 1 = 5 ^ 2 ∧ 19 % 24 = 19 ∧
      @legendreSym 19 ⟨by norm_num⟩ 6 = 1) ∧
    (5 ^ 4 + 6 ^ 3 = 29 ^ 2 ∧ 5 % 24 = 5 ∧ 5 ^ 2 = 3 ^ 3 - 2 ^ (3 - 2) ∧
      @legendreSym 5 ⟨by norm_num⟩ 6 = 1) ∧
    (53 ^ 2 + 6 ^ 3 = 55 ^ 2 ∧ 53 % 24 = 5 ∧ 53 ^ 1 = 2 ^ (3 - 2) * 3 ^ 3 - 1 ∧
      @legendreSym 53 ⟨by norm_num⟩ 6 = 1) ∧
    (73 ^ 1 + 6 ^ 4 = 37 ^ 2 ∧ 73 % 24 = 1 ∧ 73 = 2 * 6 ^ 2 + 1 ∧
      @legendreSym 73 ⟨by norm_num⟩ 6 = 1) ∧
    (433 ^ 1 + 6 ^ 6 = 217 ^ 2 ∧ 433 % 24 = 1 ∧ 433 = 2 * 6 ^ 3 + 1 ∧
      @legendreSym 433 ⟨by norm_num⟩ 6 = 1) := by
  refine ⟨⟨by norm_num, by norm_num, ?_⟩,
    ⟨by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨by norm_num, by norm_num, by norm_num, ?_⟩⟩
  · exact legendreSym_six_eq_one_of_mod24 (by norm_num) (by decide)
      (Or.inr (Or.inr (Or.inl rfl)))
  · exact legendreSym_six_eq_one_of_mod24 (by norm_num) (by decide)
      (Or.inr (Or.inl rfl))
  · exact legendreSym_six_eq_one_of_mod24 (by norm_num) (by decide)
      (Or.inr (Or.inl rfl))
  · exact legendreSym_six_eq_one_of_mod24 (by norm_num) (by decide)
      (Or.inl rfl)
  · exact legendreSym_six_eq_one_of_mod24 (by norm_num) (by decide)
      (Or.inl rfl)

/-- **One-parameter family (Section 6)**: whenever $k \ge 1$ and $p = (2k + 1)^2 - 6$, one has
$p^1 + 6^1 = (2k + 1)^2$. -/
theorem one_parameter_family_eq {k : ℕ} (hk : 1 ≤ k) :
    ((2 * k + 1) ^ 2 - 6) ^ 1 + 6 ^ 1 = (2 * k + 1) ^ 2 := by
  rw [pow_one, pow_one]
  have h9 : 9 ≤ (2 * k + 1) ^ 2 := by nlinarith
  omega

/-- Concrete prime members $p \in \{19, 43, 163, 283\}$ ($k = 2, 3, 6, 8$) of the one-parameter
family $p = (2k + 1)^2 - 6$, each satisfying $\left(\frac{6}{p}\right) = +1$ and
$p + 6 = (2k + 1)^2$. -/
theorem one_parameter_family_primes :
    (Nat.Prime 19 ∧ 19 = (2 * 2 + 1) ^ 2 - 6 ∧ 19 ^ 1 + 6 ^ 1 = 5 ^ 2 ∧
      @legendreSym 19 ⟨by norm_num⟩ 6 = 1) ∧
    (Nat.Prime 43 ∧ 43 = (2 * 3 + 1) ^ 2 - 6 ∧ 43 ^ 1 + 6 ^ 1 = 7 ^ 2 ∧
      @legendreSym 43 ⟨by norm_num⟩ 6 = 1) ∧
    (Nat.Prime 163 ∧ 163 = (2 * 6 + 1) ^ 2 - 6 ∧ 163 ^ 1 + 6 ^ 1 = 13 ^ 2 ∧
      @legendreSym 163 ⟨by norm_num⟩ 6 = 1) ∧
    (Nat.Prime 283 ∧ 283 = (2 * 8 + 1) ^ 2 - 6 ∧ 283 ^ 1 + 6 ^ 1 = 17 ^ 2 ∧
      @legendreSym 283 ⟨by norm_num⟩ 6 = 1) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨by norm_num, by norm_num, by norm_num, ?_⟩⟩
  · exact legendreSym_six_eq_one_of_mod24 (by norm_num) (by decide)
      (Or.inr (Or.inr (Or.inl rfl)))
  · exact legendreSym_six_eq_one_of_mod24 (by norm_num) (by decide)
      (Or.inr (Or.inr (Or.inl rfl)))
  · exact legendreSym_six_eq_one_of_mod24 (by norm_num) (by decide)
      (Or.inr (Or.inr (Or.inl rfl)))
  · exact legendreSym_six_eq_one_of_mod24 (by norm_num) (by decide)
      (Or.inr (Or.inr (Or.inl rfl)))

/-- **Small primes $p \in \{2, 3, 5\}$ (Section 6)**: solutions for the small primes excluded from
the hypothesis $\left(\frac{6}{p}\right) = -1$ of Theorem 1.1:
- $p = 2$: $2^6 + 6^2 = 10^2$;
- $p = 3$ (Sangam): $3^1 + 6^1 = 3^2$, $3^2 + 6^3 = 15^2$, and $3^6 + 6^4 = 45^2$;
- $p = 5$: $5^4 + 6^3 = 29^2$. -/
theorem small_primes_solutions :
    2 ^ 6 + 6 ^ 2 = 10 ^ 2 ∧
    3 ^ 1 + 6 ^ 1 = 3 ^ 2 ∧
    3 ^ 2 + 6 ^ 3 = 15 ^ 2 ∧
    3 ^ 6 + 6 ^ 4 = 45 ^ 2 ∧
    5 ^ 4 + 6 ^ 3 = 29 ^ 2 := by
  norm_num

/-! ### 2. Section 7 (`\label{sec:comp}`) and Remark 3.1 (`\label{rem:rn}`):
Verified Identities -/

/-- **Remark 3.1 (`\label{rem:rn}`)**: the first four prime values of $2 \cdot 6^m + 1$
($m = 1, 2, 3, 4$). -/
theorem remark_rn_prime_values :
    (2 * 6 ^ 1 + 1 = 13 ∧ Nat.Prime 13) ∧
    (2 * 6 ^ 2 + 1 = 73 ∧ Nat.Prime 73) ∧
    (2 * 6 ^ 3 + 1 = 433 ∧ Nat.Prime 433) ∧
    (2 * 6 ^ 4 + 1 = 2593 ∧ Nat.Prime 2593) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-- **Section 7 (`\label{sec:comp}`, item 1)**: exact verification of all 16 identities
$p^x + 6^y = z^2$ for primes $p < 500$ and $1 \le x, y \le 60$. -/
theorem computational_sixteen_identities :
    2 ^ 6 + 6 ^ 2 = 10 ^ 2 ∧
    3 ^ 1 + 6 ^ 1 = 3 ^ 2 ∧
    3 ^ 2 + 6 ^ 3 = 15 ^ 2 ∧
    3 ^ 6 + 6 ^ 4 = 45 ^ 2 ∧
    5 ^ 4 + 6 ^ 3 = 29 ^ 2 ∧
    13 ^ 1 + 6 ^ 2 = 7 ^ 2 ∧
    19 ^ 1 + 6 ^ 1 = 5 ^ 2 ∧
    43 ^ 1 + 6 ^ 1 = 7 ^ 2 ∧
    53 ^ 2 + 6 ^ 3 = 55 ^ 2 ∧
    73 ^ 1 + 6 ^ 3 = 17 ^ 2 ∧
    73 ^ 1 + 6 ^ 4 = 37 ^ 2 ∧
    163 ^ 1 + 6 ^ 1 = 13 ^ 2 ∧
    283 ^ 1 + 6 ^ 1 = 17 ^ 2 ∧
    313 ^ 1 + 6 ^ 3 = 23 ^ 2 ∧
    409 ^ 1 + 6 ^ 3 = 25 ^ 2 ∧
    433 ^ 1 + 6 ^ 6 = 217 ^ 2 := by
  norm_num

/-! ### 3. Section 8 (`\label{sec:open}`): Open Problems 8.1–8.5 -/

/-- **Problem 8.1 (`\label{prob:plus1}`)**: complete classification of all solutions $(p, x, y, z)$
of $p^x + 6^y = z^2$ in positive integers for primes $p$ with $\left(\frac{6}{p}\right) = +1$,
equivalently solving the three auxiliary branches $z^2 - 6 = p^x$ ($x \ge 2$),
$p^a = 3^y - 2^{y - 2}$, and $p^a = 2^{y - 2} 3^y - 1$ alongside primality of $2 \cdot 6^m + 1$
(compare `prime_five_le_eq_six_branches`). -/
def OpenProblem8_1_ClassificationLegendreOne : Prop :=
  ∃ S : Set (ℕ × ℕ × ℕ × ℕ),
    ∀ p x y z : ℕ, p.Prime →
      (∃ hp : p.Prime, @legendreSym p ⟨hp⟩ 6 = 1) →
      1 ≤ x → 1 ≤ y → 1 ≤ z →
      (p ^ x + 6 ^ y = z ^ 2 ↔ (p, x, y, z) ∈ S)

/-- **Problem 8.2 (`\label{prob:five}`, open question)**: the equation $5^a = 3^y - 2^{y - 2}$
has $(a, y) = (2, 3)$ as its unique solution in positive integers with $y$ odd. -/
def OpenProblem8_2_BaseFiveOddBranch : Prop :=
  ∀ a y : ℕ, 1 ≤ a → 1 ≤ y → Odd y → 5 ^ a = 3 ^ y - 2 ^ (y - 2) → a = 2 ∧ y = 3

/-- **Problem 8.2 (`\label{prob:five}`, conditional implication)**: if
`OpenProblem8_2_BaseFiveOddBranch` holds, then $5^x + 6^y = z^2$ has $(x, y, z) = (4, 3, 29)$ as
its unique solution in positive integers $x, y, z \ge 1$. -/
theorem openProblem8_2_implies_unique_sol_base_five
    (hprob : OpenProblem8_2_BaseFiveOddBranch)
    {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (heq : 5 ^ x + 6 ^ y = z ^ 2) :
    x = 4 ∧ y = 3 ∧ z = 29 := by
  have hp5 : Nat.Prime 5 := Nat.prime_five
  have : Fact (Nat.Prime 5) := ⟨hp5⟩
  have hle5 : 5 ≤ 5 := le_rfl
  by_cases hy1 : y = 1
  · exfalso
    subst hy1
    rw [pow_one] at heq
    have h5x_mod4 : 5 ^ x % 4 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    have hsq4 : (z ^ 2) % 4 = 0 ∨ (z ^ 2) % 4 = 1 := by
      have hmod4 : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
      rcases hmod4 with h | h | h | h <;> rw [sq, Nat.mul_mod, h] <;> decide
    omega
  · rcases Nat.even_or_odd y with hy_even | hy_odd
    · exfalso
      obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hy_even
      have hm1 : 1 ≤ m := by omega
      have heq2 : 5 ^ x + 6 ^ (2 * m) = z ^ (2 * 1) := by simpa using heq
      obtain ⟨_, h5x⟩ := even_y_reduction hp5 hle5 heq2
      have hx1 : x = 1 := ramanujan_nagell_six_exp_eq_one hle5 hx hm1 h5x
      subst hx1
      rw [pow_one] at h5x
      have h6m : 6 ^ 1 ≤ 6 ^ m := Nat.pow_le_pow_right (by decide) hm1
      omega
    · have hy3 : 3 ≤ y := by
        obtain ⟨k, rfl⟩ := hy_odd
        omega
      rcases Nat.even_or_odd x with hx_even | hx_odd
      · obtain ⟨a, rfl⟩ := even_iff_two_dvd.mp hx_even
        have ha1 : 1 ≤ a := by omega
        have heq2 : 5 ^ (2 * a) + 6 ^ y = z ^ (2 * 1) := by simpa using heq
        rcases odd_y_even_x_reduction hp5 hle5 hy3 heq2 with hcase1 | hcase2
        · obtain ⟨rfl, rfl⟩ := hprob a y ha1 hy hy_odd hcase1
          norm_num at heq
          refine ⟨rfl, rfl, ?_⟩
          nlinarith
        · exfalso
          by_cases hy3_eq : y = 3
          · subst hy3_eq
            norm_num at hcase2
            have ha3 : 3 ≤ a := by
              by_contra hlt3
              interval_cases a <;> norm_num at hcase2
            have h125 : 5 ^ 3 ≤ 5 ^ a := Nat.pow_le_pow_right (by decide) ha3
            omega
          · have hy5 : 5 ≤ y := by
              obtain ⟨k, rfl⟩ := hy_odd
              omega
            have h8_dvd : 8 ∣ 2 ^ (y - 2) * 3 ^ y := by
              have hy2_split : y - 2 = (y - 5) + 3 := by omega
              rw [hy2_split, pow_add]
              exact ⟨2 ^ (y - 5) * 3 ^ y, by ring⟩
            have h5a_pos : 1 ≤ 5 ^ a := Nat.one_le_pow a 5 (by decide)
            have hmod8 : 5 ^ a % 8 = 7 := by
              obtain ⟨q, hq⟩ := h8_dvd
              omega
            have h5a_mod8 : 5 ^ a % 8 = 1 ∨ 5 ^ a % 8 = 5 := by
              rcases Nat.even_or_odd a with ⟨b, rfl⟩ | ⟨b, rfl⟩
              · left
                rw [← two_mul, pow_mul, Nat.pow_mod]
                norm_num
              · right
                rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
                norm_num
            omega
      · exfalso
        have h5x_mod3 : 5 ^ x % 3 = 2 := by
          obtain ⟨k, rfl⟩ := hx_odd
          rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
          norm_num
        have h3_dvd_6y : 3 ∣ 6 ^ y := dvd_pow ⟨2, by decide⟩ (by omega)
        have hsq3 : (z ^ 2) % 3 = 0 ∨ (z ^ 2) % 3 = 1 := by
          have hmod3 : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
          rcases hmod3 with h | h | h <;> rw [sq, Nat.mul_mod, h] <;> decide
        omega

/-- **Problem 8.3 (`\label{prob:infinitude}`)**: whether there exist infinitely many positive
integers $m \ge 1$ such that $2 \cdot 6^m + 1$ is prime. -/
def OpenProblem8_3_InfinitelyManySixPrimes : Prop :=
  Set.Infinite {m : ℕ | 1 ≤ m ∧ Nat.Prime (2 * 6 ^ m + 1)}

/-- **Problem 8.4 (`\label{prob:odd}`)**: classification of positive integer solutions
$(p, n, x, y, z)$ of $p^x + 6^y = z^{2n + 1}$ for odd exponents on the right-hand side. -/
def OpenProblem8_4_OddRightExponent : Prop :=
  ∃ S : Set (ℕ × ℕ × ℕ × ℕ × ℕ),
    ∀ p n x y z : ℕ, p.Prime → 1 ≤ n → 1 ≤ x → 1 ≤ y → 1 ≤ z →
      (p ^ x + 6 ^ y = z ^ (2 * n + 1) ↔ (p, n, x, y, z) ∈ S)

/-- **Problem 8.5 (`\label{prob:general}`)**: extension of Theorem 1.1 to $p^x + (2q)^y = z^{2n}$
for odd primes $q$ and primes $p$ satisfying $\left(\frac{2q}{p}\right) = -1$. -/
def OpenProblem8_5_GeneralTwoQ : Prop :=
  ∃ E : Set (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ), E.Finite ∧
    ∀ p q n x y z : ℕ, p.Prime → q.Prime → Odd q →
      (∃ hp : p.Prime, @legendreSym p ⟨hp⟩ (2 * q : ℤ) = -1) →
      1 ≤ n → 1 ≤ x → 1 ≤ y → 1 ≤ z →
      (p ^ x + (2 * q) ^ y = z ^ (2 * n) ↔ (p, q, n, x, y, z) ∈ E)

end Papers.arxiv_2609_09214

end
