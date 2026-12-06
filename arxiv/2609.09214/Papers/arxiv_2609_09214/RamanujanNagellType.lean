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

public import Papers.arxiv_2609_09214.Preliminaries

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# The Ramanujan--Nagell Type Equation $p^x = 2 \cdot 6^m + 1$ (`arXiv:2609.09214v1`, Section 3)

This module formalizes Section 3 (`\label{sec:rn}`) of Pagdame Tiebekabe,
*The Diophantine equation $p^{x}+6^{y}=z^{2n}$: a complete solution for half of the primes*
(`arXiv:2609.09214v1`):

1. **Case 1 ($x$ even)** (`no_even_exp_ramanujan_nagell_six`): writing $x = 2t$ yields
   $(p^t - 1)(p^t + 1) = 2^{m+1} 3^m$, which is impossible by `no_consecutive_two_three_pow`.
2. **Case 2 ($x$ odd, $x \ge 3$)** (`no_odd_exp_ramanujan_nagell_six`): Zsigmondy's theorem
   (`exists_primitive_prime_divisor_pow_sub_one`) produces a prime divisor $\ell \mid p^x - 1$
   with $\ell \equiv 1 \pmod{x}$, whereas $\ell \mid 2^{m+1} 3^m$ forces $\ell \in \{2, 3\}$,
   contradicting $x \ge 3$.
3. **Theorem 1.3** (`ramanujan_nagell_six_exp_eq_one`, `\label{thm:rn}`): for any prime $p \ge 5$
   and positive integers $x, m$ satisfying $p^x = 2 \cdot 6^m + 1$, necessarily $x = 1$.
4. **Sharpness remark** (`ramanujan_nagell_six_small_primes`, `\label{rem:rn}`): the values
   $2 \cdot 6^m + 1$ for $m \in \{1, 2, 3, 4\}$ are $13, 73, 433, 2593$, all prime.

## Main declarations

- `Papers.«arxiv-2609.09214».no_even_exp_ramanujan_nagell_six`
- `Papers.«arxiv-2609.09214».no_odd_exp_ramanujan_nagell_six`
- `Papers.«arxiv-2609.09214».ramanujan_nagell_six_exp_eq_one`
- `Papers.«arxiv-2609.09214».ramanujan_nagell_six_small_primes`

## Source correspondence

- `Tiebekabe-Diophantine-px-6y-z2n.tex`, Section 3 (`\label{sec:rn}`):
  - Theorem 1.3 (`\label{thm:rn}`, `\label{eq:rn}`): `ramanujan_nagell_six_exp_eq_one`,
    via `no_even_exp_ramanujan_nagell_six` and `no_odd_exp_ramanujan_nagell_six`.
  - Remark 3.1 (`\label{rem:rn}`): `ramanujan_nagell_six_small_primes`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_09214

private lemma pow_sub_one_eq_two_three_pow {p x m : ℕ} (heq : p ^ x = 2 * 6 ^ m + 1) :
    p ^ x - 1 = 2 ^ (m + 1) * 3 ^ m := by
  have h6 : 6 ^ m = 2 ^ m * 3 ^ m := by
    rw [show (6 : ℕ) = 2 * 3 by decide, mul_pow]
  calc p ^ x - 1 = 2 * 6 ^ m := by omega
    _ = 2 * (2 ^ m * 3 ^ m) := by rw [h6]
    _ = 2 ^ (m + 1) * 3 ^ m := by rw [pow_succ']; ring

/-- **Section 3, Case 1 ($x$ even)**: for $p \ge 5$, $m \ge 1$, and $t \ge 1$,
$p^{2t} \ne 2 \cdot 6^m + 1$. -/
theorem no_even_exp_ramanujan_nagell_six {p t m : ℕ} (hp5 : 5 ≤ p) (ht : 1 ≤ t) (hm : 1 ≤ m) :
    p ^ (2 * t) ≠ 2 * 6 ^ m + 1 := by
  intro heq
  have hsub := pow_sub_one_eq_two_three_pow heq
  have hT : 2 ≤ p ^ t := by
    have hp1 : 1 ≤ p := by omega
    have ht0 : t ≠ 0 := by omega
    have h1 : p ≤ p ^ t := le_self_pow₀ hp1 ht0
    omega
  have hfac : (p ^ t - 1) * (p ^ t + 1) = p ^ (2 * t) - 1 := by
    have hle : 1 ≤ p ^ t := Nat.one_le_pow t p (by omega)
    have hle2 : 1 ≤ p ^ (2 * t) := Nat.one_le_pow (2 * t) p (by omega)
    zify [hle, hle2]
    rw [mul_comm 2 t, pow_mul]
    ring
  exact no_consecutive_two_three_pow hT hm (hfac.trans hsub)

/-- **Section 3, Case 2 ($x$ odd, $x \ge 3$)**: for $p \ge 5$ and odd $x \ge 3$,
$p^x \ne 2 \cdot 6^m + 1$. -/
theorem no_odd_exp_ramanujan_nagell_six {p x m : ℕ} (hp5 : 5 ≤ p) (hx3 : 3 ≤ x) :
    p ^ x ≠ 2 * 6 ^ m + 1 := by
  intro heq
  have hsub := pow_sub_one_eq_two_three_pow heq
  obtain ⟨l, hl_prime, hl_dvd, _, hx_dvd⟩ :=
    exists_primitive_prime_divisor_pow_sub_one (by omega : 3 ≤ p) hx3
  rw [hsub] at hl_dvd
  have hl_eq : l = 2 ∨ l = 3 := by
    rcases (Nat.Prime.dvd_mul hl_prime).mp hl_dvd with hl2 | hl3
    · left
      exact (Nat.prime_dvd_prime_iff_eq hl_prime Nat.prime_two).mp
        (hl_prime.dvd_of_dvd_pow hl2)
    · right
      exact (Nat.prime_dvd_prime_iff_eq hl_prime Nat.prime_three).mp
        (hl_prime.dvd_of_dvd_pow hl3)
  rcases hl_eq with rfl | rfl
  · have : x ≤ 1 := Nat.le_of_dvd (by decide) hx_dvd
    omega
  · have : x ≤ 2 := Nat.le_of_dvd (by decide) hx_dvd
    omega

/-- **Theorem 1.3 (`\label{thm:rn}`)**: let $p \ge 5$ be a prime (or any integer $p \ge 5$) and
let $x, m$ be positive integers such that $p^x = 2 \cdot 6^m + 1$. Then $x = 1$. -/
theorem ramanujan_nagell_six_exp_eq_one {p : ℕ} (hp5 : 5 ≤ p)
    {x m : ℕ} (hx : 1 ≤ x) (hm : 1 ≤ m) (heq : p ^ x = 2 * 6 ^ m + 1) :
    x = 1 := by
  by_contra hx_ne1
  have hx2 : 2 ≤ x := by omega
  rcases Nat.even_or_odd x with hx_even | hx_odd
  · obtain ⟨t, rfl⟩ := even_iff_two_dvd.mp hx_even
    exact no_even_exp_ramanujan_nagell_six hp5 (by omega) hm heq
  · have hx3 : 3 ≤ x := by
      obtain ⟨k, rfl⟩ := hx_odd
      omega
    exact no_odd_exp_ramanujan_nagell_six hp5 hx3 heq

/-- **Remark 3.1 (`\label{rem:rn}`)**: for $m \in \{1, 2, 3, 4\}$, $2 \cdot 6^m + 1$ takes
the values $13, 73, 433, 2593$, all of which are prime. -/
theorem ramanujan_nagell_six_small_primes :
    (2 * 6 ^ 1 + 1 = 13 ∧ Nat.Prime 13) ∧
      (2 * 6 ^ 2 + 1 = 73 ∧ Nat.Prime 73) ∧
      (2 * 6 ^ 3 + 1 = 433 ∧ Nat.Prime 433) ∧
      (2 * 6 ^ 4 + 1 = 2593 ∧ Nat.Prime 2593) := by
  norm_num

end Papers.arxiv_2609_09214

end
