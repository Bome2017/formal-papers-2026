module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Fairfax-Ball, "Sharp $p$-adic Extrema
   and Least Extremal Rows for Restricted Binomial GCDs", arXiv:2610.01328,
   https://arxiv.org/abs/2610.01328. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_01328.Attainment

import Papers.arxiv_2610_01328.PowerPlusOneMinimality

/-!
# Restricted Binomial GCDs: Examples, Boundary Cases, and Instantiations

This module formalizes Section 8 of John Fairfax-Ball, *Sharp $p$-adic
Extrema and Least Extremal Rows for Restricted Binomial GCDs* (`arXiv:2610.01328`), together with
a concrete non-$p^a + 1$ instantiation of the $r_p(m) \ge 2$ attainment construction.

## Main declarations

* `RestrictedBinomialGcd.example_two_five_minPowGt`,
  `RestrictedBinomialGcd.example_two_five_leastExtremalRow`,
  `RestrictedBinomialGcd.example_two_five_isLeast_multiplier`,
  `RestrictedBinomialGcd.example_two_five_valuation`,
  `RestrictedBinomialGcd.example_two_five_witness`: Example 1 ($T_2(5) = 65$, $q_0 = 13$,
  $r_2(5) = 3$, $v_2(G(65; 5)) = 3$, and $v_2\binom{65}{40} = 3$).
* `RestrictedBinomialGcd.example_five_three_minPowGt`,
  `RestrictedBinomialGcd.example_five_three_valuation`: Example 2 in the $r_p(m) = 1$ regime
  ($r_5(3) = 1$ and $v_5(G(15; 3)) = 1$, without assuming $5 \equiv 1 \pmod 3$).
* `RestrictedBinomialGcd.example_two_three_minPowGt`,
  `RestrictedBinomialGcd.example_two_three_radixCarry`,
  `RestrictedBinomialGcd.example_two_three_valuation`,
  `RestrictedBinomialGcd.example_two_three_leastExtremalRow`,
  `RestrictedBinomialGcd.pow_add_one_leastExtremalRow_ne_at_one`: the $(2, 3, 6)$ boundary
  instance ($r_2(3) = 2$, $\mathrm{radixCarry}\,2\,3\,3 = 2$, $v_2(G(6; 3)) = 2$, and
  $T_2(3) = 6 \ne 9 = 2^{3 \cdot 1} + 1$), witnessing why $a \ge 2$ is essential for
  $T_p(p^a + 1) = p^{3a} + 1$.
* `RestrictedBinomialGcd.example_two_seven_minPowGt`,
  `RestrictedBinomialGcd.example_two_seven_thirtyFive`: non-$p^a + 1$ intended-domain
  instantiation of  at $(p, m, N) = (2, 7, 35)$ via $\mathrm{ord}_7(2) = 3$ and
  $L = 5$.

## Source correspondence

* `main.tex`:
  * Example ($T_2(5) = 65$): `example_two_five_minPowGt`, `example_two_five_leastExtremalRow`,
    `example_two_five_isLeast_multiplier`, `example_two_five_valuation`, `example_two_five_witness`.
  * Example (An $r_p(m) = 1$ equality row): `example_five_three_minPowGt`,
    `example_five_three_valuation`.
  * Remark (Why $a \ge 2$) & Remark (The known $(2, 3, 6)$ instance):
    `example_two_three_minPowGt`, `example_two_three_radixCarry`, `example_two_three_valuation`,
    `example_two_three_leastExtremalRow`, `pow_add_one_leastExtremalRow_ne_at_one`.
  * Instantiation of  away from $p^a + 1$: `example_two_seven_minPowGt`,
    `example_two_seven_thirtyFive`.

## Formalization Notes

None.
-/

public section

namespace RestrictedBinomialGcd

/-! ### Example 1: $T_2(5) = 65$ -/

/-- Threshold exponent for $p = 2$ and $m = 5$: $\mathrm{minPowGt}\,2\,5 = 3$. -/
theorem example_two_five_minPowGt : minPowGt 2 5 = 3 :=
  (minPowGt_eq_iff (by decide : 1 < 2)).mpr ⟨by decide, by decide, fun _ ↦ by decide⟩

/-- Least extremal row for $p = 2$ and $m = 5$: $T_2(5) = 65$. -/
theorem example_two_five_leastExtremalRow : leastExtremalRow 2 5 = 65 := by
  simpa only [show 2 ^ 2 + 1 = 5 by decide, show 2 ^ (3 * 2) + 1 = 65 by decide] using
    leastExtremalRow_pow_add_one Nat.prime_two (by decide : 2 ≤ 2)

/-- Least extremal multiplier for $p = 2$ and $m = 5$: $q_0 = 13$ is the least $q \ge 2$
satisfying $v_2(G(5 q; 5)) = 3$. -/
theorem example_two_five_isLeast_multiplier :
    IsLeast {q : ℕ | 2 ≤ q ∧ padicValNat 2 (restrictedBinomGcd (5 * q) 5) = 3} 13 := by
  simpa only [show 2 ^ 2 + 1 = 5 by decide, show 2 + 1 = 3 by decide,
    show 2 ^ (2 * 2) - 2 ^ 2 + 1 = 13 by decide] using
    isLeast_multiplier_pow_add_one Nat.prime_two (by decide : 2 ≤ 2)

/-- Exact $2$-adic valuation at the target row $N = 65$ for $m = 5$:
$v_2(G(65; 5)) = 3$. -/
theorem example_two_five_valuation : padicValNat 2 (restrictedBinomGcd 65 5) = 3 := by
  simpa only [show 2 ^ (3 * 2) + 1 = 65 by decide, show 2 ^ 2 + 1 = 5 by decide,
    show 2 + 1 = 3 by decide] using
    padicValNat_restrictedBinomGcd_pow_three_mul_add_one Nat.prime_two (by decide : 2 ≤ 2)

/-- Equality witness at row $N = 65$ and index $k_0 = 5 \cdot 8 = 40$:
$v_2\binom{65}{40} = 3$. -/
theorem example_two_five_witness : padicValNat 2 (Nat.choose 65 40) = 3 := by
  simpa only [show 2 ^ (3 * 2) + 1 = 65 by decide,
    show (2 ^ 2 + 1) * 2 ^ (2 * 2 - 1) = 40 by decide, show 2 + 1 = 3 by decide] using
    padicValNat_choose_pow_three_mul_add_one_witness Nat.prime_two (by decide : 2 ≤ 2)

/-! ### Example 2: An $r_p(m) = 1$ Equality Row ($p = 5$, $m = 3$) -/

/-- Threshold exponent for $p = 5$ and $m = 3$: $\mathrm{minPowGt}\,5\,3 = 1$. -/
theorem example_five_three_minPowGt : minPowGt 5 3 = 1 :=
  (minPowGt_eq_one_iff (by decide : 1 < 5) 3).mpr (by decide)

/-- Exact $5$-adic valuation in the $r_p(m) = 1$ regime at $m = 3$ and $N = 15$:
$v_5(G(15; 3)) = 1$. -/
theorem example_five_three_valuation : padicValNat 5 (restrictedBinomGcd 15 3) = 1 := by
  simpa only [show 3 * 5 = 15 by decide] using
    padicValNat_restrictedBinomGcd_mul_prime (by decide : Nat.Prime 5)
      (by decide : 2 ≤ 3) (by decide : ¬ 5 ∣ 3) example_five_three_minPowGt

/-! ### Boundary Cases: $a = 1$ and the Known $(2, 3, 6)$ Instance -/

/-- Threshold exponent for $p = 2$ and $m = 3$: $\mathrm{minPowGt}\,2\,3 = 2$. -/
theorem example_two_three_minPowGt : minPowGt 2 3 = 2 :=
  (minPowGt_eq_iff (by decide : 1 < 2)).mpr ⟨by decide, by decide, fun _ ↦ by decide⟩

/-- Base-$2$ carry count for $(p, a) = (2, 1)$ in the pure-power branch:
$\mathrm{radixCarry}\,2\,3\,3 = 2$, showing why $a \ge 2$ is needed to bound $2 \le a$. -/
theorem example_two_three_radixCarry : Nat.radixCarry 2 3 3 = 2 := by
  simpa only [show 2 ^ 1 + 1 = 3 by decide, show (2 - 1) * 3 = 3 by decide] using
    radixCarry_pow_add_one_mul_sub_one_eq_two Nat.prime_two (by decide : 1 ≤ 1)

/-- Exact $2$-adic valuation at the $(2, 3, 6)$ boundary row: $v_2(G(6; 3)) = 2$. -/
theorem example_two_three_valuation : padicValNat 2 (restrictedBinomGcd 6 3) = 2 := by
  have hchoose : padicValNat 2 (Nat.choose 6 3) = 2 := by
    simpa only [show (2 ^ 1 + 1) * 2 ^ 1 = 6 by decide,
      show (2 ^ 1 + 1) * 2 ^ (1 - 1) = 3 by decide] using
      padicValNat_choose_pure_pow_witness Nat.prime_two (by decide : 1 ≤ 1) (by decide : 1 ≤ 1)
  refine le_antisymm ?_ ?_
  · exact (padicValNat_restrictedBinomGcd_le_of_dvd Nat.prime_two (by decide : 0 < 3)
      (by decide : 3 < 6) (by decide : 3 ∣ 3)).trans hchoose.le
  · have h6 : IsAdmissibleRow 3 6 := isAdmissibleRow_iff.mpr ⟨by decide, by decide⟩
    rw [le_padicValNat_restrictedBinomGcd_iff Nat.prime_two (by decide : 1 ≤ 3) h6]
    intro k hk0 hk6 hk3
    have hk_eq : k = 3 := by omega
    rw [hk_eq, hchoose]

/-- Least extremal row for $p = 2$ and $m = 3$: $T_2(3) = 6$. -/
theorem example_two_three_leastExtremalRow : leastExtremalRow 2 3 = 6 := by
  rw [leastExtremalRow_eq_iff Nat.prime_two (by decide : 2 ≤ 3) (by decide : ¬ 2 ∣ 3)]
  refine ⟨mem_extremalRows.mpr ⟨isAdmissibleRow_iff.mpr ⟨by decide, by decide⟩, ?_⟩, ?_⟩
  · rw [example_two_three_valuation, example_two_three_minPowGt]
  · intro K hK
    obtain ⟨q, hq, rfl⟩ :=
      (isAdmissibleRow_iff_exists_mul (by decide : 1 ≤ 3)).mp (mem_extremalRows.mp hK).1
    exact (by decide : 3 * 2 = 6) ▸ Nat.mul_le_mul_left 3 hq

/-- Failure of the $p^{3a} + 1$ least-row formula at $a = 1$: for $p = 2$,
$T_2(2^1 + 1) = 6 \ne 9 = 2^{3 \cdot 1} + 1$, witnessing why $a \ge 2$ is essential. -/
theorem pow_add_one_leastExtremalRow_ne_at_one :
    leastExtremalRow 2 (2 ^ 1 + 1) ≠ 2 ^ (3 * 1) + 1 := by
  rw [show 2 ^ 1 + 1 = 3 by decide, show 2 ^ (3 * 1) + 1 = 9 by decide,
    example_two_three_leastExtremalRow]
  decide

/-! ### Non-$p^a + 1$ Intended-Domain Instantiation: $(p, m, N) = (2, 7, 35)$ -/

private lemma orderOf_two_zmod_seven : orderOf (2 : ZMod 7) = 3 := by
  refine (orderOf_eq_iff (by decide : 0 < 3)).mpr ⟨by decide, fun m hm3 hm0 ↦ ?_⟩
  have hm_cases : m = 1 ∨ m = 2 := by omega
  rcases hm_cases with rfl | rfl <;> decide

/-- Threshold exponent for $p = 2$ and $m = 7$: $\mathrm{minPowGt}\,2\,7 = 3$. -/
theorem example_two_seven_minPowGt : minPowGt 2 7 = 3 :=
  (minPowGt_eq_iff (by decide : 1 < 2)).mpr ⟨by decide, by decide, fun _ ↦ by decide⟩

/-- Non-$p^a + 1$ instantiation of the $r_p(m) \ge 2$ attainment construction at
$(p, m, N) = (2, 7, 35)$ with $\mathrm{ord}_7(2) = 3$ and exponent $L = 5$: $35$ is
admissible for $7$ and satisfies $v_2(G(35; 7)) = 3$. -/
theorem example_two_seven_thirtyFive :
    IsAdmissibleRow 7 35 ∧ padicValNat 2 (restrictedBinomGcd 35 7) = 3 := by
  have h := padicValNat_restrictedBinomGcd_pow_add Nat.prime_two (by decide : 2 ≤ 7)
    (by decide : ¬ 2 ∣ 7) (by rw [example_two_seven_minPowGt]; decide : 2 ≤ minPowGt 2 7)
    (by rw [example_two_seven_minPowGt, orderOf_two_zmod_seven]; decide :
      5 ≡ minPowGt 2 7 - 1 [MOD orderOf (2 : ZMod 7)])
    (by rw [example_two_seven_minPowGt]; decide : 2 * minPowGt 2 7 - 2 ≤ 5)
    (by rw [example_two_seven_minPowGt]; decide : minPowGt 2 7 - 1 < 5)
  simpa only [example_two_seven_minPowGt,
    show (7 / 2 ^ (3 - 1)) * 2 ^ 5 + 7 % 2 ^ (3 - 1) = 35 by decide] using h

end RestrictedBinomialGcd
