module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhichen Liu, "Prime-Detecting Identities from Dirichlet Inversion and Jordan Totients"
(arXiv title: "Prime-Detecting Identities from Dirichlet Inversion"), arXiv:2609.33278
(2026-09-29 source), https://arxiv.org/abs/2609.33278. Original paper copyright (c) 2026
Zhichen Liu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.NumberTheory.ArithmeticFunction.DivisorInverse

/-!
# Prime-Detecting Criterion Functions, Remainder Term, and Arithmetic Helpers

This module defines the prime-detecting criterion functions `ArithmeticFunction.primeCriterionH`
($H_k(n) = \sigma_k^{(-1)}(n) + J_k(n) + 2$) and `ArithmeticFunction.primeCriterionF`
($F_k(n) = \sigma_k^{(-1)}(n) + \mu(n) + J_k(n) + 3$), together with the intermediate-divisor
remainder term `ArithmeticFunction.remainderTermR`
($R_k(n) = \sum_{d \mid n,\, 1 < d < n} (\mu(d) + J_k(d))$). It establishes their unfolding APIs,
boundary evaluations at $0$, $1$, primes, and $k = 1$, explicit computations at the exceptional
composite $(k, n) = (1, 18)$, and reusable elementary divisor and totient bounds.

## Main declarations

* `ArithmeticFunction.primeCriterionH`, `ArithmeticFunction.primeCriterionH_def`,
  `ArithmeticFunction.primeCriterionH_apply`, `ArithmeticFunction.primeCriterionH_zero`,
  `ArithmeticFunction.primeCriterionH_one`, `ArithmeticFunction.primeCriterionH_one_left`,
  `ArithmeticFunction.primeCriterionH_apply_prime`: two-function criterion $H_k$ and its
  evaluations.
* `ArithmeticFunction.primeCriterionF`, `ArithmeticFunction.primeCriterionF_def`,
  `ArithmeticFunction.primeCriterionF_apply`, `ArithmeticFunction.primeCriterionF_zero`,
  `ArithmeticFunction.primeCriterionF_one`, `ArithmeticFunction.primeCriterionF_one_left`,
  `ArithmeticFunction.primeCriterionF_apply_prime`, `ArithmeticFunction.sigmaInverse_one_eighteen`,
  `ArithmeticFunction.primeCriterionF_one_eighteen`: three-function criterion $F_k$ and evaluation
  at $(1, 18)$.
* `ArithmeticFunction.remainderTermR`, `ArithmeticFunction.remainderTermR_def`,
  `ArithmeticFunction.remainderTermR_apply`, `ArithmeticFunction.remainderTermR_zero`,
  `ArithmeticFunction.remainderTermR_one`, `ArithmeticFunction.remainderTermR_apply_prime`,
  `ArithmeticFunction.remainderTermR_one_eighteen`: intermediate-divisor remainder $R_k$ and its
  evaluations.
* `ArithmeticFunction.exists_proper_nontrivial_dvd_of_composite`,
  `ArithmeticFunction.totient_le_sub_one_of_one_lt`,
  `ArithmeticFunction.one_add_self_le_sigma_one`,
  `ArithmeticFunction.one_add_dvd_add_self_le_sigma_one`: reusable divisor and totient bounds.

## Source correspondence

* `prime_detecting_identities.tex` (`arXiv:2609.33278`,
  2026-09-29 source):
  * : `ArithmeticFunction.primeCriterionH`,
    `ArithmeticFunction.primeCriterionH_def`, `ArithmeticFunction.primeCriterionH_apply`,
    `ArithmeticFunction.primeCriterionH_zero`, `ArithmeticFunction.primeCriterionH_one`,
    `ArithmeticFunction.primeCriterionH_one_left`,
    `ArithmeticFunction.primeCriterionH_apply_prime`.
  * : `ArithmeticFunction.primeCriterionF`,
    `ArithmeticFunction.primeCriterionF_def`, `ArithmeticFunction.primeCriterionF_apply`,
    `ArithmeticFunction.primeCriterionF_zero`, `ArithmeticFunction.primeCriterionF_one_left`.
  * : `ArithmeticFunction.primeCriterionF_one`.
  * : `ArithmeticFunction.primeCriterionF_apply_prime`.
  * , :
    `ArithmeticFunction.sigmaInverse_one_eighteen`,
    `ArithmeticFunction.primeCriterionF_one_eighteen`.
  * : `ArithmeticFunction.remainderTermR`,
    `ArithmeticFunction.remainderTermR_def`, `ArithmeticFunction.remainderTermR_apply`,
    `ArithmeticFunction.remainderTermR_zero`, `ArithmeticFunction.remainderTermR_one`,
    `ArithmeticFunction.remainderTermR_apply_prime`,
    `ArithmeticFunction.remainderTermR_one_eighteen`.

## Formalization Notes

None.
-/

@[expose] public section

namespace ArithmeticFunction

open scoped zeta Moebius sigma

/-! ### Two-function criterion $H_k$ -/

section CriterionH

/-- The two-function prime criterion $H_k(n) = \sigma_k^{(-1)}(n) + J_k(n) + 2$ for
`k, n : ℕ`. -/
def primeCriterionH (k n : ℕ) : ℤ :=
  sigmaInverse k n + jordanTotient k n + 2

/-- Definitional unfolding of `ArithmeticFunction.primeCriterionH`. -/
theorem primeCriterionH_def (k : ℕ) :
    primeCriterionH k = fun n ↦ sigmaInverse k n + jordanTotient k n + 2 := rfl

/-- Pointwise evaluation of `ArithmeticFunction.primeCriterionH` at `k, n : ℕ`. -/
@[simp, grind =]
theorem primeCriterionH_apply (k n : ℕ) :
    primeCriterionH k n = sigmaInverse k n + jordanTotient k n + 2 := rfl

/-- At `n = 0`, `primeCriterionH k 0 = 2` for every `k : ℕ`. -/
theorem primeCriterionH_zero (k : ℕ) : primeCriterionH k 0 = 2 := by
  rw [primeCriterionH_apply, map_zero, map_zero]
  norm_num

/-- At `n = 1`, `primeCriterionH k 1 = 4` for every `k : ℕ`. -/
theorem primeCriterionH_one (k : ℕ) : primeCriterionH k 1 = 4 := by
  rw [primeCriterionH_apply, sigmaInverse_one, jordanTotient_one]
  norm_num

/-- At `k = 1`, `primeCriterionH 1 n = sigmaInverse 1 n + n.totient + 2` for every `n : ℕ`. -/
theorem primeCriterionH_one_left (n : ℕ) :
    primeCriterionH 1 n = sigmaInverse 1 n + n.totient + 2 := by
  rw [primeCriterionH_apply, jordanTotient_one_left, totient_apply]

/-- At any prime `p`, `primeCriterionH k p = 0` for every `k : ℕ`. -/
theorem primeCriterionH_apply_prime {k p : ℕ} (hp : p.Prime) :
    primeCriterionH k p = 0 := by
  have hp1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  rw [primeCriterionH_apply, sigmaInverse_apply_prime hp, jordanTotient_apply_prime hp,
    Nat.cast_sub hp1, Nat.cast_pow, Nat.cast_one]
  ring

end CriterionH

/-! ### Three-function criterion $F_k$ and the exceptional value $n = 18$ -/

section CriterionF

/-- The three-function prime criterion $F_k(n) = \sigma_k^{(-1)}(n) + \mu(n) + J_k(n) + 3$ for
`k, n : ℕ`. -/
def primeCriterionF (k n : ℕ) : ℤ :=
  sigmaInverse k n + μ n + jordanTotient k n + 3

/-- Definitional unfolding of `ArithmeticFunction.primeCriterionF`. -/
theorem primeCriterionF_def (k : ℕ) :
    primeCriterionF k = fun n ↦ sigmaInverse k n + μ n + jordanTotient k n + 3 := rfl

/-- Pointwise evaluation of `ArithmeticFunction.primeCriterionF` at `k, n : ℕ`. -/
@[simp, grind =]
theorem primeCriterionF_apply (k n : ℕ) :
    primeCriterionF k n = sigmaInverse k n + μ n + jordanTotient k n + 3 := rfl

/-- At `n = 0`, `primeCriterionF k 0 = 3` for every `k : ℕ`. -/
theorem primeCriterionF_zero (k : ℕ) : primeCriterionF k 0 = 3 := by
  rw [primeCriterionF_apply, map_zero, map_zero, map_zero]
  norm_num

/-- At `n = 1`, `primeCriterionF k 1 = 6` for every `k : ℕ`. -/
theorem primeCriterionF_one (k : ℕ) : primeCriterionF k 1 = 6 := by
  rw [primeCriterionF_apply, sigmaInverse_one, moebius_apply_one, jordanTotient_one]
  norm_num

/-- At `k = 1`, `primeCriterionF 1 n = sigmaInverse 1 n + μ n + n.totient + 3` for every
`n : ℕ`. -/
theorem primeCriterionF_one_left (n : ℕ) :
    primeCriterionF 1 n = sigmaInverse 1 n + μ n + n.totient + 3 := by
  rw [primeCriterionF_apply, jordanTotient_one_left, totient_apply]

/-- At any prime `p`, `primeCriterionF k p = 0` for every `k : ℕ`. -/
theorem primeCriterionF_apply_prime {k p : ℕ} (hp : p.Prime) :
    primeCriterionF k p = 0 := by
  have hp1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  rw [primeCriterionF_apply, sigmaInverse_apply_prime hp, moebius_apply_prime hp,
    jordanTotient_apply_prime hp, Nat.cast_sub hp1, Nat.cast_pow, Nat.cast_one]
  ring

/-- At `k = 1` and `n = 18`, `sigmaInverse 1 18 = -9`. -/
theorem sigmaInverse_one_eighteen : sigmaInverse 1 18 = -9 := by
  have h18 : (18 : ℕ) = 2 * 3 ^ 2 := by norm_num
  rw [h18, sigmaInverse_apply_of_squarefree_mul_sq Nat.prime_two.squarefree
    Nat.prime_three.squarefree (by decide), moebius_apply_prime Nat.prime_two]
  have hsig : σ 1 2 = 3 := by decide
  rw [hsig]
  norm_num

/-- At `k = 1` and `n = 18`, `primeCriterionF 1 18 = 0`. -/
theorem primeCriterionF_one_eighteen : primeCriterionF 1 18 = 0 := by
  have hμ : μ 18 = 0 := by
    refine moebius_eq_zero_of_not_squarefree fun hsq ↦ ?_
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq 3 Nat.prime_three) ⟨2, by norm_num⟩
  have htot : (18 : ℕ).totient = 6 := by decide
  rw [primeCriterionF_one_left, sigmaInverse_one_eighteen, hμ, htot]
  norm_num

end CriterionF

/-! ### Intermediate-divisor remainder term $R_k$ -/

section RemainderTerm

/-- The intermediate-divisor remainder term $R_k(n) = \sum_{d \mid n,\, 1 < d < n} (\mu(d) +
J_k(d))$ for `k, n : ℕ`. -/
def remainderTermR (k n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors with 1 < d ∧ d < n, (μ d + jordanTotient k d)

/-- Definitional unfolding of `ArithmeticFunction.remainderTermR`. -/
theorem remainderTermR_def (k : ℕ) :
    remainderTermR k =
      fun n ↦ ∑ d ∈ n.divisors with 1 < d ∧ d < n, (μ d + jordanTotient k d) := rfl

/-- Pointwise evaluation of `ArithmeticFunction.remainderTermR` at `k, n : ℕ`. -/
@[simp, grind =]
theorem remainderTermR_apply (k n : ℕ) :
    remainderTermR k n = ∑ d ∈ n.divisors with 1 < d ∧ d < n, (μ d + jordanTotient k d) := rfl

/-- At `n = 0`, `remainderTermR k 0 = 0` for every `k : ℕ`. -/
theorem remainderTermR_zero (k : ℕ) : remainderTermR k 0 = 0 := by
  rw [remainderTermR_apply, Nat.divisors_zero, Finset.filter_empty, Finset.sum_empty]

/-- At `n = 1`, `remainderTermR k 1 = 0` for every `k : ℕ`. -/
theorem remainderTermR_one (k : ℕ) : remainderTermR k 1 = 0 := by
  rw [remainderTermR_apply, Nat.divisors_one]
  have hempty : Finset.filter (fun d ↦ 1 < d ∧ d < 1) {1} = ∅ := by decide
  rw [hempty, Finset.sum_empty]

/-- At any prime `p`, `remainderTermR k p = 0` for every `k : ℕ`. -/
theorem remainderTermR_apply_prime {k p : ℕ} (hp : p.Prime) :
    remainderTermR k p = 0 := by
  rw [remainderTermR_apply]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  rw [Finset.mem_filter, Nat.mem_divisors] at hd
  rcases hp.eq_one_or_self_of_dvd d hd.1.1 with rfl | rfl <;> omega

/-- At `k = 1` and `n = 18`, `remainderTermR 1 18 = 10`. -/
theorem remainderTermR_one_eighteen : remainderTermR 1 18 = 10 := by
  have hfilt : Finset.filter (fun d ↦ 1 < d ∧ d < 18) (Nat.divisors 18) = {2, 3, 6, 9} := by
    decide
  have hμ2 : μ 2 = -1 := moebius_apply_prime Nat.prime_two
  have hμ3 : μ 3 = -1 := moebius_apply_prime Nat.prime_three
  have hμ6 : μ 6 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num,
      isMultiplicative_moebius.map_mul_of_coprime (by decide), hμ2, hμ3]
    norm_num
  have hμ9 : μ 9 = 0 := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, moebius_apply_prime_pow Nat.prime_three (by decide)]
    norm_num
  have htot2 : (2 : ℕ).totient = 1 := by decide
  have htot3 : (3 : ℕ).totient = 2 := by decide
  have htot6 : (6 : ℕ).totient = 2 := by decide
  have htot9 : (9 : ℕ).totient = 6 := by decide
  rw [remainderTermR_apply, hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [jordanTotient_one_left, totient_apply, hμ2, hμ3, hμ6, hμ9, htot2, htot3, htot6, htot9]
  norm_num

end RemainderTerm

/-! ### Reusable arithmetic helpers -/

section ArithmeticHelpers

/-- Every composite integer `n > 1` admits a divisor `d` satisfying `1 < d` and `d < n`. -/
theorem exists_proper_nontrivial_dvd_of_composite {n : ℕ} (hn : 1 < n) (hnp : ¬ n.Prime) :
    ∃ d : ℕ, 1 < d ∧ d < n ∧ d ∣ n := by
  have hp : n.minFac.Prime := Nat.minFac_prime hn.ne'
  have hne : n.minFac ≠ n := fun h ↦ hnp (h ▸ hp)
  exact ⟨n.minFac, hp.one_lt, lt_of_le_of_ne (Nat.minFac_le (by omega)) hne, Nat.minFac_dvd n⟩

/-- For every `n > 1`, Euler's totient satisfies `n.totient ≤ n - 1`. -/
theorem totient_le_sub_one_of_one_lt {n : ℕ} (hn : 1 < n) : n.totient ≤ n - 1 :=
  Nat.le_sub_one_of_lt (Nat.totient_lt n hn)

/-- For every `n > 1`, the divisor sum satisfies `n + 1 ≤ σ 1 n`. -/
theorem one_add_self_le_sigma_one {n : ℕ} (hn : 1 < n) : n + 1 ≤ σ 1 n := by
  have hn0 : n ≠ 0 := by omega
  have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx1 | hxn
    · rw [hx1]
      exact Nat.one_mem_divisors.mpr hn0
    · rw [hxn]
      exact Nat.mem_divisors_self n hn0
  have hsum : ∑ x ∈ ({1, n} : Finset ℕ), x = n + 1 := by
    rw [Finset.sum_pair hn.ne]
    omega
  rw [← hsum, sigma_one_apply n]
  exact Finset.sum_le_sum_of_subset hsub

/-- For any divisor `d` of `n` with `1 < d` and `d < n`, the divisor sum satisfies
`1 + d + n ≤ σ 1 n`. -/
theorem one_add_dvd_add_self_le_sigma_one {n d : ℕ} (hd1 : 1 < d) (hdn : d < n) (hdvd : d ∣ n) :
    1 + d + n ≤ σ 1 n := by
  have hn0 : n ≠ 0 := by omega
  have hsub : ({1, d, n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx1 | hxd | hxn
    · rw [hx1]
      exact Nat.one_mem_divisors.mpr hn0
    · rw [hxd]
      exact Nat.mem_divisors.mpr ⟨hdvd, hn0⟩
    · rw [hxn]
      exact Nat.mem_divisors_self n hn0
  have h1dn : (1 : ℕ) ∉ ({d, n} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hsum : ∑ x ∈ ({1, d, n} : Finset ℕ), x = 1 + d + n := by
    rw [Finset.sum_insert h1dn, Finset.sum_pair hdn.ne]
    omega
  rw [← hsum, sigma_one_apply n]
  exact Finset.sum_le_sum_of_subset hsub

end ArithmeticHelpers

end ArithmeticFunction
