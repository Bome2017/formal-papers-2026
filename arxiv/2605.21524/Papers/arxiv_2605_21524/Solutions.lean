module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirali Fatehizadeh, "A generalization of
   the Erdős-Sierpiński conjecture", arXiv:2605.21524, https://arxiv.org/abs/2605.21524.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Amirali Fatehizadeh,
"A generalization of the Erdős-Sierpiński conjecture", arXiv:2605.21524,
https://arxiv.org/abs/2605.21524. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See Papers/arxiv_2605_21524/README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.DivisorLayers
public import PaperLib.NumberTheory.Prime.Bunyakovsky.Schinzel
public import PaperLib.NumberTheory.Prime.Mersenne.EuclidEuler
public import Papers.arxiv_2605_21524.Preliminaries

import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

/-!
# Explicit Solutions, Conditional Infinitude via Schinzel's Hypothesis H, and Divisor Structure

This module formalizes the computational solution sets, conditional infinitude theorem for
$\sigma(n + 1) = 2 \sigma(n)$ under Schinzel's Hypothesis H (`Theorem 4.1`), generalized
Erdős–Sierpiński conjecture (`Conjecture 4.2`), and structural divisor connections from Sections 1,
4, and 5 of `arXiv:2605.21524v1`, proved under standard Lean axioms:

1. **Initial computational solution sets (Section 4)**:
   - `solutionsTwoSample = {5, 125, 1253, 1673, 3127, 5191, 7615, 12035}` for $k = 2$.
   - `solutionsThreeSample = {1, 1919, 2759, 11219}` for $k = 3$.
2. **Polynomial family and conditional infinitude (`Theorem 4.1`)**:
   - `schinzelPoly1` through `schinzelPoly4` defining $n(x) = (252x + 223)(6x + 5)$ and
     $n(x) + 1 = 6(7x + 6)(36x + 31) = 1512x^2 + 2598x + 1116$.
   - `isSchinzelFamily_schinzelSolutionFamily` verifying irreducibility, positive leading
     coefficients, and absence of a fixed prime divisor via $P(1) = 4550025$, $P(2) = 25459480$,
     $\gcd(P(1), P(2)) = 5$, and $5 \nmid P(3)$.
   - `infinite_erdosSierpinskiGenSet_two_of_schinzel`: assuming `Polynomial.SchinzelHypothesisH`,
     `erdosSierpinskiGenSet 2` is infinite.
3. **Generalized Erdős–Sierpiński conjecture (`Conjecture 4.2`)**:
   `GeneralizedErdosSierpinskiConjecture` asserting infinitude of `erdosSierpinskiGenSet k` for
   all $k \ge 1$, recovering `Nat.ErdosSierpinskiConjecture` at $k = 1$.
4. **Structural connections to $k$-perfect, abundant, and $k$-layered numbers (Sections 1 & 5)**:
   divisibility $k \mid \sigma_1(n + 1)$, equivalence between prime solutions and $k$-perfect
   $n + 1$, uniqueness of $p = 5$ among prime solutions for $k = 2$, and non-deficiency /
   abundance of $n + 1$ for $k \ge 2$, $n \ge 2$.

## Main declarations

- `solutionsTwoSample`, `solutionsThreeSample`,
  `mem_erdosSierpinskiGenSet_two_of_mem_sample`, `mem_erdosSierpinskiGenSet_three_of_mem_sample`
- `schinzelPoly1`, `schinzelPoly2`, `schinzelPoly3`, `schinzelPoly4`, `schinzelSolutionFamily`,
  `schinzel_poly_consec_identity`, `mem_erdosSierpinskiGenSet_two_of_simultaneous_primes`,
  `isSchinzelFamily_schinzelSolutionFamily`, `infinite_erdosSierpinskiGenSet_two_of_schinzel`
- `GeneralizedErdosSierpinskiConjecture`, `generalizedErdosSierpinskiConjecture_def`,
  `generalizedErdosSierpinskiConjecture_iff`,
  `GeneralizedErdosSierpinskiConjecture.erdosSierpinskiConjecture`
- `dvd_sigma_one_succ_of_mem_erdosSierpinskiGenSet`,
  `mem_erdosSierpinskiGenSet_iff_isKPerfect_succ_of_prime`,
  `prime_mem_erdosSierpinskiGenSet_two_iff`,
  `two_mul_succ_le_sigma_one_succ`, `abundant_succ_of_three_le`

## Source correspondence

- `arXiv:2605.21524v1`, Section 1 (Torabi–Fatehizadeh uniqueness of the prime solution $n = 5$ for
  $\sigma(n + 1) = 2\sigma(n)$): `prime_mem_erdosSierpinskiGenSet_two_iff`.
- `arXiv:2605.21524v1`, Section 4 (initial solution sets for $k \in \{2, 3\}$, `Theorem 4.1`, and
  `Conjecture 4.2`): `solutionsTwoSample`, `solutionsThreeSample`,
  `mem_erdosSierpinskiGenSet_two_of_mem_sample`, `mem_erdosSierpinskiGenSet_three_of_mem_sample`,
  `schinzelSolutionFamily`, `schinzel_poly_consec_identity`,
  `mem_erdosSierpinskiGenSet_two_of_simultaneous_primes`,
  `isSchinzelFamily_schinzelSolutionFamily`, `infinite_erdosSierpinskiGenSet_two_of_schinzel`,
  `GeneralizedErdosSierpinskiConjecture`.
- `arXiv:2605.21524v1`, Section 5 (divisibility $k \mid \sigma(n + 1)$, non-deficiency / abundance
  of $n + 1$, and correspondence between prime solutions and $k$-perfect numbers):
  `dvd_sigma_one_succ_of_mem_erdosSierpinskiGenSet`, `two_mul_succ_le_sigma_one_succ`,
  `abundant_succ_of_three_le`, `mem_erdosSierpinskiGenSet_iff_isKPerfect_succ_of_prime`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset PaperLib Polynomial
open scoped ArithmeticFunction.sigma

namespace Papers.arxiv_2605_21524

/-! ### 1. Initial Computational Solution Sets for $k \in \{2, 3\}$ -/

section InitialSolutions

/-- Sample of solutions to $\sigma(n + 1) = 2 \sigma(n)$ reported in Section 4 of
`arXiv:2605.21524v1`. -/
def solutionsTwoSample : Finset ℕ :=
  {5, 125, 1253, 1673, 3127, 5191, 7615, 12035}

/-- Sample of solutions to $\sigma(n + 1) = 3 \sigma(n)$ reported in Section 4 of
`arXiv:2605.21524v1`. -/
def solutionsThreeSample : Finset ℕ :=
  {1, 1919, 2759, 11219}

private lemma sigma_one_of_prime {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  rw [ArithmeticFunction.sigma_one_apply, hp.divisors, sum_pair hp.ne_one.symm]
  omega

private lemma sigma_one_5 : σ 1 5 = 6 := sigma_one_of_prime (by decide)
private lemma sigma_one_6 : σ 1 6 = 12 := by rw [ArithmeticFunction.sigma_one_apply]; decide

private lemma sigma_one_125 : σ 1 125 = 156 := by
  have h : 125 = 5 ^ 3 := by norm_num
  rw [h, ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
  decide

private lemma sigma_one_126 : σ 1 126 = 312 := by
  have h : 126 = 2 * 3 ^ 2 * 7 := by norm_num
  rw [h, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    sigma_one_of_prime (by decide : Nat.Prime 2),
    ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_of_prime (by decide : Nat.Prime 7)]
  decide

private lemma sigma_one_1253 : σ 1 1253 = 1440 := by
  have h : 1253 = 7 * 179 := by norm_num
  rw [h, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    sigma_one_of_prime (by norm_num : Nat.Prime 7),
    sigma_one_of_prime (by norm_num : Nat.Prime 179)]
  norm_num

private lemma sigma_one_1254 : σ 1 1254 = 2880 := by
  have h : 1254 = 2 * 3 * 11 * 19 := by norm_num
  rw [h, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    sigma_one_of_prime (by norm_num : Nat.Prime 2),
    sigma_one_of_prime (by norm_num : Nat.Prime 3),
    sigma_one_of_prime (by norm_num : Nat.Prime 11),
    sigma_one_of_prime (by norm_num : Nat.Prime 19)]
  norm_num

private lemma sigma_one_1673 : σ 1 1673 = 1920 := by
  have h : 1673 = 7 * 239 := by norm_num
  rw [h, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    sigma_one_of_prime (by norm_num : Nat.Prime 7),
    sigma_one_of_prime (by norm_num : Nat.Prime 239)]
  norm_num

private lemma sigma_one_1674 : σ 1 1674 = 3840 := by
  have h : 1674 = 2 * 3 ^ 3 * 31 := by norm_num
  rw [h, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    sigma_one_of_prime (by norm_num : Nat.Prime 2),
    ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 3),
    sigma_one_of_prime (by norm_num : Nat.Prime 31)]
  decide

private lemma sigma_one_3127 : σ 1 3127 = 3240 := by
  have h : 3127 = 53 * 59 := by norm_num
  rw [h, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    sigma_one_of_prime (by norm_num : Nat.Prime 53),
    sigma_one_of_prime (by norm_num : Nat.Prime 59)]
  norm_num

private lemma sigma_one_3128 : σ 1 3128 = 6480 := by
  have h : 3128 = 2 ^ 3 * 17 * 23 := by norm_num
  rw [h, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2),
    sigma_one_of_prime (by norm_num : Nat.Prime 17),
    sigma_one_of_prime (by norm_num : Nat.Prime 23)]
  decide

private lemma sigma_one_5191 : σ 1 5191 = 5400 := by
  have h : 5191 = 29 * 179 := by norm_num
  rw [h, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    sigma_one_of_prime (by norm_num : Nat.Prime 29),
    sigma_one_of_prime (by norm_num : Nat.Prime 179)]
  norm_num

private lemma sigma_one_5192 : σ 1 5192 = 10800 := by
  have h : 5192 = 2 ^ 3 * 11 * 59 := by norm_num
  rw [h, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2),
    sigma_one_of_prime (by norm_num : Nat.Prime 11),
    sigma_one_of_prime (by norm_num : Nat.Prime 59)]
  decide

private lemma sigma_one_7615 : σ 1 7615 = 9144 := by
  have h : 7615 = 5 * 1523 := by norm_num
  rw [h, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    sigma_one_of_prime (by norm_num : Nat.Prime 5),
    sigma_one_of_prime (by norm_num : Nat.Prime 1523)]
  norm_num

private lemma sigma_one_7616 : σ 1 7616 = 18288 := by
  have h : 7616 = 2 ^ 6 * 7 * 17 := by norm_num
  rw [h, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2),
    sigma_one_of_prime (by norm_num : Nat.Prime 7),
    sigma_one_of_prime (by norm_num : Nat.Prime 17)]
  decide

private lemma sigma_one_12035 : σ 1 12035 = 15120 := by
  have h : 12035 = 5 * 29 * 83 := by norm_num
  rw [h, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    sigma_one_of_prime (by norm_num : Nat.Prime 5),
    sigma_one_of_prime (by norm_num : Nat.Prime 29),
    sigma_one_of_prime (by norm_num : Nat.Prime 83)]
  norm_num

private lemma sigma_one_12036 : σ 1 12036 = 30240 := by
  have h : 12036 = 2 ^ 2 * 3 * 17 * 59 := by norm_num
  rw [h, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2),
    sigma_one_of_prime (by norm_num : Nat.Prime 3),
    sigma_one_of_prime (by norm_num : Nat.Prime 17),
    sigma_one_of_prime (by norm_num : Nat.Prime 59)]
  decide

/-- Every element of `solutionsTwoSample = {5, 125, 1253, 1673, 3127, 5191, 7615, 12035}` is a
verified solution to $\sigma(n + 1) = 2 \sigma(n)$. -/
theorem mem_erdosSierpinskiGenSet_two_of_mem_sample {n : ℕ} (hn : n ∈ solutionsTwoSample) :
    n ∈ erdosSierpinskiGenSet 2 := by
  simp only [solutionsTwoSample, mem_insert, mem_singleton] at hn
  rw [mem_erdosSierpinskiGenSet_iff_sigma_eq]
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [sigma_one_6, sigma_one_5]
  · rw [sigma_one_126, sigma_one_125]
  · rw [sigma_one_1254, sigma_one_1253]
  · rw [sigma_one_1674, sigma_one_1673]
  · rw [sigma_one_3128, sigma_one_3127]
  · rw [sigma_one_5192, sigma_one_5191]
  · rw [sigma_one_7616, sigma_one_7615]
  · rw [sigma_one_12036, sigma_one_12035]

private lemma sigma_one_1919 : σ 1 1919 = 2040 := by
  have h : 1919 = 19 * 101 := by norm_num
  rw [h, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    sigma_one_of_prime (by norm_num : Nat.Prime 19),
    sigma_one_of_prime (by norm_num : Nat.Prime 101)]
  norm_num

private lemma sigma_one_1920 : σ 1 1920 = 6120 := by
  have h : 1920 = 2 ^ 7 * 3 * 5 := by norm_num
  rw [h, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2),
    sigma_one_of_prime (by norm_num : Nat.Prime 3),
    sigma_one_of_prime (by norm_num : Nat.Prime 5)]
  decide

private lemma sigma_one_2759 : σ 1 2759 = 2880 := by
  have h : 2759 = 31 * 89 := by norm_num
  rw [h, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    sigma_one_of_prime (by norm_num : Nat.Prime 31),
    sigma_one_of_prime (by norm_num : Nat.Prime 89)]
  norm_num

private lemma sigma_one_2760 : σ 1 2760 = 8640 := by
  have h : 2760 = 2 ^ 3 * 3 * 5 * 23 := by norm_num
  rw [h, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2),
    sigma_one_of_prime (by norm_num : Nat.Prime 3),
    sigma_one_of_prime (by norm_num : Nat.Prime 5),
    sigma_one_of_prime (by norm_num : Nat.Prime 23)]
  decide

private lemma sigma_one_11219 : σ 1 11219 = 12096 := by
  have hfac : 11219 = 13 * 863 := by norm_num
  rw [hfac, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    sigma_one_of_prime (by norm_num : Nat.Prime 13),
    sigma_one_of_prime (by norm_num : Nat.Prime 863)]
  norm_num

private lemma sigma_one_11220 : σ 1 11220 = 36288 := by
  have h : 11220 = 2 ^ 2 * 3 * 5 * 11 * 17 := by norm_num
  rw [h, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2),
    sigma_one_of_prime (by norm_num : Nat.Prime 3),
    sigma_one_of_prime (by norm_num : Nat.Prime 5),
    sigma_one_of_prime (by norm_num : Nat.Prime 11),
    sigma_one_of_prime (by norm_num : Nat.Prime 17)]
  decide

/-- Every element of `solutionsThreeSample = {1, 1919, 2759, 11219}` is a verified solution to
$\sigma(n + 1) = 3 \sigma(n)$. -/
theorem mem_erdosSierpinskiGenSet_three_of_mem_sample {n : ℕ} (hn : n ∈ solutionsThreeSample) :
    n ∈ erdosSierpinskiGenSet 3 := by
  simp only [solutionsThreeSample, mem_insert, mem_singleton] at hn
  rw [mem_erdosSierpinskiGenSet_iff_sigma_eq]
  rcases hn with rfl | rfl | rfl | rfl
  · exact mem_erdosSierpinskiGenSet_iff_sigma_eq.mp one_mem_erdosSierpinskiGenSet_three
  · rw [sigma_one_1920, sigma_one_1919]
  · rw [sigma_one_2760, sigma_one_2759]
  · rw [sigma_one_11220, sigma_one_11219]

end InitialSolutions

/-! ### 2. Polynomial Family and Conditional Infinitude (`Theorem 4.1`) -/

section SchinzelFamily

/-- First linear factor $P_1(X) = 252 X + 223$ in the `k = 2` polynomial family. -/
noncomputable def schinzelPoly1 : ℤ[X] := C 252 * X + C 223

/-- Second linear factor $P_2(X) = 6 X + 5$ in the `k = 2` polynomial family. -/
noncomputable def schinzelPoly2 : ℤ[X] := C 6 * X + C 5

/-- Third linear factor $P_3(X) = 7 X + 6$ in the `k = 2` polynomial family. -/
noncomputable def schinzelPoly3 : ℤ[X] := C 7 * X + C 6

/-- Fourth linear factor $P_4(X) = 36 X + 31$ in the `k = 2` polynomial family. -/
noncomputable def schinzelPoly4 : ℤ[X] := C 36 * X + C 31

/-- Four-polynomial family $\{252X + 223,\, 6X + 5,\, 7X + 6,\, 36X + 31\}$ used in
`Theorem 4.1` of `arXiv:2605.21524v1`. -/
noncomputable def schinzelSolutionFamily : Finset ℤ[X] :=
  {schinzelPoly1, schinzelPoly2, schinzelPoly3, schinzelPoly4}

/-- Consecutive-integer polynomial identity
$(252 x + 223)(6 x + 5) + 1 = 6(7 x + 6)(36 x + 31) = 1512 x^2 + 2598 x + 1116$. -/
theorem schinzel_poly_consec_identity (x : ℕ) :
    (252 * x + 223) * (6 * x + 5) + 1 = 6 * (7 * x + 6) * (36 * x + 31) := by
  ring

/-- Whenever `1 ≤ x` and the four values `252x + 223`, `6x + 5`, `7x + 6`, and `36x + 31` are
prime, `n(x) = (252x + 223)(6x + 5)` belongs to `erdosSierpinskiGenSet 2`. -/
theorem mem_erdosSierpinskiGenSet_two_of_simultaneous_primes {x : ℕ} (hx : 1 ≤ x)
    (hp1 : (252 * x + 223).Prime) (hp2 : (6 * x + 5).Prime)
    (hp3 : (7 * x + 6).Prime) (hp4 : (36 * x + 31).Prime) :
    (252 * x + 223) * (6 * x + 5) ∈ erdosSierpinskiGenSet 2 := by
  rw [mem_erdosSierpinskiGenSet_iff_sigma_eq, schinzel_poly_consec_identity x, mul_assoc 6]
  have hne12 : 252 * x + 223 ≠ 6 * x + 5 := by omega
  have hne34 : 7 * x + 6 ≠ 36 * x + 31 := by omega
  have hcop12 : (252 * x + 223).Coprime (6 * x + 5) :=
    (Nat.coprime_primes hp1 hp2).mpr hne12
  have hcop34 : (7 * x + 6).Coprime (36 * x + 31) :=
    (Nat.coprime_primes hp3 hp4).mpr hne34
  have hcop6_3 : Nat.Coprime 6 (7 * x + 6) :=
    (hp3.coprime_iff_not_dvd.mpr (fun hdvd ↦ by
      have : 7 * x + 6 ≤ 6 := Nat.le_of_dvd (by decide) hdvd
      omega)).symm
  have hcop6_4 : Nat.Coprime 6 (36 * x + 31) :=
    (hp4.coprime_iff_not_dvd.mpr (fun hdvd ↦ by
      have : 36 * x + 31 ≤ 6 := Nat.le_of_dvd (by decide) hdvd
      omega)).symm
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcop6_3.mul_right hcop6_4),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop34,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop12,
    sigma_one_6,
    sigma_one_of_prime hp1,
    sigma_one_of_prime hp2,
    sigma_one_of_prime hp3,
    sigma_one_of_prime hp4]
  ring

private lemma linear_poly_ne {a₁ b₁ a₂ b₂ : ℤ} (h : b₁ ≠ b₂) :
    C a₁ * X + C b₁ ≠ C a₂ * X + C b₂ :=
  fun heq ↦ h (by simpa using congr_arg (fun f : ℤ[X] ↦ f.eval 0) heq)

/-- The polynomial family `schinzelSolutionFamily` is an admissible Schinzel family
(`Polynomial.IsSchinzelFamily`): each member is irreducible over `ℤ` with positive leading
coefficient, and $P(1) = 4550025$, $P(2) = 25459480$ have $\gcd(P(1), P(2)) = 5$ while
$5 \nmid P(3)$. -/
theorem isSchinzelFamily_schinzelSolutionFamily :
    Polynomial.IsSchinzelFamily schinzelSolutionFamily := by
  rw [Polynomial.isSchinzelFamily_iff]
  refine ⟨fun f hf ↦ ?_, ?_⟩
  · simp only [schinzelSolutionFamily, mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · have hb := Polynomial.isBunyakovsky_C_mul_X_add_C (a := 252) (b := 223) (by norm_num)
        (by decide)
      exact ⟨hb.leadingCoeff_pos, hb.irreducible⟩
    · have hb := Polynomial.isBunyakovsky_C_mul_X_add_C (a := 6) (b := 5) (by norm_num)
        (by decide)
      exact ⟨hb.leadingCoeff_pos, hb.irreducible⟩
    · have hb := Polynomial.isBunyakovsky_C_mul_X_add_C (a := 7) (b := 6) (by norm_num)
        (by decide)
      exact ⟨hb.leadingCoeff_pos, hb.irreducible⟩
    · have hb := Polynomial.isBunyakovsky_C_mul_X_add_C (a := 36) (b := 31) (by norm_num)
        (by decide)
      exact ⟨hb.leadingCoeff_pos, hb.irreducible⟩
  · have hne12 : schinzelPoly1 ≠ schinzelPoly2 := linear_poly_ne (by norm_num)
    have hne13 : schinzelPoly1 ≠ schinzelPoly3 := linear_poly_ne (by norm_num)
    have hne14 : schinzelPoly1 ≠ schinzelPoly4 := linear_poly_ne (by norm_num)
    have hne23 : schinzelPoly2 ≠ schinzelPoly3 := linear_poly_ne (by norm_num)
    have hne24 : schinzelPoly2 ≠ schinzelPoly4 := linear_poly_ne (by norm_num)
    have hne34 : schinzelPoly3 ≠ schinzelPoly4 := linear_poly_ne (by norm_num)
    have hprod : ∀ x : ℤ, (∏ f ∈ schinzelSolutionFamily, f).eval x =
        schinzelPoly1.eval x * (schinzelPoly2.eval x *
          (schinzelPoly3.eval x * schinzelPoly4.eval x)) := by
      intro x
      simp only [schinzelSolutionFamily]
      rw [prod_insert (by simp [hne12, hne13, hne14]),
        prod_insert (by simp [hne23, hne24]),
        prod_insert (by simp [hne34]), prod_singleton]
      simp only [eval_mul]
    refine Polynomial.hasNoFixedPrimeDivisor_of_gcd_eval_dvd_prime
      (a := 1) (b := 2) (c := 3) (p := 5) (Nat.prime_five) ?_ ?_
    · rw [hprod 1, hprod 2]
      simp only [schinzelPoly1, schinzelPoly2, schinzelPoly3, schinzelPoly4,
        eval_add, eval_mul, eval_C, eval_X]
      norm_num
    · rw [hprod 3]
      simp only [schinzelPoly1, schinzelPoly2, schinzelPoly3, schinzelPoly4,
        eval_add, eval_mul, eval_C, eval_X]
      norm_num

/-- **Theorem 4.1 (`arXiv:2605.21524v1`)**: Assuming Schinzel's Hypothesis H
(`Polynomial.SchinzelHypothesisH`), the equation $\sigma(n + 1) = 2 \sigma(n)$ has infinitely
many positive integer solutions (`(erdosSierpinskiGenSet 2).Infinite`). -/
theorem infinite_erdosSierpinskiGenSet_two_of_schinzel (hH : Polynomial.SchinzelHypothesisH) :
    (erdosSierpinskiGenSet 2).Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  have hsim := hH schinzelSolutionFamily isSchinzelFamily_schinzelSolutionFamily
  rw [Polynomial.hasInfinitelyManySimultaneousPrimes_iff_forall_exists] at hsim
  obtain ⟨m, hm_ge, hprimes⟩ := hsim (max 1 (N + 1))
  have hm_nat : 1 ≤ m := (le_max_left 1 (N + 1)).trans hm_ge
  have hp1_int : Prime (schinzelPoly1.eval (m : ℤ)) :=
    (hprimes.2 schinzelPoly1 (by simp [schinzelSolutionFamily])).2
  have hp2_int : Prime (schinzelPoly2.eval (m : ℤ)) :=
    (hprimes.2 schinzelPoly2 (by simp [schinzelSolutionFamily])).2
  have hp3_int : Prime (schinzelPoly3.eval (m : ℤ)) :=
    (hprimes.2 schinzelPoly3 (by simp [schinzelSolutionFamily])).2
  have hp4_int : Prime (schinzelPoly4.eval (m : ℤ)) :=
    (hprimes.2 schinzelPoly4 (by simp [schinzelSolutionFamily])).2
  have hev1 : schinzelPoly1.eval (m : ℤ) = ((252 * m + 223 : ℕ) : ℤ) := by
    simp [schinzelPoly1]
  have hev2 : schinzelPoly2.eval (m : ℤ) = ((6 * m + 5 : ℕ) : ℤ) := by
    simp [schinzelPoly2]
  have hev3 : schinzelPoly3.eval (m : ℤ) = ((7 * m + 6 : ℕ) : ℤ) := by
    simp [schinzelPoly3]
  have hev4 : schinzelPoly4.eval (m : ℤ) = ((36 * m + 31 : ℕ) : ℤ) := by
    simp [schinzelPoly4]
  rw [hev1, Nat.prime_iff_prime_int.symm] at hp1_int
  rw [hev2, Nat.prime_iff_prime_int.symm] at hp2_int
  rw [hev3, Nat.prime_iff_prime_int.symm] at hp3_int
  rw [hev4, Nat.prime_iff_prime_int.symm] at hp4_int
  refine ⟨(252 * m + 223) * (6 * m + 5),
    mem_erdosSierpinskiGenSet_two_of_simultaneous_primes hm_nat hp1_int hp2_int hp3_int hp4_int, ?_⟩
  have hmN : N < m := by
    have : N + 1 ≤ m := (le_max_right 1 (N + 1)).trans hm_ge
    omega
  nlinarith

end SchinzelFamily

/-! ### 3. Generalized Erdős–Sierpiński Conjecture (`Conjecture 4.2`) -/

section GeneralizedConjecture

/-- **Conjecture 4.2 (`arXiv:2605.21524v1`)**: For every positive integer `k ≥ 1`, the equation
$\sigma(n + 1) = k \sigma(n)$ has infinitely many positive integer solutions. -/
def GeneralizedErdosSierpinskiConjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k → (erdosSierpinskiGenSet k).Infinite

/-- Defining equation for `GeneralizedErdosSierpinskiConjecture`. -/
theorem generalizedErdosSierpinskiConjecture_def :
    GeneralizedErdosSierpinskiConjecture =
      (∀ k : ℕ, 1 ≤ k → (erdosSierpinskiGenSet k).Infinite) := rfl

/-- Unfolding characterization of `GeneralizedErdosSierpinskiConjecture`. -/
theorem generalizedErdosSierpinskiConjecture_iff :
    GeneralizedErdosSierpinskiConjecture ↔
      ∀ k : ℕ, 1 ≤ k → {n : ℕ | σ 1 (n + 1) = k * σ 1 n}.Infinite := by
  refine forall₂_congr fun k _ ↦ ?_
  rw [erdosSierpinskiGenSet_eq_setOf_sigma_eq]

/-- Specializing `GeneralizedErdosSierpinskiConjecture` to `k = 1` recovers the classical
Erdős–Sierpiński conjecture (`Nat.ErdosSierpinskiConjecture`). -/
theorem GeneralizedErdosSierpinskiConjecture.erdosSierpinskiConjecture
    (h : GeneralizedErdosSierpinskiConjecture) : Nat.ErdosSierpinskiConjecture := by
  rw [Nat.erdosSierpinskiConjecture_iff]
  simpa [erdosSierpinskiGenSet_def] using h 1 le_rfl

end GeneralizedConjecture

/-! ### 4. Structural Divisor Connections (Sections 1 & 5) -/

section StructuralConnections

/-- If `n ∈ erdosSierpinskiGenSet k`, then `k` divides `σ 1 (n + 1)` (the necessary congruence
condition for `n + 1` to be `k`-layered). -/
theorem dvd_sigma_one_succ_of_mem_erdosSierpinskiGenSet {k n : ℕ}
    (hn : n ∈ erdosSierpinskiGenSet k) : k ∣ σ 1 (n + 1) :=
  ⟨σ 1 n, (mem_erdosSierpinskiGenSet_iff_sigma_eq.mp hn)⟩

/-- Whenever `p` is prime, `p ∈ erdosSierpinskiGenSet k` if and only if `p + 1` is `k`-perfect
(`Nat.IsKPerfect (p + 1) k`). -/
theorem mem_erdosSierpinskiGenSet_iff_isKPerfect_succ_of_prime {k p : ℕ} (hp : p.Prime) :
    p ∈ erdosSierpinskiGenSet k ↔ (p + 1).IsKPerfect k := by
  rw [mem_erdosSierpinskiGenSet_iff_sigma_eq, Nat.isKPerfect_succ_iff_sigma_one_eq_of_prime hp]

/-- For `k = 2`, `p = 5` is the unique prime solution to $\sigma(n + 1) = 2 \sigma(n)$
(Torabi and Fatehizadeh 2021). -/
theorem prime_mem_erdosSierpinskiGenSet_two_iff {p : ℕ} (hp : p.Prime) :
    p ∈ erdosSierpinskiGenSet 2 ↔ p = 5 := by
  refine ⟨fun hsol ↦ ?_, fun h5 ↦ h5 ▸ five_mem_erdosSierpinskiGenSet_two⟩
  rw [mem_erdosSierpinskiGenSet_iff_isKPerfect_succ_of_prime hp,
    Nat.isKPerfect_two_iff_perfect] at hsol
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    have hσ := hsol.1
    revert hσ; decide
  have hp_odd : Odd p := hp.odd_of_ne_two hp_ne2
  have heven : Even (p + 1) := hp_odd.add_odd odd_one
  obtain ⟨m, _, hq_eq⟩ := Nat.exists_eq_two_pow_mul_mersenne_of_even_perfect heven hsol
  rw [mersenne] at hq_eq
  have hm_ne0 : m ≠ 0 := by
    rintro rfl
    have hp2 := hp.two_le
    norm_num at hq_eq
    omega
  have hpow_ge2 : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
  have hfac : p = (2 ^ m - 1) * (2 ^ (m + 1) + 1) := by
    have hpow2 : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
    zify [show 1 ≤ 2 ^ m by omega, show 1 ≤ 2 ^ (m + 1) by omega] at hq_eq ⊢
    have hpow2_z : (2 ^ (m + 1) : ℤ) = 2 * (2 ^ m : ℤ) := by exact_mod_cast hpow2
    nlinarith
  rcases hp.eq_one_or_self_of_dvd (2 ^ m - 1) ⟨2 ^ (m + 1) + 1, hfac⟩ with h1 | hself
  · have hm_eq1 : m = 1 := by
      have : 2 ^ m = 2 := by omega
      exact Nat.pow_right_injective (by decide : 1 < 2) this
    subst hm_eq1; norm_num at hfac; exact hfac
  · exfalso
    have : 2 ^ m - 1 < p := by
      have : 2 ≤ 2 ^ (m + 1) + 1 := by omega
      nlinarith [show 1 ≤ 2 ^ m - 1 by omega]
    omega

/-- For `2 ≤ k` and `2 ≤ n`, any solution `n ∈ erdosSierpinskiGenSet k` makes `n + 1` non-deficient
(`2 * (n + 1) ≤ σ 1 (n + 1)`). -/
theorem two_mul_succ_le_sigma_one_succ {k n : ℕ} (hk : 2 ≤ k) (hn2 : 2 ≤ n)
    (hsol : n ∈ erdosSierpinskiGenSet k) : 2 * (n + 1) ≤ σ 1 (n + 1) := by
  rw [mem_erdosSierpinskiGenSet_iff_sigma_eq] at hsol
  have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := fun d hd ↦ by
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | hd
    · exact Nat.one_mem_divisors.mpr (by omega)
    · exact hd ▸ Nat.mem_divisors_self n (by omega)
  have hσn : n + 1 ≤ σ 1 n := by
    rw [ArithmeticFunction.sigma_one_apply]
    have hle := sum_le_sum_of_subset_of_nonneg hsub (f := id) (fun _ _ _ ↦ Nat.zero_le _)
    rw [sum_pair (by omega : 1 ≠ n)] at hle
    dsimp only [id] at hle; omega
  nlinarith

/-- For `3 ≤ k` and `2 ≤ n`, any solution `n ∈ erdosSierpinskiGenSet k` makes `n + 1` strictly
abundant (`2 * (n + 1) < σ 1 (n + 1)`). -/
theorem abundant_succ_of_three_le {k n : ℕ} (hk : 3 ≤ k) (hn2 : 2 ≤ n)
    (hsol : n ∈ erdosSierpinskiGenSet k) : 2 * (n + 1) < σ 1 (n + 1) := by
  rw [mem_erdosSierpinskiGenSet_iff_sigma_eq] at hsol
  have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := fun d hd ↦ by
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | hd
    · exact Nat.one_mem_divisors.mpr (by omega)
    · exact hd ▸ Nat.mem_divisors_self n (by omega)
  have hσn : n + 1 ≤ σ 1 n := by
    rw [ArithmeticFunction.sigma_one_apply]
    have hle := sum_le_sum_of_subset_of_nonneg hsub (f := id) (fun _ _ _ ↦ Nat.zero_le _)
    rw [sum_pair (by omega : 1 ≠ n)] at hle
    dsimp only [id] at hle; omega
  nlinarith

end StructuralConnections

end Papers.arxiv_2605_21524
