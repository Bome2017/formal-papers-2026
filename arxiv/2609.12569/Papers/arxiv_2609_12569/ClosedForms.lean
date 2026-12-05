module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Abdelaidoum, El-Mehdi Mehiri, Hacène
   Belbachir, "Rotating-Memory Fibonacci Numbers and Periodic Tilings", arXiv:2609.12569,
   https://arxiv.org/abs/2609.12569. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12569.Basic

import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Closed Forms and Valuations of Rotating-Memory Fibonacci Numbers (`arXiv:2609.12569`)

Closed-form formulas for the small-period sequences $R_n^{(2)}$ and $R_n^{(3)}$, exact $2$-adic
and $3$-adic valuations for periods $k \ge 4$, and complete-block sums from Section 4.1 of
`main.tex` (`arXiv:2609.12569`).

## Main declarations

* `RotatingMemoryFib.rotatingMemoryFib_two_mul`,
  `RotatingMemoryFib.rotatingMemoryFib_two_mul_add_one`,
  `RotatingMemoryFib.rotatingMemoryFib_three_mul`,
  `RotatingMemoryFib.rotatingMemoryFib_three_mul_add_one`,
  `RotatingMemoryFib.rotatingMemoryFib_three_mul_add_two`: closed forms for $k = 2$ and $k = 3$.
* `RotatingMemoryFib.multiplicity_three_rotatingMemoryFib`,
  `RotatingMemoryFib.multiplicity_two_rotatingMemoryFib`,
  `RotatingMemoryFib.padicValNat_three_rotatingMemoryFib`,
  `RotatingMemoryFib.padicValNat_two_rotatingMemoryFib`,
  `RotatingMemoryFib.factorization_rotatingMemoryFib`,
  `RotatingMemoryFib.factorization_three_rotatingMemoryFib`,
  `RotatingMemoryFib.factorization_two_rotatingMemoryFib`: exact $3$-adic and $2$-adic
  valuations, multiplicities, and prime factorizations of $R_{q k + r}^{(k)}$ for $k \ge 4$.
* `RotatingMemoryFib.sum_range_rotatingMemoryFib`,
  `RotatingMemoryFib.sum_range_rotatingMemoryFib_of_four_le`,
  `RotatingMemoryFib.sum_range_rotatingMemoryFib_piecewise`: closed-form sums over complete
  periods $\sum_{r=0}^{k-1} R_{q k + r}^{(k)}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.12569`, Section 4.1):
* Proposition `\label{prop:closed-small-k}`: `RotatingMemoryFib.rotatingMemoryFib_two_mul`,
  `RotatingMemoryFib.rotatingMemoryFib_two_mul_add_one`,
  `RotatingMemoryFib.rotatingMemoryFib_three_mul`,
  `RotatingMemoryFib.rotatingMemoryFib_three_mul_add_one`,
  `RotatingMemoryFib.rotatingMemoryFib_three_mul_add_two`.
* Corollary `\label{cor:valuations}`: `RotatingMemoryFib.padicValNat_three_rotatingMemoryFib`,
  `RotatingMemoryFib.padicValNat_two_rotatingMemoryFib`,
  `RotatingMemoryFib.multiplicity_three_rotatingMemoryFib`,
  `RotatingMemoryFib.multiplicity_two_rotatingMemoryFib`,
  `RotatingMemoryFib.factorization_rotatingMemoryFib`,
  `RotatingMemoryFib.factorization_three_rotatingMemoryFib`,
  `RotatingMemoryFib.factorization_two_rotatingMemoryFib`.
* Proposition `\label{prop:block-sums}`: `RotatingMemoryFib.sum_range_rotatingMemoryFib`,
  `RotatingMemoryFib.sum_range_rotatingMemoryFib_of_four_le`,
  `RotatingMemoryFib.sum_range_rotatingMemoryFib_piecewise`.

-/

@[expose] public section

namespace Papers.arxiv_2609_12569.RotatingMemoryFib

/-! ### Small-Period Closed Forms -/

section SmallPeriodClosedForms

/-- Closed form for even indices of the period-`2` sequence: for `1 ≤ q`,
`R_{2 * q}^(2) = 3 ^ (q - 1)`. -/
theorem rotatingMemoryFib_two_mul {q : ℕ} (hq : 1 ≤ q) :
    rotatingMemoryFib 2 (2 * q) = 3 ^ (q - 1) := by
  simpa [mul_comm] using
    rotatingMemoryFib_mul_add (k := 2) (q := q) (r := 0) le_rfl hq (by decide)

/-- Closed form for odd indices from `3` onward of the period-`2` sequence: for `1 ≤ q`,
`R_{2 * q + 1}^(2) = 2 * 3 ^ (q - 1)`. -/
theorem rotatingMemoryFib_two_mul_add_one {q : ℕ} (hq : 1 ≤ q) :
    rotatingMemoryFib 2 (2 * q + 1) = 2 * 3 ^ (q - 1) := by
  simpa [mul_comm] using
    rotatingMemoryFib_mul_add (k := 2) (q := q) (r := 1) le_rfl hq (by decide)

/-- Closed form for indices divisible by `3` of the period-`3` sequence: for `1 ≤ q`,
`R_{3 * q}^(3) = 2 * 6 ^ (q - 1)`. -/
theorem rotatingMemoryFib_three_mul {q : ℕ} (hq : 1 ≤ q) :
    rotatingMemoryFib 3 (3 * q) = 2 * 6 ^ (q - 1) := by
  simpa [mul_comm] using
    rotatingMemoryFib_mul_add (k := 3) (q := q) (r := 0) (by decide) hq (by decide)

/-- Closed form for indices `≡ 1 (mod 3)` from `4` onward of the period-`3` sequence: for `1 ≤ q`,
`R_{3 * q + 1}^(3) = 4 * 6 ^ (q - 1)`. -/
theorem rotatingMemoryFib_three_mul_add_one {q : ℕ} (hq : 1 ≤ q) :
    rotatingMemoryFib 3 (3 * q + 1) = 4 * 6 ^ (q - 1) := by
  rw [mul_comm 3 q, rotatingMemoryFib_mul_add (by decide) hq (by decide),
    rotatingMemoryFib_three_three, periodMultiplier_three]
  ring

/-- Closed form for indices `≡ 2 (mod 3)` from `5` onward of the period-`3` sequence: for `1 ≤ q`,
`R_{3 * q + 2}^(3) = 8 * 6 ^ (q - 1)`. -/
theorem rotatingMemoryFib_three_mul_add_two {q : ℕ} (hq : 1 ≤ q) :
    rotatingMemoryFib 3 (3 * q + 2) = 8 * 6 ^ (q - 1) := by
  rw [mul_comm 3 q, rotatingMemoryFib_mul_add (by decide) hq (by decide),
    rotatingMemoryFib_three_three, periodMultiplier_three]
  ring

end SmallPeriodClosedForms

/-! ### Exact 2-Adic and 3-Adic Valuations -/

section Valuations

/-- Exact multiplicity of `3` in `R_{q * k + r}^(k)` for `k ≥ 4`, `q ≥ 1`, and `r < k`:
`multiplicity 3 (R_{q * k + r}^(k)) = q`. -/
theorem multiplicity_three_rotatingMemoryFib {k q r : ℕ} (hk : 4 ≤ k) (hq : 1 ≤ q)
    (hr : r < k) :
    multiplicity 3 (rotatingMemoryFib k (q * k + r)) = q := by
  have hp3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [rotatingMemoryFib_mul_add_of_four_le hk hq hr]
  exact multiplicity_mul_pow_left q ((k - 2) * q + r - 2) (by decide)

/-- Exact multiplicity of `2` in `R_{q * k + r}^(k)` for `k ≥ 4`, `q ≥ 1`, and `r < k`:
`multiplicity 2 (R_{q * k + r}^(k)) = (k - 2) * q + r - 2`. -/
theorem multiplicity_two_rotatingMemoryFib {k q r : ℕ} (hk : 4 ≤ k) (hq : 1 ≤ q)
    (hr : r < k) :
    multiplicity 2 (rotatingMemoryFib k (q * k + r)) = (k - 2) * q + r - 2 := by
  have hp3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [rotatingMemoryFib_mul_add_of_four_le hk hq hr]
  exact multiplicity_mul_pow_right q ((k - 2) * q + r - 2) (by decide)

/-- Exact `3`-adic valuation of `R_{q * k + r}^(k)` for `k ≥ 4`, `q ≥ 1`, and `r < k`:
`padicValNat 3 (R_{q * k + r}^(k)) = q`. -/
theorem padicValNat_three_rotatingMemoryFib {k q r : ℕ} (hk : 4 ≤ k) (hq : 1 ≤ q)
    (hr : r < k) :
    padicValNat 3 (rotatingMemoryFib k (q * k + r)) = q := by
  rw [Nat.padicValNat_def]
  exact multiplicity_three_rotatingMemoryFib hk hq hr

/-- Exact `2`-adic valuation of `R_{q * k + r}^(k)` for `k ≥ 4`, `q ≥ 1`, and `r < k`:
`padicValNat 2 (R_{q * k + r}^(k)) = (k - 2) * q + r - 2`. -/
theorem padicValNat_two_rotatingMemoryFib {k q r : ℕ} (hk : 4 ≤ k) (hq : 1 ≤ q)
    (hr : r < k) :
    padicValNat 2 (rotatingMemoryFib k (q * k + r)) = (k - 2) * q + r - 2 := by
  rw [Nat.padicValNat_def]
  exact multiplicity_two_rotatingMemoryFib hk hq hr

/-- Complete prime factorization of `R_{q * k + r}^(k)` for `k ≥ 4`, `q ≥ 1`, and `r < k`. -/
theorem factorization_rotatingMemoryFib {k q r : ℕ} (hk : 4 ≤ k) (hq : 1 ≤ q) (hr : r < k) :
    (rotatingMemoryFib k (q * k + r)).factorization =
      Finsupp.single 3 q + Finsupp.single 2 ((k - 2) * q + r - 2) := by
  rw [rotatingMemoryFib_mul_add_of_four_le hk hq hr,
    Nat.factorization_mul (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide)),
    Nat.prime_three.factorization_pow, Nat.prime_two.factorization_pow]

/-- Exact exponent of `3` in `(R_{q * k + r}^(k)).factorization` for `k ≥ 4`, `q ≥ 1`, and
`r < k`. -/
theorem factorization_three_rotatingMemoryFib {k q r : ℕ} (hk : 4 ≤ k) (hq : 1 ≤ q)
    (hr : r < k) :
    (rotatingMemoryFib k (q * k + r)).factorization 3 = q := by
  rw [Nat.factorization_def _ Nat.prime_three]
  exact multiplicity_three_rotatingMemoryFib hk hq hr

/-- Exact exponent of `2` in `(R_{q * k + r}^(k)).factorization` for `k ≥ 4`, `q ≥ 1`, and
`r < k`. -/
theorem factorization_two_rotatingMemoryFib {k q r : ℕ} (hk : 4 ≤ k) (hq : 1 ≤ q)
    (hr : r < k) :
    (rotatingMemoryFib k (q * k + r)).factorization 2 = (k - 2) * q + r - 2 := by
  rw [Nat.factorization_def _ Nat.prime_two]
  exact multiplicity_two_rotatingMemoryFib hk hq hr

end Valuations

/-! ### Complete-Block Sums -/

section BlockSums

private theorem sum_range_two_pow (k : ℕ) :
    ∑ r ∈ Finset.range k, 2 ^ r = 2 ^ k - 1 := by
  simpa using geom_sum_mul_of_one_le (x := 2) (by decide : 1 ≤ 2) k

/-- Complete-block sum formula for all `k ≥ 2` and `q ≥ 1`:
`∑ r ∈ Finset.range k, R_{q * k + r}^(k) = (2 ^ k - 1) * R_k^(k) * c_k ^ (q - 1)`. -/
theorem sum_range_rotatingMemoryFib {k q : ℕ} (hk : 2 ≤ k) (hq : 1 ≤ q) :
    ∑ r ∈ Finset.range k, rotatingMemoryFib k (q * k + r) =
      (2 ^ k - 1) * rotatingMemoryFib k k * periodMultiplier k ^ (q - 1) := by
  have hsum :
      ∑ r ∈ Finset.range k, rotatingMemoryFib k (q * k + r) =
        ∑ r ∈ Finset.range k,
          2 ^ r * (rotatingMemoryFib k k * periodMultiplier k ^ (q - 1)) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [rotatingMemoryFib_mul_add hk hq (Finset.mem_range.mp hr), mul_assoc]
  rw [hsum, ← Finset.sum_mul, sum_range_two_pow, ← mul_assoc]

/-- Explicit complete-block sum formula for `k ≥ 4` and `q ≥ 1`:
`∑ r ∈ Finset.range k, R_{q * k + r}^(k) = (2 ^ k - 1) * 3 ^ q * 2 ^ ((k - 2) * q - 2)`. -/
theorem sum_range_rotatingMemoryFib_of_four_le {k q : ℕ} (hk : 4 ≤ k) (hq : 1 ≤ q) :
    ∑ r ∈ Finset.range k, rotatingMemoryFib k (q * k + r) =
      (2 ^ k - 1) * 3 ^ q * 2 ^ ((k - 2) * q - 2) := by
  have hk2 : 2 ≤ (k - 2) * q :=
    calc
      2 = (4 - 2) * 1 := by decide
      _ ≤ (k - 2) * q := Nat.mul_le_mul (by omega) hq
  have hsum :
      ∑ r ∈ Finset.range k, rotatingMemoryFib k (q * k + r) =
        ∑ r ∈ Finset.range k, 2 ^ r * (3 ^ q * 2 ^ ((k - 2) * q - 2)) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [rotatingMemoryFib_mul_add_of_four_le hk hq (Finset.mem_range.mp hr)]
    have hexp : (k - 2) * q + r - 2 = (k - 2) * q - 2 + r := by omega
    rw [hexp, pow_add]
    ring
  rw [hsum, ← Finset.sum_mul, sum_range_two_pow, ← mul_assoc]

/-- Piecewise complete-block sum formula for all `k ≥ 2` and `q ≥ 1`, distinguishing `k = 2, 3`
from `k ≥ 4`. -/
theorem sum_range_rotatingMemoryFib_piecewise {k q : ℕ} (hk : 2 ≤ k) (hq : 1 ≤ q) :
    ∑ r ∈ Finset.range k, rotatingMemoryFib k (q * k + r) =
      if k = 2 ∨ k = 3 then
        (2 ^ k - 1) * rotatingMemoryFib k k * periodMultiplier k ^ (q - 1)
      else
        (2 ^ k - 1) * 3 ^ q * 2 ^ ((k - 2) * q - 2) := by
  split_ifs with hk23
  · exact sum_range_rotatingMemoryFib hk hq
  · exact sum_range_rotatingMemoryFib_of_four_le (by omega) hq

end BlockSums

end Papers.arxiv_2609_12569.RotatingMemoryFib
