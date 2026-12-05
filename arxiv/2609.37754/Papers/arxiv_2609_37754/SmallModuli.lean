module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Fairfax-Ball, "Restricted Binomial
   GCDs at Primes Congruent to -1", arXiv:2609.37754, https://arxiv.org/abs/2609.37754. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_37754.Preliminaries
public import Papers.arxiv_2609_37754.MinusOneValuation
public import Papers.arxiv_2609_37754.PlusOneScaling
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Small-Modulus Valuation Formulas ($m = 3, 4, 6$) and Benchmark Evaluations

This module derives the complete prime-by-prime $p$-adic valuation formulas for the restricted
binomial greatest common divisor $G(N; m)$ for the small moduli $m \in \{3, 4, 6\}$, together with
McTague's exceptional mixed-parity valuation-$2$ example and concrete non-vacuity witnesses across
every branch of the minus-one, plus-one, and small-modulus theorems, formalized in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2609_37754.modulusThreeFormula`,
  `Papers.arxiv_2609_37754.modulus_three_valuation`: complete prime-by-prime $p$-adic valuation
  formula for $G(N; 3)$ when $3 \mid N$ and $3 < N$, together with branch theorems for $p = 3$,
  $p \equiv 1 \pmod 3$, and $p \equiv -1 \pmod 3$.
* `Papers.arxiv_2609_37754.modulusFourFormula`,
  `Papers.arxiv_2609_37754.modulus_four_valuation`: complete prime-by-prime $p$-adic valuation
  formula for $G(N; 4)$ when $4 \mid N$ and $4 < N$, together with branch theorems for $p = 2$,
  $p \equiv 1 \pmod 4$, and $p \equiv -1 \pmod 4$.
* `Papers.arxiv_2609_37754.modulusSixFormula`,
  `Papers.arxiv_2609_37754.modulus_six_valuation`: complete prime-by-prime $p$-adic valuation
  formula for $G(N; 6)$ when $6 \mid N$ and $6 < N$, together with branch theorems for $p = 2$,
  $p = 3$, $p \equiv 1 \pmod 6$, and $p \equiv -1 \pmod 6$.
* `Papers.arxiv_2609_37754.mctague_exception_valuation`: verification of McTague's example
  $v_2(G(6; 3)) = 2$, plus concrete intended-domain witnesses for all branches of
  `minus_one_valuation` and the small-modulus corollaries.

## Source correspondence

*  (Remark): `mctague_exception_valuation`.
* : `modulusThreeFormula`, `modulus_three_valuation`, and its
  branch theorems.
* : `modulusFourFormula`, `modulus_four_valuation`, and its
  branch theorems.
* : `modulusSixFormula`, `modulus_six_valuation`, and its
  branch theorems.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_37754

/-! ### 1. Modulus 3 Valuation Formula -/

/-- The complete prime-by-prime $p$-adic valuation formula for $G(N; 3)$ when $3 \mid N$ and
$3 < N$. -/
def modulusThreeFormula (p N : ℕ) : ℕ :=
  if p = 3 then plusOneFormula 1 3 (N / 3)
  else if (p : ℤ) ≡ 1 [ZMOD 3] then plusOneFormula 3 p N
  else minusOneFormula 3 p N

/-- Definitional unfolding of `modulusThreeFormula`. -/
lemma modulusThreeFormula_def (p N : ℕ) :
    modulusThreeFormula p N =
      if p = 3 then plusOneFormula 1 3 (N / 3)
      else if (p : ℤ) ≡ 1 [ZMOD 3] then plusOneFormula 3 p N
      else minusOneFormula 3 p N := rfl

/-- Evaluation of `modulusThreeFormula` at $p = 3$. -/
@[simp]
lemma modulusThreeFormula_eq_three (N : ℕ) :
    modulusThreeFormula 3 N = plusOneFormula 1 3 (N / 3) := by
  rw [modulusThreeFormula_def, ite_eq_left rfl]

/-- Evaluation of `modulusThreeFormula` when $p \equiv 1 \pmod 3$. -/
lemma modulusThreeFormula_of_modEq_one {p N : ℕ} (hpm : (p : ℤ) ≡ 1 [ZMOD 3]) :
    modulusThreeFormula p N = plusOneFormula 3 p N := by
  have hp3 : p ≠ 3 := by
    rintro rfl
    rw [Int.ModEq] at hpm
    omega
  rw [modulusThreeFormula_def, ite_eq_right hp3, ite_eq_left hpm]

/-- Evaluation of `modulusThreeFormula` when $p \equiv -1 \pmod 3$. -/
lemma modulusThreeFormula_of_modEq_neg_one {p N : ℕ} (hpm : (p : ℤ) ≡ -1 [ZMOD 3]) :
    modulusThreeFormula p N = minusOneFormula 3 p N := by
  have hp3 : p ≠ 3 := by
    rintro rfl
    rw [Int.ModEq] at hpm
    omega
  have hnot1 : ¬ ((p : ℤ) ≡ 1 [ZMOD 3]) := by
    intro h1
    rw [Int.ModEq] at h1 hpm
    omega
  rw [modulusThreeFormula_def, ite_eq_right hp3, ite_eq_right hnot1]

/-- For $3 \mid N$ and $3 < N$, the $3$-adic valuation of $G(N; 3)$ reduces via scaling to
$M_+(1, 3, N / 3)$. -/
theorem modulus_three_valuation_eq_three {N : ℕ} (hN : 3 ∣ N) (hlt : 3 < N) :
    padicValNat 3 (restrictedBinomGcd N 3) = plusOneFormula 1 3 (N / 3) := by
  rcases hN with ⟨N', rfl⟩
  have hN'_gt : 1 < N' := by omega
  have hdiv : 3 * N' / 3 = N' := Nat.mul_div_right N' (by decide)
  have hscale := scaling_valuation Nat.prime_three 1 1 N'
  rw [pow_one, mul_one] at hscale
  rw [hdiv, hscale]
  exact plus_one_valuation zero_lt_one (one_dvd N') hN'_gt Nat.prime_three
    (by decide : (3 : ℤ) ≡ 1 [ZMOD 1])

/-- For prime $p \equiv 1 \pmod 3$, $3 \mid N$, and $3 < N$, $v_p(G(N; 3)) = M_+(3, p, N)$. -/
theorem modulus_three_valuation_modEq_one {N p : ℕ} (hp : p.Prime) (hN : 3 ∣ N) (hlt : 3 < N)
    (hpm : (p : ℤ) ≡ 1 [ZMOD 3]) :
    padicValNat p (restrictedBinomGcd N 3) = plusOneFormula 3 p N :=
  plus_one_valuation (by decide : 0 < 3) hN hlt hp hpm

/-- For prime $p \equiv -1 \pmod 3$, $3 \mid N$, and $3 < N$, $v_p(G(N; 3)) = M_-(3, p, N)$. -/
theorem modulus_three_valuation_modEq_neg_one {N p : ℕ} (hp : p.Prime) (hN : 3 ∣ N) (hlt : 3 < N)
    (hpm : (p : ℤ) ≡ -1 [ZMOD 3]) :
    padicValNat p (restrictedBinomGcd N 3) = minusOneFormula 3 p N :=
  minus_one_valuation (by decide : 3 ≤ 3) hN hlt hp hpm

/-- Complete prime-by-prime valuation formula for modulus $3$: for prime $p$, $3 \mid N$, and
$3 < N$, $v_p(G(N; 3)) = \mathrm{modulusThreeFormula}(p, N)$. -/
theorem modulus_three_valuation {N p : ℕ} (hp : p.Prime) (hN : 3 ∣ N) (hlt : 3 < N) :
    padicValNat p (restrictedBinomGcd N 3) = modulusThreeFormula p N := by
  have hmod : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have hdvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have hp3 : 3 = p := (Nat.dvd_prime_two_le hp (by decide)).mp hdvd
    subst hp3
    rw [modulusThreeFormula_eq_three]
    exact modulus_three_valuation_eq_three hN hlt
  · have hpm : (p : ℤ) ≡ 1 [ZMOD 3] := by rw [Int.ModEq]; omega
    rw [modulusThreeFormula_of_modEq_one hpm]
    exact modulus_three_valuation_modEq_one hp hN hlt hpm
  · have hpm : (p : ℤ) ≡ -1 [ZMOD 3] := by rw [Int.ModEq]; omega
    rw [modulusThreeFormula_of_modEq_neg_one hpm]
    exact modulus_three_valuation_modEq_neg_one hp hN hlt hpm

/-! ### 2. Modulus 4 Valuation Formula -/

/-- The complete prime-by-prime $p$-adic valuation formula for $G(N; 4)$ when $4 \mid N$ and
$4 < N$. -/
def modulusFourFormula (p N : ℕ) : ℕ :=
  if p = 2 then plusOneFormula 1 2 (N / 4)
  else if (p : ℤ) ≡ 1 [ZMOD 4] then plusOneFormula 4 p N
  else minusOneFormula 4 p N

/-- Definitional unfolding of `modulusFourFormula`. -/
lemma modulusFourFormula_def (p N : ℕ) :
    modulusFourFormula p N =
      if p = 2 then plusOneFormula 1 2 (N / 4)
      else if (p : ℤ) ≡ 1 [ZMOD 4] then plusOneFormula 4 p N
      else minusOneFormula 4 p N := rfl

/-- Evaluation of `modulusFourFormula` at $p = 2$. -/
@[simp]
lemma modulusFourFormula_eq_two (N : ℕ) :
    modulusFourFormula 2 N = plusOneFormula 1 2 (N / 4) := by
  rw [modulusFourFormula_def, ite_eq_left rfl]

/-- Evaluation of `modulusFourFormula` when $p \equiv 1 \pmod 4$. -/
lemma modulusFourFormula_of_modEq_one {p N : ℕ} (hpm : (p : ℤ) ≡ 1 [ZMOD 4]) :
    modulusFourFormula p N = plusOneFormula 4 p N := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    rw [Int.ModEq] at hpm
    omega
  rw [modulusFourFormula_def, ite_eq_right hp2, ite_eq_left hpm]

/-- Evaluation of `modulusFourFormula` when $p \equiv -1 \pmod 4$. -/
lemma modulusFourFormula_of_modEq_neg_one {p N : ℕ} (hpm : (p : ℤ) ≡ -1 [ZMOD 4]) :
    modulusFourFormula p N = minusOneFormula 4 p N := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    rw [Int.ModEq] at hpm
    omega
  have hnot1 : ¬ ((p : ℤ) ≡ 1 [ZMOD 4]) := by
    intro h1
    rw [Int.ModEq] at h1 hpm
    omega
  rw [modulusFourFormula_def, ite_eq_right hp2, ite_eq_right hnot1]

/-- For $4 \mid N$ and $4 < N$, the $2$-adic valuation of $G(N; 4)$ reduces via scaling to
$M_+(1, 2, N / 4)$. -/
theorem modulus_four_valuation_eq_two {N : ℕ} (hN : 4 ∣ N) (hlt : 4 < N) :
    padicValNat 2 (restrictedBinomGcd N 4) = plusOneFormula 1 2 (N / 4) := by
  rcases hN with ⟨N', rfl⟩
  have hN'_gt : 1 < N' := by omega
  have hdiv : 4 * N' / 4 = N' := Nat.mul_div_right N' (by decide)
  have hscale := scaling_valuation Nat.prime_two 2 1 N'
  norm_num at hscale
  rw [hdiv, hscale]
  exact plus_one_valuation zero_lt_one (one_dvd N') hN'_gt Nat.prime_two
    (by decide : (2 : ℤ) ≡ 1 [ZMOD 1])

/-- For prime $p \equiv 1 \pmod 4$, $4 \mid N$, and $4 < N$, $v_p(G(N; 4)) = M_+(4, p, N)$. -/
theorem modulus_four_valuation_modEq_one {N p : ℕ} (hp : p.Prime) (hN : 4 ∣ N) (hlt : 4 < N)
    (hpm : (p : ℤ) ≡ 1 [ZMOD 4]) :
    padicValNat p (restrictedBinomGcd N 4) = plusOneFormula 4 p N :=
  plus_one_valuation (by decide : 0 < 4) hN hlt hp hpm

/-- For prime $p \equiv -1 \pmod 4$, $4 \mid N$, and $4 < N$, $v_p(G(N; 4)) = M_-(4, p, N)$. -/
theorem modulus_four_valuation_modEq_neg_one {N p : ℕ} (hp : p.Prime) (hN : 4 ∣ N) (hlt : 4 < N)
    (hpm : (p : ℤ) ≡ -1 [ZMOD 4]) :
    padicValNat p (restrictedBinomGcd N 4) = minusOneFormula 4 p N :=
  minus_one_valuation (by decide : 3 ≤ 4) hN hlt hp hpm

/-- Complete prime-by-prime valuation formula for modulus $4$: for prime $p$, $4 \mid N$, and
$4 < N$, $v_p(G(N; 4)) = \mathrm{modulusFourFormula}(p, N)$. -/
theorem modulus_four_valuation {N p : ℕ} (hp : p.Prime) (hN : 4 ∣ N) (hlt : 4 < N) :
    padicValNat p (restrictedBinomGcd N 4) = modulusFourFormula p N := by
  have hmod : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    have hp2 : 2 = p := (Nat.dvd_prime_two_le hp (by decide)).mp hdvd
    subst hp2
    rw [modulusFourFormula_eq_two]
    exact modulus_four_valuation_eq_two hN hlt
  · have hpm : (p : ℤ) ≡ 1 [ZMOD 4] := by rw [Int.ModEq]; omega
    rw [modulusFourFormula_of_modEq_one hpm]
    exact modulus_four_valuation_modEq_one hp hN hlt hpm
  · have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    have hp2 : 2 = p := (Nat.dvd_prime_two_le hp (by decide)).mp hdvd
    subst hp2
    rw [modulusFourFormula_eq_two]
    exact modulus_four_valuation_eq_two hN hlt
  · have hpm : (p : ℤ) ≡ -1 [ZMOD 4] := by rw [Int.ModEq]; omega
    rw [modulusFourFormula_of_modEq_neg_one hpm]
    exact modulus_four_valuation_modEq_neg_one hp hN hlt hpm

/-! ### 3. Modulus 6 Valuation Formula -/

/-- The complete prime-by-prime $p$-adic valuation formula for $G(N; 6)$ when $6 \mid N$ and
$6 < N$. -/
def modulusSixFormula (p N : ℕ) : ℕ :=
  if p = 2 then minusOneFormula 3 2 (N / 2)
  else if p = 3 then plusOneFormula 2 3 (N / 3)
  else if (p : ℤ) ≡ 1 [ZMOD 6] then plusOneFormula 6 p N
  else minusOneFormula 6 p N

/-- Definitional unfolding of `modulusSixFormula`. -/
lemma modulusSixFormula_def (p N : ℕ) :
    modulusSixFormula p N =
      if p = 2 then minusOneFormula 3 2 (N / 2)
      else if p = 3 then plusOneFormula 2 3 (N / 3)
      else if (p : ℤ) ≡ 1 [ZMOD 6] then plusOneFormula 6 p N
      else minusOneFormula 6 p N := rfl

/-- Evaluation of `modulusSixFormula` at $p = 2$. -/
@[simp]
lemma modulusSixFormula_eq_two (N : ℕ) :
    modulusSixFormula 2 N = minusOneFormula 3 2 (N / 2) := by
  rw [modulusSixFormula_def, ite_eq_left rfl]

/-- Evaluation of `modulusSixFormula` at $p = 3$. -/
@[simp]
lemma modulusSixFormula_eq_three (N : ℕ) :
    modulusSixFormula 3 N = plusOneFormula 2 3 (N / 3) := by
  rw [modulusSixFormula_def, ite_eq_right (by decide : (3 : ℕ) ≠ 2), ite_eq_left rfl]

/-- Evaluation of `modulusSixFormula` when $p \equiv 1 \pmod 6$. -/
lemma modulusSixFormula_of_modEq_one {p N : ℕ} (hpm : (p : ℤ) ≡ 1 [ZMOD 6]) :
    modulusSixFormula p N = plusOneFormula 6 p N := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    rw [Int.ModEq] at hpm
    omega
  have hp3 : p ≠ 3 := by
    rintro rfl
    rw [Int.ModEq] at hpm
    omega
  rw [modulusSixFormula_def, ite_eq_right hp2, ite_eq_right hp3, ite_eq_left hpm]

/-- Evaluation of `modulusSixFormula` when $p \equiv -1 \pmod 6$. -/
lemma modulusSixFormula_of_modEq_neg_one {p N : ℕ} (hpm : (p : ℤ) ≡ -1 [ZMOD 6]) :
    modulusSixFormula p N = minusOneFormula 6 p N := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    rw [Int.ModEq] at hpm
    omega
  have hp3 : p ≠ 3 := by
    rintro rfl
    rw [Int.ModEq] at hpm
    omega
  have hnot1 : ¬ ((p : ℤ) ≡ 1 [ZMOD 6]) := by
    intro h1
    rw [Int.ModEq] at h1 hpm
    omega
  rw [modulusSixFormula_def, ite_eq_right hp2, ite_eq_right hp3, ite_eq_right hnot1]

/-- For $6 \mid N$ and $6 < N$, the $2$-adic valuation of $G(N; 6)$ reduces via scaling to
$M_-(3, 2, N / 2)$. -/
theorem modulus_six_valuation_eq_two {N : ℕ} (hN : 6 ∣ N) (hlt : 6 < N) :
    padicValNat 2 (restrictedBinomGcd N 6) = minusOneFormula 3 2 (N / 2) := by
  rcases hN with ⟨N', rfl⟩
  have hdiv : 6 * N' / 2 = 3 * N' := by omega
  have hscale := scaling_valuation Nat.prime_two 1 3 (3 * N')
  rw [show 2 ^ 1 * (3 * N') = 6 * N' by ring, show 2 ^ 1 * 3 = 6 by ring] at hscale
  rw [hdiv, hscale]
  exact minus_one_valuation (by decide : 3 ≤ 3) (dvd_mul_right 3 N') (by omega : 3 < 3 * N')
    Nat.prime_two (by decide : (2 : ℤ) ≡ -1 [ZMOD 3])

/-- For $6 \mid N$ and $6 < N$, the $3$-adic valuation of $G(N; 6)$ reduces via scaling to
$M_+(2, 3, N / 3)$. -/
theorem modulus_six_valuation_eq_three {N : ℕ} (hN : 6 ∣ N) (hlt : 6 < N) :
    padicValNat 3 (restrictedBinomGcd N 6) = plusOneFormula 2 3 (N / 3) := by
  rcases hN with ⟨N', rfl⟩
  have hdiv : 6 * N' / 3 = 2 * N' := by omega
  have hscale := scaling_valuation Nat.prime_three 1 2 (2 * N')
  rw [show 3 ^ 1 * (2 * N') = 6 * N' by ring, show 3 ^ 1 * 2 = 6 by ring] at hscale
  rw [hdiv, hscale]
  exact plus_one_valuation (by decide : 0 < 2) (dvd_mul_right 2 N') (by omega : 2 < 2 * N')
    Nat.prime_three (by decide : (3 : ℤ) ≡ 1 [ZMOD 2])

/-- For prime $p \equiv 1 \pmod 6$, $6 \mid N$, and $6 < N$, $v_p(G(N; 6)) = M_+(6, p, N)$. -/
theorem modulus_six_valuation_modEq_one {N p : ℕ} (hp : p.Prime) (hN : 6 ∣ N) (hlt : 6 < N)
    (hpm : (p : ℤ) ≡ 1 [ZMOD 6]) :
    padicValNat p (restrictedBinomGcd N 6) = plusOneFormula 6 p N :=
  plus_one_valuation (by decide : 0 < 6) hN hlt hp hpm

/-- For prime $p \equiv -1 \pmod 6$, $6 \mid N$, and $6 < N$, $v_p(G(N; 6)) = M_-(6, p, N)$. -/
theorem modulus_six_valuation_modEq_neg_one {N p : ℕ} (hp : p.Prime) (hN : 6 ∣ N) (hlt : 6 < N)
    (hpm : (p : ℤ) ≡ -1 [ZMOD 6]) :
    padicValNat p (restrictedBinomGcd N 6) = minusOneFormula 6 p N :=
  minus_one_valuation (by decide : 3 ≤ 6) hN hlt hp hpm

/-- Complete prime-by-prime valuation formula for modulus $6$: for prime $p$, $6 \mid N$, and
$6 < N$, $v_p(G(N; 6)) = \mathrm{modulusSixFormula}(p, N)$. -/
theorem modulus_six_valuation {N p : ℕ} (hp : p.Prime) (hN : 6 ∣ N) (hlt : 6 < N) :
    padicValNat p (restrictedBinomGcd N 6) = modulusSixFormula p N := by
  have hmod : p % 6 = 0 ∨ p % 6 = 1 ∨ p % 6 = 2 ∨ p % 6 = 3 ∨ p % 6 = 4 ∨ p % 6 = 5 := by
    omega
  rcases hmod with h0 | h1 | h2 | h3 | h4 | h5
  · have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    have hp2 : 2 = p := (Nat.dvd_prime_two_le hp (by decide)).mp hdvd
    subst hp2
    rw [modulusSixFormula_eq_two]
    exact modulus_six_valuation_eq_two hN hlt
  · have hpm : (p : ℤ) ≡ 1 [ZMOD 6] := by rw [Int.ModEq]; omega
    rw [modulusSixFormula_of_modEq_one hpm]
    exact modulus_six_valuation_modEq_one hp hN hlt hpm
  · have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    have hp2 : 2 = p := (Nat.dvd_prime_two_le hp (by decide)).mp hdvd
    subst hp2
    rw [modulusSixFormula_eq_two]
    exact modulus_six_valuation_eq_two hN hlt
  · have hdvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    have hp3 : 3 = p := (Nat.dvd_prime_two_le hp (by decide)).mp hdvd
    subst hp3
    rw [modulusSixFormula_eq_three]
    exact modulus_six_valuation_eq_three hN hlt
  · have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    have hp2 : 2 = p := (Nat.dvd_prime_two_le hp (by decide)).mp hdvd
    subst hp2
    rw [modulusSixFormula_eq_two]
    exact modulus_six_valuation_eq_two hN hlt
  · have hpm : (p : ℤ) ≡ -1 [ZMOD 6] := by rw [Int.ModEq]; omega
    rw [modulusSixFormula_of_modEq_neg_one hpm]
    exact modulus_six_valuation_modEq_neg_one hp hN hlt hpm

/-! ### 4. Benchmark Evaluations and Non-Vacuity Witnesses -/

private lemma evenDigitSum_add_mul {p d M : ℕ} (hp : 2 ≤ p) (hd : d < p) :
    evenDigitSum p (d + p * M) = d + oddDigitSum p M := by
  rcases Nat.eq_zero_or_pos (d + p * M) with h0 | hpos
  · have hd0 : d = 0 := by omega
    have hpm0 : p * M = 0 := by omega
    have hM0 : M = 0 := (mul_eq_zero.mp hpm0).resolve_left (by omega)
    subst hd0 hM0
    simp
  · rw [evenDigitSum_div_rec hp hpos, add_comm d (p * M), Nat.mul_add_mod,
      Nat.mod_eq_of_lt hd, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hd, add_zero]

private lemma oddDigitSum_add_mul {p d M : ℕ} (hp : 2 ≤ p) (hd : d < p) :
    oddDigitSum p (d + p * M) = evenDigitSum p M := by
  rcases Nat.eq_zero_or_pos (d + p * M) with h0 | hpos
  · have hd0 : d = 0 := by omega
    have hpm0 : p * M = 0 := by omega
    have hM0 : M = 0 := (mul_eq_zero.mp hpm0).resolve_left (by omega)
    subst hd0 hM0
    simp
  · rw [oddDigitSum_div_rec hp hpos, add_comm d (p * M), Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt hd, add_zero]

private lemma digitSums_two_6 : (evenDigitSum 2 6, oddDigitSum 2 6) = (1, 1) := by
  rw [show (6 : ℕ) = 0 + 2 * (1 + 2 * (1 + 2 * 0)) by norm_num,
    evenDigitSum_add_mul (by decide) (by decide), oddDigitSum_add_mul (by decide) (by decide),
    oddDigitSum_add_mul (by decide) (by decide), evenDigitSum_add_mul (by decide) (by decide),
    evenDigitSum_add_mul (by decide) (by decide), oddDigitSum_add_mul (by decide) (by decide),
    evenDigitSum_zero, oddDigitSum_zero]

private lemma digitSums_five_6 : (evenDigitSum 5 6, oddDigitSum 5 6) = (1, 1) := by
  rw [show (6 : ℕ) = 1 + 5 * (1 + 5 * 0) by norm_num,
    evenDigitSum_add_mul (by decide) (by decide), oddDigitSum_add_mul (by decide) (by decide),
    oddDigitSum_add_mul (by decide) (by decide), evenDigitSum_add_mul (by decide) (by decide),
    evenDigitSum_zero, oddDigitSum_zero]

private lemma digitSums_two_21 : (evenDigitSum 2 21, oddDigitSum 2 21) = (3, 0) := by
  rw [show (21 : ℕ) = 1 + 2 * (0 + 2 * (1 + 2 * (0 + 2 * (1 + 2 * 0)))) by norm_num,
    evenDigitSum_add_mul (by decide) (by decide), oddDigitSum_add_mul (by decide) (by decide),
    oddDigitSum_add_mul (by decide) (by decide), evenDigitSum_add_mul (by decide) (by decide),
    evenDigitSum_add_mul (by decide) (by decide), oddDigitSum_add_mul (by decide) (by decide),
    oddDigitSum_add_mul (by decide) (by decide), evenDigitSum_add_mul (by decide) (by decide),
    evenDigitSum_add_mul (by decide) (by decide), oddDigitSum_add_mul (by decide) (by decide),
    evenDigitSum_zero, oddDigitSum_zero]

private lemma digitSums_two_42 : (evenDigitSum 2 42, oddDigitSum 2 42) = (0, 3) := by
  rw [show (42 : ℕ) = 0 + 2 * 21 by norm_num,
    evenDigitSum_add_mul (by decide) (by decide), oddDigitSum_add_mul (by decide) (by decide),
    (Prod.mk.inj digitSums_two_21).1, (Prod.mk.inj digitSums_two_21).2]

private lemma digitSums_five_15 : (evenDigitSum 5 15, oddDigitSum 5 15) = (0, 3) := by
  rw [show (15 : ℕ) = 0 + 5 * (3 + 5 * 0) by norm_num,
    evenDigitSum_add_mul (by decide) (by decide), oddDigitSum_add_mul (by decide) (by decide),
    oddDigitSum_add_mul (by decide) (by decide), evenDigitSum_add_mul (by decide) (by decide),
    evenDigitSum_zero, oddDigitSum_zero]

private lemma digitSums_five_75 : (evenDigitSum 5 75, oddDigitSum 5 75) = (3, 0) := by
  rw [show (75 : ℕ) = 0 + 5 * 15 by norm_num,
    evenDigitSum_add_mul (by decide) (by decide), oddDigitSum_add_mul (by decide) (by decide),
    (Prod.mk.inj digitSums_five_15).1, (Prod.mk.inj digitSums_five_15).2]

private lemma digitSums_two_15 : (evenDigitSum 2 15, oddDigitSum 2 15) = (2, 2) := by
  rw [show (15 : ℕ) = 1 + 2 * (1 + 2 * (1 + 2 * (1 + 2 * 0))) by norm_num,
    evenDigitSum_add_mul (by decide) (by decide), oddDigitSum_add_mul (by decide) (by decide),
    oddDigitSum_add_mul (by decide) (by decide), evenDigitSum_add_mul (by decide) (by decide),
    evenDigitSum_add_mul (by decide) (by decide), oddDigitSum_add_mul (by decide) (by decide),
    oddDigitSum_add_mul (by decide) (by decide), evenDigitSum_add_mul (by decide) (by decide),
    evenDigitSum_zero, oddDigitSum_zero]

private lemma digitSums_three_12 : (evenDigitSum 3 12, oddDigitSum 3 12) = (1, 1) := by
  rw [show (12 : ℕ) = 0 + 3 * (1 + 3 * (1 + 3 * 0)) by norm_num,
    evenDigitSum_add_mul (by decide) (by decide), oddDigitSum_add_mul (by decide) (by decide),
    oddDigitSum_add_mul (by decide) (by decide), evenDigitSum_add_mul (by decide) (by decide),
    evenDigitSum_add_mul (by decide) (by decide), oddDigitSum_add_mul (by decide) (by decide),
    evenDigitSum_zero, oddDigitSum_zero]

private lemma digitSums_three_20 : (evenDigitSum 3 20, oddDigitSum 3 20) = (4, 0) := by
  rw [show (20 : ℕ) = 2 + 3 * (0 + 3 * (2 + 3 * 0)) by norm_num,
    evenDigitSum_add_mul (by decide) (by decide), oddDigitSum_add_mul (by decide) (by decide),
    oddDigitSum_add_mul (by decide) (by decide), evenDigitSum_add_mul (by decide) (by decide),
    evenDigitSum_add_mul (by decide) (by decide), oddDigitSum_add_mul (by decide) (by decide),
    evenDigitSum_zero, oddDigitSum_zero]

private lemma digitSums_three_8 : (evenDigitSum 3 8, oddDigitSum 3 8) = (2, 2) := by
  rw [show (8 : ℕ) = 2 + 3 * (2 + 3 * 0) by norm_num,
    evenDigitSum_add_mul (by decide) (by decide), oddDigitSum_add_mul (by decide) (by decide),
    oddDigitSum_add_mul (by decide) (by decide), evenDigitSum_add_mul (by decide) (by decide),
    evenDigitSum_zero, oddDigitSum_zero]

private lemma digitSums_five_30 : (evenDigitSum 5 30, oddDigitSum 5 30) = (1, 1) := by
  rw [show (30 : ℕ) = 0 + 5 * (1 + 5 * (1 + 5 * 0)) by norm_num,
    evenDigitSum_add_mul (by decide) (by decide), oddDigitSum_add_mul (by decide) (by decide),
    oddDigitSum_add_mul (by decide) (by decide), evenDigitSum_add_mul (by decide) (by decide),
    evenDigitSum_add_mul (by decide) (by decide), oddDigitSum_add_mul (by decide) (by decide),
    evenDigitSum_zero, oddDigitSum_zero]

private lemma digitSums_eleven_12 : (evenDigitSum 11 12, oddDigitSum 11 12) = (1, 1) := by
  rw [show (12 : ℕ) = 1 + 11 * (1 + 11 * 0) by norm_num,
    evenDigitSum_add_mul (by decide) (by decide), oddDigitSum_add_mul (by decide) (by decide),
    oddDigitSum_add_mul (by decide) (by decide), evenDigitSum_add_mul (by decide) (by decide),
    evenDigitSum_zero, oddDigitSum_zero]

private lemma digitSums_five_12 : (evenDigitSum 5 12, oddDigitSum 5 12) = (2, 2) := by
  rw [show (12 : ℕ) = 2 + 5 * (2 + 5 * 0) by norm_num,
    evenDigitSum_add_mul (by decide) (by decide), oddDigitSum_add_mul (by decide) (by decide),
    oddDigitSum_add_mul (by decide) (by decide), evenDigitSum_add_mul (by decide) (by decide),
    evenDigitSum_zero, oddDigitSum_zero]

/-- Verification of McTague's exceptional example: $v_2(G(6; 3)) = 2$, witnessing the mixed
$(A, B) = (1, 1)$ branch with $p = m - 1$. -/
theorem mctague_exception_valuation : padicValNat 2 (restrictedBinomGcd 6 3) = 2 := by
  rw [minus_one_valuation (by decide : 3 ≤ 3) (by decide : 3 ∣ 6) (by decide : 3 < 6)
      Nat.prime_two (by decide : (2 : ℤ) ≡ -1 [ZMOD 3])]
  exact minusOneFormula_of_one_one_sub_one digitSums_two_6 rfl

/-- Direct finite evaluation cross-check for McTague's example: $G(6; 3) = 20$. -/
theorem mctague_exception_gcd : restrictedBinomGcd 6 3 = 20 := by
  rw [restrictedBinomGcd_def]
  decide

/-- Witness for the mixed $(A, B) = (1, 1)$ branch of `minus_one_valuation` with $m < p$:
$v_5(G(6; 3)) = 1$. -/
theorem minus_one_mixed_lt_witness : padicValNat 5 (restrictedBinomGcd 6 3) = 1 := by
  rw [minus_one_valuation (by decide : 3 ≤ 3) (by decide : 3 ∣ 6) (by decide : 3 < 6)
      Nat.prime_five (by decide : (5 : ℤ) ≡ -1 [ZMOD 3])]
  exact minusOneFormula_of_one_one_lt digitSums_five_6 (by decide)

/-- Witness for the one-parity $(A, B) = (m, 0)$ branch of `minus_one_valuation` with
$p = m - 1$: $v_2(G(21; 3)) = 1$. -/
theorem minus_one_even_parity_sub_one_witness : padicValNat 2 (restrictedBinomGcd 21 3) = 1 := by
  rw [minus_one_valuation (by decide : 3 ≤ 3) (by decide : 3 ∣ 21) (by decide : 3 < 21)
      Nat.prime_two (by decide : (2 : ℤ) ≡ -1 [ZMOD 3])]
  exact minusOneFormula_of_one_parity (Or.inl digitSums_two_21)

/-- Witness for the one-parity $(A, B) = (0, m)$ branch of `minus_one_valuation` with
$p = m - 1$: $v_2(G(42; 3)) = 1$. -/
theorem minus_one_odd_parity_sub_one_witness : padicValNat 2 (restrictedBinomGcd 42 3) = 1 := by
  rw [minus_one_valuation (by decide : 3 ≤ 3) (by decide : 3 ∣ 42) (by decide : 3 < 42)
      Nat.prime_two (by decide : (2 : ℤ) ≡ -1 [ZMOD 3])]
  exact minusOneFormula_of_one_parity (Or.inr digitSums_two_42)

/-- Witness for the one-parity $(A, B) = (0, m)$ branch of `minus_one_valuation` with $m < p$:
$v_5(G(15; 3)) = 1$. -/
theorem minus_one_odd_parity_lt_witness : padicValNat 5 (restrictedBinomGcd 15 3) = 1 := by
  rw [minus_one_valuation (by decide : 3 ≤ 3) (by decide : 3 ∣ 15) (by decide : 3 < 15)
      Nat.prime_five (by decide : (5 : ℤ) ≡ -1 [ZMOD 3])]
  exact minusOneFormula_of_one_parity (Or.inr digitSums_five_15)

/-- Witness for the one-parity $(A, B) = (m, 0)$ branch of `minus_one_valuation` with $m < p$:
$v_5(G(75; 3)) = 1$. -/
theorem minus_one_even_parity_lt_witness : padicValNat 5 (restrictedBinomGcd 75 3) = 1 := by
  rw [minus_one_valuation (by decide : 3 ≤ 3) (by decide : 3 ∣ 75) (by decide : 3 < 75)
      Nat.prime_five (by decide : (5 : ℤ) ≡ -1 [ZMOD 3])]
  exact minusOneFormula_of_one_parity (Or.inl digitSums_five_75)

/-- Witness for the valuation-$0$ "otherwise" branch of `minus_one_valuation`:
$v_2(G(15; 3)) = 0$. -/
theorem minus_one_otherwise_witness : padicValNat 2 (restrictedBinomGcd 15 3) = 0 := by
  rw [minus_one_valuation (by decide : 3 ≤ 3) (by decide : 3 ∣ 15) (by decide : 3 < 15)
      Nat.prime_two (by decide : (2 : ℤ) ≡ -1 [ZMOD 3])]
  refine minusOneFormula_of_ne ?_ ?_ ?_ <;> rw [digitSums_two_15] <;> decide

/-- Witness for `modulus_three_valuation` in the scaled $p = 3$ branch with valuation $1$:
$v_3(G(9; 3)) = 1$. -/
theorem modulus_three_scaled_one_witness : padicValNat 3 (restrictedBinomGcd 9 3) = 1 := by
  rw [modulus_three_valuation Nat.prime_three (by decide : 3 ∣ 9) (by decide : 3 < 9),
    modulusThreeFormula_eq_three]
  exact plusOneFormula_of_eq (by decide : (Nat.digits 3 (9 / 3)).sum = 1)

/-- Witness for `modulus_three_valuation` in the scaled $p = 3$ branch with valuation $0$:
$v_3(G(12; 3)) = 0$. -/
theorem modulus_three_scaled_zero_witness : padicValNat 3 (restrictedBinomGcd 12 3) = 0 := by
  rw [modulus_three_valuation Nat.prime_three (by decide : 3 ∣ 12) (by decide : 3 < 12),
    modulusThreeFormula_eq_three]
  exact plusOneFormula_of_ne (by decide : (Nat.digits 3 (12 / 3)).sum ≠ 1)

/-- Witness for `modulus_three_valuation` in the $p \equiv 1 \pmod 3$ branch with valuation $1$:
$v_7(G(21; 3)) = 1$. -/
theorem modulus_three_plus_one_one_witness : padicValNat 7 (restrictedBinomGcd 21 3) = 1 := by
  rw [modulus_three_valuation Nat.prime_seven (by decide : 3 ∣ 21) (by decide : 3 < 21),
    modulusThreeFormula_of_modEq_one (by decide : (7 : ℤ) ≡ 1 [ZMOD 3])]
  exact plusOneFormula_of_eq (by decide : (Nat.digits 7 21).sum = 3)

/-- Witness for `modulus_three_valuation` in the $p \equiv 1 \pmod 3$ branch with valuation $0$:
$v_7(G(12; 3)) = 0$. -/
theorem modulus_three_plus_one_zero_witness : padicValNat 7 (restrictedBinomGcd 12 3) = 0 := by
  rw [modulus_three_valuation Nat.prime_seven (by decide : 3 ∣ 12) (by decide : 3 < 12),
    modulusThreeFormula_of_modEq_one (by decide : (7 : ℤ) ≡ 1 [ZMOD 3])]
  exact plusOneFormula_of_ne (by decide : (Nat.digits 7 12).sum ≠ 3)

/-- Witness for `modulus_three_valuation` in the $p \equiv -1 \pmod 3$ branch:
$v_2(G(6; 3)) = 2$. -/
theorem modulus_three_minus_one_witness : padicValNat 2 (restrictedBinomGcd 6 3) = 2 := by
  rw [modulus_three_valuation Nat.prime_two (by decide : 3 ∣ 6) (by decide : 3 < 6),
    modulusThreeFormula_of_modEq_neg_one (by decide : (2 : ℤ) ≡ -1 [ZMOD 3])]
  exact minusOneFormula_of_one_one_sub_one digitSums_two_6 rfl

/-- Witness for `modulus_four_valuation` in the scaled $p = 2$ branch with valuation $1$:
$v_2(G(8; 4)) = 1$. -/
theorem modulus_four_scaled_one_witness : padicValNat 2 (restrictedBinomGcd 8 4) = 1 := by
  rw [modulus_four_valuation Nat.prime_two (by decide : 4 ∣ 8) (by decide : 4 < 8),
    modulusFourFormula_eq_two]
  exact plusOneFormula_of_eq (by decide : (Nat.digits 2 (8 / 4)).sum = 1)

/-- Witness for `modulus_four_valuation` in the scaled $p = 2$ branch with valuation $0$:
$v_2(G(12; 4)) = 0$. -/
theorem modulus_four_scaled_zero_witness : padicValNat 2 (restrictedBinomGcd 12 4) = 0 := by
  rw [modulus_four_valuation Nat.prime_two (by decide : 4 ∣ 12) (by decide : 4 < 12),
    modulusFourFormula_eq_two]
  exact plusOneFormula_of_ne (by decide : (Nat.digits 2 (12 / 4)).sum ≠ 1)

/-- Witness for `modulus_four_valuation` in the $p \equiv 1 \pmod 4$ branch with valuation $1$:
$v_5(G(20; 4)) = 1$. -/
theorem modulus_four_plus_one_one_witness : padicValNat 5 (restrictedBinomGcd 20 4) = 1 := by
  rw [modulus_four_valuation Nat.prime_five (by decide : 4 ∣ 20) (by decide : 4 < 20),
    modulusFourFormula_of_modEq_one (by decide : (5 : ℤ) ≡ 1 [ZMOD 4])]
  exact plusOneFormula_of_eq (by decide : (Nat.digits 5 20).sum = 4)

/-- Witness for `modulus_four_valuation` in the $p \equiv 1 \pmod 4$ branch with valuation $0$:
$v_5(G(24; 4)) = 0$. -/
theorem modulus_four_plus_one_zero_witness : padicValNat 5 (restrictedBinomGcd 24 4) = 0 := by
  rw [modulus_four_valuation Nat.prime_five (by decide : 4 ∣ 24) (by decide : 4 < 24),
    modulusFourFormula_of_modEq_one (by decide : (5 : ℤ) ≡ 1 [ZMOD 4])]
  exact plusOneFormula_of_ne (by decide : (Nat.digits 5 24).sum ≠ 4)

/-- Witness for `modulus_four_valuation` in the $p \equiv -1 \pmod 4$ exceptional mixed branch:
$v_3(G(12; 4)) = 2$. -/
theorem modulus_four_minus_one_two_witness : padicValNat 3 (restrictedBinomGcd 12 4) = 2 := by
  rw [modulus_four_valuation Nat.prime_three (by decide : 4 ∣ 12) (by decide : 4 < 12),
    modulusFourFormula_of_modEq_neg_one (by decide : (3 : ℤ) ≡ -1 [ZMOD 4])]
  exact minusOneFormula_of_one_one_sub_one digitSums_three_12 rfl

/-- Witness for `modulus_four_valuation` in the $p \equiv -1 \pmod 4$ one-parity branch:
$v_3(G(20; 4)) = 1$. -/
theorem modulus_four_minus_one_one_witness : padicValNat 3 (restrictedBinomGcd 20 4) = 1 := by
  rw [modulus_four_valuation Nat.prime_three (by decide : 4 ∣ 20) (by decide : 4 < 20),
    modulusFourFormula_of_modEq_neg_one (by decide : (3 : ℤ) ≡ -1 [ZMOD 4])]
  exact minusOneFormula_of_one_parity (Or.inl digitSums_three_20)

/-- Witness for `modulus_four_valuation` in the $p \equiv -1 \pmod 4$ valuation-$0$ branch:
$v_3(G(8; 4)) = 0$. -/
theorem modulus_four_minus_one_zero_witness : padicValNat 3 (restrictedBinomGcd 8 4) = 0 := by
  rw [modulus_four_valuation Nat.prime_three (by decide : 4 ∣ 8) (by decide : 4 < 8),
    modulusFourFormula_of_modEq_neg_one (by decide : (3 : ℤ) ≡ -1 [ZMOD 4])]
  refine minusOneFormula_of_ne ?_ ?_ ?_ <;> rw [digitSums_three_8] <;> decide

/-- Witness for `modulus_six_valuation` in the scaled $p = 2$ branch with valuation $2$:
$v_2(G(12; 6)) = 2$. -/
theorem modulus_six_two_scaled_two_witness : padicValNat 2 (restrictedBinomGcd 12 6) = 2 := by
  rw [modulus_six_valuation Nat.prime_two (by decide : 6 ∣ 12) (by decide : 6 < 12),
    modulusSixFormula_eq_two]
  exact minusOneFormula_of_one_one_sub_one digitSums_two_6 rfl

/-- Witness for `modulus_six_valuation` in the scaled $p = 2$ branch with valuation $1$:
$v_2(G(42; 6)) = 1$. -/
theorem modulus_six_two_scaled_one_witness : padicValNat 2 (restrictedBinomGcd 42 6) = 1 := by
  rw [modulus_six_valuation Nat.prime_two (by decide : 6 ∣ 42) (by decide : 6 < 42),
    modulusSixFormula_eq_two]
  exact minusOneFormula_of_one_parity (Or.inl digitSums_two_21)

/-- Witness for `modulus_six_valuation` in the scaled $p = 2$ branch with valuation $0$:
$v_2(G(30; 6)) = 0$. -/
theorem modulus_six_two_scaled_zero_witness : padicValNat 2 (restrictedBinomGcd 30 6) = 0 := by
  rw [modulus_six_valuation Nat.prime_two (by decide : 6 ∣ 30) (by decide : 6 < 30),
    modulusSixFormula_eq_two]
  refine minusOneFormula_of_ne ?_ ?_ ?_ <;> rw [show 30 / 2 = 15 by norm_num, digitSums_two_15] <;>
    decide

/-- Witness for `modulus_six_valuation` in the scaled $p = 3$ branch with valuation $1$:
$v_3(G(18; 6)) = 1$. -/
theorem modulus_six_three_scaled_one_witness : padicValNat 3 (restrictedBinomGcd 18 6) = 1 := by
  rw [modulus_six_valuation Nat.prime_three (by decide : 6 ∣ 18) (by decide : 6 < 18),
    modulusSixFormula_eq_three]
  exact plusOneFormula_of_eq (by decide : (Nat.digits 3 (18 / 3)).sum = 2)

/-- Witness for `modulus_six_valuation` in the scaled $p = 3$ branch with valuation $0$:
$v_3(G(24; 6)) = 0$. -/
theorem modulus_six_three_scaled_zero_witness : padicValNat 3 (restrictedBinomGcd 24 6) = 0 := by
  rw [modulus_six_valuation Nat.prime_three (by decide : 6 ∣ 24) (by decide : 6 < 24),
    modulusSixFormula_eq_three]
  exact plusOneFormula_of_ne (by decide : (Nat.digits 3 (24 / 3)).sum ≠ 2)

/-- Witness for `modulus_six_valuation` in the $p \equiv 1 \pmod 6$ branch with valuation $1$:
$v_7(G(42; 6)) = 1$. -/
theorem modulus_six_plus_one_one_witness : padicValNat 7 (restrictedBinomGcd 42 6) = 1 := by
  rw [modulus_six_valuation Nat.prime_seven (by decide : 6 ∣ 42) (by decide : 6 < 42),
    modulusSixFormula_of_modEq_one (by decide : (7 : ℤ) ≡ 1 [ZMOD 6])]
  exact plusOneFormula_of_eq (by decide : (Nat.digits 7 42).sum = 6)

/-- Witness for `modulus_six_valuation` in the $p \equiv 1 \pmod 6$ branch with valuation $0$:
$v_7(G(48; 6)) = 0$. -/
theorem modulus_six_plus_one_zero_witness : padicValNat 7 (restrictedBinomGcd 48 6) = 0 := by
  rw [modulus_six_valuation Nat.prime_seven (by decide : 6 ∣ 48) (by decide : 6 < 48),
    modulusSixFormula_of_modEq_one (by decide : (7 : ℤ) ≡ 1 [ZMOD 6])]
  exact plusOneFormula_of_ne (by decide : (Nat.digits 7 48).sum ≠ 6)

/-- Witness for `modulus_six_valuation` in the $p \equiv -1 \pmod 6$ exceptional mixed branch:
$v_5(G(30; 6)) = 2$. -/
theorem modulus_six_minus_one_two_witness : padicValNat 5 (restrictedBinomGcd 30 6) = 2 := by
  rw [modulus_six_valuation Nat.prime_five (by decide : 6 ∣ 30) (by decide : 6 < 30),
    modulusSixFormula_of_modEq_neg_one (by decide : (5 : ℤ) ≡ -1 [ZMOD 6])]
  exact minusOneFormula_of_one_one_sub_one digitSums_five_30 rfl

/-- Witness for `modulus_six_valuation` in the $p \equiv -1 \pmod 6$ mixed $m < p$ branch:
$v_{11}(G(12; 6)) = 1$. -/
theorem modulus_six_minus_one_one_witness : padicValNat 11 (restrictedBinomGcd 12 6) = 1 := by
  rw [modulus_six_valuation Nat.prime_eleven (by decide : 6 ∣ 12) (by decide : 6 < 12),
    modulusSixFormula_of_modEq_neg_one (by decide : (11 : ℤ) ≡ -1 [ZMOD 6])]
  exact minusOneFormula_of_one_one_lt digitSums_eleven_12 (by decide)

/-- Witness for `modulus_six_valuation` in the $p \equiv -1 \pmod 6$ valuation-$0$ branch:
$v_5(G(12; 6)) = 0$. -/
theorem modulus_six_minus_one_zero_witness : padicValNat 5 (restrictedBinomGcd 12 6) = 0 := by
  rw [modulus_six_valuation Nat.prime_five (by decide : 6 ∣ 12) (by decide : 6 < 12),
    modulusSixFormula_of_modEq_neg_one (by decide : (5 : ℤ) ≡ -1 [ZMOD 6])]
  refine minusOneFormula_of_ne ?_ ?_ ?_ <;> rw [digitSums_five_12] <;> decide

end Papers.arxiv_2609_37754
