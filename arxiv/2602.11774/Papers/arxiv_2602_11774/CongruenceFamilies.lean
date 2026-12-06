module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyle Bradford, "A solution to the Straus
   Erdős Conjecture", arXiv:2602.11774 (v1), https://arxiv.org/abs/2602.11774v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.ErdosStraus.Basic
public import Mathlib.Data.Int.ModEq

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Type I and Type II Congruence Families (`arXiv:2602.11774v1`)

Formalization of Bradford's Type I and Type II congruence families for the Erdős–Straus equation
$$\frac{4}{p} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z}, \qquad 1 \le x \le y \le z,$$
together with the underlying modulus `Papers.arxiv_2602_11774.bradfordModulus`, its divisibility
and coprimality properties, the congruence parametrization via `-(4k + 3)` and its negative modular
inverse modulo `bradfordModulus k l`, and the obstruction showing that the residue `1` is not
covered by either congruence family.

## Main declarations

- `Papers.arxiv_2602_11774.bradfordModulus`, `Papers.arxiv_2602_11774.bradfordModulus_def`:
  Bradford's modulus `(16 * l * (4 * k + 3) - 4 * l ^ 2) / (Nat.gcd l 4) ^ 2`.
- `Papers.arxiv_2602_11774.bradfordModulus_mul_gcd_sq`,
  `Papers.arxiv_2602_11774.bradfordModulus_pos`,
  `Papers.arxiv_2602_11774.sixteen_mul_add_eight_le_bradfordModulus`,
  `Papers.arxiv_2602_11774.four_mul_add_three_lt_bradfordModulus`: exact cleared-denominator
  relation, positivity, and sharp lower bound `16 * k + 8 ≤ bradfordModulus k l`.
- `Papers.arxiv_2602_11774.four_dvd_bradfordModulus`,
  `Papers.arxiv_2602_11774.dvd_bradfordModulus`,
  `Papers.arxiv_2602_11774.four_mul_sub_dvd_bradfordModulus`: unconditional divisibility of
  `bradfordModulus k l` by `4`, `l`, and `4 * (4 * k + 3) - l`.
- `Papers.arxiv_2602_11774.coprime_four_mul_add_three_bradfordModulus`,
  `Papers.arxiv_2602_11774.exists_pos_mul_modEq_neg_one`: coprimality of `4 * k + 3` with
  `bradfordModulus k l` and existence of a positive negative inverse `n` modulo
  `bradfordModulus k l`.
- `Papers.arxiv_2602_11774.lemma_one_divisibility`,
  `Papers.arxiv_2602_11774.lemma_one_rat_eq`,
  `Papers.arxiv_2602_11774.lemma_one_solution`,
  `Papers.arxiv_2602_11774.lemma_one_isTypeI`,
  `Papers.arxiv_2602_11774.lemma_one_mod_four_eq_one`,
  `Papers.arxiv_2602_11774.exists_isTypeI_of_mul_modEq_neg_one`:
  Type I congruence family for primes `p ≡ n [MOD bradfordModulus k l]` with
  `(4 * k + 3) * n ≡ -1 [ZMOD bradfordModulus k l]`.
- `Papers.arxiv_2602_11774.lemma_two_divisibility`,
  `Papers.arxiv_2602_11774.lemma_two_rat_eq`,
  `Papers.arxiv_2602_11774.lemma_two_solution`,
  `Papers.arxiv_2602_11774.lemma_two_isTypeII`,
  `Papers.arxiv_2602_11774.lemma_two_mod_four_eq_one`,
  `Papers.arxiv_2602_11774.exists_isTypeII_of_modEq_neg`:
  Type II congruence family for primes `p ≡ -(4 * k + 3) [ZMOD bradfordModulus k l]`.
- `Papers.arxiv_2602_11774.one_not_covered_by_bradford`: the residue `1` misses both the Type I
  and Type II Bradford congruence classes for every `k` and `1 ≤ l ≤ 2 * (4 * k + 3)`.

## Source correspondence

- `Perhaps.tex` (`arXiv:2602.11774v1`):
  - Lines 103–107 (Lemma 1 and left-to-right ordering remark):
    `Papers.arxiv_2602_11774.bradfordModulus`,
    `Papers.arxiv_2602_11774.lemma_one_divisibility`,
    `Papers.arxiv_2602_11774.lemma_one_rat_eq`,
    `Papers.arxiv_2602_11774.lemma_one_solution`,
    `Papers.arxiv_2602_11774.lemma_one_isTypeI`.
  - Lines 117–122 (Lemma 2 and covering-system congruence description via `-(4k + 3)` and the
    negative modular inverse of `4k + 3`):
    `Papers.arxiv_2602_11774.coprime_four_mul_add_three_bradfordModulus`,
    `Papers.arxiv_2602_11774.exists_pos_mul_modEq_neg_one`,
    `Papers.arxiv_2602_11774.lemma_two_divisibility`,
    `Papers.arxiv_2602_11774.lemma_two_rat_eq`,
    `Papers.arxiv_2602_11774.lemma_two_solution`,
    `Papers.arxiv_2602_11774.lemma_two_isTypeII`,
    `Papers.arxiv_2602_11774.lemma_one_mod_four_eq_one`,
    `Papers.arxiv_2602_11774.lemma_two_mod_four_eq_one`,
    `Papers.arxiv_2602_11774.exists_isTypeI_of_mul_modEq_neg_one`,
    `Papers.arxiv_2602_11774.exists_isTypeII_of_modEq_neg`,
    `Papers.arxiv_2602_11774.one_not_covered_by_bradford`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_11774

open Nat PaperLib

/-! ### 1. Bradford's Congruence Modulus and Arithmetic Properties -/

/-- Bradford's congruence modulus `(16 * l * (4 * k + 3) - 4 * l ^ 2) / (Nat.gcd l 4) ^ 2`
associated with parameters `k, l : ℕ`. -/
@[nolint defsWithUnderscore]
def bradfordModulus (k l : ℕ) : ℕ :=
  (16 * l * (4 * k + 3) - 4 * l ^ 2) / (Nat.gcd l 4) ^ 2

/-- Definitional evaluation lemma for `Papers.arxiv_2602_11774.bradfordModulus`. -/
theorem bradfordModulus_def (k l : ℕ) :
    bradfordModulus k l = (16 * l * (4 * k + 3) - 4 * l ^ 2) / (Nat.gcd l 4) ^ 2 := by
  rfl

private lemma four_mul_sq_le_sixteen_mul_of_le_four_mul {k l : ℕ}
    (hl4 : l ≤ 4 * (4 * k + 3)) : 4 * l ^ 2 ≤ 16 * l * (4 * k + 3) := by
  have h1 : 4 * l ^ 2 = (4 * l) * l := by ring
  have h2 : 16 * l * (4 * k + 3) = (4 * l) * (4 * (4 * k + 3)) := by ring
  rw [h1, h2]
  exact Nat.mul_le_mul_left (4 * l) hl4

private lemma bradfordModulus_mul_gcd_sq_uncond (k l : ℕ) :
    bradfordModulus k l * (Nat.gcd l 4) ^ 2 = 16 * l * (4 * k + 3) - 4 * l ^ 2 := by
  have hd_dvd_l : Nat.gcd l 4 ∣ l := Nat.gcd_dvd_left l 4
  have hd_dvd_4 : Nat.gcd l 4 ∣ 4 := Nat.gcd_dvd_right l 4
  have hd2_dvd_16 : (Nat.gcd l 4) ^ 2 ∣ 16 := by
    simpa only [show (4 : ℕ) ^ 2 = 16 by norm_num] using pow_dvd_pow_of_dvd hd_dvd_4 2
  have hd2_dvd_num : (Nat.gcd l 4) ^ 2 ∣ 16 * l * (4 * k + 3) - 4 * l ^ 2 := by
    refine Nat.dvd_sub ?_ ?_
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd2_dvd_16 l) (4 * k + 3)
    · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd_dvd_l 2) 4
  rw [bradfordModulus_def]
  exact Nat.div_mul_cancel hd2_dvd_num

/-- For `l ≤ 2 * (4 * k + 3)`, we have `4 * l ^ 2 ≤ 16 * l * (4 * k + 3)` and multiplying
`bradfordModulus k l` by `(Nat.gcd l 4) ^ 2` recovers `16 * l * (4 * k + 3) - 4 * l ^ 2`. -/
theorem bradfordModulus_mul_gcd_sq {k l : ℕ} (hl2 : l ≤ 2 * (4 * k + 3)) :
    4 * l ^ 2 ≤ 16 * l * (4 * k + 3) ∧
      bradfordModulus k l * (Nat.gcd l 4) ^ 2 = 16 * l * (4 * k + 3) - 4 * l ^ 2 :=
  ⟨four_mul_sq_le_sixteen_mul_of_le_four_mul (by omega),
    bradfordModulus_mul_gcd_sq_uncond k l⟩

private lemma bradfordModulus_eq_factor_of_le_four_mul {k l : ℕ}
    (hl4 : l ≤ 4 * (4 * k + 3)) :
    ∃ c l' : ℕ, 4 = Nat.gcd l 4 * c ∧ l = Nat.gcd l 4 * l' ∧ l' ≤ c * (4 * k + 3) ∧
      bradfordModulus k l = 4 * l' * (c * (4 * k + 3) - l') := by
  set d := Nat.gcd l 4
  obtain ⟨c, hc⟩ := Nat.gcd_dvd_right l 4
  obtain ⟨l', hl'⟩ := Nat.gcd_dvd_left l 4
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right l (by omega)
  have hl'c : l' ≤ c * (4 * k + 3) := by
    refine Nat.le_of_mul_le_mul_left ?_ hd_pos
    calc d * l' = l := hl'.symm
      _ ≤ 4 * (4 * k + 3) := hl4
      _ = d * (c * (4 * k + 3)) := by rw [hc]; ring
  have hle_num : 4 * l ^ 2 ≤ 16 * l * (4 * k + 3) :=
    four_mul_sq_le_sixteen_mul_of_le_four_mul hl4
  have hnum_eq : 16 * l * (4 * k + 3) - 4 * l ^ 2 =
      (4 * l' * (c * (4 * k + 3) - l')) * d ^ 2 := by
    have hcZ : (4 : ℤ) = (d : ℤ) * (c : ℤ) := by exact_mod_cast hc
    have hl'Z : (l : ℤ) = (d : ℤ) * (l' : ℤ) := by exact_mod_cast hl'
    zify [hle_num, hl'c]
    rw [hl'Z]
    calc (16 : ℤ) * ((d : ℤ) * l') * (4 * k + 3) - 4 * ((d : ℤ) * l') ^ 2
        = 4 * (4 : ℤ) * ((d : ℤ) * l') * (4 * k + 3) - 4 * (d : ℤ) ^ 2 * l' ^ 2 := by ring
      _ = 4 * ((d : ℤ) * c) * ((d : ℤ) * l') * (4 * k + 3) -
            4 * (d : ℤ) ^ 2 * l' ^ 2 := by rw [hcZ]
      _ = 4 * (l' : ℤ) * ((c : ℤ) * (4 * k + 3) - l') * (d : ℤ) ^ 2 := by ring
  refine ⟨c, l', hc, hl', hl'c, ?_⟩
  rw [bradfordModulus_def, hnum_eq, Nat.mul_div_cancel _ (pow_pos hd_pos 2)]

private lemma bradfordModulus_eq_zero_of_four_mul_lt {k l : ℕ}
    (hlt : 4 * (4 * k + 3) < l) : bradfordModulus k l = 0 := by
  have hle : 16 * l * (4 * k + 3) ≤ 4 * l ^ 2 := by
    calc 16 * l * (4 * k + 3) = (4 * l) * (4 * (4 * k + 3)) := by ring
      _ ≤ (4 * l) * l := Nat.mul_le_mul_left (4 * l) hlt.le
      _ = 4 * l ^ 2 := by ring
  rw [bradfordModulus_def, Nat.sub_eq_zero_of_le hle, Nat.zero_div]

/-- The modulus `bradfordModulus k l` is always divisible by `4`. -/
theorem four_dvd_bradfordModulus (k l : ℕ) : 4 ∣ bradfordModulus k l := by
  by_cases hl4 : l ≤ 4 * (4 * k + 3)
  · obtain ⟨c, l', _, _, _, hM⟩ := bradfordModulus_eq_factor_of_le_four_mul hl4
    exact ⟨l' * (c * (4 * k + 3) - l'), by rw [hM]; ring⟩
  · rw [bradfordModulus_eq_zero_of_four_mul_lt (by omega)]
    exact dvd_zero 4

/-- The modulus `bradfordModulus k l` is always divisible by `l`. -/
theorem dvd_bradfordModulus (k l : ℕ) : l ∣ bradfordModulus k l := by
  by_cases hl4 : l ≤ 4 * (4 * k + 3)
  · obtain ⟨c, l', hc, hl', _, hM⟩ := bradfordModulus_eq_factor_of_le_four_mul hl4
    refine ⟨c * (c * (4 * k + 3) - l'), ?_⟩
    calc bradfordModulus k l
        = 4 * l' * (c * (4 * k + 3) - l') := hM
      _ = (Nat.gcd l 4 * c) * l' * (c * (4 * k + 3) - l') := by rw [← hc]
      _ = (Nat.gcd l 4 * l') * (c * (c * (4 * k + 3) - l')) := by ring
      _ = l * (c * (c * (4 * k + 3) - l')) := by rw [← hl']
  · rw [bradfordModulus_eq_zero_of_four_mul_lt (by omega)]
    exact dvd_zero l

/-- The modulus `bradfordModulus k l` is always divisible by `4 * (4 * k + 3) - l`. -/
theorem four_mul_sub_dvd_bradfordModulus (k l : ℕ) :
    4 * (4 * k + 3) - l ∣ bradfordModulus k l := by
  by_cases hl4 : l ≤ 4 * (4 * k + 3)
  · obtain ⟨c, l', hc, hl', hl'c, hM⟩ := bradfordModulus_eq_factor_of_le_four_mul hl4
    have hsub : 4 * (4 * k + 3) - l = Nat.gcd l 4 * (c * (4 * k + 3) - l') := by
      have hcZ : (4 : ℤ) = (Nat.gcd l 4 : ℤ) * c := by exact_mod_cast hc
      have hl'Z : (l : ℤ) = (Nat.gcd l 4 : ℤ) * l' := by exact_mod_cast hl'
      zify [hl4, hl'c]
      rw [hl'Z]
      linear_combination (4 * (k : ℤ) + 3) * hcZ
    refine ⟨c * l', ?_⟩
    calc bradfordModulus k l
        = 4 * l' * (c * (4 * k + 3) - l') := hM
      _ = (Nat.gcd l 4 * c) * l' * (c * (4 * k + 3) - l') := by rw [← hc]
      _ = (Nat.gcd l 4 * (c * (4 * k + 3) - l')) * (c * l') := by ring
      _ = (4 * (4 * k + 3) - l) * (c * l') := by rw [← hsub]
  · rw [bradfordModulus_eq_zero_of_four_mul_lt (by omega)]
    exact dvd_zero _

/-- Sharp lower bound `16 * k + 8 ≤ bradfordModulus k l` for `1 ≤ l ≤ 2 * (4 * k + 3)`. -/
theorem sixteen_mul_add_eight_le_bradfordModulus {k l : ℕ} (hl1 : 1 ≤ l)
    (hl2 : l ≤ 2 * (4 * k + 3)) : 16 * k + 8 ≤ bradfordModulus k l := by
  obtain ⟨hle_num, hmul⟩ := bradfordModulus_mul_gcd_sq hl2
  have hgcd_mod : Nat.gcd l 4 = Nat.gcd (l % 4) 4 := by
    rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
  have hmod_lt : l % 4 < 4 := Nat.mod_lt l (by omega)
  have hmulZ : (bradfordModulus k l : ℤ) * (Nat.gcd l 4 : ℤ) ^ 2 =
      16 * l * (4 * k + 3) - 4 * l ^ 2 := by
    zify [hle_num] at hmul ⊢
    exact hmul
  have hl1Z : (1 : ℤ) ≤ l := by exact_mod_cast hl1
  have hl2Z : (l : ℤ) ≤ 2 * (4 * k + 3) := by exact_mod_cast hl2
  have hkZ : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  rcases (by omega : l % 4 = 0 ∨ l % 4 = 2 ∨ (l % 4 = 1 ∨ l % 4 = 3)) with
      h0 | h2 | hodd
  · have hgcd : Nat.gcd l 4 = 4 := by rw [hgcd_mod, h0]; norm_num
    have hl4 : (4 : ℤ) ≤ l := by omega
    have hquad : (0 : ℤ) ≤ ((l : ℤ) - 4) * (16 * k + 8 - l) :=
      mul_nonneg (by linarith) (by linarith)
    have hineq : ((16 * (k : ℤ) + 8) * 16) ≤ (bradfordModulus k l : ℤ) * 16 := by
      have hsq : (Nat.gcd l 4 : ℤ) ^ 2 = 16 := by rw [hgcd]; norm_num
      nlinarith
    omega
  · have hgcd : Nat.gcd l 4 = 2 := by rw [hgcd_mod, h2]; norm_num
    have hl2_ge : (2 : ℤ) ≤ l := by omega
    have hquad : (0 : ℤ) ≤ ((l : ℤ) - 2) * (4 * (4 * k + 3) - 2 - l) :=
      mul_nonneg (by linarith) (by linarith)
    have hineq : ((16 * (k : ℤ) + 8) * 4) ≤ (bradfordModulus k l : ℤ) * 4 := by
      have hsq : (Nat.gcd l 4 : ℤ) ^ 2 = 4 := by rw [hgcd]; norm_num
      nlinarith
    omega
  · have hgcd : Nat.gcd l 4 = 1 := by
      rcases hodd with h1 | h3
      · rw [hgcd_mod, h1]; norm_num
      · rw [hgcd_mod, h3]; norm_num
    have hquad : (0 : ℤ) ≤ ((l : ℤ) - 1) * (4 * (4 * k + 3) - 1 - l) :=
      mul_nonneg (by linarith) (by linarith)
    have hineq : (16 * (k : ℤ) + 8) ≤ bradfordModulus k l := by
      have hsq : (Nat.gcd l 4 : ℤ) ^ 2 = 1 := by rw [hgcd]; norm_num
      nlinarith
    omega

/-- Positivity of `bradfordModulus k l` for `1 ≤ l ≤ 2 * (4 * k + 3)`. -/
theorem bradfordModulus_pos {k l : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ 2 * (4 * k + 3)) :
    0 < bradfordModulus k l :=
  lt_of_lt_of_le (by omega) (sixteen_mul_add_eight_le_bradfordModulus hl1 hl2)

/-- Strict inequality `4 * k + 3 < bradfordModulus k l` for `1 ≤ l ≤ 2 * (4 * k + 3)`. -/
theorem four_mul_add_three_lt_bradfordModulus {k l : ℕ} (hl1 : 1 ≤ l)
    (hl2 : l ≤ 2 * (4 * k + 3)) : 4 * k + 3 < bradfordModulus k l :=
  lt_of_lt_of_le (by omega) (sixteen_mul_add_eight_le_bradfordModulus hl1 hl2)

/-- Coprimality of `4 * k + 3` and `bradfordModulus k l` when `l ≤ 2 * (4 * k + 3)` and
`Nat.Coprime l (4 * k + 3)` (which in particular forces `1 ≤ l`). -/
theorem coprime_four_mul_add_three_bradfordModulus {k l : ℕ} (hl2 : l ≤ 2 * (4 * k + 3))
    (hcop : Nat.Coprime l (4 * k + 3)) :
    Nat.Coprime (4 * k + 3) (bradfordModulus k l) := by
  obtain ⟨_, hmul⟩ := bradfordModulus_mul_gcd_sq hl2
  have hcop4 : Nat.Coprime (4 * k + 3) 4 := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
    have hmod : (4 * k + 3) % 4 = 3 := by omega
    rw [hmod]
    norm_num
  have hcop_rhs : Nat.Coprime (4 * k + 3) (4 * l ^ 2) :=
    hcop4.mul_right (hcop.symm.pow_right 2)
  set g := Nat.gcd (4 * k + 3) (bradfordModulus k l)
  have hg_left : g ∣ 4 * k + 3 := Nat.gcd_dvd_left (4 * k + 3) (bradfordModulus k l)
  have hg_right : g ∣ bradfordModulus k l := Nat.gcd_dvd_right (4 * k + 3) (bradfordModulus k l)
  have hsum : bradfordModulus k l * (Nat.gcd l 4) ^ 2 + 4 * l ^ 2 = 16 * l * (4 * k + 3) := by
    omega
  have hg_term1 : g ∣ bradfordModulus k l * (Nat.gcd l 4) ^ 2 :=
    dvd_mul_of_dvd_left hg_right _
  have hg_sum : g ∣ bradfordModulus k l * (Nat.gcd l 4) ^ 2 + 4 * l ^ 2 := by
    rw [hsum]
    exact dvd_mul_of_dvd_right hg_left _
  have hg_term2 : g ∣ 4 * l ^ 2 := (Nat.dvd_add_right hg_term1).mp hg_sum
  have hg_dvd_one : g ∣ 1 := by
    rw [← hcop_rhs.gcd_eq_one]
    exact Nat.dvd_gcd hg_left hg_term2
  exact Nat.eq_one_of_dvd_one hg_dvd_one

/-- Existence of a positive integer `n` satisfying `((4 * k + 3 : ℤ) * n) ≡ -1` modulo
`bradfordModulus k l` when `1 ≤ l ≤ 2 * (4 * k + 3)` and `Nat.Coprime l (4 * k + 3)`. -/
theorem exists_pos_mul_modEq_neg_one {k l : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ 2 * (4 * k + 3))
    (hcop : Nat.Coprime l (4 * k + 3)) :
    ∃ n : ℕ, 0 < n ∧ ((4 * k + 3 : ℤ) * n) ≡ -1 [ZMOD (bradfordModulus k l : ℤ)] := by
  set M := bradfordModulus k l
  have hM_pos : 0 < M := bradfordModulus_pos hl1 hl2
  have hcopM : Nat.Coprime (4 * k + 3) M :=
    coprime_four_mul_add_three_bradfordModulus hl2 hcop
  have hbez := Int.gcd_eq_gcd_ab (4 * k + 3 : ℤ) (M : ℤ)
  have hgcd1 : (Int.gcd (4 * k + 3 : ℤ) (M : ℤ) : ℤ) = 1 := by
    exact_mod_cast hcopM.gcd_eq_one
  rw [hgcd1] at hbez
  set a : ℤ := Int.gcdA (4 * k + 3 : ℤ) (M : ℤ)
  set b : ℤ := Int.gcdB (4 * k + 3 : ℤ) (M : ℤ)
  set r : ℤ := (-a) % (M : ℤ)
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg (-a) (by exact_mod_cast hM_pos.ne')
  refine ⟨r.toNat + M, by omega, ?_⟩
  have hn_cast : ((r.toNat + M : ℕ) : ℤ) = r + (M : ℤ) := by
    rw [Nat.cast_add, Int.toNat_of_nonneg hr_nonneg]
  rw [hn_cast, Int.modEq_iff_dvd]
  have hr_mod : (M : ℤ) ∣ r - (-a) := by
    refine ⟨-((-a) / (M : ℤ)), ?_⟩
    have hdiv := Int.mul_ediv_add_emod (-a) (M : ℤ)
    linarith
  rcases hr_mod with ⟨q, hq⟩
  refine ⟨-((4 * (k : ℤ) + 3) * (q + 1) + b), ?_⟩
  have hr_eq : r = -a + (M : ℤ) * q := by linarith
  rw [hr_eq]
  linear_combination -hbez

/-! ### 2. Type I Congruence Family -/

private lemma bradfordModulus_dvd_typeI_denom {k l n p : ℕ}
    (hn : ((4 * k + 3 : ℤ) * n) ≡ -1 [ZMOD (bradfordModulus k l : ℤ)])
    (hpn : p ≡ n [MOD bradfordModulus k l]) :
    bradfordModulus k l ∣ (4 * k + 3) * p + 1 := by
  have hpZ : (p : ℤ) ≡ (n : ℤ) [ZMOD (bradfordModulus k l : ℤ)] :=
    Int.natCast_modEq_iff.mpr hpn
  have hmulZ : ((4 * k + 3 : ℤ) * p) ≡ (4 * k + 3 : ℤ) * n [ZMOD (bradfordModulus k l : ℤ)] :=
    Int.ModEq.mul_left _ hpZ
  have hdvdZ : (bradfordModulus k l : ℤ) ∣ (-1 : ℤ) - (4 * k + 3 : ℤ) * p :=
    Int.modEq_iff_dvd.mp (hmulZ.trans hn)
  have hdvd_natZ : (bradfordModulus k l : ℤ) ∣ (((4 * k + 3) * p + 1 : ℕ) : ℤ) := by
    push_cast
    rcases hdvdZ with ⟨q, hq⟩
    exact ⟨-q, by linear_combination -hq⟩
  exact Int.natCast_dvd_natCast.mp hdvd_natZ

/-- Divisibility conditions for the Type I congruence family: whenever
`((4 * k + 3 : ℤ) * n) ≡ -1 [ZMOD (bradfordModulus k l : ℤ)]` and
`p ≡ n [MOD bradfordModulus k l]`, each numerator `4 * (4 * k + 3) - l`, `l`, and `4` divides
the corresponding denominator `(4 * k + 3) * p + 1` or `p * ((4 * k + 3) * p + 1)`. -/
theorem lemma_one_divisibility {k l n p : ℕ}
    (hn : ((4 * k + 3 : ℤ) * n) ≡ -1 [ZMOD (bradfordModulus k l : ℤ)])
    (hpn : p ≡ n [MOD bradfordModulus k l]) :
    (4 * (4 * k + 3) - l) ∣ (4 * k + 3) * p + 1 ∧
      l ∣ (4 * k + 3) * p + 1 ∧
      4 ∣ (4 * k + 3) * p + 1 ∧
      4 ∣ p * ((4 * k + 3) * p + 1) := by
  have hM_dvd : bradfordModulus k l ∣ (4 * k + 3) * p + 1 :=
    bradfordModulus_dvd_typeI_denom hn hpn
  have h4_dvd : 4 ∣ (4 * k + 3) * p + 1 := (four_dvd_bradfordModulus k l).trans hM_dvd
  exact ⟨(four_mul_sub_dvd_bradfordModulus k l).trans hM_dvd,
    (dvd_bradfordModulus k l).trans hM_dvd, h4_dvd, dvd_mul_of_dvd_right h4_dvd p⟩

/-- Congruence class `p % 4 = 1` forced by the Type I congruence hypotheses. -/
theorem lemma_one_mod_four_eq_one {k l n p : ℕ}
    (hn : ((4 * k + 3 : ℤ) * n) ≡ -1 [ZMOD (bradfordModulus k l : ℤ)])
    (hpn : p ≡ n [MOD bradfordModulus k l]) : p % 4 = 1 := by
  have h4_dvd : 4 ∣ (4 * k + 3) * p + 1 := (lemma_one_divisibility hn hpn).2.2.1
  have hmod : ((4 * k + 3) * p + 1) % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp h4_dvd
  rw [Nat.add_mod, Nat.mul_mod] at hmod
  have h4k3 : (4 * k + 3) % 4 = 3 := by omega
  rw [h4k3] at hmod
  have hp4 : p % 4 < 4 := Nat.mod_lt p (by omega)
  omega

/-- Rational decomposition over `ℚ` for the Type I congruence family, both in unreduced numerator
form and as a sum of three unit fractions with integer denominators. -/
theorem lemma_one_rat_eq {k l n p : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ 2 * (4 * k + 3))
    (hn : ((4 * k + 3 : ℤ) * n) ≡ -1 [ZMOD (bradfordModulus k l : ℤ)]) (hp : p.Prime)
    (hpn : p ≡ n [MOD bradfordModulus k l]) :
    (4 : ℚ) / p =
        (4 * (4 * k + 3) - l : ℚ) / ((4 * k + 3) * p + 1) +
          l / ((4 * k + 3) * p + 1) +
          4 / (p * ((4 * k + 3) * p + 1)) ∧
      (4 : ℚ) / p =
        1 / (((4 * k + 3) * p + 1) / (4 * (4 * k + 3) - l) : ℕ) +
          1 / (((4 * k + 3) * p + 1) / l : ℕ) +
          1 / (p * ((4 * k + 3) * p + 1) / 4 : ℕ) := by
  obtain ⟨ha_dvd, hl_dvd, _, h4p_dvd⟩ := lemma_one_divisibility hn hpn
  set a : ℕ := 4 * (4 * k + 3) - l
  set N : ℕ := (4 * k + 3) * p + 1
  have ha_le : l ≤ 4 * (4 * k + 3) := by omega
  have ha_pos : 0 < a := by omega
  have hp_pos : 0 < p := hp.pos
  have hN_pos : 0 < N := by positivity
  have ha_cast : (a : ℚ) = 4 * (4 * (k : ℚ) + 3) - (l : ℚ) := by
    rw [show a = 4 * (4 * k + 3) - l from rfl, Nat.cast_sub ha_le]
    push_cast
    ring
  have hN_cast : (N : ℚ) = (4 * (k : ℚ) + 3) * p + 1 := by
    rw [show N = (4 * k + 3) * p + 1 from rfl]
    push_cast
    ring
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  have hNQ : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have haQ : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha_pos.ne'
  have hlQ : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hx_mul : ((N / a : ℕ) : ℚ) * a = N := by exact_mod_cast Nat.div_mul_cancel ha_dvd
  have hy_mul : ((N / l : ℕ) : ℚ) * l = N := by exact_mod_cast Nat.div_mul_cancel hl_dvd
  have hz_mul : ((p * N / 4 : ℕ) : ℚ) * 4 = p * N := by
    exact_mod_cast Nat.div_mul_cancel h4p_dvd
  have hxQ : ((N / a : ℕ) : ℚ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hx_mul
    exact hNQ hx_mul.symm
  have hyQ : ((N / l : ℕ) : ℚ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hy_mul
    exact hNQ hy_mul.symm
  have hzQ : ((p * N / 4 : ℕ) : ℚ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hz_mul
    exact (mul_ne_zero hpQ hNQ) hz_mul.symm
  have heq1 : (4 : ℚ) / p =
      (4 * (4 * k + 3) - l : ℚ) / ((4 * k + 3) * p + 1) +
        l / ((4 * k + 3) * p + 1) +
        4 / (p * ((4 * k + 3) * p + 1)) := by
    have hdenom : (4 * (k : ℚ) + 3) * p + 1 ≠ 0 := by positivity
    field_simp
    ring
  refine ⟨heq1, ?_⟩
  rw [heq1, ← ha_cast, ← hN_cast]
  have hf1 : (a : ℚ) / N = 1 / ((N / a : ℕ) : ℚ) := by
    field_simp
    linear_combination hx_mul
  have hf2 : (l : ℚ) / N = 1 / ((N / l : ℕ) : ℚ) := by
    field_simp
    linear_combination hy_mul
  have hf3 : (4 : ℚ) / (p * N) = 1 / ((p * N / 4 : ℕ) : ℚ) := by
    field_simp
    linear_combination hz_mul
  rw [hf1, hf2, hf3]

/-- The Type I triple solves `Nat.IsErdosStrausSolution` for primes
`p ≡ n [MOD bradfordModulus k l]` when `1 ≤ l ≤ 2 * (4 * k + 3)` and
`((4 * k + 3 : ℤ) * n) ≡ -1 [ZMOD bradfordModulus k l]`. -/
theorem lemma_one_solution {k l n p : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ 2 * (4 * k + 3))
    (hn : ((4 * k + 3 : ℤ) * n) ≡ -1 [ZMOD (bradfordModulus k l : ℤ)]) (hp : p.Prime)
    (hpn : p ≡ n [MOD bradfordModulus k l]) :
    Nat.IsErdosStrausSolution p
      (((4 * k + 3) * p + 1) / (4 * (4 * k + 3) - l))
      (((4 * k + 3) * p + 1) / l)
      (p * ((4 * k + 3) * p + 1) / 4) := by
  obtain ⟨ha_dvd, hl_dvd, _, h4p_dvd⟩ := lemma_one_divisibility hn hpn
  have hp_mod4 : p % 4 = 1 := lemma_one_mod_four_eq_one hn hpn
  have hp5 : 5 ≤ p := by
    have hp2 : 2 ≤ p := hp.two_le
    omega
  set a : ℕ := 4 * (4 * k + 3) - l
  set N : ℕ := (4 * k + 3) * p + 1
  have ha_pos : 0 < a := by omega
  have hx_pos : 0 < N / a := by
    have hmul : (N / a) * a = N := Nat.div_mul_cancel ha_dvd
    have hN_pos : 0 < N := by positivity
    exact Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hmul; omega
  have hxy : N / a ≤ N / l := Nat.div_le_div_left (by omega) hl1
  have hyz : N / l ≤ p * N / 4 := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 4 * l by omega)
    have hly : l * (N / l) = N := Nat.mul_div_cancel' hl_dvd
    have h4z : 4 * (p * N / 4) = p * N := Nat.mul_div_cancel' h4p_dvd
    have h4_le_lp : 4 ≤ l * p := by nlinarith
    have hlhs : 4 * l * (N / l) = 4 * N := by linear_combination 4 * hly
    have hrhs : 4 * l * (p * N / 4) = l * p * N := by linear_combination l * h4z
    rw [hlhs, hrhs]
    exact Nat.mul_le_mul_right N h4_le_lp
  exact Nat.isErdosStrausSolution_iff_rat.mpr
    ⟨hp.pos, hx_pos, hxy, hyz, (lemma_one_rat_eq hl1 hl2 hn hp hpn).2⟩

/-- The Type I triple is a Mordell Type I solution (`¬ p ∣ y`) for primes
`p ≡ n [MOD bradfordModulus k l]` when `1 ≤ l ≤ 2 * (4 * k + 3)` and
`((4 * k + 3 : ℤ) * n) ≡ -1 [ZMOD bradfordModulus k l]`. -/
theorem lemma_one_isTypeI {k l n p : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ 2 * (4 * k + 3))
    (hn : ((4 * k + 3 : ℤ) * n) ≡ -1 [ZMOD (bradfordModulus k l : ℤ)]) (hp : p.Prime)
    (hpn : p ≡ n [MOD bradfordModulus k l]) :
    Nat.IsErdosStrausSolution.IsTypeI p
      (((4 * k + 3) * p + 1) / (4 * (4 * k + 3) - l))
      (((4 * k + 3) * p + 1) / l)
      (p * ((4 * k + 3) * p + 1) / 4) := by
  refine Nat.IsErdosStrausSolution.isTypeI_iff.mpr
    ⟨lemma_one_solution hl1 hl2 hn hp hpn, ?_⟩
  have hl_dvd : l ∣ (4 * k + 3) * p + 1 := (lemma_one_divisibility hn hpn).2.1
  intro hpy
  have hp_dvd_rhs : p ∣ (4 * k + 3) * p + 1 := by
    rw [← Nat.div_mul_cancel hl_dvd]
    exact dvd_mul_of_dvd_left hpy l
  have hp_dvd_one : p ∣ 1 :=
    (Nat.dvd_add_right (dvd_mul_left p (4 * k + 3))).mp hp_dvd_rhs
  exact hp.not_dvd_one hp_dvd_one

/-- Every prime `p` satisfying `((4 * k + 3 : ℤ) * p) ≡ -1 [ZMOD bradfordModulus k l]` with
`1 ≤ l ≤ 2 * (4 * k + 3)` admits a Type I Erdős–Straus solution. -/
theorem exists_isTypeI_of_mul_modEq_neg_one {k l p : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ 2 * (4 * k + 3))
    (hp : p.Prime)
    (hpmod : ((4 * k + 3 : ℤ) * p) ≡ -1 [ZMOD (bradfordModulus k l : ℤ)]) :
    ∃ x y z : ℕ, Nat.IsErdosStrausSolution.IsTypeI p x y z :=
  ⟨((4 * k + 3) * p + 1) / (4 * (4 * k + 3) - l),
    ((4 * k + 3) * p + 1) / l,
    p * ((4 * k + 3) * p + 1) / 4,
    lemma_one_isTypeI hl1 hl2 hpmod hp (Nat.ModEq.refl p)⟩

/-! ### 3. Type II Congruence Family -/

private lemma bradfordModulus_dvd_typeII_denom {k l p : ℕ}
    (hpmod : (p : ℤ) ≡ -(4 * (k : ℤ) + 3) [ZMOD (bradfordModulus k l : ℤ)]) :
    bradfordModulus k l ∣ p + (4 * k + 3) := by
  have hdvdZ : (bradfordModulus k l : ℤ) ∣ -(4 * (k : ℤ) + 3) - p :=
    Int.modEq_iff_dvd.mp hpmod
  have hdvd_natZ : (bradfordModulus k l : ℤ) ∣ ((p + (4 * k + 3) : ℕ) : ℤ) := by
    push_cast
    rcases hdvdZ with ⟨q, hq⟩
    exact ⟨-q, by linear_combination -hq⟩
  exact Int.natCast_dvd_natCast.mp hdvd_natZ

/-- Divisibility conditions for the Type II congruence family: whenever
`(p : ℤ) ≡ -(4 * (k : ℤ) + 3) [ZMOD (bradfordModulus k l : ℤ)]`, each of `4`,
`4 * (4 * k + 3) - l`, and `l` divides `p + (4 * k + 3)`. -/
theorem lemma_two_divisibility {k l p : ℕ}
    (hpmod : (p : ℤ) ≡ -(4 * (k : ℤ) + 3) [ZMOD (bradfordModulus k l : ℤ)]) :
    4 ∣ p + (4 * k + 3) ∧
      (4 * (4 * k + 3) - l) ∣ p + (4 * k + 3) ∧
      l ∣ p + (4 * k + 3) := by
  have hM_dvd : bradfordModulus k l ∣ p + (4 * k + 3) :=
    bradfordModulus_dvd_typeII_denom hpmod
  exact ⟨(four_dvd_bradfordModulus k l).trans hM_dvd,
    (four_mul_sub_dvd_bradfordModulus k l).trans hM_dvd,
    (dvd_bradfordModulus k l).trans hM_dvd⟩

/-- Congruence class `p % 4 = 1` forced by the Type II congruence hypothesis. -/
theorem lemma_two_mod_four_eq_one {k l p : ℕ}
    (hpmod : (p : ℤ) ≡ -(4 * (k : ℤ) + 3) [ZMOD (bradfordModulus k l : ℤ)]) : p % 4 = 1 := by
  have h4_dvd : 4 ∣ p + (4 * k + 3) := (lemma_two_divisibility hpmod).1
  have hmod : (p + (4 * k + 3)) % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp h4_dvd
  omega

/-- Rational decomposition over `ℚ` for the Type II congruence family, both in unreduced numerator
form and as a sum of three unit fractions with integer denominators. -/
theorem lemma_two_rat_eq {k l p : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ 2 * (4 * k + 3))
    (hp : p.Prime)
    (hpmod : (p : ℤ) ≡ -(4 * (k : ℤ) + 3) [ZMOD (bradfordModulus k l : ℤ)]) :
    (4 : ℚ) / p =
        4 / (p + (4 * k + 3) : ℕ) +
          (4 * (4 * k + 3) - l : ℚ) / (p * (p + (4 * k + 3))) +
          l / (p * (p + (4 * k + 3))) ∧
      (4 : ℚ) / p =
        1 / ((p + (4 * k + 3)) / 4 : ℕ) +
          1 / (p * (p + (4 * k + 3)) / (4 * (4 * k + 3) - l) : ℕ) +
          1 / (p * (p + (4 * k + 3)) / l : ℕ) := by
  obtain ⟨h4_dvd, ha_dvd, hl_dvd⟩ := lemma_two_divisibility hpmod
  set a : ℕ := 4 * (4 * k + 3) - l
  set S : ℕ := p + (4 * k + 3)
  have ha_le : l ≤ 4 * (4 * k + 3) := by omega
  have ha_pos : 0 < a := by omega
  have hp_pos : 0 < p := hp.pos
  have hS_pos : 0 < S := by omega
  have ha_cast : (a : ℚ) = 4 * (4 * (k : ℚ) + 3) - (l : ℚ) := by
    rw [show a = 4 * (4 * k + 3) - l from rfl, Nat.cast_sub ha_le]
    push_cast
    ring
  have hS_cast : (S : ℚ) = p + (4 * (k : ℚ) + 3) := by
    rw [show S = p + (4 * k + 3) from rfl]
    push_cast
    ring
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  have hSQ : (S : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hS_pos.ne'
  have haQ : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha_pos.ne'
  have hlQ : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hapS_dvd : a ∣ p * S := dvd_mul_of_dvd_right ha_dvd p
  have hlpS_dvd : l ∣ p * S := dvd_mul_of_dvd_right hl_dvd p
  have hx_mul : ((S / 4 : ℕ) : ℚ) * 4 = S := by exact_mod_cast Nat.div_mul_cancel h4_dvd
  have hy_mul : ((p * S / a : ℕ) : ℚ) * a = p * S := by
    exact_mod_cast Nat.div_mul_cancel hapS_dvd
  have hz_mul : ((p * S / l : ℕ) : ℚ) * l = p * S := by
    exact_mod_cast Nat.div_mul_cancel hlpS_dvd
  have hxQ : ((S / 4 : ℕ) : ℚ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hx_mul
    exact hSQ hx_mul.symm
  have hyQ : ((p * S / a : ℕ) : ℚ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hy_mul
    exact (mul_ne_zero hpQ hSQ) hy_mul.symm
  have hzQ : ((p * S / l : ℕ) : ℚ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hz_mul
    exact (mul_ne_zero hpQ hSQ) hz_mul.symm
  have heq1 : (4 : ℚ) / p =
      4 / (p + (4 * k + 3) : ℕ) +
        (4 * (4 * k + 3) - l : ℚ) / (p * (p + (4 * k + 3))) +
        l / (p * (p + (4 * k + 3))) := by
    have hdenom : (p : ℚ) + (4 * k + 3) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  refine ⟨heq1, ?_⟩
  have heq1' : (4 : ℚ) / p =
      4 / (S : ℚ) + (a : ℚ) / (p * S) + (l : ℚ) / (p * S) := by
    rw [heq1, ← ha_cast, ← hS_cast]
  rw [heq1']
  have hf1 : (4 : ℚ) / S = 1 / ((S / 4 : ℕ) : ℚ) := by
    field_simp
    linear_combination hx_mul
  have hf2 : (a : ℚ) / (p * S) = 1 / ((p * S / a : ℕ) : ℚ) := by
    field_simp
    linear_combination hy_mul
  have hf3 : (l : ℚ) / (p * S) = 1 / ((p * S / l : ℕ) : ℚ) := by
    field_simp
    linear_combination hz_mul
  rw [hf1, hf2, hf3]

/-- The Type II triple solves `Nat.IsErdosStrausSolution` for primes
`(p : ℤ) ≡ -(4 * (k : ℤ) + 3) [ZMOD (bradfordModulus k l : ℤ)]` when `1 ≤ l ≤ 2 * (4 * k + 3)`. -/
theorem lemma_two_solution {k l p : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ 2 * (4 * k + 3))
    (hp : p.Prime)
    (hpmod : (p : ℤ) ≡ -(4 * (k : ℤ) + 3) [ZMOD (bradfordModulus k l : ℤ)]) :
    Nat.IsErdosStrausSolution p
      ((p + (4 * k + 3)) / 4)
      (p * (p + (4 * k + 3)) / (4 * (4 * k + 3) - l))
      (p * (p + (4 * k + 3)) / l) := by
  obtain ⟨h4_dvd, ha_dvd, _⟩ := lemma_two_divisibility hpmod
  have hM_dvd : bradfordModulus k l ∣ p + (4 * k + 3) :=
    bradfordModulus_dvd_typeII_denom hpmod
  set a : ℕ := 4 * (4 * k + 3) - l
  set S : ℕ := p + (4 * k + 3)
  have hM_le_S : bradfordModulus k l ≤ S := Nat.le_of_dvd (by omega) hM_dvd
  have hM_lb : 16 * k + 8 ≤ bradfordModulus k l :=
    sixteen_mul_add_eight_le_bradfordModulus hl1 hl2
  have hp_lb : 12 * k + 5 ≤ p := by omega
  have ha_pos : 0 < a := by omega
  have ha_lt_4p : a ≤ 4 * p := by omega
  have hx_pos : 0 < S / 4 := Nat.div_pos (Nat.le_of_dvd (by omega) h4_dvd) (by omega)
  have hxy : S / 4 ≤ p * S / a := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 4 * a by omega)
    have h4x : 4 * (S / 4) = S := Nat.mul_div_cancel' h4_dvd
    have hay : a * (p * S / a) = p * S :=
      Nat.mul_div_cancel' (dvd_mul_of_dvd_right ha_dvd p)
    have hlhs : 4 * a * (S / 4) = a * S := by linear_combination a * h4x
    have hrhs : 4 * a * (p * S / a) = 4 * p * S := by linear_combination 4 * hay
    rw [hlhs, hrhs]
    exact Nat.mul_le_mul_right S ha_lt_4p
  have hyz : p * S / a ≤ p * S / l := Nat.div_le_div_left (by omega) hl1
  exact Nat.isErdosStrausSolution_iff_rat.mpr
    ⟨hp.pos, hx_pos, hxy, hyz, (lemma_two_rat_eq hl1 hl2 hp hpmod).2⟩

/-- The Type II triple is a Mordell Type II solution (`p ∣ y`) for primes
`(p : ℤ) ≡ -(4 * (k : ℤ) + 3) [ZMOD (bradfordModulus k l : ℤ)]` when `1 ≤ l ≤ 2 * (4 * k + 3)`. -/
theorem lemma_two_isTypeII {k l p : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ 2 * (4 * k + 3))
    (hp : p.Prime)
    (hpmod : (p : ℤ) ≡ -(4 * (k : ℤ) + 3) [ZMOD (bradfordModulus k l : ℤ)]) :
    Nat.IsErdosStrausSolution.IsTypeII p
      ((p + (4 * k + 3)) / 4)
      (p * (p + (4 * k + 3)) / (4 * (4 * k + 3) - l))
      (p * (p + (4 * k + 3)) / l) := by
  refine Nat.IsErdosStrausSolution.isTypeII_iff.mpr
    ⟨lemma_two_solution hl1 hl2 hp hpmod, ?_⟩
  have ha_dvd : (4 * (4 * k + 3) - l) ∣ p + (4 * k + 3) :=
    (lemma_two_divisibility hpmod).2.1
  rw [Nat.mul_div_assoc p ha_dvd]
  exact dvd_mul_right p _

/-- Every prime `p` satisfying `(p : ℤ) ≡ -(4 * (k : ℤ) + 3) [ZMOD (bradfordModulus k l : ℤ)]`
with `1 ≤ l ≤ 2 * (4 * k + 3)` admits a Type II Erdős–Straus solution. -/
theorem exists_isTypeII_of_modEq_neg {k l p : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ 2 * (4 * k + 3))
    (hp : p.Prime)
    (hpmod : (p : ℤ) ≡ -(4 * (k : ℤ) + 3) [ZMOD (bradfordModulus k l : ℤ)]) :
    ∃ x y z : ℕ, Nat.IsErdosStrausSolution.IsTypeII p x y z :=
  ⟨(p + (4 * k + 3)) / 4,
    p * (p + (4 * k + 3)) / (4 * (4 * k + 3) - l),
    p * (p + (4 * k + 3)) / l,
    lemma_two_isTypeII hl1 hl2 hp hpmod⟩

/-- For every `k` and `1 ≤ l ≤ 2 * (4 * k + 3)`, the residue `1` misses both the Type I and
Type II Bradford congruence classes modulo `bradfordModulus k l`. -/
theorem one_not_covered_by_bradford {k l : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ 2 * (4 * k + 3)) :
    ¬ ((4 * k + 3 : ℤ) * 1 ≡ -1 [ZMOD (bradfordModulus k l : ℤ)]) ∧
      ¬ ((1 : ℤ) ≡ -(4 * (k : ℤ) + 3) [ZMOD (bradfordModulus k l : ℤ)]) := by
  have hM_lb : 16 * k + 8 ≤ bradfordModulus k l :=
    sixteen_mul_add_eight_le_bradfordModulus hl1 hl2
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have hdvd : bradfordModulus k l ∣ (4 * k + 3) * 1 + 1 :=
      bradfordModulus_dvd_typeI_denom (n := 1) (p := 1) (by simpa using h1) (Nat.ModEq.refl 1)
    have hle : bradfordModulus k l ≤ (4 * k + 3) * 1 + 1 := Nat.le_of_dvd (by omega) hdvd
    omega
  · have hdvd : bradfordModulus k l ∣ 1 + (4 * k + 3) :=
      bradfordModulus_dvd_typeII_denom (p := 1) (by simpa using h2)
    have hle : bradfordModulus k l ≤ 1 + (4 * k + 3) := Nat.le_of_dvd (by omega) hdvd
    omega

end Papers.arxiv_2602_11774
