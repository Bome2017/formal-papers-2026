module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henrik Bachmann, "A $q$-recurrence for a
   finite Apéry limit", arXiv:2609.18271, https://arxiv.org/abs/2609.18271. Original paper
   copyright (c) 2026 Henrik Bachmann, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2609_18271.Recurrence
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Double-Sum Representation, Endpoint Congruence, and Wronskian

Formalization of Section 3.2 of Henrik Bachmann, *A $q$-recurrence for a finite Apéry limit*
(`arXiv:2609.18271`), under standard Lean axioms.

## Main declarations

- `aperyDoubleSum`, `seqA_eq_aperyDoubleSum`: binomial double-sum representation of `seqA` via
  two-dimensional creative telescoping (`lem:A-endpoint`, `eq:A-double-sum`).
- `aperyDoubleSum_pred_mod_prime_sq`, `prime_sq_dvd_aperyDoubleSum_pred_add`,
  `prime_dvd_aperyDoubleSum_pred`, `aperyDoubleSum_pred_div_prime_zmod`: endpoint congruence
  $A_{p-1} \equiv -3 p \pmod{p^2}$ for primes $p \ge 5$ (`lem:A-endpoint`, `eq:A-minus3`).
- `wronskian`, `wronskian_zero`, `wronskian_succ`, `wronskian_eq`: closed form of
  $W_n = A_n C_{n+1} - A_{n+1} C_n$ (`lem:W`, `eq:W-closed`).
- `prime_dvd_choose_two_pred`, `choose_two_pred_div_prime_zmod`,
  `prime_dvd_choose_four_pred`, `choose_four_pred_div_prime_zmod`,
  `prime_sq_mul_wronskian_pred_eq_nat`, `prime_sq_mul_wronskian_pred_zmod`: central binomial
  quotient congruences and $p^2 W_{p-1} \equiv -3 \pmod{p}$ (`eq:binomial-units`, `eq:W-unit`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_18271

/-! ### Double-sum representation of `seqA` -/

/-- Double binomial sum $\sum_{i,j=0}^n \binom{n}{i}^2 \binom{n}{j}^2 \binom{i+j}{n}^2$. -/
def aperyDoubleSum (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
    (n.choose i) ^ 2 * (n.choose j) ^ 2 * ((i + j).choose n) ^ 2

/-- Unapplied definitional equation for `aperyDoubleSum`. -/
theorem aperyDoubleSum_def :
    aperyDoubleSum = fun n ↦
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (n.choose i) ^ 2 * (n.choose j) ^ 2 * ((i + j).choose n) ^ 2 := by rfl

/-- Evaluation lemma for `aperyDoubleSum`. -/
@[simp]
theorem aperyDoubleSum_apply (n : ℕ) :
    aperyDoubleSum n =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (n.choose i) ^ 2 * (n.choose j) ^ 2 * ((i + j).choose n) ^ 2 := by rfl

private def ctSummand (n i j : ℕ) : ℤ :=
  (n.choose i : ℤ) ^ 2 * (n.choose j : ℤ) ^ 2 * ((i + j).choose n : ℤ) ^ 2

private def ctBase (n i j : ℕ) : ℤ :=
  ((n + 1).choose i : ℤ) ^ 2 * ((n + 1).choose j : ℤ) ^ 2 * ((i + j).choose (n - 1) : ℤ) ^ 2

private def ctPoly (n i j : ℤ) : ℤ :=
  -(n + 1) ^ 2 * (327 * n ^ 4 + 522 * n ^ 3 + 296 * n ^ 2 + 72 * n + 7) * j ^ 2
  + (238 * n ^ 5 + 1007 * n ^ 4 + 1325 * n ^ 3 + 797 * n ^ 2 + 231 * n + 26) * j ^ 3
  + (89 * n ^ 4 - 39 * n ^ 3 - 167 * n ^ 2 - 87 * n - 12) * j ^ 4
  + 2 * (n + 1) ^ 2 * (84 * n ^ 5 - 77 * n ^ 4 - 254 * n ^ 3 - 174 * n ^ 2 - 52 * n - 7) * i * j
  - (1158 * n ^ 6 + 2256 * n ^ 5 + 1043 * n ^ 4 - 615 * n ^ 3 - 749 * n ^ 2 - 255 * n - 30) *
      i * j ^ 2
  + 2 * (698 * n ^ 5 + 1380 * n ^ 4 + 898 * n ^ 3 + 135 * n ^ 2 - 60 * n - 15) * i * j ^ 3
  - 2 * (n + 1) * (203 * n ^ 3 + 140 * n ^ 2 + 4 * n - 5) * i * j ^ 4
  + (n + 1) ^ 2 * (168 * n ^ 5 + 173 * n ^ 4 + 14 * n ^ 3 - 52 * n ^ 2 - 32 * n - 7) * i ^ 2
  - (n + 1) * (401 * n ^ 5 + 440 * n ^ 4 + 82 * n ^ 3 - 42 * n ^ 2 - 15 * n - 2) * i ^ 2 * j
  + (1347 * n ^ 5 + 2476 * n ^ 4 + 1533 * n ^ 3 + 211 * n ^ 2 - 114 * n - 29) * i ^ 2 * j ^ 2
  - 2 * (685 * n ^ 4 + 1112 * n ^ 3 + 573 * n ^ 2 + 94 * n + 2) * i ^ 2 * j ^ 3
  + 4 * (4 * n + 1) * (29 * n ^ 2 + 24 * n + 4) * i ^ 2 * j ^ 4
  - (n + 1) ^ 3 * (9 * n ^ 3 + 74 * n ^ 2 + 57 * n + 10) * i ^ 3
  - 2 * (296 * n ^ 4 + 485 * n ^ 3 + 239 * n ^ 2 + 31 * n - 1) * i ^ 3 * j ^ 2
  + 4 * (4 * n + 1) * (29 * n ^ 2 + 24 * n + 4) * i ^ 3 * j ^ 3
  - 12 * (2 * n + 1) * (4 * n + 1) * i ^ 3 * j ^ 4
  + (n + 1) ^ 3 * (49 * n ^ 2 + 48 * n + 11) * i ^ 4
  - 4 * (2 * n + 1) * (4 * n + 1) * i ^ 4 * j ^ 3

private def ctCert (n i j : ℕ) : ℤ :=
  ctPoly n i j * (i : ℤ) ^ 2 * ((n + 1).choose i : ℤ) ^ 2 *
    ((n + 1).choose j : ℤ) ^ 2 * ((i + j - 1).choose (n - 1) : ℤ) ^ 2

private lemma int_choose_succ_right (a k : ℕ) :
    (a.choose (k + 1) : ℤ) * ((k : ℤ) + 1) = ((a : ℤ) - (k : ℤ)) * (a.choose k : ℤ) := by
  by_cases h : k ≤ a
  · have hz := congrArg (Nat.cast (R := ℤ)) (Nat.choose_succ_right_eq a k)
    push_cast [Int.ofNat_sub h] at hz; linarith
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp

private lemma int_succ_mul_choose (a k : ℕ) :
    ((a : ℤ) + 1) * (a.choose k : ℤ) = ((a : ℤ) + 1 - (k : ℤ)) * ((a + 1).choose k : ℤ) := by
  by_cases h : k ≤ a
  · have hsub : a + 1 - k = (a - k) + 1 := by omega
    have h2 : (a + 1).choose ((a - k) + 1) = (a + 1).choose k := by
      have := Nat.choose_symm (n := a + 1) (k := k) (by omega); rwa [hsub] at this
    have hnat : (a + 1) * a.choose k = (a + 1).choose k * (a + 1 - k) := by
      rw [← Nat.choose_symm h, Nat.add_one_mul_choose_eq a (a - k), h2, hsub]
    have hz := congrArg (Nat.cast (R := ℤ)) hnat
    push_cast [Int.ofNat_sub (by omega : k ≤ a + 1)] at hz; linarith
  · by_cases hEq : k = a + 1
    · subst hEq; rw [Nat.choose_eq_zero_of_lt (by omega : a < a + 1)]; push_cast; ring
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp

private lemma int_mul_choose_pred_left (m k : ℕ) :
    (m : ℤ) * ((m - 1).choose k : ℤ) = ((m : ℤ) - (k : ℤ)) * (m.choose k : ℤ) := by
  cases m with
  | zero =>
    cases k with
    | zero => simp
    | succ r => rw [Nat.choose_eq_zero_of_lt (by omega : 0 < r + 1)]; simp
  | succ a =>
    simpa [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using int_succ_mul_choose a k

private lemma int_choose_pred_two_left (n k : ℕ) :
    (n : ℤ) * ((n : ℤ) + 1) * ((n - 1).choose k : ℤ) =
      ((n : ℤ) - (k : ℤ)) * ((n : ℤ) + 1 - (k : ℤ)) * ((n + 1).choose k : ℤ) := by
  linear_combination ((n : ℤ) + 1) * int_mul_choose_pred_left n k +
    ((n : ℤ) - (k : ℤ)) * int_succ_mul_choose n k

private lemma int_choose_pred_right {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (n : ℤ) * (m.choose n : ℤ) = ((m : ℤ) - (n : ℤ) + 1) * (m.choose (n - 1) : ℤ) := by
  cases n with
  | zero => omega
  | succ r =>
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    linear_combination int_choose_succ_right m r

private lemma int_choose_succ_pred_right {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (n : ℤ) * ((n : ℤ) + 1) * (m.choose (n + 1) : ℤ) =
      ((m : ℤ) - (n : ℤ)) * ((m : ℤ) - (n : ℤ) + 1) * (m.choose (n - 1) : ℤ) := by
  linear_combination (n : ℤ) * int_choose_succ_right m n +
    ((m : ℤ) - (n : ℤ)) * int_choose_pred_right hn m

private lemma ctBase_symm (n i j : ℕ) : ctBase n j i = ctBase n i j := by
  unfold ctBase; rw [Nat.add_comm j i]; ring

private lemma ctCert_succ_eq (n i j : ℕ) :
    ctCert n (i + 1) j = ctPoly n ((i : ℤ) + 1) j * ((n : ℤ) + 1 - i) ^ 2 * ctBase n i j := by
  unfold ctCert ctBase
  rw [show i + 1 + j - 1 = i + j by omega]
  have hch := int_choose_succ_right (n + 1) i
  push_cast at hch ⊢
  linear_combination
    ctPoly n ((i : ℤ) + 1) j * ((n + 1).choose j : ℤ) ^ 2 * ((i + j).choose (n - 1) : ℤ) ^ 2 *
      (((n + 1).choose (i + 1) : ℤ) * ((i : ℤ) + 1) +
        ((n : ℤ) + 1 - i) * ((n + 1).choose i : ℤ)) * hch

private lemma ctCert_mul_sq_eq {n : ℕ} (hn : 1 ≤ n) (i j : ℕ) :
    ((i : ℤ) + j) ^ 2 * ctCert n i j =
      ctPoly n i j * (i : ℤ) ^ 2 * ((i : ℤ) + j - n + 1) ^ 2 * ctBase n i j := by
  unfold ctCert ctBase
  have hch := int_mul_choose_pred_left (i + j) (n - 1)
  push_cast at hch
  rw [show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega] at hch
  linear_combination
    ctPoly n i j * (i : ℤ) ^ 2 * ((n + 1).choose i : ℤ) ^ 2 * ((n + 1).choose j : ℤ) ^ 2 *
      (((i : ℤ) + j) * ((i + j - 1).choose (n - 1) : ℤ) +
        ((i : ℤ) + j - n + 1) * ((i + j).choose (n - 1) : ℤ)) * hch

private lemma ctSummand_pred_eq (n i j : ℕ) :
    (n : ℤ) ^ 4 * ((n : ℤ) + 1) ^ 4 * ctSummand (n - 1) i j =
      ((n : ℤ) - i) ^ 2 * ((n : ℤ) + 1 - i) ^ 2 *
        ((n : ℤ) - j) ^ 2 * ((n : ℤ) + 1 - j) ^ 2 * ctBase n i j := by
  unfold ctSummand ctBase
  have hi := congrArg (· ^ 2) (int_choose_pred_two_left n i)
  have hj := congrArg (· ^ 2) (int_choose_pred_two_left n j)
  linear_combination
    ((n : ℤ) * ((n : ℤ) + 1) * ((n - 1).choose j : ℤ)) ^ 2 *
      ((i + j).choose (n - 1) : ℤ) ^ 2 * hi +
    (((n : ℤ) - i) * ((n : ℤ) + 1 - i) * ((n + 1).choose i : ℤ)) ^ 2 *
      ((i + j).choose (n - 1) : ℤ) ^ 2 * hj

private lemma ctSummand_eq {n : ℕ} (hn : 1 ≤ n) (i j : ℕ) :
    (n : ℤ) ^ 2 * ((n : ℤ) + 1) ^ 4 * ctSummand n i j =
      ((n : ℤ) + 1 - i) ^ 2 * ((n : ℤ) + 1 - j) ^ 2 *
        ((i : ℤ) + j - n + 1) ^ 2 * ctBase n i j := by
  unfold ctSummand ctBase
  have hi := congrArg (· ^ 2) (int_succ_mul_choose n i)
  have hj := congrArg (· ^ 2) (int_succ_mul_choose n j)
  have hij := int_choose_pred_right hn (i + j)
  push_cast at hij
  linear_combination
    (((n : ℤ) + 1) * (n.choose j : ℤ)) ^ 2 * ((n : ℤ) * ((i + j).choose n : ℤ)) ^ 2 * hi +
    (((n : ℤ) + 1 - i) * ((n + 1).choose i : ℤ)) ^ 2 *
      ((n : ℤ) * ((i + j).choose n : ℤ)) ^ 2 * hj +
    (((n : ℤ) + 1 - i) * ((n + 1).choose i : ℤ)) ^ 2 *
      (((n : ℤ) + 1 - j) * ((n + 1).choose j : ℤ)) ^ 2 * congrArg (· ^ 2) hij

private lemma ctSummand_succ_eq {n : ℕ} (hn : 1 ≤ n) (i j : ℕ) :
    (n : ℤ) ^ 2 * ((n : ℤ) + 1) ^ 2 * ctSummand (n + 1) i j =
      ((i : ℤ) + j - n) ^ 2 * ((i : ℤ) + j - n + 1) ^ 2 * ctBase n i j := by
  unfold ctSummand ctBase
  have hij := int_choose_succ_pred_right hn (i + j)
  push_cast at hij
  linear_combination
    ((n + 1).choose i : ℤ) ^ 2 * ((n + 1).choose j : ℤ) ^ 2 * congrArg (· ^ 2) hij

private lemma ctPoly_identity (n i j : ℤ) :
    (i + j) ^ 2 * (ctPoly n (i + 1) j * (n + 1 - i) ^ 2) -
      ctPoly n i j * i ^ 2 * (i + j - n + 1) ^ 2 +
    ((i + j) ^ 2 * (ctPoly n (j + 1) i * (n + 1 - j) ^ 2) -
      ctPoly n j i * j ^ 2 * (i + j - n + 1) ^ 2) =
    (i + j) ^ 2 * (2 * (2 * n + 1)) *
      (4 * (16 * n ^ 2 - 1) * (n - i) ^ 2 * (n + 1 - i) ^ 2 * (n - j) ^ 2 * (n + 1 - j) ^ 2 -
        (65 * n ^ 4 + 130 * n ^ 3 + 105 * n ^ 2 + 40 * n + 6) *
          (n + 1 - i) ^ 2 * (n + 1 - j) ^ 2 * (i + j - n + 1) ^ 2 +
        (n + 1) ^ 6 * (i + j - n) ^ 2 * (i + j - n + 1) ^ 2) := by
  unfold ctPoly; ring

private lemma ct_pointwise {n : ℕ} (hn : 2 ≤ n) (i j : ℕ) :
    (ctCert n (i + 1) j - ctCert n i j) + (ctCert n (j + 1) i - ctCert n j i) =
      2 * (2 * (n : ℤ) + 1) * (n : ℤ) ^ 2 * ((n : ℤ) + 1) ^ 4 *
        (4 * (n : ℤ) ^ 2 * (16 * (n : ℤ) ^ 2 - 1) * ctSummand (n - 1) i j -
          (65 * (n : ℤ) ^ 4 + 130 * (n : ℤ) ^ 3 + 105 * (n : ℤ) ^ 2 + 40 * (n : ℤ) + 6) *
            ctSummand n i j +
          ((n : ℤ) + 1) ^ 4 * ctSummand (n + 1) i j) := by
  by_cases hij : i + j = 0
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := ⟨by omega, by omega⟩
    unfold ctCert ctSummand
    rw [Nat.choose_eq_zero_of_lt (by omega : 0 < n - 1),
      Nat.choose_eq_zero_of_lt (by omega : 0 < n),
      Nat.choose_eq_zero_of_lt (by omega : 0 < n + 1)]
    simp
  · have hpos : (0 : ℤ) < (i : ℤ) + j := by omega
    apply mul_left_cancel₀ (by positivity : ((i : ℤ) + j) ^ 2 ≠ 0)
    have hn1 : 1 ≤ n := by omega
    have hgj1 := ctCert_succ_eq n j i
    have hgj0 := ctCert_mul_sq_eq hn1 j i
    rw [ctBase_symm] at hgj1 hgj0
    linear_combination
      ((i : ℤ) + j) ^ 2 * ctCert_succ_eq n i j - ctCert_mul_sq_eq hn1 i j +
      ((i : ℤ) + j) ^ 2 * hgj1 - hgj0 -
      ((i : ℤ) + j) ^ 2 * (2 * (2 * (n : ℤ) + 1)) *
        (4 * (16 * (n : ℤ) ^ 2 - 1) * ctSummand_pred_eq n i j -
          (65 * (n : ℤ) ^ 4 + 130 * (n : ℤ) ^ 3 + 105 * (n : ℤ) ^ 2 + 40 * (n : ℤ) + 6) *
            ctSummand_eq hn1 i j +
          ((n : ℤ) + 1) ^ 6 * ctSummand_succ_eq hn1 i j) +
      ctBase n i j * ctPoly_identity (n : ℤ) (i : ℤ) (j : ℤ)

private lemma sum_ctSummand_eq_of_le {m N : ℕ} (h : m ≤ N) :
    ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), ctSummand m i j =
      (aperyDoubleSum m : ℤ) := by
  have hinner (i : ℕ) :
      ∑ j ∈ Finset.range (N + 1), ctSummand m i j =
        ∑ j ∈ Finset.range (m + 1), ctSummand m i j := by
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj ↦ ?_).symm
    simp only [Finset.mem_range, not_lt] at hj
    simp [ctSummand, Nat.choose_eq_zero_of_lt (by omega : m < j)]
  have houter :
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (m + 1), ctSummand m i j =
        ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1), ctSummand m i j := by
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi ↦ ?_).symm
    simp only [Finset.mem_range, not_lt] at hi
    exact Finset.sum_eq_zero fun j _ ↦ by
      simp [ctSummand, Nat.choose_eq_zero_of_lt (by omega : m < i)]
  rw [Finset.sum_congr rfl fun i _ ↦ hinner i, houter]
  simp only [aperyDoubleSum, ctSummand, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]

private lemma aperyDoubleSum_rec_int {n : ℕ} (hn : 2 ≤ n) :
    4 * (n : ℤ) ^ 2 * (16 * (n : ℤ) ^ 2 - 1) * (aperyDoubleSum (n - 1) : ℤ) -
      (65 * (n : ℤ) ^ 4 + 130 * (n : ℤ) ^ 3 + 105 * (n : ℤ) ^ 2 + 40 * (n : ℤ) + 6) *
        (aperyDoubleSum n : ℤ) +
      ((n : ℤ) + 1) ^ 4 * (aperyDoubleSum (n + 1) : ℤ) = 0 := by
  have hzero (j : ℕ) : ∑ i ∈ Finset.range (n + 2), (ctCert n (i + 1) j - ctCert n i j) = 0 := by
    rw [Finset.sum_range_sub (fun i ↦ ctCert n i j) (n + 2)]; simp [ctCert]
  have hsum :
      ∑ i ∈ Finset.range (n + 2), ∑ j ∈ Finset.range (n + 2),
        ((ctCert n (i + 1) j - ctCert n i j) + (ctCert n (j + 1) i - ctCert n j i)) = 0 := by
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h1 : ∑ i ∈ Finset.range (n + 2), ∑ j ∈ Finset.range (n + 2),
        (ctCert n (i + 1) j - ctCert n i j) = 0 := by
      rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun j _ ↦ hzero j
    rw [h1, Finset.sum_eq_zero fun i _ ↦ hzero i, add_zero]
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ct_pointwise hn i j] at hsum
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  rw [sum_ctSummand_eq_of_le (by omega : n - 1 ≤ n + 1),
    sum_ctSummand_eq_of_le (by omega : n ≤ n + 1),
    sum_ctSummand_eq_of_le (le_refl (n + 1))] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left (by positivity)

private lemma aperyDoubleSum_zero : aperyDoubleSum 0 = 1 := by decide
private lemma aperyDoubleSum_one : aperyDoubleSum 1 = 6 := by decide
private lemma aperyDoubleSum_two : aperyDoubleSum 2 = 126 := by decide

/-- Double-sum representation $A_n = \sum_{i,j=0}^n \binom{n}{i}^2\binom{n}{j}^2\binom{i+j}{n}^2$
for all $n \ge 0$. -/
theorem seqA_eq_aperyDoubleSum (n : ℕ) : seqA n = (aperyDoubleSum n : ℚ) := by
  have hrec : IsAperyRecurrence (fun k ↦ (aperyDoubleSum k : ℚ)) := by
    rw [isAperyRecurrence_iff]
    intro k hk
    by_cases hk1 : k = 1
    · subst hk1
      rw [show (1 - 1 : ℕ) = 0 from rfl, aperyDoubleSum_zero, aperyDoubleSum_one,
        show (1 + 1 : ℕ) = 2 from rfl, aperyDoubleSum_two, recCoeffA_def, recCoeffP_def]
      norm_num
    · have hq :
          ((4 * (k : ℤ) ^ 2 * (16 * (k : ℤ) ^ 2 - 1) * (aperyDoubleSum (k - 1) : ℤ) -
            (65 * (k : ℤ) ^ 4 + 130 * (k : ℤ) ^ 3 + 105 * (k : ℤ) ^ 2 + 40 * (k : ℤ) + 6) *
              (aperyDoubleSum k : ℤ) +
            ((k : ℤ) + 1) ^ 4 * (aperyDoubleSum (k + 1) : ℤ) : ℤ) : ℚ) = 0 := by
        exact_mod_cast aperyDoubleSum_rec_int (by omega : 2 ≤ k)
      rw [recCoeffA_def, recCoeffP_def]
      push_cast at hq ⊢; exact hq
  exact eq_of_isAperyRecurrence_of_init isAperyRecurrence_seqA hrec
    (by rw [seqA_zero, aperyDoubleSum_zero]; norm_num)
    (by rw [seqA_one, aperyDoubleSum_one]; norm_num) n

/-! ### Endpoint congruence modulo $p^2$ -/

private lemma finset_Icc_succ (k : ℕ) :
    Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma zmod_sub_nat {m a b : ℕ} (h : b ≤ a) :
    ((a - b : ℕ) : ZMod m) = (a : ZMod m) - (b : ZMod m) := by
  have hc := congrArg (Nat.cast (R := ZMod m)) (Nat.sub_add_cancel h)
  push_cast at hc; linear_combination hc

private lemma zmod_mul_sub_nat {p k c : ℕ} (h : c ≤ k * p) :
    ((k * p - c : ℕ) : ZMod p) = -(c : ZMod p) := by
  rw [zmod_sub_nat h]; push_cast; rw [ZMod.natCast_self]; ring

private def invModSq (p j : ℕ) : ZMod (p ^ 2) :=
  if h : Nat.Coprime j (p ^ 2) then ((ZMod.unitOfCoprime j h)⁻¹ : (ZMod (p ^ 2))ˣ) else 0

private lemma mul_invModSq {p j : ℕ} (hp : p.Prime) (hj1 : 1 ≤ j) (hjp : j < p) :
    (j : ZMod (p ^ 2)) * invModSq p j = 1 := by
  have hcop : Nat.Coprime j (p ^ 2) :=
    ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hjp)).symm).pow_right 2
  unfold invModSq
  split_ifs
  rw [← ZMod.coe_unitOfCoprime j hcop, ← Units.val_mul, mul_inv_cancel, Units.val_one]

private def harmModSq (p i : ℕ) : ZMod (p ^ 2) :=
  ∑ j ∈ Finset.Icc 1 i, invModSq p j

private lemma harmModSq_succ (p i : ℕ) :
    harmModSq p (i + 1) = harmModSq p i + invModSq p (i + 1) := by
  unfold harmModSq; rw [finset_Icc_succ, Finset.sum_insert (by simp)]; ring

private lemma zmod_prime_sq_zero (p : ℕ) : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

private lemma choose_pred_zmod_prime_sq {p : ℕ} (hp : p.Prime) :
    ∀ i : ℕ, i < p →
      ((p - 1).choose i : ZMod (p ^ 2)) =
        (-1 : ZMod (p ^ 2)) ^ i * (1 - (p : ZMod (p ^ 2)) * harmModSq p i)
  | 0, _ => by simp [harmModSq]
  | i + 1, hi => by
    have ih := choose_pred_zmod_prime_sq hp i (by omega)
    have hz := congrArg (Nat.cast (R := ZMod (p ^ 2))) (Nat.choose_succ_right_eq (p - 1) i)
    have hsub : ((p - 1 - i : ℕ) : ZMod (p ^ 2)) =
        (p : ZMod (p ^ 2)) - ((i : ZMod (p ^ 2)) + 1) := by
      rw [show p - 1 - i = p - (i + 1) by omega, zmod_sub_nat (by omega)]; push_cast; rfl
    have hinv := mul_invModSq hp (by omega : 1 ≤ i + 1) hi
    push_cast at hz hinv
    rw [hsub, ih] at hz
    have hstep := congrArg (· * invModSq p (i + 1)) hz
    rw [harmModSq_succ, pow_succ (-1 : ZMod (p ^ 2))]
    linear_combination
      hstep - ((p - 1).choose (i + 1) : ZMod (p ^ 2)) * hinv -
      ((-1 : ZMod (p ^ 2)) ^ i * (1 - (p : ZMod (p ^ 2)) * harmModSq p i)) * hinv -
      ((-1 : ZMod (p ^ 2)) ^ i * harmModSq p i * invModSq p (i + 1)) * zmod_prime_sq_zero p

private lemma prime_dvd_choose_pred_of_gt {p m : ℕ} (hp : p.Prime)
    (hm1 : p ≤ m) (hm2 : m ≤ 2 * p - 2) : p ∣ m.choose (p - 1) := by
  have hp2 : 2 ≤ p := hp.two_le
  have : Fact p.Prime := ⟨hp⟩
  have hlucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := m) (k := p - 1)
  have hmod1 : m % p = m - p := by
    conv_lhs => rw [show m = m - p + p by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hlt : m % p < (p - 1) % p := by rw [hmod1, Nat.mod_eq_of_lt (by omega)]; omega
  rw [Nat.choose_eq_zero_of_lt hlt, zero_mul] at hlucas
  exact Nat.dvd_of_mod_eq_zero hlucas

private lemma aperyDoubleSum_pred_eq_sum_pow_four {p : ℕ} (hp : p.Prime) :
    (aperyDoubleSum (p - 1) : ZMod (p ^ 2)) =
      ∑ i ∈ Finset.range p, ((p - 1).choose i : ZMod (p ^ 2)) ^ 4 := by
  have hp2 : 2 ≤ p := hp.two_le
  rw [aperyDoubleSum_apply, show p - 1 + 1 = p by omega]
  push_cast
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp only [Finset.mem_range] at hi
  rw [Finset.sum_eq_single (p - 1 - i)]
  · rw [show i + (p - 1 - i) = p - 1 by omega, Nat.choose_self,
      Nat.choose_symm (by omega : i ≤ p - 1)]
    push_cast; ring
  · intro j hj hne
    simp only [Finset.mem_range] at hj
    by_cases hlt : i + j < p - 1
    · rw [Nat.choose_eq_zero_of_lt hlt]; simp
    · have hdvd := prime_dvd_choose_pred_of_gt (m := i + j) hp (by omega) (by omega)
      have hzero : ((((i + j).choose (p - 1)) ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow_of_dvd hdvd 2)
      push_cast at hzero; rw [hzero, mul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- Endpoint congruence $A_{p-1} \equiv -3 p \pmod{p^2}$ for every prime $p \ge 5$. -/
theorem aperyDoubleSum_pred_mod_prime_sq {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (aperyDoubleSum (p - 1) : ZMod (p ^ 2)) = -(3 * (p : ZMod (p ^ 2))) := by
  have hp : p.Prime := Fact.out
  have hp2 := zmod_prime_sq_zero p
  rw [aperyDoubleSum_pred_eq_sum_pow_four hp]
  have hterm (i : ℕ) (hi : i ∈ Finset.range p) :
      ((p - 1).choose i : ZMod (p ^ 2)) ^ 4 = 1 - 4 * (p : ZMod (p ^ 2)) * harmModSq p i := by
    rw [choose_pred_zmod_prime_sq hp i (Finset.mem_range.mp hi), mul_pow, ← pow_mul, mul_comm i 4,
      pow_mul, show ((-1 : ZMod (p ^ 2)) ^ 4) ^ i = 1 by norm_num, one_mul]
    linear_combination
      (6 * harmModSq p i ^ 2 - 4 * (p : ZMod (p ^ 2)) * harmModSq p i ^ 3 +
        (p : ZMod (p ^ 2)) ^ 2 * harmModSq p i ^ 4) * hp2
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  have hswap : ∑ i ∈ Finset.range p, harmModSq p i =
      ∑ j ∈ Finset.Icc 1 (p - 1), ((p - j : ℕ) : ZMod (p ^ 2)) * invModSq p j := by
    unfold harmModSq
    have h1 : ∑ i ∈ Finset.range p, ∑ j ∈ Finset.Icc 1 i, invModSq p j =
        ∑ i ∈ Finset.range p, ∑ j ∈ Finset.Icc 1 (p - 1), if j ≤ i then invModSq p j else 0 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by
        ext j; simp only [Finset.mem_Icc, Finset.mem_filter]
        have := Finset.mem_range.mp hi; omega) fun _ _ ↦ rfl
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      show (Finset.range p).filter (fun i ↦ j ≤ i) = Finset.Ico j p by
        ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega,
      Nat.card_Ico]
  have hpsum : (p : ZMod (p ^ 2)) * ∑ i ∈ Finset.range p, harmModSq p i = (p : ZMod (p ^ 2)) := by
    rw [hswap, Finset.mul_sum]
    have hterm2 (j : ℕ) (hj : j ∈ Finset.Icc 1 (p - 1)) :
        (p : ZMod (p ^ 2)) * (((p - j : ℕ) : ZMod (p ^ 2)) * invModSq p j) =
          -(p : ZMod (p ^ 2)) := by
      simp only [Finset.mem_Icc] at hj; rw [zmod_sub_nat (by omega)]
      linear_combination invModSq p j * hp2 - (p : ZMod (p ^ 2)) * mul_invModSq hp hj.1 (by omega)
    rw [Finset.sum_congr rfl hterm2, Finset.sum_const, Nat.card_Icc,
      show p - 1 + 1 - 1 = p - 1 by omega, nsmul_eq_mul, zmod_sub_nat (by omega)]
    push_cast; linear_combination -hp2
  linear_combination -4 * hpsum

/-- Integer divisibility form $p^2 \mid A_{p-1} + 3p$ for every prime $p \ge 5$. -/
theorem prime_sq_dvd_aperyDoubleSum_pred_add {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    ((p : ℤ) ^ 2) ∣ (aperyDoubleSum (p - 1) : ℤ) + 3 * (p : ℤ) := by
  have hz : (((aperyDoubleSum (p - 1) : ℤ) + 3 * (p : ℤ) : ℤ) : ZMod (p ^ 2)) = 0 := by
    push_cast; linear_combination aperyDoubleSum_pred_mod_prime_sq hp5
  simpa [Nat.cast_pow] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz

/-- Divisibility $p \mid A_{p-1}$ for every prime $p \ge 5$. -/
theorem prime_dvd_aperyDoubleSum_pred {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    p ∣ aperyDoubleSum (p - 1) := by
  have hd1 : (p : ℤ) ∣ (aperyDoubleSum (p - 1) : ℤ) + 3 * (p : ℤ) :=
    dvd_trans ⟨(p : ℤ), by ring⟩ (prime_sq_dvd_aperyDoubleSum_pred_add hp5)
  exact Int.natCast_dvd_natCast.mp (by simpa using dvd_sub hd1 (⟨3, by ring⟩ : (p : ℤ) ∣ 3 * p))

/-- Quotient congruence $(A_{p-1} / p) \equiv -3 \pmod{p}$ for every prime $p \ge 5$. -/
theorem aperyDoubleSum_pred_div_prime_zmod {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    ((aperyDoubleSum (p - 1) / p : ℕ) : ZMod p) = -3 := by
  have hcast : (aperyDoubleSum (p - 1) : ℤ) =
      (p : ℤ) * ((aperyDoubleSum (p - 1) / p : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' (prime_dvd_aperyDoubleSum_pred hp5)).symm
  rcases prime_sq_dvd_aperyDoubleSum_pred_add hp5 with ⟨k, hk⟩
  have hdiv : ((aperyDoubleSum (p - 1) / p : ℕ) : ℤ) + 3 = (p : ℤ) * k :=
    mul_left_cancel₀ (by omega : (p : ℤ) ≠ 0) (by linear_combination hk - hcast)
  have hz : ((((aperyDoubleSum (p - 1) / p : ℕ) : ℤ) + 3 : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨k, hdiv⟩
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_ofNat] at hz
  linear_combination hz

/-! ### Wronskian closed form and congruence modulo $p$ -/

/-- Wronskian $W_n = A_n C_{n+1} - A_{n+1} C_n$ of the two Apéry solutions. -/
def wronskian (n : ℕ) : ℚ := seqA n * seqC (n + 1) - seqA (n + 1) * seqC n

/-- Unapplied definitional equation for `wronskian`. -/
theorem wronskian_def :
    wronskian = fun n ↦ seqA n * seqC (n + 1) - seqA (n + 1) * seqC n := by rfl

/-- Evaluation lemma for `wronskian`. -/
@[simp]
theorem wronskian_apply (n : ℕ) :
    wronskian n = seqA n * seqC (n + 1) - seqA (n + 1) * seqC n := by rfl

/-- Initial value $W_0 = 1$. -/
theorem wronskian_zero : wronskian 0 = 1 := by
  rw [wronskian_apply, seqA_zero, seqA_one, seqC_zero, seqC_one]; norm_num

/-- First-order recurrence $W_n = \frac{a_n}{(n+1)^4} W_{n-1}$ for $n \ge 1$. -/
theorem wronskian_succ (n : ℕ) (hn : 1 ≤ n) :
    wronskian n = (recCoeffA n / ((n : ℚ) + 1) ^ 4) * wronskian (n - 1) := by
  have hne : ((n : ℚ) + 1) ^ 4 ≠ 0 := by positivity
  rw [wronskian_apply, wronskian_apply, show n - 1 + 1 = n by omega]
  field_simp
  linear_combination
    seqA n * isAperyRecurrence_seqC.apply n hn - seqC n * isAperyRecurrence_seqA.apply n hn

private lemma central_binom_succ (m : ℕ) :
    (2 * m + 2).choose (m + 1) * (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
  have h1 := Nat.add_one_mul_choose_eq (2 * m + 1) m
  rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega] at h1
  have h1z := congrArg (Nat.cast (R := ℤ)) h1
  have h2 := int_succ_mul_choose (2 * m) m
  push_cast at h1z h2
  have hz : (((2 * m + 2).choose (m + 1) * (m + 1) : ℕ) : ℤ) =
      ((2 * (2 * m + 1) * (2 * m).choose m : ℕ) : ℤ) := by
    refine mul_right_cancel₀ (by positivity : ((m : ℤ) + 1) ≠ 0) ?_
    push_cast; linear_combination -(m + 1) * h1z - (2 * m + 2) * h2
  exact_mod_cast hz

private lemma four_choose_two_succ (n : ℕ) :
    (4 * (n + 1)).choose (2 * (n + 1)) * (2 * n + 2) * (2 * n + 1) =
      4 * (4 * n + 3) * (4 * n + 1) * (4 * n).choose (2 * n) := by
  have h1 := central_binom_succ (2 * n)
  have h2 := central_binom_succ (2 * n + 1)
  rw [show 2 * (2 * n) + 2 = 4 * n + 2 by omega, show 2 * (2 * n) + 1 = 4 * n + 1 by omega,
    show 2 * (2 * n) = 4 * n by omega] at h1
  rw [show 2 * (2 * n + 1) + 2 = 4 * (n + 1) by omega,
    show 2 * (2 * n + 1) + 1 = 4 * n + 3 by omega, show 2 * (2 * n + 1) = 4 * n + 2 by omega,
    show 2 * n + 1 + 1 = 2 * (n + 1) by omega] at h2
  linear_combination (2 * n + 1) * h2 + 2 * (4 * n + 3) * h1

/-- Closed form $W_n = \frac{(4n+1)\binom{4n}{2n}\binom{2n}{n}}{(n+1)^4}$ for all $n \ge 0$. -/
theorem wronskian_eq (n : ℕ) :
    wronskian n =
      ((4 * (n : ℚ) + 1) * ((4 * n).choose (2 * n) : ℚ) * ((2 * n).choose n : ℚ)) /
        ((n : ℚ) + 1) ^ 4 := by
  induction n with
  | zero => rw [wronskian_zero]; norm_num
  | succ k ih =>
    rw [wronskian_succ (k + 1) (by omega), Nat.add_sub_cancel, ih, recCoeffA_def]
    have h2 : ((2 * (k + 1)).choose (k + 1) : ℚ) =
        2 * (2 * (k : ℚ) + 1) * ((2 * k).choose k : ℚ) / ((k : ℚ) + 1) := by
      refine (eq_div_iff (by positivity)).mpr ?_
      have hc := central_binom_succ k
      rw [show 2 * k + 2 = 2 * (k + 1) by omega] at hc; exact_mod_cast hc
    have h4 : ((4 * (k + 1)).choose (2 * (k + 1)) : ℚ) =
        4 * (4 * (k : ℚ) + 3) * (4 * (k : ℚ) + 1) * ((4 * k).choose (2 * k) : ℚ) /
          ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1)) := by
      refine (eq_div_iff (by positivity)).mpr ?_
      have hc : (((4 * (k + 1)).choose (2 * (k + 1)) : ℚ)) * (2 * (k : ℚ) + 2) *
          (2 * (k : ℚ) + 1) =
          4 * (4 * (k : ℚ) + 3) * (4 * (k : ℚ) + 1) * ((4 * k).choose (2 * k) : ℚ) := by
        exact_mod_cast four_choose_two_succ k
      linear_combination hc
    rw [h2, h4]; push_cast; field_simp; ring

private lemma choose_two_pred_identity {p : ℕ} (hp : 1 ≤ p) :
    (2 * p - 1) * (2 * p - 2).choose (p - 1) = p * (2 * p - 1).choose (p - 1) := by
  have hz := int_succ_mul_choose (2 * p - 2) (p - 1)
  rw [show 2 * p - 2 + 1 = 2 * p - 1 by omega] at hz
  have hz' : ((2 * p - 1 : ℕ) : ℤ) * ((2 * p - 2).choose (p - 1) : ℤ) =
      (p : ℤ) * ((2 * p - 1).choose (p - 1) : ℤ) := by
    rw [show ((2 * p - 2 : ℕ) : ℤ) + 1 = ((2 * p - 1 : ℕ) : ℤ) by omega,
      show ((2 * p - 1 : ℕ) : ℤ) - ((p - 1 : ℕ) : ℤ) = (p : ℤ) by omega] at hz
    exact hz
  exact_mod_cast hz'

/-- Divisibility $p \mid \binom{2p-2}{p-1}$ for every prime $p$. -/
theorem prime_dvd_choose_two_pred {p : ℕ} [Fact p.Prime] :
    p ∣ (2 * p - 2).choose (p - 1) := by
  have hp : p.Prime := Fact.out
  have hcop : Nat.Coprime p (2 * p - 1) := by
    refine hp.coprime_iff_not_dvd.mpr fun h ↦ ?_
    have h1 := Nat.dvd_sub (⟨2, by ring⟩ : p ∣ 2 * p) h
    rw [show 2 * p - (2 * p - 1) = 1 by have := hp.one_le; omega] at h1
    exact hp.not_dvd_one h1
  exact hcop.dvd_of_dvd_mul_left ⟨_, choose_two_pred_identity hp.one_le⟩

/-- Quotient congruence $\frac{1}{p}\binom{2p-2}{p-1} \equiv -1 \pmod{p}$ for every prime $p$. -/
theorem choose_two_pred_div_prime_zmod {p : ℕ} [Fact p.Prime] :
    (((2 * p - 2).choose (p - 1) / p : ℕ) : ZMod p) = -1 := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hmul : (2 * p - 1) * ((2 * p - 2).choose (p - 1) / p) = (2 * p - 1).choose (p - 1) := by
    refine Nat.eq_of_mul_eq_mul_left hp.pos ?_
    linear_combination (2 * p - 1) * Nat.mul_div_cancel' (prime_dvd_choose_two_pred (p := p)) +
      choose_two_pred_identity hp.one_le
  have hlucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (p := p) (n := 2 * p - 1) (k := p - 1)
  rw [show (2 * p - 1) % p = p - 1 by
      rw [show 2 * p - 1 = p - 1 + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
    show (2 * p - 1) / p = 1 by
      rw [show 2 * p - 1 = p - 1 + 1 * p by omega, Nat.add_mul_div_right _ _ hp.pos,
        Nat.div_eq_of_lt (by omega), zero_add],
    Nat.mod_eq_of_lt (by omega : p - 1 < p), Nat.div_eq_of_lt (by omega : p - 1 < p),
    Nat.choose_self, Nat.choose_zero_right, mul_one] at hlucas
  have hch : ((2 * p - 1).choose (p - 1) : ZMod p) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hlucas
  have hcast := congrArg (Nat.cast (R := ZMod p)) hmul
  rw [Nat.cast_mul, zmod_mul_sub_nat (k := 2) (by omega), Nat.cast_one, hch] at hcast
  linear_combination -hcast

private def factBlock (p m r : ℕ) : ℕ :=
  ∏ j ∈ Finset.Icc 1 r, (m * p + j)

private lemma nat_factorial_eq_mul_pred {m : ℕ} (hm : 1 ≤ m) :
    m.factorial = m * (m - 1).factorial := by
  have h := Nat.factorial_succ (m - 1); rwa [Nat.sub_add_cancel hm] at h

private lemma factorial_add_eq_mul_factBlock (p m r : ℕ) :
    (m * p + r).factorial = (m * p).factorial * factBlock p m r := by
  induction r with
  | zero => simp [factBlock]
  | succ k ih =>
    unfold factBlock at ih ⊢
    rw [finset_Icc_succ, Finset.prod_insert (by simp), ← Nat.add_assoc, Nat.factorial_succ, ih]
    ring

private lemma factBlock_zmod (p m r : ℕ) :
    (factBlock p m r : ZMod p) = (r.factorial : ZMod p) := by
  induction r with
  | zero => simp [factBlock]
  | succ k ih =>
    unfold factBlock at ih ⊢
    rw [finset_Icc_succ, Finset.prod_insert (by simp), Nat.cast_mul, ih, Nat.factorial_succ]
    push_cast; rw [ZMod.natCast_self]; ring

private lemma choose_four_pred_fact_identity {p : ℕ} (hp5 : 5 ≤ p) :
    (4 * p - 4).choose (2 * p - 2) * ((p - 1).factorial * factBlock p 1 (p - 2)) ^ 2 =
      p * (6 * (p - 1).factorial * factBlock p 1 (p - 1) *
        factBlock p 2 (p - 1) * factBlock p 3 (p - 4)) := by
  have hp_fac := nat_factorial_eq_mul_pred (by omega : 1 ≤ p)
  have h2m2 : (2 * p - 2).factorial = p * ((p - 1).factorial * factBlock p 1 (p - 2)) := by
    have h := factorial_add_eq_mul_factBlock p 1 (p - 2)
    rw [one_mul, show p + (p - 2) = 2 * p - 2 by omega, hp_fac] at h; linarith
  have h2p : (2 * p).factorial = 2 * p ^ 2 * (p - 1).factorial * factBlock p 1 (p - 1) := by
    have h2 := factorial_add_eq_mul_factBlock p 1 (p - 1)
    rw [one_mul, show p + (p - 1) = 2 * p - 1 by omega, hp_fac] at h2
    rw [nat_factorial_eq_mul_pred (by omega : 1 ≤ 2 * p), h2]; ring
  have h3p : (3 * p).factorial =
      6 * p ^ 3 * (p - 1).factorial * factBlock p 1 (p - 1) * factBlock p 2 (p - 1) := by
    have h2 := factorial_add_eq_mul_factBlock p 2 (p - 1)
    rw [show 2 * p + (p - 1) = 3 * p - 1 by omega, h2p] at h2
    rw [nat_factorial_eq_mul_pred (by omega : 1 ≤ 3 * p), h2]; ring
  have h4m4 := factorial_add_eq_mul_factBlock p 3 (p - 4)
  rw [show 3 * p + (p - 4) = 4 * p - 4 by omega, h3p] at h4m4
  have hch := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * p - 2 ≤ 4 * p - 4)
  rw [show 4 * p - 4 - (2 * p - 2) = 2 * p - 2 by omega, h2m2, h4m4] at hch
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < p ^ 2) (by linear_combination hch)

private lemma not_prime_dvd_denom_four {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    ¬ p ∣ ((p - 1).factorial * factBlock p 1 (p - 2)) ^ 2 := by
  have hp : p.Prime := Fact.out
  intro h
  have hz : (((p - 1).factorial * factBlock p 1 (p - 2) : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (hp.dvd_of_dvd_pow h)
  rw [Nat.cast_mul, factBlock_zmod] at hz
  have hne1 : ((p - 1).factorial : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, hp.dvd_factorial]; omega
  have hne2 : ((p - 2).factorial : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, hp.dvd_factorial]; omega
  exact mul_ne_zero hne1 hne2 hz

/-- Divisibility $p \mid \binom{4p-4}{2p-2}$ for every prime $p \ge 5$. -/
theorem prime_dvd_choose_four_pred {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    p ∣ (4 * p - 4).choose (2 * p - 2) := by
  have hp : p.Prime := Fact.out
  have hcop : Nat.Coprime p (((p - 1).factorial * factBlock p 1 (p - 2)) ^ 2) :=
    hp.coprime_iff_not_dvd.mpr (not_prime_dvd_denom_four hp5)
  exact hcop.dvd_of_dvd_mul_right ⟨_, choose_four_pred_fact_identity hp5⟩

/-- Quotient congruence $\frac{1}{p}\binom{4p-4}{2p-2} \equiv -1 \pmod{p}$ for every prime
$p \ge 5$. -/
theorem choose_four_pred_div_prime_zmod {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (((4 * p - 4).choose (2 * p - 2) / p : ℕ) : ZMod p) = -1 := by
  have hp : p.Prime := Fact.out
  have hmul :
      ((4 * p - 4).choose (2 * p - 2) / p) * ((p - 1).factorial * factBlock p 1 (p - 2)) ^ 2 =
        6 * (p - 1).factorial * factBlock p 1 (p - 1) *
          factBlock p 2 (p - 1) * factBlock p 3 (p - 4) := by
    refine Nat.eq_of_mul_eq_mul_left hp.pos ?_
    linear_combination ((p - 1).factorial * factBlock p 1 (p - 2)) ^ 2 *
      Nat.mul_div_cancel' (prime_dvd_choose_four_pred hp5) + choose_four_pred_fact_identity hp5
  have hcast := congrArg (Nat.cast (R := ZMod p)) hmul
  have hdne : ((((p - 1).factorial * factBlock p 1 (p - 2)) ^ 2 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact not_prime_dvd_denom_four hp5
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, factBlock_zmod] at hcast hdne
  have hfac1 : ((p - 1).factorial : ZMod p) = -((p - 2).factorial : ZMod p) := by
    rw [nat_factorial_eq_mul_pred (by omega : 1 ≤ p - 1), show p - 1 - 1 = p - 2 by omega,
      Nat.cast_mul, show p - 1 = 1 * p - 1 by omega, zmod_mul_sub_nat (by omega)]
    push_cast; ring
  have hfac2 : ((p - 2).factorial : ZMod p) = 6 * ((p - 4).factorial : ZMod p) := by
    rw [nat_factorial_eq_mul_pred (by omega : 1 ≤ p - 2), show p - 2 - 1 = p - 3 by omega,
      nat_factorial_eq_mul_pred (by omega : 1 ≤ p - 3), show p - 3 - 1 = p - 4 by omega,
      Nat.cast_mul, Nat.cast_mul, show p - 2 = 1 * p - 2 by omega,
      show p - 3 = 1 * p - 3 by omega, zmod_mul_sub_nat (by omega), zmod_mul_sub_nat (by omega)]
    push_cast; ring
  rw [hfac1, hfac2] at hcast hdne
  exact mul_right_cancel₀ hdne (by linear_combination hcast)

/-- Natural-number representation of $p^2 W_{p-1}$ for every prime $p \ge 5$. -/
theorem prime_sq_mul_wronskian_pred_eq_nat {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (p : ℚ) ^ 2 * wronskian (p - 1) =
      (((4 * p - 3) * ((4 * p - 4).choose (2 * p - 2) / p) *
        ((2 * p - 2).choose (p - 1) / p) : ℕ) : ℚ) := by
  have hpne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [wronskian_eq (p - 1)]
  have hden : ((p - 1 : ℕ) : ℚ) + 1 = (p : ℚ) := by exact_mod_cast (by omega : p - 1 + 1 = p)
  have h4p3 : 4 * ((p - 1 : ℕ) : ℚ) + 1 = ((4 * p - 3 : ℕ) : ℚ) := by
    exact_mod_cast (by omega : 4 * (p - 1) + 1 = 4 * p - 3)
  have hd2 : ((2 * p - 2).choose (p - 1) : ℚ) =
      (p : ℚ) * (((2 * p - 2).choose (p - 1) / p : ℕ) : ℚ) := by
    exact_mod_cast (Nat.mul_div_cancel' (prime_dvd_choose_two_pred (p := p))).symm
  have hd4 : ((4 * p - 4).choose (2 * p - 2) : ℚ) =
      (p : ℚ) * (((4 * p - 4).choose (2 * p - 2) / p : ℕ) : ℚ) := by
    exact_mod_cast (Nat.mul_div_cancel' (prime_dvd_choose_four_pred hp5)).symm
  rw [hden, h4p3, show 4 * (p - 1) = 4 * p - 4 by omega,
    show 2 * (p - 1) = 2 * p - 2 by omega, hd4, hd2]
  push_cast; field_simp

/-- Endpoint Wronskian congruence $p^2 W_{p-1} \equiv -3 \pmod{p}$ for every prime $p \ge 5$. -/
theorem prime_sq_mul_wronskian_pred_zmod {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (((p : ℚ) ^ 2 * wronskian (p - 1) : ℚ) : ZMod p) = -3 := by
  rw [prime_sq_mul_wronskian_pred_eq_nat hp5, Rat.cast_natCast]
  push_cast
  rw [choose_four_pred_div_prime_zmod hp5, choose_two_pred_div_prime_zmod,
    zmod_mul_sub_nat (k := 4) (by omega)]
  norm_num

end Papers.arxiv_2609_18271
