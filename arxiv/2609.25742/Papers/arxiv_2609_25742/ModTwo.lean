module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sen-Peng Eu, Zai-Ting Huang, Louis Kao,
   "Zero-Run Spectra of the $(3,2)$ Raney numbers Modulo Primes", arXiv:2609.25742v1,
   https://arxiv.org/abs/2609.25742v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.RadixCarry
public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2609_25742.Prelim

import PaperLib.Data.Nat.Popcount
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# The Case `p = 2`: Parity Criterion, Admissible Sets, and Jacobsthal Complement

This module formalizes the first half of Section 3 (`\label{sec:p2}`) of Sen-Peng Eu, Zai-Ting
Huang, and Louis Kao, *Zero-Run Spectra of the $(3,2)$ Raney numbers Modulo Primes*,
`arXiv:2609.25742`, covering Fibbinary numbers, the even-Fibbinary characterization of odd
`(3, 2)`-Raney numbers, and the recursive Fibonacci/Jacobsthal structure of admissible sets `S_m`.
The zero-run lengths, records, spectrum `Z_{2,m}(y)`, and generating series are developed in
`Papers.arxiv_2609_25742.ModTwoSpectrum`.

## Main declarations

* `Papers.arxiv_2609_25742.IsFibbinary`: predicate for Fibbinary integers (no consecutive `1`
  bits in base `2`), with bitwise (`n &&& (2 * n) = 0`), recursive, digit-list, and dyadic
  splitting characterizations.
* `Papers.arxiv_2609_25742.not_two_dvd_tt_iff`, `Papers.arxiv_2609_25742.odd_tt_iff`,
  `Papers.arxiv_2609_25742.padicValNat_two_tt_eq_radixCarry`: exact parity and `2`-adic carry
  characterization showing `¬ 2 ∣ tt n ↔ Even n ∧ IsFibbinary n`.
* `Papers.arxiv_2609_25742.admissibleModTwoFinset`,
  `Papers.arxiv_2609_25742.maxAdmissibleModTwo`: the admissible set `S_m` of odd-`tt` indices
  below `2 ^ m`, its Fibonacci cardinality `Nat.fib (m + 1)`, its recursive decomposition, and
  `2 ^ m - 1 - maxAdmissibleModTwo m = Nat.jacobsthal m`.

## Source correspondence

* Section 3 (`\label{sec:p2}`), `\label{thm:mod2}`: `IsFibbinary`, `not_two_dvd_tt_iff`,
  `odd_tt_iff`, `padicValNat_two_tt_eq_radixCarry`, `linearCarryCount_two_three_one_eq`.
* `\label{thm:Jacobsthal}` (admissible sets and complement identity): `admissibleModTwoFinset`,
  `admissibleModTwoFinset_eq_union`, `card_admissibleModTwoFinset`, `maxAdmissibleModTwo`,
  `two_pow_sub_one_sub_maxAdmissibleModTwo`.
-/

@[expose] public section

namespace Papers.arxiv_2609_25742

open Finset Nat

private lemma zmod_two_cast_eq_zero_iff (k : ℕ) : (k : ZMod 2) = 0 ↔ 2 ∣ k :=
  CharP.cast_eq_zero_iff (ZMod 2) 2 k

private lemma even_two_pow {k : ℕ} (hk : 1 ≤ k) : Even (2 ^ k) := by
  rw [← Nat.sub_add_cancel hk, pow_succ']
  exact even_two_mul _

private lemma two_pow_eq_add_two_pow {k : ℕ} (hk : 1 ≤ k) :
    2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
  conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ', two_mul]

private lemma zmod_two_tt_eq_zero_of_dvd {n : ℕ} (h : 2 ∣ tt n) : (tt n : ZMod 2) = 0 :=
  (zmod_two_cast_eq_zero_iff (tt n)).mpr h

private lemma zmod_two_tt_ne_zero_of_not_dvd {n : ℕ} (h : ¬ 2 ∣ tt n) : (tt n : ZMod 2) ≠ 0 := by
  rwa [ne_eq, zmod_two_cast_eq_zero_iff]

/-! ### Fibbinary Numbers -/

/-- A natural number `n` is *Fibbinary* if its binary expansion contains no consecutive `1`s. -/
def IsFibbinary (n : ℕ) : Prop :=
  ∀ i : ℕ, ¬ (n.testBit i = true ∧ n.testBit (i + 1) = true)

/-- Definitional expansion of `IsFibbinary`. -/
theorem isFibbinary_def (n : ℕ) :
    IsFibbinary n ↔ ∀ i : ℕ, ¬ (n.testBit i = true ∧ n.testBit (i + 1) = true) :=
  Iff.rfl

private lemma testBit_two_mul_zero (n : ℕ) : (2 * n).testBit 0 = false := by
  change (Nat.bit false n).testBit 0 = false
  exact Nat.testBit_bit_zero false n

private lemma testBit_two_mul_succ (n i : ℕ) : (2 * n).testBit (i + 1) = n.testBit i := by
  change (Nat.bit false n).testBit (i + 1) = n.testBit i
  exact Nat.testBit_bit_succ i false n

private lemma testBit_two_mul_add_one_zero (n : ℕ) : (2 * n + 1).testBit 0 = true := by
  change (Nat.bit true n).testBit 0 = true
  exact Nat.testBit_bit_zero true n

private lemma testBit_two_mul_add_one_succ (n i : ℕ) :
    (2 * n + 1).testBit (i + 1) = n.testBit i := by
  change (Nat.bit true n).testBit (i + 1) = n.testBit i
  exact Nat.testBit_bit_succ i true n

/-- Bitwise characterization of Fibbinary numbers: `IsFibbinary n ↔ n &&& (2 * n) = 0`. -/
theorem isFibbinary_iff_and_eq_zero (n : ℕ) : IsFibbinary n ↔ n &&& (2 * n) = 0 := by
  rw [isFibbinary_def, Nat.eq_iff_testBit_eq]
  constructor
  · intro h j
    rw [Nat.testBit_land, Nat.zero_testBit]
    rcases j with _ | i
    · rw [testBit_two_mul_zero, Bool.and_false]
    · rw [testBit_two_mul_succ]
      have hi := h i
      cases hni : n.testBit i <;> cases hns : n.testBit (i + 1) <;> simp_all
  · intro h i hpair
    have hj := h (i + 1)
    rw [Nat.testBit_land, testBit_two_mul_succ, Nat.zero_testBit, hpair.1, hpair.2] at hj
    simp at hj

/-- Decidability instance for `IsFibbinary`. -/
instance instDecidablePredIsFibbinary : DecidablePred IsFibbinary :=
  fun n ↦ decidable_of_iff (n &&& (2 * n) = 0) (isFibbinary_iff_and_eq_zero n).symm

/-- `0` is Fibbinary. -/
@[simp]
theorem isFibbinary_zero : IsFibbinary 0 := by
  rw [isFibbinary_iff_and_eq_zero]
  simp

/-- `1` is Fibbinary. -/
@[simp]
theorem isFibbinary_one : IsFibbinary 1 := by
  rw [isFibbinary_iff_and_eq_zero]
  decide

/-- Doubling a natural number preserves the Fibbinary property. -/
@[simp, grind =]
theorem isFibbinary_two_mul_iff (n : ℕ) : IsFibbinary (2 * n) ↔ IsFibbinary n := by
  simp only [isFibbinary_def]
  constructor
  · intro h i hpair
    exact h (i + 1) ⟨by simpa [testBit_two_mul_succ] using hpair.1,
      by simpa [testBit_two_mul_succ] using hpair.2⟩
  · intro h i hpair
    rcases i with _ | j
    · have hz := hpair.1
      rw [testBit_two_mul_zero] at hz
      cases hz
    · rw [testBit_two_mul_succ, testBit_two_mul_succ] at hpair
      exact h j hpair

/-- `2 * n + 1` is Fibbinary if and only if `n` is even and Fibbinary. -/
theorem isFibbinary_two_mul_add_one_iff (n : ℕ) :
    IsFibbinary (2 * n + 1) ↔ Even n ∧ IsFibbinary n := by
  simp only [isFibbinary_def]
  constructor
  · intro h
    refine ⟨?_, fun i hpair ↦ h (i + 1) ?_⟩
    · have h0 := h 0
      rw [testBit_two_mul_add_one_zero, testBit_two_mul_add_one_succ] at h0
      rw [Nat.even_iff, Nat.mod_two_eq_zero_iff_testBit_zero]
      cases hbit : n.testBit 0
      · rfl
      · exact False.elim (h0 ⟨rfl, hbit⟩)
    · rwa [testBit_two_mul_add_one_succ, testBit_two_mul_add_one_succ]
  · rintro ⟨heven, hfib⟩ i hpair
    rcases i with _ | j
    · rw [testBit_two_mul_add_one_succ] at hpair
      have hbit0 : n.testBit 0 = false :=
        Nat.mod_two_eq_zero_iff_testBit_zero.mp (Nat.even_iff.mp heven)
      rw [hbit0] at hpair
      exact Bool.false_ne_true hpair.2
    · rw [testBit_two_mul_add_one_succ, testBit_two_mul_add_one_succ] at hpair
      exact hfib j hpair

/-- `4 * n + 1` is Fibbinary if and only if `n` is Fibbinary. -/
@[simp, grind =]
theorem isFibbinary_four_mul_add_one_iff (n : ℕ) : IsFibbinary (4 * n + 1) ↔ IsFibbinary n := by
  rw [show 4 * n + 1 = 2 * (2 * n) + 1 by omega, isFibbinary_two_mul_add_one_iff,
    isFibbinary_two_mul_iff]
  simp

/-- No integer of the form `4 * n + 3` is Fibbinary. -/
@[simp]
theorem not_isFibbinary_four_mul_add_three (n : ℕ) : ¬ IsFibbinary (4 * n + 3) := by
  rw [show 4 * n + 3 = 2 * (2 * n + 1) + 1 by omega, isFibbinary_two_mul_add_one_iff]
  rintro ⟨heven, _⟩
  exact Nat.not_even_two_mul_add_one n heven

/-- Every power of `2` is Fibbinary. -/
@[simp]
theorem isFibbinary_two_pow (k : ℕ) : IsFibbinary (2 ^ k) := by
  rw [isFibbinary_def]
  intro i hpair
  simp only [Nat.testBit_two_pow, decide_eq_true_eq] at hpair
  omega

private lemma testBit_two_pow_add_lt {k n j : ℕ} (hn : n < 2 ^ k) :
    (2 ^ k + n).testBit j = (decide (j = k) || n.testBit j) := by
  have hdisj : 2 ^ k &&& n = 0 := by
    rw [Nat.eq_iff_testBit_eq]
    intro i
    rw [Nat.testBit_land, Nat.zero_testBit, Nat.testBit_two_pow]
    by_cases hik : k = i
    · subst hik
      rw [Nat.testBit_eq_false_of_lt hn, Bool.and_false]
    · simp [hik]
  simp [Nat.add_eq_lor_iff.mpr hdisj, Nat.testBit_two_pow, eq_comm]

private lemma lt_two_pow_of_lt_two_pow_succ_of_testBit_false {k n : ℕ}
    (hn : n < 2 ^ (k + 1)) (hbit : n.testBit k = false) : n < 2 ^ k := by
  by_contra hle
  have hge : 2 ^ k ≤ n := le_of_not_gt hle
  have hdiv : n / 2 ^ k = 1 := by
    have h1 : 1 ≤ n / 2 ^ k := Nat.div_pos hge (Nat.two_pow_pos k)
    have h2 : n / 2 ^ k < 2 := Nat.div_lt_of_lt_mul (by simpa [pow_succ] using hn)
    omega
  have ht : n.testBit k = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
    simp
  rw [ht] at hbit
  cases hbit

/-- Dyadic block characterization: for `1 ≤ k` and `n < 2 ^ k`, `2 ^ k + n` is Fibbinary if and
only if `n < 2 ^ (k - 1)` and `n` is Fibbinary. -/
theorem isFibbinary_two_pow_add_iff {k n : ℕ} (hk : 1 ≤ k) (hn : n < 2 ^ k) :
    IsFibbinary (2 ^ k + n) ↔ n < 2 ^ (k - 1) ∧ IsFibbinary n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel]
  constructor
  · intro h
    have hm_false : n.testBit m = false := by
      by_contra hm_ne
      have hm_true : n.testBit m = true := Bool.eq_true_of_not_eq_false hm_ne
      have hbad := h m
      rw [testBit_two_pow_add_lt hn, testBit_two_pow_add_lt hn] at hbad
      simp [hm_true] at hbad
    refine ⟨lt_two_pow_of_lt_two_pow_succ_of_testBit_false hn hm_false, fun i hpair ↦ ?_⟩
    have hi := h i
    rw [testBit_two_pow_add_lt hn, testBit_two_pow_add_lt hn] at hi
    exact hi ⟨by simp [hpair.1], by simp [hpair.2]⟩
  · rintro ⟨hnm, hfib⟩ i hpair
    rw [testBit_two_pow_add_lt hn, testBit_two_pow_add_lt hn] at hpair
    have hfalse1 : ∀ j ≥ m, n.testBit j = false := fun j hj ↦
      Nat.testBit_eq_false_of_lt (hnm.trans_le (Nat.pow_le_pow_right (by omega) hj))
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hpair
    rcases hpair with ⟨rfl | hn1, hm2 | hn2⟩
    · omega
    · have h0 := hfalse1 (m + 1 + 1) (by omega)
      rw [h0] at hn2
      cases hn2
    · have : i = m := by omega
      subst this
      have h0 := hfalse1 i le_rfl
      rw [h0] at hn1
      cases hn1
    · exact hfib i ⟨hn1, hn2⟩

private lemma isChain_no_adj_ones_cons_zero {L : List ℕ} :
    (0 :: L).IsChain (fun a b ↦ ¬ (a = 1 ∧ b = 1)) ↔
      L.IsChain (fun a b ↦ ¬ (a = 1 ∧ b = 1)) := by
  cases L with
  | nil => simp
  | cons d L' => rw [List.isChain_cons_cons]; simp

private lemma isChain_no_adj_ones_cons_one {L : List ℕ} :
    (1 :: L).IsChain (fun a b ↦ ¬ (a = 1 ∧ b = 1)) ↔
      (∀ d ∈ L.head?, d ≠ 1) ∧ L.IsChain (fun a b ↦ ¬ (a = 1 ∧ b = 1)) := by
  cases L with
  | nil => simp
  | cons d L' => rw [List.isChain_cons_cons]; simp

/-- Digit-list characterization: `n` is Fibbinary if and only if its little-endian binary expansion
`Nat.digits 2 n` contains no adjacent `1` digits. -/
theorem isFibbinary_iff_digits (n : ℕ) :
    IsFibbinary n ↔ (Nat.digits 2 n).IsChain (fun a b ↦ ¬ (a = 1 ∧ b = 1)) := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n h ih =>
    cases b <;> simp only [Nat.bit, Bool.cond_false, Bool.cond_true]
    · have hn0 : n ≠ 0 := fun h0 ↦ Bool.false_ne_true (h h0)
      rw [isFibbinary_two_mul_iff, ih, show 2 * n = 0 + 2 * n by omega,
        Nat.digits_add 2 one_lt_two 0 n (by decide) (Or.inr hn0),
        isChain_no_adj_ones_cons_zero]
    · rw [isFibbinary_two_mul_add_one_iff, ih, show 2 * n + 1 = 1 + 2 * n by omega,
        Nat.digits_add 2 one_lt_two 1 n (by decide) (Or.inl one_ne_zero),
        isChain_no_adj_ones_cons_one]
      refine and_congr_left fun _ ↦ ?_
      cases hn : n with
      | zero => simp
      | succ k =>
        rw [Nat.digits_def' one_lt_two (by omega)]
        simp only [List.head?_cons, Option.mem_some_iff, forall_eq', ne_eq]
        rw [Nat.even_iff, ← hn]
        have hlt : n % 2 < 2 := Nat.mod_lt n (by decide)
        omega

/-- Indexed digit-list characterization: `n` is Fibbinary if and only if no two adjacent entries
of `Nat.digits 2 n` are both `1`. -/
theorem isFibbinary_iff_digits_getElem (n : ℕ) :
    IsFibbinary n ↔
      ∀ i (hi : i + 1 < (Nat.digits 2 n).length),
        ¬ ((Nat.digits 2 n)[i] = 1 ∧ (Nat.digits 2 n)[i + 1] = 1) := by
  rw [isFibbinary_iff_digits, List.isChain_iff_getElem]

/-! ### Parity Characterization of `\mathcal{TT}_n` -/

/-- Exact `2`-adic valuation carry formula: `padicValNat 2 (tt n)` equals the number of base-`2`
carries in the addition `2 * n + (n + 1)`. -/
theorem padicValNat_two_tt_eq_radixCarry (n : ℕ) :
    padicValNat 2 (tt n) = Nat.radixCarry 2 (2 * n) (n + 1) := by
  have h1 := sub_one_mul_padicValNat_tt_add_sum_digits Nat.prime_two n
  have h2 := Nat.sub_one_mul_radixCarry_add_sum_digits_add 2 (2 * n) (n + 1)
  have hpop2n1 : (Nat.digits 2 (2 * n + 1)).sum = (Nat.digits 2 n).sum + 1 := by
    rw [← Nat.popcount_eq_sum_digits_two, Nat.popcount_two_mul_add_one,
      Nat.popcount_eq_sum_digits_two]
  have hpop2n : (Nat.digits 2 (2 * n)).sum = (Nat.digits 2 n).sum := by
    rw [← Nat.popcount_eq_sum_digits_two, Nat.popcount_two_mul, Nat.popcount_eq_sum_digits_two]
  rw [show 2 * n + (n + 1) = 3 * n + 1 by omega, hpop2n] at h2
  rw [hpop2n1] at h1
  omega

/-- Carry-splitting identity from the proof of the `p = 2` parity criterion:
`c_2(3n + 1) = s_2(n) + c_2(n + 1) + radixCarry 2 (2n) (n + 1)`. -/
theorem linearCarryCount_two_three_one_eq (n : ℕ) :
    linearCarryCount 2 3 1 n =
      (Nat.digits 2 n).sum + linearCarryCount 2 1 1 n + Nat.radixCarry 2 (2 * n) (n + 1) := by
  have hcarry := padicValNat_tt_add_carry Nat.prime_two n
  have h21 : linearCarryCount 2 2 1 n = (Nat.digits 2 n).sum :=
    linearCarryCount_base_mul_add (by decide) (by decide) n
  have hval := padicValNat_two_tt_eq_radixCarry n
  omega

/-- Bitwise carry-free criterion for `¬ 2 ∣ tt n`: `(2 * n) &&& (n + 1) = 0`. -/
theorem not_two_dvd_tt_iff_land_eq_zero (n : ℕ) :
    ¬ 2 ∣ tt n ↔ (2 * n) &&& (n + 1) = 0 := by
  rw [not_dvd_tt_iff_carry Nat.prime_two, linearCarryCount_two_three_one_eq,
    linearCarryCount_base_mul_add (by decide) (by decide)]
  constructor
  · intro heq
    have hcf : Nat.IsCarryFree 2 (2 * n) (n + 1) := Nat.isCarryFree_iff.mpr ⟨by decide, by omega⟩
    have hadd := (Nat.isCarryFree_iff_sum_digits_add_eq (by decide)).mp hcf
    rw [← Nat.popcount_eq_sum_digits_two, ← Nat.popcount_eq_sum_digits_two,
      ← Nat.popcount_eq_sum_digits_two] at hadd
    exact Nat.popcount_add_eq_iff_land_eq_zero.mp hadd
  · intro hland
    have hpop := Nat.popcount_add_eq_iff_land_eq_zero.mpr hland
    rw [Nat.popcount_eq_sum_digits_two, Nat.popcount_eq_sum_digits_two,
      Nat.popcount_eq_sum_digits_two] at hpop
    have hcf := (Nat.isCarryFree_iff_sum_digits_add_eq (by decide)).mpr hpop
    have hzero : Nat.radixCarry 2 (2 * n) (n + 1) = 0 := (Nat.isCarryFree_iff.mp hcf).2
    omega

private lemma two_mul_land_succ_ne_zero_of_odd :
    ∀ n : ℕ, Odd n → (2 * n) &&& (n + 1) ≠ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro ⟨k, rfl⟩
    have hmul : (2 * (2 * k + 1)) &&& (2 * k + 1 + 1) =
        2 * ((2 * k + 1) &&& (k + 1)) := by
      change (Nat.bit false (2 * k + 1)) &&& (Nat.bit false (k + 1)) =
        Nat.bit false ((2 * k + 1) &&& (k + 1))
      rw [Nat.land_bit, Bool.and_self]
    rw [hmul]
    suffices hne : (2 * k + 1) &&& (k + 1) ≠ 0 by omega
    rcases Nat.even_or_odd k with heven | hodd_k
    · have hbit0 : ((2 * k + 1) &&& (k + 1)).testBit 0 = true := by
        rw [Nat.testBit_land, testBit_two_mul_add_one_zero]
        obtain ⟨m, rfl⟩ := heven
        rw [show m + m + 1 = 2 * m + 1 by omega, testBit_two_mul_add_one_zero]
        rfl
      intro hz
      rw [hz, Nat.zero_testBit] at hbit0
      cases hbit0
    · have hih := ih k (by omega) hodd_k
      intro hz
      apply hih
      rw [Nat.eq_iff_testBit_eq]
      intro i
      rw [Nat.zero_testBit, Nat.testBit_land]
      rcases i with _ | j
      · rw [testBit_two_mul_zero, Bool.false_and]
      · have hji := congrArg (fun x ↦ x.testBit (j + 1)) hz
        rw [Nat.testBit_land, Nat.zero_testBit] at hji
        rwa [testBit_two_mul_add_one_succ, ← testBit_two_mul_succ] at hji

/-- Bitwise equivalence `(2 * n) &&& (n + 1) = 0 ↔ Even n ∧ IsFibbinary n`. -/
theorem two_mul_land_succ_eq_zero_iff (n : ℕ) :
    (2 * n) &&& (n + 1) = 0 ↔ Even n ∧ IsFibbinary n := by
  constructor
  · intro h
    have heven : Even n := by
      by_contra hn
      exact two_mul_land_succ_ne_zero_of_odd n (Nat.not_even_iff_odd.mp hn) h
    refine ⟨heven, ?_⟩
    obtain ⟨k, rfl⟩ := heven
    rw [show k + k = 2 * k by omega, isFibbinary_two_mul_iff, isFibbinary_iff_and_eq_zero]
    have hbit : (2 * (2 * k)) &&& (2 * k + 1) = 2 * ((2 * k) &&& k) := by
      change (Nat.bit false (2 * k)) &&& (Nat.bit true k) = Nat.bit false ((2 * k) &&& k)
      rw [Nat.land_bit, Bool.false_and]
    rw [show k + k = 2 * k by omega, hbit] at h
    rw [Nat.land_comm]
    omega
  · rintro ⟨⟨k, rfl⟩, hfib⟩
    rw [show k + k = 2 * k by omega] at hfib ⊢
    rw [isFibbinary_two_mul_iff, isFibbinary_iff_and_eq_zero, Nat.land_comm] at hfib
    have hbit : (2 * (2 * k)) &&& (2 * k + 1) = 2 * ((2 * k) &&& k) := by
      change (Nat.bit false (2 * k)) &&& (Nat.bit true k) = Nat.bit false ((2 * k) &&& k)
      rw [Nat.land_bit, Bool.false_and]
    rw [hbit, hfib, Nat.mul_zero]

/-- Characterization of odd `(3, 2)`-Raney numbers: `¬ 2 ∣ tt n` if and only if `n` is an even
Fibbinary integer. -/
theorem not_two_dvd_tt_iff (n : ℕ) : ¬ 2 ∣ tt n ↔ Even n ∧ IsFibbinary n :=
  (not_two_dvd_tt_iff_land_eq_zero n).trans (two_mul_land_succ_eq_zero_iff n)

/-- Parity characterization of `(3, 2)`-Raney numbers: `Odd (tt n) ↔ Even n ∧ IsFibbinary n`. -/
theorem odd_tt_iff (n : ℕ) : Odd (tt n) ↔ Even n ∧ IsFibbinary n := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd, not_two_dvd_tt_iff]

/-- `2`-adic valuation zero criterion: `padicValNat 2 (tt n) = 0 ↔ Even n ∧ IsFibbinary n`. -/
theorem padicValNat_two_tt_eq_zero_iff (n : ℕ) :
    padicValNat 2 (tt n) = 0 ↔ Even n ∧ IsFibbinary n := by
  rw [← not_dvd_tt_iff_padicValNat_eq_zero Nat.prime_two, not_two_dvd_tt_iff]

/-- Remainder `1` modulo `2` criterion for `tt n`. -/
theorem tt_mod_two_eq_one_iff (n : ℕ) : tt n % 2 = 1 ↔ Even n ∧ IsFibbinary n := by
  rw [← not_two_dvd_tt_iff, Nat.dvd_iff_mod_eq_zero]
  omega

/-- Remainder `0` modulo `2` criterion for `tt n`. -/
theorem tt_mod_two_eq_zero_iff (n : ℕ) : tt n % 2 = 0 ↔ Odd n ∨ ¬ IsFibbinary n := by
  rw [← Nat.dvd_iff_mod_eq_zero, ← not_iff_not, not_two_dvd_tt_iff, not_or, not_not,
    Nat.not_odd_iff_even]

/-- Nonzero criterion in `ZMod 2` for `tt n`. -/
theorem zmod_two_tt_ne_zero_iff (n : ℕ) : (tt n : ZMod 2) ≠ 0 ↔ Even n ∧ IsFibbinary n := by
  rw [ne_eq, zmod_two_cast_eq_zero_iff, not_two_dvd_tt_iff]

/-- Vanishing criterion in `ZMod 2` for `tt n`. -/
theorem zmod_two_tt_eq_zero_iff (n : ℕ) : (tt n : ZMod 2) = 0 ↔ Odd n ∨ ¬ IsFibbinary n := by
  rw [← not_iff_not, not_or, not_not, Nat.not_odd_iff_even, ← ne_eq, zmod_two_tt_ne_zero_iff]

/-- For every `1 ≤ m`, `tt (2 ^ m)` is odd (`¬ 2 ∣ tt (2 ^ m)`). -/
theorem tt_two_pow_odd {m : ℕ} (hm : 1 ≤ m) : ¬ 2 ∣ tt (2 ^ m) :=
  (not_two_dvd_tt_iff _).mpr ⟨even_two_pow hm, isFibbinary_two_pow m⟩

/-- For every `1 ≤ m`, `(tt (2 ^ m) : ZMod 2) ≠ 0`. -/
theorem zmod_two_tt_two_pow_ne_zero {m : ℕ} (hm : 1 ≤ m) : (tt (2 ^ m) : ZMod 2) ≠ 0 :=
  zmod_two_tt_ne_zero_of_not_dvd (tt_two_pow_odd hm)

/-- Every odd index `n` yields an even `(3, 2)`-Raney number `tt n`. -/
theorem tt_even_of_odd {n : ℕ} (hn : Odd n) : 2 ∣ tt n := by
  by_contra hndvd
  exact Nat.not_even_iff_odd.mpr hn ((not_two_dvd_tt_iff n).mp hndvd).1

/-- For every odd index `n`, `(tt n : ZMod 2) = 0`. -/
theorem zmod_two_tt_odd {n : ℕ} (hn : Odd n) : (tt n : ZMod 2) = 0 :=
  zmod_two_tt_eq_zero_of_dvd (tt_even_of_odd hn)

/-! ### Admissible Sets `S_m`, Recursive Decomposition, and Jacobsthal Numbers -/

/-- The admissible set `S_m` of integers `0 ≤ n < 2 ^ m` for which `tt n` is odd. -/
def admissibleModTwoFinset (m : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ m)).filter (fun n ↦ ¬ 2 ∣ tt n)

/-- Definitional expansion of `admissibleModTwoFinset`. -/
theorem admissibleModTwoFinset_def (m : ℕ) :
    admissibleModTwoFinset m = (Finset.range (2 ^ m)).filter (fun n ↦ ¬ 2 ∣ tt n) :=
  rfl

/-- Membership characterization for `admissibleModTwoFinset m`. -/
theorem mem_admissibleModTwoFinset {m n : ℕ} :
    n ∈ admissibleModTwoFinset m ↔ n < 2 ^ m ∧ ¬ 2 ∣ tt n := by
  simp [admissibleModTwoFinset_def]

/-- Even-Fibbinary membership characterization for `admissibleModTwoFinset m`. -/
theorem mem_admissibleModTwoFinset_iff {m n : ℕ} :
    n ∈ admissibleModTwoFinset m ↔ n < 2 ^ m ∧ Even n ∧ IsFibbinary n := by
  rw [mem_admissibleModTwoFinset, not_two_dvd_tt_iff]

/-- `0` always belongs to `admissibleModTwoFinset m`. -/
theorem zero_mem_admissibleModTwoFinset (m : ℕ) : 0 ∈ admissibleModTwoFinset m := by
  rw [mem_admissibleModTwoFinset, tt_zero]
  exact ⟨Nat.two_pow_pos m, by decide⟩

/-- `admissibleModTwoFinset m` is always nonempty. -/
theorem admissibleModTwoFinset_nonempty (m : ℕ) : (admissibleModTwoFinset m).Nonempty :=
  ⟨0, zero_mem_admissibleModTwoFinset m⟩

/-- Explicit base value `admissibleModTwoFinset 0 = {0}`. -/
theorem admissibleModTwoFinset_zero : admissibleModTwoFinset 0 = {0} := by
  ext n
  rw [mem_admissibleModTwoFinset, Finset.mem_singleton]
  exact ⟨fun ⟨hn, _⟩ ↦ by omega, by rintro rfl; simp⟩

/-- Explicit base value `admissibleModTwoFinset 1 = {0}`. -/
theorem admissibleModTwoFinset_one : admissibleModTwoFinset 1 = {0} := by
  ext n
  rw [mem_admissibleModTwoFinset, Finset.mem_singleton]
  constructor
  · rintro ⟨hn, hndvd⟩
    have hn2 : n < 2 := by simpa using hn
    interval_cases n
    · rfl
    · simp [tt_one] at hndvd
  · rintro rfl
    simp [tt_zero]

/-- Explicit base value `admissibleModTwoFinset 2 = {0, 2}`. -/
theorem admissibleModTwoFinset_two : admissibleModTwoFinset 2 = {0, 2} := by
  ext n
  rw [mem_admissibleModTwoFinset]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hn, hndvd⟩
    have hn4 : n < 4 := by simpa using hn
    interval_cases n
    · exact Or.inl rfl
    · simp [tt_one] at hndvd
    · exact Or.inr rfl
    · simp [tt_three] at hndvd
  · rintro (rfl | rfl) <;> simp [tt_zero, tt_two]

/-- Explicit base value `admissibleModTwoFinset 3 = {0, 2, 4}`. -/
theorem admissibleModTwoFinset_three : admissibleModTwoFinset 3 = {0, 2, 4} := by
  ext n
  rw [mem_admissibleModTwoFinset]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hn, hndvd⟩
    have hn8 : n < 8 := by simpa using hn
    interval_cases n
    · exact Or.inl rfl
    · simp [tt_one] at hndvd
    · exact Or.inr (Or.inl rfl)
    · simp [tt_three] at hndvd
    · exact Or.inr (Or.inr rfl)
    · simp [tt_five] at hndvd
    · simp [tt_six] at hndvd
    · simp [tt_seven] at hndvd
  · rintro (rfl | rfl | rfl) <;> simp [tt_zero, tt_two, tt_four]

/-- Recursive decomposition `S_m = S_{m - 1} ∪ (2 ^ (m - 1) + S_{m - 2})` for `3 ≤ m`. -/
theorem admissibleModTwoFinset_eq_union {m : ℕ} (hm : 3 ≤ m) :
    admissibleModTwoFinset m =
      admissibleModTwoFinset (m - 1) ∪
        (admissibleModTwoFinset (m - 2)).image (2 ^ (m - 1) + ·) := by
  have hm_pow := two_pow_eq_add_two_pow (by omega : 1 ≤ m)
  have hm_even := even_two_pow (by omega : 1 ≤ m - 1)
  ext n
  simp only [Finset.mem_union, Finset.mem_image, mem_admissibleModTwoFinset_iff]
  constructor
  · rintro ⟨hn, heven, hfib⟩
    rcases lt_or_ge n (2 ^ (m - 1)) with hlt | hge
    · exact Or.inl ⟨hlt, heven, hfib⟩
    · right
      set k := n - 2 ^ (m - 1)
      have hkn : 2 ^ (m - 1) + k = n := Nat.add_sub_cancel' hge
      have hk_lt : k < 2 ^ (m - 1) := by omega
      rw [← hkn] at heven hfib
      have hk_even : Even k := (Nat.even_add.mp heven).mp hm_even
      have hk_fib := (isFibbinary_two_pow_add_iff (by omega) hk_lt).mp hfib
      rw [show m - 1 - 1 = m - 2 by omega] at hk_fib
      exact ⟨k, ⟨hk_fib.1, hk_even, hk_fib.2⟩, hkn⟩
  · rintro (⟨hlt, heven, hfib⟩ | ⟨k, ⟨hk_lt, hk_even, hk_fib⟩, rfl⟩)
    · exact ⟨hlt.trans_le (by omega), heven, hfib⟩
    · have hk_lt1 : k < 2 ^ (m - 1) :=
        hk_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      refine ⟨by omega, hm_even.add hk_even, ?_⟩
      rw [isFibbinary_two_pow_add_iff (by omega) hk_lt1, show m - 1 - 1 = m - 2 by omega]
      exact ⟨hk_lt, hk_fib⟩

/-- The two blocks in `admissibleModTwoFinset_eq_union` are disjoint. -/
theorem disjoint_admissibleModTwoFinset (m : ℕ) :
    Disjoint (admissibleModTwoFinset (m - 1))
      ((admissibleModTwoFinset (m - 2)).image (2 ^ (m - 1) + ·)) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [mem_admissibleModTwoFinset] at hx1
  rw [Finset.mem_image] at hx2
  rcases hx2 with ⟨k, _, rfl⟩
  omega

/-- Exact Fibonacci count: `(admissibleModTwoFinset m).card = Nat.fib (m + 1)` for all `m`. -/
theorem card_admissibleModTwoFinset (m : ℕ) :
    (admissibleModTwoFinset m).card = Nat.fib (m + 1) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ 3 ≤ m) with rfl | rfl | rfl | hm3
    · simp [admissibleModTwoFinset_zero]
    · simp [admissibleModTwoFinset_one]
    · rw [admissibleModTwoFinset_two]
      decide
    · rw [admissibleModTwoFinset_eq_union hm3,
        Finset.card_union_of_disjoint (disjoint_admissibleModTwoFinset m),
        Finset.card_image_of_injective _ (add_right_injective _),
        ih (m - 1) (by omega), ih (m - 2) (by omega),
        show m - 1 + 1 = m by omega, show m - 2 + 1 = m - 1 by omega,
        show m + 1 = (m - 1) + 2 by omega, Nat.fib_add_two,
        show m - 1 + 1 = m by omega, Nat.add_comm]

/-- Maximum element of the admissible set `admissibleModTwoFinset m`. -/
noncomputable def maxAdmissibleModTwo (m : ℕ) : ℕ :=
  (admissibleModTwoFinset m).max' (admissibleModTwoFinset_nonempty m)

/-- Definitional expansion of `maxAdmissibleModTwo`. -/
theorem maxAdmissibleModTwo_def (m : ℕ) :
    maxAdmissibleModTwo m = (admissibleModTwoFinset m).max' (admissibleModTwoFinset_nonempty m) :=
  rfl

/-- `maxAdmissibleModTwo m` belongs to `admissibleModTwoFinset m`. -/
theorem maxAdmissibleModTwo_mem (m : ℕ) : maxAdmissibleModTwo m ∈ admissibleModTwoFinset m :=
  Finset.max'_mem (admissibleModTwoFinset m) (admissibleModTwoFinset_nonempty m)

/-- Every element of `admissibleModTwoFinset m` is at most `maxAdmissibleModTwo m`. -/
theorem le_maxAdmissibleModTwo {m n : ℕ} (hn : n ∈ admissibleModTwoFinset m) :
    n ≤ maxAdmissibleModTwo m :=
  Finset.le_max' (admissibleModTwoFinset m) n hn

/-- `maxAdmissibleModTwo m < 2 ^ m`. -/
theorem maxAdmissibleModTwo_lt (m : ℕ) : maxAdmissibleModTwo m < 2 ^ m :=
  (mem_admissibleModTwoFinset.mp (maxAdmissibleModTwo_mem m)).1

/-- `tt (maxAdmissibleModTwo m)` is odd. -/
theorem not_two_dvd_tt_maxAdmissibleModTwo (m : ℕ) : ¬ 2 ∣ tt (maxAdmissibleModTwo m) :=
  (mem_admissibleModTwoFinset.mp (maxAdmissibleModTwo_mem m)).2

/-- Base value `maxAdmissibleModTwo 0 = 0`. -/
theorem maxAdmissibleModTwo_zero : maxAdmissibleModTwo 0 = 0 := by
  apply le_antisymm
  · have h := maxAdmissibleModTwo_mem 0
    rw [admissibleModTwoFinset_zero] at h
    simpa using h
  · exact le_maxAdmissibleModTwo (zero_mem_admissibleModTwoFinset 0)

/-- Base value `maxAdmissibleModTwo 1 = 0`. -/
theorem maxAdmissibleModTwo_one : maxAdmissibleModTwo 1 = 0 := by
  apply le_antisymm
  · have h := maxAdmissibleModTwo_mem 1
    rw [admissibleModTwoFinset_one] at h
    simpa using h
  · exact le_maxAdmissibleModTwo (zero_mem_admissibleModTwoFinset 1)

/-- Base value `maxAdmissibleModTwo 2 = 2`. -/
theorem maxAdmissibleModTwo_two : maxAdmissibleModTwo 2 = 2 := by
  apply le_antisymm
  · have hmem := maxAdmissibleModTwo_mem 2
    rw [admissibleModTwoFinset_two] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  · exact le_maxAdmissibleModTwo (by rw [admissibleModTwoFinset_two]; simp)

/-- Recursive formula for the maximum admissible element:
`maxAdmissibleModTwo m = 2 ^ (m - 1) + maxAdmissibleModTwo (m - 2)` for `3 ≤ m`. -/
theorem maxAdmissibleModTwo_eq_add {m : ℕ} (hm : 3 ≤ m) :
    maxAdmissibleModTwo m = 2 ^ (m - 1) + maxAdmissibleModTwo (m - 2) := by
  apply le_antisymm
  · have hmem := maxAdmissibleModTwo_mem m
    rw [admissibleModTwoFinset_eq_union hm, Finset.mem_union, Finset.mem_image] at hmem
    rcases hmem with h1 | ⟨k, hk, hkeq⟩
    · have hlt : maxAdmissibleModTwo m < 2 ^ (m - 1) := (mem_admissibleModTwoFinset.mp h1).1
      have h0 : 2 ^ (m - 1) ≤ 2 ^ (m - 1) + maxAdmissibleModTwo (m - 2) := Nat.le_add_right _ _
      omega
    · have hle : k ≤ maxAdmissibleModTwo (m - 2) := le_maxAdmissibleModTwo hk
      omega
  · refine le_maxAdmissibleModTwo ?_
    rw [admissibleModTwoFinset_eq_union hm, Finset.mem_union, Finset.mem_image]
    exact Or.inr ⟨maxAdmissibleModTwo (m - 2), maxAdmissibleModTwo_mem (m - 2), rfl⟩

/-- Jacobsthal shift identity: `Nat.jacobsthal (k + 2) = 2 ^ k + Nat.jacobsthal k`. -/
theorem jacobsthal_add_two_eq_two_pow_add (k : ℕ) :
    Nat.jacobsthal (k + 2) = 2 ^ k + Nat.jacobsthal k := by
  have h1 := Nat.three_mul_cast_jacobsthal_eq ℤ k
  have h2 := Nat.three_mul_cast_jacobsthal_eq ℤ (k + 2)
  have hpow : (2 : ℤ) ^ (k + 2) = 4 * 2 ^ k := by ring
  have hneg : (-1 : ℤ) ^ (k + 2) = (-1 : ℤ) ^ k := by rw [pow_add]; ring
  rw [hpow, hneg] at h2
  have hz : (3 : ℤ) * (Nat.jacobsthal (k + 2) : ℤ) =
      3 * ((2 ^ k + Nat.jacobsthal k : ℕ) : ℤ) := by
    push_cast
    linarith
  omega

/-- Every Jacobsthal number with `1 ≤ m` is positive. -/
theorem jacobsthal_pos {m : ℕ} (hm : 1 ≤ m) : 0 < Nat.jacobsthal m := by
  have h := Nat.three_mul_cast_jacobsthal_eq ℤ m
  have hpow : (2 : ℤ) ≤ (2 : ℤ) ^ m := by
    have : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
    exact_mod_cast this
  rcases neg_one_pow_eq_or ℤ m with heq | heq <;> omega

/-- Strict monotonicity step for Jacobsthal numbers: `J_m < J_{m + 1}` for `2 ≤ m`. -/
theorem jacobsthal_lt_jacobsthal_succ {m : ℕ} (hm : 2 ≤ m) :
    Nat.jacobsthal m < Nat.jacobsthal (m + 1) := by
  have hrec := Nat.jacobsthal_add_two (m - 1)
  rw [show m - 1 + 2 = m + 1 by omega, show m - 1 + 1 = m by omega] at hrec
  have hpos : 0 < Nat.jacobsthal (m - 1) := jacobsthal_pos (by omega)
  omega

/-- The Jacobsthal sequence is strictly monotone on `{m : ℕ | 2 ≤ m}`. -/
theorem jacobsthal_strictMonoOn : StrictMonoOn Nat.jacobsthal (Set.Ici 2) := by
  intro a ha b hb hab
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
  have hsm : StrictMono fun n ↦ Nat.jacobsthal (n + 2) :=
    strictMono_nat_of_lt_succ fun n ↦ jacobsthal_lt_jacobsthal_succ (by omega)
  exact hsm (by omega : a' < b')

/-- The Jacobsthal sequence is monotone on `ℕ`. -/
theorem jacobsthal_mono : Monotone Nat.jacobsthal := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rcases n with _ | _ | k
  · simp
  · simp
  · exact (jacobsthal_lt_jacobsthal_succ (by omega : 2 ≤ k + 2)).le

/-- For every `m`, `Nat.jacobsthal m < 2 ^ m`. -/
theorem jacobsthal_lt_two_pow (m : ℕ) : Nat.jacobsthal m < 2 ^ m := by
  have h := Nat.three_mul_cast_jacobsthal_eq ℤ m
  have hpow : (1 : ℤ) ≤ ((2 ^ m : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
  have hcast : ((2 ^ m : ℕ) : ℤ) = (2 : ℤ) ^ m := by push_cast; rfl
  rw [← hcast] at h
  rcases neg_one_pow_eq_or ℤ m with heq | heq <;> omega

/-- Exact complement formula: `2 ^ m - 1 - maxAdmissibleModTwo m = Nat.jacobsthal m`. -/
theorem two_pow_sub_one_sub_maxAdmissibleModTwo (m : ℕ) :
    2 ^ m - 1 - maxAdmissibleModTwo m = Nat.jacobsthal m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ 3 ≤ m) with rfl | rfl | rfl | hm3
    · simp [maxAdmissibleModTwo_zero]
    · simp [maxAdmissibleModTwo_one]
    · simp [maxAdmissibleModTwo_two]
    · have hmax := maxAdmissibleModTwo_eq_add hm3
      have hih := ih (m - 2) (by omega)
      have hlt := maxAdmissibleModTwo_lt (m - 2)
      have hpow := two_pow_eq_add_two_pow (by omega : 1 ≤ m)
      have hpow1 := two_pow_eq_add_two_pow (by omega : 1 ≤ m - 1)
      rw [show m - 1 - 1 = m - 2 by omega] at hpow1
      have hjac := jacobsthal_add_two_eq_two_pow_add (m - 2)
      rw [show m - 2 + 2 = m by omega] at hjac
      omega

/-- Closed-form integer identity for `2 ^ m - 1 - max S_m`:
`3 * (2 ^ m - 1 - maxAdmissibleModTwo m : ℤ) = 2 ^ m - (-1) ^ m`. -/
theorem three_mul_cast_two_pow_sub_one_sub_maxAdmissibleModTwo (m : ℕ) :
    3 * ((2 ^ m - 1 - maxAdmissibleModTwo m : ℕ) : ℤ) = 2 ^ m - (-1) ^ m := by
  rw [two_pow_sub_one_sub_maxAdmissibleModTwo, Nat.three_mul_cast_jacobsthal_eq ℤ m]

/-! ### Benchmark Evaluations -/

example :
    IsFibbinary 0 ∧ IsFibbinary 2 ∧ ¬ IsFibbinary 3 ∧ IsFibbinary 4 ∧ ¬ IsFibbinary 6 ∧
      IsFibbinary 8 ∧ IsFibbinary 10 ∧ ¬ IsFibbinary 12 ∧ IsFibbinary 16 ∧ IsFibbinary 18 ∧
      IsFibbinary 20 := by
  decide

example :
    ([tt 0 % 2, tt 1 % 2, tt 2 % 2, tt 3 % 2, tt 4 % 2, tt 5 % 2, tt 6 % 2, tt 7 % 2,
      tt 8 % 2] : List ℕ) = [1, 0, 1, 0, 1, 0, 0, 0, 1] := by
  simp

example :
    (admissibleModTwoFinset 1).card = 1 ∧
      (admissibleModTwoFinset 2).card = 2 ∧
      (admissibleModTwoFinset 3).card = 3 ∧
      maxAdmissibleModTwo 1 = 0 ∧
      maxAdmissibleModTwo 2 = 2 ∧
      maxAdmissibleModTwo 3 = 4 := by
  refine ⟨?_, ?_, ?_, maxAdmissibleModTwo_one, maxAdmissibleModTwo_two, ?_⟩
  · rw [card_admissibleModTwoFinset]; decide
  · rw [card_admissibleModTwoFinset]; decide
  · rw [card_admissibleModTwoFinset]; decide
  · have h := maxAdmissibleModTwo_eq_add (m := 3) (by decide)
    simpa [maxAdmissibleModTwo_one] using h

end Papers.arxiv_2609_25742
