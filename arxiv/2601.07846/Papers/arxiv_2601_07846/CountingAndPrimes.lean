module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John TM Campbell, "Patterned Numbers: A
   Novel Number Classification with Structural and Quantum Algebraic Perspectives",
   arXiv:2601.07846 (v1), https://arxiv.org/abs/2601.07846. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07846.Defs
public import PaperLib.NumberTheory.RestrictedDigits.Basic
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

/-!
# Patterned Numbers: Enumeration, Primes, Composites, and Number-Line Jumps

This module formalizes Sections 4–7 and 9.2 of Campbell (2026), *Patterned Numbers: A Novel Number
Classification with Structural and Quantum Algebraic Perspectives* (`arXiv:2601.07846v1`), under
standard Lean axioms.

## Main declarations

* Concrete examples (`isPatterned_12`, `isPatterned_24`, `isPatterned_36`, `isPatterned_42`,
  `dvd_36_of_6`, `dvd_42_of_2`).
* Category counts in `{1, ..., 100}` (`filter_isPatterned_Icc_1_9`,
  `filter_isPatterned_Icc_10_19`, `endingInOne20To99`, `eleven_mem_Icc_10_19_and_not_endingInOne`,
  `paperTensDvd19`).
* Exact enumeration up to `100` (`patternedUpTo100`, `filter_isPatterned_Icc_100`,
  `patternedCount_100`, `patternedCount_99`, `patternedDensity_100`, `paperUnitsDvdList`,
  `paperUnitsDvdList_overlap_card`, `patternedUpTo100_eq_repaired_paper_lists`), together with
  disproofs of the erroneous count `72`, list length `26`, density `0.72`, and non-patterned
  entries `54, 56, 87`, plus the `10` omitted patterned numbers `omittedPatterned100`.
* Primes vs. composites (`patternedPrimes100`, `filter_prime_isPatterned_100`,
  `patternedComposites100_card`, `infinite_patterned_composites`).
* Characterization of patterned primes (`isPatterned_iff_of_prime`,
  `not_isPatterned_of_prime_gt_nine_of_omitsDigit`, `not_isPatterned_iff_of_prime_gt_nine`,
  `nonPatternedPrimes100`, `filter_prime_not_isPatterned_100`, `prime_not_isPatterned_23`,
  `patternedPrimes100_lt_nonPatternedPrimes100`).
* Number-line shape diagram jump sequence (`numberLineJumpList`,
  `numberLineJumpList_pairwise_lt`, `isPatterned_of_mem_numberLineJumpList`,
  `mem_Icc_of_mem_numberLineJumpList`).

## Source correspondence

* `main.tex:98-114` (Section 4, Steps 3b–3c examples): `isPatterned_12`, `isPatterned_24`,
  `isPatterned_36`, `dvd_36_of_6`, `dvd_42_of_2`, `isPatterned_42`.
* `main.tex:69-135` (Section 4, Steps 2–4 category counts): `filter_isPatterned_Icc_1_9`,
  `card_filter_isPatterned_Icc_1_9`, `filter_isPatterned_Icc_10_19`,
  `card_filter_isPatterned_Icc_10_19`, `endingInOne20To99`, `filter_mod_ten_eq_one_Icc_20_99`,
  `endingInOne20To99_card`, `isPatterned_of_mem_endingInOne20To99`,
  `eleven_mem_Icc_10_19_and_not_endingInOne`, `paperTensDvd19`, `paperTensDvd19_card`,
  `isPatterned_of_mem_paperTensDvd19`.
* `main.tex:60, 115-134, 146-154` (Section 4 & Section 5, exact enumeration, disproofs, and
  repair): `patternedUpTo100`, `filter_isPatterned_Icc_100`, `patternedCount_100`,
  `patternedCount_99`, `patternedCount_100_ne_72`, `patternedCount_99_ne_72`,
  `not_isPatterned_54`, `not_isPatterned_56`, `not_isPatterned_87`, `omittedPatterned100`,
  `isPatterned_of_mem_omittedPatterned100`, `paperUnitsDvdList`, `paperUnitsDvdList_length`,
  `paperUnitsDvdList_overlap_card`, `patternedUpTo100_eq_repaired_paper_lists`,
  `patternedDensity_100`, `patternedDensity_100_eq_decimal`, `patternedDensity_100_ne`.
* `main.tex:161-183` (Section 6, Primes vs. Composites): `patternedPrimes100`,
  `filter_prime_isPatterned_100`, `patternedPrimes100_card`, `patternedComposites100_card`,
  `patternedPrimes100_lt_patternedComposites100`, `infinite_patterned_composites`,
  `patternedPrimes100_lt_nonPatternedPrimes100`.
* `main.tex:708-725` (Section 9.2, Characterization of Patterned Primes):
  `isPatterned_iff_of_prime`, `not_isPatterned_of_prime_gt_nine_of_omitsDigit`,
  `not_isPatterned_iff_of_prime_gt_nine`, `nonPatternedPrimes100`,
  `filter_prime_not_isPatterned_100`, `prime_not_isPatterned_23`.
* `main.tex:184-214` (Section 7, Number-Line Shape Diagrams): `numberLineJumpList`,
  `numberLineJumpList_pairwise_lt`, `isPatterned_of_mem_numberLineJumpList`,
  `mem_Icc_of_mem_numberLineJumpList`.

-/

public section

namespace Papers.arxiv_2601_07846

open Finset

private lemma filter_Icc_eq_toFinset_of_bool {a N : ℕ} {P : ℕ → Prop} [DecidablePred P]
    {b : ℕ → Bool} {L : List ℕ} (hbp : ∀ n, b n = true ↔ P n)
    (hdec : (List.range (N + 1)).filter (fun n ↦ decide (a ≤ n) && b n) = L) :
    (Finset.Icc a N).filter P = L.toFinset := by
  ext n
  rw [← hdec]
  simp only [Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset, List.mem_filter,
    List.mem_range, Nat.lt_succ_iff, Bool.and_eq_true, decide_eq_true_eq, hbp]
  tauto

/-! ### 1. Concrete Two-Digit Examples -/

/-- The integer `12` is patterned (tens digit `1` divides `12`). -/
theorem isPatterned_12 : IsPatterned 12 :=
  isPatterned_of_Icc_10_19 (by decide) (by decide)

/-- The integer `24` is patterned (`2 ∣ 4`, so the tens digit `2` divides `24`). -/
theorem isPatterned_24 : IsPatterned 24 :=
  (isPatterned_twoDigit_summary_iff (a := 2) (b := 4)
    (by decide) (by decide) (by decide)).mpr (Or.inl (by decide))

/-- The integer `36` is patterned (`3 ∣ 6`, so the tens digit `3` divides `36`). -/
theorem isPatterned_36 : IsPatterned 36 :=
  (isPatterned_twoDigit_summary_iff (a := 3) (b := 6)
    (by decide) (by decide) (by decide)).mpr (Or.inl (by decide))

/-- The units digit `6` divides `36`. -/
theorem dvd_36_of_6 : 6 ∣ 36 := by decide

/-- The units digit `2` divides `42`. -/
theorem dvd_42_of_2 : 2 ∣ 42 := by decide

/-- The integer `42` is patterned via units-digit divisibility `2 ∣ 42`. -/
theorem isPatterned_42 : IsPatterned 42 :=
  (isPatterned_twoDigit_summary_iff (a := 4) (b := 2)
    (by decide) (by decide) (by decide)).mpr (Or.inr dvd_42_of_2)

/-! ### 2. Single-Digit and Category Counts -/

/-- Every integer in `{1, ..., 9}` is patterned. -/
theorem filter_isPatterned_Icc_1_9 :
    (Finset.Icc 1 9).filter IsPatterned = Finset.Icc 1 9 := by
  refine Finset.filter_eq_self.mpr fun n hn ↦ ?_
  rw [Finset.mem_Icc] at hn
  exact isPatterned_of_le_nine hn.1 hn.2

/-- There are `9` patterned numbers in `{1, ..., 9}`. -/
theorem card_filter_isPatterned_Icc_1_9 :
    ((Finset.Icc 1 9).filter IsPatterned).card = 9 := by
  rw [filter_isPatterned_Icc_1_9]
  simp

/-- Every integer in `{10, ..., 19}` is patterned. -/
theorem filter_isPatterned_Icc_10_19 :
    (Finset.Icc 10 19).filter IsPatterned = Finset.Icc 10 19 := by
  refine Finset.filter_eq_self.mpr fun n hn ↦ ?_
  rw [Finset.mem_Icc] at hn
  exact isPatterned_of_Icc_10_19 hn.1 hn.2

/-- There are `10` patterned numbers in `{10, ..., 19}`. -/
theorem card_filter_isPatterned_Icc_10_19 :
    ((Finset.Icc 10 19).filter IsPatterned).card = 10 := by
  rw [filter_isPatterned_Icc_10_19]
  simp

/-- The two-digit numbers in `{20, ..., 99}` with units digit `1`. -/
def endingInOne20To99 : Finset ℕ :=
  {21, 31, 41, 51, 61, 71, 81, 91}

/-- Definitional equality for `endingInOne20To99`. -/
theorem endingInOne20To99_def :
    endingInOne20To99 = {21, 31, 41, 51, 61, 71, 81, 91} := by rfl

/-- Exact identification of integers in `{20, ..., 99}` ending in `1`. -/
theorem filter_mod_ten_eq_one_Icc_20_99 :
    (Finset.Icc 20 99).filter (fun n ↦ n % 10 = 1) = endingInOne20To99 := by
  have h : (List.range 100).filter (fun n ↦ decide (20 ≤ n) && decide (n % 10 = 1)) =
      [21, 31, 41, 51, 61, 71, 81, 91] := by decide
  rw [filter_Icc_eq_toFinset_of_bool (b := fun n ↦ decide (n % 10 = 1))
    (fun _ ↦ Iff.of_eq decide_eq_true_eq) h, endingInOne20To99_def]
  simp only [List.toFinset_cons, List.toFinset_nil, Finset.insert_empty]

/-- There are `8` integers in `{20, ..., 99}` ending in `1`. -/
theorem endingInOne20To99_card : endingInOne20To99.card = 8 := by
  rw [endingInOne20To99_def]
  decide

/-- Every element of `endingInOne20To99` is patterned. -/
theorem isPatterned_of_mem_endingInOne20To99 {n : ℕ} (hn : n ∈ endingInOne20To99) :
    IsPatterned n := by
  rw [← filter_mod_ten_eq_one_Icc_20_99, Finset.mem_filter] at hn
  exact isPatterned_of_mod_ten_eq_one hn.2

/-- Note that `11` already lies in `{10, ..., 19}` and is excluded from `endingInOne20To99`. -/
theorem eleven_mem_Icc_10_19_and_not_endingInOne :
    11 ∈ Finset.Icc 10 19 ∧ 11 % 10 = 1 ∧ 11 ∉ endingInOne20To99 := by
  rw [endingInOne20To99_def]
  decide

/-- The `19` two-digit multiples listed under tens-digit divisibility in the source category. -/
def paperTensDvd19 : Finset ℕ :=
  {20, 22, 24, 30, 33, 36, 40, 44, 48, 50, 55, 60, 66, 70, 77, 80, 88, 90, 99}

/-- Definitional equality for `paperTensDvd19`. -/
theorem paperTensDvd19_def :
    paperTensDvd19 =
      {20, 22, 24, 30, 33, 36, 40, 44, 48, 50, 55, 60, 66, 70, 77, 80, 88, 90, 99} := by rfl

/-- The finset `paperTensDvd19` has cardinality `19`. -/
theorem paperTensDvd19_card : paperTensDvd19.card = 19 := by
  rw [paperTensDvd19_def]
  decide

/-- Every number in `paperTensDvd19` is patterned via tens-digit divisibility. -/
theorem isPatterned_of_mem_paperTensDvd19 {n : ℕ} (hn : n ∈ paperTensDvd19) :
    IsPatterned n := by
  have hcond :
      ∀ m ∈ paperTensDvd19, 1 ≤ m / 10 ∧ m / 10 ≤ 9 ∧ m % 10 ≤ 9 ∧ (m / 10) ∣ (m % 10) := by
    rw [paperTensDvd19_def]
    decide
  obtain ⟨ha1, ha9, hb, hdvd⟩ := hcond n hn
  have hsplit : 10 * (n / 10) + n % 10 = n := Nat.div_add_mod n 10
  rw [← hsplit]
  exact (isPatterned_twoDigit_summary_iff ha1 ha9 hb).mpr (Or.inl hdvd)

/-! ### 3. Exact Enumeration up to 100 and Errata Disproofs -/

private def patternedUpTo100List : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25,
   26, 28, 30, 31, 32, 33, 35, 36, 39, 40, 41, 42, 44, 45, 48, 50, 51, 52, 55, 60, 61, 62,
   63, 64, 65, 66, 70, 71, 72, 75, 77, 80, 81, 82, 84, 85, 88, 90, 91, 92, 93, 95, 96, 99,
   100]

/-- The exact finset of all `69` patterned natural numbers in `{1, ..., 100}`. -/
def patternedUpTo100 : Finset ℕ :=
  {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26,
   28, 30, 31, 32, 33, 35, 36, 39, 40, 41, 42, 44, 45, 48, 50, 51, 52, 55, 60, 61, 62, 63, 64,
   65, 66, 70, 71, 72, 75, 77, 80, 81, 82, 84, 85, 88, 90, 91, 92, 93, 95, 96, 99, 100}

/-- Definitional equality for `patternedUpTo100`. -/
theorem patternedUpTo100_def :
    patternedUpTo100 =
      {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25,
       26, 28, 30, 31, 32, 33, 35, 36, 39, 40, 41, 42, 44, 45, 48, 50, 51, 52, 55, 60, 61, 62,
       63, 64, 65, 66, 70, 71, 72, 75, 77, 80, 81, 82, 84, 85, 88, 90, 91, 92, 93, 95, 96, 99,
       100} := by rfl

private lemma patternedUpTo100List_toFinset :
    patternedUpTo100List.toFinset = patternedUpTo100 := by
  rw [patternedUpTo100List, patternedUpTo100_def]
  simp only [List.toFinset_cons, List.toFinset_nil, Finset.insert_empty]

private lemma filter_range_101_isPatternedBool :
    (List.range 101).filter (fun n ↦ decide (1 ≤ n) && isPatternedBool n) =
      patternedUpTo100List := by
  decide

private lemma patternedUpTo100List_nodup : patternedUpTo100List.Nodup := by
  rw [← filter_range_101_isPatternedBool]
  exact List.nodup_range.filter _

/-- Exact characterization of patterned numbers in `{1, ..., 100}`. -/
theorem filter_isPatterned_Icc_100 :
    (Finset.Icc 1 100).filter IsPatterned = patternedUpTo100 := by
  rw [← patternedUpTo100List_toFinset]
  exact filter_Icc_eq_toFinset_of_bool (b := isPatternedBool)
    (fun _ ↦ isPatternedBool_eq_true_iff) filter_range_101_isPatternedBool

/-- There are exactly `69` patterned numbers in `{1, ..., 100}`. -/
theorem patternedUpTo100_card : patternedUpTo100.card = 69 := by
  rw [← patternedUpTo100List_toFinset, List.toFinset_card_of_nodup patternedUpTo100List_nodup]
  decide

/-- The repaired patterned count at `100` is `patternedCount 100 = 69`. -/
theorem patternedCount_100 : patternedCount 100 = 69 := by
  rw [patternedCount_def, filter_isPatterned_Icc_100, patternedUpTo100_card]

/-- The patterned count at `99` is `patternedCount 99 = 68`. -/
theorem patternedCount_99 : patternedCount 99 = 68 := by
  have hfilter : (Finset.Icc 1 99).filter IsPatterned = patternedUpTo100.erase 100 := by
    rw [← filter_isPatterned_Icc_100]
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_erase]
    constructor
    · rintro ⟨⟨h1, h99⟩, hpat⟩
      exact ⟨by omega, ⟨h1, by omega⟩, hpat⟩
    · rintro ⟨hne, ⟨h1, h100⟩, hpat⟩
      exact ⟨⟨h1, by omega⟩, hpat⟩
  have h100 : 100 ∈ patternedUpTo100 := by
    rw [← patternedUpTo100List_toFinset, List.mem_toFinset]
    decide
  rw [patternedCount_def, hfilter, Finset.card_erase_of_mem h100, patternedUpTo100_card]

/-- Disproof of the claimed count `72` at `N = 100`. -/
theorem patternedCount_100_ne_72 : patternedCount 100 ≠ 72 := by
  rw [patternedCount_100]
  decide

/-- Disproof of the claimed count `72` at `N = 99`. -/
theorem patternedCount_99_ne_72 : patternedCount 99 ≠ 72 := by
  rw [patternedCount_99]
  decide

/-- Disproof of the claimed patternedness of `54`. -/
theorem not_isPatterned_54 : ¬ IsPatterned 54 := by
  rw [← isPatternedBool_eq_true_iff]
  decide

/-- Disproof of the claimed patternedness of `56`. -/
theorem not_isPatterned_56 : ¬ IsPatterned 56 := by
  rw [← isPatternedBool_eq_true_iff]
  decide

/-- Disproof of the claimed patternedness of `87`. -/
theorem not_isPatterned_87 : ¬ IsPatterned 87 := by
  rw [← isPatternedBool_eq_true_iff]
  decide

/-- The `10` patterned numbers up to `100` omitted from the source enumeration. -/
def omittedPatterned100 : Finset ℕ :=
  {25, 26, 42, 62, 64, 82, 85, 93, 95, 100}

/-- Definitional equality for `omittedPatterned100`. -/
theorem omittedPatterned100_def :
    omittedPatterned100 = {25, 26, 42, 62, 64, 82, 85, 93, 95, 100} := by rfl

/-- The finset `omittedPatterned100` has cardinality `10`. -/
theorem omittedPatterned100_card : omittedPatterned100.card = 10 := by
  rw [omittedPatterned100_def]
  decide

/-- All `10` numbers in `omittedPatterned100` are genuinely patterned. -/
theorem isPatterned_of_mem_omittedPatterned100 {n : ℕ} (hn : n ∈ omittedPatterned100) :
    IsPatterned n := by
  rw [← isPatternedBool_eq_true_iff]
  have hall : ∀ m ∈ omittedPatterned100, isPatternedBool m = true := by
    rw [omittedPatterned100_def]
    decide
  exact hall n hn

/-- The repaired empirical density at `N = 100` is `69 / 100`. -/
theorem patternedDensity_100 : patternedDensity 100 = (69 : ℝ) / 100 := by
  rw [patternedDensity_def, patternedCount_100]
  norm_num

/-- Decimal form of `patternedDensity 100 = 0.69`. -/
theorem patternedDensity_100_eq_decimal : patternedDensity 100 = (0.69 : ℝ) := by
  rw [patternedDensity_100]
  norm_num

/-- Disproof of the claimed empirical density `0.72` at `N = 100`. -/
theorem patternedDensity_100_ne : patternedDensity 100 ≠ (0.72 : ℝ) := by
  rw [patternedDensity_100]
  norm_num

/-- The exact `25`-element units-digit divisibility list (mislabeled as `26` items in the source
enumeration). -/
def paperUnitsDvdList : List ℕ :=
  [12, 15, 18, 14, 16, 21, 28, 32, 35, 39, 45, 48, 52, 54, 56, 63, 65, 72, 75, 81, 84, 87, 91,
   92, 96]

/-- Definitional equality for `paperUnitsDvdList`. -/
theorem paperUnitsDvdList_def :
    paperUnitsDvdList =
      [12, 15, 18, 14, 16, 21, 28, 32, 35, 39, 45, 48, 52, 54, 56, 63, 65, 72, 75, 81, 84, 87, 91,
       92, 96] := by rfl

/-- The units-digit divisibility list `paperUnitsDvdList` has length `25`, not `26`. -/
theorem paperUnitsDvdList_length : paperUnitsDvdList.length = 25 := by
  rw [paperUnitsDvdList_def]
  decide

private def paperCat1234List : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
   21, 31, 41, 51, 61, 71, 81, 91,
   20, 22, 24, 30, 33, 36, 40, 44, 48, 50, 55, 60, 66, 70, 77, 80, 88, 90, 99]

private lemma mem_paperCat1234List_iff (n : ℕ) :
    n ∈ paperCat1234List ↔
      n ∈ (Finset.Icc 1 19 ∪ endingInOne20To99 ∪ paperTensDvd19) := by
  rw [paperCat1234List, endingInOne20To99_def, paperTensDvd19_def]
  simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton,
    List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- The union of the first four source categories (`1..19`, `endingInOne20To99`, `paperTensDvd19`)
together with `paperUnitsDvdList` has `9` duplicates already counted in the earlier categories. -/
theorem paperUnitsDvdList_overlap_card :
    ((Finset.Icc 1 19 ∪ endingInOne20To99 ∪ paperTensDvd19) ∩
      paperUnitsDvdList.toFinset).card = 9 := by
  let dup : List ℕ := [12, 14, 15, 16, 18, 21, 48, 81, 91]
  have hsub :
      (Finset.Icc 1 19 ∪ endingInOne20To99 ∪ paperTensDvd19) ∩ paperUnitsDvdList.toFinset =
        dup.toFinset := by
    ext n
    rw [Finset.mem_inter, ← mem_paperCat1234List_iff, List.mem_toFinset, List.mem_toFinset]
    have hcheck :
        (List.range 101).filter (fun m ↦ decide (m ∈ paperCat1234List) &&
          decide (m ∈ paperUnitsDvdList)) = dup := by
      rw [paperCat1234List, paperUnitsDvdList_def]
      decide
    constructor
    · rintro ⟨h1, h2⟩
      have hle : n < 101 := by
        rw [paperUnitsDvdList_def] at h2
        have hall : ∀ m ∈ [12, 15, 18, 14, 16, 21, 28, 32, 35, 39, 45, 48, 52, 54, 56, 63, 65,
            72, 75, 81, 84, 87, 91, 92, 96], m < 101 := by decide
        exact hall n h2
      have hmem : n ∈ (List.range 101).filter
          (fun m ↦ decide (m ∈ paperCat1234List) && decide (m ∈ paperUnitsDvdList)) :=
        List.mem_filter.mpr ⟨List.mem_range.mpr hle, by simp [h1, h2]⟩
      rwa [hcheck] at hmem
    · intro hmem
      rw [← hcheck, List.mem_filter] at hmem
      simpa using hmem.2
  rw [hsub]
  have hnd : dup.Nodup := by decide
  rw [List.toFinset_card_of_nodup hnd]
  decide

/-- Exact account of the five category lists up to `100`: removing `{54, 56, 87}` and adjoining
`omittedPatterned100` to the union of all five lists recovers `patternedUpTo100`, while no element
of `omittedPatterned100` appears in the five lists. -/
theorem patternedUpTo100_eq_repaired_paper_lists :
    ((Finset.Icc 1 19 ∪ endingInOne20To99 ∪ paperTensDvd19 ∪ paperUnitsDvdList.toFinset) \
      {54, 56, 87}) ∪ omittedPatterned100 = patternedUpTo100 ∧
    patternedUpTo100 \
      (Finset.Icc 1 19 ∪ endingInOne20To99 ∪ paperTensDvd19 ∪ paperUnitsDvdList.toFinset) =
      omittedPatterned100 := by
  let bad : List ℕ := [54, 56, 87]
  let omitL : List ℕ := [25, 26, 42, 62, 64, 82, 85, 93, 95, 100]
  have hbound : ∀ n, n ∈ paperCat1234List ∨ n ∈ paperUnitsDvdList ∨ n ∈ omitL → n < 101 := by
    intro n hn
    rcases hn with h | h | h
    · have hall : ∀ m ∈ paperCat1234List, m < 101 := by rw [paperCat1234List]; decide
      exact hall n h
    · have hall : ∀ m ∈ paperUnitsDvdList, m < 101 := by rw [paperUnitsDvdList_def]; decide
      exact hall n h
    · have hall : ∀ m ∈ omitL, m < 101 := by decide
      exact hall n h
  have hpart1 :
      (List.range 101).filter (fun m ↦
          ((decide (m ∈ paperCat1234List) || decide (m ∈ paperUnitsDvdList)) &&
            !decide (m ∈ bad)) || decide (m ∈ omitL)) =
        patternedUpTo100List := by
    rw [paperCat1234List, paperUnitsDvdList_def, patternedUpTo100List]
    decide
  have hpart2 :
      (List.range 101).filter (fun m ↦
          decide (m ∈ patternedUpTo100List) &&
            !(decide (m ∈ paperCat1234List) || decide (m ∈ paperUnitsDvdList))) =
        omitL := by
    rw [paperCat1234List, paperUnitsDvdList_def, patternedUpTo100List]
    decide
  have heq_bad : ({54, 56, 87} : Finset ℕ) = bad.toFinset := by
    ext m; simp [bad]
  have heq_omit : omittedPatterned100 = omitL.toFinset := by
    rw [omittedPatterned100_def]; ext m; simp [omitL]
  constructor
  · ext n
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_union, ← mem_paperCat1234List_iff,
      List.mem_toFinset, heq_bad, List.mem_toFinset, heq_omit, List.mem_toFinset,
      ← patternedUpTo100List_toFinset, List.mem_toFinset, ← hpart1, List.mem_filter,
      List.mem_range]
    constructor
    · rintro (⟨h12, hbad⟩ | homit)
      · exact ⟨hbound n (h12.imp id Or.inl), by simp [h12, hbad]⟩
      · exact ⟨hbound n (Or.inr (Or.inr homit)), by simp [homit]⟩
    · rintro ⟨-, hm⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq] at hm
      exact hm
  · ext n
    rw [Finset.mem_sdiff, ← patternedUpTo100List_toFinset, List.mem_toFinset, Finset.mem_union,
      ← mem_paperCat1234List_iff, List.mem_toFinset, heq_omit, List.mem_toFinset, ← hpart2,
      List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨hpat, hnot⟩
      push Not at hnot
      have hlt : n < 101 := by
        rw [patternedUpTo100List] at hpat
        have hall : ∀ m ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
            20, 21, 22, 24, 25, 26, 28, 30, 31, 32, 33, 35, 36, 39, 40, 41, 42, 44, 45, 48, 50,
            51, 52, 55, 60, 61, 62, 63, 64, 65, 66, 70, 71, 72, 75, 77, 80, 81, 82, 84, 85, 88,
            90, 91, 92, 93, 95, 96, 99, 100], m < 101 := by decide
        exact hall n hpat
      exact ⟨hlt, by simp [hpat, hnot.1, hnot.2]⟩
    · rintro ⟨-, hm⟩
      simpa using hm

/-! ### 4. Primes vs. Composites -/

/-- The `12` patterned prime numbers up to `100`. -/
def patternedPrimes100 : Finset ℕ :=
  {2, 3, 5, 7, 11, 13, 17, 19, 31, 41, 61, 71}

/-- Definitional equality for `patternedPrimes100`. -/
theorem patternedPrimes100_def :
    patternedPrimes100 = {2, 3, 5, 7, 11, 13, 17, 19, 31, 41, 61, 71} := by rfl

/-- Exact identification of patterned primes in `{1, ..., 100}`. -/
theorem filter_prime_isPatterned_100 :
    (Finset.Icc 1 100).filter (fun p ↦ p.Prime ∧ IsPatterned p) = patternedPrimes100 := by
  have h :
      (List.range 101).filter (fun p ↦ decide (1 ≤ p) && (decide p.Prime && isPatternedBool p)) =
        [2, 3, 5, 7, 11, 13, 17, 19, 31, 41, 61, 71] := by decide
  rw [filter_Icc_eq_toFinset_of_bool (b := fun p ↦ decide p.Prime && isPatternedBool p)
    (fun p ↦ by simp only [Bool.and_eq_true, decide_eq_true_eq, isPatternedBool_eq_true_iff]) h,
    patternedPrimes100_def]
  simp only [List.toFinset_cons, List.toFinset_nil, Finset.insert_empty]

/-- The finset `patternedPrimes100` has cardinality `12`. -/
theorem patternedPrimes100_card : patternedPrimes100.card = 12 := by
  rw [patternedPrimes100_def]
  decide

/-- There are `12` patterned primes in `{1, ..., 100}`. -/
theorem card_filter_prime_isPatterned_100 :
    ((Finset.Icc 1 100).filter (fun p ↦ p.Prime ∧ IsPatterned p)).card = 12 := by
  rw [filter_prime_isPatterned_100, patternedPrimes100_card]

/-- There are `56` composite patterned numbers in `{1, ..., 100}` (leaving `1`, plus `12` primes,
plus `56` composites, totaling `69`). -/
theorem patternedComposites100_card :
    ((Finset.Icc 1 100).filter (fun n ↦ IsPatterned n ∧ ¬ n.Prime ∧ 1 < n)).card = 56 := by
  let S := (Finset.Icc 1 100).filter IsPatterned
  let P := (Finset.Icc 1 100).filter (fun p ↦ p.Prime ∧ IsPatterned p)
  have h1S : 1 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩,
      isPatterned_of_le_nine le_rfl (by decide)⟩
  have hS_card : S.card = 69 := by
    dsimp only [S]
    rw [filter_isPatterned_Icc_100, patternedUpTo100_card]
  have hSerase_card : (S.erase 1).card = 68 := by
    rw [Finset.card_erase_of_mem h1S, hS_card]
  have hP_card : P.card = 12 := card_filter_prime_isPatterned_100
  have hsub : P ⊆ S.erase 1 := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp
    exact Finset.mem_erase.mpr
      ⟨hp.2.1.ne_one, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hp.1, hp.2.2⟩⟩
  have heq :
      (Finset.Icc 1 100).filter (fun n ↦ IsPatterned n ∧ ¬ n.Prime ∧ 1 < n) =
        (S.erase 1) \ P := by
    ext n
    simp only [S, P, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hn, hpat, hnp, h1n⟩
      exact ⟨⟨h1n.ne', hn, hpat⟩, fun hmem ↦ hnp hmem.2.1⟩
    · rintro ⟨⟨hne, hn, hpat⟩, hnot⟩
      refine ⟨hn, hpat, ?_, Nat.lt_of_le_of_ne hn.1 hne.symm⟩
      intro hp
      exact hnot ⟨hn, hp, hpat⟩
  rw [heq, Finset.card_sdiff_of_subset hsub, hSerase_card, hP_card]

/-- Most patterned numbers up to `100` are composite (`12 < 56`). -/
theorem patternedPrimes100_lt_patternedComposites100 :
    ((Finset.Icc 1 100).filter (fun p ↦ p.Prime ∧ IsPatterned p)).card <
      ((Finset.Icc 1 100).filter (fun n ↦ IsPatterned n ∧ ¬ n.Prime ∧ 1 < n)).card := by
  rw [card_filter_prime_isPatterned_100, patternedComposites100_card]
  decide

/-- There are infinitely many composite patterned numbers (witnessed by `10 * (k + 1) + 2`). -/
theorem infinite_patterned_composites :
    {n : ℕ | IsPatterned n ∧ ¬ n.Prime ∧ 1 < n}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 10 * (k + 1) + 2) ?_ ?_
  · intro a b hab
    dsimp only at hab
    omega
  · intro k
    have hpos : 0 < 10 * (k + 1) + 2 := by omega
    have hmod : (10 * (k + 1) + 2) % 10 = 2 := by omega
    have hpat : IsPatterned (10 * (k + 1) + 2) := by
      refine (isPatterned_iff_exists_digit_dvd hpos).mpr ⟨2, ?_, ⟨5 * (k + 1) + 1, by omega⟩⟩
      rw [Nat.digits_def' (by decide) hpos, hmod]
      simp
    have hnotprime : ¬ (10 * (k + 1) + 2).Prime := by
      have hmul : 10 * (k + 1) + 2 = 2 * (5 * (k + 1) + 1) := by omega
      rw [hmul]
      exact Nat.not_prime_mul (by decide) (by omega)
    exact ⟨hpat, hnotprime, by omega⟩

/-! ### 5. Characterization of Patterned Primes -/

/-- Characterization of patterned primes: a prime `p` is patterned in base `10` if and only if
`p ≤ 9` or `1` appears as a decimal digit of `p`. -/
theorem isPatterned_iff_of_prime {p : ℕ} (hp : p.Prime) :
    IsPatterned p ↔ p ≤ 9 ∨ 1 ∈ Nat.digits 10 p := by
  constructor
  · intro hpat
    obtain ⟨d, hd⟩ := isPatterned_iff_divisors_inter_digits_nonempty.mp hpat
    rw [Finset.mem_inter, hp.divisors, List.mem_toFinset] at hd
    rcases hd with ⟨hd_div, hd_dig⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd_div
    rcases hd_div with rfl | rfl
    · exact Or.inr hd_dig
    · exact Or.inl (Nat.lt_succ_iff.mp (Nat.digits_lt_base (by decide) hd_dig))
  · rintro (hle | h1)
    · exact isPatterned_of_le_nine hp.one_le hle
    · exact isPatterned_of_one_mem_digits hp.pos h1

/-- Any prime `p > 9` omitting the decimal digit `1` fails to be patterned. -/
theorem not_isPatterned_of_prime_gt_nine_of_omitsDigit {p : ℕ} (hp : p.Prime) (h9 : 9 < p)
    (h1 : Nat.OmitsDigit 10 1 p) : ¬ IsPatterned p := by
  rw [isPatterned_iff_of_prime hp, not_or]
  exact ⟨Nat.not_le.mpr h9, Nat.omitsDigit_iff.mp h1⟩

/-- For a prime `p > 9`, failing to be patterned is equivalent to omitting decimal digit `1`. -/
theorem not_isPatterned_iff_of_prime_gt_nine {p : ℕ} (hp : p.Prime) (h9 : 9 < p) :
    ¬ IsPatterned p ↔ Nat.OmitsDigit 10 1 p := by
  rw [isPatterned_iff_of_prime hp, not_or, Nat.omitsDigit_iff]
  exact and_iff_right (Nat.not_le.mpr h9)

/-- The `13` non-patterned prime numbers up to `100`. -/
def nonPatternedPrimes100 : Finset ℕ :=
  {23, 29, 37, 43, 47, 53, 59, 67, 73, 79, 83, 89, 97}

/-- Definitional equality for `nonPatternedPrimes100`. -/
theorem nonPatternedPrimes100_def :
    nonPatternedPrimes100 = {23, 29, 37, 43, 47, 53, 59, 67, 73, 79, 83, 89, 97} := by rfl

/-- The finset `nonPatternedPrimes100` has cardinality `13`. -/
theorem nonPatternedPrimes100_card : nonPatternedPrimes100.card = 13 := by
  rw [nonPatternedPrimes100_def]
  decide

/-- Exact identification of non-patterned primes in `{1, ..., 100}`. -/
theorem filter_prime_not_isPatterned_100 :
    (Finset.Icc 1 100).filter (fun p ↦ p.Prime ∧ ¬ IsPatterned p) = nonPatternedPrimes100 := by
  have h :
      (List.range 101).filter (fun p ↦ decide (1 ≤ p) && (decide p.Prime && !isPatternedBool p)) =
        [23, 29, 37, 43, 47, 53, 59, 67, 73, 79, 83, 89, 97] := by decide
  rw [filter_Icc_eq_toFinset_of_bool (b := fun p ↦ decide p.Prime && !isPatternedBool p)
    (fun p ↦ by
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        decide_eq_true_eq, isPatternedBool_eq_true_iff]) h,
    nonPatternedPrimes100_def]
  simp only [List.toFinset_cons, List.toFinset_nil, Finset.insert_empty]

/-- Concrete prime gap example: `23` is prime and not patterned. -/
theorem prime_not_isPatterned_23 : Nat.Prime 23 ∧ ¬ IsPatterned 23 := by
  refine ⟨by decide, not_isPatterned_of_prime_gt_nine_of_omitsDigit (by decide) (by decide) ?_⟩
  decide

/-- Among primes up to `100`, more primes are non-patterned (`13`) than patterned (`12`). -/
theorem patternedPrimes100_lt_nonPatternedPrimes100 :
    patternedPrimes100.card < nonPatternedPrimes100.card := by
  rw [patternedPrimes100_card, nonPatternedPrimes100_card]
  decide

/-! ### 6. Number-Line Shape Diagram Jump Sequence -/

/-- The jump sequence `[1, 2, 4, 8, 11]` depicted on the number-line shape diagram. -/
def numberLineJumpList : List ℕ :=
  [1, 2, 4, 8, 11]

/-- Definitional equality for `numberLineJumpList`. -/
theorem numberLineJumpList_def : numberLineJumpList = [1, 2, 4, 8, 11] := by rfl

/-- The jump sequence `[1, 2, 4, 8, 11]` is strictly increasing. -/
theorem numberLineJumpList_pairwise_lt : numberLineJumpList.Pairwise (· < ·) := by
  rw [numberLineJumpList_def]
  decide

/-- Every node in the number-line jump sequence `[1, 2, 4, 8, 11]` is patterned. -/
theorem isPatterned_of_mem_numberLineJumpList {n : ℕ} (hn : n ∈ numberLineJumpList) :
    IsPatterned n := by
  rw [← isPatternedBool_eq_true_iff]
  have hall : ∀ m ∈ numberLineJumpList, isPatternedBool m = true := by
    rw [numberLineJumpList_def]
    decide
  exact hall n hn

/-- Every node in `numberLineJumpList` lies in `{1, ..., 11}`. -/
theorem mem_Icc_of_mem_numberLineJumpList {n : ℕ} (hn : n ∈ numberLineJumpList) :
    n ∈ Finset.Icc 1 11 := by
  have hall : ∀ m ∈ numberLineJumpList, m ∈ Finset.Icc 1 11 := by
    rw [numberLineJumpList_def]
    decide
  exact hall n hn

end Papers.arxiv_2601_07846
