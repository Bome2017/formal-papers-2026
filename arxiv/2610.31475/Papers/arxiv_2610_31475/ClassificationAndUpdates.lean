module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William F. Klostermeyer, "Prime Nullspace
   Matrices and Even Dominating Sets", arXiv:2610.31475v3, https://arxiv.org/abs/2610.31475v3.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LightsOut.GridSpectrum
public import PaperLib.Combinatorics.SimpleGraph.LightsOut.NullspaceMatrix
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2610_31475.FastPolyVerify
public import Papers.arxiv_2610_31475.Foundations
public import Papers.arxiv_2610_31475.NullspacePrimes
public import Papers.arxiv_2610_31475.SuperNullspacePrimes

import Mathlib.Tactic.NormNum.Prime

/-!
# Small Nullspace-Primes, Super Nullspace-Primes, Section 3 Updates, and Numerical Verifications

Complete verification of all concrete nullspace-prime and super nullspace-prime classifications
from William F. Klostermeyer, *Prime Nullspace Matrices and Even Dominating Sets*
(`arXiv:2610.31475v3`, Sections 2–3), together with numerical verifications and counterexamples
for Section 2:

1. **Exhaustive nonexistence below `1000` outside `smallNullspacePrimes`**:
   `Papers.arxiv_2610_31475.not_existsNullspaceMatrix_lt_thousand_of_not_dvd`.
2. **All twelve nullspace-primes `< 1000` and `2047`**:
   `Papers.arxiv_2610_31475.isNullspacePrime_five`,
   `Papers.arxiv_2610_31475.isNullspacePrime_six`,
   `Papers.arxiv_2610_31475.isNullspacePrime_seventeen`,
   `Papers.arxiv_2610_31475.isNullspacePrime_thirtyOne`,
   `Papers.arxiv_2610_31475.isNullspacePrime_thirtyThree`,
   `Papers.arxiv_2610_31475.isNullspacePrime_oneHundredTwentySeven`,
   `Papers.arxiv_2610_31475.isNullspacePrime_oneHundredTwentyNine`,
   `Papers.arxiv_2610_31475.isNullspacePrime_oneHundredSeventyOne`,
   `Papers.arxiv_2610_31475.isNullspacePrime_twoHundredFiftySeven`,
   `Papers.arxiv_2610_31475.isNullspacePrime_fiveHundredEleven`,
   `Papers.arxiv_2610_31475.isNullspacePrime_sixHundredEightyThree`,
   `Papers.arxiv_2610_31475.isNullspacePrime_twoThousandFortySeven`, and
   `Papers.arxiv_2610_31475.nullspacePrimes_lt_thousand_iff`.
3. **Non-nullspace-primality of `513`, `2049`, and `8193`**:
   `Papers.arxiv_2610_31475.not_isNullspacePrime_513`,
   `Papers.arxiv_2610_31475.not_isNullspacePrime_2049`,
   `Papers.arxiv_2610_31475.not_isNullspacePrime_8193`.
4. **Non-super nullspace-primes (`6, 129, 171, 511, 2047`) and negative answer to Question 3**:
   `Papers.arxiv_2610_31475.not_isSuperNullspacePrime_six`,
   `Papers.arxiv_2610_31475.not_questionThree`,
   `Papers.arxiv_2610_31475.not_isSuperNullspacePrime_oneHundredTwentyNine`,
   `Papers.arxiv_2610_31475.not_isSuperNullspacePrime_oneHundredSeventyOne`,
   `Papers.arxiv_2610_31475.not_isSuperNullspacePrime_fiveHundredEleven`,
   `Papers.arxiv_2610_31475.not_isSuperNullspacePrime_twoThousandFortySeven`.
5. **The first seven super nullspace-primes (`5, 17, 31, 33, 127, 257, 683`)**:
   `Papers.arxiv_2610_31475.isSuperNullspacePrime_five`,
   `Papers.arxiv_2610_31475.isSuperNullspacePrime_seventeen`,
   `Papers.arxiv_2610_31475.isSuperNullspacePrime_thirtyOne`,
   `Papers.arxiv_2610_31475.isSuperNullspacePrime_thirtyThree`,
   `Papers.arxiv_2610_31475.isSuperNullspacePrime_oneHundredTwentySeven`,
   `Papers.arxiv_2610_31475.isSuperNullspacePrime_twoHundredFiftySeven`,
   `Papers.arxiv_2610_31475.isSuperNullspacePrime_sixHundredEightyThree`, and
   `Papers.arxiv_2610_31475.superNullspacePrimes_lt_thousand_iff`.
6. **Section 2 numerical verifications and counterexamples**:
   `Papers.arxiv_2610_31475.not_fermat_form_next_nullspacePrime_65537`,
   `Papers.arxiv_2610_31475.not_existsNullspaceMatrix_32678_sq`,
   `Papers.arxiv_2610_31475.not_isNullspacePrime_32679`, and
   `Papers.arxiv_2610_31475.not_isNullspacePrime_32769`.

## Source correspondence

* `prime2.tex` (`arXiv:2610.31475v3`, Sections 2–3): list of nullspace-primes `< 1000`,
  non-nullspace-primality of `513, 2049, 8193`, Section 3 Updates (`Question 3` answered in the
  negative; non-super nullspace-primes `6, 63, 129, 171, 511, 2047`; first seven super
  nullspace-primes `5, 17, 31, 33, 127, 257, 683`; complete list of nullspace-primes `< 1000`).

## Formalization notes

* Section 2 (`prime2.tex:173`): states that after `33` and `129`, the next smallest
  nullspace-prime of the form `2 ^ n + 1` is `65,537`, overlooking the Fermat prime
  `257 = 2 ^ 8 + 1` (`129 < 257 < 65537`), proved nullspace-prime (and super nullspace-prime) in
  `isNullspacePrime_twoHundredFiftySeven` and `not_fermat_form_next_nullspacePrime_65537`.
* Section 2 (`prime2.tex:187–188`): the active text in `prime2.tex` (v3) already correctly states
  that `32,679` is not a nullspace-prime because no `32,678 × 32,678` nullspace matrix exists
  (an earlier sentence claiming `32,679` is nullspace-prime is commented out in `prime2.tex`).
  We formally verify this in `not_existsNullspaceMatrix_32678_sq` and
  `not_isNullspacePrime_32679`, and also show that its digit-transposed neighbor
  `32,769 = 2 ^ 15 + 1` is not nullspace-prime (`not_isNullspacePrime_32769`, since `33 ∣ 32769`).
-/

@[expose] public section

open PaperLib

namespace Papers.arxiv_2610_31475

section RangeExhaustion

private theorem checkRange_2_256 : checkRangeNonDiv 2 256 8 = true := by decide
private theorem checkRange_256_384 : checkRangeNonDiv 256 384 7 = true := by decide
private theorem checkRange_384_512 : checkRangeNonDiv 384 512 7 = true := by decide
private theorem checkRange_512_600 : checkRangeNonDiv 512 600 7 = true := by decide
private theorem checkRange_600_700 : checkRangeNonDiv 600 700 7 = true := by decide
private theorem checkRange_700_800 : checkRangeNonDiv 700 800 7 = true := by decide
private theorem checkRange_800_900 : checkRangeNonDiv 800 900 7 = true := by decide
private theorem checkRange_900_1000 : checkRangeNonDiv 900 1000 7 = true := by decide

/-- No integer `n < 1000` not divisible by any element of
`smallNullspacePrimes = [5, 6, 17, 31, 33, 63, 127, 129, 171, 257, 511, 683]` admits an
`(n - 1) × (n - 1)` binary nullspace matrix over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_lt_thousand_of_not_dvd {n : ℕ} (hn : n < 1000)
    (hndvd : ∀ p ∈ smallNullspacePrimes, ¬ p ∣ n) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact Combinatorics.LightsOut.not_existsNullspaceMatrix_zero_left 0
  · rcases eq_or_ne n 1 with rfl | hn1
    · exact Combinatorics.LightsOut.not_existsNullspaceMatrix_zero_left 0
    · have h2 : 2 ≤ n := by omega
      by_cases h256 : n < 256
      · exact not_existsNullspaceMatrix_of_checkRangeNonDiv (by decide) (by decide) (by decide)
          checkRange_2_256 n h2 h256 hndvd
      · by_cases h384 : n < 384
        · exact not_existsNullspaceMatrix_of_checkRangeNonDiv (by decide) (by decide) (by decide)
            checkRange_256_384 n (by omega) h384 hndvd
        · by_cases h512 : n < 512
          · exact not_existsNullspaceMatrix_of_checkRangeNonDiv (by decide) (by decide) (by decide)
              checkRange_384_512 n (by omega) h512 hndvd
          · by_cases h600 : n < 600
            · exact not_existsNullspaceMatrix_of_checkRangeNonDiv
                (by decide) (by decide) (by decide) checkRange_512_600 n (by omega) h600 hndvd
            · by_cases h700 : n < 700
              · exact not_existsNullspaceMatrix_of_checkRangeNonDiv
                  (by decide) (by decide) (by decide) checkRange_600_700 n (by omega) h700 hndvd
              · by_cases h800 : n < 800
                · exact not_existsNullspaceMatrix_of_checkRangeNonDiv
                    (by decide) (by decide) (by decide) checkRange_700_800 n (by omega) h800 hndvd
                · by_cases h900 : n < 900
                  · exact not_existsNullspaceMatrix_of_checkRangeNonDiv
                      (by decide) (by decide) (by decide) checkRange_800_900 n (by omega) h900 hndvd
                  · exact not_existsNullspaceMatrix_of_checkRangeNonDiv
                      (by decide) (by decide) (by decide) checkRange_900_1000 n (by omega) hn hndvd

private lemma isNullspacePrime_of_properDivisors_lt_thousand {n : ℕ}
    (hex : Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1))
    (hprop : ∀ m ∈ Nat.properDivisors n,
      m < 1000 ∧ ∀ p ∈ smallNullspacePrimes, ¬ p ∣ m) :
    IsNullspacePrime n := by
  rw [isNullspacePrime_iff]
  refine ⟨hex, fun m hm hlt ↦ ?_⟩
  obtain ⟨hm_lt, hndvd⟩ := hprop m (Nat.mem_properDivisors.mpr ⟨hm, hlt⟩)
  exact not_existsNullspaceMatrix_lt_thousand_of_not_dvd hm_lt hndvd

end RangeExhaustion

section ConcreteNullspacePrimes

/-- `5` is a nullspace-prime. -/
theorem isNullspacePrime_five : IsNullspacePrime 5 :=
  isNullspacePrime_of_properDivisors_lt_thousand
    ⟨tableOneMatrix, isNullspaceMatrix_tableOneMatrix⟩ (by decide)

/-- `6` is a nullspace-prime. -/
theorem isNullspacePrime_six : IsNullspacePrime 6 :=
  isNullspacePrime_of_properDivisors_lt_thousand
    (existsNullspaceMatrix_of_testFibDiv (by decide : 2 ≤ 6) (by decide : 2 ≤ 6)
      (by decide : testFibDiv 6 6 6 = true))
    (by decide)

/-- `17` is a nullspace-prime. -/
theorem isNullspacePrime_seventeen : IsNullspacePrime 17 :=
  isNullspacePrime_of_properDivisors_lt_thousand
    (by simpa using Combinatorics.LightsOut.existsNullspaceMatrix_two_pow_sq (by decide : 4 ≤ 4))
    (by decide)

/-- `31` is a nullspace-prime. -/
theorem isNullspacePrime_thirtyOne : IsNullspacePrime 31 :=
  isNullspacePrime_of_properDivisors_lt_thousand
    (by simpa using
      Combinatorics.LightsOut.existsNullspaceMatrix_two_pow_sub_two (by decide : 4 ≤ 5))
    (by decide)

/-- `33` is a nullspace-prime. -/
theorem isNullspacePrime_thirtyThree : IsNullspacePrime 33 :=
  isNullspacePrime_of_properDivisors_lt_thousand
    (existsNullspaceMatrix_of_testFibDiv (by decide : 2 ≤ 33) (by decide : 2 ≤ 33)
      (by decide : testFibDiv 47 33 33 = true))
    (by decide)

/-- `127` is a nullspace-prime. -/
theorem isNullspacePrime_oneHundredTwentySeven : IsNullspacePrime 127 :=
  isNullspacePrime_of_properDivisors_lt_thousand
    (by simpa using
      Combinatorics.LightsOut.existsNullspaceMatrix_two_pow_sub_two (by decide : 4 ≤ 7))
    (by decide)

/-- `129` is a nullspace-prime. -/
theorem isNullspacePrime_oneHundredTwentyNine : IsNullspacePrime 129 :=
  isNullspacePrime_of_properDivisors_lt_thousand
    (existsNullspaceMatrix_of_testFibDiv (by decide : 2 ≤ 129) (by decide : 2 ≤ 129)
      (by decide : testFibDiv 143 129 129 = true))
    (by decide)

/-- `171` is a nullspace-prime. -/
theorem isNullspacePrime_oneHundredSeventyOne : IsNullspacePrime 171 :=
  isNullspacePrime_of_properDivisors_lt_thousand
    (existsNullspaceMatrix_of_testFibDiv (by decide : 2 ≤ 171) (by decide : 2 ≤ 171)
      (by decide : testFibDiv 587 171 171 = true))
    (by decide)

/-- `257` is a nullspace-prime. -/
theorem isNullspacePrime_twoHundredFiftySeven : IsNullspacePrime 257 :=
  isNullspacePrime_of_properDivisors_lt_thousand
    (by simpa using Combinatorics.LightsOut.existsNullspaceMatrix_two_pow_sq (by decide : 4 ≤ 8))
    (by decide)

/-- `511` is a nullspace-prime. -/
theorem isNullspacePrime_fiveHundredEleven : IsNullspacePrime 511 :=
  isNullspacePrime_of_properDivisors_lt_thousand
    (by simpa using
      Combinatorics.LightsOut.existsNullspaceMatrix_two_pow_sub_two (by decide : 4 ≤ 9))
    (by decide)

/-- `683` is a nullspace-prime. -/
theorem isNullspacePrime_sixHundredEightyThree : IsNullspacePrime 683 := by
  rw [isNullspacePrime_iff]
  refine ⟨existsNullspaceMatrix_of_testFibDiv (by decide : 2 ≤ 683) (by decide : 2 ≤ 683)
      (by decide : testFibDiv 2243 683 683 = true), fun m hm hlt ↦ ?_⟩
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 683)).mp hm with rfl | rfl
  · exact Combinatorics.LightsOut.not_existsNullspaceMatrix_zero_left 0
  · omega

/-- `2047` is a nullspace-prime. -/
theorem isNullspacePrime_twoThousandFortySeven : IsNullspacePrime 2047 := by
  rw [isNullspacePrime_iff]
  refine ⟨by simpa using
      Combinatorics.LightsOut.existsNullspaceMatrix_two_pow_sub_two (by decide : 4 ≤ 11),
    fun m hm hlt ↦ ?_⟩
  have hfac : m ∣ 23 * 89 := hm
  rcases (Nat.dvd_mul.mp hfac) with ⟨a, b, ha, hb, rfl⟩
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 23)).mp ha with rfl | rfl <;>
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 89)).mp hb with rfl | rfl
  · exact Combinatorics.LightsOut.not_existsNullspaceMatrix_zero_left 0
  · exact not_existsNullspaceMatrix_lt_thousand_of_not_dvd (by decide) (by decide)
  · exact not_existsNullspaceMatrix_lt_thousand_of_not_dvd (by decide) (by decide)
  · omega

private lemma existsNullspaceMatrix_of_mem_smallNullspacePrimes {p : ℕ}
    (hp : p ∈ smallNullspacePrimes) :
    Combinatorics.LightsOut.ExistsNullspaceMatrix (p - 1) (p - 1) := by
  rw [mem_smallNullspacePrimes_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact isNullspacePrime_five.existsNullspaceMatrix
  · exact isNullspacePrime_six.existsNullspaceMatrix
  · exact isNullspacePrime_seventeen.existsNullspaceMatrix
  · exact isNullspacePrime_thirtyOne.existsNullspaceMatrix
  · exact isNullspacePrime_thirtyThree.existsNullspaceMatrix
  · exact isNullspacePrime_sixtyThree.existsNullspaceMatrix
  · exact isNullspacePrime_oneHundredTwentySeven.existsNullspaceMatrix
  · exact isNullspacePrime_oneHundredTwentyNine.existsNullspaceMatrix
  · exact isNullspacePrime_oneHundredSeventyOne.existsNullspaceMatrix
  · exact isNullspacePrime_twoHundredFiftySeven.existsNullspaceMatrix
  · exact isNullspacePrime_fiveHundredEleven.existsNullspaceMatrix
  · exact isNullspacePrime_sixHundredEightyThree.existsNullspaceMatrix

/-- Complete classification of nullspace-primes strictly below `1000`: an integer `n < 1000` is a
nullspace-prime if and only if `n ∈ {5, 6, 17, 31, 33, 63, 127, 129, 171, 257, 511, 683}`. -/
theorem nullspacePrimes_lt_thousand_iff {n : ℕ} (hn : n < 1000) :
    IsNullspacePrime n ↔
      n ∈ ({5, 6, 17, 31, 33, 63, 127, 129, 171, 257, 511, 683} : Finset ℕ) := by
  constructor
  · intro hnp
    have hn5 : 5 ≤ n := hnp.five_le
    have hex_p : ∃ p ∈ smallNullspacePrimes, p ∣ n := by
      by_contra hnone
      push Not at hnone
      exact not_existsNullspaceMatrix_lt_thousand_of_not_dvd hn hnone hnp.existsNullspaceMatrix
    obtain ⟨p, hp_mem, hp_dvd⟩ := hex_p
    have hp_le : p ≤ n := Nat.le_of_dvd (by omega) hp_dvd
    have hp_eq : p = n := by
      by_contra hne
      exact hnp.not_existsNullspaceMatrix_of_proper_dvd hp_dvd (by omega)
        (existsNullspaceMatrix_of_mem_smallNullspacePrimes hp_mem)
    subst hp_eq
    rw [mem_smallNullspacePrimes_iff] at hp_mem
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hp_mem
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isNullspacePrime_five
    · exact isNullspacePrime_six
    · exact isNullspacePrime_seventeen
    · exact isNullspacePrime_thirtyOne
    · exact isNullspacePrime_thirtyThree
    · exact isNullspacePrime_sixtyThree
    · exact isNullspacePrime_oneHundredTwentySeven
    · exact isNullspacePrime_oneHundredTwentyNine
    · exact isNullspacePrime_oneHundredSeventyOne
    · exact isNullspacePrime_twoHundredFiftySeven
    · exact isNullspacePrime_fiveHundredEleven
    · exact isNullspacePrime_sixHundredEightyThree

/-- `513` is not a nullspace-prime, since `171 ∣ 513` and a `170 × 170` nullspace matrix
exists. -/
theorem not_isNullspacePrime_513 : ¬ IsNullspacePrime 513 := fun h ↦
  h.not_existsNullspaceMatrix_of_proper_dvd (by decide : 171 ∣ 513) (by decide : 171 < 513)
    isNullspacePrime_oneHundredSeventyOne.existsNullspaceMatrix

/-- `2049` is not a nullspace-prime, since `683 ∣ 2049` and a `682 × 682` nullspace matrix
exists. -/
theorem not_isNullspacePrime_2049 : ¬ IsNullspacePrime 2049 := fun h ↦
  h.not_existsNullspaceMatrix_of_proper_dvd (by decide : 683 ∣ 2049) (by decide : 683 < 2049)
    isNullspacePrime_sixHundredEightyThree.existsNullspaceMatrix

/-- `8193` is not a nullspace-prime, since `2731 ∣ 8193` and a `2730 × 2730` nullspace matrix
exists. -/
theorem not_isNullspacePrime_8193 : ¬ IsNullspacePrime 8193 := fun h ↦
  h.not_existsNullspaceMatrix_of_proper_dvd (by decide : 2731 ∣ 8193) (by decide : 2731 < 8193)
    (existsNullspaceMatrix_of_testFibDiv (by decide : 2 ≤ 2731) (by decide : 2 ≤ 2731)
      (by decide : testFibDiv 9811 2731 2731 = true))

end ConcreteNullspacePrimes

section NonSuperAndSuperClassification

/-- `6` is not a super nullspace-prime (`2 ∣ 6`, `3 ∣ 6`, and a `1 × 2` nullspace matrix
exists). -/
theorem not_isSuperNullspacePrime_six : ¬ IsSuperNullspacePrime 6 := by
  rw [isSuperNullspacePrime_iff_forall_rect_not_existsNullspaceMatrix]
  rintro ⟨_, hno⟩
  exact hno 2 3 (by decide) (by decide) (Or.inl (by decide))
    Combinatorics.LightsOut.existsNullspaceMatrix_one_two

/-- Refutation of `QuestionThree`: `n = 6` is a nullspace-prime that is not a super
nullspace-prime, yet `6` is even and therefore not of the form `2 ^ (2 * k) - 1` for any
`k ≥ 1`. -/
theorem not_questionThree : ¬ QuestionThree := by
  intro hq
  obtain ⟨k, hk1, hk_eq⟩ := (hq 6 isNullspacePrime_six).mp not_isSuperNullspacePrime_six
  have h1 : 1 ≤ 2 ^ (2 * k) := Nat.one_le_two_pow
  have heven : Even (2 ^ (2 * k)) := by
    rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ']
    exact even_two_mul _
  obtain ⟨m, hm⟩ := heven
  omega

/-- `129` is not a super nullspace-prime (`43 ∣ 129`, `129 ∣ 129`, and a `42 × 128` nullspace
matrix exists). -/
theorem not_isSuperNullspacePrime_oneHundredTwentyNine : ¬ IsSuperNullspacePrime 129 := by
  rw [isSuperNullspacePrime_iff_forall_rect_not_existsNullspaceMatrix]
  rintro ⟨_, hno⟩
  exact hno 43 129 (by decide) dvd_rfl (Or.inl (by decide))
    (existsNullspaceMatrix_of_testFibDiv (by decide : 2 ≤ 43) (by decide : 2 ≤ 129)
      (by decide : testFibDiv 247 43 129 = true))

/-- `171` is not a super nullspace-prime (`57 ∣ 171`, `171 ∣ 171`, and a `56 × 170` nullspace
matrix exists). -/
theorem not_isSuperNullspacePrime_oneHundredSeventyOne : ¬ IsSuperNullspacePrime 171 := by
  rw [isSuperNullspacePrime_iff_forall_rect_not_existsNullspaceMatrix]
  rintro ⟨_, hno⟩
  exact hno 57 171 (by decide) dvd_rfl (Or.inl (by decide))
    (existsNullspaceMatrix_of_testFibDiv (by decide : 2 ≤ 57) (by decide : 2 ≤ 171)
      (by decide : testFibDiv 859 57 171 = true))

/-- `511` is not a super nullspace-prime (`73 ∣ 511`, `511 ∣ 511`, and a `72 × 510` nullspace
matrix exists). -/
theorem not_isSuperNullspacePrime_fiveHundredEleven : ¬ IsSuperNullspacePrime 511 := by
  rw [isSuperNullspacePrime_iff_forall_rect_not_existsNullspaceMatrix]
  rintro ⟨_, hno⟩
  exact hno 73 511 (by decide) dvd_rfl (Or.inl (by decide))
    (existsNullspaceMatrix_of_testFibDiv (by decide : 2 ≤ 73) (by decide : 2 ≤ 511)
      (by decide : testFibDiv 817 73 511 = true))

/-- `2047` is not a super nullspace-prime (`23 ∣ 2047`, `2047 ∣ 2047`, and a `22 × 2046` nullspace
matrix exists). -/
theorem not_isSuperNullspacePrime_twoThousandFortySeven : ¬ IsSuperNullspacePrime 2047 := by
  rw [isSuperNullspacePrime_iff_forall_rect_not_existsNullspaceMatrix]
  rintro ⟨_, hno⟩
  exact hno 23 2047 (by decide) dvd_rfl (Or.inl (by decide))
    (existsNullspaceMatrix_of_testFibDiv (by decide : 2 ≤ 23) (by decide : 2 ≤ 2047)
      (by decide : testFibDiv 3357 23 2047 = true))

/-- `5` is a super nullspace-prime. -/
theorem isSuperNullspacePrime_five : IsSuperNullspacePrime 5 :=
  isSuperNullspacePrime_of_prime_of_existsNullspaceMatrix (by norm_num)
    isNullspacePrime_five.existsNullspaceMatrix

/-- `17` is a super nullspace-prime. -/
theorem isSuperNullspacePrime_seventeen : IsSuperNullspacePrime 17 :=
  isSuperNullspacePrime_of_prime_of_existsNullspaceMatrix (by norm_num)
    isNullspacePrime_seventeen.existsNullspaceMatrix

/-- `31` is a super nullspace-prime. -/
theorem isSuperNullspacePrime_thirtyOne : IsSuperNullspacePrime 31 :=
  isSuperNullspacePrime_of_prime_of_existsNullspaceMatrix (by norm_num)
    isNullspacePrime_thirtyOne.existsNullspaceMatrix

/-- `33` is a super nullspace-prime (the smallest composite super nullspace-prime). -/
theorem isSuperNullspacePrime_thirtyThree : IsSuperNullspacePrime 33 := by
  rw [isSuperNullspacePrime_iff_forall_rect_not_existsNullspaceMatrix]
  refine ⟨isNullspacePrime_thirtyThree.existsNullspaceMatrix, fun a b ha hb hab hex ↦ ?_⟩
  have ha_mem : a ∈ ({1, 3, 11, 33} : Finset ℕ) := by
    have ha_le : a ≤ 33 := Nat.le_of_dvd (by decide) ha
    interval_cases a <;> simp_all
  have hb_mem : b ∈ ({1, 3, 11, 33} : Finset ℕ) := by
    have hb_le : b ≤ 33 := Nat.le_of_dvd (by decide) hb
    interval_cases b <;> simp_all
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
  rcases ha_mem with rfl | rfl | rfl | rfl <;>
    rcases hb_mem with rfl | rfl | rfl | rfl
  · exact Combinatorics.LightsOut.not_existsNullspaceMatrix_zero_left 0 hex
  · exact Combinatorics.LightsOut.not_existsNullspaceMatrix_zero_left 2 hex
  · exact Combinatorics.LightsOut.not_existsNullspaceMatrix_zero_left 10 hex
  · exact Combinatorics.LightsOut.not_existsNullspaceMatrix_zero_left 32 hex
  · exact Combinatorics.LightsOut.not_existsNullspaceMatrix_zero_right 2 hex
  · exact not_existsNullspaceMatrix_of_testPairCoprime
      (by decide) (by decide) (by decide) (by decide) (by decide : testPairCoprime 3 3 = true) hex
  · exact not_existsNullspaceMatrix_of_testPairCoprime
      (by decide) (by decide) (by decide) (by decide) (by decide : testPairCoprime 3 11 = true) hex
  · exact not_existsNullspaceMatrix_of_testPairCoprime
      (by decide) (by decide) (by decide) (by decide) (by decide : testPairCoprime 3 33 = true) hex
  · exact Combinatorics.LightsOut.not_existsNullspaceMatrix_zero_right 10 hex
  · exact not_existsNullspaceMatrix_of_testPairCoprime
      (by decide) (by decide) (by decide) (by decide) (by decide : testPairCoprime 3 11 = true)
      ((Combinatorics.LightsOut.existsNullspaceMatrix_comm 10 2).mp hex)
  · exact not_existsNullspaceMatrix_of_testPairCoprime
      (by decide) (by decide) (by decide) (by decide)
      (by decide : testPairCoprime 11 11 = true) hex
  · exact not_existsNullspaceMatrix_of_testPairCoprime
      (by decide) (by decide) (by decide) (by decide)
      (by decide : testPairCoprime 11 33 = true) hex
  · exact Combinatorics.LightsOut.not_existsNullspaceMatrix_zero_right 32 hex
  · exact not_existsNullspaceMatrix_of_testPairCoprime
      (by decide) (by decide) (by decide) (by decide) (by decide : testPairCoprime 3 33 = true)
      ((Combinatorics.LightsOut.existsNullspaceMatrix_comm 32 2).mp hex)
  · exact not_existsNullspaceMatrix_of_testPairCoprime
      (by decide) (by decide) (by decide) (by decide)
      (by decide : testPairCoprime 11 33 = true)
      ((Combinatorics.LightsOut.existsNullspaceMatrix_comm 32 10).mp hex)
  · omega

/-- `127` is a super nullspace-prime. -/
theorem isSuperNullspacePrime_oneHundredTwentySeven : IsSuperNullspacePrime 127 :=
  isSuperNullspacePrime_of_prime_of_existsNullspaceMatrix (by norm_num)
    isNullspacePrime_oneHundredTwentySeven.existsNullspaceMatrix

/-- `257` is a super nullspace-prime. -/
theorem isSuperNullspacePrime_twoHundredFiftySeven : IsSuperNullspacePrime 257 :=
  isSuperNullspacePrime_of_prime_of_existsNullspaceMatrix (by norm_num)
    isNullspacePrime_twoHundredFiftySeven.existsNullspaceMatrix

/-- `683` is a super nullspace-prime. -/
theorem isSuperNullspacePrime_sixHundredEightyThree : IsSuperNullspacePrime 683 :=
  isSuperNullspacePrime_of_prime_of_existsNullspaceMatrix (by norm_num)
    isNullspacePrime_sixHundredEightyThree.existsNullspaceMatrix

/-- Classification of super nullspace-primes strictly below `1000` (the first seven super
nullspace-primes): an integer `n < 1000` is a super nullspace-prime if and only if
`n ∈ {5, 17, 31, 33, 127, 257, 683}`. -/
theorem superNullspacePrimes_lt_thousand_iff {n : ℕ} (hn : n < 1000) :
    IsSuperNullspacePrime n ↔
      n ∈ ({5, 17, 31, 33, 127, 257, 683} : Finset ℕ) := by
  constructor
  · intro hsup
    have hmem := (nullspacePrimes_lt_thousand_iff hn).mp hsup.isNullspacePrime
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hsup not_isSuperNullspacePrime_six
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact absurd hsup not_isSuperNullspacePrime_sixtyThree
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact absurd hsup not_isSuperNullspacePrime_oneHundredTwentyNine
    · exact absurd hsup not_isSuperNullspacePrime_oneHundredSeventyOne
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact absurd hsup not_isSuperNullspacePrime_fiveHundredEleven
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isSuperNullspacePrime_five
    · exact isSuperNullspacePrime_seventeen
    · exact isSuperNullspacePrime_thirtyOne
    · exact isSuperNullspacePrime_thirtyThree
    · exact isSuperNullspacePrime_oneHundredTwentySeven
    · exact isSuperNullspacePrime_twoHundredFiftySeven
    · exact isSuperNullspacePrime_sixHundredEightyThree

end NonSuperAndSuperClassification

section NumericalErrata

/-- `257 = 2 ^ 8 + 1` is a nullspace-prime (and Fermat prime) strictly between `129` and
`65,537`, so `65,537` is not the least nullspace-prime of the form `2 ^ n + 1` exceeding `129`. -/
theorem not_fermat_form_next_nullspacePrime_65537 :
    ¬ (∀ m : ℕ, (∃ n : ℕ, m = 2 ^ n + 1) → 129 < m → IsNullspacePrime m → 65537 ≤ m) := by
  intro hclaim
  have hle := hclaim 257 ⟨8, rfl⟩ (by decide) isNullspacePrime_twoHundredFiftySeven
  omega

/-- No `32,678 × 32,678` binary nullspace matrix exists over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_32678_sq :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix 32678 32678 :=
  not_existsNullspaceMatrix_sq_of_testFastCoprime (by decide : 1 ≤ 32679)
    (by decide : 32679 < 65536) (by decide : testFastCoprime 32679 = true)

/-- `32,679` is not a nullspace-prime because no `32,678 × 32,678` nullspace matrix exists. -/
theorem not_isNullspacePrime_32679 : ¬ IsNullspacePrime 32679 := fun h ↦
  not_existsNullspaceMatrix_32678_sq h.existsNullspaceMatrix

/-- `32,769 = 2 ^ 15 + 1` is not a nullspace-prime because `33 ∣ 32769` and a `32 × 32`
nullspace matrix exists. -/
theorem not_isNullspacePrime_32769 : ¬ IsNullspacePrime 32769 := fun h ↦
  h.not_existsNullspaceMatrix_of_proper_dvd (by decide : 33 ∣ 32769) (by decide : 33 < 32769)
    isNullspacePrime_thirtyThree.existsNullspaceMatrix

end NumericalErrata

end Papers.arxiv_2610_31475
