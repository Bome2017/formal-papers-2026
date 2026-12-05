module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lebedev, "Quaternary Legendre Pairs
   of Lengths 42, 46, 52, 58, 66, 72, and 80", arXiv:2609.04589,
   https://arxiv.org/abs/2609.04589. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04589.Pairs
public import Papers.arxiv_2609_04589.KnownPairs
public import Papers.arxiv_2609_04589.Reduction

/-!
# Reversible Representatives, 50-Length Partition, and Reversible SDF Parameters

Formalization of the structural classification in Nikita Lebedev, *Quaternary Legendre Pairs of
Lengths 42, 46, 52, 58, 66, 72, and 80* (`arXiv:2609.04589`, Section `\ref{sec:structure}` and
Section 1):

1. Normalized reversible quaternary Legendre pair witnesses at lengths `10` and `26`
   (`seqA10`, `seqB10`, `seqA26`, `seqB26`).
2. Settling `7` of the `14` previously open even lengths up to `100`
   (`openEvenLengthsUpTo100_sdiff`), exact partition of the `50` even lengths `2, 4, ..., 100`
   into `12` verified reversible lengths, `31` lengths with known qLP existence, and `7` open
   lengths, together with explicit realization of all `12` verified reversible lengths
   (`verifiedReversibleEvenLengths_realized`).
3. Reversible four-block supplementary difference family parameters (`sdf_42`, `sdf_46`,
   `sdf_52`).

## Source correspondence

* `main.tex`, Section 1 (lines 84–96),
  Section `\label{sec:structure}` (lines 464–507), and Concluding remarks (lines 746–750):
  - Length `10` and `26` reversible witnesses: `isQuaternaryLegendrePair_10`, `sums_10`,
    `reversible_10`, `isQuaternaryLegendrePair_26`, `sums_26`, `reversible_26`.
  - 14-to-7 open length reduction and 50-even-length partition/realization:
    `openEvenLengthsUpTo100_sdiff`, `evenLengthsUpTo100_partition`,
    `verifiedReversibleEvenLengths_realized`.
  - Reversible SDF parameters at `42`, `46`, `52`: `sdf_42`, `sdf_46`, `sdf_52`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04589

open scoped BigOperators Finset ZMod

/-! ### Part 1: Verified Reversible Representatives at Lengths `10` and `26` -/

section Lengths10And26

private lemma sums_of_stringTree' {ℓ : ℕ} [NeZero ℓ] (stA stB : StringTree)
    (hlenA : stA.toDigitTree.length = ℓ) (hlenB : stB.toDigitTree.length = ℓ)
    (hsumA : stA.toDigitTree.sumReIm = (0, 0))
    (hsumB : stB.toDigitTree.sumReIm = (1, 1)) :
    (∑ j : ZMod ℓ, seqOfDigits ℓ stA.toString j) = 0 ∧
      (∑ j : ZMod ℓ, seqOfDigits ℓ stB.toString j) = ⟨1, 1⟩ := by
  refine ⟨?_, ?_⟩
  · rw [sum_seqOfDigits_of_stringTree stA hlenA, hsumA]
    rfl
  · rw [sum_seqOfDigits_of_stringTree stB hlenB, hsumB]

private lemma reversible_of_stringTree' {ℓ : ℕ} [NeZero ℓ] (stA stB : StringTree)
    (hlenA : stA.toDigitTree.length = ℓ) (hlenB : stB.toDigitTree.length = ℓ)
    (hallA : stA.toDigitTree.allLt4 = true) (hallB : stB.toDigitTree.allLt4 = true)
    (hrevA : checkEvenDigitsList stA.toDigitTree.toList = true)
    (hrevB : checkEvenDigitsList stB.toDigitTree.toList = true) :
    Function.Even (ZMod.grayRowPos (seqOfDigits ℓ stA.toString)) ∧
      Function.Even (ZMod.grayRowNeg (seqOfDigits ℓ stA.toString)) ∧
      Function.Even (ZMod.grayRowPos (seqOfDigits ℓ stB.toString)) ∧
      Function.Even (ZMod.grayRowNeg (seqOfDigits ℓ stB.toString)) := by
  have hA := even_grayRows_of_stringTree stA hlenA hallA hrevA
  have hB := even_grayRows_of_stringTree stB hlenB hallB hrevB
  exact ⟨hA.1, hA.2, hB.1, hB.2⟩

/-- Balanced chunk tree for the length-`10` reversible sequence `A_10`. -/
def stA10 : StringTree :=
  .node (.leaf "03102") (.leaf "22013")

/-- Balanced chunk tree for the length-`10` reversible sequence `B_10`. -/
def stB10 : StringTree :=
  .node (.leaf "02301") (.leaf "11032")

/-- Explicit length-`10` quaternary sequence `A_10 : ZMod 10 → GaussianInt`. -/
def seqA10 : ZMod 10 → GaussianInt := seqOfDigits 10 stA10.toString

/-- Explicit length-`10` quaternary sequence `B_10 : ZMod 10 → GaussianInt`. -/
def seqB10 : ZMod 10 → GaussianInt := seqOfDigits 10 stB10.toString

/-- Definitional equation for `seqA10`. -/
theorem seqA10_def : seqA10 = seqOfDigits 10 stA10.toString := by rfl

/-- Definitional equation for `seqB10`. -/
theorem seqB10_def : seqB10 = seqOfDigits 10 stB10.toString := by rfl

/-- `(seqA10, seqB10)` is a quaternary Legendre pair of length `10`. -/
theorem isQuaternaryLegendrePair_10 : ZMod.IsQuaternaryLegendrePair seqA10 seqB10 := by
  have hs : checkShiftsRange 5 1 10 stA10.toDigitTree.toList stB10.toDigitTree.toList = true := rfl
  rw [seqA10_def, seqB10_def]
  exact isQuaternaryLegendrePair_of_stringTree (by omega) (by omega) stA10 stB10 rfl rfl rfl rfl hs

/-- Normalization sums of `(seqA10, seqB10)`: `∑ j, A_10 j = 0` and `∑ j, B_10 j = 1 + i`. -/
theorem sums_10 : (∑ j, seqA10 j) = 0 ∧ (∑ j, seqB10 j) = ⟨1, 1⟩ := by
  rw [seqA10_def, seqB10_def]
  exact sums_of_stringTree' stA10 stB10 rfl rfl rfl rfl

/-- All four inverse Gray rows of `(seqA10, seqB10)` are `Function.Even`. -/
theorem reversible_10 :
    Function.Even (ZMod.grayRowPos seqA10) ∧ Function.Even (ZMod.grayRowNeg seqA10) ∧
      Function.Even (ZMod.grayRowPos seqB10) ∧ Function.Even (ZMod.grayRowNeg seqB10) := by
  rw [seqA10_def, seqB10_def]
  exact reversible_of_stringTree' stA10 stB10 rfl rfl rfl rfl rfl rfl

/-- Balanced chunk tree for the length-`26` reversible sequence `A_26`. -/
def stA26 : StringTree :=
  .node (.node (.leaf "0202200") (.leaf "0022022")) (.node (.leaf "202200") (.leaf "002202"))

/-- Balanced chunk tree for the length-`26` reversible sequence `B_26`. -/
def stB26 : StringTree :=
  .node (.node (.leaf "0331232") (.leaf "0103111")) (.node (.leaf "113010") (.leaf "232133"))

/-- Explicit length-`26` quaternary sequence `A_26 : ZMod 26 → GaussianInt`. -/
def seqA26 : ZMod 26 → GaussianInt := seqOfDigits 26 stA26.toString

/-- Explicit length-`26` quaternary sequence `B_26 : ZMod 26 → GaussianInt`. -/
def seqB26 : ZMod 26 → GaussianInt := seqOfDigits 26 stB26.toString

/-- Definitional equation for `seqA26`. -/
theorem seqA26_def : seqA26 = seqOfDigits 26 stA26.toString := by rfl

/-- Definitional equation for `seqB26`. -/
theorem seqB26_def : seqB26 = seqOfDigits 26 stB26.toString := by rfl

/-- `(seqA26, seqB26)` is a quaternary Legendre pair of length `26`. -/
theorem isQuaternaryLegendrePair_26 : ZMod.IsQuaternaryLegendrePair seqA26 seqB26 := by
  have hs : checkShiftsRange 13 1 26 stA26.toDigitTree.toList stB26.toDigitTree.toList = true := rfl
  rw [seqA26_def, seqB26_def]
  exact isQuaternaryLegendrePair_of_stringTree (by omega) (by omega) stA26 stB26 rfl rfl rfl rfl hs

/-- Normalization sums of `(seqA26, seqB26)`: `∑ j, A_26 j = 0` and `∑ j, B_26 j = 1 + i`. -/
theorem sums_26 : (∑ j, seqA26 j) = 0 ∧ (∑ j, seqB26 j) = ⟨1, 1⟩ := by
  rw [seqA26_def, seqB26_def]
  exact sums_of_stringTree' stA26 stB26 rfl rfl rfl rfl

/-- All four inverse Gray rows of `(seqA26, seqB26)` are `Function.Even`. -/
theorem reversible_26 :
    Function.Even (ZMod.grayRowPos seqA26) ∧ Function.Even (ZMod.grayRowNeg seqA26) ∧
      Function.Even (ZMod.grayRowPos seqB26) ∧ Function.Even (ZMod.grayRowNeg seqB26) := by
  rw [seqA26_def, seqB26_def]
  exact reversible_of_stringTree' stA26 stB26 rfl rfl rfl rfl rfl rfl

end Lengths10And26

/-! ### Part 2: 14-to-7 Open List Reduction and 50-Even-Length Audit Partition up to 100 -/

section Partition

/-- The fourteen even lengths up to `100` open in the 2025 tables of Kotsireas–Koutschan–Winterhof
and Jedwab–Pender. -/
def initialOpenEvenLengthsUpTo100 : Finset ℕ :=
  {42, 46, 52, 58, 64, 66, 70, 72, 76, 80, 88, 92, 94, 100}

/-- The seven newly settled even lengths `42, 46, 52, 58, 66, 72, 80`. -/
def settledNewEvenLengths : Finset ℕ :=
  {42, 46, 52, 58, 66, 72, 80}

/-- The twelve even lengths up to `100` with verified reversible qLP representatives. -/
def verifiedReversibleEvenLengths : Finset ℕ :=
  {2, 10, 26, 42, 46, 52, 58, 66, 72, 74, 80, 82}

/-- The thirty-one even lengths up to `100` with known qLP existence whose reversibility is not
established by the audit. -/
def knownAuditEvenLengths : Finset ℕ :=
  {4, 6, 8, 12, 14, 16, 18, 20, 22, 24, 28, 30, 32, 34, 36, 38, 40, 44, 48, 50, 54, 56, 60, 62,
    68, 78, 84, 86, 90, 96, 98}

/-- The seven even lengths up to `100` remaining open after the paper's constructions. -/
def openEvenLengthsUpTo100 : Finset ℕ :=
  {64, 70, 76, 88, 92, 94, 100}

/-- Settling the seven new lengths reduces the `14` previously open even lengths up to `100` to
the `7` remaining open lengths `{64, 70, 76, 88, 92, 94, 100}`. -/
theorem openEvenLengthsUpTo100_sdiff :
    initialOpenEvenLengthsUpTo100.card = 14 ∧
      settledNewEvenLengths.card = 7 ∧
      settledNewEvenLengths ⊆ initialOpenEvenLengthsUpTo100 ∧
      settledNewEvenLengths ⊆ verifiedReversibleEvenLengths ∧
      initialOpenEvenLengthsUpTo100 \ settledNewEvenLengths = openEvenLengthsUpTo100 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Exact partition of the fifty even lengths `{2, 4, ..., 100}` into `12` verified reversible,
`31` known-existence, and `7` open lengths. -/
theorem evenLengthsUpTo100_partition :
    verifiedReversibleEvenLengths.card = 12 ∧
      knownAuditEvenLengths.card = 31 ∧
      openEvenLengthsUpTo100.card = 7 ∧
      Disjoint verifiedReversibleEvenLengths knownAuditEvenLengths ∧
      Disjoint verifiedReversibleEvenLengths openEvenLengthsUpTo100 ∧
      Disjoint knownAuditEvenLengths openEvenLengthsUpTo100 ∧
      verifiedReversibleEvenLengths ∪ knownAuditEvenLengths ∪ openEvenLengthsUpTo100 =
        (Finset.Icc 1 50).image (2 * ·) ∧
      ((Finset.Icc 1 50).image (2 * ·)).card = 50 := by
  have hc1 : verifiedReversibleEvenLengths.card = 12 := by decide
  have hc2 : knownAuditEvenLengths.card = 31 := by decide
  have hc3 : openEvenLengthsUpTo100.card = 7 := by decide
  have hd12 : Disjoint verifiedReversibleEvenLengths knownAuditEvenLengths :=
    Finset.disjoint_left.mpr (by decide)
  have hd13 : Disjoint verifiedReversibleEvenLengths openEvenLengthsUpTo100 :=
    Finset.disjoint_left.mpr (by decide)
  have hd23 : Disjoint knownAuditEvenLengths openEvenLengthsUpTo100 :=
    Finset.disjoint_left.mpr (by decide)
  have hmem_even : ∀ n : ℕ,
      n ∈ (Finset.Icc 1 50).image (2 * ·) ↔ n % 2 = 0 ∧ 2 ≤ n ∧ n ≤ 100 := fun n ↦ by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rw [Finset.mem_Icc] at hk
      omega
    · rintro ⟨hmod, hlo, hhi⟩
      exact ⟨n / 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hsub1 : ∀ n ∈ verifiedReversibleEvenLengths, n % 2 = 0 ∧ 2 ≤ n ∧ n ≤ 100 := by
    decide
  have hsub2 : ∀ n ∈ knownAuditEvenLengths, n % 2 = 0 ∧ 2 ≤ n ∧ n ≤ 100 := by
    decide
  have hsub3 : ∀ n ∈ openEvenLengthsUpTo100, n % 2 = 0 ∧ 2 ≤ n ∧ n ≤ 100 := by
    decide
  have hcov : ∀ k ∈ Finset.Icc 1 50,
      2 * k ∈ verifiedReversibleEvenLengths ∨ 2 * k ∈ knownAuditEvenLengths ∨
        2 * k ∈ openEvenLengthsUpTo100 := by
    decide
  have hunion : verifiedReversibleEvenLengths ∪ knownAuditEvenLengths ∪ openEvenLengthsUpTo100 =
      (Finset.Icc 1 50).image (2 * ·) := by
    apply Finset.Subset.antisymm
    · intro n hn
      simp only [Finset.mem_union] at hn
      rw [hmem_even]
      rcases hn with (h1 | h2) | h3
      · exact hsub1 n h1
      · exact hsub2 n h2
      · exact hsub3 n h3
    · intro n hn
      rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
      simp only [Finset.mem_union, or_assoc]
      exact hcov k hk
  have hc50 : ((Finset.Icc 1 50).image (2 * ·)).card = 50 := by
    rw [Finset.card_image_of_injective _ (mul_right_injective₀ (by decide : 2 ≠ 0)),
      Nat.card_Icc]
  exact ⟨hc1, hc2, hc3, hd12, hd13, hd23, hunion, hc50⟩

/-- Every length `ℓ ∈ verifiedReversibleEvenLengths` is realized by an explicit normalized
reversible quaternary Legendre pair. -/
theorem verifiedReversibleEvenLengths_realized :
    ∀ ℓ ∈ verifiedReversibleEvenLengths,
      ∃ (_ : NeZero ℓ) (A B : ZMod ℓ → GaussianInt),
        ZMod.IsQuaternaryLegendrePair A B ∧
          (∑ j : ZMod ℓ, A j) = 0 ∧
          (∑ j : ZMod ℓ, B j) = ⟨1, 1⟩ ∧
          Function.Even (ZMod.grayRowPos A) ∧
          Function.Even (ZMod.grayRowNeg A) ∧
          Function.Even (ZMod.grayRowPos B) ∧
          Function.Even (ZMod.grayRowNeg B) := by
  intro ℓ hℓ
  simp only [verifiedReversibleEvenLengths, Finset.mem_insert, Finset.mem_singleton] at hℓ
  rcases hℓ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨inferInstance, ZMod.qlpTwoA, ZMod.qlpTwoB, qlp_two_reversible_witness⟩
  · exact ⟨inferInstance, seqA10, seqB10, isQuaternaryLegendrePair_10, sums_10.1, sums_10.2,
      reversible_10⟩
  · exact ⟨inferInstance, seqA26, seqB26, isQuaternaryLegendrePair_26, sums_26.1, sums_26.2,
      reversible_26⟩
  · exact ⟨inferInstance, seqA42, seqB42, isQuaternaryLegendrePair_42, sums_42.1, sums_42.2,
      reversible_42⟩
  · exact ⟨inferInstance, seqA46, seqB46, isQuaternaryLegendrePair_46, sums_46.1, sums_46.2,
      reversible_46⟩
  · exact ⟨inferInstance, seqA52, seqB52, isQuaternaryLegendrePair_52, sums_52.1, sums_52.2,
      reversible_52⟩
  · exact ⟨inferInstance, seqA58, seqB58, isQuaternaryLegendrePair_58, sums_58.1, sums_58.2,
      reversible_58⟩
  · exact ⟨inferInstance, seqA66, seqB66, isQuaternaryLegendrePair_66, sums_66.1, sums_66.2,
      reversible_66⟩
  · exact ⟨inferInstance, seqA72, seqB72, isQuaternaryLegendrePair_72, sums_72.1, sums_72.2,
      reversible_72⟩
  · exact ⟨inferInstance, seqV74, seqU74, normalized_swap_74.2.1, normalized_swap_74.2.2.1,
      normalized_swap_74.2.2.2, reversible_74.2.2.1, reversible_74.2.2.2, reversible_74.1,
      reversible_74.2.1⟩
  · exact ⟨inferInstance, seqA80, seqB80, isQuaternaryLegendrePair_80, sums_80.1, sums_80.2,
      reversible_80⟩
  · exact ⟨inferInstance, seqV82, seqU82, normalized_swap_82.2.1, normalized_swap_82.2.2.1,
      normalized_swap_82.2.2.2, reversible_82.2.2.1, reversible_82.2.2.2, reversible_82.1,
      reversible_82.2.1⟩

end Partition

/-! ### Part 3: Reversible SDF Parameters for Lengths `42`, `46`, and `52` -/

section SDFParameters

private lemma reversible_sdf_of_pair {n : ℕ} [NeZero n] {A B : ZMod (2 * n) → GaussianInt}
    (hqlp : ZMod.IsQuaternaryLegendrePair A B)
    (hsumA : (∑ j : ZMod (2 * n), A j) = 0)
    (hsumB : (∑ j : ZMod (2 * n), B j) = ⟨1, 1⟩)
    (hrev : Function.Even (ZMod.grayRowPos A) ∧ Function.Even (ZMod.grayRowNeg A) ∧
      Function.Even (ZMod.grayRowPos B) ∧ Function.Even (ZMod.grayRowNeg B)) :
    Finset.IsSupplementaryDifferenceFamily
        ![Finset.negSupportFinset (ZMod.grayRowPos A),
          Finset.negSupportFinset (ZMod.grayRowNeg A),
          Finset.negSupportFinset (ZMod.grayRowPos B),
          Finset.negSupportFinset (ZMod.grayRowNeg B)]
        ![n, n, n - 1, n] (2 * n - 2) ∧
      (Finset.negSupportFinset (ZMod.grayRowPos A)).IsNegClosed ∧
      (Finset.negSupportFinset (ZMod.grayRowNeg A)).IsNegClosed ∧
      (Finset.negSupportFinset (ZMod.grayRowPos B)).IsNegClosed ∧
      (Finset.negSupportFinset (ZMod.grayRowNeg B)).IsNegClosed := by
  have hA := hqlp.mem_unitary_left
  have hB := hqlp.mem_unitary_right
  have hiff := symmetric_gray_row_sdf_iff (ZMod.grayRowPos_eq_one_or_neg_one hA)
    (ZMod.grayRowNeg_eq_one_or_neg_one hA) (ZMod.grayRowPos_eq_one_or_neg_one hB)
    (ZMod.grayRowNeg_eq_one_or_neg_one hB) hrev.1 hrev.2.1 hrev.2.2.1 hrev.2.2.2
  rw [ZMod.ofSignPairSeq_grayRow hA, ZMod.ofSignPairSeq_grayRow hB] at hiff
  exact hiff.mp ⟨hqlp, hsumA, hsumB⟩

/-- Reversible `(42; (21, 21, 20, 21); 40)` supplementary difference family formed by the four
inverse Gray negative-support blocks of `(seqA42, seqB42)`. -/
theorem sdf_42 :
    Finset.IsSupplementaryDifferenceFamily
        ![Finset.negSupportFinset (ZMod.grayRowPos seqA42),
          Finset.negSupportFinset (ZMod.grayRowNeg seqA42),
          Finset.negSupportFinset (ZMod.grayRowPos seqB42),
          Finset.negSupportFinset (ZMod.grayRowNeg seqB42)]
        ![21, 21, 20, 21] 40 ∧
      (Finset.negSupportFinset (ZMod.grayRowPos seqA42)).IsNegClosed ∧
      (Finset.negSupportFinset (ZMod.grayRowNeg seqA42)).IsNegClosed ∧
      (Finset.negSupportFinset (ZMod.grayRowPos seqB42)).IsNegClosed ∧
      (Finset.negSupportFinset (ZMod.grayRowNeg seqB42)).IsNegClosed :=
  reversible_sdf_of_pair (n := 21) isQuaternaryLegendrePair_42 sums_42.1 sums_42.2 reversible_42

/-- Reversible `(46; (23, 23, 22, 23); 44)` supplementary difference family formed by the four
inverse Gray negative-support blocks of `(seqA46, seqB46)`. -/
theorem sdf_46 :
    Finset.IsSupplementaryDifferenceFamily
        ![Finset.negSupportFinset (ZMod.grayRowPos seqA46),
          Finset.negSupportFinset (ZMod.grayRowNeg seqA46),
          Finset.negSupportFinset (ZMod.grayRowPos seqB46),
          Finset.negSupportFinset (ZMod.grayRowNeg seqB46)]
        ![23, 23, 22, 23] 44 ∧
      (Finset.negSupportFinset (ZMod.grayRowPos seqA46)).IsNegClosed ∧
      (Finset.negSupportFinset (ZMod.grayRowNeg seqA46)).IsNegClosed ∧
      (Finset.negSupportFinset (ZMod.grayRowPos seqB46)).IsNegClosed ∧
      (Finset.negSupportFinset (ZMod.grayRowNeg seqB46)).IsNegClosed :=
  reversible_sdf_of_pair (n := 23) isQuaternaryLegendrePair_46 sums_46.1 sums_46.2 reversible_46

/-- Reversible `(52; (26, 26, 25, 26); 50)` supplementary difference family formed by the four
inverse Gray negative-support blocks of `(seqA52, seqB52)`. -/
theorem sdf_52 :
    Finset.IsSupplementaryDifferenceFamily
        ![Finset.negSupportFinset (ZMod.grayRowPos seqA52),
          Finset.negSupportFinset (ZMod.grayRowNeg seqA52),
          Finset.negSupportFinset (ZMod.grayRowPos seqB52),
          Finset.negSupportFinset (ZMod.grayRowNeg seqB52)]
        ![26, 26, 25, 26] 50 ∧
      (Finset.negSupportFinset (ZMod.grayRowPos seqA52)).IsNegClosed ∧
      (Finset.negSupportFinset (ZMod.grayRowNeg seqA52)).IsNegClosed ∧
      (Finset.negSupportFinset (ZMod.grayRowPos seqB52)).IsNegClosed ∧
      (Finset.negSupportFinset (ZMod.grayRowNeg seqB52)).IsNegClosed :=
  reversible_sdf_of_pair (n := 26) isQuaternaryLegendrePair_52 sums_52.1 sums_52.2 reversible_52

end SDFParameters

end Papers.arxiv_2609_04589
