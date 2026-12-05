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

public import Papers.arxiv_2609_04589.TreeCheck
public import Papers.arxiv_2609_04589.Hadamard

import Papers.arxiv_2609_04589.Reduction

/-!
# Verified Quaternary Legendre Pairs of Lengths 42, 46, 52, 58, 66, 72, and 80

Formal verification of the seven new normalized reversible quaternary Legendre pairs (`A_ℓ`, `B_ℓ`)
for `ℓ ∈ {42, 46, 52, 58, 66, 72, 80}` from Nikita Lebedev, *Quaternary Legendre Pairs of Lengths
42, 46, 52, 58, 66, 72, and 80* (`arXiv:2609.04589`, Section 2, Theorem `\ref{thm:pairs}`),
together with their exact normalization sums, inverse Gray row reflection symmetries, midpoint
power-spectral splits, and implied quaternary and binary Hadamard matrices.

## Main declarations

* `Papers.arxiv_2609_04589.stA42` .. `Papers.arxiv_2609_04589.stB80`,
  `Papers.arxiv_2609_04589.seqA42` .. `Papers.arxiv_2609_04589.seqB80`
* `Papers.arxiv_2609_04589.isQuaternaryLegendrePair_42` ..
  `Papers.arxiv_2609_04589.isQuaternaryLegendrePair_80`
* `Papers.arxiv_2609_04589.sums_42` .. `Papers.arxiv_2609_04589.sums_80`
* `Papers.arxiv_2609_04589.reversible_42` .. `Papers.arxiv_2609_04589.reversible_80`
* `Papers.arxiv_2609_04589.midpoint_psd_42` .. `Papers.arxiv_2609_04589.midpoint_psd_80`
* `Papers.arxiv_2609_04589.exists_qlp_42` .. `Papers.arxiv_2609_04589.exists_qlp_80`,
  `Papers.arxiv_2609_04589.exists_qlp_42_46_52_58_66_72_80`
* `Papers.arxiv_2609_04589.exists_quaternaryHadamard_86` ..
  `Papers.arxiv_2609_04589.exists_quaternaryHadamard_162`,
  `Papers.arxiv_2609_04589.exists_binaryHadamard_172` ..
  `Papers.arxiv_2609_04589.exists_binaryHadamard_324`,
  `Papers.arxiv_2609_04589.hadamard_corollaries_134_146_162`

## Source correspondence

* `main.tex`:
  - Section `\label{sec:pairs}`, Theorem `\label{thm:pairs}` (lines 127–177):
    `seqA42` .. `seqB80`, `isQuaternaryLegendrePair_42` .. `isQuaternaryLegendrePair_80`,
    `sums_42` .. `sums_80`, `exists_qlp_42` .. `exists_qlp_80`,
    `exists_qlp_42_46_52_58_66_72_80`.
  - Midpoint power-spectral splits (lines 197–200): `midpoint_psd_42` .. `midpoint_psd_80`.
  - Quaternary and binary Hadamard matrix corollaries (lines 202–206):
    `exists_quaternaryHadamard_86` .. `exists_real_binaryHadamard_324`,
    `hadamard_corollaries_134_146_162`.
  - Section `\label{sec:structure}` (lines 467–468): `reversible_42` .. `reversible_80`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset ZMod

namespace Papers.arxiv_2609_04589

/-! ### Private Verification Combinators -/

private lemma checkShiftsRange_add3 (r₁ r₂ r₃ k ℓ : ℕ) (da db : List ℕ)
    (h₁ : checkShiftsRange r₁ k ℓ da db = true)
    (h₂ : checkShiftsRange r₂ (k + r₁) ℓ da db = true)
    (h₃ : checkShiftsRange r₃ (k + r₁ + r₂) ℓ da db = true) :
    checkShiftsRange (r₁ + r₂ + r₃) k ℓ da db = true := by
  have h₃' : checkShiftsRange r₃ (k + (r₁ + r₂)) ℓ da db = true := by
    rwa [← Nat.add_assoc]
  exact checkShiftsRange_add (r₁ + r₂) r₃ k ℓ da db
    (checkShiftsRange_add r₁ r₂ k ℓ da db h₁ h₂) h₃'

private lemma checkShiftsRange_add4 (r₁ r₂ r₃ r₄ k ℓ : ℕ) (da db : List ℕ)
    (h₁ : checkShiftsRange r₁ k ℓ da db = true)
    (h₂ : checkShiftsRange r₂ (k + r₁) ℓ da db = true)
    (h₃ : checkShiftsRange r₃ (k + r₁ + r₂) ℓ da db = true)
    (h₄ : checkShiftsRange r₄ (k + r₁ + r₂ + r₃) ℓ da db = true) :
    checkShiftsRange (r₁ + r₂ + r₃ + r₄) k ℓ da db = true := by
  have h₄' : checkShiftsRange r₄ (k + (r₁ + r₂ + r₃)) ℓ da db = true := by
    rwa [← Nat.add_assoc, ← Nat.add_assoc]
  exact checkShiftsRange_add (r₁ + r₂ + r₃) r₄ k ℓ da db
    (checkShiftsRange_add3 r₁ r₂ r₃ k ℓ da db h₁ h₂ h₃) h₄'

private lemma sums_of_stringTree {ℓ : ℕ} [NeZero ℓ] (stA stB : StringTree)
    (hlenA : stA.toDigitTree.length = ℓ) (hlenB : stB.toDigitTree.length = ℓ)
    (hsumA : stA.toDigitTree.sumReIm = (0, 0))
    (hsumB : stB.toDigitTree.sumReIm = (1, 1)) :
    (∑ j : ZMod ℓ, seqOfDigits ℓ stA.toString j) = 0 ∧
      (∑ j : ZMod ℓ, seqOfDigits ℓ stB.toString j) = ⟨1, 1⟩ := by
  refine ⟨?_, ?_⟩
  · rw [sum_seqOfDigits_of_stringTree stA hlenA, hsumA]
    rfl
  · rw [sum_seqOfDigits_of_stringTree stB hlenB, hsumB]

private lemma reversible_of_stringTree {ℓ : ℕ} [NeZero ℓ] (stA stB : StringTree)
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

private lemma midpoint_psd_of_stringTree (m : ℕ) [NeZero m] (stA stB : StringTree)
    (hlenA : stA.toDigitTree.length = 2 * m) (hlenB : stB.toDigitTree.length = 2 * m)
    (hsumA : stA.toDigitTree.sumReIm = (0, 0))
    (hsumB : stB.toDigitTree.sumReIm = (1, 1))
    (a b : ℤ × ℤ)
    (haltA : stA.toDigitTree.altSum.2.1 = a) (haltB : stB.toDigitTree.altSum.2.1 = b)
    (pA pB : ℝ)
    (hpA : ((4 * (a.1 ^ 2 + a.2 ^ 2) : ℤ) : ℝ) = pA)
    (hpB : (((2 * b.1 - 1) ^ 2 + (2 * b.2 - 1) ^ 2 : ℤ) : ℝ) = pB) :
    ZMod.powerSpectralDensity (fun j : ZMod (2 * m) ↦
        (seqOfDigits (2 * m) stA.toString j : ℂ)) (m : ZMod (2 * m)) = pA ∧
      ZMod.powerSpectralDensity (fun j : ZMod (2 * m) ↦
        (seqOfDigits (2 * m) stB.toString j : ℂ)) (m : ZMod (2 * m)) = pB := by
  have hsA : (∑ j : ZMod (2 * m), seqOfDigits (2 * m) stA.toString j) = 0 := by
    rw [sum_seqOfDigits_of_stringTree stA hlenA, hsumA]
    rfl
  have hsB : (∑ j : ZMod (2 * m), seqOfDigits (2 * m) stB.toString j) = ⟨1, 1⟩ := by
    rw [sum_seqOfDigits_of_stringTree stB hlenB, hsumB]
  have heA : ZMod.evenIndexSum m (seqOfDigits (2 * m) stA.toString) = ⟨a.1, a.2⟩ := by
    rw [evenIndexSum_seqOfDigits_of_stringTree stA hlenA, haltA]
  have heB : ZMod.evenIndexSum m (seqOfDigits (2 * m) stB.toString) = ⟨b.1, b.2⟩ := by
    rw [evenIndexSum_seqOfDigits_of_stringTree stB hlenB, haltB]
  refine ⟨?_, ?_⟩
  · rw [ZMod.powerSpectralDensity_midpoint_of_sum_eq_zero hsA, heA]
    simpa using hpA
  · rw [ZMod.powerSpectralDensity_midpoint_of_sum_eq_one_add_I hsB, heB]
    simpa using hpB

/-! ### Length 42 -/

section Length42

/-- Balanced chunk tree for the length-`42` sequence `A_42`. -/
@[expose] def stA42 : StringTree :=
  .node (.node (.node (.leaf "0200301") (.leaf "2032311")) (.leaf "1031322"))
    (.node (.node (.leaf "2223130") (.leaf "1113230")) (.leaf "2103002"))

/-- Balanced chunk tree for the length-`42` sequence `B_42`. -/
@[expose] def stB42 : StringTree :=
  .node (.node (.node (.leaf "0233320") (.leaf "1210113")) (.leaf "0311032"))
    (.node (.node (.leaf "1230113") (.leaf "0311012")) (.leaf "1023332"))

/-- Explicit length-`42` quaternary sequence `A_42 : ZMod 42 → GaussianInt`. -/
@[expose] def seqA42 : ZMod 42 → GaussianInt := seqOfDigits 42 stA42.toString

/-- Explicit length-`42` quaternary sequence `B_42 : ZMod 42 → GaussianInt`. -/
@[expose] def seqB42 : ZMod 42 → GaussianInt := seqOfDigits 42 stB42.toString

/-- Definitional equation for `seqA42`. -/
theorem seqA42_def : seqA42 = seqOfDigits 42 stA42.toString := rfl

/-- Definitional equation for `seqB42`. -/
theorem seqB42_def : seqB42 = seqOfDigits 42 stB42.toString := rfl

/-- `(seqA42, seqB42)` is a quaternary Legendre pair of length `42`. -/
theorem isQuaternaryLegendrePair_42 : ZMod.IsQuaternaryLegendrePair seqA42 seqB42 := by
  have hs1 :
      checkShiftsRange 11 1 42 stA42.toDigitTree.toList stB42.toDigitTree.toList = true := rfl
  have hs2 :
      checkShiftsRange 10 12 42 stA42.toDigitTree.toList stB42.toDigitTree.toList = true := rfl
  rw [seqA42_def, seqB42_def]
  exact isQuaternaryLegendrePair_of_stringTree (by omega) (by omega) stA42 stB42 rfl rfl rfl rfl
    (checkShiftsRange_add 11 10 1 42 _ _ hs1 hs2)

/-- Normalization sums of `(seqA42, seqB42)`: `∑ j, A_42 j = 0` and `∑ j, B_42 j = 1 + i`. -/
theorem sums_42 : (∑ j, seqA42 j) = 0 ∧ (∑ j, seqB42 j) = ⟨1, 1⟩ := by
  rw [seqA42_def, seqB42_def]
  exact sums_of_stringTree stA42 stB42 rfl rfl rfl rfl

/-- All four inverse Gray rows of `(seqA42, seqB42)` are `Function.Even`. -/
theorem reversible_42 :
    Function.Even (ZMod.grayRowPos seqA42) ∧ Function.Even (ZMod.grayRowNeg seqA42) ∧
      Function.Even (ZMod.grayRowPos seqB42) ∧ Function.Even (ZMod.grayRowNeg seqB42) := by
  rw [seqA42_def, seqB42_def]
  exact reversible_of_stringTree stA42 stB42 rfl rfl rfl rfl rfl rfl

/-- Midpoint power-spectral split `(PSD(A_42, 21), PSD(B_42, 21)) = (4, 82)`. -/
theorem midpoint_psd_42 :
    ZMod.powerSpectralDensity (fun j ↦ (seqA42 j : ℂ)) (21 : ZMod 42) = 4 ∧
      ZMod.powerSpectralDensity (fun j ↦ (seqB42 j : ℂ)) (21 : ZMod 42) = 82 := by
  rw [seqA42_def, seqB42_def]
  exact midpoint_psd_of_stringTree 21 stA42 stB42 rfl rfl rfl rfl (1, 0) (5, 0) rfl rfl
    4 82 (by norm_num) (by norm_num)

/-- Existence of a quaternary Legendre pair of length `42`. -/
theorem exists_qlp_42 :
    ∃ A B : ZMod 42 → GaussianInt, ZMod.IsQuaternaryLegendrePair A B :=
  ⟨seqA42, seqB42, isQuaternaryLegendrePair_42⟩

end Length42

/-! ### Length 46 -/

section Length46

/-- Balanced chunk tree for the length-`46` sequence `A_46`. -/
@[expose] def stA46 : StringTree :=
  .node (.node (.node (.leaf "32022000") (.leaf "13023311")) (.leaf "1203213"))
    (.node (.node (.leaf "13123021") (.leaf "11332031")) (.leaf "0002202"))

/-- Balanced chunk tree for the length-`46` sequence `B_46`. -/
@[expose] def stB46 : StringTree :=
  .node (.node (.node (.leaf "02221113") (.leaf "32130001")) (.leaf "0130233"))
    (.node (.node (.leaf "13320310") (.leaf "10003123")) (.leaf "3111222"))

/-- Explicit length-`46` quaternary sequence `A_46 : ZMod 46 → GaussianInt`. -/
@[expose] def seqA46 : ZMod 46 → GaussianInt := seqOfDigits 46 stA46.toString

/-- Explicit length-`46` quaternary sequence `B_46 : ZMod 46 → GaussianInt`. -/
@[expose] def seqB46 : ZMod 46 → GaussianInt := seqOfDigits 46 stB46.toString

/-- Definitional equation for `seqA46`. -/
theorem seqA46_def : seqA46 = seqOfDigits 46 stA46.toString := rfl

/-- Definitional equation for `seqB46`. -/
theorem seqB46_def : seqB46 = seqOfDigits 46 stB46.toString := rfl

/-- `(seqA46, seqB46)` is a quaternary Legendre pair of length `46`. -/
theorem isQuaternaryLegendrePair_46 : ZMod.IsQuaternaryLegendrePair seqA46 seqB46 := by
  have hs1 :
      checkShiftsRange 12 1 46 stA46.toDigitTree.toList stB46.toDigitTree.toList = true := rfl
  have hs2 :
      checkShiftsRange 11 13 46 stA46.toDigitTree.toList stB46.toDigitTree.toList = true := rfl
  rw [seqA46_def, seqB46_def]
  exact isQuaternaryLegendrePair_of_stringTree (by omega) (by omega) stA46 stB46 rfl rfl rfl rfl
    (checkShiftsRange_add 12 11 1 46 _ _ hs1 hs2)

/-- Normalization sums of `(seqA46, seqB46)`: `∑ j, A_46 j = 0` and `∑ j, B_46 j = 1 + i`. -/
theorem sums_46 : (∑ j, seqA46 j) = 0 ∧ (∑ j, seqB46 j) = ⟨1, 1⟩ := by
  rw [seqA46_def, seqB46_def]
  exact sums_of_stringTree stA46 stB46 rfl rfl rfl rfl

/-- All four inverse Gray rows of `(seqA46, seqB46)` are `Function.Even`. -/
theorem reversible_46 :
    Function.Even (ZMod.grayRowPos seqA46) ∧ Function.Even (ZMod.grayRowNeg seqA46) ∧
      Function.Even (ZMod.grayRowPos seqB46) ∧ Function.Even (ZMod.grayRowNeg seqB46) := by
  rw [seqA46_def, seqB46_def]
  exact reversible_of_stringTree stA46 stB46 rfl rfl rfl rfl rfl rfl

/-- Midpoint power-spectral split `(PSD(A_46, 23), PSD(B_46, 23)) = (68, 26)`. -/
theorem midpoint_psd_46 :
    ZMod.powerSpectralDensity (fun j ↦ (seqA46 j : ℂ)) (23 : ZMod 46) = 68 ∧
      ZMod.powerSpectralDensity (fun j ↦ (seqB46 j : ℂ)) (23 : ZMod 46) = 26 := by
  rw [seqA46_def, seqB46_def]
  exact midpoint_psd_of_stringTree 23 stA46 stB46 rfl rfl rfl rfl (4, 1) (3, 0) rfl rfl
    68 26 (by norm_num) (by norm_num)

/-- Existence of a quaternary Legendre pair of length `46`. -/
theorem exists_qlp_46 :
    ∃ A B : ZMod 46 → GaussianInt, ZMod.IsQuaternaryLegendrePair A B :=
  ⟨seqA46, seqB46, isQuaternaryLegendrePair_46⟩

end Length46

/-! ### Length 52 -/

section Length52

/-- Balanced chunk tree for the length-`52` sequence `A_52`. -/
@[expose] def stA52 : StringTree :=
  .node (.node (.node (.leaf "001212202") (.leaf "231233010")) (.leaf "02320301"))
    (.node (.node (.leaf "010302320") (.leaf "010332132")) (.leaf "20221210"))

/-- Balanced chunk tree for the length-`52` sequence `B_52`. -/
@[expose] def stB52 : StringTree :=
  .node (.node (.node (.leaf "320100331") (.leaf "133120231")) (.leaf "33221011"))
    (.node (.node (.leaf "011012233") (.leaf "132021331")) (.leaf "13300102"))

/-- Explicit length-`52` quaternary sequence `A_52 : ZMod 52 → GaussianInt`. -/
@[expose] def seqA52 : ZMod 52 → GaussianInt := seqOfDigits 52 stA52.toString

/-- Explicit length-`52` quaternary sequence `B_52 : ZMod 52 → GaussianInt`. -/
@[expose] def seqB52 : ZMod 52 → GaussianInt := seqOfDigits 52 stB52.toString

/-- Definitional equation for `seqA52`. -/
theorem seqA52_def : seqA52 = seqOfDigits 52 stA52.toString := rfl

/-- Definitional equation for `seqB52`. -/
theorem seqB52_def : seqB52 = seqOfDigits 52 stB52.toString := rfl

/-- `(seqA52, seqB52)` is a quaternary Legendre pair of length `52`. -/
theorem isQuaternaryLegendrePair_52 : ZMod.IsQuaternaryLegendrePair seqA52 seqB52 := by
  have hs1 :
      checkShiftsRange 13 1 52 stA52.toDigitTree.toList stB52.toDigitTree.toList = true := rfl
  have hs2 :
      checkShiftsRange 13 14 52 stA52.toDigitTree.toList stB52.toDigitTree.toList = true := rfl
  rw [seqA52_def, seqB52_def]
  exact isQuaternaryLegendrePair_of_stringTree (by omega) (by omega) stA52 stB52 rfl rfl rfl rfl
    (checkShiftsRange_add 13 13 1 52 _ _ hs1 hs2)

/-- Normalization sums of `(seqA52, seqB52)`: `∑ j, A_52 j = 0` and `∑ j, B_52 j = 1 + i`. -/
theorem sums_52 : (∑ j, seqA52 j) = 0 ∧ (∑ j, seqB52 j) = ⟨1, 1⟩ := by
  rw [seqA52_def, seqB52_def]
  exact sums_of_stringTree stA52 stB52 rfl rfl rfl rfl

/-- All four inverse Gray rows of `(seqA52, seqB52)` are `Function.Even`. -/
theorem reversible_52 :
    Function.Even (ZMod.grayRowPos seqA52) ∧ Function.Even (ZMod.grayRowNeg seqA52) ∧
      Function.Even (ZMod.grayRowPos seqB52) ∧ Function.Even (ZMod.grayRowNeg seqB52) := by
  rw [seqA52_def, seqB52_def]
  exact reversible_of_stringTree stA52 stB52 rfl rfl rfl rfl rfl rfl

/-- Midpoint power-spectral split `(PSD(A_52, 26), PSD(B_52, 26)) = (16, 90)`. -/
theorem midpoint_psd_52 :
    ZMod.powerSpectralDensity (fun j ↦ (seqA52 j : ℂ)) (26 : ZMod 52) = 16 ∧
      ZMod.powerSpectralDensity (fun j ↦ (seqB52 j : ℂ)) (26 : ZMod 52) = 90 := by
  rw [seqA52_def, seqB52_def]
  exact midpoint_psd_of_stringTree 26 stA52 stB52 rfl rfl rfl rfl (2, 0) (5, -1) rfl rfl
    16 90 (by norm_num) (by norm_num)

/-- Existence of a quaternary Legendre pair of length `52`. -/
theorem exists_qlp_52 :
    ∃ A B : ZMod 52 → GaussianInt, ZMod.IsQuaternaryLegendrePair A B :=
  ⟨seqA52, seqB52, isQuaternaryLegendrePair_52⟩

end Length52

/-! ### Length 58 -/

section Length58

/-- Balanced chunk tree for the length-`58` sequence `A_58`. -/
@[expose] def stA58 : StringTree :=
  .node (.node (.node (.leaf "3322100120") (.leaf "2211220233")) (.leaf "130020300"))
    (.node (.node (.leaf "1003020031") (.leaf "3320221122")) (.leaf "021001223"))

/-- Balanced chunk tree for the length-`58` sequence `B_58`. -/
@[expose] def stB58 : StringTree :=
  .node (.node (.node (.leaf "0212103032") (.leaf "1230223010")) (.leaf "103320131"))
    (.node (.node (.leaf "1131023301") (.leaf "0103220321")) (.leaf "230301212"))

/-- Explicit length-`58` quaternary sequence `A_58 : ZMod 58 → GaussianInt`. -/
@[expose] def seqA58 : ZMod 58 → GaussianInt := seqOfDigits 58 stA58.toString

/-- Explicit length-`58` quaternary sequence `B_58 : ZMod 58 → GaussianInt`. -/
@[expose] def seqB58 : ZMod 58 → GaussianInt := seqOfDigits 58 stB58.toString

/-- Definitional equation for `seqA58`. -/
theorem seqA58_def : seqA58 = seqOfDigits 58 stA58.toString := rfl

/-- Definitional equation for `seqB58`. -/
theorem seqB58_def : seqB58 = seqOfDigits 58 stB58.toString := rfl

/-- `(seqA58, seqB58)` is a quaternary Legendre pair of length `58`. -/
theorem isQuaternaryLegendrePair_58 : ZMod.IsQuaternaryLegendrePair seqA58 seqB58 := by
  have hs1 :
      checkShiftsRange 15 1 58 stA58.toDigitTree.toList stB58.toDigitTree.toList = true := rfl
  have hs2 :
      checkShiftsRange 14 16 58 stA58.toDigitTree.toList stB58.toDigitTree.toList = true := rfl
  rw [seqA58_def, seqB58_def]
  exact isQuaternaryLegendrePair_of_stringTree (by omega) (by omega) stA58 stB58 rfl rfl rfl rfl
    (checkShiftsRange_add 15 14 1 58 _ _ hs1 hs2)

/-- Normalization sums of `(seqA58, seqB58)`: `∑ j, A_58 j = 0` and `∑ j, B_58 j = 1 + i`. -/
theorem sums_58 : (∑ j, seqA58 j) = 0 ∧ (∑ j, seqB58 j) = ⟨1, 1⟩ := by
  rw [seqA58_def, seqB58_def]
  exact sums_of_stringTree stA58 stB58 rfl rfl rfl rfl

/-- All four inverse Gray rows of `(seqA58, seqB58)` are `Function.Even`. -/
theorem reversible_58 :
    Function.Even (ZMod.grayRowPos seqA58) ∧ Function.Even (ZMod.grayRowNeg seqA58) ∧
      Function.Even (ZMod.grayRowPos seqB58) ∧ Function.Even (ZMod.grayRowNeg seqB58) := by
  rw [seqA58_def, seqB58_def]
  exact reversible_of_stringTree stA58 stB58 rfl rfl rfl rfl rfl rfl

/-- Midpoint power-spectral split `(PSD(A_58, 29), PSD(B_58, 29)) = (20, 98)`. -/
theorem midpoint_psd_58 :
    ZMod.powerSpectralDensity (fun j ↦ (seqA58 j : ℂ)) (29 : ZMod 58) = 20 ∧
      ZMod.powerSpectralDensity (fun j ↦ (seqB58 j : ℂ)) (29 : ZMod 58) = 98 := by
  rw [seqA58_def, seqB58_def]
  exact midpoint_psd_of_stringTree 29 stA58 stB58 rfl rfl rfl rfl (-2, 1) (-3, 4) rfl rfl
    20 98 (by norm_num) (by norm_num)

/-- Existence of a quaternary Legendre pair of length `58`. -/
theorem exists_qlp_58 :
    ∃ A B : ZMod 58 → GaussianInt, ZMod.IsQuaternaryLegendrePair A B :=
  ⟨seqA58, seqB58, isQuaternaryLegendrePair_58⟩

end Length58

/-! ### Length 66 -/

section Length66

/-- Balanced chunk tree for the length-`66` sequence `A_66`. -/
@[expose] def stA66 : StringTree :=
  .node
    (.node (.node (.leaf "221301003") (.leaf "12210022"))
      (.node (.leaf "33133331") (.leaf "03011122")))
    (.node (.node (.leaf "022111030") (.leaf "13333133"))
      (.node (.leaf "22001221") (.leaf "30010312")))

/-- Balanced chunk tree for the length-`66` sequence `B_66`. -/
@[expose] def stB66 : StringTree :=
  .node
    (.node (.node (.leaf "103032001") (.leaf "10313311"))
      (.node (.leaf "20021213") (.leaf "23220202")))
    (.node (.node (.leaf "020202232") (.leaf "31212002"))
      (.node (.leaf "11331301") (.leaf "10023030")))

/-- Explicit length-`66` quaternary sequence `A_66 : ZMod 66 → GaussianInt`. -/
@[expose] def seqA66 : ZMod 66 → GaussianInt := seqOfDigits 66 stA66.toString

/-- Explicit length-`66` quaternary sequence `B_66 : ZMod 66 → GaussianInt`. -/
@[expose] def seqB66 : ZMod 66 → GaussianInt := seqOfDigits 66 stB66.toString

/-- Definitional equation for `seqA66`. -/
theorem seqA66_def : seqA66 = seqOfDigits 66 stA66.toString := rfl

/-- Definitional equation for `seqB66`. -/
theorem seqB66_def : seqB66 = seqOfDigits 66 stB66.toString := rfl

/-- `(seqA66, seqB66)` is a quaternary Legendre pair of length `66`. -/
theorem isQuaternaryLegendrePair_66 : ZMod.IsQuaternaryLegendrePair seqA66 seqB66 := by
  have hs1 :
      checkShiftsRange 11 1 66 stA66.toDigitTree.toList stB66.toDigitTree.toList = true := rfl
  have hs2 :
      checkShiftsRange 11 12 66 stA66.toDigitTree.toList stB66.toDigitTree.toList = true := rfl
  have hs3 :
      checkShiftsRange 11 23 66 stA66.toDigitTree.toList stB66.toDigitTree.toList = true := rfl
  rw [seqA66_def, seqB66_def]
  exact isQuaternaryLegendrePair_of_stringTree (by omega) (by omega) stA66 stB66 rfl rfl rfl rfl
    (checkShiftsRange_add3 11 11 11 1 66 _ _ hs1 hs2 hs3)

/-- Normalization sums of `(seqA66, seqB66)`: `∑ j, A_66 j = 0` and `∑ j, B_66 j = 1 + i`. -/
theorem sums_66 : (∑ j, seqA66 j) = 0 ∧ (∑ j, seqB66 j) = ⟨1, 1⟩ := by
  rw [seqA66_def, seqB66_def]
  exact sums_of_stringTree stA66 stB66 rfl rfl rfl rfl

/-- All four inverse Gray rows of `(seqA66, seqB66)` are `Function.Even`. -/
theorem reversible_66 :
    Function.Even (ZMod.grayRowPos seqA66) ∧ Function.Even (ZMod.grayRowNeg seqA66) ∧
      Function.Even (ZMod.grayRowPos seqB66) ∧ Function.Even (ZMod.grayRowNeg seqB66) := by
  rw [seqA66_def, seqB66_def]
  exact reversible_of_stringTree stA66 stB66 rfl rfl rfl rfl rfl rfl

/-- Midpoint power-spectral split `(PSD(A_66, 33), PSD(B_66, 33)) = (4, 130)`. -/
theorem midpoint_psd_66 :
    ZMod.powerSpectralDensity (fun j ↦ (seqA66 j : ℂ)) (33 : ZMod 66) = 4 ∧
      ZMod.powerSpectralDensity (fun j ↦ (seqB66 j : ℂ)) (33 : ZMod 66) = 130 := by
  rw [seqA66_def, seqB66_def]
  exact midpoint_psd_of_stringTree 33 stA66 stB66 rfl rfl rfl rfl (-1, 0) (-4, -3) rfl rfl
    4 130 (by norm_num) (by norm_num)

/-- Existence of a quaternary Legendre pair of length `66`. -/
theorem exists_qlp_66 :
    ∃ A B : ZMod 66 → GaussianInt, ZMod.IsQuaternaryLegendrePair A B :=
  ⟨seqA66, seqB66, isQuaternaryLegendrePair_66⟩

end Length66

/-! ### Length 72 -/

section Length72

/-- Balanced chunk tree for the length-`72` sequence `A_72`. -/
@[expose] def stA72 : StringTree :=
  .node
    (.node (.node (.leaf "230131222") (.leaf "303001231"))
      (.node (.leaf "220111031") (.leaf "310032023")))
    (.node (.node (.leaf "232023001") (.leaf "313011102"))
      (.node (.leaf "213210030") (.leaf "322213103")))

/-- Balanced chunk tree for the length-`72` sequence `B_72`. -/
@[expose] def stB72 : StringTree :=
  .node
    (.node (.node (.leaf "100301210") (.leaf "313002333"))
      (.node (.leaf "220201230") (.leaf "111231022")))
    (.node (.node (.leaf "222013211") (.leaf "103210202"))
      (.node (.leaf "233320031") (.leaf "301210300")))

/-- Explicit length-`72` quaternary sequence `A_72 : ZMod 72 → GaussianInt`. -/
@[expose] def seqA72 : ZMod 72 → GaussianInt := seqOfDigits 72 stA72.toString

/-- Explicit length-`72` quaternary sequence `B_72 : ZMod 72 → GaussianInt`. -/
@[expose] def seqB72 : ZMod 72 → GaussianInt := seqOfDigits 72 stB72.toString

/-- Definitional equation for `seqA72`. -/
theorem seqA72_def : seqA72 = seqOfDigits 72 stA72.toString := rfl

/-- Definitional equation for `seqB72`. -/
theorem seqB72_def : seqB72 = seqOfDigits 72 stB72.toString := rfl

/-- `(seqA72, seqB72)` is a quaternary Legendre pair of length `72`. -/
theorem isQuaternaryLegendrePair_72 : ZMod.IsQuaternaryLegendrePair seqA72 seqB72 := by
  have hs1 :
      checkShiftsRange 12 1 72 stA72.toDigitTree.toList stB72.toDigitTree.toList = true := rfl
  have hs2 :
      checkShiftsRange 12 13 72 stA72.toDigitTree.toList stB72.toDigitTree.toList = true := rfl
  have hs3 :
      checkShiftsRange 12 25 72 stA72.toDigitTree.toList stB72.toDigitTree.toList = true := rfl
  rw [seqA72_def, seqB72_def]
  exact isQuaternaryLegendrePair_of_stringTree (by omega) (by omega) stA72 stB72 rfl rfl rfl rfl
    (checkShiftsRange_add3 12 12 12 1 72 _ _ hs1 hs2 hs3)

/-- Normalization sums of `(seqA72, seqB72)`: `∑ j, A_72 j = 0` and `∑ j, B_72 j = 1 + i`. -/
theorem sums_72 : (∑ j, seqA72 j) = 0 ∧ (∑ j, seqB72 j) = ⟨1, 1⟩ := by
  rw [seqA72_def, seqB72_def]
  exact sums_of_stringTree stA72 stB72 rfl rfl rfl rfl

/-- All four inverse Gray rows of `(seqA72, seqB72)` are `Function.Even`. -/
theorem reversible_72 :
    Function.Even (ZMod.grayRowPos seqA72) ∧ Function.Even (ZMod.grayRowNeg seqA72) ∧
      Function.Even (ZMod.grayRowPos seqB72) ∧ Function.Even (ZMod.grayRowNeg seqB72) := by
  rw [seqA72_def, seqB72_def]
  exact reversible_of_stringTree stA72 stB72 rfl rfl rfl rfl rfl rfl

/-- Midpoint power-spectral split `(PSD(A_72, 36), PSD(B_72, 36)) = (64, 82)`. -/
theorem midpoint_psd_72 :
    ZMod.powerSpectralDensity (fun j ↦ (seqA72 j : ℂ)) (36 : ZMod 72) = 64 ∧
      ZMod.powerSpectralDensity (fun j ↦ (seqB72 j : ℂ)) (36 : ZMod 72) = 82 := by
  rw [seqA72_def, seqB72_def]
  exact midpoint_psd_of_stringTree 36 stA72 stB72 rfl rfl rfl rfl (0, 4) (1, 5) rfl rfl
    64 82 (by norm_num) (by norm_num)

/-- Existence of a quaternary Legendre pair of length `72`. -/
theorem exists_qlp_72 :
    ∃ A B : ZMod 72 → GaussianInt, ZMod.IsQuaternaryLegendrePair A B :=
  ⟨seqA72, seqB72, isQuaternaryLegendrePair_72⟩

end Length72

/-! ### Length 80 -/

section Length80

/-- Balanced chunk tree for the length-`80` sequence `A_80`. -/
@[expose] def stA80 : StringTree :=
  .node
    (.node (.node (.leaf "2310113101") (.leaf "1131033220"))
      (.node (.leaf "2200233203") (.leaf "3313001212")))
    (.node (.node (.leaf "2212100313") (.leaf "3302332002"))
      (.node (.leaf "2022330131") (.leaf "1101311013")))

/-- Balanced chunk tree for the length-`80` sequence `B_80`. -/
@[expose] def stB80 : StringTree :=
  .node
    (.node (.node (.leaf "1032213013") (.leaf "3001010333"))
      (.node (.leaf "2113111230") (.leaf "3120220231")))
    (.node (.node (.leaf "2132022021") (.leaf "3032111311"))
      (.node (.leaf "2333010100") (.leaf "3310312230")))

/-- Explicit length-`80` quaternary sequence `A_80 : ZMod 80 → GaussianInt`. -/
@[expose] def seqA80 : ZMod 80 → GaussianInt := seqOfDigits 80 stA80.toString

/-- Explicit length-`80` quaternary sequence `B_80 : ZMod 80 → GaussianInt`. -/
@[expose] def seqB80 : ZMod 80 → GaussianInt := seqOfDigits 80 stB80.toString

/-- Definitional equation for `seqA80`. -/
theorem seqA80_def : seqA80 = seqOfDigits 80 stA80.toString := rfl

/-- Definitional equation for `seqB80`. -/
theorem seqB80_def : seqB80 = seqOfDigits 80 stB80.toString := rfl

/-- `(seqA80, seqB80)` is a quaternary Legendre pair of length `80`. -/
theorem isQuaternaryLegendrePair_80 : ZMod.IsQuaternaryLegendrePair seqA80 seqB80 := by
  have hs1 :
      checkShiftsRange 10 1 80 stA80.toDigitTree.toList stB80.toDigitTree.toList = true := rfl
  have hs2 :
      checkShiftsRange 10 11 80 stA80.toDigitTree.toList stB80.toDigitTree.toList = true := rfl
  have hs3 :
      checkShiftsRange 10 21 80 stA80.toDigitTree.toList stB80.toDigitTree.toList = true := rfl
  have hs4 :
      checkShiftsRange 10 31 80 stA80.toDigitTree.toList stB80.toDigitTree.toList = true := rfl
  rw [seqA80_def, seqB80_def]
  exact isQuaternaryLegendrePair_of_stringTree (by omega) (by omega) stA80 stB80 rfl rfl rfl rfl
    (checkShiftsRange_add4 10 10 10 10 1 80 _ _ hs1 hs2 hs3 hs4)

/-- Normalization sums of `(seqA80, seqB80)`: `∑ j, A_80 j = 0` and `∑ j, B_80 j = 1 + i`. -/
theorem sums_80 : (∑ j, seqA80 j) = 0 ∧ (∑ j, seqB80 j) = ⟨1, 1⟩ := by
  rw [seqA80_def, seqB80_def]
  exact sums_of_stringTree stA80 stB80 rfl rfl rfl rfl

/-- All four inverse Gray rows of `(seqA80, seqB80)` are `Function.Even`. -/
theorem reversible_80 :
    Function.Even (ZMod.grayRowPos seqA80) ∧ Function.Even (ZMod.grayRowNeg seqA80) ∧
      Function.Even (ZMod.grayRowPos seqB80) ∧ Function.Even (ZMod.grayRowNeg seqB80) := by
  rw [seqA80_def, seqB80_def]
  exact reversible_of_stringTree stA80 stB80 rfl rfl rfl rfl rfl rfl

/-- Midpoint power-spectral split `(PSD(A_80, 40), PSD(B_80, 40)) = (32, 130)`. -/
theorem midpoint_psd_80 :
    ZMod.powerSpectralDensity (fun j ↦ (seqA80 j : ℂ)) (40 : ZMod 80) = 32 ∧
      ZMod.powerSpectralDensity (fun j ↦ (seqB80 j : ℂ)) (40 : ZMod 80) = 130 := by
  rw [seqA80_def, seqB80_def]
  exact midpoint_psd_of_stringTree 40 stA80 stB80 rfl rfl rfl rfl (2, 2) (-1, -5) rfl rfl
    32 130 (by norm_num) (by norm_num)

/-- Existence of a quaternary Legendre pair of length `80`. -/
theorem exists_qlp_80 :
    ∃ A B : ZMod 80 → GaussianInt, ZMod.IsQuaternaryLegendrePair A B :=
  ⟨seqA80, seqB80, isQuaternaryLegendrePair_80⟩

end Length80

/-! ### Main Existence Theorem and Hadamard Matrix Corollaries -/

/-- Main existence theorem (`\ref{thm:pairs}`): quaternary Legendre pairs exist at lengths
`42`, `46`, `52`, `58`, `66`, `72`, and `80`. -/
theorem exists_qlp_42_46_52_58_66_72_80 :
    (∃ A B : ZMod 42 → GaussianInt, ZMod.IsQuaternaryLegendrePair A B) ∧
    (∃ A B : ZMod 46 → GaussianInt, ZMod.IsQuaternaryLegendrePair A B) ∧
    (∃ A B : ZMod 52 → GaussianInt, ZMod.IsQuaternaryLegendrePair A B) ∧
    (∃ A B : ZMod 58 → GaussianInt, ZMod.IsQuaternaryLegendrePair A B) ∧
    (∃ A B : ZMod 66 → GaussianInt, ZMod.IsQuaternaryLegendrePair A B) ∧
    (∃ A B : ZMod 72 → GaussianInt, ZMod.IsQuaternaryLegendrePair A B) ∧
    (∃ A B : ZMod 80 → GaussianInt, ZMod.IsQuaternaryLegendrePair A B) :=
  ⟨exists_qlp_42, exists_qlp_46, exists_qlp_52, exists_qlp_58, exists_qlp_66,
    exists_qlp_72, exists_qlp_80⟩

section HadamardCorollaries

/-- Existence of a quaternary Hadamard matrix of order `86` over `GaussianInt`. -/
theorem exists_quaternaryHadamard_86 :
    ∃ H : Matrix (Fin 86) (Fin 86) GaussianInt, H.IsHadamard :=
  exists_quaternaryHadamard_of_isQuaternaryLegendrePair (by decide) isQuaternaryLegendrePair_42

/-- Existence of a fourth-root complex quaternary Hadamard matrix of order `86`. -/
theorem exists_complex_quaternaryHadamard_86 :
    ∃ H : Matrix (Fin 86) (Fin 86) ℂ, H.IsHadamard ∧ ∀ i j, H i j ^ 4 = 1 :=
  exists_complex_quaternaryHadamard_of_isQuaternaryLegendrePair (by decide)
    isQuaternaryLegendrePair_42

/-- Existence of a binary Hadamard matrix of order `172` over `ℤ`. -/
theorem exists_binaryHadamard_172 :
    ∃ K : Matrix (Fin 172) (Fin 172) ℤ, K.IsHadamard :=
  exists_binaryHadamard_of_isQuaternaryLegendrePair (by decide) isQuaternaryLegendrePair_42

/-- Existence of a real `±1` binary Hadamard matrix of order `172`. -/
theorem exists_real_binaryHadamard_172 :
    ∃ K : Matrix (Fin 172) (Fin 172) ℝ, K.IsHadamard ∧ ∀ i j, K i j = 1 ∨ K i j = -1 :=
  exists_real_binaryHadamard_of_isQuaternaryLegendrePair (by decide) isQuaternaryLegendrePair_42

/-- Existence of a quaternary Hadamard matrix of order `94` over `GaussianInt`. -/
theorem exists_quaternaryHadamard_94 :
    ∃ H : Matrix (Fin 94) (Fin 94) GaussianInt, H.IsHadamard :=
  exists_quaternaryHadamard_of_isQuaternaryLegendrePair (by decide) isQuaternaryLegendrePair_46

/-- Existence of a fourth-root complex quaternary Hadamard matrix of order `94`. -/
theorem exists_complex_quaternaryHadamard_94 :
    ∃ H : Matrix (Fin 94) (Fin 94) ℂ, H.IsHadamard ∧ ∀ i j, H i j ^ 4 = 1 :=
  exists_complex_quaternaryHadamard_of_isQuaternaryLegendrePair (by decide)
    isQuaternaryLegendrePair_46

/-- Existence of a binary Hadamard matrix of order `188` over `ℤ`. -/
theorem exists_binaryHadamard_188 :
    ∃ K : Matrix (Fin 188) (Fin 188) ℤ, K.IsHadamard :=
  exists_binaryHadamard_of_isQuaternaryLegendrePair (by decide) isQuaternaryLegendrePair_46

/-- Existence of a real `±1` binary Hadamard matrix of order `188`. -/
theorem exists_real_binaryHadamard_188 :
    ∃ K : Matrix (Fin 188) (Fin 188) ℝ, K.IsHadamard ∧ ∀ i j, K i j = 1 ∨ K i j = -1 :=
  exists_real_binaryHadamard_of_isQuaternaryLegendrePair (by decide) isQuaternaryLegendrePair_46

/-- Existence of a quaternary Hadamard matrix of order `106` over `GaussianInt`. -/
theorem exists_quaternaryHadamard_106 :
    ∃ H : Matrix (Fin 106) (Fin 106) GaussianInt, H.IsHadamard :=
  exists_quaternaryHadamard_of_isQuaternaryLegendrePair (by decide) isQuaternaryLegendrePair_52

/-- Existence of a fourth-root complex quaternary Hadamard matrix of order `106`. -/
theorem exists_complex_quaternaryHadamard_106 :
    ∃ H : Matrix (Fin 106) (Fin 106) ℂ, H.IsHadamard ∧ ∀ i j, H i j ^ 4 = 1 :=
  exists_complex_quaternaryHadamard_of_isQuaternaryLegendrePair (by decide)
    isQuaternaryLegendrePair_52

/-- Existence of a binary Hadamard matrix of order `212` over `ℤ`. -/
theorem exists_binaryHadamard_212 :
    ∃ K : Matrix (Fin 212) (Fin 212) ℤ, K.IsHadamard :=
  exists_binaryHadamard_of_isQuaternaryLegendrePair (by decide) isQuaternaryLegendrePair_52

/-- Existence of a real `±1` binary Hadamard matrix of order `212`. -/
theorem exists_real_binaryHadamard_212 :
    ∃ K : Matrix (Fin 212) (Fin 212) ℝ, K.IsHadamard ∧ ∀ i j, K i j = 1 ∨ K i j = -1 :=
  exists_real_binaryHadamard_of_isQuaternaryLegendrePair (by decide) isQuaternaryLegendrePair_52

/-- Existence of a quaternary Hadamard matrix of order `118` over `GaussianInt`. -/
theorem exists_quaternaryHadamard_118 :
    ∃ H : Matrix (Fin 118) (Fin 118) GaussianInt, H.IsHadamard :=
  exists_quaternaryHadamard_of_isQuaternaryLegendrePair (by decide) isQuaternaryLegendrePair_58

/-- Existence of a fourth-root complex quaternary Hadamard matrix of order `118`. -/
theorem exists_complex_quaternaryHadamard_118 :
    ∃ H : Matrix (Fin 118) (Fin 118) ℂ, H.IsHadamard ∧ ∀ i j, H i j ^ 4 = 1 :=
  exists_complex_quaternaryHadamard_of_isQuaternaryLegendrePair (by decide)
    isQuaternaryLegendrePair_58

/-- Existence of a binary Hadamard matrix of order `236` over `ℤ`. -/
theorem exists_binaryHadamard_236 :
    ∃ K : Matrix (Fin 236) (Fin 236) ℤ, K.IsHadamard :=
  exists_binaryHadamard_of_isQuaternaryLegendrePair (by decide) isQuaternaryLegendrePair_58

/-- Existence of a real `±1` binary Hadamard matrix of order `236`. -/
theorem exists_real_binaryHadamard_236 :
    ∃ K : Matrix (Fin 236) (Fin 236) ℝ, K.IsHadamard ∧ ∀ i j, K i j = 1 ∨ K i j = -1 :=
  exists_real_binaryHadamard_of_isQuaternaryLegendrePair (by decide) isQuaternaryLegendrePair_58

/-- Existence of a quaternary Hadamard matrix of order `134` over `GaussianInt`. -/
theorem exists_quaternaryHadamard_134 :
    ∃ H : Matrix (Fin 134) (Fin 134) GaussianInt, H.IsHadamard :=
  exists_quaternaryHadamard_of_isQuaternaryLegendrePair (by decide) isQuaternaryLegendrePair_66

/-- Existence of a fourth-root complex quaternary Hadamard matrix of order `134`. -/
theorem exists_complex_quaternaryHadamard_134 :
    ∃ H : Matrix (Fin 134) (Fin 134) ℂ, H.IsHadamard ∧ ∀ i j, H i j ^ 4 = 1 :=
  exists_complex_quaternaryHadamard_of_isQuaternaryLegendrePair (by decide)
    isQuaternaryLegendrePair_66

/-- Existence of a binary Hadamard matrix of order `268` over `ℤ`. -/
theorem exists_binaryHadamard_268 :
    ∃ K : Matrix (Fin 268) (Fin 268) ℤ, K.IsHadamard :=
  exists_binaryHadamard_of_isQuaternaryLegendrePair (by decide) isQuaternaryLegendrePair_66

/-- Existence of a real `±1` binary Hadamard matrix of order `268`. -/
theorem exists_real_binaryHadamard_268 :
    ∃ K : Matrix (Fin 268) (Fin 268) ℝ, K.IsHadamard ∧ ∀ i j, K i j = 1 ∨ K i j = -1 :=
  exists_real_binaryHadamard_of_isQuaternaryLegendrePair (by decide) isQuaternaryLegendrePair_66

/-- Existence of a quaternary Hadamard matrix of order `146` over `GaussianInt`. -/
theorem exists_quaternaryHadamard_146 :
    ∃ H : Matrix (Fin 146) (Fin 146) GaussianInt, H.IsHadamard :=
  exists_quaternaryHadamard_of_isQuaternaryLegendrePair (by decide) isQuaternaryLegendrePair_72

/-- Existence of a fourth-root complex quaternary Hadamard matrix of order `146`. -/
theorem exists_complex_quaternaryHadamard_146 :
    ∃ H : Matrix (Fin 146) (Fin 146) ℂ, H.IsHadamard ∧ ∀ i j, H i j ^ 4 = 1 :=
  exists_complex_quaternaryHadamard_of_isQuaternaryLegendrePair (by decide)
    isQuaternaryLegendrePair_72

/-- Existence of a binary Hadamard matrix of order `292` over `ℤ`. -/
theorem exists_binaryHadamard_292 :
    ∃ K : Matrix (Fin 292) (Fin 292) ℤ, K.IsHadamard :=
  exists_binaryHadamard_of_isQuaternaryLegendrePair (by decide) isQuaternaryLegendrePair_72

/-- Existence of a real `±1` binary Hadamard matrix of order `292`. -/
theorem exists_real_binaryHadamard_292 :
    ∃ K : Matrix (Fin 292) (Fin 292) ℝ, K.IsHadamard ∧ ∀ i j, K i j = 1 ∨ K i j = -1 :=
  exists_real_binaryHadamard_of_isQuaternaryLegendrePair (by decide) isQuaternaryLegendrePair_72

/-- Existence of a quaternary Hadamard matrix of order `162` over `GaussianInt`. -/
theorem exists_quaternaryHadamard_162 :
    ∃ H : Matrix (Fin 162) (Fin 162) GaussianInt, H.IsHadamard :=
  exists_quaternaryHadamard_of_isQuaternaryLegendrePair (by decide) isQuaternaryLegendrePair_80

/-- Existence of a fourth-root complex quaternary Hadamard matrix of order `162`. -/
theorem exists_complex_quaternaryHadamard_162 :
    ∃ H : Matrix (Fin 162) (Fin 162) ℂ, H.IsHadamard ∧ ∀ i j, H i j ^ 4 = 1 :=
  exists_complex_quaternaryHadamard_of_isQuaternaryLegendrePair (by decide)
    isQuaternaryLegendrePair_80

/-- Existence of a binary Hadamard matrix of order `324` over `ℤ`. -/
theorem exists_binaryHadamard_324 :
    ∃ K : Matrix (Fin 324) (Fin 324) ℤ, K.IsHadamard :=
  exists_binaryHadamard_of_isQuaternaryLegendrePair (by decide) isQuaternaryLegendrePair_80

/-- Existence of a real `±1` binary Hadamard matrix of order `324`. -/
theorem exists_real_binaryHadamard_324 :
    ∃ K : Matrix (Fin 324) (Fin 324) ℝ, K.IsHadamard ∧ ∀ i j, K i j = 1 ∨ K i j = -1 :=
  exists_real_binaryHadamard_of_isQuaternaryLegendrePair (by decide) isQuaternaryLegendrePair_80

/-- Combined Hadamard matrix corollaries from lengths `66`, `72`, and `80`: quaternary Hadamard
matrices of orders `134`, `146`, and `162` (over `GaussianInt` and `ℂ`) and binary Hadamard
matrices of orders `268`, `292`, and `324` (over `ℤ` and `ℝ`). -/
theorem hadamard_corollaries_134_146_162 :
    (∃ H : Matrix (Fin 134) (Fin 134) GaussianInt, H.IsHadamard) ∧
    (∃ H : Matrix (Fin 134) (Fin 134) ℂ, H.IsHadamard ∧ ∀ i j, H i j ^ 4 = 1) ∧
    (∃ K : Matrix (Fin 268) (Fin 268) ℤ, K.IsHadamard) ∧
    (∃ K : Matrix (Fin 268) (Fin 268) ℝ, K.IsHadamard ∧ ∀ i j, K i j = 1 ∨ K i j = -1) ∧
    (∃ H : Matrix (Fin 146) (Fin 146) GaussianInt, H.IsHadamard) ∧
    (∃ H : Matrix (Fin 146) (Fin 146) ℂ, H.IsHadamard ∧ ∀ i j, H i j ^ 4 = 1) ∧
    (∃ K : Matrix (Fin 292) (Fin 292) ℤ, K.IsHadamard) ∧
    (∃ K : Matrix (Fin 292) (Fin 292) ℝ, K.IsHadamard ∧ ∀ i j, K i j = 1 ∨ K i j = -1) ∧
    (∃ H : Matrix (Fin 162) (Fin 162) GaussianInt, H.IsHadamard) ∧
    (∃ H : Matrix (Fin 162) (Fin 162) ℂ, H.IsHadamard ∧ ∀ i j, H i j ^ 4 = 1) ∧
    (∃ K : Matrix (Fin 324) (Fin 324) ℤ, K.IsHadamard) ∧
    (∃ K : Matrix (Fin 324) (Fin 324) ℝ, K.IsHadamard ∧ ∀ i j, K i j = 1 ∨ K i j = -1) :=
  ⟨exists_quaternaryHadamard_134, exists_complex_quaternaryHadamard_134,
    exists_binaryHadamard_268, exists_real_binaryHadamard_268,
    exists_quaternaryHadamard_146, exists_complex_quaternaryHadamard_146,
    exists_binaryHadamard_292, exists_real_binaryHadamard_292,
    exists_quaternaryHadamard_162, exists_complex_quaternaryHadamard_162,
    exists_binaryHadamard_324, exists_real_binaryHadamard_324⟩

end HadamardCorollaries

end Papers.arxiv_2609_04589
