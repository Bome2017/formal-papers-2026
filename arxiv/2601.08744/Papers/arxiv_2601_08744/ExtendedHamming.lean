module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nitin Kenjale and Anuradha S. Garge, "On the Algebraic Structure Underlying the Support Enumerators
of Linear Codes", arXiv:2601.08744 (v1), https://arxiv.org/abs/2601.08744. Original paper copyright
(c) 2026 Nitin Kenjale and Anuradha S. Garge, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_08744/README.md. -/

public import PaperLib.InformationTheory.Coding.BinaryHamming
public import Papers.arxiv_2601_08744.SupportIdentity

import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Extended Binary Hamming $[8, 4, 4]$ Self-Dual Code Illustration

This module formalizes Section 5.2 (lines 613–655) of Nitin Kenjale and Anuradha S. Garge,
*On the Algebraic Structure Underlying the Support Enumerators of Linear Codes*
(`arXiv:2601.08744v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Extended binary Hamming $[8, 4, 4]$ code**: the generator matrix
   `extendedHamming8GeneratorMatrix` formed by the four basis rows `11110000`, `11001100`,
   `10101010`, and `10011001`, its generated code `extendedHamming8Code`, exact dimension `4`,
   cardinality `16`, self-duality of `extendedHamming8Code` and
   `TauCeti.extendedBinaryHammingCode 3`, minimum nonzero weight `4` and minimum distance `4`,
   exclusion of `Pi.single i 1`, uniform support distribution $S_i = 8$, support enumerator
   $S_C(z) = 8 \sum_{i=1}^8 z^i$, `nonMemberCoordPoly`, and the self-duality criterion
   (Theorem 4.1).
2. **Displayed 16-word table analysis (lines 624–625)**: formalization of all five
   printed table discrepancies (`displayedTableWord12` through `displayedTableWord16`), proofs of
   their non-membership in `extendedHamming8Code` (nonzero dot product `1` with generator row `0`
   for words 12–14, odd Hamming weights `3` and `7` and self-dot-product `1` for words 15–16),
   membership of the five true missing codewords (`01101001`, `10100101`, `00110011`, `00001111`,
   `11111111`) in `extendedHamming8Code`, and support distributions $S_4 = 9 \neq 8$ (index `3`)
   and $S_8 = 5 \neq 8$ (index `7`) on the 16-word printed set `displayedTableCodeSet`.

## Main declarations

* `extendedHamming8GeneratorMatrix` (`_def`), `extendedHamming8Code` (`_def`),
  `finrank_extendedHamming8Code`, `natCard_extendedHamming8Code`,
  `isSelfDual_extendedHamming8Code`, `isSelfDual_extendedBinaryHammingCode_three`,
  `four_le_hammingNorm_of_mem_extendedHamming8Code`, `hammingMinDist_extendedHamming8Code`,
  `single_notMem_extendedHamming8Code`, `supportDistribution_extendedHamming8Code`,
  `supportEnumerator_extendedHamming8Code`, `nonMemberCoordPoly_extendedHamming8Code`,
  `selfDual_criterion_extendedHamming8Code`, `one_mem_extendedHamming8Code` (all in
  `Papers.arxiv_2601_08744`).
* `displayedTableWord12`..`displayedTableWord16` (with `_def`,
  `dotProduct_row_zero_displayedTableWord12`..`14`, `hammingNorm_displayedTableWord15`..`16`,
  `odd_hammingNorm_displayedTableWord15`..`16`, `dotProduct_self_displayedTableWord15`..`16`,
  `not_isSelfOrthogonal_of_displayedTableWord15_mem`..`16`, and
  `displayedTableWord12_notMem_extendedHamming8Code`..`16`).
* `displayedTrueCodewords_mem_extendedHamming8Code`, `displayedTableCodeSet` (`_def`),
  `finite_displayedTableCodeSet`, `natCard_displayedTableCodeSet`,
  `supportDistribution_displayedTableCodeSet_three`,
  `supportDistribution_displayedTableCodeSet_seven`,
  `supportDistribution_displayedTableCodeSet_ne_eight`.

## Source correspondence

* Section 5.2 (`Support-Identity-Kenjale-Garge.tex`,
  lines 613–655, verifying Theorem 4.1): all Section 5.2 declarations listed above.
-/

public section

open Finset Matrix Polynomial TauCeti

namespace Papers.arxiv_2601_08744

/-! ### Section 5.2: Extended binary Hamming $[8, 4, 4]$ self-dual code -/

section ExtendedHamming8Illustration

private lemma linearIndependent_row_of_vecMul_eq_zero {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) (ZMod 2)} (h : ∀ a : Fin k → ZMod 2, a ᵥ* M = 0 → a = 0) :
    LinearIndependent (ZMod 2) M.row := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hvec : a ᵥ* M = 0 := by rwa [Matrix.vecMul_eq_sum]
  exact congrFun (h a hvec)

private lemma finrank_generatedBy_of_vecMul_eq_zero {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) (ZMod 2)} (h : ∀ a : Fin k → ZMod 2, a ᵥ* M = 0 → a = 0) :
    Module.finrank (ZMod 2) M.generatedBy = k := by
  have hcard := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (Matrix.isGeneratorMatrix_generatedBy M) (linearIndependent_row_of_vecMul_eq_zero h)
  simpa using hcard.symm

/-- The $4 \times 8$ generator matrix of the binary $[8, 4, 4]$ extended Hamming code formed by the
four basis codewords `11110000`, `11001100`, `10101010`, and `10011001`. -/
def extendedHamming8GeneratorMatrix : Matrix (Fin 4) (Fin 8) (ZMod 2) :=
  Matrix.of ![![1, 1, 1, 1, 0, 0, 0, 0],
              ![1, 1, 0, 0, 1, 1, 0, 0],
              ![1, 0, 1, 0, 1, 0, 1, 0],
              ![1, 0, 0, 1, 1, 0, 0, 1]]

/-- Definitional expansion of `Papers.arxiv_2601_08744.extendedHamming8GeneratorMatrix`. -/
theorem extendedHamming8GeneratorMatrix_def :
    extendedHamming8GeneratorMatrix =
      Matrix.of ![![1, 1, 1, 1, 0, 0, 0, 0],
                  ![1, 1, 0, 0, 1, 1, 0, 0],
                  ![1, 0, 1, 0, 1, 0, 1, 0],
                  ![1, 0, 0, 1, 1, 0, 0, 1]] := by
  rfl

/-- The binary $[8, 4, 4]$ extended Hamming code $C \le \mathbb{F}_2^8$ generated by the rows of
`extendedHamming8GeneratorMatrix`. -/
noncomputable def extendedHamming8Code : LinearCode (ZMod 2) (Fin 8) :=
  extendedHamming8GeneratorMatrix.generatedBy

/-- Definitional expansion of `Papers.arxiv_2601_08744.extendedHamming8Code`. -/
theorem extendedHamming8Code_def :
    extendedHamming8Code = extendedHamming8GeneratorMatrix.generatedBy := by
  rfl

/-- The binary $[8, 4, 4]$ extended Hamming code `extendedHamming8Code` has dimension `4`. -/
@[simp]
theorem finrank_extendedHamming8Code : Module.finrank (ZMod 2) extendedHamming8Code = 4 :=
  finrank_generatedBy_of_vecMul_eq_zero (by decide)

/-- The binary $[8, 4, 4]$ extended Hamming code `extendedHamming8Code` has
$|C| = 2^4 = 16$ codewords. -/
@[simp]
theorem natCard_extendedHamming8Code : Nat.card extendedHamming8Code = 16 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_extendedHamming8Code,
    Nat.card_eq_fintype_card, ZMod.card]
  rfl

/-- The binary $[8, 4, 4]$ extended Hamming code `extendedHamming8Code` is Euclidean self-dual
($C = C^\perp$). -/
theorem isSelfDual_extendedHamming8Code : extendedHamming8Code.IsSelfDual := by
  apply Matrix.generatedBy_isSelfDual_of_mul_transpose_eq_zero_and_card_le
  · decide
  · rw [← Matrix.finrank_generatedBy, ← extendedHamming8Code_def, finrank_extendedHamming8Code,
      Fintype.card_fin]

/-- The canonical extended binary Hamming code `TauCeti.extendedBinaryHammingCode 3` on
`Fin 3 → ZMod 2` is Euclidean self-dual. -/
theorem isSelfDual_extendedBinaryHammingCode_three :
    (TauCeti.extendedBinaryHammingCode 3).IsSelfDual := by
  have hone : (1 : (Fin 3 → ZMod 2) → ZMod 2) ∈ TauCeti.extendedBinaryHammingCode 3 := by
    rw [TauCeti.mem_extendedBinaryHammingCode_iff]
    decide
  have hde : TauCeti.BinaryCode.IsDoublyEven (TauCeti.extendedBinaryHammingCode 3) := by
    rw [TauCeti.BinaryCode.isDoublyEven_iff]
    intro x hx
    obtain ⟨k, hk⟩ :=
      (TauCeti.BinaryCode.isEven_iff.mp (TauCeti.isEven_extendedBinaryHammingCode 3)) x hx
    have hcomp : hammingNorm x + hammingNorm (x + 1) = 8 := by
      have hfilt : (Finset.univ.filter fun v : Fin 3 → ZMod 2 ↦ (x + 1) v ≠ 0) =
          Finset.univ.filter fun v : Fin 3 → ZMod 2 ↦ x v = 0 := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Pi.one_apply]
        generalize x v = a
        revert a
        decide
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin 3 → ZMod 2))) (fun v ↦ x v = 0)
      have hcard : (Finset.univ : Finset (Fin 3 → ZMod 2)).card = 8 := by decide
      rw [hammingNorm, hammingNorm, hfilt, add_comm]
      exact hpart.trans hcard
    by_cases hx0 : x = 0
    · subst hx0; simp
    · by_cases hx1 : x + 1 = 0
      · have hnorm1 : hammingNorm (x + 1) = 0 := by simp [hx1]
        omega
      · have h4x := TauCeti.four_le_hammingNorm_of_mem_extendedBinaryHammingCode hx hx0
        have h4x1 := TauCeti.four_le_hammingNorm_of_mem_extendedBinaryHammingCode
          ((TauCeti.extendedBinaryHammingCode 3).add_mem hx hone) hx1
        omega
  apply hde.isSelfOrthogonal.isSelfDual_of_card_le_two_mul_finrank
  rw [TauCeti.finrank_extendedBinaryHammingCode]
  simp [ZMod.card]

/-- Every nonzero codeword in `extendedHamming8Code` has Hamming weight at least `4`. -/
theorem four_le_hammingNorm_of_mem_extendedHamming8Code
    {c : Fin 8 → ZMod 2} (hc : c ∈ extendedHamming8Code) (hc0 : c ≠ 0) :
    4 ≤ hammingNorm c := by
  obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hc
  have ha0 : a ≠ 0 := fun h0 ↦ hc0 (by simp [h0])
  have h4 : ∀ b : Fin 4 → ZMod 2, b ≠ 0 →
      4 ≤ hammingNorm (b ᵥ* extendedHamming8GeneratorMatrix) := by
    decide
  exact h4 a ha0

/-- The binary $[8, 4, 4]$ extended Hamming code `extendedHamming8Code` has exact minimum Hamming
distance `4`. -/
@[simp]
theorem hammingMinDist_extendedHamming8Code :
    (extendedHamming8Code : Set (Fin 8 → ZMod 2)).hammingMinDist = 4 := by
  let c₀ : Fin 8 → ZMod 2 := extendedHamming8GeneratorMatrix.row 0
  have hc₀_mem : c₀ ∈ extendedHamming8Code := by
    rw [extendedHamming8Code_def]
    exact Matrix.row_mem_generatedBy extendedHamming8GeneratorMatrix 0
  have hc₀_ne : c₀ ≠ 0 := by decide
  have hc₀_norm : hammingNorm c₀ = 4 := by decide
  have hC : extendedHamming8Code.toAddSubgroup ≠ ⊥ := fun hbot ↦
    hc₀_ne (AddSubgroup.mem_bot.mp (hbot ▸ hc₀_mem))
  refine le_antisymm
    ((Set.hammingMinDist_le_hammingNorm extendedHamming8Code.zero_mem hc₀_mem hc₀_ne).trans_eq
      hc₀_norm)
    ((Set.le_hammingMinDist_iff_hammingNorm hC).mpr fun c hc hc0 ↦
      four_le_hammingNorm_of_mem_extendedHamming8Code hc hc0)

/-- No standard basis vector $e_i$ belongs to `extendedHamming8Code`, since $\mathrm{wt}(e_i) = 1$
whereas every nonzero codeword has weight at least `4`. -/
theorem single_notMem_extendedHamming8Code (i : Fin 8) :
    Pi.single i (1 : ZMod 2) ∉ extendedHamming8Code := by
  intro hmem
  have hne0 : (Pi.single i (1 : ZMod 2) : Fin 8 → ZMod 2) ≠ 0 := by
    intro h0
    have h1 := congrFun h0 i
    simp at h1
  have h4 := four_le_hammingNorm_of_mem_extendedHamming8Code hmem hne0
  have h1 : hammingNorm (Pi.single i (1 : ZMod 2) : Fin 8 → ZMod 2) = 1 := by
    rw [← card_codewordSupport, codewordSupport_single i one_ne_zero, Finset.card_singleton]
  omega

/-- Every coordinate `i : Fin 8` has support distribution $S_i = 8$ in `extendedHamming8Code`. -/
theorem supportDistribution_extendedHamming8Code (i : Fin 8) :
    supportDistribution (extendedHamming8Code : Set (Fin 8 → ZMod 2)) i = 8 := by
  classical
  have hq : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  have hnot := single_notMem_extendedHamming8Code i
  rw [supportDistribution_eq_ite_nat, isSelfDual_extendedHamming8Code.euclideanDual_eq]
  simp only [hnot, ↓reduceIte, natCard_extendedHamming8Code, hq]

/-- The support enumerator of `extendedHamming8Code` is $S_C(z) = 8 \sum_{i=1}^8 z^i$. -/
theorem supportEnumerator_extendedHamming8Code :
    supportEnumerator ℚ (extendedHamming8Code : Set (Fin 8 → ZMod 2)) =
      Polynomial.C 8 * coordSumPoly ℚ 8 := by
  rw [supportEnumerator_def, coordSumPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [supportDistribution_extendedHamming8Code i]
  norm_num

/-- Because no standard basis vector lies in `extendedHamming8Code`, its non-member coordinate
monomial sum polynomial equals `coordSumPoly ℚ 8`. -/
theorem nonMemberCoordPoly_extendedHamming8Code :
    nonMemberCoordPoly ℚ extendedHamming8Code = coordSumPoly ℚ 8 := by
  classical
  rw [nonMemberCoordPoly_def, coordSumPoly_def]
  congr 1
  ext i
  simp [single_notMem_extendedHamming8Code i]

/-- Verification of the self-duality criterion for the $[8, 4, 4]$ extended binary Hamming code:
both sides $\frac{1}{|C|} S_C(z)$ and
$\frac{q-1}{2q} \left(\sum_{i=1}^8 z^i + \sum_{e_i \notin C} z^i\right)$ evaluate to
$\frac{1}{2} \sum_{i=1}^8 z^i$. -/
theorem selfDual_criterion_extendedHamming8Code :
    Polynomial.C (Nat.card extendedHamming8Code : ℚ)⁻¹ *
        supportEnumerator ℚ (extendedHamming8Code : Set (Fin 8 → ZMod 2)) =
      Polynomial.C (1 / 2 : ℚ) * coordSumPoly ℚ 8 ∧
    Polynomial.C (((Nat.card (ZMod 2) : ℚ) - 1) / (2 * (Nat.card (ZMod 2) : ℚ))) *
        (coordSumPoly ℚ 8 + nonMemberCoordPoly ℚ extendedHamming8Code) =
      Polynomial.C (1 / 2 : ℚ) * coordSumPoly ℚ 8 := by
  refine ⟨?_, ?_⟩
  · rw [natCard_extendedHamming8Code, supportEnumerator_extendedHamming8Code, ← mul_assoc,
      ← Polynomial.C_mul]
    norm_num
  · rw [nonMemberCoordPoly_extendedHamming8Code, Nat.card_eq_fintype_card, ZMod.card,
      ← two_mul, ← Polynomial.C_ofNat, ← mul_assoc, ← Polynomial.C_mul]
    norm_num

/-- The all-ones codeword `1 : Fin 8 → ZMod 2` (`11111111`, of Hamming weight `8`) belongs to
`extendedHamming8Code`. -/
theorem one_mem_extendedHamming8Code : (1 : Fin 8 → ZMod 2) ∈ extendedHamming8Code :=
  TauCeti.BinaryCode.one_mem_of_isSelfDual isSelfDual_extendedHamming8Code

end ExtendedHamming8Illustration

/-! ### Printed table discrepancies and non-uniform support distribution on the printed set -/

section DisplayedTableErrata

/-- The 12th word `01111000` printed in the displayed 16-word table. -/
def displayedTableWord12 : Fin 8 → ZMod 2 :=
  ![0, 1, 1, 1, 1, 0, 0, 0]

/-- Definitional expansion of `Papers.arxiv_2601_08744.displayedTableWord12`. -/
theorem displayedTableWord12_def :
    displayedTableWord12 = ![0, 1, 1, 1, 1, 0, 0, 0] := by
  rfl

/-- The 13th word `10110100` printed in the displayed 16-word table. -/
def displayedTableWord13 : Fin 8 → ZMod 2 :=
  ![1, 0, 1, 1, 0, 1, 0, 0]

/-- Definitional expansion of `Papers.arxiv_2601_08744.displayedTableWord13`. -/
theorem displayedTableWord13_def :
    displayedTableWord13 = ![1, 0, 1, 1, 0, 1, 0, 0] := by
  rfl

/-- The 14th word `00011110` printed in the displayed 16-word table. -/
def displayedTableWord14 : Fin 8 → ZMod 2 :=
  ![0, 0, 0, 1, 1, 1, 1, 0]

/-- Definitional expansion of `Papers.arxiv_2601_08744.displayedTableWord14`. -/
theorem displayedTableWord14_def :
    displayedTableWord14 = ![0, 0, 0, 1, 1, 1, 1, 0] := by
  rfl

/-- The 15th word `00100011` printed in the displayed 16-word table. -/
def displayedTableWord15 : Fin 8 → ZMod 2 :=
  ![0, 0, 1, 0, 0, 0, 1, 1]

/-- Definitional expansion of `Papers.arxiv_2601_08744.displayedTableWord15`. -/
theorem displayedTableWord15_def :
    displayedTableWord15 = ![0, 0, 1, 0, 0, 0, 1, 1] := by
  rfl

/-- The 16th word `11101111` printed in the displayed 16-word table. -/
def displayedTableWord16 : Fin 8 → ZMod 2 :=
  ![1, 1, 1, 0, 1, 1, 1, 1]

/-- Definitional expansion of `Papers.arxiv_2601_08744.displayedTableWord16`. -/
theorem displayedTableWord16_def :
    displayedTableWord16 = ![1, 1, 1, 0, 1, 1, 1, 1] := by
  rfl

private lemma notMem_extendedHamming8Code_of_dotProduct_row_zero_eq_one
    {w : Fin 8 → ZMod 2} (hdot : extendedHamming8GeneratorMatrix.row 0 ⬝ᵥ w = 1) :
    w ∉ extendedHamming8Code := by
  intro hmem
  have hrow : extendedHamming8GeneratorMatrix.row 0 ∈ extendedHamming8Code := by
    rw [extendedHamming8Code_def]
    exact Matrix.row_mem_generatedBy _ 0
  have horth := Submodule.isSelfOrthogonal_iff.mp
    isSelfDual_extendedHamming8Code.isSelfOrthogonal _ hrow w hmem
  rw [hdot] at horth
  exact one_ne_zero horth

/-- Generator row `0` (`11110000`) and `displayedTableWord12` (`01111000`) have dot product
`1 ≠ 0` over $\mathbb{F}_2$. -/
theorem dotProduct_row_zero_displayedTableWord12 :
    extendedHamming8GeneratorMatrix.row 0 ⬝ᵥ displayedTableWord12 = 1 := by
  decide

/-- The printed word `displayedTableWord12` (`01111000`) does not belong to
`extendedHamming8Code`. -/
theorem displayedTableWord12_notMem_extendedHamming8Code :
    displayedTableWord12 ∉ extendedHamming8Code :=
  notMem_extendedHamming8Code_of_dotProduct_row_zero_eq_one
    dotProduct_row_zero_displayedTableWord12

/-- Generator row `0` (`11110000`) and `displayedTableWord13` (`10110100`) have dot product
`1 ≠ 0` over $\mathbb{F}_2$. -/
theorem dotProduct_row_zero_displayedTableWord13 :
    extendedHamming8GeneratorMatrix.row 0 ⬝ᵥ displayedTableWord13 = 1 := by
  decide

/-- The printed word `displayedTableWord13` (`10110100`) does not belong to
`extendedHamming8Code`. -/
theorem displayedTableWord13_notMem_extendedHamming8Code :
    displayedTableWord13 ∉ extendedHamming8Code :=
  notMem_extendedHamming8Code_of_dotProduct_row_zero_eq_one
    dotProduct_row_zero_displayedTableWord13

/-- Generator row `0` (`11110000`) and `displayedTableWord14` (`00011110`) have dot product
`1 ≠ 0` over $\mathbb{F}_2$. -/
theorem dotProduct_row_zero_displayedTableWord14 :
    extendedHamming8GeneratorMatrix.row 0 ⬝ᵥ displayedTableWord14 = 1 := by
  decide

/-- The printed word `displayedTableWord14` (`00011110`) does not belong to
`extendedHamming8Code`. -/
theorem displayedTableWord14_notMem_extendedHamming8Code :
    displayedTableWord14 ∉ extendedHamming8Code :=
  notMem_extendedHamming8Code_of_dotProduct_row_zero_eq_one
    dotProduct_row_zero_displayedTableWord14

/-- The printed word `displayedTableWord15` (`00100011`) has Hamming weight `3`. -/
@[simp]
theorem hammingNorm_displayedTableWord15 : hammingNorm displayedTableWord15 = 3 := by
  decide

/-- The printed word `displayedTableWord15` (`00100011`) has odd Hamming weight. -/
theorem odd_hammingNorm_displayedTableWord15 : Odd (hammingNorm displayedTableWord15) := by
  rw [hammingNorm_displayedTableWord15]
  decide

/-- The printed word `displayedTableWord15` (`00100011`) has self-dot-product `1 ≠ 0` over
$\mathbb{F}_2$. -/
theorem dotProduct_self_displayedTableWord15 :
    displayedTableWord15 ⬝ᵥ displayedTableWord15 = 1 := by
  decide

/-- No binary linear code containing `displayedTableWord15` (`00100011`) can be
self-orthogonal. -/
theorem not_isSelfOrthogonal_of_displayedTableWord15_mem {C : LinearCode (ZMod 2) (Fin 8)}
    (h : displayedTableWord15 ∈ C) : ¬ C.IsSelfOrthogonal := by
  intro hC
  have horth :=
    Submodule.isSelfOrthogonal_iff.mp hC displayedTableWord15 h displayedTableWord15 h
  rw [dotProduct_self_displayedTableWord15] at horth
  exact one_ne_zero horth

/-- The printed word `displayedTableWord15` (`00100011`) does not belong to
`extendedHamming8Code`. -/
theorem displayedTableWord15_notMem_extendedHamming8Code :
    displayedTableWord15 ∉ extendedHamming8Code :=
  fun hmem ↦ not_isSelfOrthogonal_of_displayedTableWord15_mem hmem
    isSelfDual_extendedHamming8Code.isSelfOrthogonal

/-- The printed word `displayedTableWord16` (`11101111`) has Hamming weight `7`. -/
@[simp]
theorem hammingNorm_displayedTableWord16 : hammingNorm displayedTableWord16 = 7 := by
  decide

/-- The printed word `displayedTableWord16` (`11101111`) has odd Hamming weight. -/
theorem odd_hammingNorm_displayedTableWord16 : Odd (hammingNorm displayedTableWord16) := by
  rw [hammingNorm_displayedTableWord16]
  decide

/-- The printed word `displayedTableWord16` (`11101111`) has self-dot-product `1 ≠ 0` over
$\mathbb{F}_2$. -/
theorem dotProduct_self_displayedTableWord16 :
    displayedTableWord16 ⬝ᵥ displayedTableWord16 = 1 := by
  decide

/-- No binary linear code containing `displayedTableWord16` (`11101111`) can be
self-orthogonal. -/
theorem not_isSelfOrthogonal_of_displayedTableWord16_mem {C : LinearCode (ZMod 2) (Fin 8)}
    (h : displayedTableWord16 ∈ C) : ¬ C.IsSelfOrthogonal := by
  intro hC
  have horth :=
    Submodule.isSelfOrthogonal_iff.mp hC displayedTableWord16 h displayedTableWord16 h
  rw [dotProduct_self_displayedTableWord16] at horth
  exact one_ne_zero horth

/-- The printed word `displayedTableWord16` (`11101111`) does not belong to
`extendedHamming8Code`. -/
theorem displayedTableWord16_notMem_extendedHamming8Code :
    displayedTableWord16 ∉ extendedHamming8Code :=
  fun hmem ↦ not_isSelfOrthogonal_of_displayedTableWord16_mem hmem
    isSelfDual_extendedHamming8Code.isSelfOrthogonal

/-- The five true missing codewords (`01101001`, `10100101`, `00110011`, `00001111`, and
`11111111`) generated by the basis rows of `extendedHamming8GeneratorMatrix` all belong to
`extendedHamming8Code`. -/
theorem displayedTrueCodewords_mem_extendedHamming8Code :
    (![0, 1, 1, 0, 1, 0, 0, 1] : Fin 8 → ZMod 2) ∈ extendedHamming8Code ∧
      (![1, 0, 1, 0, 0, 1, 0, 1] : Fin 8 → ZMod 2) ∈ extendedHamming8Code ∧
      (![0, 0, 1, 1, 0, 0, 1, 1] : Fin 8 → ZMod 2) ∈ extendedHamming8Code ∧
      (![0, 0, 0, 0, 1, 1, 1, 1] : Fin 8 → ZMod 2) ∈ extendedHamming8Code ∧
      (![1, 1, 1, 1, 1, 1, 1, 1] : Fin 8 → ZMod 2) ∈ extendedHamming8Code := by
  rw [extendedHamming8Code_def]
  simp only [Matrix.mem_generatedBy_iff]
  exact ⟨⟨![1, 0, 0, 1], by decide⟩, ⟨![1, 1, 0, 1], by decide⟩,
    ⟨![0, 0, 1, 1], by decide⟩, ⟨![1, 1, 1, 1], by decide⟩, ⟨![0, 1, 1, 1], by decide⟩⟩

/-- The 16 binary words actually printed in the displayed 16-word table. -/
def displayedTableCodeSet : Set (Fin 8 → ZMod 2) :=
  { ![0, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 1, 1, 0, 0, 0, 0],
    ![1, 1, 0, 0, 1, 1, 0, 0], ![1, 0, 1, 0, 1, 0, 1, 0],
    ![0, 0, 1, 1, 1, 1, 0, 0], ![0, 1, 0, 1, 1, 0, 1, 0],
    ![1, 0, 0, 1, 0, 1, 1, 0], ![0, 1, 1, 0, 0, 1, 1, 0],
    ![1, 0, 0, 1, 1, 0, 0, 1], ![0, 1, 0, 1, 0, 1, 0, 1],
    ![1, 1, 0, 0, 0, 0, 1, 1], displayedTableWord12,
    displayedTableWord13, displayedTableWord14,
    displayedTableWord15, displayedTableWord16 }

/-- Definitional expansion of `Papers.arxiv_2601_08744.displayedTableCodeSet`. -/
theorem displayedTableCodeSet_def :
    displayedTableCodeSet =
      { ![0, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 1, 1, 0, 0, 0, 0],
        ![1, 1, 0, 0, 1, 1, 0, 0], ![1, 0, 1, 0, 1, 0, 1, 0],
        ![0, 0, 1, 1, 1, 1, 0, 0], ![0, 1, 0, 1, 1, 0, 1, 0],
        ![1, 0, 0, 1, 0, 1, 1, 0], ![0, 1, 1, 0, 0, 1, 1, 0],
        ![1, 0, 0, 1, 1, 0, 0, 1], ![0, 1, 0, 1, 0, 1, 0, 1],
        ![1, 1, 0, 0, 0, 0, 1, 1], displayedTableWord12,
        displayedTableWord13, displayedTableWord14,
        displayedTableWord15, displayedTableWord16 } := by
  rfl

private def displayedTableCodeList : List (Fin 8 → ZMod 2) :=
  [ ![0, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 1, 1, 0, 0, 0, 0],
    ![1, 1, 0, 0, 1, 1, 0, 0], ![1, 0, 1, 0, 1, 0, 1, 0],
    ![0, 0, 1, 1, 1, 1, 0, 0], ![0, 1, 0, 1, 1, 0, 1, 0],
    ![1, 0, 0, 1, 0, 1, 1, 0], ![0, 1, 1, 0, 0, 1, 1, 0],
    ![1, 0, 0, 1, 1, 0, 0, 1], ![0, 1, 0, 1, 0, 1, 0, 1],
    ![1, 1, 0, 0, 0, 0, 1, 1], displayedTableWord12,
    displayedTableWord13, displayedTableWord14,
    displayedTableWord15, displayedTableWord16 ]

private def encodeWord8 (c : Fin 8 → ZMod 2) : ℕ :=
  ∑ i : Fin 8, (c i).val * 2 ^ i.val

private lemma nodup_displayedTableCodeList : displayedTableCodeList.Nodup := by
  have hmap : (displayedTableCodeList.map encodeWord8).Nodup := by decide
  exact List.Nodup.of_map encodeWord8 hmap

private lemma coe_toFinset_displayedTableCodeList :
    (displayedTableCodeList.toFinset : Set (Fin 8 → ZMod 2)) = displayedTableCodeSet := by
  ext c
  simp only [Finset.mem_coe, List.mem_toFinset, displayedTableCodeSet_def,
    displayedTableCodeList, List.mem_cons, List.not_mem_nil, or_false,
    Set.mem_insert_iff, Set.mem_singleton_iff]

/-- The set `displayedTableCodeSet` of printed words is finite. -/
theorem finite_displayedTableCodeSet : displayedTableCodeSet.Finite :=
  coe_toFinset_displayedTableCodeList ▸ displayedTableCodeList.toFinset.finite_toSet

private lemma toFinset_finite_displayedTableCodeSet :
    finite_displayedTableCodeSet.toFinset = displayedTableCodeList.toFinset := by
  apply Finset.coe_injective
  rw [Set.Finite.coe_toFinset, coe_toFinset_displayedTableCodeList]

/-- The printed table set `displayedTableCodeSet` has exactly `16` distinct binary words. -/
theorem natCard_displayedTableCodeSet : Nat.card displayedTableCodeSet = 16 := by
  rw [Nat.card_eq_card_finite_toFinset finite_displayedTableCodeSet,
    toFinset_finite_displayedTableCodeSet,
    List.toFinset_card_of_nodup nodup_displayedTableCodeList]
  rfl

private lemma supportDistribution_displayedTableCodeSet_eq_length_filter (i : Fin 8) :
    supportDistribution displayedTableCodeSet i =
      (displayedTableCodeList.filter (fun c ↦ decide (c i ≠ 0))).length := by
  rw [supportDistribution_eq_card_filter finite_displayedTableCodeSet i,
    toFinset_finite_displayedTableCodeSet,
    ← List.toFinset_card_of_nodup (nodup_displayedTableCodeList.filter _)]
  congr 1
  ext c
  simp

/-- At coordinate `3` (the 4th bit), the printed 16-word set `displayedTableCodeSet` has support
count `9` rather than `8`. -/
theorem supportDistribution_displayedTableCodeSet_three :
    supportDistribution displayedTableCodeSet 3 = 9 := by
  rw [supportDistribution_displayedTableCodeSet_eq_length_filter]
  decide

/-- At coordinate `7` (the 8th bit), the printed 16-word set `displayedTableCodeSet` has support
count `5` rather than `8`. -/
theorem supportDistribution_displayedTableCodeSet_seven :
    supportDistribution displayedTableCodeSet 7 = 5 := by
  rw [supportDistribution_displayedTableCodeSet_eq_length_filter]
  decide

/-- On the printed 16-word set `displayedTableCodeSet`, the coordinate support counts at indices
`3` and `7` (the 4th and 8th bits) are both unequal to `8`. -/
theorem supportDistribution_displayedTableCodeSet_ne_eight :
    supportDistribution displayedTableCodeSet 3 ≠ 8 ∧
      supportDistribution displayedTableCodeSet 7 ≠ 8 := by
  rw [supportDistribution_displayedTableCodeSet_three,
    supportDistribution_displayedTableCodeSet_seven]
  decide

end DisplayedTableErrata

end Papers.arxiv_2601_08744
