module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nitin Kenjale and Anuradha S. Garge, "On the Algebraic Structure Underlying the Support Enumerators
of Linear Codes", arXiv:2601.08744 (v1), https://arxiv.org/abs/2601.08744. Original paper copyright
(c) 2026 Nitin Kenjale and Anuradha S. Garge, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_08744/README.md. -/

public import Papers.arxiv_2601_08744.SupportIdentity
public import TauCeti.InformationTheory.Coding.Elementary.Basic

import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Binary Illustrations of the Support Enumerator Identity

This module formalizes Section 5.1, Items 2 and 3 of Nitin Kenjale and Anuradha S. Garge,
*On the Algebraic Structure Underlying the Support Enumerators of Linear Codes*
(`arXiv:2601.08744v1`, lines 483–611), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Binary $[7, 3, 4]$ Simplex code and $[7, 4, 3]$ Hamming dual (Section 5.1, Item 2, lines
   483–567)**: generator matrix `simplex7GeneratorMatrix`, code `simplex7Code`, displayed
   $4 \times 7$ matrix `hamming7DisplayedMatrix` ($[I_4 \mid P^T]$), systematic dual generator
   `hamming7DualMatrix` ($[P^T \mid I_4]$), permutation equivalence
   `isPermutationEquivalent_hamming7DisplayedCode_euclideanDual`, exact parameters ($[7, 3, 4]_2$
   and $[7, 4, 3]_2$) and minimum distances, standard-basis exclusions, support distributions
   ($S_i = 4$ and $S_j = 8$), and verification of `supportEnumerator_identity_simplex7Code` via
   `unconstrainedCoordPoly_simplex7Code`.
2. **Binary $[3, 1, 3]$ Repetition code and $[3, 2, 2]$ even-weight dual (Section 5.1, Item 3,
   lines 569–611)**: explicit codeword sets `coe_repetitionCode_fin3` and
   `coe_euclideanDual_repetitionCode_fin3`, exact parameters ($[3, 1, 3]_2$ and $[3, 2, 2]_2$) and
   minimum distances, standard-basis exclusions, support distributions ($S_i = 1$ and $S_i = 2$),
   and verification of `supportEnumerator_identity_repetitionCode_fin3` via
   `unconstrainedCoordPoly_repetitionCode_fin3`.

## Main declarations

All declarations live in `Papers.arxiv_2601_08744`:

* Binary $[7, 3, 4]_2$ simplex & $[7, 4, 3]_2$ Hamming: `simplex7GeneratorMatrix`, `simplex7Code`,
  `hamming7DisplayedMatrix`, `hamming7DualMatrix`, `finrank_simplex7Code`, `natCard_simplex7Code`,
  `finrank_euclideanDual_simplex7Code`, `natCard_euclideanDual_simplex7Code`,
  `simplex7GeneratorMatrix_mul_transpose_hamming7DualMatrix_eq_zero`,
  `hamming7DualMatrix_generatedBy_eq_euclideanDual`,
  `simplex7GeneratorMatrix_mul_transpose_hamming7DisplayedMatrix_ne_zero`,
  `hamming7DisplayedMatrix_generatedBy_ne_euclideanDual`,
  `isPermutationEquivalent_hamming7DisplayedCode_euclideanDual`, `hammingMinDist_simplex7Code`,
  `hammingMinDist_hamming7DisplayedCode`, `hammingMinDist_euclideanDual_simplex7Code`,
  `single_notMem_euclideanDual_simplex7Code`, `single_notMem_simplex7Code`,
  `supportDistribution_simplex7Code`, `supportDistribution_euclideanDual_simplex7Code`,
  `supportDistribution_hamming7DisplayedCode`, `supportEnumerator_simplex7Code`,
  `supportEnumerator_euclideanDual_simplex7Code`, `unconstrainedCoordPoly_simplex7Code`, and
  `supportEnumerator_identity_simplex7Code`.
* Binary $[3, 1, 3]_2$ repetition & $[3, 2, 2]_2$ dual: `mem_repetitionCode_fin3_iff`,
  `coe_repetitionCode_fin3`, `mem_euclideanDual_repetitionCode_fin3_iff`,
  `coe_euclideanDual_repetitionCode_fin3`, `natCard_repetitionCode_fin3`,
  `finrank_repetitionCode_fin3`, `natCard_euclideanDual_repetitionCode_fin3`,
  `finrank_euclideanDual_repetitionCode_fin3`, `hammingMinDist_repetitionCode_fin3`,
  `hammingMinDist_euclideanDual_repetitionCode_fin3`, `single_notMem_repetitionCode_fin3`,
  `single_notMem_euclideanDual_repetitionCode_fin3`, `supportDistribution_repetitionCode_fin3`,
  `supportDistribution_euclideanDual_repetitionCode_fin3`, `supportEnumerator_repetitionCode_fin3`,
  `supportEnumerator_euclideanDual_repetitionCode_fin3`,
  `unconstrainedCoordPoly_repetitionCode_fin3`, and
  `supportEnumerator_identity_repetitionCode_fin3`.

## Source correspondence

Anchored to `Support-Identity-Kenjale-Garge.tex` (all declarations
in `Papers.arxiv_2601_08744`):
* Section 5.1, Item 2 (lines 483–567): `simplex7Code`, `hamming7DisplayedMatrix`,
  `hamming7DualMatrix`, `hammingMinDist_simplex7Code`,
  `hammingMinDist_euclideanDual_simplex7Code`, `supportDistribution_simplex7Code`,
  `supportDistribution_euclideanDual_simplex7Code`, `supportEnumerator_simplex7Code`,
  `supportEnumerator_euclideanDual_simplex7Code`, `unconstrainedCoordPoly_simplex7Code`,
  `supportEnumerator_identity_simplex7Code`.
* Section 5.1, Item 3 (lines 569–611): `coe_repetitionCode_fin3`,
  `coe_euclideanDual_repetitionCode_fin3`, `finrank_repetitionCode_fin3`,
  `finrank_euclideanDual_repetitionCode_fin3`, `hammingMinDist_repetitionCode_fin3`,
  `hammingMinDist_euclideanDual_repetitionCode_fin3`, `supportDistribution_repetitionCode_fin3`,
  `supportDistribution_euclideanDual_repetitionCode_fin3`, `supportEnumerator_repetitionCode_fin3`,
  `supportEnumerator_euclideanDual_repetitionCode_fin3`,
  `unconstrainedCoordPoly_repetitionCode_fin3`, `supportEnumerator_identity_repetitionCode_fin3`.
-/

public section

namespace Papers.arxiv_2601_08744

open Finset Matrix Polynomial TauCeti

private lemma hammingMinDist_linearCode_eq {n : ℕ} {F : Type*} [Field F] [DecidableEq F]
    {C : LinearCode F (Fin n)} {w : Fin n → F} {d : ℕ}
    (hw : w ∈ C) (hw0 : w ≠ 0) (hwt : hammingNorm w = d)
    (hlb : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x) :
    (C : Set (Fin n → F)).hammingMinDist = d := by
  have hbot : C.toAddSubgroup ≠ ⊥ := by
    intro h
    have hmem : w ∈ (⊥ : AddSubgroup (Fin n → F)) := by
      rw [← h]
      exact hw
    exact hw0 (by simpa using hmem)
  refine le_antisymm ((Set.hammingMinDist_le_hammingNorm C.zero_mem hw hw0).trans_eq hwt) ?_
  rw [← Submodule.coe_toAddSubgroup]
  exact (Set.le_hammingMinDist_iff_hammingNorm hbot).mpr hlb

/-! ### Section 5.1, Item 2: Binary $[7, 3, 4]$ Simplex code and $[7, 4, 3]$ Hamming code -/

section BinarySimplex7Illustration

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

/-- The $3 \times 7$ generator matrix $G = [I_3 \mid P]$ of the binary $[7, 3, 4]$ simplex
code. -/
def simplex7GeneratorMatrix : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  Matrix.of ![![1, 0, 0, 1, 1, 0, 1],
              ![0, 1, 0, 1, 0, 1, 1],
              ![0, 0, 1, 0, 1, 1, 1]]

/-- Definitional expansion of `Papers.arxiv_2601_08744.simplex7GeneratorMatrix`. -/
theorem simplex7GeneratorMatrix_def :
    simplex7GeneratorMatrix =
      Matrix.of ![![1, 0, 0, 1, 1, 0, 1],
                  ![0, 1, 0, 1, 0, 1, 1],
                  ![0, 0, 1, 0, 1, 1, 1]] := by
  rfl

/-- The binary $[7, 3, 4]$ simplex code $C \le \mathbb{F}_2^7$ generated by the rows of
`simplex7GeneratorMatrix`. -/
noncomputable def simplex7Code : LinearCode (ZMod 2) (Fin 7) :=
  simplex7GeneratorMatrix.generatedBy

/-- Definitional expansion of `Papers.arxiv_2601_08744.simplex7Code`. -/
theorem simplex7Code_def : simplex7Code = simplex7GeneratorMatrix.generatedBy := by rfl

/-- The displayed $4 \times 7$ matrix $H = [I_4 \mid P^T]$ in the binary $[7, 4, 3]$ Hamming
code illustration. -/
def hamming7DisplayedMatrix : Matrix (Fin 4) (Fin 7) (ZMod 2) :=
  Matrix.of ![![1, 0, 0, 0, 1, 1, 0],
              ![0, 1, 0, 0, 1, 0, 1],
              ![0, 0, 1, 0, 0, 1, 1],
              ![0, 0, 0, 1, 1, 1, 1]]

/-- Definitional expansion of `Papers.arxiv_2601_08744.hamming7DisplayedMatrix`. -/
theorem hamming7DisplayedMatrix_def :
    hamming7DisplayedMatrix =
      Matrix.of ![![1, 0, 0, 0, 1, 1, 0],
                  ![0, 1, 0, 0, 1, 0, 1],
                  ![0, 0, 1, 0, 0, 1, 1],
                  ![0, 0, 0, 1, 1, 1, 1]] := by
  rfl

/-- The systematic $4 \times 7$ dual generator matrix $H_{\mathrm{dual}} = [P^T \mid I_4]$ whose
rows span the exact Euclidean dual `simplex7Code.euclideanDual`. -/
def hamming7DualMatrix : Matrix (Fin 4) (Fin 7) (ZMod 2) :=
  Matrix.of ![![1, 1, 0, 1, 0, 0, 0],
              ![1, 0, 1, 0, 1, 0, 0],
              ![0, 1, 1, 0, 0, 1, 0],
              ![1, 1, 1, 0, 0, 0, 1]]

/-- Definitional expansion of `Papers.arxiv_2601_08744.hamming7DualMatrix`. -/
theorem hamming7DualMatrix_def :
    hamming7DualMatrix =
      Matrix.of ![![1, 1, 0, 1, 0, 0, 0],
                  ![1, 0, 1, 0, 1, 0, 0],
                  ![0, 1, 1, 0, 0, 1, 0],
                  ![1, 1, 1, 0, 0, 0, 1]] := by
  rfl

/-- The binary $[7, 3, 4]$ simplex code `simplex7Code` has dimension `3`. -/
@[simp]
theorem finrank_simplex7Code : Module.finrank (ZMod 2) simplex7Code = 3 :=
  finrank_generatedBy_of_vecMul_eq_zero (by decide)

/-- The binary $[7, 3, 4]$ simplex code `simplex7Code` has $|C| = 2^3 = 8$ codewords. -/
@[simp]
theorem natCard_simplex7Code : Nat.card simplex7Code = 8 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_simplex7Code, Nat.card_eq_fintype_card,
    ZMod.card]
  rfl

/-- The Euclidean dual `simplex7Code.euclideanDual` has dimension `4`. -/
@[simp]
theorem finrank_euclideanDual_simplex7Code :
    Module.finrank (ZMod 2) simplex7Code.euclideanDual = 4 := by
  have h := Submodule.finrank_add_finrank_euclideanDual simplex7Code
  rw [finrank_simplex7Code, Fintype.card_fin] at h
  omega

/-- The dual $[7, 4, 3]$ Hamming code `simplex7Code.euclideanDual` has $|C^\perp| = 2^4 = 16$
codewords. -/
theorem natCard_euclideanDual_simplex7Code : Nat.card simplex7Code.euclideanDual = 16 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_euclideanDual_simplex7Code,
    Nat.card_eq_fintype_card, ZMod.card]
  rfl

/-- The generator matrix `simplex7GeneratorMatrix` and systematic dual matrix `hamming7DualMatrix`
satisfy $G H_{\mathrm{dual}}^T = 0$ over $\mathbb{F}_2$. -/
theorem simplex7GeneratorMatrix_mul_transpose_hamming7DualMatrix_eq_zero :
    simplex7GeneratorMatrix * hamming7DualMatrix.transpose = 0 := by
  decide

/-- The systematic matrix `hamming7DualMatrix` ($[P^T \mid I_4]$) generates the exact Euclidean
dual `simplex7Code.euclideanDual`. -/
theorem hamming7DualMatrix_generatedBy_eq_euclideanDual :
    hamming7DualMatrix.generatedBy = simplex7Code.euclideanDual := by
  have hle : hamming7DualMatrix.generatedBy ≤ simplex7Code.euclideanDual := by
    rw [simplex7Code_def, ← Matrix.checkedBy_eq_euclideanDual_generatedBy,
      Matrix.generatedBy_le_checkedBy_iff]
    decide
  have hdim : Module.finrank (ZMod 2) simplex7Code.euclideanDual ≤
      Module.finrank (ZMod 2) hamming7DualMatrix.generatedBy := by
    rw [finrank_euclideanDual_simplex7Code,
      finrank_generatedBy_of_vecMul_eq_zero (M := hamming7DualMatrix) (by decide)]
  exact Submodule.eq_of_le_of_finrank_le hle hdim

/-- Row `0` of `simplex7GeneratorMatrix` (`1001101`) and row `2` of `hamming7DisplayedMatrix`
(`0010011`) have dot product `1 ≠ 0` over $\mathbb{F}_2$. -/
theorem dotProduct_row_simplex7GeneratorMatrix_hamming7DisplayedMatrix :
    simplex7GeneratorMatrix.row 0 ⬝ᵥ hamming7DisplayedMatrix.row 2 = 1 := by
  decide

/-- Because `simplex7GeneratorMatrix` is $[I_3 \mid P]$ while `hamming7DisplayedMatrix` is written
as $[I_4 \mid P^T]$ with the identity block on the left, their product
`simplex7GeneratorMatrix * hamming7DisplayedMatrix.transpose` is nonzero. -/
theorem simplex7GeneratorMatrix_mul_transpose_hamming7DisplayedMatrix_ne_zero :
    simplex7GeneratorMatrix * hamming7DisplayedMatrix.transpose ≠ 0 := by
  decide

/-- The row space of the displayed matrix `hamming7DisplayedMatrix` is not equal to
`simplex7Code.euclideanDual` (it is a coordinate-permuted $[7, 4, 3]_2$ Hamming code). -/
theorem hamming7DisplayedMatrix_generatedBy_ne_euclideanDual :
    hamming7DisplayedMatrix.generatedBy ≠ simplex7Code.euclideanDual := by
  intro heq
  have hmem : hamming7DisplayedMatrix.row 2 ∈ simplex7Code.euclideanDual := by
    rw [← heq]
    exact hamming7DisplayedMatrix.row_mem_generatedBy 2
  have horth := Submodule.mem_euclideanDual.mp hmem (simplex7GeneratorMatrix.row 0)
    (simplex7GeneratorMatrix.row_mem_generatedBy 0)
  rw [dotProduct_row_simplex7GeneratorMatrix_hamming7DisplayedMatrix] at horth
  exact one_ne_zero horth

/-- The row code of the displayed matrix `hamming7DisplayedMatrix` ($[I_4 \mid P^T]$) is
permutation equivalent to the exact Euclidean dual `simplex7Code.euclideanDual` (generated by
$[P^T \mid I_4]$) via cyclic coordinate shift by `3` on `Fin 7`. -/
theorem isPermutationEquivalent_hamming7DisplayedCode_euclideanDual :
    TauCeti.IsPermutationEquivalent hamming7DisplayedMatrix.generatedBy
      simplex7Code.euclideanDual := by
  rw [TauCeti.isPermutationEquivalent_iff]
  refine ⟨Equiv.addRight (3 : Fin 7), ?_⟩
  rw [← Matrix.generatedBy_submatrix_equiv]
  have hmat :
      hamming7DisplayedMatrix.submatrix id (Equiv.addRight (3 : Fin 7)).symm =
        hamming7DualMatrix := by
    ext r j
    fin_cases r <;> fin_cases j <;> decide
  rw [hmat, hamming7DualMatrix_generatedBy_eq_euclideanDual]

/-- The binary simplex code `simplex7Code` has exact minimum Hamming distance `4`. -/
theorem hammingMinDist_simplex7Code :
    (simplex7Code : Set (Fin 7 → ZMod 2)).hammingMinDist = 4 := by
  refine hammingMinDist_linearCode_eq (w := simplex7GeneratorMatrix.row 0) ?_ (by decide)
    (by decide) ?_
  · rw [simplex7Code_def]
    exact simplex7GeneratorMatrix.row_mem_generatedBy 0
  · intro x hx hx0
    rw [simplex7Code_def, Matrix.mem_generatedBy_iff] at hx
    obtain ⟨a, rfl⟩ := hx
    have hlb : ∀ b : Fin 3 → ZMod 2,
        b ᵥ* simplex7GeneratorMatrix ≠ 0 → 4 ≤ hammingNorm (b ᵥ* simplex7GeneratorMatrix) := by
      decide
    exact hlb a hx0

/-- The binary Hamming code generated by `hamming7DisplayedMatrix` has exact minimum Hamming
distance `3`. -/
theorem hammingMinDist_hamming7DisplayedCode :
    (hamming7DisplayedMatrix.generatedBy : Set (Fin 7 → ZMod 2)).hammingMinDist = 3 := by
  refine hammingMinDist_linearCode_eq (w := hamming7DisplayedMatrix.row 0)
    (hamming7DisplayedMatrix.row_mem_generatedBy 0) (by decide) (by decide) ?_
  intro x hx hx0
  rw [Matrix.mem_generatedBy_iff] at hx
  obtain ⟨a, rfl⟩ := hx
  have hlb : ∀ b : Fin 4 → ZMod 2,
      b ᵥ* hamming7DisplayedMatrix ≠ 0 → 3 ≤ hammingNorm (b ᵥ* hamming7DisplayedMatrix) := by
    decide
  exact hlb a hx0

/-- The Euclidean dual `simplex7Code.euclideanDual` ($[7, 4, 3]_2$ Hamming code) has exact minimum
Hamming distance `3`. -/
theorem hammingMinDist_euclideanDual_simplex7Code :
    (simplex7Code.euclideanDual : Set (Fin 7 → ZMod 2)).hammingMinDist = 3 := by
  rw [← isPermutationEquivalent_hamming7DisplayedCode_euclideanDual.hammingMinDist_eq,
    hammingMinDist_hamming7DisplayedCode]

/-- No standard basis vector $e_i$ belongs to `simplex7Code.euclideanDual`. -/
theorem single_notMem_euclideanDual_simplex7Code (i : Fin 7) :
    Pi.single i (1 : ZMod 2) ∉ simplex7Code.euclideanDual := by
  rw [simplex7Code_def, ← Matrix.checkedBy_eq_euclideanDual_generatedBy, Matrix.mem_checkedBy_iff]
  revert i
  decide

/-- No standard basis vector $e_i$ belongs to `simplex7Code`. -/
theorem single_notMem_simplex7Code (i : Fin 7) :
    Pi.single i (1 : ZMod 2) ∉ simplex7Code := by
  rw [← Submodule.euclideanDual_euclideanDual simplex7Code,
    ← hamming7DualMatrix_generatedBy_eq_euclideanDual,
    ← Matrix.checkedBy_eq_euclideanDual_generatedBy, Matrix.mem_checkedBy_iff]
  revert i
  decide

/-- Every coordinate `i : Fin 7` has support distribution $S_i = 4$ in `simplex7Code`. -/
theorem supportDistribution_simplex7Code (i : Fin 7) :
    supportDistribution (simplex7Code : Set (Fin 7 → ZMod 2)) i = 4 := by
  classical
  have hq : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  have hnot := single_notMem_euclideanDual_simplex7Code i
  rw [supportDistribution_eq_ite_nat]
  simp only [hnot, ↓reduceIte, natCard_simplex7Code, hq]

/-- Every coordinate `i : Fin 7` has support distribution $S_i = 8$ in
`simplex7Code.euclideanDual`. -/
theorem supportDistribution_euclideanDual_simplex7Code (i : Fin 7) :
    supportDistribution (simplex7Code.euclideanDual : Set (Fin 7 → ZMod 2)) i = 8 := by
  classical
  have hq : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  have hnot := single_notMem_simplex7Code i
  rw [supportDistribution_eq_ite_nat, Submodule.euclideanDual_euclideanDual]
  simp only [hnot, ↓reduceIte, natCard_euclideanDual_simplex7Code, hq]

/-- Every coordinate `i : Fin 7` also has support distribution $S_i = 8$ in the code generated by
the displayed $[7, 4, 3]_2$ Hamming matrix `hamming7DisplayedMatrix`. -/
theorem supportDistribution_hamming7DisplayedCode (i : Fin 7) :
    supportDistribution (hamming7DisplayedMatrix.generatedBy : Set (Fin 7 → ZMod 2)) i = 8 := by
  classical
  have hq : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  have hnot : Pi.single i (1 : ZMod 2) ∉ hamming7DisplayedMatrix.generatedBy.euclideanDual := by
    rw [← Matrix.checkedBy_eq_euclideanDual_generatedBy, Matrix.mem_checkedBy_iff]
    revert i
    decide
  have hcard : Nat.card hamming7DisplayedMatrix.generatedBy = 16 := by
    rw [isPermutationEquivalent_hamming7DisplayedCode_euclideanDual.card_eq,
      natCard_euclideanDual_simplex7Code]
  rw [supportDistribution_eq_ite_nat]
  simp only [hnot, ↓reduceIte, hcard, hq]

/-- The support enumerator of `simplex7Code` is $S_C(z) = 4 \sum_{i=1}^7 z^i$. -/
theorem supportEnumerator_simplex7Code :
    supportEnumerator ℚ (simplex7Code : Set (Fin 7 → ZMod 2)) =
      Polynomial.C 4 * coordSumPoly ℚ 7 := by
  rw [supportEnumerator_def, coordSumPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [supportDistribution_simplex7Code i]
  norm_num

/-- The support enumerator of `simplex7Code.euclideanDual` is
$S_{C^\perp}(z) = 8 \sum_{i=1}^7 z^i$. -/
theorem supportEnumerator_euclideanDual_simplex7Code :
    supportEnumerator ℚ (simplex7Code.euclideanDual : Set (Fin 7 → ZMod 2)) =
      Polynomial.C 8 * coordSumPoly ℚ 7 := by
  rw [supportEnumerator_def, coordSumPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [supportDistribution_euclideanDual_simplex7Code i]
  norm_num

/-- Since no standard basis vector $e_i$ lies in `simplex7Code ∪ simplex7Code.euclideanDual`,
`unconstrainedCoordPoly ℚ simplex7Code` equals `coordSumPoly ℚ 7`. -/
theorem unconstrainedCoordPoly_simplex7Code :
    unconstrainedCoordPoly ℚ simplex7Code = coordSumPoly ℚ 7 := by
  classical
  rw [unconstrainedCoordPoly_def, coordSumPoly_def]
  have hfilt :
      Finset.univ.filter (fun i : Fin 7 ↦
        Pi.single i (1 : ZMod 2) ∉
          (simplex7Code : Set (Fin 7 → ZMod 2)) ∪
            (simplex7Code.euclideanDual : Set (Fin 7 → ZMod 2))) = Finset.univ := by
    rw [Finset.filter_eq_self]
    intro i _
    rw [Set.mem_union, SetLike.mem_coe, SetLike.mem_coe, not_or]
    exact ⟨single_notMem_simplex7Code i, single_notMem_euclideanDual_simplex7Code i⟩
  rw [hfilt]

/-- Both the left-hand side $\frac{1}{|C|} S_C(z) + \frac{1}{|C^\perp|} S_{C^\perp}(z)$ and the
right-hand side $\frac{q-1}{q} (\sum_{i=1}^7 z^i + \sum_{e_i \notin C \cup C^\perp} z^i)$ of the
support enumerator identity evaluate to $\sum_{i=1}^7 z^i$ for `simplex7Code`. -/
theorem supportEnumerator_identity_simplex7Code :
    Polynomial.C (Nat.card simplex7Code : ℚ)⁻¹ *
          supportEnumerator ℚ (simplex7Code : Set (Fin 7 → ZMod 2)) +
        Polynomial.C (Nat.card simplex7Code.euclideanDual : ℚ)⁻¹ *
          supportEnumerator ℚ (simplex7Code.euclideanDual : Set (Fin 7 → ZMod 2)) =
      coordSumPoly ℚ 7 ∧
    Polynomial.C (((Nat.card (ZMod 2) : ℚ) - 1) / (Nat.card (ZMod 2) : ℚ)) *
        (coordSumPoly ℚ 7 + unconstrainedCoordPoly ℚ simplex7Code) =
      coordSumPoly ℚ 7 := by
  refine ⟨?_, ?_⟩
  · rw [natCard_simplex7Code, natCard_euclideanDual_simplex7Code, supportEnumerator_simplex7Code,
      supportEnumerator_euclideanDual_simplex7Code, ← mul_assoc, ← mul_assoc, ← add_mul,
      ← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_add]
    norm_num
  · rw [unconstrainedCoordPoly_simplex7Code, Nat.card_eq_fintype_card, ZMod.card, ← two_mul,
      ← Polynomial.C_ofNat, ← mul_assoc, ← Polynomial.C_mul]
    norm_num

end BinarySimplex7Illustration

/-! ### Section 5.1, Item 3: Binary $[3, 1, 3]$ Repetition code and $[3, 2, 2]$ dual -/

section Repetition3Illustration

/-- Explicit membership characterization of the length-3 binary repetition code: a word lies in
`TauCeti.repetitionCode (ZMod 2) (Fin 3)` if and only if it is `000` or `111`. -/
theorem mem_repetitionCode_fin3_iff {x : Fin 3 → ZMod 2} :
    x ∈ TauCeti.repetitionCode (ZMod 2) (Fin 3) ↔ x = ![0, 0, 0] ∨ x = ![1, 1, 1] := by
  rw [TauCeti.mem_repetitionCode]
  constructor
  · rintro ⟨a, rfl⟩
    fin_cases a
    · exact Or.inl (by ext i; fin_cases i <;> rfl)
    · exact Or.inr (by ext i; fin_cases i <;> rfl)
  · rintro (rfl | rfl)
    · exact ⟨0, by ext i; fin_cases i <;> rfl⟩
    · exact ⟨1, by ext i; fin_cases i <;> rfl⟩

/-- Set equality for the length-3 binary repetition code `{000, 111}`. -/
theorem coe_repetitionCode_fin3 :
    (TauCeti.repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) =
      {![0, 0, 0], ![1, 1, 1]} := by
  ext x
  rw [SetLike.mem_coe, mem_repetitionCode_fin3_iff, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Explicit membership characterization of the dual even-weight code: a word lies in
`(TauCeti.repetitionCode (ZMod 2) (Fin 3)).euclideanDual` if and only if it is `000`, `011`,
`101`, or `110`. -/
theorem mem_euclideanDual_repetitionCode_fin3_iff {x : Fin 3 → ZMod 2} :
    x ∈ (TauCeti.repetitionCode (ZMod 2) (Fin 3)).euclideanDual ↔
      x = ![0, 0, 0] ∨ x = ![0, 1, 1] ∨ x = ![1, 0, 1] ∨ x = ![1, 1, 0] := by
  rw [TauCeti.euclideanDual_repetitionCode, TauCeti.mem_singleParityCheckCode]
  revert x
  decide

/-- Set equality for the even-weight dual code
`(TauCeti.repetitionCode (ZMod 2) (Fin 3)).euclideanDual`. -/
theorem coe_euclideanDual_repetitionCode_fin3 :
    ((TauCeti.repetitionCode (ZMod 2) (Fin 3)).euclideanDual : Set (Fin 3 → ZMod 2)) =
      {![0, 0, 0], ![0, 1, 1], ![1, 0, 1], ![1, 1, 0]} := by
  ext x
  rw [SetLike.mem_coe, mem_euclideanDual_repetitionCode_fin3_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

/-- The binary repetition code `TauCeti.repetitionCode (ZMod 2) (Fin 3)` of length `3` has
$|C| = 2$ codewords. -/
theorem natCard_repetitionCode_fin3 :
    Nat.card (TauCeti.repetitionCode (ZMod 2) (Fin 3)) = 2 := by
  rw [TauCeti.natCard_repetitionCode, Nat.card_eq_fintype_card, ZMod.card]

/-- The binary repetition code `TauCeti.repetitionCode (ZMod 2) (Fin 3)` has dimension `1`. -/
theorem finrank_repetitionCode_fin3 :
    Module.finrank (ZMod 2) (TauCeti.repetitionCode (ZMod 2) (Fin 3)) = 1 := by
  have h := Module.natCard_eq_pow_finrank (K := ZMod 2)
    (V := TauCeti.repetitionCode (ZMod 2) (Fin 3))
  rw [natCard_repetitionCode_fin3, Nat.card_eq_fintype_card, ZMod.card] at h
  exact Nat.pow_right_injective (by decide : 1 < 2) (by simpa using h.symm)

/-- The dual even-weight code `(TauCeti.repetitionCode (ZMod 2) (Fin 3)).euclideanDual` has
$|C^\perp| = 4$ codewords. -/
theorem natCard_euclideanDual_repetitionCode_fin3 :
    Nat.card (TauCeti.repetitionCode (ZMod 2) (Fin 3)).euclideanDual = 4 := by
  rw [TauCeti.euclideanDual_repetitionCode, TauCeti.natCard_singleParityCheckCode,
    Nat.card_eq_fintype_card, ZMod.card, Fintype.card_fin]
  rfl

/-- The dual even-weight code `(TauCeti.repetitionCode (ZMod 2) (Fin 3)).euclideanDual` has
dimension `2`. -/
theorem finrank_euclideanDual_repetitionCode_fin3 :
    Module.finrank (ZMod 2) (TauCeti.repetitionCode (ZMod 2) (Fin 3)).euclideanDual = 2 := by
  have h := Submodule.finrank_add_finrank_euclideanDual (TauCeti.repetitionCode (ZMod 2) (Fin 3))
  rw [finrank_repetitionCode_fin3, Fintype.card_fin] at h
  omega

/-- The binary length-3 repetition code has exact minimum Hamming distance `3`. -/
theorem hammingMinDist_repetitionCode_fin3 :
    (TauCeti.repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)).hammingMinDist = 3 := by
  refine hammingMinDist_linearCode_eq (w := (![1, 1, 1] : Fin 3 → ZMod 2))
    (mem_repetitionCode_fin3_iff.mpr (Or.inr rfl)) (by decide) (by decide) ?_
  intro x hx hx0
  rcases mem_repetitionCode_fin3_iff.mp hx with rfl | rfl
  · exact absurd (by decide : (![0, 0, 0] : Fin 3 → ZMod 2) = 0) hx0
  · decide

/-- The dual even-weight code `(TauCeti.repetitionCode (ZMod 2) (Fin 3)).euclideanDual` has exact
minimum Hamming distance `2`. -/
theorem hammingMinDist_euclideanDual_repetitionCode_fin3 :
    ((TauCeti.repetitionCode (ZMod 2) (Fin 3)).euclideanDual :
      Set (Fin 3 → ZMod 2)).hammingMinDist = 2 := by
  refine hammingMinDist_linearCode_eq (w := (![0, 1, 1] : Fin 3 → ZMod 2))
    (mem_euclideanDual_repetitionCode_fin3_iff.mpr (Or.inr (Or.inl rfl)))
    (by decide) (by decide) ?_
  intro x hx hx0
  rcases mem_euclideanDual_repetitionCode_fin3_iff.mp hx with rfl | rfl | rfl | rfl
  · exact absurd (by decide : (![0, 0, 0] : Fin 3 → ZMod 2) = 0) hx0
  all_goals decide

/-- No standard basis vector $e_i$ belongs to `TauCeti.repetitionCode (ZMod 2) (Fin 3)`. -/
theorem single_notMem_repetitionCode_fin3 (i : Fin 3) :
    Pi.single i (1 : ZMod 2) ∉ TauCeti.repetitionCode (ZMod 2) (Fin 3) := by
  rw [TauCeti.mem_repetitionCode]
  revert i
  decide

/-- No standard basis vector $e_i$ belongs to
`(TauCeti.repetitionCode (ZMod 2) (Fin 3)).euclideanDual`. -/
theorem single_notMem_euclideanDual_repetitionCode_fin3 (i : Fin 3) :
    Pi.single i (1 : ZMod 2) ∉ (TauCeti.repetitionCode (ZMod 2) (Fin 3)).euclideanDual := by
  rw [TauCeti.euclideanDual_repetitionCode, TauCeti.mem_singleParityCheckCode]
  revert i
  decide

/-- Every coordinate `i : Fin 3` has support distribution $S_i = 1$ in
`TauCeti.repetitionCode (ZMod 2) (Fin 3)`. -/
theorem supportDistribution_repetitionCode_fin3 (i : Fin 3) :
    supportDistribution
      (TauCeti.repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) i = 1 := by
  classical
  have hq : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  have hnot := single_notMem_euclideanDual_repetitionCode_fin3 i
  rw [supportDistribution_eq_ite_nat]
  simp only [hnot, ↓reduceIte, natCard_repetitionCode_fin3, hq]

/-- Every coordinate `i : Fin 3` has support distribution $S_i = 2$ in
`(TauCeti.repetitionCode (ZMod 2) (Fin 3)).euclideanDual`. -/
theorem supportDistribution_euclideanDual_repetitionCode_fin3 (i : Fin 3) :
    supportDistribution
      ((TauCeti.repetitionCode (ZMod 2) (Fin 3)).euclideanDual : Set (Fin 3 → ZMod 2)) i = 2 := by
  classical
  have hq : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  have hnot := single_notMem_repetitionCode_fin3 i
  rw [supportDistribution_eq_ite_nat, Submodule.euclideanDual_euclideanDual]
  simp only [hnot, ↓reduceIte, natCard_euclideanDual_repetitionCode_fin3, hq]

/-- The support enumerator of `TauCeti.repetitionCode (ZMod 2) (Fin 3)` is
$S_C(z) = z^1 + z^2 + z^3$. -/
theorem supportEnumerator_repetitionCode_fin3 :
    supportEnumerator ℚ (TauCeti.repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) =
      coordSumPoly ℚ 3 := by
  rw [supportEnumerator_def, coordSumPoly_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [supportDistribution_repetitionCode_fin3 i]
  simp

/-- The support enumerator of `(TauCeti.repetitionCode (ZMod 2) (Fin 3)).euclideanDual` is
$S_{C^\perp}(z) = 2(z^1 + z^2 + z^3)$. -/
theorem supportEnumerator_euclideanDual_repetitionCode_fin3 :
    supportEnumerator ℚ
        ((TauCeti.repetitionCode (ZMod 2) (Fin 3)).euclideanDual : Set (Fin 3 → ZMod 2)) =
      Polynomial.C 2 * coordSumPoly ℚ 3 := by
  rw [supportEnumerator_def, coordSumPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [supportDistribution_euclideanDual_repetitionCode_fin3 i]
  norm_num

/-- Since no standard basis vector $e_i$ lies in the union of
`TauCeti.repetitionCode (ZMod 2) (Fin 3)` and its dual,
`unconstrainedCoordPoly ℚ (TauCeti.repetitionCode (ZMod 2) (Fin 3))` equals `coordSumPoly ℚ 3`. -/
theorem unconstrainedCoordPoly_repetitionCode_fin3 :
    unconstrainedCoordPoly ℚ (TauCeti.repetitionCode (ZMod 2) (Fin 3)) = coordSumPoly ℚ 3 := by
  classical
  rw [unconstrainedCoordPoly_def, coordSumPoly_def]
  have hfilt :
      Finset.univ.filter (fun i : Fin 3 ↦
        Pi.single i (1 : ZMod 2) ∉
          (TauCeti.repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) ∪
            ((TauCeti.repetitionCode (ZMod 2) (Fin 3)).euclideanDual :
              Set (Fin 3 → ZMod 2))) = Finset.univ := by
    rw [Finset.filter_eq_self]
    intro i _
    rw [Set.mem_union, SetLike.mem_coe, SetLike.mem_coe, not_or]
    exact ⟨single_notMem_repetitionCode_fin3 i, single_notMem_euclideanDual_repetitionCode_fin3 i⟩
  rw [hfilt]

/-- Both the left-hand side $\frac{1}{|C|} S_C(z) + \frac{1}{|C^\perp|} S_{C^\perp}(z)$ and the
right-hand side $\frac{q-1}{q} (\sum_{i=1}^3 z^i + \sum_{e_i \notin C \cup C^\perp} z^i)$ of the
support enumerator identity evaluate to $z^1 + z^2 + z^3$ for the binary length-3 repetition
code. -/
theorem supportEnumerator_identity_repetitionCode_fin3 :
    Polynomial.C (Nat.card (TauCeti.repetitionCode (ZMod 2) (Fin 3)) : ℚ)⁻¹ *
          supportEnumerator ℚ
            (TauCeti.repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) +
        Polynomial.C
            (Nat.card (TauCeti.repetitionCode (ZMod 2) (Fin 3)).euclideanDual : ℚ)⁻¹ *
          supportEnumerator ℚ
            ((TauCeti.repetitionCode (ZMod 2) (Fin 3)).euclideanDual :
              Set (Fin 3 → ZMod 2)) =
      coordSumPoly ℚ 3 ∧
    Polynomial.C (((Nat.card (ZMod 2) : ℚ) - 1) / (Nat.card (ZMod 2) : ℚ)) *
        (coordSumPoly ℚ 3 +
          unconstrainedCoordPoly ℚ (TauCeti.repetitionCode (ZMod 2) (Fin 3))) =
      coordSumPoly ℚ 3 := by
  refine ⟨?_, ?_⟩
  · rw [natCard_repetitionCode_fin3, natCard_euclideanDual_repetitionCode_fin3,
      supportEnumerator_repetitionCode_fin3, supportEnumerator_euclideanDual_repetitionCode_fin3,
      ← mul_assoc, ← Polynomial.C_mul, ← add_mul, ← Polynomial.C_add]
    norm_num
  · rw [unconstrainedCoordPoly_repetitionCode_fin3, Nat.card_eq_fintype_card, ZMod.card,
      ← two_mul, ← Polynomial.C_ofNat, ← mul_assoc, ← Polynomial.C_mul]
    norm_num

end Repetition3Illustration

end Papers.arxiv_2601_08744
