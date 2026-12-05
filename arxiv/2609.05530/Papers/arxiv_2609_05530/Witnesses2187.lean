module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjit Singh Mehat, "Tensor constructions
   for Euler magic matrices and proper examples of orders 9, 27, 81 and 243", arXiv:2609.05530
   (v1), https://arxiv.org/abs/2609.05530. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05530.Witnesses243_729

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Proper Euler Magic Witness of Order 2187

Formalization of the order-$2187$ construction in Section 7 and Appendix A (`prop:computational`
and `app:tuples`) of S. S. Mehat, *Tensor constructions for Euler magic matrices and proper
examples of orders 9, 27, 81 and 243* (`arXiv:2609.05530v1`).

## Main declarations

- `Papers.«arxiv-2609.05530».factorB2187_6`, `Papers.«arxiv-2609.05530».factorB2187_7`,
  `Papers.«arxiv-2609.05530».witnessMatrix2187`,
  `Papers.«arxiv-2609.05530».exists_proper_eulerMagic_2187`,
  `Papers.«arxiv-2609.05530».proposition_computational_729_2187`: proper Euler magic matrix of
  order $2187$ with constant $1\,374\,777\,097\,726\,234\,503\,832\,371\,133\,749\,225$,
  completing Proposition 7.1 (`prop:computational`).
-/

public section

namespace Papers.arxiv_2609_05530

open Matrix

/-- Sixth order-3 orthogonality factor for order `2187` (`app:tuples`), with constant `488601`. -/
def factorB2187_6 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -89 | 0, 1 => 662 | 0, 2 => 206
    | 1, 0 => 298 | 1, 1 => -151 | 1, 2 => 614
    | 2, 0 => 626 | 2, 1 => 166 | 2, 2 => -263

/-- Seventh order-3 orthogonality factor for order `2187` (`app:tuples`), with constant
`522729`. -/
def factorB2187_7 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -127 | 0, 1 => 622 | 0, 2 => 346
    | 1, 0 => 466 | 1, 1 => -193 | 1, 2 => 518
    | 2, 0 => 538 | 2, 1 => 314 | 2, 2 => -367

theorem isOrthogonalityFactor_factorB2187_6 : IsOrthogonalityFactor factorB2187_6 488601 := by
  rw [isOrthogonalityFactor_iff]
  refine ⟨by norm_num, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem isOrthogonalityFactor_factorB2187_7 : IsOrthogonalityFactor factorB2187_7 522729 := by
  rw [isOrthogonalityFactor_iff]
  refine ⟨by norm_num, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The block-diagonal reindexing `L_{27} ⊕ L_9 ⊕ L_9 ∈ GL_7(𝔽_3)` (`prop:computational`). -/
def reindex2187 : Matrix.GeneralLinearGroup (Fin 7) (ZMod 3) :=
  directSumGL reindexL27 (directSumGL reindexL9 reindexL9)

theorem satisfiesSupportCriterion_reindex2187 : satisfiesSupportCriterion reindex2187 := by
  rw [reindex2187, satisfiesSupportCriterion_directSumGL_iff,
    satisfiesSupportCriterion_directSumGL_iff]
  exact ⟨satisfiesSupportCriterion_reindexL27,
    satisfiesSupportCriterion_reindexL9, satisfiesSupportCriterion_reindexL9⟩

/-- The order-`2187` witness `M_{L_{27} ⊕ L_9 ⊕ L_9}(B_1, …, B_7)` from Proposition 7.1
(`prop:computational`). -/
def witnessMatrix2187 : Matrix (Fin 2187) (Fin 2187) ℤ :=
  (reindexedTensorProd reindex2187
    ![factorA243, factorA729_2, factorC243, factorD243, factorA729_5,
      factorB2187_6, factorB2187_7]).submatrix
    (finCongr (by norm_num)) (finCongr (by norm_num))

/-- `witnessMatrix2187` is Euler magic of order `2187` with constant
`1374777097726234503832371133749225` (`prop:computational`). -/
theorem isEulerMagic_witnessMatrix2187 :
    IsEulerMagic witnessMatrix2187 1374777097726234503832371133749225 := by
  have hprod :
      (∏ i : Fin 7,
        (![3249, 9025, 21609, 53361, 159201, 488601, 522729] : Fin 7 → ℤ) i) =
        1374777097726234503832371133749225 := by
    simp [Fin.prod_univ_seven]
  have h := isEulerMagic_reindexedTensorProd reindex2187 satisfiesSupportCriterion_reindex2187
    ![factorA243, factorA729_2, factorC243, factorD243, factorA729_5,
      factorB2187_6, factorB2187_7]
    ![3249, 9025, 21609, 53361, 159201, 488601, 522729]
    (by intro i
        fin_cases i
        · exact isOrthogonalityFactor_factorA243
        · exact isOrthogonalityFactor_factorA729_2
        · exact isOrthogonalityFactor_factorC243
        · exact isOrthogonalityFactor_factorD243
        · exact isOrthogonalityFactor_factorA729_5
        · exact isOrthogonalityFactor_factorB2187_6
        · exact isOrthogonalityFactor_factorB2187_7)
  rw [hprod] at h
  exact isEulerMagic_submatrix_finCongr (by norm_num) h

private abbrev sqTableB2187_6 : SqTable9 :=
  (7921, 438244, 42436, 88804, 22801, 376996, 391876, 27556, 69169)

private theorem entrySquareArray_six_2187_mem (i : Fin 6) (v : Fin 3 × Fin 3) :
    (entrySquareArray (![factorA243, factorA729_2, factorC243, factorD243, factorA729_5,
      factorB2187_6] i) v.1 v.2).natAbs ∈
      sqTableA243.toList ++ sqTableA729_2.toList ++ sqTableC243.toList ++
        sqTableD243.toList ++ sqTableA729_5.toList ++ sqTableB2187_6.toList := by
  fin_cases i
  · exact List.mem_append_left _ (entrySquareArray_five_729_mem 0 v)
  · exact List.mem_append_left _ (entrySquareArray_five_729_mem 1 v)
  · exact List.mem_append_left _ (entrySquareArray_five_729_mem 2 v)
  · exact List.mem_append_left _ (entrySquareArray_five_729_mem 3 v)
  · exact List.mem_append_left _ (entrySquareArray_five_729_mem 4 v)
  · rcases v with ⟨x, y⟩; fin_cases x <;> fin_cases y <;>
      exact List.mem_append_right _ (by decide)

private theorem injective_prod_six_2187 :
    Function.Injective (fun p : Fin 6 → Fin 3 × Fin 3 ↦
      ∏ i : Fin 6, entrySquareArray
        (![factorA243, factorA729_2, factorC243, factorD243, factorA729_5,
          factorB2187_6] i)
        (p i).1 (p i).2) := by
  have hsnoc :
      Fin.snoc (α := fun _ ↦ Matrix (Fin 3) (Fin 3) ℤ)
          ![factorA243, factorA729_2, factorC243, factorD243, factorA729_5] factorB2187_6 =
        ![factorA243, factorA729_2, factorC243, factorD243, factorA729_5, factorB2187_6] := by
    ext i
    fin_cases i <;> rfl
  have hndvd_list :
      ∀ (j : Fin 8), ∀ n ∈ sqTableA243.toList ++ sqTableA729_2.toList ++ sqTableC243.toList ++
          sqTableD243.toList ++ sqTableA729_5.toList,
        ¬ (![89, 331, 103, 149, 151, 307, 313, 263] j ∣ n) := by
    decide
  rw [← hsnoc]
  refine injective_prod_snoc_of_eight_primes
    ![factorA243, factorA729_2, factorC243, factorD243, factorA729_5] factorB2187_6
    injective_prod_five_729
    (by intro v; rcases v with ⟨x, y⟩; fin_cases x <;> fin_cases y <;> decide)
    ![89, 331, 103, 149, 151, 307, 313, 263]
    ![(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 2)]
    (by intro j; fin_cases j <;> norm_num)
    (by intro j₁ j₂ h; fin_cases j₁ <;> fin_cases j₂ <;> simp at h ⊢)
    (by intro j; fin_cases j <;> decide)
    (by intro j v hv; fin_cases j <;> rcases v with ⟨x, y⟩ <;>
          fin_cases x <;> fin_cases y <;> simp at hv <;> decide)
    (fun j i v ↦ hndvd_list j _ (entrySquareArray_five_729_mem i v))

/-- `witnessMatrix2187` is proper (`4,782,969` pairwise distinct entry squares,
`prop:computational`). -/
theorem isProper_witnessMatrix2187 : IsProper witnessMatrix2187 := by
  have hsnoc :
      Fin.snoc (α := fun _ ↦ Matrix (Fin 3) (Fin 3) ℤ)
          ![factorA243, factorA729_2, factorC243, factorD243, factorA729_5,
            factorB2187_6] factorB2187_7 =
        ![factorA243, factorA729_2, factorC243, factorD243, factorA729_5,
          factorB2187_6, factorB2187_7] := by
    ext i
    fin_cases i <;> rfl
  have hndvd_list :
      ∀ (j : Fin 8), ∀ n ∈ sqTableA243.toList ++ sqTableA729_2.toList ++ sqTableC243.toList ++
          sqTableD243.toList ++ sqTableA729_5.toList ++ sqTableB2187_6.toList,
        ¬ (![127, 311, 173, 233, 193, 269, 157, 367] j ∣ n) := by
    decide
  have hdistinct :
      Function.Injective (fun p : Fin 7 → Fin 3 × Fin 3 ↦
        ∏ i : Fin 7, entrySquareArray
          (![factorA243, factorA729_2, factorC243, factorD243, factorA729_5,
            factorB2187_6, factorB2187_7] i)
          (p i).1 (p i).2) := by
    rw [← hsnoc]
    refine injective_prod_snoc_of_eight_primes
      ![factorA243, factorA729_2, factorC243, factorD243, factorA729_5, factorB2187_6]
      factorB2187_7
      injective_prod_six_2187
      (by intro v; rcases v with ⟨x, y⟩; fin_cases x <;> fin_cases y <;> decide)
      ![127, 311, 173, 233, 193, 269, 157, 367]
      ![(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2)]
      (by intro j; fin_cases j <;> norm_num)
      (by intro j₁ j₂ h; fin_cases j₁ <;> fin_cases j₂ <;> simp at h ⊢)
      (by intro j; fin_cases j <;> decide)
      (by intro j v hv; fin_cases j <;> rcases v with ⟨x, y⟩ <;>
            fin_cases x <;> fin_cases y <;> simp at hv <;> decide)
      (fun j i v ↦ hndvd_list j _ (entrySquareArray_six_2187_mem i v))
  exact isProper_submatrix_finCongr (by norm_num)
    ((isProper_reindexedTensorProd_iff _ _).mpr hdistinct)

/-- Existence of a proper Euler magic matrix of order `2187` (`prop:computational`). -/
theorem exists_proper_eulerMagic_2187 :
    ∃ (M : Matrix (Fin 2187) (Fin 2187) ℤ) (γ : ℤ), IsEulerMagic M γ ∧ IsProper M :=
  ⟨witnessMatrix2187, 1374777097726234503832371133749225, isEulerMagic_witnessMatrix2187,
    isProper_witnessMatrix2187⟩

/-- **Proposition 7.1 (`prop:computational`)**: Tuples of six and seven order-`3` orthogonality
factors yield proper Euler magic matrices of orders `729 = 3^6` and `2187 = 3^7` with constants
`1383621370577137212748452225` and `1374777097726234503832371133749225`. -/
theorem proposition_computational_729_2187 :
    (∃ M : Matrix (Fin 729) (Fin 729) ℤ,
      IsEulerMagic M 1383621370577137212748452225 ∧ IsProper M) ∧
    (∃ M : Matrix (Fin 2187) (Fin 2187) ℤ,
      IsEulerMagic M 1374777097726234503832371133749225 ∧ IsProper M) :=
  ⟨⟨witnessMatrix729, isEulerMagic_witnessMatrix729, isProper_witnessMatrix729⟩,
   ⟨witnessMatrix2187, isEulerMagic_witnessMatrix2187, isProper_witnessMatrix2187⟩⟩

end Papers.arxiv_2609_05530
