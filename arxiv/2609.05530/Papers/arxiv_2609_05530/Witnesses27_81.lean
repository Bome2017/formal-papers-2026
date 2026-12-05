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

public import Papers.arxiv_2609_05530.PropernessAndNine
public import Papers.arxiv_2609_05530.TupleProductCheck

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Proper Euler Magic Witnesses of Orders 27 and 81

Formalization of the order-$27$ and order-$81$ constructions in Section 5 (`thm:tower` and
`tab:tower`) of S. S. Mehat, *Tensor constructions for Euler magic matrices and proper examples of
orders 9, 27, 81 and 243* (`arXiv:2609.05530v1`).

## Main declarations

- `Papers.«arxiv-2609.05530».factorA27`, `Papers.«arxiv-2609.05530».factorB27`,
  `Papers.«arxiv-2609.05530».factorC27`, `Papers.«arxiv-2609.05530».witnessMatrix27`,
  `Papers.«arxiv-2609.05530».exists_proper_eulerMagic_27`: proper Euler magic matrix of order
  $27$ with constant $5041 \cdot 9801 \cdot 11025 = 544\,710\,422\,025 = 738045^2$.
- `Papers.«arxiv-2609.05530».factorA81`, `Papers.«arxiv-2609.05530».factorB81`,
  `Papers.«arxiv-2609.05530».factorC81`, `Papers.«arxiv-2609.05530».factorD81`,
  `Papers.«arxiv-2609.05530».witnessMatrix81`,
  `Papers.«arxiv-2609.05530».exists_proper_eulerMagic_81`: proper Euler magic matrix of order
  $81$ with constant $11025 \cdot 17161 \cdot 21609 \cdot 29241 = 119\,549\,586\,891\,519\,225 =
  345759435^2$.
-/

public section

namespace Papers.arxiv_2609_05530

open Matrix

/-! ### Order 27 Witness (`thm:tower`, `k = 3`) -/

/-- First order-3 orthogonality factor `A` for order `27` (`thm:tower`), with constant
`5041 = 71^2`. -/
def factorA27 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 51 | 0, 1 => 46 | 0, 2 => 18
    | 1, 0 => 42 | 1, 1 => -54 | 1, 2 => 19
    | 2, 0 => 26 | 2, 1 => -3 | 2, 2 => -66

/-- Second order-3 orthogonality factor `B` for order `27` (`thm:tower`), with constant
`9801 = 99^2`. -/
def factorB27 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 31 | 0, 1 => 86 | 0, 2 => 38
    | 1, 0 => 74 | 1, 1 => -47 | 1, 2 => 46
    | 2, 0 => 58 | 2, 1 => 14 | 2, 2 => -79

/-- Third order-3 orthogonality factor `C` for order `27` (`thm:tower`), with constant
`11025 = 105^2`. -/
def factorC27 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -1 | 0, 1 => 100 | 0, 2 => 32
    | 1, 0 => 80 | 1, 1 => -20 | 1, 2 => 65
    | 2, 0 => 68 | 2, 1 => 25 | 2, 2 => -76

theorem isOrthogonalityFactor_factorA27 : IsOrthogonalityFactor factorA27 5041 := by
  rw [isOrthogonalityFactor_iff]
  refine ⟨by norm_num, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem isOrthogonalityFactor_factorB27 : IsOrthogonalityFactor factorB27 9801 := by
  rw [isOrthogonalityFactor_iff]
  refine ⟨by norm_num, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem isOrthogonalityFactor_factorC27 : IsOrthogonalityFactor factorC27 11025 := by
  rw [isOrthogonalityFactor_iff]
  refine ⟨by norm_num, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private abbrev sqTableA27 : SqTable9 := (2601, 2116, 324, 1764, 2916, 361, 676, 9, 4356)

private abbrev sqTableB27 : SqTable9 := (961, 7396, 1444, 5476, 2209, 2116, 3364, 196, 6241)

private abbrev sqTableC27 : SqTable9 := (1, 10000, 1024, 6400, 400, 4225, 4624, 625, 5776)

/-- The order-`27` witness `M_{L_{27}}(A, B, C)` from Theorem 5.1 (`thm:tower`). -/
def witnessMatrix27 : Matrix (Fin 27) (Fin 27) ℤ :=
  reindexedTensorProd reindexL27 ![factorA27, factorB27, factorC27]

/-- `witnessMatrix27` is Euler magic of order `27` with constant
`544710422025 = 738045^2` (`thm:tower`, `tab:tower`). -/
theorem isEulerMagic_witnessMatrix27 :
    IsEulerMagic witnessMatrix27 544710422025 ∧ (544710422025 : ℤ) = 738045 ^ 2 := by
  refine ⟨?_, by norm_num⟩
  have h := isEulerMagic_reindexL27 isOrthogonalityFactor_factorA27
    isOrthogonalityFactor_factorB27 isOrthogonalityFactor_factorC27
  simpa only [witnessMatrix27,
    show (5041 : ℤ) * 9801 * 11025 = 544710422025 by norm_num] using h

/-- `witnessMatrix27` is proper (`729` pairwise distinct entry squares, `thm:tower`). -/
theorem isProper_witnessMatrix27 : IsProper witnessMatrix27 := by
  rw [witnessMatrix27, isProper_reindexedTensorProd_iff]
  refine injective_prod_entrySquareArray_of_bucket4PairMod (M := 1)
    ![factorA27, factorB27, factorC27] ![sqTableA27, sqTableB27, sqTableC27]
    [sqTableA27.toList, sqTableB27.toList] [sqTableC27.toList] rfl ?_ ?_
  · intro i x y
    fin_cases i <;> fin_cases x <;> fin_cases y <;> decide
  · intro r
    fin_cases r
    decide +kernel

/-- Existence of a proper Euler magic matrix of order `27` (`thm:tower`). -/
theorem exists_proper_eulerMagic_27 :
    ∃ (M : Matrix (Fin 27) (Fin 27) ℤ) (γ : ℤ), IsEulerMagic M γ ∧ IsProper M :=
  ⟨witnessMatrix27, 544710422025, isEulerMagic_witnessMatrix27.1, isProper_witnessMatrix27⟩

/-! ### Order 81 Witness (`thm:tower`, `k = 4`) -/

/-- First order-3 orthogonality factor `A'` for order `81` (`thm:tower`), with constant
`11025 = 105^2`. -/
def factorA81 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 92 | 0, 1 => 44 | 0, 2 => 25
    | 1, 0 => 40 | 1, 1 => -95 | 1, 2 => 20
    | 2, 0 => 31 | 2, 1 => -8 | 2, 2 => -100

/-- Second order-3 orthogonality factor `B'` for order `81` (`thm:tower`), with constant
`17161 = 131^2`. -/
def factorB81 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 66 | 0, 1 => 102 | 0, 2 => 49
    | 1, 0 => 94 | 1, 1 => -81 | 1, 2 => 42
    | 2, 0 => 63 | 2, 1 => 14 | 2, 2 => -114

/-- Third order-3 orthogonality factor `C'` for order `81` (`thm:tower`), with constant
`21609 = 147^2`. -/
def factorC81 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -2 | 0, 1 => 127 | 0, 2 => 74
    | 1, 0 => 113 | 1, 1 => -46 | 1, 2 => 82
    | 2, 0 => 94 | 2, 1 => 58 | 2, 2 => -97

/-- Fourth order-3 orthogonality factor `D'` for order `81` (`thm:tower`), with constant
`29241 = 171^2`. -/
def factorD81 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 26 | 0, 1 => 134 | 0, 2 => 103
    | 1, 0 => 118 | 1, 1 => -89 | 1, 2 => 86
    | 2, 0 => 121 | 2, 1 => 58 | 2, 2 => -106

theorem isOrthogonalityFactor_factorA81 : IsOrthogonalityFactor factorA81 11025 := by
  rw [isOrthogonalityFactor_iff]
  refine ⟨by norm_num, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem isOrthogonalityFactor_factorB81 : IsOrthogonalityFactor factorB81 17161 := by
  rw [isOrthogonalityFactor_iff]
  refine ⟨by norm_num, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem isOrthogonalityFactor_factorC81 : IsOrthogonalityFactor factorC81 21609 := by
  rw [isOrthogonalityFactor_iff]
  refine ⟨by norm_num, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem isOrthogonalityFactor_factorD81 : IsOrthogonalityFactor factorD81 29241 := by
  rw [isOrthogonalityFactor_iff]
  refine ⟨by norm_num, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private abbrev sqTableA81 : SqTable9 := (8464, 1936, 625, 1600, 9025, 400, 961, 64, 10000)

private abbrev sqTableB81 : SqTable9 := (4356, 10404, 2401, 8836, 6561, 1764, 3969, 196, 12996)

private abbrev sqTableC81 : SqTable9 := (4, 16129, 5476, 12769, 2116, 6724, 8836, 3364, 9409)

private abbrev sqTableD81 : SqTable9 := (676, 17956, 10609, 13924, 7921, 7396, 14641, 3364, 11236)

/-- The order-`81` witness `M_{L_9}(A', B') ⊗ M_{L_9}(C', D')` from Theorem 5.1 (`thm:tower`). -/
def witnessMatrix81 : Matrix (Fin 81) (Fin 81) ℤ :=
  (lexKronecker
    (reindexedTensorProd reindexL9 ![factorA81, factorB81])
    (reindexedTensorProd reindexL9 ![factorC81, factorD81])).submatrix
    (finCongr (by norm_num)) (finCongr (by norm_num))

/-- `witnessMatrix81` equals the single reindexed tensor product
`M_{L_9 ⊕ L_9}(A', B', C', D')` via Lemma 3.12 (`lem:dsum`). -/
theorem witnessMatrix81_eq_reindexedTensorProd :
    witnessMatrix81 =
      (reindexedTensorProd (directSumGL reindexL9 reindexL9)
        ![factorA81, factorB81, factorC81, factorD81]).submatrix
        (finCongr (by norm_num)) (finCongr (by norm_num)) := by
  have hdsum := reindexedTensorProd_directSumGL reindexL9 reindexL9
    ![factorA81, factorB81] ![factorC81, factorD81]
  have hvec :
      Fin.addCases (motive := fun _ ↦ Matrix (Fin 3) (Fin 3) ℤ)
        ![factorA81, factorB81] ![factorC81, factorD81] =
        ![factorA81, factorB81, factorC81, factorD81] := by
    ext i
    fin_cases i <;> rfl
  rw [hvec] at hdsum
  ext i j
  simp only [witnessMatrix81, Matrix.submatrix_apply, finCongr_apply]
  have h := congrFun (congrFun hdsum ⟨i.val, by omega⟩) ⟨j.val, by omega⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply] at h
  exact h.symm

/-- `witnessMatrix81` is Euler magic of order `81` with constant
`119549586891519225 = 345759435^2` (`thm:tower`, `tab:tower`). -/
theorem isEulerMagic_witnessMatrix81 :
    IsEulerMagic witnessMatrix81 119549586891519225 ∧
      (119549586891519225 : ℤ) = 345759435 ^ 2 := by
  refine ⟨?_, by norm_num⟩
  have h1 := isEulerMagic_reindexL9 isOrthogonalityFactor_factorA81 isOrthogonalityFactor_factorB81
  have h2 := isEulerMagic_reindexL9 isOrthogonalityFactor_factorC81 isOrthogonalityFactor_factorD81
  have hkron := IsEulerMagic.lexKronecker h1 h2
  have hconst : (11025 * 17161) * (21609 * 29241 : ℤ) = 119549586891519225 := by norm_num
  rw [hconst] at hkron
  simpa [witnessMatrix81] using hkron

/-- `witnessMatrix81` is proper (`6,561` pairwise distinct entry squares, `thm:tower`). -/
theorem isProper_witnessMatrix81 : IsProper witnessMatrix81 := by
  have hdistinct :
      Function.Injective (fun p : Fin 4 → Fin 3 × Fin 3 ↦
        ∏ i : Fin 4, entrySquareArray
          (![factorA81, factorB81, factorC81, factorD81] i) (p i).1 (p i).2) := by
    refine injective_prod_entrySquareArray_of_bucket4PairMod (M := 1)
      ![factorA81, factorB81, factorC81, factorD81]
      ![sqTableA81, sqTableB81, sqTableC81, sqTableD81]
      [sqTableA81.toList, sqTableB81.toList] [sqTableC81.toList, sqTableD81.toList] rfl ?_ ?_
    · intro i x y
      fin_cases i <;> fin_cases x <;> fin_cases y <;> decide
    · intro r
      fin_cases r
      decide +kernel
  have hprop0 :
      IsProper (reindexedTensorProd (directSumGL reindexL9 reindexL9)
        ![factorA81, factorB81, factorC81, factorD81]) :=
    (isProper_reindexedTensorProd_iff _ _).mpr hdistinct
  rw [witnessMatrix81_eq_reindexedTensorProd]
  intro p q hpq
  have hpq' := hprop0 (a₁ := (finCongr (by norm_num) p.1, finCongr (by norm_num) p.2))
    (a₂ := (finCongr (by norm_num) q.1, finCongr (by norm_num) q.2)) hpq
  exact Prod.ext ((finCongr (by norm_num)).injective (congrArg Prod.fst hpq'))
    ((finCongr (by norm_num)).injective (congrArg Prod.snd hpq'))

/-- Existence of a proper Euler magic matrix of order `81` (`thm:tower`). -/
theorem exists_proper_eulerMagic_81 :
    ∃ (M : Matrix (Fin 81) (Fin 81) ℤ) (γ : ℤ), IsEulerMagic M γ ∧ IsProper M :=
  ⟨witnessMatrix81, 119549586891519225, isEulerMagic_witnessMatrix81.1, isProper_witnessMatrix81⟩

end Papers.arxiv_2609_05530
