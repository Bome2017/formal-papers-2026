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

public import Papers.arxiv_2609_05530.Witnesses27_81

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Proper Euler Magic Witnesses of Orders 243 and 729

Formalization of the order-$243$ construction in Section 5 (`thm:tower` and `tab:tower`) and
the order-$729$ construction in Section 7 and Appendix A (`prop:computational` and `app:tuples`)
of S. S. Mehat, *Tensor constructions for Euler magic matrices and proper examples of orders 9,
27, 81 and 243* (`arXiv:2609.05530v1`).

## Main declarations

- `Papers.«arxiv-2609.05530».witnessMatrix243`,
  `Papers.«arxiv-2609.05530».exists_proper_eulerMagic_243`,
  `Papers.«arxiv-2609.05530».theorem_tower_orders_9_27_81_243`: proper Euler magic matrix of
  order $243$ with constant $6\,755\,703\,761\,825\,804\,241\,225 = 82193088285^2$, completing
  Theorem 5.1 (`thm:tower`) and Table 1 (`tab:tower`).
- `Papers.«arxiv-2609.05530».witnessMatrix729`,
  `Papers.«arxiv-2609.05530».exists_proper_eulerMagic_729`: proper Euler magic matrix of order
  $729$ with constant $1\,383\,621\,370\,577\,137\,212\,748\,452\,225$.
-/

public section

namespace Papers.arxiv_2609_05530

open Matrix

/-- Transport `IsProper` across a `finCongr` submatrix reindexing. -/
theorem isProper_submatrix_finCongr {m n : ℕ} (h : n = m) {M : Matrix (Fin m) (Fin m) ℤ}
    (hM : IsProper M) :
    IsProper (M.submatrix (finCongr h) (finCongr h)) := by
  intro p q hpq
  have hpq' := hM (a₁ := (finCongr h p.1, finCongr h p.2))
    (a₂ := (finCongr h q.1, finCongr h q.2)) hpq
  exact Prod.ext ((finCongr h).injective (congrArg Prod.fst hpq'))
    ((finCongr h).injective (congrArg Prod.snd hpq'))

/-- Transport `IsEulerMagic` across a `finCongr` submatrix reindexing without unfolding matrix
dimensions. -/
theorem isEulerMagic_submatrix_finCongr {m n : ℕ} (h : n = m) {M : Matrix (Fin m) (Fin m) ℤ}
    {γ : ℤ} (hM : IsEulerMagic M γ) :
    IsEulerMagic (M.submatrix (finCongr h) (finCongr h)) γ := by
  subst h
  obtain ⟨hγ, horth, hdiag, hanti⟩ := hM
  refine ⟨hγ, ?_, ?_, ?_⟩
  · ext i j
    have hmul := congrFun (congrFun horth i) j
    simpa only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, finCongr_apply, Fin.cast_eq_self] using hmul
  · simpa only [Matrix.submatrix_apply, finCongr_apply, Fin.cast_eq_self] using hdiag
  · simpa only [Matrix.submatrix_apply, finCongr_apply, Fin.cast_eq_self] using hanti

/-! ### Order 243 Witness (`thm:tower`, `tab:tower`, `k = 5`) -/

/-- First order-3 orthogonality factor `A''` for order `243` (`thm:tower`), with constant
`3249 = 57^2`. -/
def factorA243 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 28 | 0, 1 => 47 | 0, 2 => 16
    | 1, 0 => 44 | 1, 1 => -32 | 1, 2 => 17
    | 2, 0 => 23 | 2, 1 => 4 | 2, 2 => -52

/-- Second order-3 orthogonality factor `B''` for order `243` (`thm:tower`), with constant
`9025 = 95^2`. -/
def factorB243 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 75 | 0, 1 => 54 | 0, 2 => 22
    | 1, 0 => 50 | 1, 1 => -78 | 1, 2 => 21
    | 2, 0 => 30 | 2, 1 => -5 | 2, 2 => -90

/-- Third order-3 orthogonality factor `C''` for order `243` (`thm:tower`), with constant
`21609 = 147^2`. -/
def factorC243 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 79 | 0, 1 => 122 | 0, 2 => 22
    | 1, 0 => 118 | 1, 1 => -82 | 1, 2 => 31
    | 2, 0 => 38 | 2, 1 => 1 | 2, 2 => -142

/-- Fourth order-3 orthogonality factor `D''` for order `243` (`thm:tower`), with constant
`53361 = 231^2`. -/
def factorD243 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 163 | 0, 1 => 146 | 0, 2 => 74
    | 1, 0 => 134 | 1, 1 => -179 | 1, 2 => 58
    | 2, 0 => 94 | 2, 1 => 2 | 2, 2 => -211

/-- Fifth order-3 orthogonality factor `E''` for order `243` (`thm:tower`), with constant
`199809 = 447^2`. -/
def factorE243 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -53 | 0, 1 => 382 | 0, 2 => 226
    | 1, 0 => 346 | 1, 1 => -107 | 1, 2 => 262
    | 2, 0 => 278 | 2, 1 => 206 | 2, 2 => -283

theorem isOrthogonalityFactor_factorA243 : IsOrthogonalityFactor factorA243 3249 := by
  rw [isOrthogonalityFactor_iff]
  refine ⟨by norm_num, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem isOrthogonalityFactor_factorB243 : IsOrthogonalityFactor factorB243 9025 := by
  rw [isOrthogonalityFactor_iff]
  refine ⟨by norm_num, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem isOrthogonalityFactor_factorC243 : IsOrthogonalityFactor factorC243 21609 := by
  rw [isOrthogonalityFactor_iff]
  refine ⟨by norm_num, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem isOrthogonalityFactor_factorD243 : IsOrthogonalityFactor factorD243 53361 := by
  rw [isOrthogonalityFactor_iff]
  refine ⟨by norm_num, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem isOrthogonalityFactor_factorE243 : IsOrthogonalityFactor factorE243 199809 := by
  rw [isOrthogonalityFactor_iff]
  refine ⟨by norm_num, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Row-major entry squares of `factorA243`. -/
abbrev sqTableA243 : SqTable9 := (784, 2209, 256, 1936, 1024, 289, 529, 16, 2704)

/-- Row-major entry squares of `factorB243`. -/
abbrev sqTableB243 : SqTable9 := (5625, 2916, 484, 2500, 6084, 441, 900, 25, 8100)

/-- Row-major entry squares of `factorC243`. -/
abbrev sqTableC243 : SqTable9 := (6241, 14884, 484, 13924, 6724, 961, 1444, 1, 20164)

/-- Row-major entry squares of `factorD243`. -/
abbrev sqTableD243 : SqTable9 := (26569, 21316, 5476, 17956, 32041, 3364, 8836, 4, 44521)

/-- The order-`243` witness `M_{L_{27}}(A'', B'', C'') ⊗ M_{L_9}(D'', E'')` from
Theorem 5.1 (`thm:tower`). -/
def witnessMatrix243 : Matrix (Fin 243) (Fin 243) ℤ :=
  (lexKronecker
    (reindexedTensorProd reindexL27 ![factorA243, factorB243, factorC243])
    (reindexedTensorProd reindexL9 ![factorD243, factorE243])).submatrix
    (finCongr (by norm_num)) (finCongr (by norm_num))

/-- `witnessMatrix243` equals the single reindexed tensor product
`M_{L_{27} ⊕ L_9}(A'', B'', C'', D'', E'')` via Lemma 3.12 (`lem:dsum`). -/
theorem witnessMatrix243_eq_reindexedTensorProd :
    witnessMatrix243 =
      (reindexedTensorProd (directSumGL reindexL27 reindexL9)
        ![factorA243, factorB243, factorC243, factorD243, factorE243]).submatrix
        (finCongr (by norm_num)) (finCongr (by norm_num)) := by
  have hdsum := reindexedTensorProd_directSumGL reindexL27 reindexL9
    ![factorA243, factorB243, factorC243] ![factorD243, factorE243]
  have hvec :
      Fin.addCases (motive := fun _ ↦ Matrix (Fin 3) (Fin 3) ℤ)
        ![factorA243, factorB243, factorC243] ![factorD243, factorE243] =
        ![factorA243, factorB243, factorC243, factorD243, factorE243] := by
    ext i
    fin_cases i <;> rfl
  rw [hvec] at hdsum
  ext i j
  simp only [witnessMatrix243, Matrix.submatrix_apply, finCongr_apply]
  have h := congrFun (congrFun hdsum ⟨i.val, by omega⟩) ⟨j.val, by omega⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply] at h
  exact h.symm

/-- `witnessMatrix243` is Euler magic of order `243` with constant
`6755703761825804241225 = 82193088285^2` (`thm:tower`, `tab:tower`). -/
theorem isEulerMagic_witnessMatrix243 :
    IsEulerMagic witnessMatrix243 6755703761825804241225 ∧
      (6755703761825804241225 : ℤ) = 82193088285 ^ 2 := by
  refine ⟨?_, by norm_num⟩
  have h1 := isEulerMagic_reindexL27 isOrthogonalityFactor_factorA243
    isOrthogonalityFactor_factorB243 isOrthogonalityFactor_factorC243
  have h2 := isEulerMagic_reindexL9 isOrthogonalityFactor_factorD243
    isOrthogonalityFactor_factorE243
  have hkron := IsEulerMagic.lexKronecker h1 h2
  have hconst :
      ((3249 * 9025 * 21609) * (53361 * 199809) : ℤ) = 6755703761825804241225 := by
    norm_num
  rw [hconst] at hkron
  simpa [witnessMatrix243] using hkron

private theorem check243_four_mod4_0 :
    (foldPairMod 4 0
      (allTupleProds [sqTableA243.toList, sqTableB243.toList] 1)
      (allTupleProds [sqTableC243.toList, sqTableD243.toList] 1) .empty).isSome = true := by
  decide +kernel

private theorem check243_four_mod4_1 :
    (foldPairMod 4 1
      (allTupleProds [sqTableA243.toList, sqTableB243.toList] 1)
      (allTupleProds [sqTableC243.toList, sqTableD243.toList] 1) .empty).isSome = true := by
  decide +kernel

private theorem check243_four_mod4_2 :
    (foldPairMod 4 2
      (allTupleProds [sqTableA243.toList, sqTableB243.toList] 1)
      (allTupleProds [sqTableC243.toList, sqTableD243.toList] 1) .empty).isSome = true := by
  decide +kernel

private theorem check243_four_mod4_3 :
    (foldPairMod 4 3
      (allTupleProds [sqTableA243.toList, sqTableB243.toList] 1)
      (allTupleProds [sqTableC243.toList, sqTableD243.toList] 1) .empty).isSome = true := by
  decide +kernel

private theorem injective_prod_four_243 :
    Function.Injective (fun p : Fin 4 → Fin 3 × Fin 3 ↦
      ∏ i : Fin 4, entrySquareArray
        (![factorA243, factorB243, factorC243, factorD243] i) (p i).1 (p i).2) := by
  refine injective_prod_entrySquareArray_of_bucket4PairMod (M := 4)
    ![factorA243, factorB243, factorC243, factorD243]
    ![sqTableA243, sqTableB243, sqTableC243, sqTableD243]
    [sqTableA243.toList, sqTableB243.toList]
    [sqTableC243.toList, sqTableD243.toList]
    rfl ?_ ?_
  · intro i x y
    fin_cases i <;> fin_cases x <;> fin_cases y <;> decide
  · intro r
    fin_cases r
    · exact check243_four_mod4_0
    · exact check243_four_mod4_1
    · exact check243_four_mod4_2
    · exact check243_four_mod4_3

private theorem injective_prod_snoc_of_eight_primes_vec {k : ℕ}
    (A : Fin k → Matrix (Fin 3) (Fin 3) ℤ) (B : Matrix (Fin 3) (Fin 3) ℤ)
    (hf : Function.Injective (fun x : Fin k → Fin 3 × Fin 3 ↦
      ∏ i : Fin k, entrySquareArray (A i) (x i).1 (x i).2))
    (hB_pos : ∀ v : Fin 3 × Fin 3, 0 < (entrySquareArray B v.1 v.2).natAbs)
    (p : Fin 8 → ℕ) (u : Fin 8 → Fin 3 × Fin 3)
    (hp_prime : ∀ j : Fin 8, Nat.Prime (p j))
    (hu_inj : Function.Injective u)
    (hdvd_diag : ∀ j : Fin 8, p j ∣ (entrySquareArray B (u j).1 (u j).2).natAbs)
    (hndvd_off : ∀ (j : Fin 8) (v : Fin 3 × Fin 3),
      v ≠ u j → ¬ (p j ∣ (entrySquareArray B v.1 v.2).natAbs))
    (hndvd_prev : ∀ (j : Fin 8) (i : Fin k) (v : Fin 3 × Fin 3),
      ¬ (p j ∣ (entrySquareArray (A i) v.1 v.2).natAbs))
    (C : Fin (k + 1) → Matrix (Fin 3) (Fin 3) ℤ)
    (hC : Fin.snoc (α := fun _ ↦ Matrix (Fin 3) (Fin 3) ℤ) A B = C) :
    Function.Injective (fun q : Fin (k + 1) → Fin 3 × Fin 3 ↦
      ∏ i : Fin (k + 1), entrySquareArray (C i) (q i).1 (q i).2) := by
  subst hC
  exact injective_prod_snoc_of_eight_primes A B hf hB_pos p u hp_prime hu_inj
    hdvd_diag hndvd_off hndvd_prev

private theorem factorE243_pos (v : Fin 3 × Fin 3) :
    0 < (entrySquareArray factorE243 v.1 v.2).natAbs := by
  rcases v with ⟨x, y⟩; fin_cases x <;> fin_cases y <;> decide

private theorem entrySquareArray_four_243_mem (i : Fin 4) (v : Fin 3 × Fin 3) :
    (entrySquareArray (![factorA243, factorB243, factorC243, factorD243] i)
      v.1 v.2).natAbs ∈
      sqTableA243.toList ++ sqTableB243.toList ++ sqTableC243.toList ++ sqTableD243.toList := by
  fin_cases i <;> rcases v with ⟨x, y⟩ <;> fin_cases x <;> fin_cases y <;> decide

private theorem factorE243_eight_primes :
    let p : Fin 8 → ℕ := ![53, 191, 113, 173, 107, 131, 139, 103]
    let u : Fin 8 → Fin 3 × Fin 3 :=
      ![(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)]
    (∀ j : Fin 8, Nat.Prime (p j)) ∧ Function.Injective u ∧
    (∀ j : Fin 8, p j ∣ (entrySquareArray factorE243 (u j).1 (u j).2).natAbs) ∧
    (∀ (j : Fin 8) (v : Fin 3 × Fin 3),
      v ≠ u j → ¬ (p j ∣ (entrySquareArray factorE243 v.1 v.2).natAbs)) ∧
    (∀ (j : Fin 8) (i : Fin 4) (v : Fin 3 × Fin 3),
      ¬ (p j ∣ (entrySquareArray (![factorA243, factorB243, factorC243, factorD243] i)
        v.1 v.2).natAbs)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> simp <;> norm_num
  · intro j₁ j₂ h; fin_cases j₁ <;> fin_cases j₂ <;> simp at h ⊢
  · intro j; fin_cases j <;> decide
  · intro j v hv; fin_cases j <;> rcases v with ⟨x, y⟩ <;>
      fin_cases x <;> fin_cases y <;> simp at hv <;> decide
  · have hndvd_list :
        ∀ (j : Fin 8), ∀ n ∈ sqTableA243.toList ++ sqTableB243.toList ++ sqTableC243.toList ++
            sqTableD243.toList,
          ¬ (![53, 191, 113, 173, 107, 131, 139, 103] j ∣ n) := by
      decide
    exact fun j i v ↦ hndvd_list j _ (entrySquareArray_four_243_mem i v)

/-- `witnessMatrix243` is proper (`59,049` pairwise distinct entry squares, `thm:tower`). -/
theorem isProper_witnessMatrix243 : IsProper witnessMatrix243 := by
  obtain ⟨hp, hu, hd, ho, hprev⟩ := factorE243_eight_primes
  have hdistinct :
      Function.Injective (fun p : Fin 5 → Fin 3 × Fin 3 ↦
        ∏ i : Fin 5, entrySquareArray
          (![factorA243, factorB243, factorC243, factorD243, factorE243] i) (p i).1 (p i).2) :=
    injective_prod_snoc_of_eight_primes_vec
      ![factorA243, factorB243, factorC243, factorD243] factorE243
      injective_prod_four_243 factorE243_pos
      ![53, 191, 113, 173, 107, 131, 139, 103]
      ![(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)]
      hp hu hd ho hprev
      ![factorA243, factorB243, factorC243, factorD243, factorE243]
      (by ext i; fin_cases i <;> rfl)
  rw [witnessMatrix243_eq_reindexedTensorProd]
  exact isProper_submatrix_finCongr (by norm_num)
    ((isProper_reindexedTensorProd_iff _ _).mpr hdistinct)

/-- Existence of a proper Euler magic matrix of order `243` (`thm:tower`). -/
theorem exists_proper_eulerMagic_243 :
    ∃ (M : Matrix (Fin 243) (Fin 243) ℤ) (γ : ℤ), IsEulerMagic M γ ∧ IsProper M :=
  ⟨witnessMatrix243, 6755703761825804241225, isEulerMagic_witnessMatrix243.1,
    isProper_witnessMatrix243⟩

/-- **Theorem 5.1 (`thm:tower`) & Table 1 (`tab:tower`)**: Proper Euler magic matrices exist
in orders `9`, `27`, `81`, and `243` with the square constants `5415^2`, `738045^2`,
`345759435^2`, and `82193088285^2`. -/
theorem theorem_tower_orders_9_27_81_243 :
    (∃ M : Matrix (Fin 9) (Fin 9) ℤ,
      IsEulerMagic M (5415 ^ 2) ∧ IsProper M) ∧
    (∃ M : Matrix (Fin 27) (Fin 27) ℤ,
      IsEulerMagic M (738045 ^ 2) ∧ IsProper M) ∧
    (∃ M : Matrix (Fin 81) (Fin 81) ℤ,
      IsEulerMagic M (345759435 ^ 2) ∧ IsProper M) ∧
    (∃ M : Matrix (Fin 243) (Fin 243) ℤ,
      IsEulerMagic M (82193088285 ^ 2) ∧ IsProper M) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨explicitMatrixM9,
      by simpa [show (5415 : ℤ) ^ 2 = 29322225 by norm_num] using isEulerMagic_explicitMatrixM9,
      isProper_explicitMatrixM9⟩
  · exact ⟨witnessMatrix27,
      by simpa [isEulerMagic_witnessMatrix27.2] using isEulerMagic_witnessMatrix27.1,
      isProper_witnessMatrix27⟩
  · exact ⟨witnessMatrix81,
      by simpa [isEulerMagic_witnessMatrix81.2] using isEulerMagic_witnessMatrix81.1,
      isProper_witnessMatrix81⟩
  · exact ⟨witnessMatrix243,
      by simpa [isEulerMagic_witnessMatrix243.2] using isEulerMagic_witnessMatrix243.1,
      isProper_witnessMatrix243⟩

/-! ### Order 729 Witness (`prop:computational`, `app:tuples`, `k = 6`) -/

/-- Second order-3 orthogonality factor for order `729` (`app:tuples`), with constant `9025`. -/
def factorA729_2 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 50 | 0, 1 => 78 | 0, 2 => 21
    | 1, 0 => 75 | 1, 1 => -54 | 1, 2 => 22
    | 2, 0 => 30 | 2, 1 => 5 | 2, 2 => -90

/-- Fifth order-3 orthogonality factor for order `729` (`app:tuples`), with constant `159201`. -/
def factorA729_5 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 251 | 0, 1 => 262 | 0, 2 => 166
    | 1, 0 => 242 | 1, 1 => -299 | 1, 2 => 106
    | 2, 0 => 194 | 2, 1 => 34 | 2, 2 => -347

/-- Sixth order-3 orthogonality factor for order `729` (`app:tuples`), with constant `257049`. -/
def factorA729_6 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 103 | 0, 1 => 446 | 0, 2 => 218
    | 1, 0 => 302 | 1, 1 => -233 | 1, 2 => 334
    | 2, 0 => 394 | 2, 1 => 62 | 2, 2 => -313

theorem isOrthogonalityFactor_factorA729_2 : IsOrthogonalityFactor factorA729_2 9025 := by
  rw [isOrthogonalityFactor_iff]
  refine ⟨by norm_num, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem isOrthogonalityFactor_factorA729_5 : IsOrthogonalityFactor factorA729_5 159201 := by
  rw [isOrthogonalityFactor_iff]
  refine ⟨by norm_num, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem isOrthogonalityFactor_factorA729_6 : IsOrthogonalityFactor factorA729_6 257049 := by
  rw [isOrthogonalityFactor_iff]
  refine ⟨by norm_num, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Row-major entry squares of `factorA729_2`. -/
abbrev sqTableA729_2 : SqTable9 := (2500, 6084, 441, 5625, 2916, 484, 900, 25, 8100)

/-- Row-major entry squares of `factorA729_5`. -/
abbrev sqTableA729_5 : SqTable9 := (63001, 68644, 27556, 58564, 89401, 11236, 37636, 1156, 120409)

/-- Every entry-square absolute value of the shared first five factors for orders `729` and
`2187` belongs to their concatenated `SqTable9` lists. -/
theorem entrySquareArray_five_729_mem (i : Fin 5) (v : Fin 3 × Fin 3) :
    (entrySquareArray (![factorA243, factorA729_2, factorC243, factorD243, factorA729_5] i)
      v.1 v.2).natAbs ∈
      sqTableA243.toList ++ sqTableA729_2.toList ++ sqTableC243.toList ++
        sqTableD243.toList ++ sqTableA729_5.toList := by
  fin_cases i <;> rcases v with ⟨x, y⟩ <;> fin_cases x <;> fin_cases y <;> decide

/-- The block-diagonal reindexing `L_9 ⊕ L_9 ⊕ L_9 ∈ GL_6(𝔽_3)` (`prop:computational`). -/
def reindex729 : Matrix.GeneralLinearGroup (Fin 6) (ZMod 3) :=
  directSumGL reindexL9 (directSumGL reindexL9 reindexL9)

theorem satisfiesSupportCriterion_reindex729 : satisfiesSupportCriterion reindex729 := by
  rw [reindex729, satisfiesSupportCriterion_directSumGL_iff,
    satisfiesSupportCriterion_directSumGL_iff]
  exact ⟨satisfiesSupportCriterion_reindexL9,
    satisfiesSupportCriterion_reindexL9, satisfiesSupportCriterion_reindexL9⟩

/-- The order-`729` witness `M_{L_9 ⊕ L_9 ⊕ L_9}(A_1, …, A_6)` from Proposition 7.1
(`prop:computational`). -/
def witnessMatrix729 : Matrix (Fin 729) (Fin 729) ℤ :=
  (reindexedTensorProd reindex729
    ![factorA243, factorA729_2, factorC243, factorD243, factorA729_5, factorA729_6]).submatrix
    (finCongr (by norm_num)) (finCongr (by norm_num))

/-- `witnessMatrix729` is Euler magic of order `729` with constant
`1383621370577137212748452225` (`prop:computational`). -/
theorem isEulerMagic_witnessMatrix729 :
    IsEulerMagic witnessMatrix729 1383621370577137212748452225 := by
  have hprod :
      (∏ i : Fin 6, (![3249, 9025, 21609, 53361, 159201, 257049] : Fin 6 → ℤ) i) =
        1383621370577137212748452225 := by
    simp [Fin.prod_univ_six]
  have h := isEulerMagic_reindexedTensorProd reindex729 satisfiesSupportCriterion_reindex729
    ![factorA243, factorA729_2, factorC243, factorD243, factorA729_5, factorA729_6]
    ![3249, 9025, 21609, 53361, 159201, 257049]
    (by intro i
        fin_cases i
        · exact isOrthogonalityFactor_factorA243
        · exact isOrthogonalityFactor_factorA729_2
        · exact isOrthogonalityFactor_factorC243
        · exact isOrthogonalityFactor_factorD243
        · exact isOrthogonalityFactor_factorA729_5
        · exact isOrthogonalityFactor_factorA729_6)
  rw [hprod] at h
  exact isEulerMagic_submatrix_finCongr (by norm_num) h

private theorem check729_four_mod4_0 :
    (foldPairMod 4 0
      (allTupleProds [sqTableA243.toList, sqTableA729_2.toList] 1)
      (allTupleProds [sqTableC243.toList, sqTableD243.toList] 1) .empty).isSome = true := by
  decide +kernel

private theorem check729_four_mod4_1 :
    (foldPairMod 4 1
      (allTupleProds [sqTableA243.toList, sqTableA729_2.toList] 1)
      (allTupleProds [sqTableC243.toList, sqTableD243.toList] 1) .empty).isSome = true := by
  decide +kernel

private theorem check729_four_mod4_2 :
    (foldPairMod 4 2
      (allTupleProds [sqTableA243.toList, sqTableA729_2.toList] 1)
      (allTupleProds [sqTableC243.toList, sqTableD243.toList] 1) .empty).isSome = true := by
  decide +kernel

private theorem check729_four_mod4_3 :
    (foldPairMod 4 3
      (allTupleProds [sqTableA243.toList, sqTableA729_2.toList] 1)
      (allTupleProds [sqTableC243.toList, sqTableD243.toList] 1) .empty).isSome = true := by
  decide +kernel

private theorem injective_prod_four_729 :
    Function.Injective (fun p : Fin 4 → Fin 3 × Fin 3 ↦
      ∏ i : Fin 4, entrySquareArray
        (![factorA243, factorA729_2, factorC243, factorD243] i) (p i).1 (p i).2) := by
  refine injective_prod_entrySquareArray_of_bucket4PairMod (M := 4)
    ![factorA243, factorA729_2, factorC243, factorD243]
    ![sqTableA243, sqTableA729_2, sqTableC243, sqTableD243]
    [sqTableA243.toList, sqTableA729_2.toList]
    [sqTableC243.toList, sqTableD243.toList]
    rfl ?_ ?_
  · intro i x y
    fin_cases i <;> fin_cases x <;> fin_cases y <;> decide
  · intro r
    fin_cases r
    · exact check729_four_mod4_0
    · exact check729_four_mod4_1
    · exact check729_four_mod4_2
    · exact check729_four_mod4_3

private theorem check729_rem_mod4_0 :
    (foldPairMod 4 0
      (allTupleProds [sqTableA243.toList, sqTableA729_2.toList, sqTableC243.toList,
        sqTableD243.toList] 1)
      [58564, 89401, 1156] .empty).isSome = true := by
  decide +kernel

private theorem check729_rem_mod4_1 :
    (foldPairMod 4 1
      (allTupleProds [sqTableA243.toList, sqTableA729_2.toList, sqTableC243.toList,
        sqTableD243.toList] 1)
      [58564, 89401, 1156] .empty).isSome = true := by
  decide +kernel

private theorem check729_rem_mod4_2 :
    (foldPairMod 4 2
      (allTupleProds [sqTableA243.toList, sqTableA729_2.toList, sqTableC243.toList,
        sqTableD243.toList] 1)
      [58564, 89401, 1156] .empty).isSome = true := by
  decide +kernel

private theorem check729_rem_mod4_3 :
    (foldPairMod 4 3
      (allTupleProds [sqTableA243.toList, sqTableA729_2.toList, sqTableC243.toList,
        sqTableD243.toList] 1)
      [58564, 89401, 1156] .empty).isSome = true := by
  decide +kernel

private theorem entrySquareArray_four_729_mem (i : Fin 4) (v : Fin 3 × Fin 3) :
    (entrySquareArray (![factorA243, factorA729_2, factorC243, factorD243] i)
      v.1 v.2).natAbs ∈
      sqTableA243.toList ++ sqTableA729_2.toList ++ sqTableC243.toList ++
        sqTableD243.toList := by
  fin_cases i <;> rcases v with ⟨x, y⟩ <;> fin_cases x <;> fin_cases y <;> decide

/-- Distinctness of the `9^5 = 59,049` entry-square products of the first five factors
`![factorA243, factorA729_2, factorC243, factorD243, factorA729_5]`. -/
theorem injective_prod_five_729 :
    Function.Injective (fun p : Fin 5 → Fin 3 × Fin 3 ↦
      ∏ i : Fin 5, entrySquareArray
        (![factorA243, factorA729_2, factorC243, factorD243, factorA729_5] i)
        (p i).1 (p i).2) := by
  have hsnoc :
      Fin.snoc (α := fun _ ↦ Matrix (Fin 3) (Fin 3) ℤ)
          ![factorA243, factorA729_2, factorC243, factorD243] factorA729_5 =
        ![factorA243, factorA729_2, factorC243, factorD243, factorA729_5] := by
    ext i
    fin_cases i <;> rfl
  rw [← hsnoc]
  refine injective_prod_snoc_of_unique_primes
    ![factorA243, factorA729_2, factorC243, factorD243] factorA729_5
    injective_prod_four_729
    (by intro v; rcases v with ⟨x, y⟩; fin_cases x <;> fin_cases y <;> decide)
    ![251, 131, 83, 53, 97, 347]
    ![(0, 0), (0, 1), (0, 2), (1, 2), (2, 0), (2, 2)]
    ![(1, 0), (1, 1), (2, 1)]
    (by intro j; fin_cases j <;> simp <;> norm_num)
    (by intro v; rcases v with ⟨x, y⟩; fin_cases x <;> fin_cases y <;> decide)
    (by intro j; fin_cases j <;> decide)
    (by intro j v hv; fin_cases j <;> rcases v with ⟨x, y⟩ <;>
          fin_cases x <;> fin_cases y <;> simp at hv <;> decide)
    (by have hndvd_list :
          ∀ (j : Fin 6), ∀ n ∈ sqTableA243.toList ++ sqTableA729_2.toList ++
              sqTableC243.toList ++ sqTableD243.toList,
            ¬ (![251, 131, 83, 53, 97, 347] j ∣ n) := by
          decide
        exact fun j i v ↦ hndvd_list j _ (entrySquareArray_four_729_mem i v))
    ?_
  refine injective_prod_cells_of_bucket4PairMod (M := 4)
    ![factorA243, factorA729_2, factorC243, factorD243]
    ![sqTableA243, sqTableA729_2, sqTableC243, sqTableD243]
    factorA729_5 ![(1, 0), (1, 1), (2, 1)]
    [sqTableA243.toList, sqTableA729_2.toList, sqTableC243.toList, sqTableD243.toList]
    [58564, 89401, 1156]
    rfl ?_ (by simp only [List.ofFn_succ, List.ofFn_zero, entrySquareArray_apply]; decide) ?_
  · intro i x y
    fin_cases i <;> fin_cases x <;> fin_cases y <;> decide
  · intro r
    fin_cases r
    · exact check729_rem_mod4_0
    · exact check729_rem_mod4_1
    · exact check729_rem_mod4_2
    · exact check729_rem_mod4_3

/-- `witnessMatrix729` is proper (`531,441` pairwise distinct entry squares,
`prop:computational`). -/
theorem isProper_witnessMatrix729 : IsProper witnessMatrix729 := by
  have hndvd_list :
      ∀ (j : Fin 8), ∀ n ∈ sqTableA243.toList ++ sqTableA729_2.toList ++ sqTableC243.toList ++
          sqTableD243.toList ++ sqTableA729_5.toList,
        ¬ (![103, 223, 109, 151, 233, 167, 197, 313] j ∣ n) := by
    decide
  have hdistinct :
      Function.Injective (fun p : Fin 6 → Fin 3 × Fin 3 ↦
        ∏ i : Fin 6, entrySquareArray
          (![factorA243, factorA729_2, factorC243, factorD243, factorA729_5, factorA729_6] i)
          (p i).1 (p i).2) := by
    refine injective_prod_snoc_of_eight_primes_vec
      ![factorA243, factorA729_2, factorC243, factorD243, factorA729_5] factorA729_6
      injective_prod_five_729
      (by intro v; rcases v with ⟨x, y⟩; fin_cases x <;> fin_cases y <;> decide)
      ![103, 223, 109, 151, 233, 167, 197, 313]
      ![(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 2)]
      (by intro j; fin_cases j <;> simp <;> norm_num)
      (by intro j₁ j₂ h; fin_cases j₁ <;> fin_cases j₂ <;> simp at h ⊢)
      (by intro j; fin_cases j <;> decide)
      (by intro j v hv; fin_cases j <;> rcases v with ⟨x, y⟩ <;>
            fin_cases x <;> fin_cases y <;> simp at hv <;> decide)
      (fun j i v ↦ hndvd_list j _ (entrySquareArray_five_729_mem i v))
      ![factorA243, factorA729_2, factorC243, factorD243, factorA729_5, factorA729_6]
      (by ext i; fin_cases i <;> rfl)
  exact isProper_submatrix_finCongr (by norm_num)
    ((isProper_reindexedTensorProd_iff _ _).mpr hdistinct)

/-- Existence of a proper Euler magic matrix of order `729` (`prop:computational`). -/
theorem exists_proper_eulerMagic_729 :
    ∃ (M : Matrix (Fin 729) (Fin 729) ℤ) (γ : ℤ), IsEulerMagic M γ ∧ IsProper M :=
  ⟨witnessMatrix729, 1383621370577137212748452225, isEulerMagic_witnessMatrix729,
    isProper_witnessMatrix729⟩

end Papers.arxiv_2609_05530
