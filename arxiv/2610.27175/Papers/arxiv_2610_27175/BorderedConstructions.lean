module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronan Egan, Ilias S. Kotsireas, Stephen
   London, Pádraig Ó Catháin, "Recent progress in the construction of Hadamard matrices",
   arXiv:2610.27175 (v1), https://arxiv.org/abs/2610.27175. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Papers.arxiv_2610_27175.ComplementarySequences
public import Papers.arxiv_2610_27175.GroupDevelopedAndGS

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2610_27175.PaleyConstruction

/-!
# Bordered Hadamard Constructions: Two-Circulant, Bordered Goethals–Seidel, and Coset-Bordered

Formalization of the bordered Hadamard constructions from Sections 2.1 and 3 of
`surveyV1_Oct2026.tex` (`arXiv:2610.27175v1`), proved under
standard Lean axioms:

1. **Fletcher–Gysin–Seberry bordered two-circulant construction**: `fgsBorderedMatrix`,
`isHadamard_fgsBorderedMatrix`,
   `fgs_gram_rowSum_sq_and_odd`, `IsLegendrePair`, `legendreSeq`, and
   `isLegendrePair_legendreSeq_self`.
2. **Bordered Goethals–Seidel construction**: `borderedGSArray`,
`isHadamard_borderedGSArray_circulant`,
   `isHadamard_borderedGSArray_groupDev`, and `borderedGS_gram_rowSum_sq`.
3. **Coset-bordered Goethals–Seidel construction**: `cosetIncidenceMatrix`, `blockCosetIncidence`,
   `cosetBorderedGram_iff_paf`, `cosetBorderedGSArray`, and `isHadamard_cosetBorderedGSArray`.

## Main declarations

- `fgsBorderedMatrix`, `isHadamard_fgsBorderedMatrix_groupDev`, `isHadamard_fgsBorderedMatrix`,
  `fgs_gram_rowSum_sq_and_odd`, `IsLegendrePair`, `IsLegendrePair.isHadamard_fgsBorderedMatrix`,
  `legendreSeq`, `seqPaf_legendreSeq`, `isLegendrePair_legendreSeq_self`.
- `borderedGSArray`, `isHadamard_borderedGSArray_groupDev`, `isHadamard_borderedGSArray_circulant`,
  `borderedGS_gram_rowSum_sq`.
- `cosetIncidenceMatrix`, `cosetIncidenceMatrix_mul_transpose_apply`,
  `cosetIncidenceMatrix_transpose_mul_self`, `cosetIncidenceMatrix_mul_allOnes_mul_transpose`,
  `blockCosetIncidence`, `blockCosetIncidence_transpose_mul_self`, `cosetBorderedGram_iff_paf`,
  `cosetBorderedGSArray`, `isHadamard_cosetBorderedGSArray`.

## Source correspondence

`surveyV1_Oct2026.tex` (`arXiv:2610.27175v1`):
- `\label{thm:fgs}` and `\label{eq:lp-gram}` (lines 239–270): `fgsBorderedMatrix`,
  `isHadamard_fgsBorderedMatrix`, `fgs_gram_rowSum_sq_and_odd`, `IsLegendrePair`, `legendreSeq`.
- `\label{thm:bordered-gs}` and `\label{eq:paf-minus-four}` (lines 274–304): `borderedGSArray`,
  `isHadamard_borderedGSArray_circulant`, `isHadamard_borderedGSArray_groupDev`,
  `borderedGS_gram_rowSum_sq`.
- `\label{thm:coset-bordered}` and `\label{eq:twelve-paf}` (lines 326–337, 427–454):
  `cosetIncidenceMatrix`, `blockCosetIncidence`, `cosetBorderedGram_iff_paf`,
  `cosetBorderedGSArray`, `isHadamard_cosetBorderedGSArray`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_27175

open scoped Matrix

private lemma neg_sign_of_sign {x : ℤ} (h : x = 1 ∨ x = -1) : -x = 1 ∨ -x = -1 := by
  rcases h with rfl | rfl <;> decide

private lemma isHadamard_of_sign_mul_transpose {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix m m ℤ} (hpm : ∀ i j, H i j = 1 ∨ H i j = -1)
    (hmul : H * Hᵀ = (Fintype.card m : ℤ) • (1 : Matrix m m ℤ)) : H.IsHadamard := by
  have hmem : ∀ i j, H i j ∈ unitary ℤ :=
    fun i j ↦ Unitary.mem_iff_eq_one_or_eq_neg_one.mpr (hpm i j)
  have hmul' : H * Hᴴ = (Fintype.card m : ℤ) • (1 : Matrix m m ℤ) := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hmul
  rcases Nat.eq_zero_or_pos (Fintype.card m) with hc | hc
  · exact ⟨hmem, hmul', by ext i; exact (Fintype.card_eq_zero_iff.mp hc).elim i⟩
  · exact Matrix.IsHadamard.of_mul_conjTranspose hmem hmul'
      (IsRegular.of_ne_zero (by exact_mod_cast hc.ne'))

private lemma circulant_colSum_eq_rowSum {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℤ}
    (hc : IsCirculant M) {s : ℤ} (hrow : ∀ i, ∑ j, M i j = s) (k : Fin n) :
    ∑ j : Fin n, M j k = s := by
  rcases hc with ⟨v, rfl⟩
  have h0 := hrow 0
  simp only [Matrix.circulant_apply, zero_sub] at h0 ⊢
  calc ∑ j : Fin n, v (j - k)
      = ∑ x : Fin n, v x :=
          Fintype.sum_equiv (Equiv.subRight k) (fun j ↦ v (j - k)) v (fun _ ↦ rfl)
    _ = ∑ j : Fin n, v (-j) :=
          (Fintype.sum_equiv (Equiv.neg (Fin n)) (fun j ↦ v (-j)) v (fun _ ↦ rfl)).symm
    _ = s := h0

private lemma goethalsSeidelArray_entry {n : Type*} [Fintype n] (A B C D R : Matrix n n ℤ)
    (r c : Fin 4) (x y : n) :
    goethalsSeidelArray A B C D R (r, x) (c, y) =
      match r.1, c.1 with
      | 0, 0 => A x y | 0, 1 => (B * R) x y
      | 0, 2 => (C * R) x y | 0, 3 => (D * R) x y
      | 1, 0 => (-(B * R)) x y | 1, 1 => A x y
      | 1, 2 => (Dᵀ * R) x y | 1, 3 => (-(Cᵀ * R)) x y
      | 2, 0 => (-(C * R)) x y | 2, 1 => (-(Dᵀ * R)) x y
      | 2, 2 => A x y | 2, 3 => (Bᵀ * R) x y
      | _, 0 => (-(D * R)) x y | _, 1 => (Cᵀ * R) x y
      | _, 2 => (-(Bᵀ * R)) x y | _, _ => A x y := by
  fin_cases r <;> fin_cases c <;> rfl

/-! ### 1. Fletcher–Gysin–Seberry Bordered Two-Circulant Construction -/

section FletcherGysinSeberry

/-- Top-left `2 × 2` border block of the Fletcher–Gysin–Seberry matrix. -/
def fgsTopLeft : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun r c ↦ if r = 1 ∧ c = 1 then 1 else -1

/-- Top-right `2 × 2|n|` border block of the Fletcher–Gysin–Seberry matrix. -/
def fgsTopRight (n : Type*) : Matrix (Fin 2) (Fin 2 × n) ℤ :=
  Matrix.of fun r ⟨c, _⟩ ↦ if r = 1 ∧ c = 1 then -1 else 1

/-- Core `2|n| × 2|n|` block `[[A, B], [Bᵀ, -Aᵀ]]` of the Fletcher–Gysin–Seberry matrix. -/
def fgsCore {n : Type*} (A B : Matrix n n ℤ) : Matrix (Fin 2 × n) (Fin 2 × n) ℤ :=
  Matrix.of fun ⟨r, i⟩ ⟨c, j⟩ ↦
    match r, c with
    | 0, 0 => A i j
    | 0, 1 => B i j
    | 1, 0 => Bᵀ i j
    | 1, 1 => -Aᵀ i j

/-- The bordered two-block matrix of order `2|n| + 2` in the Fletcher–Gysin–Seberry
construction. -/
def fgsBorderedMatrix {n : Type*} (A B : Matrix n n ℤ) :
    Matrix (Fin 2 ⊕ (Fin 2 × n)) (Fin 2 ⊕ (Fin 2 × n)) ℤ :=
  Matrix.fromBlocks fgsTopLeft (fgsTopRight n) (fgsTopRight n)ᵀ (fgsCore A B)

private lemma fgsTopLeft_mul_transpose :
    fgsTopLeft * fgsTopLeftᵀ = (2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext r c; fin_cases r <;> fin_cases c <;> decide

private lemma fgsTopRight_mul_transpose (n : Type*) [Fintype n] :
    fgsTopRight n * (fgsTopRight n)ᵀ =
      (2 * Fintype.card n : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.transpose_apply, fgsTopRight, Matrix.of_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  fin_cases r <;> fin_cases c <;> simp [Finset.sum_const] <;> ring

private lemma fgsTopLeft_mul_topRight (n : Type*) :
    fgsTopLeft * fgsTopRight n =
      Matrix.of fun r ⟨c, _⟩ ↦
        match r, c with
        | 0, 0 => -2
        | 0, 1 => 0
        | 1, 0 => 0
        | 1, 1 => -2 := by
  ext r ⟨c, _⟩
  simp only [Matrix.mul_apply, Fin.sum_univ_two, fgsTopLeft, fgsTopRight, Matrix.of_apply]
  fin_cases r <;> fin_cases c <;> simp

private lemma fgsTopRight_mul_core_transpose {n : Type*} [Fintype n] {A B : Matrix n n ℤ}
    (hrowA : ∀ i, ∑ j, A i j = 1) (hcolA : ∀ j, ∑ i, A i j = 1)
    (hrowB : ∀ i, ∑ j, B i j = 1) (hcolB : ∀ j, ∑ i, B i j = 1) :
    fgsTopRight n * (fgsCore A B)ᵀ =
      Matrix.of fun r ⟨c, _⟩ ↦
        match r, c with
        | 0, 0 => 2
        | 0, 1 => 0
        | 1, 0 => 0
        | 1, 1 => 2 := by
  ext r ⟨c, j⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    fgsTopRight, fgsCore, Matrix.of_apply]
  fin_cases r <;> fin_cases c <;> simp [hrowA j, hcolA j, hrowB j, hcolB j]

private lemma fgsBottomLeft_mul_topRight (n : Type*) :
    (fgsTopRight n)ᵀ * fgsTopRight n =
      Matrix.of fun ⟨r, _⟩ ⟨c, _⟩ ↦ if r = c then (2 : ℤ) else 0 := by
  ext ⟨r, _⟩ ⟨c, _⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, fgsTopRight,
    Matrix.of_apply]
  fin_cases r <;> fin_cases c <;> simp

private lemma fgsCore_mul_transpose {n : Type*} [Fintype n] {A B : Matrix n n ℤ}
    (hAB : A * B = B * A) (hAAt : Aᵀ * A = A * Aᵀ) (hBBt : Bᵀ * B = B * Bᵀ) :
    fgsCore A B * (fgsCore A B)ᵀ =
      Matrix.of fun ⟨r, i⟩ ⟨c, j⟩ ↦
        if r = c then (A * Aᵀ + B * Bᵀ) i j else 0 := by
  ext ⟨r, i⟩ ⟨c, j⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    fgsCore, Matrix.of_apply]
  fin_cases r <;> fin_cases c
  · simp [Matrix.mul_apply, Matrix.transpose_apply]
  · have h := congrFun (congrFun hAB i) j
    simp only [Matrix.mul_apply] at h
    simp only [mul_neg, Finset.sum_neg_distrib, Fin.mk.injEq, zero_ne_one, ↓reduceIte]
    rw [h, add_neg_cancel]
  · have h := congrFun (congrFun hAB j) i
    simp only [Matrix.mul_apply] at h
    have h1 : ∑ x, B x i * A j x = ∑ x, A j x * B x i :=
      Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    have h2 : ∑ x, A x i * B j x = ∑ x, B j x * A x i :=
      Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    simp only [neg_mul, Finset.sum_neg_distrib, Fin.mk.injEq, one_ne_zero, ↓reduceIte]
    rw [h1, h2, h, add_neg_cancel]
  · have h1 := congrFun (congrFun hAAt i) j
    have h2 := congrFun (congrFun hBBt i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at h1 h2
    simp only [neg_mul_neg, ↓reduceIte, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [h1, h2, add_comm]

/-- **Fletcher–Gysin–Seberry bordered construction** over a finite abelian group `G`:
if `A` and `B` are group-developed `{±1}`-matrices over `G` with row sums `1` and
`A * Aᵀ + B * Bᵀ = (2|G| + 2) I - 2 J`, then `fgsBorderedMatrix A B` is a Hadamard matrix
of order `2|G| + 2`. -/
theorem isHadamard_fgsBorderedMatrix_groupDev {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] {A B : Matrix G G ℤ}
    (hgA : IsGroupDev A) (hgB : IsGroupDev B)
    (hA : ∀ x y, A x y = 1 ∨ A x y = -1) (hB : ∀ x y, B x y = 1 ∨ B x y = -1)
    (hgram : A * Aᵀ + B * Bᵀ =
      (2 * Fintype.card G + 2 : ℤ) • (1 : Matrix G G ℤ) -
        (2 : ℤ) • Matrix.of fun _ _ ↦ (1 : ℤ))
    (hrowA : ∀ x : G, ∑ y : G, A x y = 1) (hrowB : ∀ x : G, ∑ y : G, B x y = 1) :
    (fgsBorderedMatrix A B).IsHadamard := by
  rcases hgA with ⟨fA, rfl⟩; rcases hgB with ⟨fB, rfl⟩
  have hcol : ∀ (f : G → ℤ), (∀ x, ∑ y, groupDevMatrix f x y = 1) →
      ∀ y, ∑ x, groupDevMatrix f x y = 1 := fun f hf y ↦ by
    have h0 := hf 0
    simp only [groupDevMatrix_apply, sub_zero] at h0
    simpa [groupDevMatrix_apply] using
      (Fintype.sum_equiv (Equiv.subLeft y) (fun x ↦ f (y - x)) f (fun _ ↦ rfl)).trans h0
  have hAB : groupDevMatrix fA * groupDevMatrix fB = groupDevMatrix fB * groupDevMatrix fA :=
    groupDevMatrix_mul_comm fA fB
  have hAAt : (groupDevMatrix fA)ᵀ * groupDevMatrix fA =
      groupDevMatrix fA * (groupDevMatrix fA)ᵀ := by
    rw [transpose_groupDevMatrix, groupDevMatrix_mul_comm]
  have hBBt : (groupDevMatrix fB)ᵀ * groupDevMatrix fB =
      groupDevMatrix fB * (groupDevMatrix fB)ᵀ := by
    rw [transpose_groupDevMatrix, groupDevMatrix_mul_comm]
  refine isHadamard_of_sign_mul_transpose ?_ ?_
  · rintro (r | ⟨r, i⟩) (c | ⟨c, j⟩)
    · simp only [fgsBorderedMatrix, Matrix.fromBlocks_apply₁₁, fgsTopLeft, Matrix.of_apply]
      split_ifs <;> simp
    · simp only [fgsBorderedMatrix, Matrix.fromBlocks_apply₁₂, fgsTopRight, Matrix.of_apply]
      split_ifs <;> simp
    · simp only [fgsBorderedMatrix, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply,
        fgsTopRight, Matrix.of_apply]
      split_ifs <;> simp
    · simp only [fgsBorderedMatrix, Matrix.fromBlocks_apply₂₂, fgsCore, Matrix.of_apply]
      fin_cases r <;> fin_cases c <;> dsimp
      · exact hA i j
      · exact hB i j
      · exact hB j i
      · rcases hA j i with h | h
        · right; simp only [groupDevMatrix_apply] at h; rw [h]
        · left; simp only [groupDevMatrix_apply] at h; rw [h]; norm_num
  · rw [fgsBorderedMatrix, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    have h11 : fgsTopLeft * fgsTopLeftᵀ + fgsTopRight G * (fgsTopRight G)ᵀ =
        (2 * Fintype.card G + 2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
      rw [fgsTopLeft_mul_transpose, fgsTopRight_mul_transpose, ← add_smul]
      congr 1; ring
    have h12 : fgsTopLeft * (fgsTopRight G)ᵀᵀ +
        fgsTopRight G * (fgsCore (groupDevMatrix fA) (groupDevMatrix fB))ᵀ = 0 := by
      rw [Matrix.transpose_transpose, fgsTopLeft_mul_topRight,
        fgsTopRight_mul_core_transpose hrowA (hcol fA hrowA) hrowB (hcol fB hrowB)]
      ext r ⟨c, j⟩; fin_cases r <;> fin_cases c <;> simp
    have h21 : (fgsTopRight G)ᵀ * fgsTopLeftᵀ +
        fgsCore (groupDevMatrix fA) (groupDevMatrix fB) * (fgsTopRight G)ᵀ = 0 := by
      have ht := congrArg Matrix.transpose h12
      simpa [Matrix.transpose_add, Matrix.transpose_mul] using ht
    have h22 : (fgsTopRight G)ᵀ * (fgsTopRight G) +
        fgsCore (groupDevMatrix fA) (groupDevMatrix fB) *
          (fgsCore (groupDevMatrix fA) (groupDevMatrix fB))ᵀ =
        (2 * Fintype.card G + 2 : ℤ) • (1 : Matrix (Fin 2 × G) (Fin 2 × G) ℤ) := by
      rw [fgsBottomLeft_mul_topRight, fgsCore_mul_transpose hAB hAAt hBBt, hgram]
      ext ⟨r, i⟩ ⟨c, j⟩
      by_cases hrc : r = c
      · subst hrc
        simp only [Matrix.add_apply, Matrix.of_apply, ↓reduceIte, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Prod.mk.injEq, true_and]
        ring
      · simp [hrc]
    have h0₁ : (0 : Matrix (Fin 2) (Fin 2 × G) ℤ) =
        (2 * Fintype.card G + 2 : ℤ) • 0 := (smul_zero _).symm
    have h0₂ : (0 : Matrix (Fin 2 × G) (Fin 2) ℤ) =
        (2 * Fintype.card G + 2 : ℤ) • 0 := (smul_zero _).symm
    rw [Matrix.transpose_transpose] at h12
    rw [Matrix.transpose_transpose, h11, h12, h21, h22, h0₁, h0₂,
      ← Matrix.fromBlocks_one, ← Matrix.fromBlocks_smul]
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]
    congr 1; push_cast; ring

/-- **Fletcher–Gysin–Seberry theorem**: two circulant `{±1}`-matrices
`A, B` of order `ℓ` with row sums `1` satisfying `A * Aᵀ + B * Bᵀ = (2ℓ + 2)I - 2J` yield a
Hadamard matrix of order `2ℓ + 2`. -/
theorem isHadamard_fgsBorderedMatrix {ℓ : ℕ} {A B : Matrix (Fin ℓ) (Fin ℓ) ℤ}
    (hcA : IsCirculant A) (hcB : IsCirculant B)
    (hA : ∀ i j, A i j = 1 ∨ A i j = -1) (hB : ∀ i j, B i j = 1 ∨ B i j = -1)
    (hgram : A * Aᵀ + B * Bᵀ =
      (2 * ℓ + 2 : ℤ) • (1 : Matrix (Fin ℓ) (Fin ℓ) ℤ) -
        (2 : ℤ) • Matrix.of fun _ _ ↦ (1 : ℤ))
    (hrowA : ∀ i : Fin ℓ, ∑ j : Fin ℓ, A i j = 1)
    (hrowB : ∀ i : Fin ℓ, ∑ j : Fin ℓ, B i j = 1) :
    (fgsBorderedMatrix A B).IsHadamard := by
  cases ℓ with
  | zero =>
    refine isHadamard_of_sign_mul_transpose ?_ ?_
    · rintro (r | ⟨r, i⟩) (c | ⟨c, j⟩)
      · simp only [fgsBorderedMatrix, Matrix.fromBlocks_apply₁₁, fgsTopLeft, Matrix.of_apply]
        split_ifs <;> simp
      · exact j.elim0
      · exact i.elim0
      · exact i.elim0
    · ext p q
      rcases p with r | ⟨r, i⟩
      · rcases q with c | ⟨c, j⟩
        · simp only [fgsBorderedMatrix, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
            Matrix.fromBlocks_apply₁₁, fgsTopLeft_mul_transpose, fgsTopRight_mul_transpose,
            Fintype.card_fin, Nat.cast_zero, mul_zero, add_zero, Matrix.smul_apply,
            Matrix.one_apply, Fintype.card_sum, Fintype.card_prod]
          fin_cases r <;> fin_cases c <;> decide
        · exact j.elim0
      · exact i.elim0
  | succ m =>
    exact isHadamard_fgsBorderedMatrix_groupDev hcA.isGroupDev hcB.isGroupDev hA hB
      (by simpa [Fintype.card_fin] using hgram) hrowA hrowB

/-- Row-sum and parity consequence of Eq. `\label{eq:lp-gram}`: if circulant `{±1}`-matrices
`A, B` of positive order `ℓ` have constant row sums `sA, sB` and
`A * Aᵀ + B * Bᵀ = (2ℓ + 2)I - 2J`, then `sA ^ 2 + sB ^ 2 = 2`, so `sA, sB ∈ {1, -1}` and `ℓ` is
odd. -/
theorem fgs_gram_rowSum_sq_and_odd {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {A B : Matrix (Fin ℓ) (Fin ℓ) ℤ}
    (hcA : IsCirculant A) (hcB : IsCirculant B)
    (hA : ∀ i j, A i j = 1 ∨ A i j = -1)
    (hgram : A * Aᵀ + B * Bᵀ =
      (2 * ℓ + 2 : ℤ) • (1 : Matrix (Fin ℓ) (Fin ℓ) ℤ) -
        (2 : ℤ) • Matrix.of fun _ _ ↦ (1 : ℤ))
    {sA sB : ℤ} (hrowA : ∀ i, ∑ j, A i j = sA) (hrowB : ∀ i, ∑ j, B i j = sB) :
    sA ^ 2 + sB ^ 2 = 2 ∧ (sA = 1 ∨ sA = -1) ∧ (sB = 1 ∨ sB = -1) ∧ ℓ % 2 = 1 := by
  rcases ℓ with _ | m
  · omega
  · let J : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := Matrix.of fun _ _ ↦ 1
    have hgram' : A * Aᵀ + B * Bᵀ =
        (2 * (m + 1 : ℕ) + 2 : ℤ) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) -
          (2 : ℤ) • J := hgram
    have hsum : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (A * Aᵀ + B * Bᵀ) i j =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          ((2 * (m + 1 : ℕ) + 2 : ℤ) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) -
            (2 : ℤ) • J) i j :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ congrFun (congrFun hgram' i) j
    have hterm : ∀ (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) (s : ℤ),
        IsCirculant M → (∀ i, ∑ j, M i j = s) →
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (M * Mᵀ) i j = (m + 1 : ℤ) * s ^ 2 := by
      intro M s hc hs
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      have hswap : ∀ i : Fin (m + 1), ∑ j : Fin (m + 1), ∑ k : Fin (m + 1), M i k * M j k =
          ∑ k : Fin (m + 1), M i k * ∑ j : Fin (m + 1), M j k := fun i ↦ by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [Finset.mul_sum]
      have hrow_i : ∀ i : Fin (m + 1), ∑ j : Fin (m + 1), ∑ k : Fin (m + 1), M i k * M j k =
          s ^ 2 := fun i ↦ by
        rw [hswap i]
        have hinner : ∑ k : Fin (m + 1), M i k * ∑ j : Fin (m + 1), M j k =
            ∑ k : Fin (m + 1), M i k * s :=
          Finset.sum_congr rfl fun k _ ↦ by
            congr 1; exact circulant_colSum_eq_rowSum hc hs k
        rw [hinner, ← Finset.sum_mul, hs i, sq]
      rw [Finset.sum_congr rfl fun i _ ↦ hrow_i i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      push_cast; rfl
    simp only [Matrix.add_apply, Finset.sum_add_distrib] at hsum
    rw [hterm A sA hcA hrowA, hterm B sB hcB hrowB] at hsum
    simp only [J, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
    have hsq : sA ^ 2 + sB ^ 2 = 2 := by
      have hmul : ((m + 1 : ℕ) : ℤ) * (sA ^ 2 + sB ^ 2) = ((m + 1 : ℕ) : ℤ) * 2 := by
        push_cast at hsum ⊢; linarith
      exact mul_left_cancel₀ (by positivity) hmul
    have hsA1 : sA = 1 ∨ sA = -1 := by
      have : sA ^ 2 ≤ 2 := by nlinarith [sq_nonneg sB]
      have : -1 ≤ sA ∧ sA ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      have hcases : sA = -1 ∨ sA = 0 ∨ sA = 1 := by omega
      rcases hcases with rfl | rfl | rfl
      · exact Or.inr rfl
      · exfalso
        have hB2 : sB ^ 2 = 2 := by linarith
        have : -1 ≤ sB ∧ sB ≤ 1 := ⟨by nlinarith, by nlinarith⟩
        have hBcases : sB = -1 ∨ sB = 0 ∨ sB = 1 := by omega
        rcases hBcases with rfl | rfl | rfl <;> norm_num at hB2
      · exact Or.inl rfl
    have hsB1 : sB = 1 ∨ sB = -1 := by
      have hsBsq : sB ^ 2 = 1 := by rcases hsA1 with rfl | rfl <;> linarith
      exact sq_eq_one_iff.mp hsBsq
    have hpar : (∑ j : Fin (m + 1), A 0 j) % 2 = ((m + 1 : ℕ) : ℤ) % 2 := by
      have hmod : ∀ j : Fin (m + 1), A 0 j % 2 = 1 := fun j ↦ by
        rcases hA 0 j with h | h <;> simp [h]
      rw [Finset.sum_int_mod]
      simp [hmod]
    rw [hrowA 0] at hpar
    have hodd : (m + 1) % 2 = 1 := by
      rcases hsA1 with rfl | rfl <;> omega
    exact ⟨hsq, hsA1, hsB1, hodd⟩

/-- A **Legendre pair** of length `ℓ`: two `{±1}`-sequences whose periodic autocorrelations
sum to `-2` at every nonzero shift `s`. -/
def IsLegendrePair (ℓ : ℕ) (a b : Fin ℓ → ℤ) : Prop :=
  (∀ i, a i = 1 ∨ a i = -1) ∧ (∀ i, b i = 1 ∨ b i = -1) ∧
    ∀ s : Fin ℓ, 1 ≤ s.1 → seqPaf ℓ a s + seqPaf ℓ b s = -2

/-- A Legendre pair `(a, b)` normalized to sum `1` yields a Hadamard matrix of order `2ℓ + 2`
via `fgsBorderedMatrix`. -/
theorem IsLegendrePair.isHadamard_fgsBorderedMatrix {ℓ : ℕ} {a b : Fin ℓ → ℤ}
    (hlp : IsLegendrePair ℓ a b) (ha1 : ∑ i : Fin ℓ, a i = 1) (hb1 : ∑ i : Fin ℓ, b i = 1) :
    (fgsBorderedMatrix (Matrix.circulant a) (Matrix.circulant b)).IsHadamard := by
  rcases hlp with ⟨ha, hb, hpaf⟩
  rcases ℓ with _ | m
  · simp at ha1
  · refine Papers.arxiv_2610_27175.isHadamard_fgsBorderedMatrix
      ⟨a, rfl⟩ ⟨b, rfl⟩ (fun i j ↦ ha (i - j)) (fun i j ↦ hb (i - j)) ?_ ?_ ?_
    · ext i j
      simp only [Matrix.add_apply, circulant_mul_transpose_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        have ha2 : ∑ k : Fin (m + 1), a k * a k = (m + 1 : ℕ) := by
          have h1 : ∀ k : Fin (m + 1), a k * a k = 1 := fun k ↦ by
            rcases ha k with h | h <;> simp [h]
          simp [h1]
        have hb2 : ∑ k : Fin (m + 1), b k * b k = (m + 1 : ℕ) := by
          have h1 : ∀ k : Fin (m + 1), b k * b k = 1 := fun k ↦ by
            rcases hb k with h | h <;> simp [h]
          simp [h1]
        simp only [sub_self, ite_true, mul_one, seqPaf_zero, star_trivial, ha2, hb2]
        ring
      · simp only [hij, ite_false, mul_zero]
        have hs : 1 ≤ (j - i).val :=
          Nat.pos_of_ne_zero fun h0 ↦ hij (sub_eq_zero.mp (Fin.ext h0)).symm
        simpa [sub_eq_add_neg] using hpaf (j - i) hs
    · intro i
      simpa [Matrix.circulant_apply] using
        (Fintype.sum_equiv (Equiv.subLeft i) (fun j ↦ a (i - j)) a (fun _ ↦ rfl)).trans ha1
    · intro i
      simpa [Matrix.circulant_apply] using
        (Fintype.sum_equiv (Equiv.subLeft i) (fun j ↦ b (i - j)) b (fun _ ↦ rfl)).trans hb1

/-- The **Legendre sequence** of a prime `p`: `1` at `0` and the Legendre symbol `(x / p)` for
`x ≠ 0`. -/
def legendreSeq (p : ℕ) [Fact (Nat.Prime p)] : Fin p → ℤ :=
  fun x ↦ if (x.val : ZMod p) = 0 then 1 else quadraticChar (ZMod p) (x.val : ZMod p)

/-- Every entry of `legendreSeq p` is `1` or `-1`. -/
theorem legendreSeq_mem_pm_one (p : ℕ) [Fact (Nat.Prime p)] (x : Fin p) :
    legendreSeq p x = 1 ∨ legendreSeq p x = -1 := by
  simp only [legendreSeq]
  split_ifs with hx
  · exact Or.inl rfl
  · exact quadraticChar_dichotomy hx

private lemma zmod_finEquiv_eq_val (p : ℕ) [NeZero p] (x : Fin p) :
    (ZMod.finEquiv p) x = (x.val : ZMod p) := by
  cases p with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    rcases x with ⟨k, hk⟩
    induction k with
    | zero => simp
    | succ n ih =>
      have h1 : (⟨n + 1, hk⟩ : Fin (m + 1)) =
          (⟨n, Nat.lt_of_succ_lt hk⟩ : Fin (m + 1)) + 1 := by
        ext; simp [Fin.val_add, Nat.mod_eq_of_lt hk]
      have hval : (n : ZMod (m + 1)) + 1 =
          (((⟨n, Nat.lt_of_succ_lt hk⟩ : Fin (m + 1)) + 1).val : ZMod (m + 1)) := by
        simp [Fin.val_add, Nat.mod_eq_of_lt hk]
      rw [h1, map_add, map_one, ih (Nat.lt_of_succ_lt hk)]
      exact hval

/-- The entries of `legendreSeq p` sum to `1` for any odd prime `p`. -/
theorem sum_legendreSeq (p : ℕ) [Fact (Nat.Prime p)] (hp : p ≠ 2) :
    ∑ x : Fin p, legendreSeq p x = 1 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by simpa [ZMod.ringChar_zmod_n] using hp
  have hsum0 : ∑ z : ZMod p, quadraticChar (ZMod p) z = 0 := by
    have h0 := congrFun (congrFun (jacobsthalMatrix_mul_allOnes hchar) (0 : ZMod p)) (0 : ZMod p)
    simpa [Matrix.mul_apply] using h0
  have hreindex : ∑ x : Fin p, legendreSeq p x =
      ∑ z : ZMod p, (if z = 0 then (1 : ℤ) else quadraticChar (ZMod p) z) := by
    refine Fintype.sum_equiv (ZMod.finEquiv p).toEquiv _ _ fun x ↦ ?_
    simp only [legendreSeq, RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, zmod_finEquiv_eq_val]
  rw [hreindex, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
  simp only [↓reduceIte]
  have herase : ∑ z ∈ Finset.univ.erase (0 : ZMod p),
      (if z = 0 then (1 : ℤ) else quadraticChar (ZMod p) z) =
      ∑ z ∈ Finset.univ.erase (0 : ZMod p), quadraticChar (ZMod p) z :=
    Finset.sum_congr rfl fun z hz ↦ by simp [Finset.ne_of_mem_erase hz]
  have hsum0' : ∑ z ∈ Finset.univ.erase (0 : ZMod p), quadraticChar (ZMod p) z = 0 := by
    have h := hsum0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), quadraticChar_zero,
      zero_add] at h
    exact h
  rw [herase, hsum0', add_zero]

/-- For a prime `p ≡ 3 (mod 4)`, the periodic autocorrelation of `legendreSeq p` equals `-1` at
every nonzero shift. -/
theorem seqPaf_legendreSeq (p : ℕ) [Fact (Nat.Prime p)] (hp : p % 4 = 3)
    {s : Fin p} (hs : 1 ≤ s.1) : seqPaf p (legendreSeq p) s = -1 := by
  have hp2 : p ≠ 2 := by omega
  have hchar : ringChar (ZMod p) ≠ 2 := by simpa [ZMod.ringChar_zmod_n] using hp2
  have hneg1 : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff, not_not]
    simpa [ZMod.card] using hp
  have hs0 : (s.val : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ s.val := (ZMod.natCast_eq_zero_iff s.val p).mp h0
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hreindex : seqPaf p (legendreSeq p) s =
      ∑ z : ZMod p, (if z = 0 then (1 : ℤ) else quadraticChar (ZMod p) z) *
        (if z + (s.val : ZMod p) = 0 then 1
         else quadraticChar (ZMod p) (z + (s.val : ZMod p))) := by
    rw [seqPaf_def]
    refine Fintype.sum_equiv (ZMod.finEquiv p).toEquiv _ _ fun x ↦ ?_
    have hcast : (((x + s).val : ℕ) : ZMod p) = (x.val : ZMod p) + (s.val : ZMod p) := by
      rw [← zmod_finEquiv_eq_val, map_add, zmod_finEquiv_eq_val, zmod_finEquiv_eq_val]
    simp only [star_trivial, legendreSeq, hcast, RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
      zmod_finEquiv_eq_val]
  rw [hreindex]
  have h0_ne_ms : (0 : ZMod p) ≠ -(s.val : ZMod p) := by
    intro h; exact hs0 (neg_eq_zero.mp h.symm)
  have hmem_ms : -(s.val : ZMod p) ∈ Finset.univ.erase (0 : ZMod p) :=
    Finset.mem_erase.mpr ⟨h0_ne_ms.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
    ← Finset.add_sum_erase (Finset.univ.erase 0) _ hmem_ms]
  simp only [↓reduceIte, zero_add, hs0, one_mul, h0_ne_ms.symm]
  have hrest :
      ∑ x ∈ (Finset.univ.erase (0 : ZMod p)).erase (-(s.val : ZMod p)),
        (if x = 0 then (1 : ℤ) else quadraticChar (ZMod p) x) *
          (if x + (s.val : ZMod p) = 0 then 1
            else quadraticChar (ZMod p) (x + (s.val : ZMod p))) =
      ∑ x ∈ (Finset.univ.erase (0 : ZMod p)).erase (-(s.val : ZMod p)),
        quadraticChar (ZMod p) x * quadraticChar (ZMod p) (x + (s.val : ZMod p)) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx1 : x ≠ -(s.val : ZMod p) := (Finset.mem_erase.mp hx).1
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    have hxs : x + (s.val : ZMod p) ≠ 0 := fun h ↦ hx1 (eq_neg_of_add_eq_zero_left h)
    simp [hx0, hxs]
  have hfull := sum_quadraticChar_mul_shift hchar hs0
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
    ← Finset.add_sum_erase (Finset.univ.erase 0) _ hmem_ms] at hfull
  simp only [quadraticChar_zero, zero_mul, zero_add, neg_add_cancel, mul_zero] at hfull
  simp only [neg_add_cancel, ↓reduceIte, mul_one]
  rw [hrest, hfull,
    show -(s.val : ZMod p) = (-1 : ZMod p) * (s.val : ZMod p) by ring, map_mul, hneg1]
  ring

/-- For a prime `p ≡ 3 (mod 4)`, two copies of `legendreSeq p` form a normalized Legendre pair
of length `p`. -/
theorem isLegendrePair_legendreSeq_self (p : ℕ) [Fact (Nat.Prime p)] (hp : p % 4 = 3) :
    IsLegendrePair p (legendreSeq p) (legendreSeq p) :=
  ⟨legendreSeq_mem_pm_one p, legendreSeq_mem_pm_one p, fun s hs ↦ by
    rw [seqPaf_legendreSeq p hp hs]; norm_num⟩

/-- Concrete witness at `p = 3`: `fgsBorderedMatrix` on `legendreSeq 3` yields a Hadamard
matrix of order `8`. -/
theorem isHadamard_fgsBorderedMatrix_legendreSeq_three :
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    (fgsBorderedMatrix (Matrix.circulant (legendreSeq 3))
      (Matrix.circulant (legendreSeq 3))).IsHadamard := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact (isLegendrePair_legendreSeq_self 3 (by decide)).isHadamard_fgsBorderedMatrix
    (sum_legendreSeq 3 (by decide)) (sum_legendreSeq 3 (by decide))

end FletcherGysinSeberry

/-! ### 2. Bordered Goethals–Seidel Construction -/

section BorderedGS

/-- Top-left `4 × 4` border block of the bordered Goethals–Seidel array. -/
def bgsTopLeft : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun r c ↦ if r = c then 1 else -1

/-- Top-right `4 × 4|n|` border block of the bordered Goethals–Seidel array. -/
def bgsTopRight (n : Type*) : Matrix (Fin 4) (Fin 4 × n) ℤ :=
  Matrix.of fun r ⟨c, _⟩ ↦
    match r, c with
    | 0, _ => 1
    | 1, 0 | 1, 2 => 1
    | 1, 1 | 1, 3 => -1
    | 2, 0 | 2, 3 => 1
    | 2, 1 | 2, 2 => -1
    | 3, 0 | 3, 1 => 1
    | 3, 2 | 3, 3 => -1

/-- Bottom-left `4|n| × 4` border block of the bordered Goethals–Seidel array. -/
def bgsBottomLeft (n : Type*) : Matrix (Fin 4 × n) (Fin 4) ℤ :=
  Matrix.of fun ⟨r, _⟩ c ↦
    match r, c with
    | 0, _ => 1
    | 1, 1 | 1, 2 => 1
    | 1, 0 | 1, 3 => -1
    | 2, 2 | 2, 3 => 1
    | 2, 0 | 2, 1 => -1
    | 3, 1 | 3, 3 => 1
    | 3, 0 | 3, 2 => -1

/-- The bordered Goethals–Seidel array of order `4|n| + 4`. -/
def borderedGSArray {n : Type*} [Fintype n] (A B C D R : Matrix n n ℤ) :
    Matrix (Fin 4 ⊕ (Fin 4 × n)) (Fin 4 ⊕ (Fin 4 × n)) ℤ :=
  Matrix.fromBlocks bgsTopLeft (bgsTopRight n) (bgsBottomLeft n) (goethalsSeidelArray A B C D R)

private lemma bgsTopLeft_mul_transpose :
    bgsTopLeft * bgsTopLeftᵀ = (4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  ext r c; fin_cases r <;> fin_cases c <;> decide

private lemma bgsTopRight_mul_transpose (n : Type*) [Fintype n] :
    bgsTopRight n * (bgsTopRight n)ᵀ =
      (4 * Fintype.card n : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.transpose_apply, bgsTopRight, Matrix.of_apply,
    Fintype.sum_prod_type, Fin.sum_univ_four, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  fin_cases r <;> fin_cases c <;> simp [Finset.sum_const] <;> ring

private lemma bgsTopLeft_mul_bottomLeft_transpose (n : Type*) :
    bgsTopLeft * (bgsBottomLeft n)ᵀ =
      Matrix.of fun r ⟨c, _⟩ ↦
        match r, c with
        | 0, _ => -2
        | 1, 0 | 1, 2 => -2
        | 1, 1 | 1, 3 => 2
        | 2, 0 | 2, 3 => -2
        | 2, 1 | 2, 2 => 2
        | 3, 0 | 3, 1 => -2
        | 3, 2 | 3, 3 => 2 := by
  ext r ⟨c, _⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, bgsTopLeft,
    bgsBottomLeft, Matrix.of_apply]
  fin_cases r <;> fin_cases c <;> simp

private lemma bgsTopRight_mul_gs_transpose {n : Type*} [Fintype n] {A B C D R : Matrix n n ℤ}
    (hrowA : ∀ j, ∑ i, A j i = 2)
    (hBR : ∀ j, ∑ i, (B * R) j i = 0) (hCR : ∀ j, ∑ i, (C * R) j i = 0)
    (hDR : ∀ j, ∑ i, (D * R) j i = 0) (hBtR : ∀ j, ∑ i, (Bᵀ * R) j i = 0)
    (hCtR : ∀ j, ∑ i, (Cᵀ * R) j i = 0) (hDtR : ∀ j, ∑ i, (Dᵀ * R) j i = 0) :
    bgsTopRight n * (goethalsSeidelArray A B C D R)ᵀ =
      Matrix.of fun r ⟨c, _⟩ ↦
        match r, c with
        | 0, _ => 2
        | 1, 0 | 1, 2 => 2
        | 1, 1 | 1, 3 => -2
        | 2, 0 | 2, 3 => 2
        | 2, 1 | 2, 2 => -2
        | 3, 0 | 3, 1 => 2
        | 3, 2 | 3, 3 => -2 := by
  ext r ⟨c, j⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_four,
    bgsTopRight, goethalsSeidelArray_def, block4x4_apply, Matrix.of_apply]
  fin_cases r <;> fin_cases c <;>
    simp [hrowA j, hBR j, hCR j, hDR j, hBtR j, hCtR j, hDtR j, Finset.sum_neg_distrib]

private lemma bgsBottomLeft_mul_transpose (n : Type*) :
    bgsBottomLeft n * (bgsBottomLeft n)ᵀ =
      Matrix.of fun ⟨r, _⟩ ⟨c, _⟩ ↦ if r = c then (4 : ℤ) else 0 := by
  ext ⟨r, _⟩ ⟨c, _⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, bgsBottomLeft,
    Matrix.of_apply]
  fin_cases r <;> fin_cases c <;> simp

/-- **Bordered Goethals–Seidel construction** over a finite abelian group `G`:
if `A, B, C, D` are group-developed `{±1}`-matrices over `G` with
`A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ = (4|G| + 4)I - 4J`, row sum of `A` equal to `2`, and row
sums of `B, C, D` equal to `0`, then `borderedGSArray A B C D (negPermMatrix G)` is a Hadamard
matrix of order `4|G| + 4`. -/
theorem isHadamard_borderedGSArray_groupDev {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] {A B C D : Matrix G G ℤ}
    (hgA : IsGroupDev A) (hgB : IsGroupDev B) (hgC : IsGroupDev C) (hgD : IsGroupDev D)
    (hA : ∀ x y, A x y = 1 ∨ A x y = -1) (hB : ∀ x y, B x y = 1 ∨ B x y = -1)
    (hC : ∀ x y, C x y = 1 ∨ C x y = -1) (hD : ∀ x y, D x y = 1 ∨ D x y = -1)
    (hgram : A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ =
      (4 * Fintype.card G + 4 : ℤ) • (1 : Matrix G G ℤ) -
        (4 : ℤ) • Matrix.of fun _ _ ↦ 1)
    (hrowA : ∀ x : G, ∑ y : G, A x y = 2) (hrowB : ∀ x : G, ∑ y : G, B x y = 0)
    (hrowC : ∀ x : G, ∑ y : G, C x y = 0) (hrowD : ∀ x : G, ∑ y : G, D x y = 0) :
    (borderedGSArray A B C D (negPermMatrix G)).IsHadamard := by
  rcases hgA with ⟨fA, rfl⟩; rcases hgB with ⟨fB, rfl⟩
  rcases hgC with ⟨fC, rfl⟩; rcases hgD with ⟨fD, rfl⟩
  have hcol : ∀ (f : G → ℤ) (s : ℤ), (∀ x, ∑ y, groupDevMatrix f x y = s) →
      ∀ y, ∑ x, groupDevMatrix f x y = s := fun f s hf y ↦ by
    have h0 := hf 0; simp only [groupDevMatrix_apply, sub_zero] at h0
    simpa [groupDevMatrix_apply] using
      (Fintype.sum_equiv (Equiv.subLeft y) (fun x ↦ f (y - x)) f (fun _ ↦ rfl)).trans h0
  have hrowZero : ∀ (f : G → ℤ), (∀ x, ∑ y, groupDevMatrix f x y = 0) →
      (∀ x, ∑ y, (groupDevMatrix f * negPermMatrix G) x y = 0) ∧
      (∀ x, ∑ y, ((groupDevMatrix f)ᵀ * negPermMatrix G) x y = 0) := fun f hf ↦ by
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · simp only [mul_negPermMatrix_apply]
      simpa using
        (Fintype.sum_equiv (Equiv.neg G) (fun y ↦ groupDevMatrix f x (-y))
          (fun y ↦ groupDevMatrix f x y) (fun _ ↦ rfl)).trans (hf x)
    · simp only [mul_negPermMatrix_apply, Matrix.transpose_apply]
      simpa using
        (Fintype.sum_equiv (Equiv.neg G) (fun y ↦ groupDevMatrix f (-y) x)
          (fun y ↦ groupDevMatrix f y x) (fun _ ↦ rfl)).trans (hcol f 0 hf x)
  have hcomm : ∀ X ∈ [groupDevMatrix fA, groupDevMatrix fB, groupDevMatrix fC,
      groupDevMatrix fD, (groupDevMatrix fA)ᵀ, (groupDevMatrix fB)ᵀ,
      (groupDevMatrix fC)ᵀ, (groupDevMatrix fD)ᵀ],
      ∀ Y ∈ [groupDevMatrix fA, groupDevMatrix fB, groupDevMatrix fC,
      groupDevMatrix fD, (groupDevMatrix fA)ᵀ, (groupDevMatrix fB)ᵀ,
      (groupDevMatrix fC)ᵀ, (groupDevMatrix fD)ᵀ], X * Y = Y * X := by
    intro X hX Y hY
    have hform : ∀ Z ∈ [groupDevMatrix fA, groupDevMatrix fB, groupDevMatrix fC,
        groupDevMatrix fD, (groupDevMatrix fA)ᵀ, (groupDevMatrix fB)ᵀ,
        (groupDevMatrix fC)ᵀ, (groupDevMatrix fD)ᵀ], ∃ g : G → ℤ, Z = groupDevMatrix g := by
      intro Z hZ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hZ
      rcases hZ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨fA, rfl⟩
      · exact ⟨fB, rfl⟩
      · exact ⟨fC, rfl⟩
      · exact ⟨fD, rfl⟩
      · exact ⟨fun x ↦ fA (-x), transpose_groupDevMatrix fA⟩
      · exact ⟨fun x ↦ fB (-x), transpose_groupDevMatrix fB⟩
      · exact ⟨fun x ↦ fC (-x), transpose_groupDevMatrix fC⟩
      · exact ⟨fun x ↦ fD (-x), transpose_groupDevMatrix fD⟩
    obtain ⟨g₁, rfl⟩ := hform X hX; obtain ⟨g₂, rfl⟩ := hform Y hY
    exact groupDevMatrix_mul_comm g₁ g₂
  have hgs := goethalsSeidelArray_mul_transpose (isReversalInvol_negPermMatrix G)
    (negPermMatrix_mul_transpose_mul_negPermMatrix fA)
    (negPermMatrix_mul_transpose_mul_negPermMatrix fB)
    (negPermMatrix_mul_transpose_mul_negPermMatrix fC)
    (negPermMatrix_mul_transpose_mul_negPermMatrix fD) hcomm
  refine isHadamard_of_sign_mul_transpose ?_ ?_
  · rintro (r | ⟨r, x⟩) (c | ⟨c, y⟩)
    · simp only [borderedGSArray, Matrix.fromBlocks_apply₁₁, bgsTopLeft, Matrix.of_apply]
      split_ifs <;> simp
    · simp only [borderedGSArray, Matrix.fromBlocks_apply₁₂, bgsTopRight, Matrix.of_apply]
      fin_cases r <;> fin_cases c <;> simp
    · simp only [borderedGSArray, Matrix.fromBlocks_apply₂₁, bgsBottomLeft, Matrix.of_apply]
      fin_cases r <;> fin_cases c <;> simp
    · simp only [borderedGSArray, Matrix.fromBlocks_apply₂₂]
      rw [goethalsSeidelArray_entry]
      fin_cases r <;> fin_cases c <;> dsimp
      all_goals
        simp only [Matrix.transpose_apply, mul_negPermMatrix_apply]
        first
        | exact hA x y
        | exact hB x (-y) | exact hC x (-y) | exact hD x (-y)
        | exact neg_sign_of_sign (hB x (-y))
        | exact neg_sign_of_sign (hC x (-y))
        | exact neg_sign_of_sign (hD x (-y))
        | exact hB (-y) x | exact hC (-y) x | exact hD (-y) x
        | exact neg_sign_of_sign (hB (-y) x)
        | exact neg_sign_of_sign (hC (-y) x)
        | exact neg_sign_of_sign (hD (-y) x)
  · rw [borderedGSArray, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    have h11 : bgsTopLeft * bgsTopLeftᵀ + bgsTopRight G * (bgsTopRight G)ᵀ =
        (4 * Fintype.card G + 4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
      rw [bgsTopLeft_mul_transpose, bgsTopRight_mul_transpose, ← add_smul]
      congr 1; ring
    have h12 : bgsTopLeft * (bgsBottomLeft G)ᵀ +
        bgsTopRight G *
          (goethalsSeidelArray (groupDevMatrix fA) (groupDevMatrix fB)
            (groupDevMatrix fC) (groupDevMatrix fD) (negPermMatrix G))ᵀ = 0 := by
      rw [bgsTopLeft_mul_bottomLeft_transpose,
        bgsTopRight_mul_gs_transpose hrowA
          (hrowZero fB hrowB).1 (hrowZero fC hrowC).1 (hrowZero fD hrowD).1
          (hrowZero fB hrowB).2 (hrowZero fC hrowC).2 (hrowZero fD hrowD).2]
      ext r ⟨c, y⟩; fin_cases r <;> fin_cases c <;> simp only [Matrix.add_apply, Matrix.of_apply,
        Matrix.zero_apply] <;> norm_num
    have h21 : bgsBottomLeft G * bgsTopLeftᵀ +
        goethalsSeidelArray (groupDevMatrix fA) (groupDevMatrix fB)
          (groupDevMatrix fC) (groupDevMatrix fD) (negPermMatrix G) * (bgsTopRight G)ᵀ = 0 := by
      have ht := congrArg Matrix.transpose h12
      simpa [Matrix.transpose_add, Matrix.transpose_mul] using ht
    have h22 : bgsBottomLeft G * (bgsBottomLeft G)ᵀ +
        goethalsSeidelArray (groupDevMatrix fA) (groupDevMatrix fB)
          (groupDevMatrix fC) (groupDevMatrix fD) (negPermMatrix G) *
          (goethalsSeidelArray (groupDevMatrix fA) (groupDevMatrix fB)
            (groupDevMatrix fC) (groupDevMatrix fD) (negPermMatrix G))ᵀ =
        (4 * Fintype.card G + 4 : ℤ) • (1 : Matrix (Fin 4 × G) (Fin 4 × G) ℤ) := by
      rw [bgsBottomLeft_mul_transpose, hgs, hgram]
      ext ⟨r, x⟩ ⟨c, y⟩
      by_cases hrc : r = c
      · subst hrc
        simp only [Matrix.add_apply, Matrix.of_apply, block4x4_apply, ↓reduceIte,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          Prod.mk.injEq, true_and]
        ring
      · simp [hrc, block4x4_apply]
    have h0₁ : (0 : Matrix (Fin 4) (Fin 4 × G) ℤ) =
        (4 * Fintype.card G + 4 : ℤ) • 0 := (smul_zero _).symm
    have h0₂ : (0 : Matrix (Fin 4 × G) (Fin 4) ℤ) =
        (4 * Fintype.card G + 4 : ℤ) • 0 := (smul_zero _).symm
    rw [h11, h12, h21, h22, h0₁, h0₂, ← Matrix.fromBlocks_one, ← Matrix.fromBlocks_smul]
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]
    congr 1; push_cast; ring

/-- **Bordered Goethals–Seidel theorem**: four circulant
`{±1}`-matrices `A, B, C, D` of order `m` satisfying `AAᵀ + BBᵀ + CCᵀ + DDᵀ = (4m + 4)I - 4J`
with `A` of row sum `2` and `B, C, D` of row sum `0` yield a Hadamard matrix of order `4m + 4`. -/
theorem isHadamard_borderedGSArray_circulant {m : ℕ} [NeZero m]
    {A B C D : Matrix (Fin m) (Fin m) ℤ}
    (hcA : IsCirculant A) (hcB : IsCirculant B) (hcC : IsCirculant C) (hcD : IsCirculant D)
    (hA : ∀ i j, A i j = 1 ∨ A i j = -1) (hB : ∀ i j, B i j = 1 ∨ B i j = -1)
    (hC : ∀ i j, C i j = 1 ∨ C i j = -1) (hD : ∀ i j, D i j = 1 ∨ D i j = -1)
    (hgram : A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ =
      (4 * m + 4 : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ) -
        (4 : ℤ) • Matrix.of fun _ _ ↦ (1 : ℤ))
    (hrowA : ∀ i : Fin m, ∑ j : Fin m, A i j = 2)
    (hrowB : ∀ i : Fin m, ∑ j : Fin m, B i j = 0)
    (hrowC : ∀ i : Fin m, ∑ j : Fin m, C i j = 0)
    (hrowD : ∀ i : Fin m, ∑ j : Fin m, D i j = 0) :
    (borderedGSArray A B C D (negPermMatrix (Fin m))).IsHadamard :=
  isHadamard_borderedGSArray_groupDev
    hcA.isGroupDev hcB.isGroupDev hcC.isGroupDev hcD.isGroupDev hA hB hC hD
    (by simpa [Fintype.card_fin] using hgram) hrowA hrowB hrowC hrowD

/-- Multiplying Eq. `\label{eq:paf-minus-four}` by `J` forces `sA^2 + sB^2 + sC^2 + sD^2 = 4`,
and for even `m` forces `m` to be positive and each row sum to be even. -/
theorem borderedGS_gram_rowSum_sq {m : ℕ} (hm : 1 ≤ m) {A B C D : Matrix (Fin m) (Fin m) ℤ}
    (hcA : IsCirculant A) (hcB : IsCirculant B) (hcC : IsCirculant C) (hcD : IsCirculant D)
    (hA : ∀ i j, A i j = 1 ∨ A i j = -1)
    (hgram : A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ =
      (4 * m + 4 : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ) -
        (4 : ℤ) • Matrix.of fun _ _ ↦ (1 : ℤ))
    {sA sB sC sD : ℤ}
    (hrowA : ∀ i, ∑ j, A i j = sA) (hrowB : ∀ i, ∑ j, B i j = sB)
    (hrowC : ∀ i, ∑ j, C i j = sC) (hrowD : ∀ i, ∑ j, D i j = sD) :
    sA ^ 2 + sB ^ 2 + sC ^ 2 + sD ^ 2 = 4 ∧ (m % 2 = 0 → sA % 2 = 0) := by
  have : NeZero m := ⟨by omega⟩
  let J : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun _ _ ↦ 1
  have hgram' : A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ =
      (4 * m + 4 : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ) - (4 : ℤ) • J := hgram
  have hsum : ∑ i : Fin m, ∑ j : Fin m, (A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ) i j =
      ∑ i : Fin m, ∑ j : Fin m,
        ((4 * m + 4 : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ) - (4 : ℤ) • J) i j :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ congrFun (congrFun hgram' i) j
  have hterm : ∀ (M : Matrix (Fin m) (Fin m) ℤ) (s : ℤ),
      IsCirculant M → (∀ i, ∑ j, M i j = s) →
      ∑ i : Fin m, ∑ j : Fin m, (M * Mᵀ) i j = (m : ℤ) * s ^ 2 := by
    intro M s hc hs
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have hswap : ∀ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, M i k * M j k =
        ∑ k : Fin m, M i k * ∑ j : Fin m, M j k := fun i ↦ by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [Finset.mul_sum]
    have hrow_i : ∀ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, M i k * M j k = s ^ 2 := fun i ↦ by
      rw [hswap i]
      have hinner : ∑ k : Fin m, M i k * ∑ j : Fin m, M j k = ∑ k : Fin m, M i k * s :=
        Finset.sum_congr rfl fun k _ ↦ by
          congr 1; exact circulant_colSum_eq_rowSum hc hs k
      rw [hinner, ← Finset.sum_mul, hs i, sq]
    rw [Finset.sum_congr rfl fun i _ ↦ hrow_i i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  simp only [Matrix.add_apply, Finset.sum_add_distrib] at hsum
  rw [hterm A sA hcA hrowA, hterm B sB hcB hrowB,
    hterm C sC hcC hrowC, hterm D sD hcD hrowD] at hsum
  simp only [J, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
  have hsq : sA ^ 2 + sB ^ 2 + sC ^ 2 + sD ^ 2 = 4 := by
    have hmul : (m : ℤ) * (sA ^ 2 + sB ^ 2 + sC ^ 2 + sD ^ 2) = (m : ℤ) * 4 := by linarith
    exact mul_left_cancel₀ (by positivity) hmul
  refine ⟨hsq, fun heven ↦ ?_⟩
  have hpar : (∑ j : Fin m, A (0 : Fin m) j) % 2 = (m : ℤ) % 2 := by
    have hmod : ∀ j : Fin m, A (0 : Fin m) j % 2 = 1 := fun j ↦ by
      rcases hA (0 : Fin m) j with h | h <;> simp [h]
    rw [Finset.sum_int_mod]
    simp [hmod]
  rw [hrowA (0 : Fin m)] at hpar
  omega

/-- Concrete witness at `m = 2`: `borderedGSArray` produces a Hadamard matrix of order `12`. -/
theorem isHadamard_borderedGSArray_orderTwelve :
    (borderedGSArray (Matrix.circulant ![1, 1]) (Matrix.circulant ![1, -1])
      (Matrix.circulant ![1, -1]) (Matrix.circulant ![1, -1])
      (negPermMatrix (Fin 2))).IsHadamard := by
  refine isHadamard_borderedGSArray_circulant
    ⟨![1, 1], rfl⟩ ⟨![1, -1], rfl⟩ ⟨![1, -1], rfl⟩ ⟨![1, -1], rfl⟩
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    first
    | (intro i j; fin_cases i <;> fin_cases j <;> decide)
    | (ext i j; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.circulant_apply,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul,
        Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> decide)
    | (intro i; fin_cases i <;> decide)

end BorderedGS

/-! ### 3. Coset-Bordered Goethals–Seidel Construction -/

section CosetBorderedGS

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The `|G| × |G ⧸ S|` incidence matrix `Π_S` of elements and cosets of an additive subgroup
`S ≤ G`. -/
def cosetIncidenceMatrix (S : AddSubgroup G) [DecidablePred (· ∈ S)] : Matrix G (G ⧸ S) ℤ :=
  Matrix.of fun x c ↦ if (x : G ⧸ S) = c then 1 else 0

/-- `(Π_S * Π_Sᵀ) x y` equals `1` if `x` and `y` lie in the same coset of `S` (`x - y ∈ S`), and
`0` otherwise. -/
theorem cosetIncidenceMatrix_mul_transpose_apply (S : AddSubgroup G) [DecidablePred (· ∈ S)]
    (x y : G) :
    (cosetIncidenceMatrix S * (cosetIncidenceMatrix S)ᵀ) x y =
      if x - y ∈ S then 1 else 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, cosetIncidenceMatrix, Matrix.of_apply,
    mul_ite, mul_one, mul_zero]
  have hsum : ∑ c : G ⧸ S, (if (y : G ⧸ S) = c then (if (x : G ⧸ S) = c then (1 : ℤ) else 0)
      else 0) = if (x : G ⧸ S) = (y : G ⧸ S) then 1 else 0 := by
    rw [Finset.sum_eq_single (y : G ⧸ S)]
    · simp
    · intro c _ hcy; simp [Ne.symm hcy]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmem : (x : G ⧸ S) = (y : G ⧸ S) ↔ x - y ∈ S := by
    rw [QuotientAddGroup.eq, ← S.neg_mem_iff]
    simp [sub_eq_add_neg, add_comm]
  rw [hsum]
  simp [hmem]

/-- `Π_Sᵀ * Π_S = |S| • I_{G ⧸ S}`. -/
theorem cosetIncidenceMatrix_transpose_mul_self (S : AddSubgroup G) [DecidablePred (· ∈ S)] :
    (cosetIncidenceMatrix S)ᵀ * cosetIncidenceMatrix S =
      (Fintype.card S : ℤ) • (1 : Matrix (G ⧸ S) (G ⧸ S) ℤ) := by
  ext c₁ c₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, cosetIncidenceMatrix, Matrix.of_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hc : c₁ = c₂
  · subst hc
    simp only [↓reduceIte]
    have hcard : (Finset.univ.filter fun x : G ↦ (x : G ⧸ S) = c₁).card = Fintype.card S := by
      obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective c₁
      refine Finset.card_bij
        (fun x hx ↦ (⟨x - x₀, by
          rw [Finset.mem_filter] at hx
          simpa [sub_eq_add_neg, add_comm] using S.neg_mem (QuotientAddGroup.eq.mp hx.2)⟩ : S))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun x₁ _ x₂ _ h ↦ sub_left_inj.mp (Subtype.ext_iff.mp h))
        (fun ⟨s, hs⟩ _ ↦ ⟨x₀ + s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [QuotientAddGroup.eq, neg_add, add_right_comm, neg_add_cancel, zero_add]
          exact S.neg_mem hs⟩, Subtype.ext (add_sub_cancel_left x₀ s)⟩)
    have hsum_eq : ∑ j : G, (if (j : G ⧸ S) = c₁ then
        (if (j : G ⧸ S) = c₁ then (1 : ℤ) else 0) else 0) =
        ∑ j : G, (if (j : G ⧸ S) = c₁ then (1 : ℤ) else 0) :=
      Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> rfl
    rw [hsum_eq, Finset.sum_boole]
    exact Nat.cast_inj.mpr hcard
  · simp only [hc, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    split_ifs with h1 h2
    · exact absurd (h2.symm.trans h1) hc
    · rfl
    · rfl

/-- `Π_S * J_{G ⧸ S} * Π_Sᵀ = J_G`. -/
theorem cosetIncidenceMatrix_mul_allOnes_mul_transpose (S : AddSubgroup G)
    [DecidablePred (· ∈ S)] :
    cosetIncidenceMatrix S * (Matrix.of fun _ _ ↦ (1 : ℤ)) * (cosetIncidenceMatrix S)ᵀ =
      Matrix.of fun _ _ ↦ (1 : ℤ) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.transpose_apply, cosetIncidenceMatrix, Matrix.of_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- The block coset incidence matrix `Π = I_4 ⊗ Π_S` of size `(Fin 4 × G) × (Fin 4 × (G ⧸ S))`. -/
def blockCosetIncidence (S : AddSubgroup G) [DecidablePred (· ∈ S)] :
    Matrix (Fin 4 × G) (Fin 4 × (G ⧸ S)) ℤ :=
  Matrix.of fun ⟨r, x⟩ ⟨c, q⟩ ↦ if r = c then cosetIncidenceMatrix S x q else 0

/-- `Πᵀ * Π = |S| • I_{4k}`. -/
theorem blockCosetIncidence_transpose_mul_self (S : AddSubgroup G) [DecidablePred (· ∈ S)] :
    (blockCosetIncidence S)ᵀ * blockCosetIncidence S =
      (Fintype.card S : ℤ) • (1 : Matrix (Fin 4 × (G ⧸ S)) (Fin 4 × (G ⧸ S)) ℤ) := by
  ext ⟨r, c₁⟩ ⟨c, c₂⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, blockCosetIncidence, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hS := cosetIncidenceMatrix_transpose_mul_self S
  by_cases hrc : r = c
  · subst hrc
    rw [Finset.sum_eq_single r]
    · simp only [↓reduceIte, Prod.mk.injEq, true_and]
      exact congrFun (congrFun hS c₁) c₂
    · intro a _ hra
      simp [hra]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · simp only [hrc, Prod.mk.injEq, false_and, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases hra : a = r
    · subst hra; simp [hrc]
    · simp [hra]

/-- Equivalence between the matrix Gram equation of Theorem `\label{thm:coset-bordered}` and the
periodic autocorrelation condition Eq. `\label{eq:twelve-paf}` for `b = 4(k - 1)`. -/
theorem cosetBorderedGram_iff_paf [DecidableEq G] (S : AddSubgroup G) [DecidablePred (· ∈ S)]
    (fX fY fZ fW : G → ℤ)
    (hfX : ∀ x, fX x = 1 ∨ fX x = -1) (hfY : ∀ x, fY x = 1 ∨ fY x = -1)
    (hfZ : ∀ x, fZ x = 1 ∨ fZ x = -1) (hfW : ∀ x, fW x = 1 ∨ fW x = -1) :
    let v : ℤ := Fintype.card G
    let k : ℤ := Fintype.card (G ⧸ S)
    let b : ℤ := 4 * (k - 1)
    (groupDevMatrix fX * (groupDevMatrix fX)ᵀ + groupDevMatrix fY * (groupDevMatrix fY)ᵀ +
        groupDevMatrix fZ * (groupDevMatrix fZ)ᵀ + groupDevMatrix fW * (groupDevMatrix fW)ᵀ =
      (4 * v + b) • (1 : Matrix G G ℤ) -
        (4 * k) • (cosetIncidenceMatrix S * (cosetIncidenceMatrix S)ᵀ) +
        (4 : ℤ) • Matrix.of fun _ _ ↦ (1 : ℤ)) ↔
      ∀ d : G, d ≠ 0 → paf fX d + paf fY d + paf fZ d + paf fW d = if d ∈ S then -b else 4 := by
  intro v k b
  have hpaf0 : ∀ f : G → ℤ, (∀ x, f x = 1 ∨ f x = -1) → paf f 0 = v := fun f hf ↦ by
    rw [paf_zero]
    have h1 : ∀ x : G, f x * f x = 1 := fun x ↦ by rcases hf x with h | h <;> simp [h]
    simp [h1, v]
  refine ⟨fun hgram d hd ↦ ?_, fun hpaf ↦ ?_⟩
  · have h0 := congrFun (congrFun hgram d) (0 : G)
    simp only [Matrix.add_apply, Matrix.sub_apply, groupDevMatrix_mul_transpose_apply, sub_zero,
      Matrix.smul_apply, Matrix.one_apply, hd, ↓reduceIte, mul_zero, zero_sub,
      cosetIncidenceMatrix_mul_transpose_apply, Matrix.of_apply, mul_one, smul_eq_mul] at h0
    by_cases hdS : d ∈ S
    · simp only [hdS, ↓reduceIte, mul_one] at h0
      simp only [hdS, ↓reduceIte]
      linarith [show b = 4 * (k - 1) from rfl]
    · simp only [hdS, ↓reduceIte, mul_zero, neg_zero, zero_add] at h0
      simp only [hdS, ↓reduceIte]
      exact h0
  · ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, groupDevMatrix_mul_transpose_apply,
      Matrix.smul_apply, Matrix.one_apply, cosetIncidenceMatrix_mul_transpose_apply,
      Matrix.of_apply, smul_eq_mul]
    by_cases hxy : x = y
    · subst hxy
      simp only [sub_self, ↓reduceIte, mul_one, zero_mem, hpaf0 fX hfX, hpaf0 fY hfY,
        hpaf0 fZ hfZ, hpaf0 fW hfW]
      linarith [show b = 4 * (k - 1) from rfl]
    · have hd : x - y ≠ 0 := sub_ne_zero.mpr hxy
      simp only [hxy, ↓reduceIte, mul_zero, zero_sub]
      rw [hpaf (x - y) hd]
      by_cases hdS : x - y ∈ S
      · simp only [hdS, ↓reduceIte, mul_one]
        linarith [show b = 4 * (k - 1) from rfl]
      · simp [hdS]

/-- The coset-bordered Goethals–Seidel matrix `H = [[K, E Πᵀ], [Π F, M]]` of order `4v + b`. -/
def cosetBorderedGSArray (S : AddSubgroup G) [DecidablePred (· ∈ S)] (b : ℕ)
    (K : Matrix (Fin b) (Fin b) ℤ)
    (E : Matrix (Fin b) (Fin 4 × (G ⧸ S)) ℤ)
    (F : Matrix (Fin 4 × (G ⧸ S)) (Fin b) ℤ)
    (M : Matrix (Fin 4 × G) (Fin 4 × G) ℤ) :
    Matrix (Fin b ⊕ (Fin 4 × G)) (Fin b ⊕ (Fin 4 × G)) ℤ :=
  Matrix.fromBlocks K (E * (blockCosetIncidence S)ᵀ) (blockCosetIncidence S * F) M

/-- **Coset-bordered Goethals–Seidel theorem**:
for a finite abelian group `G` of order `v`, a subgroup `S ≤ G` of index `k = |G ⧸ S|`, and
`b = 4(k - 1)`, if `X, Y, Z, W` are group-developed `{±1}`-matrices satisfying
`XXᵀ + YYᵀ + ZZᵀ + WWᵀ = (4v + b)I_v - 4k Π_S Π_Sᵀ + 4 J_v`, `M` is their Goethals–Seidel
array, `K` is a Hadamard matrix of order `b`, and `E, F` are `{±1}`-matrices with
`EEᵀ = 4k I_b`, `FFᵀ = 4k I_{4k} - 4(I_4 ⊗ J_k)`, and `M Π Eᵀ + Π F Kᵀ = 0`, then
`cosetBorderedGSArray S b K E F M` is a Hadamard matrix of order `4v + b`. -/
theorem isHadamard_cosetBorderedGSArray [DecidableEq G] (S : AddSubgroup G)
    [DecidablePred (· ∈ S)] {b : ℕ}
    (hb : (b : ℤ) = 4 * ((Fintype.card (G ⧸ S) : ℤ) - 1))
    {X Y Z W : Matrix G G ℤ}
    (hgX : IsGroupDev X) (hgY : IsGroupDev Y) (hgZ : IsGroupDev Z) (hgW : IsGroupDev W)
    (hX : ∀ x y, X x y = 1 ∨ X x y = -1) (hY : ∀ x y, Y x y = 1 ∨ Y x y = -1)
    (hZ : ∀ x y, Z x y = 1 ∨ Z x y = -1) (hW : ∀ x y, W x y = 1 ∨ W x y = -1)
    (hgram : X * Xᵀ + Y * Yᵀ + Z * Zᵀ + W * Wᵀ =
      (4 * Fintype.card G + 4 * ((Fintype.card (G ⧸ S) : ℤ) - 1)) • (1 : Matrix G G ℤ) -
        (4 * Fintype.card (G ⧸ S) : ℤ) •
          (cosetIncidenceMatrix S * (cosetIncidenceMatrix S)ᵀ) +
        (4 : ℤ) • Matrix.of fun _ _ ↦ (1 : ℤ))
    {K : Matrix (Fin b) (Fin b) ℤ} (hK : K.IsHadamard)
    {E : Matrix (Fin b) (Fin 4 × (G ⧸ S)) ℤ}
    {F : Matrix (Fin 4 × (G ⧸ S)) (Fin b) ℤ}
    (hEpm : ∀ i q, E i q = 1 ∨ E i q = -1) (hFpm : ∀ q j, F q j = 1 ∨ F q j = -1)
    (hEEt : E * Eᵀ = (4 * Fintype.card (G ⧸ S) : ℤ) • 1)
    (hFFt : F * Fᵀ =
      (4 * Fintype.card (G ⧸ S) : ℤ) • 1 -
        (4 : ℤ) • Matrix.of fun ⟨r, _⟩ ⟨c, _⟩ ↦ if r = c then (1 : ℤ) else 0)
    (hcross :
      goethalsSeidelArray X Y Z W (negPermMatrix G) * blockCosetIncidence S * Eᵀ +
        blockCosetIncidence S * F * Kᵀ = 0) :
    (cosetBorderedGSArray S b K E F
      (goethalsSeidelArray X Y Z W (negPermMatrix G))).IsHadamard := by
  rw [← hb] at hgram
  let M := goethalsSeidelArray X Y Z W (negPermMatrix G)
  let P := blockCosetIncidence S
  have hKsign : ∀ i j, K i j = 1 ∨ K i j = -1 := fun i j ↦
    Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hK.apply_mem i j)
  have hKmul : K * Kᵀ = (b : ℤ) • (1 : Matrix (Fin b) (Fin b) ℤ) := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hK.mul_conjTranspose
  have hMsign : ∀ p q, M p q = 1 ∨ M p q = -1 := by
    rintro ⟨r, x⟩ ⟨c, y⟩
    dsimp only [M]
    rw [goethalsSeidelArray_entry]
    fin_cases r <;> fin_cases c <;> dsimp
    all_goals
      simp only [Matrix.transpose_apply, mul_negPermMatrix_apply]
      first
      | exact hX x y
      | exact hY x (-y) | exact hZ x (-y) | exact hW x (-y)
      | exact neg_sign_of_sign (hY x (-y))
      | exact neg_sign_of_sign (hZ x (-y))
      | exact neg_sign_of_sign (hW x (-y))
      | exact hY (-y) x | exact hZ (-y) x | exact hW (-y) x
      | exact neg_sign_of_sign (hY (-y) x)
      | exact neg_sign_of_sign (hZ (-y) x)
      | exact neg_sign_of_sign (hW (-y) x)
  rcases hgX with ⟨fX, rfl⟩; rcases hgY with ⟨fY, rfl⟩
  rcases hgZ with ⟨fZ, rfl⟩; rcases hgW with ⟨fW, rfl⟩
  have hcomm : ∀ A ∈ [groupDevMatrix fX, groupDevMatrix fY, groupDevMatrix fZ,
      groupDevMatrix fW, (groupDevMatrix fX)ᵀ, (groupDevMatrix fY)ᵀ,
      (groupDevMatrix fZ)ᵀ, (groupDevMatrix fW)ᵀ],
      ∀ B ∈ [groupDevMatrix fX, groupDevMatrix fY, groupDevMatrix fZ,
      groupDevMatrix fW, (groupDevMatrix fX)ᵀ, (groupDevMatrix fY)ᵀ,
      (groupDevMatrix fZ)ᵀ, (groupDevMatrix fW)ᵀ], A * B = B * A := by
    intro A hA B hB
    have hform : ∀ Z ∈ [groupDevMatrix fX, groupDevMatrix fY, groupDevMatrix fZ,
        groupDevMatrix fW, (groupDevMatrix fX)ᵀ, (groupDevMatrix fY)ᵀ,
        (groupDevMatrix fZ)ᵀ, (groupDevMatrix fW)ᵀ], ∃ g : G → ℤ, Z = groupDevMatrix g := by
      intro Z hZ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hZ
      rcases hZ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨fX, rfl⟩
      · exact ⟨fY, rfl⟩
      · exact ⟨fZ, rfl⟩
      · exact ⟨fW, rfl⟩
      · exact ⟨fun x ↦ fX (-x), transpose_groupDevMatrix fX⟩
      · exact ⟨fun x ↦ fY (-x), transpose_groupDevMatrix fY⟩
      · exact ⟨fun x ↦ fZ (-x), transpose_groupDevMatrix fZ⟩
      · exact ⟨fun x ↦ fW (-x), transpose_groupDevMatrix fW⟩
    obtain ⟨g₁, rfl⟩ := hform A hA; obtain ⟨g₂, rfl⟩ := hform B hB
    exact groupDevMatrix_mul_comm g₁ g₂
  have hMmul : M * Mᵀ =
      block4x4 fun r c ↦ if r = c then
        groupDevMatrix fX * (groupDevMatrix fX)ᵀ + groupDevMatrix fY * (groupDevMatrix fY)ᵀ +
          groupDevMatrix fZ * (groupDevMatrix fZ)ᵀ + groupDevMatrix fW * (groupDevMatrix fW)ᵀ
      else 0 :=
    goethalsSeidelArray_mul_transpose (isReversalInvol_negPermMatrix G)
      (negPermMatrix_mul_transpose_mul_negPermMatrix fX)
      (negPermMatrix_mul_transpose_mul_negPermMatrix fY)
      (negPermMatrix_mul_transpose_mul_negPermMatrix fZ)
      (negPermMatrix_mul_transpose_mul_negPermMatrix fW) hcomm
  have hcardG : (Fintype.card G : ℤ) = (Fintype.card (G ⧸ S) : ℤ) * (Fintype.card S : ℤ) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact_mod_cast AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup S
  refine isHadamard_of_sign_mul_transpose ?_ ?_
  · rintro (i | ⟨r, x⟩) (j | ⟨c, y⟩)
    · exact hKsign i j
    · simp only [cosetBorderedGSArray, Matrix.fromBlocks_apply₁₂, Matrix.mul_apply,
        Matrix.transpose_apply, blockCosetIncidence, cosetIncidenceMatrix, Matrix.of_apply,
        Fintype.sum_prod_type]
      have huniq : ∑ a : Fin 4, ∑ b_1 : G ⧸ S,
          E i (a, b_1) * (if c = a then if (y : G ⧸ S) = b_1 then (1 : ℤ) else 0 else 0) =
          E i (c, (y : G ⧸ S)) := by
        rw [Finset.sum_eq_single c]
        · simp only [↓reduceIte]
          rw [Finset.sum_eq_single (y : G ⧸ S)]
          · simp
          · intro q _ hqy; simp [Ne.symm hqy]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a _ hac; simp [Ne.symm hac]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [huniq]; exact hEpm i (c, (y : G ⧸ S))
    · simp only [cosetBorderedGSArray, Matrix.fromBlocks_apply₂₁, Matrix.mul_apply,
        blockCosetIncidence, cosetIncidenceMatrix, Matrix.of_apply, Fintype.sum_prod_type]
      have huniq : ∑ a : Fin 4, ∑ b_1 : G ⧸ S,
          (if r = a then if (x : G ⧸ S) = b_1 then (1 : ℤ) else 0 else 0) * F (a, b_1) j =
          F (r, (x : G ⧸ S)) j := by
        rw [Finset.sum_eq_single r]
        · simp only [↓reduceIte]
          rw [Finset.sum_eq_single (x : G ⧸ S)]
          · simp
          · intro q _ hqx; simp [Ne.symm hqx]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a _ har; simp [Ne.symm har]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [huniq]; exact hFpm (r, (x : G ⧸ S)) j
    · exact hMsign ⟨r, x⟩ ⟨c, y⟩
  · rw [cosetBorderedGSArray, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    have h11 : K * Kᵀ + (E * Pᵀ) * (E * Pᵀ)ᵀ =
        ((b : ℤ) + 4 * Fintype.card G) • (1 : Matrix (Fin b) (Fin b) ℤ) := by
      have hEP : (E * Pᵀ) * (E * Pᵀ)ᵀ = (4 * Fintype.card G : ℤ) • 1 := by
        calc (E * Pᵀ) * (E * Pᵀ)ᵀ = E * (Pᵀ * P) * Eᵀ := by
              simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
          _ = E * ((Fintype.card S : ℤ) • (1 : Matrix (Fin 4 × (G ⧸ S)) _ ℤ)) * Eᵀ := by
              rw [blockCosetIncidence_transpose_mul_self]
          _ = (Fintype.card S : ℤ) • (E * Eᵀ) := by
              rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
          _ = ((Fintype.card S : ℤ) * (4 * Fintype.card (G ⧸ S) : ℤ)) • 1 := by
              rw [hEEt, smul_smul]
          _ = (4 * Fintype.card G : ℤ) • 1 := by congr 1; linarith
      rw [hKmul, hEP, ← add_smul]
    have h21 : (P * F) * Kᵀ + M * (E * Pᵀ)ᵀ = 0 := by
      have hassoc : (P * F) * Kᵀ + M * (E * Pᵀ)ᵀ =
          M * P * Eᵀ + P * F * Kᵀ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, add_comm]
      rw [hassoc]; exact hcross
    have h12 : K * (P * F)ᵀ + (E * Pᵀ) * Mᵀ = 0 := by
      have ht := congrArg Matrix.transpose h21
      simpa [Matrix.transpose_add, Matrix.transpose_mul] using ht
    have h22 : (P * F) * (P * F)ᵀ + M * Mᵀ =
        ((b : ℤ) + 4 * Fintype.card G) • (1 : Matrix (Fin 4 × G) (Fin 4 × G) ℤ) := by
      have hPF : (P * F) * (P * F)ᵀ = P * (F * Fᵀ) * Pᵀ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hPF, hFFt, hMmul, hgram]
      ext ⟨r, x⟩ ⟨c, y⟩
      simp only [P, Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.of_apply, Matrix.transpose_apply, blockCosetIncidence,
        block4x4_apply, Fintype.sum_prod_type, smul_eq_mul]
      by_cases hrc : r = c
      · subst hrc
        let J : Matrix (G ⧸ S) (G ⧸ S) ℤ := Matrix.of fun _ _ ↦ 1
        have hdiag : ∑ x_1 : Fin 4, ∑ x_2 : G ⧸ S,
            (∑ x_3 : Fin 4, ∑ x_4 : G ⧸ S,
              (if r = x_3 then cosetIncidenceMatrix S x x_4 else 0) *
                ((4 * (Fintype.card (G ⧸ S) : ℤ)) *
                    (if (x_3, x_4) = (x_1, x_2) then 1 else 0) -
                  4 * (if x_3 = x_1 then 1 else 0))) *
              (if r = x_1 then cosetIncidenceMatrix S y x_2 else 0) =
            (4 * (Fintype.card (G ⧸ S) : ℤ)) *
              (cosetIncidenceMatrix S * (cosetIncidenceMatrix S)ᵀ) x y -
            4 * (cosetIncidenceMatrix S * J * (cosetIncidenceMatrix S)ᵀ) x y := by
          rw [Finset.sum_eq_single r]
          · simp only [↓reduceIte]
            have hinner : ∀ x_2 : G ⧸ S,
                ∑ x_3 : Fin 4, ∑ x_4 : G ⧸ S,
                  (if r = x_3 then cosetIncidenceMatrix S x x_4 else 0) *
                    ((4 * (Fintype.card (G ⧸ S) : ℤ)) *
                        (if (x_3, x_4) = (r, x_2) then 1 else 0) -
                      4 * (if x_3 = r then 1 else 0)) =
                ∑ x_4 : G ⧸ S,
                  cosetIncidenceMatrix S x x_4 *
                    ((4 * (Fintype.card (G ⧸ S) : ℤ)) * (if x_4 = x_2 then 1 else 0) - 4) :=
              fun x_2 ↦ by
              rw [Finset.sum_eq_single r]
              · simp
              · intro x_3 _ hrx; simp [Ne.symm hrx]
              · intro h; exact absurd (Finset.mem_univ _) h
            simp_rw [hinner]
            simp only [J, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, mul_one,
              mul_sub, sub_mul, Finset.sum_sub_distrib]
            congr 1
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x_2 _ ↦ ?_
              rw [Finset.sum_eq_single x_2]
              · simp; ring
              · intro x_4 _ hx; simp [hx]
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x_2 _ ↦ ?_
              rw [← Finset.sum_mul]
              ring
          · intro x_1 _ hrx; simp [Ne.symm hrx]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hdiag]
        have hJ : cosetIncidenceMatrix S * J * (cosetIncidenceMatrix S)ᵀ =
            Matrix.of fun _ _ ↦ (1 : ℤ) :=
          cosetIncidenceMatrix_mul_allOnes_mul_transpose S
        rw [hJ]
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.of_apply, Prod.mk.injEq, true_and, ↓reduceIte, smul_eq_mul]
        ring
      · have hoff : ∑ x_1 : Fin 4, ∑ x_2 : G ⧸ S,
            (∑ x_3 : Fin 4, ∑ x_4 : G ⧸ S,
              (if r = x_3 then cosetIncidenceMatrix S x x_4 else 0) *
                ((4 * (Fintype.card (G ⧸ S) : ℤ)) *
                    (if (x_3, x_4) = (x_1, x_2) then 1 else 0) -
                  4 * (if x_3 = x_1 then 1 else 0))) *
              (if c = x_1 then cosetIncidenceMatrix S y x_2 else 0) = 0 := by
          refine Finset.sum_eq_zero fun x_1 _ ↦ ?_
          by_cases hcx : c = x_1
          · subst hcx
            simp only [↓reduceIte]
            refine Finset.sum_eq_zero fun x_2 _ ↦ ?_
            have h0 : ∑ x_3 : Fin 4, ∑ x_4 : G ⧸ S,
                (if r = x_3 then cosetIncidenceMatrix S x x_4 else 0) *
                  ((4 * (Fintype.card (G ⧸ S) : ℤ)) *
                      (if (x_3, x_4) = (c, x_2) then 1 else 0) -
                    4 * (if x_3 = c then 1 else 0)) = 0 := by
              refine Finset.sum_eq_zero fun x_3 _ ↦ ?_
              by_cases hrx : r = x_3
              · subst hrx; simp [hrc]
              · simp [hrx]
            rw [h0, zero_mul]
          · simp [hcx]
        rw [hoff]
        simp [hrc]
    have h0₁ : (0 : Matrix (Fin b) (Fin 4 × G) ℤ) =
        ((b : ℤ) + 4 * Fintype.card G) • 0 := (smul_zero _).symm
    have h0₂ : (0 : Matrix (Fin 4 × G) (Fin b) ℤ) =
        ((b : ℤ) + 4 * Fintype.card G) • 0 := (smul_zero _).symm
    rw [h11, h12, h21, h22, h0₁, h0₂, ← Matrix.fromBlocks_one, ← Matrix.fromBlocks_smul]
    congr 1
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]
    push_cast; ring

end CosetBorderedGS

end Papers.arxiv_2610_27175
