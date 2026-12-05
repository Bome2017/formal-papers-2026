module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Daugherty, Michaela Fahnestock,
   Shawn Huxtable, Michael Larson, Nourah Al Munayes, Storey Peacock, "Counting and constructing
   Latin tableaux", arXiv:2610.29291v1, https://arxiv.org/abs/2610.29291v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29291.Enumeration
public import PaperLib.Combinatorics.LatinSquare.Basic
public import PaperLib.Combinatorics.Young.HookMultiplicity

import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Fin

/-!
# Reduced Latin Tableaux and the Latin Square Bridge

Explicit bijection between square-diagram Latin tableaux `LatinTableau (rectDiagram n n)` and
bundled `LatinSquare (Fin n)` (together with the order-`3` enumeration `12` from Example 1.1),
the total count `totalLtCount n` across partitions of `n`, column-reduced and row-reduced Latin
tableaux (Definition 4.7), and the multiplicity-factorial divisibility and reduction formulas
(Proposition 4.8) from Daugherty et al. (`arXiv:2610.29291`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_29291.latinTableauRectSquareEquiv`,
  `Papers.arxiv_2610_29291.ltCount_rectDiagram_eq_natCard_latinSquare`:
  explicit equivalence `LatinTableau (rectDiagram n n) ≃ LatinSquare (Fin n)` for all `n : ℕ`
  and equality `ltCount (rectDiagram n n) = Nat.card (LatinSquare (Fin n))`.
- `Papers.arxiv_2610_29291.totalLtCount`: total count `LT(n)` of Latin tableaux summed over all
  integer partitions of `n`.
- `Papers.arxiv_2610_29291.IsColReduced`, `Papers.arxiv_2610_29291.IsRowReduced`,
  `Papers.arxiv_2610_29291.colReducedLtCount`, `Papers.arxiv_2610_29291.rowReducedLtCount`:
  column-reduced and row-reduced Latin tableaux and their counts (Definition 4.7).
- `Papers.arxiv_2610_29291.rowMultFactorialProd`, `Papers.arxiv_2610_29291.RowStab`,
  `Papers.arxiv_2610_29291.ColStab`, `Papers.arxiv_2610_29291.card_rowStab`,
  `Papers.arxiv_2610_29291.card_colStab`,
  `Papers.arxiv_2610_29291.rowReducedProdRowStabEquiv`,
  `Papers.arxiv_2610_29291.colReducedProdColStabEquiv`:
  part-multiplicity factorial products, row-length and column-length stabilizer groups, and free
  transitivity on fiber-reduced tableaux.
- `Papers.arxiv_2610_29291.ltCount_eq_colReducedLtCount_mul`,
  `Papers.arxiv_2610_29291.ltCount_eq_rowReducedLtCount_mul`,
  `Papers.arxiv_2610_29291.colReduced_mul_eq_rowReduced_mul`:
  Proposition 4.8 relating `ltCount lam` to `colReducedLtCount lam` and `rowReducedLtCount lam`.
- `Papers.arxiv_2610_29291.colReducedLtCount_rectDiagram_three`,
  `Papers.arxiv_2610_29291.ltCount_rectDiagram_three`,
  `Papers.arxiv_2610_29291.natCard_latinSquare_fin_three`:
  Example 1.1 enumeration of the `12` Latin squares of order `3`.

## Source correspondence

Corresponds to Example 1.1 and Section 4 of Daugherty et al. (`arXiv:2610.29291`).
-/

public section

namespace Papers.arxiv_2610_29291

open scoped BigOperators Finset Nat
open YoungDiagram (LatinTableau ltCount ltCount_def)

/-! ### Canonical Bridge Between Square Latin Tableaux and Bundled Latin Squares -/

/-- Cell `(i, j)` lies in the `k × n` rectangular diagram `rectDiagram k n` iff `i < k` and
`j < n`. -/
theorem mem_rectDiagram_iff {k n i j : ℕ} :
    (i, j) ∈ rectDiagram k n ↔ i < k ∧ j < n := by
  rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_rectDiagram]
  split_ifs with hi
  · exact ⟨fun hj ↦ ⟨hi, hj⟩, fun h ↦ h.2⟩
  · exact ⟨fun h ↦ absurd h (Nat.not_lt_zero _), fun h ↦ absurd h.1 hi⟩

/-- Transposing a `k × n` rectangular Young diagram yields the `n × k` rectangular diagram. -/
theorem transpose_rectDiagram (k n : ℕ) :
    (rectDiagram k n).transpose = rectDiagram n k :=
  YoungDiagram.rowLen_injective <| funext fun i ↦ by
    rw [YoungDiagram.rowLen_transpose, colLen_rectDiagram, rowLen_rectDiagram]

/-- Subtracting `1` from any entry inside an `n × n` square Latin tableau yields an index `< n`. -/
theorem rectDiagram_val_sub_one_lt {n : ℕ} (T : LatinTableau (rectDiagram n n)) (i j : Fin n) :
    T.val i.val j.val - 1 < n := by
  have hm : (i.val, j.val) ∈ rectDiagram n n := mem_rectDiagram_iff.mpr ⟨i.isLt, j.isLt⟩
  have hIcc := T.val_mem_Icc_rowLen hm
  rw [rowLen_rectDiagram, ite_eq_left_iff.mpr fun h ↦ absurd i.isLt h] at hIcc
  rcases Finset.mem_Icc.mp hIcc with ⟨h1, h2⟩
  omega

/-- Canonical equivalence between `1`-indexed Latin tableaux on the `n × n` square Young diagram
`rectDiagram n n` and `0`-indexed bundled `LatinSquare (Fin n)` for every `n : ℕ`. -/
@[expose] def latinTableauRectSquareEquiv (n : ℕ) :
    LatinTableau (rectDiagram n n) ≃ LatinSquare (Fin n) where
  toFun T :=
    LatinSquare.ofIsLatinRectangle
      (L := fun i j : Fin n ↦ ⟨T.val i.val j.val - 1, rectDiagram_val_sub_one_lt T i j⟩) <| by
      refine ⟨fun i j₁ j₂ heq ↦ ?_, fun j i₁ i₂ heq ↦ ?_⟩
      · have hv : T.val i.val j₁.val - 1 = T.val i.val j₂.val - 1 := Fin.mk.inj heq
        have hm₁ : (i.val, j₁.val) ∈ rectDiagram n n := mem_rectDiagram_iff.mpr ⟨i.isLt, j₁.isLt⟩
        have hm₂ : (i.val, j₂.val) ∈ rectDiagram n n := mem_rectDiagram_iff.mpr ⟨i.isLt, j₂.isLt⟩
        have hp₁ := T.val_pos hm₁
        have hp₂ := T.val_pos hm₂
        exact Fin.ext (T.row_injOn i.val hm₁ hm₂ (by dsimp only; omega))
      · have hv : T.val i₁.val j.val - 1 = T.val i₂.val j.val - 1 := Fin.mk.inj heq
        have hm₁ : (i₁.val, j.val) ∈ rectDiagram n n := mem_rectDiagram_iff.mpr ⟨i₁.isLt, j.isLt⟩
        have hm₂ : (i₂.val, j.val) ∈ rectDiagram n n := mem_rectDiagram_iff.mpr ⟨i₂.isLt, j.isLt⟩
        have hp₁ := T.val_pos hm₁
        have hp₂ := T.val_pos hm₂
        exact Fin.ext (T.col_injOn j.val hm₁ hm₂ (by dsimp only; omega))
  invFun L :=
    LatinTableau.mkOfRowIcc
      (fun i j ↦ if h : i < n ∧ j < n then (L ⟨i, h.1⟩ ⟨j, h.2⟩).val + 1 else 0)
      (fun i j hij ↦ dite_eq_right (mt mem_rectDiagram_iff.mpr hij))
      (fun i j hij ↦ by
        have hlt : i < n ∧ j < n := mem_rectDiagram_iff.mp hij
        simp only [hlt, and_self, ↓reduceDIte, rowLen_rectDiagram, ↓reduceIte]
        exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, (L ⟨i, hlt.1⟩ ⟨j, hlt.2⟩).isLt⟩)
      (fun i j₁ hj₁ j₂ hj₂ heq ↦ by
        have h₁ : i < n ∧ j₁ < n := mem_rectDiagram_iff.mp hj₁
        have h₂ : i < n ∧ j₂ < n := mem_rectDiagram_iff.mp hj₂
        simp only [h₁, h₂, and_self, ↓reduceDIte] at heq
        have hfin : L ⟨i, h₁.1⟩ ⟨j₁, h₁.2⟩ = L ⟨i, h₁.1⟩ ⟨j₂, h₂.2⟩ :=
          Fin.ext (Nat.succ.inj heq)
        exact congrArg Fin.val (L.row_injective ⟨i, h₁.1⟩ hfin))
      (fun j i₁ hi₁ i₂ hi₂ heq ↦ by
        have h₁ : i₁ < n ∧ j < n := mem_rectDiagram_iff.mp hi₁
        have h₂ : i₂ < n ∧ j < n := mem_rectDiagram_iff.mp hi₂
        simp only [h₁, h₂, and_self, ↓reduceDIte] at heq
        have hfin : L ⟨i₁, h₁.1⟩ ⟨j, h₁.2⟩ = L ⟨i₂, h₂.1⟩ ⟨j, h₁.2⟩ :=
          Fin.ext (Nat.succ.inj heq)
        exact congrArg Fin.val (L.col_injective ⟨j, h₁.2⟩ hfin))
  left_inv T := by
    ext i j
    refine (LatinTableau.mkOfRowIcc_val _ _ _ _ _ i j).trans ?_
    by_cases h : i < n ∧ j < n
    · rw [dite_eq_left h]
      exact Nat.sub_add_cancel (T.val_pos (mem_rectDiagram_iff.mpr h))
    · rw [dite_eq_right h]
      exact (T.val_eq_zero_of_notMem i j (mt mem_rectDiagram_iff.mp h)).symm
  right_inv L := by
    ext i j
    rw [LatinSquare.ofIsLatinRectangle_apply]
    refine (congrArg (· - 1) (LatinTableau.mkOfRowIcc_val _ _ _ _ _ i.val j.val)).trans ?_
    have hlt : i.val < n ∧ j.val < n := ⟨i.isLt, j.isLt⟩
    rw [dite_eq_left hlt]
    exact Nat.add_sub_cancel _ 1

/-- Evaluating `latinTableauRectSquareEquiv n T` at `(i, j)` shifts the positive `1..n` tableau
entry down by `1` into `Fin n`. -/
@[simp]
theorem latinTableauRectSquareEquiv_apply (n : ℕ) (T : LatinTableau (rectDiagram n n))
    (i j : Fin n) :
    latinTableauRectSquareEquiv n T i j =
      ⟨T.val i.val j.val - 1, rectDiagram_val_sub_one_lt T i j⟩ :=
  rfl

/-- Underlying `ℕ` value of `latinTableauRectSquareEquiv n T i j`. -/
theorem latinTableauRectSquareEquiv_apply_val (n : ℕ) (T : LatinTableau (rectDiagram n n))
    (i j : Fin n) :
    (latinTableauRectSquareEquiv n T i j).val = T.val i.val j.val - 1 :=
  rfl

/-- Evaluating `(latinTableauRectSquareEquiv n).symm L` at `(i, j)` shifts the `Fin n` entry up by
`1` inside the `n × n` square and returns `0` outside. -/
@[simp]
theorem latinTableauRectSquareEquiv_symm_apply_val (n : ℕ) (L : LatinSquare (Fin n)) (i j : ℕ) :
    ((latinTableauRectSquareEquiv n).symm L).val i j =
      if h : i < n ∧ j < n then (L ⟨i, h.1⟩ ⟨j, h.2⟩).val + 1 else 0 :=
  LatinTableau.mkOfRowIcc_val _ _ _ _ _ i j

/-- Evaluating `(latinTableauRectSquareEquiv n).symm L` at bounded indices `(i.val, j.val)` returns
`(L i j).val + 1`. -/
theorem latinTableauRectSquareEquiv_symm_apply_val_fin (n : ℕ) (L : LatinSquare (Fin n))
    (i j : Fin n) :
    ((latinTableauRectSquareEquiv n).symm L).val i.val j.val = (L i j).val + 1 := by
  have hlt : i.val < n ∧ j.val < n := ⟨i.isLt, j.isLt⟩
  simp [hlt]

/-- For every `n : ℕ`, the number of Latin tableaux of square shape `rectDiagram n n` equals the
cardinality `Nat.card (LatinSquare (Fin n))` of Latin squares of order `n`. -/
theorem ltCount_rectDiagram_eq_natCard_latinSquare (n : ℕ) :
    ltCount (rectDiagram n n) = Nat.card (LatinSquare (Fin n)) := by
  rw [ltCount_def, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (latinTableauRectSquareEquiv n)

/-- There is a unique Latin square on the empty carrier `Fin 0`. -/
theorem natCard_latinSquare_fin_zero : Nat.card (LatinSquare (Fin 0)) = 1 := by
  have : Subsingleton (LatinSquare (Fin 0)) := ⟨fun L₁ L₂ ↦ LatinSquare.ext fun i ↦ i.elim0⟩
  have : Nonempty (LatinSquare (Fin 0)) :=
    ⟨⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun j ↦ j.elim0⟩⟩
  exact Nat.card_unique

/-- The `0 × 0` square diagram admits exactly `1` Latin tableau. -/
theorem ltCount_rectDiagram_zero : ltCount (rectDiagram 0 0) = 1 := by
  rw [ltCount_rectDiagram_eq_natCard_latinSquare, natCard_latinSquare_fin_zero]

/-! ### Total Latin Tableaux Count Across Partitions (Section 4) -/

/-- Total number `LT(n)` of Latin tableaux summed over all integer partitions of `n`. -/
@[expose] noncomputable def totalLtCount (n : ℕ) : ℕ :=
  ∑ p : n.Partition, ltCount (YoungDiagram.ofPartition p)

/-- Definitional formula for `totalLtCount`. -/
theorem totalLtCount_def (n : ℕ) :
    totalLtCount n = ∑ p : n.Partition, ltCount (YoungDiagram.ofPartition p) :=
  rfl

/-- At `n = 0`, the unique empty partition contributes `1` Latin tableau, so
`totalLtCount 0 = 1`. -/
@[simp]
theorem totalLtCount_zero : totalLtCount 0 = 1 := by
  rw [totalLtCount_def, Fintype.sum_unique]
  have hbot : YoungDiagram.ofPartition (default : (0 : ℕ).Partition) = rectDiagram 0 0 := by
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    have h0 : YoungDiagram.ofPartition (default : (0 : ℕ).Partition) = ⊥ := by
      rw [← YoungDiagram.colLen_zero_eq_zero_iff, YoungDiagram.colLen_zero_ofPartition,
        Nat.Partition.partition_zero_parts, Multiset.card_zero]
    rw [h0, YoungDiagram.rowLen_bot, rowLen_rectDiagram]
    simp
  rw [hbot, ltCount_rectDiagram_zero]

/-- At `n = 1`, the unique partition of `1` contributes `1` Latin tableau, so
`totalLtCount 1 = 1`. -/
theorem totalLtCount_one : totalLtCount 1 = 1 := by
  have hp_uniq : ∀ p : (1 : ℕ).Partition, p = Nat.Partition.indiscrete 1 := by
    intro p
    ext a
    have hsum : p.parts.sum = 1 := p.parts_sum
    have hne : p.parts ≠ 0 := fun h ↦ by
      rw [h, Multiset.sum_zero] at hsum
      exact Nat.zero_ne_one hsum
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hx
    rw [ht, Multiset.sum_cons] at hsum
    have hx_pos : 0 < x := p.parts_pos hx
    have ht_zero : t = 0 := by
      by_contra hne'
      obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hne'
      have hy_pos : 0 < y := p.parts_pos (ht ▸ Multiset.mem_cons_of_mem hy)
      have hle : y ≤ t.sum := Multiset.le_sum_of_mem hy
      omega
    subst ht_zero
    have hx1 : x = 1 := by omega
    subst hx1
    rw [ht]
    simp [Nat.Partition.indiscrete]
  rw [totalLtCount_def, Finset.sum_eq_single (Nat.Partition.indiscrete 1)
    (fun p _ hne ↦ absurd (hp_uniq p) hne)
    (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
  have hrect : YoungDiagram.ofPartition (Nat.Partition.indiscrete 1) = rectDiagram 1 1 := by
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    rw [YoungDiagram.rowLen_ofPartition, rowLen_rectDiagram]
    have hparts : (Nat.Partition.indiscrete 1).parts = {1} := by simp [Nat.Partition.indiscrete]
    rw [hparts]
    rcases i with _ | i <;> simp
  rw [hrect, ltCount_rectDiagram_eq_natCard_latinSquare]
  have : Subsingleton (LatinSquare (Fin 1)) :=
    ⟨fun L₁ L₂ ↦ LatinSquare.ext fun i j ↦ Subsingleton.elim (L₁ i j) (L₂ i j)⟩
  have : Nonempty (LatinSquare (Fin 1)) := ⟨LatinSquare.add (Fin 1)⟩
  exact Nat.card_unique

/-! ### Column-Reduced and Row-Reduced Latin Tableaux (Definition 4.7) -/

/-- A Latin tableau `T` of shape `lam` is **column-reduced** if for any two columns `j₁ < j₂` of
`lam` having equal column length, the top-row entries satisfy `T.val 0 j₁ < T.val 0 j₂`. -/
def IsColReduced {lam : YoungDiagram} (T : LatinTableau lam) : Prop :=
  ∀ j₁ j₂ : ℕ, j₁ < j₂ → (0, j₂) ∈ lam → lam.colLen j₁ = lam.colLen j₂ →
    T.val 0 j₁ < T.val 0 j₂

/-- Definitional formula for `IsColReduced`. -/
theorem isColReduced_def {lam : YoungDiagram} (T : LatinTableau lam) :
    IsColReduced T ↔
      ∀ j₁ j₂ : ℕ, j₁ < j₂ → (0, j₂) ∈ lam → lam.colLen j₁ = lam.colLen j₂ →
        T.val 0 j₁ < T.val 0 j₂ :=
  Iff.rfl

/-- Characterization of `IsColReduced T` by strict monotonicity of `T.val 0 ·` across columns of
equal length. -/
@[simp, grind =]
theorem isColReduced_iff {lam : YoungDiagram} {T : LatinTableau lam} :
    IsColReduced T ↔
      ∀ j₁ j₂ : ℕ, j₁ < j₂ → (0, j₂) ∈ lam → lam.colLen j₁ = lam.colLen j₂ →
        T.val 0 j₁ < T.val 0 j₂ :=
  Iff.rfl

/-- Computable decidability instance for `IsColReduced`. -/
instance instDecidableIsColReduced {lam : YoungDiagram} (T : LatinTableau lam) :
    Decidable (IsColReduced T) :=
  decidable_of_iff
    (∀ j₂ : Fin (lam.rowLen 0), ∀ j₁ : Fin (lam.rowLen 0),
      j₁.val < j₂.val → lam.colLen j₁.val = lam.colLen j₂.val →
        T.val 0 j₁.val < T.val 0 j₂.val) <| by
    rw [isColReduced_def]
    constructor
    · intro h j₁ j₂ hlt hm hcol
      have hj₂ : j₂ < lam.rowLen 0 := YoungDiagram.mem_iff_lt_rowLen.mp hm
      exact h ⟨j₂, hj₂⟩ ⟨j₁, hlt.trans hj₂⟩ hlt hcol
    · intro h j₂ j₁ hlt hcol
      exact h j₁.val j₂.val hlt (YoungDiagram.mem_iff_lt_rowLen.mpr j₂.isLt) hcol

/-- A Latin tableau `T` of shape `lam` is **row-reduced** if for any two rows `i₁ < i₂` of `lam`
having equal row length, the first-column entries satisfy `T.val i₁ 0 < T.val i₂ 0`. -/
def IsRowReduced {lam : YoungDiagram} (T : LatinTableau lam) : Prop :=
  ∀ i₁ i₂ : ℕ, i₁ < i₂ → (i₂, 0) ∈ lam → lam.rowLen i₁ = lam.rowLen i₂ →
    T.val i₁ 0 < T.val i₂ 0

/-- Definitional formula for `IsRowReduced`. -/
theorem isRowReduced_def {lam : YoungDiagram} (T : LatinTableau lam) :
    IsRowReduced T ↔
      ∀ i₁ i₂ : ℕ, i₁ < i₂ → (i₂, 0) ∈ lam → lam.rowLen i₁ = lam.rowLen i₂ →
        T.val i₁ 0 < T.val i₂ 0 :=
  Iff.rfl

/-- Characterization of `IsRowReduced T` by strict monotonicity of `T.val · 0` across rows of
equal length. -/
@[simp, grind =]
theorem isRowReduced_iff {lam : YoungDiagram} {T : LatinTableau lam} :
    IsRowReduced T ↔
      ∀ i₁ i₂ : ℕ, i₁ < i₂ → (i₂, 0) ∈ lam → lam.rowLen i₁ = lam.rowLen i₂ →
        T.val i₁ 0 < T.val i₂ 0 :=
  Iff.rfl

/-- Computable decidability instance for `IsRowReduced`. -/
instance instDecidableIsRowReduced {lam : YoungDiagram} (T : LatinTableau lam) :
    Decidable (IsRowReduced T) :=
  decidable_of_iff
    (∀ i₂ : Fin (lam.colLen 0), ∀ i₁ : Fin (lam.colLen 0),
      i₁.val < i₂.val → lam.rowLen i₁.val = lam.rowLen i₂.val →
        T.val i₁.val 0 < T.val i₂.val 0) <| by
    rw [isRowReduced_def]
    constructor
    · intro h i₁ i₂ hlt hm hrow
      have hi₂ : i₂ < lam.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp hm
      exact h ⟨i₂, hi₂⟩ ⟨i₁, hlt.trans hi₂⟩ hlt hrow
    · intro h i₂ i₁ hlt hrow
      exact h i₁.val i₂.val hlt (YoungDiagram.mem_iff_lt_colLen.mpr i₂.isLt) hrow

/-- Number `RLT^{col}(lam)` of column-reduced Latin tableaux of shape `lam`. -/
@[expose] noncomputable def colReducedLtCount (lam : YoungDiagram) : ℕ :=
  Fintype.card {T : LatinTableau lam // IsColReduced T}

/-- Definitional formula for `colReducedLtCount`. -/
theorem colReducedLtCount_def (lam : YoungDiagram) :
    colReducedLtCount lam = Fintype.card {T : LatinTableau lam // IsColReduced T} :=
  rfl

/-- Number `RLT^{row}(lam)` of row-reduced Latin tableaux of shape `lam`. -/
@[expose] noncomputable def rowReducedLtCount (lam : YoungDiagram) : ℕ :=
  Fintype.card {T : LatinTableau lam // IsRowReduced T}

/-- Definitional formula for `rowReducedLtCount`. -/
theorem rowReducedLtCount_def (lam : YoungDiagram) :
    rowReducedLtCount lam = Fintype.card {T : LatinTableau lam // IsRowReduced T} :=
  rfl

/-! ### Multiplicity-Factorial Formulas for Reduced Tableaux (Proposition 4.8) -/

/-- Product `∏_k (rowMult lam k)!` of factorials of the row-length multiplicities of `lam` over all
distinct row lengths of `lam`. -/
@[expose] def rowMultFactorialProd (lam : YoungDiagram) : ℕ :=
  ∏ k ∈ (Finset.range (lam.colLen 0)).image lam.rowLen, (lam.rowMult k)!

/-- Definitional formula for `rowMultFactorialProd`. -/
theorem rowMultFactorialProd_def (lam : YoungDiagram) :
    rowMultFactorialProd lam =
      ∏ k ∈ (Finset.range (lam.colLen 0)).image lam.rowLen, (lam.rowMult k)! :=
  rfl

/-- Rewriting `rowMultFactorialProd lam` as the product of `(lam.rowMult k)!` over the full
interval `1 ≤ k ≤ lam.rowLen 0` (since absent part sizes have `0! = 1`). -/
theorem rowMultFactorialProd_eq_prod_Icc (lam : YoungDiagram) :
    rowMultFactorialProd lam = ∏ k ∈ Finset.Icc 1 (lam.rowLen 0), (lam.rowMult k)! := by
  rw [rowMultFactorialProd_def]
  refine Finset.prod_subset (fun k hk ↦ ?_) (fun k _ hnot ↦ ?_)
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    have hpos : 0 < lam.rowLen i :=
      YoungDiagram.mem_iff_lt_rowLen.mp
        (YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_range.mp hi))
    exact Finset.mem_Icc.mpr ⟨hpos, lam.rowLen_anti 0 i i.zero_le⟩
  · have hzero : lam.rowMult k = 0 := by
      rw [YoungDiagram.rowMult_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hir, hrow⟩
      exact hnot (Finset.mem_image.mpr ⟨i, hir, hrow⟩)
    rw [hzero, Nat.factorial_zero]

/-- On the empty Young diagram `⊥`, `rowMultFactorialProd ⊥ = 1`. -/
@[simp]
theorem rowMultFactorialProd_bot : rowMultFactorialProd ⊥ = 1 := by
  rw [rowMultFactorialProd_def, YoungDiagram.colLen_bot, Finset.range_zero, Finset.image_empty,
    Finset.prod_empty]

/-- Every multiplicity-factorial product `rowMultFactorialProd lam` is strictly positive. -/
theorem rowMultFactorialProd_pos (lam : YoungDiagram) : 0 < rowMultFactorialProd lam := by
  rw [rowMultFactorialProd_def]
  exact Finset.prod_pos fun k _ ↦ Nat.factorial_pos _

/-- For an `n × n` square diagram `rectDiagram n n`, `rowMultFactorialProd` equals `n!`. -/
theorem rowMultFactorialProd_rectDiagram (n : ℕ) :
    rowMultFactorialProd (rectDiagram n n) = n ! := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [rowMultFactorialProd_def]
    have h0 : (rectDiagram 0 0).colLen 0 = 0 := by simp [colLen_rectDiagram]
    rw [h0, Finset.range_zero, Finset.image_empty, Finset.prod_empty, Nat.factorial_zero]
  · rw [rowMultFactorialProd_def, colLen_zero_rectDiagram hn]
    have himg : (Finset.range n).image (rectDiagram n n).rowLen = {n} := by
      ext k
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rw [rowLen_rectDiagram, ite_eq_left_iff.mpr fun h ↦ absurd hi h]
      · rintro rfl
        refine ⟨0, hn, ?_⟩
        rw [rowLen_rectDiagram, ite_eq_left_iff.mpr fun h ↦ absurd hn h]
    have hmult : (rectDiagram n n).rowMult n = n := by
      rw [YoungDiagram.rowMult_def, colLen_zero_rectDiagram hn]
      have hfilt : ((Finset.range n).filter fun i ↦ (rectDiagram n n).rowLen i = n) =
          Finset.range n := by
        refine Finset.filter_true_of_mem fun i hi ↦ ?_
        rw [rowLen_rectDiagram, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hi) h]
      rw [hfilt, Finset.card_range]
    rw [himg, Finset.prod_singleton, hmult]

/-- Type of permutations of the non-empty row indices `Fin (lam.colLen 0)` preserving row length. -/
abbrev RowStab (lam : YoungDiagram) : Type :=
  {σ : Equiv.Perm (Fin (lam.colLen 0)) // ∀ i, lam.rowLen (σ i).val = lam.rowLen i.val}

/-- Type of permutations of the non-empty column indices `Fin (lam.rowLen 0)` preserving column
length. -/
abbrev ColStab (lam : YoungDiagram) : Type :=
  {τ : Equiv.Perm (Fin (lam.rowLen 0)) // ∀ j, lam.colLen (τ j).val = lam.colLen j.val}

private def equivPermPreserving {α : Type*} [Fintype α] (f : α → ℕ) :
    {σ : Equiv.Perm α // ∀ a, f (σ a) = f a} ≃
      (∀ k : Finset.univ.image f, Equiv.Perm {a : α // f a = k.val}) where
  toFun σ k :=
    { toFun := fun x ↦ ⟨σ.1 x.1, (σ.2 x.1).trans x.2⟩
      invFun := fun x ↦
        ⟨σ.1.symm x.1, by
          have h := σ.2 (σ.1.symm x.1)
          rw [Equiv.apply_symm_apply] at h
          exact h.symm.trans x.2⟩
      left_inv := fun x ↦ Subtype.ext (σ.1.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (σ.1.apply_symm_apply x.1) }
  invFun π := by
    let g : α → α := fun a ↦
      (π ⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩ ⟨a, rfl⟩).1
    let gInv : α → α := fun a ↦
      ((π ⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩).symm ⟨a, rfl⟩).1
    have hg : ∀ (k : Finset.univ.image f) (x : α) (hx : f x = k.val),
        g x = (π k ⟨x, hx⟩).1 := by
      rintro ⟨kv, hkv⟩ x hx
      dsimp at hx
      subst hx
      rfl
    have hgInv : ∀ (k : Finset.univ.image f) (x : α) (hx : f x = k.val),
        gInv x = ((π k).symm ⟨x, hx⟩).1 := by
      rintro ⟨kv, hkv⟩ x hx
      dsimp at hx
      subst hx
      rfl
    refine ⟨{ toFun := g, invFun := gInv, left_inv := fun a ↦ ?_, right_inv := fun a ↦ ?_ },
      fun a ↦ (π ⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩ ⟨a, rfl⟩).2⟩
    · let ka : Finset.univ.image f := ⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩
      let y := π ka ⟨a, rfl⟩
      rw [show g a = y.1 from rfl, hgInv ka y.1 y.2]
      exact congrArg Subtype.val ((π ka).symm_apply_apply ⟨a, rfl⟩)
    · let ka : Finset.univ.image f := ⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩
      let z := (π ka).symm ⟨a, rfl⟩
      rw [show gInv a = z.1 from rfl, hg ka z.1 z.2]
      exact congrArg Subtype.val ((π ka).apply_symm_apply ⟨a, rfl⟩)
  left_inv σ := Subtype.ext (Equiv.ext fun _ ↦ rfl)
  right_inv π := by
    funext ⟨kv, hkv⟩
    ext ⟨x, hx⟩
    dsimp only at hx ⊢
    subst hx
    rfl

private theorem equivPermPreserving_symm_apply {α : Type*} [Fintype α] (f : α → ℕ)
    (π : ∀ k : Finset.univ.image f, Equiv.Perm {a : α // f a = k.val})
    (k : Finset.univ.image f) (x : {a : α // f a = k.val}) :
    ((equivPermPreserving f).symm π).1 x.1 = (π k x).1 := by
  rcases k with ⟨kv, hkv⟩
  rcases x with ⟨xv, hxv⟩
  dsimp only at hxv
  subst hxv
  rfl

private theorem card_perm_preserving {n : ℕ} (f : Fin n → ℕ) :
    Fintype.card {σ : Equiv.Perm (Fin n) // ∀ i, f (σ i) = f i} =
      ∏ k ∈ Finset.univ.image f, (Finset.univ.filter fun i : Fin n ↦ f i = k).card ! := by
  rw [Fintype.card_congr (equivPermPreserving f), Fintype.card_pi]
  simp_rw [Fintype.card_perm, Fintype.card_subtype]
  exact Finset.prod_coe_sort (Finset.univ.image f)
    (fun k ↦ (Finset.univ.filter fun i : Fin n ↦ f i = k).card !)

/-- The number of row-length-preserving permutations of the rows of `lam` equals
`rowMultFactorialProd lam`. -/
theorem card_rowStab (lam : YoungDiagram) :
    Fintype.card (RowStab lam) = rowMultFactorialProd lam := by
  rw [card_perm_preserving (fun i : Fin (lam.colLen 0) ↦ lam.rowLen i.val),
    rowMultFactorialProd_def]
  have himg : (Finset.univ.image fun i : Fin (lam.colLen 0) ↦ lam.rowLen i.val) =
      (Finset.range (lam.colLen 0)).image lam.rowLen := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.val, i.isLt, hi⟩, fun ⟨i, hi, h⟩ ↦ ⟨⟨i, hi⟩, h⟩⟩
  rw [himg]
  refine Finset.prod_congr rfl fun k _ ↦ congrArg Nat.factorial ?_
  rw [YoungDiagram.rowMult_def]
  refine Finset.card_bij (fun i _ ↦ i.val)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, (Finset.mem_filter.mp hi).2⟩)
    (fun i₁ _ i₂ _ h ↦ Fin.ext h)
    (fun i hi ↦ ⟨⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩)

/-- The number of column-length-preserving permutations of the columns of `lam` equals
`rowMultFactorialProd lam.transpose`. -/
theorem card_colStab (lam : YoungDiagram) :
    Fintype.card (ColStab lam) = rowMultFactorialProd lam.transpose := by
  rw [card_perm_preserving (fun j : Fin (lam.rowLen 0) ↦ lam.colLen j.val),
    rowMultFactorialProd_def, YoungDiagram.colLen_transpose]
  have himg : (Finset.univ.image fun j : Fin (lam.rowLen 0) ↦ lam.colLen j.val) =
      (Finset.range (lam.rowLen 0)).image lam.transpose.rowLen := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range,
      YoungDiagram.rowLen_transpose]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.val, j.isLt, hj⟩, fun ⟨j, hj, h⟩ ↦ ⟨⟨j, hj⟩, h⟩⟩
  rw [himg]
  refine Finset.prod_congr rfl fun k _ ↦ congrArg Nat.factorial ?_
  rw [YoungDiagram.rowMult_def, YoungDiagram.colLen_transpose]
  refine Finset.card_bij (fun j _ ↦ j.val)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt, by
      rw [YoungDiagram.rowLen_transpose]; exact (Finset.mem_filter.mp hj).2⟩)
    (fun j₁ _ j₂ _ h ↦ Fin.ext h)
    (fun j hj ↦ ⟨⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h2 := (Finset.mem_filter.mp hj).2
        rwa [YoungDiagram.rowLen_transpose] at h2⟩, rfl⟩)

/-! ### Fiber-Sorting Permutations and Free Action on Latin Tableaux -/

private def IsFiberSorted {n : ℕ} (f v : Fin n → ℕ) : Prop :=
  ∀ a b : Fin n, a < b → f a = f b → v a < v b

private theorem perm_eq_refl_of_strictMono {α : Type*} [Finite α] [LinearOrder α]
    (τ : Equiv.Perm α) (hτ : StrictMono τ) : τ = Equiv.refl α := by
  let _ := Fintype.ofFinite α
  ext x
  change τ x = x
  by_contra hne
  let bad : Finset α := Finset.univ.filter fun y ↦ τ y ≠ y
  have hbad_ne : bad.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩⟩
  let m : α := bad.min' hbad_ne
  have hm_mem : m ∈ bad := Finset.min'_mem bad hbad_ne
  have hm_ne : τ m ≠ m := (Finset.mem_filter.mp hm_mem).2
  rcases lt_trichotomy (τ m) m with hlt | heq | hgt
  · have hfix : τ (τ m) = τ m := by
      by_contra hne'
      have hmem' : τ m ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩
      exact not_le.mpr hlt (Finset.min'_le bad (τ m) hmem')
    exact hm_ne (τ.injective hfix)
  · exact hm_ne heq
  · have hsymm_lt : τ.symm m < m := by
      by_contra hge
      have hle : τ m ≤ τ (τ.symm m) := hτ.monotone (not_lt.mp hge)
      rw [τ.apply_symm_apply] at hle
      exact absurd hgt (not_lt.mpr hle)
    have hfix : τ (τ.symm m) = τ.symm m := by
      by_contra hne'
      have hmem' : τ.symm m ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩
      exact not_le.mpr hsymm_lt (Finset.min'_le bad (τ.symm m) hmem')
    rw [τ.apply_symm_apply] at hfix
    exact (ne_of_lt hsymm_lt) hfix.symm

private theorem eq_refl_of_isFiberSorted {n : ℕ} {f v : Fin n → ℕ}
    (hv : IsFiberSorted f v)
    (σ : {σ : Equiv.Perm (Fin n) // ∀ i, f (σ i) = f i})
    (hσ : IsFiberSorted f (fun i ↦ v (σ.1 i))) :
    σ.1 = Equiv.refl (Fin n) := by
  have hfib : equivPermPreserving f σ = fun _ ↦ Equiv.refl _ := by
    funext k
    refine perm_eq_refl_of_strictMono _ fun a b hab ↦ ?_
    have hv_mono : StrictMono (fun x : {i : Fin n // f i = k.val} ↦ v x.1) :=
      fun x y hxy ↦ hv x.1 y.1 hxy (x.2.trans y.2.symm)
    have hlt_v : v (σ.1 a.1) < v (σ.1 b.1) :=
      hσ a.1 b.1 hab (a.2.trans b.2.symm)
    exact hv_mono.lt_iff_lt.mp hlt_v
  have h1 : σ = (equivPermPreserving f).symm (fun _ ↦ Equiv.refl _) :=
    (equivPermPreserving f).eq_symm_apply.mpr hfib
  have hrefl : equivPermPreserving f ⟨Equiv.refl (Fin n), fun _ ↦ rfl⟩ =
      fun _ ↦ Equiv.refl _ := by
    funext k; ext x; rfl
  have h2 : (⟨Equiv.refl (Fin n), fun _ ↦ rfl⟩ :
      {σ : Equiv.Perm (Fin n) // ∀ i, f (σ i) = f i}) =
      (equivPermPreserving f).symm (fun _ ↦ Equiv.refl _) :=
    (equivPermPreserving f).eq_symm_apply.mpr hrefl
  exact congrArg Subtype.val (h1.trans h2.symm)

private noncomputable def fiberSortPerm {n : ℕ} (f v : Fin n → ℕ) (hv : Function.Injective v) :
    {σ : Equiv.Perm (Fin n) // ∀ i, f (σ i) = f i} :=
  (equivPermPreserving f).symm fun k ↦ by
    let F := {i : Fin n // f i = k.val}
    let S : Finset ℕ := (Finset.univ : Finset F).image fun x ↦ v x.1
    have hinjF : Function.Injective (fun x : F ↦ v x.1) :=
      fun x y hxy ↦ Subtype.ext (hv hxy)
    have hcardS : S.card = Fintype.card F := by
      rw [Finset.card_image_of_injective _ hinjF, Finset.card_univ]
    let eVal : F ≃ S :=
      Equiv.ofBijective
        (fun x ↦ ⟨v x.1, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun x y hxy ↦ hinjF (congrArg Subtype.val hxy), by rw [Fintype.card_coe, hcardS]⟩)
    let oUniv : Fin (Fintype.card F) ≃o (Finset.univ : Finset F) :=
      (Finset.univ : Finset F).orderIsoOfFin Finset.card_univ
    let oF : Fin (Fintype.card F) ≃o F :=
      oUniv.trans
        { toFun := Subtype.val
          invFun := fun x ↦ ⟨x, Finset.mem_univ x⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl }
    let oS : Fin (Fintype.card F) ≃o S := S.orderIsoOfFin hcardS
    exact oF.toEquiv.symm.trans (oS.toEquiv.trans eVal.symm)

private theorem isFiberSorted_fiberSortPerm {n : ℕ} (f v : Fin n → ℕ)
    (hv : Function.Injective v) :
    IsFiberSorted f (fun i ↦ v ((fiberSortPerm f v hv).1 i)) := by
  intro a b hab hfab
  let k : Finset.univ.image f := ⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩
  let F := {i : Fin n // f i = k.val}
  let xa : F := ⟨a, rfl⟩
  let xb : F := ⟨b, hfab.symm⟩
  have hxlt : xa < xb := hab
  dsimp only
  change v ((fiberSortPerm f v hv).1 xa.1) < v ((fiberSortPerm f v hv).1 xb.1)
  rw [fiberSortPerm, equivPermPreserving_symm_apply f _ k xa,
    equivPermPreserving_symm_apply f _ k xb]
  let S : Finset ℕ := (Finset.univ : Finset F).image fun x ↦ v x.1
  have hinjF : Function.Injective (fun x : F ↦ v x.1) :=
    fun x y hxy ↦ Subtype.ext (hv hxy)
  have hcardS : S.card = Fintype.card F := by
    rw [Finset.card_image_of_injective _ hinjF, Finset.card_univ]
  let eVal : F ≃ S :=
    Equiv.ofBijective
      (fun x ↦ ⟨v x.1, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun x y hxy ↦ hinjF (congrArg Subtype.val hxy), by rw [Fintype.card_coe, hcardS]⟩)
  let oUniv : Fin (Fintype.card F) ≃o (Finset.univ : Finset F) :=
    (Finset.univ : Finset F).orderIsoOfFin Finset.card_univ
  let oF : Fin (Fintype.card F) ≃o F :=
    oUniv.trans
      { toFun := Subtype.val
        invFun := fun x ↦ ⟨x, Finset.mem_univ x⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
  let oS : Fin (Fintype.card F) ≃o S := S.orderIsoOfFin hcardS
  have heVal_val : ∀ y : S, v (eVal.symm y).1 = y.1 := fun y ↦
    congrArg Subtype.val (eVal.apply_symm_apply y)
  change v (eVal.symm (oS (oF.symm xa))).1 < v (eVal.symm (oS (oF.symm xb))).1
  rw [heVal_val, heVal_val]
  exact oS.strictMono (oF.symm.strictMono hxlt)

/-- Permute the rows of a Latin tableau `T : LatinTableau lam` along a row-length-preserving
permutation `σ : RowStab lam`. -/
@[expose] def permRowsTableau {lam : YoungDiagram} (T : LatinTableau lam) (σ : RowStab lam) :
    LatinTableau lam :=
  LatinTableau.mkOfRowIcc
    (fun i j ↦ if hi : i < lam.colLen 0 then T.val (σ.1 ⟨i, hi⟩).val j else 0)
    (fun i j hij ↦ by
      by_cases hi : i < lam.colLen 0
      · simp only [hi, ↓reduceDIte]
        refine T.val_eq_zero_of_notMem _ _ fun hm ↦ hij ?_
        rw [YoungDiagram.mem_iff_lt_rowLen, ← σ.2 ⟨i, hi⟩]
        exact YoungDiagram.mem_iff_lt_rowLen.mp hm
      · simp [hi])
    (fun i j hij ↦ by
      have hi : i < lam.colLen 0 := YoungDiagram.lt_colLen_zero_of_mem hij
      simp only [hi, ↓reduceDIte]
      have hm : ((σ.1 ⟨i, hi⟩).val, j) ∈ lam := by
        rw [YoungDiagram.mem_iff_lt_rowLen, σ.2 ⟨i, hi⟩]
        exact YoungDiagram.mem_iff_lt_rowLen.mp hij
      simpa [σ.2 ⟨i, hi⟩] using T.val_mem_Icc_rowLen hm)
    (fun i j₁ hj₁ j₂ hj₂ heq ↦ by
      have hi : i < lam.colLen 0 := YoungDiagram.lt_colLen_zero_of_mem hj₁
      simp only [hi, ↓reduceDIte] at heq
      have hm₁ : ((σ.1 ⟨i, hi⟩).val, j₁) ∈ lam := by
        rw [YoungDiagram.mem_iff_lt_rowLen, σ.2 ⟨i, hi⟩]
        exact YoungDiagram.mem_iff_lt_rowLen.mp hj₁
      have hm₂ : ((σ.1 ⟨i, hi⟩).val, j₂) ∈ lam := by
        rw [YoungDiagram.mem_iff_lt_rowLen, σ.2 ⟨i, hi⟩]
        exact YoungDiagram.mem_iff_lt_rowLen.mp hj₂
      exact T.row_injOn _ hm₁ hm₂ heq)
    (fun j i₁ hi₁ i₂ hi₂ heq ↦ by
      have h₁ : i₁ < lam.colLen 0 := YoungDiagram.lt_colLen_zero_of_mem hi₁
      have h₂ : i₂ < lam.colLen 0 := YoungDiagram.lt_colLen_zero_of_mem hi₂
      simp only [h₁, h₂, ↓reduceDIte] at heq
      have hm₁ : ((σ.1 ⟨i₁, h₁⟩).val, j) ∈ lam := by
        rw [YoungDiagram.mem_iff_lt_rowLen, σ.2 ⟨i₁, h₁⟩]
        exact YoungDiagram.mem_iff_lt_rowLen.mp hi₁
      have hm₂ : ((σ.1 ⟨i₂, h₂⟩).val, j) ∈ lam := by
        rw [YoungDiagram.mem_iff_lt_rowLen, σ.2 ⟨i₂, h₂⟩]
        exact YoungDiagram.mem_iff_lt_rowLen.mp hi₂
      have hfin : σ.1 ⟨i₁, h₁⟩ = σ.1 ⟨i₂, h₂⟩ := Fin.ext (T.col_injOn j hm₁ hm₂ heq)
      exact congrArg Fin.val (σ.1.injective hfin))

/-- Entrywise evaluation of `permRowsTableau`. -/
@[simp]
theorem permRowsTableau_val {lam : YoungDiagram} (T : LatinTableau lam) (σ : RowStab lam)
    (i j : ℕ) :
    (permRowsTableau T σ).val i j =
      if hi : i < lam.colLen 0 then T.val (σ.1 ⟨i, hi⟩).val j else 0 :=
  LatinTableau.mkOfRowIcc_val _ _ _ _ _ i j

/-- Permute the columns of a Latin tableau `T : LatinTableau lam` along a column-length-preserving
permutation `τ : ColStab lam`. -/
@[expose] def permColsTableau {lam : YoungDiagram} (T : LatinTableau lam) (τ : ColStab lam) :
    LatinTableau lam :=
  LatinTableau.mkOfRowIcc
    (fun i j ↦ if hj : j < lam.rowLen 0 then T.val i (τ.1 ⟨j, hj⟩).val else 0)
    (fun i j hij ↦ by
      by_cases hj : j < lam.rowLen 0
      · simp only [hj, ↓reduceDIte]
        refine T.val_eq_zero_of_notMem _ _ fun hm ↦ hij ?_
        rw [YoungDiagram.mem_iff_lt_colLen, ← τ.2 ⟨j, hj⟩]
        exact YoungDiagram.mem_iff_lt_colLen.mp hm
      · simp [hj])
    (fun i j hij ↦ by
      have hj : j < lam.rowLen 0 :=
        (YoungDiagram.mem_iff_lt_rowLen.mp hij).trans_le (lam.rowLen_anti 0 i i.zero_le)
      simp only [hj, ↓reduceDIte]
      have hm : (i, (τ.1 ⟨j, hj⟩).val) ∈ lam := by
        rw [YoungDiagram.mem_iff_lt_colLen, τ.2 ⟨j, hj⟩]
        exact YoungDiagram.mem_iff_lt_colLen.mp hij
      exact T.val_mem_Icc_rowLen hm)
    (fun i j₁ hj₁ j₂ hj₂ heq ↦ by
      have h₁ : j₁ < lam.rowLen 0 :=
        (YoungDiagram.mem_iff_lt_rowLen.mp hj₁).trans_le (lam.rowLen_anti 0 i i.zero_le)
      have h₂ : j₂ < lam.rowLen 0 :=
        (YoungDiagram.mem_iff_lt_rowLen.mp hj₂).trans_le (lam.rowLen_anti 0 i i.zero_le)
      simp only [h₁, h₂, ↓reduceDIte] at heq
      have hm₁ : (i, (τ.1 ⟨j₁, h₁⟩).val) ∈ lam := by
        rw [YoungDiagram.mem_iff_lt_colLen, τ.2 ⟨j₁, h₁⟩]
        exact YoungDiagram.mem_iff_lt_colLen.mp hj₁
      have hm₂ : (i, (τ.1 ⟨j₂, h₂⟩).val) ∈ lam := by
        rw [YoungDiagram.mem_iff_lt_colLen, τ.2 ⟨j₂, h₂⟩]
        exact YoungDiagram.mem_iff_lt_colLen.mp hj₂
      have hfin : τ.1 ⟨j₁, h₁⟩ = τ.1 ⟨j₂, h₂⟩ := Fin.ext (T.row_injOn i hm₁ hm₂ heq)
      exact congrArg Fin.val (τ.1.injective hfin))
    (fun j i₁ hi₁ i₂ hi₂ heq ↦ by
      have hj : j < lam.rowLen 0 :=
        (YoungDiagram.mem_iff_lt_rowLen.mp hi₁).trans_le (lam.rowLen_anti 0 i₁ i₁.zero_le)
      simp only [hj, ↓reduceDIte] at heq
      have hm₁ : (i₁, (τ.1 ⟨j, hj⟩).val) ∈ lam := by
        rw [YoungDiagram.mem_iff_lt_colLen, τ.2 ⟨j, hj⟩]
        exact YoungDiagram.mem_iff_lt_colLen.mp hi₁
      have hm₂ : (i₂, (τ.1 ⟨j, hj⟩).val) ∈ lam := by
        rw [YoungDiagram.mem_iff_lt_colLen, τ.2 ⟨j, hj⟩]
        exact YoungDiagram.mem_iff_lt_colLen.mp hi₂
      exact T.col_injOn _ hm₁ hm₂ heq)

/-- Entrywise evaluation of `permColsTableau`. -/
@[simp]
theorem permColsTableau_val {lam : YoungDiagram} (T : LatinTableau lam) (τ : ColStab lam)
    (i j : ℕ) :
    (permColsTableau T τ).val i j =
      if hj : j < lam.rowLen 0 then T.val i (τ.1 ⟨j, hj⟩).val else 0 :=
  LatinTableau.mkOfRowIcc_val _ _ _ _ _ i j

private def rowStabSymm {lam : YoungDiagram} (σ : RowStab lam) : RowStab lam :=
  ⟨σ.1.symm, fun i ↦ by simpa using (σ.2 (σ.1.symm i)).symm⟩

private def rowStabTrans {lam : YoungDiagram} (σ₁ σ₂ : RowStab lam) : RowStab lam :=
  ⟨σ₁.1.trans σ₂.1, fun i ↦ (σ₂.2 (σ₁.1 i)).trans (σ₁.2 i)⟩

private theorem permRows_permRows {lam : YoungDiagram} (T : LatinTableau lam)
    (σ₁ σ₂ : RowStab lam) :
    permRowsTableau (permRowsTableau T σ₁) σ₂ = permRowsTableau T (rowStabTrans σ₂ σ₁) := by
  ext i j
  by_cases hi : i < lam.colLen 0
  · have hi' : (σ₂.1 ⟨i, hi⟩).val < lam.colLen 0 := (σ₂.1 ⟨i, hi⟩).isLt
    simp [hi, hi', rowStabTrans]
  · simp [hi]

private theorem permRows_refl {lam : YoungDiagram} (T : LatinTableau lam) :
    permRowsTableau T ⟨Equiv.refl _, fun _ ↦ rfl⟩ = T := by
  ext i j
  by_cases hi : i < lam.colLen 0
  · simp [hi]
  · simp only [permRowsTableau_val, hi, ↓reduceDIte]
    exact (T.val_eq_zero_of_notMem i j fun hm ↦ hi (YoungDiagram.lt_colLen_zero_of_mem hm)).symm

private theorem permRows_symm {lam : YoungDiagram} (T : LatinTableau lam) (σ : RowStab lam) :
    permRowsTableau (permRowsTableau T σ) (rowStabSymm σ) = T := by
  rw [permRows_permRows]
  have htr : rowStabTrans (rowStabSymm σ) σ = ⟨Equiv.refl _, fun _ ↦ rfl⟩ :=
    Subtype.ext (Equiv.ext fun i ↦ σ.1.apply_symm_apply i)
  rw [htr, permRows_refl]

private theorem isRowReduced_iff_isFiberSorted {lam : YoungDiagram} (T : LatinTableau lam) :
    IsRowReduced T ↔
      IsFiberSorted (fun i : Fin (lam.colLen 0) ↦ lam.rowLen i.val)
        (fun i : Fin (lam.colLen 0) ↦ T.val i.val 0) := by
  rw [isRowReduced_iff, IsFiberSorted]
  constructor
  · intro h a b hab hrow
    exact h a.val b.val hab (YoungDiagram.mem_iff_lt_colLen.mpr b.isLt) hrow
  · intro h i₁ i₂ hlt hm hrow
    have hi₂ : i₂ < lam.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp hm
    exact h ⟨i₁, hlt.trans hi₂⟩ ⟨i₂, hi₂⟩ hlt hrow

private theorem firstCol_injective {lam : YoungDiagram} (T : LatinTableau lam) :
    Function.Injective (fun i : Fin (lam.colLen 0) ↦ T.val i.val 0) :=
  fun a b heq ↦ Fin.ext <| T.col_injOn 0
    (YoungDiagram.mem_iff_lt_colLen.mpr a.isLt)
    (YoungDiagram.mem_iff_lt_colLen.mpr b.isLt) heq

/-- Canonical equivalence between pairs `(R, σ)` of a row-reduced Latin tableau `R` and a
row-length-preserving permutation `σ : RowStab lam` and all `LatinTableau lam`. -/
noncomputable def rowReducedProdRowStabEquiv (lam : YoungDiagram) :
    {T : LatinTableau lam // IsRowReduced T} × RowStab lam ≃ LatinTableau lam where
  toFun p := permRowsTableau p.1.1 p.2
  invFun T :=
    let ρ := fiberSortPerm (fun i : Fin (lam.colLen 0) ↦ lam.rowLen i.val)
      (fun i : Fin (lam.colLen 0) ↦ T.val i.val 0) (firstCol_injective T)
    (⟨permRowsTableau T ρ, (isRowReduced_iff_isFiberSorted _).mpr <| by
        intro a b hab hrow
        simpa [a.isLt, b.isLt] using isFiberSorted_fiberSortPerm
          (fun i : Fin (lam.colLen 0) ↦ lam.rowLen i.val)
          (fun i : Fin (lam.colLen 0) ↦ T.val i.val 0) (firstCol_injective T) a b hab hrow⟩,
      rowStabSymm ρ)
  left_inv := by
    rintro ⟨⟨R, hR⟩, σ⟩
    dsimp only
    set T := permRowsTableau R σ
    set ρ := fiberSortPerm (fun i : Fin (lam.colLen 0) ↦ lam.rowLen i.val)
      (fun i : Fin (lam.colLen 0) ↦ T.val i.val 0) (firstCol_injective T)
    have hR'_red : IsRowReduced (permRowsTableau T ρ) :=
      (isRowReduced_iff_isFiberSorted _).mpr fun a b hab hrow ↦ by
        simpa [a.isLt, b.isLt] using isFiberSorted_fiberSortPerm
          (fun i : Fin (lam.colLen 0) ↦ lam.rowLen i.val)
          (fun i : Fin (lam.colLen 0) ↦ T.val i.val 0) (firstCol_injective T) a b hab hrow
    have hcomp : permRowsTableau T ρ = permRowsTableau R (rowStabTrans ρ σ) :=
      permRows_permRows R σ ρ
    have hτ_refl : (rowStabTrans ρ σ).1 = Equiv.refl _ := by
      refine eq_refl_of_isFiberSorted ((isRowReduced_iff_isFiberSorted R).mp hR)
        (rowStabTrans ρ σ) ?_
      have hred_comp : IsRowReduced (permRowsTableau R (rowStabTrans ρ σ)) := hcomp ▸ hR'_red
      intro a b hab hrow
      have h1 := (isRowReduced_iff_isFiberSorted _).mp hred_comp a b hab hrow
      simpa [a.isLt, b.isLt] using h1
    have hR_eq : permRowsTableau T ρ = R := by
      rw [hcomp]
      have hsub : rowStabTrans ρ σ = ⟨Equiv.refl _, fun _ ↦ rfl⟩ := Subtype.ext hτ_refl
      rw [hsub, permRows_refl]
    have hσ_eq : rowStabSymm ρ = σ := by
      refine Subtype.ext (Equiv.ext fun i ↦ ?_)
      have htr : σ.1 (ρ.1 (ρ.1.symm i)) = ρ.1.symm i := by
        simpa [rowStabTrans] using DFunLike.congr_fun hτ_refl (ρ.1.symm i)
      rw [Equiv.apply_symm_apply] at htr
      exact htr.symm
    exact Prod.ext (Subtype.ext hR_eq) hσ_eq
  right_inv T := permRows_symm T _

private def colStabSymm {lam : YoungDiagram} (τ : ColStab lam) : ColStab lam :=
  ⟨τ.1.symm, fun j ↦ by simpa using (τ.2 (τ.1.symm j)).symm⟩

private def colStabTrans {lam : YoungDiagram} (τ₁ τ₂ : ColStab lam) : ColStab lam :=
  ⟨τ₁.1.trans τ₂.1, fun j ↦ (τ₂.2 (τ₁.1 j)).trans (τ₁.2 j)⟩

private theorem permCols_permCols {lam : YoungDiagram} (T : LatinTableau lam)
    (τ₁ τ₂ : ColStab lam) :
    permColsTableau (permColsTableau T τ₁) τ₂ = permColsTableau T (colStabTrans τ₂ τ₁) := by
  ext i j
  by_cases hj : j < lam.rowLen 0
  · have hj' : (τ₂.1 ⟨j, hj⟩).val < lam.rowLen 0 := (τ₂.1 ⟨j, hj⟩).isLt
    simp [hj, hj', colStabTrans]
  · simp [hj]

private theorem permCols_refl {lam : YoungDiagram} (T : LatinTableau lam) :
    permColsTableau T ⟨Equiv.refl _, fun _ ↦ rfl⟩ = T := by
  ext i j
  by_cases hj : j < lam.rowLen 0
  · simp [hj]
  · simp only [permColsTableau_val, hj, ↓reduceDIte]
    refine (T.val_eq_zero_of_notMem i j fun hm ↦ hj ?_).symm
    exact (YoungDiagram.mem_iff_lt_rowLen.mp hm).trans_le (lam.rowLen_anti 0 i i.zero_le)

private theorem permCols_symm {lam : YoungDiagram} (T : LatinTableau lam) (τ : ColStab lam) :
    permColsTableau (permColsTableau T τ) (colStabSymm τ) = T := by
  rw [permCols_permCols]
  have htr : colStabTrans (colStabSymm τ) τ = ⟨Equiv.refl _, fun _ ↦ rfl⟩ :=
    Subtype.ext (Equiv.ext fun j ↦ τ.1.apply_symm_apply j)
  rw [htr, permCols_refl]

private theorem isColReduced_iff_isFiberSorted {lam : YoungDiagram} (T : LatinTableau lam) :
    IsColReduced T ↔
      IsFiberSorted (fun j : Fin (lam.rowLen 0) ↦ lam.colLen j.val)
        (fun j : Fin (lam.rowLen 0) ↦ T.val 0 j.val) := by
  rw [isColReduced_iff, IsFiberSorted]
  constructor
  · intro h a b hab hcol
    exact h a.val b.val hab (YoungDiagram.mem_iff_lt_rowLen.mpr b.isLt) hcol
  · intro h j₁ j₂ hlt hm hcol
    have hj₂ : j₂ < lam.rowLen 0 := YoungDiagram.mem_iff_lt_rowLen.mp hm
    exact h ⟨j₁, hlt.trans hj₂⟩ ⟨j₂, hj₂⟩ hlt hcol

private theorem firstRow_injective {lam : YoungDiagram} (T : LatinTableau lam) :
    Function.Injective (fun j : Fin (lam.rowLen 0) ↦ T.val 0 j.val) :=
  fun a b heq ↦ Fin.ext <| T.row_injOn 0
    (YoungDiagram.mem_iff_lt_rowLen.mpr a.isLt)
    (YoungDiagram.mem_iff_lt_rowLen.mpr b.isLt) heq

/-- Canonical equivalence between pairs `(R, τ)` of a column-reduced Latin tableau `R` and a
column-length-preserving permutation `τ : ColStab lam` and all `LatinTableau lam`. -/
noncomputable def colReducedProdColStabEquiv (lam : YoungDiagram) :
    {T : LatinTableau lam // IsColReduced T} × ColStab lam ≃ LatinTableau lam where
  toFun p := permColsTableau p.1.1 p.2
  invFun T :=
    let ρ := fiberSortPerm (fun j : Fin (lam.rowLen 0) ↦ lam.colLen j.val)
      (fun j : Fin (lam.rowLen 0) ↦ T.val 0 j.val) (firstRow_injective T)
    (⟨permColsTableau T ρ, (isColReduced_iff_isFiberSorted _).mpr <| by
        intro a b hab hcol
        simpa [a.isLt, b.isLt] using isFiberSorted_fiberSortPerm
          (fun j : Fin (lam.rowLen 0) ↦ lam.colLen j.val)
          (fun j : Fin (lam.rowLen 0) ↦ T.val 0 j.val) (firstRow_injective T) a b hab hcol⟩,
      colStabSymm ρ)
  left_inv := by
    rintro ⟨⟨R, hR⟩, τ⟩
    dsimp only
    set T := permColsTableau R τ
    set ρ := fiberSortPerm (fun j : Fin (lam.rowLen 0) ↦ lam.colLen j.val)
      (fun j : Fin (lam.rowLen 0) ↦ T.val 0 j.val) (firstRow_injective T)
    have hR'_red : IsColReduced (permColsTableau T ρ) :=
      (isColReduced_iff_isFiberSorted _).mpr fun a b hab hcol ↦ by
        simpa [a.isLt, b.isLt] using isFiberSorted_fiberSortPerm
          (fun j : Fin (lam.rowLen 0) ↦ lam.colLen j.val)
          (fun j : Fin (lam.rowLen 0) ↦ T.val 0 j.val) (firstRow_injective T) a b hab hcol
    have hcomp : permColsTableau T ρ = permColsTableau R (colStabTrans ρ τ) :=
      permCols_permCols R τ ρ
    have hτ_refl : (colStabTrans ρ τ).1 = Equiv.refl _ := by
      refine eq_refl_of_isFiberSorted ((isColReduced_iff_isFiberSorted R).mp hR)
        (colStabTrans ρ τ) ?_
      have hred_comp : IsColReduced (permColsTableau R (colStabTrans ρ τ)) := hcomp ▸ hR'_red
      intro a b hab hcol
      have h1 := (isColReduced_iff_isFiberSorted _).mp hred_comp a b hab hcol
      simpa [a.isLt, b.isLt] using h1
    have hR_eq : permColsTableau T ρ = R := by
      rw [hcomp]
      have hsub : colStabTrans ρ τ = ⟨Equiv.refl _, fun _ ↦ rfl⟩ := Subtype.ext hτ_refl
      rw [hsub, permCols_refl]
    have hτ_eq : colStabSymm ρ = τ := by
      refine Subtype.ext (Equiv.ext fun j ↦ ?_)
      have htr : τ.1 (ρ.1 (ρ.1.symm j)) = ρ.1.symm j := by
        simpa [colStabTrans] using DFunLike.congr_fun hτ_refl (ρ.1.symm j)
      rw [Equiv.apply_symm_apply] at htr
      exact htr.symm
    exact Prod.ext (Subtype.ext hR_eq) hτ_eq
  right_inv T := permCols_symm T _

/-- The number of Latin tableaux of shape `lam` equals the product of the column-multiplicity
factorials `rowMultFactorialProd lam.transpose` and `colReducedLtCount lam`. -/
theorem ltCount_eq_colReducedLtCount_mul (lam : YoungDiagram) :
    ltCount lam = rowMultFactorialProd lam.transpose * colReducedLtCount lam := by
  rw [ltCount_def, ← Fintype.card_congr (colReducedProdColStabEquiv lam), Fintype.card_prod,
    card_colStab, ← colReducedLtCount_def, mul_comm]

/-- The number of Latin tableaux of shape `lam` equals the product of the row-multiplicity
factorials `rowMultFactorialProd lam` and `rowReducedLtCount lam`. -/
theorem ltCount_eq_rowReducedLtCount_mul (lam : YoungDiagram) :
    ltCount lam = rowMultFactorialProd lam * rowReducedLtCount lam := by
  rw [ltCount_def, ← Fintype.card_congr (rowReducedProdRowStabEquiv lam), Fintype.card_prod,
    card_rowStab, ← rowReducedLtCount_def, mul_comm]

/-- Equality between the column-reduced and row-reduced multiplicity-factorial products for any
Young diagram `lam`. -/
theorem colReduced_mul_eq_rowReduced_mul (lam : YoungDiagram) :
    rowMultFactorialProd lam.transpose * colReducedLtCount lam =
      rowMultFactorialProd lam * rowReducedLtCount lam := by
  rw [← ltCount_eq_colReducedLtCount_mul, ← ltCount_eq_rowReducedLtCount_mul]

/-! ### Enumeration of Latin Squares of Order Three (Example 1.1) -/

private def colRedThreeZero : LatinTableau (rectDiagram 3 3) :=
  (latinTableauRectSquareEquiv 3).symm (LatinSquare.add (Fin 3))

private def colRedThreeOne : LatinTableau (rectDiagram 3 3) :=
  (latinTableauRectSquareEquiv 3).symm
    ((LatinSquare.add (Fin 3)).isotopicMap (Equiv.swap 1 2) (Equiv.refl _) (Equiv.refl _))

private theorem colRedThreeZero_val {i j : ℕ} (hi : i < 3) (hj : j < 3) :
    colRedThreeZero.val i j = (i + j) % 3 + 1 := by
  rw [colRedThreeZero, latinTableauRectSquareEquiv_symm_apply_val,
    dite_eq_left ⟨hi, hj⟩]
  simp [Fin.val_add]

private theorem colRedThreeOne_val {i j : ℕ} (hi : i < 3) (hj : j < 3) :
    colRedThreeOne.val i j =
      ((if i = 0 then 0 else if i = 1 then 2 else 1) + j) % 3 + 1 := by
  rw [colRedThreeOne, latinTableauRectSquareEquiv_symm_apply_val,
    dite_eq_left ⟨hi, hj⟩]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · simp [Equiv.swap_apply_def, Nat.mod_eq_of_lt hj]
  · simp [Fin.val_add]
  · simp [Fin.val_add]

private theorem isColReduced_colRedThreeZero : IsColReduced colRedThreeZero := by
  rw [isColReduced_iff]
  intro j₁ j₂ hlt hm _
  have hj₂ : j₂ < 3 := by
    simpa [rowLen_rectDiagram] using YoungDiagram.mem_iff_lt_rowLen.mp hm
  have hj₁ : j₁ < 3 := hlt.trans hj₂
  rw [colRedThreeZero_val (by omega) hj₁, colRedThreeZero_val (by omega) hj₂]
  interval_cases j₁ <;> interval_cases j₂ <;> decide

private theorem isColReduced_colRedThreeOne : IsColReduced colRedThreeOne := by
  rw [isColReduced_iff]
  intro j₁ j₂ hlt hm _
  have hj₂ : j₂ < 3 := by
    simpa [rowLen_rectDiagram] using YoungDiagram.mem_iff_lt_rowLen.mp hm
  have hj₁ : j₁ < 3 := hlt.trans hj₂
  rw [colRedThreeOne_val (by omega) hj₁, colRedThreeOne_val (by omega) hj₂]
  interval_cases j₁ <;> interval_cases j₂ <;> decide

private theorem eq_colRedThree_of_isColReduced (T : LatinTableau (rectDiagram 3 3))
    (hT : IsColReduced T) :
    (T.val 1 0 = 2 ∧ T = colRedThreeZero) ∨ (T.val 1 0 ≠ 2 ∧ T = colRedThreeOne) := by
  have hm : ∀ i < 3, ∀ j < 3, (i, j) ∈ rectDiagram 3 3 :=
    fun i hi j hj ↦ mem_rectDiagram_iff.mpr ⟨hi, hj⟩
  have hbnd : ∀ i < 3, ∀ j < 3, 1 ≤ T.val i j ∧ T.val i j ≤ 3 := fun i hi j hj ↦ by
    have hIcc := T.val_mem_Icc_rowLen (hm i hi j hj)
    rw [rowLen_rectDiagram, ite_eq_left_iff.mpr fun h ↦ absurd hi h] at hIcc
    exact Finset.mem_Icc.mp hIcc
  have hb00 := hbnd 0 (by omega) 0 (by omega)
  have hb01 := hbnd 0 (by omega) 1 (by omega)
  have hb02 := hbnd 0 (by omega) 2 (by omega)
  have hb10 := hbnd 1 (by omega) 0 (by omega)
  have hb11 := hbnd 1 (by omega) 1 (by omega)
  have hb12 := hbnd 1 (by omega) 2 (by omega)
  have hb20 := hbnd 2 (by omega) 0 (by omega)
  have hb21 := hbnd 2 (by omega) 1 (by omega)
  have hb22 := hbnd 2 (by omega) 2 (by omega)
  have hr01 : T.val 0 0 < T.val 0 1 := hT 0 1 (by omega) (hm 0 (by omega) 1 (by omega))
    (by simp [colLen_rectDiagram])
  have hr12 : T.val 0 1 < T.val 0 2 := hT 1 2 (by omega) (hm 0 (by omega) 2 (by omega))
    (by simp [colLen_rectDiagram])
  have hrow1_01 := T.row_ne (hm 1 (by omega) 0 (by omega)) (hm 1 (by omega) 1 (by omega)) (by omega)
  have hrow1_02 := T.row_ne (hm 1 (by omega) 0 (by omega)) (hm 1 (by omega) 2 (by omega)) (by omega)
  have hrow1_12 := T.row_ne (hm 1 (by omega) 1 (by omega)) (hm 1 (by omega) 2 (by omega)) (by omega)
  have hrow2_01 := T.row_ne (hm 2 (by omega) 0 (by omega)) (hm 2 (by omega) 1 (by omega)) (by omega)
  have hrow2_02 := T.row_ne (hm 2 (by omega) 0 (by omega)) (hm 2 (by omega) 2 (by omega)) (by omega)
  have hrow2_12 := T.row_ne (hm 2 (by omega) 1 (by omega)) (hm 2 (by omega) 2 (by omega)) (by omega)
  have hcol0_01 := T.col_ne (hm 0 (by omega) 0 (by omega)) (hm 1 (by omega) 0 (by omega)) (by omega)
  have hcol0_02 := T.col_ne (hm 0 (by omega) 0 (by omega)) (hm 2 (by omega) 0 (by omega)) (by omega)
  have hcol0_12 := T.col_ne (hm 1 (by omega) 0 (by omega)) (hm 2 (by omega) 0 (by omega)) (by omega)
  have hcol1_01 := T.col_ne (hm 0 (by omega) 1 (by omega)) (hm 1 (by omega) 1 (by omega)) (by omega)
  have hcol1_02 := T.col_ne (hm 0 (by omega) 1 (by omega)) (hm 2 (by omega) 1 (by omega)) (by omega)
  have hcol1_12 := T.col_ne (hm 1 (by omega) 1 (by omega)) (hm 2 (by omega) 1 (by omega)) (by omega)
  have hcol2_01 := T.col_ne (hm 0 (by omega) 2 (by omega)) (hm 1 (by omega) 2 (by omega)) (by omega)
  have hcol2_02 := T.col_ne (hm 0 (by omega) 2 (by omega)) (hm 2 (by omega) 2 (by omega)) (by omega)
  have hcol2_12 := T.col_ne (hm 1 (by omega) 2 (by omega)) (hm 2 (by omega) 2 (by omega)) (by omega)
  by_cases h10 : T.val 1 0 = 2
  · refine Or.inl ⟨h10, ?_⟩
    ext i j
    by_cases hij : i < 3 ∧ j < 3
    · rcases hij with ⟨hi, hj⟩
      interval_cases i <;> interval_cases j <;>
        · rw [colRedThreeZero_val (by omega) (by omega)]
          omega
    · rw [T.val_eq_zero_of_notMem i j (mt mem_rectDiagram_iff.mp hij),
        colRedThreeZero.val_eq_zero_of_notMem i j (mt mem_rectDiagram_iff.mp hij)]
  · refine Or.inr ⟨h10, ?_⟩
    ext i j
    by_cases hij : i < 3 ∧ j < 3
    · rcases hij with ⟨hi, hj⟩
      interval_cases i <;> interval_cases j <;>
        · rw [colRedThreeOne_val (by omega) (by omega)]
          norm_num
          omega
    · rw [T.val_eq_zero_of_notMem i j (mt mem_rectDiagram_iff.mp hij),
        colRedThreeOne.val_eq_zero_of_notMem i j (mt mem_rectDiagram_iff.mp hij)]

/-- There are exactly `2` column-reduced Latin tableaux of square shape `3 × 3`. -/
theorem colReducedLtCount_rectDiagram_three :
    colReducedLtCount (rectDiagram 3 3) = 2 := by
  rw [colReducedLtCount_def]
  let e : {T : LatinTableau (rectDiagram 3 3) // IsColReduced T} ≃ Bool :=
    { toFun := fun T ↦ decide (T.1.val 1 0 = 2)
      invFun := fun b ↦
        if b then ⟨colRedThreeZero, isColReduced_colRedThreeZero⟩
        else ⟨colRedThreeOne, isColReduced_colRedThreeOne⟩
      left_inv := fun ⟨T, hT⟩ ↦ by
        rcases eq_colRedThree_of_isColReduced T hT with ⟨h2, rfl⟩ | ⟨hne2, rfl⟩
        · simp [h2]
        · simp [hne2]
      right_inv := fun b ↦ by
        cases b
        · simp [colRedThreeOne_val]
        · simp [colRedThreeZero_val] }
  rw [Fintype.card_congr e, Fintype.card_bool]

/-- There are exactly `12` Latin tableaux on the `3 × 3` square Young diagram `rectDiagram 3 3`. -/
theorem ltCount_rectDiagram_three : ltCount (rectDiagram 3 3) = 12 := by
  rw [ltCount_eq_colReducedLtCount_mul, transpose_rectDiagram, rowMultFactorialProd_rectDiagram,
    colReducedLtCount_rectDiagram_three]
  decide

/-- There are exactly `2` row-reduced Latin tableaux of square shape `3 × 3`. -/
theorem rowReducedLtCount_rectDiagram_three :
    rowReducedLtCount (rectDiagram 3 3) = 2 := by
  have h := ltCount_eq_rowReducedLtCount_mul (rectDiagram 3 3)
  rw [ltCount_rectDiagram_three, rowMultFactorialProd_rectDiagram] at h
  have hfact : (3 : ℕ)! = 6 := by decide
  rw [hfact] at h
  omega

/-- There are exactly `12` bundled Latin squares of order `3` on `Fin 3`. -/
theorem natCard_latinSquare_fin_three : Nat.card (LatinSquare (Fin 3)) = 12 := by
  rw [← ltCount_rectDiagram_eq_natCard_latinSquare, ltCount_rectDiagram_three]

end Papers.arxiv_2610_29291
