module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aled Williams, "Measuring Sudoku
   Difficulty: Formulation, Propagation and Uniqueness Certification", arXiv:2610.37411,
   https://arxiv.org/abs/2610.37411. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37411.SudokuDefs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coloured Incidence Graph and Sudoku Symmetries

Formalization of the coloured incidence graph symmetry characterization in Appendix B.2
(`app:symmetry`) of Williams (`arXiv:2610.37411`).

## Main declarations

- `LineVertex`, `IncidenceVertex`, `cellVertex`, `lineVertex`, `rowVertex`, `colVertex`,
  `blockVertex`, `digitVertex`, `card_incidenceVertex`.
- `incidenceColor4`, `incidenceColor3`, `incidenceGraph`, `card_incidenceGraph_edgeFinset`.
- `lineIntersectionGraph`, `lineIntersectionGraph_eq_completeBipartiteGraph`,
  `completeBipartiteGraph_iso_dichotomy`.
- `SudokuSymmetry.incidenceEquiv`, `SudokuSymmetry.incidenceIso`,
  `SudokuSymmetry.clueCount_actPuzzle`.
- `IsColoredIso4`, `IsColoredIso3`, `perm_bandRowEquiv_of_blockOfCell`,
  `perm_bandRowEquiv_of_blockOfCell_transpose`, `exists_coloredIso4_iff_exists_sudokuSymmetry`.
- `IsRowConsistent`, `exists_coloredIso3_iff_exists_sudokuSymmetry_of_rowConsistent`,
  `exists_coloredIso3_iff_exists_sudokuSymmetry_of_solvable`,
  `exists_inconsistent_coloredIso3_not_color4`.

## Source correspondence

- Appendix B.2 (`app:symmetry`), lines 1334-1338 of
  `paper.tex` (`arXiv:2610.37411`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_37411

/-! ### 1. Vertices, colourings, incidence graph, and edge count -/

/-- A line vertex in the Sudoku incidence graph: `Sum.inl i` is row `i`, `Sum.inr j` is
column `j`. -/
abbrev LineVertex : Type := Fin 9 ⊕ Fin 9

/-- The `117`-element vertex type of the Sudoku coloured incidence graph: `81` cells, `18` line
vertices (`9` rows and `9` columns), `9` blocks, and `9` digits. -/
abbrev IncidenceVertex : Type :=
  Cell ⊕ LineVertex ⊕ (Fin 3 × Fin 3) ⊕ Digit

/-- Construct the incidence graph vertex corresponding to cell `c`. -/
abbrev cellVertex (c : Cell) : IncidenceVertex := Sum.inl c

/-- Construct the incidence graph vertex corresponding to line vertex `l`. -/
abbrev lineVertex (l : LineVertex) : IncidenceVertex := Sum.inr (Sum.inl l)

/-- Construct the incidence graph vertex corresponding to row `i`. -/
abbrev rowVertex (i : Fin 9) : IncidenceVertex := Sum.inr (Sum.inl (Sum.inl i))

/-- Construct the incidence graph vertex corresponding to column `j`. -/
abbrev colVertex (j : Fin 9) : IncidenceVertex := Sum.inr (Sum.inl (Sum.inr j))

/-- Construct the incidence graph vertex corresponding to `3 × 3` block `b`. -/
abbrev blockVertex (b : Fin 3 × Fin 3) : IncidenceVertex := Sum.inr (Sum.inr (Sum.inl b))

/-- Construct the incidence graph vertex corresponding to digit `d`. -/
abbrev digitVertex (d : Digit) : IncidenceVertex := Sum.inr (Sum.inr (Sum.inr d))

/-- The Sudoku incidence graph has `117` vertices (`81 + 18 + 9 + 9`). -/
theorem card_incidenceVertex : Fintype.card IncidenceVertex = 117 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

/-- The 4-colouring of `IncidenceVertex`: `0` = cell, `1` = row/column, `2` = block,
`3` = digit. -/
def incidenceColor4 : IncidenceVertex → Fin 4
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr (Sum.inl _)) => 2
  | Sum.inr (Sum.inr (Sum.inr _)) => 3

lemma incidenceColor4_def (v : IncidenceVertex) :
    incidenceColor4 v = match v with
      | Sum.inl _ => 0
      | Sum.inr (Sum.inl _) => 1
      | Sum.inr (Sum.inr (Sum.inl _)) => 2
      | Sum.inr (Sum.inr (Sum.inr _)) => 3 := rfl

@[simp, grind =]
lemma incidenceColor4_cellVertex (c : Cell) : incidenceColor4 (cellVertex c) = 0 := rfl

@[simp, grind =]
lemma incidenceColor4_lineVertex (l : LineVertex) : incidenceColor4 (lineVertex l) = 1 := rfl

@[simp, grind =]
lemma incidenceColor4_rowVertex (i : Fin 9) : incidenceColor4 (rowVertex i) = 1 := rfl

@[simp, grind =]
lemma incidenceColor4_colVertex (j : Fin 9) : incidenceColor4 (colVertex j) = 1 := rfl

@[simp, grind =]
lemma incidenceColor4_blockVertex (b : Fin 3 × Fin 3) :
    incidenceColor4 (blockVertex b) = 2 := rfl

@[simp, grind =]
lemma incidenceColor4_digitVertex (d : Digit) : incidenceColor4 (digitVertex d) = 3 := rfl

/-- The coarsened 3-colouring of `IncidenceVertex`: `0` = cell, `1` = row/column,
`2` = block/digit. -/
def incidenceColor3 : IncidenceVertex → Fin 3
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr (Sum.inl _)) => 2
  | Sum.inr (Sum.inr (Sum.inr _)) => 2

lemma incidenceColor3_def (v : IncidenceVertex) :
    incidenceColor3 v = match v with
      | Sum.inl _ => 0
      | Sum.inr (Sum.inl _) => 1
      | Sum.inr (Sum.inr (Sum.inl _)) => 2
      | Sum.inr (Sum.inr (Sum.inr _)) => 2 := rfl

@[simp, grind =]
lemma incidenceColor3_cellVertex (c : Cell) : incidenceColor3 (cellVertex c) = 0 := rfl

@[simp, grind =]
lemma incidenceColor3_lineVertex (l : LineVertex) : incidenceColor3 (lineVertex l) = 1 := rfl

@[simp, grind =]
lemma incidenceColor3_rowVertex (i : Fin 9) : incidenceColor3 (rowVertex i) = 1 := rfl

@[simp, grind =]
lemma incidenceColor3_colVertex (j : Fin 9) : incidenceColor3 (colVertex j) = 1 := rfl

@[simp, grind =]
lemma incidenceColor3_blockVertex (b : Fin 3 × Fin 3) :
    incidenceColor3 (blockVertex b) = 2 := rfl

@[simp, grind =]
lemma incidenceColor3_digitVertex (d : Digit) : incidenceColor3 (digitVertex d) = 2 := rfl

private lemma color3_of_color4_eq {u v : IncidenceVertex}
    (h : incidenceColor4 u = incidenceColor4 v) :
    incidenceColor3 u = incidenceColor3 v := by
  rcases u with c | (i | j) | b | d <;> rcases v with c' | (i' | j') | b' | d' <;>
    simp_all

/-- The incidence graph of a Sudoku puzzle `P`: each cell `(i, j)` is joined symmetrically to
row `i`, column `j`, block `blockOfCell (i, j)`, and digit `d` iff `P i j = some d`. -/
def incidenceGraph (P : SudokuPuzzle) : SimpleGraph IncidenceVertex where
  Adj u v := match u, v with
    | Sum.inl c, Sum.inr (Sum.inl (Sum.inl i)) => c.1 = i
    | Sum.inr (Sum.inl (Sum.inl i)), Sum.inl c => c.1 = i
    | Sum.inl c, Sum.inr (Sum.inl (Sum.inr j)) => c.2 = j
    | Sum.inr (Sum.inl (Sum.inr j)), Sum.inl c => c.2 = j
    | Sum.inl c, Sum.inr (Sum.inr (Sum.inl b)) => blockOfCell c = b
    | Sum.inr (Sum.inr (Sum.inl b)), Sum.inl c => blockOfCell c = b
    | Sum.inl c, Sum.inr (Sum.inr (Sum.inr d)) => P c.1 c.2 = some d
    | Sum.inr (Sum.inr (Sum.inr d)), Sum.inl c => P c.1 c.2 = some d
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with c₁ | (i₁ | j₁) | b₁ | d₁ <;>
      rcases v with c₂ | (i₂ | j₂) | b₂ | d₂ <;> exact h⟩
  loopless := ⟨fun v h ↦ by
    rcases v with c | (i | j) | b | d <;> exact False.elim h⟩

lemma incidenceGraph_def (P : SudokuPuzzle) :
    incidenceGraph P = {
      Adj := fun u v ↦ match u, v with
        | Sum.inl c, Sum.inr (Sum.inl (Sum.inl i)) => c.1 = i
        | Sum.inr (Sum.inl (Sum.inl i)), Sum.inl c => c.1 = i
        | Sum.inl c, Sum.inr (Sum.inl (Sum.inr j)) => c.2 = j
        | Sum.inr (Sum.inl (Sum.inr j)), Sum.inl c => c.2 = j
        | Sum.inl c, Sum.inr (Sum.inr (Sum.inl b)) => blockOfCell c = b
        | Sum.inr (Sum.inr (Sum.inl b)), Sum.inl c => blockOfCell c = b
        | Sum.inl c, Sum.inr (Sum.inr (Sum.inr d)) => P c.1 c.2 = some d
        | Sum.inr (Sum.inr (Sum.inr d)), Sum.inl c => P c.1 c.2 = some d
        | _, _ => False
      symm := ⟨fun u v h ↦ by
        rcases u with c₁ | (i₁ | j₁) | b₁ | d₁ <;>
          rcases v with c₂ | (i₂ | j₂) | b₂ | d₂ <;> exact h⟩
      loopless := ⟨fun v h ↦ by
        rcases v with c | (i | j) | b | d <;> exact False.elim h⟩ } := rfl

/-- Decidability of adjacency in `incidenceGraph P`. -/
instance decidableIncidenceGraphAdj (P : SudokuPuzzle) :
    DecidableRel (incidenceGraph P).Adj := fun u v ↦ by
  rcases u with c₁ | (i₁ | j₁) | b₁ | d₁ <;> rcases v with c₂ | (i₂ | j₂) | b₂ | d₂
  all_goals dsimp only [incidenceGraph]
  all_goals infer_instance

@[simp, grind =]
lemma incidenceGraph_adj_cell_row (P : SudokuPuzzle) (c : Cell) (i : Fin 9) :
    (incidenceGraph P).Adj (cellVertex c) (rowVertex i) ↔ c.1 = i := Iff.rfl

@[simp, grind =]
lemma incidenceGraph_adj_row_cell (P : SudokuPuzzle) (i : Fin 9) (c : Cell) :
    (incidenceGraph P).Adj (rowVertex i) (cellVertex c) ↔ c.1 = i := Iff.rfl

@[simp, grind =]
lemma incidenceGraph_adj_cell_col (P : SudokuPuzzle) (c : Cell) (j : Fin 9) :
    (incidenceGraph P).Adj (cellVertex c) (colVertex j) ↔ c.2 = j := Iff.rfl

@[simp, grind =]
lemma incidenceGraph_adj_col_cell (P : SudokuPuzzle) (j : Fin 9) (c : Cell) :
    (incidenceGraph P).Adj (colVertex j) (cellVertex c) ↔ c.2 = j := Iff.rfl

@[simp, grind =]
lemma incidenceGraph_adj_cell_block (P : SudokuPuzzle) (c : Cell) (b : Fin 3 × Fin 3) :
    (incidenceGraph P).Adj (cellVertex c) (blockVertex b) ↔ blockOfCell c = b := Iff.rfl

@[simp, grind =]
lemma incidenceGraph_adj_block_cell (P : SudokuPuzzle) (b : Fin 3 × Fin 3) (c : Cell) :
    (incidenceGraph P).Adj (blockVertex b) (cellVertex c) ↔ blockOfCell c = b := Iff.rfl

@[simp, grind =]
lemma incidenceGraph_adj_cell_digit (P : SudokuPuzzle) (c : Cell) (d : Digit) :
    (incidenceGraph P).Adj (cellVertex c) (digitVertex d) ↔ P c.1 c.2 = some d := Iff.rfl

@[simp, grind =]
lemma incidenceGraph_adj_digit_cell (P : SudokuPuzzle) (d : Digit) (c : Cell) :
    (incidenceGraph P).Adj (digitVertex d) (cellVertex c) ↔ P c.1 c.2 = some d := Iff.rfl

@[simp]
lemma not_incidenceGraph_adj_cell_cell (P : SudokuPuzzle) (c₁ c₂ : Cell) :
    ¬ (incidenceGraph P).Adj (cellVertex c₁) (cellVertex c₂) := not_false

@[simp]
lemma not_incidenceGraph_adj_inr_inr (P : SudokuPuzzle)
    (w₁ w₂ : LineVertex ⊕ (Fin 3 × Fin 3) ⊕ Digit) :
    ¬ (incidenceGraph P).Adj (Sum.inr w₁) (Sum.inr w₂) := by
  rcases w₁ with (i₁ | j₁) | b₁ | d₁ <;> rcases w₂ with (i₂ | j₂) | b₂ | d₂ <;>
    exact not_false

private def edgeToSym2 (P : SudokuPuzzle) :
    (Cell × Fin 3) ⊕ cluePositions P → (incidenceGraph P).edgeSet
  | Sum.inl (c, 0) => ⟨s(cellVertex c, rowVertex c.1), rfl⟩
  | Sum.inl (c, 1) => ⟨s(cellVertex c, colVertex c.2), rfl⟩
  | Sum.inl (c, 2) => ⟨s(cellVertex c, blockVertex (blockOfCell c)), rfl⟩
  | Sum.inr ⟨c, hc⟩ =>
      ⟨s(cellVertex c, digitVertex ((P c.1 c.2).get (mem_cluePositions_iff.mp hc))),
        Option.some_get (mem_cluePositions_iff.mp hc) |>.symm⟩

private def sym2PairToTag (P : SudokuPuzzle) (u v : IncidenceVertex) :
    (Cell × Fin 3) ⊕ cluePositions P :=
  match u, v with
  | Sum.inl c, Sum.inr (Sum.inl (Sum.inl _)) => Sum.inl (c, 0)
  | Sum.inr (Sum.inl (Sum.inl _)), Sum.inl c => Sum.inl (c, 0)
  | Sum.inl c, Sum.inr (Sum.inl (Sum.inr _)) => Sum.inl (c, 1)
  | Sum.inr (Sum.inl (Sum.inr _)), Sum.inl c => Sum.inl (c, 1)
  | Sum.inl c, Sum.inr (Sum.inr (Sum.inl _)) => Sum.inl (c, 2)
  | Sum.inr (Sum.inr (Sum.inl _)), Sum.inl c => Sum.inl (c, 2)
  | Sum.inl c, Sum.inr (Sum.inr (Sum.inr _)) =>
      if h : (P c.1 c.2).isSome then Sum.inr ⟨c, mem_cluePositions_iff.mpr h⟩
      else Sum.inl ((0, 0), 0)
  | Sum.inr (Sum.inr (Sum.inr _)), Sum.inl c =>
      if h : (P c.1 c.2).isSome then Sum.inr ⟨c, mem_cluePositions_iff.mpr h⟩
      else Sum.inl ((0, 0), 0)
  | _, _ => Sum.inl ((0, 0), 0)

private lemma sym2PairToTag_symm (P : SudokuPuzzle) (u v : IncidenceVertex) :
    sym2PairToTag P u v = sym2PairToTag P v u := by
  rcases u with c₁ | (i₁ | j₁) | b₁ | d₁ <;>
    rcases v with c₂ | (i₂ | j₂) | b₂ | d₂ <;> rfl

private def edgeEquiv (P : SudokuPuzzle) :
    (Cell × Fin 3) ⊕ cluePositions P ≃ (incidenceGraph P).edgeSet where
  toFun := edgeToSym2 P
  invFun e := Sym2.lift ⟨sym2PairToTag P, sym2PairToTag_symm P⟩ e.1
  left_inv := by
    rintro (⟨c, k⟩ | ⟨c, hc⟩)
    · fin_cases k <;> rfl
    · have hs : (P c.1 c.2).isSome := mem_cluePositions_iff.mp hc
      simp only [edgeToSym2, Sym2.lift_mk, sym2PairToTag, hs, ↓reduceDIte]
  right_inv := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      change _ = (⟨s(u, v), he⟩ : (incidenceGraph P).edgeSet)
      rcases u with c₁ | (i₁ | j₁) | b₁ | d₁ <;>
        rcases v with c₂ | (i₂ | j₂) | b₂ | d₂
      all_goals
        try exact False.elim he
      · have hc : c₁.1 = i₂ := he; subst hc; rfl
      · have hc : c₁.2 = j₂ := he; subst hc; rfl
      · have hc : blockOfCell c₁ = b₂ := he; subst hc; rfl
      · have hd : P c₁.1 c₁.2 = some d₂ := he
        have hs : (P c₁.1 c₁.2).isSome := by simp [hd]
        simp only [Sym2.lift_mk, sym2PairToTag, hs, ↓reduceDIte, edgeToSym2]
        apply Subtype.ext
        dsimp only
        rw [Option.some.inj ((Option.some_get hs).trans hd)]
      · have hc : c₂.1 = i₁ := he; subst hc
        exact Subtype.ext Sym2.eq_swap
      · have hc : c₂.2 = j₁ := he; subst hc
        exact Subtype.ext Sym2.eq_swap
      · have hc : blockOfCell c₂ = b₁ := he; subst hc
        exact Subtype.ext Sym2.eq_swap
      · have hd : P c₂.1 c₂.2 = some d₁ := he
        have hs : (P c₂.1 c₂.2).isSome := by simp [hd]
        simp only [Sym2.lift_mk, sym2PairToTag, hs, ↓reduceDIte, edgeToSym2]
        apply Subtype.ext
        dsimp only
        rw [Option.some.inj ((Option.some_get hs).trans hd)]
        exact Sym2.eq_swap

/-- The incidence graph of `P` has `243 + clueCount P` edges (`81 * 3` unit incidences plus
one clue-digit edge per given clue). -/
theorem card_incidenceGraph_edgeFinset (P : SudokuPuzzle) :
    (incidenceGraph P).edgeFinset.card = 243 + clueCount P := by
  rw [← SimpleGraph.card_edgeSet, ← Fintype.card_congr (edgeEquiv P), clueCount_def]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]

/-! ### 2. Line-intersection graph (`K_{9,9}`) and bipartite isomorphism dichotomy -/

/-- The line-intersection graph of puzzle `P`: two distinct line vertices are adjacent iff
some cell vertex is adjacent to both in `incidenceGraph P`. -/
def lineIntersectionGraph (P : SudokuPuzzle) : SimpleGraph LineVertex where
  Adj l₁ l₂ := l₁ ≠ l₂ ∧
    ∃ c : Cell, (incidenceGraph P).Adj (lineVertex l₁) (cellVertex c) ∧
      (incidenceGraph P).Adj (lineVertex l₂) (cellVertex c)
  symm := ⟨fun _ _ ⟨hne, c, h₁, h₂⟩ ↦ ⟨hne.symm, c, h₂, h₁⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

lemma lineIntersectionGraph_def (P : SudokuPuzzle) :
    lineIntersectionGraph P = {
      Adj := fun l₁ l₂ ↦ l₁ ≠ l₂ ∧
        ∃ c : Cell, (incidenceGraph P).Adj (lineVertex l₁) (cellVertex c) ∧
          (incidenceGraph P).Adj (lineVertex l₂) (cellVertex c)
      symm := ⟨fun _ _ ⟨hne, c, h₁, h₂⟩ ↦ ⟨hne.symm, c, h₂, h₁⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := rfl

@[simp, grind =]
lemma lineIntersectionGraph_adj (P : SudokuPuzzle) (l₁ l₂ : LineVertex) :
    (lineIntersectionGraph P).Adj l₁ l₂ ↔ l₁ ≠ l₂ ∧
      ∃ c : Cell, (incidenceGraph P).Adj (lineVertex l₁) (cellVertex c) ∧
        (incidenceGraph P).Adj (lineVertex l₂) (cellVertex c) := Iff.rfl

/-- For every puzzle `P`, the line-intersection graph is the complete bipartite graph `K_{9,9}`
between the `9` row vertices and the `9` column vertices. -/
theorem lineIntersectionGraph_eq_completeBipartiteGraph (P : SudokuPuzzle) :
    lineIntersectionGraph P = completeBipartiteGraph (Fin 9) (Fin 9) := by
  ext l₁ l₂
  rcases l₁ with i₁ | j₁ <;> rcases l₂ with i₂ | j₂
  · simp only [lineIntersectionGraph_adj, completeBipartiteGraph_adj, Sum.isLeft_inl,
      Sum.isRight_inl, Bool.false_eq_true]
    refine ⟨fun ⟨hne, c, hc₁, hc₂⟩ ↦ ?_, ?_⟩
    · rw [incidenceGraph_adj_row_cell] at hc₁ hc₂
      exact False.elim (hne (congrArg Sum.inl (hc₁.symm.trans hc₂)))
    · simp
  · simp only [lineIntersectionGraph_adj, ne_eq, Sum.inl_ne_inr, not_false_eq_true,
      completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inr, and_self, Sum.isRight_inl,
      Sum.isLeft_inr, Bool.false_eq_true, or_false, iff_true, true_and]
    exact ⟨(i₁, j₂), rfl, rfl⟩
  · simp only [lineIntersectionGraph_adj, ne_eq, Sum.inr_ne_inl, not_false_eq_true,
      completeBipartiteGraph_adj, Sum.isLeft_inr, Sum.isRight_inl, Bool.false_eq_true,
      and_self, Sum.isRight_inr, Sum.isLeft_inl, or_true, iff_true, true_and]
    exact ⟨(i₂, j₁), rfl, rfl⟩
  · simp only [lineIntersectionGraph_adj, completeBipartiteGraph_adj, Sum.isLeft_inr,
      Sum.isRight_inr, Bool.false_eq_true]
    refine ⟨fun ⟨hne, c, hc₁, hc₂⟩ ↦ ?_, ?_⟩
    · rw [incidenceGraph_adj_col_cell] at hc₁ hc₂
      exact False.elim (hne (congrArg Sum.inr (hc₁.symm.trans hc₂)))
    · simp

private def lineExtractLeft : LineVertex → Fin 9
  | Sum.inl i => i
  | Sum.inr _ => 0

private def lineExtractRight : LineVertex → Fin 9
  | Sum.inl _ => 0
  | Sum.inr j => j

/-- Any graph automorphism of `K_{9,9}` either preserves the row and column vertex parts
separately or swaps them globally. -/
theorem completeBipartiteGraph_iso_dichotomy
    (ψ : completeBipartiteGraph (Fin 9) (Fin 9) ≃g
      completeBipartiteGraph (Fin 9) (Fin 9)) :
    (∃ πR πC : Equiv.Perm (Fin 9), ψ.toEquiv = Equiv.sumCongr πR πC) ∨
    (∃ πR πC : Equiv.Perm (Fin 9),
      ψ.toEquiv = (Equiv.sumCongr πR πC).trans (Equiv.sumComm (Fin 9) (Fin 9))) := by
  have hadj : ∀ a b : Fin 9,
      (completeBipartiteGraph (Fin 9) (Fin 9)).Adj (Sum.inl a) (Sum.inr b) := by
    intro a b; simp
  cases h0 : ψ (Sum.inl 0) with
  | inl i₀ =>
    left
    have hC : ∀ j, ∃ j', ψ (Sum.inr j) = Sum.inr j' := fun j ↦ by
      have h := ψ.map_adj_iff.mpr (hadj 0 j)
      rw [h0] at h
      cases hj : ψ (Sum.inr j) with
      | inl _ => simp [hj] at h
      | inr j' => exact ⟨j', rfl⟩
    have hR : ∀ i, ∃ i', ψ (Sum.inl i) = Sum.inl i' := fun i ↦ by
      obtain ⟨j₀, hj₀⟩ := hC 0
      have h := ψ.map_adj_iff.mpr (hadj i 0)
      rw [hj₀] at h
      cases hi : ψ (Sum.inl i) with
      | inl i' => exact ⟨i', rfl⟩
      | inr _ => simp [hi] at h
    let πR : Equiv.Perm (Fin 9) := Equiv.ofBijective
      (fun i ↦ lineExtractLeft (ψ (Sum.inl i)))
      (Finite.injective_iff_bijective.mp fun i₁ i₂ heq ↦ by
        obtain ⟨j₁, hj₁⟩ := hR i₁; obtain ⟨j₂, hj₂⟩ := hR i₂
        simp only [hj₁, hj₂, lineExtractLeft] at heq
        exact Sum.inl.inj (ψ.injective (hj₁.trans (congrArg Sum.inl heq |>.trans hj₂.symm))))
    let πC : Equiv.Perm (Fin 9) := Equiv.ofBijective
      (fun j ↦ lineExtractRight (ψ (Sum.inr j)))
      (Finite.injective_iff_bijective.mp fun j₁ j₂ heq ↦ by
        obtain ⟨k₁, hk₁⟩ := hC j₁; obtain ⟨k₂, hk₂⟩ := hC j₂
        simp only [hk₁, hk₂, lineExtractRight] at heq
        exact Sum.inr.inj (ψ.injective (hk₁.trans (congrArg Sum.inr heq |>.trans hk₂.symm))))
    refine ⟨πR, πC, Equiv.ext fun l ↦ ?_⟩
    rcases l with i | j
    · obtain ⟨i', hi'⟩ := hR i; simp [πR, hi', lineExtractLeft]
    · obtain ⟨j', hj'⟩ := hC j; simp [πC, hj', lineExtractRight]
  | inr j₀ =>
    right
    have hC : ∀ j, ∃ i', ψ (Sum.inr j) = Sum.inl i' := fun j ↦ by
      have h := ψ.map_adj_iff.mpr (hadj 0 j)
      rw [h0] at h
      cases hj : ψ (Sum.inr j) with
      | inl i' => exact ⟨i', rfl⟩
      | inr _ => simp [hj] at h
    have hR : ∀ i, ∃ j', ψ (Sum.inl i) = Sum.inr j' := fun i ↦ by
      obtain ⟨i₀, hi₀⟩ := hC 0
      have h := ψ.map_adj_iff.mpr (hadj i 0)
      rw [hi₀] at h
      cases hi : ψ (Sum.inl i) with
      | inl _ => simp [hi] at h
      | inr j' => exact ⟨j', rfl⟩
    let πR : Equiv.Perm (Fin 9) := Equiv.ofBijective
      (fun i ↦ lineExtractRight (ψ (Sum.inl i)))
      (Finite.injective_iff_bijective.mp fun i₁ i₂ heq ↦ by
        obtain ⟨j₁, hj₁⟩ := hR i₁; obtain ⟨j₂, hj₂⟩ := hR i₂
        simp only [hj₁, hj₂, lineExtractRight] at heq
        exact Sum.inl.inj (ψ.injective (hj₁.trans (congrArg Sum.inr heq |>.trans hj₂.symm))))
    let πC : Equiv.Perm (Fin 9) := Equiv.ofBijective
      (fun j ↦ lineExtractLeft (ψ (Sum.inr j)))
      (Finite.injective_iff_bijective.mp fun j₁ j₂ heq ↦ by
        obtain ⟨k₁, hk₁⟩ := hC j₁; obtain ⟨k₂, hk₂⟩ := hC j₂
        simp only [hk₁, hk₂, lineExtractLeft] at heq
        exact Sum.inr.inj (ψ.injective (hk₁.trans (congrArg Sum.inl heq |>.trans hk₂.symm))))
    refine ⟨πR, πC, Equiv.ext fun l ↦ ?_⟩
    rcases l with i | j
    · obtain ⟨j', hj'⟩ := hR i; simp [πR, hj', lineExtractRight]
    · obtain ⟨i', hi'⟩ := hC j; simp [πC, hi', lineExtractLeft]

/-! ### 3. Induced coloured graph isomorphism from `SudokuSymmetry` -/

/-- Line-vertex permutation induced by a `SudokuSymmetry`. -/
def SudokuSymmetry.lineEquiv (g : SudokuSymmetry) : LineVertex ≃ LineVertex :=
  let base := Equiv.sumCongr
    (bandRowEquiv g.bandPerm g.rowInBandPerm)
    (bandRowEquiv g.stackPerm g.colInStackPerm)
  if g.transpose then base.trans (Equiv.sumComm (Fin 9) (Fin 9)) else base

lemma SudokuSymmetry.lineEquiv_def (g : SudokuSymmetry) :
    g.lineEquiv =
      let base := Equiv.sumCongr
        (bandRowEquiv g.bandPerm g.rowInBandPerm)
        (bandRowEquiv g.stackPerm g.colInStackPerm)
      if g.transpose then base.trans (Equiv.sumComm (Fin 9) (Fin 9)) else base := rfl

/-- Block-vertex permutation induced by a `SudokuSymmetry`. -/
def SudokuSymmetry.blockEquiv (g : SudokuSymmetry) : (Fin 3 × Fin 3) ≃ (Fin 3 × Fin 3) :=
  let base := Equiv.prodCongr g.bandPerm g.stackPerm
  if g.transpose then base.trans (Equiv.prodComm (Fin 3) (Fin 3)) else base

lemma SudokuSymmetry.blockEquiv_def (g : SudokuSymmetry) :
    g.blockEquiv =
      let base := Equiv.prodCongr g.bandPerm g.stackPerm
      if g.transpose then base.trans (Equiv.prodComm (Fin 3) (Fin 3)) else base := rfl

/-- Vertex bijection on `IncidenceVertex` induced by a `SudokuSymmetry`. -/
def SudokuSymmetry.incidenceEquiv (g : SudokuSymmetry) :
    IncidenceVertex ≃ IncidenceVertex :=
  g.cellPerm.sumCongr (g.lineEquiv.sumCongr (g.blockEquiv.sumCongr g.digitPerm))

lemma SudokuSymmetry.incidenceEquiv_def (g : SudokuSymmetry) :
    g.incidenceEquiv =
      g.cellPerm.sumCongr (g.lineEquiv.sumCongr (g.blockEquiv.sumCongr g.digitPerm)) := rfl

@[simp, grind =]
lemma SudokuSymmetry.incidenceEquiv_cellVertex (g : SudokuSymmetry) (c : Cell) :
    g.incidenceEquiv (cellVertex c) = cellVertex (g.cellPerm c) := rfl

@[simp, grind =]
lemma SudokuSymmetry.incidenceEquiv_lineVertex (g : SudokuSymmetry) (l : LineVertex) :
    g.incidenceEquiv (lineVertex l) = lineVertex (g.lineEquiv l) := rfl

@[simp, grind =]
lemma SudokuSymmetry.incidenceEquiv_blockVertex (g : SudokuSymmetry) (b : Fin 3 × Fin 3) :
    g.incidenceEquiv (blockVertex b) = blockVertex (g.blockEquiv b) := rfl

@[simp, grind =]
lemma SudokuSymmetry.incidenceEquiv_digitVertex (g : SudokuSymmetry) (d : Digit) :
    g.incidenceEquiv (digitVertex d) = digitVertex (g.digitPerm d) := rfl

private lemma cellPerm_eq_ite (g : SudokuSymmetry) :
    g.cellPerm =
      if g.transpose then
        (Equiv.prodCongr (bandRowEquiv g.bandPerm g.rowInBandPerm)
          (bandRowEquiv g.stackPerm g.colInStackPerm)).trans
          (Equiv.prodComm (Fin 9) (Fin 9))
      else
        Equiv.prodCongr (bandRowEquiv g.bandPerm g.rowInBandPerm)
          (bandRowEquiv g.stackPerm g.colInStackPerm) := rfl

private lemma fst_sudokuBlockEquiv_bandRowEquiv (bp : Equiv.Perm (Fin 3))
    (rp : Fin 3 → Equiv.Perm (Fin 3)) (i : Fin 9) :
    ((Matrix.sudokuBlockEquiv 3).symm (bandRowEquiv bp rp i)).1 =
      bp ((Matrix.sudokuBlockEquiv 3).symm i).1 := by
  obtain ⟨⟨k, i'⟩, rfl⟩ := (Matrix.sudokuBlockEquiv 3).surjective i
  rw [bandRowEquiv_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- `SudokuSymmetry.cellPerm` acts on cell blocks via `SudokuSymmetry.blockEquiv`. -/
theorem SudokuSymmetry.blockOfCell_cellPerm (g : SudokuSymmetry) (c : Cell) :
    blockOfCell (g.cellPerm c) = g.blockEquiv (blockOfCell c) := by
  cases ht : g.transpose <;>
    simp only [cellPerm_eq_ite, blockEquiv_def, blockOfCell_def, ht, Bool.false_eq_true,
      ↓reduceIte, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.prodComm_apply,
      Prod.map_fst, Prod.map_snd, Prod.fst_swap, Prod.snd_swap] <;>
    exact Prod.ext
      (fst_sudokuBlockEquiv_bandRowEquiv _ _ _)
      (fst_sudokuBlockEquiv_bandRowEquiv _ _ _)

/-- A graph isomorphism between incidence graphs preserves the 4-colouring. -/
def IsColoredIso4 {P₁ P₂ : SudokuPuzzle}
    (φ : incidenceGraph P₁ ≃g incidenceGraph P₂) : Prop :=
  ∀ v, incidenceColor4 (φ v) = incidenceColor4 v

lemma isColoredIso4_def {P₁ P₂ : SudokuPuzzle}
    (φ : incidenceGraph P₁ ≃g incidenceGraph P₂) :
    IsColoredIso4 φ = (∀ v, incidenceColor4 (φ v) = incidenceColor4 v) := rfl

@[simp, grind =]
lemma isColoredIso4_iff {P₁ P₂ : SudokuPuzzle}
    (φ : incidenceGraph P₁ ≃g incidenceGraph P₂) :
    IsColoredIso4 φ ↔ ∀ v, incidenceColor4 (φ v) = incidenceColor4 v := Iff.rfl

/-- A graph isomorphism between incidence graphs preserves the 3-colouring. -/
def IsColoredIso3 {P₁ P₂ : SudokuPuzzle}
    (φ : incidenceGraph P₁ ≃g incidenceGraph P₂) : Prop :=
  ∀ v, incidenceColor3 (φ v) = incidenceColor3 v

lemma isColoredIso3_def {P₁ P₂ : SudokuPuzzle}
    (φ : incidenceGraph P₁ ≃g incidenceGraph P₂) :
    IsColoredIso3 φ = (∀ v, incidenceColor3 (φ v) = incidenceColor3 v) := rfl

@[simp, grind =]
lemma isColoredIso3_iff {P₁ P₂ : SudokuPuzzle}
    (φ : incidenceGraph P₁ ≃g incidenceGraph P₂) :
    IsColoredIso3 φ ↔ ∀ v, incidenceColor3 (φ v) = incidenceColor3 v := Iff.rfl

/-- Every 4-colour-preserving isomorphism preserves the coarsened 3-colouring. -/
theorem IsColoredIso4.isColoredIso3 {P₁ P₂ : SudokuPuzzle}
    {φ : incidenceGraph P₁ ≃g incidenceGraph P₂} (h : IsColoredIso4 φ) :
    IsColoredIso3 φ :=
  fun v ↦ color3_of_color4_eq (h v)

lemma IsColoredIso4.symm {P₁ P₂ : SudokuPuzzle}
    {φ : incidenceGraph P₁ ≃g incidenceGraph P₂} (h : IsColoredIso4 φ) :
    IsColoredIso4 φ.symm :=
  fun v ↦ (h (φ.symm v)).symm.trans (by simp)

lemma IsColoredIso3.symm {P₁ P₂ : SudokuPuzzle}
    {φ : incidenceGraph P₁ ≃g incidenceGraph P₂} (h : IsColoredIso3 φ) :
    IsColoredIso3 φ.symm :=
  fun v ↦ (h (φ.symm v)).symm.trans (by simp)

private lemma incidenceGraph_adj_cell_line_iff (g : SudokuSymmetry)
    (P : SudokuPuzzle) (c : Cell) (l : LineVertex) :
    (incidenceGraph (g.actPuzzle P)).Adj (cellVertex (g.cellPerm c))
        (lineVertex (g.lineEquiv l)) ↔
      (incidenceGraph P).Adj (cellVertex c) (lineVertex l) := by
  cases ht : g.transpose <;> rcases l with i | j <;>
    simp [cellPerm_eq_ite, SudokuSymmetry.lineEquiv_def, ht]

/-- Every `SudokuSymmetry` induces a graph isomorphism from `incidenceGraph P` to
`incidenceGraph (g.actPuzzle P)`. -/
def SudokuSymmetry.incidenceIso (g : SudokuSymmetry) (P : SudokuPuzzle) :
    incidenceGraph P ≃g incidenceGraph (g.actPuzzle P) where
  toEquiv := g.incidenceEquiv
  map_rel_iff' := by
    intro u v
    rcases u with c₁ | l₁ | b₁ | d₁
    · rcases v with c₂ | l₂ | b₂ | d₂
      · simp
      · exact incidenceGraph_adj_cell_line_iff g P c₁ l₂
      · simp [g.blockOfCell_cellPerm]
      · simp only [SudokuSymmetry.incidenceEquiv_cellVertex,
          SudokuSymmetry.incidenceEquiv_digitVertex, incidenceGraph_adj_cell_digit,
          SudokuSymmetry.actPuzzle_apply, Prod.mk.eta, Equiv.symm_apply_apply,
          Option.map_eq_some_iff]
        exact ⟨fun ⟨d, hd, hdeq⟩ ↦ (g.digitPerm.injective hdeq) ▸ hd,
          fun h ↦ ⟨d₂, h, rfl⟩⟩
    · rcases v with c₂ | l₂ | b₂ | d₂
      · rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (incidenceGraph P)]
        exact incidenceGraph_adj_cell_line_iff g P c₂ l₁
      all_goals simp
    · rcases v with c₂ | l₂ | b₂ | d₂
      · simp [g.blockOfCell_cellPerm]
      all_goals simp
    · rcases v with c₂ | l₂ | b₂ | d₂
      · simp only [SudokuSymmetry.incidenceEquiv_digitVertex,
          SudokuSymmetry.incidenceEquiv_cellVertex, incidenceGraph_adj_digit_cell,
          SudokuSymmetry.actPuzzle_apply, Prod.mk.eta, Equiv.symm_apply_apply,
          Option.map_eq_some_iff]
        exact ⟨fun ⟨d, hd, hdeq⟩ ↦ (g.digitPerm.injective hdeq) ▸ hd,
          fun h ↦ ⟨d₁, h, rfl⟩⟩
      all_goals simp

@[simp, grind =]
lemma SudokuSymmetry.incidenceIso_apply (g : SudokuSymmetry) (P : SudokuPuzzle)
    (v : IncidenceVertex) :
    g.incidenceIso P v = g.incidenceEquiv v := rfl

/-- The incidence graph isomorphism induced by `SudokuSymmetry` preserves the 4-colouring. -/
theorem SudokuSymmetry.isColoredIso4_incidenceIso (g : SudokuSymmetry) (P : SudokuPuzzle) :
    IsColoredIso4 (g.incidenceIso P) := by
  intro v
  rcases v with c | l | b | d <;> simp

/-- The incidence graph isomorphism induced by `SudokuSymmetry` preserves the 3-colouring. -/
theorem SudokuSymmetry.isColoredIso3_incidenceIso (g : SudokuSymmetry) (P : SudokuPuzzle) :
    IsColoredIso3 (g.incidenceIso P) :=
  (g.isColoredIso4_incidenceIso P).isColoredIso3

/-- Every `SudokuSymmetry` preserves the number of clues of a puzzle. -/
theorem SudokuSymmetry.clueCount_actPuzzle (g : SudokuSymmetry) (P : SudokuPuzzle) :
    clueCount (g.actPuzzle P) = clueCount P := by
  have he := (g.incidenceIso P).card_edgeFinset_eq
  rw [card_incidenceGraph_edgeFinset, card_incidenceGraph_edgeFinset] at he
  omega

/-! ### 4. Block-preserving permutations and 4-colour converse -/

private lemma exists_withinPerm_of_fst_eq (π : Equiv.Perm (Fin 9)) (β : Equiv.Perm (Fin 3))
    (h : ∀ k i' : Fin 3,
      ((Matrix.sudokuBlockEquiv 3).symm (π (Matrix.sudokuBlockEquiv 3 (k, i')))).1 = β k) :
    ∃ rp : Fin 3 → Equiv.Perm (Fin 3), π = bandRowEquiv β rp := by
  let b := Matrix.sudokuBlockEquiv 3
  let rp : Fin 3 → Equiv.Perm (Fin 3) := fun k ↦ Equiv.ofBijective
    (fun i' ↦ (b.symm (π (b (k, i')))).2)
    (Finite.injective_iff_bijective.mp fun i₁' i₂' heq ↦ by
      have hpair : b.symm (π (b (k, i₁'))) = b.symm (π (b (k, i₂'))) :=
        Prod.ext ((h k i₁').trans (h k i₂').symm) heq
      exact Prod.mk.inj (b.injective (π.injective (b.symm.injective hpair))) |>.2)
  refine ⟨rp, Equiv.ext fun i ↦ ?_⟩
  obtain ⟨⟨k, i'⟩, rfl⟩ := b.surjective i
  rw [bandRowEquiv_apply]
  have hp : (β k, rp k i') = b.symm (π (b (k, i'))) := Prod.ext (h k i').symm rfl
  rw [hp, b.apply_symm_apply]

/-- Any pair of row/column permutations `(πR, πC)` preserving cell blocks via `πB` decomposes
into band/stack permutations and within-band/stack permutations. -/
theorem perm_bandRowEquiv_of_blockOfCell
    (πR πC : Equiv.Perm (Fin 9)) (πB : Equiv.Perm (Fin 3 × Fin 3))
    (h : ∀ i j : Fin 9, blockOfCell (πR i, πC j) = πB (blockOfCell (i, j))) :
    ∃ (bp : Equiv.Perm (Fin 3)) (rp : Fin 3 → Equiv.Perm (Fin 3))
      (sp : Equiv.Perm (Fin 3)) (cp : Fin 3 → Equiv.Perm (Fin 3)),
      πR = bandRowEquiv bp rp ∧ πC = bandRowEquiv sp cp := by
  let b := Matrix.sudokuBlockEquiv 3
  have hsymm : ∀ i j : Fin 9,
      blockOfCell (πR.symm i, πC.symm j) = πB.symm (blockOfCell (i, j)) := fun i j ↦ by
    apply πB.injective
    rw [πB.apply_symm_apply, ← h (πR.symm i) (πC.symm j),
      πR.apply_symm_apply, πC.apply_symm_apply]
  have hRfst : ∀ k i' : Fin 3, (b.symm (πR (b (k, i')))).1 = (πB (k, 0)).1 := fun k i' ↦ by
    have hb := congrArg Prod.fst (h (b (k, i')) (b (0, 0)))
    dsimp only [b] at hb ⊢
    rwa [blockOfCell_sudokuBlockEquiv] at hb
  have hRsfst : ∀ k i' : Fin 3,
      (b.symm (πR.symm (b (k, i')))).1 = (πB.symm (k, 0)).1 := fun k i' ↦ by
    have hb := congrArg Prod.fst (hsymm (b (k, i')) (b (0, 0)))
    dsimp only [b] at hb ⊢
    rwa [blockOfCell_sudokuBlockEquiv] at hb
  have hCfst : ∀ l j' : Fin 3, (b.symm (πC (b (l, j')))).1 = (πB (0, l)).2 := fun l j' ↦ by
    have hb := congrArg Prod.snd (h (b (0, 0)) (b (l, j')))
    dsimp only [b] at hb ⊢
    rwa [blockOfCell_sudokuBlockEquiv] at hb
  have hCsfst : ∀ l j' : Fin 3,
      (b.symm (πC.symm (b (l, j')))).1 = (πB.symm (0, l)).2 := fun l j' ↦ by
    have hb := congrArg Prod.snd (hsymm (b (0, 0)) (b (l, j')))
    dsimp only [b] at hb ⊢
    rwa [blockOfCell_sudokuBlockEquiv] at hb
  let bp : Equiv.Perm (Fin 3) :=
    { toFun := fun k ↦ (πB (k, 0)).1
      invFun := fun k ↦ (πB.symm (k, 0)).1
      left_inv := fun k ↦ by
        have h1 := hRsfst (πB (k, 0)).1 (b.symm (πR (b (k, 0)))).2
        have h2 : b ((πB (k, 0)).1, (b.symm (πR (b (k, 0)))).2) = πR (b (k, 0)) := by
          rw [← hRfst k 0, Prod.mk.eta, b.apply_symm_apply]
        rw [h2, πR.symm_apply_apply, Equiv.symm_apply_apply] at h1
        exact h1.symm
      right_inv := fun k ↦ by
        have h1 := hRfst (πB.symm (k, 0)).1 (b.symm (πR.symm (b (k, 0)))).2
        have h2 : b ((πB.symm (k, 0)).1, (b.symm (πR.symm (b (k, 0)))).2) =
            πR.symm (b (k, 0)) := by
          rw [← hRsfst k 0, Prod.mk.eta, b.apply_symm_apply]
        rw [h2, πR.apply_symm_apply, Equiv.symm_apply_apply] at h1
        exact h1.symm }
  let sp : Equiv.Perm (Fin 3) :=
    { toFun := fun l ↦ (πB (0, l)).2
      invFun := fun l ↦ (πB.symm (0, l)).2
      left_inv := fun l ↦ by
        have h1 := hCsfst (πB (0, l)).2 (b.symm (πC (b (l, 0)))).2
        have h2 : b ((πB (0, l)).2, (b.symm (πC (b (l, 0)))).2) = πC (b (l, 0)) := by
          rw [← hCfst l 0, Prod.mk.eta, b.apply_symm_apply]
        rw [h2, πC.symm_apply_apply, Equiv.symm_apply_apply] at h1
        exact h1.symm
      right_inv := fun l ↦ by
        have h1 := hCfst (πB.symm (0, l)).2 (b.symm (πC.symm (b (l, 0)))).2
        have h2 : b ((πB.symm (0, l)).2, (b.symm (πC.symm (b (l, 0)))).2) =
            πC.symm (b (l, 0)) := by
          rw [← hCsfst l 0, Prod.mk.eta, b.apply_symm_apply]
        rw [h2, πC.apply_symm_apply, Equiv.symm_apply_apply] at h1
        exact h1.symm }
  obtain ⟨rp, hrp⟩ := exists_withinPerm_of_fst_eq πR bp hRfst
  obtain ⟨cp, hcp⟩ := exists_withinPerm_of_fst_eq πC sp hCfst
  exact ⟨bp, rp, sp, cp, hrp, hcp⟩

/-- Transposed version of `perm_bandRowEquiv_of_blockOfCell`. -/
theorem perm_bandRowEquiv_of_blockOfCell_transpose
    (πR πC : Equiv.Perm (Fin 9)) (πB : Equiv.Perm (Fin 3 × Fin 3))
    (h : ∀ i j : Fin 9, blockOfCell (πC j, πR i) = πB (blockOfCell (i, j))) :
    ∃ (bp : Equiv.Perm (Fin 3)) (rp : Fin 3 → Equiv.Perm (Fin 3))
      (sp : Equiv.Perm (Fin 3)) (cp : Fin 3 → Equiv.Perm (Fin 3)),
      πR = bandRowEquiv bp rp ∧ πC = bandRowEquiv sp cp := by
  apply perm_bandRowEquiv_of_blockOfCell πR πC (πB.trans (Equiv.prodComm (Fin 3) (Fin 3)))
  intro i j
  have h' := congrArg Prod.swap (h i j)
  simpa only [blockOfCell_def, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
    using h'

private def extractCell : IncidenceVertex → Cell
  | Sum.inl c => c
  | Sum.inr _ => (0, 0)

private def extractLine : IncidenceVertex → LineVertex
  | Sum.inr (Sum.inl l) => l
  | _ => Sum.inl 0

private def extractBlock : IncidenceVertex → Fin 3 × Fin 3
  | Sum.inr (Sum.inr (Sum.inl b)) => b
  | _ => (0, 0)

private def extractDigit : IncidenceVertex → Digit
  | Sum.inr (Sum.inr (Sum.inr d)) => d
  | _ => 0

private lemma eq_cellVertex_of_color3_eq_zero {v : IncidenceVertex}
    (h : incidenceColor3 v = 0) : v = cellVertex (extractCell v) := by
  rcases v with c | l | b | d <;> simp_all; rfl

private lemma eq_lineVertex_of_color3_eq_one {v : IncidenceVertex}
    (h : incidenceColor3 v = 1) : v = lineVertex (extractLine v) := by
  rcases v with c | l | b | d <;> simp_all; rfl

private lemma eq_blockVertex_of_color4_eq_two {v : IncidenceVertex}
    (h : incidenceColor4 v = 2) : v = blockVertex (extractBlock v) := by
  rcases v with c | l | b | d <;> simp_all; rfl

private lemma eq_digitVertex_of_color4_eq_three {v : IncidenceVertex}
    (h : incidenceColor4 v = 3) : v = digitVertex (extractDigit v) := by
  rcases v with c | l | b | d <;> simp_all; rfl

private def cellEquivOfColor3 {P₁ P₂ : SudokuPuzzle}
    (φ : incidenceGraph P₁ ≃g incidenceGraph P₂) (hφ : IsColoredIso3 φ) : Cell ≃ Cell where
  toFun c := extractCell (φ (cellVertex c))
  invFun c := extractCell (φ.symm (cellVertex c))
  left_inv c := by
    dsimp only
    rw [← eq_cellVertex_of_color3_eq_zero (hφ (cellVertex c)), φ.symm_apply_apply]; rfl
  right_inv c := by
    dsimp only
    rw [← eq_cellVertex_of_color3_eq_zero (hφ.symm (cellVertex c)), φ.apply_symm_apply]; rfl

private lemma cellVertex_cellEquivOfColor3 {P₁ P₂ : SudokuPuzzle}
    (φ : incidenceGraph P₁ ≃g incidenceGraph P₂) (hφ : IsColoredIso3 φ) (c : Cell) :
    cellVertex (cellEquivOfColor3 φ hφ c) = φ (cellVertex c) :=
  (eq_cellVertex_of_color3_eq_zero (hφ (cellVertex c))).symm

private def lineEquivOfColor3 {P₁ P₂ : SudokuPuzzle}
    (φ : incidenceGraph P₁ ≃g incidenceGraph P₂) (hφ : IsColoredIso3 φ) :
    LineVertex ≃ LineVertex where
  toFun l := extractLine (φ (lineVertex l))
  invFun l := extractLine (φ.symm (lineVertex l))
  left_inv l := by
    dsimp only
    rw [← eq_lineVertex_of_color3_eq_one (hφ (lineVertex l)), φ.symm_apply_apply]; rfl
  right_inv l := by
    dsimp only
    rw [← eq_lineVertex_of_color3_eq_one (hφ.symm (lineVertex l)), φ.apply_symm_apply]; rfl

private lemma lineVertex_lineEquivOfColor3 {P₁ P₂ : SudokuPuzzle}
    (φ : incidenceGraph P₁ ≃g incidenceGraph P₂) (hφ : IsColoredIso3 φ) (l : LineVertex) :
    lineVertex (lineEquivOfColor3 φ hφ l) = φ (lineVertex l) :=
  (eq_lineVertex_of_color3_eq_one (hφ (lineVertex l))).symm

private def lineIsoOfColor3 {P₁ P₂ : SudokuPuzzle}
    (φ : incidenceGraph P₁ ≃g incidenceGraph P₂) (hφ : IsColoredIso3 φ) :
    completeBipartiteGraph (Fin 9) (Fin 9) ≃g
      completeBipartiteGraph (Fin 9) (Fin 9) where
  toEquiv := lineEquivOfColor3 φ hφ
  map_rel_iff' := by
    intro l₁ l₂
    conv_lhs => rw [← lineIntersectionGraph_eq_completeBipartiteGraph P₂]
    conv_rhs => rw [← lineIntersectionGraph_eq_completeBipartiteGraph P₁]
    simp only [lineIntersectionGraph_adj, (lineEquivOfColor3 φ hφ).injective.ne_iff]
    refine and_congr Iff.rfl ⟨fun ⟨c', hc₁, hc₂⟩ ↦ ?_, fun ⟨c, hc₁, hc₂⟩ ↦ ?_⟩
    · refine ⟨(cellEquivOfColor3 φ hφ).symm c', ?_, ?_⟩
      · rw [← φ.map_adj_iff, ← lineVertex_lineEquivOfColor3 φ hφ,
          ← cellVertex_cellEquivOfColor3 φ hφ, Equiv.apply_symm_apply]; exact hc₁
      · rw [← φ.map_adj_iff, ← lineVertex_lineEquivOfColor3 φ hφ,
          ← cellVertex_cellEquivOfColor3 φ hφ, Equiv.apply_symm_apply]; exact hc₂
    · refine ⟨cellEquivOfColor3 φ hφ c, ?_, ?_⟩
      · rw [lineVertex_lineEquivOfColor3 φ hφ, cellVertex_cellEquivOfColor3 φ hφ, φ.map_adj_iff]
        exact hc₁
      · rw [lineVertex_lineEquivOfColor3 φ hφ, cellVertex_cellEquivOfColor3 φ hφ, φ.map_adj_iff]
        exact hc₂

private def blockEquivOfColor4 {P₁ P₂ : SudokuPuzzle}
    (φ : incidenceGraph P₁ ≃g incidenceGraph P₂) (hφ : IsColoredIso4 φ) :
    (Fin 3 × Fin 3) ≃ (Fin 3 × Fin 3) where
  toFun b := extractBlock (φ (blockVertex b))
  invFun b := extractBlock (φ.symm (blockVertex b))
  left_inv b := by
    dsimp only
    rw [← eq_blockVertex_of_color4_eq_two (hφ (blockVertex b)), φ.symm_apply_apply]; rfl
  right_inv b := by
    dsimp only
    rw [← eq_blockVertex_of_color4_eq_two (hφ.symm (blockVertex b)), φ.apply_symm_apply]; rfl

private lemma blockVertex_blockEquivOfColor4 {P₁ P₂ : SudokuPuzzle}
    (φ : incidenceGraph P₁ ≃g incidenceGraph P₂) (hφ : IsColoredIso4 φ) (b : Fin 3 × Fin 3) :
    blockVertex (blockEquivOfColor4 φ hφ b) = φ (blockVertex b) :=
  (eq_blockVertex_of_color4_eq_two (hφ (blockVertex b))).symm

private def digitEquivOfColor4 {P₁ P₂ : SudokuPuzzle}
    (φ : incidenceGraph P₁ ≃g incidenceGraph P₂) (hφ : IsColoredIso4 φ) :
    Digit ≃ Digit where
  toFun d := extractDigit (φ (digitVertex d))
  invFun d := extractDigit (φ.symm (digitVertex d))
  left_inv d := by
    dsimp only
    rw [← eq_digitVertex_of_color4_eq_three (hφ (digitVertex d)), φ.symm_apply_apply]; rfl
  right_inv d := by
    dsimp only
    rw [← eq_digitVertex_of_color4_eq_three (hφ.symm (digitVertex d)), φ.apply_symm_apply]; rfl

private lemma digitVertex_digitEquivOfColor4 {P₁ P₂ : SudokuPuzzle}
    (φ : incidenceGraph P₁ ≃g incidenceGraph P₂) (hφ : IsColoredIso4 φ) (d : Digit) :
    digitVertex (digitEquivOfColor4 φ hφ d) = φ (digitVertex d) :=
  (eq_digitVertex_of_color4_eq_three (hφ (digitVertex d))).symm

private lemma puzzle_eq_of_cellPerm_digitEquiv {P₁ P₂ : SudokuPuzzle}
    (φ : incidenceGraph P₁ ≃g incidenceGraph P₂) (hφ : IsColoredIso4 φ)
    (g : SudokuSymmetry)
    (hcell : ∀ c : Cell, cellEquivOfColor3 φ hφ.isColoredIso3 c = g.cellPerm c)
    (hdig : digitEquivOfColor4 φ hφ = g.digitPerm) :
    g.actPuzzle P₁ = P₂ := by
  apply Matrix.ext
  intro i' j'
  rw [SudokuSymmetry.actPuzzle_apply]
  let c : Cell := g.cellPerm.symm (i', j')
  have hc : g.cellPerm c = (i', j') := g.cellPerm.apply_symm_apply (i', j')
  have hcφ : φ (cellVertex c) = cellVertex (i', j') := by
    rw [← cellVertex_cellEquivOfColor3 φ hφ.isColoredIso3 c, hcell c, hc]
  cases hp : P₁ c.1 c.2 with
  | none =>
    simp only [Option.map_none]
    by_contra hne
    obtain ⟨d', hd'⟩ := Option.ne_none_iff_exists'.mp (Ne.symm hne)
    have hadj₂ : (incidenceGraph P₂).Adj (cellVertex (i', j')) (digitVertex d') := hd'
    let d : Digit := g.digitPerm.symm d'
    have hdφ : φ (digitVertex d) = digitVertex d' := by
      rw [← digitVertex_digitEquivOfColor4 φ hφ d, hdig]
      exact congrArg digitVertex (g.digitPerm.apply_symm_apply d')
    rw [← hcφ, ← hdφ, φ.map_adj_iff] at hadj₂
    simp only [incidenceGraph_adj_cell_digit, hp] at hadj₂
    cases hadj₂
  | some d =>
    simp only [Option.map_some]
    have hadj₂ := φ.map_adj_iff.mpr (show (incidenceGraph P₁).Adj (cellVertex c) (digitVertex d)
      from hp)
    rw [hcφ, ← digitVertex_digitEquivOfColor4 φ hφ d, hdig] at hadj₂
    exact Eq.symm hadj₂

/-- Any 4-colour-preserving isomorphism `incidenceGraph P₁ ≃g incidenceGraph P₂` arises from a
`SudokuSymmetry` mapping `P₁` to `P₂`. -/
theorem exists_sudokuSymmetry_of_isColoredIso4 {P₁ P₂ : SudokuPuzzle}
    (φ : incidenceGraph P₁ ≃g incidenceGraph P₂) (hφ : IsColoredIso4 φ) :
    ∃ g : SudokuSymmetry, g.actPuzzle P₁ = P₂ := by
  let πCell := cellEquivOfColor3 φ hφ.isColoredIso3
  let ψ := lineIsoOfColor3 φ hφ.isColoredIso3
  let πB := blockEquivOfColor4 φ hφ
  let πD := digitEquivOfColor4 φ hφ
  have hline : ∀ c : Cell, ∀ l : LineVertex,
      (incidenceGraph P₂).Adj (cellVertex (πCell c)) (lineVertex (ψ l)) ↔
        (incidenceGraph P₁).Adj (cellVertex c) (lineVertex l) := fun c l ↦ by
    change (incidenceGraph P₂).Adj (cellVertex (πCell c))
      (lineVertex (lineEquivOfColor3 φ hφ.isColoredIso3 l)) ↔ _
    rw [cellVertex_cellEquivOfColor3, lineVertex_lineEquivOfColor3, φ.map_adj_iff]
  have hblk : ∀ c : Cell, blockOfCell (πCell c) = πB (blockOfCell c) := fun c ↦ by
    have hadj₂ := φ.map_adj_iff.mpr
      (show (incidenceGraph P₁).Adj (cellVertex c) (blockVertex (blockOfCell c)) from rfl)
    rw [← cellVertex_cellEquivOfColor3 φ hφ.isColoredIso3 c,
      ← blockVertex_blockEquivOfColor4 φ hφ (blockOfCell c)] at hadj₂
    exact hadj₂
  rcases completeBipartiteGraph_iso_dichotomy ψ with ⟨πR, πC, hψ⟩ | ⟨πR, πC, hψ⟩
  · have hcell : ∀ i j : Fin 9, πCell (i, j) = (πR i, πC j) := fun i j ↦ by
      have hr := (hline (i, j) (Sum.inl i)).mpr rfl
      have hc := (hline (i, j) (Sum.inr j)).mpr rfl
      rw [show ψ (Sum.inl i) = Sum.inl (πR i) from
        congrArg (fun e : LineVertex ≃ LineVertex ↦ e (Sum.inl i)) hψ] at hr
      rw [show ψ (Sum.inr j) = Sum.inr (πC j) from
        congrArg (fun e : LineVertex ≃ LineVertex ↦ e (Sum.inr j)) hψ] at hc
      exact Prod.ext hr hc
    obtain ⟨bp, rp, sp, cp, rfl, rfl⟩ := perm_bandRowEquiv_of_blockOfCell πR πC πB
      fun i j ↦ by rw [← hcell i j]; exact hblk (i, j)
    let g : SudokuSymmetry := ⟨false, bp, rp, sp, cp, πD⟩
    exact ⟨g, puzzle_eq_of_cellPerm_digitEquiv φ hφ g (fun ⟨i, j⟩ ↦ hcell i j) rfl⟩
  · have hcell : ∀ i j : Fin 9, πCell (i, j) = (πC j, πR i) := fun i j ↦ by
      have hr := (hline (i, j) (Sum.inl i)).mpr rfl
      have hc := (hline (i, j) (Sum.inr j)).mpr rfl
      rw [show ψ (Sum.inl i) = Sum.inr (πR i) from
        congrArg (fun e : LineVertex ≃ LineVertex ↦ e (Sum.inl i)) hψ] at hr
      rw [show ψ (Sum.inr j) = Sum.inl (πC j) from
        congrArg (fun e : LineVertex ≃ LineVertex ↦ e (Sum.inr j)) hψ] at hc
      exact Prod.ext hc hr
    obtain ⟨bp, rp, sp, cp, rfl, rfl⟩ := perm_bandRowEquiv_of_blockOfCell_transpose πR πC πB
      fun i j ↦ by rw [← hcell i j]; exact hblk (i, j)
    let g : SudokuSymmetry := ⟨true, bp, rp, sp, cp, πD⟩
    exact ⟨g, puzzle_eq_of_cellPerm_digitEquiv φ hφ g (fun ⟨i, j⟩ ↦ hcell i j) rfl⟩

/-- Two puzzles are related by a `SudokuSymmetry` iff their incidence graphs admit a
4-colour-preserving isomorphism (unconditionally, with no consistency assumption). -/
theorem exists_coloredIso4_iff_exists_sudokuSymmetry (P₁ P₂ : SudokuPuzzle) :
    (∃ φ : incidenceGraph P₁ ≃g incidenceGraph P₂, IsColoredIso4 φ) ↔
      ∃ g : SudokuSymmetry, g.actPuzzle P₁ = P₂ := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ exists_sudokuSymmetry_of_isColoredIso4 φ hφ, fun ⟨g, hg⟩ ↦ ?_⟩
  subst hg
  exact ⟨g.incidenceIso P₁, g.isColoredIso4_incidenceIso P₁⟩

/-! ### 5. Row consistency, 3-colour characterization, and counterexample -/

/-- A puzzle `P` is row-consistent if no row contains two distinct cells assigned the same
digit. -/
def IsRowConsistent (P : SudokuPuzzle) : Prop :=
  ∀ i j₁ j₂ d, j₁ ≠ j₂ → P i j₁ = some d → P i j₂ ≠ some d

lemma isRowConsistent_def (P : SudokuPuzzle) :
    IsRowConsistent P = ∀ i j₁ j₂ d, j₁ ≠ j₂ → P i j₁ = some d → P i j₂ ≠ some d := rfl

@[simp, grind =]
lemma isRowConsistent_iff (P : SudokuPuzzle) :
    IsRowConsistent P ↔ ∀ i j₁ j₂ d, j₁ ≠ j₂ → P i j₁ = some d → P i j₂ ≠ some d := Iff.rfl

/-- Every solvable puzzle is row-consistent. -/
theorem isRowConsistent_of_exists_isCompletion {P : SudokuPuzzle}
    (h : ∃ z, IsCompletion P z) : IsRowConsistent P := by
  obtain ⟨z, hz, hclues⟩ := h
  intro i j₁ j₂ d hne h₁ h₂
  exact hne (hz.row_injective i ((hclues i j₁ d h₁).trans (hclues i j₂ d h₂).symm))

/-- The finite set of line vertices at distance `2` from vertex `v` in `incidenceGraph P`. -/
def linesAtDistTwo (P : SudokuPuzzle) (v : IncidenceVertex) : Finset LineVertex :=
  Finset.univ.filter fun l : LineVertex ↦
    ∃ c : Cell, (incidenceGraph P).Adj v (cellVertex c) ∧
      (incidenceGraph P).Adj (cellVertex c) (lineVertex l)

lemma linesAtDistTwo_def (P : SudokuPuzzle) (v : IncidenceVertex) :
    linesAtDistTwo P v = Finset.univ.filter fun l : LineVertex ↦
      ∃ c : Cell, (incidenceGraph P).Adj v (cellVertex c) ∧
        (incidenceGraph P).Adj (cellVertex c) (lineVertex l) := rfl

@[simp, grind =]
lemma mem_linesAtDistTwo_iff (P : SudokuPuzzle) (v : IncidenceVertex) (l : LineVertex) :
    l ∈ linesAtDistTwo P v ↔
      ∃ c : Cell, (incidenceGraph P).Adj v (cellVertex c) ∧
        (incidenceGraph P).Adj (cellVertex c) (lineVertex l) := by
  simp [linesAtDistTwo]

/-- Every block vertex has degree `9` in `incidenceGraph P`. -/
theorem degree_blockVertex (P : SudokuPuzzle) (b : Fin 3 × Fin 3) :
    (incidenceGraph P).degree (blockVertex b) = 9 := by
  rcases b with ⟨k, l⟩
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  let e : (Fin 3 × Fin 3) ≃ (incidenceGraph P).neighborSet (blockVertex (k, l)) :=
    { toFun := fun p ↦
        ⟨cellVertex (Matrix.sudokuBlockEquiv 3 (k, p.1), Matrix.sudokuBlockEquiv 3 (l, p.2)),
          by rw [SimpleGraph.mem_neighborSet, incidenceGraph_adj_block_cell,
            blockOfCell_sudokuBlockEquiv]⟩
      invFun := fun ⟨v, _⟩ ↦
        let c := extractCell v
        (((Matrix.sudokuBlockEquiv 3).symm c.1).2, ((Matrix.sudokuBlockEquiv 3).symm c.2).2)
      left_inv := fun p ↦ by simp [extractCell]
      right_inv := fun ⟨v, hv⟩ ↦ by
        rcases v with c | l' | b' | d
        · have hb : blockOfCell c = (k, l) := hv
          rcases Prod.mk.inj hb with ⟨hk, hl⟩
          apply Subtype.ext
          simp only [extractCell, ← hk, ← hl, Equiv.apply_symm_apply, Prod.mk.eta]
        all_goals exact False.elim hv }
  rw [← Fintype.card_congr e]
  simp only [Fintype.card_prod, Fintype.card_fin]

/-- Every block vertex has exactly `6` line vertices at distance `2` (`3` rows and `3`
columns). -/
theorem card_linesAtDistTwo_blockVertex (P : SudokuPuzzle) (b : Fin 3 × Fin 3) :
    (linesAtDistTwo P (blockVertex b)).card = 6 := by
  rcases b with ⟨k, l⟩
  let e : (Fin 3 ⊕ Fin 3) ≃ linesAtDistTwo P (blockVertex (k, l)) :=
    { toFun := fun s ↦ match s with
        | Sum.inl i' => ⟨Sum.inl (Matrix.sudokuBlockEquiv 3 (k, i')), by
            rw [mem_linesAtDistTwo_iff]
            exact ⟨(Matrix.sudokuBlockEquiv 3 (k, i'), Matrix.sudokuBlockEquiv 3 (l, 0)),
              by rw [incidenceGraph_adj_block_cell, blockOfCell_sudokuBlockEquiv], rfl⟩⟩
        | Sum.inr j' => ⟨Sum.inr (Matrix.sudokuBlockEquiv 3 (l, j')), by
            rw [mem_linesAtDistTwo_iff]
            exact ⟨(Matrix.sudokuBlockEquiv 3 (k, 0), Matrix.sudokuBlockEquiv 3 (l, j')),
              by rw [incidenceGraph_adj_block_cell, blockOfCell_sudokuBlockEquiv], rfl⟩⟩
      invFun := fun ⟨m, _⟩ ↦ match m with
        | Sum.inl i => Sum.inl ((Matrix.sudokuBlockEquiv 3).symm i).2
        | Sum.inr j => Sum.inr ((Matrix.sudokuBlockEquiv 3).symm j).2
      left_inv := fun s ↦ by rcases s with i' | j' <;> simp
      right_inv := fun ⟨m, hm⟩ ↦ by
        rw [mem_linesAtDistTwo_iff] at hm
        rcases hm with ⟨c, hbc, hcl⟩
        have hblk : blockOfCell c = (k, l) := hbc
        rcases m with i | j
        · have hci : c.1 = i := hcl
          have hfst : ((Matrix.sudokuBlockEquiv 3).symm i).1 = k := by
            rw [← hci, ← (Prod.mk.inj hblk).1]
          apply Subtype.ext; simp [← hfst]
        · have hcj : c.2 = j := hcl
          have hfst : ((Matrix.sudokuBlockEquiv 3).symm j).1 = l := by
            rw [← hcj, ← (Prod.mk.inj hblk).2]
          apply Subtype.ext; simp [← hfst] }
  rw [← Fintype.card_coe, ← Fintype.card_congr e]
  simp

/-- In a row-consistent puzzle, any digit vertex of degree `9` has clues in all `9` rows and
therefore at least `9` line vertices at distance `2`. -/
theorem nine_le_card_linesAtDistTwo_digitVertex_of_degree_eq_nine
    {P : SudokuPuzzle} (hP : IsRowConsistent P) {d : Digit}
    (hdeg : (incidenceGraph P).degree (digitVertex d) = 9) :
    9 ≤ (linesAtDistTwo P (digitVertex d)).card := by
  let f : (incidenceGraph P).neighborSet (digitVertex d) → Fin 9 :=
    fun ⟨v, _⟩ ↦ (extractCell v).1
  have hinj : Function.Injective f := by
    rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
    rcases v₁ with ⟨i₁, j₁⟩ | l₁ | b₁ | d₁ <;> rcases v₂ with ⟨i₂, j₂⟩ | l₂ | b₂ | d₂
    all_goals
      try exact False.elim hv₁
      try exact False.elim hv₂
    have hi : i₁ = i₂ := heq; subst hi
    have hj : j₁ = j₂ := by by_contra hne; exact hP i₁ j₁ j₂ d hne hv₁ hv₂
    subst hj; rfl
  have hcard : Fintype.card ((incidenceGraph P).neighborSet (digitVertex d)) =
      Fintype.card (Fin 9) := by
    rw [SimpleGraph.card_neighborSet_eq_degree, hdeg, Fintype.card_fin]
  have hbij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩
  have hsub : (Finset.univ.image (Sum.inl : Fin 9 → LineVertex)) ⊆
      linesAtDistTwo P (digitVertex d) := by
    intro l hl
    rw [Finset.mem_image] at hl
    rcases hl with ⟨i, _, rfl⟩
    obtain ⟨⟨v, hv⟩, hfi⟩ := hbij.2 i
    rcases v with ⟨i', j'⟩ | l' | b' | d'
    · have hi : i' = i := hfi; subst hi
      rw [mem_linesAtDistTwo_iff]; exact ⟨(i', j'), hv, rfl⟩
    all_goals exact False.elim hv
  calc 9 = (Finset.univ.image (Sum.inl : Fin 9 → LineVertex)).card := by
        rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
          Fintype.card_fin]
    _ ≤ (linesAtDistTwo P (digitVertex d)).card := Finset.card_le_card hsub

private lemma degree_iso_eq {P₁ P₂ : SudokuPuzzle}
    (φ : incidenceGraph P₁ ≃g incidenceGraph P₂) (v : IncidenceVertex) :
    (incidenceGraph P₂).degree (φ v) = (incidenceGraph P₁).degree v := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree,
    ← Fintype.card_congr (φ.mapNeighborSet v)]

private lemma card_linesAtDistTwo_iso_eq {P₁ P₂ : SudokuPuzzle}
    (φ : incidenceGraph P₁ ≃g incidenceGraph P₂) (hφ : IsColoredIso3 φ)
    (v : IncidenceVertex) :
    (linesAtDistTwo P₂ (φ v)).card = (linesAtDistTwo P₁ v).card := by
  let ψ := lineEquivOfColor3 φ hφ
  have himg : linesAtDistTwo P₂ (φ v) = (linesAtDistTwo P₁ v).image ψ := by
    ext l'
    simp only [Finset.mem_image, mem_linesAtDistTwo_iff]
    constructor
    · rintro ⟨c', hvc', hc'l'⟩
      let l := ψ.symm l'
      let c := (cellEquivOfColor3 φ hφ).symm c'
      refine ⟨l, ⟨c, ?_, ?_⟩, ψ.apply_symm_apply l'⟩
      · rw [← φ.map_adj_iff, ← cellVertex_cellEquivOfColor3 φ hφ c]
        simpa [c] using hvc'
      · rw [← φ.map_adj_iff, ← cellVertex_cellEquivOfColor3 φ hφ c,
          ← lineVertex_lineEquivOfColor3 φ hφ l]
        simpa [c, l, ψ] using hc'l'
    · rintro ⟨l, ⟨c, hvc, hcl⟩, rfl⟩
      refine ⟨cellEquivOfColor3 φ hφ c, ?_, ?_⟩
      · rw [cellVertex_cellEquivOfColor3 φ hφ c, φ.map_adj_iff]; exact hvc
      · rw [cellVertex_cellEquivOfColor3 φ hφ c, lineVertex_lineEquivOfColor3 φ hφ l,
          φ.map_adj_iff]; exact hcl
  rw [himg, Finset.card_image_of_injective _ ψ.injective]

/-- Between row-consistent puzzles, any 3-colour-preserving incidence graph isomorphism
automatically preserves the 4-colouring (separating blocks from digits). -/
theorem IsColoredIso3.isColoredIso4_of_rowConsistent {P₁ P₂ : SudokuPuzzle}
    (h₁ : IsRowConsistent P₁) (h₂ : IsRowConsistent P₂)
    {φ : incidenceGraph P₁ ≃g incidenceGraph P₂} (hφ : IsColoredIso3 φ) :
    IsColoredIso4 φ := by
  intro v
  rcases v with c | l | b | d
  · rw [eq_cellVertex_of_color3_eq_zero (hφ (cellVertex c))]; simp
  · rw [eq_lineVertex_of_color3_eq_one (hφ (lineVertex l))]
    rcases extractLine (φ (lineVertex l)) with i | j <;> simp
  · have hb3 := hφ (blockVertex b)
    cases hfv : φ (blockVertex b) with
    | inl _ => simp [hfv] at hb3
    | inr w =>
      rcases w with l' | b' | d'
      · simp [hfv] at hb3
      · rfl
      · exfalso
        have hfv' : φ (blockVertex b) = digitVertex d' := hfv
        have hdeg : (incidenceGraph P₂).degree (digitVertex d') = 9 := by
          rw [← hfv', degree_iso_eq, degree_blockVertex]
        have hdist := card_linesAtDistTwo_iso_eq φ hφ (blockVertex b)
        rw [hfv', card_linesAtDistTwo_blockVertex] at hdist
        have hnine := nine_le_card_linesAtDistTwo_digitVertex_of_degree_eq_nine h₂ hdeg
        omega
  · have hd3 := hφ (digitVertex d)
    cases hfv : φ (digitVertex d) with
    | inl _ => simp [hfv] at hd3
    | inr w =>
      rcases w with l' | b' | d'
      · simp [hfv] at hd3
      · exfalso
        have hfv' : φ (digitVertex d) = blockVertex b' := hfv
        have hback : φ.symm (blockVertex b') = digitVertex d := by
          rw [← hfv']; exact φ.symm_apply_apply _
        have hdeg : (incidenceGraph P₁).degree (digitVertex d) = 9 := by
          rw [← hback, degree_iso_eq, degree_blockVertex]
        have hdist := card_linesAtDistTwo_iso_eq φ.symm hφ.symm (blockVertex b')
        rw [hback, card_linesAtDistTwo_blockVertex] at hdist
        have hnine := nine_le_card_linesAtDistTwo_digitVertex_of_degree_eq_nine h₁ hdeg
        omega
      · rfl

/-- Two row-consistent puzzles are related by a `SudokuSymmetry` iff their incidence graphs
admit a 3-colour-preserving isomorphism. -/
theorem exists_coloredIso3_iff_exists_sudokuSymmetry_of_rowConsistent
    (P₁ P₂ : SudokuPuzzle) (h₁ : IsRowConsistent P₁) (h₂ : IsRowConsistent P₂) :
    (∃ φ : incidenceGraph P₁ ≃g incidenceGraph P₂, IsColoredIso3 φ) ↔
      ∃ g : SudokuSymmetry, g.actPuzzle P₁ = P₂ := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · exact (exists_coloredIso4_iff_exists_sudokuSymmetry P₁ P₂).mp
      ⟨φ, hφ.isColoredIso4_of_rowConsistent h₁ h₂⟩
  · subst hg
    exact ⟨g.incidenceIso P₁, g.isColoredIso3_incidenceIso P₁⟩

/-- Two solvable puzzles are related by a `SudokuSymmetry` iff their incidence graphs admit a
3-colour-preserving isomorphism. -/
theorem exists_coloredIso3_iff_exists_sudokuSymmetry_of_solvable
    (P₁ P₂ : SudokuPuzzle) (h₁ : ∃ z, IsCompletion P₁ z) (h₂ : ∃ z, IsCompletion P₂ z) :
    (∃ φ : incidenceGraph P₁ ≃g incidenceGraph P₂, IsColoredIso3 φ) ↔
      ∃ g : SudokuSymmetry, g.actPuzzle P₁ = P₂ :=
  exists_coloredIso3_iff_exists_sudokuSymmetry_of_rowConsistent P₁ P₂
    (isRowConsistent_of_exists_isCompletion h₁)
    (isRowConsistent_of_exists_isCompletion h₂)

/-- Without consistency, the 3-colouring does not uniquely separate blocks from digits: a puzzle
placing digit `0` on all `9` cells of block `(0, 0)` admits a 3-colour-preserving automorphism
swapping block `(0, 0)` and digit `0`, which fails to preserve the 4-colouring. -/
theorem exists_inconsistent_coloredIso3_not_color4 :
    ∃ (P : SudokuPuzzle) (φ : incidenceGraph P ≃g incidenceGraph P),
      IsColoredIso3 φ ∧ ¬ IsColoredIso4 φ := by
  let P : SudokuPuzzle :=
    Matrix.of fun i j ↦ if blockOfCell (i, j) = (0, 0) then some 0 else none
  let σ : Equiv.Perm IncidenceVertex := Equiv.swap (blockVertex (0, 0)) (digitVertex 0)
  have hσ_adj : ∀ u v : IncidenceVertex,
      (incidenceGraph P).Adj u v → (incidenceGraph P).Adj (σ u) (σ v) := by
    have hstep : ∀ (c : Cell) (v : IncidenceVertex),
        (incidenceGraph P).Adj (cellVertex c) v →
          (incidenceGraph P).Adj (σ (cellVertex c)) (σ v) := by
      intro c v hcv
      have hσc : σ (cellVertex c) = cellVertex c :=
        Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
      rw [hσc]
      rcases v with c' | (i | j) | b | d
      · exact False.elim hcv
      · have hσv : σ (rowVertex i) = rowVertex i :=
          Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
        rwa [hσv]
      · have hσv : σ (colVertex j) = colVertex j :=
          Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
        rwa [hσv]
      · by_cases hb : b = (0, 0)
        · subst hb
          have hσv : σ (blockVertex (0, 0)) = digitVertex 0 := Equiv.swap_apply_left _ _
          rw [hσv, incidenceGraph_adj_cell_digit]
          have hblk : blockOfCell c = (0, 0) := hcv
          simp [P, hblk]
        · have hσv : σ (blockVertex b) = blockVertex b :=
            Equiv.swap_apply_of_ne_of_ne (by simp [hb]) (by simp)
          rwa [hσv]
      · simp only [incidenceGraph_adj_cell_digit, P, Matrix.of_apply] at hcv
        split_ifs at hcv with hblk
        have hd : d = 0 := Option.some.inj hcv.symm; subst hd
        have hσv : σ (digitVertex 0) = blockVertex (0, 0) := Equiv.swap_apply_right _ _
        rw [hσv, incidenceGraph_adj_cell_block]; exact hblk
    intro u v huv
    rcases u with c | l | b | d
    · exact hstep c v huv
    · rcases v with c' | l' | b' | d'
      · exact (hstep c' (lineVertex l) huv.symm).symm
      all_goals exact absurd huv (not_incidenceGraph_adj_inr_inr P _ _)
    · rcases v with c' | l' | b' | d'
      · exact (hstep c' (blockVertex b) huv.symm).symm
      all_goals exact absurd huv (not_incidenceGraph_adj_inr_inr P _ _)
    · rcases v with c' | l' | b' | d'
      · exact (hstep c' (digitVertex d) huv.symm).symm
      all_goals exact absurd huv (not_incidenceGraph_adj_inr_inr P _ _)
  let φ : incidenceGraph P ≃g incidenceGraph P :=
    { toEquiv := σ
      map_rel_iff' := by
        intro u v
        refine ⟨fun h ↦ ?_, hσ_adj u v⟩
        have h' := hσ_adj (σ u) (σ v) h
        simpa [σ] using h' }
  refine ⟨P, φ, ?_, ?_⟩
  · intro v
    by_cases hv1 : v = blockVertex (0, 0)
    · subst hv1; simp [φ, σ]
    · by_cases hv2 : v = digitVertex 0
      · subst hv2; simp [φ, σ]
      · have hfix : σ v = v := Equiv.swap_apply_of_ne_of_ne hv1 hv2
        change incidenceColor3 (σ v) = incidenceColor3 v
        rw [hfix]
  · intro h4
    have h0 := h4 (blockVertex (0, 0))
    have hleft : φ (blockVertex (0, 0)) = digitVertex 0 := by
      change σ (blockVertex (0, 0)) = digitVertex 0
      exact Equiv.swap_apply_left _ _
    rw [hleft, incidenceColor4_digitVertex, incidenceColor4_blockVertex] at h0
    exact absurd h0 (by decide)

end Papers.arxiv_2610_37411
