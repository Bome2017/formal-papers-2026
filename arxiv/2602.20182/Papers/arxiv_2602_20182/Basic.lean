module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoro Okubo, Yuzuri Kashiwagi, Nobumitsu
   Niida, "Recursive Patterns in the Chocolate Game", arXiv:2602.20182,
   https://arxiv.org/abs/2602.20182. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ImpartialGame.Grundy
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Batteries.Data.Nat.Bitwise

/-!
# Chocolate Game and Nim Criterion

This module formalizes Section 2 (*Chocolate Game and P-Positions*) of Tomoro Okubo,
Yuzuri Kashiwagi, and Nobumitsu Niida, *"Recursive Patterns in the Chocolate Game"*
(`arXiv:2602.20182`).

## Mathematical Overview

1. **Chocolate Game Digraph (`chocolateGame`)**:
   For a fixed poisoned cell `(i, j) : ℤ × ℤ`, a rectangular chocolate bar
   `[xMin, xMax] × [yMin, yMax]` is encoded by `b = (xMin, xMax, yMin, yMax) : ℤ × ℤ × ℤ × ℤ`.
   A legal move splits the bar along an axis-aligned grid line, discards the piece not
   containing `(i, j)`, and passes the remaining sub-rectangle containing `(i, j)` to the
   opponent. Reverse adjacency is well-founded via the perimeter measure
   `(b.2.1 - b.1).toNat + (b.2.2.2 - b.2.2.1).toNat`, out-neighborhoods are finite, and on valid
   bars `b.1 ≤ i ≤ b.2.1`, `b.2.2.1 ≤ j ≤ b.2.2.2` the unique terminal sink is `(i, i, j, j)`.

2. **Board, P-Positions, Geometric Pattern, and Cell Values**:
   - `board m n`: the `m × n` grid `{(i, j) ∈ ℤ² | 1 ≤ i ≤ m, 1 ≤ j ≤ n}`.
   - `IsChocolatePPosition m n p` and `pPositions m n`: P-positions of `C_{m,n}` starting from
     the full bar `(1, m, 1, n)`.
   - `pattern m n`: the compact planar union of unit squares `[i - 1, i] × [j - 1, j]` in
     `EuclideanSpace ℝ (Fin 2)` over `(i, j) ∈ pPositions m n`.
   - `cellValue m n i j`: `(i - 1).toNat ^^^ (j - 1).toNat ^^^ (m - i).toNat ^^^ (n - j).toNat`,
     together with the square binary indicator `squareValue m i j` and set scaling `scaleSet r A`.

3. **Four-Pile Nim Equivalence and Nim Criterion**:
   On valid sub-bars containing `(i, j)`, `chocolateGame i j` is isomorphic as a game digraph to
   the four-fold disjunctive sum of `Digraph.nimHeap`. Transferring Sprague–Grundy values yields
   `chocolateGame_grundy_eq`, Conway pre-game equivalence `chocolateGame_toPGame_equiv_nim`, the
   rectangular P-position characterization `mem_pPositions_iff`, and the square Nim criterion
   `nimCriterion`.

## Main declarations

- `Papers.arxiv_2602_20182.chocolateGame`
- `Papers.arxiv_2602_20182.board`, `Papers.arxiv_2602_20182.board_finite`
- `Papers.arxiv_2602_20182.IsChocolatePPosition`, `Papers.arxiv_2602_20182.pPositions`,
  `Papers.arxiv_2602_20182.pPositions_finite`
- `Papers.arxiv_2602_20182.pattern`, `Papers.arxiv_2602_20182.pattern_subset_box`,
  `Papers.arxiv_2602_20182.pattern_isCompact`
- `Papers.arxiv_2602_20182.cellValue`, `Papers.arxiv_2602_20182.squareValue`,
  `Papers.arxiv_2602_20182.scaleSet`
- `Papers.arxiv_2602_20182.chocolateGame_grundy_eq`,
  `Papers.arxiv_2602_20182.chocolateGame_toPGame_equiv_nim`,
  `Papers.arxiv_2602_20182.mem_pPositions_iff`,
  `Papers.arxiv_2602_20182.nimCriterion`,
  `Papers.arxiv_2602_20182.mem_pPositions_sq_iff_squareValue_eq_zero`
- `Papers.arxiv_2602_20182.chocolateGame_nonvacuity_witness`

## Source correspondence

- `main.tex` (Section 2, lines 61–193):
  - Definition 2.1: `chocolateGame`, `chocolateGame_wellFounded_flip`,
    `chocolateGame_isOutLocallyFinite`, `chocolateGame_isSink_iff`.
  - Definition 2.2: `board`, `IsChocolatePPosition`, `pPositions`, `pattern`, `cellValue`,
    `squareValue`, `scaleSet`.
  - Theorem 2.3: `chocolateGame_grundy_eq`, `chocolateGame_toPGame_equiv_nim`,
    `mem_pPositions_iff`, `nimCriterion`, `mem_pPositions_sq_iff_squareValue_eq_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2602_20182

open Function Set

/-! ### 1. The Chocolate Game Digraph -/

section GameDigraph

/-- The chocolate game digraph `chocolateGame i j` on rectangular sub-bars
`b = (xMin, xMax, yMin, yMax) : ℤ × ℤ × ℤ × ℤ` with fixed poisoned cell `(i, j)`. A legal move
splits along a horizontal or vertical grid line, eats the piece not containing `(i, j)`, and
passes the sub-rectangle still containing `(i, j)`. -/
def chocolateGame (i j : ℤ) : Digraph (ℤ × ℤ × ℤ × ℤ) where
  Adj b b' :=
    (b.1 < b'.1 ∧ b'.1 ≤ min i b.2.1 ∧ b'.2.1 = b.2.1 ∧ b'.2.2.1 = b.2.2.1 ∧
      b'.2.2.2 = b.2.2.2) ∨
    (max b.1 i ≤ b'.2.1 ∧ b'.2.1 < b.2.1 ∧ b'.1 = b.1 ∧ b'.2.2.1 = b.2.2.1 ∧
      b'.2.2.2 = b.2.2.2) ∨
    (b.2.2.1 < b'.2.2.1 ∧ b'.2.2.1 ≤ min j b.2.2.2 ∧ b'.1 = b.1 ∧ b'.2.1 = b.2.1 ∧
      b'.2.2.2 = b.2.2.2) ∨
    (max b.2.2.1 j ≤ b'.2.2.2 ∧ b'.2.2.2 < b.2.2.2 ∧ b'.1 = b.1 ∧ b'.2.1 = b.2.1 ∧
      b'.2.2.1 = b.2.2.1)

/-- Definitional unfolding of `chocolateGame`. -/
lemma chocolateGame_def (i j : ℤ) :
    chocolateGame i j =
      ⟨fun b b' ↦
        (b.1 < b'.1 ∧ b'.1 ≤ min i b.2.1 ∧ b'.2.1 = b.2.1 ∧ b'.2.2.1 = b.2.2.1 ∧
          b'.2.2.2 = b.2.2.2) ∨
        (max b.1 i ≤ b'.2.1 ∧ b'.2.1 < b.2.1 ∧ b'.1 = b.1 ∧ b'.2.2.1 = b.2.2.1 ∧
          b'.2.2.2 = b.2.2.2) ∨
        (b.2.2.1 < b'.2.2.1 ∧ b'.2.2.1 ≤ min j b.2.2.2 ∧ b'.1 = b.1 ∧ b'.2.1 = b.2.1 ∧
          b'.2.2.2 = b.2.2.2) ∨
        (max b.2.2.1 j ≤ b'.2.2.2 ∧ b'.2.2.2 < b.2.2.2 ∧ b'.1 = b.1 ∧ b'.2.1 = b.2.1 ∧
          b'.2.2.1 = b.2.2.1)⟩ := rfl

/-- Adjacency characterization for `chocolateGame i j`. -/
@[simp, grind =]
theorem chocolateGame_adj_iff {i j : ℤ} {b b' : ℤ × ℤ × ℤ × ℤ} :
    (chocolateGame i j).Adj b b' ↔
      (b.1 < b'.1 ∧ b'.1 ≤ min i b.2.1 ∧ b'.2.1 = b.2.1 ∧ b'.2.2.1 = b.2.2.1 ∧
        b'.2.2.2 = b.2.2.2) ∨
      (max b.1 i ≤ b'.2.1 ∧ b'.2.1 < b.2.1 ∧ b'.1 = b.1 ∧ b'.2.2.1 = b.2.2.1 ∧
        b'.2.2.2 = b.2.2.2) ∨
      (b.2.2.1 < b'.2.2.1 ∧ b'.2.2.1 ≤ min j b.2.2.2 ∧ b'.1 = b.1 ∧ b'.2.1 = b.2.1 ∧
        b'.2.2.2 = b.2.2.2) ∨
      (max b.2.2.1 j ≤ b'.2.2.2 ∧ b'.2.2.2 < b.2.2.2 ∧ b'.1 = b.1 ∧ b'.2.1 = b.2.1 ∧
        b'.2.2.1 = b.2.2.1) := .rfl

/-- Every legal move in `chocolateGame i j` strictly decreases the semi-perimeter measure
`(b.2.1 - b.1).toNat + (b.2.2.2 - b.2.2.1).toNat`, so reverse adjacency is well-founded. -/
theorem chocolateGame_wellFounded_flip (i j : ℤ) :
    WellFounded (flip (chocolateGame i j).Adj) := by
  refine Digraph.wellFounded_flip_of_measure
    (f := fun b : ℤ × ℤ × ℤ × ℤ ↦ (b.2.1 - b.1).toNat + (b.2.2.2 - b.2.2.1).toNat) ?_
  rintro ⟨x₁, x₂, y₁, y₂⟩ ⟨x₁', x₂', y₁', y₂'⟩ hadj
  rcases chocolateGame_adj_iff.mp hadj with h | h | h | h <;>
    (dsimp only at h ⊢; omega)

/-- Every position in `chocolateGame i j` has finitely many legal moves. -/
theorem chocolateGame_isOutLocallyFinite (i j : ℤ) :
    (chocolateGame i j).IsOutLocallyFinite := by
  rintro ⟨x₁, x₂, y₁, y₂⟩
  let sx := insert x₁ (Set.Icc x₁ x₂)
  let tx := insert x₂ (Set.Icc x₁ x₂)
  let sy := insert y₁ (Set.Icc y₁ y₂)
  let ty := insert y₂ (Set.Icc y₁ y₂)
  have hfin : (sx ×ˢ (tx ×ˢ (sy ×ˢ ty))).Finite :=
    ((Set.finite_Icc x₁ x₂).insert x₁).prod
      (((Set.finite_Icc x₁ x₂).insert x₂).prod
        (((Set.finite_Icc y₁ y₂).insert y₁).prod ((Set.finite_Icc y₁ y₂).insert y₂)))
  refine hfin.subset ?_
  rintro ⟨x₁', x₂', y₁', y₂'⟩ hadj
  rw [Digraph.mem_outNeighborSet_iff, chocolateGame_adj_iff] at hadj
  simp only [sx, tx, sy, ty, Set.mem_prod, Set.mem_insert_iff, Set.mem_Icc]
  rcases hadj with h | h | h | h <;> dsimp only at h
  · exact ⟨.inr ⟨by omega, by omega⟩, .inl h.2.2.1, .inl h.2.2.2.1, .inl h.2.2.2.2⟩
  · exact ⟨.inl h.2.2.1, .inr ⟨by omega, by omega⟩, .inl h.2.2.2.1, .inl h.2.2.2.2⟩
  · exact ⟨.inl h.2.2.1, .inl h.2.2.2.1, .inr ⟨by omega, by omega⟩, .inl h.2.2.2.2⟩
  · exact ⟨.inl h.2.2.1, .inl h.2.2.2.1, .inl h.2.2.2.2, .inr ⟨by omega, by omega⟩⟩

/-- On any valid bar `b` containing the poisoned cell `(i, j)`, `b` is a terminal sink of
`chocolateGame i j` if and only if `b = (i, i, j, j)` (a `1 × 1` bar). -/
theorem chocolateGame_isSink_iff {i j : ℤ} {b : ℤ × ℤ × ℤ × ℤ}
    (hb : b.1 ≤ i ∧ i ≤ b.2.1 ∧ b.2.2.1 ≤ j ∧ j ≤ b.2.2.2) :
    (chocolateGame i j).IsSink b ↔
      b.1 = i ∧ b.2.1 = i ∧ b.2.2.1 = j ∧ b.2.2.2 = j := by
  rcases b with ⟨x₁, x₂, y₁, y₂⟩
  dsimp only at hb ⊢
  refine ⟨fun hsink ↦ ?_, ?_⟩
  · by_contra hne
    have hlt : x₁ < i ∨ i < x₂ ∨ y₁ < j ∨ j < y₂ := by omega
    rcases hlt with h | h | h | h
    · exact hsink (i, x₂, y₁, y₂) (chocolateGame_adj_iff.mpr (.inl (by dsimp only; omega)))
    · exact hsink (x₁, i, y₁, y₂)
        (chocolateGame_adj_iff.mpr (.inr (.inl (by dsimp only; omega))))
    · exact hsink (x₁, x₂, j, y₂)
        (chocolateGame_adj_iff.mpr (.inr (.inr (.inl (by dsimp only; omega)))))
    · exact hsink (x₁, x₂, y₁, j)
        (chocolateGame_adj_iff.mpr (.inr (.inr (.inr (by dsimp only; omega)))))
  · rintro ⟨rfl, rfl, rfl, rfl⟩ ⟨x₁', x₂', y₁', y₂'⟩ hadj
    rcases chocolateGame_adj_iff.mp hadj with h | h | h | h <;>
      (dsimp only at h; omega)

end GameDigraph

/-! ### 2. Board, P-Positions, Pattern, Cell Values, and Scaling -/

section Definitions

/-- The `m × n` board `B_{m,n} = {(i, j) ∈ ℤ² | 1 ≤ i ≤ m, 1 ≤ j ≤ n}` of the chocolate game. -/
def board (m n : ℕ) : Set (ℤ × ℤ) :=
  {p : ℤ × ℤ | 1 ≤ p.1 ∧ p.1 ≤ m ∧ 1 ≤ p.2 ∧ p.2 ≤ n}

/-- Definitional unfolding of `board`. -/
lemma board_def (m n : ℕ) :
    board m n = {p : ℤ × ℤ | 1 ≤ p.1 ∧ p.1 ≤ m ∧ 1 ≤ p.2 ∧ p.2 ≤ n} := rfl

/-- Membership characterization for `board m n`. -/
@[simp, grind =]
theorem mem_board_iff {m n : ℕ} {p : ℤ × ℤ} :
    p ∈ board m n ↔ 1 ≤ p.1 ∧ p.1 ≤ m ∧ 1 ≤ p.2 ∧ p.2 ≤ n := .rfl

/-- Every board `board m n` is a finite subset of `ℤ × ℤ`. -/
theorem board_finite (m n : ℕ) : (board m n).Finite := by
  refine ((Set.finite_Icc (1 : ℤ) m).prod (Set.finite_Icc (1 : ℤ) n)).subset ?_
  intro p hp
  rw [mem_board_iff] at hp
  exact ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2⟩⟩

/-- Predicate stating that cell `p = (i, j)` is a P-position (second-player win) in the
chocolate game `C_{m,n}` played on the full `m × n` bar `(1, m, 1, n)`. -/
def IsChocolatePPosition (m n : ℕ) (p : ℤ × ℤ) : Prop :=
  (chocolateGame p.1 p.2).IsPPosition (chocolateGame_wellFounded_flip p.1 p.2)
    (1, (m : ℤ), 1, (n : ℤ))

/-- Definitional unfolding of `IsChocolatePPosition`. -/
lemma isChocolatePPosition_def (m n : ℕ) (p : ℤ × ℤ) :
    IsChocolatePPosition m n p =
      (chocolateGame p.1 p.2).IsPPosition (chocolateGame_wellFounded_flip p.1 p.2)
        (1, (m : ℤ), 1, (n : ℤ)) := rfl

/-- The set `P_{m,n} ⊂ B_{m,n}` of all P-positions of the `m × n` chocolate game. -/
def pPositions (m n : ℕ) : Set (ℤ × ℤ) :=
  {p | p ∈ board m n ∧ IsChocolatePPosition m n p}

/-- Definitional unfolding of `pPositions`. -/
lemma pPositions_def (m n : ℕ) :
    pPositions m n = {p | p ∈ board m n ∧ IsChocolatePPosition m n p} := rfl

/-- Characterization of membership in `pPositions m n` via `board` and `IsChocolatePPosition`. -/
theorem mem_pPositions_iff_board_and_pPosition {m n : ℕ} {p : ℤ × ℤ} :
    p ∈ pPositions m n ↔ p ∈ board m n ∧ IsChocolatePPosition m n p := .rfl

/-- Every P-position of `C_{m,n}` lies on `board m n`. -/
theorem pPositions_subset_board (m n : ℕ) : pPositions m n ⊆ board m n :=
  fun _ hp ↦ hp.1

/-- The set `pPositions m n` of P-positions is finite. -/
theorem pPositions_finite (m n : ℕ) : (pPositions m n).Finite :=
  (board_finite m n).subset (pPositions_subset_board m n)

/-- The geometric pattern `R_{m,n} ⊂ ℝ²` associated with `pPositions m n`, obtained by replacing
each P-position `(i, j)` with the unit square `[i - 1, i] × [j - 1, j]`. -/
def pattern (m n : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | ∃ i j : ℤ, (i, j) ∈ pPositions m n ∧
    ∃ x y : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧ q = !₂[(i : ℝ) - x, (j : ℝ) - y]}

/-- Definitional unfolding of `pattern`. -/
lemma pattern_def (m n : ℕ) :
    pattern m n =
      {q | ∃ i j : ℤ, (i, j) ∈ pPositions m n ∧
        ∃ x y : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧ q = !₂[(i : ℝ) - x, (j : ℝ) - y]} := rfl

/-- Membership characterization for `pattern m n`. -/
@[simp, grind =]
theorem mem_pattern_iff {m n : ℕ} {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ pattern m n ↔
      ∃ i j : ℤ, (i, j) ∈ pPositions m n ∧
        ∃ x y : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧ q = !₂[(i : ℝ) - x, (j : ℝ) - y] := .rfl

/-- Every point of `pattern m n` lies inside the rectangle `[0, m] × [0, n]`. -/
theorem pattern_subset_box {m n : ℕ} {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ pattern m n) :
    q 0 ∈ Set.Icc (0 : ℝ) m ∧ q 1 ∈ Set.Icc (0 : ℝ) n := by
  rcases mem_pattern_iff.mp hq with ⟨i, j, hij, x, y, hx0, hx1, hy0, hy1, rfl⟩
  have hb := mem_board_iff.mp (pPositions_subset_board m n hij)
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hb.1
  have him : (i : ℝ) ≤ m := by exact_mod_cast hb.2.1
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hb.2.2.1
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast hb.2.2.2
  simp only [Set.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith)

/-- Every pattern `pattern m n` is a compact subset of `EuclideanSpace ℝ (Fin 2)`. -/
theorem pattern_isCompact (m n : ℕ) : IsCompact (pattern m n) := by
  let cellSq : ℤ × ℤ → Set (EuclideanSpace ℝ (Fin 2)) := fun p ↦
    (fun uv : ℝ × ℝ ↦ !₂[(p.1 : ℝ) - uv.1, (p.2 : ℝ) - uv.2]) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
  have hpat : pattern m n = ⋃ p ∈ pPositions m n, cellSq p := by
    ext q
    simp only [cellSq, mem_pattern_iff, Set.mem_iUnion₂, Set.mem_image, Set.mem_prod,
      Set.mem_Icc, Prod.exists]
    constructor
    · rintro ⟨i, j, hij, x, y, hx0, hx1, hy0, hy1, rfl⟩
      exact ⟨i, j, hij, x, y, ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, rfl⟩
    · rintro ⟨i, j, hij, x, y, ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, rfl⟩
      exact ⟨i, j, hij, x, y, hx0, hx1, hy0, hy1, rfl⟩
  rw [hpat]
  refine (pPositions_finite m n).isCompact_biUnion fun p _ ↦ ?_
  refine (isCompact_Icc.prod isCompact_Icc).image ?_
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun k ↦ ?_)
  fin_cases k
  · exact continuous_const.sub continuous_fst
  · exact continuous_const.sub continuous_snd

/-- The four-pile Nim cell value `(i - 1) ⊕ (j - 1) ⊕ (m - i) ⊕ (n - j)` of cell `(i, j)` in
`C_{m,n}`. -/
def cellValue (m n : ℕ) (i j : ℤ) : ℕ :=
  (i - 1).toNat ^^^ (j - 1).toNat ^^^ (m - i).toNat ^^^ (n - j).toNat

/-- Definitional unfolding of `cellValue`. -/
lemma cellValue_def (m n : ℕ) (i j : ℤ) :
    cellValue m n i j =
      (i - 1).toNat ^^^ (j - 1).toNat ^^^ (m - i).toNat ^^^ (n - j).toNat := rfl

/-- The binary indicator `v_m(i, j)` in the square game `C_{m,m}`, equal to `0` when
`cellValue m m i j = 0` and `1` otherwise. -/
def squareValue (m : ℕ) (i j : ℤ) : ℕ :=
  if cellValue m m i j = 0 then 0 else 1

/-- Definitional unfolding of `squareValue`. -/
lemma squareValue_def (m : ℕ) (i j : ℤ) :
    squareValue m i j = if cellValue m m i j = 0 then 0 else 1 := rfl

/-- `squareValue m i j` vanishes if and only if `cellValue m m i j = 0`. -/
@[simp, grind =]
theorem squareValue_eq_zero_iff {m : ℕ} {i j : ℤ} :
    squareValue m i j = 0 ↔ cellValue m m i j = 0 := by
  rw [squareValue_def]
  split_ifs with h <;> simp [h]

/-- `squareValue m i j` equals `1` if and only if `cellValue m m i j ≠ 0`. -/
@[simp, grind =]
theorem squareValue_eq_one_iff {m : ℕ} {i j : ℤ} :
    squareValue m i j = 1 ↔ cellValue m m i j ≠ 0 := by
  rw [squareValue_def]
  split_ifs with h <;> simp [h]

/-- `squareValue m i j` takes values in `{0, 1}`. -/
theorem squareValue_eq_zero_or_one (m : ℕ) (i j : ℤ) :
    squareValue m i j = 0 ∨ squareValue m i j = 1 := by
  rw [squareValue_def]
  split_ifs <;> simp

section ScaleSet
open scoped Pointwise

/-- Scalar dilation `rA = {r • x | x ∈ A}` of a subset `A`. -/
def scaleSet {E : Type*} [SMul ℝ E] (r : ℝ) (A : Set E) : Set E :=
  (r • ·) '' A

/-- Definitional unfolding of `scaleSet`. -/
lemma scaleSet_def {E : Type*} [SMul ℝ E] (r : ℝ) (A : Set E) :
    scaleSet r A = (r • ·) '' A := rfl

/-- Compatibility of `scaleSet` with pointwise set scalar multiplication `r • A`. -/
theorem scaleSet_eq_smul {E : Type*} [SMul ℝ E] (r : ℝ) (A : Set E) :
    scaleSet r A = r • A := rfl

/-- Membership characterization for `scaleSet r A`. -/
@[simp, grind =]
theorem mem_scaleSet_iff {E : Type*} [SMul ℝ E] {r : ℝ} {A : Set E} {x : E} :
    x ∈ scaleSet r A ↔ ∃ y ∈ A, r • y = x :=
  Set.mem_image _ _ _

/-- Membership characterization for `scaleSet r A` when `r ≠ 0`. -/
theorem mem_scaleSet_iff_of_ne_zero {E : Type*} [MulAction ℝ E] {r : ℝ} (hr : r ≠ 0)
    {A : Set E} {x : E} :
    x ∈ scaleSet r A ↔ r⁻¹ • x ∈ A := by
  rw [mem_scaleSet_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [inv_smul_smul₀ hr]
  · intro hx
    exact ⟨r⁻¹ • x, hx, smul_inv_smul₀ hr x⟩

/-- Dilation by `1` is the identity on sets. -/
@[simp, grind =]
theorem scaleSet_one {E : Type*} [MulAction ℝ E] (A : Set E) :
    scaleSet 1 A = A := by
  ext x
  simp

/-- Dilation respects scalar multiplication: `(r * s)A = r(sA)`. -/
theorem scaleSet_mul {E : Type*} [MulAction ℝ E] (r s : ℝ) (A : Set E) :
    scaleSet (r * s) A = scaleSet r (scaleSet s A) := by
  ext x
  simp only [mem_scaleSet_iff, mul_smul]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨s • y, ⟨y, hy, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, rfl⟩

end ScaleSet

end Definitions

/-! ### 3. Four-Pile Nim Equivalence and Theorem 2.3 -/

section NimEquivalence

private def validBar (i j : ℤ) : Set (ℤ × ℤ × ℤ × ℤ) :=
  {b | b.1 ≤ i ∧ i ≤ b.2.1 ∧ b.2.2.1 ≤ j ∧ j ≤ b.2.2.2}

private lemma validBar_forward_closed {i j : ℤ} {b b' : ℤ × ℤ × ℤ × ℤ}
    (hb : b ∈ validBar i j) (hadj : (chocolateGame i j).Adj b b') :
    b' ∈ validBar i j := by
  rcases b with ⟨x₁, x₂, y₁, y₂⟩
  rcases b' with ⟨x₁', x₂', y₁', y₂'⟩
  dsimp only [validBar, Set.mem_ofPred_eq] at hb ⊢
  rcases chocolateGame_adj_iff.mp hadj with h | h | h | h <;>
    (dsimp only at h; omega)

private abbrev Nim4 : Digraph (ℕ × ℕ × ℕ × ℕ) :=
  Digraph.nimHeap.cartSum (Digraph.nimHeap.cartSum (Digraph.nimHeap.cartSum Digraph.nimHeap))

private def barToNim4 (i j : ℤ) (b : validBar i j) : ℕ × ℕ × ℕ × ℕ :=
  ((i - b.1.1).toNat, (j - b.1.2.2.1).toNat, (b.1.2.1 - i).toNat, (b.1.2.2.2 - j).toNat)

private def nim4ToBar (i j : ℤ) (p : ℕ × ℕ × ℕ × ℕ) : validBar i j :=
  ⟨(i - (p.1 : ℤ), i + (p.2.2.1 : ℤ), j - (p.2.1 : ℤ), j + (p.2.2.2 : ℤ)), by
    dsimp only [validBar, Set.mem_ofPred_eq]
    omega⟩

private def chocolateBarIsoNim4 (i j : ℤ) :
    ((chocolateGame i j).induce (validBar i j)).Iso Nim4 where
  toFun := barToNim4 i j
  invFun := nim4ToBar i j
  left_inv := by
    rintro ⟨⟨x₁, x₂, y₁, y₂⟩, h⟩
    dsimp only [validBar, Set.mem_ofPred_eq] at h
    apply Subtype.ext
    dsimp only [nim4ToBar, barToNim4]
    ext <;> dsimp only <;> omega
  right_inv := by
    rintro ⟨a, b, c, d⟩
    dsimp only [barToNim4, nim4ToBar]
    ext <;> dsimp only <;> omega
  map_rel_iff' := by
    rintro ⟨⟨x₁, x₂, y₁, y₂⟩, hu⟩ ⟨⟨x₁', x₂', y₁', y₂'⟩, hv⟩
    dsimp only [validBar, Set.mem_ofPred_eq] at hu hv
    dsimp only [Equiv.coe_fn_mk, barToNim4]
    rw [Digraph.induce_adj, chocolateGame_adj_iff]
    simp only [Digraph.cartSum_adj_iff, Digraph.nimHeap_adj_iff, Prod.mk.injEq]
    have hx₁_lt : (i - x₁').toNat < (i - x₁).toNat ↔ x₁ < x₁' := by omega
    have hx₁_eq : (i - x₁).toNat = (i - x₁').toNat ↔ x₁' = x₁ := by omega
    have hy₁_lt : (j - y₁').toNat < (j - y₁).toNat ↔ y₁ < y₁' := by omega
    have hy₁_eq : (j - y₁).toNat = (j - y₁').toNat ↔ y₁' = y₁ := by omega
    have hx₂_lt : (x₂' - i).toNat < (x₂ - i).toNat ↔ x₂' < x₂ := by omega
    have hx₂_eq : (x₂ - i).toNat = (x₂' - i).toNat ↔ x₂' = x₂ := by omega
    have hy₂_lt : (y₂' - j).toNat < (y₂ - j).toNat ↔ y₂' < y₂ := by omega
    have hy₂_eq : (y₂ - j).toNat = (y₂' - j).toNat ↔ y₂' = y₂ := by omega
    rw [hx₁_lt, hx₁_eq, hy₁_lt, hy₁_eq, hx₂_lt, hx₂_eq, hy₂_lt, hy₂_eq,
      min_eq_left hu.2.1, max_eq_right hu.1, min_eq_left hu.2.2.2, max_eq_right hu.2.2.1]
    have hv1 : x₁' ≤ i := hv.1
    have hv2 : i ≤ x₂' := hv.2.1
    have hv3 : y₁' ≤ j := hv.2.2.1
    have hv4 : j ≤ y₂' := hv.2.2.2
    constructor
    · intro h
      rcases h with ⟨h1, h2, h3, h4⟩ | ⟨rfl, h⟩
      · exact .inl ⟨h1, hv1, h3, h2, h4⟩
      · rcases h with ⟨h1, h2, h3⟩ | ⟨rfl, h⟩
        · exact .inr (.inr (.inl ⟨h1, hv3, rfl, h2, h3⟩))
        · rcases h with ⟨h1, h2⟩ | ⟨rfl, h1⟩
          · exact .inr (.inl ⟨hv2, h1, rfl, rfl, h2⟩)
          · exact .inr (.inr (.inr ⟨hv4, h1, rfl, rfl, rfl⟩))
    · intro h
      rcases h with ⟨h1, _, h3, h4, h5⟩ | h
      · exact .inl ⟨h1, h4, h3, h5⟩
      · rcases h with ⟨_, h2, h3, h4, h5⟩ | h
        · exact .inr ⟨h3, .inr ⟨h4, .inl ⟨h2, h5⟩⟩⟩
        · rcases h with ⟨h1, _, h3, h4, h5⟩ | ⟨_, h2, h3, h4, h5⟩
          · exact .inr ⟨h3, .inl ⟨h1, h4, h5⟩⟩
          · exact .inr ⟨h3, .inr ⟨h5, .inr ⟨h4, h2⟩⟩⟩

private lemma induce_grundy_eq {V : Type*} {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) {S : Set V}
    (hS : ∀ ⦃s t : V⦄, s ∈ S → G.Adj s t → t ∈ S)
    (hwfS : WellFounded (flip (G.induce S).Adj))
    (hfinS : (G.induce S).IsOutLocallyFinite) (x : S) :
    (G.induce S).grundy hwfS hfinS x = G.grundy hwf hfin x.1 := by
  induction x using hwfS.induction with
  | h x ih =>
    refine Digraph.grundy_eq_iff.mpr ⟨fun y hxy ↦ ?_, fun b hb ↦ ?_⟩
    · rw [ih y hxy]
      exact Digraph.grundy_ne_of_adj (Digraph.induce_adj.mp hxy)
    · obtain ⟨t, hxt, rfl⟩ := Digraph.exists_adj_grundy_eq hb
      have htS : t ∈ S := hS x.2 hxt
      exact ⟨⟨t, htS⟩, Digraph.induce_adj.mpr hxt, ih ⟨t, htS⟩ (Digraph.induce_adj.mpr hxt)⟩

private lemma grundy_nim4_eq (hwf : WellFounded (flip Nim4.Adj))
    (hfin : Nim4.IsOutLocallyFinite) (a b c d : ℕ) :
    Nim4.grundy hwf hfin (a, b, c, d) = a ^^^ b ^^^ c ^^^ d := by
  have hwf1 := Digraph.nimHeap_wellFounded_flip
  have hfin1 := Digraph.nimHeap_isOutLocallyFinite
  have hwf2 := Digraph.cartSum_wellFounded_flip hwf1 hwf1
  have hfin2 := hfin1.cartSum hfin1
  have hwf3 := Digraph.cartSum_wellFounded_flip hwf1 hwf2
  have hfin3 := hfin1.cartSum hfin2
  rw [Digraph.grundy_cartSum (hwfG := hwf1) (hfinG := hfin1) (hwfH := hwf3) (hfinH := hfin3),
    Digraph.grundy_cartSum (hwfG := hwf1) (hfinG := hfin1) (hwfH := hwf2) (hfinH := hfin2),
    Digraph.grundy_cartSum (hwfG := hwf1) (hfinG := hfin1) (hwfH := hwf1) (hfinH := hfin1),
    Digraph.grundy_nimHeap, Digraph.grundy_nimHeap, Digraph.grundy_nimHeap,
    Digraph.grundy_nimHeap, Nat.xor_assoc, Nat.xor_assoc]

/-- **Sprague–Grundy Evaluation of the Chocolate Game.** For any cell `(i, j) ∈ board m n`, the
Grundy value of the full bar `(1, m, 1, n)` in `chocolateGame i j` equals `cellValue m n i j`. -/
theorem chocolateGame_grundy_eq {m n : ℕ} {i j : ℤ} (hij : (i, j) ∈ board m n) :
    (chocolateGame i j).grundy (chocolateGame_wellFounded_flip i j)
      (chocolateGame_isOutLocallyFinite i j) (1, (m : ℤ), 1, (n : ℤ)) =
      cellValue m n i j := by
  have hb : (1, (m : ℤ), 1, (n : ℤ)) ∈ validBar i j := by
    rw [mem_board_iff] at hij
    exact hij
  let G := chocolateGame i j
  let hwf := chocolateGame_wellFounded_flip i j
  let hfin := chocolateGame_isOutLocallyFinite i j
  let S := validBar i j
  let hwfS : WellFounded (flip (G.induce S).Adj) :=
    Subrelation.wf (fun {_ _} h ↦ Digraph.induce_adj.mp h) (InvImage.wf Subtype.val hwf)
  let hfinS : (G.induce S).IsOutLocallyFinite := by
    intro x
    have heq : (G.induce S).outNeighborSet x = Subtype.val ⁻¹' G.outNeighborSet x.1 := by
      ext y
      simp only [Digraph.mem_outNeighborSet_iff, Digraph.induce_adj, Set.mem_preimage]
    rw [heq]
    exact (hfin x.1).preimage Subtype.val_injective.injOn
  let hwfN := Digraph.cartSum_wellFounded_flip Digraph.nimHeap_wellFounded_flip
    (Digraph.cartSum_wellFounded_flip Digraph.nimHeap_wellFounded_flip
      (Digraph.cartSum_wellFounded_flip Digraph.nimHeap_wellFounded_flip
        Digraph.nimHeap_wellFounded_flip))
  let hfinN := Digraph.nimHeap_isOutLocallyFinite.cartSum
    (Digraph.nimHeap_isOutLocallyFinite.cartSum
      (Digraph.nimHeap_isOutLocallyFinite.cartSum Digraph.nimHeap_isOutLocallyFinite))
  have hind : (G.induce S).grundy hwfS hfinS ⟨(1, (m : ℤ), 1, (n : ℤ)), hb⟩ =
      G.grundy hwf hfin (1, (m : ℤ), 1, (n : ℤ)) :=
    induce_grundy_eq hwf hfin (fun {_ _} ↦ validBar_forward_closed) hwfS hfinS
      ⟨(1, (m : ℤ), 1, (n : ℤ)), hb⟩
  have hiso := (chocolateBarIsoNim4 i j).grundy_eq hwfS hfinS hwfN hfinN
    ⟨(1, (m : ℤ), 1, (n : ℤ)), hb⟩
  rw [← hind, ← hiso]
  exact grundy_nim4_eq hwfN hfinN (i - 1).toNat (j - 1).toNat ((m : ℤ) - i).toNat
    ((n : ℤ) - j).toNat

/-- For any cell `(i, j) ∈ board m n`, the realized Conway pre-game of `chocolateGame i j` at
`(1, m, 1, n)` is equivalent to the Nim heap of size `cellValue m n i j`. -/
theorem chocolateGame_toPGame_equiv_nim {m n : ℕ} {i j : ℤ} (hij : (i, j) ∈ board m n) :
    ((chocolateGame i j).toPGame (chocolateGame_wellFounded_flip i j)
      (1, (m : ℤ), 1, (n : ℤ))).Equiv
      (SetTheory.PGame.nim (cellValue m n i j : Ordinal.{0})) := by
  rw [← chocolateGame_grundy_eq hij]
  exact Digraph.toPGame_equiv_nim_grundy (chocolateGame_wellFounded_flip i j)
    (chocolateGame_isOutLocallyFinite i j) (1, (m : ℤ), 1, (n : ℤ))

/-- For any cell `(i, j) ∈ board m n`, `(i, j)` is a P-position of `C_{m,n}` if and only if
`cellValue m n i j = 0`. -/
theorem mem_pPositions_iff {m n : ℕ} {i j : ℤ} (hij : (i, j) ∈ board m n) :
    (i, j) ∈ pPositions m n ↔ cellValue m n i j = 0 := by
  rw [mem_pPositions_iff_board_and_pPosition, and_iff_right hij, isChocolatePPosition_def,
    ← Digraph.grundy_eq_zero_iff_isPPosition (hfin := chocolateGame_isOutLocallyFinite i j),
    chocolateGame_grundy_eq hij]

/-- **Nim Criterion for the Square Chocolate Game.** For any cell `(i, j) ∈ board m m`,
`(i, j)` is a P-position of `C_{m,m}` if and only if
`(i - 1).toNat ^^^ (j - 1).toNat ^^^ (m - i).toNat ^^^ (m - j).toNat = 0`. -/
theorem nimCriterion {m : ℕ} {i j : ℤ} (hij : (i, j) ∈ board m m) :
    (i, j) ∈ pPositions m m ↔
      (i - 1).toNat ^^^ (j - 1).toNat ^^^ (m - i).toNat ^^^ (m - j).toNat = 0 :=
  mem_pPositions_iff hij

/-- Binary indicator characterization of P-positions in `C_{m,m}`: `(i, j) ∈ pPositions m m` if
and only if `squareValue m i j = 0`. -/
theorem mem_pPositions_sq_iff_squareValue_eq_zero {m : ℕ} {i j : ℤ}
    (hij : (i, j) ∈ board m m) :
    (i, j) ∈ pPositions m m ↔ squareValue m i j = 0 := by
  rw [mem_pPositions_iff hij, squareValue_eq_zero_iff]

end NimEquivalence

/-! ### 4. Intended-Domain Non-Vacuity Witness -/

section Witness

/-- Concrete non-vacuity witness on the `3 × 3` square chocolate game `C_{3,3}` (`0 < 3`) and
`1 × 2` rectangular game `C_{1,2}`:
- `(1, 1)` and `(2, 2)` are P-positions of `C_{3,3}`, with `(2, 2)` corresponding to a
  non-terminal starting bar `(1, 3, 1, 3)` of Grundy value `0` and Conway equivalence `0`;
- `(1, 2)` is an N-position of `C_{3,3}` with Grundy value `2`, admitting the winning move
  `(1, 3, 1, 3) → (1, 1, 1, 3)` to the P-position `(1, 2) ∈ pPositions 1 3`;
- `pPositions 1 2 = ∅`. -/
theorem chocolateGame_nonvacuity_witness :
    (1, 1) ∈ pPositions 3 3 ∧
      (2, 2) ∈ pPositions 3 3 ∧
      ¬ (chocolateGame 2 2).IsSink (1, 3, 1, 3) ∧
      (chocolateGame 2 2).grundy (chocolateGame_wellFounded_flip 2 2)
        (chocolateGame_isOutLocallyFinite 2 2) (1, 3, 1, 3) = 0 ∧
      ((chocolateGame 2 2).toPGame (chocolateGame_wellFounded_flip 2 2) (1, 3, 1, 3)).Equiv 0 ∧
      (1, 2) ∉ pPositions 3 3 ∧
      (chocolateGame 1 2).IsNPosition (chocolateGame_wellFounded_flip 1 2) (1, 3, 1, 3) ∧
      (chocolateGame 1 2).grundy (chocolateGame_wellFounded_flip 1 2)
        (chocolateGame_isOutLocallyFinite 1 2) (1, 3, 1, 3) = 2 ∧
      (chocolateGame 1 2).Adj (1, 3, 1, 3) (1, 1, 1, 3) ∧
      (1, 2) ∈ pPositions 1 3 ∧
      pPositions 1 2 = ∅ := by
  have hb11 : ((1 : ℤ), (1 : ℤ)) ∈ board 3 3 := by simp
  have hb22 : ((2 : ℤ), (2 : ℤ)) ∈ board 3 3 := by simp
  have hb12 : ((1 : ℤ), (2 : ℤ)) ∈ board 3 3 := by simp
  have hb13 : ((1 : ℤ), (2 : ℤ)) ∈ board 1 3 := by simp
  have hg22 : (chocolateGame 2 2).grundy (chocolateGame_wellFounded_flip 2 2)
      (chocolateGame_isOutLocallyFinite 2 2) (1, 3, 1, 3) = 0 :=
    (chocolateGame_grundy_eq hb22).trans (by decide)
  have hg12 : (chocolateGame 1 2).grundy (chocolateGame_wellFounded_flip 1 2)
      (chocolateGame_isOutLocallyFinite 1 2) (1, 3, 1, 3) = 2 :=
    (chocolateGame_grundy_eq hb12).trans (by decide)
  refine ⟨?_, ?_, ?_, hg22, ?_, ?_, ?_, hg12, ?_, ?_, ?_⟩
  · rw [nimCriterion hb11]
    decide
  · rw [nimCriterion hb22]
    decide
  · rw [chocolateGame_isSink_iff (by decide)]
    decide
  · exact (Digraph.toPGame_equiv_zero_iff_isPPosition _ _).mpr
      ((Digraph.grundy_eq_zero_iff_isPPosition
        (hfin := chocolateGame_isOutLocallyFinite 2 2)).mp hg22)
  · rw [nimCriterion hb12]
    decide
  · exact (Digraph.grundy_ne_zero_iff_isNPosition
      (hfin := chocolateGame_isOutLocallyFinite 1 2)).mp (by omega)
  · exact chocolateGame_adj_iff.mpr (.inr (.inl (by dsimp only; omega)))
  · rw [mem_pPositions_iff hb13]
    decide
  · ext ⟨i, j⟩
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hp
    have hb : (i, j) ∈ board 1 2 := pPositions_subset_board 1 2 hp
    have hcell : cellValue 1 2 i j = 0 := (mem_pPositions_iff hb).mp hp
    rw [mem_board_iff] at hb
    dsimp only at hb
    have hij : (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) := by omega
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert hcell <;> decide

end Witness

end Papers.arxiv_2602_20182
