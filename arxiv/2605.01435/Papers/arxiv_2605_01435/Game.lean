module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kahori Komaki, Ryohei Miyadera, Aoi
   Murakami, "Variants of Wythoff's Games with Different Terminal Sets", arXiv:2605.01435 (v1),
   https://arxiv.org/abs/2605.01435. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ImpartialGame.Grundy

import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-!
# Wythoff's Game with Triangular Terminal Sets: Game Digraph and P-Position Foundations

This module formalizes Sections 1 and 2 and the game-theoretic coordinate properties of
`arXiv:2605.01435v1` (*Variants of Wythoff's Games with Different Terminal Sets* by Kahori Komaki,
Ryohei Miyadera, and Aoi Murakami) directly on the canonical impartial game digraph framework
`Digraph (ℕ × ℕ)`, `Digraph.IsPPosition`, `Digraph.IsNPosition`, and `Digraph.grundy`.

## Main declarations

- `Papers.arxiv_2605_01435.wythoffM1`, `wythoffM2`, `wythoffM3`, `wythoffMove`: horizontal,
  vertical, diagonal, and combined moves of Wythoff's game.
- `Papers.arxiv_2605_01435.wythoffTerminalSet`, `wythoffVariantMove`: triangular terminal set
  `{(x, y) | x + y ≤ k}` and move set of the variant Wythoff game.
- `Papers.arxiv_2605_01435.wythoffDigraph`, `wythoffVariantDigraph`: game digraphs with
  well-foundedness (`wythoffVariantDigraph_wellFounded_flip`), out-local finiteness
  (`wythoffVariantDigraph_isOutLocallyFinite`), sink characterization
  (`wythoffVariantDigraph_isSink_iff`), and coordinate-swap automorphism
  (`wythoffVariantSwapIso`).
- `Papers.arxiv_2605_01435.wythoffVariant_grundy_eq_zero_iff_isPPosition`,
  `wythoffDigraph_grundy_eq_zero_iff_isPPosition`: Sprague–Grundy characterization
  `G(p) = 0 ↔ IsPPosition p` on the variant and classical Wythoff digraphs.
- `Papers.arxiv_2605_01435.wythoffVariant_isPPosition_eq_snd_of_eq_fst`,
  `wythoffVariant_isPPosition_eq_fst_of_eq_snd`, `wythoffVariant_exists_isPPosition_fst`,
  `wythoffVariant_exists_isPPosition_snd`: uniqueness (outside terminal pairs) and row/column
  existence of P-positions, together with the counterexample
  `wythoffVariant_isPPosition_not_unique_on_terminal`.

## Source correspondence

- `variant_of_Wythoff.tex` (`arXiv:2605.01435v1`):
  - Definition `\label{wythoff}`: `wythoffMove`, `wythoffDigraph`.
  - Definition `\label{wythoffvar}`: `wythoffTerminalSet`, `wythoffVariantMove`,
    `wythoffVariantDigraph`.
  - Definition `\label{movewythoff}`: `wythoffM1`, `wythoffM2`, `wythoffM3`, `wythoffMove`.
  - Remark `\label{explainm1m2m3}`: `wythoffM3_eq_empty_iff`, `wythoffDigraph_isSink_iff`,
    `wythoffVariantDigraph_isSink_iff`.
  - Definitions `\label{NPpositions}`, `\label{defofmexgrundy}` and
    Theorem `\label{theoremofsumg}`: canonical `Digraph.IsPPosition`, `Digraph.IsNPosition`,
    `Finset.mex`, `Nat.mex`, `Digraph.grundy`, and `Digraph.grundy_eq_zero_iff_isPPosition`,
    specialized in `wythoffVariant_grundy_eq_zero_iff_isPPosition` and
    `wythoffDigraph_grundy_eq_zero_iff_isPPosition`.
  - Lemma `\label{positionsofpposition}`: `wythoffVariant_isPPosition_eq_snd_of_eq_fst`,
    `wythoffVariant_isPPosition_eq_fst_of_eq_snd`, `wythoffVariant_exists_isPPosition_fst`,
    `wythoffVariant_exists_isPPosition_snd`.

## Formalization Notes

- In Lemma `\label{positionsofpposition}` (i) (`variant_of_Wythoff.tex:504-505`), coordinate
  uniqueness is stated for all P-positions without excluding pairs of terminal positions. When
  `k ≥ 1`, both `(0, 0)` and `(0, 1)` are terminal P-positions with equal first coordinate and
  distinct second coordinates (`wythoffVariant_isPPosition_not_unique_on_terminal`). The sharp
  condition `k < x + y ∨ k < z + w` repairs part (i) and preserves the finiteness argument in
  part (ii).
-/

public section

open Function Set

namespace Papers.arxiv_2605_01435

/-! ### 1. Moves, Terminal Sets, and Game Digraphs -/

/-- The set `M₁(x, y)` of horizontal moves from `(x, y)` in Wythoff's game. -/
def wythoffM1 (p : ℕ × ℕ) : Set (ℕ × ℕ) :=
  {q | q.1 < p.1 ∧ q.2 = p.2}

/-- Definitional unfolding of `wythoffM1`. -/
lemma wythoffM1_def (p : ℕ × ℕ) : wythoffM1 p = {q | q.1 < p.1 ∧ q.2 = p.2} := by rfl

@[simp, grind =]
theorem mem_wythoffM1_iff {p q : ℕ × ℕ} : q ∈ wythoffM1 p ↔ q.1 < p.1 ∧ q.2 = p.2 :=
  Iff.rfl

/-- The set `M₂(x, y)` of vertical moves from `(x, y)` in Wythoff's game. -/
def wythoffM2 (p : ℕ × ℕ) : Set (ℕ × ℕ) :=
  {q | q.1 = p.1 ∧ q.2 < p.2}

/-- Definitional unfolding of `wythoffM2`. -/
lemma wythoffM2_def (p : ℕ × ℕ) : wythoffM2 p = {q | q.1 = p.1 ∧ q.2 < p.2} := by rfl

@[simp, grind =]
theorem mem_wythoffM2_iff {p q : ℕ × ℕ} : q ∈ wythoffM2 p ↔ q.1 = p.1 ∧ q.2 < p.2 :=
  Iff.rfl

/-- The set `M₃(x, y)` of diagonal moves from `(x, y)` in Wythoff's game. -/
def wythoffM3 (p : ℕ × ℕ) : Set (ℕ × ℕ) :=
  {q | ∃ t : ℕ, 1 ≤ t ∧ t ≤ min p.1 p.2 ∧ q = (p.1 - t, p.2 - t)}

/-- Definitional unfolding of `wythoffM3`. -/
lemma wythoffM3_def (p : ℕ × ℕ) :
    wythoffM3 p = {q | ∃ t : ℕ, 1 ≤ t ∧ t ≤ min p.1 p.2 ∧ q = (p.1 - t, p.2 - t)} := by rfl

@[simp, grind =]
theorem mem_wythoffM3_iff {p q : ℕ × ℕ} :
    q ∈ wythoffM3 p ↔ ∃ t : ℕ, 1 ≤ t ∧ t ≤ min p.1 p.2 ∧ q = (p.1 - t, p.2 - t) :=
  Iff.rfl

/-- `M₃(x, y)` is empty if and only if `x = 0` or `y = 0` (Remark `explainm1m2m3`). -/
theorem wythoffM3_eq_empty_iff (p : ℕ × ℕ) : wythoffM3 p = ∅ ↔ p.1 = 0 ∨ p.2 = 0 := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have hmem : (p.1 - 1, p.2 - 1) ∈ wythoffM3 p :=
      ⟨1, le_rfl, le_min (Nat.one_le_iff_ne_zero.mpr hne.1) (Nat.one_le_iff_ne_zero.mpr hne.2), rfl⟩
    rw [h] at hmem
    exact hmem
  · intro h
    ext q
    simp only [mem_wythoffM3_iff, mem_empty_iff_false, iff_false, not_exists, not_and]
    intro t ht1 ht2 _
    omega

/-- The set `move(x, y) = M₁(x, y) ∪ M₂(x, y) ∪ M₃(x, y)` of classical Wythoff moves. -/
def wythoffMove (p : ℕ × ℕ) : Set (ℕ × ℕ) :=
  wythoffM1 p ∪ wythoffM2 p ∪ wythoffM3 p

/-- Definitional unfolding of `wythoffMove`. -/
lemma wythoffMove_def (p : ℕ × ℕ) :
    wythoffMove p = wythoffM1 p ∪ wythoffM2 p ∪ wythoffM3 p := by rfl

@[simp, grind =]
theorem mem_wythoffMove_iff {p q : ℕ × ℕ} :
    q ∈ wythoffMove p ↔ q ∈ wythoffM1 p ∨ q ∈ wythoffM2 p ∨ q ∈ wythoffM3 p := by
  simp only [wythoffMove, mem_union, or_assoc]

/-- The triangular terminal set `{(x, y) : x + y ≤ k}` of the variant Wythoff game. -/
def wythoffTerminalSet (k : ℕ) : Set (ℕ × ℕ) :=
  {p | p.1 + p.2 ≤ k}

/-- Definitional unfolding of `wythoffTerminalSet`. -/
lemma wythoffTerminalSet_def (k : ℕ) : wythoffTerminalSet k = {p | p.1 + p.2 ≤ k} := by rfl

@[simp, grind =]
theorem mem_wythoffTerminalSet_iff {k : ℕ} {p : ℕ × ℕ} :
    p ∈ wythoffTerminalSet k ↔ p.1 + p.2 ≤ k :=
  Iff.rfl

/-- The legal move set from `p` in the variant Wythoff game with terminal set
`{(x, y) : x + y ≤ k}`: empty on the terminal set and `wythoffMove p` outside it. -/
def wythoffVariantMove (k : ℕ) (p : ℕ × ℕ) : Set (ℕ × ℕ) :=
  if p.1 + p.2 ≤ k then ∅ else wythoffMove p

/-- Definitional unfolding of `wythoffVariantMove`. -/
lemma wythoffVariantMove_def (k : ℕ) (p : ℕ × ℕ) :
    wythoffVariantMove k p = if p.1 + p.2 ≤ k then ∅ else wythoffMove p := by rfl

@[simp, grind =]
theorem mem_wythoffVariantMove_iff {k : ℕ} {p q : ℕ × ℕ} :
    q ∈ wythoffVariantMove k p ↔ k < p.1 + p.2 ∧ q ∈ wythoffMove p := by
  rw [wythoffVariantMove]
  split_ifs with h
  · simp only [mem_empty_iff_false, false_iff, not_and]
    intro hlt
    omega
  · simp only [iff_and_self]
    intro _
    omega

/-- On `k = 0`, `wythoffVariantMove 0` coincides with classical `wythoffMove`. -/
@[simp, grind =]
theorem wythoffVariantMove_zero (p : ℕ × ℕ) : wythoffVariantMove 0 p = wythoffMove p := by
  ext q
  simp only [mem_wythoffVariantMove_iff, and_iff_right_iff_imp]
  intro hq
  rcases mem_wythoffMove_iff.mp hq with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨t, ht1, ht2, _⟩ <;> omega

/-- The impartial game digraph of classical Wythoff's game on `ℕ × ℕ`. -/
def wythoffDigraph : Digraph (ℕ × ℕ) where
  Adj p q := q ∈ wythoffMove p

/-- Definitional unfolding of `wythoffDigraph`. -/
lemma wythoffDigraph_def : wythoffDigraph = ⟨fun p q ↦ q ∈ wythoffMove p⟩ := by rfl

@[simp, grind =]
theorem wythoffDigraph_adj_iff {p q : ℕ × ℕ} :
    wythoffDigraph.Adj p q ↔ q ∈ wythoffMove p :=
  Iff.rfl

/-- The impartial game digraph of the variant Wythoff game with terminal set
`{(x, y) : x + y ≤ k}`. -/
def wythoffVariantDigraph (k : ℕ) : Digraph (ℕ × ℕ) where
  Adj p q := q ∈ wythoffVariantMove k p

/-- Definitional unfolding of `wythoffVariantDigraph`. -/
lemma wythoffVariantDigraph_def (k : ℕ) :
    wythoffVariantDigraph k = ⟨fun p q ↦ q ∈ wythoffVariantMove k p⟩ := by rfl

@[simp, grind =]
theorem wythoffVariantDigraph_adj_iff {k : ℕ} {p q : ℕ × ℕ} :
    (wythoffVariantDigraph k).Adj p q ↔ k < p.1 + p.2 ∧ q ∈ wythoffMove p :=
  mem_wythoffVariantMove_iff

/-- Setting `k = 0` recovers the classical Wythoff game digraph. -/
@[simp, grind =]
theorem wythoffVariantDigraph_zero : wythoffVariantDigraph 0 = wythoffDigraph := by
  ext p q
  simp only [wythoffVariantDigraph, wythoffDigraph, wythoffVariantMove_zero]

/-- Every move in `wythoffVariantDigraph k` strictly decreases `p.1 + p.2`, so the reverse move
relation is well-founded. -/
theorem wythoffVariantDigraph_wellFounded_flip (k : ℕ) :
    WellFounded (flip (wythoffVariantDigraph k).Adj) := by
  refine Digraph.wellFounded_flip_of_measure (f := fun p : ℕ × ℕ ↦ p.1 + p.2) ?_
  rintro ⟨x, y⟩ ⟨u, v⟩ hadj
  rcases mem_wythoffMove_iff.mp (wythoffVariantDigraph_adj_iff.mp hadj).2 with h1 | h2 | h3
  · rcases h1 with ⟨hx, hy⟩
    dsimp only at *
    omega
  · rcases h2 with ⟨hx, hy⟩
    dsimp only at *
    omega
  · rcases h3 with ⟨t, ht1, ht2, heq⟩
    simp only [Prod.mk.injEq] at heq
    dsimp only at *
    omega

/-- Classical Wythoff's game has well-founded reverse adjacency. -/
theorem wythoffDigraph_wellFounded_flip : WellFounded (flip wythoffDigraph.Adj) := by
  rw [← wythoffVariantDigraph_zero]
  exact wythoffVariantDigraph_wellFounded_flip 0

/-- Every position in `wythoffVariantDigraph k` has finitely many options. -/
theorem wythoffVariantDigraph_isOutLocallyFinite (k : ℕ) :
    (wythoffVariantDigraph k).IsOutLocallyFinite := by
  rintro ⟨x, y⟩
  refine (Finset.Iic x ×ˢ Finset.Iic y).finite_toSet.subset ?_
  rintro ⟨u, v⟩ hq
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Iic]
  rcases mem_wythoffMove_iff.mp (wythoffVariantDigraph_adj_iff.mp hq).2 with h1 | h2 | h3
  · rcases h1 with ⟨hx, hy⟩
    dsimp only at *
    omega
  · rcases h2 with ⟨hx, hy⟩
    dsimp only at *
    omega
  · rcases h3 with ⟨t, _, _, heq⟩
    simp only [Prod.mk.injEq] at heq
    dsimp only at *
    omega

/-- Classical Wythoff's game is out-locally finite. -/
theorem wythoffDigraph_isOutLocallyFinite : wythoffDigraph.IsOutLocallyFinite := by
  rw [← wythoffVariantDigraph_zero]
  exact wythoffVariantDigraph_isOutLocallyFinite 0

/-- The sinks (terminal positions) of `wythoffVariantDigraph k` are precisely the positions
with `x + y ≤ k` (Remark `explainm1m2m3`). -/
@[simp, grind =]
theorem wythoffVariantDigraph_isSink_iff {k : ℕ} {p : ℕ × ℕ} :
    (wythoffVariantDigraph k).IsSink p ↔ p.1 + p.2 ≤ k := by
  constructor
  · intro hs
    by_contra hgt
    push Not at hgt
    rcases p with ⟨x, y⟩
    dsimp only at hgt
    by_cases hx : 0 < x
    · exact hs (0, y) (wythoffVariantDigraph_adj_iff.mpr
        ⟨hgt, mem_wythoffMove_iff.mpr (.inl ⟨hx, rfl⟩)⟩)
    · have hy : 0 < y := by omega
      exact hs (x, 0) (wythoffVariantDigraph_adj_iff.mpr
        ⟨hgt, mem_wythoffMove_iff.mpr (.inr (.inl ⟨rfl, hy⟩))⟩)
  · intro hle q hq
    have hgt := (wythoffVariantDigraph_adj_iff.mp hq).1
    omega

/-- `(0, 0)` is the unique terminal position of classical Wythoff's game
(Remark `explainm1m2m3`). -/
@[simp, grind =]
theorem wythoffDigraph_isSink_iff {p : ℕ × ℕ} :
    wythoffDigraph.IsSink p ↔ p = (0, 0) := by
  rw [← wythoffVariantDigraph_zero, wythoffVariantDigraph_isSink_iff]
  rcases p with ⟨x, y⟩
  simp only [Prod.mk.injEq]
  omega

/-- Coordinate reflection `(x, y) ↦ (y, x)` is a digraph automorphism of
`wythoffVariantDigraph k`. -/
def wythoffVariantSwapIso (k : ℕ) :
    (wythoffVariantDigraph k).Iso (wythoffVariantDigraph k) where
  toFun p := (p.2, p.1)
  invFun p := (p.2, p.1)
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl
  map_rel_iff' := by
    rintro ⟨x, y⟩ ⟨u, v⟩
    simp only [Equiv.coe_fn_mk, wythoffVariantDigraph_adj_iff, mem_wythoffMove_iff,
      mem_wythoffM1_iff, mem_wythoffM2_iff, mem_wythoffM3_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hsum, ⟨hv, hu⟩ | ⟨hv, hu⟩ | ⟨t, ht1, ht2, hv, hu⟩⟩
      · exact ⟨by omega, .inr (.inl ⟨hu, hv⟩)⟩
      · exact ⟨by omega, .inl ⟨hu, hv⟩⟩
      · exact ⟨by omega, .inr (.inr ⟨t, ht1, by omega, hu, hv⟩)⟩
    · rintro ⟨hsum, ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨t, ht1, ht2, hu, hv⟩⟩
      · exact ⟨by omega, .inr (.inl ⟨hv, hu⟩)⟩
      · exact ⟨by omega, .inl ⟨hv, hu⟩⟩
      · exact ⟨by omega, .inr (.inr ⟨t, ht1, by omega, hv, hu⟩)⟩

@[simp]
theorem wythoffVariantSwapIso_apply (k : ℕ) (p : ℕ × ℕ) :
    wythoffVariantSwapIso k p = (p.2, p.1) := by rfl

@[simp]
theorem wythoffVariantSwapIso_symm_apply (k : ℕ) (p : ℕ × ℕ) :
    (wythoffVariantSwapIso k).symm p = (p.2, p.1) := by rfl

/-- Symmetry of P-positions in `wythoffVariantDigraph k`: `(y, x)` is a P-position if and only if
`(x, y)` is a P-position. -/
theorem wythoffVariant_isPPosition_swap_iff (k : ℕ) (x y : ℕ) :
    (wythoffVariantDigraph k).IsPPosition (wythoffVariantDigraph_wellFounded_flip k) (y, x) ↔
      (wythoffVariantDigraph k).IsPPosition (wythoffVariantDigraph_wellFounded_flip k) (x, y) :=
  (wythoffVariantSwapIso k).isPPosition_iff
    (wythoffVariantDigraph_wellFounded_flip k) (wythoffVariantDigraph_wellFounded_flip k) (x, y)

/-- Symmetry of Grundy numbers in `wythoffVariantDigraph k`. -/
theorem wythoffVariant_grundy_swap (k : ℕ) (x y : ℕ) :
    (wythoffVariantDigraph k).grundy (wythoffVariantDigraph_wellFounded_flip k)
        (wythoffVariantDigraph_isOutLocallyFinite k) (y, x) =
      (wythoffVariantDigraph k).grundy (wythoffVariantDigraph_wellFounded_flip k)
        (wythoffVariantDigraph_isOutLocallyFinite k) (x, y) :=
  (wythoffVariantSwapIso k).grundy_eq
    (wythoffVariantDigraph_wellFounded_flip k) (wythoffVariantDigraph_isOutLocallyFinite k)
    (wythoffVariantDigraph_wellFounded_flip k) (wythoffVariantDigraph_isOutLocallyFinite k) (x, y)

/-! ### 2. Sprague–Grundy Characterization and Terminal Positions -/

/-- A position in `wythoffVariantDigraph k` has Grundy number `0` if and only if it is a
P-position (specialization of Theorem `theoremofsumg` via
`Digraph.grundy_eq_zero_iff_isPPosition`). -/
theorem wythoffVariant_grundy_eq_zero_iff_isPPosition (k : ℕ) (p : ℕ × ℕ) :
    (wythoffVariantDigraph k).grundy (wythoffVariantDigraph_wellFounded_flip k)
        (wythoffVariantDigraph_isOutLocallyFinite k) p = 0 ↔
      (wythoffVariantDigraph k).IsPPosition (wythoffVariantDigraph_wellFounded_flip k) p :=
  Digraph.grundy_eq_zero_iff_isPPosition

/-- Classical Wythoff specialization of Theorem `theoremofsumg`: Grundy number `0` characterizes
P-positions of `wythoffDigraph`. -/
theorem wythoffDigraph_grundy_eq_zero_iff_isPPosition (p : ℕ × ℕ) :
    wythoffDigraph.grundy wythoffDigraph_wellFounded_flip wythoffDigraph_isOutLocallyFinite p = 0 ↔
      wythoffDigraph.IsPPosition wythoffDigraph_wellFounded_flip p :=
  Digraph.grundy_eq_zero_iff_isPPosition

/-- Every terminal position (`x + y ≤ k`) is a P-position of `wythoffVariantDigraph k`. -/
theorem wythoffVariant_isPPosition_of_add_le {k : ℕ} {p : ℕ × ℕ} (h : p.1 + p.2 ≤ k) :
    (wythoffVariantDigraph k).IsPPosition (wythoffVariantDigraph_wellFounded_flip k) p :=
  Digraph.isPPosition_of_isSink (wythoffVariantDigraph_isSink_iff.mpr h)

/-- No non-terminal position `(x, y)` with `x ≤ k` is a P-position, since `(x, 0)` is a terminal
position reachable by a vertical move `M₂`. -/
theorem wythoffVariant_not_isPPosition_of_fst_le {k x y : ℕ} (hgt : k < x + y) (hx : x ≤ k) :
    ¬ (wythoffVariantDigraph k).IsPPosition
        (wythoffVariantDigraph_wellFounded_flip k) (x, y) := by
  intro hP
  have hmove : (wythoffVariantDigraph k).Adj (x, y) (x, 0) :=
    wythoffVariantDigraph_adj_iff.mpr ⟨hgt, mem_wythoffMove_iff.mpr (.inr (.inl ⟨rfl, by omega⟩))⟩
  have hterm : (wythoffVariantDigraph k).IsPPosition
      (wythoffVariantDigraph_wellFounded_flip k) (x, 0) :=
    wythoffVariant_isPPosition_of_add_le (by dsimp only; omega)
  exact (Digraph.isPPosition_iff.mp hP) (x, 0) hmove hterm

/-- No non-terminal position `(x, y)` with `y ≤ k` is a P-position. -/
theorem wythoffVariant_not_isPPosition_of_snd_le {k x y : ℕ} (hgt : k < x + y) (hy : y ≤ k) :
    ¬ (wythoffVariantDigraph k).IsPPosition
        (wythoffVariantDigraph_wellFounded_flip k) (x, y) := by
  rw [← wythoffVariant_isPPosition_swap_iff]
  exact wythoffVariant_not_isPPosition_of_fst_le (by omega) hy

/-! ### 3. Uniqueness and Row/Column Existence of P-Positions (Lemma `positionsofpposition`) -/

/-- Counterexample to the unrestricted statement of Lemma `positionsofpposition` (i) for `k ≥ 1`:
both `(0, 0)` and `(0, 1)` are P-positions of `wythoffVariantDigraph k` with equal first
coordinate and distinct second coordinates. -/
theorem wythoffVariant_isPPosition_not_unique_on_terminal {k : ℕ} (hk : 1 ≤ k) :
    (wythoffVariantDigraph k).IsPPosition (wythoffVariantDigraph_wellFounded_flip k) (0, 0) ∧
      (wythoffVariantDigraph k).IsPPosition (wythoffVariantDigraph_wellFounded_flip k) (0, 1) ∧
      (0 : ℕ) ≠ 1 :=
  ⟨wythoffVariant_isPPosition_of_add_le (by dsimp only; omega),
    wythoffVariant_isPPosition_of_add_le (by dsimp only; omega), Nat.zero_ne_one⟩

/-- Repaired Lemma `positionsofpposition` (i), first-coordinate uniqueness: if `(x, y)` and
`(z, w)` are P-positions with `x = z` and at least one is non-terminal (`k < x + y ∨ k < z + w`),
then `y = w`. -/
theorem wythoffVariant_isPPosition_eq_snd_of_eq_fst {k x y z w : ℕ}
    (hP1 : (wythoffVariantDigraph k).IsPPosition
      (wythoffVariantDigraph_wellFounded_flip k) (x, y))
    (hP2 : (wythoffVariantDigraph k).IsPPosition
      (wythoffVariantDigraph_wellFounded_flip k) (z, w))
    (hnt : k < x + y ∨ k < z + w) (hx : x = z) : y = w := by
  subst hx
  rcases lt_trichotomy y w with hlt | heq | hgt
  · have hsum : k < x + w := by omega
    have hadj : (wythoffVariantDigraph k).Adj (x, w) (x, y) :=
      wythoffVariantDigraph_adj_iff.mpr ⟨hsum, mem_wythoffMove_iff.mpr (.inr (.inl ⟨rfl, hlt⟩))⟩
    exact ((Digraph.isPPosition_iff.mp hP2) (x, y) hadj hP1).elim
  · exact heq
  · have hsum : k < x + y := by omega
    have hadj : (wythoffVariantDigraph k).Adj (x, y) (x, w) :=
      wythoffVariantDigraph_adj_iff.mpr ⟨hsum, mem_wythoffMove_iff.mpr (.inr (.inl ⟨rfl, hgt⟩))⟩
    exact ((Digraph.isPPosition_iff.mp hP1) (x, w) hadj hP2).elim

/-- Repaired Lemma `positionsofpposition` (i), second-coordinate uniqueness: if `(x, y)` and
`(z, w)` are P-positions with `y = w` and at least one is non-terminal (`k < x + y ∨ k < z + w`),
then `x = z`. -/
theorem wythoffVariant_isPPosition_eq_fst_of_eq_snd {k x y z w : ℕ}
    (hP1 : (wythoffVariantDigraph k).IsPPosition
      (wythoffVariantDigraph_wellFounded_flip k) (x, y))
    (hP2 : (wythoffVariantDigraph k).IsPPosition
      (wythoffVariantDigraph_wellFounded_flip k) (z, w))
    (hnt : k < x + y ∨ k < z + w) (hy : y = w) : x = z :=
  wythoffVariant_isPPosition_eq_snd_of_eq_fst
    ((wythoffVariant_isPPosition_swap_iff k x y).mpr hP1)
    ((wythoffVariant_isPPosition_swap_iff k z w).mpr hP2)
    (by omega) hy

private lemma finite_pPositions_snd_eq (k y : ℕ) :
    {x : ℕ | (wythoffVariantDigraph k).IsPPosition
      (wythoffVariantDigraph_wellFounded_flip k) (x, y)}.Finite := by
  by_cases hy : y ≤ k
  · refine (Finset.Iic k).finite_toSet.subset ?_
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_Iic]
    by_contra hgt
    push Not at hgt
    exact wythoffVariant_not_isPPosition_of_snd_le (by omega) hy hx
  · push Not at hy
    refine Set.Subsingleton.finite ?_
    intro x₁ hx₁ x₂ hx₂
    exact wythoffVariant_isPPosition_eq_fst_of_eq_snd hx₁ hx₂ (.inl (by omega)) rfl

private lemma finite_pPositions_snd_le (k c : ℕ) :
    {p : ℕ × ℕ | p.2 ≤ c ∧ (wythoffVariantDigraph k).IsPPosition
      (wythoffVariantDigraph_wellFounded_flip k) p}.Finite := by
  have hsub :
      {p : ℕ × ℕ | p.2 ≤ c ∧ (wythoffVariantDigraph k).IsPPosition
        (wythoffVariantDigraph_wellFounded_flip k) p} ⊆
        ⋃ y ∈ Finset.Iic c,
          (fun x ↦ (x, y)) ''
            {x : ℕ | (wythoffVariantDigraph k).IsPPosition
              (wythoffVariantDigraph_wellFounded_flip k) (x, y)} := by
    rintro ⟨x, y⟩ ⟨hy, hP⟩
    exact Set.mem_iUnion₂.mpr ⟨y, Finset.mem_Iic.mpr hy, x, hP, rfl⟩
  exact ((Finset.Iic c).finite_toSet.biUnion fun y _ ↦
    (finite_pPositions_snd_eq k y).image (fun x ↦ (x, y))).subset hsub

/-- Lemma `positionsofpposition` (ii), horizontal existence: for every `c : ℕ`, there exists
`x : ℕ` such that `(x, c)` is a P-position of `wythoffVariantDigraph k`. -/
theorem wythoffVariant_exists_isPPosition_fst (k c : ℕ) :
    ∃ x : ℕ, (wythoffVariantDigraph k).IsPPosition
      (wythoffVariantDigraph_wellFounded_flip k) (x, c) := by
  let Q : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | p.2 ≤ c ∧ (wythoffVariantDigraph k).IsPPosition
      (wythoffVariantDigraph_wellFounded_flip k) p}
  have hQfin : Q.Finite := finite_pPositions_snd_le k c
  let S : Finset (ℕ × ℕ) := hQfin.toFinset
  let d : ℕ := max (k + 1) (S.sup (fun p ↦ p.1 + c) + 1)
  have hd_gt_k : k < d + c := by omega
  have hd_gt : ∀ p ∈ Q, p.1 + c < d := by
    intro p hp
    have hpS : p ∈ S := hQfin.mem_toFinset.mpr hp
    have hle : p.1 + c ≤ S.sup (fun q ↦ q.1 + c) := Finset.le_sup (f := fun q ↦ q.1 + c) hpS
    omega
  have hd_notP : ¬ (wythoffVariantDigraph k).IsPPosition
      (wythoffVariantDigraph_wellFounded_flip k) (d, c) := by
    intro hP
    have hmem : (d, c) ∈ Q := ⟨le_rfl, hP⟩
    have := hd_gt (d, c) hmem
    dsimp only at this
    omega
  have hN : (wythoffVariantDigraph k).IsNPosition
      (wythoffVariantDigraph_wellFounded_flip k) (d, c) :=
    Digraph.isNPosition_iff_not_isPPosition.mpr hd_notP
  obtain ⟨⟨u, v⟩, hadj, hPv⟩ := Digraph.isNPosition_iff.mp hN
  rcases mem_wythoffMove_iff.mp (wythoffVariantDigraph_adj_iff.mp hadj).2 with h1 | h2 | h3
  · rcases h1 with ⟨_, hv⟩
    dsimp only at hv
    exact ⟨u, hv ▸ hPv⟩
  · rcases h2 with ⟨hu, hv⟩
    dsimp only at hu hv
    have hmem : (u, v) ∈ Q := ⟨le_of_lt hv, hPv⟩
    have := hd_gt (u, v) hmem
    dsimp only at this
    omega
  · rcases h3 with ⟨t, ht1, ht2, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨hu, hv⟩
    dsimp only at ht2 hu hv
    have hmem : (u, v) ∈ Q := ⟨by omega, hPv⟩
    have := hd_gt (u, v) hmem
    dsimp only at this
    omega

/-- Lemma `positionsofpposition` (ii), vertical existence: for every `c : ℕ`, there exists
`y : ℕ` such that `(c, y)` is a P-position of `wythoffVariantDigraph k`. -/
theorem wythoffVariant_exists_isPPosition_snd (k c : ℕ) :
    ∃ y : ℕ, (wythoffVariantDigraph k).IsPPosition
      (wythoffVariantDigraph_wellFounded_flip k) (c, y) := by
  obtain ⟨x, hx⟩ := wythoffVariant_exists_isPPosition_fst k c
  exact ⟨x, (wythoffVariant_isPPosition_swap_iff k x c).mpr hx⟩

end Papers.arxiv_2605_01435
