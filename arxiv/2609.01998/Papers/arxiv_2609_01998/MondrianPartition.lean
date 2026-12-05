module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Garrison, Chris Seiler, Aliaksei
   Semchankau, "New Upper bounds on the Mondrian Art Problem", arXiv:2609.01998,
   https://arxiv.org/abs/2609.01998. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BoardTiling.RectTiling
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Data.Set.Prod
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mondrian Partitions, Defects, Concrete Benchmarks, and Strip Tilings

Geometric and combinatorial foundations for the Mondrian Art Problem on an `n × n` integer square,
formalized under standard Lean axioms. An axis-aligned placed rectangle `[x₀, x₁] × [y₀, y₁]`
with integer corner coordinates and positive side lengths carries both a discrete lattice cell
footprint in `ℤ × ℤ` (interfacing with `Combinatorics.Grid.RectTile` and
`Finpartition.IsRectTiling`) and a Euclidean footprint `[x₀, x₁] × [y₀, y₁] ⊆ ℝ × ℝ`. A Mondrian
partition of the `n × n` square is a tiling by at least two placed rectangles whose unordered
side-length pairs `s(width, height)` are pairwise distinct, with defect equal to the difference
between the largest and smallest rectangle areas.

## Main declarations

- `Papers.arxiv_2609_01998.PlacedRect`: axis-aligned integer-corner rectangles with positive
  width and height, unordered dimensions `dims : Sym2 ℕ`, discrete footprint `cells`, and Euclidean
  footprints `realRect` and `realInterior`.
- `Papers.arxiv_2609_01998.IsSquareTiling`,
  `Papers.arxiv_2609_01998.IsSquareTiling.toFinpartition`,
  `Papers.arxiv_2609_01998.isSquareTiling_iff_realRect`: exact square tilings of
  `Combinatorics.Grid.rectBoard n n`, bridge to `Finpartition.IsRectTiling`, and equivalence with
  Euclidean tilings of `[0, n] × [0, n] ⊆ ℝ × ℝ` for `0 < n`.
- `Papers.arxiv_2609_01998.MondrianPartition`,
  `Papers.arxiv_2609_01998.MondrianPartition.defect`,
  `Papers.arxiv_2609_01998.MondrianPartition.defect_le_of_area_bounds`,
  `Papers.arxiv_2609_01998.MondrianPartition.card_rects_bounds_of_area_bounds`,
  `Papers.arxiv_2609_01998.MondrianPartition.width_ne_width_of_defect_eq_zero`,
  `Papers.arxiv_2609_01998.MondrianPartition.height_ne_height_of_defect_eq_zero`: Mondrian
  partitions, defect and tile-count bounds from uniform area bounds, and the zero-defect
  no-shared-dimension property.
- `Papers.arxiv_2609_01998.isEmpty_mondrianPartition_zero`,
  `Papers.arxiv_2609_01998.isEmpty_mondrianPartition_one`,
  `Papers.arxiv_2609_01998.isEmpty_mondrianPartition_two`,
  `Papers.arxiv_2609_01998.mondrianPartitionThree`,
  `Papers.arxiv_2609_01998.two_le_defect_of_mondrianPartition_three`,
  `Papers.arxiv_2609_01998.mondrianPartitionFifteen`: impossibility for `n ≤ 2`, optimality of
  defect `2` at `n = 3`, and the 8-rectangle defect-`8` benchmark at `n = 15`.
- `Papers.arxiv_2609_01998.stripTiling`, `Papers.arxiv_2609_01998.isSquareTiling_stripTiling`,
  `Papers.arxiv_2609_01998.stripMondrianPartition`: vertical strip tilings built from sorted strip
  widths and per-strip sorted heights matching the `PartitionSquare` construction.

## Source correspondence

Source file: `main.tex`:
- Section 1 (`main.tex:65-72`, ): unordered rectangle dimensions, defect
  definition, and the `15 × 15` Mondrian partition of defect `32 - 24 = 8`.
- Definition 2.1 (`main.tex:81-83`): `PlacedRect`, `IsSquareTiling`, `MondrianPartition`, and
  `MondrianPartition.defect`.
- Section 2 & Section 3 (`main.tex:84, 140-170, 186, 214, 227-241`, ,
  Algorithm 1 `PartitionSquare`): `stripTiling`, `isSquareTiling_stripTiling`,
  `stripMondrianPartition`, `MondrianPartition.defect_le_of_area_bounds`, and
  `MondrianPartition.card_rects_bounds_of_area_bounds`.
- Section 4 (`main.tex:303`): zero-defect shared-dimension obstruction
  (`MondrianPartition.width_ne_width_of_defect_eq_zero` and
  `MondrianPartition.height_ne_height_of_defect_eq_zero`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2609_01998

/-! ### Placed Axis-Aligned Integer Rectangles -/

/-- An axis-aligned rectangle `[x₀, x₁] × [y₀, y₁]` with natural-number corner coordinates and
strictly positive horizontal and vertical side lengths. -/
@[ext]
structure PlacedRect where
  /-- Left horizontal coordinate. -/
  x₀ : ℕ
  /-- Bottom vertical coordinate. -/
  y₀ : ℕ
  /-- Right horizontal coordinate. -/
  x₁ : ℕ
  /-- Top vertical coordinate. -/
  y₁ : ℕ
  /-- Strict positivity of horizontal extent (`x₀ < x₁`). -/
  x₀_lt_x₁ : x₀ < x₁
  /-- Strict positivity of vertical extent (`y₀ < y₁`). -/
  y₀_lt_y₁ : y₀ < y₁
  deriving DecidableEq, Repr

/-- Default inhabitant of `PlacedRect`, given by the unit square `[0, 1] × [0, 1]`. -/
instance instInhabitedPlacedRect : Inhabited PlacedRect :=
  ⟨⟨0, 0, 1, 1, by omega, by omega⟩⟩

/-- Non-vacuity witness: `PlacedRect` has distinct inhabitants (`[0, 1] × [0, 1]` and
`[0, 2] × [0, 1]`). -/
instance instNontrivialPlacedRect : Nontrivial PlacedRect :=
  ⟨⟨⟨0, 0, 1, 1, by omega, by omega⟩, ⟨0, 0, 2, 1, by omega, by omega⟩, by decide⟩⟩

namespace PlacedRect

/-- Horizontal side length `x₁ - x₀` of a placed rectangle. -/
def width (r : PlacedRect) : ℕ := r.x₁ - r.x₀

/-- Definitional unfolding of `PlacedRect.width`. -/
theorem width_def (r : PlacedRect) : r.width = r.x₁ - r.x₀ := rfl

/-- Vertical side length `y₁ - y₀` of a placed rectangle. -/
def height (r : PlacedRect) : ℕ := r.y₁ - r.y₀

/-- Definitional unfolding of `PlacedRect.height`. -/
theorem height_def (r : PlacedRect) : r.height = r.y₁ - r.y₀ := rfl

/-- Area `width * height` of a placed rectangle. -/
def area (r : PlacedRect) : ℕ := r.width * r.height

/-- Definitional unfolding of `PlacedRect.area`. -/
theorem area_def (r : PlacedRect) : r.area = r.width * r.height := rfl

/-- Unordered dimension pair `s(width, height) : Sym2 ℕ`, identifying `m × n` and `n × m`
rectangles up to congruence. -/
def dims (r : PlacedRect) : Sym2 ℕ := s(r.width, r.height)

/-- Definitional unfolding of `PlacedRect.dims`. -/
theorem dims_def (r : PlacedRect) : r.dims = s(r.width, r.height) := rfl

@[simp]
theorem width_pos (r : PlacedRect) : 0 < r.width := by
  have := r.x₀_lt_x₁; rw [width_def]; omega

@[simp]
theorem height_pos (r : PlacedRect) : 0 < r.height := by
  have := r.y₀_lt_y₁; rw [height_def]; omega

@[simp]
theorem area_pos (r : PlacedRect) : 0 < r.area :=
  Nat.mul_pos r.width_pos r.height_pos

/-- Adding `width` to `x₀` recovers `x₁`. -/
theorem x₀_add_width (r : PlacedRect) : r.x₀ + r.width = r.x₁ := by
  have := r.x₀_lt_x₁; rw [width_def]; omega

/-- Adding `height` to `y₀` recovers `y₁`. -/
theorem y₀_add_height (r : PlacedRect) : r.y₀ + r.height = r.y₁ := by
  have := r.y₀_lt_y₁; rw [height_def]; omega

@[simp, grind =]
theorem dims_eq_dims_iff {r₁ r₂ : PlacedRect} :
    r₁.dims = r₂.dims ↔
      (r₁.width = r₂.width ∧ r₁.height = r₂.height) ∨
        (r₁.width = r₂.height ∧ r₁.height = r₂.width) := by
  rw [dims_def, dims_def, Sym2.eq_iff]

/-- Underlying translation-invariant `Combinatorics.Grid.RectTile` of a placed rectangle. -/
def toRectTile (r : PlacedRect) : Combinatorics.Grid.RectTile :=
  ⟨r.width, r.height, by exact r.width_pos, by exact r.height_pos⟩

/-- Definitional unfolding of `PlacedRect.toRectTile`. -/
theorem toRectTile_def (r : PlacedRect) :
    r.toRectTile = ⟨r.width, r.height, r.width_pos, r.height_pos⟩ := rfl

@[simp, grind =]
theorem toRectTile_width (r : PlacedRect) : r.toRectTile.width = r.width := rfl

@[simp, grind =]
theorem toRectTile_height (r : PlacedRect) : r.toRectTile.height = r.height := rfl

/-- Lattice unit-cell footprint `[x₀, x₁) × [y₀, y₁)` of `r` in `ℤ × ℤ`. -/
def cells (r : PlacedRect) : Finset (ℤ × ℤ) :=
  Combinatorics.Grid.rectCells (r.x₀, r.y₀) r.width r.height

/-- Definitional unfolding of `PlacedRect.cells`. -/
theorem cells_def (r : PlacedRect) :
    r.cells = Combinatorics.Grid.rectCells (r.x₀, r.y₀) r.width r.height := rfl

/-- `r.cells` agrees with translating `r.toRectTile` to `(r.x₀, r.y₀)`. -/
theorem cells_eq_cellsAt (r : PlacedRect) :
    r.cells = r.toRectTile.cellsAt (r.x₀, r.y₀) := rfl

@[simp, grind =]
theorem mem_cells_iff {r : PlacedRect} {p : ℤ × ℤ} :
    p ∈ r.cells ↔ (r.x₀ : ℤ) ≤ p.1 ∧ p.1 < r.x₁ ∧ (r.y₀ : ℤ) ≤ p.2 ∧ p.2 < r.y₁ := by
  rw [cells_def, Combinatorics.Grid.mem_rectCells]
  have hx := r.x₀_add_width; have hy := r.y₀_add_height; omega

@[simp, grind =]
theorem card_cells (r : PlacedRect) : #r.cells = r.area := by
  rw [cells_def, Combinatorics.Grid.card_rectCells, area_def]

@[simp]
theorem cells_nonempty (r : PlacedRect) : r.cells.Nonempty := by
  refine ⟨(r.x₀, r.y₀), mem_cells_iff.mpr ?_⟩
  have := r.x₀_lt_x₁; have := r.y₀_lt_y₁; omega

@[simp, grind =]
theorem cells_inj {r₁ r₂ : PlacedRect} : r₁.cells = r₂.cells ↔ r₁ = r₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hmin₁ : ((r₁.x₀ : ℤ), (r₁.y₀ : ℤ)) ∈ r₂.cells := by
    rw [← h, mem_cells_iff]; have := r₁.x₀_lt_x₁; have := r₁.y₀_lt_y₁; omega
  have hmin₂ : ((r₂.x₀ : ℤ), (r₂.y₀ : ℤ)) ∈ r₁.cells := by
    rw [h, mem_cells_iff]; have := r₂.x₀_lt_x₁; have := r₂.y₀_lt_y₁; omega
  have hmax₁ : ((r₁.x₁ : ℤ) - 1, (r₁.y₁ : ℤ) - 1) ∈ r₂.cells := by
    rw [← h, mem_cells_iff]; have := r₁.x₀_lt_x₁; have := r₁.y₀_lt_y₁; omega
  have hmax₂ : ((r₂.x₁ : ℤ) - 1, (r₂.y₁ : ℤ) - 1) ∈ r₁.cells := by
    rw [h, mem_cells_iff]; have := r₂.x₀_lt_x₁; have := r₂.y₀_lt_y₁; omega
  rw [mem_cells_iff] at hmin₁ hmin₂ hmax₁ hmax₂
  ext <;> omega

/-- Two placed rectangles have disjoint lattice cell footprints iff one lies weakly to the left,
right, below, or above the other (allowing shared boundary edges). -/
theorem disjoint_cells_iff {r₁ r₂ : PlacedRect} :
    Disjoint r₁.cells r₂.cells ↔
      r₁.x₁ ≤ r₂.x₀ ∨ r₂.x₁ ≤ r₁.x₀ ∨ r₁.y₁ ≤ r₂.y₀ ∨ r₂.y₁ ≤ r₁.y₀ := by
  rw [Finset.disjoint_left]
  refine ⟨fun h ↦ ?_, fun h p hp₁ hp₂ ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    let q : ℤ × ℤ := (((max r₁.x₀ r₂.x₀ : ℕ) : ℤ), ((max r₁.y₀ r₂.y₀ : ℕ) : ℤ))
    have hp₁ : q ∈ r₁.cells := by
      rw [mem_cells_iff]; dsimp only [q]; have := r₁.x₀_lt_x₁; have := r₁.y₀_lt_y₁; omega
    have hp₂ : q ∈ r₂.cells := by
      rw [mem_cells_iff]; dsimp only [q]; have := r₂.x₀_lt_x₁; have := r₂.y₀_lt_y₁; omega
    exact h hp₁ hp₂
  · rw [mem_cells_iff] at hp₁ hp₂
    rcases h with h | h | h | h <;> omega

/-- Closed Euclidean rectangle `[x₀, x₁] × [y₀, y₁] ⊆ ℝ × ℝ` of `r`. -/
def realRect (r : PlacedRect) : Set (ℝ × ℝ) :=
  Set.Icc (r.x₀ : ℝ) r.x₁ ×ˢ Set.Icc (r.y₀ : ℝ) r.y₁

/-- Definitional unfolding of `PlacedRect.realRect`. -/
theorem realRect_def (r : PlacedRect) :
    r.realRect = Set.Icc (r.x₀ : ℝ) r.x₁ ×ˢ Set.Icc (r.y₀ : ℝ) r.y₁ := rfl

@[simp, grind =]
theorem mem_realRect_iff {r : PlacedRect} {p : ℝ × ℝ} :
    p ∈ r.realRect ↔ (r.x₀ : ℝ) ≤ p.1 ∧ p.1 ≤ r.x₁ ∧ (r.y₀ : ℝ) ≤ p.2 ∧ p.2 ≤ r.y₁ := by
  simp only [realRect_def, Set.mem_prod, Set.mem_Icc, and_assoc]

/-- Open Euclidean interior `(x₀, x₁) × (y₀, y₁) ⊆ ℝ × ℝ` of `r`. -/
def realInterior (r : PlacedRect) : Set (ℝ × ℝ) :=
  Set.Ioo (r.x₀ : ℝ) r.x₁ ×ˢ Set.Ioo (r.y₀ : ℝ) r.y₁

/-- Definitional unfolding of `PlacedRect.realInterior`. -/
theorem realInterior_def (r : PlacedRect) :
    r.realInterior = Set.Ioo (r.x₀ : ℝ) r.x₁ ×ˢ Set.Ioo (r.y₀ : ℝ) r.y₁ := rfl

@[simp, grind =]
theorem mem_realInterior_iff {r : PlacedRect} {p : ℝ × ℝ} :
    p ∈ r.realInterior ↔ (r.x₀ : ℝ) < p.1 ∧ p.1 < r.x₁ ∧ (r.y₀ : ℝ) < p.2 ∧ p.2 < r.y₁ := by
  simp only [realInterior_def, Set.mem_prod, Set.mem_Ioo, and_assoc]

/-- The open interior of a placed rectangle is contained in its closed Euclidean rectangle. -/
theorem realInterior_subset_realRect (r : PlacedRect) : r.realInterior ⊆ r.realRect := by
  intro p hp
  rw [mem_realInterior_iff] at hp
  exact mem_realRect_iff.mpr ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.le⟩

/-- Integer half-shift bounds characterizing `(a : ℝ) + 1 / 2 ∈ (u, v)` and `[u, v]`. -/
private theorem int_half_in_Ioo_iff {a u v : ℤ} :
    ((u : ℝ) < (a : ℝ) + 1 / 2 ∧ (a : ℝ) + 1 / 2 < (v : ℝ)) ↔ (u ≤ a ∧ a < v) := by
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · by_contra hlt
    have hR : (a : ℝ) + 1 ≤ u := by exact_mod_cast (by omega : a + 1 ≤ u)
    linarith
  · by_contra hge
    have hR : (v : ℝ) ≤ a := by exact_mod_cast (by omega : v ≤ a)
    linarith
  · have hu : (u : ℝ) ≤ a := by exact_mod_cast h₁
    have hv : (a : ℝ) + 1 ≤ v := by exact_mod_cast (by omega : a + 1 ≤ v)
    exact ⟨by linarith, by linarith⟩

private theorem int_half_in_Icc_iff {a u v : ℤ} :
    ((u : ℝ) ≤ (a : ℝ) + 1 / 2 ∧ (a : ℝ) + 1 / 2 ≤ (v : ℝ)) ↔ (u ≤ a ∧ a < v) := by
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨?_, ?_⟩,
    fun h ↦ ⟨(int_half_in_Ioo_iff.mpr h).1.le, (int_half_in_Ioo_iff.mpr h).2.le⟩⟩
  · by_contra hlt
    have hR : (a : ℝ) + 1 ≤ u := by exact_mod_cast (by omega : a + 1 ≤ u)
    linarith
  · by_contra hge
    have hR : (v : ℝ) ≤ a := by exact_mod_cast (by omega : v ≤ a)
    linarith

private theorem midpoint_mem_realInterior_iff {r : PlacedRect} {a b : ℤ} :
    ((a : ℝ) + 1 / 2, (b : ℝ) + 1 / 2) ∈ r.realInterior ↔ (a, b) ∈ r.cells := by
  rw [mem_realInterior_iff, mem_cells_iff]
  have hx := @int_half_in_Ioo_iff a r.x₀ r.x₁
  have hy := @int_half_in_Ioo_iff b r.y₀ r.y₁
  simp only [Int.cast_natCast] at hx hy
  tauto

private theorem midpoint_mem_realRect_iff {r : PlacedRect} {a b : ℤ} :
    ((a : ℝ) + 1 / 2, (b : ℝ) + 1 / 2) ∈ r.realRect ↔ (a, b) ∈ r.cells := by
  rw [mem_realRect_iff, mem_cells_iff]
  have hx := @int_half_in_Icc_iff a r.x₀ r.x₁
  have hy := @int_half_in_Icc_iff b r.y₀ r.y₁
  simp only [Int.cast_natCast] at hx hy
  tauto

@[simp, grind =]
theorem disjoint_realInterior_iff_disjoint_cells {r₁ r₂ : PlacedRect} :
    Disjoint r₁.realInterior r₂.realInterior ↔ Disjoint r₁.cells r₂.cells := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [Finset.disjoint_left]
    intro ⟨a, b⟩ hp₁ hp₂
    exact Set.disjoint_left.mp h (midpoint_mem_realInterior_iff.mpr hp₁)
      (midpoint_mem_realInterior_iff.mpr hp₂)
  · rw [disjoint_cells_iff] at h
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    rw [mem_realInterior_iff] at hp₁ hp₂
    rcases h with hx | hx | hy | hy
    · have : (r₁.x₁ : ℝ) ≤ r₂.x₀ := by exact_mod_cast hx
      linarith
    · have : (r₂.x₁ : ℝ) ≤ r₁.x₀ := by exact_mod_cast hx
      linarith
    · have : (r₁.y₁ : ℝ) ≤ r₂.y₀ := by exact_mod_cast hy
      linarith
    · have : (r₂.y₁ : ℝ) ≤ r₁.y₀ := by exact_mod_cast hy
      linarith

/-- Corner quadruple `(x₀, y₀, x₁, y₁)` of a placed rectangle. -/
def toCorners (r : PlacedRect) : ℕ × ℕ × ℕ × ℕ :=
  (r.x₀, r.y₀, r.x₁, r.y₁)

/-- Definitional unfolding of `PlacedRect.toCorners`. -/
theorem toCorners_def (r : PlacedRect) : r.toCorners = (r.x₀, r.y₀, r.x₁, r.y₁) := rfl

@[simp, grind =]
theorem toCorners_inj {r₁ r₂ : PlacedRect} : r₁.toCorners = r₂.toCorners ↔ r₁ = r₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  simp only [toCorners_def, Prod.mk.injEq] at h
  ext
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

/-- Singleton `Finset` containing `[x₀, x₀ + w] × [y₀, y₀ + h]` when `0 < w` and `0 < h`, and `∅`
otherwise. -/
def singletonOfPos (x₀ y₀ w h : ℕ) : Finset PlacedRect :=
  if hp : 0 < w ∧ 0 < h then
    {⟨x₀, y₀, x₀ + w, y₀ + h,
      Nat.lt_add_of_pos_right hp.1, Nat.lt_add_of_pos_right hp.2⟩}
  else ∅

/-- Definitional unfolding of `PlacedRect.singletonOfPos`. -/
theorem singletonOfPos_def (x₀ y₀ w h : ℕ) :
    singletonOfPos x₀ y₀ w h =
      if hp : 0 < w ∧ 0 < h then
        {⟨x₀, y₀, x₀ + w, y₀ + h,
          Nat.lt_add_of_pos_right hp.1, Nat.lt_add_of_pos_right hp.2⟩}
      else ∅ := rfl

private theorem mem_singletonOfPos_iff {x₀ y₀ w h : ℕ} {r : PlacedRect} :
    r ∈ singletonOfPos x₀ y₀ w h ↔
      ∃ (hw : 0 < w) (hh : 0 < h),
        r = ⟨x₀, y₀, x₀ + w, y₀ + h,
          Nat.lt_add_of_pos_right hw, Nat.lt_add_of_pos_right hh⟩ := by
  rw [singletonOfPos_def]
  split_ifs with hp
  · rw [Finset.mem_singleton]
    exact ⟨fun hr ↦ ⟨hp.1, hp.2, hr⟩, fun ⟨_, _, hr⟩ ↦ hr⟩
  · simp only [Finset.notMem_empty, false_iff]
    rintro ⟨hw, hh, _⟩
    exact hp ⟨hw, hh⟩

private theorem card_singletonOfPos_of_pos {x₀ y₀ w h : ℕ} (hw : 0 < w) (hh : 0 < h) :
    #(singletonOfPos x₀ y₀ w h) = 1 := by
  have hp : 0 < w ∧ 0 < h := ⟨hw, hh⟩
  simp [singletonOfPos_def, hp]

private theorem sum_area_singletonOfPos_of_pos {x₀ y₀ w h : ℕ} (hw : 0 < w) (hh : 0 < h) :
    ∑ r ∈ singletonOfPos x₀ y₀ w h, r.area = w * h := by
  have hp : 0 < w ∧ 0 < h := ⟨hw, hh⟩
  simp [singletonOfPos_def, hp, area_def, width_def, height_def]

end PlacedRect

/-! ### Exact Square Tilings and Euclidean / `Finpartition` Bridges -/

/-- A finite collection `R` of placed rectangles forms an exact square tiling of the `n × n`
square if its lattice cell footprints are pairwise disjoint and their union equals
`Combinatorics.Grid.rectBoard n n`. -/
def IsSquareTiling (n : ℕ) (R : Finset PlacedRect) : Prop :=
  (R : Set PlacedRect).PairwiseDisjoint PlacedRect.cells ∧
    R.biUnion PlacedRect.cells = Combinatorics.Grid.rectBoard n n

/-- Definitional unfolding of `IsSquareTiling`. -/
theorem isSquareTiling_def (n : ℕ) (R : Finset PlacedRect) :
    IsSquareTiling n R =
      ((R : Set PlacedRect).PairwiseDisjoint PlacedRect.cells ∧
        R.biUnion PlacedRect.cells = Combinatorics.Grid.rectBoard n n) := rfl

@[simp, grind =]
theorem isSquareTiling_iff {n : ℕ} {R : Finset PlacedRect} :
    IsSquareTiling n R ↔
      (R : Set PlacedRect).PairwiseDisjoint PlacedRect.cells ∧
        R.biUnion PlacedRect.cells = Combinatorics.Grid.rectBoard n n := Iff.rfl

/-- Every rectangle in an `n × n` square tiling has right coordinate `x₁ ≤ n`. -/
theorem IsSquareTiling.x₁_le {n : ℕ} {R : Finset PlacedRect} (h : IsSquareTiling n R)
    {r : PlacedRect} (hr : r ∈ R) : r.x₁ ≤ n := by
  have hp : ((r.x₁ : ℤ) - 1, (r.y₀ : ℤ)) ∈ Combinatorics.Grid.rectBoard n n := by
    rw [← h.2, Finset.mem_biUnion]
    refine ⟨r, hr, PlacedRect.mem_cells_iff.mpr ?_⟩
    have := r.x₀_lt_x₁; have := r.y₀_lt_y₁; omega
  rw [Combinatorics.Grid.mem_rectBoard] at hp; omega

/-- Every rectangle in an `n × n` square tiling has top coordinate `y₁ ≤ n`. -/
theorem IsSquareTiling.y₁_le {n : ℕ} {R : Finset PlacedRect} (h : IsSquareTiling n R)
    {r : PlacedRect} (hr : r ∈ R) : r.y₁ ≤ n := by
  have hp : ((r.x₀ : ℤ), (r.y₁ : ℤ) - 1) ∈ Combinatorics.Grid.rectBoard n n := by
    rw [← h.2, Finset.mem_biUnion]
    refine ⟨r, hr, PlacedRect.mem_cells_iff.mpr ?_⟩
    have := r.x₀_lt_x₁; have := r.y₀_lt_y₁; omega
  rw [Combinatorics.Grid.mem_rectBoard] at hp; omega

/-- Every rectangle in an `n × n` square tiling has `width ≤ n`. -/
theorem IsSquareTiling.width_le {n : ℕ} {R : Finset PlacedRect} (h : IsSquareTiling n R)
    {r : PlacedRect} (hr : r ∈ R) : r.width ≤ n := by
  have := h.x₁_le hr; rw [PlacedRect.width_def]; omega

/-- Every rectangle in an `n × n` square tiling has `height ≤ n`. -/
theorem IsSquareTiling.height_le {n : ℕ} {R : Finset PlacedRect} (h : IsSquareTiling n R)
    {r : PlacedRect} (hr : r ∈ R) : r.height ≤ n := by
  have := h.y₁_le hr; rw [PlacedRect.height_def]; omega

/-- The areas of all rectangles in an `n × n` square tiling sum to `n * n`. -/
theorem IsSquareTiling.sum_area_eq {n : ℕ} {R : Finset PlacedRect} (h : IsSquareTiling n R) :
    ∑ r ∈ R, r.area = n * n := by
  have hcard := congrArg Finset.card h.2
  rw [Finset.card_biUnion h.1, Combinatorics.Grid.card_rectBoard] at hcard
  simpa only [PlacedRect.card_cells] using hcard

/-- Sufficient criterion for `IsSquareTiling n R`: pairwise disjointness, corner bounds `x₁ ≤ n`
and `y₁ ≤ n`, and total area `n * n`. -/
theorem isSquareTiling_of_pairwiseDisjoint_of_sum_area_eq {n : ℕ} {R : Finset PlacedRect}
    (hdisj : (R : Set PlacedRect).PairwiseDisjoint PlacedRect.cells)
    (hx : ∀ r ∈ R, r.x₁ ≤ n) (hy : ∀ r ∈ R, r.y₁ ≤ n)
    (hsum : ∑ r ∈ R, r.area = n * n) : IsSquareTiling n R := by
  refine ⟨hdisj, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨r, hr, hpr⟩
    rw [PlacedRect.mem_cells_iff] at hpr
    rw [Combinatorics.Grid.mem_rectBoard]
    have := hx r hr; have := hy r hr; omega
  · rw [Finset.card_biUnion hdisj, Combinatorics.Grid.card_rectBoard]
    simpa only [PlacedRect.card_cells] using hsum.ge

/-- Convert an `IsSquareTiling n R` into a `Finpartition` of `Combinatorics.Grid.rectBoard n n`
with parts `R.image PlacedRect.cells`. -/
def IsSquareTiling.toFinpartition {n : ℕ} {R : Finset PlacedRect}
    (h : IsSquareTiling n R) : Finpartition (Combinatorics.Grid.rectBoard n n) where
  parts := R.image PlacedRect.cells
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    rcases Finset.mem_image.mp hA with ⟨r₁, hr₁, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨r₂, hr₂, rfl⟩
    exact h.1 hr₁ hr₂ (fun heq ↦ hAB (heq ▸ rfl))
  sup_parts := by
    rw [Finset.sup_eq_biUnion, ← h.2]
    ext p
    simp
  bot_notMem := by
    intro hbot
    rcases Finset.mem_image.mp hbot with ⟨r, _, hr⟩
    exact r.cells_nonempty.ne_empty hr

@[simp, grind =]
theorem IsSquareTiling.toFinpartition_parts {n : ℕ} {R : Finset PlacedRect}
    (h : IsSquareTiling n R) : h.toFinpartition.parts = R.image PlacedRect.cells := rfl

/-- The `Finpartition` induced by `h : IsSquareTiling n R` is a valid `Finpartition.IsRectTiling`
by the underlying tile set `PlacedRect.toRectTile '' R`. -/
theorem IsSquareTiling.toFinpartition_isRectTiling {n : ℕ} {R : Finset PlacedRect}
    (h : IsSquareTiling n R) :
    h.toFinpartition.IsRectTiling (PlacedRect.toRectTile '' (R : Set PlacedRect)) := by
  intro part hpart
  rcases Finset.mem_image.mp hpart with ⟨r, hr, rfl⟩
  exact ⟨r.toRectTile, ⟨r, hr, rfl⟩, (r.x₀, r.y₀), rfl⟩

/-- An `IsSquareTiling n R` witnesses `Combinatorics.Grid.IsPerfectlyTileableBy` for `n × n`. -/
theorem IsSquareTiling.isPerfectlyTileableBy {n : ℕ} {R : Finset PlacedRect}
    (h : IsSquareTiling n R) :
    Combinatorics.Grid.IsPerfectlyTileableBy
      (PlacedRect.toRectTile '' (R : Set PlacedRect)) n n :=
  ⟨h.toFinpartition, h.toFinpartition_isRectTiling⟩

private noncomputable def clampedFloor (n : ℕ) (x : ℝ) : ℕ := min ⌊x⌋₊ (n - 1)

private theorem clampedFloor_bounds {n : ℕ} (hn : 0 < n) {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ n) :
    clampedFloor n x < n ∧ (clampedFloor n x : ℝ) ≤ x ∧ x ≤ (clampedFloor n x : ℝ) + 1 := by
  unfold clampedFloor
  refine ⟨by omega, ?_⟩
  by_cases hle : ⌊x⌋₊ ≤ n - 1
  · have hmin : min ⌊x⌋₊ (n - 1) = ⌊x⌋₊ := Nat.min_eq_left hle
    rw [hmin]
    exact ⟨Nat.floor_le hx₀, (Nat.lt_floor_add_one x).le⟩
  · have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx₀).mp (by omega)
    have hxeq : x = n := le_antisymm hx₁ hnx
    have hmin : min ⌊x⌋₊ (n - 1) = n - 1 := Nat.min_eq_right (by omega)
    rw [hmin, Nat.cast_sub hn, Nat.cast_one, hxeq]
    exact ⟨by linarith, by linarith⟩

/-- Euclidean characterization of `IsSquareTiling`: for `0 < n`, `R` tiles the discrete `n × n`
board iff the open interiors `r.realInterior` are pairwise disjoint and the closed rectangles
`r.realRect` cover `[0, n] × [0, n] ⊆ ℝ × ℝ`. -/
theorem isSquareTiling_iff_realRect {n : ℕ} {R : Finset PlacedRect} (hn : 0 < n) :
    IsSquareTiling n R ↔
      (R : Set PlacedRect).PairwiseDisjoint PlacedRect.realInterior ∧
        (⋃ r ∈ R, r.realRect) = Set.Icc (0 : ℝ) n ×ˢ Set.Icc (0 : ℝ) n := by
  have hdisj_iff :
      (R : Set PlacedRect).PairwiseDisjoint PlacedRect.cells ↔
        (R : Set PlacedRect).PairwiseDisjoint PlacedRect.realInterior :=
    ⟨fun h _ hr₁ _ hr₂ hne ↦
      PlacedRect.disjoint_realInterior_iff_disjoint_cells.mpr (h hr₁ hr₂ hne),
     fun h _ hr₁ _ hr₂ hne ↦
      PlacedRect.disjoint_realInterior_iff_disjoint_cells.mp (h hr₁ hr₂ hne)⟩
  refine ⟨fun h ↦ ⟨hdisj_iff.mp h.1, ?_⟩, fun ⟨hdisj, hcov⟩ ↦ ⟨hdisj_iff.mpr hdisj, ?_⟩⟩
  · apply Set.Subset.antisymm
    · rintro ⟨x, y⟩ hp
      rcases Set.mem_iUnion₂.mp hp with ⟨r, hr, hpr⟩
      rw [PlacedRect.mem_realRect_iff] at hpr
      have hrx : (r.x₁ : ℝ) ≤ n := by exact_mod_cast h.x₁_le hr
      have hry : (r.y₁ : ℝ) ≤ n := by exact_mod_cast h.y₁_le hr
      have hx₀ : (0 : ℝ) ≤ r.x₀ := Nat.cast_nonneg r.x₀
      have hy₀ : (0 : ℝ) ≤ r.y₀ := Nat.cast_nonneg r.y₀
      simp only [Set.mem_prod, Set.mem_Icc]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · intro p hp
      rcases p with ⟨x, y⟩
      simp only [Set.mem_prod, Set.mem_Icc] at hp
      rcases hp with ⟨⟨hx₀, hx₁⟩, ⟨hy₀, hy₁⟩⟩
      let a := clampedFloor n x
      let b := clampedFloor n y
      have ha := clampedFloor_bounds hn hx₀ hx₁
      have hb := clampedFloor_bounds hn hy₀ hy₁
      have hab : ((a : ℤ), (b : ℤ)) ∈ Combinatorics.Grid.rectBoard n n := by
        rw [Combinatorics.Grid.mem_rectBoard]; dsimp only; omega
      rw [← h.2, Finset.mem_biUnion] at hab
      rcases hab with ⟨r, hr, hcell⟩
      rw [PlacedRect.mem_cells_iff] at hcell
      dsimp only at hcell
      have hax₀ : (r.x₀ : ℝ) ≤ a := by exact_mod_cast (by omega : r.x₀ ≤ a)
      have hax₁ : (a : ℝ) + 1 ≤ r.x₁ := by exact_mod_cast (by omega : a + 1 ≤ r.x₁)
      have hby₀ : (r.y₀ : ℝ) ≤ b := by exact_mod_cast (by omega : r.y₀ ≤ b)
      have hby₁ : (b : ℝ) + 1 ≤ r.y₁ := by exact_mod_cast (by omega : b + 1 ≤ r.y₁)
      refine Set.mem_iUnion₂.mpr ⟨r, hr, PlacedRect.mem_realRect_iff.mpr ?_⟩
      dsimp only
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · ext ⟨a, b⟩
    have hmid :
        (((a : ℝ) + 1 / 2, (b : ℝ) + 1 / 2) ∈ Set.Icc (0 : ℝ) n ×ˢ Set.Icc (0 : ℝ) n) ↔
          (a, b) ∈ Combinatorics.Grid.rectBoard n n := by
      simp only [Set.mem_prod, Set.mem_Icc, Combinatorics.Grid.mem_rectBoard]
      have hx := @PlacedRect.int_half_in_Icc_iff a 0 n
      have hy := @PlacedRect.int_half_in_Icc_iff b 0 n
      simp only [Int.cast_zero, Int.cast_natCast] at hx hy
      tauto
    rw [← hmid, ← hcov, Finset.mem_biUnion, Set.mem_iUnion₂]
    exact ⟨fun ⟨r, hr, hcell⟩ ↦ ⟨r, hr, PlacedRect.midpoint_mem_realRect_iff.mpr hcell⟩,
      fun ⟨r, hr, hrect⟩ ↦ ⟨r, hr, PlacedRect.midpoint_mem_realRect_iff.mp hrect⟩⟩

/-! ### Mondrian Partitions and Defect -/

/-- A Mondrian partition of an `n × n` square: a tiling of the `n × n` square by at least two
axis-aligned integer rectangles whose unordered dimension pairs `s(width, height)` are pairwise
distinct. -/
@[ext]
structure MondrianPartition (n : ℕ) where
  /-- Finite set of placed rectangles forming the partition. -/
  rects : Finset PlacedRect
  /-- Non-triviality condition disallowing a single `n × n` square as a partition. -/
  two_le_card : 2 ≤ #rects
  /-- Exact square tiling condition on `Combinatorics.Grid.rectBoard n n`. -/
  isSquareTiling : IsSquareTiling n rects
  /-- Distinctness of unordered dimensions (`m × n` and `n × m` count as the same shape). -/
  injOn_dims : (rects : Set PlacedRect).InjOn PlacedRect.dims

namespace MondrianPartition

/-- Every Mondrian partition contains at least one rectangle. -/
theorem rects_nonempty {n : ℕ} (P : MondrianPartition n) : P.rects.Nonempty :=
  Finset.card_pos.mp (by have := P.two_le_card; omega)

/-- Finite set of areas of the rectangles in `P`. -/
def areas {n : ℕ} (P : MondrianPartition n) : Finset ℕ :=
  P.rects.image PlacedRect.area

/-- Definitional unfolding of `MondrianPartition.areas`. -/
theorem areas_def {n : ℕ} (P : MondrianPartition n) :
    P.areas = P.rects.image PlacedRect.area := rfl

/-- The area set of a Mondrian partition is nonempty. -/
theorem areas_nonempty {n : ℕ} (P : MondrianPartition n) : P.areas.Nonempty :=
  P.rects_nonempty.image PlacedRect.area

/-- Largest rectangle area in a Mondrian partition. -/
def maxArea {n : ℕ} (P : MondrianPartition n) : ℕ :=
  P.areas.max' (by exact P.areas_nonempty)

/-- Definitional unfolding of `MondrianPartition.maxArea`. -/
theorem maxArea_def {n : ℕ} (P : MondrianPartition n) :
    P.maxArea = P.areas.max' P.areas_nonempty := rfl

/-- Smallest rectangle area in a Mondrian partition. -/
def minArea {n : ℕ} (P : MondrianPartition n) : ℕ :=
  P.areas.min' (by exact P.areas_nonempty)

/-- Definitional unfolding of `MondrianPartition.minArea`. -/
theorem minArea_def {n : ℕ} (P : MondrianPartition n) :
    P.minArea = P.areas.min' P.areas_nonempty := rfl

/-- Defect `maxArea - minArea` of a Mondrian partition, measuring the spread between the largest
and smallest rectangle areas. -/
def defect {n : ℕ} (P : MondrianPartition n) : ℕ :=
  P.maxArea - P.minArea

/-- Definitional unfolding of `MondrianPartition.defect`. -/
theorem defect_def {n : ℕ} (P : MondrianPartition n) :
    P.defect = P.maxArea - P.minArea := rfl

/-- Every rectangle in `P` has area at most `P.maxArea`. -/
theorem area_le_maxArea {n : ℕ} (P : MondrianPartition n) {r : PlacedRect} (hr : r ∈ P.rects) :
    r.area ≤ P.maxArea :=
  Finset.le_max' P.areas r.area (Finset.mem_image_of_mem PlacedRect.area hr)

/-- Every rectangle in `P` has area at least `P.minArea`. -/
theorem minArea_le_area {n : ℕ} (P : MondrianPartition n) {r : PlacedRect} (hr : r ∈ P.rects) :
    P.minArea ≤ r.area :=
  Finset.min'_le P.areas r.area (Finset.mem_image_of_mem PlacedRect.area hr)

/-- Some rectangle in `P` attains `P.maxArea`. -/
theorem exists_area_eq_maxArea {n : ℕ} (P : MondrianPartition n) :
    ∃ r ∈ P.rects, r.area = P.maxArea :=
  Finset.mem_image.mp (Finset.max'_mem P.areas P.areas_nonempty)

/-- Some rectangle in `P` attains `P.minArea`. -/
theorem exists_area_eq_minArea {n : ℕ} (P : MondrianPartition n) :
    ∃ r ∈ P.rects, r.area = P.minArea :=
  Finset.mem_image.mp (Finset.min'_mem P.areas P.areas_nonempty)

/-- The minimum rectangle area in a Mondrian partition is strictly positive. -/
theorem minArea_pos {n : ℕ} (P : MondrianPartition n) : 0 < P.minArea := by
  rcases P.exists_area_eq_minArea with ⟨r, _, hr⟩
  exact hr ▸ r.area_pos

/-- The minimum area is bounded above by the maximum area. -/
theorem minArea_le_maxArea {n : ℕ} (P : MondrianPartition n) : P.minArea ≤ P.maxArea :=
  Finset.min'_le P.areas P.maxArea (Finset.max'_mem P.areas P.areas_nonempty)

/-- Any pairwise difference of rectangle areas in `P` is bounded by `P.defect`. -/
theorem area_sub_area_le_defect {n : ℕ} (P : MondrianPartition n) {r₁ r₂ : PlacedRect}
    (hr₁ : r₁ ∈ P.rects) (hr₂ : r₂ ∈ P.rects) : r₁.area - r₂.area ≤ P.defect := by
  have := P.area_le_maxArea hr₁; have := P.minArea_le_area hr₂; rw [defect_def]; omega

/-- If every rectangle area in `P` lies in `[a, b] ⊆ ℝ`, then `(P.defect : ℝ) ≤ b - a`. -/
theorem defect_le_of_area_bounds {n : ℕ} (P : MondrianPartition n) {a b : ℝ}
    (h : ∀ r ∈ P.rects, a ≤ (r.area : ℝ) ∧ (r.area : ℝ) ≤ b) :
    (P.defect : ℝ) ≤ b - a := by
  rcases P.exists_area_eq_maxArea with ⟨rM, hrM, hM⟩
  rcases P.exists_area_eq_minArea with ⟨rm, hrm, hm⟩
  have hcast : (P.defect : ℝ) = (P.maxArea : ℝ) - (P.minArea : ℝ) := by
    rw [defect_def, Nat.cast_sub P.minArea_le_maxArea]
  have hbM : (P.maxArea : ℝ) ≤ b := hM ▸ (h rM hrM).2
  have ham : a ≤ (P.minArea : ℝ) := hm ▸ (h rm hrm).1
  linarith

/-- If every rectangle area in `P` lies in `[a, b]` with `0 < a` and `0 < b`, then the number of
rectangles in `P` satisfies `n^2 / b ≤ #P.rects ≤ n^2 / a`. -/
theorem card_rects_bounds_of_area_bounds {n : ℕ} (P : MondrianPartition n) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (h : ∀ r ∈ P.rects, a ≤ (r.area : ℝ) ∧ (r.area : ℝ) ≤ b) :
    (n : ℝ) ^ 2 / b ≤ (#P.rects : ℝ) ∧ (#P.rects : ℝ) ≤ (n : ℝ) ^ 2 / a := by
  have hsum_nat := P.isSquareTiling.sum_area_eq
  have hsum : ∑ r ∈ P.rects, (r.area : ℝ) = (n : ℝ) ^ 2 := by
    have hcast : (∑ r ∈ P.rects, (r.area : ℝ)) = ((n * n : ℕ) : ℝ) := by
      rw [← Nat.cast_sum, hsum_nat]
    rw [hcast, Nat.cast_mul]; ring
  have hlow : (#P.rects : ℝ) * a ≤ (n : ℝ) ^ 2 := by
    calc
      (#P.rects : ℝ) * a = ∑ _r ∈ P.rects, a := by simp
      _ ≤ ∑ r ∈ P.rects, (r.area : ℝ) := Finset.sum_le_sum fun r hr ↦ (h r hr).1
      _ = (n : ℝ) ^ 2 := hsum
  have hhigh : (n : ℝ) ^ 2 ≤ (#P.rects : ℝ) * b := by
    calc
      (n : ℝ) ^ 2 = ∑ r ∈ P.rects, (r.area : ℝ) := hsum.symm
      _ ≤ ∑ _r ∈ P.rects, b := Finset.sum_le_sum fun r hr ↦ (h r hr).2
      _ = (#P.rects : ℝ) * b := by simp
  exact ⟨(div_le_iff₀ hb).mpr hhigh, (le_div_iff₀ ha).mpr hlow⟩

/-- In a zero-defect Mondrian partition, distinct rectangles have equal areas. -/
theorem area_eq_area_of_defect_eq_zero {n : ℕ} (P : MondrianPartition n) (hdef : P.defect = 0)
    {r₁ r₂ : PlacedRect} (hr₁ : r₁ ∈ P.rects) (hr₂ : r₂ ∈ P.rects) : r₁.area = r₂.area := by
  have := P.area_sub_area_le_defect hr₁ hr₂
  have := P.area_sub_area_le_defect hr₂ hr₁
  omega

/-- Zero-defect shared-dimension obstruction (horizontal): in a Mondrian partition of defect `0`,
any two distinct rectangles have distinct widths. -/
theorem width_ne_width_of_defect_eq_zero {n : ℕ} (P : MondrianPartition n)
    (hdef : P.defect = 0) {r₁ r₂ : PlacedRect} (hr₁ : r₁ ∈ P.rects) (hr₂ : r₂ ∈ P.rects)
    (hne : r₁ ≠ r₂) : r₁.width ≠ r₂.width := by
  intro hw
  have harea := P.area_eq_area_of_defect_eq_zero hdef hr₁ hr₂
  rw [PlacedRect.area_def, PlacedRect.area_def, hw] at harea
  have hh : r₁.height = r₂.height := Nat.eq_of_mul_eq_mul_left r₂.width_pos harea
  exact hne (P.injOn_dims hr₁ hr₂ (PlacedRect.dims_eq_dims_iff.mpr (Or.inl ⟨hw, hh⟩)))

/-- Zero-defect shared-dimension obstruction (vertical): in a Mondrian partition of defect `0`,
any two distinct rectangles have distinct heights. -/
theorem height_ne_height_of_defect_eq_zero {n : ℕ} (P : MondrianPartition n)
    (hdef : P.defect = 0) {r₁ r₂ : PlacedRect} (hr₁ : r₁ ∈ P.rects) (hr₂ : r₂ ∈ P.rects)
    (hne : r₁ ≠ r₂) : r₁.height ≠ r₂.height := by
  intro hh
  have harea := P.area_eq_area_of_defect_eq_zero hdef hr₁ hr₂
  rw [PlacedRect.area_def, PlacedRect.area_def, hh] at harea
  have hw : r₁.width = r₂.width := Nat.eq_of_mul_eq_mul_right r₂.height_pos harea
  exact hne (P.injOn_dims hr₁ hr₂ (PlacedRect.dims_eq_dims_iff.mpr (Or.inl ⟨hw, hh⟩)))

end MondrianPartition

/-! ### Concrete Benchmarks (`n = 0, 1, 2, 3, 15`) -/

/-- No Mondrian partition exists for `n = 0`. -/
theorem isEmpty_mondrianPartition_zero : IsEmpty (MondrianPartition 0) :=
  ⟨fun P ↦ by
    rcases P.rects_nonempty with ⟨r, hr⟩
    have := P.isSquareTiling.x₁_le hr; have := r.x₀_lt_x₁; omega⟩

/-- No Mondrian partition exists for `n = 1`, since at least two positive-area integer rectangles
cannot have areas summing to `1`. -/
theorem isEmpty_mondrianPartition_one : IsEmpty (MondrianPartition 1) :=
  ⟨fun P ↦ by
    have hsum := P.isSquareTiling.sum_area_eq
    have hcard : #P.rects ≤ ∑ r ∈ P.rects, r.area := by
      calc
        #P.rects = ∑ _r ∈ P.rects, 1 := by simp
        _ ≤ ∑ r ∈ P.rects, r.area := Finset.sum_le_sum fun r _ ↦ r.area_pos
    have := P.two_le_card; omega⟩

private def symArea : Sym2 ℕ → ℕ :=
  Sym2.lift ⟨(· * ·), Nat.mul_comm⟩

private theorem area_lt_sq_of_mem {n : ℕ} (P : MondrianPartition n) {r : PlacedRect}
    (hr : r ∈ P.rects) : r.area < n * n := by
  have hnot_sub : ¬ P.rects ⊆ {r} := fun hsub ↦ by
    have hle := Finset.card_le_card hsub
    have htwo := P.two_le_card
    simp only [Finset.card_singleton] at hle
    omega
  rcases Finset.not_subset.mp hnot_sub with ⟨r', hr', hne⟩
  rw [Finset.mem_singleton] at hne
  have hpair : ({r, r'} : Finset PlacedRect) ⊆ P.rects := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hle : r.area + r'.area ≤ ∑ x ∈ P.rects, x.area := by
    calc
      r.area + r'.area = ∑ x ∈ ({r, r'} : Finset PlacedRect), x.area :=
        (Finset.sum_pair (Ne.symm hne)).symm
      _ ≤ ∑ x ∈ P.rects, x.area :=
        Finset.sum_le_sum_of_subset_of_nonneg hpair fun _ _ _ ↦ Nat.zero_le _
  have := r'.area_pos; have := P.isSquareTiling.sum_area_eq; omega

/-- No Mondrian partition exists for `n = 2`: any proper tile of `2 × 2` has unordered dimensions
`1 × 1` or `1 × 2`, whose distinct areas sum to at most `1 + 2 = 3 < 4`. -/
theorem isEmpty_mondrianPartition_two : IsEmpty (MondrianPartition 2) :=
  ⟨fun P ↦ by
    have hsub : P.rects.image PlacedRect.dims ⊆ ({s(1, 1), s(1, 2)} : Finset (Sym2 ℕ)) := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨r, hr, rfl⟩
      have hw₁ := r.width_pos; have hh₁ := r.height_pos
      have hw₂ := P.isSquareTiling.width_le hr; have hh₂ := P.isSquareTiling.height_le hr
      have harea := area_lt_sq_of_mem P hr
      rw [PlacedRect.area_def] at harea
      rw [PlacedRect.dims_def]
      have hw_cases : r.width = 1 ∨ r.width = 2 := by omega
      have hh_cases : r.height = 1 ∨ r.height = 2 := by omega
      rcases hw_cases with hw | hw <;> rcases hh_cases with hh | hh <;>
        simp only [hw, hh] at harea ⊢ <;> first | omega | decide
    have hsum_eq : ∑ r ∈ P.rects, r.area = ∑ d ∈ P.rects.image PlacedRect.dims, symArea d := by
      rw [Finset.sum_image (fun r₁ hr₁ r₂ hr₂ hd ↦ P.injOn_dims hr₁ hr₂ hd)]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    have hle : ∑ d ∈ P.rects.image PlacedRect.dims, symArea d ≤
        ∑ d ∈ ({s(1, 1), s(1, 2)} : Finset (Sym2 ℕ)), symArea d :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
    have hval : ∑ d ∈ ({s(1, 1), s(1, 2)} : Finset (Sym2 ℕ)), symArea d = 3 := by decide
    have := P.isSquareTiling.sum_area_eq; omega⟩

/-- Optimal Mondrian partition of the `3 × 3` square into `[0, 2] × [0, 2]` (`2 × 2`, area `4`),
`[2, 3] × [0, 3]` (`1 × 3`, area `3`), and `[0, 2] × [2, 3]` (`2 × 1`, area `2`). -/
def mondrianPartitionThree : MondrianPartition 3 where
  rects :=
    {⟨0, 0, 2, 2, by omega, by omega⟩,
     ⟨2, 0, 3, 3, by omega, by omega⟩,
     ⟨0, 2, 2, 3, by omega, by omega⟩}
  two_le_card := by decide
  isSquareTiling := by
    refine isSquareTiling_of_pairwiseDisjoint_of_sum_area_eq ?_ (by decide) (by decide) (by decide)
    intro r₁ hr₁ r₂ hr₂ hne
    change Disjoint r₁.cells r₂.cells
    rw [PlacedRect.disjoint_cells_iff]
    revert hr₁ hr₂ hne r₁ r₂
    decide
  injOn_dims := by
    intro r₁ hr₁ r₂ hr₂ hd
    revert hr₁ hr₂ hd r₁ r₂
    decide

/-- The benchmark `mondrianPartitionThree` achieves defect `4 - 2 = 2`. -/
theorem defect_mondrianPartitionThree : mondrianPartitionThree.defect = 2 := by
  decide

/-- Every Mondrian partition of the `3 × 3` square has defect at least `2` (establishing optimality
of `mondrianPartitionThree`). -/
theorem two_le_defect_of_mondrianPartition_three (P : MondrianPartition 3) : 2 ≤ P.defect := by
  by_contra hlt
  have harea_mem : ∀ r ∈ P.rects, r.area ∈ ({1, 2, 3, 4, 6} : Finset ℕ) := by
    intro r hr
    have hw₁ := r.width_pos; have hh₁ := r.height_pos
    have hw₂ := P.isSquareTiling.width_le hr; have hh₂ := P.isSquareTiling.height_le hr
    have hlt9 := area_lt_sq_of_mem P hr
    rw [PlacedRect.area_def] at hlt9 ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hw_cases : r.width = 1 ∨ r.width = 2 ∨ r.width = 3 := by omega
    rcases hw_cases with hw | hw | hw <;> simp only [hw] at hlt9 ⊢ <;> omega
  have hinj_area : (P.rects : Set PlacedRect).InjOn PlacedRect.area := by
    intro r₁ hr₁ r₂ hr₂ heq
    have hw₁ := r₁.width_pos; have hh₁ := r₁.height_pos
    have hw₁' := P.isSquareTiling.width_le hr₁; have hh₁' := P.isSquareTiling.height_le hr₁
    have ha₁ := area_lt_sq_of_mem P hr₁
    have hw₂ := r₂.width_pos; have hh₂ := r₂.height_pos
    have hw₂' := P.isSquareTiling.width_le hr₂; have hh₂' := P.isSquareTiling.height_le hr₂
    have ha₂ := area_lt_sq_of_mem P hr₂
    rw [PlacedRect.area_def] at ha₁ ha₂
    rw [PlacedRect.area_def, PlacedRect.area_def] at heq
    apply P.injOn_dims hr₁ hr₂
    rw [PlacedRect.dims_def, PlacedRect.dims_def]
    have hc₁ : r₁.width = 1 ∨ r₁.width = 2 ∨ r₁.width = 3 := by omega
    have hd₁ : r₁.height = 1 ∨ r₁.height = 2 ∨ r₁.height = 3 := by omega
    have hc₂ : r₂.width = 1 ∨ r₂.width = 2 ∨ r₂.width = 3 := by omega
    have hd₂ : r₂.height = 1 ∨ r₂.height = 2 ∨ r₂.height = 3 := by omega
    rcases hc₁ with w1 | w1 | w1 <;> rcases hd₁ with d1 | d1 | d1 <;>
      rcases hc₂ with w2 | w2 | w2 <;> rcases hd₂ with d2 | d2 | d2 <;>
      simp only [w1, d1, w2, d2] at ha₁ ha₂ heq ⊢ <;> first | omega | decide
  have hsum_areas : ∑ a ∈ P.areas, a = 9 := by
    rw [MondrianPartition.areas_def, Finset.sum_image hinj_area]
    exact P.isSquareTiling.sum_area_eq
  have hsub_interval : P.areas ⊆ ({P.minArea, P.minArea + 1} : Finset ℕ) := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨r, hr, rfl⟩
    have := P.minArea_le_area hr; have := P.area_le_maxArea hr; have := P.defect_def
    rw [Finset.mem_insert, Finset.mem_singleton]; omega
  have hsum_le_pair : ∑ a ∈ P.areas, a ≤ P.minArea + (P.minArea + 1) := by
    calc
      ∑ a ∈ P.areas, a ≤ ∑ a ∈ ({P.minArea, P.minArea + 1} : Finset ℕ), a :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_interval fun _ _ _ ↦ Nat.zero_le _
      _ = P.minArea + (P.minArea + 1) := Finset.sum_pair (by omega)
  have hmin_mem : P.minArea ∈ ({1, 2, 3, 4, 6} : Finset ℕ) := by
    rcases P.exists_area_eq_minArea with ⟨r, hr, hmin⟩
    exact hmin ▸ harea_mem r hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmin_mem
  rcases hmin_mem with h1 | h2 | h3 | h4 | h6
  · omega
  · omega
  · omega
  · have hsub4 : P.areas ⊆ ({4} : Finset ℕ) := by
      intro a ha
      have h1 := hsub_interval ha
      rcases Finset.mem_image.mp ha with ⟨r, hr, rfl⟩
      have h2 := harea_mem r hr
      simp only [h4, Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢; omega
    have hle4 : ∑ a ∈ P.areas, a ≤ 4 := by
      calc
        ∑ a ∈ P.areas, a ≤ ∑ a ∈ ({4} : Finset ℕ), a :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub4 fun _ _ _ ↦ Nat.zero_le _
        _ = 4 := by simp
    omega
  · have hsub6 : P.areas ⊆ ({6} : Finset ℕ) := by
      intro a ha
      have h1 := hsub_interval ha
      rcases Finset.mem_image.mp ha with ⟨r, hr, rfl⟩
      have h2 := harea_mem r hr
      simp only [h6, Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢; omega
    have hle6 : ∑ a ∈ P.areas, a ≤ 6 := by
      calc
        ∑ a ∈ P.areas, a ≤ ∑ a ∈ ({6} : Finset ℕ), a :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub6 fun _ _ _ ↦ Nat.zero_le _
        _ = 6 := by simp
    omega

/-- Optimal 8-rectangle Mondrian partition of the `15 × 15` square with areas in `{24, 27, 28, 30,
32}` and defect `32 - 24 = 8`. -/
def mondrianPartitionFifteen : MondrianPartition 15 where
  rects :=
    {⟨0, 0, 2, 15, by omega, by omega⟩,
     ⟨2, 0, 5, 8, by omega, by omega⟩,
     ⟨5, 0, 15, 3, by omega, by omega⟩,
     ⟨5, 3, 11, 8, by omega, by omega⟩,
     ⟨11, 3, 15, 11, by omega, by omega⟩,
     ⟨2, 8, 11, 11, by omega, by omega⟩,
     ⟨2, 11, 8, 15, by omega, by omega⟩,
     ⟨8, 11, 15, 15, by omega, by omega⟩}
  two_le_card := by decide
  isSquareTiling := by
    refine isSquareTiling_of_pairwiseDisjoint_of_sum_area_eq ?_ (by decide) (by decide) (by decide)
    intro r₁ hr₁ r₂ hr₂ hne
    change Disjoint r₁.cells r₂.cells
    rw [PlacedRect.disjoint_cells_iff]
    revert hr₁ hr₂ hne r₁ r₂
    decide
  injOn_dims := by
    intro r₁ hr₁ r₂ hr₂ hd
    revert hr₁ hr₂ hd r₁ r₂
    decide

/-- The `15 × 15` benchmark `mondrianPartitionFifteen` achieves defect `32 - 24 = 8`. -/
theorem defect_mondrianPartitionFifteen : mondrianPartitionFifteen.defect = 8 := by
  decide

/-! ### Vertical Strip Tilings (`PartitionSquare` Geometry) -/

private theorem list_getD_eq_getElem : ∀ (l : List ℕ) (i : ℕ) (hi : i < l.length),
    l.getD i 0 = l[i]
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, hi => list_getD_eq_getElem xs i (Nat.lt_of_succ_lt_succ hi)

private theorem list_take_succ_sum : ∀ (l : List ℕ) (i : ℕ) (hi : i < l.length),
    (l.take (i + 1)).sum = (l.take i).sum + l[i]
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _ => by simp
  | _ :: xs, i + 1, hi => by
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
    simp only [List.take_succ_cons, List.sum_cons, List.getElem_cons_succ]
    rw [list_take_succ_sum xs i hi, Nat.add_assoc]

private theorem list_take_sum_mono : ∀ (l : List ℕ) {a b : ℕ}, a ≤ b →
    (l.take a).sum ≤ (l.take b).sum
  | [], _, _, _ => by simp
  | _ :: _, 0, _, _ => by simp
  | _ :: _, a + 1, 0, hab => absurd hab (Nat.not_succ_le_zero a)
  | x :: xs, a + 1, b + 1, hab => by
    simp only [List.take_succ_cons, List.sum_cons]
    exact Nat.add_le_add_left (list_take_sum_mono xs (Nat.le_of_succ_le_succ hab)) x

private theorem sum_range_getD_eq_sum_toFinset {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ (l : List ℕ), l.Nodup →
      ∑ i ∈ Finset.range l.length, f (l.getD i 0) = ∑ x ∈ l.toFinset, f x
  | [], _ => by simp
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.length_cons, Finset.sum_range_succ', List.toFinset_cons,
      Finset.sum_insert (List.mem_toFinset.not.mpr hnd.1)]
    have htail : ∑ i ∈ Finset.range xs.length, f ((x :: xs).getD (i + 1) 0) =
        ∑ i ∈ Finset.range xs.length, f (xs.getD i 0) :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    have hhead : (x :: xs).getD 0 0 = x := rfl
    rw [htail, hhead, sum_range_getD_eq_sum_toFinset f xs hnd.2, add_comm]

private theorem sum_range_sort_getD {M : Type*} [AddCommMonoid M] (S : Finset ℕ) (f : ℕ → M) :
    ∑ i ∈ Finset.range (S.sort (· ≤ ·)).length, f ((S.sort (· ≤ ·)).getD i 0) = ∑ x ∈ S, f x := by
  rw [sum_range_getD_eq_sum_toFinset f (S.sort (· ≤ ·)) (S.sort_nodup (· ≤ ·)),
    S.sort_toFinset (· ≤ ·)]

private theorem list_sum_range_getD : ∀ l : List ℕ,
    ∑ i ∈ Finset.range l.length, l.getD i 0 = l.sum
  | [] => by simp
  | x :: xs => by
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons]
    have htail : ∑ i ∈ Finset.range xs.length, (x :: xs).getD (i + 1) 0 =
        ∑ i ∈ Finset.range xs.length, xs.getD i 0 :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    have hhead : (x :: xs).getD 0 0 = x := rfl
    rw [htail, hhead, list_sum_range_getD xs, add_comm]

private theorem sum_sort_eq_sum (S : Finset ℕ) : (S.sort (· ≤ ·)).sum = ∑ x ∈ S, x := by
  rw [← list_sum_range_getD (S.sort (· ≤ ·))]
  exact sum_range_sort_getD S fun x ↦ x

/-- Vertical strip tiling constructed from a finite set `W` of strip widths (ordered via
`W.sort (· ≤ ·)`) and a family `H : ℕ → Finset ℕ` of heights per width `w` (ordered via
`(H w).sort (· ≤ ·)`). For the `i`-th width `w_i > 0` and `j`-th height `h_{i,j} > 0`, places the
rectangle `[x₀, x₀ + w_i] × [y₀, y₀ + h_{i,j}]` with `x₀ = ((W.sort (· ≤ ·)).take i).sum` and
`y₀ = (((H w_i).sort (· ≤ ·)).take j).sum`. -/
def stripTiling (W : Finset ℕ) (H : ℕ → Finset ℕ) : Finset PlacedRect :=
  let ws := W.sort (· ≤ ·)
  (Finset.range ws.length).biUnion fun i ↦
    let w := ws.getD i 0
    let x₀ := (ws.take i).sum
    let hs := (H w).sort (· ≤ ·)
    (Finset.range hs.length).biUnion fun j ↦
      PlacedRect.singletonOfPos x₀ ((hs.take j).sum) w (hs.getD j 0)

/-- Definitional unfolding of `stripTiling`. -/
theorem stripTiling_def (W : Finset ℕ) (H : ℕ → Finset ℕ) :
    stripTiling W H =
      let ws := W.sort (· ≤ ·)
      (Finset.range ws.length).biUnion fun i ↦
        let w := ws.getD i 0
        let x₀ := (ws.take i).sum
        let hs := (H w).sort (· ≤ ·)
        (Finset.range hs.length).biUnion fun j ↦
          PlacedRect.singletonOfPos x₀ ((hs.take j).sum) w (hs.getD j 0) := rfl

private theorem mem_stripTiling_unpack {W : Finset ℕ} {H : ℕ → Finset ℕ} {r : PlacedRect}
    (hr : r ∈ stripTiling W H) :
    let ws := W.sort (· ≤ ·)
    ∃ (i : ℕ) (hi : i < ws.length),
      let w := ws[i]
      let hs := (H w).sort (· ≤ ·)
      ∃ (j : ℕ) (hj : j < hs.length) (hw : 0 < w) (hh : 0 < hs[j]),
        r = ⟨(ws.take i).sum, (hs.take j).sum,
          (ws.take i).sum + w, (hs.take j).sum + hs[j],
          Nat.lt_add_of_pos_right hw, Nat.lt_add_of_pos_right hh⟩ := by
  rw [stripTiling_def] at hr
  simp only [Finset.mem_biUnion, Finset.mem_range] at hr
  rcases hr with ⟨i, hi, j, hj, hmem⟩
  have hwi := list_getD_eq_getElem (W.sort (· ≤ ·)) i hi
  rw [hwi] at hj hmem
  have hhj := list_getD_eq_getElem ((H (W.sort (· ≤ ·))[i]).sort (· ≤ ·)) j hj
  rw [hhj, PlacedRect.mem_singletonOfPos_iff] at hmem
  rcases hmem with ⟨hw, hh, rfl⟩
  exact ⟨i, hi, j, hj, hw, hh, rfl⟩

/-- Every rectangle in `stripTiling W H` has width `w ∈ W`, height `h ∈ H w`, and area `w * h`. -/
theorem dims_of_mem_stripTiling {W : Finset ℕ} {H : ℕ → Finset ℕ} {r : PlacedRect}
    (hr : r ∈ stripTiling W H) :
    ∃ w ∈ W, ∃ h ∈ H w, r.width = w ∧ r.height = h ∧ r.area = w * h := by
  rcases mem_stripTiling_unpack hr with ⟨i, hi, j, hj, _, _, rfl⟩
  refine ⟨(W.sort (· ≤ ·))[i], (W.mem_sort (· ≤ ·)).mp (List.getElem_mem hi),
    ((H (W.sort (· ≤ ·))[i]).sort (· ≤ ·))[j],
    ((H (W.sort (· ≤ ·))[i]).mem_sort (· ≤ ·)).mp (List.getElem_mem hj), ?_, ?_, ?_⟩
  · exact Nat.add_sub_cancel_left _ _
  · exact Nat.add_sub_cancel_left _ _
  · simp [PlacedRect.area_def, PlacedRect.width_def, PlacedRect.height_def]

private theorem disjoint_cells_of_strip_indices {W : Finset ℕ} {H : ℕ → Finset ℕ}
    {i₁ i₂ j₁ j₂ : ℕ}
    (hi₁ : i₁ < (W.sort (· ≤ ·)).length) (hi₂ : i₂ < (W.sort (· ≤ ·)).length)
    (hj₁ : j₁ < ((H (W.sort (· ≤ ·))[i₁]).sort (· ≤ ·)).length)
    (hj₂ : j₂ < ((H (W.sort (· ≤ ·))[i₂]).sort (· ≤ ·)).length)
    (hw₁ : 0 < (W.sort (· ≤ ·))[i₁]) (hw₂ : 0 < (W.sort (· ≤ ·))[i₂])
    (hh₁ : 0 < ((H (W.sort (· ≤ ·))[i₁]).sort (· ≤ ·))[j₁])
    (hh₂ : 0 < ((H (W.sort (· ≤ ·))[i₂]).sort (· ≤ ·))[j₂])
    (hne : i₁ ≠ i₂ ∨ j₁ ≠ j₂) :
    let ws := W.sort (· ≤ ·)
    let hs₁ := (H ws[i₁]).sort (· ≤ ·)
    let hs₂ := (H ws[i₂]).sort (· ≤ ·)
    Disjoint
      (PlacedRect.cells ⟨(ws.take i₁).sum, (hs₁.take j₁).sum,
        (ws.take i₁).sum + ws[i₁], (hs₁.take j₁).sum + hs₁[j₁],
        Nat.lt_add_of_pos_right hw₁, Nat.lt_add_of_pos_right hh₁⟩)
      (PlacedRect.cells ⟨(ws.take i₂).sum, (hs₂.take j₂).sum,
        (ws.take i₂).sum + ws[i₂], (hs₂.take j₂).sum + hs₂[j₂],
        Nat.lt_add_of_pos_right hw₂, Nat.lt_add_of_pos_right hh₂⟩) := by
  intro ws hs₁ hs₂
  rw [PlacedRect.disjoint_cells_iff]
  dsimp only
  by_cases h_i : i₁ = i₂
  · subst h_i
    have hj_ne : j₁ ≠ j₂ := hne.resolve_left (not_not.mpr rfl)
    rcases Nat.lt_or_gt_of_ne hj_ne with hlt | hgt
    · right; right; left
      exact (list_take_succ_sum hs₁ j₁ hj₁).symm.trans_le (list_take_sum_mono hs₁ hlt)
    · right; right; right
      exact (list_take_succ_sum hs₁ j₂ hj₂).symm.trans_le (list_take_sum_mono hs₁ hgt)
  · rcases Nat.lt_or_gt_of_ne h_i with hlt | hgt
    · left
      exact (list_take_succ_sum ws i₁ hi₁).symm.trans_le (list_take_sum_mono ws hlt)
    · right; left
      exact (list_take_succ_sum ws i₂ hi₂).symm.trans_le (list_take_sum_mono ws hgt)

private theorem pairwiseDisjoint_inner_strip (W : Finset ℕ) (H : ℕ → Finset ℕ)
    {i : ℕ} (hi : i < (W.sort (· ≤ ·)).length) :
    let ws := W.sort (· ≤ ·)
    let w := ws.getD i 0
    let hs := (H w).sort (· ≤ ·)
    (Finset.range hs.length : Set ℕ).PairwiseDisjoint fun j ↦
      PlacedRect.singletonOfPos ((ws.take i).sum) ((hs.take j).sum) w (hs.getD j 0) := by
  intro ws w hs j₁ hj₁ j₂ hj₂ hj_ne
  rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro r hr₁ hr₂
  dsimp only [hs, w] at hj₁ hj₂ hr₁ hr₂
  have hwi := list_getD_eq_getElem ws i hi
  rw [hwi] at hj₁ hj₂ hr₁ hr₂
  rw [list_getD_eq_getElem _ j₁ hj₁, PlacedRect.mem_singletonOfPos_iff] at hr₁
  rw [list_getD_eq_getElem _ j₂ hj₂, PlacedRect.mem_singletonOfPos_iff] at hr₂
  rcases hr₁ with ⟨hw₁, hh₁, heq₁⟩
  rcases hr₂ with ⟨hw₂, hh₂, heq₂⟩
  have hdisj := disjoint_cells_of_strip_indices hi hi hj₁ hj₂ hw₁ hw₂ hh₁ hh₂ (Or.inr hj_ne)
  dsimp only at hdisj
  rw [← heq₁, ← heq₂] at hdisj
  exact r.cells_nonempty.ne_empty (disjoint_self.mp hdisj)

private theorem pairwiseDisjoint_outer_strip (W : Finset ℕ) (H : ℕ → Finset ℕ) :
    let ws := W.sort (· ≤ ·)
    (Finset.range ws.length : Set ℕ).PairwiseDisjoint fun i ↦
      let w := ws.getD i 0
      let hs := (H w).sort (· ≤ ·)
      (Finset.range hs.length).biUnion fun j ↦
        PlacedRect.singletonOfPos ((ws.take i).sum) ((hs.take j).sum) w (hs.getD j 0) := by
  intro ws i₁ hi₁ i₂ hi₂ hi_ne
  rw [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro r hr₁ hr₂
  rw [Finset.mem_biUnion] at hr₁ hr₂
  rcases hr₁ with ⟨j₁, hj₁, hr₁⟩
  rcases hr₂ with ⟨j₂, hj₂, hr₂⟩
  rw [Finset.mem_range] at hj₁ hj₂
  have hwi₁ := list_getD_eq_getElem ws i₁ hi₁
  have hwi₂ := list_getD_eq_getElem ws i₂ hi₂
  rw [hwi₁] at hj₁ hr₁
  rw [hwi₂] at hj₂ hr₂
  rw [list_getD_eq_getElem _ j₁ hj₁, PlacedRect.mem_singletonOfPos_iff] at hr₁
  rw [list_getD_eq_getElem _ j₂ hj₂, PlacedRect.mem_singletonOfPos_iff] at hr₂
  rcases hr₁ with ⟨hw₁, hh₁, heq₁⟩
  rcases hr₂ with ⟨hw₂, hh₂, heq₂⟩
  have hdisj := disjoint_cells_of_strip_indices hi₁ hi₂ hj₁ hj₂ hw₁ hw₂ hh₁ hh₂ (Or.inl hi_ne)
  dsimp only at hdisj
  rw [← heq₁, ← heq₂] at hdisj
  exact r.cells_nonempty.ne_empty (disjoint_self.mp hdisj)

/-- When all strip widths in `W` and heights in `H w` are positive, the total number of rectangles
in `stripTiling W H` equals `∑ w ∈ W, #(H w)`. -/
theorem card_stripTiling {W : Finset ℕ} {H : ℕ → Finset ℕ}
    (hW_pos : ∀ w ∈ W, 0 < w) (hH_pos : ∀ w ∈ W, ∀ h ∈ H w, 0 < h) :
    #(stripTiling W H) = ∑ w ∈ W, #(H w) := by
  rw [stripTiling_def, Finset.card_biUnion (pairwiseDisjoint_outer_strip W H)]
  let ws := W.sort (· ≤ ·)
  calc
    ∑ i ∈ Finset.range ws.length,
        #((Finset.range ((H (ws.getD i 0)).sort (· ≤ ·)).length).biUnion fun j ↦
          PlacedRect.singletonOfPos ((ws.take i).sum)
            ((((H (ws.getD i 0)).sort (· ≤ ·)).take j).sum)
            (ws.getD i 0) (((H (ws.getD i 0)).sort (· ≤ ·)).getD j 0))
      = ∑ i ∈ Finset.range ws.length, #(H (ws.getD i 0)) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        rw [Finset.card_biUnion (pairwiseDisjoint_inner_strip W H hi)]
        have hwi := list_getD_eq_getElem ws i hi
        have hw_mem : ws[i] ∈ W := (W.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
        calc
          ∑ j ∈ Finset.range ((H (ws.getD i 0)).sort (· ≤ ·)).length,
              #(PlacedRect.singletonOfPos ((ws.take i).sum)
                ((((H (ws.getD i 0)).sort (· ≤ ·)).take j).sum)
                (ws.getD i 0) (((H (ws.getD i 0)).sort (· ≤ ·)).getD j 0))
            = ∑ _j ∈ Finset.range ((H (ws.getD i 0)).sort (· ≤ ·)).length, 1 := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rw [Finset.mem_range] at hj
              rw [hwi] at hj ⊢
              rw [list_getD_eq_getElem _ j hj]
              have hh_mem : ((H ws[i]).sort (· ≤ ·))[j] ∈ H ws[i] :=
                ((H ws[i]).mem_sort (· ≤ ·)).mp (List.getElem_mem hj)
              exact PlacedRect.card_singletonOfPos_of_pos (hW_pos _ hw_mem)
                (hH_pos _ hw_mem _ hh_mem)
          _ = ((H (ws.getD i 0)).sort (· ≤ ·)).length := by simp
          _ = #(H (ws.getD i 0)) := Finset.length_sort (· ≤ ·)
    _ = ∑ w ∈ W, #(H w) := sum_range_sort_getD W fun w ↦ #(H w)

/-- If the positive widths in `W` sum to `n` and, for every `w ∈ W`, the positive heights in `H w`
sum to `n`, then `stripTiling W H` is an exact square tiling of the `n × n` square. -/
theorem isSquareTiling_stripTiling {n : ℕ} {W : Finset ℕ} {H : ℕ → Finset ℕ}
    (hW_pos : ∀ w ∈ W, 0 < w) (hW_sum : ∑ w ∈ W, w = n)
    (hH_pos : ∀ w ∈ W, ∀ h ∈ H w, 0 < h) (hH_sum : ∀ w ∈ W, ∑ h ∈ H w, h = n) :
    IsSquareTiling n (stripTiling W H) := by
  let ws := W.sort (· ≤ ·)
  refine isSquareTiling_of_pairwiseDisjoint_of_sum_area_eq ?_ ?_ ?_ ?_
  · intro r₁ hr₁ r₂ hr₂ hne
    rcases mem_stripTiling_unpack hr₁ with ⟨i₁, hi₁, j₁, hj₁, hw₁, hh₁, heq₁⟩
    rcases mem_stripTiling_unpack hr₂ with ⟨i₂, hi₂, j₂, hj₂, hw₂, hh₂, heq₂⟩
    have hidx : i₁ ≠ i₂ ∨ j₁ ≠ j₂ := by
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨rfl, rfl⟩
      exact hne (heq₁.trans heq₂.symm)
    change Disjoint r₁.cells r₂.cells
    rw [heq₁, heq₂]
    exact disjoint_cells_of_strip_indices hi₁ hi₂ hj₁ hj₂ hw₁ hw₂ hh₁ hh₂ hidx
  · intro r hr
    rcases mem_stripTiling_unpack hr with ⟨i, hi, _, _, _, _, rfl⟩
    dsimp only
    calc
      (ws.take i).sum + ws[i] = (ws.take (i + 1)).sum := (list_take_succ_sum ws i hi).symm
      _ ≤ (ws.take ws.length).sum := list_take_sum_mono ws hi
      _ = ws.sum := by rw [List.take_length]
      _ = ∑ w ∈ W, w := sum_sort_eq_sum W
      _ = n := hW_sum
  · intro r hr
    rcases mem_stripTiling_unpack hr with ⟨i, hi, j, hj, _, _, rfl⟩
    dsimp only
    have hw_mem : ws[i] ∈ W := (W.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
    let hs := (H ws[i]).sort (· ≤ ·)
    calc
      (hs.take j).sum + hs[j] = (hs.take (j + 1)).sum := (list_take_succ_sum hs j hj).symm
      _ ≤ (hs.take hs.length).sum := list_take_sum_mono hs hj
      _ = hs.sum := by rw [List.take_length]
      _ = ∑ h ∈ H ws[i], h := sum_sort_eq_sum (H ws[i])
      _ = n := hH_sum _ hw_mem
  · rw [stripTiling_def, Finset.sum_biUnion (pairwiseDisjoint_outer_strip W H)]
    calc
      ∑ i ∈ Finset.range ws.length,
          ∑ r ∈ (Finset.range ((H (ws.getD i 0)).sort (· ≤ ·)).length).biUnion (fun j ↦
            PlacedRect.singletonOfPos ((ws.take i).sum)
              ((((H (ws.getD i 0)).sort (· ≤ ·)).take j).sum)
              (ws.getD i 0) (((H (ws.getD i 0)).sort (· ≤ ·)).getD j 0)), r.area
        = ∑ i ∈ Finset.range ws.length, ws.getD i 0 * ∑ h ∈ H (ws.getD i 0), h := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          rw [Finset.sum_biUnion (pairwiseDisjoint_inner_strip W H hi)]
          have hwi := list_getD_eq_getElem ws i hi
          have hw_mem : ws[i] ∈ W := (W.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
          calc
            ∑ j ∈ Finset.range ((H (ws.getD i 0)).sort (· ≤ ·)).length,
                ∑ r ∈ PlacedRect.singletonOfPos ((ws.take i).sum)
                  ((((H (ws.getD i 0)).sort (· ≤ ·)).take j).sum)
                  (ws.getD i 0) (((H (ws.getD i 0)).sort (· ≤ ·)).getD j 0), r.area
              = ∑ j ∈ Finset.range ((H (ws.getD i 0)).sort (· ≤ ·)).length,
                  ws.getD i 0 * ((H (ws.getD i 0)).sort (· ≤ ·)).getD j 0 := by
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                rw [Finset.mem_range] at hj
                rw [hwi] at hj ⊢
                rw [list_getD_eq_getElem _ j hj]
                have hh_mem : ((H ws[i]).sort (· ≤ ·))[j] ∈ H ws[i] :=
                  ((H ws[i]).mem_sort (· ≤ ·)).mp (List.getElem_mem hj)
                exact PlacedRect.sum_area_singletonOfPos_of_pos (hW_pos _ hw_mem)
                  (hH_pos _ hw_mem _ hh_mem)
            _ = ∑ h ∈ H (ws.getD i 0), ws.getD i 0 * h :=
                sum_range_sort_getD (H (ws.getD i 0)) fun h ↦ ws.getD i 0 * h
            _ = ws.getD i 0 * ∑ h ∈ H (ws.getD i 0), h := (Finset.mul_sum _ _ _).symm
      _ = ∑ w ∈ W, w * ∑ h ∈ H w, h := sum_range_sort_getD W fun w ↦ w * ∑ h ∈ H w, h
      _ = ∑ w ∈ W, w * n := Finset.sum_congr rfl fun w hw ↦ by rw [hH_sum w hw]
      _ = (∑ w ∈ W, w) * n := (Finset.sum_mul _ _ _).symm
      _ = n * n := by rw [hW_sum]

/-- Construct a `MondrianPartition n` from a vertical strip tiling whenever `W` has at least two
positive widths summing to `n`, each `H w` consists of positive heights summing to `n`, and every
strip width is strictly smaller than every rectangle height (`w₁ < h`). Strict separation between
widths and heights prevents transposed dimension collisions, while distinctness within `W` and
within each `H w` ensures all `(w, h)` pairs are distinct. -/
def stripMondrianPartition {n : ℕ} {W : Finset ℕ} {H : ℕ → Finset ℕ}
    (hW_card : 2 ≤ #W) (hW_pos : ∀ w ∈ W, 0 < w) (hW_sum : ∑ w ∈ W, w = n)
    (hH_pos : ∀ w ∈ W, ∀ h ∈ H w, 0 < h) (hH_sum : ∀ w ∈ W, ∑ h ∈ H w, h = n)
    (h_lt : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ h ∈ H w₂, w₁ < h) : MondrianPartition n where
  rects := stripTiling W H
  two_le_card := by
    rw [card_stripTiling hW_pos hH_pos]
    have hW_ne : W.Nonempty := Finset.card_pos.mp (by omega)
    rcases hW_ne with ⟨w₀, hw₀⟩
    have hn_pos : 0 < n := by
      have hle : w₀ ≤ ∑ w ∈ W, w :=
        Finset.single_le_sum (f := fun w ↦ w) (fun _ _ ↦ Nat.zero_le _) hw₀
      have := hW_pos w₀ hw₀; omega
    have hH_card : ∀ w ∈ W, 1 ≤ #(H w) := by
      intro w hw
      by_contra hzero
      have hempty : H w = ∅ := Finset.card_eq_zero.mp (by omega)
      have hsum0 := hH_sum w hw
      rw [hempty, Finset.sum_empty] at hsum0; omega
    calc
      2 ≤ #W := hW_card
      _ = ∑ _w ∈ W, 1 := by simp
      _ ≤ ∑ w ∈ W, #(H w) := Finset.sum_le_sum hH_card
  isSquareTiling := isSquareTiling_stripTiling hW_pos hW_sum hH_pos hH_sum
  injOn_dims := by
    intro r₁ hr₁ r₂ hr₂ hd
    rcases mem_stripTiling_unpack hr₁ with ⟨i₁, hi₁, j₁, hj₁, _, _, rfl⟩
    rcases mem_stripTiling_unpack hr₂ with ⟨i₂, hi₂, j₂, hj₂, _, _, rfl⟩
    let ws := W.sort (· ≤ ·)
    have hw₁_mem : ws[i₁] ∈ W := (W.mem_sort (· ≤ ·)).mp (List.getElem_mem hi₁)
    have hw₂_mem : ws[i₂] ∈ W := (W.mem_sort (· ≤ ·)).mp (List.getElem_mem hi₂)
    have hh₂_mem : ((H ws[i₂]).sort (· ≤ ·))[j₂] ∈ H ws[i₂] :=
      ((H ws[i₂]).mem_sort (· ≤ ·)).mp (List.getElem_mem hj₂)
    rw [PlacedRect.dims_eq_dims_iff] at hd
    simp only [PlacedRect.width_def, PlacedRect.height_def, Nat.add_sub_cancel_left] at hd
    rcases hd with ⟨hw_eq, hh_eq⟩ | ⟨hw_eq, _⟩
    · have hi_eq : i₁ = i₂ :=
        ((W.sort_nodup (· ≤ ·)).getElem_inj_iff (hi := hi₁) (hj := hi₂)).mp hw_eq
      subst hi_eq
      have hj_eq : j₁ = j₂ :=
        (((H ws[i₁]).sort_nodup (· ≤ ·)).getElem_inj_iff (hi := hj₁) (hj := hj₂)).mp hh_eq
      subst hj_eq
      rfl
    · exact absurd hw_eq (ne_of_lt (h_lt ws[i₁] hw₁_mem ws[i₂] hw₂_mem _ hh₂_mem))

@[simp, grind =]
theorem rects_stripMondrianPartition {n : ℕ} {W : Finset ℕ} {H : ℕ → Finset ℕ}
    (hW_card : 2 ≤ #W) (hW_pos : ∀ w ∈ W, 0 < w) (hW_sum : ∑ w ∈ W, w = n)
    (hH_pos : ∀ w ∈ W, ∀ h ∈ H w, 0 < h) (hH_sum : ∀ w ∈ W, ∑ h ∈ H w, h = n)
    (h_lt : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ h ∈ H w₂, w₁ < h) :
    (stripMondrianPartition hW_card hW_pos hW_sum hH_pos hH_sum h_lt).rects = stripTiling W H :=
  rfl

/-- Defect upper bound for `stripMondrianPartition` from uniform real bounds `a ≤ w * h ≤ b` on all
strip products `w * h`. -/
theorem defect_stripMondrianPartition_le {n : ℕ} {W : Finset ℕ} {H : ℕ → Finset ℕ}
    (hW_card : 2 ≤ #W) (hW_pos : ∀ w ∈ W, 0 < w) (hW_sum : ∑ w ∈ W, w = n)
    (hH_pos : ∀ w ∈ W, ∀ h ∈ H w, 0 < h) (hH_sum : ∀ w ∈ W, ∑ h ∈ H w, h = n)
    (h_lt : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ h ∈ H w₂, w₁ < h)
    {a b : ℝ} (hab : ∀ w ∈ W, ∀ h ∈ H w, a ≤ (w : ℝ) * h ∧ (w : ℝ) * h ≤ b) :
    ((stripMondrianPartition hW_card hW_pos hW_sum hH_pos hH_sum h_lt).defect : ℝ) ≤ b - a := by
  refine (stripMondrianPartition hW_card hW_pos hW_sum hH_pos hH_sum h_lt).defect_le_of_area_bounds
    fun r hr ↦ ?_
  rw [rects_stripMondrianPartition] at hr
  rcases dims_of_mem_stripTiling hr with ⟨w, hw, h, hh, _, _, harea⟩
  rw [harea, Nat.cast_mul]
  exact hab w hw h hh

end Papers.arxiv_2609_01998
