module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierluigi San Pietro, Stefano Crespi
   Reghizzi, Antonio Restivo, "Guillotine and Tiling Cofiniteness in Unary Picture Languages",
   arXiv:2608.24260, https://arxiv.org/abs/2608.24260, DOI:
   https://doi.org/10.4204/EPTCS.451.19. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subsemigroup.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.PNat.Basic
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import TauCeti.NumberTheory.FrobeniusNumber

/-!
# Unary Picture Languages: Tilings, Guillotine Closure, and Semigroup Preliminaries

This module formalizes the core definitions and preliminaries from Section 2
(`main.tex:222-451`) and the Klarner-system definitions from Section 4 (`main.tex:873-911`)
of San Pietro, Crespi Reghizzi, and Restivo, *Guillotine and Tiling Cofiniteness in Unary
Picture Languages* (`arXiv:2608.24260`).

Unary pictures are identified with their sizes `(h, w) : ℕ+ × ℕ+` (positive height and width).

## Main definitions

* `PlacedTile`, `PlacedTile.cells`, `rectCells`: concrete rectangular blocks of grid cells.
* `Tiling`: a partition of `rectCells h w` into pairwise disjoint placed tiles whose sizes lie in
  `F`.
* `tilingClosure` ($F^{++}$): sizes admitting a tiling by elements of `F`.
* `GuillotineMem`, `guillotineClosure` ($F^{\ominus\overt +}$): smallest set containing `F`
  closed under horizontal and vertical composition.
* `IsAsymptoticallyCofinite`: Definition 1 (`main.tex:421-427`), containing a northeast quadrant.
* `pnatSetGcd`, `tileHeights` ($H$), `tileWidthPrimes` ($P$), `tileHeightsAvoid` ($H_d$),
  `guillotineWidths` ($W_h$): arithmetic sets derived from a tile set `F`.
* `IsKlarnerSystem` (Definition 2, `main.tex:873-888`), `IsCClosed`, `IsTClosed`, `klarnerPrimes`
  ($\Pi(S)$): Klarner systems and their prime elements.

## Main results

* `guillotineClosure_subset_tilingClosure`: $F^{\ominus\overt +} \subseteq F^{++}$.
* `isKlarnerSystem_guillotineClosure`, `isKlarnerSystem_tilingClosure`: both closures are Klarner
  systems.
* `addSubsemigroup_cofinite_iff_gcd_eq_one` (Lemma 1, `lem:semigroup-cofinite`): an additive
  subsemigroup of `ℕ+` is cofinite iff its gcd is `1`.
-/

public section

namespace Papers.arxiv_2608_24260

/-! ### Placed rectangular tiles and tilings -/

/-- A placed rectangular tile on the integer grid, occupying rows
`[rowStart, rowStart + height)` and columns `[colStart, colStart + width)`. -/
@[ext]
structure PlacedTile where
  /-- Starting row index (0-based). -/
  rowStart : ℕ
  /-- Starting column index (0-based). -/
  colStart : ℕ
  /-- Positive height (number of rows). -/
  height : ℕ+
  /-- Positive width (number of columns). -/
  width : ℕ+
deriving DecidableEq

/-- The rectangular grid of cells `{0, ..., h - 1} × {0, ..., w - 1}` of size `(h, w)`. -/
def rectCells (h w : ℕ+) : Finset (ℕ × ℕ) :=
  Finset.Ico 0 (h : ℕ) ×ˢ Finset.Ico 0 (w : ℕ)

/-- The finite set of grid cells occupied by a placed tile. -/
def PlacedTile.cells (t : PlacedTile) : Finset (ℕ × ℕ) :=
  Finset.Ico t.rowStart (t.rowStart + t.height) ×ˢ Finset.Ico t.colStart (t.colStart + t.width)

/-- Translate a placed tile by `(dr, dc)`. -/
def PlacedTile.shift (dr dc : ℕ) (t : PlacedTile) : PlacedTile where
  rowStart := t.rowStart + dr
  colStart := t.colStart + dc
  height := t.height
  width := t.width

theorem mem_rectCells {h w : ℕ+} {p : ℕ × ℕ} :
    p ∈ rectCells h w ↔ p.1 < (h : ℕ) ∧ p.2 < (w : ℕ) := by
  simp [rectCells]

theorem PlacedTile.mem_cells {t : PlacedTile} {p : ℕ × ℕ} :
    p ∈ t.cells ↔
      t.rowStart ≤ p.1 ∧ p.1 < t.rowStart + t.height ∧
      t.colStart ≤ p.2 ∧ p.2 < t.colStart + t.width := by
  simp [PlacedTile.cells, and_assoc]

/-- Every placed tile occupies at least one cell (its top-left corner). -/
theorem PlacedTile.cells_nonempty (t : PlacedTile) : t.cells.Nonempty := by
  refine ⟨(t.rowStart, t.colStart), ?_⟩
  rw [PlacedTile.mem_cells]
  exact ⟨le_rfl, Nat.lt_add_of_pos_right t.height.pos,
    le_rfl, Nat.lt_add_of_pos_right t.width.pos⟩

@[simp]
theorem PlacedTile.shift_rowStart (dr dc : ℕ) (t : PlacedTile) :
    (t.shift dr dc).rowStart = t.rowStart + dr := by rfl

@[simp]
theorem PlacedTile.shift_colStart (dr dc : ℕ) (t : PlacedTile) :
    (t.shift dr dc).colStart = t.colStart + dc := by rfl

@[simp]
theorem PlacedTile.shift_height (dr dc : ℕ) (t : PlacedTile) :
    (t.shift dr dc).height = t.height := by rfl

@[simp]
theorem PlacedTile.shift_width (dr dc : ℕ) (t : PlacedTile) :
    (t.shift dr dc).width = t.width := by rfl

/-- Translating tiles by a fixed offset is injective. -/
theorem PlacedTile.shift_injective (dr dc : ℕ) : Function.Injective (PlacedTile.shift dr dc) := by
  intro t₁ t₂ h
  ext
  · exact Nat.add_right_cancel (congrArg PlacedTile.rowStart h)
  · exact Nat.add_right_cancel (congrArg PlacedTile.colStart h)
  · simpa [PlacedTile.shift_height] using congrArg PlacedTile.height h
  · simpa [PlacedTile.shift_width] using congrArg PlacedTile.width h

/-- Translating a tile shifts its occupied cells by `(dr, dc)`. -/
theorem PlacedTile.cells_shift (dr dc : ℕ) (t : PlacedTile) :
    (t.shift dr dc).cells = t.cells.image (fun p : ℕ × ℕ ↦ (p.1 + dr, p.2 + dc)) := by
  ext ⟨r, c⟩
  simp only [PlacedTile.mem_cells, PlacedTile.shift_rowStart, PlacedTile.shift_colStart,
    PlacedTile.shift_height, PlacedTile.shift_width, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨hr₁, hr₂, hc₁, hc₂⟩
    refine ⟨(r - dr, c - dc), ?_, ?_⟩
    · refine ⟨by omega, by omega, by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
  · rintro ⟨⟨r', c'⟩, ⟨hr₁, hr₂, hc₁, hc₂⟩, rfl, rfl⟩
    exact ⟨by omega, by omega, by omega, by omega⟩

/-- The image of `rectCells h w` under shifting by `(dr, dc)` is the cell set of a single
placed tile at `(dr, dc)` of size `(h, w)`. -/
theorem image_rectCells_shift (dr dc : ℕ) (h w : ℕ+) :
    (rectCells h w).image (fun p : ℕ × ℕ ↦ (p.1 + dr, p.2 + dc)) =
      (PlacedTile.mk dr dc h w).cells := by
  ext ⟨r, c⟩
  simp only [Finset.mem_image, mem_rectCells, Prod.mk.injEq, PlacedTile.mem_cells]
  constructor
  · rintro ⟨⟨r', c'⟩, ⟨hr, hc⟩, rfl, rfl⟩
    exact ⟨by omega, by omega, by omega, by omega⟩
  · rintro ⟨hr₁, hr₂, hc₁, hc₂⟩
    exact ⟨(r - dr, c - dc), ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- A tiling of the rectangle of size `(h, w)` by tiles whose sizes lie in `F`. -/
structure Tiling (F : Set (ℕ+ × ℕ+)) (h w : ℕ+) where
  /-- The finite set of placed tiles in the tiling. -/
  tiles : Finset PlacedTile
  /-- Every placed tile has its size in `F`. -/
  size_mem : ∀ t ∈ tiles, (t.height, t.width) ∈ F
  /-- Distinct placed tiles occupy pairwise disjoint sets of cells. -/
  pairwiseDisjoint : (tiles : Set PlacedTile).PairwiseDisjoint PlacedTile.cells
  /-- The union of the occupied cells is the full rectangle `rectCells h w`. -/
  biUnion_cells : tiles.biUnion PlacedTile.cells = rectCells h w

/-- A single tile of size `(h, w) ∈ F` tiles the `(h, w)` rectangle. -/
def Tiling.single {F : Set (ℕ+ × ℕ+)} {h w : ℕ+} (hm : (h, w) ∈ F) : Tiling F h w where
  tiles := {⟨0, 0, h, w⟩}
  size_mem := by
    intro t ht
    rw [Finset.mem_singleton.mp ht]
    exact hm
  pairwiseDisjoint := by
    intro t₁ ht₁ t₂ ht₂ hne
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ht₁ ht₂
    exact (hne (ht₁.trans ht₂.symm)).elim
  biUnion_cells := by
    simp [PlacedTile.cells, rectCells]

/-- Any tile in a tiling occupies only cells within `rectCells h w`. -/
theorem Tiling.cells_subset {F : Set (ℕ+ × ℕ+)} {h w : ℕ+} (T : Tiling F h w)
    {t : PlacedTile} (ht : t ∈ T.tiles) : t.cells ⊆ rectCells h w := by
  rw [← T.biUnion_cells]
  exact Finset.subset_biUnion_of_mem PlacedTile.cells ht

/-- Monotonicity of tilings with respect to enlarging the tile set. -/
def Tiling.mono {F₁ F₂ : Set (ℕ+ × ℕ+)} {h w : ℕ+} (hsub : F₁ ⊆ F₂) (T : Tiling F₁ h w) :
    Tiling F₂ h w where
  tiles := T.tiles
  size_mem := fun t ht ↦ hsub (T.size_mem t ht)
  pairwiseDisjoint := T.pairwiseDisjoint
  biUnion_cells := T.biUnion_cells

private lemma disjoint_shift_cells {dr dc : ℕ} {t₁ t₂ : PlacedTile}
    (h : Disjoint t₁.cells t₂.cells) :
    Disjoint (t₁.shift dr dc).cells (t₂.shift dr dc).cells := by
  rw [PlacedTile.cells_shift, PlacedTile.cells_shift]
  refine Finset.disjoint_left.mpr ?_
  intro p hp₁ hp₂
  rcases Finset.mem_image.mp hp₁ with ⟨q₁, hq₁, rfl⟩
  rcases Finset.mem_image.mp hp₂ with ⟨q₂, hq₂, hqeq⟩
  have hq : q₁ = q₂ := by
    ext
    · exact Nat.add_right_cancel (congrArg Prod.fst hqeq).symm
    · exact Nat.add_right_cancel (congrArg Prod.snd hqeq).symm
  exact Finset.disjoint_left.mp h hq₁ (hq ▸ hq₂)

/-- Horizontal composition of two tilings of the same height `h`. -/
def Tiling.compHoriz {F : Set (ℕ+ × ℕ+)} {h w₁ w₂ : ℕ+}
    (T₁ : Tiling F h w₁) (T₂ : Tiling F h w₂) : Tiling F h (w₁ + w₂) where
  tiles := T₁.tiles ∪ T₂.tiles.image (PlacedTile.shift 0 (w₁ : ℕ))
  size_mem := by
    intro t ht
    rcases Finset.mem_union.mp ht with ht₁ | ht₂
    · exact T₁.size_mem t ht₁
    · rcases Finset.mem_image.mp ht₂ with ⟨s, hs, rfl⟩
      exact T₂.size_mem s hs
  pairwiseDisjoint := by
    intro t₁ ht₁ t₂ ht₂ hne
    simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
      Finset.mem_coe] at ht₁ ht₂
    have hdisj_lr : ∀ a ∈ T₁.tiles, ∀ b ∈ T₂.tiles,
        Disjoint a.cells (b.shift 0 (w₁ : ℕ)).cells := by
      intro a ha b hb
      refine Finset.disjoint_left.mpr fun p hpa hpb ↦ ?_
      have hpa' := mem_rectCells.mp (T₁.cells_subset ha hpa)
      rw [PlacedTile.mem_cells] at hpb
      simp only [PlacedTile.shift_colStart] at hpb
      omega
    rcases ht₁ with h₁ | ⟨s₁, hs₁, rfl⟩
    · rcases ht₂ with h₂ | ⟨s₂, hs₂, rfl⟩
      · exact T₁.pairwiseDisjoint h₁ h₂ hne
      · exact hdisj_lr t₁ h₁ s₂ hs₂
    · rcases ht₂ with h₂ | ⟨s₂, hs₂, rfl⟩
      · exact (hdisj_lr t₂ h₂ s₁ hs₁).symm
      · have hsne : s₁ ≠ s₂ := fun heq ↦ hne (heq ▸ rfl)
        exact disjoint_shift_cells (T₂.pairwiseDisjoint hs₁ hs₂ hsne)
  biUnion_cells := by
    have hshift :
        (T₂.tiles.image (PlacedTile.shift 0 (w₁ : ℕ))).biUnion PlacedTile.cells =
          (T₂.tiles.biUnion PlacedTile.cells).image
            (fun p : ℕ × ℕ ↦ (p.1 + 0, p.2 + (w₁ : ℕ))) := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, hp⟩
        rw [PlacedTile.cells_shift] at hp
        rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
        exact ⟨q, ⟨s, hs, hq⟩, rfl⟩
      · rintro ⟨q, ⟨s, hs, hq⟩, rfl⟩
        refine ⟨s.shift 0 (w₁ : ℕ), ⟨s, hs, rfl⟩, ?_⟩
        rw [PlacedTile.cells_shift]
        exact Finset.mem_image.mpr ⟨q, hq, rfl⟩
    rw [Finset.union_biUnion, T₁.biUnion_cells, hshift, T₂.biUnion_cells, image_rectCells_shift]
    ext ⟨r, c⟩
    simp only [Finset.mem_union, mem_rectCells, PlacedTile.mem_cells, PNat.add_coe]
    omega

/-- Vertical composition of two tilings of the same width `w`. -/
def Tiling.compVert {F : Set (ℕ+ × ℕ+)} {h₁ h₂ w : ℕ+}
    (T₁ : Tiling F h₁ w) (T₂ : Tiling F h₂ w) : Tiling F (h₁ + h₂) w where
  tiles := T₁.tiles ∪ T₂.tiles.image (PlacedTile.shift (h₁ : ℕ) 0)
  size_mem := by
    intro t ht
    rcases Finset.mem_union.mp ht with ht₁ | ht₂
    · exact T₁.size_mem t ht₁
    · rcases Finset.mem_image.mp ht₂ with ⟨s, hs, rfl⟩
      exact T₂.size_mem s hs
  pairwiseDisjoint := by
    intro t₁ ht₁ t₂ ht₂ hne
    simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
      Finset.mem_coe] at ht₁ ht₂
    have hdisj_tb : ∀ a ∈ T₁.tiles, ∀ b ∈ T₂.tiles,
        Disjoint a.cells (b.shift (h₁ : ℕ) 0).cells := by
      intro a ha b hb
      refine Finset.disjoint_left.mpr fun p hpa hpb ↦ ?_
      have hpa' := mem_rectCells.mp (T₁.cells_subset ha hpa)
      rw [PlacedTile.mem_cells] at hpb
      simp only [PlacedTile.shift_rowStart] at hpb
      omega
    rcases ht₁ with h₁ | ⟨s₁, hs₁, rfl⟩
    · rcases ht₂ with h₂ | ⟨s₂, hs₂, rfl⟩
      · exact T₁.pairwiseDisjoint h₁ h₂ hne
      · exact hdisj_tb t₁ h₁ s₂ hs₂
    · rcases ht₂ with h₂ | ⟨s₂, hs₂, rfl⟩
      · exact (hdisj_tb t₂ h₂ s₁ hs₁).symm
      · have hsne : s₁ ≠ s₂ := fun heq ↦ hne (heq ▸ rfl)
        exact disjoint_shift_cells (T₂.pairwiseDisjoint hs₁ hs₂ hsne)
  biUnion_cells := by
    have hshift :
        (T₂.tiles.image (PlacedTile.shift (h₁ : ℕ) 0)).biUnion PlacedTile.cells =
          (T₂.tiles.biUnion PlacedTile.cells).image
            (fun p : ℕ × ℕ ↦ (p.1 + (h₁ : ℕ), p.2 + 0)) := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, hp⟩
        rw [PlacedTile.cells_shift] at hp
        rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
        exact ⟨q, ⟨s, hs, hq⟩, rfl⟩
      · rintro ⟨q, ⟨s, hs, hq⟩, rfl⟩
        refine ⟨s.shift (h₁ : ℕ) 0, ⟨s, hs, rfl⟩, ?_⟩
        rw [PlacedTile.cells_shift]
        exact Finset.mem_image.mpr ⟨q, hq, rfl⟩
    rw [Finset.union_biUnion, T₁.biUnion_cells, hshift, T₂.biUnion_cells, image_rectCells_shift]
    ext ⟨r, c⟩
    simp only [Finset.mem_union, mem_rectCells, PlacedTile.mem_cells, PNat.add_coe]
    omega

/-- Swap rows and columns of a placed tile. -/
def PlacedTile.transpose (t : PlacedTile) : PlacedTile where
  rowStart := t.colStart
  colStart := t.rowStart
  height := t.width
  width := t.height

@[simp]
theorem PlacedTile.transpose_transpose (t : PlacedTile) : t.transpose.transpose = t := by rfl

/-- Transposing a placed tile swaps coordinates of its cells. -/
theorem PlacedTile.cells_transpose (t : PlacedTile) :
    t.transpose.cells = t.cells.image Prod.swap := by
  ext ⟨r, c⟩
  simp only [PlacedTile.mem_cells, PlacedTile.transpose, Finset.mem_image]
  constructor
  · rintro ⟨hr₁, hr₂, hc₁, hc₂⟩
    exact ⟨(c, r), ⟨hc₁, hc₂, hr₁, hr₂⟩, rfl⟩
  · rintro ⟨⟨r', c'⟩, ⟨hc₁, hc₂, hr₁, hr₂⟩, hswap⟩
    rcases Prod.mk.inj hswap with ⟨rfl, rfl⟩
    exact ⟨hr₁, hr₂, hc₁, hc₂⟩

/-- Transpose a tiling of `(h, w)` over `F` into a tiling of `(w, h)` over `Prod.swap '' F`. -/
def Tiling.transpose {F : Set (ℕ+ × ℕ+)} {h w : ℕ+} (T : Tiling F h w) :
    Tiling (Prod.swap '' F) w h where
  tiles := T.tiles.image PlacedTile.transpose
  size_mem := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
    exact ⟨(s.height, s.width), T.size_mem s hs, rfl⟩
  pairwiseDisjoint := by
    intro t₁ ht₁ t₂ ht₂ hne
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ht₁ ht₂
    rcases ht₁ with ⟨s₁, hs₁, rfl⟩
    rcases ht₂ with ⟨s₂, hs₂, rfl⟩
    have hsne : s₁ ≠ s₂ := fun heq ↦ hne (heq ▸ rfl)
    change Disjoint s₁.transpose.cells s₂.transpose.cells
    rw [PlacedTile.cells_transpose, PlacedTile.cells_transpose]
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    rcases Finset.mem_image.mp hp₁ with ⟨q₁, hq₁, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨q₂, hq₂, hqeq⟩
    have hq : q₁ = q₂ := Prod.swap_injective hqeq.symm
    exact Finset.disjoint_left.mp (T.pairwiseDisjoint hs₁ hs₂ hsne) hq₁ (hq ▸ hq₂)
  biUnion_cells := by
    have htr :
        (T.tiles.image PlacedTile.transpose).biUnion PlacedTile.cells =
          (T.tiles.biUnion PlacedTile.cells).image Prod.swap := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, hp⟩
        rw [PlacedTile.cells_transpose] at hp
        rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
        exact ⟨q, ⟨s, hs, hq⟩, rfl⟩
      · rintro ⟨q, ⟨s, hs, hq⟩, rfl⟩
        refine ⟨s.transpose, ⟨s, hs, rfl⟩, ?_⟩
        rw [PlacedTile.cells_transpose]
        exact Finset.mem_image.mpr ⟨q, hq, rfl⟩
    rw [htr, T.biUnion_cells]
    ext ⟨r, c⟩
    simp only [Finset.mem_image, mem_rectCells]
    constructor
    · rintro ⟨⟨r', c'⟩, ⟨hr, hc⟩, hswap⟩
      rcases Prod.mk.inj hswap with ⟨rfl, rfl⟩
      exact ⟨hc, hr⟩
    · rintro ⟨hr, hc⟩
      exact ⟨(c, r), ⟨hc, hr⟩, rfl⟩

/-- The sum of a function over `rectCells h w` splits as a double sum over rows and columns. -/
theorem sum_rectCells {M : Type*} [AddCommMonoid M] (h w : ℕ+) (f : ℕ → ℕ → M) :
    ∑ p ∈ rectCells h w, f p.1 p.2 =
      ∑ r ∈ Finset.Ico 0 (h : ℕ), ∑ c ∈ Finset.Ico 0 (w : ℕ), f r c := by
  rw [rectCells, Finset.sum_product]

/-- The sum of a function over a placed tile's cells splits as a double sum over its row and
column intervals. -/
theorem PlacedTile.sum_cells {M : Type*} [AddCommMonoid M] (t : PlacedTile) (f : ℕ → ℕ → M) :
    ∑ p ∈ t.cells, f p.1 p.2 =
      ∑ r ∈ Finset.Ico t.rowStart (t.rowStart + t.height),
        ∑ c ∈ Finset.Ico t.colStart (t.colStart + t.width), f r c := by
  rw [PlacedTile.cells, Finset.sum_product]

/-- Fixing row `0`, the tiles meeting row `0` partition the width `w` of a tiled rectangle
(`main.tex:651-652`). -/
theorem Tiling.width_eq_sum_row_zero {F : Set (ℕ+ × ℕ+)} {h w : ℕ+} (T : Tiling F h w) :
    (w : ℕ) = ∑ t ∈ T.tiles, if t.rowStart = 0 then (t.width : ℕ) else 0 := by
  have hrow_rect :
      ((rectCells h w).filter (fun p : ℕ × ℕ ↦ p.1 = 0)).card = (w : ℕ) := by
    have hEq :
        (rectCells h w).filter (fun p : ℕ × ℕ ↦ p.1 = 0) =
          (Finset.Ico 0 (w : ℕ)).image (fun c ↦ (0, c)) := by
      ext ⟨r, c⟩
      simp only [Finset.mem_filter, mem_rectCells, Finset.mem_image, Finset.mem_Ico,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨_, hc⟩, rfl⟩
        exact ⟨c, ⟨Nat.zero_le c, hc⟩, rfl, rfl⟩
      · rintro ⟨c', ⟨_, hc⟩, rfl, rfl⟩
        exact ⟨⟨h.pos, hc⟩, rfl⟩
    rw [hEq, Finset.card_image_of_injective _ (fun _ _ heq ↦ (Prod.mk.inj heq).2), Nat.card_Ico,
      Nat.sub_zero]
  have hrow_tile : ∀ t : PlacedTile,
      (t.cells.filter (fun p : ℕ × ℕ ↦ p.1 = 0)).card =
        if t.rowStart = 0 then (t.width : ℕ) else 0 := by
    intro t
    split_ifs with h0
    · have hEq :
          t.cells.filter (fun p : ℕ × ℕ ↦ p.1 = 0) =
            (Finset.Ico t.colStart (t.colStart + t.width)).image (fun c ↦ (0, c)) := by
        ext ⟨r, c⟩
        simp only [Finset.mem_filter, PlacedTile.mem_cells, Finset.mem_image, Finset.mem_Ico,
          Prod.mk.injEq, h0, zero_add]
        constructor
        · rintro ⟨⟨_, _, hc₁, hc₂⟩, rfl⟩
          exact ⟨c, ⟨hc₁, hc₂⟩, rfl, rfl⟩
        · rintro ⟨c', ⟨hc₁, hc₂⟩, rfl, rfl⟩
          exact ⟨⟨le_rfl, t.height.pos, hc₁, hc₂⟩, rfl⟩
      rw [hEq, Finset.card_image_of_injective _ (fun _ _ heq ↦ (Prod.mk.inj heq).2),
        Nat.card_Ico, Nat.add_sub_cancel_left]
    · have hEq : t.cells.filter (fun p : ℕ × ℕ ↦ p.1 = 0) = ∅ := by
        ext ⟨r, c⟩
        simp only [Finset.mem_filter, PlacedTile.mem_cells, Finset.notMem_empty, iff_false,
          not_and]
        intro hmem hr0
        exact h0 (Nat.eq_zero_of_le_zero (hr0 ▸ hmem.1))
      rw [hEq, Finset.card_empty]
  have hfilter :
      (rectCells h w).filter (fun p : ℕ × ℕ ↦ p.1 = 0) =
        T.tiles.biUnion (fun t ↦ t.cells.filter (fun p : ℕ × ℕ ↦ p.1 = 0)) := by
    rw [← T.biUnion_cells]
    ext p
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨t, ht, hp⟩, hp0⟩
      exact ⟨t, ht, hp, hp0⟩
    · rintro ⟨t, ht, hp, hp0⟩
      exact ⟨⟨t, ht, hp⟩, hp0⟩
  have hdisj :
      (T.tiles : Set PlacedTile).PairwiseDisjoint
        (fun t ↦ t.cells.filter (fun p : ℕ × ℕ ↦ p.1 = 0)) := by
    intro t₁ ht₁ t₂ ht₂ hne
    exact (T.pairwiseDisjoint ht₁ ht₂ hne).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [← hrow_rect, hfilter, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun t _ ↦ hrow_tile t

/-- Fixing column `0`, the tiles meeting column `0` partition the height `h` of a tiled
rectangle. -/
theorem Tiling.height_eq_sum_col_zero {F : Set (ℕ+ × ℕ+)} {h w : ℕ+} (T : Tiling F h w) :
    (h : ℕ) = ∑ t ∈ T.tiles, if t.colStart = 0 then (t.height : ℕ) else 0 := by
  have htr := T.transpose.width_eq_sum_row_zero
  rw [htr]
  change ∑ t ∈ T.tiles.image PlacedTile.transpose,
      (if t.rowStart = 0 then (t.width : ℕ) else 0) = _
  rw [Finset.sum_image]
  · exact Finset.sum_congr rfl fun t _ ↦ rfl
  · intro t₁ _ t₂ _ heq
    have := congrArg PlacedTile.transpose heq
    simpa using this

/-- The sum of any additive function over `rectCells h w` equals the sum over all placed tiles
in a tiling `T`. -/
theorem Tiling.sum_cells_eq {M : Type*} [AddCommMonoid M] {F : Set (ℕ+ × ℕ+)} {h w : ℕ+}
    (T : Tiling F h w) (f : ℕ × ℕ → M) :
    ∑ p ∈ rectCells h w, f p = ∑ t ∈ T.tiles, ∑ p ∈ t.cells, f p := by
  rw [← T.biUnion_cells, Finset.sum_biUnion T.pairwiseDisjoint]

/-! ### Tiling closure and guillotine closure -/

/-- The tiling closure `F^{++}` of a tile set `F ⊆ ℕ+ × ℕ+` (`main.tex:413-416`). -/
def tilingClosure (F : Set (ℕ+ × ℕ+)) : Set (ℕ+ × ℕ+) :=
  { p | Nonempty (Tiling F p.1 p.2) }

/-- Membership predicate for the guillotine closure `F^{⊖⦶+}` (`main.tex:408-411`). -/
inductive GuillotineMem (F : Set (ℕ+ × ℕ+)) : ℕ+ × ℕ+ → Prop where
  | base {h w : ℕ+} : (h, w) ∈ F → GuillotineMem F (h, w)
  | horiz {h w₁ w₂ : ℕ+} :
      GuillotineMem F (h, w₁) → GuillotineMem F (h, w₂) → GuillotineMem F (h, w₁ + w₂)
  | vert {h₁ h₂ w : ℕ+} :
      GuillotineMem F (h₁, w) → GuillotineMem F (h₂, w) → GuillotineMem F (h₁ + h₂, w)

/-- The guillotine closure `F^{⊖⦶+}` of a tile set `F ⊆ ℕ+ × ℕ+` (`main.tex:408-411`). -/
def guillotineClosure (F : Set (ℕ+ × ℕ+)) : Set (ℕ+ × ℕ+) :=
  { p | GuillotineMem F p }

theorem mem_guillotineClosure_iff {F : Set (ℕ+ × ℕ+)} {p : ℕ+ × ℕ+} :
    p ∈ guillotineClosure F ↔ GuillotineMem F p := Iff.rfl

theorem mem_tilingClosure_iff {F : Set (ℕ+ × ℕ+)} {p : ℕ+ × ℕ+} :
    p ∈ tilingClosure F ↔ Nonempty (Tiling F p.1 p.2) := Iff.rfl

/-- Every generator belongs to its guillotine closure. -/
theorem subset_guillotineClosure (F : Set (ℕ+ × ℕ+)) : F ⊆ guillotineClosure F :=
  fun _ hp ↦ GuillotineMem.base hp

/-- Every generator belongs to its tiling closure. -/
theorem subset_tilingClosure (F : Set (ℕ+ × ℕ+)) : F ⊆ tilingClosure F :=
  fun _ hp ↦ ⟨Tiling.single hp⟩

/-- Horizontal composition closure of `guillotineClosure`. -/
theorem guillotineClosure_horiz {F : Set (ℕ+ × ℕ+)} {h w₁ w₂ : ℕ+}
    (h₁ : (h, w₁) ∈ guillotineClosure F) (h₂ : (h, w₂) ∈ guillotineClosure F) :
    (h, w₁ + w₂) ∈ guillotineClosure F :=
  GuillotineMem.horiz h₁ h₂

/-- Vertical composition closure of `guillotineClosure`. -/
theorem guillotineClosure_vert {F : Set (ℕ+ × ℕ+)} {h₁ h₂ w : ℕ+}
    (hm₁ : (h₁, w) ∈ guillotineClosure F) (hm₂ : (h₂, w) ∈ guillotineClosure F) :
    (h₁ + h₂, w) ∈ guillotineClosure F :=
  GuillotineMem.vert hm₁ hm₂

/-- Horizontal composition closure of `tilingClosure`. -/
theorem tilingClosure_horiz {F : Set (ℕ+ × ℕ+)} {h w₁ w₂ : ℕ+}
    (hm₁ : (h, w₁) ∈ tilingClosure F) (hm₂ : (h, w₂) ∈ tilingClosure F) :
    (h, w₁ + w₂) ∈ tilingClosure F := by
  rcases hm₁ with ⟨T₁⟩
  rcases hm₂ with ⟨T₂⟩
  exact ⟨T₁.compHoriz T₂⟩

/-- Vertical composition closure of `tilingClosure`. -/
theorem tilingClosure_vert {F : Set (ℕ+ × ℕ+)} {h₁ h₂ w : ℕ+}
    (hm₁ : (h₁, w) ∈ tilingClosure F) (hm₂ : (h₂, w) ∈ tilingClosure F) :
    (h₁ + h₂, w) ∈ tilingClosure F := by
  rcases hm₁ with ⟨T₁⟩
  rcases hm₂ with ⟨T₂⟩
  exact ⟨T₁.compVert T₂⟩

/-- Every guillotine-constructible size admits a tiling (`main.tex:418`). -/
theorem guillotineClosure_subset_tilingClosure (F : Set (ℕ+ × ℕ+)) :
    guillotineClosure F ⊆ tilingClosure F := by
  intro p hp
  induction hp with
  | base hmem => exact subset_tilingClosure F hmem
  | horiz _ _ ih₁ ih₂ => exact tilingClosure_horiz ih₁ ih₂
  | vert _ _ ih₁ ih₂ => exact tilingClosure_vert ih₁ ih₂

/-- Monotonicity of `guillotineClosure`. -/
@[gcongr]
theorem guillotineClosure_mono {F₁ F₂ : Set (ℕ+ × ℕ+)} (hsub : F₁ ⊆ F₂) :
    guillotineClosure F₁ ⊆ guillotineClosure F₂ := by
  intro p hp
  induction hp with
  | base hmem => exact GuillotineMem.base (hsub hmem)
  | horiz _ _ ih₁ ih₂ => exact GuillotineMem.horiz ih₁ ih₂
  | vert _ _ ih₁ ih₂ => exact GuillotineMem.vert ih₁ ih₂

/-- Monotonicity of `tilingClosure`. -/
@[gcongr]
theorem tilingClosure_mono {F₁ F₂ : Set (ℕ+ × ℕ+)} (hsub : F₁ ⊆ F₂) :
    tilingClosure F₁ ⊆ tilingClosure F₂ := by
  rintro ⟨h, w⟩ ⟨T⟩
  exact ⟨T.mono hsub⟩

/-- Horizontal positive-integer replication in `guillotineClosure`. -/
theorem guillotineClosure_mul_width {F : Set (ℕ+ × ℕ+)} {h w : ℕ+} (k : ℕ+)
    (hm : (h, w) ∈ guillotineClosure F) : (h, k * w) ∈ guillotineClosure F := by
  induction k using PNat.recOn with
  | one => simpa using hm
  | succ n ih =>
    rw [add_mul, one_mul]
    exact guillotineClosure_horiz ih hm

/-- Vertical positive-integer replication in `guillotineClosure`. -/
theorem guillotineClosure_mul_height {F : Set (ℕ+ × ℕ+)} {h w : ℕ+} (k : ℕ+)
    (hm : (h, w) ∈ guillotineClosure F) : (k * h, w) ∈ guillotineClosure F := by
  induction k using PNat.recOn with
  | one => simpa using hm
  | succ n ih =>
    rw [add_mul, one_mul]
    exact guillotineClosure_vert ih hm

/-- The guillotine closure of the empty tile set is empty. -/
@[simp]
theorem guillotineClosure_empty : guillotineClosure (∅ : Set (ℕ+ × ℕ+)) = ∅ := by
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hp
  induction hp with
  | base hm => exact hm
  | horiz _ _ ih₁ _ => exact ih₁
  | vert _ _ ih₁ _ => exact ih₁

/-- The tiling closure of the empty tile set is empty. -/
@[simp]
theorem tilingClosure_empty : tilingClosure (∅ : Set (ℕ+ × ℕ+)) = ∅ := by
  ext ⟨h, w⟩
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨T⟩
  have h0 : (0, 0) ∈ rectCells h w := mem_rectCells.mpr ⟨h.pos, w.pos⟩
  rw [← T.biUnion_cells] at h0
  rcases Finset.mem_biUnion.mp h0 with ⟨t, ht, _⟩
  exact T.size_mem t ht

/-- Idempotence of the tiling closure: `(F^{++})^{++} = F^{++}`. -/
theorem tilingClosure_idempotent (F : Set (ℕ+ × ℕ+)) :
    tilingClosure (tilingClosure F) = tilingClosure F := by
  classical
  refine Set.Subset.antisymm ?_ (subset_tilingClosure (tilingClosure F))
  rintro ⟨h, w⟩ ⟨M⟩
  have hsub : ∀ m : PlacedTile, m ∈ M.tiles → Nonempty (Tiling F m.height m.width) :=
    fun m hm ↦ M.size_mem m hm
  let sub : ∀ m : PlacedTile, m ∈ M.tiles → Tiling F m.height m.width :=
    fun m hm ↦ Classical.choice (hsub m hm)
  let tiles' : Finset PlacedTile :=
    M.tiles.attach.biUnion fun m ↦
      (sub m.1 m.2).tiles.image (PlacedTile.shift m.1.rowStart m.1.colStart)
  have hcells_block : ∀ m : { x // x ∈ M.tiles },
      ((sub m.1 m.2).tiles.image (PlacedTile.shift m.1.rowStart m.1.colStart)).biUnion
          PlacedTile.cells = m.1.cells := by
    intro m
    have hEq :
        ((sub m.1 m.2).tiles.image (PlacedTile.shift m.1.rowStart m.1.colStart)).biUnion
            PlacedTile.cells =
          ((sub m.1 m.2).tiles.biUnion PlacedTile.cells).image
            (fun p : ℕ × ℕ ↦ (p.1 + m.1.rowStart, p.2 + m.1.colStart)) := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, hp⟩
        rw [PlacedTile.cells_shift] at hp
        rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
        exact ⟨q, ⟨s, hs, hq⟩, rfl⟩
      · rintro ⟨q, ⟨s, hs, hq⟩, rfl⟩
        refine ⟨s.shift m.1.rowStart m.1.colStart, ⟨s, hs, rfl⟩, ?_⟩
        rw [PlacedTile.cells_shift]
        exact Finset.mem_image.mpr ⟨q, hq, rfl⟩
    rw [hEq, (sub m.1 m.2).biUnion_cells, image_rectCells_shift]
  have hsub_cells : ∀ (m : { x // x ∈ M.tiles }) (t : PlacedTile),
      t ∈ (sub m.1 m.2).tiles.image (PlacedTile.shift m.1.rowStart m.1.colStart) →
      t.cells ⊆ m.1.cells := by
    intro m t ht
    rw [← hcells_block m]
    exact Finset.subset_biUnion_of_mem PlacedTile.cells ht
  refine ⟨⟨tiles', ?_, ?_, ?_⟩⟩
  · intro t ht
    rcases Finset.mem_biUnion.mp ht with ⟨m, _, htm⟩
    rcases Finset.mem_image.mp htm with ⟨s, hs, rfl⟩
    exact (sub m.1 m.2).size_mem s hs
  · intro t₁ ht₁ t₂ ht₂ hne
    rw [Finset.mem_coe] at ht₁ ht₂
    rcases Finset.mem_biUnion.mp ht₁ with ⟨m₁, _, htm₁⟩
    rcases Finset.mem_biUnion.mp ht₂ with ⟨m₂, _, htm₂⟩
    by_cases hm : m₁.1 = m₂.1
    · have hm' : m₁ = m₂ := Subtype.ext hm
      subst hm'
      rcases Finset.mem_image.mp htm₁ with ⟨s₁, hs₁, rfl⟩
      rcases Finset.mem_image.mp htm₂ with ⟨s₂, hs₂, rfl⟩
      have hsne : s₁ ≠ s₂ := fun heq ↦ hne (heq ▸ rfl)
      exact disjoint_shift_cells ((sub m₁.1 m₁.2).pairwiseDisjoint hs₁ hs₂ hsne)
    · exact (M.pairwiseDisjoint m₁.2 m₂.2 hm).mono
        (hsub_cells m₁ t₁ htm₁) (hsub_cells m₂ t₂ htm₂)
  · rw [Finset.biUnion_biUnion]
    trans M.tiles.attach.biUnion (fun m ↦ m.1.cells)
    · exact Finset.biUnion_congr rfl fun m _ ↦ hcells_block m
    · rw [← M.biUnion_cells]
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨fun ⟨a, ha, hp⟩ ↦ ⟨a, ha, hp⟩, fun ⟨a, ha, hp⟩ ↦ ⟨a, ha, hp⟩⟩

/-- Symmetry of `tilingClosure` under swapping heights and widths. -/
theorem mem_tilingClosure_swap_iff {F : Set (ℕ+ × ℕ+)} {h w : ℕ+} :
    (w, h) ∈ tilingClosure (Prod.swap '' F) ↔ (h, w) ∈ tilingClosure F := by
  constructor
  · rintro ⟨T⟩
    have hF : Prod.swap '' (Prod.swap '' F) = F := by
      ext ⟨a, b⟩
      simp
    exact ⟨hF ▸ T.transpose⟩
  · rintro ⟨T⟩
    exact ⟨T.transpose⟩

/-- Symmetry of `guillotineClosure` under swapping heights and widths. -/
theorem mem_guillotineClosure_swap_iff {F : Set (ℕ+ × ℕ+)} {h w : ℕ+} :
    (w, h) ∈ guillotineClosure (Prod.swap '' F) ↔ (h, w) ∈ guillotineClosure F := by
  have forward : ∀ (G : Set (ℕ+ × ℕ+)) (p : ℕ+ × ℕ+),
      p ∈ guillotineClosure G → p.swap ∈ guillotineClosure (Prod.swap '' G) := by
    intro G p hp
    induction hp with
    | base hm => exact GuillotineMem.base ⟨_, hm, rfl⟩
    | horiz _ _ ih₁ ih₂ => exact GuillotineMem.vert ih₁ ih₂
    | vert _ _ ih₁ ih₂ => exact GuillotineMem.horiz ih₁ ih₂
  constructor
  · intro hm
    have hF : Prod.swap '' (Prod.swap '' F) = F := by ext ⟨a, b⟩; simp
    simpa [hF] using forward (Prod.swap '' F) (w, h) hm
  · intro hm
    exact forward F (h, w) hm

/-! ### Asymptotic cofiniteness and Klarner systems -/

/-- Definition 1 (`main.tex:421-427`): a set `S ⊆ ℕ+ × ℕ+` is *asymptotically cofinite* if it
contains a northeast quadrant `{ (h, w) | h₀ ≤ h ∧ w₀ ≤ w }`. -/
def IsAsymptoticallyCofinite (S : Set (ℕ+ × ℕ+)) : Prop :=
  ∃ h₀ w₀ : ℕ+, ∀ h w : ℕ+, h₀ ≤ h → w₀ ≤ w → (h, w) ∈ S

/-- Characterization of `IsAsymptoticallyCofinite`. -/
theorem isAsymptoticallyCofinite_iff {S : Set (ℕ+ × ℕ+)} :
    IsAsymptoticallyCofinite S ↔ ∃ h₀ w₀ : ℕ+, ∀ h w : ℕ+, h₀ ≤ h → w₀ ≤ w → (h, w) ∈ S := by rfl

/-- Asymptotic cofiniteness is monotone under set inclusion. -/
theorem IsAsymptoticallyCofinite.mono {S₁ S₂ : Set (ℕ+ × ℕ+)} (hsub : S₁ ⊆ S₂)
    (h : IsAsymptoticallyCofinite S₁) : IsAsymptoticallyCofinite S₂ := by
  rcases h with ⟨h₀, w₀, hS⟩
  exact ⟨h₀, w₀, fun h w hh hw ↦ hsub (hS h w hh hw)⟩

/-- The empty set is not asymptotically cofinite. -/
theorem not_isAsymptoticallyCofinite_empty : ¬ IsAsymptoticallyCofinite (∅ : Set (ℕ+ × ℕ+)) := by
  rintro ⟨h₀, w₀, h⟩
  exact h h₀ w₀ le_rfl le_rfl

/-- Definition 2 (`def:Klarner`, `main.tex:873-888`): a set `S ⊆ ℕ+ × ℕ+` is a *Klarner system*
if it is closed under horizontal and vertical composition. -/
structure IsKlarnerSystem (S : Set (ℕ+ × ℕ+)) : Prop where
  /-- Closure under horizontal composition: `(h, w₁), (h, w₂) ∈ S → (h, w₁ + w₂) ∈ S`. -/
  horiz : ∀ {h w₁ w₂ : ℕ+}, (h, w₁) ∈ S → (h, w₂) ∈ S → (h, w₁ + w₂) ∈ S
  /-- Closure under vertical composition: `(h₁, w), (h₂, w) ∈ S → (h₁ + h₂, w) ∈ S`. -/
  vert : ∀ {h₁ h₂ w : ℕ+}, (h₁, w) ∈ S → (h₂, w) ∈ S → (h₁ + h₂, w) ∈ S

/-- A unary picture language `L` is *C-closed* if `L = L^{⊖⦶+}` (`main.tex:893-894`). -/
def IsCClosed (L : Set (ℕ+ × ℕ+)) : Prop := L = guillotineClosure L

/-- A unary picture language `L` is *T-closed* if `L = L^{++}` (`main.tex:893-894`). -/
def IsTClosed (L : Set (ℕ+ × ℕ+)) : Prop := L = tilingClosure L

/-- The guillotine closure of any tile set is a Klarner system. -/
theorem isKlarnerSystem_guillotineClosure (F : Set (ℕ+ × ℕ+)) :
    IsKlarnerSystem (guillotineClosure F) where
  horiz := guillotineClosure_horiz
  vert := guillotineClosure_vert

/-- The tiling closure of any tile set is a Klarner system. -/
theorem isKlarnerSystem_tilingClosure (F : Set (ℕ+ × ℕ+)) :
    IsKlarnerSystem (tilingClosure F) where
  horiz := tilingClosure_horiz
  vert := tilingClosure_vert

/-- If `S` is a Klarner system containing `F`, then `S` contains `F^{⊖⦶+}`. -/
theorem guillotineClosure_subset_of_isKlarnerSystem {F S : Set (ℕ+ × ℕ+)}
    (hS : IsKlarnerSystem S) (hFS : F ⊆ S) : guillotineClosure F ⊆ S := by
  intro p hp
  induction hp with
  | base hm => exact hFS hm
  | horiz _ _ ih₁ ih₂ => exact hS.horiz ih₁ ih₂
  | vert _ _ ih₁ ih₂ => exact hS.vert ih₁ ih₂

/-- Idempotence of the guillotine closure: `(F^{⊖⦶+})^{⊖⦶+} = F^{⊖⦶+}`. -/
theorem guillotineClosure_idempotent (F : Set (ℕ+ × ℕ+)) :
    guillotineClosure (guillotineClosure F) = guillotineClosure F :=
  Set.Subset.antisymm
    (guillotineClosure_subset_of_isKlarnerSystem
      (isKlarnerSystem_guillotineClosure F) Set.Subset.rfl)
    (subset_guillotineClosure _)

/-- Every guillotine closure is C-closed. -/
theorem isCClosed_guillotineClosure (F : Set (ℕ+ × ℕ+)) :
    IsCClosed (guillotineClosure F) :=
  (guillotineClosure_idempotent F).symm

/-- Every tiling closure is T-closed. -/
theorem isTClosed_tilingClosure (F : Set (ℕ+ × ℕ+)) :
    IsTClosed (tilingClosure F) :=
  (tilingClosure_idempotent F).symm

/-- A set of rectangle sizes is a Klarner system iff it is C-closed (`main.tex:897-898`). -/
theorem isKlarnerSystem_iff_isCClosed {S : Set (ℕ+ × ℕ+)} :
    IsKlarnerSystem S ↔ IsCClosed S := by
  constructor
  · intro hS
    exact Set.Subset.antisymm (subset_guillotineClosure S)
      (guillotineClosure_subset_of_isKlarnerSystem hS Set.Subset.rfl)
  · intro hC
    rw [hC]
    exact isKlarnerSystem_guillotineClosure S

/-- Every T-closed unary language is C-closed (`main.tex:898-899`). -/
theorem IsTClosed.isCClosed {S : Set (ℕ+ × ℕ+)} (hT : IsTClosed S) : IsCClosed S := by
  refine Set.Subset.antisymm (subset_guillotineClosure S) ?_
  calc guillotineClosure S ⊆ tilingClosure S := guillotineClosure_subset_tilingClosure S
    _ = S := hT.symm

/-- Every T-closed unary language is a Klarner system (`main.tex:898-899`). -/
theorem IsTClosed.isKlarnerSystem {S : Set (ℕ+ × ℕ+)} (hT : IsTClosed S) :
    IsKlarnerSystem S :=
  isKlarnerSystem_iff_isCClosed.mpr hT.isCClosed

/-- The set `Π(S)` of prime elements of a Klarner system `S`: elements `x ∈ S` such that
`S \ {x}` is still a Klarner system (`main.tex:902-909`). -/
def klarnerPrimes (S : Set (ℕ+ × ℕ+)) : Set (ℕ+ × ℕ+) :=
  { x ∈ S | IsKlarnerSystem (S \ {x}) }

/-- Every prime element of `S` belongs to `S`. -/
theorem klarnerPrimes_subset (S : Set (ℕ+ × ℕ+)) : klarnerPrimes S ⊆ S :=
  fun _ hx ↦ hx.1

/-- Equivalently, an element `(h, w) ∈ S` of a Klarner system `S` is prime iff it cannot be
decomposed by horizontal or vertical composition of elements of `S` (`main.tex:903-905`). -/
theorem mem_klarnerPrimes_iff {S : Set (ℕ+ × ℕ+)} (hS : IsKlarnerSystem S) {h w : ℕ+} :
    (h, w) ∈ klarnerPrimes S ↔
      (h, w) ∈ S ∧
      (∀ w₁ w₂ : ℕ+, w₁ + w₂ = w → (h, w₁) ∈ S → (h, w₂) ∈ S → False) ∧
      (∀ h₁ h₂ : ℕ+, h₁ + h₂ = h → (h₁, w) ∈ S → (h₂, w) ∈ S → False) := by
  constructor
  · rintro ⟨hmem, hK⟩
    refine ⟨hmem, ?_, ?_⟩
    · intro w₁ w₂ hsum hw₁ hw₂
      have hne₁ : (h, w₁) ≠ (h, w) := by
        intro heq
        have : (w₁ : ℕ) = (w : ℕ) := congrArg (fun p : ℕ+ × ℕ+ ↦ (p.2 : ℕ)) heq
        have hval : (w₁ : ℕ) + (w₂ : ℕ) = (w : ℕ) := by
          simpa [PNat.add_coe] using congrArg (fun n : ℕ+ ↦ (n : ℕ)) hsum
        linarith [w₂.pos]
      have hne₂ : (h, w₂) ≠ (h, w) := by
        intro heq
        have : (w₂ : ℕ) = (w : ℕ) := congrArg (fun p : ℕ+ × ℕ+ ↦ (p.2 : ℕ)) heq
        have hval : (w₁ : ℕ) + (w₂ : ℕ) = (w : ℕ) := by
          simpa [PNat.add_coe] using congrArg (fun n : ℕ+ ↦ (n : ℕ)) hsum
        linarith [w₁.pos]
      have hcomp := hK.horiz ⟨hw₁, hne₁⟩ ⟨hw₂, hne₂⟩
      rw [hsum] at hcomp
      exact hcomp.2 rfl
    · intro h₁ h₂ hsum hh₁ hh₂
      have hne₁ : (h₁, w) ≠ (h, w) := by
        intro heq
        have : (h₁ : ℕ) = (h : ℕ) := congrArg (fun p : ℕ+ × ℕ+ ↦ (p.1 : ℕ)) heq
        have hval : (h₁ : ℕ) + (h₂ : ℕ) = (h : ℕ) := by
          simpa [PNat.add_coe] using congrArg (fun n : ℕ+ ↦ (n : ℕ)) hsum
        linarith [h₂.pos]
      have hne₂ : (h₂, w) ≠ (h, w) := by
        intro heq
        have : (h₂ : ℕ) = (h : ℕ) := congrArg (fun p : ℕ+ × ℕ+ ↦ (p.1 : ℕ)) heq
        have hval : (h₁ : ℕ) + (h₂ : ℕ) = (h : ℕ) := by
          simpa [PNat.add_coe] using congrArg (fun n : ℕ+ ↦ (n : ℕ)) hsum
        linarith [h₁.pos]
      have hcomp := hK.vert ⟨hh₁, hne₁⟩ ⟨hh₂, hne₂⟩
      rw [hsum] at hcomp
      exact hcomp.2 rfl
  · rintro ⟨hmem, hnoH, hnoV⟩
    refine ⟨hmem, ⟨?_, ?_⟩⟩
    · intro a b₁ b₂ hb₁ hb₂
      refine ⟨hS.horiz hb₁.1 hb₂.1, ?_⟩
      intro heq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact hnoH b₁ b₂ rfl hb₁.1 hb₂.1
    · intro a₁ a₂ b ha₁ ha₂
      refine ⟨hS.vert ha₁.1 ha₂.1, ?_⟩
      intro heq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact hnoV a₁ a₂ rfl ha₁.1 ha₂.1

/-! ### Arithmetic sets and gcd on positive integers -/

/-- The greatest common divisor of a set of positive integers, with `pnatSetGcd ∅ = 0`
(`main.tex:429-435`). -/
noncomputable def pnatSetGcd (A : Set ℕ+) : ℕ :=
  Nat.setGcd ((fun n : ℕ+ ↦ (n : ℕ)) '' A)

/-- The set `H` of tile heights occurring in `F` (`main.tex:191,463`). -/
def tileHeights (F : Set (ℕ+ × ℕ+)) : Set ℕ+ :=
  { h | ∃ w : ℕ+, (h, w) ∈ F }

/-- The set `W` of tile widths occurring in `F`. -/
def tileWidths (F : Set (ℕ+ × ℕ+)) : Set ℕ+ :=
  { w | ∃ h : ℕ+, (h, w) ∈ F }

/-- The set `P` of primes dividing the width of at least one tile in `F` (`main.tex:194,465`). -/
def tileWidthPrimes (F : Set (ℕ+ × ℕ+)) : Set ℕ :=
  { p | Nat.Prime p ∧ ∃ h w : ℕ+, (h, w) ∈ F ∧ p ∣ (w : ℕ) }

/-- The set `H_d` of heights of tiles in `F` whose width is not divisible by `d`
(`main.tex:198,469`). -/
def tileHeightsAvoid (F : Set (ℕ+ × ℕ+)) (d : ℕ) : Set ℕ+ :=
  { h | ∃ w : ℕ+, (h, w) ∈ F ∧ ¬ d ∣ (w : ℕ) }

/-- The set `W_h` of widths `w` such that `(h, w) ∈ F^{⊖⦶+}` (`main.tex:476`). -/
def guillotineWidths (F : Set (ℕ+ × ℕ+)) (h : ℕ+) : Set ℕ+ :=
  { w | (h, w) ∈ guillotineClosure F }

/-- `W_h` viewed as an additive subsemigroup of `ℕ+` (`main.tex:478-480`). -/
def guillotineWidthsSubsemigroup (F : Set (ℕ+ × ℕ+)) (h : ℕ+) : AddSubsemigroup ℕ+ where
  carrier := guillotineWidths F h
  add_mem' := fun hw₁ hw₂ ↦ guillotineClosure_horiz hw₁ hw₂

@[simp]
theorem coe_guillotineWidthsSubsemigroup (F : Set (ℕ+ × ℕ+)) (h : ℕ+) :
    (guillotineWidthsSubsemigroup F h : Set ℕ+) = guillotineWidths F h := by rfl

theorem mem_tileHeights {F : Set (ℕ+ × ℕ+)} {h : ℕ+} :
    h ∈ tileHeights F ↔ ∃ w : ℕ+, (h, w) ∈ F := by rfl

theorem mem_tileWidths {F : Set (ℕ+ × ℕ+)} {w : ℕ+} :
    w ∈ tileWidths F ↔ ∃ h : ℕ+, (h, w) ∈ F := by rfl

theorem mem_tileWidthPrimes {F : Set (ℕ+ × ℕ+)} {p : ℕ} :
    p ∈ tileWidthPrimes F ↔ Nat.Prime p ∧ ∃ h w : ℕ+, (h, w) ∈ F ∧ p ∣ (w : ℕ) := by rfl

theorem mem_tileHeightsAvoid {F : Set (ℕ+ × ℕ+)} {d : ℕ} {h : ℕ+} :
    h ∈ tileHeightsAvoid F d ↔ ∃ w : ℕ+, (h, w) ∈ F ∧ ¬ d ∣ (w : ℕ) := by rfl

@[simp]
theorem mem_guillotineWidths {F : Set (ℕ+ × ℕ+)} {h w : ℕ+} :
    w ∈ guillotineWidths F h ↔ (h, w) ∈ guillotineClosure F := by rfl

/-- For any prime `p ∉ P`, no tile width is divisible by `p`, so `H_p = H` (`main.tex:472`). -/
theorem tileHeightsAvoid_eq_tileHeights_of_notMem {F : Set (ℕ+ × ℕ+)} {p : ℕ}
    (hp : Nat.Prime p) (hnot : p ∉ tileWidthPrimes F) :
    tileHeightsAvoid F p = tileHeights F := by
  ext h
  simp only [mem_tileHeightsAvoid, mem_tileHeights]
  constructor
  · rintro ⟨w, hmem, _⟩
    exact ⟨w, hmem⟩
  · rintro ⟨w, hmem⟩
    refine ⟨w, hmem, fun hdvd ↦ hnot ⟨hp, h, w, hmem, hdvd⟩⟩

@[simp]
theorem pnatSetGcd_empty : pnatSetGcd (∅ : Set ℕ+) = 0 := by
  simp [pnatSetGcd, Nat.setGcd_eq_zero_iff]

theorem pnatSetGcd_dvd_of_mem {A : Set ℕ+} {n : ℕ+} (hn : n ∈ A) :
    pnatSetGcd A ∣ (n : ℕ) :=
  Nat.setGcd_dvd_of_mem ⟨n, hn, rfl⟩

theorem dvd_pnatSetGcd_iff {A : Set ℕ+} {d : ℕ} :
    d ∣ pnatSetGcd A ↔ ∀ n ∈ A, d ∣ (n : ℕ) := by
  simp only [pnatSetGcd, Nat.dvd_setGcd_iff, Set.forall_mem_image]

@[gcongr]
theorem pnatSetGcd_mono {A B : Set ℕ+} (h : A ⊆ B) : pnatSetGcd B ∣ pnatSetGcd A :=
  Nat.setGcd_mono (Set.image_mono h)

theorem pnatSetGcd_eq_zero_iff {A : Set ℕ+} : pnatSetGcd A = 0 ↔ A = ∅ := by
  rw [pnatSetGcd, Nat.setGcd_eq_zero_iff]
  constructor
  · intro h
    ext n
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hn
    have h0 : (n : ℕ) = 0 := h ⟨n, hn, rfl⟩
    exact n.ne_zero h0
  · rintro rfl
    simp

theorem pnatSetGcd_pos_of_nonempty {A : Set ℕ+} (hA : A.Nonempty) : 0 < pnatSetGcd A :=
  Nat.pos_of_ne_zero (fun h0 ↦ hA.ne_empty (pnatSetGcd_eq_zero_iff.mp h0))

/-- Taking the additive subsemigroup closure preserves `pnatSetGcd`. -/
@[simp]
theorem pnatSetGcd_closure (A : Set ℕ+) :
    pnatSetGcd (AddSubsemigroup.closure A : Set ℕ+) = pnatSetGcd A := by
  apply Nat.dvd_antisymm
  · exact pnatSetGcd_mono AddSubsemigroup.subset_closure
  · rw [dvd_pnatSetGcd_iff]
    intro n hn
    induction hn using AddSubsemigroup.closure_induction with
    | mem x hx => exact pnatSetGcd_dvd_of_mem hx
    | add x y _ _ ihx ihy =>
      rw [PNat.add_coe]
      exact dvd_add ihx ihy

/-- The gcd of a two-element set `{a, b}` in `ℕ+` is `Nat.gcd a b`. -/
@[simp]
theorem pnatSetGcd_pair (a b : ℕ+) : pnatSetGcd ({a, b} : Set ℕ+) = Nat.gcd a b := by
  rw [pnatSetGcd, Set.image_pair, Nat.setGcd_pair]

/-! ### Lemma 1 (`lem:semigroup-cofinite`): cofinite additive subsemigroups of `ℕ+` -/

/-- A subset of `ℕ+` has finite complement iff it contains every positive integer from some
threshold onward. -/
theorem cofinite_pnat_iff_exists_bound {S : Set ℕ+} :
    Sᶜ.Finite ↔ ∃ n₀ : ℕ+, ∀ n : ℕ+, n₀ ≤ n → n ∈ S := by
  constructor
  · intro hfin
    by_cases hemp : Sᶜ = ∅
    · refine ⟨1, fun n _ ↦ ?_⟩
      by_contra hnot
      have : n ∈ (∅ : Set ℕ+) := hemp ▸ hnot
      exact this
    · have hne : hfin.toFinset.Nonempty := by
        rw [Set.Finite.toFinset_nonempty]
        exact Set.nonempty_iff_ne_empty.mpr hemp
      refine ⟨hfin.toFinset.max' hne + 1, fun n hn ↦ ?_⟩
      by_contra hnot
      have hmem : n ∈ hfin.toFinset := hfin.mem_toFinset.mpr hnot
      have hle : n ≤ hfin.toFinset.max' hne := Finset.le_max' _ n hmem
      have hlt : hfin.toFinset.max' hne < n := PNat.add_one_le_iff.mp hn
      exact not_lt_of_ge hle hlt
  · rintro ⟨n₀, hn₀⟩
    let B : Finset ℕ+ :=
      (Finset.Ico 1 (n₀ : ℕ)).image (fun k : ℕ ↦ if h : 0 < k then (⟨k, h⟩ : ℕ+) else 1)
    have hsub : Sᶜ ⊆ (B : Set ℕ+) := by
      intro n hn
      have hlt : (n : ℕ) < (n₀ : ℕ) := by
        by_contra hge
        push Not at hge
        exact hn (hn₀ n hge)
      simp only [B, Finset.coe_image, Finset.coe_Ico, Set.mem_image, Set.mem_Ico]
      exact ⟨(n : ℕ), ⟨n.pos, hlt⟩, PNat.coe_inj.mp (by simp [n.pos])⟩
    exact (Finset.finite_toSet B).subset hsub

/-- Lemma 1 (`lem:semigroup-cofinite`, `main.tex:440-444`): an additive subsemigroup `S` of `ℕ+`
is cofinite in `ℕ+` if and only if `gcd(S) = 1`. (Stated without requiring `S.Nonempty`, since
both sides are false for `S = ∅`.) -/
theorem addSubsemigroup_cofinite_iff_gcd_eq_one (S : AddSubsemigroup ℕ+) :
    (S : Set ℕ+)ᶜ.Finite ↔ pnatSetGcd (S : Set ℕ+) = 1 := by
  rw [cofinite_pnat_iff_exists_bound]
  constructor
  · rintro ⟨n₀, hn₀⟩
    have h₁ : pnatSetGcd (S : Set ℕ+) ∣ (n₀ : ℕ) := pnatSetGcd_dvd_of_mem (hn₀ n₀ le_rfl)
    have h₂ : pnatSetGcd (S : Set ℕ+) ∣ ((n₀ + 1 : ℕ+) : ℕ) :=
      pnatSetGcd_dvd_of_mem (hn₀ (n₀ + 1) (PNat.lt_add_right n₀ 1).le)
    rw [PNat.add_coe, PNat.one_coe] at h₂
    exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right h₁).mpr h₂)
  · intro hgcd
    let s : Set ℕ := (fun n : ℕ+ ↦ (n : ℕ)) '' (S : Set ℕ+)
    have hadd : ∀ a ∈ s, ∀ b ∈ s, a + b ∈ s := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact ⟨a + b, S.add_mem ha hb, PNat.add_coe a b⟩
    have hev := Filter.eventually_atTop.mp (Nat.eventually_mem_of_setGcd_eq_one hadd hgcd)
    rcases hev with ⟨N, hN⟩
    refine ⟨⟨max N 1, by omega⟩, fun n hn ↦ ?_⟩
    have hnN : N ≤ (n : ℕ) := le_trans (le_max_left N 1) hn
    rcases hN (n : ℕ) hnN with ⟨m, hmS, hmeq⟩
    have hmn : m = n := PNat.coe_inj.mp hmeq
    exact hmn ▸ hmS

/-- Direct consequence of Lemma 1 (`main.tex:449-450`): the additive subsemigroup generated by any
set `A ⊆ ℕ+` is cofinite in `ℕ+` iff `gcd(A) = 1`. -/
theorem closure_cofinite_iff_gcd_eq_one (A : Set ℕ+) :
    (AddSubsemigroup.closure A : Set ℕ+)ᶜ.Finite ↔ pnatSetGcd A = 1 := by
  rw [addSubsemigroup_cofinite_iff_gcd_eq_one, pnatSetGcd_closure]

/-- Remark 2 (`main.tex:1096-1104`): even for an infinite set `A ⊆ ℕ+`, the condition
`gcd(A) = 1` is witnessed by a finite subset of `A`. -/
theorem pnatSetGcd_eq_one_iff_exists_finite_subset (A : Set ℕ+) :
    pnatSetGcd A = 1 ↔ ∃ B : Finset ℕ+, (B : Set ℕ+) ⊆ A ∧ pnatSetGcd (B : Set ℕ+) = 1 := by
  classical
  constructor
  · intro hA
    rcases Nat.exists_mem_span_nat_finset_of_ge ((fun n : ℕ+ ↦ (n : ℕ)) '' A) with
      ⟨t, N, htA, hN⟩
    have ht_pos : ∀ k ∈ t, 0 < k := by
      intro k hk
      rcases htA (Finset.mem_coe.mpr hk) with ⟨a, _, rfl⟩
      exact a.pos
    let B : Finset ℕ+ := t.attach.image fun k ↦ (⟨k.1, ht_pos k.1 k.2⟩ : ℕ+)
    have hBA : (B : Set ℕ+) ⊆ A := by
      intro a ha
      rw [Finset.mem_coe] at ha
      rcases Finset.mem_image.mp ha with ⟨k, _, rfl⟩
      rcases htA (Finset.mem_coe.mpr k.2) with ⟨a', ha', hka'⟩
      have heq : (⟨k.1, ht_pos k.1 k.2⟩ : ℕ+) = a' := PNat.coe_inj.mp hka'.symm
      exact heq ▸ ha'
    have hB_img : (fun n : ℕ+ ↦ (n : ℕ)) '' (B : Set ℕ+) = (t : Set ℕ) := by
      ext k
      constructor
      · rintro ⟨a, ha, rfl⟩
        rw [Finset.mem_coe] at ha
        rcases Finset.mem_image.mp ha with ⟨m, _, rfl⟩
        exact Finset.mem_coe.mpr m.2
      · intro hk
        have hk' : k ∈ t := Finset.mem_coe.mp hk
        let kp : ℕ+ := ⟨k, ht_pos k hk'⟩
        refine ⟨kp, ?_, rfl⟩
        exact Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨⟨k, hk'⟩, Finset.mem_attach t ⟨k, hk'⟩, rfl⟩)
    refine ⟨B, hBA, ?_⟩
    have hN1 : N ∈ Ideal.span (t : Set ℕ) :=
      hN N le_rfl (by rw [← pnatSetGcd, hA]; exact one_dvd _)
    have hN2 : N + 1 ∈ Ideal.span (t : Set ℕ) :=
      hN (N + 1) (Nat.le_succ N) (by rw [← pnatSetGcd, hA]; exact one_dvd _)
    have hspan_sub : Ideal.span (t : Set ℕ) ≤ Ideal.span {Nat.setGcd (t : Set ℕ)} :=
      Ideal.span_le.mpr (Nat.subset_span_setGcd (t : Set ℕ))
    have hdvd1 : Nat.setGcd (t : Set ℕ) ∣ N :=
      Ideal.mem_span_singleton.mp (hspan_sub hN1)
    have hdvd2 : Nat.setGcd (t : Set ℕ) ∣ N + 1 :=
      Ideal.mem_span_singleton.mp (hspan_sub hN2)
    have ht_gcd : Nat.setGcd (t : Set ℕ) = 1 :=
      Nat.dvd_one.mp ((Nat.dvd_add_iff_right hdvd1).mpr hdvd2)
    rw [pnatSetGcd, hB_img, ht_gcd]
  · rintro ⟨B, hBA, hB⟩
    exact Nat.dvd_one.mp (hB ▸ pnatSetGcd_mono hBA)

end Papers.arxiv_2608_24260
