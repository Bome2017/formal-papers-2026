module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Blanco, Robert Dougherty-Bliss,
   Natalya Ter-Saakov, Doron Zeilberger, "In How Many Ways can a Rectangle be Rectangled?",
   arXiv:2606.05439, https://arxiv.org/abs/2606.05439. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BoardTiling.RectTiling
public import Mathlib.Algebra.Ring.Rat
public import Mathlib.Data.Sym.Sym2
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rectangular Grid Tilings, Participating Grid-Edges, and Left-Justified Configurations

Combinatorial foundations for enumerating exact tilings of an `m × n` rectangular checkerboard by
axis-aligned rectangular tiles of arbitrary positive integer dimensions, together with boundary
grid-edge encodings, tile and grid-edge statistics with sharp extremal bounds, and left-justified
row-configuration dynamic programming, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_05439.IsAxisRect`, `Papers.arxiv_2606_05439.instDecidablePredIsAxisRect`,
  `Papers.arxiv_2606_05439.rectTilings`, `Papers.arxiv_2606_05439.gridTilings`,
  `Papers.arxiv_2606_05439.tilingCount`, `Papers.arxiv_2606_05439.tilingSeriesZ`,
  `Papers.arxiv_2606_05439.tilingSeries`: axis-aligned rectangular lattice regions with computable
  decidability, exact rectangular tilings, counts `a(m, n)`, and power series `F_m(x)`.
- `Papers.arxiv_2606_05439.gridTilingsTransposeEquiv`,
  `Papers.arxiv_2606_05439.tilingCount_comm`, `Papers.arxiv_2606_05439.tilingCount_one_left`,
  `Papers.arxiv_2606_05439.tilingCount_one_right`: transpose symmetry `a(m, n) = a(n, m)` and
  closed-form `1 × n` and `m × 1` count `2 ^ (n - 1)`.
- `Papers.arxiv_2606_05439.gridVertices`, `Papers.arxiv_2606_05439.vertGridEdges`,
  `Papers.arxiv_2606_05439.horizGridEdges`, `Papers.arxiv_2606_05439.allGridEdges`,
  `Papers.arxiv_2606_05439.tilingEdges`, `Papers.arxiv_2606_05439.tilingEdges_eq_iff`,
  `Papers.arxiv_2606_05439.numTiles`, `Papers.arxiv_2606_05439.numGridEdges`,
  `Papers.arxiv_2606_05439.singleRectTiling`, `Papers.arxiv_2606_05439.unitSquareTiling`:
  grid vertices and edges, unique determination of tilings by participating grid-edges, and sharp
  extremal bounds `1 ≤ numTiles ≤ m * n` and `2 * m + 2 * n ≤ numGridEdges ≤ 2 * m * n + m + n`.
- `Papers.arxiv_2606_05439.Config`, `Papers.arxiv_2606_05439.configBoard`,
  `Papers.arxiv_2606_05439.configTilingCount`, `Papers.arxiv_2606_05439.children`,
  `Papers.arxiv_2606_05439.configTilingCount_zero`,
  `Papers.arxiv_2606_05439.configTilingCount_eq_sum_children`,
  `Papers.arxiv_2606_05439.tilingCount_eq_configTilingCount`: left-justified row configurations,
  children obtained by removing rectangular tiles containing the rightmost-topmost surviving cell,
  and the dynamic programming recurrence for `F(L)` and `a(m, n) = F([n, ..., n])`.

## Source correspondence

Source file: `recto3.tex` (`arXiv:2606.05439`):
- Abstract (`1 × n` count `2 ^ (n - 1)`, tile range `[1, m * n]`, participating grid-edge range
  `[2 * m + 2 * n, 2 * m * n + m + n]`): `tilingCount_one_left`, `tilingCount_one_right`,
  `one_le_numTiles`, `numTiles_le_mul`, `two_mul_add_le_numGridEdges`, `numGridEdges_le`,
  `singleRectTiling`, `unitSquareTiling`.
- First Step: Crank out a few values (left-justified configurations `[c_1, ..., c_m]`,
  `Children(L)`, base case `F([0, ..., 0]) = 1`, recurrence `F(L) = ∑_{L' ∈ Children(L)} F(L')`,
  and `a(m, n) = F([n, ..., n])`): `Config`, `configBoard`, `configTilingCount`, `children`,
  `mem_children_iff`, `configTilingCount_zero`, `configTilingCount_eq_sum_children`,
  `tilingCount_eq_configTilingCount`.
- Second Step & Weighted Counting (`F_m(x) := ∑_{n=0}^∞ a(m, n) x^n`, `TILINGS(m, n)`, grid
  vertices, grid-edges, unique determination by participating edges, and tile/edge statistics):
  `gridTilings`, `tilingCount`, `tilingSeriesZ`, `tilingSeries`, `gridVertices`, `allGridEdges`,
  `tilingEdges`, `tilingEdges_eq_iff`, `numTiles`, `numHorizGridEdges`, `numVertGridEdges`,
  `numGridEdges`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_05439

open Combinatorics.Grid Finset

/-! ### Exact Rectangular Tilings and Generating Series -/

section ExactRectTilings

/-- A finite set of integer lattice cells is an axis-aligned rectangle if it equals `t.cellsAt v`
for some positive-dimension `RectTile` anchored at `v : ℤ × ℤ`. -/
def IsAxisRect (s : Finset (ℤ × ℤ)) : Prop := ∃ t : RectTile, ∃ v : ℤ × ℤ, s = t.cellsAt v

/-- Definitional unfolding of `IsAxisRect`. -/
theorem IsAxisRect_def (s : Finset (ℤ × ℤ)) :
    IsAxisRect s = (∃ t : RectTile, ∃ v : ℤ × ℤ, s = t.cellsAt v) := by rfl

@[simp, grind =]
theorem isAxisRect_iff {s : Finset (ℤ × ℤ)} :
    IsAxisRect s ↔ ∃ t : RectTile, ∃ v : ℤ × ℤ, s = t.cellsAt v := by rfl

/-- Every axis-aligned rectangular cell set is nonempty. -/
theorem IsAxisRect.nonempty {s : Finset (ℤ × ℤ)} (hs : IsAxisRect s) : s.Nonempty := by
  rcases hs with ⟨t, v, rfl⟩; exact t.cellsAt_nonempty v

/-- Characterization of `IsAxisRect` in terms of `rectCells` with positive width and height. -/
theorem isAxisRect_iff_eq_rectCells {s : Finset (ℤ × ℤ)} :
    IsAxisRect s ↔ ∃ (v : ℤ × ℤ) (w h : ℕ), 0 < w ∧ 0 < h ∧ s = rectCells v w h := by
  refine ⟨fun ⟨t, v, hv⟩ ↦ ⟨v, t.width, t.height, t.width_pos, t.height_pos,
    hv.trans (t.cellsAt_def v)⟩, fun ⟨v, w, h, hw, hh, hs⟩ ↦ ⟨⟨w, h, hw, hh⟩, v, hs⟩⟩

/-- A translated rectangle `t.cellsAt v` uniquely determines both the tile `t` and anchor `v`. -/
theorem cellsAt_eq_cellsAt_iff {t₁ t₂ : RectTile} {v₁ v₂ : ℤ × ℤ} :
    t₁.cellsAt v₁ = t₂.cellsAt v₂ ↔ t₁ = t₂ ∧ v₁ = v₂ := by
  refine ⟨fun hEq ↦ ?_, fun ⟨ht, hv⟩ ↦ by rw [ht, hv]⟩
  have hw₁ := t₁.width_pos; have hh₁ := t₁.height_pos
  have hw₂ := t₂.width_pos; have hh₂ := t₂.height_pos
  have hm₁ : v₁ ∈ t₂.cellsAt v₂ :=
    hEq ▸ RectTile.mem_cellsAt.mpr ⟨le_rfl, by omega, le_rfl, by omega⟩
  have hm₂ : v₂ ∈ t₁.cellsAt v₁ :=
    hEq.symm ▸ RectTile.mem_cellsAt.mpr ⟨le_rfl, by omega, le_rfl, by omega⟩
  have ht₁ : (v₁.1 + t₁.width - 1, v₁.2 + t₁.height - 1) ∈ t₂.cellsAt v₂ :=
    hEq ▸ RectTile.mem_cellsAt.mpr ⟨by omega, by omega, by omega, by omega⟩
  have ht₂ : (v₂.1 + t₂.width - 1, v₂.2 + t₂.height - 1) ∈ t₁.cellsAt v₁ :=
    hEq.symm ▸ RectTile.mem_cellsAt.mpr ⟨by omega, by omega, by omega, by omega⟩
  rw [RectTile.mem_cellsAt] at hm₁ hm₂ ht₁ ht₂
  exact ⟨RectTile.ext (by omega) (by omega), Prod.ext (by omega) (by omega)⟩

private lemma isAxisRect_iff_boundingBox (s : Finset (ℤ × ℤ)) :
    IsAxisRect s ↔ ∃ hs : s.Nonempty,
      let minX := (s.image Prod.fst).min' (hs.image Prod.fst)
      let maxX := (s.image Prod.fst).max' (hs.image Prod.fst)
      let minY := (s.image Prod.snd).min' (hs.image Prod.snd)
      let maxY := (s.image Prod.snd).max' (hs.image Prod.snd)
      s = rectCells (minX, minY) (maxX + 1 - minX).toNat (maxY + 1 - minY).toNat := by
  constructor
  · rintro ⟨t, v, rfl⟩
    have hs := t.cellsAt_nonempty v
    refine ⟨hs, ?_⟩
    have hw := t.width_pos; have hh := t.height_pos
    have hv : v ∈ t.cellsAt v := RectTile.mem_cellsAt.mpr ⟨le_rfl, by omega, le_rfl, by omega⟩
    have htop : (v.1 + t.width - 1, v.2 + t.height - 1) ∈ t.cellsAt v :=
      RectTile.mem_cellsAt.mpr ⟨by omega, by omega, by omega, by omega⟩
    have hx1 : ((t.cellsAt v).image Prod.fst).min' (hs.image Prod.fst) = v.1 :=
      le_antisymm (Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst hv))
        (Finset.le_min' _ _ _ fun _ hx ↦ by
          rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩; exact (RectTile.mem_cellsAt.mp hp).1)
    have hx2 : ((t.cellsAt v).image Prod.fst).max' (hs.image Prod.fst) = v.1 + t.width - 1 :=
      le_antisymm (Finset.max'_le _ _ _ fun _ hx ↦ by
          rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
          have := (RectTile.mem_cellsAt.mp hp).2.1; omega)
        (Finset.le_max' _ _ (Finset.mem_image_of_mem Prod.fst htop))
    have hy1 : ((t.cellsAt v).image Prod.snd).min' (hs.image Prod.snd) = v.2 :=
      le_antisymm (Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.snd hv))
        (Finset.le_min' _ _ _ fun _ hy ↦ by
          rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
          exact (RectTile.mem_cellsAt.mp hp).2.2.1)
    have hy2 : ((t.cellsAt v).image Prod.snd).max' (hs.image Prod.snd) = v.2 + t.height - 1 :=
      le_antisymm (Finset.max'_le _ _ _ fun _ hy ↦ by
          rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
          have := (RectTile.mem_cellsAt.mp hp).2.2.2; omega)
        (Finset.le_max' _ _ (Finset.mem_image_of_mem Prod.snd htop))
    dsimp only; rw [hx1, hx2, hy1, hy2]
    have hwn : (v.1 + ↑t.width - 1 + 1 - v.1).toNat = t.width := by omega
    have hhn : (v.2 + ↑t.height - 1 + 1 - v.2).toNat = t.height := by omega
    rw [hwn, hhn, ← RectTile.cellsAt_def]
  · rintro ⟨hs, hEq⟩
    rcases hs with ⟨p, hp⟩
    have hx1 := Finset.min'_le (s.image Prod.fst) p.1 (Finset.mem_image_of_mem Prod.fst hp)
    have hx2 := Finset.le_max' (s.image Prod.fst) p.1 (Finset.mem_image_of_mem Prod.fst hp)
    have hy1 := Finset.min'_le (s.image Prod.snd) p.2 (Finset.mem_image_of_mem Prod.snd hp)
    have hy2 := Finset.le_max' (s.image Prod.snd) p.2 (Finset.mem_image_of_mem Prod.snd hp)
    exact isAxisRect_iff_eq_rectCells.mpr ⟨_, _, _, by omega, by omega, hEq⟩

/-- Computable decidability of `IsAxisRect` via bounding-box comparison on nonempty cell sets. -/
instance instDecidablePredIsAxisRect : DecidablePred IsAxisRect := fun s ↦
  if hs : s.Nonempty then
    let minX := (s.image Prod.fst).min' (hs.image Prod.fst)
    let maxX := (s.image Prod.fst).max' (hs.image Prod.fst)
    let minY := (s.image Prod.snd).min' (hs.image Prod.snd)
    let maxY := (s.image Prod.snd).max' (hs.image Prod.snd)
    decidable_of_iff
      (s = rectCells (minX, minY) (maxX + 1 - minX).toNat (maxY + 1 - minY).toNat)
      (by exact ⟨fun hEq ↦ (isAxisRect_iff_boundingBox s).mpr ⟨hs, hEq⟩,
          fun hRect ↦ ((isAxisRect_iff_boundingBox s).mp hRect).2⟩)
  else isFalse (by exact fun hRect ↦ hs hRect.nonempty)

/-- A `Finpartition` of `B` is an exact rectangle tiling by `Set.univ` iff every part is an
axis-aligned rectangle. -/
theorem isRectTiling_univ_iff {B : Finset (ℤ × ℤ)} {P : Finpartition B} :
    P.IsRectTiling Set.univ ↔ ∀ part ∈ P.parts, IsAxisRect part := by
  simp only [Finpartition.isRectTiling_iff, Set.mem_univ, true_and, isAxisRect_iff]

/-- Computable decidability of `P.IsRectTiling Set.univ` for finite partitions of lattice boards. -/
instance instDecidableIsRectTilingUniv {B : Finset (ℤ × ℤ)} (P : Finpartition B) :
    Decidable (P.IsRectTiling Set.univ) :=
  decidable_of_iff (∀ part ∈ P.parts, IsAxisRect part) isRectTiling_univ_iff.symm

/-- The finite set of all exact tilings of `B` by axis-aligned rectangles. -/
def rectTilings (B : Finset (ℤ × ℤ)) : Finset (Finpartition B) :=
  Finset.univ.filter fun P ↦ P.IsRectTiling Set.univ

/-- Definitional unfolding of `rectTilings`. -/
theorem rectTilings_def (B : Finset (ℤ × ℤ)) :
    rectTilings B = Finset.univ.filter fun P ↦ P.IsRectTiling Set.univ := by rfl

@[simp, grind =]
theorem mem_rectTilings_iff {B : Finset (ℤ × ℤ)} {P : Finpartition B} :
    P ∈ rectTilings B ↔ P.IsRectTiling Set.univ := by
  simp only [rectTilings_def, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma card_rectTilings_of_eq_empty {B : Finset (ℤ × ℤ)} (hB : B = ∅) :
    #(rectTilings B) = 1 := by
  subst hB
  have hEq : rectTilings (⊥ : Finset (ℤ × ℤ)) = {Finpartition.empty (Finset (ℤ × ℤ))} := by
    ext P; simp only [mem_rectTilings_iff, Finset.mem_singleton]
    exact ⟨fun _ ↦ Subsingleton.elim P _, fun hP ↦ hP ▸ Finpartition.isRectTiling_empty Set.univ⟩
  exact hEq ▸ Finset.card_singleton _

private def validTilesContaining (B : Finset (ℤ × ℤ)) (p₀ : ℤ × ℤ) : Finset (Finset (ℤ × ℤ)) :=
  B.powerset.filter fun A ↦ IsAxisRect A ∧ p₀ ∈ A

private lemma card_rectTilings_eq_sum_validTilesContaining {B : Finset (ℤ × ℤ)} {p₀ : ℤ × ℤ}
    (hp₀ : p₀ ∈ B) :
    #(rectTilings B) = ∑ A ∈ validTilesContaining B p₀, #(rectTilings (B \ A)) := by
  have hmaps : ∀ P ∈ rectTilings B, P.part p₀ ∈ validTilesContaining B p₀ := fun P hP ↦ by
    rw [validTilesContaining, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨P.part_subset p₀,
      (isRectTiling_univ_iff.mp (mem_rectTilings_iff.mp hP)) _ (P.part_mem.mpr hp₀),
      P.mem_part hp₀⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [validTilesContaining, Finset.mem_filter, Finset.mem_powerset] at hA
  rcases hA with ⟨hAB, hRect, hp₀A⟩
  have hAne : A ≠ ⊥ := hRect.nonempty.ne_empty
  symm
  refine Finset.card_bij
    (fun Q _ ↦ Q.extend hAne disjoint_sdiff_self_left (Finset.sdiff_union_of_subset hAB))
    (fun Q hQ ↦ ?_) (fun Q₁ _ Q₂ _ hEq ↦ ?_) (fun P hP ↦ ?_)
  · rw [Finset.mem_filter, mem_rectTilings_iff, isRectTiling_univ_iff]
    have hQ' := isRectTiling_univ_iff.mp (mem_rectTilings_iff.mp hQ)
    refine ⟨fun C hC ↦ ?_, (Q.extend hAne disjoint_sdiff_self_left
      (Finset.sdiff_union_of_subset hAB)).part_eq_of_mem (Finset.mem_insert_self _ _) hp₀A⟩
    rw [Finpartition.extend_parts, Finset.mem_insert] at hC
    exact hC.elim (fun h ↦ h ▸ hRect) (hQ' C)
  · have hnot₁ : A ∉ Q₁.parts := fun hm ↦ (Finset.mem_sdiff.mp (Q₁.subset hm hp₀A)).2 hp₀A
    have hnot₂ : A ∉ Q₂.parts := fun hm ↦ (Finset.mem_sdiff.mp (Q₂.subset hm hp₀A)).2 hp₀A
    have herase := congrArg (fun s ↦ s.erase A) (congrArg Finpartition.parts hEq)
    simp only [Finpartition.extend_parts] at herase
    rw [Finset.erase_insert hnot₁, Finset.erase_insert hnot₂] at herase
    ext C; rw [herase]
  · rw [Finset.mem_filter, mem_rectTilings_iff, isRectTiling_univ_iff] at hP
    rcases hP with ⟨hPrect, hPpart⟩
    have hAmem : A ∈ P.parts := hPpart ▸ P.part_mem.mpr hp₀
    have hsup : (P.parts.erase A).sup id = B \ A := by
      rw [Finset.sup_eq_biUnion]; ext x
      simp only [Finset.mem_biUnion, Finset.mem_erase, id_eq, Finset.mem_sdiff]
      exact ⟨fun ⟨C, ⟨hCA, hCP⟩, hxC⟩ ↦
          ⟨P.subset hCP hxC, fun hxA ↦ hCA (P.eq_of_mem_parts hCP hAmem hxC hxA)⟩,
        fun ⟨hxB, hxA⟩ ↦ let ⟨C, hCP, hxC⟩ := P.exists_mem hxB
          ⟨C, ⟨fun hEq ↦ hxA (hEq ▸ hxC), hCP⟩, hxC⟩⟩
    refine ⟨P.ofSubset (Finset.erase_subset A P.parts) hsup, ?_, ?_⟩
    · rw [mem_rectTilings_iff, isRectTiling_univ_iff]
      exact fun C hC ↦ hPrect C (Finset.erase_subset A P.parts hC)
    · ext C
      simp only [Finpartition.extend_parts, Finpartition.ofSubset_parts, Finset.insert_erase hAmem]

/-- The finite set of all exact tilings of `rectBoard m n` by axis-aligned rectangular tiles. -/
def gridTilings (m n : ℕ) : Finset (Finpartition (rectBoard m n)) := rectTilings (rectBoard m n)

/-- Definitional unfolding of `gridTilings`. -/
theorem gridTilings_def (m n : ℕ) : gridTilings m n = rectTilings (rectBoard m n) := by rfl

@[simp, grind =]
theorem mem_gridTilings_iff {m n : ℕ} {P : Finpartition (rectBoard m n)} :
    P ∈ gridTilings m n ↔ P.IsRectTiling Set.univ := by exact mem_rectTilings_iff

/-- The number `a(m, n)` of exact tilings of an `m × n` rectangular grid by rectangular tiles. -/
def tilingCount (m n : ℕ) : ℕ := #(gridTilings m n)

/-- Definitional unfolding of `tilingCount`. -/
theorem tilingCount_def (m n : ℕ) : tilingCount m n = #(gridTilings m n) := by rfl

@[simp]
theorem card_gridTilings (m n : ℕ) : #(gridTilings m n) = tilingCount m n :=
  (tilingCount_def m n).symm

/-- Integer formal power series generating function `∑_{n=0}^∞ a(m, n) X^n` for fixed height `m`. -/
def tilingSeriesZ (m : ℕ) : PowerSeries ℤ := PowerSeries.mk fun n ↦ (tilingCount m n : ℤ)

/-- Definitional unfolding of `tilingSeriesZ`. -/
theorem tilingSeriesZ_def (m : ℕ) :
    tilingSeriesZ m = PowerSeries.mk fun n ↦ (tilingCount m n : ℤ) := by rfl

@[simp]
theorem coeff_tilingSeriesZ (m n : ℕ) :
    PowerSeries.coeff n (tilingSeriesZ m) = (tilingCount m n : ℤ) := by
  exact PowerSeries.coeff_mk n _

/-- Rational formal power series generating function `F_m(X) = ∑_{n=0}^∞ a(m, n) X^n` for fixed
height `m`. -/
def tilingSeries (m : ℕ) : PowerSeries ℚ := PowerSeries.mk fun n ↦ (tilingCount m n : ℚ)

/-- Definitional unfolding of `tilingSeries`. -/
theorem tilingSeries_def (m : ℕ) :
    tilingSeries m = PowerSeries.mk fun n ↦ (tilingCount m n : ℚ) := by rfl

@[simp]
theorem coeff_tilingSeries (m n : ℕ) :
    PowerSeries.coeff n (tilingSeries m) = (tilingCount m n : ℚ) := by
  exact PowerSeries.coeff_mk n _

/-- Degenerate `m × 0` grids admit a unique (empty) rectangular tiling: `a(m, 0) = 1`. -/
@[simp]
theorem tilingCount_zero_right (m : ℕ) : tilingCount m 0 = 1 := by
  exact card_rectTilings_of_eq_empty (rectBoard_zero_right m)

/-- Degenerate `0 × n` grids admit a unique (empty) rectangular tiling: `a(0, n) = 1`. -/
@[simp]
theorem tilingCount_zero_left (n : ℕ) : tilingCount 0 n = 1 := by
  exact card_rectTilings_of_eq_empty (rectBoard_zero_left n)

private lemma image_swap_involutive (s : Finset (ℤ × ℤ)) :
    (s.image Prod.swap).image Prod.swap = s := by ext ⟨x, y⟩; simp

private lemma image_swap_rectBoard_eq (m n : ℕ) :
    (rectBoard m n).image Prod.swap = rectBoard n m := by
  ext ⟨x, y⟩
  simp only [Finset.mem_image, mem_rectBoard, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  exact ⟨fun ⟨_, _, ⟨h1, h2, h3, h4⟩, rfl, rfl⟩ ↦ ⟨h3, h4, h1, h2⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨y, x, ⟨h3, h4, h1, h2⟩, rfl, rfl⟩⟩

private lemma image_swap_cellsAt_eq (t : RectTile) (v : ℤ × ℤ) :
    (t.cellsAt v).image Prod.swap = t.swap.cellsAt v.swap := by
  ext ⟨x, y⟩
  simp only [Finset.mem_image, RectTile.mem_cellsAt, RectTile.swap_width, RectTile.swap_height,
    Prod.fst_swap, Prod.snd_swap, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  exact ⟨fun ⟨_, _, ⟨h1, h2, h3, h4⟩, rfl, rfl⟩ ↦ ⟨h3, h4, h1, h2⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨y, x, ⟨h3, h4, h1, h2⟩, rfl, rfl⟩⟩

private def swapFinpartition (m n : ℕ) (P : Finpartition (rectBoard m n)) :
    Finpartition (rectBoard n m) where
  parts := P.parts.image (Finset.image Prod.swap)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]; intro A hA C hC hAC
    rcases Finset.mem_image.mp hA with ⟨A₀, hA₀, rfl⟩
    rcases Finset.mem_image.mp hC with ⟨C₀, hC₀, rfl⟩
    change Disjoint (A₀.image Prod.swap) (C₀.image Prod.swap)
    rw [Finset.disjoint_left]; intro p hp₁ hp₂
    rcases Finset.mem_image.mp hp₁ with ⟨q₁, hq₁, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨q₂, hq₂, hEq⟩
    have hq : q₁ = q₂ := Prod.swap_injective hEq.symm
    exact hAC (congrArg (Finset.image Prod.swap) (P.eq_of_mem_parts hA₀ hC₀ hq₁ (hq ▸ hq₂)))
  sup_parts := by
    rw [Finset.sup_eq_biUnion, ← image_swap_rectBoard_eq m n]; ext p
    simp only [Finset.mem_biUnion, id_eq]; constructor
    · rintro ⟨B', hB', hpB'⟩
      rcases Finset.mem_image.mp hB' with ⟨A, hA, rfl⟩
      rcases Finset.mem_image.mp hpB' with ⟨q, hq, rfl⟩
      exact Finset.mem_image.mpr ⟨q, P.subset hA hq, rfl⟩
    · intro hp
      rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      rcases P.exists_mem hq with ⟨A, hA, hqA⟩
      exact ⟨A.image Prod.swap, Finset.mem_image.mpr ⟨A, hA, rfl⟩,
        Finset.mem_image.mpr ⟨q, hqA, rfl⟩⟩
  bot_notMem := fun hbot ↦ by
    rcases Finset.mem_image.mp hbot with ⟨A, hA, hEmpty⟩
    exact ((P.nonempty_of_mem_parts hA).image Prod.swap).ne_empty hEmpty

private lemma swapFinpartition_involutive (m n : ℕ) (P : Finpartition (rectBoard m n)) :
    swapFinpartition n m (swapFinpartition m n P) = P := by
  ext A; simp only [swapFinpartition, Finset.mem_image]
  refine ⟨?_, fun hA ↦ ⟨A.image Prod.swap, ⟨A, hA, rfl⟩, image_swap_involutive A⟩⟩
  rintro ⟨_, ⟨A₀, hA₀, rfl⟩, rfl⟩; rwa [image_swap_involutive]

private lemma swapFinpartition_mem_gridTilings {m n : ℕ} {P : Finpartition (rectBoard m n)}
    (hP : P ∈ gridTilings m n) : swapFinpartition m n P ∈ gridTilings n m := by
  rw [mem_gridTilings_iff, isRectTiling_univ_iff] at hP ⊢
  intro part hpart
  rcases Finset.mem_image.mp hpart with ⟨A, hA, rfl⟩
  rcases hP A hA with ⟨t, v, rfl⟩
  exact ⟨t.swap, v.swap, image_swap_cellsAt_eq t v⟩

/-- Coordinate transposition equivalence `TILINGS(m, n) ≃ TILINGS(n, m)` exchanging rows and
columns of every rectangular tile. -/
def gridTilingsTransposeEquiv (m n : ℕ) : gridTilings m n ≃ gridTilings n m where
  toFun P := ⟨swapFinpartition m n P.1, by exact swapFinpartition_mem_gridTilings P.2⟩
  invFun Q := ⟨swapFinpartition n m Q.1, by exact swapFinpartition_mem_gridTilings Q.2⟩
  left_inv P := by exact Subtype.ext (swapFinpartition_involutive m n P.1)
  right_inv Q := by exact Subtype.ext (swapFinpartition_involutive n m Q.1)

/-- Transpose symmetry of grid tiling counts: `a(m, n) = a(n, m)`. -/
theorem tilingCount_comm (m n : ℕ) : tilingCount m n = tilingCount n m := by
  rw [tilingCount_def, tilingCount_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (gridTilingsTransposeEquiv m n)

private lemma tilingCount_one_left_rec {n : ℕ} (hn : 1 ≤ n) :
    tilingCount 1 n = ∑ k ∈ Finset.range n, tilingCount 1 k := by
  have hp₀ : ((0 : ℤ), (n : ℤ) - 1) ∈ rectBoard 1 n :=
    mem_rectBoard.mpr ⟨le_rfl, by omega, by omega, by omega⟩
  rw [tilingCount_def, gridTilings_def, card_rectTilings_eq_sum_validTilesContaining hp₀]; symm
  refine Finset.sum_bij (fun k _ ↦ rectCells (0, (k : ℤ)) 1 (n - k))
    (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ hEq ↦ ?_) (fun A hA ↦ ?_) (fun k hk ↦ ?_)
  · have hkn : k < n := Finset.mem_range.mp hk
    rw [validTilesContaining, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun p hp ↦ ?_, isAxisRect_iff_eq_rectCells.mpr ⟨(0, k), 1, n - k, by omega, by omega,
      rfl⟩, mem_rectCells.mpr ⟨le_rfl, by omega, by omega, by omega⟩⟩
    rw [mem_rectCells] at hp; rw [mem_rectBoard]; omega
  · have hk₁' : k₁ < n := Finset.mem_range.mp hk₁
    have hk₂' : k₂ < n := Finset.mem_range.mp hk₂
    have hcard := congrArg Finset.card hEq
    rw [card_rectCells, card_rectCells, one_mul, one_mul] at hcard; omega
  · rw [validTilesContaining, Finset.mem_filter, Finset.mem_powerset] at hA
    rcases hA with ⟨hAB, ⟨t, ⟨r₀, c₀⟩, rfl⟩, hp₀A⟩
    have hw := t.width_pos; have hh := t.height_pos
    have hm1 : (r₀, c₀) ∈ t.cellsAt (r₀, c₀) :=
      RectTile.mem_cellsAt.mpr ⟨le_rfl, by omega, le_rfl, by omega⟩
    have hm2 : (r₀ + t.width - 1, c₀ + t.height - 1) ∈ t.cellsAt (r₀, c₀) :=
      RectTile.mem_cellsAt.mpr ⟨by omega, by omega, by omega, by omega⟩
    have hbot := mem_rectBoard.mp (hAB hm1)
    have htop := mem_rectBoard.mp (hAB hm2)
    rw [RectTile.mem_cellsAt] at hp₀A
    have hr₀ : r₀ = 0 := by omega
    have htw : t.width = 1 := by omega
    refine ⟨c₀.toNat, Finset.mem_range.mpr (by omega), ?_⟩
    rw [RectTile.cellsAt_def, hr₀, htw, Int.toNat_of_nonneg hbot.2.2.1]; congr 1; omega
  · have hkn : k < n := Finset.mem_range.mp hk
    have hsdiff : rectBoard 1 n \ rectCells (0, (k : ℤ)) 1 (n - k) = rectBoard 1 k := by
      ext ⟨x, y⟩; simp only [Finset.mem_sdiff, mem_rectBoard, mem_rectCells]; omega
    rw [tilingCount_def, gridTilings_def, hsdiff]

private lemma tilingCount_one_left_aux (d : ℕ) :
    tilingCount 1 (d + 1) = 2 ^ d ∧ ∑ k ∈ Finset.range (d + 1), tilingCount 1 k = 2 ^ d := by
  induction d with
  | zero =>
    have hsum : ∑ k ∈ Finset.range 1, tilingCount 1 k = 1 := by
      rw [Finset.sum_range_one, tilingCount_zero_right]
    rw [tilingCount_one_left_rec (by omega), hsum]; exact ⟨rfl, rfl⟩
  | succ d ih =>
    have hsum : ∑ k ∈ Finset.range (d + 2), tilingCount 1 k = 2 ^ (d + 1) := by
      rw [Finset.sum_range_succ, ih.2, ih.1]; ring
    rw [tilingCount_one_left_rec (by omega), hsum]; exact ⟨rfl, rfl⟩

/-- There are exactly `2 ^ (n - 1)` rectangular tilings of a `1 × n` grid for `1 ≤ n`. -/
theorem tilingCount_one_left {n : ℕ} (hn : 1 ≤ n) : tilingCount 1 n = 2 ^ (n - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn; simpa using (tilingCount_one_left_aux d).1

/-- There are exactly `2 ^ (m - 1)` rectangular tilings of an `m × 1` grid for `1 ≤ m`. -/
theorem tilingCount_one_right {m : ℕ} (hm : 1 ≤ m) : tilingCount m 1 = 2 ^ (m - 1) := by
  rw [tilingCount_comm, tilingCount_one_left hm]

end ExactRectTilings

/-! ### Grid Vertices, Participating Grid-Edges, Unique Determination, and Extremal Bounds -/

section GridEdges

/-- The `(m + 1) * (n + 1)` vertices `{[i, j] | 0 ≤ i ≤ m, 0 ≤ j ≤ n}` of the `m × n` grid. -/
def gridVertices (m n : ℕ) : Finset (ℤ × ℤ) := Finset.Icc 0 (m : ℤ) ×ˢ Finset.Icc 0 (n : ℤ)

theorem gridVertices_def (m n : ℕ) :
    gridVertices m n = Finset.Icc 0 (m : ℤ) ×ˢ Finset.Icc 0 (n : ℤ) := by rfl

@[simp, grind =]
theorem mem_gridVertices {m n : ℕ} {p : ℤ × ℤ} :
    p ∈ gridVertices m n ↔ 0 ≤ p.1 ∧ p.1 ≤ m ∧ 0 ≤ p.2 ∧ p.2 ≤ n := by
  simp only [gridVertices_def, Finset.mem_product, Finset.mem_Icc, and_assoc]

@[simp]
theorem card_gridVertices (m n : ℕ) : #(gridVertices m n) = (m + 1) * (n + 1) := by
  rw [gridVertices_def, Finset.card_product, Int.card_Icc, Int.card_Icc]
  have hm : ((m : ℤ) + 1 - 0).toNat = m + 1 := by omega
  have hn : ((n : ℤ) + 1 - 0).toNat = n + 1 := by omega
  rw [hm, hn]

/-- The vertical unit grid-edge `{[i, j], [i + 1, j]}`. -/
def vertEdge (i j : ℤ) : Sym2 (ℤ × ℤ) := s((i, j), (i + 1, j))

theorem vertEdge_def (i j : ℤ) : vertEdge i j = s((i, j), (i + 1, j)) := by rfl

/-- The horizontal unit grid-edge `{[i, j], [i, j + 1]}`. -/
def horizEdge (i j : ℤ) : Sym2 (ℤ × ℤ) := s((i, j), (i, j + 1))

theorem horizEdge_def (i j : ℤ) : horizEdge i j = s((i, j), (i, j + 1)) := by rfl

@[simp]
theorem vertEdge_inj {i j i' j' : ℤ} : vertEdge i j = vertEdge i' j' ↔ i = i' ∧ j = j' := by
  simp only [vertEdge_def, Sym2.eq_iff, Prod.mk.injEq]; omega

@[simp]
theorem horizEdge_inj {i j i' j' : ℤ} : horizEdge i j = horizEdge i' j' ↔ i = i' ∧ j = j' := by
  simp only [horizEdge_def, Sym2.eq_iff, Prod.mk.injEq]; omega

/-- No vertical unit grid-edge equals any horizontal unit grid-edge. -/
theorem vertEdge_ne_horizEdge (i j i' j' : ℤ) : vertEdge i j ≠ horizEdge i' j' := by
  intro h; simp only [vertEdge_def, horizEdge_def, Sym2.eq_iff, Prod.mk.injEq] at h; omega

/-- All `m * (n + 1)` vertical unit grid-edges of the `m × n` grid. -/
def vertGridEdges (m n : ℕ) : Finset (Sym2 (ℤ × ℤ)) :=
  (Finset.Ico 0 (m : ℤ) ×ˢ Finset.Icc 0 (n : ℤ)).image fun p ↦ vertEdge p.1 p.2

theorem vertGridEdges_def (m n : ℕ) :
    vertGridEdges m n =
      (Finset.Ico 0 (m : ℤ) ×ˢ Finset.Icc 0 (n : ℤ)).image fun p ↦ vertEdge p.1 p.2 := by rfl

/-- All `(m + 1) * n` horizontal unit grid-edges of the `m × n` grid. -/
def horizGridEdges (m n : ℕ) : Finset (Sym2 (ℤ × ℤ)) :=
  (Finset.Icc 0 (m : ℤ) ×ˢ Finset.Ico 0 (n : ℤ)).image fun p ↦ horizEdge p.1 p.2

theorem horizGridEdges_def (m n : ℕ) :
    horizGridEdges m n =
      (Finset.Icc 0 (m : ℤ) ×ˢ Finset.Ico 0 (n : ℤ)).image fun p ↦ horizEdge p.1 p.2 := by rfl

/-- The set of all `m * (n + 1) + n * (m + 1)` unit grid-edges of the `m × n` grid. -/
def allGridEdges (m n : ℕ) : Finset (Sym2 (ℤ × ℤ)) := vertGridEdges m n ∪ horizGridEdges m n

theorem allGridEdges_def (m n : ℕ) : allGridEdges m n = vertGridEdges m n ∪ horizGridEdges m n :=
  by rfl

@[simp]
theorem vertEdge_mem_vertGridEdges_iff {m n : ℕ} {i j : ℤ} :
    vertEdge i j ∈ vertGridEdges m n ↔ 0 ≤ i ∧ i < m ∧ 0 ≤ j ∧ j ≤ n := by
  simp only [vertGridEdges_def, Finset.mem_image, Finset.mem_product, Finset.mem_Ico,
    Finset.mem_Icc, Prod.exists, vertEdge_inj]
  exact ⟨fun ⟨_, _, ⟨⟨h1, h2⟩, h3, h4⟩, rfl, rfl⟩ ↦ ⟨h1, h2, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨i, j, ⟨⟨h1, h2⟩, h3, h4⟩, rfl, rfl⟩⟩

@[simp]
theorem horizEdge_mem_horizGridEdges_iff {m n : ℕ} {i j : ℤ} :
    horizEdge i j ∈ horizGridEdges m n ↔ 0 ≤ i ∧ i ≤ m ∧ 0 ≤ j ∧ j < n := by
  simp only [horizGridEdges_def, Finset.mem_image, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_Ico, Prod.exists, horizEdge_inj]
  exact ⟨fun ⟨_, _, ⟨⟨h1, h2⟩, h3, h4⟩, rfl, rfl⟩ ↦ ⟨h1, h2, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨i, j, ⟨⟨h1, h2⟩, h3, h4⟩, rfl, rfl⟩⟩

/-- The vertical and horizontal grid-edge sets of the `m × n` grid are disjoint. -/
theorem disjoint_vertGridEdges_horizGridEdges (m n : ℕ) :
    Disjoint (vertGridEdges m n) (horizGridEdges m n) := by
  refine Finset.disjoint_left.mpr fun _ hv hh ↦ ?_
  rcases Finset.mem_image.mp hv with ⟨⟨i, j⟩, _, rfl⟩
  rcases Finset.mem_image.mp hh with ⟨⟨i', j'⟩, _, hEq⟩
  exact vertEdge_ne_horizEdge i j i' j' hEq.symm

@[simp]
theorem card_vertGridEdges (m n : ℕ) : #(vertGridEdges m n) = m * (n + 1) := by
  have hinj : Function.Injective (fun p : ℤ × ℤ ↦ vertEdge p.1 p.2) := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
    rcases vertEdge_inj.mp h with ⟨rfl, rfl⟩; rfl
  rw [vertGridEdges_def, Finset.card_image_of_injective _ hinj, Finset.card_product,
    Int.card_Ico, Int.card_Icc]
  have hm : ((m : ℤ) - 0).toNat = m := by omega
  have hn : ((n : ℤ) + 1 - 0).toNat = n + 1 := by omega
  rw [hm, hn]

@[simp]
theorem card_horizGridEdges (m n : ℕ) : #(horizGridEdges m n) = (m + 1) * n := by
  have hinj : Function.Injective (fun p : ℤ × ℤ ↦ horizEdge p.1 p.2) := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
    rcases horizEdge_inj.mp h with ⟨rfl, rfl⟩; rfl
  rw [horizGridEdges_def, Finset.card_image_of_injective _ hinj, Finset.card_product,
    Int.card_Icc, Int.card_Ico]
  have hm : ((m : ℤ) + 1 - 0).toNat = m + 1 := by omega
  have hn : ((n : ℤ) - 0).toNat = n := by omega
  rw [hm, hn]

/-- Total cardinality `m * (n + 1) + n * (m + 1)` of the unit grid-edge set of the `m × n` grid. -/
theorem card_allGridEdges (m n : ℕ) : #(allGridEdges m n) = m * (n + 1) + n * (m + 1) := by
  rw [allGridEdges_def, Finset.card_union_of_disjoint (disjoint_vertGridEdges_horizGridEdges m n),
    card_vertGridEdges, card_horizGridEdges]; ring

/-- Boundary vertical grid-edges of `part` inside `[0, m] × [0, n]`. -/
def partVertEdges (m n : ℕ) (part : Finset (ℤ × ℤ)) : Finset (Sym2 (ℤ × ℤ)) :=
  ((Finset.Ico 0 (m : ℤ) ×ˢ Finset.Icc 0 (n : ℤ)).filter
    fun p ↦ ((p.1, p.2 - 1) ∈ part ↔ (p.1, p.2) ∉ part)).image fun p ↦ vertEdge p.1 p.2

theorem partVertEdges_def (m n : ℕ) (part : Finset (ℤ × ℤ)) :
    partVertEdges m n part =
      ((Finset.Ico 0 (m : ℤ) ×ˢ Finset.Icc 0 (n : ℤ)).filter
        fun p ↦ ((p.1, p.2 - 1) ∈ part ↔ (p.1, p.2) ∉ part)).image fun p ↦ vertEdge p.1 p.2 :=
  by rfl

/-- Boundary horizontal grid-edges of `part` inside `[0, m] × [0, n]`. -/
def partHorizEdges (m n : ℕ) (part : Finset (ℤ × ℤ)) : Finset (Sym2 (ℤ × ℤ)) :=
  ((Finset.Icc 0 (m : ℤ) ×ˢ Finset.Ico 0 (n : ℤ)).filter
    fun p ↦ ((p.1 - 1, p.2) ∈ part ↔ (p.1, p.2) ∉ part)).image fun p ↦ horizEdge p.1 p.2

theorem partHorizEdges_def (m n : ℕ) (part : Finset (ℤ × ℤ)) :
    partHorizEdges m n part =
      ((Finset.Icc 0 (m : ℤ) ×ˢ Finset.Ico 0 (n : ℤ)).filter
        fun p ↦ ((p.1 - 1, p.2) ∈ part ↔ (p.1, p.2) ∉ part)).image fun p ↦ horizEdge p.1 p.2 :=
  by rfl

/-- Full boundary grid-edge set of `part` inside `[0, m] × [0, n]`. -/
def partBoundaryEdges (m n : ℕ) (part : Finset (ℤ × ℤ)) : Finset (Sym2 (ℤ × ℤ)) :=
  partVertEdges m n part ∪ partHorizEdges m n part

theorem partBoundaryEdges_def (m n : ℕ) (part : Finset (ℤ × ℤ)) :
    partBoundaryEdges m n part = partVertEdges m n part ∪ partHorizEdges m n part := by rfl

private lemma partVertEdges_subset (m n : ℕ) (part : Finset (ℤ × ℤ)) :
    partVertEdges m n part ⊆ vertGridEdges m n :=
  Finset.image_subset_image (Finset.filter_subset _ _)

private lemma partHorizEdges_subset (m n : ℕ) (part : Finset (ℤ × ℤ)) :
    partHorizEdges m n part ⊆ horizGridEdges m n :=
  Finset.image_subset_image (Finset.filter_subset _ _)

@[simp]
theorem vertEdge_mem_partVertEdges_iff {m n : ℕ} {part : Finset (ℤ × ℤ)} {i j : ℤ} :
    vertEdge i j ∈ partVertEdges m n part ↔
      (0 ≤ i ∧ i < m ∧ 0 ≤ j ∧ j ≤ n) ∧ ((i, j - 1) ∈ part ↔ (i, j) ∉ part) := by
  simp only [partVertEdges_def, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Ico, Finset.mem_Icc, Prod.exists, vertEdge_inj]
  exact ⟨fun ⟨_, _, h, rfl, rfl⟩ ↦ ⟨⟨h.1.1.1, h.1.1.2, h.1.2.1, h.1.2.2⟩, h.2⟩,
    fun ⟨⟨hi0, him, hj0, hjn⟩, hsep⟩ ↦ ⟨i, j, ⟨⟨⟨hi0, him⟩, ⟨hj0, hjn⟩⟩, hsep⟩, rfl, rfl⟩⟩

@[simp]
theorem horizEdge_mem_partHorizEdges_iff {m n : ℕ} {part : Finset (ℤ × ℤ)} {i j : ℤ} :
    horizEdge i j ∈ partHorizEdges m n part ↔
      (0 ≤ i ∧ i ≤ m ∧ 0 ≤ j ∧ j < n) ∧ ((i - 1, j) ∈ part ↔ (i, j) ∉ part) := by
  simp only [partHorizEdges_def, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc, Finset.mem_Ico, Prod.exists, horizEdge_inj]
  exact ⟨fun ⟨_, _, h, rfl, rfl⟩ ↦ ⟨⟨h.1.1.1, h.1.1.2, h.1.2.1, h.1.2.2⟩, h.2⟩,
    fun ⟨⟨hi0, him, hj0, hjn⟩, hsep⟩ ↦ ⟨i, j, ⟨⟨⟨hi0, him⟩, ⟨hj0, hjn⟩⟩, hsep⟩, rfl, rfl⟩⟩

/-- Exact characterization of the vertical boundary grid-edges of a rectangular tile
`t.cellsAt (r0, c0) ⊆ rectBoard m n`. -/
theorem vertEdge_mem_partVertEdges_cellsAt_iff {m n : ℕ} {t : RectTile} {r0 c0 i j : ℤ}
    (hsub : t.cellsAt (r0, c0) ⊆ rectBoard m n) :
    vertEdge i j ∈ partVertEdges m n (t.cellsAt (r0, c0)) ↔
      (r0 ≤ i ∧ i < r0 + t.width) ∧ (j = c0 ∨ j = c0 + t.height) := by
  have hw := t.width_pos; have hh := t.height_pos
  have hm1 : (r0, c0) ∈ t.cellsAt (r0, c0) :=
    RectTile.mem_cellsAt.mpr ⟨le_rfl, by omega, le_rfl, by omega⟩
  have hm2 : (r0 + t.width - 1, c0 + t.height - 1) ∈ t.cellsAt (r0, c0) :=
    RectTile.mem_cellsAt.mpr ⟨by omega, by omega, by omega, by omega⟩
  have hbot := mem_rectBoard.mp (hsub hm1)
  have htop := mem_rectBoard.mp (hsub hm2)
  rw [vertEdge_mem_partVertEdges_iff, RectTile.mem_cellsAt, RectTile.mem_cellsAt]
  dsimp only; omega

/-- Exact characterization of the horizontal boundary grid-edges of a rectangular tile
`t.cellsAt (r0, c0) ⊆ rectBoard m n`. -/
theorem horizEdge_mem_partHorizEdges_cellsAt_iff {m n : ℕ} {t : RectTile} {r0 c0 i j : ℤ}
    (hsub : t.cellsAt (r0, c0) ⊆ rectBoard m n) :
    horizEdge i j ∈ partHorizEdges m n (t.cellsAt (r0, c0)) ↔
      (c0 ≤ j ∧ j < c0 + t.height) ∧ (i = r0 ∨ i = r0 + t.width) := by
  have hw := t.width_pos; have hh := t.height_pos
  have hm1 : (r0, c0) ∈ t.cellsAt (r0, c0) :=
    RectTile.mem_cellsAt.mpr ⟨le_rfl, by omega, le_rfl, by omega⟩
  have hm2 : (r0 + t.width - 1, c0 + t.height - 1) ∈ t.cellsAt (r0, c0) :=
    RectTile.mem_cellsAt.mpr ⟨by omega, by omega, by omega, by omega⟩
  have hbot := mem_rectBoard.mp (hsub hm1)
  have htop := mem_rectBoard.mp (hsub hm2)
  rw [horizEdge_mem_partHorizEdges_iff, RectTile.mem_cellsAt, RectTile.mem_cellsAt]
  dsimp only; omega

private lemma card_partVertEdges_cellsAt {m n : ℕ} {t : RectTile} {r0 c0 : ℤ}
    (hsub : t.cellsAt (r0, c0) ⊆ rectBoard m n) :
    #(partVertEdges m n (t.cellsAt (r0, c0))) = 2 * t.width := by
  have hh := t.height_pos
  have hEq : partVertEdges m n (t.cellsAt (r0, c0)) =
      (Finset.Ico r0 (r0 + t.width)).image (fun i ↦ vertEdge i c0) ∪
      (Finset.Ico r0 (r0 + t.width)).image (fun i ↦ vertEdge i (c0 + t.height)) := by
    ext e; constructor
    · intro he
      rcases Finset.mem_image.mp (partVertEdges_subset m n _ he) with ⟨⟨i, j⟩, _, rfl⟩
      rcases (vertEdge_mem_partVertEdges_cellsAt_iff hsub).mp he with ⟨hi, rfl | rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_Ico.mpr hi, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_Ico.mpr hi, rfl⟩)
    · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Ico]
      rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact (vertEdge_mem_partVertEdges_cellsAt_iff hsub).mpr ⟨hi, Or.inl rfl⟩
      · exact (vertEdge_mem_partVertEdges_cellsAt_iff hsub).mpr ⟨hi, Or.inr rfl⟩
  have hdisj : Disjoint ((Finset.Ico r0 (r0 + t.width)).image (fun i ↦ vertEdge i c0))
      ((Finset.Ico r0 (r0 + t.width)).image (fun i ↦ vertEdge i (c0 + t.height))) :=
    Finset.disjoint_left.mpr fun _ he₁ he₂ ↦ by
      rcases Finset.mem_image.mp he₁ with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨i₂, _, h⟩
      have := (vertEdge_inj.mp h).2; omega
  rw [hEq, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (vertEdge_inj.mp h).1),
    Finset.card_image_of_injective _ (fun _ _ h ↦ (vertEdge_inj.mp h).1), Int.card_Ico]; omega

private lemma card_partHorizEdges_cellsAt {m n : ℕ} {t : RectTile} {r0 c0 : ℤ}
    (hsub : t.cellsAt (r0, c0) ⊆ rectBoard m n) :
    #(partHorizEdges m n (t.cellsAt (r0, c0))) = 2 * t.height := by
  have hw := t.width_pos
  have hEq : partHorizEdges m n (t.cellsAt (r0, c0)) =
      (Finset.Ico c0 (c0 + t.height)).image (fun j ↦ horizEdge r0 j) ∪
      (Finset.Ico c0 (c0 + t.height)).image (fun j ↦ horizEdge (r0 + t.width) j) := by
    ext e; constructor
    · intro he
      rcases Finset.mem_image.mp (partHorizEdges_subset m n _ he) with ⟨⟨i, j⟩, _, rfl⟩
      rcases (horizEdge_mem_partHorizEdges_cellsAt_iff hsub).mp he with ⟨hj, rfl | rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_Ico.mpr hj, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_Ico.mpr hj, rfl⟩)
    · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Ico]
      rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact (horizEdge_mem_partHorizEdges_cellsAt_iff hsub).mpr ⟨hj, Or.inl rfl⟩
      · exact (horizEdge_mem_partHorizEdges_cellsAt_iff hsub).mpr ⟨hj, Or.inr rfl⟩
  have hdisj : Disjoint ((Finset.Ico c0 (c0 + t.height)).image (fun j ↦ horizEdge r0 j))
      ((Finset.Ico c0 (c0 + t.height)).image (fun j ↦ horizEdge (r0 + t.width) j)) :=
    Finset.disjoint_left.mpr fun _ he₁ he₂ ↦ by
      rcases Finset.mem_image.mp he₁ with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨j₂, _, h⟩
      have := (horizEdge_inj.mp h).1; omega
  rw [hEq, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (horizEdge_inj.mp h).2),
    Finset.card_image_of_injective _ (fun _ _ h ↦ (horizEdge_inj.mp h).2), Int.card_Ico]; omega

/-- Participating vertical grid-edges of a partition `P` of `rectBoard m n`. -/
def tilingVertEdges (m n : ℕ) (P : Finpartition (rectBoard m n)) : Finset (Sym2 (ℤ × ℤ)) :=
  P.parts.biUnion (partVertEdges m n)

theorem tilingVertEdges_def (m n : ℕ) (P : Finpartition (rectBoard m n)) :
    tilingVertEdges m n P = P.parts.biUnion (partVertEdges m n) := by rfl

/-- Participating horizontal grid-edges of a partition `P` of `rectBoard m n`. -/
def tilingHorizEdges (m n : ℕ) (P : Finpartition (rectBoard m n)) : Finset (Sym2 (ℤ × ℤ)) :=
  P.parts.biUnion (partHorizEdges m n)

theorem tilingHorizEdges_def (m n : ℕ) (P : Finpartition (rectBoard m n)) :
    tilingHorizEdges m n P = P.parts.biUnion (partHorizEdges m n) := by rfl

/-- Participating boundary grid-edges of a partition `P` of `rectBoard m n`. -/
def tilingEdges (m n : ℕ) (P : Finpartition (rectBoard m n)) : Finset (Sym2 (ℤ × ℤ)) :=
  P.parts.biUnion (partBoundaryEdges m n)

theorem tilingEdges_def (m n : ℕ) (P : Finpartition (rectBoard m n)) :
    tilingEdges m n P = P.parts.biUnion (partBoundaryEdges m n) := by rfl

/-- Decomposition of `tilingEdges` into participating vertical and horizontal grid-edges. -/
theorem tilingEdges_eq_union (m n : ℕ) (P : Finpartition (rectBoard m n)) :
    tilingEdges m n P = tilingVertEdges m n P ∪ tilingHorizEdges m n P := by
  ext e
  simp only [tilingEdges_def, tilingVertEdges_def, tilingHorizEdges_def, partBoundaryEdges_def,
    Finset.mem_biUnion, Finset.mem_union]
  exact ⟨fun ⟨A, hA, he⟩ ↦ he.elim (fun h ↦ Or.inl ⟨A, hA, h⟩) (fun h ↦ Or.inr ⟨A, hA, h⟩),
    fun h ↦ h.elim (fun ⟨A, hA, he⟩ ↦ ⟨A, hA, Or.inl he⟩) (fun ⟨A, hA, he⟩ ↦ ⟨A, hA, Or.inr he⟩)⟩

/-- Participating vertical grid-edges of `P` lie in `vertGridEdges m n`. -/
theorem tilingVertEdges_subset_vertGridEdges (m n : ℕ) (P : Finpartition (rectBoard m n)) :
    tilingVertEdges m n P ⊆ vertGridEdges m n :=
  Finset.biUnion_subset.mpr fun A _ ↦ partVertEdges_subset m n A

/-- Participating horizontal grid-edges of `P` lie in `horizGridEdges m n`. -/
theorem tilingHorizEdges_subset_horizGridEdges (m n : ℕ) (P : Finpartition (rectBoard m n)) :
    tilingHorizEdges m n P ⊆ horizGridEdges m n :=
  Finset.biUnion_subset.mpr fun A _ ↦ partHorizEdges_subset m n A

/-- Participating boundary grid-edges of `P` lie in `allGridEdges m n`. -/
theorem tilingEdges_subset_allGridEdges (m n : ℕ) (P : Finpartition (rectBoard m n)) :
    tilingEdges m n P ⊆ allGridEdges m n := by
  rw [tilingEdges_eq_union, allGridEdges_def]
  exact Finset.union_subset_union (tilingVertEdges_subset_vertGridEdges m n P)
    (tilingHorizEdges_subset_horizGridEdges m n P)

/-- Participating vertical and horizontal grid-edge sets of `P` are disjoint. -/
theorem disjoint_tilingVertEdges_tilingHorizEdges (m n : ℕ) (P : Finpartition (rectBoard m n)) :
    Disjoint (tilingVertEdges m n P) (tilingHorizEdges m n P) :=
  (disjoint_vertGridEdges_horizGridEdges m n).mono (tilingVertEdges_subset_vertGridEdges m n P)
    (tilingHorizEdges_subset_horizGridEdges m n P)

private lemma exists_part_sep_iff {B : Finset (ℤ × ℤ)} (P : Finpartition B) (u v : ℤ × ℤ) :
    (∃ part ∈ P.parts, (u ∈ part ↔ v ∉ part)) ↔ P.part u ≠ P.part v := by
  constructor
  · rintro ⟨part, hpart, hsep⟩ hEq
    by_cases hu : u ∈ part
    · have hpu : P.part u = part := P.part_eq_of_mem hpart hu
      have hvB : v ∈ B := P.part_nonempty.mp (hEq ▸ hpu ▸ ⟨u, hu⟩)
      exact hsep.mp hu (hpu ▸ hEq ▸ P.mem_part hvB)
    · have hv : v ∈ part := Classical.not_not.mp (mt hsep.mpr hu)
      have hpv : P.part v = part := P.part_eq_of_mem hpart hv
      have huB : u ∈ B := P.part_nonempty.mp (hEq.symm ▸ hpv ▸ ⟨v, hv⟩)
      exact hu (hpv ▸ hEq ▸ P.mem_part huB)
  · intro hne
    by_cases huB : u ∈ B
    · exact ⟨P.part u, P.part_mem.mpr huB,
        fun _ hvu ↦ hne (P.part_eq_of_mem (P.part_mem.mpr huB) hvu).symm, fun _ ↦ P.mem_part huB⟩
    · have hvB : v ∈ B := by
        by_contra hvB
        exact hne ((P.part_eq_empty.mpr huB).trans (P.part_eq_empty.mpr hvB).symm)
      exact ⟨P.part v, P.part_mem.mpr hvB,
        fun huv ↦ (huB (P.part_subset v huv)).elim, fun h ↦ (h (P.mem_part hvB)).elim⟩

/-- Clean membership characterization of `tilingVertEdges`: `vertEdge i j` participates in `P` iff
it lies in `[0, m) × [0, n]` and `(i, j - 1)` and `(i, j)` have distinct `P.part` values. -/
@[simp]
theorem vertEdge_mem_tilingVertEdges_iff {m n : ℕ} {P : Finpartition (rectBoard m n)} {i j : ℤ} :
    vertEdge i j ∈ tilingVertEdges m n P ↔
      (0 ≤ i ∧ i < m ∧ 0 ≤ j ∧ j ≤ n) ∧ P.part (i, j - 1) ≠ P.part (i, j) := by
  rw [tilingVertEdges_def, Finset.mem_biUnion]; simp only [vertEdge_mem_partVertEdges_iff]
  exact ⟨fun ⟨a, ha, hb, hs⟩ ↦ ⟨hb, (exists_part_sep_iff P _ _).mp ⟨a, ha, hs⟩⟩,
    fun ⟨hb, hne⟩ ↦ let ⟨a, ha, hs⟩ := (exists_part_sep_iff P _ _).mpr hne; ⟨a, ha, hb, hs⟩⟩

/-- Clean membership characterization of `tilingHorizEdges`: `horizEdge i j` participates in `P` iff
it lies in `[0, m] × [0, n)` and `(i - 1, j)` and `(i, j)` have distinct `P.part` values. -/
@[simp]
theorem horizEdge_mem_tilingHorizEdges_iff {m n : ℕ} {P : Finpartition (rectBoard m n)} {i j : ℤ} :
    horizEdge i j ∈ tilingHorizEdges m n P ↔
      (0 ≤ i ∧ i ≤ m ∧ 0 ≤ j ∧ j < n) ∧ P.part (i - 1, j) ≠ P.part (i, j) := by
  rw [tilingHorizEdges_def, Finset.mem_biUnion]; simp only [horizEdge_mem_partHorizEdges_iff]
  exact ⟨fun ⟨a, ha, hb, hs⟩ ↦ ⟨hb, (exists_part_sep_iff P _ _).mp ⟨a, ha, hs⟩⟩,
    fun ⟨hb, hne⟩ ↦ let ⟨a, ha, hs⟩ := (exists_part_sep_iff P _ _).mpr hne; ⟨a, ha, hb, hs⟩⟩

/-- Every vertical grid-edge along the left outer border `j = 0` belongs to `tilingVertEdges` when
`1 ≤ n`. -/
theorem vertEdge_zero_mem_tilingVertEdges {m n : ℕ} (hn : 1 ≤ n) {i : ℤ}
    (hi0 : 0 ≤ i) (him : i < m) (P : Finpartition (rectBoard m n)) :
    vertEdge i 0 ∈ tilingVertEdges m n P := by
  rw [vertEdge_mem_tilingVertEdges_iff]
  have hout : (i, (0 : ℤ) - 1) ∉ rectBoard m n := by rw [mem_rectBoard]; omega
  have hin : (i, (0 : ℤ)) ∈ rectBoard m n := by rw [mem_rectBoard]; omega
  exact ⟨⟨hi0, him, le_rfl, by omega⟩,
    P.part_eq_empty.mpr hout ▸ Ne.symm (P.ne_empty (P.part_mem.mpr hin))⟩

/-- Every vertical grid-edge along the right outer border `j = n` belongs to `tilingVertEdges` when
`1 ≤ n`. -/
theorem vertEdge_natCast_mem_tilingVertEdges {m n : ℕ} (hn : 1 ≤ n) {i : ℤ}
    (hi0 : 0 ≤ i) (him : i < m) (P : Finpartition (rectBoard m n)) :
    vertEdge i n ∈ tilingVertEdges m n P := by
  rw [vertEdge_mem_tilingVertEdges_iff]
  have hin : (i, (n : ℤ) - 1) ∈ rectBoard m n := by rw [mem_rectBoard]; omega
  have hout : (i, (n : ℤ)) ∉ rectBoard m n := by rw [mem_rectBoard]; omega
  exact ⟨⟨hi0, him, by omega, le_rfl⟩,
    P.part_eq_empty.mpr hout ▸ P.ne_empty (P.part_mem.mpr hin)⟩

/-- Every horizontal grid-edge along the top outer border `i = 0` belongs to `tilingHorizEdges`
when `1 ≤ m`. -/
theorem horizEdge_zero_mem_tilingHorizEdges {m n : ℕ} (hm : 1 ≤ m) {j : ℤ}
    (hj0 : 0 ≤ j) (hjn : j < n) (P : Finpartition (rectBoard m n)) :
    horizEdge 0 j ∈ tilingHorizEdges m n P := by
  rw [horizEdge_mem_tilingHorizEdges_iff]
  have hout : ((0 : ℤ) - 1, j) ∉ rectBoard m n := by rw [mem_rectBoard]; omega
  have hin : ((0 : ℤ), j) ∈ rectBoard m n := by rw [mem_rectBoard]; omega
  exact ⟨⟨le_rfl, by omega, hj0, hjn⟩,
    P.part_eq_empty.mpr hout ▸ Ne.symm (P.ne_empty (P.part_mem.mpr hin))⟩

/-- Every horizontal grid-edge along the bottom outer border `i = m` belongs to `tilingHorizEdges`
when `1 ≤ m`. -/
theorem horizEdge_natCast_mem_tilingHorizEdges {m n : ℕ} (hm : 1 ≤ m) {j : ℤ}
    (hj0 : 0 ≤ j) (hjn : j < n) (P : Finpartition (rectBoard m n)) :
    horizEdge m j ∈ tilingHorizEdges m n P := by
  rw [horizEdge_mem_tilingHorizEdges_iff]
  have hin : ((m : ℤ) - 1, j) ∈ rectBoard m n := by rw [mem_rectBoard]; omega
  have hout : ((m : ℤ), j) ∉ rectBoard m n := by rw [mem_rectBoard]; omega
  exact ⟨⟨by omega, le_rfl, hj0, hjn⟩,
    P.part_eq_empty.mpr hout ▸ P.ne_empty (P.part_mem.mpr hin)⟩

/-- A vertical unit grid-edge belongs to `tilingEdges` iff it belongs to `tilingVertEdges`. -/
theorem vertEdge_mem_tilingEdges_iff {m n : ℕ} {P : Finpartition (rectBoard m n)} {i j : ℤ} :
    vertEdge i j ∈ tilingEdges m n P ↔ vertEdge i j ∈ tilingVertEdges m n P := by
  rw [tilingEdges_eq_union, Finset.mem_union, or_iff_left]; intro hh
  rcases Finset.mem_image.mp (tilingHorizEdges_subset_horizGridEdges m n P hh) with
    ⟨⟨i', j'⟩, _, hEq⟩
  exact vertEdge_ne_horizEdge i j i' j' hEq.symm

/-- A horizontal unit grid-edge belongs to `tilingEdges` iff it belongs to `tilingHorizEdges`. -/
theorem horizEdge_mem_tilingEdges_iff {m n : ℕ} {P : Finpartition (rectBoard m n)} {i j : ℤ} :
    horizEdge i j ∈ tilingEdges m n P ↔ horizEdge i j ∈ tilingHorizEdges m n P := by
  rw [tilingEdges_eq_union, Finset.mem_union, or_iff_right]; intro hv
  rcases Finset.mem_image.mp (tilingVertEdges_subset_vertGridEdges m n P hv) with
    ⟨⟨i', j'⟩, _, hEq⟩
  exact vertEdge_ne_horizEdge i' j' i j hEq

private lemma finpartition_le_of_tilingEdges_subset {m n : ℕ}
    {P Q : Finpartition (rectBoard m n)} (hP : P ∈ gridTilings m n)
    (hsub : tilingEdges m n Q ⊆ tilingEdges m n P) : P ≤ Q := by
  intro A hA
  rcases (isRectTiling_univ_iff.mp (mem_gridTilings_iff.mp hP)) A hA with ⟨t, ⟨r₀, c₀⟩, rfl⟩
  have hAsub : t.cellsAt (r₀, c₀) ⊆ rectBoard m n := P.subset hA
  have hw := t.width_pos; have hh := t.height_pos
  have hrc₀B := hAsub (RectTile.mem_cellsAt.mpr ⟨le_rfl, by omega, le_rfl, by omega⟩)
  refine ⟨Q.part (r₀, c₀), Q.part_mem.mpr hrc₀B, ?_⟩
  have hrow : ∀ dx : ℕ, dx < t.width → Q.part (r₀ + dx, c₀) = Q.part (r₀, c₀) := by
    intro dx; induction dx with
    | zero => intro _; simp
    | succ dx ih =>
      intro hdx
      have hp1 : (r₀ + dx, c₀) ∈ t.cellsAt (r₀, c₀) :=
        RectTile.mem_cellsAt.mpr ⟨by omega, by omega, le_rfl, by omega⟩
      have hp2 : (r₀ + (dx + 1 : ℕ), c₀) ∈ t.cellsAt (r₀, c₀) :=
        RectTile.mem_cellsAt.mpr ⟨by omega, by omega, le_rfl, by omega⟩
      have hp2B := mem_rectBoard.mp (hAsub hp2)
      have h1 : (r₀ + (dx + 1 : ℕ) - 1, c₀) = (r₀ + dx, c₀) := Prod.ext (by omega) rfl
      have hPeq : P.part (r₀ + (dx + 1 : ℕ) - 1, c₀) = P.part (r₀ + (dx + 1 : ℕ), c₀) := by
        rw [h1, P.part_eq_of_mem hA hp1, P.part_eq_of_mem hA hp2]
      have hnotQ : horizEdge (r₀ + (dx + 1 : ℕ)) c₀ ∉ tilingEdges m n Q := fun hQ ↦
        ((horizEdge_mem_tilingEdges_iff.mp (hsub hQ)) |> horizEdge_mem_tilingHorizEdges_iff.mp).2
          hPeq
      rw [horizEdge_mem_tilingEdges_iff, horizEdge_mem_tilingHorizEdges_iff] at hnotQ
      have hQeq : Q.part (r₀ + (dx + 1 : ℕ) - 1, c₀) = Q.part (r₀ + (dx + 1 : ℕ), c₀) := by
        by_contra hne; exact hnotQ ⟨⟨by omega, by omega, hp2B.2.2.1, hp2B.2.2.2⟩, hne⟩
      rw [← hQeq, h1, ih (by omega)]
  have hcell : ∀ (dx dy : ℕ), dx < t.width → dy < t.height →
      Q.part (r₀ + dx, c₀ + dy) = Q.part (r₀, c₀) := by
    intro dx dy hdx; induction dy with
    | zero => intro _; simpa using hrow dx hdx
    | succ dy ih =>
      intro hdy
      have hp1 : (r₀ + dx, c₀ + dy) ∈ t.cellsAt (r₀, c₀) :=
        RectTile.mem_cellsAt.mpr ⟨by omega, by omega, by omega, by omega⟩
      have hp2 : (r₀ + dx, c₀ + (dy + 1 : ℕ)) ∈ t.cellsAt (r₀, c₀) :=
        RectTile.mem_cellsAt.mpr ⟨by omega, by omega, by omega, by omega⟩
      have hp2B := mem_rectBoard.mp (hAsub hp2)
      have h1 : (r₀ + dx, c₀ + (dy + 1 : ℕ) - 1) = (r₀ + dx, c₀ + dy) := Prod.ext rfl (by omega)
      have hPeq : P.part (r₀ + dx, c₀ + (dy + 1 : ℕ) - 1) =
          P.part (r₀ + dx, c₀ + (dy + 1 : ℕ)) := by
        rw [h1, P.part_eq_of_mem hA hp1, P.part_eq_of_mem hA hp2]
      have hnotQ : vertEdge (r₀ + dx) (c₀ + (dy + 1 : ℕ)) ∉ tilingEdges m n Q := fun hQ ↦
        ((vertEdge_mem_tilingEdges_iff.mp (hsub hQ)) |> vertEdge_mem_tilingVertEdges_iff.mp).2 hPeq
      rw [vertEdge_mem_tilingEdges_iff, vertEdge_mem_tilingVertEdges_iff] at hnotQ
      have hQeq : Q.part (r₀ + dx, c₀ + (dy + 1 : ℕ) - 1) =
          Q.part (r₀ + dx, c₀ + (dy + 1 : ℕ)) := by
        by_contra hne; exact hnotQ ⟨⟨hp2B.1, hp2B.2.1, by omega, by omega⟩, hne⟩
      rw [← hQeq, h1, ih (by omega)]
  intro ⟨r, c⟩ hrc
  have hrcB := hAsub hrc; rw [RectTile.mem_cellsAt] at hrc
  let dx := (r - r₀).toNat; let dy := (c - c₀).toNat
  have hrc_eq : (r, c) = (r₀ + dx, c₀ + dy) := Prod.ext (by omega) (by omega)
  rw [hrc_eq, ← hcell dx dy (by omega) (by omega)]
  exact Q.mem_part (hrc_eq ▸ hrcB)

/-- Every rectangular tiling of the `m × n` checkerboard is uniquely determined by its set of
participating boundary grid-edges. -/
theorem tilingEdges_eq_iff {m n : ℕ} {P Q : Finpartition (rectBoard m n)}
    (hP : P ∈ gridTilings m n) (hQ : Q ∈ gridTilings m n) :
    tilingEdges m n P = tilingEdges m n Q ↔ P = Q := by
  exact ⟨fun hEq ↦ le_antisymm (finpartition_le_of_tilingEdges_subset hP hEq.symm.subset)
    (finpartition_le_of_tilingEdges_subset hQ hEq.subset), fun h ↦ h ▸ rfl⟩

/-- The number of parts (tiles) in a finite partition `P` of a lattice board `B`. -/
def numTiles {B : Finset (ℤ × ℤ)} (P : Finpartition B) : ℕ := #P.parts

/-- Definitional unfolding of `numTiles`. -/
theorem numTiles_def {B : Finset (ℤ × ℤ)} (P : Finpartition B) : numTiles P = #P.parts := by rfl

/-- The number of participating vertical grid-edges in a partition `P` of `rectBoard m n`. -/
def numVertGridEdges (m n : ℕ) (P : Finpartition (rectBoard m n)) : ℕ := #(tilingVertEdges m n P)

/-- Definitional unfolding of `numVertGridEdges`. -/
theorem numVertGridEdges_def (m n : ℕ) (P : Finpartition (rectBoard m n)) :
    numVertGridEdges m n P = #(tilingVertEdges m n P) := by rfl

/-- The number of participating horizontal grid-edges in a partition `P` of `rectBoard m n`. -/
def numHorizGridEdges (m n : ℕ) (P : Finpartition (rectBoard m n)) : ℕ := #(tilingHorizEdges m n P)

/-- Definitional unfolding of `numHorizGridEdges`. -/
theorem numHorizGridEdges_def (m n : ℕ) (P : Finpartition (rectBoard m n)) :
    numHorizGridEdges m n P = #(tilingHorizEdges m n P) := by rfl

/-- The total number of participating grid-edges in a partition `P` of `rectBoard m n`. -/
def numGridEdges (m n : ℕ) (P : Finpartition (rectBoard m n)) : ℕ := #(tilingEdges m n P)

/-- Definitional unfolding of `numGridEdges`. -/
theorem numGridEdges_def (m n : ℕ) (P : Finpartition (rectBoard m n)) :
    numGridEdges m n P = #(tilingEdges m n P) := by rfl

/-- Additivity of horizontal and vertical participating grid-edge counts. -/
theorem numGridEdges_eq_add (m n : ℕ) (P : Finpartition (rectBoard m n)) :
    numGridEdges m n P = numHorizGridEdges m n P + numVertGridEdges m n P := by
  rw [numGridEdges_def, numHorizGridEdges_def, numVertGridEdges_def, tilingEdges_eq_union,
    Finset.card_union_of_disjoint (disjoint_tilingVertEdges_tilingHorizEdges m n P), add_comm]

/-- Lower bound `1 ≤ numTiles P` on any finite partition `P` of a nonempty `m × n` grid
(`1 ≤ m`, `1 ≤ n`). -/
theorem one_le_numTiles {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (P : Finpartition (rectBoard m n)) : 1 ≤ numTiles P := by
  rw [numTiles_def, Nat.one_le_iff_ne_zero, Finset.card_ne_zero, Finpartition.parts_nonempty_iff]
  change rectBoard m n ≠ ∅
  rw [← Finset.nonempty_iff_ne_empty]
  exact ⟨(0, 0), mem_rectBoard.mpr ⟨le_rfl, by omega, le_rfl, by omega⟩⟩

/-- Upper bound `numTiles P ≤ m * n` on any finite partition `P` of the `m × n` grid. -/
theorem numTiles_le_mul {m n : ℕ} (P : Finpartition (rectBoard m n)) :
    numTiles P ≤ m * n := by
  rw [numTiles_def, ← card_rectBoard m n]; exact P.card_parts_le_card

/-- Sharp lower bound `2 * m + 2 * n ≤ numGridEdges m n P` on participating grid-edges for
`1 ≤ m` and `1 ≤ n`. -/
theorem two_mul_add_le_numGridEdges {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (P : Finpartition (rectBoard m n)) : 2 * m + 2 * n ≤ numGridEdges m n P := by
  have hv_le : 2 * m ≤ numVertGridEdges m n P := by
    let leftB := (Finset.Ico 0 (m : ℤ)).image fun i ↦ vertEdge i 0
    let rightB := (Finset.Ico 0 (m : ℤ)).image fun i ↦ vertEdge i n
    have hsub : leftB ∪ rightB ⊆ tilingVertEdges m n P := Finset.union_subset
      (fun e he ↦ by
        rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
        exact vertEdge_zero_mem_tilingVertEdges hn (Finset.mem_Ico.mp hi).1
          (Finset.mem_Ico.mp hi).2 P)
      (fun e he ↦ by
        rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
        exact vertEdge_natCast_mem_tilingVertEdges hn (Finset.mem_Ico.mp hi).1
          (Finset.mem_Ico.mp hi).2 P)
    have hdisj : Disjoint leftB rightB := Finset.disjoint_left.mpr fun _ he₁ he₂ ↦ by
      rcases Finset.mem_image.mp he₁ with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨i₂, _, hEq⟩
      have := (vertEdge_inj.mp hEq).2; omega
    have hc1 : #leftB = m := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (vertEdge_inj.mp h).1), Int.card_Ico]; omega
    have hc2 : #rightB = m := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (vertEdge_inj.mp h).1), Int.card_Ico]; omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hc1, hc2] at hcard; rw [numVertGridEdges_def]; omega
  have hh_le : 2 * n ≤ numHorizGridEdges m n P := by
    let topB := (Finset.Ico 0 (n : ℤ)).image fun j ↦ horizEdge 0 j
    let botB := (Finset.Ico 0 (n : ℤ)).image fun j ↦ horizEdge m j
    have hsub : topB ∪ botB ⊆ tilingHorizEdges m n P := Finset.union_subset
      (fun e he ↦ by
        rcases Finset.mem_image.mp he with ⟨j, hj, rfl⟩
        exact horizEdge_zero_mem_tilingHorizEdges hm (Finset.mem_Ico.mp hj).1
          (Finset.mem_Ico.mp hj).2 P)
      (fun e he ↦ by
        rcases Finset.mem_image.mp he with ⟨j, hj, rfl⟩
        exact horizEdge_natCast_mem_tilingHorizEdges hm (Finset.mem_Ico.mp hj).1
          (Finset.mem_Ico.mp hj).2 P)
    have hdisj : Disjoint topB botB := Finset.disjoint_left.mpr fun _ he₁ he₂ ↦ by
      rcases Finset.mem_image.mp he₁ with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨j₂, _, hEq⟩
      have := (horizEdge_inj.mp hEq).1; omega
    have hc1 : #topB = n := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (horizEdge_inj.mp h).2), Int.card_Ico]
      omega
    have hc2 : #botB = n := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (horizEdge_inj.mp h).2), Int.card_Ico]
      omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hc1, hc2] at hcard; rw [numHorizGridEdges_def]; omega
  rw [numGridEdges_eq_add]; omega

/-- Sharp upper bound `numGridEdges m n P ≤ 2 * m * n + m + n` on participating grid-edges. -/
theorem numGridEdges_le {m n : ℕ} (P : Finpartition (rectBoard m n)) :
    numGridEdges m n P ≤ 2 * m * n + m + n := by
  have hle := Finset.card_le_card (tilingEdges_subset_allGridEdges m n P)
  rw [card_allGridEdges] at hle; rw [numGridEdges_def]; linarith

/-- The indiscrete rectangular tiling of a nonempty `m × n` grid consisting of one `m × n` tile,
attaining the minimum `1` tile and `2 * m + 2 * n` grid-edges. -/
def singleRectTiling {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) : Finpartition (rectBoard m n) :=
  Finpartition.indiscrete (by
    change rectBoard m n ≠ ∅
    rw [← Finset.nonempty_iff_ne_empty]
    exact ⟨(0, 0), mem_rectBoard.mpr ⟨le_rfl, by omega, le_rfl, by omega⟩⟩)

theorem singleRectTiling_def {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (singleRectTiling hm hn).parts = {rectBoard m n} := by rfl

/-- `singleRectTiling` belongs to `gridTilings m n`. -/
theorem singleRectTiling_mem_gridTilings {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    singleRectTiling hm hn ∈ gridTilings m n := by
  rw [mem_gridTilings_iff, isRectTiling_univ_iff]; intro part hpart
  rw [singleRectTiling_def, Finset.mem_singleton] at hpart
  exact ⟨⟨m, n, by omega, by omega⟩, (0, 0), hpart⟩

@[simp]
theorem numTiles_singleRectTiling {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    numTiles (singleRectTiling hm hn) = 1 := by
  rw [numTiles_def, singleRectTiling_def, Finset.card_singleton]

@[simp]
theorem numVertGridEdges_singleRectTiling {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    numVertGridEdges m n (singleRectTiling hm hn) = 2 * m := by
  let t : RectTile := ⟨m, n, by omega, by omega⟩
  have hboard : rectBoard m n = t.cellsAt (0, 0) := rfl
  rw [numVertGridEdges_def, tilingVertEdges_def, singleRectTiling_def, Finset.singleton_biUnion,
    hboard]
  exact card_partVertEdges_cellsAt Subset.rfl

@[simp]
theorem numHorizGridEdges_singleRectTiling {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    numHorizGridEdges m n (singleRectTiling hm hn) = 2 * n := by
  let t : RectTile := ⟨m, n, by omega, by omega⟩
  have hboard : rectBoard m n = t.cellsAt (0, 0) := rfl
  rw [numHorizGridEdges_def, tilingHorizEdges_def, singleRectTiling_def, Finset.singleton_biUnion,
    hboard]
  exact card_partHorizEdges_cellsAt Subset.rfl

@[simp]
theorem numGridEdges_singleRectTiling {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    numGridEdges m n (singleRectTiling hm hn) = 2 * m + 2 * n := by
  rw [numGridEdges_eq_add, numHorizGridEdges_singleRectTiling, numVertGridEdges_singleRectTiling,
    add_comm]

/-- The discrete rectangular tiling of `rectBoard m n` into `m * n` unit `1 × 1` squares, attaining
the maximum `m * n` tiles and `2 * m * n + m + n` participating grid-edges. -/
def unitSquareTiling (m n : ℕ) : Finpartition (rectBoard m n) := ⊥

theorem unitSquareTiling_def (m n : ℕ) :
    unitSquareTiling m n = (⊥ : Finpartition (rectBoard m n)) := by rfl

/-- `unitSquareTiling m n` belongs to `gridTilings m n`. -/
theorem unitSquareTiling_mem_gridTilings (m n : ℕ) :
    unitSquareTiling m n ∈ gridTilings m n := by
  rw [mem_gridTilings_iff, isRectTiling_univ_iff]; intro part hpart
  rw [unitSquareTiling_def, Finpartition.mem_bot_iff] at hpart
  rcases hpart with ⟨p, _, rfl⟩
  refine ⟨⟨1, 1, Nat.one_pos, Nat.one_pos⟩, p, ?_⟩
  ext q; simp only [Finset.mem_singleton, RectTile.mem_cellsAt, Prod.ext_iff]; omega

@[simp]
theorem numTiles_unitSquareTiling (m n : ℕ) : numTiles (unitSquareTiling m n) = m * n := by
  rw [numTiles_def, unitSquareTiling_def, Finpartition.card_bot, card_rectBoard]

/-- For `1 ≤ m` and `1 ≤ n`, `unitSquareTiling m n` activates all `2 * m * n + m + n` grid-edges. -/
theorem numGridEdges_unitSquareTiling {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    numGridEdges m n (unitSquareTiling m n) = 2 * m * n + m + n := by
  have hpart_singleton : ∀ {p : ℤ × ℤ}, p ∈ rectBoard m n →
      (unitSquareTiling m n).part p = {p} := fun hp ↦
    (unitSquareTiling m n).part_eq_of_mem
      (by rw [unitSquareTiling_def, Finpartition.mem_bot_iff]; exact ⟨_, hp, rfl⟩)
      (Finset.mem_singleton_self _)
  have hEq : tilingEdges m n (unitSquareTiling m n) = allGridEdges m n := by
    refine Subset.antisymm (tilingEdges_subset_allGridEdges m n _) ?_
    rw [tilingEdges_eq_union, allGridEdges_def]
    refine Finset.union_subset_union (fun e he ↦ ?_) (fun e he ↦ ?_)
    · rcases Finset.mem_image.mp he with ⟨⟨i, j⟩, hij, rfl⟩
      rcases Finset.mem_product.mp hij with ⟨hi, hj⟩
      rcases Finset.mem_Ico.mp hi with ⟨hi0, him⟩; rcases Finset.mem_Icc.mp hj with ⟨hj0, hjn⟩
      by_cases hj_zero : j = 0
      · subst hj_zero; exact vertEdge_zero_mem_tilingVertEdges hn hi0 him _
      · by_cases hj_top : j = n
        · subst hj_top; exact vertEdge_natCast_mem_tilingVertEdges hn hi0 him _
        · rw [vertEdge_mem_tilingVertEdges_iff]
          have hp1 : (i, j - 1) ∈ rectBoard m n := mem_rectBoard.mpr ⟨hi0, him, by omega, by omega⟩
          have hp2 : (i, j) ∈ rectBoard m n := mem_rectBoard.mpr ⟨hi0, him, hj0, by omega⟩
          refine ⟨⟨hi0, him, hj0, hjn⟩, fun hEq' ↦ ?_⟩
          rw [hpart_singleton hp1, hpart_singleton hp2, Finset.singleton_inj, Prod.mk.injEq] at hEq'
          omega
    · rcases Finset.mem_image.mp he with ⟨⟨i, j⟩, hij, rfl⟩
      rcases Finset.mem_product.mp hij with ⟨hi, hj⟩
      rcases Finset.mem_Icc.mp hi with ⟨hi0, him⟩; rcases Finset.mem_Ico.mp hj with ⟨hj0, hjn⟩
      by_cases hi_zero : i = 0
      · subst hi_zero; exact horizEdge_zero_mem_tilingHorizEdges hm hj0 hjn _
      · by_cases hi_top : i = m
        · subst hi_top; exact horizEdge_natCast_mem_tilingHorizEdges hm hj0 hjn _
        · rw [horizEdge_mem_tilingHorizEdges_iff]
          have hp1 : (i - 1, j) ∈ rectBoard m n := mem_rectBoard.mpr ⟨by omega, by omega, hj0, hjn⟩
          have hp2 : (i, j) ∈ rectBoard m n := mem_rectBoard.mpr ⟨hi0, by omega, hj0, hjn⟩
          refine ⟨⟨hi0, him, hj0, hjn⟩, fun hEq' ↦ ?_⟩
          rw [hpart_singleton hp1, hpart_singleton hp2, Finset.singleton_inj, Prod.mk.injEq] at hEq'
          omega
  rw [numGridEdges_def, hEq, card_allGridEdges]; ring

end GridEdges

/-! ### Left-Justified Configurations and Dynamic Programming Recurrence -/

section Configurations

/-- A left-justified row configuration `[c_1, ..., c_m]` specifying the number `L i` of surviving
left-justified boxes in each row `i : Fin m`. -/
abbrev Config (m : ℕ) := Fin m → ℕ

/-- The left-justified lattice board associated to a row configuration `L : Config m`. -/
def configBoard {m : ℕ} (L : Config m) : Finset (ℤ × ℤ) :=
  Finset.univ.biUnion fun i : Fin m ↦ rectCells (i, 0) 1 (L i)

/-- Definitional unfolding of `configBoard`. -/
theorem configBoard_def {m : ℕ} (L : Config m) :
    configBoard L = Finset.univ.biUnion fun i : Fin m ↦ rectCells (i, 0) 1 (L i) := by rfl

@[simp, grind =]
theorem mem_configBoard {m : ℕ} {L : Config m} {p : ℤ × ℤ} :
    p ∈ configBoard L ↔ ∃ i : Fin m, p.1 = i.val ∧ 0 ≤ p.2 ∧ p.2 < L i := by
  simp only [configBoard_def, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_rectCells]
  refine exists_congr fun i ↦ ?_; omega

@[simp]
theorem configBoard_zero (m : ℕ) : configBoard (0 : Config m) = ∅ := by
  ext p
  simp only [mem_configBoard, Pi.zero_apply, Nat.cast_zero, Finset.notMem_empty, iff_false]
  rintro ⟨_, _, h0, hlt⟩; omega

/-- Two row configurations have the same left-justified board iff they are equal. -/
@[simp]
theorem configBoard_inj {m : ℕ} {L₁ L₂ : Config m} :
    configBoard L₁ = configBoard L₂ ↔ L₁ = L₂ := by
  refine ⟨fun hEq ↦ funext fun i ↦ ?_, fun h ↦ by rw [h]⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm : ((i.val : ℤ), (L₁ i : ℤ)) ∈ configBoard L₂ :=
      mem_configBoard.mpr ⟨i, rfl, by omega, by omega⟩
    rcases mem_configBoard.mp (hEq ▸ hm) with ⟨j, hj, _, hlt'⟩
    cases Fin.ext (by omega : i.val = j.val); omega
  · have hm : ((i.val : ℤ), (L₂ i : ℤ)) ∈ configBoard L₁ :=
      mem_configBoard.mpr ⟨i, rfl, by omega, by omega⟩
    rcases mem_configBoard.mp (hEq ▸ hm) with ⟨j, hj, _, hlt'⟩
    cases Fin.ext (by omega : i.val = j.val); omega

/-- The constant row configuration `[n, ..., n]` has board `rectBoard m n`. -/
theorem configBoard_const (m n : ℕ) : configBoard (fun _ : Fin m ↦ n) = rectBoard m n := by
  ext ⟨r, c⟩; simp only [mem_configBoard, mem_rectBoard]; constructor
  · rintro ⟨i, rfl, hc0, hcn⟩; exact ⟨by omega, by omega, hc0, hcn⟩
  · rintro ⟨hr0, hrm, hc0, hcn⟩
    exact ⟨⟨r.toNat, by omega⟩, (Int.toNat_of_nonneg hr0).symm, hc0, hcn⟩

/-- The number `F(L)` of exact rectangular tilings of `configBoard L`. -/
def configTilingCount {m : ℕ} (L : Config m) : ℕ := #(rectTilings (configBoard L))

/-- Definitional unfolding of `configTilingCount`. -/
theorem configTilingCount_def {m : ℕ} (L : Config m) :
    configTilingCount L = #(rectTilings (configBoard L)) := by rfl

private lemma sup_pos_of_ne_zero {m : ℕ} {L : Config m} (hL : L ≠ 0) :
    0 < Finset.univ.sup L := by
  have hex : ∃ i : Fin m, L i ≠ 0 := by by_contra hall; push Not at hall; exact hL (funext hall)
  rcases hex with ⟨i, hi⟩
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero hi) (Finset.le_sup (Finset.mem_univ i))

private lemma maxRows_nonempty {m : ℕ} {L : Config m} (hL : L ≠ 0) :
    (Finset.univ.filter fun i : Fin m ↦ L i = Finset.univ.sup L).Nonempty := by
  have hpos := sup_pos_of_ne_zero hL
  have huniv : (Finset.univ : Finset (Fin m)).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sup_empty] at hpos; exact lt_irrefl 0 hpos
  rcases Finset.exists_mem_eq_sup Finset.univ huniv L with ⟨i, hi, hEq⟩
  exact ⟨i, Finset.mem_filter.mpr ⟨hi, hEq.symm⟩⟩

/-- For a nonzero configuration `L`, the topmost row index achieving `Finset.univ.sup L`. -/
def topRightRow {m : ℕ} (L : Config m) (hL : L ≠ 0) : Fin m :=
  (Finset.univ.filter fun i : Fin m ↦ L i = Finset.univ.sup L).min' (by exact maxRows_nonempty hL)

private lemma apply_topRightRow {m : ℕ} {L : Config m} (hL : L ≠ 0) :
    L (topRightRow L hL) = Finset.univ.sup L :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (maxRows_nonempty hL))).2

private lemma topRightRow_le_of_eq_sup {m : ℕ} {L : Config m} (hL : L ≠ 0) {k : Fin m}
    (hk : L k = Finset.univ.sup L) : topRightRow L hL ≤ k :=
  Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)

/-- The rightmost-topmost surviving cell `(topRightRow L hL, cMax - 1)` of `L ≠ 0`. -/
def topRightCell {m : ℕ} (L : Config m) (hL : L ≠ 0) : ℤ × ℤ :=
  (((topRightRow L hL).val : ℤ), ((Finset.univ.sup L : ℕ) : ℤ) - 1)

/-- Definitional unfolding of `topRightCell`. -/
theorem topRightCell_def {m : ℕ} (L : Config m) (hL : L ≠ 0) :
    topRightCell L hL = (((topRightRow L hL).val : ℤ), ((Finset.univ.sup L : ℕ) : ℤ) - 1) := by rfl

/-- The rightmost-topmost cell belongs to `configBoard L`. -/
theorem topRightCell_mem_configBoard {m : ℕ} {L : Config m} (hL : L ≠ 0) :
    topRightCell L hL ∈ configBoard L := by
  have hpos := sup_pos_of_ne_zero hL; have happ := apply_topRightRow hL
  rw [topRightCell_def, mem_configBoard]; exact ⟨topRightRow L hL, rfl, by omega, by omega⟩

/-- Every cell in `configBoard L` has column index at most `(topRightCell L hL).2`. -/
theorem snd_le_topRightCell {m : ℕ} {L : Config m} (hL : L ≠ 0) {p : ℤ × ℤ}
    (hp : p ∈ configBoard L) : p.2 ≤ (topRightCell L hL).2 := by
  rcases mem_configBoard.mp hp with ⟨i, _, _, hlt⟩
  have hle : L i ≤ Finset.univ.sup L := Finset.le_sup (Finset.mem_univ i)
  rw [topRightCell_def]; dsimp only; omega

/-- Among rightmost surviving cells of `configBoard L`, `topRightCell L hL` has the smallest row
index. -/
theorem topRightCell_fst_le {m : ℕ} {L : Config m} (hL : L ≠ 0) {p : ℤ × ℤ}
    (hp : p ∈ configBoard L) (hsnd : p.2 = (topRightCell L hL).2) :
    (topRightCell L hL).1 ≤ p.1 := by
  rcases mem_configBoard.mp hp with ⟨i, hfst, _, hlt⟩
  have hle : L i ≤ Finset.univ.sup L := Finset.le_sup (Finset.mem_univ i)
  rw [topRightCell_def] at hsnd ⊢; dsimp only at hsnd ⊢
  have hval : (topRightRow L hL).val ≤ i.val := topRightRow_le_of_eq_sup hL (by omega)
  omega

private def childUpdate {m : ℕ} (L : Config m) (i₀ i₁ : Fin m) (b : ℕ) : Config m :=
  fun k ↦ if i₀ ≤ k ∧ k ≤ i₁ then L k - b else L k

/-- The finite set of child configurations of `L : Config m`, empty when `L = 0` and otherwise
obtained by subtracting `1 ≤ b ≤ cMax` from rows `[i₀, i₁]` where `i₀ = topRightRow L hL` and every
row on `[i₀, i₁]` has maximal length `cMax`. -/
def children {m : ℕ} (L : Config m) : Finset (Config m) :=
  if hL : L = 0 then ∅
  else
    let cMax := Finset.univ.sup L
    let i₀ := topRightRow L hL
    ((Finset.univ.filter fun i₁ : Fin m ↦
        i₀ ≤ i₁ ∧ ∀ k : Fin m, i₀ ≤ k → k ≤ i₁ → L k = cMax) ×ˢ
      Finset.Icc 1 cMax).image fun p k ↦ if i₀ ≤ k ∧ k ≤ p.1 then L k - p.2 else L k

/-- Definitional unfolding of `children`. -/
theorem children_def {m : ℕ} (L : Config m) :
    children L =
      if hL : L = 0 then ∅
      else
        let cMax := Finset.univ.sup L
        let i₀ := topRightRow L hL
        ((Finset.univ.filter fun i₁ : Fin m ↦
            i₀ ≤ i₁ ∧ ∀ k : Fin m, i₀ ≤ k → k ≤ i₁ → L k = cMax) ×ˢ
          Finset.Icc 1 cMax).image fun p k ↦
            if i₀ ≤ k ∧ k ≤ p.1 then L k - p.2 else L k := by rfl

@[simp]
theorem children_zero (m : ℕ) : children (0 : Config m) = ∅ := by simp [children]

private lemma configBoard_childUpdate {m : ℕ} {L : Config m} (hL : L ≠ 0) {i₁ : Fin m} {b : ℕ}
    (hi₁ : topRightRow L hL ≤ i₁)
    (hflat : ∀ k : Fin m, topRightRow L hL ≤ k → k ≤ i₁ → L k = Finset.univ.sup L)
    (hb1 : 1 ≤ b) (hb2 : b ≤ Finset.univ.sup L) :
    let i₀ := topRightRow L hL
    let cMax := Finset.univ.sup L
    let A := rectCells (i₀.val, (cMax : ℤ) - b) (i₁.val - i₀.val + 1) b
    IsAxisRect A ∧ topRightCell L hL ∈ A ∧ A ⊆ configBoard L ∧
      configBoard (childUpdate L i₀ i₁ b) = configBoard L \ A := by
  intro i₀ cMax A
  have hi₀_le : i₀.val ≤ i₁.val := hi₁
  refine ⟨isAxisRect_iff_eq_rectCells.mpr ⟨_, _, _, by omega, by omega, rfl⟩, ?_, ?_, ?_⟩
  · rw [topRightCell_def, mem_rectCells]; dsimp only; omega
  · intro ⟨r, c⟩ hrc
    rw [mem_rectCells] at hrc; dsimp only at hrc
    have hrm : r < m := by have := i₁.isLt; omega
    let k : Fin m := ⟨r.toNat, by omega⟩
    have hk_eq : L k = cMax := hflat k (Fin.le_def.mpr (by dsimp [k]; omega))
      (Fin.le_def.mpr (by dsimp [k]; omega))
    exact mem_configBoard.mpr ⟨k, (Int.toNat_of_nonneg (by omega)).symm, by omega, by omega⟩
  · ext ⟨r, c⟩
    rw [Finset.mem_sdiff, mem_configBoard, mem_configBoard, mem_rectCells]
    simp only [childUpdate]; constructor
    · rintro ⟨k, rfl, hc0, hck⟩
      split_ifs at hck with hk
      · have hLk : L k = cMax := hflat k hk.1 hk.2
        have hk1 : i₀.val ≤ k.val := hk.1; have hk2 : k.val ≤ i₁.val := hk.2
        exact ⟨⟨k, rfl, hc0, by omega⟩, by omega⟩
      · exact ⟨⟨k, rfl, hc0, hck⟩, fun hA ↦ hk ⟨Fin.le_def.mpr (by omega),
          Fin.le_def.mpr (by omega)⟩⟩
    · rintro ⟨⟨k, rfl, hc0, hck⟩, hnotA⟩
      refine ⟨k, rfl, hc0, ?_⟩
      split_ifs with hk
      · have hLk : L k = cMax := hflat k hk.1 hk.2
        have hk1 : i₀.val ≤ k.val := hk.1; have hk2 : k.val ≤ i₁.val := hk.2; omega
      · exact hck

private lemma exists_childParams_of_validTile {m : ℕ} {L : Config m} (hL : L ≠ 0)
    {A : Finset (ℤ × ℤ)} (hRect : IsAxisRect A) (hp₀A : topRightCell L hL ∈ A)
    (hAsub : A ⊆ configBoard L) :
    ∃ (i₁ : Fin m) (b : ℕ), topRightRow L hL ≤ i₁ ∧
      (∀ k : Fin m, topRightRow L hL ≤ k → k ≤ i₁ → L k = Finset.univ.sup L) ∧
      1 ≤ b ∧ b ≤ Finset.univ.sup L ∧
      A = rectCells ((topRightRow L hL).val, ((Finset.univ.sup L : ℕ) : ℤ) - b)
            (i₁.val - (topRightRow L hL).val + 1) b ∧
      configBoard (childUpdate L (topRightRow L hL) i₁ b) = configBoard L \ A := by
  rcases hRect with ⟨t, ⟨r₀, c₀⟩, rfl⟩
  let cMax := Finset.univ.sup L; let i₀ := topRightRow L hL
  have hw := t.width_pos; have hh := t.height_pos
  have hp₀_bounds := RectTile.mem_cellsAt.mp hp₀A
  rw [topRightCell_def] at hp₀_bounds; dsimp only at hp₀_bounds
  have hright_mem : ((i₀.val : ℤ), c₀ + t.height - 1) ∈ configBoard L :=
    hAsub (RectTile.mem_cellsAt.mpr ⟨hp₀_bounds.1, hp₀_bounds.2.1, by omega, by omega⟩)
  have hc_le : c₀ + t.height - 1 ≤ (cMax : ℤ) - 1 := by
    have := snd_le_topRightCell hL hright_mem; rw [topRightCell_def] at this; exact this
  have hc₀_eq : c₀ = (cMax : ℤ) - t.height := by omega
  have hbot_mem : ((i₀.val : ℤ), c₀) ∈ configBoard L :=
    hAsub (RectTile.mem_cellsAt.mpr ⟨hp₀_bounds.1, hp₀_bounds.2.1, le_rfl, by omega⟩)
  have hc₀_nn : 0 ≤ c₀ := by rcases mem_configBoard.mp hbot_mem with ⟨_, _, hc0, _⟩; exact hc0
  have htop_row_mem : (r₀, (cMax : ℤ) - 1) ∈ configBoard L :=
    hAsub (RectTile.mem_cellsAt.mpr ⟨le_rfl, by omega, by omega, by omega⟩)
  have hr₀_ge : (i₀.val : ℤ) ≤ r₀ := by
    have := topRightCell_fst_le hL htop_row_mem (by rw [topRightCell_def])
    rw [topRightCell_def] at this; exact this
  have hr₀_eq : r₀ = i₀.val := by omega
  have hbot_row_mem : (r₀ + t.width - 1, (cMax : ℤ) - 1) ∈ configBoard L :=
    hAsub (RectTile.mem_cellsAt.mpr ⟨by omega, by omega, by omega, by omega⟩)
  rcases mem_configBoard.mp hbot_row_mem with ⟨i₁, hi₁_eq, _, _⟩
  have hi₁_val : (i₁.val : ℤ) = (i₀.val : ℤ) + t.width - 1 := by omega
  have hi₀_le_i₁ : i₀ ≤ i₁ := Fin.le_def.mpr (by omega)
  have hflat : ∀ k : Fin m, i₀ ≤ k → k ≤ i₁ → L k = cMax := fun k hk1 hk2 ↦ by
    have hk1' : i₀.val ≤ k.val := hk1; have hk2' : k.val ≤ i₁.val := hk2
    have hk_mem : ((k.val : ℤ), (cMax : ℤ) - 1) ∈ configBoard L :=
      hAsub (RectTile.mem_cellsAt.mpr ⟨by omega, by omega, by omega, by omega⟩)
    rcases mem_configBoard.mp hk_mem with ⟨j, _, _, _⟩
    cases Fin.ext (by omega : k.val = j.val)
    have hkle : L k ≤ cMax := Finset.le_sup (Finset.mem_univ k); omega
  have hb2 : t.height ≤ cMax := by omega
  have hA_eq : t.cellsAt (r₀, c₀) =
      rectCells (i₀.val, (cMax : ℤ) - t.height) (i₁.val - i₀.val + 1) t.height := by
    rw [RectTile.cellsAt_def, hr₀_eq, hc₀_eq]; congr 1; omega
  obtain ⟨_, _, _, hBoardChild⟩ := configBoard_childUpdate hL hi₀_le_i₁ hflat hh hb2
  exact ⟨i₁, t.height, hi₀_le_i₁, hflat, hh, hb2, hA_eq, hA_eq ▸ hBoardChild⟩

/-- Exact geometric characterization of `children L`: for `L ≠ 0`, `L' ∈ children L` iff
`configBoard L'` is obtained from `configBoard L` by removing an axis-aligned rectangular tile `A`
inside `configBoard L` containing the rightmost-topmost surviving cell `topRightCell L hL`. -/
theorem mem_children_iff {m : ℕ} {L L' : Config m} (hL : L ≠ 0) :
    L' ∈ children L ↔
      ∃ A : Finset (ℤ × ℤ), IsAxisRect A ∧ topRightCell L hL ∈ A ∧
        A ⊆ configBoard L ∧ configBoard L' = configBoard L \ A := by
  constructor
  · intro hmem
    rw [children_def] at hmem
    split_ifs at hmem with h0
    · exact (hL h0).elim
    · rcases Finset.mem_image.mp hmem with ⟨⟨i₁, b⟩, hp, rfl⟩
      rcases Finset.mem_product.mp hp with ⟨hi, hb⟩
      rcases Finset.mem_filter.mp hi with ⟨_, hi₁, hflat⟩
      rcases Finset.mem_Icc.mp hb with ⟨hb1, hb2⟩
      obtain ⟨hRect, hp₀A, hsub, hBoard⟩ := configBoard_childUpdate hL hi₁ hflat hb1 hb2
      exact ⟨_, hRect, hp₀A, hsub, hBoard⟩
  · rintro ⟨A, hRect, hp₀A, hAsub, hBoard⟩
    obtain ⟨i₁, b, hi₁, hflat, hb1, hb2, _, hBoardChild⟩ :=
      exists_childParams_of_validTile hL hRect hp₀A hAsub
    have hL'_eq : L' = childUpdate L (topRightRow L hL) i₁ b :=
      configBoard_inj.mp (hBoard.trans hBoardChild.symm)
    rw [hL'_eq, children_def]
    split_ifs with h0
    · exact (hL h0).elim
    · exact Finset.mem_image.mpr ⟨(i₁, b), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hi₁, hflat⟩,
         Finset.mem_Icc.mpr ⟨hb1, hb2⟩⟩, rfl⟩

/-- Base case of the configuration recurrence: `F([0, ..., 0]) = 1`. -/
@[simp]
theorem configTilingCount_zero (m : ℕ) : configTilingCount (0 : Config m) = 1 := by
  exact card_rectTilings_of_eq_empty (configBoard_zero m)

/-- Dynamic programming recurrence for left-justified configurations: for every nonzero
configuration `L`, `configTilingCount L = ∑ L' ∈ children L, configTilingCount L'`. -/
theorem configTilingCount_eq_sum_children {m : ℕ} {L : Config m} (hL : L ≠ 0) :
    configTilingCount L = ∑ L' ∈ children L, configTilingCount L' := by
  rw [configTilingCount_def, card_rectTilings_eq_sum_validTilesContaining
    (topRightCell_mem_configBoard hL)]; symm
  refine Finset.sum_bij (fun L' _ ↦ configBoard L \ configBoard L')
    (fun L' hL' ↦ ?_) (fun L₁ hL₁ L₂ hL₂ hEq ↦ ?_) (fun A hA ↦ ?_) (fun L' hL' ↦ ?_)
  · rcases (mem_children_iff hL).mp hL' with ⟨A, hRect, hp₀A, hAsub, hBoard⟩
    rw [hBoard, Finset.sdiff_sdiff_eq_self hAsub, validTilesContaining, Finset.mem_filter,
      Finset.mem_powerset]
    exact ⟨hAsub, hRect, hp₀A⟩
  · rcases (mem_children_iff hL).mp hL₁ with ⟨A₁, _, _, hA₁sub, hBoard₁⟩
    rcases (mem_children_iff hL).mp hL₂ with ⟨A₂, _, _, hA₂sub, hBoard₂⟩
    refine configBoard_inj.mp ?_
    calc configBoard L₁
      _ = configBoard L \ (configBoard L \ configBoard L₁) := by
        rw [hBoard₁, Finset.sdiff_sdiff_eq_self hA₁sub]
      _ = configBoard L \ (configBoard L \ configBoard L₂) := by rw [hEq]
      _ = configBoard L₂ := by rw [hBoard₂, Finset.sdiff_sdiff_eq_self hA₂sub]
  · rw [validTilesContaining, Finset.mem_filter, Finset.mem_powerset] at hA
    rcases hA with ⟨hAsub, hRect, hp₀A⟩
    obtain ⟨i₁, b, _, _, _, _, _, hBoardChild⟩ :=
      exists_childParams_of_validTile hL hRect hp₀A hAsub
    let L' := childUpdate L (topRightRow L hL) i₁ b
    refine ⟨L', (mem_children_iff hL).mpr ⟨A, hRect, hp₀A, hAsub, hBoardChild⟩, ?_⟩
    rw [hBoardChild, Finset.sdiff_sdiff_eq_self hAsub]
  · rcases (mem_children_iff hL).mp hL' with ⟨A, _, _, hAsub, hBoard⟩
    rw [configTilingCount_def, hBoard, Finset.sdiff_sdiff_eq_self hAsub]

/-- Evaluating `configTilingCount` on the constant vector `[n, ..., n]` recovers `a(m, n)`. -/
theorem tilingCount_eq_configTilingCount (m n : ℕ) :
    tilingCount m n = configTilingCount (fun _ : Fin m ↦ n) := by
  rw [tilingCount_def, gridTilings_def, configTilingCount_def, configBoard_const]

end Configurations

end Papers.arxiv_2606_05439
