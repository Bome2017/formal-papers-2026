module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mubin Shaikh, "Rationality and
   Quasipolynomiality of Restricted Rectangle Partitions", arXiv:2609.13305v1,
   https://arxiv.org/abs/2609.13305v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BoardTiling.RectTiling
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Set.Finite.Range

/-!
# Restricted Rectangle Partitions and Two-Bar Slab Tilings

Combinatorial foundations for restricted rectangle partitions of a `2 × n` integer rectangle into
bar tiles of sizes `1 × j` (with `1 ≤ j ≤ k` and rotations allowed), deduplicated by bar-length
multisets and multiplicity vectors in `ℕ^k`, together with the two-bar horizontal slab extension
and coordinatewise upward closure within each parity slice.

## Main declarations

- `Papers.arxiv_2609_13305.barTileSet`, `Papers.arxiv_2609_13305.tilingMultiset`,
  `Papers.arxiv_2609_13305.IsFeasibleBarMultiset`,
  `Papers.arxiv_2609_13305.feasibleBarMultisets`,
  `Papers.arxiv_2609_13305.rectPartCount`: allowed `1 × j` and `j × 1` bar tiles (`1 ≤ j ≤ k`),
  part-size multisets of exact rectangle tilings of `rectBoard n 2`, transpose symmetry with
  `rectBoard 2 n`, finiteness of feasible bar multisets, and the counting function `f_k(n)` with
  `f_k(0) = 1` and `f_1(n) = 1`.
- `Papers.arxiv_2609_13305.barWeights`, `Papers.arxiv_2609_13305.barArea`,
  `Papers.arxiv_2609_13305.multisetOfVec`, `Papers.arxiv_2609_13305.vecOfMultiset`,
  `Papers.arxiv_2609_13305.feasibleVecs`, `Papers.arxiv_2609_13305.feasibleVecsOfWidth`,
  `Papers.arxiv_2609_13305.feasibleBarMultisetsEquivVecs`,
  `Papers.arxiv_2609_13305.rectPartCount_eq_card_feasibleVecsOfWidth`: multiplicity vectors in
  `Fin k → ℕ`, weighted bar area `∑_{j=1}^k j m_j`, inverse correspondences with bounded bar
  multisets, feasible multiplicity vectors `ℱ_k`, and the bijection between feasible multisets and
  feasible multiplicity vectors of area `2n`.
- `Papers.arxiv_2609_13305.slabAdd_mem_feasibleVecs`,
  `Papers.arxiv_2609_13305.vecParity`, `Papers.arxiv_2609_13305.vecHalf`,
  `Papers.arxiv_2609_13305.evenParityVecs`, `Papers.arxiv_2609_13305.parityHalfArea`,
  `Papers.arxiv_2609_13305.paritySlice`,
  `Papers.arxiv_2609_13305.isUpperSet_paritySlice`,
  `Papers.arxiv_2609_13305.paritySlice_zero_eq_univ`: two-bar horizontal slab extension
  `m ∈ ℱ_k → m + 2 e_i ∈ ℱ_k`, unique `ε + 2 u` parity decomposition, even-area parity classes
  `E_k`, half-areas `b_ε`, and upward closure of every parity slice `U_ε`.
- `Papers.arxiv_2609_13305.singleton_two_mem_feasibleBarMultisets`,
  `Papers.arxiv_2609_13305.pair_one_mem_feasibleBarMultisets`,
  `Papers.arxiv_2609_13305.rectPartCount_two_one`,
  `Papers.arxiv_2609_13305.vec_three_zero_one_mem_feasibleVecs`,
  `Papers.arxiv_2609_13305.vec_one_zero_one_notMem_feasibleVecs`: concrete witnesses verifying
  vertical `1 × 2` domino tilings (`f_2(1) = 2`) and non-reversibility of two-bar slab removal at
  `k = 3`.

## Source correspondence

Source file: `rectangle_partition_quasipolynomial.tex`
(Mubin Shaikh, *Rationality and Quasipolynomiality of Restricted Rectangle Partitions*,
`arXiv:2609.13305v1`):
- Section 1, lines 30–37: `Papers.arxiv_2609_13305.barTileSet`,
  `Papers.arxiv_2609_13305.tilingMultiset`,
  `Papers.arxiv_2609_13305.IsFeasibleBarMultiset`,
  `Papers.arxiv_2609_13305.isFeasibleBarMultiset_iff_rectBoard_two`,
  `Papers.arxiv_2609_13305.feasibleBarMultisets`,
  `Papers.arxiv_2609_13305.rectPartCount`,
  `Papers.arxiv_2609_13305.rectPartCount_zero`,
  `Papers.arxiv_2609_13305.singleton_two_mem_feasibleBarMultisets`,
  `Papers.arxiv_2609_13305.pair_one_mem_feasibleBarMultisets`,
  `Papers.arxiv_2609_13305.rectPartCount_two_one`.
- Section 3, lines 120–126 and 161–163: `Papers.arxiv_2609_13305.barWeights`,
  `Papers.arxiv_2609_13305.barArea`, `Papers.arxiv_2609_13305.multisetOfVec`,
  `Papers.arxiv_2609_13305.vecOfMultiset`, `Papers.arxiv_2609_13305.feasibleVecs`,
  `Papers.arxiv_2609_13305.feasibleVecsOfWidth`,
  `Papers.arxiv_2609_13305.feasibleBarMultisetsEquivVecs`,
  `Papers.arxiv_2609_13305.rectPartCount_eq_card_feasibleVecsOfWidth`.
- Section 3, `\label{eq:slab}` (lines 127–150):
  `Papers.arxiv_2609_13305.slabAdd_mem_feasibleVecs`,
  `Papers.arxiv_2609_13305.vec_three_zero_one_mem_feasibleVecs`,
  `Papers.arxiv_2609_13305.vec_one_zero_one_notMem_feasibleVecs`,
  `Papers.arxiv_2609_13305.vecParity`, `Papers.arxiv_2609_13305.vecHalf`,
  `Papers.arxiv_2609_13305.eq_vecParity_add_two_smul_vecHalf`,
  `Papers.arxiv_2609_13305.evenParityVecs`,
  `Papers.arxiv_2609_13305.vecParity_mem_evenParityVecs_of_mem_feasibleVecs`,
  `Papers.arxiv_2609_13305.parityHalfArea`, `Papers.arxiv_2609_13305.paritySlice`,
  `Papers.arxiv_2609_13305.isUpperSet_paritySlice`,
  `Papers.arxiv_2609_13305.paritySlice_zero_eq_univ`,
  `Papers.arxiv_2609_13305.two_smul_mem_feasibleVecs`.
- Section 4, line 186 (`f_1(n) = 1`): `Papers.arxiv_2609_13305.rectPartCount_one`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2609_13305

/-! ### Allowed Bar Tiles, Feasible Bar Multisets, and Rectangle Partition Counts -/

section BarTilesAndMultisets

/-- Allowed integer rectangle bar tiles of sizes `j × 1` or `1 × j` with `1 ≤ j ≤ k`. -/
def barTileSet (k : ℕ) : Set Combinatorics.Grid.RectTile :=
  {t : Combinatorics.Grid.RectTile | (t.height = 1 ∧ t.width ≤ k) ∨ (t.width = 1 ∧ t.height ≤ k)}

/-- Definitional unfolding of `Papers.arxiv_2609_13305.barTileSet`. -/
theorem barTileSet_def (k : ℕ) :
    barTileSet k =
      {t : Combinatorics.Grid.RectTile |
        (t.height = 1 ∧ t.width ≤ k) ∨ (t.width = 1 ∧ t.height ≤ k)} :=
  rfl

@[simp, grind =]
theorem mem_barTileSet_iff {k : ℕ} {t : Combinatorics.Grid.RectTile} :
    t ∈ barTileSet k ↔ (t.height = 1 ∧ t.width ≤ k) ∨ (t.width = 1 ∧ t.height ≤ k) :=
  Iff.rfl

/-- Allowed bar tiles are invariant under `90°` coordinate transposition. -/
theorem swap_mem_barTileSet_iff {k : ℕ} {t : Combinatorics.Grid.RectTile} :
    t.swap ∈ barTileSet k ↔ t ∈ barTileSet k := by
  simp only [mem_barTileSet_iff, Combinatorics.Grid.RectTile.swap_height,
    Combinatorics.Grid.RectTile.swap_width]
  exact or_comm

/-- The allowed bar tile set `barTileSet k` is monotone in the length bound `k`. -/
theorem barTileSet_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : barTileSet k₁ ⊆ barTileSet k₂ := by
  intro t ht
  rcases mem_barTileSet_iff.mp ht with ⟨hh, hw⟩ | ⟨hw, hh⟩
  · exact mem_barTileSet_iff.mpr (Or.inl ⟨hh, hw.trans hk⟩)
  · exact mem_barTileSet_iff.mpr (Or.inr ⟨hw, hh.trans hk⟩)

/-- Characterization of `barTileSet k` by an explicit bar length `j` with `1 ≤ j ≤ k`. -/
theorem mem_barTileSet_iff_exists_len {k : ℕ} {t : Combinatorics.Grid.RectTile} :
    t ∈ barTileSet k ↔
      ∃ j, 1 ≤ j ∧ j ≤ k ∧ ((t.width = j ∧ t.height = 1) ∨ (t.width = 1 ∧ t.height = j)) := by
  rw [mem_barTileSet_iff]
  constructor
  · rintro (⟨hh, hw⟩ | ⟨hw, hh⟩)
    · exact ⟨t.width, t.width_pos, hw, Or.inl ⟨rfl, hh⟩⟩
    · exact ⟨t.height, t.height_pos, hh, Or.inr ⟨hw, rfl⟩⟩
  · rintro ⟨j, _, hjk, ⟨hw, hh⟩ | ⟨hw, hh⟩⟩
    · exact Or.inl ⟨hh, hw ▸ hjk⟩
    · exact Or.inr ⟨hw, hh ▸ hjk⟩

/-- Every lattice translate of a tile in `barTileSet k` has cell cardinality in `[1, k]`. -/
theorem card_cellsAt_mem_Icc_of_mem_barTileSet {k : ℕ} {t : Combinatorics.Grid.RectTile}
    (ht : t ∈ barTileSet k) (v : ℤ × ℤ) : 1 ≤ #(t.cellsAt v) ∧ #(t.cellsAt v) ≤ k := by
  rw [Combinatorics.Grid.RectTile.card_cellsAt]
  rcases mem_barTileSet_iff_exists_len.mp ht with ⟨j, hj₁, hjk, ⟨hw, hh⟩ | ⟨hw, hh⟩⟩
  · rw [hw, hh, Nat.mul_one]
    exact ⟨hj₁, hjk⟩
  · rw [hw, hh, Nat.one_mul]
    exact ⟨hj₁, hjk⟩

/-- Multiset of cell cardinalities (bar lengths) of the parts in a partition of `rectBoard n 2`. -/
def tilingMultiset {n : ℕ} (P : Finpartition (Combinatorics.Grid.rectBoard n 2)) : Multiset ℕ :=
  P.parts.val.map Finset.card

/-- Definitional unfolding of `Papers.arxiv_2609_13305.tilingMultiset`. -/
theorem tilingMultiset_def {n : ℕ} (P : Finpartition (Combinatorics.Grid.rectBoard n 2)) :
    tilingMultiset P = P.parts.val.map Finset.card :=
  rfl

/-- The bar lengths in any partition of `rectBoard n 2` sum to the board area `2 * n`. -/
@[simp]
theorem sum_tilingMultiset {n : ℕ} (P : Finpartition (Combinatorics.Grid.rectBoard n 2)) :
    (tilingMultiset P).sum = 2 * n := by
  rw [tilingMultiset_def, ← Finset.sum_eq_multiset_sum, P.sum_card_parts,
    Combinatorics.Grid.card_rectBoard, Nat.mul_comm]

/-- In an exact rectangle tiling of `rectBoard n 2` by `barTileSet k`, every part size lies in
`[1, k]`. -/
theorem mem_tilingMultiset_bounds {k n : ℕ}
    {P : Finpartition (Combinatorics.Grid.rectBoard n 2)}
    (hP : P.IsRectTiling (barTileSet k)) : ∀ j ∈ tilingMultiset P, 1 ≤ j ∧ j ≤ k := by
  intro j hj
  rw [tilingMultiset_def, Multiset.mem_map] at hj
  rcases hj with ⟨part, hpart, rfl⟩
  rcases Finpartition.isRectTiling_iff.mp hP part hpart with ⟨t, ht, v, rfl⟩
  exact card_cellsAt_mem_Icc_of_mem_barTileSet ht v

/-- A multiset `M` of bar lengths is feasible for `(k, n)` if it arises as `tilingMultiset P` for
some exact rectangle tiling `P` of `rectBoard n 2` by `barTileSet k`. -/
def IsFeasibleBarMultiset (k n : ℕ) (M : Multiset ℕ) : Prop :=
  ∃ P : Finpartition (Combinatorics.Grid.rectBoard n 2),
    P.IsRectTiling (barTileSet k) ∧ tilingMultiset P = M

/-- Definitional unfolding of `Papers.arxiv_2609_13305.IsFeasibleBarMultiset`. -/
theorem isFeasibleBarMultiset_def (k n : ℕ) (M : Multiset ℕ) :
    IsFeasibleBarMultiset k n M =
      ∃ P : Finpartition (Combinatorics.Grid.rectBoard n 2),
        P.IsRectTiling (barTileSet k) ∧ tilingMultiset P = M :=
  rfl

@[simp, grind =]
theorem isFeasibleBarMultiset_iff {k n : ℕ} {M : Multiset ℕ} :
    IsFeasibleBarMultiset k n M ↔
      ∃ P : Finpartition (Combinatorics.Grid.rectBoard n 2),
        P.IsRectTiling (barTileSet k) ∧ tilingMultiset P = M :=
  Iff.rfl

/-- Every feasible bar multiset for `rectBoard n 2` has total sum `2 * n`. -/
theorem IsFeasibleBarMultiset.sum_eq {k n : ℕ} {M : Multiset ℕ}
    (h : IsFeasibleBarMultiset k n M) : M.sum = 2 * n := by
  rcases isFeasibleBarMultiset_iff.mp h with ⟨P, _, rfl⟩
  exact sum_tilingMultiset P

/-- Every element of a feasible bar multiset for `(k, n)` lies between `1` and `k`. -/
theorem IsFeasibleBarMultiset.mem_bounds {k n : ℕ} {M : Multiset ℕ}
    (h : IsFeasibleBarMultiset k n M) : ∀ j ∈ M, 1 ≤ j ∧ j ≤ k := by
  rcases isFeasibleBarMultiset_iff.mp h with ⟨P, hP, rfl⟩
  exact mem_tilingMultiset_bounds hP

/-- Feasibility of a bar multiset is monotone in the maximum allowed bar length `k`. -/
theorem IsFeasibleBarMultiset.mono_left {k₁ k₂ n : ℕ} {M : Multiset ℕ} (hk : k₁ ≤ k₂)
    (h : IsFeasibleBarMultiset k₁ n M) : IsFeasibleBarMultiset k₂ n M := by
  rcases isFeasibleBarMultiset_iff.mp h with ⟨P, hP, rfl⟩
  exact ⟨P, hP.mono (barTileSet_mono hk), rfl⟩

private def swapFinsetOrderIso : Finset (ℤ × ℤ) ≃o Finset (ℤ × ℤ) where
  toFun s := s.map ⟨Prod.swap, Prod.swap_injective⟩
  invFun s := s.map ⟨Prod.swap, Prod.swap_injective⟩
  left_inv s := by
    ext ⟨x, y⟩
    simp
  right_inv s := by
    ext ⟨x, y⟩
    simp
  map_rel_iff' {s₁ s₂} := by
    change s₁.map ⟨Prod.swap, Prod.swap_injective⟩ ⊆ s₂.map ⟨Prod.swap, Prod.swap_injective⟩ ↔
      s₁ ⊆ s₂
    exact Finset.map_subset_map

private lemma swapFinsetOrderIso_cellsAt (t : Combinatorics.Grid.RectTile) (v : ℤ × ℤ) :
    swapFinsetOrderIso (t.cellsAt v) = t.swap.cellsAt v.swap := by
  ext ⟨x, y⟩
  simp only [swapFinsetOrderIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk, Finset.mem_map,
    Function.Embedding.coeFn_mk, Combinatorics.Grid.RectTile.mem_cellsAt,
    Combinatorics.Grid.RectTile.swap_width, Combinatorics.Grid.RectTile.swap_height,
    Prod.fst_swap, Prod.snd_swap, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  refine ⟨?_, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨y, x, ⟨h3, h4, h1, h2⟩, rfl, rfl⟩⟩
  rintro ⟨x₀, y₀, ⟨h1, h2, h3, h4⟩, rfl, rfl⟩
  exact ⟨h3, h4, h1, h2⟩

private lemma swapFinsetOrderIso_rectBoard (W H : ℕ) :
    swapFinsetOrderIso (Combinatorics.Grid.rectBoard W H) = Combinatorics.Grid.rectBoard H W := by
  ext ⟨x, y⟩
  simp only [swapFinsetOrderIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk, Finset.mem_map,
    Function.Embedding.coeFn_mk, Combinatorics.Grid.mem_rectBoard, Prod.exists,
    Prod.swap_prod_mk, Prod.mk.injEq]
  refine ⟨?_, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨y, x, ⟨h3, h4, h1, h2⟩, rfl, rfl⟩⟩
  rintro ⟨x₀, y₀, ⟨h1, h2, h3, h4⟩, rfl, rfl⟩
  exact ⟨h3, h4, h1, h2⟩

private lemma card_swapFinsetOrderIso (s : Finset (ℤ × ℤ)) :
    #(swapFinsetOrderIso s) = #s :=
  Finset.card_map _

private lemma exists_rectTiling_swap {k W H : ℕ} {M : Multiset ℕ}
    (h : ∃ P : Finpartition (Combinatorics.Grid.rectBoard W H),
      P.IsRectTiling (barTileSet k) ∧ P.parts.val.map Finset.card = M) :
    ∃ P : Finpartition (Combinatorics.Grid.rectBoard H W),
      P.IsRectTiling (barTileSet k) ∧ P.parts.val.map Finset.card = M := by
  rcases h with ⟨P, hP, rfl⟩
  refine ⟨(P.map swapFinsetOrderIso).copy (swapFinsetOrderIso_rectBoard W H),
    Finpartition.isRectTiling_iff.mpr fun part hpart ↦ ?_, ?_⟩
  · change part ∈ P.parts.map swapFinsetOrderIso.toEmbedding at hpart
    rcases Finset.mem_map.mp hpart with ⟨part₀, hpart₀, rfl⟩
    rcases Finpartition.isRectTiling_iff.mp hP part₀ hpart₀ with ⟨t, ht, v, rfl⟩
    exact ⟨t.swap, swap_mem_barTileSet_iff.mpr ht, v.swap, swapFinsetOrderIso_cellsAt t v⟩
  · change ((P.parts.map swapFinsetOrderIso.toEmbedding).val).map Finset.card =
      P.parts.val.map Finset.card
    rw [Finset.map_val, Multiset.map_map]
    congr 1
    ext s
    exact card_swapFinsetOrderIso s

/-- Transpose symmetry between `rectBoard n 2` (width `n`, height `2`) and `rectBoard 2 n`
(width `2`, height `n`) via `Prod.swap` and rotation invariance of `barTileSet k`. -/
theorem isFeasibleBarMultiset_iff_rectBoard_two {k n : ℕ} {M : Multiset ℕ} :
    IsFeasibleBarMultiset k n M ↔
      ∃ P : Finpartition (Combinatorics.Grid.rectBoard 2 n),
        P.IsRectTiling (barTileSet k) ∧ P.parts.val.map Finset.card = M := by
  simp only [isFeasibleBarMultiset_iff, tilingMultiset_def]
  exact ⟨exists_rectTiling_swap, exists_rectTiling_swap⟩

/-- The set of feasible bar multisets for `(k, n)` is finite. -/
theorem finite_setOf_isFeasibleBarMultiset (k n : ℕ) :
    {M : Multiset ℕ | IsFeasibleBarMultiset k n M}.Finite := by
  refine (Set.finite_range (tilingMultiset (n := n))).subset ?_
  rintro M ⟨P, _, rfl⟩
  exact ⟨P, rfl⟩

/-- Finite set of all feasible bar-length multisets tiling `rectBoard n 2` using `barTileSet k`. -/
noncomputable def feasibleBarMultisets (k n : ℕ) : Finset (Multiset ℕ) :=
  (finite_setOf_isFeasibleBarMultiset k n).toFinset

/-- Definitional unfolding of `Papers.arxiv_2609_13305.feasibleBarMultisets`. -/
theorem feasibleBarMultisets_def (k n : ℕ) :
    feasibleBarMultisets k n = (finite_setOf_isFeasibleBarMultiset k n).toFinset :=
  rfl

@[simp, grind =]
theorem mem_feasibleBarMultisets_iff {k n : ℕ} {M : Multiset ℕ} :
    M ∈ feasibleBarMultisets k n ↔ IsFeasibleBarMultiset k n M := by
  simp [feasibleBarMultisets_def]

/-- Number `f_k(n)` of distinct multisets of bars from `barTileSet k` tiling a `2 × n` rectangle. -/
noncomputable def rectPartCount (k n : ℕ) : ℕ :=
  #(feasibleBarMultisets k n)

/-- Definitional unfolding of `Papers.arxiv_2609_13305.rectPartCount`. -/
theorem rectPartCount_def (k n : ℕ) :
    rectPartCount k n = #(feasibleBarMultisets k n) :=
  rfl

private lemma feasibleBarMultisets_zero_eq (k : ℕ) :
    feasibleBarMultisets k 0 = {0} := by
  ext M
  rw [mem_feasibleBarMultisets_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨P, _, rfl⟩
    have hle := P.card_parts_le_card
    rw [Combinatorics.Grid.card_rectBoard, Nat.zero_mul] at hle
    have hempty : P.parts = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
    simp [tilingMultiset_def, hempty]
  · rintro rfl
    let P₀ : Finpartition (Combinatorics.Grid.rectBoard 0 2) :=
      (Finpartition.empty (Finset (ℤ × ℤ))).copy (Combinatorics.Grid.rectBoard_zero_left 2).symm
    refine ⟨P₀, Finpartition.isRectTiling_iff.mpr fun part hpart ↦ ?_, ?_⟩
    · simp [P₀] at hpart
    · simp [tilingMultiset_def, P₀]

/-- At width `n = 0`, the empty board `rectBoard 0 2 = ∅` has the unique empty tiling, giving
`f_k(0) = 1`. -/
@[simp]
theorem rectPartCount_zero (k : ℕ) : rectPartCount k 0 = 1 := by
  rw [rectPartCount_def, feasibleBarMultisets_zero_eq, Finset.card_singleton]

private lemma feasibleBarMultisets_one_eq (n : ℕ) :
    feasibleBarMultisets 1 n = {Multiset.replicate (2 * n) 1} := by
  ext M
  rw [mem_feasibleBarMultisets_iff, Finset.mem_singleton]
  constructor
  · intro h
    have hones : ∀ j ∈ M, j = 1 := fun j hj ↦ by
      have hb := h.mem_bounds j hj
      omega
    have hrep : M = Multiset.replicate (Multiset.card M) 1 := Multiset.eq_replicate.mpr ⟨rfl, hones⟩
    have hcard : Multiset.card M = 2 * n := by
      have hsum := h.sum_eq
      rw [hrep, Multiset.sum_replicate, nsmul_eq_mul, Nat.mul_one] at hsum
      exact hsum
    rw [hrep, hcard]
  · rintro rfl
    let t₁ : Combinatorics.Grid.RectTile := ⟨1, 1, Nat.one_pos, Nat.one_pos⟩
    have ht₁ : t₁ ∈ barTileSet 1 := mem_barTileSet_iff.mpr (Or.inl ⟨rfl, le_rfl⟩)
    let P : Finpartition (Combinatorics.Grid.rectBoard n 2) := ⊥
    refine ⟨P, Finpartition.isRectTiling_iff.mpr fun part hpart ↦ ?_, ?_⟩
    · rcases Finpartition.mem_bot_iff.mp hpart with ⟨a, _, rfl⟩
      refine ⟨t₁, ht₁, a, ?_⟩
      ext ⟨x, y⟩
      simp only [Finset.mem_singleton, Combinatorics.Grid.RectTile.mem_cellsAt, Prod.ext_iff]
      change (x = a.1 ∧ y = a.2) ↔ a.1 ≤ x ∧ x < a.1 + 1 ∧ a.2 ≤ y ∧ y < a.2 + 1
      omega
    · rw [tilingMultiset_def, Finpartition.parts_bot, Finset.map_val, Multiset.eq_replicate]
      refine ⟨?_, fun j hj ↦ ?_⟩
      · rw [Multiset.card_map, Multiset.card_map, Finset.card_val,
          Combinatorics.Grid.card_rectBoard, Nat.mul_comm]
      · rcases Multiset.mem_map.mp hj with ⟨s, hs, rfl⟩
        rcases Multiset.mem_map.mp hs with ⟨a, _, rfl⟩
        exact Finset.card_singleton a

/-- For `k = 1`, only `1 × 1` unit squares are allowed, so `2 * n` unit squares form the unique
feasible multiset and `f_1(n) = 1`. -/
@[simp]
theorem rectPartCount_one (n : ℕ) : rectPartCount 1 n = 1 := by
  rw [rectPartCount_def, feasibleBarMultisets_one_eq, Finset.card_singleton]

end BarTilesAndMultisets

/-! ### Multiplicity Vectors, Weighted Area, and Feasible Vector Sets -/

section MultiplicityVectors

/-- Positive integer bar-length weight vector `i ↦ i + 1` on `Fin k`. -/
def barWeights (k : ℕ) : Fin k → ℕ :=
  fun i ↦ i.val + 1

/-- Definitional unfolding of `Papers.arxiv_2609_13305.barWeights`. -/
theorem barWeights_def (k : ℕ) : barWeights k = fun i ↦ i.val + 1 :=
  rfl

@[simp, grind =]
theorem barWeights_apply (k : ℕ) (i : Fin k) : barWeights k i = i.val + 1 :=
  rfl

/-- Every coordinate of `barWeights k` is strictly positive. -/
theorem barWeights_pos (k : ℕ) (i : Fin k) : 0 < barWeights k i :=
  Nat.succ_pos i.val

/-- Total cell area `∑_{i : Fin k} (i + 1) * m i` of a bar multiplicity vector `m : Fin k → ℕ`. -/
def barArea {k : ℕ} (m : Fin k → ℕ) : ℕ :=
  ∑ i : Fin k, (i.val + 1) * m i

/-- Definitional unfolding of `Papers.arxiv_2609_13305.barArea`. -/
theorem barArea_def {k : ℕ} (m : Fin k → ℕ) :
    barArea m = ∑ i : Fin k, (i.val + 1) * m i :=
  rfl

@[simp]
theorem barArea_zero {k : ℕ} : barArea (0 : Fin k → ℕ) = 0 := by
  simp [barArea_def]

@[simp]
theorem barArea_add {k : ℕ} (m₁ m₂ : Fin k → ℕ) :
    barArea (m₁ + m₂) = barArea m₁ + barArea m₂ := by
  simp only [barArea_def, Pi.add_apply, Nat.mul_add, Finset.sum_add_distrib]

/-- `barArea` is homogeneous with respect to `ℕ`-scalar multiplication. -/
theorem barArea_smul {k : ℕ} (c : ℕ) (m : Fin k → ℕ) :
    barArea (c • m) = c * barArea m := by
  rw [barArea_def, barArea_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.smul_apply, nsmul_eq_mul]
  exact Nat.mul_left_comm (i.val + 1) c (m i)

@[simp]
theorem barArea_single {k : ℕ} (i : Fin k) (c : ℕ) :
    barArea (Pi.single i c) = (i.val + 1) * c := by
  rw [barArea_def, Fintype.sum_eq_single i]
  · simp
  · intro j hj
    simp [Pi.single_eq_of_ne hj]

/-- Bar-length multiset realizing a multiplicity vector `m : Fin k → ℕ`, containing `m i` copies
of bar length `i + 1` for each `i : Fin k`. -/
def multisetOfVec {k : ℕ} (m : Fin k → ℕ) : Multiset ℕ :=
  ∑ i : Fin k, Multiset.replicate (m i) (i.val + 1)

/-- Definitional unfolding of `Papers.arxiv_2609_13305.multisetOfVec`. -/
theorem multisetOfVec_def {k : ℕ} (m : Fin k → ℕ) :
    multisetOfVec m = ∑ i : Fin k, Multiset.replicate (m i) (i.val + 1) :=
  rfl

@[simp]
theorem multisetOfVec_zero {k : ℕ} : multisetOfVec (0 : Fin k → ℕ) = 0 := by
  simp [multisetOfVec_def]

@[simp]
theorem multisetOfVec_add {k : ℕ} (m₁ m₂ : Fin k → ℕ) :
    multisetOfVec (m₁ + m₂) = multisetOfVec m₁ + multisetOfVec m₂ := by
  simp only [multisetOfVec_def, Pi.add_apply, Multiset.replicate_add, Finset.sum_add_distrib]

private lemma multiset_nsmul_finset_sum {ι : Type*} (c : ℕ) (s : Finset ι) (f : ι → Multiset ℕ) :
    c • (∑ i ∈ s, f i) = ∑ i ∈ s, c • f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, nsmul_add, ih, Finset.sum_insert ha]

/-- `multisetOfVec` commutes with `ℕ`-scalar multiplication. -/
theorem multisetOfVec_smul {k : ℕ} (c : ℕ) (m : Fin k → ℕ) :
    multisetOfVec (c • m) = c • multisetOfVec m := by
  rw [multisetOfVec_def, multisetOfVec_def, multiset_nsmul_finset_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change Multiset.replicate (c * m i) (i.val + 1) = c • Multiset.replicate (m i) (i.val + 1)
  exact (Multiset.nsmul_replicate c (m i)).symm

@[simp]
theorem multisetOfVec_single {k : ℕ} (i : Fin k) (c : ℕ) :
    multisetOfVec (Pi.single i c) = Multiset.replicate c (i.val + 1) := by
  rw [multisetOfVec_def, Fintype.sum_eq_single i]
  · simp
  · intro j hj
    simp [Pi.single_eq_of_ne hj]

/-- Multiplicity vector in `Fin k → ℕ` recording the multiplicity of `i + 1` in `M : Multiset ℕ`. -/
def vecOfMultiset (k : ℕ) (M : Multiset ℕ) : Fin k → ℕ :=
  fun i ↦ M.count (i.val + 1)

/-- Definitional unfolding of `Papers.arxiv_2609_13305.vecOfMultiset`. -/
theorem vecOfMultiset_def (k : ℕ) (M : Multiset ℕ) :
    vecOfMultiset k M = fun i ↦ M.count (i.val + 1) :=
  rfl

@[simp, grind =]
theorem vecOfMultiset_apply (k : ℕ) (M : Multiset ℕ) (i : Fin k) :
    vecOfMultiset k M i = M.count (i.val + 1) :=
  rfl

@[simp]
theorem vecOfMultiset_multisetOfVec {k : ℕ} (m : Fin k → ℕ) :
    vecOfMultiset k (multisetOfVec m) = m := by
  ext j
  rw [vecOfMultiset_apply, multisetOfVec_def, Multiset.count_sum', Fintype.sum_eq_single j]
  · simp
  · intro i hij
    rw [Multiset.count_replicate]
    simp only [ite_eq_right_iff]
    intro hEq
    exact absurd (Fin.ext (by omega)) hij

/-- Reconstructing a multiset from its multiplicity vector `vecOfMultiset k M` recovers `M`
whenever all elements of `M` lie in `[1, k]`. -/
theorem multisetOfVec_vecOfMultiset {k : ℕ} {M : Multiset ℕ}
    (hM : ∀ j ∈ M, 1 ≤ j ∧ j ≤ k) : multisetOfVec (vecOfMultiset k M) = M := by
  ext a
  rw [multisetOfVec_def, Multiset.count_sum']
  by_cases ha : 1 ≤ a ∧ a ≤ k
  · let idx : Fin k := ⟨a - 1, by omega⟩
    have hidx : idx.val + 1 = a := by
      change a - 1 + 1 = a
      omega
    rw [Fintype.sum_eq_single idx]
    · simp [vecOfMultiset_apply, hidx]
    · intro i hi
      rw [Multiset.count_replicate]
      simp only [ite_eq_right_iff]
      intro hEq
      exact absurd (Fin.ext (show i.val = a - 1 by omega)) hi
  · have hnotMem : a ∉ M := fun hmem ↦ ha (hM a hmem)
    rw [Multiset.count_eq_zero_of_notMem hnotMem]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Multiset.count_replicate]
    simp only [ite_eq_right_iff]
    intro hEq
    exact absurd ⟨by omega, by have := i.isLt; omega⟩ ha

private lemma multiset_sum_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Multiset ℕ) :
    (∑ i ∈ s, f i).sum = ∑ i ∈ s, (f i).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.sum_add, ih, Finset.sum_insert ha]

@[simp]
theorem sum_multisetOfVec_eq_barArea {k : ℕ} (m : Fin k → ℕ) :
    (multisetOfVec m).sum = barArea m := by
  rw [multisetOfVec_def, multiset_sum_finset_sum, barArea_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Multiset.sum_replicate, Nat.nsmul_eq_mul, Nat.mul_comm]

/-- Encoding multiplicity vectors as bar multisets via `multisetOfVec` is injective. -/
theorem multisetOfVec_injective {k : ℕ} : Function.Injective (multisetOfVec (k := k)) :=
  Function.LeftInverse.injective vecOfMultiset_multisetOfVec

/-- Set `ℱ_k` of feasible bar multiplicity vectors `m : Fin k → ℕ` whose associated bar multiset
tiles `rectBoard n 2` for some width `n : ℕ`. -/
def feasibleVecs (k : ℕ) : Set (Fin k → ℕ) :=
  {m : Fin k → ℕ | ∃ n : ℕ, IsFeasibleBarMultiset k n (multisetOfVec m)}

/-- Definitional unfolding of `Papers.arxiv_2609_13305.feasibleVecs`. -/
theorem feasibleVecs_def (k : ℕ) :
    feasibleVecs k = {m : Fin k → ℕ | ∃ n : ℕ, IsFeasibleBarMultiset k n (multisetOfVec m)} :=
  rfl

@[simp, grind =]
theorem mem_feasibleVecs_iff {k : ℕ} {m : Fin k → ℕ} :
    m ∈ feasibleVecs k ↔ ∃ n : ℕ, IsFeasibleBarMultiset k n (multisetOfVec m) :=
  Iff.rfl

/-- A multiplicity vector `m` is feasible iff its weighted area `barArea m` is even and its bar
multiset tiles `rectBoard (barArea m / 2) 2`. -/
theorem mem_feasibleVecs_iff_even_and_half {k : ℕ} {m : Fin k → ℕ} :
    m ∈ feasibleVecs k ↔
      Even (barArea m) ∧ IsFeasibleBarMultiset k (barArea m / 2) (multisetOfVec m) := by
  rw [mem_feasibleVecs_iff]
  constructor
  · rintro ⟨n, hn⟩
    have harea : barArea m = 2 * n := by
      rw [← sum_multisetOfVec_eq_barArea, hn.sum_eq]
    refine ⟨⟨n, by omega⟩, ?_⟩
    have hdiv : barArea m / 2 = n := by omega
    rwa [hdiv]
  · rintro ⟨_, hn⟩
    exact ⟨barArea m / 2, hn⟩

/-- The zero multiplicity vector belongs to `feasibleVecs k` via the empty `2 × 0` board. -/
theorem zero_mem_feasibleVecs (k : ℕ) : (0 : Fin k → ℕ) ∈ feasibleVecs k := by
  rw [mem_feasibleVecs_iff]
  refine ⟨0, ?_⟩
  rw [multisetOfVec_zero, ← mem_feasibleBarMultisets_iff, feasibleBarMultisets_zero_eq]
  exact Finset.mem_singleton_self 0

private lemma feasibleVecs_and_barArea_eq_iff {k n : ℕ} {m : Fin k → ℕ} :
    (m ∈ feasibleVecs k ∧ barArea m = 2 * n) ↔ IsFeasibleBarMultiset k n (multisetOfVec m) := by
  constructor
  · rintro ⟨hm, harea⟩
    have h := (mem_feasibleVecs_iff_even_and_half.mp hm).2
    have hdiv : barArea m / 2 = n := by omega
    rwa [hdiv] at h
  · intro h
    refine ⟨⟨n, h⟩, ?_⟩
    rw [← sum_multisetOfVec_eq_barArea, h.sum_eq]

/-- The set of feasible multiplicity vectors of weighted area `2 * n` is finite. -/
theorem finite_setOf_feasibleVecs_barArea_eq (k n : ℕ) :
    {m : Fin k → ℕ | m ∈ feasibleVecs k ∧ barArea m = 2 * n}.Finite := by
  refine ((finite_setOf_isFeasibleBarMultiset k n).preimage
    multisetOfVec_injective.injOn).subset ?_
  intro m hm
  exact feasibleVecs_and_barArea_eq_iff.mp hm

/-- Finite set of feasible multiplicity vectors `m ∈ feasibleVecs k` of area `barArea m = 2 * n`. -/
noncomputable def feasibleVecsOfWidth (k n : ℕ) : Finset (Fin k → ℕ) :=
  (finite_setOf_feasibleVecs_barArea_eq k n).toFinset

/-- Definitional unfolding of `Papers.arxiv_2609_13305.feasibleVecsOfWidth`. -/
theorem feasibleVecsOfWidth_def (k n : ℕ) :
    feasibleVecsOfWidth k n = (finite_setOf_feasibleVecs_barArea_eq k n).toFinset :=
  rfl

@[simp, grind =]
theorem mem_feasibleVecsOfWidth_iff {k n : ℕ} {m : Fin k → ℕ} :
    m ∈ feasibleVecsOfWidth k n ↔ m ∈ feasibleVecs k ∧ barArea m = 2 * n := by
  simp [feasibleVecsOfWidth_def]

/-- Membership in `feasibleVecsOfWidth k n` is equivalent to `multisetOfVec m` tiling
`rectBoard n 2`. -/
theorem mem_feasibleVecsOfWidth_iff_isFeasibleBarMultiset {k n : ℕ} {m : Fin k → ℕ} :
    m ∈ feasibleVecsOfWidth k n ↔ IsFeasibleBarMultiset k n (multisetOfVec m) := by
  rw [mem_feasibleVecsOfWidth_iff, feasibleVecs_and_barArea_eq_iff]

/-- Explicit bijection between feasible bar multisets for `(k, n)` and feasible multiplicity
vectors of area `2 * n`. -/
noncomputable def feasibleBarMultisetsEquivVecs (k n : ℕ) :
    feasibleBarMultisets k n ≃ feasibleVecsOfWidth k n where
  toFun M :=
    ⟨vecOfMultiset k M.1, by
      have hM : IsFeasibleBarMultiset k n M.1 := mem_feasibleBarMultisets_iff.mp M.2
      rw [mem_feasibleVecsOfWidth_iff_isFeasibleBarMultiset,
        multisetOfVec_vecOfMultiset hM.mem_bounds]
      exact hM⟩
  invFun m :=
    ⟨multisetOfVec m.1,
      mem_feasibleBarMultisets_iff.mpr
        (mem_feasibleVecsOfWidth_iff_isFeasibleBarMultiset.mp m.2)⟩
  left_inv M :=
    Subtype.ext (multisetOfVec_vecOfMultiset (mem_feasibleBarMultisets_iff.mp M.2).mem_bounds)
  right_inv m := Subtype.ext (vecOfMultiset_multisetOfVec m.1)

@[simp]
theorem feasibleBarMultisetsEquivVecs_apply_coe {k n : ℕ} (M : feasibleBarMultisets k n) :
    (feasibleBarMultisetsEquivVecs k n M : Fin k → ℕ) = vecOfMultiset k M.1 :=
  rfl

@[simp]
theorem feasibleBarMultisetsEquivVecs_symm_apply_coe {k n : ℕ} (m : feasibleVecsOfWidth k n) :
    ((feasibleBarMultisetsEquivVecs k n).symm m : Multiset ℕ) = multisetOfVec m.1 :=
  rfl

/-- Each feasible bar multiset for `(k, n)` is counted once by its unique multiplicity vector in
`feasibleVecsOfWidth k n`. -/
theorem rectPartCount_eq_card_feasibleVecsOfWidth (k n : ℕ) :
    rectPartCount k n = #(feasibleVecsOfWidth k n) := by
  rw [rectPartCount_def, ← Fintype.card_coe, ← Fintype.card_coe (feasibleVecsOfWidth k n)]
  exact Fintype.card_congr (feasibleBarMultisetsEquivVecs k n)

end MultiplicityVectors

/-! ### Two-Bar Slab Extension, Parity Decomposition, and Upward Closure -/

section SlabAndParity

/-- Appending a `2 × (i + 1)` slab tiled by two horizontal `(i + 1) × 1` bars to the right of any
witnessing tiling of `rectBoard n 2` preserves feasibility (`m ∈ ℱ_k → m + 2 e_i ∈ ℱ_k`). -/
theorem slabAdd_mem_feasibleVecs {k : ℕ} {m : Fin k → ℕ} (hm : m ∈ feasibleVecs k) (i : Fin k) :
    m + 2 • Pi.single i 1 ∈ feasibleVecs k := by
  rcases mem_feasibleVecs_iff.mp hm with ⟨n, hn⟩
  rcases isFeasibleBarMultiset_iff.mp hn with ⟨P, hP, hPM⟩
  let j : ℕ := i.val + 1
  let t : Combinatorics.Grid.RectTile := ⟨j, 1, Nat.succ_pos i.val, Nat.one_pos⟩
  have ht : t ∈ barTileSet k :=
    mem_barTileSet_iff.mpr (Or.inl ⟨rfl, Nat.succ_le_of_lt i.isLt⟩)
  let b₀ : Finset (ℤ × ℤ) := t.cellsAt (n, 0)
  let b₁ : Finset (ℤ × ℤ) := t.cellsAt (n, 1)
  have hb₀ : b₀ ≠ ⊥ := (t.cellsAt_nonempty (n, 0)).ne_empty
  have hb₁ : b₁ ≠ ⊥ := (t.cellsAt_nonempty (n, 1)).ne_empty
  have hdisj₀ : Disjoint (Combinatorics.Grid.rectBoard n 2) b₀ := by
    rw [Finset.disjoint_left]
    intro p hpB hp₀
    rw [Combinatorics.Grid.mem_rectBoard] at hpB
    rw [Combinatorics.Grid.RectTile.mem_cellsAt] at hp₀
    omega
  have hdisj₁ : Disjoint (Combinatorics.Grid.rectBoard n 2 ⊔ b₀) b₁ := by
    rw [Finset.disjoint_left]
    intro p hpB₀ hp₁
    rw [Combinatorics.Grid.RectTile.mem_cellsAt] at hp₁
    rcases Finset.mem_union.mp hpB₀ with hpB | hp₀
    · rw [Combinatorics.Grid.mem_rectBoard] at hpB
      omega
    · rw [Combinatorics.Grid.RectTile.mem_cellsAt] at hp₀
      change (n : ℤ) ≤ p.1 ∧ p.1 < (n : ℤ) + (j : ℤ) ∧ 0 ≤ p.2 ∧ p.2 < 0 + 1 at hp₀
      change (n : ℤ) ≤ p.1 ∧ p.1 < (n : ℤ) + (j : ℤ) ∧ 1 ≤ p.2 ∧ p.2 < 1 + 1 at hp₁
      omega
  have hunion :
      (Combinatorics.Grid.rectBoard n 2 ⊔ b₀) ⊔ b₁ = Combinatorics.Grid.rectBoard (n + j) 2 := by
    ext ⟨x, y⟩
    simp only [Finset.mem_union, Combinatorics.Grid.mem_rectBoard,
      Combinatorics.Grid.RectTile.mem_cellsAt, b₀, b₁, Nat.cast_add]
    change ((0 ≤ x ∧ x < n ∧ 0 ≤ y ∧ y < 2) ∨
        ((n : ℤ) ≤ x ∧ x < (n : ℤ) + (j : ℤ) ∧ 0 ≤ y ∧ y < 0 + 1)) ∨
        ((n : ℤ) ≤ x ∧ x < (n : ℤ) + (j : ℤ) ∧ 1 ≤ y ∧ y < 1 + 1) ↔
      0 ≤ x ∧ x < (n : ℤ) + (j : ℤ) ∧ 0 ≤ y ∧ y < 2
    omega
  let P₁ : Finpartition (Combinatorics.Grid.rectBoard n 2 ⊔ b₀) := P.extend hb₀ hdisj₀ rfl
  let P₂ : Finpartition (Combinatorics.Grid.rectBoard (n + j) 2) := P₁.extend hb₁ hdisj₁ hunion
  refine mem_feasibleVecs_iff.mpr ⟨n + j, isFeasibleBarMultiset_iff.mpr ⟨P₂, ?_, ?_⟩⟩
  · refine Finpartition.isRectTiling_iff.mpr fun part hpart ↦ ?_
    change part ∈ insert b₁ (insert b₀ P.parts) at hpart
    rcases Finset.mem_insert.mp hpart with rfl | hpart₁
    · exact ⟨t, ht, (n, 1), rfl⟩
    · rcases Finset.mem_insert.mp hpart₁ with rfl | hpart₀
      · exact ⟨t, ht, (n, 0), rfl⟩
      · exact Finpartition.isRectTiling_iff.mp hP part hpart₀
  · have hb₀_notMem : b₀ ∉ P.parts := fun hmem ↦ hb₀ (hdisj₀.symm.eq_bot_of_le (P.le hmem))
    have hb₁_notMem : b₁ ∉ P₁.parts := fun hmem ↦ hb₁ (hdisj₁.symm.eq_bot_of_le (P₁.le hmem))
    have hval : P₂.parts.val = b₁ ::ₘ b₀ ::ₘ P.parts.val := by
      change (insert b₁ P₁.parts).val = b₁ ::ₘ b₀ ::ₘ P.parts.val
      rw [Finset.insert_val_of_notMem hb₁_notMem]
      change b₁ ::ₘ (insert b₀ P.parts).val = b₁ ::ₘ b₀ ::ₘ P.parts.val
      rw [Finset.insert_val_of_notMem hb₀_notMem]
    rw [tilingMultiset_def, hval, Multiset.map_cons, Multiset.map_cons, ← tilingMultiset_def, hPM]
    have hcard₀ : #b₀ = j := by simp [b₀, t]
    have hcard₁ : #b₁ = j := by simp [b₁, t]
    rw [hcard₁, hcard₀, multisetOfVec_add, multisetOfVec_smul, multisetOfVec_single]
    change j ::ₘ j ::ₘ multisetOfVec m = multisetOfVec m + 2 • Multiset.replicate 1 j
    rw [two_nsmul, Multiset.replicate_one, add_comm]
    simp

private lemma add_two_smul_single_mem_feasibleVecs {k : ℕ} {m : Fin k → ℕ}
    (hm : m ∈ feasibleVecs k) (i : Fin k) (c : ℕ) :
    m + 2 • Pi.single i c ∈ feasibleVecs k := by
  induction c with
  | zero => simpa using hm
  | succ c ih =>
    have hstep : m + 2 • Pi.single i (c + 1) = (m + 2 • Pi.single i c) + 2 • Pi.single i 1 := by
      ext r
      simp only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
      by_cases hr : r = i
      · subst hr
        simp [Nat.mul_add, Nat.add_assoc]
      · simp [Pi.single_eq_of_ne hr]
    rw [hstep]
    exact slabAdd_mem_feasibleVecs ih i

private lemma finset_sum_apply_nat {k : ℕ} (s : Finset (Fin k)) (f : Fin k → Fin k → ℕ)
    (r : Fin k) : (∑ i ∈ s, f i) r = ∑ i ∈ s, f i r := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Pi.add_apply, ih, Finset.sum_insert ha]

/-- Adding any even multiplicity vector `2 • d` preserves membership in `feasibleVecs k`. -/
theorem add_two_smul_mem_feasibleVecs {k : ℕ} {m : Fin k → ℕ} (hm : m ∈ feasibleVecs k)
    (d : Fin k → ℕ) : m + 2 • d ∈ feasibleVecs k := by
  have hsum : ∑ i : Fin k, Pi.single i (d i) = d := by
    ext r
    rw [finset_sum_apply_nat, Fintype.sum_eq_single r]
    · simp
    · intro j hj
      simp [Pi.single_eq_of_ne hj.symm]
  rw [← hsum]
  generalize (Finset.univ : Finset (Fin k)) = s
  induction s using Finset.induction_on with
  | empty => simpa using hm
  | insert i s hi ih =>
    let v₁ : Fin k → ℕ := 2 • Pi.single i (d i)
    let v₂ : Fin k → ℕ := 2 • ∑ x ∈ s, Pi.single x (d x)
    have hassoc : m + (v₁ + v₂) = (m + v₂) + v₁ := by
      rw [add_comm v₁ v₂, ← add_assoc]
    rw [Finset.sum_insert hi, nsmul_add, hassoc]
    exact add_two_smul_single_mem_feasibleVecs ih i (d i)

/-- Coordinatewise remainder vector `m i % 2` in `{0, 1}^k`. -/
def vecParity {k : ℕ} (m : Fin k → ℕ) : Fin k → ℕ :=
  fun i ↦ m i % 2

/-- Definitional unfolding of `Papers.arxiv_2609_13305.vecParity`. -/
theorem vecParity_def {k : ℕ} (m : Fin k → ℕ) : vecParity m = fun i ↦ m i % 2 :=
  rfl

@[simp, grind =]
theorem vecParity_apply {k : ℕ} (m : Fin k → ℕ) (i : Fin k) : vecParity m i = m i % 2 :=
  rfl

/-- Every coordinate of `vecParity m` is at most `1`. -/
theorem vecParity_le_one {k : ℕ} (m : Fin k → ℕ) (i : Fin k) : vecParity m i ≤ 1 := by
  rw [vecParity_apply]
  omega

/-- Coordinatewise quotient vector `m i / 2` in `ℕ^k`. -/
def vecHalf {k : ℕ} (m : Fin k → ℕ) : Fin k → ℕ :=
  fun i ↦ m i / 2

/-- Definitional unfolding of `Papers.arxiv_2609_13305.vecHalf`. -/
theorem vecHalf_def {k : ℕ} (m : Fin k → ℕ) : vecHalf m = fun i ↦ m i / 2 :=
  rfl

@[simp, grind =]
theorem vecHalf_apply {k : ℕ} (m : Fin k → ℕ) (i : Fin k) : vecHalf m i = m i / 2 :=
  rfl

/-- Decomposition of every multiplicity vector as `m = vecParity m + 2 • vecHalf m`. -/
theorem eq_vecParity_add_two_smul_vecHalf {k : ℕ} (m : Fin k → ℕ) :
    m = vecParity m + 2 • vecHalf m := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, vecParity_apply, vecHalf_apply]
  omega

/-- Uniqueness of the parity part in `ε + 2 • u` when `ε ∈ {0, 1}^k`. -/
theorem vecParity_add_two_smul {k : ℕ} {ε u : Fin k → ℕ} (hε : ∀ i, ε i ≤ 1) :
    vecParity (ε + 2 • u) = ε := by
  ext i
  have hi := hε i
  simp only [vecParity_apply, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
  omega

/-- Uniqueness of the quotient part in `ε + 2 • u` when `ε ∈ {0, 1}^k`. -/
theorem vecHalf_add_two_smul {k : ℕ} {ε u : Fin k → ℕ} (hε : ∀ i, ε i ≤ 1) :
    vecHalf (ε + 2 • u) = u := by
  ext i
  have hi := hε i
  simp only [vecHalf_apply, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
  omega

/-- Finite set `E_k` of `{0, 1}`-valued parity vectors of even weighted bar area. -/
def evenParityVecs (k : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic 1).filter (Even ∘ barArea)

/-- Definitional unfolding of `Papers.arxiv_2609_13305.evenParityVecs`. -/
theorem evenParityVecs_def (k : ℕ) :
    evenParityVecs k =
      (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic 1).filter (Even ∘ barArea) :=
  rfl

@[simp, grind =]
theorem mem_evenParityVecs_iff {k : ℕ} {ε : Fin k → ℕ} :
    ε ∈ evenParityVecs k ↔ (∀ i, ε i ≤ 1) ∧ Even (barArea ε) := by
  simp [evenParityVecs_def, Fintype.mem_piFinset]

/-- Every feasible multiplicity vector has parity vector in `evenParityVecs k`. -/
theorem vecParity_mem_evenParityVecs_of_mem_feasibleVecs {k : ℕ} {m : Fin k → ℕ}
    (hm : m ∈ feasibleVecs k) : vecParity m ∈ evenParityVecs k := by
  rw [mem_evenParityVecs_iff]
  refine ⟨vecParity_le_one m, ?_⟩
  rcases (mem_feasibleVecs_iff_even_and_half.mp hm).1 with ⟨r, hr⟩
  have hdecomp : barArea m = barArea (vecParity m) + 2 * barArea (vecHalf m) := by
    conv_lhs => rw [eq_vecParity_add_two_smul_vecHalf m]
    rw [barArea_add, barArea_smul]
  exact ⟨r - barArea (vecHalf m), by omega⟩

/-- Half-area `b_ε = barArea ε / 2` of a parity vector `ε : Fin k → ℕ`. -/
def parityHalfArea {k : ℕ} (ε : Fin k → ℕ) : ℕ :=
  barArea ε / 2

/-- Definitional unfolding of `Papers.arxiv_2609_13305.parityHalfArea`. -/
theorem parityHalfArea_def {k : ℕ} (ε : Fin k → ℕ) :
    parityHalfArea ε = barArea ε / 2 :=
  rfl

/-- For every `ε ∈ evenParityVecs k`, twice `parityHalfArea ε` equals `barArea ε` without
remainder. -/
theorem two_mul_parityHalfArea {k : ℕ} {ε : Fin k → ℕ} (hε : ε ∈ evenParityVecs k) :
    2 * parityHalfArea ε = barArea ε := by
  rcases (mem_evenParityVecs_iff.mp hε).2 with ⟨r, hr⟩
  rw [parityHalfArea_def, hr]
  omega

/-- Parity slice `U_ε = {u : Fin k → ℕ | ε + 2 • u ∈ feasibleVecs k}` of feasible half-vectors. -/
def paritySlice (k : ℕ) (ε : Fin k → ℕ) : Set (Fin k → ℕ) :=
  {u : Fin k → ℕ | ε + 2 • u ∈ feasibleVecs k}

/-- Definitional unfolding of `Papers.arxiv_2609_13305.paritySlice`. -/
theorem paritySlice_def (k : ℕ) (ε : Fin k → ℕ) :
    paritySlice k ε = {u : Fin k → ℕ | ε + 2 • u ∈ feasibleVecs k} :=
  rfl

@[simp, grind =]
theorem mem_paritySlice_iff {k : ℕ} {ε u : Fin k → ℕ} :
    u ∈ paritySlice k ε ↔ ε + 2 • u ∈ feasibleVecs k :=
  Iff.rfl

/-- Every parity slice `U_ε` is coordinatewise upward closed in `Fin k → ℕ`. -/
theorem isUpperSet_paritySlice (k : ℕ) (ε : Fin k → ℕ) : IsUpperSet (paritySlice k ε) := by
  intro u₁ u₂ hu hu₁
  rw [mem_paritySlice_iff] at hu₁ ⊢
  have hdiff : u₂ = u₁ + (u₂ - u₁) := by
    ext i
    exact (Nat.add_sub_of_le (hu i)).symm
  rw [hdiff, nsmul_add, ← add_assoc]
  exact add_two_smul_mem_feasibleVecs hu₁ (u₂ - u₁)

/-- Every doubled multiplicity vector `2 • u` is feasible (by placing matching horizontal bars in
both rows). -/
theorem two_smul_mem_feasibleVecs (k : ℕ) (u : Fin k → ℕ) : 2 • u ∈ feasibleVecs k := by
  simpa using add_two_smul_mem_feasibleVecs (zero_mem_feasibleVecs k) u

/-- The zero-parity slice `U_0` is the entire orthant `Fin k → ℕ`. -/
@[simp]
theorem paritySlice_zero_eq_univ (k : ℕ) : paritySlice k 0 = Set.univ := by
  ext u
  simp only [mem_paritySlice_iff, zero_add, Set.mem_univ, iff_true]
  exact two_smul_mem_feasibleVecs k u

/-- Characterization of `feasibleVecs k` via membership of `vecParity m` in `evenParityVecs k` and
`vecHalf m` in `paritySlice k (vecParity m)`. -/
theorem mem_feasibleVecs_iff_vecParity_and_vecHalf {k : ℕ} {m : Fin k → ℕ} :
    m ∈ feasibleVecs k ↔
      vecParity m ∈ evenParityVecs k ∧ vecHalf m ∈ paritySlice k (vecParity m) := by
  constructor
  · intro hm
    refine ⟨vecParity_mem_evenParityVecs_of_mem_feasibleVecs hm, ?_⟩
    rw [mem_paritySlice_iff, ← eq_vecParity_add_two_smul_vecHalf]
    exact hm
  · rintro ⟨_, hu⟩
    rw [mem_paritySlice_iff, ← eq_vecParity_add_two_smul_vecHalf] at hu
    exact hu

/-- For `ε ∈ evenParityVecs k`, the area of `ε + 2 • u` is `2 * (parityHalfArea ε + barArea u)`. -/
theorem barArea_add_two_smul_eq_two_mul {k : ℕ} {ε : Fin k → ℕ} (hε : ε ∈ evenParityVecs k)
    (u : Fin k → ℕ) : barArea (ε + 2 • u) = 2 * (parityHalfArea ε + barArea u) := by
  rw [barArea_add, barArea_smul, ← two_mul_parityHalfArea hε, Nat.mul_add]

end SlabAndParity

/-! ### Concrete Non-Degenerate Witnesses and Slab Removal Counterexample -/

section ConcreteWitnesses

/-- A single vertical `1 × 2` domino tiles `rectBoard 1 2`, witnessing
`{2} ∈ feasibleBarMultisets 2 1`. -/
theorem singleton_two_mem_feasibleBarMultisets :
    ({2} : Multiset ℕ) ∈ feasibleBarMultisets 2 1 := by
  rw [mem_feasibleBarMultisets_iff, isFeasibleBarMultiset_iff]
  let t₂ : Combinatorics.Grid.RectTile := ⟨1, 2, Nat.one_pos, by omega⟩
  have ht₂ : t₂ ∈ barTileSet 2 := mem_barTileSet_iff.mpr (Or.inr ⟨rfl, le_rfl⟩)
  have hzero : t₂.cellsAt (0, 0) = Combinatorics.Grid.rectBoard 1 2 := t₂.cellsAt_zero
  have hne : Combinatorics.Grid.rectBoard 1 2 ≠ ⊥ := by
    rw [← hzero]
    exact (t₂.cellsAt_nonempty (0, 0)).ne_empty
  refine ⟨Finpartition.indiscrete hne, Finpartition.isRectTiling_iff.mpr fun part hpart ↦ ?_, ?_⟩
  · rw [Finpartition.indiscrete_parts, Finset.mem_singleton] at hpart
    exact ⟨t₂, ht₂, (0, 0), hpart.trans hzero.symm⟩
  · rw [tilingMultiset_def, Finpartition.indiscrete_parts, Finset.singleton_val,
      Multiset.map_singleton, Combinatorics.Grid.card_rectBoard]

/-- Two `1 × 1` unit squares tile `rectBoard 1 2`, witnessing
`{1, 1} ∈ feasibleBarMultisets 2 1`. -/
theorem pair_one_mem_feasibleBarMultisets :
    ({1, 1} : Multiset ℕ) ∈ feasibleBarMultisets 2 1 := by
  rw [mem_feasibleBarMultisets_iff]
  refine IsFeasibleBarMultiset.mono_left (k₁ := 1) (by omega) ?_
  rw [← mem_feasibleBarMultisets_iff, feasibleBarMultisets_one_eq]
  exact Finset.mem_singleton_self _

/-- For `k = 2` and `n = 1`, both `{2}` (one vertical domino) and `{1, 1}` (two unit squares)
tile `rectBoard 1 2`, so `f_2(1) = 2`. -/
theorem rectPartCount_two_one : rectPartCount 2 1 = 2 := by
  have hEq : feasibleBarMultisets 2 1 = {({2} : Multiset ℕ), ({1, 1} : Multiset ℕ)} := by
    ext M
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hM
      have hfeas : IsFeasibleBarMultiset 2 1 M := mem_feasibleBarMultisets_iff.mp hM
      let m : Fin 2 → ℕ := vecOfMultiset 2 M
      have hm_eq : multisetOfVec m = M := multisetOfVec_vecOfMultiset hfeas.mem_bounds
      have harea : barArea m = 2 := by
        rw [← sum_multisetOfVec_eq_barArea, hm_eq, hfeas.sum_eq]
      rw [barArea_def, Fin.sum_univ_two] at harea
      change (0 + 1) * m 0 + (1 + 1) * m 1 = 2 at harea
      have hcases : (m 0 = 0 ∧ m 1 = 1) ∨ (m 0 = 2 ∧ m 1 = 0) := by omega
      rw [← hm_eq, multisetOfVec_def, Fin.sum_univ_two]
      rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · left
        rw [h0, h1]
        rfl
      · right
        rw [h0, h1]
        rfl
    · rintro (rfl | rfl)
      · exact singleton_two_mem_feasibleBarMultisets
      · exact pair_one_mem_feasibleBarMultisets
  rw [rectPartCount_def, hEq, Finset.card_pair]
  intro hcontra
  have hcard := congr_arg Multiset.card hcontra
  simp at hcard

/-- At `k = 3`, the multiplicity vector `![3, 0, 1]` is feasible on `rectBoard 3 2` by placing one
horizontal `3 × 1` bar along row `0` and three `1 × 1` squares along row `1`. -/
theorem vec_three_zero_one_mem_feasibleVecs : ![3, 0, 1] ∈ feasibleVecs 3 := by
  rw [mem_feasibleVecs_iff]
  let t₃ : Combinatorics.Grid.RectTile := ⟨3, 1, by omega, Nat.one_pos⟩
  let t₁ : Combinatorics.Grid.RectTile := ⟨1, 1, Nat.one_pos, Nat.one_pos⟩
  have ht₃ : t₃ ∈ barTileSet 3 := mem_barTileSet_iff.mpr (Or.inl ⟨rfl, le_rfl⟩)
  have ht₁ : t₁ ∈ barTileSet 3 := mem_barTileSet_iff.mpr (Or.inl ⟨rfl, show 1 ≤ 3 by omega⟩)
  let p₀ : Finset (ℤ × ℤ) := t₃.cellsAt (0, 0)
  let p₁ : Finset (ℤ × ℤ) := t₁.cellsAt (0, 1)
  let p₂ : Finset (ℤ × ℤ) := t₁.cellsAt (1, 1)
  let p₃ : Finset (ℤ × ℤ) := t₁.cellsAt (2, 1)
  have hp₀ : p₀ ≠ ⊥ := (t₃.cellsAt_nonempty (0, 0)).ne_empty
  have hp₁ : p₁ ≠ ⊥ := (t₁.cellsAt_nonempty (0, 1)).ne_empty
  have hp₂ : p₂ ≠ ⊥ := (t₁.cellsAt_nonempty (1, 1)).ne_empty
  have hp₃ : p₃ ≠ ⊥ := (t₁.cellsAt_nonempty (2, 1)).ne_empty
  have hdisj₁ : Disjoint p₀ p₁ := by
    rw [Finset.disjoint_left]
    intro q hq₀ hq₁
    simp only [Combinatorics.Grid.RectTile.mem_cellsAt, p₀, p₁, t₃, t₁] at hq₀ hq₁
    omega
  have hdisj₂ : Disjoint (p₀ ⊔ p₁) p₂ := by
    rw [Finset.disjoint_left]
    intro q hq₀₁ hq₂
    simp only [Finset.mem_union, Combinatorics.Grid.RectTile.mem_cellsAt,
      p₀, p₁, p₂, t₃, t₁] at hq₀₁ hq₂
    omega
  have hdisj₃ : Disjoint ((p₀ ⊔ p₁) ⊔ p₂) p₃ := by
    rw [Finset.disjoint_left]
    intro q hq₀₁₂ hq₃
    simp only [Finset.mem_union, Combinatorics.Grid.RectTile.mem_cellsAt,
      p₀, p₁, p₂, p₃, t₃, t₁] at hq₀₁₂ hq₃
    omega
  have hunion : ((p₀ ⊔ p₁) ⊔ p₂) ⊔ p₃ = Combinatorics.Grid.rectBoard 3 2 := by
    ext ⟨x, y⟩
    simp only [Finset.mem_union, Combinatorics.Grid.mem_rectBoard,
      Combinatorics.Grid.RectTile.mem_cellsAt, p₀, p₁, p₂, p₃, t₃, t₁]
    omega
  let Q₀ : Finpartition p₀ := Finpartition.indiscrete hp₀
  let Q₁ : Finpartition (p₀ ⊔ p₁) := Q₀.extend hp₁ hdisj₁ rfl
  let Q₂ : Finpartition ((p₀ ⊔ p₁) ⊔ p₂) := Q₁.extend hp₂ hdisj₂ rfl
  let P : Finpartition (Combinatorics.Grid.rectBoard 3 2) := Q₂.extend hp₃ hdisj₃ hunion
  refine ⟨3, isFeasibleBarMultiset_iff.mpr ⟨P, ?_, ?_⟩⟩
  · refine Finpartition.isRectTiling_iff.mpr fun part hpart ↦ ?_
    change part ∈ insert p₃ (insert p₂ (insert p₁ {p₀})) at hpart
    rcases Finset.mem_insert.mp hpart with rfl | hpart₂
    · exact ⟨t₁, ht₁, (2, 1), rfl⟩
    · rcases Finset.mem_insert.mp hpart₂ with rfl | hpart₁
      · exact ⟨t₁, ht₁, (1, 1), rfl⟩
      · rcases Finset.mem_insert.mp hpart₁ with rfl | hpart₀
        · exact ⟨t₁, ht₁, (0, 1), rfl⟩
        · rw [Finset.mem_singleton] at hpart₀
          exact ⟨t₃, ht₃, (0, 0), hpart₀⟩
  · have hp₁_notMem : p₁ ∉ Q₀.parts := fun hm ↦ hp₁ (hdisj₁.symm.eq_bot_of_le (Q₀.le hm))
    have hp₂_notMem : p₂ ∉ Q₁.parts := fun hm ↦ hp₂ (hdisj₂.symm.eq_bot_of_le (Q₁.le hm))
    have hp₃_notMem : p₃ ∉ Q₂.parts := fun hm ↦ hp₃ (hdisj₃.symm.eq_bot_of_le (Q₂.le hm))
    have hval : P.parts.val = p₃ ::ₘ p₂ ::ₘ p₁ ::ₘ {p₀} := by
      change (insert p₃ Q₂.parts).val = p₃ ::ₘ p₂ ::ₘ p₁ ::ₘ {p₀}
      rw [Finset.insert_val_of_notMem hp₃_notMem]
      change p₃ ::ₘ (insert p₂ Q₁.parts).val = p₃ ::ₘ p₂ ::ₘ p₁ ::ₘ {p₀}
      rw [Finset.insert_val_of_notMem hp₂_notMem]
      change p₃ ::ₘ p₂ ::ₘ (insert p₁ Q₀.parts).val = p₃ ::ₘ p₂ ::ₘ p₁ ::ₘ {p₀}
      rw [Finset.insert_val_of_notMem hp₁_notMem]
      rfl
    have hc₀ : #p₀ = 3 := by simp [p₀, t₃]
    have hc₁ : #p₁ = 1 := by simp [p₁, t₁]
    have hc₂ : #p₂ = 1 := by simp [p₂, t₁]
    have hc₃ : #p₃ = 1 := by simp [p₃, t₁]
    rw [tilingMultiset_def, hval, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons,
      Multiset.map_singleton, hc₃, hc₂, hc₁, hc₀, multisetOfVec_def, Fin.sum_univ_three]
    rfl

/-- Removing two `1 × 1` bars from `![3, 0, 1] ∈ feasibleVecs 3` yields
`![1, 0, 1] ∉ feasibleVecs 3`, since `barArea ![1, 0, 1] = 4 = 2 * 2` whereas no bar of length `3`
fits inside `rectBoard 2 2`. -/
theorem vec_one_zero_one_notMem_feasibleVecs : ![1, 0, 1] ∉ feasibleVecs 3 := by
  intro hfeas
  have hhalf := (mem_feasibleVecs_iff_even_and_half.mp hfeas).2
  have harea : barArea (![1, 0, 1] : Fin 3 → ℕ) / 2 = 2 := by
    rw [barArea_def, Fin.sum_univ_three]
    rfl
  rw [harea] at hhalf
  rcases isFeasibleBarMultiset_iff.mp hhalf with ⟨P, hP, hPM⟩
  have h3_mem : 3 ∈ tilingMultiset P := by
    rw [hPM, multisetOfVec_def, Fin.sum_univ_three]
    decide
  rw [tilingMultiset_def, Multiset.mem_map] at h3_mem
  rcases h3_mem with ⟨part, hpart, hcard3⟩
  have hsub : part ⊆ Combinatorics.Grid.rectBoard 2 2 := P.le hpart
  rcases Finpartition.isRectTiling_iff.mp hP part hpart with ⟨t, ht, v, rfl⟩
  rw [Combinatorics.Grid.RectTile.card_cellsAt] at hcard3
  have hv_in : v ∈ Combinatorics.Grid.rectBoard 2 2 := by
    apply hsub
    rw [Combinatorics.Grid.RectTile.mem_cellsAt]
    have hw := t.width_pos
    have hh := t.height_pos
    omega
  rw [Combinatorics.Grid.mem_rectBoard] at hv_in
  rcases mem_barTileSet_iff.mp ht with ⟨hh1, _⟩ | ⟨hw1, _⟩
  · have hw3 : t.width = 3 := by rw [hh1, Nat.mul_one] at hcard3; exact hcard3
    have hlast : (v.1 + 2, v.2) ∈ Combinatorics.Grid.rectBoard 2 2 := by
      apply hsub
      rw [Combinatorics.Grid.RectTile.mem_cellsAt, hw3, hh1]
      omega
    rw [Combinatorics.Grid.mem_rectBoard] at hlast
    omega
  · have hh3 : t.height = 3 := by rw [hw1, Nat.one_mul] at hcard3; exact hcard3
    have hlast : (v.1, v.2 + 2) ∈ Combinatorics.Grid.rectBoard 2 2 := by
      apply hsub
      rw [Combinatorics.Grid.RectTile.mem_cellsAt, hw1, hh3]
      omega
    rw [Combinatorics.Grid.mem_rectBoard] at hlast
    omega

end ConcreteWitnesses

end Papers.arxiv_2609_13305
