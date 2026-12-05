module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo D. Viñambres, Miguel Yermo, Silvia R.
   Alcaraz, Oscar G. Lorenzo, Francisco F. Rivera, José C. Cabaleiro, "Efficient Neighbourhood
   Search in 3D Point Clouds Through Space-Filling Curves and Linear Octrees", arXiv:2603.06771,
   https://arxiv.org/abs/2603.06771. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06771.GeometryKernels
public import Papers.arxiv_2603_06771.SpaceFillingCurves
import Mathlib.Tactic.Linarith

/-!
# Linear Octree Construction and Fixed-Radius Neighbourhood Search Algorithms

This module formalizes Sections 3.1, 3.2, and 5.1 of `arXiv:2603.06771`
(`main.tex`):

- **Linear Octree Representation (`main.tex:328,526-540,564-568`)**: `IndexRange`
  (`internalRanges`), `LinearOctree`, well-formedness invariant `ValidLinearOctree`, leaf counts
  (`leafCounts`), and the `leaves` code-boundary array (`buildLeafCodeBoundaries`,
  `main.tex:533-536`).
- **SFC-Sorted Construction (`buildLinearOctree`, `main.tex:529-540`)**: Builds a valid complete
  linear octree from any point cloud sorted by any recursive SFC (Morton or Hilbert), proving
  `buildLinearOctree_valid`, full `[0, n)` coverage, leaf capacity `≤ nMax` at depths `< L`,
  and strict monotonicity of `leaves` from `0` to `8^L`.
- **Fixed-Radius Search Algorithms (`main.tex:367-373,545-560`)**:
  - `neighboursLin` (baseline octree traversal),
  - `neighboursPrune` (Step 1a `O ⊆ 𝒩` direct `internalRanges` insertion, Step 1b pruning,
    Step 1c recursion),
  - `neighboursStruct` (range-compressed `List IndexRange` output + `flattenRanges` iterator).
  Proves exact soundness, completeness, duplicate-freedom (`Nodup`), mutual `List.Perm`
  equivalence, and equality with `searchKernel k P c r` for all four kernels.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2603_06771

/-! ### 1. Index Ranges and Linear Octree Structure (Section 5.1) -/

/-- A contiguous half-open index range `[start, stop)` into an SFC-sorted point cloud array
(`internalRanges` and `neighboursStruct` output ranges, `main.tex:540,560`). -/
@[ext]
structure IndexRange : Type where
  /-- Inclusive lower index bound. -/
  start : ℕ
  /-- Exclusive upper index bound. -/
  stop : ℕ
  /-- Non-inversion invariant `start ≤ stop`. -/
  start_le_stop : start ≤ stop

/-- Number of indices contained in `[r.start, r.stop)`. -/
def IndexRange.size (r : IndexRange) : ℕ :=
  r.stop - r.start

/-- List of point indices `j : Fin n` belonging to `[r.start, r.stop)` in ascending order. -/
def rangeIndices (n : ℕ) (r : IndexRange) : List (Fin n) :=
  (List.finRange n).filter fun j ↦ decide (r.start ≤ j.val ∧ j.val < r.stop)

/-- Membership characterization for `rangeIndices`. -/
theorem mem_rangeIndices_iff {n : ℕ} {r : IndexRange} {j : Fin n} :
    j ∈ rangeIndices n r ↔ r.start ≤ j.val ∧ j.val < r.stop := by
  simp [rangeIndices]

/-- `rangeIndices n r` contains no duplicate indices. -/
theorem nodup_rangeIndices (n : ℕ) (r : IndexRange) : (rangeIndices n r).Nodup :=
  (List.nodup_finRange n).filter _

/-- Exact length of `rangeIndices n r` when `r.stop ≤ n`. -/
theorem length_rangeIndices {n : ℕ} {r : IndexRange} (hr : r.stop ≤ n) :
    (rangeIndices n r).length = r.stop - r.start := by
  have h1 : (rangeIndices n r).length = (rangeIndices n r).toFinset.card :=
    (List.toFinset_card_of_nodup (nodup_rangeIndices n r)).symm
  rw [h1]
  have hbij : (rangeIndices n r).toFinset.card = (Finset.Ico r.start r.stop).card := by
    apply Finset.card_bij (fun j _ ↦ j.val)
    · intro j hj
      rw [List.mem_toFinset, mem_rangeIndices_iff] at hj
      exact Finset.mem_Ico.mpr hj
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro m hm
      rw [Finset.mem_Ico] at hm
      refine ⟨⟨m, by omega⟩, ?_, rfl⟩
      rw [List.mem_toFinset, mem_rangeIndices_iff]
      exact hm
  rw [hbij, Nat.card_Ico]

/-- Full-range `[0, n)` indices equal `List.finRange n`. -/
theorem rangeIndices_full (n : ℕ) :
    rangeIndices n ⟨0, n, Nat.zero_le n⟩ = List.finRange n := by
  simp only [rangeIndices]
  rw [List.filter_eq_self]
  intro j _
  simp [j.isLt]

/-- Flatten a list of `IndexRange`s into its sequence of point indices (`neighboursStruct`
iterator semantics, `main.tex:560`). -/
def flattenRanges (n : ℕ) (rs : List IndexRange) : List (Fin n) :=
  rs.flatMap (rangeIndices n)

/-- Membership characterization for `flattenRanges`. -/
theorem mem_flattenRanges_iff {n : ℕ} {rs : List IndexRange} {j : Fin n} :
    j ∈ flattenRanges n rs ↔ ∃ r ∈ rs, r.start ≤ j.val ∧ j.val < r.stop := by
  simp only [flattenRanges, List.mem_flatMap, mem_rangeIndices_iff]

/-- Complete linear octree node (`main.tex:328,526-540`): every leaf and internal branch stores
its geometric octant `box` and its contiguous index range `range` (`internalRanges`). -/
inductive LinearOctree : Type
  | leaf (box : BoxIntegral.Box (Fin 3)) (range : IndexRange)
  | branch (box : BoxIntegral.Box (Fin 3)) (range : IndexRange)
      (children : Fin 8 → LinearOctree)

/-- Axis-aligned bounding box of a `LinearOctree` node. -/
def LinearOctree.box : LinearOctree → BoxIntegral.Box (Fin 3)
  | .leaf b _ => b
  | .branch b _ _ => b

@[simp]
theorem LinearOctree.box_leaf (b : BoxIntegral.Box (Fin 3)) (r : IndexRange) :
    (LinearOctree.leaf b r).box = b := by rfl

@[simp]
theorem LinearOctree.box_branch (b : BoxIntegral.Box (Fin 3)) (r : IndexRange)
    (ch : Fin 8 → LinearOctree) : (LinearOctree.branch b r ch).box = b := by rfl

/-- Contiguous point-index range (`internalRanges`) stored at a `LinearOctree` node. -/
def LinearOctree.range : LinearOctree → IndexRange
  | .leaf _ r => r
  | .branch _ r _ => r

@[simp]
theorem LinearOctree.range_leaf (b : BoxIntegral.Box (Fin 3)) (r : IndexRange) :
    (LinearOctree.leaf b r).range = r := by rfl

@[simp]
theorem LinearOctree.range_branch (b : BoxIntegral.Box (Fin 3)) (r : IndexRange)
    (ch : Fin 8 → LinearOctree) : (LinearOctree.branch b r ch).range = r := by rfl

/-- Leaf point-count array `counts` of a linear octree (`main.tex:538`). -/
def LinearOctree.leafCounts : LinearOctree → List ℕ
  | .leaf _ r => [r.size]
  | .branch _ _ children => (List.finRange 8).flatMap fun oct ↦ (children oct).leafCounts

/-- Total number of nodes (internal + leaves) in a linear octree. -/
def LinearOctree.nodeCount : LinearOctree → ℕ
  | .leaf _ _ => 1
  | .branch _ _ children => 1 + ∑ oct : Fin 8, (children oct).nodeCount

/-- Well-formedness invariant for a complete linear octree over a point array `pts : Fin n → ℝ³`:
every leaf's range points lie in its closed box, every internal branch subdivides its box into
its 8 `subOctant`s, and its 8 children's `internalRanges` form a contiguous partition of the
branch's range under some permutation `π` of `Fin 8` (accommodating Morton, Hilbert, or any
recursive SFC). -/
def ValidLinearOctree {n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin 3)) : LinearOctree → Prop
  | .leaf box r =>
      r.stop ≤ n ∧ ∀ j : Fin n, r.start ≤ j.val → j.val < r.stop → pts j ∈ closedBox box
  | .branch box r children =>
      r.stop ≤ n ∧
      (∀ oct : Fin 8, (children oct).box = subOctant box oct) ∧
      (∀ oct : Fin 8, ValidLinearOctree pts (children oct)) ∧
      ∃ π : Equiv.Perm (Fin 8),
        (children (π 0)).range.start = r.start ∧
        (children (π 7)).range.stop = r.stop ∧
        ∀ i : Fin 7, (children (π i.castSucc)).range.stop = (children (π i.succ)).range.start

/-- Every valid linear octree node satisfies `node.range.stop ≤ n`. -/
theorem ValidLinearOctree.stop_le {n : ℕ} {pts : Fin n → EuclideanSpace ℝ (Fin 3)}
    {t : LinearOctree} (ht : ValidLinearOctree pts t) : t.range.stop ≤ n := by
  cases t with
  | leaf _ _ => exact ht.1
  | branch _ _ _ => exact ht.1

/-- Every child of a valid branch has box equal to `subOctant box oct`. -/
theorem ValidLinearOctree.branch_child_box {n : ℕ} {pts : Fin n → EuclideanSpace ℝ (Fin 3)}
    {box : BoxIntegral.Box (Fin 3)} {r : IndexRange} {children : Fin 8 → LinearOctree}
    (ht : ValidLinearOctree pts (.branch box r children)) (oct : Fin 8) :
    (children oct).box = subOctant box oct := ht.2.1 oct

/-- Every child of a valid branch is itself a valid linear octree. -/
theorem ValidLinearOctree.branch_child_valid {n : ℕ} {pts : Fin n → EuclideanSpace ℝ (Fin 3)}
    {box : BoxIntegral.Box (Fin 3)} {r : IndexRange} {children : Fin 8 → LinearOctree}
    (ht : ValidLinearOctree pts (.branch box r children)) (oct : Fin 8) :
    ValidLinearOctree pts (children oct) := ht.2.2.1 oct

/-- Helper: contiguous chain of 8 `IndexRange`s partitions `[r.start, r.stop)`. -/
private theorem contiguous_chain_partition (f : Fin 8 → IndexRange) (r : IndexRange)
    (h0 : (f 0).start = r.start) (h7 : (f 7).stop = r.stop)
    (hlink : ∀ i : Fin 7, (f i.castSucc).stop = (f i.succ).start) :
    (∀ k : ℕ, r.start ≤ k → k < r.stop → ∃! i : Fin 8, (f i).start ≤ k ∧ k < (f i).stop) ∧
    (∀ i : Fin 8, r.start ≤ (f i).start ∧ (f i).stop ≤ r.stop) := by
  have hmono_start : ∀ i j : Fin 8, i ≤ j → (f i).start ≤ (f j).start := by
    intro i j hij
    have hstep : ∀ (a : ℕ) (ha : a + 1 < 8),
        (f ⟨a, by omega⟩).start ≤ (f ⟨a + 1, ha⟩).start := by
      intro a ha
      have hl := hlink ⟨a, by omega⟩
      have hle := (f ⟨a, by omega⟩).start_le_stop
      change (f ⟨a, by omega⟩).stop = (f ⟨a + 1, ha⟩).start at hl
      omega
    suffices ∀ d : ℕ, ∀ (a : ℕ) (ha : a + d < 8),
        (f ⟨a, by omega⟩).start ≤ (f ⟨a + d, ha⟩).start by
      have h := this (j.val - i.val) i.val (by omega)
      have hj : (⟨i.val + (j.val - i.val), by omega⟩ : Fin 8) = j := Fin.ext (by dsimp only; omega)
      simpa [hj] using h
    intro d
    induction d with
    | zero => intro a _; exact le_rfl
    | succ d ih =>
      intro a ha
      exact le_trans (ih a (by omega)) (hstep (a + d) ha)
  have hlt_stop_start : ∀ i j : Fin 8, i < j → (f i).stop ≤ (f j).start := by
    intro i j hij
    have hl := hlink ⟨i.val, by omega⟩
    have h1 : (f i).stop = (f ⟨i.val + 1, by omega⟩).start := hl
    rw [h1]
    exact hmono_start ⟨i.val + 1, by omega⟩ j (Fin.le_def.mpr (by dsimp only; omega))
  have hbounds : ∀ i : Fin 8, r.start ≤ (f i).start ∧ (f i).stop ≤ r.stop := by
    intro i
    constructor
    · rw [← h0]; exact hmono_start 0 i (Fin.zero_le i)
    · rw [← h7]
      rcases eq_or_lt_of_le (Fin.le_last i) with rfl | hlt
      · exact le_rfl
      · exact le_trans (hlt_stop_start i 7 hlt) (f 7).start_le_stop
  refine ⟨fun k hklo hkhi ↦ ?_, hbounds⟩
  -- Existence: check each of the 8 sub-intervals
  have hex : ∃ i : Fin 8, (f i).start ≤ k ∧ k < (f i).stop := by
    by_cases c0 : k < (f 0).stop
    · exact ⟨0, by omega, c0⟩
    · have l0 := hlink 0; change (f 0).stop = (f 1).start at l0
      by_cases c1 : k < (f 1).stop
      · exact ⟨1, by omega, c1⟩
      · have l1 := hlink 1; change (f 1).stop = (f 2).start at l1
        by_cases c2 : k < (f 2).stop
        · exact ⟨2, by omega, c2⟩
        · have l2 := hlink 2; change (f 2).stop = (f 3).start at l2
          by_cases c3 : k < (f 3).stop
          · exact ⟨3, by omega, c3⟩
          · have l3 := hlink 3; change (f 3).stop = (f 4).start at l3
            by_cases c4 : k < (f 4).stop
            · exact ⟨4, by omega, c4⟩
            · have l4 := hlink 4; change (f 4).stop = (f 5).start at l4
              by_cases c5 : k < (f 5).stop
              · exact ⟨5, by omega, c5⟩
              · have l5 := hlink 5; change (f 5).stop = (f 6).start at l5
                by_cases c6 : k < (f 6).stop
                · exact ⟨6, by omega, c6⟩
                · have l6 := hlink 6; change (f 6).stop = (f 7).start at l6
                  exact ⟨7, by omega, by omega⟩
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hlt_stop_start j i hlt; omega
  · have := hlt_stop_start i j hgt; omega

/-- In a valid branch, the eight child index ranges form an exact disjoint partition of the
branch's range (`main.tex:538-540,567`). -/
theorem ValidLinearOctree.branch_child_partition {n : ℕ}
    {pts : Fin n → EuclideanSpace ℝ (Fin 3)} {box : BoxIntegral.Box (Fin 3)}
    {r : IndexRange} {children : Fin 8 → LinearOctree}
    (ht : ValidLinearOctree pts (.branch box r children)) :
    (∀ j : Fin n, (r.start ≤ j.val ∧ j.val < r.stop) ↔
      ∃ oct : Fin 8, (children oct).range.start ≤ j.val ∧ j.val < (children oct).range.stop) ∧
    (∀ o₁ o₂ : Fin 8, o₁ ≠ o₂ →
      ∀ j : Fin n, ¬ ((children o₁).range.start ≤ j.val ∧ j.val < (children o₁).range.stop ∧
        (children o₂).range.start ≤ j.val ∧ j.val < (children o₂).range.stop)) := by
  obtain ⟨_, _, _, π, h0, h7, hlink⟩ := ht
  obtain ⟨huniq, hbounds⟩ :=
    contiguous_chain_partition (fun i ↦ (children (π i)).range) r h0 h7 hlink
  constructor
  · intro j
    constructor
    · rintro ⟨hlo, hhi⟩
      obtain ⟨i, hi, _⟩ := huniq j.val hlo hhi
      exact ⟨π i, hi⟩
    · rintro ⟨oct, hlo, hhi⟩
      have hb := hbounds (π.symm oct)
      rw [π.apply_symm_apply] at hb
      omega
  · intro o₁ o₂ hne j ⟨hlo₁, hhi₁, hlo₂, hhi₂⟩
    have hb₁ := hbounds (π.symm o₁)
    rw [π.apply_symm_apply] at hb₁
    obtain ⟨i, _, hui⟩ := huniq j.val (by omega) (by omega)
    have heq₁ : π.symm o₁ = i := hui (π.symm o₁) (by
      simpa only [Equiv.apply_symm_apply] using And.intro hlo₁ hhi₁)
    have heq₂ : π.symm o₂ = i := hui (π.symm o₂) (by
      simpa only [Equiv.apply_symm_apply] using And.intro hlo₂ hhi₂)
    exact hne (π.symm.injective (heq₁.trans heq₂.symm))

/-- Every point indexed inside a valid node's `internalRange` lies in `closedBox node.box`. -/
theorem ValidLinearOctree.mem_closedBox_of_mem_range {n : ℕ}
    {pts : Fin n → EuclideanSpace ℝ (Fin 3)} {t : LinearOctree}
    (ht : ValidLinearOctree pts t) {j : Fin n}
    (hlo : t.range.start ≤ j.val) (hhi : j.val < t.range.stop) :
    pts j ∈ closedBox t.box := by
  induction t with
  | leaf box r => exact ht.2 j hlo hhi
  | branch box r children ih =>
    obtain ⟨oct, hclo, hchi⟩ := (ht.branch_child_partition.1 j).mp ⟨hlo, hhi⟩
    have hmem := ih oct (ht.2.2.1 oct) hclo hchi
    rw [ht.2.1 oct] at hmem
    exact closedBox_subOctant_subset box oct hmem

/-- Flattening the 8 child `rangeIndices` of a valid branch has no duplicates and is a
permutation of the branch's `rangeIndices`. -/
theorem ValidLinearOctree.branch_flatMap_rangeIndices_perm {n : ℕ}
    {pts : Fin n → EuclideanSpace ℝ (Fin 3)} {box : BoxIntegral.Box (Fin 3)}
    {r : IndexRange} {children : Fin 8 → LinearOctree}
    (ht : ValidLinearOctree pts (.branch box r children)) :
    ((List.finRange 8).flatMap fun oct ↦ rangeIndices n (children oct).range).Nodup ∧
    ((List.finRange 8).flatMap fun oct ↦ rangeIndices n (children oct).range).Perm
      (rangeIndices n r) := by
  obtain ⟨hpart, hdisj⟩ := ht.branch_child_partition
  have hnodup :
      ((List.finRange 8).flatMap fun oct ↦ rangeIndices n (children oct).range).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun oct _ ↦ nodup_rangeIndices n (children oct).range, ?_⟩
    exact (List.nodup_finRange 8).imp fun {o₁ o₂} hne j hj₁ hj₂ ↦ by
      rw [mem_rangeIndices_iff] at hj₁ hj₂
      exact hdisj o₁ o₂ hne j ⟨hj₁.1, hj₁.2, hj₂.1, hj₂.2⟩
  refine ⟨hnodup, (List.perm_ext_iff_of_nodup hnodup (nodup_rangeIndices n r)).mpr fun j ↦ ?_⟩
  simp only [List.mem_flatMap, List.mem_finRange, true_and, mem_rangeIndices_iff]
  exact (hpart j).symm

private theorem list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun x ↦ (f x).sum).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- The sum of the `counts` array across all leaves equals the root's total point count
(`main.tex:538`). -/
theorem ValidLinearOctree.leafCounts_sum {n : ℕ} {pts : Fin n → EuclideanSpace ℝ (Fin 3)}
    {t : LinearOctree} (ht : ValidLinearOctree pts t) :
    t.leafCounts.sum = t.range.size := by
  induction t with
  | leaf box r => simp [LinearOctree.leafCounts, LinearOctree.range]
  | branch box r children ih =>
    simp only [LinearOctree.leafCounts, LinearOctree.range, IndexRange.size]
    obtain ⟨_, _, hch, π, h0, h7, hlink⟩ := ht
    have hsum_flat :
        ((List.finRange 8).flatMap fun oct ↦ (children oct).leafCounts).sum =
        ∑ oct : Fin 8, ((children oct).range.stop - (children oct).range.start) := by
      rw [list_sum_flatMap, ← Fin.sum_univ_def]
      apply Finset.sum_congr rfl
      intro oct _
      exact ih oct (hch oct)
    rw [hsum_flat]
    rw [← Equiv.sum_comp π]
    rw [Fin.sum_univ_eight]
    have hl0 := hlink 0; have hl1 := hlink 1; have hl2 := hlink 2; have hl3 := hlink 3
    have hl4 := hlink 4; have hl5 := hlink 5; have hl6 := hlink 6
    change (children (π 0)).range.stop = (children (π 1)).range.start at hl0
    change (children (π 1)).range.stop = (children (π 2)).range.start at hl1
    change (children (π 2)).range.stop = (children (π 3)).range.start at hl2
    change (children (π 3)).range.stop = (children (π 4)).range.start at hl3
    change (children (π 4)).range.stop = (children (π 5)).range.start at hl4
    change (children (π 5)).range.stop = (children (π 6)).range.start at hl5
    change (children (π 6)).range.stop = (children (π 7)).range.start at hl6
    have hs0 := (children (π 0)).range.start_le_stop
    have hs1 := (children (π 1)).range.start_le_stop
    have hs2 := (children (π 2)).range.start_le_stop
    have hs3 := (children (π 3)).range.start_le_stop
    have hs4 := (children (π 4)).range.start_le_stop
    have hs5 := (children (π 5)).range.start_le_stop
    have hs6 := (children (π 6)).range.start_le_stop
    have hs7 := (children (π 7)).range.start_le_stop
    omega

/-! ### 2. Linear Octree Construction from SFC-Sorted Points (Section 5.1, `main.tex:529-540`) -/

/-- Recursive builder for the linear octree (`main.tex:529-540`), subdividing any node with
more than `nMax` points into eight equal SFC code intervals until depth `L` is reached. -/
noncomputable def buildLinearOctreeAux {n : ℕ} :
    (l : ℕ) → BoxIntegral.Box (Fin 3) →
    (C : Grid3D l → Fin (2 ^ (3 * l))) → IsRecursiveSFC l C →
    ℕ → ℕ → (Fin n → ℕ) → LinearOctree
  | 0, box, _, _, loCode, _, code =>
      .leaf box ⟨lowerBoundIdx code loCode, lowerBoundIdx code (loCode + 1),
        lowerBoundIdx_mono code (Nat.le_add_right _ _)⟩
  | l + 1, box, _, hC, loCode, nMax, code =>
      let start := lowerBoundIdx code loCode
      let stop := lowerBoundIdx code (loCode + 8 ^ (l + 1))
      let r : IndexRange := ⟨start, stop, lowerBoundIdx_mono code (Nat.le_add_right _ _)⟩
      if stop - start ≤ nMax then
        .leaf box r
      else
        let hEx := isRecursiveSFC_succ_iff.mp hC
        let π := Classical.choose hEx
        let hEx2 := Classical.choose_spec hEx
        let Csub := Classical.choose hEx2
        let hspec := Classical.choose_spec hEx2
        .branch box r fun oct ↦
          buildLinearOctreeAux l (subOctant box oct) (Csub oct) (hspec.1 oct)
            (loCode + (π.symm oct).val * 8 ^ l) nMax code

/-- Top-level linear octree construction from a point cloud `pts` inside `halfOpenBox B`
sorted by a recursive SFC `C` (`main.tex:529-540`). -/
noncomputable def buildLinearOctree {n : ℕ} (B : BoxIntegral.Box (Fin 3)) (L nMax : ℕ)
    (C : Grid3D L → Fin (2 ^ (3 * L))) (hC : IsRecursiveSFC L C)
    (pts : Fin n → EuclideanSpace ℝ (Fin 3)) (hpts : ∀ j, pts j ∈ halfOpenBox B) :
    LinearOctree :=
  buildLinearOctreeAux L B C hC 0 nMax
    fun j ↦ (C (discretizePoint B L (pts j) (hpts j))).val

/-- Box projection of `buildLinearOctreeAux` always equals the input box. -/
private theorem buildLinearOctreeAux_box {n : ℕ} (l : ℕ) (box : BoxIntegral.Box (Fin 3))
    (C : Grid3D l → Fin (2 ^ (3 * l))) (hC : IsRecursiveSFC l C)
    (loCode nMax : ℕ) (code : Fin n → ℕ) :
    (buildLinearOctreeAux l box C hC loCode nMax code).box = box := by
  cases l with
  | zero => rfl
  | succ l =>
    simp only [buildLinearOctreeAux]
    split_ifs <;> rfl

/-- Range projection of `buildLinearOctreeAux` always equals
`[lowerBoundIdx code loCode, lowerBoundIdx code (loCode + 8^l))`. -/
private theorem buildLinearOctreeAux_range {n : ℕ} (l : ℕ) (box : BoxIntegral.Box (Fin 3))
    (C : Grid3D l → Fin (2 ^ (3 * l))) (hC : IsRecursiveSFC l C)
    (loCode nMax : ℕ) (code : Fin n → ℕ) :
    (buildLinearOctreeAux l box C hC loCode nMax code).range =
      ⟨lowerBoundIdx code loCode, lowerBoundIdx code (loCode + 8 ^ l),
        lowerBoundIdx_mono code (Nat.le_add_right _ _)⟩ := by
  cases l with
  | zero => rfl
  | succ l =>
    simp only [buildLinearOctreeAux]
    split_ifs <;> rfl

private theorem buildLinearOctreeAux_valid {n : ℕ} (l : ℕ) (box : BoxIntegral.Box (Fin 3))
    (C : Grid3D l → Fin (2 ^ (3 * l))) (hC : IsRecursiveSFC l C)
    (loCode nMax : ℕ) (pts : Fin n → EuclideanSpace ℝ (Fin 3))
    (code : Fin n → ℕ) (hmono : Monotone code)
    (hinbox : ∀ j : Fin n, loCode ≤ code j → code j < loCode + 8 ^ l →
      ∃ hp : pts j ∈ halfOpenBox box,
        code j = loCode + (C (discretizePoint box l (pts j) hp)).val) :
    ValidLinearOctree pts (buildLinearOctreeAux l box C hC loCode nMax code) := by
  induction l generalizing box loCode with
  | zero =>
    refine ⟨lowerBoundIdx_le code _, fun j hlo hhi ↦ ?_⟩
    have hcode := (sorted_code_interval_contiguous hmono loCode (loCode + 1) j).mpr ⟨hlo, hhi⟩
    obtain ⟨hp, _⟩ := hinbox j hcode.1 (by simpa using hcode.2)
    exact halfOpenBox_subset_closedBox box hp
  | succ l ih =>
    simp only [buildLinearOctreeAux]
    split_ifs with hle
    · refine ⟨lowerBoundIdx_le code _, fun j hlo hhi ↦ ?_⟩
      have hcode := (sorted_code_interval_contiguous hmono loCode (loCode + 8 ^ (l + 1)) j).mpr
        ⟨hlo, hhi⟩
      obtain ⟨hp, _⟩ := hinbox j hcode.1 hcode.2
      exact halfOpenBox_subset_closedBox box hp
    · set hEx := isRecursiveSFC_succ_iff.mp hC
      set π := Classical.choose hEx
      set hEx2 := Classical.choose_spec hEx
      set Csub := Classical.choose hEx2
      set hspec := Classical.choose_spec hEx2
      have h2pow : 2 ^ (3 * l) = 8 ^ l := by rw [pow_mul]; rfl
      refine ⟨lowerBoundIdx_le code _, fun oct ↦ buildLinearOctreeAux_box _ _ _ _ _ _ _,
        fun oct ↦ ?_, π, ?_, ?_, ?_⟩
      · apply ih (subOctant box oct) (Csub oct) (hspec.1 oct)
          (loCode + (π.symm oct).val * 8 ^ l)
        intro j hjlo hjhi
        have hi8 : (π.symm oct).val + 1 ≤ 8 := (π.symm oct).isLt
        have hmul : ((π.symm oct).val + 1) * 8 ^ l ≤ 8 ^ (l + 1) := by
          rw [pow_succ']
          exact Nat.mul_le_mul_right _ hi8
        rw [Nat.add_mul, Nat.one_mul] at hmul
        obtain ⟨hp, hcode_eq⟩ := hinbox j (by omega) (by omega)
        -- Identify which sub-octant contains `pts j` via `iUnion_halfOpenBox_subOctant`
        have hmem_union : pts j ∈ ⋃ o : Fin 8, halfOpenBox (subOctant box o) := by
          rw [iUnion_halfOpenBox_subOctant]; exact hp
        rw [Set.mem_iUnion] at hmem_union
        obtain ⟨o, hpo⟩ := hmem_union
        have hdisc := discretizePoint_subOctant box l o (pts j) hpo
        set q := discretizePoint (subOctant box o) l (pts j) hpo
        have hCj : (C (discretizePoint box (l + 1) (pts j) hp)).val =
            (π.symm o).val * 8 ^ l + (Csub o q).val := by
          have h1 : discretizePoint box (l + 1) (pts j) hp = octantEmbed (π (π.symm o)) q := by
            rw [π.apply_symm_apply]; exact hdisc
          calc (C (discretizePoint box (l + 1) (pts j) hp)).val
              = (C (octantEmbed (π (π.symm o)) q)).val := by rw [h1]
            _ = (π.symm o).val * 2 ^ (3 * l) + (Csub (π (π.symm o)) q).val :=
                hspec.2 (π.symm o) q
            _ = (π.symm o).val * 8 ^ l + (Csub o q).val := by
                rw [π.apply_symm_apply]
                exact congrArg (· + _) (congrArg ((π.symm o).val * ·) h2pow)
        have hqlt : (Csub o q).val < 8 ^ l := h2pow ▸ (Csub o q).isLt
        have ho_eq : o = oct := by
          apply π.symm.injective
          apply Fin.ext
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 : ((π.symm o).val + 1) * 8 ^ l ≤ (π.symm oct).val * 8 ^ l :=
              Nat.mul_le_mul_right _ hlt
            rw [Nat.add_mul, Nat.one_mul] at h1
            omega
          · have h1 : ((π.symm oct).val + 1) * 8 ^ l ≤ (π.symm o).val * 8 ^ l :=
              Nat.mul_le_mul_right _ hgt
            rw [Nat.add_mul, Nat.one_mul] at h1
            omega
        subst ho_eq
        refine ⟨hpo, ?_⟩
        dsimp only [q] at hCj
        omega
      · rw [buildLinearOctreeAux_range, π.symm_apply_apply]
        simp
      · rw [buildLinearOctreeAux_range, π.symm_apply_apply]
        have h7 : (7 : Fin 8).val = 7 := rfl
        have heq : loCode + (7 : Fin 8).val * 8 ^ l + 8 ^ l = loCode + 8 ^ (l + 1) := by
          rw [h7, pow_succ']; omega
        simp only [heq]
      · intro i
        rw [buildLinearOctreeAux_range, buildLinearOctreeAux_range,
          π.symm_apply_apply, π.symm_apply_apply]
        have heq : loCode + i.castSucc.val * 8 ^ l + 8 ^ l = loCode + i.succ.val * 8 ^ l := by
          simp only [Fin.val_castSucc, Fin.val_succ, Nat.add_mul, Nat.one_mul]
          omega
        simp only [heq]

/-- Main construction theorem (`main.tex:529-540`): given any point cloud `pts` inside
`halfOpenBox B` sorted by any recursive SFC `C` (such as `mortonEncode L` or
`hilbertEncode L`), `buildLinearOctree` produces a `ValidLinearOctree` with root box `B`
covering the full index range `[0, n)`. -/
theorem buildLinearOctree_valid {n : ℕ} (B : BoxIntegral.Box (Fin 3)) (L nMax : ℕ)
    (C : Grid3D L → Fin (2 ^ (3 * L))) (hC : IsRecursiveSFC L C)
    (pts : Fin n → EuclideanSpace ℝ (Fin 3)) (hpts : ∀ j, pts j ∈ halfOpenBox B)
    (hsorted : Monotone fun j ↦ (C (discretizePoint B L (pts j) (hpts j))).val) :
    ValidLinearOctree pts (buildLinearOctree B L nMax C hC pts hpts) ∧
      (buildLinearOctree B L nMax C hC pts hpts).box = B ∧
      (buildLinearOctree B L nMax C hC pts hpts).range = ⟨0, n, Nat.zero_le n⟩ := by
  set code : Fin n → ℕ := fun j ↦ (C (discretizePoint B L (pts j) (hpts j))).val
  have h2pow : 2 ^ (3 * L) = 8 ^ L := by rw [pow_mul]; rfl
  refine ⟨?_, buildLinearOctreeAux_box _ _ _ _ _ _ _, ?_⟩
  · apply buildLinearOctreeAux_valid L B C hC 0 nMax pts code hsorted
    intro j _ _
    exact ⟨hpts j, (Nat.zero_add _).symm⟩
  · rw [buildLinearOctree, buildLinearOctreeAux_range]
    ext
    · exact lowerBoundIdx_zero code
    · dsimp only
      rw [Nat.zero_add]
      exact lowerBoundIdx_eq_of_forall_lt fun j ↦
        h2pow ▸ (C (discretizePoint B L (pts j) (hpts j))).isLt

/-- Every linear octree has at least one node. -/
theorem LinearOctree.one_le_nodeCount : ∀ t : LinearOctree, 1 ≤ t.nodeCount
  | .leaf _ _ => le_refl 1
  | .branch _ _ _ => by simp [LinearOctree.nodeCount]

/-- When `1 ≤ L` and `nMax < n`, `buildLinearOctree` subdivides the root into eight children,
yielding at least `9` nodes (the root plus its eight subtrees). -/
theorem buildLinearOctree_nine_le_nodeCount {n : ℕ} (B : BoxIntegral.Box (Fin 3)) (L nMax : ℕ)
    (hL : 1 ≤ L) (hsplit : nMax < n)
    (C : Grid3D L → Fin (2 ^ (3 * L))) (hC : IsRecursiveSFC L C)
    (pts : Fin n → EuclideanSpace ℝ (Fin 3)) (hpts : ∀ j, pts j ∈ halfOpenBox B) :
    9 ≤ (buildLinearOctree B L nMax C hC pts hpts).nodeCount := by
  cases L with
  | zero => omega
  | succ l =>
    set code : Fin n → ℕ := fun j ↦ (C (discretizePoint B (l + 1) (pts j) (hpts j))).val
    have h2pow : 2 ^ (3 * (l + 1)) = 8 ^ (l + 1) := by rw [pow_mul]; rfl
    have hstart : lowerBoundIdx code 0 = 0 := lowerBoundIdx_zero code
    have hstop : lowerBoundIdx code (0 + 8 ^ (l + 1)) = n := by
      rw [Nat.zero_add]
      exact lowerBoundIdx_eq_of_forall_lt fun j ↦
        h2pow ▸ (C (discretizePoint B (l + 1) (pts j) (hpts j))).isLt
    have hnotle : ¬ (lowerBoundIdx code (0 + 8 ^ (l + 1)) - lowerBoundIdx code 0 ≤ nMax) := by
      rw [hstart, hstop]; omega
    change 9 ≤ (buildLinearOctreeAux (l + 1) B C hC 0 nMax code).nodeCount
    simp only [buildLinearOctreeAux, hnotle, ↓reduceIte, LinearOctree.nodeCount]
    have hsum : 8 ≤ ∑ oct : Fin 8,
        (buildLinearOctreeAux l (subOctant B oct)
          (Classical.choose (Classical.choose_spec (isRecursiveSFC_succ_iff.mp hC)) oct)
          ((Classical.choose_spec (Classical.choose_spec (isRecursiveSFC_succ_iff.mp hC))).1 oct)
          (0 + ((Classical.choose (isRecursiveSFC_succ_iff.mp hC)).symm oct).val * 8 ^ l)
          nMax code).nodeCount := by
      calc 8 = ∑ _oct : Fin 8, (1 : ℕ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun oct _ ↦ LinearOctree.one_le_nodeCount _
    omega

/-- Recursive builder for the `leaves` code-boundary array (`main.tex:533-536`), producing the
list of left endpoints of every leaf interval in `[loCode, loCode + 8^l)`. -/
def buildLeafStartsAux {n : ℕ} : (l : ℕ) → ℕ → ℕ → (Fin n → ℕ) → List ℕ
  | 0, loCode, _, _ => [loCode]
  | l + 1, loCode, nMax, code =>
      let start := lowerBoundIdx code loCode
      let stop := lowerBoundIdx code (loCode + 8 ^ (l + 1))
      if stop - start ≤ nMax then [loCode]
      else (List.finRange 8).flatMap fun i ↦
        buildLeafStartsAux l (loCode + i.val * 8 ^ l) nMax code

/-- Full `leaves` array `[0, ..., 8^L]` of Section 5.1 (`main.tex:533-536`). -/
def buildLeafCodeBoundaries {n : ℕ} (L nMax : ℕ) (code : Fin n → ℕ) : List ℕ :=
  buildLeafStartsAux L 0 nMax code ++ [8 ^ L]

private theorem buildLeafStartsAux_props {n : ℕ} (l loCode nMax : ℕ) (code : Fin n → ℕ) :
    (buildLeafStartsAux l loCode nMax code).head? = some loCode ∧
    (buildLeafStartsAux l loCode nMax code).Pairwise (· < ·) ∧
    ∀ x ∈ buildLeafStartsAux l loCode nMax code, loCode ≤ x ∧ x < loCode + 8 ^ l := by
  induction l generalizing loCode with
  | zero =>
    simp [buildLeafStartsAux]
  | succ l ih =>
    simp only [buildLeafStartsAux]
    split_ifs with hle
    · refine ⟨rfl, List.pairwise_singleton _ _, fun x hx ↦ ?_⟩
      simp only [List.mem_singleton] at hx
      subst hx
      exact ⟨le_rfl, Nat.lt_add_of_pos_right (pow_pos (by decide) _)⟩
    · have hmem : ∀ i : Fin 8, ∀ x ∈ buildLeafStartsAux l (loCode + i.val * 8 ^ l) nMax code,
          loCode + i.val * 8 ^ l ≤ x ∧ x < loCode + (i.val + 1) * 8 ^ l := by
        intro i x hx
        have hb := (ih (loCode + i.val * 8 ^ l)).2.2 x hx
        rw [Nat.add_mul, Nat.one_mul]
        omega
      refine ⟨?_, ?_, ?_⟩
      · have hne0 : buildLeafStartsAux l (loCode + 0 * 8 ^ l) nMax code ≠ [] := by
          intro h
          have hh := (ih (loCode + 0 * 8 ^ l)).1
          rw [h] at hh
          simp at hh
        have hcons : List.finRange 8 = 0 :: (List.finRange 8).tail := rfl
        rw [hcons, List.flatMap_cons, Fin.val_zero, List.head?_append_of_ne_nil _ hne0]
        simpa using (ih (loCode + 0 * 8 ^ l)).1
      · rw [List.pairwise_flatMap]
        refine ⟨fun i _ ↦ (ih _).2.1, ?_⟩
        exact (List.pairwise_lt_finRange 8).imp fun {i j} hij x hx y hy ↦ by
          have h1 := hmem i x hx
          have h2 := hmem j y hy
          have hmul : (i.val + 1) * 8 ^ l ≤ j.val * 8 ^ l := Nat.mul_le_mul_right _ hij
          omega
      · intro x hx
        rw [List.mem_flatMap] at hx
        obtain ⟨i, _, hxi⟩ := hx
        have hb := hmem i x hxi
        have hi8 : i.val + 1 ≤ 8 := i.isLt
        have hmul : (i.val + 1) * 8 ^ l ≤ 8 ^ (l + 1) := by
          rw [pow_succ']
          exact Nat.mul_le_mul_right _ hi8
        omega

/-- The `leaves` array of Section 5.1 (`main.tex:533-536`) begins at `0`, ends at `8^L`,
and is strictly increasing. -/
theorem buildLeafCodeBoundaries_spec {n : ℕ} (L nMax : ℕ) (code : Fin n → ℕ) :
    (buildLeafCodeBoundaries L nMax code).head? = some 0 ∧
    (buildLeafCodeBoundaries L nMax code).getLast? = some (8 ^ L) ∧
    (buildLeafCodeBoundaries L nMax code).Pairwise (· < ·) := by
  obtain ⟨hhead, hpw, hbounds⟩ := buildLeafStartsAux_props L 0 nMax code
  have hne : buildLeafStartsAux L 0 nMax code ≠ [] := by
    intro h; rw [h] at hhead; simp at hhead
  refine ⟨?_, ?_, ?_⟩
  · rw [buildLeafCodeBoundaries, List.head?_append_of_ne_nil _ hne]
    exact hhead
  · simp [buildLeafCodeBoundaries]
  · rw [buildLeafCodeBoundaries, List.pairwise_append]
    refine ⟨hpw, List.pairwise_singleton _ _, fun x hx y hy ↦ ?_⟩
    simp only [List.mem_singleton] at hy
    subst hy
    simpa using (hbounds x hx).2

/-! ### 3. Fixed-Radius Search Algorithms: `neighboursLin`, `neighboursPrune`, `neighboursStruct` -/

/-- Baseline linear-octree fixed-radius search `neighboursLin` (`main.tex:367-373`): traverses
branches intersecting the kernel and checks leaf points individually. -/
noncomputable def neighboursLin {n : ℕ} (k : KernelKind)
    (pts : Fin n → EuclideanSpace ℝ (Fin 3)) (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    LinearOctree → List (Fin n)
  | .leaf _ rg =>
      let _ : DecidablePred (kernelPredicate k c r) := Classical.decPred _
      (rangeIndices n rg).filter fun j ↦ decide (kernelPredicate k c r (pts j))
  | .branch box _ children =>
      let _ := Classical.propDecidable (boxIntersectsKernel k box c r)
      if boxIntersectsKernel k box c r then
        (List.finRange 8).flatMap fun oct ↦ neighboursLin k pts c r (children oct)
      else []

/-- Pruned linear-octree fixed-radius search `neighboursPrune` (`main.tex:545-556`):
- Step 1a: if `O ⊆ 𝒩` (`boxContainedInKernel`), directly emit `rangeIndices n rg` via
  `internalRanges` without descending or testing individual points;
- Step 1b: if `O ∩ 𝒩 = ∅` (`¬ boxIntersectsKernel`), prune the branch;
- Step 1c: otherwise recurse on all eight child octants;
- Step 2: at leaves, test points individually against `kernelPredicate`. -/
noncomputable def neighboursPrune {n : ℕ} (k : KernelKind)
    (pts : Fin n → EuclideanSpace ℝ (Fin 3)) (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    LinearOctree → List (Fin n)
  | .leaf _ rg =>
      let _ : DecidablePred (kernelPredicate k c r) := Classical.decPred _
      (rangeIndices n rg).filter fun j ↦ decide (kernelPredicate k c r (pts j))
  | .branch box rg children =>
      let _ := Classical.propDecidable (boxContainedInKernel k box c r)
      let _ := Classical.propDecidable (boxIntersectsKernel k box c r)
      if boxContainedInKernel k box c r then
        rangeIndices n rg
      else if boxIntersectsKernel k box c r then
        (List.finRange 8).flatMap fun oct ↦ neighboursPrune k pts c r (children oct)
      else []

/-- Range-compressed linear-octree search `neighboursStruct` (`main.tex:560`): replaces Step 1a
of `neighboursPrune` with a single `IndexRange` emission `[rg]`, returning a list of contiguous
index ranges traversed via `flattenRanges`. -/
noncomputable def neighboursStruct {n : ℕ} (k : KernelKind)
    (pts : Fin n → EuclideanSpace ℝ (Fin 3)) (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    LinearOctree → List IndexRange
  | .leaf _ rg =>
      let _ : DecidablePred (kernelPredicate k c r) := Classical.decPred _
      ((rangeIndices n rg).filter fun j ↦ decide (kernelPredicate k c r (pts j))).map
        fun j ↦ ⟨j.val, j.val + 1, Nat.le_succ _⟩
  | .branch box rg children =>
      let _ := Classical.propDecidable (boxContainedInKernel k box c r)
      let _ := Classical.propDecidable (boxIntersectsKernel k box c r)
      if boxContainedInKernel k box c r then
        [rg]
      else if boxIntersectsKernel k box c r then
        (List.finRange 8).flatMap fun oct ↦ neighboursStruct k pts c r (children oct)
      else []

/-- Exact membership characterization and duplicate-freedom for `neighboursLin`. -/
theorem neighboursLin_spec {n : ℕ} (k : KernelKind)
    {pts : Fin n → EuclideanSpace ℝ (Fin 3)} (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    {t : LinearOctree} (ht : ValidLinearOctree pts t) :
    (neighboursLin k pts c r t).Nodup ∧
    ∀ j : Fin n, j ∈ neighboursLin k pts c r t ↔
      t.range.start ≤ j.val ∧ j.val < t.range.stop ∧ kernelPredicate k c r (pts j) := by
  induction t with
  | leaf box rg =>
    classical
    refine ⟨(nodup_rangeIndices n rg).filter _, fun j ↦ ?_⟩
    simp only [neighboursLin, LinearOctree.range, List.mem_filter, mem_rangeIndices_iff,
      decide_eq_true_eq, and_assoc]
  | branch box rg children ih =>
    classical
    simp only [neighboursLin, LinearOctree.range]
    split_ifs with hinter
    · have hch_spec : ∀ oct : Fin 8, (neighboursLin k pts c r (children oct)).Nodup ∧
          ∀ j : Fin n, j ∈ neighboursLin k pts c r (children oct) ↔
            (children oct).range.start ≤ j.val ∧ j.val < (children oct).range.stop ∧
              kernelPredicate k c r (pts j) := fun oct ↦ ih oct (ht.2.2.1 oct)
      obtain ⟨hpart, hdisj⟩ := ht.branch_child_partition
      have hnodup : ((List.finRange 8).flatMap
          fun oct ↦ neighboursLin k pts c r (children oct)).Nodup := by
        rw [List.nodup_flatMap]
        refine ⟨fun oct _ ↦ (hch_spec oct).1, ?_⟩
        exact (List.nodup_finRange 8).imp fun {o₁ o₂} hne j hj₁ hj₂ ↦ by
          have h1 := (hch_spec o₁).2 j |>.mp hj₁
          have h2 := (hch_spec o₂).2 j |>.mp hj₂
          exact hdisj o₁ o₂ hne j ⟨h1.1, h1.2.1, h2.1, h2.2.1⟩
      refine ⟨hnodup, fun j ↦ ?_⟩
      simp only [List.mem_flatMap, List.mem_finRange, true_and]
      constructor
      · rintro ⟨oct, hj⟩
        have h := (hch_spec oct).2 j |>.mp hj
        have hr := (hpart j).mpr ⟨oct, h.1, h.2.1⟩
        exact ⟨hr.1, hr.2, h.2.2⟩
      · rintro ⟨hlo, hhi, hker⟩
        obtain ⟨oct, hclo, hchi⟩ := (hpart j).mp ⟨hlo, hhi⟩
        exact ⟨oct, (hch_spec oct).2 j |>.mpr ⟨hclo, hchi, hker⟩⟩
    · refine ⟨List.nodup_nil, fun j ↦ ?_⟩
      simp only [List.not_mem_nil, false_iff]
      rintro ⟨hlo, hhi, hker⟩
      have hbox := ht.mem_closedBox_of_mem_range hlo hhi
      have hne : (closedBox box ∩ kernelRegion k c r).Nonempty :=
        ⟨pts j, hbox, mem_kernelRegion_iff.mpr hker⟩
      exact hinter ((boxIntersectsKernel_iff k box c r).mpr hne)

/-- Exact membership characterization and duplicate-freedom for `neighboursPrune`
(`main.tex:545-556`). -/
theorem neighboursPrune_spec {n : ℕ} (k : KernelKind)
    {pts : Fin n → EuclideanSpace ℝ (Fin 3)} (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    {t : LinearOctree} (ht : ValidLinearOctree pts t) :
    (neighboursPrune k pts c r t).Nodup ∧
    ∀ j : Fin n, j ∈ neighboursPrune k pts c r t ↔
      t.range.start ≤ j.val ∧ j.val < t.range.stop ∧ kernelPredicate k c r (pts j) := by
  induction t with
  | leaf box rg =>
    classical
    refine ⟨(nodup_rangeIndices n rg).filter _, fun j ↦ ?_⟩
    simp only [neighboursPrune, LinearOctree.range, List.mem_filter, mem_rangeIndices_iff,
      decide_eq_true_eq, and_assoc]
  | branch box rg children ih =>
    classical
    simp only [neighboursPrune, LinearOctree.range]
    split_ifs with hcont hinter
    · refine ⟨nodup_rangeIndices n rg, fun j ↦ ?_⟩
      rw [mem_rangeIndices_iff]
      have hsub := (boxContainedInKernel_iff k box c r).mp hcont
      constructor
      · rintro ⟨hlo, hhi⟩
        exact ⟨hlo, hhi, mem_kernelRegion_iff.mp (hsub (ht.mem_closedBox_of_mem_range hlo hhi))⟩
      · rintro ⟨hlo, hhi, _⟩
        exact ⟨hlo, hhi⟩
    · have hch_spec : ∀ oct : Fin 8, (neighboursPrune k pts c r (children oct)).Nodup ∧
          ∀ j : Fin n, j ∈ neighboursPrune k pts c r (children oct) ↔
            (children oct).range.start ≤ j.val ∧ j.val < (children oct).range.stop ∧
              kernelPredicate k c r (pts j) := fun oct ↦ ih oct (ht.2.2.1 oct)
      obtain ⟨hpart, hdisj⟩ := ht.branch_child_partition
      have hnodup : ((List.finRange 8).flatMap
          fun oct ↦ neighboursPrune k pts c r (children oct)).Nodup := by
        rw [List.nodup_flatMap]
        refine ⟨fun oct _ ↦ (hch_spec oct).1, ?_⟩
        exact (List.nodup_finRange 8).imp fun {o₁ o₂} hne j hj₁ hj₂ ↦ by
          have h1 := (hch_spec o₁).2 j |>.mp hj₁
          have h2 := (hch_spec o₂).2 j |>.mp hj₂
          exact hdisj o₁ o₂ hne j ⟨h1.1, h1.2.1, h2.1, h2.2.1⟩
      refine ⟨hnodup, fun j ↦ ?_⟩
      simp only [List.mem_flatMap, List.mem_finRange, true_and]
      constructor
      · rintro ⟨oct, hj⟩
        have h := (hch_spec oct).2 j |>.mp hj
        have hr := (hpart j).mpr ⟨oct, h.1, h.2.1⟩
        exact ⟨hr.1, hr.2, h.2.2⟩
      · rintro ⟨hlo, hhi, hker⟩
        obtain ⟨oct, hclo, hchi⟩ := (hpart j).mp ⟨hlo, hhi⟩
        exact ⟨oct, (hch_spec oct).2 j |>.mpr ⟨hclo, hchi, hker⟩⟩
    · refine ⟨List.nodup_nil, fun j ↦ ?_⟩
      simp only [List.not_mem_nil, false_iff]
      rintro ⟨hlo, hhi, hker⟩
      have hbox := ht.mem_closedBox_of_mem_range hlo hhi
      have hne : (closedBox box ∩ kernelRegion k c r).Nonempty :=
        ⟨pts j, hbox, mem_kernelRegion_iff.mpr hker⟩
      exact hinter ((boxIntersectsKernel_iff k box c r).mpr hne)

/-- Exact equivalence between `neighboursStruct` (after iterating via `flattenRanges`) and
`neighboursPrune` (`main.tex:560`). -/
theorem flattenRanges_neighboursStruct_eq_neighboursPrune {n : ℕ} (k : KernelKind)
    (pts : Fin n → EuclideanSpace ℝ (Fin 3)) (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    (t : LinearOctree) :
    flattenRanges n (neighboursStruct k pts c r t) = neighboursPrune k pts c r t := by
  induction t with
  | leaf box rg =>
    classical
    simp only [neighboursStruct, neighboursPrune, flattenRanges, List.flatMap_map]
    have hsingle : ∀ j : Fin n, rangeIndices n ⟨j.val, j.val + 1, Nat.le_succ _⟩ = [j] := by
      intro j
      have hnodup := nodup_rangeIndices n ⟨j.val, j.val + 1, Nat.le_succ _⟩
      have hmem : ∀ x : Fin n, x ∈ rangeIndices n ⟨j.val, j.val + 1, Nat.le_succ _⟩ ↔ x = j := by
        intro x
        rw [mem_rangeIndices_iff]
        dsimp only
        constructor
        · intro hx; exact Fin.ext (by omega)
        · rintro rfl; omega
      have hperm : (rangeIndices n ⟨j.val, j.val + 1, Nat.le_succ _⟩).Perm [j] :=
        (List.perm_ext_iff_of_nodup hnodup (List.nodup_singleton j)).mpr fun x ↦ by
          rw [hmem, List.mem_singleton]
      exact List.Perm.eq_singleton hperm
    simp only [hsingle]
    rw [List.flatMap_singleton']
  | branch box rg children ih =>
    classical
    simp only [neighboursStruct, neighboursPrune, flattenRanges]
    split_ifs
    · simp
    · rw [List.flatMap_assoc]
      congr 1
      funext oct
      exact ih oct
    · simp

/-- Exact `List.Perm` equivalence between `neighboursPrune` and `neighboursLin`. -/
theorem neighboursPrune_perm_neighboursLin {n : ℕ} (k : KernelKind)
    {pts : Fin n → EuclideanSpace ℝ (Fin 3)} (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    {t : LinearOctree} (ht : ValidLinearOctree pts t) :
    (neighboursPrune k pts c r t).Perm (neighboursLin k pts c r t) := by
  have hp := neighboursPrune_spec k c r ht
  have hl := neighboursLin_spec k c r ht
  exact (List.perm_ext_iff_of_nodup hp.1 hl.1).mpr fun j ↦ (hp.2 j).trans (hl.2 j).symm

/-- Exact `Finset` correctness of `neighboursLin` against `searchKernel` (`main.tex:356-373`). -/
theorem neighboursLin_image_eq_searchKernel {n : ℕ} (k : KernelKind)
    {pts : Fin n → EuclideanSpace ℝ (Fin 3)} (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    {root : LinearOctree} (hroot : ValidLinearOctree pts root)
    (hfull : root.range = ⟨0, n, Nat.zero_le n⟩) :
    (neighboursLin k pts c r root).toFinset.image pts =
      searchKernel k (Finset.univ.image pts) c r := by
  ext p
  simp only [Finset.mem_image, List.mem_toFinset, mem_searchKernel_iff, Finset.mem_univ, true_and]
  have hspec := (neighboursLin_spec k c r hroot).2
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, rfl⟩, (hspec j).mp hj |>.2.2⟩
  · rintro ⟨⟨j, rfl⟩, hker⟩
    refine ⟨j, (hspec j).mpr ?_, rfl⟩
    rw [hfull]
    exact ⟨Nat.zero_le _, j.isLt, hker⟩

/-- Exact `Finset` correctness of `neighboursPrune` against `searchKernel` (`main.tex:545-556`). -/
theorem neighboursPrune_image_eq_searchKernel {n : ℕ} (k : KernelKind)
    {pts : Fin n → EuclideanSpace ℝ (Fin 3)} (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    {root : LinearOctree} (hroot : ValidLinearOctree pts root)
    (hfull : root.range = ⟨0, n, Nat.zero_le n⟩) :
    (neighboursPrune k pts c r root).toFinset.image pts =
      searchKernel k (Finset.univ.image pts) c r := by
  rw [← neighboursLin_image_eq_searchKernel k c r hroot hfull]
  congr 1
  ext x
  simp only [List.mem_toFinset]
  exact (neighboursPrune_perm_neighboursLin k c r hroot).mem_iff

/-- Exact `Finset` correctness of `neighboursStruct` (after iterating via `flattenRanges`)
against `searchKernel` (`main.tex:560`). -/
theorem neighboursStruct_image_eq_searchKernel {n : ℕ} (k : KernelKind)
    {pts : Fin n → EuclideanSpace ℝ (Fin 3)} (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    {root : LinearOctree} (hroot : ValidLinearOctree pts root)
    (hfull : root.range = ⟨0, n, Nat.zero_le n⟩) :
    (flattenRanges n (neighboursStruct k pts c r root)).toFinset.image pts =
      searchKernel k (Finset.univ.image pts) c r := by
  rw [flattenRanges_neighboursStruct_eq_neighboursPrune]
  exact neighboursPrune_image_eq_searchKernel k c r hroot hfull

/-- Range-compression property of `neighboursStruct` (`main.tex:560`): whenever a branch box is
fully contained in the kernel (`O ⊆ 𝒩`), `neighboursStruct` emits a single `IndexRange` `[rg]`
of length `1`, independent of `rg.size`. -/
theorem neighboursStruct_branch_of_contained {n : ℕ} (k : KernelKind)
    (pts : Fin n → EuclideanSpace ℝ (Fin 3)) (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    (box : BoxIntegral.Box (Fin 3)) (rg : IndexRange) (children : Fin 8 → LinearOctree)
    (hcont : boxContainedInKernel k box c r) :
    neighboursStruct k pts c r (.branch box rg children) = [rg] := by
  classical
  simp [neighboursStruct, hcont]

end Papers.arxiv_2603_06771

end
