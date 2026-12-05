module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Limasset, "ZOR filters: fast and
   smaller than fuse filters", arXiv:2602.03525, https://arxiv.org/abs/2602.03525. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Fold
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.LawfulXor.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Lemmas

/-!
# ZOR Filters: Core Definitions

Core mathematical objects for Antoine Limasset's *ZOR filters: fast and smaller than fuse filters*
(`arXiv:2602.03525`, Section 2.1–2.3, `main.tex` lines 120–209).

## Main definitions

- `xorFold`: bitwise XOR fold of a cell-valued function over a finite set of indices, specialized
  to `BitVec F` via `LawfulXor`.
- `SegmentHash`: consecutive-segment fuse hashing into an array of `numSegs * segSize` cells
  partitioned into `numSegs` disjoint segments of size `segSize` (`main.tex:129`).
- `incidentKeys`, `cellDeg`, `activeCells`, `degOneCells`, `minActiveDeg`, `minDegCells`,
  `neighborCells`: incidence hypergraph and active-cell degrees (`main.tex:131–150, 178–182`).
- `IsPeelingList`, `IsPeelingOrder`, `reverseAssign`, `xorQuery`: peeling/linking order,
  reverse cell-payload assignment, and XOR membership query (`main.tex:128, 132–138`).
- `deg2Score`, `sumScore`, `maxScore`, `vecScore`, `InterventionPolicy`, `selectInterventionCell`:
  intervention-cell scoring functions and deterministic tie-breaking policies (`main.tex:186–207`).

## Main results

- `xorFold_update_solve`: updating a single cell `v ∈ s` to `target ^^^ xorFold f (s.erase v)`
  yields `xorFold f' s = target` (`main.tex:136–138`).
- `SegmentHash.card_cellSet`, `SegmentHash.cellSet_locality`: consecutive-segment hashing yields
  `arity` distinct cells within a contiguous window of size `arity * segSize` (`main.tex:129`).
- `minActiveDeg_ge_two_of_degOneCells_empty`: when active keys remain and no degree-1 cell exists,
  the minimal active cell degree satisfies `2 ≤ minActiveDeg H R` (`main.tex:150`).
- `selectInterventionCell_mem`: deterministic bounded-scan policy selection returns a candidate
  cell from `minDegCells H R` (`main.tex:198–207`).
-/

public section

namespace Papers.arxiv_2602_03525

open Finset

section XorFold

variable {ι α : Type*} [XorOp α] [Zero α] [LawfulXor α]

/-- Bitwise XOR fold of `f` over a finite set `s`, using `LawfulXor` commutativity and
associativity. -/
def xorFold (f : ι → α) (s : Finset ι) : α :=
  s.fold XorOp.xor 0 f

@[simp]
theorem xorFold_empty (f : ι → α) : xorFold f (∅ : Finset ι) = 0 := by
  simp [xorFold]

@[simp]
theorem xorFold_singleton (f : ι → α) (a : ι) : xorFold f ({a} : Finset ι) = f a := by
  simp only [xorFold, Finset.fold_singleton]
  exact LawfulXor.xor_zero (f a)

theorem xorFold_insert [DecidableEq ι] (f : ι → α) {a : ι} {s : Finset ι} (ha : a ∉ s) :
    xorFold f (insert a s) = f a ^^^ xorFold f s :=
  Finset.fold_insert (op := XorOp.xor) (b := (0 : α)) (f := f) ha

theorem xorFold_congr {f g : ι → α} {s : Finset ι} (h : ∀ i ∈ s, f i = g i) :
    xorFold f s = xorFold g s := by
  simpa [xorFold] using Finset.fold_congr (op := XorOp.xor) (b := (0 : α)) h

theorem xorFold_insert_erase [DecidableEq ι] (f : ι → α) {a : ι} {s : Finset ι} (ha : a ∈ s) :
    f a ^^^ xorFold f (s.erase a) = xorFold f s := by
  rw [← xorFold_insert f (Finset.notMem_erase a s), Finset.insert_erase ha]

theorem xorFold_erase [DecidableEq ι] (f : ι → α) {a : ι} {s : Finset ι} (ha : a ∈ s) :
    xorFold f (s.erase a) = f a ^^^ xorFold f s := by
  rw [← xorFold_insert_erase f ha, xor_cancel_left]

theorem xorFold_update_of_notMem [DecidableEq ι] (f : ι → α) {a : ι} {s : Finset ι}
    (ha : a ∉ s) (val : α) :
    xorFold (Function.update f a val) s = xorFold f s :=
  xorFold_congr fun i hi ↦ Function.update_of_ne (fun h ↦ ha (by rwa [← h])) val f

theorem xorFold_update_of_mem [DecidableEq ι] (f : ι → α) {a : ι} {s : Finset ι}
    (ha : a ∈ s) (val : α) :
    xorFold (Function.update f a val) s = val ^^^ xorFold f (s.erase a) := by
  rw [← xorFold_insert_erase (Function.update f a val) ha, Function.update_self,
    xorFold_update_of_notMem f (Finset.notMem_erase a s)]

/-- Updating a single cell `a ∈ s` to `target ^^^ xorFold f (s.erase a)` solves the XOR equation
over `s` (`main.tex:136–138`). -/
theorem xorFold_update_solve [DecidableEq ι] (f : ι → α) {a : ι} {s : Finset ι}
    (ha : a ∈ s) (target : α) :
    xorFold (Function.update f a (target ^^^ xorFold f (s.erase a))) s = target := by
  rw [xorFold_update_of_mem f ha, LawfulXor.xor_assoc, LawfulXor.xor_self, LawfulXor.xor_zero]

end XorFold

section SegmentHash

/-- Fuse-filter consecutive-segment hash layout (`main.tex:129`): an array of `numSegs * segSize`
cells is partitioned into `numSegs` disjoint segments of size `segSize`, and each key `x` selects
one location in each of `arity` consecutive segments starting at `startSeg x`. -/
@[ext]
structure SegmentHash (K : Type*) (numSegs segSize arity : ℕ) where
  /-- Starting segment index for each key. -/
  startSeg : K → Fin (numSegs - arity + 1)
  /-- Within-segment offset for each of the `arity` consecutive segments. -/
  offset : K → Fin arity → Fin segSize

namespace SegmentHash

variable {K : Type*} {numSegs segSize arity : ℕ}

/-- The `i`-th cell location `h_i(x) ∈ Fin (numSegs * segSize)` assigned to key `x` in segment
`startSeg x + i`. -/
def cellIdx (sh : SegmentHash K numSegs segSize arity) (hArity : arity ≤ numSegs)
    (x : K) (i : Fin arity) : Fin (numSegs * segSize) :=
  ⟨((sh.startSeg x).val + i.val) * segSize + (sh.offset x i).val, by
    have hseg : (sh.startSeg x).val + i.val < numSegs := by
      have h1 := (sh.startSeg x).isLt
      have h2 := i.isLt
      omega
    have hoff := (sh.offset x i).isLt
    have hmul : ((sh.startSeg x).val + i.val + 1) * segSize ≤ numSegs * segSize :=
      Nat.mul_le_mul_right segSize hseg
    have hexp :
        ((sh.startSeg x).val + i.val) * segSize + segSize =
          ((sh.startSeg x).val + i.val + 1) * segSize :=
      (Nat.succ_mul ((sh.startSeg x).val + i.val) segSize).symm
    omega⟩

theorem cellIdx_val (sh : SegmentHash K numSegs segSize arity) (hArity : arity ≤ numSegs)
    (x : K) (i : Fin arity) :
    (sh.cellIdx hArity x i).val =
      ((sh.startSeg x).val + i.val) * segSize + (sh.offset x i).val := by
  simp [cellIdx]

/-- Locations in distinct consecutive segments are pairwise distinct (`main.tex:129`). -/
theorem cellIdx_injective (sh : SegmentHash K numSegs segSize arity) (hArity : arity ≤ numSegs)
    (x : K) : Function.Injective (sh.cellIdx hArity x) := by
  intro i j hij
  have hval : (sh.cellIdx hArity x i).val = (sh.cellIdx hArity x j).val :=
    congrArg Fin.val hij
  rw [cellIdx_val, cellIdx_val] at hval
  have hi := (sh.offset x i).isLt
  have hj := (sh.offset x j).isLt
  have hs : 0 < segSize := Nat.pos_of_ne_zero (by omega)
  have hdiv :
      ((sh.offset x i).val + ((sh.startSeg x).val + i.val) * segSize) / segSize =
        ((sh.offset x j).val + ((sh.startSeg x).val + j.val) * segSize) / segSize :=
    congrArg (· / segSize) (by omega)
  rw [Nat.add_mul_div_right _ _ hs, Nat.add_mul_div_right _ _ hs,
    Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj] at hdiv
  exact Fin.ext (by omega)

/-- The set `H(x) ⊆ {0, ..., m - 1}` of cells associated to key `x` under consecutive-segment
hashing. -/
def cellSet (sh : SegmentHash K numSegs segSize arity) (hArity : arity ≤ numSegs)
    (x : K) : Finset (Fin (numSegs * segSize)) :=
  Finset.univ.image (sh.cellIdx hArity x)

theorem mem_cellSet_iff (sh : SegmentHash K numSegs segSize arity) (hArity : arity ≤ numSegs)
    (x : K) (u : Fin (numSegs * segSize)) :
    u ∈ sh.cellSet hArity x ↔ ∃ i : Fin arity, sh.cellIdx hArity x i = u := by
  simp [cellSet]

/-- Consecutive-segment hashing maps every key to exactly `arity` distinct cells. -/
theorem card_cellSet (sh : SegmentHash K numSegs segSize arity) (hArity : arity ≤ numSegs)
    (x : K) : (sh.cellSet hArity x).card = arity := by
  rw [cellSet, Finset.card_image_of_injective _ (sh.cellIdx_injective hArity x), Finset.card_univ,
    Fintype.card_fin]

theorem cellSet_nonempty (sh : SegmentHash K numSegs segSize arity) (hArity : arity ≤ numSegs)
    (hpos : 0 < arity) (x : K) : (sh.cellSet hArity x).Nonempty :=
  Finset.card_pos.mp (by rw [sh.card_cellSet hArity x]; exact hpos)

/-- Cache locality: all `arity` cells probed for key `x` lie within a contiguous window of
`arity * segSize` array positions (`main.tex:129`). -/
theorem cellSet_locality (sh : SegmentHash K numSegs segSize arity) (hArity : arity ≤ numSegs)
    (x : K) {u v : Fin (numSegs * segSize)}
    (hu : u ∈ sh.cellSet hArity x) (hv : v ∈ sh.cellSet hArity x) :
    u.val < v.val + arity * segSize := by
  rcases (sh.mem_cellSet_iff hArity x u).mp hu with ⟨i, rfl⟩
  rcases (sh.mem_cellSet_iff hArity x v).mp hv with ⟨j, rfl⟩
  rw [cellIdx_val, cellIdx_val]
  have hi := i.isLt
  have hoffi := (sh.offset x i).isLt
  have h1 : ((sh.startSeg x).val + i.val + 1) * segSize ≤
      ((sh.startSeg x).val + arity) * segSize :=
    Nat.mul_le_mul_right segSize (by omega)
  have h2 : (sh.startSeg x).val * segSize ≤ ((sh.startSeg x).val + j.val) * segSize :=
    Nat.mul_le_mul_right segSize (Nat.le_add_right _ _)
  have h3 : ((sh.startSeg x).val + i.val) * segSize + segSize =
      ((sh.startSeg x).val + i.val + 1) * segSize :=
    (Nat.succ_mul ((sh.startSeg x).val + i.val) segSize).symm
  have h4 : ((sh.startSeg x).val + arity) * segSize =
      (sh.startSeg x).val * segSize + arity * segSize := Nat.add_mul _ _ _
  omega

end SegmentHash

end SegmentHash

section Hypergraph

variable {K : Type*} {m : ℕ}

/-- The set `I_R(v) = {x ∈ R | v ∈ H(x)}` of active keys incident to cell `v`
(`main.tex:131, 178`). -/
def incidentKeys (H : K → Finset (Fin m)) (R : Finset K) (v : Fin m) : Finset K :=
  R.filter fun x ↦ v ∈ H x

theorem mem_incidentKeys_iff {H : K → Finset (Fin m)} {R : Finset K} {v : Fin m} {x : K} :
    x ∈ incidentKeys H R v ↔ x ∈ R ∧ v ∈ H x := by
  simp [incidentKeys]

theorem incidentKeys_subset (H : K → Finset (Fin m)) (R : Finset K) (v : Fin m) :
    incidentKeys H R v ⊆ R := by
  simp [incidentKeys]

@[simp]
theorem incidentKeys_empty (H : K → Finset (Fin m)) (v : Fin m) :
    incidentKeys H ∅ v = ∅ := by
  simp [incidentKeys]

theorem incidentKeys_sdiff [DecidableEq K] (H : K → Finset (Fin m)) (R D : Finset K) (v : Fin m) :
    incidentKeys H (R \ D) v = incidentKeys H R v \ D := by
  ext x
  simp only [mem_incidentKeys_iff, Finset.mem_sdiff]
  tauto

theorem incidentKeys_erase [DecidableEq K] (H : K → Finset (Fin m)) (R : Finset K)
    (x : K) (v : Fin m) :
    incidentKeys H (R.erase x) v = (incidentKeys H R v).erase x := by
  ext y
  simp only [mem_incidentKeys_iff, Finset.mem_erase]
  tauto

/-- The current degree `d_R(v) = |I_R(v)|` of cell `v` (`main.tex:132, 178`). -/
def cellDeg (H : K → Finset (Fin m)) (R : Finset K) (v : Fin m) : ℕ :=
  (incidentKeys H R v).card

theorem cellDeg_eq_card_incidentKeys (H : K → Finset (Fin m)) (R : Finset K) (v : Fin m) :
    cellDeg H R v = (incidentKeys H R v).card := by
  simp [cellDeg]

theorem cellDeg_pos_iff {H : K → Finset (Fin m)} {R : Finset K} {v : Fin m} :
    0 < cellDeg H R v ↔ (incidentKeys H R v).Nonempty := by
  simp [cellDeg]

theorem cellDeg_eq_zero_iff {H : K → Finset (Fin m)} {R : Finset K} {v : Fin m} :
    cellDeg H R v = 0 ↔ ∀ x ∈ R, v ∉ H x := by
  simp [cellDeg, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, mem_incidentKeys_iff]

theorem cellDeg_eq_one_iff {H : K → Finset (Fin m)} {R : Finset K} {v : Fin m} :
    cellDeg H R v = 1 ↔ ∃ x, incidentKeys H R v = {x} := by
  simpa [cellDeg] using Finset.card_eq_one (s := incidentKeys H R v)

@[simp]
theorem cellDeg_empty (H : K → Finset (Fin m)) (v : Fin m) :
    cellDeg H ∅ v = 0 := by
  simp [cellDeg]

/-- The set of currently active cells (cells with degree at least 1, `main.tex:141, 171`). -/
def activeCells (H : K → Finset (Fin m)) (R : Finset K) : Finset (Fin m) :=
  Finset.univ.filter fun v ↦ 0 < cellDeg H R v

theorem mem_activeCells_iff {H : K → Finset (Fin m)} {R : Finset K} {v : Fin m} :
    v ∈ activeCells H R ↔ 0 < cellDeg H R v := by
  simp [activeCells]

theorem activeCells_nonempty_of_nonempty {H : K → Finset (Fin m)} {R : Finset K}
    (hR : R.Nonempty) (hH : ∀ x ∈ R, (H x).Nonempty) :
    (activeCells H R).Nonempty := by
  rcases hR with ⟨x, hx⟩
  rcases hH x hx with ⟨v, hv⟩
  refine ⟨v, mem_activeCells_iff.mpr (cellDeg_pos_iff.mpr ⟨x, mem_incidentKeys_iff.mpr ⟨hx, hv⟩⟩)⟩

/-- The set of cells currently having degree 1 (the peel queue, `main.tex:132, 147`). -/
def degOneCells (H : K → Finset (Fin m)) (R : Finset K) : Finset (Fin m) :=
  Finset.univ.filter fun v ↦ cellDeg H R v = 1

theorem mem_degOneCells_iff {H : K → Finset (Fin m)} {R : Finset K} {v : Fin m} :
    v ∈ degOneCells H R ↔ cellDeg H R v = 1 := by
  simp [degOneCells]

theorem degOneCells_subset_activeCells (H : K → Finset (Fin m)) (R : Finset K) :
    degOneCells H R ⊆ activeCells H R := by
  intro v hv
  rw [mem_activeCells_iff, mem_degOneCells_iff.mp hv]
  exact Nat.zero_lt_one

/-- Minimal current degree `d_min = min_{u active} d(u)` among active cells (`main.tex:150`);
returns `0` when no active cell exists. -/
def minActiveDeg (H : K → Finset (Fin m)) (R : Finset K) : ℕ :=
  if h : (activeCells H R).Nonempty then
    (activeCells H R).inf' h (cellDeg H R)
  else
    0

theorem minActiveDeg_le_of_mem_activeCells {H : K → Finset (Fin m)} {R : Finset K}
    {v : Fin m} (hv : v ∈ activeCells H R) :
    minActiveDeg H R ≤ cellDeg H R v := by
  have hne : (activeCells H R).Nonempty := ⟨v, hv⟩
  simp only [minActiveDeg, hne, ↓reduceDIte]
  exact Finset.inf'_le (cellDeg H R) hv

theorem exists_mem_activeCells_cellDeg_eq_minActiveDeg {H : K → Finset (Fin m)} {R : Finset K}
    (hne : (activeCells H R).Nonempty) :
    ∃ v ∈ activeCells H R, cellDeg H R v = minActiveDeg H R := by
  simp only [minActiveDeg, hne, ↓reduceDIte]
  rcases Finset.exists_mem_eq_inf' hne (cellDeg H R) with ⟨v, hv, hdeg⟩
  exact ⟨v, hv, hdeg.symm⟩

theorem minActiveDeg_pos_of_nonempty {H : K → Finset (Fin m)} {R : Finset K}
    (hne : (activeCells H R).Nonempty) :
    0 < minActiveDeg H R := by
  rcases exists_mem_activeCells_cellDeg_eq_minActiveDeg hne with ⟨v, hv, hdeg⟩
  rw [← hdeg]
  exact mem_activeCells_iff.mp hv

/-- When active cells remain and no degree-1 cell exists, every active cell has degree at least 2
and `2 ≤ minActiveDeg H R` (`main.tex:141, 150`). -/
theorem minActiveDeg_ge_two_of_degOneCells_empty {H : K → Finset (Fin m)} {R : Finset K}
    (hne : (activeCells H R).Nonempty) (hno1 : degOneCells H R = ∅) :
    2 ≤ minActiveDeg H R := by
  rcases exists_mem_activeCells_cellDeg_eq_minActiveDeg hne with ⟨v, hv, hdeg⟩
  have hpos : 0 < cellDeg H R v := mem_activeCells_iff.mp hv
  have hne1 : cellDeg H R v ≠ 1 := by
    intro h1
    have hmem : v ∈ degOneCells H R := mem_degOneCells_iff.mpr h1
    rw [hno1] at hmem
    exact Finset.notMem_empty v hmem
  omega

/-- The set of active cells achieving minimal current degree (`main.tex:148–150, 176`). -/
def minDegCells (H : K → Finset (Fin m)) (R : Finset K) : Finset (Fin m) :=
  (activeCells H R).filter fun v ↦ cellDeg H R v = minActiveDeg H R

theorem mem_minDegCells_iff {H : K → Finset (Fin m)} {R : Finset K} {v : Fin m} :
    v ∈ minDegCells H R ↔ v ∈ activeCells H R ∧ cellDeg H R v = minActiveDeg H R := by
  simp [minDegCells]

theorem minDegCells_subset_activeCells (H : K → Finset (Fin m)) (R : Finset K) :
    minDegCells H R ⊆ activeCells H R := by
  simp [minDegCells]

theorem minDegCells_nonempty {H : K → Finset (Fin m)} {R : Finset K}
    (hne : (activeCells H R).Nonempty) : (minDegCells H R).Nonempty := by
  rcases exists_mem_activeCells_cellDeg_eq_minActiveDeg hne with ⟨v, hv, hdeg⟩
  exact ⟨v, mem_minDegCells_iff.mpr ⟨hv, hdeg⟩⟩

theorem degOneCells_eq_minDegCells_of_nonempty {H : K → Finset (Fin m)} {R : Finset K}
    (h1 : (degOneCells H R).Nonempty) :
    minDegCells H R = degOneCells H R := by
  rcases h1 with ⟨v₀, hv₀⟩
  have hact₀ : v₀ ∈ activeCells H R := degOneCells_subset_activeCells H R hv₀
  have hmin_le : minActiveDeg H R ≤ 1 := by
    calc minActiveDeg H R ≤ cellDeg H R v₀ := minActiveDeg_le_of_mem_activeCells hact₀
      _ = 1 := mem_degOneCells_iff.mp hv₀
  have hmin_pos : 0 < minActiveDeg H R := minActiveDeg_pos_of_nonempty ⟨v₀, hact₀⟩
  have hmin_eq : minActiveDeg H R = 1 := by omega
  ext v
  simp only [mem_minDegCells_iff, mem_activeCells_iff, mem_degOneCells_iff, hmin_eq]
  omega

/-- The neighborhood `N(v) = {u ≠ v : ∃ x ∈ I(v), u ∈ H(x)}` of cells sharing an active key
with `v` (`main.tex:181`). -/
def neighborCells (H : K → Finset (Fin m)) (R : Finset K) (v : Fin m) : Finset (Fin m) :=
  ((incidentKeys H R v).biUnion H).erase v

theorem mem_neighborCells_iff {H : K → Finset (Fin m)} {R : Finset K} {v u : Fin m} :
    u ∈ neighborCells H R v ↔ u ≠ v ∧ ∃ x ∈ incidentKeys H R v, u ∈ H x := by
  simp [neighborCells]

end Hypergraph

section PeelingAndQuery

variable {K : Type*} {m F : ℕ}

/-- A valid peeling (linking) list `L = [(x₁, v₁), ..., (xₖ, vₖ)]`: each linked cell `vᵢ` belongs
to `H(xᵢ)` and is not incident to any later key `xⱼ` (`j > i`) (`main.tex:132–138`). -/
inductive IsPeelingList (H : K → Finset (Fin m)) : List (K × Fin m) → Prop
  | nil : IsPeelingList H []
  | cons {x : K} {v : Fin m} {rest : List (K × Fin m)}
      (hv : v ∈ H x)
      (hfresh : ∀ p ∈ rest, v ∉ H p.1)
      (hrest : IsPeelingList H rest) :
      IsPeelingList H ((x, v) :: rest)

/-- `L` is a valid peeling order for key set `S'` if `IsPeelingList H L` holds and the keys in `L`
are precisely `S'` (`main.tex:132–138`). -/
def IsPeelingOrder [DecidableEq K] (H : K → Finset (Fin m))
    (S' : Finset K) (L : List (K × Fin m)) : Prop :=
  IsPeelingList H L ∧ (L.map Prod.fst).toFinset = S'

theorem isPeelingOrder_iff [DecidableEq K] {H : K → Finset (Fin m)}
    {S' : Finset K} {L : List (K × Fin m)} :
    IsPeelingOrder H S' L ↔ IsPeelingList H L ∧ (L.map Prod.fst).toFinset = S' :=
  Iff.rfl

/-- Reverse-order cell assignment (`main.tex:134–138`): processing `L` from back to front, each
pair `(x, v)` sets `T[v] ← f(x) ⊕ ⨁_{u ∈ H(x) \ {v}} T[u]`. -/
def reverseAssign (H : K → Finset (Fin m)) (f : K → BitVec F)
    (L : List (K × Fin m)) (T₀ : Fin m → BitVec F) : Fin m → BitVec F :=
  L.foldr (fun p T ↦ Function.update T p.2 (f p.1 ^^^ xorFold T ((H p.1).erase p.2))) T₀

@[simp]
theorem reverseAssign_nil (H : K → Finset (Fin m)) (f : K → BitVec F)
    (T₀ : Fin m → BitVec F) :
    reverseAssign H f [] T₀ = T₀ := by
  simp [reverseAssign]

@[simp]
theorem reverseAssign_cons (H : K → Finset (Fin m)) (f : K → BitVec F)
    (p : K × Fin m) (rest : List (K × Fin m)) (T₀ : Fin m → BitVec F) :
    reverseAssign H f (p :: rest) T₀ =
      Function.update (reverseAssign H f rest T₀) p.2
        (f p.1 ^^^ xorFold (reverseAssign H f rest T₀) ((H p.1).erase p.2)) := by
  simp [reverseAssign]

/-- XOR / fuse / pure-ZOR membership query (`main.tex:128`): returns `true` iff
`⨁_{u ∈ H(y)} T[u] = f(y)`. -/
def xorQuery (H : K → Finset (Fin m)) (f : K → BitVec F)
    (T : Fin m → BitVec F) (y : K) : Bool :=
  decide (xorFold T (H y) = f y)

theorem xorQuery_eq_true_iff {H : K → Finset (Fin m)} {f : K → BitVec F}
    {T : Fin m → BitVec F} {y : K} :
    xorQuery H f T y = true ↔ xorFold T (H y) = f y := by
  simp [xorQuery]

theorem xorQuery_eq_false_iff {H : K → Finset (Fin m)} {f : K → BitVec F}
    {T : Fin m → BitVec F} {y : K} :
    xorQuery H f T y = false ↔ xorFold T (H y) ≠ f y := by
  simp [xorQuery]

end PeelingAndQuery

section InterventionPolicies

variable {K : Type*} {m : ℕ}

/-- Number of degree-2 neighbor incidences hit by intervening at cell `v` (`main.tex:186`):
`deg2(v) = ∑_{x ∈ I(v)} |{u ∈ H(x) \ {v} : d(u) = 2}|`. -/
def deg2Score (H : K → Finset (Fin m)) (R : Finset K) (v : Fin m) : ℕ :=
  ∑ x ∈ incidentKeys H R v, (((H x).erase v).filter fun u ↦ cellDeg H R u = 2).card

/-- Sum of neighbor degrees with multiplicity over incidences (`main.tex:192`):
`sum(v) = ∑_{x ∈ I(v)} ∑_{u ∈ H(x) \ {v}} d(u)`. -/
def sumScore (H : K → Finset (Fin m)) (R : Finset K) (v : Fin m) : ℕ :=
  ∑ x ∈ incidentKeys H R v, ∑ u ∈ (H x).erase v, cellDeg H R u

/-- Maximum neighbor degree over incidences (`main.tex:194`):
`max(v) = max_{x ∈ I(v)} max_{u ∈ H(x) \ {v}} d(u)` (and `0` if empty). -/
def maxScore (H : K → Finset (Fin m)) (R : Finset K) (v : Fin m) : ℕ :=
  (incidentKeys H R v).sup fun x ↦ ((H x).erase v).sup (cellDeg H R)

/-- Sorted non-decreasing list `vec(v)` of neighbor degrees with multiplicity over incidences
(`main.tex:196`). -/
def vecScore (H : K → Finset (Fin m)) (R : Finset K) (v : Fin m) : List ℕ :=
  ((incidentKeys H R v).val.bind fun x ↦ ((H x).erase v).val.map (cellDeg H R)).sort (· ≤ ·)

theorem vecScore_sorted (H : K → Finset (Fin m)) (R : Finset K) (v : Fin m) :
    (vecScore H R v).Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort _ (· ≤ ·)

/-- The four intervention-cell tie-breaking policies defined in Section 2.3 (`main.tex:202–207`). -/
inductive InterventionPolicy : Type
  /-- Minimise `sum(v)`, break ties by larger `deg2(v)`, then smaller `max(v)`. -/
  | lightestNeighbourhood
  /-- Maximise `sum(v)`, break ties by smaller `deg2(v)`, then larger `max(v)`. -/
  | heaviestNeighbourhood
  /-- Lexicographically minimise `vec(v)`, break ties by larger `deg2(v)`, then smaller `sum(v)`,
  then smaller `max(v)`. -/
  | mostDeg2
  /-- Minimise `max(v)`, break ties by smaller `sum(v)`, then larger `deg2(v)`. -/
  | minMaxDegree
  deriving DecidableEq, Repr

/-- Lexicographic strict comparison on `List ℕ` preferring smaller entries earlier (and shorter
prefix if one is a prefix of the other). -/
def listNatLexLt : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a < b then true
    else if b < a then false
    else listNatLexLt as bs

/-- Deterministic strict preference relation `policyBetter p H R u v` deciding whether candidate
cell `u` strictly outranks candidate cell `v` under intervention policy `p` (`main.tex:202–207`),
with final deterministic tie-break by smaller cell index `u.val < v.val`. -/
def policyBetter (p : InterventionPolicy) (H : K → Finset (Fin m)) (R : Finset K)
    (u v : Fin m) : Bool :=
  let s₁ := sumScore H R u
  let s₂ := sumScore H R v
  let d₁ := deg2Score H R u
  let d₂ := deg2Score H R v
  let m₁ := maxScore H R u
  let m₂ := maxScore H R v
  match p with
  | .lightestNeighbourhood =>
    if s₁ ≠ s₂ then decide (s₁ < s₂)
    else if d₁ ≠ d₂ then decide (d₂ < d₁)
    else if m₁ ≠ m₂ then decide (m₁ < m₂)
    else decide (u.val < v.val)
  | .heaviestNeighbourhood =>
    if s₁ ≠ s₂ then decide (s₂ < s₁)
    else if d₁ ≠ d₂ then decide (d₁ < d₂)
    else if m₁ ≠ m₂ then decide (m₂ < m₁)
    else decide (u.val < v.val)
  | .mostDeg2 =>
    let v₁ := vecScore H R u
    let v₂ := vecScore H R v
    if v₁ ≠ v₂ then listNatLexLt v₁ v₂
    else if d₁ ≠ d₂ then decide (d₂ < d₁)
    else if s₁ ≠ s₂ then decide (s₁ < s₂)
    else if m₁ ≠ m₂ then decide (m₁ < m₂)
    else decide (u.val < v.val)
  | .minMaxDegree =>
    if m₁ ≠ m₂ then decide (m₁ < m₂)
    else if s₁ ≠ s₂ then decide (s₁ < s₂)
    else if d₁ ≠ d₂ then decide (d₂ < d₁)
    else decide (u.val < v.val)

private theorem scanned_ne_nil (scanLimit : ℕ) (H : K → Finset (Fin m)) (R : Finset K)
    (hne : (activeCells H R).Nonempty) :
    (let sorted := (minDegCells H R).sort (· ≤ ·)
     if scanLimit = 0 then sorted else sorted.take scanLimit) ≠ [] := by
  dsimp only
  have hsorted_ne : (minDegCells H R).sort (· ≤ ·) ≠ [] := by
    rcases minDegCells_nonempty hne with ⟨v, hv⟩
    intro hnil
    have hmem : v ∈ (minDegCells H R).sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hv
    rw [hnil] at hmem
    exact List.not_mem_nil hmem
  split_ifs with h0
  · exact hsorted_ne
  · intro htake
    have hlen : ((minDegCells H R).sort (· ≤ ·)).length = 0 := by
      have := congrArg List.length htake
      simp only [List.length_take, List.length_nil] at this
      omega
    exact hsorted_ne (List.eq_nil_of_length_eq_zero hlen)

/-- Deterministic computable selection of the best candidate among the first `scanLimit`
minimal-degree cells (`scanLimit = 0` scans all minimal-degree cells) under policy `p`
(`main.tex:198–207`). -/
def selectInterventionCell (p : InterventionPolicy) (scanLimit : ℕ)
    (H : K → Finset (Fin m)) (R : Finset K) (hne : (activeCells H R).Nonempty) : Fin m :=
  let sorted : List (Fin m) := (minDegCells H R).sort (· ≤ ·)
  let scanned : List (Fin m) :=
    if scanLimit = 0 then sorted else sorted.take scanLimit
  match hsc : scanned with
  | [] => absurd hsc (scanned_ne_nil scanLimit H R hne)
  | hd :: tl =>
    tl.foldl (fun best cand ↦ if policyBetter p H R cand best then cand else best) hd

private theorem foldl_select_mem {α : Type*} (cmp : α → α → Bool) (hd : α) (tl : List α) :
    tl.foldl (fun best cand ↦ if cmp cand best then cand else best) hd ∈ hd :: tl := by
  induction tl generalizing hd with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    split_ifs with h
    · exact List.mem_cons_of_mem hd (ih x)
    · have hm := ih hd
      rcases List.mem_cons.mp hm with h_eq | hxs
      · rw [h_eq]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem hd (List.mem_cons_of_mem x hxs)

/-- The cell selected by `selectInterventionCell` always belongs to `minDegCells H R`
(`main.tex:198–207`). -/
theorem selectInterventionCell_mem (p : InterventionPolicy) (scanLimit : ℕ)
    (H : K → Finset (Fin m)) (R : Finset K) (hne : (activeCells H R).Nonempty) :
    selectInterventionCell p scanLimit H R hne ∈ minDegCells H R := by
  unfold selectInterventionCell
  dsimp only
  split
  · rename_i hsc
    exact absurd hsc (scanned_ne_nil scanLimit H R hne)
  · rename_i hd tl hsc
    have hmem :
        tl.foldl (fun best cand ↦ if policyBetter p H R cand best then cand else best) hd ∈
          hd :: tl :=
      foldl_select_mem _ hd tl
    rw [← hsc] at hmem
    have hsorted :
        tl.foldl (fun best cand ↦ if policyBetter p H R cand best then cand else best) hd ∈
          (minDegCells H R).sort (· ≤ ·) := by
      split_ifs at hmem with h0
      · exact hmem
      · exact List.mem_of_mem_take hmem
    exact (Finset.mem_sort (· ≤ ·)).mp hsorted

end InterventionPolicies

end Papers.arxiv_2602_03525
