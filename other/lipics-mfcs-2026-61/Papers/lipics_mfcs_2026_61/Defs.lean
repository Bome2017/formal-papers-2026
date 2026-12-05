module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Chakraborty and Anna Gal, "Nearly
   Tight Bounds on the Block Number of Boolean Functions in Terms of Sensitivity",
   lipics-mfcs-2026-61, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2026.61. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.QueryComplexity.Measures
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Core definitions: block number, brick number, bounded block sensitivity, and sub-functions

This file introduces the core Boolean-function complexity measures from
`lipics-mfcs-2026-61` ("Nearly Tight Bounds on the Block Number of Boolean Functions in Terms
of Sensitivity") on top of `Cslib.BooleanFunction`, `Cslib.BitString.sensitivity`,
`Cslib.QueryComplexity.blockSensitivity`, and `Cslib.QueryComplexity.IsMinimalSensitiveBlock`.

## Main definitions

- `blockNumberAt`, `blockNumber`, `blockNumberLeAt`, `blockNumberLe`: block number `Nbs(f, x)`,
  `Nbs(f)` and `ℓ`-block number `Nbs_ℓ(f, x)`, `Nbs_ℓ(f)` (Definition 4).
- `blockSensitivityLeAt`, `blockSensitivityLe`: `ℓ`-block sensitivity `bs_ℓ(f, x)`, `bs_ℓ(f)`
  (Definition 6).
- `IsBrick`, `bricksAt`, `bricksLeAt`, `brickNumberAt`, `brickNumber`, `brickNumberLeAt`,
  `brickNumberLe`: bricks, good blocks `BR^f_{x,ℓ}`, brick number `Nbr(f, x)`, `Nbr(f)`, and
  `ℓ`-brick number `Nbr_ℓ(f, x)`, `Nbr_ℓ(f)` (Definitions 7, 8, 11).
- `disjointBrickNumberAt`, `disjointBrickNumberLeAt`: disjoint brick number `dbr(f, x)`,
  `dbr_ℓ(f, x)` (Section 3).
- `subfunction`, `IsNonConstSubfunctionBlock`, `nonConstSubfunctionDisjointAt`,
  `nonConstSubfunctionDisjointLeAt`, `nonConstSubfunctionNumberLeAt`: sub-function `f_{B,x}`,
  pairwise disjoint non-constant sub-function count (Section 3), and overlapping non-constant
  sub-function count (Section 9).

## Main results

- `IsMinimalSensitiveBlock.isBrick`: every minimal sensitive block is a brick.
- `IsBrick.card_le_sensitivity`: every brick has size at most `s(f)`.
- `blockNumberAt_eq_blockNumberLeAt_sensitivity`,
  `brickNumberAt_eq_brickNumberLeAt_sensitivity`: `Nbs(f, x) = Nbs_{s(f)}(f, x)` and
  `Nbr(f, x) = Nbr_{s(f)}(f, x)`.
- `blockNumberLeAt_le_brickNumberLeAt`, `blockNumberAt_le_brickNumberAt`,
  `blockNumber_le_brickNumber`: block number is bounded above by brick number.
- `flipBlock_update_of_mem`, `flipBlock_update_notMem_eq_insert`, `isSensitiveCoord_iff`,
  `isSensitiveBlock_iff`, `sensitivityAt_eq_card`, `sensitivity_eq_sup`,
  `blockSensitivityAt_eq_sup`: helper identities and semantic characterizations of upstream
  sensitivity predicates used across the formalization.
-/

public section

namespace Papers.lipics_mfcs_2026_61

open Finset Cslib Cslib.BitString Cslib.QueryComplexity

variable {n : ℕ}

/-! ## Semantic characterizations of upstream sensitivity measures -/

/-- Semantic characterization of `IsSensitiveCoord`. -/
theorem isSensitiveCoord_iff {f : BooleanFunction n} {x : BitString n} {i : Fin n} :
    IsSensitiveCoord f x i ↔ f (Function.update x i (!x i)) ≠ f x := by rfl

/-- Semantic characterization of `IsSensitiveBlock`. -/
theorem isSensitiveBlock_iff {f : BooleanFunction n} {x : BitString n} {B : Block n} :
    IsSensitiveBlock f x B ↔ f (flipBlock B x) ≠ f x := by rfl

/-- `s(f, x)` as cardinality of `sensitiveCoords f x`. -/
theorem sensitivityAt_eq_card (f : BooleanFunction n) (x : BitString n) :
    sensitivityAt f x = (sensitiveCoords f x).card := by rfl

/-- `s(f)` as supremum of `sensitivityAt f`. -/
theorem sensitivity_eq_sup (f : BooleanFunction n) :
    sensitivity f = Finset.univ.sup (sensitivityAt f) := by rfl

/-- `bs(f, x)` as supremum over sensitive families. -/
theorem blockSensitivityAt_eq_sup (f : BooleanFunction n) (x : BitString n) :
    blockSensitivityAt f x = (sensitiveFamilies f x).sup Finset.card := by rfl

/-! ## Basic flipBlock helpers -/

/-- Flipping coordinate `i` after flipping a block `B` not containing `i` equals flipping
`insert i B`. -/
theorem flipBlock_update_of_notMem {B : Block n} {i : Fin n} (hi : i ∉ B) (x : BitString n) :
    Function.update (flipBlock B x) i (!(flipBlock B x i)) = flipBlock (insert i B) x := by
  funext j
  by_cases hji : j = i
  · subst hji
    simp [flipBlock, hi]
  · simp [flipBlock, hji]

/-- Flipping coordinate `i` after flipping a block `B` containing `i` equals flipping
`B.erase i`. -/
theorem flipBlock_update_of_mem {B : Block n} {i : Fin n} (hi : i ∈ B) (x : BitString n) :
    Function.update (flipBlock B x) i (!(flipBlock B x i)) = flipBlock (B.erase i) x := by
  rw [flipBlock_apply_of_mem hi, Bool.not_not, flipBlock_erase hi]

/-- Flipping block `B` after flipping a single bit `k` commutes with flipping `k`. -/
theorem flipBlock_update_comm (B : Block n) (k : Fin n) (x : BitString n) :
    flipBlock B (Function.update x k (!x k)) =
      Function.update (flipBlock B x) k (!(flipBlock B x k)) := by
  funext j
  by_cases hjk : j = k
  · subst hjk
    by_cases hk : j ∈ B <;> simp [flipBlock, hk]
  · by_cases hj : j ∈ B <;> simp [flipBlock, hjk, hj]

/-- Flipping `B.erase k` on `x` with bit `k` flipped equals flipping `B` on `x` when `k ∈ B`. -/
theorem flipBlock_erase_update {B : Block n} {k : Fin n} (hk : k ∈ B) (x : BitString n) :
    flipBlock (B.erase k) (Function.update x k (!x k)) = flipBlock B x := by
  funext j
  by_cases hjk : j = k
  · subst hjk
    simp [flipBlock, hk]
  · simp [flipBlock, hjk]

/-- Flipping `B` on `x` with bit `k` flipped equals flipping `insert k B` on `x` when `k ∉ B`. -/
theorem flipBlock_update_notMem_eq_insert {B : Block n} {k : Fin n} (hk : k ∉ B) (x : BitString n) :
    flipBlock B (Function.update x k (!x k)) = flipBlock (insert k B) x := by
  rw [flipBlock_update_comm, flipBlock_update_of_notMem hk]

/-! ## Block number (Definition 4) -/

/-- The finite set of all minimal sensitive blocks of `f` for `x`. -/
def minimalSensitiveBlocks (f : BooleanFunction n) (x : BitString n) : Finset (Block n) :=
  Finset.univ.filter (IsMinimalSensitiveBlock f x)

/-- Membership in `minimalSensitiveBlocks f x`. -/
theorem mem_minimalSensitiveBlocks {f : BooleanFunction n} {x : BitString n} {B : Block n} :
    B ∈ minimalSensitiveBlocks f x ↔ IsMinimalSensitiveBlock f x B := by
  simp [minimalSensitiveBlocks]

/-- The finite set of all minimal sensitive blocks of `f` for `x` of size at most `ℓ`. -/
def minimalSensitiveBlocksLe (f : BooleanFunction n) (x : BitString n) (ℓ : ℕ) :
    Finset (Block n) :=
  (minimalSensitiveBlocks f x).filter fun B => B.card ≤ ℓ

/-- Membership in `minimalSensitiveBlocksLe f x ℓ`. -/
theorem mem_minimalSensitiveBlocksLe {f : BooleanFunction n} {x : BitString n} {ℓ : ℕ}
    {B : Block n} :
    B ∈ minimalSensitiveBlocksLe f x ℓ ↔ IsMinimalSensitiveBlock f x B ∧ B.card ≤ ℓ := by
  simp [minimalSensitiveBlocksLe, minimalSensitiveBlocks]

/-- The block number of `f` at `x`, denoted `Nbs(f, x)` (Definition 4): the number of minimal
sensitive blocks of `f` for `x`. -/
def blockNumberAt (f : BooleanFunction n) (x : BitString n) : ℕ :=
  (minimalSensitiveBlocks f x).card

/-- The block number of `f`, denoted `Nbs(f)` (Definition 4). -/
def blockNumber (f : BooleanFunction n) : ℕ :=
  Finset.univ.sup (blockNumberAt f)

/-- The `ℓ`-block number of `f` at `x`, denoted `Nbs_ℓ(f, x)` (Definition 4). -/
def blockNumberLeAt (f : BooleanFunction n) (x : BitString n) (ℓ : ℕ) : ℕ :=
  (minimalSensitiveBlocksLe f x ℓ).card

/-- The `ℓ`-block number of `f`, denoted `Nbs_ℓ(f)` (Definition 4). -/
def blockNumberLe (f : BooleanFunction n) (ℓ : ℕ) : ℕ :=
  Finset.univ.sup fun x => blockNumberLeAt f x ℓ

/-- Pointwise bound `Nbs(f, x) ≤ Nbs(f)`. -/
theorem blockNumberAt_le_blockNumber (f : BooleanFunction n) (x : BitString n) :
    blockNumberAt f x ≤ blockNumber f :=
  Finset.le_sup (Finset.mem_univ x)

/-- Pointwise bound `Nbs_ℓ(f, x) ≤ Nbs_ℓ(f)`. -/
theorem blockNumberLeAt_le_blockNumberLe (f : BooleanFunction n) (x : BitString n) (ℓ : ℕ) :
    blockNumberLeAt f x ℓ ≤ blockNumberLe f ℓ :=
  Finset.le_sup (f := fun y => blockNumberLeAt f y ℓ) (Finset.mem_univ x)

/-- Since every minimal sensitive block has size at most `s(f)`, `Nbs(f, x) = Nbs_{s(f)}(f, x)`. -/
theorem blockNumberAt_eq_blockNumberLeAt_sensitivity (f : BooleanFunction n) (x : BitString n) :
    blockNumberAt f x = blockNumberLeAt f x (sensitivity f) := by
  unfold blockNumberAt blockNumberLeAt
  congr 1
  ext B
  simp only [mem_minimalSensitiveBlocks, mem_minimalSensitiveBlocksLe, iff_self_and]
  exact fun hB => hB.card_le_sensitivity

/-- `Nbs(f) = Nbs_{s(f)}(f)`. -/
theorem blockNumber_eq_blockNumberLe_sensitivity (f : BooleanFunction n) :
    blockNumber f = blockNumberLe f (sensitivity f) := by
  unfold blockNumber blockNumberLe
  exact Finset.sup_congr rfl fun x _ => blockNumberAt_eq_blockNumberLeAt_sensitivity f x

/-! ## Bounded block sensitivity (Definition 6) -/

/-- A family of pairwise disjoint sensitive blocks for `f` at `x`, each of size at most `ℓ`. -/
def IsSensitiveFamilyLe (f : BooleanFunction n) (x : BitString n) (ℓ : ℕ)
    (F : Finset (Block n)) : Prop :=
  IsSensitiveFamily f x F ∧ ∀ B ∈ F, B.card ≤ ℓ

instance (f : BooleanFunction n) (x : BitString n) (ℓ : ℕ) (F : Finset (Block n)) :
    Decidable (IsSensitiveFamilyLe f x ℓ F) :=
  inferInstanceAs (Decidable (IsSensitiveFamily f x F ∧ ∀ B ∈ F, B.card ≤ ℓ))

/-- All sensitive families for `f` at `x` with block sizes at most `ℓ`. -/
def sensitiveFamiliesLe (f : BooleanFunction n) (x : BitString n) (ℓ : ℕ) :
    Finset (Finset (Block n)) :=
  Finset.univ.filter (IsSensitiveFamilyLe f x ℓ)

/-- The `ℓ`-block sensitivity of `f` at `x`, denoted `bs_ℓ(f, x)` (Definition 6). -/
def blockSensitivityLeAt (f : BooleanFunction n) (x : BitString n) (ℓ : ℕ) : ℕ :=
  (sensitiveFamiliesLe f x ℓ).sup Finset.card

/-- The `ℓ`-block sensitivity of `f`, denoted `bs_ℓ(f)` (Definition 6). -/
def blockSensitivityLe (f : BooleanFunction n) (ℓ : ℕ) : ℕ :=
  Finset.univ.sup fun x => blockSensitivityLeAt f x ℓ

/-- Unfolding characterization of `IsSensitiveFamilyLe`. -/
theorem isSensitiveFamilyLe_iff {f : BooleanFunction n} {x : BitString n} {ℓ : ℕ}
    {F : Finset (Block n)} :
    IsSensitiveFamilyLe f x ℓ F ↔ IsSensitiveFamily f x F ∧ ∀ B ∈ F, B.card ≤ ℓ := by rfl

/-- `bs_ℓ(f, x)` equals the supremum of cardinalities of `ℓ`-bounded sensitive families. -/
theorem blockSensitivityLeAt_eq_sup (f : BooleanFunction n) (x : BitString n) (ℓ : ℕ) :
    blockSensitivityLeAt f x ℓ = (Finset.univ.filter (IsSensitiveFamilyLe f x ℓ)).sup Finset.card :=
  by rfl

/-- Lower-bound rule for `bs_ℓ(f, x)`. -/
theorem card_le_blockSensitivityLeAt {f : BooleanFunction n} {x : BitString n} {ℓ : ℕ}
    {F : Finset (Block n)} (hF : IsSensitiveFamilyLe f x ℓ F) :
    F.card ≤ blockSensitivityLeAt f x ℓ :=
  Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF⟩)

/-- `bs_ℓ(f, x) ≤ bs(f, x)`. -/
theorem blockSensitivityLeAt_le_blockSensitivityAt (f : BooleanFunction n) (x : BitString n)
    (ℓ : ℕ) : blockSensitivityLeAt f x ℓ ≤ blockSensitivityAt f x :=
  Finset.sup_le fun _ hF => card_le_blockSensitivityAt (Finset.mem_filter.mp hF).2.1

/-! ## Bricks and brick number (Definitions 7, 8, 11) -/

/-- A nonempty block `B` is a *brick* of `f` for `x` (Definitions 7 and 11) if `f` is sensitive
to every coordinate of `B` at the input `x^B`, i.e., `f(x^B) ≠ f(x^{B \ {i}})` for all `i ∈ B`. -/
def IsBrick (f : BooleanFunction n) (x : BitString n) (B : Block n) : Prop :=
  B.Nonempty ∧ ∀ i ∈ B, f (flipBlock B x) ≠ f (flipBlock (B.erase i) x)

instance (f : BooleanFunction n) (x : BitString n) (B : Block n) :
    Decidable (IsBrick f x B) :=
  inferInstanceAs
    (Decidable (B.Nonempty ∧ ∀ i ∈ B, f (flipBlock B x) ≠ f (flipBlock (B.erase i) x)))

/-- Characterization of `IsBrick`. -/
theorem isBrick_iff {f : BooleanFunction n} {x : BitString n} {B : Block n} :
    IsBrick f x B ↔ B.Nonempty ∧ ∀ i ∈ B, f (flipBlock B x) ≠ f (flipBlock (B.erase i) x) :=
  by rfl

/-- Every brick is nonempty. -/
theorem IsBrick.nonempty {f : BooleanFunction n} {x : BitString n} {B : Block n}
    (hB : IsBrick f x B) : B.Nonempty := by exact hB.1

/-- Flipping any coordinate `i ∈ B` out of a brick `B` changes the value of `f`. -/
theorem IsBrick.ne_erase {f : BooleanFunction n} {x : BitString n} {B : Block n}
    (hB : IsBrick f x B) {i : Fin n} (hi : i ∈ B) :
    f (flipBlock B x) ≠ f (flipBlock (B.erase i) x) := by exact hB.2 i hi

/-- A block `B` is a brick for `f` at `x` iff it is nonempty and every `i ∈ B` is a sensitive
coordinate of `f` at `flipBlock B x`. -/
theorem isBrick_iff_forall_isSensitiveCoord {f : BooleanFunction n} {x : BitString n}
    {B : Block n} :
    IsBrick f x B ↔ B.Nonempty ∧ ∀ i ∈ B, IsSensitiveCoord f (flipBlock B x) i := by
  refine and_congr_right fun _ => forall₂_congr fun i hi => ?_
  rw [isSensitiveCoord_iff, flipBlock_update_of_mem hi, ne_comm]

/-- Every minimal sensitive block is a brick. -/
theorem IsMinimalSensitiveBlock.isBrick {f : BooleanFunction n} {x : BitString n} {B : Block n}
    (hB : IsMinimalSensitiveBlock f x B) : IsBrick f x B := by
  rw [isBrick_iff_forall_isSensitiveCoord]
  refine ⟨?_, fun _ hi => hB.isSensitiveCoord_flipBlock hi⟩
  exact Finset.nonempty_iff_ne_empty.mpr fun h => hB.1 (by rw [h, flipBlock_empty])

/-- Every brick of `f` has cardinality at most `s(f)`. -/
theorem IsBrick.card_le_sensitivity {f : BooleanFunction n} {x : BitString n} {B : Block n}
    (hB : IsBrick f x B) : B.card ≤ sensitivity f :=
  card_le_sensitivity_of_forall_isSensitiveCoord
    (isBrick_iff_forall_isSensitiveCoord.mp hB).2

/-- A singleton `{i}` is a brick for `f` at `x` iff `i` is a sensitive coordinate at `x`. -/
theorem isBrick_singleton_iff {f : BooleanFunction n} {x : BitString n} {i : Fin n} :
    IsBrick f x {i} ↔ IsSensitiveCoord f x i := by
  simp [IsBrick, isSensitiveCoord_iff, flipBlock_singleton]

/-- The finite set of all bricks of `f` for `x`. -/
def bricksAt (f : BooleanFunction n) (x : BitString n) : Finset (Block n) :=
  Finset.univ.filter (IsBrick f x)

/-- Membership in `bricksAt f x`. -/
theorem mem_bricksAt {f : BooleanFunction n} {x : BitString n} {B : Block n} :
    B ∈ bricksAt f x ↔ IsBrick f x B := by
  simp [bricksAt]

/-- The finite set `BR^f_{x, ℓ}` of bricks ("good blocks") of `f` for `x` of size at most `ℓ`
(Definition 11). -/
def bricksLeAt (f : BooleanFunction n) (x : BitString n) (ℓ : ℕ) : Finset (Block n) :=
  (bricksAt f x).filter fun B => B.card ≤ ℓ

/-- Membership in `bricksLeAt f x ℓ`. -/
theorem mem_bricksLeAt {f : BooleanFunction n} {x : BitString n} {ℓ : ℕ} {B : Block n} :
    B ∈ bricksLeAt f x ℓ ↔ IsBrick f x B ∧ B.card ≤ ℓ := by
  simp [bricksLeAt, bricksAt]

/-- The brick number of `f` at `x`, denoted `Nbr(f, x)` (Definition 8). -/
def brickNumberAt (f : BooleanFunction n) (x : BitString n) : ℕ :=
  (bricksAt f x).card

/-- The brick number of `f`, denoted `Nbr(f)` (Definition 8). -/
def brickNumber (f : BooleanFunction n) : ℕ :=
  Finset.univ.sup (brickNumberAt f)

/-- The `ℓ`-brick number of `f` at `x`, denoted `Nbr_ℓ(f, x)` (Definition 8). -/
def brickNumberLeAt (f : BooleanFunction n) (x : BitString n) (ℓ : ℕ) : ℕ :=
  (bricksLeAt f x ℓ).card

/-- The `ℓ`-brick number of `f`, denoted `Nbr_ℓ(f)` (Definition 8). -/
def brickNumberLe (f : BooleanFunction n) (ℓ : ℕ) : ℕ :=
  Finset.univ.sup fun x => brickNumberLeAt f x ℓ

/-- Pointwise bound `Nbr(f, x) ≤ Nbr(f)`. -/
theorem brickNumberAt_le_brickNumber (f : BooleanFunction n) (x : BitString n) :
    brickNumberAt f x ≤ brickNumber f :=
  Finset.le_sup (Finset.mem_univ x)

/-- Pointwise bound `Nbr_ℓ(f, x) ≤ Nbr_ℓ(f)`. -/
theorem brickNumberLeAt_le_brickNumberLe (f : BooleanFunction n) (x : BitString n) (ℓ : ℕ) :
    brickNumberLeAt f x ℓ ≤ brickNumberLe f ℓ :=
  Finset.le_sup (f := fun y => brickNumberLeAt f y ℓ) (Finset.mem_univ x)

/-- Since every brick has size at most `s(f)`, `Nbr(f, x) = Nbr_{s(f)}(f, x)`. -/
theorem brickNumberAt_eq_brickNumberLeAt_sensitivity (f : BooleanFunction n) (x : BitString n) :
    brickNumberAt f x = brickNumberLeAt f x (sensitivity f) := by
  unfold brickNumberAt brickNumberLeAt
  congr 1
  ext B
  simp only [mem_bricksAt, mem_bricksLeAt, iff_self_and]
  exact fun hB => hB.card_le_sensitivity

/-- `Nbr(f) = Nbr_{s(f)}(f)`. -/
theorem brickNumber_eq_brickNumberLe_sensitivity (f : BooleanFunction n) :
    brickNumber f = brickNumberLe f (sensitivity f) := by
  unfold brickNumber brickNumberLe
  exact Finset.sup_congr rfl fun x _ => brickNumberAt_eq_brickNumberLeAt_sensitivity f x

/-- `Nbs_ℓ(f, x) ≤ Nbr_ℓ(f, x)`. -/
theorem blockNumberLeAt_le_brickNumberLeAt (f : BooleanFunction n) (x : BitString n) (ℓ : ℕ) :
    blockNumberLeAt f x ℓ ≤ brickNumberLeAt f x ℓ :=
  Finset.card_le_card fun _ hB =>
    let ⟨hm, hle⟩ := mem_minimalSensitiveBlocksLe.mp hB
    mem_bricksLeAt.mpr ⟨IsMinimalSensitiveBlock.isBrick hm, hle⟩

/-- `Nbs(f, x) ≤ Nbr(f, x)`. -/
theorem blockNumberAt_le_brickNumberAt (f : BooleanFunction n) (x : BitString n) :
    blockNumberAt f x ≤ brickNumberAt f x :=
  Finset.card_le_card fun _ hB =>
    mem_bricksAt.mpr (IsMinimalSensitiveBlock.isBrick (mem_minimalSensitiveBlocks.mp hB))

/-- `Nbs_ℓ(f) ≤ Nbr_ℓ(f)`. -/
theorem blockNumberLe_le_brickNumberLe (f : BooleanFunction n) (ℓ : ℕ) :
    blockNumberLe f ℓ ≤ brickNumberLe f ℓ :=
  Finset.sup_mono_fun fun x _ => blockNumberLeAt_le_brickNumberLeAt f x ℓ

/-- `Nbs(f) ≤ Nbr(f)`. -/
theorem blockNumber_le_brickNumber (f : BooleanFunction n) :
    blockNumber f ≤ brickNumber f :=
  Finset.sup_mono_fun fun x _ => blockNumberAt_le_brickNumberAt f x

/-- `Nbr_0(f, x) = 0` since every brick is nonempty. -/
theorem brickNumberLeAt_zero (f : BooleanFunction n) (x : BitString n) :
    brickNumberLeAt f x 0 = 0 := by
  unfold brickNumberLeAt
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro B hB
  obtain ⟨⟨hne, _⟩, hle⟩ := mem_bricksLeAt.mp hB
  exact (Nat.not_lt.mpr hle) hne.card_pos

/-- `Nbr_1(f, x) = s(f, x)`. -/
theorem brickNumberLeAt_one (f : BooleanFunction n) (x : BitString n) :
    brickNumberLeAt f x 1 = sensitivityAt f x := by
  unfold brickNumberLeAt
  rw [sensitivityAt_eq_card]
  symm
  refine Finset.card_bij (fun i _ => ({i} : Block n)) ?_ ?_ ?_
  · intro i hi
    exact mem_bricksLeAt.mpr ⟨isBrick_singleton_iff.mpr (mem_sensitiveCoords.mp hi), by simp⟩
  · intro i₁ _ i₂ _ heq
    exact Finset.singleton_injective heq
  · intro B hB
    obtain ⟨hbr, hle⟩ := mem_bricksLeAt.mp hB
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hle hbr.1.card_pos)
    exact ⟨i, mem_sensitiveCoords.mpr (isBrick_singleton_iff.mp hbr), rfl⟩

/-! ## Disjoint brick number and sub-functions (Section 3 & Section 9) -/

/-- A family of pairwise disjoint bricks for `f` at `x`. -/
def IsBrickFamily (f : BooleanFunction n) (x : BitString n) (F : Finset (Block n)) : Prop :=
  (∀ B ∈ F, IsBrick f x B) ∧ (F : Set (Block n)).PairwiseDisjoint id

instance (f : BooleanFunction n) (x : BitString n) (F : Finset (Block n)) :
    Decidable (IsBrickFamily f x F) :=
  decidable_of_iff
    ((∀ B ∈ F, IsBrick f x B) ∧ ∀ P ∈ F, ∀ Q ∈ F, P ≠ Q → Disjoint P Q)
    (by unfold IsBrickFamily; rfl)

/-- The disjoint brick number `dbr(f, x)` (Section 3): largest number of pairwise disjoint bricks
of `f` for `x`. -/
def disjointBrickNumberAt (f : BooleanFunction n) (x : BitString n) : ℕ :=
  (Finset.univ.filter (IsBrickFamily f x)).sup Finset.card

/-- The `ℓ`-disjoint brick number `dbr_ℓ(f, x)` (Section 3). -/
def disjointBrickNumberLeAt (f : BooleanFunction n) (x : BitString n) (ℓ : ℕ) : ℕ :=
  (Finset.univ.filter fun F => IsBrickFamily f x F ∧ ∀ B ∈ F, B.card ≤ ℓ).sup Finset.card

/-- The sub-function `f_{B, x} : ({i // i ∈ B} → Bool) → Bool` obtained from `f` by fixing
coordinates outside `B` to `x` and reading coordinates inside `B` from `y` (Section 3). -/
def subfunction (f : BooleanFunction n) (B : Block n) (x : BitString n)
    (y : {i : Fin n // i ∈ B} → Bool) : Bool :=
  f fun i => if h : i ∈ B then y ⟨i, h⟩ else x i

/-- Block `B` yields a non-constant sub-function `f_{B, x}`. -/
def IsNonConstSubfunctionBlock (f : BooleanFunction n) (x : BitString n) (B : Block n) : Prop :=
  ∃ y₁ y₂, subfunction f B x y₁ ≠ subfunction f B x y₂

instance (f : BooleanFunction n) (x : BitString n) (B : Block n) :
    Decidable (IsNonConstSubfunctionBlock f x B) :=
  inferInstanceAs (Decidable (∃ y₁ y₂, subfunction f B x y₁ ≠ subfunction f B x y₂))

/-- `f_{B, x}` is non-constant iff `B` contains a sensitive block for `f` at `x`. -/
theorem isNonConstSubfunctionBlock_iff_exists_sensitive_subset {f : BooleanFunction n}
    {x : BitString n} {B : Block n} :
    IsNonConstSubfunctionBlock f x B ↔ ∃ B' ⊆ B, IsSensitiveBlock f x B' := by
  constructor
  · rintro ⟨y₁, y₂, hne⟩
    have hx : subfunction f B x (fun i => x i.1) = f x := by
      unfold subfunction
      congr 1; funext i; split_ifs <;> rfl
    have hsome : ∃ y, subfunction f B x y ≠ f x := by
      by_cases h1 : subfunction f B x y₁ = f x
      · exact ⟨y₂, fun h2 => hne (h1.trans h2.symm)⟩
      · exact ⟨y₁, h1⟩
    obtain ⟨y, hy⟩ := hsome
    let B' : Block n := B.filter fun i => (if h : i ∈ B then y ⟨i, h⟩ else x i) ≠ x i
    refine ⟨B', Finset.filter_subset _ _, ?_⟩
    have hflip : flipBlock B' x = fun i => if h : i ∈ B then y ⟨i, h⟩ else x i := by
      funext i
      by_cases hi : i ∈ B
      · by_cases heq : y ⟨i, hi⟩ = x i
        · have hnot : i ∉ B' := by simp [B', hi, heq]
          rw [flipBlock_apply_of_notMem hnot]
          simp [hi, heq]
        · have hmem : i ∈ B' := by simp [B', hi, heq]
          rw [flipBlock_apply_of_mem hmem]
          simp only [hi, ↓reduceDIte]
          cases hx' : x i <;> cases hy' : y ⟨i, hi⟩ <;> simp_all
      · have hnot : i ∉ B' := fun hm => hi (Finset.mem_filter.mp hm).1
        rw [flipBlock_apply_of_notMem hnot]
        simp [hi]
    rw [isSensitiveBlock_iff, hflip]
    exact hy
  · rintro ⟨B', hB', hsens⟩
    refine ⟨fun i => x i.1, fun i => flipBlock B' x i.1, ?_⟩
    have h1 : subfunction f B x (fun i => x i.1) = f x := by
      unfold subfunction; congr 1; funext i; split_ifs <;> rfl
    have h2 : subfunction f B x (fun i => flipBlock B' x i.1) = f (flipBlock B' x) := by
      unfold subfunction; congr 1; funext i
      by_cases hi : i ∈ B
      · simp [hi]
      · have hi' : i ∉ B' := fun hm => hi (hB' hm)
        simp [hi, flipBlock_apply_of_notMem hi']
    rw [h1, h2]
    exact hsens.symm

/-- A family of pairwise disjoint blocks yielding non-constant sub-functions `f_{B, x}`. -/
def IsNonConstSubfunctionFamily (f : BooleanFunction n) (x : BitString n)
    (F : Finset (Block n)) : Prop :=
  (∀ B ∈ F, IsNonConstSubfunctionBlock f x B) ∧ (F : Set (Block n)).PairwiseDisjoint id

instance (f : BooleanFunction n) (x : BitString n) (F : Finset (Block n)) :
    Decidable (IsNonConstSubfunctionFamily f x F) :=
  decidable_of_iff
    ((∀ B ∈ F, IsNonConstSubfunctionBlock f x B) ∧
      ∀ P ∈ F, ∀ Q ∈ F, P ≠ Q → Disjoint P Q)
    (by unfold IsNonConstSubfunctionFamily; rfl)

/-- Largest number of pairwise disjoint blocks yielding non-constant sub-functions `f_{B, x}`
(Observation 16). -/
def nonConstSubfunctionDisjointAt (f : BooleanFunction n) (x : BitString n) : ℕ :=
  (Finset.univ.filter (IsNonConstSubfunctionFamily f x)).sup Finset.card

/-- Largest number of pairwise disjoint blocks of size at most `ℓ` yielding non-constant
sub-functions `f_{B, x}` (Observation 16). -/
def nonConstSubfunctionDisjointLeAt (f : BooleanFunction n) (x : BitString n) (ℓ : ℕ) : ℕ :=
  (Finset.univ.filter fun F =>
    IsNonConstSubfunctionFamily f x F ∧ ∀ B ∈ F, B.card ≤ ℓ).sup Finset.card

/-- Number of (possibly overlapping) blocks of size at most `ℓ` yielding non-constant
sub-functions `f_{B, x}` (Section 9). -/
def nonConstSubfunctionNumberLeAt (f : BooleanFunction n) (x : BitString n) (ℓ : ℕ) : ℕ :=
  (Finset.univ.filter fun B : Block n => B.card ≤ ℓ ∧ IsNonConstSubfunctionBlock f x B).card

/-- `Nbs(f, x)` as cardinality of `minimalSensitiveBlocks f x`. -/
theorem blockNumberAt_eq_card (f : BooleanFunction n) (x : BitString n) :
    blockNumberAt f x = (minimalSensitiveBlocks f x).card := by rfl

/-- `Nbs_ℓ(f, x)` as cardinality of `minimalSensitiveBlocksLe f x ℓ`. -/
theorem blockNumberLeAt_eq_card (f : BooleanFunction n) (x : BitString n) (ℓ : ℕ) :
    blockNumberLeAt f x ℓ = (minimalSensitiveBlocksLe f x ℓ).card := by rfl

/-- `Nbs(f)` as supremum of `blockNumberAt f`. -/
theorem blockNumber_eq_sup (f : BooleanFunction n) :
    blockNumber f = Finset.univ.sup (blockNumberAt f) := by rfl

/-- `Nbs_ℓ(f)` as supremum of `blockNumberLeAt f · ℓ`. -/
theorem blockNumberLe_eq_sup (f : BooleanFunction n) (ℓ : ℕ) :
    blockNumberLe f ℓ = Finset.univ.sup (fun x => blockNumberLeAt f x ℓ) := by rfl

/-- `Nbr(f, x)` as cardinality of `bricksAt f x`. -/
theorem brickNumberAt_eq_card (f : BooleanFunction n) (x : BitString n) :
    brickNumberAt f x = (bricksAt f x).card := by rfl

/-- `Nbr_ℓ(f, x)` as cardinality of `bricksLeAt f x ℓ`. -/
theorem brickNumberLeAt_eq_card (f : BooleanFunction n) (x : BitString n) (ℓ : ℕ) :
    brickNumberLeAt f x ℓ = (bricksLeAt f x ℓ).card := by rfl

/-- `Nbr(f)` as supremum of `brickNumberAt f`. -/
theorem brickNumber_eq_sup (f : BooleanFunction n) :
    brickNumber f = Finset.univ.sup (brickNumberAt f) := by rfl

/-- `Nbr_ℓ(f)` as supremum of `brickNumberLeAt f · ℓ`. -/
theorem brickNumberLe_eq_sup (f : BooleanFunction n) (ℓ : ℕ) :
    brickNumberLe f ℓ = Finset.univ.sup (fun x => brickNumberLeAt f x ℓ) := by rfl

/-- Unfolding characterization of `IsBrickFamily`. -/
theorem isBrickFamily_iff {f : BooleanFunction n} {x : BitString n} {F : Finset (Block n)} :
    IsBrickFamily f x F ↔
      (∀ B ∈ F, IsBrick f x B) ∧ (F : Set (Block n)).PairwiseDisjoint id := by rfl

/-- `dbr(f, x)` as supremum over brick families. -/
theorem disjointBrickNumberAt_eq_sup (f : BooleanFunction n) (x : BitString n) :
    disjointBrickNumberAt f x = (Finset.univ.filter (IsBrickFamily f x)).sup Finset.card := by rfl

/-- `dbr_ℓ(f, x)` as supremum over `ℓ`-bounded brick families. -/
theorem disjointBrickNumberLeAt_eq_sup (f : BooleanFunction n) (x : BitString n) (ℓ : ℕ) :
    disjointBrickNumberLeAt f x ℓ =
      (Finset.univ.filter fun F => IsBrickFamily f x F ∧ ∀ B ∈ F, B.card ≤ ℓ).sup Finset.card :=
  by rfl

/-- Unfolding characterization of `IsNonConstSubfunctionFamily`. -/
theorem isNonConstSubfunctionFamily_iff {f : BooleanFunction n} {x : BitString n}
    {F : Finset (Block n)} :
    IsNonConstSubfunctionFamily f x F ↔
      (∀ B ∈ F, IsNonConstSubfunctionBlock f x B) ∧ (F : Set (Block n)).PairwiseDisjoint id :=
  by rfl

/-- `nonConstSubfunctionDisjointAt` as supremum over non-constant sub-function families. -/
theorem nonConstSubfunctionDisjointAt_eq_sup (f : BooleanFunction n) (x : BitString n) :
    nonConstSubfunctionDisjointAt f x =
      (Finset.univ.filter (IsNonConstSubfunctionFamily f x)).sup Finset.card := by rfl

/-- `nonConstSubfunctionDisjointLeAt` as supremum over `ℓ`-bounded non-constant sub-function
families. -/
theorem nonConstSubfunctionDisjointLeAt_eq_sup (f : BooleanFunction n) (x : BitString n) (ℓ : ℕ) :
    nonConstSubfunctionDisjointLeAt f x ℓ =
      (Finset.univ.filter fun F =>
        IsNonConstSubfunctionFamily f x F ∧ ∀ B ∈ F, B.card ≤ ℓ).sup Finset.card := by rfl

/-- `nonConstSubfunctionNumberLeAt` as cardinality of blocks of size at most `ℓ` giving a
non-constant sub-function. -/
theorem nonConstSubfunctionNumberLeAt_eq_card (f : BooleanFunction n) (x : BitString n) (ℓ : ℕ) :
    nonConstSubfunctionNumberLeAt f x ℓ =
      (Finset.univ.filter fun B : Block n =>
        B.card ≤ ℓ ∧ IsNonConstSubfunctionBlock f x B).card := by rfl

end Papers.lipics_mfcs_2026_61
