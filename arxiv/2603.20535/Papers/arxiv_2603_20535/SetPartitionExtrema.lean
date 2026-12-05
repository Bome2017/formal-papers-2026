module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Beerbower, Jennifer Elder, Pamela
   E. Harris, Ilana Lavene, Lucy Martinez, Adam Martinson, Molly Oldham, "Lehmer Parking
   Functions and Their Outcomes", arXiv:2603.20535, https://arxiv.org/abs/2603.20535. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Order.Partition.Finpartition

import PaperLib.Combinatorics.Enumerative.Twelvefold

/-!
# Set Partition Extrema, Active-Block Depth, and Bell Numbers

This module formalizes the block-extrema and active-block depth part of Section 3.2 of Melissa
Beerbower, Jennifer Elder, Pamela E. Harris, Ilana Lavene,
Lucy Martinez, Adam Martinson, and Molly Oldham, *Lehmer Parking Functions and Their Outcomes*
(`arXiv:2603.20535v1`, `Final_Article_August_2025.tex`). Set
partitions of `[n]` are modeled canonically on zero-indexed `Fin n` via
`Finpartition (Finset.univ : Finset (Fin n))`.

## Main declarations

- **Block extrema sets and membership/cardinality API**:
  `Papers.arxiv_2603_20535.blockMins`,
  `Papers.arxiv_2603_20535.blockMaxs`,
  `Papers.arxiv_2603_20535.blockMins_def`,
  `Papers.arxiv_2603_20535.blockMaxs_def`,
  `Papers.arxiv_2603_20535.mem_blockMins_iff`,
  `Papers.arxiv_2603_20535.mem_blockMaxs_iff`,
  `Papers.arxiv_2603_20535.min'_mem_blockMins`,
  `Papers.arxiv_2603_20535.max'_mem_blockMaxs`,
  `Papers.arxiv_2603_20535.mem_blockMins_iff_forall_le`,
  `Papers.arxiv_2603_20535.mem_blockMaxs_iff_forall_ge`,
  `Papers.arxiv_2603_20535.blockMins_eq_filter`,
  `Papers.arxiv_2603_20535.blockMaxs_eq_filter`,
  `Papers.arxiv_2603_20535.card_blockMins_eq_card_parts`,
  `Papers.arxiv_2603_20535.card_blockMaxs_eq_card_parts`,
  `Papers.arxiv_2603_20535.blockMins_card_eq_blockMaxs_card`,
  `Papers.arxiv_2603_20535.mem_blockMins_and_mem_blockMaxs_iff`.
- **Active-block depth identities and strict positivity**:
  `Papers.arxiv_2603_20535.card_filter_blockMins_le`,
  `Papers.arxiv_2603_20535.card_filter_blockMaxs_lt`,
  `Papers.arxiv_2603_20535.card_filter_blockMaxs_lt_add_active`,
  `Papers.arxiv_2603_20535.activeBlocks_card_eq_one_add`,
  `Papers.arxiv_2603_20535.int_card_filter_blockMins_sub_blockMaxs`,
  `Papers.arxiv_2603_20535.card_filter_blockMaxs_lt_lt_card_filter_blockMins_le`.
- **Bell-number enumeration**:
  `Papers.arxiv_2603_20535.card_finpartition_univ`.

## Source correspondence

Anchored to Section 3 intro and Section 3.2 of
`Final_Article_August_2025.tex` (`arXiv:2603.20535v1`):

- `\label{lem:set partitions are balanced}`: `blockMins_card_eq_blockMaxs_card`,
  `card_filter_blockMaxs_lt_add_active`, `int_card_filter_blockMins_sub_blockMaxs`,
  `card_filter_blockMaxs_lt_lt_card_filter_blockMins_le`.
- Bell-number enumeration (Section 3 intro corollary): `card_finpartition_univ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_20535

/-! ### Block Extrema, Active-Block Depth, and Bell Numbers -/

section SetPartitionExtrema

/-- The finset of minimum elements of all blocks of a finite partition `P` of `Fin n`. -/
@[expose]
def blockMins {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) : Finset (Fin n) :=
  P.parts.attach.image fun B ↦ B.1.min' (P.nonempty_of_mem_parts B.2)

/-- The finset of maximum elements of all blocks of a finite partition `P` of `Fin n`. -/
@[expose]
def blockMaxs {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) : Finset (Fin n) :=
  P.parts.attach.image fun B ↦ B.1.max' (P.nonempty_of_mem_parts B.2)

/-- Definitional unfolding of `blockMins`. -/
theorem blockMins_def {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    blockMins P = P.parts.attach.image fun B ↦ B.1.min' (P.nonempty_of_mem_parts B.2) := by
  rfl

/-- Definitional unfolding of `blockMaxs`. -/
theorem blockMaxs_def {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    blockMaxs P = P.parts.attach.image fun B ↦ B.1.max' (P.nonempty_of_mem_parts B.2) := by
  rfl

/-- Membership characterization for `blockMins`. -/
@[simp, grind =]
theorem mem_blockMins_iff {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) {i : Fin n} :
    i ∈ blockMins P ↔
      ∃ (B : Finset (Fin n)) (hB : B ∈ P.parts), B.min' (P.nonempty_of_mem_parts hB) = i := by
  simp [blockMins_def]

/-- Membership characterization for `blockMaxs`. -/
@[simp, grind =]
theorem mem_blockMaxs_iff {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) {i : Fin n} :
    i ∈ blockMaxs P ↔
      ∃ (B : Finset (Fin n)) (hB : B ∈ P.parts), B.max' (P.nonempty_of_mem_parts hB) = i := by
  simp [blockMaxs_def]

/-- The minimum of any block `B ∈ P.parts` belongs to `blockMins P`. -/
theorem min'_mem_blockMins {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    {B : Finset (Fin n)} (hB : B ∈ P.parts) :
    B.min' (P.nonempty_of_mem_parts hB) ∈ blockMins P :=
  (mem_blockMins_iff P).mpr ⟨B, hB, rfl⟩

/-- The maximum of any block `B ∈ P.parts` belongs to `blockMaxs P`. -/
theorem max'_mem_blockMaxs {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    {B : Finset (Fin n)} (hB : B ∈ P.parts) :
    B.max' (P.nonempty_of_mem_parts hB) ∈ blockMaxs P :=
  (mem_blockMaxs_iff P).mpr ⟨B, hB, rfl⟩

/-- An element `i : Fin n` belongs to `blockMins P` if and only if it is the least element of its
own block `P.part i`. -/
theorem mem_blockMins_iff_forall_le {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    {i : Fin n} : i ∈ blockMins P ↔ ∀ j ∈ P.part i, i ≤ j := by
  rw [mem_blockMins_iff]
  constructor
  · rintro ⟨B, hB, rfl⟩
    have hmem : B.min' (P.nonempty_of_mem_parts hB) ∈ B := Finset.min'_mem _ _
    rw [P.part_eq_of_mem hB hmem]
    exact fun j hj ↦ Finset.min'_le _ _ hj
  · intro hle
    have hB : P.part i ∈ P.parts := P.part_mem.2 (Finset.mem_univ i)
    refine ⟨P.part i, hB, le_antisymm ?_ ?_⟩
    · exact Finset.min'_le _ _ (P.mem_part (Finset.mem_univ i))
    · exact Finset.le_min' _ _ _ hle

/-- An element `i : Fin n` belongs to `blockMaxs P` if and only if it is the greatest element of
its own block `P.part i`. -/
theorem mem_blockMaxs_iff_forall_ge {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    {i : Fin n} : i ∈ blockMaxs P ↔ ∀ j ∈ P.part i, j ≤ i := by
  rw [mem_blockMaxs_iff]
  constructor
  · rintro ⟨B, hB, rfl⟩
    have hmem : B.max' (P.nonempty_of_mem_parts hB) ∈ B := Finset.max'_mem _ _
    rw [P.part_eq_of_mem hB hmem]
    exact fun j hj ↦ Finset.le_max' _ _ hj
  · intro hge
    have hB : P.part i ∈ P.parts := P.part_mem.2 (Finset.mem_univ i)
    refine ⟨P.part i, hB, le_antisymm ?_ ?_⟩
    · exact Finset.max'_le _ _ _ hge
    · exact Finset.le_max' _ _ (P.mem_part (Finset.mem_univ i))

/-- Filter description of `blockMins P` in terms of `P.part`. -/
theorem blockMins_eq_filter {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    blockMins P = Finset.univ.filter fun i : Fin n ↦ ∀ j ∈ P.part i, i ≤ j := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact mem_blockMins_iff_forall_le P

/-- Filter description of `blockMaxs P` in terms of `P.part`. -/
theorem blockMaxs_eq_filter {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    blockMaxs P = Finset.univ.filter fun i : Fin n ↦ ∀ j ∈ P.part i, j ≤ i := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact mem_blockMaxs_iff_forall_ge P

private theorem min'_injOn_parts {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    ∀ B₁ : P.parts, ∀ B₂ : P.parts,
      B₁.1.min' (P.nonempty_of_mem_parts B₁.2) = B₂.1.min' (P.nonempty_of_mem_parts B₂.2) →
        B₁ = B₂ := by
  intro B₁ B₂ hEq
  have hm₁ : B₁.1.min' (P.nonempty_of_mem_parts B₁.2) ∈ B₁.1 := Finset.min'_mem _ _
  have hm₂ : B₁.1.min' (P.nonempty_of_mem_parts B₁.2) ∈ B₂.1 := hEq ▸ Finset.min'_mem _ _
  exact Subtype.ext (P.eq_of_mem_parts B₁.2 B₂.2 hm₁ hm₂)

private theorem max'_injOn_parts {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    ∀ B₁ : P.parts, ∀ B₂ : P.parts,
      B₁.1.max' (P.nonempty_of_mem_parts B₁.2) = B₂.1.max' (P.nonempty_of_mem_parts B₂.2) →
        B₁ = B₂ := by
  intro B₁ B₂ hEq
  have hm₁ : B₁.1.max' (P.nonempty_of_mem_parts B₁.2) ∈ B₁.1 := Finset.max'_mem _ _
  have hm₂ : B₁.1.max' (P.nonempty_of_mem_parts B₁.2) ∈ B₂.1 := hEq ▸ Finset.max'_mem _ _
  exact Subtype.ext (P.eq_of_mem_parts B₁.2 B₂.2 hm₁ hm₂)

/-- The number of block minima equals the number of blocks of `P`. -/
theorem card_blockMins_eq_card_parts {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (blockMins P).card = P.parts.card := by
  rw [blockMins_def, Finset.card_image_of_injective _ (fun B₁ B₂ h ↦ min'_injOn_parts P B₁ B₂ h),
    Finset.card_attach]

/-- The number of block maxima equals the number of blocks of `P`. -/
theorem card_blockMaxs_eq_card_parts {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (blockMaxs P).card = P.parts.card := by
  rw [blockMaxs_def, Finset.card_image_of_injective _ (fun B₁ B₂ h ↦ max'_injOn_parts P B₁ B₂ h),
    Finset.card_attach]

/-- Every partition `P` of `Fin n` has equally many block minima and block maxima. -/
theorem blockMins_card_eq_blockMaxs_card {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (blockMins P).card = (blockMaxs P).card :=
  (card_blockMins_eq_card_parts P).trans (card_blockMaxs_eq_card_parts P).symm

/-- An element `i` lies in both `blockMins P` and `blockMaxs P` if and only if `{i}` is a
singleton block of `P`. -/
theorem mem_blockMins_and_mem_blockMaxs_iff {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) {i : Fin n} :
    i ∈ blockMins P ∧ i ∈ blockMaxs P ↔ P.part i = {i} := by
  rw [mem_blockMins_iff_forall_le, mem_blockMaxs_iff_forall_ge]
  constructor
  · rintro ⟨hmin, hmax⟩
    ext j
    simp only [Finset.mem_singleton]
    exact ⟨fun hj ↦ le_antisymm (hmax j hj) (hmin j hj), fun h ↦ by
      rw [h]; exact P.mem_part (Finset.mem_univ i)⟩
  · intro hp
    rw [hp]
    simp

private theorem min'_le_iff_exists {α : Type*} [LinearOrder α] {s : Finset α}
    (hs : s.Nonempty) {a : α} : s.min' hs ≤ a ↔ ∃ x ∈ s, x ≤ a := by
  constructor
  · intro h
    exact ⟨s.min' hs, Finset.min'_mem s hs, h⟩
  · rintro ⟨x, hx, hxa⟩
    exact (Finset.min'_le s x hx).trans hxa

/-- The number of block minima `≤ i` equals the number of blocks of `P` containing some element
`≤ i`. -/
theorem card_filter_blockMins_le {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (i : Fin n) :
    ((blockMins P).filter (· ≤ i)).card = (P.parts.filter fun B ↦ ∃ x ∈ B, x ≤ i).card := by
  symm
  refine Finset.card_bij
    (fun B hB ↦ B.min' (P.nonempty_of_mem_parts (Finset.mem_filter.1 hB).1)) ?_ ?_ ?_
  · intro B hB
    obtain ⟨hBP, hx⟩ := Finset.mem_filter.1 hB
    exact Finset.mem_filter.2 ⟨min'_mem_blockMins P hBP, (min'_le_iff_exists _).2 hx⟩
  · intro B₁ hB₁ B₂ hB₂ hEq
    have hm₁ := Finset.min'_mem B₁ (P.nonempty_of_mem_parts (Finset.mem_filter.1 hB₁).1)
    have hm₂ := hEq ▸ Finset.min'_mem B₂ (P.nonempty_of_mem_parts (Finset.mem_filter.1 hB₂).1)
    exact P.eq_of_mem_parts (Finset.mem_filter.1 hB₁).1 (Finset.mem_filter.1 hB₂).1 hm₁ hm₂
  · intro m hm
    obtain ⟨hm_min, hmi⟩ := Finset.mem_filter.1 hm
    obtain ⟨B, hB, rfl⟩ := (mem_blockMins_iff P).1 hm_min
    exact ⟨B, Finset.mem_filter.2 ⟨hB, (min'_le_iff_exists _).1 hmi⟩, rfl⟩

/-- The number of block maxima `< i` equals the number of blocks of `P` whose elements are all
strictly less than `i`. -/
theorem card_filter_blockMaxs_lt {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (i : Fin n) :
    ((blockMaxs P).filter (· < i)).card = (P.parts.filter fun B ↦ ∀ x ∈ B, x < i).card := by
  symm
  refine Finset.card_bij
    (fun B hB ↦ B.max' (P.nonempty_of_mem_parts (Finset.mem_filter.1 hB).1)) ?_ ?_ ?_
  · intro B hB
    obtain ⟨hBP, hx⟩ := Finset.mem_filter.1 hB
    exact Finset.mem_filter.2 ⟨max'_mem_blockMaxs P hBP, (Finset.max'_lt_iff _ _).2 hx⟩
  · intro B₁ hB₁ B₂ hB₂ hEq
    have hm₁ := Finset.max'_mem B₁ (P.nonempty_of_mem_parts (Finset.mem_filter.1 hB₁).1)
    have hm₂ := hEq ▸ Finset.max'_mem B₂ (P.nonempty_of_mem_parts (Finset.mem_filter.1 hB₂).1)
    exact P.eq_of_mem_parts (Finset.mem_filter.1 hB₁).1 (Finset.mem_filter.1 hB₂).1 hm₁ hm₂
  · intro m hm
    obtain ⟨hm_max, hmi⟩ := Finset.mem_filter.1 hm
    obtain ⟨B, hB, rfl⟩ := (mem_blockMaxs_iff P).1 hm_max
    exact ⟨B, Finset.mem_filter.2 ⟨hB, (Finset.max'_lt_iff _ _).1 hmi⟩, rfl⟩

/-- Active-block decomposition in `ℕ`: the block minima `≤ i` partition into block maxima `< i`
together with the active blocks spanning `i` (those with minimum `≤ i` and maximum `≥ i`). -/
theorem card_filter_blockMaxs_lt_add_active {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (i : Fin n) :
    ((blockMaxs P).filter (· < i)).card +
        (P.parts.filter fun B ↦ (∃ x ∈ B, x ≤ i) ∧ (∃ y ∈ B, i ≤ y)).card =
      ((blockMins P).filter (· ≤ i)).card := by
  rw [card_filter_blockMaxs_lt, card_filter_blockMins_le]
  let S := P.parts.filter fun B ↦ ∃ x ∈ B, x ≤ i
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun B ↦ ∀ x ∈ B, x < i)
  have h1 : S.filter (fun B ↦ ∀ x ∈ B, x < i) = P.parts.filter fun B ↦ ∀ x ∈ B, x < i := by
    ext B
    simp only [S, Finset.mem_filter]
    refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun ⟨hB, hlt⟩ ↦ ⟨⟨hB, ?_⟩, hlt⟩⟩
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hB
    exact ⟨x, hx, (hlt x hx).le⟩
  have h2 : S.filter (fun B ↦ ¬ ∀ x ∈ B, x < i) =
      P.parts.filter fun B ↦ (∃ x ∈ B, x ≤ i) ∧ (∃ y ∈ B, i ≤ y) := by
    ext B
    simp only [S, Finset.mem_filter, not_forall, not_lt]
    tauto
  rw [h1, h2] at hsplit
  exact hsplit

/-- Separating out the block `P.part i` containing `i`, the number of active blocks spanning `i`
equals `1` plus the number of other blocks containing an element `< i` and an element `> i`. -/
theorem activeBlocks_card_eq_one_add {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (i : Fin n) :
    (P.parts.filter fun B ↦ (∃ x ∈ B, x ≤ i) ∧ (∃ y ∈ B, i ≤ y)).card =
      1 + (P.parts.filter fun B ↦ i ∉ B ∧ (∃ x ∈ B, x < i) ∧ (∃ y ∈ B, i < y)).card := by
  let A := P.parts.filter fun B ↦ (∃ x ∈ B, x ≤ i) ∧ (∃ y ∈ B, i ≤ y)
  have hpi : P.part i ∈ A := Finset.mem_filter.2
    ⟨P.part_mem.2 (Finset.mem_univ i), ⟨i, P.mem_part (Finset.mem_univ i), le_rfl⟩,
      ⟨i, P.mem_part (Finset.mem_univ i), le_rfl⟩⟩
  have hrest : A.erase (P.part i) =
      P.parts.filter fun B ↦ i ∉ B ∧ (∃ x ∈ B, x < i) ∧ (∃ y ∈ B, i < y) := by
    ext B
    simp only [A, Finset.mem_erase, Finset.mem_filter]
    constructor
    · rintro ⟨hBne, hBP, ⟨x, hx, hxi⟩, ⟨y, hy, hiy⟩⟩
      have hiB : i ∉ B := fun hi ↦ hBne (P.part_eq_of_mem hBP hi).symm
      refine ⟨hBP, hiB, ⟨x, hx, ?_⟩, ⟨y, hy, ?_⟩⟩
      · exact lt_of_le_of_ne hxi (fun heq ↦ hiB (heq ▸ hx))
      · exact lt_of_le_of_ne hiy (fun heq ↦ hiB (heq.symm ▸ hy))
    · rintro ⟨hBP, hiB, ⟨x, hx, hxi⟩, ⟨y, hy, hiy⟩⟩
      refine ⟨fun heq ↦ hiB (heq ▸ P.mem_part (Finset.mem_univ i)),
        hBP, ⟨x, hx, hxi.le⟩, ⟨y, hy, hiy.le⟩⟩
  have hcard := Finset.card_erase_add_one hpi
  rw [hrest] at hcard
  change (P.parts.filter fun B ↦ i ∉ B ∧ (∃ x ∈ B, x < i) ∧ (∃ y ∈ B, i < y)).card + 1 =
      (P.parts.filter fun B ↦ (∃ x ∈ B, x ≤ i) ∧ (∃ y ∈ B, i ≤ y)).card at hcard
  omega

/-- Integer depth identity for block extrema: at every `i : Fin n`,
`|(blockMins P) ∩ [0, i]| - |(blockMaxs P) ∩ [0, i)|` equals the number of active blocks of `P`
spanning `i`. -/
theorem int_card_filter_blockMins_sub_blockMaxs {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (i : Fin n) :
    (((blockMins P).filter (· ≤ i)).card : ℤ) - (((blockMaxs P).filter (· < i)).card : ℤ) =
      ((P.parts.filter fun B ↦ (∃ x ∈ B, x ≤ i) ∧ (∃ y ∈ B, i ≤ y)).card : ℤ) := by
  have h := congrArg (Nat.cast (R := ℤ)) (card_filter_blockMaxs_lt_add_active P i)
  push_cast at h
  omega

/-- For every finite partition `P` of `Fin n` and every `i : Fin n`, strictly more block minima
occur at or before `i` than block maxima strictly before `i`. -/
theorem card_filter_blockMaxs_lt_lt_card_filter_blockMins_le {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (i : Fin n) :
    ((blockMaxs P).filter (· < i)).card < ((blockMins P).filter (· ≤ i)).card := by
  have hadd := card_filter_blockMaxs_lt_add_active P i
  have hact := activeBlocks_card_eq_one_add P i
  omega

/-- The total number of set partitions of `Fin n` equals the `n`-th Bell number `n.bell`. -/
theorem card_finpartition_univ (n : ℕ) :
    Fintype.card (Finpartition (Finset.univ : Finset (Fin n))) = n.bell := by
  simpa using Finpartition.card_finpartition (Finset.univ : Finset (Fin n))

end SetPartitionExtrema

end Papers.arxiv_2603_20535
