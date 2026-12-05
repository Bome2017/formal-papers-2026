module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo Henrique Cunha Gomes, "An explicit
   family of 30 blocks meeting every 6-set of [60] in at least two points", arXiv:2601.04295,
   https://arxiv.org/abs/2601.04295. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.ResolvableTriple
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Tactic.FinCases

/-!
# Construction of the 30-Block Family on `[60]`

This module formalizes the block-family construction from Sections 2 and 4 of
`arXiv:2601.04295`:

1. **General paired-partition recombination**: Given `2 * m` pairwise disjoint base blocks
   `G : Fin (2 * m) → Finset V`, paired as `(G (2p), G (2p + 1))` and each split into two
   disjoint halves `H i 0` and `H i 1` of size `r ≥ 1`, the family `partitionedBlocks G H`
   consisting of the `2 * m` base blocks and the `4 * m` recombined blocks
   `H (2p) u ∪ H (2p + 1) v` is `(2 * r)`-uniform of cardinality `6 * m`, and forms a
   `TauCeti.UniformHypergraph (2 * r) V`.
2. **Concrete construction on `[60] = {1, ..., 60}`**: Specializing to `m = 5`, `r = 3`,
   `G_i = {6(i - 1) + 1, ..., 6i}`, and splitting each `G_i` into its lower and upper triples
   gives `explicitBlocks` of cardinality `30` consisting of `6`-element subsets of `[60]`.
3. **Explicit 30-block roster**: Verification that `explicitBlocks` equals the exact `30`
   `6`-element sets listed in Section 4 (`sectionFourBlocks`).

## Main declarations

- `Papers.arxiv_2601_04295.pairedBaseLeft`, `Papers.arxiv_2601_04295.pairedBaseRight`,
  `Papers.arxiv_2601_04295.pairIndex`: index pairing between `Fin (2 * m)` and `Fin m`.
- `Papers.arxiv_2601_04295.baseBlockFamily`, `Papers.arxiv_2601_04295.recombinedBlock`,
  `Papers.arxiv_2601_04295.recombinedBlockFamily`,
  `Papers.arxiv_2601_04295.partitionedBlocks`: general paired-partition block construction.
- `Papers.arxiv_2601_04295.card_partitionedBlocks`,
  `Papers.arxiv_2601_04295.mem_partitionedBlocks_card`,
  `Papers.arxiv_2601_04295.partitionedHypergraph`,
  `Papers.arxiv_2601_04295.isParallelClass_baseBlockFamily`: uniformity, exact block count
  `6 * m`, `TauCeti.UniformHypergraph` packaging, and `BlockDesign.IsParallelClass` bridge.
- `Papers.arxiv_2601_04295.groundSet`, `Papers.arxiv_2601_04295.baseBlock`,
  `Papers.arxiv_2601_04295.baseBlockOneBased`, `Papers.arxiv_2601_04295.baseHalf`,
  `Papers.arxiv_2601_04295.recombinedExplicitBlock`,
  `Papers.arxiv_2601_04295.explicitBlocks`: concrete `[60]` construction (`#explicitBlocks = 30`).
- `Papers.arxiv_2601_04295.sectionFourBaseList`,
  `Papers.arxiv_2601_04295.sectionFourRecombinedList`,
  `Papers.arxiv_2601_04295.sectionFourBlocks`,
  `Papers.arxiv_2601_04295.explicitBlocks_eq_sectionFourBlocks`: exact Section 4 list match.

## Source correspondence

From `main.tex` (`arXiv:2601.04295`):

- Section 1 (`main.tex:50-55`): `groundSet` (`[60] = {1, ..., 60}`).
- Section 2 (`main.tex:56-82`): `partitionedBlocks`, `baseBlock`, `baseBlockOneBased`, `baseHalf`,
  `recombinedExplicitBlock`, `explicitBlocks`, `card_explicitBlocks`.
- Section 4 (`main.tex:118-159`): `sectionFourBaseList`, `sectionFourRecombinedList`,
  `sectionFourBlocks`, `explicitBlocks_eq_sectionFourBlocks`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_04295

open Finset

/-! ### 1. Index Pairing and General Recombined Block Families -/

section GeneralPartition

/-- Left member `2p` of the `p`-th pair `(G_{2p}, G_{2p+1})` in `Fin (2 * m)`. -/
def pairedBaseLeft {m : ℕ} (p : Fin m) : Fin (2 * m) :=
  ⟨2 * p.1, by omega⟩

/-- Right member `2p + 1` of the `p`-th pair `(G_{2p}, G_{2p+1})` in `Fin (2 * m)`. -/
def pairedBaseRight {m : ℕ} (p : Fin m) : Fin (2 * m) :=
  ⟨2 * p.1 + 1, by omega⟩

/-- Pair index `⌊i / 2⌋` assigning each base block index `i : Fin (2 * m)` to its pair
in `Fin m`. -/
def pairIndex {m : ℕ} (i : Fin (2 * m)) : Fin m :=
  ⟨i.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩

/-- Definitional unfolding of `pairedBaseLeft`. -/
lemma pairedBaseLeft_def {m : ℕ} (p : Fin m) :
    pairedBaseLeft p = ⟨2 * p.1, by omega⟩ := by rfl

/-- Definitional unfolding of `pairedBaseRight`. -/
lemma pairedBaseRight_def {m : ℕ} (p : Fin m) :
    pairedBaseRight p = ⟨2 * p.1 + 1, by omega⟩ := by rfl

/-- Definitional unfolding of `pairIndex`. -/
lemma pairIndex_def {m : ℕ} (i : Fin (2 * m)) :
    pairIndex i = ⟨i.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩ := by rfl

/-- Value of `pairedBaseLeft` on `ℕ`. -/
@[simp]
lemma val_pairedBaseLeft {m : ℕ} (p : Fin m) : (pairedBaseLeft p).1 = 2 * p.1 := by rfl

/-- Value of `pairedBaseRight` on `ℕ`. -/
@[simp]
lemma val_pairedBaseRight {m : ℕ} (p : Fin m) : (pairedBaseRight p).1 = 2 * p.1 + 1 := by rfl

/-- Value of `pairIndex` on `ℕ`. -/
@[simp]
lemma val_pairIndex {m : ℕ} (i : Fin (2 * m)) : (pairIndex i).1 = i.1 / 2 := by rfl

/-- Left members belong to their corresponding pair. -/
@[simp]
lemma pairIndex_pairedBaseLeft {m : ℕ} (p : Fin m) :
    pairIndex (pairedBaseLeft p) = p := by
  ext; simp

/-- Right members belong to their corresponding pair. -/
@[simp]
lemma pairIndex_pairedBaseRight {m : ℕ} (p : Fin m) :
    pairIndex (pairedBaseRight p) = p := by
  ext; simp; omega

/-- The two members of any pair are distinct. -/
lemma pairedBaseLeft_ne_pairedBaseRight {m : ℕ} (p : Fin m) :
    pairedBaseLeft p ≠ pairedBaseRight p := by
  intro h
  have hval := congrArg Fin.val h
  simp only [val_pairedBaseLeft, val_pairedBaseRight] at hval
  omega

/-- Every base-block index with `pairIndex i = p` is either `pairedBaseLeft p` or
`pairedBaseRight p`. -/
lemma eq_pairedBaseLeft_or_pairedBaseRight_of_pairIndex_eq {m : ℕ} {i : Fin (2 * m)} {p : Fin m}
    (h : pairIndex i = p) : i = pairedBaseLeft p ∨ i = pairedBaseRight p := by
  have hv : i.1 / 2 = p.1 := by simpa using congrArg Fin.val h
  have hmod : i.1 % 2 = 0 ∨ i.1 % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · left; ext; simp; omega
  · right; ext; simp; omega

/-- `pairedBaseLeft` is injective. -/
lemma injective_pairedBaseLeft (m : ℕ) : Function.Injective (@pairedBaseLeft m) := by
  intro p q h
  have hval := congrArg Fin.val h
  simp only [val_pairedBaseLeft] at hval
  exact Fin.ext (by omega)

/-- `pairedBaseRight` is injective. -/
lemma injective_pairedBaseRight (m : ℕ) : Function.Injective (@pairedBaseRight m) := by
  intro p q h
  have hval := congrArg Fin.val h
  simp only [val_pairedBaseRight] at hval
  exact Fin.ext (by omega)

/-- Base-block family `{G i | i : Fin (2 * m)}`. -/
def baseBlockFamily {V : Type*} [DecidableEq V] {m : ℕ} (G : Fin (2 * m) → Finset V) :
    Finset (Finset V) :=
  Finset.univ.image G

/-- Definitional unfolding of `baseBlockFamily`. -/
lemma baseBlockFamily_def {V : Type*} [DecidableEq V] {m : ℕ} (G : Fin (2 * m) → Finset V) :
    baseBlockFamily G = Finset.univ.image G := by rfl

/-- Membership characterization for `baseBlockFamily`. -/
@[simp]
lemma mem_baseBlockFamily {V : Type*} [DecidableEq V] {m : ℕ} {G : Fin (2 * m) → Finset V}
    {B : Finset V} : B ∈ baseBlockFamily G ↔ ∃ i : Fin (2 * m), G i = B := by
  simp [baseBlockFamily_def]

/-- Recombined block `H (2p) u ∪ H (2p + 1) v` formed from half `u` of `G_{2p}` and half `v` of
`G_{2p+1}`. -/
def recombinedBlock {V : Type*} [DecidableEq V] {m : ℕ}
    (H : Fin (2 * m) → Fin 2 → Finset V) (p : Fin m) (u v : Fin 2) : Finset V :=
  H (pairedBaseLeft p) u ∪ H (pairedBaseRight p) v

/-- Definitional unfolding of `recombinedBlock`. -/
lemma recombinedBlock_def {V : Type*} [DecidableEq V] {m : ℕ}
    (H : Fin (2 * m) → Fin 2 → Finset V) (p : Fin m) (u v : Fin 2) :
    recombinedBlock H p u v = H (pairedBaseLeft p) u ∪ H (pairedBaseRight p) v := by rfl

/-- Family of all `4 * m` recombined blocks `recombinedBlock H p u v`. -/
def recombinedBlockFamily {V : Type*} [DecidableEq V] {m : ℕ}
    (H : Fin (2 * m) → Fin 2 → Finset V) : Finset (Finset V) :=
  (Finset.univ : Finset (Fin m × Fin 2 × Fin 2)).image fun q ↦ recombinedBlock H q.1 q.2.1 q.2.2

/-- Definitional unfolding of `recombinedBlockFamily`. -/
lemma recombinedBlockFamily_def {V : Type*} [DecidableEq V] {m : ℕ}
    (H : Fin (2 * m) → Fin 2 → Finset V) :
    recombinedBlockFamily H =
      (Finset.univ : Finset (Fin m × Fin 2 × Fin 2)).image
        fun q ↦ recombinedBlock H q.1 q.2.1 q.2.2 := by rfl

/-- Membership characterization for `recombinedBlockFamily`. -/
@[simp]
lemma mem_recombinedBlockFamily {V : Type*} [DecidableEq V] {m : ℕ}
    {H : Fin (2 * m) → Fin 2 → Finset V} {B : Finset V} :
    B ∈ recombinedBlockFamily H ↔
      ∃ (p : Fin m) (u v : Fin 2), recombinedBlock H p u v = B := by
  simp only [recombinedBlockFamily_def, mem_image, mem_univ, true_and, Prod.exists]

/-- Combined block family `baseBlockFamily G ∪ recombinedBlockFamily H`. -/
def partitionedBlocks {V : Type*} [DecidableEq V] {m : ℕ}
    (G : Fin (2 * m) → Finset V) (H : Fin (2 * m) → Fin 2 → Finset V) : Finset (Finset V) :=
  baseBlockFamily G ∪ recombinedBlockFamily H

/-- Definitional unfolding of `partitionedBlocks`. -/
lemma partitionedBlocks_def {V : Type*} [DecidableEq V] {m : ℕ}
    (G : Fin (2 * m) → Finset V) (H : Fin (2 * m) → Fin 2 → Finset V) :
    partitionedBlocks G H = baseBlockFamily G ∪ recombinedBlockFamily H := by rfl

/-- Membership characterization for `partitionedBlocks`. -/
@[simp]
lemma mem_partitionedBlocks {V : Type*} [DecidableEq V] {m : ℕ}
    {G : Fin (2 * m) → Finset V} {H : Fin (2 * m) → Fin 2 → Finset V} {B : Finset V} :
    B ∈ partitionedBlocks G H ↔ B ∈ baseBlockFamily G ∨ B ∈ recombinedBlockFamily H := by
  simp [partitionedBlocks_def]

/-- When all base blocks are nonempty and pairwise disjoint, `G` is injective. -/
lemma base_injective_of_pairwise_disjoint {V : Type*} {m : ℕ} {G : Fin (2 * m) → Finset V}
    (hG_disj : Pairwise (fun i j ↦ Disjoint (G i) (G j)))
    (hG_ne : ∀ i, (G i).Nonempty) :
    Function.Injective G := by
  intro i j hij
  by_contra hne
  obtain ⟨x, hx⟩ := hG_ne i
  have hdisj := hG_disj hne
  exact (disjoint_left.mp hdisj) hx (hij ▸ hx)

section GeneralProperties

variable {V : Type*} [DecidableEq V] {m r : ℕ}
  {G : Fin (2 * m) → Finset V} {H : Fin (2 * m) → Fin 2 → Finset V}

/-- Every base block `G i` split into two disjoint halves of size `r` has size `2 * r`. -/
lemma card_base_eq_of_split
    (hH_union : ∀ i, H i 0 ∪ H i 1 = G i)
    (hH_disj : ∀ i, Disjoint (H i 0) (H i 1))
    (hH_card : ∀ i u, #(H i u) = r) (i : Fin (2 * m)) :
    #(G i) = 2 * r := by
  rw [← hH_union i, card_union_of_disjoint (hH_disj i), hH_card i 0, hH_card i 1]
  omega

/-- Each recombined block `recombinedBlock H p u v` has cardinality `2 * r`. -/
lemma card_recombinedBlock
    (hG_disj : Pairwise (fun i j ↦ Disjoint (G i) (G j)))
    (hH_union : ∀ i, H i 0 ∪ H i 1 = G i)
    (hH_card : ∀ i u, #(H i u) = r) (p : Fin m) (u v : Fin 2) :
    #(recombinedBlock H p u v) = 2 * r := by
  have hsubL : H (pairedBaseLeft p) u ⊆ G (pairedBaseLeft p) := by
    rw [← hH_union (pairedBaseLeft p)]
    fin_cases u
    · exact subset_union_left
    · exact subset_union_right
  have hsubR : H (pairedBaseRight p) v ⊆ G (pairedBaseRight p) := by
    rw [← hH_union (pairedBaseRight p)]
    fin_cases v
    · exact subset_union_left
    · exact subset_union_right
  have hdisj : Disjoint (H (pairedBaseLeft p) u) (H (pairedBaseRight p) v) :=
    (hG_disj (pairedBaseLeft_ne_pairedBaseRight p)).mono hsubL hsubR
  rw [recombinedBlock_def, card_union_of_disjoint hdisj, hH_card, hH_card]
  omega

/-- Every block in `partitionedBlocks G H` has cardinality `2 * r`. -/
theorem mem_partitionedBlocks_card
    (hG_disj : Pairwise (fun i j ↦ Disjoint (G i) (G j)))
    (hH_union : ∀ i, H i 0 ∪ H i 1 = G i)
    (hH_disj : ∀ i, Disjoint (H i 0) (H i 1))
    (hH_card : ∀ i u, #(H i u) = r)
    {B : Finset V} (hB : B ∈ partitionedBlocks G H) :
    #B = 2 * r := by
  rcases mem_partitionedBlocks.mp hB with hB1 | hB2
  · obtain ⟨i, rfl⟩ := mem_baseBlockFamily.mp hB1
    exact card_base_eq_of_split hH_union hH_disj hH_card i
  · obtain ⟨p, u, v, rfl⟩ := mem_recombinedBlockFamily.mp hB2
    exact card_recombinedBlock hG_disj hH_union hH_card p u v

private lemma half_subset_base (hH_union : ∀ i, H i 0 ∪ H i 1 = G i)
    (i : Fin (2 * m)) (u : Fin 2) : H i u ⊆ G i := by
  rw [← hH_union i]
  fin_cases u
  · exact subset_union_left
  · exact subset_union_right

/-- Card of `baseBlockFamily G` is `2 * m` when base blocks are nonempty and pairwise disjoint. -/
theorem card_baseBlockFamily
    (hG_disj : Pairwise (fun i j ↦ Disjoint (G i) (G j)))
    (hG_ne : ∀ i, (G i).Nonempty) :
    #(baseBlockFamily G) = 2 * m := by
  rw [baseBlockFamily_def,
    card_image_of_injective _ (base_injective_of_pairwise_disjoint hG_disj hG_ne)]
  simp

/-- When all halves are nonempty and disjoint and base blocks are pairwise disjoint,
`recombinedBlock H` is injective on `Fin m × Fin 2 × Fin 2`. -/
lemma recombinedBlock_injective
    (hG_disj : Pairwise (fun i j ↦ Disjoint (G i) (G j)))
    (hH_union : ∀ i, H i 0 ∪ H i 1 = G i)
    (hH_disj : ∀ i, Disjoint (H i 0) (H i 1))
    (hH_ne : ∀ i u, (H i u).Nonempty) :
    Function.Injective (fun q : Fin m × Fin 2 × Fin 2 ↦ recombinedBlock H q.1 q.2.1 q.2.2) := by
  rintro ⟨p₁, u₁, v₁⟩ ⟨p₂, u₂, v₂⟩ heq
  dsimp only at heq
  obtain ⟨x, hx⟩ := hH_ne (pairedBaseLeft p₁) u₁
  have hx_rec : x ∈ recombinedBlock H p₁ u₁ v₁ := by
    rw [recombinedBlock_def]
    exact mem_union_left _ hx
  rw [heq, recombinedBlock_def, mem_union] at hx_rec
  have hxG1 : x ∈ G (pairedBaseLeft p₁) := half_subset_base hH_union _ _ hx
  have hp : p₁ = p₂ := by
    rcases hx_rec with hx2 | hx2
    · have hxG2 : x ∈ G (pairedBaseLeft p₂) := half_subset_base hH_union _ _ hx2
      have hidx : pairedBaseLeft p₁ = pairedBaseLeft p₂ := by
        by_contra hne
        exact (disjoint_left.mp (hG_disj hne)) hxG1 hxG2
      exact injective_pairedBaseLeft m hidx
    · have hxG2 : x ∈ G (pairedBaseRight p₂) := half_subset_base hH_union _ _ hx2
      have hidx : pairedBaseLeft p₁ = pairedBaseRight p₂ := by
        by_contra hne
        exact (disjoint_left.mp (hG_disj hne)) hxG1 hxG2
      have hval := congrArg Fin.val hidx
      simp only [val_pairedBaseLeft, val_pairedBaseRight] at hval
      omega
  subst hp
  have hu : u₁ = u₂ := by
    have hx2 : x ∈ H (pairedBaseLeft p₁) u₂ ∪ H (pairedBaseRight p₁) v₂ := by
      rw [← recombinedBlock_def, ← heq, recombinedBlock_def]
      exact mem_union_left _ hx
    rw [mem_union] at hx2
    rcases hx2 with hx2 | hx2
    · by_contra hne
      have hd : Disjoint (H (pairedBaseLeft p₁) u₁) (H (pairedBaseLeft p₁) u₂) := by
        fin_cases u₁ <;> fin_cases u₂
        · exact False.elim (hne rfl)
        · exact hH_disj _
        · exact (hH_disj _).symm
        · exact False.elim (hne rfl)
      exact (disjoint_left.mp hd) hx hx2
    · have hxG2 : x ∈ G (pairedBaseRight p₁) := half_subset_base hH_union _ _ hx2
      exact False.elim
        ((disjoint_left.mp (hG_disj (pairedBaseLeft_ne_pairedBaseRight p₁))) hxG1 hxG2)
  have hv : v₁ = v₂ := by
    obtain ⟨y, hy⟩ := hH_ne (pairedBaseRight p₁) v₁
    have hyG1 : y ∈ G (pairedBaseRight p₁) := half_subset_base hH_union _ _ hy
    have hy2 : y ∈ H (pairedBaseLeft p₁) u₂ ∪ H (pairedBaseRight p₁) v₂ := by
      rw [← recombinedBlock_def, ← heq, recombinedBlock_def]
      exact mem_union_right _ hy
    rw [mem_union] at hy2
    rcases hy2 with hy2 | hy2
    · have hyG2 : y ∈ G (pairedBaseLeft p₁) := half_subset_base hH_union _ _ hy2
      exact False.elim
        ((disjoint_left.mp (hG_disj (pairedBaseLeft_ne_pairedBaseRight p₁).symm)) hyG1 hyG2)
    · by_contra hne
      have hd : Disjoint (H (pairedBaseRight p₁) v₁) (H (pairedBaseRight p₁) v₂) := by
        fin_cases v₁ <;> fin_cases v₂
        · exact False.elim (hne rfl)
        · exact hH_disj _
        · exact (hH_disj _).symm
        · exact False.elim (hne rfl)
      exact (disjoint_left.mp hd) hy hy2
  subst hu; subst hv; rfl

/-- Card of `recombinedBlockFamily H` is `4 * m`. -/
theorem card_recombinedBlockFamily
    (hG_disj : Pairwise (fun i j ↦ Disjoint (G i) (G j)))
    (hH_union : ∀ i, H i 0 ∪ H i 1 = G i)
    (hH_disj : ∀ i, Disjoint (H i 0) (H i 1))
    (hH_ne : ∀ i u, (H i u).Nonempty) :
    #(recombinedBlockFamily H) = 4 * m := by
  rw [recombinedBlockFamily_def,
    card_image_of_injective _ (recombinedBlock_injective hG_disj hH_union hH_disj hH_ne)]
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
  omega

/-- No recombined block can equal a base block when halves are nonempty and base blocks are
pairwise disjoint. -/
theorem disjoint_baseBlockFamily_recombinedBlockFamily
    (hG_disj : Pairwise (fun i j ↦ Disjoint (G i) (G j)))
    (hH_union : ∀ i, H i 0 ∪ H i 1 = G i)
    (hH_ne : ∀ i u, (H i u).Nonempty) :
    Disjoint (baseBlockFamily G) (recombinedBlockFamily H) := by
  rw [disjoint_left]
  intro B hB1 hB2
  obtain ⟨i, rfl⟩ := mem_baseBlockFamily.mp hB1
  obtain ⟨p, u, v, hEq⟩ := mem_recombinedBlockFamily.mp hB2
  obtain ⟨x, hx⟩ := hH_ne (pairedBaseLeft p) u
  obtain ⟨y, hy⟩ := hH_ne (pairedBaseRight p) v
  have hxGi : x ∈ G i := by
    rw [← hEq, recombinedBlock_def]
    exact mem_union_left _ hx
  have hyGi : y ∈ G i := by
    rw [← hEq, recombinedBlock_def]
    exact mem_union_right _ hy
  have hxL : x ∈ G (pairedBaseLeft p) := half_subset_base hH_union _ _ hx
  have hyR : y ∈ G (pairedBaseRight p) := half_subset_base hH_union _ _ hy
  have hiL : i = pairedBaseLeft p := by
    by_contra hne
    exact (disjoint_left.mp (hG_disj hne)) hxGi hxL
  have hiR : i = pairedBaseRight p := by
    by_contra hne
    exact (disjoint_left.mp (hG_disj hne)) hyGi hyR
  exact pairedBaseLeft_ne_pairedBaseRight p (hiL.symm.trans hiR)

/-- The total number of blocks in `partitionedBlocks G H` is `2 * m + 4 * m = 6 * m`
(`= 30` when `m = 5`). -/
theorem card_partitionedBlocks
    (hG_disj : Pairwise (fun i j ↦ Disjoint (G i) (G j)))
    (hH_union : ∀ i, H i 0 ∪ H i 1 = G i)
    (hH_disj : ∀ i, Disjoint (H i 0) (H i 1))
    (hH_ne : ∀ i u, (H i u).Nonempty) :
    #(partitionedBlocks G H) = 6 * m := by
  have hG_ne : ∀ i, (G i).Nonempty := fun i ↦ by
    obtain ⟨x, hx⟩ := hH_ne i 0
    exact ⟨x, half_subset_base hH_union i 0 hx⟩
  rw [partitionedBlocks_def,
    card_union_of_disjoint (disjoint_baseBlockFamily_recombinedBlockFamily hG_disj hH_union hH_ne),
    card_baseBlockFamily hG_disj hG_ne,
    card_recombinedBlockFamily hG_disj hH_union hH_disj hH_ne]
  omega

/-- Every block of `partitionedBlocks G H` is contained in the union `Finset.univ.biUnion G`. -/
theorem partitionedBlocks_subset_biUnion
    (hH_union : ∀ i, H i 0 ∪ H i 1 = G i)
    {B : Finset V} (hB : B ∈ partitionedBlocks G H) :
    B ⊆ Finset.univ.biUnion G := by
  rcases mem_partitionedBlocks.mp hB with hB1 | hB2
  · obtain ⟨i, rfl⟩ := mem_baseBlockFamily.mp hB1
    exact subset_biUnion_of_mem G (mem_univ i)
  · obtain ⟨p, u, v, rfl⟩ := mem_recombinedBlockFamily.mp hB2
    rw [recombinedBlock_def]
    exact union_subset
      ((half_subset_base hH_union _ _).trans (subset_biUnion_of_mem G (mem_univ _)))
      ((half_subset_base hH_union _ _).trans (subset_biUnion_of_mem G (mem_univ _)))

/-- Packaging `partitionedBlocks G H` as a `(2 * r)`-uniform hypergraph `TauCeti.UniformHypergraph`
on `V`. -/
def partitionedHypergraph
    (hG_disj : Pairwise (fun i j ↦ Disjoint (G i) (G j)))
    (hH_union : ∀ i, H i 0 ∪ H i 1 = G i)
    (hH_disj : ∀ i, Disjoint (H i 0) (H i 1))
    (hH_card : ∀ i u, #(H i u) = r) :
    TauCeti.UniformHypergraph (2 * r) V where
  edges := partitionedBlocks G H
  edge_card _ hB := mem_partitionedBlocks_card hG_disj hH_union hH_disj hH_card hB

/-- Edges of `partitionedHypergraph` coincide with `partitionedBlocks G H`. -/
@[simp]
lemma edges_partitionedHypergraph
    (hG_disj : Pairwise (fun i j ↦ Disjoint (G i) (G j)))
    (hH_union : ∀ i, H i 0 ∪ H i 1 = G i)
    (hH_disj : ∀ i, Disjoint (H i 0) (H i 1))
    (hH_card : ∀ i u, #(H i u) = r) :
    (partitionedHypergraph hG_disj hH_union hH_disj hH_card).edges =
      partitionedBlocks G H := by rfl

/-- When the pairwise disjoint nonempty base blocks `G` cover `V`, `baseBlockFamily G` is a
`BlockDesign.IsParallelClass` on `V`. -/
theorem isParallelClass_baseBlockFamily
    (hG_disj : Pairwise (fun i j ↦ Disjoint (G i) (G j)))
    (hG_ne : ∀ i, (G i).Nonempty)
    (hG_cov : ∀ x : V, ∃ i, x ∈ G i) :
    BlockDesign.IsParallelClass (baseBlockFamily G) := by
  rw [BlockDesign.isParallelClass_iff_forall]
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨i, rfl⟩ := mem_baseBlockFamily.mp hB
    exact hG_ne i
  · intro B₁ hB₁ B₂ hB₂ hne
    obtain ⟨i, rfl⟩ := mem_baseBlockFamily.mp hB₁
    obtain ⟨j, rfl⟩ := mem_baseBlockFamily.mp hB₂
    exact hG_disj (fun hij ↦ hne (congrArg G hij))
  · intro x
    obtain ⟨i, hx⟩ := hG_cov x
    exact ⟨G i, mem_baseBlockFamily.mpr ⟨i, rfl⟩, hx⟩

end GeneralProperties

end GeneralPartition

/-! ### 2. The Explicit Construction on `[60] = {1, ..., 60}` -/

section ConcreteConstruction

/-- Ground set `[60] = {1, 2, ..., 60}`. -/
def groundSet : Finset ℕ := Finset.Icc 1 60

/-- Definitional unfolding of `groundSet`. -/
lemma groundSet_def : groundSet = Finset.Icc 1 60 := by rfl

/-- Membership characterization for `groundSet`. -/
@[simp]
lemma mem_groundSet {x : ℕ} : x ∈ groundSet ↔ 1 ≤ x ∧ x ≤ 60 := by
  simp [groundSet_def]

/-- `[60]` has cardinality `60`. -/
@[simp]
lemma card_groundSet : #groundSet = 60 := by
  rw [groundSet_def, Nat.card_Icc]

/-- The `i`-th base block (`0`-indexed `i : Fin 10`), corresponding to
`G_{i+1} = {6i + 1, ..., 6i + 6}`. -/
def baseBlock (i : Fin 10) : Finset ℕ :=
  Finset.Icc (6 * i.1 + 1) (6 * i.1 + 6)

/-- Definitional unfolding of `baseBlock`. -/
lemma baseBlock_def (i : Fin 10) :
    baseBlock i = Finset.Icc (6 * i.1 + 1) (6 * i.1 + 6) := by rfl

/-- Membership characterization for `baseBlock`. -/
@[simp]
lemma mem_baseBlock {i : Fin 10} {x : ℕ} :
    x ∈ baseBlock i ↔ 6 * i.1 + 1 ≤ x ∧ x ≤ 6 * i.1 + 6 := by
  simp [baseBlock_def]

/-- `1`-indexed paper formula `G_i = {6(i - 1) + 1, ..., 6i}` for `i ∈ {1, ..., 10}`. -/
def baseBlockOneBased (i : ℕ) : Finset ℕ :=
  Finset.Icc (6 * (i - 1) + 1) (6 * i)

/-- Definitional unfolding of `baseBlockOneBased`. -/
lemma baseBlockOneBased_def (i : ℕ) :
    baseBlockOneBased i = Finset.Icc (6 * (i - 1) + 1) (6 * i) := by rfl

/-- Agreement between `1`-indexed `baseBlockOneBased (i.1 + 1)` and `baseBlock i`. -/
@[simp]
lemma baseBlockOneBased_succ (i : Fin 10) :
    baseBlockOneBased (i.1 + 1) = baseBlock i := by
  rw [baseBlockOneBased_def, baseBlock_def]
  simp only [Nat.add_sub_cancel]
  ring_nf

/-- Splitting each base block `baseBlock i` into two triples: `u = 0` gives the first three
elements and `u = 1` gives the last three elements. -/
def baseHalf (i : Fin 10) (u : Fin 2) : Finset ℕ :=
  Finset.Icc (6 * i.1 + 3 * u.1 + 1) (6 * i.1 + 3 * u.1 + 3)

/-- Definitional unfolding of `baseHalf`. -/
lemma baseHalf_def (i : Fin 10) (u : Fin 2) :
    baseHalf i u = Finset.Icc (6 * i.1 + 3 * u.1 + 1) (6 * i.1 + 3 * u.1 + 3) := by rfl

/-- Membership characterization for `baseHalf`. -/
@[simp]
lemma mem_baseHalf {i : Fin 10} {u : Fin 2} {x : ℕ} :
    x ∈ baseHalf i u ↔ 6 * i.1 + 3 * u.1 + 1 ≤ x ∧ x ≤ 6 * i.1 + 3 * u.1 + 3 := by
  simp [baseHalf_def]

/-- Each half `baseHalf i u` has cardinality `3`. -/
lemma card_baseHalf (i : Fin 10) (u : Fin 2) : #(baseHalf i u) = 3 := by
  rw [baseHalf_def, Nat.card_Icc]
  omega

/-- Each half `baseHalf i u` is nonempty. -/
lemma nonempty_baseHalf (i : Fin 10) (u : Fin 2) : (baseHalf i u).Nonempty :=
  Finset.card_pos.mp (by rw [card_baseHalf]; omega)

/-- The two triples `baseHalf i 0` and `baseHalf i 1` are disjoint. -/
lemma disjoint_baseHalf (i : Fin 10) : Disjoint (baseHalf i 0) (baseHalf i 1) := by
  rw [Finset.disjoint_left]
  intro x hx0 hx1
  rw [mem_baseHalf] at hx0 hx1
  simp only [Fin.val_zero, mul_zero, add_zero, Fin.val_one, mul_one] at hx0 hx1
  omega

/-- The two halves `baseHalf i 0` and `baseHalf i 1` partition `baseBlock i`. -/
lemma baseHalf_union_eq (i : Fin 10) : baseHalf i 0 ∪ baseHalf i 1 = baseBlock i := by
  ext x
  simp only [mem_union, mem_baseHalf, mem_baseBlock, Fin.val_zero, mul_zero, add_zero,
    Fin.val_one, mul_one]
  omega

/-- Distinct base blocks `baseBlock i` and `baseBlock j` are pairwise disjoint. -/
lemma pairwise_disjoint_baseBlock :
    Pairwise (fun i j : Fin 10 ↦ Disjoint (baseBlock i) (baseBlock j)) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro x hxi hxj
  rw [mem_baseBlock] at hxi hxj
  have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
  omega

/-- Every base block `baseBlock i` has cardinality `6`. -/
lemma card_baseBlock (i : Fin 10) : #(baseBlock i) = 6 :=
  card_base_eq_of_split (m := 5) (r := 3) baseHalf_union_eq disjoint_baseHalf card_baseHalf i

/-- Every base block `baseBlock i` is a subset of `groundSet`. -/
lemma baseBlock_subset_groundSet (i : Fin 10) : baseBlock i ⊆ groundSet := by
  intro x hx
  rw [mem_baseBlock] at hx
  rw [mem_groundSet]
  omega

/-- The ten base blocks `baseBlock i` partition `[60] = groundSet`. -/
lemma biUnion_baseBlock_eq_groundSet :
    (Finset.univ : Finset (Fin 10)).biUnion baseBlock = groundSet := by
  apply Finset.Subset.antisymm
  · rw [Finset.biUnion_subset_iff_forall_subset]
    intro i _
    exact baseBlock_subset_groundSet i
  · intro x hx
    rw [mem_groundSet] at hx
    rw [Finset.mem_biUnion]
    refine ⟨⟨(x - 1) / 6, by omega⟩, Finset.mem_univ _, ?_⟩
    rw [mem_baseBlock]
    simp only
    omega

/-- The `(p, u, v)` recombined block on `[60]` (`p : Fin 5`, `u, v : Fin 2`). -/
def recombinedExplicitBlock (p : Fin 5) (u v : Fin 2) : Finset ℕ :=
  recombinedBlock (m := 5) baseHalf p u v

/-- Definitional unfolding of `recombinedExplicitBlock`. -/
lemma recombinedExplicitBlock_def (p : Fin 5) (u v : Fin 2) :
    recombinedExplicitBlock p u v = recombinedBlock (m := 5) baseHalf p u v := by rfl

/-- The explicit `30`-block family `ℬ` from Section 2 of the paper. -/
def explicitBlocks : Finset (Finset ℕ) :=
  partitionedBlocks (m := 5) baseBlock baseHalf

/-- Definitional unfolding of `explicitBlocks`. -/
lemma explicitBlocks_def :
    explicitBlocks = partitionedBlocks (m := 5) baseBlock baseHalf := by rfl

/-- Membership characterization for `explicitBlocks`. -/
@[simp]
lemma mem_explicitBlocks {B : Finset ℕ} :
    B ∈ explicitBlocks ↔
      (∃ i : Fin 10, baseBlock i = B) ∨
      (∃ (p : Fin 5) (u v : Fin 2), recombinedExplicitBlock p u v = B) := by
  simp [explicitBlocks_def, recombinedExplicitBlock_def]

/-- Every block in `explicitBlocks` has cardinality `6`. -/
theorem mem_explicitBlocks_card {B : Finset ℕ} (hB : B ∈ explicitBlocks) : #B = 6 :=
  mem_partitionedBlocks_card pairwise_disjoint_baseBlock baseHalf_union_eq disjoint_baseHalf
    card_baseHalf (explicitBlocks_def ▸ hB)

/-- Every block in `explicitBlocks` is a subset of `[60] = groundSet`. -/
theorem mem_explicitBlocks_subset_groundSet {B : Finset ℕ} (hB : B ∈ explicitBlocks) :
    B ⊆ groundSet := by
  have hsub := partitionedBlocks_subset_biUnion baseHalf_union_eq (explicitBlocks_def ▸ hB)
  rwa [biUnion_baseBlock_eq_groundSet] at hsub

/-- `explicitBlocks` has cardinality `30`. -/
theorem card_explicitBlocks : #explicitBlocks = 30 := by
  simpa [explicitBlocks_def] using
    card_partitionedBlocks pairwise_disjoint_baseBlock baseHalf_union_eq disjoint_baseHalf
      nonempty_baseHalf

end ConcreteConstruction

/-! ### 3. Explicit List of the 30 Blocks (Section 4) -/

section SectionFourExplicitList

/-- The 10 explicit base blocks listed in Section 4 of the paper. -/
def sectionFourBaseList : Finset (Finset ℕ) :=
  { ({1, 2, 3, 4, 5, 6} : Finset ℕ),
    {7, 8, 9, 10, 11, 12},
    {13, 14, 15, 16, 17, 18},
    {19, 20, 21, 22, 23, 24},
    {25, 26, 27, 28, 29, 30},
    {31, 32, 33, 34, 35, 36},
    {37, 38, 39, 40, 41, 42},
    {43, 44, 45, 46, 47, 48},
    {49, 50, 51, 52, 53, 54},
    {55, 56, 57, 58, 59, 60} }

/-- The 20 explicit recombined blocks listed in Section 4 of the paper. -/
def sectionFourRecombinedList : Finset (Finset ℕ) :=
  { ({1, 2, 3, 7, 8, 9} : Finset ℕ),
    {1, 2, 3, 10, 11, 12},
    {4, 5, 6, 7, 8, 9},
    {4, 5, 6, 10, 11, 12},
    {13, 14, 15, 19, 20, 21},
    {13, 14, 15, 22, 23, 24},
    {16, 17, 18, 19, 20, 21},
    {16, 17, 18, 22, 23, 24},
    {25, 26, 27, 31, 32, 33},
    {25, 26, 27, 34, 35, 36},
    {28, 29, 30, 31, 32, 33},
    {28, 29, 30, 34, 35, 36},
    {37, 38, 39, 43, 44, 45},
    {37, 38, 39, 46, 47, 48},
    {40, 41, 42, 43, 44, 45},
    {40, 41, 42, 46, 47, 48},
    {49, 50, 51, 55, 56, 57},
    {49, 50, 51, 58, 59, 60},
    {52, 53, 54, 55, 56, 57},
    {52, 53, 54, 58, 59, 60} }

/-- The complete family of 30 explicit blocks listed in Section 4. -/
def sectionFourBlocks : Finset (Finset ℕ) :=
  sectionFourBaseList ∪ sectionFourRecombinedList

/-- Definitional unfolding of `sectionFourBaseList`. -/
lemma sectionFourBaseList_def :
    sectionFourBaseList =
      { ({1, 2, 3, 4, 5, 6} : Finset ℕ), {7, 8, 9, 10, 11, 12}, {13, 14, 15, 16, 17, 18},
        {19, 20, 21, 22, 23, 24}, {25, 26, 27, 28, 29, 30}, {31, 32, 33, 34, 35, 36},
        {37, 38, 39, 40, 41, 42}, {43, 44, 45, 46, 47, 48}, {49, 50, 51, 52, 53, 54},
        {55, 56, 57, 58, 59, 60} } := by rfl

/-- Definitional unfolding of `sectionFourRecombinedList`. -/
lemma sectionFourRecombinedList_def :
    sectionFourRecombinedList =
      { ({1, 2, 3, 7, 8, 9} : Finset ℕ), {1, 2, 3, 10, 11, 12}, {4, 5, 6, 7, 8, 9},
        {4, 5, 6, 10, 11, 12}, {13, 14, 15, 19, 20, 21}, {13, 14, 15, 22, 23, 24},
        {16, 17, 18, 19, 20, 21}, {16, 17, 18, 22, 23, 24}, {25, 26, 27, 31, 32, 33},
        {25, 26, 27, 34, 35, 36}, {28, 29, 30, 31, 32, 33}, {28, 29, 30, 34, 35, 36},
        {37, 38, 39, 43, 44, 45}, {37, 38, 39, 46, 47, 48}, {40, 41, 42, 43, 44, 45},
        {40, 41, 42, 46, 47, 48}, {49, 50, 51, 55, 56, 57}, {49, 50, 51, 58, 59, 60},
        {52, 53, 54, 55, 56, 57}, {52, 53, 54, 58, 59, 60} } := by rfl

/-- Definitional unfolding of `sectionFourBlocks`. -/
lemma sectionFourBlocks_def :
    sectionFourBlocks = sectionFourBaseList ∪ sectionFourRecombinedList := by rfl

/-- The 10 base blocks constructed by `baseBlock` coincide with `sectionFourBaseList`. -/
theorem baseBlockFamily_baseBlock_eq_sectionFourBaseList :
    baseBlockFamily (m := 5) baseBlock = sectionFourBaseList := by
  ext B
  rw [mem_baseBlockFamily, sectionFourBaseList_def]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> decide
  · intro hB
    simp only [mem_insert, mem_singleton] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨5, by decide⟩
    · exact ⟨6, by decide⟩
    · exact ⟨7, by decide⟩
    · exact ⟨8, by decide⟩
    · exact ⟨9, by decide⟩

/-- The 20 recombined blocks constructed from `baseHalf` coincide with
`sectionFourRecombinedList`. -/
theorem recombinedBlockFamily_baseHalf_eq_sectionFourRecombinedList :
    recombinedBlockFamily (m := 5) baseHalf = sectionFourRecombinedList := by
  ext B
  rw [mem_recombinedBlockFamily, sectionFourRecombinedList_def]
  constructor
  · rintro ⟨p, u, v, rfl⟩
    fin_cases p <;> fin_cases u <;> fin_cases v <;> decide
  · intro hB
    simp only [mem_insert, mem_singleton] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, 0, 0, by decide⟩
    · exact ⟨0, 0, 1, by decide⟩
    · exact ⟨0, 1, 0, by decide⟩
    · exact ⟨0, 1, 1, by decide⟩
    · exact ⟨1, 0, 0, by decide⟩
    · exact ⟨1, 0, 1, by decide⟩
    · exact ⟨1, 1, 0, by decide⟩
    · exact ⟨1, 1, 1, by decide⟩
    · exact ⟨2, 0, 0, by decide⟩
    · exact ⟨2, 0, 1, by decide⟩
    · exact ⟨2, 1, 0, by decide⟩
    · exact ⟨2, 1, 1, by decide⟩
    · exact ⟨3, 0, 0, by decide⟩
    · exact ⟨3, 0, 1, by decide⟩
    · exact ⟨3, 1, 0, by decide⟩
    · exact ⟨3, 1, 1, by decide⟩
    · exact ⟨4, 0, 0, by decide⟩
    · exact ⟨4, 0, 1, by decide⟩
    · exact ⟨4, 1, 0, by decide⟩
    · exact ⟨4, 1, 1, by decide⟩

/-- The constructed block family `explicitBlocks` equals `sectionFourBlocks`. -/
theorem explicitBlocks_eq_sectionFourBlocks :
    explicitBlocks = sectionFourBlocks := by
  rw [explicitBlocks_def, partitionedBlocks_def, sectionFourBlocks_def,
    baseBlockFamily_baseBlock_eq_sectionFourBaseList,
    recombinedBlockFamily_baseHalf_eq_sectionFourRecombinedList]

/-- The explicit Section 4 list has cardinality `30`. -/
theorem card_sectionFourBlocks : #sectionFourBlocks = 30 := by
  rw [← explicitBlocks_eq_sectionFourBlocks, card_explicitBlocks]

end SectionFourExplicitList

end Papers.arxiv_2601_04295
