module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Karthik, Peter J. Cameron, Krishnan
   Paramasivam, "On modular balanced partition designs", arXiv:2607.18087,
   https://arxiv.org/abs/2607.18087. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.SubgroupMagicRectangle
public import PaperLib.Combinatorics.BlockDesign.TDesign
public import PaperLib.Combinatorics.BlockDesign.Transversal
public import PaperLib.Combinatorics.SetFamily.SteinerCoverFree
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Modular Balanced Partition Designs: Core Definitions, Bridges, and Examples

This module establishes the foundational definitions and API for modular balanced partition
designs (MBPDs) over finite subsets of `ℤ` and over finite cyclic rings `ZMod ν`, following
Sections 2 and 3 of S. Karthik, P. J. Cameron, and K. Paramasivam, *On modular balanced
partition designs* (`arXiv:2607.18087`).

## Main declarations

- `Papers.arxiv_2607_18087.combenelson_involution_sum`,
  `Papers.arxiv_2607_18087.orbit_stabilizer_equiv`,
  `Papers.arxiv_2607_18087.burnside_orbit_count`: Section 2 preliminaries correspondence on
  canonical `Mathlib` / `PaperLib` carriers.
- `Papers.arxiv_2607_18087.IsIntMBPD`, `Papers.arxiv_2607_18087.IsZModMBPD`,
  `Papers.arxiv_2607_18087.ZModMBPD`: definitions and bundled carrier for `(ν, κ, λ)`-MBPDs
  over finite integer sets `X : Finset ℤ` and over `ZMod ν`.
- `Papers.arxiv_2607_18087.IsIntMBPD.of_grid`, `Papers.arxiv_2607_18087.IsZModMBPD.of_grid`:
  grid-construction criteria turning a bijective `κ × λ` array with prescribed row and column
  sums into a `(ν, κ, λ)`-MBPD.
- `Papers.arxiv_2607_18087.IsZModMBPD.toIntMBPD`: canonical lift from a `(ν, κ, λ)`-MBPD over
  `ZMod ν` to a `(ν, κ, λ)`-MBPD over `Finset.Ico 0 (ν : ℤ)`.
- `Papers.arxiv_2607_18087.intRowTotalSum`, `Papers.arxiv_2607_18087.intColTotalSum`,
  `Papers.arxiv_2607_18087.intRowModSums`, `Papers.arxiv_2607_18087.intColModSums`,
  `Papers.arxiv_2607_18087.zmodRowTotalSum`, `Papers.arxiv_2607_18087.zmodColTotalSum`,
  `Papers.arxiv_2607_18087.zmodRowSums`, `Papers.arxiv_2607_18087.zmodColSums`: total block
  sums and block-sum sets.
- `Papers.arxiv_2607_18087.example32_isIntMBPD`,
  `Papers.arxiv_2607_18087.example33_isZModMBPD`,
  `Papers.arxiv_2607_18087.figure1_isZModMBPD`: verified concrete `(15, 3, 5)`, `(16, 4, 4)`,
  and `(36, 6, 6)` modular balanced partition designs.

## Source correspondence

- `main.tex` (`arXiv:2607.18087`):
  - Section 2 (`\label{lemma1.4}`, Definitions 2.4–2.5):
    instantiated via `Additive.sum_univ_eq_of_involutionSet_singleton`,
    `Additive.sum_univ_eq_zero_of_not_singleton_involutionSet`,
    `MulAction.orbitEquivQuotientStabilizer`,
    `MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group`,
    `Additive.IsSubgroupMagicRectangle`, `Finset.IsTDesign`, `Finset.IsSteinerSystem`,
    `Finset.IsBIBD`, and `BlockDesign.IsTransversalDesign`.
  - Section 3, Definition 3.1: `IsIntMBPD`, `IsZModMBPD`, `ZModMBPD`.
  - Section 3, Example 3.2: `example32Ground`, `example32RowBlocks`, `example32ColBlocks`,
    `example32_isIntMBPD`.
  - Section 3, Example 3.3: `example33RowBlocks`, `example33ColBlocks`, `example33_isZModMBPD`.
  - Section 3, Figure 1: `figure1Grid`, `figure1_isZModMBPD`.
  - Section 3, Notes 3.4–3.5: `IsIntMBPD.card_blocks_add`,
    `IsIntMBPD.count_mem_blocks_add`, `IsIntMBPD.disjoint_rowBlocks_colBlocks`,
    `IsIntMBPD.card_union_blocks`, `IsIntMBPD.card_filter_union_mem`,
    `erratum_note34_one_one_counterexample`, `IsZModMBPD.isSteinerSystem_rowBlocks`,
    `IsZModMBPD.isSteinerSystem_colBlocks`, `IsZModMBPD.isTDesign_union_of_eq`,
    `erratum_note35_steiner_counterexample`.

## Formalization Notes

- Note 3.4 (L293–295): for `(ν, κ, λ) = (1, 1, 1)` (`{0}` with `𝒜 = ℬ = {{0}}`), `𝒜 = ℬ`, so
  `#(𝒜 ∪ ℬ) = 1 ≠ 2` (`erratum_note34_one_one_counterexample`); counting `𝒜` and `ℬ` with
  multiplicity (`#𝒜 + #ℬ = κ + λ` and point occurrence sum `2`) holds unconditionally, and
  set-union equality holds whenever `(κ, λ) ≠ (1, 1)`.
- Note 3.5 (L296–298): when `κ = λ ≥ 2`, the individual partitions `𝒜` and `ℬ` are Steiner
  systems `S(1, κ, ν)` (`IsZModMBPD.isSteinerSystem_rowBlocks`,
  `IsZModMBPD.isSteinerSystem_colBlocks`), while `𝒜 ∪ ℬ` is a `1-(ν, κ, 2)` design
  (`IsZModMBPD.isTDesign_union_of_eq`) and is not contained in any `S(1, κ, ν)`
  (`erratum_note35_steiner_counterexample`).
-/

public section

open Finset

namespace Papers.arxiv_2607_18087

/-! ### Section 2 Preliminaries Correspondence -/

/-- Combe–Nelson involution sum lemma (Section 2, Lemma 2.1): the sum of all elements of a
finite additive commutative group equals its unique involution if there is exactly one, and `0`
otherwise. -/
theorem combenelson_involution_sum {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] :
    (∑ g : Γ, g) =
      if h : ∃ g₀ : Γ, Additive.involutionSet Γ = {g₀} then Classical.choose h else 0 := by
  split_ifs with h
  · exact Additive.sum_univ_eq_of_involutionSet_singleton (Classical.choose_spec h)
  · exact Additive.sum_univ_eq_zero_of_not_singleton_involutionSet h

/-- Orbit-Stabilizer bijection (Section 2, Theorem 2.2) on canonical `MulAction` carriers. -/
noncomputable def orbit_stabilizer_equiv {G X : Type*} [Group G] [MulAction G X] (x : X) :
    MulAction.orbit G x ≃ G ⧸ MulAction.stabilizer G x :=
  MulAction.orbitEquivQuotientStabilizer G x

/-- Burnside's orbit-counting lemma (Section 2, Lemma 2.3) on canonical finite `MulAction`
carriers. -/
theorem burnside_orbit_count {G X : Type*} [Group G] [MulAction G X] [Fintype G] [Finite X]
    [∀ g : G, Fintype (MulAction.fixedBy X g)]
    [Fintype (Quotient (MulAction.orbitRel G X))] :
    (∑ g : G, Fintype.card (MulAction.fixedBy X g)) =
      Fintype.card (Quotient (MulAction.orbitRel G X)) * Fintype.card G := by
  let _ : Fintype X := Fintype.ofFinite X
  exact MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X

/-! ### Section 3: Modular Balanced Partition Designs over `ℤ` and `ZMod ν` -/

/-- A triple `(X, 𝒜, ℬ)` with `X : Finset ℤ` and `𝒜, ℬ : Finset (Finset ℤ)` is an integer
`(ν, κ, λ)`-*modular balanced partition design* (`IsIntMBPD`) if `0 < κ`, `0 < λ`, `ν = κ * λ`,
`#X = ν`, `𝒜` partitions `X` into `κ` blocks of size `λ` whose sums modulo `ν` form
`{i * λ mod ν : 1 ≤ i ≤ κ}`, `ℬ` partitions `X` into `λ` blocks of size `κ` whose sums modulo
`ν` form `{j * κ mod ν : 1 ≤ j ≤ λ}`, and `#(A ∩ B) = 1` for every `A ∈ 𝒜` and `B ∈ ℬ`. -/
def IsIntMBPD (ν κ lam : ℕ) (X : Finset ℤ) (𝒜 ℬ : Finset (Finset ℤ)) : Prop :=
  0 < κ ∧ 0 < lam ∧ ν = κ * lam ∧
  #X = ν ∧
  #𝒜 = κ ∧ (∀ A ∈ 𝒜, A ⊆ X ∧ #A = lam) ∧ (𝒜 : Set (Finset ℤ)).PairwiseDisjoint id ∧
  𝒜.biUnion id = X ∧
  𝒜.image (fun A ↦ (∑ a ∈ A, a) % (ν : ℤ)) =
    (Finset.range κ).image (fun i ↦ (((i + 1) * lam : ℕ) : ℤ) % (ν : ℤ)) ∧
  #ℬ = lam ∧ (∀ B ∈ ℬ, B ⊆ X ∧ #B = κ) ∧ (ℬ : Set (Finset ℤ)).PairwiseDisjoint id ∧
  ℬ.biUnion id = X ∧
  ℬ.image (fun B ↦ (∑ b ∈ B, b) % (ν : ℤ)) =
    (Finset.range lam).image (fun j ↦ (((j + 1) * κ : ℕ) : ℤ) % (ν : ℤ)) ∧
  ∀ A ∈ 𝒜, ∀ B ∈ ℬ, #(A ∩ B) = 1

/-- Definitional unfolding of `IsIntMBPD`. -/
lemma isIntMBPD_def (ν κ lam : ℕ) (X : Finset ℤ) (𝒜 ℬ : Finset (Finset ℤ)) :
    IsIntMBPD ν κ lam X 𝒜 ℬ ↔
      0 < κ ∧ 0 < lam ∧ ν = κ * lam ∧
      #X = ν ∧
      #𝒜 = κ ∧ (∀ A ∈ 𝒜, A ⊆ X ∧ #A = lam) ∧ (𝒜 : Set (Finset ℤ)).PairwiseDisjoint id ∧
      𝒜.biUnion id = X ∧
      𝒜.image (fun A ↦ (∑ a ∈ A, a) % (ν : ℤ)) =
        (Finset.range κ).image (fun i ↦ (((i + 1) * lam : ℕ) : ℤ) % (ν : ℤ)) ∧
      #ℬ = lam ∧ (∀ B ∈ ℬ, B ⊆ X ∧ #B = κ) ∧ (ℬ : Set (Finset ℤ)).PairwiseDisjoint id ∧
      ℬ.biUnion id = X ∧
      ℬ.image (fun B ↦ (∑ b ∈ B, b) % (ν : ℤ)) =
        (Finset.range lam).image (fun j ↦ (((j + 1) * κ : ℕ) : ℤ) % (ν : ℤ)) ∧
      ∀ A ∈ 𝒜, ∀ B ∈ ℬ, #(A ∩ B) = 1 :=
  Iff.rfl

/-- A pair `(𝒜, ℬ)` of block families in `ZMod ν` is a modular `(ν, κ, λ)`-*modular balanced
partition design* (`IsZModMBPD`) if `0 < κ`, `0 < λ`, `ν = κ * λ`, `𝒜` partitions `ZMod ν`
into `κ` blocks of size `λ` with block sums `{i * λ : 1 ≤ i ≤ κ}`, `ℬ` partitions `ZMod ν`
into `λ` blocks of size `κ` with block sums `{j * κ : 1 ≤ j ≤ λ}`, and `#(A ∩ B) = 1` for all
`A ∈ 𝒜`, `B ∈ ℬ`. -/
def IsZModMBPD (ν κ lam : ℕ) (𝒜 ℬ : Finset (Finset (ZMod ν))) : Prop :=
  0 < κ ∧ 0 < lam ∧ ν = κ * lam ∧
  #𝒜 = κ ∧ (∀ A ∈ 𝒜, #A = lam) ∧ (𝒜 : Set (Finset (ZMod ν))).PairwiseDisjoint id ∧
  (∀ x : ZMod ν, ∃ A ∈ 𝒜, x ∈ A) ∧
  𝒜.image (fun A ↦ ∑ a ∈ A, a) =
    (Finset.range κ).image (fun i ↦ (((i + 1) * lam : ℕ) : ZMod ν)) ∧
  #ℬ = lam ∧ (∀ B ∈ ℬ, #B = κ) ∧ (ℬ : Set (Finset (ZMod ν))).PairwiseDisjoint id ∧
  (∀ x : ZMod ν, ∃ B ∈ ℬ, x ∈ B) ∧
  ℬ.image (fun B ↦ ∑ b ∈ B, b) =
    (Finset.range lam).image (fun j ↦ (((j + 1) * κ : ℕ) : ZMod ν)) ∧
  ∀ A ∈ 𝒜, ∀ B ∈ ℬ, #(A ∩ B) = 1

/-- Definitional unfolding of `IsZModMBPD`. -/
lemma isZModMBPD_def (ν κ lam : ℕ) (𝒜 ℬ : Finset (Finset (ZMod ν))) :
    IsZModMBPD ν κ lam 𝒜 ℬ ↔
      0 < κ ∧ 0 < lam ∧ ν = κ * lam ∧
      #𝒜 = κ ∧ (∀ A ∈ 𝒜, #A = lam) ∧ (𝒜 : Set (Finset (ZMod ν))).PairwiseDisjoint id ∧
      (∀ x : ZMod ν, ∃ A ∈ 𝒜, x ∈ A) ∧
      𝒜.image (fun A ↦ ∑ a ∈ A, a) =
        (Finset.range κ).image (fun i ↦ (((i + 1) * lam : ℕ) : ZMod ν)) ∧
      #ℬ = lam ∧ (∀ B ∈ ℬ, #B = κ) ∧ (ℬ : Set (Finset (ZMod ν))).PairwiseDisjoint id ∧
      (∀ x : ZMod ν, ∃ B ∈ ℬ, x ∈ B) ∧
      ℬ.image (fun B ↦ ∑ b ∈ B, b) =
        (Finset.range lam).image (fun j ↦ (((j + 1) * κ : ℕ) : ZMod ν)) ∧
      ∀ A ∈ 𝒜, ∀ B ∈ ℬ, #(A ∩ B) = 1 :=
  Iff.rfl

section IntProjections

variable {ν κ lam : ℕ} {X : Finset ℤ} {𝒜 ℬ : Finset (Finset ℤ)}

lemma IsIntMBPD.pos_kappa (h : IsIntMBPD ν κ lam X 𝒜 ℬ) : 0 < κ := h.1
lemma IsIntMBPD.pos_lambda (h : IsIntMBPD ν κ lam X 𝒜 ℬ) : 0 < lam := h.2.1
lemma IsIntMBPD.nu_eq (h : IsIntMBPD ν κ lam X 𝒜 ℬ) : ν = κ * lam := h.2.2.1
lemma IsIntMBPD.pos_nu (h : IsIntMBPD ν κ lam X 𝒜 ℬ) : 0 < ν := by
  rw [h.nu_eq]; exact Nat.mul_pos h.pos_kappa h.pos_lambda
lemma IsIntMBPD.card_ground (h : IsIntMBPD ν κ lam X 𝒜 ℬ) : #X = ν := h.2.2.2.1
lemma IsIntMBPD.card_rowBlocks (h : IsIntMBPD ν κ lam X 𝒜 ℬ) : #𝒜 = κ := h.2.2.2.2.1
lemma IsIntMBPD.subset_ground_of_mem_rowBlocks (h : IsIntMBPD ν κ lam X 𝒜 ℬ) {A : Finset ℤ}
    (hA : A ∈ 𝒜) : A ⊆ X := (h.2.2.2.2.2.1 A hA).1
lemma IsIntMBPD.card_block_of_mem_rowBlocks (h : IsIntMBPD ν κ lam X 𝒜 ℬ) {A : Finset ℤ}
    (hA : A ∈ 𝒜) : #A = lam := (h.2.2.2.2.2.1 A hA).2
lemma IsIntMBPD.pairwiseDisjoint_rowBlocks (h : IsIntMBPD ν κ lam X 𝒜 ℬ) :
    (𝒜 : Set (Finset ℤ)).PairwiseDisjoint id := h.2.2.2.2.2.2.1
lemma IsIntMBPD.biUnion_rowBlocks (h : IsIntMBPD ν κ lam X 𝒜 ℬ) :
    𝒜.biUnion id = X := h.2.2.2.2.2.2.2.1
lemma IsIntMBPD.image_sum_rowBlocks (h : IsIntMBPD ν κ lam X 𝒜 ℬ) :
    𝒜.image (fun A ↦ (∑ a ∈ A, a) % (ν : ℤ)) =
      (Finset.range κ).image (fun i ↦ (((i + 1) * lam : ℕ) : ℤ) % (ν : ℤ)) :=
  h.2.2.2.2.2.2.2.2.1
lemma IsIntMBPD.card_colBlocks (h : IsIntMBPD ν κ lam X 𝒜 ℬ) : #ℬ = lam :=
  h.2.2.2.2.2.2.2.2.2.1
lemma IsIntMBPD.subset_ground_of_mem_colBlocks (h : IsIntMBPD ν κ lam X 𝒜 ℬ) {B : Finset ℤ}
    (hB : B ∈ ℬ) : B ⊆ X := (h.2.2.2.2.2.2.2.2.2.2.1 B hB).1
lemma IsIntMBPD.card_block_of_mem_colBlocks (h : IsIntMBPD ν κ lam X 𝒜 ℬ) {B : Finset ℤ}
    (hB : B ∈ ℬ) : #B = κ := (h.2.2.2.2.2.2.2.2.2.2.1 B hB).2
lemma IsIntMBPD.pairwiseDisjoint_colBlocks (h : IsIntMBPD ν κ lam X 𝒜 ℬ) :
    (ℬ : Set (Finset ℤ)).PairwiseDisjoint id := h.2.2.2.2.2.2.2.2.2.2.2.1
lemma IsIntMBPD.biUnion_colBlocks (h : IsIntMBPD ν κ lam X 𝒜 ℬ) :
    ℬ.biUnion id = X := h.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma IsIntMBPD.image_sum_colBlocks (h : IsIntMBPD ν κ lam X 𝒜 ℬ) :
    ℬ.image (fun B ↦ (∑ b ∈ B, b) % (ν : ℤ)) =
      (Finset.range lam).image (fun j ↦ (((j + 1) * κ : ℕ) : ℤ) % (ν : ℤ)) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma IsIntMBPD.card_inter_eq_one (h : IsIntMBPD ν κ lam X 𝒜 ℬ) {A B : Finset ℤ}
    (hA : A ∈ 𝒜) (hB : B ∈ ℬ) : #(A ∩ B) = 1 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2 A hA B hB

/-- Every element of `X` belongs to a unique block of `𝒜`. -/
lemma IsIntMBPD.existsUnique_mem_rowBlocks (h : IsIntMBPD ν κ lam X 𝒜 ℬ) {x : ℤ} (hx : x ∈ X) :
    ∃! A, A ∈ 𝒜 ∧ x ∈ A := by
  have hx' : x ∈ 𝒜.biUnion id := h.biUnion_rowBlocks ▸ hx
  obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hx'
  refine ⟨A, ⟨hA, hxA⟩, fun A' ⟨hA', hxA'⟩ ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (h.pairwiseDisjoint_rowBlocks hA' hA hne) hxA' hxA

/-- Every element of `X` belongs to a unique block of `ℬ`. -/
lemma IsIntMBPD.existsUnique_mem_colBlocks (h : IsIntMBPD ν κ lam X 𝒜 ℬ) {x : ℤ} (hx : x ∈ X) :
    ∃! B, B ∈ ℬ ∧ x ∈ B := by
  have hx' : x ∈ ℬ.biUnion id := h.biUnion_colBlocks ▸ hx
  obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hx'
  refine ⟨B, ⟨hB, hxB⟩, fun B' ⟨hB', hxB'⟩ ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (h.pairwiseDisjoint_colBlocks hB' hB hne) hxB' hxB

end IntProjections

section ZModProjections

variable {ν κ lam : ℕ} {𝒜 ℬ : Finset (Finset (ZMod ν))}

lemma IsZModMBPD.pos_kappa (h : IsZModMBPD ν κ lam 𝒜 ℬ) : 0 < κ := h.1
lemma IsZModMBPD.pos_lambda (h : IsZModMBPD ν κ lam 𝒜 ℬ) : 0 < lam := h.2.1
lemma IsZModMBPD.nu_eq (h : IsZModMBPD ν κ lam 𝒜 ℬ) : ν = κ * lam := h.2.2.1
lemma IsZModMBPD.pos_nu (h : IsZModMBPD ν κ lam 𝒜 ℬ) : 0 < ν := by
  rw [h.nu_eq]; exact Nat.mul_pos h.pos_kappa h.pos_lambda
lemma IsZModMBPD.neZero_nu (h : IsZModMBPD ν κ lam 𝒜 ℬ) : NeZero ν := ⟨Nat.ne_of_gt h.pos_nu⟩
lemma IsZModMBPD.card_rowBlocks (h : IsZModMBPD ν κ lam 𝒜 ℬ) : #𝒜 = κ := h.2.2.2.1
lemma IsZModMBPD.card_block_of_mem_rowBlocks (h : IsZModMBPD ν κ lam 𝒜 ℬ) {A : Finset (ZMod ν)}
    (hA : A ∈ 𝒜) : #A = lam := h.2.2.2.2.1 A hA
lemma IsZModMBPD.pairwiseDisjoint_rowBlocks (h : IsZModMBPD ν κ lam 𝒜 ℬ) :
    (𝒜 : Set (Finset (ZMod ν))).PairwiseDisjoint id := h.2.2.2.2.2.1
lemma IsZModMBPD.exists_mem_rowBlocks (h : IsZModMBPD ν κ lam 𝒜 ℬ) (x : ZMod ν) :
    ∃ A ∈ 𝒜, x ∈ A := h.2.2.2.2.2.2.1 x
lemma IsZModMBPD.image_sum_rowBlocks (h : IsZModMBPD ν κ lam 𝒜 ℬ) :
    𝒜.image (fun A ↦ ∑ a ∈ A, a) =
      (Finset.range κ).image (fun i ↦ (((i + 1) * lam : ℕ) : ZMod ν)) :=
  h.2.2.2.2.2.2.2.1
lemma IsZModMBPD.card_colBlocks (h : IsZModMBPD ν κ lam 𝒜 ℬ) : #ℬ = lam :=
  h.2.2.2.2.2.2.2.2.1
lemma IsZModMBPD.card_block_of_mem_colBlocks (h : IsZModMBPD ν κ lam 𝒜 ℬ) {B : Finset (ZMod ν)}
    (hB : B ∈ ℬ) : #B = κ := h.2.2.2.2.2.2.2.2.2.1 B hB
lemma IsZModMBPD.pairwiseDisjoint_colBlocks (h : IsZModMBPD ν κ lam 𝒜 ℬ) :
    (ℬ : Set (Finset (ZMod ν))).PairwiseDisjoint id := h.2.2.2.2.2.2.2.2.2.2.1
lemma IsZModMBPD.exists_mem_colBlocks (h : IsZModMBPD ν κ lam 𝒜 ℬ) (x : ZMod ν) :
    ∃ B ∈ ℬ, x ∈ B := h.2.2.2.2.2.2.2.2.2.2.2.1 x
lemma IsZModMBPD.image_sum_colBlocks (h : IsZModMBPD ν κ lam 𝒜 ℬ) :
    ℬ.image (fun B ↦ ∑ b ∈ B, b) =
      (Finset.range lam).image (fun j ↦ (((j + 1) * κ : ℕ) : ZMod ν)) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma IsZModMBPD.card_inter_eq_one (h : IsZModMBPD ν κ lam 𝒜 ℬ) {A B : Finset (ZMod ν)}
    (hA : A ∈ 𝒜) (hB : B ∈ ℬ) : #(A ∩ B) = 1 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2 A hA B hB

/-- `𝒜` forms a parallel class on `ZMod ν`. -/
lemma IsZModMBPD.isParallelClass_rowBlocks (h : IsZModMBPD ν κ lam 𝒜 ℬ) :
    BlockDesign.IsParallelClass 𝒜 :=
  ⟨fun _ hA ↦ card_pos.mp (h.card_block_of_mem_rowBlocks hA ▸ h.pos_lambda),
    h.pairwiseDisjoint_rowBlocks, h.exists_mem_rowBlocks⟩

/-- `ℬ` forms a parallel class on `ZMod ν`. -/
lemma IsZModMBPD.isParallelClass_colBlocks (h : IsZModMBPD ν κ lam 𝒜 ℬ) :
    BlockDesign.IsParallelClass ℬ :=
  ⟨fun _ hB ↦ card_pos.mp (h.card_block_of_mem_colBlocks hB ▸ h.pos_kappa),
    h.pairwiseDisjoint_colBlocks, h.exists_mem_colBlocks⟩

/-- When `[Fintype (ZMod ν)]`, `𝒜.biUnion id = Finset.univ`. -/
lemma IsZModMBPD.biUnion_rowBlocks [Fintype (ZMod ν)] (h : IsZModMBPD ν κ lam 𝒜 ℬ) :
    𝒜.biUnion id = Finset.univ := by
  ext x
  simp only [mem_biUnion, id_eq, mem_univ, iff_true]
  exact h.exists_mem_rowBlocks x

/-- When `[Fintype (ZMod ν)]`, `ℬ.biUnion id = Finset.univ`. -/
lemma IsZModMBPD.biUnion_colBlocks [Fintype (ZMod ν)] (h : IsZModMBPD ν κ lam 𝒜 ℬ) :
    ℬ.biUnion id = Finset.univ := by
  ext x
  simp only [mem_biUnion, id_eq, mem_univ, iff_true]
  exact h.exists_mem_colBlocks x

/-- Every element of `ZMod ν` belongs to a unique block of `𝒜`. -/
lemma IsZModMBPD.existsUnique_mem_rowBlocks (h : IsZModMBPD ν κ lam 𝒜 ℬ) (x : ZMod ν) :
    ∃! A, A ∈ 𝒜 ∧ x ∈ A := by
  obtain ⟨A, hA, hxA⟩ := h.exists_mem_rowBlocks x
  refine ⟨A, ⟨hA, hxA⟩, fun A' ⟨hA', hxA'⟩ ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (h.pairwiseDisjoint_rowBlocks hA' hA hne) hxA' hxA

/-- Every element of `ZMod ν` belongs to a unique block of `ℬ`. -/
lemma IsZModMBPD.existsUnique_mem_colBlocks (h : IsZModMBPD ν κ lam 𝒜 ℬ) (x : ZMod ν) :
    ∃! B, B ∈ ℬ ∧ x ∈ B := by
  obtain ⟨B, hB, hxB⟩ := h.exists_mem_colBlocks x
  refine ⟨B, ⟨hB, hxB⟩, fun B' ⟨hB', hxB'⟩ ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (h.pairwiseDisjoint_colBlocks hB' hB hne) hxB' hxB

end ZModProjections

/-! ### Grid Construction Criteria -/

/-- Construct an `IsIntMBPD` from an injective `κ × λ` integer grid `f : Fin κ → Fin λ → ℤ`
whose row and column sums modulo `ν` cover the target residue sets. -/
theorem IsIntMBPD.of_grid {ν κ lam : ℕ} (hκ : 0 < κ) (hlam : 0 < lam) (hν : ν = κ * lam)
    (f : Fin κ → Fin lam → ℤ) (hinj : Function.Injective (Function.uncurry f))
    (hrow : (Finset.univ.image fun i : Fin κ ↦ (∑ j : Fin lam, f i j) % (ν : ℤ)) =
      (Finset.range κ).image fun i ↦ (((i + 1) * lam : ℕ) : ℤ) % (ν : ℤ))
    (hcol : (Finset.univ.image fun j : Fin lam ↦ (∑ i : Fin κ, f i j) % (ν : ℤ)) =
      (Finset.range lam).image fun j ↦ (((j + 1) * κ : ℕ) : ℤ) % (ν : ℤ)) :
    IsIntMBPD ν κ lam (Finset.univ.image (Function.uncurry f))
      (Finset.univ.image fun i : Fin κ ↦ Finset.univ.image fun j : Fin lam ↦ f i j)
      (Finset.univ.image fun j : Fin lam ↦ Finset.univ.image fun i : Fin κ ↦ f i j) := by
  let rowBlk : Fin κ → Finset ℤ := fun i ↦ Finset.univ.image fun j : Fin lam ↦ f i j
  let colBlk : Fin lam → Finset ℤ := fun j ↦ Finset.univ.image fun i : Fin κ ↦ f i j
  have hcol_elt_inj : ∀ i : Fin κ, Function.Injective (fun j : Fin lam ↦ f i j) := by
    intro i j₁ j₂ hj
    exact (Prod.mk.inj (@hinj (i, j₁) (i, j₂) hj)).2
  have hrow_elt_inj : ∀ j : Fin lam, Function.Injective (fun i : Fin κ ↦ f i j) := by
    intro j i₁ i₂ hi
    exact (Prod.mk.inj (@hinj (i₁, j) (i₂, j) hi)).1
  have hrow_inj : Function.Injective rowBlk := by
    intro i₁ i₂ h
    have hm : f i₁ ⟨0, hlam⟩ ∈ rowBlk i₂ := h ▸ mem_image_of_mem _ (mem_univ _)
    obtain ⟨j, _, hj⟩ := mem_image.mp hm
    exact (Prod.mk.inj (@hinj (i₂, j) (i₁, ⟨0, hlam⟩) hj)).1.symm
  have hcol_inj : Function.Injective colBlk := by
    intro j₁ j₂ h
    have hm : f ⟨0, hκ⟩ j₁ ∈ colBlk j₂ := h ▸ mem_image_of_mem _ (mem_univ _)
    obtain ⟨i, _, hi⟩ := mem_image.mp hm
    exact (Prod.mk.inj (@hinj (i, j₂) (⟨0, hκ⟩, j₁) hi)).2.symm
  have hrow_card_blk : ∀ i : Fin κ, #(rowBlk i) = lam := fun i ↦ by
    dsimp only [rowBlk]
    rw [card_image_of_injective _ (hcol_elt_inj i), card_univ, Fintype.card_fin]
  have hcol_card_blk : ∀ j : Fin lam, #(colBlk j) = κ := fun j ↦ by
    dsimp only [colBlk]
    rw [card_image_of_injective _ (hrow_elt_inj j), card_univ, Fintype.card_fin]
  have hrow_sum : ∀ i : Fin κ, ∑ a ∈ rowBlk i, a = ∑ j : Fin lam, f i j := fun i ↦
    sum_image (fun j₁ _ j₂ _ hj ↦ hcol_elt_inj i hj)
  have hcol_sum : ∀ j : Fin lam, ∑ b ∈ colBlk j, b = ∑ i : Fin κ, f i j := fun j ↦
    sum_image (fun i₁ _ i₂ _ hi ↦ hrow_elt_inj j hi)
  refine ⟨hκ, hlam, hν, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, hν]
  · rw [card_image_of_injective _ hrow_inj, card_univ, Fintype.card_fin]
  · intro A hA
    obtain ⟨i, _, rfl⟩ := mem_image.mp hA
    refine ⟨?_, hrow_card_blk i⟩
    intro x hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨(i, j), mem_univ _, rfl⟩
  · intro A₁ hA₁ A₂ hA₂ hne
    obtain ⟨i₁, _, rfl⟩ := mem_image.mp hA₁
    obtain ⟨i₂, _, rfl⟩ := mem_image.mp hA₂
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    obtain ⟨j₁, _, rfl⟩ := mem_image.mp hx₁
    obtain ⟨j₂, _, hj₂⟩ := mem_image.mp hx₂
    exact hne (congrArg rowBlk (Prod.mk.inj (@hinj (i₂, j₂) (i₁, j₁) hj₂)).1.symm)
  · ext x
    simp only [mem_biUnion, mem_image, mem_univ, true_and, id_eq, Prod.exists,
      Function.uncurry_apply_pair]
    constructor
    · rintro ⟨A, ⟨i, rfl⟩, hx⟩
      obtain ⟨j, _, rfl⟩ := mem_image.mp hx
      exact ⟨i, j, rfl⟩
    · rintro ⟨i, j, rfl⟩
      exact ⟨rowBlk i, ⟨i, rfl⟩, mem_image_of_mem _ (mem_univ j)⟩
  · rw [image_image]
    simpa only [Function.comp_def, ← hrow_sum] using hrow
  · rw [card_image_of_injective _ hcol_inj, card_univ, Fintype.card_fin]
  · intro B hB
    obtain ⟨j, _, rfl⟩ := mem_image.mp hB
    refine ⟨?_, hcol_card_blk j⟩
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨(i, j), mem_univ _, rfl⟩
  · intro B₁ hB₁ B₂ hB₂ hne
    obtain ⟨j₁, _, rfl⟩ := mem_image.mp hB₁
    obtain ⟨j₂, _, rfl⟩ := mem_image.mp hB₂
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    obtain ⟨i₁, _, rfl⟩ := mem_image.mp hx₁
    obtain ⟨i₂, _, hi₂⟩ := mem_image.mp hx₂
    exact hne (congrArg colBlk (Prod.mk.inj (@hinj (i₂, j₂) (i₁, j₁) hi₂)).2.symm)
  · ext x
    simp only [mem_biUnion, mem_image, mem_univ, true_and, id_eq, Prod.exists,
      Function.uncurry_apply_pair]
    constructor
    · rintro ⟨B, ⟨j, rfl⟩, hx⟩
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact ⟨i, j, rfl⟩
    · rintro ⟨i, j, rfl⟩
      exact ⟨colBlk j, ⟨j, rfl⟩, mem_image_of_mem _ (mem_univ i)⟩
  · rw [image_image]
    simpa only [Function.comp_def, ← hcol_sum] using hcol
  · intro A hA B hB
    obtain ⟨i, _, rfl⟩ := mem_image.mp hA
    obtain ⟨j, _, rfl⟩ := mem_image.mp hB
    have hinter : rowBlk i ∩ colBlk j = {f i j} := by
      ext x
      simp only [mem_inter, mem_image, mem_univ, true_and, mem_singleton, rowBlk, colBlk]
      constructor
      · rintro ⟨⟨j', hj'⟩, ⟨i', hi'⟩⟩
        have hpair := @hinj (i, j') (i', j) (hj'.trans hi'.symm)
        rw [← hj', (Prod.mk.inj hpair).2]
      · rintro rfl; exact ⟨⟨j, rfl⟩, ⟨i, rfl⟩⟩
    rw [hinter, card_singleton]

/-- Construct an `IsZModMBPD` from an injective `κ × λ` grid `f : Fin κ → Fin λ → ZMod ν`
whose row and column sums cover the target residue sets. -/
theorem IsZModMBPD.of_grid {ν κ lam : ℕ} (hκ : 0 < κ) (hlam : 0 < lam) (hν : ν = κ * lam)
    (f : Fin κ → Fin lam → ZMod ν) (hinj : Function.Injective (Function.uncurry f))
    (hrow : (Finset.univ.image fun i : Fin κ ↦ ∑ j : Fin lam, f i j) =
      (Finset.range κ).image fun i ↦ (((i + 1) * lam : ℕ) : ZMod ν))
    (hcol : (Finset.univ.image fun j : Fin lam ↦ ∑ i : Fin κ, f i j) =
      (Finset.range lam).image fun j ↦ (((j + 1) * κ : ℕ) : ZMod ν)) :
    IsZModMBPD ν κ lam
      (Finset.univ.image fun i : Fin κ ↦ Finset.univ.image fun j : Fin lam ↦ f i j)
      (Finset.univ.image fun j : Fin lam ↦ Finset.univ.image fun i : Fin κ ↦ f i j) := by
  have : NeZero ν := ⟨by rw [hν]; exact Nat.ne_of_gt (Nat.mul_pos hκ hlam)⟩
  let rowBlk : Fin κ → Finset (ZMod ν) := fun i ↦ Finset.univ.image fun j : Fin lam ↦ f i j
  let colBlk : Fin lam → Finset (ZMod ν) := fun j ↦ Finset.univ.image fun i : Fin κ ↦ f i j
  have hcol_elt_inj : ∀ i : Fin κ, Function.Injective (fun j : Fin lam ↦ f i j) := by
    intro i j₁ j₂ hj
    exact (Prod.mk.inj (@hinj (i, j₁) (i, j₂) hj)).2
  have hrow_elt_inj : ∀ j : Fin lam, Function.Injective (fun i : Fin κ ↦ f i j) := by
    intro j i₁ i₂ hi
    exact (Prod.mk.inj (@hinj (i₁, j) (i₂, j) hi)).1
  have hbij : Function.Bijective (Function.uncurry f) := by
    refine (Fintype.bijective_iff_injective_and_card (Function.uncurry f)).mpr ⟨hinj, ?_⟩
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ZMod.card, hν]
  have hrow_inj : Function.Injective rowBlk := by
    intro i₁ i₂ h
    have hm : f i₁ ⟨0, hlam⟩ ∈ rowBlk i₂ := h ▸ mem_image_of_mem _ (mem_univ _)
    obtain ⟨j, _, hj⟩ := mem_image.mp hm
    exact (Prod.mk.inj (@hinj (i₂, j) (i₁, ⟨0, hlam⟩) hj)).1.symm
  have hcol_inj : Function.Injective colBlk := by
    intro j₁ j₂ h
    have hm : f ⟨0, hκ⟩ j₁ ∈ colBlk j₂ := h ▸ mem_image_of_mem _ (mem_univ _)
    obtain ⟨i, _, hi⟩ := mem_image.mp hm
    exact (Prod.mk.inj (@hinj (i, j₂) (⟨0, hκ⟩, j₁) hi)).2.symm
  have hrow_sum : ∀ i : Fin κ, ∑ a ∈ rowBlk i, a = ∑ j : Fin lam, f i j := fun i ↦
    sum_image (fun j₁ _ j₂ _ hj ↦ hcol_elt_inj i hj)
  have hcol_sum : ∀ j : Fin lam, ∑ b ∈ colBlk j, b = ∑ i : Fin κ, f i j := fun j ↦
    sum_image (fun i₁ _ i₂ _ hi ↦ hrow_elt_inj j hi)
  refine ⟨hκ, hlam, hν, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hrow_inj, card_univ, Fintype.card_fin]
  · intro A hA
    obtain ⟨i, _, rfl⟩ := mem_image.mp hA
    rw [card_image_of_injective _ (hcol_elt_inj i), card_univ, Fintype.card_fin]
  · intro A₁ hA₁ A₂ hA₂ hne
    obtain ⟨i₁, _, rfl⟩ := mem_image.mp hA₁
    obtain ⟨i₂, _, rfl⟩ := mem_image.mp hA₂
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    obtain ⟨j₁, _, rfl⟩ := mem_image.mp hx₁
    obtain ⟨j₂, _, hj₂⟩ := mem_image.mp hx₂
    exact hne (congrArg rowBlk (Prod.mk.inj (@hinj (i₂, j₂) (i₁, j₁) hj₂)).1.symm)
  · intro x
    obtain ⟨⟨i, j⟩, rfl⟩ := hbij.2 x
    exact ⟨rowBlk i, mem_image_of_mem _ (mem_univ i), mem_image_of_mem _ (mem_univ j)⟩
  · rw [image_image]
    simpa only [Function.comp_def, ← hrow_sum] using hrow
  · rw [card_image_of_injective _ hcol_inj, card_univ, Fintype.card_fin]
  · intro B hB
    obtain ⟨j, _, rfl⟩ := mem_image.mp hB
    rw [card_image_of_injective _ (hrow_elt_inj j), card_univ, Fintype.card_fin]
  · intro B₁ hB₁ B₂ hB₂ hne
    obtain ⟨j₁, _, rfl⟩ := mem_image.mp hB₁
    obtain ⟨j₂, _, rfl⟩ := mem_image.mp hB₂
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    obtain ⟨i₁, _, rfl⟩ := mem_image.mp hx₁
    obtain ⟨i₂, _, hi₂⟩ := mem_image.mp hx₂
    exact hne (congrArg colBlk (Prod.mk.inj (@hinj (i₂, j₂) (i₁, j₁) hi₂)).2.symm)
  · intro x
    obtain ⟨⟨i, j⟩, rfl⟩ := hbij.2 x
    exact ⟨colBlk j, mem_image_of_mem _ (mem_univ j), mem_image_of_mem _ (mem_univ i)⟩
  · rw [image_image]
    simpa only [Function.comp_def, ← hcol_sum] using hcol
  · intro A hA B hB
    obtain ⟨i, _, rfl⟩ := mem_image.mp hA
    obtain ⟨j, _, rfl⟩ := mem_image.mp hB
    have hinter : rowBlk i ∩ colBlk j = {f i j} := by
      ext x
      simp only [mem_inter, mem_image, mem_univ, true_and, mem_singleton, rowBlk, colBlk]
      constructor
      · rintro ⟨⟨j', hj'⟩, ⟨i', hi'⟩⟩
        have hpair := @hinj (i, j') (i', j) (hj'.trans hi'.symm)
        rw [← hj', (Prod.mk.inj hpair).2]
      · rintro rfl; exact ⟨⟨j, rfl⟩, ⟨i, rfl⟩⟩
    rw [hinter, card_singleton]

/-! ### Bundled `ZModMBPD` Carrier -/

/-- A bundled `(ν, κ, λ)`-modular balanced partition design on `ZMod ν`. -/
@[ext]
structure ZModMBPD (ν κ lam : ℕ) where
  /-- The partition `𝒜` of `ZMod ν` into `κ` blocks of size `λ`. -/
  rowBlocks : Finset (Finset (ZMod ν))
  /-- The partition `ℬ` of `ZMod ν` into `λ` blocks of size `κ`. -/
  colBlocks : Finset (Finset (ZMod ν))
  /-- The MBPD partition, cardinality, modular sum, and unit-intersection axioms. -/
  isZModMBPD : IsZModMBPD ν κ lam rowBlocks colBlocks

instance (ν κ lam : ℕ) : DecidableEq (ZModMBPD ν κ lam) :=
  fun M₁ M₂ ↦ decidable_of_iff (M₁.rowBlocks = M₂.rowBlocks ∧ M₁.colBlocks = M₂.colBlocks)
    ⟨fun ⟨h₁, h₂⟩ ↦ ZModMBPD.ext h₁ h₂, fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩

noncomputable instance (ν κ lam : ℕ) : Fintype (ZModMBPD ν κ lam) := by
  by_cases hν : ν = 0
  · subst hν
    have : IsEmpty (ZModMBPD 0 κ lam) := ⟨fun M ↦ by have := M.isZModMBPD.pos_nu; omega⟩
    exact Fintype.ofIsEmpty
  · have : NeZero ν := ⟨hν⟩
    exact Fintype.ofInjective
      (fun M : ZModMBPD ν κ lam ↦ (M.rowBlocks, M.colBlocks))
      (fun M₁ M₂ h ↦ ZModMBPD.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)

/-! ### Canonical Bridge from `ZMod ν` to `ℤ` -/

/-- Embedding `ZMod ν ↪ ℤ` sending each residue class to its canonical representative in
`[0, ν)`. -/
@[expose] def zmodValEmb (ν : ℕ) [NeZero ν] : ZMod ν ↪ ℤ where
  toFun x := (x.val : ℤ)
  inj' _ _ h := ZMod.val_injective ν (Int.ofNat.inj h)

@[simp]
lemma zmodValEmb_apply (ν : ℕ) [NeZero ν] (x : ZMod ν) :
    zmodValEmb ν x = (x.val : ℤ) := rfl

/-- Lift a finite subset of `ZMod ν` to `Finset ℤ` via canonical representatives in `[0, ν)`. -/
@[expose] def zmodValFinset (ν : ℕ) [NeZero ν] (A : Finset (ZMod ν)) : Finset ℤ :=
  A.map (zmodValEmb ν)

@[simp]
lemma zmodValFinset_def (ν : ℕ) [NeZero ν] (A : Finset (ZMod ν)) :
    zmodValFinset ν A = A.map (zmodValEmb ν) := rfl

/-- Embedding `Finset (ZMod ν) ↪ Finset ℤ` via `zmodValFinset`. -/
@[expose] def zmodValFinsetEmb (ν : ℕ) [NeZero ν] : Finset (ZMod ν) ↪ Finset ℤ where
  toFun := zmodValFinset ν
  inj' _ _ h := Finset.map_injective (zmodValEmb ν) h

@[simp]
lemma zmodValFinsetEmb_apply (ν : ℕ) [NeZero ν] (A : Finset (ZMod ν)) :
    zmodValFinsetEmb ν A = zmodValFinset ν A := rfl

/-- The canonical ground set `{0, 1, ..., ν - 1} : Finset ℤ` of size `ν`. -/
def zmodGroundFinset (ν : ℕ) : Finset ℤ := Finset.Ico 0 (ν : ℤ)

lemma zmodValFinset_univ (ν : ℕ) [NeZero ν] :
    (Finset.univ : Finset (ZMod ν)).map (zmodValEmb ν) = zmodGroundFinset ν := by
  ext z
  simp only [mem_map, mem_univ, true_and, zmodValEmb_apply, zmodGroundFinset, mem_Ico]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨Nat.cast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt x)⟩
  · rintro ⟨hz₀, hzν⟩
    lift z to ℕ using hz₀
    refine ⟨(z : ZMod ν), ?_⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Int.ofNat_lt.mp hzν)]

private lemma sum_zmodValFinset_emod (ν : ℕ) [NeZero ν] (A : Finset (ZMod ν)) :
    (∑ a ∈ zmodValFinset ν A, a) % (ν : ℤ) = ((∑ a ∈ A, a).val : ℤ) := by
  rw [zmodValFinset_def, sum_map]
  simp only [zmodValEmb_apply]
  have hdvd : (ν : ℤ) ∣ (∑ x ∈ A, (x.val : ℤ)) - ((∑ a ∈ A, a).val : ℤ) := by
    rw [← CharP.intCast_eq_zero_iff (ZMod ν) ν, Int.cast_sub, Int.cast_sum]
    have hsum : (∑ x ∈ A, ((x.val : ℤ) : ZMod ν)) = ∑ a ∈ A, a :=
      sum_congr rfl fun a _ ↦ by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hsum, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)]
  exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (Int.ofNat_lt.mpr (ZMod.val_lt _))

/-- Every `(ν, κ, λ)`-MBPD `(𝒜, ℬ)` over `ZMod ν` lifts via canonical representatives in
`[0, ν)` to an integer `(ν, κ, λ)`-MBPD over `zmodGroundFinset ν = {0, ..., ν - 1}`. -/
theorem IsZModMBPD.toIntMBPD {ν κ lam : ℕ} {𝒜 ℬ : Finset (Finset (ZMod ν))}
    (h : IsZModMBPD ν κ lam 𝒜 ℬ) :
    let _ : NeZero ν := h.neZero_nu
    IsIntMBPD ν κ lam (zmodGroundFinset ν)
      (𝒜.map (zmodValFinsetEmb ν)) (ℬ.map (zmodValFinsetEmb ν)) := by
  have : NeZero ν := h.neZero_nu
  refine ⟨h.pos_kappa, h.pos_lambda, h.nu_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [zmodGroundFinset]
  · rw [card_map, h.card_rowBlocks]
  · intro A' hA'
    obtain ⟨A, hA, rfl⟩ := mem_map.mp hA'
    refine ⟨?_, ?_⟩
    · rw [← zmodValFinset_univ ν, zmodValFinsetEmb_apply, zmodValFinset_def]
      exact map_subset_map.mpr (subset_univ A)
    · rw [zmodValFinsetEmb_apply, zmodValFinset_def, card_map, h.card_block_of_mem_rowBlocks hA]
  · intro A₁' hA₁' A₂' hA₂' hne
    obtain ⟨A₁, hA₁, rfl⟩ := mem_map.mp hA₁'
    obtain ⟨A₂, hA₂, rfl⟩ := mem_map.mp hA₂'
    have hneA : A₁ ≠ A₂ := fun hEq ↦ hne (congrArg (zmodValFinsetEmb ν) hEq)
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    change z ∈ zmodValFinset ν A₁ at hz₁
    change z ∈ zmodValFinset ν A₂ at hz₂
    rw [zmodValFinset_def, mem_map] at hz₁ hz₂
    obtain ⟨x₁, hx₁, rfl⟩ := hz₁
    obtain ⟨x₂, hx₂, hx_eq⟩ := hz₂
    have hx : x₁ = x₂ := (zmodValEmb ν).injective hx_eq.symm
    subst hx
    exact Finset.disjoint_left.mp (h.pairwiseDisjoint_rowBlocks hA₁ hA₂ hneA) hx₁ hx₂
  · rw [← zmodValFinset_univ ν]
    ext z
    simp only [mem_biUnion, mem_map, id_eq, zmodValFinsetEmb_apply, zmodValFinset_def]
    constructor
    · rintro ⟨_, ⟨A, _, rfl⟩, hx⟩
      rw [mem_map] at hx
      obtain ⟨x, _, rfl⟩ := hx
      exact ⟨x, mem_univ x, rfl⟩
    · rintro ⟨x, _, rfl⟩
      obtain ⟨A, hA, hxA⟩ := h.exists_mem_rowBlocks x
      exact ⟨A.map (zmodValEmb ν), ⟨A, hA, rfl⟩, mem_map.mpr ⟨x, hxA, rfl⟩⟩
  · ext z
    simp only [mem_image, mem_map, zmodValFinsetEmb_apply, mem_range]
    constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      rw [sum_zmodValFinset_emod ν A]
      have hsum : (∑ a ∈ A, a) ∈ 𝒜.image (fun A ↦ ∑ a ∈ A, a) := mem_image_of_mem _ hA
      rw [h.image_sum_rowBlocks] at hsum
      obtain ⟨i, hi, heq⟩ := mem_image.mp hsum
      refine ⟨i, mem_range.mp hi, ?_⟩
      rw [← heq, ZMod.val_natCast, Int.natCast_emod]
    · rintro ⟨i, hi, rfl⟩
      have hmem : (((i + 1) * lam : ℕ) : ZMod ν) ∈
          (Finset.range κ).image (fun i ↦ (((i + 1) * lam : ℕ) : ZMod ν)) :=
        mem_image_of_mem _ (mem_range.mpr hi)
      rw [← h.image_sum_rowBlocks] at hmem
      obtain ⟨A, hA, hsum⟩ := mem_image.mp hmem
      refine ⟨zmodValFinset ν A, ⟨A, hA, rfl⟩, ?_⟩
      rw [sum_zmodValFinset_emod ν A, hsum, ZMod.val_natCast, Int.natCast_emod]
  · rw [card_map, h.card_colBlocks]
  · intro B' hB'
    obtain ⟨B, hB, rfl⟩ := mem_map.mp hB'
    refine ⟨?_, ?_⟩
    · rw [← zmodValFinset_univ ν, zmodValFinsetEmb_apply, zmodValFinset_def]
      exact map_subset_map.mpr (subset_univ B)
    · rw [zmodValFinsetEmb_apply, zmodValFinset_def, card_map, h.card_block_of_mem_colBlocks hB]
  · intro B₁' hB₁' B₂' hB₂' hne
    obtain ⟨B₁, hB₁, rfl⟩ := mem_map.mp hB₁'
    obtain ⟨B₂, hB₂, rfl⟩ := mem_map.mp hB₂'
    have hneB : B₁ ≠ B₂ := fun hEq ↦ hne (congrArg (zmodValFinsetEmb ν) hEq)
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    change z ∈ zmodValFinset ν B₁ at hz₁
    change z ∈ zmodValFinset ν B₂ at hz₂
    rw [zmodValFinset_def, mem_map] at hz₁ hz₂
    obtain ⟨x₁, hx₁, rfl⟩ := hz₁
    obtain ⟨x₂, hx₂, hx_eq⟩ := hz₂
    have hx : x₁ = x₂ := (zmodValEmb ν).injective hx_eq.symm
    subst hx
    exact Finset.disjoint_left.mp (h.pairwiseDisjoint_colBlocks hB₁ hB₂ hneB) hx₁ hx₂
  · rw [← zmodValFinset_univ ν]
    ext z
    simp only [mem_biUnion, mem_map, id_eq, zmodValFinsetEmb_apply, zmodValFinset_def]
    constructor
    · rintro ⟨_, ⟨B, _, rfl⟩, hx⟩
      rw [mem_map] at hx
      obtain ⟨x, _, rfl⟩ := hx
      exact ⟨x, mem_univ x, rfl⟩
    · rintro ⟨x, _, rfl⟩
      obtain ⟨B, hB, hxB⟩ := h.exists_mem_colBlocks x
      exact ⟨B.map (zmodValEmb ν), ⟨B, hB, rfl⟩, mem_map.mpr ⟨x, hxB, rfl⟩⟩
  · ext z
    simp only [mem_image, mem_map, zmodValFinsetEmb_apply, mem_range]
    constructor
    · rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩
      rw [sum_zmodValFinset_emod ν B]
      have hsum : (∑ b ∈ B, b) ∈ ℬ.image (fun B ↦ ∑ b ∈ B, b) := mem_image_of_mem _ hB
      rw [h.image_sum_colBlocks] at hsum
      obtain ⟨j, hj, heq⟩ := mem_image.mp hsum
      refine ⟨j, mem_range.mp hj, ?_⟩
      rw [← heq, ZMod.val_natCast, Int.natCast_emod]
    · rintro ⟨j, hj, rfl⟩
      have hmem : (((j + 1) * κ : ℕ) : ZMod ν) ∈
          (Finset.range lam).image (fun j ↦ (((j + 1) * κ : ℕ) : ZMod ν)) :=
        mem_image_of_mem _ (mem_range.mpr hj)
      rw [← h.image_sum_colBlocks] at hmem
      obtain ⟨B, hB, hsum⟩ := mem_image.mp hmem
      refine ⟨zmodValFinset ν B, ⟨B, hB, rfl⟩, ?_⟩
      rw [sum_zmodValFinset_emod ν B, hsum, ZMod.val_natCast, Int.natCast_emod]
  · intro A' hA' B' hB'
    obtain ⟨A, hA, rfl⟩ := mem_map.mp hA'
    obtain ⟨B, hB, rfl⟩ := mem_map.mp hB'
    rw [zmodValFinsetEmb_apply, zmodValFinsetEmb_apply]
    have hinter : zmodValFinset ν A ∩ zmodValFinset ν B = zmodValFinset ν (A ∩ B) := by
      ext z
      simp only [zmodValFinset_def, mem_inter, mem_map]
      constructor
      · rintro ⟨⟨y₁, hy₁, rfl⟩, ⟨y₂, hy₂, hy⟩⟩
        have hy_eq : y₁ = y₂ := (zmodValEmb ν).injective hy.symm
        subst hy_eq
        exact ⟨y₁, ⟨hy₁, hy₂⟩, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y, hy.1, rfl⟩, ⟨y, hy.2, rfl⟩⟩
    rw [hinter, zmodValFinset_def, card_map, h.card_inter_eq_one hA hB]

/-! ### Block-Sum Invariants (`A_sum`, `B_sum`, `Ω_A`, `Ω_B`) -/

/-- Total sum `𝒜_sum = ∑_{A ∈ 𝒜} ∑_{a ∈ A} a` of an integer block partition. -/
def intRowTotalSum (𝒜 : Finset (Finset ℤ)) : ℤ :=
  ∑ A ∈ 𝒜, ∑ a ∈ A, a

/-- Total sum `ℬ_sum = ∑_{B ∈ ℬ} ∑_{b ∈ B} b` of an integer block partition. -/
def intColTotalSum (ℬ : Finset (Finset ℤ)) : ℤ :=
  ∑ B ∈ ℬ, ∑ b ∈ B, b

/-- Set `Ω_𝒜` of block sums modulo `ν` for an integer block partition `𝒜`. -/
def intRowModSums (ν : ℕ) (𝒜 : Finset (Finset ℤ)) : Finset ℤ :=
  𝒜.image (fun A ↦ (∑ a ∈ A, a) % (ν : ℤ))

/-- Set `Ω_ℬ` of block sums modulo `ν` for an integer block partition `ℬ`. -/
def intColModSums (ν : ℕ) (ℬ : Finset (Finset ℤ)) : Finset ℤ :=
  ℬ.image (fun B ↦ (∑ b ∈ B, b) % (ν : ℤ))

/-- Total sum `𝒜_sum` of a modular block partition over `ZMod ν`. -/
def zmodRowTotalSum {ν : ℕ} (𝒜 : Finset (Finset (ZMod ν))) : ZMod ν :=
  ∑ A ∈ 𝒜, ∑ a ∈ A, a

/-- Total sum `ℬ_sum` of a modular block partition over `ZMod ν`. -/
def zmodColTotalSum {ν : ℕ} (ℬ : Finset (Finset (ZMod ν))) : ZMod ν :=
  ∑ B ∈ ℬ, ∑ b ∈ B, b

/-- Set `Ω_𝒜` of block sums in `ZMod ν` for a block partition `𝒜`. -/
@[expose] def zmodRowSums {ν : ℕ} (𝒜 : Finset (Finset (ZMod ν))) : Finset (ZMod ν) :=
  𝒜.image (fun A ↦ ∑ a ∈ A, a)

/-- Set `Ω_ℬ` of block sums in `ZMod ν` for a block partition `ℬ`. -/
@[expose] def zmodColSums {ν : ℕ} (ℬ : Finset (Finset (ZMod ν))) : Finset (ZMod ν) :=
  ℬ.image (fun B ↦ ∑ b ∈ B, b)

/-! ### Notes 3.4 & 3.5: Block Counts, Double Occurrence, and Steiner / `1`-Design Properties -/

/-- Note 3.4 (unconditional total block count): counting `𝒜` and `ℬ` with multiplicity,
`#𝒜 + #ℬ = κ + λ` for every `(ν, κ, λ)`-MBPD. -/
theorem IsIntMBPD.card_blocks_add {ν κ lam : ℕ} {X : Finset ℤ} {𝒜 ℬ : Finset (Finset ℤ)}
    (h : IsIntMBPD ν κ lam X 𝒜 ℬ) : #𝒜 + #ℬ = κ + lam := by
  rw [h.card_rowBlocks, h.card_colBlocks]

/-- Note 3.4 (unconditional double occurrence): for every `(ν, κ, λ)`-MBPD and every `x ∈ X`,
the number of row blocks containing `x` plus the number of column blocks containing `x` equals
`2`. -/
theorem IsIntMBPD.count_mem_blocks_add {ν κ lam : ℕ} {X : Finset ℤ} {𝒜 ℬ : Finset (Finset ℤ)}
    (h : IsIntMBPD ν κ lam X 𝒜 ℬ) {x : ℤ} (hx : x ∈ X) :
    #(𝒜.filter (x ∈ ·)) + #(ℬ.filter (x ∈ ·)) = 2 := by
  obtain ⟨A₀, ⟨hA₀, hxA₀⟩, huniqA⟩ := h.existsUnique_mem_rowBlocks hx
  obtain ⟨B₀, ⟨hB₀, hxB₀⟩, huniqB⟩ := h.existsUnique_mem_colBlocks hx
  have hfA : 𝒜.filter (x ∈ ·) = {A₀} := by
    ext A; simp only [mem_filter, mem_singleton]
    exact ⟨fun ⟨hA, hxA⟩ ↦ huniqA A ⟨hA, hxA⟩, fun hEq ↦ hEq ▸ ⟨hA₀, hxA₀⟩⟩
  have hfB : ℬ.filter (x ∈ ·) = {B₀} := by
    ext B; simp only [mem_filter, mem_singleton]
    exact ⟨fun ⟨hB, hxB⟩ ↦ huniqB B ⟨hB, hxB⟩, fun hEq ↦ hEq ▸ ⟨hB₀, hxB₀⟩⟩
  rw [hfA, hfB, card_singleton, card_singleton]

/-- Note 3.4 (disjointness of `𝒜` and `ℬ`): whenever `(κ, λ) ≠ (1, 1)`, no block of `𝒜` can
equal a block of `ℬ`. -/
theorem IsIntMBPD.disjoint_rowBlocks_colBlocks {ν κ lam : ℕ} {X : Finset ℤ}
    {𝒜 ℬ : Finset (Finset ℤ)} (h : IsIntMBPD ν κ lam X 𝒜 ℬ) (hne : ¬ (κ = 1 ∧ lam = 1)) :
    Disjoint 𝒜 ℬ := by
  refine Finset.disjoint_left.mpr fun A hA hB ↦ ?_
  have h1 : #(A ∩ A) = 1 := h.card_inter_eq_one hA hB
  rw [inter_self] at h1
  have hlam : lam = 1 := (h.card_block_of_mem_rowBlocks hA).symm.trans h1
  have hκ : κ = 1 := (h.card_block_of_mem_colBlocks hB).symm.trans h1
  exact hne ⟨hκ, hlam⟩

/-- Note 3.4 (total block count as a set union): whenever `(κ, λ) ≠ (1, 1)`,
`#(𝒜 ∪ ℬ) = κ + λ`. -/
theorem IsIntMBPD.card_union_blocks {ν κ lam : ℕ} {X : Finset ℤ}
    {𝒜 ℬ : Finset (Finset ℤ)} (h : IsIntMBPD ν κ lam X 𝒜 ℬ) (hne : ¬ (κ = 1 ∧ lam = 1)) :
    #(𝒜 ∪ ℬ) = κ + lam := by
  rw [card_union_of_disjoint (h.disjoint_rowBlocks_colBlocks hne), h.card_blocks_add]

/-- Note 3.4 (double occurrence as a set union): whenever `(κ, λ) ≠ (1, 1)`, every `x ∈ X` occurs
in precisely `2` blocks of `𝒜 ∪ ℬ`. -/
theorem IsIntMBPD.card_filter_union_mem {ν κ lam : ℕ} {X : Finset ℤ}
    {𝒜 ℬ : Finset (Finset ℤ)} (h : IsIntMBPD ν κ lam X 𝒜 ℬ) (hne : ¬ (κ = 1 ∧ lam = 1))
    {x : ℤ} (hx : x ∈ X) :
    #((𝒜 ∪ ℬ).filter (x ∈ ·)) = 2 := by
  rw [filter_union, card_union_of_disjoint
    (Finset.disjoint_filter_filter (h.disjoint_rowBlocks_colBlocks hne)),
    h.count_mem_blocks_add hx]

/-- Erratum for Note 3.4: for `(ν, κ, λ) = (1, 1, 1)` (`X = {0}`, `𝒜 = ℬ = {{0}}`), `𝒜 = ℬ`, so
`#(𝒜 ∪ ℬ) = 1 ≠ 1 + 1` and `0` belongs to only `1` block of `𝒜 ∪ ℬ`. -/
theorem erratum_note34_one_one_counterexample :
    IsIntMBPD 1 1 1 ({0} : Finset ℤ) ({{0}} : Finset (Finset ℤ)) ({{0}} : Finset (Finset ℤ)) ∧
      #(({{0}} : Finset (Finset ℤ)) ∪ {{0}}) ≠ 1 + 1 ∧
      #((({{0}} : Finset (Finset ℤ)) ∪ {{0}}).filter ((0 : ℤ) ∈ ·)) ≠ 2 := by
  refine ⟨⟨by omega, by omega, rfl, by decide, by decide, by decide, ?_, by decide, by decide,
    by decide, by decide, ?_, by decide, by decide, by decide⟩, by decide, by decide⟩
  · simp [Set.PairwiseDisjoint]
  · simp [Set.PairwiseDisjoint]

/-- Note 3.5 (Steiner `1`-system on `𝒜`): in a `(ν, κ, κ)`-MBPD over `ZMod ν`, the row
partition `𝒜` is a Steiner `1`-system `S(1, κ, ν)`. -/
theorem IsZModMBPD.isSteinerSystem_rowBlocks {ν κ : ℕ} {𝒜 ℬ : Finset (Finset (ZMod ν))}
    (h : IsZModMBPD ν κ κ 𝒜 ℬ) :
    let _ : Fintype (ZMod ν) := @ZMod.fintype ν h.neZero_nu
    Finset.IsSteinerSystem 1 κ 𝒜 := by
  have : NeZero ν := h.neZero_nu
  let _ : Fintype (ZMod ν) := @ZMod.fintype ν h.neZero_nu
  rw [Finset.isSteinerSystem_iff]
  refine ⟨fun A hA ↦ h.card_block_of_mem_rowBlocks hA, fun T hT ↦ ?_⟩
  obtain ⟨x, rfl⟩ := card_eq_one.mp hT
  obtain ⟨A₀, ⟨hA₀, hxA₀⟩, huniq⟩ := h.existsUnique_mem_rowBlocks x
  have hfilt : 𝒜.filter ({x} ⊆ ·) = {A₀} := by
    ext A; simp only [mem_filter, singleton_subset_iff, mem_singleton]
    exact ⟨fun ⟨hA, hxA⟩ ↦ huniq A ⟨hA, hxA⟩, fun hEq ↦ hEq ▸ ⟨hA₀, hxA₀⟩⟩
  rw [hfilt, card_singleton]

/-- Note 3.5 (Steiner `1`-system on `ℬ`): in a `(ν, κ, κ)`-MBPD over `ZMod ν`, the column
partition `ℬ` is also a Steiner `1`-system `S(1, κ, ν)`. -/
theorem IsZModMBPD.isSteinerSystem_colBlocks {ν κ : ℕ} {𝒜 ℬ : Finset (Finset (ZMod ν))}
    (h : IsZModMBPD ν κ κ 𝒜 ℬ) :
    let _ : Fintype (ZMod ν) := @ZMod.fintype ν h.neZero_nu
    Finset.IsSteinerSystem 1 κ ℬ := by
  have : NeZero ν := h.neZero_nu
  let _ : Fintype (ZMod ν) := @ZMod.fintype ν h.neZero_nu
  rw [Finset.isSteinerSystem_iff]
  refine ⟨fun B hB ↦ h.card_block_of_mem_colBlocks hB, fun T hT ↦ ?_⟩
  obtain ⟨x, rfl⟩ := card_eq_one.mp hT
  obtain ⟨B₀, ⟨hB₀, hxB₀⟩, huniq⟩ := h.existsUnique_mem_colBlocks x
  have hfilt : ℬ.filter ({x} ⊆ ·) = {B₀} := by
    ext B; simp only [mem_filter, singleton_subset_iff, mem_singleton]
    exact ⟨fun ⟨hB, hxB⟩ ↦ huniq B ⟨hB, hxB⟩, fun hEq ↦ hEq ▸ ⟨hB₀, hxB₀⟩⟩
  rw [hfilt, card_singleton]

/-- Note 3.5 (`1-(ν, κ, 2)` design): in a `(ν, κ, κ)`-MBPD over `ZMod ν` with `2 ≤ κ`, the
disjoint union `𝒜 ∪ ℬ` is a `1-(ν, κ, 2)` design (`Finset.IsTDesign 1 ν κ 2`). -/
theorem IsZModMBPD.isTDesign_union_of_eq {ν κ : ℕ} {𝒜 ℬ : Finset (Finset (ZMod ν))}
    (h : IsZModMBPD ν κ κ 𝒜 ℬ) (hκ : 2 ≤ κ) :
    let _ : Fintype (ZMod ν) := @ZMod.fintype ν h.neZero_nu
    Finset.IsTDesign 1 ν κ 2 (𝒜 ∪ ℬ) := by
  have : NeZero ν := h.neZero_nu
  let _ : Fintype (ZMod ν) := @ZMod.fintype ν h.neZero_nu
  have hdisj : Disjoint 𝒜 ℬ := by
    refine Finset.disjoint_left.mpr fun A hA hB ↦ ?_
    have h1 : #(A ∩ A) = 1 := h.card_inter_eq_one hA hB
    rw [inter_self, h.card_block_of_mem_rowBlocks hA] at h1
    omega
  rw [Finset.isTDesign_iff]
  refine ⟨ZMod.card ν, by omega, ?_, fun T hT ↦ ?_⟩
  · intro C hC
    rcases mem_union.mp hC with hA | hB
    · exact h.card_block_of_mem_rowBlocks hA
    · exact h.card_block_of_mem_colBlocks hB
  · obtain ⟨x, rfl⟩ := card_eq_one.mp hT
    rw [filter_union, card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
    obtain ⟨A₀, ⟨hA₀, hxA₀⟩, huniqA⟩ := h.existsUnique_mem_rowBlocks x
    obtain ⟨B₀, ⟨hB₀, hxB₀⟩, huniqB⟩ := h.existsUnique_mem_colBlocks x
    have hfA : 𝒜.filter ({x} ⊆ ·) = {A₀} := by
      ext A; simp only [mem_filter, singleton_subset_iff, mem_singleton]
      exact ⟨fun ⟨hA, hxA⟩ ↦ huniqA A ⟨hA, hxA⟩, fun hEq ↦ hEq ▸ ⟨hA₀, hxA₀⟩⟩
    have hfB : ℬ.filter ({x} ⊆ ·) = {B₀} := by
      ext B; simp only [mem_filter, singleton_subset_iff, mem_singleton]
      exact ⟨fun ⟨hB, hxB⟩ ↦ huniqB B ⟨hB, hxB⟩, fun hEq ↦ hEq ▸ ⟨hB₀, hxB₀⟩⟩
    rw [hfA, hfB, card_singleton, card_singleton]

/-! ### Concrete Examples from Section 3 (Examples 3.2, 3.3, and Figure 1) -/

/-- Ground set `X` of the `(15, 3, 5)`-MBPD in Example 3.2. -/
def example32Ground : Finset ℤ :=
  {-13, -12, -3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 13, 16, 17}

/-- Row blocks `𝒜` of the `(15, 3, 5)`-MBPD in Example 3.2. -/
def example32RowBlocks : Finset (Finset ℤ) :=
  {{-12, -3, 0, 6, 9}, {2, 4, 5, 8, 16}, {-13, 1, 7, 13, 17}}

/-- Column blocks `ℬ` of the `(15, 3, 5)`-MBPD in Example 3.2. -/
def example32ColBlocks : Finset (Finset ℤ) :=
  {{0, 7, 8}, {-3, 1, 5}, {-12, 16, 17}, {2, 9, 13}, {-13, 4, 6}}

private lemma pairwiseDisjoint_iff_forall {α : Type*} (ℱ : Finset (Finset α)) :
    (ℱ : Set (Finset α)).PairwiseDisjoint id ↔
      ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → Disjoint A B := by
  simp only [Set.PairwiseDisjoint, Set.Pairwise, mem_coe, Function.onFun, id_eq]

/-- Verification of Example 3.2: `(example32Ground, example32RowBlocks, example32ColBlocks)` is
a `(15, 3, 5)` integer MBPD. -/
theorem example32_isIntMBPD :
    IsIntMBPD 15 3 5 example32Ground example32RowBlocks example32ColBlocks := by
  refine ⟨by omega, by omega, rfl, by decide, by decide, by decide, ?_, by decide, by decide,
    by decide, by decide, ?_, by decide, by decide, by decide⟩
  · rw [pairwiseDisjoint_iff_forall]; decide
  · rw [pairwiseDisjoint_iff_forall]; decide

/-- Row blocks `𝒜` of the `(16, 4, 4)`-MBPD over `ZMod 16` in Example 3.3. -/
def example33RowBlocks : Finset (Finset (ZMod 16)) :=
  {{1, 2, 3, 10}, {5, 0, 4, 11}, {8, 13, 7, 12}, {6, 9, 14, 15}}

/-- Column blocks `ℬ` of the `(16, 4, 4)`-MBPD over `ZMod 16` in Example 3.3. -/
def example33ColBlocks : Finset (Finset (ZMod 16)) :=
  {{10, 11, 15, 12}, {1, 5, 6, 8}, {2, 0, 9, 13}, {3, 4, 14, 7}}

/-- `4 × 4` grid representation of Example 3.3 over `ZMod 16`. -/
private def example33Grid : Fin 4 → Fin 4 → ZMod 16
  | 0, 0 => 10 | 0, 1 => 1  | 0, 2 => 2  | 0, 3 => 3
  | 1, 0 => 11 | 1, 1 => 5  | 1, 2 => 0  | 1, 3 => 4
  | 2, 0 => 12 | 2, 1 => 8  | 2, 2 => 13 | 2, 3 => 7
  | 3, 0 => 15 | 3, 1 => 6  | 3, 2 => 9  | 3, 3 => 14

/-- Verification of Example 3.3: `(example33RowBlocks, example33ColBlocks)` is a `(16, 4, 4)`
modular balanced partition design over `ZMod 16`. -/
theorem example33_isZModMBPD :
    IsZModMBPD 16 4 4 example33RowBlocks example33ColBlocks := by
  have hrow_eq : example33RowBlocks =
      Finset.univ.image fun i : Fin 4 ↦ Finset.univ.image fun j : Fin 4 ↦ example33Grid i j := by
    decide
  have hcol_eq : example33ColBlocks =
      Finset.univ.image fun j : Fin 4 ↦ Finset.univ.image fun i : Fin 4 ↦ example33Grid i j := by
    decide
  rw [hrow_eq, hcol_eq]
  refine IsZModMBPD.of_grid (by omega) (by omega) rfl example33Grid ?_ ?_ ?_
  · intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      revert h <;> decide
  · decide
  · decide

/-- Erratum for Note 3.5: in Example 3.3 (`(16, 4, 4)`), although `𝒜` and `ℬ` are each Steiner
systems `S(1, 4, 16)`, their union `𝒜 ∪ ℬ` cannot be contained in any Steiner system
`S(1, 4, 16)` because `{1, 2, 3, 10} ∈ 𝒜` and `{10, 11, 15, 12} ∈ ℬ` are distinct blocks sharing
`10`. -/
theorem erratum_note35_steiner_counterexample :
    IsZModMBPD 16 4 4 example33RowBlocks example33ColBlocks ∧
      ¬ ∃ 𝒮 : Finset (Finset (ZMod 16)),
        Finset.IsSteinerSystem 1 4 𝒮 ∧ (example33RowBlocks ∪ example33ColBlocks) ⊆ 𝒮 := by
  refine ⟨example33_isZModMBPD, ?_⟩
  rintro ⟨𝒮, hS, hsub⟩
  have h1 : ({1, 2, 3, 10} : Finset (ZMod 16)) ∈ 𝒮 :=
    hsub (mem_union_left _ (by decide))
  have h2 : ({10, 11, 15, 12} : Finset (ZMod 16)) ∈ 𝒮 :=
    hsub (mem_union_right _ (by decide))
  have hne : ({1, 2, 3, 10} : Finset (ZMod 16)) ≠ {10, 11, 15, 12} := by decide
  have hlt := hS.card_inter_lt h1 h2 hne
  have hmem : (10 : ZMod 16) ∈
      ({1, 2, 3, 10} : Finset (ZMod 16)) ∩ {10, 11, 15, 12} := by decide
  exact absurd (Finset.card_pos.mpr ⟨10, hmem⟩) (by omega)

/-- The `6 × 6` grid of elements of `ZMod 36` displayed in Figure 1. -/
def figure1Grid : Fin 6 → Fin 6 → ZMod 36
  | 0, 0 => 15 | 0, 1 => 22 | 0, 2 => 9  | 0, 3 => 14 | 0, 4 => 26 | 0, 5 => 28
  | 1, 0 => 18 | 1, 1 => 8  | 1, 2 => 1  | 1, 3 => 21 | 1, 4 => 32 | 1, 5 => 4
  | 2, 0 => 25 | 2, 1 => 3  | 2, 2 => 16 | 2, 3 => 34 | 2, 4 => 2  | 2, 5 => 10
  | 3, 0 => 20 | 3, 1 => 27 | 3, 2 => 11 | 3, 3 => 33 | 3, 4 => 24 | 3, 5 => 17
  | 4, 0 => 6  | 4, 1 => 29 | 4, 2 => 12 | 4, 3 => 7  | 4, 4 => 35 | 4, 5 => 13
  | 5, 0 => 30 | 5, 1 => 31 | 5, 2 => 5  | 5, 3 => 23 | 5, 4 => 19 | 5, 5 => 0

/-- Row blocks of the `(36, 6, 6)`-MBPD in Figure 1. -/
def figure1RowBlocks : Finset (Finset (ZMod 36)) :=
  Finset.univ.image fun i : Fin 6 ↦ Finset.univ.image fun j : Fin 6 ↦ figure1Grid i j

/-- Column blocks of the `(36, 6, 6)`-MBPD in Figure 1. -/
def figure1ColBlocks : Finset (Finset (ZMod 36)) :=
  Finset.univ.image fun j : Fin 6 ↦ Finset.univ.image fun i : Fin 6 ↦ figure1Grid i j

/-- Verification of Figure 1: `(figure1RowBlocks, figure1ColBlocks)` is a
`(36, 6, 6)` modular balanced partition design over `ZMod 36`. -/
theorem figure1_isZModMBPD :
    IsZModMBPD 36 6 6 figure1RowBlocks figure1ColBlocks := by
  refine IsZModMBPD.of_grid (by omega) (by omega) rfl figure1Grid ?_ ?_ ?_
  · intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      revert h <;> decide
  · decide
  · decide

end Papers.arxiv_2607_18087
