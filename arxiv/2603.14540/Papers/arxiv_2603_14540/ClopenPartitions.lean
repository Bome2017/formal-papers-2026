module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joan Claramunt, "Combinatorial
   approximations of dynamical systems: a separated graph approach", arXiv:2603.14540v1,
   https://arxiv.org/abs/2603.14540v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Sets.Closeds

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ClopenBox
import Mathlib.Topology.Separation.DisjointCover

/-!
# Clopen Partitions and Dynamically Refined Partition Sequences

This module formalizes clopen partitions, partition refinement, wedging, homeomorphism pushforwards,
maximum block diameter, and refined / dynamically refined sequences of clopen partitions from
Section 2.1 of Joan Claramunt, *Combinatorial approximations of dynamical systems: a separated graph
approach* (`arXiv:2603.14540v1`), modeling clopen partitions of `X` via
`Finpartition (⊤ : TopologicalSpace.Clopens X)` ordered by refinement `P₂ ≤ P₁`.

## Main declarations

* `Papers.arxiv_2603_14540.Clopens.nonempty_of_mem_parts`,
  `Papers.arxiv_2603_14540.Clopens.pairwiseDisjoint_parts`,
  `Papers.arxiv_2603_14540.Clopens.iUnion_parts`,
  `Papers.arxiv_2603_14540.Clopens.parts_nonempty`: block non-emptiness, disjointness, and
  covering.
* `Papers.arxiv_2603_14540.Clopens.existsUnique_mem_parts`,
  `Papers.arxiv_2603_14540.Clopens.partOf`,
  `Papers.arxiv_2603_14540.Clopens.le_iff_forall_exists_subset`,
  `Papers.arxiv_2603_14540.Clopens.existsUnique_le_of_le`,
  `Papers.arxiv_2603_14540.Clopens.enclosingPart`: unique containing and enclosing blocks under
  refinement.
* `Papers.arxiv_2603_14540.Clopens.wedge`, `Papers.arxiv_2603_14540.Clopens.wedgeList`,
  `Papers.arxiv_2603_14540.clopensOrderIso`,
  `Papers.arxiv_2603_14540.mapClopenPartition`: `DecidableEq`-free wedging and homeomorphism
  pushforwards.
* `Papers.arxiv_2603_14540.Clopens.maxBlockDiam`,
  `Papers.arxiv_2603_14540.Clopens.exists_finpartition_diam_lt`,
  `Papers.arxiv_2603_14540.Clopens.exists_finpartition_maxBlockDiam_lt`: maximum block diameter
  and fine clopen partitions on compact totally disconnected metric spaces.
* `Papers.arxiv_2603_14540.Clopens.IsRefinedPartitionSeq`,
  `Papers.arxiv_2603_14540.Clopens.exists_isRefinedPartitionSeq`,
  `Papers.arxiv_2603_14540.Clopens.not_isRefinedPartitionSeq_const_top`,
  `Papers.arxiv_2603_14540.IsHRefinedPartitionSeq`,
  `Papers.arxiv_2603_14540.exists_isHRefinedPartitionSeq`,
  `Papers.arxiv_2603_14540.exists_two_part_isRefinedPartitionSeq_boolNot`: refined and
  `h`-refined partition sequences, existence theorems, and positive / negative benchmarks.

## Source correspondence

* `\label{subsection-dynamical.systems.partitions}`: `Finpartition (⊤ : Clopens X)`, `partOf`,
  `enclosingPart`, `wedge`, `wedgeList`, `clopensOrderIso`, `mapClopenPartition`.
* `\label{lemma:first_approx}`: `Clopens.exists_finpartition_diam_lt`,
  `Clopens.exists_finpartition_maxBlockDiam_lt`.
* `\label{lemma-technical.1}`: `Clopens.IsRefinedPartitionSeq`,
  `Clopens.exists_isRefinedPartitionSeq`.
* `\label{definition:h_refined}`: `IsHRefinedPartitionSeq`.
* `\label{lemma-technical.2}`: `exists_isHRefinedPartitionSeq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_14540

open Filter Function Set TopologicalSpace
open scoped Finset Topology

namespace Clopens

section Topological
variable {X : Type*} [TopologicalSpace X]

private theorem coe_eq_empty {Z : TopologicalSpace.Clopens X} : (Z : Set X) = ∅ ↔ Z = ⊥ :=
  SetLike.coe_injective.eq_iff' rfl

private theorem coe_nonempty {Z : TopologicalSpace.Clopens X} : (Z : Set X).Nonempty ↔ Z ≠ ⊥ :=
  nonempty_iff_ne_empty.trans coe_eq_empty.not

/-- On a non-empty topological space, `Clopens X` has distinct bottom and top elements. -/
scoped instance instNontrivialClopens [Nonempty X] :
    Nontrivial (TopologicalSpace.Clopens X) :=
  ⟨⟨⊤, ⊥, fun h ↦ univ_nonempty.ne_empty (congrArg SetLike.coe h)⟩⟩

/-- Every block in a clopen partition of `X` is non-empty as a subset of `X`. -/
theorem nonempty_of_mem_parts {P : Finpartition (⊤ : TopologicalSpace.Clopens X)}
    {Z : TopologicalSpace.Clopens X} (hZ : Z ∈ P.parts) : (Z : Set X).Nonempty :=
  coe_nonempty.mpr (P.ne_bot hZ)

/-- Distinct blocks of a clopen partition of `X` are disjoint as subsets of `X`. -/
theorem pairwiseDisjoint_parts (P : Finpartition (⊤ : TopologicalSpace.Clopens X)) :
    (P.parts : Set (TopologicalSpace.Clopens X)).PairwiseDisjoint (fun Z ↦ (Z : Set X)) :=
  P.pairwiseDisjoint_apply (fun _ _ ↦ rfl) rfl

/-- The blocks of a clopen partition of `X` cover `Set.univ`. -/
theorem iUnion_parts (P : Finpartition (⊤ : TopologicalSpace.Clopens X)) :
    (⋃ Z ∈ P.parts, (Z : Set X)) = Set.univ := by
  simpa only [TopologicalSpace.Clopens.coe_finset_sup, id_eq,
    TopologicalSpace.Clopens.coe_top] using
    congrArg (SetLike.coe : TopologicalSpace.Clopens X → Set X) P.sup_parts

/-- On a non-empty topological space, every clopen partition of `X` has at least one block. -/
theorem parts_nonempty [Nonempty X] (P : Finpartition (⊤ : TopologicalSpace.Clopens X)) :
    P.parts.Nonempty :=
  P.parts_nonempty top_ne_bot

/-- Two blocks of a clopen partition sharing a common point are equal. -/
theorem eq_of_mem_parts {P : Finpartition (⊤ : TopologicalSpace.Clopens X)}
    {Z₁ Z₂ : TopologicalSpace.Clopens X} {x : X} (h₁ : Z₁ ∈ P.parts) (h₂ : Z₂ ∈ P.parts)
    (hx₁ : x ∈ Z₁) (hx₂ : x ∈ Z₂) : Z₁ = Z₂ :=
  (pairwiseDisjoint_parts P).elim h₁ h₂ (not_disjoint_iff.mpr ⟨x, hx₁, hx₂⟩)

/-- Every point `x : X` belongs to a unique block of a clopen partition `P`. -/
theorem existsUnique_mem_parts (P : Finpartition (⊤ : TopologicalSpace.Clopens X)) (x : X) :
    ∃! Z, Z ∈ P.parts ∧ x ∈ Z := by
  have hx : x ∈ ⋃ Z ∈ P.parts, (Z : Set X) := (iUnion_parts P).symm ▸ mem_univ x
  obtain ⟨Z, hZ, hxZ⟩ := mem_iUnion₂.mp hx
  exact ⟨Z, ⟨hZ, hxZ⟩, fun W ⟨hW, hxW⟩ ↦ eq_of_mem_parts hW hZ hxW hxZ⟩

/-- The unique block of a clopen partition `P` containing `x : X`. -/
noncomputable def partOf (P : Finpartition (⊤ : TopologicalSpace.Clopens X)) (x : X) :
    TopologicalSpace.Clopens X :=
  (existsUnique_mem_parts P x).choose

theorem partOf_def (P : Finpartition (⊤ : TopologicalSpace.Clopens X)) (x : X) :
    partOf P x = (existsUnique_mem_parts P x).choose := by rfl

@[simp] theorem partOf_mem_parts (P : Finpartition (⊤ : TopologicalSpace.Clopens X)) (x : X) :
    partOf P x ∈ P.parts := (existsUnique_mem_parts P x).choose_spec.1.1

@[simp] theorem mem_partOf (P : Finpartition (⊤ : TopologicalSpace.Clopens X)) (x : X) :
    x ∈ partOf P x :=
  (existsUnique_mem_parts P x).choose_spec.1.2

@[simp] theorem partOf_eq_iff {P : Finpartition (⊤ : TopologicalSpace.Clopens X)} {x : X}
    {Z : TopologicalSpace.Clopens X} (hZ : Z ∈ P.parts) : partOf P x = Z ↔ x ∈ Z :=
  ⟨fun h ↦ h ▸ mem_partOf P x,
    fun hx ↦ eq_of_mem_parts (partOf_mem_parts P x) hZ (mem_partOf P x) hx⟩

/-- If `P₂` refines `P₁`, the block of `P₂` containing `x` lies inside that of `P₁`. -/
theorem partOf_le_partOf_of_le {P₁ P₂ : Finpartition (⊤ : TopologicalSpace.Clopens X)}
    (h : P₂ ≤ P₁) (x : X) : partOf P₂ x ≤ partOf P₁ x := by
  obtain ⟨W, hW, hle⟩ := h (partOf_mem_parts P₂ x)
  rwa [← (partOf_eq_iff hW).mpr (hle (mem_partOf P₂ x))] at hle

/-- Refinement `P₂ ≤ P₁` holds iff every block of `P₂` is a subset of a block of `P₁`. -/
theorem le_iff_forall_exists_subset {P₁ P₂ : Finpartition (⊤ : TopologicalSpace.Clopens X)} :
    P₂ ≤ P₁ ↔ ∀ Z ∈ P₂.parts, ∃ W ∈ P₁.parts, (Z : Set X) ⊆ (W : Set X) := Iff.rfl

/-- Under refinement `P₂ ≤ P₁`, every block of `P₂` is contained in a unique block of `P₁`. -/
theorem existsUnique_le_of_le {P₁ P₂ : Finpartition (⊤ : TopologicalSpace.Clopens X)}
    (h : P₂ ≤ P₁) {Z : TopologicalSpace.Clopens X} (hZ : Z ∈ P₂.parts) :
    ∃! W, W ∈ P₁.parts ∧ Z ≤ W := by
  obtain ⟨W, hW, hZW⟩ := h hZ
  refine ⟨W, ⟨hW, hZW⟩, fun W' ⟨hW', hZW'⟩ ↦ ?_⟩
  obtain ⟨x, hx⟩ := nonempty_of_mem_parts hZ
  exact eq_of_mem_parts hW' hW (hZW' hx) (hZW hx)

/-- Given `P₂ ≤ P₁` and `Z ∈ P₂.parts`, the unique block of `P₁` containing `Z`. -/
noncomputable def enclosingPart {P₁ P₂ : Finpartition (⊤ : TopologicalSpace.Clopens X)}
    (h : P₂ ≤ P₁) {Z : TopologicalSpace.Clopens X} (hZ : Z ∈ P₂.parts) :
    TopologicalSpace.Clopens X :=
  (existsUnique_le_of_le h hZ).choose

theorem enclosingPart_def {P₁ P₂ : Finpartition (⊤ : TopologicalSpace.Clopens X)}
    (h : P₂ ≤ P₁) {Z : TopologicalSpace.Clopens X} (hZ : Z ∈ P₂.parts) :
    enclosingPart h hZ = (existsUnique_le_of_le h hZ).choose := by rfl

@[simp] theorem enclosingPart_mem_parts {P₁ P₂ : Finpartition (⊤ : TopologicalSpace.Clopens X)}
    (h : P₂ ≤ P₁) {Z : TopologicalSpace.Clopens X} (hZ : Z ∈ P₂.parts) :
    enclosingPart h hZ ∈ P₁.parts :=
  (existsUnique_le_of_le h hZ).choose_spec.1.1

theorem le_enclosingPart {P₁ P₂ : Finpartition (⊤ : TopologicalSpace.Clopens X)}
    (h : P₂ ≤ P₁) {Z : TopologicalSpace.Clopens X} (hZ : Z ∈ P₂.parts) :
    Z ≤ enclosingPart h hZ :=
  (existsUnique_le_of_le h hZ).choose_spec.1.2

@[simp] theorem enclosingPart_eq_iff {P₁ P₂ : Finpartition (⊤ : TopologicalSpace.Clopens X)}
    (h : P₂ ≤ P₁) {Z W : TopologicalSpace.Clopens X} (hZ : Z ∈ P₂.parts) (hW : W ∈ P₁.parts) :
    enclosingPart h hZ = W ↔ Z ≤ W :=
  ⟨fun hEq ↦ hEq ▸ le_enclosingPart h hZ,
    fun hZW ↦ (existsUnique_le_of_le h hZ).unique
      ⟨enclosingPart_mem_parts h hZ, le_enclosingPart h hZ⟩ ⟨hW, hZW⟩⟩

@[simp] theorem enclosingPart_partOf {P₁ P₂ : Finpartition (⊤ : TopologicalSpace.Clopens X)}
    (h : P₂ ≤ P₁) (x : X) : enclosingPart h (partOf_mem_parts P₂ x) = partOf P₁ x :=
  (enclosingPart_eq_iff h (partOf_mem_parts P₂ x) (partOf_mem_parts P₁ x)).mpr
    (partOf_le_partOf_of_le h x)

@[simp] theorem enclosingPart_refl {P : Finpartition (⊤ : TopologicalSpace.Clopens X)}
    {Z : TopologicalSpace.Clopens X} (hZ : Z ∈ P.parts) : enclosingPart (le_refl P) hZ = Z :=
  (enclosingPart_eq_iff (le_refl P) hZ hZ).mpr le_rfl

/-- The wedge of two clopen partitions of `X`, consisting of all non-empty intersections of blocks
from `P₁` and `P₂`. -/
noncomputable def wedge (P₁ P₂ : Finpartition (⊤ : TopologicalSpace.Clopens X)) :
    Finpartition (⊤ : TopologicalSpace.Clopens X) := by
  classical exact P₁ ⊓ P₂

theorem wedge_def (P₁ P₂ : Finpartition (⊤ : TopologicalSpace.Clopens X)) :
    wedge P₁ P₂ = (by classical exact P₁ ⊓ P₂) := by rfl

@[simp, grind =] theorem mem_parts_wedge_iff
    {P₁ P₂ : Finpartition (⊤ : TopologicalSpace.Clopens X)} {Z : TopologicalSpace.Clopens X} :
    Z ∈ (wedge P₁ P₂).parts ↔
      (Z : Set X).Nonempty ∧ ∃ Z₁ ∈ P₁.parts, ∃ Z₂ ∈ P₂.parts, Z = Z₁ ⊓ Z₂ := by
  classical
  simp only [wedge, Finpartition.parts_inf, Finset.mem_erase, Finset.mem_image,
    Finset.mem_product, Prod.exists, coe_nonempty]
  exact ⟨fun ⟨hne, Z₁, Z₂, ⟨h₁, h₂⟩, hEq⟩ ↦ ⟨hne, Z₁, h₁, Z₂, h₂, hEq.symm⟩,
    fun ⟨hne, Z₁, h₁, Z₂, h₂, hEq⟩ ↦ ⟨hne, Z₁, Z₂, ⟨h₁, h₂⟩, hEq.symm⟩⟩

theorem wedge_le_left (P₁ P₂ : Finpartition (⊤ : TopologicalSpace.Clopens X)) :
    wedge P₁ P₂ ≤ P₁ := by
  classical exact inf_le_left

theorem wedge_le_right (P₁ P₂ : Finpartition (⊤ : TopologicalSpace.Clopens X)) :
    wedge P₁ P₂ ≤ P₂ := by
  classical exact inf_le_right

@[simp, grind =] theorem le_wedge_iff {Q P₁ P₂ : Finpartition (⊤ : TopologicalSpace.Clopens X)} :
    Q ≤ wedge P₁ P₂ ↔ Q ≤ P₁ ∧ Q ≤ P₂ := by classical exact le_inf_iff

theorem wedge_comm (P₁ P₂ : Finpartition (⊤ : TopologicalSpace.Clopens X)) :
    wedge P₁ P₂ = wedge P₂ P₁ := by
  classical exact inf_comm P₁ P₂

theorem wedge_assoc (P₁ P₂ P₃ : Finpartition (⊤ : TopologicalSpace.Clopens X)) :
    wedge (wedge P₁ P₂) P₃ = wedge P₁ (wedge P₂ P₃) := by classical exact inf_assoc P₁ P₂ P₃

@[simp] theorem wedge_idem (P : Finpartition (⊤ : TopologicalSpace.Clopens X)) :
    wedge P P = P := by
  classical exact inf_idem P

@[simp] theorem partOf_wedge (P₁ P₂ : Finpartition (⊤ : TopologicalSpace.Clopens X)) (x : X) :
    partOf (wedge P₁ P₂) x = partOf P₁ x ⊓ partOf P₂ x := by
  have hx : x ∈ partOf P₁ x ⊓ partOf P₂ x := ⟨mem_partOf P₁ x, mem_partOf P₂ x⟩
  exact (partOf_eq_iff (mem_parts_wedge_iff.mpr ⟨⟨x, hx⟩, partOf P₁ x, partOf_mem_parts P₁ x,
    partOf P₂ x, partOf_mem_parts P₂ x, rfl⟩)).mpr hx

/-- Finite iterated wedge of a list of clopen partitions of `X`, defaulting to `⊤` on `[]`. -/
noncomputable def wedgeList (L : List (Finpartition (⊤ : TopologicalSpace.Clopens X))) :
    Finpartition (⊤ : TopologicalSpace.Clopens X) := by classical exact L.foldr wedge ⊤

theorem wedgeList_def (L : List (Finpartition (⊤ : TopologicalSpace.Clopens X))) :
    wedgeList L = (by classical exact L.foldr wedge ⊤) := by rfl

@[simp, grind =] theorem wedgeList_nil :
    wedgeList ([] : List (Finpartition (⊤ : TopologicalSpace.Clopens X))) =
      (by classical exact ⊤) := by rfl

@[simp, grind =] theorem wedgeList_cons (P : Finpartition (⊤ : TopologicalSpace.Clopens X))
    (L : List (Finpartition (⊤ : TopologicalSpace.Clopens X))) :
    wedgeList (P :: L) = wedge P (wedgeList L) := by rfl

/-- The wedge of a singleton list `[P]` equals `P`. -/
theorem wedgeList_singleton (P : Finpartition (⊤ : TopologicalSpace.Clopens X)) :
    wedgeList [P] = P := by
  classical exact le_antisymm (wedge_le_left P ⊤) (le_wedge_iff.mpr ⟨le_rfl, le_top⟩)

@[simp, grind =] theorem le_wedgeList_iff {Q : Finpartition (⊤ : TopologicalSpace.Clopens X)}
    {L : List (Finpartition (⊤ : TopologicalSpace.Clopens X))} :
    Q ≤ wedgeList L ↔ ∀ P ∈ L, Q ≤ P := by
  induction L with
  | nil => classical simp [le_top]
  | cons P L ih => simp [ih]

theorem wedgeList_le_of_mem {L : List (Finpartition (⊤ : TopologicalSpace.Clopens X))}
    {P : Finpartition (⊤ : TopologicalSpace.Clopens X)} (hP : P ∈ L) : wedgeList L ≤ P :=
  (le_wedgeList_iff.mp le_rfl) P hP

/-- Clopen partition of `⊤` induced by `{U, Uᶜ}` after erasing `⊥`. -/
noncomputable def binaryPartition (U : TopologicalSpace.Clopens X) :
    Finpartition (⊤ : TopologicalSpace.Clopens X) := by
  classical
  refine Finpartition.ofErase ({U, Uᶜ} : Finset (TopologicalSpace.Clopens X)) ?_
    (by simp [sup_compl_eq_top])
  refine Set.PairwiseDisjoint.supIndep fun A hA B hB hAB ↦ ?_
  simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hA hB
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
  · exact (hAB rfl).elim
  · exact disjoint_compl_right
  · exact disjoint_compl_left
  · exact (hAB rfl).elim

theorem binaryPartition_def (U : TopologicalSpace.Clopens X) :
    binaryPartition U = (by
      classical
      exact Finpartition.ofErase ({U, Uᶜ} : Finset (TopologicalSpace.Clopens X))
        (Set.PairwiseDisjoint.supIndep fun A hA B hB hAB ↦ by
          simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
            mem_singleton_iff] at hA hB
          rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
          · exact (hAB rfl).elim
          · exact disjoint_compl_right
          · exact disjoint_compl_left
          · exact (hAB rfl).elim)
        (by simp [sup_compl_eq_top])) := by rfl

@[simp] theorem parts_binaryPartition (U : TopologicalSpace.Clopens X) :
    (binaryPartition U).parts =
      (by classical exact ({U, Uᶜ} : Finset (TopologicalSpace.Clopens X)).erase ⊥) := by rfl

private theorem partOf_le_of_le_binaryPartition
    {Q : Finpartition (⊤ : TopologicalSpace.Clopens X)} {U : TopologicalSpace.Clopens X}
    (hQ : Q ≤ binaryPartition U) {x : X} (hx : x ∈ U) : partOf Q x ≤ U := by
  classical
  have hmem := partOf_mem_parts (binaryPartition U) x
  rw [parts_binaryPartition, Finset.mem_erase, Finset.mem_insert,
    Finset.mem_singleton] at hmem
  rcases hmem.2 with hEq | hEq
  · exact (partOf_le_partOf_of_le hQ x).trans (le_of_eq hEq)
  · exact ((hEq ▸ mem_partOf (binaryPartition U) x : x ∈ Uᶜ) hx).elim

end Topological
end Clopens

section Pushforward
variable {X : Type*} [TopologicalSpace X]

private theorem isClopen_image (h : X ≃ₜ X) {s : Set X} : IsClopen (h '' s) ↔ IsClopen s :=
  h.isClosed_image.and h.isOpen_image

/-- Order isomorphism of `TopologicalSpace.Clopens X` induced by pushing clopen subsets forward
along `h : X ≃ₜ X`. -/
def clopensOrderIso (h : X ≃ₜ X) : TopologicalSpace.Clopens X ≃o TopologicalSpace.Clopens X where
  toFun Z := ⟨h '' (Z : Set X), (isClopen_image h).mpr Z.2⟩
  invFun Z := ⟨h.symm '' (Z : Set X), (isClopen_image h.symm).mpr Z.2⟩
  left_inv Z := TopologicalSpace.Clopens.ext <| by simp [Homeomorph.image_symm]
  right_inv Z := TopologicalSpace.Clopens.ext <| by simp [← Homeomorph.preimage_symm]
  map_rel_iff' := image_subset_image_iff h.injective

@[simp, norm_cast] theorem coe_clopensOrderIso (h : X ≃ₜ X) (Z : TopologicalSpace.Clopens X) :
    ((clopensOrderIso h Z : TopologicalSpace.Clopens X) : Set X) = h '' (Z : Set X) := by rfl

@[simp, grind =] theorem mem_clopensOrderIso_iff {h : X ≃ₜ X} {Z : TopologicalSpace.Clopens X}
    {x : X} : x ∈ clopensOrderIso h Z ↔ h.symm x ∈ Z := by
  change x ∈ ((clopensOrderIso h Z : TopologicalSpace.Clopens X) : Set X) ↔ h.symm x ∈ (Z : Set X)
  rw [coe_clopensOrderIso, ← Homeomorph.preimage_symm]; rfl

@[simp] theorem clopensOrderIso_refl :
    clopensOrderIso (Homeomorph.refl X) = OrderIso.refl (TopologicalSpace.Clopens X) := by
  ext Z x; simp

theorem clopensOrderIso_trans (h₁ h₂ : X ≃ₜ X) :
    clopensOrderIso (h₁.trans h₂) = (clopensOrderIso h₁).trans (clopensOrderIso h₂) := by
  ext Z x; simp [image_image]

@[simp] theorem clopensOrderIso_symm (h : X ≃ₜ X) :
    (clopensOrderIso h).symm = clopensOrderIso h.symm := by rfl

@[simp] theorem clopensOrderIso_symm_apply (h : X ≃ₜ X) (Z : TopologicalSpace.Clopens X) :
    clopensOrderIso h.symm (clopensOrderIso h Z) = Z :=
  (clopensOrderIso h).symm_apply_apply Z

@[simp] theorem clopensOrderIso_apply_symm (h : X ≃ₜ X) (Z : TopologicalSpace.Clopens X) :
    clopensOrderIso h (clopensOrderIso h.symm Z) = Z :=
  (clopensOrderIso h).apply_symm_apply Z

private def clopensOrderIsoMonoidHom :
    (X ≃ₜ X) →* (TopologicalSpace.Clopens X ≃o TopologicalSpace.Clopens X) where
  toFun := clopensOrderIso
  map_one' := clopensOrderIso_refl
  map_mul' h₁ h₂ := clopensOrderIso_trans h₂ h₁

theorem clopensOrderIso_zpow (h : X ≃ₜ X) (n : ℤ) :
    clopensOrderIso (h ^ n) = clopensOrderIso h ^ n :=
  map_zpow clopensOrderIsoMonoidHom h n

/-- `clopensOrderIso h` preserves the top clopen set `⊤`. -/
theorem clopensOrderIso_top (h : X ≃ₜ X) : clopensOrderIso h ⊤ = ⊤ :=
  OrderIso.map_top (clopensOrderIso h)

/-- `clopensOrderIso h` preserves the empty clopen set `⊥`. -/
theorem clopensOrderIso_bot (h : X ≃ₜ X) : clopensOrderIso h ⊥ = ⊥ :=
  OrderIso.map_bot (clopensOrderIso h)

/-- `clopensOrderIso h` preserves binary intersections of clopen sets. -/
theorem clopensOrderIso_inf (h : X ≃ₜ X) (Z₁ Z₂ : TopologicalSpace.Clopens X) :
    clopensOrderIso h (Z₁ ⊓ Z₂) = clopensOrderIso h Z₁ ⊓ clopensOrderIso h Z₂ :=
  OrderIso.map_inf (clopensOrderIso h) Z₁ Z₂

/-- Pushforward of a clopen partition of `X` along a homeomorphism `h : X ≃ₜ X`. -/
def mapClopenPartition (h : X ≃ₜ X) (P : Finpartition (⊤ : TopologicalSpace.Clopens X)) :
    Finpartition (⊤ : TopologicalSpace.Clopens X) :=
  (P.map (clopensOrderIso h)).copy (OrderIso.map_top _)

theorem mapClopenPartition_def (h : X ≃ₜ X)
    (P : Finpartition (⊤ : TopologicalSpace.Clopens X)) :
    mapClopenPartition h P = (P.map (clopensOrderIso h)).copy (OrderIso.map_top _) := by rfl

@[simp, grind =] theorem mem_parts_mapClopenPartition_iff {h : X ≃ₜ X}
    {P : Finpartition (⊤ : TopologicalSpace.Clopens X)} {Z : TopologicalSpace.Clopens X} :
    Z ∈ (mapClopenPartition h P).parts ↔ clopensOrderIso h.symm Z ∈ P.parts := by
  simp only [mapClopenPartition_def, Finpartition.copy_parts, Finpartition.parts_map,
    Finset.mem_map_equiv]; rfl

theorem mem_parts_mapClopenPartition_iff_exists {h : X ≃ₜ X}
    {P : Finpartition (⊤ : TopologicalSpace.Clopens X)} {Z : TopologicalSpace.Clopens X} :
    Z ∈ (mapClopenPartition h P).parts ↔ ∃ W ∈ P.parts, clopensOrderIso h W = Z := by
  simp only [mapClopenPartition_def, Finpartition.copy_parts, Finpartition.parts_map,
    Finset.mem_map]; rfl

@[simp] theorem card_parts_mapClopenPartition (h : X ≃ₜ X)
    (P : Finpartition (⊤ : TopologicalSpace.Clopens X)) :
    #(mapClopenPartition h P).parts = #P.parts := by simp [mapClopenPartition_def]

@[simp] theorem mapClopenPartition_refl (P : Finpartition (⊤ : TopologicalSpace.Clopens X)) :
    mapClopenPartition (Homeomorph.refl X) P = P := by ext Z; simp

theorem mapClopenPartition_trans (h₁ h₂ : X ≃ₜ X)
    (P : Finpartition (⊤ : TopologicalSpace.Clopens X)) :
    mapClopenPartition (h₁.trans h₂) P = mapClopenPartition h₂ (mapClopenPartition h₁ P) := by
  have hsymm : ∀ Z : TopologicalSpace.Clopens X,
      clopensOrderIso (h₁.trans h₂).symm Z =
        clopensOrderIso h₁.symm (clopensOrderIso h₂.symm Z) := fun Z ↦ by ext x; simp
  ext Z; simp [hsymm]

@[simp] theorem mapClopenPartition_symm_apply (h : X ≃ₜ X)
    (P : Finpartition (⊤ : TopologicalSpace.Clopens X)) :
    mapClopenPartition h.symm (mapClopenPartition h P) = P := by
  rw [← mapClopenPartition_trans, Homeomorph.self_trans_symm, mapClopenPartition_refl]

@[simp] theorem mapClopenPartition_apply_symm (h : X ≃ₜ X)
    (P : Finpartition (⊤ : TopologicalSpace.Clopens X)) :
    mapClopenPartition h (mapClopenPartition h.symm P) = P := by
  rw [← mapClopenPartition_trans, Homeomorph.symm_trans_self, mapClopenPartition_refl]

theorem mapClopenPartition_zpow (h : X ≃ₜ X) (m n : ℤ)
    (P : Finpartition (⊤ : TopologicalSpace.Clopens X)) :
    mapClopenPartition (h ^ (m + n)) P =
      mapClopenPartition (h ^ m) (mapClopenPartition (h ^ n) P) := by
  rw [zpow_add]; exact mapClopenPartition_trans (h ^ n) (h ^ m) P

theorem mapClopenPartition_mono (h : X ≃ₜ X)
    {P₁ P₂ : Finpartition (⊤ : TopologicalSpace.Clopens X)} (hle : P₂ ≤ P₁) :
    mapClopenPartition h P₂ ≤ mapClopenPartition h P₁ := by
  intro Z hZ
  obtain ⟨W, hW, rfl⟩ := mem_parts_mapClopenPartition_iff_exists.mp hZ
  obtain ⟨V, hV, hWV⟩ := hle hW
  exact ⟨clopensOrderIso h V, mem_parts_mapClopenPartition_iff.mpr (by simpa using hV),
    (clopensOrderIso h).monotone hWV⟩

@[simp] theorem mapClopenPartition_le_iff (h : X ≃ₜ X)
    {P₁ P₂ : Finpartition (⊤ : TopologicalSpace.Clopens X)} :
    mapClopenPartition h P₂ ≤ mapClopenPartition h P₁ ↔ P₂ ≤ P₁ :=
  ⟨fun hle ↦ by simpa using mapClopenPartition_mono h.symm hle, mapClopenPartition_mono h⟩

private theorem mapClopenPartition_wedge_le (h : X ≃ₜ X)
    (P₁ P₂ : Finpartition (⊤ : TopologicalSpace.Clopens X)) :
    mapClopenPartition h (Clopens.wedge P₁ P₂) ≤
      Clopens.wedge (mapClopenPartition h P₁) (mapClopenPartition h P₂) :=
  Clopens.le_wedge_iff.mpr ⟨mapClopenPartition_mono h (Clopens.wedge_le_left P₁ P₂),
    mapClopenPartition_mono h (Clopens.wedge_le_right P₁ P₂)⟩

theorem mapClopenPartition_wedge (h : X ≃ₜ X)
    (P₁ P₂ : Finpartition (⊤ : TopologicalSpace.Clopens X)) :
    mapClopenPartition h (Clopens.wedge P₁ P₂) =
      Clopens.wedge (mapClopenPartition h P₁) (mapClopenPartition h P₂) := by
  refine le_antisymm (mapClopenPartition_wedge_le h P₁ P₂) ?_
  simpa using mapClopenPartition_mono h
    (mapClopenPartition_wedge_le h.symm (mapClopenPartition h P₁) (mapClopenPartition h P₂))

@[simp] theorem partOf_mapClopenPartition (h : X ≃ₜ X)
    (P : Finpartition (⊤ : TopologicalSpace.Clopens X)) (x : X) :
    Clopens.partOf (mapClopenPartition h P) x =
      clopensOrderIso h (Clopens.partOf P (h.symm x)) := by
  have hmem : clopensOrderIso h (Clopens.partOf P (h.symm x)) ∈
      (mapClopenPartition h P).parts := by simp
  exact (Clopens.partOf_eq_iff hmem).mpr (by simp)

end Pushforward

namespace Clopens

section MetricDiam
variable {X : Type*} [MetricSpace X]

section NonemptyMetric
variable [Nonempty X]

/-- Maximum `Metric.diam` across all blocks of a clopen partition `P` of a non-empty metric space
`X`. -/
noncomputable def maxBlockDiam (P : Finpartition (⊤ : TopologicalSpace.Clopens X)) : ℝ :=
  P.parts.sup' (P.parts_nonempty top_ne_bot) (fun Z ↦ Metric.diam (Z : Set X))

theorem maxBlockDiam_def (P : Finpartition (⊤ : TopologicalSpace.Clopens X)) :
    maxBlockDiam P =
      P.parts.sup' (P.parts_nonempty top_ne_bot) (fun Z ↦ Metric.diam (Z : Set X)) := by rfl

theorem diam_le_maxBlockDiam {P : Finpartition (⊤ : TopologicalSpace.Clopens X)}
    {Z : TopologicalSpace.Clopens X} (hZ : Z ∈ P.parts) :
    Metric.diam (Z : Set X) ≤ maxBlockDiam P := by
  rw [maxBlockDiam_def]
  exact Finset.le_sup' (fun W : TopologicalSpace.Clopens X ↦ Metric.diam (W : Set X)) hZ

theorem exists_mem_diam_eq_maxBlockDiam (P : Finpartition (⊤ : TopologicalSpace.Clopens X)) :
    ∃ Z ∈ P.parts, Metric.diam (Z : Set X) = maxBlockDiam P := by
  obtain ⟨Z, hZ, hEq⟩ := Finset.exists_mem_eq_sup' (P.parts_nonempty top_ne_bot)
    (fun W : TopologicalSpace.Clopens X ↦ Metric.diam (W : Set X))
  exact ⟨Z, hZ, hEq.symm⟩

theorem maxBlockDiam_nonneg (P : Finpartition (⊤ : TopologicalSpace.Clopens X)) :
    0 ≤ maxBlockDiam P := by
  obtain ⟨Z, _, hZ⟩ := exists_mem_diam_eq_maxBlockDiam P; exact hZ ▸ Metric.diam_nonneg

@[simp, grind =] theorem maxBlockDiam_lt_iff
    {P : Finpartition (⊤ : TopologicalSpace.Clopens X)} {ε : ℝ} :
    maxBlockDiam P < ε ↔ ∀ Z ∈ P.parts, Metric.diam (Z : Set X) < ε := by
  rw [maxBlockDiam_def]
  exact Finset.sup'_lt_iff (P.parts_nonempty top_ne_bot)

end NonemptyMetric

section CompactMetric
variable [CompactSpace X] [Nonempty X]

/-- On a compact non-empty metric space, points in the same block of `P` have distance at most
`maxBlockDiam P`. -/
theorem dist_le_maxBlockDiam_of_mem {P : Finpartition (⊤ : TopologicalSpace.Clopens X)}
    {Z : TopologicalSpace.Clopens X} {x y : X} (hZ : Z ∈ P.parts) (hx : x ∈ Z) (hy : y ∈ Z) :
    dist x y ≤ maxBlockDiam P :=
  (Metric.dist_le_diam_of_mem Z.isClosed.isCompact.isBounded hx hy).trans
    (diam_le_maxBlockDiam hZ)

/-- On a compact non-empty metric space, refining a clopen partition does not increase its maximum
block diameter. -/
theorem maxBlockDiam_mono {P₁ P₂ : Finpartition (⊤ : TopologicalSpace.Clopens X)} (h : P₂ ≤ P₁) :
    maxBlockDiam P₂ ≤ maxBlockDiam P₁ := by
  rw [maxBlockDiam_def]
  refine Finset.sup'_le (P₂.parts_nonempty top_ne_bot) _ fun Z hZ ↦ ?_
  obtain ⟨W, hW, hZW⟩ := h hZ
  exact (Metric.diam_mono hZW W.isClosed.isCompact.isBounded).trans (diam_le_maxBlockDiam hW)

end CompactMetric

section FirstApprox
variable [CompactSpace X] [TotallyDisconnectedSpace X]

/-- Every compact totally disconnected metric space `X` admits a clopen partition whose blocks all
have diameter strictly less than any given `ε > 0`. -/
theorem exists_finpartition_diam_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finpartition (⊤ : TopologicalSpace.Clopens X),
      ∀ Z ∈ P.parts, Metric.diam (Z : Set X) < ε := by
  classical
  have hε4 : 0 < ε / 4 := by linarith
  have hU : IsOpenCover (fun x : X ↦ (⟨Metric.ball x (ε / 4), Metric.isOpen_ball⟩ : Opens X)) :=
    IsOpenCover.of_sets (fun _ ↦ Metric.isOpen_ball)
      (eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self hε4⟩)
  obtain ⟨n, W, hW₁, hW₂, hW₃⟩ := hU.exists_finite_nonempty_disjoint_clopen_cover
  have hdisj : (Finset.univ.image W : Set (TopologicalSpace.Clopens X)).PairwiseDisjoint id := by
    intro A hA B hB hAB
    rcases Finset.mem_image.mp hA with ⟨i, -, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨j, -, rfl⟩
    exact hW₃ (ne_of_apply_ne W hAB)
  have hsup : (Finset.univ.image W).sup id = (⊤ : TopologicalSpace.Clopens X) :=
    TopologicalSpace.Clopens.ext <| by
      simpa [TopologicalSpace.Clopens.coe_finset_sup, univ_subset_iff] using hW₂
  have hbot : (⊥ : TopologicalSpace.Clopens X) ∉ Finset.univ.image W := fun h ↦ by
    rcases Finset.mem_image.mp h with ⟨j, -, hj⟩; exact (hW₁ j).1 hj
  refine ⟨⟨Finset.univ.image W, hdisj.supIndep, hsup, hbot⟩, fun Z hZ ↦ ?_⟩
  rcases Finset.mem_image.mp hZ with ⟨j, -, rfl⟩
  obtain ⟨x, hx⟩ := (hW₁ j).2
  exact ((Metric.diam_mono hx Metric.isBounded_ball).trans (Metric.diam_ball hε4.le)).trans_lt
    (by linarith)

/-- Every non-empty compact totally disconnected metric space `X` admits a clopen partition with
`maxBlockDiam P < ε` for any `ε > 0`. -/
theorem exists_finpartition_maxBlockDiam_lt [Nonempty X] {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finpartition (⊤ : TopologicalSpace.Clopens X), maxBlockDiam P < ε := by
  obtain ⟨P, hP⟩ := exists_finpartition_diam_lt (X := X) hε
  exact ⟨P, maxBlockDiam_lt_iff.mpr hP⟩

end FirstApprox
end MetricDiam

section RefinedSeq
variable {X : Type*} [MetricSpace X] [Nonempty X]

/-- A sequence `P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)` of clopen partitions of `X`
is *refined* if each level refines the previous one, the union of all blocks across levels forms a
basis for the topology of `X`, and the maximum block diameters tend to `0`. -/
def IsRefinedPartitionSeq (P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)) : Prop :=
  (∀ n : ℕ, P (n + 1) ≤ P n) ∧
    TopologicalSpace.IsTopologicalBasis
      (⋃ n : ℕ, (SetLike.coe : TopologicalSpace.Clopens X → Set X) '' (P n).parts) ∧
    Filter.Tendsto (fun n ↦ maxBlockDiam (P n)) Filter.atTop (nhds 0)

theorem isRefinedPartitionSeq_def (P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)) :
    IsRefinedPartitionSeq P =
      ((∀ n : ℕ, P (n + 1) ≤ P n) ∧
        TopologicalSpace.IsTopologicalBasis
          (⋃ n : ℕ, (SetLike.coe : TopologicalSpace.Clopens X → Set X) '' (P n).parts) ∧
        Filter.Tendsto (fun n ↦ maxBlockDiam (P n)) Filter.atTop (nhds 0)) := by rfl

@[simp, grind =] theorem isRefinedPartitionSeq_iff
    {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)} :
    IsRefinedPartitionSeq P ↔
      (∀ n : ℕ, P (n + 1) ≤ P n) ∧
        TopologicalSpace.IsTopologicalBasis
          (⋃ n : ℕ, (SetLike.coe : TopologicalSpace.Clopens X → Set X) '' (P n).parts) ∧
        Filter.Tendsto (fun n ↦ maxBlockDiam (P n)) Filter.atTop (nhds 0) := by
  rw [isRefinedPartitionSeq_def]

namespace IsRefinedPartitionSeq

theorem step_le {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)}
    (hP : IsRefinedPartitionSeq P) (n : ℕ) : P (n + 1) ≤ P n :=
  (isRefinedPartitionSeq_iff.mp hP).1 n

theorem antitone {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)}
    (hP : IsRefinedPartitionSeq P) : Antitone P :=
  antitone_nat_of_succ_le hP.step_le

theorem isTopologicalBasis {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)}
    (hP : IsRefinedPartitionSeq P) : TopologicalSpace.IsTopologicalBasis
      (⋃ n : ℕ, (SetLike.coe : TopologicalSpace.Clopens X → Set X) '' (P n).parts) :=
  (isRefinedPartitionSeq_iff.mp hP).2.1

theorem tendsto_maxBlockDiam {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)}
    (hP : IsRefinedPartitionSeq P) :
    Filter.Tendsto (fun n ↦ maxBlockDiam (P n)) Filter.atTop (nhds 0) :=
  (isRefinedPartitionSeq_iff.mp hP).2.2

/-- Along a refined sequence of clopen partitions, the intersection of the blocks containing `x` is
the singleton `{x}`. -/
theorem iInter_partOf_eq_singleton {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)}
    (hP : IsRefinedPartitionSeq P) (x : X) :
    (⋂ n : ℕ, (partOf (P n) x : Set X)) = {x} := by
  refine Subset.antisymm (fun y hy ↦ ?_) (fun y hy ↦ ?_)
  · by_contra hyx
    obtain ⟨B, hB, hxB, hBy⟩ := hP.isTopologicalBasis.exists_subset_of_mem_open
      (mem_compl_singleton_iff.mpr (Ne.symm hyx)) isOpen_compl_singleton
    obtain ⟨n, Z, hZ, rfl⟩ := mem_iUnion.mp hB
    exact hBy (((partOf_eq_iff hZ).mpr hxB) ▸ mem_iInter.mp hy n) rfl
  · rw [mem_singleton_iff.mp hy]; exact mem_iInter.mpr fun n ↦ mem_partOf (P n) x

/-- On a compact space, any descending chain of blocks `Z i ∈ (P (k + i)).parts` along a refined
partition sequence contains a unique point `y : X`. -/
theorem existsUnique_mem_iInter_of_chain [CompactSpace X]
    {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)} (hP : IsRefinedPartitionSeq P)
    {k : ℕ} {Z : ℕ → TopologicalSpace.Clopens X} (hZ_mem : ∀ i : ℕ, Z i ∈ (P (k + i)).parts)
    (hZ_anti : ∀ i : ℕ, Z (i + 1) ≤ Z i) : ∃! y : X, ∀ i : ℕ, y ∈ Z i := by
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun i ↦ (Z i : Set X)) (fun i ↦ hZ_anti i) (fun i ↦ nonempty_of_mem_parts (hZ_mem i))
    (Z 0).isClosed.isCompact (fun i ↦ (Z i).isClosed)
  rw [mem_iInter] at hy
  refine ⟨y, hy, fun y' hy' ↦ ?_⟩
  have hdist : ∀ i : ℕ, dist y' y ≤ maxBlockDiam (P (i + k)) := fun i ↦ by
    rw [add_comm]; exact dist_le_maxBlockDiam_of_mem (hZ_mem i) (hy' i) (hy i)
  exact dist_le_zero.mp
    (ge_of_tendsto' (hP.tendsto_maxBlockDiam.comp (tendsto_add_atTop_nat k)) hdist)

/-- On a compact space, if `y` lies in every block of a descending chain `Z i ∈ (P (k + i)).parts`
along a refined partition sequence, then `⋂ i, Z i = {y}`. -/
theorem iInter_eq_singleton_of_mem_chain [CompactSpace X]
    {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)} (hP : IsRefinedPartitionSeq P)
    {k : ℕ} {Z : ℕ → TopologicalSpace.Clopens X} (hZ_mem : ∀ i : ℕ, Z i ∈ (P (k + i)).parts)
    (hZ_anti : ∀ i : ℕ, Z (i + 1) ≤ Z i) {y : X} (hy : ∀ i : ℕ, y ∈ Z i) :
    (⋂ i : ℕ, (Z i : Set X)) = {y} := by
  have huniq := hP.existsUnique_mem_iInter_of_chain hZ_mem hZ_anti
  ext z; simp only [mem_iInter, mem_singleton_iff]
  exact ⟨fun hz ↦ huniq.unique hz hy, fun hzy ↦ hzy ▸ hy⟩

/-- Any refining sequence `P` on a compact metric space that pointwise refines a refined partition
sequence `P'` is itself a refined partition sequence. -/
theorem of_le [CompactSpace X] {P P' : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)}
    (hP' : IsRefinedPartitionSeq P') (hstep : ∀ n : ℕ, P (n + 1) ≤ P n)
    (hle : ∀ n : ℕ, P n ≤ P' n) : IsRefinedPartitionSeq P := by
  refine ⟨hstep, isTopologicalBasis_of_isOpen_of_nhds ?_ fun x V hxV hV ↦ ?_,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hP'.tendsto_maxBlockDiam
      (fun n ↦ maxBlockDiam_nonneg (P n)) (fun n ↦ maxBlockDiam_mono (hle n))⟩
  · rintro _ ⟨_, ⟨n, rfl⟩, Z, _, rfl⟩; exact Z.isOpen
  · obtain ⟨B, hB, hxB, hBV⟩ := hP'.isTopologicalBasis.exists_subset_of_mem_open hxV hV
    obtain ⟨n, W, hW, rfl⟩ := mem_iUnion.mp hB
    exact ⟨(partOf (P n) x : Set X),
      mem_iUnion.mpr ⟨n, partOf (P n) x, partOf_mem_parts (P n) x, rfl⟩, mem_partOf (P n) x,
      Subset.trans (((partOf_eq_iff hW).mpr hxB) ▸ partOf_le_partOf_of_le (hle n) x) hBV⟩

end IsRefinedPartitionSeq
end RefinedSeq

/-- Every non-empty compact totally disconnected metric space admits a refined sequence of clopen
partitions. -/
theorem exists_isRefinedPartitionSeq (X : Type*)
    [MetricSpace X] [CompactSpace X] [TotallyDisconnectedSpace X] [Nonempty X] :
    ∃ P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X), IsRefinedPartitionSeq P := by
  have : Countable (TopologicalSpace.Clopens X) :=
    TopologicalSpace.Clopens.countable_iff_secondCountable.mpr inferInstance
  obtain ⟨B, hB⟩ := exists_surjective_nat (TopologicalSpace.Clopens X)
  choose Q hQ using fun n : ℕ ↦
    exists_finpartition_maxBlockDiam_lt (X := X) (ε := (1 / 2 : ℝ) ^ n) (by positivity)
  let P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X) :=
    Nat.rec (wedge (Q 0) (binaryPartition (B 0)))
      fun n Pn ↦ wedge Pn (wedge (Q (n + 1)) (binaryPartition (B (n + 1))))
  have hPQ : ∀ n : ℕ, P n ≤ Q n
    | 0 => wedge_le_left _ _
    | _ + 1 => (wedge_le_right _ _).trans (wedge_le_left _ _)
  have hPB : ∀ n : ℕ, P n ≤ binaryPartition (B n)
    | 0 => wedge_le_right _ _
    | _ + 1 => (wedge_le_right _ _).trans (wedge_le_right _ _)
  refine ⟨P, fun _ ↦ wedge_le_left _ _,
    isTopologicalBasis_of_isOpen_of_nhds ?_ fun x V hxV hV ↦ ?_,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      (fun n ↦ maxBlockDiam_nonneg (P n))
      (fun n ↦ (maxBlockDiam_mono (hPQ n)).trans (hQ n).le)⟩
  · rintro _ ⟨_, ⟨n, rfl⟩, Z, _, rfl⟩; exact Z.isOpen
  · obtain ⟨W, hW, hxW, hWV⟩ := exists_isClopen_mem_of_isOpen hV hxV
    obtain ⟨N, hBN⟩ := hB ⟨W, hW⟩
    exact ⟨(partOf (P N) x : Set X),
      mem_iUnion.mpr ⟨N, partOf (P N) x, partOf_mem_parts (P N) x, rfl⟩, mem_partOf (P N) x,
      Subset.trans (partOf_le_of_le_binaryPartition (hBN ▸ hPB N) hxW) hWV⟩

/-- Negative sanity check: on any metric space with at least two distinct points, the constant
indiscrete partition sequence is not a refined partition sequence. -/
theorem not_isRefinedPartitionSeq_const_top {X : Type*} [MetricSpace X] [Nontrivial X] :
    ¬ IsRefinedPartitionSeq
      (fun _ : ℕ ↦ Finpartition.indiscrete
        (top_ne_bot : (⊤ : TopologicalSpace.Clopens X) ≠ ⊥)) := by
  intro hP
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  let Ptop : Finpartition (⊤ : TopologicalSpace.Clopens X) := Finpartition.indiscrete top_ne_bot
  have hpart : partOf Ptop x = ⊤ :=
    (partOf_eq_iff (Finset.mem_singleton_self ⊤)).mpr (mem_univ x)
  have hy_mem : y ∈ (⋂ _ : ℕ, (partOf Ptop x : Set X)) := by simp [hpart]
  rw [hP.iInter_partOf_eq_singleton x, mem_singleton_iff] at hy_mem
  exact hxy hy_mem.symm

end Clopens

section HRefined
variable {X : Type*} [MetricSpace X] [Nonempty X]

/-- A sequence `P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)` of clopen partitions is
*`h`-refined* for a homeomorphism `h : X ≃ₜ X` if `P` is a refined partition sequence and each
`P (n + 1)` refines both `mapClopenPartition h (P n)` and `mapClopenPartition h.symm (P n)`. -/
def IsHRefinedPartitionSeq (h : X ≃ₜ X)
    (P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)) : Prop :=
  Clopens.IsRefinedPartitionSeq P ∧
    ∀ n : ℕ, P (n + 1) ≤
      Clopens.wedge (mapClopenPartition h (P n)) (mapClopenPartition h.symm (P n))

theorem isHRefinedPartitionSeq_def (h : X ≃ₜ X)
    (P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)) :
    IsHRefinedPartitionSeq h P =
      (Clopens.IsRefinedPartitionSeq P ∧
        ∀ n : ℕ, P (n + 1) ≤
          Clopens.wedge (mapClopenPartition h (P n))
            (mapClopenPartition h.symm (P n))) := by rfl

@[simp, grind =] theorem isHRefinedPartitionSeq_iff {h : X ≃ₜ X}
    {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)} :
    IsHRefinedPartitionSeq h P ↔
      Clopens.IsRefinedPartitionSeq P ∧
        ∀ n : ℕ, P (n + 1) ≤
          Clopens.wedge (mapClopenPartition h (P n)) (mapClopenPartition h.symm (P n)) := by
  rw [isHRefinedPartitionSeq_def]

namespace IsHRefinedPartitionSeq

theorem toIsRefinedPartitionSeq {h : X ≃ₜ X}
    {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)}
    (hP : IsHRefinedPartitionSeq h P) : Clopens.IsRefinedPartitionSeq P :=
  (isHRefinedPartitionSeq_iff.mp hP).1

theorem le_wedge_map {h : X ≃ₜ X} {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)}
    (hP : IsHRefinedPartitionSeq h P) (n : ℕ) :
    P (n + 1) ≤ Clopens.wedge (mapClopenPartition h (P n)) (mapClopenPartition h.symm (P n)) :=
  (isHRefinedPartitionSeq_iff.mp hP).2 n

theorem le_map_self {h : X ≃ₜ X} {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)}
    (hP : IsHRefinedPartitionSeq h P) (n : ℕ) : P (n + 1) ≤ mapClopenPartition h (P n) :=
  (Clopens.le_wedge_iff.mp (hP.le_wedge_map n)).1

theorem le_map_symm {h : X ≃ₜ X} {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)}
    (hP : IsHRefinedPartitionSeq h P) (n : ℕ) : P (n + 1) ≤ mapClopenPartition h.symm (P n) :=
  (Clopens.le_wedge_iff.mp (hP.le_wedge_map n)).2

theorem le_map_zpow_neg_one_pow {h : X ≃ₜ X}
    {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)}
    (hP : IsHRefinedPartitionSeq h P) (n m : ℕ) :
    P (n + 1) ≤ mapClopenPartition (h ^ ((-1 : ℤ) ^ m)) (P n) := by
  rcases neg_one_pow_eq_or ℤ m with hm | hm
  · rw [hm, zpow_one]; exact hP.le_map_self n
  · rw [hm, zpow_neg_one]; exact hP.le_map_symm n

end IsHRefinedPartitionSeq

/-- Every homeomorphism `h : X ≃ₜ X` of a non-empty compact totally disconnected metric space admits
an `h`-refined sequence of clopen partitions. -/
theorem exists_isHRefinedPartitionSeq
    [CompactSpace X] [TotallyDisconnectedSpace X] (h : X ≃ₜ X) :
    ∃ P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X), IsHRefinedPartitionSeq h P := by
  obtain ⟨P', hP'⟩ := Clopens.exists_isRefinedPartitionSeq X
  let P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X) :=
    Nat.rec (P' 0) fun n Pn ↦ Clopens.wedge (P' (n + 1)) (Clopens.wedge Pn
      (Clopens.wedge (mapClopenPartition h Pn) (mapClopenPartition h.symm Pn)))
  have hle : ∀ n : ℕ, P n ≤ P' n | 0 => le_rfl | _ + 1 => Clopens.wedge_le_left _ _
  exact ⟨P, hP'.of_le
    (fun _ ↦ (Clopens.wedge_le_right _ _).trans (Clopens.wedge_le_left _ _)) hle,
    fun _ ↦ (Clopens.wedge_le_right _ _).trans (Clopens.wedge_le_right _ _)⟩

end HRefined

section BoolBenchmark

/-- Discrete `0-1` metric on `Bool` whose underlying topology is definitionally
`instTopologicalSpaceBool`. -/
@[expose, instance_reducible]
noncomputable def boolDiscreteMetric : MetricSpace Bool :=
  Topology.IsEmbedding.comapMetricSpace (fun b : Bool ↦ if b then (1 : ℝ) else 0)
    ⟨⟨TopologicalSpace.ext_iff.mpr fun s ↦ ⟨fun _ ↦ ⟨⋃ b ∈ s, Metric.ball (if b then 1 else 0) 0.5,
      isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball, by
        ext x; simp only [mem_preimage, mem_iUnion, Metric.mem_ball]
        refine ⟨fun ⟨b, hbs, hd⟩ ↦ ?_, fun hxs ↦ ⟨x, hxs, by norm_num⟩⟩
        have hxb : x = b := by
          cases x <;> cases b <;> first | rfl | (simp [Real.dist_eq] at hd; norm_num at hd)
        exact hxb ▸ hbs⟩,
      fun _ ↦ isOpen_discrete s⟩⟩,
    fun a b h ↦ by cases a <;> cases b <;> first | rfl | norm_num at h⟩

/-- The bit-flip involution `b ↦ !b` on `Bool` as a self-homeomorphism. -/
def boolNotHomeomorph : Bool ≃ₜ Bool where
  toFun := not
  invFun := not
  left_inv := Bool.not_not
  right_inv := Bool.not_not
  continuous_toFun := continuous_bot
  continuous_invFun := continuous_bot

/-- Concrete non-degenerate sanity check on `Bool`: under `boolDiscreteMetric` and
`boolNotHomeomorph`, the explicit two-block discrete clopen partition `{{false}, {true}}` has
cardinality `2` and yields a constant `h`-refined partition sequence. -/
theorem exists_two_part_isRefinedPartitionSeq_boolNot :
    let _ : MetricSpace Bool := boolDiscreteMetric
    ∃ P : Finpartition (⊤ : TopologicalSpace.Clopens Bool),
      #P.parts = 2 ∧ boolNotHomeomorph ≠ Homeomorph.refl Bool ∧
        IsHRefinedPartitionSeq boolNotHomeomorph (fun _ : ℕ ↦ P) := by
  let _ : MetricSpace Bool := boolDiscreteMetric
  let cF : TopologicalSpace.Clopens Bool := ⟨{false}, isClopen_discrete _⟩
  let cT : TopologicalSpace.Clopens Bool := ⟨{true}, isClopen_discrete _⟩
  have hcFc : cFᶜ = cT := by ext b; cases b <;> simp [cF, cT]
  have hne : cF ≠ cT := fun h ↦ by have : false ∈ (cT : Set Bool) := h ▸ rfl; simp [cT] at this
  have hcF_bot : cF ≠ ⊥ := fun h ↦ by
    have : false ∈ (⊥ : TopologicalSpace.Clopens Bool) := h ▸ rfl; exact this
  have hcT_bot : cT ≠ ⊥ := fun h ↦ by
    have : true ∈ (⊥ : TopologicalSpace.Clopens Bool) := h ▸ rfl; exact this
  let P : Finpartition (⊤ : TopologicalSpace.Clopens Bool) := Clopens.binaryPartition cF
  have hparts : P.parts =
      by classical exact ({cF, cT} : Finset (TopologicalSpace.Clopens Bool)) := by
    classical
    simp only [P, Clopens.parts_binaryPartition, hcFc]
    exact Finset.erase_eq_of_notMem (by simp [hcF_bot.symm, hcT_bot.symm])
  have hmem : ∀ Z ∈ P.parts, Z = cF ∨ Z = cT := fun Z hZ ↦ by classical simpa [hparts] using hZ
  have hcard : #P.parts = 2 := by classical rw [hparts]; exact Finset.card_pair hne
  have hflip_ne : boolNotHomeomorph ≠ Homeomorph.refl Bool :=
    fun h ↦ Bool.noConfusion (DFunLike.congr_fun h false)
  have hdiam0 : Clopens.maxBlockDiam P = 0 := by
    refine le_antisymm ?_ (Clopens.maxBlockDiam_nonneg P)
    rw [Clopens.maxBlockDiam_def]
    refine Finset.sup'_le _ _ fun Z hZ ↦ ?_
    rcases hmem Z hZ with rfl | rfl <;> simp [cF, cT]
  have hbotP : ∀ Q : Finpartition (⊤ : TopologicalSpace.Clopens Bool), P ≤ Q := fun Q Z hZ ↦ by
    rcases hmem Z hZ with rfl | rfl
    · exact ⟨Clopens.partOf Q false, Clopens.partOf_mem_parts Q false,
        singleton_subset_iff.mpr (Clopens.mem_partOf Q false)⟩
    · exact ⟨Clopens.partOf Q true, Clopens.partOf_mem_parts Q true,
        singleton_subset_iff.mpr (Clopens.mem_partOf Q true)⟩
  refine ⟨P, hcard, hflip_ne, ⟨fun _ ↦ le_rfl, ?_, by simp [hdiam0]⟩, fun _ ↦ hbotP _⟩
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ _ ↦ isOpen_discrete _) fun b V hbV _ ↦ ?_
  cases b
  · exact ⟨{false}, mem_iUnion.mpr ⟨0, cF, by classical rw [hparts]; simp, rfl⟩,
      rfl, singleton_subset_iff.mpr hbV⟩
  · exact ⟨{true}, mem_iUnion.mpr ⟨0, cT, by classical rw [hparts]; simp, rfl⟩,
      rfl, singleton_subset_iff.mpr hbV⟩

end BoolBenchmark
end Papers.arxiv_2603_14540
