module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Bilal Ahmad Rather, "The NF-operator and the NF-Numbers of Simplicial Complexes",
   arXiv:2605.30781 (v1), https://arxiv.org/abs/2605.30781. Original paper copyright (c) 2026
   Bilal Ahmad Rather, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   licensor is implied. See README.md. -/

public import PaperLib.RingTheory.StanleyReisner.Defs
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal
public import PaperLib.RingTheory.StanleyReisner.FVector
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Function.Iterate

/-!
# Foundations of the NF-Operator and NF-Numbers of Simplicial Complexes

This module develops the foundational theory of the NF-operator $\delta_{\mathcal{NF}}$ and the
NF-number of finite simplicial complexes on `LowerSet (Finset V)` without `[DecidableEq]` binders:

1. **Facets, generator presentations, relabeling, and complex isomorphisms**:
   `Papers.«arxiv-2605.30781».IsFinsetFacet`, `Papers.«arxiv-2605.30781».facetFinset`,
   `Papers.«arxiv-2605.30781».ofGenerators`,
   `Papers.«arxiv-2605.30781».mapEquiv`, `Papers.«arxiv-2605.30781».ComplexIso`, and
   `Papers.«arxiv-2605.30781».IsComplexIso`.
2. **Facet ideals, Stanley–Reisner complexes, and the NF-operator**:
   `Papers.«arxiv-2605.30781».facetIdeal`, `Papers.«arxiv-2605.30781».srComplex`,
   `Papers.«arxiv-2605.30781».nfComplexOfRing`,
   `Papers.«arxiv-2605.30781».nfOperator`,
   `Papers.«arxiv-2605.30781».nfComplexOfRing_eq_nfOperator`, and
   `Papers.«arxiv-2605.30781».nfComplexOfField_eq_nfOperator`.
3. **Simplicial vertex covers, periodicity, equivariance, Alexander conjugacy, and dimension**:
   `Papers.«arxiv-2605.30781».IsComplexCover`, `Papers.«arxiv-2605.30781».IsMinComplexCover`,
   `Papers.«arxiv-2605.30781».minCoverFinset`,
   `Papers.«arxiv-2605.30781».facetIdeal_eq_iInf_coordVarIdeal`,
   `Papers.«arxiv-2605.30781».facetFinset_nfOperator`,
   `Papers.«arxiv-2605.30781».finsetAlexanderDual`,
   `Papers.«arxiv-2605.30781».nfOperator_bijective`,
   `Papers.«arxiv-2605.30781».nfNumber`, `Papers.«arxiv-2605.30781».labeledNFPeriod`,
   `Papers.«arxiv-2605.30781».mapEquiv_nfOperator`,
   `Papers.«arxiv-2605.30781».IsSubgroupInvariant`, `Papers.«arxiv-2605.30781».complexDim`,
   `Papers.«arxiv-2605.30781».coverNumber`, and
   `Papers.«arxiv-2605.30781».complexDim_nfOperator`.
4. **Graphs as $1$-dimensional simplicial complexes, cliques $K_r$, and the path $P_4$**:
   `Papers.«arxiv-2605.30781».IsDominatingSet`, `Papers.«arxiv-2605.30781».dominationNumber`,
   `Papers.«arxiv-2605.30781».graphCoverNumber`, `Papers.«arxiv-2605.30781».edgeComplex`,
   `Papers.«arxiv-2605.30781».isMinimalVertexCover_completeGraph_iff`,
   `Papers.«arxiv-2605.30781».pathFourGraph`,
   `Papers.«arxiv-2605.30781».nfNumber_pathFourGraph`, and
   `Papers.«arxiv-2605.30781».labeledNFPeriod_pathFourGraph`.

## Main declarations

- `Papers.«arxiv-2605.30781».IsFinsetFacet`, `Papers.«arxiv-2605.30781».facetFinset`,
  `Papers.«arxiv-2605.30781».ofGenerators`,
  `Papers.«arxiv-2605.30781».mapEquiv`, `Papers.«arxiv-2605.30781».ComplexIso`,
  `Papers.«arxiv-2605.30781».IsComplexIso`.
- `Papers.«arxiv-2605.30781».facetIdeal`, `Papers.«arxiv-2605.30781».srComplex`,
  `Papers.«arxiv-2605.30781».nfComplexOfRing`,
  `Papers.«arxiv-2605.30781».nfOperator`, `Papers.«arxiv-2605.30781».nfComplexOfRing_eq_nfOperator`,
  `Papers.«arxiv-2605.30781».nfComplexOfField_eq_nfOperator`.
- `Papers.«arxiv-2605.30781».IsComplexCover`, `Papers.«arxiv-2605.30781».IsMinComplexCover`,
  `Papers.«arxiv-2605.30781».minCoverFinset`,
  `Papers.«arxiv-2605.30781».facetIdeal_eq_iInf_coordVarIdeal`,
  `Papers.«arxiv-2605.30781».facetFinset_nfOperator`,
  `Papers.«arxiv-2605.30781».finsetAlexanderDual`, `Papers.«arxiv-2605.30781».nfOperator_injective`,
  `Papers.«arxiv-2605.30781».nfOperator_bijective`,
  `Papers.«arxiv-2605.30781».exists_pos_iterate_nfOperator_eq`,
  `Papers.«arxiv-2605.30781».nfNumber`, `Papers.«arxiv-2605.30781».labeledNFPeriod`,
  `Papers.«arxiv-2605.30781».mapEquiv_nfOperator`,
  `Papers.«arxiv-2605.30781».IsSubgroupInvariant`,
  `Papers.«arxiv-2605.30781».nfNumber_finsetAlexanderDual`,
  `Papers.«arxiv-2605.30781».complexDim`, `Papers.«arxiv-2605.30781».coverNumber`,
  `Papers.«arxiv-2605.30781».complexDim_nfOperator`.
- `Papers.«arxiv-2605.30781».IsDominatingSet`, `Papers.«arxiv-2605.30781».dominationNumber`,
  `Papers.«arxiv-2605.30781».graphCoverNumber`,
  `Papers.«arxiv-2605.30781».edgeComplex`, `Papers.«arxiv-2605.30781».isComplexIso_edgeComplex_iff`,
  `Papers.«arxiv-2605.30781».mem_minCoverFinset_edgeComplex_iff`,
  `Papers.«arxiv-2605.30781».not_isComplexIso_edgeComplex_of_two_le_complexDim`,
  `Papers.«arxiv-2605.30781».isMinimalVertexCover_completeGraph_iff`,
  `Papers.«arxiv-2605.30781».card_of_isMinimalVertexCover_completeGraph`,
  `Papers.«arxiv-2605.30781».pathFourGraph`, `Papers.«arxiv-2605.30781».nfNumber_pathFourGraph`,
  `Papers.«arxiv-2605.30781».labeledNFPeriod_pathFourGraph`.

## Source correspondence

Source file: `Nf_number_of_simplicial_complex.tex`.

- Section 1, lines 92–112: `Papers.«arxiv-2605.30781».IsFinsetFacet`,
  `Papers.«arxiv-2605.30781».facetFinset`,
  `Papers.«arxiv-2605.30781».ComplexIso`, `Papers.«arxiv-2605.30781».IsComplexIso`,
  `Papers.«arxiv-2605.30781».facetIdeal`,
  `Papers.«arxiv-2605.30781».srComplex`, `Papers.«arxiv-2605.30781».nfComplexOfRing`,
  `Papers.«arxiv-2605.30781».nfOperator`,
  `Papers.«arxiv-2605.30781».nfNumber`, `Papers.«arxiv-2605.30781».IsDominatingSet`,
  `Papers.«arxiv-2605.30781».dominationNumber`,
  `Papers.«arxiv-2605.30781».graphCoverNumber`.
- `\label{section 2}`, Lemma 2.1 (lines 120–127): `Papers.«arxiv-2605.30781».nfOperator_injective`,
  `Papers.«arxiv-2605.30781».nfOperator_bijective`,
  `Papers.«arxiv-2605.30781».exists_pos_iterate_nfOperator_eq`,
  `Papers.«arxiv-2605.30781».exists_pos_iterate_isComplexIso`.
- `\label{lem:facets-complements}` (Lemma 2.2, lines 136–150) and line 146:
  `Papers.«arxiv-2605.30781».facetIdeal_eq_iInf_coordVarIdeal`,
  `Papers.«arxiv-2605.30781».facetFinset_nfOperator`,
  `Papers.«arxiv-2605.30781».mem_facetFinset_nfOperator_iff`.
- Section 2, line 153 and `\label{lem:equivariance}` (Lemma 4.4, lines 622–627):
  `Papers.«arxiv-2605.30781».mapEquiv_nfOperator`,
  `Papers.«arxiv-2605.30781».mapEquiv_iterate_nfOperator`,
  `Papers.«arxiv-2605.30781».isComplexIso_nfOperator_iff`,
  `Papers.«arxiv-2605.30781».isComplexIso_iterate_nfOperator_iff`,
  `Papers.«arxiv-2605.30781».nfNumber_eq_of_isComplexIso`,
  `Papers.«arxiv-2605.30781».IsSubgroupInvariant`,
  `Papers.«arxiv-2605.30781».IsSubgroupInvariant.nfOperator`,
  `Papers.«arxiv-2605.30781».IsSubgroupInvariant.iterate_nfOperator`.
- `\label{prop:dim}` (Proposition 2.3, lines 157–165): `Papers.«arxiv-2605.30781».complexDim`,
  `Papers.«arxiv-2605.30781».coverNumber`, `Papers.«arxiv-2605.30781».complexDim_nfOperator`.
- `\label{section 3}` (lines 170–175) and Lemma 3.1 (lines 239–241):
  `Papers.«arxiv-2605.30781».edgeComplex`,
  `Papers.«arxiv-2605.30781».isComplexCover_edgeComplex_iff`,
  `Papers.«arxiv-2605.30781».mem_minCoverFinset_edgeComplex_iff`,
  `Papers.«arxiv-2605.30781».isMinimalVertexCover_completeGraph_iff`,
  `Papers.«arxiv-2605.30781».card_of_isMinimalVertexCover_completeGraph`.
- Section 3, line 457 and Section 6, line 1384: `Papers.«arxiv-2605.30781».pathFourGraph`,
  `Papers.«arxiv-2605.30781».nfNumber_pathFourGraph`,
  `Papers.«arxiv-2605.30781».labeledNFPeriod_pathFourGraph`.
-/

public section

namespace Papers.arxiv_2605_30781

attribute [local instance 10] Classical.propDecidable

/-! ### 1. Facets, Generator Presentation, Relabeling, and Complex Isomorphism -/

section FacetsAndGenerators
variable {U V W : Type*}

/-- `F : Finset V` is a facet of `Δ : LowerSet (Finset V)` if it is inclusion-maximal in `Δ`. -/
def IsFinsetFacet (Δ : LowerSet (Finset V)) (F : Finset V) : Prop := Maximal (· ∈ Δ) F
/-- Definitional formula for `Papers.«arxiv-2605.30781».IsFinsetFacet`. -/
lemma isFinsetFacet_def (Δ : LowerSet (Finset V)) (F : Finset V) :
    IsFinsetFacet Δ F = Maximal (· ∈ Δ) F := (rfl)
/-- `IsFinsetFacet Δ F` holds iff `F ∈ Δ` and every `G ∈ Δ` with `F ⊆ G` satisfies `G ⊆ F`. -/
@[simp, grind =] lemma isFinsetFacet_iff {Δ : LowerSet (Finset V)} {F : Finset V} :
    IsFinsetFacet Δ F ↔ F ∈ Δ ∧ ∀ ⦃G : Finset V⦄, G ∈ Δ → F ⊆ G → G ⊆ F := Iff.rfl
/-- `IsFinsetFacet Δ F` holds iff `F ∈ Δ` and every `G ∈ Δ` with `F ⊆ G` equals `F`. -/
lemma isFinsetFacet_iff_eq {Δ : LowerSet (Finset V)} {F : Finset V} :
    IsFinsetFacet Δ F ↔ F ∈ Δ ∧ ∀ ⦃G : Finset V⦄, G ∈ Δ → F ⊆ G → G = F :=
  ⟨fun ⟨hF, hmax⟩ ↦ ⟨hF, fun _ hG hFG ↦ Finset.Subset.antisymm (hmax hG hFG) hFG⟩,
    fun ⟨hF, hmax⟩ ↦ ⟨hF, fun _ hG hFG ↦ (hmax hG hFG).subset⟩⟩

/-- Bridge between `IsFinsetFacet Δ F` and `Δ.toSetLowerSet.IsFacet (F : Set V)`. -/
theorem isFinsetFacet_iff_isFacet_toSetLowerSet {Δ : LowerSet (Finset V)} {F : Finset V} :
    IsFinsetFacet Δ F ↔ Δ.toSetLowerSet.IsFacet (F : Set V) := by
  rw [isFinsetFacet_iff, LowerSet.isFacet_iff, LowerSet.mem_toSetLowerSet_coe]
  refine and_congr_right fun _ ↦ ⟨fun hmax T hT hFT x hxT ↦ ?_, fun hmax G hG hFG ↦ ?_⟩
  · have hins : insert x F ∈ Δ := LowerSet.mem_toSetLowerSet.mp hT
      (by rw [Finset.coe_insert]; exact Set.insert_subset hxT hFT)
    exact Finset.mem_coe.mpr (hmax hins (Finset.subset_insert x F) (Finset.mem_insert_self x F))
  · exact Finset.coe_subset.mp
      (hmax (LowerSet.mem_toSetLowerSet_coe.mpr hG) (Finset.coe_subset.mpr hFG))

/-- Finite set `ℱ(Δ)` of all facets (inclusion-maximal faces) of `Δ : LowerSet (Finset V)`. -/
noncomputable def facetFinset [Fintype V] (Δ : LowerSet (Finset V)) : Finset (Finset V) :=
  Finset.univ.filter (IsFinsetFacet Δ)
/-- Definitional formula for `Papers.«arxiv-2605.30781».facetFinset`. -/
lemma facetFinset_def [Fintype V] (Δ : LowerSet (Finset V)) :
    facetFinset Δ = Finset.univ.filter (IsFinsetFacet Δ) := (rfl)
/-- Membership in `facetFinset Δ` is equivalent to `IsFinsetFacet Δ F`. -/
@[simp, grind =] lemma mem_facetFinset_iff [Fintype V] {Δ : LowerSet (Finset V)} {F : Finset V} :
    F ∈ facetFinset Δ ↔ IsFinsetFacet Δ F := by simp [facetFinset_def]

/-- Every face `G ∈ Δ` on a finite vertex type is contained in some facet `F ∈ facetFinset Δ`. -/
theorem exists_subset_mem_facetFinset [Fintype V] {Δ : LowerSet (Finset V)} {G : Finset V}
    (hG : G ∈ Δ) : ∃ F ∈ facetFinset Δ, G ⊆ F := by
  obtain ⟨M, hGM, hM⟩ := LowerSet.exists_subset_isFacet (LowerSet.mem_toSetLowerSet_coe.mpr hG)
  refine ⟨M.toFinset, mem_facetFinset_iff.mpr ?_, by rwa [← Finset.coe_subset, Set.coe_toFinset]⟩
  rwa [isFinsetFacet_iff_isFacet_toSetLowerSet, Set.coe_toFinset]

/-- On a finite vertex type, `G ∈ Δ` iff `G` is contained in some facet of `Δ`. -/
theorem mem_iff_exists_subset_facetFinset [Fintype V] {Δ : LowerSet (Finset V)} {G : Finset V} :
    G ∈ Δ ↔ ∃ F ∈ facetFinset Δ, G ⊆ F :=
  ⟨exists_subset_mem_facetFinset, fun ⟨_, hF, hGF⟩ ↦ Δ.lower hGF (mem_facetFinset_iff.mp hF).1⟩

/-- The facets of `Δ` form an antichain under inclusion `⊆`. -/
theorem isAntichain_facetFinset [Fintype V] (Δ : LowerSet (Finset V)) :
    IsAntichain (· ⊆ ·) (facetFinset Δ : Set (Finset V)) := fun F hF G hG hne hFG ↦ by
  rw [Finset.mem_coe, mem_facetFinset_iff, isFinsetFacet_iff_eq] at hF hG
  exact hne (hF.2 hG.1 hFG).symm

/-- Two finite simplicial complexes are equal iff they have the same facet set. -/
@[simp, grind =] theorem facetFinset_inj [Fintype V] {Δ₁ Δ₂ : LowerSet (Finset V)} :
    facetFinset Δ₁ = facetFinset Δ₂ ↔ Δ₁ = Δ₂ :=
  ⟨fun h ↦ SetLike.ext fun _ ↦ by
    rw [mem_iff_exists_subset_facetFinset, mem_iff_exists_subset_facetFinset, h],
    fun h ↦ h ▸ rfl⟩
/-- The empty simplicial complex `⊥` has no facets. -/
@[simp] theorem facetFinset_bot [Fintype V] : facetFinset (⊥ : LowerSet (Finset V)) = ∅ := by
  ext F; simp [IsFinsetFacet]
/-- The full simplex `⊤` has `Finset.univ` as its unique facet. -/
@[simp] theorem facetFinset_top [Fintype V] :
    facetFinset (⊤ : LowerSet (Finset V)) = {Finset.univ} := by
  ext F; rw [mem_facetFinset_iff, isFinsetFacet_iff_eq, Finset.mem_singleton]
  exact ⟨fun ⟨_, hmax⟩ ↦ (hmax LowerSet.mem_top (Finset.subset_univ F)).symm, fun h ↦ h ▸
    ⟨LowerSet.mem_top, fun G _ hUG ↦ Finset.Subset.antisymm (Finset.subset_univ G) hUG⟩⟩

/-- Downward-closed simplicial complex generated by a collection `S : Set (Finset V)` of faces. -/
def ofGenerators (S : Set (Finset V)) : LowerSet (Finset V) :=
  ⟨{F : Finset V | ∃ G ∈ S, F ⊆ G}, fun _ _ hFG ⟨H, hHS, hGH⟩ ↦ ⟨H, hHS, hFG.trans hGH⟩⟩
/-- Definitional formula for `Papers.«arxiv-2605.30781».ofGenerators`. -/
lemma ofGenerators_def (S : Set (Finset V)) :
    ofGenerators S =
      ⟨{F : Finset V | ∃ G ∈ S, F ⊆ G},
        fun _ _ hFG ⟨H, hHS, hGH⟩ ↦ ⟨H, hHS, hFG.trans hGH⟩⟩ := (rfl)
/-- Membership in `ofGenerators S`: `F ∈ ofGenerators S` iff `F ⊆ G` for some `G ∈ S`. -/
@[simp, grind =] lemma mem_ofGenerators_iff {S : Set (Finset V)} {F : Finset V} :
    F ∈ ofGenerators S ↔ ∃ G ∈ S, F ⊆ G := Iff.rfl
/-- Every finite simplicial complex equals the downward closure of its facet set. -/
@[simp] theorem ofGenerators_facetFinset [Fintype V] (Δ : LowerSet (Finset V)) :
    ofGenerators (facetFinset Δ : Set (Finset V)) = Δ :=
  SetLike.ext fun _ ↦ by simpa [mem_ofGenerators_iff] using mem_iff_exists_subset_facetFinset.symm

/-- If `S : Finset (Finset V)` is an antichain under `⊆`, the facets of `ofGenerators S` are `S`. -/
theorem facetFinset_ofGenerators_of_isAntichain [Fintype V] {S : Finset (Finset V)}
    (hS : IsAntichain (· ⊆ ·) (S : Set (Finset V))) :
    facetFinset (ofGenerators (S : Set (Finset V))) = S := by
  ext F; rw [mem_facetFinset_iff, isFinsetFacet_iff_eq]
  refine ⟨fun ⟨⟨G, hGS, hFG⟩, hmax⟩ ↦
    hmax ⟨G, hGS, Finset.Subset.rfl⟩ hFG ▸ Finset.mem_coe.mp hGS, fun hFS ↦ ?_⟩
  refine ⟨⟨F, hFS, Finset.Subset.rfl⟩, fun G ⟨H, hHS, hGH⟩ hFG ↦ ?_⟩
  by_cases hFH : F = H
  · exact Finset.Subset.antisymm (hFH ▸ hGH) hFG
  · exact (hS hFS hHS hFH (hFG.trans hGH)).elim

/-- Relabels `Δ : LowerSet (Finset V)` along a vertex equivalence `e : V ≃ W`. -/
def mapEquiv (e : V ≃ W) (Δ : LowerSet (Finset V)) : LowerSet (Finset W) :=
  ⟨{F : Finset W | F.map e.symm.toEmbedding ∈ Δ},
    fun _ _ hFG hG ↦ Δ.lower (Finset.map_subset_map.mpr hFG) hG⟩
/-- Definitional formula for `Papers.«arxiv-2605.30781».mapEquiv`. -/
lemma mapEquiv_def (e : V ≃ W) (Δ : LowerSet (Finset V)) :
    mapEquiv e Δ =
      ⟨{F : Finset W | F.map e.symm.toEmbedding ∈ Δ},
        fun _ _ hFG hG ↦ Δ.lower (Finset.map_subset_map.mpr hFG) hG⟩ := (rfl)
/-- Membership in `mapEquiv e Δ`: `F ∈ mapEquiv e Δ` iff `F.map e.symm.toEmbedding ∈ Δ`. -/
@[simp, grind =] lemma mem_mapEquiv_iff {e : V ≃ W} {Δ : LowerSet (Finset V)} {F : Finset W} :
    F ∈ mapEquiv e Δ ↔ F.map e.symm.toEmbedding ∈ Δ := Iff.rfl
/-- Forward face image criterion: `F.map e.toEmbedding ∈ mapEquiv e Δ` iff `F ∈ Δ`. -/
theorem mem_mapEquiv_map_iff {e : V ≃ W} {Δ : LowerSet (Finset V)} {F : Finset V} :
    F.map e.toEmbedding ∈ mapEquiv e Δ ↔ F ∈ Δ := by
  rw [mem_mapEquiv_iff, Finset.map_map]
  have hid : e.toEmbedding.trans e.symm.toEmbedding = Function.Embedding.refl V := by ext x; simp
  rw [hid, Finset.map_refl]
/-- Relabeling along `Equiv.refl V` is the identity on `LowerSet (Finset V)`. -/
@[simp] theorem mapEquiv_refl (Δ : LowerSet (Finset V)) : mapEquiv (Equiv.refl V) Δ = Δ :=
  SetLike.ext fun _ ↦ by simp [Equiv.refl_symm]
/-- Relabeling along `e₁.trans e₂` applies `mapEquiv e₁` followed by `mapEquiv e₂`. -/
theorem mapEquiv_trans (e₁ : U ≃ V) (e₂ : V ≃ W) (Δ : LowerSet (Finset U)) :
    mapEquiv (e₁.trans e₂) Δ = mapEquiv e₂ (mapEquiv e₁ Δ) :=
  SetLike.ext fun _ ↦ by
    rw [mem_mapEquiv_iff, mem_mapEquiv_iff, mem_mapEquiv_iff, Finset.map_map]; rfl
/-- Relabeling along `e` followed by `e.symm` recovers `Δ`. -/
@[simp] theorem mapEquiv_symm_apply (e : V ≃ W) (Δ : LowerSet (Finset V)) :
    mapEquiv e.symm (mapEquiv e Δ) = Δ := by
  rw [← mapEquiv_trans, Equiv.self_trans_symm, mapEquiv_refl]
/-- Relabeling along `e.symm` followed by `e` recovers `Γ`. -/
@[simp] theorem mapEquiv_apply_symm (e : V ≃ W) (Γ : LowerSet (Finset W)) :
    mapEquiv e (mapEquiv e.symm Γ) = Γ := by
  rw [← mapEquiv_trans, Equiv.symm_trans_self, mapEquiv_refl]

private lemma isFinsetFacet_mapEquiv_iff {e : V ≃ W} {Δ : LowerSet (Finset V)} {F : Finset W} :
    IsFinsetFacet (mapEquiv e Δ) F ↔ IsFinsetFacet Δ (F.map e.symm.toEmbedding) := by
  rw [isFinsetFacet_iff, isFinsetFacet_iff, mem_mapEquiv_iff]
  refine and_congr_right fun _ ↦ ⟨fun hmax G hG hFG ↦ ?_, fun hmax G hG hFG ↦ ?_⟩
  · have hsub : F ⊆ G.map e.toEmbedding := fun x hx ↦
      Finset.mem_map_equiv.mpr (hFG (Finset.mem_map_of_mem e.symm.toEmbedding hx))
    intro y hy
    simpa using Finset.mem_map_of_mem e.symm.toEmbedding
      (hmax (mem_mapEquiv_map_iff.mpr hG) hsub (Finset.mem_map_of_mem e.toEmbedding hy))
  · exact Finset.map_subset_map.mp (hmax (mem_mapEquiv_iff.mp hG) (Finset.map_subset_map.mpr hFG))

/-- Relabeling along `e : V ≃ W` maps facets of `Δ` bijectively to facets of `mapEquiv e Δ`. -/
theorem facetFinset_mapEquiv [Fintype V] [Fintype W] (e : V ≃ W) (Δ : LowerSet (Finset V)) :
    facetFinset (mapEquiv e Δ) =
      (facetFinset Δ).map ⟨fun F ↦ F.map e.toEmbedding, Finset.map_injective e.toEmbedding⟩ := by
  ext F; rw [mem_facetFinset_iff, isFinsetFacet_mapEquiv_iff, Finset.mem_map]
  refine ⟨fun h ↦ ⟨F.map e.symm.toEmbedding, mem_facetFinset_iff.mpr h, ?_⟩, ?_⟩
  · ext x; simp [Finset.mem_map_equiv]
  · rintro ⟨G, hG, rfl⟩
    have hid : (G.map e.toEmbedding).map e.symm.toEmbedding = G := by
      ext x; simp [Finset.mem_map_equiv]
    simpa [hid] using mem_facetFinset_iff.mp hG

/-- Explicit isomorphism between simplicial complexes `Δ` on `V` and `Γ` on `W`. -/
@[ext] structure ComplexIso (Δ : LowerSet (Finset V)) (Γ : LowerSet (Finset W)) where
  /-- Underlying bijection between the vertex types `V` and `W`. -/
  toEquiv : V ≃ W
  /-- Proof that relabeling `Δ` along `toEquiv` yields `Γ`. -/
  mapEquiv_eq : mapEquiv toEquiv Δ = Γ

/-- Under `φ : ComplexIso Δ Γ`, `F ∈ Δ` iff `F.map φ.toEquiv.toEmbedding ∈ Γ`. -/
theorem ComplexIso.mem_map_iff {Δ : LowerSet (Finset V)} {Γ : LowerSet (Finset W)}
    (φ : ComplexIso Δ Γ) (F : Finset V) :
    F ∈ Δ ↔ F.map φ.toEquiv.toEmbedding ∈ Γ := by
  rcases φ with ⟨e, rfl⟩; exact mem_mapEquiv_map_iff.symm
/-- Identity isomorphism of a simplicial complex `Δ`. -/
def ComplexIso.refl (Δ : LowerSet (Finset V)) : ComplexIso Δ Δ := ⟨Equiv.refl V, mapEquiv_refl Δ⟩
/-- Inverse isomorphism of `φ : ComplexIso Δ Γ`. -/
def ComplexIso.symm {Δ : LowerSet (Finset V)} {Γ : LowerSet (Finset W)}
    (φ : ComplexIso Δ Γ) : ComplexIso Γ Δ :=
  ⟨φ.toEquiv.symm, by rcases φ with ⟨e, rfl⟩; exact mapEquiv_symm_apply e Δ⟩
/-- Composition of simplicial complex isomorphisms `ComplexIso Δ Γ` and `ComplexIso Γ Λ`. -/
def ComplexIso.trans {Δ : LowerSet (Finset U)} {Γ : LowerSet (Finset V)} {Λ : LowerSet (Finset W)}
    (φ : ComplexIso Δ Γ) (ψ : ComplexIso Γ Λ) : ComplexIso Δ Λ :=
  ⟨φ.toEquiv.trans ψ.toEquiv, by rw [mapEquiv_trans, φ.mapEquiv_eq, ψ.mapEquiv_eq]⟩

/-- Proposition asserting that two simplicial complexes `Δ` and `Γ` are isomorphic (`Δ ≅ Γ`). -/
def IsComplexIso (Δ : LowerSet (Finset V)) (Γ : LowerSet (Finset W)) : Prop :=
  Nonempty (ComplexIso Δ Γ)
/-- Definitional formula for `Papers.«arxiv-2605.30781».IsComplexIso`. -/
lemma isComplexIso_def (Δ : LowerSet (Finset V)) (Γ : LowerSet (Finset W)) :
    IsComplexIso Δ Γ = Nonempty (ComplexIso Δ Γ) := (rfl)
/-- `IsComplexIso Δ Γ` holds iff there exists `e : V ≃ W` with `mapEquiv e Δ = Γ`. -/
theorem isComplexIso_iff {Δ : LowerSet (Finset V)} {Γ : LowerSet (Finset W)} :
    IsComplexIso Δ Γ ↔ ∃ e : V ≃ W, mapEquiv e Δ = Γ :=
  ⟨fun ⟨φ⟩ ↦ ⟨φ.toEquiv, φ.mapEquiv_eq⟩, fun ⟨e, he⟩ ↦ ⟨⟨e, he⟩⟩⟩
/-- Isomorphism of simplicial complexes is reflexive. -/
@[simp] theorem isComplexIso_refl (Δ : LowerSet (Finset V)) : IsComplexIso Δ Δ :=
  ⟨ComplexIso.refl Δ⟩
/-- Isomorphism of simplicial complexes is symmetric. -/
theorem IsComplexIso.symm {Δ : LowerSet (Finset V)} {Γ : LowerSet (Finset W)}
    (h : IsComplexIso Δ Γ) : IsComplexIso Γ Δ := let ⟨φ⟩ := h; ⟨φ.symm⟩
/-- Isomorphism of simplicial complexes is transitive. -/
theorem IsComplexIso.trans {Δ : LowerSet (Finset U)} {Γ : LowerSet (Finset V)}
    {Λ : LowerSet (Finset W)} (h₁ : IsComplexIso Δ Γ) (h₂ : IsComplexIso Γ Λ) :
    IsComplexIso Δ Λ := let ⟨φ⟩ := h₁; let ⟨ψ⟩ := h₂; ⟨φ.trans ψ⟩

end FacetsAndGenerators

/-! ### 2. Facet Ideal, Stanley–Reisner Complex, and NF-Operator -/

section FacetIdealAndNFOperator
variable {V : Type*}

/-- Facet ideal `I_ℱ(Δ)` in `MvPolynomial V R`, generated by the squarefree monomials of facets. -/
noncomputable def facetIdeal (R : Type*) [CommSemiring R] [Fintype V]
    (Δ : LowerSet (Finset V)) : Ideal (MvPolynomial V R) :=
  Ideal.span ((MvPolynomial.squarefreeMonomial R) '' (facetFinset Δ : Set (Finset V)))
/-- Definitional formula for `Papers.«arxiv-2605.30781».facetIdeal`. -/
lemma facetIdeal_def (R : Type*) [CommSemiring R] [Fintype V] (Δ : LowerSet (Finset V)) :
    facetIdeal R Δ =
      Ideal.span ((MvPolynomial.squarefreeMonomial R) '' (facetFinset Δ : Set (Finset V))) := (rfl)
/-- For every commutative semiring `R`, `facetIdeal R Δ` is a squarefree monomial ideal. -/
theorem isSquarefreeMonomialIdeal_facetIdeal (R : Type*) [CommSemiring R] [Fintype V]
    (Δ : LowerSet (Finset V)) : MvPolynomial.IsSquarefreeMonomialIdeal (facetIdeal R Δ) :=
  MvPolynomial.isSquarefreeMonomialIdeal_span_image _

/-- Over `[Nontrivial R]`, `squarefreeMonomial R G ∈ facetIdeal R Δ` iff `G` contains a facet. -/
@[simp, grind =] theorem squarefreeMonomial_mem_facetIdeal_iff {R : Type*} [CommSemiring R]
    [Nontrivial R] [Fintype V] {Δ : LowerSet (Finset V)} {G : Finset V} :
    MvPolynomial.squarefreeMonomial R G ∈ facetIdeal R Δ ↔ ∃ F ∈ facetFinset Δ, F ⊆ G := by
  refine ⟨fun hmem ↦ ?_, fun ⟨F, hF, hFG⟩ ↦ ?_⟩
  · have himg : MvPolynomial.squarefreeMonomial R '' (facetFinset Δ : Set (Finset V)) =
        (fun d ↦ MvPolynomial.monomial d (1 : R)) ''
          ((fun F : Finset V ↦ F.sum fun i ↦ Finsupp.single i 1) ''
            (facetFinset Δ : Set (Finset V))) := by
      ext p; simp [Set.mem_image, MvPolynomial.squarefreeMonomial_eq_monomial]
    rw [facetIdeal_def, himg, MvPolynomial.mem_ideal_span_monomial_image] at hmem
    have hsupp : (G.sum fun i ↦ Finsupp.single i (1 : ℕ)) ∈
        (MvPolynomial.squarefreeMonomial R G).support := by
      rw [MvPolynomial.support_squarefreeMonomial]; exact Finset.mem_singleton_self _
    obtain ⟨_, ⟨F, hF, rfl⟩, hle⟩ := hmem _ hsupp
    rw [MvPolynomial.finset_sum_single_one_le_iff, MvPolynomial.support_finset_sum_single_one,
      Finset.coe_subset] at hle
    exact ⟨F, Finset.mem_coe.mp hF, hle⟩
  · obtain ⟨q, hq⟩ := MvPolynomial.squarefreeMonomial_dvd_of_subset R hFG
    rw [facetIdeal_def, hq]; exact Ideal.mul_mem_right q _ (Ideal.subset_span ⟨F, hF, rfl⟩)

/-- Finite-subset Stanley–Reisner complex `Δ_𝒩(I)` of `I : Ideal (MvPolynomial V R)`. -/
def srComplex {R : Type*} [CommSemiring R] (I : Ideal (MvPolynomial V R)) : LowerSet (Finset V) :=
  (MvPolynomial.stanleyReisnerComplex I).ofSetLowerSet
/-- Definitional formula for `Papers.«arxiv-2605.30781».srComplex`. -/
lemma srComplex_def {R : Type*} [CommSemiring R] (I : Ideal (MvPolynomial V R)) :
    srComplex I = (MvPolynomial.stanleyReisnerComplex I).ofSetLowerSet := (rfl)
/-- Membership criterion for `srComplex I`: `F ∈ srComplex I` iff `squarefreeMonomial R F ∉ I`. -/
@[simp, grind =] theorem mem_srComplex_iff {R : Type*} [CommSemiring R]
    {I : Ideal (MvPolynomial V R)} {F : Finset V} :
    F ∈ srComplex I ↔ MvPolynomial.squarefreeMonomial R F ∉ I := by
  rw [srComplex_def, LowerSet.mem_ofSetLowerSet, MvPolynomial.coe_mem_stanleyReisnerComplex_iff]

/-- Algebraic NF-complex `Δ_𝒩(I_ℱ(Δ))` over a commutative semiring `R`. -/
noncomputable def nfComplexOfRing (R : Type*) [CommSemiring R] [Fintype V]
    (Δ : LowerSet (Finset V)) : LowerSet (Finset V) := srComplex (facetIdeal R Δ)
/-- Definitional formula for `Papers.«arxiv-2605.30781».nfComplexOfRing`. -/
lemma nfComplexOfRing_def (R : Type*) [CommSemiring R] [Fintype V] (Δ : LowerSet (Finset V)) :
    nfComplexOfRing R Δ = srComplex (facetIdeal R Δ) := (rfl)

/-- Combinatorial NF-operator `δ_NF(Δ)`, whose faces contain no facet of `Δ`. -/
noncomputable def nfOperator [Fintype V] (Δ : LowerSet (Finset V)) : LowerSet (Finset V) :=
  ⟨{G : Finset V | ∀ F ∈ facetFinset Δ, ¬ F ⊆ G},
    fun _ _ hGH hH F hF hFG ↦ hH F hF (hFG.trans hGH)⟩
/-- Definitional formula for `Papers.«arxiv-2605.30781».nfOperator`. -/
lemma nfOperator_def [Fintype V] (Δ : LowerSet (Finset V)) :
    nfOperator Δ =
      ⟨{G : Finset V | ∀ F ∈ facetFinset Δ, ¬ F ⊆ G},
        fun _ _ hGH hH F hF hFG ↦ hH F hF (hFG.trans hGH)⟩ := (rfl)
/-- Membership in `nfOperator Δ`: `G ∈ nfOperator Δ` iff no `F ∈ facetFinset Δ` satisfies `F ⊆ G`.
-/
@[simp, grind =] lemma mem_nfOperator_iff [Fintype V] {Δ : LowerSet (Finset V)} {G : Finset V} :
    G ∈ nfOperator Δ ↔ ∀ F ∈ facetFinset Δ, ¬ F ⊆ G := Iff.rfl

/-- Over `[Nontrivial R]`, `nfComplexOfRing R Δ` coincides with `nfOperator Δ`. -/
@[simp] theorem nfComplexOfRing_eq_nfOperator (R : Type*) [CommSemiring R] [Nontrivial R]
    [Fintype V] (Δ : LowerSet (Finset V)) : nfComplexOfRing R Δ = nfOperator Δ :=
  SetLike.ext fun G ↦ by
    rw [nfComplexOfRing_def, mem_srComplex_iff, squarefreeMonomial_mem_facetIdeal_iff,
      mem_nfOperator_iff]
    push Not; rfl

/-- Over any field `K`, the Stanley–Reisner complex of `facetIdeal K Δ` equals `nfOperator Δ`. -/
theorem nfComplexOfField_eq_nfOperator (K : Type*) [Field K] [Fintype V]
    (Δ : LowerSet (Finset V)) : nfComplexOfRing K Δ = nfOperator Δ :=
  nfComplexOfRing_eq_nfOperator K Δ

end FacetIdealAndNFOperator

/-! ### 3. Covers, Facet Complements, Periodicity, Equivariance, Duality, and Dimension -/

section CoversAndPeriodicity
variable {V W : Type*}

/-- `C : Finset V` is a vertex cover of `Δ` if `(C ∩ F).Nonempty` for every `F ∈ facetFinset Δ`. -/
def IsComplexCover [Fintype V] (Δ : LowerSet (Finset V)) (C : Finset V) : Prop :=
  ∀ F ∈ facetFinset Δ, (C ∩ F).Nonempty
/-- Definitional formula for `Papers.«arxiv-2605.30781».IsComplexCover`. -/
lemma isComplexCover_def [Fintype V] (Δ : LowerSet (Finset V)) (C : Finset V) :
    IsComplexCover Δ C = (∀ F ∈ facetFinset Δ, (C ∩ F).Nonempty) := (rfl)
/-- Unfolding `IsComplexCover Δ C`: every facet `F ∈ facetFinset Δ` meets `C`. -/
@[simp, grind =] lemma isComplexCover_iff [Fintype V] {Δ : LowerSet (Finset V)} {C : Finset V} :
    IsComplexCover Δ C ↔ ∀ F ∈ facetFinset Δ, (C ∩ F).Nonempty := Iff.rfl

/-- `G ∈ nfOperator Δ` iff `Finset.univ \ G` is a vertex cover of `Δ`. -/
theorem mem_nfOperator_iff_compl_isComplexCover [Fintype V] {Δ : LowerSet (Finset V)}
    {G : Finset V} : G ∈ nfOperator Δ ↔ IsComplexCover Δ (Finset.univ \ G) := by
  rw [mem_nfOperator_iff, isComplexCover_iff]; refine forall₂_congr fun F _ ↦ ?_
  rw [Finset.Nonempty]
  simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.subset_iff]
  push Not; exact exists_congr fun _ ↦ and_comm

/-- `Finset.univ \ C ∈ nfOperator Δ` iff `C` is a vertex cover of `Δ`. -/
theorem compl_mem_nfOperator_iff [Fintype V] {Δ : LowerSet (Finset V)} {C : Finset V} :
    Finset.univ \ C ∈ nfOperator Δ ↔ IsComplexCover Δ C := by
  rw [mem_nfOperator_iff_compl_isComplexCover, Finset.sdiff_sdiff_eq_self (Finset.subset_univ C)]

/-- `C : Finset V` is a minimal vertex cover of `Δ` if it is minimal among covers of `Δ`. -/
def IsMinComplexCover [Fintype V] (Δ : LowerSet (Finset V)) (C : Finset V) : Prop :=
  Minimal (IsComplexCover Δ) C
/-- Definitional formula for `Papers.«arxiv-2605.30781».IsMinComplexCover`. -/
lemma isMinComplexCover_def [Fintype V] (Δ : LowerSet (Finset V)) (C : Finset V) :
    IsMinComplexCover Δ C = Minimal (IsComplexCover Δ) C := (rfl)
/-- `IsMinComplexCover Δ C` holds iff `IsComplexCover Δ C` and no proper subset covers `Δ`. -/
@[simp, grind =] lemma isMinComplexCover_iff [Fintype V] {Δ : LowerSet (Finset V)} {C : Finset V} :
    IsMinComplexCover Δ C ↔
      IsComplexCover Δ C ∧ ∀ ⦃D : Finset V⦄, IsComplexCover Δ D → D ⊆ C → C ⊆ D := Iff.rfl

/-- Every vertex cover `C` of `Δ` contains a minimal vertex cover `D ⊆ C`. -/
theorem exists_subset_isMinComplexCover [Fintype V] {Δ : LowerSet (Finset V)} {C : Finset V}
    (hC : IsComplexCover Δ C) : ∃ D ⊆ C, IsMinComplexCover Δ D := by
  obtain ⟨n, hn⟩ : ∃ n, C.card = n := ⟨C.card, rfl⟩
  induction n using Nat.strongRecOn generalizing C with
  | ind n ih =>
    by_cases hmin : ∀ ⦃D : Finset V⦄, IsComplexCover Δ D → D ⊆ C → C ⊆ D
    · exact ⟨C, Finset.Subset.rfl, hC, hmin⟩
    · push Not at hmin; obtain ⟨D, hD, hDC, hnot⟩ := hmin
      have hssub : D ⊂ C := Finset.ssubset_iff_subset_ne.mpr
        ⟨hDC, fun heq ↦ hnot (heq ▸ Finset.Subset.rfl)⟩
      obtain ⟨E, hED, hEmin⟩ := ih D.card (hn ▸ Finset.card_lt_card hssub) hD rfl
      exact ⟨E, hED.trans hDC, hEmin⟩

/-- Finite set `MinCov(Δ)` of minimal vertex covers of `Δ : LowerSet (Finset V)`. -/
noncomputable def minCoverFinset [Fintype V] (Δ : LowerSet (Finset V)) : Finset (Finset V) :=
  Finset.univ.filter (IsMinComplexCover Δ)
/-- Definitional formula for `Papers.«arxiv-2605.30781».minCoverFinset`. -/
lemma minCoverFinset_def [Fintype V] (Δ : LowerSet (Finset V)) :
    minCoverFinset Δ = Finset.univ.filter (IsMinComplexCover Δ) := (rfl)
/-- Membership in `minCoverFinset Δ` is equivalent to `IsMinComplexCover Δ C`. -/
@[simp, grind =] lemma mem_minCoverFinset_iff [Fintype V] {Δ : LowerSet (Finset V)}
    {C : Finset V} : C ∈ minCoverFinset Δ ↔ IsMinComplexCover Δ C := by simp [minCoverFinset_def]

/-- Minimal vertex covers of `Δ` form an antichain under inclusion `⊆`. -/
theorem isAntichain_minCoverFinset [Fintype V] (Δ : LowerSet (Finset V)) :
    IsAntichain (· ⊆ ·) (minCoverFinset Δ : Set (Finset V)) := fun C₁ h₁ C₂ h₂ hne hsub ↦ by
  rw [Finset.mem_coe, mem_minCoverFinset_iff, isMinComplexCover_iff] at h₁ h₂
  exact hne (Finset.Subset.antisymm hsub (h₂.2 h₁.1 hsub))

/-- `minCoverFinset Δ` is nonempty iff `∅` is not a facet of `Δ`. -/
theorem minCoverFinset_nonempty_iff [Fintype V] {Δ : LowerSet (Finset V)} :
    (minCoverFinset Δ).Nonempty ↔ ∅ ∉ facetFinset Δ := by
  refine ⟨fun ⟨C, hC⟩ hemp ↦ ?_, fun hnot ↦ ?_⟩
  · obtain ⟨x, hx⟩ := (mem_minCoverFinset_iff.mp hC).1 ∅ hemp; simp at hx
  · have huniv : IsComplexCover Δ Finset.univ := fun F hF ↦ by
      rw [Finset.univ_inter]; exact Finset.nonempty_iff_ne_empty.mpr fun hF0 ↦ hnot (hF0 ▸ hF)
    obtain ⟨D, _, hDmin⟩ := exists_subset_isMinComplexCover huniv
    exact ⟨D, mem_minCoverFinset_iff.mpr hDmin⟩

/-- `F` is a facet of `nfOperator Δ` iff `Finset.univ \ F ∈ minCoverFinset Δ`. -/
theorem mem_facetFinset_nfOperator_iff [Fintype V] {Δ : LowerSet (Finset V)} {F : Finset V} :
    F ∈ facetFinset (nfOperator Δ) ↔ Finset.univ \ F ∈ minCoverFinset Δ := by
  rw [mem_facetFinset_iff, isFinsetFacet_iff, mem_minCoverFinset_iff, isMinComplexCover_iff,
    mem_nfOperator_iff_compl_isComplexCover]
  refine and_congr_right fun _ ↦ ⟨fun hmax D hD hDF ↦ ?_, fun hmin G hG hFG ↦ ?_⟩
  · have hsub : F ⊆ Finset.univ \ D := fun x hxF ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxD ↦ (Finset.mem_sdiff.mp (hDF hxD)).2 hxF⟩
    have hGF := hmax (compl_mem_nfOperator_iff.mpr hD) hsub
    intro x hxC; by_contra hxD
    exact (Finset.mem_sdiff.mp hxC).2 (hGF (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxD⟩))
  · have hCG := hmin (mem_nfOperator_iff_compl_isComplexCover.mp hG)
      (Finset.sdiff_subset_sdiff Finset.Subset.rfl hFG)
    intro x hxG; by_contra hxF
    exact (Finset.mem_sdiff.mp (hCG (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxF⟩))).2 hxG

/-- Facets of `nfOperator Δ` are the complements `Finset.univ \ C` of minimal covers `C` of `Δ`. -/
theorem facetFinset_nfOperator [Fintype V] (Δ : LowerSet (Finset V)) :
    facetFinset (nfOperator Δ) = (minCoverFinset Δ).image (fun C ↦ Finset.univ \ C) := by
  ext F; rw [mem_facetFinset_nfOperator_iff, Finset.mem_image]
  refine ⟨fun h ↦ ⟨Finset.univ \ F, h, Finset.sdiff_sdiff_eq_self (Finset.subset_univ F)⟩, ?_⟩
  rintro ⟨C, hC, rfl⟩; rwa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ C)]

/-- Irreducible coordinate-ideal decomposition of `facetIdeal R Δ` over `minCoverFinset Δ`. -/
theorem facetIdeal_eq_iInf_coordVarIdeal (R : Type*) [CommSemiring R] [Fintype V]
    (Δ : LowerSet (Finset V)) :
    facetIdeal R Δ = ⨅ C ∈ minCoverFinset Δ, MvPolynomial.coordVarIdeal R (C : Set V) := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  · have hsr : MvPolynomial.stanleyReisnerComplex (facetIdeal R Δ) =
        (nfOperator Δ).toSetLowerSet := by
      rw [← LowerSet.toSetLowerSet_ofSetLowerSet
        (MvPolynomial.stanleyReisnerComplex (facetIdeal R Δ)),
        ← srComplex_def, ← nfComplexOfRing_def, nfComplexOfRing_eq_nfOperator]
    rw [facetIdeal_def, ← MvPolynomial.stanleyReisnerIdeal_stanleyReisnerComplex_span,
      ← facetIdeal_def, hsr, MvPolynomial.stanleyReisnerIdeal_eq_iInf_isFacet_coordVarIdeal_compl]
    refine le_antisymm (le_iInf₂ fun C hC ↦ ?_) (le_iInf₂ fun S hS ↦ ?_)
    · have hF : Finset.univ \ C ∈ facetFinset (nfOperator Δ) := by
        rw [mem_facetFinset_nfOperator_iff, Finset.sdiff_sdiff_eq_self (Finset.subset_univ C)]
        exact hC
      have hFacet : (nfOperator Δ).toSetLowerSet.IsFacet ((Finset.univ \ C : Finset V) : Set V) :=
        isFinsetFacet_iff_isFacet_toSetLowerSet.mp (mem_facetFinset_iff.mp hF)
      have hcompl : ((Finset.univ \ C : Finset V) : Set V)ᶜ = (C : Set V) := by ext x; simp
      exact iInf₂_le_of_le _ hFacet (by rw [hcompl])
    · have hF : S.toFinset ∈ facetFinset (nfOperator Δ) := by
        rw [mem_facetFinset_iff, isFinsetFacet_iff_isFacet_toSetLowerSet, Set.coe_toFinset]
        exact hS
      have hC : Finset.univ \ S.toFinset ∈ minCoverFinset Δ :=
        mem_facetFinset_nfOperator_iff.mp hF
      have hcompl : ((Finset.univ \ S.toFinset : Finset V) : Set V) = Sᶜ := by ext x; simp
      exact iInf₂_le_of_le (Finset.univ \ S.toFinset) hC (by rw [hcompl])

/-- Combinatorial Alexander dual `Δ^∨` on `LowerSet (Finset V)`, with faces
`{F : Finset V | Finset.univ \ F ∉ Δ}`. -/
noncomputable def finsetAlexanderDual [Fintype V] (Δ : LowerSet (Finset V)) :
    LowerSet (Finset V) :=
  ⟨{F : Finset V | Finset.univ \ F ∉ Δ},
    fun _ _ hFG hG hF ↦ hG (Δ.lower (Finset.sdiff_subset_sdiff Finset.Subset.rfl hFG) hF)⟩
/-- Definitional formula for `Papers.«arxiv-2605.30781».finsetAlexanderDual`. -/
lemma finsetAlexanderDual_def [Fintype V] (Δ : LowerSet (Finset V)) :
    finsetAlexanderDual Δ =
      ⟨{F : Finset V | Finset.univ \ F ∉ Δ}, fun _ _ hFG hG hF ↦
        hG (Δ.lower (Finset.sdiff_subset_sdiff Finset.Subset.rfl hFG) hF)⟩ := (rfl)
/-- Membership in `finsetAlexanderDual Δ`: `F ∈ finsetAlexanderDual Δ ↔ Finset.univ \ F ∉ Δ`. -/
@[simp, grind =] lemma mem_finsetAlexanderDual_iff [Fintype V] {Δ : LowerSet (Finset V)}
    {F : Finset V} : F ∈ finsetAlexanderDual Δ ↔ Finset.univ \ F ∉ Δ := Iff.rfl
/-- `finsetAlexanderDual` is an involution on `LowerSet (Finset V)`. -/
@[simp] theorem finsetAlexanderDual_finsetAlexanderDual [Fintype V] (Δ : LowerSet (Finset V)) :
    finsetAlexanderDual (finsetAlexanderDual Δ) = Δ :=
  SetLike.ext fun F ↦ by
    rw [mem_finsetAlexanderDual_iff, mem_finsetAlexanderDual_iff,
      Finset.sdiff_sdiff_eq_self (Finset.subset_univ F), not_not]
/-- `finsetAlexanderDual` is injective on `LowerSet (Finset V)`. -/
@[simp] theorem finsetAlexanderDual_inj [Fintype V] {Δ₁ Δ₂ : LowerSet (Finset V)} :
    finsetAlexanderDual Δ₁ = finsetAlexanderDual Δ₂ ↔ Δ₁ = Δ₂ :=
  ⟨fun h ↦ by
    rw [← finsetAlexanderDual_finsetAlexanderDual Δ₁, h, finsetAlexanderDual_finsetAlexanderDual],
    fun h ↦ h ▸ rfl⟩

/-- `finsetAlexanderDual` commutes with vertex relabelings `mapEquiv e`. -/
theorem mapEquiv_finsetAlexanderDual [Fintype V] [Fintype W] (e : V ≃ W)
    (Δ : LowerSet (Finset V)) :
    finsetAlexanderDual (mapEquiv e Δ) = mapEquiv e (finsetAlexanderDual Δ) :=
  SetLike.ext fun F ↦ by
    rw [mem_finsetAlexanderDual_iff, mem_mapEquiv_iff, mem_mapEquiv_iff,
      mem_finsetAlexanderDual_iff]
    have hsdiff : (Finset.univ \ F).map e.symm.toEmbedding =
        Finset.univ \ F.map e.symm.toEmbedding := by ext x; simp [Finset.mem_map_equiv]
    rw [hsdiff]

/-- Two finite simplicial complexes are isomorphic iff their Alexander duals are isomorphic. -/
theorem isComplexIso_finsetAlexanderDual_iff [Fintype V] [Fintype W]
    {Δ : LowerSet (Finset V)} {Γ : LowerSet (Finset W)} :
    IsComplexIso (finsetAlexanderDual Δ) (finsetAlexanderDual Γ) ↔ IsComplexIso Δ Γ := by
  simp only [isComplexIso_iff]
  refine ⟨fun ⟨e, he⟩ ↦ ⟨e, finsetAlexanderDual_inj.mp ?_⟩,
    fun ⟨e, he⟩ ↦ ⟨e, by rw [← he, mapEquiv_finsetAlexanderDual]⟩⟩
  rwa [mapEquiv_finsetAlexanderDual]

/-- Facets of `finsetAlexanderDual (nfOperator Δ)` are the complements of facets of `Δ`. -/
theorem facetFinset_finsetAlexanderDual_nfOperator [Fintype V] (Δ : LowerSet (Finset V)) :
    facetFinset (finsetAlexanderDual (nfOperator Δ)) =
      (facetFinset Δ).image (fun F ↦ Finset.univ \ F) := by
  have heq : finsetAlexanderDual (nfOperator Δ) =
      ofGenerators (((facetFinset Δ).image (fun F ↦ Finset.univ \ F) : Finset (Finset V)) :
        Set (Finset V)) := SetLike.ext fun H ↦ by
    rw [mem_finsetAlexanderDual_iff, mem_nfOperator_iff, mem_ofGenerators_iff]
    push Not; simp only [Finset.mem_coe, Finset.mem_image]
    refine ⟨fun ⟨F, hF, hsub⟩ ↦ ⟨Finset.univ \ F, ⟨F, hF, rfl⟩, fun x hxH ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxF ↦ (Finset.mem_sdiff.mp (hsub hxF)).2 hxH⟩⟩,
      ?_⟩
    rintro ⟨_, ⟨F, hF, rfl⟩, hsub⟩
    exact ⟨F, hF, fun x hxF ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
      fun hxH ↦ (Finset.mem_sdiff.mp (hsub hxH)).2 hxF⟩⟩
  have hanti : IsAntichain (· ⊆ ·)
      (((facetFinset Δ).image (fun F ↦ Finset.univ \ F) : Finset (Finset V)) :
        Set (Finset V)) := fun A hA B hB hne hAB ↦ by
    rw [Finset.mem_coe, Finset.mem_image] at hA hB
    obtain ⟨FA, hFA, rfl⟩ := hA; obtain ⟨FB, hFB, rfl⟩ := hB
    have hFBFA : FB ⊆ FA := by
      simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ FA),
        Finset.sdiff_sdiff_eq_self (Finset.subset_univ FB)] using
        Finset.sdiff_subset_sdiff (Finset.Subset.refl (Finset.univ : Finset V)) hAB
    exact isAntichain_facetFinset Δ hFB hFA (fun h ↦ hne (h ▸ rfl)) hFBFA
  rw [heq, facetFinset_ofGenerators_of_isAntichain hanti]

/-- Composing `finsetAlexanderDual ∘ nfOperator` with itself is the identity. -/
@[simp] theorem finsetAlexanderDual_nfOperator_finsetAlexanderDual_nfOperator [Fintype V]
    (Δ : LowerSet (Finset V)) :
    finsetAlexanderDual (nfOperator (finsetAlexanderDual (nfOperator Δ))) = Δ := by
  apply facetFinset_inj.mp
  rw [facetFinset_finsetAlexanderDual_nfOperator, facetFinset_finsetAlexanderDual_nfOperator,
    Finset.image_image]
  ext F; simp only [Finset.mem_image, Function.comp_apply]
  refine ⟨?_, fun hF ↦ ⟨F, hF, Finset.sdiff_sdiff_eq_self (Finset.subset_univ F)⟩⟩
  rintro ⟨G, hG, rfl⟩; rwa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ G)]

private lemma nfOperator_finsetAlexanderDual_nfOperator [Fintype V] (Δ : LowerSet (Finset V)) :
    nfOperator (finsetAlexanderDual (nfOperator Δ)) = finsetAlexanderDual Δ :=
  finsetAlexanderDual_inj.mp <| by
    rw [finsetAlexanderDual_nfOperator_finsetAlexanderDual_nfOperator,
      finsetAlexanderDual_finsetAlexanderDual]

/-- Iterated Alexander conjugacy law: `nfOperator^[k] (finsetAlexanderDual (nfOperator^[k] Δ))`
equals `finsetAlexanderDual Δ` for every `k : ℕ`. -/
theorem nfOperator_finsetAlexanderDual_iterate [Fintype V] (k : ℕ) (Δ : LowerSet (Finset V)) :
    nfOperator^[k] (finsetAlexanderDual (nfOperator^[k] Δ)) = finsetAlexanderDual Δ := by
  induction k generalizing Δ with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply' nfOperator k Δ, Function.iterate_succ_apply nfOperator k,
      nfOperator_finsetAlexanderDual_nfOperator, ih]

/-- The NF-operator `nfOperator` is injective on `LowerSet (Finset V)`. -/
theorem nfOperator_injective [Fintype V] : Function.Injective (nfOperator (V := V)) := by
  intro Δ₁ Δ₂ h
  have h1 := finsetAlexanderDual_nfOperator_finsetAlexanderDual_nfOperator Δ₁
  have h2 := finsetAlexanderDual_nfOperator_finsetAlexanderDual_nfOperator Δ₂
  rw [h] at h1; exact h1.symm.trans h2

/-- The NF-operator `nfOperator` is bijective on `LowerSet (Finset V)`. -/
theorem nfOperator_bijective [Fintype V] : Function.Bijective (nfOperator (V := V)) :=
  ⟨nfOperator_injective, fun Δ ↦
    ⟨finsetAlexanderDual (nfOperator (finsetAlexanderDual Δ)), by
      rw [nfOperator_finsetAlexanderDual_nfOperator, finsetAlexanderDual_finsetAlexanderDual]⟩⟩

/-- For every simplicial complex `Δ` on a finite vertex set `V`, there exists `q > 0` such that
`nfOperator^[q] Δ = Δ`. -/
theorem exists_pos_iterate_nfOperator_eq [Fintype V] (Δ : LowerSet (Finset V)) :
    ∃ q > 0, nfOperator^[q] Δ = Δ := by
  have hfin : Finite (LowerSet (Finset V)) :=
    Finite.of_injective LowerSet.facesFinset fun _ _ ↦ LowerSet.facesFinset_inj.mp
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ nfOperator^[k] Δ)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · refine ⟨j - i, Nat.sub_pos_of_lt hlt, (nfOperator_injective.iterate i) ?_⟩
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]; exact heq.symm
  · refine ⟨i - j, Nat.sub_pos_of_lt hgt, (nfOperator_injective.iterate j) ?_⟩
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hgt.le]; exact heq

/-- For every simplicial complex `Δ` on a finite vertex set `V`, there exists `q > 0` such that
`nfOperator^[q] Δ` is isomorphic to `Δ`. -/
theorem exists_pos_iterate_isComplexIso [Fintype V] (Δ : LowerSet (Finset V)) :
    ∃ q > 0, IsComplexIso (nfOperator^[q] Δ) Δ := by
  obtain ⟨q, hq, heq⟩ := exists_pos_iterate_nfOperator_eq Δ
  exact ⟨q, hq, by rw [heq]; exact isComplexIso_refl Δ⟩

/-- The NF-number `𝒩ℱ(Δ)` of `Δ`, defined as the smallest `q > 0` with `nfOperator^[q] Δ ≅ Δ`. -/
noncomputable def nfNumber [Fintype V] (Δ : LowerSet (Finset V)) : ℕ :=
  Nat.find (exists_pos_iterate_isComplexIso Δ)
/-- Definitional formula for `Papers.«arxiv-2605.30781».nfNumber`. -/
lemma nfNumber_def [Fintype V] (Δ : LowerSet (Finset V)) :
    nfNumber Δ = Nat.find (exists_pos_iterate_isComplexIso Δ) := (rfl)
/-- The NF-number `nfNumber Δ` is strictly positive. -/
theorem nfNumber_pos [Fintype V] (Δ : LowerSet (Finset V)) : 0 < nfNumber Δ :=
  (Nat.find_spec (exists_pos_iterate_isComplexIso Δ)).1
/-- Iterating `nfOperator` `nfNumber Δ` times produces a complex isomorphic to `Δ`. -/
theorem isComplexIso_iterate_nfNumber [Fintype V] (Δ : LowerSet (Finset V)) :
    IsComplexIso (nfOperator^[nfNumber Δ] Δ) Δ :=
  (Nat.find_spec (exists_pos_iterate_isComplexIso Δ)).2
/-- Minimality of `nfNumber Δ`: if `0 < q` and `IsComplexIso (nfOperator^[q] Δ) Δ`, then
`nfNumber Δ ≤ q`. -/
theorem nfNumber_le_of_isComplexIso [Fintype V] {Δ : LowerSet (Finset V)} {q : ℕ}
    (hq : 0 < q) (hiso : IsComplexIso (nfOperator^[q] Δ) Δ) : nfNumber Δ ≤ q :=
  Nat.find_min' (exists_pos_iterate_isComplexIso Δ) ⟨hq, hiso⟩
/-- For `0 < q < nfNumber Δ`, `nfOperator^[q] Δ` is not isomorphic to `Δ`. -/
theorem not_isComplexIso_of_lt_nfNumber [Fintype V] {Δ : LowerSet (Finset V)} {q : ℕ}
    (hq0 : 0 < q) (hq : q < nfNumber Δ) : ¬ IsComplexIso (nfOperator^[q] Δ) Δ :=
  fun hiso ↦ (Nat.find_min (exists_pos_iterate_isComplexIso Δ) hq) ⟨hq0, hiso⟩

/-- Exact characterization of `nfNumber Δ = q`. -/
theorem nfNumber_eq_iff [Fintype V] {Δ : LowerSet (Finset V)} {q : ℕ} :
    nfNumber Δ = q ↔
      0 < q ∧ IsComplexIso (nfOperator^[q] Δ) Δ ∧
        ∀ k, 0 < k → k < q → ¬ IsComplexIso (nfOperator^[k] Δ) Δ := by
  refine ⟨?_, fun ⟨hq0, hiso, hmin⟩ ↦ le_antisymm (nfNumber_le_of_isComplexIso hq0 hiso) ?_⟩
  · rintro rfl; exact ⟨nfNumber_pos Δ, isComplexIso_iterate_nfNumber Δ,
      fun _ hk0 hk ↦ not_isComplexIso_of_lt_nfNumber hk0 hk⟩
  · by_contra hlt
    exact hmin (nfNumber Δ) (nfNumber_pos Δ) (Nat.lt_of_not_ge hlt)
      (isComplexIso_iterate_nfNumber Δ)

/-- Labeled NF-period of `Δ`, defined as the smallest `q > 0` satisfying `nfOperator^[q] Δ = Δ`. -/
noncomputable def labeledNFPeriod [Fintype V] (Δ : LowerSet (Finset V)) : ℕ :=
  Nat.find (exists_pos_iterate_nfOperator_eq Δ)
/-- Definitional formula for `Papers.«arxiv-2605.30781».labeledNFPeriod`. -/
lemma labeledNFPeriod_def [Fintype V] (Δ : LowerSet (Finset V)) :
    labeledNFPeriod Δ = Nat.find (exists_pos_iterate_nfOperator_eq Δ) := (rfl)
/-- The labeled period `labeledNFPeriod Δ` is strictly positive. -/
theorem labeledNFPeriod_pos [Fintype V] (Δ : LowerSet (Finset V)) : 0 < labeledNFPeriod Δ :=
  (Nat.find_spec (exists_pos_iterate_nfOperator_eq Δ)).1
/-- Iterating `nfOperator` `labeledNFPeriod Δ` times returns strictly to `Δ`. -/
theorem iterate_labeledNFPeriod_eq [Fintype V] (Δ : LowerSet (Finset V)) :
    nfOperator^[labeledNFPeriod Δ] Δ = Δ :=
  (Nat.find_spec (exists_pos_iterate_nfOperator_eq Δ)).2
/-- Minimality of `labeledNFPeriod Δ`: if `0 < q` and `nfOperator^[q] Δ = Δ`, then
`labeledNFPeriod Δ ≤ q`. -/
theorem labeledNFPeriod_le_of_eq [Fintype V] {Δ : LowerSet (Finset V)} {q : ℕ}
    (hq : 0 < q) (heq : nfOperator^[q] Δ = Δ) : labeledNFPeriod Δ ≤ q :=
  Nat.find_min' (exists_pos_iterate_nfOperator_eq Δ) ⟨hq, heq⟩
/-- The unlabeled NF-number never exceeds the labeled NF-period. -/
theorem nfNumber_le_labeledNFPeriod [Fintype V] (Δ : LowerSet (Finset V)) :
    nfNumber Δ ≤ labeledNFPeriod Δ :=
  nfNumber_le_of_isComplexIso (labeledNFPeriod_pos Δ) <| by
    rw [iterate_labeledNFPeriod_eq]; exact isComplexIso_refl Δ

/-- Exact characterization of `labeledNFPeriod Δ = q`. -/
theorem labeledNFPeriod_eq_iff [Fintype V] {Δ : LowerSet (Finset V)} {q : ℕ} :
    labeledNFPeriod Δ = q ↔
      0 < q ∧ nfOperator^[q] Δ = Δ ∧ ∀ k, 0 < k → k < q → nfOperator^[k] Δ ≠ Δ := by
  refine ⟨?_, fun ⟨hq0, heq, hmin⟩ ↦ le_antisymm (labeledNFPeriod_le_of_eq hq0 heq) ?_⟩
  · rintro rfl; exact ⟨labeledNFPeriod_pos Δ, iterate_labeledNFPeriod_eq Δ, fun _ hk0 hk h ↦
      (Nat.find_min (exists_pos_iterate_nfOperator_eq Δ) hk) ⟨hk0, h⟩⟩
  · by_contra hlt
    exact hmin (labeledNFPeriod Δ) (labeledNFPeriod_pos Δ) (Nat.lt_of_not_ge hlt)
      (iterate_labeledNFPeriod_eq Δ)

/-- Equivariance of `nfOperator` under vertex relabelings `e : V ≃ W`. -/
@[simp] theorem mapEquiv_nfOperator [Fintype V] [Fintype W] (e : V ≃ W)
    (Δ : LowerSet (Finset V)) :
    nfOperator (mapEquiv e Δ) = mapEquiv e (nfOperator Δ) := SetLike.ext fun G ↦ by
  rw [mem_nfOperator_iff, mem_mapEquiv_iff, mem_nfOperator_iff, facetFinset_mapEquiv]
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
  refine ⟨fun h F hF hsub ↦ h (F.map e.toEmbedding) ⟨F, hF, rfl⟩ fun x hx ↦ ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx; exact Finset.mem_map_equiv.mp (hsub hy)
  · rintro h _ ⟨F, hF, rfl⟩ hsub
    exact h F hF fun x hx ↦ Finset.mem_map_equiv.mpr (hsub (Finset.mem_map_of_mem _ hx))

/-- Equivariance of all iterates `nfOperator^[k]` under vertex relabelings `e : V ≃ W`. -/
@[simp] theorem mapEquiv_iterate_nfOperator [Fintype V] [Fintype W] (e : V ≃ W) (k : ℕ)
    (Δ : LowerSet (Finset V)) :
    nfOperator^[k] (mapEquiv e Δ) = mapEquiv e (nfOperator^[k] Δ) := by
  induction k generalizing Δ with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply' nfOperator k, Function.iterate_succ_apply' nfOperator k,
      ih, mapEquiv_nfOperator]

/-- `nfOperator Δ` and `nfOperator Γ` are isomorphic iff `Δ` and `Γ` are isomorphic. -/
theorem isComplexIso_nfOperator_iff [Fintype V] [Fintype W]
    {Δ : LowerSet (Finset V)} {Γ : LowerSet (Finset W)} :
    IsComplexIso (nfOperator Δ) (nfOperator Γ) ↔ IsComplexIso Δ Γ := by
  simp only [isComplexIso_iff]
  refine ⟨fun ⟨e, he⟩ ↦ ⟨e, nfOperator_injective ?_⟩,
    fun ⟨e, he⟩ ↦ ⟨e, by rw [← he, mapEquiv_nfOperator]⟩⟩
  rwa [mapEquiv_nfOperator]

/-- `nfOperator^[k] Δ` and `nfOperator^[k] Γ` are isomorphic iff `Δ` and `Γ` are isomorphic. -/
theorem isComplexIso_iterate_nfOperator_iff [Fintype V] [Fintype W] {k : ℕ}
    {Δ : LowerSet (Finset V)} {Γ : LowerSet (Finset W)} :
    IsComplexIso (nfOperator^[k] Δ) (nfOperator^[k] Γ) ↔ IsComplexIso Δ Γ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', isComplexIso_nfOperator_iff, ih]

/-- Isomorphic finite simplicial complexes have equal NF-numbers. -/
theorem nfNumber_eq_of_isComplexIso [Fintype V] [Fintype W]
    {Δ : LowerSet (Finset V)} {Γ : LowerSet (Finset W)} (h : IsComplexIso Δ Γ) :
    nfNumber Δ = nfNumber Γ := by
  have hiff : ∀ q : ℕ, IsComplexIso (nfOperator^[q] Δ) Δ ↔ IsComplexIso (nfOperator^[q] Γ) Γ :=
    fun q ↦ ⟨fun hq ↦ ((isComplexIso_iterate_nfOperator_iff.mpr h.symm).trans hq).trans h,
      fun hq ↦ ((isComplexIso_iterate_nfOperator_iff.mpr h).trans hq).trans h.symm⟩
  exact le_antisymm
    (nfNumber_le_of_isComplexIso (nfNumber_pos Γ) ((hiff _).mpr (isComplexIso_iterate_nfNumber Γ)))
    (nfNumber_le_of_isComplexIso (nfNumber_pos Δ) ((hiff _).mp (isComplexIso_iterate_nfNumber Δ)))

/-- Applying `nfOperator` preserves the NF-number. -/
@[simp] theorem nfNumber_nfOperator [Fintype V] (Δ : LowerSet (Finset V)) :
    nfNumber (nfOperator Δ) = nfNumber Δ := by
  have hiff : ∀ q : ℕ, IsComplexIso (nfOperator^[q] (nfOperator Δ)) (nfOperator Δ) ↔
      IsComplexIso (nfOperator^[q] Δ) Δ := fun q ↦ by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', isComplexIso_nfOperator_iff]
  exact le_antisymm
    (nfNumber_le_of_isComplexIso (nfNumber_pos Δ) ((hiff _).mpr (isComplexIso_iterate_nfNumber Δ)))
    (nfNumber_le_of_isComplexIso (nfNumber_pos (nfOperator Δ))
      ((hiff _).mp (isComplexIso_iterate_nfNumber (nfOperator Δ))))

/-- Every NF-iterate `nfOperator^[k] Δ` has the same NF-number as `Δ`. -/
@[simp] theorem nfNumber_iterate_nfOperator [Fintype V] (k : ℕ) (Δ : LowerSet (Finset V)) :
    nfNumber (nfOperator^[k] Δ) = nfNumber Δ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', nfNumber_nfOperator, ih]

/-- `Δ` is invariant under a permutation subgroup `G ≤ Equiv.Perm V` if `mapEquiv g Δ = Δ` for all
`g ∈ G`. -/
def IsSubgroupInvariant (G : Subgroup (Equiv.Perm V)) (Δ : LowerSet (Finset V)) : Prop :=
  ∀ g ∈ G, mapEquiv g Δ = Δ
/-- Definitional formula for `Papers.«arxiv-2605.30781».IsSubgroupInvariant`. -/
lemma isSubgroupInvariant_def (G : Subgroup (Equiv.Perm V)) (Δ : LowerSet (Finset V)) :
    IsSubgroupInvariant G Δ = (∀ g ∈ G, mapEquiv g Δ = Δ) := (rfl)
/-- If `Δ` is invariant under `G`, then so is `nfOperator Δ`. -/
theorem IsSubgroupInvariant.nfOperator [Fintype V] {G : Subgroup (Equiv.Perm V)}
    {Δ : LowerSet (Finset V)} (h : IsSubgroupInvariant G Δ) :
    IsSubgroupInvariant G (Papers.arxiv_2605_30781.nfOperator Δ) :=
  fun g hg ↦ by rw [← mapEquiv_nfOperator, h g hg]
/-- If `Δ` is invariant under `G`, then so is every iterate `nfOperator^[k] Δ`. -/
theorem IsSubgroupInvariant.iterate_nfOperator [Fintype V] {G : Subgroup (Equiv.Perm V)}
    {Δ : LowerSet (Finset V)} (h : IsSubgroupInvariant G Δ) (k : ℕ) :
    IsSubgroupInvariant G (Papers.arxiv_2605_30781.nfOperator^[k] Δ) :=
  fun g hg ↦ by rw [← mapEquiv_iterate_nfOperator, h g hg]

/-- Combinatorial Alexander duality preserves the NF-number. -/
@[simp] theorem nfNumber_finsetAlexanderDual [Fintype V] (Δ : LowerSet (Finset V)) :
    nfNumber (finsetAlexanderDual Δ) = nfNumber Δ := by
  have hiff : ∀ q : ℕ,
      IsComplexIso (nfOperator^[q] (finsetAlexanderDual Δ)) (finsetAlexanderDual Δ) ↔
        IsComplexIso (nfOperator^[q] Δ) Δ := fun q ↦ by
    rw [← isComplexIso_finsetAlexanderDual_iff, finsetAlexanderDual_finsetAlexanderDual,
      ← isComplexIso_iterate_nfOperator_iff (k := q),
      nfOperator_finsetAlexanderDual_iterate q (finsetAlexanderDual Δ),
      finsetAlexanderDual_finsetAlexanderDual]
    exact ⟨IsComplexIso.symm, IsComplexIso.symm⟩
  exact le_antisymm
    (nfNumber_le_of_isComplexIso (nfNumber_pos Δ) ((hiff _).mpr (isComplexIso_iterate_nfNumber Δ)))
    (nfNumber_le_of_isComplexIso (nfNumber_pos (finsetAlexanderDual Δ))
      ((hiff _).mp (isComplexIso_iterate_nfNumber (finsetAlexanderDual Δ))))

/-- Combinatorial dimension `dim Δ : ℤ` of `Δ : LowerSet (Finset V)`, equal to
`max_{F ∈ Δ} (|F| - 1)` when `Δ` is nonempty (`-1` on `{∅}`) and `-2` on `⊥`. -/
noncomputable def complexDim [Fintype V] (Δ : LowerSet (Finset V)) : ℤ :=
  if h : Δ.facesFinset.Nonempty then
    ((Δ.facesFinset.image Finset.card).max' (h.image _) : ℤ) - 1
  else -2
/-- Definitional formula for `Papers.«arxiv-2605.30781».complexDim`. -/
lemma complexDim_def [Fintype V] (Δ : LowerSet (Finset V)) :
    complexDim Δ =
      if h : Δ.facesFinset.Nonempty then
        ((Δ.facesFinset.image Finset.card).max' (h.image _) : ℤ) - 1
      else -2 := (rfl)

/-- Isomorphic finite simplicial complexes have the same combinatorial dimension. -/
theorem complexDim_eq_of_isComplexIso [Fintype V] [Fintype W]
    {Δ : LowerSet (Finset V)} {Γ : LowerSet (Finset W)} (h : IsComplexIso Δ Γ) :
    complexDim Δ = complexDim Γ := by
  obtain ⟨⟨e, rfl⟩⟩ := h
  have himg : (mapEquiv e Δ).facesFinset.image Finset.card = Δ.facesFinset.image Finset.card := by
    ext k; simp only [Finset.mem_image, LowerSet.mem_facesFinset]
    exact ⟨fun ⟨F, hF, hk⟩ ↦ ⟨F.map e.symm.toEmbedding, mem_mapEquiv_iff.mp hF,
        by rw [Finset.card_map, hk]⟩,
      fun ⟨F, hF, hk⟩ ↦ ⟨F.map e.toEmbedding, mem_mapEquiv_map_iff.mpr hF,
        by rw [Finset.card_map, hk]⟩⟩
  by_cases hne : Δ.facesFinset.Nonempty
  · have hne' : (mapEquiv e Δ).facesFinset.Nonempty :=
      let ⟨F, hF⟩ := hne; ⟨F.map e.toEmbedding,
        LowerSet.mem_facesFinset.mpr (mem_mapEquiv_map_iff.mpr (LowerSet.mem_facesFinset.mp hF))⟩
    rw [complexDim_def, complexDim_def, dite_eq_left hne, dite_eq_left hne']
    have hmax : ((mapEquiv e Δ).facesFinset.image Finset.card).max' (hne'.image _) =
        (Δ.facesFinset.image Finset.card).max' (hne.image _) := by congr 1
    rw [hmax]
  · have hne' : ¬ (mapEquiv e Δ).facesFinset.Nonempty := fun ⟨F, hF⟩ ↦
      hne ⟨F.map e.symm.toEmbedding,
        LowerSet.mem_facesFinset.mpr (mem_mapEquiv_iff.mp (LowerSet.mem_facesFinset.mp hF))⟩
    rw [complexDim_def, complexDim_def, dite_eq_right hne, dite_eq_right hne']

/-- Every face `F ∈ Δ` satisfies `|F| - 1 ≤ complexDim Δ`. -/
theorem le_complexDim_of_mem [Fintype V] {Δ : LowerSet (Finset V)} {F : Finset V} (hF : F ∈ Δ) :
    (F.card : ℤ) - 1 ≤ complexDim Δ := by
  have hF' : F ∈ Δ.facesFinset := LowerSet.mem_facesFinset.mpr hF
  have hne : Δ.facesFinset.Nonempty := ⟨F, hF'⟩
  rw [complexDim_def, dite_eq_left hne]
  have hle := Finset.le_max' _ _ (Finset.mem_image_of_mem Finset.card hF')
  omega

/-- `2 ≤ complexDim Δ` iff `Δ` contains a face of cardinality at least `3`. -/
theorem two_le_complexDim_iff [Fintype V] {Δ : LowerSet (Finset V)} :
    2 ≤ complexDim Δ ↔ ∃ F ∈ Δ, 3 ≤ F.card := by
  refine ⟨fun h2 ↦ ?_, fun ⟨F, hF, hcard⟩ ↦ by have := le_complexDim_of_mem hF; omega⟩
  rw [complexDim_def] at h2; split_ifs at h2 with hne
  · obtain ⟨F, hF, hcard⟩ := Finset.mem_image.mp
      (Finset.max'_mem (Δ.facesFinset.image Finset.card) (hne.image Finset.card))
    exact ⟨F, LowerSet.mem_facesFinset.mp hF, by omega⟩
  · omega

/-- For a nonempty family `Δ`, `complexDim Δ ≤ 1` iff every face of `Δ` has cardinality `≤ 2`. -/
theorem complexDim_le_one_iff [Fintype V] {Δ : LowerSet (Finset V)}
    (hΔ : Δ.facesFinset.Nonempty) : complexDim Δ ≤ 1 ↔ ∀ F ∈ Δ, F.card ≤ 2 := by
  refine ⟨fun hle F hF ↦ by have := le_complexDim_of_mem hF; omega, fun hall ↦ ?_⟩
  rw [complexDim_def, dite_eq_left hΔ]
  have hmax : (Δ.facesFinset.image Finset.card).max' (hΔ.image _) ≤ 2 := by
    refine Finset.max'_le _ _ _ fun k hk ↦ ?_
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hk; exact hall F (LowerSet.mem_facesFinset.mp hF)
  omega

/-- Simplicial vertex cover number `ϑ(Δ) = min { |C| : C ∈ minCoverFinset Δ }` (`0` if empty). -/
noncomputable def coverNumber [Fintype V] (Δ : LowerSet (Finset V)) : ℕ :=
  if h : (minCoverFinset Δ).Nonempty then
    ((minCoverFinset Δ).image Finset.card).min' (h.image _)
  else 0
/-- Definitional formula for `Papers.«arxiv-2605.30781».coverNumber`. -/
lemma coverNumber_def [Fintype V] (Δ : LowerSet (Finset V)) :
    coverNumber Δ =
      if h : (minCoverFinset Δ).Nonempty then
        ((minCoverFinset Δ).image Finset.card).min' (h.image _)
      else 0 := (rfl)

/-- Dimension of the NF-complex via the simplicial vertex cover number: when `minCoverFinset Δ` is
nonempty, `complexDim (nfOperator Δ) = |V| - coverNumber Δ - 1`. -/
theorem complexDim_nfOperator [Fintype V] {Δ : LowerSet (Finset V)}
    (hΔ : (minCoverFinset Δ).Nonempty) :
    complexDim (nfOperator Δ) = (Fintype.card V : ℤ) - (coverNumber Δ : ℤ) - 1 := by
  have hmem_min : coverNumber Δ ∈ (minCoverFinset Δ).image Finset.card := by
    rw [coverNumber_def, dite_eq_left hΔ]; exact Finset.min'_mem _ (hΔ.image _)
  obtain ⟨C₀, hC₀, hC₀_card⟩ := Finset.mem_image.mp hmem_min
  have hC₀_le : coverNumber Δ ≤ Fintype.card V := hC₀_card ▸ C₀.card_le_univ
  have hF₀_mem : Finset.univ \ C₀ ∈ nfOperator Δ :=
    (mem_facetFinset_iff.mp (by rw [facetFinset_nfOperator]; exact Finset.mem_image_of_mem _ hC₀)).1
  have hF₀_card : (Finset.univ \ C₀).card = Fintype.card V - coverNumber Δ := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ C₀), Finset.card_univ, hC₀_card]
  have hne : (nfOperator Δ).facesFinset.Nonempty :=
    ⟨Finset.univ \ C₀, LowerSet.mem_facesFinset.mpr hF₀_mem⟩
  have hlow : Fintype.card V - coverNumber Δ ≤
      ((nfOperator Δ).facesFinset.image Finset.card).max' (hne.image _) :=
    hF₀_card ▸ Finset.le_max' _ _
      (Finset.mem_image_of_mem Finset.card (LowerSet.mem_facesFinset.mpr hF₀_mem))
  have hup : ((nfOperator Δ).facesFinset.image Finset.card).max' (hne.image _) ≤
      Fintype.card V - coverNumber Δ := by
    refine Finset.max'_le _ _ _ fun k hk ↦ ?_
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨F, hF, hGF⟩ := exists_subset_mem_facetFinset (LowerSet.mem_facesFinset.mp hG)
    rw [facetFinset_nfOperator, Finset.mem_image] at hF; obtain ⟨C, hC, rfl⟩ := hF
    have hmin_le : coverNumber Δ ≤ C.card := by
      rw [coverNumber_def, dite_eq_left hΔ]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem Finset.card hC)
    have hcardG : G.card ≤ Fintype.card V - C.card := (Finset.card_le_card hGF).trans
      (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ])
    omega
  rw [complexDim_def, dite_eq_left hne, le_antisymm hup hlow, Nat.cast_sub hC₀_le]

end CoversAndPeriodicity

/-! ### 4. Graphs as Simplicial Complexes, Complete Graphs, and the Path Graph P_4 -/

section GraphsAndExamples
variable {V W : Type*}

/-- `D : Set V` is a dominating set of `G` if every vertex outside `D` has a neighbor in `D`. -/
def IsDominatingSet (G : SimpleGraph V) (D : Set V) : Prop := ∀ v, v ∉ D → ∃ u ∈ D, G.Adj u v
/-- Definitional formula for `Papers.«arxiv-2605.30781».IsDominatingSet`. -/
lemma isDominatingSet_def (G : SimpleGraph V) (D : Set V) :
    IsDominatingSet G D = (∀ v, v ∉ D → ∃ u ∈ D, G.Adj u v) := (rfl)
/-- `Finset.univ` is always a dominating set of `G`. -/
theorem isDominatingSet_univ [Fintype V] (G : SimpleGraph V) :
    IsDominatingSet G ((Finset.univ : Finset V) : Set V) := fun v hv ↦ by simp at hv

/-- `Finset.univ` is always a vertex cover of `G`. -/
theorem isVertexCover_univ [Fintype V] (G : SimpleGraph V) :
    G.IsVertexCover ((Finset.univ : Finset V) : Set V) :=
  fun _ _ _ ↦ Or.inl (Finset.mem_coe.mpr (Finset.mem_univ _))

/-- Domination number `Υ(G)` of a finite simple graph `G`. -/
noncomputable def dominationNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  ((Finset.univ.filter fun D : Finset V ↦ IsDominatingSet G (D : Set V)).image Finset.card).min'
    ⟨Finset.univ.card,
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, isDominatingSet_univ G⟩)⟩
/-- Definitional formula for `Papers.«arxiv-2605.30781».dominationNumber`. -/
lemma dominationNumber_def [Fintype V] (G : SimpleGraph V) :
    dominationNumber G =
      ((Finset.univ.filter fun D : Finset V ↦ IsDominatingSet G (D : Set V)).image
        Finset.card).min'
        ⟨Finset.univ.card, Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, isDominatingSet_univ G⟩)⟩ := (rfl)
/-- Vertex cover number `ϑ(G)` of a finite simple graph `G`. -/
noncomputable def graphCoverNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  ((Finset.univ.filter fun C : Finset V ↦ G.IsVertexCover (C : Set V)).image Finset.card).min'
    ⟨Finset.univ.card,
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, isVertexCover_univ G⟩)⟩
/-- Definitional formula for `Papers.«arxiv-2605.30781».graphCoverNumber`. -/
lemma graphCoverNumber_def [Fintype V] (G : SimpleGraph V) :
    graphCoverNumber G =
      ((Finset.univ.filter fun C : Finset V ↦ G.IsVertexCover (C : Set V)).image
        Finset.card).min'
        ⟨Finset.univ.card, Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, isVertexCover_univ G⟩)⟩ := (rfl)

/-- The `1`-dimensional edge simplicial complex `Δ(G)` of `G : SimpleGraph V`. -/
def edgeComplex (G : SimpleGraph V) : LowerSet (Finset V) :=
  ⟨{F : Finset V | ∃ u v, G.Adj u v ∧ F ⊆ {u, v}},
    fun _ _ h₁₂ ⟨u, v, hadj, h₂⟩ ↦ ⟨u, v, hadj, h₁₂.trans h₂⟩⟩
/-- Definitional formula for `Papers.«arxiv-2605.30781».edgeComplex`. -/
lemma edgeComplex_def (G : SimpleGraph V) :
    edgeComplex G =
      ⟨{F : Finset V | ∃ u v, G.Adj u v ∧ F ⊆ {u, v}},
        fun _ _ h₁₂ ⟨u, v, hadj, h₂⟩ ↦ ⟨u, v, hadj, h₁₂.trans h₂⟩⟩ := (rfl)
/-- Membership in `edgeComplex G`: `F ∈ edgeComplex G ↔ ∃ u v, G.Adj u v ∧ F ⊆ {u, v}`. -/
@[simp, grind =] lemma mem_edgeComplex_iff {G : SimpleGraph V} {F : Finset V} :
    F ∈ edgeComplex G ↔ ∃ u v, G.Adj u v ∧ F ⊆ {u, v} := Iff.rfl

/-- Every face of `edgeComplex G` has cardinality at most `2`. -/
theorem card_le_two_of_mem_edgeComplex {G : SimpleGraph V} {F : Finset V}
    (hF : F ∈ edgeComplex G) : F.card ≤ 2 :=
  let ⟨u, v, _, hsub⟩ := hF; (Finset.card_le_card hsub).trans (Finset.card_insert_le u {v})

/-- For distinct vertices `u ≠ v`, `{u, v} ∈ edgeComplex G` iff `G.Adj u v`. -/
theorem pair_mem_edgeComplex_iff {G : SimpleGraph V} {u v : V} (hne : u ≠ v) :
    ({u, v} : Finset V) ∈ edgeComplex G ↔ G.Adj u v := by
  refine ⟨fun ⟨x, y, hadj, hsub⟩ ↦ ?_, fun hadj ↦ ⟨u, v, hadj, Finset.Subset.rfl⟩⟩
  have hu := Finset.mem_insert.mp (hsub (Finset.mem_insert_self u {v}))
  have hv := Finset.mem_insert.mp (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))
  rcases hu with rfl | hu' <;> rcases hv with rfl | hv'
  · exact (hne rfl).elim
  · rw [Finset.mem_singleton] at hv'; exact hv' ▸ hadj
  · rw [Finset.mem_singleton] at hu'; exact hu' ▸ hadj.symm
  · rw [Finset.mem_singleton] at hu' hv'; exact (hne (hu'.trans hv'.symm)).elim

/-- Facets of `edgeComplex G` are precisely the `2`-element edge sets `{u, v}` of `G`. -/
theorem mem_facetFinset_edgeComplex_iff [Fintype V] {G : SimpleGraph V} {F : Finset V} :
    F ∈ facetFinset (edgeComplex G) ↔ ∃ u v, G.Adj u v ∧ F = {u, v} := by
  rw [mem_facetFinset_iff, isFinsetFacet_iff_eq]
  refine ⟨fun ⟨⟨u, v, hadj, hsub⟩, hmax⟩ ↦
    ⟨u, v, hadj, (hmax ⟨u, v, hadj, Finset.Subset.rfl⟩ hsub).symm⟩, ?_⟩
  rintro ⟨u, v, hadj, rfl⟩; refine ⟨⟨u, v, hadj, Finset.Subset.rfl⟩, fun H hH hsub ↦ ?_⟩
  exact (Finset.eq_of_subset_of_card_le hsub
    ((card_le_two_of_mem_edgeComplex hH).trans_eq (Finset.card_pair hadj.ne).symm)).symm

/-- The edge complex functor `edgeComplex` is injective on simple graphs. -/
@[simp] theorem edgeComplex_inj {G H : SimpleGraph V} :
    edgeComplex G = edgeComplex H ↔ G = H := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  ext u v; by_cases hne : u = v
  · subst hne; simp
  · rw [← pair_mem_edgeComplex_iff hne, h, pair_mem_edgeComplex_iff hne]

/-- Any graph isomorphism `e : G ≃g H` induces `mapEquiv e.toEquiv (edgeComplex G) = edgeComplex H`.
-/
theorem mapEquiv_edgeComplex_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    mapEquiv e.toEquiv (edgeComplex G) = edgeComplex H := SetLike.ext fun F ↦ by
  rw [mem_mapEquiv_iff, mem_edgeComplex_iff, mem_edgeComplex_iff]
  refine ⟨fun ⟨u, v, hadj, hsub⟩ ↦ ⟨e u, e v, e.map_rel_iff.mpr hadj, fun w hw ↦ ?_⟩,
    fun ⟨u, v, hadj, hsub⟩ ↦ ⟨e.symm u, e.symm v, e.symm.map_rel_iff.mpr hadj, fun x hx ↦ ?_⟩⟩
  · have hw' := hsub (Finset.mem_map_of_mem e.toEquiv.symm.toEmbedding hw)
    rw [Finset.mem_insert, Finset.mem_singleton] at hw' ⊢
    exact hw'.imp e.toEquiv.symm_apply_eq.mp e.toEquiv.symm_apply_eq.mp
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hx; have hw' := hsub hw
    rw [Finset.mem_insert, Finset.mem_singleton] at hw' ⊢
    exact hw'.imp (congrArg e.toEquiv.symm) (congrArg e.toEquiv.symm)

/-- `edgeComplex G` and `edgeComplex H` are isomorphic iff `G` and `H` are isomorphic graphs. -/
theorem isComplexIso_edgeComplex_iff {G : SimpleGraph V} {H : SimpleGraph W} :
    IsComplexIso (edgeComplex G) (edgeComplex H) ↔ Nonempty (G ≃g H) := by
  rw [isComplexIso_iff]
  refine ⟨fun ⟨e, he⟩ ↦ ⟨⟨e, fun {u v} ↦ ?_⟩⟩,
    fun ⟨φ⟩ ↦ ⟨φ.toEquiv, mapEquiv_edgeComplex_of_iso φ⟩⟩
  by_cases hne : u = v
  · subst hne; simp
  · have hne' : e u ≠ e v := e.injective.ne hne
    have hmap : ({u, v} : Finset V).map e.toEmbedding = {e u, e v} := by
      ext w; rw [Finset.mem_map_equiv, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.imp e.symm_apply_eq.mp e.symm_apply_eq.mp,
        fun h ↦ h.imp e.symm_apply_eq.mpr e.symm_apply_eq.mpr⟩
    rw [← pair_mem_edgeComplex_iff hne', ← he, ← hmap, mem_mapEquiv_map_iff,
      pair_mem_edgeComplex_iff hne]

/-- Simplicial vertex covers of `edgeComplex G` coincide with graph vertex covers of `G`. -/
theorem isComplexCover_edgeComplex_iff [Fintype V] {G : SimpleGraph V}
    {C : Finset V} : IsComplexCover (edgeComplex G) C ↔ G.IsVertexCover (C : Set V) := by
  rw [isComplexCover_iff]; refine ⟨fun h u v hadj ↦ ?_, fun h F hF ↦ ?_⟩
  · obtain ⟨w, hw⟩ := h {u, v} (mem_facetFinset_edgeComplex_iff.mpr ⟨u, v, hadj, rfl⟩)
    rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hw
    exact hw.2.elim (fun hwu ↦ Or.inl (hwu ▸ hw.1)) (fun hwv ↦ Or.inr (hwv ▸ hw.1))
  · obtain ⟨u, v, hadj, rfl⟩ := mem_facetFinset_edgeComplex_iff.mp hF
    refine (h hadj).elim (fun hu ↦ ⟨u, Finset.mem_inter.mpr ⟨hu, Finset.mem_insert_self u {v}⟩⟩)
      fun hv ↦ ⟨v, Finset.mem_inter.mpr ⟨hv, ?_⟩⟩
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v)

/-- Minimal simplicial covers of `edgeComplex G` coincide with minimal vertex covers of `G`. -/
theorem mem_minCoverFinset_edgeComplex_iff [Fintype V] {G : SimpleGraph V}
    {C : Finset V} :
    C ∈ minCoverFinset (edgeComplex G) ↔ G.IsMinimalVertexCover (C : Set V) := by
  rw [mem_minCoverFinset_iff, isMinComplexCover_iff, isComplexCover_edgeComplex_iff,
    SimpleGraph.isMinimalVertexCover_iff]
  refine and_congr_right fun _ ↦ ⟨fun hmin D hD hDC ↦ ?_, fun hmin D hD hDC ↦
    Finset.coe_subset.mp (hmin (isComplexCover_edgeComplex_iff.mp hD) (Finset.coe_subset.mpr hDC))⟩
  have hsub : D.toFinset ⊆ C := by rwa [← Finset.coe_subset, Set.coe_toFinset]
  have hDcov : IsComplexCover (edgeComplex G) D.toFinset := by
    rw [isComplexCover_edgeComplex_iff, Set.coe_toFinset]; exact hD
  have hCD := hmin hDcov hsub; rwa [← Set.coe_toFinset D, Finset.coe_subset]

/-- If `G` has at least one edge `G.Adj u v`, then `complexDim (edgeComplex G) = 1`. -/
theorem complexDim_edgeComplex_of_adj [Fintype V] {G : SimpleGraph V} {u v : V}
    (h : G.Adj u v) : complexDim (edgeComplex G) = 1 := by
  have hmem : ({u, v} : Finset V) ∈ edgeComplex G := (pair_mem_edgeComplex_iff h.ne).mpr h
  have hle : complexDim (edgeComplex G) ≤ 1 :=
    (complexDim_le_one_iff ⟨{u, v}, LowerSet.mem_facesFinset.mpr hmem⟩).mpr
      fun _ hF ↦ card_le_two_of_mem_edgeComplex hF
  have hge := le_complexDim_of_mem hmem; rw [Finset.card_pair h.ne] at hge; omega

/-- No simplicial complex `Γ` with `2 ≤ complexDim Γ` is isomorphic to `edgeComplex G`. -/
theorem not_isComplexIso_edgeComplex_of_two_le_complexDim [Fintype V] {Γ : LowerSet (Finset V)}
    {G : SimpleGraph W} (hdim : 2 ≤ complexDim Γ) : ¬ IsComplexIso Γ (edgeComplex G) := by
  rintro ⟨φ⟩; obtain ⟨F, hF, hcard⟩ := two_le_complexDim_iff.mp hdim
  have hle := card_le_two_of_mem_edgeComplex ((φ.mem_map_iff F).mp hF)
  rw [Finset.card_map] at hle; omega

/-- In a complete graph `⊤ : SimpleGraph V` on `2 ≤ Fintype.card V` vertices, the minimal vertex
covers are precisely the complements `Finset.univ.erase v` of single vertices `v : V`. -/
theorem isMinimalVertexCover_completeGraph_iff [Fintype V] (hV : 2 ≤ Fintype.card V)
    (C : Finset V) :
    (⊤ : SimpleGraph V).IsMinimalVertexCover (C : Set V) ↔ ∃ v : V, C = Finset.univ.erase v := by
  rw [SimpleGraph.isMinimalVertexCover_iff]
  have herase_cov : ∀ v₀ : V,
      (⊤ : SimpleGraph V).IsVertexCover ((Finset.univ.erase v₀ : Finset V) : Set V) :=
    fun v₀ x y hxy ↦ by
      rw [SimpleGraph.top_adj] at hxy; by_cases hxv : x = v₀
      · exact Or.inr (Finset.mem_coe.mpr
          (Finset.mem_erase.mpr ⟨fun hyv ↦ hxy (hxv.trans hyv.symm), Finset.mem_univ y⟩))
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ x⟩))
  refine ⟨fun ⟨hcov, hmin⟩ ↦ ?_, ?_⟩
  · obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hnot_univ : C ≠ Finset.univ := fun hCu ↦ by
      subst hCu
      have hsub := hmin (herase_cov v₀) (Finset.coe_subset.mpr (Finset.subset_univ _))
        (Finset.mem_coe.mpr (Finset.mem_univ v₀))
      simp at hsub
    obtain ⟨v, hv⟩ : ∃ v : V, v ∉ C := by
      by_contra hall; push Not at hall; exact hnot_univ (Finset.eq_univ_iff_forall.mpr hall)
    refine ⟨v, Finset.ext fun w ↦ ?_⟩; rw [Finset.mem_erase]
    exact ⟨fun hwC ↦ ⟨fun hwv ↦ hv (hwv ▸ hwC), Finset.mem_univ w⟩,
      fun ⟨hwv, _⟩ ↦ (hcov ((SimpleGraph.top_adj w v).mpr hwv)).resolve_right hv⟩
  · rintro ⟨v, rfl⟩; refine ⟨herase_cov v, fun D hD hDC x hx ↦ ?_⟩
    exact (hD ((SimpleGraph.top_adj x v).mpr (Finset.mem_erase.mp hx).1)).resolve_right
      fun hvD ↦ (Finset.mem_erase.mp (hDC hvD)).1 rfl

/-- Every minimal vertex cover of `⊤ : SimpleGraph V` (`2 ≤ Fintype.card V`) has size `|V| - 1`. -/
theorem card_of_isMinimalVertexCover_completeGraph [Fintype V] (hV : 2 ≤ Fintype.card V)
    {C : Finset V} (hC : (⊤ : SimpleGraph V).IsMinimalVertexCover (C : Set V)) :
    C.card = Fintype.card V - 1 := by
  obtain ⟨v, rfl⟩ := (isMinimalVertexCover_completeGraph_iff hV C).mp hC
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

/-- The $4$-vertex path graph $P_4$ on `Fin 4`, with edges `{0, 1}`, `{1, 2}`, and `{2, 3}`. -/
def pathFourGraph : SimpleGraph (Fin 4) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩
/-- Definitional formula for `Papers.«arxiv-2605.30781».pathFourGraph`. -/
lemma pathFourGraph_def :
    pathFourGraph =
      { Adj := fun i j ↦ i.val + 1 = j.val ∨ j.val + 1 = i.val
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ by omega⟩ } := (rfl)

private lemma facetFinset_edgeComplex_pathFourGraph :
    facetFinset (edgeComplex pathFourGraph) = {{0, 1}, {1, 2}, {2, 3}} := by
  ext F; rw [mem_facetFinset_edgeComplex_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.ext_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, v, hadj, hF⟩
    fin_cases u <;> fin_cases v <;> simp only [pathFourGraph, Fin.isValue, hF] at hadj ⊢
    all_goals first | omega | tauto
  · rintro (hF | hF | hF)
    · exact ⟨0, 1, Or.inl rfl, fun x ↦ by simp [hF]⟩
    · exact ⟨1, 2, Or.inl rfl, fun x ↦ by simp [hF]⟩
    · exact ⟨2, 3, Or.inl rfl, fun x ↦ by simp [hF]⟩

private def pathFourCyclePerm : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 2 * Equiv.swap 0 3 * Equiv.swap 0 1

private lemma nfOperator_edgeComplex_pathFourGraph_eq_mapEquiv :
    nfOperator (edgeComplex pathFourGraph) =
      mapEquiv pathFourCyclePerm (edgeComplex pathFourGraph) := by
  have he_symm : pathFourCyclePerm.symm 0 = 2 ∧ pathFourCyclePerm.symm 1 = 0 ∧
      pathFourCyclePerm.symm 2 = 3 ∧ pathFourCyclePerm.symm 3 = 1 := by decide
  have hgen : edgeComplex pathFourGraph =
      ofGenerators (({{0, 1}, {1, 2}, {2, 3}} : Finset (Finset (Fin 4))) :
        Set (Finset (Fin 4))) := by
    rw [← facetFinset_edgeComplex_pathFourGraph, ofGenerators_facetFinset]
  refine SetLike.ext fun G ↦ ?_
  rw [mem_nfOperator_iff, facetFinset_edgeComplex_pathFourGraph, mem_mapEquiv_iff, hgen,
    mem_ofGenerators_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_coe, forall_eq_or_imp,
    forall_eq, exists_eq_or_imp, exists_eq_left, Finset.subset_iff, Finset.mem_map,
    Equiv.coe_toEmbedding]
  refine ⟨fun ⟨h01, h12, h23⟩ ↦ ?_, ?_⟩
  · by_cases h1 : (1 : Fin 4) ∈ G
    · have h0 : (0 : Fin 4) ∉ G := fun h0 ↦ h01 ⟨h0, h1⟩
      have h2 : (2 : Fin 4) ∉ G := fun h2 ↦ h12 ⟨h1, h2⟩
      refine Or.inl fun y ⟨x, hxG, hxy⟩ ↦ ?_
      rw [← hxy]; fin_cases x <;> simp only [Fin.isValue] at hxG ⊢
      · exact (h0 hxG).elim
      · exact Or.inl he_symm.2.1
      · exact (h2 hxG).elim
      · exact Or.inr he_symm.2.2.2
    · by_cases h2 : (2 : Fin 4) ∈ G
      · have h3 : (3 : Fin 4) ∉ G := fun h3 ↦ h23 ⟨h2, h3⟩
        refine Or.inr (Or.inr fun y ⟨x, hxG, hxy⟩ ↦ ?_)
        rw [← hxy]; fin_cases x <;> simp only [Fin.isValue] at hxG ⊢
        · exact Or.inl he_symm.1
        · exact (h1 hxG).elim
        · exact Or.inr he_symm.2.2.1
        · exact (h3 hxG).elim
      · refine Or.inr (Or.inl fun y ⟨x, hxG, hxy⟩ ↦ ?_)
        rw [← hxy]; fin_cases x <;> simp only [Fin.isValue] at hxG ⊢
        · exact Or.inr he_symm.1
        · exact (h1 hxG).elim
        · exact (h2 hxG).elim
        · exact Or.inl he_symm.2.2.2
  · rintro (hsub | hsub | hsub)
    · exact ⟨fun ⟨h0, _⟩ ↦ by have h := hsub ⟨0, h0, he_symm.1⟩; simp at h,
        fun ⟨_, h2⟩ ↦ by have h := hsub ⟨2, h2, he_symm.2.2.1⟩; simp at h,
        fun ⟨h2, _⟩ ↦ by have h := hsub ⟨2, h2, he_symm.2.2.1⟩; simp at h⟩
    · exact ⟨fun ⟨_, h1⟩ ↦ by have h := hsub ⟨1, h1, he_symm.2.1⟩; simp at h,
        fun ⟨h1, _⟩ ↦ by have h := hsub ⟨1, h1, he_symm.2.1⟩; simp at h,
        fun ⟨h2, _⟩ ↦ by have h := hsub ⟨2, h2, he_symm.2.2.1⟩; simp at h⟩
    · exact ⟨fun ⟨_, h1⟩ ↦ by have h := hsub ⟨1, h1, he_symm.2.1⟩; simp at h,
        fun ⟨h1, _⟩ ↦ by have h := hsub ⟨1, h1, he_symm.2.1⟩; simp at h,
        fun ⟨_, h3⟩ ↦ by have h := hsub ⟨3, h3, he_symm.2.2.2⟩; simp at h⟩

/-- The $4$-vertex path graph $P_4$ has unlabeled NF-number `1`. -/
theorem nfNumber_pathFourGraph : nfNumber (edgeComplex pathFourGraph) = 1 := by
  refine nfNumber_eq_iff.mpr ⟨Nat.one_pos, ?_, fun k hk0 hk ↦ by omega⟩
  rw [Function.iterate_one, nfOperator_edgeComplex_pathFourGraph_eq_mapEquiv]
  exact isComplexIso_iff.mpr ⟨pathFourCyclePerm.symm, mapEquiv_symm_apply _ _⟩

/-- The $4$-vertex path graph $P_4$ has labeled NF-period `2` on `Fin 4`. -/
theorem labeledNFPeriod_pathFourGraph : labeledNFPeriod (edgeComplex pathFourGraph) = 2 := by
  refine labeledNFPeriod_eq_iff.mpr ⟨by decide, ?_, fun k hk0 hk ↦ ?_⟩
  · have hsq_val : ∀ i : Fin 4, (pathFourCyclePerm.trans pathFourCyclePerm) i = 3 - i := by
      intro i; fin_cases i <;> decide
    let hsq_iso : pathFourGraph ≃g pathFourGraph :=
      { toEquiv := pathFourCyclePerm.trans pathFourCyclePerm
        map_rel_iff' := fun {i j} ↦ by
          fin_cases i <;> fin_cases j <;> simp [pathFourGraph, hsq_val] }
    calc
      nfOperator^[2] (edgeComplex pathFourGraph) =
          nfOperator (mapEquiv pathFourCyclePerm (edgeComplex pathFourGraph)) := by
          rw [Function.iterate_succ_apply', Function.iterate_one,
            nfOperator_edgeComplex_pathFourGraph_eq_mapEquiv]
      _ = mapEquiv hsq_iso.toEquiv (edgeComplex pathFourGraph) := by
          rw [mapEquiv_nfOperator, nfOperator_edgeComplex_pathFourGraph_eq_mapEquiv, mapEquiv_trans]
      _ = edgeComplex pathFourGraph := mapEquiv_edgeComplex_of_iso hsq_iso
  · obtain rfl : k = 1 := by omega
    rw [Function.iterate_one]; intro heq
    have hmem : ({0, 1} : Finset (Fin 4)) ∈ edgeComplex pathFourGraph :=
      ⟨0, 1, Or.inl rfl, fun x hx ↦ by simpa using hx⟩
    rw [← heq, mem_nfOperator_iff, facetFinset_edgeComplex_pathFourGraph] at hmem
    exact hmem {0, 1} (by simp) Finset.Subset.rfl

end GraphsAndExamples

end Papers.arxiv_2605_30781

end

