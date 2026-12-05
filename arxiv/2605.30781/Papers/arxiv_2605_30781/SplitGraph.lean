module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Bilal Ahmad Rather, "The NF-operator and the NF-Numbers of Simplicial Complexes",
   arXiv:2605.30781 (v1), https://arxiv.org/abs/2605.30781. Original paper copyright (c) 2026
   Bilal Ahmad Rather, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   licensor is implied. See README.md. -/

public import Mathlib.Algebra.Group.End
public import Papers.arxiv_2605_30781.Basic

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.Rotate
import Mathlib.Logic.Function.Iterate

/-!
# Complete Split Graphs, $\mathfrak{S}_A \times \mathfrak{S}_B$-Symmetry, and Boundary Words

This module formalizes the first part of Section 4 of `arXiv:2605.30781v1` for the complete split
graph $S_{n,m} = K_n \vee \overline{K}_m$ (`2 ≤ n`, `1 ≤ m`) on `Fin n ⊕ Fin m`:

1. **Complete split graph $S_{n,m}$ and its first two NF-iterates**:
   `Papers.«arxiv-2605.30781».completeSplitGraph`,
   `Papers.«arxiv-2605.30781».mem_minCoverFinset_completeSplitGraph_iff`,
   `Papers.«arxiv-2605.30781».facetFinset_nf1_completeSplitGraph`, and
   `Papers.«arxiv-2605.30781».facetFinset_nf2_completeSplitGraph`.
2. **$\mathfrak{S}_A \times \mathfrak{S}_B$-symmetry, face types, order ideals, and rowmotion**:
   `Papers.«arxiv-2605.30781».splitSymmSubgroup`, `Papers.«arxiv-2605.30781».faceType`,
   `Papers.«arxiv-2605.30781».typeClass`,
   `Papers.«arxiv-2605.30781».facetTypeSet`, `Papers.«arxiv-2605.30781».minCoverTypeSet`,
   `Papers.«arxiv-2605.30781».mem_facetFinset_typeClass_of_isSubgroupInvariant`,
   `Papers.«arxiv-2605.30781».isAntichain_facetTypeSet`, `Papers.«arxiv-2605.30781».rectFinset`,
   `Papers.«arxiv-2605.30781».rectInvolution`, `Papers.«arxiv-2605.30781».rectOrderIdeal`,
   `Papers.«arxiv-2605.30781».rectRowmotion`,
   `Papers.«arxiv-2605.30781».isComplexCover_iff_faceType_notMem_rectOrderIdeal`,
   `Papers.«arxiv-2605.30781».minCoverTypeSet_eq_rectRowmotion`, and
   `Papers.«arxiv-2605.30781».facetTypeSet_nfOperator_eq`.
3. **Ferrers boundary words and the `\label{lem:rowmotion-rotation}` counterexample**:
   `Papers.«arxiv-2605.30781».BoundaryStep`, `Papers.«arxiv-2605.30781».ferrersWord`,
   `Papers.«arxiv-2605.30781».wordRot`,
   `Papers.«arxiv-2605.30781».mem_rectRowmotion_iff_innerCorner`,
   `Papers.«arxiv-2605.30781».ferrersWord_initialIdeal_completeSplitGraph`, and
   `Papers.«arxiv-2605.30781».not_rowmotion_eq_wordRot_split`.

The closed-form NF-orbit (`Papers.«arxiv-2605.30781».nfNumber_completeSplitGraph`) and the worked
`S_{3,2}`
example (`\label{ex:S32}`) are formalized in `Papers.«arxiv-2605.30781».SplitGraphOrbit`.

## Main declarations

- `Papers.«arxiv-2605.30781».completeSplitGraph`,
  `Papers.«arxiv-2605.30781».mem_minCoverFinset_completeSplitGraph_iff`,
  `Papers.«arxiv-2605.30781».minCoverFinset_completeSplitGraph`,
  `Papers.«arxiv-2605.30781».facetFinset_nf1_completeSplitGraph`,
  `Papers.«arxiv-2605.30781».facetFinset_nf2_completeSplitGraph`.
- `Papers.«arxiv-2605.30781».splitSymmSubgroup`,
  `Papers.«arxiv-2605.30781».isSubgroupInvariant_edgeComplex_completeSplitGraph`,
  `Papers.«arxiv-2605.30781».isSubgroupInvariant_iterate_nfOperator_completeSplitGraph`,
  `Papers.«arxiv-2605.30781».faceType`, `Papers.«arxiv-2605.30781».typeClass`,
  `Papers.«arxiv-2605.30781».facetTypeSet`,
  `Papers.«arxiv-2605.30781».minCoverTypeSet`,
  `Papers.«arxiv-2605.30781».exists_mem_splitSymmSubgroup_map_eq`,
  `Papers.«arxiv-2605.30781».mem_facetFinset_typeClass_of_isSubgroupInvariant`,
  `Papers.«arxiv-2605.30781».facetFinset_eq_biUnion_typeClass`,
  `Papers.«arxiv-2605.30781».isAntichain_facetTypeSet`.
- `Papers.«arxiv-2605.30781».rectFinset`, `Papers.«arxiv-2605.30781».rectInvolution`,
  `Papers.«arxiv-2605.30781».rectOrderIdeal`, `Papers.«arxiv-2605.30781».rectRowmotion`,
  `Papers.«arxiv-2605.30781».mem_rectRowmotion_iff_innerCorner`,
  `Papers.«arxiv-2605.30781».isComplexCover_iff_faceType_notMem_rectOrderIdeal`,
  `Papers.«arxiv-2605.30781».minCoverTypeSet_eq_rectRowmotion`,
  `Papers.«arxiv-2605.30781».facetTypeSet_nfOperator_eq`.
- `Papers.«arxiv-2605.30781».BoundaryStep`, `Papers.«arxiv-2605.30781».ferrersWord`,
  `Papers.«arxiv-2605.30781».wordRot`,
  `Papers.«arxiv-2605.30781».ferrersWord_initialIdeal_completeSplitGraph`,
  `Papers.«arxiv-2605.30781».not_rowmotion_eq_wordRot_split`.

## Source correspondence

Source file: `Nf_number_of_simplicial_complex.tex`.

- `\label{section 4}`, line 548: `Papers.«arxiv-2605.30781».completeSplitGraph`.
- `\label{lem:mincov-split}` (lines 550–553):
  `Papers.«arxiv-2605.30781».mem_minCoverFinset_completeSplitGraph_iff`,
  `Papers.«arxiv-2605.30781».minCoverFinset_completeSplitGraph`.
- `\label{prop:NF1-split}` (lines 577–584):
  `Papers.«arxiv-2605.30781».facetFinset_nf1_completeSplitGraph`,
  `Papers.«arxiv-2605.30781».mem_facetFinset_nf1_completeSplitGraph_iff`.
- `\label{prop:NF2-split}` (lines 595–601):
  `Papers.«arxiv-2605.30781».facetFinset_nf2_completeSplitGraph`,
  `Papers.«arxiv-2605.30781».mem_facetFinset_nf2_completeSplitGraph_iff`.
- Section 4, lines 614–619 and `\label{lem:equivariance}` (lines 622–627):
  `Papers.«arxiv-2605.30781».splitSymmSubgroup`,
  `Papers.«arxiv-2605.30781».isSubgroupInvariant_edgeComplex_completeSplitGraph`,
  `Papers.«arxiv-2605.30781».isSubgroupInvariant_iterate_nfOperator_completeSplitGraph`.
- `\label{lem:type-union}` (lines 652–657) and `\label{lem:alpha-antichain}` (lines 673–677):
  `Papers.«arxiv-2605.30781».faceType`, `Papers.«arxiv-2605.30781».typeClass`,
  `Papers.«arxiv-2605.30781».facetTypeSet`,
  `Papers.«arxiv-2605.30781».exists_mem_splitSymmSubgroup_map_eq`,
  `Papers.«arxiv-2605.30781».mem_facetFinset_typeClass_of_isSubgroupInvariant`,
  `Papers.«arxiv-2605.30781».facetFinset_eq_biUnion_typeClass`,
  `Papers.«arxiv-2605.30781».isAntichain_facetTypeSet`.
- `\label{lem:covers-as-ideal}` (lines 699–704) and `\label{lem:type-update}` (lines 720–723):
  `Papers.«arxiv-2605.30781».rectFinset`, `Papers.«arxiv-2605.30781».rectInvolution`,
  `Papers.«arxiv-2605.30781».rectOrderIdeal`, `Papers.«arxiv-2605.30781».rectRowmotion`,
  `Papers.«arxiv-2605.30781».isComplexCover_iff_faceType_notMem_rectOrderIdeal`,
  `Papers.«arxiv-2605.30781».minCoverTypeSet_eq_rectRowmotion`,
  `Papers.«arxiv-2605.30781».facetTypeSet_nfOperator_eq`.
- `\label{lem:rowmotion-rotation}` (lines 737–749) and `\eqref{eq:initial-word-split}`
  (lines 775–778): `Papers.«arxiv-2605.30781».BoundaryStep`,
  `Papers.«arxiv-2605.30781».ferrersWord`, `Papers.«arxiv-2605.30781».wordRot`,
  `Papers.«arxiv-2605.30781».mem_rectRowmotion_iff_innerCorner`,
  `Papers.«arxiv-2605.30781».ferrersWord_initialIdeal_completeSplitGraph`,
  `Papers.«arxiv-2605.30781».not_rowmotion_eq_wordRot_split`.
-/

public section

namespace Papers.arxiv_2605_30781

/-! ### 1. Complete Split Graph $S_{n,m}$ and First Two NF-Iterates -/

section CompleteSplitGraph

private lemma mem_facetFinset_nfOperator_sum_iff {n m : ℕ}
    {Δ : LowerSet (Finset (Fin n ⊕ Fin m))} {F : Finset (Fin n ⊕ Fin m)} :
    F ∈ facetFinset (nfOperator Δ) ↔ Finset.univ \ F ∈ minCoverFinset Δ := by
  classical
  convert (mem_facetFinset_nfOperator_iff (Δ := Δ) (F := F))

private lemma isComplexCover_sum_iff {n m : ℕ}
    {Δ : LowerSet (Finset (Fin n ⊕ Fin m))} {C : Finset (Fin n ⊕ Fin m)} :
    IsComplexCover Δ C ↔ ∀ F ∈ facetFinset Δ, (C ∩ F).Nonempty := by
  classical
  convert (isComplexCover_iff (Δ := Δ) (C := C))

/-- The complete split graph $S_{n,m} = K_n \vee \overline{K}_m$ on `Fin n ⊕ Fin m`, where
`A = Sum.inl '' univ` (`Fin n`) spans a clique, `B = Sum.inr '' univ` (`Fin m`) is an independent
set, and all cross edges between `Sum.inl i` and `Sum.inr j` are present. -/
def completeSplitGraph (n m : ℕ) : SimpleGraph (Fin n ⊕ Fin m) where
  Adj u v := (u.isLeft ∨ v.isLeft) ∧ u ≠ v
  symm := ⟨fun _ _ ⟨hlr, hne⟩ ↦ ⟨hlr.symm, hne.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

/-- Definitional formula for `Papers.«arxiv-2605.30781».completeSplitGraph`. -/
lemma completeSplitGraph_def (n m : ℕ) :
    completeSplitGraph n m =
      { Adj := fun u v ↦ (u.isLeft ∨ v.isLeft) ∧ u ≠ v
        symm := ⟨fun _ _ ⟨hlr, hne⟩ ↦ ⟨hlr.symm, hne.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.2 rfl⟩ } := (rfl)

/-- Adjacency in `completeSplitGraph n m`: two distinct vertices are adjacent iff at least one lies
in the clique `Fin n`. -/
@[simp, grind =] lemma completeSplitGraph_adj {n m : ℕ} {u v : Fin n ⊕ Fin m} :
    (completeSplitGraph n m).Adj u v ↔ (u.isLeft ∨ v.isLeft) ∧ u ≠ v := Iff.rfl

lemma completeSplitGraph_adj_inl_inl {n m : ℕ} {i i' : Fin n} :
    (completeSplitGraph n m).Adj (Sum.inl i) (Sum.inl i') ↔ i ≠ i' := by
  simp [completeSplitGraph_adj]

lemma completeSplitGraph_adj_inl_inr {n m : ℕ} (i : Fin n) (j : Fin m) :
    (completeSplitGraph n m).Adj (Sum.inl i) (Sum.inr j) := by
  simp [completeSplitGraph_adj]

lemma completeSplitGraph_adj_inr_inl {n m : ℕ} (j : Fin m) (i : Fin n) :
    (completeSplitGraph n m).Adj (Sum.inr j) (Sum.inl i) := by
  simp [completeSplitGraph_adj]

lemma not_completeSplitGraph_adj_inr_inr {n m : ℕ} (j j' : Fin m) :
    ¬ (completeSplitGraph n m).Adj (Sum.inr j) (Sum.inr j') := by
  simp [completeSplitGraph_adj]

private lemma isVertexCover_completeSplitGraph_iff {n m : ℕ} (hn : 2 ≤ n)
    {C : Finset (Fin n ⊕ Fin m)} :
    (completeSplitGraph n m).IsVertexCover (C : Set (Fin n ⊕ Fin m)) ↔
      Finset.image Sum.inl Finset.univ ⊆ C ∨
        ∃ i : Fin n, Finset.univ \ {Sum.inl i} ⊆ C := by
  refine ⟨fun hcov ↦ ?_, ?_⟩
  · by_cases hall : ∀ i : Fin n, Sum.inl i ∈ C
    · exact Or.inl fun x hx ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp hx; hi ▸ hall i
    · push Not at hall
      have htop : (⊤ : SimpleGraph (Fin n)).IsVertexCover
          ((Finset.univ.filter fun i : Fin n ↦ Sum.inl i ∈ C : Finset (Fin n)) : Set (Fin n)) :=
        fun i i' hii' ↦ (hcov (completeSplitGraph_adj_inl_inl.mpr
          ((SimpleGraph.top_adj i i').mp hii'))).imp
            (fun hi ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
            (fun hi' ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ i', hi'⟩))
      obtain ⟨D, hDC, hDmin⟩ := exists_subset_isMinComplexCover
        (isComplexCover_edgeComplex_iff.mpr htop)
      have htop_iff : (⊤ : SimpleGraph (Fin n)).IsMinimalVertexCover (D : Set (Fin n)) ↔
          ∃ v : Fin n, D = Finset.univ.erase v := by
        classical
        convert (isMinimalVertexCover_completeGraph_iff (V := Fin n) (by simpa using hn) D)
      obtain ⟨i, rfl⟩ := htop_iff.mp
        (mem_minCoverFinset_edgeComplex_iff.mp (mem_minCoverFinset_iff.mpr hDmin))
      have hiC : Sum.inl i ∉ C := by
        obtain ⟨i₀, hi₀⟩ := hall
        by_cases hii₀ : i₀ = i
        · exact hii₀ ▸ hi₀
        · exact (hi₀ (Finset.mem_filter.mp
            (hDC (Finset.mem_erase.mpr ⟨hii₀, Finset.mem_univ i₀⟩))).2).elim
      refine Or.inr ⟨i, fun x hx ↦ ?_⟩
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hx
      rcases x with i' | j
      · exact (Finset.mem_filter.mp (hDC (Finset.mem_erase.mpr
          ⟨fun h ↦ hx.2 (congrArg Sum.inl h), Finset.mem_univ i'⟩))).2
      · exact (hcov (completeSplitGraph_adj_inl_inr i j)).resolve_left hiC
  · rintro (hsub | ⟨i, hsub⟩) u v hadj
    · rcases u with i | j
      · exact Or.inl (hsub (Finset.mem_image_of_mem Sum.inl (Finset.mem_univ i)))
      · rcases v with i' | j'
        · exact Or.inr (hsub (Finset.mem_image_of_mem Sum.inl (Finset.mem_univ i')))
        · exact (not_completeSplitGraph_adj_inr_inr j j' hadj).elim
    · by_cases hu : u = Sum.inl i
      · exact Or.inr (hsub (Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ v, fun hv ↦ hadj.ne (hu.trans (Finset.mem_singleton.mp hv).symm)⟩))
      · exact Or.inl (hsub (Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ u, fun hu' ↦ hu (Finset.mem_singleton.mp hu')⟩))

/-- Minimal vertex covers of `edgeComplex (completeSplitGraph n m)` (`2 ≤ n`, `1 ≤ m`): they are
precisely the clique `A = image Sum.inl univ` and `univ \ {Sum.inl i}` for `i : Fin n`. -/
theorem mem_minCoverFinset_completeSplitGraph_iff {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    {C : Finset (Fin n ⊕ Fin m)} :
    C ∈ minCoverFinset (edgeComplex (completeSplitGraph n m)) ↔
      C = Finset.image Sum.inl Finset.univ ∨
        ∃ i : Fin n, C = Finset.univ \ {Sum.inl i} := by
  rw [mem_minCoverFinset_edgeComplex_iff, SimpleGraph.isMinimalVertexCover_iff]
  have hA_cov : (completeSplitGraph n m).IsVertexCover
      ((Finset.image Sum.inl Finset.univ : Finset (Fin n ⊕ Fin m)) : Set (Fin n ⊕ Fin m)) :=
    (isVertexCover_completeSplitGraph_iff hn).mpr (Or.inl Finset.Subset.rfl)
  have hB_cov : ∀ i : Fin n, (completeSplitGraph n m).IsVertexCover
      ((Finset.univ \ {Sum.inl i} : Finset (Fin n ⊕ Fin m)) : Set (Fin n ⊕ Fin m)) :=
    fun i ↦ (isVertexCover_completeSplitGraph_iff hn).mpr (Or.inr ⟨i, Finset.Subset.rfl⟩)
  have hA_not_B : ∀ i : Fin n,
      ¬ (Finset.univ : Finset (Fin n ⊕ Fin m)) \ {Sum.inl i} ⊆
        Finset.image Sum.inl Finset.univ := fun i hsub ↦ by
    have h := hsub (by simp : (Sum.inr ⟨0, hm⟩ : Fin n ⊕ Fin m) ∈ Finset.univ \ {Sum.inl i})
    simp at h
  have hB_not_A : ∀ i : Fin n,
      ¬ (Finset.image Sum.inl Finset.univ : Finset (Fin n ⊕ Fin m)) ⊆
        Finset.univ \ {Sum.inl i} := fun i hsub ↦ by
    have h := hsub (Finset.mem_image_of_mem Sum.inl (Finset.mem_univ i))
    simp at h
  refine ⟨fun ⟨hcov, hmin⟩ ↦ ?_, ?_⟩
  · rcases (isVertexCover_completeSplitGraph_iff hn).mp hcov with hA | ⟨i, hBi⟩
    · exact Or.inl (Finset.Subset.antisymm
        (Finset.coe_subset.mp (hmin hA_cov (Finset.coe_subset.mpr hA))) hA)
    · exact Or.inr ⟨i, Finset.Subset.antisymm
        (Finset.coe_subset.mp (hmin (hB_cov i) (Finset.coe_subset.mpr hBi))) hBi⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · refine ⟨hA_cov, fun D hD hDC ↦ ?_⟩
      classical
      have hDsub : D.toFinset ⊆ Finset.image Sum.inl Finset.univ := by
        rwa [← Finset.coe_subset, Set.coe_toFinset]
      rcases (isVertexCover_completeSplitGraph_iff hn).mp
        (by rwa [Set.coe_toFinset] :
          (completeSplitGraph n m).IsVertexCover (D.toFinset : Set (Fin n ⊕ Fin m)))
        with hA | ⟨i, hBi⟩
      · rwa [← Set.coe_toFinset D, Finset.coe_subset]
      · exact (hA_not_B i (hBi.trans hDsub)).elim
    · refine ⟨hB_cov i, fun D hD hDC ↦ ?_⟩
      classical
      have hDsub : D.toFinset ⊆ Finset.univ \ {Sum.inl i} := by
        rwa [← Finset.coe_subset, Set.coe_toFinset]
      rcases (isVertexCover_completeSplitGraph_iff hn).mp
        (by rwa [Set.coe_toFinset] :
          (completeSplitGraph n m).IsVertexCover (D.toFinset : Set (Fin n ⊕ Fin m)))
        with hA | ⟨i', hBi'⟩
      · exact (hB_not_A i (hA.trans hDsub)).elim
      · by_cases hii' : i' = i
        · subst hii'; rwa [← Set.coe_toFinset D, Finset.coe_subset]
        · have hmem : (Sum.inl i : Fin n ⊕ Fin m) ∈ Finset.univ \ {Sum.inl i'} := by
            simp [Ne.symm hii']
          have hs := hDsub (hBi' hmem)
          simp at hs

/-- Explicit finset formula for `minCoverFinset (edgeComplex (completeSplitGraph n m))`. -/
theorem minCoverFinset_completeSplitGraph {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    minCoverFinset (edgeComplex (completeSplitGraph n m)) =
      insert (Finset.image Sum.inl Finset.univ)
        (Finset.image
          (fun i : Fin n ↦ (Finset.univ : Finset (Fin n ⊕ Fin m)) \ {Sum.inl i}) Finset.univ) := by
  ext C
  rw [mem_minCoverFinset_completeSplitGraph_iff hn hm, Finset.mem_insert, Finset.mem_image]
  simp [eq_comm]

/-- Membership characterization of the facets of `nfOperator (edgeComplex (completeSplitGraph n m))`
(`2 ≤ n`, `1 ≤ m`): they are `B = image Sum.inr univ` and `{Sum.inl i}` for `i : Fin n`. -/
theorem mem_facetFinset_nf1_completeSplitGraph_iff {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    {F : Finset (Fin n ⊕ Fin m)} :
    F ∈ facetFinset (nfOperator (edgeComplex (completeSplitGraph n m))) ↔
      F = Finset.image Sum.inr Finset.univ ∨ ∃ i : Fin n, F = {Sum.inl i} := by
  rw [mem_facetFinset_nfOperator_sum_iff, mem_minCoverFinset_completeSplitGraph_iff hn hm]
  have hcomplA : Finset.univ \ (Finset.image Sum.inl Finset.univ : Finset (Fin n ⊕ Fin m)) =
      Finset.image Sum.inr Finset.univ := by ext x; rcases x with i | j <;> simp
  refine ⟨?_, ?_⟩
  · rintro (hA | ⟨i, hi⟩)
    · exact Or.inl (by rw [← Finset.sdiff_sdiff_eq_self (Finset.subset_univ F), hA, hcomplA])
    · exact Or.inr ⟨i, by rw [← Finset.sdiff_sdiff_eq_self (Finset.subset_univ F), hi,
        Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact Or.inl (by rw [← hcomplA, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)])
    · exact Or.inr ⟨i, rfl⟩

/-- Facets of the first NF-iterate `nfOperator (edgeComplex (completeSplitGraph n m))` (`2 ≤ n`,
`1 ≤ m`): `{image Sum.inr univ} ∪ {{Sum.inl i} | i : Fin n}`. -/
theorem facetFinset_nf1_completeSplitGraph {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    facetFinset (nfOperator (edgeComplex (completeSplitGraph n m))) =
      insert (Finset.image Sum.inr Finset.univ)
        (Finset.image (fun i : Fin n ↦ ({Sum.inl i} : Finset (Fin n ⊕ Fin m))) Finset.univ) := by
  ext F
  rw [mem_facetFinset_nf1_completeSplitGraph_iff hn hm, Finset.mem_insert, Finset.mem_image]
  simp [eq_comm]

private lemma mem_minCoverFinset_nf1_completeSplitGraph_iff {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    {C : Finset (Fin n ⊕ Fin m)} :
    C ∈ minCoverFinset (nfOperator (edgeComplex (completeSplitGraph n m))) ↔
      ∃ j : Fin m, C = insert (Sum.inr j) (Finset.image Sum.inl Finset.univ) := by
  have hcov_iff : ∀ D : Finset (Fin n ⊕ Fin m),
      IsComplexCover (nfOperator (edgeComplex (completeSplitGraph n m))) D ↔
        Finset.image Sum.inl Finset.univ ⊆ D ∧ ∃ j : Fin m, Sum.inr j ∈ D := by
    intro D; rw [isComplexCover_sum_iff]
    refine ⟨fun h ↦ ⟨fun x hx ↦ ?_, ?_⟩, fun ⟨hA, j, hj⟩ F hF ↦ ?_⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨w, hw⟩ := h {Sum.inl i}
        ((mem_facetFinset_nf1_completeSplitGraph_iff hn hm).mpr (Or.inr ⟨i, rfl⟩))
      rw [Finset.mem_inter, Finset.mem_singleton] at hw; exact hw.2 ▸ hw.1
    · obtain ⟨w, hw⟩ := h (Finset.image Sum.inr Finset.univ)
        ((mem_facetFinset_nf1_completeSplitGraph_iff hn hm).mpr (Or.inl rfl))
      rw [Finset.mem_inter, Finset.mem_image] at hw
      obtain ⟨j, _, rfl⟩ := hw.2; exact ⟨j, hw.1⟩
    · rcases (mem_facetFinset_nf1_completeSplitGraph_iff hn hm).mp hF with rfl | ⟨i, rfl⟩
      · exact ⟨Sum.inr j, Finset.mem_inter.mpr
          ⟨hj, Finset.mem_image_of_mem Sum.inr (Finset.mem_univ j)⟩⟩
      · exact ⟨Sum.inl i, Finset.mem_inter.mpr
          ⟨hA (Finset.mem_image_of_mem Sum.inl (Finset.mem_univ i)),
            Finset.mem_singleton_self _⟩⟩
  rw [mem_minCoverFinset_iff, isMinComplexCover_iff]
  refine ⟨fun ⟨hcov, hmin⟩ ↦ ?_, ?_⟩
  · obtain ⟨hA, j, hj⟩ := (hcov_iff C).mp hcov
    have hsub : insert (Sum.inr j) (Finset.image Sum.inl Finset.univ) ⊆ C :=
      Finset.insert_subset hj hA
    exact ⟨j, Finset.Subset.antisymm (hmin
      ((hcov_iff _).mpr ⟨Finset.subset_insert _ _, j, Finset.mem_insert_self _ _⟩) hsub) hsub⟩
  · rintro ⟨j, rfl⟩
    refine ⟨(hcov_iff _).mpr ⟨Finset.subset_insert _ _, j, Finset.mem_insert_self _ _⟩,
      fun D hD hDC ↦ ?_⟩
    obtain ⟨hDA, j', hj'D⟩ := (hcov_iff D).mp hD
    rcases Finset.mem_insert.mp (hDC hj'D) with hjj' | hj'A
    · rw [Sum.inr.injEq] at hjj'; exact Finset.insert_subset (hjj' ▸ hj'D) hDA
    · simp at hj'A

/-- Membership characterization of the facets of
`nfOperator^[2] (edgeComplex (completeSplitGraph n m))` (`2 ≤ n`, `1 ≤ m`). -/
theorem mem_facetFinset_nf2_completeSplitGraph_iff {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    {F : Finset (Fin n ⊕ Fin m)} :
    F ∈ facetFinset (nfOperator^[2] (edgeComplex (completeSplitGraph n m))) ↔
      ∃ j : Fin m, F = Finset.image Sum.inr (Finset.univ.erase j) := by
  rw [Function.iterate_succ_apply', Function.iterate_one, mem_facetFinset_nfOperator_sum_iff,
    mem_minCoverFinset_nf1_completeSplitGraph_iff hn hm]
  have hsdiff : ∀ j : Fin m,
      Finset.univ \ (insert (Sum.inr j) (Finset.image Sum.inl Finset.univ) :
        Finset (Fin n ⊕ Fin m)) = Finset.image Sum.inr (Finset.univ.erase j) := by
    intro j; ext x; rcases x with i | j' <;> simp
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨j, by rw [← Finset.sdiff_sdiff_eq_self (Finset.subset_univ F), hj,
      hsdiff j]⟩,
    fun ⟨j, hj⟩ ↦ ⟨j, by rw [hj, ← hsdiff j, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]⟩⟩

/-- Facets of the second NF-iterate `nfOperator^[2] (edgeComplex (completeSplitGraph n m))`
(`2 ≤ n`, `1 ≤ m`): `{image Sum.inr (univ.erase j) | j : Fin m}`. -/
theorem facetFinset_nf2_completeSplitGraph {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    facetFinset (nfOperator^[2] (edgeComplex (completeSplitGraph n m))) =
      Finset.image (fun j : Fin m ↦ Finset.image Sum.inr (Finset.univ.erase j)) Finset.univ := by
  ext F
  rw [mem_facetFinset_nf2_completeSplitGraph_iff hn hm, Finset.mem_image]
  simp [eq_comm]

end CompleteSplitGraph

/-! ### 2. $\mathfrak{S}_A \times \mathfrak{S}_B$-Symmetry, Types, Ideals, and Rowmotion -/

section SymmetryTypesAndRowmotion

/-- The subgroup $\mathfrak{S}_A \times \mathfrak{S}_B \le \mathrm{Perm}(\mathrm{Fin}\,n \oplus
\mathrm{Fin}\,m)$ permuting `Fin n` and `Fin m` independently via `Equiv.sumCongr`. -/
def splitSymmSubgroup (n m : ℕ) : Subgroup (Equiv.Perm (Fin n ⊕ Fin m)) :=
  (Equiv.Perm.sumCongrHom (Fin n) (Fin m)).range

/-- Definitional formula for `Papers.«arxiv-2605.30781».splitSymmSubgroup`. -/
lemma splitSymmSubgroup_def (n m : ℕ) :
    splitSymmSubgroup n m = (Equiv.Perm.sumCongrHom (Fin n) (Fin m)).range := (rfl)

/-- Membership in `splitSymmSubgroup n m`: `g ∈ splitSymmSubgroup n m` iff `g = sumCongr eA eB`
for permutations `eA : Perm (Fin n)` and `eB : Perm (Fin m)`. -/
@[simp, grind =] lemma mem_splitSymmSubgroup_iff {n m : ℕ} {g : Equiv.Perm (Fin n ⊕ Fin m)} :
    g ∈ splitSymmSubgroup n m ↔
      ∃ (eA : Equiv.Perm (Fin n)) (eB : Equiv.Perm (Fin m)), Equiv.sumCongr eA eB = g := by
  simp [splitSymmSubgroup_def, MonoidHom.mem_range, Prod.exists]

lemma sumCongr_mem_splitSymmSubgroup {n m : ℕ} (eA : Equiv.Perm (Fin n))
    (eB : Equiv.Perm (Fin m)) : Equiv.sumCongr eA eB ∈ splitSymmSubgroup n m :=
  mem_splitSymmSubgroup_iff.mpr ⟨eA, eB, rfl⟩

/-- The edge complex of `completeSplitGraph n m` is invariant under `splitSymmSubgroup n m`. -/
theorem isSubgroupInvariant_edgeComplex_completeSplitGraph (n m : ℕ) :
    IsSubgroupInvariant (splitSymmSubgroup n m) (edgeComplex (completeSplitGraph n m)) := by
  rw [isSubgroupInvariant_def]
  intro g hg
  obtain ⟨eA, eB, rfl⟩ := mem_splitSymmSubgroup_iff.mp hg
  exact mapEquiv_edgeComplex_of_iso
    { toEquiv := Equiv.sumCongr eA eB
      map_rel_iff' := fun {u v} ↦ by
        rcases u with i | j <;> rcases v with i' | j' <;> simp [completeSplitGraph_adj] }

/-- Every NF-iterate `nfOperator^[k] (edgeComplex (completeSplitGraph n m))` is invariant under
`splitSymmSubgroup n m`. -/
theorem isSubgroupInvariant_iterate_nfOperator_completeSplitGraph (n m k : ℕ) :
    IsSubgroupInvariant (splitSymmSubgroup n m)
      (nfOperator^[k] (edgeComplex (completeSplitGraph n m))) :=
  (isSubgroupInvariant_edgeComplex_completeSplitGraph n m).iterate_nfOperator k

/-- Type `(|F ∩ A|, |F ∩ B|) : ℕ × ℕ` of a vertex subset `F : Finset (Fin n ⊕ Fin m)`. -/
def faceType {n m : ℕ} (F : Finset (Fin n ⊕ Fin m)) : ℕ × ℕ :=
  ((F.filter (fun x ↦ x.isLeft)).card, (F.filter (fun x ↦ x.isRight)).card)

/-- Definitional formula for `Papers.«arxiv-2605.30781».faceType`. -/
lemma faceType_def {n m : ℕ} (F : Finset (Fin n ⊕ Fin m)) :
    faceType F =
      ((F.filter (fun x ↦ x.isLeft)).card, (F.filter (fun x ↦ x.isRight)).card) := (rfl)

@[simp, grind =] lemma faceType_fst {n m : ℕ} (F : Finset (Fin n ⊕ Fin m)) :
    (faceType F).1 = (F.filter (fun x ↦ x.isLeft)).card := (rfl)

@[simp, grind =] lemma faceType_snd {n m : ℕ} (F : Finset (Fin n ⊕ Fin m)) :
    (faceType F).2 = (F.filter (fun x ↦ x.isRight)).card := (rfl)

@[simp] lemma faceType_empty {n m : ℕ} : faceType (∅ : Finset (Fin n ⊕ Fin m)) = (0, 0) := by
  simp [faceType_def]

lemma faceType_fst_eq_card_filter {n m : ℕ} (F : Finset (Fin n ⊕ Fin m)) :
    (faceType F).1 = (Finset.univ.filter (fun i : Fin n ↦ Sum.inl i ∈ F)).card := by
  rw [faceType_fst, show F.filter (fun x ↦ x.isLeft) =
      (Finset.univ.filter (fun i : Fin n ↦ Sum.inl i ∈ F)).image Sum.inl from by
      ext x; rcases x with i | j <;> simp,
    Finset.card_image_of_injective _ Sum.inl_injective]

lemma faceType_snd_eq_card_filter {n m : ℕ} (F : Finset (Fin n ⊕ Fin m)) :
    (faceType F).2 = (Finset.univ.filter (fun j : Fin m ↦ Sum.inr j ∈ F)).card := by
  rw [faceType_snd, show F.filter (fun x ↦ x.isRight) =
      (Finset.univ.filter (fun j : Fin m ↦ Sum.inr j ∈ F)).image Sum.inr from by
      ext x; rcases x with i | j <;> simp,
    Finset.card_image_of_injective _ Sum.inr_injective]

/-- The first coordinate of `faceType F` never exceeds `n`. -/
theorem faceType_fst_le {n m : ℕ} (F : Finset (Fin n ⊕ Fin m)) : (faceType F).1 ≤ n := by
  rw [faceType_fst_eq_card_filter]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- The second coordinate of `faceType F` never exceeds `m`. -/
theorem faceType_snd_le {n m : ℕ} (F : Finset (Fin n ⊕ Fin m)) : (faceType F).2 ≤ m := by
  rw [faceType_snd_eq_card_filter]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)

/-- The cardinality of `F` is the sum of the coordinates of `faceType F`. -/
theorem card_eq_faceType_add {n m : ℕ} (F : Finset (Fin n ⊕ Fin m)) :
    F.card = (faceType F).1 + (faceType F).2 := by
  rw [faceType_fst, faceType_snd, ← Finset.card_union_of_disjoint
    (Finset.disjoint_filter.mpr fun x _ hl hr ↦ by rcases x with i | j <;> simp at hl hr)]
  congr 1; ext x; rcases x with i | j <;> simp

@[simp] lemma faceType_univ {n m : ℕ} :
    faceType (Finset.univ : Finset (Fin n ⊕ Fin m)) = (n, m) := by
  ext
  · rw [faceType_fst_eq_card_filter]; simp
  · rw [faceType_snd_eq_card_filter]; simp

/-- Complementation in `Fin n ⊕ Fin m` sends `faceType F = (a, b)` to `(n - a, m - b)`. -/
@[simp] theorem faceType_sdiff_univ {n m : ℕ} (F : Finset (Fin n ⊕ Fin m)) :
    faceType (Finset.univ \ F) = (n - (faceType F).1, m - (faceType F).2) := by
  ext <;> dsimp
  · rw [faceType_fst_eq_card_filter, faceType_fst_eq_card_filter,
      show (Finset.univ.filter fun i : Fin n ↦ Sum.inl i ∈ Finset.univ \ F) =
        Finset.univ \ (Finset.univ.filter fun i : Fin n ↦ Sum.inl i ∈ F) from by ext i; simp,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  · rw [faceType_snd_eq_card_filter, faceType_snd_eq_card_filter,
      show (Finset.univ.filter fun j : Fin m ↦ Sum.inr j ∈ Finset.univ \ F) =
        Finset.univ \ (Finset.univ.filter fun j : Fin m ↦ Sum.inr j ∈ F) from by ext j; simp,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]

/-- Permutations in `splitSymmSubgroup n m` preserve `faceType`. -/
theorem faceType_map_of_mem_splitSymmSubgroup {n m : ℕ} {g : Equiv.Perm (Fin n ⊕ Fin m)}
    (hg : g ∈ splitSymmSubgroup n m) (F : Finset (Fin n ⊕ Fin m)) :
    faceType (F.map g.toEmbedding) = faceType F := by
  obtain ⟨eA, eB, rfl⟩ := mem_splitSymmSubgroup_iff.mp hg
  ext
  · rw [faceType_fst, faceType_fst, show
        (F.map (Equiv.sumCongr eA eB).toEmbedding).filter (fun x ↦ x.isLeft) =
          (F.filter (fun x ↦ x.isLeft)).map (Equiv.sumCongr eA eB).toEmbedding from by
          ext x; rcases x with i | j <;> simp [Finset.mem_map_equiv],
      Finset.card_map]
  · rw [faceType_snd, faceType_snd, show
        (F.map (Equiv.sumCongr eA eB).toEmbedding).filter (fun x ↦ x.isRight) =
          (F.filter (fun x ↦ x.isRight)).map (Equiv.sumCongr eA eB).toEmbedding from by
          ext x; rcases x with i | j <;> simp [Finset.mem_map_equiv],
      Finset.card_map]

lemma faceType_pair_inl_inl {n m : ℕ} {i i' : Fin n} (h : i ≠ i') :
    faceType ({Sum.inl i, Sum.inl i'} : Finset (Fin n ⊕ Fin m)) = (2, 0) := by
  have h1 : ({Sum.inl i, Sum.inl i'} : Finset (Fin n ⊕ Fin m)).filter (fun x ↦ x.isLeft) =
      {Sum.inl i, Sum.inl i'} := by
    rw [Finset.filter_eq_self]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> rfl
  have h2 : ({Sum.inl i, Sum.inl i'} : Finset (Fin n ⊕ Fin m)).filter (fun x ↦ x.isRight) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp
  ext
  · rw [faceType_fst, h1, Finset.card_pair (by simpa using h)]
  · rw [faceType_snd, h2, Finset.card_empty]

lemma faceType_pair_inl_inr {n m : ℕ} (i : Fin n) (j : Fin m) :
    faceType ({Sum.inl i, Sum.inr j} : Finset (Fin n ⊕ Fin m)) = (1, 1) := by
  have h1 : ({Sum.inl i, Sum.inr j} : Finset (Fin n ⊕ Fin m)).filter (fun x ↦ x.isLeft) =
      {Sum.inl i} := by ext x; rcases x with a | b <;> simp
  have h2 : ({Sum.inl i, Sum.inr j} : Finset (Fin n ⊕ Fin m)).filter (fun x ↦ x.isRight) =
      {Sum.inr j} := by ext x; rcases x with a | b <;> simp
  ext
  · rw [faceType_fst, h1, Finset.card_singleton]
  · rw [faceType_snd, h2, Finset.card_singleton]

lemma faceType_pair_inr_inl {n m : ℕ} (j : Fin m) (i : Fin n) :
    faceType ({Sum.inr j, Sum.inl i} : Finset (Fin n ⊕ Fin m)) = (1, 1) := by
  rw [Finset.pair_comm]; exact faceType_pair_inl_inr i j

lemma faceType_pair_inr_inr_fst {n m : ℕ} (j j' : Fin m) :
    (faceType ({Sum.inr j, Sum.inr j'} : Finset (Fin n ⊕ Fin m))).1 = 0 := by
  have h1 : ({Sum.inr j, Sum.inr j'} : Finset (Fin n ⊕ Fin m)).filter (fun x ↦ x.isLeft) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp
  rw [faceType_fst, h1, Finset.card_empty]

/-- Type-class $\mathcal{M}(i, j)$ of all subsets `F ⊆ Fin n ⊕ Fin m` of `faceType F = (i, j)`. -/
def typeClass (n m i j : ℕ) : Finset (Finset (Fin n ⊕ Fin m)) :=
  Finset.univ.filter fun F ↦ faceType F = (i, j)

/-- Definitional formula for `Papers.«arxiv-2605.30781».typeClass`. -/
lemma typeClass_def (n m i j : ℕ) :
    typeClass n m i j = Finset.univ.filter fun F ↦ faceType F = (i, j) := (rfl)

/-- Membership in `typeClass n m i j` is equivalent to `faceType F = (i, j)`. -/
@[simp, grind =] lemma mem_typeClass_iff {n m i j : ℕ} {F : Finset (Fin n ⊕ Fin m)} :
    F ∈ typeClass n m i j ↔ faceType F = (i, j) := by simp [typeClass_def]

lemma exists_subset_of_type_le {n m i j : ℕ} {C : Finset (Fin n ⊕ Fin m)}
    (hi : i ≤ (Finset.univ.filter fun a : Fin n ↦ Sum.inl a ∈ C).card)
    (hj : j ≤ (Finset.univ.filter fun b : Fin m ↦ Sum.inr b ∈ C).card) :
    ∃ G ⊆ C, faceType G = (i, j) := by
  obtain ⟨sA, hsubA, hsA⟩ := Finset.exists_subset_card_eq hi
  obtain ⟨sB, hsubB, hsB⟩ := Finset.exists_subset_card_eq hj
  refine ⟨sA.image Sum.inl ∪ sB.image Sum.inr, fun x hx ↦ ?_, ?_⟩
  · rcases x with a | b
    · exact (Finset.mem_filter.mp (hsubA (by simpa using hx))).2
    · exact (Finset.mem_filter.mp (hsubB (by simpa using hx))).2
  · ext <;> dsimp
    · rw [faceType_fst_eq_card_filter,
        show (Finset.univ.filter fun a : Fin n ↦ Sum.inl a ∈ sA.image Sum.inl ∪ sB.image Sum.inr) =
          sA from by ext a; simp, hsA]
    · rw [faceType_snd_eq_card_filter,
        show (Finset.univ.filter fun b : Fin m ↦ Sum.inr b ∈ sA.image Sum.inl ∪ sB.image Sum.inr) =
          sB from by ext b; simp, hsB]

/-- `typeClass n m i j` is nonempty iff `i ≤ n` and `j ≤ m`. -/
theorem typeClass_nonempty_iff {n m i j : ℕ} :
    (typeClass n m i j).Nonempty ↔ i ≤ n ∧ j ≤ m := by
  refine ⟨fun ⟨F, hF⟩ ↦ ?_, fun ⟨hi, hj⟩ ↦ ?_⟩
  · have ht := mem_typeClass_iff.mp hF
    have ht1 : (faceType F).1 = i := congrArg Prod.fst ht
    have ht2 : (faceType F).2 = j := congrArg Prod.snd ht
    exact ⟨ht1 ▸ faceType_fst_le F, ht2 ▸ faceType_snd_le F⟩
  · obtain ⟨G, _, htG⟩ := exists_subset_of_type_le (C := (Finset.univ : Finset (Fin n ⊕ Fin m)))
      (by simpa using hi) (by simpa using hj)
    exact ⟨G, mem_typeClass_iff.mpr htG⟩

private lemma exists_perm_finset_map_eq {α : Type*} [Finite α]
    {s t : Finset α} (hcard : s.card = t.card) :
    ∃ e : Equiv.Perm α, s.map e.toEmbedding = t := by
  classical
  cases nonempty_fintype α
  have hc1 : Fintype.card ↥(s : Set α) = Fintype.card ↥(t : Set α) := by
    simp [Fintype.card_coe, hcard]
  have hc2 : Fintype.card ↥((s : Set α)ᶜ) = Fintype.card ↥((t : Set α)ᶜ) := by
    rw [Fintype.card_compl_set, Fintype.card_compl_set, hc1]
  obtain ⟨e₁⟩ := Fintype.card_eq.mp hc1
  obtain ⟨e₂⟩ := Fintype.card_eq.mp hc2
  let e : Equiv.Perm α :=
    (Equiv.Set.sumCompl (s : Set α)).symm.trans
      ((Equiv.sumCongr e₁ e₂).trans (Equiv.Set.sumCompl (t : Set α)))
  refine ⟨e, ?_⟩
  ext y; rw [Finset.mem_map]
  refine ⟨?_, fun hyt ↦ ?_⟩
  · rintro ⟨x, hxs, rfl⟩
    have heval : e x = (e₁ ⟨x, hxs⟩).1 := by
      simp [e, Equiv.Set.sumCompl_symm_apply_of_mem (hxs : x ∈ (s : Set α))]; rfl
    rw [Equiv.coe_toEmbedding, heval]; exact (e₁ ⟨x, hxs⟩).2
  · obtain ⟨⟨x, hxs⟩, hx⟩ := e₁.surjective ⟨y, hyt⟩
    refine ⟨x, hxs, ?_⟩
    have heval : e x = (e₁ ⟨x, hxs⟩).1 := by
      simp [e, Equiv.Set.sumCompl_symm_apply_of_mem hxs]; rfl
    rw [Equiv.coe_toEmbedding, heval, hx]

/-- `splitSymmSubgroup n m` acts transitively on each type-class `typeClass n m i j`. -/
theorem exists_mem_splitSymmSubgroup_map_eq {n m i j : ℕ} {F F' : Finset (Fin n ⊕ Fin m)}
    (hF : F ∈ typeClass n m i j) (hF' : F' ∈ typeClass n m i j) :
    ∃ g ∈ splitSymmSubgroup n m, F.map g.toEmbedding = F' := by
  have htF := mem_typeClass_iff.mp hF
  have htF' := mem_typeClass_iff.mp hF'
  have hcA : (Finset.univ.filter fun a : Fin n ↦ Sum.inl a ∈ F).card =
      (Finset.univ.filter fun a : Fin n ↦ Sum.inl a ∈ F').card := by
    rw [← faceType_fst_eq_card_filter, ← faceType_fst_eq_card_filter, htF, htF']
  have hcB : (Finset.univ.filter fun b : Fin m ↦ Sum.inr b ∈ F).card =
      (Finset.univ.filter fun b : Fin m ↦ Sum.inr b ∈ F').card := by
    rw [← faceType_snd_eq_card_filter, ← faceType_snd_eq_card_filter, htF, htF']
  obtain ⟨eA, heA⟩ := exists_perm_finset_map_eq hcA
  obtain ⟨eB, heB⟩ := exists_perm_finset_map_eq hcB
  refine ⟨Equiv.sumCongr eA eB, sumCongr_mem_splitSymmSubgroup eA eB, ?_⟩
  ext x; rcases x with a | b
  · have ha : a ∈ Finset.univ.filter (fun a' : Fin n ↦ Sum.inl a' ∈ F') ↔
        a ∈ (Finset.univ.filter (fun a' : Fin n ↦ Sum.inl a' ∈ F)).map eA.toEmbedding := by
      rw [heA]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simpa [Finset.mem_map_equiv] using ha.symm
  · have hb : b ∈ Finset.univ.filter (fun b' : Fin m ↦ Sum.inr b' ∈ F') ↔
        b ∈ (Finset.univ.filter (fun b' : Fin m ↦ Sum.inr b' ∈ F)).map eB.toEmbedding := by
      rw [heB]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    simpa [Finset.mem_map_equiv] using hb.symm

/-- Set $\alpha(\Delta)$ of facet types `(faceType F)` appearing among `F ∈ facetFinset Δ`. -/
noncomputable def facetTypeSet {n m : ℕ} (Δ : LowerSet (Finset (Fin n ⊕ Fin m))) :
    Finset (ℕ × ℕ) :=
  (facetFinset Δ).image faceType

/-- Definitional formula for `Papers.«arxiv-2605.30781».facetTypeSet`. -/
lemma facetTypeSet_def {n m : ℕ} (Δ : LowerSet (Finset (Fin n ⊕ Fin m))) :
    facetTypeSet Δ = (facetFinset Δ).image faceType := (rfl)

/-- `p ∈ facetTypeSet Δ` iff `p = faceType F` for some facet `F ∈ facetFinset Δ`. -/
@[simp, grind =] lemma mem_facetTypeSet_iff {n m : ℕ}
    {Δ : LowerSet (Finset (Fin n ⊕ Fin m))} {p : ℕ × ℕ} :
    p ∈ facetTypeSet Δ ↔ ∃ F ∈ facetFinset Δ, faceType F = p := by
  simp [facetTypeSet_def]

/-- Set $\beta(\Delta)$ of minimal vertex cover types `(faceType C)` for `C ∈ minCoverFinset Δ`. -/
noncomputable def minCoverTypeSet {n m : ℕ} (Δ : LowerSet (Finset (Fin n ⊕ Fin m))) :
    Finset (ℕ × ℕ) :=
  (minCoverFinset Δ).image faceType

/-- Definitional formula for `Papers.«arxiv-2605.30781».minCoverTypeSet`. -/
lemma minCoverTypeSet_def {n m : ℕ} (Δ : LowerSet (Finset (Fin n ⊕ Fin m))) :
    minCoverTypeSet Δ = (minCoverFinset Δ).image faceType := (rfl)

/-- `p ∈ minCoverTypeSet Δ` iff `p = faceType C` for some `C ∈ minCoverFinset Δ`. -/
@[simp, grind =] lemma mem_minCoverTypeSet_iff {n m : ℕ}
    {Δ : LowerSet (Finset (Fin n ⊕ Fin m))} {p : ℕ × ℕ} :
    p ∈ minCoverTypeSet Δ ↔ ∃ C ∈ minCoverFinset Δ, faceType C = p := by
  simp [minCoverTypeSet_def]

/-- If `Δ` is invariant under `splitSymmSubgroup n m` and contains a facet `F` of type `(i, j)`,
then every `F' ∈ typeClass n m i j` is also a facet of `Δ`. -/
theorem mem_facetFinset_typeClass_of_isSubgroupInvariant {n m i j : ℕ}
    {Δ : LowerSet (Finset (Fin n ⊕ Fin m))} (hΔ : IsSubgroupInvariant (splitSymmSubgroup n m) Δ)
    {F : Finset (Fin n ⊕ Fin m)} (hF : F ∈ facetFinset Δ) (htF : F ∈ typeClass n m i j)
    {F' : Finset (Fin n ⊕ Fin m)} (htF' : F' ∈ typeClass n m i j) :
    F' ∈ facetFinset Δ := by
  obtain ⟨g, hg, rfl⟩ := exists_mem_splitSymmSubgroup_map_eq htF htF'
  have hinv := isSubgroupInvariant_def _ _ ▸ hΔ
  rw [← hinv g hg, facetFinset_mapEquiv]
  exact Finset.mem_map_of_mem _ hF

/-- For a `splitSymmSubgroup n m`-invariant complex `Δ`, `facetFinset Δ` is the union of the
type-classes `typeClass n m p.1 p.2` over `p ∈ facetTypeSet Δ`. -/
theorem facetFinset_eq_biUnion_typeClass {n m : ℕ} {Δ : LowerSet (Finset (Fin n ⊕ Fin m))}
    (hΔ : IsSubgroupInvariant (splitSymmSubgroup n m) Δ) :
    facetFinset Δ = (facetTypeSet Δ).biUnion (fun p ↦ typeClass n m p.1 p.2) := by
  ext F; rw [Finset.mem_biUnion]
  refine ⟨fun hF ↦ ⟨faceType F, mem_facetTypeSet_iff.mpr ⟨F, hF, rfl⟩,
    mem_typeClass_iff.mpr rfl⟩, ?_⟩
  rintro ⟨⟨i, j⟩, hp, hFt⟩
  obtain ⟨G, hG, hGt⟩ := mem_facetTypeSet_iff.mp hp
  exact mem_facetFinset_typeClass_of_isSubgroupInvariant hΔ hG (mem_typeClass_iff.mpr hGt) hFt

/-- For a `splitSymmSubgroup n m`-invariant complex `Δ`, its facet-type set `facetTypeSet Δ` is an
antichain in `ℕ × ℕ` under the componentwise product order. -/
theorem isAntichain_facetTypeSet {n m : ℕ} {Δ : LowerSet (Finset (Fin n ⊕ Fin m))}
    (hΔ : IsSubgroupInvariant (splitSymmSubgroup n m) Δ) :
    IsAntichain (· ≤ ·) (facetTypeSet Δ : Set (ℕ × ℕ)) := by
  intro ⟨i, j⟩ hij ⟨i', j'⟩ hij' hne hle
  rw [Finset.mem_coe, mem_facetTypeSet_iff] at hij hij'
  obtain ⟨F, hF, htF⟩ := hij
  obtain ⟨F', hF', htF'⟩ := hij'
  have htF1 : (faceType F).1 = i := congrArg Prod.fst htF
  have htF2 : (faceType F).2 = j := congrArg Prod.snd htF
  have htF'1 : (faceType F').1 = i' := congrArg Prod.fst htF'
  have htF'2 : (faceType F').2 = j' := congrArg Prod.snd htF'
  have hcA : (Finset.univ.filter fun a : Fin n ↦ Sum.inl a ∈ F).card ≤ i' := by
    rw [← faceType_fst_eq_card_filter, htF1]; exact hle.1
  have hcB : (Finset.univ.filter fun b : Fin m ↦ Sum.inr b ∈ F).card ≤ j' := by
    rw [← faceType_snd_eq_card_filter, htF2]; exact hle.2
  obtain ⟨sA, hsubA, hsA⟩ := Finset.exists_superset_card_eq hcA
    (by simpa using htF'1 ▸ faceType_fst_le F')
  obtain ⟨sB, hsubB, hsB⟩ := Finset.exists_superset_card_eq hcB
    (by simpa using htF'2 ▸ faceType_snd_le F')
  let G : Finset (Fin n ⊕ Fin m) := sA.image Sum.inl ∪ sB.image Sum.inr
  have hFG : F ⊆ G := fun x hx ↦ by
    rcases x with a | b
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem Sum.inl
        (hsubA (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hx⟩)))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem Sum.inr
        (hsubB (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hx⟩)))
  have htG : faceType G = (i', j') := by
    ext
    · rw [faceType_fst_eq_card_filter,
        show (Finset.univ.filter fun a : Fin n ↦ Sum.inl a ∈ G) = sA from by ext a; simp [G], hsA]
    · rw [faceType_snd_eq_card_filter,
        show (Finset.univ.filter fun b : Fin m ↦ Sum.inr b ∈ G) = sB from by ext b; simp [G], hsB]
  exact isAntichain_facetFinset Δ hF
    (mem_facetFinset_typeClass_of_isSubgroupInvariant hΔ hF'
      (mem_typeClass_iff.mpr htF') (mem_typeClass_iff.mpr htG))
    (fun heq ↦ hne (htF.symm.trans ((congrArg faceType heq).trans htG))) hFG

/-- Finite rectangle grid `rectFinset n m = [0, n] × [0, m]` inside `ℕ × ℕ`. -/
def rectFinset (n m : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range (n + 1) ×ˢ Finset.range (m + 1)

/-- Definitional formula for `Papers.«arxiv-2605.30781».rectFinset`. -/
lemma rectFinset_def (n m : ℕ) :
    rectFinset n m = Finset.range (n + 1) ×ˢ Finset.range (m + 1) := (rfl)

/-- Membership in `rectFinset n m`: `p ∈ rectFinset n m ↔ p.1 ≤ n ∧ p.2 ≤ m`. -/
@[simp, grind =] lemma mem_rectFinset_iff {n m : ℕ} {p : ℕ × ℕ} :
    p ∈ rectFinset n m ↔ p.1 ≤ n ∧ p.2 ≤ m := by
  rw [rectFinset_def, Finset.mem_product, Finset.mem_range, Finset.mem_range]; omega

/-- Every `faceType F` lies in `rectFinset n m`. -/
theorem faceType_mem_rectFinset {n m : ℕ} (F : Finset (Fin n ⊕ Fin m)) :
    faceType F ∈ rectFinset n m :=
  mem_rectFinset_iff.mpr ⟨faceType_fst_le F, faceType_snd_le F⟩

/-- Every element of `facetTypeSet Δ` lies in `rectFinset n m`. -/
theorem facetTypeSet_subset_rectFinset {n m : ℕ} (Δ : LowerSet (Finset (Fin n ⊕ Fin m))) :
    facetTypeSet Δ ⊆ rectFinset n m := fun _ hp ↦
  let ⟨F, _, hF⟩ := mem_facetTypeSet_iff.mp hp; hF ▸ faceType_mem_rectFinset F

/-- Order-reversing involution $\varsigma(a, b) = (n - a, m - b)$ on $[0, n] \times [0, m]$. -/
def rectInvolution (n m : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (n - p.1, m - p.2)

/-- Definitional formula for `Papers.«arxiv-2605.30781».rectInvolution`. -/
lemma rectInvolution_def (n m : ℕ) (p : ℕ × ℕ) :
    rectInvolution n m p = (n - p.1, m - p.2) := (rfl)

@[simp, grind =] lemma rectInvolution_fst (n m : ℕ) (p : ℕ × ℕ) :
    (rectInvolution n m p).1 = n - p.1 := (rfl)

@[simp, grind =] lemma rectInvolution_snd (n m : ℕ) (p : ℕ × ℕ) :
    (rectInvolution n m p).2 = m - p.2 := (rfl)

/-- `rectInvolution n m p` always lies in `rectFinset n m`. -/
theorem rectInvolution_mem_rectFinset (n m : ℕ) (p : ℕ × ℕ) :
    rectInvolution n m p ∈ rectFinset n m :=
  mem_rectFinset_iff.mpr ⟨Nat.sub_le n p.1, Nat.sub_le m p.2⟩

/-- On `rectFinset n m`, `rectInvolution n m` is an involution. -/
theorem rectInvolution_involutive {n m : ℕ} {p : ℕ × ℕ} (hp : p ∈ rectFinset n m) :
    rectInvolution n m (rectInvolution n m p) = p := by
  obtain ⟨hp1, hp2⟩ := mem_rectFinset_iff.mp hp
  ext <;> simp [rectInvolution_def] <;> omega

/-- On `rectFinset n m`, `rectInvolution n m` reverses the product order. -/
theorem rectInvolution_le_iff {n m : ℕ} {p q : ℕ × ℕ} (hp : p ∈ rectFinset n m)
    (hq : q ∈ rectFinset n m) :
    rectInvolution n m p ≤ rectInvolution n m q ↔ q ≤ p := by
  obtain ⟨hp1, hp2⟩ := mem_rectFinset_iff.mp hp
  obtain ⟨hq1, hq2⟩ := mem_rectFinset_iff.mp hq
  rw [Prod.le_def, Prod.le_def]; simp only [rectInvolution_fst, rectInvolution_snd]; omega

/-- Order ideal $I(\psi) = \{u \in [0,n] \times [0,m] : \exists v \in \psi,\; u \le v\}$ generated
by `ψ` in `rectFinset n m`. -/
def rectOrderIdeal (n m : ℕ) (ψ : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (rectFinset n m).filter fun u ↦ ∃ v ∈ ψ, u ≤ v

/-- Definitional formula for `Papers.«arxiv-2605.30781».rectOrderIdeal`. -/
lemma rectOrderIdeal_def (n m : ℕ) (ψ : Finset (ℕ × ℕ)) :
    rectOrderIdeal n m ψ = (rectFinset n m).filter fun u ↦ ∃ v ∈ ψ, u ≤ v := (rfl)

/-- Membership in `rectOrderIdeal n m ψ`. -/
@[simp, grind =] lemma mem_rectOrderIdeal_iff {n m : ℕ} {ψ : Finset (ℕ × ℕ)} {u : ℕ × ℕ} :
    u ∈ rectOrderIdeal n m ψ ↔ u ∈ rectFinset n m ∧ ∃ v ∈ ψ, u ≤ v := by
  simp [rectOrderIdeal_def]

/-- `rectOrderIdeal n m ψ` is contained in `rectFinset n m`. -/
theorem rectOrderIdeal_subset_rectFinset (n m : ℕ) (ψ : Finset (ℕ × ℕ)) :
    rectOrderIdeal n m ψ ⊆ rectFinset n m := Finset.filter_subset _ _

/-- Downward closure of `rectOrderIdeal n m ψ` within `rectFinset n m`. -/
theorem mem_rectOrderIdeal_of_le {n m : ℕ} {ψ : Finset (ℕ × ℕ)} {u w : ℕ × ℕ}
    (hu : u ∈ rectFinset n m) (hw : w ∈ rectOrderIdeal n m ψ) (hle : u ≤ w) :
    u ∈ rectOrderIdeal n m ψ :=
  let ⟨_, v, hv, hwv⟩ := mem_rectOrderIdeal_iff.mp hw
  mem_rectOrderIdeal_iff.mpr ⟨hu, v, hv, hle.trans hwv⟩

/-- Rowmotion $\rho(\psi) = \min(P \setminus I(\psi))$ on `rectFinset n m`, returning the minimal
elements of `rectFinset n m \ rectOrderIdeal n m ψ` under the product partial order. -/
def rectRowmotion (n m : ℕ) (ψ : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (rectFinset n m \ rectOrderIdeal n m ψ).filter fun u ↦
    ∀ w ∈ rectFinset n m \ rectOrderIdeal n m ψ, w ≤ u → w = u

/-- Definitional formula for `Papers.«arxiv-2605.30781».rectRowmotion`. -/
lemma rectRowmotion_def (n m : ℕ) (ψ : Finset (ℕ × ℕ)) :
    rectRowmotion n m ψ =
      (rectFinset n m \ rectOrderIdeal n m ψ).filter fun u ↦
        ∀ w ∈ rectFinset n m \ rectOrderIdeal n m ψ, w ≤ u → w = u := (rfl)

/-- `u ∈ rectRowmotion n m ψ` iff `u` is minimal in `rectFinset n m \ rectOrderIdeal n m ψ`. -/
@[simp, grind =] lemma mem_rectRowmotion_iff {n m : ℕ} {ψ : Finset (ℕ × ℕ)} {u : ℕ × ℕ} :
    u ∈ rectRowmotion n m ψ ↔
      Minimal (fun x ↦ x ∈ rectFinset n m ∧ x ∉ rectOrderIdeal n m ψ) u := by
  rw [rectRowmotion_def, Finset.mem_filter, Finset.mem_sdiff]
  change (_ ∧ _) ↔ (_ ∧ ∀ ⦃w : ℕ × ℕ⦄, _ → w ≤ u → u ≤ w)
  refine and_congr_right fun _ ↦ ⟨fun h w hw hle ↦ (h w (Finset.mem_sdiff.mpr hw) hle).symm.le,
    fun h w hw hle ↦ le_antisymm hle (h (Finset.mem_sdiff.mp hw) hle)⟩

/-- `rectRowmotion n m ψ` is contained in `rectFinset n m`. -/
theorem rectRowmotion_subset_rectFinset (n m : ℕ) (ψ : Finset (ℕ × ℕ)) :
    rectRowmotion n m ψ ⊆ rectFinset n m := fun _ hu ↦ (mem_rectRowmotion_iff.mp hu).1.1

/-- `rectRowmotion n m ψ` is an antichain under the product partial order. -/
theorem isAntichain_rectRowmotion (n m : ℕ) (ψ : Finset (ℕ × ℕ)) :
    IsAntichain (· ≤ ·) (rectRowmotion n m ψ : Set (ℕ × ℕ)) := fun _ hu _ hv hne hle ↦ by
  rw [Finset.mem_coe, mem_rectRowmotion_iff] at hu hv
  exact hne (le_antisymm hle (hv.2 hu.1 hle))

/-- Inner-corner characterization of rowmotion on `rectFinset n m`: a point
`p ∈ rectFinset n m` belongs to `rectRowmotion n m ψ` iff `p ∉ rectOrderIdeal n m ψ` and each of
its immediate predecessors `(p.1 - 1, p.2)` (when `0 < p.1`) and `(p.1, p.2 - 1)` (when `0 < p.2`)
lies in `rectOrderIdeal n m ψ`. -/
theorem mem_rectRowmotion_iff_innerCorner {n m : ℕ} {ψ : Finset (ℕ × ℕ)} {p : ℕ × ℕ}
    (hp : p ∈ rectFinset n m) :
    p ∈ rectRowmotion n m ψ ↔
      p ∉ rectOrderIdeal n m ψ ∧
        (0 < p.1 → (p.1 - 1, p.2) ∈ rectOrderIdeal n m ψ) ∧
        (0 < p.2 → (p.1, p.2 - 1) ∈ rectOrderIdeal n m ψ) := by
  obtain ⟨hp1, hp2⟩ := mem_rectFinset_iff.mp hp
  rw [mem_rectRowmotion_iff]
  change (_ ∧ ∀ ⦃q : ℕ × ℕ⦄, _ → q ≤ p → p ≤ q) ↔ _
  refine ⟨fun ⟨⟨_, hpnot⟩, hmin⟩ ↦ ⟨hpnot, fun h1 ↦ ?_, fun h2 ↦ ?_⟩,
    fun ⟨hpnot, h1, h2⟩ ↦ ⟨⟨hp, hpnot⟩, fun q ⟨hqrect, hqnot⟩ hqle ↦ ?_⟩⟩
  · by_contra hnot
    have hge := hmin (q := (p.1 - 1, p.2)) ⟨mem_rectFinset_iff.mpr ⟨by omega, hp2⟩, hnot⟩
      (Prod.mk_le_mk.mpr ⟨by omega, le_rfl⟩)
    rw [Prod.le_def] at hge; dsimp at hge; omega
  · by_contra hnot
    have hge := hmin (q := (p.1, p.2 - 1)) ⟨mem_rectFinset_iff.mpr ⟨hp1, by omega⟩, hnot⟩
      (Prod.mk_le_mk.mpr ⟨le_rfl, by omega⟩)
    rw [Prod.le_def] at hge; dsimp at hge; omega
  · rw [Prod.le_def] at hqle ⊢
    refine ⟨by by_contra h; exact hqnot (mem_rectOrderIdeal_of_le hqrect (h1 (by omega))
        (Prod.mk_le_mk.mpr ⟨by omega, hqle.2⟩)),
      by by_contra h; exact hqnot (mem_rectOrderIdeal_of_le hqrect (h2 (by omega))
        (Prod.mk_le_mk.mpr ⟨hqle.1, by omega⟩))⟩

/-- For a `splitSymmSubgroup n m`-invariant complex `Δ` and any `C : Finset (Fin n ⊕ Fin m)`, `C`
is a vertex cover of `Δ` iff `faceType C ∉ rectOrderIdeal n m ((facetTypeSet Δ).image
(rectInvolution n m))`. -/
theorem isComplexCover_iff_faceType_notMem_rectOrderIdeal {n m : ℕ}
    {Δ : LowerSet (Finset (Fin n ⊕ Fin m))} (hΔ : IsSubgroupInvariant (splitSymmSubgroup n m) Δ)
    {C : Finset (Fin n ⊕ Fin m)} :
    IsComplexCover Δ C ↔
      faceType C ∉ rectOrderIdeal n m ((facetTypeSet Δ).image (rectInvolution n m)) := by
  rw [isComplexCover_sum_iff, mem_rectOrderIdeal_iff]
  simp only [faceType_mem_rectFinset C, true_and, Finset.mem_image, exists_exists_and_eq_and]
  rw [not_exists]
  refine ⟨fun hcov ⟨i, j⟩ ↦ ?_, fun hnot F hF ↦ ?_⟩
  · rintro ⟨hp, hle⟩
    obtain ⟨G, hG, htG⟩ := mem_facetTypeSet_iff.mp hp
    rw [Prod.le_def, rectInvolution_fst, rectInvolution_snd] at hle
    dsimp at hle
    have htG1 : (faceType G).1 = i := congrArg Prod.fst htG
    have htG2 : (faceType G).2 = j := congrArg Prod.snd htG
    have hi : i ≤ n := htG1 ▸ faceType_fst_le G
    have hj : j ≤ m := htG2 ▸ faceType_snd_le G
    have hc1 := faceType_fst_le C
    have hc2 := faceType_snd_le C
    have hcA : i ≤ (Finset.univ.filter fun a : Fin n ↦ Sum.inl a ∈ Finset.univ \ C).card := by
      rw [← faceType_fst_eq_card_filter, faceType_sdiff_univ]; dsimp; omega
    have hcB : j ≤ (Finset.univ.filter fun b : Fin m ↦ Sum.inr b ∈ Finset.univ \ C).card := by
      rw [← faceType_snd_eq_card_filter, faceType_sdiff_univ]; dsimp; omega
    obtain ⟨F, hFsub, htF⟩ := exists_subset_of_type_le hcA hcB
    obtain ⟨w, hw⟩ := hcov F (mem_facetFinset_typeClass_of_isSubgroupInvariant hΔ hG
      (mem_typeClass_iff.mpr htG) (mem_typeClass_iff.mpr htF))
    rw [Finset.mem_inter] at hw
    exact (Finset.mem_sdiff.mp (hFsub hw.2)).2 hw.1
  · by_contra hdisj
    rw [Finset.not_nonempty_iff_eq_empty] at hdisj
    have hsub : F ⊆ Finset.univ \ C := fun x hxF ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
      fun hxC ↦ by
        have hmem : x ∈ C ∩ F := Finset.mem_inter.mpr ⟨hxC, hxF⟩
        rw [hdisj] at hmem; simp at hmem⟩
    have hle1 : (faceType F).1 ≤ (faceType (Finset.univ \ C)).1 :=
      Finset.card_le_card (Finset.filter_subset_filter _ hsub)
    have hle2 : (faceType F).2 ≤ (faceType (Finset.univ \ C)).2 :=
      Finset.card_le_card (Finset.filter_subset_filter _ hsub)
    rw [faceType_sdiff_univ] at hle1 hle2
    dsimp at hle1 hle2
    have hf1 := faceType_fst_le F
    have hf2 := faceType_snd_le F
    have hc1 := faceType_fst_le C
    have hc2 := faceType_snd_le C
    exact hnot (faceType F) ⟨mem_facetTypeSet_iff.mpr ⟨F, hF, rfl⟩,
      by rw [Prod.le_def, rectInvolution_fst, rectInvolution_snd]; omega⟩

/-- For a `splitSymmSubgroup n m`-invariant complex `Δ`, the set `minCoverTypeSet Δ` of minimal
vertex cover types equals `rectRowmotion n m ((facetTypeSet Δ).image (rectInvolution n m))`. -/
theorem minCoverTypeSet_eq_rectRowmotion {n m : ℕ} {Δ : LowerSet (Finset (Fin n ⊕ Fin m))}
    (hΔ : IsSubgroupInvariant (splitSymmSubgroup n m) Δ) :
    minCoverTypeSet Δ = rectRowmotion n m ((facetTypeSet Δ).image (rectInvolution n m)) := by
  ext ⟨a, b⟩
  rw [mem_minCoverTypeSet_iff, mem_rectRowmotion_iff]
  change _ ↔ (_ ∧ ∀ ⦃q : ℕ × ℕ⦄, _ → q ≤ (a, b) → (a, b) ≤ q)
  refine ⟨?_, ?_⟩
  · rintro ⟨C, hC, htC⟩
    rw [mem_minCoverFinset_iff, isMinComplexCover_iff] at hC
    refine ⟨⟨htC ▸ faceType_mem_rectFinset C,
      htC ▸ (isComplexCover_iff_faceType_notMem_rectOrderIdeal hΔ).mp hC.1⟩, ?_⟩
    rintro ⟨a', b'⟩ ⟨_, hnot'⟩ hle
    have hcA : a' ≤ (Finset.univ.filter fun x : Fin n ↦ Sum.inl x ∈ C).card := by
      rw [← faceType_fst_eq_card_filter, congrArg Prod.fst htC]; exact hle.1
    have hcB : b' ≤ (Finset.univ.filter fun y : Fin m ↦ Sum.inr y ∈ C).card := by
      rw [← faceType_snd_eq_card_filter, congrArg Prod.snd htC]; exact hle.2
    obtain ⟨D, hDC, htD⟩ := exists_subset_of_type_le hcA hcB
    have heq := Finset.Subset.antisymm hDC
      (hC.2 ((isComplexCover_iff_faceType_notMem_rectOrderIdeal hΔ).mpr (htD ▸ hnot')) hDC)
    have hEq : (a', b') = (a, b) := htD.symm.trans ((congrArg faceType heq).trans htC)
    exact hEq.symm.le
  · rintro ⟨⟨hrect, hnot⟩, hmin⟩
    obtain ⟨ha, hb⟩ := mem_rectFinset_iff.mp hrect
    obtain ⟨C, hCt⟩ := typeClass_nonempty_iff.mpr ⟨ha, hb⟩
    have htC := mem_typeClass_iff.mp hCt
    refine ⟨C, mem_minCoverFinset_iff.mpr (isMinComplexCover_iff.mpr
      ⟨(isComplexCover_iff_faceType_notMem_rectOrderIdeal hΔ).mpr (htC ▸ hnot),
        fun D hDcov hDC ↦ ?_⟩), htC⟩
    have hle : faceType D ≤ (a, b) := by
      rw [← htC, Prod.le_def]
      exact ⟨Finset.card_le_card (Finset.filter_subset_filter _ hDC),
        Finset.card_le_card (Finset.filter_subset_filter _ hDC)⟩
    have heq_t : faceType D = (a, b) := le_antisymm hle
      (hmin ⟨faceType_mem_rectFinset D,
        (isComplexCover_iff_faceType_notMem_rectOrderIdeal hΔ).mp hDcov⟩ hle)
    have hcard : D.card = C.card := by
      rw [card_eq_faceType_add D, card_eq_faceType_add C, heq_t, htC]
    exact (Finset.eq_of_subset_of_card_le hDC (le_of_eq hcard.symm)) ▸ Finset.Subset.rfl

/-- Type-update formula for `nfOperator Δ`: if `Δ` is invariant under `splitSymmSubgroup n m`,
then `facetTypeSet (nfOperator Δ) = (rectRowmotion n m ((facetTypeSet Δ).image
(rectInvolution n m))).image (rectInvolution n m)`. -/
theorem facetTypeSet_nfOperator_eq {n m : ℕ} {Δ : LowerSet (Finset (Fin n ⊕ Fin m))}
    (hΔ : IsSubgroupInvariant (splitSymmSubgroup n m) Δ) :
    facetTypeSet (nfOperator Δ) =
      (rectRowmotion n m ((facetTypeSet Δ).image (rectInvolution n m))).image
        (rectInvolution n m) := by
  rw [← minCoverTypeSet_eq_rectRowmotion hΔ]
  ext p
  rw [mem_facetTypeSet_iff, Finset.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨F, hF, rfl⟩
    refine ⟨faceType (Finset.univ \ F),
      mem_minCoverTypeSet_iff.mpr ⟨Finset.univ \ F, mem_facetFinset_nfOperator_sum_iff.mp hF, rfl⟩,
      ?_⟩
    have h1 := faceType_fst_le F; have h2 := faceType_snd_le F
    rw [faceType_sdiff_univ, rectInvolution_def]; ext <;> dsimp <;> omega
  · rintro ⟨_, hp, rfl⟩
    obtain ⟨C, hC, rfl⟩ := mem_minCoverTypeSet_iff.mp hp
    exact ⟨Finset.univ \ C, by rw [mem_facetFinset_nfOperator_sum_iff,
      Finset.sdiff_sdiff_eq_self (Finset.subset_univ C)]; exact hC,
      by rw [faceType_sdiff_univ, rectInvolution_def]⟩

end SymmetryTypesAndRowmotion

/-! ### 3. Ferrers Boundary Words and Rotation Counterexample -/

section BoundaryWord

/-- Elementary lattice-path step along the Ferrers boundary of an order ideal in
`[0, n] × [0, m]`: east `E = (1, 0)` or south `S = (0, -1)`. -/
inductive BoundaryStep : Type
  | E : BoundaryStep
  | S : BoundaryStep
  deriving DecidableEq, Repr

/-- Recursive boundary-word builder walking from `(x, y)` for `k` steps along the upper-right
boundary of an order ideal `J ⊆ rectFinset n m`. -/
def ferrersWordAux (n : ℕ) (J : Finset (ℕ × ℕ)) :
    ℕ → ℕ → ℕ → List BoundaryStep
  | 0, _, _ => []
  | k + 1, x, y =>
      if y = 0 ∨ (x ≤ n ∧ (x, y - 1) ∈ J) then
        BoundaryStep.E :: ferrersWordAux n J k (x + 1) y
      else
        BoundaryStep.S :: ferrersWordAux n J k x (y - 1)

/-- Ferrers upper-right boundary word $w(J) \in \{E, S\}^{n+m+2}$ of an order ideal
`J ⊆ rectFinset n m`, walking from `(0, m + 1)` to `(n + 1, 0)`. -/
def ferrersWord (n m : ℕ) (J : Finset (ℕ × ℕ)) : List BoundaryStep :=
  ferrersWordAux n J (n + m + 2) 0 (m + 1)

/-- Definitional formula for `Papers.«arxiv-2605.30781».ferrersWord`. -/
lemma ferrersWord_def (n m : ℕ) (J : Finset (ℕ × ℕ)) :
    ferrersWord n m J = ferrersWordAux n J (n + m + 2) 0 (m + 1) := (rfl)

/-- Cyclic rotation `rot(w)` moving the first step of `w` to the end. -/
def wordRot (w : List BoundaryStep) : List BoundaryStep := w.rotate 1

/-- Definitional formula for `Papers.«arxiv-2605.30781».wordRot`. -/
lemma wordRot_def (w : List BoundaryStep) : wordRot w = w.rotate 1 := (rfl)

@[simp, grind =] lemma wordRot_cons (s : BoundaryStep) (w : List BoundaryStep) :
    wordRot (s :: w) = w ++ [s] := by
  simp [wordRot_def, List.rotate_cons_succ]

@[simp] lemma wordRot_nil : wordRot ([] : List BoundaryStep) = [] := by simp [wordRot_def]

private lemma ferrersWordAux_add (n : ℕ) (J : Finset (ℕ × ℕ)) (a b x y : ℕ) :
    ferrersWordAux n J (a + b) x y =
      ferrersWordAux n J a x y ++
        ferrersWordAux n J b
          (x + (ferrersWordAux n J a x y).count BoundaryStep.E)
          (y - (ferrersWordAux n J a x y).count BoundaryStep.S) := by
  induction a generalizing x y with
  | zero => simp [ferrersWordAux]
  | succ a ih =>
      rw [Nat.add_right_comm, ferrersWordAux, ferrersWordAux]
      split_ifs with hcond
      · rw [ih (x + 1) y, List.cons_append]
        have hEE : (BoundaryStep.E == BoundaryStep.E) = true := rfl
        have hES : (BoundaryStep.E == BoundaryStep.S) = false := rfl
        simp only [List.count_cons, hEE, hES, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.add_assoc x 1, Nat.add_comm 1, ← Nat.add_assoc]
        simp only [Nat.add_zero]
      · rw [ih x (y - 1), List.cons_append]
        have hSS : (BoundaryStep.S == BoundaryStep.S) = true := rfl
        have hSE : (BoundaryStep.S == BoundaryStep.E) = false := rfl
        simp only [List.count_cons, hSS, hSE, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.add_zero, Nat.sub_sub, Nat.add_comm 1]

private lemma ferrersWordAux_E_of_all {n : ℕ} {J : Finset (ℕ × ℕ)} {k x y : ℕ}
    (hx : x + k ≤ n + 1) (hall : ∀ t < k, (x + t, y - 1) ∈ J) :
    ferrersWordAux n J k x y = List.replicate k BoundaryStep.E := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
      rw [ferrersWordAux, ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr ⟨by omega,
          by simpa using hall 0 (Nat.zero_lt_succ k)⟩) h), List.replicate_succ]
      exact congrArg (BoundaryStep.E :: ·) (ih (by omega) fun t ht ↦ by
        rw [Nat.add_right_comm]; exact hall (t + 1) (Nat.succ_lt_succ ht))

private lemma ferrersWordAux_S_of_none {n : ℕ} {J : Finset (ℕ × ℕ)} {k x y : ℕ}
    (hy : k ≤ y) (hnone : ∀ t < k, (x, y - 1 - t) ∉ J) :
    ferrersWordAux n J k x y = List.replicate k BoundaryStep.S := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
      have hy0 : y ≠ 0 := by omega
      have hnot : (x, y - 1) ∉ J := by simpa using hnone 0 (Nat.zero_lt_succ k)
      rw [ferrersWordAux, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_or.mpr ⟨hy0,
          fun h' ↦ hnot h'.2⟩)), List.replicate_succ]
      exact congrArg (BoundaryStep.S :: ·) (ih (by omega) fun t ht ↦ by
        have h := hnone (t + 1) (Nat.succ_lt_succ ht)
        rwa [show y - 1 - 1 - t = y - 1 - (t + 1) from by omega])

/-- Closed-form Ferrers boundary word of the initial order ideal
$J_0 = I(\{(n-2, m), (n-1, m-1)\})$ for $2 \le n$, $1 \le m$:
`w(J₀) = E^{n-1} S E S^m E`. -/
theorem ferrersWord_initialIdeal_completeSplitGraph {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    ferrersWord n m (rectOrderIdeal n m {(n - 2, m), (n - 1, m - 1)}) =
      List.replicate (n - 1) BoundaryStep.E ++ [BoundaryStep.S, BoundaryStep.E] ++
        List.replicate m BoundaryStep.S ++ [BoundaryStep.E] := by
  let J := rectOrderIdeal n m {(n - 2, m), (n - 1, m - 1)}
  have hmem : ∀ a b, (a, b) ∈ J ↔ a ≤ n ∧ b ≤ m ∧
      ((a ≤ n - 2 ∧ b ≤ m) ∨ (a ≤ n - 1 ∧ b ≤ m - 1)) := fun a b ↦ by
    simp [J, mem_rectOrderIdeal_iff, mem_rectFinset_iff, Prod.le_def]; omega
  have hw1 : ferrersWordAux n J (n - 1) 0 (m + 1) = List.replicate (n - 1) BoundaryStep.E :=
    ferrersWordAux_E_of_all (by omega) fun t ht ↦
      (hmem (0 + t) (m + 1 - 1)).mpr ⟨by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩
  have hw2 : ferrersWordAux n J 1 (n - 1) (m + 1) = [BoundaryStep.S] := by
    rw [ferrersWordAux, ite_eq_right_iff.mpr (fun h ↦ by
      rcases h with h0 | ⟨_, h2⟩
      · omega
      · have := (hmem (n - 1) m).mp h2; omega)]
    rfl
  have hw3 : ferrersWordAux n J 1 (n - 1) m = [BoundaryStep.E] := by
    rw [ferrersWordAux, ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr ⟨by omega,
      (hmem (n - 1) (m - 1)).mpr ⟨by omega, by omega, Or.inr ⟨by omega, by omega⟩⟩⟩) h)]
    rfl
  have hw4 : ferrersWordAux n J m n m = List.replicate m BoundaryStep.S :=
    ferrersWordAux_S_of_none le_rfl fun t ht h ↦ by have := (hmem n (m - 1 - t)).mp h; omega
  have hw5 : ferrersWordAux n J 1 n 0 = [BoundaryStep.E] := by
    rw [ferrersWordAux, ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl rfl) h)]; rfl
  have hc1E : (List.replicate (n - 1) BoundaryStep.E).count BoundaryStep.E = n - 1 := by
    rw [List.count_replicate]; simp
  have hc1S : (List.replicate (n - 1) BoundaryStep.E).count BoundaryStep.S = 0 := by
    rw [List.count_replicate]; simp
  have hc2E : ([BoundaryStep.S] : List BoundaryStep).count BoundaryStep.E = 0 := rfl
  have hc2S : ([BoundaryStep.S] : List BoundaryStep).count BoundaryStep.S = 1 := rfl
  have hc3E : ([BoundaryStep.E] : List BoundaryStep).count BoundaryStep.E = 1 := rfl
  have hc3S : ([BoundaryStep.E] : List BoundaryStep).count BoundaryStep.S = 0 := rfl
  have hc4E : (List.replicate m BoundaryStep.S).count BoundaryStep.E = 0 := by
    rw [List.count_replicate]; simp
  have hc4S : (List.replicate m BoundaryStep.S).count BoundaryStep.S = m := by
    rw [List.count_replicate]; simp
  rw [ferrersWord_def, show n + m + 2 = (n - 1) + (1 + (1 + (m + 1))) from by omega,
    ferrersWordAux_add, hw1, hc1E, hc1S, Nat.zero_add, Nat.sub_zero,
    ferrersWordAux_add, hw2, hc2E, hc2S, Nat.add_zero, show m + 1 - 1 = m from by omega,
    ferrersWordAux_add, Nat.add_zero, hw3, hc3E, hc3S, Nat.sub_zero,
    show n - 1 + 1 = n from by omega,
    ferrersWordAux_add, hw4, hc4E, hc4S, Nat.add_zero, Nat.sub_self, hw5]
  simp [List.append_assoc]

/-- Explicit counterexample showing that rowmotion on `[0, n] × [0, m]` need not commute
with cyclic rotation on Ferrers boundary words: on `[0, 3] × [0, 2]`, for the antichain
`ψ₀ = {(1, 2), (2, 1)}`, one has `w(I(ψ₀)) = EESESSE` and
`w(I(ρ(ψ₀))) = EEESSES ≠ ESESSEE = rot(w(I(ψ₀)))`. -/
theorem not_rowmotion_eq_wordRot_split :
    ∃ (n m : ℕ) (ψ : Finset (ℕ × ℕ)),
      ψ ⊆ rectFinset n m ∧
      IsAntichain (· ≤ ·) (ψ : Set (ℕ × ℕ)) ∧
      ferrersWord n m (rectOrderIdeal n m (rectRowmotion n m ψ)) ≠
        wordRot (ferrersWord n m (rectOrderIdeal n m ψ)) := by
  refine ⟨3, 2, {(1, 2), (2, 1)}, by decide, by
    intro a ha b hb hne hle
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [Prod.le_def], by decide⟩

end BoundaryWord

end Papers.arxiv_2605_30781

end
