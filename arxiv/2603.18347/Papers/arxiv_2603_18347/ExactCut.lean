module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeanne Clelland, Kristopher Tapp, "Bonsai:
   A class of effective methods for independent sampling of graph partitions", arXiv:2603.18347,
   https://arxiv.org/abs/2603.18347. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18347.TreeGluing

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact-Balance Valid Cut Edges, Persistence, Complete Cuttability, and Counting

This module formalizes exact-balance (`ε = 0`) valid cut edges and their structural properties
from Section 3, Section 4.1, and Appendix A of Clelland and Tapp (`arXiv:2603.18347`):

1. **Valid cut edges** (`IsValidExactCutEdge`, `validExactCutEdges`, `allValidCutsPartition`):
   an edge `e` of a spanning tree `T` of `G[U]` is valid with respect to ideal population `I` if
   both subtrees of `T \ {e}` have populations that are integer multiples of `I`.
2. **Persistence under cutting** (`isValidExactCutEdge_restrict_iff`) and **component population
   integrality** (`regionPop_mul_of_mem_liftedComponentPartition_subset_valid`): removing any
   subset `S ⊆ validExactCutEdges` produces components whose populations are positive integer
   multiples of `I`, and valid cut edges of each induced subtree coincide with valid cut edges of
   `T` lying inside that subtree.
3. **Unsplittable and splittable spanning trees** (`unsplittableSpanningTreeCount`,
   `splittableSpanningTreeCount`, `unsplittableOdds`,
   `inducedSpanningTreeCount_eq_unsplittable_add_splittable`,
   `splittableSpanningTreeCount_pos_of_partition`): exact decomposition `ST(U) = ST_0(U) + ST_+(U)`
   and strict positivity `ST_+(U) > 0` whenever `U` admits a nontrivial balanced connected split.
4. **Master all-valid-cuts counting identity** (`card_allValidCutsPartition_eq`):
   the number of spanning trees `T` of `G[U]` whose simultaneous valid-cut partition equals `P` is
   `C(P) * ∏ D ∈ P, ST_0(D)`.
5. **Complete cuttability characterization** (Section 3, line 88): a spanning tree `T` of `G` is
   completely cuttable into `k` exact-balance districts if and only if it has exactly `k - 1`
   valid cut edges (`isCompletelyCuttable_iff_card_validExactCutEdges`), and the number of
   completely cuttable trees inducing a given exact-balance plan `P` equals
   `ST(G / P) * ∏ D ∈ P, ST(D)` (`card_completelyCuttableTrees_inducing_plan`).

## Main definitions

* `Papers.arxiv_2603_18347.IsValidExactCutEdge`,
  `Papers.arxiv_2603_18347.validExactCutEdges`,
  `Papers.arxiv_2603_18347.allValidCutsPartition`
* `Papers.arxiv_2603_18347.IsUnsplittable`, `Papers.arxiv_2603_18347.IsSplittable`,
  `Papers.arxiv_2603_18347.unsplittableSpanningTreeCount`,
  `Papers.arxiv_2603_18347.splittableSpanningTreeCount`,
  `Papers.arxiv_2603_18347.unsplittableOdds`
* `Papers.arxiv_2603_18347.IsCompletelyCuttable`,
  `Papers.arxiv_2603_18347.completelyCuttableTrees`

## Main results

* `Papers.arxiv_2603_18347.isValidExactCutEdge_restrict_iff`
* `Papers.arxiv_2603_18347.regionPop_mul_of_mem_liftedComponentPartition_subset_valid`
* `Papers.arxiv_2603_18347.card_allValidCutsPartition_eq`
* `Papers.arxiv_2603_18347.isCompletelyCuttable_iff_card_validExactCutEdges`
* `Papers.arxiv_2603_18347.card_completelyCuttableTrees_inducing_plan`
-/

public section

namespace Papers.arxiv_2603_18347

open scoped Graph

/-! ### Exact-Balance Valid Cut Edges on Induced Subgraphs -/

section ExactValidCuts

variable {V : Type*}

/-- An edge `e` of a tree `T` on `(U : Set V)` is a *valid cut edge* (for `ε = 0`, ideal
population `I`) if `e ∈ T.edgeSet` and every connected component of `T.deleteEdges {e}` has
population an integer multiple of `I` (Section 3, line 86). -/
def IsValidExactCutEdge [DecidableEq V] (pop : V → ℝ) (I : ℝ) {U : Finset V}
    (T : SimpleGraph (U : Set V)) (e : Sym2 (U : Set V)) : Prop :=
  e ∈ T.edgeSet ∧
    ∀ c : (T.deleteEdges {e}).ConnectedComponent,
      ∃ m : ℕ, regionPop pop ((componentFinset (T.deleteEdges {e}) c).image Subtype.val) =
        (m : ℝ) * I

/-- The finite set of all valid exact-balance cut edges of a tree `T` on `(U : Set V)`. -/
noncomputable def validExactCutEdges [DecidableEq V] (pop : V → ℝ) (I : ℝ) {U : Finset V}
    (T : SimpleGraph (U : Set V)) : Finset (Sym2 (U : Set V)) := by
  classical
  exact T.edgeFinset.filter (IsValidExactCutEdge pop I T)

/-- Membership in `validExactCutEdges`. -/
@[simp]
theorem mem_validExactCutEdges [DecidableEq V] {pop : V → ℝ} {I : ℝ} {U : Finset V}
    {T : SimpleGraph (U : Set V)} {e : Sym2 (U : Set V)} :
    e ∈ validExactCutEdges pop I T ↔ IsValidExactCutEdge pop I T e := by
  classical
  simp only [validExactCutEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
    and_iff_right_iff_imp]
  exact fun h ↦ h.1

/-- Every valid cut edge of `T` belongs to `T.edgeSet`. -/
theorem validExactCutEdges_subset_edgeSet [DecidableEq V] (pop : V → ℝ) (I : ℝ) {U : Finset V}
    (T : SimpleGraph (U : Set V)) :
    (validExactCutEdges pop I T : Set (Sym2 (U : Set V))) ⊆ T.edgeSet :=
  fun _ he ↦ (mem_validExactCutEdges.mp he).1

/-- The partition of `U` obtained by simultaneously deleting all valid exact-balance cut edges
from `T` (Algorithm 1, `alg:perfect-balance-1`). -/
noncomputable def allValidCutsPartition [DecidableEq V] (pop : V → ℝ) (I : ℝ) {U : Finset V}
    (T : SimpleGraph (U : Set V)) : Finset (Finset V) :=
  liftedComponentPartition T (validExactCutEdges pop I T : Set (Sym2 (U : Set V)))

/-- Unfolding lemma for `allValidCutsPartition`. -/
theorem allValidCutsPartition_eq [DecidableEq V] (pop : V → ℝ) (I : ℝ) {U : Finset V}
    (T : SimpleGraph (U : Set V)) :
    allValidCutsPartition pop I T =
      liftedComponentPartition T (validExactCutEdges pop I T : Set (Sym2 (U : Set V))) := by
  rfl

/-- Removing all valid cut edges from a spanning tree `T` of `G[U]` yields a connected partition
of `U` in `G`. -/
theorem isConnectedPartition_allValidCutsPartition [DecidableEq V] {G : SimpleGraph V}
    {pop : V → ℝ} {I : ℝ} {U : Finset V} {T : SimpleGraph (U : Set V)}
    (hTG : T ≤ G.induce (U : Set V)) :
    IsConnectedPartition G U (allValidCutsPartition pop I T) :=
  isConnectedPartition_liftedComponentPartition hTG _

/-- A spanning tree `T` is *un-splittable* (w.r.t. `I`) if it has no valid cut edges
(Appendix A, line 728). -/
def IsUnsplittable [DecidableEq V] (pop : V → ℝ) (I : ℝ) {U : Finset V}
    (T : SimpleGraph (U : Set V)) : Prop :=
  validExactCutEdges pop I T = ∅

/-- Characterization of `IsUnsplittable`. -/
theorem isUnsplittable_iff [DecidableEq V] {pop : V → ℝ} {I : ℝ} {U : Finset V}
    {T : SimpleGraph (U : Set V)} :
    IsUnsplittable pop I T ↔ validExactCutEdges pop I T = ∅ := by
  rfl

/-- A spanning tree `T` is *splittable* (w.r.t. `I`) if it has at least one valid cut edge
(Appendix A, line 730). -/
def IsSplittable [DecidableEq V] (pop : V → ℝ) (I : ℝ) {U : Finset V}
    (T : SimpleGraph (U : Set V)) : Prop :=
  (validExactCutEdges pop I T).Nonempty

/-- Characterization of `IsSplittable`. -/
theorem isSplittable_iff [DecidableEq V] {pop : V → ℝ} {I : ℝ} {U : Finset V}
    {T : SimpleGraph (U : Set V)} :
    IsSplittable pop I T ↔ (validExactCutEdges pop I T).Nonempty := by
  rfl

/-- The finite set of un-splittable spanning trees of `G[U]`. -/
noncomputable def unsplittableSpanningTrees [DecidableEq V] (G : SimpleGraph V) (pop : V → ℝ)
    (I : ℝ) (U : Finset V) : Finset (SimpleGraph (U : Set V)) := by
  classical
  exact (inducedSpanningTrees G U).filter (IsUnsplittable pop I)

/-- The finite set of splittable spanning trees of `G[U]`. -/
noncomputable def splittableSpanningTrees [DecidableEq V] (G : SimpleGraph V) (pop : V → ℝ)
    (I : ℝ) (U : Finset V) : Finset (SimpleGraph (U : Set V)) := by
  classical
  exact (inducedSpanningTrees G U).filter (IsSplittable pop I)

/-- Membership in `unsplittableSpanningTrees`. -/
@[simp]
theorem mem_unsplittableSpanningTrees [DecidableEq V] {G : SimpleGraph V} {pop : V → ℝ} {I : ℝ}
    {U : Finset V} {T : SimpleGraph (U : Set V)} :
    T ∈ unsplittableSpanningTrees G pop I U ↔
      SimpleGraph.IsSpanningTree (G.induce (U : Set V)) T ∧ IsUnsplittable pop I T := by
  classical
  simp only [unsplittableSpanningTrees, Finset.mem_filter, mem_inducedSpanningTrees]

/-- Membership in `splittableSpanningTrees`. -/
@[simp]
theorem mem_splittableSpanningTrees [DecidableEq V] {G : SimpleGraph V} {pop : V → ℝ} {I : ℝ}
    {U : Finset V} {T : SimpleGraph (U : Set V)} :
    T ∈ splittableSpanningTrees G pop I U ↔
      SimpleGraph.IsSpanningTree (G.induce (U : Set V)) T ∧ IsSplittable pop I T := by
  classical
  simp only [splittableSpanningTrees, Finset.mem_filter, mem_inducedSpanningTrees]

/-- The number `ST_0(U)` of un-splittable spanning trees of `G[U]` (Appendix A, line 730). -/
noncomputable def unsplittableSpanningTreeCount [DecidableEq V] (G : SimpleGraph V) (pop : V → ℝ)
    (I : ℝ) (U : Finset V) : ℕ :=
  (unsplittableSpanningTrees G pop I U).card

/-- The number `ST_+(U)` of splittable spanning trees of `G[U]` (Appendix A, line 730). -/
noncomputable def splittableSpanningTreeCount [DecidableEq V] (G : SimpleGraph V) (pop : V → ℝ)
    (I : ℝ) (U : Finset V) : ℕ :=
  (splittableSpanningTrees G pop I U).card

/-- `unsplittableSpanningTreeCount` equals `(unsplittableSpanningTrees ...).card`. -/
theorem unsplittableSpanningTreeCount_eq_card [DecidableEq V] (G : SimpleGraph V) (pop : V → ℝ)
    (I : ℝ) (U : Finset V) :
    unsplittableSpanningTreeCount G pop I U = (unsplittableSpanningTrees G pop I U).card := by
  rfl

/-- `splittableSpanningTreeCount` equals `(splittableSpanningTrees ...).card`. -/
theorem splittableSpanningTreeCount_eq_card [DecidableEq V] (G : SimpleGraph V) (pop : V → ℝ)
    (I : ℝ) (U : Finset V) :
    splittableSpanningTreeCount G pop I U = (splittableSpanningTrees G pop I U).card := by
  rfl

/-- The odds `Ω(U) = ST_0(U) / ST_+(U)` that a uniform spanning tree of `G[U]` is un-splittable
(Appendix A, line 729). -/
noncomputable def unsplittableOdds [DecidableEq V] (G : SimpleGraph V) (pop : V → ℝ) (I : ℝ)
    (U : Finset V) : ℝ :=
  (unsplittableSpanningTreeCount G pop I U : ℝ) / (splittableSpanningTreeCount G pop I U : ℝ)

/-- Unfolding formula `Ω(U) = ST_0(U) / ST_+(U)`. -/
theorem unsplittableOdds_eq [DecidableEq V] (G : SimpleGraph V) (pop : V → ℝ) (I : ℝ)
    (U : Finset V) :
    unsplittableOdds G pop I U =
      (unsplittableSpanningTreeCount G pop I U : ℝ) /
        (splittableSpanningTreeCount G pop I U : ℝ) := by
  rfl

/-- Every spanning tree is either un-splittable or splittable, so `ST(U) = ST_0(U) + ST_+(U)`
(Appendix A, line 730). -/
theorem inducedSpanningTreeCount_eq_unsplittable_add_splittable [DecidableEq V]
    (G : SimpleGraph V) (pop : V → ℝ) (I : ℝ) (U : Finset V) :
    inducedSpanningTreeCount G U =
      unsplittableSpanningTreeCount G pop I U + splittableSpanningTreeCount G pop I U := by
  classical
  rw [inducedSpanningTreeCount_eq_card, unsplittableSpanningTreeCount_eq_card,
    splittableSpanningTreeCount_eq_card]
  have hdisj : Disjoint (unsplittableSpanningTrees G pop I U)
      (splittableSpanningTrees G pop I U) := by
    rw [Finset.disjoint_left]
    intro T h0 hp
    rw [mem_unsplittableSpanningTrees, IsUnsplittable] at h0
    rw [mem_splittableSpanningTrees, IsSplittable] at hp
    exact Finset.not_nonempty_empty (h0.2 ▸ hp.2)
  have hunion : unsplittableSpanningTrees G pop I U ∪ splittableSpanningTrees G pop I U =
      inducedSpanningTrees G U := by
    ext T
    simp only [Finset.mem_union, mem_unsplittableSpanningTrees, mem_splittableSpanningTrees,
      mem_inducedSpanningTrees, IsUnsplittable, IsSplittable, Finset.nonempty_iff_ne_empty]
    tauto
  rw [← hunion, Finset.card_union_of_disjoint hdisj]

end ExactValidCuts

/-! ### Component Decomposition and Persistence of Valid Cut Edges -/

section Persistence

variable {V : Type*}

/-- **Structural Component Decomposition**: if `T` is a tree on `U`, `D` is a component of
`T.deleteEdges S`, and `s(a, b)` is an edge of `T|_D`, then the `a`-component of
`T.deleteEdges {s(aU, bU)}` is the disjoint union of the `a`-component of
`(T|_D).deleteEdges {s(a, b)}` and all other components `D' ≠ D` of `T.deleteEdges S` that lie
inside it. -/
theorem deleteEdges_singleton_component_eq_union [DecidableEq V] {U D : Finset V}
    {T : SimpleGraph (U : Set V)} (hT : T.IsTree) {S : Set (Sym2 (U : Set V))}
    (hD : D ∈ liftedComponentPartition T S) (hDU : D ⊆ U) {a b : (D : Set V)}
    (hab : (restrictTreeToPart hDU T).Adj a b) :
    let aU : (U : Set V) := ⟨a.1, hDU a.2⟩
    let bU : (U : Set V) := ⟨b.1, hDU b.2⟩
    let T_D := restrictTreeToPart hDU T
    let L_T := (componentFinset (T.deleteEdges {s(aU, bU)})
      ((T.deleteEdges {s(aU, bU)}).connectedComponentMk aU)).image Subtype.val
    let L_D := (componentFinset (T_D.deleteEdges {s(a, b)})
      ((T_D.deleteEdges {s(a, b)}).connectedComponentMk a)).image Subtype.val
    let others := ((liftedComponentPartition T S).erase D).filter fun D' ↦ D' ⊆ L_T
    Disjoint L_D (others.biUnion id) ∧ L_T = L_D ∪ others.biUnion id := by
  classical
  intro aU bU T_D L_T L_D others
  have hTleTop : T ≤ (⊤ : SimpleGraph V).induce (U : Set V) :=
    fun _ _ hxy ↦ Subtype.coe_ne_coe.mpr hxy.ne
  have hP : IsConnectedPartition (⊤ : SimpleGraph V) U (liftedComponentPartition T S) :=
    isConnectedPartition_liftedComponentPartition hTleTop S
  have habU : T.Adj aU bU := (restrictTreeToPart_adj hDU T a b).mp hab
  have hTD_tree : T_D.IsTree :=
    (isSpanningTree_restrictTreeToPart (G := ⊤) ⟨hTleTop, hT⟩ hD hDU).2
  let L_Tb := (componentFinset (T.deleteEdges {s(aU, bU)})
    ((T.deleteEdges {s(aU, bU)}).connectedComponentMk bU)).image Subtype.val
  let L_Db := (componentFinset (T_D.deleteEdges {s(a, b)})
    ((T_D.deleteEdges {s(a, b)}).connectedComponentMk b)).image Subtype.val
  let liftDel : T_D.deleteEdges {s(a, b)} →g T.deleteEdges {s(aU, bU)} :=
    { toFun := fun z ↦ ⟨z.1, hDU z.2⟩
      map_rel' := fun {z₁ z₂} hz ↦ by
        rw [SimpleGraph.deleteEdges_adj] at hz ⊢
        refine ⟨(restrictTreeToPart_adj hDU T z₁ z₂).mp hz.1, fun hEq ↦ hz.2 ?_⟩
        rw [Set.mem_singleton_iff] at hEq ⊢
        rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact congrArg₂ (fun x y ↦ s(x, y))
            (Subtype.ext (congrArg (fun z : (U : Set V) ↦ z.1) h1))
            (Subtype.ext (congrArg (fun z : (U : Set V) ↦ z.1) h2))
        · rw [Sym2.eq_swap (a := a)]
          exact congrArg₂ (fun x y ↦ s(x, y))
            (Subtype.ext (congrArg (fun z : (U : Set V) ↦ z.1) h1))
            (Subtype.ext (congrArg (fun z : (U : Set V) ↦ z.1) h2)) }
  have hsub_a : L_D ⊆ L_T := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    rw [mem_componentFinset] at hx
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact hx
    exact Finset.mem_image.mpr ⟨⟨x.1, hDU x.2⟩,
      mem_componentFinset.mpr (SimpleGraph.ConnectedComponent.sound (w.map liftDel).reachable), rfl⟩
  have hsub_b : L_Db ⊆ L_Tb := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    rw [mem_componentFinset] at hx
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact hx
    exact Finset.mem_image.mpr ⟨⟨x.1, hDU x.2⟩,
      mem_componentFinset.mpr (SimpleGraph.ConnectedComponent.sound (w.map liftDel).reachable), rfl⟩
  have hdisj_T : Disjoint L_T L_Tb := by
    obtain ⟨hdisjC, _⟩ := union_componentFinset_deleteEdges_singleton hT habU
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hv₁
    obtain ⟨x₂, hx₂, hxEq⟩ := Finset.mem_image.mp hv₂
    have hEq : x₁ = x₂ := Subtype.ext hxEq.symm
    exact Finset.disjoint_left.mp hdisjC hx₁ (hEq ▸ hx₂)
  have hLD_sub_D : L_D ⊆ D := by
    intro v hv
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
    exact x.2
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [Finset.mem_biUnion] at hv₂
    obtain ⟨D', hD'o, hvD'⟩ := hv₂
    simp only [others, Finset.mem_filter, Finset.mem_erase] at hD'o
    exact Finset.disjoint_left.mp (hP.pairwiseDisjoint hD hD'o.1.2 hD'o.1.1.symm)
      (hLD_sub_D hv₁) hvD'
  · ext v
    rw [Finset.mem_union, Finset.mem_biUnion]
    constructor
    · intro hvT
      obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.mp hvT
      obtain ⟨D', ⟨hD'P, hxD'⟩, _⟩ := hP.existsUnique_mem x.2
      by_cases hEq : D' = D
      · left
        subst hEq
        obtain ⟨_, hunionD⟩ := union_componentFinset_deleteEdges_singleton hTD_tree hab
        have hmemD : (⟨x.1, hxD'⟩ : (D' : Set V)) ∈
            componentFinset (T_D.deleteEdges {s(a, b)})
              ((T_D.deleteEdges {s(a, b)}).connectedComponentMk a) ∪
            componentFinset (T_D.deleteEdges {s(a, b)})
              ((T_D.deleteEdges {s(a, b)}).connectedComponentMk b) := by
          rw [hunionD]; exact Finset.mem_univ _
        rcases Finset.mem_union.mp hmemD with haMem | hbMem
        · exact Finset.mem_image.mpr ⟨⟨x.1, hxD'⟩, haMem, rfl⟩
        · have hvTb : x.1 ∈ L_Tb := hsub_b (Finset.mem_image.mpr ⟨⟨x.1, hxD'⟩, hbMem, rfl⟩)
          exact False.elim (Finset.disjoint_left.mp hdisj_T
            (Finset.mem_image.mpr ⟨x, hxT, rfl⟩) hvTb)
      · right
        refine ⟨D', ?_, hxD'⟩
        simp only [others, Finset.mem_filter, Finset.mem_erase]
        refine ⟨⟨hEq, hD'P⟩, fun w hwD' ↦ ?_⟩
        -- `D'` is a component of `T.deleteEdges S` disjoint from `D`, so all its internal edges
        -- avoid `s(aU, bU)`, hence `D'` is connected in `T.deleteEdges {s(aU, bU)}`.
        obtain ⟨c', hc'Eq⟩ := mem_liftedComponentPartition.mp hD'P
        have hxC' : x ∈ componentFinset (T.deleteEdges S) c' := by
          rw [← hc'Eq] at hxD'
          obtain ⟨z, hz, hzEq⟩ := Finset.mem_image.mp hxD'
          exact (Subtype.ext hzEq : z = x) ▸ hz
        have hwU : w ∈ U := hP.subset_of_mem hD'P hwD'
        have hwC' : (⟨w, hwU⟩ : (U : Set V)) ∈ componentFinset (T.deleteEdges S) c' := by
          rw [← hc'Eq] at hwD'
          obtain ⟨z, hz, hzEq⟩ := Finset.mem_image.mp hwD'
          exact (Subtype.ext hzEq : z = ⟨w, hwU⟩) ▸ hz
        obtain ⟨p⟩ := connected_induce_componentFinset (T.deleteEdges S) c'
          ⟨⟨w, hwU⟩, hwC'⟩ ⟨x, hxC'⟩
        have hdisjDD' : Disjoint D D' := hP.pairwiseDisjoint hD hD'P (Ne.symm hEq)
        let g : ((T.deleteEdges S).induce
            (componentFinset (T.deleteEdges S) c' : Set (U : Set V))) →g
            T.deleteEdges {s(aU, bU)} :=
          { toFun := Subtype.val
            map_rel' := fun {z₁ z₂} hz ↦ by
              rw [SimpleGraph.deleteEdges_adj]
              refine ⟨SimpleGraph.deleteEdges_le S hz, fun hEqEdge ↦ ?_⟩
              rw [Set.mem_singleton_iff] at hEqEdge
              have hz₁D' : z₁.1.1 ∈ D' := hc'Eq ▸ Finset.mem_image.mpr ⟨z₁.1, z₁.2, rfl⟩
              rcases Sym2.eq_iff.mp hEqEdge with ⟨h1, _⟩ | ⟨h1, _⟩
              · have : z₁.1.1 = a.1 := congrArg Subtype.val h1
                exact Finset.disjoint_left.mp hdisjDD' a.2 (this ▸ hz₁D')
              · have : z₁.1.1 = b.1 := congrArg Subtype.val h1
                exact Finset.disjoint_left.mp hdisjDD' b.2 (this ▸ hz₁D') }
        have hwx : (T.deleteEdges {s(aU, bU)}).Reachable ⟨w, hwU⟩ x := (p.map g).reachable
        exact Finset.mem_image.mpr ⟨⟨w, hwU⟩, mem_componentFinset.mpr
          ((SimpleGraph.ConnectedComponent.sound hwx).trans (mem_componentFinset.mp hxT)), rfl⟩
    · rintro (hvD | ⟨D', hD'o, hvD'⟩)
      · exact hsub_a hvD
      · exact (Finset.mem_filter.mp hD'o).2 hvD'

/-- **Persistence of Valid Cut Edges**: if `T` is a tree on `U` with `S ⊆ E(T)` such that every
component `D' ∈ liftedComponentPartition T S` has population an integer multiple of `I`, then an
edge `s(a, b)` of `T|_D` is a valid cut edge of `T|_D` if and only if its lift `s(aU, bU)` is a
valid cut edge of `T`. -/
theorem isValidExactCutEdge_restrict_iff [DecidableEq V] {pop : V → ℝ} {I : ℝ}
    (hpop : ∀ v, 0 < pop v) (hI : 0 < I) {U D : Finset V} {T : SimpleGraph (U : Set V)}
    (hT : T.IsTree) {S : Set (Sym2 (U : Set V))}
    (hmul : ∀ D' ∈ liftedComponentPartition T S, ∃ m : ℕ, regionPop pop D' = (m : ℝ) * I)
    (hD : D ∈ liftedComponentPartition T S) (hDU : D ⊆ U) {a b : (D : Set V)}
    (hab : (restrictTreeToPart hDU T).Adj a b) :
    IsValidExactCutEdge pop I (restrictTreeToPart hDU T) s(a, b) ↔
      IsValidExactCutEdge pop I T s(⟨a.1, hDU a.2⟩, ⟨b.1, hDU b.2⟩) := by
  classical
  set aU : (U : Set V) := ⟨a.1, hDU a.2⟩
  set bU : (U : Set V) := ⟨b.1, hDU b.2⟩
  set T_D := restrictTreeToPart hDU T
  have hTleTop : T ≤ (⊤ : SimpleGraph V).induce (U : Set V) :=
    fun _ _ hxy ↦ Subtype.coe_ne_coe.mpr hxy.ne
  have hTD_tree : T_D.IsTree :=
    (isSpanningTree_restrictTreeToPart (G := ⊤) ⟨hTleTop, hT⟩ hD hDU).2
  have hP : IsConnectedPartition (⊤ : SimpleGraph V) U (liftedComponentPartition T S) :=
    isConnectedPartition_liftedComponentPartition hTleTop S
  have hmul_iff_one : ∀ {x y : (D : Set V)}, T_D.Adj x y →
      ((∃ m : ℕ, regionPop pop ((componentFinset (T_D.deleteEdges {s(x, y)})
          ((T_D.deleteEdges {s(x, y)}).connectedComponentMk x)).image Subtype.val) =
          (m : ℝ) * I) ↔
      (∃ m : ℕ, regionPop pop ((componentFinset (T.deleteEdges {s(⟨x.1, hDU x.2⟩, ⟨y.1, hDU y.2⟩)})
          ((T.deleteEdges {s(⟨x.1, hDU x.2⟩, ⟨y.1, hDU y.2⟩)}).connectedComponentMk
            ⟨x.1, hDU x.2⟩)).image Subtype.val) = (m : ℝ) * I)) := by
    intro x y hxy
    obtain ⟨hdisj, hEq⟩ := deleteEdges_singleton_component_eq_union hT hD hDU hxy
    set L_T := (componentFinset (T.deleteEdges {s(⟨x.1, hDU x.2⟩, ⟨y.1, hDU y.2⟩)})
      ((T.deleteEdges {s(⟨x.1, hDU x.2⟩, ⟨y.1, hDU y.2⟩)}).connectedComponentMk
        ⟨x.1, hDU x.2⟩)).image Subtype.val
    set L_D := (componentFinset (T_D.deleteEdges {s(x, y)})
      ((T_D.deleteEdges {s(x, y)}).connectedComponentMk x)).image Subtype.val
    set others := ((liftedComponentPartition T S).erase D).filter fun D' ↦ D' ⊆ L_T
    have hpop_sum : regionPop pop L_T = regionPop pop L_D + ∑ D' ∈ others, regionPop pop D' := by
      rw [hEq, regionPop_union_of_disjoint pop hdisj, regionPop_biUnion pop others id]
      · rfl
      · intro A hA B hB hne
        exact hP.pairwiseDisjoint (Finset.mem_erase.mp (Finset.mem_filter.mp hA).1).2
          (Finset.mem_erase.mp (Finset.mem_filter.mp hB).1).2 hne
    have hothers_mul : ∃ M : ℕ, ∑ D' ∈ others, regionPop pop D' = (M : ℝ) * I := by
      choose f hf using fun D' (hD' : D' ∈ others) ↦
        hmul D' (Finset.mem_erase.mp (Finset.mem_filter.mp hD').1).2
      refine ⟨∑ D' ∈ others.attach, f D'.1 D'.2, ?_⟩
      rw [Nat.cast_sum, Finset.sum_mul, ← Finset.sum_attach others (fun D' ↦ regionPop pop D')]
      exact Finset.sum_congr rfl fun D' _ ↦ hf D'.1 D'.2
    obtain ⟨M, hM⟩ := hothers_mul
    rw [hM] at hpop_sum
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨m + M, by rw [hpop_sum, hm, Nat.cast_add, add_mul]⟩
    · rintro ⟨N, hN⟩
      have hpos : 0 < regionPop pop L_D :=
        regionPop_pos hpop ((componentFinset_nonempty _ _).image Subtype.val)
      have hlt : (M : ℝ) * I < (N : ℝ) * I := by linarith
      have hMN : M < N := Nat.cast_lt.mp (lt_of_mul_lt_mul_right hlt hI.le)
      refine ⟨N - M, ?_⟩
      rw [Nat.cast_sub hMN.le, sub_mul]
      linarith
  have habU : T.Adj aU bU := (restrictTreeToPart_adj hDU T a b).mp hab
  have hmul_a := hmul_iff_one hab
  have hmul_b := hmul_iff_one hab.symm
  have hswap1 : s(b, a) = s(a, b) := Sym2.eq_swap
  have hswap2 : s((⟨b.1, hDU b.2⟩ : (U : Set V)), (⟨a.1, hDU a.2⟩ : (U : Set V))) =
      s(⟨a.1, hDU a.2⟩, ⟨b.1, hDU b.2⟩) := Sym2.eq_swap
  rw [hswap1, hswap2] at hmul_b
  constructor
  · rintro ⟨_, hvalid⟩
    refine ⟨habU, fun c ↦ ?_⟩
    obtain ⟨_, hall⟩ := connectedComponent_deleteEdges_singleton_eq_or hT habU
    rcases hall c with rfl | rfl
    · exact hmul_a.mp (hvalid _)
    · exact hmul_b.mp (hvalid _)
  · rintro ⟨_, hvalid⟩
    refine ⟨hab, fun c ↦ ?_⟩
    obtain ⟨_, hall⟩ := connectedComponent_deleteEdges_singleton_eq_or hTD_tree hab
    rcases hall c with rfl | rfl
    · exact hmul_a.mpr (hvalid _)
    · exact hmul_b.mpr (hvalid _)

/-- **Component Population Integrality**: if `T` is a tree on `U` with `regionPop pop U = m * I`
and `S ⊆ validExactCutEdges pop I T`, then every component of `T.deleteEdges S` has population a
positive integer multiple of `I`. -/
theorem regionPop_mul_of_mem_liftedComponentPartition_subset_valid [DecidableEq V]
    {pop : V → ℝ} {I : ℝ} (hpop : ∀ v, 0 < pop v) (hI : 0 < I) {U : Finset V}
    {T : SimpleGraph (U : Set V)} (hT : T.IsTree) {m₀ : ℕ}
    (hU : regionPop pop U = (m₀ : ℝ) * I) {S : Finset (Sym2 (U : Set V))}
    (hS : S ⊆ validExactCutEdges pop I T) :
    ∀ D ∈ liftedComponentPartition T (S : Set (Sym2 (U : Set V))),
      ∃ r : ℕ, 1 ≤ r ∧ regionPop pop D = (r : ℝ) * I := by
  classical
  have hTleTop : T ≤ (⊤ : SimpleGraph V).induce (U : Set V) :=
    fun _ _ hxy ↦ Subtype.coe_ne_coe.mpr hxy.ne
  induction S using Finset.induction_on with
  | empty =>
    intro D hD
    have hP : IsConnectedPartition (⊤ : SimpleGraph V) U
        (liftedComponentPartition T (∅ : Set (Sym2 (U : Set V)))) :=
      isConnectedPartition_liftedComponentPartition hTleTop _
    have hcard : (liftedComponentPartition T (∅ : Set (Sym2 (U : Set V)))).card = 1 := by
      simpa using card_liftedComponentPartition_eq_card_add_one hT (S := ∅) (by simp)
    obtain ⟨D₀, hD₀Eq⟩ := Finset.card_eq_one.mp hcard
    rw [Finset.coe_empty] at hD
    have hEqD : D = D₀ := Finset.mem_singleton.mp (hD₀Eq ▸ hD)
    have hD₀U : D₀ = U := by
      have hbi := hP.biUnion_eq
      rw [hD₀Eq, Finset.singleton_biUnion, id_eq] at hbi
      exact hbi
    rw [hEqD, hD₀U]
    have hpos : 0 < regionPop pop U := regionPop_pos hpop (hD₀U ▸ hP.nonempty D₀ (by simp [hD₀Eq]))
    have hm₀_pos : 0 < m₀ := by
      by_contra h0
      have : m₀ = 0 := by omega
      rw [this, Nat.cast_zero, zero_mul] at hU
      linarith
    exact ⟨m₀, hm₀_pos, hU⟩
  | @insert e S' heS' ih =>
    have hS'sub : S' ⊆ validExactCutEdges pop I T := (Finset.subset_insert e S').trans hS
    have hIH := ih hS'sub
    have heValid : IsValidExactCutEdge pop I T e :=
      mem_validExactCutEdges.mp (hS (Finset.mem_insert_self e S'))
    have hP' : IsConnectedPartition (⊤ : SimpleGraph V) U
        (liftedComponentPartition T (S' : Set (Sym2 (U : Set V)))) :=
      isConnectedPartition_liftedComponentPartition hTleTop _
    induction e using Sym2.ind with
    | _ aU bU =>
      have habU : T.Adj aU bU := heValid.1
      have habS' : (T.deleteEdges (S' : Set _)).Adj aU bU :=
        (SimpleGraph.deleteEdges_adj).mpr ⟨habU, heS'⟩
      let Hold := T.deleteEdges (S' : Set (Sym2 (U : Set V)))
      let Hnew := T.deleteEdges ((insert s(aU, bU) S' : Finset _) : Set (Sym2 (U : Set V)))
      set c₀ := Hold.connectedComponentMk aU
      set D₀ := (componentFinset Hold c₀).image Subtype.val
      have hD₀P' : D₀ ∈ liftedComponentPartition T (S' : Set _) :=
        mem_liftedComponentPartition.mpr ⟨c₀, rfl⟩
      have hD₀U : D₀ ⊆ U := hP'.subset_of_mem hD₀P'
      have haD₀ : aU.1 ∈ D₀ := Finset.mem_image.mpr ⟨aU, mem_componentFinset.mpr rfl, rfl⟩
      have hbD₀ : bU.1 ∈ D₀ := Finset.mem_image.mpr
        ⟨bU, mem_componentFinset.mpr (SimpleGraph.ConnectedComponent.sound habS'.reachable.symm),
          rfl⟩
      let a : (D₀ : Set V) := ⟨aU.1, haD₀⟩
      let b : (D₀ : Set V) := ⟨bU.1, hbD₀⟩
      have habD₀ : (restrictTreeToPart hD₀U T).Adj a b :=
        (restrictTreeToPart_adj hD₀U T a b).mpr habU
      have heValidD₀ : IsValidExactCutEdge pop I (restrictTreeToPart hD₀U T) s(a, b) :=
        (isValidExactCutEdge_restrict_iff hpop hI hT
          (fun D' hD' ↦ let ⟨r, _, hr⟩ := hIH D' hD'; ⟨r, hr⟩) hD₀P' hD₀U habD₀).mpr heValid
      intro D hD
      obtain ⟨c, rfl⟩ := mem_liftedComponentPartition.mp hD
      obtain ⟨x, hx⟩ := componentFinset_nonempty Hnew c
      have hHle : Hnew ≤ Hold :=
        SimpleGraph.deleteEdges_anti (Finset.coe_subset.mpr (Finset.subset_insert _ _))
      set c_old := Hold.connectedComponentMk x
      set D_old := (componentFinset Hold c_old).image Subtype.val
      have hD_oldP' : D_old ∈ liftedComponentPartition T (S' : Set _) :=
        mem_liftedComponentPartition.mpr ⟨c_old, rfl⟩
      by_cases hEqC : c_old = c₀
      · have hxD₀ : x.1 ∈ D₀ := by
          have : x ∈ componentFinset Hold c₀ := mem_componentFinset.mpr hEqC
          exact Finset.mem_image.mpr ⟨x, this, rfl⟩
        have hEqComp : ∀ y : (U : Set V), Hnew.Reachable x y ↔
            ∃ hy : y.1 ∈ D₀,
              ((restrictTreeToPart hD₀U T).deleteEdges {s(a, b)}).Reachable
                ⟨x.1, hxD₀⟩ ⟨y.1, hy⟩ := by
          intro y
          constructor
          · rintro ⟨w⟩
            have hyD₀ : y.1 ∈ D₀ := by
              have hr : Hold.Reachable x y := (w.mapLe hHle).reachable
              have hc : Hold.connectedComponentMk y = c₀ :=
                (SimpleGraph.ConnectedComponent.sound hr.symm).trans hEqC
              exact Finset.mem_image.mpr ⟨y, mem_componentFinset.mpr hc, rfl⟩
            refine ⟨hyD₀, ?_⟩
            have hwalk : ∀ {u v : (U : Set V)} (p : Hnew.Walk u v)
                (hu : u.1 ∈ D₀) (hv : v.1 ∈ D₀),
                ((restrictTreeToPart hD₀U T).deleteEdges {s(a, b)}).Reachable
                  ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by
              intro u v p
              induction p with
              | @nil u =>
                intro hu hv
                exact SimpleGraph.Reachable.refl _
              | @cons u z v huz tail ih =>
                intro hu hv
                have hzD₀ : z.1 ∈ D₀ := by
                  have hrz : Hold.Reachable u z := (hHle huz).reachable
                  have huC : Hold.connectedComponentMk u = c₀ := by
                    obtain ⟨u', hu', huEq⟩ := Finset.mem_image.mp hu
                    exact (Subtype.ext huEq ▸ mem_componentFinset.mp hu')
                  exact Finset.mem_image.mpr ⟨z, mem_componentFinset.mpr
                    ((SimpleGraph.ConnectedComponent.sound hrz.symm).trans huC), rfl⟩
                have huzDel : ((restrictTreeToPart hD₀U T).deleteEdges {s(a, b)}).Adj
                    ⟨u.1, hu⟩ ⟨z.1, hzD₀⟩ := by
                  rw [SimpleGraph.deleteEdges_adj] at huz ⊢
                  refine ⟨(restrictTreeToPart_adj hD₀U T _ _).mpr huz.1, fun hEqEdge ↦ huz.2 ?_⟩
                  rw [Set.mem_singleton_iff] at hEqEdge
                  rw [Finset.mem_coe, Finset.mem_insert]
                  left
                  rcases Sym2.eq_iff.mp hEqEdge with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact congrArg₂ (fun p q ↦ s(p, q))
                      (Subtype.ext (congrArg (fun q : (D₀ : Set V) ↦ q.1) h1))
                      (Subtype.ext (congrArg (fun q : (D₀ : Set V) ↦ q.1) h2))
                  · rw [Sym2.eq_swap (a := aU)]
                    exact congrArg₂ (fun p q ↦ s(p, q))
                      (Subtype.ext (congrArg (fun q : (D₀ : Set V) ↦ q.1) h1))
                      (Subtype.ext (congrArg (fun q : (D₀ : Set V) ↦ q.1) h2))
                exact huzDel.reachable.trans (ih hzD₀ hv)
            exact hwalk w hxD₀ hyD₀
          · rintro ⟨hyD₀, ⟨w⟩⟩
            let f : (restrictTreeToPart hD₀U T).deleteEdges {s(a, b)} →g Hnew :=
              { toFun := fun z ↦ ⟨z.1, hD₀U z.2⟩
                map_rel' := fun {z₁ z₂} hz ↦ by
                  rw [SimpleGraph.deleteEdges_adj] at hz ⊢
                  have hzT : T.Adj ⟨z₁.1, hD₀U z₁.2⟩ ⟨z₂.1, hD₀U z₂.2⟩ :=
                    (restrictTreeToPart_adj hD₀U T z₁ z₂).mp hz.1
                  refine ⟨hzT, fun hmem ↦ ?_⟩
                  rw [Finset.mem_coe, Finset.mem_insert] at hmem
                  rcases hmem with hEqEdge | hS'mem
                  · apply hz.2
                    rw [Set.mem_singleton_iff]
                    rcases Sym2.eq_iff.mp hEqEdge with ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · exact congrArg₂ (fun p q ↦ s(p, q))
                        (Subtype.ext (congrArg (fun q : (U : Set V) ↦ q.1) h1))
                        (Subtype.ext (congrArg (fun q : (U : Set V) ↦ q.1) h2))
                    · rw [Sym2.eq_swap (a := a)]
                      exact congrArg₂ (fun p q ↦ s(p, q))
                        (Subtype.ext (congrArg (fun q : (U : Set V) ↦ q.1) h1))
                        (Subtype.ext (congrArg (fun q : (U : Set V) ↦ q.1) h2))
                  · have hneC := not_mem_same_component_of_mem_deleteEdges hT hzT hS'mem
                    have h1 : Hold.connectedComponentMk ⟨z₁.1, hD₀U z₁.2⟩ = c₀ := by
                      obtain ⟨u', hu', huEq⟩ := Finset.mem_image.mp z₁.2
                      have hu'Eq : u' = ⟨z₁.1, hD₀U z₁.2⟩ := Subtype.ext huEq
                      exact hu'Eq ▸ mem_componentFinset.mp hu'
                    have h2 : Hold.connectedComponentMk ⟨z₂.1, hD₀U z₂.2⟩ = c₀ := by
                      obtain ⟨u', hu', huEq⟩ := Finset.mem_image.mp z₂.2
                      have hu'Eq : u' = ⟨z₂.1, hD₀U z₂.2⟩ := Subtype.ext huEq
                      exact hu'Eq ▸ mem_componentFinset.mp hu'
                    exact hneC (h1.trans h2.symm) }
            exact ⟨(w.map f).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
        set cD := ((restrictTreeToPart hD₀U T).deleteEdges {s(a, b)}).connectedComponentMk
          ⟨x.1, hxD₀⟩
        have hSetEq : (componentFinset Hnew c).image Subtype.val =
            (componentFinset ((restrictTreeToPart hD₀U T).deleteEdges {s(a, b)}) cD).image
              Subtype.val := by
          ext v
          simp only [Finset.mem_image, mem_componentFinset]
          constructor
          · rintro ⟨y, hyc, rfl⟩
            have hxy : Hnew.Reachable x y :=
              SimpleGraph.ConnectedComponent.exact ((mem_componentFinset.mp hx).trans hyc.symm)
            obtain ⟨hyD₀, hrD⟩ := (hEqComp y).mp hxy
            exact ⟨⟨y.1, hyD₀⟩, SimpleGraph.ConnectedComponent.sound hrD.symm, rfl⟩
          · rintro ⟨y, hycD, rfl⟩
            have hrD : ((restrictTreeToPart hD₀U T).deleteEdges {s(a, b)}).Reachable
                ⟨x.1, hxD₀⟩ y := (SimpleGraph.ConnectedComponent.exact hycD).symm
            have hxy : Hnew.Reachable x ⟨y.1, hD₀U y.2⟩ := (hEqComp ⟨y.1, hD₀U y.2⟩).mpr ⟨y.2, hrD⟩
            exact ⟨⟨y.1, hD₀U y.2⟩,
              (SimpleGraph.ConnectedComponent.sound hxy.symm).trans (mem_componentFinset.mp hx),
              rfl⟩
        change ∃ r : ℕ,
          1 ≤ r ∧ regionPop pop ((componentFinset Hnew c).image Subtype.val) = (r : ℝ) * I
        rw [hSetEq]
        obtain ⟨r, hr⟩ := heValidD₀.2 cD
        have hpos : 0 < regionPop pop
            ((componentFinset ((restrictTreeToPart hD₀U T).deleteEdges {s(a, b)}) cD).image
              Subtype.val) :=
          regionPop_pos hpop ((componentFinset_nonempty _ cD).image Subtype.val)
        have hrpos : 1 ≤ r := by
          by_contra h0
          have : r = 0 := by omega
          rw [this, Nat.cast_zero, zero_mul] at hr
          linarith
        exact ⟨r, hrpos, hr⟩
      · have hEqSet : (componentFinset Hnew c).image Subtype.val = D_old := by
          ext v
          simp only [D_old, Finset.mem_image, mem_componentFinset]
          constructor
          · rintro ⟨y, hyc, rfl⟩
            have hxy : Hnew.Reachable x y :=
              SimpleGraph.ConnectedComponent.exact ((mem_componentFinset.mp hx).trans hyc.symm)
            exact ⟨y, SimpleGraph.ConnectedComponent.sound (hxy.mono hHle).symm, rfl⟩
          · rintro ⟨y, hyOld, rfl⟩
            obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact hyOld
            have hwalk : ∀ {u v : (U : Set V)} (p : Hold.Walk u v),
                Hold.connectedComponentMk u = c_old → Hnew.Reachable u v := by
              intro u v p
              induction p with
              | @nil u => intro _; exact SimpleGraph.Reachable.refl u
              | @cons u z v huz tail ih =>
                intro huC
                have hzC : Hold.connectedComponentMk z = c_old :=
                  (SimpleGraph.ConnectedComponent.sound huz.reachable.symm).trans huC
                have huzNew : Hnew.Adj u z := by
                  rw [SimpleGraph.deleteEdges_adj] at huz ⊢
                  refine ⟨huz.1, fun hmem ↦ ?_⟩
                  rw [Finset.mem_coe, Finset.mem_insert] at hmem
                  rcases hmem with hEqEdge | hS'mem
                  · rcases Sym2.eq_iff.mp hEqEdge with ⟨huEq, _⟩ | ⟨huEq, _⟩
                    · exact hEqC (huEq ▸ huC).symm
                    · have hba : Hold.connectedComponentMk aU = Hold.connectedComponentMk bU :=
                        SimpleGraph.ConnectedComponent.sound habS'.reachable
                      exact hEqC ((huEq ▸ huC).symm.trans hba.symm)
                  · exact huz.2 hS'mem
                exact huzNew.reachable.trans (ih hzC)
            have hxy : Hnew.Reachable y x := hwalk w hyOld
            exact ⟨y, (SimpleGraph.ConnectedComponent.sound hxy).trans (mem_componentFinset.mp hx),
              rfl⟩
        change ∃ r : ℕ,
          1 ≤ r ∧ regionPop pop ((componentFinset Hnew c).image Subtype.val) = (r : ℝ) * I
        rw [hEqSet]
        exact hIH D_old hD_oldP'

/-- If `S ⊆ E(T)` cuts a tree `T` into components whose populations are all integer multiples of
`I`, then every edge `e ∈ S` is a valid cut edge of `T`. -/
theorem isValidExactCutEdge_of_mem_cut_of_mul [DecidableEq V] {pop : V → ℝ} {I : ℝ}
    {U : Finset V} {T : SimpleGraph (U : Set V)} {S : Set (Sym2 (U : Set V))} (hST : S ⊆ T.edgeSet)
    (hmul : ∀ D ∈ liftedComponentPartition T S, ∃ r : ℕ, regionPop pop D = (r : ℝ) * I)
    {e : Sym2 (U : Set V)} (heS : e ∈ S) :
    IsValidExactCutEdge pop I T e := by
  classical
  have hTleTop : T ≤ (⊤ : SimpleGraph V).induce (U : Set V) :=
    fun _ _ hxy ↦ Subtype.coe_ne_coe.mpr hxy.ne
  have hP : IsConnectedPartition (⊤ : SimpleGraph V) U (liftedComponentPartition T S) :=
    isConnectedPartition_liftedComponentPartition hTleTop S
  refine ⟨hST heS, fun c ↦ ?_⟩
  set L := (componentFinset (T.deleteEdges {e}) c).image Subtype.val
  set sub := (liftedComponentPartition T S).filter fun D ↦ D ⊆ L
  have hEq : L = sub.biUnion id := by
    ext v
    rw [Finset.mem_biUnion]
    constructor
    · intro hv
      obtain ⟨x, hxc, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨D, ⟨hDP, hxD⟩, _⟩ := hP.existsUnique_mem x.2
      refine ⟨D, Finset.mem_filter.mpr ⟨hDP, fun w hwD ↦ ?_⟩, hxD⟩
      obtain ⟨cS, hcSEq⟩ := mem_liftedComponentPartition.mp hDP
      have hxC : x ∈ componentFinset (T.deleteEdges S) cS := by
        rw [← hcSEq] at hxD
        obtain ⟨z, hz, hzEq⟩ := Finset.mem_image.mp hxD
        exact (Subtype.ext hzEq : z = x) ▸ hz
      have hwU : w ∈ U := hP.subset_of_mem hDP hwD
      have hwC : (⟨w, hwU⟩ : (U : Set V)) ∈ componentFinset (T.deleteEdges S) cS := by
        rw [← hcSEq] at hwD
        obtain ⟨z, hz, hzEq⟩ := Finset.mem_image.mp hwD
        exact (Subtype.ext hzEq : z = ⟨w, hwU⟩) ▸ hz
      have hrS : (T.deleteEdges S).Reachable ⟨w, hwU⟩ x :=
        SimpleGraph.ConnectedComponent.exact
          ((mem_componentFinset.mp hwC).trans (mem_componentFinset.mp hxC).symm)
      have hrE : (T.deleteEdges {e}).Reachable ⟨w, hwU⟩ x :=
        hrS.mono (SimpleGraph.deleteEdges_anti (Set.singleton_subset_iff.mpr heS))
      exact Finset.mem_image.mpr ⟨⟨w, hwU⟩, mem_componentFinset.mpr
        ((SimpleGraph.ConnectedComponent.sound hrE).trans (mem_componentFinset.mp hxc)), rfl⟩
    · rintro ⟨D, hDsub, hvD⟩
      exact (Finset.mem_filter.mp hDsub).2 hvD
  have hdisj : (sub : Set (Finset V)).PairwiseDisjoint id :=
    hP.pairwiseDisjoint.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  choose f hf using fun D (hD : D ∈ sub) ↦ hmul D (Finset.mem_filter.mp hD).1
  refine ⟨∑ D ∈ sub.attach, f D.1 D.2, ?_⟩
  rw [hEq, regionPop_biUnion pop sub id hdisj, Nat.cast_sum, Finset.sum_mul,
    ← Finset.sum_attach sub (fun D ↦ regionPop pop (id D))]
  exact Finset.sum_congr rfl fun D _ ↦ hf D.1 D.2

/-- Every spanning tree of a single-district region (`regionPop pop D = I`) is un-splittable. -/
theorem isUnsplittable_of_regionPop_eq [DecidableEq V] {pop : V → ℝ} {I : ℝ}
    (hpop : ∀ v, 0 < pop v) (hI : 0 < I) {D : Finset V} (hD : regionPop pop D = I)
    {T : SimpleGraph (D : Set V)} (hT : T.IsTree) :
    IsUnsplittable pop I T := by
  classical
  rw [IsUnsplittable, Finset.eq_empty_iff_forall_notMem]
  intro e he
  rw [mem_validExactCutEdges] at he
  induction e using Sym2.ind with
  | _ u v =>
    have huv : T.Adj u v := he.1
    obtain ⟨hdisj, hunion⟩ := union_componentFinset_deleteEdges_singleton hT huv
    set H := T.deleteEdges {s(u, v)}
    set Lu := (componentFinset H (H.connectedComponentMk u)).image Subtype.val
    set Lv := (componentFinset H (H.connectedComponentMk v)).image Subtype.val
    have hdisjL : Disjoint Lu Lv := by
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hw₁
      obtain ⟨x₂, hx₂, hxEq⟩ := Finset.mem_image.mp hw₂
      exact Finset.disjoint_left.mp hdisj hx₁ ((Subtype.ext hxEq.symm : x₁ = x₂) ▸ hx₂)
    have hunionL : Lu ∪ Lv = D := by
      rw [← Finset.image_union, hunion]
      ext w
      simp
    have hsum : regionPop pop Lu + regionPop pop Lv = I := by
      rw [← regionPop_union_of_disjoint pop hdisjL, hunionL, hD]
    have hposu : 0 < regionPop pop Lu :=
      regionPop_pos hpop ((componentFinset_nonempty _ _).image Subtype.val)
    have hposv : 0 < regionPop pop Lv :=
      regionPop_pos hpop ((componentFinset_nonempty _ _).image Subtype.val)
    obtain ⟨m, hm⟩ := he.2 (H.connectedComponentMk u)
    have hm_gt : 0 < m := by
      by_contra h0
      have : m = 0 := by omega
      rw [this, Nat.cast_zero, zero_mul] at hm
      linarith
    have hm_lt : (m : ℝ) * I < ((1 : ℕ) : ℝ) * I := by rw [Nat.cast_one]; linarith
    have hm_lt1 : m < 1 := Nat.cast_lt.mp (lt_of_mul_lt_mul_right hm_lt hI.le)
    omega

/-- For a single district (`regionPop pop D = I`), `ST_0(D) = ST(D)` (Appendix A). -/
theorem unsplittableSpanningTreeCount_eq_of_regionPop_eq [DecidableEq V] {G : SimpleGraph V}
    {pop : V → ℝ} {I : ℝ} (hpop : ∀ v, 0 < pop v) (hI : 0 < I) {D : Finset V}
    (hD : regionPop pop D = I) :
    unsplittableSpanningTreeCount G pop I D = inducedSpanningTreeCount G D := by
  rw [unsplittableSpanningTreeCount_eq_card, inducedSpanningTreeCount_eq_card]
  congr 1
  ext T
  simp only [mem_unsplittableSpanningTrees, mem_inducedSpanningTrees, and_iff_left_iff_imp]
  exact fun hT ↦ isUnsplittable_of_regionPop_eq hpop hI hD hT.2

end Persistence

/-! ### Master All-Valid-Cuts Counting Formula and Complete Cuttability -/

section MasterExactCount

variable {V : Type*}

private lemma mem_componentFinset_of_mem_image_val [DecidableEq V] {U : Finset V}
    {H : SimpleGraph (U : Set V)} {c : H.ConnectedComponent} {x : (U : Set V)}
    (hx : x.1 ∈ (componentFinset H c).image Subtype.val) : x ∈ componentFinset H c := by
  obtain ⟨z, hz, hzEq⟩ := Finset.mem_image.mp hx
  exact Subtype.ext hzEq ▸ hz

/-- **Master All-Valid-Cuts Counting Theorem**: for any connected partition `P` of `U` into
multi-districts whose populations are positive integer multiples of `I`, the number of spanning
trees `T` of `G[U]` whose simultaneous valid-cut partition `allValidCutsPartition pop I T` equals
`P` is exactly `C(P) * ∏ D ∈ P, ST_0(D)`. -/
theorem card_allValidCutsPartition_eq [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {pop : V → ℝ} {I : ℝ} (hpop : ∀ v, 0 < pop v) (hI : 0 < I) {U : Finset V}
    {P : Finset (Finset V)} (hP : IsConnectedPartition G U P)
    (hmul : ∀ D ∈ P, ∃ r : ℕ, 1 ≤ r ∧ regionPop pop D = (r : ℝ) * I) :
    ((inducedSpanningTrees G U).filter fun T ↦ allValidCutsPartition pop I T = P).card =
      quotientSpanningTreeCount G P hP.pairwiseDisjoint *
        ∏ D ∈ P, unsplittableSpanningTreeCount G pop I D := by
  classical
  let pred : (D : Finset V) → SimpleGraph (D : Set V) → Prop :=
    fun _ T_D ↦ IsUnsplittable pop I T_D
  have hcut := card_cutPairsWithPred (G := G) hP pred
  have hRHS :
      quotientSpanningTreeCount G P hP.pairwiseDisjoint *
        ∏ D ∈ P, ((inducedSpanningTrees G D).filter (pred D)).card =
      quotientSpanningTreeCount G P hP.pairwiseDisjoint *
        ∏ D ∈ P, unsplittableSpanningTreeCount G pop I D := by
    congr 1
  rw [← hRHS, ← hcut]
  refine Finset.card_bij (fun T _ ↦ (T, validExactCutEdges pop I T)) ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, mem_inducedSpanningTrees] at hT
    obtain ⟨hTspan, hall⟩ := hT
    have hall' : liftedComponentPartition T (validExactCutEdges pop I T : Set _) = P := hall
    refine mem_cutPairsWithPred.mpr ⟨hTspan, validExactCutEdges_subset_edgeSet pop I T, hall', ?_⟩
    intro D hDP
    change validExactCutEdges pop I (restrictTreeToPart (hP.subset_of_mem hDP) T) = ∅
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    rw [mem_validExactCutEdges] at he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : (restrictTreeToPart (hP.subset_of_mem hDP) T).Adj a b := he.1
      have habT : T.Adj ⟨a.1, hP.subset_of_mem hDP a.2⟩ ⟨b.1, hP.subset_of_mem hDP b.2⟩ :=
        (restrictTreeToPart_adj (hP.subset_of_mem hDP) T a b).mp hab
      have hDpart : D ∈ liftedComponentPartition T (validExactCutEdges pop I T : Set _) :=
        hall'.symm ▸ hDP
      have hmulPart : ∀ D' ∈ liftedComponentPartition T (validExactCutEdges pop I T : Set _),
          ∃ r : ℕ, regionPop pop D' = (r : ℝ) * I := by
        intro D' hD'
        obtain ⟨r, _, hr⟩ := hmul D' (hall' ▸ hD')
        exact ⟨r, hr⟩
      have hliftValid : IsValidExactCutEdge pop I T
          s(⟨a.1, hP.subset_of_mem hDP a.2⟩, ⟨b.1, hP.subset_of_mem hDP b.2⟩) :=
        (isValidExactCutEdge_restrict_iff hpop hI hTspan.2 hmulPart hDpart
          (hP.subset_of_mem hDP) hab).mp he
      have hmemCut : s((⟨a.1, hP.subset_of_mem hDP a.2⟩ : (U : Set V)),
          ⟨b.1, hP.subset_of_mem hDP b.2⟩) ∈ (validExactCutEdges pop I T : Set _) :=
        mem_validExactCutEdges.mpr hliftValid
      have hneComp := not_mem_same_component_of_mem_deleteEdges hTspan.2 habT hmemCut
      obtain ⟨cD, hcDEq⟩ := mem_liftedComponentPartition.mp hDpart
      have haC := mem_componentFinset_of_mem_image_val (x := (⟨a.1, hP.subset_of_mem hDP a.2⟩ : _))
        (by rw [hcDEq]; exact a.2)
      have hbC := mem_componentFinset_of_mem_image_val (x := (⟨b.1, hP.subset_of_mem hDP b.2⟩ : _))
        (by rw [hcDEq]; exact b.2)
      exact hneComp ((mem_componentFinset.mp haC).trans (mem_componentFinset.mp hbC).symm)
  · intro _ _ _ _ hEq
    exact congrArg Prod.fst hEq
  · intro ⟨T, S⟩ hp
    obtain ⟨hTspan, hST, hpart, hunspl⟩ := mem_cutPairsWithPred.mp hp
    have hmulPart : ∀ D' ∈ liftedComponentPartition T (S : Set _),
        ∃ r : ℕ, regionPop pop D' = (r : ℝ) * I := by
      intro D' hD'
      obtain ⟨r, _, hr⟩ := hmul D' (hpart ▸ hD')
      exact ⟨r, hr⟩
    have hSeq : validExactCutEdges pop I T = S := by
      ext e
      rw [mem_validExactCutEdges]
      constructor
      · intro heValid
        by_contra heNotS
        induction e using Sym2.ind with
        | _ x y =>
          have hxy : T.Adj x y := heValid.1
          have hxyDel : (T.deleteEdges (S : Set _)).Adj x y :=
            (SimpleGraph.deleteEdges_adj).mpr ⟨hxy, heNotS⟩
          set c := (T.deleteEdges (S : Set _)).connectedComponentMk x
          set D := (componentFinset (T.deleteEdges (S : Set _)) c).image Subtype.val
          have hDpart : D ∈ liftedComponentPartition T (S : Set _) :=
            mem_liftedComponentPartition.mpr ⟨c, rfl⟩
          have hDP : D ∈ P := hpart ▸ hDpart
          have hxD : x.1 ∈ D := Finset.mem_image.mpr ⟨x, mem_componentFinset.mpr rfl, rfl⟩
          have hyD : y.1 ∈ D := Finset.mem_image.mpr
            ⟨y, mem_componentFinset.mpr
              (SimpleGraph.ConnectedComponent.sound hxyDel.reachable.symm), rfl⟩
          have hab : (restrictTreeToPart (hP.subset_of_mem hDP) T).Adj ⟨x.1, hxD⟩ ⟨y.1, hyD⟩ :=
            (restrictTreeToPart_adj (hP.subset_of_mem hDP) T ⟨x.1, hxD⟩ ⟨y.1, hyD⟩).mpr hxy
          have hvalidD : IsValidExactCutEdge pop I (restrictTreeToPart (hP.subset_of_mem hDP) T)
              s(⟨x.1, hxD⟩, ⟨y.1, hyD⟩) :=
            (isValidExactCutEdge_restrict_iff hpop hI hTspan.2 hmulPart hDpart
              (hP.subset_of_mem hDP) hab).mpr heValid
          have hmemD : s(⟨x.1, hxD⟩, ⟨y.1, hyD⟩) ∈
              validExactCutEdges pop I (restrictTreeToPart (hP.subset_of_mem hDP) T) :=
            mem_validExactCutEdges.mpr hvalidD
          have hemp : validExactCutEdges pop I (restrictTreeToPart (hP.subset_of_mem hDP) T) = ∅ :=
            hunspl D hDP
          rw [hemp] at hmemD
          exact Finset.notMem_empty _ hmemD
      · intro heS
        exact isValidExactCutEdge_of_mem_cut_of_mul hST hmulPart heS
    refine ⟨T, ?_, Prod.ext rfl hSeq⟩
    rw [Finset.mem_filter, mem_inducedSpanningTrees]
    exact ⟨hTspan, by rw [allValidCutsPartition, hSeq, hpart]⟩

/-- Whenever a connected region `U` admits a connected partition `P` into `≥ 2` multi-districts
whose populations are positive integer multiples of `I`, `G[U]` has at least one splittable
spanning tree (`ST_+(U) > 0`; Appendix A, line 730). -/
theorem splittableSpanningTreeCount_pos_of_partition [DecidableEq V]
    {G : SimpleGraph V} {pop : V → ℝ} {I : ℝ} {U : Finset V} {P : Finset (Finset V)}
    (hU : (G.induce (U : Set V)).Connected) (hP : IsConnectedPartition G U P)
    (hcard : 2 ≤ P.card)
    (hmul : ∀ D ∈ P, ∃ r : ℕ, 1 ≤ r ∧ regionPop pop D = (r : ℝ) * I) :
    0 < splittableSpanningTreeCount G pop I U := by
  classical
  obtain ⟨Q, hQ⟩ := (quotientMultigraph_connected hU hP).exists_isSpanningTree
  choose piece hpiece using fun D : P ↦ (hP.connected D.1 D.2).exists_isTree_le
  have hpieceSpan : ∀ D : P, SimpleGraph.IsSpanningTree (G.induce (D.1 : Set V)) (piece D) :=
    fun D ↦ ⟨(hpiece D).1, (hpiece D).2⟩
  set T := gluedTree hP Q piece
  have hTspan : SimpleGraph.IsSpanningTree (G.induce (U : Set V)) T :=
    isSpanningTree_gluedTree hP hQ hpieceSpan
  have hpart : liftedComponentPartition T (liftedCutEdgeSet Q) = P :=
    liftedComponentPartition_gluedTree hP hQ hpieceSpan
  have hsub : liftedCutEdgeSet (U := U) Q ⊆ T.edgeSet :=
    liftedCutEdgeSet_subset_gluedTree hP hQ piece
  have hQverts : V(Q) = (P : Set (Finset V)) := by
    rw [hQ.vertexSet_eq, quotientMultigraph_vertexSet]
  have : Finite V(Q) := by rw [hQverts]; exact Finite.of_fintype _
  have hEQ_pos : 0 < E(Q).ncard := by
    have h := hQ.isTree.ncard_vertexSet_eq_ncard_edgeSet_add_one
    rw [hQverts, Set.ncard_coe_finset] at h
    omega
  obtain ⟨e₀, he₀Q⟩ := (Set.nonempty_of_ncard_ne_zero hEQ_pos.ne')
  obtain ⟨D₁, D₂, hlink⟩ := Q.exists_isLink_of_mem_edgeSet he₀Q
  obtain ⟨hD₁, hD₂, _, _, u, hu, v, hv, rfl⟩ :=
    quotientMultigraph_isLink_iff.mp (hlink.mono hQ.le)
  let eU : Sym2 (U : Set V) := s(⟨u, hP.subset_of_mem hD₁ hu⟩, ⟨v, hP.subset_of_mem hD₂ hv⟩)
  have heU_mem : eU ∈ liftedCutEdgeSet (U := U) Q := mem_liftedCutEdgeSet.mpr he₀Q
  have heU_valid : IsValidExactCutEdge pop I T eU :=
    isValidExactCutEdge_of_mem_cut_of_mul hsub
      (fun D hD ↦ let ⟨r, _, hr⟩ := hmul D (hpart ▸ hD); ⟨r, hr⟩) heU_mem
  rw [splittableSpanningTreeCount_eq_card]
  exact Finset.card_pos.mpr ⟨T, mem_splittableSpanningTrees.mpr
    ⟨hTspan, ⟨eU, mem_validExactCutEdges.mpr heU_valid⟩⟩⟩

end MasterExactCount

/-! ### Top-Level Valid Cut Edges and Complete Cuttability (Section 3, Line 88) -/

section CompleteCuttability

variable {V : Type*}

/-- Lift a simple graph `T` on `V` to the full induced subtype `(Finset.univ : Finset V)`. -/
def liftToUniv [Fintype V] (T : SimpleGraph V) : SimpleGraph ((Finset.univ : Finset V) : Set V) :=
  T.comap Subtype.val

/-- `liftToUniv G` equals `G.induce Finset.univ`. -/
theorem liftToUniv_eq_induce [Fintype V] (G : SimpleGraph V) :
    liftToUniv G = G.induce ((Finset.univ : Finset V) : Set V) := by
  rfl

/-- Project a simple graph `T` on `(Finset.univ : Finset V)` back to `V`. -/
def dropFromUniv [Fintype V] (T : SimpleGraph ((Finset.univ : Finset V) : Set V)) :
    SimpleGraph V :=
  T.comap fun v ↦ ⟨v, Finset.mem_univ v⟩

/-- Canonical graph isomorphism between `T` and `liftToUniv T`. -/
def liftToUnivIso [Fintype V] (T : SimpleGraph V) : T ≃g liftToUniv T where
  toFun v := ⟨v, Finset.mem_univ v⟩
  invFun v := v.1
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

/-- `T` is a spanning tree of `G` if and only if `liftToUniv T` is a spanning tree of
`G.induce Finset.univ`. -/
theorem isSpanningTree_liftToUniv_iff [Fintype V] {G T : SimpleGraph V} :
    SimpleGraph.IsSpanningTree (G.induce ((Finset.univ : Finset V) : Set V)) (liftToUniv T) ↔
      SimpleGraph.IsSpanningTree G T := by
  constructor
  · rintro ⟨hle, htree⟩
    exact ⟨fun u v huv ↦ hle (v := ⟨u, Finset.mem_univ u⟩) (w := ⟨v, Finset.mem_univ v⟩) huv,
      (liftToUnivIso T).isTree_iff.mpr htree⟩
  · rintro ⟨hle, htree⟩
    exact ⟨fun u v huv ↦ hle huv, (liftToUnivIso T).isTree_iff.mp htree⟩

/-- An edge `e` of a spanning tree `T` of `G` is a *valid cut edge* (with respect to `k`
districts) if removing `e` splits `T` into components whose populations are integer multiples of
`idealPop pop k` (Section 3, line 86). -/
def IsValidExactCutEdgeTop [Fintype V] (pop : V → ℝ) (k : ℕ) (T : SimpleGraph V)
    (e : Sym2 V) : Prop :=
  e ∈ T.edgeSet ∧
    ∀ c : (T.deleteEdges {e}).ConnectedComponent,
      ∃ m : ℕ, regionPop pop (componentFinset (T.deleteEdges {e}) c) = (m : ℝ) * idealPop pop k

/-- The finite set of all valid cut edges of a spanning tree `T` of `G`. -/
noncomputable def validExactCutEdgesTop [Fintype V] (pop : V → ℝ) (k : ℕ) (T : SimpleGraph V) :
    Finset (Sym2 V) := by
  classical
  exact T.edgeFinset.filter (IsValidExactCutEdgeTop pop k T)

/-- Membership in `validExactCutEdgesTop`. -/
@[simp]
theorem mem_validExactCutEdgesTop [Fintype V] {pop : V → ℝ} {k : ℕ} {T : SimpleGraph V}
    {e : Sym2 V} :
    e ∈ validExactCutEdgesTop pop k T ↔ IsValidExactCutEdgeTop pop k T e := by
  classical
  simp only [validExactCutEdgesTop, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
    and_iff_right_iff_imp]
  exact fun h ↦ h.1

/-- The partition of `V` into the connected components of `T.deleteEdges S`. -/
noncomputable def componentPartition [Fintype V] (T : SimpleGraph V) (S : Set (Sym2 V)) :
    Finset (Finset V) := by
  classical
  exact (connectedComponentsFinset (T.deleteEdges S)).image (componentFinset (T.deleteEdges S))

/-- A spanning tree `T` of `G` is *completely cuttable* (into `k` exact-balance districts) if
there exists a set `S` of `k - 1` edges of `T` whose removal partitions `V` into `k` districts
each of population `idealPop pop k` (Section 3, line 88). -/
def IsCompletelyCuttable [Fintype V] (G : SimpleGraph V) (pop : V → ℝ) (k : ℕ)
    (T : SimpleGraph V) : Prop :=
  SimpleGraph.IsSpanningTree G T ∧
    ∃ S : Finset (Sym2 V),
      S.card = k - 1 ∧
      (S : Set (Sym2 V)) ⊆ T.edgeSet ∧
      ∀ D ∈ componentPartition T (S : Set (Sym2 V)), regionPop pop D = idealPop pop k

/-- Every completely cuttable tree of `G` is a spanning tree of `G`. -/
theorem IsCompletelyCuttable.isSpanningTree [Fintype V] {G : SimpleGraph V} {pop : V → ℝ} {k : ℕ}
    {T : SimpleGraph V} (hT : IsCompletelyCuttable G pop k T) :
    SimpleGraph.IsSpanningTree G T :=
  hT.1

/-- The finite set of all completely cuttable spanning trees of `G`. -/
noncomputable def completelyCuttableTrees [Fintype V] (G : SimpleGraph V) (pop : V → ℝ) (k : ℕ) :
    Finset (SimpleGraph V) := by
  classical
  exact (spanningTrees G).filter (IsCompletelyCuttable G pop k)

/-- Membership in `completelyCuttableTrees`. -/
@[simp]
theorem mem_completelyCuttableTrees [Fintype V] {G : SimpleGraph V} {pop : V → ℝ} {k : ℕ}
    {T : SimpleGraph V} :
    T ∈ completelyCuttableTrees G pop k ↔ IsCompletelyCuttable G pop k T := by
  classical
  simp only [completelyCuttableTrees, Finset.mem_filter, mem_spanningTrees,
    and_iff_right_iff_imp]
  exact fun h ↦ h.1

/-- The district partition induced by deleting all valid cut edges of `T` (Algorithm 0, Complete
Cut). -/
noncomputable def completeCutPartition [Fintype V] (pop : V → ℝ) (k : ℕ) (T : SimpleGraph V) :
    Finset (Finset V) :=
  componentPartition T (validExactCutEdgesTop pop k T : Set (Sym2 V))

private lemma componentPartition_eq_lifted [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    (S : Set (Sym2 V)) :
    componentPartition T S =
      liftedComponentPartition (liftToUniv T) { e | Sym2.map Subtype.val e ∈ S } := by
  classical
  set S' : Set (Sym2 ((Finset.univ : Finset V) : Set V)) := { e | Sym2.map Subtype.val e ∈ S }
  let iso : T.deleteEdges S ≃g (liftToUniv T).deleteEdges S' :=
    { toFun := fun v ↦ ⟨v, Finset.mem_univ v⟩
      invFun := fun v ↦ v.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := fun {a b} ↦ by
        simp only [SimpleGraph.deleteEdges_adj, liftToUniv, SimpleGraph.comap_adj, S',
          Set.mem_ofPred_eq]
        rfl }
  ext D
  rw [mem_liftedComponentPartition]
  simp only [componentPartition, Finset.mem_image, mem_connectedComponentsFinset, true_and]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨iso.connectedComponentEquiv c, ?_⟩
    ext v
    simp only [Finset.mem_image, mem_componentFinset]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h1 : iso.connectedComponentEquiv ((T.deleteEdges S).connectedComponentMk x.1) =
          iso.connectedComponentEquiv c := hx
      exact iso.connectedComponentEquiv.injective h1
    · intro hv
      refine ⟨⟨v, Finset.mem_univ v⟩, ?_, rfl⟩
      change iso.connectedComponentEquiv ((T.deleteEdges S).connectedComponentMk v) =
        iso.connectedComponentEquiv c
      exact congrArg iso.connectedComponentEquiv hv
  · rintro ⟨c', rfl⟩
    refine ⟨iso.connectedComponentEquiv.symm c', ?_⟩
    ext v
    simp only [Finset.mem_image, mem_componentFinset]
    constructor
    · intro hv
      refine ⟨⟨v, Finset.mem_univ v⟩, ?_, rfl⟩
      change iso.connectedComponentEquiv ((T.deleteEdges S).connectedComponentMk v) = c'
      rw [hv, Equiv.apply_symm_apply]
    · rintro ⟨x, hx, rfl⟩
      have h1 : iso.connectedComponentEquiv ((T.deleteEdges S).connectedComponentMk x.1) = c' := hx
      exact (iso.connectedComponentEquiv.eq_symm_apply).mpr h1

private lemma validExactCutEdges_liftToUniv [Fintype V] [DecidableEq V] (pop : V → ℝ) (k : ℕ)
    (T : SimpleGraph V) :
    (validExactCutEdges pop (idealPop pop k) (liftToUniv T)).image (Sym2.map Subtype.val) =
      validExactCutEdgesTop pop k T := by
  classical
  ext e
  simp only [Finset.mem_image, mem_validExactCutEdges, mem_validExactCutEdgesTop]
  constructor
  · rintro ⟨e', he', rfl⟩
    induction e' using Sym2.ind with
    | _ x y =>
      refine ⟨he'.1, fun c ↦ ?_⟩
      let iso : T.deleteEdges {s(x.1, y.1)} ≃g (liftToUniv T).deleteEdges {s(x, y)} :=
        { toFun := fun v ↦ ⟨v, Finset.mem_univ v⟩
          invFun := fun v ↦ v.1
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ Subtype.ext rfl
          map_rel_iff' := fun {a b} ↦ by
            simp only [SimpleGraph.deleteEdges_adj, liftToUniv, SimpleGraph.comap_adj,
              Set.mem_singleton_iff]
            constructor
            · rintro ⟨hadj, hne⟩
              refine ⟨hadj, fun hEq ↦ hne ?_⟩
              rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · exact Sym2.eq_swap
            · rintro ⟨hadj, hne⟩
              refine ⟨hadj, fun hEq ↦ hne ?_⟩
              rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact congrArg₂ (fun p q ↦ s(p, q)) (congrArg Subtype.val h1)
                  (congrArg Subtype.val h2)
              · rw [Sym2.eq_swap (a := x.1)]
                exact congrArg₂ (fun p q ↦ s(p, q)) (congrArg Subtype.val h1)
                  (congrArg Subtype.val h2) }
      obtain ⟨m, hm⟩ := he'.2 (iso.connectedComponentEquiv c)
      refine ⟨m, ?_⟩
      convert hm using 2
      ext v
      simp only [Finset.mem_image, mem_componentFinset]
      constructor
      · intro hv
        refine ⟨⟨v, Finset.mem_univ v⟩, ?_, rfl⟩
        change iso.connectedComponentEquiv ((T.deleteEdges {s(x.1, y.1)}).connectedComponentMk v) =
          iso.connectedComponentEquiv c
        exact congrArg iso.connectedComponentEquiv hv
      · rintro ⟨z, hz, rfl⟩
        exact iso.connectedComponentEquiv.injective hz
  · intro he
    induction e using Sym2.ind with
    | _ u v =>
      let e' : Sym2 ((Finset.univ : Finset V) : Set V) :=
        s(⟨u, Finset.mem_univ u⟩, ⟨v, Finset.mem_univ v⟩)
      refine ⟨e', ⟨he.1, fun c' ↦ ?_⟩, rfl⟩
      let iso : T.deleteEdges {s(u, v)} ≃g (liftToUniv T).deleteEdges {e'} :=
        { toFun := fun w ↦ ⟨w, Finset.mem_univ w⟩
          invFun := fun w ↦ w.1
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ Subtype.ext rfl
          map_rel_iff' := fun {a b} ↦ by
            simp only [SimpleGraph.deleteEdges_adj, liftToUniv, SimpleGraph.comap_adj,
              Set.mem_singleton_iff, e']
            constructor
            · rintro ⟨hadj, hne⟩
              refine ⟨hadj, fun hEq ↦ hne ?_⟩
              rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · exact Sym2.eq_swap
            · rintro ⟨hadj, hne⟩
              refine ⟨hadj, fun hEq ↦ hne ?_⟩
              rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact congrArg₂ (fun p q ↦ s(p, q)) (congrArg Subtype.val h1)
                  (congrArg Subtype.val h2)
              · rw [Sym2.eq_swap (a := u)]
                exact congrArg₂ (fun p q ↦ s(p, q)) (congrArg Subtype.val h1)
                  (congrArg Subtype.val h2) }
      obtain ⟨m, hm⟩ := he.2 (iso.connectedComponentEquiv.symm c')
      refine ⟨m, ?_⟩
      convert hm using 2
      ext w
      simp only [Finset.mem_image, mem_componentFinset]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact iso.connectedComponentEquiv.eq_symm_apply.mpr hz
      · intro hw
        refine ⟨⟨w, Finset.mem_univ w⟩, ?_, rfl⟩
        change iso.connectedComponentEquiv ((T.deleteEdges {s(u, v)}).connectedComponentMk w) = c'
        rw [hw, Equiv.apply_symm_apply]

/-- `completeCutPartition pop k T` agrees with `allValidCutsPartition` on `liftToUniv T`. -/
theorem completeCutPartition_eq_allValidCuts [Fintype V] [DecidableEq V] (pop : V → ℝ)
    (k : ℕ) (T : SimpleGraph V) :
    completeCutPartition pop k T = allValidCutsPartition pop (idealPop pop k) (liftToUniv T) := by
  classical
  rw [completeCutPartition, allValidCutsPartition, componentPartition_eq_lifted]
  congr 1
  ext e
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, ← validExactCutEdges_liftToUniv pop k T,
    Finset.mem_image]
  constructor
  · rintro ⟨e', he', hEq⟩
    exact (Sym2.map.injective Subtype.val_injective hEq) ▸ he'
  · intro he
    exact ⟨e, he, rfl⟩

/-- **Complete Cuttability Characterization (Section 3, line 88)**: for `k ≥ 1` and positive node
populations, a spanning tree `T` of `G` is completely cuttable if and only if it has exactly
`k - 1` valid cut edges; moreover, in that case the `(k - 1)`-edge cut set is uniquely
`validExactCutEdgesTop pop k T`. -/
theorem isCompletelyCuttable_iff_card_validExactCutEdges [Fintype V]
    {G : SimpleGraph V} {pop : V → ℝ} (hpop : ∀ v, 0 < pop v) {k : ℕ} (hk : 1 ≤ k)
    {T : SimpleGraph V} (hT : SimpleGraph.IsSpanningTree G T) :
    IsCompletelyCuttable G pop k T ↔ (validExactCutEdgesTop pop k T).card = k - 1 := by
  classical
  have : Nonempty V := hT.2.connected.nonempty
  have hI : 0 < idealPop pop k := idealPop_pos hpop hk
  set T' := liftToUniv T
  have hT' : SimpleGraph.IsSpanningTree (G.induce ((Finset.univ : Finset V) : Set V)) T' :=
    isSpanningTree_liftToUniv_iff.mpr hT
  have hcardValid : (validExactCutEdgesTop pop k T).card =
      (validExactCutEdges pop (idealPop pop k) T').card := by
    rw [← validExactCutEdges_liftToUniv pop k T]
    exact Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  constructor
  · rintro ⟨_, S, hScard, hST, hpopS⟩
    let S' : Finset (Sym2 ((Finset.univ : Finset V) : Set V)) :=
      T'.edgeFinset.filter fun e ↦ Sym2.map Subtype.val e ∈ S
    have hS'coe : (S' : Set (Sym2 ((Finset.univ : Finset V) : Set V))) =
        { e | Sym2.map Subtype.val e ∈ (S : Set (Sym2 V)) } := by
      ext e
      simp only [S', Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
        Set.mem_ofPred_eq, and_iff_right_iff_imp]
      intro heS
      induction e using Sym2.ind with
      | _ x y => exact hST heS
    have hS'subT' : (S' : Set _) ⊆ T'.edgeSet := by
      intro e he
      exact SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1
    have hpartEq : liftedComponentPartition T' (S' : Set _) =
        componentPartition T (S : Set (Sym2 V)) := by
      rw [componentPartition_eq_lifted, hS'coe]
    have hmulS' : ∀ D ∈ liftedComponentPartition T' (S' : Set _),
        ∃ r : ℕ, regionPop pop D = (r : ℝ) * idealPop pop k := by
      intro D hD
      exact ⟨1, by rw [Nat.cast_one, one_mul]; exact hpopS D (hpartEq ▸ hD)⟩
    have hEqValid : validExactCutEdges pop (idealPop pop k) T' = S' := by
      ext e
      rw [mem_validExactCutEdges]
      constructor
      · intro heValid
        by_contra heNotS'
        induction e using Sym2.ind with
        | _ x y =>
          have hxy : T'.Adj x y := heValid.1
          have hxyDel : (T'.deleteEdges (S' : Set _)).Adj x y :=
            (SimpleGraph.deleteEdges_adj).mpr ⟨hxy, heNotS'⟩
          set c := (T'.deleteEdges (S' : Set _)).connectedComponentMk x
          set D := (componentFinset (T'.deleteEdges (S' : Set _)) c).image Subtype.val
          have hDpart : D ∈ liftedComponentPartition T' (S' : Set _) :=
            mem_liftedComponentPartition.mpr ⟨c, rfl⟩
          have hDU : D ⊆ Finset.univ := Finset.subset_univ D
          have hxD : x.1 ∈ D := Finset.mem_image.mpr ⟨x, mem_componentFinset.mpr rfl, rfl⟩
          have hyD : y.1 ∈ D := Finset.mem_image.mpr
            ⟨y, mem_componentFinset.mpr
              (SimpleGraph.ConnectedComponent.sound hxyDel.reachable.symm), rfl⟩
          have hab : (restrictTreeToPart hDU T').Adj ⟨x.1, hxD⟩ ⟨y.1, hyD⟩ :=
            (restrictTreeToPart_adj hDU T' ⟨x.1, hxD⟩ ⟨y.1, hyD⟩).mpr hxy
          have hvalidD : IsValidExactCutEdge pop (idealPop pop k) (restrictTreeToPart hDU T')
              s(⟨x.1, hxD⟩, ⟨y.1, hyD⟩) :=
            (isValidExactCutEdge_restrict_iff hpop hI hT'.2 hmulS' hDpart hDU hab).mpr heValid
          have hTD : (restrictTreeToPart hDU T').IsTree :=
            (isSpanningTree_restrictTreeToPart hT' hDpart hDU).2
          have hunspl := isUnsplittable_of_regionPop_eq hpop hI (hpopS D (hpartEq ▸ hDpart)) hTD
          have hmem := mem_validExactCutEdges.mpr hvalidD
          rw [IsUnsplittable] at hunspl
          rw [hunspl] at hmem
          exact Finset.notMem_empty _ hmem
      · intro heS'
        exact isValidExactCutEdge_of_mem_cut_of_mul hS'subT' hmulS' heS'
    have hS'img : S'.image (Sym2.map Subtype.val) = S := by
      ext e
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨e', he', rfl⟩
        exact (Finset.mem_filter.mp he').2
      · intro heS
        induction e using Sym2.ind with
        | _ u v =>
          refine ⟨s(⟨u, Finset.mem_univ u⟩, ⟨v, Finset.mem_univ v⟩), ?_, rfl⟩
          exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr (hST heS), heS⟩
    rw [hcardValid, hEqValid, ← hScard, ← hS'img,
      Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  · intro hcard
    refine ⟨hT, validExactCutEdgesTop pop k T, hcard, ?_, ?_⟩
    · intro e he
      exact (mem_validExactCutEdgesTop.mp he).1
    · intro D hD
      rw [← completeCutPartition, completeCutPartition_eq_allValidCuts] at hD
      set P := allValidCutsPartition pop (idealPop pop k) T'
      have hP : IsConnectedPartition G Finset.univ P :=
        isConnectedPartition_allValidCutsPartition hT'.1
      have hPcard : P.card = k := by
        have hPcard' := card_liftedComponentPartition_eq_card_add_one hT'.2
          (validExactCutEdges_subset_edgeSet pop (idealPop pop k) T')
        change P.card = (validExactCutEdges pop (idealPop pop k) T').card + 1 at hPcard'
        omega
      have hU : regionPop pop (Finset.univ : Finset V) = (k : ℝ) * idealPop pop k :=
        (mul_idealPop_eq_total pop (by omega)).symm
      have hmul := regionPop_mul_of_mem_liftedComponentPartition_subset_valid hpop hI hT'.2 hU
        (Finset.Subset.refl _)
      choose r hr1 hrEq using hmul
      have hsum_r : ∑ A ∈ P.attach, r A.1 A.2 = k := by
        have hsum_pop : ∑ A ∈ P.attach, regionPop pop A.1 = (k : ℝ) * idealPop pop k := by
          rw [Finset.sum_attach P (fun A ↦ regionPop pop A), ← hP.regionPop_eq_sum pop, hU]
        have hsum_cast : ((∑ A ∈ P.attach, r A.1 A.2 : ℕ) : ℝ) * idealPop pop k =
            (k : ℝ) * idealPop pop k := by
          rw [Nat.cast_sum, Finset.sum_mul, ← hsum_pop]
          exact Finset.sum_congr rfl fun A _ ↦ (hrEq A.1 A.2).symm
        exact Nat.cast_injective (mul_right_cancel₀ hI.ne' hsum_cast)
      have hall_one : ∀ A ∈ P.attach, r A.1 A.2 = 1 := by
        have hge : ∀ A ∈ P.attach, 1 ≤ r A.1 A.2 := fun A _ ↦ hr1 A.1 A.2
        have hcardAtt : P.attach.card = k := by rw [Finset.card_attach, hPcard]
        by_contra hnot
        push Not at hnot
        obtain ⟨B, hB, hBne⟩ := hnot
        have hBgt : 1 < r B.1 B.2 := by have := hge B hB; omega
        have hlt : ∑ A ∈ P.attach, 1 < ∑ A ∈ P.attach, r A.1 A.2 :=
          Finset.sum_lt_sum hge ⟨B, hB, hBgt⟩
        rw [Finset.sum_const, smul_eq_mul, mul_one, hcardAtt, hsum_r] at hlt
        omega
      have hrD := hall_one ⟨D, hD⟩ (Finset.mem_attach _ _)
      rw [hrEq D hD, hrD, Nat.cast_one, one_mul]

/-- Every completely cuttable spanning tree induces an exact-balance `k`-district plan via
`completeCutPartition`. -/
theorem IsCompletelyCuttable.isExactPlan_completeCutPartition [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {pop : V → ℝ} (hpop : ∀ v, 0 < pop v) {k : ℕ} (hk : 1 ≤ k)
    {T : SimpleGraph V} (hT : IsCompletelyCuttable G pop k T) :
    IsExactPlan G pop k (completeCutPartition pop k T) := by
  classical
  have hTspan : SimpleGraph.IsSpanningTree G T := hT.1
  have hcard : (validExactCutEdgesTop pop k T).card = k - 1 :=
    (isCompletelyCuttable_iff_card_validExactCutEdges hpop hk hTspan).mp hT
  have : Nonempty V := hTspan.2.connected.nonempty
  have hI : 0 < idealPop pop k := idealPop_pos hpop hk
  set T' := liftToUniv T
  have hT' : SimpleGraph.IsSpanningTree (G.induce ((Finset.univ : Finset V) : Set V)) T' :=
    isSpanningTree_liftToUniv_iff.mpr hTspan
  rw [completeCutPartition_eq_allValidCuts]
  set P := allValidCutsPartition pop (idealPop pop k) T'
  have hconn : IsConnectedPartition G Finset.univ P :=
    isConnectedPartition_allValidCutsPartition hT'.1
  have hcardValid : (validExactCutEdgesTop pop k T).card =
      (validExactCutEdges pop (idealPop pop k) T').card := by
    rw [← validExactCutEdges_liftToUniv pop k T]
    exact Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hPcard : P.card = k := by
    have hPcard' := card_liftedComponentPartition_eq_card_add_one hT'.2
      (validExactCutEdges_subset_edgeSet pop (idealPop pop k) T')
    change P.card = (validExactCutEdges pop (idealPop pop k) T').card + 1 at hPcard'
    omega
  have hU : regionPop pop (Finset.univ : Finset V) = (k : ℝ) * idealPop pop k :=
    (mul_idealPop_eq_total pop (by omega)).symm
  have hmul := regionPop_mul_of_mem_liftedComponentPartition_subset_valid hpop hI hT'.2 hU
    (Finset.Subset.refl _)
  choose r hr1 hrEq using hmul
  have hsum_r : ∑ A ∈ P.attach, r A.1 A.2 = k := by
    have hsum_pop : ∑ A ∈ P.attach, regionPop pop A.1 = (k : ℝ) * idealPop pop k := by
      rw [Finset.sum_attach P (fun A ↦ regionPop pop A), ← hconn.regionPop_eq_sum pop, hU]
    have hsum_cast : ((∑ A ∈ P.attach, r A.1 A.2 : ℕ) : ℝ) * idealPop pop k =
        (k : ℝ) * idealPop pop k := by
      rw [Nat.cast_sum, Finset.sum_mul, ← hsum_pop]
      exact Finset.sum_congr rfl fun A _ ↦ (hrEq A.1 A.2).symm
    exact Nat.cast_injective (mul_right_cancel₀ hI.ne' hsum_cast)
  refine ⟨hconn, hPcard, fun D hD ↦ ?_⟩
  have hge : ∀ A ∈ P.attach, 1 ≤ r A.1 A.2 := fun A _ ↦ hr1 A.1 A.2
  have hcardAtt : P.attach.card = k := by rw [Finset.card_attach, hPcard]
  have hrD : r D hD = 1 := by
    by_contra hne
    have hgt : 1 < r D hD := by have := hr1 D hD; omega
    have hlt : ∑ A ∈ P.attach, 1 < ∑ A ∈ P.attach, r A.1 A.2 :=
      Finset.sum_lt_sum hge ⟨⟨D, hD⟩, Finset.mem_attach _ _, hgt⟩
    rw [Finset.sum_const, smul_eq_mul, mul_one, hcardAtt, hsum_r] at hlt
    omega
  rw [hrEq D hD, hrD, Nat.cast_one, one_mul]

/-- **Exact Count for Proposition 1 (Complete Cut, Section 3)**: for any exact-balance `k`-district
plan `P` (`k ≥ 1`, positive node populations), the number of completely cuttable spanning trees of
`G` that induce `P` equals `ST(G / P) * ∏ D ∈ P, ST(D)`. -/
theorem card_completelyCuttableTrees_inducing_plan [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {pop : V → ℝ} (hpop : ∀ v, 0 < pop v) {k : ℕ} (hk : 1 ≤ k)
    {P : Finset (Finset V)} (hP : IsExactPlan G pop k P) :
    ((completelyCuttableTrees G pop k).filter fun T ↦ completeCutPartition pop k T = P).card =
      quotientSpanningTreeCount G P hP.pairwiseDisjoint * spanningTreeWeight G P := by
  classical
  have : Nonempty V := by
    have hPne : P.Nonempty := Finset.card_pos.mp (by rw [hP.card_eq]; omega)
    obtain ⟨D, hD⟩ := hPne
    obtain ⟨v, _⟩ := hP.nonempty D hD
    exact ⟨v⟩
  have hI : 0 < idealPop pop k := idealPop_pos hpop hk
  have hmaster := card_allValidCutsPartition_eq (G := G) hpop hI hP.toIsConnectedPartition
    (fun D hD ↦ ⟨1, le_rfl, by rw [Nat.cast_one, one_mul]; exact hP.exact_pop D hD⟩)
  have hunspl : (∏ D ∈ P, unsplittableSpanningTreeCount G pop (idealPop pop k) D) =
      spanningTreeWeight G P := by
    rw [spanningTreeWeight_eq_prod]
    refine Finset.prod_congr rfl fun D hD ↦ ?_
    exact unsplittableSpanningTreeCount_eq_of_regionPop_eq hpop hI (hP.exact_pop D hD)
  rw [hunspl] at hmaster
  rw [← hmaster]
  refine Finset.card_bij (fun T _ ↦ liftToUniv T) ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, mem_completelyCuttableTrees, mem_inducedSpanningTrees] at hT ⊢
    exact ⟨isSpanningTree_liftToUniv_iff.mpr hT.1.1,
      (completeCutPartition_eq_allValidCuts pop k T).symm.trans hT.2⟩
  · intro T₁ _ T₂ _ hEq
    ext u v
    have h := congrArg (fun H : SimpleGraph ((Finset.univ : Finset V) : Set V) ↦
      H.Adj ⟨u, Finset.mem_univ u⟩ ⟨v, Finset.mem_univ v⟩) hEq
    exact Eq.to_iff h
  · intro T' hT'
    simp only [Finset.mem_filter, mem_inducedSpanningTrees] at hT'
    set T := dropFromUniv T'
    have hlift : liftToUniv T = T' := by
      ext x y
      rfl
    have hTspan : SimpleGraph.IsSpanningTree G T :=
      isSpanningTree_liftToUniv_iff.mp (hlift.symm ▸ hT'.1)
    have hpart : completeCutPartition pop k T = P := by
      rw [completeCutPartition_eq_allValidCuts, hlift]
      exact hT'.2
    have hcardValid : (validExactCutEdgesTop pop k T).card = k - 1 := by
      have hcardLift := card_liftedComponentPartition_eq_card_add_one hT'.1.2
        (validExactCutEdges_subset_edgeSet pop (idealPop pop k) T')
      rw [← allValidCutsPartition, hT'.2, hP.card_eq] at hcardLift
      have hEqCard : (validExactCutEdgesTop pop k T).card =
          (validExactCutEdges pop (idealPop pop k) T').card := by
        rw [← validExactCutEdges_liftToUniv pop k T, hlift]
        exact Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
      omega
    refine ⟨T, ?_, hlift⟩
    rw [Finset.mem_filter, mem_completelyCuttableTrees]
    exact ⟨(isCompletelyCuttable_iff_card_validExactCutEdges hpop hk hTspan).mpr hcardValid, hpart⟩

end CompleteCuttability

end Papers.arxiv_2603_18347
