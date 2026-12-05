module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kauê Cardoso, "Line Multigraphs of
   Hypergraphs" ("Line Multigraphs of General Hypergraphs"), arXiv:2601.09174v2 (2026-07-27),
   https://arxiv.org/abs/2601.09174. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.TreeLike
public import PaperLib.Combinatorics.Hypergraph.SpectralTensor
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2601_09174.MultigraphAdj
public import Papers.arxiv_2601_09174.Preliminaries

import PaperLib.Combinatorics.ExtremalGraphTheory.MaximalIndepCount
import Mathlib.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Regularity, Edge Colorings, Collars, and Zagreb Index of Line Multigraphs

This module formalizes the vertex-degree, regularity, edge-coloring, and collar theory of
hypergraphs and their line multigraphs from Section 3 of Kauê Cardoso, "Line Multigraphs of General
Hypergraphs" (`arXiv:2601.09174v2`), strictly inside `namespace Papers.arxiv_2601_09174`, under
standard Lean axioms (plus supplementary Zagreb-index edge-count identities).

## Main declarations & source correspondence (`Line_Arxiv.tex` lines 193–308)

* Lemma (, lines 193–200): `degree_lineMultigraph_eq_sum_sub_one`,
  `degree_lineMultigraph_eq_sum_sub_one_of_finite_vertexSet`,
  `degree_lineMultigraph_add_ncard_eq_sum`, `degree_lineMultigraph_eq_sum_sub_ncard`.
* Definitions & Lemma (, ,
  , lines 202–220): canonical `Hypergraph.IsRegularOfDegree` and
  `Hypergraph.IsRegular` (from `PaperLib.Combinatorics.Hypergraph.SpectralTensor`),
  `edgeDegreeSum`, `skewEdgeDegreeSum`, `IsEdgeRegular`, `IsSkewEdgeRegular`,
  `isEdgeRegular_iff_isSkewEdgeRegular_of_isUniform`.
* Example (lines 222–224): `toHypergraph_degree_eq`, `edgeDegreeSum_toHypergraph_pair`,
  `isEdgeRegular_toHypergraph_iff`, `isSkewEdgeRegular_toHypergraph_iff`.
* Theorem (, lines 226–232) & Remark (lines 234–236):
  `isRegularOfDegree_lineMultigraph_iff`, `isRegularGraph_lineMultigraph_iff`,
  `degree_lineMultigraph_of_isRegularOfDegree`,
  `isRegularOfDegree_lineMultigraph_of_isUniform_isRegular`.
* Definitions, Example, Theorem & Remark (, ,
  , , lines 239–308): `IsEdgeColoring`,
  `IsCollar`, `IsCollar.isRegularOfDegree`, `IsCollar.exists_pair_incEdges`,
  `IsCollar.existsUnique_mem_color`, `isCollar_toHypergraph_iff_even_cycle`,
  `isBipartite_lineMultigraph_of_isCollar` (using canonical
  `(lineMultigraph H).toSimpleGraph.IsBipartite`), `isRegular_isBipartite_of_isUniform_isCollar`.
* Supplementary edge-count identities (`zagrebIndex`, `two_mul_ncard_edgeSet_lineMultigraph`):
  retained from the earlier draft (removed in `v2` `Line_Arxiv.tex`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_09174

open scoped Finset Hypergraph Sym2

/-! ### 1. Vertex Degree in Line Multigraphs -/

section LineMultigraphDegree

variable {V : Type*}

private lemma one_le_degree_of_mem_edgeSet {H : Hypergraph V} (hE : E(H).Finite) {e : Set V}
    (he : e ∈ E(H)) {v : V} (hv : v ∈ e) : 1 ≤ H.degree v :=
  (Set.ncard_pos (hE.subset (H.incEdges_subset_edgeSet v))).mpr
    ⟨e, Hypergraph.mem_incEdges_iff.mpr ⟨he, hv⟩⟩

private lemma incidenceSet_lineMultigraph_eq_biUnion {H : Hypergraph V} {e : Set V}
    (he : e ∈ E(H)) (hef : e.Finite) :
    (lineMultigraph H).incidenceSet e =
      ⋃ v ∈ hef.toFinset, (fun f : Set V ↦ (s(e, f), v)) '' (H.incEdges v \ {e}) := by
  ext ⟨q, w⟩
  simp only [Graph.mem_incidenceSet, Graph.Inc, lineMultigraph_isLink_iff, Set.mem_iUnion,
    Set.Finite.mem_toFinset, Set.mem_image, Set.mem_sdiff, Hypergraph.mem_incEdges_iff,
    Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨f, -, hf, hne, ⟨hwe, hwf⟩, hq⟩
    exact ⟨w, hwe, f, ⟨⟨hf, hwf⟩, hne.symm⟩, hq.symm, rfl⟩
  · rintro ⟨v, hve, f, ⟨⟨hf, hvf⟩, hne⟩, hq, rfl⟩
    exact ⟨f, he, hf, Ne.symm hne, ⟨hve, hvf⟩, hq.symm⟩

private lemma ncard_biUnion_finset_disjoint {ι γ : Type*} (s : Finset ι) (g : ι → Set γ)
    (hdisj : (s : Set ι).PairwiseDisjoint g) (hfin : ∀ i ∈ s, (g i).Finite) :
    (⋃ i ∈ s, g i).ncard = ∑ i ∈ s, (g i).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hga : (g a).Finite := hfin a (Finset.mem_insert_self a s)
    have hgs : (⋃ i ∈ s, g i).Finite :=
      s.finite_toSet.biUnion fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    have hd : Disjoint (g a) (⋃ i ∈ s, g i) := Set.disjoint_iUnion₂_right.mpr fun i hi ↦
      hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h ↦ ha (h ▸ hi))
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, Set.ncard_union_eq hd hga hgs,
      ih (hdisj.subset (by simp)) (fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi))]

/-- In a hypergraph with finite hyperedge set `E(H)`, the degree of a finite hyperedge `e ∈ E(H)`
in `lineMultigraph H` equals `∑ v ∈ hef.toFinset, (H.degree v - 1)`. -/
theorem degree_lineMultigraph_eq_sum_sub_one {H : Hypergraph V} (hE : E(H).Finite) {e : Set V}
    (he : e ∈ E(H)) (hef : e.Finite) :
    graphDegree (lineMultigraph H) e = ∑ v ∈ hef.toFinset, (H.degree v - 1) := by
  rw [graphDegree_eq_incidenceCount, Graph.incidenceCount_def,
    incidenceSet_lineMultigraph_eq_biUnion he hef, ncard_biUnion_finset_disjoint]
  · refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hinj : Function.Injective (fun f : Set V ↦ (s(e, f), v)) := fun _ _ h ↦ by
      rcases Sym2.eq_iff.mp (Prod.mk.inj h).1 with ⟨-, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    rw [Set.ncard_image_of_injective _ hinj, Set.ncard_sdiff_singleton_of_mem
      (Hypergraph.mem_incEdges_iff.mpr ⟨he, hef.mem_toFinset.mp hv⟩), Hypergraph.degree_def]
  · intro v₁ _ v₂ _ hne
    exact Set.disjoint_left.mpr fun ⟨_, _⟩ ⟨_, _, h₁⟩ ⟨_, _, h₂⟩ ↦
      hne ((Prod.mk.inj h₁).2.trans (Prod.mk.inj h₂).2.symm)
  · exact fun v _ ↦ ((hE.subset (H.incEdges_subset_edgeSet v)).sdiff).image _

/-- Finite-vertex version of `degree_lineMultigraph_eq_sum_sub_one`. -/
theorem degree_lineMultigraph_eq_sum_sub_one_of_finite_vertexSet {H : Hypergraph V}
    (hV : V(H).Finite) {e : Set V} (he : e ∈ E(H)) :
    graphDegree (lineMultigraph H) e =
      ∑ v ∈ (H.finite_of_mem_edgeSet hV he).toFinset, (H.degree v - 1) :=
  degree_lineMultigraph_eq_sum_sub_one (H.finite_edgeSet_of_finite_vertexSet hV) he
    (H.finite_of_mem_edgeSet hV he)

/-- Adding `e.ncard` to `graphDegree (lineMultigraph H) e` gives the vertex-degree sum over `e`. -/
theorem degree_lineMultigraph_add_ncard_eq_sum {H : Hypergraph V} (hE : E(H).Finite) {e : Set V}
    (he : e ∈ E(H)) (hef : e.Finite) :
    graphDegree (lineMultigraph H) e + e.ncard = ∑ v ∈ hef.toFinset, H.degree v := by
  have hc : e.ncard = ∑ _v ∈ hef.toFinset, 1 := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, Set.ncard_eq_toFinset_card e hef]
  rw [degree_lineMultigraph_eq_sum_sub_one hE he hef, hc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have h1 : 1 ≤ H.degree v := one_le_degree_of_mem_edgeSet hE he (hef.mem_toFinset.mp hv)
  omega

/-- The degree of `e ∈ E(H)` in `lineMultigraph H` equals `(∑ v ∈ hef.toFinset, d_H(v)) - |e|`. -/
theorem degree_lineMultigraph_eq_sum_sub_ncard {H : Hypergraph V} (hE : E(H).Finite) {e : Set V}
    (he : e ∈ E(H)) (hef : e.Finite) :
    graphDegree (lineMultigraph H) e = (∑ v ∈ hef.toFinset, H.degree v) - e.ncard := by
  have h := degree_lineMultigraph_add_ncard_eq_sum hE he hef; omega

end LineMultigraphDegree

/-! ### 2. Regularity, Edge-Regularity, and Skew Edge-Regularity -/

section RegularityAndSkew

variable {V : Type*}

/-- Sum of vertex degrees `∑ᶠ v ∈ e, H.degree v` along a vertex set `e`. -/
noncomputable def edgeDegreeSum (H : Hypergraph V) (e : Set V) : ℕ := ∑ᶠ v ∈ e, H.degree v

/-- Definitional unfolding of `edgeDegreeSum`. -/
lemma edgeDegreeSum_def (H : Hypergraph V) (e : Set V) :
    edgeDegreeSum H e = ∑ᶠ v ∈ e, H.degree v := (rfl)

/-- When `e` is finite, `edgeDegreeSum H e` equals `∑ v ∈ hef.toFinset, H.degree v`. -/
theorem edgeDegreeSum_eq_sum {H : Hypergraph V} {e : Set V} (hef : e.Finite) :
    edgeDegreeSum H e = ∑ v ∈ hef.toFinset, H.degree v :=
  finsum_mem_eq_finite_toFinset_sum _ hef

/-- Sum of shifted vertex degrees `∑ᶠ v ∈ e, (H.degree v - 1)` along a vertex set `e`. -/
noncomputable def skewEdgeDegreeSum (H : Hypergraph V) (e : Set V) : ℕ :=
  ∑ᶠ v ∈ e, (H.degree v - 1)

/-- Definitional unfolding of `skewEdgeDegreeSum`. -/
lemma skewEdgeDegreeSum_def (H : Hypergraph V) (e : Set V) :
    skewEdgeDegreeSum H e = ∑ᶠ v ∈ e, (H.degree v - 1) := (rfl)

/-- When `e` is finite, `skewEdgeDegreeSum H e` equals `∑ v ∈ hef.toFinset, (H.degree v - 1)`. -/
theorem skewEdgeDegreeSum_eq_sum {H : Hypergraph V} {e : Set V} (hef : e.Finite) :
    skewEdgeDegreeSum H e = ∑ v ∈ hef.toFinset, (H.degree v - 1) :=
  finsum_mem_eq_finite_toFinset_sum _ hef

/-- For a finite hyperedge `e ∈ E(H)` in a hypergraph with `E(H).Finite`,
`skewEdgeDegreeSum H e + e.ncard = edgeDegreeSum H e`. -/
theorem skewEdgeDegreeSum_add_ncard_eq {H : Hypergraph V} (hE : E(H).Finite) {e : Set V}
    (he : e ∈ E(H)) (hef : e.Finite) :
    skewEdgeDegreeSum H e + e.ncard = edgeDegreeSum H e := by
  have hc : e.ncard = ∑ _v ∈ hef.toFinset, 1 := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, Set.ncard_eq_toFinset_card e hef]
  rw [skewEdgeDegreeSum_eq_sum hef, edgeDegreeSum_eq_sum hef, hc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have h1 : 1 ≤ H.degree v := one_le_degree_of_mem_edgeSet hE he (hef.mem_toFinset.mp hv)
  omega

/-- For a finite hyperedge `e ∈ E(H)` in a hypergraph with `E(H).Finite`,
`skewEdgeDegreeSum H e = edgeDegreeSum H e - e.ncard`. -/
theorem skewEdgeDegreeSum_eq_sub_ncard {H : Hypergraph V} (hE : E(H).Finite) {e : Set V}
    (he : e ∈ E(H)) (hef : e.Finite) :
    skewEdgeDegreeSum H e = edgeDegreeSum H e - e.ncard := by
  have h := skewEdgeDegreeSum_add_ncard_eq hE he hef; omega

/-- For finite `V(H)`, `graphDegree (lineMultigraph H) e = skewEdgeDegreeSum H e` on `E(H)`. -/
theorem degree_lineMultigraph_eq_skewEdgeDegreeSum {H : Hypergraph V} (hV : V(H).Finite)
    {e : Set V} (he : e ∈ E(H)) :
    graphDegree (lineMultigraph H) e = skewEdgeDegreeSum H e := by
  rw [degree_lineMultigraph_eq_sum_sub_one_of_finite_vertexSet hV he,
    skewEdgeDegreeSum_eq_sum (H.finite_of_mem_edgeSet hV he)]

/-- A hypergraph `H` is *edge-regular* if `edgeDegreeSum H e` is constant over all `e ∈ E(H)`. -/
def IsEdgeRegular (H : Hypergraph V) : Prop := ∃ C : ℕ, ∀ e ∈ E(H), edgeDegreeSum H e = C

/-- Definitional unfolding of `IsEdgeRegular`. -/
lemma isEdgeRegular_def (H : Hypergraph V) :
    IsEdgeRegular H ↔ ∃ C : ℕ, ∀ e ∈ E(H), edgeDegreeSum H e = C := Iff.rfl

/-- Characterization of `IsEdgeRegular`. -/
@[simp, grind =]
theorem isEdgeRegular_iff (H : Hypergraph V) :
    IsEdgeRegular H ↔ ∃ C : ℕ, ∀ e ∈ E(H), edgeDegreeSum H e = C := Iff.rfl

/-- `H` is edge-regular if and only if all hyperedges have equal `edgeDegreeSum`. -/
theorem isEdgeRegular_iff_forall_eq (H : Hypergraph V) :
    IsEdgeRegular H ↔ ∀ e₁ ∈ E(H), ∀ e₂ ∈ E(H), edgeDegreeSum H e₁ = edgeDegreeSum H e₂ := by
  rw [isEdgeRegular_iff]
  refine ⟨fun ⟨C, hC⟩ e₁ he₁ e₂ he₂ ↦ (hC e₁ he₁).trans (hC e₂ he₂).symm, fun h ↦ ?_⟩
  rcases E(H).eq_empty_or_nonempty with hemp | ⟨e₀, he₀⟩
  · exact ⟨0, fun e he ↦ absurd (hemp ▸ he) (Set.notMem_empty e)⟩
  · exact ⟨edgeDegreeSum H e₀, fun e he ↦ h e he e₀ he₀⟩

/-- A hypergraph `H` is *skew edge-regular* if `skewEdgeDegreeSum H e` is constant on `E(H)`. -/
def IsSkewEdgeRegular (H : Hypergraph V) : Prop := ∃ D : ℕ, ∀ e ∈ E(H), skewEdgeDegreeSum H e = D

/-- Definitional unfolding of `IsSkewEdgeRegular`. -/
lemma isSkewEdgeRegular_def (H : Hypergraph V) :
    IsSkewEdgeRegular H ↔ ∃ D : ℕ, ∀ e ∈ E(H), skewEdgeDegreeSum H e = D := Iff.rfl

/-- Characterization of `IsSkewEdgeRegular`. -/
@[simp, grind =]
theorem isSkewEdgeRegular_iff (H : Hypergraph V) :
    IsSkewEdgeRegular H ↔ ∃ D : ℕ, ∀ e ∈ E(H), skewEdgeDegreeSum H e = D := Iff.rfl

/-- `H` is skew edge-regular if and only if all hyperedges have equal `skewEdgeDegreeSum`. -/
theorem isSkewEdgeRegular_iff_forall_eq (H : Hypergraph V) :
    IsSkewEdgeRegular H ↔
      ∀ e₁ ∈ E(H), ∀ e₂ ∈ E(H), skewEdgeDegreeSum H e₁ = skewEdgeDegreeSum H e₂ := by
  rw [isSkewEdgeRegular_iff]
  refine ⟨fun ⟨D, hD⟩ e₁ he₁ e₂ he₂ ↦ (hD e₁ he₁).trans (hD e₂ he₂).symm, fun h ↦ ?_⟩
  rcases E(H).eq_empty_or_nonempty with hemp | ⟨e₀, he₀⟩
  · exact ⟨0, fun e he ↦ absurd (hemp ▸ he) (Set.notMem_empty e)⟩
  · exact ⟨skewEdgeDegreeSum H e₀, fun e he ↦ h e he e₀ he₀⟩

/-- For a `k`-uniform hypergraph with `E(H).Finite`, edge-regularity and skew edge-regularity are
equivalent. -/
theorem isEdgeRegular_iff_isSkewEdgeRegular_of_isUniform {H : Hypergraph V} {k : ℕ}
    (hE : E(H).Finite) (hu : H.IsUniform k) :
    IsEdgeRegular H ↔ IsSkewEdgeRegular H := by
  rw [isEdgeRegular_iff_forall_eq, isSkewEdgeRegular_iff_forall_eq]
  constructor <;> intro h e₁ he₁ e₂ he₂
  · rw [skewEdgeDegreeSum_eq_sub_ncard hE he₁ (hu.finite_of_mem he₁),
      skewEdgeDegreeSum_eq_sub_ncard hE he₂ (hu.finite_of_mem he₂),
      hu.ncard_eq he₁, hu.ncard_eq he₂, h e₁ he₁ e₂ he₂]
  · rw [← skewEdgeDegreeSum_add_ncard_eq hE he₁ (hu.finite_of_mem he₁),
      ← skewEdgeDegreeSum_add_ncard_eq hE he₂ (hu.finite_of_mem he₂),
      hu.ncard_eq he₁, hu.ncard_eq he₂, h e₁ he₁ e₂ he₂]

end RegularityAndSkew

/-! ### 3. Simple-Graph Edge-Regularity Characterization -/

section SimpleGraphEdgeRegularity

variable {V : Type*}

/-- Viewing a finite simple graph `G` as `G.toHypergraph` preserves vertex degrees. -/
theorem toHypergraph_degree_eq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.toHypergraph.degree v = G.degree v := by
  have heq : G.toHypergraph.incEdges v =
      (fun w ↦ ({v, w} : Set V)) '' (G.neighborFinset v : Set V) := by
    ext e
    simp only [Hypergraph.mem_incEdges_iff, SimpleGraph.toHypergraph_edgeSet, Set.mem_ofPred_eq,
      Set.mem_image, Finset.mem_coe, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨⟨a, b, hab, rfl⟩, rfl | rfl⟩
      · exact ⟨b, hab, rfl⟩
      · exact ⟨a, hab.symm, Set.pair_comm v a⟩
    · rintro ⟨w, hvw, rfl⟩
      exact ⟨⟨v, w, hvw, rfl⟩, Set.mem_insert v {w}⟩
  have hinj : Function.Injective (fun w : V ↦ ({v, w} : Set V)) := fun w₁ w₂ h ↦ by
    have hp : ({v, w₁} : Set V) = {v, w₂} := h
    rcases hp ▸ Set.mem_insert_of_mem v (Set.mem_singleton w₁) with rfl | hw₁'
    · rcases hp.symm ▸ Set.mem_insert_of_mem w₁ rfl with rfl | hw₂'
      · rfl
      · exact (Set.mem_singleton_iff.mp hw₂').symm
    · exact Set.mem_singleton_iff.mp hw₁'
  rw [Hypergraph.degree_def, heq, Set.ncard_image_of_injective _ hinj,
    Set.ncard_coe_finset, G.card_neighborFinset_eq_degree]

/-- The hyperedge degree sum of `{u, v}` in `G.toHypergraph` for `G.Adj u v` equals
`G.degree u + G.degree v`. -/
theorem edgeDegreeSum_toHypergraph_pair [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) :
    edgeDegreeSum G.toHypergraph {u, v} = G.degree u + G.degree v := by
  classical
  have hef : ({u, v} : Set V).Finite := Set.toFinite _
  have hfin : hef.toFinset = {u, v} := by ext x; simp
  rw [edgeDegreeSum_eq_sum hef, hfin, Finset.sum_pair huv.ne, toHypergraph_degree_eq,
    toHypergraph_degree_eq]

private lemma finite_edgeSet_toHypergraph [Finite V] (G : SimpleGraph V) :
    E(G.toHypergraph).Finite :=
  G.toHypergraph.finite_edgeSet_of_finite_vertexSet (Set.toFinite _)

/-- A connected finite simple graph is edge-regular as a `2`-uniform hypergraph if and only if it
is regular or semi-regular bipartite. -/
theorem isEdgeRegular_toHypergraph_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    IsEdgeRegular G.toHypergraph ↔
      (∃ d : ℕ, G.IsRegularOfDegree d) ∨ IsSemiRegularBipartite G := by
  constructor
  · intro hER
    have : Nonempty V := hG.nonempty
    rcases subsingleton_or_nontrivial V with hsub | hnt
    · refine Or.inl ⟨0, fun v ↦ ?_⟩
      rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      exact fun u hu ↦ G.ne_of_adj ((G.mem_neighborFinset v u).mp hu) (Subsingleton.elim v u)
    obtain ⟨C, hC⟩ := (isEdgeRegular_iff G.toHypergraph).mp hER
    have hsum : ∀ {u v : V}, G.Adj u v → G.degree u + G.degree v = C := fun huv ↦
      (edgeDegreeSum_toHypergraph_pair huv).symm.trans
        (hC _ (SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr huv))
    by_cases hreg : ∃ d : ℕ, G.IsRegularOfDegree d
    · exact Or.inl hreg
    · refine Or.inr ?_
      obtain ⟨v₀⟩ := hG.nonempty
      have hnot_d₁ : ¬ G.IsRegularOfDegree (G.degree v₀) := fun hd₁ ↦ hreg ⟨G.degree v₀, hd₁⟩
      rw [SimpleGraph.IsRegularOfDegree] at hnot_d₁; push Not at hnot_d₁
      obtain ⟨b₀, hb₀⟩ := hnot_d₁; obtain ⟨wk⟩ := hG v₀ b₀
      have hwalk : ∀ {a z : V} (p : G.Walk a z), G.degree z ≠ G.degree a →
          ∃ x y : V, G.Adj x y ∧ G.degree x ≠ G.degree y := fun p ↦ by
        induction p with
        | nil => exact fun h ↦ absurd rfl h
        | @cons u w _ huw q ih =>
          exact fun hz ↦ if hu : G.degree w = G.degree u then ih (fun hzw ↦ hz (hzw.trans hu))
            else ⟨u, w, huw, Ne.symm hu⟩
      obtain ⟨a₁, b₁, hab₁, hda_ne_db⟩ := hwalk wk hb₀
      let da : ℕ := G.degree a₁; let db : ℕ := G.degree b₁
      have hdab_C : da + db = C := hsum hab₁
      let A : Set V := {v : V | G.degree v = da}; let B : Set V := {v : V | G.degree v = db}
      have hadj_AB : ∀ u v : V, G.Adj u v →
          (u ∈ A ∨ u ∈ B) → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) := fun u v huv hor ↦ by
        have huvC : G.degree u + G.degree v = C := hsum huv
        rcases hor with huA | huB
        · have : G.degree u = da := huA; exact Or.inl ⟨huA, show G.degree v = db by omega⟩
        · have : G.degree u = db := huB; exact Or.inr ⟨huB, show G.degree v = da by omega⟩
      have hmem_AB : ∀ v : V, v ∈ A ∨ v ∈ B := fun v ↦ by
        obtain ⟨p⟩ := hG a₁ v
        have hp : ∀ {x y : V} (q : G.Walk x y), (x ∈ A ∨ x ∈ B) → (y ∈ A ∨ y ∈ B) := fun q ↦ by
          induction q with
          | nil => exact id
          | @cons x z _ hxz r ih =>
            exact fun hx ↦ (hadj_AB x z hxz hx).elim (fun ⟨_, hz⟩ ↦ ih (Or.inr hz))
              (fun ⟨_, hz⟩ ↦ ih (Or.inl hz))
        exact hp p (Or.inl rfl)
      exact (isSemiRegularBipartite_iff G).mpr ⟨A, B, da, db,
        (isSemiRegularBipartiteWith_iff G A B da db).mpr ⟨⟨a₁, rfl⟩, ⟨b₁, rfl⟩,
          ⟨Set.disjoint_left.mpr (fun _ hvA hvB ↦ hda_ne_db (hvA.symm.trans hvB)),
            fun u v huv ↦ hadj_AB u v huv (hmem_AB u)⟩,
          Set.ext (fun v ↦ ⟨fun _ ↦ trivial, fun _ ↦ hmem_AB v⟩),
          fun _ hv ↦ hv, fun _ hv ↦ hv⟩⟩
  · rintro (⟨d, hd⟩ | hsr)
    · refine ⟨2 * d, ?_⟩
      rintro _ ⟨u, v, huv, rfl⟩
      rw [edgeDegreeSum_toHypergraph_pair huv, hd u, hd v, two_mul]
    · obtain ⟨A, B, d₁, d₂, hsr⟩ := (isSemiRegularBipartite_iff G).mp hsr
      obtain ⟨-, -, hbip, -, hdegA, hdegB⟩ :=
        (isSemiRegularBipartiteWith_iff G A B d₁ d₂).mp hsr
      refine ⟨d₁ + d₂, ?_⟩
      rintro _ ⟨u, v, huv, rfl⟩
      rw [edgeDegreeSum_toHypergraph_pair huv]
      rcases hbip.mem_of_adj huv with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
      · rw [hdegA u huA, hdegB v hvB]
      · rw [hdegB u huB, hdegA v hvA, add_comm]

/-- A connected finite simple graph is skew edge-regular as a `2`-uniform hypergraph if and only
if it is regular or semi-regular bipartite. -/
theorem isSkewEdgeRegular_toHypergraph_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    IsSkewEdgeRegular G.toHypergraph ↔
      (∃ d : ℕ, G.IsRegularOfDegree d) ∨ IsSemiRegularBipartite G := by
  rw [← isEdgeRegular_iff_isSkewEdgeRegular_of_isUniform (finite_edgeSet_toHypergraph G)
      G.toHypergraph_isUniform, isEdgeRegular_toHypergraph_iff hG]

end SimpleGraphEdgeRegularity

/-! ### 4. Regularity of Line Multigraphs -/

section LineMultigraphRegularity

variable {V : Type*}

/-- When `V(H)` is finite, `lineMultigraph H` is `D`-regular if and only if every hyperedge
`e ∈ E(H)` has `skewEdgeDegreeSum H e = D`. -/
theorem isRegularOfDegree_lineMultigraph_iff {H : Hypergraph V} (hV : V(H).Finite) (D : ℕ) :
    (lineMultigraph H).IsRegularOfDegree D ↔ ∀ e ∈ E(H), skewEdgeDegreeSum H e = D := by
  rw [isRegularOfDegree_iff_forall_degree_eq (finite_edgeSet_lineMultigraph hV) D,
    lineMultigraph_vertexSet]
  exact forall₂_congr fun _ he ↦ by rw [degree_lineMultigraph_eq_skewEdgeDegreeSum hV he]

/-- When `V(H)` is finite, `lineMultigraph H` is regular if and only if `H` is skew edge-regular.
-/
theorem isRegularGraph_lineMultigraph_iff {H : Hypergraph V} (hV : V(H).Finite) :
    IsRegularGraph (lineMultigraph H) ↔ IsSkewEdgeRegular H := by
  rw [isRegularGraph_iff, isSkewEdgeRegular_iff]
  exact exists_congr fun D ↦ isRegularOfDegree_lineMultigraph_iff hV D

/-- In a `d`-regular hypergraph with finite `V(H)`, every hyperedge `e ∈ E(H)` has degree
`e.ncard * (d - 1)` in `lineMultigraph H`. -/
theorem degree_lineMultigraph_of_isRegularOfDegree {H : Hypergraph V} {d : ℕ}
    (hV : V(H).Finite) (hreg : H.IsRegularOfDegree d) {e : Set V} (he : e ∈ E(H)) :
    graphDegree (lineMultigraph H) e = e.ncard * (d - 1) := by
  have hef : e.Finite := H.finite_of_mem_edgeSet hV he
  rw [degree_lineMultigraph_eq_sum_sub_one_of_finite_vertexSet hV he]
  have hcongr : ∀ v ∈ hef.toFinset, H.degree v - 1 = d - 1 := fun v hv ↦ by
    rw [(Hypergraph.isRegularOfDegree_iff H d).mp hreg v
      (H.mem_vertexSet_of_mem_edgeSet he (hef.mem_toFinset.mp hv))]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul,
    Set.ncard_eq_toFinset_card e hef]

/-- If `H` is `k`-uniform and `d`-regular with finite `V(H)`, then `lineMultigraph H` is
`(k * (d - 1))`-regular. -/
theorem isRegularOfDegree_lineMultigraph_of_isUniform_isRegular {H : Hypergraph V} {k d : ℕ}
    (hV : V(H).Finite) (hu : H.IsUniform k) (hreg : H.IsRegularOfDegree d) :
    (lineMultigraph H).IsRegularOfDegree (k * (d - 1)) := by
  rw [isRegularOfDegree_iff_forall_degree_eq (finite_edgeSet_lineMultigraph hV),
    lineMultigraph_vertexSet]
  intro e he
  rw [degree_lineMultigraph_of_isRegularOfDegree hV hreg he, hu.ncard_eq he]

end LineMultigraphRegularity

/-! ### 5. Zagreb Index and Edge Count of Line Multigraphs -/

section ZagrebIndex

variable {V : Type*}

/-- The *Zagreb index* `Z(H)` of a hypergraph `H`: `∑ᶠ v ∈ V(H), H.degree v ^ 2`. -/
noncomputable def zagrebIndex (H : Hypergraph V) : ℕ := ∑ᶠ v ∈ V(H), H.degree v ^ 2

/-- Definitional unfolding of `zagrebIndex`. -/
lemma zagrebIndex_def (H : Hypergraph V) :
    zagrebIndex H = ∑ᶠ v ∈ V(H), H.degree v ^ 2 := (rfl)

/-- When `V(H)` is finite, `zagrebIndex H` equals `∑ v ∈ hV.toFinset, H.degree v ^ 2`. -/
theorem zagrebIndex_eq_sum {H : Hypergraph V} (hV : V(H).Finite) :
    zagrebIndex H = ∑ v ∈ hV.toFinset, H.degree v ^ 2 :=
  finsum_mem_eq_finite_toFinset_sum _ hV

/-- When `V(H)` is finite, `2 * |E(lineMultigraph H)| + ∑ v ∈ V(H), d_H(v) = Z(H)`. -/
theorem two_mul_ncard_edgeSet_lineMultigraph_add_sum_degree {H : Hypergraph V}
    (hV : V(H).Finite) :
    2 * (Graph.edgeSet (lineMultigraph H)).ncard + ∑ v ∈ hV.toFinset, H.degree v =
      zagrebIndex H := by
  classical
  have _ : Finite (Graph.vertexSet (lineMultigraph H)) :=
    Set.finite_coe_iff.mpr (finite_vertexSet_lineMultigraph hV)
  have _ : Finite (Graph.edgeSet (lineMultigraph H)) :=
    Set.finite_coe_iff.mpr (finite_edgeSet_lineMultigraph hV)
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  have hhand : ∑ e ∈ (Set.toFinite (Graph.vertexSet (lineMultigraph H))).toFinset,
      graphDegree (lineMultigraph H) e = 2 * (Graph.edgeSet (lineMultigraph H)).ncard :=
    graph_sum_degree_toFinset_vertexSet_eq_two_mul_ncard_edgeSet (lineMultigraph H)
  have hfin_eq : (Set.toFinite (Graph.vertexSet (lineMultigraph H))).toFinset = hE.toFinset := by
    ext e; rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset, lineMultigraph_vertexSet]
  rw [hfin_eq] at hhand
  have hsum_deg : ∑ e ∈ hE.toFinset, graphDegree (lineMultigraph H) e =
      ∑ v ∈ hV.toFinset, H.degree v * (H.degree v - 1) := by
    have h1 : ∀ e ∈ hE.toFinset, graphDegree (lineMultigraph H) e =
        ∑ v ∈ hV.toFinset, if v ∈ e then H.degree v - 1 else 0 := fun e he ↦ by
      have heE : e ∈ E(H) := hE.mem_toFinset.mp he
      have hef : e.Finite := H.finite_of_mem_edgeSet hV heE
      rw [degree_lineMultigraph_eq_sum_sub_one hE heE hef]
      have hsub : hef.toFinset = hV.toFinset.filter (· ∈ e) := by
        ext v; simp only [Set.Finite.mem_toFinset, Finset.mem_filter]
        exact ⟨fun hv ↦ ⟨H.mem_vertexSet_of_mem_edgeSet heE hv, hv⟩, fun hv ↦ hv.2⟩
      rw [hsub, Finset.sum_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hcard : #(hE.toFinset.filter (v ∈ ·)) = H.degree v := by
      rw [Hypergraph.degree_def, Set.ncard_eq_toFinset_card _ (H.finite_incEdges hV v)]
      congr 1; ext e; simp
    rw [hcard]
  rw [← hhand, hsum_deg, ← Finset.sum_add_distrib, zagrebIndex_eq_sum hV]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rcases Nat.eq_zero_or_pos (H.degree v) with hd0 | hdpos
  · simp [hd0]
  · zify [hdpos]; ring

/-- Natural subtraction form of the line-multigraph edge count via the Zagreb index:
`2 * |E(lineMultigraph H)| = zagrebIndex H - ∑ᶠ v ∈ V(H), H.degree v`. -/
theorem two_mul_ncard_edgeSet_lineMultigraph {H : Hypergraph V} (hV : V(H).Finite) :
    2 * (Graph.edgeSet (lineMultigraph H)).ncard = zagrebIndex H - ∑ᶠ v ∈ V(H), H.degree v := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hV,
    ← two_mul_ncard_edgeSet_lineMultigraph_add_sum_degree hV]
  omega

/-- Real-valued average-degree form of the line-multigraph edge count:
`(|E(lineMultigraph H)| : ℝ) = (zagrebIndex H - H.order * hypergraphAvgDegree H) / 2`. -/
theorem ncard_edgeSet_lineMultigraph_cast_eq {H : Hypergraph V} (hV : V(H).Finite) :
    ((Graph.edgeSet (lineMultigraph H)).ncard : ℝ) =
      ((zagrebIndex H : ℝ) - (H.order : ℝ) * hypergraphAvgDegree H) / 2 := by
  have h := congrArg (Nat.cast (R := ℝ)) (two_mul_ncard_edgeSet_lineMultigraph_add_sum_degree hV)
  push_cast at h; rw [order_mul_hypergraphAvgDegree_eq_sum hV]; linarith

end ZagrebIndex

/-! ### 6. Edge Colorings, Collars, and Bipartiteness -/

section Collars

variable {V : Type*}

/-- A mapping `f : E(H) → Fin p` is an *edge `p`-coloring* of `H` if distinct intersecting
hyperedges receive distinct colors. -/
def IsEdgeColoring (H : Hypergraph V) (p : ℕ) (f : E(H) → Fin p) : Prop :=
  ∀ e₁ e₂ : E(H), e₁ ≠ e₂ → ((e₁ : Set V) ∩ (e₂ : Set V)).Nonempty → f e₁ ≠ f e₂

/-- Definitional unfolding of `IsEdgeColoring`. -/
lemma isEdgeColoring_def (H : Hypergraph V) (p : ℕ) (f : E(H) → Fin p) :
    IsEdgeColoring H p f ↔
      ∀ e₁ e₂ : E(H), e₁ ≠ e₂ → ((e₁ : Set V) ∩ (e₂ : Set V)).Nonempty → f e₁ ≠ f e₂ := Iff.rfl

/-- Characterization of `IsEdgeColoring`. -/
@[simp, grind =]
theorem isEdgeColoring_iff (H : Hypergraph V) (p : ℕ) (f : E(H) → Fin p) :
    IsEdgeColoring H p f ↔
      ∀ e₁ e₂ : E(H), e₁ ≠ e₂ → ((e₁ : Set V) ∩ (e₂ : Set V)).Nonempty → f e₁ ≠ f e₂ := Iff.rfl

/-- `f` is an edge `p`-coloring of `H` iff it is a proper vertex coloring of `H.lineGraph`. -/
theorem isEdgeColoring_iff_lineGraph (H : Hypergraph V) (p : ℕ) (f : E(H) → Fin p) :
    IsEdgeColoring H p f ↔ ∀ ⦃e₁ e₂ : E(H)⦄, H.lineGraph.Adj e₁ e₂ → f e₁ ≠ f e₂ := by
  simp [isEdgeColoring_iff, Hypergraph.lineGraph_adj]

/-- A hypergraph `H` is a *collar* if it is `2`-regular and admits an edge `2`-coloring. -/
def IsCollar (H : Hypergraph V) : Prop :=
  H.IsRegularOfDegree 2 ∧ ∃ f : E(H) → Fin 2, IsEdgeColoring H 2 f

/-- Definitional unfolding of `IsCollar`. -/
lemma isCollar_def (H : Hypergraph V) :
    IsCollar H ↔ H.IsRegularOfDegree 2 ∧ ∃ f : E(H) → Fin 2, IsEdgeColoring H 2 f :=
  Iff.rfl

/-- Characterization of `IsCollar`. -/
@[simp, grind =]
theorem isCollar_iff (H : Hypergraph V) :
    IsCollar H ↔ H.IsRegularOfDegree 2 ∧ ∃ f : E(H) → Fin 2, IsEdgeColoring H 2 f :=
  Iff.rfl

/-- Every collar is `2`-regular. -/
theorem IsCollar.isRegularOfDegree {H : Hypergraph V} (hc : IsCollar H) :
    H.IsRegularOfDegree 2 := hc.1

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x; exacts [Or.inl rfl, Or.inr rfl]

/-- In a `2`-regular hypergraph with an edge `2`-coloring `f`, every vertex `v ∈ V(H)` lies in
two hyperedges of colors `0` and `1` whose union is `H.incEdges v`. -/
theorem IsCollar.exists_pair_incEdges {H : Hypergraph V} (hreg : H.IsRegularOfDegree 2)
    {f : E(H) → Fin 2} (hf : IsEdgeColoring H 2 f) {v : V} (hv : v ∈ V(H)) :
    ∃ e₀ e₁ : E(H), v ∈ (e₀ : Set V) ∧ v ∈ (e₁ : Set V) ∧ f e₀ = 0 ∧ f e₁ = 1 ∧
      H.incEdges v = {(e₀ : Set V), (e₁ : Set V)} := by
  have hdeg : (H.incEdges v).ncard = 2 := by
    rw [← Hypergraph.degree_def, (Hypergraph.isRegularOfDegree_iff H 2).mp hreg v hv]
  obtain ⟨a, b, hab, hinc⟩ := Set.ncard_eq_two.mp hdeg
  have ha_mem : a ∈ H.incEdges v := hinc ▸ Set.mem_insert a {b}
  have hb_mem : b ∈ H.incEdges v := hinc ▸ Set.mem_insert_of_mem a (Set.mem_singleton b)
  let ea : E(H) := ⟨a, ha_mem.1⟩; let eb : E(H) := ⟨b, hb_mem.1⟩
  have hfne : f ea ≠ f eb :=
    hf ea eb (fun h ↦ hab (congrArg Subtype.val h)) ⟨v, ha_mem.2, hb_mem.2⟩
  rcases fin2_eq_zero_or_one (f ea) with hfa | hfa <;>
    rcases fin2_eq_zero_or_one (f eb) with hfb | hfb
  · exact absurd (hfa.trans hfb.symm) hfne
  · exact ⟨ea, eb, ha_mem.2, hb_mem.2, hfa, hfb, hinc⟩
  · exact ⟨eb, ea, hb_mem.2, ha_mem.2, hfb, hfa, hinc.trans (Set.pair_comm a b)⟩
  · exact absurd (hfa.trans hfb.symm) hfne

/-- An edge `2`-coloring of a `2`-regular hypergraph assigns to every `v ∈ V(H)` a unique
incident hyperedge of each color `c : Fin 2`. -/
theorem IsCollar.existsUnique_mem_color {H : Hypergraph V} (hreg : H.IsRegularOfDegree 2)
    {f : E(H) → Fin 2} (hf : IsEdgeColoring H 2 f) {v : V} (hv : v ∈ V(H)) (c : Fin 2) :
    ∃! e : E(H), v ∈ (e : Set V) ∧ f e = c := by
  obtain ⟨e₀, e₁, hv₀, hv₁, hf₀, hf₁, hinc⟩ := IsCollar.exists_pair_incEdges hreg hf hv
  rcases fin2_eq_zero_or_one c with rfl | rfl
  · refine ⟨e₀, ⟨hv₀, hf₀⟩, fun e ⟨hve, hfe⟩ ↦ ?_⟩
    have hmem : (e : Set V) ∈ H.incEdges v := Hypergraph.mem_incEdges_iff.mpr ⟨e.2, hve⟩
    rw [hinc] at hmem; rcases hmem with he | he
    · exact Subtype.ext he
    · exact absurd (hfe.symm.trans (Subtype.ext he ▸ hf₁)) (by decide)
  · refine ⟨e₁, ⟨hv₁, hf₁⟩, fun e ⟨hve, hfe⟩ ↦ ?_⟩
    have hmem : (e : Set V) ∈ H.incEdges v := Hypergraph.mem_incEdges_iff.mpr ⟨e.2, hve⟩
    rw [hinc] at hmem; rcases hmem with he | he
    · exact absurd (hfe.symm.trans (Subtype.ext he ▸ hf₀)) (by decide)
    · exact Subtype.ext he

private lemma not_pathGraph_all_degree_two {n : ℕ}
    (hdeg : ∀ v : Fin n, (SimpleGraph.pathGraph n).degree v = 2) : n = 0 := by
  by_contra hn
  let v₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  have hv₀_val : v₀.val = 0 := rfl
  have hle : (SimpleGraph.pathGraph n).degree v₀ ≤ 1 := by
    rw [← (SimpleGraph.pathGraph n).card_neighborFinset_eq_degree]
    by_cases h2 : 2 ≤ n
    · refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, hv₀_val] at ha hb
      ext; omega
    · have hn1 : n = 1 := by omega
      subst hn1; exact Finset.card_le_one.mpr fun a _ b _ ↦ Subsingleton.elim a b
  have h2 := hdeg v₀; omega

private lemma fin_add_one_val_eq_ite {m : ℕ} (hm3 : 3 ≤ m) [NeZero m] (x : Fin m) :
    (x + 1).val = if x.val + 1 = m then 0 else x.val + 1 := by
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < m by omega)]
  have hx : x.val < m := x.isLt
  split_ifs with heq
  · rw [heq, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma fin_ne_add_one {m : ℕ} (hm3 : 3 ≤ m) [NeZero m] (x : Fin m) :
    x ≠ x + 1 := fun h ↦ by
  have hv := congrArg Fin.val h; rw [fin_add_one_val_eq_ite hm3] at hv
  have hx : x.val < m := x.isLt; split_ifs at hv <;> omega

private lemma fin_add_one_add_one_ne {m : ℕ} (hm3 : 3 ≤ m) [NeZero m] (x : Fin m) :
    x + 1 + 1 ≠ x := fun h ↦ by
  have hv := congrArg Fin.val h; rw [fin_add_one_val_eq_ite hm3, fin_add_one_val_eq_ite hm3] at hv
  have hx : x.val < m := x.isLt; split_ifs at hv <;> omega

private lemma even_cycleGraph_isCollar {m : ℕ} (hm4 : 4 ≤ m) (hmev : Even m) :
    IsCollar (SimpleGraph.cycleGraph m).toHypergraph := by
  classical
  have hm3 : 3 ≤ m := by omega
  let _ : NeZero m := ⟨by omega⟩
  refine ⟨?_, ?_⟩
  · rw [Hypergraph.isRegularOfDegree_iff]; intro v _; rw [toHypergraph_degree_eq]
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, m = t + 3 := ⟨m - 3, by omega⟩
    exact SimpleGraph.cycleGraph_degree_three_le
  · let colorPair : Set (Fin m) → Fin 2 := fun e ↦
      if ∃ i : Fin m, i.1 % 2 = 0 ∧ e = {i, i + 1} then 0 else 1
    refine ⟨fun e ↦ colorPair e.1, ?_⟩
    rw [isEdgeColoring_iff]; intro e₁ e₂ hne ⟨w, hw₁, hw₂⟩
    have hform : ∀ e : E((SimpleGraph.cycleGraph m).toHypergraph),
        ∃ i : Fin m, (e : Set (Fin m)) = {i, i + 1} := by
      rintro ⟨_, u, v, huv, rfl⟩
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with rfl | rfl
      · exact ⟨u, rfl⟩
      · exact ⟨v, Set.pair_comm (v + 1) v⟩
    have huniq : ∀ i j : Fin m, ({i, i + 1} : Set (Fin m)) = {j, j + 1} → i = j := by
      intro i j hij
      rcases hij ▸ Set.mem_insert i {i + 1} with h0 | h0
      · exact h0
      · have hj1 : i = j + 1 := Set.mem_singleton_iff.mp h0
        rcases hij ▸ Set.mem_insert_of_mem i (Set.mem_singleton (i + 1)) with h1 | h1
        · exact absurd (hj1 ▸ h1) (fin_add_one_add_one_ne hm3 j)
        · exact absurd (hj1.symm.trans (add_right_cancel (Set.mem_singleton_iff.mp h1))).symm
            (fin_ne_add_one hm3 j)
    obtain ⟨i₁, hi₁⟩ := hform e₁; obtain ⟨i₂, hi₂⟩ := hform e₂
    have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (Subtype.ext (hi₁.trans (h ▸ hi₂.symm)))
    have hc_val : ∀ i : Fin m, colorPair {i, i + 1} = if i.1 % 2 = 0 then 0 else 1 := fun i ↦ by
      dsimp [colorPair]
      by_cases hi0 : i.1 % 2 = 0
      · have hex : ∃ j : Fin m, j.1 % 2 = 0 ∧ ({i, i + 1} : Set (Fin m)) = {j, j + 1} :=
          ⟨i, hi0, rfl⟩
        simp [hi0, hex]
      · have hnex : ¬ ∃ j : Fin m, j.1 % 2 = 0 ∧ ({i, i + 1} : Set (Fin m)) = {j, j + 1} :=
          fun ⟨j, hj0, hij⟩ ↦ hi0 (huniq i j hij ▸ hj0)
        simp [hi0, hnex]
    rw [hi₁] at hw₁; rw [hi₂] at hw₂
    obtain ⟨k, hk⟩ := even_iff_two_dvd.mp hmev
    have hmod_add : ∀ i : Fin m, (i + 1).1 % 2 = (i.1 + 1) % 2 := fun i ↦ by
      rw [fin_add_one_val_eq_ite hm3]; split_ifs with h <;> omega
    have hparity_diff : i₁.1 % 2 ≠ i₂.1 % 2 := by
      rcases hw₁ with hw₁' | hw₁' <;> rcases hw₂ with hw₂' | hw₂'
      · exact absurd (hw₁'.symm.trans hw₂') hi_ne
      · rw [hw₁'.symm.trans (Set.mem_singleton_iff.mp hw₂'), hmod_add]; omega
      · rw [hw₂'.symm.trans (Set.mem_singleton_iff.mp hw₁'), hmod_add]; omega
      · exact absurd (add_right_cancel
          ((Set.mem_singleton_iff.mp hw₁').symm.trans (Set.mem_singleton_iff.mp hw₂'))) hi_ne
    change colorPair e₁.1 ≠ colorPair e₂.1
    rw [hi₁, hi₂, hc_val i₁, hc_val i₂]
    by_cases h1 : i₁.1 % 2 = 0 <;> by_cases h2 : i₂.1 % 2 = 0
    · exact absurd (h1.trans h2.symm) hparity_diff
    · simp [h1, h2]
    · simp [h1, h2]
    · omega

private lemma isCollar_iff_of_iso {U W : Type*} {G : SimpleGraph U} {H : SimpleGraph W}
    (φ : G ≃g H) : IsCollar G.toHypergraph ↔ IsCollar H.toHypergraph := by
  let hEdge : E(G.toHypergraph) ≃ E(H.toHypergraph) :=
    { toFun := fun e ↦ ⟨φ '' e.1, by
        rcases e with ⟨_, u, v, huv, rfl⟩
        exact ⟨φ u, φ v, φ.map_rel_iff.mpr huv, Set.image_pair φ u v⟩⟩
      invFun := fun e ↦ ⟨φ.symm '' e.1, by
        rcases e with ⟨_, u, v, huv, rfl⟩
        exact ⟨φ.symm u, φ.symm v, φ.symm.map_rel_iff.mpr huv, Set.image_pair φ.symm u v⟩⟩
      left_inv := fun e ↦ Subtype.ext (by simp [Set.image_image])
      right_inv := fun e ↦ Subtype.ext (by simp [Set.image_image]) }
  have hDeg : ∀ u : U, G.toHypergraph.degree u = H.toHypergraph.degree (φ u) := fun u ↦ by
    rw [Hypergraph.degree_def, Hypergraph.degree_def]
    refine Set.ncard_congr (fun e _ ↦ φ '' e) ?_ ?_ ?_
    · rintro e ⟨⟨a, b, hab, rfl⟩, hue⟩
      exact ⟨⟨φ a, φ b, φ.map_rel_iff.mpr hab, Set.image_pair φ a b⟩, ⟨u, hue, rfl⟩⟩
    · intro e₁ e₂ _ _ heq
      simpa [Set.image_image] using congrArg (Set.image φ.symm) heq
    · rintro f ⟨⟨a, b, hab, rfl⟩, hφu⟩
      exact ⟨φ.symm '' {a, b}, ⟨⟨φ.symm a, φ.symm b, φ.symm.map_rel_iff.mpr hab,
        Set.image_pair φ.symm a b⟩, ⟨φ u, hφu, φ.symm_apply_apply u⟩⟩, by simp⟩
  constructor
  · rintro ⟨hreg, f, hf⟩
    refine ⟨fun w _ ↦ ?_, f ∘ hEdge.symm, fun e₁ e₂ hne ⟨w, hw₁, hw₂⟩ ↦
      hf (hEdge.symm e₁) (hEdge.symm e₂) (fun h ↦ hne (hEdge.symm.injective h))
        ⟨φ.symm w, Set.mem_image_of_mem φ.symm hw₁, Set.mem_image_of_mem φ.symm hw₂⟩⟩
    rw [← φ.apply_symm_apply w, ← hDeg (φ.symm w)]
    exact hreg (φ.symm w) (Set.mem_univ _)
  · rintro ⟨hreg, f, hf⟩
    exact ⟨fun u _ ↦ (hDeg u).trans (hreg (φ u) (Set.mem_univ _)), f ∘ hEdge,
      fun e₁ e₂ hne ⟨u, hu₁, hu₂⟩ ↦ hf (hEdge e₁) (hEdge e₂) (fun h ↦ hne (hEdge.injective h))
        ⟨φ u, Set.mem_image_of_mem φ hu₁, Set.mem_image_of_mem φ hu₂⟩⟩

/-- A connected finite simple graph `G` is a collar as a `2`-uniform hypergraph if and only if `G`
is isomorphic to an even cycle `cycleGraph m` with `4 ≤ m`. -/
theorem isCollar_toHypergraph_iff_even_cycle [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) :
    IsCollar G.toHypergraph ↔
      ∃ m : ℕ, 4 ≤ m ∧ Even m ∧ Nonempty (G ≃g SimpleGraph.cycleGraph m) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  constructor
  · intro hc
    have hdegG : ∀ v : V, G.degree v = 2 := fun v ↦
      (toHypergraph_degree_eq G v).symm.trans
        ((Hypergraph.isRegularOfDegree_iff G.toHypergraph 2).mp hc.1 v (Set.mem_univ v))
    rcases SimpleGraph.Connected.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two hG
        (fun v ↦ (hdegG v).le) with ⟨⟨φ⟩⟩ | ⟨hm3, ⟨φ⟩⟩
    · exfalso
      have hn0 : Fintype.card V = 0 := not_pathGraph_all_degree_two fun v ↦ by
        rw [← φ.symm.degree_eq v, hdegG]
      have hpos : 0 < Fintype.card V := @Fintype.card_pos V _ hG.nonempty
      omega
    · set m := Fintype.card V
      let _ : NeZero m := ⟨by omega⟩
      obtain ⟨-, f, hf⟩ := (isCollar_iff_of_iso φ).mp hc
      have hmev : Even m := by
        by_contra hodd
        obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hodd
        let edgeAt : Fin m → E((SimpleGraph.cycleGraph m).toHypergraph) := fun i ↦
          ⟨{i, i + 1}, SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr
            (TauCeti.cycleGraph_adj_add_one hm3 i)⟩
        have hstep : ∀ i : Fin m, f (edgeAt (i + 1)) ≠ f (edgeAt i) := fun i ↦ by
          refine hf (edgeAt (i + 1)) (edgeAt i) ?_
            ⟨i + 1, Set.mem_insert (i + 1) _, Set.mem_insert_of_mem i (Set.mem_singleton _)⟩
          intro heq
          have hset : ({i, i + 1} : Set (Fin m)) = {i + 1, i + 1 + 1} :=
            congrArg Subtype.val heq.symm
          rcases hset ▸ Set.mem_insert i {i + 1} with h1 | h2
          · exact fin_ne_add_one hm3 i h1
          · exact fin_add_one_add_one_ne hm3 i (Set.mem_singleton_iff.mp h2).symm
        have hflip : ∀ t : ℕ, (ht : t + 1 ≤ m) →
            (f (edgeAt ⟨t, by omega⟩) = f (edgeAt ⟨0, by omega⟩) ↔ Even t) := by
          intro t ht
          induction t with
          | zero => simp
          | succ t ih =>
            have ht' : t + 1 ≤ m := by omega
            have hsucc_eq : (⟨t, by omega⟩ : Fin m) + 1 = ⟨t + 1, by omega⟩ := by
              ext; rw [fin_add_one_val_eq_ite hm3]; dsimp only
              split_ifs with heq <;> [omega; rfl]
            have hne_step := hstep ⟨t, by omega⟩; rw [hsucc_eq] at hne_step
            have hfin2 : ∀ a b c : Fin 2, a ≠ b → ((a = c) ↔ ¬ (b = c)) := fun a b c ↦ by
              fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
            rw [hfin2 _ _ _ hne_step, ih ht', Nat.even_add_one]
        have hwrap : (⟨m - 1, by omega⟩ : Fin m) + 1 = ⟨0, by omega⟩ := by
          ext; rw [fin_add_one_val_eq_ite hm3]; dsimp only
          split_ifs with heq <;> [rfl; omega]
        have hne_wrap := hstep ⟨m - 1, by omega⟩; rw [hwrap] at hne_wrap
        exact hne_wrap ((hflip (m - 1) (by omega)).mpr ⟨k, by omega⟩).symm
      obtain ⟨k, hk⟩ := hmev
      exact ⟨m, by omega, ⟨k, hk⟩, ⟨φ⟩⟩
  · rintro ⟨m, hm4, hmev, ⟨φ⟩⟩
    exact (isCollar_iff_of_iso φ).mpr (even_cycleGraph_isCollar hm4 hmev)

/-- If a hypergraph `H` is a collar, then the underlying simple graph of `lineMultigraph H` is
bipartite (`(lineMultigraph H).toSimpleGraph.IsBipartite`). -/
theorem isBipartite_lineMultigraph_of_isCollar {H : Hypergraph V} (hc : IsCollar H) :
    (lineMultigraph H).toSimpleGraph.IsBipartite := by
  obtain ⟨-, f, hf⟩ := hc
  refine ⟨SimpleGraph.Coloring.mk (fun e ↦ f ⟨e.1, e.2⟩) fun {e₁ e₂} hadj ↦ ?_⟩
  rw [Graph.toSimpleGraph_adj_iff, lineMultigraph_adj_iff] at hadj
  exact hf ⟨e₁.1, e₁.2⟩ ⟨e₂.1, e₂.2⟩ (fun h ↦ hadj.2.2.1 (congrArg Subtype.val h)) hadj.2.2.2

/-- If `H` is a `k`-uniform collar with finite vertex set `V(H)`, then the underlying simple graph
of `lineMultigraph H` is bipartite and `lineMultigraph H` is `k`-regular. -/
theorem isRegular_isBipartite_of_isUniform_isCollar {H : Hypergraph V} {k : ℕ}
    (hV : V(H).Finite) (hu : H.IsUniform k) (hc : IsCollar H) :
    (lineMultigraph H).toSimpleGraph.IsBipartite ∧ (lineMultigraph H).IsRegularOfDegree k := by
  refine ⟨isBipartite_lineMultigraph_of_isCollar hc, ?_⟩
  simpa using isRegularOfDegree_lineMultigraph_of_isUniform_isRegular hV hu hc.1

end Collars

end Papers.arxiv_2601_09174
