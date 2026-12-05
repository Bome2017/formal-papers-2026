module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Paul Zerafa, "A tris of perfect
   matchings in bridgeless claw-free cubic graphs", arXiv:2609.28118,
   https://arxiv.org/abs/2609.28118. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Degree
public import PaperLib.Combinatorics.SimpleGraph.OddIndependence
public import Mathlib.Combinatorics.Graph.Connected.EdgeCut
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.Graph.Matching.Basic

import Mathlib.Data.Sym.Sym2
import TauCeti.Combinatorics.Graph.Connectivity.Bridge.OfSimpleGraph
import TauCeti.Combinatorics.Graph.Incidence.Basic

/-!
# Core Definitions and Transfers for FR-Triples in Claw-Free Cubic Graphs

This module defines the fundamental predicates and transfer lemmas used in Jean Paul Zerafa's
paper *A tris of perfect matchings in bridgeless claw-free cubic graphs* (`arXiv:2609.28118`) on
top of Mathlib's canonical multigraph carrier `Graph α β`, `SimpleGraph V`, TauCeti's
`Graph.IsPerfectMatching` and `Graph.Iso`, and PaperLib's `Graph.degree` and
`SimpleGraph.IsClawFree`.

## Main declarations

* `Papers.arxiv_2609_28118.IsCubic`, `IsBridgeless`, `IsClawFree`, `IsJoin`:
  cubic (`3`-regular), bridgeless, claw-free, and join predicates on `Graph α β`.
* `Papers.arxiv_2609_28118.IsFRTriple`, `HasFRTriple`, `IsSimpleFRTriple`, `HasSimpleFRTriple`:
  Fan--Raspaud triples of three perfect matchings with empty common intersection, on both
  `Graph α β` and `SimpleGraph V`, together with isomorphism invariance, componentwise reduction,
  and the `SimpleGraph`--`Graph.ofSimpleGraph` bridge.
* `Papers.arxiv_2609_28118.TriangleVertex`, `TriangleEdge`, `triangleExpansion`: the triangle
  expansion `G^\triangle` obtained by expanding each vertex of a loopless graph into a clique on
  its incident half-edges (a triangle when `G` is cubic).

## Source correspondence

Corresponds to the definitions in Section 1 (`Manuscript.tex:44-80`) and the triangle-expansion
construction in Section 2 (`Manuscript.tex:88-183`, Figure `fig:expansion`) of `arXiv:2609.28118`.

## Formalization Notes

None.
-/

public section

open Set Function
open scoped Graph Sym2

universe u v u' v'

namespace Papers.arxiv_2609_28118

/-! ### Core Predicates on Multigraphs and Simple Graphs -/

section Predicates

variable {α : Type u} {β : Type v}

/-- A multigraph is cubic if every vertex in `V(G)` has degree `3`. -/
def IsCubic (G : Graph α β) : Prop :=
  ∀ v ∈ V(G), G.degree v = 3

/-- Unfolding lemma for `IsCubic`. -/
theorem isCubic_def (G : Graph α β) : IsCubic G ↔ ∀ v ∈ V(G), G.degree v = 3 := by rfl

/-- A multigraph is bridgeless if no edge is a bridge. -/
def IsBridgeless (G : Graph α β) : Prop :=
  ∀ e, ¬ G.IsBridge e

/-- Unfolding lemma for `IsBridgeless`. -/
theorem isBridgeless_def (G : Graph α β) : IsBridgeless G ↔ ∀ e, ¬ G.IsBridge e := by rfl

/-- A multigraph is claw-free if its underlying simple graph `G.toSimpleGraph` is claw-free
(contains no induced `K_{1,3}`). -/
def IsClawFree (G : Graph α β) : Prop :=
  G.toSimpleGraph.IsClawFree

/-- Unfolding lemma for `IsClawFree`. -/
theorem isClawFree_def (G : Graph α β) : IsClawFree G ↔ G.toSimpleGraph.IsClawFree := by rfl

/-- Elementary neighborhood characterization of claw-freeness for loopless multigraphs:
whenever a vertex `v` is adjacent to three pairwise distinct vertices `a, b, c`, at least two
of `a, b, c` are adjacent. -/
theorem isClawFree_iff_forall_adj (G : Graph α β) [G.Loopless] :
    IsClawFree G ↔
      ∀ v a b c, G.Adj v a → G.Adj v b → G.Adj v c →
        a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c := by
  classical
  rw [isClawFree_def, SimpleGraph.isClawFree_iff]
  constructor
  · intro hcf v a b c hva hvb hvc hab hac hbc
    by_contra hnone
    push Not at hnone
    rcases hnone with ⟨hnab, hnac, hnbc⟩
    let v' : V(G) := ⟨v, hva.left_mem⟩
    let a' : V(G) := ⟨a, hva.right_mem⟩
    let b' : V(G) := ⟨b, hvb.right_mem⟩
    let c' : V(G) := ⟨c, hvc.right_mem⟩
    have hab' : a' ≠ b' := fun h ↦ hab (congrArg Subtype.val h)
    have hac' : a' ≠ c' := fun h ↦ hac (congrArg Subtype.val h)
    have hbc' : b' ≠ c' := fun h ↦ hbc (congrArg Subtype.val h)
    let t : Finset V(G) := {a', b', c'}
    have ht_sub : (t : Set V(G)) ⊆ G.toSimpleGraph.neighborSet v' := by
      intro x hx
      simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rw [SimpleGraph.mem_neighborSet, Graph.toSimpleGraph_adj_iff]
      rcases hx with rfl | rfl | rfl <;> assumption
    have ht_card : t.card = 3 := by
      simp [t, hab', hac', hbc']
    have ht_indep : G.toSimpleGraph.IsIndepSet (t : Set V(G)) := by
      intro x hx y hy hxy hadj
      rw [Graph.toSimpleGraph_adj_iff] at hadj
      simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact hxy rfl
      · exact hnab hadj
      · exact hnac hadj
      · exact hnab hadj.symm
      · exact hxy rfl
      · exact hnbc hadj
      · exact hnac hadj.symm
      · exact hnbc hadj.symm
      · exact hxy rfl
    exact hcf v' t ht_sub ⟨ht_indep, ht_card⟩
  · intro h v t ht_sub ⟨ht_indep, ht_card⟩
    rw [Finset.card_eq_three] at ht_card
    rcases ht_card with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have ha : G.Adj v.1 a.1 := by
      have := ht_sub (by simp : a ∈ ({a, b, c} : Finset V(G)))
      rwa [SimpleGraph.mem_neighborSet, Graph.toSimpleGraph_adj_iff] at this
    have hb : G.Adj v.1 b.1 := by
      have := ht_sub (by simp : b ∈ ({a, b, c} : Finset V(G)))
      rwa [SimpleGraph.mem_neighborSet, Graph.toSimpleGraph_adj_iff] at this
    have hc : G.Adj v.1 c.1 := by
      have := ht_sub (by simp : c ∈ ({a, b, c} : Finset V(G)))
      rwa [SimpleGraph.mem_neighborSet, Graph.toSimpleGraph_adj_iff] at this
    have habv : a.1 ≠ b.1 := fun heq ↦ hab (Subtype.ext heq)
    have hacv : a.1 ≠ c.1 := fun heq ↦ hac (Subtype.ext heq)
    have hbcv : b.1 ≠ c.1 := fun heq ↦ hbc (Subtype.ext heq)
    rcases h v.1 a.1 b.1 c.1 ha hb hc habv hacv hbcv with h1 | h2 | h3
    · exact ht_indep (by simp) (by simp) hab ((Graph.toSimpleGraph_adj_iff a b).mpr h1)
    · exact ht_indep (by simp) (by simp) hac ((Graph.toSimpleGraph_adj_iff a c).mpr h2)
    · exact ht_indep (by simp) (by simp) hbc ((Graph.toSimpleGraph_adj_iff b c).mpr h3)

/-- A join of a cubic multigraph `G` is an edge subset `J ⊆ E(G)` such that every vertex
`v ∈ V(G)` is incident with either `1` or `3` edges of `J`. -/
def IsJoin (G : Graph α β) (J : Set E(G)) : Prop :=
  ∀ v : V(G), (G.incidenceSet v.1 ∩ Subtype.val '' J).ncard = 1 ∨
    (G.incidenceSet v.1 ∩ Subtype.val '' J).ncard = 3

/-- Unfolding lemma for `IsJoin`. -/
theorem isJoin_def (G : Graph α β) (J : Set E(G)) :
    IsJoin G J ↔ ∀ v : V(G), (G.incidenceSet v.1 ∩ Subtype.val '' J).ncard = 1 ∨
      (G.incidenceSet v.1 ∩ Subtype.val '' J).ncard = 3 := by rfl

/-- A Fan--Raspaud triple (FR-triple) of a multigraph `G` consists of three perfect matchings
`M₁, M₂, M₃` with empty common intersection `M₁ ∩ M₂ ∩ M₃ = ∅`. -/
def IsFRTriple (G : Graph α β) (M₁ M₂ M₃ : Set E(G)) : Prop :=
  G.IsPerfectMatching M₁ ∧ G.IsPerfectMatching M₂ ∧ G.IsPerfectMatching M₃ ∧
    M₁ ∩ M₂ ∩ M₃ = ∅

/-- Unfolding lemma for `IsFRTriple`. -/
theorem isFRTriple_def (G : Graph α β) (M₁ M₂ M₃ : Set E(G)) :
    IsFRTriple G M₁ M₂ M₃ ↔
      G.IsPerfectMatching M₁ ∧ G.IsPerfectMatching M₂ ∧ G.IsPerfectMatching M₃ ∧
        M₁ ∩ M₂ ∩ M₃ = ∅ := by rfl

/-- A multigraph `G` admits an FR-triple if there exist three perfect matchings of `G` with empty
common intersection. -/
def HasFRTriple (G : Graph α β) : Prop :=
  ∃ M₁ M₂ M₃ : Set E(G), IsFRTriple G M₁ M₂ M₃

/-- Unfolding lemma for `HasFRTriple`. -/
theorem hasFRTriple_def (G : Graph α β) :
    HasFRTriple G ↔ ∃ M₁ M₂ M₃ : Set E(G), IsFRTriple G M₁ M₂ M₃ := by rfl

/-- A Fan--Raspaud triple of a `SimpleGraph V` consists of three `Subgraph` perfect matchings
whose edge sets have empty common intersection. -/
def IsSimpleFRTriple {V : Type u} (G : SimpleGraph V) (M₁ M₂ M₃ : G.Subgraph) : Prop :=
  M₁.IsPerfectMatching ∧ M₂.IsPerfectMatching ∧ M₃.IsPerfectMatching ∧
    M₁.edgeSet ∩ M₂.edgeSet ∩ M₃.edgeSet = ∅

/-- Unfolding lemma for `IsSimpleFRTriple`. -/
theorem isSimpleFRTriple_def {V : Type u} (G : SimpleGraph V) (M₁ M₂ M₃ : G.Subgraph) :
    IsSimpleFRTriple G M₁ M₂ M₃ ↔
      M₁.IsPerfectMatching ∧ M₂.IsPerfectMatching ∧ M₃.IsPerfectMatching ∧
        M₁.edgeSet ∩ M₂.edgeSet ∩ M₃.edgeSet = ∅ := by rfl

/-- A `SimpleGraph V` admits an FR-triple if it admits three `Subgraph` perfect matchings with
empty common edge intersection. -/
def HasSimpleFRTriple {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ M₁ M₂ M₃ : G.Subgraph, IsSimpleFRTriple G M₁ M₂ M₃

/-- Unfolding lemma for `HasSimpleFRTriple`. -/
theorem hasSimpleFRTriple_def {V : Type u} (G : SimpleGraph V) :
    HasSimpleFRTriple G ↔ ∃ M₁ M₂ M₃ : G.Subgraph, IsSimpleFRTriple G M₁ M₂ M₃ := by rfl

end Predicates

/-! ### Isomorphism Invariance, Component Reduction, and `SimpleGraph` Bridge -/

section Transfers

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}

/-- Transporting a perfect matching along a multigraph isomorphism `Φ : G.Iso H`. -/
theorem isPerfectMatching_image_of_iso {G : Graph α β} {H : Graph α' β'}
    (Φ : G.Iso H) {M : Set E(G)} (hM : G.IsPerfectMatching M) :
    H.IsPerfectMatching (Φ.edgeEquiv '' M) := by
  rw [Graph.isPerfectMatching_def, Graph.isMatching_def] at hM ⊢
  rcases hM with ⟨⟨hloop, hdisj⟩, hcov⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨e, he, rfl⟩ x hxl
    have hxH : x ∈ V(H) := hxl.vertex_mem
    let y : V(G) := Φ.vertexEquiv.symm ⟨x, hxH⟩
    have hy : Φ.vertexEquiv y = ⟨x, hxH⟩ := Φ.vertexEquiv.apply_symm_apply ⟨x, hxH⟩
    have hyl : G.IsLoopAt e.1 y.1 :=
      (Φ.map_isLoopAt_iff_degree e y).mp (by simpa [hy] using hxl)
    exact hloop e he y.1 hyl
  · rintro _ ⟨e, he, rfl⟩ _ ⟨f, hf, rfl⟩ hne x ⟨hxe, hxf⟩
    have hxH : x ∈ V(H) := hxe.vertex_mem
    let y : V(G) := Φ.vertexEquiv.symm ⟨x, hxH⟩
    have hy : Φ.vertexEquiv y = ⟨x, hxH⟩ := Φ.vertexEquiv.apply_symm_apply ⟨x, hxH⟩
    have hye : G.Inc e.1 y.1 := (Φ.map_inc_iff e y).mp (by simpa [hy] using hxe)
    have hyf : G.Inc f.1 y.1 := (Φ.map_inc_iff f y).mp (by simpa [hy] using hxf)
    exact hdisj e he f hf (fun h ↦ hne (congrArg Φ.edgeEquiv h)) y.1 ⟨hye, hyf⟩
  · intro x
    obtain ⟨e, heM, heinc⟩ := hcov (Φ.vertexEquiv.symm x)
    refine ⟨Φ.edgeEquiv e, ⟨e, heM, rfl⟩, ?_⟩
    have h := (Φ.map_inc_iff e (Φ.vertexEquiv.symm x)).mpr heinc
    simpa [Φ.vertexEquiv.apply_symm_apply] using h

/-- Multigraph isomorphisms preserve existence of an FR-triple. -/
theorem HasFRTriple.of_iso {G : Graph α β} {H : Graph α' β'}
    (Φ : G.Iso H) (hG : HasFRTriple G) : HasFRTriple H := by
  rcases hG with ⟨M₁, M₂, M₃, h1, h2, h3, hinter⟩
  refine ⟨Φ.edgeEquiv '' M₁, Φ.edgeEquiv '' M₂, Φ.edgeEquiv '' M₃,
    isPerfectMatching_image_of_iso Φ h1, isPerfectMatching_image_of_iso Φ h2,
    isPerfectMatching_image_of_iso Φ h3, ?_⟩
  ext e
  simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨⟨e₁, he₁, h1e⟩, ⟨e₂, he₂, h2e⟩⟩, ⟨e₃, he₃, h3e⟩⟩
  have h12 : e₁ = e₂ := Φ.edgeEquiv.injective (h1e.trans h2e.symm)
  have h13 : e₁ = e₃ := Φ.edgeEquiv.injective (h1e.trans h3e.symm)
  subst h12; subst h13
  have : e₁ ∈ M₁ ∩ M₂ ∩ M₃ := ⟨⟨he₁, he₂⟩, he₃⟩
  rw [hinter] at this
  exact this

/-- Every closed subgraph of a cubic multigraph is cubic. -/
theorem IsCubic.of_isClosedSubgraph {G H : Graph α β} (hG : IsCubic G) (hHG : H ≤c G) :
    IsCubic H := by
  intro v hv
  have hinc : H.incidenceSet v = G.incidenceSet v := by
    ext e; simp [Graph.mem_incidenceSet, hHG.inc_congr hv]
  have hloop : H.loopSet v = G.loopSet v := by
    ext e
    simp only [Graph.mem_loopSet, ← Graph.isLink_self_iff]
    exact hHG.isLink_congr hv
  rw [Graph.degree_def, Graph.eDegree_def, hinc, hloop, ← Graph.eDegree_def, ← Graph.degree_def]
  exact hG v (hHG.le.vertexSet_mono hv)

/-- Every closed subgraph of a bridgeless multigraph is bridgeless. -/
theorem IsBridgeless.of_isClosedSubgraph {G H : Graph α β} (hG : IsBridgeless G) (hHG : H ≤c G) :
    IsBridgeless H :=
  fun e hb ↦ hG e (hb.of_isClosedSubgraph hHG)

/-- Every closed subgraph of a loopless claw-free multigraph is claw-free. -/
theorem IsClawFree.of_isClosedSubgraph {G H : Graph α β} [G.Loopless]
    (hG : IsClawFree G) (hHG : H ≤c G) : IsClawFree H := by
  have : H.Loopless := Graph.Loopless.anti hHG.le
  rw [isClawFree_iff_forall_adj] at hG ⊢
  intro v a b c hva hvb hvc hab hac hbc
  have ha : a ∈ V(H) := hva.right_mem
  have hb : b ∈ V(H) := hvb.right_mem
  rcases hG v a b c (hva.mono hHG.le) (hvb.mono hHG.le) (hvc.mono hHG.le) hab hac hbc with
    h1 | h2 | h3
  · exact .inl ((hHG.adj_congr ha).mpr h1)
  · exact .inr (.inl ((hHG.adj_congr ha).mpr h2))
  · exact .inr (.inr ((hHG.adj_congr hb).mpr h3))

/-- Componentwise reduction: if every connected component subgraph of `G` admits an FR-triple,
then `G` itself admits an FR-triple. -/
theorem HasFRTriple.of_components {G : Graph α β}
    (hcomp : ∀ C : G.ConnectedComponent, HasFRTriple C.1) : HasFRTriple G := by
  classical
  choose M₁ M₂ M₃ hFR using hcomp
  let lift : (∀ C : G.ConnectedComponent, Set E(C.1)) → Set E(G) := fun M ↦
    ⋃ C : G.ConnectedComponent, Set.inclusion C.property.le.edgeSet_mono '' M C
  have hlift_pm : ∀ (M : ∀ C : G.ConnectedComponent, Set E(C.1)),
      (∀ C : G.ConnectedComponent, C.1.IsPerfectMatching (M C)) →
        G.IsPerfectMatching (lift M) := by
    intro M hM
    rw [Graph.isPerfectMatching_def, Graph.isMatching_def]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro e he x hxl
      simp only [lift, Set.mem_iUnion, Set.mem_image] at he
      rcases he with ⟨C, e', he', rfl⟩
      have hxC : x ∈ V(C.1) := by
        have hinc : G.Inc e'.1 x := hxl.inc
        obtain ⟨u, v, huv⟩ := C.1.exists_isLink_of_mem_edgeSet e'.2
        rcases hinc.eq_or_eq_of_isLink (huv.mono C.property.le) with rfl | rfl
        exacts [huv.left_mem, huv.right_mem]
      have hxlC : C.1.IsLoopAt e'.1 x := by
        rw [← Graph.isLink_self_iff] at hxl ⊢
        exact (C.property.isClosedSubgraph.isLink_congr hxC).mpr hxl
      exact (Graph.isPerfectMatching_def.mp (hM C)).1.not_isLoopAt he' x hxlC
    · intro e he f hf hne x ⟨hxe, hxf⟩
      simp only [lift, Set.mem_iUnion, Set.mem_image] at he hf
      rcases he with ⟨C₁, e₁, he₁, rfl⟩
      rcases hf with ⟨C₂, e₂, he₂, rfl⟩
      have hx₁ : x ∈ V(C₁.1) := by
        obtain ⟨u, v, huv⟩ := C₁.1.exists_isLink_of_mem_edgeSet e₁.2
        rcases hxe.eq_or_eq_of_isLink (huv.mono C₁.property.le) with rfl | rfl
        exacts [huv.left_mem, huv.right_mem]
      have hx₂ : x ∈ V(C₂.1) := by
        obtain ⟨u, v, huv⟩ := C₂.1.exists_isLink_of_mem_edgeSet e₂.2
        rcases hxf.eq_or_eq_of_isLink (huv.mono C₂.property.le) with rfl | rfl
        exacts [huv.left_mem, huv.right_mem]
      have hC : C₁ = C₂ := Graph.ConnectedComponent.eq_of_mem_of_mem hx₁ hx₂
      subst hC
      have hxe' : C₁.1.Inc e₁.1 x := (C₁.property.isClosedSubgraph.inc_congr hx₁).mpr hxe
      have hxf' : C₁.1.Inc e₂.1 x := (C₁.property.isClosedSubgraph.inc_congr hx₁).mpr hxf
      have heq : e₁ = e₂ := (Graph.isPerfectMatching_def.mp (hM C₁)).1.eq_of_inc he₁ he₂ hxe' hxf'
      exact hne (congrArg (Set.inclusion C₁.property.le.edgeSet_mono) heq)
    · intro x
      let C := G.connectedComponentOf x.1 x.2
      have hxC : x.1 ∈ V(C.1) := Graph.mem_vertexSet_connectedComponentOf_self x.2
      obtain ⟨e, heM, heinc⟩ := (Graph.isPerfectMatching_def.mp (hM C)).2 ⟨x.1, hxC⟩
      refine ⟨Set.inclusion C.property.le.edgeSet_mono e, ?_, heinc.mono C.property.le⟩
      exact Set.mem_iUnion.mpr ⟨C, e, heM, rfl⟩
  refine ⟨lift M₁, lift M₂, lift M₃,
    hlift_pm M₁ (fun C ↦ (hFR C).1),
    hlift_pm M₂ (fun C ↦ (hFR C).2.1),
    hlift_pm M₃ (fun C ↦ (hFR C).2.2.1), ?_⟩
  ext e
  simp only [lift, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_image, Set.mem_empty_iff_false,
    iff_false]
  rintro ⟨⟨⟨C₁, e₁, he₁, h1⟩, ⟨C₂, e₂, he₂, h2⟩⟩, ⟨C₃, e₃, he₃, h3⟩⟩
  have h12val : e₁.1 = e₂.1 := congrArg Subtype.val (h1.trans h2.symm)
  have h13val : e₁.1 = e₃.1 := congrArg Subtype.val (h1.trans h3.symm)
  obtain ⟨u, v, huv⟩ := C₁.1.exists_isLink_of_mem_edgeSet e₁.2
  have huC₁ : u ∈ V(C₁.1) := huv.left_mem
  have huC₂ : u ∈ V(C₂.1) := by
    obtain ⟨u', v', huv'⟩ := C₂.1.exists_isLink_of_mem_edgeSet e₂.2
    have hlink₂ : G.IsLink e₁.1 u' v' := h12val ▸ (huv'.mono C₂.property.le)
    rcases (huv.mono C₁.property.le).left_eq_or_eq hlink₂ with rfl | rfl
    exacts [huv'.left_mem, huv'.right_mem]
  have huC₃ : u ∈ V(C₃.1) := by
    obtain ⟨u', v', huv'⟩ := C₃.1.exists_isLink_of_mem_edgeSet e₃.2
    have hlink₃ : G.IsLink e₁.1 u' v' := h13val ▸ (huv'.mono C₃.property.le)
    rcases (huv.mono C₁.property.le).left_eq_or_eq hlink₃ with rfl | rfl
    exacts [huv'.left_mem, huv'.right_mem]
  have hC12 : C₁ = C₂ := Graph.ConnectedComponent.eq_of_mem_of_mem huC₁ huC₂
  have hC13 : C₁ = C₃ := Graph.ConnectedComponent.eq_of_mem_of_mem huC₁ huC₃
  subst hC12; subst hC13
  have he12 : e₁ = e₂ := Subtype.ext h12val
  have he13 : e₁ = e₃ := Subtype.ext h13val
  subst he12; subst he13
  have hmem : e₁ ∈ M₁ C₁ ∩ M₂ C₁ ∩ M₃ C₁ := ⟨⟨he₁, he₂⟩, he₃⟩
  rw [(hFR C₁).2.2.2] at hmem
  exact hmem

/-- Converting a `Graph.IsPerfectMatching` on `Graph.ofSimpleGraph G` into a
`SimpleGraph.Subgraph.IsPerfectMatching` on `G`. -/
theorem exists_simpleGraph_isPerfectMatching_of_ofSimpleGraph {V : Type u} {G : SimpleGraph V}
    {M : Set E(Graph.ofSimpleGraph G)} (hM : (Graph.ofSimpleGraph G).IsPerfectMatching M) :
    ∃ M' : G.Subgraph, M'.IsPerfectMatching ∧ M'.edgeSet = Subtype.val '' M := by
  let M' : G.Subgraph :=
    { verts := Set.univ
      Adj := fun u v ↦ ∃ he : s(u, v) ∈ E(Graph.ofSimpleGraph G), ⟨s(u, v), he⟩ ∈ M
      adj_sub := fun {u v} ⟨he, _⟩ ↦ by simpa [Graph.edgeSet_ofSimpleGraph] using he
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨fun _ _ ⟨he, hmem⟩ ↦
        ⟨by simpa [Sym2.eq_swap] using he, by simpa [Sym2.eq_swap] using hmem⟩⟩ }
  have hM'_edge : M'.edgeSet = Subtype.val '' M := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.Subgraph.mem_edgeSet, Set.mem_image, Subtype.exists, M']
      constructor
      · rintro ⟨he, hmem⟩
        exact ⟨s(u, v), he, hmem, rfl⟩
      · rintro ⟨e', he', hmem, rfl⟩
        exact ⟨he', hmem⟩
  have hM'_pm : M'.IsPerfectMatching := by
    rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
    intro v
    obtain ⟨e, ⟨heM, heinc⟩, huniq⟩ := hM.existsUnique_inc ⟨v, Set.mem_univ v⟩
    have hv_mem : v ∈ e.1 := ((Graph.inc_ofSimpleGraph (H := G)).mp heinc).2
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hv_mem
    have hvw_adj : M'.Adj v w := by
      refine ⟨?_, ?_⟩
      · rw [← hw]; exact e.2
      · convert heM using 1; exact Subtype.ext hw.symm
    refine ⟨w, hvw_adj, fun u hu ↦ ?_⟩
    rcases hu with ⟨heu, hmemu⟩
    have heu_edge : s(v, u) ∈ G.edgeSet := by
      simpa [Graph.edgeSet_ofSimpleGraph] using heu
    have heu_inc : (Graph.ofSimpleGraph G).Inc s(v, u) v :=
      (Graph.inc_ofSimpleGraph (H := G)).mpr ⟨heu_edge, Sym2.mem_mk_left v u⟩
    have heq : (⟨s(v, u), heu⟩ : E(Graph.ofSimpleGraph G)) = e :=
      huniq ⟨s(v, u), heu⟩ ⟨hmemu, heu_inc⟩
    have hsym : s(v, u) = s(v, w) := (congrArg Subtype.val heq).trans hw
    rcases Sym2.eq_iff.mp hsym with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd (G.mem_edgeSet.mp heu_edge) (G.loopless.irrefl _)
  exact ⟨M', hM'_pm, hM'_edge⟩

/-- Bridge from `HasFRTriple (Graph.ofSimpleGraph G)` to `HasSimpleFRTriple G`. -/
theorem hasSimpleFRTriple_of_ofSimpleGraph {V : Type u} {G : SimpleGraph V}
    (h : HasFRTriple (Graph.ofSimpleGraph G)) : HasSimpleFRTriple G := by
  rcases h with ⟨M₁, M₂, M₃, h1, h2, h3, hinter⟩
  obtain ⟨S₁, hS₁, hE₁⟩ := exists_simpleGraph_isPerfectMatching_of_ofSimpleGraph h1
  obtain ⟨S₂, hS₂, hE₂⟩ := exists_simpleGraph_isPerfectMatching_of_ofSimpleGraph h2
  obtain ⟨S₃, hS₃, hE₃⟩ := exists_simpleGraph_isPerfectMatching_of_ofSimpleGraph h3
  refine ⟨S₁, S₂, S₃, hS₁, hS₂, hS₃, ?_⟩
  rw [hE₁, hE₂, hE₃]
  ext e
  simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨⟨e₁, he₁, rfl⟩, ⟨e₂, he₂, h2e⟩⟩, ⟨e₃, he₃, h3e⟩⟩
  have h12 : e₁ = e₂ := Subtype.ext h2e.symm
  have h13 : e₁ = e₃ := Subtype.ext h3e.symm
  subst h12; subst h13
  have : e₁ ∈ M₁ ∩ M₂ ∩ M₃ := ⟨⟨he₁, he₂⟩, he₃⟩
  rw [hinter] at this
  exact this

/-- A `3`-regular `SimpleGraph V` maps to a cubic `Graph.ofSimpleGraph G`. -/
theorem isCubic_ofSimpleGraph {V : Type u} {G : SimpleGraph V} [G.LocallyFinite]
    (hreg : G.IsRegularOfDegree 3) : IsCubic (Graph.ofSimpleGraph G) := by
  intro v _
  rw [Graph.degree_ofSimpleGraph]
  exact hreg v

/-- A bridgeless `SimpleGraph V` maps to a bridgeless `Graph.ofSimpleGraph G`. -/
theorem isBridgeless_ofSimpleGraph {V : Type u} {G : SimpleGraph V}
    (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) : IsBridgeless (Graph.ofSimpleGraph G) := by
  intro e he
  rw [Graph.isBridge_ofSimpleGraph_iff] at he
  exact hbr e he.1 he.2

/-- A claw-free `SimpleGraph V` maps to a claw-free `Graph.ofSimpleGraph G`. -/
theorem isClawFree_ofSimpleGraph {V : Type u} {G : SimpleGraph V}
    (hcf : G.IsClawFree) : IsClawFree (Graph.ofSimpleGraph G) := by
  rw [isClawFree_def]
  exact (Graph.toSimpleGraphOfSimpleGraphIso G).isClawFree_iff.mpr hcf

end Transfers

/-! ### Triangle Expansion `G^\triangle` -/

section TriangleExpansion

variable {α : Type u} {β : Type v}

/-- A vertex of the triangle expansion `G^\triangle` is an incident vertex--edge flag `(v, e)`
of `G`. -/
abbrev TriangleVertex (G : Graph α β) : Type (max u v) :=
  { p : V(G) × E(G) // G.Inc p.2.1 p.1.1 }

/-- The edge ambient type of `G^\triangle`: original edges `Sum.inl e` and intra-triangle edges
`Sum.inr (v, s(e₁, e₂))`. -/
abbrev TriangleEdge (G : Graph α β) : Type (max u v) :=
  E(G) ⊕ (V(G) × Sym2 E(G))

private def triangleIsLink (G : Graph α β) :
    TriangleEdge G → TriangleVertex G → TriangleVertex G → Prop
  | Sum.inl e, x, y =>
      x.1.2 = e ∧ y.1.2 = e ∧ G.IsLink e.1 x.1.1.1 y.1.1.1
  | Sum.inr (v, s), x, y =>
      x.1.1 = v ∧ y.1.1 = v ∧ x.1.2 ≠ y.1.2 ∧ s = s(x.1.2, y.1.2)

/-- The triangle expansion `G^\triangle` of a loopless graph `G`: each vertex `v ∈ V(G)` is
expanded into a clique `T_v` on its incident half-edges (a triangle when `G` is cubic), and each
edge `e` of `G` links the two flags `(u, e)` and `(v, e)` corresponding to its endpoints. -/
def triangleExpansion (G : Graph α β) : Graph (TriangleVertex G) (TriangleEdge G) where
  vertexSet := Set.univ
  IsLink := triangleIsLink G
  isLink_symm := by
    intro e _
    refine ⟨fun x y h ↦ ?_⟩
    cases e with
    | inl e₀ => exact ⟨h.2.1, h.1, h.2.2.symm⟩
    | inr p =>
      rcases p with ⟨v, s⟩
      exact ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.trans Sym2.eq_swap⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro e x y z w h1 h2
    cases e with
    | inl e₀ =>
      rcases h1 with ⟨hx, _, hxy⟩
      rcases h2 with ⟨hz, hw, hzw⟩
      rcases hxy.left_eq_or_eq hzw with hxz | hxw
      · left; exact Subtype.ext (Prod.ext (Subtype.ext hxz) (hx.trans hz.symm))
      · right; exact Subtype.ext (Prod.ext (Subtype.ext hxw) (hx.trans hw.symm))
    | inr p =>
      rcases p with ⟨v, s⟩
      rcases h1 with ⟨hxv, _, _, hs1⟩
      rcases h2 with ⟨hzv, hwv, _, hs2⟩
      have hsym : s(x.1.2, y.1.2) = s(z.1.2, w.1.2) := hs1.symm.trans hs2
      rcases Sym2.eq_iff.mp hsym with ⟨hxz, _⟩ | ⟨hxw, _⟩
      · left; exact Subtype.ext (Prod.ext (hxv.trans hzv.symm) hxz)
      · right; exact Subtype.ext (Prod.ext (hxv.trans hwv.symm) hxw)
  left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _

@[simp]
theorem vertexSet_triangleExpansion (G : Graph α β) :
    V(triangleExpansion G) = Set.univ := by rfl

@[simp]
theorem triangleExpansion_isLink_inl (G : Graph α β) (e : E(G))
    (x y : TriangleVertex G) :
    (triangleExpansion G).IsLink (Sum.inl e) x y ↔
      x.1.2 = e ∧ y.1.2 = e ∧ G.IsLink e.1 x.1.1.1 y.1.1.1 := by rfl

@[simp]
theorem triangleExpansion_isLink_inr (G : Graph α β) (v : V(G)) (s : Sym2 E(G))
    (x y : TriangleVertex G) :
    (triangleExpansion G).IsLink (Sum.inr (v, s)) x y ↔
      x.1.1 = v ∧ y.1.1 = v ∧ x.1.2 ≠ y.1.2 ∧ s = s(x.1.2, y.1.2) := by rfl

/-- Every original edge `Sum.inl e` belongs to `E(triangleExpansion G)`. -/
@[simp]
theorem inl_mem_edgeSet_triangleExpansion (G : Graph α β) (e : E(G)) :
    Sum.inl e ∈ E(triangleExpansion G) := by
  obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet e.2
  refine ⟨⟨(⟨u, huv.left_mem⟩, e), huv.inc_left⟩,
    ⟨(⟨v, huv.right_mem⟩, e), huv.inc_right⟩, ?_⟩
  exact ⟨rfl, rfl, huv⟩

/-- An intra-triangle edge `Sum.inr (v, s)` belongs to `E(triangleExpansion G)` iff `s = s(e₁, e₂)`
for two distinct edges `e₁, e₂` incident with `v`. -/
@[simp]
theorem inr_mem_edgeSet_triangleExpansion_iff (G : Graph α β) (v : V(G)) (s : Sym2 E(G)) :
    Sum.inr (v, s) ∈ E(triangleExpansion G) ↔
      ∃ e₁ e₂ : E(G), G.Inc e₁.1 v.1 ∧ G.Inc e₂.1 v.1 ∧ e₁ ≠ e₂ ∧ s = s(e₁, e₂) := by
  constructor
  · rintro ⟨x, y, hxv, hyv, hne, hs⟩
    refine ⟨x.1.2, y.1.2, ?_, ?_, hne, hs⟩
    · rw [← hxv]; exact x.2
    · rw [← hyv]; exact y.2
  · rintro ⟨e₁, e₂, h1, h2, hne, hs⟩
    exact ⟨⟨(v, e₁), h1⟩, ⟨(v, e₂), h2⟩, rfl, rfl, hne, hs⟩

/-- When `G` is loopless, `triangleExpansion G` is simple (loopless and with no parallel edges). -/
instance instSimpleTriangleExpansion (G : Graph α β) [G.Loopless] :
    (triangleExpansion G).Simple where
  not_isLoopAt := by
    intro e x h
    rw [← Graph.isLink_self_iff] at h
    cases e with
    | inl e₀ => exact G.not_isLoopAt e₀.1 x.1.1.1 h.2.2
    | inr p => exact h.2.2.1 rfl
  eq_of_isLink := by
    intro e f x y he hf
    cases e with
    | inl e₀ =>
      cases f with
      | inl f₀ => exact congrArg Sum.inl (he.1.symm.trans hf.1)
      | inr p =>
        rcases p with ⟨v, s⟩
        have hxy : x.1.1.1 = y.1.1.1 := congrArg Subtype.val (hf.1.trans hf.2.1.symm)
        exact absurd (hxy ▸ he.2.2) (G.not_isLoopAt e₀.1 x.1.1.1)
    | inr p =>
      rcases p with ⟨v, s⟩
      cases f with
      | inl f₀ =>
        have hxy : x.1.1.1 = y.1.1.1 := congrArg Subtype.val (he.1.trans he.2.1.symm)
        exact absurd (hxy ▸ hf.2.2) (G.not_isLoopAt f₀.1 x.1.1.1)
      | inr q =>
        rcases q with ⟨w, t⟩
        have hvw : v = w := he.1.symm.trans hf.1
        have hst : s = t := he.2.2.2.trans hf.2.2.2.symm
        subst hvw; subst hst; rfl

end TriangleExpansion

end Papers.arxiv_2609_28118
