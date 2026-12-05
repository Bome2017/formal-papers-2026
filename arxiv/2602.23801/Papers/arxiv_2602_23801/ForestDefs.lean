module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinbu Cheng, Xinqi Huang, Hong Liu, Bin
   Wang, Zhifei Yan, "Colour diversity in spanning structures under Dirac-type conditions",
   arXiv:2602.23801 (v1), https://arxiv.org/abs/2602.23801v1. Original paper copyright (c) 2026 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Data.Set.Card
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Linear Forests, Path-Forest Decompositions, and Balanced Bipartite Graphs

Core structural graph definitions, spanning path-forest decompositions, Dirac forest extraction,
and balanced bipartite predicates for `arXiv:2602.23801v1` (*Colour diversity in spanning
structures under Dirac-type conditions* by Xinbu Cheng, Xinqi Huang, Hong Liu, Bin Wang, and
Zhifei Yan).

## Main declarations

- **Linear forests**: `Papers.arxiv_2602_23801.IsLinearForest`,
  `Papers.arxiv_2602_23801.IsLinearForestSubgraph`,
  `Papers.arxiv_2602_23801.IsSpanningLinearForest`,
  `Papers.arxiv_2602_23801.card_connectedComponent_le`,
  `Papers.arxiv_2602_23801.card_subgraph_connectedComponent_le`.
- **Path-forest decompositions**: `Papers.arxiv_2602_23801.PathForest`,
  `Papers.arxiv_2602_23801.PathForest.toSubgraph`,
  `Papers.arxiv_2602_23801.exists_pathForest_of_subgraph`,
  `Papers.arxiv_2602_23801.exists_pathForest_of_dirac`,
  `Papers.arxiv_2602_23801.exists_isSpanningLinearForest_of_dirac`.
- **Balanced bipartite graphs**: `Papers.arxiv_2602_23801.IsBalancedBipartite`,
  `Papers.arxiv_2602_23801.isBalancedBipartite_completeBipartiteGraph`.

## Source correspondence

- Section 2.1 (spanning linear forests & path decompositions): `IsLinearForest`,
  `IsLinearForestSubgraph`, `IsSpanningLinearForest`, `PathForest`,
  `exists_pathForest_of_subgraph`, `exists_isSpanningLinearForest_of_dirac`.
- Section 3 (balanced bipartite graphs): `IsBalancedBipartite`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_23801

open SimpleGraph

/-! ### 1. Linear Forests and Connected Component Bounds -/

section LinearForest
variable {V W : Type*}

/-- A simple graph `H` is a *linear forest* if it is acyclic and every vertex has at most `2`
neighbors. -/
def IsLinearForest (H : SimpleGraph W) : Prop :=
  H.IsAcyclic ∧ ∀ w : W, (H.neighborSet w).ncard ≤ 2

lemma isLinearForest_def (H : SimpleGraph W) :
    IsLinearForest H = (H.IsAcyclic ∧ ∀ w : W, (H.neighborSet w).ncard ≤ 2) := (rfl)

@[simp, grind =]
theorem isLinearForest_iff {H : SimpleGraph W} :
    IsLinearForest H ↔ H.IsAcyclic ∧ ∀ w : W, (H.neighborSet w).ncard ≤ 2 := Iff.rfl

theorem IsLinearForest.isAcyclic {H : SimpleGraph W} (h : IsLinearForest H) : H.IsAcyclic := h.1

theorem IsLinearForest.ncard_neighborSet_le_two {H : SimpleGraph W} (h : IsLinearForest H)
    (w : W) : (H.neighborSet w).ncard ≤ 2 := h.2 w

theorem isLinearForest_iff_degree_le_two {H : SimpleGraph W} [H.LocallyFinite] :
    IsLinearForest H ↔ H.IsAcyclic ∧ ∀ w : W, H.degree w ≤ 2 := by
  simp_rw [isLinearForest_iff, H.ncard_neighborSet]

theorem isLinearForest_bot : IsLinearForest (⊥ : SimpleGraph W) :=
  ⟨isAcyclic_bot, fun _ ↦ by simp⟩

theorem IsLinearForest.anti {H₁ H₂ : SimpleGraph W} [Finite W] (h : H₁ ≤ H₂)
    (h₂ : IsLinearForest H₂) : IsLinearForest H₁ :=
  ⟨h₂.isAcyclic.anti h,
    fun w ↦ (Set.ncard_le_ncard (neighborSet_mono h w) (Set.toFinite _)).trans
      (h₂.ncard_neighborSet_le_two w)⟩

theorem isLinearForest_iff_of_iso {H : SimpleGraph W} {H' : SimpleGraph V} (e : H ≃g H') :
    IsLinearForest H ↔ IsLinearForest H' := by
  refine and_congr e.isAcyclic_iff ⟨fun h v ↦ ?_, fun h w ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := e.surjective v
    rw [← Set.ncard_congr' (e.mapNeighborSet w)]
    exact h w
  · rw [Set.ncard_congr' (e.mapNeighborSet w)]
    exact h (e w)

/-- Every path graph `pathGraph n` is a linear forest. -/
theorem isLinearForest_pathGraph (n : ℕ) : IsLinearForest (pathGraph n) := by
  refine ⟨isAcyclic_of_forall_adj_le_eq (fun k : Fin n ↦ k.val) fun v u₁ u₂ hu₁ hu₂ _ _ ↦ ?_,
    fun w ↦ ?_⟩
  · rw [pathGraph_adj] at hu₁ hu₂; exact Fin.ext (by omega)
  · have hSub : (pathGraph n).neighborSet w ⊆
        {u : Fin n | u.val + 1 = w.val} ∪ {u : Fin n | w.val + 1 = u.val} := by
      intro u hu; rw [mem_neighborSet, pathGraph_adj] at hu; exact hu.elim .inr .inl
    have h₁ : ({u : Fin n | u.val + 1 = w.val}).ncard ≤ 1 :=
      (Set.ncard_le_one (Set.toFinite _)).mpr fun a ha b hb ↦ by
        simp only [Set.mem_ofPred_eq] at ha hb; exact Fin.ext (by omega)
    have h₂ : ({u : Fin n | w.val + 1 = u.val}).ncard ≤ 1 :=
      (Set.ncard_le_one (Set.toFinite _)).mpr fun a ha b hb ↦ by
        simp only [Set.mem_ofPred_eq] at ha hb; exact Fin.ext (by omega)
    exact ((Set.ncard_le_ncard hSub (Set.toFinite _)).trans (Set.ncard_union_le _ _)).trans
      (Nat.add_le_add h₁ h₂)

end LinearForest

section SubgraphLinearForest
variable {V : Type*} {G : SimpleGraph V}

/-- A subgraph `F : G.Subgraph` is a *linear forest subgraph* if `F.coe` is a linear forest. -/
def IsLinearForestSubgraph (F : G.Subgraph) : Prop := IsLinearForest F.coe

lemma isLinearForestSubgraph_def (F : G.Subgraph) :
    IsLinearForestSubgraph F = IsLinearForest F.coe := (rfl)

@[simp, grind =]
theorem isLinearForestSubgraph_iff {F : G.Subgraph} :
    IsLinearForestSubgraph F ↔ IsLinearForest F.coe := Iff.rfl

theorem isLinearForestSubgraph_iff_isAcyclic_and_ncard {F : G.Subgraph} :
    IsLinearForestSubgraph F ↔ F.coe.IsAcyclic ∧ ∀ w : V, (F.neighborSet w).ncard ≤ 2 := by
  rw [isLinearForestSubgraph_iff, isLinearForest_iff, and_congr_right_iff]
  refine fun _ ↦ ⟨fun h w ↦ ?_, fun h w ↦ ?_⟩
  · by_cases hw : w ∈ F.verts
    · rw [← Set.ncard_congr' (F.coeNeighborSetEquiv ⟨w, hw⟩)]; exact h ⟨w, hw⟩
    · have hEmpty : F.neighborSet w = ∅ := by
        ext u; exact ⟨fun hu ↦ False.elim (hw (F.edge_vert hu)), False.elim⟩
      simp [hEmpty]
  · rw [Set.ncard_congr' (F.coeNeighborSetEquiv w)]; exact h w.1

theorem IsLinearForestSubgraph.isAcyclic {F : G.Subgraph} (h : IsLinearForestSubgraph F) :
    F.coe.IsAcyclic :=
  IsLinearForest.isAcyclic h

theorem IsLinearForestSubgraph.ncard_neighborSet_le_two {F : G.Subgraph}
    (h : IsLinearForestSubgraph F) (w : V) : (F.neighborSet w).ncard ≤ 2 :=
  (isLinearForestSubgraph_iff_isAcyclic_and_ncard.mp h).2 w

theorem IsLinearForestSubgraph.mono [Finite V] {F₁ F₂ : G.Subgraph} (h : F₁ ≤ F₂)
    (h₂ : IsLinearForestSubgraph F₂) : IsLinearForestSubgraph F₁ := by
  rw [isLinearForestSubgraph_iff_isAcyclic_and_ncard]
  refine ⟨h₂.isAcyclic.comap (Subgraph.inclusion h) (fun _ _ heq ↦
    Subtype.ext (congrArg (Subtype.val : F₂.verts → V) heq)), fun w ↦ ?_⟩
  exact (Set.ncard_le_ncard (fun _ hu ↦ h.2 hu) (Set.toFinite _)).trans
    (h₂.ncard_neighborSet_le_two w)

/-- A subgraph `F : G.Subgraph` is a *spanning linear forest* if it is spanning and a linear
forest. -/
def IsSpanningLinearForest (F : G.Subgraph) : Prop :=
  F.IsSpanning ∧ IsLinearForestSubgraph F

lemma isSpanningLinearForest_def (F : G.Subgraph) :
    IsSpanningLinearForest F = (F.IsSpanning ∧ IsLinearForestSubgraph F) := (rfl)

@[simp, grind =]
theorem isSpanningLinearForest_iff {F : G.Subgraph} :
    IsSpanningLinearForest F ↔ F.IsSpanning ∧ IsLinearForestSubgraph F := Iff.rfl

theorem IsSpanningLinearForest.isSpanning {F : G.Subgraph} (h : IsSpanningLinearForest F) :
    F.IsSpanning := h.1

theorem IsSpanningLinearForest.isLinearForestSubgraph {F : G.Subgraph}
    (h : IsSpanningLinearForest F) : IsLinearForestSubgraph F := h.2

theorem IsSpanningLinearForest.verts_eq_univ {F : G.Subgraph} (h : IsSpanningLinearForest F) :
    F.verts = Set.univ := h.isSpanning.verts_eq_univ

/-- In a spanning linear forest on a finite vertex set, edge count plus component count equals
`Nat.card V`. -/
theorem IsSpanningLinearForest.ncard_edgeSet_add_card_connectedComponent [Finite V]
    {F : G.Subgraph} (h : IsSpanningLinearForest F) :
    F.edgeSet.ncard + Nat.card F.coe.ConnectedComponent = Nat.card V := by
  have hEdge : F.coe.edgeSet.ncard = F.edgeSet.ncard := by
    rw [← F.image_coe_edgeSet_coe,
      Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  have hVert : Nat.card F.verts = Nat.card V := by
    rw [h.verts_eq_univ, Nat.card_coe_set_eq, Set.ncard_univ]
  rw [← hEdge, ← hVert]
  exact h.isLinearForestSubgraph.isAcyclic.ncard_edgeSet_add_card_connectedComponent

/-- In a spanning linear forest with `t` connected components, `|E(F)| = |V| - t`. -/
theorem IsSpanningLinearForest.ncard_edgeSet_eq [Fintype V] {F : G.Subgraph}
    (h : IsSpanningLinearForest F) {t : ℕ} (ht : Nat.card F.coe.ConnectedComponent = t) :
    F.edgeSet.ncard = Fintype.card V - t := by
  have hSum := h.ncard_edgeSet_add_card_connectedComponent
  rw [ht, Nat.card_eq_fintype_card] at hSum; omega

end SubgraphLinearForest

/-- For any finite graph `H`, the number of connected components is at most `Fintype.card W`. -/
theorem card_connectedComponent_le {W : Type*} [Fintype W] (H : SimpleGraph W) :
    Nat.card H.ConnectedComponent ≤ Fintype.card W := by
  classical
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_surjective H.connectedComponentMk Quot.exists_rep

/-- For any subgraph `F : G.Subgraph` on a finite vertex type, the number of connected components
of `F.coe` is at most `Fintype.card V`. -/
theorem card_subgraph_connectedComponent_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (F : G.Subgraph) : Nat.card F.coe.ConnectedComponent ≤ Fintype.card V := by
  classical
  let _ : Fintype F.verts := Fintype.ofFinite _
  exact (card_connectedComponent_le F.coe).trans
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)

/-! ### 2. Path-Forest Decompositions and Dirac Extraction -/

section PathForestSection
variable {V : Type*} {G : SimpleGraph V}

/-- Every simple path `p` induces a linear forest subgraph `p.toSubgraph`. -/
theorem isLinearForestSubgraph_walk_toSubgraph {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    IsLinearForestSubgraph p.toSubgraph := by
  classical
  have hAcyc : p.toSubgraph.coe.IsAcyclic :=
    (isLinearForest_pathGraph (p.length + 1)).isAcyclic.embedding
      hp.pathGraphIsoToSubgraph.symm.toEmbedding
  refine isLinearForestSubgraph_iff_isAcyclic_and_ncard.mpr ⟨hAcyc, fun w ↦ ?_⟩
  by_cases hw : w ∈ p.support
  · by_cases hNil : p.Nil
    · cases hNil; simp [Walk.toSubgraph]
    · obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hw
      rcases Nat.eq_zero_or_pos k with rfl | hkPos
      · rw [Walk.getVert_zero, hp.neighborSet_toSubgraph_startpoint hNil, Set.ncard_singleton]
        omega
      · rcases eq_or_lt_of_le hk with rfl | hkLt
        · rw [Walk.getVert_length, hp.neighborSet_toSubgraph_endpoint hNil, Set.ncard_singleton]
          omega
        · rw [hp.ncard_neighborSet_toSubgraph_internal_eq_two hkPos.ne' hkLt]
  · have hEmpty : p.toSubgraph.neighborSet w = ∅ := by
      ext z; simp only [Set.mem_empty_iff_false, iff_false]
      exact fun hz ↦ hw (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hz))
    simp [hEmpty]

/-- An indexed family of `t` pairwise vertex-disjoint simple paths in `G` covering `V`. -/
structure PathForest (G : SimpleGraph V) (t : ℕ) where
  /-- Start vertex `v₁⁽ⁱ⁾` of the `i`-th path. -/
  startPt : Fin t → V
  /-- End vertex `v_{mᵢ}⁽ⁱ⁾` of the `i`-th path. -/
  endPt : Fin t → V
  /-- The `i`-th path walk in `G`. -/
  path : ∀ i : Fin t, G.Walk (startPt i) (endPt i)
  /-- Each walk `path i` is a simple path. -/
  isPath : ∀ i : Fin t, (path i).IsPath
  /-- Distinct paths are pairwise vertex-disjoint. -/
  disjoint_support :
    Pairwise fun i j ↦ Disjoint {x | x ∈ (path i).support} {x | x ∈ (path j).support}
  /-- Every vertex of `V` lies on some path in the family. -/
  cover : ∀ x : V, ∃ i : Fin t, x ∈ (path i).support

namespace PathForest
variable {t : ℕ}

/-- The spanning subgraph of `G` formed by the union of the paths in `P : PathForest G t`. -/
def toSubgraph (P : PathForest G t) : G.Subgraph where
  verts := Set.univ
  Adj u w := ∃ i : Fin t, s(u, w) ∈ (P.path i).edges
  adj_sub h := by obtain ⟨i, hi⟩ := h; exact (P.path i).adj_of_mem_edges hi
  edge_vert _ := Set.mem_univ _
  symm.symm _ _ h := by simpa [Sym2.eq_swap] using h

lemma toSubgraph_def (P : PathForest G t) : P.toSubgraph =
    { verts := Set.univ
      Adj := fun u w ↦ ∃ i : Fin t, s(u, w) ∈ (P.path i).edges
      adj_sub := fun ⟨_, hi⟩ ↦ Walk.adj_of_mem_edges _ hi
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨fun _ _ h ↦ by simpa [Sym2.eq_swap] using h⟩ } := (rfl)

@[simp] theorem toSubgraph_verts (P : PathForest G t) : P.toSubgraph.verts = Set.univ := (rfl)

@[simp, grind =] theorem toSubgraph_adj (P : PathForest G t) (u w : V) :
    P.toSubgraph.Adj u w ↔ ∃ i : Fin t, s(u, w) ∈ (P.path i).edges := Iff.rfl

theorem isSpanning_toSubgraph (P : PathForest G t) : P.toSubgraph.IsSpanning := Set.mem_univ

theorem mem_edgeSet_toSubgraph (P : PathForest G t) {e : Sym2 V} :
    e ∈ P.toSubgraph.edgeSet ↔ ∃ i : Fin t, e ∈ (P.path i).edges := by
  induction e using Sym2.ind; exact P.toSubgraph_adj _ _

theorem toSubgraph_eq_iSup (P : PathForest G t) :
    P.toSubgraph = ⨆ i : Fin t, (P.path i).toSubgraph := by
  ext u w
  · simp only [toSubgraph_verts, Subgraph.verts_iSup, Walk.verts_toSubgraph, Set.mem_univ,
      Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]; exact P.cover u
  · simp [Subgraph.iSup_adj, Walk.adj_toSubgraph_iff_mem_edges]

/-- If vertex `x` lies on both `P.path i` and `P.path j`, then `i = j`. -/
theorem mem_support_unique (P : PathForest G t) {x : V} {i j : Fin t}
    (hi : x ∈ (P.path i).support) (hj : x ∈ (P.path j).support) : i = j := by
  by_contra hne; exact Set.disjoint_left.mp (P.disjoint_support hne) hi hj

private lemma walk_stays_in_path (P : PathForest G t) {i : Fin t} {a b : P.toSubgraph.verts}
    (q : P.toSubgraph.coe.Walk a b) (ha : a.1 ∈ (P.path i).support) :
    ∀ x ∈ q.support, x.1 ∈ (P.path i).support := by
  induction q with
  | nil => intro x hx; rw [Walk.support_nil, List.mem_singleton] at hx; exact hx ▸ ha
  | @cons u v _ hadj q' ih =>
    intro x hx; rw [Walk.support_cons, List.mem_cons] at hx
    obtain ⟨j, hj⟩ := hadj
    obtain rfl := P.mem_support_unique ha ((P.path j).fst_mem_support_of_mem_edges hj)
    exact hx.elim (fun h ↦ h ▸ ha) (ih ((P.path i).snd_mem_support_of_mem_edges hj) x)

private def liftWalkToPath (P : PathForest G t) {i : Fin t} :
    ∀ {a b : P.toSubgraph.verts} (q : P.toSubgraph.coe.Walk a b)
      (ha : a.1 ∈ (P.path i).support), (P.path i).toSubgraph.coe.Walk
        ⟨a.1, (P.path i).mem_verts_toSubgraph.mpr ha⟩
        ⟨b.1, (P.path i).mem_verts_toSubgraph.mpr (walk_stays_in_path P q ha _ q.end_mem_support)⟩
  | _, _, .nil, _ => .nil
  | a, _, .cons (v := v) hadj q', ha =>
    have hj : s(a.1, v.1) ∈ (P.path i).edges := by
      obtain ⟨j, hj⟩ := hadj
      obtain rfl := P.mem_support_unique ha ((P.path j).fst_mem_support_of_mem_edges hj)
      exact hj
    .cons (Walk.adj_toSubgraph_iff_mem_edges.mpr hj)
      (liftWalkToPath P q' ((P.path i).snd_mem_support_of_mem_edges hj))

private lemma map_liftWalkToPath (P : PathForest G t) {i : Fin t}
    {a b : P.toSubgraph.verts} (q : P.toSubgraph.coe.Walk a b) (ha : a.1 ∈ (P.path i).support) :
    (liftWalkToPath P q ha).map (P.path i).toSubgraph.hom = q.map P.toSubgraph.hom := by
  induction q with
  | nil => rfl
  | cons hadj q' ih =>
    change Walk.cons _ ((liftWalkToPath P q' _).map (P.path i).toSubgraph.hom) = _; rw [ih]; rfl

private lemma isCycle_of_map_isCycle {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {f : H₁ →g H₂} {v : W₁} {c : H₁.Walk v v} (hc : (c.map f).IsCycle) : c.IsCycle := by
  refine (Walk.isCycle_def c).mpr ⟨⟨?_⟩, fun h ↦ hc.ne_nil (by subst h; rfl), ?_⟩
  · have hE : c.edges.map (Sym2.map f) = (c.map f).edges := (Walk.edges_map f c).symm
    exact List.Nodup.of_map _ (hE ▸ hc.edges_nodup)
  · have hT : c.support.tail.map f = (c.map f).support.tail := by
      rw [List.map_tail, Walk.support_map]
    exact List.Nodup.of_map _ (hT ▸ hc.support_nodup)

/-- The subgraph `P.toSubgraph` associated with `P : PathForest G t` is a spanning linear
forest. -/
theorem isSpanningLinearForest_toSubgraph (P : PathForest G t) :
    IsSpanningLinearForest P.toSubgraph := by
  refine ⟨P.isSpanning_toSubgraph, isLinearForestSubgraph_iff_isAcyclic_and_ncard.mpr ⟨?_, ?_⟩⟩
  · intro v c hc; obtain ⟨i, hi⟩ := P.cover v.1
    have hcG : ((liftWalkToPath P c hi).map (P.path i).toSubgraph.hom).IsCycle := by
      rw [map_liftWalkToPath P c hi]; exact hc.map P.toSubgraph.hom_injective
    exact (isLinearForestSubgraph_walk_toSubgraph (P.isPath i)).isAcyclic _
      (isCycle_of_map_isCycle hcG)
  · intro w; obtain ⟨i, hi⟩ := P.cover w
    have hEq : P.toSubgraph.neighborSet w = (P.path i).toSubgraph.neighborSet w := by
      ext z; simp only [Subgraph.mem_neighborSet, toSubgraph_adj, Walk.adj_toSubgraph_iff_mem_edges]
      refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun h ↦ ⟨i, h⟩⟩
      obtain rfl := P.mem_support_unique hi ((P.path j).fst_mem_support_of_mem_edges hj); exact hj
    rw [hEq]; exact (isLinearForestSubgraph_walk_toSubgraph (P.isPath i)).ncard_neighborSet_le_two w

private def liftWalkFromPath (P : PathForest G t) (i : Fin t) :
    ∀ {a b : (P.path i).toSubgraph.verts}, (P.path i).toSubgraph.coe.Walk a b →
      P.toSubgraph.coe.Walk ⟨a.1, Set.mem_univ _⟩ ⟨b.1, Set.mem_univ _⟩
  | _, _, .nil => .nil
  | _, _, .cons (v := v) hadj q' =>
    have hE : s(_, v.1) ∈ (P.path i).edges :=
      Walk.adj_toSubgraph_iff_mem_edges.mp (show (P.path i).toSubgraph.Adj _ v.1 from hadj)
    .cons ((P.toSubgraph_adj _ _).mpr ⟨i, hE⟩) (liftWalkFromPath P i q')

/-- The number of connected components of `P.toSubgraph.coe` equals `t`. -/
theorem card_connectedComponent_toSubgraph (P : PathForest G t) :
    Nat.card P.toSubgraph.coe.ConnectedComponent = t := by
  have hBij : Function.Bijective
      (fun i : Fin t ↦ P.toSubgraph.coe.connectedComponentMk ⟨P.startPt i, Set.mem_univ _⟩) := by
    refine ⟨fun i j hij ↦ ?_, fun c ↦ ?_⟩
    · rw [ConnectedComponent.eq] at hij; obtain ⟨q⟩ := hij
      exact P.mem_support_unique
        (walk_stays_in_path P q (P.path i).start_mem_support _ q.end_mem_support)
        (P.path j).start_mem_support
    · induction c using ConnectedComponent.ind with | h v =>
      obtain ⟨i, hi⟩ := P.cover v.1; refine ⟨i, ConnectedComponent.sound ?_⟩
      obtain ⟨q⟩ := (P.path i).toSubgraph_connected.preconnected
        ⟨P.startPt i, (P.path i).start_mem_verts_toSubgraph⟩
        ⟨v.1, (P.path i).mem_verts_toSubgraph.mpr hi⟩
      exact ⟨liftWalkFromPath P i q⟩
  exact (Nat.card_congr (Equiv.ofBijective _ hBij).symm).trans (Nat.card_fin t)

/-- On a finite vertex set, the number of paths `t` in `P : PathForest G t` satisfies
`t ≤ Fintype.card V`. -/
theorem le_card_of_fintype [Fintype V] (P : PathForest G t) : t ≤ Fintype.card V := by
  have hInj : Function.Injective P.startPt := fun i j hij ↦
    P.mem_support_unique (P.path i).start_mem_support
      (by rw [hij]; exact (P.path j).start_mem_support)
  simpa using Fintype.card_le_of_injective P.startPt hInj

end PathForest

private def pathGraphWalk : ∀ (m k : ℕ) (hk : k < m),
    (pathGraph m).Walk ⟨0, Nat.zero_lt_of_lt hk⟩ ⟨k, hk⟩
  | _, 0, _ => Walk.nil
  | m, k + 1, hk => (pathGraphWalk m k (Nat.lt_of_succ_lt hk)).concat (by simp [pathGraph_adj])

private lemma pathGraphWalk_spec : ∀ (m k : ℕ) (hk : k < m),
    (pathGraphWalk m k hk).IsPath ∧ (∀ x ∈ (pathGraphWalk m k hk).support, x.val ≤ k) ∧
      (∀ x : Fin m, x.val ≤ k → x ∈ (pathGraphWalk m k hk).support) ∧
      (∀ a b : Fin m, a.val ≤ k → b.val ≤ k → (pathGraph m).Adj a b →
        s(a, b) ∈ (pathGraphWalk m k hk).edges)
  | m, 0, hk => ⟨Walk.IsPath.nil,
    fun x hx ↦ by rw [pathGraphWalk, Walk.support_nil, List.mem_singleton] at hx; subst hx; simp,
    fun x hx ↦ by
      have : x = ⟨0, hk⟩ := Fin.ext (Nat.le_zero.mp hx); subst this; simp [pathGraphWalk],
    fun _ _ ha hb hab ↦ by rw [pathGraph_adj] at hab; omega⟩
  | m, k + 1, hk => by
    obtain ⟨ihP, ihLe, ihC, ihE⟩ := pathGraphWalk_spec m k (Nat.lt_of_succ_lt hk)
    have hNM : (⟨k + 1, hk⟩ : Fin m) ∉ (pathGraphWalk m k (Nat.lt_of_succ_lt hk)).support :=
      fun hm ↦ by have := ihLe _ hm; dsimp at this; omega
    refine ⟨ihP.concat hNM _, fun x hx ↦ ?_, fun x hx ↦ ?_, fun a b ha hb hadj ↦ ?_⟩
    · rw [pathGraphWalk, Walk.support_concat, List.mem_append, List.mem_singleton] at hx
      exact hx.elim (fun h ↦ (ihLe x h).trans (Nat.le_succ k)) (fun h ↦ by subst h; exact le_rfl)
    · rcases Nat.lt_or_eq_of_le hx with hlt | heq
      · exact Walk.support_subset_support_concat (pathGraphWalk m k _) _
          (ihC x (Nat.lt_succ_iff.mp hlt))
      · have hxeq : x = ⟨k + 1, hk⟩ := Fin.ext heq; subst hxeq; exact Walk.end_mem_support _
    · rw [pathGraphWalk, Walk.edges_concat, List.concat_eq_append, List.mem_append,
        List.mem_singleton]
      rw [pathGraph_adj] at hadj; rcases hadj with h1 | h2
      · by_cases hbk : b.val ≤ k
        · exact .inl (ihE a b (by omega) hbk (by rw [pathGraph_adj]; exact .inl h1))
        · have hbEq : b = ⟨k + 1, hk⟩ := Fin.ext (by dsimp; omega)
          have haEq : a = ⟨k, Nat.lt_of_succ_lt hk⟩ := Fin.ext (by dsimp; omega)
          subst hbEq haEq; exact .inr rfl
      · by_cases hak : a.val ≤ k
        · exact .inl (ihE a b hak (by omega) (by rw [pathGraph_adj]; exact .inr h2))
        · have haEq : a = ⟨k + 1, hk⟩ := Fin.ext (by dsimp; omega)
          have hbEq : b = ⟨k, Nat.lt_of_succ_lt hk⟩ := Fin.ext (by dsimp; omega)
          subst haEq hbEq; rw [Sym2.eq_swap]; exact .inr rfl

/-- Converse extraction: on a finite graph, every spanning linear forest `F` with `t` connected
components is realized as `P.toSubgraph` for some `P : PathForest G t`. -/
theorem exists_pathForest_of_subgraph [Finite V] {F : G.Subgraph}
    (hF : IsSpanningLinearForest F) {t : ℕ} (ht : Nat.card F.coe.ConnectedComponent = t) :
    ∃ P : PathForest G t, P.toSubgraph = F := by
  classical
  let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype F.verts := Fintype.ofFinite F.verts
  let _ : DecidableRel F.coe.Adj := Classical.decRel _
  let _ : Fintype F.coe.ConnectedComponent := Fintype.ofFinite _
  let idx : Fin t ≃ F.coe.ConnectedComponent :=
    (Fintype.equivFinOfCardEq (by rwa [← Nat.card_eq_fintype_card])).symm
  have hComp : ∀ c : F.coe.ConnectedComponent, ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧
      (∀ x : V, x ∈ p.support ↔ ∃ hx : x ∈ F.verts, ⟨x, hx⟩ ∈ c) ∧
      (∀ u' v' : V, s(u', v') ∈ p.edges ↔
        ∃ (hu : u' ∈ F.verts) (hv : v' ∈ F.verts), F.Adj u' v' ∧ ⟨u', hu⟩ ∈ c ∧ ⟨v', hv⟩ ∈ c) := by
    intro c; let _ : Fintype c := Set.Finite.fintype (Set.toFinite _)
    have hTree : c.toSimpleGraph.IsTree :=
      hF.isLinearForestSubgraph.isAcyclic.isTree_connectedComponent c
    have hDeg : ∀ x : c, c.toSimpleGraph.degree x ≤ 2 := fun x ↦ by
      rw [← c.toSimpleGraph.ncard_neighborSet]
      have hSub : (Subtype.val '' c.toSimpleGraph.neighborSet x) ⊆ F.coe.neighborSet x.1 := by
        rintro y ⟨z, hz, rfl⟩; exact hz
      exact ((Set.ncard_image_of_injective _ Subtype.val_injective).symm.trans_le
        (Set.ncard_le_ncard hSub (Set.toFinite _))).trans
        (by simpa only [Set.ncard_congr' (F.coeNeighborSetEquiv x.1)] using
          hF.isLinearForestSubgraph.ncard_neighborSet_le_two x.1.1)
    obtain ⟨φ⟩ := hTree.nonempty_iso_pathGraph_of_degree_le_two hDeg
    have hmPos : 0 < Fintype.card c := Fintype.card_pos_iff.mpr hTree.connected.nonempty
    let m := Fintype.card c; have hmLt : m - 1 < m := Nat.sub_lt hmPos Nat.zero_lt_one
    let ψ : pathGraph m →g G := F.hom.comp (c.toSimpleGraph_hom.comp φ.symm.toHom)
    have hψInj : Function.Injective ψ :=
      F.hom_injective.comp (Subtype.val_injective.comp φ.symm.injective)
    obtain ⟨hwP, _, hwC, hwE⟩ := pathGraphWalk_spec m (m - 1) hmLt
    refine ⟨ψ ⟨0, hmPos⟩, ψ ⟨m - 1, hmLt⟩, (pathGraphWalk m (m - 1) hmLt).map ψ,
      hwP.map hψInj, fun x ↦ ?_, fun u' v' ↦ ?_⟩
    · simp only [Walk.support_map, List.mem_map]
      refine ⟨fun ⟨k, _, hkEq⟩ ↦ ?_, fun ⟨hxF, hxc⟩ ↦ ?_⟩
      · subst hkEq; exact ⟨(φ.symm k).1.2, (φ.symm k).2⟩
      exact ⟨φ ⟨⟨x, hxF⟩, hxc⟩, hwC _ (Nat.le_sub_one_of_lt (φ ⟨⟨x, hxF⟩, hxc⟩).isLt),
        by simp [ψ, c.toSimpleGraph_hom_apply, RelIso.symm_apply_apply]⟩
    · simp only [Walk.edges_map, List.mem_map]; constructor
      · rintro ⟨e, he, hEq⟩; induction e using Sym2.ind with | h a b =>
        have hF' : F.Adj (ψ a) (ψ b) := φ.symm.map_rel_iff.mpr
          ((pathGraphWalk m (m - 1) hmLt).adj_of_mem_edges he)
        rw [Sym2.map_mk, Sym2.eq_iff] at hEq
        exact hEq.elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ ⟨_, _, hF', (φ.symm a).2, (φ.symm b).2⟩)
          (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ ⟨_, _, hF'.symm, (φ.symm b).2, (φ.symm a).2⟩)
      · rintro ⟨hu, hv, hadjF, huc, hvc⟩
        exact ⟨s(φ ⟨⟨u', hu⟩, huc⟩, φ ⟨⟨v', hv⟩, hvc⟩),
          hwE _ _ (Nat.le_sub_one_of_lt (φ ⟨⟨u', hu⟩, huc⟩).isLt)
            (Nat.le_sub_one_of_lt (φ ⟨⟨v', hv⟩, hvc⟩).isLt) (φ.map_rel_iff.mpr hadjF),
          by simp [ψ, c.toSimpleGraph_hom_apply, RelIso.symm_apply_apply]⟩
  choose uE vE pC hpC hSC hEC using hComp
  let P : PathForest G t :=
    { startPt := fun i ↦ uE (idx i), endPt := fun i ↦ vE (idx i), path := fun i ↦ pC (idx i),
      isPath := fun i ↦ hpC (idx i),
      disjoint_support := fun i j hij ↦ Set.disjoint_left.mpr fun x hi hj ↦ by
        obtain ⟨_, hc₁⟩ := (hSC (idx i) x).mp hi; obtain ⟨_, hc₂⟩ := (hSC (idx j) x).mp hj
        have h1 : F.coe.connectedComponentMk ⟨x, _⟩ = idx i := hc₁
        have h2 : F.coe.connectedComponentMk ⟨x, _⟩ = idx j := hc₂
        exact hij (idx.injective (h1.symm.trans h2)),
      cover := fun x ↦ by
        let hx := hF.isSpanning x; let c := F.coe.connectedComponentMk ⟨x, hx⟩
        refine ⟨idx.symm c, (hSC (idx (idx.symm c)) x).mpr ?_⟩
        rw [idx.apply_symm_apply]; exact ⟨hx, rfl⟩ }
  refine ⟨P, ?_⟩
  ext u v
  · simp [hF.verts_eq_univ]
  · simp only [PathForest.toSubgraph_adj, P]
    refine ⟨fun ⟨i, hi⟩ ↦ ((hEC (idx i) u v).mp hi).2.2.1, fun hadj ↦ ?_⟩
    have hu := F.edge_vert hadj; have hv := F.edge_vert hadj.symm
    let c := F.coe.connectedComponentMk ⟨u, hu⟩
    have hvc : ⟨v, hv⟩ ∈ c := ConnectedComponent.sound
      (Adj.reachable (show F.coe.Adj ⟨v, hv⟩ ⟨u, hu⟩ from hadj.symm))
    have hEq := idx.apply_symm_apply c; refine ⟨idx.symm c, ?_⟩
    rw [hEq]; exact (hEC c u v).mpr ⟨hu, hv, hadj, rfl, hvc⟩

/-- Extracting a `PathForest G t` from any Hamiltonian path in `G` for `1 ≤ t ≤ Fintype.card V`. -/
theorem exists_pathForest_of_isPath_cover [Fintype V] {u v : V} (p : G.Walk u v)
    (hp : p.IsPath) (hcov : ∀ x : V, x ∈ p.support) {t : ℕ} (ht1 : 1 ≤ t)
    (ht2 : t ≤ Fintype.card V) : Nonempty (PathForest G t) := by
  have hLen : p.length + 1 = Fintype.card V := by
    have hCard : p.support.length = Fintype.card V := by
      simpa using Fintype.card_of_bijective ⟨(Walk.isPath_iff_injective_get_support p).mp hp,
        fun x ↦ let ⟨i, h⟩ := List.get_of_mem (hcov x); ⟨i, h⟩⟩
    simpa [Walk.length_support] using hCard
  let k := t - 1; have hkLe : k ≤ p.length := by omega
  let startFn : Fin t → V := fun i ↦ p.getVert i.val
  let endFn : Fin t → V := fun i ↦ if i.val < k then p.getVert i.val else v
  let pathFn : ∀ i : Fin t, G.Walk (startFn i) (endFn i) := fun i ↦
    if hi : i.val < k then Walk.nil.copy rfl (by simp [startFn, endFn, hi])
    else (p.drop k).copy (by simp [startFn, show i.val = k by omega]) (by simp [endFn, hi])
  refine ⟨{
    startPt := startFn, endPt := endFn, path := pathFn,
    isPath := fun i ↦ by
      dsimp [pathFn]; split_ifs
      · exact (Walk.isPath_copy _ _ _).mpr Walk.IsPath.nil
      · exact (Walk.isPath_copy _ _ _).mpr (hp.drop k),
    disjoint_support := fun i j hij ↦ by
      dsimp only; rw [Set.disjoint_left]; intro x hxi hxj
      have hiLt' := i.isLt; have hjLt' := j.isLt
      have mem_iff : ∀ r : Fin t, x ∈ (pathFn r).support →
          (r.val < k ∧ x = p.getVert r.val) ∨
          (r.val = k ∧ ∃ s, k ≤ s ∧ s ≤ p.length ∧ x = p.getVert s) := fun r hr ↦ by
        have hrLt := r.isLt; dsimp [pathFn] at hr; split_ifs at hr with hrk
        · rw [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hr; exact .inl ⟨hrk, hr⟩
        · rw [Walk.support_copy] at hr
          obtain ⟨m, hmEq, hmLen⟩ := Walk.mem_support_iff_exists_getVert.mp hr
          rw [Walk.drop_getVert] at hmEq; rw [Walk.drop_length] at hmLen
          exact .inr ⟨by omega, k + m, Nat.le_add_right k m, by omega, hmEq.symm⟩
      rcases mem_iff i hxi with ⟨hiLt, rfl⟩ | ⟨hiEq, _, hs1, hs2, rfl⟩
      · rcases mem_iff j hxj with ⟨hjLt, heq⟩ | ⟨_, _, hs1, hs2, heq⟩
        · exact hij (Fin.ext (hp.getVert_injOn (by change i.val ≤ p.length; omega)
            (by change j.val ≤ p.length; omega) heq))
        · have hEq := hp.getVert_injOn (by change i.val ≤ p.length; omega)
            (by change _ ≤ p.length; omega) heq; omega
      · rcases mem_iff j hxj with ⟨hjLt, heq⟩ | ⟨hjEq, _, _, _, _⟩
        · have hEq := hp.getVert_injOn (by change _ ≤ p.length; omega)
            (by change j.val ≤ p.length; omega) heq; omega
        · exact hij (Fin.ext (hiEq.trans hjEq.symm)),
    cover := fun x ↦ by
      obtain ⟨r, rfl, hrLen⟩ := Walk.mem_support_iff_exists_getVert.mp (hcov x)
      by_cases hrk : r < k
      · refine ⟨⟨r, by omega⟩, ?_⟩; simp [pathFn, hrk, startFn]
      · refine ⟨⟨k, by omega⟩, ?_⟩
        have hNot : ¬ (⟨k, by omega⟩ : Fin t).val < k := by simp
        dsimp [pathFn]; rw [dite_eq_right_of_eq_false (eq_false hNot), Walk.support_copy]
        obtain ⟨m, hm⟩ : ∃ m, r = k + m := ⟨r - k, by omega⟩
        rw [hm, ← p.drop_getVert k m]; exact Walk.getVert_mem_support _ m }⟩

/-- Dirac path-forest existence for `1 ≤ t ≤ Fintype.card V` when `3 ≤ Fintype.card V`. -/
theorem exists_pathForest_of_dirac [Fintype V] [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    (hdirac : ∀ v : V, Fintype.card V ≤ 2 * G.degree v) {t : ℕ} (ht1 : 1 ≤ t)
    (ht2 : t ≤ Fintype.card V) : Nonempty (PathForest G t) := by
  classical
  obtain ⟨_, c, hc⟩ := G.isHamiltonian_of_dirac hn hdirac (by omega)
  exact exists_pathForest_of_isPath_cover c.tail hc.isHamiltonian_tail.isPath
    hc.isHamiltonian_tail.mem_support ht1 ht2

/-- Dirac spanning linear forest existence with `t` connected components (`1 ≤ t ≤ |V|`). -/
theorem exists_isSpanningLinearForest_of_dirac [Fintype V] [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V) (hdirac : ∀ v : V, Fintype.card V ≤ 2 * G.degree v) {t : ℕ}
    (ht1 : 1 ≤ t) (ht2 : t ≤ Fintype.card V) :
    ∃ F : G.Subgraph, IsSpanningLinearForest F ∧ Nat.card F.coe.ConnectedComponent = t := by
  obtain ⟨P⟩ := exists_pathForest_of_dirac hn hdirac ht1 ht2
  exact ⟨P.toSubgraph, P.isSpanningLinearForest_toSubgraph, P.card_connectedComponent_toSubgraph⟩

end PathForestSection

/-! ### 3. Balanced Bipartite Graphs -/

section BalancedBipartite
variable {V : Type*}

/-- A graph `G` is *balanced bipartite* of part size `n` if `V` is partitioned into two parts
`X`, `Y` of cardinality `n` with `G.IsBipartiteWith X Y`. -/
def IsBalancedBipartite (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ X Y : Set V, X ∪ Y = Set.univ ∧ G.IsBipartiteWith X Y ∧ X.ncard = n ∧ Y.ncard = n

lemma isBalancedBipartite_def (G : SimpleGraph V) (n : ℕ) : IsBalancedBipartite G n =
    (∃ X Y : Set V, X ∪ Y = Set.univ ∧ G.IsBipartiteWith X Y ∧ X.ncard = n ∧ Y.ncard = n) :=
  (rfl)

@[simp, grind =] theorem isBalancedBipartite_iff {G : SimpleGraph V} {n : ℕ} :
    IsBalancedBipartite G n ↔
      ∃ X Y : Set V, X ∪ Y = Set.univ ∧ G.IsBipartiteWith X Y ∧ X.ncard = n ∧ Y.ncard = n :=
  Iff.rfl

theorem IsBalancedBipartite.isBipartite {G : SimpleGraph V} {n : ℕ}
    (h : IsBalancedBipartite G n) : G.IsBipartite := by
  obtain ⟨_, _, _, hBip, _, _⟩ := h; exact hBip.isBipartite

/-- On a finite vertex type, a balanced bipartite graph of part size `n` has `2 * n` vertices. -/
theorem IsBalancedBipartite.card_eq [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (h : IsBalancedBipartite G n) : Fintype.card V = 2 * n := by
  obtain ⟨X, Y, hUnion, hBip, hX, hY⟩ := h
  have hCard : (X ∪ Y).ncard = Fintype.card V := by
    rw [hUnion, Set.ncard_univ, Nat.card_eq_fintype_card]
  rw [Set.ncard_union_eq hBip.disjoint (Set.toFinite X) (Set.toFinite Y), hX, hY] at hCard; omega

/-- Equivalence of `IsBalancedBipartite G n` with `Fintype.card V = 2 * n` and equal parts. -/
theorem isBalancedBipartite_iff_card_eq [Fintype V] (G : SimpleGraph V) (n : ℕ) :
    IsBalancedBipartite G n ↔ Fintype.card V = 2 * n ∧
      ∃ X Y : Set V, G.IsBipartiteWith X Y ∧ X.ncard = n ∧ Y.ncard = n := by
  refine ⟨fun h ↦ ⟨h.card_eq, let ⟨X, Y, _, hB, hX, hY⟩ := h; ⟨X, Y, hB, hX, hY⟩⟩,
    fun ⟨hCard, X, Y, hBip, hX, hY⟩ ↦ ⟨X, Y, ?_, hBip, hX, hY⟩⟩
  rw [Set.eq_univ_iff_ncard, Set.ncard_union_eq hBip.disjoint (Set.toFinite X) (Set.toFinite Y),
    hX, hY, Nat.card_eq_fintype_card, hCard]; omega

/-- Every vertex in a finite balanced bipartite graph of part size `n` has degree at most `n`. -/
theorem IsBalancedBipartite.degree_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} (h : IsBalancedBipartite G n) (v : V) : G.degree v ≤ n := by
  obtain ⟨X, Y, hUnion, hBip, hX, hY⟩ := h; have hv : v ∈ X ∪ Y := hUnion ▸ Set.mem_univ v
  rw [← G.ncard_neighborSet]
  exact hv.elim
    (fun hvX ↦ (Set.ncard_le_ncard (isBipartiteWith_neighborSet_subset hBip hvX)
      (Set.toFinite Y)).trans hY.le)
    (fun hvY ↦ (Set.ncard_le_ncard (isBipartiteWith_neighborSet_subset' hBip hvY)
      (Set.toFinite X)).trans hX.le)

/-- `K_{n,n}` satisfies `IsBalancedBipartite _ n`. -/
theorem isBalancedBipartite_completeBipartiteGraph (n : ℕ) :
    IsBalancedBipartite (completeBipartiteGraph (Fin n) (Fin n)) n := by
  refine ⟨Set.range Sum.inl, Set.range Sum.inr, ?_,
    IsBipartiteWith.completeBipartiteGraph (Fin n) (Fin n), ?_, ?_⟩
  · ext x; rcases x with a | b
    · exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ .inl ⟨a, rfl⟩⟩
    · exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ .inr ⟨b, rfl⟩⟩
  · rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]
  · rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]

end BalancedBipartite

end Papers.arxiv_2602_23801
