module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lilian Marey, Paul Hilaire, Charlotte
   Laclau, "On the Realizability of Edge-Girth Sequences", arXiv:2607.25629,
   https://arxiv.org/abs/2607.25629. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_25629.Operations

import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.Perm.Basic

/-!
# Edge Removal and Component Rejoining for Edge-Girth Sequences

This module formalizes Section 3.2 (`def:edge-removal`, `prop:remove-girth`) of *On the
Realizability of Edge-Girth Sequences* (`arXiv:2607.25629`), together with connected-component
decomposition of `edgeGirthSeq` and inductive chain/tail rejoining via `identifyGraph` (used by
`prop:remove-girth`, `prop:decomposition`, `prop:induction`, `lem:chain`, and `prop:d_high_diam`).

## Main declarations

* `Papers.arxiv_2607_25629.edgeGirth_deleteEdges_eq_of_disjoint`: edge-girth invariance under
  deleting edges disjoint from a realizing cycle (`prop:remove-girth`(1)).
* `Papers.arxiv_2607_25629.realizing_cycle_disjoint_max_edges`,
  `Papers.arxiv_2607_25629.edgeGirth_deleteEdges_eq_of_lt_maxSeq`,
  `Papers.arxiv_2607_25629.edgeGirth_deleteEdges_eq_of_subset_maxEdges`: edge-girth invariance
  for non-maximum edges under deleting maximum-edge-girth edges (`prop:remove-girth`(2)).
* `Papers.arxiv_2607_25629.edgeGirth_connectedComponent_toSimpleGraph`,
  `Papers.arxiv_2607_25629.edgeGirthSeq_eq_sum_connectedComponent`,
  `Papers.arxiv_2607_25629.connectedComponent_toSimpleGraph_dist`: edge-girth, edge-girth
  sequence, and shortest-path distance correspondence on connected components.
* `Papers.arxiv_2607_25629.ChainStep`, `Papers.arxiv_2607_25629.ChainAcc`,
  `Papers.arxiv_2607_25629.rejoinChain`, `Papers.arxiv_2607_25629.rejoinChain_connected`,
  `Papers.arxiv_2607_25629.rejoinChain_edgeGirthSeq`,
  `Papers.arxiv_2607_25629.rejoinChain_dist_eq`: inductive component chaining and tail
  attachment preserving `edgeGirthSeq` and summing chain distances.
* `Papers.arxiv_2607_25629.rejoinGraph`, `Papers.arxiv_2607_25629.rejoinGraph_connected`,
  `Papers.arxiv_2607_25629.edgeGirthSeq_rejoinGraph`,
  `Papers.arxiv_2607_25629.realizable_of_edgeGirthSeq_eq`,
  `Papers.arxiv_2607_25629.realizable_deleteEdges_of_preserved`,
  `Papers.arxiv_2607_25629.realizable_deleteEdges_max`: arbitrary component rejoining
  (`def:edge-removal`) and realizability after edge removal (`prop:remove-girth`).

## Source correspondence

Corresponds to `main.tex` lines 423–469 (`def:edge-removal`,
`prop:remove-girth`) and component rejoining used in lines 554–558, 677–680, 738–823, and
952–957.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_25629

open SimpleGraph

/-! ### 1. Edge removal and edge-girth preservation (`prop:remove-girth`) -/

section EdgeRemovalGirth

variable {V : Type*} {G : SimpleGraph V}

/-- Removing `F` preserves the edge-girth of any edge `e ∈ E(G) \ F` that admits a realizing
cycle disjoint from `F` (`prop:remove-girth`). -/
theorem edgeGirth_deleteEdges_eq_of_disjoint {F : Set (Sym2 V)} {e : Sym2 V}
    (hreal : ∃ (u : V) (C : G.Walk u u),
      C.IsCycle ∧ e ∈ C.edges ∧ (C.length : ℕ∞) = edgeGirth G e ∧ ∀ f ∈ C.edges, f ∉ F) :
    edgeGirth (G.deleteEdges F) e = edgeGirth G e := by
  refine le_antisymm ?_ (edgeGirth_anti (deleteEdges_le F) e)
  obtain ⟨u, C, hC, heC, hlen, hdisj⟩ := hreal
  let C' : (G.deleteEdges F).Walk u u := C.toDeleteEdges F hdisj
  have hC' : C'.IsCycle := Walk.IsCycle.toDeleteEdges G F hC hdisj
  have hmap : C'.mapLe (G.deleteEdges_le F) = C := Walk.mapLe_toDeleteEdges_eq F hdisj
  have heC' : e ∈ C'.edges := by
    rw [← Walk.edges_mapLe_eq_edges (G.deleteEdges_le F), hmap]
    exact heC
  have hlen' : C'.length = C.length := by
    rw [← Walk.length_mapLe (G.deleteEdges_le F), hmap]
  have hle := edgeGirth_le_length hC' heC'
  rwa [hlen', hlen] at hle

/-- Every edge of a finite graph `G` has edge-girth at most `maxSeq (edgeGirthSeq G)`. -/
lemma edgeGirth_le_maxSeq [Fintype V] {e : Sym2 V} (he : e ∈ G.edgeSet) :
    edgeGirth G e ≤ maxSeq (edgeGirthSeq G) := by
  classical
  have : Fintype G.edgeSet := Fintype.ofFinite _
  refine le_maxSeq ?_
  rw [edgeGirthSeq_eq_map G, Multiset.mem_map]
  exact ⟨e, mem_edgeFinset.mpr he, rfl⟩

/-- Every realizing cycle of an edge outside `E_max` is disjoint from `E_max`
(`prop:remove-girth`). -/
theorem realizing_cycle_disjoint_max_edges [Fintype V] {e : Sym2 V}
    (he : e ∈ G.edgeSet)
    (he_not : e ∉ {e' : Sym2 V | e' ∈ G.edgeSet ∧ edgeGirth G e' = maxSeq (edgeGirthSeq G)})
    {u : V} {C : G.Walk u u} (hC : C.IsCycle)
    (hlen : (C.length : ℕ∞) = edgeGirth G e) :
    ∀ f ∈ C.edges,
      f ∉ {e' : Sym2 V | e' ∈ G.edgeSet ∧ edgeGirth G e' = maxSeq (edgeGirthSeq G)} := by
  have hlt : edgeGirth G e < maxSeq (edgeGirthSeq G) := by
    refine lt_of_le_of_ne (edgeGirth_le_maxSeq he) ?_
    intro heq
    exact he_not ⟨he, heq⟩
  intro f hf hf_mem
  have hle : edgeGirth G f ≤ (C.length : ℕ∞) := edgeGirth_le_length hC hf
  rw [hlen] at hle
  have hf_lt : edgeGirth G f < maxSeq (edgeGirthSeq G) := lt_of_le_of_lt hle hlt
  exact hf_lt.ne hf_mem.2

/-- Deleting any edges of maximum edge-girth preserves the edge-girth of every edge `e ∈ E(G)`
with `edgeGirth G e < maxSeq (edgeGirthSeq G)` (`prop:remove-girth`). -/
theorem edgeGirth_deleteEdges_eq_of_lt_maxSeq [Fintype V] {F : Set (Sym2 V)}
    (hF : ∀ f ∈ F, edgeGirth G f = maxSeq (edgeGirthSeq G))
    {e : Sym2 V} (hlt : edgeGirth G e < maxSeq (edgeGirthSeq G)) :
    edgeGirth (G.deleteEdges F) e = edgeGirth G e := by
  have hne_top : edgeGirth G e ≠ ⊤ := hlt.ne_top
  obtain ⟨u, C, hC, heC, hlen⟩ := exists_isCycle_edgeGirth_eq hne_top
  have hdisj : ∀ f ∈ C.edges, f ∉ F := by
    intro f hf hfF
    have hle : edgeGirth G f ≤ (C.length : ℕ∞) := edgeGirth_le_length hC hf
    rw [hlen, hF f hfF] at hle
    exact (not_le_of_gt hlt) hle
  exact edgeGirth_deleteEdges_eq_of_disjoint ⟨u, C, hC, heC, hlen, hdisj⟩

/-- Subset form (`prop:remove-girth`): deleting `F ⊆ E_max` preserves the edge-girth of every
edge in `E(G) \ E_max`. -/
theorem edgeGirth_deleteEdges_eq_of_subset_maxEdges [Fintype V]
    {F : Set (Sym2 V)}
    (hF : F ⊆ {e' : Sym2 V | e' ∈ G.edgeSet ∧ edgeGirth G e' = maxSeq (edgeGirthSeq G)})
    {e : Sym2 V} (he : e ∈ G.edgeSet)
    (he_not : e ∉ {e' : Sym2 V | e' ∈ G.edgeSet ∧ edgeGirth G e' = maxSeq (edgeGirthSeq G)}) :
    edgeGirth (G.deleteEdges F) e = edgeGirth G e := by
  have hlt : edgeGirth G e < maxSeq (edgeGirthSeq G) := by
    refine lt_of_le_of_ne (edgeGirth_le_maxSeq he) ?_
    intro heq
    exact he_not ⟨he, heq⟩
  exact edgeGirth_deleteEdges_eq_of_lt_maxSeq (fun f hf => (hF hf).2) hlt

end EdgeRemovalGirth

/-! ### 2. Connected-component decomposition of `edgeGirthSeq` and distances -/

section ConnectedComponentDecomp

private lemma walk_mem_supp_of_start {V : Type*} {H : SimpleGraph V}
    (c : H.ConnectedComponent) {u v : V} (hu : u ∈ c.supp) (w : H.Walk u v) :
    ∀ z ∈ w.support, z ∈ c.supp := by
  induction w with
  | nil =>
    intro z hz
    simp only [Walk.support_nil, List.mem_singleton] at hz
    rwa [hz]
  | @cons a b d hadj w' ih =>
    intro z hz
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact hu
    · exact ih (c.mem_supp_of_adj_mem_supp hu hadj) z hz'

/-- Edge-girth of an edge in a connected component equals its edge-girth in the ambient graph. -/
theorem edgeGirth_connectedComponent_toSimpleGraph {V : Type*} {H : SimpleGraph V}
    (c : H.ConnectedComponent) (e : Sym2 c.supp) :
    edgeGirth c.toSimpleGraph e = edgeGirth H (Sym2.map Subtype.val e) := by
  classical
  refine le_antisymm ?_ ?_
  · rw [le_edgeGirth_iff]
    intro u w hw he
    induction e using Sym2.ind with
    | _ a b =>
      have he' : s(a.1, b.1) ∈ w.edges := by simpa using he
      have ha_supp : a.1 ∈ w.support := w.fst_mem_support_of_mem_edges he'
      have hu_reach : H.Reachable u a.1 := (w.takeUntil a.1 ha_supp).reachable
      have hu_c : u ∈ c.supp := by
        rw [ConnectedComponent.mem_supp_iff]
        have ha_c : H.connectedComponentMk a.1 = c :=
          (ConnectedComponent.mem_supp_iff c a.1).mp a.2
        exact (ConnectedComponent.sound hu_reach).trans ha_c
      have hw_supp : ∀ z ∈ w.support, z ∈ c.supp := walk_mem_supp_of_start c hu_c w
      let w' : c.toSimpleGraph.Walk ⟨u, hu_c⟩ ⟨u, hu_c⟩ := w.induce c.supp hw_supp
      have hmap : w'.map c.toSimpleGraph_hom = w := Walk.map_induce w hw_supp
      have hw' : w'.IsCycle := by
        rw [← Walk.isCycle_map_iff_of_injective (f := c.toSimpleGraph_hom) Subtype.val_injective,
          hmap]
        exact hw
      have hew' : s(a, b) ∈ w'.edges := by
        have hmem :
            Sym2.map c.toSimpleGraph_hom s(a, b) ∈ (w'.map c.toSimpleGraph_hom).edges := by
          rw [hmap]
          simpa [ConnectedComponent.toSimpleGraph_hom_apply] using he'
        rw [Walk.edges_map] at hmem
        obtain ⟨e₀, he₀, heq⟩ := List.mem_map.1 hmem
        have hinj : Function.Injective (Sym2.map c.toSimpleGraph_hom) :=
          Sym2.map.injective Subtype.val_injective
        rw [hinj heq] at he₀
        exact he₀
      have hle := edgeGirth_le_length hw' hew'
      have hlen : w'.length = w.length := by
        rw [← Walk.length_map c.toSimpleGraph_hom w']
        exact congrArg Walk.length hmap
      rwa [hlen] at hle
  · rw [le_edgeGirth_iff]
    intro u w hw he
    have hmap : (w.map c.toSimpleGraph_hom).IsCycle := hw.map Subtype.val_injective
    have he' : Sym2.map Subtype.val e ∈ (w.map c.toSimpleGraph_hom).edges := by
      rw [Walk.edges_map]
      exact List.mem_map_of_mem he
    have hle := edgeGirth_le_length hmap he'
    simpa [Walk.length_map] using hle

/-- The edge-girth sequence of a finite graph is the multiset sum of the edge-girth sequences of
its connected components. -/
theorem edgeGirthSeq_eq_sum_connectedComponent {V : Type*} [Fintype V] (H : SimpleGraph V)
    [Fintype H.ConnectedComponent] [∀ c : H.ConnectedComponent, Fintype c.supp] :
    edgeGirthSeq H = ∑ c : H.ConnectedComponent, edgeGirthSeq c.toSimpleGraph := by
  classical
  have : Fintype H.edgeSet := Fintype.ofFinite _
  have : ∀ c : H.ConnectedComponent, Fintype c.toSimpleGraph.edgeSet :=
    fun _ => Fintype.ofFinite _
  rw [edgeGirthSeq_eq_map H]
  have hcomp_eq : ∀ c : H.ConnectedComponent,
      edgeGirthSeq c.toSimpleGraph =
        (Finset.univ : Finset c.toSimpleGraph.edgeSet).val.map
          (fun e => edgeGirth H (Sym2.map Subtype.val e.1)) := by
    intro c
    rw [edgeGirthSeq_eq_map c.toSimpleGraph]
    have himg : c.toSimpleGraph.edgeFinset =
        (Finset.univ : Finset c.toSimpleGraph.edgeSet).map (Function.Embedding.subtype _) := by
      ext e
      simp
    rw [himg, Finset.map_val, Multiset.map_map]
    refine Multiset.map_congr rfl fun e _ => ?_
    exact edgeGirth_connectedComponent_toSimpleGraph c e.1
  have hsum_sigma : ∀ s : Finset H.ConnectedComponent,
      ∑ c ∈ s, (Finset.univ : Finset c.toSimpleGraph.edgeSet).val.map
          (fun e => edgeGirth H (Sym2.map Subtype.val e.1)) =
        (s.sigma (fun _ => (Finset.univ : Finset _))).val.map
          (fun p : Σ c : H.ConnectedComponent, c.toSimpleGraph.edgeSet =>
            edgeGirth H (Sym2.map Subtype.val p.2.1)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert c s hc ih =>
      let emb : c.toSimpleGraph.edgeSet ↪
          Σ c' : H.ConnectedComponent, c'.toSimpleGraph.edgeSet :=
        ⟨fun e => ⟨c, e⟩, fun _ _ h => by cases h; rfl⟩
      have hdisj : Disjoint
          ((Finset.univ : Finset c.toSimpleGraph.edgeSet).map emb)
          (s.sigma (fun _ => (Finset.univ : Finset _))) := by
        rw [Finset.disjoint_left]
        rintro ⟨c', e'⟩ h1 h2
        rw [Finset.mem_map] at h1
        obtain ⟨_, _, h1'⟩ := h1
        rw [Finset.mem_sigma] at h2
        have hcc : c = c' := congrArg Sigma.fst h1'
        exact hc (hcc ▸ h2.1)
      have hsig : (insert c s).sigma (fun _ => (Finset.univ : Finset _)) =
          ((Finset.univ : Finset c.toSimpleGraph.edgeSet).map emb) ∪
            (s.sigma (fun _ => (Finset.univ : Finset _))) := by
        ext ⟨c', e'⟩
        simp only [Finset.mem_sigma, Finset.mem_insert, Finset.mem_univ, and_true,
          Finset.mem_union, Finset.mem_map, emb]
        constructor
        · rintro (rfl | hc')
          · exact .inl ⟨e', trivial, rfl⟩
          · exact .inr hc'
        · rintro (⟨e'', _, heq⟩ | hc')
          · cases heq; exact .inl rfl
          · exact .inr hc'
      rw [Finset.sum_insert hc, ih, hsig,
        ← Finset.disjUnion_eq_union _ _ hdisj, Finset.disjUnion_val, Multiset.map_add,
        Finset.map_val, Multiset.map_map]
      congr 1
  rw [Finset.sum_congr rfl (fun c _ => hcomp_eq c), hsum_sigma Finset.univ,
    Finset.univ_sigma_univ]
  let φ := H.edgeSetEquivSigmaConnectedComponent
  have hmap_univ : (Finset.univ : Finset (Σ c : H.ConnectedComponent, c.toSimpleGraph.edgeSet)) =
      (Finset.univ : Finset H.edgeSet).map φ.toEmbedding :=
    (Finset.map_univ_equiv φ).symm
  have hH_edges : H.edgeFinset =
      (Finset.univ : Finset H.edgeSet).map (Function.Embedding.subtype _) := by
    ext e
    simp
  rw [hmap_univ, hH_edges, Finset.map_val, Finset.map_val, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun e _ => ?_
  have hback : Sym2.map Subtype.val (φ e).2.1 = e.1 := by
    have hsym : (φ.symm (φ e)).1 = e.1 := congrArg Subtype.val (φ.symm_apply_apply e)
    exact hsym
  simp only [Function.comp_apply, Equiv.coe_toEmbedding, Function.Embedding.coe_subtype, hback]

/-- Shortest-path distance in a connected component equals distance in the ambient graph. -/
theorem connectedComponent_toSimpleGraph_dist {V : Type*} {H : SimpleGraph V}
    (c : H.ConnectedComponent) (x y : c.supp) :
    c.toSimpleGraph.dist x y = H.dist x.1 y.1 := by
  refine le_antisymm ?_ ?_
  · have hreach : H.Reachable x.1 y.1 := c.reachable_of_mem_supp x.2 y.2
    obtain ⟨q, _, hqlen⟩ := hreach.exists_path_of_dist
    have hq_supp : ∀ z ∈ q.support, z ∈ c.supp := walk_mem_supp_of_start c x.2 q
    let q' : c.toSimpleGraph.Walk x y := q.induce c.supp hq_supp
    have hmap : q'.map c.toSimpleGraph_hom = q := Walk.map_induce q hq_supp
    have hq'len : q'.length = q.length := by
      rw [← Walk.length_map c.toSimpleGraph_hom q']
      exact congrArg Walk.length hmap
    exact hqlen ▸ hq'len ▸ dist_le q'
  · obtain ⟨p, _, hplen⟩ := c.connected_toSimpleGraph.exists_path_of_dist x y
    have hmap := dist_le (p.map c.toSimpleGraph_hom)
    change H.dist x.1 y.1 ≤ (p.map c.toSimpleGraph_hom).length at hmap
    rw [Walk.length_map, hplen] at hmap
    exact hmap

end ConnectedComponentDecomp

/-! ### 3. Inductive chain and tail rejoining via `identifyGraph` -/

section ChainRejoining

universe u

/-- A segment through a connected component `comp` of `H`, entering at `entry` and exiting at
`exit`. -/
@[ext]
structure ChainStep {V : Type u} (H : SimpleGraph V) where
  /-- The connected component traversed by this segment. -/
  comp : H.ConnectedComponent
  /-- Entry vertex inside `comp`. -/
  entry : comp.supp
  /-- Exit vertex inside `comp`. -/
  exit : comp.supp

/-- Accumulator graph built by iteratively identifying connected components of `H`, tracking the
initial entry vertex `startVert` and current exit vertex `endVert`. -/
structure ChainAcc {V : Type u} (H : SimpleGraph V) where
  /-- Underlying vertex type of the glued graph. -/
  Vert : Type u
  /-- Finiteness witness on `Vert`. -/
  [fintypeVert : Fintype Vert]
  /-- Glued simple graph on `Vert`. -/
  graph : SimpleGraph Vert
  /-- Initial entry vertex. -/
  startVert : Vert
  /-- Current exit vertex. -/
  endVert : Vert

/-- `Fintype` instance on `acc.Vert` extracted from `ChainAcc.fintypeVert`. -/
noncomputable instance instFintypeChainAccVert {V : Type u} {H : SimpleGraph V}
    (acc : ChainAcc H) : Fintype acc.Vert :=
  acc.fintypeVert

private noncomputable def ChainAcc.singleton {V : Type u} (H : SimpleGraph V) : ChainAcc H where
  Vert := PUnit.{u + 1}
  fintypeVert := inferInstance
  graph := ⊥
  startVert := PUnit.unit
  endVert := PUnit.unit

/-- Start a `ChainAcc` from a single component segment. -/
noncomputable def ChainAcc.ofStep {V : Type u} [Finite V] {H : SimpleGraph V}
    (s : ChainStep H) : ChainAcc H where
  Vert := s.comp.supp
  fintypeVert := by classical exact Fintype.ofFinite _
  graph := s.comp.toSimpleGraph
  startVert := s.entry
  endVert := s.exit

/-- Extend a `ChainAcc` by identifying `acc.endVert` with `s.entry`. -/
noncomputable def ChainAcc.appendStep {V : Type u} [Finite V] {H : SimpleGraph V}
    (acc : ChainAcc H) (s : ChainStep H) : ChainAcc H where
  Vert := IdentifyVert acc.Vert s.comp.supp s.entry
  fintypeVert := by
    classical
    exact @instFintypeSum _ _ acc.fintypeVert (@Subtype.fintype _ _ (Classical.decPred _)
      (Fintype.ofFinite _))
  graph := identifyGraph acc.graph s.comp.toSimpleGraph acc.endVert s.entry
  startVert := Sum.inl acc.startVert
  endVert := by classical exact identifyInr acc.endVert s.entry s.exit

/-- Attach a tail component `t` at `acc.startVert`, keeping `startVert` and `endVert` fixed. -/
noncomputable def ChainAcc.attachTail {V : Type u} [Finite V] {H : SimpleGraph V}
    (acc : ChainAcc H) (t : Σ c : H.ConnectedComponent, c.supp) : ChainAcc H where
  Vert := IdentifyVert acc.Vert t.1.supp t.2
  fintypeVert := by
    classical
    exact @instFintypeSum _ _ acc.fintypeVert (@Subtype.fintype _ _ (Classical.decPred _)
      (Fintype.ofFinite _))
  graph := identifyGraph acc.graph t.1.toSimpleGraph acc.startVert t.2
  startVert := Sum.inl acc.startVert
  endVert := Sum.inl acc.endVert

private lemma edgeGirthSeq_congr_fintype {V : Type*} (i₁ i₂ : Fintype V) (G : SimpleGraph V) :
    @edgeGirthSeq V i₁ G = @edgeGirthSeq V i₂ G := by
  cases Subsingleton.elim i₁ i₂
  rfl

lemma ChainAcc.ofStep_connected {V : Type u} [Finite V] {H : SimpleGraph V} (s : ChainStep H) :
    (ChainAcc.ofStep s).graph.Connected :=
  ConnectedComponent.connected_toSimpleGraph s.comp

lemma ChainAcc.appendStep_connected {V : Type u} [Finite V] {H : SimpleGraph V}
    {acc : ChainAcc H} (hacc : acc.graph.Connected) (s : ChainStep H) :
    (acc.appendStep s).graph.Connected :=
  identifyGraph_connected hacc (ConnectedComponent.connected_toSimpleGraph s.comp)

lemma ChainAcc.attachTail_connected {V : Type u} [Finite V] {H : SimpleGraph V}
    {acc : ChainAcc H} (hacc : acc.graph.Connected)
    (t : Σ c : H.ConnectedComponent, c.supp) :
    (acc.attachTail t).graph.Connected :=
  identifyGraph_connected hacc (ConnectedComponent.connected_toSimpleGraph t.1)

lemma ChainAcc.ofStep_edgeGirthSeq {V : Type u} [Finite V] {H : SimpleGraph V}
    (s : ChainStep H) [Fintype s.comp.supp] :
    edgeGirthSeq (ChainAcc.ofStep s).graph = edgeGirthSeq s.comp.toSimpleGraph := by
  dsimp [ChainAcc.ofStep]
  exact edgeGirthSeq_congr_fintype _ _ _

lemma ChainAcc.appendStep_edgeGirthSeq {V : Type u} [Finite V] {H : SimpleGraph V}
    (acc : ChainAcc H) (s : ChainStep H) [Fintype s.comp.supp] :
    edgeGirthSeq (acc.appendStep s).graph =
      edgeGirthSeq acc.graph + edgeGirthSeq s.comp.toSimpleGraph := by
  classical
  dsimp [ChainAcc.appendStep]
  rw [← edgeGirthSeq_identifyGraph (G₁ := acc.graph) (G₂ := s.comp.toSimpleGraph)
    (v₁ := acc.endVert) (v₂ := s.entry)]
  exact edgeGirthSeq_congr_fintype _ _ _

lemma ChainAcc.attachTail_edgeGirthSeq {V : Type u} [Finite V] {H : SimpleGraph V}
    (acc : ChainAcc H) (t : Σ c : H.ConnectedComponent, c.supp) [Fintype t.1.supp] :
    edgeGirthSeq (acc.attachTail t).graph =
      edgeGirthSeq acc.graph + edgeGirthSeq t.1.toSimpleGraph := by
  classical
  dsimp [ChainAcc.attachTail]
  rw [← edgeGirthSeq_identifyGraph (G₁ := acc.graph) (G₂ := t.1.toSimpleGraph)
    (v₁ := acc.startVert) (v₂ := t.2)]
  exact edgeGirthSeq_congr_fintype _ _ _

lemma ChainAcc.ofStep_dist {V : Type u} [Finite V] {H : SimpleGraph V} (s : ChainStep H) :
    (ChainAcc.ofStep s).graph.dist (ChainAcc.ofStep s).startVert (ChainAcc.ofStep s).endVert =
      s.comp.toSimpleGraph.dist s.entry s.exit := by
  rfl

lemma ChainAcc.appendStep_dist {V : Type u} [Finite V] {H : SimpleGraph V}
    {acc : ChainAcc H} (hacc : acc.graph.Connected) (s : ChainStep H) :
    (acc.appendStep s).graph.dist (acc.appendStep s).startVert (acc.appendStep s).endVert =
      acc.graph.dist acc.startVert acc.endVert + s.comp.toSimpleGraph.dist s.entry s.exit := by
  classical
  dsimp [ChainAcc.appendStep]
  convert dist_identifyGraph_inl_inr (G₁ := acc.graph) (G₂ := s.comp.toSimpleGraph)
    (v₁ := acc.endVert) (v₂ := s.entry) hacc (ConnectedComponent.connected_toSimpleGraph s.comp)
    acc.startVert s.exit

lemma ChainAcc.attachTail_dist {V : Type u} [Finite V] {H : SimpleGraph V}
    {acc : ChainAcc H} (hacc : acc.graph.Connected)
    (t : Σ c : H.ConnectedComponent, c.supp) :
    (acc.attachTail t).graph.dist (acc.attachTail t).startVert (acc.attachTail t).endVert =
      acc.graph.dist acc.startVert acc.endVert := by
  exact dist_identifyGraph_inl (G₁ := acc.graph) (G₂ := t.1.toSimpleGraph)
    (v₁ := acc.startVert) (v₂ := t.2) hacc acc.startVert acc.endVert

/-- Glue a non-empty list `chain` of component segments end-to-end (`acc.endVert` to
`step.entry`), then attach all remaining components `tail` at `acc.startVert` via
`identifyGraph`. -/
noncomputable def rejoinChain {V : Type u} [Finite V] {H : SimpleGraph V}
    (chain : List (ChainStep H)) (tail : List (Σ c : H.ConnectedComponent, c.supp)) :
    ChainAcc H :=
  match chain with
  | [] => ChainAcc.singleton H
  | s₀ :: steps =>
      tail.foldl ChainAcc.attachTail (steps.foldl ChainAcc.appendStep (ChainAcc.ofStep s₀))

lemma rejoinChain_cons {V : Type u} [Finite V] {H : SimpleGraph V}
    (s₀ : ChainStep H) (steps : List (ChainStep H))
    (tail : List (Σ c : H.ConnectedComponent, c.supp)) :
    rejoinChain (s₀ :: steps) tail =
      tail.foldl ChainAcc.attachTail (steps.foldl ChainAcc.appendStep (ChainAcc.ofStep s₀)) := by
  rfl

private lemma foldl_appendStep_connected {V : Type u} [Finite V] {H : SimpleGraph V}
    (steps : List (ChainStep H)) (acc : ChainAcc H) (hacc : acc.graph.Connected) :
    (steps.foldl ChainAcc.appendStep acc).graph.Connected := by
  induction steps generalizing acc with
  | nil => exact hacc
  | cons s steps ih => exact ih (acc.appendStep s) (ChainAcc.appendStep_connected hacc s)

private lemma foldl_attachTail_connected {V : Type u} [Finite V] {H : SimpleGraph V}
    (tail : List (Σ c : H.ConnectedComponent, c.supp)) (acc : ChainAcc H)
    (hacc : acc.graph.Connected) :
    (tail.foldl ChainAcc.attachTail acc).graph.Connected := by
  induction tail generalizing acc with
  | nil => exact hacc
  | cons t tail ih => exact ih (acc.attachTail t) (ChainAcc.attachTail_connected hacc t)

/-- Rejoining a non-empty chain of component segments and tail components produces a connected
graph. -/
theorem rejoinChain_connected {V : Type*} [Finite V] {H : SimpleGraph V}
    {chain : List (ChainStep H)} (hchain : chain ≠ [])
    (tail : List (Σ c : H.ConnectedComponent, c.supp)) :
    (rejoinChain chain tail).graph.Connected := by
  cases chain with
  | nil => exact absurd rfl hchain
  | cons s₀ steps =>
    rw [rejoinChain_cons]
    refine foldl_attachTail_connected tail _ ?_
    exact foldl_appendStep_connected steps _ (ChainAcc.ofStep_connected s₀)

private lemma foldl_appendStep_edgeGirthSeq {V : Type u} [Finite V] {H : SimpleGraph V}
    [∀ c : H.ConnectedComponent, Fintype c.supp]
    (steps : List (ChainStep H)) (acc : ChainAcc H) :
    edgeGirthSeq (steps.foldl ChainAcc.appendStep acc).graph =
      edgeGirthSeq acc.graph + (steps.map fun s => edgeGirthSeq s.comp.toSimpleGraph).sum := by
  induction steps generalizing acc with
  | nil =>
    rw [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
  | cons s steps ih =>
    rw [List.foldl_cons, ih (acc.appendStep s), List.map_cons, List.sum_cons,
      ChainAcc.appendStep_edgeGirthSeq, add_assoc]

private lemma foldl_attachTail_edgeGirthSeq {V : Type u} [Finite V] {H : SimpleGraph V}
    [∀ c : H.ConnectedComponent, Fintype c.supp]
    (tail : List (Σ c : H.ConnectedComponent, c.supp)) (acc : ChainAcc H) :
    edgeGirthSeq (tail.foldl ChainAcc.attachTail acc).graph =
      edgeGirthSeq acc.graph + (tail.map fun t => edgeGirthSeq t.1.toSimpleGraph).sum := by
  induction tail generalizing acc with
  | nil =>
    rw [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
  | cons t tail ih =>
    rw [List.foldl_cons, ih (acc.attachTail t), List.map_cons, List.sum_cons,
      ChainAcc.attachTail_edgeGirthSeq, add_assoc]

/-- Rejoining every connected component once (without duplicates, as lists) preserves the
edge-girth sequence of `H`. -/
theorem rejoinChain_edgeGirthSeq_of_nodup {V : Type*} [Fintype V] {H : SimpleGraph V}
    {chain : List (ChainStep H)} (hchain : chain ≠ [])
    {tail : List (Σ c : H.ConnectedComponent, c.supp)}
    (hnodup : (chain.map ChainStep.comp ++ tail.map Sigma.fst).Nodup)
    (hmem : ∀ c : H.ConnectedComponent, c ∈ chain.map ChainStep.comp ++ tail.map Sigma.fst) :
    edgeGirthSeq (rejoinChain chain tail).graph = edgeGirthSeq H := by
  classical
  have : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have : ∀ c : H.ConnectedComponent, Fintype c.supp := fun _ => Fintype.ofFinite _
  cases chain with
  | nil => exact absurd rfl hchain
  | cons s₀ steps =>
    rw [rejoinChain_cons, foldl_attachTail_edgeGirthSeq, foldl_appendStep_edgeGirthSeq,
      ChainAcc.ofStep_edgeGirthSeq]
    let f : H.ConnectedComponent → Multiset ℕ∞ := fun c => edgeGirthSeq c.toSimpleGraph
    have hsum_eq :
        f s₀.comp + (steps.map (fun s => f s.comp)).sum + (tail.map (fun t => f t.1)).sum =
          (((s₀ :: steps).map ChainStep.comp ++ tail.map Sigma.fst).map f).sum := by
      simp [List.map_append, List.sum_append, Function.comp_def, add_assoc]
    change f s₀.comp + (steps.map (fun s => f s.comp)).sum + (tail.map (fun t => f t.1)).sum = _
    rw [hsum_eq]
    have hperm : ((s₀ :: steps).map ChainStep.comp ++ tail.map Sigma.fst).Perm
        (Finset.univ : Finset H.ConnectedComponent).toList := by
      refine (List.perm_ext_iff_of_nodup hnodup (Finset.nodup_toList _)).mpr ?_
      intro c
      rw [Finset.mem_toList]
      exact ⟨fun _ => Finset.mem_univ c, fun _ => hmem c⟩
    rw [(hperm.map f).sum_eq, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    change ∑ c : H.ConnectedComponent, edgeGirthSeq c.toSimpleGraph = edgeGirthSeq H
    exact (edgeGirthSeq_eq_sum_connectedComponent H).symm

/-- Rejoining every connected component once (`Perm` of `Finset.univ.toList`) preserves the
edge-girth sequence of `H`. -/
theorem rejoinChain_edgeGirthSeq {V : Type*} [Fintype V] {H : SimpleGraph V}
    [Fintype H.ConnectedComponent]
    {chain : List (ChainStep H)} (hchain : chain ≠ [])
    {tail : List (Σ c : H.ConnectedComponent, c.supp)}
    (hperm : (chain.map ChainStep.comp ++ tail.map Sigma.fst).Perm
      (Finset.univ : Finset H.ConnectedComponent).toList) :
    edgeGirthSeq (rejoinChain chain tail).graph = edgeGirthSeq H :=
  rejoinChain_edgeGirthSeq_of_nodup hchain
    (hperm.nodup_iff.mpr (Finset.nodup_toList _))
    (fun c => hperm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ c)))

private lemma foldl_appendStep_dist {V : Type u} [Finite V] {H : SimpleGraph V}
    (steps : List (ChainStep H)) (acc : ChainAcc H) (hacc : acc.graph.Connected) :
    (steps.foldl ChainAcc.appendStep acc).graph.dist
        (steps.foldl ChainAcc.appendStep acc).startVert
        (steps.foldl ChainAcc.appendStep acc).endVert =
      acc.graph.dist acc.startVert acc.endVert +
        (steps.map fun s => s.comp.toSimpleGraph.dist s.entry s.exit).sum := by
  induction steps generalizing acc with
  | nil => simp
  | cons s steps ih =>
    have hconn' : (acc.appendStep s).graph.Connected := ChainAcc.appendStep_connected hacc s
    rw [List.foldl_cons, ih (acc.appendStep s) hconn', List.map_cons, List.sum_cons,
      ChainAcc.appendStep_dist hacc s, add_assoc]

private lemma foldl_attachTail_dist {V : Type u} [Finite V] {H : SimpleGraph V}
    (tail : List (Σ c : H.ConnectedComponent, c.supp)) (acc : ChainAcc H)
    (hacc : acc.graph.Connected) :
    (tail.foldl ChainAcc.attachTail acc).graph.dist
        (tail.foldl ChainAcc.attachTail acc).startVert
        (tail.foldl ChainAcc.attachTail acc).endVert =
      acc.graph.dist acc.startVert acc.endVert := by
  induction tail generalizing acc with
  | nil => rfl
  | cons t tail ih =>
    have hconn' : (acc.attachTail t).graph.Connected := ChainAcc.attachTail_connected hacc t
    rw [List.foldl_cons, ih (acc.attachTail t) hconn', ChainAcc.attachTail_dist hacc t]

/-- Along `rejoinChain`, the distance from `startVert` to `endVert` equals the sum of the
component-graph distances along the chain segments. -/
theorem rejoinChain_dist_eq {V : Type*} [Finite V] {H : SimpleGraph V}
    {chain : List (ChainStep H)} (hchain : chain ≠ [])
    (tail : List (Σ c : H.ConnectedComponent, c.supp)) :
    (rejoinChain chain tail).graph.dist
        (rejoinChain chain tail).startVert (rejoinChain chain tail).endVert =
      (chain.map fun s => s.comp.toSimpleGraph.dist s.entry s.exit).sum := by
  cases chain with
  | nil => exact absurd rfl hchain
  | cons s₀ steps =>
    have hconn₀ : (ChainAcc.ofStep s₀).graph.Connected := ChainAcc.ofStep_connected s₀
    have hconn_steps : (steps.foldl ChainAcc.appendStep (ChainAcc.ofStep s₀)).graph.Connected :=
      foldl_appendStep_connected steps _ hconn₀
    rw [rejoinChain_cons, foldl_attachTail_dist tail _ hconn_steps,
      foldl_appendStep_dist steps _ hconn₀, ChainAcc.ofStep_dist]
    rfl

/-- Ambient-graph distance version of `rejoinChain_dist_eq`. -/
theorem rejoinChain_dist_eq_H {V : Type*} [Finite V] {H : SimpleGraph V}
    {chain : List (ChainStep H)} (hchain : chain ≠ [])
    (tail : List (Σ c : H.ConnectedComponent, c.supp)) :
    (rejoinChain chain tail).graph.dist
        (rejoinChain chain tail).startVert (rejoinChain chain tail).endVert =
      (chain.map fun s => H.dist s.entry.1 s.exit.1).sum := by
  rw [rejoinChain_dist_eq hchain tail]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  exact connectedComponent_toSimpleGraph_dist s.comp s.entry s.exit

end ChainRejoining

/-! ### 4. Arbitrary component rejoining (`def:edge-removal`) and realizability -/

section RejoinGraph

universe u

private noncomputable def rejoinGraphStep {V : Type u} [Nonempty V] (H : SimpleGraph V) :
    ChainStep H := by
  classical
  let v₀ : V := Classical.arbitrary V
  exact ⟨H.connectedComponentMk v₀, ⟨v₀, rfl⟩, ⟨v₀, rfl⟩⟩

private noncomputable def rejoinGraphList {V : Type u} [Fintype V] (H : SimpleGraph V) :
    List H.ConnectedComponent :=
  @Finset.toList _ (@Finset.univ _ (Fintype.ofFinite _))

private lemma rejoinGraphList_nodup {V : Type u} [Fintype V] (H : SimpleGraph V) :
    (rejoinGraphList H).Nodup :=
  @Finset.nodup_toList _ (@Finset.univ _ (Fintype.ofFinite _))

private lemma mem_rejoinGraphList {V : Type u} [Fintype V] (H : SimpleGraph V)
    (c : H.ConnectedComponent) : c ∈ rejoinGraphList H :=
  (@Finset.mem_toList H.ConnectedComponent c
    (@Finset.univ H.ConnectedComponent (Fintype.ofFinite _))).mpr
    (@Finset.mem_univ _ (Fintype.ofFinite _) c)

private noncomputable def rejoinGraphTail {V : Type u} [Nonempty V] [Fintype V]
    (H : SimpleGraph V) :
    List (Σ c : H.ConnectedComponent, c.supp) :=
  (@List.filter _ (fun c => @decide (c ≠ (rejoinGraphStep H).comp)
      (@instDecidableNot _ (Classical.decEq H.ConnectedComponent c (rejoinGraphStep H).comp)))
      (rejoinGraphList H)).map
    fun c => ⟨c, ⟨c.out, c.out_eq⟩⟩

private lemma rejoinGraphTail_map_fst {V : Type u} [Nonempty V] [Fintype V]
    (H : SimpleGraph V) :
    (rejoinGraphTail H).map Sigma.fst =
      @List.filter _ (fun c => @decide (c ≠ (rejoinGraphStep H).comp)
        (@instDecidableNot _ (Classical.decEq H.ConnectedComponent c (rejoinGraphStep H).comp)))
        (rejoinGraphList H) := by
  unfold rejoinGraphTail
  rw [List.map_map]
  simp [Function.comp_def]

/-- Canonical chain-rejoining accumulator for a nonempty finite graph `H` (`def:edge-removal`). -/
noncomputable def rejoinGraphAcc {V : Type u} [Nonempty V] [Fintype V] (H : SimpleGraph V) :
    ChainAcc H :=
  rejoinChain [rejoinGraphStep H] (rejoinGraphTail H)

/-- Vertex type of `rejoinGraph H`. -/
abbrev RejoinVert {V : Type u} [Nonempty V] [Fintype V] (H : SimpleGraph V) : Type u :=
  (rejoinGraphAcc H).Vert

/-- Connected graph obtained by arbitrarily rejoining the connected components of `H` via
vertex identifications (`def:edge-removal`). -/
noncomputable def rejoinGraph {V : Type u} [Nonempty V] [Fintype V] (H : SimpleGraph V) :
    SimpleGraph (RejoinVert H) :=
  (rejoinGraphAcc H).graph

lemma rejoinGraph_def {V : Type u} [Nonempty V] [Fintype V] (H : SimpleGraph V) :
    rejoinGraph H = (rejoinGraphAcc H).graph := by
  rfl

/-- `rejoinGraph H` is connected (`def:edge-removal`). -/
theorem rejoinGraph_connected {V : Type*} [Nonempty V] [Fintype V] (H : SimpleGraph V) :
    (rejoinGraph H).Connected := by
  rw [rejoinGraph_def]
  unfold rejoinGraphAcc
  exact rejoinChain_connected (List.cons_ne_nil _ _) _

/-- Rejoining connected components preserves the edge-girth sequence (`prop:remove-girth`). -/
theorem edgeGirthSeq_rejoinGraph {V : Type*} [Nonempty V] [Fintype V] (H : SimpleGraph V) :
    edgeGirthSeq (rejoinGraph H) = edgeGirthSeq H := by
  have hfst := rejoinGraphTail_map_fst H
  have htail_nodup : ((rejoinGraphTail H).map Sigma.fst).Nodup := by
    rw [hfst]
    exact (rejoinGraphList_nodup H).filter _
  have hnot_mem : (rejoinGraphStep H).comp ∉ (rejoinGraphTail H).map Sigma.fst := by
    rw [hfst]
    simp [List.mem_filter]
  have hmem : ∀ c : H.ConnectedComponent,
      c ∈ [rejoinGraphStep H].map ChainStep.comp ++ (rejoinGraphTail H).map Sigma.fst := by
    intro c
    rw [List.map_singleton, List.singleton_append, List.mem_cons]
    by_cases hc : c = (rejoinGraphStep H).comp
    · exact .inl hc
    · right
      rw [hfst, List.mem_filter]
      exact ⟨mem_rejoinGraphList H c,
        @decide_eq_true _ (@instDecidableNot _ (Classical.decEq _ c (rejoinGraphStep H).comp)) hc⟩
  have hnodup : ([rejoinGraphStep H].map ChainStep.comp ++
      (rejoinGraphTail H).map Sigma.fst).Nodup := by
    rw [List.map_singleton, List.singleton_append]
    exact List.nodup_cons.mpr ⟨hnot_mem, htail_nodup⟩
  have hseq := rejoinChain_edgeGirthSeq_of_nodup (H := H)
    (List.cons_ne_nil (rejoinGraphStep H) []) hnodup hmem
  refine Eq.trans ?_ hseq
  exact edgeGirthSeq_congr_fintype _ _ _

/-- Any finite graph `H` with `edgeGirthSeq H = T` witnesses `Realizable T` via `rejoinGraph`. -/
theorem realizable_of_edgeGirthSeq_eq {V : Type*} [Fintype V] {H : SimpleGraph V}
    {T : Multiset ℕ∞} (hT : edgeGirthSeq H = T) : Realizable T := by
  by_cases hne : Nonempty V
  · rw [← hT, ← edgeGirthSeq_rejoinGraph H]
    exact realizable_of_connected (rejoinGraph_connected H)
  · have hemp : IsEmpty V := not_nonempty_iff.mp hne
    have hbot : H = ⊥ := Subsingleton.elim _ _
    rw [hbot, edgeGirthSeq_bot] at hT
    rw [← hT]
    exact empty_finiteRealizable.realizable

/-- Finite-realizability version of `realizable_of_edgeGirthSeq_eq`. -/
theorem finiteRealizable_of_edgeGirthSeq_eq {V : Type*} [Fintype V] {H : SimpleGraph V}
    {T : Multiset ℕ∞} (hT : edgeGirthSeq H = T) (hfin : IsFiniteAdmissibleSeq T) :
    FiniteRealizable T :=
  ⟨realizable_of_edgeGirthSeq_eq hT, hfin⟩

/-- Removing `F` and rejoining components preserves the edge-girths of all remaining edges when
every edge of `E(G) \ F` preserves its edge-girth in `G.deleteEdges F`. -/
theorem edgeGirthSeq_rejoinGraph_deleteEdges {V : Type*} [Nonempty V] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (F : Finset (Sym2 V))
    (hpres : ∀ e ∈ G.edgeFinset \ F,
      edgeGirth (G.deleteEdges (F : Set (Sym2 V))) e = edgeGirth G e) :
    edgeGirthSeq (rejoinGraph (G.deleteEdges (F : Set (Sym2 V)))) =
      (G.edgeFinset \ F).val.map (edgeGirth G) := by
  classical
  have : Fintype (G.deleteEdges (F : Set (Sym2 V))).edgeSet := Fintype.ofFinite _
  rw [edgeGirthSeq_rejoinGraph, edgeGirthSeq_eq_map (G.deleteEdges (F : Set (Sym2 V))),
    edgeFinset_deleteEdges]
  exact Multiset.map_congr rfl fun e he => hpres e he

/-- Realizability corollary of `edgeGirthSeq_rejoinGraph_deleteEdges` (`prop:remove-girth`). -/
theorem realizable_deleteEdges_of_preserved {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (F : Finset (Sym2 V))
    (hpres : ∀ e ∈ G.edgeFinset \ F,
      edgeGirth (G.deleteEdges (F : Set (Sym2 V))) e = edgeGirth G e) :
    Realizable ((G.edgeFinset \ F).val.map (edgeGirth G)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype (G.deleteEdges (F : Set (Sym2 V))).edgeSet := Fintype.ofFinite _
  refine realizable_of_edgeGirthSeq_eq (H := G.deleteEdges (F : Set (Sym2 V))) ?_
  rw [edgeGirthSeq_eq_map (G.deleteEdges (F : Set (Sym2 V))), edgeFinset_deleteEdges]
  exact Multiset.map_congr rfl fun e he => hpres e he

/-- Deleting the set `E_max` of all maximum-edge-girth edges yields a graph whose edge-girth
sequence consists of all entries `< maxSeq (edgeGirthSeq G)` (`prop:remove-girth`(2)). -/
theorem edgeGirthSeq_deleteEdges_max {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {F : Set (Sym2 V)}
    (hF : ∀ e ∈ G.edgeSet, e ∈ F ↔ edgeGirth G e = maxSeq (edgeGirthSeq G)) :
    edgeGirthSeq (G.deleteEdges F) =
      (G.edgeFinset.filter (fun e => edgeGirth G e < maxSeq (edgeGirthSeq G))).val.map
        (edgeGirth G) := by
  classical
  have : Fintype (G.deleteEdges F).edgeSet := Fintype.ofFinite _
  rw [edgeGirthSeq_eq_map (G.deleteEdges F)]
  have hfin : (G.deleteEdges F).edgeFinset =
      G.edgeFinset.filter (fun e => edgeGirth G e < maxSeq (edgeGirthSeq G)) := by
    ext e
    simp only [mem_edgeFinset, edgeSet_deleteEdges, Set.mem_sdiff, Finset.mem_filter]
    constructor
    · rintro ⟨he, heF⟩
      refine ⟨he, lt_of_le_of_ne (edgeGirth_le_maxSeq he) ?_⟩
      exact fun heq => heF ((hF e he).mpr heq)
    · rintro ⟨he, hlt⟩
      exact ⟨he, fun heF => hlt.ne ((hF e he).1 heF)⟩
  rw [hfin]
  refine Multiset.map_congr rfl fun e he => ?_
  rw [Finset.mem_val, Finset.mem_filter, mem_edgeFinset] at he
  rw [deleteEdges_eq_inter_edgeSet F]
  refine edgeGirth_deleteEdges_eq_of_lt_maxSeq ?_ he.2
  intro f hf
  exact (hF f hf.2).1 hf.1

/-- Realizability corollary (`prop:remove-girth`): removing `E_max` realizes the subsequence of
all edge-girths strictly below `maxSeq (edgeGirthSeq G)`. -/
theorem realizable_deleteEdges_max {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    Realizable ((G.edgeFinset.filter
      (fun e => edgeGirth G e < maxSeq (edgeGirthSeq G))).val.map (edgeGirth G)) := by
  let F : Set (Sym2 V) := {e : Sym2 V | e ∈ G.edgeSet ∧ edgeGirth G e = maxSeq (edgeGirthSeq G)}
  have hF : ∀ e ∈ G.edgeSet, e ∈ F ↔ edgeGirth G e = maxSeq (edgeGirthSeq G) := by
    intro e he
    simp [F, he]
  exact realizable_of_edgeGirthSeq_eq (edgeGirthSeq_deleteEdges_max G hF)

/-- Filtering out the maximum entries of any realized edge-girth sequence yields a realizable
sequence (`prop:remove-girth`(2)). -/
theorem realizable_filter_lt_maxSeq {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Realizable ((edgeGirthSeq G).filter (fun g => g < maxSeq (edgeGirthSeq G))) := by
  classical
  have : Fintype G.edgeSet := Fintype.ofFinite _
  have hfilter : (edgeGirthSeq G).filter (fun g => g < maxSeq (edgeGirthSeq G)) =
      (G.edgeFinset.filter
        (fun e => edgeGirth G e < maxSeq (edgeGirthSeq G))).val.map (edgeGirth G) := by
    rw [edgeGirthSeq_eq_map G, Multiset.filter_map, Finset.filter_val]
    rfl
  rw [hfilter]
  exact realizable_deleteEdges_max G

end RejoinGraph

end Papers.arxiv_2607_25629
