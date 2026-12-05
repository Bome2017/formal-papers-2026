module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yaokun Feng, Hui Lei, Zijian
   Ren, "The asymptotic maximum oriented diameter of graphs", arXiv:2610.04660,
   https://arxiv.org/abs/2610.04660. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04660.IndexingTree
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge

import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity

/-!
# Fundamental-Cycle Bags, Tree Decomposition, and Bag Subgraph Properties

Formalization of Lemma `lem:cycle-bags` (`new4__2_.tex:312-366`)
for Ai, Feng, Lei, and Ren, *The asymptotic maximum oriented diameter of graphs*
(`arXiv:2610.04660`), verified under standard Lean axioms.

Given a spanning tree `T ≤ G` of a finite nontrivial graph `G` and the indexing tree `calT T` on
`T.Dart`, each dart `t : T.Dart` defines a fundamental-cycle subgraph `cycleBagSubgraph hTG hT t`
(`H_t`) consisting of `t.fst` together with all fundamental cycles `G.fundamentalCycle hTG hT hc`
whose lifted indexing path passes through `t`, and its vertex set `cycleBag hTG hT t` (`B_t`).

## Main declarations

- `Papers.arxiv_2610_04660.cycleBagSubgraph`, `Papers.arxiv_2610_04660.cycleBag`: the
  fundamental-cycle subgraph `H_t` and vertex bag `B_t` indexed by `t : T.Dart`.
- `Papers.arxiv_2610_04660.cycleBag_isTreeDecomposition`: `(calT T, cycleBag hTG hT)` is a tree
  decomposition of `G` when `G` is bridgeless.
- `Papers.arxiv_2610_04660.cycleBagSubgraph_nontrivial`,
  `Papers.arxiv_2610_04660.cycleBagSubgraph_connected`,
  `Papers.arxiv_2610_04660.cycleBagSubgraph_isEdgeConnected_two`: `H_t` is nontrivial (when `G`
  is bridgeless), connected, and bridgeless.
- `Papers.arxiv_2610_04660.cycleBagTree`, `Papers.arxiv_2610_04660.cycleBagTree_isTree`:
  `T_t = H_t ∩ T` coincides with `T.induce B_t` and is a spanning tree of `H_t`.
- `Papers.arxiv_2610_04660.cycleBagSubgraph_fundamentalCycle_mem_root_and_length_le`,
  `Papers.arxiv_2610_04660.cycleBagSubgraph_fundamentalCycle_length_le`: every fundamental cycle
  of `H_t` relative to `T_t` contains `t.fst` and matches the length of its original fundamental
  cycle in `G`.

## Source correspondence

- `lem:cycle-bags` (`new4__2_.tex:312-366`):
  `cycleBagSubgraph`, `cycleBag`, `cycleBag_isTreeDecomposition`, `cycleBagSubgraph_nontrivial`,
  `cycleBagSubgraph_connected`, `cycleBagSubgraph_isEdgeConnected_two`, `cycleBagTree`,
  `cycleBagTree_isTree`, `cycleBagSubgraph_fundamentalCycle_mem_root_and_length_le`,
  `cycleBagSubgraph_fundamentalCycle_length_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_04660

open SimpleGraph

section CycleBagDefinition

variable {V : Type*}

/-- The fundamental-cycle subgraph `H_t` associated with an indexing-tree node `t : T.Dart`: the
vertex `t.fst` together with all fundamental cycles `G.fundamentalCycle hTG hT hc` whose lifted
path in `calT T` contains `t`. -/
noncomputable def cycleBagSubgraph [Finite V] [Nontrivial V] {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) [T.LocallyFinite] (t : T.Dart) : G.Subgraph :=
  G.singletonSubgraph t.fst ⊔
    ⨆ (a : V) (b : V) (hc : (G.coTree T).Adj a b)
      (_ : t ∈ ((calT_isTree hT).uniquePath (repDart hT a) (repDart hT b)).support),
      (G.fundamentalCycle hTG hT hc).toSubgraph

/-- Definitional expansion of `cycleBagSubgraph`. -/
theorem cycleBagSubgraph_def [Finite V] [Nontrivial V] {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) [T.LocallyFinite] (t : T.Dart) :
    cycleBagSubgraph hTG hT t =
      G.singletonSubgraph t.fst ⊔
        ⨆ (a : V) (b : V) (hc : (G.coTree T).Adj a b)
          (_ : t ∈ ((calT_isTree hT).uniquePath (repDart hT a) (repDart hT b)).support),
          (G.fundamentalCycle hTG hT hc).toSubgraph := by
  rw [cycleBagSubgraph]

/-- The tail vertex `t.fst` always belongs to `cycleBagSubgraph hTG hT t`. -/
theorem fst_mem_cycleBagSubgraph [Finite V] [Nontrivial V] {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) [T.LocallyFinite] (t : T.Dart) :
    t.fst ∈ (cycleBagSubgraph hTG hT t).verts := by
  rw [cycleBagSubgraph_def]
  exact Or.inl rfl

/-- Vertex membership characterization for `cycleBagSubgraph hTG hT t`. -/
theorem mem_cycleBagSubgraph_verts_iff [Finite V] [Nontrivial V] {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) [T.LocallyFinite] (t : T.Dart) (u : V) :
    u ∈ (cycleBagSubgraph hTG hT t).verts ↔
      u = t.fst ∨
        ∃ (a b : V) (hc : (G.coTree T).Adj a b),
          t ∈ ((calT_isTree hT).uniquePath (repDart hT a) (repDart hT b)).support ∧
            u ∈ (G.fundamentalCycle hTG hT hc).support := by
  rw [cycleBagSubgraph_def, Subgraph.verts_sup, singletonSubgraph_verts,
    Subgraph.verts_iSup, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨a, ha⟩
    rw [Subgraph.verts_iSup, Set.mem_iUnion] at ha
    obtain ⟨b, hb⟩ := ha
    rw [Subgraph.verts_iSup, Set.mem_iUnion] at hb
    obtain ⟨hc, htc⟩ := hb
    rw [Subgraph.verts_iSup, Set.mem_iUnion] at htc
    obtain ⟨ht, hu⟩ := htc
    exact ⟨a, b, hc, ht, (Walk.mem_verts_toSubgraph _).mp hu⟩
  · rintro ⟨a, b, hc, ht, hu⟩
    refine ⟨a, ?_⟩
    rw [Subgraph.verts_iSup, Set.mem_iUnion]
    refine ⟨b, ?_⟩
    rw [Subgraph.verts_iSup, Set.mem_iUnion]
    refine ⟨hc, ?_⟩
    rw [Subgraph.verts_iSup, Set.mem_iUnion]
    exact ⟨ht, (Walk.mem_verts_toSubgraph _).mpr hu⟩

/-- Adjacency characterization for `cycleBagSubgraph hTG hT t`. -/
theorem cycleBagSubgraph_adj_iff [Finite V] [Nontrivial V] {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) [T.LocallyFinite] (t : T.Dart) {u v : V} :
    (cycleBagSubgraph hTG hT t).Adj u v ↔
      ∃ (a b : V) (hc : (G.coTree T).Adj a b),
        t ∈ ((calT_isTree hT).uniquePath (repDart hT a) (repDart hT b)).support ∧
          s(u, v) ∈ (G.fundamentalCycle hTG hT hc).edges := by
  rw [cycleBagSubgraph_def, Subgraph.sup_adj, singletonSubgraph_adj, Subgraph.iSup_adj]
  simp only [Pi.bot_apply, Prop.bot_eq_false, false_or]
  constructor
  · rintro ⟨a, ha⟩
    rw [Subgraph.iSup_adj] at ha
    obtain ⟨b, hb⟩ := ha
    rw [Subgraph.iSup_adj] at hb
    obtain ⟨hc, htc⟩ := hb
    rw [Subgraph.iSup_adj] at htc
    obtain ⟨ht, huv⟩ := htc
    exact ⟨a, b, hc, ht, (Walk.adj_toSubgraph_iff_mem_edges).mp huv⟩
  · rintro ⟨a, b, hc, ht, huv⟩
    refine ⟨a, ?_⟩
    rw [Subgraph.iSup_adj]
    refine ⟨b, ?_⟩
    rw [Subgraph.iSup_adj]
    refine ⟨hc, ?_⟩
    rw [Subgraph.iSup_adj]
    exact ⟨ht, (Walk.adj_toSubgraph_iff_mem_edges).mpr huv⟩

/-- Any fundamental cycle whose lifted indexing path passes through `t` is a subgraph of
`cycleBagSubgraph hTG hT t`. -/
theorem fundamentalCycle_toSubgraph_le_cycleBagSubgraph [Finite V] [Nontrivial V]
    {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree) [T.LocallyFinite] (t : T.Dart)
    {a b : V} (hc : (G.coTree T).Adj a b)
    (ht : t ∈ ((calT_isTree hT).uniquePath (repDart hT a) (repDart hT b)).support) :
    (G.fundamentalCycle hTG hT hc).toSubgraph ≤ cycleBagSubgraph hTG hT t := by
  rw [cycleBagSubgraph_def]
  exact le_sup_of_le_right
    (le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le hc (le_iSup_of_le ht le_rfl))))

/-- The vertex bag `B_t = V(H_t)` indexed by `t : T.Dart`. -/
@[expose]
noncomputable def cycleBag [Finite V] [Nontrivial V] {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) [T.LocallyFinite] (t : T.Dart) : Set V :=
  (cycleBagSubgraph hTG hT t).verts

/-- Definitional expansion of `cycleBag`. -/
theorem cycleBag_def [Finite V] [Nontrivial V] {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) [T.LocallyFinite] (t : T.Dart) :
    cycleBag hTG hT t = (cycleBagSubgraph hTG hT t).verts := by
  rw [cycleBag]

/-- Membership characterization for `cycleBag hTG hT t`. -/
@[simp]
theorem mem_cycleBag_iff [Finite V] [Nontrivial V] {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) [T.LocallyFinite] (t : T.Dart) (u : V) :
    u ∈ cycleBag hTG hT t ↔ u ∈ (cycleBagSubgraph hTG hT t).verts := by
  rw [cycleBag_def]

end CycleBagDefinition

section TreeDecomposition

variable {V : Type*}

private lemma mem_fundamentalCycle_support_iff {G T : SimpleGraph V} (hTG : T ≤ G)
    (hT : T.IsTree) {a b : V} (hc : (G.coTree T).Adj a b) {x : V} :
    x ∈ (G.fundamentalCycle hTG hT hc).support ↔ x ∈ (hT.uniquePath a b).support := by
  rw [fundamentalCycle_def, Walk.support_cons, Walk.support_mapLe_eq_support, List.mem_cons]
  exact ⟨by rintro (rfl | hx); exacts [(hT.uniquePath a _).end_mem_support, hx], Or.inr⟩

private lemma uniquePath_subset_of_isPath_mem_support {T : SimpleGraph V} (hT : T.IsTree)
    {a b u v : V} {p : T.Walk a b} (hp : p.IsPath)
    (hu : u ∈ p.support) (hv : v ∈ p.support) :
    (∀ w ∈ (hT.uniquePath u v).support, w ∈ p.support) ∧
      (∀ e ∈ (hT.uniquePath u v).edges, e ∈ p.edges) := by
  classical
  have hsplit : p = (p.takeUntil u hu).append (p.dropUntil u hu) := (p.take_spec hu).symm
  have hv' : v ∈ (p.takeUntil u hu).support ∨ v ∈ (p.dropUntil u hu).support := by
    have hv0 : v ∈ ((p.takeUntil u hu).append (p.dropUntil u hu)).support := hsplit ▸ hv
    exact (Walk.mem_support_append_iff _ _).mp hv0
  rcases hv' with hv1 | hv2
  · let p₁ := p.takeUntil u hu
    let q0 := p₁.dropUntil v hv1
    have hq0_sub : q0.IsSubwalk p :=
      (p₁.isSubwalk_dropUntil hv1).trans (p.isSubwalk_takeUntil hu)
    let q := q0.reverse
    have hq_path : q.IsPath := (Walk.isPath_of_isSubwalk hq0_sub hp).reverse
    rw [(hT.uniquePath_eq_of_isPath hq_path).symm]
    refine ⟨fun w hw ↦ ?_, fun e he ↦ ?_⟩
    · rw [Walk.support_reverse, List.mem_reverse] at hw
      exact hq0_sub.support_subset hw
    · rw [Walk.edges_reverse, List.mem_reverse] at he
      exact hq0_sub.edges_subset he
  · let p₂ := p.dropUntil u hu
    let q := p₂.takeUntil v hv2
    have hq_sub : q.IsSubwalk p :=
      (p₂.isSubwalk_takeUntil hv2).trans (p.isSubwalk_dropUntil hu)
    have hq_path : q.IsPath := Walk.isPath_of_isSubwalk hq_sub hp
    rw [(hT.uniquePath_eq_of_isPath hq_path).symm]
    exact ⟨fun _ hw ↦ hq_sub.support_subset hw, fun _ he ↦ hq_sub.edges_subset he⟩

private lemma uniquePath_root_in_cycleBagSubgraph [Finite V] [Nontrivial V] {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) [T.LocallyFinite] (t : T.Dart) {x : V}
    (hx : x ∈ cycleBag hTG hT t) :
    (∀ w ∈ (hT.uniquePath t.fst x).support, w ∈ cycleBag hTG hT t) ∧
      (∀ u v : V, s(u, v) ∈ (hT.uniquePath t.fst x).edges →
        (cycleBagSubgraph hTG hT t).Adj u v) := by
  rw [mem_cycleBag_iff, mem_cycleBagSubgraph_verts_iff] at hx
  rcases hx with rfl | ⟨a, b, hc, ht, hx_cyc⟩
  · refine ⟨fun w hw ↦ ?_, fun u v he ↦ ?_⟩
    · simp only [IsTree.uniquePath_self, Walk.support_nil, List.mem_singleton] at hw
      subst hw
      exact fst_mem_cycleBagSubgraph hTG hT t
    · simp at he
  · have ht_tree : t.fst ∈ (hT.uniquePath a b).support :=
      fst_mem_uniquePath_of_mem_uniquePath hT ht
    have hx_tree : x ∈ (hT.uniquePath a b).support :=
      (mem_fundamentalCycle_support_iff hTG hT hc).mp hx_cyc
    obtain ⟨hsupp, hedg⟩ :=
      uniquePath_subset_of_isPath_mem_support hT (hT.uniquePath_isPath a b) ht_tree hx_tree
    refine ⟨fun w hw ↦ ?_, fun u v he ↦ ?_⟩
    · rw [mem_cycleBag_iff, mem_cycleBagSubgraph_verts_iff]
      exact Or.inr ⟨a, b, hc, ht, (mem_fundamentalCycle_support_iff hTG hT hc).mpr (hsupp w hw)⟩
    · rw [cycleBagSubgraph_adj_iff]
      exact ⟨a, b, hc, ht, (mem_fundamentalCycle_edges_iff hTG hT hc).mpr (Or.inr (hedg _ he))⟩

private lemma edge_mem_uniquePath_left_or_right {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) {u v : V} (huv : T.Adj u v) :
    s(u, v) ∈ (hT.uniquePath r u).edges ∨ s(u, v) ∈ (hT.uniquePath r v).edges := by
  classical
  by_cases hv : v ∈ (hT.uniquePath r u).support
  · left
    let q := (hT.uniquePath r u).dropUntil v hv
    have hq_path : q.IsPath := (hT.uniquePath_isPath r u).dropUntil hv
    have hvu_path : (Walk.cons huv.symm Walk.nil).IsPath := Walk.IsPath.of_adj huv.symm
    have hq_eq : q = Walk.cons huv.symm Walk.nil :=
      (hT.uniquePath_eq_of_isPath hq_path).trans (hT.uniquePath_eq_of_isPath hvu_path).symm
    have hmem : s(v, u) ∈ q.edges := by
      rw [hq_eq]
      simp
    rw [Sym2.eq_swap] at hmem
    exact ((hT.uniquePath r u).isSubwalk_dropUntil hv).edges_subset hmem
  · right
    have hcat_path : ((hT.uniquePath r u).concat huv).IsPath :=
      (hT.uniquePath_isPath r u).concat hv huv
    rw [← hT.uniquePath_eq_of_isPath hcat_path, Walk.edges_concat]
    simp

/-- For a finite connected bridgeless graph `G` with at least two vertices and any spanning tree
`T ≤ G`, `(calT T, cycleBag hTG hT)` is a tree decomposition of `G`. -/
theorem cycleBag_isTreeDecomposition [Finite V] [Nontrivial V] {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) [T.LocallyFinite] (hbr : G.IsEdgeConnected 2) :
    G.IsTreeDecomposition (calT T) (cycleBag hTG hT) := by
  classical
  rw [isTreeDecomposition_iff]
  refine ⟨calT_isTree hT, ?_, ?_, ?_⟩
  · ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨repDart hT v, ?_⟩
    have hmem := fst_mem_cycleBagSubgraph hTG hT (repDart hT v)
    rw [repDart_fst] at hmem
    exact hmem
  · intro u v hadj
    by_cases huvT : T.Adj u v
    · have hnb : ¬ G.IsBridge s(u, v) :=
        isEdgeConnected_two_iff_forall_not_isBridge.mp hbr s(u, v)
      have hne_all := (G.isBridge_iff_forall_not_mem_uniquePath_edges hTG hT huvT).not.mp hnb
      push Not at hne_all
      obtain ⟨c, hc_mem, hsuv⟩ := hne_all
      have hc : (G.coTree T).Adj c.out.1 c.out.2 := by
        rwa [← mem_edgeSet, Sym2.mk_fst_out_snd_out]
      let d : T.Dart := ⟨(u, v), huvT⟩
      have hd_mem : d ∈ ((calT_isTree hT).uniquePath
          (repDart hT c.out.1) (repDart hT c.out.2)).support :=
        (dart_mem_uniquePath_of_edge_mem hT hsuv).1
      refine ⟨d, fst_mem_cycleBagSubgraph hTG hT d, ?_⟩
      rw [mem_cycleBag_iff, mem_cycleBagSubgraph_verts_iff]
      refine Or.inr ⟨c.out.1, c.out.2, hc, hd_mem, ?_⟩
      have hedge : s(u, v) ∈ (G.fundamentalCycle hTG hT hc).edges :=
        (mem_fundamentalCycle_edges_iff hTG hT hc).mpr (Or.inr hsuv)
      exact Walk.snd_mem_support_of_mem_edges _ hedge
    · have hc : (G.coTree T).Adj u v := ⟨hadj, huvT⟩
      let t := repDart hT u
      have ht : t ∈ ((calT_isTree hT).uniquePath (repDart hT u) (repDart hT v)).support :=
        Walk.start_mem_support _
      refine ⟨t, ?_, ?_⟩
      · rw [mem_cycleBag_iff, mem_cycleBagSubgraph_verts_iff]
        exact Or.inr ⟨u, v, hc, ht, (mem_fundamentalCycle_support_iff hTG hT hc).mpr
          (Walk.start_mem_support _)⟩
      · rw [mem_cycleBag_iff, mem_cycleBagSubgraph_verts_iff]
        exact Or.inr ⟨u, v, hc, ht, (mem_fundamentalCycle_support_iff hTG hT hc).mpr
          (Walk.end_mem_support _)⟩
  · intro v
    let F : Set T.Dart := {t : T.Dart | v ∈ cycleBag hTG hT t}
    have hrep : repDart hT v ∈ F := by
      change v ∈ cycleBag hTG hT (repDart hT v)
      have hmem := fst_mem_cycleBagSubgraph hTG hT (repDart hT v)
      rw [repDart_fst] at hmem
      exact hmem
    have hsub_fib : {d : T.Dart | d.fst = v} ⊆ F := by
      intro d hd
      change v ∈ cycleBag hTG hT d
      rw [← hd]
      exact fst_mem_cycleBagSubgraph hTG hT d
    have hreach_rep : ∀ t : F, ((calT T).induce F).Reachable t ⟨repDart hT v, hrep⟩ := by
      rintro ⟨t, htF⟩
      change v ∈ cycleBag hTG hT t at htF
      rw [mem_cycleBag_iff, mem_cycleBagSubgraph_verts_iff] at htF
      rcases htF with rfl | ⟨a, b, hc, ht_ab, hv_cyc⟩
      · exact (calT_induce_fiber_preconnected T t.fst ⟨t, rfl⟩
          ⟨repDart hT t.fst, repDart_fst hT t.fst⟩).map
          ((calT T).induceHomOfLE hsub_fib).toHom
      · have hv_tree : v ∈ (hT.uniquePath a b).support :=
          (mem_fundamentalCycle_support_iff hTG hT hc).mp hv_cyc
        obtain ⟨s, hs_fst, hs_ab⟩ :=
          (exists_dart_fst_eq_mem_uniquePath_iff hT a b v).mpr hv_tree
        let p := (calT_isTree hT).uniquePath (repDart hT a) (repDart hT b)
        have hp_F : ∀ w ∈ p.support, w ∈ F := by
          intro w hw
          change v ∈ cycleBag hTG hT w
          rw [mem_cycleBag_iff, mem_cycleBagSubgraph_verts_iff]
          exact Or.inr ⟨a, b, hc, hw, hv_cyc⟩
        let p_ts : (calT T).Walk t s := ((p.takeUntil t ht_ab).reverse).append (p.takeUntil s hs_ab)
        have hp_ts_F : ∀ w ∈ p_ts.support, w ∈ F := by
          intro w hw
          rcases (Walk.mem_support_append_iff _ _).mp hw with hw1 | hw2
          · rw [Walk.support_reverse, List.mem_reverse] at hw1
            exact hp_F w ((p.isSubwalk_takeUntil ht_ab).support_subset hw1)
          · exact hp_F w ((p.isSubwalk_takeUntil hs_ab).support_subset hw2)
        have hts : ((calT T).induce F).Reachable ⟨t, htF⟩ ⟨s, hp_F s hs_ab⟩ :=
          ⟨p_ts.induce F hp_ts_F⟩
        have hsr : ((calT T).induce F).Reachable ⟨s, hp_F s hs_ab⟩ ⟨repDart hT v, hrep⟩ :=
          (calT_induce_fiber_preconnected T v ⟨s, hs_fst⟩
            ⟨repDart hT v, repDart_fst hT v⟩).map
            ((calT T).induceHomOfLE hsub_fib).toHom
        exact hts.trans hsr
    intro t₁ t₂
    exact (hreach_rep t₁).trans (hreach_rep t₂).symm

end TreeDecomposition

section BagTreeAndConnectivity

variable {V : Type*}

/-- The spanning tree `T_t = H_t ∩ T` of `cycleBagSubgraph hTG hT t`. -/
noncomputable def cycleBagTree [Finite V] [Nontrivial V] {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) [T.LocallyFinite] (t : T.Dart) :
    SimpleGraph (cycleBag hTG hT t) :=
  (cycleBagSubgraph hTG hT t).coe ⊓ T.induce (cycleBag hTG hT t)

/-- Definitional expansion of `cycleBagTree`. -/
theorem cycleBagTree_def [Finite V] [Nontrivial V] {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) [T.LocallyFinite] (t : T.Dart) :
    cycleBagTree hTG hT t =
      (cycleBagSubgraph hTG hT t).coe ⊓ T.induce (cycleBag hTG hT t) := by
  ext x y
  rw [cycleBagTree]
  rfl

/-- Adjacency characterization in `cycleBagTree hTG hT t`. -/
@[simp]
theorem cycleBagTree_adj_iff [Finite V] [Nontrivial V] {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) [T.LocallyFinite] (t : T.Dart)
    (x y : cycleBag hTG hT t) :
    (cycleBagTree hTG hT t).Adj x y ↔
      (cycleBagSubgraph hTG hT t).Adj x.1 y.1 ∧ T.Adj x.1 y.1 := by
  rw [cycleBagTree_def]
  rfl

/-- `cycleBagTree hTG hT t` is a subgraph of `(cycleBagSubgraph hTG hT t).coe`. -/
theorem cycleBagTree_le [Finite V] [Nontrivial V] {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) [T.LocallyFinite] (t : T.Dart) :
    cycleBagTree hTG hT t ≤ (cycleBagSubgraph hTG hT t).coe :=
  fun _ _ h ↦ h.1

/-- Every edge of `T` with both endpoints in `cycleBag hTG hT t` already belongs to
`cycleBagSubgraph hTG hT t`, so `cycleBagTree hTG hT t` coincides with
`T.induce (cycleBag hTG hT t)`. -/
theorem cycleBagTree_adj_iff_tree_adj [Finite V] [Nontrivial V] {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) [T.LocallyFinite] (t : T.Dart)
    (x y : cycleBag hTG hT t) :
    (cycleBagTree hTG hT t).Adj x y ↔ T.Adj x.1 y.1 := by
  rw [cycleBagTree_adj_iff]
  refine ⟨And.right, fun hxy ↦ ⟨?_, hxy⟩⟩
  rcases edge_mem_uniquePath_left_or_right hT t.fst hxy with hleft | hright
  · exact (uniquePath_root_in_cycleBagSubgraph hTG hT t x.2).2 x.1 y.1 hleft
  · exact (uniquePath_root_in_cycleBagSubgraph hTG hT t y.2).2 x.1 y.1 hright

/-- `cycleBagTree hTG hT t` is a spanning tree of `(cycleBagSubgraph hTG hT t).coe`. -/
theorem cycleBagTree_isTree [Finite V] [Nontrivial V] {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) [T.LocallyFinite] (t : T.Dart) :
    (cycleBagTree hTG hT t).IsTree := by
  let hom : cycleBagTree hTG hT t →g T :=
    { toFun := Subtype.val
      map_rel' := fun hadj ↦ (cycleBagTree_adj_iff_tree_adj hTG hT t _ _).mp hadj }
  have hacyc : (cycleBagTree hTG hT t).IsAcyclic :=
    hT.isAcyclic.comap hom Subtype.coe_injective
  have hconn : (cycleBagTree hTG hT t).Connected := by
    let root : cycleBag hTG hT t := ⟨t.fst, fst_mem_cycleBagSubgraph hTG hT t⟩
    refine (connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨root⟩⟩
    have hreach : ∀ z : cycleBag hTG hT t, (cycleBagTree hTG hT t).Reachable root z := by
      intro z
      obtain ⟨hsupp, _⟩ := uniquePath_root_in_cycleBagSubgraph hTG hT t z.2
      let pT : (T.induce (cycleBag hTG hT t)).Walk root z :=
        (hT.uniquePath t.fst z.1).induce (cycleBag hTG hT t) hsupp
      let ι : T.induce (cycleBag hTG hT t) →g cycleBagTree hTG hT t :=
        { toFun := id
          map_rel' := fun hadj ↦ (cycleBagTree_adj_iff_tree_adj hTG hT t _ _).mpr hadj }
      exact ⟨pT.map ι⟩
    exact (hreach x).symm.trans (hreach y)
  exact ⟨hconn, hacyc⟩

/-- When `G` is bridgeless, every cycle-bag vertex set `cycleBag hTG hT t` is nontrivial. -/
theorem cycleBagSubgraph_nontrivial [Finite V] [Nontrivial V] {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) [T.LocallyFinite] (hbr : G.IsEdgeConnected 2)
    (t : T.Dart) : Nontrivial (cycleBag hTG hT t) := by
  have hnb : ¬ G.IsBridge t.edge := isEdgeConnected_two_iff_forall_not_isBridge.mp hbr t.edge
  have hne_all := (G.isBridge_iff_forall_not_mem_uniquePath_edges hTG hT t.adj).not.mp hnb
  push Not at hne_all
  obtain ⟨c, hc_mem, hte⟩ := hne_all
  have hc : (G.coTree T).Adj c.out.1 c.out.2 := by
    rwa [← mem_edgeSet, Sym2.mk_fst_out_snd_out]
  have ht_mem : t ∈ ((calT_isTree hT).uniquePath
      (repDart hT c.out.1) (repDart hT c.out.2)).support :=
    (dart_mem_uniquePath_of_edge_mem hT hte).1
  have hsnd_mem : t.snd ∈ cycleBag hTG hT t := by
    rw [mem_cycleBag_iff, mem_cycleBagSubgraph_verts_iff]
    refine Or.inr ⟨c.out.1, c.out.2, hc, ht_mem, ?_⟩
    have hedge : s(t.fst, t.snd) ∈ (G.fundamentalCycle hTG hT hc).edges :=
      (mem_fundamentalCycle_edges_iff hTG hT hc).mpr (Or.inr hte)
    exact Walk.snd_mem_support_of_mem_edges _ hedge
  exact ⟨⟨⟨t.fst, fst_mem_cycleBagSubgraph hTG hT t⟩, ⟨t.snd, hsnd_mem⟩,
    fun h ↦ t.adj.ne (congrArg Subtype.val h)⟩⟩

/-- Every cycle-bag subgraph `(cycleBagSubgraph hTG hT t).coe` is connected. -/
theorem cycleBagSubgraph_connected [Finite V] [Nontrivial V] {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) [T.LocallyFinite] (t : T.Dart) :
    (cycleBagSubgraph hTG hT t).coe.Connected :=
  (cycleBagTree_isTree hTG hT t).connected.mono (cycleBagTree_le hTG hT t)

/-- Every cycle-bag subgraph `(cycleBagSubgraph hTG hT t).coe` is bridgeless (`IsEdgeConnected 2`).
-/
theorem cycleBagSubgraph_isEdgeConnected_two [Finite V] [Nontrivial V] {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) [T.LocallyFinite] (t : T.Dart) :
    (cycleBagSubgraph hTG hT t).coe.IsEdgeConnected 2 := by
  rw [isEdgeConnected_two_iff_forall_not_isBridge]
  intro e
  induction e using Sym2.ind with | _ u v =>
    by_cases he : s(u, v) ∈ (cycleBagSubgraph hTG hT t).coe.edgeSet
    · have hadj : (cycleBagSubgraph hTG hT t).Adj u.1 v.1 := he
      obtain ⟨a, b, hc, ht, hedge⟩ := (cycleBagSubgraph_adj_iff hTG hT t).mp hadj
      let c := G.fundamentalCycle hTG hT hc
      have hle := fundamentalCycle_toSubgraph_le_cycleBagSubgraph hTG hT t hc ht
      let c' := c.mapToSubgraph.map (Subgraph.inclusion hle)
      have hmap : c'.map (cycleBagSubgraph hTG hT t).hom = c := by
        rw [Walk.map_map]
        exact c.map_mapToSubgraph_hom
      have hc'_cyc : c'.IsCycle := by
        refine Walk.IsCycle.of_map (f := (cycleBagSubgraph hTG hT t).hom) ?_
        rw [hmap]
        exact G.fundamentalCycle_isCycle hTG hT hc
      have hedge' : s(u, v) ∈ c'.edges := by
        have hinj : Function.Injective (Sym2.map (cycleBagSubgraph hTG hT t).hom) :=
          Sym2.map.injective Subtype.coe_injective
        have hmem_map : s(u, v).map (cycleBagSubgraph hTG hT t).hom ∈
            (c'.map (cycleBagSubgraph hTG hT t).hom).edges := by
          rw [hmap]
          exact hedge
        rw [Walk.edges_map, List.mem_map] at hmem_map
        obtain ⟨e', he', heq⟩ := hmem_map
        exact hinj heq ▸ he'
      intro hbr
      exact absurd hedge' (hbr.notMem_edges_of_isCycle hc'_cyc)
    · intro hbr
      rw [isBridge_iff] at hbr
      apply hbr
      have hsub : (cycleBagSubgraph hTG hT t).coe ≤
          (cycleBagSubgraph hTG hT t).coe.deleteEdges {s(u, v)} := by
        intro x y hxy
        refine deleteEdges_adj.mpr ⟨hxy, fun heq ↦ he ?_⟩
        rw [← heq]
        exact hxy
      exact ((cycleBagSubgraph_connected hTG hT t) u v).mono hsub

end BagTreeAndConnectivity

section BagFundamentalCycles

variable {V : Type*}

private lemma fundamentalCycle_support_mem_of_mem_uniquePath {W : Type*} {H U : SimpleGraph W}
    (hUH : U ≤ H) (hU : U.IsTree) {a b z : W} (hc : (H.coTree U).Adj a b)
    (hz : z ∈ (hU.uniquePath a b).support) :
    z ∈ (H.fundamentalCycle hUH hU hc).support := by
  rw [fundamentalCycle_def, Walk.support_cons, Walk.support_mapLe_eq_support, List.mem_cons]
  exact Or.inr hz

private lemma fundamentalCycle_length_eq_add_one {W : Type*} {H U : SimpleGraph W}
    (hUH : U ≤ H) (hU : U.IsTree) {a b : W} (hc : (H.coTree U).Adj a b) :
    (H.fundamentalCycle hUH hU hc).length = (hU.uniquePath a b).length + 1 := by
  rw [fundamentalCycle_def, Walk.length_cons, Walk.length_mapLe]

/-- Every co-tree chord of `(cycleBagSubgraph hTG hT t).coe` relative to `cycleBagTree hTG hT t`
is a co-tree chord of `G` relative to `T` whose lifted `calT`-path contains `t`. -/
theorem mem_uniquePath_of_coTree_cycleBagTree_adj [Finite V] [Nontrivial V]
    {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree) [T.LocallyFinite] (t : T.Dart)
    {x y : cycleBag hTG hT t}
    (hc : ((cycleBagSubgraph hTG hT t).coe.coTree (cycleBagTree hTG hT t)).Adj x y) :
    (G.coTree T).Adj x.1 y.1 ∧
      t ∈ ((calT_isTree hT).uniquePath (repDart hT x.1) (repDart hT y.1)).support := by
  have hc' := (coTree_adj (cycleBagSubgraph hTG hT t).coe (cycleBagTree hTG hT t) x y).mp hc
  have hxy_H : (cycleBagSubgraph hTG hT t).Adj x.1 y.1 := hc'.1
  have hxy_notT : ¬ T.Adj x.1 y.1 := fun hTadj ↦
    hc'.2 ((cycleBagTree_adj_iff_tree_adj hTG hT t x y).mpr hTadj)
  have hcG : (G.coTree T).Adj x.1 y.1 := ⟨(cycleBagSubgraph hTG hT t).adj_sub hxy_H, hxy_notT⟩
  refine ⟨hcG, ?_⟩
  obtain ⟨a, b, hc_ab, ht_ab, hedge⟩ := (cycleBagSubgraph_adj_iff hTG hT t).mp hxy_H
  rcases (mem_fundamentalCycle_edges_iff hTG hT hc_ab).mp hedge with hseq | htree
  · rcases Sym2.eq_iff.mp hseq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ht_ab
    · rw [← IsTree.uniquePath_reverse, Walk.support_reverse, List.mem_reverse]
      exact ht_ab
  · exfalso
    exact hxy_notT (T.mem_edgeSet.mp ((hT.uniquePath a b).edges_subset_edgeSet htree))

/-- Every fundamental cycle of `H_t = (cycleBagSubgraph hTG hT t).coe` relative to
`T_t = cycleBagTree hTG hT t` contains the root `t.fst` and has the same length as the
corresponding fundamental cycle in `G` relative to `T`. -/
theorem cycleBagSubgraph_fundamentalCycle_mem_root_and_length_le
    [Finite V] [Nontrivial V] {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) [T.LocallyFinite] (t : T.Dart)
    {x y : cycleBag hTG hT t}
    (hc : ((cycleBagSubgraph hTG hT t).coe.coTree (cycleBagTree hTG hT t)).Adj x y) :
    ⟨t.fst, fst_mem_cycleBagSubgraph hTG hT t⟩ ∈
        ((cycleBagSubgraph hTG hT t).coe.fundamentalCycle
          (cycleBagTree_le hTG hT t) (cycleBagTree_isTree hTG hT t) hc).support ∧
      ∃ hcG : (G.coTree T).Adj x.1 y.1,
        ((cycleBagSubgraph hTG hT t).coe.fundamentalCycle
          (cycleBagTree_le hTG hT t) (cycleBagTree_isTree hTG hT t) hc).length =
          (G.fundamentalCycle hTG hT hcG).length := by
  obtain ⟨hcG, ht_xy⟩ := mem_uniquePath_of_coTree_cycleBagTree_adj hTG hT t hc
  let hom : cycleBagTree hTG hT t →g T :=
    { toFun := Subtype.val
      map_rel' := fun hadj ↦ (cycleBagTree_adj_iff_tree_adj hTG hT t _ _).mp hadj }
  let q := (cycleBagTree_isTree hTG hT t).uniquePath x y
  have hq_path : (q.map hom).IsPath :=
    ((cycleBagTree_isTree hTG hT t).uniquePath_isPath x y).map Subtype.coe_injective
  have hq_eq : q.map hom = hT.uniquePath x.1 y.1 := hT.uniquePath_eq_of_isPath hq_path
  have ht_tree : t.fst ∈ (hT.uniquePath x.1 y.1).support :=
    fst_mem_uniquePath_of_mem_uniquePath hT ht_xy
  rw [← hq_eq, Walk.support_map, List.mem_map] at ht_tree
  obtain ⟨z, hz_q, hz_fst⟩ := ht_tree
  have hz_eq : z = ⟨t.fst, fst_mem_cycleBagSubgraph hTG hT t⟩ := Subtype.ext hz_fst
  have hmem_root : ⟨t.fst, fst_mem_cycleBagSubgraph hTG hT t⟩ ∈
      ((cycleBagSubgraph hTG hT t).coe.fundamentalCycle
        (cycleBagTree_le hTG hT t) (cycleBagTree_isTree hTG hT t) hc).support :=
    fundamentalCycle_support_mem_of_mem_uniquePath
      (cycleBagTree_le hTG hT t) (cycleBagTree_isTree hTG hT t) hc (hz_eq ▸ hz_q)
  have hlen1 := fundamentalCycle_length_eq_add_one
    (cycleBagTree_le hTG hT t) (cycleBagTree_isTree hTG hT t) hc
  have hlen2 := fundamentalCycle_length_eq_add_one hTG hT hcG
  have hlen_q : q.length = (hT.uniquePath x.1 y.1).length := by
    rw [← hq_eq, Walk.length_map]
  exact ⟨hmem_root, hcG, hlen1.trans ((congrArg (· + 1) hlen_q).trans hlen2.symm)⟩

/-- Direct length bound corollary: if every fundamental cycle of `G` relative to `T` has length at
most `L`, then every fundamental cycle of `H_t` relative to `T_t` has length at most `L`. -/
theorem cycleBagSubgraph_fundamentalCycle_length_le
    [Finite V] [Nontrivial V] {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) [T.LocallyFinite] (t : T.Dart) {L : ℕ}
    (hL : ∀ {a b : V} (hc : (G.coTree T).Adj a b), (G.fundamentalCycle hTG hT hc).length ≤ L)
    {x y : cycleBag hTG hT t}
    (hc : ((cycleBagSubgraph hTG hT t).coe.coTree (cycleBagTree hTG hT t)).Adj x y) :
    ((cycleBagSubgraph hTG hT t).coe.fundamentalCycle
      (cycleBagTree_le hTG hT t) (cycleBagTree_isTree hTG hT t) hc).length ≤ L := by
  obtain ⟨_, hcG, hlen⟩ := cycleBagSubgraph_fundamentalCycle_mem_root_and_length_le hTG hT t hc
  exact hlen ▸ hL hcG

end BagFundamentalCycles

end Papers.arxiv_2610_04660

end
