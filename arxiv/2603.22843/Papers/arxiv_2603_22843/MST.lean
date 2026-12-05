module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takumi Jimbo, Tomomi Matsui, "Approximating
   the Shapley Value of Minimum Cost Spanning Tree Games: An FPRAS for Saving Games",
   arXiv:2603.22843, https://arxiv.org/abs/2603.22843. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
public import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimum Spanning Tree Cycle Characterization and Coalition MST Cost

This module builds on `CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree`
to establish the MST structural results used throughout Jimbo–Matsui (`arXiv:2603.22843`):

## Main definitions

* `Papers.arxiv_2603_22843.CoalitionVert`: vertex type `Option ↥S` representing `S ∪ {r}`
  with `none` as the distinguished root `r`.
* `Papers.arxiv_2603_22843.coalitionWeight`: edge weights pulled back from `K[N_r]` to
  `CoalitionVert S`.
* `Papers.arxiv_2603_22843.mcstCost`: minimum spanning tree cost `c(S)` of the induced
  complete graph `K[S ∪ {r}]`.
* `Papers.arxiv_2603_22843.extendTreeWithLeaf`: attaching a new player `i ∉ S` to a spanning
  tree `T` on `S ∪ {r}` via the root edge `{r, i}`.
* `Papers.arxiv_2603_22843.incrementalSubgraph`: the sparse subgraph
  `T_S ∪ {{i, j} | j ∈ S ∪ {r}}` used in Section 4 (`main.tex:962-1018`).

## Main results

* `Papers.arxiv_2603_22843.isMST_iff_cycle_property`: a spanning tree `T` is an MST iff every
  edge on the unique `T`-path connecting a non-tree edge `e` has weight `≤ w e`.
* `Papers.arxiv_2603_22843.isMST_of_monotone_comp`: any MST of `(G, w)` remains an MST under
  composition with a monotone function `f ∘ w`.
* `Papers.arxiv_2603_22843.mcstCost_empty`, `mcstCost_singleton`, `mcstCost_pair`,
  `mcstCost_le_sum_root`, `mcstCost_subadditive`: core cost properties of MCST games.
* `Papers.arxiv_2603_22843.exists_isMST_le_incrementalSubgraph`: Section 4 incremental MST
  preservation theorem (`main.tex:968-1002`).
-/

public section

namespace Papers.arxiv_2603_22843

open SimpleGraph

/-! ### Cycle exchange and cycle-property characterization of MSTs -/

/-- Adding an edge `s(u, v) ∉ T.edgeSet` (`u ≠ v`) to a finite tree `T` and deleting an edge
`e' ∈ p.edges` along a path `p : T.Walk u v` yields another tree on `V`, with edge-weight sum
satisfying `edgeWeightSum T' w + w e' = edgeWeightSum T w + w s(u, v)`. -/
theorem isTree_sup_edge_deleteEdges_of_mem_path {V W : Type*} [Finite V]
    [AddCommMonoid W] {T : SimpleGraph V} (hT : T.IsTree) {u v : V} (huv : u ≠ v)
    (hnotMem : s(u, v) ∉ T.edgeSet) {p : T.Walk u v} (hp : p.IsPath)
    {e' : Sym2 V} (he' : e' ∈ p.edges) (w : Sym2 V → W) :
    let T' := (T ⊔ SimpleGraph.edge u v).deleteEdges {e'}
    T'.IsTree ∧ e' ∈ T.edgeSet ∧ e' ≠ s(u, v) ∧
      edgeWeightSum T' w + w e' = edgeWeightSum T w + w s(u, v) := by
  have := Fintype.ofFinite V
  classical
  intro T'
  have he'T : e' ∈ T.edgeSet := p.edges_subset_edgeSet he'
  have hne_e : e' ≠ s(u, v) := fun h => hnotMem (h ▸ he'T)
  have hadj_vu : (T ⊔ SimpleGraph.edge u v).Adj v u :=
    (sup_adj T (SimpleGraph.edge u v) v u).mpr
      (.inr ((edge_adj u v v u).mpr ⟨.inr ⟨rfl, rfl⟩, huv.symm⟩))
  let p_sup : (T ⊔ SimpleGraph.edge u v).Walk u v := p.mapLe le_sup_left
  have hp_sup : p_sup.IsPath := hp.mapLe le_sup_left
  have hnot_p : s(v, u) ∉ p_sup.edges := by
    rw [Walk.edges_map, Hom.coe_ofLE, Sym2.map_id, List.map_id_fun, id_eq, Sym2.eq_swap]
    exact fun hm => hnotMem (p.edges_subset_edgeSet hm)
  have hcyc : (Walk.cons hadj_vu p_sup).IsCycle := Path.cons_isCycle ⟨p_sup, hp_sup⟩ hadj_vu hnot_p
  have he'_cyc : e' ∈ (Walk.cons hadj_vu p_sup).edges := by
    rw [Walk.edges_cons]
    exact List.mem_cons_of_mem _ (by simpa [p_sup] using he')
  have hnot_bridge : ¬ (T ⊔ SimpleGraph.edge u v).IsBridge e' := fun hb =>
    hb.notMem_edges_of_isCycle hcyc he'_cyc
  have hconn_sup : (T ⊔ SimpleGraph.edge u v).Connected := hT.connected.mono le_sup_left
  have hconn' : T'.Connected :=
    hconn_sup.preconnected.connected_deleteEdges_of_not_isBridge hnot_bridge
  have hedge_fin : T'.edgeFinset = (insert s(u, v) T.edgeFinset).erase e' := by
    ext z
    have hnd : z = s(u, v) → z ∉ Sym2.diagSet := by rintro rfl; simpa using huv
    simp only [T', mem_edgeFinset, edgeSet_deleteEdges, edgeSet_sup, edgeSet_edge, Set.mem_sdiff,
      Set.mem_union, Set.mem_singleton_iff, Finset.mem_erase, Finset.mem_insert]
    tauto
  have he'_ins : e' ∈ insert s(u, v) T.edgeFinset :=
    Finset.mem_insert_of_mem (mem_edgeFinset.mpr he'T)
  have hnot_fin : s(u, v) ∉ T.edgeFinset := mem_edgeFinset.not.mpr hnotMem
  have hcard' : T'.edgeFinset.card + 1 = Fintype.card V := by
    rw [hedge_fin, Finset.card_erase_of_mem he'_ins, Finset.card_insert_of_notMem hnot_fin,
      Nat.add_sub_cancel, hT.card_edgeFinset]
  have htree' : T'.IsTree := by
    rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      ← edgeFinset_card]
    exact ⟨hconn', hcard'⟩
  have hsum : edgeWeightSum T' w + w e' = edgeWeightSum T w + w s(u, v) := by
    rw [edgeWeightSum_eq_sum_edgeFinset, edgeWeightSum_eq_sum_edgeFinset, hedge_fin,
      Finset.sum_erase_add _ _ he'_ins, Finset.sum_insert hnot_fin, add_comm (w s(u, v))]
  exact ⟨htree', he'T, hne_e, hsum⟩

/-- Deleting an edge `s(u, v)` from a tree `T` produces a cut separating `u` from `v`, so `s(u, v)`
lies on every walk in `T` between the two sides. -/
private theorem mem_edges_walk_of_deleteEdge_cut {V : Type*} {T : SimpleGraph V}
    {u v x y : V}
    (hx : (T.deleteEdges {s(u, v)}).Reachable u x)
    (hy : ¬ (T.deleteEdges {s(u, v)}).Reachable u y)
    (q : T.Walk x y) : s(u, v) ∈ q.edges := by
  by_contra hnot
  have hq' : (T.deleteEdges {s(u, v)}).Reachable x y := by
    refine ⟨q.transfer (T.deleteEdges {s(u, v)}) ?_⟩
    intro e he
    rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨q.edges_subset_edgeSet he, fun h => hnot (h ▸ he)⟩
  exact hy (hx.trans hq')

/-- **Cycle-exchange along a walk in `G`**: if `T'` is a spanning tree of `G`,
`s(u, v) ∈ T'.edgeSet`, and `p` is any walk from `u` to `v` in `G` whose edges do not contain
`s(u, v)`, then there exists an edge `s(a, b) ∈ p.edges` with `s(a, b) ∉ T'.edgeSet` such that
replacing `s(u, v)` by `s(a, b)` in `T'` yields a spanning tree `T''` of `G` with exact weight
equation `edgeWeightSum T'' w + w s(u, v) = edgeWeightSum T' w + w s(a, b)`. -/
theorem isSpanningTree_exchange_along_walk {V W : Type*} [Finite V] [AddCommMonoid W]
    {G T' : SimpleGraph V} (hT' : IsSpanningTree G T') {u v : V}
    (huv : s(u, v) ∈ T'.edgeSet) {p : G.Walk u v} (hnot : s(u, v) ∉ p.edges)
    (w : Sym2 V → W) :
    ∃ a b : V, s(a, b) ∈ p.edges ∧ s(a, b) ∉ T'.edgeSet ∧
      IsSpanningTree G ((T' ⊔ SimpleGraph.edge a b).deleteEdges {s(u, v)}) ∧
      edgeWeightSum ((T' ⊔ SimpleGraph.edge a b).deleteEdges {s(u, v)}) w + w s(u, v) =
        edgeWeightSum T' w + w s(a, b) := by
  classical
  let H := T'.deleteEdges {s(u, v)}
  let S : Set V := {x | H.Reachable u x}
  have huS : u ∈ S := Reachable.refl u
  have hvS : v ∉ S := by
    intro hv
    have hbridge : T'.IsBridge s(u, v) :=
      isAcyclic_iff_forall_isBridge.mp hT'.2.isAcyclic huv
    obtain ⟨q⟩ := hv
    have hmem : s(u, v) ∈ (q.mapLe (deleteEdges_le _)).edges :=
      isBridge_iff_forall_walk_mem_edges.mp hbridge _
    rw [Walk.edges_map, Hom.coe_ofLE, Sym2.map_id, List.map_id_fun, id_eq] at hmem
    have hq_edge := q.edges_subset_edgeSet hmem
    rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at hq_edge
    exact hq_edge.2 rfl
  obtain ⟨d, hd_darts, hdfst, hdsnd⟩ := p.exists_boundary_dart S huS hvS
  have hd_edges : d.edge ∈ p.edges := List.mem_map_of_mem hd_darts
  have hd_ne : d.edge ≠ s(u, v) := fun h => hnot (h ▸ hd_edges)
  have hd_not_T' : d.edge ∉ T'.edgeSet := by
    intro hmem
    have hmemH : d.edge ∈ H.edgeSet := by
      rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨hmem, hd_ne⟩
    have hadjH : H.Adj d.fst d.snd := H.mem_edgeSet.mp hmemH
    exact hdsnd (hdfst.trans hadjH.reachable)
  obtain ⟨q, hq⟩ := hT'.2.connected.exists_isPath d.fst d.snd
  have huv_in_q : s(u, v) ∈ q.edges :=
    mem_edges_walk_of_deleteEdge_cut hdfst hdsnd q
  obtain ⟨htree'', _, _, hsum⟩ :=
    isTree_sup_edge_deleteEdges_of_mem_path hT'.2 d.adj.ne hd_not_T' hq huv_in_q w
  have hle'' : (T' ⊔ SimpleGraph.edge d.fst d.snd).deleteEdges {s(u, v)} ≤ G :=
    (deleteEdges_le _).trans (sup_le hT'.1 ((edge_le_iff _).2 (.inr d.adj)))
  exact ⟨d.fst, d.snd, hd_edges, hd_not_T', ⟨hle'', htree''⟩, hsum⟩

/-- **Necessity of the MST cycle property**: in any MST `T` of `(G, w)`, for every non-tree edge
`s(u, v) ∈ G.edgeSet \ T.edgeSet` and every edge `f` on a `T`-path from `u` to `v`,
`w f ≤ w s(u, v)`. -/
theorem isMST_cycle_property {V W : Type*} [Finite V]
    [AddCancelCommMonoid W] [LinearOrder W] [IsOrderedCancelAddMonoid W]
    {G T : SimpleGraph V} {w : Sym2 V → W} (hMST : IsMST G w T)
    {u v : V} (hadj : G.Adj u v) (hnotMem : s(u, v) ∉ T.edgeSet)
    {p : T.Walk u v} (hp : p.IsPath) {f : Sym2 V} (hf : f ∈ p.edges) :
    w f ≤ w s(u, v) := by
  obtain ⟨htree', _, _, hsum⟩ :=
    isTree_sup_edge_deleteEdges_of_mem_path hMST.1.2 hadj.ne hnotMem hp hf w
  have hle' : (T ⊔ SimpleGraph.edge u v).deleteEdges {f} ≤ G :=
    (deleteEdges_le _).trans (sup_le hMST.1.1 ((edge_le_iff _).2 (.inr hadj)))
  have hopt : edgeWeightSum T w ≤ edgeWeightSum ((T ⊔ SimpleGraph.edge u v).deleteEdges {f}) w :=
    hMST.2 _ ⟨hle', htree'⟩
  have hle_add : edgeWeightSum T w + w f ≤ edgeWeightSum T w + w s(u, v) := by
    calc edgeWeightSum T w + w f
        ≤ edgeWeightSum ((T ⊔ SimpleGraph.edge u v).deleteEdges {f}) w + w f :=
          add_le_add_left hopt (w f)
      _ = edgeWeightSum T w + w s(u, v) := hsum
  exact le_of_add_le_add_left hle_add

/-- **Sufficiency of the MST cycle property**: if a spanning tree `T` of a finite graph `G`
satisfies the cycle property (`w f ≤ w s(u, v)` for every non-tree edge `s(u, v)` of `G` and every
edge `f` on the unique `u`–`v` path in `T`), then `T` is an MST of `(G, w)`. -/
theorem isMST_of_cycle_property {V W : Type*} [Finite V]
    [AddCancelCommMonoid W] [LinearOrder W] [IsOrderedCancelAddMonoid W]
    {G T : SimpleGraph V} {w : Sym2 V → W} (hT : IsSpanningTree G T)
    (hcyc : ∀ ⦃u v : V⦄, G.Adj u v → s(u, v) ∉ T.edgeSet →
      ∀ {p : T.Walk u v}, p.IsPath → ∀ {f : Sym2 V}, f ∈ p.edges → w f ≤ w s(u, v)) :
    IsMST G w T := by
  have := Fintype.ofFinite V
  classical
  have hconn : G.Connected := hT.2.connected.mono hT.1
  let msts : Finset (SimpleGraph V) := Finset.univ.filter (IsMST G w)
  obtain ⟨T₀, hT₀⟩ := exists_isMST hconn w
  have hmsts_ne : msts.Nonempty := ⟨T₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT₀⟩⟩
  obtain ⟨T', hT'mem, hT'min⟩ :=
    Finset.exists_min_image msts (fun H => (H.edgeFinset \ T.edgeFinset).card) hmsts_ne
  have hT' : IsMST G w T' := (Finset.mem_filter.mp hT'mem).2
  by_cases hsub : T'.edgeFinset ⊆ T.edgeFinset
  · have hcard : T'.edgeFinset.card = T.edgeFinset.card := by
      have h1 := hT'.1.2.card_edgeFinset
      have h2 := hT.2.card_edgeFinset
      omega
    have heq : T' = T := by
      have hfin : T'.edgeFinset = T.edgeFinset := Finset.eq_of_subset_of_card_le hsub hcard.ge
      exact SimpleGraph.edgeFinset_inj.mp hfin
    exact heq ▸ hT'
  · obtain ⟨e, heT', heNotT⟩ := Finset.not_subset.mp hsub
    induction e using Sym2.ind with
    | _ u v =>
      have huvT' : s(u, v) ∈ T'.edgeSet := mem_edgeFinset.mp heT'
      have huvNotT : s(u, v) ∉ T.edgeSet := mem_edgeFinset.not.mp heNotT
      have huvG : G.Adj u v := hT'.1.1 (T'.mem_edgeSet.mp huvT')
      obtain ⟨p, hp⟩ := hT.2.connected.exists_isPath u v
      let pG : G.Walk u v := p.mapLe hT.1
      have huvNotP : s(u, v) ∉ pG.edges := by
        rw [Walk.edges_map, Hom.coe_ofLE, Sym2.map_id, List.map_id_fun, id_eq]
        exact fun hm => huvNotT (p.edges_subset_edgeSet hm)
      obtain ⟨a, b, habP, _, hST'', hsum⟩ :=
        isSpanningTree_exchange_along_walk hT'.1 huvT' huvNotP w
      have habP_T : s(a, b) ∈ p.edges := by
        simpa [pG] using habP
      have hw_le : w s(a, b) ≤ w s(u, v) := hcyc huvG huvNotT hp habP_T
      let T'' := (T' ⊔ SimpleGraph.edge a b).deleteEdges {s(u, v)}
      have hT''_le : edgeWeightSum T'' w ≤ edgeWeightSum T' w :=
        le_of_add_le_add_right (hsum.trans_le (add_le_add_right hw_le _))
      have hT''_mst : IsMST G w T'' :=
        ⟨hST'', fun S hS => hT''_le.trans (hT'.2 S hS)⟩
      have habT : s(a, b) ∈ T.edgeSet := p.edges_subset_edgeSet habP_T
      have hdiff_sub : T''.edgeFinset \ T.edgeFinset ⊆
          (T'.edgeFinset \ T.edgeFinset).erase s(u, v) := by
        intro z hz
        rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeFinset] at hz
        rw [Finset.mem_erase, Finset.mem_sdiff, mem_edgeFinset, mem_edgeFinset]
        have hz' := hz.1
        rw [edgeSet_deleteEdges, edgeSet_sup, edgeSet_edge, Set.mem_sdiff, Set.mem_union,
          Set.mem_singleton_iff] at hz'
        refine ⟨hz'.2, ?_, hz.2⟩
        rcases hz'.1 with hmemT' | hmemEdge
        · exact hmemT'
        · have hzab : z = s(a, b) := hmemEdge.1
          exact absurd (hzab ▸ habT) hz.2
      have hlt : (T''.edgeFinset \ T.edgeFinset).card < (T'.edgeFinset \ T.edgeFinset).card := by
        calc (T''.edgeFinset \ T.edgeFinset).card
            ≤ ((T'.edgeFinset \ T.edgeFinset).erase s(u, v)).card :=
              Finset.card_le_card hdiff_sub
          _ < (T'.edgeFinset \ T.edgeFinset).card :=
              Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨heT', heNotT⟩)
      have hle_min : (T'.edgeFinset \ T.edgeFinset).card ≤
          (T''.edgeFinset \ T.edgeFinset).card := by
        convert hT'min T'' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT''_mst⟩)
      omega

/-- **Cycle-property characterization of MSTs**: a spanning tree `T` of a finite graph `G` is a
minimum spanning tree for `w` iff for every non-tree edge `s(u, v)` of `G` and every edge `f` on
a `T`-path between `u` and `v`, `w f ≤ w s(u, v)`. -/
theorem isMST_iff_cycle_property {V W : Type*} [Finite V]
    [AddCancelCommMonoid W] [LinearOrder W] [IsOrderedCancelAddMonoid W]
    {G T : SimpleGraph V} {w : Sym2 V → W} (hT : IsSpanningTree G T) :
    IsMST G w T ↔
      ∀ ⦃u v : V⦄, G.Adj u v → s(u, v) ∉ T.edgeSet →
        ∀ {p : T.Walk u v}, p.IsPath → ∀ {f : Sym2 V}, f ∈ p.edges → w f ≤ w s(u, v) :=
  ⟨fun hMST _ _ hadj hnot _ hp _ hf => isMST_cycle_property hMST hadj hnot hp hf,
    isMST_of_cycle_property hT⟩

/-- Any two MSTs of the same weighted graph have the same total edge weight. -/
theorem isMST_edgeWeightSum_eq {V W : Type*} [AddCommMonoid W] [PartialOrder W]
    {G T₁ T₂ : SimpleGraph V} {w : Sym2 V → W} (h₁ : IsMST G w T₁) (h₂ : IsMST G w T₂) :
    edgeWeightSum T₁ w = edgeWeightSum T₂ w :=
  le_antisymm (h₁.2 T₂ h₂.1) (h₂.2 T₁ h₁.1)

/-- **Monotone composition preserves MSTs**: if `T` is an MST of `(G, w)` and `f : W → W'` is
monotone, then `T` is also an MST of `(G, f ∘ w)`. This immediately yields the Norde–Moretti–Tijs
0–1 threshold decomposition of MCST games. -/
theorem isMST_of_monotone_comp {V W W' : Type*} [Finite V]
    [AddCancelCommMonoid W] [LinearOrder W] [IsOrderedCancelAddMonoid W]
    [AddCancelCommMonoid W'] [LinearOrder W'] [IsOrderedCancelAddMonoid W']
    {G T : SimpleGraph V} {w : Sym2 V → W} (hMST : IsMST G w T)
    {f : W → W'} (hf : Monotone f) :
    IsMST G (f ∘ w) T := by
  rw [isMST_iff_cycle_property hMST.1]
  intro u v hadj hnot p hp e he
  exact hf (isMST_cycle_property hMST hadj hnot hp he)

/-- Total edge weight of a spanning tree is nonnegative if every edge of `H` has nonnegative
weight. -/
theorem edgeWeightSum_nonneg {V : Type*} [Finite V] {H : SimpleGraph V}
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ H.edgeSet, 0 ≤ w e) :
    0 ≤ edgeWeightSum H w := by
  have := Fintype.ofFinite V
  classical
  rw [edgeWeightSum_eq_sum_edgeFinset]
  exact Finset.sum_nonneg fun e he => hw e (mem_edgeFinset.mp he)

/-- Edge-weight sum is additive in the weight function. -/
theorem edgeWeightSum_sum {V ι : Type*} [Finite V] (H : SimpleGraph V) (s : Finset ι)
    (w : ι → Sym2 V → ℝ) :
    edgeWeightSum H (fun e => ∑ k ∈ s, w k e) = ∑ k ∈ s, edgeWeightSum H (w k) := by
  have := Fintype.ofFinite V
  classical
  simp_rw [edgeWeightSum_eq_sum_edgeFinset]
  exact Finset.sum_comm

/-- Edge-weight sum scales homogeneously with scalar multiplication on weights. -/
theorem edgeWeightSum_smul {V : Type*} [Finite V] (H : SimpleGraph V) (c : ℝ)
    (w : Sym2 V → ℝ) :
    edgeWeightSum H (fun e => c * w e) = c * edgeWeightSum H w := by
  have := Fintype.ofFinite V
  classical
  simp_rw [edgeWeightSum_eq_sum_edgeFinset]
  rw [Finset.mul_sum]

/-! ### Coalition vertex sets `S ∪ {r}` and MCST cost `c(S)` -/

/-- Vertex set `S ∪ {r}` of the induced complete graph `K[S ∪ {r}]`, with `none` representing the
root `r` and `some ⟨i, hi⟩` representing player `i ∈ S`. -/
abbrev CoalitionVert {N : Type*} (S : Finset N) : Type _ :=
  Option ↥S

/-- The coalition vertex set `S ∪ {r}` has cardinality `S.card + 1`. -/
theorem card_coalitionVert {N : Type*} (S : Finset N) :
    Fintype.card (CoalitionVert S) = S.card + 1 := by
  simp [CoalitionVert]

/-- Canonical embedding of `CoalitionVert S` (`S ∪ {r}`) into `Option N` (`N_r`). -/
def coalitionEmb {N : Type*} (S : Finset N) : CoalitionVert S ↪ Option N :=
  ⟨Option.map Subtype.val, Option.map_injective Subtype.val_injective⟩

@[simp]
theorem coalitionEmb_none {N : Type*} (S : Finset N) : coalitionEmb S none = none := by
  rfl

@[simp]
theorem coalitionEmb_some {N : Type*} (S : Finset N) (x : S) :
    coalitionEmb S (some x) = some x.1 := by
  rfl

/-- Inclusion embedding `CoalitionVert S₁ ↪ CoalitionVert S₂` whenever `S₁ ⊆ S₂`. -/
def coalitionSubsetEmb {N : Type*} {S₁ S₂ : Finset N} (h : S₁ ⊆ S₂) :
    CoalitionVert S₁ ↪ CoalitionVert S₂ :=
  ⟨Option.map (fun x => ⟨x.1, h x.2⟩),
    Option.map_injective fun (_ _ : ↥S₁) hxy =>
      Subtype.ext (congrArg (Subtype.val : ↥S₂ → N) hxy)⟩

@[simp]
theorem coalitionSubsetEmb_none {N : Type*} {S₁ S₂ : Finset N} (h : S₁ ⊆ S₂) :
    coalitionSubsetEmb h none = none := by
  rfl

@[simp]
theorem coalitionSubsetEmb_some {N : Type*} {S₁ S₂ : Finset N} (h : S₁ ⊆ S₂) (x : S₁) :
    coalitionSubsetEmb h (some x) = some ⟨x.1, h x.2⟩ := by
  rfl

/-- Edge weight function pulled back from `K[N_r]` (`Option N`) to `K[S ∪ {r}]`. -/
def coalitionWeight {N : Type*} (w : Sym2 (Option N) → ℝ) (S : Finset N)
    (e : Sym2 (CoalitionVert S)) : ℝ :=
  w (e.map (coalitionEmb S))

@[simp]
theorem coalitionWeight_mk {N : Type*} (w : Sym2 (Option N) → ℝ) (S : Finset N)
    (u v : CoalitionVert S) :
    coalitionWeight w S s(u, v) = w s(coalitionEmb S u, coalitionEmb S v) := by
  rfl

/-- The minimum spanning tree cost `c(S)` of the induced complete graph `K[S ∪ {r}]` with respect
to edge weights `w` (`main.tex:409-413`). -/
noncomputable def mcstCost {N : Type*} (w : Sym2 (Option N) → ℝ) (S : Finset N) : ℝ :=
  edgeWeightSum
    (exists_isMST (G := (⊤ : SimpleGraph (CoalitionVert S)))
      connected_top (coalitionWeight w S)).choose
    (coalitionWeight w S)

/-- Every coalition `S` admits an MST `T` of `K[S ∪ {r}]` realizing `mcstCost w S`. -/
theorem exists_isMST_coalition {N : Type*} (w : Sym2 (Option N) → ℝ) (S : Finset N) :
    ∃ T : SimpleGraph (CoalitionVert S),
      IsMST (⊤ : SimpleGraph (CoalitionVert S)) (coalitionWeight w S) T ∧
      edgeWeightSum T (coalitionWeight w S) = mcstCost w S := by
  exact ⟨_, (exists_isMST (G := (⊤ : SimpleGraph (CoalitionVert S)))
    connected_top (coalitionWeight w S)).choose_spec, rfl⟩

/-- Any MST of `K[S ∪ {r}]` has total edge weight equal to `mcstCost w S`. -/
theorem mcstCost_eq_of_isMST {N : Type*} {w : Sym2 (Option N) → ℝ} {S : Finset N}
    {T : SimpleGraph (CoalitionVert S)}
    (hT : IsMST (⊤ : SimpleGraph (CoalitionVert S)) (coalitionWeight w S) T) :
    mcstCost w S = edgeWeightSum T (coalitionWeight w S) := by
  obtain ⟨T₀, hT₀, hEq⟩ := exists_isMST_coalition w S
  rw [← hEq]
  exact isMST_edgeWeightSum_eq hT₀ hT

/-- `mcstCost w S` is at most the total edge weight of any spanning tree of `K[S ∪ {r}]`. -/
theorem mcstCost_le_of_isTree {N : Type*} {w : Sym2 (Option N) → ℝ} {S : Finset N}
    {T : SimpleGraph (CoalitionVert S)} (hT : T.IsTree) :
    mcstCost w S ≤ edgeWeightSum T (coalitionWeight w S) := by
  obtain ⟨T₀, hT₀, hEq⟩ := exists_isMST_coalition w S
  rw [← hEq]
  exact hT₀.2 T ⟨le_top, hT⟩

/-- Pushing a graph `H` forward along a vertex embedding `f : V ↪ V'` preserves edge-weight sums
when weights pull back along `f`. -/
theorem edgeWeightSum_map {V V' : Type*} [Finite V] [Finite V']
    (H : SimpleGraph V) (f : V ↪ V') (w : Sym2 V' → ℝ) :
    edgeWeightSum (H.map f) w = edgeWeightSum H (fun e => w (e.map f)) := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite V'
  classical
  rw [edgeWeightSum_eq_sum_edgeFinset, edgeWeightSum_eq_sum_edgeFinset]
  have hfin : (H.map f).edgeFinset = H.edgeFinset.map f.sym2Map := by
    ext e
    simp only [mem_edgeFinset, edgeSet_map, Finset.mem_map, Set.mem_image]
  rw [hfin, Finset.sum_map]
  rfl

/-- Pushing a finite graph `H` forward along an embedding `f : V ↪ V'` preserves its edge count. -/
private theorem card_edgeFinset_map {V V' : Type*} [Fintype V] [Fintype V']
    (H : SimpleGraph V) (f : V ↪ V') [DecidableRel H.Adj] [DecidableRel (H.map f).Adj] :
    (H.map f).edgeFinset.card = H.edgeFinset.card := by
  have hfin : (H.map f).edgeFinset = H.edgeFinset.map f.sym2Map := by
    ext e
    simp only [mem_edgeFinset, edgeSet_map, Finset.mem_map, Set.mem_image]
  rw [hfin, Finset.card_map]

/-- `c(∅) = 0` (`main.tex:413`): `K[{r}]` has a single vertex and hence zero tree edges. -/
@[simp]
theorem mcstCost_empty {N : Type*} (w : Sym2 (Option N) → ℝ) :
    mcstCost w ∅ = 0 := by
  classical
  obtain ⟨T, _, hEq⟩ := exists_isMST_coalition w (∅ : Finset N)
  rw [← hEq, edgeWeightSum_eq_sum_edgeFinset]
  have hempty : T.edgeFinset = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : T.Adj u v := T.mem_edgeSet.mp (mem_edgeFinset.mp he)
      cases u with
      | none =>
        cases v with
        | none => exact hadj.ne rfl
        | some x => exact (Finset.notMem_empty x.1 x.2).elim
      | some x => exact (Finset.notMem_empty x.1 x.2).elim
  rw [hempty, Finset.sum_empty]

/-- `c({i}) = w(r, i)` (`main.tex:948`): `K[{r, i}]` has a unique spanning tree consisting of the
single edge `{r, i}`. -/
@[simp]
theorem mcstCost_singleton {N : Type*} (w : Sym2 (Option N) → ℝ) (i : N) :
    mcstCost w {i} = w s(none, some i) := by
  classical
  obtain ⟨T, hT, hEq⟩ := exists_isMST_coalition w ({i} : Finset N)
  rw [← hEq, edgeWeightSum_eq_sum_edgeFinset]
  let vi : CoalitionVert ({i} : Finset N) := some ⟨i, Finset.mem_singleton_self i⟩
  have hedge : T.edgeFinset = {s(none, vi)} := by
    have hcard : T.edgeFinset.card = 1 := by
      have h1 := hT.1.2.card_edgeFinset
      simp only [CoalitionVert, Fintype.card_option, Fintype.card_coe, Finset.card_singleton] at h1
      omega
    have hsub : T.edgeFinset ⊆ {s(none, vi)} := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : T.Adj u v := T.mem_edgeSet.mp (mem_edgeFinset.mp he)
        rw [Finset.mem_singleton]
        cases u with
        | none =>
          cases v with
          | none => exact absurd rfl hadj.ne
          | some x =>
            have hx : x = ⟨i, Finset.mem_singleton_self i⟩ :=
              Subtype.ext (Finset.mem_singleton.mp x.2)
            subst hx; rfl
        | some x =>
          have hx : x = ⟨i, Finset.mem_singleton_self i⟩ :=
            Subtype.ext (Finset.mem_singleton.mp x.2)
          subst hx
          cases v with
          | none => exact Sym2.eq_swap
          | some y =>
            have hy : y = ⟨i, Finset.mem_singleton_self i⟩ :=
              Subtype.ext (Finset.mem_singleton.mp y.2)
            subst hy; exact absurd rfl hadj.ne
    exact Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
  rw [hedge, Finset.sum_singleton, coalitionWeight_mk, coalitionEmb_none, coalitionEmb_some]

/-- Exact 3-vertex MST cost formula for a two-player coalition `{i, j}` (`i ≠ j`): the minimum
of the three spanning trees of `K[{r, i, j}]`. -/
theorem mcstCost_pair {N : Type*} [DecidableEq N] (w : Sym2 (Option N) → ℝ) {i j : N}
    (hij : i ≠ j) :
    mcstCost w {i, j} =
      min (w s(none, some i) + w s(none, some j))
        (min (w s(none, some i) + w s(some i, some j))
          (w s(none, some j) + w s(some i, some j))) := by
  classical
  let vi : CoalitionVert ({i, j} : Finset N) := some ⟨i, Finset.mem_insert_self i {j}⟩
  let vj : CoalitionVert ({i, j} : Finset N) :=
    some ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩
  have h0i : (none : CoalitionVert ({i, j} : Finset N)) ≠ vi := by simp [vi]
  have h0j : (none : CoalitionVert ({i, j} : Finset N)) ≠ vj := by simp [vj]
  have hvij : vi ≠ vj := fun h => hij (congrArg Subtype.val (Option.some.inj h))
  have hcard3 : Fintype.card (CoalitionVert ({i, j} : Finset N)) = 3 := by
    rw [Fintype.card_option, Fintype.card_coe, Finset.card_pair hij]
  have hverts : ∀ x : CoalitionVert ({i, j} : Finset N), x = none ∨ x = vi ∨ x = vj := by
    rintro (_ | ⟨x, hx⟩)
    · exact .inl rfl
    · rcases Finset.mem_insert.mp hx with rfl | hxj
      · exact .inr (.inl rfl)
      · rw [Finset.mem_singleton] at hxj; subst hxj; exact .inr (.inr rfl)
  have mkTree : ∀ a b c : CoalitionVert ({i, j} : Finset N), a ≠ b → a ≠ c → b ≠ c →
      (SimpleGraph.edge a b ⊔ SimpleGraph.edge a c).IsTree ∧
        edgeWeightSum (SimpleGraph.edge a b ⊔ SimpleGraph.edge a c) (coalitionWeight w {i, j}) =
          coalitionWeight w {i, j} s(a, b) + coalitionWeight w {i, j} s(a, c) := by
    intro a b c hab hac hbc
    let H := SimpleGraph.edge a b ⊔ SimpleGraph.edge a c
    have habH : H.Adj a b :=
      (sup_adj _ _ _ _).mpr (.inl ((edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl, rfl⟩, hab⟩))
    have hacH : H.Adj a c :=
      (sup_adj _ _ _ _).mpr (.inr ((edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl, rfl⟩, hac⟩))
    have hreach : ∀ x : CoalitionVert ({i, j} : Finset N), H.Reachable a x := by
      intro x
      have hx : x = a ∨ x = b ∨ x = c := by
        have hfin : ({a, b, c} : Finset (CoalitionVert ({i, j} : Finset N))) = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [Finset.card_insert_of_notMem, Finset.card_pair hbc, hcard3]
          simp [hab, hac]
        have hmem : x ∈ ({a, b, c} : Finset (CoalitionVert ({i, j} : Finset N))) := by
          rw [hfin]; exact Finset.mem_univ x
        simpa using hmem
      rcases hx with rfl | rfl | rfl
      · exact Reachable.refl _
      · exact habH.reachable
      · exact hacH.reachable
    have hconnH : H.Connected := Connected.mk fun x y => (hreach x).symm.trans (hreach y)
    have hedgeH : H.edgeFinset = {s(a, b), s(a, c)} := by
      ext e
      simp only [H, mem_edgeFinset, edgeSet_sup, edgeSet_edge, Set.mem_union,
        Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
        · exact .inl rfl
        · exact .inr rfl
      · rintro (rfl | rfl)
        · exact .inl ⟨rfl, by simpa using hab⟩
        · exact .inr ⟨rfl, by simpa using hac⟩
    have hsne : s(a, b) ≠ s(a, c) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hbc h2
      · exact hac h1
    have hcardH : H.edgeFinset.card + 1 = Fintype.card (CoalitionVert ({i, j} : Finset N)) := by
      rw [hedgeH, Finset.card_pair hsne, hcard3]
    have htreeH : H.IsTree := by
      rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        ← edgeFinset_card]
      exact ⟨hconnH, hcardH⟩
    have hsumH : edgeWeightSum H (coalitionWeight w {i, j}) =
        coalitionWeight w {i, j} s(a, b) + coalitionWeight w {i, j} s(a, c) := by
      rw [edgeWeightSum_eq_sum_edgeFinset, hedgeH, Finset.sum_pair hsne]
    exact ⟨htreeH, hsumH⟩
  apply le_antisymm
  · refine le_min ?_ (le_min ?_ ?_)
    · obtain ⟨ht, hs⟩ := mkTree none vi vj h0i h0j hvij
      have hle := mcstCost_le_of_isTree (w := w) ht
      rw [hs, coalitionWeight_mk, coalitionWeight_mk, coalitionEmb_none,
        coalitionEmb_some, coalitionEmb_some] at hle
      exact hle
    · obtain ⟨ht, hs⟩ := mkTree vi none vj h0i.symm hvij h0j
      have hle := mcstCost_le_of_isTree (w := w) ht
      rw [hs, coalitionWeight_mk, coalitionWeight_mk, coalitionEmb_none,
        coalitionEmb_some, coalitionEmb_some, Sym2.eq_swap] at hle
      exact hle
    · obtain ⟨ht, hs⟩ := mkTree vj none vi h0j.symm hvij.symm h0i
      have hle := mcstCost_le_of_isTree (w := w) ht
      rw [hs, coalitionWeight_mk, coalitionWeight_mk, coalitionEmb_none,
        coalitionEmb_some, coalitionEmb_some, Sym2.eq_swap, Sym2.eq_swap (a := some j)] at hle
      exact hle
  · obtain ⟨T, hT, hEq⟩ := exists_isMST_coalition w ({i, j} : Finset N)
    rw [← hEq, edgeWeightSum_eq_sum_edgeFinset]
    have hcardT : T.edgeFinset.card = 2 := by
      have h1 := hT.1.2.card_edgeFinset
      rw [hcard3] at h1
      omega
    have hsubT : T.edgeFinset ⊆ {s(none, vi), s(none, vj), s(vi, vj)} := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have hadj := T.mem_edgeSet.mp (mem_edgeFinset.mp he)
        rcases hverts u with rfl | rfl | rfl <;> rcases hverts v with rfl | rfl | rfl
        · exact absurd rfl hadj.ne
        · simp
        · simp
        · simp [Sym2.eq_swap]
        · exact absurd rfl hadj.ne
        · simp
        · simp [Sym2.eq_swap]
        · simp [Sym2.eq_swap]
        · exact absurd rfl hadj.ne
    have hne01 : s(none, vi) ≠ s(none, vj) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hvij h2
      · exact h0j h1
    have hne02 : s(none, vi) ≠ s(vi, vj) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h0i h1
      · exact h0j h1
    have hne12 : s(none, vj) ≠ s(vi, vj) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h0i h1
      · exact h0j h1
    by_cases h1 : s(none, vi) ∈ T.edgeFinset <;>
    by_cases h2 : s(none, vj) ∈ T.edgeFinset <;>
    by_cases h3 : s(vi, vj) ∈ T.edgeFinset
    · have hall : ({s(none, vi), s(none, vj), s(vi, vj)} : Finset _) ⊆ T.edgeFinset := by
        intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> assumption
      have hcard3' := Finset.card_le_card hall
      rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12,
        hcardT] at hcard3'
      omega
    · have heq : T.edgeFinset = {s(none, vi), s(none, vj)} := by
        apply Finset.eq_of_subset_of_card_le
        · intro e he
          have := hsubT he
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · exact .inl rfl
          · exact .inr rfl
          · exact absurd he h3
        · rw [Finset.card_pair hne01, hcardT]
      rw [heq, Finset.sum_pair hne01, coalitionWeight_mk, coalitionWeight_mk,
        coalitionEmb_none, coalitionEmb_some, coalitionEmb_some]
      exact min_le_left _ _
    · have heq : T.edgeFinset = {s(none, vi), s(vi, vj)} := by
        apply Finset.eq_of_subset_of_card_le
        · intro e he
          have := hsubT he
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · exact .inl rfl
          · exact absurd he h2
          · exact .inr rfl
        · rw [Finset.card_pair hne02, hcardT]
      rw [heq, Finset.sum_pair hne02, coalitionWeight_mk, coalitionWeight_mk,
        coalitionEmb_none, coalitionEmb_some, coalitionEmb_some]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · have hsub1 : T.edgeFinset ⊆ {s(none, vi)} := by
        intro e he; have := hsubT he
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl
        · rfl
        · exact absurd he h2
        · exact absurd he h3
      have := Finset.card_le_card hsub1; simp [hcardT] at this
    · have heq : T.edgeFinset = {s(none, vj), s(vi, vj)} := by
        apply Finset.eq_of_subset_of_card_le
        · intro e he
          have := hsubT he
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · exact absurd he h1
          · exact .inl rfl
          · exact .inr rfl
        · rw [Finset.card_pair hne12, hcardT]
      rw [heq, Finset.sum_pair hne12, coalitionWeight_mk, coalitionWeight_mk,
        coalitionEmb_none, coalitionEmb_some, coalitionEmb_some]
      exact (min_le_right _ _).trans (min_le_right _ _)
    · have hsub1 : T.edgeFinset ⊆ {s(none, vj)} := by
        intro e he; have := hsubT he
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl
        · exact absurd he h1
        · rfl
        · exact absurd he h3
      have := Finset.card_le_card hsub1; simp [hcardT] at this
    · have hsub1 : T.edgeFinset ⊆ {s(vi, vj)} := by
        intro e he; have := hsubT he
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl
        · exact absurd he h1
        · exact absurd he h2
        · rfl
      have := Finset.card_le_card hsub1; simp [hcardT] at this
    · have hsub0 : T.edgeFinset ⊆ ∅ := by
        intro e he; have := hsubT he
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl <;> contradiction
      have := Finset.card_le_card hsub0; simp [hcardT] at this

/-- The star spanning tree on `CoalitionVert S` centered at the root `none`. -/
def rootStarTree {N : Type*} (S : Finset N) : SimpleGraph (CoalitionVert S) where
  Adj u v := (u = none ∧ v ≠ none) ∨ (v = none ∧ u ≠ none)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;> exact hne rfl⟩

/-- Explicit edge set of `rootStarTree S`. -/
private def rootStarEdgeEmb {N : Type*} (S : Finset N) : ↥S ↪ Sym2 (CoalitionVert S) :=
  ⟨fun x => s(none, some x), fun _ _ h => by
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Option.some.inj h2
    · exact absurd h1 (by simp)⟩

private theorem rootStarTree_edgeFinset {N : Type*} (S : Finset N)
    [DecidableRel (rootStarTree S).Adj] :
    (rootStarTree S).edgeFinset = S.attach.map (rootStarEdgeEmb S) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet, Finset.mem_map]
    change ((u = none ∧ v ≠ none) ∨ (v = none ∧ u ≠ none)) ↔
      ∃ x ∈ S.attach, s(none, some x) = s(u, v)
    constructor
    · rintro (⟨rfl, hv⟩ | ⟨rfl, hu⟩)
      · cases v with
        | none => exact absurd rfl hv
        | some x => exact ⟨x, Finset.mem_attach S x, rfl⟩
      · cases u with
        | none => exact absurd rfl hu
        | some x => exact ⟨x, Finset.mem_attach S x, Sym2.eq_swap⟩
    · rintro ⟨x, _, h⟩
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, by simp⟩
      · exact .inr ⟨rfl, by simp⟩

/-- `rootStarTree S` is a spanning tree of `K[S ∪ {r}]`. -/
theorem rootStarTree_isTree {N : Type*} (S : Finset N) : (rootStarTree S).IsTree := by
  classical
  have hconn : (rootStarTree S).Connected := by
    refine Connected.mk fun u v => ?_
    have hreach : ∀ x : CoalitionVert S, (rootStarTree S).Reachable none x := by
      rintro (_ | x)
      · exact Reachable.refl none
      · exact Adj.reachable (.inl ⟨rfl, by simp⟩)
    exact (hreach u).symm.trans (hreach v)
  rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← edgeFinset_card, rootStarTree_edgeFinset, Finset.card_map, Finset.card_attach,
    Fintype.card_option, Fintype.card_coe]
  exact ⟨hconn, rfl⟩

/-- The edge-weight sum of `rootStarTree S` equals `∑ i ∈ S, w(r, i)`. -/
theorem edgeWeightSum_rootStarTree {N : Type*} (w : Sym2 (Option N) → ℝ) (S : Finset N) :
    edgeWeightSum (rootStarTree S) (coalitionWeight w S) = ∑ i ∈ S, w s(none, some i) := by
  classical
  rw [edgeWeightSum_eq_sum_edgeFinset, rootStarTree_edgeFinset, Finset.sum_map]
  exact Finset.sum_attach S (fun i => w s(none, some i))

/-- Upper bound `c(S) ≤ ∑ i ∈ S, w(r, i)` from the root star spanning tree (`main.tex:449-452`). -/
theorem mcstCost_le_sum_root {N : Type*} (w : Sym2 (Option N) → ℝ) (S : Finset N) :
    mcstCost w S ≤ ∑ i ∈ S, w s(none, some i) := by
  calc mcstCost w S
      ≤ edgeWeightSum (rootStarTree S) (coalitionWeight w S) :=
        mcstCost_le_of_isTree (rootStarTree_isTree S)
    _ = ∑ i ∈ S, w s(none, some i) := edgeWeightSum_rootStarTree w S

/-- Nonnegativity of `mcstCost w S` when all edge weights of `K[N_r]` are nonnegative. -/
theorem mcstCost_nonneg {N : Type*} {w : Sym2 (Option N) → ℝ}
    (hw : ∀ e, ¬ e.IsDiag → 0 ≤ w e) (S : Finset N) :
    0 ≤ mcstCost w S := by
  obtain ⟨T, _, hEq⟩ := exists_isMST_coalition w S
  rw [← hEq]
  refine edgeWeightSum_nonneg fun e he => ?_
  induction e using Sym2.ind with
  | _ u v =>
    have hne : u ≠ v := (T.mem_edgeSet.mp he).ne
    have hne' : coalitionEmb S u ≠ coalitionEmb S v := (coalitionEmb S).injective.ne hne
    exact hw s(coalitionEmb S u, coalitionEmb S v) (by simpa [Sym2.mk_isDiag_iff] using hne')

/-- **Subadditivity of MCST cost** (`main.tex:453-461`): for disjoint coalitions `S₁, S₂`,
`c(S₁ ∪ S₂) ≤ c(S₁) + c(S₂)`. -/
theorem mcstCost_subadditive {N : Type*} [DecidableEq N] (w : Sym2 (Option N) → ℝ)
    {S₁ S₂ : Finset N} (hdisj : Disjoint S₁ S₂) :
    mcstCost w (S₁ ∪ S₂) ≤ mcstCost w S₁ + mcstCost w S₂ := by
  classical
  obtain ⟨T₁, hT₁, hEq₁⟩ := exists_isMST_coalition w S₁
  obtain ⟨T₂, hT₂, hEq₂⟩ := exists_isMST_coalition w S₂
  let emb₁ := coalitionSubsetEmb (Finset.subset_union_left (s₁ := S₁) (s₂ := S₂))
  let emb₂ := coalitionSubsetEmb (Finset.subset_union_right (s₁ := S₁) (s₂ := S₂))
  let G₁ := T₁.map emb₁
  let G₂ := T₂.map emb₂
  let T := G₁ ⊔ G₂
  have hreach : ∀ x : CoalitionVert (S₁ ∪ S₂), T.Reachable none x := by
    rintro (_ | ⟨i, hi⟩)
    · exact Reachable.refl none
    · rcases Finset.mem_union.mp hi with hi₁ | hi₂
      · obtain ⟨p⟩ := hT₁.1.2.connected none (some ⟨i, hi₁⟩)
        exact ⟨(p.map (SimpleGraph.Embedding.map emb₁ T₁).toHom).mapLe le_sup_left⟩
      · obtain ⟨p⟩ := hT₂.1.2.connected none (some ⟨i, hi₂⟩)
        exact ⟨(p.map (SimpleGraph.Embedding.map emb₂ T₂).toHom).mapLe le_sup_right⟩
  have hconn : T.Connected := Connected.mk fun u v => (hreach u).symm.trans (hreach v)
  have hdisjE : Disjoint G₁.edgeFinset G₂.edgeFinset := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rw [mem_edgeFinset, edgeSet_map] at he₁ he₂
    obtain ⟨e₁, he₁', rfl⟩ := he₁
    obtain ⟨e₂, he₂', heq⟩ := he₂
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        have hne₁ : u₁ ≠ v₁ := (T₁.mem_edgeSet.mp he₁').ne
        have heq_sub : ∀ x : CoalitionVert S₁, ∀ y : CoalitionVert S₂, emb₁ x = emb₂ y →
            x = none := by
          intro x y hxy
          cases x with
          | none => rfl
          | some a =>
            cases y with
            | none => exact absurd hxy (by simp [emb₁, emb₂])
            | some b =>
              have hab : a.1 = b.1 := congrArg Subtype.val (Option.some.inj hxy)
              exact absurd (hab ▸ b.2) (Finset.disjoint_left.mp hdisj a.2)
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hne₁ ((heq_sub u₁ u₂ h1.symm).trans (heq_sub v₁ v₂ h2.symm).symm)
        · exact hne₁ ((heq_sub u₁ v₂ h2.symm).trans (heq_sub v₁ u₂ h1.symm).symm)
  have hedgeU : T.edgeFinset = G₁.edgeFinset ∪ G₂.edgeFinset := by
    ext e; simp [T]
  have hcard₁ : G₁.edgeFinset.card = S₁.card := by
    rw [card_edgeFinset_map]
    have h1 := hT₁.1.2.card_edgeFinset
    simp only [CoalitionVert, Fintype.card_option, Fintype.card_coe] at h1
    omega
  have hcard₂ : G₂.edgeFinset.card = S₂.card := by
    rw [card_edgeFinset_map]
    have h2 := hT₂.1.2.card_edgeFinset
    simp only [CoalitionVert, Fintype.card_option, Fintype.card_coe] at h2
    omega
  have htree : T.IsTree := by
    rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      ← edgeFinset_card, hedgeU, Finset.card_union_of_disjoint hdisjE, hcard₁, hcard₂,
      Fintype.card_option, Fintype.card_coe, Finset.card_union_of_disjoint hdisj]
    exact ⟨hconn, rfl⟩
  have hsum : edgeWeightSum T (coalitionWeight w (S₁ ∪ S₂)) =
      edgeWeightSum T₁ (coalitionWeight w S₁) + edgeWeightSum T₂ (coalitionWeight w S₂) := by
    rw [edgeWeightSum_eq_sum_edgeFinset, hedgeU, Finset.sum_union hdisjE,
      ← edgeWeightSum_eq_sum_edgeFinset, ← edgeWeightSum_eq_sum_edgeFinset,
      edgeWeightSum_map, edgeWeightSum_map]
    congr 1
    · congr 1; funext e; induction e using Sym2.ind with | _ a b => cases a <;> cases b <;> rfl
    · congr 1; funext e; induction e using Sym2.ind with | _ a b => cases a <;> cases b <;> rfl
  rw [← hEq₁, ← hEq₂, ← hsum]
  exact mcstCost_le_of_isTree htree

/-! ### Extending a coalition tree by a leaf edge `{r, i}` and Section 4 incremental MST -/

/-- Extending a spanning tree `T` of `K[S ∪ {r}]` to `K[S ∪ {r, i}]` (`i ∉ S`) by attaching
player `i` as a leaf adjacent to the root `none` (`main.tex:695-697`). -/
def extendTreeWithLeaf {N : Type*} [DecidableEq N] {S : Finset N} (i : N)
    (T : SimpleGraph (CoalitionVert S)) : SimpleGraph (CoalitionVert (insert i S)) :=
  T.map (coalitionSubsetEmb (Finset.subset_insert i S)) ⊔
    SimpleGraph.edge none (some ⟨i, Finset.mem_insert_self i S⟩)

/-- `extendTreeWithLeaf i T` is a spanning tree of `K[S ∪ {r, i}]` with total weight
`edgeWeightSum T + w(r, i)`. -/
theorem extendTreeWithLeaf_isTree_and_weight {N : Type*} [DecidableEq N]
    (w : Sym2 (Option N) → ℝ) {S : Finset N} {i : N} (hi : i ∉ S)
    {T : SimpleGraph (CoalitionVert S)} (hT : T.IsTree) :
    (extendTreeWithLeaf i T).IsTree ∧
      edgeWeightSum (extendTreeWithLeaf i T) (coalitionWeight w (insert i S)) =
        edgeWeightSum T (coalitionWeight w S) + w s(none, some i) := by
  classical
  let emb := coalitionSubsetEmb (Finset.subset_insert i S)
  let vi : CoalitionVert (insert i S) := some ⟨i, Finset.mem_insert_self i S⟩
  let G₁ := T.map emb
  have hreach : ∀ x : CoalitionVert (insert i S), (extendTreeWithLeaf i T).Reachable none x := by
    rintro (_ | ⟨k, hk⟩)
    · exact Reachable.refl none
    · rcases Finset.mem_insert.mp hk with rfl | hkS
      · exact Adj.reachable ((sup_adj _ _ _ _).mpr
          (.inr ((edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl, rfl⟩, by simp⟩)))
      · obtain ⟨p⟩ := hT.connected none (some ⟨k, hkS⟩)
        exact ⟨(p.map (SimpleGraph.Embedding.map emb T).toHom).mapLe le_sup_left⟩
  have hconn : (extendTreeWithLeaf i T).Connected :=
    Connected.mk fun u v => (hreach u).symm.trans (hreach v)
  have hnotMem : s(none, vi) ∉ G₁.edgeFinset := by
    rw [mem_edgeFinset, edgeSet_map]
    rintro ⟨e, _, heq⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hne_vi : ∀ x : CoalitionVert S, emb x ≠ vi := by
        rintro (_ | ⟨k, hk⟩) h
        · exact absurd h (by simp [emb, vi])
        · have hki : k = i := congrArg Subtype.val (Option.some.inj h)
          exact hi (hki ▸ hk)
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hne_vi v h2
      · exact hne_vi u h1
  have hedgeU : (extendTreeWithLeaf i T).edgeFinset = insert s(none, vi) G₁.edgeFinset := by
    ext e
    rw [mem_edgeFinset, Finset.mem_insert, mem_edgeFinset]
    change e ∈ (G₁ ⊔ SimpleGraph.edge none vi).edgeSet ↔ e = s(none, vi) ∨ e ∈ G₁.edgeSet
    rw [edgeSet_sup, edgeSet_edge]
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (h | ⟨rfl, _⟩)
      · exact .inr h
      · exact .inl rfl
    · rintro (rfl | h)
      · exact .inr ⟨rfl, by simp [vi]⟩
      · exact .inl h
  have hcard₁ : G₁.edgeFinset.card = S.card := by
    rw [card_edgeFinset_map]
    have h1 := hT.card_edgeFinset
    simp only [CoalitionVert, Fintype.card_option, Fintype.card_coe] at h1
    omega
  have htree : (extendTreeWithLeaf i T).IsTree := by
    rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      ← edgeFinset_card, hedgeU, Finset.card_insert_of_notMem hnotMem, hcard₁,
      Fintype.card_option, Fintype.card_coe, Finset.card_insert_of_notMem hi]
    exact ⟨hconn, rfl⟩
  have hsum : edgeWeightSum (extendTreeWithLeaf i T) (coalitionWeight w (insert i S)) =
      edgeWeightSum T (coalitionWeight w S) + w s(none, some i) := by
    rw [edgeWeightSum_eq_sum_edgeFinset, hedgeU, Finset.sum_insert hnotMem,
      ← edgeWeightSum_eq_sum_edgeFinset, edgeWeightSum_map, add_comm]
    congr 1
    congr 1
    funext e
    induction e using Sym2.ind with | _ a b => cases a <;> cases b <;> rfl
  exact ⟨htree, hsum⟩

/-- Every neighbor of `some ⟨i, _⟩` in `extendTreeWithLeaf i T` (`i ∉ S`) is `none`. -/
theorem extendTreeWithLeaf_adj_leaf {N : Type*} [DecidableEq N] {S : Finset N} {i : N}
    (hi : i ∉ S) (T : SimpleGraph (CoalitionVert S)) {u : CoalitionVert (insert i S)}
    (hadj : (extendTreeWithLeaf i T).Adj (some ⟨i, Finset.mem_insert_self i S⟩) u) :
    u = none := by
  let emb := coalitionSubsetEmb (Finset.subset_insert i S)
  rcases (sup_adj _ _ _ _).mp hadj with hmap | hedge
  · obtain ⟨_, a, _, _, ha, _⟩ := hmap
    cases a with
    | none => exact absurd ha (by simp)
    | some x =>
      have hxi : x.1 = i := congrArg Subtype.val (Option.some.inj ha)
      exact absurd (hxi ▸ x.2) hi
  · rcases ((edge_adj _ _ _ _).mp hedge).1 with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact absurd h1 (by simp)
    · exact h2

/-- Embedding `T` as a subgraph of `extendTreeWithLeaf i T` via `coalitionSubsetEmb`. -/
def extendTreeWithLeafHom {N : Type*} [DecidableEq N] {S : Finset N} (i : N)
    (T : SimpleGraph (CoalitionVert S)) : T →g extendTreeWithLeaf i T :=
  (SimpleGraph.Hom.ofLE le_sup_left).comp
    (SimpleGraph.Embedding.map (coalitionSubsetEmb (Finset.subset_insert i S)) T).toHom

@[simp]
theorem extendTreeWithLeafHom_apply {N : Type*} [DecidableEq N] {S : Finset N} (i : N)
    (T : SimpleGraph (CoalitionVert S)) (x : CoalitionVert S) :
    extendTreeWithLeafHom i T x = coalitionSubsetEmb (Finset.subset_insert i S) x := by
  rfl

/-- The new leaf `some ⟨i, _⟩` is adjacent to the root `none` in `extendTreeWithLeaf i T`. -/
theorem extendTreeWithLeaf_adj_root_leaf {N : Type*} [DecidableEq N] {S : Finset N} (i : N)
    (T : SimpleGraph (CoalitionVert S)) :
    (extendTreeWithLeaf i T).Adj (some ⟨i, Finset.mem_insert_self i S⟩) none :=
  (sup_adj _ _ _ _).mpr (.inr ((edge_adj _ _ _ _).mpr ⟨.inr ⟨rfl, rfl⟩, by simp⟩))

/-- The sparse incremental subgraph `G' = T_S ∪ {{i, j} | j ∈ S ∪ {r}}` on `K[S ∪ {r, i}]`
(`main.tex:991-1002`). -/
def incrementalSubgraph {N : Type*} [DecidableEq N] {S : Finset N} (i : N)
    (T_S : SimpleGraph (CoalitionVert S)) : SimpleGraph (CoalitionVert (insert i S)) where
  Adj u v :=
    (T_S.map (coalitionSubsetEmb (Finset.subset_insert i S))).Adj u v ∨
      ((u = some ⟨i, Finset.mem_insert_self i S⟩ ∨ v = some ⟨i, Finset.mem_insert_self i S⟩) ∧
        u ≠ v)
  symm := ⟨fun _ _ h => by
    rcases h with h1 | ⟨h2, hne⟩
    · exact .inl h1.symm
    · exact .inr ⟨h2.symm, hne.symm⟩⟩
  loopless := ⟨fun _ h => by
    rcases h with h1 | ⟨_, hne⟩
    · exact h1.ne rfl
    · exact hne rfl⟩

/-- **Incremental MST preservation** (`main.tex:968-1002`): if `T_S` is an MST of `K[S ∪ {r}]` and
`i ∉ S`, then there exists an MST `T_plus` of `K[S ∪ {r, i}]` contained in
`incrementalSubgraph i T_S` (i.e. containing no non-tree edge from `K[S ∪ {r}] \ T_S`). -/
theorem exists_isMST_le_incrementalSubgraph {N : Type*} [DecidableEq N]
    (w : Sym2 (Option N) → ℝ) {S : Finset N} {i : N}
    {T_S : SimpleGraph (CoalitionVert S)}
    (hMST_S : IsMST (⊤ : SimpleGraph (CoalitionVert S)) (coalitionWeight w S) T_S) :
    ∃ T_plus : SimpleGraph (CoalitionVert (insert i S)),
      IsMST (⊤ : SimpleGraph (CoalitionVert (insert i S)))
        (coalitionWeight w (insert i S)) T_plus ∧
      T_plus ≤ incrementalSubgraph i T_S := by
  classical
  let emb := coalitionSubsetEmb (Finset.subset_insert i S)
  let G' := incrementalSubgraph i T_S
  let msts : Finset (SimpleGraph (CoalitionVert (insert i S))) :=
    Finset.univ.filter (IsMST (⊤ : SimpleGraph (CoalitionVert (insert i S)))
      (coalitionWeight w (insert i S)))
  obtain ⟨T₀, hT₀, _⟩ := exists_isMST_coalition w (insert i S)
  have hmsts_ne : msts.Nonempty := ⟨T₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT₀⟩⟩
  obtain ⟨T_plus, hT_plus_mem, hT_plus_min⟩ :=
    Finset.exists_min_image msts (fun H => (H.edgeFinset \ G'.edgeFinset).card) hmsts_ne
  have hT_plus : IsMST (⊤ : SimpleGraph (CoalitionVert (insert i S)))
      (coalitionWeight w (insert i S)) T_plus := (Finset.mem_filter.mp hT_plus_mem).2
  by_cases hsub : T_plus.edgeFinset ⊆ G'.edgeFinset
  · refine ⟨T_plus, hT_plus, fun u v huv => ?_⟩
    exact G'.mem_edgeSet.mp
      (mem_edgeFinset.mp (hsub (mem_edgeFinset.mpr (T_plus.mem_edgeSet.mpr huv))))
  · exfalso
    obtain ⟨e, heT_plus, heNotG'⟩ := Finset.not_subset.mp hsub
    induction e using Sym2.ind with
    | _ u v =>
      have huvT_plus : s(u, v) ∈ T_plus.edgeSet := mem_edgeFinset.mp heT_plus
      have huvAdj : T_plus.Adj u v := T_plus.mem_edgeSet.mp huvT_plus
      have hne : u ≠ v := huvAdj.ne
      have hnotG' : ¬ G'.Adj u v := fun h => heNotG' (mem_edgeFinset.mpr (G'.mem_edgeSet.mpr h))
      have hu_ne : u ≠ some ⟨i, Finset.mem_insert_self i S⟩ := fun hu =>
        hnotG' (.inr ⟨.inl hu, hne⟩)
      have hv_ne : v ≠ some ⟨i, Finset.mem_insert_self i S⟩ := fun hv =>
        hnotG' (.inr ⟨.inr hv, hne⟩)
      have extract : ∀ x : CoalitionVert (insert i S),
          x ≠ some ⟨i, Finset.mem_insert_self i S⟩ →
          ∃ x₀ : CoalitionVert S, emb x₀ = x := by
        rintro (_ | ⟨k, hk⟩) hne'
        · exact ⟨none, rfl⟩
        · rcases Finset.mem_insert.mp hk with rfl | hkS
          · exact absurd rfl hne'
          · exact ⟨some ⟨k, hkS⟩, rfl⟩
      obtain ⟨u₀, rfl⟩ := extract u hu_ne
      obtain ⟨v₀, rfl⟩ := extract v hv_ne
      have huv₀_ne : u₀ ≠ v₀ := fun h => hne (h ▸ rfl)
      have huv₀_notT : s(u₀, v₀) ∉ T_S.edgeSet := by
        intro hmem
        apply hnotG'
        exact .inl ⟨hne, u₀, v₀, T_S.mem_edgeSet.mp hmem, rfl, rfl⟩
      obtain ⟨p₀, hp₀⟩ := hMST_S.1.2.connected.exists_isPath u₀ v₀
      let embTopHom : T_S →g (⊤ : SimpleGraph (CoalitionVert (insert i S))) :=
        ⟨emb, fun hab => emb.injective.ne hab.ne⟩
      let p : (⊤ : SimpleGraph (CoalitionVert (insert i S))).Walk (emb u₀) (emb v₀) :=
        p₀.map embTopHom
      have hp_edges : p.edges = p₀.edges.map (Sym2.map emb) := Walk.edges_map embTopHom p₀
      have hnot_in_p : s(emb u₀, emb v₀) ∉ p.edges := by
        intro hm
        rw [hp_edges] at hm
        obtain ⟨e₀, he₀, heq⟩ := List.mem_map.mp hm
        have he₀_eq : e₀ = s(u₀, v₀) := Sym2.map.injective emb.injective (by simpa using heq)
        exact huv₀_notT (he₀_eq ▸ p₀.edges_subset_edgeSet he₀)
      obtain ⟨a, b, habP, _, hST'', hsum⟩ :=
        isSpanningTree_exchange_along_walk hT_plus.1 huvT_plus hnot_in_p
          (coalitionWeight w (insert i S))
      rw [hp_edges] at habP
      obtain ⟨f₀, hf₀, hf₀eq⟩ := List.mem_map.mp habP
      have hw_le : coalitionWeight w (insert i S) s(a, b) ≤
          coalitionWeight w (insert i S) s(emb u₀, emb v₀) := by
        have hcyc := isMST_cycle_property hMST_S huv₀_ne huv₀_notT hp₀ hf₀
        have hlhs : coalitionWeight w (insert i S) s(a, b) = coalitionWeight w S f₀ := by
          rw [← hf₀eq]
          induction f₀ using Sym2.ind with | _ x y => cases x <;> cases y <;> rfl
        have hrhs : coalitionWeight w (insert i S) s(emb u₀, emb v₀) =
            coalitionWeight w S s(u₀, v₀) := by
          cases u₀ <;> cases v₀ <;> rfl
        rwa [hlhs, hrhs]
      let T'' := (T_plus ⊔ SimpleGraph.edge a b).deleteEdges {s(emb u₀, emb v₀)}
      have hT''_le : edgeWeightSum T'' (coalitionWeight w (insert i S)) ≤
          edgeWeightSum T_plus (coalitionWeight w (insert i S)) :=
        le_of_add_le_add_right (hsum.trans_le (add_le_add_right hw_le _))
      have hT''_mst : IsMST (⊤ : SimpleGraph (CoalitionVert (insert i S)))
          (coalitionWeight w (insert i S)) T'' :=
        ⟨hST'', fun H hH => hT''_le.trans (hT_plus.2 H hH)⟩
      have habG' : s(a, b) ∈ G'.edgeSet := by
        rw [← hf₀eq]
        have hf₀T : f₀ ∈ T_S.edgeSet := p₀.edges_subset_edgeSet hf₀
        induction f₀ using Sym2.ind with
        | _ x y =>
          have hxy : T_S.Adj x y := T_S.mem_edgeSet.mp hf₀T
          exact G'.mem_edgeSet.mpr (.inl ⟨emb.injective.ne hxy.ne, x, y, hxy, rfl, rfl⟩)
      have hdiff_sub : T''.edgeFinset \ G'.edgeFinset ⊆
          (T_plus.edgeFinset \ G'.edgeFinset).erase s(emb u₀, emb v₀) := by
        intro z hz
        rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeFinset] at hz
        rw [Finset.mem_erase, Finset.mem_sdiff, mem_edgeFinset, mem_edgeFinset]
        have hz' := hz.1
        rw [edgeSet_deleteEdges, edgeSet_sup, edgeSet_edge, Set.mem_sdiff, Set.mem_union,
          Set.mem_singleton_iff] at hz'
        refine ⟨hz'.2, ?_, hz.2⟩
        rcases hz'.1 with hmemT_plus | hmemEdge
        · exact hmemT_plus
        · exact absurd (hmemEdge.1 ▸ habG') hz.2
      have hlt : (T''.edgeFinset \ G'.edgeFinset).card <
          (T_plus.edgeFinset \ G'.edgeFinset).card := by
        calc (T''.edgeFinset \ G'.edgeFinset).card
            ≤ ((T_plus.edgeFinset \ G'.edgeFinset).erase s(emb u₀, emb v₀)).card :=
              Finset.card_le_card hdiff_sub
          _ < (T_plus.edgeFinset \ G'.edgeFinset).card :=
              Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨heT_plus, heNotG'⟩)
      have hle_min : (T_plus.edgeFinset \ G'.edgeFinset).card ≤
          (T''.edgeFinset \ G'.edgeFinset).card := by
        convert hT_plus_min T'' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT''_mst⟩)
      omega

/-- Every cycle in `incrementalSubgraph i T_S` (`i ∉ S`) passes through the new vertex `i`
(`main.tex:1007-1008`): deleting `i` leaves an acyclic graph. -/
theorem incrementalSubgraph_deleteVert_isAcyclic {N : Type*} [DecidableEq N]
    {S : Finset N} {i : N} (hi : i ∉ S) {T_S : SimpleGraph (CoalitionVert S)} (hT : T_S.IsTree) :
    ∀ {u : CoalitionVert (insert i S)} (p : (incrementalSubgraph i T_S).Walk u u),
      p.IsCycle → some ⟨i, Finset.mem_insert_self i S⟩ ∈ p.support := by
  intro u p hp
  by_contra hnot
  let emb := coalitionSubsetEmb (Finset.subset_insert i S)
  let G_map := T_S.map emb
  have hsub : ∀ e ∈ p.edges, e ∈ G_map.edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : (incrementalSubgraph i T_S).Adj a b :=
        (incrementalSubgraph i T_S).mem_edgeSet.mp (p.edges_subset_edgeSet he)
      have ha : a ∈ p.support := Walk.fst_mem_support_of_mem_edges p he
      have hb : b ∈ p.support := Walk.snd_mem_support_of_mem_edges p he
      rcases hadj with hmap | ⟨hvi, _⟩
      · exact G_map.mem_edgeSet.mpr hmap
      · rcases hvi with rfl | rfl
        · exact absurd ha hnot
        · exact absurd hb hnot
  let p_map : G_map.Walk u u := p.transfer G_map hsub
  have hp_map : p_map.IsCycle := hp.transfer hsub
  let proj : CoalitionVert (insert i S) → CoalitionVert S := fun x =>
    match x with
    | none => none
    | some ⟨k, _⟩ => if hk : k ∈ S then some ⟨k, hk⟩ else none
  have hproj_emb : ∀ x : CoalitionVert S, proj (emb x) = x := by
    rintro (_ | ⟨k, hk⟩)
    · rfl
    · simp [proj, emb, hk]
  let hproj_hom : G_map →g T_S :=
    { toFun := proj
      map_rel' := by
        intro a b hadj
        obtain ⟨_, a₀, b₀, hab₀, rfl, rfl⟩ := hadj
        rwa [hproj_emb, hproj_emb] }
  have hproj_inj : ∀ x y : CoalitionVert (insert i S),
      x ≠ some ⟨i, Finset.mem_insert_self i S⟩ →
      y ≠ some ⟨i, Finset.mem_insert_self i S⟩ →
      proj x = proj y → x = y := by
    rintro (_ | ⟨kx, hkx⟩) (_ | ⟨ky, hky⟩) hx hy hEq
    · rfl
    · rcases Finset.mem_insert.mp hky with rfl | hkyS
      · exact absurd rfl hy
      · simp [proj, hkyS] at hEq
    · rcases Finset.mem_insert.mp hkx with rfl | hkxS
      · exact absurd rfl hx
      · simp [proj, hkxS] at hEq
    · rcases Finset.mem_insert.mp hkx with rfl | hkxS
      · exact absurd rfl hx
      · rcases Finset.mem_insert.mp hky with rfl | hkyS
        · exact absurd rfl hy
        · simp only [proj, hkxS, hkyS, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at hEq
          subst hEq
          rfl
  let q := p_map.map hproj_hom
  have hq_cyc : q.IsCycle := by
    have hne_nil : q ≠ Walk.nil := by
      cases hpm : p_map with
      | nil => exact absurd hpm hp_map.ne_nil
      | cons _ _ => simp [q, hpm]
    have hsupp_eq : p_map.support = p.support := Walk.support_transfer p hsub
    have hnot_pm : ∀ x ∈ p_map.support, x ≠ some ⟨i, Finset.mem_insert_self i S⟩ := by
      intro x hx heq
      rw [hsupp_eq] at hx
      exact hnot (heq ▸ hx)
    have hsupp_nodup : q.support.tail.Nodup := by
      have htail : q.support.tail = p_map.support.tail.map proj := by
        rw [show q.support = p_map.support.map proj from Walk.support_map hproj_hom p_map,
          List.map_tail]
      rw [htail]
      exact hp_map.support_nodup.map_on fun x hx y hy hxy =>
        hproj_inj x y (hnot_pm x (List.mem_of_mem_tail hx))
          (hnot_pm y (List.mem_of_mem_tail hy)) hxy
    have hedge_nodup : q.edges.Nodup := by
      have hedges : q.edges = p_map.edges.map (Sym2.map proj) := Walk.edges_map hproj_hom p_map
      rw [hedges]
      refine hp_map.edges_nodup.map_on fun e₁ he₁ e₂ he₂ heq => ?_
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with
        | _ a₂ b₂ =>
          have ha₁ := hnot_pm a₁ (Walk.fst_mem_support_of_mem_edges p_map he₁)
          have hb₁ := hnot_pm b₁ (Walk.snd_mem_support_of_mem_edges p_map he₁)
          have ha₂ := hnot_pm a₂ (Walk.fst_mem_support_of_mem_edges p_map he₂)
          have hb₂ := hnot_pm b₂ (Walk.snd_mem_support_of_mem_edges p_map he₂)
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [hproj_inj a₁ a₂ ha₁ ha₂ h1, hproj_inj b₁ b₂ hb₁ hb₂ h2]
          · rw [hproj_inj a₁ b₂ ha₁ hb₂ h1, hproj_inj b₁ a₂ hb₁ ha₂ h2, Sym2.eq_swap]
    exact ⟨⟨⟨hedge_nodup⟩, hne_nil⟩, hsupp_nodup⟩
  exact hT.isAcyclic q hq_cyc

/-- The edge count of `incrementalSubgraph i T_S` (`i ∉ S`) is `2 * S.card + 1`
(`main.tex:995-1006`). -/
theorem incrementalSubgraph_card_edgeSet {N : Type*} [DecidableEq N]
    {S : Finset N} {i : N} (hi : i ∉ S) {T_S : SimpleGraph (CoalitionVert S)} (hT : T_S.IsTree) :
    Nat.card (incrementalSubgraph i T_S).edgeSet = 2 * S.card + 1 := by
  classical
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card]
  let emb := coalitionSubsetEmb (Finset.subset_insert i S)
  let vi : CoalitionVert (insert i S) := some ⟨i, Finset.mem_insert_self i S⟩
  let G₁ := T_S.map emb
  let starEdges : Finset (Sym2 (CoalitionVert (insert i S))) :=
    (Finset.univ.erase vi).image (fun u => s(vi, u))
  have hstar_card : starEdges.card = S.card + 1 := by
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_erase_of_mem (Finset.mem_univ vi), Finset.card_univ,
        Fintype.card_option, Fintype.card_coe, Finset.card_insert_of_notMem hi]
      omega
    · intro a _ b hb hab
      have hb' : b ≠ vi := (Finset.mem_erase.mp hb).1
      rcases Sym2.eq_iff.mp hab with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact absurd h1.symm hb'
  have hdisj : Disjoint G₁.edgeFinset starEdges := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rw [mem_edgeFinset, edgeSet_map] at he₁
    obtain ⟨e₀, _, rfl⟩ := he₁
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp he₂
    induction e₀ using Sym2.ind with
    | _ x y =>
      have hne_vi : ∀ z : CoalitionVert S, emb z ≠ vi := by
        rintro (_ | ⟨k, hk⟩) h
        · exact absurd h (by simp [emb, vi])
        · have hki : k = i := congrArg Subtype.val (Option.some.inj h)
          exact hi (hki ▸ hk)
      rcases Sym2.eq_iff.mp hu.symm with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hne_vi x h1
      · exact hne_vi y h2
  have hunion : (incrementalSubgraph i T_S).edgeFinset = G₁.edgeFinset ∪ starEdges := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet, Finset.mem_union, mem_edgeFinset, mem_edgeSet,
        Finset.mem_image]
      change (G₁.Adj u v ∨ ((u = vi ∨ v = vi) ∧ u ≠ v)) ↔
        G₁.Adj u v ∨ ∃ w ∈ Finset.univ.erase vi, s(vi, w) = s(u, v)
      constructor
      · rintro (hmap | ⟨hvi, hne⟩)
        · exact .inl hmap
        · right
          rcases hvi with rfl | rfl
          · exact ⟨v, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩, rfl⟩
          · exact ⟨u, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ u⟩, Sym2.eq_swap⟩
      · rintro (hmap | ⟨w, hw, heq⟩)
        · exact .inl hmap
        · right
          have hw' : w ≠ vi := (Finset.mem_erase.mp hw).1
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨.inl rfl, hw'.symm⟩
          · exact ⟨.inr rfl, hw'⟩
  have hcard₁ : G₁.edgeFinset.card = S.card := by
    rw [card_edgeFinset_map]
    have h1 := hT.card_edgeFinset
    simp only [CoalitionVert, Fintype.card_option, Fintype.card_coe] at h1
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard₁, hstar_card]
  omega

end Papers.arxiv_2603_22843
