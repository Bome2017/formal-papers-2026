module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam D. W. Clay, Tibor Jordán, "Removable
   trees and matchings in $k$-connected and $k$-edge-connected graphs", arXiv:2608.03643v1,
   https://arxiv.org/abs/2608.03643. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.EssentialCycle
public import Papers.arxiv_2608_03643.MaxAdjacency
public import Papers.arxiv_2608_03643.MinimallyConnected

/-!
# Section 5: Removable Matchings of Size Three (`arXiv:2608.03643v1`)

This module formalizes Section 5 (*Removable matchings of size three*) of Clay and Jordán,
*Removable trees and matchings in $k$-connected and $k$-edge-connected graphs*
(`arXiv:2608.03643v1`):

1. **Theorem 5.2** (,
   `exists_degree_eq_of_isCycle_of_isEssentialEdge`): Mader's essential-cycle theorem for
   $k$-connected graphs.
2. **Removable 2-matchings from MA orderings** (`exists_two_matching_cert_avoiding_root`,
   `exists_two_matching_isEdgeConnected_deleteEdges_avoiding_root`,
   `exists_two_matching_adj_cert`): existence of a removable matching of size two avoiding an
   initial root vertex (Theorem 5.1 proof, p. 12) and with an adjacent endpoint pair
   (Theorem 5.3 proof, p. 12).
3. **Theorem 5.1** (, `exists_three_matching_isEdgeConnected_deleteEdges`
   and `exists_three_matching_isEdgeConnected_deleteEdges_of_minDegree`): every $2$-edge-connected
   graph on at least $6$ vertices with $\delta(G) \ge 4$ contains a removable matching of size $3$.
4. **Theorem 5.3** (,
   `exists_three_matching_isVertexConnected_deleteEdges` and
   `exists_three_matching_isVertexConnected_deleteEdges_of_minDegree`): every $k$-connected graph
   ($k \ge 3$) with $\delta(G) \ge k + 2$ contains a removable matching of size $3$.
-/

public section

namespace Papers.arxiv_2608_03643

open Finset SimpleGraph

variable {V : Type*}

/-! ### 1. Theorem 5.2 and Induced Forest Degree Bounds -/

/-- **Theorem 5.2** (, Section 5, p. 12; Mader 1972):
let $G$ be a finite $k$-connected graph ($k \ge 1$) and $C$ be a cycle consisting of
$k$-essential edges in $G$. Then there exists a vertex in $V(C)$ of degree $k$ in $G$. -/
theorem exists_degree_eq_of_isCycle_of_isEssentialEdge
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hk : 1 ≤ k) (hG : G.IsVertexConnected k)
    {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    (hce : ∀ e ∈ c.edges, G.IsEssentialEdge k e) :
    ∃ v ∈ c.support, G.degree v = k :=
  G.exists_degree_eq_of_isCycle_of_isEssentialEdge hk hG hc hce

private lemma isAcyclic_induce_of_forall_not_isVertexConnected_deleteEdges
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hk : 1 ≤ k) (hG : G.IsVertexConnected k) {Y : Finset V} (hdeg : ∀ y ∈ Y, G.degree y ≠ k)
    (hno : ∀ x ∈ Y, ∀ y ∈ Y, G.Adj x y → ¬ (G.deleteEdges {s(x, y)}).IsVertexConnected k) :
    (G.induce (Y : Set V)).IsAcyclic := by
  intro u c hc
  let emb : G.induce (Y : Set V) ↪g G := Embedding.induce (Y : Set V)
  have hce : ∀ e ∈ (c.map emb.toHom).edges, G.IsEssentialEdge k e := fun e he ↦ by
    rw [Walk.edges_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    induction e₀ using Sym2.inductionOn with
    | _ a b =>
      have hab : (G.induce (Y : Set V)).Adj a b := c.edges_subset_edgeSet he₀
      exact ⟨hab, hno a.1 a.2 b.1 b.2 hab⟩
  obtain ⟨v, hv_supp, hv_deg⟩ :=
    exists_degree_eq_of_isCycle_of_isEssentialEdge hk hG (hc.map emb.injective) hce
  rw [Walk.support_map] at hv_supp
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv_supp
  exact hdeg w.1 w.2 hv_deg

private lemma degree_induce_eq_setDegree [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (x : (W : Set V)) :
    (G.induce (W : Set V)).degree x = setDegree G x.1 W := by
  rw [← card_neighborFinset_eq_degree, setDegree_def]
  refine Finset.card_bij (fun y _ ↦ y.1) (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    fun z hz ↦ ?_
  · have hadj : G.Adj x.1 y.1 := ((G.induce (W : Set V)).mem_neighborFinset x y).mp hy
    exact mem_inter.mpr ⟨(G.mem_neighborFinset x.1 y.1).mpr hadj, y.2⟩
  · obtain ⟨hz1, hz2⟩ := mem_inter.mp hz
    have hadj : G.Adj x.1 z := (G.mem_neighborFinset x.1 z).mp hz1
    exact ⟨⟨z, hz2⟩, ((G.induce (W : Set V)).mem_neighborFinset x ⟨z, hz2⟩).mpr hadj, rfl⟩

private lemma sum_setDegree_self_eq_two_mul_card_edgeFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) :
    ∑ w ∈ W, setDegree G w W = 2 * #(G.induce (W : Set V)).edgeFinset := by
  rw [← (G.induce (W : Set V)).sum_degrees_eq_twice_card_edges, ← Finset.sum_attach W]
  exact Finset.sum_bij (fun x _ ↦ ⟨x.1, x.2⟩) (fun _ _ ↦ mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    (fun y _ ↦ ⟨⟨y.1, y.2⟩, mem_attach W ⟨y.1, y.2⟩, rfl⟩)
    fun x _ ↦ (degree_induce_eq_setDegree G W ⟨x.1, x.2⟩).symm

private lemma card_edgeFinset_induce_add_one_le_of_isAcyclic
    {G : SimpleGraph V} {W : Finset V} [DecidableRel (G.induce (W : Set V)).Adj]
    (hW : W.Nonempty) (hacyc : (G.induce (W : Set V)).IsAcyclic) :
    #(G.induce (W : Set V)).edgeFinset + 1 ≤ #W := by
  have : Nonempty (W : Set V) := hW.to_subtype
  have hcard := hacyc.ncard_edgeSet_add_one_le_card
  rw [← (G.induce (W : Set V)).coe_edgeFinset, Set.ncard_coe_finset,
    Nat.card_eq_fintype_card] at hcard
  simpa using hcard

/-! ### 2. Left-Neighbor Ranks and Removable 2-Matchings from MA Orderings -/

private lemma exists_leftNeighborRank_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (v : Fin n ≃ V)
    (i : Fin n) {r : ℕ} (hr : r < backDegree G v i) :
    ∃ j : Fin n, j < i ∧ G.Adj (v j) (v i) ∧ leftNeighborRank G v i j = r := by
  classical
  have hpos : 0 < backDegree (maResidualGraph G v r) v i := by
    rw [backDegree_maResidualGraph]; omega
  rw [backDegree_def, setDegree_prefixFinset_eq_card_filter] at hpos
  let L := Finset.univ.filter fun j : Fin n ↦ j < i ∧ (maResidualGraph G v r).Adj (v j) (v i)
  have hLne : L.Nonempty := card_pos.mp hpos
  let j := L.min' hLne
  obtain ⟨hji, hjadj⟩ := (mem_filter.mp (min'_mem L hLne)).2
  have hadj_F : (iteratedOrderingForest G v r).Adj (v j) (v i) := by
    rw [iteratedOrderingForest_def, orderingForest_adj_of_lt _ v hji]
    exact ⟨hjadj, fun k hkj hkadj ↦ not_le_of_gt hkj
      (min'_le L k (mem_filter.mpr ⟨mem_univ _, hkj.trans hji, hkadj⟩))⟩
  rw [iteratedOrderingForest_adj_of_lt G v r hji] at hadj_F
  exact ⟨j, hji, hadj_F.1, hadj_F.2⟩

private lemma lt_of_leftNeighborRank_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (v : Fin n ≃ V) {i j₁ j₂ : Fin n} (hadj₂ : G.Adj (v j₂) (v i))
    (hlt : leftNeighborRank G v i j₁ < leftNeighborRank G v i j₂) : j₁ < j₂ := by
  rcases lt_trichotomy j₁ j₂ with h | rfl | h
  · exact h
  · exact absurd hlt (lt_irrefl _)
  · exact absurd hlt (not_lt.mpr (leftNeighborRank_lt_of_lt G v h hadj₂).le)

private lemma backDegree_last_eq_degree [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (hn : 1 ≤ n) (v : Fin n ≃ V) :
    backDegree G v ⟨n - 1, by omega⟩ = G.degree (v ⟨n - 1, by omega⟩) := by
  rw [backDegree_def, setDegree_def, ← card_neighborFinset_eq_degree]
  congr 1; ext u
  simp only [mem_inter, mem_neighborFinset, mem_prefixFinset_iff, and_iff_left_iff_imp]
  intro hadj
  have hlt := (v.symm u).isLt
  have hval_ne : (v.symm u).val ≠ n - 1 := fun h ↦
    hadj.ne' (by rw [← (Fin.ext h : v.symm u = ⟨n - 1, by omega⟩), v.apply_symm_apply])
  omega

private lemma isMatchingEdgeSet_pair_of_distinct [DecidableEq V]
    {G : SimpleGraph V} {x₁ x₂ y₁ y₂ : V} (hx : G.Adj x₁ x₂) (hy : G.Adj y₁ y₂)
    (hx₁y₁ : x₁ ≠ y₁) (hx₁y₂ : x₁ ≠ y₂) (hx₂y₁ : x₂ ≠ y₁) (hx₂y₂ : x₂ ≠ y₂) :
    IsMatchingEdgeSet G {s(x₁, x₂), s(y₁, y₂)} ∧
      #({s(x₁, x₂), s(y₁, y₂)} : Finset (Sym2 V)) = 2 := by
  have hne_edge : s(x₁, x₂) ≠ s(y₁, y₂) := fun hEq ↦ by
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hx₁y₁ rfl
    · exact hx₁y₂ rfl
  have hno_share : ∀ z : V, ¬ (z ∈ s(x₁, x₂) ∧ z ∈ s(y₁, y₂)) := by
    rintro z ⟨hz1, hz2⟩
    rcases Sym2.mem_iff.mp hz1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hz2 with h1 | h2
    · exact hx₁y₁ h1
    · exact hx₁y₂ h2
    · exact hx₂y₁ h1
    · exact hx₂y₂ h2
  refine ⟨isMatchingEdgeSet_iff.mpr ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ z hz₁ hz₂ ↦ ?_⟩,
    Finset.card_pair hne_edge⟩
  · rcases mem_insert.mp he with rfl | he'
    · exact hx
    · rw [mem_singleton.mp he']; exact hy
  · rcases mem_insert.mp he₁ with rfl | he₁' <;> rcases mem_insert.mp he₂ with rfl | he₂'
    · rfl
    · rw [mem_singleton.mp he₂'] at hz₂; exact (hno_share z ⟨hz₁, hz₂⟩).elim
    · rw [mem_singleton.mp he₁'] at hz₁; exact (hno_share z ⟨hz₂, hz₁⟩).elim
    · rw [mem_singleton.mp he₁', mem_singleton.mp he₂']

/-- **MA-ordering removable 2-matching lemma** (Section 5, p. 12, lines 783–786 and line 813):
let $G$ be a finite simple graph with $|V| \ge 2$, $k \ge 2$, and a root vertex $r \in V$ such that
every vertex $u \ne r$ has $d_G(u) \ge k + 2$. Then there exist four pairwise distinct vertices
$x_1, x_2, y_1, y_2 \in V \setminus \{r\}$ and a spanning subgraph
$C \le G - \{s(x_1, x_2), s(y_1, y_2)\}$ such that:
- $M' = \{s(x_1, x_2), s(y_1, y_2)\}$ is a matching of size $2$ in $G$ avoiding $r$,
- $G.\mathrm{Adj}\, x_1\, y_1$, and
- $C$ is both a local $k$-connectivity certificate and a local $k$-edge-connectivity certificate
  of $G$. -/
theorem exists_two_matching_cert_avoiding_root
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ Fintype.card V) (r : V)
    (hdeg : ∀ u : V, u ≠ r → k + 2 ≤ G.degree u) :
    ∃ x₁ x₂ y₁ y₂ : V,
      x₁ ≠ r ∧ x₂ ≠ r ∧ y₁ ≠ r ∧ y₂ ≠ r ∧
      IsMatchingEdgeSet G {s(x₁, x₂), s(y₁, y₂)} ∧
      #({s(x₁, x₂), s(y₁, y₂)} : Finset (Sym2 V)) = 2 ∧
      G.Adj x₁ y₁ ∧
      ∃ C : SimpleGraph V,
        C ≤ G.deleteEdges ({s(x₁, x₂), s(y₁, y₂)} : Set (Sym2 V)) ∧
        IsLocalVertexConnCert G C k ∧ IsLocalEdgeConnCert G C k := by
  obtain ⟨v, hv, hv0⟩ := exists_isMAOrdering_starting_with G r
  let i0 : Fin (Fintype.card V) := ⟨0, Fintype.card_pos_iff.mpr ⟨r⟩⟩
  have hv0' : v i0 = r := hv0
  let q : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  have hvq_ne_r : v q ≠ r := hv0' ▸ v.injective.ne (Fin.ne_of_val_ne (by dsimp [q, i0]; omega))
  have hd_ge : k + 2 ≤ backDegree G v q := by
    rw [backDegree_last_eq_degree G (by omega) v]; exact hdeg (v q) hvq_ne_r
  set d := backDegree G v q
  obtain ⟨ix, hix_q, hadj_xq, hrank_x⟩ :=
    exists_leftNeighborRank_eq G v q (r := d - 3) (by omega)
  obtain ⟨iy, hiy_q, hadj_yq, hrank_y⟩ :=
    exists_leftNeighborRank_eq G v q (r := d - 2) (by omega)
  obtain ⟨iz, hiz_q, hadj_zq, hrank_z⟩ :=
    exists_leftNeighborRank_eq G v q (r := d - 1) (by omega)
  have hxy : ix < iy := lt_of_leftNeighborRank_lt G v hadj_yq (by omega)
  have hyz : iy < iz := lt_of_leftNeighborRank_lt G v hadj_zq (by omega)
  have hix_pos : 0 < ix.val := by have := leftNeighborRank_le_val G v q ix; omega
  have hiz_pos : 0 < iz.val := lt_trans hix_pos (lt_trans hxy hyz)
  have hiz_back : k + 1 ≤ backDegree G v iz := by
    have hma := isMAOrdering_iff.mp hv iz q hiz_pos hiz_q.le
    rw [← leftNeighborRank_eq_setDegree_prefixFinset, hrank_z, ← backDegree_def] at hma; omega
  obtain ⟨iw, hiw_z, hadj_wz, hrank_w⟩ :=
    exists_leftNeighborRank_eq G v iz (r := backDegree G v iz - 1) (by omega)
  have hiw_pos : 0 < iw.val := by have := leftNeighborRank_le_val G v iz iw; omega
  have hne_r : ∀ j : Fin (Fintype.card V), 0 < j.val → v j ≠ r := fun j hj ↦ by
    rw [← hv0']; exact v.injective.ne (Fin.ne_of_val_ne (by dsimp [i0]; omega))
  have hres_zq : (maResidualGraph G v k).Adj (v q) (v iz) :=
    ((maResidualGraph_adj_of_lt G v k hiz_q).mpr ⟨hadj_zq, by omega⟩).symm
  have hres_yq : (maResidualGraph G v k).Adj (v q) (v iy) :=
    ((maResidualGraph_adj_of_lt G v k hiy_q).mpr ⟨hadj_yq, by omega⟩).symm
  have hres_wz : (maResidualGraph G v k).Adj (v iz) (v iw) :=
    ((maResidualGraph_adj_of_lt G v k hiw_z).mpr ⟨hadj_wz, by omega⟩).symm
  by_cases hwy : iw ≠ iy
  · obtain ⟨hM, hcard⟩ := isMatchingEdgeSet_pair_of_distinct hadj_yq.symm hadj_wz.symm
      (v.injective.ne (ne_of_gt hiz_q)) (v.injective.ne (ne_of_gt (hiw_z.trans hiz_q)))
      (v.injective.ne (ne_of_lt hyz)) (v.injective.ne hwy.symm)
    refine ⟨v q, v iy, v iz, v iw,
      hvq_ne_r, hne_r iy (lt_trans hix_pos hxy), hne_r iz hiz_pos, hne_r iw hiw_pos,
      hM, hcard, hadj_zq.symm, maSpanningSubgraph G v k, ?_,
      isLocalVertexConnCert_maSpanningSubgraph hv k,
      isLocalEdgeConnCert_maSpanningSubgraph hv k⟩
    refine maSpanningSubgraph_le_deleteEdges_of_subset_maResidualGraph G v k fun e he ↦ ?_
    rcases he with rfl | he'
    · exact hres_yq
    · rw [Set.mem_singleton_iff.mp he']; exact hres_wz
  · push Not at hwy; subst hwy
    obtain ⟨hM, hcard⟩ := isMatchingEdgeSet_pair_of_distinct hadj_xq.symm hadj_wz.symm
      (v.injective.ne (ne_of_gt hiz_q)) (v.injective.ne (ne_of_gt hiy_q))
      (v.injective.ne (ne_of_lt (hxy.trans hyz))) (v.injective.ne (ne_of_lt hxy))
    refine ⟨v q, v ix, v iz, v iw,
      hvq_ne_r, hne_r ix hix_pos, hne_r iz hiz_pos, hne_r iw hiw_pos,
      hM, hcard, hadj_zq.symm, ?_⟩
    by_cases hxk : k ≤ d - 3
    · have hres_xq : (maResidualGraph G v k).Adj (v q) (v ix) :=
        ((maResidualGraph_adj_of_lt G v k hix_q).mpr ⟨hadj_xq, by omega⟩).symm
      refine ⟨maSpanningSubgraph G v k,
        maSpanningSubgraph_le_deleteEdges_of_subset_maResidualGraph G v k fun e he ↦ ?_,
        isLocalVertexConnCert_maSpanningSubgraph hv k,
        isLocalEdgeConnCert_maSpanningSubgraph hv k⟩
      rcases he with rfl | he'
      · exact hres_xq
      · rw [Set.mem_singleton_iff.mp he']; exact hres_wz
    · have hFk_xq : (iteratedOrderingForest G v (k - 1)).Adj (v q) (v ix) :=
        ((iteratedOrderingForest_adj_of_lt G v (k - 1) hix_q).mpr ⟨hadj_xq, by omega⟩).symm
      have hres1_zq : (maResidualGraph G v (k - 1)).Adj (v q) (v iz) :=
        ((maResidualGraph_adj_of_lt G v (k - 1) hiz_q).mpr ⟨hadj_zq, by omega⟩).symm
      let F' := (iteratedOrderingForest G v (k - 1)).deleteEdges {s(v q, v ix)} ⊔
        SimpleGraph.edge (v q) (v iz)
      have hF'_max : IsMaximalForest (maResidualGraph G v (k - 1)) F' :=
        isMaximalForest_swap_iteratedOrderingForest_last (by omega) hv (k - 1) hFk_xq hres1_zq
      have hF'_le : F' ≤ G :=
        ((isMaximalForest_iff.mp hF'_max).1).trans (maResidualGraph_le G v (k - 1))
      refine ⟨maSpanningSubgraph G v (k - 1) ⊔ F', ?_,
        isLocalVertexConnCert_maSpanningSubgraph_sup_of_isMaximalForest hv (by omega) hF'_max,
        isLocalEdgeConnCert_maSpanningSubgraph_sup_of_isMaximalForest hv (by omega) hF'_max⟩
      refine maSpanningSubgraph_sup_le_deleteEdges G v k hF'_le ?_ ?_
      · rw [Set.disjoint_left]; intro e he hspan
        rcases he with rfl | he'
        · have hspan' : (maSpanningSubgraph G v (k - 1)).Adj (v ix) (v q) := hspan.symm
          rw [maSpanningSubgraph_adj_of_lt G v (k - 1) hix_q] at hspan'; omega
        · rw [Set.mem_singleton_iff.mp he'] at hspan
          have hspan' : (maSpanningSubgraph G v (k - 1)).Adj (v iw) (v iz) := hspan.symm
          rw [maSpanningSubgraph_adj_of_lt G v (k - 1) hiw_z] at hspan'; omega
      · rw [Set.disjoint_left]; intro e he hF'e
        rcases he with rfl | he'
        · change F'.Adj (v q) (v ix) at hF'e
          rcases hF'e with h1 | h2
          · exact (deleteEdges_adj.mp h1).2 rfl
          · rcases (SimpleGraph.edge_adj (v q) (v iz) (v q) (v ix)).mp h2 with
              ⟨⟨_, hEq⟩ | ⟨hEq, _⟩, _⟩
            · exact v.injective.ne (ne_of_lt (hxy.trans hyz)) hEq
            · exact v.injective.ne (ne_of_lt hiz_q) hEq.symm
        · rw [Set.mem_singleton_iff.mp he'] at hF'e
          change F'.Adj (v iz) (v iw) at hF'e
          rcases hF'e with h1 | h2
          · have hFk : (iteratedOrderingForest G v (k - 1)).Adj (v iw) (v iz) :=
              (deleteEdges_adj.mp h1).1.symm
            rw [iteratedOrderingForest_adj_of_lt G v (k - 1) hiw_z] at hFk; omega
          · rcases (SimpleGraph.edge_adj (v q) (v iz) (v iz) (v iw)).mp h2 with
              ⟨⟨hEq, _⟩ | ⟨_, hEq⟩, _⟩
            · exact v.injective.ne (ne_of_lt hiz_q) hEq
            · exact v.injective.ne (ne_of_lt (hiw_z.trans hiz_q)) hEq

/-- **Cut-vertex component claim in Theorem 5.1** (Section 5, p. 12, lines 780–786):
if $H$ is a finite $2$-edge-connected simple graph with $|V(H)| \ge 2$ (hence $|V(H)| \ge 5$) and
$r \in V(H)$ is a vertex such that every $u \ne r$ has $d_H(u) \ge 4$, then $H$ contains a matching
$M$ of size $2$ avoiding $r$ such that $H - M$ is $2$-edge-connected. -/
theorem exists_two_matching_isEdgeConnected_deleteEdges_avoiding_root
    [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hH : H.IsEdgeConnected 2) (hn : 2 ≤ Fintype.card V) (r : V)
    (hdeg : ∀ u : V, u ≠ r → 4 ≤ H.degree u) :
    ∃ M : Finset (Sym2 V),
      IsMatchingEdgeSet H M ∧ #M = 2 ∧ r ∉ matchingVertFinset M ∧
      (H.deleteEdges (M : Set (Sym2 V))).IsEdgeConnected 2 := by
  obtain ⟨x₁, x₂, y₁, y₂, hx₁, hx₂, hy₁, hy₂, hM, hcard, _, C, hC_le, _, hC_edge⟩ :=
    exists_two_matching_cert_avoiding_root (le_rfl : 2 ≤ 2) hn r hdeg
  refine ⟨{s(x₁, x₂), s(y₁, y₂)}, hM, hcard, ?_,
    by simpa using (hC_edge.isEdgeConnected hH).mono hC_le⟩
  rw [mem_matchingVertFinset_iff]; rintro ⟨e, he, hre⟩
  rcases mem_insert.mp he with rfl | he'
  · rcases Sym2.mem_iff.mp hre with rfl | rfl
    · exact hx₁ rfl
    · exact hx₂ rfl
  · rw [mem_singleton.mp he'] at hre
    rcases Sym2.mem_iff.mp hre with rfl | rfl
    · exact hy₁ rfl
    · exact hy₂ rfl

/-- **First step of Theorem 5.3** (Section 5, p. 12, line 813):
if $G$ is a finite simple graph with $k \ge 2$, $|V| \ge 2$, and $d_G(u) \ge k + 2$ for all
$u \in V$, then there exist four pairwise distinct vertices $x_1, x_2, y_1, y_2 \in V$ and a
spanning subgraph $C \le G - \{s(x_1, x_2), s(y_1, y_2)\}$ such that
$M' = \{s(x_1, x_2), s(y_1, y_2)\}$ is a matching of size $2$ in $G$, $G.\mathrm{Adj}\, x_1\, y_1$,
and $C$ is both a local $k$-connectivity certificate and a local $k$-edge-connectivity certificate
of $G$. -/
theorem exists_two_matching_adj_cert
    [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) (hdeg : ∀ u : V, k + 2 ≤ G.degree u) :
    ∃ x₁ x₂ y₁ y₂ : V,
      IsMatchingEdgeSet G {s(x₁, x₂), s(y₁, y₂)} ∧
      #({s(x₁, x₂), s(y₁, y₂)} : Finset (Sym2 V)) = 2 ∧
      G.Adj x₁ y₁ ∧
      ∃ C : SimpleGraph V,
        C ≤ G.deleteEdges ({s(x₁, x₂), s(y₁, y₂)} : Set (Sym2 V)) ∧
        IsLocalVertexConnCert G C k ∧ IsLocalEdgeConnCert G C k := by
  obtain ⟨r⟩ := (inferInstance : Nonempty V)
  have := G.degree_lt_card_verts r; have := hdeg r
  obtain ⟨x₁, x₂, y₁, y₂, _, _, _, _, hM, hcard, hadj, C, hC⟩ :=
    exists_two_matching_cert_avoiding_root hk (by omega) r (fun u _ ↦ hdeg u)
  exact ⟨x₁, x₂, y₁, y₂, hM, hcard, hadj, C, hC⟩

/-! ### 3. Theorem 5.1: Removable Matchings of Size 3 in 2-Edge-Connected Graphs -/

private lemma exists_cut_of_not_isEdgeConnected_deleteEdges_singleton
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hG : G.IsEdgeConnected k) {u w : V}
    (hnot : ¬ (G.deleteEdges {s(u, w)}).IsEdgeConnected k) :
    ∃ X : Finset V, X.Nonempty ∧ Xᶜ.Nonempty ∧ cutDegree G X = k ∧ w ∈ X ∧ u ∉ X := by
  classical
  rw [isEdgeConnected_iff_forall_cutDegree] at hG hnot
  push Not at hnot
  obtain ⟨Y, hYne, hYc, hlt⟩ := hnot
  have hGY : k ≤ cutDegree G Y := hG Y hYne hYc
  have hEq_bdy : (G.deleteEdges {s(u, w)}).edgeBoundaryFinset Y =
      (G.edgeBoundaryFinset Y).erase s(u, w) := by
    ext p
    simp only [mem_edgeBoundaryFinset_iff, edgeSet_deleteEdges, Set.mem_singleton_iff,
      Set.mem_sdiff, Finset.mem_erase]
    tauto
  have hmem : s(u, w) ∈ G.edgeBoundaryFinset Y := by
    by_contra hnotMem
    have hEq : cutDegree (G.deleteEdges {s(u, w)}) Y = cutDegree G Y := by
      rw [cutDegree_def, cutDegree_def, hEq_bdy, Finset.erase_eq_of_notMem hnotMem]
    omega
  have hadd : cutDegree (G.deleteEdges {s(u, w)}) Y + 1 = cutDegree G Y := by
    rw [cutDegree_def, cutDegree_def, hEq_bdy, Finset.card_erase_add_one hmem]
  have hYk : cutDegree G Y = k := by omega
  obtain ⟨_, (⟨huY, hwY⟩ | ⟨hwY, huY⟩)⟩ := sym2_mem_edgeBoundaryFinset_iff.mp hmem
  · exact ⟨Yᶜ, hYc, by rwa [compl_compl], by rw [cutDegree_compl, hYk],
      mem_compl.mpr hwY, by simpa using huY⟩
  · exact ⟨Y, hYne, hYc, hYk, hwY, huY⟩

private lemma exists_minimal_subset_cutDegree_eq
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {U C : Finset V} (hCk : cutDegree G C = k)
    {u₀ v₀ : V} (hu₀ : u₀ ∈ C ∩ U) (hv₀ : v₀ ∈ Cᶜ ∩ U) (huv₀ : G.Adj u₀ v₀) :
    ∃ A : Finset V, A ⊆ C ∧ cutDegree G A = k ∧
      (∃ u ∈ A ∩ U, ∃ v ∈ Aᶜ ∩ U, G.Adj u v) ∧
      ∀ A' : Finset V, A'.Nonempty → A' ⊂ A → cutDegree G A' = k →
        ∀ x ∈ A' ∩ U, ∀ y ∈ A'ᶜ ∩ U, ¬ G.Adj x y := by
  suffices ∀ n : ℕ, ∀ C : Finset V, #C = n → cutDegree G C = k →
      (∃ u₀ ∈ C ∩ U, ∃ v₀ ∈ Cᶜ ∩ U, G.Adj u₀ v₀) →
      ∃ A : Finset V, A ⊆ C ∧ cutDegree G A = k ∧
        (∃ u ∈ A ∩ U, ∃ v ∈ Aᶜ ∩ U, G.Adj u v) ∧
        ∀ A' : Finset V, A'.Nonempty → A' ⊂ A → cutDegree G A' = k →
          ∀ x ∈ A' ∩ U, ∀ y ∈ A'ᶜ ∩ U, ¬ G.Adj x y from
    this #C C rfl hCk ⟨u₀, hu₀, v₀, hv₀, huv₀⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro C hcard hCk hex
    by_cases hmin : ∀ A' : Finset V, A'.Nonempty → A' ⊂ C → cutDegree G A' = k →
        ∀ x ∈ A' ∩ U, ∀ y ∈ A'ᶜ ∩ U, ¬ G.Adj x y
    · exact ⟨C, Subset.rfl, hCk, hex, hmin⟩
    · push Not at hmin
      obtain ⟨A', _, hssub, hA'k, x, hx, y, hy, hxy⟩ := hmin
      obtain ⟨A, hAA', hAk, hexA, hminA⟩ :=
        ih #A' (hcard ▸ Finset.card_lt_card hssub) A' rfl hA'k ⟨x, hx, y, hy, hxy⟩
      exact ⟨A, hAA'.trans hssub.subset, hAk, hexA, hminA⟩

private lemma exists_removable_edge_in_induce_of_card_compl_le_four
    [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ}
    (hk : 2 ≤ k) (hH : H.IsEdgeConnected k) {U : Finset V} (hUc : #Uᶜ ≤ 4)
    {u₀ v₀ : V} (hu₀ : u₀ ∈ U) (hv₀ : v₀ ∈ U) (huv₀ : H.Adj u₀ v₀)
    (hdegU : ∀ u ∈ U, k + 2 ≤ H.degree u)
    (hdegW : ∀ w ∈ Uᶜ, k + 1 ≤ H.degree w) :
    ∃ x ∈ U, ∃ y ∈ U, H.Adj x y ∧ (H.deleteEdges {s(x, y)}).IsEdgeConnected k := by
  by_contra hnot
  have hno : ∀ x ∈ U, ∀ y ∈ U, H.Adj x y → ¬ (H.deleteEdges {s(x, y)}).IsEdgeConnected k :=
    fun x hx y hy hxy hconn ↦ hnot ⟨x, hx, y, hy, hxy, hconn⟩
  obtain ⟨X, _, _, hXk, hv₀X, hu₀X⟩ :=
    exists_cut_of_not_isEdgeConnected_deleteEdges_singleton hH (hno u₀ hu₀ v₀ hv₀ huv₀)
  have hpart : #(X \ U) + #(Xᶜ \ U) = #Uᶜ := by
    rw [← Finset.card_union_of_disjoint
      (disjoint_compl_right.mono sdiff_subset sdiff_subset)]
    congr 1; ext z; simp only [mem_union, mem_sdiff, mem_compl]; tauto
  have hexC : ∃ C : Finset V, cutDegree H C = k ∧ #(C \ U) ≤ 2 ∧
      ∃ a ∈ C ∩ U, ∃ b ∈ Cᶜ ∩ U, H.Adj a b := by
    by_cases hle : #(X \ U) ≤ 2
    · exact ⟨X, hXk, hle, v₀, mem_inter.mpr ⟨hv₀X, hv₀⟩,
        u₀, mem_inter.mpr ⟨mem_compl.mpr hu₀X, hu₀⟩, huv₀.symm⟩
    · exact ⟨Xᶜ, by rw [cutDegree_compl, hXk], by omega,
        u₀, mem_inter.mpr ⟨mem_compl.mpr hu₀X, hu₀⟩,
        v₀, mem_inter.mpr ⟨by simpa using hv₀X, hv₀⟩, huv₀⟩
  obtain ⟨C, hCk, hCU, a, ha, b, hb, hab⟩ := hexC
  obtain ⟨A, hAC, hAk, ⟨u, huAU, _, _, _⟩, hmin⟩ :=
    exists_minimal_subset_cutDegree_eq hCk ha hb hab
  have hiso : ∀ w₁ ∈ A ∩ U, ∀ w₂ ∈ A ∩ U, ¬ H.Adj w₁ w₂ := fun w₁ hw₁ w₂ hw₂ ↦
    isIsolated_induce_inter_of_minimal_cutDegree_eq hH hno hAk hmin hw₁ hw₂
  have hAU_le : #(A \ U) ≤ 2 :=
    (Finset.card_le_card (sdiff_subset_sdiff hAC Subset.rfl)).trans hCU
  have hdisj_AU : Disjoint (A ∩ U) (A \ U) :=
    Finset.disjoint_left.mpr fun z hz1 hz2 ↦ (mem_sdiff.mp hz2).2 (mem_inter.mp hz1).2
  have hAU_eq : (A ∩ U) ∪ (A \ U) = A := by
    ext z; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have hA_split : ∀ z : V, setDegree H z A = setDegree H z (A ∩ U) + setDegree H z (A \ U) :=
    fun z ↦ by rw [← setDegree_add_setDegree_disjoint H z hdisj_AU, hAU_eq]
  have hw_compl_ge : ∀ w ∈ A ∩ U, k ≤ setDegree H w Aᶜ ∧ 2 ≤ setDegree H w (A \ U) :=
      fun w hwAU ↦ by
    obtain ⟨hwA, hwU⟩ := mem_inter.mp hwAU
    have hiso_w : setDegree H w (A ∩ U) = 0 := by
      simp only [setDegree_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
        mem_inter, mem_neighborFinset]
      exact fun z ⟨hzw, hzA, hzU⟩ ↦ hiso w hwAU z (mem_inter.mpr ⟨hzA, hzU⟩) hzw
    have hle_AU : setDegree H w (A \ U) ≤ 2 := (setDegree_le_card H w (A \ U)).trans hAU_le
    have hle_Ac : setDegree H w Aᶜ ≤ k := by
      rw [← hAk, cutDegree_eq_sum_setDegree_compl]
      exact Finset.single_le_sum (f := fun v ↦ setDegree H v Aᶜ) (fun _ _ ↦ Nat.zero_le _) hwA
    have := setDegree_add_setDegree_compl H w A; have := hA_split w; have := hdegU w hwU; omega
  obtain ⟨huA, huU⟩ := mem_inter.mp huAU
  obtain ⟨hu_Ac_ge, hu_AU_ge⟩ := hw_compl_ge u huAU
  have hAU_card : #(A \ U) = 2 := by have := setDegree_le_card H u (A \ U); omega
  have hsum_erase : ∑ z ∈ A.erase u, setDegree H z Aᶜ = 0 := by
    have hsum := cutDegree_eq_sum_setDegree_compl H A
    rw [← Finset.add_sum_erase A (fun z ↦ setDegree H z Aᶜ) huA] at hsum; omega
  have herase_zero : ∀ z ∈ A.erase u, setDegree H z Aᶜ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp hsum_erase
  have hAiU_eq : A ∩ U = {u} := by
    ext w; simp only [mem_singleton]
    refine ⟨fun hwAU ↦ by_contra fun hwu ↦ ?_, fun hEq ↦ hEq ▸ huAU⟩
    have := herase_zero w (mem_erase.mpr ⟨hwu, (mem_inter.mp hwAU).1⟩)
    have := (hw_compl_ge w hwAU).1; omega
  obtain ⟨z, hzAU⟩ : (A \ U).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨hzA, hzU⟩ := mem_sdiff.mp hzAU
  have hzu : z ≠ u := fun hEq ↦ hzU (hEq ▸ huU)
  have hz_Ac : setDegree H z Aᶜ = 0 := herase_zero z (mem_erase.mpr ⟨hzu, hzA⟩)
  have hz_AiU : setDegree H z (A ∩ U) ≤ 1 := by
    rw [hAiU_eq]; exact (setDegree_le_card H z {u}).trans (by simp)
  have hz_AU : setDegree H z (A \ U) ≤ 1 := by
    have hEq : setDegree H z (A \ U) = setDegree H z ((A \ U).erase z) := by
      rw [setDegree_def, setDegree_def]; congr 1; ext w
      simp only [mem_inter, mem_neighborFinset, mem_erase]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h1.ne', h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [hEq]; exact (setDegree_le_card H z ((A \ U).erase z)).trans
      (by rw [Finset.card_erase_of_mem hzAU, hAU_card])
  have := setDegree_add_setDegree_compl H z A; have := hA_split z
  have := hdegW z (mem_compl.mpr hzU); omega

private lemma isEdgeConnected_two_of_minDegree_three_of_indep_compl
    [Fintype V] {G' : SimpleGraph V} [DecidableRel G'.Adj]
    {W : Finset V} (hW : #W = 4) (hdeg : ∀ v : V, 3 ≤ G'.degree v)
    (hindep : ∀ a ∉ W, ∀ b ∉ W, ¬ G'.Adj a b) :
    G'.IsEdgeConnected 2 := by
  classical
  have hcut_side : ∀ X : Finset V, X.Nonempty → #(X ∩ W) ≤ 2 → 2 ≤ cutDegree G' X :=
      fun X hXne hXW ↦ by
    have hU_compl : ∀ z ∈ X \ W, 3 ≤ #(X ∩ W) + setDegree G' z Xᶜ := fun z hz ↦ by
      obtain ⟨hzX, hzW⟩ := mem_sdiff.mp hz
      have hsub : G'.neighborFinset z ∩ X ⊆ X ∩ W := fun w hw ↦ by
        obtain ⟨hwN, hwX⟩ := mem_inter.mp hw
        have hzw : G'.Adj z w := (G'.mem_neighborFinset z w).mp hwN
        exact mem_inter.mpr ⟨hwX, by_contra fun hwW ↦ hindep z hzW w hwW hzw⟩
      have hle : setDegree G' z X ≤ #(X ∩ W) := by
        rw [setDegree_def]; exact Finset.card_le_card hsub
      have := setDegree_add_setDegree_compl G' z X; have := hdeg z; omega
    have hX_part : #(X \ W) + #(X ∩ W) = #X := Finset.card_sdiff_add_card_inter X W
    have herase_sub : ∀ w ∈ X, G'.neighborFinset w ∩ X ⊆ X.erase w := fun w _ y hy ↦ by
      obtain ⟨hyN, hyX⟩ := mem_inter.mp hy
      exact mem_erase.mpr ⟨((G'.mem_neighborFinset w y).mp hyN).ne', hyX⟩
    by_cases hXU : (X \ W).Nonempty
    · obtain ⟨z, hz⟩ := hXU
      have hzX : z ∈ X := (mem_sdiff.mp hz).1
      have hz_ineq := hU_compl z hz
      have hz_le_cut : setDegree G' z Xᶜ ≤ cutDegree G' X := by
        rw [cutDegree_eq_sum_setDegree_compl]
        exact Finset.single_le_sum (f := fun v ↦ setDegree G' v Xᶜ) (fun _ _ ↦ Nat.zero_le _) hzX
      by_cases hXW1 : #(X ∩ W) ≤ 1
      · omega
      · by_cases hXU2 : 2 ≤ #(X \ W)
        · obtain ⟨z₁, z₂, hz₁, hz₂, hne⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < #(X \ W))
          have h1 := hU_compl z₁ hz₁; have h2 := hU_compl z₂ hz₂
          have hpair_sub : ({z₁, z₂} : Finset V) ⊆ X := fun v hv ↦ by
            rcases mem_insert.mp hv with rfl | hv'
            · exact (mem_sdiff.mp hz₁).1
            · rw [mem_singleton.mp hv']; exact (mem_sdiff.mp hz₂).1
          have hsum_le : ∑ v ∈ ({z₁, z₂} : Finset V), setDegree G' v Xᶜ ≤ cutDegree G' X := by
            rw [cutDegree_eq_sum_setDegree_compl]
            exact Finset.sum_le_sum_of_subset_of_nonneg hpair_sub (fun _ _ _ ↦ Nat.zero_le _)
          rw [Finset.sum_pair hne] at hsum_le; omega
        · have hpos : 1 ≤ #(X \ W) := Finset.card_pos.mpr ⟨z, hz⟩
          have hX_card : #X = 3 := by omega
          obtain ⟨w, hw⟩ : (X ∩ W).Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨hwX, hwW⟩ := mem_inter.mp hw
          have hzw : z ≠ w := fun hEq ↦ (mem_sdiff.mp hz).2 (hEq ▸ hwW)
          have hw_X : setDegree G' w X ≤ 2 := by
            rw [setDegree_def]
            exact (Finset.card_le_card (herase_sub w hwX)).trans
              (by rw [Finset.card_erase_of_mem hwX, hX_card])
          have hw_tot := setDegree_add_setDegree_compl G' w X; have hdw := hdeg w
          have hpair_sub : ({z, w} : Finset V) ⊆ X := fun v hv ↦ by
            rcases mem_insert.mp hv with rfl | hv'
            · exact hzX
            · rw [mem_singleton.mp hv']; exact hwX
          have hsum_le : ∑ v ∈ ({z, w} : Finset V), setDegree G' v Xᶜ ≤ cutDegree G' X := by
            rw [cutDegree_eq_sum_setDegree_compl]
            exact Finset.sum_le_sum_of_subset_of_nonneg hpair_sub (fun _ _ _ ↦ Nat.zero_le _)
          rw [Finset.sum_pair hzw] at hsum_le; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hXU
      have hXU_card : #(X \ W) = 0 := by rw [hXU, card_empty]
      obtain ⟨w, hwX⟩ := hXne
      have hw_X : setDegree G' w X ≤ 1 := by
        rw [setDegree_def]
        have hcard_er : #(X.erase w) = #X - 1 := Finset.card_erase_of_mem hwX
        have hle := Finset.card_le_card (herase_sub w hwX); omega
      have hw_tot := setDegree_add_setDegree_compl G' w X; have hdw := hdeg w
      have hw_le_cut : setDegree G' w Xᶜ ≤ cutDegree G' X := by
        rw [cutDegree_eq_sum_setDegree_compl]
        exact Finset.single_le_sum (f := fun v ↦ setDegree G' v Xᶜ) (fun _ _ ↦ Nat.zero_le _) hwX
      omega
  change G'.IsEdgeConnected ((2 : ℕ) : ℕ∞)
  rw [isEdgeConnected_iff_forall_cutDegree]
  intro X hXne hXc
  have hW_part : #(X ∩ W) + #(Xᶜ ∩ W) = #W := by
    rw [← Finset.card_union_of_disjoint
      (disjoint_compl_right.mono inter_subset_left inter_subset_left)]
    congr 1; ext w; simp only [mem_union, mem_inter, mem_compl]; tauto
  by_cases hle : #(X ∩ W) ≤ 2
  · exact hcut_side X hXne hle
  · rw [← cutDegree_compl G' X]; exact hcut_side Xᶜ hXc (by omega)

private lemma degree_le_degree_deleteEdges_add_one [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {M : Finset (Sym2 V)}
    [DecidableRel (G.deleteEdges (M : Set (Sym2 V))).Adj]
    (hM : IsMatchingEdgeSet G M) (z : V) :
    G.degree z ≤ (G.deleteEdges (M : Set (Sym2 V))).degree z + 1 := by
  classical
  obtain ⟨_, hdisj⟩ := isMatchingEdgeSet_iff.mp hM
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  set A := (G.deleteEdges (M : Set (Sym2 V))).neighborFinset z
  set B := (G.neighborFinset z).filter fun w ↦ s(z, w) ∈ M
  have hsub : G.neighborFinset z ⊆ A ∪ B := fun w hwN ↦ by
    have hadj : G.Adj z w := (G.mem_neighborFinset z w).mp hwN
    by_cases hmem : s(z, w) ∈ M
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hwN, hmem⟩))
    · exact mem_union.mpr (Or.inl
        (((G.deleteEdges (M : Set (Sym2 V))).mem_neighborFinset z w).mpr
          (deleteEdges_adj.mpr ⟨hadj, hmem⟩)))
  have hB_le : #B ≤ 1 := Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ by
    obtain ⟨hw₁N, hw₁M⟩ := mem_filter.mp hw₁
    obtain ⟨_, hw₂M⟩ := mem_filter.mp hw₂
    have hadj₁ : G.Adj z w₁ := (G.mem_neighborFinset z w₁).mp hw₁N
    rcases Sym2.eq_iff.mp (hdisj s(z, w₁) hw₁M s(z, w₂) hw₂M z
      (Sym2.mem_mk_left z w₁) (Sym2.mem_mk_left z w₂)) with ⟨_, hw12⟩ | ⟨_, hzw₁⟩
    · exact hw12
    · exact absurd hzw₁.symm hadj₁.ne
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le A B).trans (Nat.add_le_add_left hB_le #A))

private lemma degree_deleteEdges_of_notMem_matchingVertFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V))
    [DecidableRel (G.deleteEdges (M : Set (Sym2 V))).Adj]
    {z : V} (hz : z ∉ matchingVertFinset M) :
    (G.deleteEdges (M : Set (Sym2 V))).degree z = G.degree z := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  congr 1; ext w
  simp only [mem_neighborFinset, deleteEdges_adj, Finset.mem_coe, and_iff_left_iff_imp]
  exact fun _ hmem ↦ hz (mem_matchingVertFinset_iff.mpr ⟨s(z, w), hmem, Sym2.mem_mk_left z w⟩)

private lemma isMatchingEdgeSet_insert_of_notMem [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsMatchingEdgeSet G M)
    {x y : V} (hx : x ∉ matchingVertFinset M) (hy : y ∉ matchingVertFinset M) (hxy : G.Adj x y) :
    IsMatchingEdgeSet G (insert s(x, y) M) ∧ #(insert s(x, y) M) = #M + 1 := by
  obtain ⟨hsub, hdisj⟩ := isMatchingEdgeSet_iff.mp hM
  have hnotMem : s(x, y) ∉ M := fun hmem ↦
    hx (mem_matchingVertFinset_iff.mpr ⟨s(x, y), hmem, Sym2.mem_mk_left x y⟩)
  refine ⟨isMatchingEdgeSet_iff.mpr ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ v hv₁ hv₂ ↦ ?_⟩,
    Finset.card_insert_of_notMem hnotMem⟩
  · rcases mem_insert.mp he with rfl | heM
    · exact hxy
    · exact hsub heM
  · rcases mem_insert.mp he₁ with rfl | he₁M <;> rcases mem_insert.mp he₂ with rfl | he₂M
    · rfl
    · rcases Sym2.mem_iff.mp hv₁ with rfl | rfl
      · exact (hx (mem_matchingVertFinset_iff.mpr ⟨e₂, he₂M, hv₂⟩)).elim
      · exact (hy (mem_matchingVertFinset_iff.mpr ⟨e₂, he₂M, hv₂⟩)).elim
    · rcases Sym2.mem_iff.mp hv₂ with rfl | rfl
      · exact (hx (mem_matchingVertFinset_iff.mpr ⟨e₁, he₁M, hv₁⟩)).elim
      · exact (hy (mem_matchingVertFinset_iff.mpr ⟨e₁, he₁M, hv₁⟩)).elim
    · exact hdisj e₁ he₁M e₂ he₂M v hv₁ hv₂

/-- **Theorem 5.1** (, Section 5, p. 12):
let $G = (V, E)$ be a finite $2$-edge-connected simple graph with $|V| \ge 6$ and $d_G(v) \ge 4$
for all $v \in V$. Then $G$ contains a matching $M$ with $|M| = 3$ such that $G - M$ is
$2$-edge-connected. -/
theorem exists_three_matching_isEdgeConnected_deleteEdges
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsEdgeConnected 2) (hcard : 6 ≤ Fintype.card V) (hdeg : ∀ v : V, 4 ≤ G.degree v) :
    ∃ M : Finset (Sym2 V), IsMatchingEdgeSet G M ∧ #M = 3 ∧
      (G.deleteEdges (M : Set (Sym2 V))).IsEdgeConnected 2 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x₁, x₂, y₁, y₂, hM', hM'_card, _, C, hC_le, _, hC_edge⟩ :=
    exists_two_matching_adj_cert (le_rfl : 2 ≤ 2) hdeg
  set M' : Finset (Sym2 V) := {s(x₁, x₂), s(y₁, y₂)}
  set H := G.deleteEdges (M' : Set (Sym2 V))
  have hH_conn : H.IsEdgeConnected 2 := by
    simpa [H, M'] using (hC_edge.isEdgeConnected hG).mono hC_le
  set W := matchingVertFinset M'
  set U := Wᶜ
  have hW_card : #W = 4 := by rw [card_matchingVertFinset hM', hM'_card]
  have hUc_card : #Uᶜ = 4 := by rwa [compl_compl]
  have hdegU : ∀ u ∈ U, 2 + 2 ≤ H.degree u := fun u hu ↦ by
    rw [degree_deleteEdges_of_notMem_matchingVertFinset G M' (mem_compl.mp hu)]; exact hdeg u
  have hdegW : ∀ w ∈ Uᶜ, 2 + 1 ≤ H.degree w := fun w _ ↦ by
    have := degree_le_degree_deleteEdges_add_one G hM' w; have := hdeg w; dsimp only [H]; omega
  by_cases hedge : ∃ u₀ ∈ U, ∃ v₀ ∈ U, H.Adj u₀ v₀
  · obtain ⟨u₀, hu₀, v₀, hv₀, huv₀⟩ := hedge
    obtain ⟨x, hxU, y, hyU, hxyH, hH'_conn⟩ :=
      exists_removable_edge_in_induce_of_card_compl_le_four (le_rfl : 2 ≤ 2) hH_conn
        hUc_card.le hu₀ hv₀ huv₀ hdegU hdegW
    obtain ⟨hM, hM_card⟩ := isMatchingEdgeSet_insert_of_notMem hM' (mem_compl.mp hxU)
      (mem_compl.mp hyU) (deleteEdges_adj.mp hxyH).1
    refine ⟨insert s(x, y) M', hM, by omega, ?_⟩
    have hEq_graph : G.deleteEdges ((insert s(x, y) M' : Finset (Sym2 V)) : Set (Sym2 V)) =
        H.deleteEdges {s(x, y)} := by
      rw [Finset.coe_insert, Set.insert_eq, Set.union_comm, ← deleteEdges_deleteEdges]
    rwa [hEq_graph]
  · push Not at hedge
    have hindepG : ∀ a ∉ W, ∀ b ∉ W, ¬ G.Adj a b := fun a ha b hb hab ↦
      hedge a (mem_compl.mpr ha) b (mem_compl.mpr hb) (deleteEdges_adj.mpr ⟨hab, fun hmem ↦
        ha (mem_matchingVertFinset_iff.mpr ⟨s(a, b), hmem, Sym2.mem_mk_left a b⟩)⟩)
    have hWU_card : #W + #U = Fintype.card V := card_add_card_compl W
    obtain ⟨u₁, u₂, hu₁U, hu₂U, hu12⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < #U)
    have hu₁W : u₁ ∉ W := mem_compl.mp hu₁U
    have hu₂W : u₂ ∉ W := mem_compl.mp hu₂U
    have hW_sub_N : ∀ u ∈ U, W ⊆ G.neighborFinset u := fun u hu ↦ by
      have hU_zero : setDegree G u Wᶜ = 0 := by
        simp only [setDegree_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
          mem_inter, mem_neighborFinset]
        exact fun z ⟨huz, hzU⟩ ↦ hindepG u (mem_compl.mp hu) z (mem_compl.mp hzU) huz
      have := setDegree_add_setDegree_compl G u W; have := setDegree_le_card G u W
      have := hdeg u
      have hEq : G.neighborFinset u ∩ W = W :=
        Finset.eq_of_subset_of_card_le inter_subset_right (by rw [← setDegree_def]; omega)
      rw [← hEq]; exact inter_subset_left
    have hx₁W : x₁ ∈ W :=
      mem_matchingVertFinset_iff.mpr ⟨s(x₁, x₂), by simp [M'], Sym2.mem_mk_left x₁ x₂⟩
    have hx₂W : x₂ ∈ W :=
      mem_matchingVertFinset_iff.mpr ⟨s(x₁, x₂), by simp [M'], Sym2.mem_mk_right x₁ x₂⟩
    have hy₁W : y₁ ∈ W :=
      mem_matchingVertFinset_iff.mpr ⟨s(y₁, y₂), by simp [M'], Sym2.mem_mk_left y₁ y₂⟩
    have hy₂W : y₂ ∈ W :=
      mem_matchingVertFinset_iff.mpr ⟨s(y₁, y₂), by simp [M'], Sym2.mem_mk_right y₁ y₂⟩
    have hu₁x₁ : G.Adj u₁ x₁ := (G.mem_neighborFinset u₁ x₁).mp (hW_sub_N u₁ hu₁U hx₁W)
    have hu₂x₂ : G.Adj u₂ x₂ := (G.mem_neighborFinset u₂ x₂).mp (hW_sub_N u₂ hu₂U hx₂W)
    have hy₁y₂ : G.Adj y₁ y₂ :=
      (isMatchingEdgeSet_iff.mp hM').1 (mem_insert_of_mem (mem_singleton_self s(y₁, y₂)))
    have hx₁x₂ : G.Adj x₁ x₂ :=
      (isMatchingEdgeSet_iff.mp hM').1 (mem_insert_self s(x₁, x₂) {s(y₁, y₂)})
    have hdisj' := (isMatchingEdgeSet_iff.mp hM').2
    have hne_edges : s(x₁, x₂) ≠ s(y₁, y₂) := fun hEq ↦ by
      have h1 : #({s(x₁, x₂), s(y₁, y₂)} : Finset (Sym2 V)) = 2 := hM'_card
      rw [hEq, Finset.pair_eq_singleton, Finset.card_singleton] at h1; omega
    have hx₁_ne_y₁ : x₁ ≠ y₁ := fun hEq ↦ hne_edges (hdisj' s(x₁, x₂) (by simp [M'])
      s(y₁, y₂) (by simp [M']) x₁ (Sym2.mem_mk_left x₁ x₂) (hEq ▸ Sym2.mem_mk_left y₁ y₂))
    have hx₁_ne_y₂ : x₁ ≠ y₂ := fun hEq ↦ hne_edges (hdisj' s(x₁, x₂) (by simp [M'])
      s(y₁, y₂) (by simp [M']) x₁ (Sym2.mem_mk_left x₁ x₂) (hEq ▸ Sym2.mem_mk_right y₁ y₂))
    have hx₂_ne_y₁ : x₂ ≠ y₁ := fun hEq ↦ hne_edges (hdisj' s(x₁, x₂) (by simp [M'])
      s(y₁, y₂) (by simp [M']) x₂ (Sym2.mem_mk_right x₁ x₂) (hEq ▸ Sym2.mem_mk_left y₁ y₂))
    have hx₂_ne_y₂ : x₂ ≠ y₂ := fun hEq ↦ hne_edges (hdisj' s(x₁, x₂) (by simp [M'])
      s(y₁, y₂) (by simp [M']) x₂ (Sym2.mem_mk_right x₁ x₂) (hEq ▸ Sym2.mem_mk_right y₁ y₂))
    obtain ⟨hM₂, hM₂_card⟩ := isMatchingEdgeSet_pair_of_distinct hu₂x₂ hy₁y₂
      (fun hEq ↦ hu₂W (hEq ▸ hy₁W)) (fun hEq ↦ hu₂W (hEq ▸ hy₂W)) hx₂_ne_y₁ hx₂_ne_y₂
    have hu₁_not_M₂ : u₁ ∉ matchingVertFinset ({s(u₂, x₂), s(y₁, y₂)} : Finset (Sym2 V)) := by
      rw [mem_matchingVertFinset_iff]; rintro ⟨e, he, hue⟩
      rcases mem_insert.mp he with rfl | he'
      · rcases Sym2.mem_iff.mp hue with rfl | rfl
        · exact hu12 rfl
        · exact hu₁W hx₂W
      · rw [mem_singleton.mp he'] at hue
        rcases Sym2.mem_iff.mp hue with rfl | rfl
        · exact hu₁W hy₁W
        · exact hu₁W hy₂W
    have hx₁_not_M₂ : x₁ ∉ matchingVertFinset ({s(u₂, x₂), s(y₁, y₂)} : Finset (Sym2 V)) := by
      rw [mem_matchingVertFinset_iff]; rintro ⟨e, he, hxe⟩
      rcases mem_insert.mp he with rfl | he'
      · rcases Sym2.mem_iff.mp hxe with rfl | rfl
        · exact hu₂W hx₁W
        · exact hx₁x₂.ne rfl
      · rw [mem_singleton.mp he'] at hxe
        rcases Sym2.mem_iff.mp hxe with rfl | rfl
        · exact hx₁_ne_y₁ rfl
        · exact hx₁_ne_y₂ rfl
    obtain ⟨hM₃, hM₃_card⟩ :=
      isMatchingEdgeSet_insert_of_notMem hM₂ hu₁_not_M₂ hx₁_not_M₂ hu₁x₁
    set M₃ : Finset (Sym2 V) := insert s(u₁, x₁) {s(u₂, x₂), s(y₁, y₂)}
    refine ⟨M₃, hM₃, by omega,
      isEdgeConnected_two_of_minDegree_three_of_indep_compl hW_card (fun v ↦ ?_)
        fun a ha b hb hab ↦ hindepG a ha b hb (deleteEdges_adj.mp hab).1⟩
    have := degree_le_degree_deleteEdges_add_one G hM₃ v; have := hdeg v; omega

/-- **Theorem 5.1 (`minDegree` formulation)** (, Section 5, p. 12):
let $G = (V, E)$ be a finite $2$-edge-connected simple graph with $|V| \ge 6$ and
$\delta(G) \ge 4$. Then $G$ contains a matching $M$ with $|M| = 3$ such that $G - M$ is
$2$-edge-connected. -/
theorem exists_three_matching_isEdgeConnected_deleteEdges_of_minDegree
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsEdgeConnected 2) (hcard : 6 ≤ Fintype.card V)
    (hmin : 4 ≤ G.minDegree) :
    ∃ M : Finset (Sym2 V), IsMatchingEdgeSet G M ∧ #M = 3 ∧
      (G.deleteEdges (M : Set (Sym2 V))).IsEdgeConnected 2 :=
  exists_three_matching_isEdgeConnected_deleteEdges hG hcard
    (fun v ↦ hmin.trans (G.minDegree_le_degree v))

/-! ### 4. Theorem 5.3: Removable Matchings of Size 3 in $k$-Connected Graphs ($k \ge 3$) -/

private lemma le_of_isPath_sub_orderingForest
    {G' F₀ : SimpleGraph V} {n : ℕ} (u : Fin n ≃ V) (hF₀ : F₀ ≤ orderingForest G' u) :
    ∀ {x y : V} (p : F₀.Walk x y), p.IsPath →
      (∀ w : V, F₀.Adj x w → u.symm w < u.symm x → w ∉ p.support) → u.symm x ≤ u.symm y := by
  intro x y p
  induction p with
  | nil => intro _ _; exact le_rfl
  | @cons x z y hxz q ih =>
    intro hp hno
    obtain ⟨hq, hx_not_q⟩ := (Walk.cons_isPath_iff hxz q).mp hp
    have hxz_lt : u.symm x < u.symm z := by
      rcases lt_trichotomy (u.symm x) (u.symm z) with hlt | hEq | hgt
      · exact hlt
      · exact absurd (u.symm.injective hEq) hxz.ne
      · exact (hno z hxz hgt
          (Walk.support_cons _ _ ▸ List.mem_cons_of_mem x q.start_mem_support)).elim
    have hno_z : ∀ w : V, F₀.Adj z w → u.symm w < u.symm z → w ∉ q.support := fun w hzw hwz ↦ by
      have h1 : (orderingForest G' u).Adj (u (u.symm x)) (u (u.symm z)) := by simpa using hF₀ hxz
      have h2 : (orderingForest G' u).Adj (u (u.symm w)) (u (u.symm z)) := by
        simpa using (hF₀ hzw).symm
      rw [u.symm.injective (orderingForest_left_neighbor_unique G' u hwz hxz_lt h2 h1)]
      exact hx_not_q
    exact hxz_lt.le.trans (ih hq hno_z)

private lemma exists_first_step_of_reachable_deleteEdges_parent
    {G' : SimpleGraph V} {n : ℕ} (u : Fin n ≃ V) {iv jz : Fin n} (hjz : jz < iv)
    (hadj_zv : (orderingForest G' u).Adj (u jz) (u iv)) {y : V} (hne : y ≠ u iv)
    (hreach : ((orderingForest G' u).deleteEdges {s(u iv, u jz)}).Reachable (u iv) y) :
    ∃ z₁ : V, (orderingForest G' u).Adj (u iv) z₁ ∧ iv < u.symm z₁ ∧ u.symm z₁ ≤ u.symm y ∧
      (z₁ = y ∨ ∃ z₂ : V, (orderingForest G' u).Adj z₁ z₂ ∧
        u.symm z₁ < u.symm z₂ ∧ u.symm z₂ ≤ u.symm y) := by
  classical
  set F := orderingForest G' u
  set F₀ := F.deleteEdges {s(u iv, u jz)}
  have hF₀_le : F₀ ≤ F := deleteEdges_le _
  have hno_left_iv : ∀ w : V, F₀.Adj (u iv) w → ¬ (u.symm w < iv) := fun w hvw hw_lt ↦ by
    obtain ⟨hF_vw, hne_e⟩ := deleteEdges_adj.mp hvw
    have h1 : F.Adj (u (u.symm w)) (u iv) := by simpa using hF_vw.symm
    have hEq := orderingForest_left_neighbor_unique G' u hw_lt hjz h1 hadj_zv
    have hw_eq : w = u jz := by rw [← u.apply_symm_apply w, hEq]
    exact hne_e (hw_eq ▸ Set.mem_singleton s(u iv, u jz))
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ z₁ _ hvz₁ q =>
    obtain ⟨hq, hiv_not_q⟩ := (Walk.cons_isPath_iff hvz₁ q).mp hp
    have hiv_z₁ : iv < u.symm z₁ := by
      rcases lt_trichotomy iv (u.symm z₁) with hlt | hEq | hgt
      · exact hlt
      · exact absurd (by rw [hEq, u.apply_symm_apply]) hvz₁.ne
      · exact (hno_left_iv z₁ hvz₁ hgt).elim
    have hno_z₁ : ∀ w : V, F₀.Adj z₁ w → u.symm w < u.symm z₁ → w ∉ q.support := fun w hz₁w hw ↦ by
      have h1 : F.Adj (u iv) (u (u.symm z₁)) := by simpa using hF₀_le hvz₁
      have h2 : F.Adj (u (u.symm w)) (u (u.symm z₁)) := by simpa using (hF₀_le hz₁w).symm
      have hEq := orderingForest_left_neighbor_unique G' u hw hiv_z₁ h2 h1
      have hw_eq : w = u iv := by rw [← u.apply_symm_apply w, hEq]
      rwa [hw_eq]
    refine ⟨z₁, hF₀_le hvz₁, hiv_z₁, le_of_isPath_sub_orderingForest u hF₀_le q hq hno_z₁, ?_⟩
    cases q with
    | nil => exact Or.inl rfl
    | @cons _ z₂ _ hz₁z₂ r =>
      obtain ⟨hr, hz₁_not_r⟩ := (Walk.cons_isPath_iff hz₁z₂ r).mp hq
      have hz₁_z₂ : u.symm z₁ < u.symm z₂ := by
        rcases lt_trichotomy (u.symm z₁) (u.symm z₂) with hlt | hEq | hgt
        · exact hlt
        · exact absurd (u.symm.injective hEq) hz₁z₂.ne
        · exact (hno_z₁ z₂ hz₁z₂ hgt
            (Walk.support_cons _ _ ▸ List.mem_cons_of_mem z₁ r.start_mem_support)).elim
      have hno_z₂ : ∀ w : V, F₀.Adj z₂ w → u.symm w < u.symm z₂ → w ∉ r.support :=
          fun w hz₂w hw_lt ↦ by
        have h1 : F.Adj (u (u.symm z₁)) (u (u.symm z₂)) := by simpa using hF₀_le hz₁z₂
        have h2 : F.Adj (u (u.symm w)) (u (u.symm z₂)) := by simpa using (hF₀_le hz₂w).symm
        rw [u.symm.injective (orderingForest_left_neighbor_unique G' u hw_lt hz₁_z₂ h2 h1)]
        exact hz₁_not_r
      exact Or.inr ⟨z₂, hF₀_le hz₁z₂, hz₁_z₂,
        le_of_isPath_sub_orderingForest u hF₀_le r hr hno_z₂⟩

private lemma adj_and_degree_eq_of_no_removable_edge_in_compl
    [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {k : ℕ} (hk : 3 ≤ k) (hH : H.IsVertexConnected k)
    {x₁ x₂ y₁ y₂ : V} (hx₂y₂ : x₂ ≠ y₂) (hx₁y₁ : H.Adj x₁ y₁)
    (hY : (({x₁, x₂, y₁, y₂} : Finset V)ᶜ).Nonempty)
    (hdegY : ∀ y ∈ ({x₁, x₂, y₁, y₂} : Finset V)ᶜ, k + 2 ≤ H.degree y)
    (hdeg_x₂ : k + 1 ≤ H.degree x₂) (hdeg_y₂ : k + 1 ≤ H.degree y₂)
    (hno : ∀ z ∈ ({x₁, x₂, y₁, y₂} : Finset V)ᶜ, ∀ v ∈ ({x₁, x₂, y₁, y₂} : Finset V)ᶜ,
      H.Adj z v → ¬ (H.deleteEdges {s(z, v)}).IsVertexConnected k) :
    H.Adj x₂ y₂ ∧ H.degree x₂ = k + 1 ∧ H.degree y₂ = k + 1 := by
  classical
  let X : Finset V := {x₁, x₂, y₁, y₂}
  let Y : Finset V := Xᶜ
  let P : Finset V := {x₂, y₂}
  obtain ⟨u, h2, hu, hu0, hu1⟩ := exists_isMAOrdering_starting_with_edge H hx₁y₁
  let i0 : Fin (Fintype.card V) := ⟨0, lt_of_lt_of_le Nat.zero_lt_two h2⟩
  let i1 : Fin (Fintype.card V) := ⟨1, lt_of_lt_of_le Nat.one_lt_two h2⟩
  have hu0' : u i0 = x₁ := hu0
  have hu1' : u i1 = y₁ := hu1
  let IY := Finset.univ.filter fun i : Fin (Fintype.card V) ↦ u i ∈ Y
  have hIY_ne : IY.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hY
    exact ⟨u.symm y₀, mem_filter.mpr ⟨mem_univ _, (u.apply_symm_apply y₀).symm ▸ hy₀⟩⟩
  let iv := IY.max' hIY_ne
  let v := u iv
  have hvY : v ∈ Y := (mem_filter.mp (max'_mem IY hIY_ne)).2
  have hvX : v ∉ X := mem_compl.mp hvY
  have hiv_ge_two : 2 ≤ iv.val := by
    have hval0 : iv.val ≠ 0 := fun h ↦
      hvX (by change u iv ∈ X; rw [(Fin.ext h : iv = i0), hu0']; simp [X])
    have hval1 : iv.val ≠ 1 := fun h ↦
      hvX (by change u iv ∈ X; rw [(Fin.ext h : iv = i1), hu1']; simp [X])
    omega
  have hle_iv_of_notMem_P : ∀ w ∉ P, u.symm w ≤ iv := fun w hwP ↦ by
    by_cases hwY : w ∈ Y
    · exact le_max' IY (u.symm w) (mem_filter.mpr ⟨mem_univ _, (u.apply_symm_apply w).symm ▸ hwY⟩)
    · have hwX : w ∈ X := by simpa [Y] using hwY
      rcases mem_insert.mp hwX with hw_eq | h1
      · rw [hw_eq, ← hu0', Equiv.symm_apply_apply]
        exact Fin.le_iff_val_le_val.mpr (by dsimp [i0]; omega)
      · rcases mem_insert.mp h1 with hw_eq | h2'
        · exact absurd (hw_eq ▸ mem_insert_self x₂ {y₂}) hwP
        · rcases mem_insert.mp h2' with hw_eq | h3
          · rw [hw_eq, ← hu1', Equiv.symm_apply_apply]
            exact Fin.le_iff_val_le_val.mpr (by dsimp [i1]; omega)
          · exact absurd (mem_insert_of_mem h3) hwP
  have hY_of_val_ge_two : ∀ w ∉ P, 2 ≤ (u.symm w).val → w ∈ Y := fun w hwP hge2 ↦
    mem_compl.mpr fun hwX ↦ by
      rcases mem_insert.mp hwX with hw_eq | h1
      · rw [hw_eq, ← hu0', Equiv.symm_apply_apply] at hge2; dsimp [i0] at hge2; omega
      · rcases mem_insert.mp h1 with hw_eq | h2'
        · exact hwP (hw_eq ▸ mem_insert_self x₂ {y₂})
        · rcases mem_insert.mp h2' with hw_eq | h3
          · rw [hw_eq, ← hu1', Equiv.symm_apply_apply] at hge2; dsimp [i1] at hge2; omega
          · exact hwP (mem_insert_of_mem h3)
  have hno_res_Y : ∀ z ∈ Y, ¬ (maResidualGraph H u k).Adj z v := fun z hzY hres ↦
    hno z hzY v hvY (maResidualGraph_le H u k hres)
      ((isVertexConnected_maSpanningSubgraph hu hH).mono
        (maSpanningSubgraph_le_deleteEdges_of_subset_maResidualGraph H u k
          (Set.singleton_subset_iff.mpr hres)))
  have hsub_span : H.neighborFinset v ∩ Pᶜ ⊆
      (maSpanningSubgraph H u k).neighborFinset v ∩ prefixFinset u iv.val := fun w hw ↦ by
    obtain ⟨hwN, hwPc⟩ := mem_inter.mp hw
    have hwv : H.Adj w v := ((H.mem_neighborFinset v w).mp hwN).symm
    have hwP : w ∉ P := mem_compl.mp hwPc
    have hw_lt : u.symm w < iv := lt_of_le_of_ne (hle_iv_of_notMem_P w hwP)
      (fun hEq ↦ hwv.ne (by change w = u iv; rw [← hEq, u.apply_symm_apply]))
    refine mem_inter.mpr ⟨((maSpanningSubgraph H u k).mem_neighborFinset v w).mpr ?_,
      (mem_prefixFinset_iff u).mpr hw_lt⟩
    have hspan : (maSpanningSubgraph H u k).Adj (u (u.symm w)) (u iv) := by
      rw [maSpanningSubgraph_adj_of_lt H u k hw_lt]
      refine ⟨by simpa using hwv, ?_⟩
      by_contra! hge_k
      have hres : (maResidualGraph H u k).Adj (u (u.symm w)) (u iv) :=
        (maResidualGraph_adj_of_lt H u k hw_lt).mpr ⟨by simpa using hwv, hge_k⟩
      have hle := leftNeighborRank_le_val H u iv (u.symm w)
      exact hno_res_Y w (hY_of_val_ge_two w hwP (by omega)) (by simpa using hres)
    simpa using hspan.symm
  have hspan_card_le :
      #((maSpanningSubgraph H u k).neighborFinset v ∩ prefixFinset u iv.val) ≤ k := by
    rw [← setDegree_def (maSpanningSubgraph H u k) (u iv) (prefixFinset u iv.val),
      ← backDegree_def, backDegree_maSpanningSubgraph]
    exact Nat.min_le_left k (backDegree H u iv)
  have hPc_le : setDegree H v Pᶜ ≤ k := by
    rw [setDegree_def]; exact (Finset.card_le_card hsub_span).trans hspan_card_le
  have hP_card : #P = 2 := Finset.card_pair hx₂y₂
  have hP_le : setDegree H v P ≤ 2 := hP_card ▸ setDegree_le_card H v P
  have htot_v := setDegree_add_setDegree_compl H v P
  have hdeg_v := hdegY v hvY
  have hP_eq_two : setDegree H v P = 2 := by omega
  have hPc_eq_k : setDegree H v Pᶜ = k := by omega
  have hback_iv_ge : k ≤ backDegree H u iv := by
    have h1 : #(H.neighborFinset v ∩ Pᶜ) = k := by rwa [← setDegree_def]
    have h2 := Finset.card_le_card hsub_span
    rw [← setDegree_def (maSpanningSubgraph H u k) (u iv) (prefixFinset u iv.val),
      ← backDegree_def, backDegree_maSpanningSubgraph] at h2; omega
  have hEq_span : H.neighborFinset v ∩ Pᶜ =
      (maSpanningSubgraph H u k).neighborFinset v ∩ prefixFinset u iv.val :=
    Finset.eq_of_subset_of_card_le hsub_span
      (by rw [← setDegree_def H v Pᶜ, hPc_eq_k]; exact hspan_card_le)
  have hv_adj_P : H.Adj v x₂ ∧ H.Adj v y₂ := by
    have hEq_P : H.neighborFinset v ∩ P = P :=
      Finset.eq_of_subset_of_card_le inter_subset_right
        (by rw [← setDegree_def, hP_eq_two, hP_card])
    have hx₂ : x₂ ∈ H.neighborFinset v ∩ P := by rw [hEq_P]; exact mem_insert_self x₂ {y₂}
    have hy₂ : y₂ ∈ H.neighborFinset v ∩ P := by
      rw [hEq_P]; exact mem_insert_of_mem (mem_singleton_self y₂)
    exact ⟨(H.mem_neighborFinset v x₂).mp (mem_inter.mp hx₂).1,
      (H.mem_neighborFinset v y₂).mp (mem_inter.mp hy₂).1⟩
  obtain ⟨jz, hjz_iv, hadj_zv, hrank_z⟩ :=
    exists_leftNeighborRank_eq H u iv (r := k - 1) (by omega)
  let z := u jz
  have hzY : z ∈ Y := by
    have hz_in_span : z ∈ (maSpanningSubgraph H u k).neighborFinset v ∩ prefixFinset u iv.val :=
      mem_inter.mpr ⟨((maSpanningSubgraph H u k).mem_neighborFinset v z).mpr
        ((maSpanningSubgraph_adj_of_lt H u k hjz_iv).mpr ⟨hadj_zv, by omega⟩).symm,
        (mem_prefixFinset_iff u).mpr (by simpa [z] using hjz_iv)⟩
    rw [← hEq_span] at hz_in_span
    have hle := leftNeighborRank_le_val H u iv jz
    exact hY_of_val_ge_two z (mem_compl.mp (mem_inter.mp hz_in_span).2)
      (by simp only [z, Equiv.symm_apply_apply]; omega)
  have hFk_zv : (iteratedOrderingForest H u (k - 1)).Adj z v :=
    (iteratedOrderingForest_adj_of_lt H u (k - 1) hjz_iv).mpr ⟨hadj_zv, hrank_z⟩
  have hreach_of_res1 : ∀ a ∈ P, (maResidualGraph H u (k - 1)).Adj v a →
      ((iteratedOrderingForest H u (k - 1)).deleteEdges {s(v, z)}).Reachable v a := by
    intro a haP hres1
    by_contra hnot_reach
    have hF_max :
        IsMaximalForest (maResidualGraph H u (k - 1)) (iteratedOrderingForest H u (k - 1)) :=
      isMaximalForest_iteratedOrderingForest hu (k - 1)
    have hF'_max := hF_max.swap_edge hFk_zv.symm hres1 hnot_reach
    let F' := (iteratedOrderingForest H u (k - 1)).deleteEdges {s(v, z)} ⊔ SimpleGraph.edge v a
    have hF'_le : F' ≤ H :=
      ((isMaximalForest_iff.mp hF'_max).1).trans (maResidualGraph_le H u (k - 1))
    have haz : a ≠ z := fun hEq ↦ (mem_compl.mp hzY) (by
      rcases mem_insert.mp (hEq ▸ haP) with h_eq | h'
      · rw [h_eq]; simp [X]
      · rw [mem_singleton.mp h']; simp [X])
    have hle_del : maSpanningSubgraph H u (k - 1) ⊔ F' ≤ H.deleteEdges {s(z, v)} := by
      refine maSpanningSubgraph_sup_le_deleteEdges H u k hF'_le ?_ ?_
      · rw [Set.disjoint_singleton_left]; intro hspan
        have hspan' : (maSpanningSubgraph H u (k - 1)).Adj (u jz) (u iv) := hspan
        rw [maSpanningSubgraph_adj_of_lt H u (k - 1) hjz_iv] at hspan'; omega
      · rw [Set.disjoint_singleton_left]; intro hF'e
        change F'.Adj z v at hF'e
        rcases hF'e with h1 | h2
        · exact (deleteEdges_adj.mp h1).2 (by simp [Sym2.eq_swap])
        · rcases (SimpleGraph.edge_adj v a z v).mp h2 with ⟨⟨hEq, _⟩ | ⟨hEq, _⟩, _⟩
          · exact hadj_zv.ne hEq
          · exact haz hEq.symm
    exact hno z hzY v hvY hadj_zv
      ((isVertexConnected_maSpanningSubgraph_sup_of_isMaximalForest
        hu (by omega) hH hF'_max).mono hle_del)
  have hiv_lt_P : ∀ a ∈ P, iv < u.symm a := fun a haP ↦ by
    have hva : H.Adj v a := by
      rcases mem_insert.mp haP with ha_eq | ha'
      · rw [ha_eq]; exact hv_adj_P.1
      · rw [mem_singleton.mp ha']; exact hv_adj_P.2
    rcases lt_trichotomy iv (u.symm a) with hlt | hEq | hgt
    · exact hlt
    · exact absurd (by change a = u iv; rw [hEq, u.apply_symm_apply]) hva.ne'
    · exfalso
      have hnot_span : a ∉ (maSpanningSubgraph H u k).neighborFinset v ∩ prefixFinset u iv.val := by
        rw [← hEq_span]; exact fun hmem ↦ (mem_compl.mp (mem_inter.mp hmem).2) haP
      have hnot_adj_span : ¬ (maSpanningSubgraph H u k).Adj (u (u.symm a)) (u iv) := fun hspan ↦
        hnot_span (mem_inter.mpr
          ⟨((maSpanningSubgraph H u k).mem_neighborFinset v a).mpr (by simpa using hspan.symm),
            (mem_prefixFinset_iff u).mpr hgt⟩)
      rw [maSpanningSubgraph_adj_of_lt H u k hgt] at hnot_adj_span
      have hge_k : k ≤ leftNeighborRank H u iv (u.symm a) := by
        by_contra! hlt_k; exact hnot_adj_span ⟨by simpa using hva.symm, hlt_k⟩
      have hres1 : (maResidualGraph H u (k - 1)).Adj v a := by
        have h : (maResidualGraph H u (k - 1)).Adj (u (u.symm a)) (u iv) :=
          (maResidualGraph_adj_of_lt H u (k - 1) hgt).mpr ⟨by simpa using hva.symm, by omega⟩
        simpa using h.symm
      have hreach := hreach_of_res1 a haP hres1
      rw [iteratedOrderingForest_def] at hFk_zv hreach
      obtain ⟨z₁, _, hiv_z₁, hz₁_a, _⟩ :=
        exists_first_step_of_reachable_deleteEdges_parent u hjz_iv hFk_zv hva.ne' hreach
      exact (not_lt_of_ge (hiv_z₁.le.trans hz₁_a)) hgt
  have hmem_P_of_gt_iv : ∀ w : V, iv < u.symm w → w ∈ P := fun w hw ↦
    by_contra fun hwP ↦ (not_lt_of_ge (hle_iv_of_notMem_P w hwP)) hw
  have hsub_and_res1 : ∀ a b : V, P = {a, b} → H.Adj v a → k + 1 ≤ H.degree a →
      H.neighborFinset a ⊆ (H.neighborFinset a ∩ prefixFinset u iv.val) ∪ {v, b} ∧
        k - 1 ≤ leftNeighborRank H u (u.symm a) iv ∧
        (maResidualGraph H u (k - 1)).Adj v a := by
    intro a b hP_ab hva hda
    have haP : a ∈ P := hP_ab ▸ mem_insert_self a {b}
    have hiv_a : iv < u.symm a := hiv_lt_P a haP
    have hsub : H.neighborFinset a ⊆
        (H.neighborFinset a ∩ prefixFinset u iv.val) ∪ {v, b} := fun w hwN ↦ by
      have haw : H.Adj a w := (H.mem_neighborFinset a w).mp hwN
      rcases lt_trichotomy (u.symm w) iv with hlt | hEq | hgt
      · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨hwN, (mem_prefixFinset_iff u).mpr hlt⟩))
      · have hw_eq : w = v := by change w = u iv; rw [← u.apply_symm_apply w, hEq]
        exact mem_union.mpr (Or.inr (hw_eq ▸ mem_insert_self v {b}))
      · have hwP : w ∈ P := hmem_P_of_gt_iv w hgt
        rw [hP_ab] at hwP
        rcases mem_insert.mp hwP with hw_eq | hw'
        · exact absurd hw_eq.symm haw.ne
        · exact mem_union.mpr (Or.inr (mem_insert_of_mem hw'))
    have hrank_ge : k - 1 ≤ leftNeighborRank H u (u.symm a) iv := by
      rw [leftNeighborRank_eq_setDegree_prefixFinset, u.apply_symm_apply, setDegree_def]
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le (H.neighborFinset a ∩ prefixFinset u iv.val) {v, b}
      have h3 : #({v, b} : Finset V) ≤ 2 := Finset.card_le_two
      rw [card_neighborFinset_eq_degree] at h1; omega
    have hres1 : (maResidualGraph H u (k - 1)).Adj (u iv) (u (u.symm a)) :=
      (maResidualGraph_adj_of_lt H u (k - 1) hiv_a).mpr ⟨by simpa using hva, hrank_ge⟩
    exact ⟨hsub, hrank_ge, by simpa using hres1⟩
  have hmain_order : ∀ a₁ a₂ : V, P = {a₁, a₂} → a₁ ≠ a₂ →
      H.Adj v a₁ → H.Adj v a₂ → k + 1 ≤ H.degree a₁ → k + 1 ≤ H.degree a₂ →
      u.symm a₁ < u.symm a₂ →
      H.Adj a₁ a₂ ∧ H.degree a₁ = k + 1 ∧ H.degree a₂ = k + 1 := by
    intro a₁ a₂ hP_pair ha12 hva₁ hva₂ hda₁ hda₂ hlt_12
    have ha₁P : a₁ ∈ P := hP_pair ▸ mem_insert_self a₁ {a₂}
    have ha₂P : a₂ ∈ P := hP_pair ▸ mem_insert_of_mem (mem_singleton_self a₂)
    have hiv_a₁ : iv < u.symm a₁ := hiv_lt_P a₁ ha₁P
    have hiv_a₂ : iv < u.symm a₂ := hiv_lt_P a₂ ha₂P
    obtain ⟨hsub_a₁, _, hres1_va₁⟩ := hsub_and_res1 a₁ a₂ hP_pair hva₁ hda₁
    obtain ⟨hsub_a₂, hrank_a₂_ge, hres1_va₂⟩ :=
      hsub_and_res1 a₂ a₁ (hP_pair.trans (Finset.pair_comm a₁ a₂)) hva₂ hda₂
    have hreach_a₁ := hreach_of_res1 a₁ ha₁P hres1_va₁
    rw [iteratedOrderingForest_def] at hFk_zv hreach_a₁
    obtain ⟨z₁, hFk_vz₁, hiv_z₁, hz₁_a₁, _⟩ :=
      exists_first_step_of_reachable_deleteEdges_parent u hjz_iv hFk_zv hva₁.ne' hreach_a₁
    have hz₁_eq_a₁ : z₁ = a₁ := by
      have hz₁P : z₁ ∈ P := hmem_P_of_gt_iv z₁ hiv_z₁
      rw [hP_pair] at hz₁P
      rcases mem_insert.mp hz₁P with hz₁_eq | hz₁'
      · exact hz₁_eq
      · rw [mem_singleton.mp hz₁'] at hz₁_a₁; exact absurd hlt_12 (not_lt_of_ge hz₁_a₁)
    rw [hz₁_eq_a₁, ← iteratedOrderingForest_def] at hFk_vz₁
    have hFk_va₁' : (iteratedOrderingForest H u (k - 1)).Adj (u iv) (u (u.symm a₁)) := by
      simpa using hFk_vz₁
    rw [iteratedOrderingForest_adj_of_lt H u (k - 1) hiv_a₁] at hFk_va₁'
    have hcard_pref_a₁ : #(H.neighborFinset a₁ ∩ prefixFinset u iv.val) = k - 1 := by
      rw [← setDegree_def, ← u.apply_symm_apply a₁,
        ← leftNeighborRank_eq_setDegree_prefixFinset, hFk_va₁'.2]
    have hadj_12_and_deg_a₁ : H.Adj a₁ a₂ ∧ H.degree a₁ = k + 1 := by
      have h1 := Finset.card_le_card hsub_a₁
      have h2 := Finset.card_union_le (H.neighborFinset a₁ ∩ prefixFinset u iv.val) {v, a₂}
      have h3 : #({v, a₂} : Finset V) ≤ 2 := Finset.card_le_two
      rw [card_neighborFinset_eq_degree] at h1
      refine ⟨?_, by omega⟩
      by_contra hnot_12
      have hsub_a₁' : H.neighborFinset a₁ ⊆
          (H.neighborFinset a₁ ∩ prefixFinset u iv.val) ∪ {v} := fun w hwN ↦ by
        rcases mem_union.mp (hsub_a₁ hwN) with hleft | hright
        · exact mem_union.mpr (Or.inl hleft)
        · rcases mem_insert.mp hright with hw_eq | hw'
          · exact mem_union.mpr (Or.inr (hw_eq ▸ mem_singleton_self v))
          · rw [mem_singleton.mp hw'] at hwN
            exact absurd ((H.mem_neighborFinset a₁ a₂).mp hwN) hnot_12
      have h1' := Finset.card_le_card hsub_a₁'
      have h2' := Finset.card_union_le (H.neighborFinset a₁ ∩ prefixFinset u iv.val) {v}
      rw [card_neighborFinset_eq_degree] at h1'
      rw [hcard_pref_a₁, Finset.card_singleton] at h2'; omega
    have hnot_Fk_12 : ¬ (iteratedOrderingForest H u (k - 1)).Adj a₁ a₂ := fun hFk_12 ↦ by
      have hFk_12' : (iteratedOrderingForest H u (k - 1)).Adj (u (u.symm a₁)) (u (u.symm a₂)) := by
        simpa using hFk_12
      rw [iteratedOrderingForest_adj_of_lt H u (k - 1) hlt_12] at hFk_12'
      have := leftNeighborRank_lt_of_lt H u (i := u.symm a₂) hiv_a₁ (by simpa using hva₂)
      omega
    have hreach_a₂ := hreach_of_res1 a₂ ha₂P hres1_va₂
    obtain ⟨w₁, hFk_vw₁, hiv_w₁, hw₁_a₂, hstep₂⟩ :=
      exists_first_step_of_reachable_deleteEdges_parent u hjz_iv hFk_zv hva₂.ne'
        (by rwa [← iteratedOrderingForest_def])
    have hw₁_eq_a₂ : w₁ = a₂ := by
      rcases hstep₂ with hw₁_eq | ⟨w₂, hFk_12, hw₁_w₂, hw₂_a₂⟩
      · exact hw₁_eq
      · exfalso
        have hw₁P : w₁ ∈ P := hmem_P_of_gt_iv w₁ hiv_w₁
        have hw₂P : w₂ ∈ P := hmem_P_of_gt_iv w₂ (hiv_w₁.trans hw₁_w₂)
        rw [hP_pair] at hw₁P hw₂P
        rcases mem_insert.mp hw₁P with hw₁_eq | hw₁' <;>
          rcases mem_insert.mp hw₂P with hw₂_eq | hw₂'
        · rw [hw₁_eq, hw₂_eq] at hw₁_w₂; exact absurd rfl hw₁_w₂.ne
        · rw [hw₁_eq, mem_singleton.mp hw₂', ← iteratedOrderingForest_def] at hFk_12
          exact hnot_Fk_12 hFk_12
        · rw [mem_singleton.mp hw₁', hw₂_eq] at hw₁_w₂
          exact absurd hlt_12 (not_lt_of_ge hw₁_w₂.le)
        · rw [mem_singleton.mp hw₁', mem_singleton.mp hw₂'] at hw₁_w₂
          exact absurd rfl hw₁_w₂.ne
    rw [hw₁_eq_a₂, ← iteratedOrderingForest_def] at hFk_vw₁
    have hFk_va₂' : (iteratedOrderingForest H u (k - 1)).Adj (u iv) (u (u.symm a₂)) := by
      simpa using hFk_vw₁
    rw [iteratedOrderingForest_adj_of_lt H u (k - 1) hiv_a₂] at hFk_va₂'
    have hcard_pref_a₂ : #(H.neighborFinset a₂ ∩ prefixFinset u iv.val) = k - 1 := by
      rw [← setDegree_def, ← u.apply_symm_apply a₂,
        ← leftNeighborRank_eq_setDegree_prefixFinset, hFk_va₂'.2]
    have h1 := Finset.card_le_card hsub_a₂
    have h2 := Finset.card_union_le (H.neighborFinset a₂ ∩ prefixFinset u iv.val) {v, a₁}
    have h3 : #({v, a₁} : Finset V) ≤ 2 := Finset.card_le_two
    rw [card_neighborFinset_eq_degree] at h1
    exact ⟨hadj_12_and_deg_a₁.1, hadj_12_and_deg_a₁.2, by omega⟩
  rcases lt_trichotomy (u.symm x₂) (u.symm y₂) with hlt | hEq | hgt
  · exact hmain_order x₂ y₂ rfl hx₂y₂ hv_adj_P.1 hv_adj_P.2 hdeg_x₂ hdeg_y₂ hlt
  · exact absurd (u.symm.injective hEq) hx₂y₂
  · obtain ⟨hadj_21, hdy₂, hdx₂⟩ := hmain_order y₂ x₂ (Finset.pair_comm x₂ y₂) hx₂y₂.symm
      hv_adj_P.2 hv_adj_P.1 hdeg_y₂ hdeg_x₂ hgt
    exact ⟨hadj_21.symm, hdx₂, hdy₂⟩

private lemma isVertexConnected_of_complete_bipartite_3_4
    [Fintype V] {G' : SimpleGraph V} {X Y : Finset V}
    (hV_card : Fintype.card V = 7) (hXY : ∀ v : V, v ∈ X ↔ v ∉ Y)
    (hX_card : #X = 4) (hY_card : #Y = 3) (hbip : ∀ x ∈ X, ∀ y ∈ Y, G'.Adj x y) :
    G'.IsVertexConnected 3 := by
  classical
  have hY : Y = Xᶜ := by ext v; rw [mem_compl, ← not_iff_not, not_not]; exact (hXY v).symm
  refine isVertexConnected_iff.mpr
    ⟨by rw [ENat.card_eq_coe_fintype_card, hV_card]; norm_num, fun {s} hs ↦ ?_⟩
  let S := s.toFinset
  have hS_le : #S ≤ 2 := by
    rw [← Set.coe_toFinset s, Set.encard_coe_eq_coe_finsetCard] at hs
    have hlt : #S < 3 := by exact_mod_cast hs
    omega
  obtain ⟨x₀, hx₀⟩ : (X \ S).Nonempty := Finset.card_pos.mp (by
    have h := Finset.card_sdiff_add_card_inter X S
    have hle : #(X ∩ S) ≤ #S := Finset.card_le_card inter_subset_right; omega)
  obtain ⟨hx₀X, hx₀S⟩ := mem_sdiff.mp hx₀
  have hx₀s : x₀ ∉ s := fun h ↦ hx₀S (Set.mem_toFinset.mpr h)
  obtain ⟨y₀, hy₀⟩ : (Y \ S).Nonempty := Finset.card_pos.mp (by
    have h := Finset.card_sdiff_add_card_inter Y S
    have hle : #(Y ∩ S) ≤ #S := Finset.card_le_card inter_subset_right; omega)
  obtain ⟨hy₀Y, hy₀S⟩ := mem_sdiff.mp hy₀
  have hy₀s : y₀ ∉ s := fun h ↦ hy₀S (Set.mem_toFinset.mpr h)
  have hreach_x₀ : ∀ a : (sᶜ : Set V), (G'.induce sᶜ).Reachable ⟨x₀, hx₀s⟩ a := by
    rintro ⟨a, has⟩
    by_cases haX : a ∈ X
    · exact (Adj.reachable (G := G'.induce sᶜ) (u := ⟨x₀, hx₀s⟩) (v := ⟨y₀, hy₀s⟩)
        (hbip x₀ hx₀X y₀ hy₀Y)).trans
        (Adj.reachable (G := G'.induce sᶜ) (u := ⟨y₀, hy₀s⟩) (v := ⟨a, has⟩)
          (hbip a haX y₀ hy₀Y).symm)
    · exact Adj.reachable (hbip x₀ hx₀X a (hY ▸ mem_compl.mpr haX))
  exact fun a b ↦ (hreach_x₀ a).symm.trans (hreach_x₀ b)

private lemma isVertexConnected_of_degree_ge_card_sub_two
    [Fintype V] {G' : SimpleGraph V} [DecidableRel G'.Adj] {k : ℕ}
    (hV : Fintype.card V = k + 3) (hdeg : ∀ v : V, k + 1 ≤ G'.degree v) :
    G'.IsVertexConnected k := by
  classical
  refine isVertexConnected_iff.mpr
    ⟨by rw [ENat.card_eq_coe_fintype_card, hV]; exact_mod_cast (by omega : k + 1 ≤ k + 3),
      fun {s} hs ↦ ?_⟩
  let S := s.toFinset
  have hS_lt : #S < k := by
    rw [← Set.coe_toFinset s, Set.encard_coe_eq_coe_finsetCard] at hs; exact_mod_cast hs
  rintro ⟨a, has⟩ ⟨b, hbs⟩
  by_cases hab_eq : a = b
  · subst hab_eq; exact Reachable.rfl
  · by_cases hab_adj : G'.Adj a b
    · exact Adj.reachable hab_adj
    · have hN_eq : ∀ u w : V, u ≠ w → ¬ G'.Adj u w →
          G'.neighborFinset u = ({u, w} : Finset V)ᶜ := by
        intro u w huw hnot_uw
        have hsub : G'.neighborFinset u ⊆ ({u, w} : Finset V)ᶜ := fun z hzN ↦ by
          have huz : G'.Adj u z := (G'.mem_neighborFinset u z).mp hzN
          rw [mem_compl, mem_insert, mem_singleton, not_or]
          exact ⟨huz.ne', fun hzw ↦ hnot_uw (hzw ▸ huz)⟩
        have hcard_c : #(({u, w} : Finset V)ᶜ) = k + 1 := by
          have h := card_add_card_compl ({u, w} : Finset V)
          rw [Finset.card_pair huw, hV] at h; omega
        exact Finset.eq_of_subset_of_card_le hsub
          (by rw [card_neighborFinset_eq_degree, hcard_c]; exact hdeg u)
      have hNa := hN_eq a b hab_eq hab_adj
      have hNb := hN_eq b a (Ne.symm hab_eq) (fun h ↦ hab_adj h.symm)
      have hlt_univ : #(insert a (insert b S)) < #(Finset.univ : Finset V) := by
        calc #(insert a (insert b S)) ≤ #(insert b S) + 1 := Finset.card_insert_le _ _
          _ ≤ #S + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ < k + 3 := by omega
          _ = #(Finset.univ : Finset V) := by rw [card_univ, hV]
      obtain ⟨w, _, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
      simp only [mem_insert, Set.mem_toFinset, not_or, S] at hw_not
      obtain ⟨hwa, hwb, hws⟩ := hw_not
      have haw : G'.Adj a w := (G'.mem_neighborFinset a w).mp (by
        rw [hNa, mem_compl, mem_insert, mem_singleton, not_or]; exact ⟨hwa, hwb⟩)
      have hbw : G'.Adj b w := (G'.mem_neighborFinset b w).mp (by
        rw [hNb, mem_compl, mem_insert, mem_singleton, not_or]; exact ⟨hwb, hwa⟩)
      exact (Adj.reachable (G := G'.induce sᶜ) (u := ⟨a, has⟩) (v := ⟨w, hws⟩) haw).trans
        (Adj.reachable (G := G'.induce sᶜ) (u := ⟨w, hws⟩) (v := ⟨b, hbs⟩) hbw.symm)

/-- **Theorem 5.3** (, Section 5, p. 12):
let $G = (V, E)$ be a finite $k$-connected simple graph ($k \ge 3$) with $d_G(v) \ge k + 2$ for all
$v \in V$. Then $G$ contains a matching $M$ with $|M| = 3$ such that $G - M$ is $k$-connected. -/
theorem exists_three_matching_isVertexConnected_deleteEdges
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hk : 3 ≤ k) (hG : G.IsVertexConnected k) (hdeg : ∀ v : V, k + 2 ≤ G.degree v) :
    ∃ M : Finset (Sym2 V), IsMatchingEdgeSet G M ∧ #M = 3 ∧
      (G.deleteEdges (M : Set (Sym2 V))).IsVertexConnected k := by
  classical
  have hV_ge_k1 : k + 1 ≤ Fintype.card V := by
    have h := hG.add_one_le_card; rw [ENat.card_eq_coe_fintype_card] at h; exact_mod_cast h
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  have hV_ge : k + 3 ≤ Fintype.card V := by
    have := G.degree_lt_card_verts v₀; have := hdeg v₀; omega
  obtain ⟨x₁, x₂, y₁, y₂, hM', hM'_card, hx₁y₁_G, C, hC_le, hC_vert, _⟩ :=
    exists_two_matching_adj_cert (by omega : 2 ≤ k) hdeg
  set M' : Finset (Sym2 V) := {s(x₁, x₂), s(y₁, y₂)}
  set H := G.deleteEdges (M' : Set (Sym2 V))
  have hH_conn : H.IsVertexConnected k := by
    simpa [H, M'] using (hC_vert.isVertexConnected hG).mono hC_le
  obtain ⟨hM'_sub, hM'_disj⟩ := isMatchingEdgeSet_iff.mp hM'
  have hx₁x₂_G : G.Adj x₁ x₂ := hM'_sub (mem_insert_self s(x₁, x₂) {s(y₁, y₂)})
  have hy₁y₂_G : G.Adj y₁ y₂ := hM'_sub (mem_insert_of_mem (mem_singleton_self s(y₁, y₂)))
  have hne_edges : s(x₁, x₂) ≠ s(y₁, y₂) := fun hEq ↦ by
    have h1 : #({s(x₁, x₂), s(y₁, y₂)} : Finset (Sym2 V)) = 2 := hM'_card
    rw [hEq, Finset.pair_eq_singleton, Finset.card_singleton] at h1; omega
  have hx₁y₁ : x₁ ≠ y₁ := hx₁y₁_G.ne
  have hx₁y₂ : x₁ ≠ y₂ := fun hEq ↦ hne_edges (hM'_disj s(x₁, x₂) (by simp [M'])
    s(y₁, y₂) (by simp [M']) x₁ (Sym2.mem_mk_left x₁ x₂) (hEq ▸ Sym2.mem_mk_right y₁ y₂))
  have hx₂y₁ : x₂ ≠ y₁ := fun hEq ↦ hne_edges (hM'_disj s(x₁, x₂) (by simp [M'])
    s(y₁, y₂) (by simp [M']) x₂ (Sym2.mem_mk_right x₁ x₂) (hEq ▸ Sym2.mem_mk_left y₁ y₂))
  have hx₂y₂ : x₂ ≠ y₂ := fun hEq ↦ hne_edges (hM'_disj s(x₁, x₂) (by simp [M'])
    s(y₁, y₂) (by simp [M']) x₂ (Sym2.mem_mk_right x₁ x₂) (hEq ▸ Sym2.mem_mk_right y₁ y₂))
  have hx₁y₁_H : H.Adj x₁ y₁ := by
    refine deleteEdges_adj.mpr ⟨hx₁y₁_G, ?_⟩
    simp only [M', Finset.mem_coe, mem_insert, mem_singleton, Sym2.eq_iff, not_or]
    exact ⟨⟨fun h ↦ hx₂y₁ h.2.symm, fun h ↦ hx₁x₂_G.ne h.1⟩,
      ⟨fun h ↦ hx₁y₁ h.1, fun h ↦ hx₁y₂ h.1⟩⟩
  set X : Finset V := {x₁, x₂, y₁, y₂}
  set Y : Finset V := Xᶜ
  have hX_eq_W : matchingVertFinset M' = X := by
    ext w
    simp only [M', X, mem_matchingVertFinset_iff, mem_insert, mem_singleton,
      or_and_right, exists_or, exists_eq_left, Sym2.mem_iff]
    tauto
  have hX_card : #X = 4 := by rw [← hX_eq_W, card_matchingVertFinset hM', hM'_card]
  have hXY_card : #X + #Y = Fintype.card V := card_add_card_compl X
  have hY_ne : Y.Nonempty := Finset.card_pos.mp (by omega)
  have hdegY : ∀ y ∈ Y, k + 2 ≤ H.degree y := fun y hy ↦ by
    have hyW : y ∉ matchingVertFinset M' := by rw [hX_eq_W]; exact mem_compl.mp hy
    rw [degree_deleteEdges_of_notMem_matchingVertFinset G M' hyW]; exact hdeg y
  have hdegX : ∀ w : V, k + 1 ≤ H.degree w := fun w ↦ by
    have := degree_le_degree_deleteEdges_add_one G hM' w; have := hdeg w; dsimp only [H]; omega
  by_cases hrem : ∃ z ∈ Y, ∃ v ∈ Y, H.Adj z v ∧ (H.deleteEdges {s(z, v)}).IsVertexConnected k
  · obtain ⟨z, hzY, v, hvY, hzvH, hH'_conn⟩ := hrem
    have hzvG : G.Adj z v := (deleteEdges_adj.mp hzvH).1
    have hzW : z ∉ matchingVertFinset M' := by rw [hX_eq_W]; exact mem_compl.mp hzY
    have hvW : v ∉ matchingVertFinset M' := by rw [hX_eq_W]; exact mem_compl.mp hvY
    obtain ⟨hM, hM_card⟩ := isMatchingEdgeSet_insert_of_notMem hM' hzW hvW hzvG
    refine ⟨insert s(z, v) M', hM, by omega, ?_⟩
    have hEq_graph : G.deleteEdges ((insert s(z, v) M' : Finset (Sym2 V)) : Set (Sym2 V)) =
        H.deleteEdges {s(z, v)} := by
      rw [Finset.coe_insert, Set.insert_eq, Set.union_comm, ← deleteEdges_deleteEdges]
    rwa [hEq_graph]
  · exfalso
    have hno : ∀ z ∈ Y, ∀ v ∈ Y, H.Adj z v → ¬ (H.deleteEdges {s(z, v)}).IsVertexConnected k :=
      fun z hz v hv hzv hconn ↦ hrem ⟨z, hz, v, hv, hzv, hconn⟩
    obtain ⟨hx₂y₂_H, hdeg_x₂_eq, hdeg_y₂_eq⟩ :=
      adj_and_degree_eq_of_no_removable_edge_in_compl hk hH_conn hx₂y₂ hx₁y₁_H
        hY_ne hdegY (hdegX x₂) (hdegX y₂) hno
    have hX_swap : ({x₂, x₁, y₂, y₁} : Finset V) = X := by
      ext w; simp only [X, mem_insert, mem_singleton]; tauto
    obtain ⟨_, hdeg_x₁_eq, hdeg_y₁_eq⟩ :=
      adj_and_degree_eq_of_no_removable_edge_in_compl hk hH_conn hx₁y₁ hx₂y₂_H
        (by rwa [hX_swap]) (by rwa [hX_swap]) (hdegX x₁) (hdegX y₁) (by rwa [hX_swap])
    have hY_acyc : (H.induce (Y : Set V)).IsAcyclic :=
      isAcyclic_induce_of_forall_not_isVertexConnected_deleteEdges (by omega) hH_conn
        (fun y hy ↦ by have := hdegY y hy; omega) hno
    have hm_y_le : #(H.induce (Y : Set V)).edgeFinset + 1 ≤ #Y :=
      card_edgeFinset_induce_add_one_le_of_isAcyclic hY_ne hY_acyc
    have hsum_Y_self := sum_setDegree_self_eq_two_mul_card_edgeFinset H Y
    have hsum_X_self := sum_setDegree_self_eq_two_mul_card_edgeFinset H X
    have hX_sum : ∀ f : V → ℕ, ∑ x ∈ X, f x = f x₁ + f x₂ + f y₁ + f y₂ := fun f ↦ by
      have h1 : x₁ ∉ ({x₂, y₁, y₂} : Finset V) := by simp [hx₁x₂_G.ne, hx₁y₁, hx₁y₂]
      have h2 : x₂ ∉ ({y₁, y₂} : Finset V) := by simp [hx₂y₁, hx₂y₂]
      have h3 : y₁ ∉ ({y₂} : Finset V) := by simp [hy₁y₂_G.ne]
      dsimp only [X]; rw [sum_insert h1, sum_insert h2, sum_insert h3, sum_singleton]; omega
    have hx_in_X_pos : ∀ x ∈ X, 1 ≤ setDegree H x X := fun x hx ↦ by
      rw [setDegree_def, Finset.one_le_card]
      rcases mem_insert.mp hx with hEq | h1
      · rw [hEq]; exact ⟨y₁, mem_inter.mpr ⟨(H.mem_neighborFinset x₁ y₁).mpr hx₁y₁_H, by simp [X]⟩⟩
      · rcases mem_insert.mp h1 with hEq | h2
        · rw [hEq]
          exact ⟨y₂, mem_inter.mpr ⟨(H.mem_neighborFinset x₂ y₂).mpr hx₂y₂_H, by simp [X]⟩⟩
        · rcases mem_insert.mp h2 with hEq | h3
          · rw [hEq]
            exact ⟨x₁, mem_inter.mpr ⟨(H.mem_neighborFinset y₁ x₁).mpr hx₁y₁_H.symm, by simp [X]⟩⟩
          · rw [mem_singleton.mp h3]
            exact ⟨x₂, mem_inter.mpr ⟨(H.mem_neighborFinset y₂ x₂).mpr hx₂y₂_H.symm, by simp [X]⟩⟩
    have hx₁_pos := hx_in_X_pos x₁ (by simp [X])
    have hx₂_pos := hx_in_X_pos x₂ (by simp [X])
    have hy₁_pos := hx_in_X_pos y₁ (by simp [X])
    have hy₂_pos := hx_in_X_pos y₂ (by simp [X])
    have htot_x₁ := setDegree_add_setDegree_compl H x₁ X
    have htot_x₂ := setDegree_add_setDegree_compl H x₂ X
    have htot_y₁ := setDegree_add_setDegree_compl H y₁ X
    have htot_y₂ := setDegree_add_setDegree_compl H y₂ X
    have hcut_eq : ∑ y ∈ Y, setDegree H y X = ∑ x ∈ X, setDegree H x Xᶜ := by
      have h1 : cutDegree H Y = ∑ y ∈ Y, setDegree H y Yᶜ := cutDegree_eq_sum_setDegree_compl H Y
      have hYc : Yᶜ = X := compl_compl X
      rw [hYc] at h1
      rw [← h1, cutDegree_compl H X, cutDegree_eq_sum_setDegree_compl H X]
    have hsum_Y_deg : k * #Y + 2 * #Y ≤ ∑ y ∈ Y, setDegree H y Y + ∑ y ∈ Y, setDegree H y X := by
      calc k * #Y + 2 * #Y = ∑ _ ∈ Y, (k + 2) := by
            rw [Finset.sum_const, smul_eq_mul, ← Nat.add_mul, mul_comm]
        _ ≤ ∑ y ∈ Y, H.degree y := Finset.sum_le_sum fun y hy ↦ hdegY y hy
        _ = ∑ y ∈ Y, (setDegree H y Y + setDegree H y Yᶜ) :=
            Finset.sum_congr rfl fun y _ ↦ (setDegree_add_setDegree_compl H y Y).symm
        _ = ∑ y ∈ Y, setDegree H y Y + ∑ y ∈ Y, setDegree H y X := by
            have hYc : Yᶜ = X := compl_compl X; rw [hYc, Finset.sum_add_distrib]
    have hsum_X_Self_exp := hX_sum (fun x ↦ setDegree H x X)
    have hsum_X_Y_exp := hX_sum (fun x ↦ setDegree H x Xᶜ)
    rcases eq_or_lt_of_le hV_ge with hV_eq | hV_gt
    · obtain ⟨z₁, z₂, hz₁Y, hz₂Y, hz12⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < #Y)
      have hz₁_deg : H.degree z₁ = Fintype.card V - 1 := by
        have := hdegY z₁ hz₁Y; have := H.degree_lt_card_verts z₁; omega
      have hz₁z₂_H : H.Adj z₁ z₂ := by
        have hsub : H.neighborFinset z₁ ⊆ ({z₁} : Finset V)ᶜ := fun w hwN ↦
          mem_compl.mpr (mem_singleton.not.mpr ((H.mem_neighborFinset z₁ w).mp hwN).ne')
        have hEq : H.neighborFinset z₁ = ({z₁} : Finset V)ᶜ :=
          Finset.eq_of_subset_of_card_le hsub (by
            have h := card_add_card_compl ({z₁} : Finset V)
            rw [card_singleton] at h; rw [card_neighborFinset_eq_degree, hz₁_deg]; omega)
        exact (H.mem_neighborFinset z₁ z₂).mp
          (by rw [hEq]; exact mem_compl.mpr (mem_singleton.not.mpr hz12.symm))
      have hzvG : G.Adj z₁ z₂ := (deleteEdges_adj.mp hz₁z₂_H).1
      have hz₁W : z₁ ∉ matchingVertFinset M' := by rw [hX_eq_W]; exact mem_compl.mp hz₁Y
      have hz₂W : z₂ ∉ matchingVertFinset M' := by rw [hX_eq_W]; exact mem_compl.mp hz₂Y
      obtain ⟨hM, _⟩ := isMatchingEdgeSet_insert_of_notMem hM' hz₁W hz₂W hzvG
      have hEq_graph : G.deleteEdges ((insert s(z₁, z₂) M' : Finset (Sym2 V)) : Set (Sym2 V)) =
          H.deleteEdges {s(z₁, z₂)} := by
        rw [Finset.coe_insert, Set.insert_eq, Set.union_comm, ← deleteEdges_deleteEdges]
      refine hno z₁ hz₁Y z₂ hz₂Y hz₁z₂_H (by
        rw [← hEq_graph]
        refine isVertexConnected_of_degree_ge_card_sub_two hV_eq.symm fun w ↦ ?_
        have := degree_le_degree_deleteEdges_add_one G hM w; have := hdeg w; omega)
    · have hk_eq : k = 3 ∧ Fintype.card V = 7 := by
        have h_kY : k * #Y + 2 ≤ 4 * k := by omega
        have h_kk : k * k ≤ k * #Y := Nat.mul_le_mul_left k (by omega)
        have h_k_le : k ≤ 3 := by
          by_contra! hk4
          have : 4 * k ≤ k * k := Nat.mul_le_mul_right k hk4
          omega
        have hk3 : k = 3 := by omega
        subst hk3
        omega
      obtain ⟨rfl, hV7⟩ := hk_eq
      have hY_card : #Y = 3 := by omega
      have hX_all_Y : ∀ x ∈ X, ∀ y ∈ Y, H.Adj x y := fun x hx y hy ↦ by
        have hxY_eq : setDegree H x Xᶜ = 3 := by
          rcases mem_insert.mp hx with hEq | h1
          · rw [hEq]; omega
          · rcases mem_insert.mp h1 with hEq | h2
            · rw [hEq]; omega
            · rcases mem_insert.mp h2 with hEq | h3
              · rw [hEq]; omega
              · rw [mem_singleton.mp h3]; omega
        have hEq : H.neighborFinset x ∩ Y = Y :=
          Finset.eq_of_subset_of_card_le inter_subset_right
            (by rw [← setDegree_def, hY_card]; exact hxY_eq.ge)
        have hy_mem : y ∈ H.neighborFinset x ∩ Y := by rwa [hEq]
        exact (H.mem_neighborFinset x y).mp (mem_inter.mp hy_mem).1
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < #(H.induce (Y : Set V)).edgeFinset)
      induction e using Sym2.inductionOn with
      | _ a b =>
        have hab : H.Adj a.1 b.1 := (H.induce (Y : Set V)).mem_edgeFinset.mp he
        refine hno a.1 a.2 b.1 b.2 hab
          (isVertexConnected_of_complete_bipartite_3_4 hV7 (fun v ↦ by simp [Y])
            hX_card hY_card fun x hx y hy ↦ deleteEdges_adj.mpr ⟨hX_all_Y x hx y hy, ?_⟩)
        rw [Set.mem_singleton_iff]
        intro hEq
        rcases Sym2.eq_iff.mp hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact (mem_compl.mp a.2) hx
        · exact (mem_compl.mp b.2) hx

/-- **Theorem 5.3 (`minDegree` formulation)** (, Section 5,
p. 12): let $G = (V, E)$ be a finite $k$-connected simple graph ($k \ge 3$) with
$\delta(G) \ge k + 2$. Then $G$ contains a matching $M$ with $|M| = 3$ such that $G - M$ is
$k$-connected. -/
theorem exists_three_matching_isVertexConnected_deleteEdges_of_minDegree
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hk : 3 ≤ k) (hG : G.IsVertexConnected k) (hmin : k + 2 ≤ G.minDegree) :
    ∃ M : Finset (Sym2 V), IsMatchingEdgeSet G M ∧ #M = 3 ∧
      (G.deleteEdges (M : Set (Sym2 V))).IsVertexConnected k :=
  exists_three_matching_isVertexConnected_deleteEdges hk hG
    (fun v ↦ hmin.trans (G.minDegree_le_degree v))

end Papers.arxiv_2608_03643
