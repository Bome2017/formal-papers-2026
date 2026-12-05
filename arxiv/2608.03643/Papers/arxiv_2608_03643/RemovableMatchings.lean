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

public import Papers.arxiv_2608_03643.MaxAdjacency
public import Papers.arxiv_2608_03643.MinimallyConnected

/-!
# Section 4: Removable Matchings of Size Two, Theorem 4.4, and Theorem 1.5(b) (`arXiv:2608.03643v1`)

This module formalizes the remaining results of Section 4 (*Removable matchings*) of Clay and
Jordán, *Removable trees and matchings in $k$-connected and $k$-edge-connected graphs*
(`arXiv:2608.03643v1`):

1. **Theorem 1.4** (,
   `exists_matching_two_isVertexConnected_deleteEdges`,
   `exists_matching_two_isVertexConnected_deleteEdges_of_minDegree`,
   `exists_matching_two_isEdgeConnected_deleteEdges`, and
   `exists_matching_two_isEdgeConnected_deleteEdges_of_minDegree`): every $k$-(edge-)connected
   graph ($k \ge 2$) with $\delta(G) \ge k + 1$ contains a removable matching of size $2$.
2. **Theorem 4.4** (,
   `exists_vertex_isEdgeConnected_induce_compl` and
   `exists_vertex_isEdgeConnected_induce_compl_of_minDegree`): every $k$-edge-connected graph
   ($k \ge 1$) with $\delta(G) \ge k + 1$ contains a vertex $v$ such that $G - v$ is
   $k$-edge-connected.
3. **Theorem 1.5(b)** ((b),
   `exists_matching_succ_isEdgeConnected_deleteEdges` and
   `exists_matching_succ_isEdgeConnected_deleteEdges_of_minDegree`): for $k \ge 2$ and
   $1 \le m \le k - 1$, every $k$-edge-connected graph with $\delta(G) \ge k + m$ contains a
   removable matching of size $m + 1$.
-/

public section

namespace Papers.arxiv_2608_03643

open Finset SimpleGraph

variable {V : Type*}

/-! ### 1. Two-Edge Matching Helpers and Unified MA-Ordering Argument for Theorem 1.4 -/

private lemma isMatchingEdgeSet_pair_of_disjoint [DecidableEq V]
    {G : SimpleGraph V} {x y a b : V}
    (hxy : G.Adj x y) (hab : G.Adj a b)
    (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y) :
    IsMatchingEdgeSet G {s(x, y), s(a, b)} ∧ #({s(x, y), s(a, b)} : Finset (Sym2 V)) = 2 := by
  have hno_share : ∀ z : V, ¬ (z ∈ s(x, y) ∧ z ∈ s(a, b)) := by
    rintro z ⟨hz1, hz2⟩
    rcases Sym2.mem_iff.mp hz1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hz2 with h1 | h2
    · exact hax h1.symm
    · exact hbx h2.symm
    · exact hay h1.symm
    · exact hby h2.symm
  have hne : s(x, y) ≠ s(a, b) := fun hEq ↦
    hno_share x ⟨Sym2.mem_mk_left x y, hEq ▸ Sym2.mem_mk_left x y⟩
  refine ⟨isMatchingEdgeSet_iff.mpr ⟨?_, ?_⟩, Finset.card_pair hne⟩
  · intro e he
    rcases mem_insert.mp he with rfl | he'
    · exact hxy
    · rw [mem_singleton.mp he']
      exact hab
  · intro e₁ he₁ e₂ he₂ z hz₁ hz₂
    rcases mem_insert.mp he₁ with rfl | he₁' <;> rcases mem_insert.mp he₂ with rfl | he₂'
    · rfl
    · rw [mem_singleton.mp he₂'] at hz₂
      exact (hno_share z ⟨hz₁, hz₂⟩).elim
    · rw [mem_singleton.mp he₁'] at hz₁
      exact (hno_share z ⟨hz₂, hz₁⟩).elim
    · rw [mem_singleton.mp he₁', mem_singleton.mp he₂']

private lemma degree_deleteEdges_singleton_of_ne [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V)
    [DecidableRel (G.deleteEdges {s(x, y)}).Adj] (hzx : z ≠ x) (hzy : z ≠ y) :
    (G.deleteEdges {s(x, y)}).degree z = G.degree z := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, and_iff_left_iff_imp]
  intro _ hEq
  rw [Sym2.eq_iff] at hEq
  rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact hzx h1
  · exact hzy h1

private lemma degree_deleteEdges_singleton_add_one [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} (hxy : G.Adj x y)
    [DecidableRel (G.deleteEdges {s(x, y)}).Adj] :
    (G.deleteEdges {s(x, y)}).degree x + 1 = G.degree x := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  have hEq : (G.deleteEdges {s(x, y)}).neighborFinset x = (G.neighborFinset x).erase y := by
    ext w
    simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, mem_erase]
    refine ⟨fun ⟨hadj, hne⟩ ↦ ⟨fun hwy ↦ hne (hwy ▸ rfl), hadj⟩,
      fun ⟨hwy, hadj⟩ ↦ ⟨hadj, fun he ↦ ?_⟩⟩
    rw [Sym2.eq_iff] at he
    rcases he with ⟨_, rfl⟩ | ⟨_, h2⟩
    · exact hwy rfl
    · exact hadj.ne h2.symm
  rw [hEq]
  exact Finset.card_erase_add_one ((G.mem_neighborFinset x y).mpr hxy)

private lemma backDegree_last_eq_degree [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {n : ℕ} (hn : 1 ≤ n) (v : Fin n ≃ V) :
    backDegree H v ⟨n - 1, by omega⟩ = H.degree (v ⟨n - 1, by omega⟩) := by
  let q : Fin n := ⟨n - 1, by omega⟩
  rw [backDegree_def, setDegree_def, ← card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp only [mem_inter, mem_neighborFinset, mem_prefixFinset_iff, and_iff_left_iff_imp]
  intro hadj
  have hne : v.symm w ≠ q := fun hEq ↦ by
    have hw : w = v q := by rw [← v.apply_symm_apply w, hEq]
    exact hadj.ne hw.symm
  have hlt := (v.symm w).isLt
  have hne_val : (v.symm w).val ≠ n - 1 := Fin.val_ne_of_ne hne
  omega

private lemma degree_last_le_setDegree_prefixFinset_sub_two_add_one [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {n : ℕ} (hn : 2 ≤ n) (v : Fin n ≃ V) :
    H.degree (v ⟨n - 1, by omega⟩) ≤
      setDegree H (v ⟨n - 1, by omega⟩) (prefixFinset v (n - 2)) + 1 := by
  let p : Fin n := ⟨n - 2, by omega⟩
  let q : Fin n := ⟨n - 1, by omega⟩
  rw [← card_neighborFinset_eq_degree, setDegree_def]
  have hsub : H.neighborFinset (v q) ⊆
      (H.neighborFinset (v q) ∩ prefixFinset v (n - 2)) ∪ {v p} := by
    intro w hw
    have hadj : H.Adj (v q) w := (H.mem_neighborFinset (v q) w).mp hw
    have hne_q : (v.symm w).val ≠ n - 1 :=
      Fin.val_ne_of_ne (fun hEq ↦
        hadj.ne ((v.apply_symm_apply w).symm.trans (congrArg v hEq)).symm)
    have hlt : (v.symm w).val < n := (v.symm w).isLt
    by_cases hlt2 : (v.symm w).val < n - 2
    · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨hw, (mem_prefixFinset_iff v).mpr hlt2⟩))
    · have hval_p : (v.symm w).val = n - 2 := by omega
      have heq_p : v.symm w = p := Fin.ext hval_p
      have hw_eq : w = v p := (v.apply_symm_apply w).symm.trans (congrArg v heq_p)
      exact mem_union.mpr (Or.inr (mem_singleton.mpr hw_eq))
  calc #(H.neighborFinset (v q)) ≤
        #((H.neighborFinset (v q) ∩ prefixFinset v (n - 2)) ∪ {v p}) :=
      Finset.card_le_card hsub
    _ ≤ #(H.neighborFinset (v q) ∩ prefixFinset v (n - 2)) + #{v p} :=
      Finset.card_union_le _ _
    _ = #(H.neighborFinset (v q) ∩ prefixFinset v (n - 2)) + 1 := by simp

private lemma exists_left_neighbor_maResidualGraph [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {n : ℕ} (v : Fin n ≃ V) (w : ℕ)
    {i : Fin n} (hbd : w + 1 ≤ backDegree H v i) :
    ∃ z ∈ prefixFinset v i.val, (maResidualGraph H v w).Adj (v i) z := by
  classical
  have hpos : 0 < backDegree (maResidualGraph H v w) v i := by
    rw [backDegree_maResidualGraph]; omega
  rw [backDegree_def, setDegree_def, Finset.card_pos] at hpos
  obtain ⟨z, hz⟩ := hpos
  rcases mem_inter.mp hz with ⟨hadj, hpref⟩
  exact ⟨z, hpref, ((maResidualGraph H v w).mem_neighborFinset (v i) z).mp hadj⟩

private lemma exists_left_neighbor_iteratedOrderingForest [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {n : ℕ} (v : Fin n ≃ V) (r : ℕ)
    {i : Fin n} (hbd : r + 1 ≤ backDegree H v i) :
    ∃ u ∈ prefixFinset v i.val, (iteratedOrderingForest H v r).Adj (v i) u := by
  classical
  obtain ⟨z, hz_pref, hz_adj⟩ := exists_left_neighbor_maResidualGraph H v r hbd
  let L := Finset.univ.filter fun j : Fin n ↦
    j < i ∧ (maResidualGraph H v r).Adj (v j) (v i)
  have hz_lt : v.symm z < i := Fin.lt_def.mpr ((mem_prefixFinset_iff v).mp hz_pref)
  have hL_ne : L.Nonempty := ⟨v.symm z, mem_filter.mpr
    ⟨mem_univ _, hz_lt, by simpa using hz_adj.symm⟩⟩
  let j₀ := L.min' hL_ne
  rcases (mem_filter.mp (min'_mem L hL_ne)).2 with ⟨hj₀_lt, hj₀_adj⟩
  refine ⟨v j₀, (mem_prefixFinset_iff v).mpr (by simpa using hj₀_lt), ?_⟩
  rw [iteratedOrderingForest_def]
  exact ((orderingForest_adj_of_lt (maResidualGraph H v r) v hj₀_lt).mpr
    ⟨hj₀_adj, fun l hlj₀ hladj ↦ not_le_of_gt hlj₀
      (min'_le L l (mem_filter.mpr ⟨mem_univ _, hlj₀.trans hj₀_lt, hladj⟩))⟩).symm

/-- Unified MA-ordering core of Theorem 1.4 (, Section 4,
lines 666–689): if `H` has minimum degree `≥ k` (`k ≥ 2`) and every vertex `z ≠ x` has degree
`≥ k + 1` in `H`, then for any `y ≠ x` there exist an MA ordering `v` of `H`, an edge
`s(a, b) ∈ H.edgeSet` disjoint from `{x, y}`, and a maximal forest `F'` of
`maResidualGraph H v (k - 1)` such that
`maSpanningSubgraph H v (k - 1) ⊔ F' ≤ H.deleteEdges {s(a, b)}`. -/
private lemma exists_disjoint_edge_and_maximalForest_le_deleteEdges [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {k : ℕ} (hk : 2 ≤ k) {x y : V} (hxy : x ≠ y)
    (_hdeg_x : k ≤ H.degree x) (hdeg_other : ∀ z : V, z ≠ x → k + 1 ≤ H.degree z) :
    ∃ (v : Fin (Fintype.card V) ≃ V) (a b : V) (F' : SimpleGraph V),
      IsMAOrdering H v ∧ H.Adj a b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧
      IsMaximalForest (maResidualGraph H v (k - 1)) F' ∧
      maSpanningSubgraph H v (k - 1) ⊔ F' ≤ H.deleteEdges {s(a, b)} := by
  classical
  let n := Fintype.card V
  have hn : 3 ≤ n := by
    have hlt := H.degree_lt_card_verts y
    have hy : k + 1 ≤ H.degree y := hdeg_other y hxy.symm
    dsimp only [n]; omega
  obtain ⟨v, hv, hv0, hmin⟩ := exists_isMAOrdering_starting_with_earliest H x y
  let i₀ : Fin n := ⟨0, by omega⟩
  let p : Fin n := ⟨n - 2, by omega⟩
  let q : Fin n := ⟨n - 1, by omega⟩
  have hne_x_of_adj_res : ∀ {w : ℕ}, 1 ≤ w → ∀ {u z : V},
      (maResidualGraph H v w).Adj u z → u ≠ x ∧ z ≠ x := by
    intro w hw u z hadj
    have hi₀_lt : i₀.val < w := by dsimp [i₀]; omega
    refine ⟨fun hux ↦ ?_, fun hzx ↦ ?_⟩
    · rw [hux, ← hv0] at hadj
      exact not_adj_maResidualGraph_of_lt H v hi₀_lt z hadj
    · rw [hzx, ← hv0] at hadj
      exact not_adj_maResidualGraph_of_lt H v hi₀_lt u hadj.symm
  have hspan_k : ∀ {a b : V}, (maResidualGraph H v k).Adj a b →
      maSpanningSubgraph H v (k - 1) ⊔ iteratedOrderingForest H v (k - 1) ≤
        H.deleteEdges {s(a, b)} := by
    intro a b hadj
    have hEq : maSpanningSubgraph H v (k - 1) ⊔ iteratedOrderingForest H v (k - 1) =
        maSpanningSubgraph H v k := by
      conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), maSpanningSubgraph_succ]
    rw [hEq]
    exact maSpanningSubgraph_le_deleteEdges_of_subset_maResidualGraph H v k
      (Set.singleton_subset_iff.mpr hadj)
  by_cases hyq : v q = y
  · have hdeg_y : k + 1 ≤ H.degree (v q) := hyq ▸ hdeg_other y hxy.symm
    have hpref_y : k ≤ setDegree H y (prefixFinset v (n - 2)) := by
      have hle := degree_last_le_setDegree_prefixFinset_sub_two_add_one H (by omega) v
      change H.degree (v q) ≤ setDegree H (v q) (prefixFinset v (n - 2)) + 1 at hle
      rw [hyq] at hle hdeg_y; omega
    have hlt_bd := lt_backDegree_penultimate_of_earliest_last hn hv hv0 hmin hyq
    have hbd_p : k + 1 ≤ backDegree H v p := by
      change setDegree H y (prefixFinset v (n - 2)) < backDegree H v p at hlt_bd
      omega
    obtain ⟨w, hw_pref, hw_adj⟩ := exists_left_neighbor_maResidualGraph H v k hbd_p
    rcases hne_x_of_adj_res (by omega) hw_adj with ⟨hvp_x, hwx⟩
    have hvp_y : v p ≠ y := by
      rw [← hyq]
      intro hEq
      have hval := Fin.val_eq_of_eq (v.injective hEq)
      dsimp [p, q] at hval
      omega
    have hwy : w ≠ y := by
      rw [← hyq]
      intro hEq
      have hlt : (v.symm w).val < n - 2 := (mem_prefixFinset_iff v).mp hw_pref
      rw [hEq, v.symm_apply_apply] at hlt
      dsimp [q] at hlt; omega
    exact ⟨v, v p, w, iteratedOrderingForest H v (k - 1), hv,
      maResidualGraph_le H v k hw_adj, hvp_x, hvp_y, hwx, hwy,
      isMaximalForest_iteratedOrderingForest hv (k - 1), hspan_k hw_adj⟩
  · have hvq_x : v q ≠ x := by
      rw [← hv0]
      intro hEq
      have hval := Fin.val_eq_of_eq (v.injective hEq)
      dsimp [q, i₀] at hval
      omega
    have hbd_q : k + 1 ≤ backDegree H v q := by
      rw [backDegree_last_eq_degree H (by omega) v]
      exact hdeg_other (v q) hvq_x
    obtain ⟨w, _, hw_adj⟩ := exists_left_neighbor_maResidualGraph H v k hbd_q
    rcases hne_x_of_adj_res (by omega) hw_adj with ⟨_, hwx⟩
    by_cases hwy : w ≠ y
    · exact ⟨v, v q, w, iteratedOrderingForest H v (k - 1), hv,
        maResidualGraph_le H v k hw_adj, hvq_x, hyq, hwx, hwy,
        isMaximalForest_iteratedOrderingForest hv (k - 1), hspan_k hw_adj⟩
    · push Not at hwy
      subst hwy
      obtain ⟨u, _, hu_adj⟩ :=
        exists_left_neighbor_iteratedOrderingForest H v (k - 1)
          (by omega : (k - 1) + 1 ≤ backDegree H v q)
      have hu_res : (maResidualGraph H v (k - 1)).Adj (v q) u := by
        have hu_ord : (orderingForest (maResidualGraph H v (k - 1)) v).Adj (v q) u := by
          rwa [← iteratedOrderingForest_def]
        exact orderingForest_le (maResidualGraph H v (k - 1)) v hu_ord
      rcases hne_x_of_adj_res (by omega : 1 ≤ k - 1) hu_res with ⟨_, hux⟩
      have huy : u ≠ w := by
        intro rfl
        have hEq_span : maSpanningSubgraph H v k =
            maSpanningSubgraph H v (k - 1) ⊔ iteratedOrderingForest H v (k - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), maSpanningSubgraph_succ]
        have hspan_adj : (maSpanningSubgraph H v k).Adj (v q) u := by
          rw [hEq_span]
          exact Or.inr hu_adj
        exact SimpleGraph.disjoint_left.mp
          (disjoint_maResidualGraph_maSpanningSubgraph H v k) (v q) u hw_adj hspan_adj
      have hwy_res : (maResidualGraph H v (k - 1)).Adj (v q) w := by
        have hEq_res : maResidualGraph H v k =
            maResidualGraph H v (k - 1) \ orderingForest (maResidualGraph H v (k - 1)) v := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), maResidualGraph_succ]
        have hw_sdiff :
            (maResidualGraph H v (k - 1) \ orderingForest (maResidualGraph H v (k - 1)) v).Adj
              (v q) w := hEq_res ▸ hw_adj
        exact hw_sdiff.1
      let F' := (iteratedOrderingForest H v (k - 1)).deleteEdges {s(v q, u)} ⊔
        SimpleGraph.edge (v q) w
      have hF'_max : IsMaximalForest (maResidualGraph H v (k - 1)) F' :=
        isMaximalForest_swap_iteratedOrderingForest_last (by omega) hv (k - 1) hu_adj hwy_res
      have hF'_le : F' ≤ H :=
        (isMaximalForest_iff.mp hF'_max).1.trans (maResidualGraph_le H v (k - 1))
      have hdisj₁ : Disjoint ({s(v q, u)} : Set (Sym2 V))
          (maSpanningSubgraph H v (k - 1)).edgeSet := by
        rw [Set.disjoint_singleton_left]
        intro hmem
        exact SimpleGraph.disjoint_left.mp
          (disjoint_maResidualGraph_maSpanningSubgraph H v (k - 1)) (v q) u hu_res hmem
      have hdisj₂ : Disjoint ({s(v q, u)} : Set (Sym2 V)) F'.edgeSet := by
        rw [Set.disjoint_singleton_left]
        intro hmem
        rcases hmem with hdel | hedge
        · exact (deleteEdges_adj.mp hdel).2 (Set.mem_singleton _)
        · rcases (SimpleGraph.edge_adj (v q) w (v q) u).mp hedge with
            ⟨⟨_, h1⟩ | ⟨h1, _⟩, _⟩
          · exact huy h1
          · exact hw_adj.ne h1
      exact ⟨v, v q, u, F', hv, maResidualGraph_le H v (k - 1) hu_res,
        hvq_x, hyq, hux, huy, hF'_max,
        maSpanningSubgraph_sup_le_deleteEdges H v k hF'_le hdisj₁ hdisj₂⟩

/-! ### 2. Theorem 1.4: Removable Matchings of Size Two -/

/-- **Theorem 1.4 ($k$-connected version, , Section 1 p. 3 &
Section 4 pp. 10–11)**: let $k \ge 2$ and let $G$ be a $k$-connected simple graph with
$\forall v,\ k + 1 \le G.\mathrm{degree}\ v$. Then $G$ contains a matching $M$ of size `#M = 2`
such that `G.deleteEdges M` is $k$-connected. -/
theorem exists_matching_two_isVertexConnected_deleteEdges [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k)
    (hconn : G.IsVertexConnected k) (hdeg : ∀ v : V, k + 1 ≤ G.degree v) :
    ∃ M : Finset (Sym2 V), IsMatchingEdgeSet G M ∧ #M = 2 ∧
      (G.deleteEdges (M : Set (Sym2 V))).IsVertexConnected k := by
  classical
  have hnot_min : ¬ IsMinVertexConnected G k := by
    intro hmin
    have hcard := card_degree_eq_ge_of_isMinVertexConnected (by omega : 1 ≤ k) hmin
    have hemp : (Finset.univ.filter fun v : V ↦ G.degree v = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro v _
      have := hdeg v
      omega
    rw [hemp, Finset.card_empty] at hcard
    omega
  rw [isMinVertexConnected_iff] at hnot_min
  push Not at hnot_min
  obtain ⟨e, heG, hH_conn⟩ := hnot_min hconn
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hxy_adj : G.Adj x y := heG
    set H := G.deleteEdges {s(x, y)}
    have hdeg_H_other : ∀ z : V, z ≠ x → z ≠ y → k + 1 ≤ H.degree z := by
      intro z hzx hzy
      change k + 1 ≤ (G.deleteEdges {s(x, y)}).degree z
      rw [degree_deleteEdges_singleton_of_ne G x y z hzx hzy]
      exact hdeg z
    have hdeg_H_x : k ≤ H.degree x := by
      have h1 : H.degree x + 1 = G.degree x := degree_deleteEdges_singleton_add_one hxy_adj
      have h2 := hdeg x
      omega
    have hdeg_H_y : k ≤ H.degree y := by
      have h1 : (G.deleteEdges {s(y, x)}).degree y + 1 = G.degree y :=
        degree_deleteEdges_singleton_add_one hxy_adj.symm
      have h2 : H.degree y = (G.deleteEdges {s(y, x)}).degree y := by
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        congr 1; ext w; simp [H, Sym2.eq_swap]
      have h3 := hdeg y
      omega
    have hfinish : ∀ {a b : V}, H.Adj a b → a ≠ x → a ≠ y → b ≠ x → b ≠ y →
        (H.deleteEdges {s(a, b)}).IsVertexConnected k →
        ∃ M : Finset (Sym2 V), IsMatchingEdgeSet G M ∧ #M = 2 ∧
          (G.deleteEdges (M : Set (Sym2 V))).IsVertexConnected k := by
      intro a b hab hax hay hbx hby hconn2
      refine ⟨{s(x, y), s(a, b)}, ?_⟩
      rcases isMatchingEdgeSet_pair_of_disjoint hxy_adj (deleteEdges_le _ hab)
        hax hay hbx hby with ⟨hM, hcard⟩
      refine ⟨hM, hcard, ?_⟩
      have hdel_eq : G.deleteEdges (({s(x, y), s(a, b)} : Finset (Sym2 V)) : Set (Sym2 V)) =
          H.deleteEdges {s(a, b)} := by
        ext u w
        simp only [deleteEdges_adj, Finset.coe_insert, Finset.coe_singleton,
          Set.mem_insert_iff, Set.mem_singleton_iff, H]
        tauto
      rwa [hdel_eq]
    by_cases hxy_deg : H.degree x = k ∧ H.degree y = k
    · rcases hxy_deg with ⟨hdeg_x_eq, hdeg_y_eq⟩
      have hnot_min_H : ¬ IsMinVertexConnected H k := by
        intro hmin_H
        have hcard := card_degree_eq_ge_of_isMinVertexConnected (by omega : 1 ≤ k) hmin_H
        have hsub : (Finset.univ.filter fun v : V ↦ H.degree v = k) ⊆ {x, y} := by
          intro z hz
          rw [mem_filter] at hz
          by_contra hnot
          simp only [mem_insert, mem_singleton, not_or] at hnot
          have := hdeg_H_other z hnot.1 hnot.2
          omega
        have hle : #(Finset.univ.filter fun v : V ↦ H.degree v = k) ≤ 2 :=
          (Finset.card_le_card hsub).trans Finset.card_le_two
        omega
      rw [isMinVertexConnected_iff] at hnot_min_H
      push Not at hnot_min_H
      obtain ⟨f, hfH, hH'_conn⟩ := hnot_min_H hH_conn
      induction f using Sym2.inductionOn with
      | _ a b =>
        have hab : H.Adj a b := hfH
        have hdeg_H' : ∀ z : V, k ≤ (H.deleteEdges {s(a, b)}).degree z := by
          intro z
          have hle := hH'_conn.le_encard_neighborSet z
          rw [← (H.deleteEdges {s(a, b)}).coe_neighborFinset z,
            Set.encard_coe_eq_coe_finsetCard,
            (H.deleteEdges {s(a, b)}).card_neighborFinset_eq_degree] at hle
          exact_mod_cast hle
        have ha_gt : k + 1 ≤ H.degree a := by
          have h1 : (H.deleteEdges {s(a, b)}).degree a + 1 = H.degree a :=
            degree_deleteEdges_singleton_add_one hab
          have h2 := hdeg_H' a
          omega
        have hb_gt : k + 1 ≤ H.degree b := by
          have h1 : (H.deleteEdges {s(b, a)}).degree b + 1 = H.degree b :=
            degree_deleteEdges_singleton_add_one hab.symm
          have h2 : (H.deleteEdges {s(a, b)}).degree b =
              (H.deleteEdges {s(b, a)}).degree b := by
            rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
            congr 1; ext w; simp [Sym2.eq_swap]
          have h3 := hdeg_H' b
          omega
        have hax : a ≠ x := by rintro rfl; omega
        have hay : a ≠ y := by rintro rfl; omega
        have hbx : b ≠ x := by rintro rfl; omega
        have hby : b ≠ y := by rintro rfl; omega
        exact hfinish hab hax hay hbx hby hH'_conn
    · have hcase : k + 1 ≤ H.degree y ∨ k + 1 ≤ H.degree x := by omega
      rcases hcase with hy_gt | hx_gt
      · have hother : ∀ z : V, z ≠ x → k + 1 ≤ H.degree z := by
          intro z hzx
          by_cases hzy : z = y
          · exact hzy ▸ hy_gt
          · exact hdeg_H_other z hzx hzy
        obtain ⟨v, a, b, F', hv, hab, hax, hay, hbx, hby, hF', hle⟩ :=
          exists_disjoint_edge_and_maximalForest_le_deleteEdges H hk hxy_adj.ne hdeg_H_x hother
        have hconn_sub : (maSpanningSubgraph H v (k - 1) ⊔ F').IsVertexConnected k :=
          isVertexConnected_maSpanningSubgraph_sup_of_isMaximalForest hv (by omega) hH_conn hF'
        exact hfinish hab hax hay hbx hby (hconn_sub.mono hle)
      · have hother : ∀ z : V, z ≠ y → k + 1 ≤ H.degree z := by
          intro z hzy
          by_cases hzx : z = x
          · exact hzx ▸ hx_gt
          · exact hdeg_H_other z hzx hzy
        obtain ⟨v, a, b, F', hv, hab, hay, hax, hby, hbx, hF', hle⟩ :=
          exists_disjoint_edge_and_maximalForest_le_deleteEdges H hk hxy_adj.ne.symm hdeg_H_y
            hother
        have hconn_sub : (maSpanningSubgraph H v (k - 1) ⊔ F').IsVertexConnected k :=
          isVertexConnected_maSpanningSubgraph_sup_of_isMaximalForest hv (by omega) hH_conn hF'
        exact hfinish hab hax hay hbx hby (hconn_sub.mono hle)

/-- **Theorem 1.4 (`minDegree` variant for $k$-connected graphs, ,
Section 1 p. 3 & Section 4 pp. 10–11)**: if `G` is $k$-connected ($k \ge 2$) with
`k + 1 ≤ G.minDegree`, then `G` contains a removable matching `M` of size `#M = 2`. -/
theorem exists_matching_two_isVertexConnected_deleteEdges_of_minDegree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k)
    (hconn : G.IsVertexConnected k) (hmin : k + 1 ≤ G.minDegree) :
    ∃ M : Finset (Sym2 V), IsMatchingEdgeSet G M ∧ #M = 2 ∧
      (G.deleteEdges (M : Set (Sym2 V))).IsVertexConnected k := by
  have hcard : k + 1 ≤ Fintype.card V := by
    have hle := hconn.add_one_le_card
    rw [ENat.card_eq_coe_fintype_card] at hle
    exact_mod_cast hle
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact exists_matching_two_isVertexConnected_deleteEdges hk hconn
    fun v ↦ hmin.trans (G.minDegree_le_degree v)

/-- **Theorem 1.4 ($k$-edge-connected version, , Section 1 p. 3 &
Section 4 pp. 10–11)**: let $k \ge 2$ and let $G$ be a $k$-edge-connected simple graph with
$\forall v,\ k + 1 \le G.\mathrm{degree}\ v$. Then $G$ contains a matching $M$ of size `#M = 2`
such that `G.deleteEdges M` is $k$-edge-connected. -/
theorem exists_matching_two_isEdgeConnected_deleteEdges [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k)
    (hconn : G.IsEdgeConnected k) (hdeg : ∀ v : V, k + 1 ≤ G.degree v) :
    ∃ M : Finset (Sym2 V), IsMatchingEdgeSet G M ∧ #M = 2 ∧
      (G.deleteEdges (M : Set (Sym2 V))).IsEdgeConnected k := by
  classical
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  have hcard_V : 2 ≤ Fintype.card V := by
    have := G.degree_lt_card_verts v₀
    have := hdeg v₀
    omega
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hnot_min : ¬ IsMinEdgeConnected G k := by
    intro hmin
    have hcard := card_degree_eq_ge_of_isMinEdgeConnected hmin
    have hemp : (Finset.univ.filter fun v : V ↦ G.degree v = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro v _
      have := hdeg v
      omega
    rw [hemp, Finset.card_empty] at hcard
    omega
  rw [isMinEdgeConnected_iff] at hnot_min
  push Not at hnot_min
  obtain ⟨e, heG, hH_conn⟩ := hnot_min hconn
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hxy_adj : G.Adj x y := heG
    set H := G.deleteEdges {s(x, y)}
    have hdeg_H_other : ∀ z : V, z ≠ x → z ≠ y → k + 1 ≤ H.degree z := by
      intro z hzx hzy
      change k + 1 ≤ (G.deleteEdges {s(x, y)}).degree z
      rw [degree_deleteEdges_singleton_of_ne G x y z hzx hzy]
      exact hdeg z
    have hdeg_H_x : k ≤ H.degree x := by
      have h1 : H.degree x + 1 = G.degree x := degree_deleteEdges_singleton_add_one hxy_adj
      have h2 := hdeg x
      omega
    have hdeg_H_y : k ≤ H.degree y := by
      have h1 : (G.deleteEdges {s(y, x)}).degree y + 1 = G.degree y :=
        degree_deleteEdges_singleton_add_one hxy_adj.symm
      have h2 : H.degree y = (G.deleteEdges {s(y, x)}).degree y := by
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        congr 1; ext w; simp [H, Sym2.eq_swap]
      have h3 := hdeg y
      omega
    have hfinish : ∀ {a b : V}, H.Adj a b → a ≠ x → a ≠ y → b ≠ x → b ≠ y →
        (H.deleteEdges {s(a, b)}).IsEdgeConnected k →
        ∃ M : Finset (Sym2 V), IsMatchingEdgeSet G M ∧ #M = 2 ∧
          (G.deleteEdges (M : Set (Sym2 V))).IsEdgeConnected k := by
      intro a b hab hax hay hbx hby hconn2
      refine ⟨{s(x, y), s(a, b)}, ?_⟩
      rcases isMatchingEdgeSet_pair_of_disjoint hxy_adj (deleteEdges_le _ hab)
        hax hay hbx hby with ⟨hM, hcard⟩
      refine ⟨hM, hcard, ?_⟩
      have hdel_eq : G.deleteEdges (({s(x, y), s(a, b)} : Finset (Sym2 V)) : Set (Sym2 V)) =
          H.deleteEdges {s(a, b)} := by
        ext u w
        simp only [deleteEdges_adj, Finset.coe_insert, Finset.coe_singleton,
          Set.mem_insert_iff, Set.mem_singleton_iff, H]
        tauto
      rwa [hdel_eq]
    by_cases hxy_deg : H.degree x = k ∧ H.degree y = k
    · rcases hxy_deg with ⟨hdeg_x_eq, hdeg_y_eq⟩
      have hnot_min_H : ¬ IsMinEdgeConnected H k := by
        intro hmin_H
        have hcard := card_degree_eq_ge_of_isMinEdgeConnected hmin_H
        have hsub : (Finset.univ.filter fun v : V ↦ H.degree v = k) ⊆ {x, y} := by
          intro z hz
          rw [mem_filter] at hz
          by_contra hnot
          simp only [mem_insert, mem_singleton, not_or] at hnot
          have := hdeg_H_other z hnot.1 hnot.2
          omega
        have hle : #(Finset.univ.filter fun v : V ↦ H.degree v = k) ≤ 2 :=
          (Finset.card_le_card hsub).trans Finset.card_le_two
        omega
      rw [isMinEdgeConnected_iff] at hnot_min_H
      push Not at hnot_min_H
      obtain ⟨f, hfH, hH'_conn⟩ := hnot_min_H hH_conn
      induction f using Sym2.inductionOn with
      | _ a b =>
        have hab : H.Adj a b := hfH
        have hdeg_H' : ∀ z : V, k ≤ (H.deleteEdges {s(a, b)}).degree z := fun z ↦ by
          have hle := hH'_conn.le_degree (u := z)
          exact_mod_cast hle
        have ha_gt : k + 1 ≤ H.degree a := by
          have h1 : (H.deleteEdges {s(a, b)}).degree a + 1 = H.degree a :=
            degree_deleteEdges_singleton_add_one hab
          have h2 := hdeg_H' a
          omega
        have hb_gt : k + 1 ≤ H.degree b := by
          have h1 : (H.deleteEdges {s(b, a)}).degree b + 1 = H.degree b :=
            degree_deleteEdges_singleton_add_one hab.symm
          have h2 : (H.deleteEdges {s(a, b)}).degree b =
              (H.deleteEdges {s(b, a)}).degree b := by
            rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
            congr 1; ext w; simp [Sym2.eq_swap]
          have h3 := hdeg_H' b
          omega
        have hax : a ≠ x := by rintro rfl; omega
        have hay : a ≠ y := by rintro rfl; omega
        have hbx : b ≠ x := by rintro rfl; omega
        have hby : b ≠ y := by rintro rfl; omega
        exact hfinish hab hax hay hbx hby hH'_conn
    · have hcase : k + 1 ≤ H.degree y ∨ k + 1 ≤ H.degree x := by omega
      rcases hcase with hy_gt | hx_gt
      · have hother : ∀ z : V, z ≠ x → k + 1 ≤ H.degree z := by
          intro z hzx
          by_cases hzy : z = y
          · exact hzy ▸ hy_gt
          · exact hdeg_H_other z hzx hzy
        obtain ⟨v, a, b, F', hv, hab, hax, hay, hbx, hby, hF', hle⟩ :=
          exists_disjoint_edge_and_maximalForest_le_deleteEdges H hk hxy_adj.ne hdeg_H_x hother
        have hconn_sub : (maSpanningSubgraph H v (k - 1) ⊔ F').IsEdgeConnected k :=
          isEdgeConnected_maSpanningSubgraph_sup_of_isMaximalForest hv (by omega) hH_conn hF'
        exact hfinish hab hax hay hbx hby (hconn_sub.mono hle)
      · have hother : ∀ z : V, z ≠ y → k + 1 ≤ H.degree z := by
          intro z hzy
          by_cases hzx : z = x
          · exact hzx ▸ hx_gt
          · exact hdeg_H_other z hzx hzy
        obtain ⟨v, a, b, F', hv, hab, hay, hax, hby, hbx, hF', hle⟩ :=
          exists_disjoint_edge_and_maximalForest_le_deleteEdges H hk hxy_adj.ne.symm hdeg_H_y
            hother
        have hconn_sub : (maSpanningSubgraph H v (k - 1) ⊔ F').IsEdgeConnected k :=
          isEdgeConnected_maSpanningSubgraph_sup_of_isMaximalForest hv (by omega) hH_conn hF'
        exact hfinish hab hax hay hbx hby (hconn_sub.mono hle)

/-- **Theorem 1.4 (`minDegree` variant for $k$-edge-connected graphs,
, Section 1 p. 3 & Section 4 pp. 10–11)**: if `G` is
$k$-edge-connected ($k \ge 2$) with `k + 1 ≤ G.minDegree`, then `G` contains a removable matching
`M` of size `#M = 2`. -/
theorem exists_matching_two_isEdgeConnected_deleteEdges_of_minDegree [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k)
    (hconn : G.IsEdgeConnected k) (hmin : k + 1 ≤ G.minDegree) :
    ∃ M : Finset (Sym2 V), IsMatchingEdgeSet G M ∧ #M = 2 ∧
      (G.deleteEdges (M : Set (Sym2 V))).IsEdgeConnected k :=
  exists_matching_two_isEdgeConnected_deleteEdges hk hconn
    fun v ↦ hmin.trans (G.minDegree_le_degree v)

/-! ### 3. Theorem 4.4: Removable Vertex in $k$-Edge-Connected Graphs -/

private def IsValidVertexCut [Fintype V] [DecidableEq V] (v : V) (A : Finset V) : Prop :=
  v ∉ A ∧ A.Nonempty ∧ (insert v A)ᶜ.Nonempty

private def vertexCutCap [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (A : Finset V) : ℕ :=
  ∑ u ∈ A, setDegree G u (insert v A)ᶜ

private def IsMinVertexCut [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (v : V) (A : Finset V) : Prop :=
  IsValidVertexCut v A ∧ vertexCutCap G v A ≤ k - 1 ∧
    ∀ A' : Finset V, IsValidVertexCut v A' → vertexCutCap G v A ≤ vertexCutCap G v A'

private lemma sum_setDegree_singleton_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (v : V) :
    ∑ u ∈ A, setDegree G u {v} = setDegree G v A := by
  have h1 : ∑ u ∈ A, setDegree G u {v} = #(A.filter fun u ↦ G.Adj v u) := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [setDegree_def]
    split_ifs with hadj
    · have hEq : G.neighborFinset u ∩ {v} = {v} :=
        Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr
          ((G.mem_neighborFinset u v).mpr hadj.symm))
      rw [hEq, Finset.card_singleton]
    · have hEq : G.neighborFinset u ∩ {v} = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
          rcases mem_inter.mp hz with ⟨hz1, hz2⟩
          rw [mem_singleton.mp hz2] at hz1
          exact hadj ((G.mem_neighborFinset u v).mp hz1).symm
      rw [hEq, Finset.card_empty]
  rw [h1, setDegree_def]
  congr 1
  ext u
  simp only [mem_filter, mem_inter, mem_neighborFinset, and_comm]

private lemma cutDegree_eq_vertexCutCap_add_setDegree [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} {A : Finset V} (hv : v ∉ A) :
    cutDegree G A = vertexCutCap G v A + setDegree G v A := by
  rw [cutDegree_eq_sum_setDegree_compl, vertexCutCap, ← sum_setDegree_singleton_eq G A v,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hdisj : Disjoint (insert v A)ᶜ ({v} : Finset V) :=
    Finset.disjoint_singleton_right.mpr (by simp)
  have hunion : (insert v A)ᶜ ∪ {v} = Aᶜ := by
    ext z
    simp only [mem_union, mem_compl, mem_insert, mem_singleton]
    by_cases hzv : z = v
    · subst hzv; simp [hv]
    · simp [hzv]
  rw [← setDegree_add_setDegree_disjoint G u hdisj, hunion]

private lemma compl_insert_compl_of_notMem [Fintype V] [DecidableEq V]
    {v : V} {A : Finset V} (hv : v ∉ A) :
    (insert v (insert v A)ᶜ)ᶜ = A := by
  ext z
  simp only [mem_compl, mem_insert]
  by_cases hzv : z = v
  · subst hzv; simp [hv]
  · simp [hzv]

private lemma isValidVertexCut_compl [Fintype V] [DecidableEq V] {v : V} {A : Finset V}
    (h : IsValidVertexCut v A) :
    IsValidVertexCut v (insert v A)ᶜ := by
  rcases h with ⟨hv, hAne, hBne⟩
  refine ⟨by simp, hBne, ?_⟩
  rwa [compl_insert_compl_of_notMem hv]

private lemma vertexCutCap_compl [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} {A : Finset V} (hv : v ∉ A) :
    vertexCutCap G v (insert v A)ᶜ = vertexCutCap G v A := by
  set B := (insert v A)ᶜ
  have hvB : v ∉ B := by simp [B]
  have hB_cut : cutDegree G B = vertexCutCap G v B + setDegree G v B :=
    cutDegree_eq_vertexCutCap_add_setDegree G hvB
  have hB_cut2 : cutDegree G B = setDegree G v B + vertexCutCap G v A := by
    have hEq : cutDegree G B = cutDegree G (insert v A) := by
      dsimp [B]; rw [cutDegree_compl]
    rw [hEq, cutDegree_eq_sum_setDegree_compl, Finset.sum_insert hv]
    rfl
  omega

private lemma isMinVertexCut_compl [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {v : V} {A : Finset V}
    (h : IsMinVertexCut G k v A) :
    IsMinVertexCut G k v (insert v A)ᶜ := by
  rcases h with ⟨hval, hle, hmin⟩
  have hcap := vertexCutCap_compl G hval.1
  exact ⟨isValidVertexCut_compl hval, hcap.symm ▸ hle,
    fun A' hA' ↦ hcap.symm ▸ hmin A' hA'⟩

private lemma exists_isMinVertexCut_of_not_isEdgeConnected_induce_compl
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (v : V)
    (hnot : ¬ (G.induce ({v}ᶜ : Set V)).IsEdgeConnected k) :
    ∃ A : Finset V, IsMinVertexCut G k v A := by
  classical
  rw [isEdgeConnected_iff_forall_cutDegree] at hnot
  push Not at hnot
  obtain ⟨X, hXne, hXc_ne, hXcut⟩ := hnot
  let emb : ({v}ᶜ : Set V) ↪ V := Function.Embedding.subtype _
  let A₀ : Finset V := X.map emb
  have hvA₀ : v ∉ A₀ := by
    intro hmem
    rcases mem_map.mp hmem with ⟨x, _, hxv⟩
    exact x.2 hxv
  have hA₀_ne : A₀.Nonempty := hXne.map
  have hB₀_ne : (insert v A₀)ᶜ.Nonempty := by
    obtain ⟨y, hy⟩ := hXc_ne
    refine ⟨y.1, mem_compl.mpr ?_⟩
    rw [mem_insert, not_or]
    refine ⟨y.2, fun hmem ↦ (mem_compl.mp hy) ?_⟩
    rcases mem_map.mp hmem with ⟨x, hxX, hxy⟩
    have : x = y := Subtype.ext hxy
    exact this ▸ hxX
  have hval₀ : IsValidVertexCut v A₀ := ⟨hvA₀, hA₀_ne, hB₀_ne⟩
  have hcap₀ : vertexCutCap G v A₀ = cutDegree (G.induce ({v}ᶜ : Set V)) X := by
    rw [vertexCutCap, cutDegree_eq_sum_setDegree_compl, Finset.sum_map]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [setDegree_def, setDegree_def]
    refine (Finset.card_bij (fun y _ ↦ y.1) ?_ ?_ ?_).symm
    · intro y hy
      rcases mem_inter.mp hy with ⟨hyN, hyXc⟩
      have hadj : G.Adj x.1 y.1 := ((G.induce ({v}ᶜ : Set V)).mem_neighborFinset x y).mp hyN
      refine mem_inter.mpr ⟨(G.mem_neighborFinset x.1 y.1).mpr hadj, mem_compl.mpr ?_⟩
      rw [mem_insert, not_or]
      refine ⟨y.2, fun hmem ↦ (mem_compl.mp hyXc) ?_⟩
      rcases mem_map.mp hmem with ⟨z, hzX, hzy⟩
      exact Subtype.ext hzy ▸ hzX
    · intro y₁ _ y₂ _ hEq
      exact Subtype.ext hEq
    · intro z hz
      rcases mem_inter.mp hz with ⟨hzN, hzB⟩
      have hadj : G.Adj x.1 z := (G.mem_neighborFinset x.1 z).mp hzN
      rw [mem_compl, mem_insert, not_or] at hzB
      refine ⟨⟨z, hzB.1⟩, mem_inter.mpr
        ⟨((G.induce ({v}ᶜ : Set V)).mem_neighborFinset x ⟨z, hzB.1⟩).mpr hadj,
          mem_compl.mpr fun hmem ↦ hzB.2 (mem_map_of_mem emb hmem)⟩, rfl⟩
  let S : Finset (Finset V) := Finset.univ.filter (IsValidVertexCut v)
  have hA₀_S : A₀ ∈ S := mem_filter.mpr ⟨mem_univ _, hval₀⟩
  obtain ⟨A, hAS, hmin⟩ := Finset.exists_min_image S (vertexCutCap G v) ⟨A₀, hA₀_S⟩
  have hval : IsValidVertexCut v A := (mem_filter.mp hAS).2
  have hle₀ : vertexCutCap G v A ≤ vertexCutCap G v A₀ := hmin A₀ hA₀_S
  refine ⟨A, hval, by omega, fun A' hval' ↦ hmin A' (mem_filter.mpr ⟨mem_univ _, hval'⟩)⟩

private lemma exists_setDegree_compl_eq_zero_of_isMinVertexCut
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (hdeg : ∀ u : V, k + 1 ≤ G.degree u) {v : V} {A : Finset V}
    (hA : IsMinVertexCut G k v A) :
    ∃ w ∈ A, setDegree G w (insert v A)ᶜ = 0 := by
  rcases hA with ⟨⟨hvA, hAne, _⟩, hcap_le, _⟩
  by_contra hnot
  push Not at hnot
  have hpos : ∀ u ∈ A, 1 ≤ setDegree G u (insert v A)ᶜ :=
    fun u hu ↦ Nat.pos_of_ne_zero (hnot u hu)
  obtain ⟨u₀, hu₀⟩ := hAne
  have hu₀_in : setDegree G u₀ (insert v A) ≤ #A := by
    rw [setDegree_def]
    have hsub : G.neighborFinset u₀ ∩ insert v A ⊆ (insert v A).erase u₀ := by
      intro z hz
      rcases mem_inter.mp hz with ⟨hzN, hzI⟩
      exact mem_erase.mpr ⟨((G.mem_neighborFinset u₀ z).mp hzN).ne.symm, hzI⟩
    calc #(G.neighborFinset u₀ ∩ insert v A) ≤ #((insert v A).erase u₀) :=
          Finset.card_le_card hsub
      _ = #(insert v A) - 1 := Finset.card_erase_of_mem (mem_insert_of_mem hu₀)
      _ = #A := by rw [Finset.card_insert_of_notMem hvA]; omega
  have hu₀_tot := setDegree_add_setDegree_compl G u₀ (insert v A)
  have hu₀_deg := hdeg u₀
  have herase_sum : #A - 1 ≤ ∑ u ∈ A.erase u₀, setDegree G u (insert v A)ᶜ := by
    calc #A - 1 = #(A.erase u₀) := (Finset.card_erase_of_mem hu₀).symm
      _ = ∑ _ ∈ A.erase u₀, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ u ∈ A.erase u₀, setDegree G u (insert v A)ᶜ :=
          Finset.sum_le_sum fun u hu ↦ hpos u (erase_subset u₀ A hu)
  have hcap_split : vertexCutCap G v A =
      setDegree G u₀ (insert v A)ᶜ + ∑ u ∈ A.erase u₀, setDegree G u (insert v A)ᶜ := by
    rw [vertexCutCap, ← Finset.add_sum_erase A _ hu₀]
  have hcard_pos : 1 ≤ #A := Finset.card_pos.mpr ⟨u₀, hu₀⟩
  omega

private lemma vertexCutCap_inter_add_vertexCutCap_union_le
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v w : V} {A T : Finset V} (hvA : v ∉ A)
    (hwB : setDegree G w (insert v A)ᶜ = 0) (hwT : w ∉ T) (hvT : v ∉ T) :
    vertexCutCap G w (A ∩ T) + vertexCutCap G v (A ∪ T) ≤
      vertexCutCap G v A + vertexCutCap G w T := by
  have hvAT : v ∉ A ∪ T := by
    rw [mem_union, not_or]
    exact ⟨hvA, hvT⟩
  have hwAT : w ∉ A ∩ T := fun h ↦ hwT (mem_inter.mp h).2
  have hsubmod := cutDegree_inter_add_cutDegree_union_le G A T
  rw [cutDegree_eq_vertexCutCap_add_setDegree G hvA,
    cutDegree_eq_vertexCutCap_add_setDegree G hwT,
    cutDegree_eq_vertexCutCap_add_setDegree G hwAT,
    cutDegree_eq_vertexCutCap_add_setDegree G hvAT] at hsubmod
  have hv_mono : setDegree G v A ≤ setDegree G v (A ∪ T) :=
    setDegree_mono_set G v subset_union_left
  have hw_eq : setDegree G w T = setDegree G w (A ∩ T) := by
    have hdisj : Disjoint (A ∩ T) (T \ A) := disjoint_sdiff_self_right.mono_left inter_subset_left
    have hunion : (A ∩ T) ∪ (T \ A) = T := by
      ext z
      simp only [mem_union, mem_inter, mem_sdiff]
      by_cases hz : z ∈ A <;> simp [hz]
    have hadd := setDegree_add_setDegree_disjoint G w hdisj
    rw [hunion] at hadd
    have hsub : T \ A ⊆ (insert v A)ᶜ := by
      intro z hz
      rcases mem_sdiff.mp hz with ⟨hzT, hzA⟩
      rw [mem_compl, mem_insert, not_or]
      exact ⟨fun hzv ↦ hvT (hzv ▸ hzT), hzA⟩
    have hzero : setDegree G w (T \ A) = 0 :=
      Nat.eq_zero_of_le_zero ((setDegree_mono_set G w hsub).trans hwB.le)
    omega
  omega

/-- **Theorem 4.4 (, Section 4, p. 11; Mader 1986)**:
every finite $k$-edge-connected simple graph $G$ ($k \ge 1$) with
$\forall v,\ k + 1 \le G.\mathrm{degree}\ v$ contains a vertex $v$ such that $G - v$
(`G.induce ({v}ᶜ : Set V)`) is $k$-edge-connected. -/
theorem exists_vertex_isEdgeConnected_induce_compl [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hconn : G.IsEdgeConnected k) (hdeg : ∀ v : V, k + 1 ≤ G.degree v) :
    ∃ v : V, (G.induce ({v}ᶜ : Set V)).IsEdgeConnected k := by
  classical
  by_contra hnot_all
  push Not at hnot_all
  let Pairs : Finset (V × Finset V) :=
    Finset.univ.filter fun p : V × Finset V ↦ IsMinVertexCut G k p.1 p.2
  have hPairs_ne : Pairs.Nonempty := by
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    obtain ⟨A₀, hA₀⟩ :=
      exists_isMinVertexCut_of_not_isEdgeConnected_induce_compl hk v₀ (hnot_all v₀)
    exact ⟨(v₀, A₀), mem_filter.mpr ⟨mem_univ _, hA₀⟩⟩
  obtain ⟨⟨v, A⟩, hmem, hmin_card⟩ :=
    Finset.exists_min_image Pairs (fun p ↦ #p.2) hPairs_ne
  have hA_min : IsMinVertexCut G k v A := (mem_filter.mp hmem).2
  have hcard_le : ∀ (u : V) (C : Finset V), IsMinVertexCut G k u C → #A ≤ #C :=
    fun u C hC ↦ hmin_card (u, C) (mem_filter.mpr ⟨mem_univ _, hC⟩)
  obtain ⟨w, hwA, hwB⟩ := exists_setDegree_compl_eq_zero_of_isMinVertexCut hk hdeg hA_min
  obtain ⟨X₀, hX₀⟩ :=
    exists_isMinVertexCut_of_not_isEdgeConnected_induce_compl hk w (hnot_all w)
  have hex_T : ∃ T : Finset V, IsMinVertexCut G k w T ∧ v ∉ T := by
    by_cases hvX₀ : v ∉ X₀
    · exact ⟨X₀, hX₀, hvX₀⟩
    · push Not at hvX₀
      exact ⟨(insert w X₀)ᶜ, isMinVertexCut_compl hX₀,
        fun h ↦ (mem_compl.mp h) (mem_insert_of_mem hvX₀)⟩
  obtain ⟨T, hT_min, hvT⟩ := hex_T
  have hS_min : IsMinVertexCut G k w (insert w T)ᶜ := isMinVertexCut_compl hT_min
  rcases hA_min with ⟨⟨hvA, hAne, hBne⟩, hA_le, hA_opt⟩
  rcases hT_min with ⟨⟨hwT, hTne, hSne⟩, hT_le, hT_opt⟩
  have hAT_ne : (A ∩ T).Nonempty := by
    by_contra hAT_emp
    rw [Finset.not_nonempty_iff_eq_empty] at hAT_emp
    have hT_sub_B : T ⊆ (insert v A)ᶜ := by
      intro z hzT
      rw [mem_compl, mem_insert, not_or]
      refine ⟨fun hzv ↦ hvT (hzv ▸ hzT), fun hzA ↦ ?_⟩
      have : z ∈ (∅ : Finset V) := hAT_emp ▸ mem_inter.mpr ⟨hzA, hzT⟩
      exact notMem_empty z this
    have hwT_deg : setDegree G w T = 0 :=
      Nat.eq_zero_of_le_zero ((setDegree_mono_set G w hT_sub_B).trans hwB.le)
    have hTc_ne : Tᶜ.Nonempty :=
      hSne.mono (compl_subset_compl.mpr (subset_insert w T))
    have hT_cut_ge : k ≤ cutDegree G T :=
      (isEdgeConnected_iff_forall_cutDegree.mp hconn) T hTne hTc_ne
    have hT_cut_eq := cutDegree_eq_vertexCutCap_add_setDegree G hwT
    omega
  have hBT_ne : (insert v (A ∪ T))ᶜ.Nonempty := by
    by_contra hBT_emp
    rw [Finset.not_nonempty_iff_eq_empty] at hBT_emp
    have hS_sub : (insert w T)ᶜ ⊆ insert v (A \ insert w (A ∩ T)) := by
      intro z hzS
      have hzw : z ≠ w := fun hEq ↦ (mem_compl.mp hzS) (hEq ▸ mem_insert_self w T)
      have hzT : z ∉ T := fun hzT ↦ (mem_compl.mp hzS) (mem_insert_of_mem hzT)
      by_cases hzv : z = v
      · subst hzv; exact mem_insert_self z _
      · refine mem_insert_of_mem (mem_sdiff.mpr ⟨?_, ?_⟩)
        · by_contra hzA
          have hz_in : z ∈ (insert v (A ∪ T))ᶜ := by
            rw [mem_compl, mem_insert, mem_union, not_or, not_or]
            exact ⟨hzv, hzA, hzT⟩
          rw [hBT_emp] at hz_in
          exact notMem_empty z hz_in
        · rw [mem_insert, not_or]
          exact ⟨hzw, fun hzAT ↦ hzT (mem_inter.mp hzAT).2⟩
    have hv_notMem : v ∉ A \ insert w (A ∩ T) := fun h ↦ hvA (mem_sdiff.mp h).1
    have hw_notMem_AT : w ∉ A ∩ T := fun h ↦ hwT (mem_inter.mp h).2
    have hins_sub : insert w (A ∩ T) ⊆ A :=
      insert_subset_iff.mpr ⟨hwA, inter_subset_left⟩
    have hAT_add_le : #(A ∩ T) + 1 ≤ #A := by
      rw [← Finset.card_insert_of_notMem hw_notMem_AT]
      exact Finset.card_le_card hins_sub
    have hS_card : #(insert w T)ᶜ ≤ #A - #(A ∩ T) := by
      calc #(insert w T)ᶜ ≤ #(insert v (A \ insert w (A ∩ T))) := Finset.card_le_card hS_sub
        _ = #(A \ insert w (A ∩ T)) + 1 := Finset.card_insert_of_notMem hv_notMem
        _ = #A - #(insert w (A ∩ T)) + 1 := by rw [Finset.card_sdiff_of_subset hins_sub]
        _ = #A - (#(A ∩ T) + 1) + 1 := by rw [Finset.card_insert_of_notMem hw_notMem_AT]
        _ = #A - #(A ∩ T) := by omega
    have hAT_pos : 1 ≤ #(A ∩ T) := Finset.card_pos.mpr hAT_ne
    have hA_le_S : #A ≤ #(insert w T)ᶜ := hcard_le w (insert w T)ᶜ hS_min
    have hA_le_sub : #A ≤ #A - #(A ∩ T) := hA_le_S.trans hS_card
    omega
  have hval_AT : IsValidVertexCut w (A ∩ T) :=
    ⟨fun h ↦ hwT (mem_inter.mp h).2, hAT_ne,
      hSne.mono (compl_subset_compl.mpr (insert_subset_insert w inter_subset_right))⟩
  have hval_union : IsValidVertexCut v (A ∪ T) :=
    ⟨by rw [mem_union, not_or]; exact ⟨hvA, hvT⟩, hAne.mono subset_union_left, hBT_ne⟩
  have hge_T : vertexCutCap G w T ≤ vertexCutCap G w (A ∩ T) := hT_opt (A ∩ T) hval_AT
  have hge_A : vertexCutCap G v A ≤ vertexCutCap G v (A ∪ T) := hA_opt (A ∪ T) hval_union
  have hsub_cap := vertexCutCap_inter_add_vertexCutCap_union_le hvA hwB hwT hvT
  have heq_AT : vertexCutCap G w (A ∩ T) = vertexCutCap G w T := by omega
  have hAT_min : IsMinVertexCut G k w (A ∩ T) :=
    ⟨hval_AT, by omega, fun A' hA' ↦ heq_AT ▸ hT_opt A' hA'⟩
  have hA_le_AT : #A ≤ #(A ∩ T) := hcard_le w (A ∩ T) hAT_min
  have hAT_lt_A : #(A ∩ T) < #A :=
    Finset.card_lt_card ⟨inter_subset_left, fun hsub ↦ hwT (mem_inter.mp (hsub hwA)).2⟩
  omega

/-- **Theorem 4.4 (`minDegree` variant, , Section 4, p. 11;
Mader 1986)**: if `G` is $k$-edge-connected ($k \ge 1$) with `k + 1 ≤ G.minDegree`, then there
exists a vertex `v` such that `G.induce ({v}ᶜ : Set V)` is $k$-edge-connected. -/
theorem exists_vertex_isEdgeConnected_induce_compl_of_minDegree [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hconn : G.IsEdgeConnected k) (hmin : k + 1 ≤ G.minDegree) :
    ∃ v : V, (G.induce ({v}ᶜ : Set V)).IsEdgeConnected k :=
  exists_vertex_isEdgeConnected_induce_compl hk hconn
    fun v ↦ hmin.trans (G.minDegree_le_degree v)

/-! ### Section 4: Removable Matchings of Size $m + 1$ (Theorem 1.5(b)) -/

private lemma degree_sub_one_le_degree_induce_compl
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (x : ({v}ᶜ : Set V)) :
    G.degree x.1 - 1 ≤ (G.induce ({v}ᶜ : Set V)).degree x := by
  let emb : ({v}ᶜ : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : (G.neighborFinset x.1).erase v ⊆
      ((G.induce ({v}ᶜ : Set V)).neighborFinset x).map emb := by
    intro w hw
    rcases mem_erase.mp hw with ⟨hwv, hwN⟩
    have hadj : G.Adj x.1 w := (G.mem_neighborFinset x.1 w).mp hwN
    exact mem_map.mpr ⟨⟨w, hwv⟩,
      ((G.induce ({v}ᶜ : Set V)).mem_neighborFinset x ⟨w, hwv⟩).mpr hadj, rfl⟩
  calc G.degree x.1 - 1 ≤ #((G.neighborFinset x.1).erase v) := Finset.pred_card_le_card_erase
    _ ≤ #(((G.induce ({v}ᶜ : Set V)).neighborFinset x).map emb) := Finset.card_le_card hsub
    _ = (G.induce ({v}ᶜ : Set V)).degree x := Finset.card_map emb

private def induceComplSym2Emb (v : V) : Sym2 ({v}ᶜ : Set V) ↪ Sym2 V :=
  ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩

private lemma notMem_of_mem_map_induceComplSym2Emb
    {v : V} {M₀ : Finset (Sym2 ({v}ᶜ : Set V))} {e : Sym2 V}
    (he : e ∈ M₀.map (induceComplSym2Emb v)) : v ∉ e := by
  rcases mem_map.mp he with ⟨e₀, _, rfl⟩
  intro hv
  rcases Sym2.mem_map.mp hv with ⟨z, _, hzv⟩
  exact z.2 hzv

private lemma notMem_matchingVertFinset_map_induceComplSym2Emb
    [Fintype V] [DecidableEq V] {v : V} (M₀ : Finset (Sym2 ({v}ᶜ : Set V))) :
    v ∉ matchingVertFinset (M₀.map (induceComplSym2Emb v)) := by
  rw [mem_matchingVertFinset_iff]
  rintro ⟨e, he, hve⟩
  exact notMem_of_mem_map_induceComplSym2Emb he hve

private lemma isMatchingEdgeSet_map_induceComplSym2Emb
    {G : SimpleGraph V} {v : V} {M₀ : Finset (Sym2 ({v}ᶜ : Set V))}
    (hM₀ : IsMatchingEdgeSet (G.induce ({v}ᶜ : Set V)) M₀) :
    IsMatchingEdgeSet G (M₀.map (induceComplSym2Emb v)) := by
  rcases isMatchingEdgeSet_iff.mp hM₀ with ⟨hedges, hdisj⟩
  rw [isMatchingEdgeSet_iff]
  refine ⟨?_, ?_⟩
  · intro e he
    rcases mem_map.mp (Finset.mem_coe.mp he) with ⟨e₀, he₀, rfl⟩
    have he₀_edge : e₀ ∈ (G.induce ({v}ᶜ : Set V)).edgeSet := hedges (Finset.mem_coe.mpr he₀)
    rcases e₀ with ⟨a, b⟩
    exact he₀_edge
  · intro e₁ he₁ e₂ he₂ x hx₁ hx₂
    rcases mem_map.mp he₁ with ⟨d₁, hd₁, rfl⟩
    rcases mem_map.mp he₂ with ⟨d₂, hd₂, rfl⟩
    rcases Sym2.mem_map.mp hx₁ with ⟨a, ha₁, rfl⟩
    rcases Sym2.mem_map.mp hx₂ with ⟨b, hb₂, hba⟩
    have hab : a = b := Subtype.ext hba.symm
    exact congrArg (induceComplSym2Emb v) (hdisj d₁ hd₁ d₂ hd₂ a ha₁ (hab ▸ hb₂))

private lemma isMatchingEdgeSet_insert_of_notMem_matchingVertFinset
    [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {M₁ : Finset (Sym2 V)} (hM₁ : IsMatchingEdgeSet G M₁)
    {v u : V} (hadj : G.Adj v u)
    (hv : v ∉ matchingVertFinset M₁) (hu : u ∉ matchingVertFinset M₁) :
    IsMatchingEdgeSet G (insert s(v, u) M₁) ∧ s(v, u) ∉ M₁ := by
  have hnotMem : s(v, u) ∉ M₁ := fun hmem ↦
    hv (mem_matchingVertFinset_iff.mpr ⟨s(v, u), hmem, Sym2.mem_mk_left v u⟩)
  rcases isMatchingEdgeSet_iff.mp hM₁ with ⟨hedges, hdisj⟩
  refine ⟨isMatchingEdgeSet_iff.mpr ⟨?_, ?_⟩, hnotMem⟩
  · intro e he
    rcases mem_insert.mp (Finset.mem_coe.mp he) with rfl | he₁
    · exact hadj
    · exact hedges (Finset.mem_coe.mpr he₁)
  · intro e₁ he₁ e₂ he₂ x hx₁ hx₂
    rcases mem_insert.mp he₁ with rfl | he₁'
    · rcases mem_insert.mp he₂ with rfl | he₂'
      · rfl
      · have hxM : x ∈ matchingVertFinset M₁ :=
          mem_matchingVertFinset_iff.mpr ⟨e₂, he₂', hx₂⟩
        rcases Sym2.mem_iff.mp hx₁ with rfl | rfl
        · exact (hv hxM).elim
        · exact (hu hxM).elim
    · rcases mem_insert.mp he₂ with rfl | he₂'
      · have hxM : x ∈ matchingVertFinset M₁ :=
          mem_matchingVertFinset_iff.mpr ⟨e₁, he₁', hx₁⟩
        rcases Sym2.mem_iff.mp hx₂ with rfl | rfl
        · exact (hv hxM).elim
        · exact (hu hxM).elim
      · exact hdisj e₁ he₁' e₂ he₂' x hx₁ hx₂

private lemma degree_sub_one_le_degree_deleteEdges_insert
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v u : V} {M₀ : Finset (Sym2 ({v}ᶜ : Set V))} :
    G.degree v - 1 ≤
      (G.deleteEdges
        ((insert s(v, u) (M₀.map (induceComplSym2Emb v)) : Finset (Sym2 V)) :
          Set (Sym2 V))).degree v := by
  let M : Finset (Sym2 V) := insert s(v, u) (M₀.map (induceComplSym2Emb v))
  let G' := G.deleteEdges (M : Set (Sym2 V))
  have hsub : (G.neighborFinset v).erase u ⊆ G'.neighborFinset v := by
    intro w hw
    rcases mem_erase.mp hw with ⟨hwu, hwN⟩
    have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hwN
    rw [G'.mem_neighborFinset, SimpleGraph.deleteEdges_adj, Finset.mem_coe]
    refine ⟨hadj, fun hmem ↦ ?_⟩
    rcases mem_insert.mp hmem with hEq | hmem₁
    · rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨_, hwu'⟩
      · exact hwu rfl
      · exact hadj.ne hwu'.symm
    · exact notMem_of_mem_map_induceComplSym2Emb hmem₁ (Sym2.mem_mk_left v w)
  calc G.degree v - 1 ≤ #((G.neighborFinset v).erase u) := Finset.pred_card_le_card_erase
    _ ≤ #(G'.neighborFinset v) := Finset.card_le_card hsub
    _ = G'.degree v := rfl

private lemma isEdgeConnected_deleteEdges_insert_of_induce_compl
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {v u : V} {M₀ : Finset (Sym2 ({v}ᶜ : Set V))}
    (hH' : ((G.induce ({v}ᶜ : Set V)).deleteEdges
      (M₀ : Set (Sym2 ({v}ᶜ : Set V)))).IsEdgeConnected k)
    (hv_deg : k ≤ G.degree v - 1) :
    (G.deleteEdges
      ((insert s(v, u) (M₀.map (induceComplSym2Emb v)) : Finset (Sym2 V)) :
        Set (Sym2 V))).IsEdgeConnected k := by
  let H := G.induce ({v}ᶜ : Set V)
  let H' := H.deleteEdges (M₀ : Set (Sym2 ({v}ᶜ : Set V)))
  let M : Finset (Sym2 V) := insert s(v, u) (M₀.map (induceComplSym2Emb v))
  let G' := G.deleteEdges (M : Set (Sym2 V))
  have hnot_v : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → v ∉ S → k ≤ cutDegree G' S := by
    intro S hSne hScne hvS
    by_cases hex : ∃ y ∈ Sᶜ, y ≠ v
    · obtain ⟨y, hySc, hyv⟩ := hex
      let S₀ : Finset ({v}ᶜ : Set V) := Finset.univ.filter fun x : ({v}ᶜ : Set V) ↦ x.1 ∈ S
      obtain ⟨x₀, hx₀S⟩ := hSne
      have hx₀v : x₀ ≠ v := fun hEq ↦ hvS (hEq ▸ hx₀S)
      have hS₀_ne : S₀.Nonempty := ⟨⟨x₀, hx₀v⟩, mem_filter.mpr ⟨mem_univ _, hx₀S⟩⟩
      have hS₀c_ne : S₀ᶜ.Nonempty :=
        ⟨⟨y, hyv⟩, mem_compl.mpr fun h ↦ (mem_compl.mp hySc) (mem_filter.mp h).2⟩
      have hk_le : k ≤ cutDegree H' S₀ :=
        (isEdgeConnected_iff_forall_cutDegree.mp hH') S₀ hS₀_ne hS₀c_ne
      let emb : ({v}ᶜ : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
      have hset_le : ∀ x : ({v}ᶜ : Set V), setDegree H' x S₀ᶜ ≤ setDegree G' x.1 Sᶜ := by
        intro x
        rw [setDegree_def, setDegree_def]
        have hsub : (H'.neighborFinset x ∩ S₀ᶜ).map emb ⊆ G'.neighborFinset x.1 ∩ Sᶜ := by
          intro w hw
          rcases mem_map.mp hw with ⟨z, hz, rfl⟩
          rcases mem_inter.mp hz with ⟨hzN, hzSc⟩
          have hadj_H' : H'.Adj x z := (H'.mem_neighborFinset x z).mp hzN
          rw [SimpleGraph.deleteEdges_adj, Finset.mem_coe] at hadj_H'
          have hz_not_S : z.1 ∉ S := fun hzS ↦
            (mem_compl.mp hzSc) (mem_filter.mpr ⟨mem_univ _, hzS⟩)
          refine mem_inter.mpr ⟨(G'.mem_neighborFinset x.1 z.1).mpr ?_, mem_compl.mpr hz_not_S⟩
          rw [SimpleGraph.deleteEdges_adj, Finset.mem_coe]
          refine ⟨hadj_H'.1, fun hmem ↦ ?_⟩
          rcases mem_insert.mp hmem with hEq | hmem₁
          · have hv_mem : v ∈ s(x.1, z.1) := hEq ▸ Sym2.mem_mk_left v u
            rcases Sym2.mem_iff.mp hv_mem with hvx | hvz
            · exact x.2 hvx.symm
            · exact z.2 hvz.symm
          · rcases mem_map.mp hmem₁ with ⟨e₀, he₀, heEq⟩
            have hEq₀ : e₀ = s(x, z) := (induceComplSym2Emb v).injective heEq
            exact hadj_H'.2 (hEq₀ ▸ he₀)
        calc #(H'.neighborFinset x ∩ S₀ᶜ)
            = #((H'.neighborFinset x ∩ S₀ᶜ).map emb) := (Finset.card_map emb).symm
          _ ≤ #(G'.neighborFinset x.1 ∩ Sᶜ) := Finset.card_le_card hsub
      have hmap_S₀ : S₀.map emb = S := by
        ext w
        simp only [S₀, mem_map, mem_filter, mem_univ, true_and, emb, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨x, hxS, rfl⟩; exact hxS
        · intro hwS
          have hwv : w ≠ v := fun hEq ↦ hvS (hEq ▸ hwS)
          exact ⟨⟨w, hwv⟩, hwS, rfl⟩
      have hcut_le : cutDegree H' S₀ ≤ cutDegree G' S := by
        rw [cutDegree_eq_sum_setDegree_compl, cutDegree_eq_sum_setDegree_compl]
        nth_rw 1 [← hmap_S₀]
        rw [Finset.sum_map]
        exact Finset.sum_le_sum fun x _ ↦ hset_le x
      exact hk_le.trans hcut_le
    · push Not at hex
      obtain ⟨y₀, hy₀⟩ := hScne
      have hSc_eq : Sᶜ = {v} := by
        ext z
        simp only [mem_singleton]
        constructor
        · exact fun hz ↦ hex z hz
        · rintro rfl; exact mem_compl.mpr hvS
      rw [← cutDegree_compl G' S, hSc_eq, cutDegree_singleton]
      exact hv_deg.trans degree_sub_one_le_degree_deleteEdges_insert
  rw [isEdgeConnected_iff_forall_cutDegree]
  intro S hSne hScne
  by_cases hvS : v ∉ S
  · exact hnot_v S hSne hScne hvS
  · push Not at hvS
    have hvSc : v ∉ Sᶜ := by simp [hvS]
    have hSc_compl : Sᶜᶜ.Nonempty := by simpa using hSne
    rw [← cutDegree_compl G' S]
    exact hnot_v Sᶜ hScne hSc_compl hvSc

/-- **Theorem 1.5(b) ((b), Section 1, p. 3 and Section 4, p. 11)**:
if $G$ is a finite $k$-edge-connected simple graph ($k \ge 2$), $1 \le m \le k - 1$, and
$\forall v,\ k + m \le G.\mathrm{degree}\ v$, then $G$ contains a matching $M$ with $\#M = m + 1$
such that `G.deleteEdges (M : Set (Sym2 V))` is $k$-edge-connected. -/
theorem exists_matching_succ_isEdgeConnected_deleteEdges [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k m : ℕ} (hk : 2 ≤ k)
    (hm1 : 1 ≤ m) (hmk : m ≤ k - 1)
    (hconn : G.IsEdgeConnected k) (hdeg : ∀ v : V, k + m ≤ G.degree v) :
    ∃ M : Finset (Sym2 V), IsMatchingEdgeSet G M ∧ #M = m + 1 ∧
      (G.deleteEdges (M : Set (Sym2 V))).IsEdgeConnected k := by
  induction m generalizing V with
  | zero => omega
  | succ m' ih =>
    by_cases hm' : m' = 0
    · subst hm'
      exact exists_matching_two_isEdgeConnected_deleteEdges hk hconn hdeg
    · classical
      have hm'1 : 1 ≤ m' := Nat.pos_of_ne_zero hm'
      have hm'k : m' ≤ k - 1 := by omega
      have hk1 : 1 ≤ k := by omega
      have hdeg1 : ∀ v : V, k + 1 ≤ G.degree v := fun v ↦ by
        have := hdeg v
        omega
      obtain ⟨v, hv_conn⟩ := exists_vertex_isEdgeConnected_induce_compl hk1 hconn hdeg1
      have hv_deg_pos : 0 < G.degree v := by
        have := hdeg v
        omega
      obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hv_deg_pos
      have hw₀v : w₀ ≠ v := ((G.mem_neighborFinset v w₀).mp hw₀).ne.symm
      let _ : Nonempty ({v}ᶜ : Set V) := ⟨⟨w₀, hw₀v⟩⟩
      have hH_deg : ∀ x : ({v}ᶜ : Set V), k + m' ≤ (G.induce ({v}ᶜ : Set V)).degree x := by
        intro x
        have hx1 := hdeg x.1
        have hx2 := degree_sub_one_le_degree_induce_compl G v x
        omega
      obtain ⟨M₀, hM₀_match, hM₀_card, hM₀_conn⟩ := ih hm'1 hm'k hv_conn hH_deg
      let M₁ : Finset (Sym2 V) := M₀.map (induceComplSym2Emb v)
      have hM₁_match : IsMatchingEdgeSet G M₁ :=
        isMatchingEdgeSet_map_induceComplSym2Emb hM₀_match
      have hM₁_card : #M₁ = m' + 1 := by rw [Finset.card_map, hM₀_card]
      have hvert_card : #(matchingVertFinset M₁) = 2 * (m' + 1) := by
        rw [card_matchingVertFinset hM₁_match, hM₁_card]
      have hcard_lt : #(matchingVertFinset M₁) < #(G.neighborFinset v) := by
        have hv_deg := hdeg v
        change #(matchingVertFinset M₁) < G.degree v
        omega
      obtain ⟨u, huN, hu_notMem⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      have hadj_vu : G.Adj v u := (G.mem_neighborFinset v u).mp huN
      have hv_notMem : v ∉ matchingVertFinset M₁ :=
        notMem_matchingVertFinset_map_induceComplSym2Emb M₀
      obtain ⟨hM_match, hvu_notMem⟩ :=
        isMatchingEdgeSet_insert_of_notMem_matchingVertFinset hM₁_match hadj_vu hv_notMem hu_notMem
      refine ⟨insert s(v, u) M₁, hM_match, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hvu_notMem, hM₁_card]
      · refine isEdgeConnected_deleteEdges_insert_of_induce_compl hM₀_conn ?_
        have := hdeg v
        omega

/-- **Theorem 1.5(b) (`minDegree` variant, (b), Section 1, p. 3 and
Section 4, p. 11)**: if `G` is $k$-edge-connected ($k \ge 2$), $1 \le m \le k - 1$, and
`k + m ≤ G.minDegree`, then `G` contains a matching `M` with `#M = m + 1` such that
`G.deleteEdges (M : Set (Sym2 V))` is $k$-edge-connected. -/
theorem exists_matching_succ_isEdgeConnected_deleteEdges_of_minDegree [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k m : ℕ} (hk : 2 ≤ k)
    (hm1 : 1 ≤ m) (hmk : m ≤ k - 1)
    (hconn : G.IsEdgeConnected k) (hmin : k + m ≤ G.minDegree) :
    ∃ M : Finset (Sym2 V), IsMatchingEdgeSet G M ∧ #M = m + 1 ∧
      (G.deleteEdges (M : Set (Sym2 V))).IsEdgeConnected k :=
  exists_matching_succ_isEdgeConnected_deleteEdges hk hm1 hmk hconn
    fun v ↦ hmin.trans (G.minDegree_le_degree v)

end Papers.arxiv_2608_03643
