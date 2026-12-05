module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paramhans Kushwaha, "On the Hilbert Series
   and Multiplicity of Generalized Binomial Edge Ideals", arXiv:2609.12730,
   https://arxiv.org/abs/2609.12730. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sum
public import Papers.arxiv_2609_12730.Defs

import Mathlib.Tactic.FinCases

/-!
# Cut Sets, Joins, and Free-Clique Component Bounds

This module develops, under standard Lean axioms, the graph-theoretic cut-set characterizations
and free-clique degree bounds underlying the Hilbert series, dimension, and multiplicity formulas
for generalized binomial edge ideals $J_{m, G}$:

* Exclusion of simplicial / free vertices from cut vertices and cut sets $\mathscr{C}(G)$ (including
  the closed-neighborhood clique completion $G_v$), cut sets of complete and edgeless graphs, and
  the component lower bound $c_G(T) \ge 2$ for cut sets of disconnected graphs.
* Explicit descriptions of $\mathscr{C}(H * H')$ for disconnected graphs $H, H'$, of
  $\mathscr{C}(H * K_q)$ for disconnected $H$, and of $\mathscr{C}(H(*)^r K_q)$ for partial joins
  with $1 \le r < q$.
* The free-clique component inequality
  $c_{G_v}(W) + \mathrm{fcdeg}_G(v) \le c_G(W \cup \{v\}) + 1$ for $v \in \mathrm{iv}(G)$ and
  $W \in \mathscr{C}(G_v)$.
* Free-clique degree bounds along vertex deletions of doubly whiskered graphs $W^2(G)$, vanishing of
  $\mathrm{fcdeg}_G(v)$ at the apex of multifan graphs $M_{n_1, \ldots, n_r}$ with $r \ge 2$ and
  $n_i \ge 3$, and concrete evaluations on the ten-vertex benchmark graph `figVertexDeleteGraph`.

## Main declarations

* `Papers.«arxiv-2609.12730».not_isCutVertexIn_of_isClique_neighborSet`,
  `Papers.«arxiv-2609.12730».notMem_of_mem_cutSets_of_isClique_closedNeighbor`,
  `Papers.«arxiv-2609.12730».notMem_of_mem_cutSets_of_isFreeVertex`,
  `Papers.«arxiv-2609.12730».notMem_cutSets_cliqueCompletion_self`,
  `Papers.«arxiv-2609.12730».cutSets_top`, `Papers.«arxiv-2609.12730».cutSets_bot`,
  `Papers.«arxiv-2609.12730».two_le_compCount_of_mem_cutSets_of_not_connected`
* `Papers.«arxiv-2609.12730».cutSets_join_of_not_connected`,
  `Papers.«arxiv-2609.12730».cutSets_join_top_of_not_connected`,
  `Papers.«arxiv-2609.12730».cutSets_partialJoin_top`,
  `Papers.«arxiv-2609.12730».cutSets_partialJoinComplete`
* `Papers.«arxiv-2609.12730».compCount_cliqueCompletion_add_fcdeg_le`,
  `Papers.«arxiv-2609.12730».compCount_cliqueCompletion_add_fcdeg_sub_one_le`
* `Papers.«arxiv-2609.12730».inducedDoublyWhiskered`,
  `Papers.«arxiv-2609.12730».mem_iv_inducedDoublyWhiskered`,
  `Papers.«arxiv-2609.12730».two_le_fcdeg_inducedDoublyWhiskered`,
  `Papers.«arxiv-2609.12730».inl_mem_iv_doublyWhiskered`,
  `Papers.«arxiv-2609.12730».two_le_fcdeg_doublyWhiskered_inl`,
  `Papers.«arxiv-2609.12730».fcdeg_multifan_inl_eq_zero`
* `Papers.«arxiv-2609.12730».maximalCliques_figVertexDeleteGraph`,
  `Papers.«arxiv-2609.12730».zero_mem_iv_figVertexDeleteGraph`,
  `Papers.«arxiv-2609.12730».fcdeg_figVertexDeleteGraph_zero`,
  `Papers.«arxiv-2609.12730».fcdeg_figVertexDeleteGraph_four`,
  `Papers.«arxiv-2609.12730».four_mem_iv_deleteVertex_figVertexDeleteGraph_zero`,
  `Papers.«arxiv-2609.12730».fcdeg_deleteVertex_figVertexDeleteGraph_zero_four`,
  `Papers.«arxiv-2609.12730».deleteVerticesFigIso`

## Source correspondence

* Section 2.2 (`arx-corrected.tex` lines 183–188): Proposition 2.3 (`cutSets_join_of_not_connected`)
  and Lemma 2.4 (`cutSets_join_top_of_not_connected`).
* Section 3 (`arx-corrected.tex` lines 283–337): partial-join cut-set formula
  (`cutSets_partialJoin_top`, `cutSets_partialJoinComplete`).
* Section 4 (`arx-corrected.tex` lines 441–560): free-clique component inequality
  (`compCount_cliqueCompletion_add_fcdeg_le`), doubly whiskered reduction infrastructure
  (`inducedDoublyWhiskered`, `two_le_fcdeg_inducedDoublyWhiskered`), and Example 4.4 / Figure 3
  evaluations (`maximalCliques_figVertexDeleteGraph`, `fcdeg_figVertexDeleteGraph_zero`,
  `fcdeg_deleteVertex_figVertexDeleteGraph_zero_four`, `deleteVerticesFigIso`).
* Section 5 (`arx-corrected.tex` lines 615–617): Remark 5.3 (`fcdeg_multifan_inl_eq_zero`).
-/

public section

namespace Papers.arxiv_2609_12730

/-! ### Simplicial and free vertex exclusion and basic cut-set properties -/

section SimplicialAndBasicCutSets

variable {V W : Type*}

/-- Every graph on a nonempty finite vertex type has at least one connected component. -/
theorem one_le_numComponents [Fintype W] [Nonempty W] (H : SimpleGraph W) :
    1 ≤ numComponents H := by
  let := Fintype.ofFinite H.ConnectedComponent
  have : Nonempty H.ConnectedComponent := ⟨H.connectedComponentMk (Classical.arbitrary W)⟩
  rw [numComponents_eq_fintype_card]
  exact Fintype.card_pos

/-- Deleting a proper subset `T ≠ Set.univ` leaves at least one connected component. -/
theorem one_le_compCount_of_ne_univ [Fintype V] (G : SimpleGraph V) {T : Set V}
    (hT : T ≠ Set.univ) : 1 ≤ compCount G T := by
  classical
  have ⟨v, hv⟩ : ∃ v, v ∉ T := by
    by_contra! h
    exact hT (Set.eq_univ_of_forall h)
  have : Nonempty {u : V // u ∉ T} := ⟨⟨v, hv⟩⟩
  rw [compCount_eq_numComponents]
  exact one_le_numComponents (deleteVertices G T)

/-- The closed neighborhood `insert v (G.neighborSet v)` is a clique in `G` iff the open
neighborhood `G.neighborSet v` is a clique in `G`. -/
theorem isClique_closedNeighbor_iff_isClique_neighborSet {G : SimpleGraph V} {v : V} :
    G.IsClique (insert v (G.neighborSet v)) ↔ G.IsClique (G.neighborSet v) := by
  refine ⟨fun h ↦ h.subset (Set.subset_insert v _), fun h x hx y hy hne ↦ ?_⟩
  rcases Set.mem_insert_iff.mp hx with rfl | hxv
  · rcases Set.mem_insert_iff.mp hy with rfl | hyv
    · exact (hne rfl).elim
    · exact hyv
  · rcases Set.mem_insert_iff.mp hy with rfl | hyv
    · exact hxv.symm
    · exact h hxv hyv hne

private theorem reachable_deleteVertex_of_walk_of_isClique_neighborSet {G : SimpleGraph V} {v : V}
    (hcl : G.IsClique (G.neighborSet v)) :
    ∀ (n : ℕ) {x y : V} (hx : x ≠ v) (hy : y ≠ v) (p : G.Walk x y),
      p.length ≤ n → (deleteVertex G v).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  intro n
  induction n with
  | zero =>
    intro x y hx hy p hlen
    cases p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro x y hx hy p hlen
    cases p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons _ z _ hxz q =>
      by_cases hz : z = v
      · subst z
        cases q with
        | nil => exact (hy rfl).elim
        | @cons _ t _ hvt q' =>
          have ht : t ≠ v := hvt.ne.symm
          have hxt : (deleteVertex G v).Reachable ⟨x, hx⟩ ⟨t, ht⟩ := by
            rcases eq_or_ne x t with rfl | hne
            · exact SimpleGraph.Reachable.refl _
            · exact SimpleGraph.Adj.reachable (deleteVertex_adj.mpr (hcl hxz.symm hvt hne))
          exact hxt.trans (ih ht hy q' (by simp at hlen; omega))
      · exact (SimpleGraph.Adj.reachable (deleteVertex_adj.mpr hxz)).trans
          (ih hz hy q (by simp at hlen; omega))

/-- A vertex `v` whose open neighborhood `G.neighborSet v` is a clique in `G` is never a cut
vertex of `G`. -/
theorem not_isCutVertexIn_of_isClique_neighborSet [Fintype V] {G : SimpleGraph V} {v : V}
    (hcl : G.IsClique (G.neighborSet v)) : ¬ IsCutVertexIn G v := by
  classical
  rw [isCutVertexIn_iff, not_lt, numComponents_eq_nat_card, numComponents_eq_nat_card]
  let ιHom : deleteVertex G v →g G := ⟨Subtype.val, fun h ↦ deleteVertex_adj.mp h⟩
  let φ : (deleteVertex G v).ConnectedComponent → G.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map ιHom
  have hφ_inj : Function.Injective φ := by
    intro c₁ c₂ hEq
    induction c₁ using SimpleGraph.ConnectedComponent.ind with | h u =>
    induction c₂ using SimpleGraph.ConnectedComponent.ind with | h w =>
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp hEq
    exact SimpleGraph.ConnectedComponent.eq.mpr
      (reachable_deleteVertex_of_walk_of_isClique_neighborSet hcl p.length u.2 w.2 p le_rfl)
  let := Fintype.ofFinite G.ConnectedComponent
  exact Nat.card_le_card_of_injective φ hφ_inj

/-- A vertex `v` whose closed neighborhood `insert v (G.neighborSet v)` is a clique in `G` is
never a cut vertex of `G`. -/
theorem not_isCutVertexIn_of_isClique_closedNeighbor [Fintype V] {G : SimpleGraph V} {v : V}
    (hcl : G.IsClique (insert v (G.neighborSet v))) : ¬ IsCutVertexIn G v :=
  not_isCutVertexIn_of_isClique_neighborSet
    (isClique_closedNeighbor_iff_isClique_neighborSet.mp hcl)

/-- Every free vertex of `G` is not a cut vertex of `G`. -/
theorem not_isCutVertexIn_of_isFreeVertex [Fintype V] {G : SimpleGraph V} {v : V}
    (hfree : IsFreeVertex G v) : ¬ IsCutVertexIn G v :=
  not_isCutVertexIn_of_isClique_closedNeighbor
    (isFreeVertex_iff_isClique_closedNeighbor.mp hfree)

/-- If `G.neighborSet v` is a clique in `G` and `v ∈ T`, then `T` is not a cut set of `G`. -/
theorem not_isCutSet_of_mem_of_isClique_neighborSet [Fintype V] {G : SimpleGraph V} {v : V}
    (hcl : G.IsClique (G.neighborSet v)) {T : Set V} (hv : v ∈ T) : ¬ IsCutSet G T := by
  intro hT
  have hcut := isCutSet_iff_forall_isCutVertexIn.mp hT v hv
  let _ := Classical.decPred (· ∈ T \ {v})
  refine not_isCutVertexIn_of_isClique_neighborSet ?_ hcut
  intro a ha b hb hne
  exact deleteVertices_adj.mpr
    (hcl (deleteVertices_adj.mp ha) (deleteVertices_adj.mp hb) (Subtype.coe_ne_coe.mpr hne))

/-- If `G.neighborSet v` is a clique in `G`, then `v` belongs to no cut set `T ∈ cutSets G`. -/
theorem notMem_of_mem_cutSets_of_isClique_neighborSet [Fintype V] {G : SimpleGraph V} {v : V}
    (hcl : G.IsClique (G.neighborSet v)) {T : Finset V} (hT : T ∈ cutSets G) : v ∉ T :=
  fun hv ↦ not_isCutSet_of_mem_of_isClique_neighborSet hcl hv (mem_cutSets_iff.mp hT)

/-- If `insert v (G.neighborSet v)` is a clique in `G`, then `v` belongs to no `T ∈ cutSets G`. -/
theorem notMem_of_mem_cutSets_of_isClique_closedNeighbor [Fintype V] {G : SimpleGraph V} {v : V}
    (hcl : G.IsClique (insert v (G.neighborSet v))) {T : Finset V} (hT : T ∈ cutSets G) : v ∉ T :=
  notMem_of_mem_cutSets_of_isClique_neighborSet
    (isClique_closedNeighbor_iff_isClique_neighborSet.mp hcl) hT

/-- Every free vertex of `G` is excluded from every cut set `T ∈ cutSets G`. -/
theorem notMem_of_mem_cutSets_of_isFreeVertex [Fintype V] {G : SimpleGraph V} {v : V}
    (hfree : IsFreeVertex G v) {T : Finset V} (hT : T ∈ cutSets G) : v ∉ T :=
  notMem_of_mem_cutSets_of_isClique_closedNeighbor
    (isFreeVertex_iff_isClique_closedNeighbor.mp hfree) hT

/-- For every `W ∈ cutSets (cliqueCompletion G v)`, the completed vertex `v` satisfies `v ∉ W`. -/
theorem notMem_cutSets_cliqueCompletion_self [Fintype V] {G : SimpleGraph V} {v : V} {W : Finset V}
    (hW : W ∈ cutSets (cliqueCompletion G v)) : v ∉ W :=
  notMem_of_mem_cutSets_of_isClique_closedNeighbor (isClique_closedNeighbor_cliqueCompletion G v) hW

/-- The only cut set of a complete graph `⊤ : SimpleGraph V` is the empty set. -/
@[simp]
theorem cutSets_top [Fintype V] : cutSets (⊤ : SimpleGraph V) = {∅} := by
  ext T; rw [Finset.mem_singleton]
  refine ⟨fun hT ↦ Finset.eq_empty_iff_forall_notMem.mpr fun v ↦ ?_,
    fun hEq ↦ hEq ▸ empty_mem_cutSets _⟩
  exact notMem_of_mem_cutSets_of_isClique_closedNeighbor (fun _ _ _ _ hne ↦ hne) hT

/-- The only cut set of an edgeless graph `⊥ : SimpleGraph V` is the empty set. -/
@[simp]
theorem cutSets_bot [Fintype V] : cutSets (⊥ : SimpleGraph V) = {∅} := by
  ext T; rw [Finset.mem_singleton]
  refine ⟨fun hT ↦ Finset.eq_empty_iff_forall_notMem.mpr fun v ↦ ?_,
    fun hEq ↦ hEq ▸ empty_mem_cutSets _⟩
  exact notMem_of_mem_cutSets_of_isClique_neighborSet (by simp) hT

/-- For a disconnected graph `G` on a nonempty finite vertex type, every cut set `T ∈ cutSets G`
leaves at least two connected components (`2 ≤ compCount G T`). -/
theorem two_le_compCount_of_mem_cutSets_of_not_connected [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hG : ¬ G.Connected) {T : Finset V} (hT : T ∈ cutSets G) :
    2 ≤ compCount G (T : Set V) := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · rw [Finset.coe_empty, compCount_empty]
    have h1 : 1 ≤ numComponents G := one_le_numComponents G
    have hne1 : numComponents G ≠ 1 := mt (numComponents_eq_one_iff_connected G).mp hG
    omega
  · have hlt := isCutSet_iff.mp (mem_cutSets_iff.mp hT) v hv
    have hne_univ : (T : Set V) \ {v} ≠ Set.univ := fun hEq ↦ by
      have : v ∈ (T : Set V) \ {v} := hEq ▸ trivial; simp at this
    have h1 : 1 ≤ compCount G ((T : Set V) \ {v}) := one_le_compCount_of_ne_univ G hne_univ
    omega

end SimplicialAndBasicCutSets

/-! ### Cut sets of complete joins and partial joins -/

section JoinAndPartialJoinCutSets

variable {V W : Type*}

private theorem exists_notMem_of_ne_univ_finset {α : Type*} [Fintype α] {s : Finset α}
    (hs : s ≠ Finset.univ) : ∃ x : α, x ∉ s := by
  by_contra! h; exact hs (Finset.eq_univ_iff_forall.mpr h)

/-- If `T : Set (V ⊕ W)` omits at least one left vertex and at least one right vertex, then
`deleteVertices (H.join H') T` is connected. -/
theorem connected_deleteVertices_join {H : SimpleGraph V} {H' : SimpleGraph W} {T : Set (V ⊕ W)}
    (hl : (Set.range Sum.inl \ T).Nonempty) (hr : (Set.range Sum.inr \ T).Nonempty) :
    (deleteVertices (H.join H') T).Connected := by
  rcases hl with ⟨_, ⟨u₀, rfl⟩, hu₀⟩
  rcases hr with ⟨_, ⟨w₀, rfl⟩, hw₀⟩
  let u₀' : {z : V ⊕ W // z ∉ T} := ⟨Sum.inl u₀, hu₀⟩
  let w₀' : {z : V ⊕ W // z ∉ T} := ⟨Sum.inr w₀, hw₀⟩
  have : Nonempty {z : V ⊕ W // z ∉ T} := ⟨u₀'⟩
  refine ⟨fun x y ↦ ?_⟩
  rcases x with ⟨u₁ | w₁, hx⟩ <;> rcases y with ⟨u₂ | w₂, hy⟩
  · have h1 : (deleteVertices (H.join H') T).Adj ⟨Sum.inl u₁, hx⟩ w₀' :=
      deleteVertices_adj.mpr (SimpleGraph.join_adj_inl_inr u₁ w₀)
    have h2 : (deleteVertices (H.join H') T).Adj w₀' ⟨Sum.inl u₂, hy⟩ :=
      deleteVertices_adj.mpr (SimpleGraph.join_adj_inr_inl w₀ u₂)
    exact h1.reachable.trans h2.reachable
  · exact SimpleGraph.Adj.reachable (deleteVertices_adj.mpr (SimpleGraph.join_adj_inl_inr u₁ w₂))
  · exact SimpleGraph.Adj.reachable (deleteVertices_adj.mpr (SimpleGraph.join_adj_inr_inl w₁ u₂))
  · have h1 : (deleteVertices (H.join H') T).Adj ⟨Sum.inr w₁, hx⟩ u₀' :=
      deleteVertices_adj.mpr (SimpleGraph.join_adj_inr_inl w₁ u₀)
    have h2 : (deleteVertices (H.join H') T).Adj u₀' ⟨Sum.inr w₂, hy⟩ :=
      deleteVertices_adj.mpr (SimpleGraph.join_adj_inl_inr u₀ w₂)
    exact h1.reachable.trans h2.reachable

/-- If `T : Set (V ⊕ W)` omits at least one left vertex and at least one right vertex, then
`compCount (H.join H') T = 1`. -/
theorem compCount_join_eq_one [Fintype V] [Fintype W] {H : SimpleGraph V} {H' : SimpleGraph W}
    {T : Set (V ⊕ W)} (hl : (Set.range Sum.inl \ T).Nonempty)
    (hr : (Set.range Sum.inr \ T).Nonempty) :
    compCount (H.join H') T = 1 := by
  classical
  rw [compCount_eq_numComponents, numComponents_eq_one_iff_connected]
  exact connected_deleteVertices_join hl hr

/-- Canonical isomorphism `deleteVertices (H.join H') T ≃g deleteVertices H (Sum.inl ⁻¹' T)` when
every right vertex `.inr w` belongs to `T`. -/
def deleteVerticesJoinRightUnivIso (H : SimpleGraph V) (H' : SimpleGraph W) {T : Set (V ⊕ W)}
    (hr : ∀ w : W, Sum.inr w ∈ T) :
    deleteVertices (H.join H') T ≃g deleteVertices H (Sum.inl ⁻¹' T) where
  toEquiv :=
    { toFun := fun x ↦ match h : x.1 with
        | .inl u => ⟨u, fun hu ↦ x.2 (h ▸ hu)⟩
        | .inr w => (x.2 (h ▸ hr w)).elim
      invFun := fun u ↦ ⟨Sum.inl u.1, u.2⟩
      left_inv := fun ⟨x, hx⟩ ↦ by cases x with
        | inl u => rfl
        | inr w => exact (hx (hr w)).elim
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  map_rel_iff' {x y} := by
    rcases x with ⟨u₁ | w₁, hx⟩
    · rcases y with ⟨u₂ | w₂, hy⟩
      · simp
      · exact (hy (hr w₂)).elim
    · exact (hx (hr w₁)).elim

private theorem compCount_join_of_forall_inr_mem [Fintype V] [Fintype W] (H : SimpleGraph V)
    (H' : SimpleGraph W) {T : Set (V ⊕ W)} (hr : ∀ w : W, Sum.inr w ∈ T) :
    compCount (H.join H') T = compCount H (Sum.inl ⁻¹' T) := by
  classical
  rw [compCount_eq_numComponents, compCount_eq_numComponents]
  exact numComponents_iso (deleteVerticesJoinRightUnivIso H H' hr)

private theorem notMem_cutSets_join_of_toLeft_ne_univ_of_toRight_ne_univ [Fintype V] [Fintype W]
    {H : SimpleGraph V} {H' : SimpleGraph W} {S : Finset (V ⊕ W)} (hS : S ≠ ∅)
    (hL : S.toLeft ≠ Finset.univ) (hR : S.toRight ≠ Finset.univ) :
    S ∉ cutSets (H.join H') := by
  obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hS
  obtain ⟨u₀, hu₀⟩ := exists_notMem_of_ne_univ_finset hL
  obtain ⟨w₀, hw₀⟩ := exists_notMem_of_ne_univ_finset hR
  have hu₀S : Sum.inl u₀ ∉ (S : Set (V ⊕ W)) := by simpa using hu₀
  have hw₀S : Sum.inr w₀ ∉ (S : Set (V ⊕ W)) := by simpa using hw₀
  have hcS : compCount (H.join H') (S : Set (V ⊕ W)) = 1 :=
    compCount_join_eq_one ⟨Sum.inl u₀, ⟨u₀, rfl⟩, hu₀S⟩ ⟨Sum.inr w₀, ⟨w₀, rfl⟩, hw₀S⟩
  have hcDiff : compCount (H.join H') ((S : Set (V ⊕ W)) \ {z}) = 1 :=
    compCount_join_eq_one ⟨Sum.inl u₀, ⟨u₀, rfl⟩, fun h ↦ hu₀S h.1⟩
      ⟨Sum.inr w₀, ⟨w₀, rfl⟩, fun h ↦ hw₀S h.1⟩
  intro hcut
  have hlt := isCutSet_iff.mp (mem_cutSets_iff.mp hcut) z hz
  omega

private theorem mem_cutSets_of_disjSum_univ_mem_cutSets_join [Fintype V] [Fintype W]
    {H : SimpleGraph V} {H' : SimpleGraph W} {T₁ : Finset V}
    (h : T₁.disjSum Finset.univ ∈ cutSets (H.join H')) : T₁ ∈ cutSets H := by
  rw [mem_cutSets_iff, isCutSet_iff] at h ⊢
  intro u hu
  have hlt := h (Sum.inl u) (Finset.mem_coe.mpr (Finset.inl_mem_disjSum.mpr hu))
  have hc1 : compCount (H.join H')
      ((T₁.disjSum (Finset.univ : Finset W) : Finset (V ⊕ W)) : Set (V ⊕ W)) =
      compCount H (T₁ : Set V) := by
    rw [compCount_join_of_forall_inr_mem H H' (fun w ↦ by simp)]; congr 1; ext x; simp
  have hc2 : compCount (H.join H')
      (((T₁.disjSum (Finset.univ : Finset W) : Finset (V ⊕ W)) : Set (V ⊕ W)) \ {Sum.inl u}) =
      compCount H ((T₁ : Set V) \ {u}) := by
    rw [compCount_join_of_forall_inr_mem H H' (fun w ↦ by simp)]; congr 1; ext x; simp
  omega

private theorem disjSum_univ_mem_cutSets_join_iff [Fintype V] [Nonempty V] [Fintype W]
    {H : SimpleGraph V} {H' : SimpleGraph W} (hH : ¬ H.Connected) (T₁ : Finset V) :
    T₁.disjSum Finset.univ ∈ cutSets (H.join H') ↔ T₁ ∈ cutSets H := by
  refine ⟨mem_cutSets_of_disjSum_univ_mem_cutSets_join, fun hT₁ ↦ ?_⟩
  rw [mem_cutSets_iff, isCutSet_iff]
  have hcS : compCount (H.join H')
      ((T₁.disjSum (Finset.univ : Finset W) : Finset (V ⊕ W)) : Set (V ⊕ W)) =
      compCount H (T₁ : Set V) := by
    rw [compCount_join_of_forall_inr_mem H H' (fun w ↦ by simp)]; congr 1; ext x; simp
  rintro (u | w) hz
  · have hu : u ∈ T₁ := Finset.inl_mem_disjSum.mp hz
    have hcDiff : compCount (H.join H')
        (((T₁.disjSum (Finset.univ : Finset W) : Finset (V ⊕ W)) : Set (V ⊕ W)) \ {Sum.inl u}) =
        compCount H ((T₁ : Set V) \ {u}) := by
      rw [compCount_join_of_forall_inr_mem H H' (fun x ↦ by simp)]; congr 1; ext x; simp
    rw [hcS, hcDiff]
    exact isCutSet_iff.mp (mem_cutSets_iff.mp hT₁) u hu
  · have hT₁_ne : T₁ ≠ Finset.univ := fun hEq ↦ univ_notMem_cutSets H (hEq ▸ hT₁)
    obtain ⟨u₀, hu₀⟩ := exists_notMem_of_ne_univ_finset hT₁_ne
    have hcDiff : compCount (H.join H')
        (((T₁.disjSum (Finset.univ : Finset W) : Finset (V ⊕ W)) : Set (V ⊕ W)) \ {Sum.inr w}) =
        1 :=
      compCount_join_eq_one ⟨Sum.inl u₀, ⟨u₀, rfl⟩, by simp [hu₀]⟩
        ⟨Sum.inr w, ⟨w, rfl⟩, by simp⟩
    have h2 : 2 ≤ compCount H (T₁ : Set V) :=
      two_le_compCount_of_mem_cutSets_of_not_connected hH hT₁
    omega

private theorem map_joinComm_disjSum_univ [Fintype V] (H : SimpleGraph V) (H' : SimpleGraph W)
    (T₂ : Finset W) :
    (T₂.disjSum (Finset.univ : Finset V)).map
        (SimpleGraph.Iso.joinComm : H'.join H ≃g H.join H').toEquiv.toEmbedding =
      (Finset.univ : Finset V).disjSum T₂ := by
  ext x; rw [Finset.mem_map]
  refine ⟨fun ⟨y, hy, hEq⟩ ↦ ?_, fun hx ↦ ?_⟩
  · rcases y with w | u <;> subst hEq
    · exact Finset.inr_mem_disjSum.mpr (Finset.inl_mem_disjSum.mp hy)
    · exact Finset.inl_mem_disjSum.mpr (Finset.mem_univ u)
  · rcases x with u | w
    · exact ⟨.inr u, Finset.inr_mem_disjSum.mpr (Finset.mem_univ u),
        SimpleGraph.Iso.joinComm_apply_inr u⟩
    · exact ⟨.inl w, Finset.inl_mem_disjSum.mpr (Finset.inr_mem_disjSum.mp hx),
        SimpleGraph.Iso.joinComm_apply_inl w⟩

private theorem univ_disjSum_mem_cutSets_join_iff [Fintype V] [Fintype W] [Nonempty W]
    {H : SimpleGraph V} {H' : SimpleGraph W} (hH' : ¬ H'.Connected) (T₂ : Finset W) :
    (Finset.univ : Finset V).disjSum T₂ ∈ cutSets (H.join H') ↔ T₂ ∈ cutSets H' := by
  rw [← map_joinComm_disjSum_univ H H' T₂,
    mem_cutSets_map_iso (SimpleGraph.Iso.joinComm : H'.join H ≃g H.join H')]
  exact disjSum_univ_mem_cutSets_join_iff hH' T₂

private theorem univ_disjSum_notMem_cutSets_join_top [Fintype V] [Nonempty V] [Fintype W]
    [Nonempty W] (H : SimpleGraph V) (T₂ : Finset W) :
    (Finset.univ : Finset V).disjSum T₂ ∉ cutSets (H.join (⊤ : SimpleGraph W)) := by
  intro hcut
  rw [← map_joinComm_disjSum_univ H (⊤ : SimpleGraph W) T₂,
    mem_cutSets_map_iso (SimpleGraph.Iso.joinComm : (⊤ : SimpleGraph W).join H ≃g _)] at hcut
  have hmem : T₂ ∈ cutSets (⊤ : SimpleGraph W) := mem_cutSets_of_disjSum_univ_mem_cutSets_join hcut
  rw [cutSets_top, Finset.mem_singleton] at hmem
  subst T₂
  obtain ⟨u₀⟩ := ‹Nonempty V›
  obtain ⟨w₀⟩ := ‹Nonempty W›
  have hcS : compCount ((⊤ : SimpleGraph W).join H)
      (((∅ : Finset W).disjSum (Finset.univ : Finset V) : Finset (W ⊕ V)) : Set (W ⊕ V)) = 1 := by
    rw [compCount_join_of_forall_inr_mem (⊤ : SimpleGraph W) H (fun u ↦ by simp)]
    have hpre : Sum.inl ⁻¹'
        (((∅ : Finset W).disjSum (Finset.univ : Finset V) : Finset (W ⊕ V)) : Set (W ⊕ V)) = ∅ := by
      ext w; simp
    rw [hpre, compCount_empty, numComponents_top]
  have hcDiff : compCount ((⊤ : SimpleGraph W).join H)
      ((((∅ : Finset W).disjSum (Finset.univ : Finset V) : Finset (W ⊕ V)) : Set (W ⊕ V)) \
        {Sum.inr u₀}) = 1 :=
    compCount_join_eq_one ⟨Sum.inl w₀, ⟨w₀, rfl⟩, by simp⟩ ⟨Sum.inr u₀, ⟨u₀, rfl⟩, by simp⟩
  have hlt := isCutSet_iff.mp (mem_cutSets_iff.mp hcut) (Sum.inr u₀) (by simp)
  omega

/-- Membership characterization of the cut sets of `H.join H'` when both `H` and `H'` are
disconnected on nonempty finite vertex types. -/
theorem mem_cutSets_join_of_not_connected_iff [Fintype V] [Nonempty V] [Fintype W] [Nonempty W]
    {H : SimpleGraph V} {H' : SimpleGraph W} (hH : ¬ H.Connected) (hH' : ¬ H'.Connected)
    {S : Finset (V ⊕ W)} :
    S ∈ cutSets (H.join H') ↔
      S = ∅ ∨ (∃ T₁ ∈ cutSets H, S = T₁.disjSum Finset.univ) ∨
        (∃ T₂ ∈ cutSets H', S = Finset.univ.disjSum T₂) := by
  refine ⟨fun hS ↦ ?_, ?_⟩
  · rcases eq_or_ne S ∅ with rfl | hSne
    · exact Or.inl rfl
    · by_cases hR : S.toRight = Finset.univ
      · refine Or.inr (Or.inl ⟨S.toLeft, (disjSum_univ_mem_cutSets_join_iff hH S.toLeft).mp
          (by rwa [← hR, Finset.toLeft_disjSum_toRight]), ?_⟩)
        rw [← hR, Finset.toLeft_disjSum_toRight]
      · by_cases hL : S.toLeft = Finset.univ
        · refine Or.inr (Or.inr ⟨S.toRight, (univ_disjSum_mem_cutSets_join_iff hH' S.toRight).mp
            (by rwa [← hL, Finset.toLeft_disjSum_toRight]), ?_⟩)
          rw [← hL, Finset.toLeft_disjSum_toRight]
        · exact (notMem_cutSets_join_of_toLeft_ne_univ_of_toRight_ne_univ hSne hL hR hS).elim
  · rintro (rfl | ⟨T₁, hT₁, rfl⟩ | ⟨T₂, hT₂, rfl⟩)
    · exact empty_mem_cutSets _
    · exact (disjSum_univ_mem_cutSets_join_iff hH T₁).mpr hT₁
    · exact (univ_disjSum_mem_cutSets_join_iff hH' T₂).mpr hT₂

/-- Cut sets of the complete join `H.join H'` of two disconnected graphs `H` and `H'` on nonempty
finite vertex types:
$\mathscr{C}(H * H') = \{\emptyset\} \cup \{T_1 \sqcup W : T_1 \in \mathscr{C}(H)\} \cup
\{V \sqcup T_2 : T_2 \in \mathscr{C}(H')\}$. -/
theorem cutSets_join_of_not_connected [Fintype V] [Nonempty V] [DecidableEq V] [Fintype W]
    [Nonempty W] [DecidableEq W] {H : SimpleGraph V} {H' : SimpleGraph W} (hH : ¬ H.Connected)
    (hH' : ¬ H'.Connected) :
    cutSets (H.join H') =
      {∅} ∪ (cutSets H).map ⟨fun T₁ ↦ T₁.disjSum Finset.univ,
        fun _ _ h ↦ (Finset.disjSum_inj.mp h).1⟩ ∪
        (cutSets H').map ⟨fun T₂ ↦ Finset.univ.disjSum T₂,
          fun _ _ h ↦ (Finset.disjSum_inj.mp h).2⟩ := by
  ext S; simp only [mem_cutSets_join_of_not_connected_iff hH hH', Finset.mem_union,
    Finset.mem_singleton, Finset.mem_map]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h | ⟨T₁, hT₁, hEq⟩ | ⟨T₂, hT₂, hEq⟩
    exacts [Or.inl (Or.inl h), Or.inl (Or.inr ⟨T₁, hT₁, hEq.symm⟩), Or.inr ⟨T₂, hT₂, hEq.symm⟩]
  · rcases h with (h | ⟨T₁, hT₁, hEq⟩) | ⟨T₂, hT₂, hEq⟩
    exacts [Or.inl h, Or.inr (Or.inl ⟨T₁, hT₁, hEq.symm⟩), Or.inr (Or.inr ⟨T₂, hT₂, hEq.symm⟩)]

/-- Membership characterization of the cut sets of `H.join (⊤ : SimpleGraph W)` when `H` is
disconnected on a nonempty finite vertex type. -/
theorem mem_cutSets_join_top_of_not_connected_iff [Fintype V] [Nonempty V] [Fintype W] [Nonempty W]
    {H : SimpleGraph V} (hH : ¬ H.Connected) {S : Finset (V ⊕ W)} :
    S ∈ cutSets (H.join (⊤ : SimpleGraph W)) ↔
      S = ∅ ∨ ∃ T₁ ∈ cutSets H, S = T₁.disjSum Finset.univ := by
  refine ⟨fun hS ↦ ?_, ?_⟩
  · rcases eq_or_ne S ∅ with rfl | hSne
    · exact Or.inl rfl
    · by_cases hR : S.toRight = Finset.univ
      · refine Or.inr ⟨S.toLeft, (disjSum_univ_mem_cutSets_join_iff hH S.toLeft).mp
          (by rwa [← hR, Finset.toLeft_disjSum_toRight]), ?_⟩
        rw [← hR, Finset.toLeft_disjSum_toRight]
      · by_cases hL : S.toLeft = Finset.univ
        · refine (univ_disjSum_notMem_cutSets_join_top H S.toRight ?_).elim
          rwa [← hL, Finset.toLeft_disjSum_toRight]
        · exact (notMem_cutSets_join_of_toLeft_ne_univ_of_toRight_ne_univ hSne hL hR hS).elim
  · rintro (rfl | ⟨T₁, hT₁, rfl⟩)
    · exact empty_mem_cutSets _
    · exact (disjSum_univ_mem_cutSets_join_iff hH T₁).mpr hT₁

/-- Cut sets of the join `H.join (⊤ : SimpleGraph W)` of a disconnected graph `H` and a complete
graph on nonempty finite vertex types:
$\mathscr{C}(H * K_q) = \{\emptyset\} \cup \{T_1 \sqcup W : T_1 \in \mathscr{C}(H)\}$. -/
theorem cutSets_join_top_of_not_connected [Fintype V] [Nonempty V] [DecidableEq V] [Fintype W]
    [Nonempty W] [DecidableEq W] {H : SimpleGraph V} (hH : ¬ H.Connected) :
    cutSets (H.join (⊤ : SimpleGraph W)) =
      {∅} ∪ (cutSets H).map ⟨fun T₁ ↦ T₁.disjSum Finset.univ,
        fun _ _ h ↦ (Finset.disjSum_inj.mp h).1⟩ := by
  ext S; simp only [mem_cutSets_join_top_of_not_connected_iff hH, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_map]
  exact ⟨fun h ↦ h.imp_right fun ⟨T₁, hT₁, hEq⟩ ↦ ⟨T₁, hT₁, hEq.symm⟩,
    fun h ↦ h.imp_right fun ⟨T₁, hT₁, hEq⟩ ↦ ⟨T₁, hT₁, hEq.symm⟩⟩

private theorem connected_deleteVertices_partialJoin_top {H : SimpleGraph V} {R : Set W}
    {T : Set (V ⊕ W)} {x : W} (hxR : x ∈ R) (hxT : Sum.inr x ∉ T) :
    (deleteVertices (partialJoin H (⊤ : SimpleGraph W) R) T).Connected := by
  let x₀ : {z : V ⊕ W // z ∉ T} := ⟨Sum.inr x, hxT⟩
  have : Nonempty {z : V ⊕ W // z ∉ T} := ⟨x₀⟩
  have hreach : ∀ a : {z : V ⊕ W // z ∉ T},
      (deleteVertices (partialJoin H (⊤ : SimpleGraph W) R) T).Reachable a x₀ := by
    rintro ⟨u | w, ha⟩
    · exact SimpleGraph.Adj.reachable (deleteVertices_adj.mpr (partialJoin_adj_inl_inr.mpr hxR))
    · rcases eq_or_ne w x with rfl | hne
      · exact SimpleGraph.Reachable.refl x₀
      · exact SimpleGraph.Adj.reachable (deleteVertices_adj.mpr (partialJoin_adj_inr.mpr hne))
  exact ⟨fun a b ↦ (hreach a).trans (hreach b).symm⟩

private theorem compCount_partialJoin_top_eq_one [Fintype V] [Fintype W] {H : SimpleGraph V}
    {R : Set W} {T : Set (V ⊕ W)} {x : W} (hxR : x ∈ R) (hxT : Sum.inr x ∉ T) :
    compCount (partialJoin H (⊤ : SimpleGraph W) R) T = 1 := by
  classical
  rw [compCount_eq_numComponents, numComponents_eq_one_iff_connected]
  exact connected_deleteVertices_partialJoin_top hxR hxT

/-- Canonical isomorphism identifying `deleteVertices (partialJoin H ⊤ R) T` (when
`∀ y, Sum.inr y ∈ T ↔ y ∈ R`) with
`deleteVertices H (Sum.inl ⁻¹' T) ⊕g (⊤ : SimpleGraph {y : W // y ∉ R})`. -/
def deleteVerticesPartialJoinTopIso (H : SimpleGraph V) (R : Set W) {T : Set (V ⊕ W)}
    (hTR : ∀ y : W, Sum.inr y ∈ T ↔ y ∈ R) :
    deleteVertices (partialJoin H (⊤ : SimpleGraph W) R) T ≃g
      deleteVertices H (Sum.inl ⁻¹' T) ⊕g (⊤ : SimpleGraph {y : W // y ∉ R}) where
  toEquiv :=
    { toFun := fun z ↦ match h : z.1 with
        | .inl u => Sum.inl ⟨u, fun hu ↦ z.2 (h ▸ hu)⟩
        | .inr y => Sum.inr ⟨y, fun hyR ↦ z.2 (h ▸ (hTR y).mpr hyR)⟩
      invFun := Sum.elim (fun u ↦ ⟨Sum.inl u.1, u.2⟩)
        (fun y ↦ ⟨Sum.inr y.1, fun hyT ↦ y.2 ((hTR y.1).mp hyT)⟩)
      left_inv := fun ⟨z, hz⟩ ↦ by cases z <;> rfl
      right_inv := fun s ↦ by cases s <;> rfl }
  map_rel_iff' {a b} := by
    rcases a with ⟨u₁ | y₁, ha⟩ <;> rcases b with ⟨u₂ | y₂, hb⟩
    · simp
    · refine ⟨fun h ↦ (SimpleGraph.not_adj_sum_inl_inr _ _ h).elim, fun h ↦ ?_⟩
      exact (hb ((hTR y₂).mpr (partialJoin_adj_inl_inr.mp (deleteVertices_adj.mp h)))).elim
    · refine ⟨fun h ↦ (SimpleGraph.not_adj_sum_inl_inr _ _ h.symm).elim, fun h ↦ ?_⟩
      exact (ha ((hTR y₁).mpr (partialJoin_adj_inr_inl.mp (deleteVertices_adj.mp h)))).elim
    · simp [Subtype.ext_iff]

private theorem compCount_partialJoin_top_of_iff [Fintype V] [Fintype W] (H : SimpleGraph V)
    {R : Finset W} (hR_univ : R ≠ Finset.univ) {T : Set (V ⊕ W)}
    (hTR : ∀ y : W, Sum.inr y ∈ T ↔ y ∈ (R : Set W)) :
    compCount (partialJoin H (⊤ : SimpleGraph W) (R : Set W)) T =
      compCount H (Sum.inl ⁻¹' T) + 1 := by
  classical
  obtain ⟨y₀, hy₀⟩ := exists_notMem_of_ne_univ_finset hR_univ
  have : Nonempty {y : W // y ∉ (R : Set W)} := ⟨⟨y₀, hy₀⟩⟩
  rw [compCount_eq_numComponents, compCount_eq_numComponents,
    numComponents_iso (deleteVerticesPartialJoinTopIso H (R : Set W) hTR), numComponents_sum,
    numComponents_top]

/-- Connectedness of `partialJoin H (⊤ : SimpleGraph W) R` whenever `R` is nonempty. -/
theorem connected_partialJoin_top (H : SimpleGraph V) {R : Set W} (hR : R.Nonempty) :
    (partialJoin H (⊤ : SimpleGraph W) R).Connected := by
  obtain ⟨x, hxR⟩ := hR
  exact (deleteVerticesEmptyIso (partialJoin H (⊤ : SimpleGraph W) R)).connected_iff.mp
    (connected_deleteVertices_partialJoin_top hxR (Set.notMem_empty _))

/-- Membership characterization of the cut sets of `partialJoin H (⊤ : SimpleGraph W) R` for a
proper subset `R : Finset W` (`R ≠ Finset.univ`). -/
theorem mem_cutSets_partialJoin_top_iff [Fintype V] [Nonempty V] [Fintype W] {H : SimpleGraph V}
    {R : Finset W} (hR_univ : R ≠ Finset.univ) {S : Finset (V ⊕ W)} :
    S ∈ cutSets (partialJoin H (⊤ : SimpleGraph W) (R : Set W)) ↔
      S = ∅ ∨ ∃ T₁ ∈ cutSets H, S = T₁.disjSum R := by
  refine ⟨fun hS ↦ ?_, ?_⟩
  · rcases eq_or_ne S ∅ with rfl | hSne
    · exact Or.inl rfl
    · have hsub : S.toRight ⊆ R := by
        intro y hy; by_contra hyR
        have h_not_inl : ∀ u : V, Sum.inl u ∉ insert (Sum.inr y)
            ((partialJoin H (⊤ : SimpleGraph W) (R : Set W)).neighborSet (Sum.inr y)) := by
          intro u h
          rcases Set.mem_insert_iff.mp h with hEq | hadj
          · cases hEq
          · exact hyR (partialJoin_adj_inr_inl.mp hadj)
        have hcl : (partialJoin H (⊤ : SimpleGraph W) (R : Set W)).IsClique
            (insert (Sum.inr y) ((partialJoin H (⊤ : SimpleGraph W) (R : Set W)).neighborSet
              (Sum.inr y))) := by
          rintro (u₁ | w₁) h₁ (u₂ | w₂) h₂ hne
          · exact (h_not_inl u₁ h₁).elim
          · exact (h_not_inl u₁ h₁).elim
          · exact (h_not_inl u₂ h₂).elim
          · exact partialJoin_adj_inr.mpr (Sum.inr_injective.ne_iff.mp hne)
        exact notMem_of_mem_cutSets_of_isClique_closedNeighbor hcl hS (Finset.mem_toRight.mp hy)
      have hsup : R ⊆ S.toRight := by
        intro x hxR; by_contra hxS
        obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
        have hxnot : Sum.inr x ∉ (S : Set (V ⊕ W)) := by simpa using hxS
        have hc1 := compCount_partialJoin_top_eq_one (H := H) hxR hxnot
        have hc2 := compCount_partialJoin_top_eq_one (H := H) (T := (S : Set (V ⊕ W)) \ {z}) hxR
          (fun h ↦ hxnot h.1)
        have hlt := isCutSet_iff.mp (mem_cutSets_iff.mp hS) z hz
        omega
      have hS_eq : S = S.toLeft.disjSum R := by
        rw [← Finset.Subset.antisymm hsub hsup, Finset.toLeft_disjSum_toRight]
      refine Or.inr ⟨S.toLeft, mem_cutSets_iff.mpr (isCutSet_iff.mpr fun u hu ↦ ?_), hS_eq⟩
      have hlt := isCutSet_iff.mp (mem_cutSets_iff.mp hS) (Sum.inl u) (Finset.mem_toLeft.mp hu)
      have hc1 : compCount (partialJoin H (⊤ : SimpleGraph W) (R : Set W)) (S : Set (V ⊕ W)) =
          compCount H (S.toLeft : Set V) + 1 := by
        rw [hS_eq, compCount_partialJoin_top_of_iff H hR_univ (fun w ↦ by simp)]
        congr 2; ext x; simp
      have hc2 : compCount (partialJoin H (⊤ : SimpleGraph W) (R : Set W))
          ((S : Set (V ⊕ W)) \ {Sum.inl u}) = compCount H ((S.toLeft : Set V) \ {u}) + 1 := by
        rw [hS_eq, compCount_partialJoin_top_of_iff H hR_univ (fun w ↦ by simp)]
        congr 2; ext x; simp
      omega
  · rintro (rfl | ⟨T₁, hT₁, rfl⟩)
    · exact empty_mem_cutSets _
    · rw [mem_cutSets_iff, isCutSet_iff]
      have hcS : compCount (partialJoin H (⊤ : SimpleGraph W) (R : Set W))
          ((T₁.disjSum R : Finset (V ⊕ W)) : Set (V ⊕ W)) = compCount H (T₁ : Set V) + 1 := by
        rw [compCount_partialJoin_top_of_iff H hR_univ (fun w ↦ by simp)]
        congr 2; ext x; simp
      rintro (u | x) hz
      · have hu : u ∈ T₁ := Finset.inl_mem_disjSum.mp hz
        have hcDiff : compCount (partialJoin H (⊤ : SimpleGraph W) (R : Set W))
            (((T₁.disjSum R : Finset (V ⊕ W)) : Set (V ⊕ W)) \ {Sum.inl u}) =
            compCount H ((T₁ : Set V) \ {u}) + 1 := by
          rw [compCount_partialJoin_top_of_iff H hR_univ (fun w ↦ by simp)]
          congr 2; ext y; simp
        have hlt := isCutSet_iff.mp (mem_cutSets_iff.mp hT₁) u hu
        omega
      · have hxR : x ∈ R := Finset.inr_mem_disjSum.mp hz
        have hcDiff : compCount (partialJoin H (⊤ : SimpleGraph W) (R : Set W))
            (((T₁.disjSum R : Finset (V ⊕ W)) : Set (V ⊕ W)) \ {Sum.inr x}) = 1 :=
          compCount_partialJoin_top_eq_one hxR (by simp)
        have hT₁_ne : (T₁ : Set V) ≠ Set.univ := by
          rw [ne_eq, Finset.coe_eq_univ]
          exact fun hEq ↦ univ_notMem_cutSets H (hEq ▸ hT₁)
        have h1 : 1 ≤ compCount H (T₁ : Set V) := one_le_compCount_of_ne_univ H hT₁_ne
        omega

/-- Cut sets of the partial join `partialJoin H (⊤ : SimpleGraph W) R` for a proper subset
`R : Finset W` (`R ≠ Finset.univ`):
$\mathscr{C}(H(*)^R K_W) = \{\emptyset\} \cup \{T_1 \sqcup R : T_1 \in \mathscr{C}(H)\}$. -/
theorem cutSets_partialJoin_top [Fintype V] [Nonempty V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (H : SimpleGraph V) {R : Finset W} (hR_univ : R ≠ Finset.univ) :
    cutSets (partialJoin H (⊤ : SimpleGraph W) (R : Set W)) =
      {∅} ∪ (cutSets H).map ⟨fun T₁ ↦ T₁.disjSum R, fun _ _ h ↦ (Finset.disjSum_inj.mp h).1⟩ := by
  ext S
  simp only [mem_cutSets_partialJoin_top_iff hR_univ, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_map]
  exact ⟨fun h ↦ h.imp_right fun ⟨T₁, hT₁, hEq⟩ ↦ ⟨T₁, hT₁, hEq.symm⟩,
    fun h ↦ h.imp_right fun ⟨T₁, hT₁, hEq⟩ ↦ ⟨T₁, hT₁, hEq.symm⟩⟩

/-- When `R.Nonempty`, `∅` is disjoint from the lifted cut-set family
`(cutSets H).map (·.disjSum R)`. -/
theorem disjoint_singleton_empty_map_cutSets_partialJoin [Fintype V] (H : SimpleGraph V)
    {R : Finset W} (hR_ne : R.Nonempty) :
    Disjoint ({∅} : Finset (Finset (V ⊕ W)))
      ((cutSets H).map ⟨fun T₁ ↦ T₁.disjSum R, fun _ _ h ↦ (Finset.disjSum_inj.mp h).1⟩) := by
  rw [Finset.disjoint_singleton_left, Finset.mem_map]
  rintro ⟨T₁, _, hEq⟩
  exact hR_ne.ne_empty (Finset.disjSum_eq_empty.mp hEq).2

/-- Connectedness of `partialJoinComplete H q r` ($H(*)^r K_q$) when `1 ≤ r` and `r ≤ q`. -/
theorem connected_partialJoinComplete (H : SimpleGraph V) {q r : ℕ} (hr1 : 1 ≤ r) (hrq : r ≤ q) :
    (partialJoinComplete H q r).Connected := by
  rw [partialJoinComplete_def]
  exact connected_partialJoin_top H ⟨⟨0, by omega⟩, by simp; omega⟩

/-- Membership characterization of the cut sets of `partialJoinComplete H q r` ($H(*)^r K_q$) when
`r < q`. -/
theorem mem_cutSets_partialJoinComplete_iff [Fintype V] [Nonempty V] {H : SimpleGraph V}
    {q r : ℕ} (hrq : r < q) {S : Finset (V ⊕ Fin q)} :
    S ∈ cutSets (partialJoinComplete H q r) ↔
      S = ∅ ∨ ∃ T₁ ∈ cutSets H, S = T₁.disjSum (Finset.univ.filter fun j : Fin q ↦ j.1 < r) := by
  let R : Finset (Fin q) := Finset.univ.filter fun j : Fin q ↦ j.1 < r
  have hR_coe : (R : Set (Fin q)) = {j : Fin q | j.1 < r} := by ext j; simp [R]
  have hR_univ : R ≠ Finset.univ := fun hEq ↦ by
    have hmem : (⟨r, hrq⟩ : Fin q) ∈ R := hEq ▸ Finset.mem_univ _; simp [R] at hmem
  rw [partialJoinComplete_def, ← hR_coe]
  exact mem_cutSets_partialJoin_top_iff hR_univ

/-- Cut sets of `partialJoinComplete H q r` ($H(*)^r K_q$) for `r < q`:
$\mathscr{C}(H(*)^r K_q) = \{\emptyset\} \cup \{T_1 \sqcup [r] : T_1 \in \mathscr{C}(H)\}$. -/
theorem cutSets_partialJoinComplete [Fintype V] [Nonempty V] [DecidableEq V] (H : SimpleGraph V)
    {q r : ℕ} (hrq : r < q) :
    cutSets (partialJoinComplete H q r) =
      {∅} ∪ (cutSets H).map
        ⟨fun T₁ ↦ T₁.disjSum (Finset.univ.filter fun j : Fin q ↦ j.1 < r),
          fun _ _ h ↦ (Finset.disjSum_inj.mp h).1⟩ := by
  ext S
  simp only [mem_cutSets_partialJoinComplete_iff hrq, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_map]
  exact ⟨fun h ↦ h.imp_right fun ⟨T₁, hT₁, hEq⟩ ↦ ⟨T₁, hT₁, hEq.symm⟩,
    fun h ↦ h.imp_right fun ⟨T₁, hT₁, hEq⟩ ↦ ⟨T₁, hT₁, hEq.symm⟩⟩

end JoinAndPartialJoinCutSets

/-! ### Free-clique component lower bound -/

section FreeCliqueComponentBound

variable {V : Type*}

/-- Evaluation of `fcdeg` under any `[DecidablePred (IsFreeClique G v)]` instance. -/
theorem fcdeg_eq_card_filter [Fintype V] (G : SimpleGraph V) (v : V)
    [DecidablePred (IsFreeClique G v)] :
    fcdeg G v = ((maximalCliques G).filter (IsFreeClique G v)).card := by
  rw [fcdeg_def]
  cases Subsingleton.elim (Classical.decPred (IsFreeClique G v)) ‹_›
  rfl

private theorem isFreeVertex_of_isFreeClique_of_mem_iv [Fintype V] {G : SimpleGraph V} {v : V}
    (hv : v ∈ iv G) {C : Finset V} (hC : IsFreeClique G v C) {u : V} (hu : u ∈ C) (huv : u ≠ v) :
    IsFreeVertex G u := by
  obtain ⟨hCm, _, hfor⟩ := isFreeClique_iff.mp hC
  rcases hfor with rfl | hfree
  · exfalso
    have hcl := (mem_maximalCliques_iff.mp hCm).1
    exact (mem_iv_iff_not_isClique_closedNeighbor.mp hv) (hcl.subset fun _ _ ↦ by simp)
  · exact hfree u hu huv

private theorem nonempty_erase_of_isFreeClique_of_mem_iv [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v : V} (hv : v ∈ iv G) {C : Finset V} (hC : IsFreeClique G v C) :
    (C.erase v).Nonempty := by
  obtain ⟨hCm, hvC, _⟩ := isFreeClique_iff.mp hC
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hC_eq : C = {v} := by
    ext x; rw [Finset.mem_singleton]
    refine ⟨fun hx ↦ by_contra fun hxv ↦ ?_, fun hEq ↦ hEq ▸ hvC⟩
    have : x ∈ C.erase v := Finset.mem_erase.mpr ⟨hxv, hx⟩
    rw [hemp] at this; exact Finset.notMem_empty x this
  have hv_max : ({v} : Finset V) ∈ maximalCliques G := hC_eq ▸ hCm
  obtain ⟨_, hmax_up⟩ := mem_maximalCliques_iff.mp hv_max
  have hnbhd : G.neighborSet v = ∅ := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
    intro hvw
    have hwv : w ∈ (({v} : Finset V) : Set V) :=
      hmax_up (y := {v, w}) (G.isClique_pair.mpr fun _ ↦ hvw)
        (by rw [Finset.coe_singleton, Set.singleton_subset_iff]; exact Set.mem_insert v {w})
        (Set.mem_insert_of_mem v rfl)
    exact hvw.ne (Finset.mem_singleton.mp hwv).symm
  refine (mem_iv_iff_not_isClique_closedNeighbor.mp hv) ?_
  have hsingle : insert v (∅ : Set V) = {v} := by ext x; simp
  rw [hnbhd, hsingle]
  exact G.isClique_singleton v

private theorem coe_eq_closedNeighbor_of_isFreeClique_of_mem_iv [Fintype V] {G : SimpleGraph V}
    {v : V} (hv : v ∈ iv G) {C : Finset V} (hC : IsFreeClique G v C) {u : V} (hu : u ∈ C)
    (huv : u ≠ v) : (C : Set V) = insert u (G.neighborSet u) := by
  obtain ⟨hCm, _, _⟩ := isFreeClique_iff.mp hC
  have hcl_u : G.IsClique (insert u (G.neighborSet u)) :=
    isFreeVertex_iff_isClique_closedNeighbor.mp
      (isFreeVertex_of_isFreeClique_of_mem_iv hv hC hu huv)
  obtain ⟨hC_cl, hC_up⟩ := mem_maximalCliques_iff.mp hCm
  have hsub : (C : Set V) ⊆ insert u (G.neighborSet u) := fun x hx ↦ by
    rcases eq_or_ne x u with hxu | hxu
    · exact Set.mem_insert_iff.mpr (Or.inl hxu)
    · exact Set.mem_insert_of_mem u (hC_cl hu hx (Ne.symm hxu))
  exact Set.Subset.antisymm hsub (hC_up hcl_u hsub)

/-- For an internal vertex `v ∈ iv G` and a cut set `W ∈ cutSets (cliqueCompletion G v)`, the
number of connected components satisfies
$c_{G_v}(W) + \mathrm{fcdeg}_G(v) \le c_G(W \cup \{v\}) + 1$. -/
theorem compCount_cliqueCompletion_add_fcdeg_le [Fintype V] {G : SimpleGraph V} {v : V}
    (hv : v ∈ iv G) {W : Finset V} (hW : W ∈ cutSets (cliqueCompletion G v)) :
    compCount (cliqueCompletion G v) (W : Set V) + fcdeg G v ≤
      compCount G (insert v (W : Set V)) + 1 := by
  classical
  have hvW : v ∉ W := notMem_cutSets_cliqueCompletion_self hW
  let H₁ := deleteVertices G (insert v (W : Set V))
  let H₂ := deleteVertices (cliqueCompletion G v) (W : Set V)
  let _ := Fintype.ofFinite H₁.ConnectedComponent
  let _ := Fintype.ofFinite H₂.ConnectedComponent
  let v₀ : {x : V // x ∉ (W : Set V)} := ⟨v, hvW⟩
  let K₀ : H₂.ConnectedComponent := H₂.connectedComponentMk v₀
  let ιHom : H₁ →g H₂ :=
    ⟨fun x ↦ ⟨x.1, fun hxW ↦ x.2 (Set.mem_insert_of_mem v hxW)⟩, fun {a b} h ↦ by
      have hG : G.Adj a.1 b.1 := deleteVertices_adj.mp h
      exact deleteVertices_adj.mpr (le_cliqueCompletion G v hG)⟩
  let π : H₁.ConnectedComponent → H₂.ConnectedComponent := SimpleGraph.ConnectedComponent.map ιHom
  let ℱ : Finset (Finset V) := (maximalCliques G).filter (IsFreeClique G v)
  let 𝒦 : Finset H₂.ConnectedComponent := Finset.univ.erase K₀
  have hfc_card : ℱ.card = fcdeg G v := (fcdeg_eq_card_filter G v).symm
  have hu_notMem_W : ∀ {C : Finset V}, IsFreeClique G v C → ∀ {u : V}, u ∈ C.erase v → u ∉ W := by
    intro C hC u hu
    obtain ⟨hCm, hvC, _⟩ := isFreeClique_iff.mp hC
    obtain ⟨huv, huC⟩ := Finset.mem_erase.mp hu
    have hC_cl := (mem_maximalCliques_iff.mp hCm).1
    have hvu : G.Adj v u := hC_cl hvC huC huv.symm
    have hC_nbhd := coe_eq_closedNeighbor_of_isFreeClique_of_mem_iv hv hC huC huv
    have hcl : (cliqueCompletion G v).IsClique
        (insert u ((cliqueCompletion G v).neighborSet u)) := by
      refine (isClique_closedNeighbor_cliqueCompletion G v).subset ?_
      rw [neighborSet_cliqueCompletion_self]
      intro y hy
      rcases Set.mem_insert_iff.mp hy with hyu | huy
      · exact hyu ▸ Set.mem_insert_of_mem v hvu
      · rcases cliqueCompletion_adj.mp huy with hadj | ⟨_, _, hy_in⟩
        · have hyC : y ∈ (C : Set V) := hC_nbhd ▸ Set.mem_insert_of_mem u hadj
          rcases eq_or_ne y v with hyv | hyv
          · exact Set.mem_insert_iff.mpr (Or.inl hyv)
          · exact Set.mem_insert_of_mem v (hC_cl hvC hyC hyv.symm)
        · exact hy_in
    exact notMem_of_mem_cutSets_of_isClique_closedNeighbor hcl hW
  have hwalk_stay : ∀ {C : Finset V} (hC : IsFreeClique G v C)
      {x y : {z : V // z ∉ insert v (W : Set V)}},
      H₁.Walk x y → x.1 ∈ C.erase v → y.1 ∈ C.erase v := by
    intro C hC x y p hx
    induction p with
    | nil => exact hx
    | @cons a b _ hadj _ ih =>
      obtain ⟨hav, haC⟩ := Finset.mem_erase.mp hx
      have hC_nbhd := coe_eq_closedNeighbor_of_isFreeClique_of_mem_iv hv hC haC hav
      have hbC : b.1 ∈ (C : Set V) :=
        hC_nbhd ▸ Set.mem_insert_of_mem a.1 (deleteVertices_adj.mp hadj)
      have hbv : b.1 ≠ v := fun hEq ↦ b.2 (Set.mem_insert_iff.mpr (Or.inl hEq))
      exact ih (Finset.mem_erase.mpr ⟨hbv, hbC⟩)
  let pickLeft : {C : Finset V // C ∈ ℱ} → H₁.ConnectedComponent := fun C ↦
    have hC : IsFreeClique G v C.1 := (Finset.mem_filter.mp C.2).2
    let u := (nonempty_erase_of_isFreeClique_of_mem_iv hv hC).choose
    have hu : u ∈ C.1.erase v := (nonempty_erase_of_isFreeClique_of_mem_iv hv hC).choose_spec
    H₁.connectedComponentMk ⟨u, fun h ↦
      (Set.mem_insert_iff.mp h).elim (Finset.ne_of_mem_erase hu) (hu_notMem_W hC hu)⟩
  let pickRight : {K : H₂.ConnectedComponent // K ∈ 𝒦} → H₁.ConnectedComponent := fun K ↦
    let w := (Quot.exists_rep K.1).choose
    have hw : H₂.connectedComponentMk w = K.1 := (Quot.exists_rep K.1).choose_spec
    have hwv : w.1 ≠ v := fun hEq ↦ (Finset.ne_of_mem_erase K.2)
      (hw.symm.trans (congrArg H₂.connectedComponentMk (Subtype.ext hEq)))
    H₁.connectedComponentMk ⟨w.1, fun h ↦ (Set.mem_insert_iff.mp h).elim hwv w.2⟩
  have hπ_left : ∀ C : {C : Finset V // C ∈ ℱ}, π (pickLeft C) = K₀ := by
    intro C
    have hC : IsFreeClique G v C.1 := (Finset.mem_filter.mp C.2).2
    obtain ⟨hCm, hvC, _⟩ := isFreeClique_iff.mp hC
    have hu : (nonempty_erase_of_isFreeClique_of_mem_iv hv hC).choose ∈ C.1.erase v :=
      (nonempty_erase_of_isFreeClique_of_mem_iv hv hC).choose_spec
    obtain ⟨huv, huC⟩ := Finset.mem_erase.mp hu
    have hvu : G.Adj v (nonempty_erase_of_isFreeClique_of_mem_iv hv hC).choose :=
      (mem_maximalCliques_iff.mp hCm).1 hvC huC huv.symm
    change H₂.connectedComponentMk _ = H₂.connectedComponentMk v₀
    exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      (deleteVertices_adj.mpr (le_cliqueCompletion G v hvu))).symm
  have hπ_right : ∀ K : {K : H₂.ConnectedComponent // K ∈ 𝒦}, π (pickRight K) = K.1 := by
    intro K
    change H₂.connectedComponentMk ⟨(Quot.exists_rep K.1).choose.1, _⟩ = K.1
    exact (Quot.exists_rep K.1).choose_spec
  let Φ : {C : Finset V // C ∈ ℱ} ⊕ {K : H₂.ConnectedComponent // K ∈ 𝒦} →
      H₁.ConnectedComponent := Sum.elim pickLeft pickRight
  have hΦ_inj : Function.Injective Φ := by
    rintro (C₁ | K₁) (C₂ | K₂) hEq
    · congr 1; apply Subtype.ext
      have hC₁ : IsFreeClique G v C₁.1 := (Finset.mem_filter.mp C₁.2).2
      have hC₂ : IsFreeClique G v C₂.1 := (Finset.mem_filter.mp C₂.2).2
      have hu₁ := (nonempty_erase_of_isFreeClique_of_mem_iv hv hC₁).choose_spec
      have hu₂ := (nonempty_erase_of_isFreeClique_of_mem_iv hv hC₂).choose_spec
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp hEq
      have hu₂_in_C₁ := hwalk_stay hC₁ p hu₁
      obtain ⟨huv₂, hu₂C₁⟩ := Finset.mem_erase.mp hu₂_in_C₁
      obtain ⟨_, hu₂C₂⟩ := Finset.mem_erase.mp hu₂
      exact Finset.coe_inj.mp
        ((coe_eq_closedNeighbor_of_isFreeClique_of_mem_iv hv hC₁ hu₂C₁ huv₂).trans
          (coe_eq_closedNeighbor_of_isFreeClique_of_mem_iv hv hC₂ hu₂C₂ huv₂).symm)
    · exfalso
      have hπ := congrArg π hEq
      change π (pickLeft C₁) = π (pickRight K₂) at hπ
      rw [hπ_left, hπ_right] at hπ
      exact (Finset.ne_of_mem_erase K₂.2) hπ.symm
    · exfalso
      have hπ := congrArg π hEq
      change π (pickRight K₁) = π (pickLeft C₂) at hπ
      rw [hπ_right, hπ_left] at hπ
      exact (Finset.ne_of_mem_erase K₁.2) hπ
    · congr 1; apply Subtype.ext
      have hπ := congrArg π hEq
      change π (pickRight K₁) = π (pickRight K₂) at hπ
      rwa [hπ_right, hπ_right] at hπ
  have hcard_le : Fintype.card ({C : Finset V // C ∈ ℱ} ⊕ {K : H₂.ConnectedComponent // K ∈ 𝒦}) ≤
      Fintype.card H₁.ConnectedComponent := Fintype.card_le_of_injective Φ hΦ_inj
  have h𝒦 : 𝒦.card = Fintype.card H₂.ConnectedComponent - 1 := by
    change (Finset.univ.erase K₀).card = _
    rw [Finset.card_erase_of_mem (Finset.mem_univ K₀), Finset.card_univ]
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, hfc_card, h𝒦] at hcard_le
  have hH₁ : compCount G (insert v (W : Set V)) = Fintype.card H₁.ConnectedComponent := by
    rw [compCount_eq_numComponents, numComponents_eq_fintype_card]
  have hH₂ : compCount (cliqueCompletion G v) (W : Set V) =
      Fintype.card H₂.ConnectedComponent := by
    rw [compCount_eq_numComponents, numComponents_eq_fintype_card]
  have hpos : 1 ≤ Fintype.card H₂.ConnectedComponent := by
    have : Nonempty H₂.ConnectedComponent := ⟨K₀⟩
    exact Fintype.card_pos
  omega

/-- Subtracted form of `compCount_cliqueCompletion_add_fcdeg_le`: for `v ∈ iv G` and
`W ∈ cutSets (cliqueCompletion G v)`,
$c_{G_v}(W) + \mathrm{fcdeg}_G(v) - 1 \le c_G(W \cup \{v\})$. -/
theorem compCount_cliqueCompletion_add_fcdeg_sub_one_le [Fintype V] {G : SimpleGraph V} {v : V}
    (hv : v ∈ iv G) {W : Finset V} (hW : W ∈ cutSets (cliqueCompletion G v)) :
    compCount (cliqueCompletion G v) (W : Set V) + fcdeg G v - 1 ≤
      compCount G (insert v (W : Set V)) := by
  have := compCount_cliqueCompletion_add_fcdeg_le hv hW
  omega

end FreeCliqueComponentBound

/-! ### Doubly whiskered graphs and multifan apex free-clique degree -/

section DoublyWhiskeredAndMultifan

variable {V : Type*}

/-- The induced subgraph of `doublyWhiskered G` retaining `.inl u` only for `u ∈ S` while keeping
all `2 |V|` whisker leaves `.inr (w, k)`. -/
def inducedDoublyWhiskered (G : SimpleGraph V) (S : Set V) :
    SimpleGraph {x : V ⊕ (V × Fin 2) // ∀ u, x = .inl u → u ∈ S} :=
  (doublyWhiskered G).induce {x : V ⊕ (V × Fin 2) | ∀ u, x = .inl u → u ∈ S}

theorem inducedDoublyWhiskered_def (G : SimpleGraph V) (S : Set V) :
    inducedDoublyWhiskered G S =
      (doublyWhiskered G).induce {x : V ⊕ (V × Fin 2) | ∀ u, x = .inl u → u ∈ S} := by rfl

@[simp, grind =]
theorem inducedDoublyWhiskered_adj {G : SimpleGraph V} {S : Set V}
    {x y : {z : V ⊕ (V × Fin 2) // ∀ u, z = .inl u → u ∈ S}} :
    (inducedDoublyWhiskered G S).Adj x y ↔ (doublyWhiskered G).Adj x.1 y.1 := by rfl

/-- Decidability of the vertex predicate of `inducedDoublyWhiskered G S`. -/
local instance instDecidablePredInducedDoublyWhiskered (S : Set V) [DecidablePred (· ∈ S)] :
    DecidablePred (fun x : V ⊕ (V × Fin 2) ↦ ∀ u, x = .inl u → u ∈ S)
  | .inl u => decidable_of_iff (u ∈ S)
      ⟨fun hu _ hEq ↦ Sum.inl.inj hEq ▸ hu, fun h ↦ h u rfl⟩
  | .inr _ => isTrue (by rintro _ ⟨⟩)

/-- Decidability of adjacency in `inducedDoublyWhiskered G S`. -/
instance instDecidableRelInducedDoublyWhiskeredAdj (G : SimpleGraph V) (S : Set V) [DecidableEq V]
    [DecidableRel G.Adj] : DecidableRel (inducedDoublyWhiskered G S).Adj :=
  fun _ _ ↦ decidable_of_iff' _ inducedDoublyWhiskered_adj

/-- Canonical graph isomorphism `doublyWhiskered G ≃g inducedDoublyWhiskered G Set.univ`. -/
def inducedDoublyWhiskeredUnivIso (G : SimpleGraph V) :
    doublyWhiskered G ≃g inducedDoublyWhiskered G Set.univ :=
  ⟨⟨fun x ↦ ⟨x, fun _ _ ↦ trivial⟩, Subtype.val, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩, by simp⟩

/-- When `S = ∅`, `inducedDoublyWhiskered G ∅` is isomorphic to the edgeless graph
`⊥ : SimpleGraph (V × Fin 2)` on the `2 |V|` whisker leaves. -/
def inducedDoublyWhiskeredEmptyIso (G : SimpleGraph V) :
    inducedDoublyWhiskered G ∅ ≃g (⊥ : SimpleGraph (V × Fin 2)) where
  toEquiv :=
    { toFun := fun x ↦ match h : x.1 with
        | .inl u => (x.2 u h).elim
        | .inr wk => wk
      invFun := fun wk ↦ ⟨.inr wk, by rintro _ ⟨⟩⟩
      left_inv := fun ⟨x, hx⟩ ↦ by cases x with
        | inl u => exact (hx u rfl).elim
        | inr wk => rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' {x y} := by
    rcases x with ⟨u₁ | wk₁, hx⟩
    · exact (hx u₁ rfl).elim
    · rcases y with ⟨u₂ | wk₂, hy⟩
      · exact (hy u₂ rfl).elim
      · simp

/-- Deleting `.inl v` (`v ∈ S`) from `inducedDoublyWhiskered G S` yields
`inducedDoublyWhiskered G (S \ {v})`. -/
def deleteVertexInducedDoublyWhiskeredIso (G : SimpleGraph V) {S : Set V} {v : V} (hv : v ∈ S) :
    deleteVertex (inducedDoublyWhiskered G S)
      ⟨.inl v, fun _ h ↦ Sum.inl.inj h ▸ hv⟩ ≃g
      inducedDoublyWhiskered G (S \ {v}) where
  toEquiv :=
    { toFun := fun x ↦
        ⟨x.1.1, fun u hu ↦ ⟨x.1.2 u hu, fun huv ↦ x.2 (Subtype.ext (hu ▸ huv ▸ rfl))⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, fun u hu ↦ (y.2 u hu).1⟩,
        fun hEq ↦ (y.2 v (congrArg Subtype.val hEq)).2 rfl⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  map_rel_iff' := by simp

/-- Every retained base vertex `.inl v` (`v ∈ S`) is an internal vertex of
`inducedDoublyWhiskered G S`. -/
theorem mem_iv_inducedDoublyWhiskered (G : SimpleGraph V) (S : Set V)
    [Fintype {x : V ⊕ (V × Fin 2) // ∀ u, x = .inl u → u ∈ S}] {v : V} (hv : v ∈ S) :
    (⟨.inl v, fun _ h ↦ Sum.inl.inj h ▸ hv⟩ :
      {x : V ⊕ (V × Fin 2) // ∀ u, x = .inl u → u ∈ S}) ∈
      iv (inducedDoublyWhiskered G S) := by
  let vS : {x : V ⊕ (V × Fin 2) // ∀ u, x = .inl u → u ∈ S} :=
    ⟨.inl v, fun _ h ↦ Sum.inl.inj h ▸ hv⟩
  let w₀ : {x : V ⊕ (V × Fin 2) // ∀ u, x = .inl u → u ∈ S} := ⟨.inr (v, 0), by rintro _ ⟨⟩⟩
  let w₁ : {x : V ⊕ (V × Fin 2) // ∀ u, x = .inl u → u ∈ S} := ⟨.inr (v, 1), by rintro _ ⟨⟩⟩
  rw [mem_iv_iff_not_isClique_closedNeighbor]
  intro hcl
  have hw₀ : w₀ ∈ insert vS ((inducedDoublyWhiskered G S).neighborSet vS) :=
    Set.mem_insert_of_mem vS (by simp [vS, w₀])
  have hw₁ : w₁ ∈ insert vS ((inducedDoublyWhiskered G S).neighborSet vS) :=
    Set.mem_insert_of_mem vS (by simp [vS, w₁])
  have hne : w₀ ≠ w₁ := fun h ↦ by have := congrArg Subtype.val h; simp [w₀, w₁] at this
  exact doublyWhiskered_adj_inr (hcl hw₀ hw₁ hne)

/-- Every retained base vertex `.inl v` (`v ∈ S`) has free clique degree at least `2` in
`inducedDoublyWhiskered G S`. -/
theorem two_le_fcdeg_inducedDoublyWhiskered (G : SimpleGraph V) (S : Set V)
    [Fintype {x : V ⊕ (V × Fin 2) // ∀ u, x = .inl u → u ∈ S}] {v : V} (hv : v ∈ S) :
    2 ≤ fcdeg (inducedDoublyWhiskered G S) ⟨.inl v, fun _ h ↦ Sum.inl.inj h ▸ hv⟩ := by
  classical
  let H := inducedDoublyWhiskered G S
  let vS : {x : V ⊕ (V × Fin 2) // ∀ u, x = .inl u → u ∈ S} :=
    ⟨.inl v, fun _ h ↦ Sum.inl.inj h ▸ hv⟩
  let wk : Fin 2 → {x : V ⊕ (V × Fin 2) // ∀ u, x = .inl u → u ∈ S} :=
    fun k ↦ ⟨.inr (v, k), by rintro _ ⟨⟩⟩
  let C : Fin 2 → Finset {x : V ⊕ (V × Fin 2) // ∀ u, x = .inl u → u ∈ S} :=
    fun k ↦ {vS, wk k}
  have hnbhd : ∀ k : Fin 2, H.neighborSet (wk k) = {vS} := fun k ↦ by
    ext z
    simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff, H, inducedDoublyWhiskered_adj,
      wk, vS]
    rcases z with ⟨u | p, hz⟩
    · simp only [doublyWhiskered_adj_inr_inl, Subtype.ext_iff, Sum.inl.injEq]
      exact ⟨Eq.symm, Eq.symm⟩
    · simp
  have hfc : ∀ k : Fin 2, IsFreeClique H vS (C k) := fun k ↦ by
    have hcl_pair : H.IsClique (C k : Set _) := by
      rw [Finset.coe_pair]; exact H.isClique_pair.mpr fun _ ↦ by simp [H, vS, wk]
    have hmax : C k ∈ maximalCliques H := by
      rw [mem_maximalCliques_iff]
      refine ⟨hcl_pair, fun t ht hCt z hzt ↦ ?_⟩
      rcases eq_or_ne z (wk k) with rfl | hne
      · simp [C]
      · have hadj : H.Adj (wk k) z := ht (hCt (by simp [C])) hzt hne.symm
        have hzv : z = vS := Set.mem_singleton_iff.mp (hnbhd k ▸ hadj)
        simp [C, hzv]
    refine isFreeClique_iff.mpr ⟨hmax, by simp [C], Or.inr fun u hu huv ↦ ?_⟩
    have hu_eq : u = wk k := by
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact (huv rfl).elim
      · exact Finset.mem_singleton.mp hu'
    subst hu_eq
    rw [isFreeVertex_iff_isClique_closedNeighbor, hnbhd k]
    exact H.isClique_pair.mpr fun _ ↦ by simp [H, vS, wk]
  have hne : C 0 ≠ C 1 := fun hEq ↦ by
    have hmem : wk 0 ∈ C 1 := hEq ▸ (by simp [C])
    simp [C, wk, vS, Subtype.ext_iff] at hmem
  rw [fcdeg_eq_card_filter]
  have hsub : ({C 0, C 1} : Finset _) ⊆ (maximalCliques H).filter (IsFreeClique H vS) := by
    intro D hD
    rcases Finset.mem_insert.mp hD with rfl | hD'
    · exact Finset.mem_filter.mpr ⟨(isFreeClique_iff.mp (hfc 0)).1, hfc 0⟩
    · rw [Finset.mem_singleton.mp hD']
      exact Finset.mem_filter.mpr ⟨(isFreeClique_iff.mp (hfc 1)).1, hfc 1⟩
  calc 2 = ({C 0, C 1} : Finset _).card := (Finset.card_pair hne).symm
    _ ≤ ((maximalCliques H).filter (IsFreeClique H vS)).card := Finset.card_le_card hsub

/-- Every base vertex `.inl v` of `doublyWhiskered G` is an internal vertex. -/
theorem inl_mem_iv_doublyWhiskered [Fintype V] (G : SimpleGraph V) (v : V) :
    Sum.inl v ∈ iv (doublyWhiskered G) := by
  classical
  exact (mem_iv_iso (inducedDoublyWhiskeredUnivIso G) (Sum.inl v)).mp
    (mem_iv_inducedDoublyWhiskered G Set.univ trivial)

/-- Every base vertex `.inl v` of `doublyWhiskered G` satisfies
`2 ≤ fcdeg (doublyWhiskered G) (.inl v)`. -/
theorem two_le_fcdeg_doublyWhiskered_inl [Fintype V] (G : SimpleGraph V) (v : V) :
    2 ≤ fcdeg (doublyWhiskered G) (Sum.inl v) := by
  classical
  rw [← fcdeg_iso (inducedDoublyWhiskeredUnivIso G) (Sum.inl v)]
  exact two_le_fcdeg_inducedDoublyWhiskered G Set.univ trivial

/-- For a multifan graph `multifan n` with `2 ≤ r` paths, each on `3 ≤ n i` vertices, the apex
vertex `.inl ()` has free clique degree `0`. -/
theorem fcdeg_multifan_inl_eq_zero {r : ℕ} {n : Fin r → ℕ} (hr : 2 ≤ r) (hn : ∀ i, 3 ≤ n i) :
    fcdeg (multifan n) (Sum.inl ()) = 0 := by
  classical
  have h_not_free_interior : ∀ (i : Fin r) (b : Fin (n i)),
      0 < b.1 → b.1 + 1 < n i → ¬ IsFreeVertex (multifan n) (Sum.inr ⟨i, b⟩) := by
    intro i b hb0 hb1 hfree
    rw [isFreeVertex_iff_isClique_closedNeighbor] at hfree
    let b_prev : Fin (n i) := ⟨b.1 - 1, by omega⟩
    let b_next : Fin (n i) := ⟨b.1 + 1, hb1⟩
    have hp : Sum.inr ⟨i, b_prev⟩ ∈
        insert (Sum.inr ⟨i, b⟩) ((multifan n).neighborSet (Sum.inr ⟨i, b⟩)) := by
      refine Set.mem_insert_of_mem _ ?_
      simp [SimpleGraph.mem_neighborSet, disjointPaths_adj_iff_val, b_prev]; omega
    have hnx : Sum.inr ⟨i, b_next⟩ ∈
        insert (Sum.inr ⟨i, b⟩) ((multifan n).neighborSet (Sum.inr ⟨i, b⟩)) :=
      Set.mem_insert_of_mem _ (by simp [SimpleGraph.mem_neighborSet, disjointPaths_adj_iff_val,
        b_next])
    have hne : (Sum.inr ⟨i, b_prev⟩ : Unit ⊕ (Σ j, Fin (n j))) ≠ Sum.inr ⟨i, b_next⟩ := by
      simp [b_prev, b_next]
    have hadj := hfree hp hnx hne
    simp [disjointPaths_adj_iff_val, b_prev, b_next] at hadj; omega
  rw [fcdeg_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro C hC_max hfc
  obtain ⟨_, _, hC_or⟩ := isFreeClique_iff.mp hfc
  obtain ⟨hC_cl, hC_up⟩ := mem_maximalCliques_iff.mp hC_max
  have hC_ne_univ : C ≠ Finset.univ := fun hEq ↦ by
    let x₀ : Σ i : Fin r, Fin (n i) := ⟨⟨0, by omega⟩, ⟨0, by have := hn ⟨0, by omega⟩; omega⟩⟩
    let x₁ : Σ i : Fin r, Fin (n i) := ⟨⟨1, by omega⟩, ⟨0, by have := hn ⟨1, by omega⟩; omega⟩⟩
    have hadj := hC_cl (hEq ▸ Finset.mem_univ (Sum.inr x₀))
      (hEq ▸ Finset.mem_univ (Sum.inr x₁)) (by simp [x₀, x₁])
    simp [x₀, x₁] at hadj
  have hfree : ∀ u ∈ C, u ≠ Sum.inl () → IsFreeVertex (multifan n) u :=
    hC_or.resolve_left hC_ne_univ
  have hex_inr : ∃ x : Σ i : Fin r, Fin (n i), Sum.inr x ∈ C := by
    by_contra hnone; push Not at hnone
    let x₀ : Σ i : Fin r, Fin (n i) := ⟨⟨0, by omega⟩, ⟨0, by have := hn ⟨0, by omega⟩; omega⟩⟩
    have hsub : (C : Set _) ⊆ ({Sum.inl (), Sum.inr x₀} : Set _) := by
      rintro (⟨⟩ | x) hx
      · simp
      · exact (hnone x hx).elim
    have hpair : (multifan n).IsClique ({Sum.inl (), Sum.inr x₀} : Set _) :=
      (multifan n).isClique_pair.mpr fun _ ↦ multifan_adj_inl_inr () x₀
    exact hnone x₀ (hC_up hpair hsub (by simp))
  obtain ⟨⟨i, a⟩, haC⟩ := hex_inr
  have hni := hn i
  have h_mem_of_unique_nbhd : ∀ (b : Fin (n i)),
      (disjointPaths n).Adj ⟨i, a⟩ ⟨i, b⟩ →
      (∀ c : Fin (n i), (disjointPaths n).Adj ⟨i, a⟩ ⟨i, c⟩ → c = b) →
      Sum.inr ⟨i, b⟩ ∈ C := by
    intro b hab huniq
    let t : Set (Unit ⊕ (Σ k : Fin r, Fin (n k))) :=
      {Sum.inl (), Sum.inr (⟨i, a⟩ : Σ k, Fin (n k)), Sum.inr (⟨i, b⟩ : Σ k, Fin (n k))}
    have hsub : (C : Set (Unit ⊕ (Σ k : Fin r, Fin (n k)))) ⊆ t := by
      rintro (⟨⟩ | ⟨j, c⟩) hc
      · simp [t]
      · rcases eq_or_ne (⟨j, c⟩ : Σ k, Fin (n k)) ⟨i, a⟩ with hEq | hne
        · rw [hEq]; simp [t]
        · have hadj := multifan_adj_inr.mp (hC_cl haC hc (Sum.inr_injective.ne hne.symm))
          have hji : j = i := (disjointPaths_adj_iff_val.mp hadj).1.symm
          subst hji
          rw [huniq c hadj]; simp [t]
    have htri : (multifan n).IsClique t := by
      rintro x hx y hy hxy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals
        first
        | exact (hxy rfl).elim
        | exact multifan_adj_inl_inr _ _
        | exact multifan_adj_inr_inl _ _
        | exact multifan_adj_inr.mpr hab
        | exact multifan_adj_inr.mpr hab.symm
    exact hC_up htri hsub (by simp [t])
  by_cases ha0 : a.1 = 0
  · let b : Fin (n i) := ⟨1, by omega⟩
    have hbC : Sum.inr ⟨i, b⟩ ∈ C := h_mem_of_unique_nbhd b
      (by simp [disjointPaths_adj_iff_val, b, ha0])
      (fun c hc ↦ Fin.ext (by
        rw [disjointPaths_adj_iff_val] at hc; dsimp at hc; simp [b]; omega))
    exact h_not_free_interior i b (by simp [b]) (by simp [b]; omega) (hfree _ hbC (by simp))
  · by_cases ha_end : a.1 + 1 < n i
    · exact h_not_free_interior i a (by omega) ha_end (hfree _ haC (by simp))
    · let b : Fin (n i) := ⟨n i - 2, by omega⟩
      have hbC : Sum.inr ⟨i, b⟩ ∈ C := h_mem_of_unique_nbhd b
        (by rw [disjointPaths_adj_iff_val]; refine ⟨rfl, Or.inr ?_⟩; have := a.2; simp [b]; omega)
        (fun c hc ↦ Fin.ext (by
          rw [disjointPaths_adj_iff_val] at hc; dsimp at hc; have := a.2; simp [b]; omega))
      exact h_not_free_interior i b (by simp [b]; omega) (by simp [b]; omega)
        (hfree _ hbC (by simp))

end DoublyWhiskeredAndMultifan

/-! ### Concrete evaluations on the ten-vertex benchmark graph -/

section FigVertexDeleteEvaluations

private theorem maximalCliques_eq_of_blocks {U : Type*} [Fintype U] {G : SimpleGraph U}
    {B : Finset (Finset U)} (hcl : ∀ D ∈ B, G.IsClique (D : Set U))
    (hcov : ∀ {s : Set U}, G.IsClique s → ∃ D ∈ B, s ⊆ (D : Set U))
    (hincomp : ∀ D₁ ∈ B, ∀ D₂ ∈ B, D₁ ⊆ D₂ → D₁ = D₂) :
    maximalCliques G = B := by
  ext C; rw [mem_maximalCliques_iff]
  refine ⟨fun ⟨hC_cl, hC_up⟩ ↦ ?_, fun hCB ↦ ⟨hcl C hCB, fun t ht hCt ↦ ?_⟩⟩
  · obtain ⟨D, hDB, hCD⟩ := hcov hC_cl
    have hEq : C = D := Finset.coe_inj.mp (Set.Subset.antisymm hCD (hC_up (hcl D hDB) hCD))
    exact hEq ▸ hDB
  · obtain ⟨D, hDB, htD⟩ := hcov ht
    exact hincomp C hCB D hDB (Finset.coe_subset.mp (hCt.trans htD)) ▸ htD

private def figBlock : Fin 5 → Finset (Fin 10) :=
  ![{0, 1, 2}, {0, 7, 8}, {0, 6}, {0, 3, 4, 5}, {4, 9}]

private def figWitness : Fin 5 → Fin 10 := ![1, 7, 6, 3, 9]

private theorem figWitness_mem_figBlock_iff (i j : Fin 5) :
    figWitness i ∈ figBlock j ↔ i = j := by
  fin_cases i <;> fin_cases j <;> decide

private theorem figBlock_incomp {i j : Fin 5} (h : figBlock i ⊆ figBlock j) : i = j :=
  (figWitness_mem_figBlock_iff i j).mp (h ((figWitness_mem_figBlock_iff i i).mpr rfl))

private theorem figBlock_injective : Function.Injective figBlock :=
  fun _ _ h ↦ figBlock_incomp h.subset

private theorem isClique_figBlock (i : Fin 5) :
    figVertexDeleteGraph.IsClique (figBlock i : Set (Fin 10)) := by
  fin_cases i
  · exact fun _ hx _ hy hne ↦ figVertexDeleteGraph_adj.mpr ⟨hne, Or.inl ⟨hx, hy⟩⟩
  · exact fun _ hx _ hy hne ↦ figVertexDeleteGraph_adj.mpr ⟨hne, Or.inr <| Or.inl ⟨hx, hy⟩⟩
  · exact fun _ hx _ hy hne ↦
      figVertexDeleteGraph_adj.mpr ⟨hne, Or.inr <| Or.inr <| Or.inl ⟨hx, hy⟩⟩
  · exact fun _ hx _ hy hne ↦
      figVertexDeleteGraph_adj.mpr ⟨hne, Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hx, hy⟩⟩
  · exact fun _ hx _ hy hne ↦
      figVertexDeleteGraph_adj.mpr ⟨hne, Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨hx, hy⟩⟩

private theorem subset_block_of_isClique_figVertexDeleteGraph {s : Set (Fin 10)}
    (hs : figVertexDeleteGraph.IsClique s) :
    ∃ i : Fin 5, s ⊆ (figBlock i : Set (Fin 10)) := by
  have hnbhd : ∀ (u : Fin 10) (i : Fin 5),
      (∀ y, y = u ∨ figVertexDeleteGraph.Adj u y → y ∈ figBlock i) →
      u ∈ s → s ⊆ (figBlock i : Set (Fin 10)) :=
    fun u _ h hu y hy ↦ h y ((eq_or_ne y u).imp id fun hne ↦ hs hu hy hne.symm)
  by_cases h1 : (1 : Fin 10) ∈ s; · exact ⟨0, hnbhd 1 0 (by decide) h1⟩
  by_cases h2 : (2 : Fin 10) ∈ s; · exact ⟨0, hnbhd 2 0 (by decide) h2⟩
  by_cases h7 : (7 : Fin 10) ∈ s; · exact ⟨1, hnbhd 7 1 (by decide) h7⟩
  by_cases h8 : (8 : Fin 10) ∈ s; · exact ⟨1, hnbhd 8 1 (by decide) h8⟩
  by_cases h6 : (6 : Fin 10) ∈ s; · exact ⟨2, hnbhd 6 2 (by decide) h6⟩
  by_cases h9 : (9 : Fin 10) ∈ s; · exact ⟨4, hnbhd 9 4 (by decide) h9⟩
  refine ⟨3, fun y hy ↦ ?_⟩
  fin_cases y <;> simp_all [figBlock]

/-- Explicit description of the five maximal cliques of `figVertexDeleteGraph`. -/
theorem maximalCliques_figVertexDeleteGraph :
    maximalCliques figVertexDeleteGraph = {{0, 1, 2}, {0, 7, 8}, {0, 6}, {0, 3, 4, 5}, {4, 9}} := by
  let B : Finset (Finset (Fin 10)) := {figBlock 0, figBlock 1, figBlock 2, figBlock 3, figBlock 4}
  have hmemB : ∀ {D : Finset (Fin 10)}, D ∈ B ↔ ∃ i : Fin 5, D = figBlock i := by
    intro D; simp only [B, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, fun ⟨i, hEq⟩ ↦ by fin_cases i <;> simp [hEq]⟩
    rintro (rfl | rfl | rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]
  change maximalCliques figVertexDeleteGraph = B
  refine maximalCliques_eq_of_blocks
    (fun D hD ↦ by obtain ⟨i, rfl⟩ := hmemB.mp hD; exact isClique_figBlock i)
    (fun hs ↦ by obtain ⟨i, hi⟩ := subset_block_of_isClique_figVertexDeleteGraph hs
                 exact ⟨figBlock i, hmemB.mpr ⟨i, rfl⟩, hi⟩)
    (fun D₁ h₁ D₂ h₂ hsub ↦ by
      obtain ⟨i, rfl⟩ := hmemB.mp h₁; obtain ⟨j, rfl⟩ := hmemB.mp h₂
      exact congrArg figBlock (figBlock_incomp hsub))

private theorem cdeg_figVertexDeleteGraph_eq_card_fin5 (v : Fin 10) :
    cdeg figVertexDeleteGraph v =
      (Finset.univ.filter fun i : Fin 5 ↦ v ∈ figBlock i).card := by
  rw [cdeg_eq_card_filter, maximalCliques_figVertexDeleteGraph]
  have hmap : ({{0, 1, 2}, {0, 7, 8}, {0, 6}, {0, 3, 4, 5}, {4, 9}} :
      Finset (Finset (Fin 10))).filter (v ∈ ·) =
      (Finset.univ.filter fun i : Fin 5 ↦ v ∈ figBlock i).map ⟨figBlock, figBlock_injective⟩ := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_map,
      Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    refine ⟨?_, fun ⟨i, hv, hEq⟩ ↦ ⟨by fin_cases i <;> simp [← hEq, figBlock], hEq ▸ hv⟩⟩
    rintro ⟨rfl | rfl | rfl | rfl | rfl, hv⟩
    exacts [⟨0, hv, rfl⟩, ⟨1, hv, rfl⟩, ⟨2, hv, rfl⟩, ⟨3, hv, rfl⟩, ⟨4, hv, rfl⟩]
  rw [hmap, Finset.card_map]

private theorem isFreeVertex_figVertexDeleteGraph_iff :
    ∀ v : Fin 10, IsFreeVertex figVertexDeleteGraph v ↔
      v ∈ ({1, 2, 3, 5, 6, 7, 8, 9} : Finset (Fin 10)) := by
  have hdecide : ∀ v : Fin 10,
      (Finset.univ.filter fun i : Fin 5 ↦ v ∈ figBlock i).card = 1 ↔
        v ∈ ({1, 2, 3, 5, 6, 7, 8, 9} : Finset (Fin 10)) := by decide
  intro v; rw [isFreeVertex_iff, cdeg_figVertexDeleteGraph_eq_card_fin5]; exact hdecide v

/-- The hub vertex `0` is an internal vertex of `figVertexDeleteGraph`. -/
theorem zero_mem_iv_figVertexDeleteGraph : (0 : Fin 10) ∈ iv figVertexDeleteGraph := by
  rw [mem_iv_iff_not_isFreeVertex, isFreeVertex_figVertexDeleteGraph_iff]; simp

/-- The free clique degree of `0` in `figVertexDeleteGraph` equals `3`. -/
theorem fcdeg_figVertexDeleteGraph_zero : fcdeg figVertexDeleteGraph 0 = 3 := by
  classical
  rw [fcdeg_eq_card_filter]
  have hconv : (maximalCliques figVertexDeleteGraph).filter
      (IsFreeClique figVertexDeleteGraph 0) = {figBlock 0, figBlock 1, figBlock 2} := by
    ext C; rw [Finset.mem_filter, isFreeClique_iff, maximalCliques_figVertexDeleteGraph]
    simp only [isFreeVertex_figVertexDeleteGraph_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨hCB, _, h0C, hfree⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hCB ⊢
      rcases hCB with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exfalso
        rcases hfree with hEq | hall
        · have hmem : (1 : Fin 10) ∈ ({0, 3, 4, 5} : Finset (Fin 10)) := hEq ▸ Finset.mem_univ 1
          simp at hmem
        · have hmem := hall 4 (by simp) (by decide); simp at hmem
      · simp at h0C
    · intro hC
      simp only [figBlock, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl | rfl <;>
        refine ⟨by simp, by simp, by simp, Or.inr fun u hu hne ↦ ?_⟩ <;> (fin_cases u <;> simp_all)
  have h0_not : figBlock 0 ∉ ({figBlock 1, figBlock 2} : Finset (Finset (Fin 10))) := by
    simp [figBlock_injective.eq_iff]
  rw [hconv, Finset.card_insert_of_notMem h0_not,
    Finset.card_pair (figBlock_injective.ne (by decide))]

/-- The free clique degree of `4` in `figVertexDeleteGraph` equals `1`. -/
theorem fcdeg_figVertexDeleteGraph_four : fcdeg figVertexDeleteGraph 4 = 1 := by
  classical
  rw [fcdeg_eq_card_filter]
  have hconv : (maximalCliques figVertexDeleteGraph).filter
      (IsFreeClique figVertexDeleteGraph 4) = {{4, 9}} := by
    ext C
    rw [Finset.mem_filter, isFreeClique_iff, maximalCliques_figVertexDeleteGraph]
    simp only [isFreeVertex_figVertexDeleteGraph_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨hCB, _, h4C, hfree⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hCB ⊢
      rcases hCB with rfl | rfl | rfl | rfl | rfl
      · simp at h4C
      · simp at h4C
      · simp at h4C
      · exfalso
        rcases hfree with hEq | hall
        · have hmem : (1 : Fin 10) ∈ ({0, 3, 4, 5} : Finset (Fin 10)) := hEq ▸ Finset.mem_univ 1
          simp at hmem
        · have hmem := hall 0 (by simp) (by decide); simp at hmem
      · rfl
    · intro hC; rw [Finset.mem_singleton] at hC; subst hC
      refine ⟨by simp, by simp, by simp, Or.inr fun u hu hne ↦ ?_⟩; fin_cases u <;> simp_all
  rw [hconv, Finset.card_singleton]

private def figDelBlock : Fin 5 → Finset {u : Fin 10 // u ≠ 0} :=
  ![{⟨1, by decide⟩, ⟨2, by decide⟩}, {⟨7, by decide⟩, ⟨8, by decide⟩}, {⟨6, by decide⟩},
    {⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩}, {⟨4, by decide⟩, ⟨9, by decide⟩}]

private def figDelWitness : Fin 5 → {u : Fin 10 // u ≠ 0} :=
  ![⟨1, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩, ⟨3, by decide⟩, ⟨9, by decide⟩]

private theorem figDelWitness_mem_figDelBlock_iff (i j : Fin 5) :
    figDelWitness i ∈ figDelBlock j ↔ i = j := by fin_cases i <;> fin_cases j <;> decide

private theorem figDelBlock_incomp {i j : Fin 5} (h : figDelBlock i ⊆ figDelBlock j) : i = j :=
  (figDelWitness_mem_figDelBlock_iff i j).mp (h ((figDelWitness_mem_figDelBlock_iff i i).mpr rfl))

private theorem figDelBlock_injective : Function.Injective figDelBlock :=
  fun _ _ h ↦ figDelBlock_incomp h.subset

private theorem maximalCliques_deleteVertex_figVertexDeleteGraph_zero :
    maximalCliques (deleteVertex figVertexDeleteGraph 0) =
      {figDelBlock 0, figDelBlock 1, figDelBlock 2, figDelBlock 3, figDelBlock 4} := by
  let G' := deleteVertex figVertexDeleteGraph 0
  let B' : Finset (Finset {u : Fin 10 // u ≠ 0}) :=
    {figDelBlock 0, figDelBlock 1, figDelBlock 2, figDelBlock 3, figDelBlock 4}
  have hmemB' : ∀ {D}, D ∈ B' ↔ ∃ i : Fin 5, D = figDelBlock i := by
    intro D; simp only [B', Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, fun ⟨i, hEq⟩ ↦ by fin_cases i <;> simp [hEq]⟩
    rintro (rfl | rfl | rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]
  have hsub_val : ∀ (i : Fin 5) (x : {u : Fin 10 // u ≠ 0}),
      x ∈ figDelBlock i → x.1 ∈ figBlock i := by decide
  have hcl_i : ∀ i : Fin 5, G'.IsClique (figDelBlock i : Set _) := fun i x hx y hy hne ↦
    deleteVertex_adj.mpr (isClique_figBlock i (hsub_val i x hx) (hsub_val i y hy)
      fun hEq ↦ hne (Subtype.ext hEq))
  have hback : ∀ (i : Fin 5) (x : {u : Fin 10 // u ≠ 0}),
      x.1 ∈ figBlock i → x ∈ figDelBlock i := by decide
  have hcov : ∀ {s : Set {u : Fin 10 // u ≠ 0}}, G'.IsClique s →
      ∃ D ∈ B', s ⊆ (D : Set _) := by
    intro s hs
    have himg : figVertexDeleteGraph.IsClique (Subtype.val '' s) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
      exact deleteVertex_adj.mp (hs hx hy (Subtype.coe_ne_coe.mp hne))
    obtain ⟨i, hi⟩ := subset_block_of_isClique_figVertexDeleteGraph himg
    exact ⟨figDelBlock i, hmemB'.mpr ⟨i, rfl⟩, fun x hx ↦ hback i x (hi ⟨x, hx, rfl⟩)⟩
  exact maximalCliques_eq_of_blocks
    (fun D hD ↦ by obtain ⟨i, rfl⟩ := hmemB'.mp hD; exact hcl_i i) hcov
    (fun D₁ h₁ D₂ h₂ hsub ↦ by
      obtain ⟨i, rfl⟩ := hmemB'.mp h₁; obtain ⟨j, rfl⟩ := hmemB'.mp h₂
      exact congrArg figDelBlock (figDelBlock_incomp hsub))

private theorem cdeg_deleteVertex_figVertexDeleteGraph_zero_eq_card_fin5
    (u : {x : Fin 10 // x ≠ 0}) :
    cdeg (deleteVertex figVertexDeleteGraph 0) u =
      (Finset.univ.filter fun i : Fin 5 ↦ u ∈ figDelBlock i).card := by
  rw [cdeg_eq_card_filter, maximalCliques_deleteVertex_figVertexDeleteGraph_zero]
  have hmap : ({figDelBlock 0, figDelBlock 1, figDelBlock 2, figDelBlock 3, figDelBlock 4} :
      Finset (Finset {x : Fin 10 // x ≠ 0})).filter (u ∈ ·) =
      (Finset.univ.filter fun i : Fin 5 ↦ u ∈ figDelBlock i).map
        ⟨figDelBlock, figDelBlock_injective⟩ := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_map,
      Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    refine ⟨?_, fun ⟨i, hu, hEq⟩ ↦ ⟨by fin_cases i <;> simp [← hEq], hEq ▸ hu⟩⟩
    rintro ⟨rfl | rfl | rfl | rfl | rfl, hu⟩
    exacts [⟨0, hu, rfl⟩, ⟨1, hu, rfl⟩, ⟨2, hu, rfl⟩, ⟨3, hu, rfl⟩, ⟨4, hu, rfl⟩]
  rw [hmap, Finset.card_map]

private theorem isFreeVertex_deleteVertex_figVertexDeleteGraph_zero_iff :
    ∀ u : {x : Fin 10 // x ≠ 0},
      IsFreeVertex (deleteVertex figVertexDeleteGraph 0) u ↔ u ≠ ⟨4, by decide⟩ := by
  have hdecide : ∀ u : {x : Fin 10 // x ≠ 0},
      (Finset.univ.filter fun i : Fin 5 ↦ u ∈ figDelBlock i).card = 1 ↔
        u ≠ ⟨4, by decide⟩ := by decide
  intro u; rw [isFreeVertex_iff, cdeg_deleteVertex_figVertexDeleteGraph_zero_eq_card_fin5]
  exact hdecide u

/-- After deleting vertex `0`, vertex `4` remains an internal vertex of
`deleteVertex figVertexDeleteGraph 0`. -/
theorem four_mem_iv_deleteVertex_figVertexDeleteGraph_zero :
    (⟨4, by decide⟩ : {u : Fin 10 // u ≠ 0}) ∈ iv (deleteVertex figVertexDeleteGraph 0) := by
  rw [mem_iv_iff_not_isFreeVertex, isFreeVertex_deleteVertex_figVertexDeleteGraph_zero_iff]; simp

/-- After deleting vertex `0`, vertex `4` has free clique degree `2` in
`deleteVertex figVertexDeleteGraph 0`. -/
theorem fcdeg_deleteVertex_figVertexDeleteGraph_zero_four :
    fcdeg (deleteVertex figVertexDeleteGraph 0) ⟨4, by decide⟩ = 2 := by
  classical
  let w' : {u : Fin 10 // u ≠ 0} := ⟨4, by decide⟩
  rw [fcdeg_eq_card_filter]
  have hconv : (maximalCliques (deleteVertex figVertexDeleteGraph 0)).filter
      (IsFreeClique (deleteVertex figVertexDeleteGraph 0) w') = {figDelBlock 3, figDelBlock 4} := by
    ext C
    rw [Finset.mem_filter, isFreeClique_iff, maximalCliques_deleteVertex_figVertexDeleteGraph_zero]
    simp only [isFreeVertex_deleteVertex_figVertexDeleteGraph_zero_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨hCB, _, hwC, _⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hCB ⊢
      rcases hCB with rfl | rfl | rfl | rfl | rfl
      · simp [w', figDelBlock] at hwC
      · simp [w', figDelBlock] at hwC
      · simp [w', figDelBlock] at hwC
      · exact Or.inl rfl
      · exact Or.inr rfl
    · intro hC; simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl <;>
        exact ⟨by simp, by simp, by decide, Or.inr fun _ _ hne ↦ hne⟩
  change ((maximalCliques (deleteVertex figVertexDeleteGraph 0)).filter
    (IsFreeClique (deleteVertex figVertexDeleteGraph 0) w')).card = 2
  rw [hconv, Finset.card_pair (figDelBlock_injective.ne (by decide))]

private def figDelZeroFourToSum (u : {x : Fin 10 // x ∉ ({0, 4} : Set (Fin 10))}) :
    ((Fin 2 ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 2 :=
  match h : u.1 with
  | 1 => .inl (.inl (.inl 0)) | 2 => .inl (.inl (.inl 1))
  | 7 => .inl (.inl (.inr 0)) | 8 => .inl (.inl (.inr 1))
  | 3 => .inl (.inr 0) | 5 => .inl (.inr 1)
  | 6 => .inr 0 | 9 => .inr 1
  | 0 => (u.2 (by simp [h])).elim | 4 => (u.2 (by simp [h])).elim

private def sumToFigDelZeroFour :
    (((Fin 2 ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 2) → {x : Fin 10 // x ∉ ({0, 4} : Set (Fin 10))}
  | .inl (.inl (.inl 0)) => ⟨1, by decide⟩ | .inl (.inl (.inl 1)) => ⟨2, by decide⟩
  | .inl (.inl (.inr 0)) => ⟨7, by decide⟩ | .inl (.inl (.inr 1)) => ⟨8, by decide⟩
  | .inl (.inr 0) => ⟨3, by decide⟩ | .inl (.inr 1) => ⟨5, by decide⟩
  | .inr 0 => ⟨6, by decide⟩ | .inr 1 => ⟨9, by decide⟩

private def deleteVerticesFigIsoSymm :
    ((((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))) ⊕g
      (⊤ : SimpleGraph (Fin 2))) ⊕g (⊥ : SimpleGraph (Fin 2))) ≃g
      deleteVertices figVertexDeleteGraph ({0, 4} : Set (Fin 10)) where
  toEquiv :=
    { toFun := sumToFigDelZeroFour
      invFun := figDelZeroFourToSum
      left_inv := fun s ↦ by rcases s with (((a | a) | a) | a) <;> fin_cases a <;> rfl
      right_inv := fun ⟨v, hv⟩ ↦ by
        revert hv; fin_cases v <;> intro hv <;> first | rfl | exact (hv (by simp)).elim }
  map_rel_iff' {x y} := by
    rcases x with (((a | a) | a) | a) <;> rcases y with (((b | b) | b) | b) <;>
      fin_cases a <;> fin_cases b <;>
      simp [sumToFigDelZeroFour, deleteVertices_adj, figVertexDeleteGraph_adj]

/-- Explicit graph isomorphism decomposing `deleteVertices figVertexDeleteGraph {0, 4}` into three
disjoint copies of $K_2$ (on `{1, 2}`, `{7, 8}`, and `{3, 5}`) and two isolated vertices (`6` and
`9`). -/
def deleteVerticesFigIso :
    deleteVertices figVertexDeleteGraph ({0, 4} : Set (Fin 10)) ≃g
      (((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))) ⊕g
        (⊤ : SimpleGraph (Fin 2))) ⊕g (⊥ : SimpleGraph (Fin 2)) :=
  deleteVerticesFigIsoSymm.symm

end FigVertexDeleteEvaluations

end Papers.arxiv_2609_12730
