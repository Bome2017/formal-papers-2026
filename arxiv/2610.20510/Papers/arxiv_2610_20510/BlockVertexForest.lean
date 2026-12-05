/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, "Claw-Free and Line Graph Edge
   Deletion on Block Graphs", arXiv:2610.20510 (v1), https://arxiv.org/abs/2610.20510. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_20510.Defs

/-!
# The Block-Vertex Incidence Forest and Linear Block-Size Bounds

Formalizes Section 2 (`\label{sec:blocks}`, "Blocks and the Block-Vertex Incidence graph") and the
illustrative examples from Section 1.1 (line 83) and Section 2 (Figure 1) of:

- Rajat Adak, *"Claw-Free and Line Graph Edge Deletion on Block Graphs"*, `arXiv:2610.20510v1`.

## Main Definitions and Results

* `BlockVertexNode G` and `blockVertexGraph G`: the block-vertex incidence graph $T = T(G)$ on
  $V(G) \sqcup \mathcal{B}(G)$ joining $v \in V(G)$ to $B \in \mathcal{B}(G)$ iff $v \in B$
  (Section 2, lines 105–108).
* `blockVertexGraph_isBipartite` and `blockVertexGraph_isAcyclic`: $T(G)$ is a bipartite forest
  (Section 2, line 106).
* `blockVertexComponent`, `blockVertexGraph_reachable_iff`, and `blockVertexComponentEquiv`:
  the connected components of $T(G)$ are in canonical bijection with the connected components of $G$
  (Section 2, lines 106–107).
* `blockVertexEdgeEquivSigma` and `ncard_edgeSet_blockVertexGraph`: the edges of $T(G)$ are in
  bijection with pairs $(B, v)$ with $B \in \mathcal{B}(G)$ and $v \in B$, so
  $|E(T(G))| = \sum_{B \in \mathcal{B}(G)} |B|$ (Section 2, line 108).
* `eqn1_sum_card_blocks_add_components` and `eqn1_sum_card_blocks`: **Equation (2)**
  (`\label{eqn1}`, Section 2, lines 109–111),
  $\sum_{B \in \mathcal{B}(G)} |B| = n + |\mathcal{B}(G)| - c$.
* `two_le_card_of_mem_blocksFinset`, `two_mul_card_blocks_le_sum_card_blocks`,
  `card_blocks_le_card_sub_components`, and `eqn2_sum_card_blocks_le`: **Equation (3)**
  (`\label{eqn2}`, Section 2, lines 112–116), showing $|\mathcal{B}(G)| \le n - c$ and
  $\sum_{B \in \mathcal{B}(G)} |B| \le 2(n - c)$ when $G$ has no isolated vertices.
* `threeTrianglesGraph` and `fig1Graph`: concrete block graphs from Section 1.1 (line 83) and
  Section 2 (Figure 1).
-/

@[expose] public section

namespace Papers.arxiv_2610_20510

open SimpleGraph Set Finset
open scoped BigOperators

universe u

variable {V : Type u}

/-! ### 1. The Block-Vertex Incidence Graph $T = T(G)$ and its Acyclicity (Section 2) -/

/-- The vertex type $V(G) \sqcup \mathcal{B}(G)$ of the block-vertex incidence graph $T = T(G)$
(Section 2, line 105), where `.inl v` represents a graph vertex $v \in V(G)$ and `.inr B`
represents a block $B \in \mathcal{B}(G)$. -/
abbrev BlockVertexNode (G : SimpleGraph V) := V ⊕ G.BlockVertex

/-- The block-vertex incidence graph $T = T(G)$ on `BlockVertexNode G` (Section 2, line 105),
in which a vertex `.inl v` ($v \in V(G)$) is adjacent to a block `.inr B` ($B \in \mathcal{B}(G)$)
if and only if $v \in B$. -/
def blockVertexGraph (G : SimpleGraph V) : SimpleGraph (BlockVertexNode G) where
  Adj x y :=
    match x, y with
    | .inl v, .inr B => v ∈ (B : Set V)
    | .inr B, .inl v => v ∈ (B : Set V)
    | _, _ => False
  symm := ⟨by rintro (v | B) (w | C) <;> simp_all⟩
  loopless := ⟨by rintro (v | B) <;> simp⟩

@[simp]
theorem not_blockVertexGraph_adj_inl_inl (G : SimpleGraph V) (v w : V) :
    ¬ (blockVertexGraph G).Adj (.inl v) (.inl w) := by
  simp [blockVertexGraph]

@[simp]
theorem not_blockVertexGraph_adj_inr_inr (G : SimpleGraph V) (B C : G.BlockVertex) :
    ¬ (blockVertexGraph G).Adj (.inr B) (.inr C) := by
  simp [blockVertexGraph]

/-- A graph vertex `.inl v` is adjacent to a block `.inr B` in `blockVertexGraph G` iff
`v ∈ (B : Set V)`. -/
@[simp]
theorem blockVertexGraph_adj_inl_inr (G : SimpleGraph V) (v : V) (B : G.BlockVertex) :
    (blockVertexGraph G).Adj (.inl v) (.inr B) ↔ v ∈ (B : Set V) :=
  Iff.rfl

/-- A block `.inr B` is adjacent to a graph vertex `.inl v` in `blockVertexGraph G` iff
`v ∈ (B : Set V)`. -/
@[simp]
theorem blockVertexGraph_adj_inr_inl (G : SimpleGraph V) (B : G.BlockVertex) (v : V) :
    (blockVertexGraph G).Adj (.inr B) (.inl v) ↔ v ∈ (B : Set V) :=
  Iff.rfl

/-- The vertex and block parts form a bipartition of `blockVertexGraph G`. -/
theorem blockVertexGraph_isBipartiteWith (G : SimpleGraph V) :
    (blockVertexGraph G).IsBipartiteWith (range Sum.inl) (range Sum.inr) where
  disjoint := Set.isCompl_range_inl_range_inr.disjoint
  mem_of_adj := by
    rintro (v | B) (w | C) h
    · simp at h
    · exact Or.inl ⟨⟨v, rfl⟩, ⟨C, rfl⟩⟩
    · exact Or.inr ⟨⟨B, rfl⟩, ⟨w, rfl⟩⟩
    · simp at h

/-- Every block-vertex incidence graph `blockVertexGraph G` is bipartite. -/
theorem blockVertexGraph_isBipartite (G : SimpleGraph V) :
    (blockVertexGraph G).IsBipartite :=
  (blockVertexGraph_isBipartiteWith G).isBipartite

/-- The neighbors of `.inl v` in `blockVertexGraph G` are precisely the blocks containing `v`. -/
theorem mem_neighborSet_blockVertexGraph_inl_iff (G : SimpleGraph V) (v : V)
    (x : BlockVertexNode G) :
    x ∈ (blockVertexGraph G).neighborSet (.inl v) ↔
      ∃ B : G.BlockVertex, x = .inr B ∧ v ∈ (B : Set V) := by
  rcases x with w | B
  · simp
  · simp [SimpleGraph.mem_neighborSet]

/-- The neighbors of `.inr B` in `blockVertexGraph G` are precisely the vertices belonging to
`B`. -/
theorem mem_neighborSet_blockVertexGraph_inr_iff (G : SimpleGraph V) (B : G.BlockVertex)
    (x : BlockVertexNode G) :
    x ∈ (blockVertexGraph G).neighborSet (.inr B) ↔
      ∃ v : V, x = .inl v ∧ v ∈ (B : Set V) := by
  rcases x with v | C
  · simp [SimpleGraph.mem_neighborSet]
  · simp

/-- The subset of `V` carried by a node of `blockVertexGraph G`: `{v}` for `.inl v`, and `B` for
`.inr B`. -/
private def blockVertexCarrier (G : SimpleGraph V) : BlockVertexNode G → Set V
  | .inl v => {v}
  | .inr B => (B : Set V)

@[simp]
private theorem blockVertexCarrier_inl (G : SimpleGraph V) (v : V) :
    blockVertexCarrier G (.inl v) = {v} := rfl

@[simp]
private theorem blockVertexCarrier_inr (G : SimpleGraph V) (B : G.BlockVertex) :
    blockVertexCarrier G (.inr B) = (B : Set V) := rfl

/-- Any walk in `blockVertexGraph G` that avoids `.inl c` projects to a walk in `G` avoiding `c`
between any carried vertices of its endpoints other than `c`. -/
private theorem exists_walk_notMem_support_of_blockVertexGraph_walk {G : SimpleGraph V}
    {x y : BlockVertexNode G} (q : (blockVertexGraph G).Walk x y) {c : V}
    (hq : ∀ w : V, (.inl w : BlockVertexNode G) ∈ q.support → w ≠ c)
    {a b : V} (ha : a ∈ blockVertexCarrier G x) (hb : b ∈ blockVertexCarrier G y)
    (hac : a ≠ c) (hbc : b ≠ c) : ∃ p : G.Walk a b, c ∉ p.support := by
  induction q generalizing a with
  | nil =>
    rename_i x
    rcases x with v | B
    · rw [blockVertexCarrier_inl, Set.mem_singleton_iff] at ha hb
      subst ha hb
      exact ⟨.nil, by simpa using hac.symm⟩
    · rw [blockVertexCarrier_inr] at ha hb
      obtain ⟨p, hp⟩ := exists_walk_forall_mem_support_mem_and_ne B.2.connected
        B.2.not_isCutVertex ha hb hac hbc
      exact ⟨p, fun h ↦ (hp c h).2 rfl⟩
  | cons h q ih =>
    rename_i x z y
    have hq' : ∀ w : V, (.inl w : BlockVertexNode G) ∈ q.support → w ≠ c :=
      fun w hw ↦ hq w (List.mem_cons_of_mem _ hw)
    rcases x with v | B <;> rcases z with w | C
    · simp at h
    · rw [blockVertexCarrier_inl, Set.mem_singleton_iff] at ha
      subst ha
      exact ih hq' (blockVertexCarrier_inr G C ▸ (blockVertexGraph_adj_inl_inr G a C).mp h)
        hb hac
    · have hwc : w ≠ c := hq w (List.mem_cons_of_mem _ q.start_mem_support)
      rw [blockVertexCarrier_inr] at ha
      obtain ⟨r, hr⟩ := exists_walk_forall_mem_support_mem_and_ne B.2.connected
        B.2.not_isCutVertex ha ((blockVertexGraph_adj_inr_inl G B w).mp h) hac hwc
      obtain ⟨p, hp⟩ := ih hq' (a := w) (blockVertexCarrier_inl G w ▸ Set.mem_singleton w) hb hwc
      refine ⟨r.append p, fun hc ↦ ?_⟩
      rcases (Walk.mem_support_append_iff r p).mp hc with hc | hc
      · exact (hr c hc).2 rfl
      · exact hp hc
    · simp at h

/-- **The block-vertex incidence graph $T(G)$ is a forest** (Section 2, line 106):
`blockVertexGraph G` is acyclic for every simple graph `G`. -/
theorem blockVertexGraph_isAcyclic (G : SimpleGraph V) :
    (blockVertexGraph G).IsAcyclic := by
  classical
  have key (B : G.BlockVertex) (c : V) (hcB : c ∈ (B : Set V)) :
      (blockVertexGraph G).IsBridge s(.inl c, .inr B) := by
    rw [isBridge_iff_forall_walk_mem_edges]
    intro p
    by_contra hp
    have hp' : s(.inl c, .inr B) ∉ p.bypass.edges :=
      fun h ↦ hp (p.edges_bypass_subset_edges h)
    cases hpath : p.bypass with
    | cons h q =>
      rename_i z
      have hP := p.bypass_isPath
      rw [hpath, Walk.cons_isPath_iff] at hP
      rw [hpath, Walk.edges_cons] at hp'
      rcases z with w | C
      · simp at h
      · have hcC : c ∈ (C : Set V) := (blockVertexGraph_adj_inl_inr G c C).mp h
        have hCB : (C : Set V) ≠ B := fun hCB ↦ hp' (by simp [Subtype.ext hCB])
        obtain ⟨a, haC, hca⟩ := C.2.exists_adj_of_ne B.2 hCB hcC hcB
        obtain ⟨b, hbB, hcb⟩ := B.2.exists_adj_of_ne C.2 hCB.symm hcB hcC
        have hq : ∀ w : V, (.inl w : BlockVertexNode G) ∈ q.support → w ≠ c :=
          fun w hw hwc ↦ hP.2 (by rwa [← hwc])
        obtain ⟨r, hr⟩ := exists_walk_notMem_support_of_blockVertexGraph_walk q hq
          (a := a) (b := b) (blockVertexCarrier_inr G C ▸ haC)
          (blockVertexCarrier_inr G B ▸ hbB) hca.ne' hcb.ne'
        exact hr (C.2.mem_support_of_ne B.2 hCB hcC hcB haC hbB r)
  rw [isAcyclic_iff_forall_adj_isBridge]
  rintro (v | B) (w | C) h
  · simp at h
  · exact key C v ((blockVertexGraph_adj_inl_inr G v C).mp h)
  · rw [Sym2.eq_swap]
    exact key B w ((blockVertexGraph_adj_inr_inl G B w).mp h)
  · simp at h

/-! ### 2. Connected Components of $T(G)$ and $G$ (Section 2, lines 106–107) -/

/-- The connected component of `G` associated to a vertex of `blockVertexGraph G`
(Section 2, line 106). -/
noncomputable def blockVertexComponent (G : SimpleGraph V) :
    BlockVertexNode G → G.ConnectedComponent
  | .inl v => G.connectedComponentMk v
  | .inr B => G.connectedComponentMk B.2.nonempty.some

@[simp]
theorem blockVertexComponent_inl (G : SimpleGraph V) (v : V) :
    blockVertexComponent G (.inl v) = G.connectedComponentMk v := rfl

/-- A block node `.inr B` maps to the connected component of each of its vertices `v ∈ B`. -/
theorem blockVertexComponent_inr_of_mem {G : SimpleGraph V} {B : G.BlockVertex} {v : V}
    (hv : v ∈ (B : Set V)) :
    blockVertexComponent G (.inr B) = G.connectedComponentMk v := by
  rw [blockVertexComponent, ConnectedComponent.eq]
  exact (B.2.connected.preconnected ⟨_, B.2.nonempty.some_mem⟩ ⟨v, hv⟩).map
    (Embedding.induce _).toHom

/-- Adjacent nodes in `blockVertexGraph G` belong to the same connected component of `G`. -/
theorem blockVertexComponent_eq_of_adj {G : SimpleGraph V} {x y : BlockVertexNode G}
    (h : (blockVertexGraph G).Adj x y) :
    blockVertexComponent G x = blockVertexComponent G y := by
  rcases x with v | B <;> rcases y with w | C
  · simp at h
  · exact (blockVertexComponent_inr_of_mem ((blockVertexGraph_adj_inl_inr G v C).mp h)).symm
  · exact blockVertexComponent_inr_of_mem ((blockVertexGraph_adj_inr_inl G B w).mp h)
  · simp at h

/-- Reachable nodes in `blockVertexGraph G` determine the same connected component of `G`. -/
theorem Reachable.blockVertexComponent_eq {G : SimpleGraph V} {x y : BlockVertexNode G}
    (h : (blockVertexGraph G).Reachable x y) :
    blockVertexComponent G x = blockVertexComponent G y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons h _ ih => exact (blockVertexComponent_eq_of_adj h).trans ih

/-- In a finite graph, any walk in `G` between `u` and `v` lifts to reachability between `.inl u`
and `.inl v` in `blockVertexGraph G`, since every edge of `G` belongs to a block. -/
theorem Reachable.blockVertexGraph_reachable_inl_inl [Finite V] {G : SimpleGraph V}
    {u v : V} (h : G.Reachable u v) :
    (blockVertexGraph G).Reachable (.inl u) (.inl v) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .rfl
  | cons hadj _ ih =>
    obtain ⟨B, hB, huvB⟩ := hadj.exists_isBlock_superset_pair
    have h1 : (blockVertexGraph G).Adj (.inl _) (.inr ⟨B, hB⟩) :=
      huvB (Set.mem_insert _ _)
    have h2 : (blockVertexGraph G).Adj (.inr ⟨B, hB⟩) (.inl _) :=
      huvB (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    exact h1.reachable.trans (h2.reachable.trans ih)

/-- Every node `x` of `blockVertexGraph G` is reachable from `.inl a` for some vertex `a : V` in
the component `blockVertexComponent G x`. -/
private theorem exists_blockVertexGraph_reachable_inl (G : SimpleGraph V)
    (x : BlockVertexNode G) :
    ∃ a : V, (blockVertexGraph G).Reachable x (.inl a) ∧
      blockVertexComponent G x = G.connectedComponentMk a := by
  rcases x with v | B
  · exact ⟨v, .rfl, rfl⟩
  · refine ⟨B.2.nonempty.some, ?_, rfl⟩
    exact Adj.reachable ((blockVertexGraph_adj_inr_inl G B _).mpr B.2.nonempty.some_mem)

/-- In a finite graph, two nodes of `blockVertexGraph G` are mutually reachable iff they determine
the same connected component of `G` (Section 2, line 106). -/
theorem blockVertexGraph_reachable_iff [Finite V] {G : SimpleGraph V}
    {x y : BlockVertexNode G} :
    (blockVertexGraph G).Reachable x y ↔
      blockVertexComponent G x = blockVertexComponent G y := by
  refine ⟨Reachable.blockVertexComponent_eq, fun h ↦ ?_⟩
  obtain ⟨a, hxa, hx⟩ := exists_blockVertexGraph_reachable_inl G x
  obtain ⟨b, hyb, hy⟩ := exists_blockVertexGraph_reachable_inl G y
  have hab : G.Reachable a b := ConnectedComponent.exact (hx.symm.trans (h.trans hy))
  exact hxa.trans ((Reachable.blockVertexGraph_reachable_inl_inl hab).trans hyb.symm)

/-- **Connected components of $T(G)$ and $G$** (Section 2, lines 106–107):
The connected components of `blockVertexGraph G` are in canonical bijection with the connected
components of `G`. -/
noncomputable def blockVertexComponentEquiv [Finite V] (G : SimpleGraph V) :
    (blockVertexGraph G).ConnectedComponent ≃ G.ConnectedComponent :=
  Equiv.ofBijective
    (ConnectedComponent.lift (blockVertexComponent G) fun _ _ p _ ↦
      Reachable.blockVertexComponent_eq p.reachable) <| by
    refine ⟨fun X Y ↦ ConnectedComponent.ind₂ (fun x y h ↦ ?_) X Y,
      fun X ↦ X.ind fun v ↦ ⟨(blockVertexGraph G).connectedComponentMk (.inl v), rfl⟩⟩
    exact ConnectedComponent.sound (blockVertexGraph_reachable_iff.mpr h)

@[simp]
theorem blockVertexComponentEquiv_connectedComponentMk [Finite V] (G : SimpleGraph V)
    (x : BlockVertexNode G) :
    blockVertexComponentEquiv G ((blockVertexGraph G).connectedComponentMk x) =
      blockVertexComponent G x := rfl

@[simp]
theorem blockVertexComponentEquiv_symm_connectedComponentMk [Finite V] (G : SimpleGraph V)
    (v : V) :
    (blockVertexComponentEquiv G).symm (G.connectedComponentMk v) =
      (blockVertexGraph G).connectedComponentMk (.inl v) := by
  rw [Equiv.symm_apply_eq, blockVertexComponentEquiv_connectedComponentMk,
    blockVertexComponent_inl]

/-- The block-vertex forest $T(G)$ has the same number of connected components as $G$
(Section 2, lines 106–107). -/
theorem natCard_connectedComponent_blockVertexGraph [Finite V] (G : SimpleGraph V) :
    Nat.card (blockVertexGraph G).ConnectedComponent = Nat.card G.ConnectedComponent :=
  Nat.card_congr (blockVertexComponentEquiv G)

/-- For a finite vertex type, `blockVertexGraph G` is connected iff `G` is connected. -/
theorem blockVertexGraph_connected_iff [Finite V] (G : SimpleGraph V) :
    (blockVertexGraph G).Connected ↔ G.Connected := by
  rw [← card_connectedComponent_eq_one_iff, ← card_connectedComponent_eq_one_iff,
    natCard_connectedComponent_blockVertexGraph]

/-- For a finite vertex type, `blockVertexGraph G` is a tree iff `G` is connected
(Section 2, line 106). -/
theorem blockVertexGraph_isTree_iff [Finite V] (G : SimpleGraph V) :
    (blockVertexGraph G).IsTree ↔ G.Connected := by
  rw [isTree_iff, blockVertexGraph_connected_iff, and_iff_left (blockVertexGraph_isAcyclic G)]

/-! ### 3. Edge Count of $T(G)$, Equation (2), and Equation (3) -/

/-- Map sending a pair `(B, v)` with `B ∈ blocksFinset G` and `v ∈ B` to the corresponding edge
`s(.inl v, .inr B)` of `blockVertexGraph G` (Section 2, line 108). -/
noncomputable def sigmaBlockVertexToEdge [Fintype V] (G : SimpleGraph V)
    (p : Σ B : {B : Finset V // B ∈ blocksFinset G}, {v : V // v ∈ B.1}) :
    (blockVertexGraph G).edgeSet :=
  ⟨s(.inl p.2.1, .inr (blocksFinsetEquivBlockVertex G p.1)), p.2.2⟩

theorem sigmaBlockVertexToEdge_bijective [Fintype V] (G : SimpleGraph V) :
    Function.Bijective (sigmaBlockVertexToEdge G) := by
  refine ⟨fun ⟨B₁, ⟨v₁, hv₁⟩⟩ ⟨B₂, ⟨v₂, hv₂⟩⟩ h ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · have hsym : s((.inl v₁ : BlockVertexNode G), .inr (blocksFinsetEquivBlockVertex G B₁)) =
        s(.inl v₂, .inr (blocksFinsetEquivBlockVertex G B₂)) := Subtype.ext_iff.mp h
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨hv, hB⟩ | ⟨h1, _⟩
    · have hv_eq : v₁ = v₂ := Sum.inl.inj hv
      have hB_eq : B₁ = B₂ := (blocksFinsetEquivBlockVertex G).injective (Sum.inr.inj hB)
      subst hB_eq hv_eq
      rfl
    · nomatch h1
  · induction e using Sym2.ind with
    | h x y =>
      rcases x with v | B <;> rcases y with w | C
      · simp [SimpleGraph.mem_edgeSet] at he
      · let B' := (blocksFinsetEquivBlockVertex G).symm C
        have hBC : blocksFinsetEquivBlockVertex G B' = C :=
          (blocksFinsetEquivBlockVertex G).apply_symm_apply C
        have hv : v ∈ B'.1 := by
          have : v ∈ (C : Set V) := he
          rwa [← hBC] at this
        refine ⟨⟨B', ⟨v, hv⟩⟩, Subtype.ext ?_⟩
        simp [sigmaBlockVertexToEdge, hBC]
      · let B' := (blocksFinsetEquivBlockVertex G).symm B
        have hBB : blocksFinsetEquivBlockVertex G B' = B :=
          (blocksFinsetEquivBlockVertex G).apply_symm_apply B
        have hw : w ∈ B'.1 := by
          have : w ∈ (B : Set V) := he
          rwa [← hBB] at this
        refine ⟨⟨B', ⟨w, hw⟩⟩, Subtype.ext ?_⟩
        simp [sigmaBlockVertexToEdge, hBB, Sym2.eq_swap]
      · simp [SimpleGraph.mem_edgeSet] at he

/-- Explicit equivalence between the edge set of `blockVertexGraph G` and the sigma type of pairs
`(B, v)` with `B ∈ blocksFinset G` and `v ∈ B` (Section 2, line 108). -/
noncomputable def blockVertexEdgeEquivSigma [Fintype V] (G : SimpleGraph V) :
    (blockVertexGraph G).edgeSet ≃
      Σ B : {B : Finset V // B ∈ blocksFinset G}, {v : V // v ∈ B.1} :=
  (Equiv.ofBijective (sigmaBlockVertexToEdge G) (sigmaBlockVertexToEdge_bijective G)).symm

/-- The number of edges of `blockVertexGraph G` equals $\sum_{B \in \mathcal{B}(G)} |B|$
(Section 2, lines 108–110). -/
theorem ncard_edgeSet_blockVertexGraph [Fintype V] (G : SimpleGraph V) :
    (blockVertexGraph G).edgeSet.ncard = ∑ B ∈ blocksFinset G, B.card := by
  classical
  rw [← Nat.card_coe_set_eq, Nat.card_congr (blockVertexEdgeEquivSigma G),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hcard : ∀ B : {B : Finset V // B ∈ blocksFinset G},
      Fintype.card {v : V // v ∈ B.1} = B.1.card := fun B ↦ Fintype.card_coe B.1
  simp_rw [hcard]
  exact Finset.sum_coe_sort (blocksFinset G) Finset.card

/-- The number of vertices of `blockVertexGraph G` is $n + |\mathcal{B}(G)|$
(Section 2, line 107). -/
theorem natCard_blockVertexNode [Fintype V] (G : SimpleGraph V) :
    Nat.card (BlockVertexNode G) = Fintype.card V + (blocksFinset G).card := by
  classical
  have e : BlockVertexNode G ≃ V ⊕ {B : Finset V // B ∈ blocksFinset G} :=
    Equiv.sumCongr (Equiv.refl V) (blocksFinsetEquivBlockVertex G).symm
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_coe]

/-- **Equation (2) (Additive Form, Section 2, lines 109–111)**:
$$\sum_{B \in \mathcal{B}(G)} |B| + c = n + |\mathcal{B}(G)|,$$
where $n = |V(G)|$ and $c$ is the number of connected components of $G$. -/
theorem eqn1_sum_card_blocks_add_components [Fintype V] (G : SimpleGraph V) :
    (∑ B ∈ blocksFinset G, B.card) + Nat.card G.ConnectedComponent =
      Fintype.card V + (blocksFinset G).card := by
  have h := (blockVertexGraph_isAcyclic G).ncard_edgeSet_add_card_connectedComponent
  rwa [ncard_edgeSet_blockVertexGraph, natCard_connectedComponent_blockVertexGraph,
    natCard_blockVertexNode] at h

/-- **Equation (2) (`\label{eqn1}`, Section 2, lines 109–111)**:
$$\sum_{B \in \mathcal{B}(G)} |B| = n + |\mathcal{B}(G)| - c.$$ -/
theorem eqn1_sum_card_blocks [Fintype V] (G : SimpleGraph V) :
    ∑ B ∈ blocksFinset G, B.card =
      Fintype.card V + (blocksFinset G).card - Nat.card G.ConnectedComponent := by
  have h := eqn1_sum_card_blocks_add_components G
  omega

/-- When `G` has no isolated vertices, every block `B ∈ blocksFinset G` has at least two vertices
(Section 2, lines 101 and 112). -/
theorem two_le_card_of_mem_blocksFinset [Fintype V] {G : SimpleGraph V}
    (hno_iso : ∀ v : V, ¬ G.IsIsolated v) {B : Finset V} (hB : B ∈ blocksFinset G) :
    2 ≤ B.card := by
  have hB_block : G.IsBlock (B : Set V) := mem_blocksFinset_iff.mp hB
  obtain ⟨v, hv⟩ := hB_block.nonempty
  have hnt : (B : Set V).Nontrivial := hB_block.nontrivial_of_not_isIsolated hv (hno_iso v)
  exact Finset.one_lt_card_iff_nontrivial.mpr hnt

/-- When `G` has no isolated vertices, $2 |\mathcal{B}(G)| \le \sum_{B \in \mathcal{B}(G)} |B|$
(Section 2, line 112). -/
theorem two_mul_card_blocks_le_sum_card_blocks [Fintype V] (G : SimpleGraph V)
    (hno_iso : ∀ v : V, ¬ G.IsIsolated v) :
    2 * (blocksFinset G).card ≤ ∑ B ∈ blocksFinset G, B.card := by
  have hle : ∑ _B ∈ blocksFinset G, 2 ≤ ∑ B ∈ blocksFinset G, B.card :=
    Finset.sum_le_sum fun B hB ↦ two_le_card_of_mem_blocksFinset hno_iso hB
  simpa [Nat.mul_comm] using hle

/-- When `G` has no isolated vertices, $|\mathcal{B}(G)| \le n - c$ (Section 2, line 112). -/
theorem card_blocks_le_card_sub_components [Fintype V] (G : SimpleGraph V)
    (hno_iso : ∀ v : V, ¬ G.IsIsolated v) :
    (blocksFinset G).card ≤ Fintype.card V - Nat.card G.ConnectedComponent := by
  have h1 := two_mul_card_blocks_le_sum_card_blocks G hno_iso
  have h2 := eqn1_sum_card_blocks_add_components G
  omega

/-- **Equation (3) (`\label{eqn2}`, Section 2, lines 114–116)**:
When $G$ has no isolated vertices,
$$\sum_{B \in \mathcal{B}(G)} |B| \le 2(n - c).$$ -/
theorem eqn2_sum_card_blocks_le [Fintype V] (G : SimpleGraph V)
    (hno_iso : ∀ v : V, ¬ G.IsIsolated v) :
    ∑ B ∈ blocksFinset G, B.card ≤ 2 * (Fintype.card V - Nat.card G.ConnectedComponent) := by
  have h1 := eqn1_sum_card_blocks_add_components G
  have h2 := card_blocks_le_card_sub_components G hno_iso
  omega

/-! ### 4. Concrete Block-Graph Examples (Section 1.1 line 83 & Section 2 Figure 1) -/

/-- Helper predicate: two distinct vertices `u ≠ v` both lie in a given finite set `B`. -/
def inClique {α : Type*} (B : Finset α) (u v : α) : Prop :=
  u ≠ v ∧ u ∈ B ∧ v ∈ B

instance instDecidableInClique {α : Type*} [DecidableEq α] (B : Finset α) (u v : α) :
    Decidable (inClique B u v) := by
  unfold inClique
  infer_instance

theorem inClique_symm {α : Type*} (B : Finset α) {u v : α}
    (h : inClique B u v) : inClique B v u :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

theorem inClique_irrefl {α : Type*} (B : Finset α) (u : α) :
    ¬ inClique B u u :=
  fun h ↦ h.1 rfl

/-- If `x` is the only neighbor of `U` outside `U`, then any walk starting in `U` that avoids `x`
remains in `U`. -/
private theorem mem_of_walk_not_mem_support {G : SimpleGraph V} {U : Finset V} {x : V}
    (hsep : ∀ u ∈ U, ∀ w : V, G.Adj u w → w ∈ U ∨ w = x)
    {a z : V} (ha : a ∈ U) (p : G.Walk a z) (hp : ∀ y ∈ p.support, y ≠ x) :
    z ∈ U := by
  induction p with
  | nil => exact ha
  | @cons u v w hadj q ih =>
    have hv_ne : v ≠ x := hp v (List.mem_cons_of_mem u q.start_mem_support)
    have hv : v ∈ U := (hsep u ha v hadj).resolve_right hv_ne
    exact ih hv (fun y hy ↦ hp y (List.mem_cons_of_mem u hy))

/-- Every nonempty clique `C` of `G` induces a connected subgraph without cut vertices. -/
theorem connected_and_not_isCutVertex_of_isClique {G : SimpleGraph V} {C : Set V}
    (hne : C.Nonempty) (hcl : G.IsClique C) :
    (G.induce C).Connected ∧ ∀ v, ¬ (G.induce C).IsCutVertex v := by
  have : Nonempty C := hne.to_subtype
  refine ⟨⟨fun u v ↦ ?_⟩, SimpleGraph.not_isCutVertex_induce_of_exists_walk
    fun x hx a ha b hb hax hbx ↦ ?_⟩
  · by_cases huv : u = v
    · exact huv ▸ Reachable.rfl
    · exact Adj.reachable (hcl u.2 v.2 (Subtype.coe_ne_coe.mpr huv))
  · by_cases hab : a = b
    · subst hab; refine ⟨Walk.nil, fun y hy ↦ ?_⟩
      rw [Walk.support_nil, List.mem_singleton] at hy; exact hy ▸ ⟨ha, hax⟩
    · refine ⟨(hcl ha hb hab).toWalk, fun y hy ↦ ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hy
      rcases hy with rfl | rfl
      · exact ⟨ha, hax⟩
      · exact ⟨hb, hbx⟩

/-- `U` and cut vertex `x` separate `a ∈ U` from `z ∉ U ∪ {x}` in `G`. -/
def IsCutSeparator (G : SimpleGraph V) (a z x : V) (U : Finset V) : Prop :=
  a ∈ U ∧ x ∉ U ∧ z ∉ U ∧ z ≠ x ∧ ∀ u ∈ U, ∀ w : V, G.Adj u w → w ∈ U ∨ w = x

instance instDecidableIsCutSeparator [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a z x : V) (U : Finset V) :
    Decidable (IsCutSeparator G a z x U) := by
  unfold IsCutSeparator; infer_instance

/-- Existence of a separator `U ∈ 𝓤` with cut vertex `x` separating `a` and `z`. -/
def HasCutSeparatorIn (G : SimpleGraph V) (𝓤 : Finset (Finset V)) (a z x : V) : Prop :=
  ∃ U ∈ 𝓤, IsCutSeparator G a z x U

instance instDecidableHasCutSeparatorIn [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (𝓤 : Finset (Finset V)) (a z x : V) :
    Decidable (HasCutSeparatorIn G 𝓤 a z x) := by
  unfold HasCutSeparatorIn; infer_instance

/-- Cut-vertex separation predicate with separator sets drawn from `𝓤`. -/
def HasCutSeparators (G : SimpleGraph V) (𝓤 : Finset (Finset V)) : Prop :=
  ∀ a z : V, a ≠ z → ¬ G.Adj a z → ∃ x : V, HasCutSeparatorIn G 𝓤 a z x

instance instDecidableHasCutSeparators [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (𝓤 : Finset (Finset V)) :
    Decidable (HasCutSeparators G 𝓤) := by
  unfold HasCutSeparators; infer_instance

/-- If every pair of distinct nonadjacent vertices of `G` is separated by a cut vertex, then
every biconnected set `C` is a clique. -/
theorem isClique_of_biconnected_of_hasCutSeparators {G : SimpleGraph V} {𝓤 : Finset (Finset V)}
    (hsep : HasCutSeparators G 𝓤)
    {C : Set V} (hconn : (G.induce C).Connected) (hcut : ∀ v, ¬ (G.induce C).IsCutVertex v) :
    G.IsClique C := by
  intro a ha z hz haz
  by_contra hnot
  obtain ⟨x, U, _, haU, hxU, hzU, hzx, hU⟩ := hsep a z haz hnot
  have hax : a ≠ x := fun h ↦ hxU (h ▸ haU)
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_forall_mem_support_mem_and_ne
    hconn hcut ha hz hax hzx
  exact hzU (mem_of_walk_not_mem_support hU haU p (fun y hy ↦ (hp y hy).2))

/-- If `HasCutSeparators G 𝓤` holds, then `G` is a block graph. -/
theorem isBlockGraph_of_hasCutSeparators {G : SimpleGraph V} {𝓤 : Finset (Finset V)}
    (hsep : HasCutSeparators G 𝓤) : G.IsBlockGraph :=
  fun _ hB ↦ isClique_of_biconnected_of_hasCutSeparators hsep hB.connected hB.not_isCutVertex

/-- Predicate certifying that `𝓕` is the complete family of maximal cliques of `G`. -/
def IsMaximalCliqueCover (G : SimpleGraph V) (𝓕 : Finset (Finset V)) : Prop :=
  (∀ M ∈ 𝓕, M.Nonempty ∧ (∀ u ∈ M, ∀ v ∈ M, u ≠ v → G.Adj u v) ∧
    (∀ w : V, (∀ u ∈ M, u ≠ w → G.Adj u w) → w ∈ M)) ∧
  (∀ u : V, (∃ v : V, G.Adj u v) ∧
    ∀ v : V, G.Adj u v → ∃ M ∈ 𝓕, ∀ w : V, (w = u ∨ w = v ∨ (G.Adj u w ∧ G.Adj v w)) → w ∈ M)

instance instDecidableIsMaximalCliqueCover [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (𝓕 : Finset (Finset V)) :
    Decidable (IsMaximalCliqueCover G 𝓕) := by
  unfold IsMaximalCliqueCover; infer_instance

/-- Under `HasCutSeparators G 𝓤` and `IsMaximalCliqueCover G 𝓕`, `blocksFinset G = 𝓕`. -/
theorem blocksFinset_eq_of_hasCutSeparators [Fintype V] {G : SimpleGraph V}
    {𝓤 𝓕 : Finset (Finset V)} (hsep : HasCutSeparators G 𝓤)
    (hcov : IsMaximalCliqueCover G 𝓕) :
    blocksFinset G = 𝓕 := by
  ext B
  rw [mem_blocksFinset_iff]
  constructor
  · intro hB
    have hcl : G.IsClique (B : Set V) := isBlockGraph_of_hasCutSeparators hsep hB
    have hmax : ∀ w : V, (∀ u ∈ B, u ≠ w → G.Adj u w) → w ∈ B := fun w hw ↦ by
      have hC_cl : G.IsClique (insert w (B : Set V)) := by
        intro a ha b hb hab
        rcases Set.mem_insert_iff.mp ha with rfl | haB <;>
          rcases Set.mem_insert_iff.mp hb with rfl | hbB
        · exact (hab rfl).elim
        · exact (hw b hbB hab.symm).symm
        · exact hw a haB hab
        · exact hcl haB hbB hab
      obtain ⟨hconn, hcut⟩ :=
        connected_and_not_isCutVertex_of_isClique (Set.insert_nonempty w _) hC_cl
      have hEq := hB.eq_of_subset hconn hcut (Set.subset_insert w (B : Set V))
      have hw_mem : w ∈ (B : Set V) := hEq.symm ▸ Set.mem_insert w (B : Set V)
      exact hw_mem
    obtain ⟨u, huB⟩ := Finset.coe_nonempty.mp hB.nonempty
    obtain ⟨⟨v₀, huv₀⟩, hM_ex⟩ := hcov.2 u
    have hv_ex : ∃ v ∈ B, u ≠ v := by
      by_contra hno
      have hno' : ∀ x ∈ B, u = x := fun x hxB ↦ by_contra fun hne ↦ hno ⟨x, hxB, hne⟩
      have hv₀B : v₀ ∈ B := hmax v₀ (fun x hxB _ ↦ (hno' x hxB) ▸ huv₀)
      exact huv₀.ne (hno' v₀ hv₀B)
    obtain ⟨v, hvB, huv⟩ := hv_ex
    obtain ⟨M, hM_in, hM_sub⟩ := hM_ex v (hcl huB hvB huv)
    have hBM : B ⊆ M := fun w hwB ↦ by
      by_cases hwu : w = u
      · exact hM_sub w (Or.inl hwu)
      · by_cases hwv : w = v
        · exact hM_sub w (Or.inr (Or.inl hwv))
        · exact hM_sub w (Or.inr (Or.inr ⟨hcl huB hwB (Ne.symm hwu), hcl hvB hwB (Ne.symm hwv)⟩))
    have hM_cl := (hcov.1 M hM_in).2.1
    have hMB : M ⊆ B := fun w hwM ↦ hmax w (fun x hxB hxw ↦ hM_cl x (hBM hxB) w hwM hxw)
    exact (Finset.Subset.antisymm hBM hMB) ▸ hM_in
  · intro hB_in
    obtain ⟨hne, hcl_fin, hmax⟩ := hcov.1 B hB_in
    have hcl : G.IsClique (B : Set V) := fun u hu v hv huv ↦ hcl_fin u hu v hv huv
    obtain ⟨hconn, hcut⟩ :=
      connected_and_not_isCutVertex_of_isClique (Finset.coe_nonempty.mpr hne) hcl
    rw [SimpleGraph.isBlock_iff]
    refine ⟨hconn, hcut, fun C hC_conn hC_cut hBC ↦ ?_⟩
    have hC_cl : G.IsClique C :=
      isClique_of_biconnected_of_hasCutSeparators hsep hC_conn hC_cut
    exact Set.Subset.antisymm hBC fun w hwC ↦
      hmax w (fun u huB huw ↦ hC_cl (hBC huB) hwC huw)

/-- The **three-triangles block graph** on `Fin 7` (Section 1.1, line 83), consisting of three
triangles `{0, 1, 2}`, `{0, 3, 4}`, and `{0, 5, 6}` sharing only the central cut vertex `0`. -/
def threeTrianglesGraph : SimpleGraph (Fin 7) where
  Adj u v :=
    inClique {0, 1, 2} u v ∨ inClique {0, 3, 4} u v ∨ inClique {0, 5, 6} u v
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | h | h
    · exact Or.inl (inClique_symm _ h)
    · exact Or.inr (Or.inl (inClique_symm _ h))
    · exact Or.inr (Or.inr (inClique_symm _ h))⟩
  loopless := ⟨fun u h ↦ by
    rcases h with h | h | h <;> exact inClique_irrefl _ u h⟩

instance instDecidableRelThreeTrianglesGraphAdj : DecidableRel threeTrianglesGraph.Adj := by
  intro u v; unfold threeTrianglesGraph; infer_instance

/-- The three-triangles graph has $9$ edges (three edge-disjoint triangles). -/
theorem threeTrianglesGraph_edgeFinset_card :
    threeTrianglesGraph.edgeFinset.card = 9 := by decide

/-- The three-triangles graph is not claw-free: the central vertex `0` and its neighbors `{1, 3, 5}`
(one from each triangle) induce a claw $K_{1,3}$ (Section 1.1, line 83). -/
theorem not_isClawFree_threeTrianglesGraph :
    ¬ threeTrianglesGraph.IsClawFree := by
  intro hcf
  have hsub : (({1, 3, 5} : Finset (Fin 7)) : Set (Fin 7)) ⊆
      threeTrianglesGraph.neighborSet 0 := by
    intro x hx; fin_cases x <;> revert hx <;> decide
  have hind : threeTrianglesGraph.IsNIndepSet 3 ({1, 3, 5} : Finset (Fin 7)) := by
    refine ⟨?_, by decide⟩
    intro x hx y hy hxy; fin_cases x <;> fin_cases y <;> revert hx hy hxy <;> decide
  exact hcf 0 hsub hind

private theorem threeTrianglesGraph_hasCutSeparators :
    HasCutSeparators threeTrianglesGraph {{1, 2}, {3, 4}, {5, 6}} := by
  decide

/-- `threeTrianglesGraph` is a block graph (Section 1.1, line 83). -/
theorem isBlockGraph_threeTrianglesGraph : threeTrianglesGraph.IsBlockGraph :=
  isBlockGraph_of_hasCutSeparators threeTrianglesGraph_hasCutSeparators

/-- The blocks of `threeTrianglesGraph` are the three triangles `{0, 1, 2}`, `{0, 3, 4}`, and
`{0, 5, 6}` (Section 1.1, line 83). -/
theorem blocksFinset_threeTrianglesGraph :
    blocksFinset threeTrianglesGraph = {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}} :=
  blocksFinset_eq_of_hasCutSeparators threeTrianglesGraph_hasCutSeparators (by decide)

/-- The example block graph $G$ from **Figure 1** (`\label{fig:tree}`, Section 2, lines 119–175) on
9 vertices (`Fin 9`, corresponding to $1, \dots, 9$), with four clique blocks:
$B_1 = \{0, 1, 2\}$, $B_2 = \{2, 3, 4, 5\}$, $B_3 = \{5, 6\}$, and $B_4 = \{4, 7, 8\}$. -/
def fig1Graph : SimpleGraph (Fin 9) where
  Adj u v :=
    inClique {0, 1, 2} u v ∨ inClique {2, 3, 4, 5} u v ∨
    inClique {5, 6} u v ∨ inClique {4, 7, 8} u v
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | h | h | h
    · exact Or.inl (inClique_symm _ h)
    · exact Or.inr (Or.inl (inClique_symm _ h))
    · exact Or.inr (Or.inr (Or.inl (inClique_symm _ h)))
    · exact Or.inr (Or.inr (Or.inr (inClique_symm _ h)))⟩
  loopless := ⟨fun u h ↦ by
    rcases h with h | h | h | h <;> exact inClique_irrefl _ u h⟩

instance instDecidableRelFig1GraphAdj : DecidableRel fig1Graph.Adj := by
  intro u v; unfold fig1Graph; infer_instance

/-- The block graph in Figure 1 has $\binom{3}{2} + \binom{4}{2} + \binom{2}{2} + \binom{3}{2} =
3 + 6 + 1 + 3 = 13$ edges. -/
theorem fig1Graph_edgeFinset_card : fig1Graph.edgeFinset.card = 13 := by decide

private theorem fig1Graph_hasCutSeparators :
    HasCutSeparators fig1Graph
      {{0, 1}, {3, 4, 5, 6, 7, 8}, {6}, {7, 8}, {0, 1, 2, 3, 5, 6}, {0, 1, 2, 3, 4, 7, 8}} := by
  decide

/-- `fig1Graph` is a block graph (Section 2, Figure 1 `\label{fig:tree}`). -/
theorem isBlockGraph_fig1Graph : fig1Graph.IsBlockGraph :=
  isBlockGraph_of_hasCutSeparators fig1Graph_hasCutSeparators

/-- The blocks of `fig1Graph` are $B_1 = \{0, 1, 2\}$, $B_2 = \{2, 3, 4, 5\}$, $B_3 = \{5, 6\}$, and
$B_4 = \{4, 7, 8\}$ (Section 2, Figure 1 `\label{fig:tree}`). -/
theorem blocksFinset_fig1Graph :
    blocksFinset fig1Graph = {{0, 1, 2}, {2, 3, 4, 5}, {5, 6}, {4, 7, 8}} :=
  blocksFinset_eq_of_hasCutSeparators fig1Graph_hasCutSeparators (by decide)

/-- `fig1Graph` is connected (Section 2, Figure 1 `\label{fig:tree}`). -/
theorem fig1Graph_connected : fig1Graph.Connected := by
  have h2 : fig1Graph.Reachable 0 2 := Adj.reachable (by decide)
  have h4 : fig1Graph.Reachable 0 4 := h2.trans (Adj.reachable (by decide))
  have h5 : fig1Graph.Reachable 0 5 := h2.trans (Adj.reachable (by decide))
  have h0 : ∀ v : Fin 9, fig1Graph.Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact Reachable.rfl
    · exact Adj.reachable (by decide)
    · exact h2
    · exact h2.trans (Adj.reachable (by decide))
    · exact h4
    · exact h5
    · exact h5.trans (Adj.reachable (by decide))
    · exact h4.trans (Adj.reachable (by decide))
    · exact h4.trans (Adj.reachable (by decide))
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

/-- The block-vertex incidence graph $T(\text{fig1Graph})$ of Figure 1 is a tree
(Section 2, Figure 1 `\label{fig:tree}`, lines 119–175). -/
theorem isTree_blockVertexGraph_fig1Graph : (blockVertexGraph fig1Graph).IsTree :=
  (blockVertexGraph_isTree_iff fig1Graph).mpr fig1Graph_connected

end Papers.arxiv_2610_20510
