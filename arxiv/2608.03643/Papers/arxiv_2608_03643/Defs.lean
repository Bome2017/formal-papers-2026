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

public import PaperLib.Combinatorics.EdgeConnectivity.Mader
public import PaperLib.Combinatorics.EdgeConnectivity.SpanningTreePacking
public import PaperLib.Combinatorics.Network.GlobalMinCut
public import PaperLib.Combinatorics.SimpleGraph.EssentialCycle
public import PaperLib.Combinatorics.SimpleGraph.RemovableTree
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Preservation

/-!
# Core Definitions for Removable Trees and Matchings (`arXiv:2608.03643v1`)

This module formalizes the core definitions and basic structural lemmas from Clay and Jordán,
*Removable trees and matchings in $k$-connected and $k$-edge-connected graphs*
(`arXiv:2608.03643v1`), on canonical `SimpleGraph` carriers:

1. **Vertex-to-set and vertex-set cut degrees** (`setDegree`, `cutDegree`) and the
   submodular inequality (Equation (6), ).
2. **Vertex orderings, prefixes, back-degrees, and maximum adjacency (MA) orderings**
   (Section 2, Equation (2), ).
3. **Forest of an ordering, iterated ordering forests, and sparse subgraphs $G_w = (V, E_w)$**
   (Section 2).
4. **Maximal forests, local $k$-(edge-)connectivity certificates, minimally $k$-(edge-)connected
   graphs, edge-set matchings, and Conjecture 6.1**.
-/

public section

namespace Papers.arxiv_2608_03643

open Finset SimpleGraph

abbrev _root_.SimpleGraph.Copy.edgeSet {V W : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H.Copy G) : Set (Sym2 V) :=
  PaperLib.SimpleGraph.Copy.edgeSet f

variable {V W : Type*}

/-! ### 1. Vertex-to-Set Degree, Set Cut Degree, and Submodularity -/

/-- The number of edges $d_G(v, X)$ from a vertex $v \in V$ to a vertex subset $X \subseteq V$
in a simple graph $G$ (Section 2, p. 3). -/
def setDegree [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (X : Finset V) : ℕ :=
  #(G.neighborFinset v ∩ X)

/-- Unfolding lemma for `setDegree`. -/
theorem setDegree_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (X : Finset V) :
    setDegree G v X = #(G.neighborFinset v ∩ X) := by
  rfl

@[simp]
theorem setDegree_empty [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    setDegree G v ∅ = 0 := by
  simp [setDegree]

@[simp]
theorem setDegree_univ [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    setDegree G v Finset.univ = G.degree v := by
  simp [setDegree, card_neighborFinset_eq_degree]

theorem setDegree_le_card [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (X : Finset V) :
    setDegree G v X ≤ #X :=
  Finset.card_le_card Finset.inter_subset_right

theorem setDegree_le_degree [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (X : Finset V) :
    setDegree G v X ≤ G.degree v := by
  rw [← card_neighborFinset_eq_degree]
  exact Finset.card_le_card Finset.inter_subset_left

theorem setDegree_mono_set [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) {X Y : Finset V} (hXY : X ⊆ Y) :
    setDegree G v X ≤ setDegree G v Y :=
  Finset.card_le_card (Finset.inter_subset_inter_left hXY)

theorem setDegree_add_setDegree_disjoint [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) {X Y : Finset V} (hdisj : Disjoint X Y) :
    setDegree G v (X ∪ Y) = setDegree G v X + setDegree G v Y := by
  rw [setDegree, setDegree, setDegree, Finset.inter_union_distrib_left,
    Finset.card_union_of_disjoint (hdisj.mono inf_le_right inf_le_right)]

theorem setDegree_add_setDegree_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (X : Finset V) :
    setDegree G v X + setDegree G v Xᶜ = G.degree v := by
  rw [← setDegree_add_setDegree_disjoint G v disjoint_compl_right, union_compl, setDegree_univ]

/-- The degree $d_G(X)$ of a vertex set $X \subseteq V$ in $G$, defined as the number of edges
between $X$ and $V \setminus X$ (Section 4, p. 8). -/
def cutDegree [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) : ℕ :=
  #(G.edgeBoundaryFinset X)

/-- Unfolding lemma for `cutDegree`. -/
theorem cutDegree_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) :
    cutDegree G X = #(G.edgeBoundaryFinset X) := by
  rfl

@[simp]
theorem cutDegree_empty [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    cutDegree G ∅ = 0 := by
  simp [cutDegree]

@[simp]
theorem cutDegree_univ [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    cutDegree G Finset.univ = 0 := by
  simp [cutDegree]

@[simp]
theorem cutDegree_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) :
    cutDegree G Xᶜ = cutDegree G X := by
  simp [cutDegree, edgeBoundaryFinset_compl]

theorem cutDegree_eq_sum_setDegree_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) :
    cutDegree G X = ∑ v ∈ X, setDegree G v Xᶜ := by
  rw [cutDegree, card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [setDegree, Finset.sdiff_eq_inter_compl]

@[simp]
theorem cutDegree_singleton [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    cutDegree G {v} = G.degree v := by
  rw [cutDegree_eq_sum_setDegree_compl, sum_singleton, setDegree]
  have h : G.neighborFinset v ∩ ({v} : Finset V)ᶜ = G.neighborFinset v := by
    ext u
    simp only [mem_inter, mem_neighborFinset, mem_compl, mem_singleton, and_iff_left_iff_imp]
    exact fun huv hEq ↦ G.loopless.irrefl v (hEq ▸ huv)
  rw [h, card_neighborFinset_eq_degree]

theorem cutDegree_eq_pairCutCapacity [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) :
    cutDegree G X = TauCeti.pairCutCapacity G.unitPairCapacity X := by
  classical
  have hfilter : G.edgeBoundaryFinset X =
      Finset.univ.filter (· ∈ G.edgeBoundaryFinset X) := by
    ext p; simp
  rw [cutDegree, hfilter, TauCeti.pairCutCapacity_def, Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hc : p.Crosses (X : Set V) <;> by_cases hm : p ∈ G.edgeSet
  · have hmem : p ∈ G.edgeBoundaryFinset X := G.mem_edgeBoundaryFinset_iff.mpr ⟨hm, hc⟩
    simp [hc, hmem, G.unitPairCapacity_of_mem hm]
  · have hmem : p ∉ G.edgeBoundaryFinset X := fun h ↦ hm (G.mem_edgeBoundaryFinset_iff.mp h).1
    simp [hc, hmem, G.unitPairCapacity_of_notMem hm]
  · have hmem : p ∉ G.edgeBoundaryFinset X := fun h ↦ hc (G.mem_edgeBoundaryFinset_iff.mp h).2
    simp [hc, hmem]
  · have hmem : p ∉ G.edgeBoundaryFinset X := fun h ↦ hc (G.mem_edgeBoundaryFinset_iff.mp h).2
    simp [hc, hmem]

/-- **Submodular inequality for `cutDegree`** (Equation (6), , Section 4, p. 8):
for all vertex subsets $X, Y \subseteq V$,
$d_G(X \cap Y) + d_G(X \cup Y) \le d_G(X) + d_G(Y)$. -/
theorem cutDegree_inter_add_cutDegree_union_le [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y : Finset V) :
    cutDegree G (X ∩ Y) + cutDegree G (X ∪ Y) ≤ cutDegree G X + cutDegree G Y := by
  simp only [cutDegree_eq_pairCutCapacity]
  rw [add_comm (TauCeti.pairCutCapacity _ (X ∩ Y))]
  exact (TauCeti.isSubmodular_pairCutCapacity G.unitPairCapacity
    (fun _ _ _ ↦ Nat.zero_le _)).apply X Y

/-- Characterization of $k$-edge-connectivity via `cutDegree`: a finite graph $G$ is
$k$-edge-connected iff $d_G(X) \ge k$ for every nonempty proper subset $X \subsetneq V$. -/
theorem isEdgeConnected_iff_forall_cutDegree [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} :
    G.IsEdgeConnected k ↔ ∀ X : Finset V, X.Nonempty → Xᶜ.Nonempty → k ≤ cutDegree G X :=
  G.isEdgeConnected_iff_forall_card_edgeBoundaryFinset

/-! ### 2. Vertex Orderings, Prefixes, Back-Degrees, and MA Orderings -/

/-- The prefix vertex set $V_m = \{v_0, \ldots, v_{m-1}\}$ of the first $m$ vertices of an
ordering `v : Fin n ≃ V` (Section 2, p. 3). -/
def prefixFinset {n : ℕ} (v : Fin n ≃ V) (m : ℕ) : Finset V :=
  TauCeti.orderingPrefix v m

/-- Unfolding lemma for `prefixFinset`. -/
theorem prefixFinset_def {n : ℕ} (v : Fin n ≃ V) (m : ℕ) :
    prefixFinset v m = (Finset.univ.filter fun i : Fin n ↦ i.val < m).map v.toEmbedding := by
  rfl

@[simp]
theorem mem_prefixFinset_iff {n : ℕ} (v : Fin n ≃ V) {m : ℕ} {x : V} :
    x ∈ prefixFinset v m ↔ (v.symm x).val < m :=
  TauCeti.mem_orderingPrefix_iff v

@[simp]
theorem prefixFinset_zero {n : ℕ} (v : Fin n ≃ V) :
    prefixFinset v 0 = ∅ :=
  TauCeti.orderingPrefix_zero v

@[simp]
theorem card_prefixFinset {n : ℕ} (v : Fin n ≃ V) {m : ℕ} (hm : m ≤ n) :
    #(prefixFinset v m) = m := by
  rw [prefixFinset_def, card_map]
  have h : (Finset.univ.filter fun i : Fin n ↦ i.val < m) =
      (Finset.range m).attach.map
        ⟨fun j ↦ ⟨j.1, lt_of_lt_of_le (mem_range.mp j.2) hm⟩,
          fun a b hEq ↦ Subtype.ext (Fin.ext_iff.mp hEq)⟩ := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map, mem_attach, Subtype.exists, mem_range]
    exact ⟨fun hi ↦ ⟨i.val, hi, rfl⟩, fun ⟨a, ha, hEq⟩ ↦ hEq ▸ ha⟩
  rw [h, card_map, card_attach, card_range]

/-- The back-degree $d_G^-(v_i) = d_G(v_i, V_{i-1})$ of the $i$-th vertex in an ordering
`v : Fin n ≃ V` (Section 2, p. 3). -/
def backDegree [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (v : Fin n ≃ V) (i : Fin n) : ℕ :=
  setDegree G (v i) (prefixFinset v i.val)

/-- Unfolding lemma for `backDegree`. -/
theorem backDegree_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (v : Fin n ≃ V) (i : Fin n) :
    backDegree G v i = setDegree G (v i) (prefixFinset v i.val) := by
  rfl

/-- An ordering `v : Fin n ≃ V` of the vertices of $G$ is a **maximum adjacency ordering**
(or **MA ordering**) if $d_G(v_i, V_{i-1}) \ge d_G(v_j, V_{i-1})$ for all $0 < i \le j < n$
(Section 2, Equation (2), ). -/
def IsMAOrdering [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (v : Fin n ≃ V) : Prop :=
  ∀ i j : Fin n, 0 < i.val → i ≤ j →
    setDegree G (v j) (prefixFinset v i.val) ≤ setDegree G (v i) (prefixFinset v i.val)

/-- Unfolding equivalence for `IsMAOrdering`. -/
@[simp]
theorem isMAOrdering_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} {v : Fin n ≃ V} :
    IsMAOrdering G v ↔ ∀ i j : Fin n, 0 < i.val → i ≤ j →
      setDegree G (v j) (prefixFinset v i.val) ≤ setDegree G (v i) (prefixFinset v i.val) :=
  Iff.rfl

/-! ### 3. Forest of an Ordering, Iterated Forests, and $G_w = (V, E_w)$ -/

/-- The **forest of the ordering** $F$ of a simple graph $G$ with respect to an ordering
`v : Fin n ≃ V`: consists of those edges that connect each vertex $v_i$ to its leftmost neighbor
in $G$ (if $v_i$ has at least one left neighbor) (Section 2, p. 4). -/
def orderingForest (G : SimpleGraph V) {n : ℕ} (v : Fin n ≃ V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧
    ((v.symm x < v.symm y ∧ ∀ k : Fin n, k < v.symm x → ¬ G.Adj (v k) y) ∨
     (v.symm y < v.symm x ∧ ∀ k : Fin n, k < v.symm y → ¬ G.Adj (v k) x))
  symm := ⟨fun _ _ ⟨hxy, h⟩ ↦ ⟨hxy.symm, h.symm⟩⟩
  loopless := ⟨fun x hx ↦ G.loopless.irrefl x hx.1⟩

/-- Adjacency characterization for `orderingForest`. -/
@[simp]
theorem orderingForest_adj (G : SimpleGraph V) {n : ℕ} (v : Fin n ≃ V) (x y : V) :
    (orderingForest G v).Adj x y ↔ G.Adj x y ∧
      ((v.symm x < v.symm y ∧ ∀ k : Fin n, k < v.symm x → ¬ G.Adj (v k) y) ∨
       (v.symm y < v.symm x ∧ ∀ k : Fin n, k < v.symm y → ¬ G.Adj (v k) x)) :=
  Iff.rfl

theorem orderingForest_le (G : SimpleGraph V) {n : ℕ} (v : Fin n ≃ V) :
    orderingForest G v ≤ G :=
  fun _ _ h ↦ h.1

/-- For indices $j < i$, $v_j$ and $v_i$ are adjacent in `orderingForest G v` if and only if
they are adjacent in $G$ and $v_j$ is the leftmost neighbor of $v_i$ in $G$. -/
theorem orderingForest_adj_of_lt (G : SimpleGraph V) {n : ℕ} (v : Fin n ≃ V)
    {i j : Fin n} (hji : j < i) :
    (orderingForest G v).Adj (v j) (v i) ↔
      G.Adj (v j) (v i) ∧ ∀ k : Fin n, k < j → ¬ G.Adj (v k) (v i) := by
  simp only [orderingForest_adj, Equiv.symm_apply_apply, hji, true_and, not_lt.mpr hji.le,
    false_and, or_false]

/-- The residual graph $G - \bigcup_{r=1}^w E(F_r)$ after peeling off the first $w$ iterated
forests of the ordering `v : Fin n ≃ V` (Section 2, p. 4). -/
def maResidualGraph (G : SimpleGraph V) {n : ℕ} (v : Fin n ≃ V) : ℕ → SimpleGraph V
  | 0 => G
  | w + 1 => maResidualGraph G v w \ orderingForest (maResidualGraph G v w) v

@[simp]
theorem maResidualGraph_zero (G : SimpleGraph V) {n : ℕ} (v : Fin n ≃ V) :
    maResidualGraph G v 0 = G := by
  rfl

theorem maResidualGraph_succ (G : SimpleGraph V) {n : ℕ} (v : Fin n ≃ V) (w : ℕ) :
    maResidualGraph G v (w + 1) =
      maResidualGraph G v w \ orderingForest (maResidualGraph G v w) v := by
  rfl

theorem maResidualGraph_le (G : SimpleGraph V) {n : ℕ} (v : Fin n ≃ V) (w : ℕ) :
    maResidualGraph G v w ≤ G := by
  induction w with
  | zero => exact le_rfl
  | succ w ih => exact sdiff_le.trans ih

/-- The $(r + 1)$-th iterated ordering forest $F_{r+1}$, defined as the forest of the ordering in
$G - \bigcup_{j=1}^r E(F_j)$ (Section 2, p. 4). -/
def iteratedOrderingForest (G : SimpleGraph V) {n : ℕ} (v : Fin n ≃ V) (r : ℕ) : SimpleGraph V :=
  orderingForest (maResidualGraph G v r) v

/-- Unfolding lemma for `iteratedOrderingForest`. -/
theorem iteratedOrderingForest_def (G : SimpleGraph V) {n : ℕ} (v : Fin n ≃ V) (r : ℕ) :
    iteratedOrderingForest G v r = orderingForest (maResidualGraph G v r) v := by
  rfl

@[simp]
theorem iteratedOrderingForest_zero (G : SimpleGraph V) {n : ℕ} (v : Fin n ≃ V) :
    iteratedOrderingForest G v 0 = orderingForest G v := by
  rfl

theorem iteratedOrderingForest_le (G : SimpleGraph V) {n : ℕ} (v : Fin n ≃ V) (r : ℕ) :
    iteratedOrderingForest G v r ≤ G :=
  (orderingForest_le _ v).trans (maResidualGraph_le G v r)

/-- The sparse spanning subgraph $G_w = (V, E_w)$ where $E_w = \bigcup_{r=1}^w E(F_r)$
(equivalently, the edges connecting each $v_i$ to its $\min\{w, d_G^-(v_i)\}$ leftmost neighbors
in $G$; Section 2, pp. 3–4). -/
def maSpanningSubgraph (G : SimpleGraph V) {n : ℕ} (v : Fin n ≃ V) : ℕ → SimpleGraph V
  | 0 => ⊥
  | w + 1 => maSpanningSubgraph G v w ⊔ iteratedOrderingForest G v w

@[simp]
theorem maSpanningSubgraph_zero (G : SimpleGraph V) {n : ℕ} (v : Fin n ≃ V) :
    maSpanningSubgraph G v 0 = ⊥ := by
  rfl

theorem maSpanningSubgraph_succ (G : SimpleGraph V) {n : ℕ} (v : Fin n ≃ V) (w : ℕ) :
    maSpanningSubgraph G v (w + 1) = maSpanningSubgraph G v w ⊔ iteratedOrderingForest G v w := by
  rfl

theorem maSpanningSubgraph_le (G : SimpleGraph V) {n : ℕ} (v : Fin n ≃ V) (w : ℕ) :
    maSpanningSubgraph G v w ≤ G := by
  induction w with
  | zero => exact bot_le
  | succ w ih => exact sup_le ih (iteratedOrderingForest_le G v w)

/-! ### 4. Maximal Forests, Local Connectivity Certificates, Minimality, Matchings, Conjecture -/

/-- A spanning subgraph $F \le G$ is a **maximal forest** in $G$ if $F$ is acyclic and has the
same connected components (reachability relation) as $G$ (Section 2, p. 4). -/
def IsMaximalForest (G F : SimpleGraph V) : Prop :=
  F ≤ G ∧ F.IsAcyclic ∧ ∀ u v : V, G.Reachable u v → F.Reachable u v

/-- Unfolding equivalence for `IsMaximalForest`. -/
@[simp]
theorem isMaximalForest_iff {G F : SimpleGraph V} :
    IsMaximalForest G F ↔ F ≤ G ∧ F.IsAcyclic ∧ ∀ u v : V, G.Reachable u v → F.Reachable u v :=
  Iff.rfl

/-- A spanning subgraph $H \le G$ is a **local $k$-connectivity certificate** of $G$ if
$\kappa_H(u, v) \ge \min\{\kappa_G(u, v), k\}$ for all $u, v \in V$, i.e., for every $l \le k$,
if $u$ and $v$ are $l$-vertex-reachable in $G$, then they are $l$-vertex-reachable in $H$
(Section 3, p. 8). -/
def IsLocalVertexConnCert (G H : SimpleGraph V) (k : ℕ) : Prop :=
  H ≤ G ∧ ∀ u v : V, ∀ l : ℕ, l ≤ k → G.IsVertexReachable l u v → H.IsVertexReachable l u v

/-- Unfolding equivalence for `IsLocalVertexConnCert`. -/
@[simp]
theorem isLocalVertexConnCert_iff {G H : SimpleGraph V} {k : ℕ} :
    IsLocalVertexConnCert G H k ↔
      H ≤ G ∧ ∀ u v : V, ∀ l : ℕ, l ≤ k → G.IsVertexReachable l u v → H.IsVertexReachable l u v :=
  Iff.rfl

/-- If $G$ is $k$-vertex-connected, then any local $k$-connectivity certificate $H$ of $G$ is a
$k$-vertex-connected spanning subgraph of $G$ (Section 3, p. 8). -/
theorem IsLocalVertexConnCert.isVertexConnected {G H : SimpleGraph V} {k : ℕ}
    (hcert : IsLocalVertexConnCert G H k) (hG : G.IsVertexConnected k) :
    H.IsVertexConnected k :=
  isVertexConnected_def.mpr
    ⟨hG.add_one_le_card, fun u v ↦ hcert.2 u v k le_rfl (hG.isVertexReachable u v)⟩

/-- A spanning subgraph $H \le G$ is a **local $k$-edge-connectivity certificate** of $G$ if
$\lambda_H(u, v) \ge \min\{\lambda_G(u, v), k\}$ for all $u, v \in V$, i.e., for every $l \le k$,
if $u$ and $v$ are $l$-edge-reachable in $G$, then they are $l$-edge-reachable in $H$
(Section 3, p. 8). -/
def IsLocalEdgeConnCert (G H : SimpleGraph V) (k : ℕ) : Prop :=
  H ≤ G ∧ ∀ u v : V, ∀ l : ℕ, l ≤ k → G.IsEdgeReachable l u v → H.IsEdgeReachable l u v

/-- Unfolding equivalence for `IsLocalEdgeConnCert`. -/
@[simp]
theorem isLocalEdgeConnCert_iff {G H : SimpleGraph V} {k : ℕ} :
    IsLocalEdgeConnCert G H k ↔
      H ≤ G ∧ ∀ u v : V, ∀ l : ℕ, l ≤ k → G.IsEdgeReachable l u v → H.IsEdgeReachable l u v :=
  Iff.rfl

/-- Equivalent formulation of `IsLocalEdgeConnCert` via `SimpleGraph.edgeReachability`:
$\lambda_H(u, v) \ge \min\{\lambda_G(u, v), k\}$ for all $u, v \in V$. -/
theorem isLocalEdgeConnCert_iff_min_le_edgeReachability {G H : SimpleGraph V} {k : ℕ} :
    IsLocalEdgeConnCert G H k ↔
      H ≤ G ∧ ∀ u v : V, min (G.edgeReachability u v) (k : ℕ∞) ≤ H.edgeReachability u v := by
  refine and_congr_right fun _ ↦ ⟨fun h u v ↦ ?_, fun h u v l hlk hG ↦ ?_⟩
  · by_cases htop : G.edgeReachability u v ≤ (k : ℕ∞)
    · rw [min_eq_left htop]
      obtain ⟨l, hl⟩ : ∃ l : ℕ, (l : ℕ∞) = G.edgeReachability u v :=
        ENat.ne_top_iff_exists.mp (htop.trans_lt (ENat.natCast_lt_top k)).ne
      have hlk : l ≤ k := Nat.cast_le.mp (hl.symm ▸ htop)
      have hGl : G.IsEdgeReachable l u v :=
        isEdgeReachable_iff_le_edgeReachability.mpr (le_of_eq hl)
      rw [← hl]
      exact isEdgeReachable_iff_le_edgeReachability.mp (h u v l hlk hGl)
    · push Not at htop
      rw [min_eq_right (le_of_lt htop)]
      have hGk : G.IsEdgeReachable k u v :=
        isEdgeReachable_iff_le_edgeReachability.mpr (le_of_lt htop)
      exact isEdgeReachable_iff_le_edgeReachability.mp (h u v k le_rfl hGk)
  · rw [isEdgeReachable_iff_le_edgeReachability] at hG ⊢
    exact (le_min hG (Nat.cast_le.mpr hlk)).trans (h u v)

/-- If $G$ is $k$-edge-connected, then any local $k$-edge-connectivity certificate $H$ of $G$ is a
$k$-edge-connected spanning subgraph of $G$ (Section 3, p. 8). -/
theorem IsLocalEdgeConnCert.isEdgeConnected {G H : SimpleGraph V} {k : ℕ}
    (hcert : IsLocalEdgeConnCert G H k) (hG : G.IsEdgeConnected k) :
    H.IsEdgeConnected k :=
  fun u v ↦ hcert.2 u v k le_rfl (hG u v)

/-- A simple graph $G$ is **minimally $k$-connected** if $G$ is $k$-vertex-connected and $G - e$
is not $k$-vertex-connected for every edge $e \in E(G)$ (Section 4, Theorem 4.3). -/
def IsMinVertexConnected (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.IsVertexConnected k ∧ ∀ e ∈ G.edgeSet, ¬ (G.deleteEdges {e}).IsVertexConnected k

@[simp]
theorem isMinVertexConnected_iff {G : SimpleGraph V} {k : ℕ} :
    IsMinVertexConnected G k ↔
      G.IsVertexConnected k ∧ ∀ e ∈ G.edgeSet, ¬ (G.deleteEdges {e}).IsVertexConnected k :=
  Iff.rfl

/-- A simple graph $G$ is **minimally $k$-edge-connected** if $G$ is $k$-edge-connected and $G - e$
is not $k$-edge-connected for every edge $e \in E(G)$ (Section 4, Theorem 4.3). -/
def IsMinEdgeConnected (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.IsEdgeConnected k ∧ ∀ e ∈ G.edgeSet, ¬ (G.deleteEdges {e}).IsEdgeConnected k

@[simp]
theorem isMinEdgeConnected_iff {G : SimpleGraph V} {k : ℕ} :
    IsMinEdgeConnected G k ↔
      G.IsEdgeConnected k ∧ ∀ e ∈ G.edgeSet, ¬ (G.deleteEdges {e}).IsEdgeConnected k :=
  Iff.rfl

/-- A finite edge set $M \subseteq E(G)$ is a **matching** in $G$ if every edge in $M$ belongs to
$E(G)$ and no two distinct edges in $M$ share an endpoint (Section 1, p. 2). -/
def IsMatchingEdgeSet (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  (M : Set (Sym2 V)) ⊆ G.edgeSet ∧
    ∀ e₁ ∈ M, ∀ e₂ ∈ M, ∀ v : V, v ∈ e₁ → v ∈ e₂ → e₁ = e₂

@[simp]
theorem isMatchingEdgeSet_iff {G : SimpleGraph V} {M : Finset (Sym2 V)} :
    IsMatchingEdgeSet G M ↔
      (M : Set (Sym2 V)) ⊆ G.edgeSet ∧
        ∀ e₁ ∈ M, ∀ e₂ ∈ M, ∀ v : V, v ∈ e₁ → v ∈ e₂ → e₁ = e₂ :=
  Iff.rfl

theorem isMatchingEdgeSet_empty (G : SimpleGraph V) :
    IsMatchingEdgeSet G ∅ :=
  ⟨by simp, by simp⟩

/-- The set $V(M)$ of vertices incident to at least one edge of a finite edge set $M$
(Section 4, p. 9). -/
def matchingVertFinset [Fintype V] [DecidableEq V] (M : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter fun v : V ↦ ∃ e ∈ M, v ∈ e

@[simp]
theorem mem_matchingVertFinset_iff [Fintype V] [DecidableEq V] {M : Finset (Sym2 V)} {v : V} :
    v ∈ matchingVertFinset M ↔ ∃ e ∈ M, v ∈ e := by
  simp [matchingVertFinset]

@[simp]
theorem matchingVertFinset_empty [Fintype V] [DecidableEq V] :
    matchingVertFinset (∅ : Finset (Sym2 V)) = ∅ := by
  ext v; simp

/-- **Conjecture 6.1 (Vertex-connected version)** (, Section 6,
p. 13): if $G$ is a $k$-connected graph, $F$ is a forest of order $m$ with $\omega$ connected
components, $\delta(G) \ge k + m - \omega$, and $k \ge \omega - 1$, then $G$ contains a subforest
$F' \cong F$ such that $G - E(F')$ is $k$-connected. -/
def RemovableForestVertexConjecture.{u, v} : Prop :=
  ∀ ⦃V : Type u⦄ ⦃W : Type v⦄ [Fintype V] [Fintype W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W) (k : ℕ),
    G.IsVertexConnected k → F.IsAcyclic →
    Nat.card F.ConnectedComponent ≤ k + 1 →
    k + Fintype.card W - Nat.card F.ConnectedComponent ≤ G.minDegree →
    ∃ f : F.Copy G, (G.deleteEdges f.edgeSet).IsVertexConnected k

@[simp]
theorem removableForestVertexConjecture_iff.{u, v} :
    RemovableForestVertexConjecture.{u, v} ↔
      ∀ ⦃V : Type u⦄ ⦃W : Type v⦄ [Fintype V] [Fintype W]
        (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W) (k : ℕ),
        G.IsVertexConnected k → F.IsAcyclic →
        Nat.card F.ConnectedComponent ≤ k + 1 →
        k + Fintype.card W - Nat.card F.ConnectedComponent ≤ G.minDegree →
        ∃ f : F.Copy G, (G.deleteEdges f.edgeSet).IsVertexConnected k :=
  Iff.rfl

/-- **Conjecture 6.1 (Edge-connected version)** (, Section 6,
p. 13): if $G$ is a nonempty $k$-edge-connected graph, $F$ is a forest of order $m$ with $\omega$
connected components, $\delta(G) \ge k + m - \omega$, and $k \ge \omega - 1$, then $G$ contains a
subforest $F' \cong F$ such that $G - E(F')$ is $k$-edge-connected. -/
def RemovableForestEdgeConjecture.{u, v} : Prop :=
  ∀ ⦃V : Type u⦄ ⦃W : Type v⦄ [Fintype V] [Nonempty V] [Fintype W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W) (k : ℕ),
    G.IsEdgeConnected k → F.IsAcyclic →
    Nat.card F.ConnectedComponent ≤ k + 1 →
    k + Fintype.card W - Nat.card F.ConnectedComponent ≤ G.minDegree →
    ∃ f : F.Copy G, (G.deleteEdges f.edgeSet).IsEdgeConnected k

@[simp]
theorem removableForestEdgeConjecture_iff.{u, v} :
    RemovableForestEdgeConjecture.{u, v} ↔
      ∀ ⦃V : Type u⦄ ⦃W : Type v⦄ [Fintype V] [Nonempty V] [Fintype W]
        (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W) (k : ℕ),
        G.IsEdgeConnected k → F.IsAcyclic →
        Nat.card F.ConnectedComponent ≤ k + 1 →
        k + Fintype.card W - Nat.card F.ConnectedComponent ≤ G.minDegree →
        ∃ f : F.Copy G, (G.deleteEdges f.edgeSet).IsEdgeConnected k :=
  Iff.rfl

/-- **Conjecture 6.1 (Combined statement)** (, Section 6, p. 13). -/
def RemovableForestConjecture.{u, v} : Prop :=
  RemovableForestVertexConjecture.{u, v} ∧ RemovableForestEdgeConjecture.{u, v}

@[simp]
theorem removableForestConjecture_iff.{u, v} :
    RemovableForestConjecture.{u, v} ↔
      RemovableForestVertexConjecture.{u, v} ∧ RemovableForestEdgeConjecture.{u, v} :=
  Iff.rfl

end Papers.arxiv_2608_03643
