module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Sunil Chandran, Rishikesh Gajjala,
   "Connectivity Bounds for GHZ Graphs", arXiv:2610.22190 (v1),
   https://arxiv.org/abs/2610.22190v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Ghz.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ENat.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.Combinatorics.Graph.Connectivity.EdgeConnectivity
public import TauCeti.Combinatorics.Graph.Incidence.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Basic Invariants, Reductions, and Weight Factorizations for GHZ Multigraphs

This module establishes the degree invariants, connectivity conventions, redundant-edge and
redundant-color reductions, skeleton matching index, and induced coloring weight factorizations
used throughout the formalization of L. Sunil Chandran and Rishikesh Gajjala,
"Connectivity Bounds for GHZ Graphs" (arXiv:2610.22190v1).

## Main declarations

* Multigraph degree invariants and connectivity convention:
  `neighborDegree`, `maxNeighborDegree`, `minNeighborDegree`, `maxEdgeDegree`, `minEdgeDegree`,
  `colorDegree`, `maxColorDegree`, `minColorDegree`, `paperEdgeConn`.
* Matching-covered graph, redundant colors, and skeleton matching index:
  `IsRedundantEdge`, `matchingCoveredGraph`, `matchingIndex_matchingCoveredGraph`,
  `IsRedundantColor`, `pruneRedundantColors`, `restrict_coloringWeight_eq_of_isGhzGraph`,
  `pruneRedundantColors_isGhzGraph`, `pruneRedundantColors_ghzDimension`,
  `matchingIndexSkel`, `matchingIndexSkel_top_fin_two`.
* Induced coloring weights and factorization observations:
  `inducedColoringWeight`, `colorSubgraph`, `coloringWeight_eq_prod_inducedColoringWeight`,
  `coloringWeight_eq_prod_Icc`, `coloringWeight_eq_mul_of_ite`,
  `coloringWeight_eq_mul_of_ite_three`, `inducedColoringWeight_eq_prod_components`,
  `inducedColoringWeight_union_of_no_cross_edge`.

All proofs use only the standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_22190

open Set Finset
open scoped Graph

universe u v

/-! ### 1. Multigraph Degree Invariants and Connectivity Convention -/

section Degrees

variable {V : Type u} {E : Type v}

/-- The number of distinct neighbors of a vertex `v` in a multigraph `G`. -/
noncomputable def neighborDegree (G : Graph V E) (v : V) : ℕ :=
  {u | G.Adj v u}.ncard

/-- Definitional unfolding of `neighborDegree`. -/
theorem neighborDegree_def (G : Graph V E) (v : V) :
    neighborDegree G v = {u | G.Adj v u}.ncard := by rfl

/-- The neighbor degree of a vertex is at most its number of incident edges. -/
theorem neighborDegree_le_incidenceCount (G : Graph V E) [Finite E(G)] (v : V) :
    neighborDegree G v ≤ G.incidenceCount v := by
  classical
  rw [neighborDegree_def, G.incidenceCount_def]
  have hfin : (G.incidenceSet v).Finite := G.finite_incidenceSet v
  let f : G.incidenceSet v → V := fun e ↦ Classical.choose (show G.Inc e.1 v from e.2)
  have hsub : {u | G.Adj v u} ⊆ f '' Set.univ := by
    rintro u ⟨e, he⟩
    have hinc : G.Inc e v := he.inc_left
    have hspec : G.IsLink e v (f ⟨e, hinc⟩) := Classical.choose_spec hinc
    exact ⟨⟨e, hinc⟩, trivial, hspec.right_unique he⟩
  have : Finite (G.incidenceSet v) := hfin.to_subtype
  refine (Set.ncard_le_ncard hsub (Set.Finite.image f (Set.finite_univ (α := G.incidenceSet v))))
    |>.trans ?_
  exact (Set.ncard_image_le (Set.toFinite _)).trans (by rw [Set.ncard_univ, Nat.card_coe_set_eq])

/-- In a finite loopless multigraph, every vertex has at most `|V(G)| - 1` neighbors. -/
theorem neighborDegree_le_ncard_sub_one (G : Graph V E) [G.Loopless] [Finite V(G)] (v : V) :
    neighborDegree G v ≤ V(G).ncard - 1 := by
  rw [neighborDegree_def]
  by_cases hv : v ∈ V(G)
  · have hsub : {u | G.Adj v u} ⊆ V(G) \ {v} := fun u hu ↦
      ⟨hu.right_mem, fun huv ↦ G.not_adj_self v (huv ▸ hu)⟩
    exact (Set.ncard_le_ncard hsub ((Set.toFinite V(G)).sdiff)).trans
      (Set.ncard_sdiff_singleton_of_mem hv).le
  · have hemp : {u | G.Adj v u} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hu ↦ hv hu.left_mem
    simp [hemp]

/-- Neighbor degree is monotone under subgraph inclusion. -/
theorem neighborDegree_mono {G H : Graph V E} (h : G ≤ H) [Finite V(H)] (v : V) :
    neighborDegree G v ≤ neighborDegree H v := by
  rw [neighborDegree_def, neighborDegree_def]
  exact Set.ncard_le_ncard (fun _ hu ↦ Graph.Adj.mono h hu)
    ((Set.toFinite V(H)).subset fun _ hu ↦ hu.right_mem)

/-- For a simple graph viewed as a multigraph, neighbor degree coincides with `SimpleGraph.degree`.
-/
theorem neighborDegree_ofSimpleGraph (H : SimpleGraph V) (v : V) [Fintype (H.neighborSet v)] :
    neighborDegree (Graph.ofSimpleGraph H) v = H.degree v := by
  rw [neighborDegree_def]
  have hset : {u | (Graph.ofSimpleGraph H).Adj v u} = H.neighborSet v :=
    Set.ext fun u ↦ Graph.ofSimpleGraph_adj_iff v u
  rw [hset, Set.ncard_eq_toFinset_card' (H.neighborSet v)]
  simp

/-- The maximum neighbor degree $\Delta_v(G)$ over vertices in `V(G)`. -/
noncomputable def maxNeighborDegree (G : Graph V E) : ℕ :=
  sSup (neighborDegree G '' V(G))

/-- Definitional unfolding of `maxNeighborDegree`. -/
theorem maxNeighborDegree_def (G : Graph V E) :
    maxNeighborDegree G = sSup (neighborDegree G '' V(G)) := by rfl

/-- The minimum neighbor degree $\delta_v(G)$ over vertices in `V(G)`. -/
noncomputable def minNeighborDegree (G : Graph V E) : ℕ :=
  sInf (neighborDegree G '' V(G))

/-- Definitional unfolding of `minNeighborDegree`. -/
theorem minNeighborDegree_def (G : Graph V E) :
    minNeighborDegree G = sInf (neighborDegree G '' V(G)) := by rfl

/-- The maximum edge degree (incident edge count) $\Delta_e(G)$ over vertices in `V(G)`. -/
noncomputable def maxEdgeDegree (G : Graph V E) : ℕ :=
  sSup (G.incidenceCount '' V(G))

/-- Definitional unfolding of `maxEdgeDegree`. -/
theorem maxEdgeDegree_def (G : Graph V E) :
    maxEdgeDegree G = sSup (G.incidenceCount '' V(G)) := by rfl

/-- The minimum edge degree (incident edge count) $\delta_e(G)$ over vertices in `V(G)`. -/
noncomputable def minEdgeDegree (G : Graph V E) : ℕ :=
  sInf (G.incidenceCount '' V(G))

/-- Definitional unfolding of `minEdgeDegree`. -/
theorem minEdgeDegree_def (G : Graph V E) :
    minEdgeDegree G = sInf (G.incidenceCount '' V(G)) := by rfl

/-- Every vertex in a finite multigraph has neighbor degree at most `maxNeighborDegree G`. -/
theorem neighborDegree_le_maxNeighborDegree (G : Graph V E) [Finite V(G)] {v : V}
    (hv : v ∈ V(G)) : neighborDegree G v ≤ maxNeighborDegree G :=
  le_csSup ((Set.toFinite V(G)).image _).bddAbove ⟨v, hv, rfl⟩

/-- A nonempty finite multigraph has a vertex attaining `maxNeighborDegree G`. -/
theorem exists_neighborDegree_eq_maxNeighborDegree (G : Graph V E) [Finite V(G)]
    (hV : V(G).Nonempty) : ∃ v ∈ V(G), neighborDegree G v = maxNeighborDegree G := by
  have hmem : maxNeighborDegree G ∈ neighborDegree G '' V(G) :=
    Nat.sSup_mem (hV.image _) ((Set.toFinite V(G)).image _).bddAbove
  obtain ⟨v, hv, hdv⟩ := hmem
  exact ⟨v, hv, hdv⟩

/-- In a finite loopless multigraph, `maxNeighborDegree G ≤ |V(G)| - 1`. -/
theorem maxNeighborDegree_le_ncard_sub_one (G : Graph V E) [G.Loopless] [Finite V(G)] :
    maxNeighborDegree G ≤ V(G).ncard - 1 := by
  by_cases hV : V(G).Nonempty
  · obtain ⟨v, -, hdv⟩ := exists_neighborDegree_eq_maxNeighborDegree G hV
    exact hdv ▸ neighborDegree_le_ncard_sub_one G v
  · rw [maxNeighborDegree_def, Set.not_nonempty_iff_eq_empty.1 hV, Set.image_empty, csSup_empty]
    exact Nat.zero_le _

/-- Maximum neighbor degree is monotone under subgraph inclusion. -/
theorem maxNeighborDegree_mono {G H : Graph V E} (h : G ≤ H) [Finite V(H)] :
    maxNeighborDegree G ≤ maxNeighborDegree H := by
  have : Finite V(G) := ((Set.toFinite V(H)).subset h.vertexSet_mono).to_subtype
  by_cases hV : V(G).Nonempty
  · obtain ⟨v, hv, hdv⟩ := exists_neighborDegree_eq_maxNeighborDegree G hV
    exact hdv ▸ (neighborDegree_mono h v).trans
      (neighborDegree_le_maxNeighborDegree H (h.vertexSet_mono hv))
  · rw [maxNeighborDegree_def, Set.not_nonempty_iff_eq_empty.1 hV, Set.image_empty, csSup_empty]
    exact Nat.zero_le _

/-- For a finite simple graph, `maxNeighborDegree` coincides with `SimpleGraph.maxDegree`. -/
theorem maxNeighborDegree_ofSimpleGraph (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj] :
    maxNeighborDegree (Graph.ofSimpleGraph H) = H.maxDegree := by
  by_cases hV : Nonempty V
  · have hne : V(Graph.ofSimpleGraph H).Nonempty := let ⟨v⟩ := hV; ⟨v, trivial⟩
    apply le_antisymm
    · obtain ⟨v, -, hv⟩ := exists_neighborDegree_eq_maxNeighborDegree (Graph.ofSimpleGraph H) hne
      rw [← hv, neighborDegree_ofSimpleGraph]
      exact H.degree_le_maxDegree v
    · obtain ⟨v, hv⟩ := H.exists_maximal_degree_vertex
      rw [hv, ← neighborDegree_ofSimpleGraph]
      exact neighborDegree_le_maxNeighborDegree (Graph.ofSimpleGraph H) trivial
  · have : IsEmpty V := not_nonempty_iff.1 hV
    have hemp : V(Graph.ofSimpleGraph H) = ∅ := Set.eq_empty_of_isEmpty _
    rw [maxNeighborDegree_def, hemp, Set.image_empty, csSup_empty,
      SimpleGraph.maxDegree_of_subsingleton]
    rfl

/-- Every vertex in `V(G)` has neighbor degree at least `minNeighborDegree G`. -/
theorem minNeighborDegree_le_neighborDegree (G : Graph V E) {v : V} (hv : v ∈ V(G)) :
    minNeighborDegree G ≤ neighborDegree G v :=
  Nat.sInf_le ⟨v, hv, rfl⟩

/-- A nonempty multigraph has a vertex attaining `minNeighborDegree G`. -/
theorem exists_neighborDegree_eq_minNeighborDegree (G : Graph V E) (hV : V(G).Nonempty) :
    ∃ v ∈ V(G), neighborDegree G v = minNeighborDegree G := by
  obtain ⟨v, hv, hdv⟩ := Nat.sInf_mem (hV.image (neighborDegree G))
  exact ⟨v, hv, hdv⟩

/-- In a finite loopless multigraph, `minNeighborDegree G ≤ |V(G)| - 1`. -/
theorem minNeighborDegree_le_ncard_sub_one (G : Graph V E) [G.Loopless] [Finite V(G)] :
    minNeighborDegree G ≤ V(G).ncard - 1 := by
  by_cases hV : V(G).Nonempty
  · obtain ⟨v, -, hdv⟩ := exists_neighborDegree_eq_minNeighborDegree G hV
    exact hdv ▸ neighborDegree_le_ncard_sub_one G v
  · rw [minNeighborDegree_def, Set.not_nonempty_iff_eq_empty.1 hV, Set.image_empty, Nat.sInf_empty]
    exact Nat.zero_le _

/-- For a finite simple graph, `minNeighborDegree` coincides with `SimpleGraph.minDegree`. -/
theorem minNeighborDegree_ofSimpleGraph (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj] :
    minNeighborDegree (Graph.ofSimpleGraph H) = H.minDegree := by
  by_cases hV : Nonempty V
  · have hne : V(Graph.ofSimpleGraph H).Nonempty := let ⟨v⟩ := hV; ⟨v, trivial⟩
    apply le_antisymm
    · obtain ⟨v, hv⟩ := H.exists_minimal_degree_vertex
      rw [hv, ← neighborDegree_ofSimpleGraph]
      exact minNeighborDegree_le_neighborDegree (Graph.ofSimpleGraph H) trivial
    · obtain ⟨v, -, hv⟩ := exists_neighborDegree_eq_minNeighborDegree (Graph.ofSimpleGraph H) hne
      rw [← hv, neighborDegree_ofSimpleGraph]
      exact H.minDegree_le_degree v
  · have : IsEmpty V := not_nonempty_iff.1 hV
    have hemp : V(Graph.ofSimpleGraph H) = ∅ := Set.eq_empty_of_isEmpty _
    rw [minNeighborDegree_def, hemp, Set.image_empty, Nat.sInf_empty,
      SimpleGraph.minDegree_of_subsingleton]

/-- Every vertex in a finite multigraph has edge degree at most `maxEdgeDegree G`. -/
theorem incidenceCount_le_maxEdgeDegree (G : Graph V E) [Finite V(G)] {v : V} (hv : v ∈ V(G)) :
    G.incidenceCount v ≤ maxEdgeDegree G :=
  le_csSup ((Set.toFinite V(G)).image _).bddAbove ⟨v, hv, rfl⟩

/-- Every vertex in `V(G)` has edge degree at least `minEdgeDegree G`. -/
theorem minEdgeDegree_le_incidenceCount (G : Graph V E) {v : V} (hv : v ∈ V(G)) :
    minEdgeDegree G ≤ G.incidenceCount v :=
  Nat.sInf_le ⟨v, hv, rfl⟩

/-- Maximum neighbor degree is at most maximum edge degree. -/
theorem maxNeighborDegree_le_maxEdgeDegree (G : Graph V E) [Finite V(G)] [Finite E(G)] :
    maxNeighborDegree G ≤ maxEdgeDegree G := by
  by_cases hV : V(G).Nonempty
  · obtain ⟨v, hv, hdv⟩ := exists_neighborDegree_eq_maxNeighborDegree G hV
    exact hdv ▸ (neighborDegree_le_incidenceCount G v).trans
      (incidenceCount_le_maxEdgeDegree G hv)
  · rw [maxNeighborDegree_def, Set.not_nonempty_iff_eq_empty.1 hV, Set.image_empty, csSup_empty]
    exact Nat.zero_le _

/-- Minimum neighbor degree is at most minimum edge degree. -/
theorem minNeighborDegree_le_minEdgeDegree (G : Graph V E) [Finite E(G)] :
    minNeighborDegree G ≤ minEdgeDegree G := by
  by_cases hV : V(G).Nonempty
  · obtain ⟨v, hv, hdv⟩ := Nat.sInf_mem (hV.image G.incidenceCount)
    calc
      minNeighborDegree G ≤ neighborDegree G v := minNeighborDegree_le_neighborDegree G hv
      _ ≤ G.incidenceCount v := neighborDegree_le_incidenceCount G v
      _ = minEdgeDegree G := hdv
  · rw [minNeighborDegree_def, Set.not_nonempty_iff_eq_empty.1 hV, Set.image_empty, Nat.sInf_empty]
    exact Nat.zero_le _

/-- The number of edges of color `i` incident to `v` in `(G, c)`. -/
noncomputable def colorDegree (G : Graph V E) (c : E → ℕ) (i : ℕ) (v : V) : ℕ :=
  {e ∈ G.incidenceSet v | c e = i}.ncard

/-- Definitional unfolding of `colorDegree`. -/
theorem colorDegree_def (G : Graph V E) (c : E → ℕ) (i : ℕ) (v : V) :
    colorDegree G c i v = {e ∈ G.incidenceSet v | c e = i}.ncard := by rfl

/-- The maximum color-`i` degree $\Delta_{\mathbf{i}}(G_c^w)$ over vertices in `V(G)`. -/
noncomputable def maxColorDegree (G : Graph V E) (c : E → ℕ) (i : ℕ) : ℕ :=
  sSup (colorDegree G c i '' V(G))

/-- Definitional unfolding of `maxColorDegree`. -/
theorem maxColorDegree_def (G : Graph V E) (c : E → ℕ) (i : ℕ) :
    maxColorDegree G c i = sSup (colorDegree G c i '' V(G)) := by rfl

/-- The minimum color-`i` degree $\delta_{\mathbf{i}}(G_c^w)$ over vertices in `V(G)`. -/
noncomputable def minColorDegree (G : Graph V E) (c : E → ℕ) (i : ℕ) : ℕ :=
  sInf (colorDegree G c i '' V(G))

/-- Definitional unfolding of `minColorDegree`. -/
theorem minColorDegree_def (G : Graph V E) (c : E → ℕ) (i : ℕ) :
    minColorDegree G c i = sInf (colorDegree G c i '' V(G)) := by rfl

/-- Every vertex in a finite multigraph has color-`i` degree at most `maxColorDegree G c i`. -/
theorem colorDegree_le_maxColorDegree (G : Graph V E) [Finite V(G)] (c : E → ℕ) (i : ℕ)
    {v : V} (hv : v ∈ V(G)) : colorDegree G c i v ≤ maxColorDegree G c i :=
  le_csSup ((Set.toFinite V(G)).image _).bddAbove ⟨v, hv, rfl⟩

/-- Every vertex in `V(G)` has color-`i` degree at least `minColorDegree G c i`. -/
theorem minColorDegree_le_colorDegree (G : Graph V E) (c : E → ℕ) (i : ℕ) {v : V}
    (hv : v ∈ V(G)) : minColorDegree G c i ≤ colorDegree G c i v :=
  Nat.sInf_le ⟨v, hv, rfl⟩

/-- The edge connectivity $\lambda(G)$ following the convention $\lambda(K_1) = 0$ and
$\lambda(G) = 0$ for disconnected graphs. -/
noncomputable def paperEdgeConn (G : Graph V E) : ℕ := by
  classical
  exact if G.Connected ∧ ¬ V(G).Subsingleton then G.edgeConnectivity.toNat else 0

/-- Definitional unfolding of `paperEdgeConn`. -/
theorem paperEdgeConn_def (G : Graph V E) [Decidable (G.Connected ∧ ¬ V(G).Subsingleton)] :
    paperEdgeConn G =
      if G.Connected ∧ ¬ V(G).Subsingleton then G.edgeConnectivity.toNat else 0 := by
  classical
  dsimp [paperEdgeConn]
  split_ifs <;> rfl

/-- Any multigraph with at most one vertex has `paperEdgeConn G = 0`. -/
@[simp]
theorem paperEdgeConn_of_subsingleton (G : Graph V E) (h : V(G).Subsingleton) :
    paperEdgeConn G = 0 := by
  classical
  simp [paperEdgeConn_def, h]

/-- Any disconnected multigraph has `paperEdgeConn G = 0`. -/
@[simp]
theorem paperEdgeConn_of_not_connected (G : Graph V E) (h : ¬ G.Connected) :
    paperEdgeConn G = 0 := by
  classical
  simp [paperEdgeConn_def, h]

/-- On a connected multigraph with finitely many edges and at least two vertices,
`(paperEdgeConn G : ℕ∞)` coincides with `G.edgeConnectivity`. -/
theorem coe_paperEdgeConn_eq_edgeConnectivity (G : Graph V E) [Finite E(G)]
    (hconn : G.Connected) (hns : ¬ V(G).Subsingleton) :
    (paperEdgeConn G : ℕ∞) = G.edgeConnectivity := by
  classical
  rw [paperEdgeConn_def]
  simp only [hconn, hns, not_false_eq_true, and_self, ↓reduceIte]
  exact ENat.natCast_toNat (mt G.edgeConnectivity_eq_top_iff.1 hns)

end Degrees

/-! ### 2. Redundant Edges, Matching-Covered Graph, Redundant Colors, and Skeleton Index -/

section Reductions

variable {V : Type u} {E : Type v}

/-- An edge `e` is redundant in `G` if it belongs to no perfect matching of `G`. -/
def IsRedundantEdge (G : Graph V E) (e : E) : Prop :=
  ¬ ∃ M : Set E(G), G.IsPerfectMatching M ∧ e ∈ Subtype.val '' M

/-- Definitional unfolding of `IsRedundantEdge`. -/
theorem isRedundantEdge_def (G : Graph V E) (e : E) :
    IsRedundantEdge G e ↔ ¬ ∃ M : Set E(G), G.IsPerfectMatching M ∧ e ∈ Subtype.val '' M := by
  rfl

/-- The matching-covered graph $\mathrm{mcg}(G)$ obtained by deleting all redundant edges. -/
def matchingCoveredGraph (G : Graph V E) : Graph V E :=
  G.restrict {e ∈ E(G) | ¬ IsRedundantEdge G e}

/-- Definitional unfolding of `matchingCoveredGraph`. -/
theorem matchingCoveredGraph_def (G : Graph V E) :
    matchingCoveredGraph G = G.restrict {e ∈ E(G) | ¬ IsRedundantEdge G e} := by rfl

/-- The matching-covered graph has the same vertex set as `G`. -/
@[simp]
theorem vertexSet_matchingCoveredGraph (G : Graph V E) :
    V(matchingCoveredGraph G) = V(G) := by rfl

/-- The matching-covered graph is a subgraph of `G`. -/
theorem matchingCoveredGraph_le (G : Graph V E) :
    matchingCoveredGraph G ≤ G := Graph.restrict_le

/-- A color `i` is redundant in `(G, c)` if no monochromatic perfect matching has color `i`. -/
def IsRedundantColor (G : Graph V E) (c : E → ℕ) (i : ℕ) : Prop :=
  G.matchingsOfColoring c (fun _ ↦ i) = ∅

/-- Definitional unfolding of `IsRedundantColor`. -/
theorem isRedundantColor_def (G : Graph V E) (c : E → ℕ) (i : ℕ) :
    IsRedundantColor G c i ↔ G.matchingsOfColoring c (fun _ ↦ i) = ∅ := by rfl

/-- The subgraph obtained from `G` by deleting all edges belonging to redundant color classes. -/
def pruneRedundantColors (G : Graph V E) (c : E → ℕ) : Graph V E :=
  G.restrict {e ∈ E(G) | ¬ IsRedundantColor G c (c e)}

/-- Definitional unfolding of `pruneRedundantColors`. -/
theorem pruneRedundantColors_def (G : Graph V E) (c : E → ℕ) :
    pruneRedundantColors G c = G.restrict {e ∈ E(G) | ¬ IsRedundantColor G c (c e)} := by rfl

/-- Pruning redundant colors preserves the vertex set. -/
@[simp]
theorem vertexSet_pruneRedundantColors (G : Graph V E) (c : E → ℕ) :
    V(pruneRedundantColors G c) = V(G) := by rfl

/-- Pruning redundant colors yields a subgraph of `G`. -/
theorem pruneRedundantColors_le (G : Graph V E) (c : E → ℕ) :
    pruneRedundantColors G c ≤ G := Graph.restrict_le

private theorem finite_edgeSet_restrict (G : Graph V E) [Finite E(G)] (F : Set E) :
    Finite E(G.restrict F) :=
  ((Set.toFinite E(G)).subset Graph.restrict_le.edgeSet_mono).to_subtype

private theorem restrict_isPerfectMatching_iff (G : Graph V E) (F : Set E)
    (M' : Set E(G.restrict F)) :
    (G.restrict F).IsPerfectMatching M' ↔
      G.IsPerfectMatching (Set.inclusion Graph.restrict_le.edgeSet_mono '' M') := by
  let ι := Set.inclusion (Graph.restrict_le (G := G) (E₀ := F)).edgeSet_mono
  rw [Graph.isPerfectMatching_def, Graph.isPerfectMatching_def,
    Graph.isMatching_def, Graph.isMatching_def]
  refine ⟨fun ⟨⟨hnl, hdisj⟩, hcov⟩ ↦ ⟨⟨?_, ?_⟩, fun v ↦ ?_⟩,
    fun ⟨⟨hnl, hdisj⟩, hcov⟩ ↦ ⟨⟨?_, ?_⟩, fun v ↦ ?_⟩⟩
  · rintro _ ⟨e, he, rfl⟩ x hx
    exact hnl e he x (Graph.restrict_isLoopAt.2 ⟨hx, e.2.2⟩)
  · rintro _ ⟨e, he, rfl⟩ _ ⟨f, hf, rfl⟩ hef x ⟨hex, hfx⟩
    exact hdisj e he f hf (fun h ↦ hef (congrArg ι h)) x
      ⟨Graph.restrict_inc.2 ⟨hex, e.2.2⟩, Graph.restrict_inc.2 ⟨hfx, f.2.2⟩⟩
  · obtain ⟨e, he, hev⟩ := hcov v
    exact ⟨ι e, ⟨e, he, rfl⟩, (Graph.restrict_inc.1 hev).1⟩
  · intro e he x hx
    exact hnl (ι e) ⟨e, he, rfl⟩ x (Graph.restrict_isLoopAt.1 hx).1
  · intro e he f hf hef x ⟨hex, hfx⟩
    exact hdisj (ι e) ⟨e, he, rfl⟩ (ι f) ⟨f, hf, rfl⟩
      (fun h ↦ hef (Set.inclusion_injective _ h)) x
      ⟨(Graph.restrict_inc.1 hex).1, (Graph.restrict_inc.1 hfx).1⟩
  · obtain ⟨e, ⟨e', he', rfl⟩, hev⟩ := hcov v
    exact ⟨e', he', Graph.restrict_inc.2 ⟨hev, e'.2.2⟩⟩

private theorem restrict_matchingsOfColoring_image (G : Graph V E) (F : Set E) (c : E → ℕ)
    (vc : V(G) → ℕ) (hM_in : ∀ M ∈ G.matchingsOfColoring c vc, ∀ e ∈ M, e.1 ∈ F) :
    let ι := Set.inclusion (Graph.restrict_le (G := G) (E₀ := F)).edgeSet_mono
    (fun M' ↦ ι '' M') '' (G.restrict F).matchingsOfColoring c (fun v ↦ vc ⟨v.1, v.2⟩) =
      G.matchingsOfColoring c vc := by
  intro ι
  ext M
  refine ⟨?_, fun hM ↦ ?_⟩
  · rintro ⟨M', hM', rfl⟩
    rw [Graph.mem_matchingsOfColoring_iff] at hM' ⊢
    refine ⟨(restrict_isPerfectMatching_iff G F M').1 hM'.1, fun v ↦ ?_⟩
    obtain ⟨e, heM', hev, hec⟩ := hM'.2 ⟨v.1, v.2⟩
    exact ⟨ι e, ⟨e, heM', rfl⟩, (Graph.restrict_inc.1 hev).1, hec⟩
  · have hM_mem := hM
    rw [Graph.mem_matchingsOfColoring_iff] at hM
    let M' : Set E(G.restrict F) := {e | ι e ∈ M}
    have himg : ι '' M' = M := by
      ext e
      refine ⟨fun ⟨e', he', h⟩ ↦ h ▸ he', fun heM ↦ ?_⟩
      exact ⟨⟨e.1, e.2, hM_in M hM_mem e heM⟩, heM, rfl⟩
    refine ⟨M', (Graph.mem_matchingsOfColoring_iff _ _ _ _).2
      ⟨(restrict_isPerfectMatching_iff G F M').2 (himg.symm ▸ hM.1), fun v ↦ ?_⟩, himg⟩
    obtain ⟨e, heM, hev, hec⟩ := hM.2 ⟨v.1, v.2⟩
    have heF := hM_in M hM_mem e heM
    exact ⟨⟨e.1, e.2, heF⟩, heM, Graph.restrict_inc.2 ⟨hev, heF⟩, hec⟩

private theorem restrict_coloringWeight_eq (G : Graph V E) [Finite E(G)] (F : Set E)
    [Finite E(G.restrict F)] (c : E → ℕ) (w : E → ℂ) (vc : V(G) → ℕ)
    (hM_in : ∀ M ∈ G.matchingsOfColoring c vc, ∀ e ∈ M, e.1 ∈ F) :
    (G.restrict F).coloringWeight c w vc = G.coloringWeight c w vc := by
  classical
  let ι := Set.inclusion (Graph.restrict_le (G := G) (E₀ := F)).edgeSet_mono
  let vc' : V(G.restrict F) → ℕ := fun v ↦ vc ⟨v.1, v.2⟩
  have hvc : (G.restrict F).coloringWeight c w vc = (G.restrict F).coloringWeight c w vc' := rfl
  have himg' : (fun M' ↦ ι '' M') '' (G.restrict F).matchingsOfColoring c vc' =
      G.matchingsOfColoring c vc := restrict_matchingsOfColoring_image G F c vc hM_in
  rw [hvc, Graph.coloringWeight_def, Graph.coloringWeight_def]
  have hfin : (Set.toFinite (G.matchingsOfColoring c vc)).toFinset =
      (Set.toFinite ((G.restrict F).matchingsOfColoring c vc')).toFinset.image
        (fun M' ↦ ι '' M') := by
    ext M; simp [← himg']
  rw [hfin, Finset.sum_image (fun _ _ _ _ h ↦
    (Set.inclusion_injective _).image_injective h)]
  refine Finset.sum_congr rfl fun M' _ ↦ ?_
  rw [Graph.matchingWeight_def, Graph.matchingWeight_def]
  have hfinM : (Set.toFinite (ι '' M')).toFinset = (Set.toFinite M').toFinset.image ι := by
    ext e; simp
  rw [hfinM, Finset.prod_image (fun _ _ _ _ h ↦ Set.inclusion_injective _ h)]

/-- Unified restriction invariance: if `G` is a GHZ graph and every matching realizing either a
monochromatic coloring or a coloring feasible in `G.restrict F` uses only edges in `F`, then
`G.restrict F` preserves every coloring weight of `(G, c, w)`. -/
theorem restrict_coloringWeight_eq_of_isGhzGraph (G : Graph V E) [Finite E(G)] (F : Set E)
    [Finite E(G.restrict F)] {c : E → ℕ} {w : E → ℂ} (hghz : G.IsGhzGraph c w)
    (hmono : ∀ vc : V(G) → ℕ, Graph.IsMonochromaticColoring vc →
      ∀ M ∈ G.matchingsOfColoring c vc, ∀ e ∈ M, e.1 ∈ F)
    (hfeas : ∀ vc : V(G) → ℕ, ((G.restrict F).matchingsOfColoring c vc).Nonempty →
      ∀ M ∈ G.matchingsOfColoring c vc, ∀ e ∈ M, e.1 ∈ F)
    (vc : V(G) → ℕ) :
    (G.restrict F).coloringWeight c w vc = G.coloringWeight c w vc := by
  by_cases hm : Graph.IsMonochromaticColoring vc
  · exact restrict_coloringWeight_eq G F c w vc (hmono vc hm)
  · rw [hghz.nonmonochromatic_weight_eq_zero hm]
    by_cases hne : ((G.restrict F).matchingsOfColoring c vc).Nonempty
    · rw [restrict_coloringWeight_eq G F c w vc (hfeas vc hne),
        hghz.nonmonochromatic_weight_eq_zero hm]
    · exact (G.restrict F).coloringWeight_eq_zero_of_empty c w
        (Set.not_nonempty_iff_eq_empty.1 hne)

private theorem restrict_isGhzGraph_and_dim (G H : Graph V E) [Finite E(G)] [Finite E(H)]
    (F : Set E) (hH : H = G.restrict F) {c : E → ℕ} {w : E → ℂ} (hghz : G.IsGhzGraph c w)
    (hmono : ∀ vc : V(G) → ℕ, Graph.IsMonochromaticColoring vc →
      ∀ M ∈ G.matchingsOfColoring c vc, ∀ e ∈ M, e.1 ∈ F)
    (hfeas : ∀ vc : V(G) → ℕ, ((G.restrict F).matchingsOfColoring c vc).Nonempty →
      ∀ M ∈ G.matchingsOfColoring c vc, ∀ e ∈ M, e.1 ∈ F) :
    H.IsGhzGraph c w ∧ H.ghzDimension c = G.ghzDimension c := by
  subst hH
  have hcw := restrict_coloringWeight_eq_of_isGhzGraph G F hghz hmono hfeas
  have hfeq : (G.restrict F).feasibleMonochromaticColorings c =
      G.feasibleMonochromaticColorings c := by
    ext vc
    have h1 := (G.restrict F).mem_feasibleMonochromaticColorings_iff c vc
    have h2 := G.mem_feasibleMonochromaticColorings_iff c vc
    refine h1.trans (Iff.trans ?_ h2.symm)
    refine ⟨fun ⟨hne, hm⟩ ↦ ⟨?_, hm⟩, fun ⟨hne, hm⟩ ↦ ⟨?_, hm⟩⟩
    · rw [← restrict_matchingsOfColoring_image G F c vc (hmono vc hm)]
      exact hne.image _
    · rw [← restrict_matchingsOfColoring_image G F c vc (hmono vc hm)] at hne
      exact Set.image_nonempty.1 hne
  refine ⟨(Graph.isGhzGraph_def _ _ _).2
    ⟨fun e he ↦ hghz.weight_ne_zero (Graph.restrict_le.edgeSet_mono he),
      fun vc hne hm ↦ ?_, fun vc hnm ↦ by rw [hcw vc, hghz.nonmonochromatic_weight_eq_zero hnm]⟩,
    by rw [Graph.ghzDimension_def, Graph.ghzDimension_def, hfeq]; rfl⟩
  rw [hcw vc]
  have hne' : (G.matchingsOfColoring c vc).Nonempty := by
    rw [← restrict_matchingsOfColoring_image G F c vc (hmono vc hm)]; exact hne.image _
  exact hghz.monochromatic_weight_eq_one hne' hm

private theorem mem_pruneRedundantColors_of_matching (G : Graph V E) (c : E → ℕ)
    {vc : V(G) → ℕ} {M : Set E(G)} (hM : M ∈ G.matchingsOfColoring c vc)
    {e : E(G)} (heM : e ∈ M) :
    ∃ x : V(G), G.Inc e.1 x.1 ∧ c e.1 = vc x := by
  obtain ⟨x, _, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.2
  have hx : x ∈ V(G) := hxy.left_mem
  have hM' := (G.mem_matchingsOfColoring_iff c vc M).1 hM
  obtain ⟨f, hfM, hfx, hfc⟩ := hM'.2 ⟨x, hx⟩
  have hef : e = f := (Graph.isPerfectMatching_def.1 hM'.1).1.eq_of_inc heM hfM hxy.inc_left hfx
  exact ⟨⟨x, hx⟩, hxy.inc_left, hef ▸ hfc⟩

private theorem pruneRedundantColors_hyps (G : Graph V E) (c : E → ℕ) :
    let F := {e ∈ E(G) | ¬ IsRedundantColor G c (c e)}
    (∀ vc : V(G) → ℕ, Graph.IsMonochromaticColoring vc →
      ∀ M ∈ G.matchingsOfColoring c vc, ∀ e ∈ M, e.1 ∈ F) ∧
    (∀ vc : V(G) → ℕ, ((G.restrict F).matchingsOfColoring c vc).Nonempty →
      ∀ M ∈ G.matchingsOfColoring c vc, ∀ e ∈ M, e.1 ∈ F) := by
  intro F
  refine ⟨fun vc hm M hM e heM ↦ ?_, fun vc ⟨M', hM'⟩ M hM e heM ↦ ?_⟩
  · obtain ⟨x, -, hce⟩ := mem_pruneRedundantColors_of_matching G c hM heM
    refine ⟨e.2, fun hemp ↦ ?_⟩
    rw [Graph.isMonochromaticColoring_def] at hm
    have hvc : vc = fun _ ↦ c e.1 := funext fun y ↦ (hm y x).trans hce.symm
    have hM' : M ∈ G.matchingsOfColoring c (fun _ ↦ c e.1) := hvc ▸ hM
    rw [isRedundantColor_def] at hemp
    rw [hemp] at hM'
    exact hM'
  · obtain ⟨x, -, hce⟩ := mem_pruneRedundantColors_of_matching G c hM heM
    obtain ⟨f, -, -, hfc⟩ := ((G.restrict F).mem_matchingsOfColoring_iff c vc M').1 hM' |>.2 x
    have hfF : ¬ IsRedundantColor G c (c f.1) := f.2.2.2
    exact ⟨e.2, (hce.trans hfc.symm) ▸ hfF⟩

/-- Deleting all redundant color classes from a GHZ graph preserves the GHZ property. -/
theorem pruneRedundantColors_isGhzGraph (G : Graph V E) [Finite E(G)] {c : E → ℕ} {w : E → ℂ}
    [Finite E(pruneRedundantColors G c)] (hghz : G.IsGhzGraph c w) :
    (pruneRedundantColors G c).IsGhzGraph c w :=
  (restrict_isGhzGraph_and_dim G (pruneRedundantColors G c) _ (pruneRedundantColors_def G c)
    hghz (pruneRedundantColors_hyps G c).1 (pruneRedundantColors_hyps G c).2).1

/-- Deleting all redundant color classes from a GHZ graph preserves its GHZ dimension. -/
theorem pruneRedundantColors_ghzDimension (G : Graph V E) [Finite E(G)] {c : E → ℕ} {w : E → ℂ}
    [Finite E(pruneRedundantColors G c)] (hghz : G.IsGhzGraph c w) :
    (pruneRedundantColors G c).ghzDimension c = G.ghzDimension c :=
  (restrict_isGhzGraph_and_dim G (pruneRedundantColors G c) _ (pruneRedundantColors_def G c)
    hghz (pruneRedundantColors_hyps G c).1 (pruneRedundantColors_hyps G c).2).2

/-- Every remaining edge in `pruneRedundantColors G c` belongs to a non-redundant color class
in `pruneRedundantColors G c`. -/
theorem pruneRedundantColors_no_redundant_color (G : Graph V E) (c : E → ℕ)
    {e : E} (he : e ∈ E(pruneRedundantColors G c)) :
    ¬ IsRedundantColor (pruneRedundantColors G c) c (c e) := by
  have hne : (G.matchingsOfColoring c (fun _ ↦ c e)).Nonempty :=
    Set.nonempty_iff_ne_empty.2 he.2.2
  have himg := restrict_matchingsOfColoring_image G {e ∈ E(G) | ¬ IsRedundantColor G c (c e)}
    c (fun _ ↦ c e) ((pruneRedundantColors_hyps G c).1 _ (Graph.isMonochromaticColoring_const _ _))
  rw [← himg] at hne
  exact Set.nonempty_iff_ne_empty.1 (Set.image_nonempty.1 hne)

private theorem matchingCoveredGraph_hyps (G : Graph V E) (c : E → ℕ) :
    ∀ vc : V(G) → ℕ, ∀ M ∈ G.matchingsOfColoring c vc, ∀ e ∈ M,
      e.1 ∈ {e ∈ E(G) | ¬ IsRedundantEdge G e} :=
  fun _ _ hM e heM ↦ ⟨e.2, fun hred ↦
    hred ⟨_, ((G.mem_matchingsOfColoring_iff c _ _).1 hM).1, e, heM, rfl⟩⟩

/-- Deleting all redundant edges from a GHZ graph preserves the GHZ property. -/
theorem matchingCoveredGraph_isGhzGraph (G : Graph V E) [Finite E(G)] {c : E → ℕ} {w : E → ℂ}
    [Finite E(matchingCoveredGraph G)] (hghz : G.IsGhzGraph c w) :
    (matchingCoveredGraph G).IsGhzGraph c w :=
  (restrict_isGhzGraph_and_dim G (matchingCoveredGraph G) _ (matchingCoveredGraph_def G)
    hghz (fun vc _ ↦ matchingCoveredGraph_hyps G c vc)
    (fun vc _ ↦ matchingCoveredGraph_hyps G c vc)).1

/-- Deleting all redundant edges from a GHZ graph preserves its GHZ dimension. -/
theorem matchingCoveredGraph_ghzDimension (G : Graph V E) [Finite E(G)] {c : E → ℕ} {w : E → ℂ}
    [Finite E(matchingCoveredGraph G)] (hghz : G.IsGhzGraph c w) :
    (matchingCoveredGraph G).ghzDimension c = G.ghzDimension c :=
  (restrict_isGhzGraph_and_dim G (matchingCoveredGraph G) _ (matchingCoveredGraph_def G)
    hghz (fun vc _ ↦ matchingCoveredGraph_hyps G c vc)
    (fun vc _ ↦ matchingCoveredGraph_hyps G c vc)).2

/-- Every edge of `matchingCoveredGraph G` is non-redundant in `matchingCoveredGraph G`. -/
theorem matchingCoveredGraph_no_redundant_edge (G : Graph V E)
    {e : E} (he : e ∈ E(matchingCoveredGraph G)) :
    ¬ IsRedundantEdge (matchingCoveredGraph G) e := by
  have hne : ∃ M : Set E(G), G.IsPerfectMatching M ∧ e ∈ Subtype.val '' M :=
    by_contra fun h ↦ he.2.2 h
  obtain ⟨M, hpm, e', he'M, rfl⟩ := hne
  let F := {e ∈ E(G) | ¬ IsRedundantEdge G e}
  let ι := Set.inclusion (Graph.restrict_le (G := G) (E₀ := F)).edgeSet_mono
  let M' : Set E(matchingCoveredGraph G) := {f | ι f ∈ M}
  have himg : ι '' M' = M := by
    ext f
    refine ⟨fun ⟨_, hf', h⟩ ↦ h ▸ hf', fun hfM ↦ ?_⟩
    exact ⟨⟨f.1, f.2, f.2, fun hred ↦ hred ⟨M, hpm, f, hfM, rfl⟩⟩, hfM, rfl⟩
  intro hred'
  exact hred' ⟨M', (restrict_isPerfectMatching_iff G F M').2 (himg.symm ▸ hpm),
    ⟨⟨e'.1, he⟩, he'M, rfl⟩⟩

/-- Passing to the matching-covered graph preserves the matching index: $\mu(\mathrm{mcg}(G)) =
\mu(G)$. -/
theorem matchingIndex_matchingCoveredGraph (G : Graph V E) [Finite E(G)]
    [Finite E(matchingCoveredGraph G)] :
    (matchingCoveredGraph G).matchingIndex = G.matchingIndex := by
  classical
  let F := {e ∈ E(G) | ¬ IsRedundantEdge G e}
  have : Finite E(G.restrict F) :=
    matchingCoveredGraph_def G ▸ ‹Finite E(matchingCoveredGraph G)›
  apply le_antisymm
  · obtain ⟨c, w, hghz, hc⟩ :=
      (matchingCoveredGraph G).exists_isGhzGraph_ghzDimension_eq_matchingIndex
    rw [← hc]
    let w' : E → ℂ := fun e ↦ if e ∈ E(matchingCoveredGraph G) then w e else 1
    have hcw_eq (vc : V(G) → ℕ) :
        (matchingCoveredGraph G).coloringWeight c w vc = G.coloringWeight c w' vc := by
      let vc' : V(matchingCoveredGraph G) → ℕ := fun v ↦ vc ⟨v.1, v.2⟩
      have hw_eq : (matchingCoveredGraph G).coloringWeight c w vc' =
          (matchingCoveredGraph G).coloringWeight c w' vc' := by
        rw [Graph.coloringWeight_def, Graph.coloringWeight_def]
        refine Finset.sum_congr rfl fun M _ ↦ ?_
        rw [Graph.matchingWeight_def, Graph.matchingWeight_def]
        exact Finset.prod_congr rfl fun e _ ↦ by simp [w', e.2]
      change (matchingCoveredGraph G).coloringWeight c w vc' = G.coloringWeight c w' vc
      rw [hw_eq]
      exact restrict_coloringWeight_eq G F c w' vc (matchingCoveredGraph_hyps G c vc)
    have hfeq : (matchingCoveredGraph G).feasibleMonochromaticColorings c =
        G.feasibleMonochromaticColorings c := by
      ext vc
      have h1 := (matchingCoveredGraph G).mem_feasibleMonochromaticColorings_iff c vc
      have h2 := G.mem_feasibleMonochromaticColorings_iff c vc
      refine h1.trans (Iff.trans ?_ h2.symm)
      refine ⟨fun ⟨hne, hm⟩ ↦ ⟨?_, hm⟩, fun ⟨hne, hm⟩ ↦ ⟨?_, hm⟩⟩
      · rw [← restrict_matchingsOfColoring_image G F c vc (matchingCoveredGraph_hyps G c vc)]
        exact hne.image _
      · rw [← restrict_matchingsOfColoring_image G F c vc (matchingCoveredGraph_hyps G c vc)] at hne
        exact Set.image_nonempty.1 hne
    have hghz' : G.IsGhzGraph c w' := by
      refine (Graph.isGhzGraph_def G c w').2
        ⟨fun e _ ↦ by dsimp [w']; split_ifs with h; exacts [hghz.weight_ne_zero h, one_ne_zero],
        fun vc hne hm ↦ ?_, fun vc hnm ↦ ?_⟩
      · rw [← hcw_eq vc]
        have hne' : ((matchingCoveredGraph G).matchingsOfColoring c vc).Nonempty := by
          rw [← restrict_matchingsOfColoring_image G F c vc (matchingCoveredGraph_hyps G c vc)]
            at hne
          exact Set.image_nonempty.1 hne
        exact hghz.monochromatic_weight_eq_one hne' hm
      · rw [← hcw_eq vc]; exact hghz.nonmonochromatic_weight_eq_zero hnm
    have hdim : (matchingCoveredGraph G).ghzDimension c = G.ghzDimension c := by
      rw [Graph.ghzDimension_def, Graph.ghzDimension_def, hfeq]; rfl
    exact hdim ▸ G.ghzDimension_le_matchingIndex hghz'
  · obtain ⟨c, w, hghz, hc⟩ := G.exists_isGhzGraph_ghzDimension_eq_matchingIndex
    rw [← hc, ← matchingCoveredGraph_ghzDimension G hghz]
    exact (matchingCoveredGraph G).ghzDimension_le_matchingIndex
      (matchingCoveredGraph_isGhzGraph G hghz)

/-- The skeleton matching index $\mu_{\mathrm{skel}}(H)$ of a simple graph `H`: the supremum in
`ℕ∞` of `G.matchingIndex` over all finite loopless multigraphs `G` on `V` whose underlying
adjacency relation is `H`. -/
noncomputable def matchingIndexSkel {V : Type u} (H : SimpleGraph V) : ℕ∞ :=
  ⨆ (E : Type u) (G : Graph V E) (_ : Finite E(G)) (_ : G.Loopless)
    (_ : V(G) = Set.univ) (_ : ∀ x y : V, G.Adj x y ↔ H.Adj x y),
    (G.matchingIndex : ℕ∞)

/-- Definitional unfolding of `matchingIndexSkel`. -/
theorem matchingIndexSkel_def {V : Type u} (H : SimpleGraph V) :
    matchingIndexSkel H =
      ⨆ (E : Type u) (G : Graph V E) (_ : Finite E(G)) (_ : G.Loopless)
        (_ : V(G) = Set.univ) (_ : ∀ x y : V, G.Adj x y ↔ H.Adj x y),
        (G.matchingIndex : ℕ∞) := by rfl

/-- Any finite loopless multigraph with skeleton `H` has matching index at most
`matchingIndexSkel H`. -/
theorem le_matchingIndexSkel {V E : Type u} {H : SimpleGraph V} (G : Graph V E) [Finite E(G)]
    [hloop : G.Loopless] (hV : V(G) = Set.univ) (hadj : ∀ x y : V, G.Adj x y ↔ H.Adj x y) :
    (G.matchingIndex : ℕ∞) ≤ matchingIndexSkel H := by
  rw [matchingIndexSkel_def]
  exact le_iSup_of_le E <| le_iSup_of_le G <| le_iSup_of_le ‹Finite E(G)› <|
    le_iSup_of_le hloop <| le_iSup_of_le hV <| le_iSup_of_le hadj le_rfl

/-- The skeleton matching index of $K_2$ is infinite: $\mu_{\mathrm{skel}}(K_2) = \infty$. -/
theorem matchingIndexSkel_top_fin_two :
    matchingIndexSkel (⊤ : SimpleGraph (Fin 2)) = ⊤ := by
  by_contra htop
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
  let B := Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin (n + 1)))
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hloop : B.Loopless :=
    ⟨fun e x hx ↦ h01 (by simp only [B, Graph.banana_isLoopAt] at hx; exact hx.2.2)⟩
  have hV : V(B) = Set.univ := Set.ext fun x ↦ by fin_cases x <;> simp [B]
  have hadj : ∀ x y : Fin 2, B.Adj x y ↔ (⊤ : SimpleGraph (Fin 2)).Adj x y := fun x y ↦ by
    fin_cases x <;> fin_cases y <;> simp [B, Graph.Adj]
  have hle : (B.matchingIndex : ℕ∞) ≤ matchingIndexSkel (⊤ : SimpleGraph (Fin 2)) :=
    le_matchingIndexSkel B hV hadj
  rw [Graph.matchingIndex_banana_eq (n + 1), ← hn, Nat.cast_le] at hle
  omega

end Reductions

/-! ### 3. Induced Coloring Weights and Factorization Observations -/

section Factorizations

variable {V : Type u} {E : Type v}

/-- An induced subgraph of a graph with finitely many edges has finitely many edges. -/
theorem finite_edgeSet_induce (G : Graph V E) [Finite E(G)] (S : Set V) :
    Finite E(G.induce S) :=
  ((Set.toFinite E(G)).subset fun _ h ↦
    let ⟨_, _, hlink, _, _⟩ := (Graph.edgeSet_induce G S).subset h; hlink.edge_mem).to_subtype

private theorem coloringWeight_congr_graph {G₁ G₂ : Graph V E} (h : G₁ = G₂)
    [Finite E(G₁)] [Finite E(G₂)] (c : E → ℕ) (w : E → ℂ)
    (vc₁ : V(G₁) → ℕ) (vc₂ : V(G₂) → ℕ)
    (hvc : ∀ v (hv₁ : v ∈ V(G₁)) (hv₂ : v ∈ V(G₂)), vc₁ ⟨v, hv₁⟩ = vc₂ ⟨v, hv₂⟩) :
    G₁.coloringWeight c w vc₁ = G₂.coloringWeight c w vc₂ := by
  subst h
  rename_i inst1 inst2
  rw [Subsingleton.elim inst1 inst2]
  congr 1
  ext ⟨v, hv⟩
  exact hvc v hv hv

/-- The monochromatic weight $w(\mathbf{i}_S)$ of color `i` on the induced subgraph `G[S]`. -/
noncomputable def inducedColoringWeight (G : Graph V E) [Finite E(G)] (c : E → ℕ) (w : E → ℂ)
    (S : Set V) (i : ℕ) : ℂ :=
  have := finite_edgeSet_induce G S
  (G.induce S).coloringWeight c w (fun _ ↦ i)

/-- Definitional unfolding of `inducedColoringWeight`. -/
theorem inducedColoringWeight_def (G : Graph V E) [Finite E(G)] (c : E → ℕ) (w : E → ℂ)
    (S : Set V) (i : ℕ) [Finite E(G.induce S)] :
    inducedColoringWeight G c w S i = (G.induce S).coloringWeight c w (fun _ ↦ i) := by rfl

/-- On the full vertex set `V(G)`, `inducedColoringWeight` equals `G.coloringWeight` for the
constant coloring. -/
@[simp]
theorem inducedColoringWeight_vertexSet (G : Graph V E) [Finite E(G)] (c : E → ℕ) (w : E → ℂ)
    (i : ℕ) :
    inducedColoringWeight G c w V(G) i = G.coloringWeight c w (fun _ ↦ i) := by
  have := finite_edgeSet_induce G V(G)
  rw [inducedColoringWeight_def]
  exact coloringWeight_congr_graph G.induce_vertexSet c w (fun _ ↦ i) (fun _ ↦ i)
    (fun _ _ _ ↦ rfl)

private theorem coloringWeight_eq_one_of_vertexSet_empty (G : Graph V E) [Finite E(G)] (c : E → ℕ)
    (w : E → ℂ) (vc : V(G) → ℕ) (hV : V(G) = ∅) :
    G.coloringWeight c w vc = 1 := by
  have : IsEmpty V(G) := ⟨fun v ↦ Set.eq_empty_iff_forall_notMem.1 hV v.1 v.2⟩
  have : IsEmpty E(G) := ⟨fun e ↦ let ⟨x, _, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.2
    Set.eq_empty_iff_forall_notMem.1 hV x hxy.left_mem⟩
  have hmc : G.matchingsOfColoring c vc = {∅} := by
    ext M
    rw [Graph.mem_matchingsOfColoring_iff]
    exact ⟨fun _ ↦ Set.eq_empty_of_isEmpty M,
      fun h ↦ h ▸ ⟨Graph.isPerfectMatching_empty_iff.mpr hV, fun v ↦ isEmptyElim v⟩⟩
  rw [G.coloringWeight_eq_single c w hmc, G.matchingWeight_empty]

/-- The induced monochromatic weight on the empty vertex set is `1`. -/
@[simp]
theorem inducedColoringWeight_empty (G : Graph V E) [Finite E(G)] (c : E → ℕ) (w : E → ℂ)
    (i : ℕ) :
    inducedColoringWeight G c w ∅ i = 1 := by
  have := finite_edgeSet_induce G ∅
  rw [inducedColoringWeight_def]
  exact coloringWeight_eq_one_of_vertexSet_empty (G.induce ∅) c w (fun _ ↦ i) rfl

/-- If `inducedColoringWeight G c w S i ≠ 0`, then `G[S]` has a color-`i` perfect matching. -/
theorem exists_pm_of_inducedColoringWeight_ne_zero (G : Graph V E) [Finite E(G)] (c : E → ℕ)
    (w : E → ℂ) {S : Set V} {i : ℕ} (h : inducedColoringWeight G c w S i ≠ 0) :
    ((G.induce S).matchingsOfColoring c (fun _ ↦ i)).Nonempty := by
  have := finite_edgeSet_induce G S
  rw [inducedColoringWeight_def] at h
  exact Set.nonempty_iff_ne_empty.2 fun hemp ↦
    h ((G.induce S).coloringWeight_eq_zero_of_empty c w hemp)

/-- On a two-element set `{u, v}` with `u ≠ v`, `inducedColoringWeight G c w {u, v} i` is the sum
of weights of color-`i` edges linking `u` and `v`. -/
theorem inducedColoringWeight_pair (G : Graph V E) [Finite E(G)] (c : E → ℕ) (w : E → ℂ)
    {u v : V} (huv : u ≠ v) (i : ℕ) :
    let hF : ({e : E | G.IsLink e u v ∧ c e = i}).Finite :=
      (Set.toFinite E(G)).subset fun _ h ↦ h.1.edge_mem
    inducedColoringWeight G c w {u, v} i = ∑ e ∈ hF.toFinset, w e := by
  classical
  intro hF
  have := finite_edgeSet_induce G {u, v}
  rw [inducedColoringWeight_def, Graph.coloringWeight_def]
  have hu : u ∈ V(G.induce {u, v}) := Or.inl rfl
  have hv : v ∈ V(G.induce {u, v}) := Or.inr rfl
  have hmem_ind {e : E} (he : G.IsLink e u v) : e ∈ E(G.induce {u, v}) := by
    rw [Graph.edgeSet_induce]; exact ⟨u, v, he, hu, hv⟩
  refine Finset.sum_bij'
    (fun M hM ↦ (Classical.choose (((G.induce {u, v}).mem_matchingsOfColoring_iff c
      (fun _ ↦ i) M).1 ((Set.Finite.mem_toFinset _).1 hM) |>.2 ⟨u, hu⟩)).1)
    (fun e he ↦ {⟨e, hmem_ind ((Set.Finite.mem_toFinset hF).1 he).1⟩})
    ?_ ?_ ?_ ?_ ?_
  · intro M hM
    rw [Set.Finite.mem_toFinset] at hM ⊢
    have hM' := ((G.induce {u, v}).mem_matchingsOfColoring_iff c (fun _ ↦ i) M).1 hM
    set e := Classical.choose (hM'.2 ⟨u, hu⟩)
    obtain ⟨heM, heu, hec⟩ := Classical.choose_spec (hM'.2 ⟨u, hu⟩)
    obtain ⟨y, hy⟩ := heu
    have hy_ne : y ≠ u :=
      fun hyu ↦ (Graph.isPerfectMatching_def.1 hM'.1).1.not_isLoopAt heM u (hyu ▸ hy)
    have hy_eq : y = v := (hy.2.2).elim (fun h ↦ absurd h hy_ne) id
    exact ⟨hy_eq ▸ hy.1, hec⟩
  · intro e he
    rw [Set.Finite.mem_toFinset] at he ⊢
    let e' : E(G.induce {u, v}) := ⟨e, hmem_ind he.1⟩
    have hlink : (G.induce {u, v}).IsLink e' u v := ⟨he.1, hu, hv⟩
    rw [Graph.mem_matchingsOfColoring_iff]
    refine ⟨Graph.isPerfectMatching_def.2 ⟨Graph.isMatching_def.2 ⟨?_, ?_⟩, fun x ↦ ?_⟩,
      fun x ↦ ?_⟩
    · rintro _ rfl x hx
      have hx' : (G.induce {u, v}).IsLink e' x x := hx
      have hux : u = x := (hlink.left_eq_or_eq hx').elim id id
      subst hux
      exact huv (hlink.right_unique hx').symm
    · rintro _ rfl _ rfl hne; exact (hne rfl).elim
    · obtain ⟨x, hx⟩ := x
      rcases hx with rfl | rfl
      exacts [⟨e', rfl, hlink.inc_left⟩, ⟨e', rfl, hlink.inc_right⟩]
    · obtain ⟨x, hx⟩ := x
      rcases hx with rfl | rfl
      exacts [⟨e', rfl, hlink.inc_left, he.2⟩, ⟨e', rfl, hlink.inc_right, he.2⟩]
  · intro M hM
    rw [Set.Finite.mem_toFinset] at hM
    have hM' := ((G.induce {u, v}).mem_matchingsOfColoring_iff c (fun _ ↦ i) M).1 hM
    have hmatch := (Graph.isPerfectMatching_def.1 hM'.1).1
    set e := Classical.choose (hM'.2 ⟨u, hu⟩)
    obtain ⟨heM, heu, -⟩ := Classical.choose_spec (hM'.2 ⟨u, hu⟩)
    ext f
    refine ⟨fun hf ↦ ?_, fun hfM ↦ ?_⟩
    · rw [Set.mem_singleton_iff.1 hf]; exact heM
    · obtain ⟨x, y, hxy⟩ := (G.induce {u, v}).exists_isLink_of_mem_edgeSet f.2
      have hfu : (G.induce {u, v}).Inc f.1 u := by
        rcases Set.mem_insert_iff.1 hxy.2.1 with hxu | hxv
        · exact hxu ▸ hxy.inc_left
        · have hxv' : x = v := Set.mem_singleton_iff.1 hxv
          rcases Set.mem_insert_iff.1 hxy.2.2 with hyu | hyv
          · exact hyu ▸ hxy.inc_right
          · have hyv' : y = v := Set.mem_singleton_iff.1 hyv
            have hloop : (G.induce {u, v}).IsLoopAt f.1 v := by
              have h1 := hxy.1; rw [hxv', hyv'] at h1; exact ⟨h1, hv, hv⟩
            exact absurd hloop (hmatch.not_isLoopAt hfM v)
      exact Set.mem_singleton_iff.2 (hmatch.eq_of_inc hfM heM hfu heu)
  · intro e he
    have he' := (Set.Finite.mem_toFinset hF).1 he
    have hM : ({⟨e, hmem_ind he'.1⟩} : Set E(G.induce {u, v})) ∈
        (G.induce {u, v}).matchingsOfColoring c (fun _ ↦ i) := by
      let e' : E(G.induce {u, v}) := ⟨e, hmem_ind he'.1⟩
      have hlink : (G.induce {u, v}).IsLink e' u v := ⟨he'.1, hu, hv⟩
      rw [Graph.mem_matchingsOfColoring_iff]
      refine ⟨Graph.isPerfectMatching_def.2 ⟨Graph.isMatching_def.2 ⟨?_, ?_⟩, fun x ↦ ?_⟩,
        fun x ↦ ?_⟩
      · rintro _ rfl x hx
        have hux : u = x := (hlink.left_eq_or_eq hx).elim id id
        subst hux
        exact huv (hlink.right_unique hx).symm
      · rintro _ rfl _ rfl hne; exact (hne rfl).elim
      · obtain ⟨x, hx⟩ := x
        rcases hx with rfl | rfl
        exacts [⟨e', rfl, hlink.inc_left⟩, ⟨e', rfl, hlink.inc_right⟩]
      · obtain ⟨x, hx⟩ := x
        rcases hx with rfl | rfl
        exacts [⟨e', rfl, hlink.inc_left, he'.2⟩, ⟨e', rfl, hlink.inc_right, he'.2⟩]
    have hM' := ((G.induce {u, v}).mem_matchingsOfColoring_iff c (fun _ ↦ i) _).1 hM
    have hspec := (Classical.choose_spec (hM'.2 ⟨u, hu⟩)).1
    exact congrArg Subtype.val (Set.mem_singleton_iff.1 hspec)
  · intro M hM
    rw [Set.Finite.mem_toFinset] at hM
    have hM' := ((G.induce {u, v}).mem_matchingsOfColoring_iff c (fun _ ↦ i) M).1 hM
    have hmatch := (Graph.isPerfectMatching_def.1 hM'.1).1
    set e := Classical.choose (hM'.2 ⟨u, hu⟩)
    obtain ⟨heM, heu, -⟩ := Classical.choose_spec (hM'.2 ⟨u, hu⟩)
    have hMeq : M = {e} := Set.eq_singleton_iff_unique_mem.2 ⟨heM, fun f hfM ↦ by
      obtain ⟨x, y, hxy⟩ := (G.induce {u, v}).exists_isLink_of_mem_edgeSet f.2
      have hfu : (G.induce {u, v}).Inc f.1 u := by
        rcases Set.mem_insert_iff.1 hxy.2.1 with hxu | hxv
        · exact hxu ▸ hxy.inc_left
        · have hxv' : x = v := Set.mem_singleton_iff.1 hxv
          rcases Set.mem_insert_iff.1 hxy.2.2 with hyu | hyv
          · exact hyu ▸ hxy.inc_right
          · have hyv' : y = v := Set.mem_singleton_iff.1 hyv
            have hloop : (G.induce {u, v}).IsLoopAt f.1 v := by
              have h1 := hxy.1; rw [hxv', hyv'] at h1; exact ⟨h1, hv, hv⟩
            exact absurd hloop (hmatch.not_isLoopAt hfM v)
      exact hmatch.eq_of_inc hfM heM hfu heu⟩
    rw [hMeq, Graph.matchingWeight_def]
    simp

/-- When `e` is the unique color-`i` edge between distinct vertices `u` and `v`,
`inducedColoringWeight G c w {u, v} i = w e`. -/
theorem inducedColoringWeight_pair_of_unique (G : Graph V E) [Finite E(G)] (c : E → ℕ)
    (w : E → ℂ) {u v : V} (huv : u ≠ v) {i : ℕ} {e : E} (he : G.IsLink e u v) (hc : c e = i)
    (huniq : ∀ f, G.IsLink f u v → c f = i → f = e) :
    inducedColoringWeight G c w {u, v} i = w e := by
  classical
  rw [inducedColoringWeight_pair G c w huv i]
  refine Finset.sum_eq_single_of_mem e ((Set.Finite.mem_toFinset _).2 ⟨he, hc⟩) fun f hf hfe ↦ ?_
  have hf' := (Set.Finite.mem_toFinset _).1 hf
  exact absurd (huniq f hf'.1 hf'.2) hfe

private theorem induce_induce_of_subset (G : Graph V E) {A B : Set V} (hAB : A ⊆ B) :
    (G.induce B).induce A = G.induce A := by
  refine Graph.ext rfl fun e x y ↦ ?_
  simp only [Graph.induce_isLink]
  exact ⟨fun ⟨⟨h, _, _⟩, hx, hy⟩ ↦ ⟨h, hx, hy⟩, fun ⟨h, hx, hy⟩ ↦ ⟨⟨h, hAB hx, hAB hy⟩, hx, hy⟩⟩

private theorem inducedColoringWeight_induce_of_subset (G : Graph V E) [Finite E(G)]
    {A B : Set V} (c : E → ℕ) (w : E → ℂ) (hAB : A ⊆ B) [Finite E(G.induce B)] (i : ℕ) :
    inducedColoringWeight (G.induce B) c w A i = inducedColoringWeight G c w A i := by
  have := finite_edgeSet_induce (G.induce B) A
  have := finite_edgeSet_induce G A
  rw [inducedColoringWeight_def, inducedColoringWeight_def]
  exact coloringWeight_congr_graph (induce_induce_of_subset G hAB) c w (fun _ ↦ i) (fun _ ↦ i)
    (fun _ _ _ ↦ rfl)

private theorem coloringWeight_split_two (G : Graph V E) [Finite E(G)] (c : E → ℕ) (w : E → ℂ)
    (vc : V(G) → ℕ) {A B : Set V} [Finite E(G.induce A)] [Finite E(G.induce B)]
    (hAB : Disjoint A B) (hU : A ∪ B = V(G))
    (hno : ∀ e x y, G.IsLink e x y → (hx : x ∈ V(G)) → (hy : y ∈ V(G)) →
      x ∈ A → y ∈ B → ¬ (c e = vc ⟨x, hx⟩ ∧ c e = vc ⟨y, hy⟩)) :
    G.coloringWeight c w vc =
      (G.induce A).coloringWeight c w (fun v ↦ vc ⟨v.1, hU ▸ Or.inl v.2⟩) *
      (G.induce B).coloringWeight c w (fun v ↦ vc ⟨v.1, hU ▸ Or.inr v.2⟩) := by
  classical
  have hAV : A ⊆ V(G) := fun _ hx ↦ hU ▸ Or.inl hx
  have hBV : B ⊆ V(G) := fun _ hx ↦ hU ▸ Or.inr hx
  let ιA := Set.inclusion (G.induce_le hAV).edgeSet_mono
  let ιB := Set.inclusion (G.induce_le hBV).edgeSet_mono
  let vcA : V(G.induce A) → ℕ := fun v ↦ vc ⟨v.1, hU ▸ Or.inl v.2⟩
  let vcB : V(G.induce B) → ℕ := fun v ↦ vc ⟨v.1, hU ▸ Or.inr v.2⟩
  have hdisjE : ∀ (eA : E(G.induce A)) (eB : E(G.induce B)), ιA eA ≠ ιB eB := by
    intro eA eB h
    obtain ⟨x, _, hxy, hxA, _⟩ := (Graph.edgeSet_induce G A).subset eA.2
    obtain ⟨x', y', hxy', hx'B, hy'B⟩ := (Graph.edgeSet_induce G B).subset eB.2
    have heq : eA.1 = eB.1 := congrArg Subtype.val h
    rcases (heq ▸ hxy).left_eq_or_eq hxy' with rfl | rfl
    exacts [hAB.notMem_of_mem_left hxA hx'B, hAB.notMem_of_mem_left hxA hy'B]
  change G.coloringWeight c w vc =
    (G.induce A).coloringWeight c w vcA * (G.induce B).coloringWeight c w vcB
  rw [Graph.coloringWeight_def, Graph.coloringWeight_def, Graph.coloringWeight_def,
    Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ ↦ (ιA '' p.1) ∪ (ιB '' p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨M₁, M₂⟩ hp
    obtain ⟨hM₁, hM₂⟩ := Finset.mem_product.1 hp
    rw [Set.Finite.mem_toFinset] at hM₁ hM₂ ⊢
    rw [Graph.mem_matchingsOfColoring_iff] at hM₁ hM₂ ⊢
    have hI₁ : G.IsMatching (ιA '' M₁) :=
      (Graph.isPerfectMatching_def.1 hM₁.1).1.image_inclusion (G.induce_le hAV)
    have hI₂ : G.IsMatching (ιB '' M₂) :=
      (Graph.isPerfectMatching_def.1 hM₂.1).1.image_inclusion (G.induce_le hBV)
    have hsupp : Disjoint (G.matchingSupport (ιA '' M₁)) (G.matchingSupport (ιB '' M₂)) := by
      refine Set.disjoint_left.2 fun x hx₁ hx₂ ↦ ?_
      obtain ⟨_, ⟨e₁, -, rfl⟩, ⟨y₁, h₁⟩⟩ := Graph.mem_matchingSupport.1 hx₁
      obtain ⟨_, ⟨e₂, -, rfl⟩, ⟨y₂, h₂⟩⟩ := Graph.mem_matchingSupport.1 hx₂
      obtain ⟨a₁, b₁, hab₁, ha₁, hb₁⟩ := (Graph.edgeSet_induce G A).subset e₁.2
      obtain ⟨a₂, b₂, hab₂, ha₂, hb₂⟩ := (Graph.edgeSet_induce G B).subset e₂.2
      have hxA : x ∈ A := (h₁.left_eq_or_eq hab₁).elim (· ▸ ha₁) (· ▸ hb₁)
      have hxB : x ∈ B := (h₂.left_eq_or_eq hab₂).elim (· ▸ ha₂) (· ▸ hb₂)
      exact hAB.notMem_of_mem_left hxA hxB
    have hM_union : G.IsMatching ((ιA '' M₁) ∪ (ιB '' M₂)) := by
      rw [Graph.isMatching_def] at hI₁ hI₂ ⊢
      refine ⟨fun e he x hx ↦ he.elim (fun h ↦ hI₁.1 e h x hx) (fun h ↦ hI₂.1 e h x hx),
        fun e he f hf hef x ⟨hex, hfx⟩ ↦ ?_⟩
      rcases he with he | he <;> rcases hf with hf | hf
      exacts [hI₁.2 e he f hf hef x ⟨hex, hfx⟩,
        hsupp.notMem_of_mem_left (Graph.mem_matchingSupport.2 ⟨_, he, hex⟩)
          (Graph.mem_matchingSupport.2 ⟨_, hf, hfx⟩),
        hsupp.notMem_of_mem_right (Graph.mem_matchingSupport.2 ⟨_, he, hex⟩)
          (Graph.mem_matchingSupport.2 ⟨_, hf, hfx⟩),
        hI₂.2 e he f hf hef x ⟨hex, hfx⟩]
    have hcov (v : V(G)) : ∃ e ∈ (ιA '' M₁) ∪ (ιB '' M₂), G.Inc e.1 v.1 ∧ c e.1 = vc v := by
      have hvU : v.1 ∈ A ∪ B := by rw [hU]; exact v.2
      rcases hvU with hvA | hvB
      · obtain ⟨e, he, ⟨y, hy⟩, hce⟩ := hM₁.2 ⟨v.1, hvA⟩
        exact ⟨ιA e, Or.inl ⟨e, he, rfl⟩, ⟨y, hy.1⟩, hce⟩
      · obtain ⟨e, he, ⟨y, hy⟩, hce⟩ := hM₂.2 ⟨v.1, hvB⟩
        exact ⟨ιB e, Or.inr ⟨e, he, rfl⟩, ⟨y, hy.1⟩, hce⟩
    exact ⟨Graph.isPerfectMatching_def.2 ⟨hM_union, fun v ↦
      let ⟨e, he, hev, _⟩ := hcov v; ⟨e, he, hev⟩⟩, hcov⟩
  · rintro ⟨M₁, M₂⟩ _ ⟨N₁, N₂⟩ _ heq
    have h1 : M₁ = N₁ := by
      ext e
      have : ιA e ∈ (ιA '' M₁) ∪ (ιB '' M₂) ↔ ιA e ∈ (ιA '' N₁) ∪ (ιB '' N₂) := by rw [heq]
      simp only [Set.mem_union, Set.mem_image] at this
      constructor
      · intro heM₁
        rcases this.1 (Or.inl ⟨e, heM₁, rfl⟩) with ⟨e', he', heq'⟩ | ⟨e', -, heq'⟩
        · exact Set.inclusion_injective _ heq' ▸ he'
        · exact absurd heq'.symm (hdisjE e e')
      · intro heN₁
        rcases this.2 (Or.inl ⟨e, heN₁, rfl⟩) with ⟨e', he', heq'⟩ | ⟨e', -, heq'⟩
        · exact Set.inclusion_injective _ heq' ▸ he'
        · exact absurd heq'.symm (hdisjE e e')
    have h2 : M₂ = N₂ := by
      ext e
      have : ιB e ∈ (ιA '' M₁) ∪ (ιB '' M₂) ↔ ιB e ∈ (ιA '' N₁) ∪ (ιB '' N₂) := by rw [heq]
      simp only [Set.mem_union, Set.mem_image] at this
      constructor
      · intro heM₂
        rcases this.1 (Or.inr ⟨e, heM₂, rfl⟩) with ⟨e', -, heq'⟩ | ⟨e', he', heq'⟩
        · exact absurd heq' (hdisjE e' e)
        · exact Set.inclusion_injective _ heq' ▸ he'
      · intro heN₂
        rcases this.2 (Or.inr ⟨e, heN₂, rfl⟩) with ⟨e', -, heq'⟩ | ⟨e', he', heq'⟩
        · exact absurd heq' (hdisjE e' e)
        · exact Set.inclusion_injective _ heq' ▸ he'
    exact Prod.ext h1 h2
  · intro M hM
    rw [Set.Finite.mem_toFinset] at hM
    have hM' := (G.mem_matchingsOfColoring_iff c vc M).1 hM
    have hmatch := (Graph.isPerfectMatching_def.1 hM'.1).1
    let M₁ : Set E(G.induce A) := {e | ιA e ∈ M}
    let M₂ : Set E(G.induce B) := {e | ιB e ∈ M}
    have hedge_split {e : E(G)} (heM : e ∈ M) : e.1 ∈ E(G.induce A) ∨ e.1 ∈ E(G.induce B) := by
      obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.2
      have hxV : x ∈ V(G) := hxy.left_mem
      have hyV : y ∈ V(G) := hxy.right_mem
      obtain ⟨fx, hfxM, hfx, hfxc⟩ := hM'.2 ⟨x, hxV⟩
      obtain ⟨fy, hfyM, hfy, hfyc⟩ := hM'.2 ⟨y, hyV⟩
      have hcex : c e.1 = vc ⟨x, hxV⟩ :=
        congrArg (fun g : E(G) ↦ c g.1) (hmatch.eq_of_inc heM hfxM hxy.inc_left hfx) |>.trans hfxc
      have hcey : c e.1 = vc ⟨y, hyV⟩ :=
        congrArg (fun g : E(G) ↦ c g.1) (hmatch.eq_of_inc heM hfyM hxy.inc_right hfy) |>.trans hfyc
      have hxU : x ∈ A ∪ B := by rw [hU]; exact hxV
      have hyU : y ∈ A ∪ B := by rw [hU]; exact hyV
      rcases hxU with hxA | hxB <;> rcases hyU with hyA | hyB
      · exact Or.inl ((Graph.edgeSet_induce G A).symm ▸ ⟨x, y, hxy, hxA, hyA⟩)
      · exact absurd ⟨hcex, hcey⟩ (hno e.1 x y hxy hxV hyV hxA hyB)
      · exact absurd ⟨hcey, hcex⟩ (hno e.1 y x hxy.symm hyV hxV hyA hxB)
      · exact Or.inr ((Graph.edgeSet_induce G B).symm ▸ ⟨x, y, hxy, hxB, hyB⟩)
    have hM₁_mem : M₁ ∈ (G.induce A).matchingsOfColoring c vcA := by
      have hcov₁ (v : V(G.induce A)) : ∃ e ∈ M₁, (G.induce A).Inc e.1 v.1 ∧ c e.1 = vcA v := by
        obtain ⟨e, heM, ⟨y, hy⟩, hce⟩ := hM'.2 ⟨v.1, hAV v.2⟩
        rcases hedge_split heM with heA | heB
        · obtain ⟨x', y', hxy', hx'A, hy'A⟩ := (Graph.edgeSet_induce G A).subset heA
          have hyA : y ∈ A := (hy.symm.left_eq_or_eq hxy').elim (· ▸ hx'A) (· ▸ hy'A)
          exact ⟨⟨e.1, heA⟩, heM, ⟨y, hy, v.2, hyA⟩, hce⟩
        · obtain ⟨x', y', hxy', hx'B, hy'B⟩ := (Graph.edgeSet_induce G B).subset heB
          have hvB : v.1 ∈ B := (hy.left_eq_or_eq hxy').elim (· ▸ hx'B) (· ▸ hy'B)
          exact absurd hvB (hAB.notMem_of_mem_left v.2)
      rw [Graph.mem_matchingsOfColoring_iff]
      refine ⟨Graph.isPerfectMatching_def.2 ⟨Graph.isMatching_def.2 ⟨?_, ?_⟩, fun v ↦
        let ⟨e, he, hev, _⟩ := hcov₁ v; ⟨e, he, hev⟩⟩, hcov₁⟩
      · intro e he x hx; exact hmatch.not_isLoopAt he x hx.1
      · intro e he f hf hef x ⟨hex, hfx⟩
        exact hef (Set.inclusion_injective _ (hmatch.eq_of_inc he hf
          (Graph.Inc.mono (G.induce_le hAV) hex) (Graph.Inc.mono (G.induce_le hAV) hfx)))
    have hM₂_mem : M₂ ∈ (G.induce B).matchingsOfColoring c vcB := by
      have hcov₂ (v : V(G.induce B)) : ∃ e ∈ M₂, (G.induce B).Inc e.1 v.1 ∧ c e.1 = vcB v := by
        obtain ⟨e, heM, ⟨y, hy⟩, hce⟩ := hM'.2 ⟨v.1, hBV v.2⟩
        rcases hedge_split heM with heA | heB
        · obtain ⟨x', y', hxy', hx'A, hy'A⟩ := (Graph.edgeSet_induce G A).subset heA
          have hvA : v.1 ∈ A := (hy.left_eq_or_eq hxy').elim (· ▸ hx'A) (· ▸ hy'A)
          exact absurd v.2 (hAB.notMem_of_mem_left hvA)
        · obtain ⟨x', y', hxy', hx'B, hy'B⟩ := (Graph.edgeSet_induce G B).subset heB
          have hyB : y ∈ B := (hy.symm.left_eq_or_eq hxy').elim (· ▸ hx'B) (· ▸ hy'B)
          exact ⟨⟨e.1, heB⟩, heM, ⟨y, hy, v.2, hyB⟩, hce⟩
      rw [Graph.mem_matchingsOfColoring_iff]
      refine ⟨Graph.isPerfectMatching_def.2 ⟨Graph.isMatching_def.2 ⟨?_, ?_⟩, fun v ↦
        let ⟨e, he, hev, _⟩ := hcov₂ v; ⟨e, he, hev⟩⟩, hcov₂⟩
      · intro e he x hx; exact hmatch.not_isLoopAt he x hx.1
      · intro e he f hf hef x ⟨hex, hfx⟩
        exact hef (Set.inclusion_injective _ (hmatch.eq_of_inc he hf
          (Graph.Inc.mono (G.induce_le hBV) hex) (Graph.Inc.mono (G.induce_le hBV) hfx)))
    refine ⟨(M₁, M₂), Finset.mem_product.2
      ⟨(Set.Finite.mem_toFinset _).2 hM₁_mem, (Set.Finite.mem_toFinset _).2 hM₂_mem⟩, ?_⟩
    ext e
    refine ⟨fun h ↦ h.elim (fun ⟨_, h', hfe⟩ ↦ hfe ▸ h') (fun ⟨_, h', hfe⟩ ↦ hfe ▸ h'),
      fun heM ↦ ?_⟩
    rcases hedge_split heM with heA | heB
    · exact Or.inl ⟨⟨e.1, heA⟩, heM, rfl⟩
    · exact Or.inr ⟨⟨e.1, heB⟩, heM, rfl⟩
  · rintro ⟨M₁, M₂⟩ _
    rw [Graph.matchingWeight_def, Graph.matchingWeight_def, Graph.matchingWeight_def]
    have hdisj : Disjoint ((Set.toFinite M₁).toFinset.image ιA)
        ((Set.toFinite M₂).toFinset.image ιB) := by
      refine Finset.disjoint_left.2 fun _ h₁ h₂ ↦ ?_
      obtain ⟨e₁, -, rfl⟩ := Finset.mem_image.1 h₁
      obtain ⟨e₂, -, h⟩ := Finset.mem_image.1 h₂
      exact hdisjE e₁ e₂ h.symm
    have hfinU : (Set.toFinite ((ιA '' M₁) ∪ (ιB '' M₂))).toFinset =
        (Set.toFinite M₁).toFinset.image ιA ∪ (Set.toFinite M₂).toFinset.image ιB := by
      ext e; simp
    rw [hfinU, Finset.prod_union hdisj,
      Finset.prod_image (fun _ _ _ _ h ↦ Set.inclusion_injective _ h),
      Finset.prod_image (fun _ _ _ _ h ↦ Set.inclusion_injective _ h)]

private theorem coloringWeight_eq_prod_partition {κ : Type*} (s : Finset κ)
    {G : Graph V E} [Finite E(G)] (c : E → ℕ) (w : E → ℂ) (vc : V(G) → ℕ)
    (S : κ → Set V) (col : κ → ℕ)
    (hsub : ∀ j ∈ s, S j ⊆ V(G))
    (hdisj : ∀ j₁ ∈ s, ∀ j₂ ∈ s, j₁ ≠ j₂ → Disjoint (S j₁) (S j₂))
    (hcov : ∀ v ∈ V(G), ∃ j ∈ s, v ∈ S j)
    (hvc : ∀ j ∈ s, ∀ v : V(G), v.1 ∈ S j → vc v = col j)
    (hno : ∀ e x y, G.IsLink e x y → ∀ j₁ ∈ s, ∀ j₂ ∈ s,
      x ∈ S j₁ → y ∈ S j₂ → c e = col j₁ → c e = col j₂ → j₁ = j₂) :
    G.coloringWeight c w vc = ∏ j ∈ s, inducedColoringWeight G c w (S j) (col j) := by
  classical
  induction s using Finset.induction_on generalizing G with
  | empty =>
    have hemp : V(G) = ∅ := Set.eq_empty_of_forall_notMem fun v hv ↦ by
      obtain ⟨j, hj, _⟩ := hcov v hv; exact Finset.notMem_empty j hj
    rw [Finset.prod_empty, coloringWeight_eq_one_of_vertexSet_empty G c w vc hemp]
  | insert a s ha ih =>
    let B : Set V := ⋃ j ∈ s, S j
    have hAB : Disjoint (S a) B := by
      refine Set.disjoint_left.2 fun x hxA hxB ↦ ?_
      obtain ⟨_, ⟨j, rfl⟩, ⟨_, ⟨hj, rfl⟩, hxj⟩⟩ := hxB
      exact (hdisj a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)
        (fun h ↦ ha (h ▸ hj))).notMem_of_mem_left hxA hxj
    have hU : S a ∪ B = V(G) := by
      ext v
      refine ⟨fun hv ↦ hv.elim (fun h ↦ hsub a (Finset.mem_insert_self a s) h)
        (fun h ↦ let ⟨_, ⟨j, rfl⟩, ⟨_, ⟨hj, rfl⟩, hvj⟩⟩ := h
          hsub j (Finset.mem_insert_of_mem hj) hvj),
        fun hv ↦ ?_⟩
      obtain ⟨j, hj, hvj⟩ := hcov v hv
      rcases Finset.mem_insert.1 hj with rfl | hjs
      · exact Or.inl hvj
      · exact Or.inr (Set.mem_biUnion hjs hvj)
    have hno2 : ∀ e x y, G.IsLink e x y → (hx : x ∈ V(G)) → (hy : y ∈ V(G)) →
        x ∈ S a → y ∈ B → ¬ (c e = vc ⟨x, hx⟩ ∧ c e = vc ⟨y, hy⟩) := by
      intro e x y hxy hx hy hxA hyB ⟨hcx, hcy⟩
      obtain ⟨_, ⟨j, rfl⟩, ⟨_, ⟨hj, rfl⟩, hyj⟩⟩ := hyB
      have hcx' : c e = col a := hcx.trans (hvc a (Finset.mem_insert_self a s) ⟨x, hx⟩ hxA)
      have hcy' : c e = col j := hcy.trans (hvc j (Finset.mem_insert_of_mem hj) ⟨y, hy⟩ hyj)
      exact ha ((hno e x y hxy a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)
        hxA hyj hcx' hcy') ▸ hj)
    have := finite_edgeSet_induce G (S a)
    have := finite_edgeSet_induce G B
    rw [coloringWeight_split_two G c w vc hAB hU hno2, Finset.prod_insert ha]
    have hfirst : (G.induce (S a)).coloringWeight c w (fun v ↦ vc ⟨v.1, hU ▸ Or.inl v.2⟩) =
        inducedColoringWeight G c w (S a) (col a) := by
      rw [inducedColoringWeight_def]
      congr 1
      ext v
      exact hvc a (Finset.mem_insert_self a s) ⟨v.1, hU ▸ Or.inl v.2⟩ v.2
    rw [hfirst]
    congr 1
    have hIH := ih (G := G.induce B) (vc := fun v ↦ vc ⟨v.1, hU ▸ Or.inr v.2⟩)
      (fun j hj x hx ↦ Set.mem_biUnion hj hx)
      (fun j₁ hj₁ j₂ hj₂ hne ↦ hdisj j₁ (Finset.mem_insert_of_mem hj₁) j₂
        (Finset.mem_insert_of_mem hj₂) hne)
      (fun v hv ↦ let ⟨_, ⟨j, rfl⟩, ⟨_, ⟨hj, rfl⟩, hvj⟩⟩ := hv; ⟨j, hj, hvj⟩)
      (fun j hj v hv ↦ hvc j (Finset.mem_insert_of_mem hj) ⟨v.1, hU ▸ Or.inr v.2⟩ hv)
      (fun e x y hxy j₁ hj₁ j₂ hj₂ hx hy h1 h2 ↦
        hno e x y hxy.1 j₁ (Finset.mem_insert_of_mem hj₁) j₂ (Finset.mem_insert_of_mem hj₂)
          hx hy h1 h2)
    rw [hIH]
    exact Finset.prod_congr rfl fun j hj ↦
      inducedColoringWeight_induce_of_subset G c w (fun _ hx ↦ Set.mem_biUnion hj hx) (col j)

/-- Color-splitting factorization: the weight of any vertex coloring `vc` taking values in a
finite color set `C` factors as the product of induced monochromatic weights on its color
classes. -/
theorem coloringWeight_eq_prod_inducedColoringWeight (G : Graph V E) [Finite E(G)] (c : E → ℕ)
    (w : E → ℂ) (vc : V(G) → ℕ) (C : Finset ℕ) (hC : ∀ v : V(G), vc v ∈ C) :
    G.coloringWeight c w vc =
      ∏ i ∈ C, inducedColoringWeight G c w {v : V | ∃ hv : v ∈ V(G), vc ⟨v, hv⟩ = i} i :=
  coloringWeight_eq_prod_partition C c w vc
    (fun i ↦ {v : V | ∃ hv : v ∈ V(G), vc ⟨v, hv⟩ = i}) id
    (fun _ _ _ ⟨hv, _⟩ ↦ hv)
    (fun _ _ _ _ hne ↦ Set.disjoint_left.2 fun _ ⟨_hv, h1⟩ ⟨_, h2⟩ ↦ hne (h1.symm.trans h2))
    (fun v hv ↦ ⟨vc ⟨v, hv⟩, hC ⟨v, hv⟩, hv, rfl⟩)
    (fun _ _ _ ⟨_, h⟩ ↦ h)
    (fun _ _ _ _ _ _ _ _ _ _ h1 h2 ↦ h1.symm.trans h2)

/-- Color-splitting factorization for vertex colorings taking values in `{1, ..., r}`. -/
theorem coloringWeight_eq_prod_Icc (G : Graph V E) [Finite E(G)] (c : E → ℕ) (w : E → ℂ)
    (vc : V(G) → ℕ) {r : ℕ} (hr : ∀ v : V(G), vc v ∈ Finset.Icc 1 r) :
    G.coloringWeight c w vc =
      ∏ i ∈ Finset.Icc 1 r,
        inducedColoringWeight G c w {v : V | ∃ hv : v ∈ V(G), vc ⟨v, hv⟩ = i} i :=
  coloringWeight_eq_prod_inducedColoringWeight G c w vc (Finset.Icc 1 r) hr

/-- Two-color factorization for a vertex coloring assigning color `a` on `S ⊆ V(G)` and color
`b ≠ a` on `V(G) \ S`. -/
theorem coloringWeight_eq_mul_of_ite (G : Graph V E) [Finite E(G)] (c : E → ℕ) (w : E → ℂ)
    {S : Set V} [DecidablePred (· ∈ S)] (hS : S ⊆ V(G)) {a b : ℕ} (hab : a ≠ b) :
    G.coloringWeight c w (fun v ↦ if v.1 ∈ S then a else b) =
      inducedColoringWeight G c w S a * inducedColoringWeight G c w (V(G) \ S) b := by
  classical
  have h := coloringWeight_eq_prod_inducedColoringWeight G c w
    (fun v ↦ if v.1 ∈ S then a else b) {a, b} (fun v ↦ by split_ifs <;> simp)
  rw [h, Finset.prod_pair hab]
  have hA : {v : V | ∃ hv : v ∈ V(G), (if v ∈ S then a else b) = a} = S :=
    Set.ext fun v ↦ ⟨fun ⟨_, hv⟩ ↦ by by_contra hns; simp [hns, hab.symm] at hv,
      fun hvS ↦ ⟨hS hvS, by simp [hvS]⟩⟩
  have hB : {v : V | ∃ hv : v ∈ V(G), (if v ∈ S then a else b) = b} = V(G) \ S :=
    Set.ext fun v ↦ ⟨fun ⟨hvG, hv⟩ ↦ ⟨hvG, fun hvS ↦ by simp [hvS, hab] at hv⟩,
      fun ⟨hvG, hns⟩ ↦ ⟨hvG, by simp [hns]⟩⟩
  rw [hA, hB]

/-- Three-color factorization for a vertex coloring assigning pairwise distinct colors `a`, `b`,
`k` on disjoint subsets `S₁, S₂ ⊆ V(G)` and on `V(G) \ (S₁ ∪ S₂)`. -/
theorem coloringWeight_eq_mul_of_ite_three (G : Graph V E) [Finite E(G)] (c : E → ℕ) (w : E → ℂ)
    {S₁ S₂ : Set V} [DecidablePred (· ∈ S₁)] [DecidablePred (· ∈ S₂)]
    (hS₁ : S₁ ⊆ V(G)) (hS₂ : S₂ ⊆ V(G)) (hdisj : Disjoint S₁ S₂)
    {a b k : ℕ} (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k) :
    G.coloringWeight c w (fun v ↦ if v.1 ∈ S₁ then a else if v.1 ∈ S₂ then b else k) =
      inducedColoringWeight G c w S₁ a * inducedColoringWeight G c w S₂ b *
        inducedColoringWeight G c w (V(G) \ (S₁ ∪ S₂)) k := by
  classical
  let vc : V(G) → ℕ := fun v ↦ if v.1 ∈ S₁ then a else if v.1 ∈ S₂ then b else k
  have h := coloringWeight_eq_prod_inducedColoringWeight G c w vc {a, b, k}
    (fun v ↦ by dsimp [vc]; split_ifs <;> simp)
  have ha_not : a ∉ ({b, k} : Finset ℕ) := by simp [hab, hak]
  rw [h, Finset.prod_insert ha_not, Finset.prod_pair hbk, ← mul_assoc]
  have hA : {v : V | ∃ hv : v ∈ V(G), vc ⟨v, hv⟩ = a} = S₁ := by
    ext v; dsimp [vc]
    refine ⟨fun ⟨_, hv⟩ ↦ by by_contra h1; split_ifs at hv <;> simp_all,
      fun hv1 ↦ ⟨hS₁ hv1, by simp [hv1]⟩⟩
  have hB : {v : V | ∃ hv : v ∈ V(G), vc ⟨v, hv⟩ = b} = S₂ := by
    ext v; dsimp [vc]
    refine ⟨fun ⟨_, hv⟩ ↦ by by_contra h2; split_ifs at hv <;> simp_all,
      fun hv2 ↦ ⟨hS₂ hv2, by simp [hdisj.notMem_of_mem_right hv2, hv2]⟩⟩
  have hK : {v : V | ∃ hv : v ∈ V(G), vc ⟨v, hv⟩ = k} = V(G) \ (S₁ ∪ S₂) := by
    ext v; dsimp [vc]
    refine ⟨fun ⟨hvG, hv⟩ ↦ ⟨hvG, fun hvU ↦ by
        rcases hvU with h1 | h2
        · simp [h1, hak] at hv
        · simp [hdisj.notMem_of_mem_right h2, h2, hbk] at hv⟩,
      fun ⟨hvG, hvU⟩ ↦ ⟨hvG, by
        simp [show v ∉ S₁ from fun h ↦ hvU (Or.inl h),
          show v ∉ S₂ from fun h ↦ hvU (Or.inr h)]⟩⟩
  rw [hA, hB, hK]

/-- The monochromatic color-`i` subgraph $G_c^w[\mathbf{i}, S]$ induced on `S`. -/
def colorSubgraph (G : Graph V E) (c : E → ℕ) (S : Set V) (i : ℕ) : Graph V E :=
  (G.induce S).restrict {e ∈ E(G.induce S) | c e = i}

/-- Definitional unfolding of `colorSubgraph`. -/
theorem colorSubgraph_def (G : Graph V E) (c : E → ℕ) (S : Set V) (i : ℕ) :
    colorSubgraph G c S i = (G.induce S).restrict {e ∈ E(G.induce S) | c e = i} := by rfl

/-- The vertex set of `colorSubgraph G c S i` is `S`. -/
@[simp]
theorem vertexSet_colorSubgraph (G : Graph V E) (c : E → ℕ) (S : Set V) (i : ℕ) :
    V(colorSubgraph G c S i) = S := by rfl

/-- Edge incidence characterization in `colorSubgraph G c S i`. -/
@[simp]
theorem colorSubgraph_isLink_iff (G : Graph V E) (c : E → ℕ) (S : Set V) (i : ℕ)
    {e : E} {x y : V} :
    (colorSubgraph G c S i).IsLink e x y ↔ G.IsLink e x y ∧ x ∈ S ∧ y ∈ S ∧ c e = i := by
  rw [colorSubgraph_def, Graph.restrict_isLink, Graph.induce_isLink]
  refine ⟨fun ⟨⟨_, hce⟩, h, hx, hy⟩ ↦ ⟨h, hx, hy, hce⟩,
    fun ⟨h, hx, hy, hce⟩ ↦ ⟨⟨?_, hce⟩, h, hx, hy⟩⟩
  rw [Graph.edgeSet_induce]; exact ⟨x, y, h, hx, hy⟩

/-- Component-splitting factorization: `inducedColoringWeight G c w S i` factors as the product
over connected components of `colorSubgraph G c S i`. -/
theorem inducedColoringWeight_eq_prod_components (G : Graph V E) [Finite E(G)] (c : E → ℕ)
    (w : E → ℂ) (S : Set V) (i : ℕ) [Fintype (colorSubgraph G c S i).ConnectedComponent] :
    inducedColoringWeight G c w S i =
      ∏ C : (colorSubgraph G c S i).ConnectedComponent, inducedColoringWeight G c w V(C.1) i := by
  have := finite_edgeSet_induce G S
  rw [inducedColoringWeight_def]
  let H := colorSubgraph G c S i
  have hpart := coloringWeight_eq_prod_partition (Finset.univ : Finset H.ConnectedComponent)
    (G := G.induce S) c w (fun _ ↦ i) (fun C ↦ V(C.1)) (fun _ ↦ i)
    (fun C _ ↦ C.property.le.vertexSet_mono)
    (fun C₁ _ C₂ _ hne ↦ Set.disjoint_left.2 fun x hx₁ hx₂ ↦
      hne (Graph.ConnectedComponent.eq_of_mem_of_mem hx₁ hx₂))
    (fun v hv ↦ ⟨H.connectedComponentOf v hv, Finset.mem_univ _,
      H.mem_vertexSet_connectedComponentOf_self hv⟩)
    (fun _ _ _ _ ↦ rfl)
    (fun e x y hxy C₁ _ C₂ _ hx₁ hx₂ hce _ ↦ by
      have hlink : H.IsLink e x y := (colorSubgraph_isLink_iff G c S i).2
        ⟨hxy.1, hxy.2.1, hxy.2.2, hce⟩
      have hreach : H.Reachable x y := hlink.reachable
      have hyC₁ : y ∈ V(C₁.1) := by
        rw [Graph.ConnectedComponent.eq_connectedComponentOf hx₁,
          H.mem_vertexSet_connectedComponentOf_iff]
        exact hreach
      exact Graph.ConnectedComponent.eq_of_mem_of_mem hyC₁ hx₂)
  rw [hpart]
  exact Finset.prod_congr rfl fun C _ ↦
    inducedColoringWeight_induce_of_subset G c w
      (vertexSet_colorSubgraph G c S i ▸ C.property.le.vertexSet_mono) i

/-- If `S₁` and `S₂` are disjoint and no color-`i` edge of `G` joins `S₁` to `S₂`, then
`inducedColoringWeight G c w (S₁ ∪ S₂) i` factors as the product of the weights on `S₁` and
`S₂`. -/
theorem inducedColoringWeight_union_of_no_cross_edge (G : Graph V E) [Finite E(G)] (c : E → ℕ)
    (w : E → ℂ) {S₁ S₂ : Set V} (hdisj : Disjoint S₁ S₂) {i : ℕ}
    (hno : ∀ e x y, G.IsLink e x y → x ∈ S₁ → y ∈ S₂ → c e ≠ i) :
    inducedColoringWeight G c w (S₁ ∪ S₂) i =
      inducedColoringWeight G c w S₁ i * inducedColoringWeight G c w S₂ i := by
  have := finite_edgeSet_induce G (S₁ ∪ S₂)
  have := finite_edgeSet_induce (G.induce (S₁ ∪ S₂)) S₁
  have := finite_edgeSet_induce (G.induce (S₁ ∪ S₂)) S₂
  rw [inducedColoringWeight_def, coloringWeight_split_two (G.induce (S₁ ∪ S₂)) c w (fun _ ↦ i)
    hdisj rfl (fun e x y hxy _ _ hx hy ⟨hce, _⟩ ↦ hno e x y hxy.1 hx hy hce)]
  rw [← inducedColoringWeight_def, ← inducedColoringWeight_def,
    inducedColoringWeight_induce_of_subset G c w Set.subset_union_left i,
    inducedColoringWeight_induce_of_subset G c w Set.subset_union_right i]

end Factorizations

end Papers.arxiv_2610_22190
