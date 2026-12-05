module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald Woukeng, "Graph Multivector
   Persistence: A Unified Framework for Dynamic Systems", arXiv:2603.00677,
   https://arxiv.org/abs/2603.00677v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2603_00677.GraphPoset

/-!
# Thresholded Relation Matrices and Algorithmic Graph Multivector Fields

Formalizes thresholded relation matrices, the iterative merging construction of graph multivector
fields, incidence connectedness of blocks, and filtration monotonicity across real thresholds
(`main.tex`, `arXiv:2603.00677v1`, lines 847--1510) using only
standard Lean axioms:
- Thresholded matrices and active graphs (lines 864--958): `upperTriangularDigraph`,
  `thresholdMatrix`, `thresholdActiveDigraph`.
- Active merge graph and merging rules (lines 960--1234): `IsActiveVertexEdgeTrigger`,
  `activeMergeGraph`,
  `thresholdMultivectorField`, `multivectorOf_edge_eq_singleton_iff`,
  `singleton_edge_mem_parts_iff`.
- Algorithm and connectedness (lines 1122--1419): `algInitFamily`, `algStep3Run`, `algStep4Run`,
  `algStep4Steps_le`, `algStep4Run_algStep3Run_eq_parts`,
  `connected_induce_incidenceGraph_of_mem_parts`, `coarsenByConnectedUnion`.
- Filtration monotonicity and critical values (lines 1423--1485):
  `thresholdMultivectorField_anti`, `thresholdMGraphMap`, `thresholdMGraphMap_adj`,
  `thresholdMorsePartition_anti`, `criticalThresholds`,
  `thresholdMultivectorField_eq_of_no_critical_in_Ioc`, `finite_range_thresholdMultivectorField`.
-/

public section

namespace Papers.arxiv_2603_00677

open Set
open scoped Finset

/-! ### Upper-triangular complete digraph and thresholded relation matrix -/

section ThresholdedRelationMatrix

/-- Canonical upper-triangular digraph on `V` with a single arc `(u, v)` whenever `u < v`. -/
def upperTriangularDigraph (V : Type*) [Preorder V] : Digraph V where Adj u v := u < v
/-- Definitional unfolding of `upperTriangularDigraph`. -/
theorem upperTriangularDigraph_def (V : Type*) [Preorder V] :
    upperTriangularDigraph V = ⟨(· < ·)⟩ := by rfl
/-- Adjacency characterization in `upperTriangularDigraph V`. -/
@[simp, grind =] theorem upperTriangularDigraph_adj_iff {V : Type*} [Preorder V] {u v : V} :
    (upperTriangularDigraph V).Adj u v ↔ u < v := .rfl
/-- Decidable adjacency on `upperTriangularDigraph V` from `[DecidableLT V]`. -/
instance instDecidableRelUpperTriangularDigraph (V : Type*) [Preorder V] [DecidableLT V] :
    DecidableRel (upperTriangularDigraph V).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u < v))
/-- Directed arc subtype of `upperTriangularDigraph V`. -/
abbrev UpperArc (V : Type*) [Preorder V] : Type _ :=
  {p : V × V // (upperTriangularDigraph V).Adj p.1 p.2}

/-- On `Fin n`, `upperTriangularDigraph (Fin n)` has `n * (n - 1) / 2` directed arcs. -/
theorem card_arc_upperTriangularDigraph_fin (n : ℕ) :
    Fintype.card (UpperArc (Fin n)) = n * (n - 1) / 2 := by
  rw [Fintype.card_subtype]
  let S₁ : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
  let S₂ : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.2 < p.1
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
    lt_asymm (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2
  have hunion : S₁ ∪ S₂ = (Finset.univ : Finset (Fin n)).offDiag := by
    ext p; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag, ne_iff_lt_or_gt]
  have hswap : S₂ = S₁.map ⟨Prod.swap, Prod.swap_injective⟩ := by ext ⟨i, j⟩; simp [S₁, S₂]
  have hsum : #S₁ + #S₁ = n * n - n := by
    calc #S₁ + #S₁ = #S₁ + #S₂ := by rw [hswap, Finset.card_map]
      _ = #(S₁ ∪ S₂) := (Finset.card_union_of_disjoint hdisj).symm
      _ = n * n - n := by rw [hunion]; simp [Finset.offDiag_card]
  have hmul : n * n - n = n * (n - 1) := by cases n <;> simp [Nat.mul_add]
  change #S₁ = n * (n - 1) / 2; omega
/-- Cardinality of `GraphPoset (upperTriangularDigraph (Fin n))` equals `n + n * (n - 1) / 2`. -/
theorem card_graphPoset_upperTriangularDigraph_fin (n : ℕ) :
    Fintype.card (GraphPoset (upperTriangularDigraph (Fin n))) = n + n * (n - 1) / 2 := by
  rw [card_graphPoset, Fintype.card_fin, card_arc_upperTriangularDigraph_fin]

variable {V : Type*}
/-- Entrywise binary indicator matrix $w_\lambda(i, j) = \mathbf{1}_{\{W(i, j) > \lambda\}}$. -/
noncomputable def thresholdMatrix (W : Matrix V V ℝ) (lam : ℝ) : Matrix V V ℕ :=
  fun i j ↦ @ite _ (lam < W i j) (Classical.propDecidable _) 1 0
/-- Definitional unfolding of `thresholdMatrix`. -/
theorem thresholdMatrix_def (W : Matrix V V ℝ) (lam : ℝ) : thresholdMatrix W lam =
    fun i j ↦ @ite _ (lam < W i j) (Classical.propDecidable _) 1 0 := by rfl
/-- Entrywise evaluation of `thresholdMatrix`. -/
theorem thresholdMatrix_apply (W : Matrix V V ℝ) (lam : ℝ) (i j : V) :
    thresholdMatrix W lam i j = @ite _ (lam < W i j) (Classical.propDecidable _) 1 0 := by rfl
/-- `thresholdMatrix W lam i j = 1` iff `lam < W i j`. -/
@[simp] theorem thresholdMatrix_eq_one_iff {W : Matrix V V ℝ} {lam : ℝ} {i j : V} :
    thresholdMatrix W lam i j = 1 ↔ lam < W i j := by
  rw [thresholdMatrix_apply]; split_ifs with h <;> simp [h]
/-- `thresholdMatrix W lam i j = 0` iff `W i j ≤ lam`. -/
@[simp] theorem thresholdMatrix_eq_zero_iff {W : Matrix V V ℝ} {lam : ℝ} {i j : V} :
    thresholdMatrix W lam i j = 0 ↔ W i j ≤ lam := by
  rw [thresholdMatrix_apply]; split_ifs with h
  · exact ⟨(fun hc ↦ by cases hc), fun hle ↦ absurd h (not_lt.mpr hle)⟩
  · exact ⟨fun _ ↦ not_lt.mp h, fun _ ↦ rfl⟩
/-- Every entry of `thresholdMatrix W lam` is at most `1`. -/
theorem thresholdMatrix_le_one (W : Matrix V V ℝ) (lam : ℝ) (i j : V) :
    thresholdMatrix W lam i j ≤ 1 := by rw [thresholdMatrix_apply]; split_ifs <;> omega
/-- Entrywise antitonicity of `thresholdMatrix W` in the threshold `lam`. -/
theorem thresholdMatrix_anti (W : Matrix V V ℝ) {lam₁ lam₂ : ℝ} (h : lam₁ ≤ lam₂) (i j : V) :
    thresholdMatrix W lam₂ i j ≤ thresholdMatrix W lam₁ i j := by
  rw [thresholdMatrix_apply, thresholdMatrix_apply]
  split_ifs with h₂ h₁
  · exact le_rfl
  · exact absurd (lt_of_le_of_lt h h₂) h₁
  all_goals omega

variable [Preorder V]
/-- Active upper-triangular digraph $G_\lambda$ induced by `W` at threshold `lam`. -/
def thresholdActiveDigraph (W : Matrix V V ℝ) (lam : ℝ) : Digraph V where
  Adj u v := u < v ∧ (lam < W u v ∨ lam < W v u)
/-- Definitional unfolding of `thresholdActiveDigraph`. -/
theorem thresholdActiveDigraph_def (W : Matrix V V ℝ) (lam : ℝ) :
    thresholdActiveDigraph W lam = ⟨fun u v ↦ u < v ∧ (lam < W u v ∨ lam < W v u)⟩ := by rfl
/-- Adjacency characterization in `thresholdActiveDigraph W lam`. -/
@[simp, grind =] theorem thresholdActiveDigraph_adj_iff {W : Matrix V V ℝ} {lam : ℝ} {u v : V} :
    (thresholdActiveDigraph W lam).Adj u v ↔ u < v ∧ (lam < W u v ∨ lam < W v u) := .rfl
/-- Every active threshold digraph is a subgraph of `upperTriangularDigraph V`. -/
theorem thresholdActiveDigraph_le_upperTriangularDigraph (W : Matrix V V ℝ) (lam : ℝ) :
    thresholdActiveDigraph W lam ≤ upperTriangularDigraph V := fun _ _ h ↦ h.1
/-- Reverse inclusion of active digraphs as `lam` increases. -/
theorem thresholdActiveDigraph_anti (W : Matrix V V ℝ) {lam₁ lam₂ : ℝ} (h : lam₁ ≤ lam₂) :
    thresholdActiveDigraph W lam₂ ≤ thresholdActiveDigraph W lam₁ :=
  fun _ _ ⟨huv, hact⟩ ↦ ⟨huv, hact.imp (lt_of_le_of_lt h) (lt_of_le_of_lt h)⟩

end ThresholdedRelationMatrix

/-! ### Active merge graph and canonical threshold multivector field -/

section ActiveMergeAndThresholdField

variable {V : Type*} [LinearOrder V]
/-- Active directional trigger joining vertex `v` and upper-triangular edge `e = (u, w)`. -/
def IsActiveVertexEdgeTrigger (W : Matrix V V ℝ) (lam : ℝ) (v : V) (e : UpperArc V) : Prop :=
  (v = e.1.1 ∧ lam < W e.1.1 e.1.2) ∨ (v = e.1.2 ∧ lam < W e.1.2 e.1.1)
/-- Definitional characterization of `IsActiveVertexEdgeTrigger`. -/
@[simp, grind =] theorem isActiveVertexEdgeTrigger_iff {W : Matrix V V ℝ} {lam : ℝ} {v : V}
    {e : UpperArc V} : IsActiveVertexEdgeTrigger W lam v e ↔
      (v = e.1.1 ∧ lam < W e.1.1 e.1.2) ∨ (v = e.1.2 ∧ lam < W e.1.2 e.1.1) := .rfl
/-- Characterization of `IsActiveVertexEdgeTrigger` via `thresholdMatrix`. -/
theorem isActiveVertexEdgeTrigger_iff_thresholdMatrix {W : Matrix V V ℝ} {lam : ℝ} {v : V}
    {e : UpperArc V} : IsActiveVertexEdgeTrigger W lam v e ↔
      (v = e.1.1 ∧ thresholdMatrix W lam e.1.1 e.1.2 = 1) ∨
        (v = e.1.2 ∧ thresholdMatrix W lam e.1.2 e.1.1 = 1) := by simp
/-- An active trigger implies that `v` is an endpoint of `e`. -/
theorem IsActiveVertexEdgeTrigger.endpoint {W : Matrix V V ℝ} {lam : ℝ} {v : V} {e : UpperArc V}
    (h : IsActiveVertexEdgeTrigger W lam v e) : v = e.1.1 ∨ v = e.1.2 := h.imp And.left And.left
/-- Antitonicity of `IsActiveVertexEdgeTrigger` in `lam`. -/
theorem IsActiveVertexEdgeTrigger.anti {W : Matrix V V ℝ} {lam₁ lam₂ : ℝ} (h : lam₁ ≤ lam₂)
    {v : V} {e : UpperArc V} (ht : IsActiveVertexEdgeTrigger W lam₂ v e) :
    IsActiveVertexEdgeTrigger W lam₁ v e :=
  ht.imp (fun ⟨hv, hlt⟩ ↦ ⟨hv, lt_of_le_of_lt h hlt⟩)
    (fun ⟨hv, hlt⟩ ↦ ⟨hv, lt_of_le_of_lt h hlt⟩)

/-- Undirected active merge graph on `GraphPoset (upperTriangularDigraph V)`. -/
def activeMergeGraph (W : Matrix V V ℝ) (lam : ℝ) :
    SimpleGraph (GraphPoset (upperTriangularDigraph V)) where
  Adj x y :=
    (∃ v e, x = .vertex v ∧ y = .edge e ∧ IsActiveVertexEdgeTrigger W lam v e) ∨
      (∃ v e, x = .edge e ∧ y = .vertex v ∧ IsActiveVertexEdgeTrigger W lam v e)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨v, e, hx, hy, ht⟩ ↦ Or.inr ⟨v, e, hy, hx, ht⟩)
    (fun ⟨v, e, hx, hy, ht⟩ ↦ Or.inl ⟨v, e, hy, hx, ht⟩)⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, _, hx, hy, _⟩ | ⟨_, _, hx, hy, _⟩ <;> cases hx.symm.trans hy⟩
/-- Definitional adjacency characterization in `activeMergeGraph W lam`. -/
@[grind =] theorem activeMergeGraph_adj_iff {W : Matrix V V ℝ} {lam : ℝ}
    {x y : GraphPoset (upperTriangularDigraph V)} : (activeMergeGraph W lam).Adj x y ↔
      (∃ v e, x = .vertex v ∧ y = .edge e ∧ IsActiveVertexEdgeTrigger W lam v e) ∨
        (∃ v e, x = .edge e ∧ y = .vertex v ∧ IsActiveVertexEdgeTrigger W lam v e) := .rfl
/-- Vertex-to-edge adjacency in `activeMergeGraph W lam`. -/
@[simp, grind =] theorem activeMergeGraph_adj_vertex_edge_iff {W : Matrix V V ℝ} {lam : ℝ}
    {v : V} {e : UpperArc V} : (activeMergeGraph W lam).Adj (.vertex v) (.edge e) ↔
      (v = e.1.1 ∧ lam < W e.1.1 e.1.2) ∨ (v = e.1.2 ∧ lam < W e.1.2 e.1.1) := by
  rw [activeMergeGraph_adj_iff]; refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨v, e, rfl, rfl, h⟩⟩
  rcases h with ⟨_, _, hv, he, ht⟩ | ⟨_, _, hc, _⟩
  · cases hv; cases he; exact ht
  · cases hc
/-- Edge-to-vertex adjacency in `activeMergeGraph W lam`. -/
@[simp, grind =] theorem activeMergeGraph_adj_edge_vertex_iff {W : Matrix V V ℝ} {lam : ℝ}
    {e : UpperArc V} {v : V} : (activeMergeGraph W lam).Adj (.edge e) (.vertex v) ↔
      (v = e.1.1 ∧ lam < W e.1.1 e.1.2) ∨ (v = e.1.2 ∧ lam < W e.1.2 e.1.1) := by
  rw [SimpleGraph.adj_comm, activeMergeGraph_adj_vertex_edge_iff]
/-- No two vertices are directly adjacent in `activeMergeGraph W lam`. -/
@[simp] theorem not_activeMergeGraph_adj_vertex_vertex (W : Matrix V V ℝ) (lam : ℝ) (u v : V) :
    ¬ (activeMergeGraph W lam).Adj (.vertex u) (.vertex v) := by
  rw [activeMergeGraph_adj_iff]; rintro (⟨_, _, _, hc, _⟩ | ⟨_, _, hc, _⟩) <;> cases hc
/-- No two edges are directly adjacent in `activeMergeGraph W lam`. -/
@[simp] theorem not_activeMergeGraph_adj_edge_edge (W : Matrix V V ℝ) (lam : ℝ)
    (e₁ e₂ : UpperArc V) : ¬ (activeMergeGraph W lam).Adj (.edge e₁) (.edge e₂) := by
  rw [activeMergeGraph_adj_iff]; rintro (⟨_, _, hc, _⟩ | ⟨_, _, _, hc, _⟩) <;> cases hc
/-- `activeMergeGraph W lam` is a spanning subgraph of the incidence graph. -/
theorem activeMergeGraph_le_incidenceGraph (W : Matrix V V ℝ) (lam : ℝ) :
    activeMergeGraph W lam ≤ incidenceGraph (upperTriangularDigraph V) := by
  intro x y hadj; rw [incidenceGraph_adj_iff]
  rcases activeMergeGraph_adj_iff.mp hadj with ⟨v, e, rfl, rfl, ht⟩ | ⟨v, e, rfl, rfl, ht⟩
  · exact Or.inl (vertex_lt_edge_iff.mpr ht.endpoint)
  · exact Or.inr (vertex_lt_edge_iff.mpr ht.endpoint)
/-- If all off-diagonal entries exceed `lam`, `activeMergeGraph W lam` is `incidenceGraph`. -/
theorem activeMergeGraph_eq_incidenceGraph_of_forall_lt {W : Matrix V V ℝ} {lam : ℝ}
    (h : ∀ i j : V, i ≠ j → lam < W i j) :
    activeMergeGraph W lam = incidenceGraph (upperTriangularDigraph V) := by
  refine le_antisymm (activeMergeGraph_le_incidenceGraph W lam) fun x y hadj ↦ ?_
  rw [incidenceGraph_adj_iff] at hadj
  have hlt : ∀ {a b : GraphPoset (upperTriangularDigraph V)},
      a < b → (activeMergeGraph W lam).Adj a b := fun hab ↦ by
    obtain ⟨hleb, hne⟩ := lt_iff_le_and_ne.mp hab
    rcases graphPoset_le_iff.mp hleb with rfl | ⟨v, e, rfl, rfl, hve⟩
    · exact absurd rfl hne
    · exact activeMergeGraph_adj_vertex_edge_iff.mpr
        (hve.imp (fun hv ↦ ⟨hv, h _ _ (ne_of_lt e.2)⟩) (fun hv ↦ ⟨hv, h _ _ (ne_of_gt e.2)⟩))
  exact hadj.elim hlt fun hyx ↦ (hlt hyx).symm
/-- Off-diagonal implication between strict inequalities transfers edges of `activeMergeGraph`. -/
theorem activeMergeGraph_mono_of_imp {W₁ W₂ : Matrix V V ℝ} {lam₁ lam₂ : ℝ}
    (h : ∀ i j : V, i ≠ j → lam₁ < W₁ i j → lam₂ < W₂ i j) :
    activeMergeGraph W₁ lam₁ ≤ activeMergeGraph W₂ lam₂ := by
  have htrig : ∀ v (e : UpperArc V), IsActiveVertexEdgeTrigger W₁ lam₁ v e →
      IsActiveVertexEdgeTrigger W₂ lam₂ v e := fun _ e ht ↦
    ht.imp (fun ⟨hv, hlt⟩ ↦ ⟨hv, h _ _ (ne_of_lt e.2) hlt⟩)
      (fun ⟨hv, hlt⟩ ↦ ⟨hv, h _ _ (ne_of_gt e.2) hlt⟩)
  intro x y hadj
  rcases activeMergeGraph_adj_iff.mp hadj with ⟨v, e, rfl, rfl, ht⟩ | ⟨v, e, rfl, rfl, ht⟩
  · exact activeMergeGraph_adj_iff.mpr (Or.inl ⟨v, e, rfl, rfl, htrig v e ht⟩)
  · exact activeMergeGraph_adj_iff.mpr (Or.inr ⟨v, e, rfl, rfl, htrig v e ht⟩)
/-- Antitonicity of `activeMergeGraph W` in `lam`. -/
theorem activeMergeGraph_anti (W : Matrix V V ℝ) {lam₁ lam₂ : ℝ} (h : lam₁ ≤ lam₂) :
    activeMergeGraph W lam₂ ≤ activeMergeGraph W lam₁ :=
  activeMergeGraph_mono_of_imp fun _ _ _ hlt ↦ lt_of_le_of_lt h hlt

variable [Fintype V]
/-- Canonical graph multivector field $\mathcal{V}_\lambda$ given by connected components of
`activeMergeGraph W lam`. -/
noncomputable def thresholdMultivectorField (W : Matrix V V ℝ) (lam : ℝ) :
    GraphMultivectorField (upperTriangularDigraph V) where
  toFinpartition := @Finpartition.ker (GraphPoset (upperTriangularDigraph V))
    (activeMergeGraph W lam).ConnectedComponent _ _ (Classical.decEq _)
    (activeMergeGraph W lam).connectedComponentMk
  isLocallyClosed_parts _ _ := isLocallyClosed_upperSet_graphPoset _
/-- Definitional unfolding of `thresholdMultivectorField`. -/
theorem thresholdMultivectorField_def (W : Matrix V V ℝ) (lam : ℝ) :
    thresholdMultivectorField W lam =
      ⟨@Finpartition.ker (GraphPoset (upperTriangularDigraph V))
        (activeMergeGraph W lam).ConnectedComponent _ _ (Classical.decEq _)
        (activeMergeGraph W lam).connectedComponentMk,
        fun _ _ ↦ isLocallyClosed_upperSet_graphPoset _⟩ := by rfl
/-- Underlying `Finpartition` of `thresholdMultivectorField W lam`. -/
@[simp] theorem toFinpartition_thresholdMultivectorField (W : Matrix V V ℝ) (lam : ℝ) :
    (thresholdMultivectorField W lam).toFinpartition =
      @Finpartition.ker (GraphPoset (upperTriangularDigraph V))
        (activeMergeGraph W lam).ConnectedComponent _ _ (Classical.decEq _)
        (activeMergeGraph W lam).connectedComponentMk := by rfl

variable {W : Matrix V V ℝ} {lam : ℝ}
/-- Membership in `multivectorOf (thresholdMultivectorField W lam) x` iff reachable in
`activeMergeGraph W lam`. -/
@[simp, grind =] theorem mem_multivectorOf_thresholdMultivectorField_iff
    {x y : GraphPoset (upperTriangularDigraph V)} :
    y ∈ multivectorOf (thresholdMultivectorField W lam) x ↔
      (activeMergeGraph W lam).Reachable x y := by
  rw [multivectorOf_def, toFinpartition_thresholdMultivectorField,
    @Finpartition.mem_part_ker_iff _ _ _ _ (Classical.decEq _), SimpleGraph.ConnectedComponent.eq]
/-- If `lam < W e.1.1 e.1.2`, edge `e` lies in the multivector of `e.1.1`. -/
theorem edge_mem_multivectorOf_vertex_left {e : UpperArc V} (h : lam < W e.1.1 e.1.2) :
    .edge e ∈ multivectorOf (thresholdMultivectorField W lam) (.vertex e.1.1) :=
  mem_multivectorOf_thresholdMultivectorField_iff.mpr
    (SimpleGraph.Adj.reachable (activeMergeGraph_adj_vertex_edge_iff.mpr (Or.inl ⟨rfl, h⟩)))
/-- If `lam < W e.1.2 e.1.1`, edge `e` lies in the multivector of `e.1.2`. -/
theorem edge_mem_multivectorOf_vertex_right {e : UpperArc V} (h : lam < W e.1.2 e.1.1) :
    .edge e ∈ multivectorOf (thresholdMultivectorField W lam) (.vertex e.1.2) :=
  mem_multivectorOf_thresholdMultivectorField_iff.mpr
    (SimpleGraph.Adj.reachable (activeMergeGraph_adj_vertex_edge_iff.mpr (Or.inr ⟨rfl, h⟩)))
/-- If both directional comparisons exceed `lam`, both endpoints and `e` share one multivector. -/
theorem both_vertices_and_edge_merged_of_both_gt {e : UpperArc V}
    (h₁ : lam < W e.1.1 e.1.2) (h₂ : lam < W e.1.2 e.1.1) :
    multivectorOf (thresholdMultivectorField W lam) (.vertex e.1.1) =
        multivectorOf (thresholdMultivectorField W lam) (.edge e) ∧
      multivectorOf (thresholdMultivectorField W lam) (.vertex e.1.2) =
        multivectorOf (thresholdMultivectorField W lam) (.edge e) :=
  ⟨(multivectorOf_eq_iff _).mpr (edge_mem_multivectorOf_vertex_left h₁),
    (multivectorOf_eq_iff _).mpr (edge_mem_multivectorOf_vertex_right h₂)⟩
/-- Edge `e` forms a singleton multivector iff `W e.1.1 e.1.2 ≤ lam ∧ W e.1.2 e.1.1 ≤ lam`. -/
theorem multivectorOf_edge_eq_singleton_iff {e : UpperArc V} :
    multivectorOf (thresholdMultivectorField W lam) (.edge e) = {.edge e} ↔
      W e.1.1 e.1.2 ≤ lam ∧ W e.1.2 e.1.1 ≤ lam := by
  refine ⟨fun hsing ↦ ⟨not_lt.mp fun h₁ ↦ ?_, not_lt.mp fun h₂ ↦ ?_⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · have hm := (multivectorOf_eq_iff _).mpr (edge_mem_multivectorOf_vertex_left h₁) ▸
      mem_multivectorOf_self _ (GraphPoset.vertex e.1.1)
    cases Finset.mem_singleton.mp (hsing ▸ hm)
  · have hm := (multivectorOf_eq_iff _).mpr (edge_mem_multivectorOf_vertex_right h₂) ▸
      mem_multivectorOf_self _ (GraphPoset.vertex e.1.2)
    cases Finset.mem_singleton.mp (hsing ▸ hm)
  · ext y; rw [mem_multivectorOf_thresholdMultivectorField_iff, Finset.mem_singleton]
    refine ⟨fun ⟨p⟩ ↦ ?_, fun hy ↦ hy ▸ .rfl⟩
    cases p with
    | nil => rfl
    | @cons _ _ _ hadj _ =>
      rcases activeMergeGraph_adj_iff.mp hadj with ⟨_, _, hc, _⟩ | ⟨_, e', he', rfl, ht⟩
      · cases hc
      · cases he'; exact ht.elim (fun ⟨_, hlt⟩ ↦ absurd hlt (not_lt.mpr h₁))
          (fun ⟨_, hlt⟩ ↦ absurd hlt (not_lt.mpr h₂))
/-- `{.edge e}` is a part of `thresholdMultivectorField W lam` iff both weights are `≤ lam`. -/
theorem singleton_edge_mem_parts_iff {e : UpperArc V} :
    ({.edge e} : Finset (GraphPoset (upperTriangularDigraph V))) ∈
        (thresholdMultivectorField W lam).parts ↔
      W e.1.1 e.1.2 ≤ lam ∧ W e.1.2 e.1.1 ≤ lam := by
  rw [← multivectorOf_edge_eq_singleton_iff]
  exact ⟨fun hmem ↦ multivectorOf_eq_of_mem _ hmem (Finset.mem_singleton_self _),
    fun heq ↦ heq ▸ multivectorOf_mem_parts _ _⟩
/-- When all off-diagonal entries are `≤ lam`, `thresholdMultivectorField W lam` is discrete. -/
theorem thresholdMultivectorField_eq_singleton_of_forall_le (h : ∀ i j : V, i ≠ j → W i j ≤ lam) :
    thresholdMultivectorField W lam =
      singletonGraphMultivectorField (upperTriangularDigraph V) := by
  have hbot : activeMergeGraph W lam = ⊥ := by
    ext x y; simp only [SimpleGraph.bot_adj, iff_false]; rintro hadj
    rcases activeMergeGraph_adj_iff.mp hadj with ⟨_, e, _, _, ht⟩ | ⟨_, e, _, _, ht⟩ <;>
      exact ht.elim (fun ⟨_, hlt⟩ ↦ not_lt.mpr (h _ _ (ne_of_lt e.2)) hlt)
        (fun ⟨_, hlt⟩ ↦ not_lt.mpr (h _ _ (ne_of_gt e.2)) hlt)
  refine le_antisymm (MultivectorField.le_iff_forall_parts.mpr fun B hB ↦ ?_)
    (singletonGraphMultivectorField_le (upperTriangularDigraph V) _)
  obtain ⟨x, hxB⟩ := (thresholdMultivectorField W lam).nonempty_of_mem_parts hB
  refine ⟨{x}, (mem_parts_singletonGraphMultivectorField_iff _).mpr ⟨x, rfl⟩, fun y hyB ↦ ?_⟩
  rw [← multivectorOf_eq_of_mem _ hB hxB, mem_multivectorOf_thresholdMultivectorField_iff,
    hbot, SimpleGraph.reachable_bot] at hyB
  exact Finset.mem_singleton.mpr hyB.symm
/-- When all off-diagonal entries exceed `lam`, `thresholdMultivectorField W lam` is `⊤`. -/
theorem thresholdMultivectorField_eq_wholeSpace_of_forall_lt
    (h : ∀ i j : V, i ≠ j → lam < W i j) : thresholdMultivectorField W lam =
      wholeSpaceGraphMultivectorField (upperTriangularDigraph V) := by
  have hlt : ∀ {u v : V}, u < v → (activeMergeGraph W lam).Reachable (.vertex u) (.vertex v) :=
    fun huv ↦ by
      let e : UpperArc V := ⟨(_, _), huv⟩
      exact (SimpleGraph.Adj.reachable ((activeMergeGraph_adj_vertex_edge_iff (e := e)).mpr
        (Or.inl ⟨rfl, h _ _ (ne_of_lt huv)⟩))).trans (SimpleGraph.Adj.reachable
          ((activeMergeGraph_adj_edge_vertex_iff (e := e)).mpr
            (Or.inr ⟨rfl, h _ _ (ne_of_gt huv)⟩)))
  have hvert : ∀ u v : V, (activeMergeGraph W lam).Reachable (.vertex u) (.vertex v) := fun u v ↦
    (lt_trichotomy u v).elim hlt fun h' ↦ h'.elim (fun heq ↦ heq ▸ .rfl) fun hvu ↦ (hlt hvu).symm
  have htoVert : ∀ x : GraphPoset (upperTriangularDigraph V),
      ∃ u : V, (activeMergeGraph W lam).Reachable x (.vertex u) := fun
    | .vertex u => ⟨u, .rfl⟩
    | .edge e => ⟨e.1.1, SimpleGraph.Adj.reachable
        (activeMergeGraph_adj_edge_vertex_iff.mpr (Or.inl ⟨rfl, h _ _ (ne_of_lt e.2)⟩))⟩
  refine le_antisymm (le_wholeSpaceGraphMultivectorField (upperTriangularDigraph V) _)
    (MultivectorField.le_iff_forall_parts.mpr fun B hB ↦ ?_)
  obtain ⟨x, _⟩ := (wholeSpaceGraphMultivectorField _).nonempty_of_mem_parts hB
  refine ⟨multivectorOf (thresholdMultivectorField W lam) x, multivectorOf_mem_parts _ x,
    fun y _ ↦ mem_multivectorOf_thresholdMultivectorField_iff.mpr ?_⟩
  obtain ⟨u, hx⟩ := htoVert x; obtain ⟨v, hy⟩ := htoVert y
  exact hx.trans ((hvert u v).trans hy.symm)

end ActiveMergeAndThresholdField

/-! ### Algorithmic construction and structural connectedness properties -/

section AlgorithmicConstruction

/-- Finite family of subsets of `GraphPoset (upperTriangularDigraph V)`. -/
abbrev UpperFamily (V : Type*) [Preorder V] : Type _ :=
  Finset (Finset (GraphPoset (upperTriangularDigraph V)))
/-- Step-2 singleton initialization of the iterative merging algorithm. -/
def algInitFamily (V : Type*) [Fintype V] [LinearOrder V] : UpperFamily V :=
  (singletonGraphMultivectorField (upperTriangularDigraph V)).parts
/-- Definitional unfolding of `algInitFamily`. -/
theorem algInitFamily_def (V : Type*) [Fintype V] [LinearOrder V] :
    algInitFamily V = (singletonGraphMultivectorField (upperTriangularDigraph V)).parts := by rfl
/-- Single active-trigger update in Step 3 inserting `{.vertex v, .edge e}`. -/
def algStep3TriggerUpdate {V : Type*} [LinearOrder V] (F : UpperFamily V) (v : V)
    (e : UpperArc V) : UpperFamily V :=
  insert {.vertex v, .edge e} ((F.erase {.vertex v}).erase {.edge e})
/-- Definitional unfolding of `algStep3TriggerUpdate`. -/
theorem algStep3TriggerUpdate_def {V : Type*} [LinearOrder V] (F : UpperFamily V) (v : V)
    (e : UpperArc V) : algStep3TriggerUpdate F v e =
      insert {.vertex v, .edge e} ((F.erase {.vertex v}).erase {.edge e}) := by rfl
/-- Step-3 update on edge `e`, checking `lam < W e.1.1 e.1.2` and then `lam < W e.1.2 e.1.1`. -/
noncomputable def algStep3EdgeUpdate {V : Type*} [LinearOrder V] (W : Matrix V V ℝ) (lam : ℝ)
    (F : UpperFamily V) (e : UpperArc V) : UpperFamily V :=
  let F₁ := @ite _ (lam < W e.1.1 e.1.2) (Classical.propDecidable _)
    (algStep3TriggerUpdate F e.1.1 e) F
  @ite _ (lam < W e.1.2 e.1.1) (Classical.propDecidable _)
    (algStep3TriggerUpdate F₁ e.1.2 e) F₁
/-- Unfolding equation for `algStep3EdgeUpdate`. -/
theorem algStep3EdgeUpdate_apply {V : Type*} [LinearOrder V] (W : Matrix V V ℝ) (lam : ℝ)
    (F : UpperFamily V) (e : UpperArc V) : algStep3EdgeUpdate W lam F e =
      let F₁ := @ite _ (lam < W e.1.1 e.1.2) (Classical.propDecidable _)
        (algStep3TriggerUpdate F e.1.1 e) F
      @ite _ (lam < W e.1.2 e.1.1) (Classical.propDecidable _)
        (algStep3TriggerUpdate F₁ e.1.2 e) F₁ := by rfl
/-- Step-3 pass folding `algStep3EdgeUpdate W lam` across `edges` from `algInitFamily V`. -/
noncomputable def algStep3Run {V : Type*} [Fintype V] [LinearOrder V] (W : Matrix V V ℝ)
    (lam : ℝ) (edges : List (UpperArc V)) : UpperFamily V :=
  edges.foldl (algStep3EdgeUpdate W lam) (algInitFamily V)
/-- Definitional unfolding of `algStep3Run`. -/
theorem algStep3Run_def {V : Type*} [Fintype V] [LinearOrder V] (W : Matrix V V ℝ) (lam : ℝ)
    (edges : List (UpperArc V)) :
    algStep3Run W lam edges = edges.foldl (algStep3EdgeUpdate W lam) (algInitFamily V) := by rfl

section Step4Generic
variable {α : Type*} [DecidableEq α]
/-- Existence of two distinct intersecting blocks in `F`. -/
def HasOverlappingPair (F : Finset (Finset α)) : Prop :=
  ∃ A ∈ F, ∃ B ∈ F, A ≠ B ∧ (A ∩ B).Nonempty
/-- Decidability of `HasOverlappingPair F`. -/
instance instDecidableHasOverlappingPair (F : Finset (Finset α)) :
    Decidable (HasOverlappingPair F) :=
  inferInstanceAs (Decidable (∃ A ∈ F, ∃ B ∈ F, A ≠ B ∧ (A ∩ B).Nonempty))
/-- Definitional characterization of `HasOverlappingPair`. -/
@[simp, grind =] theorem hasOverlappingPair_iff {F : Finset (Finset α)} :
    HasOverlappingPair F ↔ ∃ A ∈ F, ∃ B ∈ F, A ≠ B ∧ (A ∩ B).Nonempty := .rfl
/-- Elementary Step-4 merge operation replacing `A` and `B` by `A ∪ B`. -/
def algMergePair (F : Finset (Finset α)) (A B : Finset α) : Finset (Finset α) :=
  insert (A ∪ B) ((F.erase A).erase B)
/-- Definitional unfolding of `algMergePair`. -/
theorem algMergePair_def (F : Finset (Finset α)) (A B : Finset α) :
    algMergePair F A B = insert (A ∪ B) ((F.erase A).erase B) := by rfl
/-- Merging two distinct blocks of `F` strictly decreases `#F`. -/
theorem card_algMergePair_lt {F : Finset (Finset α)} {A B : Finset α}
    (hA : A ∈ F) (hB : B ∈ F) (hne : A ≠ B) : #(algMergePair F A B) < #F := by
  have htwo : 1 < #F := Finset.one_lt_card.mpr ⟨A, hA, B, hB, hne⟩
  have hBerase : B ∈ F.erase A := Finset.mem_erase.mpr ⟨hne.symm, hB⟩
  have herase₂ : #((F.erase A).erase B) = #F - 2 := by
    rw [Finset.card_erase_of_mem hBerase, Finset.card_erase_of_mem hA]; omega
  have hins : #(algMergePair F A B) ≤ #((F.erase A).erase B) + 1 := Finset.card_insert_le _ _
  omega
private noncomputable def algStep4Next (F : Finset (Finset α)) (h : HasOverlappingPair F) :
    Finset (Finset α) := algMergePair F h.choose h.choose_spec.2.choose
private theorem card_algStep4Next_lt {F : Finset (Finset α)} (h : HasOverlappingPair F) :
    #(algStep4Next F h) < #F :=
  card_algMergePair_lt h.choose_spec.1 h.choose_spec.2.choose_spec.1
    h.choose_spec.2.choose_spec.2.1
/-- Iterative Step-4 transitive overlap merging until no distinct blocks intersect. -/
noncomputable def algStep4Run (F : Finset (Finset α)) : Finset (Finset α) :=
  if h : HasOverlappingPair F then algStep4Run (algStep4Next F h) else F
termination_by #F
decreasing_by exact card_algStep4Next_lt h
/-- Number of pairwise merge steps executed by `algStep4Run F`. -/
noncomputable def algStep4Steps (F : Finset (Finset α)) : ℕ :=
  if h : HasOverlappingPair F then algStep4Steps (algStep4Next F h) + 1 else 0
termination_by #F
decreasing_by exact card_algStep4Next_lt h
/-- When `algStep4Run F` terminates, no overlapping pair of distinct blocks remains. -/
theorem not_hasOverlappingPair_algStep4Run (F : Finset (Finset α)) :
    ¬ HasOverlappingPair (algStep4Run F) := by
  induction F using algStep4Run.induct with
  | case1 F h ih => rw [algStep4Run]; simp only [h, ↓reduceDIte]; exact ih
  | case2 F h => rw [algStep4Run]; simp only [h, ↓reduceDIte, not_false_eq_true]
/-- `algStep4Run F` performs at most `#F - 1` merge steps before terminating. -/
theorem algStep4Steps_le (F : Finset (Finset α)) : algStep4Steps F ≤ #F - 1 := by
  induction F using algStep4Steps.induct with
  | case1 F h ih =>
    rw [algStep4Steps]; simp only [h, ↓reduceDIte]
    have hlt : #(algStep4Next F h) < #F := card_algStep4Next_lt h
    have hpos : 0 < #(algStep4Next F h) := Finset.card_pos.mpr (Finset.insert_nonempty _ _)
    omega
  | case2 F h => rw [algStep4Steps]; simp only [h, ↓reduceDIte]; exact Nat.zero_le _
end Step4Generic

private theorem pair_mem_cond_of_mem {V : Type*} [LinearOrder V] {P : Prop} {F : UpperFamily V}
    {v v' : V} {e e' : UpperArc V} (hmem : ({.vertex v, .edge e} : Finset _) ∈ F) :
    ({.vertex v, .edge e} : Finset _) ∈
      @ite _ P (Classical.propDecidable P) (algStep3TriggerUpdate F v' e') F := by
  split_ifs
  · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun heq ↦ ?_,
      Finset.mem_erase.mpr ⟨fun hvq ↦ ?_, hmem⟩⟩)
    · cases Finset.mem_singleton.mp (heq ▸ Finset.mem_insert_self _ _)
    · cases Finset.mem_singleton.mp
        (hvq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · exact hmem
private theorem pair_mem_foldl_algStep3EdgeUpdate {V : Type*} [LinearOrder V]
    {W : Matrix V V ℝ} {lam : ℝ} (edges : List (UpperArc V)) (F : UpperFamily V)
    {v : V} {e : UpperArc V} (h : ({.vertex v, .edge e} : Finset _) ∈ F ∨
      (e ∈ edges ∧ IsActiveVertexEdgeTrigger W lam v e)) :
    ({.vertex v, .edge e} : Finset _) ∈ edges.foldl (algStep3EdgeUpdate W lam) F := by
  have hself : ∀ {Q : Prop} (G : UpperFamily V) (w : V), Q → ({.vertex w, .edge e} : Finset _) ∈
      @ite _ Q (Classical.propDecidable Q) (algStep3TriggerUpdate G w e) G := fun _ _ _ ↦ by
    split_ifs; exact Finset.mem_insert_self _ _
  induction edges generalizing F with
  | nil => exact h.elim id fun ⟨hc, _⟩ ↦ by cases hc
  | cons e₀ es ih =>
    refine ih (algStep3EdgeUpdate W lam F e₀) ?_
    rcases h with hmem | ⟨hcons, ht⟩
    · exact Or.inl (pair_mem_cond_of_mem (pair_mem_cond_of_mem hmem))
    · rcases List.mem_cons.mp hcons with rfl | hes
      · exact Or.inl (ht.elim (fun ⟨hv, h₁⟩ ↦ hv ▸ pair_mem_cond_of_mem (hself F e.1.1 h₁))
          (fun ⟨hv, h₂⟩ ↦ hv ▸ hself _ e.1.2 h₂))
      · exact Or.inr ⟨hes, ht⟩

section AlgorithmCorrectness
variable {V : Type*} [Fintype V] [LinearOrder V]
private def Step3Inv (W : Matrix V V ℝ) (lam : ℝ) (F : UpperFamily V) : Prop :=
  (∀ B ∈ F, B.Nonempty ∧ ∀ x ∈ B, ∀ y ∈ B, (activeMergeGraph W lam).Reachable x y) ∧
    F.biUnion id = Finset.univ
private def Step4Inv (W : Matrix V V ℝ) (lam : ℝ) (F : UpperFamily V) : Prop :=
  Step3Inv W lam F ∧ ∀ x y, (activeMergeGraph W lam).Adj x y → ∃ B ∈ F, x ∈ B ∧ y ∈ B
private theorem step3Inv_cond {W : Matrix V V ℝ} {lam : ℝ} {P : Prop} {F : UpperFamily V}
    {v : V} {e : UpperArc V} (hF : Step3Inv W lam F)
    (hP : P → IsActiveVertexEdgeTrigger W lam v e) :
    Step3Inv W lam (@ite _ P (Classical.propDecidable P) (algStep3TriggerUpdate F v e) F) := by
  split_ifs with hp
  · refine ⟨fun B hB ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hB with rfl | hBerase
      · have hadj : (activeMergeGraph W lam).Adj (.vertex v) (.edge e) :=
          activeMergeGraph_adj_vertex_edge_iff.mpr (hP hp)
        refine ⟨⟨.vertex v, by simp⟩, fun x hx y hy ↦ ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          first | exact .rfl | exact hadj.reachable | exact hadj.symm.reachable
      · exact hF.1 B (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hBerase))
    · ext z; simp only [Finset.mem_univ, iff_true, Finset.mem_biUnion, id_eq]
      by_cases hzm : z ∈ ({.vertex v, .edge e} : Finset _)
      · exact ⟨{.vertex v, .edge e}, Finset.mem_insert_self _ _, hzm⟩
      · obtain ⟨B, hBF, hzB⟩ := Finset.mem_biUnion.mp (hF.2 ▸ Finset.mem_univ z)
        refine ⟨B, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun hBe ↦ hzm ?_,
          Finset.mem_erase.mpr ⟨fun hBv ↦ hzm ?_, hBF⟩⟩), hzB⟩
        · simp [Finset.mem_singleton.mp (hBe ▸ hzB)]
        · simp [Finset.mem_singleton.mp (hBv ▸ hzB)]
  · exact hF
private theorem step4Inv_algStep4Run {W : Matrix V V ℝ} {lam : ℝ} {F : UpperFamily V}
    (hF : Step4Inv W lam F) : Step4Inv W lam (algStep4Run F) := by
  have hstep : ∀ {G : UpperFamily V} {A B : Finset _}, Step4Inv W lam G → A ∈ G → B ∈ G →
      (A ∩ B).Nonempty → Step4Inv W lam (algMergePair G A B) := by
    intro G A B hG hA hB ⟨w, hw⟩; obtain ⟨hwA, hwB⟩ := Finset.mem_inter.mp hw
    have hsub : ∀ C ∈ G, ∃ C' ∈ algMergePair G A B, C ⊆ C' := fun C hC ↦ by
      by_cases hCA : C = A
      · exact ⟨A ∪ B, Finset.mem_insert_self _ _, hCA ▸ Finset.subset_union_left⟩
      · by_cases hCB : C = B
        · exact ⟨A ∪ B, Finset.mem_insert_self _ _, hCB ▸ Finset.subset_union_right⟩
        · exact ⟨C, Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨hCB, Finset.mem_erase.mpr ⟨hCA, hC⟩⟩), Subset.rfl⟩
    refine ⟨⟨fun C hC ↦ ?_, ?_⟩, fun x y hadj ↦ ?_⟩
    · rcases Finset.mem_insert.mp hC with rfl | hCerase
      · have hrw : ∀ u ∈ A ∪ B, (activeMergeGraph W lam).Reachable u w := fun u hu ↦
          (Finset.mem_union.mp hu).elim (fun huA ↦ (hG.1.1 A hA).2 u huA w hwA)
            (fun huB ↦ (hG.1.1 B hB).2 u huB w hwB)
        exact ⟨⟨w, Finset.mem_union_left _ hwA⟩, fun x hx y hy ↦ (hrw x hx).trans (hrw y hy).symm⟩
      · exact hG.1.1 C (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hCerase))
    · ext z; simp only [Finset.mem_univ, iff_true, Finset.mem_biUnion, id_eq]
      obtain ⟨C, hCG, hzC⟩ := Finset.mem_biUnion.mp (hG.1.2 ▸ Finset.mem_univ z)
      obtain ⟨C', hC'G, hCC'⟩ := hsub C hCG; exact ⟨C', hC'G, hCC' hzC⟩
    · obtain ⟨C, hCG, hxC, hyC⟩ := hG.2 x y hadj
      obtain ⟨C', hC'G, hCC'⟩ := hsub C hCG; exact ⟨C', hC'G, hCC' hxC, hCC' hyC⟩
  induction F using algStep4Run.induct with
  | case1 F h ih =>
    rw [algStep4Run]; simp only [h, ↓reduceDIte]
    exact ih (hstep hF h.choose_spec.1 h.choose_spec.2.choose_spec.1
      h.choose_spec.2.choose_spec.2.2)
  | case2 F h => rw [algStep4Run]; simp only [h, ↓reduceDIte]; exact hF

/-- **Correctness and termination of the iterative merging algorithm**: for any edge list `edges`
covering all arcs of `upperTriangularDigraph V`, running Step 3 followed by Step 4 outputs
`(thresholdMultivectorField W lam).parts`. -/
theorem algStep4Run_algStep3Run_eq_parts (W : Matrix V V ℝ) (lam : ℝ) (edges : List (UpperArc V))
    (hedges : ∀ e, e ∈ edges) :
    algStep4Run (algStep3Run W lam edges) = (thresholdMultivectorField W lam).parts := by
  have hinit : Step3Inv W lam (algInitFamily V) := ⟨fun B hB ↦ by
    obtain ⟨x, rfl⟩ :=
      (mem_parts_singletonGraphMultivectorField_iff (upperTriangularDigraph V)).mp hB
    refine ⟨Finset.singleton_nonempty x, fun a ha b hb ↦ ?_⟩
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb], by
    ext x; rw [algInitFamily_def, parts_singletonGraphMultivectorField]
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, id_eq, true_and, iff_true]
    exact ⟨{x}, ⟨x, rfl⟩, Finset.mem_singleton_self x⟩⟩
  have hfold : ∀ (es : List (UpperArc V)) {G : UpperFamily V},
      Step3Inv W lam G → Step3Inv W lam (es.foldl (algStep3EdgeUpdate W lam) G) := by
    intro es; induction es with
    | nil => exact id
    | cons e₀ _ ih =>
      exact fun hG ↦ ih
        (step3Inv_cond (step3Inv_cond hG fun h₁ ↦ Or.inl ⟨rfl, h₁⟩) fun h₂ ↦ Or.inr ⟨rfl, h₂⟩)
  have hStep3 : Step4Inv W lam (algStep3Run W lam edges) := ⟨hfold edges hinit, fun x y hadj ↦ by
    rcases activeMergeGraph_adj_iff.mp hadj with ⟨v, e, rfl, rfl, ht⟩ | ⟨v, e, rfl, rfl, ht⟩ <;>
      exact ⟨{.vertex v, .edge e},
        pair_mem_foldl_algStep3EdgeUpdate edges (algInitFamily V) (Or.inr ⟨hedges e, ht⟩),
        by simp, by simp⟩⟩
  set F := algStep4Run (algStep3Run W lam edges)
  have hF : Step4Inv W lam F := step4Inv_algStep4Run hStep3
  have hn : ¬ HasOverlappingPair F := not_hasOverlappingPair_algStep4Run _
  have hmem_of_reach : ∀ {B : Finset _}, B ∈ F → ∀ {x y}, x ∈ B →
      (activeMergeGraph W lam).Reachable x y → y ∈ B := by
    intro B hBF x y hxB ⟨p⟩; induction p generalizing B with
    | nil => exact hxB
    | @cons a b _ hadj _ ih =>
      obtain ⟨C, hCF, haC, hbC⟩ := hF.2 a b hadj
      have hBC : B = C := by
        by_contra hne
        exact hn ⟨B, hBF, C, hCF, hne, ⟨a, Finset.mem_inter.mpr ⟨hxB, haC⟩⟩⟩
      exact ih hBF (hBC ▸ hbC)
  have hBeq : ∀ {B : Finset _}, B ∈ F → ∀ {x}, x ∈ B →
      B = multivectorOf (thresholdMultivectorField W lam) x := by
    intro B hBF x hxB; ext y; rw [mem_multivectorOf_thresholdMultivectorField_iff]
    exact ⟨fun hyB ↦ (hF.1.1 B hBF).2 x hxB y hyB, hmem_of_reach hBF hxB⟩
  ext B; refine ⟨fun hBF ↦ ?_, fun hBparts ↦ ?_⟩
  · obtain ⟨x, hxB⟩ := (hF.1.1 B hBF).1
    exact hBeq hBF hxB ▸ multivectorOf_mem_parts _ x
  · obtain ⟨x, hxB⟩ := (thresholdMultivectorField W lam).nonempty_of_mem_parts hBparts
    obtain ⟨C, hCF, hxC⟩ := Finset.mem_biUnion.mp (hF.1.2 ▸ Finset.mem_univ x)
    exact ((hBeq hCF hxC).trans (multivectorOf_eq_of_mem _ hBparts hxB)) ▸ hCF

/-- Every part of `thresholdMultivectorField W lam` induces a connected incidence subgraph. -/
theorem connected_induce_incidenceGraph_of_mem_parts {W : Matrix V V ℝ} {lam : ℝ}
    {B : Finset (GraphPoset (upperTriangularDigraph V))}
    (hB : B ∈ (thresholdMultivectorField W lam).parts) :
    ((incidenceGraph (upperTriangularDigraph V)).induce (B : Set _)).Connected := by
  obtain ⟨x, hxB⟩ := (thresholdMultivectorField W lam).nonempty_of_mem_parts hB
  have hBsupp : (B : Set _) = ((activeMergeGraph W lam).connectedComponentMk x).supp := by
    ext y; rw [Finset.mem_coe, ← multivectorOf_eq_of_mem _ hB hxB,
      mem_multivectorOf_thresholdMultivectorField_iff,
      SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
      SimpleGraph.reachable_comm]
  have hconn : ((activeMergeGraph W lam).induce (B : Set _)).Connected := by
    rw [hBsupp]; exact (SimpleGraph.ConnectedComponent.maximal_connected_induce_supp _).1
  exact SimpleGraph.Connected.mono
    (fun _ _ hadj ↦ activeMergeGraph_le_incidenceGraph W lam hadj) hconn
end AlgorithmCorrectness

section ConnectedUnionCoarsening
variable {V : Type*} {D : Digraph V} [Fintype V] [DecidableEq V] [DecidableRel D.Adj]
  (𝒱 : GraphMultivectorField D) (J : Finset (Finset (GraphPoset D))) (hJsub : J ⊆ 𝒱.parts)
  (hJne : J.Nonempty)
  (hconn : ((incidenceGraph D).induce
    ((J.biUnion id : Finset (GraphPoset D)) : Set (GraphPoset D))).Connected)
/-- Coarsening a graph multivector field along a subcollection with incidence-connected union. -/
def coarsenByConnectedUnion : GraphMultivectorField D :=
  coarsenByBlocks 𝒱 J hJsub hJne (isLocallyClosed_of_incidenceConnected _ hconn)
/-- Blocks of `coarsenByConnectedUnion`. -/
@[simp, grind =] theorem parts_coarsenByConnectedUnion :
    (coarsenByConnectedUnion 𝒱 J hJsub hJne hconn).parts = insert (J.biUnion id) (𝒱.parts \ J) :=
  parts_coarsenByBlocks 𝒱 J hJsub hJne _
/-- `coarsenByConnectedUnion` coarsens `𝒱`. -/
theorem le_coarsenByConnectedUnion : 𝒱 ≤ coarsenByConnectedUnion 𝒱 J hJsub hJne hconn :=
  le_coarsenByBlocks 𝒱 J hJsub hJne _
end ConnectedUnionCoarsening

end AlgorithmicConstruction

/-! ### Filtration monotonicity and critical thresholds -/

section Monotonicity
variable {V : Type*} [Fintype V] [LinearOrder V]
/-- Off-diagonal implication between active strict inequalities coarsens
`thresholdMultivectorField`. -/
theorem thresholdMultivectorField_mono_of_imp {W₁ W₂ : Matrix V V ℝ} {lam₁ lam₂ : ℝ}
    (h : ∀ i j : V, i ≠ j → lam₁ < W₁ i j → lam₂ < W₂ i j) :
    thresholdMultivectorField W₁ lam₁ ≤ thresholdMultivectorField W₂ lam₂ := by
  let _ : DecidableEq (activeMergeGraph W₁ lam₁).ConnectedComponent := Classical.decEq _
  let _ : DecidableEq (activeMergeGraph W₂ lam₂).ConnectedComponent := Classical.decEq _
  rw [MultivectorField.le_def, toFinpartition_thresholdMultivectorField,
    toFinpartition_thresholdMultivectorField, Finpartition.le_ker_iff]
  intro B hB x hx y hy
  have hxy : (activeMergeGraph W₁ lam₁).Reachable x y :=
    SimpleGraph.ConnectedComponent.eq.mp (Finpartition.eq_of_mem_parts_ker hB hx hy)
  exact SimpleGraph.ConnectedComponent.eq.mpr (hxy.mono (activeMergeGraph_mono_of_imp h))

variable (W : Matrix V V ℝ) {lam₁ lam₂ : ℝ}
/-- Decreasing the threshold coarsens `thresholdMultivectorField W`. -/
theorem thresholdMultivectorField_anti (h : lam₁ ≤ lam₂) :
    thresholdMultivectorField W lam₂ ≤ thresholdMultivectorField W lam₁ :=
  thresholdMultivectorField_mono_of_imp fun _ _ _ hlt ↦ lt_of_le_of_lt h hlt
/-- Canonical block-inclusion map from multivectors at `lam₂` to multivectors at `lam₁ ≤ lam₂`. -/
noncomputable def thresholdMGraphMap (_ : lam₁ ≤ lam₂)
    (B : {B // B ∈ (thresholdMultivectorField W lam₂).parts}) :
    {B // B ∈ (thresholdMultivectorField W lam₁).parts} :=
  multivectorSubtype (thresholdMultivectorField W lam₁)
    ((thresholdMultivectorField W lam₂).partRep B.2)
/-- Every block `B` at `lam₂` is contained in `(thresholdMGraphMap W h B).1`. -/
theorem subset_thresholdMGraphMap (h : lam₁ ≤ lam₂)
    (B : {B // B ∈ (thresholdMultivectorField W lam₂).parts}) :
    B.1 ⊆ (thresholdMGraphMap W h B).1 := by
  intro y hy; rw [thresholdMGraphMap, coe_multivectorSubtype]
  have hrep : multivectorOf (thresholdMultivectorField W lam₂)
      ((thresholdMultivectorField W lam₂).partRep B.2) = B.1 := by
    rw [multivectorOf_def]; exact (thresholdMultivectorField W lam₂).part_partRep B.2
  rw [← hrep] at hy; exact multivectorOf_mono (thresholdMultivectorField_anti W h) _ hy
/-- Evaluation of `thresholdMGraphMap W h` on `multivectorSubtype _ x`. -/
@[simp] theorem thresholdMGraphMap_multivectorSubtype (h : lam₁ ≤ lam₂)
    (x : GraphPoset (upperTriangularDigraph V)) :
    thresholdMGraphMap W h (multivectorSubtype (thresholdMultivectorField W lam₂) x) =
      multivectorSubtype (thresholdMultivectorField W lam₁) x := by
  refine (multivectorSubtype_eq_of_mem _ (subset_thresholdMGraphMap W h _ ?_)).symm
  rw [coe_multivectorSubtype]; exact mem_multivectorOf_self _ x
/-- `thresholdMGraphMap W h` preserves directed adjacency in `mGraph` for `lam₁ ≤ lam₂`. -/
theorem thresholdMGraphMap_adj (h : lam₁ ≤ lam₂)
    {B₁ B₂ : {B // B ∈ (thresholdMultivectorField W lam₂).parts}}
    (hadj : (mGraph (thresholdMultivectorField W lam₂)).Adj B₁ B₂) :
    (mGraph (thresholdMultivectorField W lam₁)).Adj
      (thresholdMGraphMap W h B₁) (thresholdMGraphMap W h B₂) :=
  mGraph_adj_of_le (subset_thresholdMGraphMap W h B₁) (subset_thresholdMGraphMap W h B₂) hadj
/-- Decreasing the threshold coarsens `morsePartition (thresholdMultivectorField W ·)`. -/
theorem thresholdMorsePartition_anti (h : lam₁ ≤ lam₂) :
    morsePartition (thresholdMultivectorField W lam₂) ≤
      morsePartition (thresholdMultivectorField W lam₁) :=
  morsePartition_mono (thresholdMultivectorField_anti W h)
/-- As the threshold decreases (`lam₁ ≤ lam₂`), the number of Morse sets cannot increase. -/
theorem card_thresholdMorsePartition_mono (h : lam₁ ≤ lam₂) :
    #(morsePartition (thresholdMultivectorField W lam₁)).parts ≤
      #(morsePartition (thresholdMultivectorField W lam₂)).parts :=
  card_parts_morsePartition_anti (thresholdMultivectorField_anti W h)
end Monotonicity

/-- Finite set $\Lambda^* = \{W(i, j) : i \neq j\}$ of off-diagonal critical threshold values. -/
noncomputable def criticalThresholds {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) : Finset ℝ :=
  @Finset.image (V × V) ℝ (Classical.decEq ℝ)
    (fun p ↦ W p.1 p.2) (Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2)
/-- Definitional unfolding of `criticalThresholds`. -/
theorem criticalThresholds_def {V : Type*} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ) :
    criticalThresholds W = @Finset.image (V × V) ℝ (Classical.decEq ℝ)
      (fun p ↦ W p.1 p.2) (Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2) := by rfl
/-- Membership characterization for `criticalThresholds W`. -/
@[simp, grind =] theorem mem_criticalThresholds_iff {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} {c : ℝ} :
    c ∈ criticalThresholds W ↔ ∃ i j : V, i ≠ j ∧ W i j = c := by
  let _ : DecidableEq ℝ := Classical.decEq ℝ
  rw [criticalThresholds_def, Finset.mem_image]; simp [Prod.exists]
/-- If no critical threshold of `W` lies in `(lam₁, lam₂]`, `thresholdMultivectorField W` is
constant across `[lam₁, lam₂]`. -/
theorem thresholdMultivectorField_eq_of_no_critical_in_Ioc {V : Type*} [Fintype V]
    [LinearOrder V] {W : Matrix V V ℝ} {lam₁ lam₂ : ℝ} (h : lam₁ ≤ lam₂)
    (hno : ∀ c ∈ criticalThresholds W, ¬ (lam₁ < c ∧ c ≤ lam₂)) :
    thresholdMultivectorField W lam₁ = thresholdMultivectorField W lam₂ := by
  refine le_antisymm (thresholdMultivectorField_mono_of_imp fun i j hij h₁ ↦ ?_)
    (thresholdMultivectorField_anti W h)
  exact lt_of_not_ge fun hle ↦
    hno (W i j) (mem_criticalThresholds_iff.mpr ⟨i, j, hij, rfl⟩) ⟨h₁, hle⟩
/-- As `lam` varies over `ℝ`, `thresholdMultivectorField W` takes only finitely many values. -/
theorem finite_range_thresholdMultivectorField {V : Type*} [Fintype V] [LinearOrder V]
    (W : Matrix V V ℝ) : (Set.range (thresholdMultivectorField W)).Finite := by
  have _ : Finite (GraphMultivectorField (upperTriangularDigraph V)) :=
    Finite.of_injective (fun 𝒱 : GraphMultivectorField (upperTriangularDigraph V) ↦ 𝒱.parts)
      fun _ _ ↦ MultivectorField.ext
  exact Set.toFinite _

end Papers.arxiv_2603_00677
