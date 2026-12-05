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

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2603_00677.ConleyHomology
public import Papers.arxiv_2603_00677.MultivectorField

/-!
# Graph Posets, Graph Multivector Fields, and Homological Bounds

This module formalizes the graph-poset specialization of combinatorial multivector fields for
directed graphs `D : Digraph V`, establishing:

1. **Graph poset and face order**: the height-$1$ incidence poset
   `Papers.arxiv_2603_00677.GraphPoset D` on vertices `V` and directed arcs
   `{p : V × V // D.Adj p.1 p.2}`, its bijection `Papers.arxiv_2603_00677.graphPosetEquivSum`
   with `V ⊕ {p : V × V // D.Adj p.1 p.2}`, its cardinality formula
   `Papers.arxiv_2603_00677.card_graphPoset`, and strict-chain height bounds.
2. **Upper Alexandroff topology on graph posets**: order-convexity of every subset
   `Papers.arxiv_2603_00677.ordConnected_graphPoset` and combinatorial characterization of closed
   subsets `Papers.arxiv_2603_00677.isClosed_upperSet_graphPoset_iff`.
3. **Graph multivector fields and coarsening**: `Papers.arxiv_2603_00677.GraphMultivectorField`,
   the discrete singleton and whole-space fields
   `Papers.arxiv_2603_00677.singletonGraphMultivectorField` and
   `Papers.arxiv_2603_00677.wholeSpaceGraphMultivectorField`, and block-union coarsening
   `Papers.arxiv_2603_00677.coarsenByBlocks` /
   `Papers.arxiv_2603_00677.coarsenGraphMultivectorField`.
4. **Graph inclusion**: equivalence between subgraph inclusion `D₁ ≤ D₂`, arcwise implication,
   arc-set inclusion `D₁.arcSet ⊆ D₂.arcSet`, and induced order embedding of graph posets.
5. **Incidence closure, mouth, local closedness, and higher Conley homology vanishing**: explicit
   formulas for `posetClosure` and `posetMouth` via
   `Papers.arxiv_2603_00677.incidentVertices`, closedness of vertex subsets, unconditional
   local closedness `Papers.arxiv_2603_00677.isLocallyClosed_upperSet_graphPoset` (and its
   specialization `Papers.arxiv_2603_00677.isLocallyClosed_of_incidenceConnected`), and
   vanishing of `conleyIndex` and `conleyBetti` in all degrees `k + 2`.

## Main declarations

- `Papers.arxiv_2603_00677.GraphPoset`, `Papers.arxiv_2603_00677.graphPosetEquivSum`,
  `Papers.arxiv_2603_00677.instFintypeGraphPoset`, `Papers.arxiv_2603_00677.card_graphPoset`,
  `Papers.arxiv_2603_00677.instPartialOrderGraphPoset`,
  `Papers.arxiv_2603_00677.graphPoset_le_iff`,
  `Papers.arxiv_2603_00677.vertex_le_vertex_iff`,
  `Papers.arxiv_2603_00677.le_vertex_iff`, `Papers.arxiv_2603_00677.edge_le_iff`,
  `Papers.arxiv_2603_00677.vertex_le_edge_iff`,
  `Papers.arxiv_2603_00677.vertex_lt_edge_iff`,
  `Papers.arxiv_2603_00677.not_strictMono_graphPoset_fin_three`: graph poset type, cardinality,
  and height-$1$ partial order API.
- `Papers.arxiv_2603_00677.ordConnected_graphPoset`,
  `Papers.arxiv_2603_00677.isClosed_upperSet_graphPoset_iff`,
  `Papers.arxiv_2603_00677.isOpen_upperSet_graphPoset_iff`: convexity and closedness/openness
  in `Topology.upperSet (GraphPoset D)`.
- `Papers.arxiv_2603_00677.GraphMultivectorField`,
  `Papers.arxiv_2603_00677.GraphMultivectorField.existsUnique_part`,
  `Papers.arxiv_2603_00677.GraphMultivectorField.disjoint_of_ne`,
  `Papers.arxiv_2603_00677.GraphMultivectorField.eq_of_inter_nonempty`,
  `Papers.arxiv_2603_00677.GraphMultivectorField.isLocallyClosed_parts`: graph multivector
  fields and their defining partition and local-closedness properties.
- `Papers.arxiv_2603_00677.singletonGraphMultivectorField`,
  `Papers.arxiv_2603_00677.wholeSpaceGraphMultivectorField`,
  `Papers.arxiv_2603_00677.parts_singletonGraphMultivectorField`,
  `Papers.arxiv_2603_00677.parts_wholeSpaceGraphMultivectorField`: existence of trivial graph
  multivector fields.
- `Papers.arxiv_2603_00677.coarsenByBlocks`,
  `Papers.arxiv_2603_00677.parts_coarsenByBlocks`,
  `Papers.arxiv_2603_00677.le_coarsenByBlocks`,
  `Papers.arxiv_2603_00677.coarsenGraphMultivectorField`,
  `Papers.arxiv_2603_00677.parts_coarsenGraphMultivectorField`,
  `Papers.arxiv_2603_00677.le_coarsenGraphMultivectorField`: block-union coarsening.
- `Papers.arxiv_2603_00677.graphInclusion_iff_adj`,
  `Papers.arxiv_2603_00677.graphInclusion_iff_arcSet_subset`,
  `Papers.arxiv_2603_00677.graphPosetOrderEmbedding`: graph inclusion and induced face-order
  embeddings.
- `Papers.arxiv_2603_00677.incidenceGraph`,
  `Papers.arxiv_2603_00677.incidenceGraph_adj_iff`,
  `Papers.arxiv_2603_00677.incidentVertices`,
  `Papers.arxiv_2603_00677.posetClosure_graphPoset_eq`,
  `Papers.arxiv_2603_00677.posetMouth_graphPoset_eq`,
  `Papers.arxiv_2603_00677.posetMouth_graphPoset_subset_range_vertex`,
  `Papers.arxiv_2603_00677.isClosed_upperSet_of_subset_range_vertex`,
  `Papers.arxiv_2603_00677.isLocallyClosed_upperSet_graphPoset`,
  `Papers.arxiv_2603_00677.isLocallyClosed_of_incidenceConnected`: incidence graph, closure and
  mouth computation, and local closedness.
- `Papers.arxiv_2603_00677.subsingleton_conleyIndex_graphPoset_gt_one`,
  `Papers.arxiv_2603_00677.conleyBetti_graphPoset_gt_one`: vanishing of the Conley index and
  Conley Betti numbers above degree $1$.

## Source correspondence

- Source file: `main.tex` (`arXiv:2603.00677v1`).
- Graph poset and local closedness (lines 608--646):
  `Papers.arxiv_2603_00677.GraphPoset`, `Papers.arxiv_2603_00677.instPartialOrderGraphPoset`,
  `Papers.arxiv_2603_00677.ordConnected_graphPoset`,
  `Papers.arxiv_2603_00677.isClosed_upperSet_graphPoset_iff`.
- Graph multivector fields (lines 658--675):
  `Papers.arxiv_2603_00677.GraphMultivectorField`,
  `Papers.arxiv_2603_00677.GraphMultivectorField.existsUnique_part`,
  `Papers.arxiv_2603_00677.GraphMultivectorField.eq_of_inter_nonempty`,
  `Papers.arxiv_2603_00677.GraphMultivectorField.isLocallyClosed_parts`.
- `\label{prop:existence}` (lines 707--725):
  `Papers.arxiv_2603_00677.singletonGraphMultivectorField`,
  `Papers.arxiv_2603_00677.wholeSpaceGraphMultivectorField`,
  `Papers.arxiv_2603_00677.parts_singletonGraphMultivectorField`,
  `Papers.arxiv_2603_00677.parts_wholeSpaceGraphMultivectorField`.
- `\label{prop:coarsening-lc-fixed}` (lines 729--767):
  `Papers.arxiv_2603_00677.coarsenByBlocks`,
  `Papers.arxiv_2603_00677.parts_coarsenByBlocks`,
  `Papers.arxiv_2603_00677.le_coarsenByBlocks`,
  `Papers.arxiv_2603_00677.coarsenGraphMultivectorField`.
- `\label{def:graph-inclusion}` (lines 849--862):
  `Papers.arxiv_2603_00677.graphInclusion_iff_adj`,
  `Papers.arxiv_2603_00677.graphInclusion_iff_arcSet_subset`,
  `Papers.arxiv_2603_00677.graphPosetOrderEmbedding`.
- `\label{prop:connected-implies-locallyclosed}` (lines 1267--1315):
  `Papers.arxiv_2603_00677.incidenceGraph`,
  `Papers.arxiv_2603_00677.incidentVertices`,
  `Papers.arxiv_2603_00677.posetClosure_graphPoset_eq`,
  `Papers.arxiv_2603_00677.posetMouth_graphPoset_eq`,
  `Papers.arxiv_2603_00677.posetMouth_graphPoset_subset_range_vertex`,
  `Papers.arxiv_2603_00677.isClosed_upperSet_of_subset_range_vertex`,
  `Papers.arxiv_2603_00677.isLocallyClosed_upperSet_graphPoset`,
  `Papers.arxiv_2603_00677.isLocallyClosed_of_incidenceConnected`.
- `\label{prop:homology-lc}` (lines 1490--1502):
  `Papers.arxiv_2603_00677.subsingleton_conleyIndex_graphPoset_gt_one`,
  `Papers.arxiv_2603_00677.conleyBetti_graphPoset_gt_one`.
-/

public section

namespace Papers.arxiv_2603_00677

open Relation Set
open scoped Finset

/-! ### Graph poset and height-one face order -/

section GraphPosetAndOrder

/-- Elements of the incidence poset $X_G = V \cup E$ associated to a directed graph `D`. -/
inductive GraphPoset {V : Type*} (D : Digraph V) : Type _
  /-- A vertex element $v \in V$. -/
  | vertex (v : V)
  /-- A directed edge element $e = (v_i, v_j) \in E$. -/
  | edge (e : {p : V × V // D.Adj p.1 p.2})
  deriving DecidableEq

/-- If `V` is nonempty, then `GraphPoset D` is nonempty. -/
instance instNonemptyGraphPoset {V : Type*} (D : Digraph V) [Nonempty V] :
    Nonempty (GraphPoset D) :=
  ⟨.vertex (Classical.arbitrary V)⟩

/-- Canonical equivalence between `GraphPoset D` and the disjoint sum of vertices and edges. -/
def graphPosetEquivSum {V : Type*} (D : Digraph V) :
    GraphPoset D ≃ V ⊕ {p : V × V // D.Adj p.1 p.2} where
  toFun
    | .vertex v => Sum.inl v
    | .edge e => Sum.inr e
  invFun
    | Sum.inl v => .vertex v
    | Sum.inr e => .edge e
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- Forward evaluation of `graphPosetEquivSum` on a vertex element. -/
@[simp] theorem graphPosetEquivSum_vertex {V : Type*} (D : Digraph V) (v : V) :
    graphPosetEquivSum D (.vertex v) = Sum.inl v := by rfl

/-- Forward evaluation of `graphPosetEquivSum` on an edge element. -/
@[simp] theorem graphPosetEquivSum_edge {V : Type*} (D : Digraph V)
    (e : {p : V × V // D.Adj p.1 p.2}) :
    graphPosetEquivSum D (.edge e) = Sum.inr e := by rfl

/-- Inverse evaluation of `graphPosetEquivSum` on `Sum.inl v`. -/
@[simp] theorem graphPosetEquivSum_symm_inl {V : Type*} (D : Digraph V) (v : V) :
    (graphPosetEquivSum D).symm (Sum.inl v) = .vertex v := by rfl

/-- Inverse evaluation of `graphPosetEquivSum` on `Sum.inr e`. -/
@[simp] theorem graphPosetEquivSum_symm_inr {V : Type*} (D : Digraph V)
    (e : {p : V × V // D.Adj p.1 p.2}) :
    (graphPosetEquivSum D).symm (Sum.inr e) = .edge e := by rfl

/-- Finiteness of `GraphPoset D` for a finite vertex type `V` and decidable adjacency. -/
instance instFintypeGraphPoset {V : Type*} (D : Digraph V) [Fintype V] [DecidableRel D.Adj] :
    Fintype (GraphPoset D) :=
  Fintype.ofEquiv _ (graphPosetEquivSum D).symm

/-- Cardinality of `GraphPoset D` equals $|V| + |E|$. -/
theorem card_graphPoset {V : Type*} (D : Digraph V) [Fintype V] [DecidableRel D.Adj] :
    Fintype.card (GraphPoset D) = Fintype.card V + Fintype.card {p : V × V // D.Adj p.1 p.2} := by
  rw [Fintype.card_congr (graphPosetEquivSum D), Fintype.card_sum]

/-- Face partial order on `GraphPoset D`: vertices lie below their incident edges. -/
@[instance_reducible]
instance instPartialOrderGraphPoset {V : Type*} (D : Digraph V) :
    PartialOrder (GraphPoset D) where
  le x y := x = y ∨ ∃ v e, x = .vertex v ∧ y = .edge e ∧ (v = e.1.1 ∨ v = e.1.2)
  le_refl _ := Or.inl rfl
  le_trans _ _ _ hxy hyz := by
    rcases hxy with rfl | ⟨v, e, rfl, rfl, hve⟩
    · exact hyz
    · rcases hyz with rfl | ⟨_, _, hcontra, _⟩
      · exact Or.inr ⟨v, e, rfl, rfl, hve⟩
      · cases hcontra
  le_antisymm _ _ hxy hyx := by
    rcases hxy with rfl | ⟨_, _, rfl, rfl, _⟩
    · rfl
    · rcases hyx with hcontra | ⟨_, _, hcontra, _⟩ <;> cases hcontra

section OrderAPI

variable {V : Type*} {D : Digraph V}

/-- Definitional characterization of `≤` on `GraphPoset D`. -/
theorem graphPoset_le_iff {x y : GraphPoset D} :
    x ≤ y ↔ x = y ∨ ∃ v e, x = .vertex v ∧ y = .edge e ∧ (v = e.1.1 ∨ v = e.1.2) := .rfl

/-- An element precedes a vertex `.vertex v` iff it equals `.vertex v`. -/
@[simp] theorem le_vertex_iff {x : GraphPoset D} {v : V} :
    x ≤ .vertex v ↔ x = .vertex v := by
  rw [graphPoset_le_iff]
  refine ⟨fun h ↦ h.elim id fun ⟨_, _, _, hc, _⟩ ↦ ?_, Or.inl⟩
  cases hc

/-- No element is strictly below a vertex `.vertex v` in `GraphPoset D`. -/
@[simp] theorem not_lt_vertex (x : GraphPoset D) (v : V) : ¬ x < .vertex v :=
  fun h ↦ h.ne (le_vertex_iff.mp h.le)

/-- Two vertices are comparable in `GraphPoset D` iff they are equal. -/
theorem vertex_le_vertex_iff {v w : V} :
    (GraphPoset.vertex v : GraphPoset D) ≤ .vertex w ↔ v = w := by
  simp

/-- An edge `.edge e` precedes `y` iff `y = .edge e`. -/
@[simp] theorem edge_le_iff {e : {p : V × V // D.Adj p.1 p.2}} {y : GraphPoset D} :
    .edge e ≤ y ↔ y = .edge e := by
  rw [graphPoset_le_iff]
  refine ⟨fun h ↦ h.elim Eq.symm fun ⟨_, _, hc, _⟩ ↦ ?_, fun h ↦ Or.inl h.symm⟩
  cases hc

/-- No element is strictly above an edge `.edge e` in `GraphPoset D`. -/
@[simp] theorem not_edge_lt (e : {p : V × V // D.Adj p.1 p.2}) (y : GraphPoset D) :
    ¬ .edge e < y :=
  fun h ↦ h.ne (edge_le_iff.mp h.le).symm

/-- Two edges are comparable in `GraphPoset D` iff they are equal. -/
theorem edge_le_edge_iff {e₁ e₂ : {p : V × V // D.Adj p.1 p.2}} :
    (GraphPoset.edge e₁ : GraphPoset D) ≤ .edge e₂ ↔ e₁ = e₂ := by
  simp [eq_comm]

/-- A vertex `.vertex v` precedes an edge `.edge e` iff `v` is an endpoint of `e`. -/
@[simp] theorem vertex_le_edge_iff {v : V} {e : {p : V × V // D.Adj p.1 p.2}} :
    (GraphPoset.vertex v : GraphPoset D) ≤ .edge e ↔ v = e.1.1 ∨ v = e.1.2 := by
  rw [graphPoset_le_iff]
  refine ⟨fun h ↦ h.elim (fun hc ↦ by cases hc) fun ⟨_, _, hv, he, hve⟩ ↦ ?_,
    fun h ↦ Or.inr ⟨v, e, rfl, rfl, h⟩⟩
  cases hv; cases he; exact hve

/-- A vertex `.vertex v` is strictly below `.edge e` iff `v` is an endpoint of `e`. -/
@[simp] theorem vertex_lt_edge_iff {v : V} {e : {p : V × V // D.Adj p.1 p.2}} :
    (GraphPoset.vertex v : GraphPoset D) < .edge e ↔ v = e.1.1 ∨ v = e.1.2 := by
  rw [lt_iff_le_and_ne, vertex_le_edge_iff]
  exact ⟨And.left, fun h ↦ ⟨h, fun hc ↦ by cases hc⟩⟩

/-- `GraphPoset D` admits no strictly monotone $3$-chain. -/
theorem not_strictMono_graphPoset_fin_three (c : Fin 3 → GraphPoset D) : ¬ StrictMono c := by
  intro hc
  have h01 : c 0 < c 1 := hc (by decide : (0 : Fin 3) < 1)
  have h12 : c 1 < c 2 := hc (by decide : (1 : Fin 3) < 2)
  cases h1 : c 1 with
  | vertex v => exact h01.ne (le_vertex_iff.mp (h1 ▸ h01.le) |>.trans h1.symm)
  | edge e => exact h12.ne (h1.trans (edge_le_iff.mp (h1 ▸ h12.le)).symm)

/-- `GraphPoset D` admits no strictly monotone chain of length $k + 3$. -/
theorem not_strictMono_graphPoset {k : ℕ} (c : Fin (k + 3) → GraphPoset D) : ¬ StrictMono c :=
  fun h ↦ not_strictMono_graphPoset_fin_three (fun i : Fin 3 ↦ c ⟨i.1, by omega⟩)
    (h.comp fun _ _ hij ↦ hij)

end OrderAPI

end GraphPosetAndOrder

/-! ### Order-convexity and closed/open sets in the upper Alexandroff topology -/

section GraphPosetTopology

variable {V : Type*} {D : Digraph V}

/-- Every subset of `GraphPoset D` is order-convex (`OrdConnected`) because the poset has height
at most $1$. -/
theorem ordConnected_graphPoset (A : Set (GraphPoset D)) : OrdConnected A where
  out' x hx z hz y hy := by
    obtain ⟨hxy, hyz⟩ := hy
    cases y with
    | vertex v =>
      rw [le_vertex_iff.mp hxy] at hx
      exact hx
    | edge e =>
      rw [edge_le_iff.mp hyz] at hz
      exact hz

/-- A subset of `GraphPoset D` is closed in `Topology.upperSet (GraphPoset D)` iff every edge
in it has both endpoints in it. -/
theorem isClosed_upperSet_graphPoset_iff {A : Set (GraphPoset D)} :
    @IsClosed (GraphPoset D) (Topology.upperSet (GraphPoset D)) A ↔
      ∀ e : {p : V × V // D.Adj p.1 p.2},
        GraphPoset.edge e ∈ A → GraphPoset.vertex e.1.1 ∈ A ∧ GraphPoset.vertex e.1.2 ∈ A := by
  rw [isClosed_upperSet_iff]
  refine ⟨fun h e he ↦
      ⟨h (vertex_le_edge_iff.mpr (Or.inl rfl)) he,
        h (vertex_le_edge_iff.mpr (Or.inr rfl)) he⟩,
    fun h x y hxy hy ↦ ?_⟩
  rcases graphPoset_le_iff.mp hxy with rfl | ⟨v, e, rfl, rfl, hve⟩
  · exact hy
  · exact hve.elim (fun hv ↦ hv ▸ (h e hy).1) (fun hv ↦ hv ▸ (h e hy).2)

/-- A subset of `GraphPoset D` is open in `Topology.upperSet (GraphPoset D)` iff whenever a
vertex belongs to it, every incident edge belongs to it. -/
theorem isOpen_upperSet_graphPoset_iff {A : Set (GraphPoset D)} :
    @IsOpen (GraphPoset D) (Topology.upperSet (GraphPoset D)) A ↔
      ∀ (v : V) (e : {p : V × V // D.Adj p.1 p.2}),
        GraphPoset.vertex v ∈ A → (v = e.1.1 ∨ v = e.1.2) → GraphPoset.edge e ∈ A := by
  rw [isOpen_upperSet_iff]
  refine ⟨fun h v e hv hve ↦ h (vertex_le_edge_iff.mpr hve) hv, fun h x y hxy hx ↦ ?_⟩
  rcases graphPoset_le_iff.mp hxy with rfl | ⟨v, e, rfl, rfl, hve⟩
  · exact hx
  · exact h v e hx hve

end GraphPosetTopology

/-! ### Graph multivector fields, trivial existence, and block-union coarsening -/

section GraphMultivectorFields

/-- A graph multivector field on `D` is a combinatorial multivector field on `GraphPoset D`. -/
abbrev GraphMultivectorField {V : Type*} (D : Digraph V) [Fintype V] [DecidableEq V]
    [DecidableRel D.Adj] : Type _ :=
  MultivectorField (GraphPoset D)

section PartitionProperties

variable {V : Type*} {D : Digraph V} [Fintype V] [DecidableEq V] [DecidableRel D.Adj]

/-- Every element (vertex or edge) of `GraphPoset D` belongs to a unique block of a graph
multivector field. -/
theorem GraphMultivectorField.existsUnique_part (𝒱 : GraphMultivectorField D)
    (x : GraphPoset D) : ∃! B ∈ 𝒱.parts, x ∈ B :=
  𝒱.existsUnique_mem (Finset.mem_univ x)

/-- Distinct blocks of a graph multivector field are disjoint. -/
theorem GraphMultivectorField.disjoint_of_ne (𝒱 : GraphMultivectorField D)
    {B₁ B₂ : Finset (GraphPoset D)} (hB₁ : B₁ ∈ 𝒱.parts) (hB₂ : B₂ ∈ 𝒱.parts)
    (hne : B₁ ≠ B₂) : Disjoint B₁ B₂ :=
  𝒱.disjoint hB₁ hB₂ hne

/-- Any two intersecting blocks of a graph multivector field coincide. -/
theorem GraphMultivectorField.eq_of_inter_nonempty (𝒱 : GraphMultivectorField D)
    {B₁ B₂ : Finset (GraphPoset D)} (hB₁ : B₁ ∈ 𝒱.parts) (hB₂ : B₂ ∈ 𝒱.parts)
    (hinter : (B₁ ∩ B₂).Nonempty) : B₁ = B₂ := by
  by_contra hne
  exact Finset.not_disjoint_iff_nonempty_inter.mpr hinter (𝒱.disjoint hB₁ hB₂ hne)

/-- Every block of a graph multivector field is locally closed in `Topology.upperSet`. -/
theorem GraphMultivectorField.isLocallyClosed_parts (𝒱 : GraphMultivectorField D)
    {B : Finset (GraphPoset D)} (hB : B ∈ 𝒱.parts) :
    @IsLocallyClosed (GraphPoset D) (Topology.upperSet (GraphPoset D)) (B : Set (GraphPoset D)) :=
  MultivectorField.isLocallyClosed_parts 𝒱 B hB

end PartitionProperties

section TrivialFields

variable {V : Type*} (D : Digraph V) [Fintype V] [DecidableEq V] [DecidableRel D.Adj]

/-- The singleton graph multivector field $\{\{x\} : x \in X_G\}$. -/
def singletonGraphMultivectorField : GraphMultivectorField D := ⊥

/-- Definitional equation for `singletonGraphMultivectorField`. -/
theorem singletonGraphMultivectorField_def :
    singletonGraphMultivectorField D = ⊥ := by rfl

/-- The blocks of `singletonGraphMultivectorField D` are the singleton finsets `{x}`. -/
@[simp] theorem parts_singletonGraphMultivectorField :
    (singletonGraphMultivectorField D).parts =
      Finset.univ.image fun x : GraphPoset D ↦ ({x} : Finset (GraphPoset D)) := by
  ext B
  simp [singletonGraphMultivectorField, eq_comm]

/-- Membership characterization for blocks of `singletonGraphMultivectorField D`. -/
theorem mem_parts_singletonGraphMultivectorField_iff {B : Finset (GraphPoset D)} :
    B ∈ (singletonGraphMultivectorField D).parts ↔ ∃ x : GraphPoset D, B = {x} := by
  simp [singletonGraphMultivectorField, eq_comm]

/-- The singleton graph multivector field has `Fintype.card (GraphPoset D)` blocks. -/
theorem card_parts_singletonGraphMultivectorField :
    #(singletonGraphMultivectorField D).parts = Fintype.card (GraphPoset D) := by
  rw [singletonGraphMultivectorField_def, MultivectorField.toFinpartition_bot,
    Finpartition.card_bot, Finset.card_univ]

/-- The whole-space graph multivector field $\{X_G\}$ (empty when $V = \emptyset$). -/
def wholeSpaceGraphMultivectorField : GraphMultivectorField D := ⊤

/-- Definitional equation for `wholeSpaceGraphMultivectorField`. -/
theorem wholeSpaceGraphMultivectorField_def :
    wholeSpaceGraphMultivectorField D = ⊤ := by rfl

/-- When `V` is nonempty, `wholeSpaceGraphMultivectorField D` has the single block
`Finset.univ`. -/
@[simp] theorem parts_wholeSpaceGraphMultivectorField [Nonempty V] :
    (wholeSpaceGraphMultivectorField D).parts = {Finset.univ} := by
  rw [wholeSpaceGraphMultivectorField_def, MultivectorField.toFinpartition_top]
  exact Finpartition.parts_top Finset.univ_nonempty.ne_empty

/-- When `V` is empty, `wholeSpaceGraphMultivectorField D` has no blocks. -/
@[simp] theorem parts_wholeSpaceGraphMultivectorField_of_isEmpty [IsEmpty V] :
    (wholeSpaceGraphMultivectorField D).parts = ∅ := by
  have _ : IsEmpty (GraphPoset D) := (graphPosetEquivSum D).isEmpty
  rw [wholeSpaceGraphMultivectorField_def, MultivectorField.toFinpartition_top]
  exact Finpartition.parts_eq_empty_iff.mpr Finset.univ_eq_empty

/-- Every graph multivector field coarsens `singletonGraphMultivectorField D`. -/
theorem singletonGraphMultivectorField_le (𝒱 : GraphMultivectorField D) :
    singletonGraphMultivectorField D ≤ 𝒱 :=
  bot_le

/-- Every graph multivector field refines `wholeSpaceGraphMultivectorField D`. -/
theorem le_wholeSpaceGraphMultivectorField (𝒱 : GraphMultivectorField D) :
    𝒱 ≤ wholeSpaceGraphMultivectorField D :=
  le_top

end TrivialFields

section CoarseningByBlocks

variable {X : Type*} [PartialOrder X] [Fintype X] [DecidableEq X]

private theorem biUnion_nonempty_of_subset {𝒱 : MultivectorField X} {J : Finset (Finset X)}
    (hJsub : J ⊆ 𝒱.parts) (hJne : J.Nonempty) : (J.biUnion id).Nonempty := by
  obtain ⟨B, hBJ⟩ := hJne
  obtain ⟨x, hxB⟩ := 𝒱.nonempty_of_mem_parts (hJsub hBJ)
  exact ⟨x, Finset.mem_biUnion.mpr ⟨B, hBJ, hxB⟩⟩

private theorem supIndep_insert_biUnion_sdiff {𝒱 : MultivectorField X} {J : Finset (Finset X)}
    (hJsub : J ⊆ 𝒱.parts) :
    (insert (J.biUnion id) (𝒱.parts \ J)).SupIndep id := by
  refine (𝒱.supIndep.subset Finset.sdiff_subset).insert ?_
  rw [Finset.sup_eq_biUnion, Finset.disjoint_left]
  intro x hxJ hxsdiff
  obtain ⟨B₁, hB₁J, hxB₁⟩ := Finset.mem_biUnion.mp hxJ
  obtain ⟨B₂, hB₂sdiff, hxB₂⟩ := Finset.mem_biUnion.mp hxsdiff
  obtain ⟨hB₂parts, hB₂notJ⟩ := Finset.mem_sdiff.mp hB₂sdiff
  have hne : B₁ ≠ B₂ := fun h ↦ hB₂notJ (h ▸ hB₁J)
  exact Finset.disjoint_left.mp (𝒱.disjoint (hJsub hB₁J) hB₂parts hne) hxB₁ hxB₂

private theorem sup_insert_biUnion_sdiff {𝒱 : MultivectorField X} {J : Finset (Finset X)}
    (hJsub : J ⊆ 𝒱.parts) :
    (insert (J.biUnion id) (𝒱.parts \ J)).sup id = Finset.univ := by
  rw [Finset.sup_insert, id_eq, ← Finset.sup_eq_biUnion, ← Finset.sup_union,
    Finset.union_sdiff_of_subset hJsub]
  exact 𝒱.sup_parts

private theorem bot_notMem_insert_biUnion_sdiff {𝒱 : MultivectorField X} {J : Finset (Finset X)}
    (hJsub : J ⊆ 𝒱.parts) (hJne : J.Nonempty) :
    ⊥ ∉ insert (J.biUnion id) (𝒱.parts \ J) := by
  rw [Finset.mem_insert, not_or]
  exact ⟨(biUnion_nonempty_of_subset hJsub hJne).ne_empty.symm,
    fun h ↦ 𝒱.bot_notMem (Finset.sdiff_subset h)⟩

/-- Coarsening a combinatorial multivector field `𝒱` by merging a nonempty subcollection
`J ⊆ 𝒱.parts` into its union `J.biUnion id`, assuming that union is locally closed. -/
def coarsenByBlocks (𝒱 : MultivectorField X) (J : Finset (Finset X)) (hJsub : J ⊆ 𝒱.parts)
    (hJne : J.Nonempty)
    (hU : @IsLocallyClosed X (Topology.upperSet X) ((J.biUnion id : Finset X) : Set X)) :
    MultivectorField X where
  parts := insert (J.biUnion id) (𝒱.parts \ J)
  supIndep := supIndep_insert_biUnion_sdiff hJsub
  sup_parts := sup_insert_biUnion_sdiff hJsub
  bot_notMem := bot_notMem_insert_biUnion_sdiff hJsub hJne
  isLocallyClosed_parts B hB := by
    rcases Finset.mem_insert.mp hB with rfl | hBsdiff
    · exact hU
    · exact 𝒱.isLocallyClosed_parts B (Finset.sdiff_subset hBsdiff)

/-- The blocks of `coarsenByBlocks 𝒱 J hJsub hJne hU` are
`insert (J.biUnion id) (𝒱.parts \ J)`. -/
@[simp, grind =] theorem parts_coarsenByBlocks (𝒱 : MultivectorField X) (J : Finset (Finset X))
    (hJsub : J ⊆ 𝒱.parts) (hJne : J.Nonempty)
    (hU : @IsLocallyClosed X (Topology.upperSet X) ((J.biUnion id : Finset X) : Set X)) :
    (coarsenByBlocks 𝒱 J hJsub hJne hU).parts = insert (J.biUnion id) (𝒱.parts \ J) := by
  rfl

/-- Merging a subcollection of blocks yields a coarsening of `𝒱`. -/
theorem le_coarsenByBlocks (𝒱 : MultivectorField X) (J : Finset (Finset X))
    (hJsub : J ⊆ 𝒱.parts) (hJne : J.Nonempty)
    (hU : @IsLocallyClosed X (Topology.upperSet X) ((J.biUnion id : Finset X) : Set X)) :
    𝒱 ≤ coarsenByBlocks 𝒱 J hJsub hJne hU := by
  intro B hB
  rw [parts_coarsenByBlocks]
  by_cases hBJ : B ∈ J
  · exact ⟨J.biUnion id, Finset.mem_insert_self _ _, Finset.subset_biUnion_of_mem id hBJ⟩
  · exact ⟨B, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hB, hBJ⟩), Subset.rfl⟩

/-- Coarsening a graph multivector field `𝒱` by merging a nonempty subcollection `J ⊆ 𝒱.parts`
into its union `J.biUnion id` (every subset of `GraphPoset D` is automatically locally
closed). -/
def coarsenGraphMultivectorField {V : Type*} {D : Digraph V} [Fintype V] [DecidableEq V]
    [DecidableRel D.Adj] (𝒱 : GraphMultivectorField D) (J : Finset (Finset (GraphPoset D)))
    (hJsub : J ⊆ 𝒱.parts) (hJne : J.Nonempty) : GraphMultivectorField D :=
  coarsenByBlocks 𝒱 J hJsub hJne
    (isLocallyClosed_upperSet_iff_ordConnected.mpr (ordConnected_graphPoset _))

/-- The blocks of `coarsenGraphMultivectorField 𝒱 J hJsub hJne` are
`insert (J.biUnion id) (𝒱.parts \ J)`. -/
@[simp, grind =] theorem parts_coarsenGraphMultivectorField {V : Type*} {D : Digraph V}
    [Fintype V] [DecidableEq V] [DecidableRel D.Adj] (𝒱 : GraphMultivectorField D)
    (J : Finset (Finset (GraphPoset D))) (hJsub : J ⊆ 𝒱.parts) (hJne : J.Nonempty) :
    (coarsenGraphMultivectorField 𝒱 J hJsub hJne).parts =
      insert (J.biUnion id) (𝒱.parts \ J) := by
  rfl

/-- Merging a nonempty subcollection of blocks yields a coarsening of a graph multivector
field. -/
theorem le_coarsenGraphMultivectorField {V : Type*} {D : Digraph V} [Fintype V] [DecidableEq V]
    [DecidableRel D.Adj] (𝒱 : GraphMultivectorField D) (J : Finset (Finset (GraphPoset D)))
    (hJsub : J ⊆ 𝒱.parts) (hJne : J.Nonempty) :
    𝒱 ≤ coarsenGraphMultivectorField 𝒱 J hJsub hJne :=
  le_coarsenByBlocks 𝒱 J hJsub hJne _

end CoarseningByBlocks

end GraphMultivectorFields

/-! ### Inclusion between directed graphs -/

section GraphInclusion

variable {V : Type*}

/-- Subgraph inclusion `D₁ ≤ D₂` means every directed arc of `D₁` is a directed arc of
`D₂`. -/
theorem graphInclusion_iff_adj {D₁ D₂ : Digraph V} :
    D₁ ≤ D₂ ↔ ∀ v w : V, D₁.Adj v w → D₂.Adj v w :=
  ⟨fun h _ _ hadj ↦ h hadj, fun h _ _ hadj ↦ h _ _ hadj⟩

/-- Subgraph inclusion `D₁ ≤ D₂` holds iff `D₁.arcSet ⊆ D₂.arcSet`. -/
theorem graphInclusion_iff_arcSet_subset {D₁ D₂ : Digraph V} :
    D₁ ≤ D₂ ↔ D₁.arcSet ⊆ D₂.arcSet :=
  ⟨fun h _ hadj ↦ h hadj, fun h _ _ hadj ↦ h (show (_, _) ∈ D₁.arcSet from hadj)⟩

/-- A subgraph inclusion `D₁ ≤ D₂` induces an order embedding `GraphPoset D₁ ↪o GraphPoset D₂`. -/
def graphPosetOrderEmbedding {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) :
    GraphPoset D₁ ↪o GraphPoset D₂ where
  toFun
    | .vertex v => .vertex v
    | .edge e => .edge ⟨e.1, h e.2⟩
  inj' x y hxy := by
    rcases x with v₁ | e₁ <;> rcases y with v₂ | e₂ <;> simp only [GraphPoset.vertex.injEq,
      GraphPoset.edge.injEq, Subtype.mk.injEq] at hxy
    · exact congrArg GraphPoset.vertex hxy
    · cases hxy
    · cases hxy
    · exact congrArg GraphPoset.edge (Subtype.ext hxy)
  map_rel_iff' {x y} := by
    rcases x with v₁ | e₁ <;> rcases y with v₂ | e₂
    · change (GraphPoset.vertex v₁ : GraphPoset D₂) ≤ .vertex v₂ ↔ _
      simp
    · change (GraphPoset.vertex v₁ : GraphPoset D₂) ≤ .edge ⟨e₂.1, h e₂.2⟩ ↔ _
      simp
    · change (GraphPoset.edge ⟨e₁.1, h e₁.2⟩ : GraphPoset D₂) ≤ .vertex v₂ ↔ _
      simp
    · change (GraphPoset.edge ⟨e₁.1, h e₁.2⟩ : GraphPoset D₂) ≤ .edge ⟨e₂.1, h e₂.2⟩ ↔ _
      simp [Subtype.ext_iff]

/-- Action of `graphPosetOrderEmbedding h` on a vertex element. -/
@[simp] theorem graphPosetOrderEmbedding_vertex {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) (v : V) :
    graphPosetOrderEmbedding h (.vertex v) = .vertex v := by rfl

/-- Action of `graphPosetOrderEmbedding h` on an edge element. -/
@[simp] theorem graphPosetOrderEmbedding_edge {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂)
    (e : {p : V × V // D₁.Adj p.1 p.2}) :
    graphPosetOrderEmbedding h (.edge e) = .edge ⟨e.1, h e.2⟩ := by rfl

end GraphInclusion

/-! ### Incidence graph, closure/mouth, local closedness, and Conley homology vanishing -/

section IncidenceAndConleyVanishing

variable {V : Type*} (D : Digraph V)

/-- The undirected incidence graph on `GraphPoset D`, joining two elements iff one is a vertex
incident to the other edge. -/
def incidenceGraph : SimpleGraph (GraphPoset D) where
  Adj x y := x < y ∨ y < x
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ h.elim (lt_irrefl x) (lt_irrefl x)⟩

/-- Adjacency characterization in `incidenceGraph D`. -/
@[simp, grind =] theorem incidenceGraph_adj_iff {x y : GraphPoset D} :
    (incidenceGraph D).Adj x y ↔ x < y ∨ y < x := Iff.rfl

variable {D}

/-- The set of vertex elements in `GraphPoset D` incident to at least one edge element in `A`. -/
def incidentVertices (A : Set (GraphPoset D)) : Set (GraphPoset D) :=
  GraphPoset.vertex '' {v : V | ∃ e, GraphPoset.edge e ∈ A ∧ (v = e.1.1 ∨ v = e.1.2)}

/-- Definitional characterization of `incidentVertices`. -/
theorem incidentVertices_def (A : Set (GraphPoset D)) :
    incidentVertices A =
      GraphPoset.vertex '' {v : V | ∃ e, GraphPoset.edge e ∈ A ∧ (v = e.1.1 ∨ v = e.1.2)} := by
  rfl

/-- Membership characterization for `incidentVertices A`. -/
@[simp, grind =] theorem mem_incidentVertices_iff {A : Set (GraphPoset D)} {x : GraphPoset D} :
    x ∈ incidentVertices A ↔
      ∃ v e, x = .vertex v ∧ .edge e ∈ A ∧ (v = e.1.1 ∨ v = e.1.2) := by
  simp only [incidentVertices, Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨v, ⟨e, heA, hve⟩, hxv⟩ ↦ ⟨v, e, hxv.symm, heA, hve⟩,
    fun ⟨v, e, hxv, heA, hve⟩ ↦ ⟨v, ⟨e, heA, hve⟩, hxv.symm⟩⟩

/-- Every element of `incidentVertices A` is a vertex element. -/
theorem incidentVertices_subset_range_vertex (A : Set (GraphPoset D)) :
    incidentVertices A ⊆ Set.range GraphPoset.vertex :=
  Set.image_subset_range _ _

/-- Explicit formula for the downward poset closure in `GraphPoset D`:
$\mathrm{cl}(A) = A \cup V_A$. -/
theorem posetClosure_graphPoset_eq (A : Set (GraphPoset D)) :
    posetClosure A = A ∪ incidentVertices A := by
  ext x
  simp only [mem_posetClosure_iff, Set.mem_union, mem_incidentVertices_iff]
  refine ⟨fun ⟨a, ha, hxa⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases graphPoset_le_iff.mp hxa with rfl | ⟨v, e, rfl, rfl, hve⟩
    · exact Or.inl ha
    · exact Or.inr ⟨v, e, rfl, ha, hve⟩
  · rcases h with hxA | ⟨v, e, rfl, heA, hve⟩
    · exact ⟨x, hxA, le_rfl⟩
    · exact ⟨.edge e, heA, vertex_le_edge_iff.mpr hve⟩

/-- Explicit formula for the poset mouth in `GraphPoset D`:
$\mathrm{mo}(A) = V_A \setminus A$. -/
theorem posetMouth_graphPoset_eq (A : Set (GraphPoset D)) :
    posetMouth A = incidentVertices A \ A := by
  rw [posetMouth_def, posetClosure_graphPoset_eq, Set.union_sdiff_left]

/-- Every element of `posetMouth A` in `GraphPoset D` is a vertex element. -/
theorem posetMouth_graphPoset_subset_range_vertex (A : Set (GraphPoset D)) :
    posetMouth A ⊆ Set.range GraphPoset.vertex := by
  rw [posetMouth_graphPoset_eq]
  exact Set.sdiff_subset.trans (incidentVertices_subset_range_vertex A)

/-- Any set of vertex elements in `GraphPoset D` is closed in `Topology.upperSet (GraphPoset D)`. -/
theorem isClosed_upperSet_of_subset_range_vertex {S : Set (GraphPoset D)}
    (hS : S ⊆ Set.range GraphPoset.vertex) :
    @IsClosed (GraphPoset D) (Topology.upperSet (GraphPoset D)) S := by
  rw [isClosed_upperSet_iff]
  intro y x hxy hxS
  obtain ⟨v, hv⟩ := hS hxS
  rw [← hv] at hxy
  rw [le_vertex_iff.mp hxy, hv]
  exact hxS

/-- Every subset `A : Set (GraphPoset D)` is locally closed in `Topology.upperSet (GraphPoset D)`,
proved via `posetMouth_graphPoset_subset_range_vertex`. -/
theorem isLocallyClosed_upperSet_graphPoset (A : Set (GraphPoset D)) :
    @IsLocallyClosed (GraphPoset D) (Topology.upperSet (GraphPoset D)) A :=
  isLocallyClosed_upperSet_iff_isClosed_posetMouth.mpr
    (isClosed_upperSet_of_subset_range_vertex (posetMouth_graphPoset_subset_range_vertex A))

/-- In particular, every connected subset in the induced incidence graph on `GraphPoset D` is
locally closed in `Topology.upperSet (GraphPoset D)`. -/
theorem isLocallyClosed_of_incidenceConnected (A : Set (GraphPoset D)) :
    ((incidenceGraph D).induce A).Connected →
      @IsLocallyClosed (GraphPoset D) (Topology.upperSet (GraphPoset D)) A :=
  fun _ ↦ isLocallyClosed_upperSet_graphPoset A

/-- For any subset `M` of `GraphPoset D` and any $k$, the homological Conley index
$CH_{k+2}(M; R)$ is trivial. -/
theorem subsingleton_conleyIndex_graphPoset_gt_one (R : Type*) [Ring R] (M : Set (GraphPoset D))
    (k : ℕ) : Subsingleton (conleyIndex R M (k + 2)) :=
  conleyIndex_subsingleton_of_forall_not_strictMono R M (k + 2) fun c _ ↦
    not_strictMono_graphPoset c

/-- Over a field `K`, every Conley Betti number $\beta_{k+2}(M; K)$ in degree $> 1$ vanishes. -/
theorem conleyBetti_graphPoset_gt_one (K : Type*) [Field K] (M : Set (GraphPoset D)) (k : ℕ) :
    conleyBetti K M (k + 2) = 0 :=
  conleyBetti_eq_zero_of_forall_not_strictMono K M (k + 2) fun c _ ↦
    not_strictMono_graphPoset c

end IncidenceAndConleyVanishing

end Papers.arxiv_2603_00677
