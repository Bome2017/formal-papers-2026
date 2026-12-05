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

public import Papers.arxiv_2603_00677.ExampleConstruction

/-!
# Source Discrepancy Witnesses and Sharp Characterizations

This module records compiling counterexamples on genuine graph-poset carriers together with the
corresponding sharp characterizations for the two discrepancies in
`main.tex` (`arXiv:2603.00677v1`), proved using only standard Lean
axioms:

1. **Combinatorial conditions in Definition "Local closedness in graphs" (lines 633--646)**:
   - Formalizes the two itemized conditions `IsEdgeEndpointClosed` (`isEdgeEndpointClosed_iff`,
     lines 640--641) and `IsSharedEdgeClosed` (`isSharedEdgeClosed_iff`, lines 642--644) on
     `Set (GraphPoset D)`.
   - On the three-vertex directed graph `upperTriangularDigraph (Fin 3)` of
     `\label{ex:construction}`:
     * Both multivector blocks `(exampleBlockA₄ : Set _)` ($\{e_{13}\}$) and
       `(exampleBlockA₁ : Set _)` ($\{v_1, e_{12}\}$) are locally closed in `Topology.upperSet`
       and order-convex (`OrdConnected`), yet do not satisfy `IsEdgeEndpointClosed`
       (`exampleBlockA₄_locallyClosed_not_isEdgeEndpointClosed`,
       `exampleBlockA₁_locallyClosed_not_isEdgeEndpointClosed`).
     * The vertex pair `{exV₁, exV₂}` is closed, locally closed, and order-convex in
       `Topology.upperSet` and satisfies `IsEdgeEndpointClosed`, yet does not satisfy
       `IsSharedEdgeClosed` (`vertexPair_closed_not_isSharedEdgeClosed`).
     * Consequently, the stated equivalence between local closedness (or order-convexity) and
       the two combinatorial conditions fails (`not_forall_isLocallyClosed_iff_combinatorial`).
   - **Sharp repair**: `IsEdgeEndpointClosed A` characterizes closedness in `Topology.upperSet`
     (`isClosed_upperSet_graphPoset_iff_isEdgeEndpointClosed`), whereas every subset of the
     height-$\le 1$ poset `GraphPoset D` is order-convex and locally closed
     (`isLocallyClosed_and_ordConnected_graphPoset`).
2. **Conley--Morse digraph arrow from $A_4$ in Figure 1 (`\label{fig:Mgraph-example}`, line 1705
   vs. lines 1640--1646 and 1712)**:
   - On `thresholdMultivectorField exampleW exampleThreshold`, verifies directly that
     $\mathrm{mo}(A_4) \cap A_2 = \emptyset$ (`posetMouth_exampleBlockA₄_inter_exampleBlockA₂`,
     hence $\neg (A_4 \to A_2)$), whereas $\mathrm{mo}(A_4) \cap A_3 = \{v_3\}$
     (`posetMouth_exampleBlockA₄_inter_exampleBlockA₃`, hence $A_4 \to A_3$), and identifies all
     outgoing targets of $A_4$ as $\{A_1, A_3\}$ (`conleyMorseGraph_example_A₄_targets`),
     reconciling the TikZ arrow `(A4) -> (A2)` (line 1705) with the caption rule (line 1712) and
     main-text edge list (lines 1641--1646).
-/

public section

namespace Papers.arxiv_2603_00677

open Set

/-! ### Combinatorial closure conditions versus local closedness on graph posets -/

section LocalClosednessDiscrepancy

/-- First combinatorial condition on `A : Set (GraphPoset D)`: every edge in `A` has both incident
endpoints in `A`. -/
def IsEdgeEndpointClosed {V : Type*} {D : Digraph V} (A : Set (GraphPoset D)) : Prop :=
  ∀ e : {p : V × V // D.Adj p.1 p.2},
    GraphPoset.edge e ∈ A → GraphPoset.vertex e.1.1 ∈ A ∧ GraphPoset.vertex e.1.2 ∈ A

/-- Definitional characterization of `IsEdgeEndpointClosed`. -/
@[simp, grind =] theorem isEdgeEndpointClosed_iff {V : Type*} {D : Digraph V}
    {A : Set (GraphPoset D)} :
    IsEdgeEndpointClosed A ↔
      ∀ e : {p : V × V // D.Adj p.1 p.2},
        GraphPoset.edge e ∈ A → GraphPoset.vertex e.1.1 ∈ A ∧ GraphPoset.vertex e.1.2 ∈ A := .rfl

/-- Second combinatorial condition on `A : Set (GraphPoset D)`: whenever both endpoints of an edge
belong to `A`, that edge also belongs to `A`. -/
def IsSharedEdgeClosed {V : Type*} {D : Digraph V} (A : Set (GraphPoset D)) : Prop :=
  ∀ e : {p : V × V // D.Adj p.1 p.2},
    GraphPoset.vertex e.1.1 ∈ A → GraphPoset.vertex e.1.2 ∈ A → GraphPoset.edge e ∈ A

/-- Definitional characterization of `IsSharedEdgeClosed`. -/
@[simp, grind =] theorem isSharedEdgeClosed_iff {V : Type*} {D : Digraph V}
    {A : Set (GraphPoset D)} :
    IsSharedEdgeClosed A ↔
      ∀ e : {p : V × V // D.Adj p.1 p.2},
        GraphPoset.vertex e.1.1 ∈ A → GraphPoset.vertex e.1.2 ∈ A → GraphPoset.edge e ∈ A := .rfl

/-- The singleton-edge block $A_4 = \{e_{13}\}$ is locally closed in `Topology.upperSet` and
order-convex, yet does not satisfy `IsEdgeEndpointClosed`. -/
theorem exampleBlockA₄_locallyClosed_not_isEdgeEndpointClosed :
    @IsLocallyClosed _ (Topology.upperSet _)
        (exampleBlockA₄ : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) ∧
      OrdConnected (exampleBlockA₄ : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) ∧
      ¬ IsEdgeEndpointClosed
        (exampleBlockA₄ : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) := by
  refine ⟨isLocallyClosed_upperSet_graphPoset _, ordConnected_graphPoset _, fun h ↦ ?_⟩
  have he : GraphPoset.edge exArc₁₃ ∈
      (exampleBlockA₄ : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) := by
    rw [coe_exampleBlockA₄, ← exE₁₃_def]; exact Set.mem_singleton _
  have hv₁ : exV₁ ∈ (exampleBlockA₄ : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) := by
    have h₁ := (h exArc₁₃ he).1
    rwa [exArc₁₃_val, ← exV₁_def] at h₁
  rw [coe_exampleBlockA₄, Set.mem_singleton_iff, exElem_eq_iff_tag] at hv₁
  simp at hv₁

/-- The vertex-edge block $A_1 = \{v_1, e_{12}\}$ is locally closed in `Topology.upperSet` and
order-convex, yet does not satisfy `IsEdgeEndpointClosed`. -/
theorem exampleBlockA₁_locallyClosed_not_isEdgeEndpointClosed :
    @IsLocallyClosed _ (Topology.upperSet _)
        (exampleBlockA₁ : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) ∧
      OrdConnected (exampleBlockA₁ : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) ∧
      ¬ IsEdgeEndpointClosed
        (exampleBlockA₁ : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) := by
  refine ⟨isLocallyClosed_upperSet_graphPoset _, ordConnected_graphPoset _, fun h ↦ ?_⟩
  have he : GraphPoset.edge exArc₁₂ ∈
      (exampleBlockA₁ : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) := by
    rw [coe_exampleBlockA₁, ← exE₁₂_def]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hv₂ : exV₂ ∈ (exampleBlockA₁ : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) := by
    have h₂ := (h exArc₁₂ he).2
    rwa [exArc₁₂_val, ← exV₂_def] at h₂
  rw [coe_exampleBlockA₁] at hv₂
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exElem_eq_iff_tag] at hv₂
  simp at hv₂

/-- The two-vertex subset $\{v_1, v_2\}$ is closed, locally closed, and order-convex in
`Topology.upperSet` and satisfies `IsEdgeEndpointClosed`, yet does not satisfy
`IsSharedEdgeClosed`. -/
theorem vertexPair_closed_not_isSharedEdgeClosed :
    @IsClosed _ (Topology.upperSet _)
        ({exV₁, exV₂} : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) ∧
      @IsLocallyClosed _ (Topology.upperSet _)
        ({exV₁, exV₂} : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) ∧
      OrdConnected ({exV₁, exV₂} : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) ∧
      IsEdgeEndpointClosed
        ({exV₁, exV₂} : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) ∧
      ¬ IsSharedEdgeClosed
        ({exV₁, exV₂} : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) := by
  have hcl : @IsClosed _ (Topology.upperSet _)
      ({exV₁, exV₂} : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) := by
    refine isClosed_upperSet_of_subset_range_vertex fun x hx ↦ ?_
    rcases hx with rfl | hx
    · exact ⟨0, exV₁_def.symm⟩
    · rw [Set.mem_singleton_iff.mp hx]; exact ⟨1, exV₂_def.symm⟩
  refine ⟨hcl, isLocallyClosed_upperSet_graphPoset _, ordConnected_graphPoset _,
    isClosed_upperSet_graphPoset_iff.mp hcl, fun hsh ↦ ?_⟩
  have he : exE₁₂ ∈ ({exV₁, exV₂} : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) := by
    rw [exE₁₂_def]
    exact hsh exArc₁₂
      (by rw [exArc₁₂_val, ← exV₁_def]; exact Set.mem_insert _ _)
      (by rw [exArc₁₂_val, ← exV₂_def]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exElem_eq_iff_tag] at he
  simp at he

/-- On `upperTriangularDigraph (Fin 3)`, neither local closedness nor order-convexity is
equivalent to the conjunction `IsEdgeEndpointClosed A ∧ IsSharedEdgeClosed A`. -/
theorem not_forall_isLocallyClosed_iff_combinatorial :
    (¬ ∀ A : Set (GraphPoset (upperTriangularDigraph (Fin 3))),
        @IsLocallyClosed _ (Topology.upperSet _) A ↔
          IsEdgeEndpointClosed A ∧ IsSharedEdgeClosed A) ∧
      (¬ ∀ A : Set (GraphPoset (upperTriangularDigraph (Fin 3))),
        OrdConnected A ↔ IsEdgeEndpointClosed A ∧ IsSharedEdgeClosed A) := by
  obtain ⟨hlc, hord, hn⟩ := exampleBlockA₄_locallyClosed_not_isEdgeEndpointClosed
  exact ⟨fun h ↦ hn ((h _).mp hlc).1, fun h ↦ hn ((h _).mp hord).1⟩

/-- **Sharp characterization of `IsEdgeEndpointClosed`**: on any directed graph `D`,
`IsEdgeEndpointClosed A` holds iff `A` is closed in `Topology.upperSet (GraphPoset D)`. -/
theorem isClosed_upperSet_graphPoset_iff_isEdgeEndpointClosed {V : Type*} {D : Digraph V}
    {A : Set (GraphPoset D)} :
    @IsClosed (GraphPoset D) (Topology.upperSet (GraphPoset D)) A ↔ IsEdgeEndpointClosed A :=
  isClosed_upperSet_graphPoset_iff

/-- **Sharp characterization of local closedness and convexity on graph posets**: because
`GraphPoset D` has height at most $1$, every subset `A` is both locally closed in
`Topology.upperSet (GraphPoset D)` and order-convex (`OrdConnected`). -/
theorem isLocallyClosed_and_ordConnected_graphPoset {V : Type*} {D : Digraph V}
    (A : Set (GraphPoset D)) :
    @IsLocallyClosed (GraphPoset D) (Topology.upperSet (GraphPoset D)) A ∧ OrdConnected A :=
  ⟨isLocallyClosed_upperSet_graphPoset A, ordConnected_graphPoset A⟩

end LocalClosednessDiscrepancy

/-! ### Conley--Morse digraph outgoing edges from $A_4$ at threshold $\lambda = 3 / 5$ -/

section ConleyMorseGraphArrowReconciliation

/-- The mouth of $A_4 = \{e_{13}\}$ is disjoint from $A_2 = \{v_2, e_{23}\}$:
$\mathrm{mo}(A_4) \cap A_2 = \emptyset$. -/
theorem posetMouth_exampleBlockA₄_inter_exampleBlockA₂ :
    posetMouth (exampleBlockA₄ : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) ∩
      (exampleBlockA₂ : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) = ∅ := by
  rw [posetMouth_exampleBlockA₄, coe_exampleBlockA₂]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_empty_iff_false, iff_false, exElem_eq_iff_tag, exElemTag_exV₁, exElemTag_exV₂,
    exElemTag_exV₃, exElemTag_exE₂₃]
  omega

/-- The mouth of $A_4 = \{e_{13}\}$ meets $A_3 = \{v_3\}$ in $\{v_3\}$:
$\mathrm{mo}(A_4) \cap A_3 = \{v_3\}$. -/
theorem posetMouth_exampleBlockA₄_inter_exampleBlockA₃ :
    posetMouth (exampleBlockA₄ : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) ∩
      (exampleBlockA₃ : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) = {exV₃} := by
  rw [posetMouth_exampleBlockA₄, coe_exampleBlockA₃]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    exElem_eq_iff_tag, exElemTag_exV₁, exElemTag_exV₃]
  omega

/-- Complete reconciliation of outgoing edges from $A_4$ in
`conleyMorseGraph (thresholdMultivectorField exampleW exampleThreshold)`: $A_4 \not\to A_2$,
$A_4 \to A_3$, and the outgoing targets of $A_4$ are precisely $A_1$ and $A_3$. -/
theorem conleyMorseGraph_example_A₄_targets :
    ¬ (conleyMorseGraph (thresholdMultivectorField exampleW exampleThreshold)).Adj
        exNodeA₄ exNodeA₂ ∧
      (conleyMorseGraph (thresholdMultivectorField exampleW exampleThreshold)).Adj
        exNodeA₄ exNodeA₃ ∧
      ∀ B : {B // B ∈ (thresholdMultivectorField exampleW exampleThreshold).parts},
        (conleyMorseGraph (thresholdMultivectorField exampleW exampleThreshold)).Adj
            exNodeA₄ B ↔
          B = exNodeA₁ ∨ B = exNodeA₃ := by
  have hn42 : ¬ (conleyMorseGraph (thresholdMultivectorField exampleW exampleThreshold)).Adj
      exNodeA₄ exNodeA₂ := by
    rw [conleyMorseGraph_adj_iff, coe_exNodeA₄, coe_exNodeA₂,
      posetMouth_exampleBlockA₄_inter_exampleBlockA₂]
    exact Set.not_nonempty_empty
  refine ⟨hn42, conleyMorseGraph_example_adj_A₄_A₃, fun B ↦ ?_⟩
  have hne : ∀ {N : {B // B ∈ (thresholdMultivectorField exampleW exampleThreshold).parts}}
      {x : GraphPoset (upperTriangularDigraph (Fin 3))},
      x ∈ (N.1 : Set _) → x ∉ (exampleBlockA₄ : Set _) → exNodeA₄ ≠ N :=
    fun hx hn h ↦ hn (by rw [← coe_exNodeA₄, h]; exact hx)
  have h41 : exNodeA₄ ≠ exNodeA₁ := hne (x := exV₁)
    (by rw [coe_exNodeA₁, coe_exampleBlockA₁]; exact Set.mem_insert _ _)
    (by rw [coe_exampleBlockA₄, Set.mem_singleton_iff, exElem_eq_iff_tag]; simp)
  have h42 : exNodeA₄ ≠ exNodeA₂ := hne (x := exV₂)
    (by rw [coe_exNodeA₂, coe_exampleBlockA₂]; exact Set.mem_insert _ _)
    (by rw [coe_exampleBlockA₄, Set.mem_singleton_iff, exElem_eq_iff_tag]; simp)
  rw [conleyMorseGraph_example_adj_iff]
  simp [h41, h42]

end ConleyMorseGraphArrowReconciliation

end Papers.arxiv_2603_00677
