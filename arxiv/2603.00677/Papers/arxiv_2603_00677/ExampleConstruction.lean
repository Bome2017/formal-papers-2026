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

public import Papers.arxiv_2603_00677.PosetDynamics
public import Papers.arxiv_2603_00677.ThresholdMultivector

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Three-Vertex Thresholded Graph Multivector Field Construction

Formalizes the worked three-vertex construction at fixed threshold $\lambda = 3 / 5$
(`main.tex`, `arXiv:2603.00677v1`, lines 1534--1718,
`\label{ex:construction}` and `\label{fig:Mgraph-example}`) using only standard Lean axioms:

1. **Relation matrix and thresholding** (lines 1536--1569): `exampleW`, `exampleThreshold`,
   `thresholdMatrix_exampleW_01`, `thresholdMatrix_exampleW_12`,
   `thresholdMatrix_exampleW_eq_one_iff`, `thresholdMatrix_exampleW_eq_zero_iff`,
   `thresholdMatrix_exampleW_apply`.
2. **Graph poset elements and multivector partition** (lines 1547--1612): `exV₁` (`exV₁_def`),
   `exV₂` (`exV₂_def`), `exV₃` (`exV₃_def`), `exE₁₂` (`exE₁₂_def`), `exE₁₃` (`exE₁₃_def`),
   `exE₂₃` (`exE₂₃_def`), `exampleBlockA₁` (`exampleBlockA₁_def`), `exampleBlockA₂`
   (`exampleBlockA₂_def`), `exampleBlockA₃` (`exampleBlockA₃_def`), `exampleBlockA₄`
   (`exampleBlockA₄_def`), `algInitFamily_fin_three`, `not_hasOverlappingPair_example`,
   `parts_thresholdMultivectorField_example`, `algStep4Run_algStep3Run_example`.
3. **Mouths, Conley--Morse digraph, and singleton SCCs** (lines 1615--1664, 1691--1716):
   `posetMouth_exampleBlockA₁`, `posetMouth_exampleBlockA₂`, `posetMouth_exampleBlockA₃`,
   `posetMouth_exampleBlockA₄`, `conleyMorseGraph_example_adj_iff`,
   `not_conleyMorseGraph_example_adj_A₄_A₂`, `parts_morsePartition_example`.
4. **Conley Betti numbers and criticality** (lines 1666--1688): all eight Betti numbers
   $\beta_0, \beta_1$ over an arbitrary field $K$ across $A_1, A_2, A_3, A_4$, plus
   `isRegularMultivector_exampleBlockA₁`, `isRegularMultivector_exampleBlockA₂`,
   `isCriticalMultivector_exampleBlockA₃`, `isCriticalMultivector_exampleBlockA₄`.
-/

public section

namespace Papers.arxiv_2603_00677

open Relation Set
open scoped Finset

/-! ### Relation matrix and binary thresholding -/

section RelationMatrixAndThresholding

/-- Three-vertex relation matrix $W \in \mathbb{R}^{3 \times 3}$ with entries
$W = \begin{pmatrix} 0 & 4/5 & 3/10 \\ 1/2 & 0 & 7/10 \\ 1/5 & 3/5 & 0 \end{pmatrix}$. -/
noncomputable def exampleW : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨1, _⟩ => 4 / 5 | ⟨0, _⟩, ⟨2, _⟩ => 3 / 10
    | ⟨1, _⟩, ⟨0, _⟩ => 1 / 2 | ⟨1, _⟩, ⟨1, _⟩ => 0 | ⟨1, _⟩, ⟨2, _⟩ => 7 / 10
    | ⟨2, _⟩, ⟨0, _⟩ => 1 / 5 | ⟨2, _⟩, ⟨1, _⟩ => 3 / 5 | ⟨2, _⟩, ⟨2, _⟩ => 0

/-- Definitional unfolding of `exampleW`. -/
theorem exampleW_def : exampleW = Matrix.of fun (i j : Fin 3) ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨1, _⟩ => 4 / 5 | ⟨0, _⟩, ⟨2, _⟩ => 3 / 10
    | ⟨1, _⟩, ⟨0, _⟩ => 1 / 2 | ⟨1, _⟩, ⟨1, _⟩ => 0 | ⟨1, _⟩, ⟨2, _⟩ => 7 / 10
    | ⟨2, _⟩, ⟨0, _⟩ => 1 / 5 | ⟨2, _⟩, ⟨1, _⟩ => 3 / 5 | ⟨2, _⟩, ⟨2, _⟩ => 0 := by rfl

/-- Fixed threshold $\lambda = 3 / 5 = 0.6$. -/
noncomputable def exampleThreshold : ℝ := 3 / 5

/-- Definitional equation for `exampleThreshold`. -/
theorem exampleThreshold_def : exampleThreshold = 3 / 5 := by rfl

private theorem exampleThreshold_lt_exampleW_iff {i j : Fin 3} :
    exampleThreshold < exampleW i j ↔ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) := by
  fin_cases i <;> fin_cases j <;> simp [exampleW, exampleThreshold] <;> norm_num

/-- Active entry $(0, 1)$ of `thresholdMatrix exampleW exampleThreshold`. -/
@[simp] theorem thresholdMatrix_exampleW_01 :
    thresholdMatrix exampleW exampleThreshold 0 1 = 1 :=
  thresholdMatrix_eq_one_iff.mpr (exampleThreshold_lt_exampleW_iff.mpr (Or.inl ⟨rfl, rfl⟩))

/-- Active entry $(1, 2)$ of `thresholdMatrix exampleW exampleThreshold`. -/
@[simp] theorem thresholdMatrix_exampleW_12 :
    thresholdMatrix exampleW exampleThreshold 1 2 = 1 :=
  thresholdMatrix_eq_one_iff.mpr (exampleThreshold_lt_exampleW_iff.mpr (Or.inr ⟨rfl, rfl⟩))

/-- Unit entries in `thresholdMatrix exampleW exampleThreshold` occur iff $(i, j)$ is $(0, 1)$
or $(1, 2)$. -/
theorem thresholdMatrix_exampleW_eq_one_iff {i j : Fin 3} :
    thresholdMatrix exampleW exampleThreshold i j = 1 ↔ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) := by
  rw [thresholdMatrix_eq_one_iff, exampleThreshold_lt_exampleW_iff]

/-- Zero entries in `thresholdMatrix exampleW exampleThreshold` occur on all pairs other than
$(0, 1)$ and $(1, 2)$. -/
theorem thresholdMatrix_exampleW_eq_zero_iff {i j : Fin 3} :
    thresholdMatrix exampleW exampleThreshold i j = 0 ↔
      ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)) := by
  rw [thresholdMatrix_eq_zero_iff, ← not_lt, exampleThreshold_lt_exampleW_iff]

/-- Complete entrywise formula for `thresholdMatrix exampleW exampleThreshold`. -/
theorem thresholdMatrix_exampleW_apply (i j : Fin 3) :
    thresholdMatrix exampleW exampleThreshold i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 1 else 0 := by
  split_ifs with h
  · exact thresholdMatrix_exampleW_eq_one_iff.mpr h
  · exact thresholdMatrix_exampleW_eq_zero_iff.mpr h

end RelationMatrixAndThresholding

/-! ### Graph poset vertices, directed edges, and multivector blocks -/

section GraphPosetElementsAndBlocks

/-- Upper-triangular directed arc $(0, 1)$ on `Fin 3`. -/
def exArc₁₂ : UpperArc (Fin 3) := ⟨(0, 1), upperTriangularDigraph_adj_iff.mpr (by decide)⟩
/-- Upper-triangular directed arc $(0, 2)$ on `Fin 3`. -/
def exArc₁₃ : UpperArc (Fin 3) := ⟨(0, 2), upperTriangularDigraph_adj_iff.mpr (by decide)⟩
/-- Upper-triangular directed arc $(1, 2)$ on `Fin 3`. -/
def exArc₂₃ : UpperArc (Fin 3) := ⟨(1, 2), upperTriangularDigraph_adj_iff.mpr (by decide)⟩

/-- Underlying vertex pair of `exArc₁₂`. -/
@[simp] theorem exArc₁₂_val : exArc₁₂.1 = (0, 1) := by rfl
/-- Underlying vertex pair of `exArc₁₃`. -/
@[simp] theorem exArc₁₃_val : exArc₁₃.1 = (0, 2) := by rfl
/-- Underlying vertex pair of `exArc₂₃`. -/
@[simp] theorem exArc₂₃_val : exArc₂₃.1 = (1, 2) := by rfl

/-- Exhaustive enumeration of the three directed arcs of `upperTriangularDigraph (Fin 3)`. -/
theorem upperArc_fin_three_cases (e : UpperArc (Fin 3)) :
    e = exArc₁₂ ∨ e = exArc₁₃ ∨ e = exArc₂₃ := by
  rcases e with ⟨⟨i, j⟩, hij⟩
  fin_cases i <;> fin_cases j <;> simp only [upperTriangularDigraph_adj_iff] at hij
  exacts [absurd hij (by decide), Or.inl rfl, Or.inr (Or.inl rfl), absurd hij (by decide),
    absurd hij (by decide), Or.inr (Or.inr rfl), absurd hij (by decide), absurd hij (by decide),
    absurd hij (by decide)]

/-- First vertex $v_1$ (`0 : Fin 3`) in `GraphPoset (upperTriangularDigraph (Fin 3))`. -/
def exV₁ : GraphPoset (upperTriangularDigraph (Fin 3)) := .vertex 0
/-- Second vertex $v_2$ (`1 : Fin 3`) in `GraphPoset (upperTriangularDigraph (Fin 3))`. -/
def exV₂ : GraphPoset (upperTriangularDigraph (Fin 3)) := .vertex 1
/-- Third vertex $v_3$ (`2 : Fin 3`) in `GraphPoset (upperTriangularDigraph (Fin 3))`. -/
def exV₃ : GraphPoset (upperTriangularDigraph (Fin 3)) := .vertex 2
/-- Directed edge $e_{12} = (v_1, v_2)$ in `GraphPoset (upperTriangularDigraph (Fin 3))`. -/
def exE₁₂ : GraphPoset (upperTriangularDigraph (Fin 3)) := .edge exArc₁₂
/-- Directed edge $e_{13} = (v_1, v_3)$ in `GraphPoset (upperTriangularDigraph (Fin 3))`. -/
def exE₁₃ : GraphPoset (upperTriangularDigraph (Fin 3)) := .edge exArc₁₃
/-- Directed edge $e_{23} = (v_2, v_3)$ in `GraphPoset (upperTriangularDigraph (Fin 3))`. -/
def exE₂₃ : GraphPoset (upperTriangularDigraph (Fin 3)) := .edge exArc₂₃

/-- Definitional equation for `exV₁`. -/
theorem exV₁_def : exV₁ = .vertex 0 := by rfl
/-- Definitional equation for `exV₂`. -/
theorem exV₂_def : exV₂ = .vertex 1 := by rfl
/-- Definitional equation for `exV₃`. -/
theorem exV₃_def : exV₃ = .vertex 2 := by rfl
/-- Definitional equation for `exE₁₂`. -/
theorem exE₁₂_def : exE₁₂ = .edge exArc₁₂ := by rfl
/-- Definitional equation for `exE₁₃`. -/
theorem exE₁₃_def : exE₁₃ = .edge exArc₁₃ := by rfl
/-- Definitional equation for `exE₂₃`. -/
theorem exE₂₃_def : exE₂₃ = .edge exArc₂₃ := by rfl

/-- Enumeration of the six elements of `GraphPoset (upperTriangularDigraph (Fin 3))`. -/
theorem graphPoset_example_cases (x : GraphPoset (upperTriangularDigraph (Fin 3))) :
    x = exV₁ ∨ x = exV₂ ∨ x = exV₃ ∨ x = exE₁₂ ∨ x = exE₁₃ ∨ x = exE₂₃ := by
  rcases x with v | e
  · fin_cases v
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))]
  · rcases upperArc_fin_three_cases e with rfl | rfl | rfl
    exacts [Or.inr (Or.inr (Or.inr (Or.inl rfl))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]

/-- Injectively tags elements of `GraphPoset (upperTriangularDigraph (Fin 3))` in `ℕ`. -/
def exElemTag : GraphPoset (upperTriangularDigraph (Fin 3)) → ℕ
  | .vertex v => v.1
  | .edge e => 3 + 2 * e.1.1.1 + e.1.2.1

/-- Tag of `exV₁`. -/
@[simp] theorem exElemTag_exV₁ : exElemTag exV₁ = 0 := by rfl
/-- Tag of `exV₂`. -/
@[simp] theorem exElemTag_exV₂ : exElemTag exV₂ = 1 := by rfl
/-- Tag of `exV₃`. -/
@[simp] theorem exElemTag_exV₃ : exElemTag exV₃ = 2 := by rfl
/-- Tag of `exE₁₂`. -/
@[simp] theorem exElemTag_exE₁₂ : exElemTag exE₁₂ = 4 := by rfl
/-- Tag of `exE₁₃`. -/
@[simp] theorem exElemTag_exE₁₃ : exElemTag exE₁₃ = 5 := by rfl
/-- Tag of `exE₂₃`. -/
@[simp] theorem exElemTag_exE₂₃ : exElemTag exE₂₃ = 7 := by rfl

/-- Equality in `GraphPoset (upperTriangularDigraph (Fin 3))` is characterized by `exElemTag`. -/
theorem exElem_eq_iff_tag {x y : GraphPoset (upperTriangularDigraph (Fin 3))} :
    x = y ↔ exElemTag x = exElemTag y := by
  refine ⟨congrArg exElemTag, fun hxy ↦ ?_⟩
  rcases graphPoset_example_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases graphPoset_example_cases y with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | nomatch hxy

/-- Explicit six-element enumeration of `GraphPoset (upperTriangularDigraph (Fin 3))`. -/
theorem univ_graphPoset_example :
    (Finset.univ : Finset (GraphPoset (upperTriangularDigraph (Fin 3)))) =
      {exV₁, exV₂, exV₃, exE₁₂, exE₁₃, exE₂₃} := by
  ext x; simp [graphPoset_example_cases x]

/-- First multivector block $A_1 = \{v_1, e_{12}\}$. -/
def exampleBlockA₁ : Finset (GraphPoset (upperTriangularDigraph (Fin 3))) := {exV₁, exE₁₂}
/-- Second multivector block $A_2 = \{v_2, e_{23}\}$. -/
def exampleBlockA₂ : Finset (GraphPoset (upperTriangularDigraph (Fin 3))) := {exV₂, exE₂₃}
/-- Third multivector block $A_3 = \{v_3\}$. -/
def exampleBlockA₃ : Finset (GraphPoset (upperTriangularDigraph (Fin 3))) := {exV₃}
/-- Fourth multivector block $A_4 = \{e_{13}\}$. -/
def exampleBlockA₄ : Finset (GraphPoset (upperTriangularDigraph (Fin 3))) := {exE₁₃}

/-- Definitional equation for `exampleBlockA₁`. -/
theorem exampleBlockA₁_def : exampleBlockA₁ = {exV₁, exE₁₂} := by rfl
/-- Definitional equation for `exampleBlockA₂`. -/
theorem exampleBlockA₂_def : exampleBlockA₂ = {exV₂, exE₂₃} := by rfl
/-- Definitional equation for `exampleBlockA₃`. -/
theorem exampleBlockA₃_def : exampleBlockA₃ = {exV₃} := by rfl
/-- Definitional equation for `exampleBlockA₄`. -/
theorem exampleBlockA₄_def : exampleBlockA₄ = {exE₁₃} := by rfl

/-- Coercion of `exampleBlockA₁` to `Set`. -/
theorem coe_exampleBlockA₁ :
    (exampleBlockA₁ : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) = {exV₁, exE₁₂} := by
  simp [exampleBlockA₁_def]
/-- Coercion of `exampleBlockA₂` to `Set`. -/
theorem coe_exampleBlockA₂ :
    (exampleBlockA₂ : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) = {exV₂, exE₂₃} := by
  simp [exampleBlockA₂_def]
/-- Coercion of `exampleBlockA₃` to `Set`. -/
theorem coe_exampleBlockA₃ :
    (exampleBlockA₃ : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) = {exV₃} := by
  simp [exampleBlockA₃_def]
/-- Coercion of `exampleBlockA₄` to `Set`. -/
theorem coe_exampleBlockA₄ :
    (exampleBlockA₄ : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) = {exE₁₃} := by
  simp [exampleBlockA₄_def]

end GraphPosetElementsAndBlocks

/-! ### Algorithmic trace and multivector partition -/

section AlgorithmicTraceAndPartition

/-- Singleton initialization family on `Fin 3` consisting of the six singleton blocks. -/
theorem algInitFamily_fin_three :
    algInitFamily (Fin 3) = {{exV₁}, {exV₂}, {exV₃}, {exE₁₂}, {exE₁₃}, {exE₂₃}} := by
  rw [algInitFamily_def, parts_singletonGraphMultivectorField, univ_graphPoset_example]; simp

/-- Active merge triggers at threshold $\lambda = 3 / 5$: only $(v_1, e_{12})$ and
$(v_2, e_{23})$ are adjacent in `activeMergeGraph`. -/
theorem activeMergeGraph_example_adj_iff
    {x y : GraphPoset (upperTriangularDigraph (Fin 3))} :
    (activeMergeGraph exampleW exampleThreshold).Adj x y ↔
      (x = exV₁ ∧ y = exE₁₂) ∨ (x = exE₁₂ ∧ y = exV₁) ∨
        (x = exV₂ ∧ y = exE₂₃) ∨ (x = exE₂₃ ∧ y = exV₂) := by
  rcases graphPoset_example_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases graphPoset_example_cases y with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [exElem_eq_iff_tag, exElemTag_exV₁, exElemTag_exV₂, exElemTag_exV₃,
      exElemTag_exE₁₂, exElemTag_exE₁₃, exElemTag_exE₂₃] <;>
    simp only [exV₁_def, exV₂_def, exV₃_def, exE₁₂_def, exE₁₃_def, exE₂₃_def,
      not_activeMergeGraph_adj_vertex_vertex, not_activeMergeGraph_adj_edge_edge,
      activeMergeGraph_adj_vertex_edge_iff, activeMergeGraph_adj_edge_vertex_iff,
      exArc₁₂_val, exArc₁₃_val, exArc₂₃_val, exampleThreshold_lt_exampleW_iff] <;>
    decide

private theorem multivectorOf_example_eq {x : GraphPoset (upperTriangularDigraph (Fin 3))}
    {S : Finset (GraphPoset (upperTriangularDigraph (Fin 3)))} (hx : x ∈ S)
    (hreach : ∀ y ∈ S, (activeMergeGraph exampleW exampleThreshold).Reachable x y)
    (hclosed : ∀ u ∈ S, ∀ v,
      (activeMergeGraph exampleW exampleThreshold).Adj u v → v ∈ S) :
    multivectorOf (thresholdMultivectorField exampleW exampleThreshold) x = S := by
  have hwalk : ∀ {a b}, (activeMergeGraph exampleW exampleThreshold).Walk a b →
      a ∈ S → b ∈ S := by
    intro a b p ha; induction p with
    | nil => exact ha
    | @cons u w _ hadj _ ih => exact ih (hclosed u ha w hadj)
  ext y; rw [mem_multivectorOf_thresholdMultivectorField_iff]
  exact ⟨fun ⟨p⟩ ↦ hwalk p hx, hreach y⟩

private theorem multivectorOf_example_blocks :
    multivectorOf (thresholdMultivectorField exampleW exampleThreshold) exV₁ = exampleBlockA₁ ∧
    multivectorOf (thresholdMultivectorField exampleW exampleThreshold) exV₂ = exampleBlockA₂ ∧
    multivectorOf (thresholdMultivectorField exampleW exampleThreshold) exV₃ = exampleBlockA₃ ∧
    multivectorOf (thresholdMultivectorField exampleW exampleThreshold) exE₁₃ =
      exampleBlockA₄ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine multivectorOf_example_eq (by simp [exampleBlockA₁_def])
      (fun y hy ↦ ?_) (fun u hu v h ↦ ?_)
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact .rfl
      · rw [Finset.mem_singleton.mp hy]
        exact (activeMergeGraph_example_adj_iff.mpr (Or.inl ⟨rfl, rfl⟩)).reachable
    · simp only [exampleBlockA₁_def, Finset.mem_insert, Finset.mem_singleton,
        activeMergeGraph_example_adj_iff, exElem_eq_iff_tag] at hu h ⊢; simp at hu h ⊢; omega
  · refine multivectorOf_example_eq (by simp [exampleBlockA₂_def])
      (fun y hy ↦ ?_) (fun u hu v h ↦ ?_)
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact .rfl
      · rw [Finset.mem_singleton.mp hy]
        exact (activeMergeGraph_example_adj_iff.mpr
          (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))).reachable
    · simp only [exampleBlockA₂_def, Finset.mem_insert, Finset.mem_singleton,
        activeMergeGraph_example_adj_iff, exElem_eq_iff_tag] at hu h ⊢; simp at hu h ⊢; omega
  · refine multivectorOf_example_eq (by simp [exampleBlockA₃_def])
      (fun y hy ↦ ?_) (fun u hu v h ↦ ?_)
    · rw [Finset.mem_singleton.mp hy]
    · simp only [exampleBlockA₃_def, Finset.mem_singleton, activeMergeGraph_example_adj_iff,
        exElem_eq_iff_tag] at hu h ⊢; simp at hu h ⊢; omega
  · refine multivectorOf_example_eq (by simp [exampleBlockA₄_def])
      (fun y hy ↦ ?_) (fun u hu v h ↦ ?_)
    · rw [Finset.mem_singleton.mp hy]
    · simp only [exampleBlockA₄_def, Finset.mem_singleton, activeMergeGraph_example_adj_iff,
        exElem_eq_iff_tag] at hu h ⊢; simp at hu h ⊢; omega

/-- Exact block set of `thresholdMultivectorField exampleW exampleThreshold` at
$\lambda = 3 / 5$. -/
theorem parts_thresholdMultivectorField_example :
    (thresholdMultivectorField exampleW exampleThreshold).parts =
      {exampleBlockA₁, exampleBlockA₂, exampleBlockA₃, exampleBlockA₄} := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := multivectorOf_example_blocks
  have he₁₂ : multivectorOf (thresholdMultivectorField exampleW exampleThreshold) exE₁₂ =
      exampleBlockA₁ :=
    ((multivectorOf_eq_iff _).mpr (by rw [h₁, exampleBlockA₁_def]; simp)).symm.trans h₁
  have he₂₃ : multivectorOf (thresholdMultivectorField exampleW exampleThreshold) exE₂₃ =
      exampleBlockA₂ :=
    ((multivectorOf_eq_iff _).mpr (by rw [h₂, exampleBlockA₂_def]; simp)).symm.trans h₂
  ext B; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hB ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ :=
      (thresholdMultivectorField exampleW exampleThreshold).nonempty_of_mem_parts hB
    rw [← multivectorOf_eq_of_mem _ hB hx]
    rcases graphPoset_example_cases x with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Or.inl h₁, Or.inr (Or.inl h₂), Or.inr (Or.inr (Or.inl h₃)), Or.inl he₁₂,
      Or.inr (Or.inr (Or.inr h₄)), Or.inr (Or.inl he₂₃)]
  · rintro (rfl | rfl | rfl | rfl)
    exacts [h₁ ▸ multivectorOf_mem_parts _ exV₁, h₂ ▸ multivectorOf_mem_parts _ exV₂,
      h₃ ▸ multivectorOf_mem_parts _ exV₃, h₄ ▸ multivectorOf_mem_parts _ exE₁₃]

/-- No distinct pair among $A_1, A_2, A_3, A_4$ overlaps. -/
theorem not_hasOverlappingPair_example :
    ¬ HasOverlappingPair {exampleBlockA₁, exampleBlockA₂, exampleBlockA₃, exampleBlockA₄} := by
  rw [hasOverlappingPair_iff]
  rintro ⟨A, hA, B, hB, hne, x, hx⟩
  obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
  rcases hA with rfl | rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl | rfl <;>
    try exact hne rfl
  all_goals
    simp only [exampleBlockA₁_def, exampleBlockA₂_def, exampleBlockA₃_def, exampleBlockA₄_def,
      Finset.mem_insert, Finset.mem_singleton, exElem_eq_iff_tag] at hxA hxB
    simp at hxA hxB; omega

/-- Algorithmic active-merge and transitive-overlap passes yield `{A₁, A₂, A₃, A₄}`. -/
theorem algStep4Run_algStep3Run_example :
    algStep4Run (algStep3Run exampleW exampleThreshold [exArc₁₂, exArc₁₃, exArc₂₃]) =
      {exampleBlockA₁, exampleBlockA₂, exampleBlockA₃, exampleBlockA₄} := by
  rw [algStep4Run_algStep3Run_eq_parts exampleW exampleThreshold [exArc₁₂, exArc₁₃, exArc₂₃]
      (fun e ↦ by rcases upperArc_fin_three_cases e with rfl | rfl | rfl <;> simp),
    parts_thresholdMultivectorField_example]

/-- Membership of `exampleBlockA₁` in
`(thresholdMultivectorField exampleW exampleThreshold).parts`. -/
theorem exampleBlockA₁_mem_parts :
    exampleBlockA₁ ∈ (thresholdMultivectorField exampleW exampleThreshold).parts := by
  rw [parts_thresholdMultivectorField_example]; simp
/-- Membership of `exampleBlockA₂` in
`(thresholdMultivectorField exampleW exampleThreshold).parts`. -/
theorem exampleBlockA₂_mem_parts :
    exampleBlockA₂ ∈ (thresholdMultivectorField exampleW exampleThreshold).parts := by
  rw [parts_thresholdMultivectorField_example]; simp
/-- Membership of `exampleBlockA₃` in
`(thresholdMultivectorField exampleW exampleThreshold).parts`. -/
theorem exampleBlockA₃_mem_parts :
    exampleBlockA₃ ∈ (thresholdMultivectorField exampleW exampleThreshold).parts := by
  rw [parts_thresholdMultivectorField_example]; simp
/-- Membership of `exampleBlockA₄` in
`(thresholdMultivectorField exampleW exampleThreshold).parts`. -/
theorem exampleBlockA₄_mem_parts :
    exampleBlockA₄ ∈ (thresholdMultivectorField exampleW exampleThreshold).parts := by
  rw [parts_thresholdMultivectorField_example]; simp

/-- Every block of `thresholdMultivectorField exampleW exampleThreshold` induces a connected
subgraph of `incidenceGraph`. -/
theorem connected_induce_exampleBlock
    {B : Finset (GraphPoset (upperTriangularDigraph (Fin 3)))}
    (hB : B ∈ (thresholdMultivectorField exampleW exampleThreshold).parts) :
    ((incidenceGraph (upperTriangularDigraph (Fin 3))).induce (B : Set _)).Connected :=
  connected_induce_incidenceGraph_of_mem_parts hB

end AlgorithmicTraceAndPartition

/-! ### Mouths, Conley--Morse digraph, and singleton-SCC Morse decomposition -/

section MouthsAndConleyMorseGraph

private theorem mem_incidentVertices_example_iff
    {A : Set (GraphPoset (upperTriangularDigraph (Fin 3)))}
    {x : GraphPoset (upperTriangularDigraph (Fin 3))} :
    x ∈ incidentVertices A ↔
      (x = exV₁ ∧ (exE₁₂ ∈ A ∨ exE₁₃ ∈ A)) ∨
      (x = exV₂ ∧ (exE₁₂ ∈ A ∨ exE₂₃ ∈ A)) ∨
      (x = exV₃ ∧ (exE₁₃ ∈ A ∨ exE₂₃ ∈ A)) := by
  rw [mem_incidentVertices_iff]
  refine ⟨fun ⟨v, e, hxv, heA, hve⟩ ↦ ?_, fun h ↦ ?_⟩
  · subst hxv
    rcases upperArc_fin_three_cases e with rfl | rfl | rfl <;>
      rcases hve with rfl | rfl
    exacts [Or.inl ⟨rfl, Or.inl heA⟩, Or.inr (Or.inl ⟨rfl, Or.inl heA⟩),
      Or.inl ⟨rfl, Or.inr heA⟩, Or.inr (Or.inr ⟨rfl, Or.inl heA⟩),
      Or.inr (Or.inl ⟨rfl, Or.inr heA⟩), Or.inr (Or.inr ⟨rfl, Or.inr heA⟩)]
  · rcases h with ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩
    exacts [⟨0, exArc₁₂, rfl, h, Or.inl rfl⟩, ⟨0, exArc₁₃, rfl, h, Or.inl rfl⟩,
      ⟨1, exArc₁₂, rfl, h, Or.inr rfl⟩, ⟨1, exArc₂₃, rfl, h, Or.inl rfl⟩,
      ⟨2, exArc₁₃, rfl, h, Or.inr rfl⟩, ⟨2, exArc₂₃, rfl, h, Or.inr rfl⟩]

/-- Exact mouth of $A_1 = \{v_1, e_{12}\}$: $\mathrm{mo}(A_1) = \{v_2\}$. -/
@[simp] theorem posetMouth_exampleBlockA₁ :
    posetMouth (exampleBlockA₁ : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) = {exV₂} := by
  ext x; rw [posetMouth_graphPoset_eq, coe_exampleBlockA₁, mem_sdiff,
    mem_incidentVertices_example_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exElem_eq_iff_tag]
  rcases graphPoset_example_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Exact mouth of $A_2 = \{v_2, e_{23}\}$: $\mathrm{mo}(A_2) = \{v_3\}$. -/
@[simp] theorem posetMouth_exampleBlockA₂ :
    posetMouth (exampleBlockA₂ : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) = {exV₃} := by
  ext x; rw [posetMouth_graphPoset_eq, coe_exampleBlockA₂, mem_sdiff,
    mem_incidentVertices_example_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exElem_eq_iff_tag]
  rcases graphPoset_example_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Exact mouth of $A_3 = \{v_3\}$: $\mathrm{mo}(A_3) = \emptyset$. -/
@[simp] theorem posetMouth_exampleBlockA₃ :
    posetMouth (exampleBlockA₃ : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) = ∅ := by
  ext x; rw [posetMouth_graphPoset_eq, coe_exampleBlockA₃, mem_sdiff,
    mem_incidentVertices_example_iff]
  simp only [Set.mem_singleton_iff, Set.mem_empty_iff_false, exElem_eq_iff_tag]
  rcases graphPoset_example_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Exact mouth of $A_4 = \{e_{13}\}$: $\mathrm{mo}(A_4) = \{v_1, v_3\}$. -/
@[simp] theorem posetMouth_exampleBlockA₄ :
    posetMouth (exampleBlockA₄ : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) =
      {exV₁, exV₃} := by
  ext x; rw [posetMouth_graphPoset_eq, coe_exampleBlockA₄, mem_sdiff,
    mem_incidentVertices_example_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exElem_eq_iff_tag]
  rcases graphPoset_example_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Bundled node $A_1$ in `(thresholdMultivectorField exampleW exampleThreshold).parts`. -/
def exNodeA₁ : {B // B ∈ (thresholdMultivectorField exampleW exampleThreshold).parts} :=
  ⟨exampleBlockA₁, exampleBlockA₁_mem_parts⟩
/-- Bundled node $A_2$ in `(thresholdMultivectorField exampleW exampleThreshold).parts`. -/
def exNodeA₂ : {B // B ∈ (thresholdMultivectorField exampleW exampleThreshold).parts} :=
  ⟨exampleBlockA₂, exampleBlockA₂_mem_parts⟩
/-- Bundled node $A_3$ in `(thresholdMultivectorField exampleW exampleThreshold).parts`. -/
def exNodeA₃ : {B // B ∈ (thresholdMultivectorField exampleW exampleThreshold).parts} :=
  ⟨exampleBlockA₃, exampleBlockA₃_mem_parts⟩
/-- Bundled node $A_4$ in `(thresholdMultivectorField exampleW exampleThreshold).parts`. -/
def exNodeA₄ : {B // B ∈ (thresholdMultivectorField exampleW exampleThreshold).parts} :=
  ⟨exampleBlockA₄, exampleBlockA₄_mem_parts⟩

/-- Underlying finset of `exNodeA₁`. -/
@[simp] theorem coe_exNodeA₁ : exNodeA₁.1 = exampleBlockA₁ := by rfl
/-- Underlying finset of `exNodeA₂`. -/
@[simp] theorem coe_exNodeA₂ : exNodeA₂.1 = exampleBlockA₂ := by rfl
/-- Underlying finset of `exNodeA₃`. -/
@[simp] theorem coe_exNodeA₃ : exNodeA₃.1 = exampleBlockA₃ := by rfl
/-- Underlying finset of `exNodeA₄`. -/
@[simp] theorem coe_exNodeA₄ : exNodeA₄.1 = exampleBlockA₄ := by rfl

/-- Exhaustive enumeration of the four nodes of the Conley--Morse digraph. -/
theorem exNode_cases
    (B : {B // B ∈ (thresholdMultivectorField exampleW exampleThreshold).parts}) :
    B = exNodeA₁ ∨ B = exNodeA₂ ∨ B = exNodeA₃ ∨ B = exNodeA₄ := by
  rcases B with ⟨B, hB⟩; have hmem := hB
  rw [parts_thresholdMultivectorField_example] at hmem
  rcases Finset.mem_insert.mp hmem with rfl | hmem
  · exact Or.inl rfl
  · rcases Finset.mem_insert.mp hmem with rfl | hmem
    · exact Or.inr (Or.inl rfl)
    · rcases Finset.mem_insert.mp hmem with rfl | hmem
      · exact Or.inr (Or.inr (Or.inl rfl))
      · obtain rfl := Finset.mem_singleton.mp hmem; exact Or.inr (Or.inr (Or.inr rfl))

private noncomputable def exNodeRank
    (B : {B // B ∈ (thresholdMultivectorField exampleW exampleThreshold).parts}) : ℕ :=
  @ite _ (B = exNodeA₄) (Classical.propDecidable _) 0
    (@ite _ (B = exNodeA₁) (Classical.propDecidable _) 1
      (@ite _ (B = exNodeA₂) (Classical.propDecidable _) 2 3))

private theorem exNode_ne_of_witness
    {B₁ B₂ : {B // B ∈ (thresholdMultivectorField exampleW exampleThreshold).parts}}
    {x : GraphPoset (upperTriangularDigraph (Fin 3))} (h₁ : x ∈ B₁.1) (h₂ : x ∉ B₂.1) :
    B₁ ≠ B₂ := fun h ↦ h₂ (h ▸ h₁)

private theorem exNodeRank_vals :
    exNodeRank exNodeA₄ = 0 ∧ exNodeRank exNodeA₁ = 1 ∧
      exNodeRank exNodeA₂ = 2 ∧ exNodeRank exNodeA₃ = 3 := by
  have h12 : exNodeA₁ ≠ exNodeA₂ := exNode_ne_of_witness (x := exV₁)
    (by simp [exampleBlockA₁_def]) (by simp [exampleBlockA₂_def, exElem_eq_iff_tag])
  have h13 : exNodeA₁ ≠ exNodeA₃ := exNode_ne_of_witness (x := exV₁)
    (by simp [exampleBlockA₁_def]) (by simp [exampleBlockA₃_def, exElem_eq_iff_tag])
  have h14 : exNodeA₁ ≠ exNodeA₄ := exNode_ne_of_witness (x := exV₁)
    (by simp [exampleBlockA₁_def]) (by simp [exampleBlockA₄_def, exElem_eq_iff_tag])
  have h23 : exNodeA₂ ≠ exNodeA₃ := exNode_ne_of_witness (x := exV₂)
    (by simp [exampleBlockA₂_def]) (by simp [exampleBlockA₃_def, exElem_eq_iff_tag])
  have h24 : exNodeA₂ ≠ exNodeA₄ := exNode_ne_of_witness (x := exV₂)
    (by simp [exampleBlockA₂_def]) (by simp [exampleBlockA₄_def, exElem_eq_iff_tag])
  have h34 : exNodeA₃ ≠ exNodeA₄ := exNode_ne_of_witness (x := exV₃)
    (by simp [exampleBlockA₃_def]) (by simp [exampleBlockA₄_def, exElem_eq_iff_tag])
  simp [exNodeRank, h12.symm, h13.symm, h14, h23.symm, h24, h34]

@[simp] private theorem exNodeRank_A₄ : exNodeRank exNodeA₄ = 0 := exNodeRank_vals.1
@[simp] private theorem exNodeRank_A₁ : exNodeRank exNodeA₁ = 1 := exNodeRank_vals.2.1
@[simp] private theorem exNodeRank_A₂ : exNodeRank exNodeA₂ = 2 := exNodeRank_vals.2.2.1
@[simp] private theorem exNodeRank_A₃ : exNodeRank exNodeA₃ = 3 := exNodeRank_vals.2.2.2

private theorem exNode_eq_iff_rank
    {B₁ B₂ : {B // B ∈ (thresholdMultivectorField exampleW exampleThreshold).parts}} :
    B₁ = B₂ ↔ exNodeRank B₁ = exNodeRank B₂ := by
  refine ⟨congrArg exNodeRank, fun h ↦ ?_⟩
  rcases exNode_cases B₁ with rfl | rfl | rfl | rfl <;>
    rcases exNode_cases B₂ with rfl | rfl | rfl | rfl <;>
    simp only [exNodeRank_A₁, exNodeRank_A₂, exNodeRank_A₃, exNodeRank_A₄] at h <;>
    first | rfl | nomatch h

/-- Complete characterization of directed edges in
`conleyMorseGraph (thresholdMultivectorField exampleW exampleThreshold)`: the edges are
precisely $A_1 \to A_2$, $A_2 \to A_3$, $A_4 \to A_1$, and $A_4 \to A_3$. -/
theorem conleyMorseGraph_example_adj_iff
    {B₁ B₂ : {B // B ∈ (thresholdMultivectorField exampleW exampleThreshold).parts}} :
    (conleyMorseGraph (thresholdMultivectorField exampleW exampleThreshold)).Adj B₁ B₂ ↔
      (B₁ = exNodeA₁ ∧ B₂ = exNodeA₂) ∨
      (B₁ = exNodeA₂ ∧ B₂ = exNodeA₃) ∨
      (B₁ = exNodeA₄ ∧ B₂ = exNodeA₁) ∨
      (B₁ = exNodeA₄ ∧ B₂ = exNodeA₃) := by
  rw [conleyMorseGraph_adj_iff]
  rcases exNode_cases B₁ with rfl | rfl | rfl | rfl <;>
    rcases exNode_cases B₂ with rfl | rfl | rfl | rfl <;>
    simp only [coe_exNodeA₁, coe_exNodeA₂, coe_exNodeA₃, coe_exNodeA₄,
      posetMouth_exampleBlockA₁, posetMouth_exampleBlockA₂, posetMouth_exampleBlockA₃,
      posetMouth_exampleBlockA₄] <;>
    simp only [coe_exampleBlockA₁, coe_exampleBlockA₂, coe_exampleBlockA₃,
      coe_exampleBlockA₄, exNode_eq_iff_rank, exNodeRank_A₁, exNodeRank_A₂, exNodeRank_A₃,
      exNodeRank_A₄]
  all_goals
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hr ↦ ?_⟩
    · rcases graphPoset_example_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
        revert hx <;> simp [exElem_eq_iff_tag]
    · first
      | exact ⟨exV₂, Set.mem_singleton _, Set.mem_insert _ _⟩
      | exact ⟨exV₃, Set.mem_singleton _, Set.mem_singleton _⟩
      | exact ⟨exV₁, Set.mem_insert _ _, Set.mem_insert _ _⟩
      | exact ⟨exV₃, Set.mem_insert_of_mem _ (Set.mem_singleton _), Set.mem_singleton _⟩
      | (exfalso; omega)

/-- Directed edge $A_4 \to A_3$ in `conleyMorseGraph`. -/
theorem conleyMorseGraph_example_adj_A₄_A₃ :
    (conleyMorseGraph (thresholdMultivectorField exampleW exampleThreshold)).Adj
      exNodeA₄ exNodeA₃ :=
  conleyMorseGraph_example_adj_iff.mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))

/-- Absence of a directed edge $A_4 \to A_2$ in `conleyMorseGraph`. -/
theorem not_conleyMorseGraph_example_adj_A₄_A₂ :
    ¬ (conleyMorseGraph (thresholdMultivectorField exampleW exampleThreshold)).Adj
      ⟨exampleBlockA₄, exampleBlockA₄_mem_parts⟩
      ⟨exampleBlockA₂, exampleBlockA₂_mem_parts⟩ := by
  change ¬ (conleyMorseGraph _).Adj exNodeA₄ exNodeA₂
  rw [conleyMorseGraph_example_adj_iff]
  simp [exNode_eq_iff_rank]

private theorem exNodeRank_le_of_reflTransGen
    {B₁ B₂ : {B // B ∈ (thresholdMultivectorField exampleW exampleThreshold).parts}}
    (h : ReflTransGen
      (conleyMorseGraph (thresholdMultivectorField exampleW exampleThreshold)).Adj B₁ B₂) :
    exNodeRank B₁ ≤ exNodeRank B₂ := by
  induction h with
  | refl => exact le_rfl
  | tail _ hadj ih =>
    rcases conleyMorseGraph_example_adj_iff.mp hadj with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [exNodeRank_A₁, exNodeRank_A₂, exNodeRank_A₃, exNodeRank_A₄] at ih ⊢ <;> omega

/-- Acyclicity of `conleyMorseGraph` makes `toSCC` injective on the four blocks. -/
theorem toSCC_example_injective :
    Function.Injective (mGraph (thresholdMultivectorField exampleW exampleThreshold)).toSCC := by
  intro B₁ B₂ heq
  rw [← toSCC_conleyMorseGraph_eq_iff, Digraph.toSCC_eq_iff] at heq
  exact exNode_eq_iff_rank.mpr (le_antisymm
    (exNodeRank_le_of_reflTransGen heq.1) (exNodeRank_le_of_reflTransGen heq.2))

/-- Every strongly connected component of `mGraph` at $\lambda = 3 / 5$ is a singleton. -/
theorem card_scc_finset_example
    (C : (mGraph (thresholdMultivectorField exampleW exampleThreshold)).SCC) :
    #C.finset = 1 := by
  obtain ⟨B, rfl⟩ :=
    (mGraph (thresholdMultivectorField exampleW exampleThreshold)).toSCC_surjective C
  have hsing : ((mGraph (thresholdMultivectorField exampleW exampleThreshold)).toSCC B).finset =
      {B} := by
    ext W; rw [Digraph.SCC.mem_finset, Finset.mem_singleton]
    exact ⟨fun hW ↦ toSCC_example_injective hW, fun hW ↦ hW ▸ rfl⟩
  rw [hsing, Finset.card_singleton]

/-- The Morse partition at $\lambda = 3 / 5$ consists of the four individual multivector blocks
`{exampleBlockA₁, exampleBlockA₂, exampleBlockA₃, exampleBlockA₄}`. -/
theorem parts_morsePartition_example :
    (morsePartition (thresholdMultivectorField exampleW exampleThreshold)).parts =
      {exampleBlockA₁, exampleBlockA₂, exampleBlockA₃, exampleBlockA₄} := by
  rw [← parts_thresholdMultivectorField_example]
  ext M; rw [mem_parts_morsePartition_iff]
  refine ⟨fun ⟨C, hMC⟩ ↦ ?_, fun hM ↦ ⟨(mGraph _).toSCC ⟨M, hM⟩, ?_⟩⟩
  · subst hMC
    obtain ⟨B, rfl⟩ :=
      (mGraph (thresholdMultivectorField exampleW exampleThreshold)).toSCC_surjective C
    have hMB : (sccEquivMorseSets (thresholdMultivectorField exampleW exampleThreshold)
        ((mGraph _).toSCC B)).1 = B.1 := by
      ext x; rw [mem_sccEquivMorseSets_iff, toSCC_example_injective.eq_iff]
      exact ⟨fun h ↦ by rw [← h, coe_multivectorSubtype]; exact mem_multivectorOf_self _ x,
        multivectorSubtype_eq_of_mem _⟩
    rw [hMB]; exact B.2
  · ext x; rw [mem_sccEquivMorseSets_iff, toSCC_example_injective.eq_iff]
    exact ⟨fun h ↦ multivectorSubtype_eq_of_mem _ h, fun h ↦ by
      have hm : M = multivectorOf (thresholdMultivectorField exampleW exampleThreshold) x :=
        (congrArg Subtype.val h).symm.trans (coe_multivectorSubtype _ x)
      rw [hm]; exact mem_multivectorOf_self _ x⟩

end MouthsAndConleyMorseGraph

/-! ### Conley Betti numbers over an arbitrary field and regularity / criticality -/

section ConleyBettiAndCriticality

private theorem le_upperArc_edge_cases (e : UpperArc (Fin 3))
    {x : GraphPoset (upperTriangularDigraph (Fin 3))} (hx : x ≤ .edge e) :
    x = .vertex e.1.1 ∨ x = .vertex e.1.2 ∨ x = .edge e := by
  rcases graphPoset_le_iff.mp hx with rfl | ⟨u, e', rfl, he', hu⟩
  · exact Or.inr (Or.inr rfl)
  · rw [GraphPoset.edge.injEq] at he'; subst he'
    exact hu.elim (fun h ↦ Or.inl (congrArg _ h)) (fun h ↦ Or.inr (Or.inl (congrArg _ h)))

private theorem collapsiblePair_upperArc_betti_eq_zero (K : Type*) [Field K]
    (e : UpperArc (Fin 3)) (k : ℕ) :
    conleyBetti K ({GraphPoset.vertex e.1.1, GraphPoset.edge e} :
      Set (GraphPoset (upperTriangularDigraph (Fin 3)))) k = 0 :=
  conleyBetti_collapsiblePair_eq_zero K (w := GraphPoset.vertex e.1.2)
    (vertex_lt_edge_iff.mpr (Or.inl rfl)) (vertex_lt_edge_iff.mpr (Or.inr rfl))
    (fun h ↦ (upperTriangularDigraph_adj_iff.mp e.2).ne' (GraphPoset.vertex.inj h))
    (fun _ ↦ le_vertex_iff.mp) (fun _ ↦ le_vertex_iff.mp) (fun _ ↦ le_upperArc_edge_cases e) k

private theorem isRegularMultivector_upperArc (e : UpperArc (Fin 3)) :
    IsRegularMultivector ({GraphPoset.vertex e.1.1, GraphPoset.edge e} :
      Set (GraphPoset (upperTriangularDigraph (Fin 3)))) :=
  isRegularMultivector_collapsiblePair (w := GraphPoset.vertex e.1.2)
    (vertex_lt_edge_iff.mpr (Or.inl rfl)) (vertex_lt_edge_iff.mpr (Or.inr rfl))
    (fun h ↦ (upperTriangularDigraph_adj_iff.mp e.2).ne' (GraphPoset.vertex.inj h))
    (fun _ ↦ le_vertex_iff.mp) (fun _ ↦ le_vertex_iff.mp) (fun _ ↦ le_upperArc_edge_cases e)

private theorem lt_exE₁₃_iff (x : GraphPoset (upperTriangularDigraph (Fin 3)))
    (hx : x < exE₁₃) : x = exV₁ ∨ x = exV₃ := by
  rcases le_upperArc_edge_cases exArc₁₃ (exE₁₃_def ▸ hx.le) with h | h | h
  exacts [Or.inl h, Or.inr h, (hx.ne (exE₁₃_def ▸ h)).elim]

/-- Over any field $K$, $\beta_0(A_1; K) = 0$. -/
@[simp] theorem conleyBetti_exampleBlockA₁_zero (K : Type*) [Field K] :
    conleyBetti K (exampleBlockA₁ : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) 0 = 0 := by
  rw [coe_exampleBlockA₁]; exact collapsiblePair_upperArc_betti_eq_zero K exArc₁₂ 0

/-- Over any field $K$, $\beta_1(A_1; K) = 0$. -/
@[simp] theorem conleyBetti_exampleBlockA₁_one (K : Type*) [Field K] :
    conleyBetti K (exampleBlockA₁ : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) 1 = 0 := by
  rw [coe_exampleBlockA₁]; exact collapsiblePair_upperArc_betti_eq_zero K exArc₁₂ 1

/-- Over any field $K$, $\beta_0(A_2; K) = 0$. -/
@[simp] theorem conleyBetti_exampleBlockA₂_zero (K : Type*) [Field K] :
    conleyBetti K (exampleBlockA₂ : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) 0 = 0 := by
  rw [coe_exampleBlockA₂]; exact collapsiblePair_upperArc_betti_eq_zero K exArc₂₃ 0

/-- Over any field $K$, $\beta_1(A_2; K) = 0$. -/
@[simp] theorem conleyBetti_exampleBlockA₂_one (K : Type*) [Field K] :
    conleyBetti K (exampleBlockA₂ : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) 1 = 0 := by
  rw [coe_exampleBlockA₂]; exact collapsiblePair_upperArc_betti_eq_zero K exArc₂₃ 1

/-- Over any field $K$, $\beta_0(A_3; K) = 1$. -/
@[simp] theorem conleyBetti_exampleBlockA₃_zero (K : Type*) [Field K] :
    conleyBetti K (exampleBlockA₃ : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) 0 = 1 := by
  rw [coe_exampleBlockA₃, exV₃_def]; exact conleyBetti_singleton_zero K fun _ ↦ le_vertex_iff.mp

/-- Over any field $K$, $\beta_1(A_3; K) = 0$. -/
@[simp] theorem conleyBetti_exampleBlockA₃_one (K : Type*) [Field K] :
    conleyBetti K (exampleBlockA₃ : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) 1 = 0 := by
  rw [coe_exampleBlockA₃, exV₃_def]; exact conleyBetti_singleton_one K fun _ ↦ le_vertex_iff.mp

/-- Over any field $K$, $\beta_0(A_4; K) = 0$. -/
@[simp] theorem conleyBetti_exampleBlockA₄_zero (K : Type*) [Field K] :
    conleyBetti K (exampleBlockA₄ : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) 0 = 0 := by
  rw [coe_exampleBlockA₄]
  exact conleyBetti_isolatedEdge_zero K
    (by rw [exV₁_def, exE₁₃_def]; exact vertex_lt_edge_iff.mpr (Or.inl rfl))
    (by rw [exV₃_def, exE₁₃_def]; exact vertex_lt_edge_iff.mpr (Or.inr rfl))
    lt_exE₁₃_iff

/-- Over any field $K$, $\beta_1(A_4; K) = 1$. -/
@[simp] theorem conleyBetti_exampleBlockA₄_one (K : Type*) [Field K] :
    conleyBetti K (exampleBlockA₄ : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) 1 = 1 := by
  rw [coe_exampleBlockA₄]
  exact conleyBetti_isolatedEdge_one K
    (by rw [exV₁_def, exE₁₃_def]; exact vertex_lt_edge_iff.mpr (Or.inl rfl))
    (by rw [exV₃_def, exE₁₃_def]; exact vertex_lt_edge_iff.mpr (Or.inr rfl))
    (fun h ↦ by simp [exElem_eq_iff_tag] at h)
    (fun _ hx ↦ by rw [exV₁_def] at hx ⊢; exact le_vertex_iff.mp hx)
    (fun _ hx ↦ by rw [exV₃_def] at hx ⊢; exact le_vertex_iff.mp hx)
    lt_exE₁₃_iff

/-- Regularity of the transient vertex-edge block $A_1 = \{v_1, e_{12}\}$. -/
theorem isRegularMultivector_exampleBlockA₁ :
    IsRegularMultivector
      (exampleBlockA₁ : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) := by
  rw [coe_exampleBlockA₁]; exact isRegularMultivector_upperArc exArc₁₂

/-- Regularity of the transient vertex-edge block $A_2 = \{v_2, e_{23}\}$. -/
theorem isRegularMultivector_exampleBlockA₂ :
    IsRegularMultivector
      (exampleBlockA₂ : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) := by
  rw [coe_exampleBlockA₂]; exact isRegularMultivector_upperArc exArc₂₃

/-- Criticality of the isolated fixed-vertex block $A_3 = \{v_3\}$. -/
theorem isCriticalMultivector_exampleBlockA₃ :
    IsCriticalMultivector
      (exampleBlockA₃ : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) := by
  rw [coe_exampleBlockA₃, exV₃_def]
  exact isCriticalMultivector_singleton fun _ ↦ le_vertex_iff.mp

/-- Criticality of the isolated height-$1$ edge block $A_4 = \{e_{13}\}$. -/
theorem isCriticalMultivector_exampleBlockA₄ :
    IsCriticalMultivector
      (exampleBlockA₄ : Set (GraphPoset (upperTriangularDigraph (Fin 3)))) := by
  rw [coe_exampleBlockA₄]
  exact isCriticalMultivector_isolatedEdge
    (by rw [exV₁_def, exE₁₃_def]; exact vertex_lt_edge_iff.mpr (Or.inl rfl))
    (by rw [exV₃_def, exE₁₃_def]; exact vertex_lt_edge_iff.mpr (Or.inr rfl))
    (fun h ↦ by simp [exElem_eq_iff_tag] at h)
    (fun _ hx ↦ by rw [exV₁_def] at hx ⊢; exact le_vertex_iff.mp hx)
    (fun _ hx ↦ by rw [exV₃_def] at hx ⊢; exact le_vertex_iff.mp hx)
    lt_exE₁₃_iff

end ConleyBettiAndCriticality

end Papers.arxiv_2603_00677
