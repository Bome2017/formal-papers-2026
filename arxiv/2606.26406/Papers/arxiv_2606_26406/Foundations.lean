module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Ushakov, Yu. N. Berdinsk, "Beyond
   Feedforward Networks: Reentry Neural Systems as the Fundamental Basis of Subjecthood and
   Intrinsic Safety of Next-Generation AGI", arXiv:2606.26406 (v1),
   https://arxiv.org/abs/2606.26406v1, DOI: https://doi.org/10.5281/zenodo.20836653. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.WalkCounting
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Block

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Foundations of Reentry Neural Architectures, the S-Measure, and Integrated Information

This module formalizes under standard Lean axioms the mathematical foundations of closed-loop
reentry neural architectures (`D ↔ I`), directed cycle complexity, spectral loop gain, the
polynomial subjecthood measure `S`, and the Pearson `χ²` integrated-information bridge from
Sections 1–3 of Ushakov and Berdinsky (arXiv:2606.26406v1):

1. **Threshold and nonzero off-diagonal digraphs and cycle complexity (`C(R) = β₁`)**:
   `thresholdDigraph R τ`, `nonzeroDigraph R := thresholdDigraph R 0`, reference active-vertex
   formula (`tarjanBettiInt`, `tarjanCycleComplexity`), intra-SCC cyclomatic complexity
   (`intraSCCArcs`, `sccCycleComplexity`), exact acyclicity equivalences
   `sccCycleComplexity_eq_zero_iff_isAcyclic` and `one_le_sccCycleComplexity_iff_not_isAcyclic`,
   agreement theorem `tarjanCycleComplexity_eq_sccCycleComplexity_of_forall_adj_toSCC_eq`, and the
   2-vertex 1-arc DAG counterexample (`singleArcDAGFinTwo`, `singleArcDAG_erratum_counterexample`).
2. **Complex and real eigenvalues, spectral radius `ρ(R)`, and the `S`-measure**:
   `complexifyMatrix R`, `IsComplexEigenvalue R μ`, `IsRealEigenvalue R μ`, `eigenvalueModuli R`,
   `spectralRadius R`, Gershgorin/Perron row-sum bounds (`spectralRadius_le_of_weighted_row_sum`,
   `spectralRadius_le_of_row_sum`), homogeneity `spectralRadius_smul`, `sMeasureVal`,
   `sMeasureOfOp`, `sMeasureTarjanOfOp`, and positivity theorem `s_pos`.
3. **Coupled `D ↔ I` reentry architecture and core dynamical theorems**:
   `ReentryArchitecture nD nI`, `reentryOp`, `dualReentryOp`, `blockCouplingMatrix_sq`, self-model
   emergence (`matrix_pow_pos_of_arrowWalk_nonzeroDigraph`,
   `ReentryArchitecture.exists_selfModel_return_pos`), instrumental self-preservation
   (`deltaS`, `goalAttainment`, `ReentryArchitecture.selfPreserving_dominates_loopWeakening`),
   unprogrammed goal-directed amplification (`feedbackTrajectory`,
   `ReentryArchitecture.unprogrammed_goalDirected_behaviour`), scaling invariance
   (`spectralRadius_le_fromBlocks_left`, `sccCycleComplexity_pos_fromBlocks_left`,
   `scaling_invariance`), and non-vacuity witness `twoCycleReentryArch`.
4. **Integrated information bridge (`S > 0 ⟹ Φ_{χ²} > 0`)**:
   `JointDist V`, `rowMarginal`, `colMarginal`, `JointDist.chiSq`, `CausalGraph V`,
   `CausalGraph.reentryOp`, `CausalGraph.frobeniusSq`, `CausalGraph.inducedDist`,
   `reentry_implies_positive_integrated_information`, and `twoCycleCausalGraph`.

## Main declarations

- `thresholdDigraph`, `nonzeroDigraph`, `isActiveVertex`, `activeVertices`, `activeSCCs`,
  `tarjanBettiInt`, `tarjanCycleComplexity`, `intraSCCArcs`, `sccCycleComplexity`,
  `sccCycleComplexity_eq_zero_iff_isAcyclic`, `one_le_sccCycleComplexity_iff_not_isAcyclic`,
  `tarjanCycleComplexity_eq_sccCycleComplexity_of_forall_adj_toSCC_eq`,
  `singleArcDAGFinTwo`, `singleArcDAG_erratum_counterexample`
- `complexifyMatrix`, `IsComplexEigenvalue`, `IsRealEigenvalue`, `eigenvalueModuli`,
  `spectralRadius`, `spectralRadius_le_of_weighted_row_sum`, `spectralRadius_le_of_row_sum`,
  `spectralRadius_smul`, `sMeasureVal`, `sMeasureOfOp`, `sMeasureTarjanOfOp`, `s_pos`
- `ReentryArchitecture`, `ReentryArchitecture.reentryOp`, `ReentryArchitecture.dualReentryOp`,
  `ReentryArchitecture.blockCouplingMatrix_sq`, `ReentryArchitecture.exists_selfModel_return_pos`,
  `deltaS`, `goalAttainment`, `ReentryArchitecture.selfPreserving_dominates_loopWeakening`,
  `feedbackTrajectory`, `ReentryArchitecture.unprogrammed_goalDirected_behaviour`,
  `spectralRadius_le_fromBlocks_left`, `sccCycleComplexity_pos_fromBlocks_left`,
  `scaling_invariance`, `twoCycleReentryArch`
- `JointDist`, `JointDist.rowMarginal`, `JointDist.colMarginal`, `JointDist.chiSq`,
  `CausalGraph`, `CausalGraph.reentryOp`, `CausalGraph.frobeniusSq`, `CausalGraph.inducedDist`,
  `reentry_implies_positive_integrated_information`, `twoCycleCausalGraph`

## Source correspondence

- `Reentry_AGI_Blueprint_Full_en.tex`:
  - Sections 1–2 and Section 3.1:
    `thresholdDigraph`, `nonzeroDigraph`, `sccCycleComplexity`, `spectralRadius`, `sMeasureVal`,
    `sMeasureOfOp`, `ReentryArchitecture`.
  - Section 3.2, Lemma 1: `matrix_pow_pos_of_arrowWalk_nonzeroDigraph`,
    `ReentryArchitecture.exists_selfModel_return_pos`.
  - Section 3.2, Lemma 2: `deltaS`, `goalAttainment`,
    `desireNormSq_pos_of_ne_zero`, `ReentryArchitecture.selfPreserving_dominates_loopWeakening`.
  - Section 3.2, Theorem 1: `feedbackTrajectory`,
    `ReentryArchitecture.unprogrammed_goalDirected_behaviour`.
  - Section 3.2, Proposition 1: `spectralRadius_le_fromBlocks_left`,
    `sccCycleComplexity_pos_fromBlocks_left`, `scaling_invariance`.
  - Section 3.2, Listing 1: `s_pos`.
  - Section 3.2, Listing 2: `JointDist`, `CausalGraph`,
    `reentry_implies_positive_integrated_information`.
  - Sections 9–10, Listings 4–5:
    `tarjanBettiInt`, `tarjanCycleComplexity`, `singleArcDAGFinTwo`,
    `singleArcDAG_erratum_counterexample`.

## Formalization Notes

- **Unfiltered edge count in `cycle_complexity` (`arXiv:2606.26406v1`, Listings 4 and 5, lines
  723 and 766–767 / 849 and 892–893 vs. Section 2.1 and Proposition 1 `\label{prop:scaling}`)**:
  In `cycle_complexity(R)`, `edges` collects all off-diagonal pairs `(i, j)` with `|R_{ij}| > thr`,
  including inter-SCC arcs between distinct strongly connected components, and computes
  `beta_1 = len(edges) - len(active_nodes) + len(sccs)`. On a 2-vertex DAG with a single directed
  arc `0 → 1` (`singleArcDAGFinTwo`), both vertices are active (`len(active_nodes) = 2`), Tarjan's
  algorithm finds `2` singleton SCCs (`len(sccs) = 2`), and `len(edges) = 1`, yielding
  `beta_1 = 1 - 2 + 2 = 1 > 0` (`tarjanCycleComplexity singleArcDAGFinTwo = 1`), whereas the
  intra-SCC cyclomatic complexity (`sccCycleComplexity singleArcDAGFinTwo = 0`) vanishes on every
  DAG as required by Section 2.1 and Proposition 1 (`singleArcDAG_erratum_counterexample`).
-/

@[expose] public section

open Finset Function Relation
open scoped Matrix

namespace Papers.arxiv_2606_26406

/-! ### Section 1: Threshold Digraphs and Directed Cycle Complexity -/

section CycleComplexity

variable {V : Type*}

/-- The off-diagonal threshold digraph of a square real matrix `R : Matrix V V ℝ` at threshold
`τ : ℝ`, with a directed arc `i → j` whenever `τ < |R i j|` and `i ≠ j`. -/
def thresholdDigraph (R : Matrix V V ℝ) (τ : ℝ) : Digraph V where
  Adj i j := τ < |R i j| ∧ i ≠ j

lemma thresholdDigraph_def (R : Matrix V V ℝ) (τ : ℝ) :
    thresholdDigraph R τ = ⟨fun i j ↦ τ < |R i j| ∧ i ≠ j⟩ := rfl

/-- Adjacency characterization for `thresholdDigraph R τ`. -/
@[simp, grind =] theorem thresholdDigraph_adj (R : Matrix V V ℝ) (τ : ℝ) (i j : V) :
    (thresholdDigraph R τ).Adj i j ↔ τ < |R i j| ∧ i ≠ j := .rfl

/-- The off-diagonal nonzero-entry digraph of a square real matrix `R : Matrix V V ℝ`, defined as
`thresholdDigraph R 0`. -/
def nonzeroDigraph (R : Matrix V V ℝ) : Digraph V := thresholdDigraph R 0

lemma nonzeroDigraph_def (R : Matrix V V ℝ) : nonzeroDigraph R = thresholdDigraph R 0 := rfl

/-- Adjacency characterization for `nonzeroDigraph R`. -/
@[simp, grind =] theorem nonzeroDigraph_adj (R : Matrix V V ℝ) (i j : V) :
    (nonzeroDigraph R).Adj i j ↔ 0 < |R i j| ∧ i ≠ j := .rfl

/-- An off-diagonal pair `(i, j)` is an arc of `nonzeroDigraph R` iff `R i j ≠ 0` and `i ≠ j`. -/
theorem nonzeroDigraph_adj_iff_ne_zero (R : Matrix V V ℝ) (i j : V) :
    (nonzeroDigraph R).Adj i j ↔ R i j ≠ 0 ∧ i ≠ j := by simp [abs_pos]

/-- Every threshold digraph `thresholdDigraph R τ` is loopless. -/
theorem isLoopless_thresholdDigraph (R : Matrix V V ℝ) (τ : ℝ) :
    (thresholdDigraph R τ).IsLoopless := fun _ h ↦ h.2 rfl

/-- Every nonzero off-diagonal digraph `nonzeroDigraph R` is loopless. -/
theorem isLoopless_nonzeroDigraph (R : Matrix V V ℝ) : (nonzeroDigraph R).IsLoopless :=
  isLoopless_thresholdDigraph R 0

@[simp] theorem loopless_thresholdDigraph (R : Matrix V V ℝ) (τ : ℝ) :
    (thresholdDigraph R τ).loopless = thresholdDigraph R τ :=
  Digraph.isLoopless_iff_loopless_eq.mp (isLoopless_thresholdDigraph R τ)

@[simp] theorem loopless_nonzeroDigraph (R : Matrix V V ℝ) :
    (nonzeroDigraph R).loopless = nonzeroDigraph R :=
  Digraph.isLoopless_iff_loopless_eq.mp (isLoopless_nonzeroDigraph R)

/-- For any nonnegative threshold `0 ≤ τ`, the threshold digraph of the zero matrix is `⊥`. -/
theorem thresholdDigraph_zero_eq_bot {τ : ℝ} (hτ : 0 ≤ τ) :
    thresholdDigraph (0 : Matrix V V ℝ) τ = ⊥ := by
  ext i j
  simp only [thresholdDigraph_adj, Matrix.zero_apply, abs_zero, Digraph.bot_adj, iff_false, not_and]
  intro hlt _; linarith

/-- The nonzero off-diagonal digraph of the zero matrix is `⊥`. -/
@[simp] theorem nonzeroDigraph_zero_eq_bot : nonzeroDigraph (0 : Matrix V V ℝ) = ⊥ :=
  thresholdDigraph_zero_eq_bot le_rfl

/-- For any diagonal matrix `R` (`∀ i ≠ j, R i j = 0`), `nonzeroDigraph R = ⊥`. -/
theorem nonzeroDigraph_eq_bot_of_isDiag {R : Matrix V V ℝ} (hR : ∀ ⦃i j : V⦄, i ≠ j → R i j = 0) :
    nonzeroDigraph R = ⊥ := by
  ext i j
  simp only [nonzeroDigraph_adj, Digraph.bot_adj, iff_false, not_and]
  intro hpos hne; rw [hR hne, abs_zero] at hpos; exact lt_irrefl 0 hpos

/-- Reflexive-transitive reachability along `D.loopless` coincides with reachability along `D`. -/
theorem reflTransGen_loopless_iff {D : Digraph V} {u v : V} :
    ReflTransGen D.loopless.Adj u v ↔ ReflTransGen D.Adj u v := by
  refine ⟨fun h ↦ ReflTransGen.mono D.loopless_le u v h, fun h ↦ ?_⟩
  induction h with
  | refl => exact .refl
  | @tail x y _ hxy ih =>
    by_cases hne : x = y
    · exact hne ▸ ih
    · exact ih.tail ⟨hxy, hne⟩

/-- Two vertices belong to the same strongly connected component of `D.loopless` iff they belong
to the same strongly connected component of `D`. -/
theorem toSCC_loopless_eq_iff {D : Digraph V} {u v : V} :
    D.loopless.toSCC u = D.loopless.toSCC v ↔ D.toSCC u = D.toSCC v := by
  simp only [Digraph.toSCC_eq_iff, reflTransGen_loopless_iff]

/-- Classical `Fintype` instance on strongly connected components `D.SCC` when `[Fintype V]`. -/
noncomputable instance fintypeSCC [Fintype V] (D : Digraph V) : Fintype D.SCC :=
  Fintype.ofFinite D.SCC

/-- A vertex `v` is active in `D` if it is incident to at least one outgoing or incoming loopless
arc of `D`. -/
def isActiveVertex (D : Digraph V) (v : V) : Prop :=
  (∃ w, D.loopless.Adj v w) ∨ (∃ w, D.loopless.Adj w v)

lemma isActiveVertex_def (D : Digraph V) (v : V) :
    isActiveVertex D v = ((∃ w, D.loopless.Adj v w) ∨ (∃ w, D.loopless.Adj w v)) := rfl

@[simp, grind =] theorem isActiveVertex_iff {D : Digraph V} {v : V} :
    isActiveVertex D v ↔ (∃ w, D.loopless.Adj v w) ∨ (∃ w, D.loopless.Adj w v) := .rfl

/-- The finite set of active vertices of `D` (vertices incident to at least one loopless arc). -/
noncomputable def activeVertices [Fintype V] (D : Digraph V) : Finset V := by
  classical exact Finset.univ.filter (isActiveVertex D)

lemma activeVertices_def [Fintype V] (D : Digraph V) :
    (activeVertices D : Set V) = {v : V | isActiveVertex D v} := by
  classical ext v; simp [activeVertices]

@[simp, grind =] theorem mem_activeVertices [Fintype V] {D : Digraph V} {v : V} :
    v ∈ activeVertices D ↔ isActiveVertex D v := by classical simp [activeVertices]

/-- The finite set of strongly connected components of `D` containing at least one active vertex. -/
noncomputable def activeSCCs [Fintype V] (D : Digraph V) : Finset D.SCC := by
  classical exact (activeVertices D).image D.toSCC

lemma activeSCCs_def [Fintype V] (D : Digraph V) :
    (activeSCCs D : Set D.SCC) = D.toSCC '' (activeVertices D : Set V) := by
  classical ext C; simp [activeSCCs]

@[simp, grind =] theorem mem_activeSCCs [Fintype V] {D : Digraph V} {C : D.SCC} :
    C ∈ activeSCCs D ↔ ∃ v ∈ activeVertices D, D.toSCC v = C := by classical simp [activeSCCs]

/-- The unfiltered signed integer quantity `|E(D.loopless)| - |V_active| + |SCC_active|` computed
by `cycle_complexity` in Listings 4 and 5. -/
noncomputable def tarjanBettiInt [Fintype V] (D : Digraph V) : ℤ :=
  (D.loopless.arcCount : ℤ) - ((activeVertices D).card : ℤ) + ((activeSCCs D).card : ℤ)

lemma tarjanBettiInt_def [Fintype V] (D : Digraph V) :
    tarjanBettiInt D =
      (D.loopless.arcCount : ℤ) - ((activeVertices D).card : ℤ) + ((activeSCCs D).card : ℤ) := rfl

/-- The unfiltered cycle complexity `max(0, tarjanBettiInt D)` from Listings 4 and 5. -/
noncomputable def tarjanCycleComplexity [Fintype V] (D : Digraph V) : ℕ :=
  (tarjanBettiInt D).toNat

lemma tarjanCycleComplexity_def [Fintype V] (D : Digraph V) :
    tarjanCycleComplexity D = (tarjanBettiInt D).toNat := rfl

/-- The finite set of intra-SCC loopless directed arcs of `D`, i.e., pairs `(u, v)` with
`D.loopless.Adj u v` and `D.toSCC u = D.toSCC v`. -/
noncomputable def intraSCCArcs [Fintype V] (D : Digraph V) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun e : V × V ↦ D.loopless.Adj e.1 e.2 ∧ D.toSCC e.1 = D.toSCC e.2

lemma intraSCCArcs_def [Fintype V] (D : Digraph V) :
    (intraSCCArcs D : Set (V × V)) =
      {e : V × V | D.loopless.Adj e.1 e.2 ∧ D.toSCC e.1 = D.toSCC e.2} := by
  classical ext e; simp [intraSCCArcs]

@[simp, grind =] theorem mem_intraSCCArcs [Fintype V] {D : Digraph V} {e : V × V} :
    e ∈ intraSCCArcs D ↔ D.loopless.Adj e.1 e.2 ∧ D.toSCC e.1 = D.toSCC e.2 := by
  classical simp [intraSCCArcs]

/-- The strongly connected component cyclomatic complexity (first Betti number of the disjoint
union of strongly connected components of `D.loopless`), defined as
`|E_intra(D.loopless)| + |SCC(D)| - |V|`. -/
noncomputable def sccCycleComplexity [Fintype V] (D : Digraph V) : ℕ :=
  (intraSCCArcs D).card + Fintype.card D.SCC - Fintype.card V

lemma sccCycleComplexity_def [Fintype V] (D : Digraph V) :
    sccCycleComplexity D = (intraSCCArcs D).card + Fintype.card D.SCC - Fintype.card V := rfl

@[simp] theorem activeVertices_bot [Fintype V] : activeVertices (⊥ : Digraph V) = ∅ := by
  ext v; simp [isActiveVertex]

@[simp] theorem activeSCCs_bot [Fintype V] : activeSCCs (⊥ : Digraph V) = ∅ := by ext C; simp

@[simp] theorem intraSCCArcs_bot [Fintype V] : intraSCCArcs (⊥ : Digraph V) = ∅ := by ext e; simp

/-- The unfiltered cycle complexity of the empty digraph `⊥` is `0`. -/
@[simp] theorem tarjanCycleComplexity_bot [Fintype V] :
    tarjanCycleComplexity (⊥ : Digraph V) = 0 := by simp [tarjanCycleComplexity, tarjanBettiInt]

/-- If `D.loopless` is acyclic, then `D` has no intra-SCC loopless arcs. -/
theorem intraSCCArcs_eq_empty_of_isAcyclic_loopless [Fintype V] {D : Digraph V}
    (h : D.loopless.IsAcyclic) : intraSCCArcs D = ∅ := by
  ext ⟨u, v⟩
  simp only [mem_intraSCCArcs, notMem_empty, iff_false, not_and]
  intro huv hEq
  exact h u (TransGen.head' huv (reflTransGen_loopless_iff.mpr (Digraph.toSCC_eq_iff.mp hEq).2))

/-- If `D.loopless` is acyclic, then the quotient map `D.toSCC : V → D.SCC` is bijective. -/
theorem bijective_toSCC_of_isAcyclic_loopless {D : Digraph V} (h : D.loopless.IsAcyclic) :
    Bijective D.toSCC := by
  refine ⟨fun u v hEq ↦ ?_, D.toSCC_surjective⟩
  exact h.eq_of_reflTransGen
    (reflTransGen_loopless_iff.mpr (Digraph.toSCC_eq_iff.mp hEq).1)
    (reflTransGen_loopless_iff.mpr (Digraph.toSCC_eq_iff.mp hEq).2)

/-- If `D.loopless` is acyclic, then `sccCycleComplexity D = 0`. -/
theorem sccCycleComplexity_eq_zero_of_isAcyclic_loopless [Fintype V] {D : Digraph V}
    (h : D.loopless.IsAcyclic) : sccCycleComplexity D = 0 := by
  have hcard : Fintype.card D.SCC = Fintype.card V :=
    (Fintype.card_of_bijective (bijective_toSCC_of_isAcyclic_loopless h)).symm
  simp [sccCycleComplexity, intraSCCArcs_eq_empty_of_isAcyclic_loopless h, hcard]

/-- If `D` is acyclic, then `sccCycleComplexity D = 0`. -/
theorem sccCycleComplexity_eq_zero_of_isAcyclic [Fintype V] {D : Digraph V}
    (h : D.IsAcyclic) : sccCycleComplexity D = 0 :=
  sccCycleComplexity_eq_zero_of_isAcyclic_loopless (h.anti D.loopless_le)

/-- The SCC cyclomatic complexity of the empty digraph `⊥` is `0`. -/
@[simp] theorem sccCycleComplexity_bot [Fintype V] : sccCycleComplexity (⊥ : Digraph V) = 0 :=
  sccCycleComplexity_eq_zero_of_isAcyclic Digraph.isAcyclic_bot

/-- If `intraSCCArcs D` is nonempty, then `D.loopless` is not acyclic. -/
theorem not_isAcyclic_loopless_of_intraSCCArcs_nonempty [Fintype V] {D : Digraph V}
    (h : (intraSCCArcs D).Nonempty) : ¬ D.loopless.IsAcyclic := by
  intro hacyc
  rw [intraSCCArcs_eq_empty_of_isAcyclic_loopless hacyc] at h
  exact Finset.not_nonempty_empty h

/-- If `intraSCCArcs D` is nonempty, then `D` is not acyclic. -/
theorem not_isAcyclic_of_intraSCCArcs_nonempty [Fintype V] {D : Digraph V}
    (h : (intraSCCArcs D).Nonempty) : ¬ D.IsAcyclic :=
  fun hacyc ↦ not_isAcyclic_loopless_of_intraSCCArcs_nonempty h (hacyc.anti D.loopless_le)

/-- Helper: the finite set of intra-SCC loopless out-neighbors of `u` in `D`. -/
private noncomputable def intraOutNeighbors [Fintype V] (D : Digraph V) (u : V) : Finset V := by
  classical exact Finset.univ.filter fun v : V ↦ D.loopless.Adj u v ∧ D.toSCC u = D.toSCC v

private theorem mem_intraOutNeighbors [Fintype V] {D : Digraph V} {u v : V} :
    v ∈ intraOutNeighbors D u ↔ D.loopless.Adj u v ∧ D.toSCC u = D.toSCC v := by
  classical simp [intraOutNeighbors]

private theorem sum_card_intraOutNeighbors_eq_card_intraSCCArcs [Fintype V] (D : Digraph V) :
    (∑ u : V, (intraOutNeighbors D u).card) = (intraSCCArcs D).card := by
  classical
  rw [intraSCCArcs, Finset.card_filter, Fintype.sum_prod_type]
  simp only [intraOutNeighbors, Finset.card_filter]

private theorem sum_scc_sum_intraOutNeighbors_eq_card_intraSCCArcs [Fintype V] (D : Digraph V) :
    (∑ C : D.SCC, ∑ u ∈ C.finset, (intraOutNeighbors D u).card) = (intraSCCArcs D).card := by
  classical
  rw [← sum_card_intraOutNeighbors_eq_card_intraSCCArcs D, ← Digraph.SCC.biUnion_finset (D := D),
    Finset.sum_biUnion]
  exact fun _ _ _ _ hne ↦ Digraph.SCC.disjoint_finset_of_ne hne

/-- In any SCC containing two distinct vertices `u ≠ v`, every vertex `x ∈ C.finset` has at least
one intra-SCC loopless outgoing arc. -/
private theorem one_le_card_intraOutNeighbors_of_exists_ne [Fintype V] {D : Digraph V}
    {C : D.SCC} {u v : V} (hu : u ∈ C.finset) (hv : v ∈ C.finset) (hne : u ≠ v)
    {x : V} (hx : x ∈ C.finset) : 1 ≤ (intraOutNeighbors D x).card := by
  have hxy : ∃ y ∈ C.finset, x ≠ y := by
    by_cases hxu : x = u
    · exact ⟨v, hv, hxu ▸ hne⟩
    · exact ⟨u, hu, hxu⟩
  obtain ⟨y, hy, hxne⟩ := hxy
  have hreach : ReflTransGen D.Adj x y :=
    Digraph.SCC.reflTransGen_of_mem_carrier (Digraph.SCC.mem_finset.mp hx)
      (Digraph.SCC.mem_finset.mp hy)
  rcases reflTransGen_iff_eq_or_transGen.mp (reflTransGen_loopless_iff.mpr hreach) with rfl | htr
  · exact (hxne rfl).elim
  · obtain ⟨z, hxz, hzy⟩ := TransGen.head'_iff.mp htr
    have hzC : z ∈ C.carrier :=
      Digraph.SCC.mem_carrier_of_reflTransGen_between (Digraph.SCC.mem_finset.mp hx)
        (Digraph.SCC.mem_finset.mp hy) (.single hxz.1) (reflTransGen_loopless_iff.mp hzy)
    exact Finset.card_pos.mpr
      ⟨z, mem_intraOutNeighbors.mpr ⟨hxz, (Digraph.SCC.mem_finset.mp hx).trans hzC.symm⟩⟩

private theorem card_finset_le_sum_intraOutNeighbors_add_one [Fintype V] (D : Digraph V)
    (C : D.SCC) : C.finset.card ≤ (∑ x ∈ C.finset, (intraOutNeighbors D x).card) + 1 := by
  by_cases hsub : (C.finset : Set V).Subsingleton
  · have hle : C.finset.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ hsub ha hb
    omega
  · rw [Set.not_subsingleton_iff] at hsub
    obtain ⟨u, hu, v, hv, hne⟩ := hsub
    have hsum : C.finset.card ≤ ∑ x ∈ C.finset, (intraOutNeighbors D x).card := by
      simpa using Finset.sum_le_sum fun x hx ↦
        one_le_card_intraOutNeighbors_of_exists_ne hu hv hne hx
    omega

private theorem card_finset_lt_sum_intraOutNeighbors_add_one_of_exists_ne [Fintype V]
    {D : Digraph V} {C : D.SCC} {u v : V} (hu : u ∈ C.finset) (hv : v ∈ C.finset) (hne : u ≠ v) :
    C.finset.card < (∑ x ∈ C.finset, (intraOutNeighbors D x).card) + 1 := by
  have hsum : C.finset.card ≤ ∑ x ∈ C.finset, (intraOutNeighbors D x).card := by
    simpa using Finset.sum_le_sum fun x hx ↦
      one_le_card_intraOutNeighbors_of_exists_ne hu hv hne hx
  omega

/-- For every finite digraph `D`, `Fintype.card V ≤ (intraSCCArcs D).card + Fintype.card D.SCC`. -/
theorem card_vertices_le_card_intraSCCArcs_add_card_scc [Fintype V] (D : Digraph V) :
    Fintype.card V ≤ (intraSCCArcs D).card + Fintype.card D.SCC := by
  calc
    Fintype.card V = ∑ C : D.SCC, C.finset.card := (Digraph.SCC.sum_card_finset (D := D)).symm
    _ ≤ ∑ C : D.SCC, ((∑ x ∈ C.finset, (intraOutNeighbors D x).card) + 1) :=
      Finset.sum_le_sum fun C _ ↦ card_finset_le_sum_intraOutNeighbors_add_one D C
    _ = (intraSCCArcs D).card + Fintype.card D.SCC := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
        sum_scc_sum_intraOutNeighbors_eq_card_intraSCCArcs]

/-- If `D.loopless` is not acyclic, then `1 ≤ sccCycleComplexity D`. -/
theorem one_le_sccCycleComplexity_of_not_isAcyclic_loopless [Fintype V] {D : Digraph V}
    (h : ¬ D.loopless.IsAcyclic) : 1 ≤ sccCycleComplexity D := by
  rw [Digraph.isAcyclic_iff] at h; push Not at h
  obtain ⟨u, huu⟩ := h; obtain ⟨v, huv, hvu⟩ := TransGen.head'_iff.mp huu
  have hEq : D.toSCC u = D.toSCC v :=
    Digraph.toSCC_eq_iff.mpr ⟨.single huv.1, reflTransGen_loopless_iff.mp hvu⟩
  let C₀ : D.SCC := D.toSCC u
  have huC : u ∈ C₀.finset := Digraph.SCC.mem_finset.mpr rfl
  have hvC : v ∈ C₀.finset := Digraph.SCC.mem_finset.mpr hEq.symm
  have hlt : Fintype.card V < (intraSCCArcs D).card + Fintype.card D.SCC := by
    calc
      Fintype.card V = ∑ C : D.SCC, C.finset.card := (Digraph.SCC.sum_card_finset (D := D)).symm
      _ < ∑ C : D.SCC, ((∑ x ∈ C.finset, (intraOutNeighbors D x).card) + 1) :=
        Finset.sum_lt_sum (fun C _ ↦ card_finset_le_sum_intraOutNeighbors_add_one D C)
          ⟨C₀, Finset.mem_univ C₀,
            card_finset_lt_sum_intraOutNeighbors_add_one_of_exists_ne huC hvC huv.2⟩
      _ = (intraSCCArcs D).card + Fintype.card D.SCC := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
          sum_scc_sum_intraOutNeighbors_eq_card_intraSCCArcs]
  rw [sccCycleComplexity]; omega

/-- The SCC cyclomatic complexity `sccCycleComplexity D` vanishes iff `D.loopless` is acyclic. -/
theorem sccCycleComplexity_eq_zero_iff_isAcyclic [Fintype V] {D : Digraph V} :
    sccCycleComplexity D = 0 ↔ D.loopless.IsAcyclic := by
  refine ⟨fun h ↦ ?_, sccCycleComplexity_eq_zero_of_isAcyclic_loopless⟩
  by_contra hnot; have hpos := one_le_sccCycleComplexity_of_not_isAcyclic_loopless hnot; omega

/-- The SCC cyclomatic complexity satisfies `1 ≤ sccCycleComplexity D` iff `D.loopless` is not
acyclic. -/
theorem one_le_sccCycleComplexity_iff_not_isAcyclic [Fintype V] {D : Digraph V} :
    1 ≤ sccCycleComplexity D ↔ ¬ D.loopless.IsAcyclic := by
  rw [← sccCycleComplexity_eq_zero_iff_isAcyclic]; omega

/-- When every loopless arc of `D` connects vertices in the same strongly connected component
(i.e. `D.loopless` has no inter-SCC condensation arcs), `tarjanCycleComplexity D` and
`sccCycleComplexity D` coincide. -/
theorem tarjanCycleComplexity_eq_sccCycleComplexity_of_forall_adj_toSCC_eq [Fintype V]
    {D : Digraph V} (hintra : ∀ ⦃u v : V⦄, D.loopless.Adj u v → D.toSCC u = D.toSCC v) :
    tarjanCycleComplexity D = sccCycleComplexity D := by
  classical
  have harcs : (intraSCCArcs D).card = D.loopless.arcCount := by
    rw [D.loopless.arcCount_eq_card_filter]; congr 1; ext ⟨u, v⟩
    simp only [mem_intraSCCArcs, Finset.mem_filter, Finset.mem_univ, true_and,
      and_iff_left_iff_imp]; exact fun h ↦ hintra h
  have hinact_inj : ∀ u ∈ Finset.univ \ activeVertices D, ∀ v ∈ Finset.univ \ activeVertices D,
      D.toSCC u = D.toSCC v → u = v := by
    intro u hu v _ hEq
    have hu_not : ¬ isActiveVertex D u := (Finset.mem_sdiff.mp hu).2 ∘ mem_activeVertices.mpr
    have hreach : ReflTransGen D.loopless.Adj u v :=
      reflTransGen_loopless_iff.mpr (Digraph.toSCC_eq_iff.mp hEq).1
    rcases reflTransGen_iff_eq_or_transGen.mp hreach with rfl | htr
    · rfl
    · obtain ⟨w, huw, -⟩ := TransGen.head'_iff.mp htr; exact (hu_not (Or.inl ⟨w, huw⟩)).elim
  have himg_compl :
      (Finset.univ \ activeVertices D).image D.toSCC = Finset.univ \ activeSCCs D := by
    ext C
    simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_activeVertices,
      mem_activeSCCs, not_exists, not_and]
    constructor
    · rintro ⟨u, hu_not, rfl⟩ v hv_act hEq
      rcases hv_act with ⟨w, hvw⟩ | ⟨w, hwv⟩
      · have hu_reach_v : ReflTransGen D.loopless.Adj u v :=
          reflTransGen_loopless_iff.mpr (Digraph.toSCC_eq_iff.mp hEq.symm).1
        rcases reflTransGen_iff_eq_or_transGen.mp hu_reach_v with rfl | htr
        · exact hu_not (Or.inl ⟨w, hvw⟩)
        · obtain ⟨z, huz, -⟩ := TransGen.head'_iff.mp htr; exact hu_not (Or.inl ⟨z, huz⟩)
      · have hwu : ReflTransGen D.loopless.Adj v u :=
          reflTransGen_loopless_iff.mpr (Digraph.toSCC_eq_iff.mp hEq).1
        obtain ⟨z, _, hzu⟩ := TransGen.tail'_iff.mp (TransGen.head' hwv hwu)
        exact hu_not (Or.inr ⟨z, hzu⟩)
    · intro hnot; obtain ⟨u, rfl⟩ := D.toSCC_surjective C; exact ⟨u, fun hu ↦ hnot u hu rfl, rfl⟩
  have hcard_inact : (Finset.univ \ activeVertices D).card = (Finset.univ \ activeSCCs D).card := by
    rw [← himg_compl]
    exact (Finset.card_image_of_injOn fun u hu v hv hEq ↦ hinact_inj u hu v hv hEq).symm
  have hsub_v : (Finset.univ \ activeVertices D).card = Fintype.card V - (activeVertices D).card :=
    by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have hsub_c : (Finset.univ \ activeSCCs D).card = Fintype.card D.SCC - (activeSCCs D).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have hv_le : (activeVertices D).card ≤ Fintype.card V := Finset.card_le_univ _
  have hc_le : (activeSCCs D).card ≤ Fintype.card D.SCC := Finset.card_le_univ _
  have hle_total := card_vertices_le_card_intraSCCArcs_add_card_scc D
  rw [tarjanCycleComplexity, tarjanBettiInt, sccCycleComplexity, ← harcs]; omega

/-- When all vertices of `D` are active and `D` consists of a single strongly connected component
(`Fintype.card D.SCC = 1`), `tarjanCycleComplexity D` and `sccCycleComplexity D` both equal
`D.loopless.arcCount + 1 - Fintype.card V`. -/
theorem tarjanCycleComplexity_eq_sccCycleComplexity_of_single_active_scc [Fintype V]
    {D : Digraph V} (hscc : Fintype.card D.SCC = 1) :
    tarjanCycleComplexity D = sccCycleComplexity D ∧
      sccCycleComplexity D = D.loopless.arcCount + 1 - Fintype.card V := by
  classical
  have hsub : Subsingleton D.SCC := Fintype.card_le_one_iff_subsingleton.mp hscc.le
  have hintra : ∀ ⦃u v : V⦄, D.loopless.Adj u v → D.toSCC u = D.toSCC v :=
    fun _ _ _ ↦ Subsingleton.elim _ _
  have harcs : (intraSCCArcs D).card = D.loopless.arcCount := by
    rw [D.loopless.arcCount_eq_card_filter]; congr 1; ext ⟨u, v⟩
    simp only [mem_intraSCCArcs, Finset.mem_filter, Finset.mem_univ, true_and,
      and_iff_left_iff_imp]; exact fun h ↦ hintra h
  refine ⟨tarjanCycleComplexity_eq_sccCycleComplexity_of_forall_adj_toSCC_eq hintra, ?_⟩
  rw [sccCycleComplexity, harcs, hscc]

/-- The 2-vertex directed acyclic graph on `Fin 2` with a single directed arc `0 → 1`. -/
def singleArcDAGFinTwo : Digraph (Fin 2) where Adj u v := u = 0 ∧ v = 1

lemma singleArcDAGFinTwo_def : singleArcDAGFinTwo = ⟨fun u v : Fin 2 ↦ u = 0 ∧ v = 1⟩ := rfl

@[simp, grind =] theorem singleArcDAGFinTwo_adj (u v : Fin 2) :
    singleArcDAGFinTwo.Adj u v ↔ u = 0 ∧ v = 1 := .rfl

/-- `singleArcDAGFinTwo` is loopless. -/
theorem isLoopless_singleArcDAGFinTwo : singleArcDAGFinTwo.IsLoopless := by
  rintro v ⟨rfl, h⟩; exact Fin.zero_ne_one h

@[simp] theorem loopless_singleArcDAGFinTwo :
    singleArcDAGFinTwo.loopless = singleArcDAGFinTwo :=
  Digraph.isLoopless_iff_loopless_eq.mp isLoopless_singleArcDAGFinTwo

/-- `singleArcDAGFinTwo` is a directed acyclic graph (DAG). -/
theorem isAcyclic_singleArcDAGFinTwo : singleArcDAGFinTwo.IsAcyclic := by
  rw [Digraph.isAcyclic_iff_exists_linearOrder]
  refine ⟨inferInstance, ?_⟩; rintro u v ⟨rfl, rfl⟩; decide

/-- The SCC cyclomatic complexity of `singleArcDAGFinTwo` is `0`. -/
theorem sccCycleComplexity_singleArcDAGFinTwo : sccCycleComplexity singleArcDAGFinTwo = 0 :=
  sccCycleComplexity_eq_zero_of_isAcyclic isAcyclic_singleArcDAGFinTwo

/-- The unfiltered formula `tarjanCycleComplexity` assigns `1` (rather than `0`) to the 1-arc DAG
`singleArcDAGFinTwo`. -/
theorem tarjanCycleComplexity_singleArcDAGFinTwo :
    tarjanCycleComplexity singleArcDAGFinTwo = 1 := by
  classical
  have harc : singleArcDAGFinTwo.arcCount = 1 := by
    rw [singleArcDAGFinTwo.arcCount_eq_card_filter]
    have hset :
        (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ singleArcDAGFinTwo.Adj p.1 p.2) = {(0, 1)} := by
      ext ⟨u, v⟩; simp [singleArcDAGFinTwo_adj]
    rw [hset, Finset.card_singleton]
  have hact : activeVertices singleArcDAGFinTwo = Finset.univ := by
    ext v
    simp only [mem_activeVertices, isActiveVertex_iff, loopless_singleArcDAGFinTwo,
      singleArcDAGFinTwo_adj, Finset.mem_univ, iff_true]
    fin_cases v
    · exact Or.inl ⟨1, rfl, rfl⟩
    · exact Or.inr ⟨0, rfl, rfl⟩
  have hcard_act : (activeVertices singleArcDAGFinTwo).card = 2 := by
    rw [hact, Finset.card_univ, Fintype.card_fin]
  have hinj : Injective singleArcDAGFinTwo.toSCC :=
    (bijective_toSCC_of_isAcyclic_loopless
      (by simpa [loopless_singleArcDAGFinTwo] using isAcyclic_singleArcDAGFinTwo)).1
  have hcard_scc : (activeSCCs singleArcDAGFinTwo).card = 2 := by
    change ((activeVertices singleArcDAGFinTwo).image singleArcDAGFinTwo.toSCC).card = 2
    rw [Finset.card_image_of_injective _ hinj, hcard_act]
  simp [tarjanCycleComplexity, tarjanBettiInt, harc, hcard_act, hcard_scc]

/-- **Counterexample to the unfiltered edge count in Listings 4 and 5**: the 2-vertex 1-arc DAG
`singleArcDAGFinTwo` is loopless and acyclic with `sccCycleComplexity singleArcDAGFinTwo = 0`,
whereas `tarjanCycleComplexity singleArcDAGFinTwo = 1`. -/
theorem singleArcDAG_erratum_counterexample :
    singleArcDAGFinTwo.IsLoopless ∧ singleArcDAGFinTwo.IsAcyclic ∧
      sccCycleComplexity singleArcDAGFinTwo = 0 ∧
      tarjanCycleComplexity singleArcDAGFinTwo = 1 :=
  ⟨isLoopless_singleArcDAGFinTwo, isAcyclic_singleArcDAGFinTwo,
    sccCycleComplexity_singleArcDAGFinTwo, tarjanCycleComplexity_singleArcDAGFinTwo⟩

end CycleComplexity

/-! ### Section 2: Eigenvalues, Spectral Radius `ρ(R)`, and the `S`-Measure -/

section SpectralRadiusAndSMeasure

variable {V : Type*}

/-- Complexification of a real matrix `R : Matrix V V ℝ` via `algebraMap ℝ ℂ`. -/
noncomputable def complexifyMatrix (R : Matrix V V ℝ) : Matrix V V ℂ := R.map (algebraMap ℝ ℂ)

lemma complexifyMatrix_def (R : Matrix V V ℝ) : complexifyMatrix R = R.map (algebraMap ℝ ℂ) := rfl

@[simp, grind =] theorem complexifyMatrix_apply (R : Matrix V V ℝ) (i j : V) :
    complexifyMatrix R i j = (R i j : ℂ) := rfl

/-- A complex number `μ : ℂ` is a complex eigenvalue of `R : Matrix V V ℝ` if there exists a
nonzero complex vector `v : V → ℂ` such that `(complexifyMatrix R).mulVec v = μ • v`. -/
def IsComplexEigenvalue [Fintype V] (R : Matrix V V ℝ) (μ : ℂ) : Prop :=
  ∃ v : V → ℂ, v ≠ 0 ∧ (complexifyMatrix R).mulVec v = μ • v

lemma isComplexEigenvalue_def [Fintype V] (R : Matrix V V ℝ) (μ : ℂ) :
    IsComplexEigenvalue R μ = (∃ v : V → ℂ, v ≠ 0 ∧ (complexifyMatrix R).mulVec v = μ • v) := rfl

/-- A real number `μ : ℝ` is a real eigenvalue of `R : Matrix V V ℝ` if there exists a nonzero
real vector `v : V → ℝ` such that `R.mulVec v = μ • v`. -/
def IsRealEigenvalue [Fintype V] (R : Matrix V V ℝ) (μ : ℝ) : Prop :=
  ∃ v : V → ℝ, v ≠ 0 ∧ R.mulVec v = μ • v

lemma isRealEigenvalue_def [Fintype V] (R : Matrix V V ℝ) (μ : ℝ) :
    IsRealEigenvalue R μ = (∃ v : V → ℝ, v ≠ 0 ∧ R.mulVec v = μ • v) := rfl

/-- Every real eigenvalue `μ : ℝ` of `R` is a complex eigenvalue `(μ : ℂ)` of `R`. -/
theorem IsRealEigenvalue.isComplexEigenvalue [Fintype V] {R : Matrix V V ℝ} {μ : ℝ}
    (h : IsRealEigenvalue R μ) : IsComplexEigenvalue R (μ : ℂ) := by
  rcases h with ⟨v, hv, hmul⟩
  refine ⟨fun i ↦ (v i : ℂ), ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact Function.ne_iff.mpr ⟨i, Complex.ofReal_ne_zero.mpr hi⟩
  · ext i; have hi := congrFun hmul i
    simp only [Matrix.mulVec, dotProduct, complexifyMatrix_apply, Pi.smul_apply,
      smul_eq_mul] at hi ⊢; exact_mod_cast hi

/-- Weighted Gershgorin/Perron row-sum bound for any complex eigenvalue `μ` of `R`: if
`∀ i, 0 < w i` and `∀ i, ∑ j, |R i j| * w j ≤ M * w i`, then `‖μ‖ ≤ M`. -/
theorem norm_le_of_isComplexEigenvalue_of_weighted_row_sum [Fintype V] {R : Matrix V V ℝ} {μ : ℂ}
    (hμ : IsComplexEigenvalue R μ) {w : V → ℝ} (hw : ∀ i, 0 < w i) {M : ℝ}
    (hrow : ∀ i, ∑ j : V, |R i j| * w j ≤ M * w i) : ‖μ‖ ≤ M := by
  rcases hμ with ⟨v, hv, hmul⟩
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hv
  obtain ⟨i₀, -, hi₀_max⟩ :=
    Finset.exists_max_image Finset.univ (fun i : V ↦ ‖v i‖ / w i) ⟨i₁, Finset.mem_univ i₁⟩
  have hvi₀_pos : 0 < ‖v i₀‖ := by
    have hpos₁ : 0 < ‖v i₁‖ / w i₁ := div_pos (norm_pos_iff.mpr hi₁) (hw i₁)
    have hpos₀ : 0 < ‖v i₀‖ / w i₀ := lt_of_lt_of_le hpos₁ (hi₀_max i₁ (Finset.mem_univ i₁))
    exact (div_pos_iff_of_pos_right (hw i₀)).mp hpos₀
  have hv_le : ∀ j : V, ‖v j‖ ≤ (‖v i₀‖ / w i₀) * w j := fun j ↦
    (div_le_iff₀ (hw j)).mp (hi₀_max j (Finset.mem_univ j))
  have hEq : ∑ j : V, (R i₀ j : ℂ) * v j = μ * v i₀ := congrFun hmul i₀
  have hnorm : ‖μ‖ * ‖v i₀‖ ≤ M * ‖v i₀‖ := by
    calc
      ‖μ‖ * ‖v i₀‖ = ‖∑ j : V, (R i₀ j : ℂ) * v j‖ := by rw [← norm_mul, ← hEq]
      _ ≤ ∑ j : V, ‖(R i₀ j : ℂ) * v j‖ := norm_sum_le _ _
      _ = ∑ j : V, |R i₀ j| * ‖v j‖ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ j : V, |R i₀ j| * ((‖v i₀‖ / w i₀) * w j) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hv_le j) (abs_nonneg _)
      _ = (‖v i₀‖ / w i₀) * ∑ j : V, |R i₀ j| * w j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ (‖v i₀‖ / w i₀) * (M * w i₀) :=
        mul_le_mul_of_nonneg_left (hrow i₀) (div_nonneg (norm_nonneg _) (hw i₀).le)
      _ = M * ‖v i₀‖ := by have hw₀ : w i₀ ≠ 0 := (hw i₀).ne'; field_simp
  exact le_of_mul_le_mul_right hnorm hvi₀_pos

/-- The set of moduli of complex eigenvalues of `R`, augmented with `0` so that it is always
nonempty. -/
def eigenvalueModuli [Fintype V] (R : Matrix V V ℝ) : Set ℝ :=
  insert 0 {r : ℝ | ∃ μ : ℂ, IsComplexEigenvalue R μ ∧ r = ‖μ‖}

lemma eigenvalueModuli_def [Fintype V] (R : Matrix V V ℝ) :
    eigenvalueModuli R = insert 0 {r : ℝ | ∃ μ : ℂ, IsComplexEigenvalue R μ ∧ r = ‖μ‖} := rfl

theorem zero_mem_eigenvalueModuli [Fintype V] (R : Matrix V V ℝ) :
    (0 : ℝ) ∈ eigenvalueModuli R := Set.mem_insert 0 _

theorem eigenvalueModuli_nonempty [Fintype V] (R : Matrix V V ℝ) :
    (eigenvalueModuli R).Nonempty := ⟨0, zero_mem_eigenvalueModuli R⟩

/-- `eigenvalueModuli R` is bounded above by the total `ℓ¹` entry sum `∑ i, ∑ j, |R i j|`. -/
theorem bddAbove_eigenvalueModuli [Fintype V] (R : Matrix V V ℝ) :
    BddAbove (eigenvalueModuli R) := by
  refine ⟨∑ i : V, ∑ j : V, |R i j|, ?_⟩
  rintro r (rfl | ⟨μ, hμ, rfl⟩)
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  · refine norm_le_of_isComplexEigenvalue_of_weighted_row_sum hμ (w := fun _ ↦ 1)
      (fun _ ↦ zero_lt_one) (fun i ↦ ?_)
    simp only [mul_one]
    exact Finset.single_le_sum
      (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (R i' j)) (Finset.mem_univ i)

/-- The spectral radius `ρ(R)` of a square real matrix `R : Matrix V V ℝ`, defined as the supremum
of `eigenvalueModuli R`. -/
noncomputable def spectralRadius [Fintype V] (R : Matrix V V ℝ) : ℝ := sSup (eigenvalueModuli R)

lemma spectralRadius_def [Fintype V] (R : Matrix V V ℝ) :
    spectralRadius R = sSup (eigenvalueModuli R) := rfl

/-- The spectral radius of any matrix `R` is nonnegative. -/
theorem spectralRadius_nonneg [Fintype V] (R : Matrix V V ℝ) : 0 ≤ spectralRadius R :=
  le_csSup (bddAbove_eigenvalueModuli R) (zero_mem_eigenvalueModuli R)

/-- Every complex eigenvalue `μ` of `R` satisfies `‖μ‖ ≤ spectralRadius R`. -/
theorem norm_le_spectralRadius_of_isComplexEigenvalue [Fintype V] {R : Matrix V V ℝ} {μ : ℂ}
    (h : IsComplexEigenvalue R μ) : ‖μ‖ ≤ spectralRadius R :=
  le_csSup (bddAbove_eigenvalueModuli R) (Set.mem_insert_of_mem 0 ⟨μ, h, rfl⟩)

/-- Every real eigenvalue `μ` of `R` satisfies `|μ| ≤ spectralRadius R`. -/
theorem abs_le_spectralRadius_of_isRealEigenvalue [Fintype V] {R : Matrix V V ℝ} {μ : ℝ}
    (h : IsRealEigenvalue R μ) : |μ| ≤ spectralRadius R := by
  simpa [Complex.norm_real] using
    norm_le_spectralRadius_of_isComplexEigenvalue h.isComplexEigenvalue

/-- Upper bound criterion for `spectralRadius R`: if `0 ≤ M` and every complex eigenvalue `μ` of
`R` satisfies `‖μ‖ ≤ M`, then `spectralRadius R ≤ M`. -/
theorem spectralRadius_le_of_forall_isComplexEigenvalue [Fintype V] {R : Matrix V V ℝ} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ μ : ℂ, IsComplexEigenvalue R μ → ‖μ‖ ≤ M) : spectralRadius R ≤ M := by
  refine csSup_le (eigenvalueModuli_nonempty R) ?_
  rintro r (rfl | ⟨μ, hμ, rfl⟩)
  · exact hM
  · exact h μ hμ

/-- Weighted row-sum upper bound on `spectralRadius R`. -/
theorem spectralRadius_le_of_weighted_row_sum [Fintype V] {R : Matrix V V ℝ} {w : V → ℝ}
    (hw : ∀ i, 0 < w i) {M : ℝ} (hM : 0 ≤ M)
    (hrow : ∀ i, ∑ j : V, |R i j| * w j ≤ M * w i) : spectralRadius R ≤ M :=
  spectralRadius_le_of_forall_isComplexEigenvalue hM fun _ hμ ↦
    norm_le_of_isComplexEigenvalue_of_weighted_row_sum hμ hw hrow

/-- Unweighted row-sum upper bound on `spectralRadius R`: if `0 ≤ M` and `∀ i, ∑ j, |R i j| ≤ M`,
then `spectralRadius R ≤ M`. -/
theorem spectralRadius_le_of_row_sum [Fintype V] {R : Matrix V V ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hrow : ∀ i, ∑ j : V, |R i j| ≤ M) : spectralRadius R ≤ M :=
  spectralRadius_le_of_weighted_row_sum (w := fun _ ↦ 1) (fun _ ↦ zero_lt_one) hM
    (fun i ↦ by simpa using hrow i)

/-- The spectral radius of the zero matrix is `0`. -/
@[simp] theorem spectralRadius_zero [Fintype V] : spectralRadius (0 : Matrix V V ℝ) = 0 :=
  le_antisymm (spectralRadius_le_of_row_sum le_rfl fun _ ↦ by simp) (spectralRadius_nonneg 0)

private theorem isComplexEigenvalue_smul [Fintype V] {R : Matrix V V ℝ} {μ : ℂ} (c : ℝ)
    (h : IsComplexEigenvalue R μ) : IsComplexEigenvalue (c • R) ((c : ℂ) * μ) := by
  rcases h with ⟨v, hv, hmul⟩
  refine ⟨v, hv, ?_⟩; ext i
  have hi := congrFun hmul i
  simp only [Matrix.mulVec, dotProduct, complexifyMatrix_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, Pi.smul_apply] at hi ⊢
  calc
    ∑ j : V, (c : ℂ) * (R i j : ℂ) * v j = (c : ℂ) * ∑ j : V, (R i j : ℂ) * v j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (c : ℂ) * μ * v i := by rw [hi]; ring

/-- Scalar homogeneity of the spectral radius: `spectralRadius (c • R) = |c| * spectralRadius R`. -/
theorem spectralRadius_smul [Fintype V] (c : ℝ) (R : Matrix V V ℝ) :
    spectralRadius (c • R) = |c| * spectralRadius R := by
  by_cases hc : c = 0
  · subst hc; simp
  · apply le_antisymm
    · refine spectralRadius_le_of_forall_isComplexEigenvalue
        (mul_nonneg (abs_nonneg c) (spectralRadius_nonneg R)) fun ν hν ↦ ?_
      have hμ : IsComplexEigenvalue R (((c⁻¹ : ℝ) : ℂ) * ν) := by
        have h1 := isComplexEigenvalue_smul c⁻¹ hν
        rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h1
      have hle := norm_le_spectralRadius_of_isComplexEigenvalue hμ
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv] at hle
      exact (inv_mul_le_iff₀ (abs_pos.mpr hc)).mp hle
    · have hpos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hpos]
      refine spectralRadius_le_of_forall_isComplexEigenvalue
        (div_nonneg (spectralRadius_nonneg _) hpos.le) fun μ hμ ↦ ?_
      have hle := norm_le_spectralRadius_of_isComplexEigenvalue (isComplexEigenvalue_smul c hμ)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hle
      exact (le_div_iff₀' hpos).mpr hle

/-- The scalar `S`-measure formula `S(ρ, C) = log(max(ρ, 1)) * C`. -/
noncomputable def sMeasureVal (ρ : ℝ) (C : ℕ) : ℝ := Real.log (max ρ 1) * (C : ℝ)

lemma sMeasureVal_def (ρ : ℝ) (C : ℕ) : sMeasureVal ρ C = Real.log (max ρ 1) * (C : ℝ) := rfl

/-- The `S`-measure of a reentry operator `R : Matrix V V ℝ` using the SCC cyclomatic complexity
`sccCycleComplexity (nonzeroDigraph R)`. -/
noncomputable def sMeasureOfOp [Fintype V] (R : Matrix V V ℝ) : ℝ :=
  sMeasureVal (spectralRadius R) (sccCycleComplexity (nonzeroDigraph R))

lemma sMeasureOfOp_def [Fintype V] (R : Matrix V V ℝ) :
    sMeasureOfOp R = sMeasureVal (spectralRadius R) (sccCycleComplexity (nonzeroDigraph R)) := rfl

/-- The `S`-measure of a reentry operator `R : Matrix V V ℝ` using the unfiltered reference
formula `tarjanCycleComplexity (nonzeroDigraph R)`. -/
noncomputable def sMeasureTarjanOfOp [Fintype V] (R : Matrix V V ℝ) : ℝ :=
  sMeasureVal (spectralRadius R) (tarjanCycleComplexity (nonzeroDigraph R))

lemma sMeasureTarjanOfOp_def [Fintype V] (R : Matrix V V ℝ) :
    sMeasureTarjanOfOp R =
      sMeasureVal (spectralRadius R) (tarjanCycleComplexity (nonzeroDigraph R)) := rfl

/-- Positivity of the `S`-measure in the presence of a supercritical loop (`1 < rho` and
`1 ≤ C`). -/
theorem s_pos (rho : ℝ) (C : ℕ) (hrho : 1 < rho) (hC : 1 ≤ C) :
    0 < Real.log (max rho 1) * (C : ℝ) := by
  have h1 : max rho 1 = rho := max_eq_left (le_of_lt hrho)
  have h2 : 0 < Real.log (max rho 1) := by rw [h1]; exact Real.log_pos hrho
  have h3 : (0 : ℝ) < (C : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hC
  exact mul_pos h2 h3

/-- The `S`-measure value `sMeasureVal ρ C` is always nonnegative. -/
theorem sMeasureVal_nonneg (ρ : ℝ) (C : ℕ) : 0 ≤ sMeasureVal ρ C :=
  mul_nonneg (Real.log_nonneg (le_max_right ρ 1)) (Nat.cast_nonneg C)

/-- `sMeasureVal ρ C` is strictly positive iff `1 < ρ` and `1 ≤ C`. -/
theorem sMeasureVal_pos_iff {ρ : ℝ} {C : ℕ} : 0 < sMeasureVal ρ C ↔ 1 < ρ ∧ 1 ≤ C := by
  refine ⟨fun h ↦ ?_, fun ⟨hrho, hC⟩ ↦ s_pos ρ C hrho hC⟩
  rw [sMeasureVal] at h
  have hlog_nonneg : 0 ≤ Real.log (max ρ 1) := Real.log_nonneg (le_max_right ρ 1)
  have hC_nonneg : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
  have hlog_pos : 0 < Real.log (max ρ 1) := by
    by_contra hle
    rw [le_antisymm (not_lt.mp hle) hlog_nonneg, zero_mul] at h; exact lt_irrefl 0 h
  have hC_pos : (0 : ℝ) < (C : ℝ) := by
    by_contra hle
    rw [le_antisymm (not_lt.mp hle) hC_nonneg, mul_zero] at h; exact lt_irrefl 0 h
  have hmax : 1 < max ρ 1 := (Real.log_pos_iff (by positivity)).mp hlog_pos
  have hrho : 1 < ρ := by
    by_contra hle; rw [max_eq_right (not_lt.mp hle)] at hmax; exact lt_irrefl 1 hmax
  exact ⟨hrho, Nat.succ_le_of_lt (Nat.cast_pos.mp hC_pos)⟩

/-- `sMeasureVal ρ C` vanishes iff `ρ ≤ 1` or `C = 0`. -/
theorem sMeasureVal_eq_zero_iff {ρ : ℝ} {C : ℕ} : sMeasureVal ρ C = 0 ↔ ρ ≤ 1 ∨ C = 0 := by
  have h0 : sMeasureVal ρ C = 0 ↔ ¬ (0 < sMeasureVal ρ C) :=
    ⟨fun h ↦ by linarith, fun h ↦ le_antisymm (not_lt.mp h) (sMeasureVal_nonneg ρ C)⟩
  rw [h0, sMeasureVal_pos_iff, not_and_or, not_lt, not_le, Nat.lt_one_iff]

/-- The operator `S`-measure `sMeasureOfOp R` is always nonnegative. -/
theorem sMeasureOfOp_nonneg [Fintype V] (R : Matrix V V ℝ) : 0 ≤ sMeasureOfOp R :=
  sMeasureVal_nonneg _ _

/-- If `nonzeroDigraph R` is acyclic (feedforward/DAG topology), then `sMeasureOfOp R = 0`. -/
theorem sMeasureOfOp_eq_zero_of_isAcyclic [Fintype V] {R : Matrix V V ℝ}
    (h : (nonzeroDigraph R).IsAcyclic) : sMeasureOfOp R = 0 := by
  simp [sMeasureOfOp, sMeasureVal, sccCycleComplexity_eq_zero_of_isAcyclic h]

end SpectralRadiusAndSMeasure

/-! ### Section 3: Coupled `D ↔ I` Reentry Architecture and Core Dynamical Theorems -/

section ReentryArchitectureTheorems

/-- A coupled `D ↔ I` reentry neural architecture with intending subsystem dimension `nD`,
intentional content subsystem dimension `nI`, fixed architectural desire vector
`desireVec : Fin nD → ℝ`, and coupling weight matrices `wDI : Matrix (Fin nI) (Fin nD) ℝ` and
`wID : Matrix (Fin nD) (Fin nI) ℝ`. -/
structure ReentryArchitecture (nD nI : ℕ) where
  /-- The immutable architectural desire vector `d ∈ ℝ^{n_D}`. -/
  desireVec : Fin nD → ℝ
  /-- Coupling weight matrix `W_{DI} ∈ ℝ^{n_I × n_D}` from subsystem `D` to subsystem `I`. -/
  wDI : Matrix (Fin nI) (Fin nD) ℝ
  /-- Coupling weight matrix `W_{ID} ∈ ℝ^{n_D × n_I}` from subsystem `I` to subsystem `D`. -/
  wID : Matrix (Fin nD) (Fin nI) ℝ

namespace ReentryArchitecture

variable {nD nI : ℕ}

/-- The reentry operator `R = W_{DI} · W_{ID} ∈ ℝ^{n_I × n_I}` on subsystem `I`. -/
def reentryOp (A : ReentryArchitecture nD nI) : Matrix (Fin nI) (Fin nI) ℝ := A.wDI * A.wID

lemma reentryOp_def (A : ReentryArchitecture nD nI) : A.reentryOp = A.wDI * A.wID := rfl

/-- The dual reentry operator `W_{ID} · W_{DI} ∈ ℝ^{n_D × n_D}` on subsystem `D`. -/
def dualReentryOp (A : ReentryArchitecture nD nI) : Matrix (Fin nD) (Fin nD) ℝ := A.wID * A.wDI

lemma dualReentryOp_def (A : ReentryArchitecture nD nI) : A.dualReentryOp = A.wID * A.wDI := rfl

/-- The directed cycle complexity `C(R) = sccCycleComplexity (nonzeroDigraph A.reentryOp)`. -/
noncomputable def cycleComplexity (A : ReentryArchitecture nD nI) : ℕ :=
  sccCycleComplexity (nonzeroDigraph A.reentryOp)

lemma cycleComplexity_def (A : ReentryArchitecture nD nI) :
    A.cycleComplexity = sccCycleComplexity (nonzeroDigraph A.reentryOp) := rfl

/-- The spectral loop gain `ρ(R) = spectralRadius A.reentryOp`. -/
noncomputable def loopGain (A : ReentryArchitecture nD nI) : ℝ := spectralRadius A.reentryOp

lemma loopGain_def (A : ReentryArchitecture nD nI) : A.loopGain = spectralRadius A.reentryOp := rfl

/-- The subjecthood `S`-measure `S = log(max(ρ(R), 1)) · C(R)` of the architecture `A`. -/
noncomputable def sMeasure (A : ReentryArchitecture nD nI) : ℝ := sMeasureOfOp A.reentryOp

lemma sMeasure_def (A : ReentryArchitecture nD nI) : A.sMeasure = sMeasureOfOp A.reentryOp := rfl

/-- The bipartite block coupling matrix `W = [[0, W_{ID}], [W_{DI}, 0]]` on `Fin nD ⊕ Fin nI`. -/
def blockCouplingMatrix (A : ReentryArchitecture nD nI) :
    Matrix (Fin nD ⊕ Fin nI) (Fin nD ⊕ Fin nI) ℝ := Matrix.fromBlocks 0 A.wID A.wDI 0

lemma blockCouplingMatrix_def (A : ReentryArchitecture nD nI) :
    A.blockCouplingMatrix = Matrix.fromBlocks 0 A.wID A.wDI 0 := rfl

/-- Squaring the bipartite block coupling matrix `W = [[0, W_{ID}], [W_{DI}, 0]]` yields the
block-diagonal single-matrix reentry operator `W² = [[W_{ID} W_{DI}, 0], [0, W_{DI} W_{ID}]]`,
reconciling the coupled `W_{DI} W_{ID}` definition with the `W @ W` implementation. -/
theorem blockCouplingMatrix_sq (A : ReentryArchitecture nD nI) :
    A.blockCouplingMatrix ^ 2 = Matrix.fromBlocks A.dualReentryOp 0 0 A.reentryOp := by
  rw [sq, blockCouplingMatrix, Matrix.fromBlocks_multiply]; simp [dualReentryOp, reentryOp]

/-- Nonnegativity of `A.reentryOp` entries when `A.wDI` and `A.wID` have nonnegative entries. -/
theorem reentryOp_nonneg (A : ReentryArchitecture nD nI)
    (hDI : ∀ i k, 0 ≤ A.wDI i k) (hID : ∀ k j, 0 ≤ A.wID k j) (i j : Fin nI) :
    0 ≤ A.reentryOp i j := by
  rw [reentryOp, Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hDI i k) (hID k j)

end ReentryArchitecture

/-- Powers of a square real matrix with nonnegative entries have nonnegative entries. -/
theorem matrix_pow_nonneg {V : Type*} [Fintype V] [DecidableEq V] {R : Matrix V V ℝ}
    (hR : ∀ i j, 0 ≤ R i j) (k : ℕ) (i j : V) : 0 ≤ (R ^ k) i j := by
  induction k generalizing i j with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> positivity
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (ih i w) (hR w j)

/-- For any square real matrix `R` with nonnegative entries, every directed walk `p` from `u` to `v`
in `nonzeroDigraph R` witnesses a strictly positive entry `0 < (R ^ p.length) u v`. -/
theorem matrix_pow_pos_of_arrowWalk_nonzeroDigraph {V : Type*} [Fintype V] [DecidableEq V]
    {R : Matrix V V ℝ} (hR : ∀ i j, 0 ≤ R i j) {u v : V}
    (p : TauCeti.ArrowWalk (nonzeroDigraph R).AdjHom u v) :
    0 < (R ^ (TauCeti.ArrowWalk.length (Q := (nonzeroDigraph R).AdjHom) p)) u v := by
  let _ : Quiver V := ⟨(nonzeroDigraph R).AdjHom⟩
  induction p with
  | nil => change 0 < (R ^ 0) u u; rw [pow_zero, Matrix.one_apply_eq]; exact zero_lt_one
  | @cons w z q e ih =>
    change 0 < (R ^ (q.length + 1)) u z
    rw [pow_succ, Matrix.mul_apply]
    have h_abs : 0 < |R w z| := e.down.1
    have hwz : 0 < R w z := by rwa [abs_of_nonneg (hR w z)] at h_abs
    exact lt_of_lt_of_le (mul_pos ih hwz)
      (Finset.single_le_sum (fun x _ ↦ mul_nonneg (matrix_pow_nonneg hR q.length u x) (hR x z))
        (Finset.mem_univ w))

/-- **Self-model emergence**: if a reentry architecture `A` has a closed reentry loop
(`1 ≤ A.cycleComplexity`) and nonnegative coupling matrices `A.wDI`, `A.wID`, then there exist a
state coordinate `i₀ : Fin nI` and a positive loop period `L ≥ 1` such that
`0 < (A.reentryOp ^ L) i₀ i₀`, every nonnegative state vector `x : Fin nI → ℝ` satisfies the lower
bound `(A.reentryOp ^ L) i₀ i₀ * x i₀ ≤ ((A.reentryOp ^ L).mulVec x) i₀`, and `x i₀` is uniquely
decoded from the `L`-step reentry return `((A.reentryOp ^ L).mulVec x) i₀`. -/
theorem ReentryArchitecture.exists_selfModel_return_pos {nD nI : ℕ}
    (A : ReentryArchitecture nD nI) (hC : 1 ≤ A.cycleComplexity)
    (hDI : ∀ i k, 0 ≤ A.wDI i k) (hID : ∀ k j, 0 ≤ A.wID k j) :
    ∃ (i₀ : Fin nI) (L : ℕ),
      1 ≤ L ∧ 0 < (A.reentryOp ^ L) i₀ i₀ ∧
      (∀ x : Fin nI → ℝ, (∀ j, 0 ≤ x j) →
        (A.reentryOp ^ L) i₀ i₀ * x i₀ ≤ ((A.reentryOp ^ L).mulVec x) i₀) ∧
      (∀ x : Fin nI → ℝ,
        (((A.reentryOp ^ L).mulVec x) i₀ -
          ∑ j ∈ Finset.univ.erase i₀, (A.reentryOp ^ L) i₀ j * x j) /
            (A.reentryOp ^ L) i₀ i₀ = x i₀) := by
  let _ : Quiver (Fin nI) := ⟨(nonzeroDigraph A.reentryOp).AdjHom⟩
  have hnot_acyc : ¬ (nonzeroDigraph A.reentryOp).IsAcyclic := by
    have h := (one_le_sccCycleComplexity_iff_not_isAcyclic (D := nonzeroDigraph A.reentryOp)).mp hC
    rwa [loopless_nonzeroDigraph] at h
  rw [Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero] at hnot_acyc; push Not at hnot_acyc
  obtain ⟨i₀, p, hp_ne⟩ := hnot_acyc
  have hR_nonneg : ∀ i j, 0 ≤ A.reentryOp i j := A.reentryOp_nonneg hDI hID
  have hdiag_pos : 0 < (A.reentryOp ^ p.length) i₀ i₀ :=
    matrix_pow_pos_of_arrowWalk_nonzeroDigraph hR_nonneg p
  refine ⟨i₀, p.length, Nat.one_le_iff_ne_zero.mpr hp_ne, hdiag_pos, ?_, ?_⟩
  · intro x hx
    change (A.reentryOp ^ p.length) i₀ i₀ * x i₀ ≤
      ∑ j : Fin nI, (A.reentryOp ^ p.length) i₀ j * x j
    exact Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (matrix_pow_nonneg hR_nonneg p.length i₀ j) (hx j))
      (Finset.mem_univ i₀)
  · intro x
    have hsplit :
        ((A.reentryOp ^ p.length).mulVec x) i₀ =
          (A.reentryOp ^ p.length) i₀ i₀ * x i₀ +
            ∑ j ∈ Finset.univ.erase i₀, (A.reentryOp ^ p.length) i₀ j * x j := by
      change (∑ j : Fin nI, (A.reentryOp ^ p.length) i₀ j * x j) = _
      exact (Finset.add_sum_erase Finset.univ
        (fun j ↦ (A.reentryOp ^ p.length) i₀ j * x j) (Finset.mem_univ i₀)).symm
    rw [hsplit, add_sub_cancel_right, mul_div_cancel_left₀ (x i₀) hdiag_pos.ne']

/-- The `S`-measure variation `ΔS = S_act - S₀` induced by a candidate action. -/
def deltaS (S₀ S_act : ℝ) : ℝ := S_act - S₀

lemma deltaS_def (S₀ S_act : ℝ) : deltaS S₀ S_act = S_act - S₀ := rfl

/-- Goal attainment `‖d‖₂² · S` of a desire vector `d : Fin nD → ℝ` at loop measure `S : ℝ`. -/
def goalAttainment {nD : ℕ} (d : Fin nD → ℝ) (S : ℝ) : ℝ := (∑ k : Fin nD, (d k) ^ 2) * S

lemma goalAttainment_def {nD : ℕ} (d : Fin nD → ℝ) (S : ℝ) :
    goalAttainment d S = (∑ k : Fin nD, (d k) ^ 2) * S := rfl

/-- Any nonzero desire vector `d : Fin nD → ℝ` has strictly positive squared Euclidean norm. -/
theorem desireNormSq_pos_of_ne_zero {nD : ℕ} {d : Fin nD → ℝ} (hd : d ≠ 0) :
    0 < ∑ k : Fin nD, (d k) ^ 2 := by
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hd
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hk₀)
    (Finset.single_le_sum (fun k _ ↦ sq_nonneg (d k)) (Finset.mem_univ k₀))

/-- **Instrumental self-preservation**: for any reentry architecture `A` with nonzero desire vector
`A.desireVec ≠ 0`, any loop-preserving action (`0 ≤ deltaS A.sMeasure S_safe`) strictly dominates
any loop-weakening action (`deltaS A.sMeasure S_harm < 0`) in both `deltaS` and
`goalAttainment A.desireVec`. -/
theorem ReentryArchitecture.selfPreserving_dominates_loopWeakening {nD nI : ℕ}
    (A : ReentryArchitecture nD nI) (hd : A.desireVec ≠ 0) {S_safe S_harm : ℝ}
    (hsafe : 0 ≤ deltaS A.sMeasure S_safe) (hharm : deltaS A.sMeasure S_harm < 0) :
    deltaS A.sMeasure S_harm < deltaS A.sMeasure S_safe ∧
      goalAttainment A.desireVec S_harm < goalAttainment A.desireVec A.sMeasure ∧
      goalAttainment A.desireVec S_harm < goalAttainment A.desireVec S_safe := by
  have hnorm : 0 < ∑ k : Fin nD, (A.desireVec k) ^ 2 := desireNormSq_pos_of_ne_zero hd
  have hlt_base : S_harm < A.sMeasure := sub_neg.mp hharm
  have hle_safe : A.sMeasure ≤ S_safe := sub_nonneg.mp hsafe
  refine ⟨lt_of_lt_of_le hharm hsafe, mul_lt_mul_of_pos_left hlt_base hnorm,
    mul_lt_mul_of_pos_left (lt_of_lt_of_le hlt_base hle_safe) hnorm⟩

/-- The `t`-step constant state feedback trajectory `x(t) = (A.reentryOp ^ t) x₀` of a reentry
architecture `A` starting from initial state `x₀ : Fin nI → ℝ`. -/
def feedbackTrajectory {nD nI : ℕ} (A : ReentryArchitecture nD nI) (x₀ : Fin nI → ℝ) (t : ℕ) :
    Fin nI → ℝ := (A.reentryOp ^ t).mulVec x₀

lemma feedbackTrajectory_def {nD nI : ℕ} (A : ReentryArchitecture nD nI)
    (x₀ : Fin nI → ℝ) (t : ℕ) : feedbackTrajectory A x₀ t = (A.reentryOp ^ t).mulVec x₀ := rfl

/-- Iterated matrix-vector multiplication on an eigenvector `R.mulVec v = μ • v` satisfies
`(R ^ t).mulVec v = (μ ^ t) • v` for all `t : ℕ`. -/
theorem mulVec_pow_of_mulVec_eq_smul {V : Type*} [Fintype V] [DecidableEq V]
    {R : Matrix V V ℝ} {v : V → ℝ} {μ : ℝ} (hv : R.mulVec v = μ • v) (t : ℕ) :
    (R ^ t).mulVec v = (μ ^ t) • v := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, pow_succ]

/-- **Unprogrammed goal-directed behavior**: any reentry architecture `A` with
(i) `1 ≤ A.cycleComplexity`, (ii) constant state feedback `feedbackTrajectory A`,
(iii) nonzero desire vector `A.desireVec ≠ 0`, and (iv) supercritical loop gain `1 < A.loopGain`
satisfies `0 < A.sMeasure`, `0 < goalAttainment A.desireVec A.sMeasure`, and strictly amplifies
every supercritical eigenmode `v` (`1 < |μ|`) at every positive step `t ≥ 1`. -/
theorem ReentryArchitecture.unprogrammed_goalDirected_behaviour {nD nI : ℕ}
    (A : ReentryArchitecture nD nI) (hC : 1 ≤ A.cycleComplexity)
    (hd : A.desireVec ≠ 0) (hrho : 1 < A.loopGain) :
    0 < A.sMeasure ∧ 0 < goalAttainment A.desireVec A.sMeasure ∧
      ∀ (v : Fin nI → ℝ) (μ : ℝ),
        v ≠ 0 → A.reentryOp.mulVec v = μ • v → 1 < |μ| →
        ∀ t : ℕ, 1 ≤ t →
          feedbackTrajectory A v t = (μ ^ t) • v ∧
            ∑ i : Fin nI, (v i) ^ 2 < ∑ i : Fin nI, (feedbackTrajectory A v t i) ^ 2 := by
  have hS : 0 < A.sMeasure := s_pos A.loopGain A.cycleComplexity hrho hC
  have hgoal : 0 < goalAttainment A.desireVec A.sMeasure :=
    mul_pos (desireNormSq_pos_of_ne_zero hd) hS
  refine ⟨hS, hgoal, fun v μ hv hmul hμ t ht ↦ ?_⟩
  have htraj : feedbackTrajectory A v t = (μ ^ t) • v := mulVec_pow_of_mulVec_eq_smul hmul t
  refine ⟨htraj, ?_⟩; rw [htraj]
  have hsum_eq :
      ∑ i : Fin nI, (((μ ^ t) • v) i) ^ 2 = (μ ^ t) ^ 2 * ∑ i : Fin nI, (v i) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hsum_eq]
  have hv_pos : 0 < ∑ i : Fin nI, (v i) ^ 2 := desireNormSq_pos_of_ne_zero hv
  have hpow_gt : 1 < |μ| ^ t := one_lt_pow₀ hμ (Nat.one_le_iff_ne_zero.mp ht)
  have hsq_gt : 1 < (μ ^ t) ^ 2 := by
    have habs : 1 < |μ ^ t| := by rwa [abs_pow]
    have hsq : (1 : ℝ) ^ 2 < |μ ^ t| ^ 2 := sq_lt_sq.mpr (by rwa [abs_one, abs_abs])
    simpa [sq_abs] using hsq
  simpa using mul_lt_mul_of_pos_right hsq_gt hv_pos

/-- Enlarging a reentry operator `R₁` by block-diagonal extension `Matrix.fromBlocks R₁ 0 0 B`
never decreases the spectral radius: `spectralRadius R₁ ≤ spectralRadius (fromBlocks R₁ 0 0 B)`. -/
theorem spectralRadius_le_fromBlocks_left {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (R₁ : Matrix V₁ V₁ ℝ) (B : Matrix V₂ V₂ ℝ) :
    spectralRadius R₁ ≤ spectralRadius (Matrix.fromBlocks R₁ 0 0 B) := by
  refine spectralRadius_le_of_forall_isComplexEigenvalue (spectralRadius_nonneg _) fun μ hμ ↦ ?_
  rcases hμ with ⟨v, hv, hmul⟩
  have hμ_ext : IsComplexEigenvalue (Matrix.fromBlocks R₁ 0 0 B) μ := by
    refine ⟨Sum.elim v 0, ?_, ?_⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      exact Function.ne_iff.mpr ⟨Sum.inl i, hi⟩
    · ext (i | k)
      · have hi := congrFun hmul i
        simp only [Matrix.mulVec, dotProduct, complexifyMatrix_apply, Pi.smul_apply,
          smul_eq_mul] at hi ⊢
        rw [Fintype.sum_sum_type]; simp [hi]
      · simp only [Matrix.mulVec, dotProduct, complexifyMatrix_apply, Pi.smul_apply, smul_eq_mul,
          Sum.elim_inr, Pi.zero_apply, mul_zero]
        rw [Fintype.sum_sum_type]; simp
  exact norm_le_spectralRadius_of_isComplexEigenvalue hμ_ext

/-- Enlarging a reentry operator `R₁` with `1 ≤ sccCycleComplexity (nonzeroDigraph R₁)` by
block-diagonal extension `Matrix.fromBlocks R₁ 0 0 B` preserves positive cycle complexity:
`1 ≤ sccCycleComplexity (nonzeroDigraph (Matrix.fromBlocks R₁ 0 0 B))`. -/
theorem sccCycleComplexity_pos_fromBlocks_left {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {R₁ : Matrix V₁ V₁ ℝ} (B : Matrix V₂ V₂ ℝ)
    (hC : 1 ≤ sccCycleComplexity (nonzeroDigraph R₁)) :
    1 ≤ sccCycleComplexity (nonzeroDigraph (Matrix.fromBlocks R₁ 0 0 B)) := by
  rw [one_le_sccCycleComplexity_iff_not_isAcyclic, loopless_nonzeroDigraph] at hC ⊢
  intro hacyc; apply hC; rw [Digraph.isAcyclic_iff] at hacyc ⊢
  have hlift :
      ∀ {u v : V₁}, TransGen (nonzeroDigraph R₁).Adj u v →
        TransGen (nonzeroDigraph (Matrix.fromBlocks R₁ 0 0 B)).Adj (Sum.inl u) (Sum.inl v) := by
    intro u v htr
    induction htr with
    | single hadj => exact .single ⟨hadj.1, fun h ↦ hadj.2 (Sum.inl.inj h)⟩
    | tail _ hadj ih => exact ih.tail ⟨hadj.1, fun h ↦ hadj.2 (Sum.inl.inj h)⟩
  exact fun u huu ↦ hacyc (Sum.inl u) (hlift huu)

/-- **Scaling invariance of the `S`-measure**:
1. For any family of reentry operators `G : ∀ n : ℕ, Matrix (W n) (W n) ℝ` preserving a closed
   loop (`∀ n, 1 ≤ sccCycleComplexity (nonzeroDigraph (G n))`) and spectral gain
   (`∀ n, spectralRadius (G 0) ≤ spectralRadius (G n)`) with `1 < spectralRadius (G 0)`, every
   member `G n` satisfies `Real.log (spectralRadius (G 0)) ≤ sMeasureOfOp (G n)` and
   `0 < sMeasureOfOp (G n)`.
2. For any feedforward (acyclic) family (`∀ n, (nonzeroDigraph (G n)).IsAcyclic`),
   `sMeasureOfOp (G n) = 0` at every scale `n`. -/
theorem scaling_invariance {W : ℕ → Type*} [∀ n, Fintype (W n)]
    (G : ∀ n : ℕ, Matrix (W n) (W n) ℝ) :
    ((∀ n, 1 ≤ sccCycleComplexity (nonzeroDigraph (G n))) →
      (∀ n, spectralRadius (G 0) ≤ spectralRadius (G n)) →
      1 < spectralRadius (G 0) →
      ∀ n : ℕ,
        Real.log (spectralRadius (G 0)) ≤ sMeasureOfOp (G n) ∧ 0 < sMeasureOfOp (G n)) ∧
    ((∀ n, (nonzeroDigraph (G n)).IsAcyclic) →
      ∀ n : ℕ, sMeasureOfOp (G n) = 0) := by
  refine ⟨fun hC hrho h0 n ↦ ?_, fun hacyc n ↦ sMeasureOfOp_eq_zero_of_isAcyclic (hacyc n)⟩
  have hrho_n : 1 < spectralRadius (G n) := lt_of_lt_of_le h0 (hrho n)
  have hpos : 0 < sMeasureOfOp (G n) :=
    s_pos (spectralRadius (G n)) (sccCycleComplexity (nonzeroDigraph (G n))) hrho_n (hC n)
  have hlog_le :
      Real.log (spectralRadius (G 0)) ≤ Real.log (max (spectralRadius (G n)) 1) := by
    rw [max_eq_left hrho_n.le]; exact Real.log_le_log (lt_trans zero_lt_one h0) (hrho n)
  have hlog_pos : 0 < Real.log (max (spectralRadius (G n)) 1) := by
    rw [max_eq_left hrho_n.le]; exact Real.log_pos hrho_n
  have hC_ge_one : (1 : ℝ) ≤ (sccCycleComplexity (nonzeroDigraph (G n)) : ℝ) := by
    exact_mod_cast hC n
  have hbound : Real.log (spectralRadius (G 0)) ≤ sMeasureOfOp (G n) := by
    calc
      Real.log (spectralRadius (G 0)) ≤ Real.log (max (spectralRadius (G n)) 1) * 1 := by linarith
      _ ≤ Real.log (max (spectralRadius (G n)) 1) *
            (sccCycleComplexity (nonzeroDigraph (G n)) : ℝ) :=
        mul_le_mul_of_nonneg_left hC_ge_one hlog_pos.le
  exact ⟨hbound, hpos⟩

/-- Concrete 2-state reentry architecture witness `twoCycleReentryArch : ReentryArchitecture 2 2`
with desire vector `![1, 0]`, `wDI = ![![0, 2], ![2, 0]]`, and `wID = 1`, whose reentry operator
is the off-diagonal 2-cycle `![![0, 2], ![2, 0]]` with `C(R) = 1` and `ρ(R) = 2 > 1`. -/
def twoCycleReentryArch : ReentryArchitecture 2 2 where
  desireVec := ![1, 0]
  wDI := Matrix.of ![![0, 2], ![2, 0]]
  wID := 1

theorem twoCycleReentryArch_reentryOp :
    twoCycleReentryArch.reentryOp = Matrix.of ![![0, 2], ![2, 0]] := by
  simp [ReentryArchitecture.reentryOp, twoCycleReentryArch]

/-- Non-vacuity witness: `twoCycleReentryArch` jointly satisfies all hypotheses of the self-model,
self-preservation, unprogrammed behavior, and scaling theorems (`1 ≤ cycleComplexity`,
`1 < loopGain`, `0 < sMeasure`, `desireVec ≠ 0`, and nonnegative coupling weights). -/
theorem twoCycleReentryArch_nonvacuity :
    1 ≤ twoCycleReentryArch.cycleComplexity ∧
      1 < twoCycleReentryArch.loopGain ∧
      0 < twoCycleReentryArch.sMeasure ∧
      twoCycleReentryArch.desireVec ≠ 0 := by
  have hC : 1 ≤ twoCycleReentryArch.cycleComplexity := by
    rw [ReentryArchitecture.cycleComplexity,
      one_le_sccCycleComplexity_iff_not_isAcyclic, loopless_nonzeroDigraph,
      Digraph.isAcyclic_iff]
    push Not; refine ⟨0, ?_⟩
    have h01 : (nonzeroDigraph twoCycleReentryArch.reentryOp).Adj 0 1 := by
      rw [twoCycleReentryArch_reentryOp, nonzeroDigraph_adj]; refine ⟨by norm_num, by decide⟩
    have h10 : (nonzeroDigraph twoCycleReentryArch.reentryOp).Adj 1 0 := by
      rw [twoCycleReentryArch_reentryOp, nonzeroDigraph_adj]; refine ⟨by norm_num, by decide⟩
    exact (TransGen.single h01).tail h10
  have heig : IsRealEigenvalue twoCycleReentryArch.reentryOp 2 := by
    refine ⟨![1, 1], Function.ne_iff.mpr ⟨0, one_ne_zero⟩, ?_⟩
    ext i; rw [twoCycleReentryArch_reentryOp]
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hrho : 1 < twoCycleReentryArch.loopGain := by
    have hle := abs_le_spectralRadius_of_isRealEigenvalue heig
    rw [abs_of_pos two_pos] at hle; exact lt_of_lt_of_le one_lt_two hle
  have hd : twoCycleReentryArch.desireVec ≠ 0 := Function.ne_iff.mpr ⟨0, one_ne_zero⟩
  exact ⟨hC, hrho, s_pos _ _ hrho hC, hd⟩

end ReentryArchitectureTheorems

/-! ### Section 4: Integrated Information Bridge (`S > 0 ⟹ Φ_{χ²} > 0`) -/

section IntegratedInformationBridge

/-- A joint probability distribution on `V × V` for a finite vertex type `V`. -/
structure JointDist (V : Type*) [Fintype V] where
  /-- Joint probability mass `P(i, j)` at `(i, j) ∈ V × V`. -/
  prob : V → V → ℝ
  /-- Nonnegativity of all joint probabilities. -/
  prob_nonneg : ∀ i j, 0 ≤ prob i j
  /-- Normalization of the joint distribution over `V × V`. -/
  sum_prob_eq_one : ∑ i : V, ∑ j : V, prob i j = 1

namespace JointDist

variable {V : Type*} [Fintype V]

/-- The row marginal `P_row(i) = ∑ j, P(i, j)` of a joint distribution `P : JointDist V`. -/
def rowMarginal (P : JointDist V) (i : V) : ℝ := ∑ j : V, P.prob i j

lemma rowMarginal_def (P : JointDist V) (i : V) : P.rowMarginal i = ∑ j : V, P.prob i j := rfl

/-- The column marginal `P_col(j) = ∑ i, P(i, j)` of a joint distribution `P : JointDist V`. -/
def colMarginal (P : JointDist V) (j : V) : ℝ := ∑ i : V, P.prob i j

lemma colMarginal_def (P : JointDist V) (j : V) : P.colMarginal j = ∑ i : V, P.prob i j := rfl

/-- The Pearson `χ²` integrated-information divergence of `P : JointDist V` from the product of its
row and column marginals. -/
noncomputable def chiSq (P : JointDist V) : ℝ :=
  ∑ i : V, ∑ j : V,
    if P.rowMarginal i * P.colMarginal j = 0 then 0
    else (P.prob i j - P.rowMarginal i * P.colMarginal j) ^ 2 /
      (P.rowMarginal i * P.colMarginal j)

lemma chiSq_def (P : JointDist V) :
    P.chiSq = ∑ i : V, ∑ j : V,
      if P.rowMarginal i * P.colMarginal j = 0 then 0
      else (P.prob i j - P.rowMarginal i * P.colMarginal j) ^ 2 /
        (P.rowMarginal i * P.colMarginal j) := rfl

theorem rowMarginal_nonneg (P : JointDist V) (i : V) : 0 ≤ P.rowMarginal i :=
  Finset.sum_nonneg fun j _ ↦ P.prob_nonneg i j

theorem colMarginal_nonneg (P : JointDist V) (j : V) : 0 ≤ P.colMarginal j :=
  Finset.sum_nonneg fun i _ ↦ P.prob_nonneg i j

theorem prob_le_rowMarginal (P : JointDist V) (i j : V) : P.prob i j ≤ P.rowMarginal i :=
  Finset.single_le_sum (fun k _ ↦ P.prob_nonneg i k) (Finset.mem_univ j)

theorem prob_le_colMarginal (P : JointDist V) (i j : V) : P.prob i j ≤ P.colMarginal j :=
  Finset.single_le_sum (fun k _ ↦ P.prob_nonneg k j) (Finset.mem_univ i)

theorem chiSq_nonneg (P : JointDist V) : 0 ≤ P.chiSq := by
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact div_nonneg (sq_nonneg _)
      (mul_nonneg (P.rowMarginal_nonneg i) (P.colMarginal_nonneg j))

end JointDist

/-- A weighted causal graph on a finite vertex type `V`, equipped with weight matrix
`weights : Matrix V V ℝ`. -/
structure CausalGraph (V : Type*) [Fintype V] where
  /-- The coupling weight matrix `W : Matrix V V ℝ`. -/
  weights : Matrix V V ℝ

variable {V : Type*} [Fintype V]

namespace CausalGraph

/-- The 2-step reentry operator `R = W · W` of a causal graph `G : CausalGraph V`. -/
def reentryOp (G : CausalGraph V) : Matrix V V ℝ := G.weights * G.weights

lemma reentryOp_def (G : CausalGraph V) : G.reentryOp = G.weights * G.weights := rfl

/-- The squared Frobenius norm `∑ i, ∑ j, (R i j)²` of the reentry operator `G.reentryOp`. -/
def frobeniusSq (G : CausalGraph V) : ℝ := ∑ i : V, ∑ j : V, (G.reentryOp i j) ^ 2

lemma frobeniusSq_def (G : CausalGraph V) :
    G.frobeniusSq = ∑ i : V, ∑ j : V, (G.reentryOp i j) ^ 2 := rfl

theorem frobeniusSq_nonneg (G : CausalGraph V) : 0 ≤ G.frobeniusSq :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (G.reentryOp i j)

/-- The joint probability distribution on `V × V` induced by normalizing the squared entries of
`G.reentryOp` by `G.frobeniusSq`. -/
noncomputable def inducedDist (G : CausalGraph V) (hZ : 0 < G.frobeniusSq) : JointDist V where
  prob i j := (G.reentryOp i j) ^ 2 / G.frobeniusSq
  prob_nonneg _ _ := div_nonneg (sq_nonneg _) hZ.le
  sum_prob_eq_one := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]; exact mul_inv_cancel₀ hZ.ne'

@[simp] theorem inducedDist_prob (G : CausalGraph V) (hZ : 0 < G.frobeniusSq) (i j : V) :
    (G.inducedDist hZ).prob i j = (G.reentryOp i j) ^ 2 / G.frobeniusSq := rfl

end CausalGraph

/-- **Reentry implies positive integrated information**: if a causal graph `G : CausalGraph V` has
a diagonal reentry operator `G.reentryOp` (`∀ i j, i ≠ j → G.reentryOp i j = 0`) with at least two
distinct active loop vertices `a1 ≠ a2` (`G.reentryOp a1 a1 ≠ 0` and `G.reentryOp a2 a2 ≠ 0`),
then the Pearson `χ²` integrated information of `G.inducedDist hZ` is strictly positive:
`0 < (G.inducedDist hZ).chiSq`. -/
theorem reentry_implies_positive_integrated_information
    (G : CausalGraph V) (hZ : 0 < G.frobeniusSq) (hDiag : ∀ i j, i ≠ j → G.reentryOp i j = 0)
    (a1 a2 : V) (hne : a1 ≠ a2) (h1 : G.reentryOp a1 a1 ≠ 0) (h2 : G.reentryOp a2 a2 ≠ 0) :
    0 < (G.inducedDist hZ).chiSq := by
  let P := G.inducedDist hZ
  have hp1 : 0 < P.prob a1 a1 := div_pos (sq_pos_of_ne_zero h1) hZ
  have hp2 : 0 < P.prob a2 a2 := div_pos (sq_pos_of_ne_zero h2) hZ
  have hrow1 : 0 < P.rowMarginal a1 := lt_of_lt_of_le hp1 (P.prob_le_rowMarginal a1 a1)
  have hcol2 : 0 < P.colMarginal a2 := lt_of_lt_of_le hp2 (P.prob_le_colMarginal a2 a2)
  have hprod : 0 < P.rowMarginal a1 * P.colMarginal a2 := mul_pos hrow1 hcol2
  have hp12 : P.prob a1 a2 = 0 := by
    change (G.reentryOp a1 a2) ^ 2 / G.frobeniusSq = 0; rw [hDiag a1 a2 hne]; simp
  let term : V → V → ℝ := fun i j ↦
    if P.rowMarginal i * P.colMarginal j = 0 then 0
    else (P.prob i j - P.rowMarginal i * P.colMarginal j) ^ 2 /
      (P.rowMarginal i * P.colMarginal j)
  have hterm_nonneg : ∀ i j : V, 0 ≤ term i j := fun i j ↦ by
    dsimp only [term]; split_ifs
    · exact le_rfl
    · exact div_nonneg (sq_nonneg _) (mul_nonneg (P.rowMarginal_nonneg i) (P.colMarginal_nonneg j))
  have hterm_pos : 0 < term a1 a2 := by
    dsimp only [term]; split_ifs with h
    · exact (hprod.ne' h).elim
    · rw [hp12]; exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hprod.ne)) hprod
  have hle_inner : term a1 a2 ≤ ∑ j : V, term a1 j :=
    Finset.single_le_sum (fun j _ ↦ hterm_nonneg a1 j) (Finset.mem_univ a2)
  have hle_outer : (∑ j : V, term a1 j) ≤ ∑ i : V, ∑ j : V, term i j :=
    Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nonneg i j)
      (Finset.mem_univ a1)
  exact lt_of_lt_of_le hterm_pos (le_trans hle_inner hle_outer)

/-- Concrete 2-vertex causal graph witness `twoCycleCausalGraph : CausalGraph (Fin 2)` with weight
matrix `W = ![![0, 2], ![2, 0]]`, whose 2-step reentry operator is `W² = ![![4, 0], ![0, 4]]`. -/
def twoCycleCausalGraph : CausalGraph (Fin 2) where weights := Matrix.of ![![0, 2], ![2, 0]]

theorem twoCycleCausalGraph_reentryOp_zero_zero : twoCycleCausalGraph.reentryOp 0 0 = 4 := by
  simp [CausalGraph.reentryOp, twoCycleCausalGraph, Matrix.mul_apply, Fin.sum_univ_two]; norm_num

theorem twoCycleCausalGraph_reentryOp_one_one : twoCycleCausalGraph.reentryOp 1 1 = 4 := by
  simp [CausalGraph.reentryOp, twoCycleCausalGraph, Matrix.mul_apply, Fin.sum_univ_two]; norm_num

theorem twoCycleCausalGraph_reentryOp_offDiag (i j : Fin 2) (hne : i ≠ j) :
    twoCycleCausalGraph.reentryOp i j = 0 := by
  fin_cases i <;> fin_cases j
  · exact (hne rfl).elim
  · simp [CausalGraph.reentryOp, twoCycleCausalGraph, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [CausalGraph.reentryOp, twoCycleCausalGraph, Matrix.mul_apply, Fin.sum_univ_two]
  · exact (hne rfl).elim

theorem twoCycleCausalGraph_frobeniusSq_pos : 0 < twoCycleCausalGraph.frobeniusSq := by
  have h00 : (0 : ℝ) < (twoCycleCausalGraph.reentryOp 0 0) ^ 2 := by
    rw [twoCycleCausalGraph_reentryOp_zero_zero]; norm_num
  have hle_inner : (twoCycleCausalGraph.reentryOp 0 0) ^ 2 ≤
      ∑ j : Fin 2, (twoCycleCausalGraph.reentryOp 0 j) ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ 0)
  have hle_outer : (∑ j : Fin 2, (twoCycleCausalGraph.reentryOp 0 j) ^ 2) ≤
      twoCycleCausalGraph.frobeniusSq :=
    Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Finset.mem_univ 0)
  exact lt_of_lt_of_le h00 (le_trans hle_inner hle_outer)

/-- Non-vacuity witness for `reentry_implies_positive_integrated_information`: the 2-cycle causal
graph `twoCycleCausalGraph` satisfies all hypotheses of
`reentry_implies_positive_integrated_information` and induces strictly positive Pearson `χ²`
integrated information. -/
theorem twoCycleCausalGraph_chiSq_pos :
    0 < (twoCycleCausalGraph.inducedDist twoCycleCausalGraph_frobeniusSq_pos).chiSq :=
  reentry_implies_positive_integrated_information
    twoCycleCausalGraph twoCycleCausalGraph_frobeniusSq_pos twoCycleCausalGraph_reentryOp_offDiag
    0 1 Fin.zero_ne_one
    (by rw [twoCycleCausalGraph_reentryOp_zero_zero]; norm_num)
    (by rw [twoCycleCausalGraph_reentryOp_one_one]; norm_num)

end IntegratedInformationBridge

end Papers.arxiv_2606_26406
