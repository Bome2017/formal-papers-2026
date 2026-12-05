module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Akansha, K. C. Sivakumar,
   "Affirmative Results on a Conjecture on the Column Space of the Adjacency Matrix",
   arXiv:2601.02746, https://arxiv.org/abs/2601.02746. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_02746/README.md. -/

public import Papers.arxiv_2601_02746.Defs
public import Mathlib.Combinatorics.SimpleGraph.Prod

import PaperLib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Preliminary Graph Examples: Core Non-Nut Prism and 7-Vertex Nut Graph

This module formalizes the two explicit example graphs from Section 2 (`sec:prel`, lines 125–193)
of Akansha–Sivakumar (`arXiv:2601.02746v1`), working inside `namespace Papers.arxiv_2601_02746`
under standard Lean axioms.

## Main declarations

- **Figure 1 (`fig:core`)**: `prismCoreEdges`, `prismCoreGraph`, `prismCoreGraph_iso_boxProd`,
  `prismCoreKerVec1`, `prismCoreKerVec2`, `prismCoreFullKerVec`, `prismCoreGraph_isCoreGraph`,
  `prismCoreGraph_adjNullity`, `prismCoreGraph_not_isNutGraph`,
  `prismCoreGraph_isCoreGraph_not_isNutGraph`.
- **Figure 2 (`fig:nut_construction`)**: `fig2BaseEdges`, `fig2BaseGraph`, `nutFig2`,
  `fig2BaseInv`, `isUnit_det_fig2BaseGraph`, `fig2BaseInv_quad`, `fig2BaseInv_colSum_full`,
  `nutFig2_isNutGraph`, `nutFig2KerVec`, `nutFig2KerVec_mulVec`,
  `nutFig2_det_eq_zero_and_adjugate_ne_zero`.

## Source correspondence

Corresponds to `arxivsub.tex` (`sec:prel`, lines 125–193):
- Figure 1 (`fig:core`, lines 126–155): `prismCoreGraph` (triangular prism `K_3 □ K_2`), proved to
  be a connected `3`-regular non-bipartite core graph of nullity `2` that is not a nut graph.
- Figure 2 (`fig:nut_construction`, lines 157–192): `fig2BaseGraph` and `nutFig2`, proved to be a
  `7`-vertex nut graph via Item 2(b) (`isNutGraph_addVertex_two_iff`) together with its explicit
  nowhere-zero kernel vector `nutFig2KerVec` and nowhere-zero adjugate.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_02746

open Matrix SimpleGraph

/-! ### 1. Figure 1 (`fig:core`): The 6-Vertex Triangular Prism Core Graph -/

/-- Edge set of the `6`-vertex triangular prism graph of Figure 1 (`fig:core`), with vertices
`0 = m_1, 1 = t_l, 2 = b_l, 3 = m_2, 4 = t_r, 5 = b_r`. -/
def prismCoreEdges : Finset (Sym2 (Fin 6)) :=
  {s(0, 1), s(0, 2), s(1, 2), s(3, 4), s(3, 5), s(4, 5), s(0, 3), s(1, 4), s(2, 5)}

/-- Definitional expansion of `prismCoreEdges`. -/
theorem prismCoreEdges_def :
    prismCoreEdges =
      {s(0, 1), s(0, 2), s(1, 2), s(3, 4), s(3, 5), s(4, 5), s(0, 3), s(1, 4), s(2, 5)} := by
  rfl

/-- The `6`-vertex triangular prism core graph of Figure 1 (`fig:core`), an example of a core
graph that is not a nut graph. -/
def prismCoreGraph : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet (prismCoreEdges : Set (Sym2 (Fin 6)))

/-- Definitional expansion of `prismCoreGraph`. -/
theorem prismCoreGraph_def :
    prismCoreGraph = SimpleGraph.fromEdgeSet (prismCoreEdges : Set (Sym2 (Fin 6))) := by
  rfl

/-- Adjacency characterization for `prismCoreGraph`. -/
@[simp]
theorem prismCoreGraph_adj (u v : Fin 6) :
    prismCoreGraph.Adj u v ↔ s(u, v) ∈ prismCoreEdges ∧ u ≠ v := by
  rw [prismCoreGraph_def, fromEdgeSet_adj]
  rfl

/-- Decidable adjacency instance on `prismCoreGraph`. -/
instance instDecidableRelPrismCoreGraphAdj : DecidableRel prismCoreGraph.Adj :=
  fun u v ↦ decidable_of_iff (s(u, v) ∈ prismCoreEdges ∧ u ≠ v) (prismCoreGraph_adj u v).symm

private def fin6EquivFin3ProdFin2 : Fin 6 ≃ Fin 3 × Fin 2 where
  toFun u := (⟨u.1 % 3, Nat.mod_lt _ (by decide)⟩, ⟨u.1 / 3, by omega⟩)
  invFun p := ⟨p.1.1 + 3 * p.2.1, by omega⟩
  left_inv u := by fin_cases u <;> rfl
  right_inv p := by
    rcases p with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> rfl

/-- `prismCoreGraph` is isomorphic to the triangular prism `K_3 □ K_2`. -/
def prismCoreGraph_iso_boxProd :
    prismCoreGraph ≃g (⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 2)) where
  toEquiv := fin6EquivFin3ProdFin2
  map_rel_iff' {u v} := by
    fin_cases u <;> fin_cases v <;>
      simp [prismCoreGraph_adj, prismCoreEdges_def, fin6EquivFin3ProdFin2, boxProd_adj]

/-- `prismCoreGraph` is connected. -/
theorem prismCoreGraph_connected : prismCoreGraph.Connected := by
  have h0 : ∀ v : Fin 6, prismCoreGraph.Reachable 0 v := by
    intro v
    fin_cases v
    · exact Reachable.refl 0
    · exact Adj.reachable (by decide : prismCoreGraph.Adj 0 1)
    · exact Adj.reachable (by decide : prismCoreGraph.Adj 0 2)
    · exact Adj.reachable (by decide : prismCoreGraph.Adj 0 3)
    · exact (Adj.reachable (by decide : prismCoreGraph.Adj 0 1)).trans
        (Adj.reachable (by decide : prismCoreGraph.Adj 1 4))
    · exact (Adj.reachable (by decide : prismCoreGraph.Adj 0 2)).trans
        (Adj.reachable (by decide : prismCoreGraph.Adj 2 5))
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

/-- `prismCoreGraph` is `3`-regular. -/
theorem prismCoreGraph_isRegularOfDegree : prismCoreGraph.IsRegularOfDegree 3 := by
  intro v
  rw [← card_neighborFinset_eq_degree]
  fin_cases v <;> decide

/-- `prismCoreGraph` is not bipartite (as it contains the triangle `0 - 1 - 2 - 0`). -/
theorem prismCoreGraph_not_isBipartite : ¬ prismCoreGraph.IsBipartite := by
  rintro ⟨c⟩
  have h01 : c 0 ≠ c 1 := c.valid (by decide : prismCoreGraph.Adj 0 1)
  have h12 : c 1 ≠ c 2 := c.valid (by decide : prismCoreGraph.Adj 1 2)
  have h20 : c 2 ≠ c 0 := c.valid (by decide : prismCoreGraph.Adj 2 0)
  have hc0 := (c 0).isLt
  have hc1 := (c 1).isLt
  have hc2 := (c 2).isLt
  omega

private lemma prismCoreGraph_adjMatrix_mulVec_rows (x : Fin 6 → ℝ) :
    (prismCoreGraph.adjMatrix ℝ *ᵥ x) 0 = x 1 + x 2 + x 3 ∧
      (prismCoreGraph.adjMatrix ℝ *ᵥ x) 1 = x 0 + x 2 + x 4 ∧
      (prismCoreGraph.adjMatrix ℝ *ᵥ x) 2 = x 0 + x 1 + x 5 ∧
      (prismCoreGraph.adjMatrix ℝ *ᵥ x) 3 = x 0 + x 4 + x 5 ∧
      (prismCoreGraph.adjMatrix ℝ *ᵥ x) 4 = x 1 + x 3 + x 5 ∧
      (prismCoreGraph.adjMatrix ℝ *ᵥ x) 5 = x 2 + x 3 + x 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [mulVec, dotProduct, Fin.sum_univ_six, adjMatrix_apply, prismCoreGraph_adj,
      prismCoreEdges_def]
    norm_num

/-- Characterization of the real adjacency kernel of `prismCoreGraph`. -/
theorem prismCoreGraph_adjMatrix_mulVec_eq_zero_iff (x : Fin 6 → ℝ) :
    prismCoreGraph.adjMatrix ℝ *ᵥ x = 0 ↔
      x 3 = x 0 ∧ x 4 = x 1 ∧ x 5 = x 2 ∧ x 0 + x 1 + x 2 = 0 := by
  obtain ⟨r0, r1, r2, r3, r4, r5⟩ := prismCoreGraph_adjMatrix_mulVec_rows x
  constructor
  · intro hx
    have h0 : (prismCoreGraph.adjMatrix ℝ *ᵥ x) 0 = 0 := congrFun hx 0
    have h1 : (prismCoreGraph.adjMatrix ℝ *ᵥ x) 1 = 0 := congrFun hx 1
    have h2 : (prismCoreGraph.adjMatrix ℝ *ᵥ x) 2 = 0 := congrFun hx 2
    have h3 : (prismCoreGraph.adjMatrix ℝ *ᵥ x) 3 = 0 := congrFun hx 3
    have h4 : (prismCoreGraph.adjMatrix ℝ *ᵥ x) 4 = 0 := congrFun hx 4
    have h5 : (prismCoreGraph.adjMatrix ℝ *ᵥ x) 5 = 0 := congrFun hx 5
    rw [r0] at h0
    rw [r1] at h1
    rw [r2] at h2
    rw [r3] at h3
    rw [r4] at h4
    rw [r5] at h5
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hx3, hx4, hx5, hsum⟩
    ext i
    fin_cases i
    · change (prismCoreGraph.adjMatrix ℝ *ᵥ x) 0 = 0; rw [r0, hx3]; linarith
    · change (prismCoreGraph.adjMatrix ℝ *ᵥ x) 1 = 0; rw [r1, hx4]; linarith
    · change (prismCoreGraph.adjMatrix ℝ *ᵥ x) 2 = 0; rw [r2, hx5]; linarith
    · change (prismCoreGraph.adjMatrix ℝ *ᵥ x) 3 = 0; rw [r3, hx4, hx5]; linarith
    · change (prismCoreGraph.adjMatrix ℝ *ᵥ x) 4 = 0; rw [r4, hx3, hx5]; linarith
    · change (prismCoreGraph.adjMatrix ℝ *ᵥ x) 5 = 0; rw [r5, hx3, hx4]; linarith

/-- First basis vector `(1, -1, 0, 1, -1, 0)` in `ker (prismCoreGraph.adjMatrix ℝ)`. -/
def prismCoreKerVec1 : Fin 6 → ℝ :=
  ![1, -1, 0, 1, -1, 0]

/-- Definitional expansion of `prismCoreKerVec1`. -/
theorem prismCoreKerVec1_def : prismCoreKerVec1 = ![1, -1, 0, 1, -1, 0] := by
  rfl

/-- Second basis vector `(1, 0, -1, 1, 0, -1)` in `ker (prismCoreGraph.adjMatrix ℝ)`. -/
def prismCoreKerVec2 : Fin 6 → ℝ :=
  ![1, 0, -1, 1, 0, -1]

/-- Definitional expansion of `prismCoreKerVec2`. -/
theorem prismCoreKerVec2_def : prismCoreKerVec2 = ![1, 0, -1, 1, 0, -1] := by
  rfl

/-- Nowhere-zero kernel vector `(2, -1, -1, 2, -1, -1)` in `ker (prismCoreGraph.adjMatrix ℝ)`. -/
def prismCoreFullKerVec : Fin 6 → ℝ :=
  ![2, -1, -1, 2, -1, -1]

/-- Definitional expansion of `prismCoreFullKerVec`. -/
theorem prismCoreFullKerVec_def : prismCoreFullKerVec = ![2, -1, -1, 2, -1, -1] := by
  rfl

/-- `prismCoreFullKerVec` equals `prismCoreKerVec1 + prismCoreKerVec2`. -/
theorem prismCoreFullKerVec_eq_add :
    prismCoreFullKerVec = prismCoreKerVec1 + prismCoreKerVec2 := by
  ext i
  fin_cases i <;> simp [prismCoreFullKerVec_def, prismCoreKerVec1_def, prismCoreKerVec2_def] <;>
    norm_num

/-- `prismCoreKerVec1` lies in the real adjacency kernel of `prismCoreGraph`. -/
theorem prismCoreKerVec1_mulVec : prismCoreGraph.adjMatrix ℝ *ᵥ prismCoreKerVec1 = 0 := by
  rw [prismCoreGraph_adjMatrix_mulVec_eq_zero_iff]
  simp [prismCoreKerVec1_def]

/-- `prismCoreKerVec2` lies in the real adjacency kernel of `prismCoreGraph`. -/
theorem prismCoreKerVec2_mulVec : prismCoreGraph.adjMatrix ℝ *ᵥ prismCoreKerVec2 = 0 := by
  rw [prismCoreGraph_adjMatrix_mulVec_eq_zero_iff]
  simp [prismCoreKerVec2_def]

/-- `prismCoreKerVec1` is nonzero and vanishes at vertex `2` (confirming directly that
`prismCoreGraph` is not a nut graph). -/
theorem prismCoreKerVec1_ne_zero_and_vanishes :
    prismCoreKerVec1 ≠ 0 ∧ prismCoreKerVec1 2 = 0 := by
  refine ⟨fun h0 ↦ ?_, by simp [prismCoreKerVec1_def]⟩
  have h := congrFun h0 0
  simp [prismCoreKerVec1_def] at h

/-- `prismCoreFullKerVec` lies in the real adjacency kernel of `prismCoreGraph`. -/
theorem prismCoreFullKerVec_mulVec : prismCoreGraph.adjMatrix ℝ *ᵥ prismCoreFullKerVec = 0 := by
  rw [prismCoreGraph_adjMatrix_mulVec_eq_zero_iff]
  simp [prismCoreFullKerVec_def]
  norm_num

/-- `prismCoreFullKerVec` is nowhere zero. -/
theorem prismCoreFullKerVec_isFull : IsFullVector prismCoreFullKerVec := by
  rw [isFullVector_iff]
  intro v
  fin_cases v <;> simp [prismCoreFullKerVec_def]

/-- `prismCoreGraph` is a core graph. -/
theorem prismCoreGraph_isCoreGraph : prismCoreGraph.IsCoreGraph := by
  rw [isCoreGraph_iff_exists_full_ker]
  exact ⟨inferInstance, prismCoreFullKerVec, prismCoreFullKerVec_mulVec,
    (isFullVector_iff prismCoreFullKerVec).mp prismCoreFullKerVec_isFull⟩

/-- `prismCoreGraph` has real adjacency nullity `2`. -/
theorem prismCoreGraph_adjNullity : prismCoreGraph.adjNullity = 2 := by
  rw [adjNullity_eq_finrank_ker]
  let e : LinearMap.ker (prismCoreGraph.adjMatrix ℝ).mulVecLin ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun ⟨x, _⟩ ↦ ![x 1, x 2]
      invFun := fun c ↦
        ⟨![-(c 0 + c 1), c 0, c 1, -(c 0 + c 1), c 0, c 1], by
          rw [LinearMap.mem_ker, mulVecLin_apply, prismCoreGraph_adjMatrix_mulVec_eq_zero_iff]
          simp⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rw [LinearMap.mem_ker, mulVecLin_apply, prismCoreGraph_adjMatrix_mulVec_eq_zero_iff] at hx
        rcases hx with ⟨hx3, hx4, hx5, hsum⟩
        apply Subtype.ext
        ext i
        fin_cases i
        · simp; linarith
        · simp
        · simp
        · simp; linarith
        · simp [hx4]
        · simp [hx5]
      right_inv := fun c ↦ by
        ext i
        fin_cases i <;> simp
      map_add' := fun x y ↦ by
        ext i
        fin_cases i <;> simp
      map_smul' := fun r x ↦ by
        ext i
        fin_cases i <;> simp }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- The real adjacency matrix of `prismCoreGraph` is singular (`det = 0`). -/
theorem prismCoreGraph_det_adjMatrix : (prismCoreGraph.adjMatrix ℝ).det = 0 := by
  have hpos : 0 < prismCoreGraph.adjNullity := by
    rw [prismCoreGraph_adjNullity]
    decide
  exact not_not.mp (isUnit_iff_ne_zero.not.mp ((adjNullity_pos_iff prismCoreGraph).mp hpos))

/-- Since `prismCoreGraph` has nullity `2`, the adjugate of its adjacency matrix is `0`. -/
theorem prismCoreGraph_adjugate_adjMatrix : (prismCoreGraph.adjMatrix ℝ).adjugate = 0 := by
  have hrk := prismCoreGraph.rank_adjMatrix_add_adjNullity
  rw [prismCoreGraph_adjNullity] at hrk
  exact Matrix.adjugate_eq_zero_of_rank_add_two_le hrk.le

/-- `prismCoreGraph` is not a nut graph (its nullity is `2`, and `prismCoreKerVec1` vanishes at
vertices `2` and `5`). -/
theorem prismCoreGraph_not_isNutGraph : ¬ prismCoreGraph.IsNutGraph := by
  intro hnut
  have hnull : prismCoreGraph.adjNullity = 1 := ((isNutGraph_iff prismCoreGraph).mp hnut).2.1
  rw [prismCoreGraph_adjNullity] at hnull
  omega

/-- **Figure 1 (`fig:core`)**: `prismCoreGraph` is a core graph that is not a nut graph. -/
theorem prismCoreGraph_isCoreGraph_not_isNutGraph :
    prismCoreGraph.IsCoreGraph ∧ ¬ prismCoreGraph.IsNutGraph :=
  ⟨prismCoreGraph_isCoreGraph, prismCoreGraph_not_isNutGraph⟩

/-- `prismCoreGraph` satisfies the ACK `{0, 1}` row-space property (its all-ones vector equals
the sum of rows `0` and `3`). -/
theorem prismCoreGraph_hasAckRowSpaceVec : prismCoreGraph.HasAckRowSpaceVec := by
  rw [hasAckRowSpaceVec_iff, ← adjRowSpace_eq_span_range]
  have hone : (fun _ : Fin 6 ↦ (1 : ℝ)) =
      prismCoreGraph.adjMatrix ℝ 0 + prismCoreGraph.adjMatrix ℝ 3 := by
    ext j
    fin_cases j <;>
      simp [adjMatrix_apply, prismCoreGraph_adj, prismCoreEdges_def]
  refine ⟨fun _ ↦ 1, fun h0 ↦ one_ne_zero (congrFun h0 0), fun _ ↦ Or.inr rfl, ?_, ?_⟩
  · rw [hone, adjRowSpace_eq_span_range]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨3, rfl⟩)
  · rintro ⟨u, hu⟩
    have huu := congrFun hu u
    simp [adjMatrix_apply] at huu

/-! ### 2. Figure 2 (`fig:nut_construction`): 7-Vertex Nut Graph via Two-Neighbor Adjunction -/

/-- Edge set of the `6`-vertex base graph of Figure 2 (`fig:nut_construction`), using `0`-indexed
vertices `0..5` corresponding to paper labels `1..6`. -/
def fig2BaseEdges : Finset (Sym2 (Fin 6)) :=
  {s(0, 1), s(0, 2), s(0, 3), s(0, 5), s(1, 4), s(2, 3)}

/-- Definitional expansion of `fig2BaseEdges`. -/
theorem fig2BaseEdges_def :
    fig2BaseEdges = {s(0, 1), s(0, 2), s(0, 3), s(0, 5), s(1, 4), s(2, 3)} := by
  rfl

/-- The `6`-vertex base graph `H` of Figure 2 (`fig:nut_construction`). -/
def fig2BaseGraph : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet (fig2BaseEdges : Set (Sym2 (Fin 6)))

/-- Definitional expansion of `fig2BaseGraph`. -/
theorem fig2BaseGraph_def :
    fig2BaseGraph = SimpleGraph.fromEdgeSet (fig2BaseEdges : Set (Sym2 (Fin 6))) := by
  rfl

/-- Adjacency characterization for `fig2BaseGraph`. -/
@[simp]
theorem fig2BaseGraph_adj (u v : Fin 6) :
    fig2BaseGraph.Adj u v ↔ s(u, v) ∈ fig2BaseEdges ∧ u ≠ v := by
  rw [fig2BaseGraph_def, fromEdgeSet_adj]
  rfl

/-- Decidable adjacency instance on `fig2BaseGraph`. -/
instance instDecidableRelFig2BaseGraphAdj : DecidableRel fig2BaseGraph.Adj :=
  fun u v ↦ decidable_of_iff (s(u, v) ∈ fig2BaseEdges ∧ u ≠ v) (fig2BaseGraph_adj u v).symm

/-- `fig2BaseGraph` is connected. -/
theorem fig2BaseGraph_connected : fig2BaseGraph.Connected := by
  have h0 : ∀ v : Fin 6, fig2BaseGraph.Reachable 0 v := by
    intro v
    fin_cases v
    · exact Reachable.refl 0
    · exact Adj.reachable (by decide : fig2BaseGraph.Adj 0 1)
    · exact Adj.reachable (by decide : fig2BaseGraph.Adj 0 2)
    · exact Adj.reachable (by decide : fig2BaseGraph.Adj 0 3)
    · exact (Adj.reachable (by decide : fig2BaseGraph.Adj 0 1)).trans
        (Adj.reachable (by decide : fig2BaseGraph.Adj 1 4))
    · exact Adj.reachable (by decide : fig2BaseGraph.Adj 0 5)
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

/-- The `7`-vertex nut graph of Figure 2 (`fig:nut_construction`), obtained by adjoining vertex
`none` (labeled `7`) to `fig2BaseGraph` adjacent to `4` (labeled `5`) and `5` (labeled `6`). -/
def nutFig2 : SimpleGraph (Option (Fin 6)) :=
  addVertex fig2BaseGraph {4, 5}

/-- Definitional expansion of `nutFig2`. -/
theorem nutFig2_def : nutFig2 = addVertex fig2BaseGraph {4, 5} := by
  rfl

/-- Adjacency characterization for `nutFig2`. -/
@[simp]
theorem nutFig2_adj_iff (a b : Option (Fin 6)) :
    nutFig2.Adj a b ↔ (addVertex fig2BaseGraph {4, 5}).Adj a b := by
  rw [nutFig2_def]

/-- Decidable adjacency instance on `nutFig2`. -/
instance instDecidableRelNutFig2Adj : DecidableRel nutFig2.Adj :=
  fun a b ↦ decidable_of_iff ((addVertex fig2BaseGraph {4, 5}).Adj a b) (nutFig2_adj_iff a b).symm

/-- Explicit inverse of `fig2BaseGraph.adjMatrix ℝ`. -/
def fig2BaseInv : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 5 => 1
    | 1, 4 => 1
    | 2, 3 => 1
    | 2, 5 => -1
    | 3, 2 => 1
    | 3, 5 => -1
    | 4, 1 => 1
    | 4, 5 => -1
    | 5, 0 => 1
    | 5, 2 => -1
    | 5, 3 => -1
    | 5, 4 => -1
    | 5, 5 => 2
    | _, _ => 0

/-- Definitional expansion of `fig2BaseInv`. -/
theorem fig2BaseInv_def :
    fig2BaseInv =
      Matrix.of fun i j : Fin 6 ↦
        match i.1, j.1 with
        | 0, 5 => 1
        | 1, 4 => 1
        | 2, 3 => 1
        | 2, 5 => -1
        | 3, 2 => 1
        | 3, 5 => -1
        | 4, 1 => 1
        | 4, 5 => -1
        | 5, 0 => 1
        | 5, 2 => -1
        | 5, 3 => -1
        | 5, 4 => -1
        | 5, 5 => 2
        | _, _ => 0 := by
  rfl

/-- Entry evaluation of `fig2BaseInv`. -/
@[simp]
theorem fig2BaseInv_apply (i j : Fin 6) :
    fig2BaseInv i j =
      match i.1, j.1 with
      | 0, 5 => 1
      | 1, 4 => 1
      | 2, 3 => 1
      | 2, 5 => -1
      | 3, 2 => 1
      | 3, 5 => -1
      | 4, 1 => 1
      | 4, 5 => -1
      | 5, 0 => 1
      | 5, 2 => -1
      | 5, 3 => -1
      | 5, 4 => -1
      | 5, 5 => 2
      | _, _ => 0 := by
  rw [fig2BaseInv_def, Matrix.of_apply]

/-- Left inverse verification `fig2BaseInv * fig2BaseGraph.adjMatrix ℝ = 1`. -/
theorem fig2BaseInv_mul_adjMatrix : fig2BaseInv * fig2BaseGraph.adjMatrix ℝ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_six, Matrix.one_apply, fig2BaseInv_apply,
    adjMatrix_apply, fig2BaseGraph_adj, fig2BaseEdges_def]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Right inverse verification `fig2BaseGraph.adjMatrix ℝ * fig2BaseInv = 1`. -/
theorem adjMatrix_mul_fig2BaseInv : fig2BaseGraph.adjMatrix ℝ * fig2BaseInv = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_six, Matrix.one_apply, fig2BaseInv_apply,
    adjMatrix_apply, fig2BaseGraph_adj, fig2BaseEdges_def]
  fin_cases i <;> fin_cases j <;> norm_num

/-- `fig2BaseGraph.adjMatrix ℝ` is invertible (`IsUnit det`). -/
theorem isUnit_det_fig2BaseGraph : IsUnit (fig2BaseGraph.adjMatrix ℝ).det := by
  refine isUnit_iff_exists_inv.mpr ⟨fig2BaseInv.det, ?_⟩
  rw [← Matrix.det_mul, adjMatrix_mul_fig2BaseInv, Matrix.det_one]

/-- `(fig2BaseGraph.adjMatrix ℝ)⁻¹` equals `fig2BaseInv`. -/
theorem fig2BaseGraph_adjMatrix_inv : (fig2BaseGraph.adjMatrix ℝ)⁻¹ = fig2BaseInv :=
  Matrix.inv_eq_left_inv fig2BaseInv_mul_adjMatrix

/-- `fig2BaseGraph` has real adjacency nullity `0`. -/
theorem fig2BaseGraph_adjNullity : fig2BaseGraph.adjNullity = 0 := by
  by_contra hne
  exact (adjNullity_pos_iff fig2BaseGraph).mp (Nat.pos_of_ne_zero hne) isUnit_det_fig2BaseGraph

/-- Verification of Item 2(b) condition (i): `b_{4,4} + b_{5,5} + 2 b_{4,5} = 0` for
`B = (fig2BaseGraph.adjMatrix ℝ)⁻¹`. -/
theorem fig2BaseInv_quad :
    let B := (fig2BaseGraph.adjMatrix ℝ)⁻¹
    B 4 4 + B 5 5 + 2 * B 4 5 = 0 := by
  rw [fig2BaseGraph_adjMatrix_inv]
  simp only [fig2BaseInv_apply]
  norm_num

/-- Verification of Item 2(b) condition (ii): `b^4 + b^5` is a full vector for
`B = (fig2BaseGraph.adjMatrix ℝ)⁻¹`. -/
theorem fig2BaseInv_colSum_full :
    let B := (fig2BaseGraph.adjMatrix ℝ)⁻¹
    IsFullVector (fun u : Fin 6 ↦ B u 4 + B u 5) := by
  intro B
  rw [isFullVector_iff]
  intro u
  change (fig2BaseGraph.adjMatrix ℝ)⁻¹ u 4 + (fig2BaseGraph.adjMatrix ℝ)⁻¹ u 5 ≠ 0
  rw [fig2BaseGraph_adjMatrix_inv]
  fin_cases u <;> simp [fig2BaseInv_apply]
  norm_num

/-- **Figure 2 (`fig:nut_construction`)**: `nutFig2` is a `7`-vertex nut graph, proved by applying
Item 2(b) (`isNutGraph_addVertex_two_iff`) to `fig2BaseGraph` and `{4, 5}`. -/
theorem nutFig2_isNutGraph : nutFig2.IsNutGraph := by
  rw [nutFig2_def]
  exact (isNutGraph_addVertex_two_iff fig2BaseGraph isUnit_det_fig2BaseGraph
    (by decide : (4 : Fin 6) ≠ 5)).mpr
      ⟨fig2BaseInv_quad, (isFullVector_iff _).mp fig2BaseInv_colSum_full⟩

/-- Explicit nowhere-zero kernel vector `(1, 1, -1, -1, -1, 1, -1)` at `(some 0..some 5, none)`
for `nutFig2`. -/
def nutFig2KerVec : Option (Fin 6) → ℝ
  | some 0 => 1
  | some 1 => 1
  | some 2 => -1
  | some 3 => -1
  | some 4 => -1
  | some 5 => 1
  | none => -1

/-- Definitional expansion of `nutFig2KerVec`. -/
theorem nutFig2KerVec_def :
    nutFig2KerVec = fun a : Option (Fin 6) ↦
      match a with
      | some 0 => 1
      | some 1 => 1
      | some 2 => -1
      | some 3 => -1
      | some 4 => -1
      | some 5 => 1
      | none => -1 := by
  ext a
  rcases a with _ | i
  · rfl
  · fin_cases i <;> rfl

/-- Evaluation of `nutFig2KerVec` at `none`. -/
@[simp]
theorem nutFig2KerVec_none : nutFig2KerVec none = -1 := by
  rfl

/-- Evaluation of `nutFig2KerVec` at `some i`. -/
@[simp]
theorem nutFig2KerVec_some (i : Fin 6) :
    nutFig2KerVec (some i) =
      match i with
      | 0 => 1
      | 1 => 1
      | 2 => -1
      | 3 => -1
      | 4 => -1
      | 5 => 1 := by
  fin_cases i <;> rfl

/-- `nutFig2KerVec` lies in `ker (nutFig2.adjMatrix ℝ)`. -/
theorem nutFig2KerVec_mulVec : nutFig2.adjMatrix ℝ *ᵥ nutFig2KerVec = 0 := by
  have hmat : nutFig2.adjMatrix ℝ = (addVertex fig2BaseGraph {4, 5}).adjMatrix ℝ := by
    ext a b
    simp [adjMatrix_apply]
  rw [hmat, addVertex_adjMatrix_mulVec_eq_zero_iff]
  constructor
  · ext u
    fin_cases u <;>
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Fin.sum_univ_six,
        adjMatrix_apply, fig2BaseGraph_adj, fig2BaseEdges_def, charVec_apply, Pi.zero_apply]
      norm_num
  · simp only [charVec_dotProduct]
    have hsum : ∑ v ∈ ({4, 5} : Finset (Fin 6)), nutFig2KerVec (some v) =
        nutFig2KerVec (some 4) + nutFig2KerVec (some 5) :=
      Finset.sum_pair (by decide : (4 : Fin 6) ≠ 5)
    rw [hsum]
    norm_num

/-- `nutFig2KerVec` is nowhere zero. -/
theorem nutFig2KerVec_isFull : IsFullVector nutFig2KerVec := by
  rw [isFullVector_iff]
  rintro (_ | i)
  · simp
  · fin_cases i <;> simp

/-- `nutFig2` has real adjacency nullity `1`. -/
theorem nutFig2_adjNullity : nutFig2.adjNullity = 1 :=
  ((isNutGraph_iff nutFig2).mp nutFig2_isNutGraph).2.1

/-- `nutFig2` is a core graph. -/
theorem nutFig2_isCoreGraph : nutFig2.IsCoreGraph :=
  nutFig2_isNutGraph.isCoreGraph

/-- `nutFig2` is connected. -/
theorem nutFig2_connected : nutFig2.Connected := by
  rw [nutFig2_def]
  exact connected_addVertex fig2BaseGraph_connected ⟨4, by simp⟩

/-- `nutFig2` is not bipartite. -/
theorem nutFig2_not_isBipartite : ¬ nutFig2.IsBipartite :=
  nutFig2_isNutGraph.not_isBipartite

/-- In terms of Item 2(a), `nutFig2.adjMatrix ℝ` has determinant `0` and nowhere-zero adjugate. -/
theorem nutFig2_det_eq_zero_and_adjugate_ne_zero :
    (nutFig2.adjMatrix ℝ).det = 0 ∧
      ∀ a b : Option (Fin 6), (nutFig2.adjMatrix ℝ).adjugate a b ≠ 0 :=
  (isNutGraph_iff_det_eq_zero_and_adjugate_ne_zero nutFig2).mp nutFig2_isNutGraph

/-- Since `fig2BaseGraph` is nonsingular and `nutFig2` has nullity `1`, vertex `none` is not a
Parter vertex (`charVec {4, 5} ∈ fig2BaseGraph.adjRowSpace`). -/
theorem nutFig2_not_isParterVertex : ¬ IsParterVertex fig2BaseGraph {4, 5} := by
  rw [isParterVertex_def, ← nutFig2_def, nutFig2_adjNullity, fig2BaseGraph_adjNullity]
  omega

end Papers.arxiv_2601_02746
