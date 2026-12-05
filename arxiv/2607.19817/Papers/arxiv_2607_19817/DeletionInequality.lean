module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hitesh Kumar, Shivaramakrishna Pragada,
   "Energy and independence number", arXiv:2607.19817, https://arxiv.org/abs/2607.19817.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19817.EnergySDP

import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.LinearAlgebra.Matrix.SchurComplement

/-!
# Neighbourhood Deletion Inequality for Graph Energy

This module formalizes the proof of the neighbourhood deletion inequality for graph energy from
Section 2 of Kumar and Pragada, *Energy and independence number* (`arXiv:2607.19817`), under
standard Lean axioms.

For any finite simple graph `G` of order `n = |V|` and size `m = |E(G)|`,
\[
  4 m + \sum_{v \in V} \mathcal{E}(G - N[v]) \le n \, \mathcal{E}(G).
\]
After reducing disconnected graphs to connected components via disjoint graph sums `G₁ ⊕g G₂`, the
proof decomposes the real adjacency matrix `A(G) = P - Q` into positive and negative spectral parts
with `B = P + Q`, constructs the vertex-deleted Schur-complement matrices `P_v` and `Q_v` on
`S(v) = {u : V // u ∉ G.closedNeighborSet v}`, verifies semidefinite feasibility of `P_v` for
`G.deleteClosedNeighborhood v`, establishes the pairwise edge inequality on `B`, and aggregates the
Schur-complement traces across all vertices.

## Main declarations

- **Diagonal positivity of spectral parts**:
  `adjAbsMatrix_diag_pos_of_degree_pos`, `adjPosPart_diag_pos_of_degree_pos`,
  `adjNegPart_diag_pos_of_degree_pos`, `adjAbsMatrix_diag_pos_of_adj_left`,
  `adjAbsMatrix_diag_pos_of_adj_right`, `degree_pos_of_connected`,
  `adjAbsMatrix_diag_pos_of_connected`, `adjPosPart_diag_pos_of_connected`,
  `adjNegPart_diag_pos_of_connected`.
- **Vertex-deleted Schur-complement matrices and SDP feasibility**:
  `vertexDeletedColPos`, `vertexDeletedColPos_def`, `vertexDeletedColPos_apply`,
  `adjNegPart_eq_vertexDeletedColPos`, `vertexDeletedColPos_eq_half_adjAbsMatrix`,
  `vertexDeletedSchurPos`, `vertexDeletedSchurPos_def`, `vertexDeletedSchurPos_apply`,
  `vertexDeletedSchurNeg`, `vertexDeletedSchurNeg_def`, `vertexDeletedSchurNeg_apply`,
  `adjPosPart_submatrix_sumElim_eq_fromBlocks`, `adjNegPart_submatrix_sumElim_eq_fromBlocks`,
  `vertexDeletedSchurPos_eq_schurComplement`, `vertexDeletedSchurNeg_eq_schurComplement`,
  `vertexDeletedSchurPos_posSemidef_of_degree_pos`,
  `vertexDeletedSchurNeg_posSemidef_of_degree_pos`, `vertexDeletedSchurPos_sub_adjMatrix`,
  `vertexDeletedSchurPos_mem_energySDPSet_of_degree_pos`,
  `energy_deleteClosedNeighborhood_le_two_mul_trace_of_degree_pos`,
  `energy_deleteClosedNeighborhood_le_two_mul_trace`.
- **Edge inequality for the spectral absolute-value matrix**:
  `edgeAbsTerm`, `edgeAbsTerm_def`, `edgeAbsTerm_symm`, `sq_add_one_le_mul_adjAbsMatrix_diag`,
  `sq_sub_one_le_mul_adjAbsMatrix_diag`, `sq_adjAbsMatrix_le_sq_sqrt_sub_one`,
  `edge_adjAbsMatrix_inequality`, `edgeAbsTerm_nonneg`.
- **Trace sum bound**:
  `trace_vertexDeletedSchurPos`, `degree_eq_sq_adjAbsMatrix_add_sum`,
  `sum_edgeFinset_edgeAbsTerm_nonneg`, `sum_edgeFinset_edgeAbsTerm_eq`,
  `four_mul_card_edgeFinset_le_sum_adjAbsMatrix`, `two_mul_sum_trace_vertexDeletedSchurPos_eq`,
  `two_mul_sum_trace_vertexDeletedSchurPos_le`.
- **Neighbourhood deletion inequality**:
  `neighbourhood_deletion_inequality_of_connected`, `neighbourhood_deletion_inequality_sum`,
  `energy_deleteClosedNeighborhood_iso`, `sum_energy_deleteClosedNeighborhood_iso`,
  `neighbourhood_deletion_inequality_iff_of_iso`, `neighbourhood_deletion_inequality_of_iso`,
  `neighbourhood_deletion_inequality`.

## Source correspondence

Corresponds to `energy_independence.tex`, Section 2:
- Diagonal positivity of `P`, `Q`, and `B` (line 174):
  `adjAbsMatrix_diag_pos_of_degree_pos`, `adjPosPart_diag_pos_of_degree_pos`,
  `adjNegPart_diag_pos_of_degree_pos`, `degree_pos_of_connected`,
  `adjAbsMatrix_diag_pos_of_connected`, `adjPosPart_diag_pos_of_connected`,
  `adjNegPart_diag_pos_of_connected`.
- Schur-complement matrices `P_v`, `Q_v` and `\label{claim:vertex_deleted_trace}` (lines 176–192):
  `vertexDeletedColPos`, `vertexDeletedSchurPos`, `vertexDeletedSchurNeg`,
  `vertexDeletedSchurPos_eq_schurComplement`, `vertexDeletedSchurPos_posSemidef_of_degree_pos`,
  `vertexDeletedSchurNeg_posSemidef_of_degree_pos`, `vertexDeletedSchurPos_sub_adjMatrix`,
  `vertexDeletedSchurPos_mem_energySDPSet_of_degree_pos`,
  `energy_deleteClosedNeighborhood_le_two_mul_trace`.
- Edge inequality `\label{claim:B_edge_inequality}` and `\label{eq:sqrt_xy}` (lines 194–224):
  `edgeAbsTerm`, `sq_add_one_le_mul_adjAbsMatrix_diag`, `sq_sub_one_le_mul_adjAbsMatrix_diag`,
  `sq_adjAbsMatrix_le_sq_sqrt_sub_one`, `edge_adjAbsMatrix_inequality`, `edgeAbsTerm_nonneg`.
- Trace sum bound `\label{claim:trace_sum}`, and
  `\label{eq:edge_inequality_sum}` (lines 226–253):
  `trace_vertexDeletedSchurPos`, `degree_eq_sq_adjAbsMatrix_add_sum`,
  `sum_edgeFinset_edgeAbsTerm_nonneg`, `sum_edgeFinset_edgeAbsTerm_eq`,
  `four_mul_card_edgeFinset_le_sum_adjAbsMatrix`, `two_mul_sum_trace_vertexDeletedSchurPos_eq`,
  `two_mul_sum_trace_vertexDeletedSchurPos_le`.
- Neighbourhood deletion inequality `\label{lemma:deletion}` and `\label{eq:deletion_inequality}`
  (lines 147–160, 255):
  `neighbourhood_deletion_inequality_of_connected`, `neighbourhood_deletion_inequality_sum`,
  `neighbourhood_deletion_inequality_iff_of_iso`, `neighbourhood_deletion_inequality`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_19817

open scoped Matrix Papers.arxiv_2607_19817

/-! ### 1. Diagonal Positivity of `P`, `Q`, and `B = P + Q` -/

section DiagonalPositivity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every vertex `v` of positive degree in `G` has strictly positive diagonal entry in the spectral
absolute-value matrix `B = adjAbsMatrix G`. -/
theorem adjAbsMatrix_diag_pos_of_degree_pos (G : SimpleGraph V) [DecidableRel G.Adj] {v : V}
    (hv : 0 < G.degree v) : 0 < adjAbsMatrix G v v := by
  have hnonneg : 0 ≤ adjAbsMatrix G v v := (adjAbsMatrix_posSemidef G).diag_nonneg
  refine lt_of_le_of_ne hnonneg fun hzero ↦ ?_
  have hrow : ∀ u : V, adjAbsMatrix G v u = 0 := fun u ↦
    (adjAbsMatrix_posSemidef G).eq_zero_of_apply_self_eq_zero_left hzero.symm
  have hsq : (adjAbsMatrix G * adjAbsMatrix G) v v = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun u _ ↦ by rw [hrow u, zero_mul]
  have hdeg : (0 : ℝ) < (G.degree v : ℝ) := Nat.cast_pos.mpr hv
  rw [adjAbsMatrix_mul_self_apply_self] at hsq
  linarith

/-- Every vertex `v` of positive degree in `G` has strictly positive diagonal entry in the positive
spectral part `P = adjPosPart G`. -/
theorem adjPosPart_diag_pos_of_degree_pos (G : SimpleGraph V) [DecidableRel G.Adj] {v : V}
    (hv : 0 < G.degree v) : 0 < adjPosPart G v v := by
  rw [adjPosPart_apply_self]
  linarith [adjAbsMatrix_diag_pos_of_degree_pos G hv]

/-- Every vertex `v` of positive degree in `G` has strictly positive diagonal entry in the negative
spectral part `Q = adjNegPart G`. -/
theorem adjNegPart_diag_pos_of_degree_pos (G : SimpleGraph V) [DecidableRel G.Adj] {v : V}
    (hv : 0 < G.degree v) : 0 < adjNegPart G v v := by
  rw [adjNegPart_apply_self]
  linarith [adjAbsMatrix_diag_pos_of_degree_pos G hv]

/-- If `G.Adj u v`, then `0 < adjAbsMatrix G u u`. -/
theorem adjAbsMatrix_diag_pos_of_adj_left (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (huv : G.Adj u v) : 0 < adjAbsMatrix G u u := by
  refine adjAbsMatrix_diag_pos_of_degree_pos G ?_
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩

/-- If `G.Adj u v`, then `0 < adjAbsMatrix G v v`. -/
theorem adjAbsMatrix_diag_pos_of_adj_right (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (huv : G.Adj u v) : 0 < adjAbsMatrix G v v :=
  adjAbsMatrix_diag_pos_of_adj_left G huv.symm

omit [DecidableEq V] in
/-- Every vertex in a connected graph on at least `2` vertices has strictly positive degree. -/
theorem degree_pos_of_connected (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) (v : V) : 0 < G.degree v := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := hconn v w
  rcases p with _ | @⟨_, u, _, hadj, _⟩
  · exact (hw rfl).elim
  · rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hadj⟩

/-- In a connected graph on at least `2` vertices, `0 < adjAbsMatrix G v v` for every vertex `v`. -/
theorem adjAbsMatrix_diag_pos_of_connected (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (v : V) : 0 < adjAbsMatrix G v v :=
  adjAbsMatrix_diag_pos_of_degree_pos G (degree_pos_of_connected G hconn hcard v)

/-- In a connected graph on at least `2` vertices, `0 < adjPosPart G v v` for every vertex `v`. -/
theorem adjPosPart_diag_pos_of_connected (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (v : V) : 0 < adjPosPart G v v :=
  adjPosPart_diag_pos_of_degree_pos G (degree_pos_of_connected G hconn hcard v)

/-- In a connected graph on at least `2` vertices, `0 < adjNegPart G v v` for every vertex `v`. -/
theorem adjNegPart_diag_pos_of_connected (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (v : V) : 0 < adjNegPart G v v :=
  adjNegPart_diag_pos_of_degree_pos G (degree_pos_of_connected G hconn hcard v)

end DiagonalPositivity

/-! ### 2. Vertex-Deleted Schur-Complement Matrices `P_v`, `Q_v` and SDP Feasibility -/

section VertexDeletedSchur

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The restriction `x_v : {u : V // u ∉ G.closedNeighborSet v} → ℝ` of the `v`-th column of
`adjPosPart G` outside the closed neighbourhood of `v`. -/
noncomputable def vertexDeletedColPos (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    {u : V // u ∉ G.closedNeighborSet v} → ℝ :=
  fun u ↦ adjPosPart G u.1 v

/-- Definitional expansion of `vertexDeletedColPos`. -/
theorem vertexDeletedColPos_def (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    vertexDeletedColPos G v = fun u ↦ adjPosPart G u.1 v := by rfl

/-- Evaluation of `vertexDeletedColPos` at `u : {u : V // u ∉ G.closedNeighborSet v}`. -/
@[simp, grind =]
theorem vertexDeletedColPos_apply (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (u : {u : V // u ∉ G.closedNeighborSet v}) :
    vertexDeletedColPos G v u = adjPosPart G u.1 v := by rfl

/-- Outside `G.closedNeighborSet v`, the `v`-th column of `adjNegPart G` agrees with
`vertexDeletedColPos G v`. -/
theorem adjNegPart_eq_vertexDeletedColPos (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (u : {u : V // u ∉ G.closedNeighborSet v}) :
    adjNegPart G u.1 v = vertexDeletedColPos G v u := by
  rw [vertexDeletedColPos_apply,
    adjPosPart_apply_eq_adjNegPart_of_notMem_closedNeighborSet G u.2]

/-- Outside `G.closedNeighborSet v`, `vertexDeletedColPos G v u = (1 / 2) * adjAbsMatrix G u.1 v`.
-/
theorem vertexDeletedColPos_eq_half_adjAbsMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (u : {u : V // u ∉ G.closedNeighborSet v}) :
    vertexDeletedColPos G v u = (1 / 2 : ℝ) * adjAbsMatrix G u.1 v := by
  rw [vertexDeletedColPos_apply, adjPosPart_apply_of_notMem_closedNeighborSet G u.2]

/-- The vertex-deleted Schur-complement matrix `P_v = P[S(v)] - P_{vv}⁻¹ • x_v x_vᵀ` indexed by
`{u : V // u ∉ G.closedNeighborSet v}`. -/
noncomputable def vertexDeletedSchurPos (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    Matrix {u : V // u ∉ G.closedNeighborSet v} {u : V // u ∉ G.closedNeighborSet v} ℝ :=
  (adjPosPart G).submatrix Subtype.val Subtype.val -
    (adjPosPart G v v)⁻¹ • Matrix.vecMulVec (vertexDeletedColPos G v) (vertexDeletedColPos G v)

/-- Definitional expansion of `vertexDeletedSchurPos`. -/
theorem vertexDeletedSchurPos_def (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    vertexDeletedSchurPos G v =
      (adjPosPart G).submatrix Subtype.val Subtype.val -
        (adjPosPart G v v)⁻¹ •
          Matrix.vecMulVec (vertexDeletedColPos G v) (vertexDeletedColPos G v) := by rfl

/-- Entrywise formula for `vertexDeletedSchurPos G v`. -/
@[simp, grind =]
theorem vertexDeletedSchurPos_apply (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (u w : {u : V // u ∉ G.closedNeighborSet v}) :
    vertexDeletedSchurPos G v u w =
      adjPosPart G u.1 w.1 - (adjPosPart G v v)⁻¹ * (adjPosPart G u.1 v * adjPosPart G w.1 v) := by
  simp [vertexDeletedSchurPos_def, Matrix.vecMulVec_apply]

/-- The vertex-deleted Schur-complement matrix `Q_v = Q[S(v)] - Q_{vv}⁻¹ • x_v x_vᵀ` indexed by
`{u : V // u ∉ G.closedNeighborSet v}`. -/
noncomputable def vertexDeletedSchurNeg (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    Matrix {u : V // u ∉ G.closedNeighborSet v} {u : V // u ∉ G.closedNeighborSet v} ℝ :=
  (adjNegPart G).submatrix Subtype.val Subtype.val -
    (adjNegPart G v v)⁻¹ • Matrix.vecMulVec (vertexDeletedColPos G v) (vertexDeletedColPos G v)

/-- Definitional expansion of `vertexDeletedSchurNeg`. -/
theorem vertexDeletedSchurNeg_def (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    vertexDeletedSchurNeg G v =
      (adjNegPart G).submatrix Subtype.val Subtype.val -
        (adjNegPart G v v)⁻¹ •
          Matrix.vecMulVec (vertexDeletedColPos G v) (vertexDeletedColPos G v) := by rfl

/-- Entrywise formula for `vertexDeletedSchurNeg G v`. -/
@[simp, grind =]
theorem vertexDeletedSchurNeg_apply (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (u w : {u : V // u ∉ G.closedNeighborSet v}) :
    vertexDeletedSchurNeg G v u w =
      adjNegPart G u.1 w.1 - (adjNegPart G v v)⁻¹ * (adjPosPart G u.1 v * adjPosPart G w.1 v) := by
  simp [vertexDeletedSchurNeg_def, Matrix.vecMulVec_apply]

/-- Block decomposition of the principal submatrix of `adjPosPart G` on `S(v) ⊕ Unit` along
`Sum.elim Subtype.val (fun _ ↦ v)`. -/
theorem adjPosPart_submatrix_sumElim_eq_fromBlocks (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    (adjPosPart G).submatrix (Sum.elim Subtype.val (fun _ : Unit ↦ v))
        (Sum.elim Subtype.val (fun _ : Unit ↦ v)) =
      Matrix.fromBlocks ((adjPosPart G).submatrix Subtype.val Subtype.val)
        (Matrix.replicateCol Unit (vertexDeletedColPos G v))
        (Matrix.replicateRow Unit (vertexDeletedColPos G v))
        (Matrix.of fun _ _ : Unit ↦ adjPosPart G v v) := by
  ext (u | _) (w | _)
  · rfl
  · simp
  · simpa only [Matrix.submatrix_apply, Sum.elim_inr, Sum.elim_inl, Matrix.fromBlocks_apply₂₁,
      Matrix.replicateRow_apply, vertexDeletedColPos_apply] using (isSymm_adjPosPart G).apply w.1 v
  · rfl

/-- Block decomposition of the principal submatrix of `adjNegPart G` on `S(v) ⊕ Unit` along
`Sum.elim Subtype.val (fun _ ↦ v)`. -/
theorem adjNegPart_submatrix_sumElim_eq_fromBlocks (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    (adjNegPart G).submatrix (Sum.elim Subtype.val (fun _ : Unit ↦ v))
        (Sum.elim Subtype.val (fun _ : Unit ↦ v)) =
      Matrix.fromBlocks ((adjNegPart G).submatrix Subtype.val Subtype.val)
        (Matrix.replicateCol Unit (vertexDeletedColPos G v))
        (Matrix.replicateRow Unit (vertexDeletedColPos G v))
        (Matrix.of fun _ _ : Unit ↦ adjNegPart G v v) := by
  ext (u | _) (w | _)
  · rfl
  · simpa only [Matrix.submatrix_apply, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₂,
      Matrix.replicateCol_apply] using adjNegPart_eq_vertexDeletedColPos G v u
  · have hsymm : adjNegPart G v w.1 = adjNegPart G w.1 v := (isSymm_adjNegPart G).apply w.1 v
    simpa only [Matrix.submatrix_apply, Sum.elim_inr, Sum.elim_inl, Matrix.fromBlocks_apply₂₁,
      Matrix.replicateRow_apply] using hsymm.trans (adjNegPart_eq_vertexDeletedColPos G v w)
  · rfl

/-- Identification of `vertexDeletedSchurPos G v` as the `(2, 2)` block Schur complement of the
`1 × 1` pivot block `adjPosPart G v v` inside `(adjPosPart G)[S(v) ∪ {v}]`. -/
theorem vertexDeletedSchurPos_eq_schurComplement (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    vertexDeletedSchurPos G v =
      (adjPosPart G).submatrix Subtype.val Subtype.val -
        Matrix.replicateCol Unit (vertexDeletedColPos G v) *
          ((adjPosPart G v v)⁻¹ • (1 : Matrix Unit Unit ℝ)) *
          Matrix.replicateRow Unit (vertexDeletedColPos G v) := by
  ext u w
  simp only [vertexDeletedSchurPos_apply, Matrix.sub_apply, Matrix.submatrix_apply,
    Matrix.mul_apply, Fintype.univ_punit, Finset.sum_singleton, Matrix.replicateCol_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.replicateRow_apply,
    vertexDeletedColPos_apply]
  ring

/-- Identification of `vertexDeletedSchurNeg G v` as the `(2, 2)` block Schur complement of the
`1 × 1` pivot block `adjNegPart G v v` inside `(adjNegPart G)[S(v) ∪ {v}]`. -/
theorem vertexDeletedSchurNeg_eq_schurComplement (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    vertexDeletedSchurNeg G v =
      (adjNegPart G).submatrix Subtype.val Subtype.val -
        Matrix.replicateCol Unit (vertexDeletedColPos G v) *
          ((adjNegPart G v v)⁻¹ • (1 : Matrix Unit Unit ℝ)) *
          Matrix.replicateRow Unit (vertexDeletedColPos G v) := by
  ext u w
  simp only [vertexDeletedSchurNeg_apply, Matrix.sub_apply, Matrix.submatrix_apply,
    Matrix.mul_apply, Fintype.univ_punit, Finset.sum_singleton, Matrix.replicateCol_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.replicateRow_apply,
    vertexDeletedColPos_apply]
  ring

private lemma conjTranspose_replicateCol_real {ι : Type*} (x : ι → ℝ) :
    (Matrix.replicateCol Unit x)ᴴ = Matrix.replicateRow Unit x := by
  ext _ u
  simp [Matrix.conjTranspose_apply]

private lemma inv_smul_one_isHermitian (d : ℝ) :
    (d⁻¹ • (1 : Matrix Unit Unit ℝ)).IsHermitian := by
  ext _ _
  simp [Matrix.conjTranspose_apply]

private lemma inv_smul_one_mul_pivot_mul (d : ℝ) (hd : d ≠ 0) :
    (d⁻¹ • (1 : Matrix Unit Unit ℝ)) * (Matrix.of fun _ _ : Unit ↦ d) *
      (d⁻¹ • (1 : Matrix Unit Unit ℝ)) = d⁻¹ • (1 : Matrix Unit Unit ℝ) := by
  ext _ _
  simp [Matrix.mul_apply, inv_mul_cancel₀ hd]

/-- Whenever `0 < G.degree v`, the Schur-complement matrix `vertexDeletedSchurPos G v` is positive
semidefinite. -/
theorem vertexDeletedSchurPos_posSemidef_of_degree_pos (G : SimpleGraph V) [DecidableRel G.Adj]
    {v : V} (hv : 0 < G.degree v) : (vertexDeletedSchurPos G v).PosSemidef := by
  have hpiv : (adjPosPart G v v) ≠ 0 := (adjPosPart_diag_pos_of_degree_pos G hv).ne'
  have hblk :
      (Matrix.fromBlocks ((adjPosPart G).submatrix Subtype.val Subtype.val)
        (Matrix.replicateCol Unit (vertexDeletedColPos G v))
        (Matrix.replicateCol Unit (vertexDeletedColPos G v))ᴴ
        (Matrix.of fun _ _ : Unit ↦ adjPosPart G v v)).PosSemidef := by
    rw [conjTranspose_replicateCol_real, ← adjPosPart_submatrix_sumElim_eq_fromBlocks]
    exact (adjPosPart_posSemidef G).submatrix _
  rw [vertexDeletedSchurPos_eq_schurComplement, ← conjTranspose_replicateCol_real]
  exact hblk.schur_complement₂₂ (inv_smul_one_isHermitian _)
    (inv_smul_one_mul_pivot_mul _ hpiv)

/-- Whenever `0 < G.degree v`, the Schur-complement matrix `vertexDeletedSchurNeg G v` is positive
semidefinite. -/
theorem vertexDeletedSchurNeg_posSemidef_of_degree_pos (G : SimpleGraph V) [DecidableRel G.Adj]
    {v : V} (hv : 0 < G.degree v) : (vertexDeletedSchurNeg G v).PosSemidef := by
  have hpiv : (adjNegPart G v v) ≠ 0 := (adjNegPart_diag_pos_of_degree_pos G hv).ne'
  have hblk :
      (Matrix.fromBlocks ((adjNegPart G).submatrix Subtype.val Subtype.val)
        (Matrix.replicateCol Unit (vertexDeletedColPos G v))
        (Matrix.replicateCol Unit (vertexDeletedColPos G v))ᴴ
        (Matrix.of fun _ _ : Unit ↦ adjNegPart G v v)).PosSemidef := by
    rw [conjTranspose_replicateCol_real, ← adjNegPart_submatrix_sumElim_eq_fromBlocks]
    exact (adjNegPart_posSemidef G).submatrix _
  rw [vertexDeletedSchurNeg_eq_schurComplement, ← conjTranspose_replicateCol_real]
  exact hblk.schur_complement₂₂ (inv_smul_one_isHermitian _)
    (inv_smul_one_mul_pivot_mul _ hpiv)

/-- Subtracting the real adjacency matrix of `G.deleteClosedNeighborhood v` from
`vertexDeletedSchurPos G v` yields `vertexDeletedSchurNeg G v`, because `P_{vv} = Q_{vv}` and
`P - A(G) = Q`. -/
theorem vertexDeletedSchurPos_sub_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    vertexDeletedSchurPos G v - (G.deleteClosedNeighborhood v).adjMatrix ℝ =
      vertexDeletedSchurNeg G v := by
  ext u w
  have hadj : (G.deleteClosedNeighborhood v).adjMatrix ℝ u w = G.adjMatrix ℝ u.1 w.1 := by
    simp [SimpleGraph.adjMatrix_apply]
  have hsub := congr_fun (congr_fun (adjPosPart_sub_adjNegPart G) u.1) w.1
  simp only [Matrix.sub_apply] at hsub
  rw [Matrix.sub_apply, vertexDeletedSchurPos_apply, vertexDeletedSchurNeg_apply, hadj, ← hsub,
    adjPosPart_apply_self_eq_adjNegPart G v]
  ring

/-- Whenever `0 < G.degree v`, `vertexDeletedSchurPos G v` lies in the primal SDP feasible set
`energySDPSet (G.deleteClosedNeighborhood v)`. -/
theorem vertexDeletedSchurPos_mem_energySDPSet_of_degree_pos (G : SimpleGraph V)
    [DecidableRel G.Adj] {v : V} (hv : 0 < G.degree v) :
    vertexDeletedSchurPos G v ∈ energySDPSet (G.deleteClosedNeighborhood v) := by
  rw [mem_energySDPSet_iff, vertexDeletedSchurPos_sub_adjMatrix]
  exact ⟨vertexDeletedSchurPos_posSemidef_of_degree_pos G hv,
    vertexDeletedSchurNeg_posSemidef_of_degree_pos G hv⟩

/-- Whenever `0 < G.degree v`, the energy of `G.deleteClosedNeighborhood v` is at most twice the
trace of `vertexDeletedSchurPos G v`. -/
theorem energy_deleteClosedNeighborhood_le_two_mul_trace_of_degree_pos (G : SimpleGraph V)
    [DecidableRel G.Adj] {v : V} (hv : 0 < G.degree v) :
    (G.deleteClosedNeighborhood v).energy ≤ 2 * (vertexDeletedSchurPos G v).trace :=
  energy_le_two_mul_trace_of_mem_energySDPSet (G.deleteClosedNeighborhood v)
    (vertexDeletedSchurPos_mem_energySDPSet_of_degree_pos G hv)

/-- For any connected graph `G` on at least `2` vertices and any vertex `v`,
`E(G - N[v]) ≤ 2 * tr(P_v)`. -/
theorem energy_deleteClosedNeighborhood_le_two_mul_trace (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (v : V) :
    (G.deleteClosedNeighborhood v).energy ≤ 2 * (vertexDeletedSchurPos G v).trace :=
  energy_deleteClosedNeighborhood_le_two_mul_trace_of_degree_pos G
    (degree_pos_of_connected G hconn hcard v)

end VertexDeletedSchur

/-! ### 3. Edge Inequality for `B = P + Q` -/

section EdgeInequality

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The symmetric two-endpoint rational expression
`((B_{uu} - 1)² - B_{uv}²) / B_{uu} + ((B_{vv} - 1)² - B_{uv}²) / B_{vv}` attached to a pair of
vertices `u, v`. -/
noncomputable def edgeAbsTerm (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℝ :=
  ((adjAbsMatrix G u u - 1) ^ 2 - (adjAbsMatrix G u v) ^ 2) / adjAbsMatrix G u u +
    ((adjAbsMatrix G v v - 1) ^ 2 - (adjAbsMatrix G u v) ^ 2) / adjAbsMatrix G v v

/-- Definitional expansion of `edgeAbsTerm`. -/
theorem edgeAbsTerm_def (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    edgeAbsTerm G u v =
      ((adjAbsMatrix G u u - 1) ^ 2 - (adjAbsMatrix G u v) ^ 2) / adjAbsMatrix G u u +
        ((adjAbsMatrix G v v - 1) ^ 2 - (adjAbsMatrix G u v) ^ 2) / adjAbsMatrix G v v := by rfl

/-- Symmetry of `edgeAbsTerm` in its two vertex arguments. -/
theorem edgeAbsTerm_symm (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    edgeAbsTerm G u v = edgeAbsTerm G v u := by
  have hsymm : adjAbsMatrix G v u = adjAbsMatrix G u v := (isSymm_adjAbsMatrix G).apply u v
  rw [edgeAbsTerm_def, edgeAbsTerm_def, hsymm, add_comm]

/-- Along any edge `G.Adj u v`, positivity of `2 • P = B + A(G)` implies
`(B_{uv} + 1)² ≤ B_{uu} * B_{vv}`. -/
theorem sq_add_one_le_mul_adjAbsMatrix_diag (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (huv : G.Adj u v) :
    (adjAbsMatrix G u v + 1) ^ 2 ≤ adjAbsMatrix G u u * adjAbsMatrix G v v := by
  have hcs : (adjPosPart G u v) ^ 2 ≤ adjPosPart G u u * adjPosPart G v v := by
    simpa only [RCLike.normSq_eq_def', Real.norm_eq_abs, sq_abs, RCLike.re_to_real] using
      (adjPosPart_posSemidef G).normSq_le u v
  have huv_eq : 2 * adjPosPart G u v = adjAbsMatrix G u v + 1 := by
    have h := congr_fun (congr_fun (two_smul_adjPosPart G) u) v
    simpa only [Matrix.smul_apply, Matrix.add_apply, SimpleGraph.adjMatrix_apply, huv,
      ↓reduceIte, smul_eq_mul] using h
  have huu := adjPosPart_apply_self G u
  have hvv := adjPosPart_apply_self G v
  have h4 : 4 * (adjPosPart G u v) ^ 2 ≤ 4 * (adjPosPart G u u * adjPosPart G v v) := by
    linarith
  calc (adjAbsMatrix G u v + 1) ^ 2 = (2 * adjPosPart G u v) ^ 2 := by rw [huv_eq]
    _ = 4 * (adjPosPart G u v) ^ 2 := by ring
    _ ≤ 4 * (adjPosPart G u u * adjPosPart G v v) := h4
    _ = (2 * adjPosPart G u u) * (2 * adjPosPart G v v) := by ring
    _ = adjAbsMatrix G u u * adjAbsMatrix G v v := by rw [huu, hvv]; ring

/-- Along any edge `G.Adj u v`, positivity of `2 • Q = B - A(G)` implies
`(B_{uv} - 1)² ≤ B_{uu} * B_{vv}`. -/
theorem sq_sub_one_le_mul_adjAbsMatrix_diag (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (huv : G.Adj u v) :
    (adjAbsMatrix G u v - 1) ^ 2 ≤ adjAbsMatrix G u u * adjAbsMatrix G v v := by
  have hcs : (adjNegPart G u v) ^ 2 ≤ adjNegPart G u u * adjNegPart G v v := by
    simpa only [RCLike.normSq_eq_def', Real.norm_eq_abs, sq_abs, RCLike.re_to_real] using
      (adjNegPart_posSemidef G).normSq_le u v
  have huv_eq : 2 * adjNegPart G u v = adjAbsMatrix G u v - 1 := by
    have h := congr_fun (congr_fun (two_smul_adjNegPart G) u) v
    simpa only [Matrix.smul_apply, Matrix.sub_apply, SimpleGraph.adjMatrix_apply, huv,
      ↓reduceIte, smul_eq_mul] using h
  have huu := adjNegPart_apply_self G u
  have hvv := adjNegPart_apply_self G v
  have h4 : 4 * (adjNegPart G u v) ^ 2 ≤ 4 * (adjNegPart G u u * adjNegPart G v v) := by
    linarith
  calc (adjAbsMatrix G u v - 1) ^ 2 = (2 * adjNegPart G u v) ^ 2 := by rw [huv_eq]
    _ = 4 * (adjNegPart G u v) ^ 2 := by ring
    _ ≤ 4 * (adjNegPart G u u * adjNegPart G v v) := h4
    _ = (2 * adjNegPart G u u) * (2 * adjNegPart G v v) := by ring
    _ = adjAbsMatrix G u u * adjAbsMatrix G v v := by rw [huu, hvv]; ring

/-- Along any edge `G.Adj u v`, `0 ≤ (√(B_{uu} * B_{vv}) - 1)² - B_{uv}²`. -/
theorem sq_adjAbsMatrix_le_sq_sqrt_sub_one (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (huv : G.Adj u v) :
    0 ≤ (Real.sqrt (adjAbsMatrix G u u * adjAbsMatrix G v v) - 1) ^ 2 -
      (adjAbsMatrix G u v) ^ 2 := by
  set x := adjAbsMatrix G u u
  set y := adjAbsMatrix G v v
  set z := adjAbsMatrix G u v
  set s := Real.sqrt (x * y)
  have hx : 0 < x := adjAbsMatrix_diag_pos_of_adj_left G huv
  have hy : 0 < y := adjAbsMatrix_diag_pos_of_adj_right G huv
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = x * y := Real.sq_sqrt (mul_pos hx hy).le
  have hadd : (z + 1) ^ 2 ≤ s ^ 2 := hs_sq ▸ sq_add_one_le_mul_adjAbsMatrix_diag G huv
  have hsub : (z - 1) ^ 2 ≤ s ^ 2 := hs_sq ▸ sq_sub_one_le_mul_adjAbsMatrix_diag G huv
  have h1 : z + 1 ≤ s := by nlinarith
  have h2 : 1 - z ≤ s := by nlinarith
  have hfac : (s - 1) ^ 2 - z ^ 2 = (s - 1 - z) * (s - 1 + z) := by ring
  rw [hfac]
  exact mul_nonneg (by linarith) (by linarith)

/-- Pairwise edge inequality for `B = adjAbsMatrix G`: for every edge `G.Adj u v`,
`0 ≤ ((B_{uu} - 1)² - B_{uv}²) / B_{uu} + ((B_{vv} - 1)² - B_{uv}²) / B_{vv}`. -/
theorem edge_adjAbsMatrix_inequality (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (huv : G.Adj u v) :
    0 ≤ ((adjAbsMatrix G u u - 1) ^ 2 - (adjAbsMatrix G u v) ^ 2) / adjAbsMatrix G u u +
      ((adjAbsMatrix G v v - 1) ^ 2 - (adjAbsMatrix G u v) ^ 2) / adjAbsMatrix G v v := by
  set x := adjAbsMatrix G u u
  set y := adjAbsMatrix G v v
  set z := adjAbsMatrix G u v
  set s := Real.sqrt (x * y)
  have hx : 0 < x := adjAbsMatrix_diag_pos_of_adj_left G huv
  have hy : 0 < y := adjAbsMatrix_diag_pos_of_adj_right G huv
  have hxy : 0 < x * y := mul_pos hx hy
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : x * y = s ^ 2 := (Real.sq_sqrt hxy.le).symm
  have hcore : 0 ≤ (s - 1) ^ 2 - z ^ 2 := sq_adjAbsMatrix_le_sq_sqrt_sub_one G huv
  have hamgm : 0 ≤ x + y - 2 * s := by
    have hdiff : (x + y) ^ 2 - (2 * s) ^ 2 = (x - y) ^ 2 := by
      calc (x + y) ^ 2 - (2 * s) ^ 2 = (x + y) ^ 2 - 4 * s ^ 2 := by ring
        _ = (x + y) ^ 2 - 4 * (x * y) := by rw [← hs_sq]
        _ = (x - y) ^ 2 := by ring
    nlinarith [sq_nonneg (x - y)]
  have hcomb :
      ((x - 1) ^ 2 - z ^ 2) / x + ((y - 1) ^ 2 - z ^ 2) / y =
        ((x + y - 2 * s) * (((s - 1) ^ 2 - z ^ 2) + 2 * s) +
          2 * s * ((s - 1) ^ 2 - z ^ 2)) / (x * y) := by
    rw [div_add_div _ _ hx.ne' hy.ne']
    congr 1
    calc ((x - 1) ^ 2 - z ^ 2) * y + x * ((y - 1) ^ 2 - z ^ 2)
        = (x + y) * (x * y + 1 - z ^ 2) - 4 * (x * y) := by ring
      _ = (x + y) * (s ^ 2 + 1 - z ^ 2) - 4 * s ^ 2 := by rw [hs_sq]
      _ = (x + y - 2 * s) * (((s - 1) ^ 2 - z ^ 2) + 2 * s) +
            2 * s * ((s - 1) ^ 2 - z ^ 2) := by ring
  rw [hcomb]
  refine div_nonneg (add_nonneg ?_ ?_) hxy.le
  · exact mul_nonneg hamgm (by linarith)
  · exact mul_nonneg (by linarith) hcore

/-- `edgeAbsTerm G u v` is nonnegative for every edge `G.Adj u v`. -/
theorem edgeAbsTerm_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (huv : G.Adj u v) : 0 ≤ edgeAbsTerm G u v := by
  rw [edgeAbsTerm_def]
  exact edge_adjAbsMatrix_inequality G huv

end EdgeInequality

/-! ### 4. Trace Sum Bound -/

section TraceSumBound

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_notMem_closedNeighborSet_eq {β : Type*} [AddCommMonoid β]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (f : V → β) :
    (∑ u : {u : V // u ∉ G.closedNeighborSet v}, f u.1) =
      ∑ u ∈ (G.closedNeighborFinset v)ᶜ, f u :=
  (Finset.sum_subtype (G.closedNeighborFinset v)ᶜ
    (fun _ ↦ by simp [G.mem_closedNeighborFinset, G.mem_closedNeighborSet]) f).symm

/-- Trace formula for the vertex-deleted Schur-complement matrix:
`tr(P_v) = ∑_{u ∉ N[v]} P_{uu} - P_{vv}⁻¹ * ∑_{u ∉ N[v]} P_{uv}²`. -/
theorem trace_vertexDeletedSchurPos (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (vertexDeletedSchurPos G v).trace =
      (∑ u ∈ (G.closedNeighborFinset v)ᶜ, adjPosPart G u u) -
        (adjPosPart G v v)⁻¹ * ∑ u ∈ (G.closedNeighborFinset v)ᶜ, (adjPosPart G u v) ^ 2 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, vertexDeletedSchurPos_apply, ← sq]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_notMem_closedNeighborSet_eq G v (fun u ↦ adjPosPart G u u),
    sum_notMem_closedNeighborSet_eq G v (fun u ↦ (adjPosPart G u v) ^ 2)]

/-- Row-square partition identity for `B = adjAbsMatrix G`:
`deg(v) = B_{vv}² + ∑_{u ∈ N(v)} B_{uv}² + ∑_{u ∉ N[v]} B_{uv}²`. -/
theorem degree_eq_sq_adjAbsMatrix_add_sum (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.degree v : ℝ) =
      (adjAbsMatrix G v v) ^ 2 +
        (∑ u ∈ G.neighborFinset v, (adjAbsMatrix G u v) ^ 2) +
        ∑ u ∈ (G.closedNeighborFinset v)ᶜ, (adjAbsMatrix G u v) ^ 2 := by
  rw [← adjAbsMatrix_mul_self_apply_self, Matrix.mul_apply]
  have hsymm :
      (∑ u : V, adjAbsMatrix G v u * adjAbsMatrix G u v) =
        ∑ u : V, (adjAbsMatrix G u v) ^ 2 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [(isSymm_adjAbsMatrix G).apply u v, sq]
  rw [hsymm, ← Finset.sum_add_sum_compl (G.closedNeighborFinset v),
    G.closedNeighborFinset_def v, Finset.sum_insert (G.notMem_neighborFinset_self v)]

omit [DecidableEq V] in
private lemma sum_neighborFinset_eq_two_mul_sum_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → V → ℝ) (hf : ∀ u v, f u v = f v u) :
    (∑ v : V, ∑ u ∈ G.neighborFinset v, f u v) =
      2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hf⟩ e := by
  classical
  let S : Finset (Σ _ : V, V) := Finset.univ.sigma fun v ↦ G.neighborFinset v
  have hmaps : ∀ p ∈ S, s(p.2, p.1) ∈ G.edgeFinset := by
    intro p hp
    simp only [S, Finset.mem_sigma, Finset.mem_univ, G.mem_neighborFinset, true_and] at hp
    exact G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hp.symm)
  have hsigma :
      (∑ v : V, ∑ u ∈ G.neighborFinset v, f u v) = ∑ p ∈ S, f p.2 p.1 := by
    dsimp only [S]
    exact Finset.sum_sigma' Finset.univ (fun v ↦ G.neighborFinset v) (fun a b ↦ f b a)
  rw [hsigma, ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with | _ a b =>
  have hab : G.Adj a b := G.mem_edgeSet.mp (G.mem_edgeFinset.mp he)
  have hfib :
      S.filter (fun p ↦ s(p.2, p.1) = s(a, b)) =
        insert (⟨b, a⟩ : Σ _ : V, V) {⟨a, b⟩} := by
    ext ⟨v, u⟩
    simp only [S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, G.mem_neighborFinset,
      true_and, Sym2.eq_iff, Finset.mem_insert, Finset.mem_singleton, Sigma.mk.inj_iff,
      heq_eq_eq]
    constructor
    · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hab.symm, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨hab, Or.inr ⟨rfl, rfl⟩⟩
  have hne : (⟨b, a⟩ : Σ _ : V, V) ≠ ⟨a, b⟩ := by
    intro h
    exact hab.ne (Sigma.mk.inj_iff.mp h).1.symm
  rw [hfib, Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton,
    Sym2.lift_mk, hf b a]
  ring

/-- Summing `edgeAbsTerm` over all edges of `G` yields a nonnegative real number. -/
theorem sum_edgeFinset_edgeAbsTerm_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ ∑ e ∈ G.edgeFinset, Sym2.lift ⟨edgeAbsTerm G, edgeAbsTerm_symm G⟩ e := by
  refine Finset.sum_nonneg fun e he ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  exact edgeAbsTerm_nonneg G (G.mem_edgeSet.mp (G.mem_edgeFinset.mp he))

/-- For a connected graph `G` on at least `2` vertices, the edge sum of `edgeAbsTerm` equals
`(∑_v (deg(v) + 1) B_{vv}) + (∑_v B_{vv}⁻¹ ∑_{u ∉ N[v]} B_{uv}²) - 4 |E(G)|`. -/
theorem sum_edgeFinset_edgeAbsTerm_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    (∑ e ∈ G.edgeFinset, Sym2.lift ⟨edgeAbsTerm G, edgeAbsTerm_symm G⟩ e) =
      (∑ v : V, ((G.degree v : ℝ) + 1) * adjAbsMatrix G v v) +
        (∑ v : V, (adjAbsMatrix G v v)⁻¹ *
          ∑ u ∈ (G.closedNeighborFinset v)ᶜ, (adjAbsMatrix G u v) ^ 2) -
        4 * (G.edgeFinset.card : ℝ) := by
  have hdbl := sum_neighborFinset_eq_two_mul_sum_edgeFinset G (edgeAbsTerm G) (edgeAbsTerm_symm G)
  have hswap :
      (∑ v : V, ∑ u ∈ G.neighborFinset v,
          ((adjAbsMatrix G u u - 1) ^ 2 - (adjAbsMatrix G u v) ^ 2) / adjAbsMatrix G u u) =
        ∑ v : V, ∑ u ∈ G.neighborFinset v,
          ((adjAbsMatrix G v v - 1) ^ 2 - (adjAbsMatrix G u v) ^ 2) / adjAbsMatrix G v v := by
    have h1 :
        (∑ v : V, ∑ u ∈ G.neighborFinset v,
            ((adjAbsMatrix G u u - 1) ^ 2 - (adjAbsMatrix G u v) ^ 2) / adjAbsMatrix G u u) =
          ∑ v : V, ∑ u : V,
            if G.Adj v u then
              ((adjAbsMatrix G u u - 1) ^ 2 - (adjAbsMatrix G u v) ^ 2) / adjAbsMatrix G u u
            else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext u; simp [G.mem_neighborFinset]
    have h2 :
        (∑ u : V, ∑ v ∈ G.neighborFinset u,
            ((adjAbsMatrix G u u - 1) ^ 2 - (adjAbsMatrix G v u) ^ 2) / adjAbsMatrix G u u) =
          ∑ u : V, ∑ v : V,
            if G.Adj u v then
              ((adjAbsMatrix G u u - 1) ^ 2 - (adjAbsMatrix G v u) ^ 2) / adjAbsMatrix G u u
            else 0 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext v; simp [G.mem_neighborFinset]
    rw [h1, Finset.sum_comm]
    refine (Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_).trans h2.symm
    simp only [G.adj_comm u v, (isSymm_adjAbsMatrix G).apply u v]
  have hhalf :
      (∑ e ∈ G.edgeFinset, Sym2.lift ⟨edgeAbsTerm G, edgeAbsTerm_symm G⟩ e) =
        ∑ v : V, ∑ u ∈ G.neighborFinset v,
          ((adjAbsMatrix G v v - 1) ^ 2 - (adjAbsMatrix G u v) ^ 2) / adjAbsMatrix G v v := by
    have hsplit :
        (∑ v : V, ∑ u ∈ G.neighborFinset v, edgeAbsTerm G u v) =
          (∑ v : V, ∑ u ∈ G.neighborFinset v,
              ((adjAbsMatrix G u u - 1) ^ 2 - (adjAbsMatrix G u v) ^ 2) / adjAbsMatrix G u u) +
            ∑ v : V, ∑ u ∈ G.neighborFinset v,
              ((adjAbsMatrix G v v - 1) ^ 2 - (adjAbsMatrix G u v) ^ 2) / adjAbsMatrix G v v := by
      simp_rw [edgeAbsTerm_def, Finset.sum_add_distrib]
    linarith
  have hvertex :
      ∀ v : V,
        (∑ u ∈ G.neighborFinset v,
            ((adjAbsMatrix G v v - 1) ^ 2 - (adjAbsMatrix G u v) ^ 2) / adjAbsMatrix G v v) =
          ((G.degree v : ℝ) + 1) * adjAbsMatrix G v v - 2 * (G.degree v : ℝ) +
            (adjAbsMatrix G v v)⁻¹ *
              ∑ u ∈ (G.closedNeighborFinset v)ᶜ, (adjAbsMatrix G u v) ^ 2 := by
    intro v
    have hb : adjAbsMatrix G v v ≠ 0 := (adjAbsMatrix_diag_pos_of_connected G hconn hcard v).ne'
    have hrow := degree_eq_sq_adjAbsMatrix_add_sum G v
    have hsum_nbr :
        (∑ u ∈ G.neighborFinset v,
            ((adjAbsMatrix G v v - 1) ^ 2 - (adjAbsMatrix G u v) ^ 2) / adjAbsMatrix G v v) =
          ((G.degree v : ℝ) * (adjAbsMatrix G v v - 1) ^ 2 -
            ∑ u ∈ G.neighborFinset v, (adjAbsMatrix G u v) ^ 2) / adjAbsMatrix G v v := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
        G.card_neighborFinset_eq_degree, nsmul_eq_mul]
    rw [hsum_nbr, div_eq_iff hb]
    have hinv_cancel :
        (adjAbsMatrix G v v)⁻¹ *
            (∑ u ∈ (G.closedNeighborFinset v)ᶜ, (adjAbsMatrix G u v) ^ 2) *
            adjAbsMatrix G v v =
          ∑ u ∈ (G.closedNeighborFinset v)ᶜ, (adjAbsMatrix G u v) ^ 2 := by
      rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]
    linarith [hrow, hinv_cancel]
  have hdeg_sum : (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]
  rw [hhalf, Finset.sum_congr rfl fun v _ ↦ hvertex v, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hdeg_sum]
  ring

/-- For a connected graph `G` on at least `2` vertices,
`4 |E(G)| ≤ ∑_v (deg(v) + 1) B_{vv} + ∑_v B_{vv}⁻¹ ∑_{u ∉ N[v]} B_{uv}²`. -/
theorem four_mul_card_edgeFinset_le_sum_adjAbsMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    4 * (G.edgeFinset.card : ℝ) ≤
      (∑ v : V, ((G.degree v : ℝ) + 1) * adjAbsMatrix G v v) +
        ∑ v : V, (adjAbsMatrix G v v)⁻¹ *
          ∑ u ∈ (G.closedNeighborFinset v)ᶜ, (adjAbsMatrix G u v) ^ 2 := by
  linarith [sum_edgeFinset_edgeAbsTerm_nonneg G, sum_edgeFinset_edgeAbsTerm_eq G hconn hcard]

/-- Exact trace-sum identity expressing `2 * ∑_v tr(P_v)` in terms of `|V| * E(G)` and the
entries of `B = adjAbsMatrix G`. -/
theorem two_mul_sum_trace_vertexDeletedSchurPos_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * ∑ v : V, (vertexDeletedSchurPos G v).trace =
      (Fintype.card V : ℝ) * G.energy -
        (∑ v : V, ((G.degree v : ℝ) + 1) * adjAbsMatrix G v v) -
        ∑ v : V, (adjAbsMatrix G v v)⁻¹ *
          ∑ u ∈ (G.closedNeighborFinset v)ᶜ, (adjAbsMatrix G u v) ^ 2 := by
  have hdiag_double :
      (∑ v : V, ∑ u ∈ (G.closedNeighborFinset v)ᶜ, adjPosPart G u u) =
        ∑ u : V, ((Fintype.card V : ℝ) - ((G.degree u : ℝ) + 1)) * adjPosPart G u u := by
    have h1 :
        (∑ v : V, ∑ u ∈ (G.closedNeighborFinset v)ᶜ, adjPosPart G u u) =
          ∑ v : V, ∑ u : V,
            if u ∈ (G.closedNeighborFinset v)ᶜ then adjPosPart G u u else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.sum_filter, Finset.filter_univ_mem]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hcomm :
        (∑ v : V, if u ∈ (G.closedNeighborFinset v)ᶜ then adjPosPart G u u else 0) =
          ∑ v ∈ (G.closedNeighborFinset u)ᶜ, adjPosPart G u u := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
        G.mem_closedNeighborFinset, not_or, ne_comm, G.adj_comm]
    have hcard_u : 1 + G.degree u ≤ Fintype.card V := one_add_degree_le_card G u
    have hcast :
        ((G.closedNeighborFinset u)ᶜ.card : ℝ) =
          (Fintype.card V : ℝ) - ((G.degree u : ℝ) + 1) := by
      rw [card_compl_closedNeighborFinset]
      have hnat : Fintype.card V - 1 - G.degree u + (G.degree u + 1) = Fintype.card V := by omega
      have hreal :
          ((Fintype.card V - 1 - G.degree u : ℕ) : ℝ) + ((G.degree u : ℝ) + 1) =
            (Fintype.card V : ℝ) := by exact_mod_cast hnat
      linarith
    rw [hcomm, Finset.sum_const, nsmul_eq_mul, hcast]
  have hdiag_eval :
      2 * (∑ u : V, ((Fintype.card V : ℝ) - ((G.degree u : ℝ) + 1)) * adjPosPart G u u) =
        (Fintype.card V : ℝ) * G.energy -
          ∑ v : V, ((G.degree v : ℝ) + 1) * adjAbsMatrix G v v := by
    have htr : 2 * ∑ u : V, adjPosPart G u u = G.energy := by
      simpa only [Matrix.trace, Matrix.diag_apply] using two_mul_trace_adjPosPart_eq_energy G
    have hB :
        (∑ u : V, ((G.degree u : ℝ) + 1) * (2 * adjPosPart G u u)) =
          ∑ u : V, ((G.degree u : ℝ) + 1) * adjAbsMatrix G u u := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [adjPosPart_apply_self]; ring
    have hexpand :
        2 * (∑ u : V, ((Fintype.card V : ℝ) - ((G.degree u : ℝ) + 1)) * adjPosPart G u u) =
          (Fintype.card V : ℝ) * (2 * ∑ u : V, adjPosPart G u u) -
            ∑ u : V, ((G.degree u : ℝ) + 1) * (2 * adjPosPart G u u) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ by ring
    rw [hexpand, htr, hB]
  have hoff_eval :
      ∀ v : V,
        2 * ((adjPosPart G v v)⁻¹ *
            ∑ u ∈ (G.closedNeighborFinset v)ᶜ, (adjPosPart G u v) ^ 2) =
          (adjAbsMatrix G v v)⁻¹ *
            ∑ u ∈ (G.closedNeighborFinset v)ᶜ, (adjAbsMatrix G u v) ^ 2 := by
    intro v
    have hsq_sum :
        (∑ u ∈ (G.closedNeighborFinset v)ᶜ, (adjPosPart G u v) ^ 2) =
          (1 / 4 : ℝ) * ∑ u ∈ (G.closedNeighborFinset v)ᶜ, (adjAbsMatrix G u v) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu' : u ∉ G.closedNeighborSet v := by
        simp only [Finset.mem_compl, G.mem_closedNeighborFinset,
          G.mem_closedNeighborSet] at hu ⊢
        exact hu
      rw [adjPosPart_apply_of_notMem_closedNeighborSet G hu']
      ring
    rw [adjPosPart_apply_self, mul_inv, hsq_sum]
    ring
  simp_rw [trace_vertexDeletedSchurPos]
  rw [Finset.sum_sub_distrib, mul_sub, hdiag_double, hdiag_eval, Finset.mul_sum,
    Finset.sum_congr rfl fun v _ ↦ hoff_eval v]

/-- For any connected graph `G` on at least `2` vertices,
`2 * ∑_v tr(P_v) ≤ |V| * E(G) - 4 * |E(G)|`. -/
theorem two_mul_sum_trace_vertexDeletedSchurPos_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    2 * ∑ v : V, (vertexDeletedSchurPos G v).trace ≤
      (Fintype.card V : ℝ) * G.energy - 4 * (G.edgeFinset.card : ℝ) := by
  linarith [two_mul_sum_trace_vertexDeletedSchurPos_eq G,
    four_mul_card_edgeFinset_le_sum_adjAbsMatrix G hconn hcard]

end TraceSumBound

/-! ### 5. Neighbourhood Deletion Inequality -/

section DeletionInequality

/-- Connected case of the neighbourhood deletion inequality on at least `2` vertices:
`4 |E(G)| + ∑_v E(G - N[v]) ≤ |V| * E(G)`. -/
theorem neighbourhood_deletion_inequality_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) :
    4 * (G.edgeFinset.card : ℝ) + ∑ v : V, (G.deleteClosedNeighborhood v).energy ≤
      (Fintype.card V : ℝ) * G.energy := by
  have hsum :
      (∑ v : V, (G.deleteClosedNeighborhood v).energy) ≤
        2 * ∑ v : V, (vertexDeletedSchurPos G v).trace := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ ↦
      energy_deleteClosedNeighborhood_le_two_mul_trace G hconn hcard v
  linarith [two_mul_sum_trace_vertexDeletedSchurPos_le G hconn hcard]

/-- Preservation of the neighbourhood deletion inequality under disjoint graph sums `G₁ ⊕g G₂`. -/
theorem neighbourhood_deletion_inequality_sum {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h₁ : 4 * (G₁.edgeFinset.card : ℝ) + ∑ v : V₁, (G₁.deleteClosedNeighborhood v).energy ≤
      (Fintype.card V₁ : ℝ) * G₁.energy)
    (h₂ : 4 * (G₂.edgeFinset.card : ℝ) + ∑ w : V₂, (G₂.deleteClosedNeighborhood w).energy ≤
      (Fintype.card V₂ : ℝ) * G₂.energy) :
    4 * ((G₁ ⊕g G₂).edgeFinset.card : ℝ) +
      ∑ x : V₁ ⊕ V₂, ((G₁ ⊕g G₂).deleteClosedNeighborhood x).energy ≤
      (Fintype.card (V₁ ⊕ V₂) : ℝ) * (G₁ ⊕g G₂).energy := by
  have hm : ((G₁ ⊕g G₂).edgeFinset.card : ℝ) =
      (G₁.edgeFinset.card : ℝ) + (G₂.edgeFinset.card : ℝ) := by
    have hcard : (G₁ ⊕g G₂).edgeFinset.card = G₁.edgeFinset.card + G₂.edgeFinset.card := by
      convert SimpleGraph.card_edgeFinset_sum
    rw [hcard, Nat.cast_add]
  have hn : (Fintype.card (V₁ ⊕ V₂) : ℝ) =
      (Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ) := by
    rw [Fintype.card_sum, Nat.cast_add]
  have hdel :
      (∑ x : V₁ ⊕ V₂, ((G₁ ⊕g G₂).deleteClosedNeighborhood x).energy) =
        (∑ v : V₁, (G₁.deleteClosedNeighborhood v).energy) +
          (Fintype.card V₁ : ℝ) * G₂.energy +
          ((Fintype.card V₂ : ℝ) * G₁.energy +
            ∑ w : V₂, (G₂.deleteClosedNeighborhood w).energy) := by
    rw [Fintype.sum_sum_type]
    have hl :
        (∑ v : V₁, ((G₁ ⊕g G₂).deleteClosedNeighborhood (Sum.inl v)).energy) =
          (∑ v : V₁, (G₁.deleteClosedNeighborhood v).energy) +
            (Fintype.card V₁ : ℝ) * G₂.energy := by
      have heq :
          (∑ v : V₁, ((G₁ ⊕g G₂).deleteClosedNeighborhood (Sum.inl v)).energy) =
            ∑ v : V₁, ((G₁.deleteClosedNeighborhood v).energy + G₂.energy) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        convert energy_deleteClosedNeighborhood_sum_inl G₁ G₂ v
      rw [heq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hr :
        (∑ w : V₂, ((G₁ ⊕g G₂).deleteClosedNeighborhood (Sum.inr w)).energy) =
          (Fintype.card V₂ : ℝ) * G₁.energy +
            ∑ w : V₂, (G₂.deleteClosedNeighborhood w).energy := by
      have heq :
          (∑ w : V₂, ((G₁ ⊕g G₂).deleteClosedNeighborhood (Sum.inr w)).energy) =
            ∑ w : V₂, (G₁.energy + (G₂.deleteClosedNeighborhood w).energy) := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        convert energy_deleteClosedNeighborhood_sum_inr G₁ G₂ w
      rw [heq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hl, hr]
  rw [hm, hn, energy_sum, hdel]
  linarith

/-- Graph energy of `G - N[v]` is preserved along any graph isomorphism `e : G ≃g H`. -/
theorem energy_deleteClosedNeighborhood_iso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (v : V) :
    (G.deleteClosedNeighborhood v).energy = (H.deleteClosedNeighborhood (e v)).energy :=
  (e.deleteClosedNeighborhood v).energy_eq

/-- The sum of closed-neighbourhood-deleted energies `∑_v E(G - N[v])` is invariant under graph
isomorphism. -/
theorem sum_energy_deleteClosedNeighborhood_iso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    (∑ v : V, (G.deleteClosedNeighborhood v).energy) =
      ∑ w : W, (H.deleteClosedNeighborhood w).energy :=
  Fintype.sum_equiv e.toEquiv _ _ fun v ↦ energy_deleteClosedNeighborhood_iso e v

/-- Isomorphism invariance of the neighbourhood deletion inequality. -/
theorem neighbourhood_deletion_inequality_iff_of_iso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    (4 * (G.edgeFinset.card : ℝ) + ∑ v : V, (G.deleteClosedNeighborhood v).energy ≤
      (Fintype.card V : ℝ) * G.energy) ↔
    (4 * (H.edgeFinset.card : ℝ) + ∑ w : W, (H.deleteClosedNeighborhood w).energy ≤
      (Fintype.card W : ℝ) * H.energy) := by
  rw [e.card_edgeFinset_eq, sum_energy_deleteClosedNeighborhood_iso e,
    Fintype.card_congr e.toEquiv, e.energy_eq]

/-- Transporting the neighbourhood deletion inequality across `e : G ≃g H`. -/
theorem neighbourhood_deletion_inequality_of_iso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H)
    (hH : 4 * (H.edgeFinset.card : ℝ) + ∑ w : W, (H.deleteClosedNeighborhood w).energy ≤
      (Fintype.card W : ℝ) * H.energy) :
    4 * (G.edgeFinset.card : ℝ) + ∑ v : V, (G.deleteClosedNeighborhood v).energy ≤
      (Fintype.card V : ℝ) * G.energy :=
  (neighbourhood_deletion_inequality_iff_of_iso e).mpr hH

private lemma card_edgeFinset_eq_zero_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : G.edgeFinset.card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := G.mem_edgeSet.mp (G.mem_edgeFinset.mp he)
  exact G.loopless.irrefl u (Subsingleton.elim v u ▸ huv)

private lemma energy_eq_zero_of_subsingleton {V : Type*} [Fintype V] [DecidableEq V]
    [Subsingleton V] (G : SimpleGraph V) [DecidableRel G.Adj] : G.energy = 0 :=
  G.energy_eq_zero_iff_card_edgeFinset_eq_zero.mpr (card_edgeFinset_eq_zero_of_subsingleton G)

private lemma neighbourhood_deletion_inequality_aux.{u} :
    ∀ (n : ℕ) {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n →
      4 * (G.edgeFinset.card : ℝ) + ∑ v : V, (G.deleteClosedNeighborhood v).energy ≤
        (Fintype.card V : ℝ) * G.energy := by
  intro n
  refine Nat.strongRecOn
    (motive := fun n ↦ ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n →
      4 * (G.edgeFinset.card : ℝ) + ∑ v : V, (G.deleteClosedNeighborhood v).energy ≤
        (Fintype.card V : ℝ) * G.energy)
    n fun m ih {V} _ _ G _ hm ↦ ?_
  by_cases hcard : Fintype.card V < 2
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hdel_zero : ∀ v : V, (G.deleteClosedNeighborhood v).energy = 0 := by
      intro v
      have hsub_del : Subsingleton {u : V // u ∉ G.closedNeighborSet v} :=
        ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
      exact energy_eq_zero_of_subsingleton (G.deleteClosedNeighborhood v)
    rw [card_edgeFinset_eq_zero_of_subsingleton G, energy_eq_zero_of_subsingleton G,
      Finset.sum_eq_zero fun v _ ↦ hdel_zero v]
    norm_num
  · push Not at hcard
    by_cases hconn : G.Connected
    · exact neighbourhood_deletion_inequality_of_connected G hconn hcard
    · obtain ⟨U, _, hU_pos, hU_lt, ⟨e⟩⟩ := exists_iso_sum_of_not_connected G hcard hconn
      have hcard_sum : Fintype.card U + Fintype.card ↑Uᶜ = Fintype.card V := by
        rw [← Fintype.card_sum]
        exact Fintype.card_congr (Equiv.Set.sumCompl U)
      have ih₁ := ih (Fintype.card U) (hm ▸ hU_lt) (G.induce U) rfl
      have ih₂ := ih (Fintype.card ↑Uᶜ) (by omega) (G.induce Uᶜ) rfl
      exact neighbourhood_deletion_inequality_of_iso e
        (neighbourhood_deletion_inequality_sum (G.induce U) (G.induce Uᶜ) ih₁ ih₂)

/-- **Neighbourhood deletion inequality**: for every finite simple graph `G`,
`4 * |E(G)| + ∑_{v ∈ V} E(G - N[v]) ≤ |V| * E(G)`. -/
theorem neighbourhood_deletion_inequality {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    4 * (G.edgeFinset.card : ℝ) + ∑ v : V, (G.deleteClosedNeighborhood v).energy ≤
      (Fintype.card V : ℝ) * G.energy :=
  neighbourhood_deletion_inequality_aux (Fintype.card V) G rfl

end DeletionInequality

end Papers.arxiv_2607_19817
