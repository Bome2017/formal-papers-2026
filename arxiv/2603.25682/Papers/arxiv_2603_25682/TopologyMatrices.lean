module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kubra Aksoy, Adnan Rashid, Osman Hasan,
   Sofiene Tahar, "On the Formalization of Network Topology Matrices in HOL", arXiv:2603.25682
   (v1), https://arxiv.org/abs/2603.25682v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import Papers.arxiv_2603_25682.NetworkSystems

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adjacency, Degree, and Laplacian Matrices of Weighted Directed Networks

Formalizes Section `\label{sec5adl}` of Aksoy–Rashid–Hasan–Tahar (`arXiv:2603.25682v1`):
adjacency, out-degree, in-degree, and Laplacian matrices of weighted directed graphs (`WdgSys`,
`BinaryWdgSys`, `SymWdgSys`), bridging directly to `Matrix.outWeight`, `Matrix.inWeight`,
`Matrix.IsWeightBalanced`, `Matrix.outLaplacian`, `Matrix.IsZMatrix`, and `Digraph.adjMatrix`.

Also records Case-1 counterexamples and sharp repairs for three informal matrix/index equations
in `NTM.tex` (`placeholder` at `NTM.tex:542`, `helper1` at `NTM.tex:612`, and `helper3` at
`NTM.tex:615`), matching the paper's valid Isabelle formulations (`laplacian_index`,
`mult_transp_ones_sq_mat`, and `mult_lap_transp_ones_eq_diff_deg`).

## Main declarations

- `Papers.arxiv_2603_25682.adjacencyMat`, `WdgSys.adjMat`, `WdgSys.adj_alt`,
  `BinaryWdgSys.binary_is_wei_1`, `BinaryWdgSys.adjMat_eq_toFinDigraph_adjMatrix`,
  `SymWdgSys.adjmat_sym`.
- `Papers.arxiv_2603_25682.weiOutdegree`, `weiIndegree`, `weiOutdeg`, `weiIndeg`,
  `WdgSys.wei_out_adj`, `WdgSys.wei_in_adj`, `outDegreeMat`, `inDegreeMat`,
  `WdgSys.out_deg_mat_wei_out`, `WdgSys.in_deg_mat_wei_in`, `WdgSys.wei_balanced_in_out_deg`.
- `Papers.arxiv_2603_25682.laplacianMat`, `WdgSys.lapMat`, `WdgSys.lapMat_eq_outLaplacian`,
  `WdgSys.laplacian_index`, `WdgSys.zero_row_sums`, `WdgSys.zero_col_sums`,
  `SymWdgSys.laplacian_mat_sym`, `IsLaplacian`, `WdgSys.L_laplacian`.
- `Papers.arxiv_2603_25682.erratum_laplacian_diag_edgeCount_ne`,
  `erratum_allOnes_transpose_mul_lap_ne`, `erratum_lap_transpose_mul_allOnes_ne`.

## Source correspondence

- `NTM.tex:332–429`: Definition `\label{DEF:adj}`, `adjacency_mat`, `adj_alt`, `binary_is_wei_1`,
  `adjmat_sym`, `wei_outdegree`, `wei_indegree`, `wei_out_adj`, `wei_in_adj`.
- `NTM.tex:437–521`: Definition `\label{DEF:dindout}`, `outhelper`, `out_degree_mat`, `inhelper`,
  `in_degree_mat`, `out_deg_mat_wei_out`, `in_deg_mat_wei_in`, `wei_balanced_in_out_deg`.
- `NTM.tex:528–700`, Table `\label{tablemmacol}`: Definition `\label{DEF:LAPMAT}`,
  `laplacian_mat`, `L_mat`, `laplacian_index`, `zero_row_sums`, `zero_col_sums`,
  `mult_transp_ones_sq_mat`, `mult_lap_transp_ones_eq_diff_deg`, `diag_sq_mult_allone_mat`,
  `laplacian_mat_sym`, Definition `\label{DEF:isLAPMAT}`, `is_laplacian`, `L_laplacian`.

## Formalization Notes

- `NTM.tex:542`: upper sum index `n` (edge count) should be `m` (node
  count); disproved by `erratum_laplacian_diag_edgeCount_ne` and repaired by
  `WdgSys.laplacian_index`.
- `NTM.tex:612`: `\mathbb{J}_m^T \mathcal{L} = \mathcal{L}^T \mathbb{J}_m`
  fails whenever column sums of `\mathcal{L}` are not uniform; disproved by
  `erratum_allOnes_transpose_mul_lap_ne` and repaired by `mult_transp_ones_sq_mat`.
- `NTM.tex:615`: `\mathcal{L}^T \mathbb{J}_m = \mathcal{D}_{out} -
  \mathcal{D}_{in}` fails off the diagonal when `\mathcal{D}_{out} \neq \mathcal{D}_{in}`;
  disproved by `erratum_lap_transpose_mul_allOnes_ne` and repaired by
  `WdgSys.mult_lap_transp_ones_eq_diff_deg` / `WdgSys.lap_transpose_mul_allOnes_eq`.
-/

public section

namespace Papers.arxiv_2603_25682

open scoped Matrix

/-! ### 1. Adjacency Matrices and Weighted Degrees -/

section Adjacency

/-- Adjacency matrix of a directed graph with ordered node list `Ns`, edge list `Es`, and weight
map `wei : α × α → R` (`adjacency_mat` in the source). -/
def adjacencyMat {α R : Type*} [Zero R] [DecidableEq α] (Ns : List α) (Es : List (α × α))
    (wei : α × α → R) : Matrix (Fin Ns.length) (Fin Ns.length) R :=
  Matrix.of fun i j ↦ if (Ns[i], Ns[j]) ∈ Es then wei (Ns[i], Ns[j]) else 0

theorem adjacencyMat_def {α R : Type*} [Zero R] [DecidableEq α] (Ns : List α) (Es : List (α × α))
    (wei : α × α → R) :
    adjacencyMat Ns Es wei =
      Matrix.of fun i j ↦ if (Ns[i], Ns[j]) ∈ Es then wei (Ns[i], Ns[j]) else 0 := (rfl)

@[simp]
theorem adjacencyMat_apply {α R : Type*} [Zero R] [DecidableEq α] (Ns : List α) (Es : List (α × α))
    (wei : α × α → R) (i j : Fin Ns.length) :
    adjacencyMat Ns Es wei i j = if (Ns[i], Ns[j]) ∈ Es then wei (Ns[i], Ns[j]) else 0 := by
  simp [adjacencyMat_def]

/-- Explicit weighted out-degree of node `u` summed over the node list `Ns` (`wei_outdegree`). -/
def weiOutdegree {α R : Type*} [Zero R] [AddCommMonoid R] [DecidableEq α]
    (Ns : List α) (Es : List (α × α)) (wei : α × α → R) (u : α) : R :=
  ∑ j : Fin Ns.length, if (u, Ns[j]) ∈ Es then wei (u, Ns[j]) else 0

theorem weiOutdegree_def {α R : Type*} [Zero R] [AddCommMonoid R] [DecidableEq α]
    (Ns : List α) (Es : List (α × α)) (wei : α × α → R) (u : α) :
    weiOutdegree Ns Es wei u =
      ∑ j : Fin Ns.length, if (u, Ns[j]) ∈ Es then wei (u, Ns[j]) else 0 := (rfl)

/-- Explicit weighted in-degree of node `v` summed over the node list `Ns` (`wei_indegree`). -/
def weiIndegree {α R : Type*} [Zero R] [AddCommMonoid R] [DecidableEq α]
    (Ns : List α) (Es : List (α × α)) (wei : α × α → R) (v : α) : R :=
  ∑ j : Fin Ns.length, if (Ns[j], v) ∈ Es then wei (Ns[j], v) else 0

theorem weiIndegree_def {α R : Type*} [Zero R] [AddCommMonoid R] [DecidableEq α]
    (Ns : List α) (Es : List (α × α)) (wei : α × α → R) (v : α) :
    weiIndegree Ns Es wei v =
      ∑ j : Fin Ns.length, if (Ns[j], v) ∈ Es then wei (Ns[j], v) else 0 := (rfl)

/-- Implicit weighted out-degree of node `u` summed over the edge list `Es` (`wei_outdeg`). -/
def weiOutdeg {α R : Type*} [Zero R] [AddCommMonoid R] [DecidableEq α]
    (Es : List (α × α)) (wei : α × α → R) (u : α) : R :=
  ∑ k : Fin Es.length, if (Es[k]).1 = u then wei (Es[k]) else 0

theorem weiOutdeg_def {α R : Type*} [Zero R] [AddCommMonoid R] [DecidableEq α]
    (Es : List (α × α)) (wei : α × α → R) (u : α) :
    weiOutdeg Es wei u = ∑ k : Fin Es.length, if (Es[k]).1 = u then wei (Es[k]) else 0 := (rfl)

/-- Implicit weighted in-degree of node `v` summed over the edge list `Es` (`wei_indeg`). -/
def weiIndeg {α R : Type*} [Zero R] [AddCommMonoid R] [DecidableEq α]
    (Es : List (α × α)) (wei : α × α → R) (v : α) : R :=
  ∑ k : Fin Es.length, if (Es[k]).2 = v then wei (Es[k]) else 0

theorem weiIndeg_def {α R : Type*} [Zero R] [AddCommMonoid R] [DecidableEq α]
    (Es : List (α × α)) (wei : α × α → R) (v : α) :
    weiIndeg Es wei v = ∑ k : Fin Es.length, if (Es[k]).2 = v then wei (Es[k]) else 0 := (rfl)

/-- Node `u` is weight-balanced if its weighted out-degree equals its weighted in-degree
(`weight_balanced`). -/
def weightBalanced {α R : Type*} [Zero R] [AddCommMonoid R] [DecidableEq α]
    (Ns : List α) (Es : List (α × α)) (wei : α × α → R) (u : α) : Prop :=
  weiOutdegree Ns Es wei u = weiIndegree Ns Es wei u

theorem weightBalanced_def {α R : Type*} [Zero R] [AddCommMonoid R] [DecidableEq α]
    (Ns : List α) (Es : List (α × α)) (wei : α × α → R) (u : α) :
    weightBalanced Ns Es wei u ↔ weiOutdegree Ns Es wei u = weiIndegree Ns Es wei u := Iff.rfl

@[simp]
theorem weightBalanced_iff {α R : Type*} [Zero R] [AddCommMonoid R] [DecidableEq α]
    (Ns : List α) (Es : List (α × α)) (wei : α × α → R) (u : α) :
    weightBalanced Ns Es wei u ↔ weiOutdegree Ns Es wei u = weiIndegree Ns Es wei u := Iff.rfl

end Adjacency

namespace WdgSys

variable {α : Type*} [DecidableEq α] (G : WdgSys α)

/-- Real adjacency matrix `A` of a weighted directed graph `G` (`\mathcal{A}` in `wdg_sys`). -/
def adjMat : Matrix (Fin G.nodes.length) (Fin G.nodes.length) ℝ :=
  adjacencyMat G.nodes G.edges G.wei

theorem adjMat_def : G.adjMat = adjacencyMat G.nodes G.edges G.wei := (rfl)

@[simp]
theorem adjMat_apply (i j : Fin G.nodes.length) :
    G.adjMat i j = G.wei (G.nodes[i], G.nodes[j]) := by
  rw [adjMat_def, adjacencyMat_apply]
  split_ifs with h
  · rfl
  · exact ((G.zero (G.nodes[i]) (G.nodes[j])).mp h).symm

/-- Alternate characterization of `G.adjMat` directly via `G.wei` (`adj_alt`). -/
theorem adj_alt : G.adjMat = Matrix.of fun i j ↦ G.wei (G.nodes[i], G.nodes[j]) := by
  ext i j; simp

/-- `G.adjMat` is an entrywise nonnegative weight matrix (`Matrix.IsNonnegWeightMatrix`). -/
theorem isNonnegWeightMatrix_adjMat : G.adjMat.IsNonnegWeightMatrix := fun i j ↦ by
  simp only [adjMat_apply]; exact G.wei_nonneg _ _

/-- Equivalence between explicit and implicit weighted out-degrees
(`wei_outdeg = wei_outdegree`). -/
theorem weiOutdeg_eq_weiOutdegree (u : α) :
    weiOutdeg G.edges G.wei u = weiOutdegree G.nodes G.edges G.wei u := by
  rw [weiOutdeg_def, weiOutdegree_def]
  simp only [← Finset.sum_filter]
  refine Finset.sum_bij'
    (fun k _ ↦ ⟨G.nodes.idxOf (G.edges[k]).2,
      List.idxOf_lt_length_of_mem (G.network_wf _ (List.getElem_mem k.isLt)).2⟩)
    (fun j hj ↦ ⟨G.edges.idxOf (u, G.nodes[j]),
      List.idxOf_lt_length_of_mem (Finset.mem_filter.mp hj).2⟩)
    (fun k hk ↦ ?_) (fun j hj ↦ ?_) (fun k hk ↦ ?_) (fun j hj ↦ ?_) (fun k hk ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    have hmem2 := (G.network_wf _ (List.getElem_mem k.isLt)).2
    simp only [Fin.getElem_fin, List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem2)]
    rw [← hk]
    exact List.getElem_mem k.isLt
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.getElem_fin] at hj ⊢
    rw [List.getElem_idxOf (List.idxOf_lt_length_of_mem hj)]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hmem2 := (G.network_wf _ (List.getElem_mem k.isLt)).2
    ext
    dsimp only
    simp only [Fin.getElem_fin] at hk ⊢
    rw [List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem2)]
    have he : (u, (G.edges[(k : ℕ)]).2) = G.edges[(k : ℕ)] := Prod.ext hk.symm rfl
    rw [he]
    exact G.no_multi_edg.idxOf_getElem k k.isLt
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    ext
    dsimp only
    simp only [Fin.getElem_fin] at hj ⊢
    rw [List.getElem_idxOf (List.idxOf_lt_length_of_mem hj)]
    exact G.distincts.idxOf_getElem j j.isLt
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hmem2 := (G.network_wf _ (List.getElem_mem k.isLt)).2
    simp only [Fin.getElem_fin, List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem2)]
    exact congrArg G.wei (Prod.ext hk rfl)

/-- Equivalence between explicit and implicit weighted in-degrees (`wei_indeg = wei_indegree`). -/
theorem weiIndeg_eq_weiIndegree (v : α) :
    weiIndeg G.edges G.wei v = weiIndegree G.nodes G.edges G.wei v := by
  rw [weiIndeg_def, weiIndegree_def]
  simp only [← Finset.sum_filter]
  refine Finset.sum_bij'
    (fun k _ ↦ ⟨G.nodes.idxOf (G.edges[k]).1,
      List.idxOf_lt_length_of_mem (G.network_wf _ (List.getElem_mem k.isLt)).1⟩)
    (fun j hj ↦ ⟨G.edges.idxOf (G.nodes[j], v),
      List.idxOf_lt_length_of_mem (Finset.mem_filter.mp hj).2⟩)
    (fun k hk ↦ ?_) (fun j hj ↦ ?_) (fun k hk ↦ ?_) (fun j hj ↦ ?_) (fun k hk ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    have hmem1 := (G.network_wf _ (List.getElem_mem k.isLt)).1
    simp only [Fin.getElem_fin, List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem1)]
    rw [← hk]
    exact List.getElem_mem k.isLt
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.getElem_fin] at hj ⊢
    rw [List.getElem_idxOf (List.idxOf_lt_length_of_mem hj)]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hmem1 := (G.network_wf _ (List.getElem_mem k.isLt)).1
    ext
    dsimp only
    simp only [Fin.getElem_fin] at hk ⊢
    rw [List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem1)]
    have he : ((G.edges[(k : ℕ)]).1, v) = G.edges[(k : ℕ)] := Prod.ext rfl hk.symm
    rw [he]
    exact G.no_multi_edg.idxOf_getElem k k.isLt
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    ext
    dsimp only
    simp only [Fin.getElem_fin] at hj ⊢
    rw [List.getElem_idxOf (List.idxOf_lt_length_of_mem hj)]
    exact G.distincts.idxOf_getElem j j.isLt
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hmem1 := (G.network_wf _ (List.getElem_mem k.isLt)).1
    simp only [Fin.getElem_fin, List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem1)]
    exact congrArg G.wei (Prod.ext rfl hk)

/-- Weighted out-degree equals the row sum of the adjacency matrix (`wei_out_adj`), matching
`Matrix.outWeight`. -/
theorem wei_out_adj (i : Fin G.nodes.length) :
    weiOutdegree G.nodes G.edges G.wei (G.nodes[i]) = ∑ j : Fin G.nodes.length, G.adjMat i j := by
  rw [weiOutdegree_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [adjMat_def, adjacencyMat_apply]

/-- Weighted out-degree of `G.nodes[i]` coincides with `G.adjMat.outWeight i`. -/
theorem weiOutdegree_eq_outWeight (i : Fin G.nodes.length) :
    weiOutdegree G.nodes G.edges G.wei (G.nodes[i]) = G.adjMat.outWeight i := by
  rw [Matrix.outWeight_def, G.wei_out_adj i]

/-- Weighted in-degree equals the row sum of `G.adjMatᵀ` (`wei_in_adj`), matching
`Matrix.inWeight`. -/
theorem wei_in_adj (i : Fin G.nodes.length) :
    weiIndegree G.nodes G.edges G.wei (G.nodes[i]) = ∑ j : Fin G.nodes.length, G.adjMatᵀ i j := by
  rw [weiIndegree_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.transpose_apply, adjMat_def, adjacencyMat_apply]

/-- Weighted in-degree of `G.nodes[i]` coincides with `G.adjMat.inWeight i`. -/
theorem weiIndegree_eq_inWeight (i : Fin G.nodes.length) :
    weiIndegree G.nodes G.edges G.wei (G.nodes[i]) = G.adjMat.inWeight i := by
  rw [Matrix.inWeight_def]; simpa [Matrix.transpose_apply] using G.wei_in_adj i

end WdgSys

namespace BinaryWdgSys

variable {α : Type*} [DecidableEq α] (G : BinaryWdgSys α)

/-- In a binary weighted directed graph, the adjacency matrix is a `0`–`1` indicator matrix
(`binary_is_wei_1`). -/
theorem binary_is_wei_1 :
    G.adjMat = Matrix.of fun i j ↦ if (G.nodes[i], G.nodes[j]) ∈ G.edges then (1 : ℝ) else 0 := by
  ext i j
  rw [WdgSys.adjMat_def, adjacencyMat_apply, Matrix.of_apply]
  by_cases h : (G.nodes[i], G.nodes[j]) ∈ G.edges
  · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim), ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
    exact G.wei_1 _ h
  · rw [ite_eq_right_iff.mpr (fun hm ↦ (h hm).elim), ite_eq_right_iff.mpr (fun hm ↦ (h hm).elim)]

/-- The adjacency matrix of `G : BinaryWdgSys α` equals `G.toFinDigraph.adjMatrix ℝ`. -/
theorem adjMat_eq_toFinDigraph_adjMatrix :
    G.adjMat = G.toFinDigraph.adjMatrix ℝ := by
  classical
  ext i j
  rw [binary_is_wei_1, Matrix.of_apply, Digraph.adjMatrix_apply, NetwSys.toFinDigraph_adj]
  split_ifs <;> rfl

end BinaryWdgSys

namespace SymWdgSys

variable {α : Type*} [DecidableEq α] (G : SymWdgSys α)

/-- The adjacency matrix of a symmetric weighted directed graph is symmetric (`adjmat_sym`). -/
theorem adjmat_sym : G.adjMat.IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, WdgSys.adjMat_apply, WdgSys.adjMat_apply]
  by_cases h : (G.nodes[j], G.nodes[i]) ∈ G.edges
  · exact G.sym_weight (G.nodes[j], G.nodes[i]) h
  · have h' : (G.nodes[i], G.nodes[j]) ∉ G.edges :=
      fun hmem ↦ h (G.symmetric (G.nodes[i], G.nodes[j]) hmem)
    rw [(G.zero _ _).mp h, (G.zero _ _).mp h']

end SymWdgSys

/-! ### 2. Degree Matrices -/

section DegreeMatrices

/-- Helper matrix `A * J_m` for out-degree computation (`outhelper`). -/
def outhelper {α R : Type*} [Semiring R] [DecidableEq α] (Ns : List α) (Es : List (α × α))
    (wei : α × α → R) : Matrix (Fin Ns.length) (Fin Ns.length) R :=
  adjacencyMat Ns Es wei * allOnes Ns.length R

theorem outhelper_def {α R : Type*} [Semiring R] [DecidableEq α] (Ns : List α) (Es : List (α × α))
    (wei : α × α → R) :
    outhelper Ns Es wei = adjacencyMat Ns Es wei * allOnes Ns.length R := (rfl)

/-- Helper matrix `Aᵀ * J_m` for in-degree computation (`inhelper`). -/
def inhelper {α R : Type*} [Semiring R] [DecidableEq α] (Ns : List α) (Es : List (α × α))
    (wei : α × α → R) : Matrix (Fin Ns.length) (Fin Ns.length) R :=
  (adjacencyMat Ns Es wei)ᵀ * allOnes Ns.length R

theorem inhelper_def {α R : Type*} [Semiring R] [DecidableEq α] (Ns : List α) (Es : List (α × α))
    (wei : α × α → R) :
    inhelper Ns Es wei = (adjacencyMat Ns Es wei)ᵀ * allOnes Ns.length R := (rfl)

/-- Out-degree diagonal matrix `diag (A * J_m)` (`out_degree_mat`). -/
def outDegreeMat {α R : Type*} [Semiring R] [DecidableEq α] (Ns : List α) (Es : List (α × α))
    (wei : α × α → R) : Matrix (Fin Ns.length) (Fin Ns.length) R :=
  diagMatrix (outhelper Ns Es wei)

theorem outDegreeMat_def {α R : Type*} [Semiring R] [DecidableEq α] (Ns : List α)
    (Es : List (α × α)) (wei : α × α → R) :
    outDegreeMat Ns Es wei = diagMatrix (outhelper Ns Es wei) := (rfl)

/-- In-degree diagonal matrix `diag (Aᵀ * J_m)` (`in_degree_mat`). -/
def inDegreeMat {α R : Type*} [Semiring R] [DecidableEq α] (Ns : List α) (Es : List (α × α))
    (wei : α × α → R) : Matrix (Fin Ns.length) (Fin Ns.length) R :=
  diagMatrix (inhelper Ns Es wei)

theorem inDegreeMat_def {α R : Type*} [Semiring R] [DecidableEq α] (Ns : List α)
    (Es : List (α × α)) (wei : α × α → R) :
    inDegreeMat Ns Es wei = diagMatrix (inhelper Ns Es wei) := (rfl)

@[simp]
theorem outDegreeMat_apply {α R : Type*} [Semiring R] [DecidableEq α] (Ns : List α)
    (Es : List (α × α)) (wei : α × α → R) (i j : Fin Ns.length) :
    outDegreeMat Ns Es wei i j = if i = j then weiOutdegree Ns Es wei (Ns[i]) else 0 := by
  rw [outDegreeMat_def, diagMatrix_apply]
  split_ifs with h
  · simp [outhelper_def, Matrix.mul_apply, weiOutdegree_def]
  · rfl

@[simp]
theorem inDegreeMat_apply {α R : Type*} [Semiring R] [DecidableEq α] (Ns : List α)
    (Es : List (α × α)) (wei : α × α → R) (i j : Fin Ns.length) :
    inDegreeMat Ns Es wei i j = if i = j then weiIndegree Ns Es wei (Ns[i]) else 0 := by
  rw [inDegreeMat_def, diagMatrix_apply]
  split_ifs with h
  · simp [inhelper_def, Matrix.mul_apply, weiIndegree_def]
  · rfl

end DegreeMatrices

namespace WdgSys

variable {α : Type*} [DecidableEq α] (G : WdgSys α)

/-- Out-degree matrix `\mathcal{D}_{out}` of `G` over `ℝ`. -/
def dOut : Matrix (Fin G.nodes.length) (Fin G.nodes.length) ℝ :=
  outDegreeMat G.nodes G.edges G.wei

theorem dOut_def : G.dOut = outDegreeMat G.nodes G.edges G.wei := (rfl)

@[simp]
theorem dOut_apply (i j : Fin G.nodes.length) :
    G.dOut i j = if i = j then weiOutdegree G.nodes G.edges G.wei (G.nodes[i]) else 0 := by
  rw [dOut_def, outDegreeMat_apply]

/-- In-degree matrix `\mathcal{D}_{in}` of `G` over `ℝ`. -/
def dIn : Matrix (Fin G.nodes.length) (Fin G.nodes.length) ℝ :=
  inDegreeMat G.nodes G.edges G.wei

theorem dIn_def : G.dIn = inDegreeMat G.nodes G.edges G.wei := (rfl)

@[simp]
theorem dIn_apply (i j : Fin G.nodes.length) :
    G.dIn i j = if i = j then weiIndegree G.nodes G.edges G.wei (G.nodes[i]) else 0 := by
  rw [dIn_def, inDegreeMat_apply]

/-- `G.dOut` coincides with `Matrix.diagonal G.adjMat.outWeight`. -/
theorem dOut_eq_diagonal_outWeight : G.dOut = Matrix.diagonal G.adjMat.outWeight := by
  ext i j
  by_cases h : i = j
  · subst h
    rw [dOut_apply, ite_eq_left_iff.mpr (fun hn ↦ (hn rfl).elim), Matrix.diagonal_apply_eq,
      G.weiOutdegree_eq_outWeight i]
  · simp [h]

/-- `G.dIn` coincides with `Matrix.diagonal G.adjMat.inWeight`. -/
theorem dIn_eq_diagonal_inWeight : G.dIn = Matrix.diagonal G.adjMat.inWeight := by
  ext i j
  by_cases h : i = j
  · subst h
    rw [dIn_apply, ite_eq_left_iff.mpr (fun hn ↦ (hn rfl).elim), Matrix.diagonal_apply_eq,
      G.weiIndegree_eq_inWeight i]
  · simp [h]

/-- Diagonal entries of `G.dOut` equal `weiOutdegree` (`out_deg_mat_wei_out`). -/
theorem out_deg_mat_wei_out {i j : Fin G.nodes.length} (hij : i = j) :
    G.dOut i j = weiOutdegree G.nodes G.edges G.wei (G.nodes[i]) := by
  simp [hij]

/-- Diagonal entries of `G.dIn` equal `weiIndegree` (`in_deg_mat_wei_in`). -/
theorem in_deg_mat_wei_in {i j : Fin G.nodes.length} (hij : i = j) :
    G.dIn i j = weiIndegree G.nodes G.edges G.wei (G.nodes[i]) := by
  simp [hij]

/-- A weight-balanced weighted directed graph has identical out-degree and in-degree matrices
(`wei_balanced_in_out_deg`). -/
theorem wei_balanced_in_out_deg
    (hbal : ∀ i : Fin G.nodes.length, weightBalanced G.nodes G.edges G.wei (G.nodes[i])) :
    G.dOut = G.dIn := by
  ext i j
  by_cases h : i = j
  · subst h
    rw [G.out_deg_mat_wei_out rfl, G.in_deg_mat_wei_in rfl]
    exact hbal i
  · simp [h]

/-- Equality `G.dOut = G.dIn` holds if and only if every node is weight-balanced, equivalently
`G.adjMat.IsWeightBalanced`. -/
theorem dOut_eq_dIn_iff_isWeightBalanced :
    G.dOut = G.dIn ↔ G.adjMat.IsWeightBalanced := by
  rw [dOut_eq_diagonal_outWeight, dIn_eq_diagonal_inWeight, Matrix.isWeightBalanced_iff]
  constructor
  · intro h i
    have hi := congrFun₂ h i i
    simpa using hi
  · intro h; ext i j
    by_cases hij : i = j
    · subst hij; simp [h i]
    · simp [hij]

end WdgSys

namespace BinaryWdgSys

variable {α : Type*} [DecidableEq α] (G : BinaryWdgSys α)

/-- For a binary weighted directed graph, diagonal entries of `dOut` count outgoing edges (`1`s
in row `i`). -/
theorem dOut_diag_eq_sum_ones (i : Fin G.nodes.length) :
    G.dOut i i = ∑ j : Fin G.nodes.length, if (G.nodes[i], G.nodes[j]) ∈ G.edges then 1 else 0 := by
  rw [G.out_deg_mat_wei_out rfl, G.wei_out_adj i, binary_is_wei_1]
  simp

/-- For a binary weighted directed graph, diagonal entries of `dIn` count incoming edges (`1`s
in column `i`). -/
theorem dIn_diag_eq_sum_ones (i : Fin G.nodes.length) :
    G.dIn i i = ∑ j : Fin G.nodes.length, if (G.nodes[j], G.nodes[i]) ∈ G.edges then 1 else 0 := by
  rw [G.in_deg_mat_wei_in rfl, G.wei_in_adj i, binary_is_wei_1]
  simp

end BinaryWdgSys

/-! ### 3. Laplacian Matrix and Properties -/

section LaplacianDef

/-- Laplacian matrix `out_degree_mat - adjacency_mat` of a directed graph (`laplacian_mat`). -/
def laplacianMat {α R : Type*} [Ring R] [DecidableEq α] (Ns : List α) (Es : List (α × α))
    (wei : α × α → R) : Matrix (Fin Ns.length) (Fin Ns.length) R :=
  outDegreeMat Ns Es wei - adjacencyMat Ns Es wei

theorem laplacianMat_def {α R : Type*} [Ring R] [DecidableEq α] (Ns : List α) (Es : List (α × α))
    (wei : α × α → R) :
    laplacianMat Ns Es wei = outDegreeMat Ns Es wei - adjacencyMat Ns Es wei := (rfl)

@[simp]
theorem laplacianMat_apply {α R : Type*} [Ring R] [DecidableEq α] (Ns : List α) (Es : List (α × α))
    (wei : α × α → R) (i j : Fin Ns.length) :
    laplacianMat Ns Es wei i j =
      (if i = j then weiOutdegree Ns Es wei (Ns[i]) else 0) - adjacencyMat Ns Es wei i j := by
  simp [laplacianMat_def]

/-- Abstract Laplacian predicate for square real matrices (Definition `\label{DEF:isLAPMAT}`,
`is_laplacian` in the source): non-positive off-diagonals, non-negative diagonals, and zero row
sums. -/
def IsLaplacian {m : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (∀ i j : Fin m, i ≠ j → L i j ≤ 0) ∧
    (∀ i : Fin m, 0 ≤ L i i) ∧
    (∀ i : Fin m, ∑ j : Fin m, L i j = 0)

theorem isLaplacian_def {m : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) :
    IsLaplacian L ↔
      (∀ i j : Fin m, i ≠ j → L i j ≤ 0) ∧
        (∀ i : Fin m, 0 ≤ L i i) ∧
        (∀ i : Fin m, ∑ j : Fin m, L i j = 0) := Iff.rfl

@[simp]
theorem isLaplacian_iff {m : ℕ} {L : Matrix (Fin m) (Fin m) ℝ} :
    IsLaplacian L ↔
      (∀ i j : Fin m, i ≠ j → L i j ≤ 0) ∧
        (∀ i : Fin m, 0 ≤ L i i) ∧
        (∀ i : Fin m, ∑ j : Fin m, L i j = 0) := Iff.rfl

/-- An abstract Laplacian matrix is a Z-matrix (`Matrix.IsZMatrix`). -/
theorem IsLaplacian.isZMatrix {m : ℕ} {L : Matrix (Fin m) (Fin m) ℝ} (hL : IsLaplacian L) :
    L.IsZMatrix :=
  Matrix.isZMatrix_iff.mpr hL.1

/-- Diagonal entries of a Laplacian matrix are nonnegative. -/
theorem IsLaplacian.diag_nonneg {m : ℕ} {L : Matrix (Fin m) (Fin m) ℝ} (hL : IsLaplacian L)
    (i : Fin m) : 0 ≤ L i i :=
  hL.2.1 i

/-- Off-diagonal entries of a Laplacian matrix are nonpositive. -/
theorem IsLaplacian.offDiag_nonpos {m : ℕ} {L : Matrix (Fin m) (Fin m) ℝ} (hL : IsLaplacian L)
    {i j : Fin m} (hij : i ≠ j) : L i j ≤ 0 :=
  hL.1 i j hij

/-- Row sums of a Laplacian matrix vanish. -/
theorem IsLaplacian.row_sum_eq_zero {m : ℕ} {L : Matrix (Fin m) (Fin m) ℝ} (hL : IsLaplacian L)
    (i : Fin m) : ∑ j : Fin m, L i j = 0 :=
  hL.2.2 i

/-- First helper lemma from Table `\label{tablemmacol}` (`mult_transp_ones_sq_mat`):
`(J_z)^T * A = 0 ↔ A^T * J_z = 0`. -/
theorem mult_transp_ones_sq_mat {z : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin z) (Fin z) R) :
    (allOnes z R)ᵀ * A = 0 ↔ Aᵀ * allOnes z R = 0 := by
  have htr : ((allOnes z R)ᵀ * A)ᵀ = Aᵀ * allOnes z R := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  constructor
  · intro h; rw [← htr, h, Matrix.transpose_zero]
  · intro h
    have h' := congrArg Matrix.transpose h
    rw [← htr, Matrix.transpose_transpose, Matrix.transpose_zero] at h'
    exact h'

/-- Third helper lemma from Table `\label{tablemmacol}` (`diag_sq_mult_allone_mat`): multiplying a
diagonal square matrix on the right by `J_z` replicates its diagonal entry along each row. -/
theorem diag_sq_mult_allone_mat {z : ℕ} {R : Type*} [Semiring R]
    {A : Matrix (Fin z) (Fin z) R} (hA : A.IsDiag) (i j : Fin z) :
    (A * allOnes z R) i j = A i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    rw [hA hki.symm, zero_mul]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

end LaplacianDef

namespace WdgSys

variable {α : Type*} [DecidableEq α] (G : WdgSys α)

/-- Laplacian matrix `\mathcal{L}` of a weighted directed graph `G` over `ℝ`. -/
def lapMat : Matrix (Fin G.nodes.length) (Fin G.nodes.length) ℝ :=
  laplacianMat G.nodes G.edges G.wei

theorem lapMat_def : G.lapMat = laplacianMat G.nodes G.edges G.wei := (rfl)

@[simp]
theorem lapMat_apply (i j : Fin G.nodes.length) :
    G.lapMat i j =
      (if i = j then weiOutdegree G.nodes G.edges G.wei (G.nodes[i]) else 0) - G.adjMat i j := by
  rw [lapMat_def, laplacianMat_apply, G.adjMat_def]

/-- Equation `(\ref{LAP})` (`L_mat`): `\mathcal{L} = \mathcal{D}_{out} - \mathcal{A}`. -/
theorem L_mat : G.lapMat = G.dOut - G.adjMat := by
  ext i j; simp

/-- `G.lapMat` coincides with `Matrix.outLaplacian` of `G.adjMat`. -/
theorem lapMat_eq_outLaplacian : G.lapMat = G.adjMat.outLaplacian := by
  rw [L_mat, dOut_eq_diagonal_outWeight, Matrix.outLaplacian_def]

/-- Entrywise indexing of the Laplacian matrix (`laplacian_index`). -/
theorem laplacian_index (i j : Fin G.nodes.length) :
    (i ≠ j → G.lapMat i j = -G.adjMat i j) ∧
      (i = j → G.lapMat i j = ∑ h ∈ Finset.univ.erase i, G.adjMat i h) := by
  constructor
  · intro hij; simp [hij]
  · intro hij; subst hij
    rw [lapMat_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), G.wei_out_adj i,
      ← Finset.add_sum_erase Finset.univ (fun h ↦ G.adjMat i h) (Finset.mem_univ i)]
    ring

/-- Every row of the Laplacian matrix sums to zero (`zero_row_sums`). -/
theorem zero_row_sums (i : Fin G.nodes.length) : ∑ j : Fin G.nodes.length, G.lapMat i j = 0 := by
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ G.lapMat i j) (Finset.mem_univ i),
    (G.laplacian_index i i).2 rfl]
  have hoff : ∑ j ∈ Finset.univ.erase i, G.lapMat i j =
      ∑ j ∈ Finset.univ.erase i, -G.adjMat i j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact (G.laplacian_index i j).1 (Finset.ne_of_mem_erase hj).symm
  rw [hoff, Finset.sum_neg_distrib, add_neg_cancel]

/-- Vector form of row-sum zero: `\mathcal{L} \mathbf{1} = \mathbf{0}` (`\ref{lemmarowlap}`). -/
theorem lapMat_mulVec_one : G.lapMat *ᵥ (1 : Fin G.nodes.length → ℝ) = 0 := by
  rw [lapMat_eq_outLaplacian]; exact G.adjMat.outLaplacian_mulVec_const 1

/-- Second helper lemma from Table `\label{tablemmacol}` (`mult_lap_transp_ones_eq_diff_deg`):
`(\mathcal{L}^T \mathbb{J}_m)_{ij} = (\mathcal{D}_{out})_{ii} - (\mathcal{D}_{in})_{ii}`. -/
theorem mult_lap_transp_ones_eq_diff_deg (i j : Fin G.nodes.length) :
    (G.lapMatᵀ * allOnes G.nodes.length ℝ) i j = G.dOut i i - G.dIn i i := by
  rw [Matrix.mul_apply, dOut_eq_diagonal_outWeight, dIn_eq_diagonal_inWeight,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, lapMat_eq_outLaplacian]
  have hsum : ∑ k : Fin G.nodes.length,
      (G.adjMat.outLaplacian)ᵀ i k * allOnes G.nodes.length ℝ k j =
      ((fun _ ↦ (1 : ℝ)) ᵥ* G.adjMat.outLaplacian) i := by
    simp only [Matrix.vecMul, dotProduct, Matrix.transpose_apply, allOnes_apply, mul_one,
      one_mul]
  rw [hsum, Matrix.vecMul_outLaplacian_apply]

/-- Sharp matrix-equality repair of `(\ref{helper3})`:
`\mathcal{L}^T \mathbb{J}_m = (\mathcal{D}_{out} - \mathcal{D}_{in}) \mathbb{J}_m`. -/
theorem lap_transpose_mul_allOnes_eq :
    G.lapMatᵀ * allOnes G.nodes.length ℝ = (G.dOut - G.dIn) * allOnes G.nodes.length ℝ := by
  ext i j
  rw [G.mult_lap_transp_ones_eq_diff_deg i j, Matrix.mul_apply, Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    have hk : (G.dOut - G.dIn) i k = 0 := by simp [hki.symm]
    rw [hk, zero_mul]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Column sums of `\mathcal{L}` vanish if and only if the graph is weight-balanced
(`zero_col_sums`, Equation `(\ref{lemmacol})`). -/
theorem zero_col_sums :
    G.dIn = G.dOut ↔ (allOnes G.nodes.length ℝ)ᵀ * G.lapMat = 0 := by
  rw [mult_transp_ones_sq_mat, eq_comm, dOut_eq_dIn_iff_isWeightBalanced,
    Matrix.isWeightBalanced_iff_vecMul_one_outLaplacian, ← lapMat_eq_outLaplacian]
  constructor
  · intro h
    ext i j
    have hi : ((fun _ ↦ (1 : ℝ)) ᵥ* G.lapMat) i = 0 := by rw [h]; rfl
    rw [Matrix.mul_apply, Matrix.zero_apply]
    simpa [Matrix.vecMul, dotProduct, one_mul] using hi
  · intro h
    ext i
    have hi := congrFun₂ h i ⟨0, G.zero_lt_nodes_length⟩
    rw [Matrix.mul_apply, Matrix.zero_apply] at hi
    simpa [Matrix.vecMul, dotProduct, one_mul] using hi

/-- The Laplacian matrix `\mathcal{L}` of any `WdgSys` satisfies `IsLaplacian` (`L_laplacian`). -/
theorem L_laplacian : IsLaplacian G.lapMat := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, G.zero_row_sums⟩
  · rw [(G.laplacian_index i j).1 hij, neg_nonpos]
    exact G.isNonnegWeightMatrix_adjMat i j
  · rw [(G.laplacian_index i i).2 rfl]
    exact Finset.sum_nonneg fun h _ ↦ G.isNonnegWeightMatrix_adjMat i h

end WdgSys

namespace SymWdgSys

variable {α : Type*} [DecidableEq α] (G : SymWdgSys α)

/-- The Laplacian matrix of a symmetric weighted directed graph is symmetric
(`laplacian_mat_sym`). -/
theorem laplacian_mat_sym : G.lapMat.IsSymm := by
  rw [G.lapMat_eq_outLaplacian, Matrix.isSymm_outLaplacian_iff]
  exact G.adjmat_sym

end SymWdgSys

/-! ### 4. Source Discrepancy Counterexamples and Standing-Hypothesis Non-Vacuity -/

section Errata

/-- Two-node, one-edge weighted directed graph witnessing non-vacuity of `WdgSys` and asymmetry of
non-balanced column sums. -/
def twoNodeOneEdgeSys : WdgSys ℕ where
  nodes := [0, 1]
  edges := [(0, 1)]
  network_wf := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he; simp
  distincts := by decide
  edges_nempty := by decide
  no_multi_edg := by decide
  wei e := if e = (0, 1) then 1 else 0
  positive := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he; norm_num
  zero := by
    intro x y
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    split_ifs with h <;> simp_all

/-- Standing-hypothesis non-vacuity for `WdgSys`: `twoNodeOneEdgeSys` inhabits `WdgSys ℕ` on a
nontrivial graph (`m = 2`, `n = 1`). -/
theorem wdgSys_nonempty_witness :
    ∃ G : WdgSys ℕ, 2 ≤ G.nodes.length ∧ G.edges.length = 1 :=
  ⟨twoNodeOneEdgeSys, by simp [twoNodeOneEdgeSys], by simp [twoNodeOneEdgeSys]⟩

/-- Three-node, one-edge weighted directed graph (`m = 3`, `n = 1`) with an edge from node `0` to
node `2`, separating `m`-bounded and `n`-bounded diagonal sums in `\label{placeholder}`. -/
def threeNodeOneEdgeSys : WdgSys ℕ where
  nodes := [0, 1, 2]
  edges := [(0, 2)]
  network_wf := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he; simp
  distincts := by decide
  edges_nempty := by decide
  no_multi_edg := by decide
  wei e := if e = (0, 2) then 1 else 0
  positive := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he; norm_num
  zero := by
    intro x y
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    split_ifs with h <;> simp_all

private lemma twoNodeOneEdgeSys_univ (i0 i1 : Fin twoNodeOneEdgeSys.nodes.length)
    (h0 : (i0 : ℕ) = 0) (h1 : (i1 : ℕ) = 1) :
    (Finset.univ : Finset (Fin twoNodeOneEdgeSys.nodes.length)) = {i0, i1} := by
  ext ⟨k, hk⟩
  have hk2 : k < 2 := hk
  interval_cases k <;> simp [Fin.ext_iff, h0, h1]

private lemma twoNodeOneEdgeSys_lapMat_transpose_mul_allOnes_01
    (i0 i1 : Fin twoNodeOneEdgeSys.nodes.length) (h0 : (i0 : ℕ) = 0) (h1 : (i1 : ℕ) = 1) :
    (twoNodeOneEdgeSys.lapMatᵀ * allOnes twoNodeOneEdgeSys.nodes.length ℝ) i0 i1 = 1 := by
  obtain rfl : i0 = ⟨0, twoNodeOneEdgeSys.zero_lt_nodes_length⟩ := Fin.ext h0
  obtain rfl : i1 = ⟨1, by simp [twoNodeOneEdgeSys]⟩ := Fin.ext h1
  have huniv := twoNodeOneEdgeSys_univ ⟨0, twoNodeOneEdgeSys.zero_lt_nodes_length⟩
    ⟨1, by simp [twoNodeOneEdgeSys]⟩ rfl rfl
  have hne : (⟨0, twoNodeOneEdgeSys.zero_lt_nodes_length⟩ : Fin twoNodeOneEdgeSys.nodes.length) ≠
      ⟨1, by simp [twoNodeOneEdgeSys]⟩ := by simp [Fin.ext_iff]
  have h00 : twoNodeOneEdgeSys.lapMat ⟨0, twoNodeOneEdgeSys.zero_lt_nodes_length⟩
      ⟨0, twoNodeOneEdgeSys.zero_lt_nodes_length⟩ = 1 := by
    rw [(twoNodeOneEdgeSys.laplacian_index _ _).2 rfl, huniv,
      Finset.erase_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton]
    simp [twoNodeOneEdgeSys]
  have h10 : twoNodeOneEdgeSys.lapMat ⟨1, by simp [twoNodeOneEdgeSys]⟩
      ⟨0, twoNodeOneEdgeSys.zero_lt_nodes_length⟩ = 0 := by
    rw [(twoNodeOneEdgeSys.laplacian_index _ _).1 hne.symm]
    simp [twoNodeOneEdgeSys]
  rw [Matrix.mul_apply, huniv, Finset.sum_insert (Finset.notMem_singleton.mpr hne),
    Finset.sum_singleton]
  simp only [Matrix.transpose_apply, allOnes_apply, h00, h10]
  norm_num

/-- Counterexample to `NTM.tex:542`: the diagonal entry `L_{0,0}` sums
over all `h < m` (`h ≠ 0`), which differs from the `n`-bounded sum `∑_{h < n, h ≠ 0} A_{0,h}`
when `n < m` (here `m = 3`, `n = 1`, `L_{0,0} = 1 ≠ 0`). -/
theorem erratum_laplacian_diag_edgeCount_ne :
    let G := threeNodeOneEdgeSys
    let i0 : Fin G.nodes.length := ⟨0, G.zero_lt_nodes_length⟩
    G.lapMat i0 i0 ≠
      ∑ h : Fin G.nodes.length,
        if (h : ℕ) < G.edges.length ∧ h ≠ i0 then G.adjMat i0 h else 0 := by
  dsimp only
  let i0 : Fin threeNodeOneEdgeSys.nodes.length := ⟨0, threeNodeOneEdgeSys.zero_lt_nodes_length⟩
  let i1 : Fin threeNodeOneEdgeSys.nodes.length := ⟨1, by simp [threeNodeOneEdgeSys]⟩
  let i2 : Fin threeNodeOneEdgeSys.nodes.length := ⟨2, by simp [threeNodeOneEdgeSys]⟩
  have huniv : (Finset.univ : Finset (Fin threeNodeOneEdgeSys.nodes.length)) = {i0, i1, i2} := by
    ext ⟨k, hk⟩
    have hk3 : k < 3 := hk
    interval_cases k <;> simp [Fin.ext_iff, i0, i1, i2]
  have h0_12 : i0 ∉ ({i1, i2} : Finset (Fin threeNodeOneEdgeSys.nodes.length)) := by
    simp [Fin.ext_iff, i0, i1, i2]
  have h1_2 : i1 ∉ ({i2} : Finset (Fin threeNodeOneEdgeSys.nodes.length)) := by
    simp [Fin.ext_iff, i1, i2]
  have hL : threeNodeOneEdgeSys.lapMat i0 i0 = 1 := by
    rw [(threeNodeOneEdgeSys.laplacian_index i0 i0).2 rfl, huniv, Finset.erase_insert h0_12,
      Finset.sum_insert h1_2, Finset.sum_singleton]
    simp [threeNodeOneEdgeSys, i0, i1, i2]
  have hR : (∑ h : Fin threeNodeOneEdgeSys.nodes.length,
      if (h : ℕ) < threeNodeOneEdgeSys.edges.length ∧ h ≠ i0
      then threeNodeOneEdgeSys.adjMat i0 h else 0) = 0 := by
    rw [huniv, Finset.sum_insert h0_12, Finset.sum_insert h1_2, Finset.sum_singleton]
    simp [threeNodeOneEdgeSys, i0, i1, i2]
  rw [hL, hR]; norm_num

/-- Counterexample to `NTM.tex:612`: for `twoNodeOneEdgeSys`,
`(allOnes m ℝ)ᵀ * L ≠ Lᵀ * allOnes m ℝ` because the column sums of `L` are `1` and `-1`. -/
theorem erratum_allOnes_transpose_mul_lap_ne :
    (allOnes twoNodeOneEdgeSys.nodes.length ℝ)ᵀ * twoNodeOneEdgeSys.lapMat ≠
      twoNodeOneEdgeSys.lapMatᵀ * allOnes twoNodeOneEdgeSys.nodes.length ℝ := by
  intro h
  let i0 : Fin twoNodeOneEdgeSys.nodes.length := ⟨0, twoNodeOneEdgeSys.zero_lt_nodes_length⟩
  let i1 : Fin twoNodeOneEdgeSys.nodes.length := ⟨1, by simp [twoNodeOneEdgeSys]⟩
  have h01 := congrFun₂ h i0 i1
  have huniv := twoNodeOneEdgeSys_univ i0 i1 rfl rfl
  have hne : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
  have hL01 : twoNodeOneEdgeSys.lapMat i0 i1 = -1 := by
    rw [(twoNodeOneEdgeSys.laplacian_index i0 i1).1 hne]
    simp [i0, i1, twoNodeOneEdgeSys]
  have herase1 : (Finset.univ : Finset (Fin twoNodeOneEdgeSys.nodes.length)).erase i1 = {i0} := by
    ext ⟨k, hk⟩
    have hk2 : k < 2 := hk
    interval_cases k <;> simp [Fin.ext_iff, i0, i1]
  have hL11 : twoNodeOneEdgeSys.lapMat i1 i1 = 0 := by
    rw [(twoNodeOneEdgeSys.laplacian_index i1 i1).2 rfl, herase1, Finset.sum_singleton]
    simp [i0, i1, twoNodeOneEdgeSys]
  have hlhs : ((allOnes twoNodeOneEdgeSys.nodes.length ℝ)ᵀ * twoNodeOneEdgeSys.lapMat) i0 i1 =
      -1 := by
    rw [Matrix.mul_apply, huniv, Finset.sum_insert (Finset.notMem_singleton.mpr hne),
      Finset.sum_singleton]
    simp only [Matrix.transpose_apply, allOnes_apply, hL01, hL11]
    norm_num
  have hrhs := twoNodeOneEdgeSys_lapMat_transpose_mul_allOnes_01 i0 i1 rfl rfl
  rw [hlhs, hrhs] at h01
  norm_num at h01

/-- Counterexample to `NTM.tex:615`: for `twoNodeOneEdgeSys`,
`Lᵀ * allOnes m ℝ ≠ dOut - dIn` because `(Lᵀ * allOnes m ℝ)_{0,1} = 1 ≠ 0 = (dOut - dIn)_{0,1}`. -/
theorem erratum_lap_transpose_mul_allOnes_ne :
    twoNodeOneEdgeSys.lapMatᵀ * allOnes twoNodeOneEdgeSys.nodes.length ℝ ≠
      twoNodeOneEdgeSys.dOut - twoNodeOneEdgeSys.dIn := by
  intro h
  let i0 : Fin twoNodeOneEdgeSys.nodes.length := ⟨0, twoNodeOneEdgeSys.zero_lt_nodes_length⟩
  let i1 : Fin twoNodeOneEdgeSys.nodes.length := ⟨1, by simp [twoNodeOneEdgeSys]⟩
  have h01 := congrFun₂ h i0 i1
  have hlhs := twoNodeOneEdgeSys_lapMat_transpose_mul_allOnes_01 i0 i1 rfl rfl
  have hrhs : (twoNodeOneEdgeSys.dOut - twoNodeOneEdgeSys.dIn) i0 i1 = 0 := by
    have hne : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
    simp [hne]
  rw [hlhs, hrhs] at h01
  norm_num at h01

end Errata

end Papers.arxiv_2603_25682
