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

public import Papers.arxiv_2603_25682.TopologyMatrices

import Mathlib.Tactic.Ring

/-!
# Incidence Matrices and Network Matrix Relationships

Formalizes Section `\label{sec6incirel}` of Aksoy–Rashid–Hasan–Tahar (`arXiv:2603.25682v1`),
establishing the out-incidence, in-incidence, oriented incidence, and diagonal edge-weight
matrices together with the algebraic identities relating them to the out-degree, in-degree,
adjacency, and Laplacian matrices of a loopless weighted directed network (`SimpleWdgSys`).

## Main declarations

- `Papers.arxiv_2603_25682.outIncMat`, `inIncMat`, `incMat`: node–edge out-incidence,
  in-incidence, and oriented incidence matrices over an arbitrary ring/zero-one type.
- `SimpleNetwSys.outIncMat`, `SimpleNetwSys.inIncMat`, `SimpleNetwSys.incMat`,
  `SimpleNetwSys.incidence_in_out_inc`, `SimpleNetwSys.outIncMat_col_sum`,
  `SimpleNetwSys.inIncMat_col_sum`, `SimpleNetwSys.incMat_col_sum_eq_zero`,
  `SimpleNetwSys.incMat_transpose_mulVec_one`: column-sum, incidence-difference, and vector-kernel
  identities for loopless networks.
- `Papers.arxiv_2603_25682.weightMat`, `WeightMatProp`, `WeightMatProp.eq_weightMat`,
  `WdgSys.weightMat`, `WdgSys.weightMat_weightMatProp`, `BinaryWdgSys.weightMat_eq_one`: diagonal
  edge-weight matrix and its characterization.
- `SimpleWdgSys.rel_D_out_I_out`, `SimpleWdgSys.rel_D_in_I_in`, `SimpleWdgSys.rel_adj_Iout_Iin`,
  `SimpleWdgSys.rel_lap_inc`: matrix factorizations
  `\mathcal{D}_{out} = \mathcal{I}_{out} \mathcal{W} \mathcal{I}_{out}^T`,
  `\mathcal{D}_{in} = \mathcal{I}_{in} \mathcal{W} \mathcal{I}_{in}^T`,
  `\mathcal{A} = \mathcal{I}_{out} \mathcal{W} \mathcal{I}_{in}^T`, and
  `\mathcal{L} = \mathcal{I}_{out} \mathcal{W} \mathcal{I}^T`.

## Source correspondence

- `NTM.tex:722–762`: Definition `\label{DEF:ininciout}`, `out_inc_mat`, `in_inc_mat`,
  oriented incidence matrix `K`, `incidence_in_out_inc`, uniqueness, and vector properties.
- `NTM.tex:768–804`: Weight matrix `\mathcal{W}` and `weight_mat_prop`.
- `NTM.tex:805–844`, Figure `\label{fig:relmatrices}` (`relmat_newlast.png`): `rel_D_out_I_out`,
  `rel_D_in_I_in`, `rel_adj_Iout_Iin`, and `rel_lap_inc` (where `WdgSys.weiOutdeg_eq_weiOutdegree`
  discharges the paper's explicit degree-equivalence assumption automatically).

## Formalization Notes

None in this module. All results compile under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2603_25682

open scoped Matrix

/-! ### 1. Incidence Matrices -/

section IncidenceMatrices

/-- Out-incidence matrix of a directed network (`out_inc_mat` in the source): entry `(i, j)` is
`1` when node `Ns[i]` is the head `(Es[j]).1` of edge `j`, and `0` otherwise. -/
def outIncMat {α R : Type*} [Zero R] [One R] [DecidableEq α] (Ns : List α)
    (Es : List (α × α)) : Matrix (Fin Ns.length) (Fin Es.length) R :=
  Matrix.of fun i j ↦ if (Es[j]).1 = Ns[i] then 1 else 0

theorem outIncMat_def {α R : Type*} [Zero R] [One R] [DecidableEq α] (Ns : List α)
    (Es : List (α × α)) :
    (outIncMat Ns Es : Matrix (Fin Ns.length) (Fin Es.length) R) =
      Matrix.of fun i j ↦ if (Es[j]).1 = Ns[i] then 1 else 0 := (rfl)

@[simp]
theorem outIncMat_apply {α R : Type*} [Zero R] [One R] [DecidableEq α] (Ns : List α)
    (Es : List (α × α)) (i : Fin Ns.length) (j : Fin Es.length) :
    (outIncMat Ns Es : Matrix (Fin Ns.length) (Fin Es.length) R) i j =
      if (Es[j]).1 = Ns[i] then 1 else 0 := by
  simp [outIncMat_def]

/-- In-incidence matrix of a directed network (`in_inc_mat` in the source): entry `(i, j)` is `1`
when node `Ns[i]` is the tail `(Es[j]).2` of edge `j`, and `0` otherwise. -/
def inIncMat {α R : Type*} [Zero R] [One R] [DecidableEq α] (Ns : List α)
    (Es : List (α × α)) : Matrix (Fin Ns.length) (Fin Es.length) R :=
  Matrix.of fun i j ↦ if (Es[j]).2 = Ns[i] then 1 else 0

theorem inIncMat_def {α R : Type*} [Zero R] [One R] [DecidableEq α] (Ns : List α)
    (Es : List (α × α)) :
    (inIncMat Ns Es : Matrix (Fin Ns.length) (Fin Es.length) R) =
      Matrix.of fun i j ↦ if (Es[j]).2 = Ns[i] then 1 else 0 := (rfl)

@[simp]
theorem inIncMat_apply {α R : Type*} [Zero R] [One R] [DecidableEq α] (Ns : List α)
    (Es : List (α × α)) (i : Fin Ns.length) (j : Fin Es.length) :
    (inIncMat Ns Es : Matrix (Fin Ns.length) (Fin Es.length) R) i j =
      if (Es[j]).2 = Ns[i] then 1 else 0 := by
  simp [inIncMat_def]

/-- Oriented incidence matrix of a directed network (`K` in the source): entry `(i, j)` is `1`
if `Ns[i]` is the head `(Es[j]).1`, `-1` if `Ns[i]` is the tail `(Es[j]).2`, and `0` otherwise. -/
def incMat {α R : Type*} [Zero R] [One R] [Neg R] [DecidableEq α] (Ns : List α)
    (Es : List (α × α)) : Matrix (Fin Ns.length) (Fin Es.length) R :=
  Matrix.of fun i j ↦
    if (Es[j]).1 = Ns[i] then 1 else if (Es[j]).2 = Ns[i] then -1 else 0

theorem incMat_def {α R : Type*} [Zero R] [One R] [Neg R] [DecidableEq α] (Ns : List α)
    (Es : List (α × α)) :
    (incMat Ns Es : Matrix (Fin Ns.length) (Fin Es.length) R) =
      Matrix.of fun i j ↦
        if (Es[j]).1 = Ns[i] then 1 else if (Es[j]).2 = Ns[i] then -1 else 0 := (rfl)

@[simp]
theorem incMat_apply {α R : Type*} [Zero R] [One R] [Neg R] [DecidableEq α] (Ns : List α)
    (Es : List (α × α)) (i : Fin Ns.length) (j : Fin Es.length) :
    (incMat Ns Es : Matrix (Fin Ns.length) (Fin Es.length) R) i j =
      if (Es[j]).1 = Ns[i] then 1 else if (Es[j]).2 = Ns[i] then -1 else 0 := by
  simp [incMat_def]

end IncidenceMatrices

private theorem existsUnique_head_fin_aux {α : Type*} (G : NetwSys α) (j : Fin G.edges.length) :
    ∃! i : Fin G.nodes.length, G.nodes[i] = (G.edges[j]).1 := by
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (G.network_wf _ (List.getElem_mem j.isLt)).1
  refine ⟨⟨k, hk⟩, hget, fun i hi ↦ ?_⟩
  exact G.fin_eq_of_get_eq (hi.trans hget.symm)

private theorem existsUnique_tail_fin_aux {α : Type*} (G : NetwSys α) (j : Fin G.edges.length) :
    ∃! i : Fin G.nodes.length, G.nodes[i] = (G.edges[j]).2 := by
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (G.network_wf _ (List.getElem_mem j.isLt)).2
  refine ⟨⟨k, hk⟩, hget, fun i hi ↦ ?_⟩
  exact G.fin_eq_of_get_eq (hi.trans hget.symm)

private theorem incMat_eq_sub_aux {α R : Type*} [DecidableEq α] [Ring R] (Ns : List α)
    (Es : List (α × α)) (hnsl : ∀ e ∈ Es, e.1 ≠ e.2) :
    (incMat Ns Es : Matrix (Fin Ns.length) (Fin Es.length) R) =
      outIncMat Ns Es - inIncMat Ns Es := by
  ext i j
  rw [incMat_apply, Matrix.sub_apply, outIncMat_apply, inIncMat_apply]
  split_ifs with h1 h2
  · exact absurd (h1.trans h2.symm) (hnsl _ (List.getElem_mem j.isLt))
  · exact (sub_zero _).symm
  · exact (zero_sub _).symm
  · exact (sub_zero _).symm

private theorem outIncMat_col_sum_aux {α R : Type*} [DecidableEq α] [AddCommMonoid R] [One R]
    (G : NetwSys α) (j : Fin G.edges.length) :
    ∑ i : Fin G.nodes.length,
      (outIncMat G.nodes G.edges : Matrix (Fin G.nodes.length) (Fin G.edges.length) R) i j = 1 := by
  obtain ⟨i0, hi0, huniq⟩ := existsUnique_head_fin_aux G j
  rw [Finset.sum_eq_single i0]
  · rw [outIncMat_apply, ite_eq_left_iff.mpr fun h ↦ (h hi0.symm).elim]
  · intro i _ hi
    have hne : (G.edges[j]).1 ≠ G.nodes[i] := fun heq ↦ hi (huniq i heq.symm)
    rw [outIncMat_apply, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
  · intro hi0_mem; exact (hi0_mem (Finset.mem_univ i0)).elim

private theorem inIncMat_col_sum_aux {α R : Type*} [DecidableEq α] [AddCommMonoid R] [One R]
    (G : NetwSys α) (j : Fin G.edges.length) :
    ∑ i : Fin G.nodes.length,
      (inIncMat G.nodes G.edges : Matrix (Fin G.nodes.length) (Fin G.edges.length) R) i j = 1 := by
  obtain ⟨i0, hi0, huniq⟩ := existsUnique_tail_fin_aux G j
  rw [Finset.sum_eq_single i0]
  · rw [inIncMat_apply, ite_eq_left_iff.mpr fun h ↦ (h hi0.symm).elim]
  · intro i _ hi
    have hne : (G.edges[j]).2 ≠ G.nodes[i] := fun heq ↦ hi (huniq i heq.symm)
    rw [inIncMat_apply, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
  · intro hi0_mem; exact (hi0_mem (Finset.mem_univ i0)).elim

namespace SimpleNetwSys

section Structural

variable {α : Type*} (G : SimpleNetwSys α)

/-- For every edge `j` in a loopless network system, there is a unique node index `i` equal to
its head `(G.edges[j]).1`. -/
theorem existsUnique_head_fin (j : Fin G.edges.length) :
    ∃! i : Fin G.nodes.length, G.nodes[i] = (G.edges[j]).1 :=
  existsUnique_head_fin_aux G.toNetwSys j

/-- For every edge `j` in a loopless network system, there is a unique node index `i` equal to
its tail `(G.edges[j]).2`. -/
theorem existsUnique_tail_fin (j : Fin G.edges.length) :
    ∃! i : Fin G.nodes.length, G.nodes[i] = (G.edges[j]).2 :=
  existsUnique_tail_fin_aux G.toNetwSys j

end Structural

section Matrices

variable {α : Type*} [DecidableEq α] (G : SimpleNetwSys α)

/-- Out-incidence matrix `I_out` of a loopless network system over `R`. -/
def outIncMat {R : Type*} [Zero R] [One R] :
    Matrix (Fin G.nodes.length) (Fin G.edges.length) R :=
  arxiv_2603_25682.outIncMat G.nodes G.edges

theorem outIncMat_def {R : Type*} [Zero R] [One R] :
    (G.outIncMat (R := R)) = arxiv_2603_25682.outIncMat G.nodes G.edges := (rfl)

@[simp]
theorem outIncMat_apply {R : Type*} [Zero R] [One R] (i : Fin G.nodes.length)
    (j : Fin G.edges.length) :
    (G.outIncMat (R := R)) i j = if (G.edges[j]).1 = G.nodes[i] then 1 else 0 := by
  rw [outIncMat_def, arxiv_2603_25682.outIncMat_apply]

/-- In-incidence matrix `I_in` of a loopless network system over `R`. -/
def inIncMat {R : Type*} [Zero R] [One R] :
    Matrix (Fin G.nodes.length) (Fin G.edges.length) R :=
  arxiv_2603_25682.inIncMat G.nodes G.edges

theorem inIncMat_def {R : Type*} [Zero R] [One R] :
    (G.inIncMat (R := R)) = arxiv_2603_25682.inIncMat G.nodes G.edges := (rfl)

@[simp]
theorem inIncMat_apply {R : Type*} [Zero R] [One R] (i : Fin G.nodes.length)
    (j : Fin G.edges.length) :
    (G.inIncMat (R := R)) i j = if (G.edges[j]).2 = G.nodes[i] then 1 else 0 := by
  rw [inIncMat_def, arxiv_2603_25682.inIncMat_apply]

/-- Oriented incidence matrix `K` of a loopless network system over `R`. -/
def incMat {R : Type*} [Zero R] [One R] [Neg R] :
    Matrix (Fin G.nodes.length) (Fin G.edges.length) R :=
  arxiv_2603_25682.incMat G.nodes G.edges

theorem incMat_def {R : Type*} [Zero R] [One R] [Neg R] :
    (G.incMat (R := R)) = arxiv_2603_25682.incMat G.nodes G.edges := (rfl)

@[simp]
theorem incMat_apply {R : Type*} [Zero R] [One R] [Neg R] (i : Fin G.nodes.length)
    (j : Fin G.edges.length) :
    (G.incMat (R := R)) i j =
      if (G.edges[j]).1 = G.nodes[i] then 1 else if (G.edges[j]).2 = G.nodes[i] then -1 else 0 := by
  rw [incMat_def, arxiv_2603_25682.incMat_apply]

/-- Decomposition of the oriented incidence matrix as `I_out - I_in` (`incidence_in_out_inc`
in the source), using `no_self_loop`. -/
theorem incidence_in_out_inc {R : Type*} [Ring R] :
    (G.incMat (R := R)) = G.outIncMat - G.inIncMat := by
  rw [incMat_def, outIncMat_def, inIncMat_def]
  exact incMat_eq_sub_aux G.nodes G.edges G.no_self_loop

/-- Each column of the out-incidence matrix sums to `1`. -/
theorem outIncMat_col_sum {R : Type*} [AddCommMonoid R] [One R] (j : Fin G.edges.length) :
    ∑ i : Fin G.nodes.length, (G.outIncMat (R := R)) i j = 1 := by
  simp only [outIncMat_def]
  exact outIncMat_col_sum_aux G.toNetwSys j

/-- Each column of the in-incidence matrix sums to `1`. -/
theorem inIncMat_col_sum {R : Type*} [AddCommMonoid R] [One R] (j : Fin G.edges.length) :
    ∑ i : Fin G.nodes.length, (G.inIncMat (R := R)) i j = 1 := by
  simp only [inIncMat_def]
  exact inIncMat_col_sum_aux G.toNetwSys j

/-- Each column of the oriented incidence matrix sums to `0`. -/
theorem incMat_col_sum_eq_zero {R : Type*} [Ring R] (j : Fin G.edges.length) :
    ∑ i : Fin G.nodes.length, (G.incMat (R := R)) i j = 0 := by
  simp only [G.incidence_in_out_inc, Matrix.sub_apply, Finset.sum_sub_distrib,
    G.outIncMat_col_sum, G.inIncMat_col_sum, sub_self]

/-- The all-ones node vector lies in the right kernel of `Kᵀ`: `Kᵀ *ᵥ 1 = 0`. -/
theorem incMat_transpose_mulVec_one {R : Type*} [Ring R] :
    (G.incMat (R := R))ᵀ *ᵥ (1 : Fin G.nodes.length → R) = 0 := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.one_apply, mul_one,
    Pi.zero_apply, G.incMat_col_sum_eq_zero]

/-- Multiplying `I_outᵀ` by the all-ones node vector yields the all-ones edge vector. -/
theorem outIncMat_transpose_mulVec_one {R : Type*} [Semiring R] :
    (G.outIncMat (R := R))ᵀ *ᵥ (1 : Fin G.nodes.length → R) = 1 := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.one_apply, mul_one,
    G.outIncMat_col_sum]

/-- Multiplying `I_inᵀ` by the all-ones node vector yields the all-ones edge vector. -/
theorem inIncMat_transpose_mulVec_one {R : Type*} [Semiring R] :
    (G.inIncMat (R := R))ᵀ *ᵥ (1 : Fin G.nodes.length → R) = 1 := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.one_apply, mul_one,
    G.inIncMat_col_sum]

end Matrices

end SimpleNetwSys

/-! ### 2. Weight Matrix and `WeightMatProp` -/

section WeightMatrix

/-- Diagonal edge-weight matrix `diag(ω(e_1), ..., ω(e_n))` associated with an edge list `Es`
and weight function `wei`. -/
def weightMat {α R : Type*} [Zero R] (Es : List (α × α)) (wei : α × α → R) :
    Matrix (Fin Es.length) (Fin Es.length) R :=
  Matrix.diagonal fun k ↦ wei (Es[k])

theorem weightMat_def {α R : Type*} [Zero R] (Es : List (α × α)) (wei : α × α → R) :
    weightMat Es wei = Matrix.diagonal fun k ↦ wei (Es[k]) := (rfl)

@[simp]
theorem weightMat_apply {α R : Type*} [Zero R] (Es : List (α × α)) (wei : α × α → R)
    (k₁ k₂ : Fin Es.length) :
    weightMat Es wei k₁ k₂ = if k₁ = k₂ then wei (Es[k₁]) else 0 := by
  rw [weightMat_def, Matrix.diagonal_apply]

/-- Predicate characterizing a real edge-weight matrix of a weighted directed graph
(`weight_mat_prop` in the source): `W` is diagonal with `k`-th diagonal entry `G.wei (G.edges[k])`.
-/
def WeightMatProp {α : Type*} (G : WdgSys α)
    (W : Matrix (Fin G.edges.length) (Fin G.edges.length) ℝ) : Prop :=
  W.IsDiag ∧ ∀ k : Fin G.edges.length, W k k = G.wei (G.edges[k])

theorem weightMatProp_def {α : Type*} (G : WdgSys α)
    (W : Matrix (Fin G.edges.length) (Fin G.edges.length) ℝ) :
    WeightMatProp G W ↔ W.IsDiag ∧ ∀ k : Fin G.edges.length, W k k = G.wei (G.edges[k]) :=
  Iff.rfl

@[simp]
theorem weightMatProp_iff {α : Type*} {G : WdgSys α}
    {W : Matrix (Fin G.edges.length) (Fin G.edges.length) ℝ} :
    WeightMatProp G W ↔ W.IsDiag ∧ ∀ k : Fin G.edges.length, W k k = G.wei (G.edges[k]) :=
  Iff.rfl

end WeightMatrix

namespace WdgSys

variable {α : Type*} (G : WdgSys α)

/-- Canonical real diagonal weight matrix `\mathcal{W}` of a weighted directed graph `G`. -/
def weightMat : Matrix (Fin G.edges.length) (Fin G.edges.length) ℝ :=
  arxiv_2603_25682.weightMat G.edges G.wei

theorem weightMat_def : G.weightMat = arxiv_2603_25682.weightMat G.edges G.wei := (rfl)

@[simp]
theorem weightMat_apply (k₁ k₂ : Fin G.edges.length) :
    G.weightMat k₁ k₂ = if k₁ = k₂ then G.wei (G.edges[k₁]) else 0 := by
  rw [weightMat_def, arxiv_2603_25682.weightMat_apply]

/-- `G.weightMat` is diagonal. -/
theorem weightMat_isDiag : G.weightMat.IsDiag := by
  rw [weightMat_def, arxiv_2603_25682.weightMat_def]
  exact Matrix.isDiag_diagonal _

/-- The canonical weight matrix `G.weightMat` satisfies `WeightMatProp G`. -/
theorem weightMat_weightMatProp : WeightMatProp G G.weightMat := by
  refine ⟨G.weightMat_isDiag, fun k ↦ ?_⟩
  simp

end WdgSys

/-- Any matrix satisfying `WeightMatProp G W` equals the canonical weight matrix `G.weightMat`. -/
theorem WeightMatProp.eq_weightMat {α : Type*} {G : WdgSys α}
    {W : Matrix (Fin G.edges.length) (Fin G.edges.length) ℝ} (hW : WeightMatProp G W) :
    W = G.weightMat := by
  ext k₁ k₂
  by_cases h : k₁ = k₂
  · subst h; simp [hW.2 k₁]
  · simp [h, hW.1 h]

namespace BinaryWdgSys

variable {α : Type*} (G : BinaryWdgSys α)

/-- In an unweighted (unit-weight) graph, the diagonal weight matrix reduces to the identity
matrix. -/
theorem weightMat_eq_one : G.weightMat = 1 := by
  ext k₁ k₂
  by_cases h : k₁ = k₂
  · subst h
    rw [WdgSys.weightMat_apply, ite_eq_left_iff.mpr (fun hn ↦ (hn rfl).elim),
      Matrix.one_apply_eq]
    exact G.wei_1 _ (List.getElem_mem k₁.isLt)
  · rw [WdgSys.weightMat_apply, ite_eq_right_iff.mpr (fun hm ↦ (h hm).elim),
      Matrix.one_apply_ne h]

/-- The identity matrix satisfies `WeightMatProp` for any `BinaryWdgSys`. -/
theorem one_weightMatProp : WeightMatProp G.toWdgSys 1 := by
  rw [← G.weightMat_eq_one]
  exact G.toWdgSys.weightMat_weightMatProp

end BinaryWdgSys

/-! ### 3. Relationships between Network Topology Matrices -/

namespace SimpleWdgSys

section Structural

variable {α : Type*} (G : SimpleWdgSys α)

/-- Given an edge `(G.nodes[i], G.nodes[j]) ∈ G.edges`, there is a unique edge index `k` in
`Fin G.edges.length` with `G.edges[k] = (G.nodes[i], G.nodes[j])`. -/
theorem existsUnique_edge_fin {i j : Fin G.nodes.length}
    (he : (G.nodes[i], G.nodes[j]) ∈ G.edges) :
    ∃! k : Fin G.edges.length, G.edges[k] = (G.nodes[i], G.nodes[j]) := by
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp he
  refine ⟨⟨k, hk⟩, hget, fun k' hk' ↦ ?_⟩
  exact G.edges_get_injective (hk'.trans hget.symm)

end Structural

section IncidenceDefs

variable {α : Type*} [DecidableEq α] (G : SimpleWdgSys α)

/-- Out-incidence matrix `I_out` of a loopless weighted directed graph over `R`. -/
def outIncMat {R : Type*} [Zero R] [One R] :
    Matrix (Fin G.nodes.length) (Fin G.edges.length) R :=
  arxiv_2603_25682.outIncMat G.nodes G.edges

theorem outIncMat_def {R : Type*} [Zero R] [One R] :
    (G.outIncMat (R := R)) = arxiv_2603_25682.outIncMat G.nodes G.edges := (rfl)

@[simp]
theorem outIncMat_apply {R : Type*} [Zero R] [One R] (i : Fin G.nodes.length)
    (j : Fin G.edges.length) :
    (G.outIncMat (R := R)) i j = if (G.edges[j]).1 = G.nodes[i] then 1 else 0 := by
  rw [outIncMat_def, arxiv_2603_25682.outIncMat_apply]

/-- In-incidence matrix `I_in` of a loopless weighted directed graph over `R`. -/
def inIncMat {R : Type*} [Zero R] [One R] :
    Matrix (Fin G.nodes.length) (Fin G.edges.length) R :=
  arxiv_2603_25682.inIncMat G.nodes G.edges

theorem inIncMat_def {R : Type*} [Zero R] [One R] :
    (G.inIncMat (R := R)) = arxiv_2603_25682.inIncMat G.nodes G.edges := (rfl)

@[simp]
theorem inIncMat_apply {R : Type*} [Zero R] [One R] (i : Fin G.nodes.length)
    (j : Fin G.edges.length) :
    (G.inIncMat (R := R)) i j = if (G.edges[j]).2 = G.nodes[i] then 1 else 0 := by
  rw [inIncMat_def, arxiv_2603_25682.inIncMat_apply]

/-- Oriented incidence matrix `K` of a loopless weighted directed graph over `R`. -/
def incMat {R : Type*} [Zero R] [One R] [Neg R] :
    Matrix (Fin G.nodes.length) (Fin G.edges.length) R :=
  arxiv_2603_25682.incMat G.nodes G.edges

theorem incMat_def {R : Type*} [Zero R] [One R] [Neg R] :
    (G.incMat (R := R)) = arxiv_2603_25682.incMat G.nodes G.edges := (rfl)

@[simp]
theorem incMat_apply {R : Type*} [Zero R] [One R] [Neg R] (i : Fin G.nodes.length)
    (j : Fin G.edges.length) :
    (G.incMat (R := R)) i j =
      if (G.edges[j]).1 = G.nodes[i] then 1 else if (G.edges[j]).2 = G.nodes[i] then -1 else 0 := by
  rw [incMat_def, arxiv_2603_25682.incMat_apply]

/-- Decomposition `K = I_out - I_in` on a loopless weighted directed graph. -/
theorem incidence_in_out_inc {R : Type*} [Ring R] :
    (G.incMat (R := R)) = G.outIncMat - G.inIncMat := by
  rw [incMat_def, outIncMat_def, inIncMat_def]
  exact incMat_eq_sub_aux G.nodes G.edges G.no_self_loop

/-- Each column of `G.outIncMat` sums to `1`. -/
theorem outIncMat_col_sum {R : Type*} [AddCommMonoid R] [One R] (j : Fin G.edges.length) :
    ∑ i : Fin G.nodes.length, (G.outIncMat (R := R)) i j = 1 := by
  simp only [outIncMat_def]
  exact outIncMat_col_sum_aux G.toNetwSys j

/-- Each column of `G.inIncMat` sums to `1`. -/
theorem inIncMat_col_sum {R : Type*} [AddCommMonoid R] [One R] (j : Fin G.edges.length) :
    ∑ i : Fin G.nodes.length, (G.inIncMat (R := R)) i j = 1 := by
  simp only [inIncMat_def]
  exact inIncMat_col_sum_aux G.toNetwSys j

/-- Each column of `G.incMat` sums to `0`. -/
theorem incMat_col_sum_eq_zero {R : Type*} [Ring R] (j : Fin G.edges.length) :
    ∑ i : Fin G.nodes.length, (G.incMat (R := R)) i j = 0 := by
  simp only [G.incidence_in_out_inc, Matrix.sub_apply, Finset.sum_sub_distrib,
    G.outIncMat_col_sum, G.inIncMat_col_sum, sub_self]

/-- The all-ones node vector lies in the right kernel of `G.incMatᵀ`. -/
theorem incMat_transpose_mulVec_one {R : Type*} [Ring R] :
    (G.incMat (R := R))ᵀ *ᵥ (1 : Fin G.nodes.length → R) = 0 := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.one_apply, mul_one,
    Pi.zero_apply, G.incMat_col_sum_eq_zero]

end IncidenceDefs

private theorem mul_diag_mul_transpose_apply {m n : ℕ} {R : Type*} [CommSemiring R]
    (A B : Matrix (Fin m) (Fin n) R) {W : Matrix (Fin n) (Fin n) R} (hW : W.IsDiag)
    (i j : Fin m) :
    (A * W * Bᵀ) i j = ∑ k : Fin n, A i k * W k k * B j k := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsum : ∑ l : Fin n, A i l * W l k = A i k * W k k := by
    refine Finset.sum_eq_single k (fun l _ hlk ↦ ?_) (fun hk ↦ (hk (Finset.mem_univ k)).elim)
    rw [hW hlk, mul_zero]
  rw [Matrix.mul_apply, Matrix.transpose_apply, hsum]

section Relations

variable {α : Type*} [DecidableEq α] (G : SimpleWdgSys α)

/-- Out-degree matrix factorization `\mathcal{D}_{out} = \mathcal{I}_{out} \mathcal{W}
\mathcal{I}_{out}^T` (`rel_D_out_I_out` in the source). -/
theorem rel_D_out_I_out {W : Matrix (Fin G.edges.length) (Fin G.edges.length) ℝ}
    (hW : WeightMatProp G.toWdgSys W) :
    G.dOut = (G.outIncMat (R := ℝ)) * W * (G.outIncMat (R := ℝ))ᵀ := by
  ext i j
  rw [mul_diag_mul_transpose_apply _ _ hW.1]
  by_cases hij : i = j
  · subst hij
    rw [G.dOut_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      ← G.weiOutdeg_eq_weiOutdegree, weiOutdeg_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hW.2 k, outIncMat_apply]
    split_ifs <;> ring
  · have hij' : G.nodes[i] ≠ G.nodes[j] := fun h ↦ hij (G.fin_eq_of_get_eq h)
    rw [G.dOut_apply, ite_eq_right_iff.mpr (fun h ↦ (hij h).elim)]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [outIncMat_apply, outIncMat_apply]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hij'
    · ring
    · ring
    · ring

/-- Out-degree matrix factorization specialized to `G.weightMat`. -/
theorem rel_D_out_I_out_weightMat :
    G.dOut = (G.outIncMat (R := ℝ)) * G.weightMat * (G.outIncMat (R := ℝ))ᵀ :=
  G.rel_D_out_I_out G.toWdgSys.weightMat_weightMatProp

/-- In-degree matrix factorization `\mathcal{D}_{in} = \mathcal{I}_{in} \mathcal{W}
\mathcal{I}_{in}^T` (`rel_D_in_I_in` in the source). -/
theorem rel_D_in_I_in {W : Matrix (Fin G.edges.length) (Fin G.edges.length) ℝ}
    (hW : WeightMatProp G.toWdgSys W) :
    G.dIn = (G.inIncMat (R := ℝ)) * W * (G.inIncMat (R := ℝ))ᵀ := by
  ext i j
  rw [mul_diag_mul_transpose_apply _ _ hW.1]
  by_cases hij : i = j
  · subst hij
    rw [G.dIn_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      ← G.weiIndeg_eq_weiIndegree, weiIndeg_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hW.2 k, inIncMat_apply]
    split_ifs <;> ring
  · have hij' : G.nodes[i] ≠ G.nodes[j] := fun h ↦ hij (G.fin_eq_of_get_eq h)
    rw [G.dIn_apply, ite_eq_right_iff.mpr (fun h ↦ (hij h).elim)]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [inIncMat_apply, inIncMat_apply]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hij'
    · ring
    · ring
    · ring

/-- In-degree matrix factorization specialized to `G.weightMat`. -/
theorem rel_D_in_I_in_weightMat :
    G.dIn = (G.inIncMat (R := ℝ)) * G.weightMat * (G.inIncMat (R := ℝ))ᵀ :=
  G.rel_D_in_I_in G.toWdgSys.weightMat_weightMatProp

/-- Adjacency matrix factorization `\mathcal{A} = \mathcal{I}_{out} \mathcal{W}
\mathcal{I}_{in}^T` (`rel_adj_Iout_Iin` in the source). -/
theorem rel_adj_Iout_Iin {W : Matrix (Fin G.edges.length) (Fin G.edges.length) ℝ}
    (hW : WeightMatProp G.toWdgSys W) :
    G.adjMat = (G.outIncMat (R := ℝ)) * W * (G.inIncMat (R := ℝ))ᵀ := by
  ext i j
  rw [mul_diag_mul_transpose_apply _ _ hW.1, G.adjMat_apply]
  by_cases he : (G.nodes[i], G.nodes[j]) ∈ G.edges
  · obtain ⟨k0, hk0, huniq⟩ := G.existsUnique_edge_fin he
    symm
    rw [Finset.sum_eq_single k0]
    · rw [outIncMat_apply, inIncMat_apply, hW.2 k0, hk0]
      simp
    · intro k _ hk
      have hne : G.edges[k] ≠ (G.nodes[i], G.nodes[j]) := fun h ↦ hk (huniq k h)
      rw [outIncMat_apply, inIncMat_apply]
      split_ifs with h1 h2
      · exact absurd (Prod.ext h1 h2) hne
      · ring
      · ring
      · ring
    · intro hk0_mem; exact (hk0_mem (Finset.mem_univ k0)).elim
  · rw [(G.zero (G.nodes[i]) (G.nodes[j])).mp he]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : G.edges[k] ≠ (G.nodes[i], G.nodes[j]) := by
      intro h
      apply he
      rw [← h]
      exact List.getElem_mem k.isLt
    rw [outIncMat_apply, inIncMat_apply]
    split_ifs with h1 h2
    · exact absurd (Prod.ext h1 h2) hne
    · ring
    · ring
    · ring

/-- Adjacency matrix factorization specialized to `G.weightMat`. -/
theorem rel_adj_Iout_Iin_weightMat :
    G.adjMat = (G.outIncMat (R := ℝ)) * G.weightMat * (G.inIncMat (R := ℝ))ᵀ :=
  G.rel_adj_Iout_Iin G.toWdgSys.weightMat_weightMatProp

/-- Laplacian matrix factorization `\mathcal{L} = \mathcal{I}_{out} \mathcal{W} \mathcal{I}^T`
(`rel_lap_inc` in the source). Note that the paper's explicit hypothesis equating `wei_outdeg`
and `wei_outdegree` is discharged automatically via `WdgSys.weiOutdeg_eq_weiOutdegree`. -/
theorem rel_lap_inc {W : Matrix (Fin G.edges.length) (Fin G.edges.length) ℝ}
    (hW : WeightMatProp G.toWdgSys W) :
    G.lapMat = (G.outIncMat (R := ℝ)) * W * (G.incMat (R := ℝ))ᵀ := by
  rw [G.L_mat, G.incidence_in_out_inc, Matrix.transpose_sub, Matrix.mul_sub,
    ← G.rel_D_out_I_out hW, ← G.rel_adj_Iout_Iin hW]

/-- Laplacian matrix factorization specialized to `G.weightMat`. -/
theorem rel_lap_inc_weightMat :
    G.lapMat = (G.outIncMat (R := ℝ)) * G.weightMat * (G.incMat (R := ℝ))ᵀ :=
  G.rel_lap_inc G.toWdgSys.weightMat_weightMatProp

end Relations

end SimpleWdgSys

namespace SimpleBinaryWdgSys

section Weight

variable {α : Type*} (G : SimpleBinaryWdgSys α)

/-- In a simple unweighted directed graph, the diagonal weight matrix is the identity matrix. -/
theorem weightMat_eq_one : G.weightMat = 1 := by
  ext k₁ k₂
  by_cases h : k₁ = k₂
  · subst h
    rw [WdgSys.weightMat_apply, ite_eq_left_iff.mpr (fun hn ↦ (hn rfl).elim),
      Matrix.one_apply_eq]
    exact G.wei_1 _ (List.getElem_mem k₁.isLt)
  · rw [WdgSys.weightMat_apply, ite_eq_right_iff.mpr (fun hm ↦ (h hm).elim),
      Matrix.one_apply_ne h]

end Weight

section UnweightedRelations

variable {α : Type*} [DecidableEq α] (G : SimpleBinaryWdgSys α)

/-- Unweighted out-degree matrix factorization `D_out = I_out * I_outᵀ`. -/
theorem rel_D_out_I_out :
    G.dOut = (G.outIncMat (R := ℝ)) * (G.outIncMat (R := ℝ))ᵀ := by
  have h := G.rel_D_out_I_out_weightMat
  rw [G.weightMat_eq_one, Matrix.mul_one] at h
  exact h

/-- Unweighted in-degree matrix factorization `D_in = I_in * I_inᵀ`. -/
theorem rel_D_in_I_in :
    G.dIn = (G.inIncMat (R := ℝ)) * (G.inIncMat (R := ℝ))ᵀ := by
  have h := G.rel_D_in_I_in_weightMat
  rw [G.weightMat_eq_one, Matrix.mul_one] at h
  exact h

/-- Unweighted adjacency matrix factorization `A = I_out * I_inᵀ`. -/
theorem rel_adj_Iout_Iin :
    G.adjMat = (G.outIncMat (R := ℝ)) * (G.inIncMat (R := ℝ))ᵀ := by
  have h := G.rel_adj_Iout_Iin_weightMat
  rw [G.weightMat_eq_one, Matrix.mul_one] at h
  exact h

/-- Unweighted Laplacian matrix factorization `L = I_out * Kᵀ`. -/
theorem rel_lap_inc :
    G.lapMat = (G.outIncMat (R := ℝ)) * (G.incMat (R := ℝ))ᵀ := by
  have h := G.rel_lap_inc_weightMat
  rw [G.weightMat_eq_one, Matrix.mul_one] at h
  exact h

end UnweightedRelations

end SimpleBinaryWdgSys

end Papers.arxiv_2603_25682
