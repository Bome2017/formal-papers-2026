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
public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power Dissipation in Resistive Circuits

Formalizes Section 7.2 (`NTM.tex:935–1043`) of Aksoy–Rashid–Hasan–Tahar (`arXiv:2603.25682v1`):
Ohm's law edge currents, Kirchhoff's current law (KCL) node injections via the Laplacian matrix,
edgewise and total power dissipation in symmetric resistive networks, and a canonical bridge from
`SymWdgSys` to `ElectricalNetwork.ResistorNetwork`.

## Main declarations

- `Papers.arxiv_2603_25682.WdgSys.curFlowBtwNodes`, `WdgSys.kclCinj`, `WdgSys.useful_eq1`,
  `WdgSys.lap_c_inj`, `WdgSys.kclCinj_eq_lapMat_mulVec`: Ohm's law current flow and KCL net
  injected current expressed via `G.lapMat *ᵥ v`.
- `Papers.arxiv_2603_25682.WdgSys.powerDissipated`, `WdgSys.powerDissipated_eq`,
  `WdgSys.powerDissipated_nonneg`: edgewise power dissipation `c_{ij}^2 / a_{ij}` and its
  unconditional algebraic form `a_{ij} (v_i - v_j)^2`.
- `Papers.arxiv_2603_25682.SymWdgSys.useful_eq2`, `SymWdgSys.total_pow_dissp`,
  `SymWdgSys.lapMat_posSemidef`: Dirichlet quadratic identity and total power dissipation
  `P_{dissipated} = vᵀ L v`.
- `Papers.arxiv_2603_25682.SymWdgSys.toResistorNetwork`,
  `SymWdgSys.toResistorNetwork_laplacianMatrix`, `SymWdgSys.toResistorNetwork_netCurrent`,
  `SymWdgSys.toResistorNetwork_dirichletEnergy`, `SymWdgSys.toResistorNetwork_ohmCurrent_eq`,
  `SymWdgSys.toResistorNetwork_flowEnergy_ohmCurrent`: canonical bridge to
  `ElectricalNetwork.ResistorNetwork`.
- `Papers.arxiv_2603_25682.threeNodeResistorSys`, `Papers.arxiv_2603_25682.symWdgSys_witness`:
  concrete non-vacuity and numerical circuit verification witness.

## Source correspondence

- `NTM.tex:935–1015`: Figure `\label{fig:rescirc}`, Equations `(\ref{cij})`–`(\ref{power})`,
  `cur_flow_btw_nodes`, `KCL_cinj`, `lap_c_inj`, `useful_eq1`, `power_dissipated`.
- `NTM.tex:1017–1043`: `total_pow_dissp` and `useful_eq2` in `sym_wdg_sys`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_25682

open scoped Matrix

/-! ### 1. Ohm's Law, KCL, and Edgewise Power Dissipation in `WdgSys` -/

namespace WdgSys

variable {α : Type*} [DecidableEq α] (G : WdgSys α)

/-- Current flowing from node `i` to node `j` induced by node voltage vector `v`, modeling Ohm's
law `c_{ij} = a_{ij} (v_i - v_j)` (`cur_flow_btw_nodes` in the source). -/
def curFlowBtwNodes (v : Fin G.nodes.length → ℝ) (i j : Fin G.nodes.length) : ℝ :=
  G.adjMat i j * (v i - v j)

theorem curFlowBtwNodes_def :
    G.curFlowBtwNodes = fun v i j ↦ G.adjMat i j * (v i - v j) := (rfl)

@[simp]
theorem curFlowBtwNodes_apply (v : Fin G.nodes.length → ℝ) (i j : Fin G.nodes.length) :
    G.curFlowBtwNodes v i j = G.adjMat i j * (v i - v j) := (rfl)

/-- No current flows across a self-loop `(i, i)` because the voltage difference vanishes. -/
theorem curFlowBtwNodes_self (v : Fin G.nodes.length → ℝ) (i : Fin G.nodes.length) :
    G.curFlowBtwNodes v i i = 0 := by
  simp

/-- Net injected current at node `i` obtained by summing edge currents over `j ≠ i` via
Kirchhoff's current law (`KCL_cinj` in the source). -/
def kclCinj (v : Fin G.nodes.length → ℝ) (i : Fin G.nodes.length) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, G.curFlowBtwNodes v i j

theorem kclCinj_def (v : Fin G.nodes.length → ℝ) (i : Fin G.nodes.length) :
    G.kclCinj v i = ∑ j ∈ Finset.univ.erase i, G.curFlowBtwNodes v i j := (rfl)

/-- Excluding `j = i` does not alter the total KCL current sum because `curFlowBtwNodes v i i = 0`,
even when the underlying graph has self-loops. -/
theorem kclCinj_eq_sum_univ (v : Fin G.nodes.length → ℝ) (i : Fin G.nodes.length) :
    G.kclCinj v i = ∑ j : Fin G.nodes.length, G.curFlowBtwNodes v i j := by
  rw [kclCinj_def, ← Finset.add_sum_erase Finset.univ (fun j ↦ G.curFlowBtwNodes v i j)
    (Finset.mem_univ i), G.curFlowBtwNodes_self, zero_add]

/-- Action of the Laplacian matrix on a voltage vector `v` (`useful_eq1` in the source):
`(L v)_i = ∑_{j ≠ i} a_{ij} (v_i - v_j)`. -/
theorem useful_eq1 (v : Fin G.nodes.length → ℝ) (i : Fin G.nodes.length) :
    (G.lapMat *ᵥ v) i = ∑ j ∈ Finset.univ.erase i, G.adjMat i j * (v i - v j) := by
  rw [G.lapMat_eq_outLaplacian, Matrix.outLaplacian_mulVec_apply,
    ← Finset.add_sum_erase Finset.univ (fun j ↦ G.adjMat i j * (v i - v j))
      (Finset.mem_univ i)]
  simp

/-- Equivalence between the KCL injected current at node `i` and `(L v)_i` (`lap_c_inj` in the
source). -/
theorem lap_c_inj (v : Fin G.nodes.length → ℝ) (i : Fin G.nodes.length) :
    G.kclCinj v i = (G.lapMat *ᵥ v) i := by
  rw [G.kclCinj_def, G.useful_eq1]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [G.curFlowBtwNodes_apply]

/-- Vector form of Kirchhoff's current law: `kclCinj v = L *ᵥ v`. -/
theorem kclCinj_eq_lapMat_mulVec (v : Fin G.nodes.length → ℝ) :
    G.kclCinj v = G.lapMat *ᵥ v :=
  funext (G.lap_c_inj v)

/-- Power dissipated along directed pair `(i, j)` (`power_dissipated` in the source), modeling
`P_{ij} = c_{ij}^2 r_{ij}` with conductance `a_{ij} = 1 / r_{ij}`. Under standard division by zero
(`1 / 0 = 0`), non-edges (`G.adjMat i j = 0`) have zero current and zero power dissipation. -/
noncomputable def powerDissipated (v : Fin G.nodes.length → ℝ) (i j : Fin G.nodes.length) : ℝ :=
  (G.curFlowBtwNodes v i j) ^ 2 * (1 / G.adjMat i j)

theorem powerDissipated_def (v : Fin G.nodes.length → ℝ) (i j : Fin G.nodes.length) :
    G.powerDissipated v i j = (G.curFlowBtwNodes v i j) ^ 2 * (1 / G.adjMat i j) := (rfl)

/-- Simplified conductance formula `powerDissipated v i j = a_{ij} (v_i - v_j)^2`, valid
unconditionally (including when `G.adjMat i j = 0`, where `1 / 0 = 0` and `0 ^ 2 * 0 = 0`). -/
theorem powerDissipated_eq (v : Fin G.nodes.length → ℝ) (i j : Fin G.nodes.length) :
    G.powerDissipated v i j = G.adjMat i j * (v i - v j) ^ 2 := by
  rw [powerDissipated_def, curFlowBtwNodes_apply]
  rcases eq_or_ne (G.adjMat i j) 0 with h0 | hne
  · rw [h0]; simp
  · field_simp

/-- Zero power is dissipated across any self-loop `(i, i)`. -/
theorem powerDissipated_self (v : Fin G.nodes.length → ℝ) (i : Fin G.nodes.length) :
    G.powerDissipated v i i = 0 := by
  rw [powerDissipated_eq, sub_self, zero_pow two_ne_zero, mul_zero]

/-- Power dissipated across every pair `(i, j)` is nonnegative. -/
theorem powerDissipated_nonneg (v : Fin G.nodes.length → ℝ) (i j : Fin G.nodes.length) :
    0 ≤ G.powerDissipated v i j := by
  rw [powerDissipated_eq]
  exact mul_nonneg (G.isNonnegWeightMatrix_adjMat i j) (sq_nonneg _)

/-- General symmetric-Laplacian quadratic form identity: whenever `G.lapMat` is symmetric,
`vᵀ L v = (1 / 2) ∑_{i, j} a_{ij} (v_i - v_j)^2`. -/
theorem dotProduct_lapMat_mulVec_of_isSymm (hsym : G.lapMat.IsSymm)
    (v : Fin G.nodes.length → ℝ) :
    dotProduct v (G.lapMat *ᵥ v) =
      (1 / 2 : ℝ) * ∑ i : Fin G.nodes.length, ∑ j : Fin G.nodes.length,
        G.adjMat i j * (v i - v j) ^ 2 := by
  rw [G.lapMat_eq_outLaplacian] at hsym ⊢
  have hadj : G.adjMat.IsSymm := (Matrix.isSymm_outLaplacian_iff G.adjMat).mp hsym
  rw [Matrix.dotProduct_outLaplacian_mulVec_eq_dirichlet hadj.isWeightBalanced v, one_div]

end WdgSys

/-! ### 2. Total Power Dissipation and Canonical `ResistorNetwork` Bridge in `SymWdgSys` -/

namespace SymWdgSys

variable {α : Type*} [DecidableEq α] (G : SymWdgSys α)

/-- In a symmetric resistive network, current flow is antisymmetric:
`c_{ij} = -c_{ji}`. -/
theorem curFlowBtwNodes_skew (v : Fin G.nodes.length → ℝ) (i j : Fin G.nodes.length) :
    G.curFlowBtwNodes v i j = -G.curFlowBtwNodes v j i := by
  rw [WdgSys.curFlowBtwNodes_apply, WdgSys.curFlowBtwNodes_apply, G.adjmat_sym.apply i j]
  ring

/-- Edge power dissipation in a symmetric network is independent of edge orientation. -/
theorem powerDissipated_symm (v : Fin G.nodes.length → ℝ) (i j : Fin G.nodes.length) :
    G.powerDissipated v i j = G.powerDissipated v j i := by
  rw [WdgSys.powerDissipated_eq, WdgSys.powerDissipated_eq, G.adjmat_sym.apply i j]
  ring

/-- Quadratic-form Dirichlet expansion for the Laplacian of a symmetric weighted graph
(`useful_eq2` in the source): `vᵀ L v = (1 / 2) ∑_{i, j} a_{ij} (v_i - v_j)^2`. -/
theorem useful_eq2 (v : Fin G.nodes.length → ℝ) :
    dotProduct v (G.lapMat *ᵥ v) =
      (1 / 2 : ℝ) * ∑ i : Fin G.nodes.length, ∑ j : Fin G.nodes.length,
        G.adjMat i j * (v i - v j) ^ 2 := by
  rw [G.lapMat_eq_outLaplacian,
    Matrix.dotProduct_outLaplacian_mulVec_eq_dirichlet G.adjmat_sym.isWeightBalanced v, one_div]

/-- Total power dissipation in a symmetric resistive electrical network equals `vᵀ L v`
(`total_pow_dissp` in the source). -/
theorem total_pow_dissp (v : Fin G.nodes.length → ℝ) :
    (1 / 2 : ℝ) * ∑ i : Fin G.nodes.length, ∑ j : Fin G.nodes.length,
      G.powerDissipated v i j = dotProduct v (G.lapMat *ᵥ v) := by
  rw [G.useful_eq2]
  refine congrArg ((1 / 2 : ℝ) * ·) ?_
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact G.powerDissipated_eq v i j

/-- Total power dissipated in a symmetric resistive network is always nonnegative. -/
theorem total_pow_dissp_nonneg (v : Fin G.nodes.length → ℝ) :
    0 ≤ dotProduct v (G.lapMat *ᵥ v) := by
  rw [← G.total_pow_dissp v]
  exact mul_nonneg (by positivity) <|
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ G.powerDissipated_nonneg v i j

/-- Canonical undirected resistor network on `Fin G.nodes.length` induced by a symmetric weighted
graph `G`. Diagonal conductances are zeroed (`if i = j then 0 else G.adjMat i j`) so
`conductance_self` holds even when `G` contains self-loops, while keeping the Laplacian matrix,
Kirchhoff currents, and Dirichlet energy identical. -/
def toResistorNetwork : ElectricalNetwork.ResistorNetwork (Fin G.nodes.length) where
  conductance i j := if i = j then 0 else G.adjMat i j
  conductance_nonneg i j := by
    split_ifs
    · exact le_rfl
    · exact G.isNonnegWeightMatrix_adjMat i j
  conductance_symm i j := by
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]
      exact (G.adjmat_sym.apply i j).symm
  conductance_self i := by simp

theorem toResistorNetwork_conductance (i j : Fin G.nodes.length) :
    G.toResistorNetwork.conductance i j = if i = j then 0 else G.adjMat i j := (rfl)

/-- On distinct vertices `i ≠ j`, the conductance of `G.toResistorNetwork` equals `G.adjMat i j`. -/
theorem toResistorNetwork_conductance_ne {i j : Fin G.nodes.length} (hij : i ≠ j) :
    G.toResistorNetwork.conductance i j = G.adjMat i j := by
  rw [toResistorNetwork_conductance, ite_eq_right_iff.mpr fun h ↦ (hij h).elim]

/-- The support graph of `G.toResistorNetwork` connects distinct indices `(i, j)` iff
`(G.nodes[i], G.nodes[j]) ∈ G.edges`. -/
theorem toResistorNetwork_supportGraph_adj (i j : Fin G.nodes.length) :
    G.toResistorNetwork.supportGraph.Adj i j ↔ i ≠ j ∧ (G.nodes[i], G.nodes[j]) ∈ G.edges := by
  rw [ElectricalNetwork.ResistorNetwork.supportGraph_adj, toResistorNetwork_conductance]
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte, WdgSys.adjMat_apply, true_and]
    exact (G.mem_edges_iff_wei_pos (G.nodes[i]) (G.nodes[j])).symm

/-- The matrix Laplacian of `G.toResistorNetwork` coincides identically with `G.lapMat` (even if
`G` has self-loops). -/
theorem toResistorNetwork_laplacianMatrix :
    G.toResistorNetwork.laplacianMatrix = G.lapMat := by
  ext i j
  rw [ElectricalNetwork.ResistorNetwork.laplacianMatrix_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, (G.laplacian_index i i).2 rfl,
      ← Finset.add_sum_erase Finset.univ (fun k ↦ G.toResistorNetwork.conductance i k)
        (Finset.mem_univ i),
      G.toResistorNetwork.conductance_self i, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact G.toResistorNetwork_conductance_ne (Finset.ne_of_mem_erase hk).symm
  · rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim, (G.laplacian_index i j).1 hij,
      G.toResistorNetwork_conductance_ne hij]

/-- Net currents of `G.toResistorNetwork` coincide with `G.lapMat *ᵥ v`. -/
theorem toResistorNetwork_netCurrent (v : Fin G.nodes.length → ℝ) :
    G.toResistorNetwork.netCurrent v = G.lapMat *ᵥ v := by
  rw [← ElectricalNetwork.ResistorNetwork.laplacianMatrix_mulVec_eq_netCurrent,
    G.toResistorNetwork_laplacianMatrix]

/-- Vertexwise net current in `G.toResistorNetwork` coincides with KCL injected current
`G.kclCinj v i`. -/
theorem toResistorNetwork_netCurrent_eq_kclCinj (v : Fin G.nodes.length → ℝ)
    (i : Fin G.nodes.length) :
    G.toResistorNetwork.netCurrent v i = G.kclCinj v i := by
  rw [congrFun (G.toResistorNetwork_netCurrent v) i, G.lap_c_inj]

/-- Total KCL injected current vanishes over the network: `∑ i, G.kclCinj v i = 0`. -/
theorem sum_kclCinj_eq_zero (v : Fin G.nodes.length → ℝ) :
    ∑ i : Fin G.nodes.length, G.kclCinj v i = 0 := by
  simp_rw [← G.toResistorNetwork_netCurrent_eq_kclCinj v]
  exact G.toResistorNetwork.sum_netCurrent_eq_zero v

/-- Dirichlet energy of `v` in `G.toResistorNetwork` equals the quadratic form `vᵀ L v`. -/
theorem toResistorNetwork_dirichletEnergy (v : Fin G.nodes.length → ℝ) :
    G.toResistorNetwork.dirichletEnergy v = dotProduct v (G.lapMat *ᵥ v) := by
  rw [← ElectricalNetwork.ResistorNetwork.dotProduct_laplacianMatrix_mulVec,
    G.toResistorNetwork_laplacianMatrix]

/-- Ohm currents in `G.toResistorNetwork` agree identically with `G.curFlowBtwNodes`, including
on the diagonal where `v i - v i = 0`. -/
theorem toResistorNetwork_ohmCurrent_eq (v : Fin G.nodes.length → ℝ)
    (i j : Fin G.nodes.length) :
    G.toResistorNetwork.ohmCurrent v i j = G.curFlowBtwNodes v i j := by
  rw [ElectricalNetwork.ResistorNetwork.ohmCurrent_apply, toResistorNetwork_conductance,
    WdgSys.curFlowBtwNodes_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim]

/-- Edgewise flow-energy density `r_{ij} c_{ij}^2` in `G.toResistorNetwork` equals
`G.powerDissipated v i j` for every pair `(i, j)`. -/
theorem toResistorNetwork_edge_power_eq (v : Fin G.nodes.length → ℝ)
    (i j : Fin G.nodes.length) :
    G.toResistorNetwork.resistance i j * (G.toResistorNetwork.ohmCurrent v i j) ^ 2 =
      G.powerDissipated v i j := by
  by_cases hij : i = j
  · subst hij
    rw [G.toResistorNetwork_ohmCurrent_eq, G.curFlowBtwNodes_self, zero_pow two_ne_zero, mul_zero,
      G.powerDissipated_self]
  · rw [ElectricalNetwork.ResistorNetwork.resistance_def, G.toResistorNetwork_conductance_ne hij,
      G.toResistorNetwork_ohmCurrent_eq, WdgSys.powerDissipated_def, one_div]
    ring

/-- Flow energy of the Ohm current in `G.toResistorNetwork` equals total power dissipation. -/
theorem toResistorNetwork_flowEnergy_ohmCurrent (v : Fin G.nodes.length → ℝ) :
    G.toResistorNetwork.flowEnergy (G.toResistorNetwork.ohmCurrent v) =
      (1 / 2 : ℝ) * ∑ i : Fin G.nodes.length, ∑ j : Fin G.nodes.length,
        G.powerDissipated v i j := by
  rw [ElectricalNetwork.ResistorNetwork.flowEnergy_ohmCurrent,
    G.toResistorNetwork_dirichletEnergy, G.total_pow_dissp]

/-- The Laplacian matrix `G.lapMat` of any symmetric weighted graph is positive semidefinite. -/
theorem lapMat_posSemidef : G.lapMat.PosSemidef := by
  rw [← G.toResistorNetwork_laplacianMatrix]
  exact G.toResistorNetwork.posSemidef_laplacianMatrix

end SymWdgSys

/-! ### 3. Nontrivial Resistive Circuit Witness -/

section Witnesses

/-- Symmetric three-node resistive path network on `ℕ` with edges `0 ↔ 1` (conductance `2`,
resistance `1 / 2`) and `1 ↔ 2` (conductance `3`, resistance `1 / 3`), plus a self-loop of weight
`5` at node `1` demonstrating that `toResistorNetwork` preserves `lapMat`, KCL currents, and
power dissipation even in the presence of self-loops. -/
def threeNodeResistorSys : SymWdgSys ℕ where
  nodes := [0, 1, 2]
  edges := [(0, 1), (1, 0), (1, 2), (2, 1), (1, 1)]
  network_wf := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> simp
  distincts := by decide
  edges_nempty := by decide
  no_multi_edg := by decide
  wei e :=
    if e = (0, 1) ∨ e = (1, 0) then 2
    else if e = (1, 2) ∨ e = (2, 1) then 3
    else if e = (1, 1) then 5
    else 0
  positive := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> norm_num
  zero := by
    intro x y
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · intro hmem
      have h01 : ¬ (x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0) := fun h ↦
        hmem (by rcases h with h | h <;> simp [h])
      have h12 : ¬ (x = 1 ∧ y = 2 ∨ x = 2 ∧ y = 1) := fun h ↦
        hmem (by rcases h with h | h <;> simp [h])
      have h11 : ¬ (x = 1 ∧ y = 1) := fun h ↦ hmem (by simp [h])
      simp [h01, h12, h11]
    · intro h0 hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        norm_num at h0
  symmetric := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he ⊢
    rcases he with rfl | rfl | rfl | rfl | rfl <;> simp
  sym_weight := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma threeNodeResistorSys_univ
    (i0 i1 i2 : Fin threeNodeResistorSys.nodes.length)
    (h0 : (i0 : ℕ) = 0) (h1 : (i1 : ℕ) = 1) (h2 : (i2 : ℕ) = 2) :
    (Finset.univ : Finset (Fin threeNodeResistorSys.nodes.length)) = {i0, i1, i2} := by
  ext ⟨k, hk⟩
  have hk3 : k < 3 := hk
  interval_cases k <;> simp [Fin.ext_iff, h0, h1, h2]

/-- Non-vacuity and concrete circuit verification for `SymWdgSys` and `total_pow_dissp`: on
`threeNodeResistorSys` with node voltages `(6, 2, 0)`, KCL injected currents are `(8, -2, -6)`
and total power dissipated equals `vᵀ L v = 44`. -/
theorem symWdgSys_witness :
    let G := threeNodeResistorSys
    let v : Fin G.nodes.length → ℝ :=
      fun i ↦ if (i : ℕ) = 0 then 6 else if (i : ℕ) = 1 then 2 else 0
    3 ≤ G.nodes.length ∧
      G.kclCinj v ⟨0, by simp [G, threeNodeResistorSys]⟩ = 8 ∧
      G.kclCinj v ⟨1, by simp [G, threeNodeResistorSys]⟩ = -2 ∧
      G.kclCinj v ⟨2, by simp [G, threeNodeResistorSys]⟩ = -6 ∧
      (1 / 2 : ℝ) * ∑ i : Fin G.nodes.length, ∑ j : Fin G.nodes.length,
        G.powerDissipated v i j = 44 := by
  dsimp only
  let G := threeNodeResistorSys
  let i0 : Fin G.nodes.length := ⟨0, by simp [G, threeNodeResistorSys]⟩
  let i1 : Fin G.nodes.length := ⟨1, by simp [G, threeNodeResistorSys]⟩
  let i2 : Fin G.nodes.length := ⟨2, by simp [G, threeNodeResistorSys]⟩
  let v : Fin G.nodes.length → ℝ :=
    fun i ↦ if (i : ℕ) = 0 then 6 else if (i : ℕ) = 1 then 2 else 0
  have huniv : (Finset.univ : Finset (Fin G.nodes.length)) = {i0, i1, i2} :=
    threeNodeResistorSys_univ i0 i1 i2 rfl rfl rfl
  have h01 : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
  have h02 : i0 ≠ i2 := by simp [Fin.ext_iff, i0, i2]
  have h12 : i1 ≠ i2 := by simp [Fin.ext_iff, i1, i2]
  have hk0 : G.kclCinj v i0 = 8 := by
    rw [G.kclCinj_eq_sum_univ v i0, huniv,
      Finset.sum_insert (by simp [h01, h02]),
      Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
    simp [G, threeNodeResistorSys, i0, i1, i2, v]
    norm_num
  have hk1 : G.kclCinj v i1 = -2 := by
    rw [G.kclCinj_eq_sum_univ v i1, huniv,
      Finset.sum_insert (by simp [h01, h02]),
      Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
    simp [G, threeNodeResistorSys, i0, i1, i2, v]
    norm_num
  have hk2 : G.kclCinj v i2 = -6 := by
    rw [G.kclCinj_eq_sum_univ v i2, huniv,
      Finset.sum_insert (by simp [h01, h02]),
      Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
    simp [G, threeNodeResistorSys, i0, i1, i2, v]
    norm_num
  have hpow : (1 / 2 : ℝ) * ∑ i : Fin G.nodes.length, ∑ j : Fin G.nodes.length,
      G.powerDissipated v i j = 44 := by
    rw [G.total_pow_dissp v, dotProduct, huniv,
      Finset.sum_insert (by simp [h01, h02]),
      Finset.sum_insert (by simp [h12]), Finset.sum_singleton,
      ← G.lap_c_inj v i0, ← G.lap_c_inj v i1, ← G.lap_c_inj v i2, hk0, hk1, hk2]
    simp [v, i0, i1, i2]
    norm_num
  exact ⟨by simp [threeNodeResistorSys], hk0, hk1, hk2, hpow⟩

end Witnesses

end Papers.arxiv_2603_25682
