module

/- Source paper attribution (adapted work):
Title: Efficient generation of Gaussian random fields on metric graphs via domain decomposition
and mass matrix lumping
Authors: Mihály Kovács, Gyula Molnár, Máté András Száraz
Source: arXiv:2605.02670v1 (2026-05-04), https://arxiv.org/abs/2605.02670v1
Copyright: Copyright (c) 2026 Mihály Kovács, Gyula Molnár, Máté András Száraz
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2605_02670.FEMDiscretization.Mesh
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Metric-Graph $P_1$ Mass and Stiffness Matrices, Edge Assembly, and Stencil Formulas

Formalization of the consistent and lumped mass matrices, stiffness matrix, shifted FEM operators,
exact 1D cell integration, general edge-sum assembly, and closed-form §3.2 stencil formulas
(9)–(13) and (17)–(21) from `arXiv:2605.02670v1`.

## Main declarations

* `FiniteElement.graphGradBilin`, `FiniteElement.consistentMassMatrix`,
  `FiniteElement.graphStiffnessMatrix`, `FiniteElement.lumpedMassMatrix`,
  `FiniteElement.femLinearMatrix`, `FiniteElement.femLumpedLinearMatrix`.
* `FiniteElement.edgeMassEntry`, `FiniteElement.edgeStiffnessEntry`,
  `FiniteElement.consistentMassMatrix_eq_sum`, `FiniteElement.graphStiffnessMatrix_eq_sum`.
* `FiniteElement.halfEdgeBEdge`, `FiniteElement.sum_incidHalfEdge_halfEdgeBEdge`,
  `FiniteElement.sum_incidHalfEdge_halfEdgeBEdge_eq_filter`, `FiniteElement.MeshAdjacent`.
* `FiniteElement.consistentMassMatrix_interior_self`,
  `FiniteElement.consistentMassMatrix_interior_adj`,
  `FiniteElement.consistentMassMatrix_vertex_self`,
  `FiniteElement.consistentMassMatrix_vertex_self_filter`,
  `FiniteElement.consistentMassMatrix_vertex_interior_adj`,
  `FiniteElement.consistentMassMatrix_eq_zero_of_not_adjacent`.
* `FiniteElement.graphStiffnessMatrix_interior_self`,
  `FiniteElement.graphStiffnessMatrix_interior_adj`,
  `FiniteElement.graphStiffnessMatrix_vertex_self`,
  `FiniteElement.graphStiffnessMatrix_vertex_self_filter`,
  `FiniteElement.graphStiffnessMatrix_vertex_interior_adj`,
  `FiniteElement.graphStiffnessMatrix_eq_zero_of_not_adjacent`.

## Source correspondence

* `main.tex`:
  * Section 2.4 (Eqs. (5)–(7), lines 167–202),
    Section 2.5 (Mass Lumping, lines 204–207),
    Section 3.2 (Phase 2: Global Setup, formulas (9)–(13) and (17)–(21), lines 228–258).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_02670.FEM

open MeasureTheory Set MetricGraph FiniteElement
open scoped ENNReal InnerProductSpace Matrix Topology

/-! ### 1. Consistent/Lumped Mass Matrices, Stiffness Matrix, and Shifted FEM Operators -/

section GraphGradBilin

variable {V BEdge : Type*} (G : MetricGraph V BEdge Empty) [Fintype BEdge]

/-- Continuous gradient Dirichlet bilinear form
$a_\Gamma(u, w) = \langle u', w' \rangle_{L^2(\Gamma)}$ on `G.FormDomain ∅`. -/
@[expose, nolint defsWithUnderscore]
def graphGradBilin : G.FormDomain ∅ →ₗ[ℝ] G.FormDomain ∅ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun u w ↦ ⟪FormDomain.toDerivL2 u, FormDomain.toDerivL2 w⟫_ℝ)
    (fun u₁ u₂ w ↦ by rw [map_add, inner_add_left])
    (fun c u w ↦ by rw [map_smul, real_inner_smul_left, smul_eq_mul])
    (fun u w₁ w₂ ↦ by rw [map_add, inner_add_right])
    (fun c u w ↦ by rw [map_smul, real_inner_smul_right, smul_eq_mul])

/-- Evaluation formula for `FiniteElement.graphGradBilin`. -/
@[simp, grind =]
theorem graphGradBilin_apply (u w : G.FormDomain ∅) :
    graphGradBilin G u w = ⟪FormDomain.toDerivL2 u, FormDomain.toDerivL2 w⟫_ℝ := rfl

/-- Symmetry of `FiniteElement.graphGradBilin`. -/
theorem graphGradBilin_symm (u w : G.FormDomain ∅) :
    graphGradBilin G u w = graphGradBilin G w u := by
  rw [graphGradBilin_apply, graphGradBilin_apply, real_inner_comm]

end GraphGradBilin

section MassAndStiffnessDefs

variable {V BEdge : Type*} [DecidableEq V] [DecidableEq BEdge]
  (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e)

/-- Consistent $P_1$ mass matrix $M_{ab} = \langle \phi_b, \phi_a \rangle_{L^2(\Gamma)}$ built as
`Matrix.gramMass` of `FormDomain.toL2` on `globalHatForm G n hn`. -/
@[expose, nolint defsWithUnderscore] def consistentMassMatrix [Fintype BEdge] :
    Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ :=
  Matrix.gramMass (FormDomain.toL2 (G := G) (D := ∅)).toLinearMap (globalHatForm G n hn)

/-- Definitional unfolding of `FiniteElement.consistentMassMatrix`. -/
theorem consistentMassMatrix_def [Fintype BEdge] :
    consistentMassMatrix G n hn =
      Matrix.gramMass (FormDomain.toL2 (G := G) (D := ∅)).toLinearMap
        (globalHatForm G n hn) := rfl

/-- Entry formula for `FiniteElement.consistentMassMatrix`. -/
theorem consistentMassMatrix_apply [Fintype BEdge] (a b : GraphMeshNode V BEdge n) :
    consistentMassMatrix G n hn a b =
      ⟪FormDomain.toL2 (globalHatForm G n hn b),
        FormDomain.toL2 (globalHatForm G n hn a)⟫_ℝ := rfl

/-- Symmetry of `FiniteElement.consistentMassMatrix`. -/
theorem isSymm_consistentMassMatrix [Fintype BEdge] :
    (consistentMassMatrix G n hn).IsSymm :=
  Matrix.isSymm_gramMass _ _

/-- Global $P_1$ stiffness matrix $G_{ab} = \langle \phi_b', \phi_a' \rangle_{L^2(\Gamma)}$ built
as `Matrix.galerkinStiffness` of `graphGradBilin G` on `globalHatForm G n hn`. -/
@[expose, nolint defsWithUnderscore] def graphStiffnessMatrix [Fintype BEdge] :
    Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ :=
  Matrix.galerkinStiffness (graphGradBilin G) (globalHatForm G n hn)

/-- Definitional unfolding of `FiniteElement.graphStiffnessMatrix`. -/
theorem graphStiffnessMatrix_def [Fintype BEdge] :
    graphStiffnessMatrix G n hn =
      Matrix.galerkinStiffness (graphGradBilin G) (globalHatForm G n hn) := rfl

/-- Entry formula for `FiniteElement.graphStiffnessMatrix`. -/
theorem graphStiffnessMatrix_apply [Fintype BEdge] (a b : GraphMeshNode V BEdge n) :
    graphStiffnessMatrix G n hn a b =
      ⟪FormDomain.toDerivL2 (globalHatForm G n hn b),
        FormDomain.toDerivL2 (globalHatForm G n hn a)⟫_ℝ := rfl

/-- Symmetry of `FiniteElement.graphStiffnessMatrix`. -/
theorem isSymm_graphStiffnessMatrix [Fintype BEdge] :
    (graphStiffnessMatrix G n hn).IsSymm :=
  Matrix.isSymm_galerkinStiffness _ (graphGradBilin_symm G)

/-- Row-sum lumped mass matrix $M^{\mathrm{lumped}} = \mathrm{diag}(\sum_b M_{ab})$. -/
@[expose, nolint defsWithUnderscore] def lumpedMassMatrix [Fintype V] [Fintype BEdge] :
    Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ :=
  Matrix.diagonal fun a ↦ ∑ b, consistentMassMatrix G n hn a b

/-- Definitional unfolding of `FiniteElement.lumpedMassMatrix`. -/
theorem lumpedMassMatrix_def [Fintype V] [Fintype BEdge] :
    lumpedMassMatrix G n hn =
      Matrix.diagonal fun a ↦ ∑ b, consistentMassMatrix G n hn a b := rfl

/-- Diagonal entry formula for `FiniteElement.lumpedMassMatrix`. -/
theorem lumpedMassMatrix_apply_self [Fintype V] [Fintype BEdge]
    (a : GraphMeshNode V BEdge n) :
    lumpedMassMatrix G n hn a a = ∑ b, consistentMassMatrix G n hn a b := by
  rw [lumpedMassMatrix_def, Matrix.diagonal_apply_eq]

/-- Shifted consistent FEM operator $A^{(l)} = c_I M + c_L G$ from Section 2.4. -/
@[expose, nolint defsWithUnderscore] def femLinearMatrix [Fintype BEdge] (cI cL : ℝ) :
    Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ :=
  cI • consistentMassMatrix G n hn + cL • graphStiffnessMatrix G n hn

/-- Definitional unfolding of `FiniteElement.femLinearMatrix`. -/
theorem femLinearMatrix_def [Fintype BEdge] (cI cL : ℝ) :
    femLinearMatrix G n hn cI cL =
      cI • consistentMassMatrix G n hn + cL • graphStiffnessMatrix G n hn := rfl

/-- Shifted lumped-mass FEM operator
$A_{\mathrm{lumped}}^{(l)} = c_I M^{\mathrm{lumped}} + c_L G$. -/
@[expose, nolint defsWithUnderscore]
def femLumpedLinearMatrix [Fintype V] [Fintype BEdge] (cI cL : ℝ) :
    Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ :=
  cI • lumpedMassMatrix G n hn + cL • graphStiffnessMatrix G n hn

/-- Definitional unfolding of `FiniteElement.femLumpedLinearMatrix`. -/
theorem femLumpedLinearMatrix_def [Fintype V] [Fintype BEdge] (cI cL : ℝ) :
    femLumpedLinearMatrix G n hn cI cL =
      cI • lumpedMassMatrix G n hn + cL • graphStiffnessMatrix G n hn := rfl

end MassAndStiffnessDefs

/-! ### 2. Exact 1D $P_1$ Cell Integration and Mesh Splitting -/

section CellIntegrals

/-- Exact 1D $P_1$ cell integral
$\int_a^b \left(\frac{x - a}{b - a}\right)^2 dx = \frac{b-a}{3}$. -/
theorem intervalIntegral_linear_sq_left {a b : ℝ} (hab : a < b) :
    ∫ x in a..b, ((x - a) / (b - a)) ^ 2 = (b - a) / 3 := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ (t - a) ^ 3 / (3 * (b - a) ^ 2))
    (fun x _ ↦ by
      convert (((hasDerivAt_id' x).sub_const a).pow 3).div_const (3 * (b - a) ^ 2) using 1
      norm_num; field_simp [hba])
    ((by fun_prop : Continuous fun x ↦ ((x - a) / (b - a)) ^ 2).intervalIntegrable a b)]
  field_simp [hba]; ring

/-- Exact 1D $P_1$ cell integral
$\int_a^b \left(\frac{b - x}{b - a}\right)^2 dx = \frac{b-a}{3}$. -/
theorem intervalIntegral_linear_sq_right {a b : ℝ} (hab : a < b) :
    ∫ x in a..b, ((b - x) / (b - a)) ^ 2 = (b - a) / 3 := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ -((b - t) ^ 3) / (3 * (b - a) ^ 2))
    (fun x _ ↦ by
      convert ((((hasDerivAt_id' x).const_sub b).pow 3).neg).div_const
        (3 * (b - a) ^ 2) using 1
      norm_num; field_simp [hba])
    ((by fun_prop : Continuous fun x ↦ ((b - x) / (b - a)) ^ 2).intervalIntegrable a b)]
  field_simp [hba]; ring

/-- Exact 1D $P_1$ cell cross integral
$\int_a^b \frac{b - x}{b - a} \cdot \frac{x - a}{b - a} dx = \frac{b-a}{6}$. -/
theorem intervalIntegral_linear_cross {a b : ℝ} (hab : a < b) :
    ∫ x in a..b, ((b - x) / (b - a)) * ((x - a) / (b - a)) = (b - a) / 6 := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ ((b - a) * (t - a) ^ 2 / 2 - (t - a) ^ 3 / 3) / (b - a) ^ 2)
    (fun x _ ↦ by
      convert (((((hasDerivAt_id' x).sub_const a).pow 2).const_mul (b - a)).div_const 2 |>.sub
        ((((hasDerivAt_id' x).sub_const a).pow 3).div_const 3)).div_const ((b - a) ^ 2) using 1
      norm_num; field_simp [hba]; ring)
    ((by fun_prop : Continuous fun x ↦
      ((b - x) / (b - a)) * ((x - a) / (b - a))).intervalIntegrable a b)]
  field_simp [hba]; ring

/-- Splitting an interval integral over the `m` uniform cells of `[a, b]`. -/
theorem sum_intervalIntegral_p1Mesh {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 0 < m)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b) :
    ∑ k : Fin m,
        ∫ x in (p1Node a b hab m hm k.castSucc).1..(p1Node a b hab m hm k.succ).1, f x =
      ∫ x in a..b, f x := by
  let node : ℕ → ℝ := fun r ↦ a + (r : ℝ) * ((b - a) / m)
  have hnode_mem : ∀ r ≤ m, node r ∈ uIcc a b := fun r hr ↦ by
    rw [uIcc_of_le hab.le]
    have hstep : 0 ≤ (b - a) / m := div_nonneg (sub_nonneg.mpr hab.le) (Nat.cast_nonneg _)
    refine ⟨by dsimp [node]; nlinarith [Nat.cast_nonneg (α := ℝ) r], ?_⟩
    dsimp [node]
    have hrm : (r : ℝ) ≤ m := Nat.cast_le.mpr hr
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    calc a + (r : ℝ) * ((b - a) / m)
        ≤ a + (m : ℝ) * ((b - a) / m) := by gcongr
      _ = b := by field_simp [hm_ne]; ring
  have hsum : ∑ k : Fin m,
        ∫ x in (p1Node a b hab m hm k.castSucc).1..(p1Node a b hab m hm k.succ).1, f x =
      ∑ k : Fin m, ∫ x in node k.1..node (k.1 + 1), f x :=
    Finset.sum_congr rfl fun k _ ↦ by
      simp only [coe_p1Node, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, node]
  rw [hsum, Fin.sum_univ_eq_sum_range (fun r ↦ ∫ x in node r..node (r + 1), f x),
    intervalIntegral.sum_integral_adjacent_intervals fun r hr ↦
      hf.mono_set (uIcc_subset_uIcc (hnode_mem r (by omega)) (hnode_mem (r + 1) (by omega)))]
  have h0 : node 0 = a := by simp [node]
  have hm_eq : node m = b := by
    dsimp [node]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp [hm_ne]; ring
  rw [h0, hm_eq]

private lemma p1HatReal_on_cell_left {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 0 < m)
    (k : Fin m) {x : ℝ}
    (hx : x ∈ Icc (p1Node a b hab m hm k.castSucc).1 (p1Node a b hab m hm k.succ).1) :
    p1HatReal a b hab m hm k.castSucc x =
      ((p1Node a b hab m hm k.succ).1 - x) / p1Step a b m := by
  have hh := p1Step_pos hab hm
  have hdiff := coe_p1Node_succ_sub_castSucc a b hab m hm k
  rw [p1HatReal_def, abs_of_nonneg (sub_nonneg.mpr hx.1), show 1 -
      (x - (p1Node a b hab m hm k.castSucc).1) / p1Step a b m =
      ((p1Node a b hab m hm k.succ).1 - x) / p1Step a b m by
      rw [eq_div_iff hh.ne']
      linarith [div_mul_cancel₀ (x - (p1Node a b hab m hm k.castSucc).1) hh.ne'],
    max_eq_right (div_nonneg (sub_nonneg.mpr hx.2) hh.le)]

private lemma p1HatReal_on_cell_right {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 0 < m)
    (k : Fin m) {x : ℝ}
    (hx : x ∈ Icc (p1Node a b hab m hm k.castSucc).1 (p1Node a b hab m hm k.succ).1) :
    p1HatReal a b hab m hm k.succ x =
      (x - (p1Node a b hab m hm k.castSucc).1) / p1Step a b m := by
  have hh := p1Step_pos hab hm
  have hdiff := coe_p1Node_succ_sub_castSucc a b hab m hm k
  rw [p1HatReal_def, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.2), show 1 -
      ((p1Node a b hab m hm k.succ).1 - x) / p1Step a b m =
      (x - (p1Node a b hab m hm k.castSucc).1) / p1Step a b m by
      rw [eq_div_iff hh.ne']
      linarith [div_mul_cancel₀ ((p1Node a b hab m hm k.succ).1 - x) hh.ne'],
    max_eq_right (div_nonneg (sub_nonneg.mpr hx.1) hh.le)]

private lemma p1HatReal_on_cell_other {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 0 < m)
    (k : Fin m) {j : Fin (m + 1)} (h1 : j ≠ k.castSucc) (h2 : j ≠ k.succ) {x : ℝ}
    (hx : x ∈ Icc (p1Node a b hab m hm k.castSucc).1 (p1Node a b hab m hm k.succ).1) :
    p1HatReal a b hab m hm j x = 0 := by
  have hmem : x ∈ Icc a b :=
    ⟨(p1Node a b hab m hm k.castSucc).2.1.trans hx.1, hx.2.trans (p1Node a b hab m hm k.succ).2.2⟩
  rw [p1HatReal_eq_p1HatFun hab hm j hmem]
  refine p1HatFun_eq_zero_of_step_le_abs a b hab m hm j ?_
  have hj1 : j.1 ≠ k.1 := fun h ↦ h1 (Fin.ext h)
  have hj2 : j.1 ≠ k.1 + 1 := fun h ↦ h2 (Fin.ext h)
  rcases lt_or_gt_of_ne hj1 with hlt | hgt
  · let j1 : Fin (m + 1) := ⟨j.1 + 1, by omega⟩
    have hmono : (p1Node a b hab m hm j1).1 ≤ (p1Node a b hab m hm k.castSucc).1 :=
      (strictMono_p1Node a b hab m hm).monotone (Fin.mk_le_mk.mpr hlt)
    have hstep : (p1Node a b hab m hm j1).1 - (p1Node a b hab m hm j).1 = p1Step a b m := by
      simp only [coe_p1Node, j1, Nat.cast_add, Nat.cast_one, p1Step_def]; ring
    exact (by linarith [hx.1] : p1Step a b m ≤ x - (p1Node a b hab m hm j).1).trans
      (le_abs_self _)
  · have hge : k.1 + 1 + 1 ≤ j.1 := by omega
    let j0 : Fin (m + 1) := ⟨j.1 - 1, by omega⟩
    have hmono : (p1Node a b hab m hm k.succ).1 ≤ (p1Node a b hab m hm j0).1 :=
      (strictMono_p1Node a b hab m hm).monotone (Fin.mk_le_mk.mpr (show k.1 + 1 ≤ j.1 - 1 by omega))
    have hstep : (p1Node a b hab m hm j).1 - (p1Node a b hab m hm j0).1 = p1Step a b m := by
      simp only [coe_p1Node, j0]
      have hjpos : (1 : ℕ) ≤ j.1 := by omega
      have hjsub : ((j.1 - 1 : ℕ) : ℝ) = (j.1 : ℝ) - 1 := by
        rw [Nat.cast_sub hjpos, Nat.cast_one]
      rw [hjsub, p1Step_def]
      ring
    rw [abs_sub_comm]
    exact (by linarith [hx.2] : p1Step a b m ≤ (p1Node a b hab m hm j).1 - x).trans
      (le_abs_self _)

private lemma p1HatSlope_on_cell_left {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 0 < m)
    (k : Fin m) {x : ℝ}
    (hx : x ∈ Ioo (p1Node a b hab m hm k.castSucc).1 (p1Node a b hab m hm k.succ).1) :
    p1HatSlope a b hab m hm k.castSucc x = -(1 / p1Step a b m) := by
  have hdiff := coe_p1Node_succ_sub_castSucc a b hab m hm k
  have hx1 : (p1Node a b hab m hm k.castSucc).1 < x := hx.1
  have hx2 : x < (p1Node a b hab m hm k.succ).1 := hx.2
  rw [p1HatSlope_def]
  split_ifs with hs1 hs2
  · linarith [hs1.2]
  · rfl
  · exact absurd ⟨hx1, by linarith⟩ hs2

private lemma p1HatSlope_on_cell_right {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 0 < m)
    (k : Fin m) {x : ℝ}
    (hx : x ∈ Ioo (p1Node a b hab m hm k.castSucc).1 (p1Node a b hab m hm k.succ).1) :
    p1HatSlope a b hab m hm k.succ x = 1 / p1Step a b m := by
  have hdiff := coe_p1Node_succ_sub_castSucc a b hab m hm k
  have hx1 : (p1Node a b hab m hm k.castSucc).1 < x := hx.1
  have hx2 : x < (p1Node a b hab m hm k.succ).1 := hx.2
  rw [p1HatSlope_def]
  split_ifs with hs1 hs2
  · rfl
  · exact absurd ⟨by linarith, hx2⟩ hs1
  · exact absurd ⟨by linarith, hx2⟩ hs1

private lemma p1HatSlope_on_cell_other {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 0 < m)
    (k : Fin m) {j : Fin (m + 1)} (h1 : j ≠ k.castSucc) (h2 : j ≠ k.succ) {x : ℝ}
    (hx : x ∈ Ioo (p1Node a b hab m hm k.castSucc).1 (p1Node a b hab m hm k.succ).1) :
    p1HatSlope a b hab m hm j x = 0 := by
  have hx1 : (p1Node a b hab m hm k.castSucc).1 < x := hx.1
  have hx2 : x < (p1Node a b hab m hm k.succ).1 := hx.2
  have hj1 : j.1 ≠ k.1 := fun h ↦ h1 (Fin.ext h)
  have hj2 : j.1 ≠ k.1 + 1 := fun h ↦ h2 (Fin.ext h)
  rw [p1HatSlope_def]
  rcases lt_or_gt_of_ne hj1 with hlt | hgt
  · let j1 : Fin (m + 1) := ⟨j.1 + 1, by omega⟩
    have hmono : (p1Node a b hab m hm j1).1 ≤ (p1Node a b hab m hm k.castSucc).1 :=
      (strictMono_p1Node a b hab m hm).monotone (Fin.mk_le_mk.mpr hlt)
    have hstep : (p1Node a b hab m hm j1).1 - (p1Node a b hab m hm j).1 = p1Step a b m := by
      simp only [coe_p1Node, j1, Nat.cast_add, Nat.cast_one, p1Step_def]; ring
    have hlt_j : (p1Node a b hab m hm j).1 < (p1Node a b hab m hm k.castSucc).1 :=
      (strictMono_p1Node a b hab m hm) (Fin.mk_lt_mk.mpr hlt)
    split_ifs with hs1 hs2
    · linarith [hs1.2]
    · linarith [hs2.2]
    · rfl
  · have hge : k.1 + 1 + 1 ≤ j.1 := by omega
    let j0 : Fin (m + 1) := ⟨j.1 - 1, by omega⟩
    have hmono : (p1Node a b hab m hm k.succ).1 ≤ (p1Node a b hab m hm j0).1 :=
      (strictMono_p1Node a b hab m hm).monotone (Fin.mk_le_mk.mpr (show k.1 + 1 ≤ j.1 - 1 by omega))
    have hstep : (p1Node a b hab m hm j).1 - (p1Node a b hab m hm j0).1 = p1Step a b m := by
      simp only [coe_p1Node, j0]
      have hjpos : (1 : ℕ) ≤ j.1 := by omega
      have hjsub : ((j.1 - 1 : ℕ) : ℝ) = (j.1 : ℝ) - 1 := by
        rw [Nat.cast_sub hjpos, Nat.cast_one]
      rw [hjsub, p1Step_def]
      ring
    have hgt_j : (p1Node a b hab m hm k.succ).1 < (p1Node a b hab m hm j).1 :=
      (strictMono_p1Node a b hab m hm) (Fin.mk_lt_mk.mpr (by omega))
    split_ifs with hs1 hs2
    · linarith [hs1.1]
    · linarith [hs2.1]
    · rfl

end CellIntegrals

/-! ### 3. Edge-Sum Assembly and §3.2 Stencil Formulas -/

section EdgeAssembly

/-- Closed-form 1D $P_1$ consistent mass entry on a uniform `m`-cell mesh of step `h`. -/
@[expose, nolint defsWithUnderscore] def edgeMassEntry (h : ℝ) (m : ℕ) (j l : Fin (m + 1)) : ℝ :=
  if j = l then if j.1 = 0 ∨ j.1 = m then h / 3 else 2 * h / 3
  else if j.1 + 1 = l.1 ∨ l.1 + 1 = j.1 then h / 6
  else 0

/-- Definitional unfolding of `FiniteElement.edgeMassEntry`. -/
theorem edgeMassEntry_def (h : ℝ) (m : ℕ) (j l : Fin (m + 1)) :
    edgeMassEntry h m j l =
      if j = l then if j.1 = 0 ∨ j.1 = m then h / 3 else 2 * h / 3
      else if j.1 + 1 = l.1 ∨ l.1 + 1 = j.1 then h / 6
      else 0 := rfl

/-- Nonnegativity of `edgeMassEntry h m j l` whenever `0 ≤ h`. -/
theorem edgeMassEntry_nonneg {h : ℝ} (hh : 0 ≤ h) (m : ℕ) (j l : Fin (m + 1)) :
    0 ≤ edgeMassEntry h m j l := by
  dsimp only [edgeMassEntry]
  split_ifs <;> linarith

/-- Closed-form 1D $P_1$ stiffness entry on a uniform `m`-cell mesh of step `h`. -/
@[expose, nolint defsWithUnderscore]
def edgeStiffnessEntry (h : ℝ) (m : ℕ) (j l : Fin (m + 1)) : ℝ :=
  if j = l then if j.1 = 0 ∨ j.1 = m then 1 / h else 2 / h
  else if j.1 + 1 = l.1 ∨ l.1 + 1 = j.1 then -(1 / h)
  else 0

/-- Definitional unfolding of `FiniteElement.edgeStiffnessEntry`. -/
theorem edgeStiffnessEntry_def (h : ℝ) (m : ℕ) (j l : Fin (m + 1)) :
    edgeStiffnessEntry h m j l =
      if j = l then if j.1 = 0 ∨ j.1 = m then 1 / h else 2 / h
      else if j.1 + 1 = l.1 ∨ l.1 + 1 = j.1 then -(1 / h)
      else 0 := rfl

/-- Row sum of `edgeMassEntry h m j` over `l : Fin (m + 1)`. -/
theorem sum_edgeMassEntry_row (h : ℝ) {m : ℕ} (hm : 1 ≤ m) (j : Fin (m + 1)) :
    (∑ l : Fin (m + 1), edgeMassEntry h m j l) =
      if j.1 = 0 ∨ j.1 = m then h / 2 else h := by
  have hsplit : ∀ l : Fin (m + 1),
      edgeMassEntry h m j l =
        (if l = j then (if j.1 = 0 ∨ j.1 = m then h / 3 else 2 * h / 3) else 0) +
        (if l.1 = j.1 + 1 then h / 6 else 0) +
        (if l.1 + 1 = j.1 then h / 6 else 0) := fun l ↦ by
    dsimp only [edgeMassEntry]
    by_cases hjl : j = l
    · subst hjl
      have h1 : j.1 ≠ j.1 + 1 := by omega
      have h2 : j.1 + 1 ≠ j.1 := by omega
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right h1, ite_eq_right h2, add_zero, add_zero]
    · have hne : l ≠ j := fun heq ↦ hjl heq.symm
      rw [ite_eq_right hjl, ite_eq_right hne, zero_add]
      by_cases h1 : j.1 + 1 = l.1
      · have h2 : l.1 + 1 ≠ j.1 := by omega
        rw [ite_eq_left (Or.inl h1), ite_eq_left h1.symm, ite_eq_right h2, add_zero]
      · by_cases h2 : l.1 + 1 = j.1
        · rw [ite_eq_left (Or.inr h2), ite_eq_right (fun heq ↦ h1 heq.symm), ite_eq_left h2,
            zero_add]
        · rw [ite_eq_right (not_or.mpr ⟨h1, h2⟩), ite_eq_right (fun heq ↦ h1 heq.symm),
            ite_eq_right h2, add_zero]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have s0 : (∑ l : Fin (m + 1),
      if l = j then (if j.1 = 0 ∨ j.1 = m then h / 3 else 2 * h / 3) else 0) =
      if j.1 = 0 ∨ j.1 = m then h / 3 else 2 * h / 3 := by
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j)]
  have s1 : (∑ l : Fin (m + 1), if l.1 = j.1 + 1 then h / 6 else 0) =
      if j.1 < m then h / 6 else 0 := by
    by_cases hj : j.1 < m
    · let l1 : Fin (m + 1) := ⟨j.1 + 1, by omega⟩
      have hEq : ∀ l : Fin (m + 1),
          (if l.1 = j.1 + 1 then h / 6 else 0) = if l = l1 then h / 6 else 0 := fun l ↦ by
        by_cases hl : l = l1
        · subst hl; simp [l1]
        · have hne : l.1 ≠ j.1 + 1 := fun hval ↦ hl (Fin.ext (by simp [l1, hval]))
          rw [ite_eq_right hne, ite_eq_right hl]
      simp_rw [hEq]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ l1), ite_eq_left hj]
    · have h0 : ∀ l : Fin (m + 1), (if l.1 = j.1 + 1 then h / 6 else 0) = 0 := fun l ↦ by
        have hne : l.1 ≠ j.1 + 1 := by have := l.isLt; omega
        rw [ite_eq_right hne]
      simp_rw [h0, Finset.sum_const_zero, ite_eq_right hj]
  have s2 : (∑ l : Fin (m + 1), if l.1 + 1 = j.1 then h / 6 else 0) =
      if 0 < j.1 then h / 6 else 0 := by
    by_cases hj : 0 < j.1
    · let l0 : Fin (m + 1) := ⟨j.1 - 1, by have := j.isLt; omega⟩
      have hEq : ∀ l : Fin (m + 1),
          (if l.1 + 1 = j.1 then h / 6 else 0) = if l = l0 then h / 6 else 0 := fun l ↦ by
        by_cases hl : l = l0
        · subst hl; simp [l0, show j.1 - 1 + 1 = j.1 by omega]
        · have hne : l.1 + 1 ≠ j.1 := fun hval ↦ hl (Fin.ext (by
            change l.1 = j.1 - 1; omega))
          rw [ite_eq_right hne, ite_eq_right hl]
      simp_rw [hEq]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ l0), ite_eq_left hj]
    · have h0 : ∀ l : Fin (m + 1), (if l.1 + 1 = j.1 then h / 6 else 0) = 0 := fun l ↦ by
        have hne : l.1 + 1 ≠ j.1 := by omega
        rw [ite_eq_right hne]
      simp_rw [h0, Finset.sum_const_zero, ite_eq_right hj]
  rw [s0, s1, s2]
  have hm0 : 0 < m := by omega
  by_cases hj0 : j.1 = 0
  · have hjlt : j.1 < m := by omega
    have hnot : ¬ (0 < j.1) := by omega
    rw [ite_eq_left (Or.inl hj0), ite_eq_left (Or.inl hj0), ite_eq_left hjlt, ite_eq_right hnot]
    ring
  · by_cases hjm : j.1 = m
    · have hjgt : 0 < j.1 := by omega
      have hnot : ¬ (j.1 < m) := by omega
      rw [ite_eq_left (Or.inr hjm), ite_eq_left (Or.inr hjm), ite_eq_right hnot, ite_eq_left hjgt]
      ring
    · have hjlt : j.1 < m := by have := j.isLt; omega
      have hjgt : 0 < j.1 := by omega
      rw [ite_eq_right (not_or.mpr ⟨hj0, hjm⟩), ite_eq_right (not_or.mpr ⟨hj0, hjm⟩),
        ite_eq_left hjlt, ite_eq_left hjgt]
      ring

/-- Local two-node cell contribution `(cDiag, cOff)` for cell `k` of a uniform `m`-cell mesh. -/
@[expose, nolint defsWithUnderscore]
def cellPairSum (cDiag cOff : ℝ) {m : ℕ} (k : Fin m) (j l : Fin (m + 1)) : ℝ :=
  (if j = k.castSucc ∧ l = k.castSucc then cDiag else 0) +
  (if j = k.succ ∧ l = k.succ then cDiag else 0) +
  (if j = k.castSucc ∧ l = k.succ then cOff else 0) +
  (if j = k.succ ∧ l = k.castSucc then cOff else 0)

/-- Definitional unfolding of `FiniteElement.cellPairSum`. -/
theorem cellPairSum_def (cDiag cOff : ℝ) {m : ℕ} (k : Fin m) (j l : Fin (m + 1)) :
    cellPairSum cDiag cOff k j l =
      (if j = k.castSucc ∧ l = k.castSucc then cDiag else 0) +
      (if j = k.succ ∧ l = k.succ then cDiag else 0) +
      (if j = k.castSucc ∧ l = k.succ then cOff else 0) +
      (if j = k.succ ∧ l = k.castSucc then cOff else 0) := rfl

private lemma sum_ite_castSucc_castSucc {m : ℕ} (c : ℝ) (j l : Fin (m + 1)) :
    (∑ k : Fin m, if j = k.castSucc ∧ l = k.castSucc then c else 0) =
      if j = l ∧ j.1 < m then c else 0 := by
  by_cases h : j = l ∧ j.1 < m
  · rcases h with ⟨rfl, hjm⟩
    let k0 : Fin m := ⟨j.1, hjm⟩
    rw [ite_eq_left ⟨rfl, hjm⟩, Finset.sum_eq_single k0]
    · simp [k0]
    · intro k _ hk
      have hne : j ≠ k.castSucc := fun heq ↦ hk (Fin.ext (by
        have := congrArg Fin.val heq
        change j.1 = k.1 at this
        change k.1 = j.1
        omega))
      simp [hne]
    · intro hk0; exact absurd (Finset.mem_univ k0) hk0
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [ite_eq_right]
    rintro ⟨rfl, hl⟩
    exact h ⟨hl.symm, k.isLt⟩

private lemma sum_ite_succ_succ {m : ℕ} (c : ℝ) (j l : Fin (m + 1)) :
    (∑ k : Fin m, if j = k.succ ∧ l = k.succ then c else 0) =
      if j = l ∧ 0 < j.1 then c else 0 := by
  by_cases h : j = l ∧ 0 < j.1
  · rcases h with ⟨rfl, hj0⟩
    let k0 : Fin m := ⟨j.1 - 1, by have := j.isLt; omega⟩
    rw [ite_eq_left ⟨rfl, hj0⟩, Finset.sum_eq_single k0]
    · have hjk : j = k0.succ := Fin.ext (by simp [k0]; omega)
      simp [hjk]
    · intro k _ hk
      have hne : j ≠ k.succ := fun heq ↦ hk (Fin.ext (by
        have := congrArg Fin.val heq
        change j.1 = k.1 + 1 at this
        change k.1 = j.1 - 1
        omega))
      simp [hne]
    · intro hk0; exact absurd (Finset.mem_univ k0) hk0
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [ite_eq_right]
    rintro ⟨rfl, hl⟩
    exact h ⟨hl.symm, by simp [Fin.val_succ]⟩

private lemma sum_ite_castSucc_succ {m : ℕ} (c : ℝ) (j l : Fin (m + 1)) :
    (∑ k : Fin m, if j = k.castSucc ∧ l = k.succ then c else 0) =
      if j.1 + 1 = l.1 then c else 0 := by
  by_cases h : j.1 + 1 = l.1
  · let k0 : Fin m := ⟨j.1, by have := l.isLt; omega⟩
    rw [ite_eq_left h, Finset.sum_eq_single k0]
    · have hj : j = k0.castSucc := Fin.ext rfl
      have hl : l = k0.succ := Fin.ext (by simp [k0, h])
      simp [hj, hl]
    · intro k _ hk
      have hne : j ≠ k.castSucc := fun heq ↦ hk (Fin.ext (by
        have := congrArg Fin.val heq
        change j.1 = k.1 at this
        change k.1 = j.1
        omega))
      simp [hne]
    · intro hk0; exact absurd (Finset.mem_univ k0) hk0
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [ite_eq_right]
    rintro ⟨rfl, rfl⟩
    exact h rfl

private lemma sum_ite_succ_castSucc {m : ℕ} (c : ℝ) (j l : Fin (m + 1)) :
    (∑ k : Fin m, if j = k.succ ∧ l = k.castSucc then c else 0) =
      if l.1 + 1 = j.1 then c else 0 := by
  have hswap : ∀ k : Fin m,
      (if j = k.succ ∧ l = k.castSucc then c else 0) =
        if l = k.castSucc ∧ j = k.succ then c else 0 := fun k ↦ by
    simp only [and_comm]
  simp_rw [hswap]
  exact sum_ite_castSucc_succ c l j

/-- Cell-by-cell decomposition of `edgeMassEntry h m j l`. -/
theorem sum_cellPairSum_mass (h : ℝ) {m : ℕ} (hm : 1 ≤ m) (j l : Fin (m + 1)) :
    (∑ k : Fin m, cellPairSum (h / 3) (h / 6) k j l) = edgeMassEntry h m j l := by
  simp only [cellPairSum, Finset.sum_add_distrib, sum_ite_castSucc_castSucc, sum_ite_succ_succ,
    sum_ite_castSucc_succ, sum_ite_succ_castSucc, edgeMassEntry]
  have hm0 : m ≠ 0 := by omega
  by_cases hjl : j = l
  · subst hjl
    have hlt : ¬ (j.1 + 1 = j.1) := by omega
    simp only [↓reduceIte, hlt, add_zero]
    by_cases hj0 : j.1 = 0
    · simp [hj0, hm0]
    · by_cases hjm : j.1 = m
      · simp [hjm, hm0]
      · have hpos : 0 < j.1 := by omega
        have hltm : j.1 < m := by have := j.isLt; omega
        simp [hj0, hjm, hpos, hltm]
        ring
  · simp only [hjl, ↓reduceIte, false_and, zero_add]
    by_cases h1 : j.1 + 1 = l.1
    · have h2 : ¬ (l.1 + 1 = j.1) := by omega
      simp [h1, h2]
    · by_cases h2 : l.1 + 1 = j.1
      · simp [h1, h2]
      · simp [h1, h2]

private lemma sum_cellPairSum_stiffness (h : ℝ) {m : ℕ} (hm : 1 ≤ m) (j l : Fin (m + 1)) :
    (∑ k : Fin m, cellPairSum (1 / h) (-(1 / h)) k j l) = edgeStiffnessEntry h m j l := by
  simp only [cellPairSum, Finset.sum_add_distrib, sum_ite_castSucc_castSucc, sum_ite_succ_succ,
    sum_ite_castSucc_succ, sum_ite_succ_castSucc, edgeStiffnessEntry]
  have hm0 : m ≠ 0 := by omega
  by_cases hjl : j = l
  · subst hjl
    have hlt : ¬ (j.1 + 1 = j.1) := by omega
    simp only [↓reduceIte, hlt, add_zero]
    by_cases hj0 : j.1 = 0
    · simp [hj0, hm0]
    · by_cases hjm : j.1 = m
      · simp [hjm, hm0]
      · have hpos : 0 < j.1 := by omega
        have hltm : j.1 < m := by have := j.isLt; omega
        simp [hj0, hjm, hpos, hltm]
        ring
  · simp only [hjl, ↓reduceIte, false_and, zero_add]
    by_cases h1 : j.1 + 1 = l.1
    · have h2 : ¬ (l.1 + 1 = j.1) := by omega
      simp [h1, h2]
    · by_cases h2 : l.1 + 1 = j.1
      · simp [h1, h2]
      · simp [h1, h2]

private lemma intervalIntegral_p1HatReal_mul_on_cell {ℓ : ℝ} (hℓ : 0 < ℓ) {m : ℕ} (hm : 0 < m)
    (k : Fin m) (j l : Fin (m + 1)) :
    ∫ x in (p1Node 0 ℓ hℓ m hm k.castSucc).1..(p1Node 0 ℓ hℓ m hm k.succ).1,
        p1HatReal 0 ℓ hℓ m hm j x * p1HatReal 0 ℓ hℓ m hm l x =
      cellPairSum (p1Step 0 ℓ m / 3) (p1Step 0 ℓ m / 6) k j l := by
  let x0 : ℝ := (p1Node 0 ℓ hℓ m hm k.castSucc).1
  let x1 : ℝ := (p1Node 0 ℓ hℓ m hm k.succ).1
  have hlt : x0 < x1 := strictMono_p1Node 0 ℓ hℓ m hm k.castSucc_lt_succ
  have hdiff : x1 - x0 = p1Step 0 ℓ m := coe_p1Node_succ_sub_castSucc 0 ℓ hℓ m hm k
  have h_ucc : uIcc x0 x1 = Icc x0 x1 := uIcc_of_le hlt.le
  have hcs_ne : k.castSucc ≠ k.succ := k.castSucc_lt_succ.ne
  have h00 : ∫ x in x0..x1, p1HatReal 0 ℓ hℓ m hm k.castSucc x *
      p1HatReal 0 ℓ hℓ m hm k.castSucc x = p1Step 0 ℓ m / 3 := by
    rw [intervalIntegral.integral_congr fun x hx ↦ by
      rw [p1HatReal_on_cell_left hℓ hm k (h_ucc ▸ hx), ← hdiff, ← sq],
      intervalIntegral_linear_sq_right hlt, hdiff]
  have h11 : ∫ x in x0..x1, p1HatReal 0 ℓ hℓ m hm k.succ x *
      p1HatReal 0 ℓ hℓ m hm k.succ x = p1Step 0 ℓ m / 3 := by
    rw [intervalIntegral.integral_congr fun x hx ↦ by
      rw [p1HatReal_on_cell_right hℓ hm k (h_ucc ▸ hx), ← hdiff, ← sq],
      intervalIntegral_linear_sq_left hlt, hdiff]
  have h01 : ∫ x in x0..x1, p1HatReal 0 ℓ hℓ m hm k.castSucc x *
      p1HatReal 0 ℓ hℓ m hm k.succ x = p1Step 0 ℓ m / 6 := by
    rw [intervalIntegral.integral_congr fun x hx ↦ by
      rw [p1HatReal_on_cell_left hℓ hm k (h_ucc ▸ hx),
        p1HatReal_on_cell_right hℓ hm k (h_ucc ▸ hx), ← hdiff],
      intervalIntegral_linear_cross hlt, hdiff]
  have h10 : ∫ x in x0..x1, p1HatReal 0 ℓ hℓ m hm k.succ x *
      p1HatReal 0 ℓ hℓ m hm k.castSucc x = p1Step 0 ℓ m / 6 := by
    rw [intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _, h01]
  change ∫ x in x0..x1, p1HatReal 0 ℓ hℓ m hm j x * p1HatReal 0 ℓ hℓ m hm l x = _
  dsimp only [cellPairSum]
  by_cases hjL : j = k.castSucc <;> by_cases hjR : j = k.succ <;>
    by_cases hlL : l = k.castSucc <;> by_cases hlR : l = k.succ
  · exact absurd (hjL.symm.trans hjR) hcs_ne
  · exact absurd (hjL.symm.trans hjR) hcs_ne
  · exact absurd (hjL.symm.trans hjR) hcs_ne
  · exact absurd (hjL.symm.trans hjR) hcs_ne
  · exact absurd (hlL.symm.trans hlR) hcs_ne
  · subst hjL hlL; rw [h00]; simp [hcs_ne]
  · subst hjL hlR; rw [h01]; simp [hcs_ne, hcs_ne.symm]
  · subst hjL
    rw [(intervalIntegral.integral_congr fun x hx ↦ by
      rw [p1HatReal_on_cell_other hℓ hm k hlL hlR (h_ucc ▸ hx), mul_zero]).trans
      intervalIntegral.integral_zero]
    simp [hlL, hlR]
  · exact absurd (hlL.symm.trans hlR) hcs_ne
  · subst hjR hlL; rw [h10]; simp [hcs_ne, hcs_ne.symm]
  · subst hjR hlR; rw [h11]; simp [hcs_ne.symm]
  · subst hjR
    rw [(intervalIntegral.integral_congr fun x hx ↦ by
      rw [p1HatReal_on_cell_other hℓ hm k hlL hlR (h_ucc ▸ hx), mul_zero]).trans
      intervalIntegral.integral_zero]
    simp [hlL, hlR]
  · exact absurd (hlL.symm.trans hlR) hcs_ne
  · rw [(intervalIntegral.integral_congr fun x hx ↦ by
      rw [p1HatReal_on_cell_other hℓ hm k hjL hjR (h_ucc ▸ hx), zero_mul]).trans
      intervalIntegral.integral_zero]
    simp [hjL, hjR]
  · rw [(intervalIntegral.integral_congr fun x hx ↦ by
      rw [p1HatReal_on_cell_other hℓ hm k hjL hjR (h_ucc ▸ hx), zero_mul]).trans
      intervalIntegral.integral_zero]
    simp [hjL, hjR]
  · rw [(intervalIntegral.integral_congr fun x hx ↦ by
      rw [p1HatReal_on_cell_other hℓ hm k hjL hjR (h_ucc ▸ hx), zero_mul]).trans
      intervalIntegral.integral_zero]
    simp [hjL, hjR]

private lemma intervalIntegral_p1HatSlope_mul_on_cell {ℓ : ℝ} (hℓ : 0 < ℓ) {m : ℕ} (hm : 0 < m)
    (k : Fin m) (j l : Fin (m + 1)) :
    ∫ x in (p1Node 0 ℓ hℓ m hm k.castSucc).1..(p1Node 0 ℓ hℓ m hm k.succ).1,
        p1HatSlope 0 ℓ hℓ m hm j x * p1HatSlope 0 ℓ hℓ m hm l x =
      cellPairSum (1 / p1Step 0 ℓ m) (-(1 / p1Step 0 ℓ m)) k j l := by
  let x0 : ℝ := (p1Node 0 ℓ hℓ m hm k.castSucc).1
  let x1 : ℝ := (p1Node 0 ℓ hℓ m hm k.succ).1
  have hlt : x0 < x1 := strictMono_p1Node 0 ℓ hℓ m hm k.castSucc_lt_succ
  have hdiff : x1 - x0 = p1Step 0 ℓ m := coe_p1Node_succ_sub_castSucc 0 ℓ hℓ m hm k
  have hh_ne : p1Step 0 ℓ m ≠ 0 := (p1Step_pos hℓ hm).ne'
  have hcs_ne : k.castSucc ≠ k.succ := k.castSucc_lt_succ.ne
  have hconst_int : ∀ c : ℝ,
      (∀ x ∈ Ioo x0 x1, p1HatSlope 0 ℓ hℓ m hm j x * p1HatSlope 0 ℓ hℓ m hm l x = c) →
      ∫ x in x0..x1, p1HatSlope 0 ℓ hℓ m hm j x * p1HatSlope 0 ℓ hℓ m hm l x =
        p1Step 0 ℓ m * c := fun c hc ↦ by
    rw [intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo hc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hlt.le), hdiff]
  have h00 : ∫ x in x0..x1, p1HatSlope 0 ℓ hℓ m hm k.castSucc x *
      p1HatSlope 0 ℓ hℓ m hm k.castSucc x = 1 / p1Step 0 ℓ m := by
    have hi : ∫ x in x0..x1, p1HatSlope 0 ℓ hℓ m hm k.castSucc x *
        p1HatSlope 0 ℓ hℓ m hm k.castSucc x =
        p1Step 0 ℓ m * (-(1 / p1Step 0 ℓ m) * -(1 / p1Step 0 ℓ m)) := by
      rw [intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo,
        setIntegral_congr_fun measurableSet_Ioo (fun x hx ↦ by
          rw [p1HatSlope_on_cell_left hℓ hm k hx]),
        setIntegral_const, smul_eq_mul, Real.volume_real_Ioo,
        max_eq_left (sub_nonneg.mpr hlt.le), hdiff]
    rw [hi]; field_simp [hh_ne]
  have h11 : ∫ x in x0..x1, p1HatSlope 0 ℓ hℓ m hm k.succ x *
      p1HatSlope 0 ℓ hℓ m hm k.succ x = 1 / p1Step 0 ℓ m := by
    have hi : ∫ x in x0..x1, p1HatSlope 0 ℓ hℓ m hm k.succ x *
        p1HatSlope 0 ℓ hℓ m hm k.succ x =
        p1Step 0 ℓ m * ((1 / p1Step 0 ℓ m) * (1 / p1Step 0 ℓ m)) := by
      rw [intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo,
        setIntegral_congr_fun measurableSet_Ioo (fun x hx ↦ by
          rw [p1HatSlope_on_cell_right hℓ hm k hx]),
        setIntegral_const, smul_eq_mul, Real.volume_real_Ioo,
        max_eq_left (sub_nonneg.mpr hlt.le), hdiff]
    rw [hi]; field_simp [hh_ne]
  have h01 : ∫ x in x0..x1, p1HatSlope 0 ℓ hℓ m hm k.castSucc x *
      p1HatSlope 0 ℓ hℓ m hm k.succ x = -(1 / p1Step 0 ℓ m) := by
    have hi : ∫ x in x0..x1, p1HatSlope 0 ℓ hℓ m hm k.castSucc x *
        p1HatSlope 0 ℓ hℓ m hm k.succ x =
        p1Step 0 ℓ m * (-(1 / p1Step 0 ℓ m) * (1 / p1Step 0 ℓ m)) := by
      rw [intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo,
        setIntegral_congr_fun measurableSet_Ioo (fun x hx ↦ by
          rw [p1HatSlope_on_cell_left hℓ hm k hx, p1HatSlope_on_cell_right hℓ hm k hx]),
        setIntegral_const, smul_eq_mul, Real.volume_real_Ioo,
        max_eq_left (sub_nonneg.mpr hlt.le), hdiff]
    rw [hi]; field_simp [hh_ne]
  have h10 : ∫ x in x0..x1, p1HatSlope 0 ℓ hℓ m hm k.succ x *
      p1HatSlope 0 ℓ hℓ m hm k.castSucc x = -(1 / p1Step 0 ℓ m) := by
    rw [intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _, h01]
  change ∫ x in x0..x1, p1HatSlope 0 ℓ hℓ m hm j x * p1HatSlope 0 ℓ hℓ m hm l x = _
  dsimp only [cellPairSum]
  by_cases hjL : j = k.castSucc <;> by_cases hjR : j = k.succ <;>
    by_cases hlL : l = k.castSucc <;> by_cases hlR : l = k.succ
  · exact absurd (hjL.symm.trans hjR) hcs_ne
  · exact absurd (hjL.symm.trans hjR) hcs_ne
  · exact absurd (hjL.symm.trans hjR) hcs_ne
  · exact absurd (hjL.symm.trans hjR) hcs_ne
  · exact absurd (hlL.symm.trans hlR) hcs_ne
  · subst hjL hlL; rw [h00]; simp [hcs_ne]
  · subst hjL hlR; rw [h01]; simp [hcs_ne, hcs_ne.symm]
  · subst hjL
    rw [(hconst_int 0 fun x hx ↦ by
      rw [p1HatSlope_on_cell_other hℓ hm k hlL hlR hx, mul_zero]).trans (mul_zero _)]
    simp [hlL, hlR]
  · exact absurd (hlL.symm.trans hlR) hcs_ne
  · subst hjR hlL; rw [h10]; simp [hcs_ne, hcs_ne.symm]
  · subst hjR hlR; rw [h11]; simp [hcs_ne.symm]
  · subst hjR
    rw [(hconst_int 0 fun x hx ↦ by
      rw [p1HatSlope_on_cell_other hℓ hm k hlL hlR hx, mul_zero]).trans (mul_zero _)]
    simp [hlL, hlR]
  · exact absurd (hlL.symm.trans hlR) hcs_ne
  · rw [(hconst_int 0 fun x hx ↦ by
      rw [p1HatSlope_on_cell_other hℓ hm k hjL hjR hx, zero_mul]).trans (mul_zero _)]
    simp [hjL, hjR]
  · rw [(hconst_int 0 fun x hx ↦ by
      rw [p1HatSlope_on_cell_other hℓ hm k hjL hjR hx, zero_mul]).trans (mul_zero _)]
    simp [hjL, hjR]
  · rw [(hconst_int 0 fun x hx ↦ by
      rw [p1HatSlope_on_cell_other hℓ hm k hjL hjR hx, zero_mul]).trans (mul_zero _)]
    simp [hjL, hjR]

private lemma inner_p1HatEdgeH1_value {V BEdge : Type*} (G : MetricGraph V BEdge Empty)
    {n : BEdge → ℕ} (hn : ∀ e, 1 ≤ n e) (e : BEdge) (j l : Fin (n e + 1)) :
    ⟪TauCeti.W1p.value (p1HatEdgeH1 G n hn e l),
      TauCeti.W1p.value (p1HatEdgeH1 G n hn e j)⟫_ℝ =
      edgeMassEntry (localMeshStep G n e) (n e) j l := by
  have hlen := G.edgeLen_pos e
  have hne := hn e
  have hval_j := value_p1HatEdgeH1 G n hn e j
  have hval_l := value_p1HatEdgeH1 G n hn e l
  rw [L2.inner_def]
  have hint' : (∫ x in (⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ),
      ⟪(TauCeti.W1p.value (p1HatEdgeH1 G n hn e l) : ℝ → ℝ) x,
        (TauCeti.W1p.value (p1HatEdgeH1 G n hn e j) : ℝ → ℝ) x⟫_ℝ) =
      ∫ x in (0 : ℝ)..G.edgeLen e,
        p1HatReal 0 (G.edgeLen e) hlen (n e) hne j x *
          p1HatReal 0 (G.edgeLen e) hlen (n e) hne l x := by
    rw [intervalIntegral.integral_of_le hlen.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hval_j, hval_l] with x hxj hxl
    rw [hxj, hxl, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hint']
  have hcont : IntervalIntegrable
      (fun x ↦ p1HatReal 0 (G.edgeLen e) hlen (n e) hne j x *
        p1HatReal 0 (G.edgeLen e) hlen (n e) hne l x) volume 0 (G.edgeLen e) :=
    ((lipschitzWith_p1HatReal hlen hne j).continuous.mul
      (lipschitzWith_p1HatReal hlen hne l).continuous).intervalIntegrable 0 (G.edgeLen e)
  rw [← sum_intervalIntegral_p1Mesh hlen hne hcont]
  simp_rw [intervalIntegral_p1HatReal_mul_on_cell hlen hne _ j l,
    ← localMeshStep_eq_p1Step G n e]
  exact sum_cellPairSum_mass (localMeshStep G n e) hne j l

private lemma inner_p1HatEdgeH1_gradient {V BEdge : Type*} (G : MetricGraph V BEdge Empty)
    {n : BEdge → ℕ} (hn : ∀ e, 1 ≤ n e) (e : BEdge) (j l : Fin (n e + 1)) :
    ⟪TauCeti.W1p.gradient (p1HatEdgeH1 G n hn e l),
      TauCeti.W1p.gradient (p1HatEdgeH1 G n hn e j)⟫_ℝ =
      edgeStiffnessEntry (localMeshStep G n e) (n e) j l := by
  have hlen := G.edgeLen_pos e
  have hne := hn e
  have hg_j := gradient_p1HatEdgeH1 G n hn e j
  have hg_l := gradient_p1HatEdgeH1 G n hn e l
  rw [L2.inner_def]
  have hint : (∫ x in (⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ),
      ⟪(TauCeti.W1p.gradient (p1HatEdgeH1 G n hn e l) : ℝ → ℝ) x,
        (TauCeti.W1p.gradient (p1HatEdgeH1 G n hn e j) : ℝ → ℝ) x⟫_ℝ) =
      ∫ x in (0 : ℝ)..G.edgeLen e,
        p1HatSlope 0 (G.edgeLen e) hlen (n e) hne j x *
          p1HatSlope 0 (G.edgeLen e) hlen (n e) hne l x := by
    rw [intervalIntegral.integral_of_le hlen.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hg_j, hg_l] with x hxj hxl
    rw [hxj, hxl, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hint]
  have hprod : IntervalIntegrable
      (fun x ↦ p1HatSlope 0 (G.edgeLen e) hlen (n e) hne j x *
        p1HatSlope 0 (G.edgeLen e) hlen (n e) hne l x) volume 0 (G.edgeLen e) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hlen.le]
    exact (memLp_p1HatSlope hlen hne j).integrable_mul (memLp_p1HatSlope hlen hne l)
  rw [← sum_intervalIntegral_p1Mesh hlen hne hprod]
  simp_rw [intervalIntegral_p1HatSlope_mul_on_cell hlen hne _ j l,
    ← localMeshStep_eq_p1Step G n e]
  exact sum_cellPairSum_stiffness (localMeshStep G n e) hne j l

/-- Edge-by-edge nodal sum kernel `∑ e, ∑ j, ∑ l, 1_{ι(e,j)=a} * 1_{ι(e,l)=b} * F e j l`. -/
private def nodeEdgeSum {V BEdge : Type*} [Fintype BEdge] [DecidableEq V] [DecidableEq BEdge]
    (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e)
    (F : ∀ e : BEdge, Fin (n e + 1) → Fin (n e + 1) → ℝ)
    (a b : GraphMeshNode V BEdge n) : ℝ :=
  ∑ e : BEdge, ∑ j : Fin (n e + 1), ∑ l : Fin (n e + 1),
    (if edgeLocalToGlobal G n hn e j = a then (1 : ℝ) else 0) *
      (if edgeLocalToGlobal G n hn e l = b then 1 else 0) * F e j l

/-- General edge-sum assembly formula for `consistentMassMatrix` valid for all multigraphs and
all `1 ≤ n e`. -/
theorem consistentMassMatrix_eq_sum {V BEdge : Type*} [Fintype BEdge] [DecidableEq V]
    [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e)
    (a b : GraphMeshNode V BEdge n) :
    consistentMassMatrix G n hn a b =
      ∑ e : BEdge, ∑ j : Fin (n e + 1), ∑ l : Fin (n e + 1),
        (if edgeLocalToGlobal G n hn e j = a then (1 : ℝ) else 0) *
          (if edgeLocalToGlobal G n hn e l = b then 1 else 0) *
          edgeMassEntry (localMeshStep G n e) (n e) j l := by
  rw [consistentMassMatrix_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hL : ∀ c : GraphMeshNode V BEdge n,
      FormDomain.toL2 (globalHatForm G n hn c) e =
        ∑ j : Fin (n e + 1),
          (if edgeLocalToGlobal G n hn e j = c then (1 : ℝ) else 0) •
            TauCeti.W1p.value (p1HatEdgeH1 G n hn e j) := fun c ↦ by
    rw [FormDomain.toL2_apply, globalHatForm_coe_apply, ← TauCeti.W1p.valueL_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, TauCeti.W1p.valueL_apply]
  rw [hL b, hL a, sum_inner]
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [inner_p1HatEdgeH1_value]
  ring

/-- General edge-sum assembly formula for `graphStiffnessMatrix` valid for all multigraphs and
all `1 ≤ n e`. -/
theorem graphStiffnessMatrix_eq_sum {V BEdge : Type*} [Fintype BEdge] [DecidableEq V]
    [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e)
    (a b : GraphMeshNode V BEdge n) :
    graphStiffnessMatrix G n hn a b =
      ∑ e : BEdge, ∑ j : Fin (n e + 1), ∑ l : Fin (n e + 1),
        (if edgeLocalToGlobal G n hn e j = a then (1 : ℝ) else 0) *
          (if edgeLocalToGlobal G n hn e l = b then 1 else 0) *
          edgeStiffnessEntry (localMeshStep G n e) (n e) j l := by
  rw [graphStiffnessMatrix_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hL : ∀ c : GraphMeshNode V BEdge n,
      FormDomain.toDerivL2 (globalHatForm G n hn c) e =
        ∑ j : Fin (n e + 1),
          (if edgeLocalToGlobal G n hn e j = c then (1 : ℝ) else 0) •
            TauCeti.W1p.gradient (p1HatEdgeH1 G n hn e j) := fun c ↦ by
    rw [FormDomain.toDerivL2_apply, globalHatForm_coe_apply, ← TauCeti.W1p.gradientL_apply,
      map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, TauCeti.W1p.gradientL_apply]
  rw [hL b, hL a, sum_inner]
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [inner_p1HatEdgeH1_gradient]
  ring

end EdgeAssembly

section StencilFormulas

/-- Underlying bounded edge of an incident half-edge at a vertex on a rayless metric graph. -/
@[expose, nolint defsWithUnderscore]
def halfEdgeBEdge {V BEdge : Type*} {G : MetricGraph V BEdge Empty} {v : V} :
    G.IncidHalfEdge v → BEdge
  | .outEdge e _ => e
  | .inEdge e _ => e
  | .ray r _ => r.elim

/-- Fintype instance on `G.IncidHalfEdge v` for rayless graphs with finitely many edges and
decidable vertex equality. -/
@[nolint defsWithUnderscore] noncomputable scoped instance instFintypeIncidHalfEdge
    {V BEdge : Type*} [Fintype BEdge] [DecidableEq V]
    {G : MetricGraph V BEdge Empty} {v : V} : Fintype (G.IncidHalfEdge v) :=
  Fintype.ofEquiv _ (G.incidHalfEdgeEquivSum v).symm

/-- Rewriting a sum over incident half-edges `G.IncidHalfEdge v` into a sum over bounded edges. -/
theorem sum_incidHalfEdge_halfEdgeBEdge {V BEdge : Type*} [Fintype BEdge] [DecidableEq V]
    (G : MetricGraph V BEdge Empty) (v : V) (f : BEdge → ℝ) :
    (∑ h : G.IncidHalfEdge v, f (halfEdgeBEdge h)) =
      ∑ e : BEdge, ((if G.src e = v then f e else 0) + (if G.tgt e = v then f e else 0)) := by
  have heq : (∑ h : G.IncidHalfEdge v, f (halfEdgeBEdge h)) =
      ∑ x : {e : BEdge // G.src e = v} ⊕ {e : BEdge // G.tgt e = v} ⊕
          {r : Empty // G.rayOrigin r = v},
        f (halfEdgeBEdge ((G.incidHalfEdgeEquivSum v).symm x)) :=
    Fintype.sum_equiv (G.incidHalfEdgeEquivSum v) _ _ fun h ↦ by
      simp only [Equiv.symm_apply_apply]
  rw [heq, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h3 : (∑ x : {r : Empty // G.rayOrigin r = v},
      f (halfEdgeBEdge ((G.incidHalfEdgeEquivSum v).symm (Sum.inr (Sum.inr x))))) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ x.1.elim
  rw [h3, add_zero]
  have h1 : (∑ x : {e : BEdge // G.src e = v},
      f (halfEdgeBEdge ((G.incidHalfEdgeEquivSum v).symm (Sum.inl x)))) =
      ∑ e : BEdge, if G.src e = v then f e else 0 := by
    have hpt : ∀ x : {e : BEdge // G.src e = v},
        f (halfEdgeBEdge ((G.incidHalfEdgeEquivSum v).symm (Sum.inl x))) = f x.1 := fun x ↦ rfl
    simp_rw [hpt, ← Finset.sum_filter]
    rw [Finset.sum_subtype (Finset.univ.filter fun e ↦ G.src e = v)
      (fun e ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ e)))]
  have h2 : (∑ x : {e : BEdge // G.tgt e = v},
      f (halfEdgeBEdge ((G.incidHalfEdgeEquivSum v).symm (Sum.inr (Sum.inl x))))) =
      ∑ e : BEdge, if G.tgt e = v then f e else 0 := by
    have hpt : ∀ x : {e : BEdge // G.tgt e = v},
        f (halfEdgeBEdge ((G.incidHalfEdgeEquivSum v).symm (Sum.inr (Sum.inl x)))) = f x.1 :=
      fun x ↦ rfl
    simp_rw [hpt, ← Finset.sum_filter]
    rw [Finset.sum_subtype (Finset.univ.filter fun e ↦ G.tgt e = v)
      (fun e ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ e)))]
  rw [h1, h2, Finset.sum_add_distrib]

/-- When `∀ e, G.src e ≠ G.tgt e`, summing over `G.IncidHalfEdge v` equals summing over the
filtered incident bounded edges `G.src e = v ∨ G.tgt e = v`. -/
theorem sum_incidHalfEdge_halfEdgeBEdge_eq_filter {V BEdge : Type*} [Fintype BEdge]
    [DecidableEq V] (G : MetricGraph V BEdge Empty) (hnoloop : ∀ e : BEdge, G.src e ≠ G.tgt e)
    (v : V) (f : BEdge → ℝ) :
    (∑ h : G.IncidHalfEdge v, f (halfEdgeBEdge h)) =
      ∑ e ∈ Finset.univ.filter (fun e ↦ G.src e = v ∨ G.tgt e = v), f e := by
  rw [sum_incidHalfEdge_halfEdgeBEdge, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hs : G.src e = v <;> by_cases ht : G.tgt e = v
  · exact absurd (hs.trans ht.symm) (hnoloop e)
  · simp [hs, ht]
  · simp [hs, ht]
  · simp [hs, ht]

/-- Adjacency predicate on `GraphMeshNode V BEdge n` capturing whether two distinct nodes share a
mesh cell when `∀ e, 2 ≤ n e`. -/
@[expose, nolint defsWithUnderscore]
def MeshAdjacent {V BEdge : Type*} (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ)
    (a b : GraphMeshNode V BEdge n) : Prop :=
  match a, b with
  | Sum.inl v, Sum.inr ⟨e, i⟩ =>
      (G.src e = v ∧ i.1 = 0) ∨ (G.tgt e = v ∧ i.1 + 2 = n e)
  | Sum.inr ⟨e, i⟩, Sum.inl v =>
      (G.src e = v ∧ i.1 = 0) ∨ (G.tgt e = v ∧ i.1 + 2 = n e)
  | Sum.inr ⟨e₁, i₁⟩, Sum.inr ⟨e₂, i₂⟩ =>
      ∃ h : e₁ = e₂,
        i₁.1 + 1 = (h ▸ i₂ : Fin (n e₁ - 1)).1 ∨ (h ▸ i₂ : Fin (n e₁ - 1)).1 + 1 = i₁.1
  | Sum.inl _, Sum.inl _ => False

private lemma not_meshAdjacent_of_edgeMassEntry_ne_zero {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e) (hn2 : ∀ e, 2 ≤ n e)
    {a b : GraphMeshNode V BEdge n} (hne : a ≠ b) (hnot : ¬ MeshAdjacent G n a b)
    (e : BEdge) (j l : Fin (n e + 1))
    (hja : edgeLocalToGlobal G n hn e j = a) (hlb : edgeLocalToGlobal G n hn e l = b) :
    edgeMassEntry (localMeshStep G n e) (n e) j l = 0 ∧
      edgeStiffnessEntry (localMeshStep G n e) (n e) j l = 0 := by
  have hjl : j ≠ l := fun heq ↦ hne (hja.symm.trans (heq ▸ hlb))
  have hnadj : ¬ (j.1 + 1 = l.1 ∨ l.1 + 1 = j.1) := by
    intro hadj
    rcases a with v₁ | ⟨e₁, i₁⟩ <;> rcases b with v₂ | ⟨e₂, i₂⟩
    · rw [edgeLocalToGlobal_eq_inl_iff] at hja hlb
      have h0n : ¬ ((0 : ℕ) + 1 = n e ∨ n e + 1 = 0) := by have := hn2 e; omega
      rcases hja with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hlb with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hjl rfl
      · exact h0n (by simpa using hadj)
      · exact h0n (by simpa using hadj)
      · exact hjl rfl
    · obtain ⟨rfl, rfl⟩ := (edgeLocalToGlobal_eq_inr_iff G).mp hlb
      rw [edgeLocalToGlobal_eq_inl_iff] at hja
      apply hnot
      rcases hja with ⟨rfl, hsrc⟩ | ⟨rfl, htgt⟩
      · left; exact ⟨hsrc, by simp at hadj; omega⟩
      · right; exact ⟨htgt, by simp at hadj; have := i₂.isLt; omega⟩
    · obtain ⟨rfl, rfl⟩ := (edgeLocalToGlobal_eq_inr_iff G).mp hja
      rw [edgeLocalToGlobal_eq_inl_iff] at hlb
      apply hnot
      rcases hlb with ⟨rfl, hsrc⟩ | ⟨rfl, htgt⟩
      · left; exact ⟨hsrc, by simp at hadj; omega⟩
      · right; exact ⟨htgt, by simp at hadj; have := i₁.isLt; omega⟩
    · obtain ⟨rfl, rfl⟩ := (edgeLocalToGlobal_eq_inr_iff G).mp hja
      obtain ⟨rfl, rfl⟩ := (edgeLocalToGlobal_eq_inr_iff G).mp hlb
      apply hnot
      refine ⟨rfl, ?_⟩
      change (i₁.1 + 1) + 1 = i₂.1 + 1 ∨ (i₂.1 + 1) + 1 = i₁.1 + 1 at hadj
      change i₁.1 + 1 = i₂.1 ∨ i₂.1 + 1 = i₁.1
      omega
  simp [edgeMassEntry, edgeStiffnessEntry, hjl, hnadj]

private lemma nodeEdgeSum_interior_self {V BEdge : Type*} [Fintype BEdge] [DecidableEq V]
    [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e)
    (F : ∀ e : BEdge, Fin (n e + 1) → Fin (n e + 1) → ℝ) (e : BEdge) (i : Fin (n e - 1)) :
    nodeEdgeSum G n hn F (Sum.inr ⟨e, i⟩) (Sum.inr ⟨e, i⟩) =
      F e ⟨i.1 + 1, by have := i.isLt; omega⟩ ⟨i.1 + 1, by have := i.isLt; omega⟩ := by
  dsimp only [nodeEdgeSum]
  let k : Fin (n e + 1) := ⟨i.1 + 1, by have := i.isLt; omega⟩
  rw [Finset.sum_eq_single e]
  · rw [Finset.sum_eq_single k, Finset.sum_eq_single k]
    · simp [k, edgeLocalToGlobal_interior]
    · intro l _ hlk
      have hne : edgeLocalToGlobal G n hn e l ≠ Sum.inr ⟨e, i⟩ := fun h ↦ by
        obtain ⟨_, rfl⟩ := (edgeLocalToGlobal_eq_inr_iff G).mp h
        exact hlk rfl
      simp [hne]
    · intro hk; exact absurd (Finset.mem_univ k) hk
    · intro j _ hjk
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hne : edgeLocalToGlobal G n hn e j ≠ Sum.inr ⟨e, i⟩ := fun h ↦ by
        obtain ⟨_, rfl⟩ := (edgeLocalToGlobal_eq_inr_iff G).mp h
        exact hjk rfl
      simp [hne]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · intro e' _ he'
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    have hne : edgeLocalToGlobal G n hn e' j ≠ Sum.inr ⟨e, i⟩ := fun h ↦ by
      obtain ⟨rfl, _⟩ := (edgeLocalToGlobal_eq_inr_iff G).mp h
      exact he' rfl
    simp [hne]
  · intro he; exact absurd (Finset.mem_univ e) he

private lemma nodeEdgeSum_interior_adj {V BEdge : Type*} [Fintype BEdge] [DecidableEq V]
    [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e)
    (F : ∀ e : BEdge, Fin (n e + 1) → Fin (n e + 1) → ℝ) (e : BEdge) (i₁ i₂ : Fin (n e - 1)) :
    nodeEdgeSum G n hn F (Sum.inr ⟨e, i₁⟩) (Sum.inr ⟨e, i₂⟩) =
      F e ⟨i₁.1 + 1, by have := i₁.isLt; omega⟩ ⟨i₂.1 + 1, by have := i₂.isLt; omega⟩ := by
  dsimp only [nodeEdgeSum]
  let k₁ : Fin (n e + 1) := ⟨i₁.1 + 1, by have := i₁.isLt; omega⟩
  let k₂ : Fin (n e + 1) := ⟨i₂.1 + 1, by have := i₂.isLt; omega⟩
  rw [Finset.sum_eq_single e]
  · rw [Finset.sum_eq_single k₁, Finset.sum_eq_single k₂]
    · simp [k₁, k₂, edgeLocalToGlobal_interior]
    · intro l _ hlk
      have hne : edgeLocalToGlobal G n hn e l ≠ Sum.inr ⟨e, i₂⟩ := fun h ↦ by
        obtain ⟨_, rfl⟩ := (edgeLocalToGlobal_eq_inr_iff G).mp h
        exact hlk rfl
      simp [hne]
    · intro hk; exact absurd (Finset.mem_univ k₂) hk
    · intro j _ hjk
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hne : edgeLocalToGlobal G n hn e j ≠ Sum.inr ⟨e, i₁⟩ := fun h ↦ by
        obtain ⟨_, rfl⟩ := (edgeLocalToGlobal_eq_inr_iff G).mp h
        exact hjk rfl
      simp [hne]
    · intro hk; exact absurd (Finset.mem_univ k₁) hk
  · intro e' _ he'
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    have hne : edgeLocalToGlobal G n hn e' j ≠ Sum.inr ⟨e, i₁⟩ := fun h ↦ by
      obtain ⟨rfl, _⟩ := (edgeLocalToGlobal_eq_inr_iff G).mp h
      exact he' rfl
    simp [hne]
  · intro he; exact absurd (Finset.mem_univ e) he

private lemma nodeEdgeSum_vertex_self {V BEdge : Type*} [Fintype BEdge] [DecidableEq V]
    [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e)
    (F : ∀ e : BEdge, Fin (n e + 1) → Fin (n e + 1) → ℝ)
    (h0L : ∀ e, F e 0 (Fin.last (n e)) = 0 ∧ F e (Fin.last (n e)) 0 = 0) (v : V) :
    nodeEdgeSum G n hn F (Sum.inl v) (Sum.inl v) =
      ∑ e : BEdge, ((if G.src e = v then F e 0 0 else 0) +
        (if G.tgt e = v then F e (Fin.last (n e)) (Fin.last (n e)) else 0)) := by
  dsimp only [nodeEdgeSum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have h0neL : (0 : Fin (n e + 1)) ≠ Fin.last (n e) := fun h ↦ by
    have hval := congrArg Fin.val h; have := hn e; simp at hval; omega
  have he_edge : ∀ j l : Fin (n e + 1),
      ((if edgeLocalToGlobal G n hn e j = Sum.inl v then (1 : ℝ) else 0) *
        (if edgeLocalToGlobal G n hn e l = Sum.inl v then 1 else 0) * F e j l) =
      (if j = 0 ∧ l = 0 ∧ G.src e = v then F e 0 0 else 0) +
      (if j = Fin.last (n e) ∧ l = Fin.last (n e) ∧ G.tgt e = v then
        F e (Fin.last (n e)) (Fin.last (n e)) else 0) := fun j l ↦ by
    by_cases hjl : j = l
    · subst hjl
      by_cases hj0 : j = 0
      · subst hj0
        by_cases hsrc : G.src e = v <;> simp [edgeLocalToGlobal_zero, h0neL, hsrc]
      · by_cases hjL : j = Fin.last (n e)
        · subst hjL
          by_cases htgt : G.tgt e = v <;> simp [edgeLocalToGlobal_last, h0neL.symm, htgt]
        · have hne : edgeLocalToGlobal G n hn e j ≠ Sum.inl v := by
            rw [ne_eq, edgeLocalToGlobal_eq_inl_iff]; simp [hj0, hjL]
          simp [hne, hj0, hjL]
    · have h1 : ¬ (j = 0 ∧ l = 0 ∧ G.src e = v) := fun h ↦ hjl (h.1.trans h.2.1.symm)
      have h2 : ¬ (j = Fin.last (n e) ∧ l = Fin.last (n e) ∧ G.tgt e = v) :=
        fun h ↦ hjl (h.1.trans h.2.1.symm)
      rw [ite_eq_right h1, ite_eq_right h2, add_zero]
      by_cases hjv : edgeLocalToGlobal G n hn e j = Sum.inl v
      · by_cases hlv : edgeLocalToGlobal G n hn e l = Sum.inl v
        · rw [edgeLocalToGlobal_eq_inl_iff] at hjv hlv
          rcases hjv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hlv with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact absurd rfl hjl
          · simp [(h0L e).1]
          · simp [(h0L e).2]
          · exact absurd rfl hjl
        · simp [hlv]
      · simp [hjv]
  simp_rw [he_edge, Finset.sum_add_distrib]
  have hsum0 : (∑ j : Fin (n e + 1), ∑ l : Fin (n e + 1),
      if j = 0 ∧ l = 0 ∧ G.src e = v then F e 0 0 else 0) =
      if G.src e = v then F e 0 0 else 0 := by
    rw [Finset.sum_eq_single (0 : Fin (n e + 1))]
    · rw [Finset.sum_eq_single (0 : Fin (n e + 1))]
      · simp
      · intro l _ hl; simp [hl]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · intro j _ hj; exact Finset.sum_eq_zero fun l _ ↦ by simp [hj]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hsumL : (∑ j : Fin (n e + 1), ∑ l : Fin (n e + 1),
      if j = Fin.last (n e) ∧ l = Fin.last (n e) ∧ G.tgt e = v then
        F e (Fin.last (n e)) (Fin.last (n e)) else 0) =
      if G.tgt e = v then F e (Fin.last (n e)) (Fin.last (n e)) else 0 := by
    rw [Finset.sum_eq_single (Fin.last (n e))]
    · rw [Finset.sum_eq_single (Fin.last (n e))]
      · simp
      · intro l _ hl; simp [hl]
      · intro hL; exact absurd (Finset.mem_univ _) hL
    · intro j _ hj; exact Finset.sum_eq_zero fun l _ ↦ by simp [hj]
    · intro hL; exact absurd (Finset.mem_univ _) hL
  rw [hsum0, hsumL]

private lemma nodeEdgeSum_vertex_interior_adj {V BEdge : Type*} [Fintype BEdge] [DecidableEq V]
    [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e)
    (hnoloop : ∀ e, G.src e ≠ G.tgt e)
    (F : ∀ e : BEdge, Fin (n e + 1) → Fin (n e + 1) → ℝ)
    (v : V) (e : BEdge) (i : Fin (n e - 1))
    (hadj : (G.src e = v ∧ i.1 = 0) ∨ (G.tgt e = v ∧ i.1 + 2 = n e)) :
    nodeEdgeSum G n hn F (Sum.inl v) (Sum.inr ⟨e, i⟩) =
      if G.src e = v then F e 0 ⟨i.1 + 1, by have := i.isLt; omega⟩
      else F e (Fin.last (n e)) ⟨i.1 + 1, by have := i.isLt; omega⟩ := by
  dsimp only [nodeEdgeSum]
  let k : Fin (n e + 1) := ⟨i.1 + 1, by have := i.isLt; omega⟩
  rw [Finset.sum_eq_single e]
  · rw [Finset.sum_comm, Finset.sum_eq_single k]
    · rcases hadj with ⟨hsrc, _⟩ | ⟨htgt, _⟩
      · have hne_tgt : G.tgt e ≠ v := fun ht ↦ hnoloop e (hsrc.trans ht.symm)
        rw [ite_eq_left hsrc, Finset.sum_eq_single (0 : Fin (n e + 1))]
        · simp [k, edgeLocalToGlobal_zero, edgeLocalToGlobal_interior, hsrc]
        · intro j _ hj0
          by_cases hjL : j = Fin.last (n e)
          · subst hjL
            have hneL : edgeLocalToGlobal G n hn e (Fin.last (n e)) ≠ Sum.inl v := by
              rw [edgeLocalToGlobal_last]; exact fun h ↦ hne_tgt (Sum.inl.inj h)
            rw [ite_eq_right hneL, zero_mul, zero_mul]
          · have hne : edgeLocalToGlobal G n hn e j ≠ Sum.inl v := by
              rw [ne_eq, edgeLocalToGlobal_eq_inl_iff]; simp [hj0, hjL]
            rw [ite_eq_right hne, zero_mul, zero_mul]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · have hne_src : G.src e ≠ v := fun hs ↦ hnoloop e (hs.trans htgt.symm)
        rw [ite_eq_right hne_src, Finset.sum_eq_single (Fin.last (n e))]
        · simp [k, edgeLocalToGlobal_last, edgeLocalToGlobal_interior, htgt]
        · intro j _ hjL
          by_cases hj0 : j = 0
          · subst hj0
            have hne0 : edgeLocalToGlobal G n hn e 0 ≠ Sum.inl v := by
              rw [edgeLocalToGlobal_zero]; exact fun h ↦ hne_src (Sum.inl.inj h)
            rw [ite_eq_right hne0, zero_mul, zero_mul]
          · have hne : edgeLocalToGlobal G n hn e j ≠ Sum.inl v := by
              rw [ne_eq, edgeLocalToGlobal_eq_inl_iff]; simp [hj0, hjL]
            rw [ite_eq_right hne, zero_mul, zero_mul]
        · intro hL; exact absurd (Finset.mem_univ _) hL
    · intro l _ hlk
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : edgeLocalToGlobal G n hn e l ≠ Sum.inr ⟨e, i⟩ := fun h ↦ by
        obtain ⟨_, rfl⟩ := (edgeLocalToGlobal_eq_inr_iff G).mp h
        exact hlk rfl
      rw [ite_eq_right hne, mul_zero, zero_mul]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · intro e' _ he'
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    have hne : edgeLocalToGlobal G n hn e' l ≠ Sum.inr ⟨e, i⟩ := fun h ↦ by
      obtain ⟨rfl, _⟩ := (edgeLocalToGlobal_eq_inr_iff G).mp h
      exact he' rfl
    rw [ite_eq_right hne, mul_zero, zero_mul]
  · intro he; exact absurd (Finset.mem_univ e) he

variable {V BEdge : Type*} [Fintype BEdge] [DecidableEq V] [DecidableEq BEdge]
  (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e)

/-- Formula (9) of §3.2 (`main.tex:229`): diagonal entry of `consistentMassMatrix` at an
interior node. -/
theorem consistentMassMatrix_interior_self (e : BEdge) (i : Fin (n e - 1)) :
    consistentMassMatrix G n hn (Sum.inr ⟨e, i⟩) (Sum.inr ⟨e, i⟩) =
      2 * localMeshStep G n e / 3 := by
  rw [consistentMassMatrix_eq_sum]
  change nodeEdgeSum G n hn (fun e' ↦ edgeMassEntry (localMeshStep G n e') (n e'))
    (Sum.inr ⟨e, i⟩) (Sum.inr ⟨e, i⟩) = _
  rw [nodeEdgeSum_interior_self]
  have h1 : (⟨i.1 + 1, by have := i.isLt; omega⟩ : Fin (n e + 1)).1 ≠ 0 := Nat.succ_ne_zero _
  have h2 : (⟨i.1 + 1, by have := i.isLt; omega⟩ : Fin (n e + 1)).1 ≠ n e := by
    have := i.isLt; exact by dsimp; omega
  rw [edgeMassEntry, ite_eq_left rfl, ite_eq_right (not_or.mpr ⟨h1, h2⟩)]

/-- Formula (10) of §3.2 (`main.tex:230`): off-diagonal entry of `consistentMassMatrix` between
adjacent interior nodes on the same edge. -/
theorem consistentMassMatrix_interior_adj (e : BEdge) {i₁ i₂ : Fin (n e - 1)}
    (hadj : i₁.1 + 1 = i₂.1 ∨ i₂.1 + 1 = i₁.1) :
    consistentMassMatrix G n hn (Sum.inr ⟨e, i₁⟩) (Sum.inr ⟨e, i₂⟩) =
      localMeshStep G n e / 6 := by
  rw [consistentMassMatrix_eq_sum]
  change nodeEdgeSum G n hn (fun e' ↦ edgeMassEntry (localMeshStep G n e') (n e'))
    (Sum.inr ⟨e, i₁⟩) (Sum.inr ⟨e, i₂⟩) = _
  rw [nodeEdgeSum_interior_adj]
  have hne : (⟨i₁.1 + 1, by have := i₁.isLt; omega⟩ : Fin (n e + 1)) ≠
      ⟨i₂.1 + 1, by have := i₂.isLt; omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have hk_adj : (⟨i₁.1 + 1, by have := i₁.isLt; omega⟩ : Fin (n e + 1)).1 + 1 =
      (⟨i₂.1 + 1, by have := i₂.isLt; omega⟩ : Fin (n e + 1)).1 ∨
      (⟨i₂.1 + 1, by have := i₂.isLt; omega⟩ : Fin (n e + 1)).1 + 1 =
      (⟨i₁.1 + 1, by have := i₁.isLt; omega⟩ : Fin (n e + 1)).1 := by
    dsimp; omega
  rw [edgeMassEntry, ite_eq_right hne, ite_eq_left hk_adj]

/-- Formula (11) of §3.2 (`main.tex:231`): diagonal entry of `consistentMassMatrix` at a vertex
`v` when `∀ e, 2 ≤ n e` (valid for any multigraph, including self-loops via `G.IncidHalfEdge v`). -/
theorem consistentMassMatrix_vertex_self (hn2 : ∀ e, 2 ≤ n e) (v : V) :
    consistentMassMatrix G n hn (Sum.inl v) (Sum.inl v) =
      ∑ h : G.IncidHalfEdge v, localMeshStep G n (halfEdgeBEdge h) / 3 := by
  rw [consistentMassMatrix_eq_sum]
  change nodeEdgeSum G n hn (fun e' ↦ edgeMassEntry (localMeshStep G n e') (n e'))
    (Sum.inl v) (Sum.inl v) = _
  rw [sum_incidHalfEdge_halfEdgeBEdge G v (fun e ↦ localMeshStep G n e / 3),
    nodeEdgeSum_vertex_self]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    have h0 : edgeMassEntry (localMeshStep G n e) (n e) 0 0 = localMeshStep G n e / 3 := by
      simp [edgeMassEntry]
    have hL : edgeMassEntry (localMeshStep G n e) (n e) (Fin.last (n e)) (Fin.last (n e)) =
        localMeshStep G n e / 3 := by
      simp [edgeMassEntry]
    rw [h0, hL]
  · intro e
    have h0neL : (0 : Fin (n e + 1)) ≠ Fin.last (n e) := fun h ↦ by
      have hval := congrArg Fin.val h; have := hn2 e; simp at hval; omega
    have h1n : (1 : ℕ) ≠ n e := by have := hn2 e; omega
    have hn0 : n e ≠ 0 := by have := hn2 e; omega
    exact ⟨by simp [edgeMassEntry, h0neL, h1n, hn0],
      by simp [edgeMassEntry, h0neL.symm, h1n, hn0]⟩

/-- Formula (11) of §3.2 (`main.tex:231`) in filtered-edge form when `∀ e, G.src e ≠ G.tgt e`
and `∀ e, 2 ≤ n e`. -/
theorem consistentMassMatrix_vertex_self_filter (hnoloop : ∀ e, G.src e ≠ G.tgt e)
    (hn2 : ∀ e, 2 ≤ n e) (v : V) :
    consistentMassMatrix G n hn (Sum.inl v) (Sum.inl v) =
      ∑ e ∈ Finset.univ.filter (fun e ↦ G.src e = v ∨ G.tgt e = v),
        localMeshStep G n e / 3 := by
  rw [consistentMassMatrix_vertex_self G n hn hn2 v]
  exact sum_incidHalfEdge_halfEdgeBEdge_eq_filter G hnoloop v (fun e ↦ localMeshStep G n e / 3)

/-- Formula (12) of §3.2 (`main.tex:232`): off-diagonal entry of `consistentMassMatrix` between a
vertex `v` and an adjacent interior node `i` on edge `e` (under `G.src e ≠ G.tgt e`). -/
theorem consistentMassMatrix_vertex_interior_adj (hnoloop : ∀ e, G.src e ≠ G.tgt e)
    (v : V) (e : BEdge) (i : Fin (n e - 1))
    (hadj : (G.src e = v ∧ i.1 = 0) ∨ (G.tgt e = v ∧ i.1 + 2 = n e)) :
    consistentMassMatrix G n hn (Sum.inl v) (Sum.inr ⟨e, i⟩) =
      localMeshStep G n e / 6 := by
  rw [consistentMassMatrix_eq_sum]
  change nodeEdgeSum G n hn (fun e' ↦ edgeMassEntry (localMeshStep G n e') (n e'))
    (Sum.inl v) (Sum.inr ⟨e, i⟩) = _
  rw [nodeEdgeSum_vertex_interior_adj G n hn hnoloop _ v e i hadj]
  rcases hadj with ⟨hsrc, hi0⟩ | ⟨htgt, hilast⟩
  · have hne : (0 : Fin (n e + 1)) ≠ ⟨i.1 + 1, by have := i.isLt; omega⟩ := fun h ↦ by
      have hval := congrArg Fin.val h; dsimp at hval; omega
    have hk_adj : (0 : Fin (n e + 1)).1 + 1 =
        (⟨i.1 + 1, by have := i.isLt; omega⟩ : Fin (n e + 1)).1 ∨
        (⟨i.1 + 1, by have := i.isLt; omega⟩ : Fin (n e + 1)).1 + 1 =
        (0 : Fin (n e + 1)).1 := by left; dsimp; omega
    rw [ite_eq_left hsrc, edgeMassEntry, ite_eq_right hne, ite_eq_left hk_adj]
  · have hne_src : G.src e ≠ v := fun hs ↦ hnoloop e (hs.trans htgt.symm)
    have hne : Fin.last (n e) ≠ (⟨i.1 + 1, by have := i.isLt; omega⟩ : Fin (n e + 1)) :=
      fun h ↦ by have hval := congrArg Fin.val h; have := i.isLt; dsimp at hval; omega
    have hk_adj : (Fin.last (n e)).1 + 1 =
        (⟨i.1 + 1, by have := i.isLt; omega⟩ : Fin (n e + 1)).1 ∨
        (⟨i.1 + 1, by have := i.isLt; omega⟩ : Fin (n e + 1)).1 + 1 =
        (Fin.last (n e)).1 := by right; dsimp; omega
    rw [ite_eq_right hne_src, edgeMassEntry, ite_eq_right hne, ite_eq_left hk_adj]

/-- Symmetric form of Formula (12) of §3.2 (`main.tex:232`, `M_{i, v} = h_e / 6`). -/
theorem consistentMassMatrix_interior_vertex_adj (hnoloop : ∀ e, G.src e ≠ G.tgt e)
    (v : V) (e : BEdge) (i : Fin (n e - 1))
    (hadj : (G.src e = v ∧ i.1 = 0) ∨ (G.tgt e = v ∧ i.1 + 2 = n e)) :
    consistentMassMatrix G n hn (Sum.inr ⟨e, i⟩) (Sum.inl v) =
      localMeshStep G n e / 6 := by
  rw [(isSymm_consistentMassMatrix G n hn).apply]
  exact consistentMassMatrix_vertex_interior_adj G n hn hnoloop v e i hadj

/-- Formula (13) of §3.2 (`main.tex:233`): `consistentMassMatrix G n hn a b = 0` whenever `a ≠ b`
are not adjacent in the mesh (for any multigraph with `∀ e, 2 ≤ n e`). -/
theorem consistentMassMatrix_eq_zero_of_not_adjacent (hn2 : ∀ e, 2 ≤ n e)
    {a b : GraphMeshNode V BEdge n} (hne : a ≠ b) (hnot : ¬ MeshAdjacent G n a b) :
    consistentMassMatrix G n hn a b = 0 := by
  rw [consistentMassMatrix_eq_sum]
  refine Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hja : edgeLocalToGlobal G n hn e j = a
  · by_cases hlb : edgeLocalToGlobal G n hn e l = b
    · rw [(not_meshAdjacent_of_edgeMassEntry_ne_zero G n hn hn2 hne hnot e j l hja hlb).1,
        mul_zero]
    · simp [hlb]
  · simp [hja]

/-- Formula (17) of §3.2 (`main.tex:253`): diagonal entry of `graphStiffnessMatrix` at an
interior node. -/
theorem graphStiffnessMatrix_interior_self (e : BEdge) (i : Fin (n e - 1)) :
    graphStiffnessMatrix G n hn (Sum.inr ⟨e, i⟩) (Sum.inr ⟨e, i⟩) =
      2 / localMeshStep G n e := by
  rw [graphStiffnessMatrix_eq_sum]
  change nodeEdgeSum G n hn (fun e' ↦ edgeStiffnessEntry (localMeshStep G n e') (n e'))
    (Sum.inr ⟨e, i⟩) (Sum.inr ⟨e, i⟩) = _
  rw [nodeEdgeSum_interior_self]
  have h1 : (⟨i.1 + 1, by have := i.isLt; omega⟩ : Fin (n e + 1)).1 ≠ 0 := Nat.succ_ne_zero _
  have h2 : (⟨i.1 + 1, by have := i.isLt; omega⟩ : Fin (n e + 1)).1 ≠ n e := by
    have := i.isLt; exact by dsimp; omega
  rw [edgeStiffnessEntry, ite_eq_left rfl, ite_eq_right (not_or.mpr ⟨h1, h2⟩)]

/-- Formula (18) of §3.2 (`main.tex:254`): off-diagonal entry of `graphStiffnessMatrix` between
adjacent interior nodes on the same edge. -/
theorem graphStiffnessMatrix_interior_adj (e : BEdge) {i₁ i₂ : Fin (n e - 1)}
    (hadj : i₁.1 + 1 = i₂.1 ∨ i₂.1 + 1 = i₁.1) :
    graphStiffnessMatrix G n hn (Sum.inr ⟨e, i₁⟩) (Sum.inr ⟨e, i₂⟩) =
      -(1 / localMeshStep G n e) := by
  rw [graphStiffnessMatrix_eq_sum]
  change nodeEdgeSum G n hn (fun e' ↦ edgeStiffnessEntry (localMeshStep G n e') (n e'))
    (Sum.inr ⟨e, i₁⟩) (Sum.inr ⟨e, i₂⟩) = _
  rw [nodeEdgeSum_interior_adj]
  have hne : (⟨i₁.1 + 1, by have := i₁.isLt; omega⟩ : Fin (n e + 1)) ≠
      ⟨i₂.1 + 1, by have := i₂.isLt; omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have hk_adj : (⟨i₁.1 + 1, by have := i₁.isLt; omega⟩ : Fin (n e + 1)).1 + 1 =
      (⟨i₂.1 + 1, by have := i₂.isLt; omega⟩ : Fin (n e + 1)).1 ∨
      (⟨i₂.1 + 1, by have := i₂.isLt; omega⟩ : Fin (n e + 1)).1 + 1 =
      (⟨i₁.1 + 1, by have := i₁.isLt; omega⟩ : Fin (n e + 1)).1 := by
    dsimp; omega
  rw [edgeStiffnessEntry, ite_eq_right hne, ite_eq_left hk_adj]

/-- Formula (19) of §3.2 (`main.tex:255`): diagonal entry of `graphStiffnessMatrix` at a vertex
`v` when `∀ e, 2 ≤ n e` (valid for any multigraph, including self-loops via `G.IncidHalfEdge v`). -/
theorem graphStiffnessMatrix_vertex_self (hn2 : ∀ e, 2 ≤ n e) (v : V) :
    graphStiffnessMatrix G n hn (Sum.inl v) (Sum.inl v) =
      ∑ h : G.IncidHalfEdge v, 1 / localMeshStep G n (halfEdgeBEdge h) := by
  rw [graphStiffnessMatrix_eq_sum]
  change nodeEdgeSum G n hn (fun e' ↦ edgeStiffnessEntry (localMeshStep G n e') (n e'))
    (Sum.inl v) (Sum.inl v) = _
  rw [sum_incidHalfEdge_halfEdgeBEdge G v (fun e ↦ 1 / localMeshStep G n e),
    nodeEdgeSum_vertex_self]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    have h0 : edgeStiffnessEntry (localMeshStep G n e) (n e) 0 0 = 1 / localMeshStep G n e := by
      simp [edgeStiffnessEntry]
    have hL : edgeStiffnessEntry (localMeshStep G n e) (n e) (Fin.last (n e)) (Fin.last (n e)) =
        1 / localMeshStep G n e := by
      simp [edgeStiffnessEntry]
    rw [h0, hL]
  · intro e
    have h0neL : (0 : Fin (n e + 1)) ≠ Fin.last (n e) := fun h ↦ by
      have hval := congrArg Fin.val h; have := hn2 e; simp at hval; omega
    have h1n : (1 : ℕ) ≠ n e := by have := hn2 e; omega
    have hn0 : n e ≠ 0 := by have := hn2 e; omega
    exact ⟨by simp [edgeStiffnessEntry, h0neL, h1n, hn0],
      by simp [edgeStiffnessEntry, h0neL.symm, h1n, hn0]⟩

/-- Formula (19) of §3.2 (`main.tex:255`) in filtered-edge form when `∀ e, G.src e ≠ G.tgt e`
and `∀ e, 2 ≤ n e`. -/
theorem graphStiffnessMatrix_vertex_self_filter (hnoloop : ∀ e, G.src e ≠ G.tgt e)
    (hn2 : ∀ e, 2 ≤ n e) (v : V) :
    graphStiffnessMatrix G n hn (Sum.inl v) (Sum.inl v) =
      ∑ e ∈ Finset.univ.filter (fun e ↦ G.src e = v ∨ G.tgt e = v),
        1 / localMeshStep G n e := by
  rw [graphStiffnessMatrix_vertex_self G n hn hn2 v]
  exact sum_incidHalfEdge_halfEdgeBEdge_eq_filter G hnoloop v (fun e ↦ 1 / localMeshStep G n e)

/-- Formula (20) of §3.2 (`main.tex:256`): off-diagonal entry of `graphStiffnessMatrix` between a
vertex `v` and an adjacent interior node `i` on edge `e` (under `G.src e ≠ G.tgt e`). -/
theorem graphStiffnessMatrix_vertex_interior_adj (hnoloop : ∀ e, G.src e ≠ G.tgt e)
    (v : V) (e : BEdge) (i : Fin (n e - 1))
    (hadj : (G.src e = v ∧ i.1 = 0) ∨ (G.tgt e = v ∧ i.1 + 2 = n e)) :
    graphStiffnessMatrix G n hn (Sum.inl v) (Sum.inr ⟨e, i⟩) =
      -(1 / localMeshStep G n e) := by
  rw [graphStiffnessMatrix_eq_sum]
  change nodeEdgeSum G n hn (fun e' ↦ edgeStiffnessEntry (localMeshStep G n e') (n e'))
    (Sum.inl v) (Sum.inr ⟨e, i⟩) = _
  rw [nodeEdgeSum_vertex_interior_adj G n hn hnoloop _ v e i hadj]
  rcases hadj with ⟨hsrc, hi0⟩ | ⟨htgt, hilast⟩
  · have hne : (0 : Fin (n e + 1)) ≠ ⟨i.1 + 1, by have := i.isLt; omega⟩ := fun h ↦ by
      have hval := congrArg Fin.val h; dsimp at hval; omega
    have hk_adj : (0 : Fin (n e + 1)).1 + 1 =
        (⟨i.1 + 1, by have := i.isLt; omega⟩ : Fin (n e + 1)).1 ∨
        (⟨i.1 + 1, by have := i.isLt; omega⟩ : Fin (n e + 1)).1 + 1 =
        (0 : Fin (n e + 1)).1 := by left; dsimp; omega
    rw [ite_eq_left hsrc, edgeStiffnessEntry, ite_eq_right hne, ite_eq_left hk_adj]
  · have hne_src : G.src e ≠ v := fun hs ↦ hnoloop e (hs.trans htgt.symm)
    have hne : Fin.last (n e) ≠ (⟨i.1 + 1, by have := i.isLt; omega⟩ : Fin (n e + 1)) :=
      fun h ↦ by have hval := congrArg Fin.val h; have := i.isLt; dsimp at hval; omega
    have hk_adj : (Fin.last (n e)).1 + 1 =
        (⟨i.1 + 1, by have := i.isLt; omega⟩ : Fin (n e + 1)).1 ∨
        (⟨i.1 + 1, by have := i.isLt; omega⟩ : Fin (n e + 1)).1 + 1 =
        (Fin.last (n e)).1 := by right; dsimp; omega
    rw [ite_eq_right hne_src, edgeStiffnessEntry, ite_eq_right hne, ite_eq_left hk_adj]

/-- Symmetric form of Formula (20) of §3.2 (`main.tex:256`, `G_{i, v} = -1 / h_e`). -/
theorem graphStiffnessMatrix_interior_vertex_adj (hnoloop : ∀ e, G.src e ≠ G.tgt e)
    (v : V) (e : BEdge) (i : Fin (n e - 1))
    (hadj : (G.src e = v ∧ i.1 = 0) ∨ (G.tgt e = v ∧ i.1 + 2 = n e)) :
    graphStiffnessMatrix G n hn (Sum.inr ⟨e, i⟩) (Sum.inl v) =
      -(1 / localMeshStep G n e) := by
  rw [(isSymm_graphStiffnessMatrix G n hn).apply]
  exact graphStiffnessMatrix_vertex_interior_adj G n hn hnoloop v e i hadj

/-- Formula (21) of §3.2 (`main.tex:257`): `graphStiffnessMatrix G n hn a b = 0` whenever `a ≠ b`
are not adjacent in the mesh (for any multigraph with `∀ e, 2 ≤ n e`). -/
theorem graphStiffnessMatrix_eq_zero_of_not_adjacent (hn2 : ∀ e, 2 ≤ n e)
    {a b : GraphMeshNode V BEdge n} (hne : a ≠ b) (hnot : ¬ MeshAdjacent G n a b) :
    graphStiffnessMatrix G n hn a b = 0 := by
  rw [graphStiffnessMatrix_eq_sum]
  refine Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hja : edgeLocalToGlobal G n hn e j = a
  · by_cases hlb : edgeLocalToGlobal G n hn e l = b
    · rw [(not_meshAdjacent_of_edgeMassEntry_ne_zero G n hn hn2 hne hnot e j l hja hlb).2,
        mul_zero]
    · simp [hlb]
  · simp [hja]

end StencilFormulas

end Papers.arxiv_2605_02670.FEM
