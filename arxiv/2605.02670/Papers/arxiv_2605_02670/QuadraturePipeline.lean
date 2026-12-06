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

public import Papers.arxiv_2605_02670.MetricGraphSPDE
public import Papers.arxiv_2605_02670.FEMDiscretization
public import Papers.arxiv_2605_02670.DomainDecomposition

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Phase 5 Post-Processing, End-to-End Pipeline Equivalence, and Section 4 Convergence Rates

Formalization of Section 3.5 (Phase 5: Post-Processing, Eq. (37), lines 398–423), Section 4
(theoretical strong and covariance convergence rates, step/truncation scaling, Table 1 benchmark
rates, and overkill $L^2$ error identity, lines 424–554), and a concrete joint intended-domain
non-vacuity witness on a two-edge path metric graph from `arXiv:2605.02670v1`:

1. **Internal nodal recovery and 2-entry boundary updates**: `edgeInternalRecoveryRhs`
   ($W_I^{(l,e)} - A_{I\Gamma}^{(l,e)} u_\Gamma^{(l,e)}$), two-entry boundary modification lemmas
   (`edgeInternalRecoveryRhs_zero`, `edgeInternalRecoveryRhs_last`,
   `edgeInternalRecoveryRhs_lumped_zero`, `edgeInternalRecoveryRhs_lumped_last`), and tridiagonal
   Thomas interior recovery `recoverEdgeInteriorDisp`.
2. **Global step assembly, Matérn Galerkin match, and end-to-end algebraic equivalence**:
   `balakrishnanMaternCI`, `galerkinMatrix_weightedMaternForm`, `assembleQuadratureStepVec`,
   `ddBalakrishnanApproxVec`, `globalFemBalakrishnanOp`, `globalFemLumpedBalakrishnanOp`,
   `globalFemBalakrishnanOp_zero_eq`, `ddBalakrishnanApproxVec_consistent_eq_globalFem`,
   `ddBalakrishnanApproxVec_lumped_eq_globalFem`, and full PCG-coupled pipeline equivalences
   `ddBalakrishnanApproxVec_consistent_pcg_eq_globalFem` and
   `ddBalakrishnanApproxVec_lumped_pcg_eq_globalFem`.
3. **Discrete white-noise pushforward laws**: `consistentFemBalakrishnanLaw` and
   `lumpedFemBalakrishnanLaw` via `TauCeti.Probability.map_affine_multivariateGaussian`.
4. **Section 4 theoretical convergence rates and overkill $L^2$ norm identity**:
   `theoreticalStrongRate`, `theoreticalCovarianceRate`, `benchmark_convergence_rates_table1`,
   `section4QuadratureStep`, `section4KMinus`, `section4KPlus`,
   `exp_neg_pi_sq_div_two_mul_section4QuadratureStep`, `section4Quadrature_exponent_gt_fem_rates`,
   and `overkillMassQuadForm_eq_norm_sq`.
5. **Concrete joint intended-domain witness and Eq. (5) discrepancy**: `path2MetricGraph`,
   `femLinearMatrix_ne_galerkin_weightedMaternForm_path2`, and
   `exists_joint_metricGraph_grf_dd_witness`.

## Main declarations

* `QuadraturePipeline.edgeInternalRecoveryRhs`,
  `QuadraturePipeline.edgeInternalRecoveryRhs_zero`,
  `QuadraturePipeline.edgeInternalRecoveryRhs_last`,
  `QuadraturePipeline.recoverEdgeInteriorDisp`,
  `QuadraturePipeline.recoverEdgeInteriorDisp_consistent_eq_inv_mulVec`,
  `QuadraturePipeline.recoverEdgeInteriorDisp_lumped_eq_inv_mulVec`.
* `QuadraturePipeline.balakrishnanMaternCI`,
  `QuadraturePipeline.galerkinMatrix_weightedMaternForm`,
  `QuadraturePipeline.assembleQuadratureStepVec`,
  `QuadraturePipeline.ddBalakrishnanApproxVec`,
  `QuadraturePipeline.globalFemBalakrishnanOp`,
  `QuadraturePipeline.globalFemLumpedBalakrishnanOp`,
  `QuadraturePipeline.ddBalakrishnanApproxVec_consistent_eq_globalFem`,
  `QuadraturePipeline.ddBalakrishnanApproxVec_lumped_eq_globalFem`,
  `QuadraturePipeline.ddBalakrishnanApproxVec_consistent_pcg_eq_globalFem`,
  `QuadraturePipeline.ddBalakrishnanApproxVec_lumped_pcg_eq_globalFem`.
* `QuadraturePipeline.consistentFemBalakrishnanLaw`,
  `QuadraturePipeline.lumpedFemBalakrishnanLaw`.
* `QuadraturePipeline.theoreticalStrongRate`, `QuadraturePipeline.theoreticalCovarianceRate`,
  `QuadraturePipeline.benchmark_convergence_rates_table1`,
  `QuadraturePipeline.section4QuadratureStep`, `QuadraturePipeline.section4KMinus`,
  `QuadraturePipeline.section4KPlus`,
  `QuadraturePipeline.exp_neg_pi_sq_div_two_mul_section4QuadratureStep`,
  `QuadraturePipeline.section4Quadrature_exponent_gt_fem_rates`,
  `QuadraturePipeline.overkillMassQuadForm_eq_norm_sq`.
* `QuadraturePipeline.path2MetricGraph`,
  `QuadraturePipeline.femLinearMatrix_ne_galerkin_weightedMaternForm_path2`,
  `QuadraturePipeline.exists_joint_metricGraph_grf_dd_witness`.

## Source correspondence

* `main.tex`:
  * Section 2.4 (Eqs. (5)–(7), lines 167–202),
  * Section 3.5 (Phase 5: Post-Processing, Eq. (37), lines 398–423),
  * Section 4 (Numerical Experiments, Table 1, lines 424–554).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_02670.QuadraturePipeline

open Papers.arxiv_2605_02670.MetricGraph
open Papers.arxiv_2605_02670.FEM
open Papers.arxiv_2605_02670.DomainDecomposition
open MeasureTheory ProbabilityTheory Set _root_.MetricGraph Matrix
open scoped ENNReal InnerProductSpace Matrix ProbabilityTheory Papers.arxiv_2605_02670.FEM Real

/-! ### 1. Section 3.5 Phase 5: Internal Nodal Recovery (Eq. (37)) -/

section InternalRecovery

/-- Modified interior right-hand side
$W_I^{(l, e)} - A_{I\Gamma}^{(l, e)} u_\Gamma^{(l, e)}$ in Eq. (37) (line 405). -/
@[expose, nolint defsWithUnderscore]
def edgeInternalRecoveryRhs {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (wI : Fin (m - 1) → ℝ) (uΓ : Fin 2 → ℝ) : Fin (m - 1) → ℝ :=
  wI - edgeInteriorBoundaryBlock A *ᵥ uΓ

/-- Definitional unfolding of `edgeInternalRecoveryRhs`. -/
theorem edgeInternalRecoveryRhs_def {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (wI : Fin (m - 1) → ℝ) (uΓ : Fin 2 → ℝ) :
    edgeInternalRecoveryRhs A wI uΓ = wI - edgeInteriorBoundaryBlock A *ᵥ uΓ := rfl

/-- Entrywise evaluation of `edgeInternalRecoveryRhs`. -/
@[simp, grind =]
theorem edgeInternalRecoveryRhs_apply {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (wI : Fin (m - 1) → ℝ) (uΓ : Fin 2 → ℝ) (i : Fin (m - 1)) :
    edgeInternalRecoveryRhs A wI uΓ i = wI i - (edgeInteriorBoundaryBlock A *ᵥ uΓ) i := rfl

private theorem edgeInternalRecoveryRhs_zero_of_sparse {m : ℕ} (hm : 3 ≤ m)
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hsparse : edgeInteriorBoundaryBlock A ⟨0, by omega⟩ 1 = 0)
    (wI : Fin (m - 1) → ℝ) (uΓ : Fin 2 → ℝ) :
    edgeInternalRecoveryRhs A wI uΓ ⟨0, by omega⟩ =
      wI ⟨0, by omega⟩ - edgeInteriorBoundaryBlock A ⟨0, by omega⟩ 0 * uΓ 0 := by
  rw [edgeInternalRecoveryRhs_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hsparse,
    zero_mul, add_zero]

private theorem edgeInternalRecoveryRhs_last_of_sparse {m : ℕ} (hm : 3 ≤ m)
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hsparse : edgeInteriorBoundaryBlock A ⟨m - 2, by omega⟩ 0 = 0)
    (wI : Fin (m - 1) → ℝ) (uΓ : Fin 2 → ℝ) :
    edgeInternalRecoveryRhs A wI uΓ ⟨m - 2, by omega⟩ =
      wI ⟨m - 2, by omega⟩ - edgeInteriorBoundaryBlock A ⟨m - 2, by omega⟩ 1 * uΓ 1 := by
  rw [edgeInternalRecoveryRhs_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hsparse,
    zero_mul, zero_add]

private theorem edgeInternalRecoveryRhs_interior_of_sparse {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {i : Fin (m - 1)}
    (h0 : edgeInteriorBoundaryBlock A i 0 = 0) (h1 : edgeInteriorBoundaryBlock A i 1 = 0)
    (wI : Fin (m - 1) → ℝ) (uΓ : Fin 2 → ℝ) :
    edgeInternalRecoveryRhs A wI uΓ i = wI i := by
  rw [edgeInternalRecoveryRhs_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, h1]
  ring

/-- First interior entry of `edgeInternalRecoveryRhs` (line 408) for the consistent local edge
operator `edgeLocalOperator G n e cI cL` when `3 ≤ n e`: only the left boundary value `uΓ 0`
modifies `wI 0`. -/
theorem edgeInternalRecoveryRhs_zero {V BEdge : Type*} (G : MetricGraph V BEdge Empty)
    (n : BEdge → ℕ) {e : BEdge} (hn : 3 ≤ n e) (cI cL : ℝ)
    (wI : Fin (n e - 1) → ℝ) (uΓ : Fin 2 → ℝ) :
    edgeInternalRecoveryRhs (edgeLocalOperator G n e cI cL) wI uΓ ⟨0, by omega⟩ =
      wI ⟨0, by omega⟩ -
        edgeInteriorBoundaryBlock (edgeLocalOperator G n e cI cL) ⟨0, by omega⟩ 0 * uΓ 0 :=
  edgeInternalRecoveryRhs_zero_of_sparse hn
    (edgeInteriorBoundaryBlock_edgeLocalOperator_eq_zero G n e cI cL ⟨0, by omega⟩ 1
      (by simp; omega))
    wI uΓ

/-- Last interior entry of `edgeInternalRecoveryRhs` (line 408) for the consistent local edge
operator `edgeLocalOperator G n e cI cL` when `3 ≤ n e`: only the right boundary value `uΓ 1`
modifies `wI (n e - 2)`. -/
theorem edgeInternalRecoveryRhs_last {V BEdge : Type*} (G : MetricGraph V BEdge Empty)
    (n : BEdge → ℕ) {e : BEdge} (hn : 3 ≤ n e) (cI cL : ℝ)
    (wI : Fin (n e - 1) → ℝ) (uΓ : Fin 2 → ℝ) :
    edgeInternalRecoveryRhs (edgeLocalOperator G n e cI cL) wI uΓ ⟨n e - 2, by omega⟩ =
      wI ⟨n e - 2, by omega⟩ -
        edgeInteriorBoundaryBlock (edgeLocalOperator G n e cI cL)
          ⟨n e - 2, by omega⟩ 1 * uΓ 1 :=
  edgeInternalRecoveryRhs_last_of_sparse hn
    (edgeInteriorBoundaryBlock_edgeLocalOperator_eq_zero G n e cI cL ⟨n e - 2, by omega⟩ 0
      (by simp; omega))
    wI uΓ

/-- Non-endpoint interior entries of `edgeInternalRecoveryRhs` remain unmodified (`= wI i`) for
`edgeLocalOperator G n e cI cL`. -/
theorem edgeInternalRecoveryRhs_interior {V BEdge : Type*} (G : MetricGraph V BEdge Empty)
    (n : BEdge → ℕ) (e : BEdge) (cI cL : ℝ) {i : Fin (n e - 1)}
    (hi0 : i.1 ≠ 0) (hil : i.1 + 2 ≠ n e) (wI : Fin (n e - 1) → ℝ) (uΓ : Fin 2 → ℝ) :
    edgeInternalRecoveryRhs (edgeLocalOperator G n e cI cL) wI uΓ i = wI i :=
  edgeInternalRecoveryRhs_interior_of_sparse
    (edgeInteriorBoundaryBlock_edgeLocalOperator_eq_zero G n e cI cL i 0 (by simp [hi0]))
    (edgeInteriorBoundaryBlock_edgeLocalOperator_eq_zero G n e cI cL i 1 (by simp [hil]))
    wI uΓ

/-- First interior entry of `edgeInternalRecoveryRhs` (line 408) for the lumped local edge
operator `edgeLumpedLocalOperator G n e cI cL` when `3 ≤ n e`. -/
theorem edgeInternalRecoveryRhs_lumped_zero {V BEdge : Type*} (G : MetricGraph V BEdge Empty)
    (n : BEdge → ℕ) {e : BEdge} (hn : 3 ≤ n e) (cI cL : ℝ)
    (wI : Fin (n e - 1) → ℝ) (uΓ : Fin 2 → ℝ) :
    edgeInternalRecoveryRhs (edgeLumpedLocalOperator G n e cI cL) wI uΓ ⟨0, by omega⟩ =
      wI ⟨0, by omega⟩ -
        edgeInteriorBoundaryBlock (edgeLumpedLocalOperator G n e cI cL)
          ⟨0, by omega⟩ 0 * uΓ 0 :=
  edgeInternalRecoveryRhs_zero_of_sparse hn
    (edgeInteriorBoundaryBlock_edgeLumpedLocalOperator_eq_zero G n e cI cL ⟨0, by omega⟩ 1
      (by simp; omega))
    wI uΓ

/-- Last interior entry of `edgeInternalRecoveryRhs` (line 408) for the lumped local edge
operator `edgeLumpedLocalOperator G n e cI cL` when `3 ≤ n e`. -/
theorem edgeInternalRecoveryRhs_lumped_last {V BEdge : Type*} (G : MetricGraph V BEdge Empty)
    (n : BEdge → ℕ) {e : BEdge} (hn : 3 ≤ n e) (cI cL : ℝ)
    (wI : Fin (n e - 1) → ℝ) (uΓ : Fin 2 → ℝ) :
    edgeInternalRecoveryRhs (edgeLumpedLocalOperator G n e cI cL) wI uΓ ⟨n e - 2, by omega⟩ =
      wI ⟨n e - 2, by omega⟩ -
        edgeInteriorBoundaryBlock (edgeLumpedLocalOperator G n e cI cL) ⟨n e - 2, by omega⟩ 1 *
          uΓ 1 :=
  edgeInternalRecoveryRhs_last_of_sparse hn
    (edgeInteriorBoundaryBlock_edgeLumpedLocalOperator_eq_zero G n e cI cL ⟨n e - 2, by omega⟩ 0
      (by simp; omega))
    wI uΓ

/-- Tridiagonal Thomas recovery of internal nodal displacements
$u_I^{(l, e)} = \mathrm{thomasSolve}(A_{II}^{(l, e)}, W_I^{(l, e)} - A_{I\Gamma}^{(l, e)}
u_\Gamma^{(l, e)})$ (Eq. (37), line 409) for either consistent or lumped local edge operators. -/
@[expose, nolint defsWithUnderscore]
def recoverEdgeInteriorDisp {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (wI : Fin (m - 1) → ℝ) (uΓ : Fin 2 → ℝ) : Fin (m - 1) → ℝ :=
  thomasSolve (edgeInteriorDiag A) (edgeInteriorLower A) (edgeInteriorUpper A)
    (edgeInternalRecoveryRhs A wI uΓ)

/-- Definitional unfolding of `recoverEdgeInteriorDisp`. -/
theorem recoverEdgeInteriorDisp_def {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (wI : Fin (m - 1) → ℝ) (uΓ : Fin 2 → ℝ) :
    recoverEdgeInteriorDisp A wI uΓ =
      thomasSolve (edgeInteriorDiag A) (edgeInteriorLower A) (edgeInteriorUpper A)
        (edgeInternalRecoveryRhs A wI uΓ) := rfl

/-- Entrywise evaluation of `recoverEdgeInteriorDisp`. -/
@[simp, grind =]
theorem recoverEdgeInteriorDisp_apply {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (wI : Fin (m - 1) → ℝ) (uΓ : Fin 2 → ℝ) (i : Fin (m - 1)) :
    recoverEdgeInteriorDisp A wI uΓ i =
      thomasSolve (edgeInteriorDiag A) (edgeInteriorLower A) (edgeInteriorUpper A)
        (edgeInternalRecoveryRhs A wI uΓ) i := rfl

/-- Exact matrix-inverse equivalence for `recoverEdgeInteriorDisp` on the consistent local edge
operator `edgeLocalOperator G n e cI cL` (`1 ≤ n e`, `0 < cI`, `0 ≤ cL`). -/
theorem recoverEdgeInteriorDisp_consistent_eq_inv_mulVec {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) {e : BEdge} (hn : 1 ≤ n e)
    {cI cL : ℝ} (hcI : 0 < cI) (hcL : 0 ≤ cL)
    (wI : Fin (n e - 1) → ℝ) (uΓ : Fin 2 → ℝ) :
    recoverEdgeInteriorDisp (edgeLocalOperator G n e cI cL) wI uΓ =
      (edgeInteriorBlock (edgeLocalOperator G n e cI cL))⁻¹ *ᵥ
        edgeInternalRecoveryRhs (edgeLocalOperator G n e cI cL) wI uΓ :=
  thomasSolve_edgeInteriorBlock_eq_inv_mulVec G n hn hcI hcL _

/-- Exact matrix-inverse equivalence for `recoverEdgeInteriorDisp` on the lumped local edge
operator `edgeLumpedLocalOperator G n e cI cL` (`1 ≤ n e`, `0 < cI`, `0 ≤ cL`). -/
theorem recoverEdgeInteriorDisp_lumped_eq_inv_mulVec {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) {e : BEdge} (hn : 1 ≤ n e)
    {cI cL : ℝ} (hcI : 0 < cI) (hcL : 0 ≤ cL)
    (wI : Fin (n e - 1) → ℝ) (uΓ : Fin 2 → ℝ) :
    recoverEdgeInteriorDisp (edgeLumpedLocalOperator G n e cI cL) wI uΓ =
      (edgeInteriorBlock (edgeLumpedLocalOperator G n e cI cL))⁻¹ *ᵥ
        edgeInternalRecoveryRhs (edgeLumpedLocalOperator G n e cI cL) wI uΓ := by
  have hh : 0 < localMeshStep G n e := localMeshStep_pos G hn
  have hX : 0 < cI * localMeshStep G n e := mul_pos hcI hh
  have hY : 0 ≤ cL * (1 / localMeshStep G n e) := mul_nonneg hcL (one_div_nonneg.mpr hh.le)
  have hd : ∀ i : Fin (n e - 1),
      edgeInteriorDiag (edgeLumpedLocalOperator G n e cI cL) i =
        cI * localMeshStep G n e + cL * (2 / localMeshStep G n e) := fun i ↦ by
    have h2 : (⟨i.1 + 1, by omega⟩ : Fin (n e + 1)).1 ≠ n e := by have := i.isLt; dsimp; omega
    rw [← tridiagMatrix_apply_self (edgeInteriorDiag _) (edgeInteriorLower _)
      (edgeInteriorUpper _), ← edgeInteriorBlock_edgeLumpedLocalOperator_eq_tridiagMatrix]
    simp [edgeLumpedLocalOperator_apply, edgeLumpedMassMatrix_apply_self G n hn,
      edgeStiffnessEntry_def, h2]
  have hoff : ∀ k : Fin (n e - 1 - 1),
      edgeInteriorLower (edgeLumpedLocalOperator G n e cI cL) k =
        -(cL * (1 / localMeshStep G n e)) ∧
      edgeInteriorUpper (edgeLumpedLocalOperator G n e cI cL) k =
        -(cL * (1 / localMeshStep G n e)) := fun k ↦ by
    have hne : (⟨(⟨k.1 + 1, by omega⟩ : Fin (n e - 1)).1 + 1, by omega⟩ : Fin (n e + 1)) ≠
        ⟨(⟨k.1, by omega⟩ : Fin (n e - 1)).1 + 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    refine ⟨?_, ?_⟩
    · rw [← tridiagMatrix_apply_subdiag (edgeInteriorDiag _) (edgeInteriorLower _)
        (edgeInteriorUpper _), ← edgeInteriorBlock_edgeLumpedLocalOperator_eq_tridiagMatrix]
      simp [edgeLumpedLocalOperator_apply, edgeStiffnessEntry_def, hne, one_div]
    · rw [← tridiagMatrix_apply_supdiag (edgeInteriorDiag _) (edgeInteriorLower _)
        (edgeInteriorUpper _), ← edgeInteriorBlock_edgeLumpedLocalOperator_eq_tridiagMatrix]
      simp [edgeLumpedLocalOperator_apply, edgeStiffnessEntry_def, hne.symm, one_div]
  have h2Y : cI * localMeshStep G n e + cL * (2 / localMeshStep G n e) =
      cI * localMeshStep G n e + 2 * (cL * (1 / localMeshStep G n e)) := by ring
  have hpiv := (pos_thomasDiagPivot_of_strictDiagDom (m := n e - 1)
    (d := edgeInteriorDiag (edgeLumpedLocalOperator G n e cI cL))
    (d_lo := edgeInteriorLower (edgeLumpedLocalOperator G n e cI cL))
    (d_up := edgeInteriorUpper (edgeLumpedLocalOperator G n e cI cL))
    (fun _ ↦ by rw [hd]; linarith)
    (fun _ ↦ by rw [hd, (hoff _).2, abs_neg, abs_of_nonneg hY]; linarith)
    (fun k hk ↦ by rw [hd, (hoff _).1, (hoff _).2, abs_neg, abs_of_nonneg hY]; linarith)
    (fun _ ↦ by rw [hd, (hoff _).1, abs_neg, abs_of_nonneg hY]; linarith)).2
  rw [recoverEdgeInteriorDisp_def, edgeInteriorBlock_edgeLumpedLocalOperator_eq_tridiagMatrix]
  exact thomasSolve_eq_inv_mulVec (fun i ↦ (hpiv i).ne') _

end InternalRecovery

/-! ### 2. Global Step Assembly, Quadrature Accumulation & End-to-End Equivalence -/

section GlobalAssemblyAndEquivalence

/-- Global single-step nodal vector
$u^{(l)} = [u_I^{(l, e_1)}, \dots, u_I^{(l, e_{|E|})}, u_\Gamma^{(l)}]^T$ on
`GraphMeshNode V BEdge n` assembled from per-edge interior vectors `uI` and vertex interface
vector `uΓ` (Section 3.5, lines 412–421). -/
@[expose, nolint defsWithUnderscore] def assembleQuadratureStepVec {V BEdge : Type*} {n : BEdge → ℕ}
    (uI : ∀ e : BEdge, Fin (n e - 1) → ℝ) (uΓ : V → ℝ) :
    GraphMeshNode V BEdge n → ℝ
  | Sum.inl v => uΓ v
  | Sum.inr ⟨e, i⟩ => uI e i

/-- Definitional unfolding of `assembleQuadratureStepVec`. -/
theorem assembleQuadratureStepVec_def {V BEdge : Type*} {n : BEdge → ℕ}
    (uI : ∀ e : BEdge, Fin (n e - 1) → ℝ) (uΓ : V → ℝ) :
    assembleQuadratureStepVec uI uΓ =
      fun x ↦ Sum.casesOn x uΓ fun p ↦ uI p.1 p.2 := by
  ext x; cases x <;> rfl

/-- Boundary vertex evaluation of `assembleQuadratureStepVec`. -/
@[simp, grind =]
theorem assembleQuadratureStepVec_inl {V BEdge : Type*} {n : BEdge → ℕ}
    (uI : ∀ e : BEdge, Fin (n e - 1) → ℝ) (uΓ : V → ℝ) (v : V) :
    assembleQuadratureStepVec uI uΓ (Sum.inl v) = uΓ v := rfl

/-- Interior edge-node evaluation of `assembleQuadratureStepVec`. -/
@[simp, grind =]
theorem assembleQuadratureStepVec_inr {V BEdge : Type*} {n : BEdge → ℕ}
    (uI : ∀ e : BEdge, Fin (n e - 1) → ℝ) (uΓ : V → ℝ) (e : BEdge) (i : Fin (n e - 1)) :
    assembleQuadratureStepVec uI uΓ (Sum.inr ⟨e, i⟩) = uI e i := rfl

/-- Boundary restriction of `assembleQuadratureStepVec uI uΓ` recovers `uΓ`. -/
@[simp]
theorem globalBoundaryVec_assembleQuadratureStepVec {V BEdge : Type*} {n : BEdge → ℕ}
    (uI : ∀ e : BEdge, Fin (n e - 1) → ℝ) (uΓ : V → ℝ) :
    globalBoundaryVec (assembleQuadratureStepVec uI uΓ) = uΓ := rfl

/-- Interior restriction of `assembleQuadratureStepVec uI uΓ` recovers `uI`. -/
@[simp]
theorem globalInteriorVec_assembleQuadratureStepVec {V BEdge : Type*} {n : BEdge → ℕ}
    (uI : ∀ e : BEdge, Fin (n e - 1) → ℝ) (uΓ : V → ℝ) :
    globalInteriorVec (assembleQuadratureStepVec uI uΓ) = fun p ↦ uI p.1 p.2 := rfl

/-- Quadrature accumulation $u = \sum_{l = -K^-}^{K^+} u^{(l)}$ over the Balakrishnan quadrature
indices $l \in [-K^-, K^+]$ (Section 3.5, line 422). -/
@[expose, nolint defsWithUnderscore] def ddBalakrishnanApproxVec {V BEdge : Type*} {n : BEdge → ℕ}
    (K_minus K_plus : ℕ) (uStep : ℤ → GraphMeshNode V BEdge n → ℝ) :
    GraphMeshNode V BEdge n → ℝ :=
  ∑ l ∈ Finset.Icc (-(K_minus : ℤ)) (K_plus : ℤ), uStep l

/-- Definitional unfolding of `ddBalakrishnanApproxVec`. -/
theorem ddBalakrishnanApproxVec_def {V BEdge : Type*} {n : BEdge → ℕ}
    (K_minus K_plus : ℕ) (uStep : ℤ → GraphMeshNode V BEdge n → ℝ) :
    ddBalakrishnanApproxVec K_minus K_plus uStep =
      ∑ l ∈ Finset.Icc (-(K_minus : ℤ)) (K_plus : ℤ), uStep l := rfl

/-- Entrywise evaluation of `ddBalakrishnanApproxVec`. -/
@[simp, grind =]
theorem ddBalakrishnanApproxVec_apply {V BEdge : Type*} {n : BEdge → ℕ}
    (K_minus K_plus : ℕ) (uStep : ℤ → GraphMeshNode V BEdge n → ℝ)
    (a : GraphMeshNode V BEdge n) :
    ddBalakrishnanApproxVec K_minus K_plus uStep a =
      ∑ l ∈ Finset.Icc (-(K_minus : ℤ)) (K_plus : ℤ), uStep l a := by
  rw [ddBalakrishnanApproxVec_def, Finset.sum_apply]

/-- Matérn-corrected zeroth-order Balakrishnan quadrature weight
$c_{I,\kappa}^{(l)} = c_I^{(l)} + \kappa^2 c_L^{(l)}$ so that
$c_I^{(l)} \langle u, w\rangle_{L^2(\Gamma)} + c_L^{(l)} \mathfrak{a}_\kappa(u, w) =
c_{I,\kappa}^{(l)} \langle u, w\rangle_{L^2(\Gamma)} +
c_L^{(l)} \langle u', w'\rangle_{L^2(\Gamma)}$. -/
@[expose, nolint defsWithUnderscore] def balakrishnanMaternCI (κ β k : ℝ) (l : ℤ) : ℝ :=
  balakrishnanPaperCI β k l + κ ^ 2 * balakrishnanPaperCL β k l

/-- Definitional unfolding of `balakrishnanMaternCI`. -/
theorem balakrishnanMaternCI_def (κ β k : ℝ) (l : ℤ) :
    balakrishnanMaternCI κ β k l =
      balakrishnanPaperCI β k l + κ ^ 2 * balakrishnanPaperCL β k l := rfl

/-- At $\kappa = 0$ (pure Laplacian), `balakrishnanMaternCI 0 β k l` reduces to
`balakrishnanPaperCI β k l`. -/
@[simp, grind =]
theorem balakrishnanMaternCI_zero (β k : ℝ) (l : ℤ) :
    balakrishnanMaternCI 0 β k l = balakrishnanPaperCI β k l := by
  simp [balakrishnanMaternCI_def]

/-- Strict positivity of `balakrishnanMaternCI κ β k l` for $\beta \in (0, 1)$, $k > 0$,
and arbitrary $\kappa \in \mathbb{R}$. -/
theorem balakrishnanMaternCI_pos (κ : ℝ) {β k : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hk : 0 < k)
    (l : ℤ) : 0 < balakrishnanMaternCI κ β k l := by
  rw [balakrishnanMaternCI_def]
  have hI : 0 < balakrishnanPaperCI β k l := balakrishnanPaperCI_pos hβ0 hβ1 hk l
  have hL : 0 ≤ κ ^ 2 * balakrishnanPaperCL β k l :=
    mul_nonneg (sq_nonneg κ) (balakrishnanPaperCL_pos hβ0 hβ1 hk l).le
  linarith

/-- **Continuous-to-discrete Galerkin correspondence**: restricting `weightedMaternForm G κ cI cL`
(representing $c_I I + c_L (\kappa^2 - \Delta)$) to the $P_1$ hat basis `globalHatForm G n hn`
produces `femLinearMatrix G n hn (cI + κ ^ 2 * cL) cL`. -/
theorem galerkinMatrix_weightedMaternForm {V BEdge : Type*} [Finite V] [Fintype BEdge]
    [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty)
    (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e) (κ cI cL : ℝ) (a b : GraphMeshNode V BEdge n) :
    weightedMaternForm G κ cI cL (globalHatForm G n hn b) (globalHatForm G n hn a) =
      femLinearMatrix G n hn (cI + κ ^ 2 * cL) cL a b := by
  rw [weightedMaternForm_apply, maternForm_apply, femLinearMatrix_def, Matrix.add_apply,
    Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, consistentMassMatrix_apply,
    graphStiffnessMatrix_apply]
  ring

/-- Direct global FEM–Balakrishnan operator
$B_\kappa^{(K^-, K^+)} = \sum_{l = -K^-}^{K^+} (A_\kappa^{(l)})^{-1}$ with consistent mass
matrix, where $A_\kappa^{(l)} = (c_I^{(l)} + \kappa^2 c_L^{(l)}) M + c_L^{(l)} G$ is the true
$P_1$ Galerkin discretization of $c_I^{(l)} I + c_L^{(l)} (\kappa^2 - \Delta)$ (cf. Eqs. (1) and
(5), lines 143, 170, 174). -/
@[expose, nolint defsWithUnderscore]
def globalFemBalakrishnanOp {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty)
    (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e) (κ β k : ℝ) (K_minus K_plus : ℕ) :
    Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ :=
  ∑ l ∈ Finset.Icc (-(K_minus : ℤ)) (K_plus : ℤ),
    (femLinearMatrix G n hn (balakrishnanMaternCI κ β k l) (balakrishnanPaperCL β k l))⁻¹

/-- Definitional unfolding of `globalFemBalakrishnanOp`. -/
theorem globalFemBalakrishnanOp_def {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty)
    (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e) (κ β k : ℝ) (K_minus K_plus : ℕ) :
    globalFemBalakrishnanOp G n hn κ β k K_minus K_plus =
      ∑ l ∈ Finset.Icc (-(K_minus : ℤ)) (K_plus : ℤ),
        (femLinearMatrix G n hn (balakrishnanMaternCI κ β k l)
          (balakrishnanPaperCL β k l))⁻¹ := rfl

/-- Entrywise evaluation of `globalFemBalakrishnanOp`. -/
@[simp, grind =]
theorem globalFemBalakrishnanOp_apply {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty)
    (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e) (κ β k : ℝ) (K_minus K_plus : ℕ)
    (a b : GraphMeshNode V BEdge n) :
    globalFemBalakrishnanOp G n hn κ β k K_minus K_plus a b =
      ∑ l ∈ Finset.Icc (-(K_minus : ℤ)) (K_plus : ℤ),
        (femLinearMatrix G n hn (balakrishnanMaternCI κ β k l)
          (balakrishnanPaperCL β k l))⁻¹ a b := by
  rw [globalFemBalakrishnanOp_def, Matrix.sum_apply]

/-- At $\kappa = 0$ (dropping $\kappa^2 c_L^{(l)} M$), `globalFemBalakrishnanOp` specializes to the
literal Eq. (5) expression $\sum_{l=-K^-}^{K^+} (c_I^{(l)} M + c_L^{(l)} G)^{-1}$ with pure
gradient stiffness $G$. -/
theorem globalFemBalakrishnanOp_zero_eq {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty)
    (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e) (β k : ℝ) (K_minus K_plus : ℕ) :
    globalFemBalakrishnanOp G n hn 0 β k K_minus K_plus =
      ∑ l ∈ Finset.Icc (-(K_minus : ℤ)) (K_plus : ℤ),
        (femLinearMatrix G n hn (balakrishnanPaperCI β k l) (balakrishnanPaperCL β k l))⁻¹ := by
  simp [globalFemBalakrishnanOp_def]

/-- Direct global FEM–Balakrishnan operator
$B_{\kappa,\mathrm{lumped}}^{(K^-, K^+)} =
\sum_{l = -K^-}^{K^+} (A_{\kappa,\mathrm{lumped}}^{(l)})^{-1}$ with lumped mass matrix, where
$A_{\kappa,\mathrm{lumped}}^{(l)} = (c_I^{(l)} + \kappa^2 c_L^{(l)}) M^{\mathrm{lumped}} +
c_L^{(l)} G$ (cf. Eqs. (1), (5), (7), lines 143, 170, 174, 200). -/
@[expose, nolint defsWithUnderscore]
def globalFemLumpedBalakrishnanOp {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty)
    (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e) (κ β k : ℝ) (K_minus K_plus : ℕ) :
    Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ :=
  ∑ l ∈ Finset.Icc (-(K_minus : ℤ)) (K_plus : ℤ),
    (femLumpedLinearMatrix G n hn (balakrishnanMaternCI κ β k l) (balakrishnanPaperCL β k l))⁻¹

/-- Definitional unfolding of `globalFemLumpedBalakrishnanOp`. -/
theorem globalFemLumpedBalakrishnanOp_def {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty)
    (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e) (κ β k : ℝ) (K_minus K_plus : ℕ) :
    globalFemLumpedBalakrishnanOp G n hn κ β k K_minus K_plus =
      ∑ l ∈ Finset.Icc (-(K_minus : ℤ)) (K_plus : ℤ),
        (femLumpedLinearMatrix G n hn (balakrishnanMaternCI κ β k l)
          (balakrishnanPaperCL β k l))⁻¹ := rfl

/-- Entrywise evaluation of `globalFemLumpedBalakrishnanOp`. -/
@[simp, grind =]
theorem globalFemLumpedBalakrishnanOp_apply {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty)
    (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e) (κ β k : ℝ) (K_minus K_plus : ℕ)
    (a b : GraphMeshNode V BEdge n) :
    globalFemLumpedBalakrishnanOp G n hn κ β k K_minus K_plus a b =
      ∑ l ∈ Finset.Icc (-(K_minus : ℤ)) (K_plus : ℤ),
        (femLumpedLinearMatrix G n hn (balakrishnanMaternCI κ β k l)
          (balakrishnanPaperCL β k l))⁻¹ a b := by
  rw [globalFemLumpedBalakrishnanOp_def, Matrix.sum_apply]

/-- At $\kappa = 0$, `globalFemLumpedBalakrishnanOp` specializes to the literal Eq. (5)/(7)
expression $\sum_{l=-K^-}^{K^+} (c_I^{(l)} M^{\mathrm{lumped}} + c_L^{(l)} G)^{-1}$ with pure
gradient stiffness $G$. -/
theorem globalFemLumpedBalakrishnanOp_zero_eq {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty)
    (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e) (β k : ℝ) (K_minus K_plus : ℕ) :
    globalFemLumpedBalakrishnanOp G n hn 0 β k K_minus K_plus =
      ∑ l ∈ Finset.Icc (-(K_minus : ℤ)) (K_plus : ℤ),
        (femLumpedLinearMatrix G n hn (balakrishnanPaperCI β k l)
          (balakrishnanPaperCL β k l))⁻¹ := by
  simp [globalFemLumpedBalakrishnanOp_def]

private theorem edge_interior_interior_sum_eq {V BEdge : Type*} [Fintype BEdge]
    [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ)
    (hn : ∀ e, 1 ≤ n e) (M_edge : ∀ e' : BEdge, Fin (n e' + 1) → Fin (n e' + 1) → ℝ)
    (e : BEdge) (i j : Fin (n e - 1)) :
    (∑ e' : BEdge, ∑ j' : Fin (n e' + 1), ∑ l' : Fin (n e' + 1),
      (if edgeLocalToGlobal G n hn e' j' = Sum.inr ⟨e, i⟩ then (1 : ℝ) else 0) *
        (if edgeLocalToGlobal G n hn e' l' = Sum.inr ⟨e, j⟩ then 1 else 0) * M_edge e' j' l') =
      M_edge e ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ := by
  rw [Finset.sum_eq_single e]
  · rw [Finset.sum_eq_single (⟨i.1 + 1, by omega⟩ : Fin (n e + 1))]
    · rw [Finset.sum_eq_single (⟨j.1 + 1, by omega⟩ : Fin (n e + 1))]
      · simp [edgeLocalToGlobal_interior]
      · intro l' _ hl'
        have hne : edgeLocalToGlobal G n hn e l' ≠ Sum.inr ⟨e, j⟩ := fun h ↦ by
          obtain ⟨_, rfl⟩ := (edgeLocalToGlobal_eq_inr_iff G).mp h; exact hl' rfl
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j' _ hj'
      refine Finset.sum_eq_zero fun l' _ ↦ ?_
      have hne : edgeLocalToGlobal G n hn e j' ≠ Sum.inr ⟨e, i⟩ := fun h ↦ by
        obtain ⟨_, rfl⟩ := (edgeLocalToGlobal_eq_inr_iff G).mp h; exact hj' rfl
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro e' _ he'
    refine Finset.sum_eq_zero fun j' _ ↦ Finset.sum_eq_zero fun l' _ ↦ ?_
    have hne : edgeLocalToGlobal G n hn e' j' ≠ Sum.inr ⟨e, i⟩ := fun h ↦ by
      obtain ⟨rfl, _⟩ := (edgeLocalToGlobal_eq_inr_iff G).mp h; exact he' rfl
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ e) h

private theorem blockDiag'_globalInteriorBlock_consistent {V BEdge : Type*} [Fintype BEdge]
    [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ)
    (hn : ∀ e, 1 ≤ n e) (cI cL : ℝ) (e : BEdge) :
    Matrix.blockDiag' (globalInteriorBlock (femLinearMatrix G n hn cI cL)) e =
      edgeInteriorBlock (edgeLocalOperator G n e cI cL) := by
  ext i j
  rw [Matrix.blockDiag'_apply, globalInteriorBlock_apply, femLinearMatrix_def,
    Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    consistentMassMatrix_eq_sum, graphStiffnessMatrix_eq_sum,
    edge_interior_interior_sum_eq G n hn
      (fun e' ↦ edgeMassEntry (localMeshStep G n e') (n e')) e i j,
    edge_interior_interior_sum_eq G n hn
      (fun e' ↦ edgeStiffnessEntry (localMeshStep G n e') (n e')) e i j,
    edgeInteriorBlock_apply, edgeLocalOperator_apply]

private theorem blockDiag'_globalInteriorBlock_lumped {V BEdge : Type*} [Fintype V]
    [Fintype BEdge] [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty)
    (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e) (cI cL : ℝ) (e : BEdge) :
    Matrix.blockDiag' (globalInteriorBlock (femLumpedLinearMatrix G n hn cI cL)) e =
      edgeInteriorBlock (edgeLumpedLocalOperator G n e cI cL) := by
  ext i j
  rw [Matrix.blockDiag'_apply, globalInteriorBlock_apply, femLumpedLinearMatrix_def,
    Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    graphStiffnessMatrix_eq_sum,
    edge_interior_interior_sum_eq G n hn
      (fun e' ↦ edgeStiffnessEntry (localMeshStep G n e') (n e')) e i j,
    edgeInteriorBlock_apply, edgeLumpedLocalOperator_apply]
  congr 1
  by_cases hij : i = j
  · subst hij
    have hnen : (⟨i.1 + 1, by omega⟩ : Fin (n e + 1)).1 ≠ n e := by have := i.isLt; dsimp; omega
    simp [lumpedMassMatrix_apply_self_eq_sum_halfEdge,
      edgeLumpedMassMatrix_apply_self G n (hn e), hnen]
  · have hne : (Sum.inr ⟨e, i⟩ : GraphMeshNode V BEdge n) ≠ Sum.inr ⟨e, j⟩ := fun h ↦
      hij (eq_of_heq (Sigma.ext_iff.mp (Sum.inr.inj h)).2)
    have hij' : (⟨i.1 + 1, by omega⟩ : Fin (n e + 1)) ≠ ⟨j.1 + 1, by omega⟩ := fun h ↦
      hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    simp [lumpedMassMatrix_def, Matrix.diagonal_apply_ne _ hne,
      edgeLumpedMassMatrix_apply_of_ne G n e hij']

private theorem sum_edgeBoundary_eval {V BEdge : Type*} [DecidableEq V] [DecidableEq BEdge]
    (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e) (e : BEdge)
    (w : V) (f : Fin (n e + 1) → ℝ) :
    (∑ l : Fin (n e + 1),
      (if edgeLocalToGlobal G n hn e l = Sum.inl w then (1 : ℝ) else 0) * f l) =
      (if G.src e = w then f 0 else 0) +
        (if G.tgt e = w then f (Fin.last (n e)) else 0) := by
  have hne0 : n e ≠ 0 := Nat.ne_of_gt (hn e)
  have h0neL : (Fin.last (n e) : Fin (n e + 1)) ≠ 0 :=
    fun h ↦ hne0 (by simpa [Fin.ext_iff] using h)
  have hterm : ∀ l : Fin (n e + 1),
      (if edgeLocalToGlobal G n hn e l = Sum.inl w then (1 : ℝ) else 0) * f l =
      (if l = 0 then (if G.src e = w then f 0 else 0) else 0) +
      (if l = Fin.last (n e) then
        (if G.tgt e = w then f (Fin.last (n e)) else 0) else 0) := fun l ↦ by
    by_cases hl0 : l = 0
    · subst hl0; simp [edgeLocalToGlobal_zero, hne0]
    · by_cases hlL : l = Fin.last (n e)
      · subst hlL; simp [h0neL, edgeLocalToGlobal_last]
      · have hne : edgeLocalToGlobal G n hn e l ≠ Sum.inl w := by
          rw [ne_eq, edgeLocalToGlobal_eq_inl_iff]; simp [hl0, hlL]
        simp [hne, hl0, hlL]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem edge_interior_boundary_sum_eq {V BEdge : Type*} [Fintype BEdge]
    [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ)
    (hn : ∀ e, 1 ≤ n e) (M_edge : ∀ e' : BEdge, Fin (n e' + 1) → Fin (n e' + 1) → ℝ)
    (e : BEdge) (i : Fin (n e - 1)) (w : V) :
    (∑ e' : BEdge, ∑ j : Fin (n e' + 1), ∑ l : Fin (n e' + 1),
      (if edgeLocalToGlobal G n hn e' j = Sum.inr ⟨e, i⟩ then (1 : ℝ) else 0) *
        (if edgeLocalToGlobal G n hn e' l = Sum.inl w then 1 else 0) * M_edge e' j l) =
      (if G.src e = w then M_edge e ⟨i.1 + 1, by omega⟩ 0 else 0) +
        (if G.tgt e = w then M_edge e ⟨i.1 + 1, by omega⟩ (Fin.last (n e)) else 0) := by
  rw [Finset.sum_eq_single e]
  · let j0 : Fin (n e + 1) := ⟨i.1 + 1, by omega⟩
    rw [Finset.sum_eq_single j0]
    · simp only [j0, edgeLocalToGlobal_interior, ↓reduceIte, one_mul]
      exact sum_edgeBoundary_eval G n hn e w (M_edge e j0)
    · intro j' _ hj'
      refine Finset.sum_eq_zero fun l' _ ↦ ?_
      have hne : edgeLocalToGlobal G n hn e j' ≠ Sum.inr ⟨e, i⟩ := fun h ↦ by
        obtain ⟨_, rfl⟩ := (edgeLocalToGlobal_eq_inr_iff G).mp h; exact hj' rfl
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ j0) h
  · intro e' _ he'
    refine Finset.sum_eq_zero fun j' _ ↦ Finset.sum_eq_zero fun l' _ ↦ ?_
    have hne : edgeLocalToGlobal G n hn e' j' ≠ Sum.inr ⟨e, i⟩ := fun h ↦ by
      obtain ⟨rfl, _⟩ := (edgeLocalToGlobal_eq_inr_iff G).mp h; exact he' rfl
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ e) h

private theorem globalInteriorBoundaryBlock_consistent_mulVec_apply {V BEdge : Type*}
    [Fintype V] [Fintype BEdge] [DecidableEq V] [DecidableEq BEdge]
    (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e) (cI cL : ℝ)
    (uΓ : V → ℝ) (e : BEdge) (i : Fin (n e - 1)) :
    (globalInteriorBoundaryBlock (femLinearMatrix G n hn cI cL) *ᵥ uΓ) ⟨e, i⟩ =
      (edgeInteriorBoundaryBlock (edgeLocalOperator G n e cI cL) *ᵥ
        edgeBoundaryRestrict G e uΓ) i := by
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp_rw [globalInteriorBoundaryBlock_apply, femLinearMatrix_def, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, consistentMassMatrix_eq_sum, graphStiffnessMatrix_eq_sum]
  have hentry : ∀ w : V,
      (cI * ∑ e' : BEdge, ∑ j : Fin (n e' + 1), ∑ l : Fin (n e' + 1),
          (if edgeLocalToGlobal G n hn e' j = Sum.inr ⟨e, i⟩ then (1 : ℝ) else 0) *
            (if edgeLocalToGlobal G n hn e' l = Sum.inl w then 1 else 0) *
            edgeMassEntry (localMeshStep G n e') (n e') j l) +
        (cL * ∑ e' : BEdge, ∑ j : Fin (n e' + 1), ∑ l : Fin (n e' + 1),
          (if edgeLocalToGlobal G n hn e' j = Sum.inr ⟨e, i⟩ then (1 : ℝ) else 0) *
            (if edgeLocalToGlobal G n hn e' l = Sum.inl w then 1 else 0) *
            edgeStiffnessEntry (localMeshStep G n e') (n e') j l) =
      (if G.src e = w then
        edgeInteriorBoundaryBlock (edgeLocalOperator G n e cI cL) i 0 else 0) +
      (if G.tgt e = w then
        edgeInteriorBoundaryBlock (edgeLocalOperator G n e cI cL) i 1 else 0) := fun w ↦ by
    rw [edge_interior_boundary_sum_eq G n hn
        (fun e' ↦ edgeMassEntry (localMeshStep G n e') (n e')) e i w,
      edge_interior_boundary_sum_eq G n hn
        (fun e' ↦ edgeStiffnessEntry (localMeshStep G n e') (n e')) e i w]
    simp only [edgeInteriorBoundaryBlock_apply, edgeLocalOperator_apply,
      edgeBoundaryIdx_zero, edgeBoundaryIdx_one]
    split_ifs <;> ring
  simp_rw [hentry, add_mul, Finset.sum_add_distrib]
  have hs0 : (∑ w : V, if G.src e = w then
      edgeInteriorBoundaryBlock (edgeLocalOperator G n e cI cL) i 0 * uΓ w else 0) =
      edgeInteriorBoundaryBlock (edgeLocalOperator G n e cI cL) i 0 *
        edgeBoundaryRestrict G e uΓ 0 := by
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), edgeBoundaryRestrict_zero]
  have hs1 : (∑ w : V, if G.tgt e = w then
      edgeInteriorBoundaryBlock (edgeLocalOperator G n e cI cL) i 1 * uΓ w else 0) =
      edgeInteriorBoundaryBlock (edgeLocalOperator G n e cI cL) i 1 *
        edgeBoundaryRestrict G e uΓ 1 := by
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), edgeBoundaryRestrict_one]
  have hrew : ∀ w : V,
      ((if G.src e = w then
        edgeInteriorBoundaryBlock (edgeLocalOperator G n e cI cL) i 0 else 0) * uΓ w) =
      if G.src e = w then
        edgeInteriorBoundaryBlock (edgeLocalOperator G n e cI cL) i 0 * uΓ w else 0 :=
    fun w ↦ by split_ifs <;> ring
  have hrew' : ∀ w : V,
      ((if G.tgt e = w then
        edgeInteriorBoundaryBlock (edgeLocalOperator G n e cI cL) i 1 else 0) * uΓ w) =
      if G.tgt e = w then
        edgeInteriorBoundaryBlock (edgeLocalOperator G n e cI cL) i 1 * uΓ w else 0 :=
    fun w ↦ by split_ifs <;> ring
  simp_rw [hrew, hrew', hs0, hs1]

private theorem globalInteriorBoundaryBlock_lumped_mulVec_apply {V BEdge : Type*}
    [Fintype V] [Fintype BEdge] [DecidableEq V] [DecidableEq BEdge]
    (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e) (cI cL : ℝ)
    (uΓ : V → ℝ) (e : BEdge) (i : Fin (n e - 1)) :
    (globalInteriorBoundaryBlock (femLumpedLinearMatrix G n hn cI cL) *ᵥ uΓ) ⟨e, i⟩ =
      (edgeInteriorBoundaryBlock (edgeLumpedLocalOperator G n e cI cL) *ᵥ
        edgeBoundaryRestrict G e uΓ) i := by
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp_rw [globalInteriorBoundaryBlock_apply, femLumpedLinearMatrix_def, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, lumpedMassMatrix_def,
    Matrix.diagonal_apply_ne _ (by simp : (Sum.inr ⟨e, i⟩ : GraphMeshNode V BEdge n) ≠ Sum.inl _),
    mul_zero, zero_add, graphStiffnessMatrix_eq_sum]
  have hentry : ∀ w : V,
      (cL * ∑ e' : BEdge, ∑ j : Fin (n e' + 1), ∑ l : Fin (n e' + 1),
          (if edgeLocalToGlobal G n hn e' j = Sum.inr ⟨e, i⟩ then (1 : ℝ) else 0) *
            (if edgeLocalToGlobal G n hn e' l = Sum.inl w then 1 else 0) *
            edgeStiffnessEntry (localMeshStep G n e') (n e') j l) =
      (if G.src e = w then
        edgeInteriorBoundaryBlock (edgeLumpedLocalOperator G n e cI cL) i 0 else 0) +
      (if G.tgt e = w then
        edgeInteriorBoundaryBlock (edgeLumpedLocalOperator G n e cI cL) i 1 else 0) := fun w ↦ by
    rw [edge_interior_boundary_sum_eq G n hn
      (fun e' ↦ edgeStiffnessEntry (localMeshStep G n e') (n e')) e i w]
    have hne_b0 : (⟨i.1 + 1, by omega⟩ : Fin (n e + 1)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hne_b1 : (⟨i.1 + 1, by omega⟩ : Fin (n e + 1)) ≠ Fin.last (n e) := by
      intro h; have h1 : i.1 + 1 = n e := congrArg Fin.val h; have h2 := i.isLt; omega
    simp only [edgeInteriorBoundaryBlock_apply, edgeLumpedLocalOperator_apply,
      edgeBoundaryIdx_zero, edgeBoundaryIdx_one,
      edgeLumpedMassMatrix_apply_of_ne G n e hne_b0,
      edgeLumpedMassMatrix_apply_of_ne G n e hne_b1]
    split_ifs <;> ring
  simp_rw [hentry, add_mul, Finset.sum_add_distrib]
  have hs0 : (∑ w : V, if G.src e = w then
      edgeInteriorBoundaryBlock (edgeLumpedLocalOperator G n e cI cL) i 0 * uΓ w else 0) =
      edgeInteriorBoundaryBlock (edgeLumpedLocalOperator G n e cI cL) i 0 *
        edgeBoundaryRestrict G e uΓ 0 := by
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), edgeBoundaryRestrict_zero]
  have hs1 : (∑ w : V, if G.tgt e = w then
      edgeInteriorBoundaryBlock (edgeLumpedLocalOperator G n e cI cL) i 1 * uΓ w else 0) =
      edgeInteriorBoundaryBlock (edgeLumpedLocalOperator G n e cI cL) i 1 *
        edgeBoundaryRestrict G e uΓ 1 := by
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), edgeBoundaryRestrict_one]
  have hrew : ∀ w : V,
      ((if G.src e = w then
        edgeInteriorBoundaryBlock (edgeLumpedLocalOperator G n e cI cL) i 0 else 0) * uΓ w) =
      if G.src e = w then
        edgeInteriorBoundaryBlock (edgeLumpedLocalOperator G n e cI cL) i 0 * uΓ w else 0 :=
    fun w ↦ by split_ifs <;> ring
  have hrew' : ∀ w : V,
      ((if G.tgt e = w then
        edgeInteriorBoundaryBlock (edgeLumpedLocalOperator G n e cI cL) i 1 else 0) * uΓ w) =
      if G.tgt e = w then
        edgeInteriorBoundaryBlock (edgeLumpedLocalOperator G n e cI cL) i 1 * uΓ w else 0 :=
    fun w ↦ by split_ifs <;> ring
  simp_rw [hrew, hrew', hs0, hs1]

/-- **Single-step domain-decomposition algebraic equivalence (consistent mass)**: if $u_\Gamma$
solves $S u_\Gamma = g_\Gamma$ and each edge interior vector $u_I^{(e)}$ is recovered via
`recoverEdgeInteriorDisp` (Eq. (37)), then `assembleQuadratureStepVec uI uΓ` equals $A^{-1} W$. -/
theorem assembleQuadratureStepVec_consistent_eq_inv_mulVec {V BEdge : Type*} [Fintype V]
    [Fintype BEdge] [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty)
    (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e) (hinc : ∀ v : V, Nonempty (G.IncidHalfEdge v))
    {cI cL : ℝ} (hcI : 0 < cI) (hcL : 0 ≤ cL) (W : GraphMeshNode V BEdge n → ℝ)
    (uΓ : V → ℝ)
    (hS : globalSchurComplement (femLinearMatrix G n hn cI cL) *ᵥ uΓ =
      globalCondensedRhs (femLinearMatrix G n hn cI cL) W) :
    assembleQuadratureStepVec
        (fun e ↦ recoverEdgeInteriorDisp (edgeLocalOperator G n e cI cL)
          (fun i ↦ globalInteriorVec W ⟨e, i⟩) (edgeBoundaryRestrict G e uΓ)) uΓ =
      (femLinearMatrix G n hn cI cL)⁻¹ *ᵥ W := by
  let A := femLinearMatrix G n hn cI cL
  have hA : A.PosDef := posDef_femLinearMatrix G n hn hinc hcI hcL
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  let u := assembleQuadratureStepVec
    (fun e ↦ recoverEdgeInteriorDisp (edgeLocalOperator G n e cI cL)
      (fun i ↦ globalInteriorVec W ⟨e, i⟩) (edgeBoundaryRestrict G e uΓ)) uΓ
  have hAu : A *ᵥ u = W := by
    rw [globalSchur_solve_iff hA u W]
    refine ⟨hS, ?_⟩
    have hinv : (globalInteriorBlock A)⁻¹ =
        Matrix.blockDiagonal' fun e ↦ (edgeInteriorBlock (edgeLocalOperator G n e cI cL))⁻¹ := by
      rw [inv_globalInteriorBlock_eq_blockDiagonal' (posDef_globalInteriorBlock hA).isUnit
        (fun _ _ _ _ he ↦ globalInteriorBlock_femLinearMatrix_eq_zero_of_edge_ne G n hn cI cL
          he _ _)]
      refine congrArg Matrix.blockDiagonal' (funext fun e ↦ congrArg Inv.inv ?_)
      exact blockDiag'_globalInteriorBlock_consistent G n hn cI cL e
    ext ⟨e, i⟩
    rw [globalInteriorVec_assembleQuadratureStepVec]
    dsimp only
    rw [recoverEdgeInteriorDisp_consistent_eq_inv_mulVec G n (hn e) hcI hcL, hinv]
    conv_rhs => rw [Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]
    rw [Finset.sum_eq_single e]
    · rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.blockDiagonal'_apply_eq]
      congr 1
      dsimp only [u, A]
      simp only [Pi.sub_apply, edgeInternalRecoveryRhs_apply,
        globalBoundaryVec_assembleQuadratureStepVec,
        globalInteriorBoundaryBlock_consistent_mulVec_apply]
    · intro e' _ he'
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ he'.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ e) h
  calc u = 1 *ᵥ u := (Matrix.one_mulVec u).symm
    _ = (A⁻¹ * A) *ᵥ u := by rw [Matrix.nonsing_inv_mul _ hAdet]
    _ = A⁻¹ *ᵥ (A *ᵥ u) := (Matrix.mulVec_mulVec u A⁻¹ A).symm
    _ = A⁻¹ *ᵥ W := by rw [hAu]

/-- **Single-step domain-decomposition algebraic equivalence (lumped mass)**: if $u_\Gamma$ solves
$S_{\mathrm{lumped}} u_\Gamma = g_{\Gamma, \mathrm{lumped}}$ and each edge interior vector
$u_I^{(e)}$ is recovered via `recoverEdgeInteriorDisp`, then `assembleQuadratureStepVec uI uΓ`
equals $A_{\mathrm{lumped}}^{-1} W$. -/
theorem assembleQuadratureStepVec_lumped_eq_inv_mulVec {V BEdge : Type*} [Fintype V]
    [Fintype BEdge] [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty)
    (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e) (hinc : ∀ v : V, Nonempty (G.IncidHalfEdge v))
    {cI cL : ℝ} (hcI : 0 < cI) (hcL : 0 ≤ cL) (W : GraphMeshNode V BEdge n → ℝ)
    (uΓ : V → ℝ)
    (hS : globalSchurComplement (femLumpedLinearMatrix G n hn cI cL) *ᵥ uΓ =
      globalCondensedRhs (femLumpedLinearMatrix G n hn cI cL) W) :
    assembleQuadratureStepVec
        (fun e ↦ recoverEdgeInteriorDisp (edgeLumpedLocalOperator G n e cI cL)
          (fun i ↦ globalInteriorVec W ⟨e, i⟩) (edgeBoundaryRestrict G e uΓ)) uΓ =
      (femLumpedLinearMatrix G n hn cI cL)⁻¹ *ᵥ W := by
  let A := femLumpedLinearMatrix G n hn cI cL
  have hA : A.PosDef := posDef_femLumpedLinearMatrix G n hn hinc hcI hcL
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  let u := assembleQuadratureStepVec
    (fun e ↦ recoverEdgeInteriorDisp (edgeLumpedLocalOperator G n e cI cL)
      (fun i ↦ globalInteriorVec W ⟨e, i⟩) (edgeBoundaryRestrict G e uΓ)) uΓ
  have hAu : A *ᵥ u = W := by
    rw [globalSchur_solve_iff hA u W]
    refine ⟨hS, ?_⟩
    have hinv : (globalInteriorBlock A)⁻¹ =
        Matrix.blockDiagonal' fun e ↦
          (edgeInteriorBlock (edgeLumpedLocalOperator G n e cI cL))⁻¹ := by
      rw [inv_globalInteriorBlock_eq_blockDiagonal' (posDef_globalInteriorBlock hA).isUnit
        (fun _ _ _ _ he ↦ globalInteriorBlock_femLumpedLinearMatrix_eq_zero_of_edge_ne G n hn
          cI cL he _ _)]
      refine congrArg Matrix.blockDiagonal' (funext fun e ↦ congrArg Inv.inv ?_)
      exact blockDiag'_globalInteriorBlock_lumped G n hn cI cL e
    ext ⟨e, i⟩
    rw [globalInteriorVec_assembleQuadratureStepVec]
    dsimp only
    rw [recoverEdgeInteriorDisp_lumped_eq_inv_mulVec G n (hn e) hcI hcL, hinv]
    conv_rhs => rw [Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]
    rw [Finset.sum_eq_single e]
    · rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.blockDiagonal'_apply_eq]
      congr 1
      dsimp only [u, A]
      simp only [Pi.sub_apply, edgeInternalRecoveryRhs_apply,
        globalBoundaryVec_assembleQuadratureStepVec,
        globalInteriorBoundaryBlock_lumped_mulVec_apply]
    · intro e' _ he'
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ he'.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ e) h
  calc u = 1 *ᵥ u := (Matrix.one_mulVec u).symm
    _ = (A⁻¹ * A) *ᵥ u := by rw [Matrix.nonsing_inv_mul _ hAdet]
    _ = A⁻¹ *ᵥ (A *ᵥ u) := (Matrix.mulVec_mulVec u A⁻¹ A).symm
    _ = A⁻¹ *ᵥ W := by rw [hAu]

/-- **End-to-end algebraic equivalence (consistent mass)** (Sections 3.3–3.5, lines 398–423):
when $u_\Gamma^{(l)}$ solves $S^{(l)} u_\Gamma^{(l)} = g_\Gamma^{(l)}$ for each quadrature step
$l \in [-K^-, K^+]$ and $u_I^{(l, e)}$ is recovered via `recoverEdgeInteriorDisp`, the
assembled domain-decomposition quadrature sum equals `globalFemBalakrishnanOp *ᵥ W`. -/
theorem ddBalakrishnanApproxVec_consistent_eq_globalFem {V BEdge : Type*} [Fintype V]
    [Fintype BEdge] [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty)
    (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e) (hinc : ∀ v : V, Nonempty (G.IncidHalfEdge v))
    (κ : ℝ) {β k : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hk : 0 < k) (K_minus K_plus : ℕ)
    (W : GraphMeshNode V BEdge n → ℝ) (uΓ : ℤ → V → ℝ)
    (hS : ∀ l ∈ Finset.Icc (-(K_minus : ℤ)) (K_plus : ℤ),
      globalSchurComplement
          (femLinearMatrix G n hn (balakrishnanMaternCI κ β k l)
            (balakrishnanPaperCL β k l)) *ᵥ uΓ l =
      globalCondensedRhs
        (femLinearMatrix G n hn (balakrishnanMaternCI κ β k l) (balakrishnanPaperCL β k l)) W) :
    ddBalakrishnanApproxVec K_minus K_plus
        (fun l ↦ assembleQuadratureStepVec
          (fun e ↦ recoverEdgeInteriorDisp
            (edgeLocalOperator G n e (balakrishnanMaternCI κ β k l)
              (balakrishnanPaperCL β k l))
            (fun i ↦ globalInteriorVec W ⟨e, i⟩) (edgeBoundaryRestrict G e (uΓ l)))
          (uΓ l)) =
      globalFemBalakrishnanOp G n hn κ β k K_minus K_plus *ᵥ W := by
  rw [ddBalakrishnanApproxVec_def, globalFemBalakrishnanOp_def, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  exact assembleQuadratureStepVec_consistent_eq_inv_mulVec G n hn hinc
    (balakrishnanMaternCI_pos κ hβ0 hβ1 hk l) (balakrishnanPaperCL_pos hβ0 hβ1 hk l).le
    W (uΓ l) (hS l hl)

/-- **End-to-end algebraic equivalence (lumped mass)** (Sections 3.3–3.5, lines 398–423):
when $u_\Gamma^{(l)}$ solves $S_{\mathrm{lumped}}^{(l)} u_\Gamma^{(l)} =
g_{\Gamma,\mathrm{lumped}}^{(l)}$ for each $l \in [-K^-, K^+]$ and $u_I^{(l, e)}$ is
recovered via `recoverEdgeInteriorDisp`, the assembled domain-decomposition quadrature sum equals
`globalFemLumpedBalakrishnanOp *ᵥ W`. -/
theorem ddBalakrishnanApproxVec_lumped_eq_globalFem {V BEdge : Type*} [Fintype V]
    [Fintype BEdge] [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty)
    (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e) (hinc : ∀ v : V, Nonempty (G.IncidHalfEdge v))
    (κ : ℝ) {β k : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hk : 0 < k) (K_minus K_plus : ℕ)
    (W : GraphMeshNode V BEdge n → ℝ) (uΓ : ℤ → V → ℝ)
    (hS : ∀ l ∈ Finset.Icc (-(K_minus : ℤ)) (K_plus : ℤ),
      globalSchurComplement
          (femLumpedLinearMatrix G n hn (balakrishnanMaternCI κ β k l)
            (balakrishnanPaperCL β k l)) *ᵥ uΓ l =
      globalCondensedRhs
        (femLumpedLinearMatrix G n hn (balakrishnanMaternCI κ β k l)
          (balakrishnanPaperCL β k l)) W) :
    ddBalakrishnanApproxVec K_minus K_plus
        (fun l ↦ assembleQuadratureStepVec
          (fun e ↦ recoverEdgeInteriorDisp
            (edgeLumpedLocalOperator G n e (balakrishnanMaternCI κ β k l)
              (balakrishnanPaperCL β k l))
            (fun i ↦ globalInteriorVec W ⟨e, i⟩) (edgeBoundaryRestrict G e (uΓ l)))
          (uΓ l)) =
      globalFemLumpedBalakrishnanOp G n hn κ β k K_minus K_plus *ᵥ W := by
  rw [ddBalakrishnanApproxVec_def, globalFemLumpedBalakrishnanOp_def, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  exact assembleQuadratureStepVec_lumped_eq_inv_mulVec G n hn hinc
    (balakrishnanMaternCI_pos κ hβ0 hβ1 hk l) (balakrishnanPaperCL_pos hβ0 hβ1 hk l).le
    W (uΓ l) (hS l hl)

/-- **Full PCG-coupled domain-decomposition equivalence (consistent mass)**: running
`k_pcg ≥ Fintype.card V` iterations of Neumann–Neumann PCG (`preconditionedSchurCgIterate`) for
each quadrature step $l \in [-K^-, K^+]$ and recovering interior edge nodes via
`recoverEdgeInteriorDisp` reproduces `globalFemBalakrishnanOp *ᵥ W` identically. -/
theorem ddBalakrishnanApproxVec_consistent_pcg_eq_globalFem {V BEdge : Type*} [Fintype V]
    [Fintype BEdge] [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty)
    (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e) (hinc : ∀ v : V, Nonempty (G.IncidHalfEdge v))
    (κ : ℝ) {β k : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hk : 0 < k) (K_minus K_plus : ℕ)
    (W : GraphMeshNode V BEdge n → ℝ) (u₀ : ℤ → EuclideanSpace ℝ V)
    {k_pcg : ℕ} (hk_pcg : Fintype.card V ≤ k_pcg) :
    let uΓ : ℤ → V → ℝ := fun l ↦
      let cI := balakrishnanMaternCI κ β k l
      let cL := balakrishnanPaperCL β k l
      let A := femLinearMatrix G n hn cI cL
      let Minv := neumannNeumannPreconditionerInv G n (fun e ↦ edgeLocalOperator G n e cI cL)
      let S := globalSchurComplement A
      let g := WithLp.toLp 2 (globalCondensedRhs A W)
      WithLp.ofLp (preconditionedSchurCgIterate Minv S g (u₀ l) k_pcg)
    ddBalakrishnanApproxVec K_minus K_plus
        (fun l ↦ assembleQuadratureStepVec
          (fun e ↦ recoverEdgeInteriorDisp
            (edgeLocalOperator G n e (balakrishnanMaternCI κ β k l) (balakrishnanPaperCL β k l))
            (fun i ↦ globalInteriorVec W ⟨e, i⟩) (edgeBoundaryRestrict G e (uΓ l)))
          (uΓ l)) =
      globalFemBalakrishnanOp G n hn κ β k K_minus K_plus *ᵥ W := by
  intro uΓ
  refine ddBalakrishnanApproxVec_consistent_eq_globalFem G n hn hinc κ hβ0 hβ1 hk K_minus K_plus
    W uΓ fun l _ ↦ ?_
  have hcI : 0 < balakrishnanMaternCI κ β k l := balakrishnanMaternCI_pos κ hβ0 hβ1 hk l
  have hcL : 0 ≤ balakrishnanPaperCL β k l := (balakrishnanPaperCL_pos hβ0 hβ1 hk l).le
  have hMinv :
      (neumannNeumannPreconditionerInv G n
        (fun e ↦ edgeLocalOperator G n e (balakrishnanMaternCI κ β k l)
          (balakrishnanPaperCL β k l))).PosDef :=
    posDef_neumannNeumannPreconditionerInv_consistent G n hn hinc hcI hcL
  have hS :
      (globalSchurComplement
        (femLinearMatrix G n hn (balakrishnanMaternCI κ β k l)
          (balakrishnanPaperCL β k l))).PosDef :=
    posDef_globalSchurComplement_femLinearMatrix G n hn hinc hcI hcL
  have hSdet :
      IsUnit (globalSchurComplement
        (femLinearMatrix G n hn (balakrishnanMaternCI κ β k l)
          (balakrishnanPaperCL β k l))).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit
  have huΓ : uΓ l =
      (globalSchurComplement
        (femLinearMatrix G n hn (balakrishnanMaternCI κ β k l)
          (balakrishnanPaperCL β k l)))⁻¹ *ᵥ
      globalCondensedRhs
        (femLinearMatrix G n hn (balakrishnanMaternCI κ β k l) (balakrishnanPaperCL β k l)) W :=
    preconditionedSchur_cgIterate_eq_inv_mulVec_of_card_le hMinv hS _ (u₀ l) hk_pcg
  rw [huΓ, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hSdet, Matrix.one_mulVec]

/-- **Full PCG-coupled domain-decomposition equivalence (lumped mass)**: running
`k_pcg ≥ Fintype.card V` iterations of Neumann–Neumann PCG (`preconditionedSchurCgIterate`) for
each quadrature step $l \in [-K^-, K^+]$ and recovering interior edge nodes via
`recoverEdgeInteriorDisp` reproduces `globalFemLumpedBalakrishnanOp *ᵥ W` identically. -/
theorem ddBalakrishnanApproxVec_lumped_pcg_eq_globalFem {V BEdge : Type*} [Fintype V]
    [Fintype BEdge] [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty)
    (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e) (hinc : ∀ v : V, Nonempty (G.IncidHalfEdge v))
    (κ : ℝ) {β k : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hk : 0 < k) (K_minus K_plus : ℕ)
    (W : GraphMeshNode V BEdge n → ℝ) (u₀ : ℤ → EuclideanSpace ℝ V)
    {k_pcg : ℕ} (hk_pcg : Fintype.card V ≤ k_pcg) :
    let uΓ : ℤ → V → ℝ := fun l ↦
      let cI := balakrishnanMaternCI κ β k l
      let cL := balakrishnanPaperCL β k l
      let A := femLumpedLinearMatrix G n hn cI cL
      let Minv :=
        neumannNeumannPreconditionerInv G n (fun e ↦ edgeLumpedLocalOperator G n e cI cL)
      let S := globalSchurComplement A
      let g := WithLp.toLp 2 (globalCondensedRhs A W)
      WithLp.ofLp (preconditionedSchurCgIterate Minv S g (u₀ l) k_pcg)
    ddBalakrishnanApproxVec K_minus K_plus
        (fun l ↦ assembleQuadratureStepVec
          (fun e ↦ recoverEdgeInteriorDisp
            (edgeLumpedLocalOperator G n e (balakrishnanMaternCI κ β k l)
              (balakrishnanPaperCL β k l))
            (fun i ↦ globalInteriorVec W ⟨e, i⟩) (edgeBoundaryRestrict G e (uΓ l)))
          (uΓ l)) =
      globalFemLumpedBalakrishnanOp G n hn κ β k K_minus K_plus *ᵥ W := by
  intro uΓ
  refine ddBalakrishnanApproxVec_lumped_eq_globalFem G n hn hinc κ hβ0 hβ1 hk K_minus K_plus
    W uΓ fun l _ ↦ ?_
  have hcI : 0 < balakrishnanMaternCI κ β k l := balakrishnanMaternCI_pos κ hβ0 hβ1 hk l
  have hcL : 0 ≤ balakrishnanPaperCL β k l := (balakrishnanPaperCL_pos hβ0 hβ1 hk l).le
  have hMinv :
      (neumannNeumannPreconditionerInv G n
        (fun e ↦ edgeLumpedLocalOperator G n e (balakrishnanMaternCI κ β k l)
          (balakrishnanPaperCL β k l))).PosDef :=
    posDef_neumannNeumannPreconditionerInv_lumped G n hn hinc hcI hcL
  have hS :
      (globalSchurComplement
        (femLumpedLinearMatrix G n hn (balakrishnanMaternCI κ β k l)
          (balakrishnanPaperCL β k l))).PosDef :=
    posDef_globalSchurComplement_femLumpedLinearMatrix G n hn hinc hcI hcL
  have hSdet :
      IsUnit (globalSchurComplement
        (femLumpedLinearMatrix G n hn (balakrishnanMaternCI κ β k l)
          (balakrishnanPaperCL β k l))).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit
  have huΓ : uΓ l =
      (globalSchurComplement
        (femLumpedLinearMatrix G n hn (balakrishnanMaternCI κ β k l)
          (balakrishnanPaperCL β k l)))⁻¹ *ᵥ
      globalCondensedRhs
        (femLumpedLinearMatrix G n hn (balakrishnanMaternCI κ β k l)
          (balakrishnanPaperCL β k l)) W :=
    preconditionedSchur_cgIterate_eq_inv_mulVec_of_card_le hMinv hS _ (u₀ l) hk_pcg
  rw [huΓ, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hSdet, Matrix.one_mulVec]

end GlobalAssemblyAndEquivalence

/-! ### 3. Discrete White-Noise Pushforward Laws (Eq. (5), Eq. (7)) -/

section DiscreteGaussianLaws

/-- **Consistent-mass FEM–Balakrishnan Gaussian law**: pushing forward standard Gaussian white
noise $\mathcal{N}(0, I_N)$ by $B_\kappa^{(K^-, K^+)} R$ yields the centered multivariate Gaussian
$\mathcal{N}(0, B_\kappa^{(K^-, K^+)} M (B_\kappa^{(K^-, K^+)})^T)$. -/
theorem consistentFemBalakrishnanLaw {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty)
    (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e) (hinc : ∀ v : V, Nonempty (G.IncidHalfEdge v))
    (κ β k : ℝ) (K_minus K_plus : ℕ) :
    let N := Fintype.card (GraphMeshNode V BEdge n)
    let B := (globalFemBalakrishnanOp G n hn κ β k K_minus K_plus).submatrix
      (graphMeshNodeEquivFin n) (graphMeshNodeEquivFin n)
    let R := (consistentMassCholesky G n hn hinc).1
    let M := consistentMassFinMatrix G n hn
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) (1 : Matrix (Fin N) (Fin N) ℝ)).map
        (fun z ↦ Matrix.toEuclideanLin (B * R) z) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) (B * M * Bᵀ) := by
  intro N B R M
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin N)) (Matrix.PosSemidef.one (n := Fin N) (R := ℝ)) (B * R) 0
  have hmul : (B * R) * (1 : Matrix (Fin N) (Fin N) ℝ) * (B * R)ᵀ = B * M * Bᵀ := by
    rw [Matrix.mul_one, Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc B R,
      consistentMassCholesky_mul_transpose G n hn hinc]
  simpa only [map_zero, add_zero, hmul] using hmap

/-- **Lumped-mass FEM–Balakrishnan Gaussian law**: pushing forward standard Gaussian white noise
$\mathcal{N}(0, I_N)$ by $B_{\kappa,\mathrm{lumped}}^{(K^-, K^+)} D$ yields the centered
multivariate Gaussian $\mathcal{N}(0, B_{\kappa,\mathrm{lumped}}^{(K^-, K^+)} M^{\mathrm{lumped}}
(B_{\kappa,\mathrm{lumped}}^{(K^-, K^+)})^T)$ with zero Cholesky fill-in. -/
theorem lumpedFemBalakrishnanLaw {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty)
    (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e) (κ β k : ℝ) (K_minus K_plus : ℕ) :
    let N := GraphMeshNode V BEdge n
    let B := globalFemLumpedBalakrishnanOp G n hn κ β k K_minus K_plus
    let D := lumpedMassSqrtDiag G n hn
    let M := lumpedMassMatrix G n hn
    (multivariateGaussian (0 : EuclideanSpace ℝ N) (1 : Matrix N N ℝ)).map
        (fun z ↦ Matrix.toEuclideanLin (B * D) z) =
      multivariateGaussian (0 : EuclideanSpace ℝ N) (B * M * Bᵀ) := by
  intro N B D M
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ N) (Matrix.PosSemidef.one (n := N) (R := ℝ)) (B * D) 0
  have hmul : (B * D) * (1 : Matrix N N ℝ) * (B * D)ᵀ = B * M * Bᵀ := by
    rw [Matrix.mul_one, Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc B D,
      lumpedMassSqrtDiag_mul_transpose G n hn]
  simpa only [map_zero, add_zero, hmul] using hmap

end DiscreteGaussianLaws

/-! ### 4. Section 4: Theoretical Convergence Rates, Quadrature Scaling & Overkill Error -/

section ConvergenceRatesAndOverkill

/-- Theoretical strong convergence rate $r_{\mathrm{strong}}(\beta) = 2\beta - \frac{1}{2}$ from
Section 4.1 (line 432). -/
@[expose, nolint defsWithUnderscore] def theoreticalStrongRate (β : ℝ) : ℝ :=
  2 * β - 1 / 2

/-- Definitional unfolding of `theoreticalStrongRate`. -/
theorem theoreticalStrongRate_def (β : ℝ) :
    theoreticalStrongRate β = 2 * β - 1 / 2 := rfl

/-- Evaluation formula for `theoreticalStrongRate`. -/
@[simp, grind =]
theorem theoreticalStrongRate_apply (β : ℝ) :
    theoreticalStrongRate β = 2 * β - 1 / 2 := rfl

/-- Theoretical covariance convergence rate
$r_{\mathrm{cov}}(\beta) = \min\left(4\beta - \frac{1}{2}, 2\right)$ from Section 4.2 (line 436).
-/
@[expose, nolint defsWithUnderscore] def theoreticalCovarianceRate (β : ℝ) : ℝ :=
  min (4 * β - 1 / 2) 2

/-- Definitional unfolding of `theoreticalCovarianceRate`. -/
theorem theoreticalCovarianceRate_def (β : ℝ) :
    theoreticalCovarianceRate β = min (4 * β - 1 / 2) 2 := rfl

/-- Evaluation formula for `theoreticalCovarianceRate`. -/
@[simp, grind =]
theorem theoreticalCovarianceRate_apply (β : ℝ) :
    theoreticalCovarianceRate β = min (4 * β - 1 / 2) 2 := rfl

/-- Strict positivity of `theoreticalStrongRate β` for all $\beta \in (1/4, 1)$. -/
theorem theoreticalStrongRate_pos {β : ℝ} (hβ0 : 1 / 4 < β) (_hβ1 : β < 1) :
    0 < theoreticalStrongRate β := by
  rw [theoreticalStrongRate_def]
  linarith

/-- Strict positivity of `theoreticalCovarianceRate β` for all $\beta \in (1/4, 1)$. -/
theorem theoreticalCovarianceRate_pos {β : ℝ} (hβ0 : 1 / 4 < β) (hβ1 : β < 1) :
    0 < theoreticalCovarianceRate β := by
  rw [theoreticalCovarianceRate_def, lt_min_iff]
  constructor <;> linarith

/-- **Table 1 exact theoretical benchmark rates** (Table 1, lines 546–550) for
$\beta \in \{3/8, 4/8, 5/8, 6/8, 7/8\}$. -/
theorem benchmark_convergence_rates_table1 :
    (theoreticalStrongRate (3 / 8) = 1 / 4 ∧ theoreticalCovarianceRate (3 / 8) = 1) ∧
    (theoreticalStrongRate (4 / 8) = 1 / 2 ∧ theoreticalCovarianceRate (4 / 8) = 3 / 2) ∧
    (theoreticalStrongRate (5 / 8) = 3 / 4 ∧ theoreticalCovarianceRate (5 / 8) = 2) ∧
    (theoreticalStrongRate (6 / 8) = 1 ∧ theoreticalCovarianceRate (6 / 8) = 2) ∧
    (theoreticalStrongRate (7 / 8) = 5 / 4 ∧ theoreticalCovarianceRate (7 / 8) = 2) := by
  simp only [theoreticalStrongRate_def, theoreticalCovarianceRate_def]
  norm_num

/-- Section 4.1 quadrature step size $k(h, \beta) = \frac{-1}{\beta \ln h}$ (line 433). -/
@[expose, nolint defsWithUnderscore] def section4QuadratureStep (h β : ℝ) : ℝ :=
  -1 / (β * Real.log h)

/-- Definitional unfolding of `section4QuadratureStep`. -/
theorem section4QuadratureStep_def (h β : ℝ) :
    section4QuadratureStep h β = -1 / (β * Real.log h) := rfl

/-- Evaluation formula for `section4QuadratureStep`. -/
@[simp, grind =]
theorem section4QuadratureStep_apply (h β : ℝ) :
    section4QuadratureStep h β = -1 / (β * Real.log h) := rfl

/-- Section 4.1 lower truncation count $K^-(k, \beta) = \lceil \pi^2 / (4 k^2 \beta) \rceil$
(line 433). -/
@[expose, nolint defsWithUnderscore] def section4KMinus (k β : ℝ) : ℕ :=
  ⌈Real.pi ^ 2 / (4 * k ^ 2 * β)⌉₊

/-- Definitional unfolding of `section4KMinus`. -/
theorem section4KMinus_def (k β : ℝ) :
    section4KMinus k β = ⌈Real.pi ^ 2 / (4 * k ^ 2 * β)⌉₊ := rfl

/-- Evaluation formula for `section4KMinus`. -/
@[simp, grind =]
theorem section4KMinus_apply (k β : ℝ) :
    section4KMinus k β = ⌈Real.pi ^ 2 / (4 * k ^ 2 * β)⌉₊ := rfl

/-- Section 4.1 upper truncation count
$K^+(k, \beta) = \lceil \pi^2 / (4 k^2 (1 - \beta)) \rceil$ (line 433). -/
@[expose, nolint defsWithUnderscore] def section4KPlus (k β : ℝ) : ℕ :=
  ⌈Real.pi ^ 2 / (4 * k ^ 2 * (1 - β))⌉₊

/-- Definitional unfolding of `section4KPlus`. -/
theorem section4KPlus_def (k β : ℝ) :
    section4KPlus k β = ⌈Real.pi ^ 2 / (4 * k ^ 2 * (1 - β))⌉₊ := rfl

/-- Evaluation formula for `section4KPlus`. -/
@[simp, grind =]
theorem section4KPlus_apply (k β : ℝ) :
    section4KPlus k β = ⌈Real.pi ^ 2 / (4 * k ^ 2 * (1 - β))⌉₊ := rfl

/-- Strict positivity of `section4QuadratureStep h β` whenever $0 < h < 1$ and $0 < \beta$. -/
theorem section4QuadratureStep_pos {h β : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (hβ : 0 < β) :
    0 < section4QuadratureStep h β := by
  have hlog : Real.log h < 0 := Real.log_neg hh0 hh1
  have hden : β * Real.log h < 0 := mul_neg_of_pos_of_neg hβ hlog
  rw [section4QuadratureStep_def, neg_div]
  exact neg_pos.mpr (div_neg_of_pos_of_neg zero_lt_one hden)

/-- **Algebraic quadrature decay rate identity**: choosing $k = \frac{-1}{\beta \ln h}$ turns
the exponential Balakrishnan quadrature error factor $\exp(-\pi^2 / (2 k))$ into the algebraic
mesh-step power $h^{\pi^2 \beta / 2}$. -/
theorem exp_neg_pi_sq_div_two_mul_section4QuadratureStep {h β : ℝ}
    (hh0 : 0 < h) (hh1 : h < 1) (hβ : 0 < β) :
    Real.exp (-Real.pi ^ 2 / (2 * section4QuadratureStep h β)) =
      h ^ (Real.pi ^ 2 * β / 2) := by
  have hlog_ne : Real.log h ≠ 0 := (Real.log_neg hh0 hh1).ne
  have hβ_ne : β ≠ 0 := hβ.ne'
  rw [section4QuadratureStep_def, Real.rpow_def_of_pos hh0]
  congr 1
  field_simp [hlog_ne, hβ_ne]

/-- **Quadrature exponent dominance**: for every $\beta \in (1/4, 1)$, the quadrature convergence
exponent $\frac{\pi^2 \beta}{2}$ strictly exceeds both the strong FEM convergence rate
$2\beta - \frac{1}{2}$ and the covariance FEM convergence rate $\min(4\beta - \frac{1}{2}, 2)$,
ensuring that quadrature error is asymptotically negligible relative to spatial FEM error. -/
theorem section4Quadrature_exponent_gt_fem_rates {β : ℝ} (hβ0 : 1 / 4 < β) (hβ1 : β < 1) :
    max (theoreticalStrongRate β) (theoreticalCovarianceRate β) < Real.pi ^ 2 * β / 2 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_sq : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hβ_pos : 0 < β := by linarith
  have hdom : (9 : ℝ) * β / 2 < Real.pi ^ 2 * β / 2 := by nlinarith
  rw [max_lt_iff, theoreticalStrongRate_def, theoreticalCovarianceRate_def, min_lt_iff]
  exact ⟨by linarith, Or.inl (by linarith)⟩

/-- **Overkill $L^2(\Gamma)$ mass quadratic form identity** (Section 4.1, line 433):
$(u_{\mathrm{ok}} - u_{\mathrm{coarse}})^T M_{\mathrm{ok}} (u_{\mathrm{ok}} - u_{\mathrm{coarse}})
= \|\sum_a (u_{\mathrm{ok}, a} - u_{\mathrm{coarse}, a}) \phi_a^{\mathrm{ok}}\|_{L^2(\Gamma)}^2$.
-/
theorem overkillMassQuadForm_eq_norm_sq {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty)
    (n_ok : BEdge → ℕ) (hn_ok : ∀ e, 1 ≤ n_ok e)
    (u_ok u_coarse : GraphMeshNode V BEdge n_ok → ℝ) :
    dotProduct (u_ok - u_coarse)
        (consistentMassMatrix G n_ok hn_ok *ᵥ (u_ok - u_coarse)) =
      ‖FormDomain.toL2
          (∑ a : GraphMeshNode V BEdge n_ok,
            (u_ok a - u_coarse a) • globalHatForm G n_ok hn_ok a)‖ ^ 2 := by
  rw [consistentMassMatrix_def, Matrix.dotProduct_mulVec_gramMass_self]
  rfl

end ConvergenceRatesAndOverkill

/-! ### 5. Concrete Joint Intended-Domain Non-Vacuity Witness (`path2MetricGraph`) -/

section ConcreteWitness

/-- Concrete two-edge path metric graph on three vertices `0, 1, 2`: edge `0` connects `0` to `1`
with length `1`, and edge `1` connects `1` to `2` with length `2`. -/
@[expose, nolint defsWithUnderscore] def path2MetricGraph : MetricGraph (Fin 3) (Fin 2) Empty :=
  MetricGraph.ofEdgeLen ![0, 1] ![1, 2] ![1, 2]
    (fun e ↦ by fin_cases e <;> norm_num) Empty.elim

/-- Definitional unfolding of `path2MetricGraph`. -/
theorem path2MetricGraph_def :
    path2MetricGraph = MetricGraph.ofEdgeLen ![0, 1] ![1, 2] ![1, 2]
      (fun e ↦ by fin_cases e <;> norm_num) Empty.elim := rfl

/-- Source vertex map of `path2MetricGraph`. -/
@[simp, grind =]
theorem path2MetricGraph_src (e : Fin 2) :
    path2MetricGraph.src e = (![0, 1] : Fin 2 → Fin 3) e := rfl

/-- Target vertex map of `path2MetricGraph`. -/
@[simp, grind =]
theorem path2MetricGraph_tgt (e : Fin 2) :
    path2MetricGraph.tgt e = (![1, 2] : Fin 2 → Fin 3) e := rfl

/-- Edge lengths of `path2MetricGraph`. -/
@[simp, grind =]
theorem path2MetricGraph_edgeLen (e : Fin 2) :
    path2MetricGraph.edgeLen e = (![1, 2] : Fin 2 → ℝ) e := rfl

/-- Every edge of `path2MetricGraph` has distinct endpoints (no self-loops). -/
theorem path2MetricGraph_src_ne_tgt (e : Fin 2) :
    path2MetricGraph.src e ≠ path2MetricGraph.tgt e := by
  fin_cases e <;> decide

/-- Every vertex of `path2MetricGraph` has at least one incident half-edge. -/
theorem path2MetricGraph_incidHalfEdge_nonempty (v : Fin 3) :
    Nonempty (path2MetricGraph.IncidHalfEdge v) := by
  fin_cases v
  · exact ⟨.outEdge 0 rfl⟩
  · exact ⟨.inEdge 0 rfl⟩
  · exact ⟨.inEdge 1 rfl⟩

/-- The middle vertex `1` of `path2MetricGraph` has half-edge degree `2`. -/
theorem path2MetricGraph_vertexHalfEdgeDegree_one :
    vertexHalfEdgeDegree path2MetricGraph 1 = 2 := by
  rw [vertexHalfEdgeDegree_def, Fintype.card_congr (path2MetricGraph.incidHalfEdgeEquivSum 1)]
  simp only [Fintype.card_sum]
  have h1 : Fintype.card { e : Fin 2 // path2MetricGraph.src e = 1 } = 1 := by decide
  have h2 : Fintype.card { e : Fin 2 // path2MetricGraph.tgt e = 1 } = 1 := by decide
  have h3 : Fintype.card { r : Empty // path2MetricGraph.rayOrigin r = 1 } = 0 := by decide
  omega

/-- Under uniform subdivision `n _ := 3` (2 interior nodes per edge), `path2MetricGraph` has
`7 = 3 + 2 + 2` global FEM mesh nodes. -/
theorem path2MetricGraph_card_graphMeshNode :
    Fintype.card (GraphMeshNode (Fin 3) (Fin 2) (fun _ ↦ 3)) = 7 := by
  rw [card_graphMeshNode _ (fun _ ↦ by norm_num)]
  decide

/-- **Eq. (5) omission counterexample on `path2MetricGraph`**: for $\kappa = 1$, $\beta = 3 / 8$,
$k = 1 / 2$, $l = 0$, the literal Eq. (5) matrix `femLinearMatrix G n hn cI cL` (using pure
gradient stiffness $G$ without $+\kappa^2 c_L M$) strictly disagrees with the Galerkin matrix of
`weightedMaternForm G 1 cI cL` at vertex `0`. -/
theorem femLinearMatrix_ne_galerkin_weightedMaternForm_path2 :
    let G := path2MetricGraph
    let n : Fin 2 → ℕ := fun _ ↦ 3
    let hn : ∀ e, 1 ≤ n e := fun _ ↦ by norm_num
    let cI := balakrishnanPaperCI (3 / 8) (1 / 2) 0
    let cL := balakrishnanPaperCL (3 / 8) (1 / 2) 0
    femLinearMatrix G n hn cI cL (Sum.inl 0) (Sum.inl 0) ≠
      weightedMaternForm G 1 cI cL
        (globalHatForm G n hn (Sum.inl 0)) (globalHatForm G n hn (Sum.inl 0)) := by
  intro G n hn cI cL h
  rw [galerkinMatrix_weightedMaternForm, femLinearMatrix_def, femLinearMatrix_def] at h
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_pow, one_mul, add_mul] at h
  have hcL : 0 < cL := balakrishnanPaperCL_pos (by norm_num) (by norm_num) (by norm_num) 0
  have hn2 : ∀ e, 2 ≤ n e := fun _ ↦ by norm_num
  have hM : 0 < consistentMassMatrix G n hn (Sum.inl 0) (Sum.inl 0) := by
    rw [consistentMassMatrix_vertex_self_filter G n hn path2MetricGraph_src_ne_tgt hn2 0]
    refine Finset.sum_pos' (fun e _ ↦ div_nonneg (localMeshStep_pos G (hn e)).le (by norm_num))
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, Or.inl rfl⟩,
        div_pos (localMeshStep_pos G (hn 0)) (by norm_num)⟩
  have hmul : cL * consistentMassMatrix G n hn (Sum.inl 0) (Sum.inl 0) = 0 := by linarith
  exact (mul_pos hcL hM).ne' hmul

/-- **Concrete joint intended-domain non-vacuity witness**: on `path2MetricGraph` (3 vertices,
2 edges of lengths `1` and `2`, no self-loops, interior vertex `1` of degree `2`, uniform
subdivision `n _ := 3` with 7 global FEM mesh nodes) with $\kappa = 1$ and $\beta = 3 / 8$:
1. `maternGaussianMeasure` has full topological support `Set.univ` and trace-class covariance
   $L^{-3/4}$;
2. `balakrishnanPaperOp` satisfies the exponential $L^2(\Gamma)$ convergence bound against
   $L^{-3/8}$ with the Section 4.1 truncation limits `section4KMinus` and `section4KPlus`;
3. `consistentMassMatrix` and `lumpedMassMatrix` are both SPD (`.PosDef`) and $1/3$-spectrally
   equivalent;
4. `globalSchurComplement` and `neumannNeumannPreconditionerInv` (consistent and lumped) are SPD
   for the Matérn-consistent weights `cI0 = balakrishnanMaternCI 1 (3 / 8) (1 / 2) 0` and
   `cL0 = balakrishnanPaperCL (3 / 8) (1 / 2) 0`;
5. Running 3 steps of Neumann–Neumann PCG (`preconditionedSchurCgIterate`) plus tridiagonal
   Thomas interior recovery (`recoverEdgeInteriorDisp`) and post-processing reproduces
   `globalFemBalakrishnanOp G n hn 1 (3 / 8) (1 / 2) K_minus K_plus *ᵥ W` and
   `globalFemLumpedBalakrishnanOp G n hn 1 (3 / 8) (1 / 2) K_minus K_plus *ᵥ W` identically. -/
theorem exists_joint_metricGraph_grf_dd_witness :
    let G := path2MetricGraph
    let n : Fin 2 → ℕ := fun _ ↦ 3
    let hn : ∀ e, 1 ≤ n e := fun _ ↦ by norm_num
    let _ : MeasurableSpace G.GraphL2 := borel G.GraphL2
    have : BorelSpace G.GraphL2 := ⟨rfl⟩
    let cI0 := balakrishnanMaternCI 1 (3 / 8) (1 / 2) 0
    let cL0 := balakrishnanPaperCL (3 / 8) (1 / 2) 0
    (maternGaussianMeasure G 1 (3 / 8)).support = Set.univ ∧
    maternCovOperator G 1 (3 / 8) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        G.GraphL2 G.GraphL2).finiteSubmodule ∧
    (∃ C > 0, ∀ ⦃k : ℝ⦄ (hk0 : 0 < k), 2 * k ≤ 1 →
      ‖maternNegRpowAction G 1 (3 / 8) -
          balakrishnanPaperOp G 1 (3 / 8) k (section4KMinus k (3 / 8))
            (section4KPlus k (3 / 8)) (by norm_num) (by norm_num) hk0‖ ≤
        C * Real.exp (-Real.pi ^ 2 / (2 * k))) ∧
    (consistentMassMatrix G n hn).PosDef ∧
    (lumpedMassMatrix G n hn).PosDef ∧
    (∀ c : GraphMeshNode (Fin 3) (Fin 2) n → ℝ,
      (1 / 3 : ℝ) * dotProduct c (lumpedMassMatrix G n hn *ᵥ c) ≤
        dotProduct c (consistentMassMatrix G n hn *ᵥ c) ∧
      dotProduct c (consistentMassMatrix G n hn *ᵥ c) ≤
        dotProduct c (lumpedMassMatrix G n hn *ᵥ c)) ∧
    (globalSchurComplement (femLinearMatrix G n hn cI0 cL0)).PosDef ∧
    (globalSchurComplement (femLumpedLinearMatrix G n hn cI0 cL0)).PosDef ∧
    (neumannNeumannPreconditionerInv G n (fun e ↦ edgeLocalOperator G n e cI0 cL0)).PosDef ∧
    (neumannNeumannPreconditionerInv G n
      (fun e ↦ edgeLumpedLocalOperator G n e cI0 cL0)).PosDef ∧
    (∀ (W : GraphMeshNode (Fin 3) (Fin 2) n → ℝ) (u₀ : ℤ → EuclideanSpace ℝ (Fin 3)),
      let K_minus := section4KMinus (1 / 2) (3 / 8)
      let K_plus := section4KPlus (1 / 2) (3 / 8)
      let uΓ_cons : ℤ → Fin 3 → ℝ := fun l ↦
        let cI := balakrishnanMaternCI 1 (3 / 8) (1 / 2) l
        let cL := balakrishnanPaperCL (3 / 8) (1 / 2) l
        let A := femLinearMatrix G n hn cI cL
        let Minv :=
          neumannNeumannPreconditionerInv G n (fun e ↦ edgeLocalOperator G n e cI cL)
        WithLp.ofLp
          (preconditionedSchurCgIterate Minv (globalSchurComplement A)
            (WithLp.toLp 2 (globalCondensedRhs A W)) (u₀ l) 3)
      let uΓ_lump : ℤ → Fin 3 → ℝ := fun l ↦
        let cI := balakrishnanMaternCI 1 (3 / 8) (1 / 2) l
        let cL := balakrishnanPaperCL (3 / 8) (1 / 2) l
        let A := femLumpedLinearMatrix G n hn cI cL
        let Minv :=
          neumannNeumannPreconditionerInv G n (fun e ↦ edgeLumpedLocalOperator G n e cI cL)
        WithLp.ofLp
          (preconditionedSchurCgIterate Minv (globalSchurComplement A)
            (WithLp.toLp 2 (globalCondensedRhs A W)) (u₀ l) 3)
      ddBalakrishnanApproxVec K_minus K_plus
          (fun l ↦ assembleQuadratureStepVec
            (fun e ↦ recoverEdgeInteriorDisp
              (edgeLocalOperator G n e (balakrishnanMaternCI 1 (3 / 8) (1 / 2) l)
                (balakrishnanPaperCL (3 / 8) (1 / 2) l))
              (fun i ↦ globalInteriorVec W ⟨e, i⟩) (edgeBoundaryRestrict G e (uΓ_cons l)))
            (uΓ_cons l)) =
        globalFemBalakrishnanOp G n hn 1 (3 / 8) (1 / 2) K_minus K_plus *ᵥ W ∧
      ddBalakrishnanApproxVec K_minus K_plus
          (fun l ↦ assembleQuadratureStepVec
            (fun e ↦ recoverEdgeInteriorDisp
              (edgeLumpedLocalOperator G n e (balakrishnanMaternCI 1 (3 / 8) (1 / 2) l)
                (balakrishnanPaperCL (3 / 8) (1 / 2) l))
              (fun i ↦ globalInteriorVec W ⟨e, i⟩) (edgeBoundaryRestrict G e (uΓ_lump l)))
            (uΓ_lump l)) =
        globalFemLumpedBalakrishnanOp G n hn 1 (3 / 8) (1 / 2) K_minus K_plus *ᵥ W) := by
  intro G n hn _ _ cI0 cL0
  have hinc := path2MetricGraph_incidHalfEdge_nonempty
  have hcI0 : 0 < cI0 := balakrishnanMaternCI_pos 1 (by norm_num) (by norm_num) (by norm_num) 0
  have hcL0 : 0 ≤ cL0 :=
    (balakrishnanPaperCL_pos (by norm_num) (by norm_num) (by norm_num) 0).le
  refine ⟨support_maternGaussianMeasure_eq_univ G one_ne_zero (by norm_num),
    maternCovOperator_mem_traceClass G one_ne_zero (by norm_num),
    exists_balakrishnanPaperOp_error_le G one_ne_zero (by norm_num) (by norm_num) zero_lt_one,
    posDef_consistentMassMatrix G n hn hinc,
    posDef_lumpedMassMatrix G n hn hinc,
    spectralEquivalence_consistentMass_lumped G n hn,
    posDef_globalSchurComplement_femLinearMatrix G n hn hinc hcI0 hcL0,
    posDef_globalSchurComplement_femLumpedLinearMatrix G n hn hinc hcI0 hcL0,
    posDef_neumannNeumannPreconditionerInv_consistent G n hn hinc hcI0 hcL0,
    posDef_neumannNeumannPreconditionerInv_lumped G n hn hinc hcI0 hcL0,
    fun W u₀ ↦ ?_⟩
  exact ⟨ddBalakrishnanApproxVec_consistent_pcg_eq_globalFem G n hn hinc 1 (by norm_num)
      (by norm_num) (by norm_num) _ _ W u₀ (by simp),
    ddBalakrishnanApproxVec_lumped_pcg_eq_globalFem G n hn hinc 1 (by norm_num)
      (by norm_num) (by norm_num) _ _ W u₀ (by simp)⟩

end ConcreteWitness

end Papers.arxiv_2605_02670.QuadraturePipeline

end
