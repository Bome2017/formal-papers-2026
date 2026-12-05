module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Carnevale, Nicola Bastianello, Luca
   Schenato, Giuseppe Notarstefano, Ruggero Carli, "Timescale Separation Through the Lens of
   Operator Theory", arXiv:2608.02443, https://arxiv.org/abs/2608.02443. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Feedback Optimization Sensitivity, Convex Contraction Rates, and Quadratic Benchmarks

Smooth convex and strongly convex optimization preliminaries, adjoint Fréchet sensitivity
identities, exact gradient-step contraction rates, metric subregularity under quadratic growth,
and symmetric quadratic cost benchmarks for the feedback-optimization analysis of
`arXiv:2608.02443` under standard Lean axioms.

## Main declarations

* **Adjoint sensitivity and reduced-cost chain rule**:
  - `Papers.arxiv_2608_02443.feedbackSlowOp`,
    `Papers.arxiv_2608_02443.feedbackReducedOp`: slow sensitivity update direction
    `-\gamma (D z_{\mathrm{ss}}(u))^* \nabla \ell(z)` and exact reduced gradient step
    `-\gamma \nabla (\ell \circ z_{\mathrm{ss}})(u)`.
  - `Papers.arxiv_2608_02443.jacobianMatrix`,
    `Papers.arxiv_2608_02443.adjoint_fderiv_eq_toEuclideanLin_transpose`,
    `Papers.arxiv_2608_02443.adjoint_fderiv_ofLp_eq_transpose_mulVec`,
    `Papers.arxiv_2608_02443.feedbackSlowOp_euclidean_eq_transpose_mulVec`: coordinate
    Jacobian-transpose bridge on `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)`.
  - `Papers.arxiv_2608_02443.hasGradientAt_comp_adjoint_fderiv`,
    `Papers.arxiv_2608_02443.gradient_comp_eq_adjoint_fderiv`,
    `Papers.arxiv_2608_02443.feedbackSlowOp_zss_eq_feedbackReducedOp`,
    `Papers.arxiv_2608_02443.norm_adjoint_fderiv_le`,
    `Papers.arxiv_2608_02443.norm_feedbackSlowOp_sub_le`,
    `Papers.arxiv_2608_02443.norm_neg_smul_gradient_sub_le`.
* **Strongly convex + smooth exact Ryu–Boyd contraction rate**:
  - `Papers.arxiv_2608_02443.hasLipschitzGrad_of_differentiable_of_lipschitz`,
    `Papers.arxiv_2608_02443.existsUnique_minimizer_and_grad_eq_zero`.
  - `Papers.arxiv_2608_02443.scContractionMargin`,
    `Papers.arxiv_2608_02443.scTimescaleBound`,
    `Papers.arxiv_2608_02443.scContractionMargin_mem_Ioc`,
    `Papers.arxiv_2608_02443.norm_gradStep_sub_sq_le_one_sub_scContractionMargin`,
    `Papers.arxiv_2608_02443.norm_gradStep_sub_le_one_sub_scContractionMargin`,
    `Papers.arxiv_2608_02443.exists_strict_contractionMargin_of_lt_barDelta`.
* **Convex + smooth + quadratic growth averagedness and metric subregularity**:
  - `Papers.arxiv_2608_02443.minimizerSet`,
    `Papers.arxiv_2608_02443.isClosed_minimizerSet`,
    `Papers.arxiv_2608_02443.minimizerSet_eq_zero_locus_gradient`,
    `Papers.arxiv_2608_02443.sInf_range_eq_of_mem_minimizerSet`.
  - `Papers.arxiv_2608_02443.qgAveragedParam`,
    `Papers.arxiv_2608_02443.qgSubregParam`,
    `Papers.arxiv_2608_02443.qgContractionMargin`,
    `Papers.arxiv_2608_02443.qgTimescaleBound`.
  - `Papers.arxiv_2608_02443.norm_sub_two_div_smul_gradient_le`,
    `Papers.arxiv_2608_02443.norm_averaged_reducedStep_le`,
    `Papers.arxiv_2608_02443.infDist_minimizerSet_le_two_div_mul_norm_gradient`,
    `Papers.arxiv_2608_02443.infDist_minimizerSet_le_qgSubregParam_mul_norm`,
    `Papers.arxiv_2608_02443.quadraticGrowth_le_lipschitz_of_minimizerSet_ne_univ`,
    `Papers.arxiv_2608_02443.qgContractionMargin_eq_averaged_subreg`,
    `Papers.arxiv_2608_02443.exists_averaged_subregular_params_of_quadraticGrowth`.
* **Symmetric quadratic cost benchmarks (positive definite and rank-deficient semidefinite)**:
  - `Papers.arxiv_2608_02443.quadraticCost`,
    `Papers.arxiv_2608_02443.quadraticCost_sub_eq`,
    `Papers.arxiv_2608_02443.differentiable_quadraticCost`,
    `Papers.arxiv_2608_02443.gradient_quadraticCost`,
    `Papers.arxiv_2608_02443.lipschitz_gradient_quadraticCost`.
  - `Papers.arxiv_2608_02443.strongConvexOn_quadraticCost_diagonal`,
    `Papers.arxiv_2608_02443.convexOn_quadraticCost_diagonal`,
    `Papers.arxiv_2608_02443.quadraticGrowth_quadraticCost_diagonal`,
    `Papers.arxiv_2608_02443.exists_distinct_minimizers_quadraticCost_diagonal`,
    `Papers.arxiv_2608_02443.not_strongConvexOn_quadraticCost_diagonal_of_zero_entry`,
    `Papers.arxiv_2608_02443.positiveDefinite_fin3_quadraticCost_properties`,
    `Papers.arxiv_2608_02443.rankDeficient_fin3_quadraticCost_properties`.

## Source correspondence

From `1st_sbm_arxiv_sp_operator.tex`,
Section :

* `\eqref{eq:slow_fo}` and line 1853: `feedbackSlowOp`, `jacobianMatrix`,
  `feedbackSlowOp_euclidean_eq_transpose_mulVec`.
* `\eqref{eq:reduced_feedback_opt}` and line 1996: `feedbackReducedOp`,
  `gradient_comp_eq_adjoint_fderiv`, `feedbackSlowOp_zss_eq_feedbackReducedOp`,
  `norm_feedbackSlowOp_sub_le`, `norm_neg_smul_gradient_sub_le`.
* `\eqref{eq:bpr_sc}` and line 1994: `scContractionMargin`, `scTimescaleBound`,
  `norm_gradStep_sub_le_one_sub_scContractionMargin`.
* `\eqref{eq:bpr_c}`, `\eqref{eq:quadratic_growth}`, and lines 2005–2015:
  `minimizerSet`, `qgAveragedParam`, `qgSubregParam`, `qgContractionMargin`, `qgTimescaleBound`,
  `norm_averaged_reducedStep_le`, `infDist_minimizerSet_le_qgSubregParam_mul_norm`,
  `qgContractionMargin_eq_averaged_subreg`, `exists_averaged_subregular_params_of_quadraticGrowth`.
* `\eqref{eq:quadratic_cost_feedback_opt}` (Section VI-C): `quadraticCost`,
  `strongConvexOn_quadraticCost_diagonal`, `quadraticGrowth_quadraticCost_diagonal`,
  `positiveDefinite_fin3_quadraticCost_properties`,
  `rankDeficient_fin3_quadraticCost_properties`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace Matrix Metric Set Topology
open PaperLib.Optimization.FirstOrder
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2608_02443

/-! ### Part 1: Adjoint Sensitivity, Chain Rule, and Lipschitz Coupling Bounds -/

section AdjointSensitivity

section HilbertPair

variable {EU EZ : Type*} [NormedAddCommGroup EU] [InnerProductSpace ℝ EU] [CompleteSpace EU]
  [NormedAddCommGroup EZ] [InnerProductSpace ℝ EZ] [CompleteSpace EZ]

/-- Feedback-optimization slow update direction `-\gamma (D z_{\mathrm{ss}}(u))^* \nabla \ell(z)`,
evaluating the adjoint of the Fréchet derivative of the steady-state map `zss` at `u` on the cost
gradient `gradient ℓ z`. -/
def feedbackSlowOp (γ : ℝ) (zss : EU → EZ) (ℓ : EZ → ℝ) (u : EU) (z : EZ) : EU :=
  -γ • (fderiv ℝ zss u).adjoint (gradient ℓ z)

/-- Defining formula for `feedbackSlowOp`. -/
theorem feedbackSlowOp_def (γ : ℝ) (zss : EU → EZ) (ℓ : EZ → ℝ) (u : EU) (z : EZ) :
    feedbackSlowOp γ zss ℓ u z = -γ • (fderiv ℝ zss u).adjoint (gradient ℓ z) := by
  rfl

/-- At zero step size `\gamma = 0`, `feedbackSlowOp` vanishes identically. -/
@[simp, grind =]
theorem feedbackSlowOp_zero_step (zss : EU → EZ) (ℓ : EZ → ℝ) (u : EU) (z : EZ) :
    feedbackSlowOp 0 zss ℓ u z = 0 := by
  simp [feedbackSlowOp]

end HilbertPair

section ReducedOp

variable {EU EZ : Type*} [NormedAddCommGroup EU] [InnerProductSpace ℝ EU] [CompleteSpace EU]

/-- Reduced feedback-optimization operator `-\gamma \nabla (\ell \circ z_{\mathrm{ss}})(u)`
representing gradient descent on the reduced cost `\ell \circ z_{\mathrm{ss}}`. -/
def feedbackReducedOp (γ : ℝ) (zss : EU → EZ) (ℓ : EZ → ℝ) (u : EU) : EU :=
  -γ • gradient (ℓ ∘ zss) u

/-- Defining formula for `feedbackReducedOp`. -/
theorem feedbackReducedOp_def (γ : ℝ) (zss : EU → EZ) (ℓ : EZ → ℝ) (u : EU) :
    feedbackReducedOp γ zss ℓ u = -γ • gradient (ℓ ∘ zss) u := by
  rfl

/-- At zero step size `\gamma = 0`, `feedbackReducedOp` vanishes identically. -/
@[simp, grind =]
theorem feedbackReducedOp_zero_step (zss : EU → EZ) (ℓ : EZ → ℝ) (u : EU) :
    feedbackReducedOp 0 zss ℓ u = 0 := by
  simp [feedbackReducedOp]

/-- Slow-state Lipschitz bound for the scaled negative gradient operator `u ↦ -γ • gradient φ u`. -/
theorem norm_neg_smul_gradient_sub_le {γ L : ℝ} {φ : EU → ℝ} (hγ : 0 ≤ γ)
    (hφ_lip : ∀ u u' : EU, ‖gradient φ u - gradient φ u'‖ ≤ L * ‖u - u'‖) (u u' : EU) :
    ‖(-γ • gradient φ u) - (-γ • gradient φ u')‖ ≤ (γ * L) * ‖u - u'‖ := by
  have hdiff : (-γ • gradient φ u) - (-γ • gradient φ u') =
      -(γ • (gradient φ u - gradient φ u')) := by
    simp only [neg_smul, smul_sub]
    abel
  rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hγ, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hφ_lip u u') hγ

/-- Specialization of `norm_neg_smul_gradient_sub_le` to `feedbackReducedOp`. -/
theorem norm_feedbackReducedOp_sub_le {γ L : ℝ} {zss : EU → EZ} {ℓ : EZ → ℝ} (hγ : 0 ≤ γ)
    (hred_lip : ∀ u u' : EU, ‖gradient (ℓ ∘ zss) u - gradient (ℓ ∘ zss) u'‖ ≤ L * ‖u - u'‖)
    (u u' : EU) :
    ‖feedbackReducedOp γ zss ℓ u - feedbackReducedOp γ zss ℓ u'‖ ≤ (γ * L) * ‖u - u'‖ :=
  norm_neg_smul_gradient_sub_le hγ hred_lip u u'

end ReducedOp

/-- Operator-norm bound on `fderiv ℝ zss u` from a global Lipschitz bound on `zss`. -/
theorem norm_fderiv_le_of_forall_norm_sub_le {EU EZ : Type*}
    [NormedAddCommGroup EU] [NormedSpace ℝ EU] [NormedAddCommGroup EZ] [NormedSpace ℝ EZ]
    {zss : EU → EZ} {Lfix : ℝ} (hLfix : 0 ≤ Lfix)
    (hlip : ∀ u u' : EU, ‖zss u - zss u'‖ ≤ Lfix * ‖u - u'‖) (u : EU) :
    ‖fderiv ℝ zss u‖ ≤ Lfix := by
  have hlipW : LipschitzWith (Real.toNNReal Lfix) zss :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [dist_eq_norm, Real.coe_toNNReal Lfix hLfix] using hlip x y
  simpa [Real.coe_toNNReal Lfix hLfix] using norm_fderiv_le_of_lipschitz ℝ hlipW (x₀ := u)

section ChainRuleAndCoupling

variable {EU EZ : Type*} [NormedAddCommGroup EU] [InnerProductSpace ℝ EU] [CompleteSpace EU]
  [NormedAddCommGroup EZ] [InnerProductSpace ℝ EZ] [CompleteSpace EZ]

/-- Pointwise gradient chain rule on real Hilbert spaces: if `zss` is differentiable at `u` and
`ℓ` is differentiable at `zss u`, then `ℓ ∘ zss` has gradient
`(fderiv ℝ zss u).adjoint (gradient ℓ (zss u))` at `u`. -/
theorem hasGradientAt_comp_adjoint_fderiv {zss : EU → EZ} {ℓ : EZ → ℝ} {u : EU}
    (hzss : DifferentiableAt ℝ zss u) (hℓ : DifferentiableAt ℝ ℓ (zss u)) :
    HasGradientAt (ℓ ∘ zss) ((fderiv ℝ zss u).adjoint (gradient ℓ (zss u))) u := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hℓ_fd : HasFDerivAt ℓ (innerSL ℝ (gradient ℓ (zss u))) (zss u) :=
    hasGradientAt_iff_hasFDerivAt_innerSL.mp hℓ.hasGradientAt
  refine (hℓ_fd.comp u hzss.hasFDerivAt).congr_fderiv ?_
  ext w
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  exact (ContinuousLinearMap.adjoint_inner_left (fderiv ℝ zss u) w (gradient ℓ (zss u))).symm

/-- Adjoint sensitivity chain rule for the reduced cost `\ell \circ z_{\mathrm{ss}}`:
`gradient (ℓ ∘ zss) u = (fderiv ℝ zss u).adjoint (gradient ℓ (zss u))`. -/
theorem gradient_comp_eq_adjoint_fderiv {zss : EU → EZ} {ℓ : EZ → ℝ} {u : EU}
    (hzss : DifferentiableAt ℝ zss u) (hℓ : DifferentiableAt ℝ ℓ (zss u)) :
    gradient (ℓ ∘ zss) u = (fderiv ℝ zss u).adjoint (gradient ℓ (zss u)) :=
  (hasGradientAt_comp_adjoint_fderiv hzss hℓ).gradient

/-- Evaluating `feedbackSlowOp` on the steady-state manifold `z = zss u` recovers the exact
reduced gradient step `-γ • gradient (ℓ ∘ zss) u`. -/
theorem feedbackSlowOp_zss_eq_neg_smul_gradient_comp (γ : ℝ) {zss : EU → EZ} {ℓ : EZ → ℝ}
    {u : EU} (hzss : DifferentiableAt ℝ zss u) (hℓ : DifferentiableAt ℝ ℓ (zss u)) :
    feedbackSlowOp γ zss ℓ u (zss u) = -γ • gradient (ℓ ∘ zss) u := by
  rw [feedbackSlowOp_def, gradient_comp_eq_adjoint_fderiv hzss hℓ]

/-- Evaluating `feedbackSlowOp` at `z = zss u` equals `feedbackReducedOp`. -/
theorem feedbackSlowOp_zss_eq_feedbackReducedOp (γ : ℝ) {zss : EU → EZ} {ℓ : EZ → ℝ} {u : EU}
    (hzss : DifferentiableAt ℝ zss u) (hℓ : DifferentiableAt ℝ ℓ (zss u)) :
    feedbackSlowOp γ zss ℓ u (zss u) = feedbackReducedOp γ zss ℓ u := by
  rw [feedbackReducedOp_def]
  exact feedbackSlowOp_zss_eq_neg_smul_gradient_comp γ hzss hℓ

/-- Operator-norm bound on `(fderiv ℝ zss u).adjoint` from `LipschitzWith K zss`. -/
theorem norm_adjoint_fderiv_le_of_lipschitzWith {zss : EU → EZ} {K : ℝ≥0}
    (hlip : LipschitzWith K zss) (u : EU) :
    ‖(fderiv ℝ zss u).adjoint‖ ≤ (K : ℝ) := by
  rw [LinearIsometryEquiv.norm_map]
  exact norm_fderiv_le_of_lipschitz ℝ hlip

/-- Operator-norm bound on `(fderiv ℝ zss u).adjoint` from `‖zss u - zss u'‖ ≤ Lfix * ‖u - u'‖`. -/
theorem norm_adjoint_fderiv_le {zss : EU → EZ} {Lfix : ℝ} (hLfix : 0 ≤ Lfix)
    (hlip : ∀ u u' : EU, ‖zss u - zss u'‖ ≤ Lfix * ‖u - u'‖) (u : EU) :
    ‖(fderiv ℝ zss u).adjoint‖ ≤ Lfix := by
  rw [LinearIsometryEquiv.norm_map]
  exact norm_fderiv_le_of_forall_norm_sub_le hLfix hlip u

/-- Fast-state Lipschitz coupling bound for `feedbackSlowOp`: if `zss` is `Lfix`-Lipschitz and
`gradient ℓ` is `Lℓ`-Lipschitz, then `z ↦ feedbackSlowOp γ zss ℓ u z` is `(γ * Lfix * Lℓ)`-Lipschitz
uniformly in `u`. -/
theorem norm_feedbackSlowOp_sub_le {γ Lfix Lℓ : ℝ} {zss : EU → EZ} {ℓ : EZ → ℝ}
    (hγ : 0 ≤ γ) (hLfix : 0 ≤ Lfix)
    (hzss_lip : ∀ u u' : EU, ‖zss u - zss u'‖ ≤ Lfix * ‖u - u'‖)
    (hℓ_lip : ∀ z z' : EZ, ‖gradient ℓ z - gradient ℓ z'‖ ≤ Lℓ * ‖z - z'‖)
    (u : EU) (z z' : EZ) :
    ‖feedbackSlowOp γ zss ℓ u z - feedbackSlowOp γ zss ℓ u z'‖ ≤
      (γ * Lfix * Lℓ) * ‖z - z'‖ := by
  have hdiff : feedbackSlowOp γ zss ℓ u z - feedbackSlowOp γ zss ℓ u z' =
      -(γ • (fderiv ℝ zss u).adjoint (gradient ℓ z - gradient ℓ z')) := by
    simp only [feedbackSlowOp_def, neg_smul, map_sub, smul_sub]
    abel
  rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hγ]
  have hadj := (ContinuousLinearMap.le_opNorm ((fderiv ℝ zss u).adjoint)
    (gradient ℓ z - gradient ℓ z')).trans
    (mul_le_mul_of_nonneg_right (norm_adjoint_fderiv_le hLfix hzss_lip u) (norm_nonneg _))
  have hgrad := mul_le_mul_of_nonneg_left (hℓ_lip z z') hLfix
  calc
    γ * ‖(fderiv ℝ zss u).adjoint (gradient ℓ z - gradient ℓ z')‖
      ≤ γ * (Lfix * ‖gradient ℓ z - gradient ℓ z'‖) := mul_le_mul_of_nonneg_left hadj hγ
    _ ≤ γ * (Lfix * (Lℓ * ‖z - z'‖)) := mul_le_mul_of_nonneg_left hgrad hγ
    _ = (γ * Lfix * Lℓ) * ‖z - z'‖ := by ring

end ChainRuleAndCoupling

end AdjointSensitivity

section EuclideanJacobian

/-- The `m × n` Jacobian matrix of `zss : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)` at
`u`, representing `fderiv ℝ zss u` in the standard orthonormal bases. Its transpose `(J u)ᵀ` is the
`n × m` sensitivity matrix `\nabla z_{\mathrm{ss}}(u)`. -/
def jacobianMatrix {n m : ℕ}
    (zss : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (u : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.toEuclideanLin.symm (fderiv ℝ zss u).toLinearMap

/-- Defining formula for `jacobianMatrix`. -/
theorem jacobianMatrix_def {n m : ℕ}
    (zss : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (u : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix zss u = Matrix.toEuclideanLin.symm (fderiv ℝ zss u).toLinearMap := by
  rfl

/-- Applying `Matrix.toEuclideanLin` to `jacobianMatrix zss u` recovers `fderiv ℝ zss u`. -/
@[simp, grind =]
theorem toEuclideanLin_jacobianMatrix {n m : ℕ}
    (zss : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (u : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (jacobianMatrix zss u) = (fderiv ℝ zss u).toLinearMap :=
  Matrix.toEuclideanLin.apply_symm_apply _

/-- Entry `(i, j)` of `jacobianMatrix zss u` is the `i`-th coordinate of the directional derivative
along the `j`-th standard basis vector. -/
@[simp, grind =]
theorem jacobianMatrix_apply {n m : ℕ}
    (zss : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (u : EuclideanSpace ℝ (Fin n)) (i : Fin m) (j : Fin n) :
    jacobianMatrix zss u i j = (fderiv ℝ zss u (EuclideanSpace.single j 1)).ofLp i := by
  have hlin := congr_arg (fun L ↦ (L (EuclideanSpace.single j 1)).ofLp i)
    (toEuclideanLin_jacobianMatrix zss u)
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single,
    PiLp.ofLp_single, PiLp.toLp_apply, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
    Matrix.col_apply] at hlin
  exact hlin

/-- On `EuclideanSpace`, the Hilbert-space adjoint `(fderiv ℝ zss u).adjoint` coincides with the
linear map associated to the transposed Jacobian matrix `(jacobianMatrix zss u)ᵀ`. -/
theorem adjoint_fderiv_eq_toEuclideanLin_transpose {n m : ℕ}
    (zss : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    (fderiv ℝ zss u).adjoint v = Matrix.toEuclideanLin (jacobianMatrix zss u)ᵀ v := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  have hfw : fderiv ℝ zss u w = Matrix.toEuclideanLin (jacobianMatrix zss u) w :=
    (congr_arg (fun L ↦ L w) (toEuclideanLin_jacobianMatrix zss u)).symm
  rw [hfw]
  let J : Matrix (Fin m) (Fin n) ℝ := jacobianMatrix zss u
  change ⟪v, Matrix.toEuclideanLin J w⟫_ℝ = ⟪Matrix.toEuclideanLin Jᵀ v, w⟫_ℝ
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  calc
    ∑ i, (∑ j, J i j * w.ofLp j) * v.ofLp i
      = ∑ i, ∑ j, (J i j * w.ofLp j) * v.ofLp i := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul ..
    _ = ∑ j, ∑ i, w.ofLp j * (J i j * v.ofLp i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ j, w.ofLp j * ∑ i, J i j * v.ofLp i := by
        refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum ..).symm

/-- Coordinate vector form of `(fderiv ℝ zss u).adjoint v`: its underlying tuple is the
matrix-vector product `(jacobianMatrix zss u)ᵀ *ᵥ v.ofLp`. -/
@[simp, grind =]
theorem adjoint_fderiv_ofLp_eq_transpose_mulVec {n m : ℕ}
    (zss : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    ((fderiv ℝ zss u).adjoint v).ofLp = (jacobianMatrix zss u)ᵀ *ᵥ v.ofLp := by
  rw [adjoint_fderiv_eq_toEuclideanLin_transpose]
  rfl

/-- Euclidean coordinate bridge for `feedbackSlowOp`: on `EuclideanSpace ℝ (Fin n)` and
`EuclideanSpace ℝ (Fin m)`, `feedbackSlowOp γ zss ℓ u z` equals
`-γ • toLp 2 ((jacobianMatrix zss u)ᵀ *ᵥ (gradient ℓ z).ofLp)`. -/
theorem feedbackSlowOp_euclidean_eq_transpose_mulVec {n m : ℕ} (γ : ℝ)
    (zss : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ℓ : EuclideanSpace ℝ (Fin m) → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m)) :
    feedbackSlowOp γ zss ℓ u z =
      -γ • WithLp.toLp 2 ((jacobianMatrix zss u)ᵀ *ᵥ (gradient ℓ z).ofLp) := by
  rw [feedbackSlowOp_def, adjoint_fderiv_eq_toEuclideanLin_transpose]
  rfl

end EuclideanJacobian

/-! ### Part 2: Strongly Convex + Smooth Gradient Contraction (Exact Ryu–Boyd Rate) -/

section StronglyConvexContraction

/-- Bridge from `Differentiable ℝ φ` and `L`-Lipschitz `gradient φ` on a real Hilbert space to
`TauCeti.HasLipschitzGrad L φ (gradient φ)`. -/
theorem hasLipschitzGrad_of_differentiable_of_lipschitz {EU : Type*} [NormedAddCommGroup EU]
    [InnerProductSpace ℝ EU] [CompleteSpace EU] {L : ℝ} {φ : EU → ℝ} (hL : 0 ≤ L)
    (hφ : Differentiable ℝ φ) (hlip : ∀ u v : EU, ‖gradient φ u - gradient φ v‖ ≤ L * ‖u - v‖) :
    TauCeti.HasLipschitzGrad L φ (gradient φ) :=
  ⟨hL, fun u ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hφ u).hasGradientAt, hlip⟩

/-- Existence, uniqueness, and first-order stationarity of the global minimizer of a differentiable
`s`-strongly convex function (`0 < s`) on a finite-dimensional real inner product space. -/
theorem existsUnique_minimizer_and_grad_eq_zero {EU : Type*} [NormedAddCommGroup EU]
    [InnerProductSpace ℝ EU] [FiniteDimensional ℝ EU] {s : ℝ} {φ : EU → ℝ}
    (hs : 0 < s) (hφ_diff : Differentiable ℝ φ) (hsc : StrongConvexOn univ s φ) :
    ∃! uStar : EU, IsMinOn φ univ uStar ∧ gradient φ uStar = 0 := by
  obtain ⟨uStar, hmin, huniq⟩ := existsUnique_isMinOn_of_strongConvexOn hs hsc
  have hconv : ConvexOn ℝ univ φ :=
    ⟨convex_univ, fun x hx y hy a b ha hb hab ↦
      (hsc.2 hx hy ha hb hab).trans (sub_le_self _ (by positivity))⟩
  have hfermat : ∀ u : EU, IsMinOn φ univ u ↔ gradient φ u = 0 :=
    isMinOn_iff_gradient_eq_zero_of_convexOn hconv (fun x ↦ (hφ_diff x).hasGradientAt)
  exact ⟨uStar, ⟨hmin, (hfermat uStar).mp hmin⟩, fun y hy ↦ huniq y hy.1⟩

/-- Exact Ryu–Boyd / Nesterov gradient-descent contraction margin
`c_S = 1 - \sqrt{1 - \gamma 2 s L / (s + L)}` for `s`-strongly convex `L`-smooth potentials. -/
def scContractionMargin (γ s L : ℝ) : ℝ :=
  1 - Real.sqrt (1 - γ * 2 * s * L / (s + L))

/-- Defining formula for `scContractionMargin`. -/
theorem scContractionMargin_def (γ s L : ℝ) :
    scContractionMargin γ s L = 1 - Real.sqrt (1 - γ * 2 * s * L / (s + L)) := by
  rfl

/-- Timescale separation upper bound `\bar{\delta}` for strongly convex feedback optimization. -/
def scTimescaleBound (γ s L cF Lfix Lℓ : ℝ) : ℝ :=
  (scContractionMargin γ s L * (1 - cF)) /
    (γ * Lfix ^ 2 * Lℓ * (scContractionMargin γ s L + γ * L))

/-- Defining formula for `scTimescaleBound`. -/
theorem scTimescaleBound_def (γ s L cF Lfix Lℓ : ℝ) :
    scTimescaleBound γ s L cF Lfix Lℓ =
      (scContractionMargin γ s L * (1 - cF)) /
        (γ * Lfix ^ 2 * Lℓ * (scContractionMargin γ s L + γ * L)) := by
  rfl

/-- Algebraic identification of `scTimescaleBound` with the abstract interconnection threshold
`(c_S * (1 - c_F)) / (L_{\mathrm{FIX}} * L_S * (c_S + L_R))` under `L_S = γ * Lfix * Lℓ` and
`L_R = γ * L`. -/
theorem scTimescaleBound_eq_interconnection_bound (γ s L cF Lfix Lℓ : ℝ) :
    scTimescaleBound γ s L cF Lfix Lℓ =
      (scContractionMargin γ s L * (1 - cF)) /
        (Lfix * (γ * Lfix * Lℓ) * (scContractionMargin γ s L + γ * L)) := by
  rw [scTimescaleBound_def]
  ring_nf

/-- Nonnegativity of the radicand `1 - γ * 2 * s * L / (s + L)` for all `0 < s`, `0 < L`, and
`γ ≤ 2 / (s + L)` (using `4 * s * L ≤ (s + L) ^ 2`, without needing `s ≤ L`). -/
theorem scRadicand_nonneg {γ s L : ℝ} (hs : 0 < s) (hL : 0 < L) (hγ : γ ≤ 2 / (s + L)) :
    0 ≤ 1 - γ * 2 * s * L / (s + L) := by
  have hsum : 0 < s + L := add_pos hs hL
  have hγ_mul : γ * (s + L) ≤ 2 := (le_div_iff₀ hsum).mp hγ
  have hamgm : 4 * s * L ≤ (s + L) ^ 2 := by nlinarith [sq_nonneg (s - L)]
  have hprod : (γ * 2 * s * L) * (s + L) ≤ (s + L) ^ 2 := by
    calc
      (γ * 2 * s * L) * (s + L) = (γ * (s + L)) * (2 * s * L) := by ring
      _ ≤ 2 * (2 * s * L) := mul_le_mul_of_nonneg_right hγ_mul (by positivity)
      _ = 4 * s * L := by ring
      _ ≤ (s + L) ^ 2 := hamgm
  have hdiv : γ * 2 * s * L / (s + L) ≤ 1 := by
    rw [div_le_one hsum]
    nlinarith
  linarith

/-- Strict upper bound `1 - γ * 2 * s * L / (s + L) < 1` for `0 < γ`, `0 < s`, `0 < L`. -/
theorem scRadicand_lt_one {γ s L : ℝ} (hγ : 0 < γ) (hs : 0 < s) (hL : 0 < L) :
    1 - γ * 2 * s * L / (s + L) < 1 := by
  have hpos : 0 < γ * 2 * s * L / (s + L) := by positivity
  linarith

/-- For `0 < s`, `0 < L`, and `γ ∈ Set.Ioc 0 (2 / (s + L))`, the contraction margin satisfies
`scContractionMargin γ s L ∈ Set.Ioc 0 1`. -/
theorem scContractionMargin_mem_Ioc {γ s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hγ : γ ∈ Ioc 0 (2 / (s + L))) :
    scContractionMargin γ s L ∈ Ioc 0 1 := by
  rw [scContractionMargin_def, mem_Ioc]
  have hnn := scRadicand_nonneg hs hL hγ.2
  have hlt := scRadicand_lt_one hγ.1 hs hL
  have hsqrt_lt : Real.sqrt (1 - γ * 2 * s * L / (s + L)) < 1 := by
    simpa using Real.sqrt_lt_sqrt hnn hlt
  exact ⟨sub_pos.mpr hsqrt_lt, sub_le_self 1 (Real.sqrt_nonneg _)⟩

/-- Strict positivity of `scContractionMargin γ s L` on `γ ∈ Set.Ioc 0 (2 / (s + L))`. -/
theorem scContractionMargin_pos {γ s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hγ : γ ∈ Ioc 0 (2 / (s + L))) :
    0 < scContractionMargin γ s L :=
  (scContractionMargin_mem_Ioc hs hL hγ).1

/-- Upper bound `scContractionMargin γ s L ≤ 1`. -/
theorem scContractionMargin_le_one (γ s L : ℝ) :
    scContractionMargin γ s L ≤ 1 :=
  sub_le_self 1 (Real.sqrt_nonneg _)

/-- Strict positivity of `scTimescaleBound γ s L cF Lfix Lℓ` under the standing positivity and
step-size hypotheses. -/
theorem scTimescaleBound_pos {γ s L cF Lfix Lℓ : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hγ : γ ∈ Ioc 0 (2 / (s + L))) (hcF : cF < 1) (hLfix : 0 < Lfix) (hLℓ : 0 < Lℓ) :
    0 < scTimescaleBound γ s L cF Lfix Lℓ := by
  rw [scTimescaleBound_def]
  have hcS := scContractionMargin_pos hs hL hγ
  have h1cF : 0 < 1 - cF := sub_pos.mpr hcF
  have hγpos : 0 < γ := hγ.1
  positivity

/-- Exact squared Ryu–Boyd contraction bound for gradient descent on an `s`-strongly convex,
`L`-smooth potential: for `0 ≤ γ ≤ 2 / (s + L)`,
`‖(u - γ • g u) - (v - γ • g v)‖ ^ 2 ≤ (1 - γ * 2 * s * L / (s + L)) * ‖u - v‖ ^ 2`. -/
theorem norm_gradStep_sub_sq_le_one_sub_scContractionMargin {EU : Type*}
    [NormedAddCommGroup EU] [InnerProductSpace ℝ EU] {γ s L : ℝ} {φ : EU → ℝ} {g : EU → EU}
    (hs : 0 < s) (hL : 0 < L) (hsc : StrongConvexOn univ s φ)
    (hsmooth : TauCeti.HasLipschitzGrad L φ g) (hγ0 : 0 ≤ γ) (hγ : γ ≤ 2 / (s + L))
    (u v : EU) :
    ‖(u - γ • g u) - (v - γ • g v)‖ ^ 2 ≤ (1 - γ * 2 * s * L / (s + L)) * ‖u - v‖ ^ 2 := by
  have hnest :=
    TauCeti.nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad hs hL hsc hsmooth u v
  have hstep : (u - γ • g u) - (v - γ • g v) = (u - v) - γ • (g u - g v) := by
    rw [smul_sub]
    abel
  have hexp : ‖(u - γ • g u) - (v - γ • g v)‖ ^ 2 =
      ‖u - v‖ ^ 2 - 2 * γ * ⟪g u - g v, u - v⟫_ℝ + γ ^ 2 * ‖g u - g v‖ ^ 2 := by
    rw [hstep, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hγ0, real_inner_smul_right,
      real_inner_comm, mul_pow]
    ring
  have hmul : 2 * γ * (s * L / (s + L) * ‖u - v‖ ^ 2 + 1 / (s + L) * ‖g u - g v‖ ^ 2) ≤
      2 * γ * ⟪g u - g v, u - v⟫_ℝ :=
    mul_le_mul_of_nonneg_left hnest (by positivity)
  have hgrad_term : γ * (γ - 2 / (s + L)) * ‖g u - g v‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hγ0 (sub_nonpos.mpr hγ)) (sq_nonneg _)
  have halg : ‖u - v‖ ^ 2 -
      2 * γ * (s * L / (s + L) * ‖u - v‖ ^ 2 + 1 / (s + L) * ‖g u - g v‖ ^ 2) +
      γ ^ 2 * ‖g u - g v‖ ^ 2 =
      (1 - γ * 2 * s * L / (s + L)) * ‖u - v‖ ^ 2 +
        γ * (γ - 2 / (s + L)) * ‖g u - g v‖ ^ 2 := by
    ring
  linarith

/-- Exact Ryu–Boyd norm contraction bound for gradient descent on an `s`-strongly convex,
`L`-smooth potential: for `0 ≤ γ ≤ 2 / (s + L)`,
`‖(u - γ • g u) - (v - γ • g v)‖ ≤ (1 - scContractionMargin γ s L) * ‖u - v‖`. -/
theorem norm_gradStep_sub_le_one_sub_scContractionMargin {EU : Type*}
    [NormedAddCommGroup EU] [InnerProductSpace ℝ EU] {γ s L : ℝ} {φ : EU → ℝ} {g : EU → EU}
    (hs : 0 < s) (hL : 0 < L) (hsc : StrongConvexOn univ s φ)
    (hsmooth : TauCeti.HasLipschitzGrad L φ g) (hγ0 : 0 ≤ γ) (hγ : γ ≤ 2 / (s + L))
    (u v : EU) :
    ‖(u - γ • g u) - (v - γ • g v)‖ ≤ (1 - scContractionMargin γ s L) * ‖u - v‖ := by
  have hsq := norm_gradStep_sub_sq_le_one_sub_scContractionMargin hs hL hsc hsmooth hγ0 hγ u v
  have hnn := scRadicand_nonneg hs hL hγ
  have h1sub : 1 - scContractionMargin γ s L = Real.sqrt (1 - γ * 2 * s * L / (s + L)) := by
    rw [scContractionMargin_def, sub_sub_cancel]
  rw [h1sub]
  have hrhs_nn : 0 ≤ Real.sqrt (1 - γ * 2 * s * L / (s + L)) * ‖u - v‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  refine (sq_le_sq₀ (norm_nonneg _) hrhs_nn).mp ?_
  rwa [mul_pow, Real.sq_sqrt hnn]

/-- Specialization of `norm_gradStep_sub_le_one_sub_scContractionMargin` directly to `gradient φ`
on a real Hilbert space. -/
theorem norm_gradient_step_sub_le_scContractionMargin {EU : Type*}
    [NormedAddCommGroup EU] [InnerProductSpace ℝ EU] [CompleteSpace EU]
    {γ s L : ℝ} {φ : EU → ℝ} (hs : 0 < s) (hL : 0 < L)
    (hφ_diff : Differentiable ℝ φ) (hsc : StrongConvexOn univ s φ)
    (hφ_lip : ∀ u v : EU, ‖gradient φ u - gradient φ v‖ ≤ L * ‖u - v‖)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ 2 / (s + L)) (u v : EU) :
    ‖(u - γ • gradient φ u) - (v - γ • gradient φ v)‖ ≤
      (1 - scContractionMargin γ s L) * ‖u - v‖ :=
  norm_gradStep_sub_le_one_sub_scContractionMargin hs hL hsc
    (hasLipschitzGrad_of_differentiable_of_lipschitz hL.le hφ_diff hφ_lip) hγ0 hγ u v

/-- Boundary-margin perturbation lemma: if `cS ∈ Set.Ioc 0 1` (including the exact 1-step
contraction boundary `cS = 1` when `s = L` and `γ = 2 / (s + L)`), `0 < A`, `0 < LR`,
and `0 < δ < (cS * (1 - cF)) / (A * (cS + LR))`, then there exists a strict margin
`cS' ∈ Set.Ioo 0 1` with `cS' ≤ cS` (so `1 - cS ≤ 1 - cS'`) that still keeps `δ` strictly below
`(cS' * (1 - cF)) / (A * (cS' + LR))`. -/
theorem exists_strict_contractionMargin_of_lt_barDelta {cS cF A LR δ : ℝ}
    (hcS : cS ∈ Ioc 0 1) (hA : 0 < A) (hLR : 0 < LR) (hδ0 : 0 < δ)
    (hδ : δ < (cS * (1 - cF)) / (A * (cS + LR))) :
    ∃ cS' ∈ Ioo 0 1, cS' ≤ cS ∧ δ < (cS' * (1 - cF)) / (A * (cS' + LR)) := by
  rcases hcS.2.lt_or_eq with hlt | rfl
  · exact ⟨cS, ⟨hcS.1, hlt⟩, le_rfl, hδ⟩
  · have hden1 : 0 < A * (1 + LR) := by positivity
    have hmul : δ * (A * (1 + LR)) < 1 - cF := (lt_div_iff₀ hden1).mp (by simpa using hδ)
    have hgap : δ * A * LR < 1 - cF - δ * A := by linarith
    have hpos_num : 0 < δ * A * LR := by positivity
    have hpos_den : 0 < 1 - cF - δ * A := hpos_num.trans hgap
    let r : ℝ := (δ * A * LR) / (1 - cF - δ * A)
    have hr0 : 0 < r := div_pos hpos_num hpos_den
    have hr1 : r < 1 := (div_lt_one hpos_den).mpr hgap
    let cS' : ℝ := (r + 1) / 2
    have hcS'_pos : 0 < cS' := by dsimp [cS']; linarith
    have hcS'_lt : cS' < 1 := by dsimp [cS']; linarith
    have hr_lt_cS' : r < cS' := by dsimp [cS']; linarith
    refine ⟨cS', ⟨hcS'_pos, hcS'_lt⟩, hcS'_lt.le, ?_⟩
    have hden' : 0 < A * (cS' + LR) := by positivity
    rw [lt_div_iff₀ hden']
    have hmul_r : δ * A * LR < cS' * (1 - cF - δ * A) := (div_lt_iff₀ hpos_den).mp hr_lt_cS'
    linarith

end StronglyConvexContraction

/-! ### Part 3: Convex + Smooth + Quadratic Growth (Averagedness & Metric Subregularity) -/

section ConvexQuadraticGrowth

/-- Set of global minimizers `U_\star = \{u \mid \forall v,\; \varphi(u) \le \varphi(v)\}` of a
cost function `φ`. -/
def minimizerSet {EU : Type*} (φ : EU → ℝ) : Set EU :=
  {u : EU | IsMinOn φ univ u}

/-- Defining formula for `minimizerSet`. -/
theorem minimizerSet_def {EU : Type*} (φ : EU → ℝ) :
    minimizerSet φ = {u : EU | IsMinOn φ univ u} := by
  rfl

/-- Membership in `minimizerSet φ` unfolds to `IsMinOn φ Set.univ u`. -/
@[simp, grind =]
theorem mem_minimizerSet_iff {EU : Type*} {φ : EU → ℝ} {u : EU} :
    u ∈ minimizerSet φ ↔ IsMinOn φ univ u := by
  rfl

/-- Pointwise characterization of membership in `minimizerSet φ`. -/
theorem mem_minimizerSet_iff_forall {EU : Type*} {φ : EU → ℝ} {u : EU} :
    u ∈ minimizerSet φ ↔ ∀ v : EU, φ u ≤ φ v :=
  ⟨fun h v ↦ h (mem_univ v), fun h v _ ↦ h v⟩

/-- For any continuous potential `φ`, `minimizerSet φ` is closed. -/
theorem isClosed_minimizerSet {EU : Type*} [TopologicalSpace EU] {φ : EU → ℝ}
    (hcont : Continuous φ) : IsClosed (minimizerSet φ) := by
  have heq : minimizerSet φ = ⋂ v : EU, {u : EU | φ u ≤ φ v} := by
    ext u
    rw [mem_minimizerSet_iff_forall]
    simp
  rw [heq]
  exact isClosed_iInter fun v ↦ isClosed_le hcont continuous_const

/-- If `minimizerSet φ` is nonempty, `Set.range φ` is bounded below and `sInf (Set.range φ)`
equals `φ uStar` for every `uStar ∈ minimizerSet φ`. -/
theorem sInf_range_eq_of_mem_minimizerSet {EU : Type*} {φ : EU → ℝ} {uStar : EU}
    (hu : uStar ∈ minimizerSet φ) :
    sInf (range φ) = φ uStar := by
  let _ : Nonempty EU := ⟨uStar⟩
  have hbdd : BddBelow (range φ) := ⟨φ uStar, by rintro _ ⟨v, rfl⟩; exact hu (mem_univ v)⟩
  refine le_antisymm (csInf_le hbdd ⟨uStar, rfl⟩) ?_
  exact le_csInf (range_nonempty φ) (by rintro _ ⟨v, rfl⟩; exact hu (mem_univ v))

/-- For a differentiable convex potential `φ` on a real Hilbert space, `minimizerSet φ` coincides
with the critical locus `{u | gradient φ u = 0}`. -/
theorem minimizerSet_eq_zero_locus_gradient {EU : Type*} [NormedAddCommGroup EU]
    [InnerProductSpace ℝ EU] [CompleteSpace EU] {φ : EU → ℝ}
    (hφ_diff : Differentiable ℝ φ) (hφ_conv : ConvexOn ℝ univ φ) :
    minimizerSet φ = {u : EU | gradient φ u = 0} := by
  ext u
  exact isMinOn_iff_gradient_eq_zero_of_convexOn hφ_conv (fun x ↦ (hφ_diff x).hasGradientAt) u

/-- For `\gamma \ne 0` and differentiable convex `φ`, `minimizerSet φ` coincides with the zero set
of the scaled negative gradient `u ↦ -γ • gradient φ u`. -/
theorem minimizerSet_eq_zero_locus_neg_smul_gradient {EU : Type*} [NormedAddCommGroup EU]
    [InnerProductSpace ℝ EU] [CompleteSpace EU] {γ : ℝ} {φ : EU → ℝ} (hγ : γ ≠ 0)
    (hφ_diff : Differentiable ℝ φ) (hφ_conv : ConvexOn ℝ univ φ) :
    minimizerSet φ = {u : EU | -γ • gradient φ u = 0} := by
  rw [minimizerSet_eq_zero_locus_gradient hφ_diff hφ_conv]
  ext u
  simp [hγ]

/-- Existence of a nearest minimizer achieving `Metric.infDist u (minimizerSet φ)` in finite
dimension when `minimizerSet φ` is nonempty and `φ` is continuous. -/
theorem exists_mem_minimizerSet_infDist_eq_norm {EU : Type*} [NormedAddCommGroup EU]
    [NormedSpace ℝ EU] [FiniteDimensional ℝ EU] {φ : EU → ℝ}
    (hcont : Continuous φ) (hU : (minimizerSet φ).Nonempty) (u : EU) :
    ∃ uBar ∈ minimizerSet φ, Metric.infDist u (minimizerSet φ) = ‖u - uBar‖ := by
  obtain ⟨uBar, huBar, hdist⟩ := (isClosed_minimizerSet hcont).exists_infDist_eq_dist hU u
  exact ⟨uBar, huBar, hdist.trans (dist_eq_norm u uBar)⟩

/-- Averagedness parameter `\alpha = \gamma L / 2` for gradient descent on an `L`-smooth convex
function. -/
def qgAveragedParam (γ L : ℝ) : ℝ :=
  γ * L / 2

/-- Defining formula for `qgAveragedParam`. -/
theorem qgAveragedParam_def (γ L : ℝ) : qgAveragedParam γ L = γ * L / 2 := by
  rfl

/-- Metric subregularity modulus `\mu = 2 / (\gamma s)` for the scaled negative gradient under
`s`-quadratic growth. -/
def qgSubregParam (γ s : ℝ) : ℝ :=
  2 / (γ * s)

/-- Defining formula for `qgSubregParam`. -/
theorem qgSubregParam_def (γ s : ℝ) : qgSubregParam γ s = 2 / (γ * s) := by
  rfl

/-- Linear convergence margin `c_S = 1 - \sqrt{1 - \gamma s^2 (2 - \gamma L) / (4 L)}` for convex
`L`-smooth feedback optimization under `s`-quadratic growth. -/
def qgContractionMargin (γ s L : ℝ) : ℝ :=
  1 - Real.sqrt (1 - γ * s ^ 2 * (2 - γ * L) / (4 * L))

/-- Defining formula for `qgContractionMargin`. -/
theorem qgContractionMargin_def (γ s L : ℝ) :
    qgContractionMargin γ s L = 1 - Real.sqrt (1 - γ * s ^ 2 * (2 - γ * L) / (4 * L)) := by
  rfl

/-- Timescale separation upper bound `\bar{\delta}` for convex feedback optimization under
quadratic growth. -/
def qgTimescaleBound (γ s L cF Lfix Lℓ : ℝ) : ℝ :=
  (qgContractionMargin γ s L * (1 - cF)) /
    (γ * Lfix ^ 2 * Lℓ * (qgContractionMargin γ s L + γ * L))

/-- Defining formula for `qgTimescaleBound`. -/
theorem qgTimescaleBound_def (γ s L cF Lfix Lℓ : ℝ) :
    qgTimescaleBound γ s L cF Lfix Lℓ =
      (qgContractionMargin γ s L * (1 - cF)) /
        (γ * Lfix ^ 2 * Lℓ * (qgContractionMargin γ s L + γ * L)) := by
  rfl

/-- Algebraic identification of `qgTimescaleBound` with
`(c_S * (1 - c_F)) / (L_{\mathrm{FIX}} * L_S * (c_S + L_R))` under `L_S = γ * Lfix * Lℓ` and
`L_R = γ * L`. -/
theorem qgTimescaleBound_eq_interconnection_bound (γ s L cF Lfix Lℓ : ℝ) :
    qgTimescaleBound γ s L cF Lfix Lℓ =
      (qgContractionMargin γ s L * (1 - cF)) /
        (Lfix * (γ * Lfix * Lℓ) * (qgContractionMargin γ s L + γ * L)) := by
  rw [qgTimescaleBound_def]
  ring_nf

/-- For `0 < L` and `γ ∈ Set.Ioo 0 (2 / L)`, `qgAveragedParam γ L ∈ Set.Ioo 0 1`. -/
theorem qgAveragedParam_mem_Ioo {γ L : ℝ} (hL : 0 < L) (hγ : γ ∈ Ioo 0 (2 / L)) :
    qgAveragedParam γ L ∈ Ioo 0 1 := by
  rw [qgAveragedParam_def, mem_Ioo]
  have hγ0 : 0 < γ := hγ.1
  have hmul : γ * L < 2 := (lt_div_iff₀ hL).mp hγ.2
  exact ⟨by positivity, by linarith⟩

/-- Baillon–Haddad nonexpansiveness of `u ↦ u - (2 / L) • gradient φ u` for any differentiable
convex potential `φ` with `L`-Lipschitz gradient (`0 < L`). -/
theorem norm_sub_two_div_smul_gradient_le {EU : Type*} [NormedAddCommGroup EU]
    [InnerProductSpace ℝ EU] [CompleteSpace EU] {L : ℝ} {φ : EU → ℝ}
    (hL : 0 < L) (hφ_diff : Differentiable ℝ φ) (hφ_conv : ConvexOn ℝ univ φ)
    (hφ_lip : ∀ u v : EU, ‖gradient φ u - gradient φ v‖ ≤ L * ‖u - v‖) (u v : EU) :
    ‖(u - (2 / L) • gradient φ u) - (v - (2 / L) • gradient φ v)‖ ≤ ‖u - v‖ := by
  have hsmooth := hasLipschitzGrad_of_differentiable_of_lipschitz hL.le hφ_diff hφ_lip
  have hbh := TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound hL hφ_conv
    hsmooth.hasFDerivAt hsmooth.apply_le_add_inner_add_div_norm_sq u v
  have hstep : (u - (2 / L) • gradient φ u) - (v - (2 / L) • gradient φ v) =
      (u - v) - (2 / L) • (gradient φ u - gradient φ v) := by
    rw [smul_sub]
    abel
  have hexp : ‖(u - (2 / L) • gradient φ u) - (v - (2 / L) • gradient φ v)‖ ^ 2 =
      ‖u - v‖ ^ 2 - (4 / L) * ⟪gradient φ u - gradient φ v, u - v⟫_ℝ +
        (4 / L ^ 2) * ‖gradient φ u - gradient φ v‖ ^ 2 := by
    rw [hstep, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by positivity),
      real_inner_smul_right, real_inner_comm, mul_pow]
    ring
  have hsq : ‖(u - (2 / L) • gradient φ u) - (v - (2 / L) • gradient φ v)‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hbh (by positivity : 0 ≤ 4 / L ^ 2)
    have hL0 : L ≠ 0 := hL.ne'
    have hcancel : (4 / L ^ 2) * (L * ⟪gradient φ u - gradient φ v, u - v⟫_ℝ) =
        (4 / L) * ⟪gradient φ u - gradient φ v, u - v⟫_ℝ := by
      field_simp
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Averagedness nonexpansiveness of the reduced operator `R(u) = -γ • gradient φ u` with
`\alpha = \gamma L / 2`:
`‖(u + (1 / α) • R u) - (v + (1 / α) • R v)‖ ≤ ‖u - v‖`. -/
theorem norm_averaged_reducedStep_le {EU : Type*} [NormedAddCommGroup EU]
    [InnerProductSpace ℝ EU] [CompleteSpace EU] {γ L : ℝ} {φ : EU → ℝ}
    (hL : 0 < L) (hγ : γ > 0) (hφ_diff : Differentiable ℝ φ) (hφ_conv : ConvexOn ℝ univ φ)
    (hφ_lip : ∀ u v : EU, ‖gradient φ u - gradient φ v‖ ≤ L * ‖u - v‖) (u v : EU) :
    ‖(u + (1 / qgAveragedParam γ L) • (-γ • gradient φ u)) -
        (v + (1 / qgAveragedParam γ L) • (-γ • gradient φ v))‖ ≤ ‖u - v‖ := by
  have hscale : ∀ w : EU, w + (1 / qgAveragedParam γ L) • (-γ • gradient φ w) =
      w - (2 / L) • gradient φ w := fun w ↦ by
    rw [qgAveragedParam_def, smul_smul]
    have hcoef : (1 / (γ * L / 2)) * (-γ) = -(2 / L) := by
      have hγ0 : γ ≠ 0 := hγ.ne'
      have hL0 : L ≠ 0 := hL.ne'
      field_simp
    rw [hcoef, neg_smul, sub_eq_add_neg]
  rw [hscale u, hscale v]
  exact norm_sub_two_div_smul_gradient_le hL hφ_diff hφ_conv hφ_lip u v

/-- Error bound / metric subregularity of `gradient φ` from convexity and `s`-quadratic growth:
`Metric.infDist u (minimizerSet φ) ≤ (2 / s) * ‖gradient φ u‖`. -/
theorem infDist_minimizerSet_le_two_div_mul_norm_gradient {EU : Type*} [NormedAddCommGroup EU]
    [InnerProductSpace ℝ EU] [FiniteDimensional ℝ EU] {s : ℝ} {φ : EU → ℝ}
    (hs : 0 < s) (hφ_diff : Differentiable ℝ φ) (hφ_conv : ConvexOn ℝ univ φ)
    (hU : (minimizerSet φ).Nonempty)
    (hqg : ∀ u : EU, s / 2 * Metric.infDist u (minimizerSet φ) ^ 2 ≤ φ u - sInf (range φ))
    (u : EU) :
    Metric.infDist u (minimizerSet φ) ≤ (2 / s) * ‖gradient φ u‖ := by
  obtain ⟨uBar, huBar, hdist⟩ :=
    exists_mem_minimizerSet_infDist_eq_norm hφ_diff.continuous hU u
  rw [hdist]
  by_cases h0 : ‖u - uBar‖ = 0
  · rw [h0]
    positivity
  · have hpos : 0 < ‖u - uBar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hsInf : sInf (range φ) = φ uBar := sInf_range_eq_of_mem_minimizerSet huBar
    have hfd : HasFDerivAt φ (innerSL ℝ (gradient φ u)) u :=
      hasGradientAt_iff_hasFDerivAt_innerSL.mp (hφ_diff u).hasGradientAt
    have hconv_ineq : φ u + ⟪gradient φ u, uBar - u⟫_ℝ ≤ φ uBar :=
      hφ_conv.add_inner_le_of_hasFDerivAt hfd uBar
    have hsub_le : φ u - φ uBar ≤ ‖gradient φ u‖ * ‖u - uBar‖ := by
      have hin : φ u - φ uBar ≤ ⟪gradient φ u, u - uBar⟫_ℝ := by
        rw [show uBar - u = -(u - uBar) by abel, inner_neg_right] at hconv_ineq
        linarith
      exact hin.trans (real_inner_le_norm _ _)
    have hqg_u := hqg u
    rw [hdist, hsInf] at hqg_u
    have hchain : (s / 2 * ‖u - uBar‖) * ‖u - uBar‖ ≤ ‖gradient φ u‖ * ‖u - uBar‖ := by
      nlinarith
    have hhalf : s / 2 * ‖u - uBar‖ ≤ ‖gradient φ u‖ := le_of_mul_le_mul_right hchain hpos
    have hmul := mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ 2 / s)
    have hs0 : s ≠ 0 := hs.ne'
    have hlhs : (2 / s) * (s / 2 * ‖u - uBar‖) = ‖u - uBar‖ := by
      field_simp
    rwa [hlhs] at hmul

/-- Metric subregularity of `R(u) = -γ • gradient φ u` with parameter `\mu = 2 / (\gamma s)`:
`Metric.infDist u (minimizerSet φ) ≤ qgSubregParam γ s * ‖-γ • gradient φ u‖`. -/
theorem infDist_minimizerSet_le_qgSubregParam_mul_norm {EU : Type*} [NormedAddCommGroup EU]
    [InnerProductSpace ℝ EU] [FiniteDimensional ℝ EU] {γ s : ℝ} {φ : EU → ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hφ_diff : Differentiable ℝ φ) (hφ_conv : ConvexOn ℝ univ φ)
    (hU : (minimizerSet φ).Nonempty)
    (hqg : ∀ u : EU, s / 2 * Metric.infDist u (minimizerSet φ) ^ 2 ≤ φ u - sInf (range φ))
    (u : EU) :
    Metric.infDist u (minimizerSet φ) ≤ qgSubregParam γ s * ‖-γ • gradient φ u‖ := by
  have hbase := infDist_minimizerSet_le_two_div_mul_norm_gradient hs hφ_diff hφ_conv hU hqg u
  have hrhs : qgSubregParam γ s * ‖-γ • gradient φ u‖ = (2 / s) * ‖gradient φ u‖ := by
    rw [qgSubregParam_def, neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg hγ.le]
    have hγ0 : γ ≠ 0 := hγ.ne'
    have hs0 : s ≠ 0 := hs.ne'
    field_simp
  rwa [hrhs]

/-- Whenever `φ` is not constant (`minimizerSet φ ≠ Set.univ`), the quadratic growth modulus `s`
cannot exceed the gradient Lipschitz constant `L` (`s ≤ L`). -/
theorem quadraticGrowth_le_lipschitz_of_minimizerSet_ne_univ {EU : Type*} [NormedAddCommGroup EU]
    [InnerProductSpace ℝ EU] [FiniteDimensional ℝ EU] {s L : ℝ} {φ : EU → ℝ}
    (hL : 0 ≤ L) (hφ_diff : Differentiable ℝ φ) (hU : (minimizerSet φ).Nonempty)
    (hφ_lip : ∀ u v : EU, ‖gradient φ u - gradient φ v‖ ≤ L * ‖u - v‖)
    (hqg : ∀ u : EU, s / 2 * Metric.infDist u (minimizerSet φ) ^ 2 ≤ φ u - sInf (range φ))
    (hne : minimizerSet φ ≠ univ) :
    s ≤ L := by
  obtain ⟨u, hu_not⟩ : ∃ u : EU, u ∉ minimizerSet φ :=
    not_forall.mp fun h ↦ hne (eq_univ_of_forall h)
  obtain ⟨uBar, huBar, hdist⟩ :=
    exists_mem_minimizerSet_infDist_eq_norm hφ_diff.continuous hU u
  have hne_pt : u ≠ uBar := fun heq ↦ hu_not (heq ▸ huBar)
  have hpos_sq : 0 < ‖u - uBar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne_pt))
  have hsmooth := hasLipschitzGrad_of_differentiable_of_lipschitz hL hφ_diff hφ_lip
  have hub := hsmooth.sub_le_half_mul_norm_sub_sq_of_isMin huBar u
  have hlb := hqg u
  rw [hdist, sInf_range_eq_of_mem_minimizerSet huBar] at hlb
  nlinarith

/-- When `0 < s ≤ L` and `γ ∈ Set.Ioo 0 (2 / L)`, the subregularity parameter satisfies
`1 < qgSubregParam γ s` (hence `1 ≤ qgSubregParam γ s`). -/
theorem one_lt_qgSubregParam_of_le {γ s L : ℝ} (hs : 0 < s) (hL : 0 < L) (hsL : s ≤ L)
    (hγ : γ ∈ Ioo 0 (2 / L)) :
    1 < qgSubregParam γ s := by
  rw [qgSubregParam_def, one_lt_div (mul_pos hγ.1 hs)]
  have hγL : γ * L < 2 := (lt_div_iff₀ hL).mp hγ.2
  have hγs : γ * s ≤ γ * L := mul_le_mul_of_nonneg_left hsL hγ.1.le
  linarith

/-- Exact algebraic identity matching the averaged-subregular contraction rate
`1 - \sqrt{1 - (1 - \alpha) / (\alpha \mu^2)}` at `\alpha = \gamma L / 2`, `\mu = 2 / (\gamma s)`
with `qgContractionMargin γ s L` for all `γ s L : ℝ`. -/
theorem qgContractionMargin_eq_averaged_subreg (γ s L : ℝ) :
    1 - Real.sqrt (1 - (1 - qgAveragedParam γ L) /
        (qgAveragedParam γ L * qgSubregParam γ s ^ 2)) =
      qgContractionMargin γ s L := by
  by_cases hγ : γ = 0
  · subst hγ; simp [qgAveragedParam_def, qgContractionMargin_def]
  · by_cases hs : s = 0
    · subst hs; simp [qgSubregParam_def, qgContractionMargin_def]
    · by_cases hL : L = 0
      · subst hL; simp [qgAveragedParam_def, qgContractionMargin_def]
      · rw [qgAveragedParam_def, qgSubregParam_def, qgContractionMargin_def]
        congr 2
        field_simp
        ring

/-- Unconditional positivity and unit bound `qgContractionMargin γ s L ∈ Set.Ioc 0 1` for all
`0 < s`, `0 < L`, and `γ ∈ Set.Ioo 0 (2 / L)` (even if `minimizerSet φ = Set.univ` with `s > L`). -/
theorem qgContractionMargin_mem_Ioc {γ s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hγ : γ ∈ Ioo 0 (2 / L)) :
    qgContractionMargin γ s L ∈ Ioc 0 1 := by
  rw [qgContractionMargin_def, mem_Ioc]
  have hγ0 : 0 < γ := hγ.1
  have h2γL : 0 < 2 - γ * L := sub_pos.mpr ((lt_div_iff₀ hL).mp hγ.2)
  have hpos_frac : 0 < γ * s ^ 2 * (2 - γ * L) / (4 * L) := by positivity
  have hlt1 : 1 - γ * s ^ 2 * (2 - γ * L) / (4 * L) < 1 := by linarith
  have hsqrt_lt : Real.sqrt (1 - γ * s ^ 2 * (2 - γ * L) / (4 * L)) < 1 := by
    by_cases hnn : 0 ≤ 1 - γ * s ^ 2 * (2 - γ * L) / (4 * L)
    · simpa using Real.sqrt_lt_sqrt hnn hlt1
    · rw [Real.sqrt_eq_zero_of_nonpos (not_le.mp hnn).le]
      exact zero_lt_one
  exact ⟨sub_pos.mpr hsqrt_lt, sub_le_self 1 (Real.sqrt_nonneg _)⟩

/-- Strict upper bound `qgContractionMargin γ s L ∈ Set.Ioo 0 1` whenever `0 < s ≤ L` and
`γ ∈ Set.Ioo 0 (2 / L)` (in fact the radicand is at least `3 / 4`). -/
theorem qgContractionMargin_mem_Ioo_of_le {γ s L : ℝ} (hs : 0 < s) (hL : 0 < L) (hsL : s ≤ L)
    (hγ : γ ∈ Ioo 0 (2 / L)) :
    qgContractionMargin γ s L ∈ Ioo 0 1 := by
  refine ⟨(qgContractionMargin_mem_Ioc hs hL hγ).1, ?_⟩
  rw [qgContractionMargin_def]
  have hγ0 : 0 < γ := hγ.1
  have h2γL : 0 < 2 - γ * L := sub_pos.mpr ((lt_div_iff₀ hL).mp hγ.2)
  have hamgm : (γ * L) * (2 - γ * L) ≤ 1 := by nlinarith [sq_nonneg (γ * L - 1)]
  have hs2 : s ^ 2 ≤ L ^ 2 := sq_le_sq₀ hs.le hL.le |>.mpr hsL
  have hnum : γ * s ^ 2 * (2 - γ * L) ≤ L := by
    have hmul1 : s ^ 2 * ((γ * L) * (2 - γ * L)) ≤ L ^ 2 * 1 :=
      mul_le_mul hs2 hamgm (by positivity) (sq_nonneg L)
    have hid : s ^ 2 * ((γ * L) * (2 - γ * L)) = L * (γ * s ^ 2 * (2 - γ * L)) := by ring
    nlinarith
  have hfrac : γ * s ^ 2 * (2 - γ * L) / (4 * L) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hrad_pos : 0 < 1 - γ * s ^ 2 * (2 - γ * L) / (4 * L) := by linarith
  exact sub_lt_self 1 (Real.sqrt_pos.mpr hrad_pos)

/-- Strict positivity of `qgTimescaleBound γ s L cF Lfix Lℓ` for all `0 < s`, `0 < L`,
`γ ∈ Set.Ioo 0 (2 / L)`, `cF < 1`, `0 < Lfix`, and `0 < Lℓ`. -/
theorem qgTimescaleBound_pos {γ s L cF Lfix Lℓ : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hγ : γ ∈ Ioo 0 (2 / L)) (hcF : cF < 1) (hLfix : 0 < Lfix) (hLℓ : 0 < Lℓ) :
    0 < qgTimescaleBound γ s L cF Lfix Lℓ := by
  rw [qgTimescaleBound_def]
  have hcS : 0 < qgContractionMargin γ s L := (qgContractionMargin_mem_Ioc hs hL hγ).1
  have h1cF : 0 < 1 - cF := sub_pos.mpr hcF
  have hγ0 : 0 < γ := hγ.1
  positivity

/-- Unified averaged-and-metrically-subregular witness for convex `L`-smooth potentials with
nonempty `minimizerSet φ` and `s`-quadratic growth (covering both the non-constant regime
`minimizerSet φ ≠ Set.univ` via `\alpha = \gamma L / 2, \mu = 2 / (\gamma s)` and the degenerate
constant regime `minimizerSet φ = Set.univ` where `gradient φ = 0`). -/
theorem exists_averaged_subregular_params_of_quadraticGrowth {EU : Type*} [NormedAddCommGroup EU]
    [InnerProductSpace ℝ EU] [FiniteDimensional ℝ EU]
    {γ s L cF Lfix Lℓ δ : ℝ} {φ : EU → ℝ}
    (hs : 0 < s) (hL : 0 < L) (hγ : γ ∈ Ioo 0 (2 / L))
    (hLfix : 0 < Lfix) (hLℓ : 0 < Lℓ)
    (hδ0 : 0 < δ) (hδ : δ < qgTimescaleBound γ s L cF Lfix Lℓ)
    (hφ_diff : Differentiable ℝ φ) (hφ_conv : ConvexOn ℝ univ φ)
    (hφ_lip : ∀ u v : EU, ‖gradient φ u - gradient φ v‖ ≤ L * ‖u - v‖)
    (hU : (minimizerSet φ).Nonempty)
    (hqg : ∀ u : EU, s / 2 * Metric.infDist u (minimizerSet φ) ^ 2 ≤ φ u - sInf (range φ)) :
    ∃ α ∈ Ioo 0 1, ∃ μ : ℝ, 1 ≤ μ ∧
      (∀ u v : EU,
        ‖(u + (1 / α) • (-γ • gradient φ u)) - (v + (1 / α) • (-γ • gradient φ v))‖ ≤ ‖u - v‖) ∧
      (∀ u : EU, Metric.infDist u (minimizerSet φ) ≤ μ * ‖-γ • gradient φ u‖) ∧
      let cS := 1 - Real.sqrt (1 - (1 - α) / (α * μ ^ 2))
      cS ∈ Ioo 0 1 ∧
        δ < (cS * (1 - cF)) / (Lfix * (γ * Lfix * Lℓ) * (cS + γ * L)) := by
  by_cases hne : minimizerSet φ ≠ univ
  · have hsL : s ≤ L :=
      quadraticGrowth_le_lipschitz_of_minimizerSet_ne_univ hL.le hφ_diff hU hφ_lip hqg hne
    refine ⟨qgAveragedParam γ L, qgAveragedParam_mem_Ioo hL hγ, qgSubregParam γ s,
      (one_lt_qgSubregParam_of_le hs hL hsL hγ).le,
      norm_averaged_reducedStep_le hL hγ.1 hφ_diff hφ_conv hφ_lip,
      infDist_minimizerSet_le_qgSubregParam_mul_norm hγ.1 hs hφ_diff hφ_conv hU hqg, ?_⟩
    dsimp only
    rw [qgContractionMargin_eq_averaged_subreg]
    refine ⟨qgContractionMargin_mem_Ioo_of_le hs hL hsL hγ, ?_⟩
    rwa [← qgTimescaleBound_eq_interconnection_bound]
  · push Not at hne
    have hgrad0 : ∀ u : EU, gradient φ u = 0 := fun u ↦ by
      have hu : u ∈ {w : EU | gradient φ w = 0} := by
        rw [← minimizerSet_eq_zero_locus_gradient hφ_diff hφ_conv, hne]
        exact mem_univ u
      exact hu
    have hA : 0 < Lfix * (γ * Lfix * Lℓ) := by
      have hγ0 : 0 < γ := hγ.1
      positivity
    have hLR : 0 < γ * L := mul_pos hγ.1 hL
    rw [qgTimescaleBound_eq_interconnection_bound] at hδ
    obtain ⟨cS', hcS'_mem, _, hδ'⟩ := exists_strict_contractionMargin_of_lt_barDelta
      (qgContractionMargin_mem_Ioc hs hL hγ) hA hLR hδ0 hδ
    let θ : ℝ := 1 - (1 - cS') ^ 2
    have h1cS' : 0 < 1 - cS' := sub_pos.mpr hcS'_mem.2
    have h1cS'_lt : 1 - cS' < 1 := sub_lt_self 1 hcS'_mem.1
    have hθ_pos : 0 < θ := by
      dsimp [θ]
      nlinarith
    have hθ_lt : θ < 1 := by
      dsimp [θ]
      nlinarith [sq_pos_of_pos h1cS']
    let α : ℝ := 1 / (1 + θ)
    have hα_mem : α ∈ Ioo 0 1 := by
      dsimp [α]
      exact ⟨by positivity, div_lt_one (by linarith) |>.mpr (by linarith)⟩
    refine ⟨α, hα_mem, 1, le_rfl, ?_, ?_, ?_⟩
    · intro u v
      simp [hgrad0]
    · intro u
      rw [hne, Metric.infDist_zero_of_mem (mem_univ u)]
      simp [hgrad0]
    · dsimp only
      have hratio : (1 - α) / (α * 1 ^ 2) = θ := by
        dsimp [α]
        have h1θ : 1 + θ ≠ 0 := by linarith
        field_simp
        ring
      have hcS_eq : 1 - Real.sqrt (1 - (1 - α) / (α * 1 ^ 2)) = cS' := by
        rw [hratio]
        have hrad : 1 - θ = (1 - cS') ^ 2 := by dsimp [θ]; ring
        rw [hrad, Real.sqrt_sq h1cS'.le]
        ring
      rw [hcS_eq]
      exact ⟨hcS'_mem, hδ'⟩

end ConvexQuadraticGrowth

/-! ### Part 4: Symmetric Quadratic Cost Benchmarks (PD and Rank-Deficient PSD) -/

section QuadraticBenchmarks

/-- Symmetric quadratic cost `\ell(z) = \frac{1}{2} \langle Q z, z \rangle + \langle b, z \rangle`
on `EuclideanSpace ℝ (Fin m)`. -/
def quadraticCost {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * ⟪Q.toEuclideanLin z, z⟫_ℝ + ⟪b, z⟫_ℝ

/-- Defining formula for `quadraticCost`. -/
theorem quadraticCost_def {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin m)) :
    quadraticCost Q b z = (1 / 2 : ℝ) * ⟪Q.toEuclideanLin z, z⟫_ℝ + ⟪b, z⟫_ℝ := by
  rfl

/-- `quadraticCost Q b` vanishes at the origin. -/
@[simp, grind =]
theorem quadraticCost_zero {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    quadraticCost Q b 0 = 0 := by
  simp [quadraticCost]

/-- Coordinate dot-product representation `(1 / 2) * (z ⬝ᵥ (Q *ᵥ z)) + z ⬝ᵥ b` of
`quadraticCost Q b z`. -/
theorem quadraticCost_eq_dotProduct {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin m)) :
    quadraticCost Q b z = (1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (Q *ᵥ z.ofLp)) + z.ofLp ⬝ᵥ b.ofLp := by
  simp only [quadraticCost_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, dotProduct]

private lemma inner_toEuclideanLin_symm {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.IsSymm) (x y : EuclideanSpace ℝ (Fin m)) :
    ⟪Q.toEuclideanLin x, y⟫_ℝ = ⟪x, Q.toEuclideanLin y⟫_ℝ := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Matrix.mulVec, dotProduct]
  calc
    ∑ i, y.ofLp i * ∑ j, Q i j * x.ofLp j
      = ∑ i, ∑ j, y.ofLp i * (Q i j * x.ofLp j) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum ..
    _ = ∑ j, ∑ i, (Q j i * y.ofLp i) * x.ofLp j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [(hQ.apply j i)]
        ring
    _ = ∑ j, (∑ i, Q j i * y.ofLp i) * x.ofLp j := by
        refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul ..).symm

/-- Exact second-order Taylor expansion of `quadraticCost Q b` for symmetric `Q`:
`quadraticCost Q b y - quadraticCost Q b z = ⟪Q z + b, y - z⟫ + (1 / 2) * ⟪Q (y - z), y - z⟫`. -/
theorem quadraticCost_sub_eq {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.IsSymm)
    (b z y : EuclideanSpace ℝ (Fin m)) :
    quadraticCost Q b y - quadraticCost Q b z =
      ⟪Q.toEuclideanLin z + b, y - z⟫_ℝ +
        (1 / 2 : ℝ) * ⟪Q.toEuclideanLin (y - z), y - z⟫_ℝ := by
  set d := y - z
  have hy : y = z + d := by dsimp [d]; abel
  rw [hy, quadraticCost_def, quadraticCost_def, map_add, inner_add_left, inner_add_right,
    inner_add_right, inner_add_right, inner_add_left]
  have hsym : ⟪Q.toEuclideanLin d, z⟫_ℝ = ⟪Q.toEuclideanLin z, d⟫_ℝ := by
    rw [inner_toEuclideanLin_symm hQ d z, real_inner_comm]
  rw [hsym]
  ring

/-- Pointwise gradient `HasGradientAt (quadraticCost Q b) (Q.toEuclideanLin z + b) z` for
symmetric `Q`. -/
theorem hasGradientAt_quadraticCost {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.IsSymm)
    (b z : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (quadraticCost Q b) (Q.toEuclideanLin z + b) z := by
  rw [hasGradientAt_iff_isLittleO]
  let A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    Q.toEuclideanLin.toContinuousLinearMap
  have hrem : ∀ y : EuclideanSpace ℝ (Fin m),
      quadraticCost Q b y - quadraticCost Q b z - ⟪Q.toEuclideanLin z + b, y - z⟫_ℝ =
        (1 / 2 : ℝ) * ⟪A (y - z), y - z⟫_ℝ := fun y ↦ by
    have hsub := quadraticCost_sub_eq hQ b z y
    dsimp [A]
    linarith
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hcont : Continuous fun y : EuclideanSpace ℝ (Fin m) ↦ (1 / 2 : ℝ) * ‖A‖ * ‖y - z‖ :=
    continuous_const.mul (continuous_id.sub continuous_const).norm
  have htend : Tendsto (fun y : EuclideanSpace ℝ (Fin m) ↦ (1 / 2 : ℝ) * ‖A‖ * ‖y - z‖)
      (𝓝 z) (𝓝 0) := by
    simpa using hcont.tendsto z
  filter_upwards [htend.eventually (Iio_mem_nhds hc)] with y hy
  rw [hrem y, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hcs : (1 / 2 : ℝ) * |⟪A (y - z), y - z⟫_ℝ| ≤
      ((1 / 2 : ℝ) * ‖A‖ * ‖y - z‖) * ‖y - z‖ := by
    have h1 := (abs_real_inner_le_norm (A (y - z)) (y - z)).trans
      (mul_le_mul_of_nonneg_right (A.le_opNorm (y - z)) (norm_nonneg _))
    nlinarith
  exact hcs.trans (mul_le_mul_of_nonneg_right (Set.mem_Iio.mp hy).le (norm_nonneg _))

/-- `quadraticCost Q b` is globally Fréchet differentiable for every symmetric matrix `Q`. -/
theorem differentiable_quadraticCost {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.IsSymm)
    (b : EuclideanSpace ℝ (Fin m)) :
    Differentiable ℝ (quadraticCost Q b) :=
  fun z ↦ (hasGradientAt_quadraticCost hQ b z).differentiableAt

/-- Exact gradient formula `gradient (quadraticCost Q b) z = Q.toEuclideanLin z + b` for symmetric
`Q`. -/
@[simp, grind =]
theorem gradient_quadraticCost {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.IsSymm)
    (b z : EuclideanSpace ℝ (Fin m)) :
    gradient (quadraticCost Q b) z = Q.toEuclideanLin z + b :=
  (hasGradientAt_quadraticCost hQ b z).gradient

/-- Lipschitz continuity of `gradient (quadraticCost Q b)` with constant `L` whenever
`‖Q.toEuclideanLin.toContinuousLinearMap‖ ≤ L`. -/
theorem lipschitz_gradient_quadraticCost {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} {L : ℝ}
    (hQ : Q.IsSymm) (hL : ‖Q.toEuclideanLin.toContinuousLinearMap‖ ≤ L)
    (b z z' : EuclideanSpace ℝ (Fin m)) :
    ‖gradient (quadraticCost Q b) z - gradient (quadraticCost Q b) z'‖ ≤ L * ‖z - z'‖ := by
  rw [gradient_quadraticCost hQ, gradient_quadraticCost hQ, add_sub_add_right_eq_sub, ← map_sub]
  exact (Q.toEuclideanLin.toContinuousLinearMap.le_opNorm (z - z')).trans
    (mul_le_mul_of_nonneg_right hL (norm_nonneg _))

/-- Strong convexity of `quadraticCost Q b` from the Rayleigh lower bound
`∀ w, s * ‖w‖ ^ 2 ≤ ⟪Q.toEuclideanLin w, w⟫_ℝ`. -/
theorem strongConvexOn_quadraticCost_of_rayleigh {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} {s : ℝ}
    (hQ : Q.IsSymm) (hs : ∀ w : EuclideanSpace ℝ (Fin m), s * ‖w‖ ^ 2 ≤ ⟪Q.toEuclideanLin w, w⟫_ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    StrongConvexOn univ s (quadraticCost Q b) := by
  rw [strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun z _ ↦ hasGradientAt_quadraticCost hQ b z)]
  intro z _ y _
  have hsub := quadraticCost_sub_eq hQ b z y
  have hray := hs (y - z)
  linarith

/-- Convexity of `quadraticCost Q b` from positive semidefiniteness
`∀ w, 0 ≤ ⟪Q.toEuclideanLin w, w⟫_ℝ`. -/
theorem convexOn_quadraticCost_of_psd {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.IsSymm)
    (hpsd : ∀ w : EuclideanSpace ℝ (Fin m), 0 ≤ ⟪Q.toEuclideanLin w, w⟫_ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    ConvexOn ℝ univ (quadraticCost Q b) := by
  rw [strongConvexOn_zero.symm]
  exact strongConvexOn_quadraticCost_of_rayleigh hQ (by simpa using hpsd) b

/-- Coordinate action of `(Matrix.diagonal d).toEuclideanLin` on `EuclideanSpace ℝ (Fin m)`. -/
@[simp, grind =]
theorem diagonal_toEuclideanLin_apply {m : ℕ} (d : Fin m → ℝ) (z : EuclideanSpace ℝ (Fin m))
    (i : Fin m) :
    ((Matrix.diagonal d).toEuclideanLin z).ofLp i = d i * z.ofLp i := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

/-- Rayleigh inner product for `Matrix.diagonal d` on `EuclideanSpace ℝ (Fin m)`. -/
theorem inner_diagonal_toEuclideanLin {m : ℕ} (d : Fin m → ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    ⟪(Matrix.diagonal d).toEuclideanLin z, z⟫_ℝ = ∑ i, d i * (z.ofLp i) ^ 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, diagonal_toEuclideanLin_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Operator-norm bound `‖(Matrix.diagonal d).toEuclideanLin.toContinuousLinearMap‖ ≤ L` when
`|d i| ≤ L` (`0 ≤ L`). -/
theorem opNorm_diagonal_toEuclideanLin_le {m : ℕ} {d : Fin m → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hd : ∀ i : Fin m, |d i| ≤ L) :
    ‖(Matrix.diagonal d).toEuclideanLin.toContinuousLinearMap‖ ≤ L := by
  refine ContinuousLinearMap.opNorm_le_bound _ hL fun z ↦ ?_
  have hsq : ‖(Matrix.diagonal d).toEuclideanLin z‖ ^ 2 ≤ (L * ‖z‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, diagonal_toEuclideanLin_apply, mul_pow]
    have hdi2 : (d i) ^ 2 ≤ L ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg hL] using hd i)
    exact mul_le_mul_of_nonneg_right hdi2 (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).mp hsq

/-- Gradient Lipschitz bound for `quadraticCost (Matrix.diagonal d) b` when `0 ≤ d i ≤ L`. -/
theorem lipschitz_gradient_quadraticCost_diagonal {m : ℕ} {d : Fin m → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hd0 : ∀ i : Fin m, 0 ≤ d i) (hdL : ∀ i : Fin m, d i ≤ L)
    (b z z' : EuclideanSpace ℝ (Fin m)) :
    ‖gradient (quadraticCost (Matrix.diagonal d) b) z -
        gradient (quadraticCost (Matrix.diagonal d) b) z'‖ ≤ L * ‖z - z'‖ :=
  lipschitz_gradient_quadraticCost (Matrix.isSymm_diagonal d)
    (opNorm_diagonal_toEuclideanLin_le hL fun i ↦ by rw [abs_of_nonneg (hd0 i)]; exact hdL i)
    b z z'

/-- `s`-strong convexity of `quadraticCost (Matrix.diagonal d) b` when `∀ i, s ≤ d i`. -/
theorem strongConvexOn_quadraticCost_diagonal {m : ℕ} {d : Fin m → ℝ} {s : ℝ}
    (hs : ∀ i : Fin m, s ≤ d i) (b : EuclideanSpace ℝ (Fin m)) :
    StrongConvexOn univ s (quadraticCost (Matrix.diagonal d) b) := by
  refine strongConvexOn_quadraticCost_of_rayleigh (Matrix.isSymm_diagonal d) (fun w ↦ ?_) b
  rw [inner_diagonal_toEuclideanLin, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right (hs i) (sq_nonneg _)

/-- Convexity of `quadraticCost (Matrix.diagonal d) b` when `∀ i, 0 ≤ d i`. -/
theorem convexOn_quadraticCost_diagonal {m : ℕ} {d : Fin m → ℝ}
    (hd0 : ∀ i : Fin m, 0 ≤ d i) (b : EuclideanSpace ℝ (Fin m)) :
    ConvexOn ℝ univ (quadraticCost (Matrix.diagonal d) b) := by
  rw [strongConvexOn_zero.symm]
  exact strongConvexOn_quadraticCost_diagonal hd0 b

/-- Explicit minimizer witness for `quadraticCost (Matrix.diagonal d) b` when `b` is orthogonal to
`ker (Matrix.diagonal d)` (`∀ i, d i = 0 → b i = 0`). -/
theorem nonempty_minimizerSet_quadraticCost_diagonal {m : ℕ} {d : Fin m → ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hd0 : ∀ i : Fin m, 0 ≤ d i)
    (hb : ∀ i : Fin m, d i = 0 → b.ofLp i = 0) :
    (minimizerSet (quadraticCost (Matrix.diagonal d) b)).Nonempty := by
  let uStar : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun i ↦ if d i = 0 then 0 else -b.ofLp i / d i
  refine ⟨uStar, ?_⟩
  rw [minimizerSet_eq_zero_locus_gradient
    (differentiable_quadraticCost (Matrix.isSymm_diagonal d) b)
    (convexOn_quadraticCost_diagonal hd0 b)]
  change gradient (quadraticCost (Matrix.diagonal d) b) uStar = 0
  rw [gradient_quadraticCost (Matrix.isSymm_diagonal d)]
  ext i
  simp only [PiLp.add_apply, PiLp.zero_apply, diagonal_toEuclideanLin_apply, uStar]
  split_ifs with hdi
  · simp [hdi, hb i hdi]
  · field_simp [hdi]
    ring

/-- Exact `s`-quadratic growth of a rank-deficient positive semidefinite diagonal quadratic cost
`quadraticCost (Matrix.diagonal d) b` whenever `0 ≤ d i`, `s ≤ d i` on all nonzero diagonal
entries, and `b ⊥ ker (Matrix.diagonal d)`. -/
theorem quadraticGrowth_quadraticCost_diagonal {m : ℕ} {d : Fin m → ℝ} {s : ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hd0 : ∀ i : Fin m, 0 ≤ d i)
    (hs : ∀ i : Fin m, d i ≠ 0 → s ≤ d i) (hb : ∀ i : Fin m, d i = 0 → b.ofLp i = 0)
    (z : EuclideanSpace ℝ (Fin m)) :
    s / 2 * Metric.infDist z (minimizerSet (quadraticCost (Matrix.diagonal d) b)) ^ 2 ≤
      quadraticCost (Matrix.diagonal d) b z -
        sInf (range (quadraticCost (Matrix.diagonal d) b)) := by
  let zProj : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun i ↦ if d i = 0 then z.ofLp i else -b.ofLp i / d i
  have hgrad_proj : (Matrix.diagonal d).toEuclideanLin zProj + b = 0 := by
    ext i
    simp only [PiLp.add_apply, PiLp.zero_apply, diagonal_toEuclideanLin_apply, zProj]
    split_ifs with hdi
    · simp [hdi, hb i hdi]
    · field_simp [hdi]
      ring
  have hzProj_mem : zProj ∈ minimizerSet (quadraticCost (Matrix.diagonal d) b) := by
    rw [minimizerSet_eq_zero_locus_gradient
      (differentiable_quadraticCost (Matrix.isSymm_diagonal d) b)
      (convexOn_quadraticCost_diagonal hd0 b)]
    change gradient (quadraticCost (Matrix.diagonal d) b) zProj = 0
    rwa [gradient_quadraticCost (Matrix.isSymm_diagonal d)]
  have hinf_le : Metric.infDist z (minimizerSet (quadraticCost (Matrix.diagonal d) b)) ≤
      ‖z - zProj‖ :=
    (Metric.infDist_le_dist_of_mem hzProj_mem).trans_eq (dist_eq_norm z zProj)
  have hsInf := sInf_range_eq_of_mem_minimizerSet hzProj_mem
  rw [hsInf]
  have hsub := quadraticCost_sub_eq (Matrix.isSymm_diagonal d) b zProj z
  rw [hgrad_proj, inner_zero_left, zero_add, inner_diagonal_toEuclideanLin] at hsub
  rw [hsub]
  by_cases hs0 : s ≤ 0
  · have h1 : s / 2 * Metric.infDist z (minimizerSet (quadraticCost (Matrix.diagonal d) b)) ^ 2 ≤
        0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    have h2 : 0 ≤ (1 / 2 : ℝ) * ∑ i, d i * ((z - zProj).ofLp i) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd0 i) (sq_nonneg _))
    exact h1.trans h2
  · push Not at hs0
    have hsq_dist : Metric.infDist z (minimizerSet (quadraticCost (Matrix.diagonal d) b)) ^ 2 ≤
        ‖z - zProj‖ ^ 2 :=
      sq_le_sq₀ Metric.infDist_nonneg (norm_nonneg _) |>.mpr hinf_le
    have hsum_bound : s * ‖z - zProj‖ ^ 2 ≤ ∑ i, d i * ((z - zProj).ofLp i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
      by_cases hdi : d i = 0
      · have hzero : (z - zProj).ofLp i = 0 := by simp [zProj, hdi]
        simp [hzero]
      · exact mul_le_mul_of_nonneg_right (hs i hdi) (sq_nonneg _)
    nlinarith

/-- Whenever `d i₀ = 0` for some coordinate `i₀` and `b ⊥ ker (Matrix.diagonal d)`,
`quadraticCost (Matrix.diagonal d) b` has distinct non-unique global minimizers. -/
theorem exists_distinct_minimizers_quadraticCost_diagonal {m : ℕ} {d : Fin m → ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hd0 : ∀ i : Fin m, 0 ≤ d i)
    (hb : ∀ i : Fin m, d i = 0 → b.ofLp i = 0) {i₀ : Fin m} (hi₀ : d i₀ = 0) :
    ∃ u₁ u₂ : EuclideanSpace ℝ (Fin m),
      u₁ ∈ minimizerSet (quadraticCost (Matrix.diagonal d) b) ∧
        u₂ ∈ minimizerSet (quadraticCost (Matrix.diagonal d) b) ∧ u₁ ≠ u₂ := by
  let u₁ : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun i ↦ if d i = 0 then 0 else -b.ofLp i / d i
  let u₂ : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun i ↦ if d i = 0 then 1 else -b.ofLp i / d i
  have hmem : ∀ c : ℝ, (WithLp.toLp 2 fun i ↦ if d i = 0 then c else -b.ofLp i / d i) ∈
      minimizerSet (quadraticCost (Matrix.diagonal d) b) := fun c ↦ by
    rw [minimizerSet_eq_zero_locus_gradient
      (differentiable_quadraticCost (Matrix.isSymm_diagonal d) b)
      (convexOn_quadraticCost_diagonal hd0 b)]
    change gradient (quadraticCost (Matrix.diagonal d) b) _ = 0
    rw [gradient_quadraticCost (Matrix.isSymm_diagonal d)]
    ext i
    simp only [PiLp.add_apply, PiLp.zero_apply, diagonal_toEuclideanLin_apply]
    split_ifs with hdi
    · simp [hdi, hb i hdi]
    · field_simp [hdi]
      ring
  refine ⟨u₁, u₂, hmem 0, hmem 1, fun heq ↦ ?_⟩
  have hcoord := congr_arg (fun w ↦ w.ofLp i₀) heq
  simp [u₁, u₂, hi₀] at hcoord

/-- Whenever `d i₀ = 0` for some coordinate `i₀`, `quadraticCost (Matrix.diagonal d) b` is NOT
`μ`-strongly convex for any `μ > 0`. -/
theorem not_strongConvexOn_quadraticCost_diagonal_of_zero_entry {m : ℕ} {d : Fin m → ℝ}
    (b : EuclideanSpace ℝ (Fin m)) {i₀ : Fin m} (hi₀ : d i₀ = 0) {μ : ℝ} (hμ : 0 < μ) :
    ¬ StrongConvexOn univ μ (quadraticCost (Matrix.diagonal d) b) := by
  intro hsc
  let e : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Pi.single i₀ 1)
  have he_norm_sq : ‖e‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i₀]
    · simp [e]
    · intro j _ hj
      simp [e, Pi.single_eq_of_ne hj]
    · intro habs
      exact absurd (Finset.mem_univ i₀) habs
  have hmono := (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun z _ ↦ hasGradientAt_quadraticCost (Matrix.isSymm_diagonal d) b z)).mp hsc 0 (mem_univ 0)
    e (mem_univ e)
  have hQe : (Matrix.diagonal d).toEuclideanLin e = 0 := by
    ext j
    simp only [diagonal_toEuclideanLin_apply, PiLp.zero_apply, e]
    by_cases hj : j = i₀
    · subst hj; simp [hi₀]
    · simp [Pi.single_eq_of_ne hj]
  simp [hQe, he_norm_sq] at hmono
  linarith

/-- Complete 3D positive-definite quadratic cost package for `d = ![μ₁, μ₂, μ₃]`
(`0 < μ₁ ≤ μ₂ ≤ μ₃`), establishing differentiability, `μ₁`-strong convexity, `μ₃`-Lipschitz
gradient, and existence/uniqueness of the global minimizer. -/
theorem positiveDefinite_fin3_quadraticCost_properties {μ₁ μ₂ μ₃ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ ≤ μ₂) (hμ₂₃ : μ₂ ≤ μ₃) (b : EuclideanSpace ℝ (Fin 3)) :
    let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![μ₁, μ₂, μ₃]
    Differentiable ℝ (quadraticCost Q b) ∧
      StrongConvexOn univ μ₁ (quadraticCost Q b) ∧
      (∀ z z' : EuclideanSpace ℝ (Fin 3),
        ‖gradient (quadraticCost Q b) z - gradient (quadraticCost Q b) z'‖ ≤ μ₃ * ‖z - z'‖) ∧
      (∃! uStar : EuclideanSpace ℝ (Fin 3),
        IsMinOn (quadraticCost Q b) univ uStar ∧ gradient (quadraticCost Q b) uStar = 0) := by
  have hμ₁₃ : μ₁ ≤ μ₃ := hμ₁₂.trans hμ₂₃
  have hμ₃ : 0 ≤ μ₃ := (hμ₁.trans_le hμ₁₃).le
  have hs : ∀ i : Fin 3, μ₁ ≤ (![μ₁, μ₂, μ₃] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> simp [hμ₁₂, hμ₁₃]
  have hd0 : ∀ i : Fin 3, 0 ≤ (![μ₁, μ₂, μ₃] : Fin 3 → ℝ) i :=
    fun i ↦ hμ₁.le.trans (hs i)
  have hdL : ∀ i : Fin 3, (![μ₁, μ₂, μ₃] : Fin 3 → ℝ) i ≤ μ₃ := by
    intro i; fin_cases i <;> simp [hμ₁₃, hμ₂₃]
  have hdiff := differentiable_quadraticCost (Matrix.isSymm_diagonal ![μ₁, μ₂, μ₃]) b
  have hsc := strongConvexOn_quadraticCost_diagonal hs b
  exact ⟨hdiff, hsc, lipschitz_gradient_quadraticCost_diagonal hμ₃ hd0 hdL b,
    existsUnique_minimizer_and_grad_eq_zero hμ₁ hdiff hsc⟩

/-- Complete 3D rank-deficient PSD quadratic cost package for `d = ![0, μ₁, μ₂]` (`0 < μ₁ ≤ μ₂`,
`b 0 = 0`), establishing differentiability, convexity, failure of strong convexity, `μ₂`-Lipschitz
gradient, non-unique minimizers, and exact `μ₁`-quadratic growth. -/
theorem rankDeficient_fin3_quadraticCost_properties {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ ≤ μ₂)
    {b : EuclideanSpace ℝ (Fin 3)} (hb0 : b.ofLp 0 = 0) :
    let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, μ₁, μ₂]
    Differentiable ℝ (quadraticCost Q b) ∧
      ConvexOn ℝ univ (quadraticCost Q b) ∧
      (∀ μ : ℝ, 0 < μ → ¬ StrongConvexOn univ μ (quadraticCost Q b)) ∧
      (∀ z z' : EuclideanSpace ℝ (Fin 3),
        ‖gradient (quadraticCost Q b) z - gradient (quadraticCost Q b) z'‖ ≤ μ₂ * ‖z - z'‖) ∧
      (minimizerSet (quadraticCost Q b)).Nonempty ∧
      (∃ u₁ u₂ : EuclideanSpace ℝ (Fin 3),
        u₁ ∈ minimizerSet (quadraticCost Q b) ∧
          u₂ ∈ minimizerSet (quadraticCost Q b) ∧ u₁ ≠ u₂) ∧
      (∀ z : EuclideanSpace ℝ (Fin 3),
        μ₁ / 2 * Metric.infDist z (minimizerSet (quadraticCost Q b)) ^ 2 ≤
          quadraticCost Q b z - sInf (range (quadraticCost Q b))) := by
  have hμ₂ : 0 ≤ μ₂ := (hμ₁.trans_le hμ₁₂).le
  have hd0 : ∀ i : Fin 3, 0 ≤ (![0, μ₁, μ₂] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> simp [hμ₁.le, hμ₂]
  have hdL : ∀ i : Fin 3, (![0, μ₁, μ₂] : Fin 3 → ℝ) i ≤ μ₂ := by
    intro i; fin_cases i <;> simp [hμ₁₂, hμ₂]
  have hs : ∀ i : Fin 3, (![0, μ₁, μ₂] : Fin 3 → ℝ) i ≠ 0 →
      μ₁ ≤ (![0, μ₁, μ₂] : Fin 3 → ℝ) i := by
    intro i hi
    fin_cases i
    · simp at hi
    · simp
    · simpa using hμ₁₂
  have hb : ∀ i : Fin 3, (![0, μ₁, μ₂] : Fin 3 → ℝ) i = 0 → b.ofLp i = 0 := by
    intro i hi
    fin_cases i
    · exact hb0
    · exfalso; exact hμ₁.ne' (by simpa using hi)
    · exfalso; exact (hμ₁.trans_le hμ₁₂).ne' (by simpa using hi)
  refine ⟨differentiable_quadraticCost (Matrix.isSymm_diagonal _) b,
    convexOn_quadraticCost_diagonal hd0 b,
    fun μ hμ ↦ not_strongConvexOn_quadraticCost_diagonal_of_zero_entry b (i₀ := 0) rfl hμ,
    lipschitz_gradient_quadraticCost_diagonal hμ₂ hd0 hdL b,
    nonempty_minimizerSet_quadraticCost_diagonal hd0 hb,
    exists_distinct_minimizers_quadraticCost_diagonal hd0 hb (i₀ := 0) rfl,
    quadraticGrowth_quadraticCost_diagonal hd0 hs hb⟩

end QuadraticBenchmarks

end Papers.arxiv_2608_02443
