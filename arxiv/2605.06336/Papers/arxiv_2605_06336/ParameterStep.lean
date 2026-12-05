module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toluwani Okunola, Mirjeta Pasha, Misha E.
   Kilmer, James G. Nagy, Eric de Sturler, "Nonlinear RMM-GKS for Large-Scale Dynamic and
   Streaming Inverse Problems with Uncertain Forward Operators", arXiv:2605.06336,
   https://arxiv.org/abs/2605.06336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Matrix.L2OpNorm
public import PaperLib.Optimization.Convex.WeightedInverse
public import PaperLib.Optimization.NonlinearProgramming.MeritFunction
public import PaperLib.Optimization.FirstOrder.WolfeLineSearch

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.EuclideanLin
import PaperLib.Analysis.Matrix.RayleighBound

/-!
# Damped Gauss–Newton Parameter Update and Line-Search Theory

Formalization of the parameter update (`alg:update_param`, Section 4.1) and Appendix A
(`assump:smoothness`, `assump:bounded`, `assump:gn`, `lem:lipschitz_grad`, `lem:gn_descent`,
`lem:gn_norm`, `lem:step_size`) of `arxiv.tex` (`arXiv:2605.06336`).

## Main declarations

* `Papers.arxiv_2605_06336.dataMisfit`, `Papers.arxiv_2605_06336.partialForwardOp`,
  `Papers.arxiv_2605_06336.partial2ForwardOp`, `Papers.arxiv_2605_06336.paramJacobian`,
  `Papers.arxiv_2605_06336.paramMisfitGrad`,
  `Papers.arxiv_2605_06336.hasGradientAt_dataMisfit`.
* `Papers.arxiv_2605_06336.dampedGaussNewtonMat`,
  `Papers.arxiv_2605_06336.gaussNewtonDir`,
  `Papers.arxiv_2605_06336.dampedGaussNewtonMat_posDef`,
  `Papers.arxiv_2605_06336.dampedGaussNewtonMat_loewner`.
* `Papers.arxiv_2605_06336.HasBoundedSecondDeriv`,
  `Papers.arxiv_2605_06336.HasBoundedOnBall`,
  `Papers.arxiv_2605_06336.HasLoewnerConditioning`.
* `Papers.arxiv_2605_06336.norm_forwardOp_sub_mulVec_le`,
  `Papers.arxiv_2605_06336.norm_partialForwardOp_sub_mulVec_le`,
  `Papers.arxiv_2605_06336.norm_paramMisfitGrad_sub_le_on_closedBall`,
  `Papers.arxiv_2605_06336.hasBoundedOnBall_add_radius`.
* `Papers.arxiv_2605_06336.exists_counterexample_lipschitzGrad_unsquared_CH`,
  `Papers.arxiv_2605_06336.exists_counterexample_lipschitzGrad_missing_dim`,
  `Papers.arxiv_2605_06336.exists_counterexample_lipschitzGrad_global`.
* `Papers.arxiv_2605_06336.loewner_inv_of_conditioning`,
  `Papers.arxiv_2605_06336.inner_grad_gaussNewtonDir_le`,
  `Papers.arxiv_2605_06336.norm_gaussNewtonDir_le`, `Papers.arxiv_2605_06336.armijoExpParam`,
  `Papers.arxiv_2605_06336.armijoStepParam`, `Papers.arxiv_2605_06336.armijoStepParam_spec`,
  `Papers.arxiv_2605_06336.satisfiesArmijo_armijoStepParam`,
  `Papers.arxiv_2605_06336.armijoStepParam_ge_alphaMin`,
  `Papers.arxiv_2605_06336.armijoStepParam_ge_alphaMin_of_norm_le`.
* `Papers.arxiv_2605_06336.exists_paramStep_witness_fin2`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2605.06336`):
* Section 4.1 (`\label{alg:update_param}`): `dataMisfit`, `partialForwardOp`, `paramJacobian`,
  `paramMisfitGrad`, `hasGradientAt_dataMisfit`, `dampedGaussNewtonMat`, `gaussNewtonDir`,
  `armijoExpParam`, `armijoStepParam`.
* Appendix A (`\label{assump:smoothness}`, `\label{assump:bounded}`, `\label{assump:gn}`):
  `HasBoundedSecondDeriv`, `HasBoundedOnBall`, `HasLoewnerConditioning`.
* Appendix A (`\label{lem:lipschitz_grad}`, `\label{lem:gn_descent}`, `\label{lem:gn_norm}`,
  `\label{lem:step_size}`): `norm_forwardOp_sub_mulVec_le`, `norm_partialForwardOp_sub_mulVec_le`,
  `norm_paramMisfitGrad_sub_le_on_closedBall`, `hasBoundedOnBall_add_radius`,
  `loewner_inv_of_conditioning`, `inner_grad_gaussNewtonDir_le`, `norm_gaussNewtonDir_le`,
  `armijoStepParam_spec`, `armijoStepParam_ge_alphaMin`, `armijoStepParam_ge_alphaMin_of_norm_le`.

See `Papers/arxiv_2605_06336/README.md` (`## Formalization Notes`) for details on the amended
closed-ball Lipschitz gradient bound in Lemma A.3 and trial-segment radius widening in Lemma A.6.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_06336

open Filter Metric Set

section ParameterStep

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder InnerProductSpace RealInnerProductSpace

/-! ### 1. Data Misfit, Operator Derivatives, Parameter Jacobian, and Gradient -/

section CoreDefs

variable {m n np : ℕ} (H : EuclideanSpace ℝ (Fin np) → Matrix (Fin m) (Fin n) ℝ)

/-- Nonlinear data-misfit objective
$\frac{1}{2}\|\mathbf{H}(\mathbf{p})\mathbf{u} - \mathbf{b}\|_2^2$. -/
def dataMisfit (b : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin np)) : ℝ := (1 / 2 : ℝ) * ‖(H p).toEuclideanLin u - b‖ ^ 2

theorem dataMisfit_def (b : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin n)) :
    dataMisfit H b u = fun p ↦ (1 / 2 : ℝ) * ‖(H p).toEuclideanLin u - b‖ ^ 2 := rfl

@[simp, grind =] theorem dataMisfit_apply (b : EuclideanSpace ℝ (Fin m))
    (u : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin np)) :
    dataMisfit H b u p = (1 / 2 : ℝ) * ‖(H p).toEuclideanLin u - b‖ ^ 2 := rfl

/-- Nonnegativity of `Papers.arxiv_2605_06336.dataMisfit`. -/
theorem dataMisfit_nonneg (b : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin np)) : 0 ≤ dataMisfit H b u p := by rw [dataMisfit_apply]; positivity

/-- First partial derivative $\partial \mathbf{H}(\mathbf{p}) / \partial p_i$. -/
def partialForwardOp (p : EuclideanSpace ℝ (Fin np)) (i : Fin np) : Matrix (Fin m) (Fin n) ℝ :=
  fderiv ℝ H p (EuclideanSpace.single i 1)

theorem partialForwardOp_def (p : EuclideanSpace ℝ (Fin np)) (i : Fin np) :
    partialForwardOp H p i = fderiv ℝ H p (EuclideanSpace.single i 1) := rfl

/-- Second partial derivative $\partial^2 \mathbf{H}(\mathbf{p}) / (\partial p_i \partial p_j)$. -/
def partial2ForwardOp (p : EuclideanSpace ℝ (Fin np)) (i j : Fin np) : Matrix (Fin m) (Fin n) ℝ :=
  fderiv ℝ (fun q ↦ partialForwardOp H q i) p (EuclideanSpace.single j 1)

theorem partial2ForwardOp_def (p : EuclideanSpace ℝ (Fin np)) (i j : Fin np) :
    partial2ForwardOp H p i j =
      fderiv ℝ (fun q ↦ partialForwardOp H q i) p (EuclideanSpace.single j 1) := rfl

/-- Parameter Jacobian whose $i$-th column is
$(\partial \mathbf{H}(\mathbf{p}) / \partial p_i)\mathbf{u}$. -/
def paramJacobian (u : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin np)) :
    Matrix (Fin m) (Fin np) ℝ := Matrix.of fun r i ↦ ((partialForwardOp H p i) *ᵥ u.ofLp) r

theorem paramJacobian_def (u : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin np)) :
    paramJacobian H u p = Matrix.of fun r i ↦ ((partialForwardOp H p i) *ᵥ u.ofLp) r := rfl

@[simp, grind =] theorem paramJacobian_apply (u : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin np)) (r : Fin m) (i : Fin np) :
    paramJacobian H u p r i = ((partialForwardOp H p i) *ᵥ u.ofLp) r := rfl

/-- Parameter gradient
$\mathbf{J}_{\mathbf{u}}(\mathbf{p})^{\top}(\mathbf{H}(\mathbf{p})\mathbf{u} - \mathbf{b})$. -/
def paramMisfitGrad (b : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin np)) : EuclideanSpace ℝ (Fin np) :=
  (EuclideanSpace.equiv (Fin np) ℝ).symm ((paramJacobian H u p)ᵀ *ᵥ ((H p *ᵥ u.ofLp) - b.ofLp))

theorem paramMisfitGrad_def (b : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin np)) : paramMisfitGrad H b u p =
      (EuclideanSpace.equiv (Fin np) ℝ).symm
        ((paramJacobian H u p)ᵀ *ᵥ ((H p *ᵥ u.ofLp) - b.ofLp)) := rfl

@[simp, grind =] theorem paramMisfitGrad_apply (b : EuclideanSpace ℝ (Fin m))
    (u : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin np)) (i : Fin np) :
    paramMisfitGrad H b u p i = ((paramJacobian H u p)ᵀ *ᵥ ((H p *ᵥ u.ofLp) - b.ofLp)) i := rfl

private lemma euclideanSpace_eq_sum_single (v : EuclideanSpace ℝ (Fin np)) :
    v = ∑ i : Fin np, v i • EuclideanSpace.single i 1 := by
  ext j; simp [EuclideanSpace.single, Pi.single_apply]

private noncomputable def evalMatrixCLM (u : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.mkContinuous {
    toFun := fun M ↦ M.toEuclideanLin u
    map_add' := fun M₁ M₂ ↦ by ext r; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    map_smul' := fun c M ↦ by ext r; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply] }
    ‖u‖ fun M ↦ (Matrix.l2_opNorm_mulVec M u).trans_eq (mul_comm _ _)

private lemma inner_toEuclideanLin_eq_dotProduct_rect {m' n' : Type*} [Fintype m'] [Fintype n']
    [DecidableEq n'] (A : Matrix m' n' ℝ) (x : EuclideanSpace ℝ m') (y : EuclideanSpace ℝ n') :
    ⟪x, A.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ A *ᵥ y.ofLp := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm]

/-- Component formula for `Papers.arxiv_2605_06336.paramMisfitGrad`. -/
theorem paramMisfitGrad_apply_eq_inner (b : EuclideanSpace ℝ (Fin m))
    (u : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin np)) (i : Fin np) :
    paramMisfitGrad H b u p i =
      ⟪(partialForwardOp H p i).toEuclideanLin u, (H p).toEuclideanLin u - b⟫_ℝ := by
  rw [paramMisfitGrad_apply, Matrix.mulVec, dotProduct, real_inner_comm,
    inner_toEuclideanLin_eq_dotProduct_rect]
  simp only [Matrix.transpose_apply, paramJacobian_apply, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, dotProduct]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  change ((partialForwardOp H p i) *ᵥ u.ofLp) r * ((H p *ᵥ u.ofLp) r - b.ofLp r) =
    ((H p *ᵥ u.ofLp) r - b.ofLp r) * ((partialForwardOp H p i) *ᵥ u.ofLp) r; ring

/-- **Exact gradient of `Papers.arxiv_2605_06336.dataMisfit`**: whenever `H` is Fréchet
differentiable at `p`, `dataMisfit H b u` has gradient `paramMisfitGrad H b u p` at `p`. -/
theorem hasGradientAt_dataMisfit {H : EuclideanSpace ℝ (Fin np) → Matrix (Fin m) (Fin n) ℝ}
    (b : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin n))
    {p : EuclideanSpace ℝ (Fin np)} (hH : DifferentiableAt ℝ H p) :
    HasGradientAt (dataMisfit H b u) (paramMisfitGrad H b u p) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let res := fun q ↦ (H q).toEuclideanLin u - b
  have hres := ((evalMatrixCLM u).hasFDerivAt.comp p hH.hasFDerivAt).sub_const b
  have hhalf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (res p)) (res p) :=
    ((hasStrictFDerivAt_norm_sq (res p)).hasFDerivAt.const_smul (1 / 2 : ℝ)).congr_fderiv
      (by ext w; simp [nsmul_eq_mul])
  refine (hhalf.comp p hres).congr_fderiv ?_
  ext v; simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
  have hlin : evalMatrixCLM u (fderiv ℝ H p v) = (paramJacobian H u p).toEuclideanLin v := by
    have hv_fd : fderiv ℝ H p v = ∑ i : Fin np, v i • partialForwardOp H p i := by
      conv_lhs => rw [euclideanSpace_eq_sum_single v, map_sum]
      simp only [map_smul, partialForwardOp_def]
    rw [hv_fd, map_sum]; ext r
    simp only [evalMatrixCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, paramJacobian_apply,
      WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_smul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hlin, inner_toEuclideanLin_eq_dotProduct_rect, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp only [star_trivial, paramMisfitGrad_def, EuclideanSpace.equiv, res]; rfl

/-- `dataMisfit H b u` is differentiable at `p` whenever `H` is differentiable at `p`. -/
theorem differentiableAt_dataMisfit {H : EuclideanSpace ℝ (Fin np) → Matrix (Fin m) (Fin n) ℝ}
    (b : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin n))
    {p : EuclideanSpace ℝ (Fin np)} (hH : DifferentiableAt ℝ H p) :
    DifferentiableAt ℝ (dataMisfit H b u) p := (hasGradientAt_dataMisfit b u hH).differentiableAt

/-! ### 2. Damped Gauss–Newton Matrix and Search Direction -/

/-- Damped Gauss–Newton matrix
$\mathbf{J}_{\mathbf{u}}(\mathbf{p})^{\top}\mathbf{J}_{\mathbf{u}}(\mathbf{p}) + \mu\mathbf{I}$. -/
def dampedGaussNewtonMat (u : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin np))
    (mu : ℝ) : Matrix (Fin np) (Fin np) ℝ :=
  (paramJacobian H u p)ᵀ * paramJacobian H u p + mu • 1

theorem dampedGaussNewtonMat_def (u : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin np))
    (mu : ℝ) :
    dampedGaussNewtonMat H u p mu = (paramJacobian H u p)ᵀ * paramJacobian H u p + mu • 1 := rfl

@[simp, grind =] theorem dampedGaussNewtonMat_apply (u : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin np)) (mu : ℝ) :
    dampedGaussNewtonMat H u p mu = (paramJacobian H u p)ᵀ * paramJacobian H u p + mu • 1 := rfl

/-- Symmetry (`IsHermitian`) of `Papers.arxiv_2605_06336.dampedGaussNewtonMat`. -/
theorem dampedGaussNewtonMat_isHermitian (u : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin np)) (mu : ℝ) : (dampedGaussNewtonMat H u p mu).IsHermitian :=
  (Matrix.posSemidef_transpose_mul_self (paramJacobian H u p)).isHermitian.add
    (Matrix.isHermitian_one.smul (IsSelfAdjoint.all mu))

/-- Positive semidefiniteness of `Papers.arxiv_2605_06336.dampedGaussNewtonMat` for `0 ≤ mu`. -/
theorem dampedGaussNewtonMat_posSemidef (u : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin np)) {mu : ℝ} (hmu : 0 ≤ mu) :
    (dampedGaussNewtonMat H u p mu).PosSemidef :=
  (Matrix.posSemidef_transpose_mul_self (paramJacobian H u p)).add (Matrix.PosSemidef.one.smul hmu)

/-- Positive definiteness of `Papers.arxiv_2605_06336.dampedGaussNewtonMat` for `0 < mu`. -/
theorem dampedGaussNewtonMat_posDef (u : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin np)) {mu : ℝ} (hmu : 0 < mu) :
    (dampedGaussNewtonMat H u p mu).PosDef :=
  Matrix.PosDef.posSemidef_add (Matrix.posSemidef_transpose_mul_self (paramJacobian H u p))
    (Matrix.PosDef.one.smul hmu)

/-- Loewner lower bound `mu • 1 ≤ dampedGaussNewtonMat H u p mu`. -/
theorem le_dampedGaussNewtonMat (u : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin np))
    (mu : ℝ) : mu • (1 : Matrix (Fin np) (Fin np) ℝ) ≤ dampedGaussNewtonMat H u p mu := by
  rw [Matrix.le_iff, dampedGaussNewtonMat_apply, add_sub_cancel_right]
  exact Matrix.posSemidef_transpose_mul_self (paramJacobian H u p)

/-- Loewner upper bound `dampedGaussNewtonMat H u p mu ≤ (‖paramJacobian H u p‖ ^ 2 + mu) • 1`.
-/
theorem dampedGaussNewtonMat_le (u : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin np))
    (mu : ℝ) : dampedGaussNewtonMat H u p mu ≤
      (‖paramJacobian H u p‖ ^ 2 + mu) • (1 : Matrix (Fin np) (Fin np) ℝ) := by
  let J := paramJacobian H u p
  rw [Matrix.le_iff, dampedGaussNewtonMat_apply,
    show (‖J‖ ^ 2 + mu) • (1 : Matrix (Fin np) (Fin np) ℝ) - (Jᵀ * J + mu • 1) =
      ‖J‖ ^ 2 • 1 - Jᵀ * J by rw [add_smul]; abel]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((Matrix.isHermitian_one.smul (IsSelfAdjoint.all (‖J‖ ^ 2))).sub
      (Matrix.posSemidef_transpose_mul_self J).isHermitian) fun x ↦ ?_
  let xe : EuclideanSpace ℝ (Fin np) := (EuclideanSpace.equiv (Fin np) ℝ).symm x
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec J xe) 2
  have hdot_J : star x ⬝ᵥ (Jᵀ * J) *ᵥ x =
      ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (J *ᵥ xe.ofLp)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, star_trivial, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]; simp [dotProduct, sq, xe]
  have hdot_I : star x ⬝ᵥ (‖J‖ ^ 2 • (1 : Matrix (Fin np) (Fin np) ℝ)) *ᵥ x =
      ‖J‖ ^ 2 * ‖xe‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]; simp [dotProduct, sq, xe]
  rw [Matrix.sub_mulVec, dotProduct_sub, hdot_I, hdot_J, mul_pow] at *; linarith

/-- Two-sided Loewner conditioning of `Papers.arxiv_2605_06336.dampedGaussNewtonMat`. -/
theorem dampedGaussNewtonMat_loewner (u : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin np)) (mu : ℝ) :
    mu • (1 : Matrix (Fin np) (Fin np) ℝ) ≤ dampedGaussNewtonMat H u p mu ∧
      dampedGaussNewtonMat H u p mu ≤
        (‖paramJacobian H u p‖ ^ 2 + mu) • (1 : Matrix (Fin np) (Fin np) ℝ) :=
  ⟨le_dampedGaussNewtonMat H u p mu, dampedGaussNewtonMat_le H u p mu⟩

omit H in
/-- Damped Gauss–Newton search direction $\mathbf{d} = -\mathbf{J}^{-1}\mathbf{g}$. -/
def gaussNewtonDir (J : Matrix (Fin np) (Fin np) ℝ) (g : EuclideanSpace ℝ (Fin np)) :
    EuclideanSpace ℝ (Fin np) := -(EuclideanSpace.equiv (Fin np) ℝ).symm (J⁻¹ *ᵥ g.ofLp)

omit H in
theorem gaussNewtonDir_def (J : Matrix (Fin np) (Fin np) ℝ) (g : EuclideanSpace ℝ (Fin np)) :
    gaussNewtonDir J g = -(EuclideanSpace.equiv (Fin np) ℝ).symm (J⁻¹ *ᵥ g.ofLp) := rfl

omit H in @[simp, grind =]
theorem gaussNewtonDir_zero (J : Matrix (Fin np) (Fin np) ℝ) :
    gaussNewtonDir J 0 = 0 := by simp [gaussNewtonDir_def]

omit H in
/-- When `J` is positive definite, `J.toEuclideanLin (gaussNewtonDir J g) = -g`. -/
theorem toEuclideanLin_gaussNewtonDir {J : Matrix (Fin np) (Fin np) ℝ} (hJ : J.PosDef)
    (g : EuclideanSpace ℝ (Fin np)) : J.toEuclideanLin (gaussNewtonDir J g) = -g := by
  ext i
  simp only [gaussNewtonDir_def, map_neg, PiLp.neg_apply, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply]
  have hmul : J * J⁻¹ = 1 :=
    Matrix.mul_nonsing_inv J ((Matrix.isUnit_iff_isUnit_det J).mp hJ.isUnit)
  have hof : ((EuclideanSpace.equiv (Fin np) ℝ).symm (J⁻¹ *ᵥ g.ofLp)).ofLp = J⁻¹ *ᵥ g.ofLp := rfl
  rw [hof, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]

/-! ### 3. Regularity, Ball Boundedness, and Conditioning Predicates -/

/-- Second-order smoothness and uniform derivative bounds on $\mathbf{H}$ (`assump:smoothness`). -/
def HasBoundedSecondDeriv (C_H C_HH : ℝ) : Prop :=
  ContDiff ℝ 2 H ∧ 0 < C_H ∧ 0 < C_HH ∧
    (∀ p i, ‖partialForwardOp H p i‖ ≤ C_H) ∧ (∀ p i j, ‖partial2ForwardOp H p i j‖ ≤ C_HH)

theorem hasBoundedSecondDeriv_def (C_H C_HH : ℝ) :
    HasBoundedSecondDeriv H C_H C_HH = (ContDiff ℝ 2 H ∧ 0 < C_H ∧ 0 < C_HH ∧
      (∀ p i, ‖partialForwardOp H p i‖ ≤ C_H) ∧
      (∀ p i j, ‖partial2ForwardOp H p i j‖ ≤ C_HH)) := rfl

@[simp, grind =] theorem hasBoundedSecondDeriv_iff
    {H : EuclideanSpace ℝ (Fin np) → Matrix (Fin m) (Fin n) ℝ} {C_H C_HH : ℝ} :
    HasBoundedSecondDeriv H C_H C_HH ↔ ContDiff ℝ 2 H ∧ 0 < C_H ∧ 0 < C_HH ∧
      (∀ p i, ‖partialForwardOp H p i‖ ≤ C_H) ∧
      (∀ p i j, ‖partial2ForwardOp H p i j‖ ≤ C_HH) := Iff.rfl

/-- Operator-norm bound on a centered closed ball of radius `R_p` (`assump:bounded`). -/
def HasBoundedOnBall (R_p C_Hop : ℝ) : Prop :=
  0 < R_p ∧ 0 < C_Hop ∧ ∀ p, ‖p‖ ≤ R_p → ‖H p‖ ≤ C_Hop

theorem hasBoundedOnBall_def (R_p C_Hop : ℝ) :
    HasBoundedOnBall H R_p C_Hop = (0 < R_p ∧ 0 < C_Hop ∧ ∀ p, ‖p‖ ≤ R_p → ‖H p‖ ≤ C_Hop) := rfl

@[simp, grind =] theorem hasBoundedOnBall_iff
    {H : EuclideanSpace ℝ (Fin np) → Matrix (Fin m) (Fin n) ℝ} {R_p C_Hop : ℝ} :
    HasBoundedOnBall H R_p C_Hop ↔ 0 < R_p ∧ 0 < C_Hop ∧ ∀ p, ‖p‖ ≤ R_p → ‖H p‖ ≤ C_Hop := Iff.rfl

omit H in
/-- Uniform two-sided Loewner conditioning for a sequence of damped Gauss–Newton matrices
(`assump:gn`). -/
def HasLoewnerConditioning (J_p : ℕ → Matrix (Fin np) (Fin np) ℝ) (gammaMin gammaMax : ℝ) :
    Prop := 0 < gammaMin ∧ gammaMin ≤ gammaMax ∧
  ∀ k, (J_p k).IsHermitian ∧ gammaMin • 1 ≤ J_p k ∧ J_p k ≤ gammaMax • 1

omit H in theorem hasLoewnerConditioning_def (J_p : ℕ → Matrix (Fin np) (Fin np) ℝ)
    (gammaMin gammaMax : ℝ) : HasLoewnerConditioning J_p gammaMin gammaMax = (0 < gammaMin ∧
      gammaMin ≤ gammaMax ∧ ∀ k, (J_p k).IsHermitian ∧ gammaMin • 1 ≤ J_p k ∧
        J_p k ≤ gammaMax • 1) := rfl

omit H in @[simp, grind =] theorem hasLoewnerConditioning_iff
    {J_p : ℕ → Matrix (Fin np) (Fin np) ℝ} {gammaMin gammaMax : ℝ} :
    HasLoewnerConditioning J_p gammaMin gammaMax ↔ 0 < gammaMin ∧ gammaMin ≤ gammaMax ∧
      ∀ k, (J_p k).IsHermitian ∧ gammaMin • 1 ≤ J_p k ∧ J_p k ≤ gammaMax • 1 := Iff.rfl

end CoreDefs

/-! ### 4. Lipschitz Gradient Bound and Radius Widening -/

private lemma sum_abs_le_sqrt_card_mul_norm {np : ℕ} (v : EuclideanSpace ℝ (Fin np)) :
    ∑ i : Fin np, |v i| ≤ Real.sqrt np * ‖v‖ := by
  let ones : EuclideanSpace ℝ (Fin np) := WithLp.toLp 2 (fun _ : Fin np ↦ (1 : ℝ))
  let absV : EuclideanSpace ℝ (Fin np) := WithLp.toLp 2 (fun i : Fin np ↦ |v i|)
  have hinner : ⟪ones, absV⟫_ℝ = ∑ i : Fin np, |v i| := by simp [ones, absV, PiLp.inner_apply]
  have hones : ‖ones‖ = Real.sqrt np := by rw [EuclideanSpace.norm_eq]; simp [ones]
  have habsV : ‖absV‖ = ‖v‖ := by rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; simp [absV]
  simpa only [hinner, hones, habsV] using real_inner_le_norm ones absV

private lemma norm_op_le_sqrt_card_mul {np : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : EuclideanSpace ℝ (Fin np) →L[ℝ] F) {C : ℝ} (hC : 0 ≤ C)
    (hbasis : ∀ i : Fin np, ‖L (EuclideanSpace.single i 1)‖ ≤ C) : ‖L‖ ≤ Real.sqrt np * C := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _) hC) fun v ↦ ?_
  calc ‖L v‖
      = ‖∑ i : Fin np, v i • L (EuclideanSpace.single i 1)‖ := by
          conv_lhs => rw [euclideanSpace_eq_sum_single v, map_sum]; simp [map_smul]
    _ ≤ ∑ i : Fin np, |v i| * ‖L (EuclideanSpace.single i 1)‖ :=
          (norm_sum_le _ _).trans_eq (by simp [norm_smul, Real.norm_eq_abs])
    _ ≤ (∑ i : Fin np, |v i|) * C := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hbasis i) (abs_nonneg _)
    _ ≤ Real.sqrt np * C * ‖v‖ :=
          (mul_le_mul_of_nonneg_right (sum_abs_le_sqrt_card_mul_norm v) hC).trans_eq (by ring)

/-- Mean-value operator-norm difference bound for $\mathbf{H}$ under `HasBoundedSecondDeriv`. -/
theorem norm_forwardOp_sub_le {m n np : ℕ}
    {H : EuclideanSpace ℝ (Fin np) → Matrix (Fin m) (Fin n) ℝ} {C_H C_HH : ℝ}
    (hH : HasBoundedSecondDeriv H C_H C_HH) (p₁ p₂ : EuclideanSpace ℝ (Fin np)) :
    ‖H p₁ - H p₂‖ ≤ Real.sqrt np * C_H * ‖p₁ - p₂‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun p _ ↦ (hH.1.differentiable (by norm_num)) p)
    (fun p _ ↦ norm_op_le_sqrt_card_mul (fderiv ℝ H p) hH.2.1.le (hH.2.2.2.1 p))
    (mem_univ p₂) (mem_univ p₁)

/-- Mean-value Euclidean bound on `(H p₁ - H p₂) *ᵥ u.ofLp` under `HasBoundedSecondDeriv`. -/
theorem norm_forwardOp_sub_mulVec_le {m n np : ℕ}
    {H : EuclideanSpace ℝ (Fin np) → Matrix (Fin m) (Fin n) ℝ} {C_H C_HH : ℝ}
    (hH : HasBoundedSecondDeriv H C_H C_HH) (u : EuclideanSpace ℝ (Fin n))
    (p₁ p₂ : EuclideanSpace ℝ (Fin np)) :
    ‖(EuclideanSpace.equiv (Fin m) ℝ).symm ((H p₁ - H p₂) *ᵥ u.ofLp)‖ ≤
      Real.sqrt np * C_H * ‖u‖ * ‖p₁ - p₂‖ :=
  (Matrix.l2_opNorm_mulVec _ u).trans
    ((mul_le_mul_of_nonneg_right (norm_forwardOp_sub_le hH p₁ p₂) (norm_nonneg u)).trans_eq
      (by ring))

/-- Mean-value operator-norm difference bound for `partialForwardOp H · i`. -/
theorem norm_partialForwardOp_sub_le {m n np : ℕ}
    {H : EuclideanSpace ℝ (Fin np) → Matrix (Fin m) (Fin n) ℝ} {C_H C_HH : ℝ}
    (hH : HasBoundedSecondDeriv H C_H C_HH) (i : Fin np)
    (p₁ p₂ : EuclideanSpace ℝ (Fin np)) :
    ‖partialForwardOp H p₁ i - partialForwardOp H p₂ i‖ ≤ Real.sqrt np * C_HH * ‖p₁ - p₂‖ := by
  have hdiff_fd : Differentiable ℝ (fderiv ℝ H) :=
    (hH.1.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun p _ ↦ (hdiff_fd p).clm_apply (differentiableAt_const (EuclideanSpace.single i 1)))
    (fun p _ ↦ norm_op_le_sqrt_card_mul (fderiv ℝ (fun q ↦ partialForwardOp H q i) p)
      hH.2.2.1.le (fun j ↦ hH.2.2.2.2 p i j)) (mem_univ p₂) (mem_univ p₁)

/-- Mean-value Euclidean bound on `(partialForwardOp H p₁ i - partialForwardOp H p₂ i) *ᵥ u.ofLp`
under `HasBoundedSecondDeriv`. -/
theorem norm_partialForwardOp_sub_mulVec_le {m n np : ℕ}
    {H : EuclideanSpace ℝ (Fin np) → Matrix (Fin m) (Fin n) ℝ} {C_H C_HH : ℝ}
    (hH : HasBoundedSecondDeriv H C_H C_HH) (u : EuclideanSpace ℝ (Fin n)) (i : Fin np)
    (p₁ p₂ : EuclideanSpace ℝ (Fin np)) :
    ‖(EuclideanSpace.equiv (Fin m) ℝ).symm
        ((partialForwardOp H p₁ i - partialForwardOp H p₂ i) *ᵥ u.ofLp)‖ ≤
      Real.sqrt np * C_HH * ‖u‖ * ‖p₁ - p₂‖ :=
  (Matrix.l2_opNorm_mulVec _ u).trans
    ((mul_le_mul_of_nonneg_right (norm_partialForwardOp_sub_le hH i p₁ p₂) (norm_nonneg u)).trans_eq
      (by ring))

private lemma inner_sub_inner_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d₁ d₂ r₁ r₂ : E) :
    ⟪d₁, r₁⟫_ℝ - ⟪d₂, r₂⟫_ℝ = (1 / 2 : ℝ) * (⟪d₁ + d₂, r₁ - r₂⟫_ℝ + ⟪d₁ - d₂, r₁ + r₂⟫_ℝ) := by
  rw [inner_add_left, inner_sub_right, inner_sub_right, inner_sub_left, inner_add_right,
    inner_add_right]; ring

/-- **Repaired Lipschitz gradient bound on closed balls (`lem:lipschitz_grad`)**: on
`Metric.closedBall 0 R_p`, `paramMisfitGrad H b u` is Lipschitz with constant
`np * (C_H ^ 2 * R_u ^ 2 + C_HH * R_u * (C_Hop * R_u + C_b))`. -/
theorem norm_paramMisfitGrad_sub_le_on_closedBall {m n np : ℕ}
    {H : EuclideanSpace ℝ (Fin np) → Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {u : EuclideanSpace ℝ (Fin n)}
    {C_H C_HH R_p C_Hop R_u C_b : ℝ}
    (hH : HasBoundedSecondDeriv H C_H C_HH) (hB : HasBoundedOnBall H R_p C_Hop)
    (hCb : 0 < C_b) (hb : ‖b‖ ≤ C_b) (hRu : 0 ≤ R_u) (hu : ‖u‖ ≤ R_u)
    {p₁ p₂ : EuclideanSpace ℝ (Fin np)}
    (hp₁ : p₁ ∈ Metric.closedBall 0 R_p) (hp₂ : p₂ ∈ Metric.closedBall 0 R_p) :
    ‖paramMisfitGrad H b u p₁ - paramMisfitGrad H b u p₂‖ ≤
      (np : ℝ) * (C_H ^ 2 * R_u ^ 2 + C_HH * R_u * (C_Hop * R_u + C_b)) * ‖p₁ - p₂‖ := by
  let r₁ := (H p₁).toEuclideanLin u - b; let r₂ := (H p₂).toEuclideanLin u - b
  have hr_bd : ∀ {q}, q ∈ Metric.closedBall 0 R_p →
      ‖(H q).toEuclideanLin u - b‖ ≤ C_Hop * R_u + C_b := fun hq ↦ (norm_sub_le _ _).trans
    (add_le_add ((Matrix.l2_opNorm_mulVec _ u).trans (mul_le_mul (hB.2.2 _ (by
      simpa [Metric.mem_closedBall, dist_zero_right] using hq)) hu (norm_nonneg u) hB.2.1.le)) hb)
  have hr_diff : ‖r₁ - r₂‖ ≤ Real.sqrt np * C_H * R_u * ‖p₁ - p₂‖ := by
    rw [show r₁ - r₂ = (EuclideanSpace.equiv (Fin m) ℝ).symm ((H p₁ - H p₂) *ᵥ u.ofLp) from by
      ext r; simp [r₁, r₂, Matrix.toLpLin_apply, Matrix.sub_mulVec]]
    exact (norm_forwardOp_sub_mulVec_le hH u p₁ p₂).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu (mul_nonneg (Real.sqrt_nonneg _) hH.2.1.le)) (norm_nonneg _))
  let K : ℝ := Real.sqrt np * (C_H ^ 2 * R_u ^ 2 + C_HH * R_u * (C_Hop * R_u + C_b)) * ‖p₁ - p₂‖
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg (mul_nonneg hH.2.2.1.le hRu)
      (add_nonneg (mul_nonneg hB.2.1.le hRu) hCb.le)))) (norm_nonneg _)
  have hcomp : ∀ i : Fin np, |(paramMisfitGrad H b u p₁ - paramMisfitGrad H b u p₂) i| ≤ K := by
    intro i
    let d₁ := (partialForwardOp H p₁ i).toEuclideanLin u
    let d₂ := (partialForwardOp H p₂ i).toEuclideanLin u
    have hd_bd : ∀ q, ‖(partialForwardOp H q i).toEuclideanLin u‖ ≤ C_H * R_u := fun q ↦
      (Matrix.l2_opNorm_mulVec _ u).trans (mul_le_mul (hH.2.2.2.1 q i) hu (norm_nonneg u) hH.2.1.le)
    have hd_diff : ‖d₁ - d₂‖ ≤ Real.sqrt np * C_HH * R_u * ‖p₁ - p₂‖ := by
      rw [show d₁ - d₂ = (EuclideanSpace.equiv (Fin m) ℝ).symm
          ((partialForwardOp H p₁ i - partialForwardOp H p₂ i) *ᵥ u.ofLp) from by
        ext r; simp [d₁, d₂, Matrix.toLpLin_apply, Matrix.sub_mulVec]]
      exact (norm_partialForwardOp_sub_mulVec_le hH u i p₁ p₂).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hu (mul_nonneg (Real.sqrt_nonneg _) hH.2.2.1.le))
        (norm_nonneg _))
    rw [PiLp.sub_apply, paramMisfitGrad_apply_eq_inner, paramMisfitGrad_apply_eq_inner,
      inner_sub_inner_symm d₁ d₂ r₁ r₂, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hadd_d : ‖d₁ + d₂‖ ≤ 2 * (C_H * R_u) :=
      (norm_add_le _ _).trans (by linarith [hd_bd p₁, hd_bd p₂])
    have hadd_r : ‖r₁ + r₂‖ ≤ 2 * (C_Hop * R_u + C_b) :=
      (norm_add_le _ _).trans (by linarith [hr_bd hp₁, hr_bd hp₂])
    calc (1 / 2 : ℝ) * |⟪d₁ + d₂, r₁ - r₂⟫_ℝ + ⟪d₁ - d₂, r₁ + r₂⟫_ℝ|
        ≤ (1 / 2 : ℝ) * (‖d₁ + d₂‖ * ‖r₁ - r₂‖ + ‖d₁ - d₂‖ * ‖r₁ + r₂‖) :=
            mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
              (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ((2 * (C_H * R_u)) * (Real.sqrt np * C_H * R_u * ‖p₁ - p₂‖) +
            (Real.sqrt np * C_HH * R_u * ‖p₁ - p₂‖) * (2 * (C_Hop * R_u + C_b))) :=
            mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul hadd_d hr_diff (norm_nonneg _)
              (mul_nonneg two_pos.le (mul_nonneg hH.2.1.le hRu)))
              (mul_le_mul hd_diff hadd_r (norm_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg
                (Real.sqrt_nonneg _) hH.2.2.1.le) hRu) (norm_nonneg _)))) (by norm_num)
      _ = K := by simp only [K]; ring
  have hsq : ‖paramMisfitGrad H b u p₁ - paramMisfitGrad H b u p₂‖ ^ 2 ≤
      (Real.sqrt np * K) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin np, ((paramMisfitGrad H b u p₁ - paramMisfitGrad H b u p₂) i) ^ 2
        ≤ ∑ _i : Fin np, K ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hcomp i) 2
      _ = (Real.sqrt np * K) ^ 2 := by
            simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg np)]
  exact (le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) hK) hsq).trans_eq (by
    simp only [K]; rw [← mul_assoc, ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg np)])

/-- Radius-widening lemma: `HasBoundedSecondDeriv H C_H C_HH` and `HasBoundedOnBall H R_p C_Hop`
imply `HasBoundedOnBall H (R_p + delta) (C_Hop + Real.sqrt np * C_H * delta)` for `0 ≤ delta`. -/
theorem hasBoundedOnBall_add_radius {m n np : ℕ}
    {H : EuclideanSpace ℝ (Fin np) → Matrix (Fin m) (Fin n) ℝ}
    {C_H C_HH R_p C_Hop delta : ℝ}
    (hH : HasBoundedSecondDeriv H C_H C_HH) (hB : HasBoundedOnBall H R_p C_Hop)
    (hdelta : 0 ≤ delta) :
    HasBoundedOnBall H (R_p + delta) (C_Hop + Real.sqrt np * C_H * delta) := by
  have hpos_term : 0 ≤ Real.sqrt np * C_H * delta :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hH.2.1.le) hdelta
  refine ⟨by linarith [hB.1], by linarith [hB.2.1], fun p hp ↦ ?_⟩
  by_cases hle : ‖p‖ ≤ R_p
  · exact (hB.2.2 p hle).trans (by linarith)
  · have hgt : R_p < ‖p‖ := lt_of_not_ge hle
    have hp_pos : 0 < ‖p‖ := hB.1.trans hgt
    let p₀ : EuclideanSpace ℝ (Fin np) := (R_p / ‖p‖) • p
    have hp₀_norm : ‖p₀‖ ≤ R_p := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hB.1.le hp_pos.le),
        div_mul_cancel₀ _ hp_pos.ne']
    have hdiff_norm : ‖p - p₀‖ ≤ delta := by
      rw [show p - p₀ = (1 - R_p / ‖p‖) • p by simp [p₀, sub_smul], norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hp_pos).mpr hgt.le)), sub_mul, one_mul,
        div_mul_cancel₀ _ hp_pos.ne']; linarith
    calc ‖H p‖ = ‖H p₀ + (H p - H p₀)‖ := by rw [add_sub_cancel]
      _ ≤ ‖H p₀‖ + ‖H p - H p₀‖ := norm_add_le _ _
      _ ≤ C_Hop + Real.sqrt np * C_H * delta := add_le_add (hB.2.2 p₀ hp₀_norm)
            ((norm_forwardOp_sub_le hH p p₀).trans
              (mul_le_mul_of_nonneg_left hdiff_norm (mul_nonneg (Real.sqrt_nonneg _) hH.2.1.le)))

/-! ### 5. Erratum Counterexamples for `lem:lipschitz_grad` -/

private lemma norm_smul_one_fin_one (c : ℝ) :
    ‖c • (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = |c| := by
  rw [norm_smul, Real.norm_eq_abs, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  have h1 : ‖(fun _ : Fin 1 ↦ (1 : ℝ))‖ = 1 := by rw [Pi.norm_def]; simp
  rw [h1, mul_one]

private lemma scalarOp_properties {np : ℕ} {φ : EuclideanSpace ℝ (Fin np) → ℝ}
    {gφ : EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin np)}
    {ddφ : EuclideanSpace ℝ (Fin np) → Fin np → EuclideanSpace ℝ (Fin np)}
    {C_H C_HH : ℝ} (hφ_cd : ContDiff ℝ 2 φ) (hgφ : ∀ p, HasGradientAt φ (gφ p) p)
    (hddφ : ∀ i p, HasGradientAt (fun q ↦ gφ q i) (ddφ p i) p)
    (hCH : 0 < C_H) (hCH_bd : ∀ p i, |gφ p i| ≤ C_H)
    (hCHH : 0 < C_HH) (hCHH_bd : ∀ p i j, |ddφ p i j| ≤ C_HH) :
    let H : EuclideanSpace ℝ (Fin np) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun p ↦ φ p • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    HasBoundedSecondDeriv H C_H C_HH ∧
      ∀ p i, paramMisfitGrad H 0 (EuclideanSpace.single 0 1) p i = gφ p i * φ p := by
  intro H
  have hpartial : ∀ p i, partialForwardOp H p i = gφ p i • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    intro p i; rw [partialForwardOp_def,
      ((hgφ p).hasFDerivAt.smul_const (1 : Matrix (Fin 1) (Fin 1) ℝ)).fderiv]
    simp [EuclideanSpace.inner_single_right]
  have hpartial2 : ∀ p i j,
      partial2ForwardOp H p i j = ddφ p i j • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun p i j ↦ by
    have hfun : (fun q ↦ partialForwardOp H q i) =
        fun q ↦ gφ q i • (1 : Matrix (Fin 1) (Fin 1) ℝ) := funext fun q ↦ hpartial q i
    rw [partial2ForwardOp_def, hfun,
      ((hddφ i p).hasFDerivAt.smul_const (1 : Matrix (Fin 1) (Fin 1) ℝ)).fderiv]
    simp [EuclideanSpace.inner_single_right]
  refine ⟨⟨hφ_cd.smul contDiff_const, hCH, hCHH,
    fun p i ↦ by rw [hpartial p i, norm_smul_one_fin_one]; exact hCH_bd p i,
    fun p i j ↦ by rw [hpartial2 p i j, norm_smul_one_fin_one]; exact hCHH_bd p i j⟩,
    fun p i ↦ ?_⟩
  rw [paramMisfitGrad_apply_eq_inner, hpartial p i]
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hmul : ∀ c : ℝ, (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin e₀ = c • e₀ :=
    fun c ↦ by ext r; simp [e₀, Matrix.toEuclideanLin]
  change ⟪(gφ p i • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin e₀,
    (φ p • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin e₀ - 0⟫_ℝ = gφ p i * φ p
  rw [sub_zero, hmul, hmul, inner_smul_left, inner_smul_right, conj_trivial,
    show ⟪e₀, e₀⟫_ℝ = 1 by simp [e₀]]; ring

private lemma scalarOp1D_properties {f f' f'' : ℝ → ℝ} {C_H C_HH : ℝ}
    (hf_cd : ContDiff ℝ 2 f) (hf' : ∀ x, HasDerivAt f (f' x) x)
    (hf'' : ∀ x, HasDerivAt f' (f'' x) x) (hCH : 0 < C_H) (hCH_bd : ∀ x, |f' x| ≤ C_H)
    (hCHH : 0 < C_HH) (hCHH_bd : ∀ x, |f'' x| ≤ C_HH) (hf_bd : ∀ x, |x| ≤ 1 → |f x| ≤ 2) :
    let H : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun p ↦ f (p 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    HasBoundedSecondDeriv H C_H C_HH ∧ HasBoundedOnBall H 1 2 ∧
      ∀ p, paramMisfitGrad H 0 (EuclideanSpace.single 0 1) p 0 = f' (p 0) * f (p 0) := by
  let proj0 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0
  have h1 := scalarOp_properties (φ := fun p ↦ f (p 0))
    (gφ := fun p ↦ f' (p 0) • EuclideanSpace.single 0 1)
    (ddφ := fun p _ ↦ f'' (p 0) • EuclideanSpace.single 0 1) (hf_cd.comp proj0.contDiff)
    (fun p ↦ by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact ((hf' (p 0)).comp_hasFDerivAt p proj0.hasFDerivAt).congr_fderiv
        (by ext v; simp [proj0, EuclideanSpace.inner_single_left]))
    (fun i p ↦ by
      obtain rfl : i = 0 := Fin.eq_zero i; rw [hasGradientAt_iff_hasFDerivAt]
      rw [show (fun q : EuclideanSpace ℝ (Fin 1) ↦
          (f' (q 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) = f' ∘ proj0 by
        ext q; simp [proj0, EuclideanSpace.single]]
      exact ((hf'' (p 0)).comp_hasFDerivAt p proj0.hasFDerivAt).congr_fderiv
        (by ext v; simp [proj0, EuclideanSpace.inner_single_left]))
    hCH (fun p i ↦ by
      obtain rfl : i = 0 := Fin.eq_zero i; simpa [EuclideanSpace.single] using hCH_bd (p 0))
    hCHH (fun p i j ↦ by
      obtain rfl : i = 0 := Fin.eq_zero i; obtain rfl : j = 0 := Fin.eq_zero j
      simpa [EuclideanSpace.single] using hCHH_bd (p 0))
  refine ⟨h1.1, ⟨by norm_num, by norm_num, fun p hp ↦ ?_⟩,
    fun p ↦ by simpa [EuclideanSpace.single] using h1.2 p 0⟩
  rw [norm_smul_one_fin_one]
  exact hf_bd (p 0) (by simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le p 0).trans hp)

/-- **Erratum counterexample 1 (unsquared $C_H$)**: with $m = n = n_p = 1$,
$\mathbf{H}(\mathbf{p}) = [[200 \sin(p_0 / 100)]]$ violates the paper's bound
$C_H R_u^2 + C_{HH} R_u (C_{\mathbf{H}} R_u + C_{\mathbf{b}})$ on $\overline{B}(0, R_p)$. -/
theorem exists_counterexample_lipschitzGrad_unsquared_CH :
    ∃ (H : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (b : EuclideanSpace ℝ (Fin 1)) (u : EuclideanSpace ℝ (Fin 1))
      (C_H C_HH R_p C_Hop R_u C_b : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin 1)),
      HasBoundedSecondDeriv H C_H C_HH ∧ HasBoundedOnBall H R_p C_Hop ∧
      0 < C_b ∧ ‖b‖ ≤ C_b ∧ 0 < R_u ∧ ‖u‖ ≤ R_u ∧
      p₁ ∈ Metric.closedBall 0 R_p ∧ p₂ ∈ Metric.closedBall 0 R_p ∧
      (C_H * R_u ^ 2 + C_HH * R_u * (C_Hop * R_u + C_b)) * ‖p₁ - p₂‖ <
        ‖paramMisfitGrad H b u p₁ - paramMisfitGrad H b u p₂‖ := by
  let f := fun x ↦ 200 * Real.sin (x / 100)
  let f' := fun x ↦ 2 * Real.cos (x / 100)
  let f'' := fun x ↦ (-1 / 50) * Real.sin (x / 100)
  let H : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun p ↦ f (p 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hcd : ContDiff ℝ 2 f := by
    simpa [f, Function.comp_def, div_eq_inv_mul] using
      (contDiff_const (c := (200 : ℝ))).mul (Real.contDiff_sin.comp (contDiff_id.div_const 100))
  obtain ⟨hH_sd, hB, hgrad_eq⟩ := scalarOp1D_properties (f := f) (f' := f') (f'' := f'')
    (C_H := 2) (C_HH := 1 / 50) hcd
    (fun x ↦ by
      have h := ((Real.hasDerivAt_sin (x / 100)).comp x
        ((hasDerivAt_id x).div_const 100)).const_mul 200
      convert h using 1; · ext y; simp [f, div_eq_inv_mul]
      · dsimp only [f']; ring)
    (fun x ↦ by
      have h := ((Real.hasDerivAt_cos (x / 100)).comp x
        ((hasDerivAt_id x).div_const 100)).const_mul 2
      convert h using 1; · ext y; simp [f', div_eq_inv_mul]
      · dsimp only [f'']; ring)
    (by norm_num) (fun x ↦ by
      rw [show |f' x| = 2 * |Real.cos (x / 100)| by simp [f', abs_mul]]
      linarith [Real.abs_cos_le_one (x / 100)])
    (by norm_num) (fun x ↦ by
      rw [show |f'' x| = (1 / 50) * |Real.sin (x / 100)| by simp [f'', abs_mul]; norm_num]
      linarith [Real.abs_sin_le_one (x / 100)])
    (fun x hx ↦ by
      have hdiv : |x / 100| ≤ 1 / 100 := by rw [abs_div]; norm_num; linarith
      calc |f x| = 200 * |Real.sin (x / 100)| := by simp [f, abs_mul]
        _ ≤ 200 * (1 / 100) :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs.trans hdiv) (by norm_num)
        _ = 2 := by norm_num)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨H, 0, e₀, 2, 1 / 50, 1, 2, 1, 1 / 100, 0, e₀, hH_sd, hB,
    by norm_num, by simp, by norm_num, he₀_norm.le, by simp, by simp [he₀_norm], ?_⟩
  have hg0 : paramMisfitGrad H 0 e₀ 0 = 0 := by
    ext i; obtain rfl : i = 0 := Fin.eq_zero i; dsimp only [H, e₀]; rw [hgrad_eq 0]; simp [f]
  have hge₀ : paramMisfitGrad H 0 e₀ e₀ 0 = 200 * Real.sin (1 / 50) := by
    dsimp only [H, e₀]; rw [hgrad_eq e₀]
    rw [show (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 by simp [EuclideanSpace.single]]
    simp only [f', f]
    rw [show 2 * Real.cos (1 / 100) * (200 * Real.sin (1 / 100)) =
        200 * (2 * Real.sin (1 / 100) * Real.cos (1 / 100)) by ring, ← Real.sin_two_mul,
      show (2 : ℝ) * (1 / 100) = 1 / 50 by norm_num]
  have hsin_gt := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 50)
  have hgn : ‖paramMisfitGrad H 0 e₀ 0 - paramMisfitGrad H 0 e₀ e₀‖ = 200 * Real.sin (1 / 50) := by
    rw [hg0, zero_sub, norm_neg, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp only [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, hge₀]
    exact abs_of_nonneg (by linarith)
  rw [zero_sub, norm_neg, he₀_norm, hgn]; linarith

/-- **Erratum counterexample 2 (missing dimension factor $n_p$)**: with $m = n = 1$, $n_p = 2$,
$C_H = 1$, and $\mathbf{H}(\mathbf{p}) = [[100 \sin((p_0 + p_1)/100)]]$, the bound without $n_p$
fails on $\overline{B}(0, R_p)$. -/
theorem exists_counterexample_lipschitzGrad_missing_dim :
    ∃ (H : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 1) (Fin 1) ℝ)
      (b : EuclideanSpace ℝ (Fin 1)) (u : EuclideanSpace ℝ (Fin 1))
      (C_H C_HH R_p C_Hop R_u C_b : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin 2)),
      HasBoundedSecondDeriv H C_H C_HH ∧ HasBoundedOnBall H R_p C_Hop ∧
      0 < C_b ∧ ‖b‖ ≤ C_b ∧ 0 < R_u ∧ ‖u‖ ≤ R_u ∧
      p₁ ∈ Metric.closedBall 0 R_p ∧ p₂ ∈ Metric.closedBall 0 R_p ∧
      (C_H ^ 2 * R_u ^ 2 + C_HH * R_u * (C_Hop * R_u + C_b)) * ‖p₁ - p₂‖ <
        ‖paramMisfitGrad H b u p₁ - paramMisfitGrad H b u p₂‖ := by
  let ones : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  let projSum : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := (1 / 100 : ℝ) •
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 + EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)
  let φ := fun p ↦ 100 * Real.sin (projSum p)
  let gφ := fun p ↦ Real.cos (projSum p) • ones
  let ddφ : EuclideanSpace ℝ (Fin 2) → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun p _ ↦ (-1 / 100 * Real.sin (projSum p)) • ones
  let H : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun p ↦ φ p • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hprojSum : ∀ q, projSum q = (q 0 + q 1) / 100 := fun q ↦ by simp [projSum]; ring
  have hones_i : ∀ i : Fin 2, ones i = 1 := fun i ↦ by
    fin_cases i <;> simp [ones, EuclideanSpace.single]
  have hgφ_ok : ∀ p, HasGradientAt φ (gφ p) p := fun p ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (((Real.hasDerivAt_sin (projSum p)).comp_hasFDerivAt p
      projSum.hasFDerivAt).const_mul 100).congr_fderiv
      (by ext v; simp [gφ, ones, EuclideanSpace.inner_single_left, hprojSum]; ring)
  have hddφ_ok : ∀ i p, HasGradientAt (fun q ↦ gφ q i) (ddφ p i) p := fun i p ↦ by
    rw [hasGradientAt_iff_hasFDerivAt,
      show (fun q ↦ gφ q i) = fun q ↦ Real.cos (projSum q) by ext q; simp [gφ, hones_i i]]
    exact ((Real.hasDerivAt_cos (projSum p)).comp_hasFDerivAt p projSum.hasFDerivAt).congr_fderiv
      (by ext v; simp [ddφ, ones, EuclideanSpace.inner_single_left, hprojSum]; ring)
  have hcd : ContDiff ℝ 2 φ :=
    (contDiff_const (c := (100 : ℝ))).mul (Real.contDiff_sin.comp projSum.contDiff)
  obtain ⟨hH_sd, hgrad_eq⟩ := scalarOp_properties (C_H := 1) (C_HH := 1 / 100) hcd hgφ_ok hddφ_ok
    (by norm_num) (fun p i ↦ by simp [gφ, hones_i i, Real.abs_cos_le_one])
    (by norm_num) (fun p i j ↦ by
      simp only [ddφ, PiLp.smul_apply, hones_i j, smul_eq_mul, mul_one, abs_mul]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by norm_num)).trans_eq
        (by norm_num [abs_div]))
  have hB : HasBoundedOnBall H 1 2 := ⟨by norm_num, by norm_num, fun p hp ↦ by
    rw [norm_smul_one_fin_one]
    have hp0 : |p 0| ≤ 1 := by simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le p 0).trans hp
    have hp1 : |p 1| ≤ 1 := by simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le p 1).trans hp
    have hdiv : |projSum p| ≤ 2 / 100 := by
      rw [hprojSum, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
      exact div_le_div_of_nonneg_right
        ((abs_add_le _ _).trans ((add_le_add hp0 hp1).trans (by norm_num))) (by norm_num)
    calc |φ p| = 100 * |Real.sin (projSum p)| := by simp [φ, abs_mul]
      _ ≤ 100 * (2 / 100) :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs.trans hdiv) (by norm_num)
      _ = 2 := by norm_num⟩
  let u₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2]
  have hp₂_sq : ‖p₂‖ ^ 2 = 1 / 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [p₂, Fin.sum_univ_two]; norm_num
  refine ⟨H, 0, u₀, 1, 1 / 100, 1, 2, 1, 1 / 100, 0, p₂, hH_sd, hB,
    by norm_num, by simp, by norm_num, by simp [u₀], by simp,
    by rw [Metric.mem_closedBall, dist_zero_right]
       exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_one (by linarith), ?_⟩
  have hg0 : paramMisfitGrad H 0 u₀ 0 = 0 := by
    ext i; dsimp only [H]; rw [hgrad_eq 0 i]; simp [φ, projSum]
  have hgp₂ : ∀ i : Fin 2, paramMisfitGrad H 0 u₀ p₂ i = 50 * Real.sin (1 / 50) := fun i ↦ by
    dsimp only [H]; rw [hgrad_eq p₂ i]
    have hp₂_sum : projSum p₂ = 1 / 100 := by rw [hprojSum]; simp [p₂]; norm_num
    simp only [gφ, φ, PiLp.smul_apply, hones_i i, smul_eq_mul, mul_one, hp₂_sum]
    rw [show Real.cos (1 / 100) * (100 * Real.sin (1 / 100)) =
        50 * (2 * Real.sin (1 / 100) * Real.cos (1 / 100)) by ring, ← Real.sin_two_mul,
      show (2 : ℝ) * (1 / 100) = 1 / 50 by norm_num]
  have hgn_sq : ‖paramMisfitGrad H 0 u₀ 0 - paramMisfitGrad H 0 u₀ p₂‖ ^ 2 =
      2 * (50 * Real.sin (1 / 50)) ^ 2 := by
    rw [hg0, zero_sub, norm_neg, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hgp₂ 0,
      hgp₂ 1]; ring
  have hsin_gt := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 50)
  have hsq_sin : (14999 / 15000 : ℝ) ^ 2 < (50 * Real.sin (1 / 50)) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (by norm_num) two_ne_zero
  have hnum : (1 ^ 2 * 1 ^ 2 + (1 / 100 : ℝ) * 1 * (2 * 1 + 1 / 100)) ^ 2 * (1 / 2) <
      2 * (14999 / 15000 : ℝ) ^ 2 := by norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by
    rw [zero_sub, norm_neg, hgn_sq, mul_pow, hp₂_sq]
    exact hnum.trans (mul_lt_mul_of_pos_left hsq_sin (by norm_num)))

/-- **Erratum counterexample 3 (failure of global Lipschitz gradient)**: with $m = n = n_p = 1$,
$\mathbf{H}(\mathbf{p}) = [[p_0 + \sin(p_0)]]$ satisfies `HasBoundedSecondDeriv` and
`HasBoundedOnBall`, yet $\nabla_{\mathbf{p}} \mathcal{J}_{\mathrm{data}}$ admits no global
Lipschitz constant $L \in \mathbb{R}$. -/
theorem exists_counterexample_lipschitzGrad_global :
    ∃ (H : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (b : EuclideanSpace ℝ (Fin 1)) (u : EuclideanSpace ℝ (Fin 1))
      (C_H C_HH R_p C_Hop R_u C_b : ℝ),
      HasBoundedSecondDeriv H C_H C_HH ∧ HasBoundedOnBall H R_p C_Hop ∧
      0 < C_b ∧ ‖b‖ ≤ C_b ∧ 0 < R_u ∧ ‖u‖ ≤ R_u ∧
      ∀ L : ℝ, ∃ p₁ p₂ : EuclideanSpace ℝ (Fin 1),
        L * ‖p₁ - p₂‖ < ‖paramMisfitGrad H b u p₁ - paramMisfitGrad H b u p₂‖ := by
  let f := fun x ↦ x + Real.sin x; let f' := fun x ↦ 1 + Real.cos x; let f'' := fun x ↦ -Real.sin x
  let H : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun p ↦ f (p 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  obtain ⟨hH_sd, hB, hgrad_eq⟩ := scalarOp1D_properties (f := f) (f' := f') (f'' := f'')
    (C_H := 2) (C_HH := 1) (contDiff_id.add Real.contDiff_sin)
    (fun x ↦ (hasDerivAt_id x).add (Real.hasDerivAt_sin x))
    (fun x ↦ by
      have h := (hasDerivAt_const x (1 : ℝ)).add (Real.hasDerivAt_cos x)
      convert h using 1; dsimp only [f'']; ring)
    (by norm_num) (fun x ↦ by
      calc |f' x| ≤ |(1 : ℝ)| + |Real.cos x| := abs_add_le _ _
        _ ≤ 1 + 1 := add_le_add (by simp) (Real.abs_cos_le_one x)
        _ = 2 := by norm_num)
    (by norm_num) (fun x ↦ by simpa [f''] using Real.abs_sin_le_one x)
    (fun x hx ↦
      ((abs_add_le _ _).trans (add_le_add hx (Real.abs_sin_le_one _))).trans (by norm_num))
  refine ⟨H, 0, e₀, 2, 1, 1, 2, 1, 1, hH_sd, hB,
    by norm_num, by simp, by norm_num, by simp [e₀], fun L ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (L / 4)
  let p₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (2 * (k : ℝ) * Real.pi)
  let p₂ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 ((2 * (k : ℝ) + 1) * Real.pi)
  refine ⟨p₁, p₂, ?_⟩
  have hp₁0 : p₁ 0 = (k : ℝ) * (2 * Real.pi) := by simp [p₁]; ring
  have hp₂0 : p₂ 0 = (k : ℝ) * (2 * Real.pi) + Real.pi := by simp [p₂]; ring
  have hcos1 : Real.cos (p₁ 0) = 1 := by rw [hp₁0, Real.cos_nat_mul_two_pi]
  have hsin1 : Real.sin (p₁ 0) = 0 := by
    rw [hp₁0, show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi]
  have hcos2 : Real.cos (p₂ 0) = -1 := by rw [hp₂0, Real.cos_add_pi, Real.cos_nat_mul_two_pi]
  have hsin2 : Real.sin (p₂ 0) = 0 := by
    rw [hp₂0, Real.sin_add_pi,
      show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi, neg_zero]
  have hg1 : paramMisfitGrad H 0 e₀ p₁ 0 = 4 * (k : ℝ) * Real.pi := by
    dsimp only [H, e₀]; rw [hgrad_eq p₁]; simp only [f', f, hcos1, hsin1]; simp [p₁]; ring
  have hg2 : paramMisfitGrad H 0 e₀ p₂ 0 = 0 := by
    dsimp only [H, e₀]; rw [hgrad_eq p₂]; simp only [f', f, hcos2, hsin2]; ring
  have hdiff_p : ‖p₁ - p₂‖ = Real.pi := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, PiLp.sub_apply]
    simp only [p₁, p₂, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_eq_same,
      show 2 * (k : ℝ) * Real.pi - (2 * (k : ℝ) + 1) * Real.pi = -Real.pi by ring,
      Real.norm_eq_abs, abs_neg, abs_of_pos Real.pi_pos]; exact Real.sqrt_sq Real.pi_pos.le
  have hdiff_g : ‖paramMisfitGrad H 0 e₀ p₁ - paramMisfitGrad H 0 e₀ p₂‖ =
      4 * (k : ℝ) * Real.pi := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, PiLp.sub_apply, hg1, hg2, sub_zero,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact Real.sqrt_sq (by positivity)
  rw [hdiff_p, hdiff_g]; exact mul_lt_mul_of_pos_right (by linarith) Real.pi_pos

/-! ### 6. Loewner Conditioning, Gauss–Newton Descent/Norm, and Armijo Step Size -/

/-- Two-sided Loewner inversion bounds (`assump:gn`): if `0 < gammaMin ≤ gammaMax` and
`gammaMin • 1 ≤ J ≤ gammaMax • 1`, then `J.PosDef` and
`gammaMax⁻¹ • 1 ≤ J⁻¹ ≤ gammaMin⁻¹ • 1`. -/
theorem loewner_inv_of_conditioning {np : ℕ} {J : Matrix (Fin np) (Fin np) ℝ}
    {gammaMin gammaMax : ℝ} (hMin : 0 < gammaMin) (hMinMax : gammaMin ≤ gammaMax)
    (hLo : gammaMin • (1 : Matrix (Fin np) (Fin np) ℝ) ≤ J)
    (hHi : J ≤ gammaMax • (1 : Matrix (Fin np) (Fin np) ℝ)) :
    J.PosDef ∧ gammaMax⁻¹ • (1 : Matrix (Fin np) (Fin np) ℝ) ≤ J⁻¹ ∧
      J⁻¹ ≤ gammaMin⁻¹ • (1 : Matrix (Fin np) (Fin np) ℝ) := by
  have hA_pd : (gammaMin • (1 : Matrix (Fin np) (Fin np) ℝ)).PosDef := Matrix.PosDef.one.smul hMin
  have hJ_pd : J.PosDef := by
    simpa only [add_sub_cancel] using hA_pd.add_posSemidef (Matrix.le_iff.mp hLo)
  have ⟨hHi_inv, hLo_inv⟩ := Matrix.inv_le_and_le_inv_of_loewner hA_pd hLo hHi
  have hinv_smul : ∀ {c : ℝ}, c ≠ 0 →
      (c • (1 : Matrix (Fin np) (Fin np) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin np) (Fin np) ℝ) :=
    fun {c} hc ↦ Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hc,
        one_smul])
  rw [hinv_smul (hMin.trans_le hMinMax).ne'] at hHi_inv
  rw [hinv_smul hMin.ne'] at hLo_inv
  exact ⟨hJ_pd, hHi_inv, hLo_inv⟩

/-- Gauss–Newton descent inequality (`lem:gn_descent`):
`⟪g, gaussNewtonDir J g⟫_ℝ ≤ -(gammaMax⁻¹) * ‖g‖ ^ 2`. -/
theorem inner_grad_gaussNewtonDir_le {np : ℕ} {J : Matrix (Fin np) (Fin np) ℝ}
    {gammaMin gammaMax : ℝ} (hMin : 0 < gammaMin) (hMinMax : gammaMin ≤ gammaMax)
    (hLo : gammaMin • (1 : Matrix (Fin np) (Fin np) ℝ) ≤ J)
    (hHi : J ≤ gammaMax • (1 : Matrix (Fin np) (Fin np) ℝ)) (g : EuclideanSpace ℝ (Fin np)) :
    ⟪g, gaussNewtonDir J g⟫_ℝ ≤ -(gammaMax⁻¹) * ‖g‖ ^ 2 := by
  obtain ⟨_, hinv_lo, _⟩ := loewner_inv_of_conditioning hMin hMinMax hLo hHi
  have hnn := (Matrix.le_iff.mp hinv_lo).dotProduct_mulVec_nonneg g.ofLp
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul] at hnn
  have hgg : g.ofLp ⬝ᵥ g.ofLp = ‖g‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
  have hgd : ⟪g, gaussNewtonDir J g⟫_ℝ = -(g.ofLp ⬝ᵥ J⁻¹ *ᵥ g.ofLp) := by
    rw [gaussNewtonDir_def, inner_neg_right, EuclideanSpace.inner_eq_star_dotProduct]
    simp [star_trivial, dotProduct_comm]
  rw [hgg] at hnn; rw [hgd, neg_mul]; linarith

/-- Strict Gauss–Newton descent when `g ≠ 0` (`lem:gn_descent`). -/
theorem inner_grad_gaussNewtonDir_lt_zero {np : ℕ} {J : Matrix (Fin np) (Fin np) ℝ}
    {gammaMin gammaMax : ℝ} (hMin : 0 < gammaMin) (hMinMax : gammaMin ≤ gammaMax)
    (hLo : gammaMin • (1 : Matrix (Fin np) (Fin np) ℝ) ≤ J)
    (hHi : J ≤ gammaMax • (1 : Matrix (Fin np) (Fin np) ℝ))
    {g : EuclideanSpace ℝ (Fin np)} (hg : g ≠ 0) : ⟪g, gaussNewtonDir J g⟫_ℝ < 0 := by
  have hle := inner_grad_gaussNewtonDir_le hMin hMinMax hLo hHi g
  have hpos : 0 < gammaMax⁻¹ * ‖g‖ ^ 2 :=
    mul_pos (inv_pos.mpr (hMin.trans_le hMinMax)) (sq_pos_of_pos (norm_pos_iff.mpr hg))
  linarith

/-- Gauss–Newton norm bound (`lem:gn_norm`): `‖gaussNewtonDir J g‖ ≤ gammaMin⁻¹ * ‖g‖`. -/
theorem norm_gaussNewtonDir_le {np : ℕ} {J : Matrix (Fin np) (Fin np) ℝ}
    {gammaMin : ℝ} (hMin : 0 < gammaMin)
    (hLo : gammaMin • (1 : Matrix (Fin np) (Fin np) ℝ) ≤ J) (g : EuclideanSpace ℝ (Fin np)) :
    ‖gaussNewtonDir J g‖ ≤ gammaMin⁻¹ * ‖g‖ := by
  have hJ_pd : J.PosDef := by
    simpa only [add_sub_cancel] using
      (Matrix.PosDef.one.smul hMin).add_posSemidef (Matrix.le_iff.mp hLo)
  let d := gaussNewtonDir J g
  have hnn := (Matrix.le_iff.mp hLo).dotProduct_mulVec_nonneg d.ofLp
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul] at hnn
  have hdd : d.ofLp ⬝ᵥ d.ofLp = ‖d‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
  have hdJd : d.ofLp ⬝ᵥ J *ᵥ d.ofLp = ⟪d, -g⟫_ℝ := by
    rw [← toEuclideanLin_gaussNewtonDir hJ_pd g, inner_toEuclideanLin_eq_dotProduct_rect]
  rw [hdd, hdJd] at hnn
  have hcs : ⟪d, -g⟫_ℝ ≤ ‖d‖ * ‖g‖ := by simpa only [norm_neg] using real_inner_le_norm d (-g)
  have hquad : gammaMin * ‖d‖ ^ 2 ≤ ‖d‖ * ‖g‖ := by linarith
  by_cases hd0 : ‖d‖ = 0
  · change ‖d‖ ≤ gammaMin⁻¹ * ‖g‖; rw [hd0]
    exact mul_nonneg (inv_nonneg.mpr hMin.le) (norm_nonneg g)
  · have hd_pos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
    exact (le_inv_mul_iff₀ hMin).mpr
      (le_of_mul_le_mul_right (by linarith [show gammaMin * ‖d‖ * ‖d‖ = gammaMin * ‖d‖ ^ 2 by ring])
        hd_pos)

/-- Rescaled Armijo backtracking exponent using `Optimization.backtrackArmijoExp`. -/
def armijoExpParam {np : ℕ} (f : EuclideanSpace ℝ (Fin np) → ℝ)
    (p d : EuclideanSpace ℝ (Fin np)) (alphaBar beta c1 : ℝ)
    (g : EuclideanSpace ℝ (Fin np)) : ℕ :=
  Optimization.backtrackArmijoExp (fun t ↦ f (p + (alphaBar * t) • d)) beta c1
    (alphaBar * ⟪g, d⟫_ℝ)

theorem armijoExpParam_def {np : ℕ} (f : EuclideanSpace ℝ (Fin np) → ℝ)
    (p d : EuclideanSpace ℝ (Fin np)) (alphaBar beta c1 : ℝ) (g : EuclideanSpace ℝ (Fin np)) :
    armijoExpParam f p d alphaBar beta c1 g =
      Optimization.backtrackArmijoExp (fun t ↦ f (p + (alphaBar * t) • d)) beta c1
        (alphaBar * ⟪g, d⟫_ℝ) := rfl

/-- Accepted step size `alphaBar * beta ^ armijoExpParam ...` from rescaled Armijo
backtracking (`alg:update_param`, `lem:step_size`). -/
def armijoStepParam {np : ℕ} (f : EuclideanSpace ℝ (Fin np) → ℝ)
    (p d : EuclideanSpace ℝ (Fin np)) (alphaBar beta c1 : ℝ)
    (g : EuclideanSpace ℝ (Fin np)) : ℝ :=
  alphaBar * beta ^ armijoExpParam f p d alphaBar beta c1 g

theorem armijoStepParam_def {np : ℕ} (f : EuclideanSpace ℝ (Fin np) → ℝ)
    (p d : EuclideanSpace ℝ (Fin np)) (alphaBar beta c1 : ℝ) (g : EuclideanSpace ℝ (Fin np)) :
    armijoStepParam f p d alphaBar beta c1 g =
      alphaBar * beta ^ armijoExpParam f p d alphaBar beta c1 g := rfl

private lemma hasDerivAt_rescaledLine {np : ℕ} {f : EuclideanSpace ℝ (Fin np) → ℝ}
    {p d g : EuclideanSpace ℝ (Fin np)} (hf : HasGradientAt f g p) (alphaBar : ℝ) :
    HasDerivAt (fun t : ℝ ↦ f (p + (alphaBar * t) • d)) (alphaBar * ⟪g, d⟫_ℝ) 0 := by
  have hpath : HasDerivAt (fun t : ℝ ↦ p + (alphaBar * t) • d) (alphaBar • d) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul alphaBar).smul_const d).const_add p
  have hf0 : HasFDerivAt f (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin np)) g)
      (p + (alphaBar * (0 : ℝ)) • d) := by simpa using hf.hasFDerivAt
  simpa [Function.comp_def, inner_smul_right] using hf0.comp_hasDerivAt (0 : ℝ) hpath

/-- Acceptance specification for `Papers.arxiv_2605_06336.armijoStepParam`. -/
theorem armijoStepParam_spec {np : ℕ} {f : EuclideanSpace ℝ (Fin np) → ℝ}
    {p d g : EuclideanSpace ℝ (Fin np)} {alphaBar beta c1 : ℝ}
    (hf : HasGradientAt f g p) (hAlpha : 0 < alphaBar) (hBeta0 : 0 < beta) (hBeta1 : beta < 1)
    (hc1 : c1 < 1) (hdesc : ⟪g, d⟫_ℝ < 0 ∨ d = 0) :
    let alpha := armijoStepParam f p d alphaBar beta c1 g
    0 < alpha ∧ alpha ≤ alphaBar ∧ f (p + alpha • d) ≤ f p + c1 * alpha * ⟪g, d⟫_ℝ := by
  intro alpha
  refine ⟨mul_pos hAlpha (pow_pos hBeta0 _), ?_, ?_⟩
  · simpa [alpha, armijoStepParam_def] using
      mul_le_mul_of_nonneg_left (pow_le_one₀ hBeta0.le hBeta1.le) hAlpha.le
  · rcases hdesc with hneg | rfl
    · have hex := Optimization.exists_armijo_backtrack_of_hasDerivWithinAt
        ((hasDerivAt_rescaledLine hf alphaBar).hasDerivWithinAt (s := Ici 0))
        (mul_neg_of_pos_of_neg hAlpha hneg) hc1 hBeta0 hBeta1
      simpa [alpha, armijoStepParam_def, armijoExpParam_def, mul_assoc, mul_left_comm] using
        Optimization.backtrackArmijoExp_spec (φ := fun t ↦ f (p + (alphaBar * t) • d)) hex
    · have hzero : armijoExpParam f p 0 alphaBar beta c1 g = 0 := by
        rw [armijoExpParam_def]; exact Optimization.backtrackArmijoExp_eq_zero (by simp)
      simp [alpha, armijoStepParam_def, hzero]

/-- `Optimization.SatisfiesArmijo` formulation of
`Papers.arxiv_2605_06336.armijoStepParam_spec`. -/
theorem satisfiesArmijo_armijoStepParam {np : ℕ} {f : EuclideanSpace ℝ (Fin np) → ℝ}
    {p d g : EuclideanSpace ℝ (Fin np)} {alphaBar beta c1 : ℝ}
    (hf : HasGradientAt f g p) (hAlpha : 0 < alphaBar) (hBeta0 : 0 < beta) (hBeta1 : beta < 1)
    (hc1 : c1 < 1) (hdesc : ⟪g, d⟫_ℝ < 0 ∨ d = 0) :
    Optimization.SatisfiesArmijo (fun t : ℝ ↦ f (p + t • d)) c1
      (armijoStepParam f p d alphaBar beta c1 g) := by
  obtain ⟨hpos, _, harm⟩ := armijoStepParam_spec hf hAlpha hBeta0 hBeta1 hc1 hdesc
  have hd : HasDerivAt (fun t : ℝ ↦ f (p + t • d)) ⟪g, d⟫_ℝ 0 := by
    simpa using hasDerivAt_rescaledLine hf 1
  rw [Optimization.satisfiesArmijo_iff_of_hasDerivAt hd]; exact ⟨hpos, by simpa using harm⟩

private lemma armijoStepParam_ge_of_gradient_lipschitzOn_segment {np : ℕ}
    {f : EuclideanSpace ℝ (Fin np) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin np)}
    {S : Set (EuclideanSpace ℝ (Fin np))} {p : EuclideanSpace ℝ (Fin np)}
    {J : Matrix (Fin np) (Fin np) ℝ} {L_p gammaMin gammaMax alphaBar beta c1 : ℝ}
    (hLp : 0 < L_p) (hMin : 0 < gammaMin) (hMinMax : gammaMin ≤ gammaMax)
    (hLo : gammaMin • (1 : Matrix (Fin np) (Fin np) ℝ) ≤ J)
    (hHi : J ≤ gammaMax • (1 : Matrix (Fin np) (Fin np) ℝ))
    (hAlpha : 0 < alphaBar) (hBeta0 : 0 < beta) (hBeta1 : beta < 1) (hc1 : c1 < 1)
    (hseg : ∀ t ∈ Icc 0 alphaBar, p + t • gaussNewtonDir J (gradF p) ∈ S)
    (hgrad : ∀ z ∈ S, HasGradientAt f (gradF z) z)
    (hlip : ∀ y ∈ S, ∀ z ∈ S, ‖gradF y - gradF z‖ ≤ L_p * ‖y - z‖) :
    let g := gradF p
    let d := gaussNewtonDir J g
    let alphaMin := min alphaBar (2 * beta * (1 - c1) * gammaMin ^ 2 / (L_p * gammaMax))
    0 < alphaMin ∧ alphaMin ≤ armijoStepParam f p d alphaBar beta c1 g := by
  intro g d alphaMin
  have hMax : 0 < gammaMax := hMin.trans_le hMinMax
  let alphaStar : ℝ := 2 * (1 - c1) * gammaMin ^ 2 / (L_p * gammaMax)
  have hAlphaStar_pos : 0 < alphaStar :=
    div_pos (mul_pos (mul_pos two_pos (sub_pos.mpr hc1)) (sq_pos_of_pos hMin)) (mul_pos hLp hMax)
  have hAlphaMin_eq : alphaMin = min alphaBar (beta * alphaStar) := by
    simp only [alphaMin, alphaStar]; ring_nf
  refine ⟨by rw [hAlphaMin_eq]; exact lt_min hAlpha (mul_pos hBeta0 hAlphaStar_pos), ?_⟩
  by_cases hg0 : g = 0
  · have hexp0 : armijoExpParam f p d alphaBar beta c1 g = 0 := by
      rw [armijoExpParam_def]; exact Optimization.backtrackArmijoExp_eq_zero (by simp [d, hg0])
    rw [armijoStepParam_def, hexp0, pow_zero, mul_one]; exact min_le_left _ _
  · have hgd_le := inner_grad_gaussNewtonDir_le hMin hMinMax hLo hHi g
    have hd_norm := norm_gaussNewtonDir_le hMin hLo g
    have hp_mem : p ∈ S := by simpa using hseg 0 (left_mem_Icc.mpr hAlpha.le)
    have hderiv_p : fderiv ℝ f p d = ⟪g, d⟫_ℝ := by
      rw [(hgrad p hp_mem).hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]
    have hfd_lip : ∀ y ∈ S, ∀ z ∈ S, ‖fderiv ℝ f y - fderiv ℝ f z‖ ≤ L_p * ‖y - z‖ := by
      intro y hy z hz
      rw [(hgrad y hy).hasFDerivAt.fderiv, (hgrad z hz).hasFDerivAt.fderiv,
        ← map_sub, LinearIsometryEquiv.norm_map]; exact hlip y hy z hz
    have harm_alpha : ∀ α ∈ Ioc 0 (min alphaBar alphaStar),
        f (p + α • d) ≤ f p + c1 * α * ⟪g, d⟫_ℝ := by
      intro α hα
      have hrem := Optimization.abs_sub_fderiv_le_of_fderiv_lipschitzOn_segment hα.1.le
        (fun t ht ↦ hseg t ⟨ht.1, ht.2.trans (hα.2.trans (min_le_left _ _))⟩)
        (fun z hz ↦ (hgrad z hz).differentiableAt) hfd_lip
      rw [hderiv_p] at hrem
      have hquad : f (p + α • d) ≤ f p + α * ⟪g, d⟫_ℝ + (L_p / 2) * α ^ 2 * ‖d‖ ^ 2 := by
        linarith [(abs_le.mp hrem).2]
      have hgn_sq : ‖g‖ ^ 2 ≤ gammaMax * (-⟪g, d⟫_ℝ) :=
        (inv_mul_le_iff₀ hMax).mp (by change gammaMax⁻¹ * ‖g‖ ^ 2 ≤ -⟪g, d⟫_ℝ; linarith)
      have hd_sq : ‖d‖ ^ 2 ≤ (gammaMin⁻¹) ^ 2 * ‖g‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) hd_norm 2).trans_eq (by ring)
      have hC_step : (L_p * gammaMax / (2 * gammaMin ^ 2)) * α ≤ 1 - c1 := by
        have hdenom : 0 < L_p * gammaMax := mul_pos hLp hMax
        rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos two_pos (sq_pos_of_pos hMin))]
        calc L_p * gammaMax * α ≤ L_p * gammaMax * alphaStar :=
              mul_le_mul_of_nonneg_left (hα.2.trans (min_le_right _ _)) hdenom.le
          _ = (1 - c1) * (2 * gammaMin ^ 2) := by simp only [alphaStar]; field_simp [hdenom.ne']
      have hneg_gd : 0 ≤ -⟪g, d⟫_ℝ := by
        have h0 : 0 ≤ gammaMax⁻¹ * ‖g‖ ^ 2 := mul_nonneg (inv_nonneg.mpr hMax.le) (sq_nonneg _)
        linarith
      have hrem_bd : (L_p / 2) * α ^ 2 * ‖d‖ ^ 2 ≤ (1 - c1) * α * (-⟪g, d⟫_ℝ) := by
        calc (L_p / 2) * α ^ 2 * ‖d‖ ^ 2
            ≤ (L_p / 2) * α ^ 2 * ((gammaMin⁻¹) ^ 2 * (gammaMax * (-⟪g, d⟫_ℝ))) :=
              mul_le_mul_of_nonneg_left
                (hd_sq.trans (mul_le_mul_of_nonneg_left hgn_sq (sq_nonneg _)))
                (mul_nonneg (div_nonneg hLp.le two_pos.le) (sq_nonneg _))
          _ = ((L_p * gammaMax / (2 * gammaMin ^ 2)) * α) * (α * (-⟪g, d⟫_ℝ)) := by
              field_simp [hMin.ne']
          _ ≤ (1 - c1) * α * (-⟪g, d⟫_ℝ) :=
              (mul_le_mul_of_nonneg_right hC_step (mul_nonneg hα.1.le hneg_gd)).trans_eq (by ring)
      linarith
    by_cases hle : alphaBar ≤ alphaStar
    · have hexp0 : armijoExpParam f p d alphaBar beta c1 g = 0 := by
        rw [armijoExpParam_def]
        exact Optimization.backtrackArmijoExp_eq_zero (by
          simpa [mul_assoc] using harm_alpha alphaBar ⟨hAlpha, le_min le_rfl hle⟩)
      rw [armijoStepParam_def, hexp0, pow_zero, mul_one]; exact min_le_left _ _
    · let tStar : ℝ := alphaStar / alphaBar
      have htStar_pos : 0 < tStar := div_pos hAlphaStar_pos hAlpha
      have htStar_lt : tStar < 1 := (div_lt_one hAlpha).mpr (lt_of_not_ge hle)
      have harm_t : ∀ t ∈ Ioc 0 tStar, f (p + (alphaBar * t) • d) ≤
          f (p + (alphaBar * 0) • d) + c1 * t * (alphaBar * ⟪g, d⟫_ℝ) := fun t ht ↦ by
        have hmem : alphaBar * t ∈ Ioc 0 (min alphaBar alphaStar) := by
          refine ⟨mul_pos hAlpha ht.1, le_min ?_ ?_⟩
          · exact (mul_le_mul_of_nonneg_left (ht.2.trans htStar_lt.le) hAlpha.le).trans_eq
              (mul_one _)
          · simpa [tStar, mul_div_cancel₀ _ hAlpha.ne'] using
              mul_le_mul_of_nonneg_left ht.2 hAlpha.le
        simpa [mul_assoc, mul_left_comm] using harm_alpha (alphaBar * t) hmem
      have hbt := (Optimization.min_one_mul_le_pow_backtrackArmijoExp hBeta0 hBeta1 htStar_pos
        harm_t).2
      have hbt_le : beta * tStar ≤ 1 :=
        (mul_le_mul_of_nonneg_right hBeta1.le htStar_pos.le).trans (by linarith)
      rw [min_eq_right hbt_le] at hbt
      have hmul := mul_le_mul_of_nonneg_left hbt hAlpha.le
      rw [show alphaBar * (beta * tStar) = beta * alphaStar by
        simp only [tStar]; field_simp [hAlpha.ne']] at hmul
      rw [hAlphaMin_eq]; exact (min_le_right _ _).trans hmul

/-- **Accepted backtracking step-size lower bound (`lem:step_size`)**: when the trial segment
`p + [0, alphaBar] • d` stays inside `Metric.closedBall 0 R_p`,
`min alphaBar (2 * beta * (1 - c1) * gammaMin ^ 2 / (L_p * gammaMax)) ≤ armijoStepParam ...`. -/
theorem armijoStepParam_ge_alphaMin {m n np : ℕ}
    {H : EuclideanSpace ℝ (Fin np) → Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {u : EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin np)} {J : Matrix (Fin np) (Fin np) ℝ}
    {C_H C_HH R_p C_Hop R_u C_b gammaMin gammaMax alphaBar beta c1 : ℝ}
    (hnp : 0 < np) (hH : HasBoundedSecondDeriv H C_H C_HH)
    (hB : HasBoundedOnBall H R_p C_Hop) (hCb : 0 < C_b) (hb : ‖b‖ ≤ C_b)
    (hRu : 0 < R_u) (hu : ‖u‖ ≤ R_u) (hMin : 0 < gammaMin) (hMinMax : gammaMin ≤ gammaMax)
    (hLo : gammaMin • (1 : Matrix (Fin np) (Fin np) ℝ) ≤ J)
    (hHi : J ≤ gammaMax • (1 : Matrix (Fin np) (Fin np) ℝ))
    (hAlpha : 0 < alphaBar) (hBeta0 : 0 < beta) (hBeta1 : beta < 1) (hc1 : c1 < 1)
    (hseg : ∀ t ∈ Icc 0 alphaBar,
      p + t • gaussNewtonDir J (paramMisfitGrad H b u p) ∈ Metric.closedBall 0 R_p) :
    let g := paramMisfitGrad H b u p
    let d := gaussNewtonDir J g
    let L_p := (np : ℝ) * (C_H ^ 2 * R_u ^ 2 + C_HH * R_u * (C_Hop * R_u + C_b))
    let alphaMin := min alphaBar (2 * beta * (1 - c1) * gammaMin ^ 2 / (L_p * gammaMax))
    0 < alphaMin ∧ alphaMin ≤ armijoStepParam (dataMisfit H b u) p d alphaBar beta c1 g := by
  have hLp : 0 < (np : ℝ) * (C_H ^ 2 * R_u ^ 2 + C_HH * R_u * (C_Hop * R_u + C_b)) :=
    mul_pos (Nat.cast_pos.mpr hnp) (add_pos (mul_pos (sq_pos_of_pos hH.2.1) (sq_pos_of_pos hRu))
      (mul_pos (mul_pos hH.2.2.1 hRu) (add_pos (mul_pos hB.2.1 hRu) hCb)))
  exact armijoStepParam_ge_of_gradient_lipschitzOn_segment hLp hMin hMinMax hLo hHi
    hAlpha hBeta0 hBeta1 hc1 hseg
    (fun z _ ↦ hasGradientAt_dataMisfit b u ((hH.1.differentiable (by norm_num)) z))
    (fun y hy z hz ↦ norm_paramMisfitGrad_sub_le_on_closedBall hH hB hCb hb hRu.le hu hy hz)

/-- **Closed-ball iterate version of `lem:step_size`**: assuming only `‖p‖ ≤ R_p`, widening the
ball by `delta = alphaBar * (gammaMin⁻¹ * ‖g‖)` via `hasBoundedOnBall_add_radius` guarantees
`0 < alphaMin' ≤ armijoStepParam ...`. -/
theorem armijoStepParam_ge_alphaMin_of_norm_le {m n np : ℕ}
    {H : EuclideanSpace ℝ (Fin np) → Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {u : EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin np)} {J : Matrix (Fin np) (Fin np) ℝ}
    {C_H C_HH R_p C_Hop R_u C_b gammaMin gammaMax alphaBar beta c1 : ℝ}
    (hnp : 0 < np) (hH : HasBoundedSecondDeriv H C_H C_HH)
    (hB : HasBoundedOnBall H R_p C_Hop) (hCb : 0 < C_b) (hb : ‖b‖ ≤ C_b)
    (hRu : 0 < R_u) (hu : ‖u‖ ≤ R_u) (hp : ‖p‖ ≤ R_p)
    (hMin : 0 < gammaMin) (hMinMax : gammaMin ≤ gammaMax)
    (hLo : gammaMin • (1 : Matrix (Fin np) (Fin np) ℝ) ≤ J)
    (hHi : J ≤ gammaMax • (1 : Matrix (Fin np) (Fin np) ℝ))
    (hAlpha : 0 < alphaBar) (hBeta0 : 0 < beta) (hBeta1 : beta < 1) (hc1 : c1 < 1) :
    let g := paramMisfitGrad H b u p
    let d := gaussNewtonDir J g
    let delta := alphaBar * (gammaMin⁻¹ * ‖g‖)
    let C_Hop' := C_Hop + Real.sqrt np * C_H * delta
    let L_p' := (np : ℝ) * (C_H ^ 2 * R_u ^ 2 + C_HH * R_u * (C_Hop' * R_u + C_b))
    let alphaMin' := min alphaBar (2 * beta * (1 - c1) * gammaMin ^ 2 / (L_p' * gammaMax))
    0 < alphaMin' ∧ alphaMin' ≤ armijoStepParam (dataMisfit H b u) p d alphaBar beta c1 g := by
  intro g d delta C_Hop'
  have hdelta : 0 ≤ delta :=
    mul_nonneg hAlpha.le (mul_nonneg (inv_nonneg.mpr hMin.le) (norm_nonneg _))
  have hB' := hasBoundedOnBall_add_radius hH hB hdelta
  have hseg : ∀ t ∈ Icc 0 alphaBar, p + t • d ∈ Metric.closedBall 0 (R_p + delta) := by
    intro t ht; rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖p + t • d‖ ≤ ‖p‖ + t * ‖d‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg ht.1])
      _ ≤ R_p + alphaBar * (gammaMin⁻¹ * ‖g‖) := add_le_add hp (mul_le_mul ht.2
          (norm_gaussNewtonDir_le hMin hLo g) (norm_nonneg _) hAlpha.le)
  exact armijoStepParam_ge_alphaMin hnp hH hB' hCb hb hRu hu hMin hMinMax hLo hHi
    hAlpha hBeta0 hBeta1 hc1 hseg

/-! ### 7. Concrete `Fin 2` Witness -/

/-- Concrete `EuclideanSpace ℝ (Fin 2)` witness verifying `paramMisfitGrad`,
`dampedGaussNewtonMat`, `HasBoundedSecondDeriv`, `HasBoundedOnBall`, `HasLoewnerConditioning`,
`armijoStepParam_ge_alphaMin`, and unit-step acceptance for `H p = diag(sin (p 0), sin (p 1))`. -/
theorem exists_paramStep_witness_fin2 :
    ∃ (H : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (b u p : EuclideanSpace ℝ (Fin 2)),
      let g := paramMisfitGrad H b u p
      let J := dampedGaussNewtonMat H u p 1
      let d := gaussNewtonDir J g
      HasBoundedSecondDeriv H 1 1 ∧ HasBoundedOnBall H 2 1 ∧
      HasLoewnerConditioning (fun _ ↦ J) 2 5 ∧
      g = WithLp.toLp 2 ![(-1 : ℝ), -2] ∧ J = Matrix.diagonal ![(2 : ℝ), 5] ∧
      (1 / 80 : ℝ) ≤ armijoStepParam (dataMisfit H b u) p d 1 (1 / 2) (1 / 4) g ∧
      armijoStepParam (dataMisfit H b u) p d 1 (1 / 2) (1 / 4) g = 1 := by
  let E : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ Matrix.diagonal (Pi.single i (1 : ℝ))
  let H : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun p ↦ ∑ i : Fin 2, Real.sin (p i) • E i
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 2]
  let p : EuclideanSpace ℝ (Fin 2) := 0
  have hH_fd : ∀ q : EuclideanSpace ℝ (Fin 2), HasFDerivAt H
      (∑ i : Fin 2, (Real.cos (q i) •
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i)).smulRight (E i)) q := fun q ↦
    HasFDerivAt.fun_sum fun i _ ↦ (((Real.hasDerivAt_sin (q i)).comp_hasFDerivAt q
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).hasFDerivAt).smul_const
      (E i)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hpartial : ∀ q (i : Fin 2), partialForwardOp H q i = Real.cos (q i) • E i := fun q i ↦ by
    rw [partialForwardOp_def, (hH_fd q).fderiv]
    fin_cases i <;> simp [EuclideanSpace.single, Fin.sum_univ_two]
  have hpartial2 : ∀ q (i j : Fin 2),
      partial2ForwardOp H q i j = (if j = i then -Real.sin (q i) else 0) • E i := fun q i j ↦ by
    have hfun : (fun z ↦ partialForwardOp H z i) =
        fun z ↦ (Real.cos ∘ EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i) z • E i :=
      funext fun z ↦ hpartial z i
    rw [partial2ForwardOp_def, hfun, (((Real.hasDerivAt_cos (q i)).comp_hasFDerivAt q
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).hasFDerivAt).smul_const (E i)).fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
      EuclideanSpace.coe_proj, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
    by_cases hji : j = i <;> simp [hji, Ne.symm]
  have hE_norm : ∀ i : Fin 2, ‖E i‖ = 1 := fun i ↦ by
    simp [E, Matrix.l2_opNorm_diagonal, Pi.norm_single]
  have hH_sd : HasBoundedSecondDeriv H 1 1 :=
    ⟨ContDiff.sum fun i _ ↦ (Real.contDiff_sin.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).contDiff).smul contDiff_const,
     one_pos, one_pos,
     fun q i ↦ by
       rw [hpartial q i, norm_smul, hE_norm i, mul_one, Real.norm_eq_abs]
       exact Real.abs_cos_le_one _,
     fun q i j ↦ by
       rw [hpartial2 q i j, norm_smul, hE_norm i, mul_one, Real.norm_eq_abs]
       split_ifs <;> simp [Real.abs_sin_le_one]⟩
  have hH_diag : ∀ q, H q = Matrix.diagonal (fun i : Fin 2 ↦ Real.sin (q i)) := fun q ↦ by
    ext r c; fin_cases r <;> fin_cases c <;> simp [H, E, Fin.sum_univ_two]
  have hB : HasBoundedOnBall H 2 1 := ⟨by norm_num, one_pos, fun q _ ↦ by
    rw [hH_diag q, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _⟩
  have hp0 : ∀ k : Fin 2, partialForwardOp H p k = E k := fun k ↦ by rw [hpartial p k]; simp [p]
  have hH0 : H p = 0 := by rw [hH_diag p]; ext r c; fin_cases r <;> fin_cases c <;> simp [p]
  have hJac_eq : paramJacobian H u p = Matrix.diagonal ![(1 : ℝ), 2] := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [hp0, E, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hg_eq : paramMisfitGrad H b u p = WithLp.toLp 2 ![(-1 : ℝ), -2] := by
    apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective; ext i
    fin_cases i <;>
      simp [paramMisfitGrad_def, hH0, hJac_eq, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hJ_eq : dampedGaussNewtonMat H u p 1 = Matrix.diagonal ![(2 : ℝ), 5] := by
    rw [dampedGaussNewtonMat_apply, hJac_eq]
    ext r c; fin_cases r <;> fin_cases c <;> simp; all_goals norm_num
  have hJ_cond : HasLoewnerConditioning (fun _ ↦ dampedGaussNewtonMat H u p 1) 2 5 := by
    refine ⟨by norm_num, by norm_num, fun _ ↦ ⟨?_, ?_, ?_⟩⟩
    · rw [hJ_eq]; exact Matrix.isHermitian_diagonal _
    · rw [Matrix.le_iff, hJ_eq, show Matrix.diagonal ![(2 : ℝ), 5] - (2 : ℝ) • 1 =
        Matrix.diagonal ![(0 : ℝ), 3] by ext r c; fin_cases r <;> fin_cases c <;> simp; norm_num]
      exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
    · rw [Matrix.le_iff, hJ_eq, show (5 : ℝ) • 1 - Matrix.diagonal ![(2 : ℝ), 5] =
        Matrix.diagonal ![(3 : ℝ), 0] by ext r c; fin_cases r <;> fin_cases c <;> simp; norm_num]
      exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  let g := paramMisfitGrad H b u p
  let J := dampedGaussNewtonMat H u p 1
  let d := gaussNewtonDir J g
  have hJ_inv : J⁻¹ = Matrix.diagonal ![(1 / 2 : ℝ), 1 / 5] := Matrix.inv_eq_right_inv (by
    rw [show J = Matrix.diagonal ![(2 : ℝ), 5] from hJ_eq]
    ext r c; fin_cases r <;> fin_cases c <;> simp)
  have hd_eq : d = WithLp.toLp 2 ![(1 / 2 : ℝ), 2 / 5] := by
    apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective; ext i; dsimp only [d, g]
    rw [gaussNewtonDir_def, hJ_inv, hg_eq]
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, p + t • d ∈ Metric.closedBall 0 2 := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, show p = 0 from rfl, zero_add, norm_smul,
      Real.norm_of_nonneg ht.1]
    have hd_norm : ‖d‖ ≤ 2 := le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) (by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [hd_eq, Fin.sum_univ_two]; norm_num)
    calc t * ‖d‖ ≤ 1 * 2 := mul_le_mul ht.2 hd_norm (norm_nonneg _) zero_le_one
      _ = 2 := one_mul 2
  have hstep := armijoStepParam_ge_alphaMin (b := b) (u := u) (p := p) (J := J)
    (C_H := 1) (C_HH := 1) (R_p := 2) (C_Hop := 1) (R_u := 3) (C_b := 2)
    (gammaMin := 2) (gammaMax := 5) (alphaBar := 1) (beta := 1 / 2) (c1 := 1 / 4)
    (by decide) hH_sd hB (by norm_num)
    (le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) (by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [b, Fin.sum_univ_two]; norm_num))
    (by norm_num)
    (le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) (by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [u, Fin.sum_univ_two]; norm_num))
    (by norm_num) (by norm_num) (hJ_cond.2.2 0).2.1 (hJ_cond.2.2 0).2.2
    one_pos (by norm_num) (by norm_num) (by norm_num) hseg
  have hmin_eq : min (1 : ℝ) (2 * (1 / 2) * (1 - 1 / 4) * 2 ^ 2 /
      (((2 : ℕ) : ℝ) * (1 ^ 2 * 3 ^ 2 + 1 * 3 * (1 * 3 + 2)) * 5)) = 1 / 80 := by norm_num
  have hstep_ge : (1 / 80 : ℝ) ≤ armijoStepParam (dataMisfit H b u) p d 1 (1 / 2) (1 / 4) g := by
    change (1 / 80 : ℝ) ≤ armijoStepParam (dataMisfit H b u) p
      (gaussNewtonDir J (paramMisfitGrad H b u p)) 1 (1 / 2) (1 / 4) (paramMisfitGrad H b u p)
    dsimp only at hstep; simpa only [hmin_eq] using hstep.2
  have hArm0 : dataMisfit H b u (p + (1 * (1 : ℝ)) • d) ≤
      dataMisfit H b u (p + (1 * (0 : ℝ)) • d) + (1 / 4 : ℝ) * (1 * ⟪g, d⟫_ℝ) := by
    have hf0 : dataMisfit H b u p = 1 := by
      rw [dataMisfit_apply, hH0, map_zero, LinearMap.zero_apply, zero_sub, norm_neg,
        EuclideanSpace.real_norm_sq_eq]; simp [b, Fin.sum_univ_two]; norm_num
    have hgd : ⟪g, d⟫_ℝ = -13 / 10 := by
      dsimp only [g]; rw [hg_eq, hd_eq]; simp [PiLp.inner_apply, Fin.sum_univ_two]; norm_num
    have hs1 : (Real.sin (1 / 2) - 1) ^ 2 ≤ (25 / 48 : ℝ) ^ 2 := by
      have hlo := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 2)
      have hhi := Real.sin_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [sq_le_sq, abs_of_nonpos (by linarith), abs_of_nonneg (by norm_num)]; linarith
    have hs2 : (2 * Real.sin (2 / 5) - 1) ^ 2 ≤ (83 / 375 : ℝ) ^ 2 := by
      have hlo := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 2 / 5)
      have hhi := Real.sin_le (by norm_num : (0 : ℝ) ≤ 2 / 5)
      rw [sq_le_sq, abs_of_nonpos (by linarith), abs_of_nonneg (by norm_num)]; linarith
    have hfd : dataMisfit H b u d ≤ (1 / 2 : ℝ) * ((25 / 48 : ℝ) ^ 2 + (83 / 375 : ℝ) ^ 2) := by
      rw [dataMisfit_apply, hH_diag d, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have hc0 : ((Matrix.diagonal (fun i : Fin 2 ↦ Real.sin (d i))).toEuclideanLin u - b) 0 =
          Real.sin (1 / 2) - 1 := by
        simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, hd_eq, u, b]
      have hc1 : ((Matrix.diagonal (fun i : Fin 2 ↦ Real.sin (d i))).toEuclideanLin u - b) 1 =
          2 * Real.sin (2 / 5) - 1 := by
        simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, hd_eq, u, b]; ring
      rw [hc0, hc1]; exact mul_le_mul_of_nonneg_left (add_le_add hs1 hs2) (by norm_num)
    simp only [one_mul, one_smul, zero_smul, add_zero, show p = 0 from rfl]
    rw [zero_add, hf0, hgd]; linarith
  exact ⟨H, b, u, p, hH_sd, hB, hJ_cond, hg_eq, hJ_eq, hstep_ge,
    by rw [armijoStepParam_def, armijoExpParam_def, Optimization.backtrackArmijoExp_eq_zero hArm0]
       norm_num⟩

end ParameterStep

end Papers.arxiv_2605_06336

end
