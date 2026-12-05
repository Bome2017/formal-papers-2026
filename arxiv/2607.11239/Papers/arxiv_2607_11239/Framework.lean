module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Borie, Fabian Bastin, Stéphane
   Dellacherie, "An augmented Lagrangian algorithm for constrained nonlinear least-squares",
   arXiv:2607.11239, https://arxiv.org/abs/2607.11239. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockCholesky
public import PaperLib.Optimization.AugmentedLagrangian.SlackFormulation
public import PaperLib.Optimization.NonlinearProgramming.NullSpaceProjection
public import PaperLib.Optimization.TrustRegion.QuadraticModel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2607_11239.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Sort

/-!
# Augmented Lagrangian Framework, Projections, Block Cholesky, and Outer Loop

First- and second-order calculus of the augmented Lagrangian, orthogonal projection onto active
tangent subspaces, block Gram Cholesky factorization, bound-constrained projection formula, and
Algorithm 1 outer loop specification for `arXiv:2607.11239` (Sections 2.1 and 2.5).

## Source correspondence
- `main.tex`: `\label{eq:identity_al_lag_grad}`,
  `\label{eq:projection_bounds}`.
-/

public section

open Filter Matrix Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace Papers.arxiv_2607_11239

/-! ### 1. Jacobian Matrix, Gradients (Eq. 5), and Hessians (Eq. 6) -/

section CalculusIdentities

section JacHessDefs
variable {n k : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
  (x : EuclideanSpace ℝ (Fin n))

/-- Jacobian matrix `J_f(x) ∈ ℝ^{k × n}` representing `fderiv ℝ f x`. -/
noncomputable def jacobianMatrix : Matrix (Fin k) (Fin n) ℝ :=
  Matrix.toEuclideanLin.symm (fderiv ℝ f x).toLinearMap

lemma jacobianMatrix_def :
    jacobianMatrix f x = Matrix.toEuclideanLin.symm (fderiv ℝ f x).toLinearMap := by
  unfold jacobianMatrix; rfl

lemma toEuclideanLin_jacobianMatrix :
    (jacobianMatrix f x).toEuclideanLin = (fderiv ℝ f x).toLinearMap := by
  rw [jacobianMatrix_def, Matrix.toEuclideanLin.apply_symm_apply]

@[simp] lemma jacobianMatrix_mulVec (v : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix f x *ᵥ v.ofLp = (fderiv ℝ f x v).ofLp :=
  congrArg WithLp.ofLp (LinearMap.congr_fun (toEuclideanLin_jacobianMatrix f x) v)

@[simp] lemma jacobianMatrix_apply (i : Fin k) (j : Fin n) :
    jacobianMatrix f x i j = fderiv ℝ f x (EuclideanSpace.single j 1) i := by
  have h := congrFun (jacobianMatrix_mulVec f x (EuclideanSpace.single j (1 : ℝ))) i
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j] at h
  · simpa using h
  · intro l _ hlj; simp [hlj]
  · exact absurd (Finset.mem_univ j)

private lemma inner_toLp_transpose_mulVec (v : EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin k)) :
    ⟪WithLp.toLp 2 ((jacobianMatrix f x)ᵀ *ᵥ w.ofLp), v⟫_ℝ = ⟪w, fderiv ℝ f x v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial]
  change v.ofLp ⬝ᵥ ((jacobianMatrix f x)ᵀ *ᵥ w.ofLp) = (fderiv ℝ f x v).ofLp ⬝ᵥ w.ofLp
  rw [← jacobianMatrix_mulVec f x v, dotProduct_comm (jacobianMatrix f x *ᵥ v.ofLp),
    dotProduct_mulVec, ← mulVec_transpose, Matrix.transpose_transpose, dotProduct_comm]
end JacHessDefs

section HessDef
variable {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))

/-- Matrix representation of `Optimization.gradHessian f x`. -/
noncomputable def hessianMatrix : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.toEuclideanLin.symm (Optimization.gradHessian f x).toLinearMap

lemma hessianMatrix_def :
    hessianMatrix f x = Matrix.toEuclideanLin.symm (Optimization.gradHessian f x).toLinearMap := by
  unfold hessianMatrix; rfl

lemma toEuclideanLin_hessianMatrix :
    (hessianMatrix f x).toEuclideanLin = (Optimization.gradHessian f x).toLinearMap := by
  rw [hessianMatrix_def, Matrix.toEuclideanLin.apply_symm_apply]
end HessDef

section ALSecondOrder
variable {n nR nC : ℕ} (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nR))
  (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nC))
  (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin nC)) (μ : ℝ)

/-- Second-order curvature operator `S(x)` (eq:al_hessian_2nd_terms). -/
noncomputable def alSecondOrderOp : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ∑ i : Fin nR, r x i • Optimization.gradHessian (fun z ↦ r z i) x +
    ∑ i : Fin nC, firstOrderMult c x lam μ i • Optimization.gradHessian (fun z ↦ c z i) x

lemma alSecondOrderOp_def : alSecondOrderOp r c x lam μ =
    ∑ i : Fin nR, r x i • Optimization.gradHessian (fun z ↦ r z i) x +
      ∑ i : Fin nC, firstOrderMult c x lam μ i • Optimization.gradHessian (fun z ↦ c z i) x := by
  unfold alSecondOrderOp; rfl

/-- Matrix representation of the second-order curvature term `S(x)` (eq:al_hessian_2nd_terms). -/
noncomputable def alSecondOrderMatrix : Matrix (Fin n) (Fin n) ℝ :=
  ∑ i : Fin nR, r x i • hessianMatrix (fun z ↦ r z i) x +
    ∑ i : Fin nC, firstOrderMult c x lam μ i • hessianMatrix (fun z ↦ c z i) x

lemma alSecondOrderMatrix_def : alSecondOrderMatrix r c x lam μ =
    ∑ i : Fin nR, r x i • hessianMatrix (fun z ↦ r z i) x +
      ∑ i : Fin nC, firstOrderMult c x lam μ i • hessianMatrix (fun z ↦ c z i) x := by
  unfold alSecondOrderMatrix; rfl

lemma toEuclideanLin_alSecondOrderMatrix :
    (alSecondOrderMatrix r c x lam μ).toEuclideanLin =
      (alSecondOrderOp r c x lam μ).toLinearMap := by
  rw [alSecondOrderMatrix_def, alSecondOrderOp_def]; refine LinearMap.ext fun v ↦ ?_
  simp only [map_add, map_sum, map_smul, toEuclideanLin_hessianMatrix, LinearMap.add_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_sum, ContinuousLinearMap.toLinearMap_smul]
end ALSecondOrder

section FirstSecondOrder
variable {n nR nC : ℕ} {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nR)}
  {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nC)} {x : EuclideanSpace ℝ (Fin n)}

/-- Gradient characterization of `lsObj r`: `HasGradientAt (lsObj r) (J(x)ᵀ *ᵥ r(x)) x`. -/
theorem hasGradientAt_lsObj (hr : DifferentiableAt ℝ r x) :
    HasGradientAt (lsObj r) (WithLp.toLp 2 ((jacobianMatrix r x)ᵀ *ᵥ (r x).ofLp)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hr.hasFDerivAt.norm_sq.const_mul (1 / 2 : ℝ) :
    HasFDerivAt (lsObj r) _ x).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, nsmul_eq_mul,
    Nat.cast_ofNat, smul_eq_mul, InnerProductSpace.toDual_apply_apply, inner_toLp_transpose_mulVec]
  ring

/-- Gradient formula for `lsObj r`: `∇ (lsObj r) x = J(x)ᵀ *ᵥ r(x)`. -/
theorem gradient_lsObj (hr : DifferentiableAt ℝ r x) :
    gradient (lsObj r) x = WithLp.toLp 2 ((jacobianMatrix r x)ᵀ *ᵥ (r x).ofLp) :=
  (hasGradientAt_lsObj hr).gradient

private lemma hasGradientAt_inner_comp {k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)} (hf : DifferentiableAt ℝ f x)
    (w : EuclideanSpace ℝ (Fin k)) :
    HasGradientAt (fun z ↦ ⟪w, f z⟫_ℝ) (WithLp.toLp 2 ((jacobianMatrix f x)ᵀ *ᵥ w.ofLp)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((innerSL ℝ w).hasFDerivAt.comp x hf.hasFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply]
  exact (inner_toLp_transpose_mulVec f x v w).symm

/-- Gradient characterization of the Lagrangian `z ↦ lagrangian r c z lam`. -/
theorem hasGradientAt_lagrangian (hr : DifferentiableAt ℝ r x) (hc : DifferentiableAt ℝ c x)
    (lam : EuclideanSpace ℝ (Fin nC)) :
    HasGradientAt (fun z ↦ lagrangian r c z lam)
      (WithLp.toLp 2 ((jacobianMatrix r x)ᵀ *ᵥ (r x).ofLp +
        (jacobianMatrix c x)ᵀ *ᵥ lam.ofLp)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (hasGradientAt_lsObj hr).hasFDerivAt.fun_add
    (hasGradientAt_inner_comp hc lam).hasFDerivAt
  rw [show (fun z ↦ lsObj r z + ⟪lam, c z⟫_ℝ) = fun z ↦ lagrangian r c z lam from rfl] at h
  simpa only [map_add, WithLp.toLp_add] using h

/-- Gradient formula for the Lagrangian: `∇_x L(x, λ) = J(x)ᵀ *ᵥ r(x) + C(x)ᵀ *ᵥ λ`. -/
theorem gradient_lagrangian (hr : DifferentiableAt ℝ r x) (hc : DifferentiableAt ℝ c x)
    (lam : EuclideanSpace ℝ (Fin nC)) :
    gradient (fun z ↦ lagrangian r c z lam) x =
      WithLp.toLp 2 ((jacobianMatrix r x)ᵀ *ᵥ (r x).ofLp + (jacobianMatrix c x)ᵀ *ᵥ lam.ofLp) :=
  (hasGradientAt_lagrangian hr hc lam).gradient

/-- Gradient characterization of `z ↦ augLagrangian r c z lam μ`. -/
theorem hasGradientAt_augLagrangian (hr : DifferentiableAt ℝ r x) (hc : DifferentiableAt ℝ c x)
    (lam : EuclideanSpace ℝ (Fin nC)) (μ : ℝ) :
    HasGradientAt (fun z ↦ augLagrangian r c z lam μ)
      (WithLp.toLp 2 ((jacobianMatrix r x)ᵀ *ᵥ (r x).ofLp +
        (jacobianMatrix c x)ᵀ *ᵥ (firstOrderMult c x lam μ).ofLp)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsum := (hasGradientAt_lagrangian hr hc lam).hasFDerivAt.fun_add
    ((hasGradientAt_lsObj hc).hasFDerivAt.const_mul μ)
  rw [show (fun z ↦ lagrangian r c z lam + μ * lsObj c z) = fun z ↦ augLagrangian r c z lam μ
    from funext fun z ↦ by simp only [lagrangian_def, augLagrangian_def, lsObj_def]; ring] at hsum
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  rw [← real_inner_smul_left, ← inner_add_left]; congr 2; apply WithLp.ofLp_injective 2
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, firstOrderMult_def, mulVec_add, mulVec_smul]; abel

/-- Gradient formula for `Φ`: `∇_x Φ(x, λ, μ) = J(x)ᵀ *ᵥ r(x) + C(x)ᵀ *ᵥ λ̄(x, λ, μ)`. -/
theorem gradient_augLagrangian (hr : DifferentiableAt ℝ r x) (hc : DifferentiableAt ℝ c x)
    (lam : EuclideanSpace ℝ (Fin nC)) (μ : ℝ) :
    gradient (fun z ↦ augLagrangian r c z lam μ) x =
      WithLp.toLp 2 ((jacobianMatrix r x)ᵀ *ᵥ (r x).ofLp +
        (jacobianMatrix c x)ᵀ *ᵥ (firstOrderMult c x lam μ).ofLp) :=
  (hasGradientAt_augLagrangian hr hc lam μ).gradient

/-- **Eq. (5)**:
`∇_x Φ(x, λ, μ) = ∇_x L(x, λ̄(x, λ, μ))`. -/
theorem gradient_augLagrangian_eq_gradient_lagrangian (hr : DifferentiableAt ℝ r x)
    (hc : DifferentiableAt ℝ c x) (lam : EuclideanSpace ℝ (Fin nC)) (μ : ℝ) :
    gradient (fun z ↦ augLagrangian r c z lam μ) x =
      gradient (fun z ↦ lagrangian r c z (firstOrderMult c x lam μ)) x := by
  rw [gradient_augLagrangian hr hc lam μ, gradient_lagrangian hr hc (firstOrderMult c x lam μ)]

private abbrev coordProj (k : ℕ) (i : Fin k) : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin k ↦ ℝ) i

private lemma hasFDerivAt_coord_grad {k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)} (hf : ContDiffAt ℝ 2 f x)
    (i : Fin k) :
    HasFDerivAt (fun z ↦ gradient (fun w ↦ f w i) z)
      (Optimization.gradHessian (fun w ↦ f w i) x) x :=
  Optimization.hasFDerivAt_gradHessian
    (Optimization.differentiableAt_gradient_iff_differentiableAt_fderiv.mpr
      (((hf.continuousLinearMap_comp (coordProj k i)).fderiv_right
        (m := 1) le_rfl).differentiableAt one_ne_zero))

private lemma gradient_coord_eq {k : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {z : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f z) (i : Fin k) :
    gradient (fun w ↦ f w i) z = WithLp.toLp 2 (fun j : Fin n ↦ jacobianMatrix f z i j) := by
  refine HasGradientAt.gradient ?_; rw [hasGradientAt_iff_hasFDerivAt]
  refine ((coordProj k i).hasFDerivAt.comp z hf.hasFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply, InnerProductSpace.toDual_apply_apply]
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  simpa [Matrix.mulVec, dotProduct] using (congrFun (jacobianMatrix_mulVec f z v) i).symm

private lemma sum_smul_gradient_coord {k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)} {z : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f z) (w : EuclideanSpace ℝ (Fin k)) :
    (∑ i : Fin k, w i • gradient (fun y ↦ f y i) z) =
      WithLp.toLp 2 ((jacobianMatrix f z)ᵀ *ᵥ w.ofLp) := by
  apply WithLp.ofLp_injective 2; ext j
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [gradient_coord_eq hf i]; change w.ofLp i * jacobianMatrix f z i j = _; ring

private lemma hasFDerivAt_gradient_half_norm_sq {k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)} (hf : ContDiffAt ℝ 2 f x) :
    HasFDerivAt (gradient (lsObj f))
      (((jacobianMatrix f x)ᵀ * jacobianMatrix f x).toEuclideanLin.toContinuousLinearMap +
        ∑ i : Fin k, f x i • Optimization.gradHessian (fun w ↦ f w i) x) x := by
  have hf_diff := hf.differentiableAt two_ne_zero
  have hsum : HasFDerivAt (fun z ↦ ∑ i : Fin k, f z i • gradient (fun w ↦ f w i) z)
      (∑ i : Fin k, (f x i • Optimization.gradHessian (fun w ↦ f w i) x +
        ((coordProj k i).comp (fderiv ℝ f x)).smulRight (gradient (fun w ↦ f w i) x))) x :=
    HasFDerivAt.fun_sum fun i _ ↦
      ((coordProj k i).hasFDerivAt.comp x hf_diff.hasFDerivAt).fun_smul
        (hasFDerivAt_coord_grad hf i)
  have hev : (fun z ↦ ∑ i : Fin k, f z i • gradient (fun w ↦ f w i) z) =ᶠ[𝓝 x]
      gradient (lsObj f) :=
    ((hf.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt two_ne_zero).mono
      fun z hz ↦ (sum_smul_gradient_coord hz (f z)).trans (gradient_lsObj hz).symm
  refine (hsum.congr_of_eventuallyEq hev.symm).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hlin : (∑ i : Fin k, ((coordProj k i).comp (fderiv ℝ f x)) v •
      gradient (fun w ↦ f w i) x) =
      ((jacobianMatrix f x)ᵀ * jacobianMatrix f x).toEuclideanLin v := by
    apply WithLp.ofLp_injective 2; ext j
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, PiLp.proj_apply]
    change (∑ i : Fin k, (fderiv ℝ f x v).ofLp i * (gradient (fun w ↦ f w i) x).ofLp j) =
      (((jacobianMatrix f x)ᵀ * jacobianMatrix f x) *ᵥ v.ofLp) j
    rw [← mulVec_mulVec]; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [gradient_coord_eq hf_diff i, ← congrFun (jacobianMatrix_mulVec f x v) i, mul_comm,
        Matrix.mulVec, dotProduct]
  simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    Finset.sum_add_distrib, LinearMap.coe_toContinuousLinearMap']
  rw [hlin, add_comm]

private lemma hasFDerivAt_gradient_inner_comp {k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)} (hc : ContDiffAt ℝ 2 f x)
    (w : EuclideanSpace ℝ (Fin k)) :
    HasFDerivAt (gradient (fun z ↦ ⟪w, f z⟫_ℝ))
      (∑ i : Fin k, w i • Optimization.gradHessian (fun z ↦ f z i) x) x := by
  refine (HasFDerivAt.fun_sum fun i _ ↦
    (hasFDerivAt_coord_grad hc i).const_smul (w i)).congr_of_eventuallyEq ?_
  filter_upwards [(hc.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt two_ne_zero]
    with z hz
  exact ((sum_smul_gradient_coord hz w).trans (hasGradientAt_inner_comp hz w).gradient.symm).symm

/-- Fréchet derivative of `gradient (fun z ↦ augLagrangian r c z lam μ)` at `x`. -/
theorem hasFDerivAt_gradient_augLagrangian (hr : ContDiffAt ℝ 2 r x) (hc : ContDiffAt ℝ 2 c x)
    (lam : EuclideanSpace ℝ (Fin nC)) (μ : ℝ) :
    HasFDerivAt (gradient (fun z ↦ augLagrangian r c z lam μ))
      (((jacobianMatrix r x)ᵀ * jacobianMatrix r x +
          μ • ((jacobianMatrix c x)ᵀ * jacobianMatrix c x)).toEuclideanLin.toContinuousLinearMap +
        alSecondOrderOp r c x lam μ) x := by
  have hcomb := ((hasFDerivAt_gradient_half_norm_sq hr).fun_add
    (hasFDerivAt_gradient_inner_comp hc lam)).fun_add
    ((hasFDerivAt_gradient_half_norm_sq hc).const_smul μ)
  have hev : (fun z ↦ gradient (lsObj r) z + gradient (fun w ↦ ⟪lam, c w⟫_ℝ) z +
      μ • gradient (lsObj c) z) =ᶠ[𝓝 x] gradient (fun z ↦ augLagrangian r c z lam μ) := by
    filter_upwards [(hr.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt two_ne_zero,
      (hc.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt two_ne_zero] with z hrz hcz
    rw [gradient_lsObj hrz, (hasGradientAt_inner_comp hcz lam).gradient,
      gradient_lsObj hcz, gradient_augLagrangian hrz hcz lam μ]
    apply WithLp.ofLp_injective 2
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, firstOrderMult_def, mulVec_add, mulVec_smul]; abel
  refine (hcomb.congr_of_eventuallyEq hev.symm).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hsplit : (∑ i : Fin nC, lam i • Optimization.gradHessian (fun w ↦ c w i) x v) +
      μ • ∑ i : Fin nC, c x i • Optimization.gradHessian (fun w ↦ c w i) x v =
      ∑ i : Fin nC, firstOrderMult c x lam μ i • Optimization.gradHessian (fun w ↦ c w i) x v := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, ← add_smul]; rfl
  simp only [alSecondOrderOp_def, add_apply, smul_apply, sum_apply,
    LinearMap.coe_toContinuousLinearMap', map_add, map_smul, smul_add]
  rw [← hsplit]; abel

/-- **Eq. (6)** (`\label{eq:al_hessian_2nd_terms}`, operator form):
`∇²_{xx} Φ(x, λ, μ) = J(x)ᵀ J(x) + μ C(x)ᵀ C(x) + S(x)`. -/
theorem gradHessian_augLagrangian (hr : ContDiffAt ℝ 2 r x) (hc : ContDiffAt ℝ 2 c x)
    (lam : EuclideanSpace ℝ (Fin nC)) (μ : ℝ) :
    Optimization.gradHessian (fun z ↦ augLagrangian r c z lam μ) x =
      ((jacobianMatrix r x)ᵀ * jacobianMatrix r x +
          μ • ((jacobianMatrix c x)ᵀ * jacobianMatrix c x)).toEuclideanLin.toContinuousLinearMap +
        alSecondOrderOp r c x lam μ :=
  Optimization.gradHessian_eq_of_hasFDerivAt (hasFDerivAt_gradient_augLagrangian hr hc lam μ)

/-- **Eq. (6)** (`\label{eq:al_hessian_2nd_terms}`, matrix form):
matrix representation of `∇²_{xx} Φ(x, λ, μ)` as `Jᵀ J + μ Cᵀ C + S(x)`. -/
theorem hessianMatrix_augLagrangian (hr : ContDiffAt ℝ 2 r x) (hc : ContDiffAt ℝ 2 c x)
    (lam : EuclideanSpace ℝ (Fin nC)) (μ : ℝ) :
    hessianMatrix (fun z ↦ augLagrangian r c z lam μ) x =
      (jacobianMatrix r x)ᵀ * jacobianMatrix r x +
        μ • ((jacobianMatrix c x)ᵀ * jacobianMatrix c x) + alSecondOrderMatrix r c x lam μ := by
  refine Matrix.toEuclideanLin.injective (LinearMap.ext fun v ↦ ?_)
  rw [toEuclideanLin_hessianMatrix, gradHessian_augLagrangian hr hc lam μ]
  simp only [map_add, LinearMap.add_apply, ContinuousLinearMap.toLinearMap_add,
    toEuclideanLin_alSecondOrderMatrix]; rfl

/-- **Eq. (6)** (bilinear-form identity): for any `u, v ∈ ℝ^n`,
`⟪u, ∇²_{xx} Φ(x, λ, μ) v⟫ = ⟪J u, J v⟫ + μ ⟪C u, C v⟫ + ⟪u, S(x) v⟫`. -/
theorem inner_gradHessian_augLagrangian (hr : ContDiffAt ℝ 2 r x) (hc : ContDiffAt ℝ 2 c x)
    (lam : EuclideanSpace ℝ (Fin nC)) (μ : ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, Optimization.gradHessian (fun z ↦ augLagrangian r c z lam μ) x v⟫_ℝ =
      ⟪(jacobianMatrix r x).toEuclideanLin u, (jacobianMatrix r x).toEuclideanLin v⟫_ℝ +
        μ * ⟪(jacobianMatrix c x).toEuclideanLin u, (jacobianMatrix c x).toEuclideanLin v⟫_ℝ +
        (∑ i : Fin nR, r x i * ⟪u, Optimization.gradHessian (fun z ↦ r z i) x v⟫_ℝ +
          ∑ i : Fin nC, firstOrderMult c x lam μ i *
            ⟪u, Optimization.gradHessian (fun z ↦ c z i) x v⟫_ℝ) := by
  have hGram : ∀ {k : ℕ} (M : Matrix (Fin k) (Fin n) ℝ),
      ⟪u, (Mᵀ * M).toEuclideanLin v⟫_ℝ = ⟪M.toEuclideanLin u, M.toEuclideanLin v⟫_ℝ := fun M ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial, dotProduct_comm]
    change u.ofLp ⬝ᵥ ((Mᵀ * M) *ᵥ v.ofLp) = (M *ᵥ v.ofLp) ⬝ᵥ (M *ᵥ u.ofLp)
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  rw [gradHessian_augLagrangian hr hc lam μ]
  simp only [add_apply, LinearMap.coe_toContinuousLinearMap', alSecondOrderOp_def, sum_apply,
    smul_apply, map_add, map_smul, inner_add_right, inner_smul_right, inner_sum]
  change (⟪u, ((jacobianMatrix r x)ᵀ * jacobianMatrix r x).toEuclideanLin v⟫_ℝ +
      μ * ⟪u, ((jacobianMatrix c x)ᵀ * jacobianMatrix c x).toEuclideanLin v⟫_ℝ) + _ = _
  rw [hGram (jacobianMatrix r x), hGram (jacobianMatrix c x)]

end FirstSecondOrder

end CalculusIdentities

/-! ### 2. Tangent-Space Orthogonal Projector (Eq. 10 & Eq. 22–23) -/

section TangentProjector
variable {n m : ℕ}

/-- `tangentSubspaceOfAct A act` is `ker (augmentedConstraintMatrix A act).toEuclideanLin`. -/
theorem tangentSubspaceOfAct_eq_ker (A : Matrix (Fin m) (Fin n) ℝ) (act : Finset (Fin n)) :
    tangentSubspaceOfAct A act =
      LinearMap.ker (augmentedConstraintMatrix A act).toEuclideanLin := by
  ext d; rw [mem_tangentSubspaceOfAct_iff, LinearMap.mem_ker]; constructor
  · rintro ⟨hAd, hd⟩; apply WithLp.ofLp_injective 2; ext (i | i)
    · simpa [Matrix.mulVec, dotProduct] using congrFun hAd i
    · change (augmentedConstraintMatrix A act *ᵥ d.ofLp) (Sum.inr i) = 0
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i.1]
      · simpa using hd i.1 i.2
      · intro j _ hji; simp [Ne.symm hji]
      · exact absurd (Finset.mem_univ i.1)
  · intro hker
    have hmv : augmentedConstraintMatrix A act *ᵥ d.ofLp = 0 := congrArg WithLp.ofLp hker
    refine ⟨funext fun i ↦ by simpa [Matrix.mulVec, dotProduct] using congrFun hmv (Sum.inl i),
      fun i hi ↦ ?_⟩
    have hrow := congrFun hmv (Sum.inr ⟨i, hi⟩)
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i] at hrow
    · simpa using hrow
    · intro j _ hji; simp [Ne.symm hji]
    · exact absurd (Finset.mem_univ i)

/-- `tangentSubspace A l u x` is the kernel of the active augmented constraint matrix. -/
theorem tangentSubspace_eq_ker (A : Matrix (Fin m) (Fin n) ℝ) (l u : Fin n → EReal)
    (x : EuclideanSpace ℝ (Fin n)) :
    tangentSubspace A l u x =
      LinearMap.ker (augmentedConstraintMatrix A (activeBounds l u x)).toEuclideanLin :=
  tangentSubspaceOfAct_eq_ker A (activeBounds l u x)

/-- Closed-form kernel projector for `augmentedConstraintMatrix A act` under full row rank. -/
theorem kerProjector_augmentedConstraintMatrix {A : Matrix (Fin m) (Fin n) ℝ}
    {act : Finset (Fin n)} (hfull : IsFullRowRank (augmentedConstraintMatrix A act)) :
    let At := augmentedConstraintMatrix A act
    Optimization.kerProjector At = 1 - Atᵀ * (At * Atᵀ)⁻¹ * At :=
  Optimization.kerProjector_eq_one_sub_transpose_mul_inv_mul hfull

/-- **Eq. (10)**: under `IsFullRowRank Ã`, orthogonal
projection onto `tangentSubspaceOfAct A act` equals `(1 - Ãᵀ * (Ã * Ãᵀ)⁻¹ * Ã).toEuclideanLin`.
-/
theorem starProjection_tangentSubspaceOfAct {A : Matrix (Fin m) (Fin n) ℝ}
    {act : Finset (Fin n)} (hfull : IsFullRowRank (augmentedConstraintMatrix A act)) :
    let At := augmentedConstraintMatrix A act
    (Submodule.starProjection (tangentSubspaceOfAct A act)).toLinearMap =
      (1 - Atᵀ * (At * Atᵀ)⁻¹ * At).toEuclideanLin := by
  intro At; have hker := tangentSubspaceOfAct_eq_ker A act
  have hkerP : (Optimization.kerProjector At).toEuclideanLin =
      (1 - Atᵀ * (At * Atᵀ)⁻¹ * At).toEuclideanLin :=
    congrArg Matrix.toEuclideanLin (kerProjector_augmentedConstraintMatrix hfull)
  refine LinearMap.ext fun v ↦ Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw ↦ ?_
  · rw [hker, ← hkerP, Optimization.toEuclideanLin_kerProjector_apply]
    exact Submodule.starProjection_apply_mem _ v
  · rw [hker] at hw; rw [← hkerP, Optimization.toEuclideanLin_kerProjector_apply]
    exact Submodule.starProjection_inner_eq_zero v w hw

/-- **Eq. (10)** specialized to `tangentSubspace A l u x` under Assumption 4 (`FullRankActive`). -/
theorem starProjection_tangentSubspace {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {l u : Fin n → EReal} (hact : FullRankActive A b l u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ linearPolyhedron A b l u) :
    let At := augmentedConstraintMatrix A (activeBounds l u x)
    (Submodule.starProjection (tangentSubspace A l u x)).toLinearMap =
      (1 - Atᵀ * (At * Atᵀ)⁻¹ * At).toEuclideanLin :=
  starProjection_tangentSubspaceOfAct (hact x hx)

/-- **Eq. (22)–(23)**: solving
`(Ã * Ãᵀ) *ᵥ y = Ã *ᵥ v` recovers the tangent-space projection as `v - Ãᵀ *ᵥ y`. -/
theorem starProjection_tangentSubspaceOfAct_of_normalEq {A : Matrix (Fin m) (Fin n) ℝ}
    {act : Finset (Fin n)} (hfull : IsFullRowRank (augmentedConstraintMatrix A act))
    (v : EuclideanSpace ℝ (Fin n)) (y : Fin m ⊕ {i : Fin n // i ∈ act} → ℝ)
    (hy : (augmentedConstraintMatrix A act * (augmentedConstraintMatrix A act)ᵀ) *ᵥ y =
      augmentedConstraintMatrix A act *ᵥ v.ofLp) :
    Submodule.starProjection (tangentSubspaceOfAct A act) v =
      WithLp.toLp 2 (v.ofLp - (augmentedConstraintMatrix A act)ᵀ *ᵥ y) := by
  let At := augmentedConstraintMatrix A act
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp
    (Optimization.isUnit_mul_transpose_of_injective hfull)
  have hy_eq : y = (At * Atᵀ)⁻¹ *ᵥ (At *ᵥ v.ofLp) := by
    rw [← hy, mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, one_mulVec]
  have hproj : Submodule.starProjection (tangentSubspaceOfAct A act) v =
      (1 - Atᵀ * (At * Atᵀ)⁻¹ * At).toEuclideanLin v :=
    LinearMap.congr_fun (starProjection_tangentSubspaceOfAct hfull) v
  rw [hproj]; apply WithLp.ofLp_injective 2
  change (1 - Atᵀ * (At * Atᵀ)⁻¹ * At) *ᵥ v.ofLp = v.ofLp - Atᵀ *ᵥ y
  rw [sub_mulVec, one_mulVec, Matrix.mul_assoc Atᵀ, ← mulVec_mulVec, ← mulVec_mulVec, ← hy_eq]

end TangentProjector

/-! ### 3. Block Gram and Cholesky Factorization (Eq. 25–27) -/

section BlockGramCholesky
variable {n m : ℕ}

section GramDefs
variable (A : Matrix (Fin m) (Fin n) ℝ) (act : Finset (Fin n))

/-- Column restriction `A_act = A E_act` of `A` to indices in `act : Finset (Fin n)`. -/
def activeCols : Matrix (Fin m) {i : Fin n // i ∈ act} ℝ := A.submatrix id Subtype.val

lemma activeCols_def : activeCols A act = A.submatrix id Subtype.val := by unfold activeCols; rfl

@[simp] lemma activeCols_apply (i : Fin m) (k : {i : Fin n // i ∈ act}) :
    activeCols A act i k = A i k.1 := by rw [activeCols_def]; rfl

/-- Augmented constraint Gram matrix `Ã Ãᵀ` (eq:augmented_grammat). -/
noncomputable def augmentedGram :
    Matrix (Fin m ⊕ {i : Fin n // i ∈ act}) (Fin m ⊕ {i : Fin n // i ∈ act}) ℝ :=
  augmentedConstraintMatrix A act * (augmentedConstraintMatrix A act)ᵀ

lemma augmentedGram_def :
    augmentedGram A act = augmentedConstraintMatrix A act * (augmentedConstraintMatrix A act)ᵀ := by
  unfold augmentedGram; rfl

@[simp] theorem toBlocks₁₁_augmentedGram : (augmentedGram A act).toBlocks₁₁ = A * Aᵀ := by
  ext i j; change (augmentedGram A act) (Sum.inl i) (Sum.inl j) = (A * Aᵀ) i j
  rw [augmentedGram_def, Matrix.mul_apply, Matrix.mul_apply]; rfl

@[simp] theorem toBlocks₁₂_augmentedGram :
    (augmentedGram A act).toBlocks₁₂ = activeCols A act := by
  ext i k; change (augmentedGram A act) (Sum.inl i) (Sum.inr k) = activeCols A act i k
  rw [augmentedGram_def, Matrix.mul_apply, Fintype.sum_eq_single k.1]
  · simp [Matrix.transpose_apply]
  · intro j hne; simp [Matrix.transpose_apply, hne.symm]

@[simp] theorem toBlocks₂₁_augmentedGram :
    (augmentedGram A act).toBlocks₂₁ = (activeCols A act)ᵀ := by
  ext k j; change (augmentedGram A act) (Sum.inr k) (Sum.inl j) = (activeCols A act)ᵀ k j
  rw [augmentedGram_def, Matrix.mul_apply, Fintype.sum_eq_single k.1]
  · simp [Matrix.transpose_apply]
  · intro i hne; simp [Matrix.transpose_apply, hne.symm]

@[simp] theorem toBlocks₂₂_augmentedGram : (augmentedGram A act).toBlocks₂₂ = 1 := by
  ext k₁ k₂; change (augmentedGram A act) (Sum.inr k₁) (Sum.inr k₂) = (1 : Matrix _ _ ℝ) k₁ k₂
  rw [augmentedGram_def, Matrix.mul_apply, Fintype.sum_eq_single k₁.1]
  · by_cases hk : k₁.1 = k₂.1 <;>
      simp [Matrix.transpose_apply, Matrix.one_apply, Subtype.ext_iff, hk, Ne.symm]
  · intro j hne; simp [Matrix.transpose_apply, hne.symm]

/-- **Eq. (25)**: `2 × 2` block decomposition of `Ã Ãᵀ`. -/
theorem augmentedGram_eq_fromBlocks :
    augmentedGram A act = Matrix.fromBlocks (A * Aᵀ) (activeCols A act) (activeCols A act)ᵀ 1 := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks (augmentedGram A act)]
  simp only [toBlocks₁₁_augmentedGram, toBlocks₁₂_augmentedGram, toBlocks₂₁_augmentedGram,
    toBlocks₂₂_augmentedGram]
end GramDefs

/-- Under `IsFullRowRank (augmentedConstraintMatrix A act)`, `augmentedGram A act` is `PosDef`. -/
theorem posDef_augmentedGram {A : Matrix (Fin m) (Fin n) ℝ} {act : Finset (Fin n)}
    (hfull : IsFullRowRank (augmentedConstraintMatrix A act)) : (augmentedGram A act).PosDef := by
  rw [augmentedGram_def]; exact Optimization.posDef_mul_transpose_of_injective hfull

private noncomputable def actReidx (m : ℕ) (act : Finset (Fin n)) :
    Fin m ⊕ Fin act.card ≃ Fin m ⊕ {i : Fin n // i ∈ act} :=
  (Equiv.refl (Fin m)).sumCongr (act.orderIsoOfFin rfl).toEquiv

section CholeskyDefs
variable (A : Matrix (Fin m) (Fin n) ℝ) (act : Finset (Fin n))
  (hfull : IsFullRowRank (augmentedConstraintMatrix A act))

/-- Block lower-triangular Cholesky factor `L` of `augmentedGram A act` via `Matrix.blockCholesky`.
-/
noncomputable def augmentedGramCholesky :
    Matrix (Fin m ⊕ {i : Fin n // i ∈ act}) (Fin m ⊕ {i : Fin n // i ∈ act}) ℝ :=
  (Matrix.blockCholesky ((posDef_augmentedGram hfull).submatrix (actReidx m act).injective)).reindex
    (actReidx m act) (actReidx m act)

private lemma augmentedGramCholesky_def :
    augmentedGramCholesky A act hfull = (Matrix.blockCholesky
      ((posDef_augmentedGram hfull).submatrix (actReidx m act).injective)).reindex
      (actReidx m act) (actReidx m act) := by unfold augmentedGramCholesky; rfl

private lemma toBlocks₁₁_augmentedGramCholesky :
    (augmentedGramCholesky A act hfull).toBlocks₁₁ = (Matrix.blockCholesky
      ((posDef_augmentedGram hfull).submatrix (actReidx m act).injective)).toBlocks₁₁ := by
  rw [augmentedGramCholesky_def]; ext i j; simp [Matrix.toBlocks₁₁, Matrix.reindex_apply, actReidx]

private lemma toBlocks₂₂_augmentedGramCholesky :
    (augmentedGramCholesky A act hfull).toBlocks₂₂ = ((Matrix.blockCholesky
      ((posDef_augmentedGram hfull).submatrix (actReidx m act).injective)).toBlocks₂₂).reindex
      (act.orderIsoOfFin rfl).toEquiv (act.orderIsoOfFin rfl).toEquiv := by
  rw [augmentedGramCholesky_def]; ext i j; simp [Matrix.toBlocks₂₂, Matrix.reindex_apply, actReidx]

/-- **Eq. (26)** Cholesky reconstruction: `L * Lᵀ = augmentedGram A act`. -/
theorem augmentedGramCholesky_mul_transpose :
    augmentedGramCholesky A act hfull * (augmentedGramCholesky A act hfull)ᵀ =
      augmentedGram A act := by
  rw [augmentedGramCholesky_def, Matrix.transpose_reindex, Matrix.reindex_apply,
    Matrix.reindex_apply, Matrix.submatrix_mul_equiv _ _ _ (actReidx m act).symm,
    Matrix.blockCholesky_mul_transpose]
  ext i j; simp

/-- Upper-right block of `L` vanishes: `L₁₂ = 0`. -/
@[simp] theorem toBlocks₁₂_augmentedGramCholesky :
    (augmentedGramCholesky A act hfull).toBlocks₁₂ = 0 := by
  rw [augmentedGramCholesky_def]; ext i k
  simpa [Matrix.toBlocks₁₂, Matrix.reindex_apply, actReidx] using
    congrArg (fun M ↦ M i ((act.orderIsoOfFin rfl).toEquiv.symm k)) (Matrix.toBlocks₁₂_blockCholesky
      ((posDef_augmentedGram hfull).submatrix (actReidx m act).injective))

/-- Top-left block of `L`: `L₁₁ * L₁₁ᵀ = A * Aᵀ`. -/
theorem toBlocks₁₁_augmentedGramCholesky_mul_transpose :
    (augmentedGramCholesky A act hfull).toBlocks₁₁ *
      ((augmentedGramCholesky A act hfull).toBlocks₁₁)ᵀ = A * Aᵀ := by
  have h11 := congrArg Matrix.toBlocks₁₁ (augmentedGramCholesky_mul_transpose A act hfull)
  rw [toBlocks₁₁_augmentedGram] at h11; rw [← h11]
  have hz : ∀ i k, augmentedGramCholesky A act hfull (Sum.inl i) (Sum.inr k) = 0 :=
    fun i k ↦ congrFun (congrFun (toBlocks₁₂_augmentedGramCholesky A act hfull) i) k
  ext i j; simp [Matrix.toBlocks₁₁, Matrix.mul_apply, Fintype.sum_sum_type, hz]

/-- Lower-left block of `L` (**Eq. 27**): `L₂₁ = (L₁₁⁻¹ * A_act)ᵀ`. -/
theorem toBlocks₂₁_augmentedGramCholesky :
    (augmentedGramCholesky A act hfull).toBlocks₂₁ =
      ((augmentedGramCholesky A act hfull).toBlocks₁₁⁻¹ * activeCols A act)ᵀ := by
  let eo := act.orderIsoOfFin rfl
  let S := (augmentedGram A act).submatrix (actReidx m act) (actReidx m act)
  let hS := (posDef_augmentedGram hfull).submatrix (actReidx m act).injective
  have hL21 : (augmentedGramCholesky A act hfull).toBlocks₂₁ =
      ((Matrix.blockCholesky hS).toBlocks₂₁).submatrix eo.toEquiv.symm id := by
    rw [augmentedGramCholesky_def]; ext k j
    simp [Matrix.toBlocks₂₁, Matrix.reindex_apply, actReidx, eo]
  have hblk := congrArg Matrix.toBlocks₂₁ (Matrix.blockCholesky_eq_fromBlocks hS)
  rw [Matrix.toBlocks_fromBlocks₂₁] at hblk
  have hS12 : S.toBlocks₁₂ = (activeCols A act).submatrix id eo.toEquiv := by
    ext i k; simpa [S, actReidx, Matrix.toBlocks₁₂, eo] using
      congrArg (fun M ↦ M i (eo.toEquiv k)) (toBlocks₁₂_augmentedGram A act)
  rw [toBlocks₁₁_augmentedGramCholesky, hL21, hblk, hS12]; ext k j
  simp only [Matrix.submatrix_apply, id_eq, Matrix.transpose_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [eo]

/-- Bottom-right block of `L` satisfies `L₂₂ * L₂₂ᵀ = I - L₂₁ * L₂₁ᵀ`. -/
theorem toBlocks₂₂_augmentedGramCholesky_mul_transpose :
    (augmentedGramCholesky A act hfull).toBlocks₂₂ *
      ((augmentedGramCholesky A act hfull).toBlocks₂₂)ᵀ =
      1 - (augmentedGramCholesky A act hfull).toBlocks₂₁ *
        ((augmentedGramCholesky A act hfull).toBlocks₂₁)ᵀ := by
  have h22 := congrArg Matrix.toBlocks₂₂ (augmentedGramCholesky_mul_transpose A act hfull)
  rw [toBlocks₂₂_augmentedGram] at h22; refine eq_sub_of_add_eq' ?_; rw [← h22]; ext i j
  simp [Matrix.toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.toBlocks₂₁]

/-- Diagonal blocks `L₁₁` and `L₂₂` of `augmentedGramCholesky` are lower triangular with positive
diagonal, and `(L.reindex toLex toLex).IsPosDiagLowerTriangular`. -/
theorem augmentedGramCholesky_isPosDiagLowerTriangular :
    (augmentedGramCholesky A act hfull).toBlocks₁₁.IsPosDiagLowerTriangular ∧
      (augmentedGramCholesky A act hfull).toBlocks₂₂.IsPosDiagLowerTriangular ∧
      ((augmentedGramCholesky A act hfull).reindex toLex toLex).IsPosDiagLowerTriangular := by
  have h11 : (augmentedGramCholesky A act hfull).toBlocks₁₁.IsPosDiagLowerTriangular := by
    rw [toBlocks₁₁_augmentedGramCholesky]; exact Matrix.PosDef.cholesky_isPosDiagLowerTriangular _
  have h22 : (augmentedGramCholesky A act hfull).toBlocks₂₂.IsPosDiagLowerTriangular := by
    rw [toBlocks₂₂_augmentedGramCholesky]
    exact (Matrix.PosDef.cholesky_isPosDiagLowerTriangular _).reindex (act.orderIsoOfFin rfl)
  refine ⟨h11, h22, ?_⟩
  rw [show augmentedGramCholesky A act hfull = Matrix.fromBlocks
      (augmentedGramCholesky A act hfull).toBlocks₁₁ 0
      (augmentedGramCholesky A act hfull).toBlocks₂₁
      (augmentedGramCholesky A act hfull).toBlocks₂₂ by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (augmentedGramCholesky A act hfull)]
    rw [toBlocks₁₂_augmentedGramCholesky]]
  exact Matrix.reindex_toLex_fromBlocks_zero₁₂_isPosDiagLowerTriangular h11 _ h22

end CholeskyDefs
end BlockGramCholesky

/-! ### 4. Bound-Constrained Projection Formula (Eq. 28) -/

section BoundConstrainedProjection

/-- When `m = 0` and all variable bounds are finite, `linearPolyhedron A b l u` reduces to
`Optimization.euclideanBox l u`. -/
theorem linearPolyhedron_finZero_eq_euclideanBox {n : ℕ} (A : Matrix (Fin 0) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin 0)) (l u : Fin n → ℝ) :
    linearPolyhedron A b (fun i ↦ (l i : EReal)) (fun i ↦ (u i : EReal)) =
      Optimization.euclideanBox l u := by
  ext x; simp only [mem_linearPolyhedron_iff, Optimization.mem_euclideanBox_iff,
    EReal.coe_le_coe_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨funext fun i ↦ i.elim0, h⟩⟩

/-- Orthogonal projection onto `Optimization.euclideanBox l u` is `clampBox l u`. -/
theorem metricProj_euclideanBox_eq_clampBox {n : ℕ} {l u : Fin n → ℝ} (hlu : ∀ i, l i ≤ u i)
    (x : EuclideanSpace ℝ (Fin n)) :
    Optimization.metricProj (Optimization.euclideanBox l u) x =
      WithLp.toLp 2 (AugmentedLagrangian.clampBox l u x.ofLp) := by
  symm; rw [Optimization.eq_metricProj_iff (Optimization.nonempty_euclideanBox_iff.mpr hlu)
    (Optimization.isClosed_euclideanBox l u) (Optimization.convex_euclideanBox l u)]
  have hvar := (AugmentedLagrangian.eq_clampBox_iff hlu x.ofLp
    (AugmentedLagrangian.clampBox l u x.ofLp)).mp rfl
  refine ⟨fun i ↦ ⟨hvar.1.1 i, hvar.1.2 i⟩, fun y hy ↦ ?_⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hdot := hvar.2 y.ofLp ⟨fun i ↦ (hy i).1, fun i ↦ (hy i).2⟩
  change (x.ofLp - AugmentedLagrangian.clampBox l u x.ofLp) ⬝ᵥ
      (y.ofLp - AugmentedLagrangian.clampBox l u x.ofLp) ≤ 0
  rw [show x.ofLp - AugmentedLagrangian.clampBox l u x.ofLp =
      -(AugmentedLagrangian.clampBox l u x.ofLp - x.ofLp) by ext i; simp, neg_dotProduct]
  linarith

/-- **Eq. (28)**: for `m = 0` and finite bounds `l ≤ u`,
`Optimization.metricProj Ω x = WithLp.toLp 2 (AugmentedLagrangian.clampBox l u x.ofLp)`. -/
theorem metricProj_linearPolyhedron_finZero_eq_clampBox {n : ℕ} (A : Matrix (Fin 0) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin 0)) {l u : Fin n → ℝ} (hlu : ∀ i, l i ≤ u i)
    (x : EuclideanSpace ℝ (Fin n)) :
    Optimization.metricProj
        (linearPolyhedron A b (fun i ↦ (l i : EReal)) (fun i ↦ (u i : EReal))) x =
      WithLp.toLp 2 (AugmentedLagrangian.clampBox l u x.ofLp) := by
  rw [linearPolyhedron_finZero_eq_euclideanBox, metricProj_euclideanBox_eq_clampBox hlu]

end BoundConstrainedProjection

/-! ### 5. Algorithm 1 (`algo:traulls`) Outer Loop Specification -/

section OuterLoop

/-- Parameter bundle for Algorithm 1. -/
structure OuterALParams where
  /-- Initial penalty parameter `μ_0`. -/
  mu0 : ℝ
  /-- Penalty growth factor `τ > 1`. -/
  tau : ℝ
  /-- Base optimality tolerance constant `ω`. -/
  omega : ℝ
  /-- Base feasibility tolerance constant `η`. -/
  eta : ℝ
  /-- Initial optimality decay exponent `κ_ω`. -/
  kappaOmega : ℝ
  /-- Initial feasibility decay exponent `κ_η`. -/
  kappaEta : ℝ
  /-- Successive optimality tightening exponent `β_ω`. -/
  betaOmega : ℝ
  /-- Successive feasibility tightening exponent `β_η`. -/
  betaEta : ℝ
  /-- Target optimality stopping tolerance `ω_*`. -/
  omegaStar : ℝ
  /-- Target feasibility stopping tolerance `η_*`. -/
  etaStar : ℝ
  mu0_pos : 0 < mu0
  one_lt_tau : 1 < tau
  omega_pos : 0 < omega
  eta_pos : 0 < eta
  kappaOmega_pos : 0 < kappaOmega
  kappaEta_pos : 0 < kappaEta
  betaOmega_pos : 0 < betaOmega
  betaEta_pos : 0 < betaEta
  omegaStar_pos : 0 < omegaStar
  etaStar_pos : 0 < etaStar

/-- Concrete default parameters from Section 4 (`sec:numerical_experiments`). -/
noncomputable def traullsDefaultParams : OuterALParams :=
  { mu0 := 10, tau := 100, omega := 1, eta := 1, kappaOmega := 1, kappaEta := 1 / 10,
    betaOmega := 1, betaEta := 9 / 10, omegaStar := (10 : ℝ) ^ (-5 : ℤ),
    etaStar := (10 : ℝ) ^ (-6 : ℤ), mu0_pos := by norm_num, one_lt_tau := by norm_num,
    omega_pos := by norm_num, eta_pos := by norm_num, kappaOmega_pos := by norm_num,
    kappaEta_pos := by norm_num, betaOmega_pos := by norm_num, betaEta_pos := by norm_num,
    omegaStar_pos := by positivity, etaStar_pos := by positivity }

/-- Outer iteration trace `(x_K^s, x_K, λ_K, μ_K, ω_K, η_K)` generated by Algorithm 1. -/
structure OuterALTrace {n nR nC m : ℕ} (P : CNLSProblem n nR nC m)
    (params : OuterALParams) where
  /-- Outer starting iterates `x_K^s`. -/
  xStartSeq : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Outer accepted subproblem solutions `x_K`. -/
  xSeq : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Outer Lagrange multiplier estimates `λ_K`. -/
  lamSeq : ℕ → EuclideanSpace ℝ (Fin nC)
  /-- Outer penalty parameters `μ_K`. -/
  muSeq : ℕ → ℝ
  /-- Outer optimality tolerances `ω_K`. -/
  omegaSeq : ℕ → ℝ
  /-- Outer feasibility tolerances `η_K`. -/
  etaSeq : ℕ → ℝ
  xStartSeq_zero_mem : xStartSeq 0 ∈ linearPolyhedron P.A P.b P.l P.u
  muSeq_zero : muSeq 0 = params.mu0
  omegaSeq_zero : omegaSeq 0 = params.omega * params.mu0 ^ (-params.kappaOmega)
  etaSeq_zero : etaSeq 0 = params.eta * params.mu0 ^ (-params.kappaEta)
  xSeq_mem : ∀ K : ℕ, xSeq K ∈ linearPolyhedron P.A P.b P.l P.u
  criticality_test : ∀ K : ℕ,
    ‖Optimization.metricProj (linearPolyhedron P.A P.b P.l P.u)
        (xSeq K - gradient (fun z ↦ augLagrangian P.r P.c z (lamSeq K) (muSeq K))
          (xSeq K)) - xSeq K‖ ≤ omegaSeq K
  xStartSeq_succ : ∀ K : ℕ,
    xStartSeq (K + 1) = if ‖P.c (xSeq K)‖ ≤ etaSeq K then xSeq K else xStartSeq K
  lamSeq_succ : ∀ K : ℕ, lamSeq (K + 1) =
    if ‖P.c (xSeq K)‖ ≤ etaSeq K then firstOrderMult P.c (xSeq K) (lamSeq K) (muSeq K)
    else lamSeq K
  muSeq_succ : ∀ K : ℕ,
    muSeq (K + 1) = if ‖P.c (xSeq K)‖ ≤ etaSeq K then muSeq K else params.tau * muSeq K
  omegaSeq_succ : ∀ K : ℕ, omegaSeq (K + 1) =
    if ‖P.c (xSeq K)‖ ≤ etaSeq K then omegaSeq K * (muSeq (K + 1)) ^ (-params.betaOmega)
    else params.omega * (muSeq (K + 1)) ^ (-params.kappaOmega)
  etaSeq_succ : ∀ K : ℕ, etaSeq (K + 1) =
    if ‖P.c (xSeq K)‖ ≤ etaSeq K then etaSeq K * (muSeq (K + 1)) ^ (-params.betaEta)
    else params.eta * (muSeq (K + 1)) ^ (-params.kappaEta)

namespace OuterALTrace
section Properties
variable {n nR nC m : ℕ} {P : CNLSProblem n nR nC m} {params : OuterALParams}
  (tr : OuterALTrace P params)

/-- Stopping condition of Algorithm 1 at outer iteration `K`. -/
def isStoppingIterate (K : ℕ) : Prop :=
  ‖Optimization.metricProj (linearPolyhedron P.A P.b P.l P.u)
      (tr.xSeq K - gradient (fun z ↦ augLagrangian P.r P.c z (tr.lamSeq K) (tr.muSeq K))
        (tr.xSeq K)) - tr.xSeq K‖ ≤ params.omegaStar ∧ ‖P.c (tr.xSeq K)‖ ≤ params.etaStar

@[simp] lemma isStoppingIterate_iff (K : ℕ) : tr.isStoppingIterate K ↔
    ‖Optimization.metricProj (linearPolyhedron P.A P.b P.l P.u)
        (tr.xSeq K - gradient (fun z ↦ augLagrangian P.r P.c z (tr.lamSeq K) (tr.muSeq K))
          (tr.xSeq K)) - tr.xSeq K‖ ≤ params.omegaStar ∧ ‖P.c (tr.xSeq K)‖ ≤ params.etaStar :=
  Iff.rfl

lemma xStartSeq_mem (K : ℕ) : tr.xStartSeq K ∈ linearPolyhedron P.A P.b P.l P.u :=
  Nat.rec tr.xStartSeq_zero_mem
    (fun K ih ↦ by rw [tr.xStartSeq_succ K]; split_ifs <;> [exact tr.xSeq_mem K; exact ih]) K

lemma muSeq_pos (K : ℕ) : 0 < tr.muSeq K :=
  Nat.rec (tr.muSeq_zero ▸ params.mu0_pos) (fun K ih ↦ by
    rw [tr.muSeq_succ K]; split_ifs <;>
      [exact ih; exact mul_pos (lt_trans zero_lt_one params.one_lt_tau) ih]) K

lemma omegaSeq_pos (K : ℕ) : 0 < tr.omegaSeq K :=
  Nat.rec (by rw [tr.omegaSeq_zero]; positivity [params.omega_pos, params.mu0_pos]) (fun K ih ↦ by
    rw [tr.omegaSeq_succ K]; split_ifs <;>
      [exact mul_pos ih (Real.rpow_pos_of_pos (tr.muSeq_pos (K + 1)) _);
       exact mul_pos params.omega_pos (Real.rpow_pos_of_pos (tr.muSeq_pos (K + 1)) _)]) K

lemma etaSeq_pos (K : ℕ) : 0 < tr.etaSeq K :=
  Nat.rec (by rw [tr.etaSeq_zero]; positivity [params.eta_pos, params.mu0_pos]) (fun K ih ↦ by
    rw [tr.etaSeq_succ K]; split_ifs <;>
      [exact mul_pos ih (Real.rpow_pos_of_pos (tr.muSeq_pos (K + 1)) _);
       exact mul_pos params.eta_pos (Real.rpow_pos_of_pos (tr.muSeq_pos (K + 1)) _)]) K

lemma muSeq_le_succ (K : ℕ) : tr.muSeq K ≤ tr.muSeq (K + 1) := by
  rw [tr.muSeq_succ K]; split_ifs <;>
    [exact le_rfl; exact le_mul_of_one_le_left (tr.muSeq_pos K).le params.one_lt_tau.le]

theorem monotone_muSeq : Monotone tr.muSeq := monotone_nat_of_le_succ tr.muSeq_le_succ

end Properties
end OuterALTrace

/-- Non-vacuity witness: `OuterALTrace` is inhabited for `traullsDefaultParams`. -/
theorem exists_outerALTrace_witness :
    ∃ (P : CNLSProblem 1 1 1 0), Nonempty (OuterALTrace P traullsDefaultParams) := by
  let p := traullsDefaultParams
  let P : CNLSProblem 1 1 1 0 :=
    { r := fun _ ↦ 0, c := fun _ ↦ 0, A := 0, b := 0, l := fun _ ↦ 0, u := fun _ ↦ 0 }
  have hm : (0 : EuclideanSpace ℝ (Fin 1)) ∈ linearPolyhedron P.A P.b P.l P.u :=
    ⟨funext fun i ↦ i.elim0, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
  have hg : ∀ (l : EuclideanSpace ℝ (Fin 1)) (μ : ℝ),
      gradient (fun z ↦ augLagrangian P.r P.c z l μ) 0 = 0 := fun l μ ↦ by
    rw [show (fun z ↦ augLagrangian P.r P.c z l μ) = fun _ ↦ (0 : ℝ) from
      funext fun _ ↦ by simp [P]]
    exact gradient_fun_const 0 0
  let seq (a e₁ e₂ : ℝ) : ℕ → ℝ := Nat.rec (a * p.mu0 ^ e₁) (fun _ w ↦ w * p.mu0 ^ e₂)
  have hnn : ∀ {a : ℝ} (e₁ e₂ : ℝ), 0 ≤ a → ∀ K, 0 ≤ seq a e₁ e₂ K := fun e₁ e₂ ha K ↦
    Nat.rec (mul_nonneg ha (Real.rpow_nonneg p.mu0_pos.le _))
      (fun _ ih ↦ mul_nonneg ih (Real.rpow_nonneg p.mu0_pos.le _)) K
  let ωS := seq p.omega (-p.kappaOmega) (-p.betaOmega)
  let ηS := seq p.eta (-p.kappaEta) (-p.betaEta)
  have hη : ∀ K, 0 ≤ ηS K := hnn _ _ p.eta_pos.le
  refine ⟨P, ⟨{
    xStartSeq := fun _ ↦ 0, xSeq := fun _ ↦ 0, lamSeq := fun _ ↦ 0,
    muSeq := fun _ ↦ p.mu0, omegaSeq := ωS, etaSeq := ηS,
    xStartSeq_zero_mem := hm, muSeq_zero := rfl, omegaSeq_zero := rfl, etaSeq_zero := rfl,
    xSeq_mem := fun _ ↦ hm,
    criticality_test := fun K ↦ by
      simp only [hg, sub_zero, Optimization.metricProj_eq_self hm, norm_zero]
      exact hnn _ _ p.omega_pos.le K,
    xStartSeq_succ := fun K ↦ by simp [P, hη K], lamSeq_succ := fun K ↦ by simp [P, hη K],
    muSeq_succ := fun K ↦ by simp [P, hη K], omegaSeq_succ := fun K ↦ by simp [P, hη K, ωS, seq, p],
    etaSeq_succ := fun K ↦ by simp [P, hη K, ηS, seq, p] }⟩⟩

end OuterLoop

end Papers.arxiv_2607_11239
