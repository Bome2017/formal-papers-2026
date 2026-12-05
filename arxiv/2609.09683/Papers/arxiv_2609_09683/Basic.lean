module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Smee, Fred Roosta, "Primal-Dual
   Inexact Newton-MR for Nonconvex Optimization with Equality Constraints", arXiv:2609.09683,
   https://arxiv.org/abs/2609.09683v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ProjectedConjugateResidual
public import PaperLib.Optimization.NonlinearProgramming.NullSpaceProjection
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.NonlinearProgramming.MeritFunction
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Primal-Dual Inexact Newton-MR: Basic Building Blocks and Regularity Framework

Formalization of the foundational definitions and lemmas for the primal-dual inexact Newton-MR
framework for equality-constrained nonlinear optimization
$$\min_{x \in \mathbb{R}^d} f(x) \quad \text{s.t.} \quad c(x) = 0$$
from Oscar Smee and Fred Roosta, *Primal-Dual Inexact Newton-MR for Nonconvex Optimization with
Equality Constraints* (`arXiv:2609.09683v1`), covering Sections 1–2, §3.1–§3.2, and Appendix A.

## Main declarations

- **Problem setup, Lagrangian, Jacobian & Hessians**: `lagrangian`, `jacobian`, `lagrangianGrad`,
  `lagrangianHessian`, `IsEpsKKTStationary`, together with bridges `toEuclideanLin_jacobian`,
  `jacobian_transpose_mulVec`, `gradient_lagrangian_eq_lagrangianGrad`,
  `lagrangianHessian_isSymm`, `lagrangianHessian_eq_add`.
- **KKT system, regularity, SQP equivalence & decoupling**: `IsKKTSol`, `IsKKTRegular`,
  `existsUnique_isKKTSol`, `sqpQuadObj`, `isUniqueSQPMinimizer`,
  `one_sub_pinv_mul_eq_kerProjector`, `one_sub_transpose_mul_pinv_transpose_eq_kerProjector`,
  `kktLeastSquares_dual_eliminated`, `kktLeastSquares_min_dual`,
  `krylovSubspace_proj_mul_eq_map`, `norm_reducedResidual_eq_norm_proj`,
  `exists_orth_basis_matrix_ker`.
- **Projected Conjugate Residual descent & curvature properties**:
  `projectedCR_sol_descent_and_norm`, `projectedCR_lpc_descent_and_norm`.
- **Merit function, descent lemma & Armijo line search**: `l2Merit`, `meritDirUpper`,
  `l2Merit_add_smul_le`, `l2Merit_hasDerivWithinAt_and_le`, `IsArmijoMeritStep`,
  `directMeritTrial`, `updateMeritParam`.
- **Termination equivalence & regularity assumptions**: `IsDirectTerminated`,
  `norm_kerProjector_grad_le_iff_exists_lagrangianGrad_le`, `IsJacobianRegularOn`,
  `IsBasicRegularity`, `norm_lagrangianHessian_le`, `norm_leastSquaresMultiplier_le`,
  `exists_intended_domain_regularity_witness`.

## Source correspondence

- Section 1:
  `lagrangian`, `jacobian`, `lagrangianGrad`, `lagrangianHessian`, `IsEpsKKTStationary`,
  `IsKKTSol`, `IsKKTRegular`, `existsUnique_isKKTSol`, `isUniqueSQPMinimizer`.
- Section 2.1: `one_sub_pinv_mul_eq_kerProjector`,
  `kktLeastSquares_dual_eliminated`, `kktLeastSquares_min_dual`,
  `krylovSubspace_proj_mul_eq_map`, `norm_reducedResidual_eq_norm_proj`.
- Section 2.2 (Lemma 1):
  `projectedCR_sol_descent_and_norm`, `projectedCR_lpc_descent_and_norm`.
- Section 2.3 and Appendix A (Lemma 2): `l2Merit`, `meritDirUpper`, `l2Merit_add_smul_le`,
  `l2Merit_hasDerivWithinAt_and_le`, `IsArmijoMeritStep`, `directMeritTrial`, `updateMeritParam`.
- Section 3.1 (Lemma 3): `IsDirectTerminated`,
  `norm_kerProjector_grad_le_iff_exists_lagrangianGrad_le`.
- Section 3.2: `IsJacobianRegularOn`, `IsBasicRegularity`,
  `norm_lagrangianHessian_le`, `norm_leastSquaresMultiplier_le`,
  `exists_intended_domain_regularity_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Metric Set
open scoped BigOperators Gradient InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2609_09683

/-! ### 1. Problem Setup, Lagrangian, Jacobian, and Hessians -/

section ProblemSetup

variable {d c_dim : ℕ}

private lemma sum_ofLp_smul_single_euclid (v : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin d, v.ofLp j • EuclideanSpace.single j (1 : ℝ) = v := by
  ext j; simp [Pi.single_apply]

private lemma proj_comp_differentiableAt
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)}
    {x : EuclideanSpace ℝ (Fin d)} (hc : DifferentiableAt ℝ c x) (i : Fin c_dim) :
    DifferentiableAt ℝ (fun y ↦ (c y).ofLp i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin c_dim) i).differentiableAt.comp x hc

private lemma contDiffAt_proj_comp {n : WithTop ℕ∞}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)}
    {x : EuclideanSpace ℝ (Fin d)} (hc : ContDiffAt ℝ n c x) (i : Fin c_dim) :
    ContDiffAt ℝ n (fun y ↦ (c y).ofLp i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin c_dim) i).contDiff.contDiffAt.comp x hc

private lemma ofLp_gradient_eq_fderiv_single {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (j : Fin d) :
    (∇ φ x).ofLp j = fderiv ℝ φ x (EuclideanSpace.single j 1) := by
  have h1 : (∇ φ x).ofLp j = ⟪∇ φ x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    simp [EuclideanSpace.single]
  rw [h1]
  change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ φ x)))
    (EuclideanSpace.single j 1) = _
  simp

/-- The Lagrangian $\mathcal{L}(x, \lambda) = f(x) + \langle \lambda, c(x) \rangle$. -/
noncomputable def lagrangian (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x : EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin c_dim)) : ℝ := f x + ⟪lam, c x⟫_ℝ

/-- Definitional unfolding of `lagrangian`. -/
theorem lagrangian_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) :
    lagrangian f c = fun x lam ↦ f x + ⟪lam, c x⟫_ℝ := rfl

/-- Evaluation formula for `lagrangian`. -/
@[simp, grind =] theorem lagrangian_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x : EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin c_dim)) :
    lagrangian f c x lam = f x + ⟪lam, c x⟫_ℝ := rfl

/-- Coordinate expression `lagrangian f c x lam = f x + ∑ i, lam.ofLp i * (c x).ofLp i`. -/
theorem lagrangian_eq_add_sum (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x : EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin c_dim)) :
    lagrangian f c x lam = f x + ∑ i : Fin c_dim, lam.ofLp i * (c x).ofLp i := by
  rw [lagrangian_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  exact congrArg (f x + ·) (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)

/-- Regularity inheritance for the Lagrangian at `x`. -/
theorem contDiffAt_lagrangian {n : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)} {x : EuclideanSpace ℝ (Fin d)}
    (lam : EuclideanSpace ℝ (Fin c_dim)) (hf : ContDiffAt ℝ n f x) (hc : ContDiffAt ℝ n c x) :
    ContDiffAt ℝ n (fun y ↦ lagrangian f c y lam) x :=
  hf.add (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin c_dim)) lam).contDiff.contDiffAt).comp
    x hc)

/-- The constraint Jacobian matrix $J(x) \in \mathbb{R}^{c \times d}$ with entries
$\partial_{x_j} c_i(x)$. -/
noncomputable def jacobian (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin c_dim) (Fin d) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ (c y).ofLp i) x (EuclideanSpace.single j 1)

/-- Definitional unfolding of `jacobian`. -/
theorem jacobian_def (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x : EuclideanSpace ℝ (Fin d)) : jacobian c x = Matrix.of fun i j ↦
      fderiv ℝ (fun y ↦ (c y).ofLp i) x (EuclideanSpace.single j 1) := rfl

/-- Entrywise formula for `jacobian`. -/
@[simp, grind =] theorem jacobian_apply
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin c_dim) (j : Fin d) :
    jacobian c x i j = fderiv ℝ (fun y ↦ (c y).ofLp i) x (EuclideanSpace.single j 1) := rfl

/-- When `c` is differentiable at `x`, `(jacobian c x).toEuclideanLin v = fderiv ℝ c x v`. -/
theorem toEuclideanLin_jacobian {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)}
    {x : EuclideanSpace ℝ (Fin d)} (hc : DifferentiableAt ℝ c x) (v : EuclideanSpace ℝ (Fin d)) :
    (jacobian c x).toEuclideanLin v = fderiv ℝ c x v := by
  apply WithLp.ofLp_injective 2; ext i
  change ∑ j : Fin d, jacobian c x i j * v.ofLp j = (fderiv ℝ c x v).ofLp i
  have hf_eq : fderiv ℝ (fun y ↦ (c y).ofLp i) x =
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin c_dim) i).comp (fderiv ℝ c x) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin c_dim) i).hasFDerivAt.comp x hc.hasFDerivAt).fderiv
  calc ∑ j : Fin d, jacobian c x i j * v.ofLp j
      = ∑ j : Fin d, v.ofLp j * fderiv ℝ (fun y ↦ (c y).ofLp i) x (EuclideanSpace.single j 1) :=
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    _ = fderiv ℝ (fun y ↦ (c y).ofLp i) x (∑ j : Fin d, v.ofLp j • EuclideanSpace.single j 1) := by
        simp [map_sum, map_smul, smul_eq_mul]
    _ = fderiv ℝ (fun y ↦ (c y).ofLp i) x v := by rw [sum_ofLp_smul_single_euclid]
    _ = (fderiv ℝ c x v).ofLp i := by rw [hf_eq]; rfl

/-- When `c` is differentiable at `x`,
`(fderiv ℝ c x).toLinearMap = (jacobian c x).toEuclideanLin`. -/
theorem fderiv_eq_toEuclideanLin_jacobian
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)}
    {x : EuclideanSpace ℝ (Fin d)} (hc : DifferentiableAt ℝ c x) :
    (fderiv ℝ c x).toLinearMap = (jacobian c x).toEuclideanLin :=
  LinearMap.ext fun v ↦ (toEuclideanLin_jacobian hc v).symm

/-- Operator-norm equality `‖fderiv ℝ c y - fderiv ℝ c z‖ = ‖jacobian c y - jacobian c z‖` when
`c` is differentiable at `y` and `z`. -/
theorem norm_fderiv_sub_eq_norm_jacobian_sub
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)} {y z : EuclideanSpace ℝ (Fin d)}
    (hy : DifferentiableAt ℝ c y) (hz : DifferentiableAt ℝ c z) :
    ‖fderiv ℝ c y - fderiv ℝ c z‖ = ‖jacobian c y - jacobian c z‖ := by
  rw [Matrix.l2_opNorm_def]; congr 1
  exact ContinuousLinearMap.ext fun v ↦ by
    change (fderiv ℝ c y - fderiv ℝ c z) v = (jacobian c y - jacobian c z).toEuclideanLin v
    rw [sub_apply, ← toEuclideanLin_jacobian hy v, ← toEuclideanLin_jacobian hz v, map_sub,
      LinearMap.sub_apply]

/-- Gradient identity for the `i`-th coordinate constraint function via the transposed Jacobian. -/
theorem gradient_comp_jacobian_eq (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin c_dim) :
    ∇ (fun y ↦ (c y).ofLp i) x = (jacobian c x)ᵀ.toEuclideanLin (EuclideanSpace.single i 1) := by
  apply WithLp.ofLp_injective 2; ext j
  have h3 : ((jacobian c x)ᵀ.toEuclideanLin (EuclideanSpace.single i (1 : ℝ))).ofLp j =
      jacobian c x i j := by
    change ((jacobian c x)ᵀ *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp) j = _
    simp [mulVec, dotProduct, EuclideanSpace.single]
  rw [ofLp_gradient_eq_fderiv_single j, h3, jacobian_apply]

/-- Transpose-Jacobian multiplication decomposes as a linear combination of constraint gradients. -/
theorem jacobian_transpose_mulVec (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x : EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin c_dim)) :
    (jacobian c x)ᵀ.toEuclideanLin lam =
      ∑ i : Fin c_dim, lam.ofLp i • ∇ (fun y ↦ (c y).ofLp i) x := by
  conv_lhs => rw [← sum_ofLp_smul_single_euclid lam]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, ← gradient_comp_jacobian_eq c x i]

/-- The primal gradient of the Lagrangian
$\nabla_x \mathcal{L}(x, \lambda) = \nabla f(x) + J(x)^\top \lambda$. -/
noncomputable def lagrangianGrad (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (x : EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin c_dim)) : EuclideanSpace ℝ (Fin d) :=
  ∇ f x + (jacobian c x)ᵀ.toEuclideanLin lam

/-- Definitional unfolding of `lagrangianGrad`. -/
theorem lagrangianGrad_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (x : EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin c_dim)) :
    lagrangianGrad f c x lam = ∇ f x + (jacobian c x)ᵀ.toEuclideanLin lam := rfl

/-- Evaluation formula for `lagrangianGrad`. -/
@[simp, grind =] theorem lagrangianGrad_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (x : EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin c_dim)) :
    lagrangianGrad f c x lam = ∇ f x + (jacobian c x)ᵀ.toEuclideanLin lam := rfl

private lemma fderiv_lagrangian_eq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)} {x : EuclideanSpace ℝ (Fin d)}
    (lam : EuclideanSpace ℝ (Fin c_dim)) (hf : DifferentiableAt ℝ f x)
    (hc : DifferentiableAt ℝ c x) : fderiv ℝ (fun y ↦ lagrangian f c y lam) x =
      fderiv ℝ f x + ∑ i : Fin c_dim, lam.ofLp i • fderiv ℝ (fun y ↦ (c y).ofLp i) x := by
  have hsum : (fun y ↦ lagrangian f c y lam) =
      fun y ↦ f y + ∑ i : Fin c_dim, lam.ofLp i * (c y).ofLp i :=
    funext fun y ↦ lagrangian_eq_add_sum f c y lam
  rw [hsum]
  exact (hf.hasFDerivAt.fun_add (HasFDerivAt.fun_sum fun i _ ↦
    (proj_comp_differentiableAt hc i).hasFDerivAt.const_mul _)).fderiv

/-- Under differentiability of `f` and `c`, the gradient of `lagrangian` equals
`lagrangianGrad`. -/
theorem gradient_lagrangian_eq_lagrangianGrad {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)}
    {x : EuclideanSpace ℝ (Fin d)} (lam : EuclideanSpace ℝ (Fin c_dim))
    (hf : DifferentiableAt ℝ f x) (hc : DifferentiableAt ℝ c x) :
    ∇ (fun y ↦ lagrangian f c y lam) x = lagrangianGrad f c x lam := by
  let toDualInv := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
  change toDualInv (fderiv ℝ (fun y ↦ lagrangian f c y lam) x) =
    toDualInv (fderiv ℝ f x) + (jacobian c x)ᵀ.toEuclideanLin lam
  rw [fderiv_lagrangian_eq lam hf hc, map_add, map_sum]
  simp_rw [map_smul]; rw [jacobian_transpose_mulVec]; rfl

/-- The primal Hessian matrix of the Lagrangian $\nabla^2_{xx} \mathcal{L}(x, \lambda)$. -/
noncomputable def lagrangianHessian (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x : EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin c_dim)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Optimization.hessianMatrix (fun y ↦ lagrangian f c y lam) x

/-- Definitional unfolding of `lagrangianHessian`. -/
theorem lagrangianHessian_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x : EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin c_dim)) :
    lagrangianHessian f c x lam = Optimization.hessianMatrix (fun y ↦ lagrangian f c y lam) x :=
  rfl

/-- Entrywise formula for `lagrangianHessian`. -/
@[simp, grind =] theorem lagrangianHessian_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x : EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin c_dim)) (j k : Fin d) :
    lagrangianHessian f c x lam j k =
      Optimization.hessianMatrix (fun y ↦ lagrangian f c y lam) x j k := rfl

/-- Symmetry of `lagrangianHessian` under $C^2$ regularity at `x`. -/
theorem lagrangianHessian_isSymm {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)} {x : EuclideanSpace ℝ (Fin d)}
    (lam : EuclideanSpace ℝ (Fin c_dim)) (hf : ContDiffAt ℝ 2 f x) (hc : ContDiffAt ℝ 2 c x) :
    (lagrangianHessian f c x lam).IsSymm :=
  Optimization.hessianMatrix_isSymm (contDiffAt_lagrangian lam hf hc)

/-- Hermitian symmetry of `lagrangianHessian` under $C^2$ regularity at `x`. -/
theorem lagrangianHessian_isHermitian {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)} {x : EuclideanSpace ℝ (Fin d)}
    (lam : EuclideanSpace ℝ (Fin c_dim)) (hf : ContDiffAt ℝ 2 f x) (hc : ContDiffAt ℝ 2 c x) :
    (lagrangianHessian f c x lam).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (lagrangianHessian_isSymm lam hf hc)

/-- Decomposition of the Lagrangian Hessian as
$\nabla^2 f(x) + \sum_i \lambda_i \nabla^2 c_i(x)$ under $C^2$ regularity at `x`. -/
theorem lagrangianHessian_eq_add {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)} {x : EuclideanSpace ℝ (Fin d)}
    (lam : EuclideanSpace ℝ (Fin c_dim)) (hf : ContDiffAt ℝ 2 f x) (hc : ContDiffAt ℝ 2 c x) :
    lagrangianHessian f c x lam = Optimization.hessianMatrix f x +
      ∑ i : Fin c_dim, lam.ofLp i • Optimization.hessianMatrix (fun y ↦ (c y).ofLp i) x := by
  have heq : (fun y ↦ fderiv ℝ (fun z ↦ lagrangian f c z lam) y) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ f y + ∑ i : Fin c_dim, lam.ofLp i • fderiv ℝ (fun z ↦ (c z).ofLp i) y := by
    filter_upwards [(hf.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num),
      (hc.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)]
      with y hyf hyc using fderiv_lagrangian_eq lam hyf hyc
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hc1 : ∀ i : Fin c_dim, DifferentiableAt ℝ (fderiv ℝ (fun z ↦ (c z).ofLp i)) x := fun i ↦
    ((contDiffAt_proj_comp hc i).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfd2 : fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ lagrangian f c z lam) y) x =
      fderiv ℝ (fderiv ℝ f) x +
        ∑ i : Fin c_dim, lam.ofLp i • fderiv ℝ (fderiv ℝ (fun z ↦ (c z).ofLp i)) x := by
    rw [heq.fderiv_eq]
    exact (hf1.hasFDerivAt.fun_add
      (HasFDerivAt.fun_sum fun i _ ↦ (hc1 i).hasFDerivAt.const_smul (lam.ofLp i))).fderiv
  ext j k; rw [lagrangianHessian_apply, Optimization.hessianMatrix_apply, hfd2]
  simp [Matrix.sum_apply, Optimization.hessianMatrix_apply]

/-- The $(\varepsilon_c, \varepsilon_p)$-stationarity condition: $\|c(x)\|_2 \le \varepsilon_c$
and $\|\nabla_x \mathcal{L}(x, \lambda)\|_2 \le \varepsilon_p$. -/
def IsEpsKKTStationary (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (eps_c eps_p : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin c_dim)) : Prop :=
  ‖c x‖ ≤ eps_c ∧ ‖lagrangianGrad f c x lam‖ ≤ eps_p

/-- Definitional unfolding of `IsEpsKKTStationary`. -/
theorem isEpsKKTStationary_def (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (eps_c eps_p : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin c_dim)) : IsEpsKKTStationary c f eps_c eps_p x lam =
      (‖c x‖ ≤ eps_c ∧ ‖lagrangianGrad f c x lam‖ ≤ eps_p) := rfl

/-- Characterization of `IsEpsKKTStationary`. -/
@[simp, grind =] theorem isEpsKKTStationary_iff
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (eps_c eps_p : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin c_dim)) : IsEpsKKTStationary c f eps_c eps_p x lam ↔
      ‖c x‖ ≤ eps_c ∧ ‖lagrangianGrad f c x lam‖ ≤ eps_p := Iff.rfl

end ProblemSetup

/-! ### 2. KKT System, Regularity, SQP Equivalence, and Least-Squares Decoupling -/

section KKTAndSQP

variable {d c_dim : ℕ}

/-- Primal-dual KKT linear system $H p + J^\top q = -g_L$ and $J p = -c_x$. -/
def IsKKTSol (H : Matrix (Fin d) (Fin d) ℝ) (J : Matrix (Fin c_dim) (Fin d) ℝ)
    (gL : EuclideanSpace ℝ (Fin d)) (cx : EuclideanSpace ℝ (Fin c_dim))
    (p : EuclideanSpace ℝ (Fin d)) (q : EuclideanSpace ℝ (Fin c_dim)) : Prop :=
  H.toEuclideanLin p + Jᵀ.toEuclideanLin q = -gL ∧ J.toEuclideanLin p = -cx

/-- Definitional unfolding of `IsKKTSol`. -/
theorem isKKTSol_def (H : Matrix (Fin d) (Fin d) ℝ) (J : Matrix (Fin c_dim) (Fin d) ℝ)
    (gL p : EuclideanSpace ℝ (Fin d)) (cx q : EuclideanSpace ℝ (Fin c_dim)) :
    IsKKTSol H J gL cx p q =
      (H.toEuclideanLin p + Jᵀ.toEuclideanLin q = -gL ∧ J.toEuclideanLin p = -cx) := rfl

/-- Characterization of `IsKKTSol`. -/
@[simp, grind =] theorem isKKTSol_iff (H : Matrix (Fin d) (Fin d) ℝ)
    (J : Matrix (Fin c_dim) (Fin d) ℝ) (gL p : EuclideanSpace ℝ (Fin d))
    (cx q : EuclideanSpace ℝ (Fin c_dim)) : IsKKTSol H J gL cx p q ↔
      H.toEuclideanLin p + Jᵀ.toEuclideanLin q = -gL ∧ J.toEuclideanLin p = -cx := Iff.rfl

/-- Classical KKT regularity: $J$ has full row rank ($J^\top$ is injective) and $H$ is strictly
positive definite on $\ker(J)$. -/
def IsKKTRegular (H : Matrix (Fin d) (Fin d) ℝ) (J : Matrix (Fin c_dim) (Fin d) ℝ) : Prop :=
  Function.Injective Jᵀ.mulVec ∧
    ∀ w : EuclideanSpace ℝ (Fin d), w ≠ 0 → J.toEuclideanLin w = 0 → 0 < ⟪w, H.toEuclideanLin w⟫_ℝ

/-- Definitional unfolding of `IsKKTRegular`. -/
theorem isKKTRegular_def (H : Matrix (Fin d) (Fin d) ℝ) (J : Matrix (Fin c_dim) (Fin d) ℝ) :
    IsKKTRegular H J = (Function.Injective Jᵀ.mulVec ∧ ∀ w : EuclideanSpace ℝ (Fin d),
      w ≠ 0 → J.toEuclideanLin w = 0 → 0 < ⟪w, H.toEuclideanLin w⟫_ℝ) := rfl

/-- Characterization of `IsKKTRegular`. -/
@[simp, grind =] theorem isKKTRegular_iff (H : Matrix (Fin d) (Fin d) ℝ)
    (J : Matrix (Fin c_dim) (Fin d) ℝ) : IsKKTRegular H J ↔ Function.Injective Jᵀ.mulVec ∧
      ∀ w : EuclideanSpace ℝ (Fin d), w ≠ 0 → J.toEuclideanLin w = 0 →
        0 < ⟪w, H.toEuclideanLin w⟫_ℝ := Iff.rfl

/-- Under KKT regularity, the primal-dual KKT system admits a unique solution $(p, q)$. -/
theorem existsUnique_isKKTSol {H : Matrix (Fin d) (Fin d) ℝ} {J : Matrix (Fin c_dim) (Fin d) ℝ}
    (hreg : IsKKTRegular H J) (gL : EuclideanSpace ℝ (Fin d))
    (cx : EuclideanSpace ℝ (Fin c_dim)) :
    ∃! pq : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin c_dim),
      IsKKTSol H J gL cx pq.1 pq.2 := by
  let T : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin c_dim)) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin c_dim)) :=
    { toFun := fun pq ↦ (H.toEuclideanLin pq.1 + Jᵀ.toEuclideanLin pq.2, J.toEuclideanLin pq.1)
      map_add' := fun x y ↦ Prod.ext
        (by dsimp; rw [map_add, map_add]; abel) (by dsimp; rw [map_add])
      map_smul' := fun r x ↦ Prod.ext
        (by dsimp; rw [map_smul, map_smul, smul_add]) (by dsimp; rw [map_smul]) }
  have hT_inj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro ⟨p, q⟩ hpq
    rw [LinearMap.mem_ker] at hpq
    have h1 : H.toEuclideanLin p + Jᵀ.toEuclideanLin q = 0 := congrArg Prod.fst hpq
    have h2 : J.toEuclideanLin p = 0 := congrArg Prod.snd hpq
    have hp0 : p = 0 := by
      by_contra hne
      have hpos : 0 < ⟪p, H.toEuclideanLin p⟫_ℝ := hreg.2 p hne h2
      have hadj : Jᵀ.toEuclideanLin = LinearMap.adjoint J.toEuclideanLin := by
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          Matrix.conjTranspose_eq_transpose_of_trivial]
      have hJp : ⟪p, Jᵀ.toEuclideanLin q⟫_ℝ = 0 := by
        rw [hadj, LinearMap.adjoint_inner_right, h2, inner_zero_left]
      have hdot : ⟪p, H.toEuclideanLin p + Jᵀ.toEuclideanLin q⟫_ℝ = 0 := by
        rw [h1, inner_zero_right]
      rw [inner_add_right, hJp, add_zero] at hdot; exact hpos.ne' hdot
    have hJq : Jᵀ.toEuclideanLin q = 0 := by simpa [hp0] using h1
    exact Prod.ext hp0 (WithLp.ofLp_injective 2 (hreg.1 (by simpa using congrArg WithLp.ofLp hJq)))
  obtain ⟨pq, hpq⟩ := (LinearMap.injective_iff_surjective.mp hT_inj) (-gL, -cx)
  exact ⟨pq, ⟨congrArg Prod.fst hpq, congrArg Prod.snd hpq⟩,
    fun _ hpq' ↦ hT_inj ((Prod.ext hpq'.1 hpq'.2).trans hpq.symm)⟩

/-- The SQP quadratic model $\langle g, p \rangle + \frac{1}{2} \langle p, H p \rangle$. -/
noncomputable def sqpQuadObj (g p : EuclideanSpace ℝ (Fin d)) (H : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ⟪g, p⟫_ℝ + (1 / 2 : ℝ) * ⟪p, H.toEuclideanLin p⟫_ℝ

/-- Definitional unfolding of `sqpQuadObj`. -/
theorem sqpQuadObj_def (g p : EuclideanSpace ℝ (Fin d)) (H : Matrix (Fin d) (Fin d) ℝ) :
    sqpQuadObj g p H = ⟪g, p⟫_ℝ + (1 / 2 : ℝ) * ⟪p, H.toEuclideanLin p⟫_ℝ := rfl

/-- Evaluation formula for `sqpQuadObj`. -/
@[simp, grind =] theorem sqpQuadObj_apply (g p : EuclideanSpace ℝ (Fin d))
    (H : Matrix (Fin d) (Fin d) ℝ) :
    sqpQuadObj g p H = ⟪g, p⟫_ℝ + (1 / 2 : ℝ) * ⟪p, H.toEuclideanLin p⟫_ℝ := rfl

/-- Under Hermitian symmetry of $H$ and KKT regularity, the primal component $p$ of the KKT
solution is the unique global minimizer of the SQP quadratic subproblem subject to $J p' = -c_x$. -/
theorem isUniqueSQPMinimizer {H : Matrix (Fin d) (Fin d) ℝ} {J : Matrix (Fin c_dim) (Fin d) ℝ}
    (hH : H.IsHermitian) (hreg : IsKKTRegular H J)
    {g gL p : EuclideanSpace ℝ (Fin d)} {cx lam q : EuclideanSpace ℝ (Fin c_dim)}
    (hgL : gL = g + Jᵀ.toEuclideanLin lam) (hsol : IsKKTSol H J gL cx p q) :
    J.toEuclideanLin p = -cx ∧ (∀ p' : EuclideanSpace ℝ (Fin d), J.toEuclideanLin p' = -cx →
        sqpQuadObj g p H ≤ sqpQuadObj g p' H) ∧ (∀ p' : EuclideanSpace ℝ (Fin d),
        J.toEuclideanLin p' = -cx → p' ≠ p → sqpQuadObj g p H < sqpQuadObj g p' H) := by
  have hdiff_eq (p' : EuclideanSpace ℝ (Fin d)) (hp' : J.toEuclideanLin p' = -cx) :
      sqpQuadObj g p' H - sqpQuadObj g p H =
        (1 / 2 : ℝ) * ⟪p' - p, H.toEuclideanLin (p' - p)⟫_ℝ := by
    let w := p' - p; have hp'_eq : p' = p + w := (add_sub_cancel p p').symm
    have hpw : p + w - p = w := by abel
    have hJw : J.toEuclideanLin w = 0 := by
      rw [show w = p' - p from rfl, map_sub, hp', hsol.2, sub_self]
    have hH_symm : ⟪p, H.toEuclideanLin w⟫_ℝ = ⟪w, H.toEuclideanLin p⟫_ℝ := by
      rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hH.eq,
        real_inner_comm]
    have hstat : g + H.toEuclideanLin p = -Jᵀ.toEuclideanLin (q + lam) := by
      have h := hsol.1; rw [hgL] at h; rw [map_add]; refine eq_neg_of_add_eq_zero_left ?_
      calc (g + H.toEuclideanLin p) + (Jᵀ.toEuclideanLin q + Jᵀ.toEuclideanLin lam)
          = (H.toEuclideanLin p + Jᵀ.toEuclideanLin q) + (g + Jᵀ.toEuclideanLin lam) := by abel
        _ = 0 := by rw [h, neg_add_cancel]
    have horth : ⟪g + H.toEuclideanLin p, w⟫_ℝ = 0 := by
      have hadj : Jᵀ.toEuclideanLin = LinearMap.adjoint J.toEuclideanLin := by
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          Matrix.conjTranspose_eq_transpose_of_trivial]
      rw [hstat, inner_neg_left, hadj, LinearMap.adjoint_inner_left, hJw,
        inner_zero_right, neg_zero]
    rw [inner_add_left] at horth
    have hlin : ⟪g, w⟫_ℝ + ⟪w, H.toEuclideanLin p⟫_ℝ = 0 := by
      linarith [horth, real_inner_comm w (H.toEuclideanLin p)]
    rw [sqpQuadObj_apply, sqpQuadObj_apply, hp'_eq, inner_add_right, map_add,
      inner_add_left, inner_add_right, inner_add_right, hH_symm, hpw]; linarith
  refine ⟨hsol.2, fun p' hp' ↦ ?_, fun p' hp' hne ↦ ?_⟩
  · by_cases hpeq : p' = p
    · rw [hpeq]
    · linarith [hdiff_eq p' hp', hreg.2 (p' - p) (sub_ne_zero.mpr hpeq)
        (by rw [map_sub, hp', hsol.2, sub_self])]
  · linarith [hdiff_eq p' hp', hreg.2 (p' - p) (sub_ne_zero.mpr hne)
      (by rw [map_sub, hp', hsol.2, sub_self])]

/-- Moore–Penrose identity $I - J^+ J = P_{\ker(J)}$. -/
theorem one_sub_pinv_mul_eq_kerProjector (J : Matrix (Fin c_dim) (Fin d) ℝ) :
    1 - J.pinv * J = Optimization.kerProjector J := by
  apply Matrix.toEuclideanLin.injective; ext x : 1
  rw [Optimization.toEuclideanLin_kerProjector_apply]
  have hmem : (1 - J.pinv * J).toEuclideanLin x ∈ LinearMap.ker J.toEuclideanLin := by
    change J.toEuclideanLin ((1 - J.pinv * J).toEuclideanLin x) = 0
    have hJ : J * (1 - J.pinv * J) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self, sub_self]
    have hcomp : J.toEuclideanLin ((1 - J.pinv * J).toEuclideanLin x) =
        (J * (1 - J.pinv * J)).toEuclideanLin x := by
      apply WithLp.ofLp_injective 2; simp [Matrix.mulVec_mulVec]
    rw [hcomp, hJ, map_zero, LinearMap.zero_apply]
  have horth : ∀ w ∈ LinearMap.ker J.toEuclideanLin,
      ⟪x - (1 - J.pinv * J).toEuclideanLin x, w⟫_ℝ = 0 := fun w hw ↦ by
    have hsub : x - (1 - J.pinv * J).toEuclideanLin x = (J.pinv * J).toEuclideanLin x := by
      rw [map_sub, LinearMap.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one,
        LinearMap.id_apply]; abel
    have hadj : (J.pinv * J).toEuclideanLin = LinearMap.adjoint (J.pinv * J).toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, (Matrix.isHermitian_pinv_mul J).eq]
    have hmul : (J.pinv * J).toEuclideanLin w = J.pinv.toEuclideanLin (J.toEuclideanLin w) := by
      apply WithLp.ofLp_injective 2; simp [Matrix.mulVec_mulVec]
    rw [hsub, hadj, LinearMap.adjoint_inner_left, hmul, LinearMap.mem_ker.mp hw, map_zero,
      inner_zero_right]
  exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem horth).symm

/-- Dual Moore–Penrose identity $I - J^\top (J^\top)^+ = P_{\ker(J)}$. -/
theorem one_sub_transpose_mul_pinv_transpose_eq_kerProjector (J : Matrix (Fin c_dim) (Fin d) ℝ) :
    1 - Jᵀ * Jᵀ.pinv = Optimization.kerProjector J := by
  have h1 : Jᵀ.pinv = J.pinvᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.pinv_conjTranspose J
  have h2 : (J.pinv * J)ᵀ = J.pinv * J := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isHermitian_pinv_mul J).eq
  rw [h1, ← Matrix.transpose_mul, h2, one_sub_pinv_mul_eq_kerProjector]

/-- Dual variable elimination in the KKT least-squares objective: setting
$q^\star = -(J^\top)^+ (H p + g_L)$ collapses the first residual to the null-space projection
$\|P_{\ker(J)} (H p + g_L)\|_2^2 + \|J p + c_x\|_2^2$. -/
theorem kktLeastSquares_dual_eliminated (H : Matrix (Fin d) (Fin d) ℝ)
    (J : Matrix (Fin c_dim) (Fin d) ℝ) (gL p : EuclideanSpace ℝ (Fin d))
    (cx : EuclideanSpace ℝ (Fin c_dim)) :
    let q_star := -(Jᵀ.pinv.toEuclideanLin (H.toEuclideanLin p + gL))
    ‖H.toEuclideanLin p + Jᵀ.toEuclideanLin q_star + gL‖ ^ 2 + ‖J.toEuclideanLin p + cx‖ ^ 2 =
      ‖(Optimization.kerProjector J).toEuclideanLin (H.toEuclideanLin p + gL)‖ ^ 2 +
        ‖J.toEuclideanLin p + cx‖ ^ 2 := by
  intro q_star
  have hmul : (Jᵀ * Jᵀ.pinv).toEuclideanLin (H.toEuclideanLin p + gL) =
      Jᵀ.toEuclideanLin (Jᵀ.pinv.toEuclideanLin (H.toEuclideanLin p + gL)) := by
    apply WithLp.ofLp_injective 2; simp [Matrix.mulVec_mulVec]
  have hres : H.toEuclideanLin p + Jᵀ.toEuclideanLin q_star + gL =
      (Optimization.kerProjector J).toEuclideanLin (H.toEuclideanLin p + gL) := by
    rw [← one_sub_transpose_mul_pinv_transpose_eq_kerProjector J, map_sub, LinearMap.sub_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
    change _ = H.toEuclideanLin p + gL - (Jᵀ * Jᵀ.pinv).toEuclideanLin (H.toEuclideanLin p + gL)
    dsimp only [q_star]; rw [hmul, map_neg]; abel
  rw [hres]

/-- For every fixed primal vector $p$ and any dual vector $q$, the dual-eliminated KKT
least-squares objective lower bounds the joint KKT least-squares residual. -/
theorem kktLeastSquares_min_dual (H : Matrix (Fin d) (Fin d) ℝ) (J : Matrix (Fin c_dim) (Fin d) ℝ)
    (gL p : EuclideanSpace ℝ (Fin d)) (cx q : EuclideanSpace ℝ (Fin c_dim)) :
    ‖(Optimization.kerProjector J).toEuclideanLin (H.toEuclideanLin p + gL)‖ ^ 2 +
        ‖J.toEuclideanLin p + cx‖ ^ 2 ≤
      ‖H.toEuclideanLin p + Jᵀ.toEuclideanLin q + gL‖ ^ 2 + ‖J.toEuclideanLin p + cx‖ ^ 2 := by
  rw [← kktLeastSquares_dual_eliminated H J gL p cx]
  have hls : ‖Jᵀ.toEuclideanLin (Jᵀ.pinv.toEuclideanLin (-(H.toEuclideanLin p + gL))) -
      (-(H.toEuclideanLin p + gL))‖ ≤ ‖Jᵀ.toEuclideanLin q - (-(H.toEuclideanLin p + gL))‖ :=
    Matrix.isLeastSquaresSol_pinv Jᵀ (-(H.toEuclideanLin p + gL)) q
  rw [map_neg, sub_neg_eq_add, sub_neg_eq_add] at hls
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hls 2; rw [map_neg] at hsq
  have heq1 : H.toEuclideanLin p + Jᵀ.toEuclideanLin
      (-(Jᵀ.pinv.toEuclideanLin (H.toEuclideanLin p + gL))) + gL =
      -(Jᵀ.toEuclideanLin (Jᵀ.pinv.toEuclideanLin (H.toEuclideanLin p + gL))) +
        (H.toEuclideanLin p + gL) := by rw [map_neg]; abel
  rw [heq1, show H.toEuclideanLin p + Jᵀ.toEuclideanLin q + gL =
    Jᵀ.toEuclideanLin q + (H.toEuclideanLin p + gL) by abel]
  exact add_le_add hsq le_rfl

/-- The minimum-norm normal step $v^\star = -J^+ c_x$ lies in $\mathrm{range}(J^\top)$. -/
theorem normalComponent_pinv_mem_range_transpose (J : Matrix (Fin c_dim) (Fin d) ℝ)
    (cx : EuclideanSpace ℝ (Fin c_dim)) :
    -(J.pinv.toEuclideanLin cx) ∈ LinearMap.range Jᵀ.toEuclideanLin := by
  have hpinv : J.pinv = Jᵀ * J.pinvᵀ * J.pinv := by
    calc J.pinv = (J.pinv * J) * J.pinv := (Matrix.pinv_mul_self_mul_pinv J).symm
      _ = (J.pinv * J)ᴴ * J.pinv := by rw [(Matrix.isHermitian_pinv_mul J).eq]
      _ = Jᴴ * J.pinvᴴ * J.pinv := by rw [Matrix.conjTranspose_mul]
      _ = Jᵀ * J.pinvᵀ * J.pinv := by simp [Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨-((J.pinvᵀ * J.pinv).toEuclideanLin cx), ?_⟩
  rw [map_neg]; congr 1; apply WithLp.ofLp_injective 2
  conv_rhs => rw [hpinv]
  simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- The minimum-norm normal step $v^\star = -J^+ c_x$ solves the normal least-squares problem
$\min_v \|J v + c_x\|_2$. -/
theorem normalComponent_pinv_isLeastSquaresSol (J : Matrix (Fin c_dim) (Fin d) ℝ)
    (cx : EuclideanSpace ℝ (Fin c_dim)) :
    J.IsLeastSquaresSol (-cx) (-(J.pinv.toEuclideanLin cx)) := by
  simpa only [map_neg] using Matrix.isLeastSquaresSol_pinv J (-cx)

/-- Krylov subspace intertwining identity for $P = Z Z^\top$:
$\mathcal{K}_t(P H, P g) = Z\,\mathcal{K}_t(Z^\top H Z, Z^\top g)$. -/
theorem krylovSubspace_proj_mul_eq_map {k : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (Z : Matrix (Fin d) (Fin k) ℝ) (g : EuclideanSpace ℝ (Fin d)) (t : ℕ) : let P := Z * Zᵀ
    Module.End.krylovSubspace (P.toEuclideanLin ∘ₗ H.toEuclideanLin) (P.toEuclideanLin g) t =
      (Module.End.krylovSubspace (Zᵀ * H * Z).toEuclideanLin (Zᵀ.toEuclideanLin g) t).map
        Z.toEuclideanLin := by
  intro P
  have hpow : ∀ j : ℕ, ((P.toEuclideanLin ∘ₗ H.toEuclideanLin) ^ j) (P.toEuclideanLin g) =
      Z.toEuclideanLin (((Zᵀ * H * Z).toEuclideanLin ^ j) (Zᵀ.toEuclideanLin g)) := fun j ↦ by
    induction j with
    | zero =>
      simp only [pow_zero, one_apply_eq_self]; apply WithLp.ofLp_injective 2
      simp [P, Matrix.mulVec_mulVec]
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]
      apply WithLp.ofLp_injective 2; simp [P, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [Module.End.krylovSubspace_def, Module.End.krylovSubspace_def, Submodule.map_span]
  congr 1; ext y; simp only [Set.mem_image, Set.mem_Iio]
  exact ⟨fun ⟨j, hj, hy⟩ ↦ hy ▸ ⟨_, ⟨j, hj, rfl⟩, (hpow j).symm⟩,
    fun ⟨_, ⟨j, hj, h2⟩, hy⟩ ↦ ⟨j, hj, by rw [← hy, ← h2, hpow j]⟩⟩

/-- Equivalence of the reduced CR objective norm and the projected ambient residual norm when
$Z^\top Z = I_k$ and $P = Z Z^\top$. -/
theorem norm_reducedResidual_eq_norm_proj {k : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    {Z : Matrix (Fin d) (Fin k) ℝ} (hZ : Zᵀ * Z = 1) (g : EuclideanSpace ℝ (Fin d))
    (dbar : EuclideanSpace ℝ (Fin k)) : let P := Z * Zᵀ
    ‖(Zᵀ * H * Z).toEuclideanLin dbar + Zᵀ.toEuclideanLin g‖ =
      ‖P.toEuclideanLin (H.toEuclideanLin (Z.toEuclideanLin dbar) + g)‖ := by
  intro P
  have hvec : Z.toEuclideanLin ((Zᵀ * H * Z).toEuclideanLin dbar + Zᵀ.toEuclideanLin g) =
      P.toEuclideanLin (H.toEuclideanLin (Z.toEuclideanLin dbar) + g) := by
    apply WithLp.ofLp_injective 2; simp [P, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [← hvec]; exact (Matrix.norm_toEuclideanLin_of_orth hZ _).symm

/-- Equality between the $P$-seminorm $\sqrt{\langle v, P v \rangle}$ and $\|P v\|_2$ when
$Z^\top Z = I_k$ and $P = Z Z^\top$. -/
theorem sqrt_inner_proj_eq_norm_proj {k : ℕ} {Z : Matrix (Fin d) (Fin k) ℝ} (hZ : Zᵀ * Z = 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    let P := Z * Zᵀ; Real.sqrt ⟪v, P.toEuclideanLin v⟫_ℝ = ‖P.toEuclideanLin v‖ := by
  intro P
  have hP_inner : ⟪v, P.toEuclideanLin v⟫_ℝ = ‖P.toEuclideanLin v‖ ^ 2 := by
    have hP : P.toEuclideanLin v = Z.toEuclideanLin (Zᵀ.toEuclideanLin v) := by
      apply WithLp.ofLp_injective 2; simp [P, Matrix.mulVec_mulVec]
    rw [hP, ← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, real_inner_self_eq_norm_sq,
      Matrix.norm_toEuclideanLin_of_orth hZ]
  rw [hP_inner, Real.sqrt_sq (norm_nonneg _)]

/-- Existence of an orthonormal column basis matrix $Z \in \mathbb{R}^{d \times k}$ spanning
$\ker(J)$ ($k = \dim \ker(J)$) with $Z^\top Z = I_k$ and $Z Z^\top = P_{\ker(J)}$. -/
theorem exists_orth_basis_matrix_ker (J : Matrix (Fin c_dim) (Fin d) ℝ) :
    ∃ Z : Matrix (Fin d) (Fin (Module.finrank ℝ (LinearMap.ker J.toEuclideanLin))) ℝ,
      Zᵀ * Z = 1 ∧ Z * Zᵀ = Optimization.kerProjector J := by
  classical
  let K := LinearMap.ker J.toEuclideanLin
  let b : OrthonormalBasis (Fin (Module.finrank ℝ K)) ℝ K := stdOrthonormalBasis ℝ K
  let Z : Matrix (Fin d) (Fin (Module.finrank ℝ K)) ℝ :=
    Matrix.of fun i l ↦ (b l : EuclideanSpace ℝ (Fin d)).ofLp i
  refine ⟨Z, ?_, ?_⟩
  · ext l₁ l₂; rw [Matrix.mul_apply, Matrix.one_apply]
    have hdot : (∑ i : Fin d, Z i l₁ * Z i l₂) =
        ⟪(b l₁ : EuclideanSpace ℝ (Fin d)), (b l₂ : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    simp only [Matrix.transpose_apply, hdot]
    simpa [Submodule.coe_inner] using orthonormal_iff_ite.mp b.orthonormal l₁ l₂
  · rw [Optimization.kerProjector_eq_sum_of_orthonormalBasis J b]
    ext i j; rw [Matrix.mul_apply, Matrix.sum_apply]; exact Finset.sum_congr rfl fun l _ ↦ rfl

end KKTAndSQP

/-! ### 3. Projected Conjugate Residual Descent and Curvature Properties -/

section ProjectedCR

variable {d k : ℕ}

/-- Norm equality $\|Z^\top g\|_2 = \|P g\|_2$ when $Z^\top Z = I_k$ and $P = Z Z^\top$. -/
theorem norm_transpose_toEuclideanLin_eq_norm_proj
    {Z : Matrix (Fin d) (Fin k) ℝ} (hZ : Zᵀ * Z = 1) (g : EuclideanSpace ℝ (Fin d)) :
    ‖Zᵀ.toEuclideanLin g‖ = ‖(Z * Zᵀ).toEuclideanLin g‖ := by
  have hcomp : (Z * Zᵀ).toEuclideanLin g = Z.toEuclideanLin (Zᵀ.toEuclideanLin g) := by
    apply WithLp.ofLp_injective 2; simp [Matrix.mulVec_mulVec]
  rw [hcomp, Matrix.norm_toEuclideanLin_of_orth hZ]

/-- Projected Conjugate Residual SOL-branch guarantees with ambient LPC parameter $M = d + 1$:
second-order descent and step-length lower bound $\frac{\sigma}{\kappa^2} \|Z^\top g\|_2$. -/
theorem projectedCR_sol_descent_and_norm
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) {Z : Matrix (Fin d) (Fin k) ℝ}
    (hZ : Zᵀ * Z = 1) (g : EuclideanSpace ℝ (Fin d)) {t : ℕ} {σ κ : ℝ} (hσ : 0 < σ)
    (hκ : 0 < κ) (hHbar : ‖Zᵀ * H * Z‖ ≤ κ)
    (hlpc : ∀ i ≤ t, ((d : ℝ) + 1) * σ *
        ‖(Matrix.crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) i).r‖ ^ 2 <
      ⟪(Matrix.crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) i).r,
        (Zᵀ * H * Z).toEuclideanLin
          (Matrix.crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) i).r⟫_ℝ)
    {s : ℕ} (hs1 : 1 ≤ s) (hst : s ≤ t + 1) :
    let Hbar := Zᵀ * H * Z; let gbar := Zᵀ.toEuclideanLin g
    let ds := Z.toEuclideanLin (Matrix.crState Hbar gbar s).d
    ⟪g, ds⟫_ℝ ≤ -⟪ds, H.toEuclideanLin ds⟫_ℝ ∧ -⟪ds, H.toEuclideanLin ds⟫_ℝ ≤ -σ * ‖ds‖ ^ 2 ∧
      (σ / κ ^ 2) * ‖gbar‖ ≤ ‖ds‖ := by
  let Hbar := Zᵀ * H * Z; let gbar := Zᵀ.toEuclideanLin g
  have hcurv : ∀ i < t + 1,
      ⟪(Matrix.crState Hbar gbar i).r, Hbar.toEuclideanLin (Matrix.crState Hbar gbar i).r⟫_ℝ ≠ 0 :=
    fun i hi ↦ (lt_of_le_of_lt (by positivity) (hlpc i (Nat.lt_succ_iff.mp hi))).ne'
  have ht_le_k : t + 1 ≤ k := by
    simpa using Matrix.card_le_of_crState_inner_ne_zero
      (Matrix.isHermitian_projected hH Z) gbar hcurv
  have hk_le_d : k ≤ d := by
    have hinj : Function.Injective Z.toEuclideanLin := fun u₁ u₂ hu ↦ by
      rw [← sub_eq_zero]
      have hsub : Z.toEuclideanLin (u₁ - u₂) = 0 := by rw [map_sub, hu, sub_self]
      exact norm_eq_zero.mp (by rw [← Matrix.norm_toEuclideanLin_of_orth hZ, hsub, norm_zero])
    simpa [finrank_euclideanSpace] using LinearMap.finrank_le_finrank_of_injective hinj
  have htM : t + 1 ≤ d + 1 := ht_le_k.trans (hk_le_d.trans (Nat.le_succ d))
  have hlpc' : ∀ i ≤ t, ((d + 1 : ℕ) : ℝ) * σ *
      ‖(Matrix.crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) i).r‖ ^ 2 <
      ⟪(Matrix.crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) i).r,
        (Zᵀ * H * Z).toEuclideanLin
          (Matrix.crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) i).r⟫_ℝ :=
    fun i hi ↦ by rw [Nat.cast_add, Nat.cast_one]; exact hlpc i hi
  exact Matrix.projectedCR_sol_properties hH hZ g hσ hκ htM hHbar hlpc' hs1 hst

/-- Projected Conjugate Residual LPC-branch guarantees: negative-curvature residual descent
$\langle g, r^{(t)} \rangle = -\|r^{(t)}\|_2^2$ and step-length lower bound
$\frac{\tau}{\sqrt{\tau^2 + \kappa^2}} \|Z^\top g\|_2 \le \|r^{(t)}\|_2$. -/
theorem projectedCR_lpc_descent_and_norm
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) {Z : Matrix (Fin d) (Fin k) ℝ}
    (hZ : Zᵀ * Z = 1) (g : EuclideanSpace ℝ (Fin d)) {t : ℕ} {τ κ : ℝ} (hτ : 0 < τ)
    (hHbar : ‖Zᵀ * H * Z‖ ≤ κ)
    (hcurv : ∀ i < t, ⟪(Matrix.crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) i).r,
      (Zᵀ * H * Z).toEuclideanLin (Matrix.crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) i).r⟫_ℝ ≠ 0)
    (hfail : t = 0 ∨ τ * ‖(Zᵀ * H * Z).toEuclideanLin
          (Matrix.crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) t).d‖ ≤
        ‖(Zᵀ * H * Z).toEuclideanLin (Matrix.crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) t).r‖) :
    let Hbar := Zᵀ * H * Z; let gbar := Zᵀ.toEuclideanLin g
    let rt := Z.toEuclideanLin (Matrix.crState Hbar gbar t).r
    ⟪g, rt⟫_ℝ = -‖rt‖ ^ 2 ∧ (τ / Real.sqrt (τ ^ 2 + κ ^ 2)) * ‖gbar‖ ≤ ‖rt‖ :=
  Matrix.projectedCR_lpc_properties hH hZ g hτ hHbar hcurv hfail

/-- Projected Conjugate Residual LPC-branch corollary when prior steps certify the LPC threshold
`((d : ℝ) + 1) * σ * ‖r‖ ^ 2 < ⟪r, Hbar r⟫`. -/
theorem projectedCR_lpc_descent_and_norm_of_lpc
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) {Z : Matrix (Fin d) (Fin k) ℝ}
    (hZ : Zᵀ * Z = 1) (g : EuclideanSpace ℝ (Fin d)) {t : ℕ} {σ τ κ : ℝ} (hσ : 0 < σ)
    (hτ : 0 < τ) (hHbar : ‖Zᵀ * H * Z‖ ≤ κ)
    (hlpc_prev : ∀ i < t, ((d : ℝ) + 1) * σ *
        ‖(Matrix.crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) i).r‖ ^ 2 <
      ⟪(Matrix.crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) i).r,
        (Zᵀ * H * Z).toEuclideanLin (Matrix.crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) i).r⟫_ℝ)
    (hfail : t = 0 ∨ τ * ‖(Zᵀ * H * Z).toEuclideanLin
          (Matrix.crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) t).d‖ ≤
        ‖(Zᵀ * H * Z).toEuclideanLin (Matrix.crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) t).r‖) :
    let Hbar := Zᵀ * H * Z; let gbar := Zᵀ.toEuclideanLin g
    let rt := Z.toEuclideanLin (Matrix.crState Hbar gbar t).r
    ⟪g, rt⟫_ℝ = -‖rt‖ ^ 2 ∧ (τ / Real.sqrt (τ ^ 2 + κ ^ 2)) * ‖gbar‖ ≤ ‖rt‖ :=
  projectedCR_lpc_descent_and_norm hH hZ g hτ hHbar
    (fun i hi ↦ (lt_of_le_of_lt (by positivity) (hlpc_prev i hi)).ne') hfail

end ProjectedCR

/-! ### 4. $\ell_2$ Merit Function, Descent Lemma, and Line Search -/

section MeritAndLineSearch

variable {d c_dim : ℕ}

/-- The $\ell_2$-penalty merit function $\phi(x; \pi) = f(x) + \pi \|c(x)\|_2$. -/
noncomputable def l2Merit (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (pi : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := f x + pi * ‖c x‖

/-- Definitional unfolding of `l2Merit`. -/
theorem l2Merit_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (pi : ℝ) :
    l2Merit f c pi = fun x ↦ f x + pi * ‖c x‖ := rfl

/-- Evaluation formula for `l2Merit`. -/
@[simp, grind =] theorem l2Merit_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (pi : ℝ) (x : EuclideanSpace ℝ (Fin d)) : l2Merit f c pi x = f x + pi * ‖c x‖ := rfl

/-- The directional-derivative upper bound model
$\bar{D}(x, p; \pi) = \langle \nabla f(x), p \rangle + \pi (\|c(x) + J(x) p\|_2 - \|c(x)\|_2)$. -/
noncomputable def meritDirUpper (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x p : EuclideanSpace ℝ (Fin d)) (pi : ℝ) : ℝ :=
  ⟪∇ f x, p⟫_ℝ + pi * (‖c x + (jacobian c x).toEuclideanLin p‖ - ‖c x‖)

/-- Definitional unfolding of `meritDirUpper`. -/
theorem meritDirUpper_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x p : EuclideanSpace ℝ (Fin d)) (pi : ℝ) : meritDirUpper f c x p pi =
      ⟪∇ f x, p⟫_ℝ + pi * (‖c x + (jacobian c x).toEuclideanLin p‖ - ‖c x‖) := rfl

/-- Evaluation formula for `meritDirUpper`. -/
@[simp, grind =] theorem meritDirUpper_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x p : EuclideanSpace ℝ (Fin d)) (pi : ℝ) : meritDirUpper f c x p pi =
      ⟪∇ f x, p⟫_ℝ + pi * (‖c x + (jacobian c x).toEuclideanLin p‖ - ‖c x‖) := rfl

/-- Quadratic merit upper bound for $\alpha \in [0, 1]$ under Lipschitz smoothness of
$\nabla f$ and $J$ along the step segment:
$\phi(x + \alpha p; \pi) \le \phi(x; \pi) + \alpha \bar{D}(x, p; \pi) +
\frac{\alpha^2 (\pi L_c + L_f)}{2} \|p\|_2^2$. -/
theorem l2Merit_add_smul_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)}
    {S : Set (EuclideanSpace ℝ (Fin d))} {x p : EuclideanSpace ℝ (Fin d)}
    {L_f L_c pi alpha : ℝ} (hpi : 0 ≤ pi) (hα0 : 0 ≤ alpha) (hα1 : alpha ≤ 1)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) alpha, x + t • p ∈ S)
    (hdiff_f : ∀ z ∈ S, DifferentiableAt ℝ f z) (hdiff_c : ∀ z ∈ S, DifferentiableAt ℝ c z)
    (hlip_f : ∀ y ∈ S, ∀ z ∈ S, ‖∇ f y - ∇ f z‖ ≤ L_f * ‖y - z‖)
    (hlip_c : ∀ y ∈ S, ∀ z ∈ S, ‖jacobian c y - jacobian c z‖ ≤ L_c * ‖y - z‖) :
    l2Merit f c pi (x + alpha • p) ≤ l2Merit f c pi x + alpha * meritDirUpper f c x p pi +
      (alpha ^ 2 * (pi * L_c + L_f) / 2) * ‖p‖ ^ 2 := by
  have hxS : x ∈ S := by simpa using hseg 0 (left_mem_Icc.mpr hα0)
  have hf_bound :=
    Optimization.descent_lemma_of_gradient_lipschitzOn_segment hα0 hseg hdiff_f hlip_f
  have hc_lip : ∀ y ∈ S, ∀ z ∈ S, ‖fderiv ℝ c y - fderiv ℝ c z‖ ≤ L_c * ‖y - z‖ := fun y hy z hz ↦
    (norm_fderiv_sub_eq_norm_jacobian_sub (hdiff_c y hy) (hdiff_c z hz)).trans_le
      (hlip_c y hy z hz)
  have hc_rem :=
    Optimization.norm_sub_fderiv_le_of_fderiv_lipschitzOn_segment hα0 hseg hdiff_c hc_lip
  rw [← toEuclideanLin_jacobian (hdiff_c x hxS) p] at hc_rem
  have hc_tri : ‖c (x + alpha • p)‖ - ‖c x + alpha • (jacobian c x).toEuclideanLin p‖ ≤
      (L_c / 2) * alpha ^ 2 * ‖p‖ ^ 2 := by
    have hsub :=
      norm_sub_norm_le (c (x + alpha • p)) (c x + alpha • (jacobian c x).toEuclideanLin p)
    rw [show c (x + alpha • p) - (c x + alpha • (jacobian c x).toEuclideanLin p) =
      c (x + alpha • p) - c x - alpha • (jacobian c x).toEuclideanLin p by abel] at hsub
    exact hsub.trans hc_rem
  have hconv : ‖c x + alpha • (jacobian c x).toEuclideanLin p‖ - ‖c x‖ ≤
      alpha * (‖c x + (jacobian c x).toEuclideanLin p‖ - ‖c x‖) := by
    have hsplit : c x + alpha • (jacobian c x).toEuclideanLin p =
        (1 - alpha) • c x + alpha • (c x + (jacobian c x).toEuclideanLin p) := by
      rw [smul_add, sub_smul, one_smul]; abel
    have hle : ‖c x + alpha • (jacobian c x).toEuclideanLin p‖ ≤
        (1 - alpha) * ‖c x‖ + alpha * ‖c x + (jacobian c x).toEuclideanLin p‖ := by
      rw [hsplit]
      calc ‖(1 - alpha) • c x + alpha • (c x + (jacobian c x).toEuclideanLin p)‖
          ≤ ‖(1 - alpha) • c x‖ + ‖alpha • (c x + (jacobian c x).toEuclideanLin p)‖ :=
            norm_add_le _ _
        _ = (1 - alpha) * ‖c x‖ + alpha * ‖c x + (jacobian c x).toEuclideanLin p‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hα1),
              Real.norm_of_nonneg hα0]
    linarith
  have hpi_step := mul_le_mul_of_nonneg_left (by linarith : ‖c (x + alpha • p)‖ - ‖c x‖ ≤
    alpha * (‖c x + (jacobian c x).toEuclideanLin p‖ - ‖c x‖) + (L_c / 2) * alpha ^ 2 * ‖p‖ ^ 2) hpi
  rw [l2Merit_apply, l2Merit_apply, meritDirUpper_apply]; linarith

private lemma hasDerivAt_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x p : E) : HasDerivAt (fun α : ℝ ↦ x + α • p) p 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const p).const_add x

private lemma hasDerivWithinAt_norm_line
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)}
    {x p : EuclideanSpace ℝ (Fin d)} (hc : DifferentiableAt ℝ c x) :
    HasDerivWithinAt (fun α : ℝ ↦ ‖c (x + α • p)‖)
      (if c x = 0 then ‖(jacobian c x).toEuclideanLin p‖
       else ⟪c x, (jacobian c x).toEuclideanLin p⟫_ℝ / ‖c x‖) (Set.Ici 0) 0 := by
  have hc_at : HasFDerivAt c (fderiv ℝ c x) (x + (0 : ℝ) • p) := by simpa using hc.hasFDerivAt
  have hc_line : HasDerivAt (fun α : ℝ ↦ c (x + α • p)) ((jacobian c x).toEuclideanLin p) 0 := by
    rw [toEuclideanLin_jacobian hc p]; exact hc_at.comp_hasDerivAt 0 (hasDerivAt_add_smul x p)
  by_cases hcx : c x = 0
  · simp only [hcx, ↓reduceIte, hasDerivWithinAt_iff_tendsto_slope]
    have hdiff : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by ext t; simp [lt_iff_le_and_ne, ne_comm]
    rw [hdiff]
    have hslope : Tendsto (slope (fun α : ℝ ↦ c (x + α • p)) 0) (𝓝[>] 0)
        (𝓝 ((jacobian c x).toEuclideanLin p)) := by
      simpa only [hdiff] using hasDerivWithinAt_iff_tendsto_slope.mp
        (hc_line.hasDerivWithinAt (s := Set.Ici 0))
    refine ((continuous_norm.tendsto _).comp hslope).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [Function.comp_apply]
    rw [slope_def_module, slope_def_field, sub_zero, zero_smul, add_zero, hcx, sub_zero,
      norm_zero, sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), div_eq_inv_mul]
  · simp only [hcx, ↓reduceIte]
    have hpos : 0 < ‖c x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hcx)
    have hinner : HasDerivAt (fun α : ℝ ↦ ⟪c (x + α • p), c (x + α • p)⟫_ℝ)
        (2 * ⟪c x, (jacobian c x).toEuclideanLin p⟫_ℝ) 0 := by
      simpa [zero_smul, add_zero, real_inner_comm ((jacobian c x).toEuclideanLin p) (c x),
        two_mul] using hc_line.inner ℝ hc_line
    have hsqrt := Real.hasDerivAt_sqrt (x := ⟪c (x + (0 : ℝ) • p), c (x + (0 : ℝ) • p)⟫_ℝ)
      (by simpa [zero_smul, add_zero, real_inner_self_eq_norm_sq] using hpos.ne')
    have hcomp : HasDerivAt (fun α : ℝ ↦ ‖c (x + α • p)‖)
        ((1 / (2 * Real.sqrt ⟪c (x + (0 : ℝ) • p), c (x + (0 : ℝ) • p)⟫_ℝ)) *
          (2 * ⟪c x, (jacobian c x).toEuclideanLin p⟫_ℝ)) 0 := by
      simpa only [Function.comp_def, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using
        HasDerivAt.comp 0 hsqrt hinner
    have hderiv_val : (1 / (2 * Real.sqrt ⟪c (x + (0 : ℝ) • p), c (x + (0 : ℝ) • p)⟫_ℝ)) *
        (2 * ⟪c x, (jacobian c x).toEuclideanLin p⟫_ℝ) =
        ⟪c x, (jacobian c x).toEuclideanLin p⟫_ℝ / ‖c x‖ := by
      simp only [zero_smul, add_zero, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
      have hne : ‖c x‖ ≠ 0 := norm_ne_zero_iff.mpr hcx; field_simp [hne]
    rw [hderiv_val] at hcomp; exact hcomp.hasDerivWithinAt

/-- Exact right-hand directional derivative of $\alpha \mapsto \phi(x + \alpha p; \pi)$ at
$\alpha = 0$, together with the directional upper bound $D \le \bar{D}(x, p; \pi)$. -/
theorem l2Merit_hasDerivWithinAt_and_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)}
    {x p : EuclideanSpace ℝ (Fin d)} {pi : ℝ} (hpi : 0 ≤ pi)
    (hf : DifferentiableAt ℝ f x) (hc : DifferentiableAt ℝ c x) :
    let D := ⟪∇ f x, p⟫_ℝ + pi * (if c x = 0 then ‖(jacobian c x).toEuclideanLin p‖
      else ⟪c x, (jacobian c x).toEuclideanLin p⟫_ℝ / ‖c x‖)
    HasDerivWithinAt (fun α : ℝ ↦ l2Merit f c pi (x + α • p)) D (Set.Ici 0) 0 ∧
      D ≤ meritDirUpper f c x p pi := by
  intro D
  have hf_line : HasDerivWithinAt (fun α : ℝ ↦ f (x + α • p)) ⟪∇ f x, p⟫_ℝ (Set.Ici 0) 0 := by
    have hinner : fderiv ℝ f x p = ⟪∇ f x, p⟫_ℝ := by
      rw [hf.hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]
    have hf_at : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • p) := by simpa using hf.hasFDerivAt
    convert (hf_at.comp_hasDerivAt 0 (hasDerivAt_add_smul x p)).hasDerivWithinAt
    · rfl
    · exact hinner.symm
  have hmerit : HasDerivWithinAt (fun α : ℝ ↦ l2Merit f c pi (x + α • p)) D (Set.Ici 0) 0 :=
    hf_line.add ((hasDerivWithinAt_norm_line (p := p) hc).const_mul pi)
  have hdir_le : (if c x = 0 then ‖(jacobian c x).toEuclideanLin p‖
      else ⟪c x, (jacobian c x).toEuclideanLin p⟫_ℝ / ‖c x‖) ≤
      ‖c x + (jacobian c x).toEuclideanLin p‖ - ‖c x‖ := by
    by_cases hcx : c x = 0
    · simp [hcx]
    · simp only [hcx, ↓reduceIte]
      have hcs : ⟪c x, c x + (jacobian c x).toEuclideanLin p⟫_ℝ ≤
          ‖c x‖ * ‖c x + (jacobian c x).toEuclideanLin p‖ := real_inner_le_norm _ _
      rw [inner_add_right, real_inner_self_eq_norm_sq] at hcs
      rw [div_le_iff₀ (norm_pos_iff.mpr hcx)]; nlinarith
  rw [meritDirUpper_apply]
  exact ⟨hmerit, add_le_add_right (mul_le_mul_of_nonneg_left hdir_le hpi) _⟩

/-- Armijo line-search descent criterion on the $\ell_2$ merit function:
$\phi(x + \alpha p; \pi) \le \phi(x; \pi) + \alpha \eta \bar{D}(x, p; \pi)$. -/
def IsArmijoMeritStep (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x p : EuclideanSpace ℝ (Fin d)) (pi eta alpha : ℝ) : Prop :=
  l2Merit f c pi (x + alpha • p) ≤ l2Merit f c pi x + alpha * eta * meritDirUpper f c x p pi

/-- Definitional unfolding of `IsArmijoMeritStep`. -/
theorem isArmijoMeritStep_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x p : EuclideanSpace ℝ (Fin d)) (pi eta alpha : ℝ) :
    IsArmijoMeritStep f c x p pi eta alpha = (l2Merit f c pi (x + alpha • p) ≤
      l2Merit f c pi x + alpha * eta * meritDirUpper f c x p pi) := rfl

/-- Characterization of `IsArmijoMeritStep`. -/
@[simp, grind =] theorem isArmijoMeritStep_iff (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x p : EuclideanSpace ℝ (Fin d)) (pi eta alpha : ℝ) :
    IsArmijoMeritStep f c x p pi eta alpha ↔ l2Merit f c pi (x + alpha • p) ≤
      l2Merit f c pi x + alpha * eta * meritDirUpper f c x p pi := Iff.rfl

/-- Trial merit parameter $\pi^{\mathrm{trial}}_k$: $0$ if $c_k = 0$ and
$\frac{\langle \nabla f_k, v_k \rangle}{(1 - \rho) \|c_k\|_2}$ otherwise. -/
noncomputable def directMeritTrial (gradf v : EuclideanSpace ℝ (Fin d))
    (cx : EuclideanSpace ℝ (Fin c_dim)) (rho : ℝ) : ℝ :=
  if cx = 0 then 0 else ⟪gradf, v⟫_ℝ / ((1 - rho) * ‖cx‖)

/-- Definitional unfolding of `directMeritTrial`. -/
theorem directMeritTrial_def (gradf v : EuclideanSpace ℝ (Fin d))
    (cx : EuclideanSpace ℝ (Fin c_dim)) (rho : ℝ) : directMeritTrial gradf v cx rho =
      if cx = 0 then 0 else ⟪gradf, v⟫_ℝ / ((1 - rho) * ‖cx‖) := rfl

/-- Evaluation formula for `directMeritTrial`. -/
@[simp, grind =] theorem directMeritTrial_apply (gradf v : EuclideanSpace ℝ (Fin d))
    (cx : EuclideanSpace ℝ (Fin c_dim)) (rho : ℝ) : directMeritTrial gradf v cx rho =
      if cx = 0 then 0 else ⟪gradf, v⟫_ℝ / ((1 - rho) * ‖cx‖) := rfl

/-- When $c_x = 0$, `directMeritTrial` vanishes. -/
theorem directMeritTrial_zero (gradf v : EuclideanSpace ℝ (Fin d)) (rho : ℝ) :
    directMeritTrial gradf v (0 : EuclideanSpace ℝ (Fin c_dim)) rho = 0 := by simp

/-- Monotone merit parameter update $\pi_k = \max\{\pi^{\mathrm{trial}}_k, \pi_{k-1}\}$. -/
def updateMeritParam (pi_prev pi_trial : ℝ) : ℝ := max pi_trial pi_prev

/-- Definitional unfolding of `updateMeritParam`. -/
theorem updateMeritParam_def (pi_prev pi_trial : ℝ) :
    updateMeritParam pi_prev pi_trial = max pi_trial pi_prev := rfl

/-- Evaluation formula for `updateMeritParam`. -/
@[simp, grind =] theorem updateMeritParam_apply (pi_prev pi_trial : ℝ) :
    updateMeritParam pi_prev pi_trial = max pi_trial pi_prev := rfl

/-- The updated merit parameter is at least the previous value $\pi_{\mathrm{prev}}$. -/
theorem le_updateMeritParam_left (pi_prev pi_trial : ℝ) :
    pi_prev ≤ updateMeritParam pi_prev pi_trial := le_max_right _ _

/-- The updated merit parameter is at least the trial value $\pi_{\mathrm{trial}}$. -/
theorem le_updateMeritParam_right (pi_prev pi_trial : ℝ) :
    pi_trial ≤ updateMeritParam pi_prev pi_trial := le_max_left _ _

/-- Key merit parameter inequality: when `rho < 1`, `cx ≠ 0`, and
`pi ≥ updateMeritParam pi_prev (directMeritTrial gradf v cx rho)`, we have
`⟪gradf, v⟫_ℝ ≤ (1 - rho) * pi * ‖cx‖`. -/
theorem inner_le_one_sub_mul_norm_of_ge_directMeritTrial
    {gradf v : EuclideanSpace ℝ (Fin d)} {cx : EuclideanSpace ℝ (Fin c_dim)}
    {rho pi_prev pi : ℝ} (hrho : rho < 1) (hcx : cx ≠ 0)
    (hpi : updateMeritParam pi_prev (directMeritTrial gradf v cx rho) ≤ pi) :
    ⟪gradf, v⟫_ℝ ≤ (1 - rho) * pi * ‖cx‖ := by
  have htrial : directMeritTrial gradf v cx rho ≤ pi :=
    (le_updateMeritParam_right pi_prev _).trans hpi
  simp only [directMeritTrial_apply, hcx, ↓reduceIte] at htrial
  have hden : 0 < (1 - rho) * ‖cx‖ := mul_pos (sub_pos.mpr hrho) (norm_pos_iff.mpr hcx)
  linarith [(div_le_iff₀ hden).mp htrial]

end MeritAndLineSearch

/-! ### 5. Termination Condition Equivalence -/

section TerminationEquivalence

variable {d c_dim : ℕ}

/-- Primal termination criterion $\|c(x)\|_2 \le \varepsilon_c$ and
$\|P_{\ker(J(x))} \nabla f(x)\|_2 \le \varepsilon_p$. -/
def IsDirectTerminated (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (eps_c eps_p : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ‖c x‖ ≤ eps_c ∧ ‖(Optimization.kerProjector (jacobian c x)).toEuclideanLin (∇ f x)‖ ≤ eps_p

/-- Definitional unfolding of `IsDirectTerminated`. -/
theorem isDirectTerminated_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (eps_c eps_p : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : IsDirectTerminated f c eps_c eps_p x = (‖c x‖ ≤ eps_c ∧
      ‖(Optimization.kerProjector (jacobian c x)).toEuclideanLin (∇ f x)‖ ≤ eps_p) := rfl

/-- Characterization of `IsDirectTerminated`. -/
@[simp, grind =] theorem isDirectTerminated_iff (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (eps_c eps_p : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : IsDirectTerminated f c eps_c eps_p x ↔ ‖c x‖ ≤ eps_c ∧
      ‖(Optimization.kerProjector (jacobian c x)).toEuclideanLin (∇ f x)‖ ≤ eps_p := Iff.rfl

/-- Equivalence between projected-gradient termination $\|P_{\ker(J(x))} \nabla f(x)\|_2 \le
\varepsilon_p$ and existence of a Lagrange multiplier $\lambda^\circ$ with
$\|\nabla_x \mathcal{L}(x, \lambda^\circ)\|_2 \le \varepsilon_p$. -/
theorem norm_kerProjector_grad_le_iff_exists_lagrangianGrad_le
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x : EuclideanSpace ℝ (Fin d)) {eps_p : ℝ} :
    ‖(Optimization.kerProjector (jacobian c x)).toEuclideanLin (∇ f x)‖ ≤ eps_p ↔
      ∃ lam : EuclideanSpace ℝ (Fin c_dim), ‖lagrangianGrad f c x lam‖ ≤ eps_p := by
  let J := jacobian c x; let g := ∇ f x
  let lam_star : EuclideanSpace ℝ (Fin c_dim) := -(Jᵀ.pinv.toEuclideanLin g)
  have hproj : lagrangianGrad f c x lam_star = (Optimization.kerProjector J).toEuclideanLin g := by
    have hmul : (Jᵀ * Jᵀ.pinv).toEuclideanLin g = Jᵀ.toEuclideanLin (Jᵀ.pinv.toEuclideanLin g) := by
      apply WithLp.ofLp_injective 2; simp [Matrix.mulVec_mulVec]
    rw [lagrangianGrad_apply, ← one_sub_transpose_mul_pinv_transpose_eq_kerProjector J,
      map_sub, LinearMap.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
    dsimp only [lam_star]
    change g + Jᵀ.toEuclideanLin (-(Jᵀ.pinv.toEuclideanLin g)) = g - (Jᵀ * Jᵀ.pinv).toEuclideanLin g
    rw [hmul, map_neg, sub_eq_add_neg]
  constructor
  · intro hle; exact ⟨lam_star, hproj.symm ▸ hle⟩
  · rintro ⟨lam, hlam⟩
    have hls : ‖Jᵀ.toEuclideanLin (Jᵀ.pinv.toEuclideanLin (-g)) - (-g)‖ ≤
        ‖Jᵀ.toEuclideanLin lam - (-g)‖ := Matrix.isLeastSquaresSol_pinv Jᵀ (-g) lam
    have hmin : ‖lagrangianGrad f c x lam_star‖ ≤ ‖lagrangianGrad f c x lam‖ := by
      dsimp only [lam_star]
      rw [lagrangianGrad_apply, lagrangianGrad_apply, map_neg, add_comm g, add_comm g]
      simpa only [map_neg, sub_neg_eq_add] using hls
    exact hproj ▸ hmin.trans hlam

/-- Characterization of `IsDirectTerminated` as existence of a multiplier satisfying
`IsEpsKKTStationary`. -/
theorem isDirectTerminated_iff_exists_isEpsKKTStationary (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x : EuclideanSpace ℝ (Fin d)) {eps_c eps_p : ℝ} :
    IsDirectTerminated f c eps_c eps_p x ↔
      ∃ lam : EuclideanSpace ℝ (Fin c_dim), IsEpsKKTStationary c f eps_c eps_p x lam := by
  rw [isDirectTerminated_iff, norm_kerProjector_grad_le_iff_exists_lagrangianGrad_le f c x]
  simp only [isEpsKKTStationary_iff]
  exact ⟨fun ⟨hc, lam, hl⟩ ↦ ⟨lam, hc, hl⟩, fun ⟨lam, hc, hl⟩ ↦ ⟨hc, lam, hl⟩⟩

end TerminationEquivalence

/-! ### 6. Regularity Assumptions, Hessian Boundedness, and Joint Witness -/

section RegularityAndWitness

variable {d c_dim : ℕ}

/-- Uniform Jacobian singular-value regularity on `X`:
$0 < \sigma_J \le \sigma_{\min}(J(x)^\top)$ and $\|J(x)\|_2 \le \kappa_J$ for all $x \in X$. -/
structure IsJacobianRegularOn (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (X : Set (EuclideanSpace ℝ (Fin d))) (sigma_J kappa_J : ℝ) : Prop where
  /-- Uniform lower singular-value constant is strictly positive. -/
  sigma_pos : 0 < sigma_J
  /-- Lower singular-value bound does not exceed upper bound. -/
  sigma_le_kappa : sigma_J ≤ kappa_J
  /-- Pointwise lower singular-value and upper operator-norm bounds over `X`. -/
  bounds : ∀ x ∈ X, sigma_J ≤ (jacobian c x)ᵀ.minSingularValue ∧ ‖jacobian c x‖ ≤ kappa_J

/-- Definitional unfolding of `IsJacobianRegularOn`. -/
theorem isJacobianRegularOn_def (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (X : Set (EuclideanSpace ℝ (Fin d))) (sigma_J kappa_J : ℝ) :
    IsJacobianRegularOn c X sigma_J kappa_J ↔ 0 < sigma_J ∧ sigma_J ≤ kappa_J ∧
      ∀ x ∈ X, sigma_J ≤ (jacobian c x)ᵀ.minSingularValue ∧ ‖jacobian c x‖ ≤ kappa_J :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Characterization of `IsJacobianRegularOn`. -/
@[simp] theorem isJacobianRegularOn_iff
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (X : Set (EuclideanSpace ℝ (Fin d))) (sigma_J kappa_J : ℝ) :
    IsJacobianRegularOn c X sigma_J kappa_J ↔ 0 < sigma_J ∧ sigma_J ≤ kappa_J ∧
      ∀ x ∈ X, sigma_J ≤ (jacobian c x)ᵀ.minSingularValue ∧ ‖jacobian c x‖ ≤ kappa_J :=
  isJacobianRegularOn_def c X sigma_J kappa_J

/-- `IsJacobianRegularOn` yields two-sided Gram bounds
`HasGramBounds (jacobian c x) (sigma_J ^ 2) (kappa_J ^ 2)` at every $x \in X$. -/
theorem IsJacobianRegularOn.hasGramBounds
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)}
    {X : Set (EuclideanSpace ℝ (Fin d))} {sigma_J kappa_J : ℝ}
    (hreg : IsJacobianRegularOn c X sigma_J kappa_J) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ X) : Optimization.HasGramBounds (jacobian c x) (sigma_J ^ 2) (kappa_J ^ 2) := by
  have hσ := hreg.sigma_pos; have hκ : 0 < kappa_J := hσ.trans_le hreg.sigma_le_kappa
  obtain ⟨hmin, hmax⟩ := hreg.bounds x hx
  refine (Optimization.hasGramBounds_iff (jacobian c x) (sigma_J ^ 2) (kappa_J ^ 2)).mpr
    ⟨sq_pos_of_pos hσ, sq_pos_of_pos hκ, fun u ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin c_dim) := WithLp.toLp 2 u
  have hv_dot : u ⬝ᵥ u = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [v, dotProduct, Real.norm_eq_abs, sq]
  have hquad : u ⬝ᵥ ((jacobian c x * (jacobian c x)ᵀ) *ᵥ u) =
      ‖(jacobian c x)ᵀ.toEuclideanLin v‖ ^ 2 := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, EuclideanSpace.norm_sq_eq]
    simp [v, dotProduct, Matrix.toLpLin_apply, Real.norm_eq_abs, sq]
  rw [hv_dot, hquad]
  refine ⟨(mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hσ.le hmin 2) (sq_nonneg ‖v‖)).trans
    ((jacobian c x)ᵀ.sq_minSingularValue_mul_norm_sq_le v), ?_⟩
  have hGt : ‖(jacobian c x)ᵀ‖ ≤ kappa_J := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.l2_opNorm_conjTranspose (jacobian c x)).symm ▸ hmax
  have h1 : ‖(jacobian c x)ᵀ.toEuclideanLin v‖ ≤ kappa_J * ‖v‖ :=
    ((jacobian c x)ᵀ.l2_opNorm_mulVec v).trans (mul_le_mul_of_nonneg_right hGt (norm_nonneg v))
  simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- Under `IsJacobianRegularOn`, $J(x)^\top$ is injective at every $x \in X$. -/
theorem IsJacobianRegularOn.injective_transpose_mulVec
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)}
    {X : Set (EuclideanSpace ℝ (Fin d))} {sigma_J kappa_J : ℝ}
    (hreg : IsJacobianRegularOn c X sigma_J kappa_J) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ X) : Function.Injective (jacobian c x)ᵀ.mulVec :=
  Optimization.injective_transpose_mulVec_of_hasGramBounds (hreg.hasGramBounds hx)

/-- Basic smoothness and boundedness regularity assumptions on an open set `X`. -/
structure IsBasicRegularity (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (X : Set (EuclideanSpace ℝ (Fin d))) (L_f L_c f_low kappa_g kappa_c : ℝ) : Prop where
  /-- The region `X` is open. -/
  isOpen : IsOpen X
  /-- The objective $f$ is twice continuously differentiable on `X`. -/
  contDiffOn_obj : ContDiffOn ℝ 2 f X
  /-- The constraint map $c$ is twice continuously differentiable on `X`. -/
  contDiffOn_con : ContDiffOn ℝ 2 c X
  /-- Nonnegativity of the objective gradient Lipschitz constant $L_f$. -/
  L_f_nonneg : 0 ≤ L_f
  /-- Nonnegativity of the Jacobian Lipschitz constant $L_c$. -/
  L_c_nonneg : 0 ≤ L_c
  /-- Lipschitz continuity of $\nabla f$ on `X`. -/
  lip_grad : ∀ y ∈ X, ∀ z ∈ X, ‖∇ f y - ∇ f z‖ ≤ L_f * ‖y - z‖
  /-- Lipschitz continuity of $J$ on `X`. -/
  lip_jacobian : ∀ y ∈ X, ∀ z ∈ X, ‖jacobian c y - jacobian c z‖ ≤ L_c * ‖y - z‖
  /-- Uniform lower bound $f_{\mathrm{low}} \le f(x)$ on `X`. -/
  obj_ge : ∀ x ∈ X, f_low ≤ f x
  /-- Uniform gradient bound $\|\nabla f(x)\|_2 \le \kappa_g$ on `X`. -/
  grad_le : ∀ x ∈ X, ‖∇ f x‖ ≤ kappa_g
  /-- Uniform constraint bound $\|c(x)\|_2 \le \kappa_c$ on `X`. -/
  con_le : ∀ x ∈ X, ‖c x‖ ≤ kappa_c

/-- Definitional unfolding of `IsBasicRegularity`. -/
theorem isBasicRegularity_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (X : Set (EuclideanSpace ℝ (Fin d))) (L_f L_c f_low kappa_g kappa_c : ℝ) :
    IsBasicRegularity f c X L_f L_c f_low kappa_g kappa_c ↔
      IsOpen X ∧ ContDiffOn ℝ 2 f X ∧ ContDiffOn ℝ 2 c X ∧ 0 ≤ L_f ∧ 0 ≤ L_c ∧
        (∀ y ∈ X, ∀ z ∈ X, ‖∇ f y - ∇ f z‖ ≤ L_f * ‖y - z‖) ∧
        (∀ y ∈ X, ∀ z ∈ X, ‖jacobian c y - jacobian c z‖ ≤ L_c * ‖y - z‖) ∧
        (∀ x ∈ X, f_low ≤ f x) ∧ (∀ x ∈ X, ‖∇ f x‖ ≤ kappa_g) ∧ (∀ x ∈ X, ‖c x‖ ≤ kappa_c) :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩

/-- Characterization of `IsBasicRegularity`. -/
@[simp] theorem isBasicRegularity_iff (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (X : Set (EuclideanSpace ℝ (Fin d))) (L_f L_c f_low kappa_g kappa_c : ℝ) :
    IsBasicRegularity f c X L_f L_c f_low kappa_g kappa_c ↔
      IsOpen X ∧ ContDiffOn ℝ 2 f X ∧ ContDiffOn ℝ 2 c X ∧ 0 ≤ L_f ∧ 0 ≤ L_c ∧
        (∀ y ∈ X, ∀ z ∈ X, ‖∇ f y - ∇ f z‖ ≤ L_f * ‖y - z‖) ∧
        (∀ y ∈ X, ∀ z ∈ X, ‖jacobian c y - jacobian c z‖ ≤ L_c * ‖y - z‖) ∧
        (∀ x ∈ X, f_low ≤ f x) ∧ (∀ x ∈ X, ‖∇ f x‖ ≤ kappa_g) ∧ (∀ x ∈ X, ‖c x‖ ≤ kappa_c) :=
  isBasicRegularity_def f c X L_f L_c f_low kappa_g kappa_c

private lemma norm_fderiv_le_of_lipschitzOn_open {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} {X : Set E} {x : E}
    {L : ℝ} (hX : IsOpen X) (hx : x ∈ X) (hL : 0 ≤ L) (hG : DifferentiableAt ℝ G x)
    (hlip : ∀ y ∈ X, ∀ z ∈ X, ‖G y - G z‖ ≤ L * ‖y - z‖) : ‖fderiv ℝ G x‖ ≤ L := by
  refine ContinuousLinearMap.opNorm_le_bound _ hL fun v ↦ ?_
  by_cases hv : v = 0
  · simp [hv]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.mp hX x hx
    obtain ⟨r₂, hr₂, ho⟩ := Metric.eventually_nhds_iff.mp
      (Asymptotics.isLittleO_iff.mp hG.hasFDerivAt.isLittleO (div_pos hε hv_pos))
    let r := min r₁ r₂; have hr : 0 < r := lt_min hr₁ hr₂
    let t := r / (2 * ‖v‖); have ht_pos : 0 < t := div_pos hr (by positivity); let y := x + t • v
    have hyx : ‖y - x‖ = t * ‖v‖ := by simp [y, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hdist : dist y x < r := by
      rw [dist_eq_norm, hyx]
      calc (r / (2 * ‖v‖)) * ‖v‖ = r / 2 := by field_simp [hv_pos.ne']
        _ < r := half_lt_self hr
    have htri : ‖fderiv ℝ G x (t • v)‖ ≤ ‖G y - G x‖ + ‖G y - G x - fderiv ℝ G x (y - x)‖ := by
      simpa [y] using norm_sub_le (G y - G x) (G y - G x - fderiv ℝ G x (y - x))
    have hmul : t * ‖fderiv ℝ G x v‖ ≤ t * (L * ‖v‖ + ε) := by
      calc t * ‖fderiv ℝ G x v‖ = ‖fderiv ℝ G x (t • v)‖ := by
            rw [map_smul, norm_smul, Real.norm_of_nonneg ht_pos.le]
        _ ≤ ‖G y - G x‖ + ‖G y - G x - fderiv ℝ G x (y - x)‖ := htri
        _ ≤ L * ‖y - x‖ + (ε / ‖v‖) * ‖y - x‖ := add_le_add
            (hlip y (hball (hdist.trans_le (min_le_left _ _))) x hx)
            (ho (hdist.trans_le (min_le_right _ _)))
        _ = t * (L * ‖v‖ + ε) := by rw [hyx]; field_simp [hv_pos.ne']
    exact (mul_le_mul_iff_right₀ ht_pos).mp hmul

private lemma norm_hessianMatrix_le_of_lipschitzOn_open {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hX : IsOpen X) (hx : x ∈ X) (hL : 0 ≤ L) (hφ : ContDiffAt ℝ 2 φ x)
    (hlip : ∀ y ∈ X, ∀ z ∈ X, ‖∇ φ y - ∇ φ z‖ ≤ L * ‖y - z‖) :
    ‖Optimization.hessianMatrix φ x‖ ≤ L := by
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hgrad_diff : DifferentiableAt ℝ (∇ φ) x :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.differentiableAt).comp x hfd_diff
  have hsymm : (Optimization.hessianMatrix φ x).IsSymm := Optimization.hessianMatrix_isSymm hφ
  have hlin : (Optimization.hessianMatrix φ x).toEuclideanLin = (fderiv ℝ (∇ φ) x).toLinearMap := by
    ext v k
    change ((Optimization.hessianMatrix φ x).toEuclideanLin v).ofLp k = (fderiv ℝ (∇ φ) x v).ofLp k
    calc ((Optimization.hessianMatrix φ x).toEuclideanLin v).ofLp k
        = ∑ j : Fin d, Optimization.hessianMatrix φ x k j * v.ofLp j := by
          simp [Matrix.toLpLin_apply, mulVec, dotProduct]
      _ = ∑ j : Fin d, v.ofLp j * Optimization.hessianMatrix φ x j k :=
          Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm, hsymm.apply k j]
      _ = ∑ j : Fin d, v.ofLp j * (fderiv ℝ (∇ φ) x (EuclideanSpace.single j 1)).ofLp k :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [Optimization.hessianMatrix_eq_fderiv_gradient hfd_diff]
      _ = (fderiv ℝ (∇ φ) x (∑ j : Fin d, v.ofLp j • EuclideanSpace.single j 1)).ofLp k := by
          simp [map_sum, map_smul, smul_eq_mul]
      _ = (fderiv ℝ (∇ φ) x v).ofLp k := by rw [sum_ofLp_smul_single_euclid]
  rw [Matrix.l2_opNorm_def]
  have hclm : (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
      (Optimization.hessianMatrix φ x) = fderiv ℝ (∇ φ) x :=
    ContinuousLinearMap.ext (LinearMap.congr_fun hlin)
  rw [hclm]; exact norm_fderiv_le_of_lipschitzOn_open hX hx hL hgrad_diff hlip

/-- Uniform bound on the Lagrangian Hessian operator norm:
$\|\nabla^2_{xx} \mathcal{L}(x, \lambda)\|_2 \le L_f + \sqrt{c} B_\lambda L_c$ whenever
$\|\lambda\|_2 \le B_\lambda$. -/
theorem norm_lagrangianHessian_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)}
    {X : Set (EuclideanSpace ℝ (Fin d))} {L_f L_c f_low kappa_g kappa_c B_lam : ℝ}
    (hreg : IsBasicRegularity f c X L_f L_c f_low kappa_g kappa_c)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X)
    {lam : EuclideanSpace ℝ (Fin c_dim)} (hlam : ‖lam‖ ≤ B_lam) :
    ‖lagrangianHessian f c x lam‖ ≤
      L_f + Real.sqrt (Fintype.card (Fin c_dim)) * B_lam * L_c := by
  have hf_cd : ContDiffAt ℝ 2 f x := hreg.contDiffOn_obj.contDiffAt (hreg.isOpen.mem_nhds hx)
  have hc_cd : ContDiffAt ℝ 2 c x := hreg.contDiffOn_con.contDiffAt (hreg.isOpen.mem_nhds hx)
  rw [lagrangianHessian_eq_add lam hf_cd hc_cd]
  have hf_norm : ‖Optimization.hessianMatrix f x‖ ≤ L_f :=
    norm_hessianMatrix_le_of_lipschitzOn_open hreg.isOpen hx hreg.L_f_nonneg hf_cd hreg.lip_grad
  have hc_norm : ∀ i : Fin c_dim,
      ‖Optimization.hessianMatrix (fun y ↦ (c y).ofLp i) x‖ ≤ L_c := fun i ↦ by
    refine norm_hessianMatrix_le_of_lipschitzOn_open hreg.isOpen hx hreg.L_c_nonneg
      (contDiffAt_proj_comp hc_cd i) fun y hy z hz ↦ ?_
    rw [gradient_comp_jacobian_eq c y i, gradient_comp_jacobian_eq c z i,
      ← LinearMap.sub_apply, ← map_sub, ← Matrix.transpose_sub]
    have h1 := ((jacobian c y - jacobian c z)ᵀ).l2_opNorm_mulVec (EuclideanSpace.single i (1 : ℝ))
    have htr : ‖(jacobian c y - jacobian c z)ᵀ‖ = ‖jacobian c y - jacobian c z‖ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.l2_opNorm_conjTranspose (jacobian c y - jacobian c z)
    rw [show ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 by simp [PiLp.norm_single],
      mul_one, htr] at h1
    exact h1.trans (hreg.lip_jacobian y hy z hz)
  have hsum_lam : ∑ i : Fin c_dim, |lam.ofLp i| ≤ Real.sqrt (Fintype.card (Fin c_dim)) * B_lam := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin c_dim))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ |lam.ofLp i|)
    have hnorm_sq : ∑ i : Fin c_dim, |lam.ofLp i| ^ 2 = ‖lam‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
    simp only [one_pow, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      hnorm_sq] at hcs
    have hsq_le : (∑ i : Fin c_dim, |lam.ofLp i|) ^ 2 ≤
        (Real.sqrt (Fintype.card (Fin c_dim)) * ‖lam‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; exact hcs
    exact ((sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)).mp hsq_le).trans
      (mul_le_mul_of_nonneg_left hlam (Real.sqrt_nonneg _))
  calc ‖Optimization.hessianMatrix f x +
          ∑ i : Fin c_dim, lam.ofLp i • Optimization.hessianMatrix (fun y ↦ (c y).ofLp i) x‖
      ≤ ‖Optimization.hessianMatrix f x‖ + ∑ i : Fin c_dim,
          |lam.ofLp i| * ‖Optimization.hessianMatrix (fun y ↦ (c y).ofLp i) x‖ := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
        exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs])
    _ ≤ L_f + (∑ i : Fin c_dim, |lam.ofLp i|) * L_c := by
        rw [Finset.sum_mul]
        exact add_le_add hf_norm (Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hc_norm i) (abs_nonneg _))
    _ ≤ L_f + Real.sqrt (Fintype.card (Fin c_dim)) * B_lam * L_c := by
        gcongr; exact hreg.L_c_nonneg

/-- Norm bound on the least-squares Lagrange multiplier
$\lambda^\star(x) = -(J(x)^\top)^+ \nabla f(x)$ under Jacobian regularity and
$\|\nabla f(x)\|_2 \le \kappa_g$: $\|\lambda^\star(x)\|_2 \le \kappa_g / \sigma_J$. -/
theorem norm_leastSquaresMultiplier_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)}
    {X : Set (EuclideanSpace ℝ (Fin d))} {sigma_J kappa_J kappa_g : ℝ}
    (hreg : IsJacobianRegularOn c X sigma_J kappa_J)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) (hg : ‖∇ f x‖ ≤ kappa_g) :
    ‖-((jacobian c x)ᵀ.pinv.toEuclideanLin (∇ f x))‖ ≤ kappa_g / sigma_J := by
  let A := (jacobian c x)ᵀ; let g := ∇ f x; let w := A.pinv.toEuclideanLin g
  have hsplit := Matrix.norm_toEuclideanLin_sub_sq_eq_pinv A g 0
  have hAw_sq : ‖A.toEuclideanLin w‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    rw [map_zero, zero_sub, norm_neg, zero_sub, map_neg, norm_neg] at hsplit
    linarith [sq_nonneg ‖(1 - A * A.pinv).toEuclideanLin g‖]
  have hAw : ‖A.toEuclideanLin w‖ ≤ ‖g‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hAw_sq
  have hcoer : sigma_J * ‖w‖ ≤ ‖A.toEuclideanLin w‖ :=
    (mul_le_mul_of_nonneg_right (hreg.bounds x hx).1 (norm_nonneg w)).trans
      (A.minSingularValue_mul_norm_le w)
  rw [norm_neg]; exact (le_div_iff₀' hreg.sigma_pos).mpr (hcoer.trans (hAw.trans hg))

/-- **Joint non-degenerate intended-domain witness**: for the indefinite quadratic objective
$f(x) = \frac{1}{2}(x_0^2 - x_1^2 - x_2^2)$, nonlinear constraint map
$c(x) = (x_0 + x_2^2 / 8, x_1)$, and open unit ball $X = B(0, 1) \subset \mathbb{R}^3$,
both Jacobian regularity and basic smoothness/boundedness regularity hold simultaneously, with
uniformly bounded least-squares multipliers and Lagrangian Hessian, genuine indefiniteness of
$\nabla^2 f(0)$, and nonlinearity of $J(x)$. -/
theorem exists_intended_domain_regularity_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 3) → ℝ)
      (c : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      (X : Set (EuclideanSpace ℝ (Fin 3))),
      X = Metric.ball 0 1 ∧ IsJacobianRegularOn c X 1 2 ∧
      IsBasicRegularity f c X 1 (1 / 4) (-1 / 2) 1 2 ∧
      (∀ x ∈ X, ∀ lam : EuclideanSpace ℝ (Fin 2), ‖lam‖ ≤ 1 →
        ‖lagrangianHessian f c x lam‖ ≤ 1 + Real.sqrt 2 * (1 / 4)) ∧
      (∀ x ∈ X, ‖-((jacobian c x)ᵀ.pinv.toEuclideanLin (∇ f x))‖ ≤ 1) ∧
      ¬ (Optimization.hessianMatrix f 0).PosSemidef ∧
      jacobian c 0 ≠ jacobian c (EuclideanSpace.single 2 (1 / 2)) := by
  let p3 (k : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj k
  let f : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun x ↦ (x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2 - x.ofLp 2 ^ 2) / 2
  let c : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) := fun x ↦
    (x.ofLp 0 + x.ofLp 2 ^ 2 / 8) • EuclideanSpace.single 0 1 +
      x.ofLp 1 • EuclideanSpace.single 1 1
  let X : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
  have hf_cd : ContDiff ℝ 2 f := by
    simpa [f, p3, div_eq_mul_inv] using ((((p3 0).contDiff.pow 2).sub
      ((p3 1).contDiff.pow 2)).sub ((p3 2).contDiff.pow 2)).mul contDiff_const
  have hc_cd : ContDiff ℝ 2 c := by
    have ha : ContDiff ℝ 2 fun x : EuclideanSpace ℝ (Fin 3) ↦ p3 0 x + p3 2 x ^ 2 / 8 :=
      (p3 0).contDiff.add (((p3 2).contDiff.pow 2).mul contDiff_const)
    simpa [c, p3, div_eq_mul_inv] using
      (ha.smul contDiff_const).add ((p3 1).contDiff.smul contDiff_const)
  have hf_fderiv (x : EuclideanSpace ℝ (Fin 3)) :
      HasFDerivAt f (x.ofLp 0 • p3 0 - x.ofLp 1 • p3 1 - x.ofLp 2 • p3 2) x := by
    have hp (k : Fin 3) : HasFDerivAt (fun y ↦ p3 k y ^ 2) ((2 * p3 k x) • p3 k) x := by
      simpa using (p3 k).hasFDerivAt.pow 2
    convert (((hp 0).sub (hp 1)).sub (hp 2)).mul_const (1 / 2 : ℝ) using 1
    · ext y; simp [f, p3, div_eq_mul_inv]
    · ext v; simp [p3, smul_eq_mul]; ring
  have hgrad_f (x : EuclideanSpace ℝ (Fin 3)) :
      ∇ f x = WithLp.toLp 2 ![x.ofLp 0, -x.ofLp 1, -x.ofLp 2] := by
    apply WithLp.ofLp_injective 2; ext j
    rw [ofLp_gradient_eq_fderiv_single j, (hf_fderiv x).fderiv]; fin_cases j <;> simp [p3]
  have hc0_fderiv (x : EuclideanSpace ℝ (Fin 3)) :
      HasFDerivAt (fun y ↦ (c y).ofLp 0) (p3 0 + (x.ofLp 2 / 4) • p3 2) x := by
    have h2 : HasFDerivAt (fun y ↦ p3 2 y ^ 2) ((2 * p3 2 x) • p3 2) x := by
      simpa using (p3 2).hasFDerivAt.pow 2
    convert (p3 0).hasFDerivAt.add (h2.mul_const (1 / 8 : ℝ)) using 1
    · ext y; simp [c, p3, div_eq_mul_inv]
    · ext v; simp [p3, smul_eq_mul]; ring
  have hc1_fderiv (x : EuclideanSpace ℝ (Fin 3)) : HasFDerivAt (fun y ↦ (c y).ofLp 1) (p3 1) x := by
    convert (p3 1).hasFDerivAt using 1; ext y; simp [c, p3]
  have hjac_eq (x : EuclideanSpace ℝ (Fin 3)) :
      jacobian c x = Matrix.of ![![(1 : ℝ), 0, x.ofLp 2 / 4], ![0, 1, 0]] := by
    ext i j; rw [jacobian_apply]; fin_cases i <;> dsimp
    · rw [(hc0_fderiv x).fderiv]; fin_cases j <;> simp [p3]
    · rw [(hc1_fderiv x).fderiv]; fin_cases j <;> simp [p3]
  have hball : ∀ x ∈ X, ‖x‖ < 1 ∧ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 < 1 ∧
      |x.ofLp 2| < 1 := fun x hx ↦ by
    have hnx : ‖x‖ < 1 := by simpa [X, Metric.mem_ball, dist_zero_right] using hx
    have hsq : x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 < 1 := by
      have h1 : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1; simpa [Real.norm_eq_abs] using h1
    exact ⟨hnx, hsq, (PiLp.norm_apply_le x 2).trans_lt hnx⟩
  have hjac_reg : IsJacobianRegularOn c X 1 2 := by
    refine ⟨one_pos, by norm_num, fun x hx ↦ ?_⟩
    obtain ⟨_, _, hx2⟩ := hball x hx; constructor
    · let T := (jacobian c x)ᵀ.toEuclideanLin
      have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
        simp [finrank_euclideanSpace]
      let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) := ⟨1, by omega⟩
      let u := T.rightSingularBasis idx
      have hmin_eq : (jacobian c x)ᵀ.minSingularValue = ‖T u‖ := by
        rw [Matrix.minSingularValue_def, Fintype.card_fin]
        exact (T.norm_apply_rightSingularBasis idx).symm
      have hsq_le : ‖u‖ ^ 2 ≤ ‖T u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          Fin.sum_univ_three]
        have hT0 : (T u).ofLp 0 = u.ofLp 0 := by
          simp [T, hjac_eq x, Matrix.toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two]
        have hT1 : (T u).ofLp 1 = u.ofLp 1 := by
          simp [T, hjac_eq x, Matrix.toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs, hT0, hT1]; nlinarith [sq_nonneg ((T u).ofLp 2)]
      rw [hmin_eq, ← T.rightSingularBasis.norm_eq_one idx]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_le
    · rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
      have hsq_le : ‖(jacobian c x).toEuclideanLin v‖ ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_two, Fin.sum_univ_three]
        have hJ0 : ((jacobian c x).toEuclideanLin v).ofLp 0 =
            v.ofLp 0 + (x.ofLp 2 / 4) * v.ofLp 2 := by
          simp [hjac_eq x, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
        have hJ1 : ((jacobian c x).toEuclideanLin v).ofLp 1 = v.ofLp 1 := by
          simp [hjac_eq x, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
        have hx2_abs := abs_lt.mp hx2
        have hx2_sq : (x.ofLp 2 / 4) ^ 2 ≤ 1 := by nlinarith
        have hcross : (v.ofLp 0 + (x.ofLp 2 / 4) * v.ofLp 2) ^ 2 ≤
            2 * (v.ofLp 0 ^ 2 + (x.ofLp 2 / 4) ^ 2 * v.ofLp 2 ^ 2) := by
          nlinarith [sq_nonneg (v.ofLp 0 - (x.ofLp 2 / 4) * v.ofLp 2)]
        have hterm := mul_le_of_le_one_left (sq_nonneg (v.ofLp 2 ^ 2)) hx2_sq
        simp only [Real.norm_eq_abs, sq_abs, hJ0, hJ1]
        nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1), sq_nonneg (v.ofLp 2)]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le
  have hbasic_reg : IsBasicRegularity f c X 1 (1 / 4) (-1 / 2) 1 2 := by
    refine ⟨Metric.isOpen_ball, hf_cd.contDiffOn, hc_cd.contDiffOn, zero_le_one, by norm_num,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro y _ z _; rw [one_mul]
      refine le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_)
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
        Fin.sum_univ_three, hgrad_f y, hgrad_f z]; simp [Real.norm_eq_abs]; ring
    · intro y _ z _; rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      have hvec : ((jacobian c y - jacobian c z).toEuclideanLin v).ofLp 0 =
          ((y.ofLp 2 - z.ofLp 2) / 4) * v.ofLp 2 ∧
          ((jacobian c y - jacobian c z).toEuclideanLin v).ofLp 1 = 0 := by
        constructor <;> simp [hjac_eq y, hjac_eq z, Matrix.toLpLin_apply, dotProduct,
          Fin.sum_univ_three, sub_div]
      have hsq : ‖(jacobian c y - jacobian c z).toEuclideanLin v‖ ^ 2 ≤
          ((1 / 4 : ℝ) * ‖y - z‖ * ‖v‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs, hvec.1, hvec.2, zero_pow two_ne_zero, add_zero]
        have hyz : (y.ofLp 2 - z.ofLp 2) ^ 2 ≤ ‖y - z‖ ^ 2 := by
          have := PiLp.norm_apply_le (y - z) 2; rw [Real.norm_eq_abs] at this
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) this 2
        have hv2 : v.ofLp 2 ^ 2 ≤ ‖v‖ ^ 2 := by
          have := PiLp.norm_apply_le v 2; rw [Real.norm_eq_abs] at this
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) this 2
        have hmul := mul_le_mul hyz hv2 (sq_nonneg _) (sq_nonneg _); nlinarith
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    · intro x hx; obtain ⟨_, hsq, _⟩ := hball x hx; dsimp only [f]; linarith [sq_nonneg (x.ofLp 0)]
    · intro x hx; obtain ⟨hnx, _, _⟩ := hball x hx
      have hnorm_eq : ‖∇ f x‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
          Fin.sum_univ_three, hgrad_f x]; simp [Real.norm_eq_abs])
      exact hnorm_eq ▸ hnx.le
    · intro x hx; obtain ⟨_, hsq, hx2⟩ := hball x hx
      have hsq_le : ‖c x‖ ^ 2 ≤ 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs, show (c x).ofLp 0 = x.ofLp 0 + x.ofLp 2 ^ 2 / 8 by
          simp [c], show (c x).ofLp 1 = x.ofLp 1 by simp [c]]
        have hx2_abs := abs_lt.mp hx2; have hx2_4 : x.ofLp 2 ^ 2 < 1 := by nlinarith
        have hcross : (x.ofLp 0 + x.ofLp 2 ^ 2 / 8) ^ 2 ≤
            2 * (x.ofLp 0 ^ 2 + (x.ofLp 2 ^ 2 / 8) ^ 2) := by
          nlinarith [sq_nonneg (x.ofLp 0 - x.ofLp 2 ^ 2 / 8)]
        nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1), sq_nonneg (x.ofLp 2 ^ 2 / 8)]
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq_le
  have hnot_psd : ¬ (Optimization.hessianMatrix f 0).PosSemidef := by
    intro hpsd
    have hfd2 : DifferentiableAt ℝ (fderiv ℝ f) 0 :=
      (hf_cd.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := (p3 0).smulRight
      (EuclideanSpace.single 0 1) - (p3 1).smulRight (EuclideanSpace.single 1 1) -
      (p3 2).smulRight (EuclideanSpace.single 2 1)
    have hg_eq : ∇ f = fun y ↦ L y := by
      ext y i; rw [hgrad_f y]; fin_cases i <;> simp [L, p3, EuclideanSpace.single]
    have h11 : Optimization.hessianMatrix f 0 1 1 = -1 := by
      rw [Optimization.hessianMatrix_eq_fderiv_gradient hfd2, hg_eq, L.hasFDerivAt.fderiv]
      simp [L, p3, EuclideanSpace.single]
    have hneg := hpsd.dotProduct_mulVec_nonneg (Pi.single 1 1)
    rw [dotProduct, Finset.sum_eq_single 1 (fun i _ hi ↦ by simp [hi]) (by simp),
      mulVec, dotProduct, Finset.sum_eq_single 1 (fun j _ hj ↦ by simp [hj]) (by simp)] at hneg
    simp only [Pi.star_apply, star_trivial, Pi.single_eq_same, mul_one, h11] at hneg; linarith
  have hnonlin : jacobian c 0 ≠ jacobian c (EuclideanSpace.single 2 (1 / 2)) := by
    intro heq; have h02 := congrFun (congrFun heq 0) 2
    rw [hjac_eq 0, hjac_eq (EuclideanSpace.single 2 (1 / 2))] at h02
    simp [EuclideanSpace.single] at h02; norm_num at h02
  exact ⟨f, c, X, rfl, hjac_reg, hbasic_reg, fun x hx lam hlam ↦ by
      simpa [Fintype.card_fin] using norm_lagrangianHessian_le hbasic_reg hx hlam,
    fun x hx ↦ by simpa using norm_leastSquaresMultiplier_le hjac_reg hx (hbasic_reg.grad_le x hx),
    hnot_psd, hnonlin⟩

end RegularityAndWitness

end Papers.arxiv_2609_09683
