module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cash Cherry, Samy Wu Fung, Luis Tenorio,
   Ebru Bozdağ, "A Gauss–Newton Method with No Additional PDE Solves Beyond Gradient Evaluation
   for Large-Scale PDE-Constrained Inverse Problems", arXiv:2603.06899 (v1),
   https://arxiv.org/abs/2603.06899. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.LevenbergMarquardt.Basic
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Core Gauss–Newton and Gradient-Only Gauss–Newton Definitions and Calculus API

Formalization under standard Lean axioms of the problem formulation, standard Gauss–Newton (GN)
method, and Gradient-Only Gauss–Newton (GOGN) reformulation, Jacobian, Hessian, and quadratic
subproblem updates on finite-dimensional real Euclidean spaces `EuclideanSpace ℝ (Fin p)`,
`EuclideanSpace ℝ (Fin n)`, and `EuclideanSpace ℝ (Fin N)`.

## Main declarations

- **Empirical & least-squares objectives**: `empiricalMisfit`, `empiricalObjective`, `residual`,
  `experimentMisfit`, `dataMisfit`, `leastSquaresObjective`.
- **Forward Jacobians, gradients & gradient descent**: `forwardJacobian`,
  `toLp_forwardJacobian_mulVec`, `dotProduct_forwardJacobian_transpose_mulVec`,
  `continuous_forwardJacobian`, `continuousOn_forwardJacobian`, `hasGradientAt_experimentMisfit`,
  `gradient_experimentMisfit`, `contDiff_experimentMisfit`, `gradient_empiricalMisfit`,
  `gradient_empiricalObjective`, `gradient_dataMisfit`, `gradient_leastSquaresObjective`,
  `gdDirection`, `gdUpdate`, `inner_grad_gdDirection_lt_zero`.
- **Loewner spectral interval & quadratic subproblem**: `InSpectralInterval`,
  `inSpectralInterval_iff_quadForm`, `InSpectralInterval.isSymm`, `InSpectralInterval.posDef`,
  `InSpectralInterval.isUnit`, `InSpectralInterval.add`, `quadSubproblemObj`,
  `quadSubproblemObj_sub_neg_inv_mulVec`, `isMinOn_quadSubproblemObj_iff`,
  `existsUnique_isMinOn_quadSubproblemObj`.
- **Standard Gauss–Newton**: `gnHessian`, `gnHessian_isSymm`, `gnHessian_posDef`,
  `gnHessian_isUnit`, `gnStep`, `gnHessian_mulVec_gnStep`, `gnUpdate`,
  `isMinOn_gnQuadSubproblem_iff`, `existsUnique_isMinOn_gnQuadSubproblem`.
- **Gradient-Only Gauss–Newton (GOGN)**: `misfitSqrt`, `misfitSqrtVec`,
  `half_norm_sq_misfitSqrtVec`, `dataMisfit_eq_half_norm_sq_misfitSqrtVec`, `gognRow`,
  `gognJacobian`, `hasGradientAt_misfitSqrt`, `gradient_misfitSqrt_eq_gognRow`,
  `gradient_misfit_eq_misfitSqrt_smul`, `forwardJacobian_misfitSqrtVec_eq_gognJacobian`,
  `gognJacobian_transpose_mulVec_misfitSqrtVec`, `lsGognJacobian_transpose_mulVec_misfitSqrtVec`,
  `gognJacobian_transpose_mul_self`, `gognJacobian_gram_posSemidef`,
  `gognJacobian_gram_quadForm_le_sum_norm_sq`, `norm_gognRow_experimentMisfit_le`, `gognHessian`,
  `gognStep`, `gognUpdate`, `isMinOn_gognQuadSubproblem_iff`,
  `existsUnique_isMinOn_gognQuadSubproblem`, `lsGognJacobian`, `lsGognHessian`, `lsGognStep`,
  `lsGognUpdate`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2603.06899v1`, §§1–3.3):
`\label{eq:emp-min}` and `\label{eq:objective}` (`empiricalMisfit`–`leastSquaresObjective`);
`\label{eq:gradient}` and `\label{eq:gd_update}` (`forwardJacobian`–`gdUpdate`);
`\label{eq:H-GN}`, `\label{eq:gn_update_explicit}`
(`gnHessian`–`existsUnique_isMinOn_gnQuadSubproblem`);
`\label{eq:reformulated_loss}`, `\label{eq:jacobian_tilde}`
(`misfitSqrt`–`forwardJacobian_misfitSqrtVec_eq_gognJacobian`);
`\label{eq:GOGN_update_quadratic_rep}`,
`\label{eq:reg_spectral_bounds}` (`InSpectralInterval`, `gognHessian`–`lsGognUpdate`).

## Formalization Notes

None in §§1–3.3 (`gognRow` sets rows with `φ i m ≤ 0` to `0` by convention at zero-misfit points;
see `README.md#formalization-notes` for §3.4 and §5.2 items).
-/

@[expose] public section

open Matrix Set
open scoped BigOperators ContDiff Gradient InnerProductSpace Topology

namespace Papers.arxiv_2603_06899

/-! ### 1. Empirical and Least-Squares Objectives -/

section EmpiricalObjectives
variable {p n N : ℕ}

/-- Sum of per-experiment misfit functionals $\sum_{i=1}^N \phi_i(m)$. -/
noncomputable def empiricalMisfit (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ)
    (m : EuclideanSpace ℝ (Fin p)) : ℝ := ∑ i, φ i m
theorem empiricalMisfit_def (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ)
    (m : EuclideanSpace ℝ (Fin p)) : empiricalMisfit φ m = ∑ i, φ i m := rfl
@[simp, grind =] theorem empiricalMisfit_apply (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ)
    (m : EuclideanSpace ℝ (Fin p)) : empiricalMisfit φ m = ∑ i, φ i m := rfl

/-- Nonnegativity of `empiricalMisfit` when all component misfits are nonnegative at `m`. -/
theorem empiricalMisfit_nonneg {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ}
    {m : EuclideanSpace ℝ (Fin p)} (hφ : ∀ i, 0 ≤ φ i m) : 0 ≤ empiricalMisfit φ m :=
  Finset.sum_nonneg fun i _ ↦ hφ i

/-- Regularized empirical objective $F(m) = \sum_{i=1}^N \phi_i(m) + R(m)$. -/
noncomputable def empiricalObjective (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ)
    (R : EuclideanSpace ℝ (Fin p) → ℝ) (m : EuclideanSpace ℝ (Fin p)) : ℝ :=
  empiricalMisfit φ m + R m
theorem empiricalObjective_def (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ)
    (R : EuclideanSpace ℝ (Fin p) → ℝ) (m : EuclideanSpace ℝ (Fin p)) :
    empiricalObjective φ R m = empiricalMisfit φ m + R m := rfl
@[simp, grind =] theorem empiricalObjective_apply (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ)
    (R : EuclideanSpace ℝ (Fin p) → ℝ) (m : EuclideanSpace ℝ (Fin p)) :
    empiricalObjective φ R m = (∑ i, φ i m) + R m := rfl

section LeastSquares
variable (G : Fin N → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
  (d : Fin N → EuclideanSpace ℝ (Fin n)) (R : EuclideanSpace ℝ (Fin p) → ℝ)

/-- Residual vector $r_i(m) = G_i(m) - d_i$ for experiment $i$. -/
def residual (i : Fin N) (m : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin n) := G i m - d i
theorem residual_def (i : Fin N) (m : EuclideanSpace ℝ (Fin p)) :
    residual G d i m = G i m - d i := rfl
@[simp, grind =] theorem residual_apply (i : Fin N) (m : EuclideanSpace ℝ (Fin p)) :
    residual G d i m = G i m - d i := rfl

/-- Half squared Euclidean residual norm $\phi_i(m) = \frac{1}{2} \|G_i(m) - d_i\|^2$. -/
noncomputable def experimentMisfit (i : Fin N) (m : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / 2 : ℝ) * ‖residual G d i m‖ ^ 2
theorem experimentMisfit_def (i : Fin N) (m : EuclideanSpace ℝ (Fin p)) :
    experimentMisfit G d i m = (1 / 2 : ℝ) * ‖residual G d i m‖ ^ 2 := rfl
@[simp, grind =] theorem experimentMisfit_apply (i : Fin N) (m : EuclideanSpace ℝ (Fin p)) :
    experimentMisfit G d i m = (1 / 2 : ℝ) * ‖G i m - d i‖ ^ 2 := rfl

/-- Nonnegativity of the per-experiment least-squares misfit. -/
theorem experimentMisfit_nonneg (i : Fin N) (m : EuclideanSpace ℝ (Fin p)) :
    0 ≤ experimentMisfit G d i m := mul_nonneg (by norm_num) (sq_nonneg _)

/-- The per-experiment least-squares misfit vanishes iff $G_i(m) = d_i$. -/
theorem experimentMisfit_eq_zero_iff (i : Fin N) (m : EuclideanSpace ℝ (Fin p)) :
    experimentMisfit G d i m = 0 ↔ G i m = d i := by simp [sub_eq_zero]

/-- The per-experiment least-squares misfit is strictly positive iff $G_i(m) \neq d_i$. -/
theorem experimentMisfit_pos_iff (i : Fin N) (m : EuclideanSpace ℝ (Fin p)) :
    0 < experimentMisfit G d i m ↔ G i m ≠ d i := by
  rw [lt_iff_le_and_ne, and_iff_right (experimentMisfit_nonneg G d i m), ne_comm,
    Ne, experimentMisfit_eq_zero_iff]

/-- Total least-squares data misfit $\Phi(m) = \frac{1}{2} \sum_{i=1}^N \|G_i(m) - d_i\|^2$. -/
noncomputable def dataMisfit (m : EuclideanSpace ℝ (Fin p)) : ℝ :=
  empiricalMisfit (experimentMisfit G d) m
theorem dataMisfit_def (m : EuclideanSpace ℝ (Fin p)) :
    dataMisfit G d m = empiricalMisfit (experimentMisfit G d) m := rfl
@[simp, grind =] theorem dataMisfit_apply (m : EuclideanSpace ℝ (Fin p)) :
    dataMisfit G d m = ∑ i, (1 / 2 : ℝ) * ‖G i m - d i‖ ^ 2 := rfl
/-- Sum-of-squares expansion $\Phi(m) = \frac{1}{2} \sum_{i=1}^N \|r_i(m)\|^2$. -/
theorem dataMisfit_eq_sum (m : EuclideanSpace ℝ (Fin p)) :
    dataMisfit G d m = (1 / 2 : ℝ) * ∑ i, ‖residual G d i m‖ ^ 2 := by
  rw [dataMisfit_def, empiricalMisfit_def, Finset.mul_sum]; rfl
/-- Nonnegativity of the total least-squares data misfit $\Phi(m)$. -/
theorem dataMisfit_nonneg (m : EuclideanSpace ℝ (Fin p)) : 0 ≤ dataMisfit G d m :=
  empiricalMisfit_nonneg fun i ↦ experimentMisfit_nonneg G d i m

/-- Regularized nonlinear least-squares objective $F(m) = \Phi(m) + R(m)$. -/
noncomputable def leastSquaresObjective (m : EuclideanSpace ℝ (Fin p)) : ℝ :=
  empiricalObjective (experimentMisfit G d) R m
theorem leastSquaresObjective_def (m : EuclideanSpace ℝ (Fin p)) :
    leastSquaresObjective G d R m = empiricalObjective (experimentMisfit G d) R m := rfl
@[simp, grind =] theorem leastSquaresObjective_apply (m : EuclideanSpace ℝ (Fin p)) :
    leastSquaresObjective G d R m = (∑ i, (1 / 2 : ℝ) * ‖G i m - d i‖ ^ 2) + R m := rfl
/-- Decomposition $F(m) = \Phi(m) + R(m)$ of the regularized least-squares objective. -/
theorem leastSquaresObjective_eq_add (m : EuclideanSpace ℝ (Fin p)) :
    leastSquaresObjective G d R m = dataMisfit G d m + R m := rfl
end LeastSquares
end EmpiricalObjectives

/-! ### 2. Forward Jacobians, Objective Gradients, and Gradient Descent -/

section JacobiansAndGradients
variable {p n N : ℕ}

/-- Sensitivity (forward Jacobian) matrix representing `fderiv ℝ g m` in standard bases. -/
noncomputable def forwardJacobian (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (m : EuclideanSpace ℝ (Fin p)) : Matrix (Fin n) (Fin p) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin p) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (fderiv ℝ g m).toLinearMap
theorem forwardJacobian_def (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (m : EuclideanSpace ℝ (Fin p)) : forwardJacobian g m =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin p) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (fderiv ℝ g m).toLinearMap := rfl
/-- Coordinate entry formula `(forwardJacobian g m) r c = (fderiv ℝ g m e_c)_r`. -/
@[simp, grind =] theorem forwardJacobian_apply
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (m : EuclideanSpace ℝ (Fin p)) (r : Fin n) (c : Fin p) :
    forwardJacobian g m r c = (fderiv ℝ g m (EuclideanSpace.single c (1 : ℝ))).ofLp r := by
  rw [forwardJacobian_def, LinearMap.toMatrix_apply]
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]

/-- Matrix-vector action of `forwardJacobian g m` recovers `fderiv ℝ g m`. -/
theorem toLp_forwardJacobian_mulVec (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (m v : EuclideanSpace ℝ (Fin p)) :
    WithLp.toLp 2 (forwardJacobian g m *ᵥ v.ofLp) = fderiv ℝ g m v := by
  have htoLin : Matrix.toEuclideanLin (forwardJacobian g m) = (fderiv ℝ g m).toLinearMap := by
    rw [forwardJacobian_def, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]
  exact (Matrix.toLpLin_apply 2 2 (forwardJacobian g m) v).symm.trans (DFunLike.congr_fun htoLin v)

/-- Adjoint identity $\langle u, J_g(m)^\top w \rangle = \langle w, Dg(m)[u] \rangle$. -/
theorem dotProduct_forwardJacobian_transpose_mulVec
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (m u : EuclideanSpace ℝ (Fin p)) (w : EuclideanSpace ℝ (Fin n)) :
    u.ofLp ⬝ᵥ ((forwardJacobian g m)ᵀ *ᵥ w.ofLp) = ⟪w, fderiv ℝ g m u⟫_ℝ := by
  rw [← toLp_forwardJacobian_mulVec, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm _ w.ofLp, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

/-- Global continuity of `forwardJacobian g` when `g` is $C^1$. -/
theorem continuous_forwardJacobian {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    (hg : ContDiff ℝ 1 g) : Continuous (forwardJacobian g) :=
  continuous_matrix fun r c ↦ by
    simp only [forwardJacobian_apply]
    exact (continuous_apply r).comp ((PiLp.continuous_ofLp 2 _).comp
      ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const))

/-- Continuity of `forwardJacobian g` on an open set `U` when `g` is $C^1$ on `U`. -/
theorem continuousOn_forwardJacobian {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin p))} (hU : IsOpen U) (hg : ContDiffOn ℝ 1 g U) :
    ContinuousOn (forwardJacobian g) U := by
  change ContinuousOn (fun m (r : Fin n) (c : Fin p) ↦ forwardJacobian g m r c) U
  refine continuousOn_pi.mpr fun r ↦ continuousOn_pi.mpr fun c ↦ ?_
  simp only [forwardJacobian_apply]
  exact (continuous_apply r).comp_continuousOn ((PiLp.continuous_ofLp 2 _).comp_continuousOn
    ((hg.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const))

/-- `HasGradientAt` for $\phi_i$: $\nabla \phi_i(m) = J_i(m)^\top r_i(m)$. -/
theorem hasGradientAt_experimentMisfit
    {G : Fin N → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    (d : Fin N → EuclideanSpace ℝ (Fin n)) {i : Fin N} {m : EuclideanSpace ℝ (Fin p)}
    (hG : DifferentiableAt ℝ (G i) m) : HasGradientAt (experimentMisfit G d i)
      (WithLp.toLp 2 ((forwardJacobian (G i) m)ᵀ *ᵥ (residual G d i m).ofLp)) m :=
  PaperLib.Optimization.hasGradientAt_half_norm_sq (hG.hasFDerivAt.sub_const (d i)) rfl

/-- Differentiability of `experimentMisfit G d i` at `m` when `G i` is differentiable at `m`. -/
theorem differentiableAt_experimentMisfit
    {G : Fin N → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    (d : Fin N → EuclideanSpace ℝ (Fin n)) {i : Fin N} {m : EuclideanSpace ℝ (Fin p)}
    (hG : DifferentiableAt ℝ (G i) m) : DifferentiableAt ℝ (experimentMisfit G d i) m :=
  (hasGradientAt_experimentMisfit d hG).differentiableAt

/-- Gradient formula $\nabla \phi_i(m) = J_i(m)^\top r_i(m)$ for the per-experiment misfit. -/
theorem gradient_experimentMisfit {G : Fin N → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    (d : Fin N → EuclideanSpace ℝ (Fin n)) {i : Fin N} {m : EuclideanSpace ℝ (Fin p)}
    (hG : DifferentiableAt ℝ (G i) m) : ∇ (experimentMisfit G d i) m =
      WithLp.toLp 2 ((forwardJacobian (G i) m)ᵀ *ᵥ (residual G d i m).ofLp) :=
  (hasGradientAt_experimentMisfit d hG).gradient

/-- Smoothness ($C^1$) of `experimentMisfit G d i` when `G i` is $C^1$. -/
theorem contDiff_experimentMisfit {G : Fin N → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    (d : Fin N → EuclideanSpace ℝ (Fin n)) {i : Fin N} (hG : ContDiff ℝ 1 (G i)) :
    ContDiff ℝ 1 (experimentMisfit G d i) := by
  have hnorm_sq : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) := by
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) = fun y ↦ ⟪y, y⟫_ℝ :=
      funext fun y ↦ (real_inner_self_eq_norm_sq y).symm
    rw [heq]; exact contDiff_id.inner ℝ contDiff_id
  exact contDiff_const.mul (hnorm_sq.comp (hG.sub contDiff_const))

private lemma hasGradientAt_add_fn {f₁ f₂ : EuclideanSpace ℝ (Fin p) → ℝ}
    {g₁ g₂ m : EuclideanSpace ℝ (Fin p)} (h₁ : HasGradientAt f₁ g₁ m)
    (h₂ : HasGradientAt f₂ g₂ m) : HasGradientAt (fun x ↦ f₁ x + f₂ x) (g₁ + g₂) m := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]; exact h₁.hasFDerivAt.fun_add h₂.hasFDerivAt

private lemma hasGradientAt_sum {ι : Type*} (s : Finset ι) {f : ι → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : ι → EuclideanSpace ℝ (Fin p)} {m : EuclideanSpace ℝ (Fin p)}
    (hf : ∀ i ∈ s, HasGradientAt (f i) (g i) m) :
    HasGradientAt (fun x ↦ ∑ i ∈ s, f i x) (∑ i ∈ s, g i) m := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  exact HasFDerivAt.fun_sum fun i hi ↦ (hf i hi).hasFDerivAt

/-- Gradient of the empirical misfit sum $\nabla (\sum_i \phi_i)(m) = \sum_i \nabla \phi_i(m)$. -/
theorem gradient_empiricalMisfit {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ}
    {m : EuclideanSpace ℝ (Fin p)} (hφ : ∀ i, DifferentiableAt ℝ (φ i) m) :
    ∇ (empiricalMisfit φ) m = ∑ i, ∇ (φ i) m :=
  (hasGradientAt_sum Finset.univ fun i _ ↦ (hφ i).hasGradientAt).gradient

/-- Differentiability of `empiricalMisfit φ` at `m` when all `φ i` are differentiable at `m`. -/
theorem differentiableAt_empiricalMisfit {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ}
    {m : EuclideanSpace ℝ (Fin p)} (hφ : ∀ i, DifferentiableAt ℝ (φ i) m) :
    DifferentiableAt ℝ (empiricalMisfit φ) m :=
  (hasGradientAt_sum Finset.univ fun i _ ↦ (hφ i).hasGradientAt).differentiableAt

/-- Gradient of the empirical objective $\nabla F(m) = \sum_i \nabla \phi_i(m) + \nabla R(m)$. -/
theorem gradient_empiricalObjective {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ}
    {R : EuclideanSpace ℝ (Fin p) → ℝ} {m : EuclideanSpace ℝ (Fin p)}
    (hφ : ∀ i, DifferentiableAt ℝ (φ i) m) (hR : DifferentiableAt ℝ R m) :
    ∇ (empiricalObjective φ R) m = (∑ i, ∇ (φ i) m) + ∇ R m :=
  (hasGradientAt_add_fn (hasGradientAt_sum Finset.univ fun i _ ↦ (hφ i).hasGradientAt)
    hR.hasGradientAt).gradient

/-- Gradient of the total data misfit $\nabla \Phi(m) = \sum_{i=1}^N J_i(m)^\top r_i(m)$. -/
theorem gradient_dataMisfit {G : Fin N → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    (d : Fin N → EuclideanSpace ℝ (Fin n)) {m : EuclideanSpace ℝ (Fin p)}
    (hG : ∀ i, DifferentiableAt ℝ (G i) m) : ∇ (dataMisfit G d) m =
      ∑ i, WithLp.toLp 2 ((forwardJacobian (G i) m)ᵀ *ᵥ (residual G d i m).ofLp) := by
  change ∇ (empiricalMisfit (experimentMisfit G d)) m = _
  rw [gradient_empiricalMisfit fun i ↦ differentiableAt_experimentMisfit d (hG i)]
  exact Finset.sum_congr rfl fun i _ ↦ gradient_experimentMisfit d (hG i)

/-- Gradient of `leastSquaresObjective`: `(∑ i, Jᵢ(m)ᵀ *ᵥ rᵢ(m)) + ∇ R m`. -/
theorem gradient_leastSquaresObjective
    {G : Fin N → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    (d : Fin N → EuclideanSpace ℝ (Fin n)) {R : EuclideanSpace ℝ (Fin p) → ℝ}
    {m : EuclideanSpace ℝ (Fin p)} (hG : ∀ i, DifferentiableAt ℝ (G i) m)
    (hR : DifferentiableAt ℝ R m) : ∇ (leastSquaresObjective G d R) m =
      (∑ i, WithLp.toLp 2 ((forwardJacobian (G i) m)ᵀ *ᵥ (residual G d i m).ofLp)) + ∇ R m := by
  change ∇ (empiricalObjective (experimentMisfit G d) R) m = _
  rw [gradient_empiricalObjective (fun i ↦ differentiableAt_experimentMisfit d (hG i)) hR]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ gradient_experimentMisfit d (hG i)

/-- Gradient-descent search direction `gdDirection F m = -∇ F m` and update `m + α • gdDirection`.
-/
noncomputable def gdDirection (F : EuclideanSpace ℝ (Fin p) → ℝ)
    (m : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) := -∇ F m
theorem gdDirection_def (F : EuclideanSpace ℝ (Fin p) → ℝ)
    (m : EuclideanSpace ℝ (Fin p)) : gdDirection F m = -∇ F m := rfl
@[simp, grind =] theorem gdDirection_apply (F : EuclideanSpace ℝ (Fin p) → ℝ)
    (m : EuclideanSpace ℝ (Fin p)) : gdDirection F m = -∇ F m := rfl

/-- Gradient-descent parameter update $m + \alpha \, p^{\mathrm{GD}}(m)$. -/
noncomputable def gdUpdate (F : EuclideanSpace ℝ (Fin p) → ℝ)
    (m : EuclideanSpace ℝ (Fin p)) (α : ℝ) : EuclideanSpace ℝ (Fin p) := m + α • gdDirection F m
theorem gdUpdate_def (F : EuclideanSpace ℝ (Fin p) → ℝ)
    (m : EuclideanSpace ℝ (Fin p)) (α : ℝ) : gdUpdate F m α = m + α • gdDirection F m := rfl
@[simp, grind =] theorem gdUpdate_apply (F : EuclideanSpace ℝ (Fin p) → ℝ)
    (m : EuclideanSpace ℝ (Fin p)) (α : ℝ) : gdUpdate F m α = m + α • (-∇ F m) := rfl

/-- Strict descent `⟪∇ F m, gdDirection F m⟫_ℝ < 0` when `∇ F m ≠ 0`. -/
theorem inner_grad_gdDirection_lt_zero {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {m : EuclideanSpace ℝ (Fin p)} (hgrad : ∇ F m ≠ 0) : ⟪∇ F m, gdDirection F m⟫_ℝ < 0 := by
  rw [gdDirection_def, inner_neg_right, Left.neg_neg_iff, real_inner_self_pos]; exact hgrad

end JacobiansAndGradients

/-! ### 3. Loewner Spectral Interval and Quadratic Subproblem -/

section SpectralAndQuadSubproblem
variable {p : ℕ}

/-- Two-sided Loewner spectral interval $\mu I \preceq H \preceq M I$ on $p \times p$ matrices. -/
def InSpectralInterval (μ M : ℝ) (H : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  (H - μ • (1 : Matrix (Fin p) (Fin p) ℝ)).PosSemidef ∧
    (M • (1 : Matrix (Fin p) (Fin p) ℝ) - H).PosSemidef
theorem inSpectralInterval_def (μ M : ℝ) (H : Matrix (Fin p) (Fin p) ℝ) :
    InSpectralInterval μ M H = ((H - μ • (1 : Matrix (Fin p) (Fin p) ℝ)).PosSemidef ∧
      (M • (1 : Matrix (Fin p) (Fin p) ℝ) - H).PosSemidef) := rfl
@[simp, grind =] theorem inSpectralInterval_iff (μ M : ℝ) (H : Matrix (Fin p) (Fin p) ℝ) :
    InSpectralInterval μ M H ↔ (H - μ • (1 : Matrix (Fin p) (Fin p) ℝ)).PosSemidef ∧
      (M • (1 : Matrix (Fin p) (Fin p) ℝ) - H).PosSemidef := Iff.rfl

/-- Every matrix lying in a Loewner spectral interval is symmetric. -/
theorem InSpectralInterval.isSymm {μ M : ℝ} {H : Matrix (Fin p) (Fin p) ℝ}
    (hH : InSpectralInterval μ M H) : H.IsSymm := by
  simpa only [sub_add_cancel] using hH.1.isHermitian.isSymm.add (Matrix.isSymm_one.smul μ)

/-- Quadratic-form characterization of `InSpectralInterval μ M H` for symmetric matrices `H`. -/
theorem inSpectralInterval_iff_quadForm {μ M : ℝ} {H : Matrix (Fin p) (Fin p) ℝ}
    (hSymm : H.IsSymm) : InSpectralInterval μ M H ↔
      ∀ v : Fin p → ℝ, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (H *ᵥ v) ∧ v ⬝ᵥ (H *ᵥ v) ≤ M * (v ⬝ᵥ v) := by
  have hHerm1 := Matrix.isHermitian_iff_isSymm.mpr (hSymm.sub (Matrix.isSymm_one.smul μ))
  have hHerm2 := Matrix.isHermitian_iff_isSymm.mpr ((Matrix.isSymm_one.smul M).sub hSymm)
  refine ⟨fun ⟨hlo, hhi⟩ v ↦ ?_, fun hq ↦ ⟨?_, ?_⟩⟩
  · have h1 := hlo.dotProduct_mulVec_nonneg v; have h2 := hhi.dotProduct_mulVec_nonneg v
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at h1 h2; exact ⟨by linarith, by linarith⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm1 fun v ↦ ?_
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]; linarith [(hq v).1]
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm2 fun v ↦ ?_
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]; linarith [(hq v).2]

private lemma dotProduct_self_pos_of_ne_zero {v : Fin p → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact lt_of_lt_of_le (mul_self_pos.mpr hi)
    (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i))

/-- If `H` lies in `[μ, M]` with `0 < μ`, then `H` is strictly positive definite. -/
theorem InSpectralInterval.posDef {μ M : ℝ} {H : Matrix (Fin p) (Fin p) ℝ}
    (hH : InSpectralInterval μ M H) (hμ : 0 < μ) : H.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hH.isSymm) fun v hv ↦ ?_
  simp only [star_trivial]
  exact lt_of_lt_of_le (mul_pos hμ (dotProduct_self_pos_of_ne_zero hv))
    (((inSpectralInterval_iff_quadForm hH.isSymm).mp hH v).1)

/-- If `H` lies in `[μ, M]` with `0 < μ`, then `H` is invertible (`IsUnit H`). -/
theorem InSpectralInterval.isUnit {μ M : ℝ} {H : Matrix (Fin p) (Fin p) ℝ}
    (hH : InSpectralInterval μ M H) (hμ : 0 < μ) : IsUnit H := (hH.posDef hμ).isUnit

/-- Addition of Loewner spectral intervals: `[μ₁, M₁] + [μ₂, M₂] ⊆ [μ₁ + μ₂, M₁ + M₂]`. -/
theorem InSpectralInterval.add {μ₁ M₁ μ₂ M₂ : ℝ} {H₁ H₂ : Matrix (Fin p) (Fin p) ℝ}
    (h₁ : InSpectralInterval μ₁ M₁ H₁) (h₂ : InSpectralInterval μ₂ M₂ H₂) :
    InSpectralInterval (μ₁ + μ₂) (M₁ + M₂) (H₁ + H₂) := by
  refine ⟨?_, ?_⟩
  · have heq : H₁ + H₂ - (μ₁ + μ₂) • (1 : Matrix (Fin p) (Fin p) ℝ) =
        (H₁ - μ₁ • 1) + (H₂ - μ₂ • 1) := by rw [add_smul]; abel
    rw [heq]; exact h₁.1.add h₂.1
  · have heq : (M₁ + M₂) • (1 : Matrix (Fin p) (Fin p) ℝ) - (H₁ + H₂) =
        (M₁ • 1 - H₁) + (M₂ • 1 - H₂) := by rw [add_smul]; abel
    rw [heq]; exact h₁.2.add h₂.2

/-- Local quadratic subproblem objective $q(v) = \langle g, v \rangle + \frac{1}{2} v^\top H v$. -/
noncomputable def quadSubproblemObj (g : EuclideanSpace ℝ (Fin p))
    (H : Matrix (Fin p) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ⟪g, v⟫_ℝ + (1 / 2 : ℝ) * (v.ofLp ⬝ᵥ (H *ᵥ v.ofLp))
theorem quadSubproblemObj_def (g : EuclideanSpace ℝ (Fin p)) (H : Matrix (Fin p) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) :
    quadSubproblemObj g H v = ⟪g, v⟫_ℝ + (1 / 2 : ℝ) * (v.ofLp ⬝ᵥ (H *ᵥ v.ofLp)) := rfl
@[simp, grind =] theorem quadSubproblemObj_apply (g : EuclideanSpace ℝ (Fin p))
    (H : Matrix (Fin p) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    quadSubproblemObj g H v = ⟪g, v⟫_ℝ + (1 / 2 : ℝ) * (v.ofLp ⬝ᵥ (H *ᵥ v.ofLp)) := rfl
/-- At `v = 0`, the quadratic subproblem objective `quadSubproblemObj g H 0` vanishes. -/
theorem quadSubproblemObj_zero (g : EuclideanSpace ℝ (Fin p))
    (H : Matrix (Fin p) (Fin p) ℝ) : quadSubproblemObj g H 0 = 0 := by simp [quadSubproblemObj]

/-- Exact completion-of-the-square identity around $v_* = -H^{-1} g$ when `H` is positive definite:
$q(v) - q(-H^{-1} g) = \frac{1}{2} (v - v_*)^\top H (v - v_*)$. -/
theorem quadSubproblemObj_sub_neg_inv_mulVec (g : EuclideanSpace ℝ (Fin p))
    {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.PosDef) (v : EuclideanSpace ℝ (Fin p)) :
    quadSubproblemObj g H v - quadSubproblemObj g H (WithLp.toLp 2 (-H⁻¹ *ᵥ g.ofLp)) =
      (1 / 2 : ℝ) * ((v - WithLp.toLp 2 (-H⁻¹ *ᵥ g.ofLp)).ofLp ⬝ᵥ
        (H *ᵥ (v - WithLp.toLp 2 (-H⁻¹ *ᵥ g.ofLp)).ofLp)) := by
  set vStar : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (-H⁻¹ *ᵥ g.ofLp)
  have hSymm : H.IsSymm := hH.isHermitian.isSymm
  have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
  have hHv : H *ᵥ vStar.ofLp = -g.ofLp := by
    change H *ᵥ (-H⁻¹ *ᵥ g.ofLp) = -g.ofLp
    rw [Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv H hdet, Matrix.one_mulVec]
  have hcross : vStar.ofLp ⬝ᵥ (H *ᵥ (v.ofLp - vStar.ofLp)) =
      (v.ofLp - vStar.ofLp) ⬝ᵥ (H *ᵥ vStar.ofLp) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm.eq, dotProduct_comm]
  have hsplit : v.ofLp = vStar.ofLp + (v.ofLp - vStar.ofLp) := (add_sub_cancel _ _).symm
  have hquad : v.ofLp ⬝ᵥ (H *ᵥ v.ofLp) - vStar.ofLp ⬝ᵥ (H *ᵥ vStar.ofLp) =
      2 * ((v.ofLp - vStar.ofLp) ⬝ᵥ (-g.ofLp)) +
        (v.ofLp - vStar.ofLp) ⬝ᵥ (H *ᵥ (v.ofLp - vStar.ofLp)) := by
    conv_lhs => enter [1]; rw [hsplit]
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hcross, hHv]; ring
  have hlin : ⟪g, v⟫_ℝ - ⟪g, vStar⟫_ℝ = (v.ofLp - vStar.ofLp) ⬝ᵥ g.ofLp := by
    rw [← inner_sub_right, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_sub]
  have hlin' := dotProduct_neg (v.ofLp - vStar.ofLp) g.ofLp
  change (⟪g, v⟫_ℝ + (1 / 2 : ℝ) * (v.ofLp ⬝ᵥ (H *ᵥ v.ofLp))) -
      (⟪g, vStar⟫_ℝ + (1 / 2 : ℝ) * (vStar.ofLp ⬝ᵥ (H *ᵥ vStar.ofLp))) =
    (1 / 2 : ℝ) * ((v.ofLp - vStar.ofLp) ⬝ᵥ (H *ᵥ (v.ofLp - vStar.ofLp)))
  linarith

/-- For positive-definite `H`, `v` minimizes `quadSubproblemObj g H` on `Set.univ` iff
`v = WithLp.toLp 2 (-H⁻¹ *ᵥ g.ofLp)`. -/
theorem isMinOn_quadSubproblemObj_iff (g : EuclideanSpace ℝ (Fin p))
    {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.PosDef) (v : EuclideanSpace ℝ (Fin p)) :
    IsMinOn (quadSubproblemObj g H) univ v ↔ v = WithLp.toLp 2 (-H⁻¹ *ᵥ g.ofLp) := by
  let vStar : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (-H⁻¹ *ᵥ g.ofLp)
  refine ⟨fun hmin ↦ ?_, fun hv w _ ↦ ?_⟩
  · by_contra hne
    have hdiff := quadSubproblemObj_sub_neg_inv_mulVec g hH v
    have hne_ofLp : (v - vStar).ofLp ≠ 0 := fun h0 ↦
      hne (sub_eq_zero.mp ((WithLp.ofLp_injective 2) h0))
    have hpos : 0 < (v - vStar).ofLp ⬝ᵥ (H *ᵥ (v - vStar).ofLp) := by
      simpa only [star_trivial] using hH.dotProduct_mulVec_pos hne_ofLp
    have hle : quadSubproblemObj g H v ≤ quadSubproblemObj g H vStar := hmin (mem_univ vStar)
    linarith
  · change quadSubproblemObj g H v ≤ quadSubproblemObj g H w; rw [hv]
    have hdiff := quadSubproblemObj_sub_neg_inv_mulVec g hH w
    have hnn : 0 ≤ (w - vStar).ofLp ⬝ᵥ (H *ᵥ (w - vStar).ofLp) := by
      simpa only [star_trivial] using hH.posSemidef.dotProduct_mulVec_nonneg (w - vStar).ofLp
    change quadSubproblemObj g H vStar ≤ quadSubproblemObj g H w; linarith

/-- Unique global solvability of the positive-definite quadratic subproblem on `Set.univ`. -/
theorem existsUnique_isMinOn_quadSubproblemObj (g : EuclideanSpace ℝ (Fin p))
    {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.PosDef) :
    ∃! v : EuclideanSpace ℝ (Fin p), IsMinOn (quadSubproblemObj g H) univ v :=
  ⟨WithLp.toLp 2 (-H⁻¹ *ᵥ g.ofLp), (isMinOn_quadSubproblemObj_iff g hH _).mpr rfl,
    fun v hv ↦ (isMinOn_quadSubproblemObj_iff g hH v).mp hv⟩

end SpectralAndQuadSubproblem

/-! ### 4. Standard Gauss–Newton Method -/

section StandardGaussNewton
variable {p n N : ℕ} (G : Fin N → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
  (d : Fin N → EuclideanSpace ℝ (Fin n)) (R : EuclideanSpace ℝ (Fin p) → ℝ)

/-- Standard Gauss–Newton Hessian `∑ i, Jᵢ(m)ᵀ * Jᵢ(m) + ∇² R(m)`. -/
noncomputable def gnHessian (m : EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  (∑ i, (forwardJacobian (G i) m)ᵀ * forwardJacobian (G i) m) + Optimization.hessianMatrix R m
theorem gnHessian_def (m : EuclideanSpace ℝ (Fin p)) : gnHessian G R m =
    (∑ i, (forwardJacobian (G i) m)ᵀ * forwardJacobian (G i) m) +
      Optimization.hessianMatrix R m := rfl
@[simp, grind =] theorem gnHessian_apply (m : EuclideanSpace ℝ (Fin p)) (j k : Fin p) :
    gnHessian G R m j k = (∑ i, ((forwardJacobian (G i) m)ᵀ * forwardJacobian (G i) m) j k) +
      Optimization.hessianMatrix R m j k := by simp [gnHessian_def, Matrix.sum_apply]

/-- Symmetry of `gnHessian G R m` when the regularizer `R` is $C^2$ at `m`. -/
theorem gnHessian_isSymm {R : EuclideanSpace ℝ (Fin p) → ℝ} {m : EuclideanSpace ℝ (Fin p)}
    (hR : ContDiffAt ℝ 2 R m) : (gnHessian G R m).IsSymm := by
  rw [gnHessian_def]
  have hsum : (∑ i, (forwardJacobian (G i) m)ᵀ * forwardJacobian (G i) m).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  exact hsum.add (Optimization.hessianMatrix_isSymm hR)

/-- Positive definiteness of `gnHessian G R m` when `(Optimization.hessianMatrix R m).PosDef`. -/
theorem gnHessian_posDef {R : EuclideanSpace ℝ (Fin p) → ℝ} {m : EuclideanSpace ℝ (Fin p)}
    (hR : (Optimization.hessianMatrix R m).PosDef) : (gnHessian G R m).PosDef := by
  rw [gnHessian_def, add_comm]
  refine hR.add_posSemidef (Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (forwardJacobian (G i) m)

/-- Invertibility of `gnHessian G R m` when `(Optimization.hessianMatrix R m).PosDef`. -/
theorem gnHessian_isUnit {R : EuclideanSpace ℝ (Fin p) → ℝ} {m : EuclideanSpace ℝ (Fin p)}
    (hR : (Optimization.hessianMatrix R m).PosDef) : IsUnit (gnHessian G R m) :=
  (gnHessian_posDef G hR).isUnit

/-- Standard Gauss–Newton step $p^{\mathrm{GN}}(m) = -(H^{\mathrm{GN}}(m))^{-1} \nabla F(m)$. -/
noncomputable def gnStep (m : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (-(gnHessian G R m)⁻¹ *ᵥ (∇ (leastSquaresObjective G d R) m).ofLp)
theorem gnStep_def (m : EuclideanSpace ℝ (Fin p)) : gnStep G d R m =
    WithLp.toLp 2 (-(gnHessian G R m)⁻¹ *ᵥ (∇ (leastSquaresObjective G d R) m).ofLp) := rfl
@[simp, grind =] theorem gnStep_ofLp (m : EuclideanSpace ℝ (Fin p)) :
    (gnStep G d R m).ofLp = -(gnHessian G R m)⁻¹ *ᵥ (∇ (leastSquaresObjective G d R) m).ofLp := rfl

/-- Normal-equation identity $H^{\mathrm{GN}}(m) p^{\mathrm{GN}}(m) = -\nabla F(m)$. -/
theorem gnHessian_mulVec_gnStep {R : EuclideanSpace ℝ (Fin p) → ℝ} {m : EuclideanSpace ℝ (Fin p)}
    (hR : (Optimization.hessianMatrix R m).PosDef) :
    gnHessian G R m *ᵥ (gnStep G d R m).ofLp = -(∇ (leastSquaresObjective G d R) m).ofLp := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (gnHessian_isUnit G hR)
  rw [gnStep_ofLp, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Standard Gauss–Newton parameter update $m + \alpha \, p^{\mathrm{GN}}(m)$. -/
noncomputable def gnUpdate (m : EuclideanSpace ℝ (Fin p)) (α : ℝ) : EuclideanSpace ℝ (Fin p) :=
  m + α • gnStep G d R m
theorem gnUpdate_def (m : EuclideanSpace ℝ (Fin p)) (α : ℝ) :
    gnUpdate G d R m α = m + α • gnStep G d R m := rfl
@[simp, grind =] theorem gnUpdate_apply (m : EuclideanSpace ℝ (Fin p)) (α : ℝ) :
    gnUpdate G d R m α = m + α • gnStep G d R m := rfl

/-- Equivalence between the Gauss–Newton quadratic subproblem and the explicit step `gnStep`. -/
theorem isMinOn_gnQuadSubproblem_iff
    {G : Fin N → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    (d : Fin N → EuclideanSpace ℝ (Fin n)) {R : EuclideanSpace ℝ (Fin p) → ℝ}
    {m : EuclideanSpace ℝ (Fin p)} (hG : ∀ i, DifferentiableAt ℝ (G i) m)
    (hR2 : ContDiffAt ℝ 2 R m) (hRpos : (Optimization.hessianMatrix R m).PosDef)
    (v : EuclideanSpace ℝ (Fin p)) :
    IsMinOn (quadSubproblemObj (∇ (dataMisfit G d) m + ∇ R m) (gnHessian G R m)) univ v ↔
      v = gnStep G d R m := by
  have hgrad : ∇ (dataMisfit G d) m + ∇ R m = ∇ (leastSquaresObjective G d R) m := by
    rw [gradient_dataMisfit d hG,
      gradient_leastSquaresObjective d hG (hR2.differentiableAt (by norm_num))]
  rw [hgrad, isMinOn_quadSubproblemObj_iff _ (gnHessian_posDef G hRpos), gnStep_def]

/-- Unique global solvability of the Gauss–Newton quadratic subproblem. -/
theorem existsUnique_isMinOn_gnQuadSubproblem
    {G : Fin N → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    (d : Fin N → EuclideanSpace ℝ (Fin n)) {R : EuclideanSpace ℝ (Fin p) → ℝ}
    {m : EuclideanSpace ℝ (Fin p)} (hG : ∀ i, DifferentiableAt ℝ (G i) m)
    (hR2 : ContDiffAt ℝ 2 R m) (hRpos : (Optimization.hessianMatrix R m).PosDef) :
    ∃! v : EuclideanSpace ℝ (Fin p),
      IsMinOn (quadSubproblemObj (∇ (dataMisfit G d) m + ∇ R m) (gnHessian G R m)) univ v :=
  ⟨gnStep G d R m, (isMinOn_gnQuadSubproblem_iff d hG hR2 hRpos _).mpr rfl,
    fun v hv ↦ (isMinOn_gnQuadSubproblem_iff d hG hR2 hRpos v).mp hv⟩

end StandardGaussNewton

/-! ### 5. Gradient-Only Gauss–Newton (GOGN) Reformulation, Jacobian, Hessian, and Update -/

section GOGN
variable {p n N : ℕ}

/-- Reformulated scalar root-misfit $\rho_i(m) = \sqrt{2 \phi_i(m)}$. -/
noncomputable def misfitSqrt (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ)
    (i : Fin N) (m : EuclideanSpace ℝ (Fin p)) : ℝ := Real.sqrt (2 * φ i m)
theorem misfitSqrt_def (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ)
    (i : Fin N) (m : EuclideanSpace ℝ (Fin p)) : misfitSqrt φ i m = Real.sqrt (2 * φ i m) := rfl
@[simp, grind =] theorem misfitSqrt_apply (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ)
    (i : Fin N) (m : EuclideanSpace ℝ (Fin p)) : misfitSqrt φ i m = Real.sqrt (2 * φ i m) := rfl

/-- Nonnegativity of `misfitSqrt φ i m`. -/
theorem misfitSqrt_nonneg (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ)
    (i : Fin N) (m : EuclideanSpace ℝ (Fin p)) : 0 ≤ misfitSqrt φ i m := Real.sqrt_nonneg _

/-- For least-squares misfits $\phi_i(m) = \frac{1}{2} \|r_i(m)\|^2$, $\rho_i(m) = \|r_i(m)\|$. -/
theorem misfitSqrt_experimentMisfit
    (G : Fin N → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (d : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin N) (m : EuclideanSpace ℝ (Fin p)) :
    misfitSqrt (experimentMisfit G d) i m = ‖residual G d i m‖ := by
  rw [misfitSqrt_def, experimentMisfit_def, ← mul_assoc]
  norm_num [Real.sqrt_sq (norm_nonneg (residual G d i m))]

/-- Stacked root-misfit vector $\boldsymbol{\rho}(m) = [\rho_1(m), \dots, \rho_N(m)]^\top$. -/
noncomputable def misfitSqrtVec (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ)
    (m : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i ↦ misfitSqrt φ i m)
theorem misfitSqrtVec_def (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ)
    (m : EuclideanSpace ℝ (Fin p)) :
    misfitSqrtVec φ m = WithLp.toLp 2 (fun i ↦ misfitSqrt φ i m) := rfl
@[simp, grind =] theorem misfitSqrtVec_ofLp_apply (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ)
    (m : EuclideanSpace ℝ (Fin p)) (i : Fin N) :
    (misfitSqrtVec φ m).ofLp i = misfitSqrt φ i m := rfl

/-- Reformulated loss `(1 / 2) * ‖misfitSqrtVec φ m‖ ^ 2 = empiricalMisfit φ m` when `0 ≤ φ i m`. -/
theorem half_norm_sq_misfitSqrtVec {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ}
    {m : EuclideanSpace ℝ (Fin p)} (hφ : ∀ i, 0 ≤ φ i m) :
    (1 / 2 : ℝ) * ‖misfitSqrtVec φ m‖ ^ 2 = empiricalMisfit φ m := by
  rw [EuclideanSpace.norm_sq_eq, empiricalMisfit_def]
  have hsum : (∑ i, ‖(misfitSqrtVec φ m).ofLp i‖ ^ 2) = ∑ i, 2 * φ i m :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [misfitSqrtVec_ofLp_apply, Real.norm_eq_abs, sq_abs, misfitSqrt_def,
        Real.sq_sqrt (mul_nonneg (by norm_num) (hφ i))]
  rw [hsum, ← Finset.mul_sum, ← mul_assoc]; norm_num

/-- Unconditional least-squares reformulation $\Phi(m) = \frac{1}{2} \|\boldsymbol{\rho}(m)\|^2$. -/
theorem dataMisfit_eq_half_norm_sq_misfitSqrtVec
    (G : Fin N → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (d : Fin N → EuclideanSpace ℝ (Fin n)) (m : EuclideanSpace ℝ (Fin p)) :
    dataMisfit G d m = (1 / 2 : ℝ) * ‖misfitSqrtVec (experimentMisfit G d) m‖ ^ 2 :=
  (half_norm_sq_misfitSqrtVec fun i ↦ experimentMisfit_nonneg G d i m).symm

/-- Row $i$ of the GOGN Jacobian: $\nabla \phi_i(m) / \sqrt{2 \phi_i(m)}$ when $\phi_i(m) > 0$,
and $0$ when $\phi_i(m) \le 0$. -/
noncomputable def gognRow (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ)
    (i : Fin N) (m : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  if φ i m ≤ 0 then 0 else (Real.sqrt (2 * φ i m))⁻¹ • ∇ (φ i) m
theorem gognRow_def (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ)
    (i : Fin N) (m : EuclideanSpace ℝ (Fin p)) :
    gognRow φ i m = if φ i m ≤ 0 then 0 else (Real.sqrt (2 * φ i m))⁻¹ • ∇ (φ i) m := rfl

/-- Evaluation of `gognRow φ i m` when `0 < φ i m`. -/
theorem gognRow_of_pos {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ}
    {i : Fin N} {m : EuclideanSpace ℝ (Fin p)} (hpos : 0 < φ i m) :
    gognRow φ i m = (Real.sqrt (2 * φ i m))⁻¹ • ∇ (φ i) m := by
  rw [gognRow_def]; split_ifs with hle <;> [linarith; rfl]

/-- Evaluation of `gognRow φ i m` when `φ i m ≤ 0`. -/
theorem gognRow_of_nonpos {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ}
    {i : Fin N} {m : EuclideanSpace ℝ (Fin p)} (hle : φ i m ≤ 0) :
    gognRow φ i m = 0 := by rw [gognRow_def]; split_ifs; rfl

/-- GOGN Jacobian matrix $J^{\mathrm{GO}}(m) \in \mathbb{R}^{N \times p}$ with rows `gognRow`. -/
noncomputable def gognJacobian (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ)
    (m : EuclideanSpace ℝ (Fin p)) : Matrix (Fin N) (Fin p) ℝ :=
  Matrix.of fun i j ↦ (gognRow φ i m).ofLp j
theorem gognJacobian_def (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ)
    (m : EuclideanSpace ℝ (Fin p)) :
    gognJacobian φ m = Matrix.of fun i j ↦ (gognRow φ i m).ofLp j := rfl
@[simp, grind =] theorem gognJacobian_apply (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ)
    (m : EuclideanSpace ℝ (Fin p)) (i : Fin N) (j : Fin p) :
    gognJacobian φ m i j = (gognRow φ i m).ofLp j := rfl

/-- Row `i` of `gognJacobian φ m` equals `(gognRow φ i m).ofLp`. -/
theorem gognJacobian_row_eq (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ)
    (m : EuclideanSpace ℝ (Fin p)) (i : Fin N) : gognJacobian φ m i = (gognRow φ i m).ofLp := rfl

/-- Chain-rule gradient of $\rho_i(m) = \sqrt{2 \phi_i(m)}$ when $\phi_i(m) > 0$. -/
theorem hasGradientAt_misfitSqrt {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ}
    {i : Fin N} {m : EuclideanSpace ℝ (Fin p)} (hdiff : DifferentiableAt ℝ (φ i) m)
    (hpos : 0 < φ i m) :
    HasGradientAt (misfitSqrt φ i) ((Real.sqrt (2 * φ i m))⁻¹ • ∇ (φ i) m) m := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsqrt := Real.hasDerivAt_sqrt (ne_of_gt (mul_pos two_pos hpos))
  have hinner : HasFDerivAt (fun x ↦ 2 * φ i x) ((2 : ℝ) • fderiv ℝ (φ i) m) m := by
    simpa only [smul_eq_mul] using hdiff.hasFDerivAt.const_mul (2 : ℝ)
  have hclm : (1 / (2 * Real.sqrt (2 * φ i m))) • ((2 : ℝ) • fderiv ℝ (φ i) m) =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)))
        ((Real.sqrt (2 * φ i m))⁻¹ • ∇ (φ i) m) := by
    rw [smul_smul, show (1 / (2 * Real.sqrt (2 * φ i m))) * 2 = (Real.sqrt (2 * φ i m))⁻¹ by
      field_simp, map_smul, toDual_gradient]
  exact hclm ▸ hsqrt.comp_hasFDerivAt m hinner

/-- When `φ i` is differentiable at `m` and `0 < φ i m`, `∇ (misfitSqrt φ i) m = gognRow φ i m`. -/
theorem gradient_misfitSqrt_eq_gognRow {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ}
    {i : Fin N} {m : EuclideanSpace ℝ (Fin p)} (hdiff : DifferentiableAt ℝ (φ i) m)
    (hpos : 0 < φ i m) : ∇ (misfitSqrt φ i) m = gognRow φ i m := by
  rw [(hasGradientAt_misfitSqrt hdiff hpos).gradient, gognRow_of_pos hpos]

/-- Product identity $\nabla \phi_i(m) = \rho_i(m) \nabla \rho_i(m)$ when $\phi_i(m) > 0$. -/
theorem gradient_misfit_eq_misfitSqrt_smul {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ}
    {i : Fin N} {m : EuclideanSpace ℝ (Fin p)} (hdiff : DifferentiableAt ℝ (φ i) m)
    (hpos : 0 < φ i m) : ∇ (φ i) m = misfitSqrt φ i m • ∇ (misfitSqrt φ i) m := by
  have hsqrt_ne : Real.sqrt (2 * φ i m) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (mul_pos two_pos hpos))
  rw [(hasGradientAt_misfitSqrt hdiff hpos).gradient, misfitSqrt_def, smul_smul,
    mul_inv_cancel₀ hsqrt_ne, one_smul]

/-- Forward Jacobian of `misfitSqrtVec φ` equals `gognJacobian φ m` when `∀ i, 0 < φ i m`. -/
theorem forwardJacobian_misfitSqrtVec_eq_gognJacobian
    {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ} {m : EuclideanSpace ℝ (Fin p)}
    (hdiff : ∀ i, DifferentiableAt ℝ (φ i) m) (hpos : ∀ i, 0 < φ i m) :
    DifferentiableAt ℝ (misfitSqrtVec φ) m ∧
      forwardJacobian (misfitSqrtVec φ) m = gognJacobian φ m := by
  let L_toLp := (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toContinuousLinearMap
  have hpi : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin p) ↦ fun i : Fin N ↦ misfitSqrt φ i x)
      (ContinuousLinearMap.pi fun i ↦
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))) (gognRow φ i m)) m := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    have hgrad := hasGradientAt_misfitSqrt (hdiff i) (hpos i)
    rw [← gognRow_of_pos (hpos i)] at hgrad; exact hgrad.hasFDerivAt
  have hvec : HasFDerivAt (misfitSqrtVec φ)
      (L_toLp.comp (ContinuousLinearMap.pi fun i ↦
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))) (gognRow φ i m))) m :=
    L_toLp.hasFDerivAt.comp m hpi
  refine ⟨hvec.differentiableAt, ?_⟩
  ext i j
  rw [forwardJacobian_apply, gognJacobian_apply, hvec.fderiv, ContinuousLinearMap.comp_apply]
  change (WithLp.toLp 2 ((ContinuousLinearMap.pi fun k ↦
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))) (gognRow φ k m))
    (EuclideanSpace.single j (1 : ℝ)))).ofLp i = (gognRow φ i m).ofLp j
  simp [ContinuousLinearMap.pi_apply, InnerProductSpace.toDual_apply_apply,
    EuclideanSpace.inner_single_right]

/-- Gradient-recovery identity `(gognJacobian φ m)ᵀ *ᵥ (misfitSqrtVec φ m).ofLp = ∑ i, ∇ (φ i) m`.
-/
theorem gognJacobian_transpose_mulVec_misfitSqrtVec
    {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ} {m : EuclideanSpace ℝ (Fin p)}
    (hzero : ∀ i, φ i m ≤ 0 → ∇ (φ i) m = 0) :
    (gognJacobian φ m)ᵀ *ᵥ (misfitSqrtVec φ m).ofLp = ∑ i, (∇ (φ i) m).ofLp := by
  ext j; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, gognJacobian_apply,
    misfitSqrtVec_ofLp_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hle : φ i m ≤ 0
  · simp [gognRow_of_nonpos hle, hzero i hle]
  · have hpos : 0 < φ i m := not_le.mp hle
    have hsqrt_ne := ne_of_gt (Real.sqrt_pos.mpr (mul_pos two_pos hpos))
    rw [gognRow_of_pos hpos, misfitSqrt_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      mul_comm, ← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul]

/-- Unconditional least-squares gradient-recovery identity at arbitrary points. -/
theorem lsGognJacobian_transpose_mulVec_misfitSqrtVec
    {G : Fin N → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    (d : Fin N → EuclideanSpace ℝ (Fin n)) {m : EuclideanSpace ℝ (Fin p)}
    (hG : ∀ i, DifferentiableAt ℝ (G i) m) :
    (gognJacobian (experimentMisfit G d) m)ᵀ *ᵥ
        (misfitSqrtVec (experimentMisfit G d) m).ofLp =
      ∑ i, (∇ (experimentMisfit G d i) m).ofLp := by
  refine gognJacobian_transpose_mulVec_misfitSqrtVec fun i hle ↦ ?_
  have heq0 := le_antisymm hle (experimentMisfit_nonneg G d i m)
  have hres0 : residual G d i m = 0 :=
    sub_eq_zero.mpr ((experimentMisfit_eq_zero_iff G d i m).mp heq0)
  rw [gradient_experimentMisfit d (hG i), hres0, WithLp.ofLp_zero, Matrix.mulVec_zero,
    WithLp.toLp_zero]

/-- Outer-product sum $J^{\mathrm{GO}}(m)^\top J^{\mathrm{GO}}(m) = \sum_i g_i(m) g_i(m)^\top$. -/
theorem gognJacobian_transpose_mul_self (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ)
    (m : EuclideanSpace ℝ (Fin p)) : (gognJacobian φ m)ᵀ * gognJacobian φ m =
      ∑ i, Matrix.vecMulVec (gognRow φ i m).ofLp (gognRow φ i m).ofLp :=
  PaperLib.Optimization.transpose_mul_eq_sum_rows (gognJacobian φ m)

/-- Positive semidefiniteness of $J^{\mathrm{GO}}(m)^\top J^{\mathrm{GO}}(m)$. -/
theorem gognJacobian_gram_posSemidef (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ)
    (m : EuclideanSpace ℝ (Fin p)) : ((gognJacobian φ m)ᵀ * gognJacobian φ m).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (gognJacobian φ m)

/-- Upper quadratic-form bound on `(gognJacobian φ m)ᵀ * gognJacobian φ m`. -/
theorem gognJacobian_gram_quadForm_le_sum_norm_sq (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ)
    (m : EuclideanSpace ℝ (Fin p)) (v : Fin p → ℝ) :
    v ⬝ᵥ (((gognJacobian φ m)ᵀ * gognJacobian φ m) *ᵥ v) ≤
      (∑ i, ‖gognRow φ i m‖ ^ 2) * (v ⬝ᵥ v) := by
  let vE : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 v
  have hv_norm : ‖vE‖ ^ 2 = v ⬝ᵥ v := by
    rw [EuclideanSpace.norm_sq_eq]; simp [vE, dotProduct, sq]
  have hgram : v ⬝ᵥ (((gognJacobian φ m)ᵀ * gognJacobian φ m) *ᵥ v) =
      ∑ i, ⟪gognRow φ i m, vE⟫_ℝ ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrow : (gognJacobian φ m *ᵥ v) i = ⟪gognRow φ i m, vE⟫_ℝ := by
      simp [Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, vE, mul_comm]
    rw [hrow, sq]
  rw [hgram, ← hv_norm, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcs := abs_real_inner_le_norm (gognRow φ i m) vE
  have hsq : |⟪gognRow φ i m, vE⟫_ℝ| ^ 2 ≤ (‖gognRow φ i m‖ * ‖vE‖) ^ 2 := by
    nlinarith [abs_nonneg ⟪gognRow φ i m, vE⟫_ℝ]
  rw [sq_abs, mul_pow] at hsq; exact hsq

/-- Uniform row-norm bound `‖gognRow (experimentMisfit G d) i m‖ ≤ ‖fderiv ℝ (G i) m‖`
holding unconditionally for all `m` (including zero-residual points). -/
theorem norm_gognRow_experimentMisfit_le
    {G : Fin N → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    (d : Fin N → EuclideanSpace ℝ (Fin n)) {i : Fin N} {m : EuclideanSpace ℝ (Fin p)}
    (hG : DifferentiableAt ℝ (G i) m) :
    ‖gognRow (experimentMisfit G d) i m‖ ≤ ‖fderiv ℝ (G i) m‖ := by
  by_cases hle : experimentMisfit G d i m ≤ 0
  · rw [gognRow_of_nonpos hle, norm_zero]; exact norm_nonneg _
  · have hpos : 0 < experimentMisfit G d i m := not_le.mp hle
    have hsqrt_eq : Real.sqrt (2 * experimentMisfit G d i m) = ‖residual G d i m‖ := by
      simpa only [misfitSqrt_def] using misfitSqrt_experimentMisfit G d i m
    have hr_pos : 0 < ‖residual G d i m‖ := hsqrt_eq ▸ Real.sqrt_pos.mpr (mul_pos two_pos hpos)
    rw [gognRow_of_pos hpos, gradient_experimentMisfit d hG, hsqrt_eq]
    let gRow : EuclideanSpace ℝ (Fin p) :=
      ‖residual G d i m‖⁻¹ • WithLp.toLp 2 ((forwardJacobian (G i) m)ᵀ *ᵥ (residual G d i m).ofLp)
    change ‖gRow‖ ≤ ‖fderiv ℝ (G i) m‖
    by_cases hg0 : gRow = 0
    · rw [hg0, norm_zero]; exact norm_nonneg _
    · have hg_pos : 0 < ‖gRow‖ := norm_pos_iff.mpr hg0
      have hdot : ⟪gRow, gRow⟫_ℝ = ‖residual G d i m‖⁻¹ *
          (gRow.ofLp ⬝ᵥ ((forwardJacobian (G i) m)ᵀ *ᵥ (residual G d i m).ofLp)) := by
        change ⟪gRow, ‖residual G d i m‖⁻¹ •
          WithLp.toLp 2 ((forwardJacobian (G i) m)ᵀ *ᵥ (residual G d i m).ofLp)⟫_ℝ = _
        rw [inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          WithLp.ofLp_toLp, dotProduct_comm]
      have hinner : ‖gRow‖ ^ 2 ≤ ‖fderiv ℝ (G i) m‖ * ‖gRow‖ :=
        calc ‖gRow‖ ^ 2 = ⟪gRow, gRow⟫_ℝ := (real_inner_self_eq_norm_sq gRow).symm
          _ = ‖residual G d i m‖⁻¹ * ⟪residual G d i m, fderiv ℝ (G i) m gRow⟫_ℝ := by
              rw [hdot, dotProduct_forwardJacobian_transpose_mulVec]
          _ ≤ ‖residual G d i m‖⁻¹ * (‖residual G d i m‖ * ‖fderiv ℝ (G i) m gRow‖) :=
              mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (inv_nonneg.mpr hr_pos.le)
          _ = ‖fderiv ℝ (G i) m gRow‖ := inv_mul_cancel_left₀ (ne_of_gt hr_pos) _
          _ ≤ ‖fderiv ℝ (G i) m‖ * ‖gRow‖ := ContinuousLinearMap.le_opNorm _ _
      nlinarith

/-- GOGN Hessian `(gognJacobian φ m)ᵀ * gognJacobian φ m + Optimization.hessianMatrix R m`. -/
noncomputable def gognHessian (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ)
    (R : EuclideanSpace ℝ (Fin p) → ℝ) (m : EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  (gognJacobian φ m)ᵀ * gognJacobian φ m + Optimization.hessianMatrix R m
theorem gognHessian_def (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ)
    (R : EuclideanSpace ℝ (Fin p) → ℝ) (m : EuclideanSpace ℝ (Fin p)) : gognHessian φ R m =
      (gognJacobian φ m)ᵀ * gognJacobian φ m + Optimization.hessianMatrix R m := rfl
@[simp, grind =] theorem gognHessian_apply (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ)
    (R : EuclideanSpace ℝ (Fin p) → ℝ) (m : EuclideanSpace ℝ (Fin p)) (j k : Fin p) :
    gognHessian φ R m j k =
      ((gognJacobian φ m)ᵀ * gognJacobian φ m) j k + Optimization.hessianMatrix R m j k := rfl

/-- Symmetry of `gognHessian φ R m` when `R` is $C^2$ at `m`. -/
theorem gognHessian_isSymm (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ)
    {R : EuclideanSpace ℝ (Fin p) → ℝ} {m : EuclideanSpace ℝ (Fin p)}
    (hR : ContDiffAt ℝ 2 R m) : (gognHessian φ R m).IsSymm := by
  rw [gognHessian_def]
  have hgram : ((gognJacobian φ m)ᵀ * gognJacobian φ m).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  exact hgram.add (Optimization.hessianMatrix_isSymm hR)

/-- Positive definiteness of `gognHessian φ R m` when `(Optimization.hessianMatrix R m).PosDef`. -/
theorem gognHessian_posDef (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ)
    {R : EuclideanSpace ℝ (Fin p) → ℝ} {m : EuclideanSpace ℝ (Fin p)}
    (hR : (Optimization.hessianMatrix R m).PosDef) : (gognHessian φ R m).PosDef := by
  rw [gognHessian_def, add_comm]; exact hR.add_posSemidef (gognJacobian_gram_posSemidef φ m)

/-- Invertibility of `gognHessian φ R m` when `(Optimization.hessianMatrix R m).PosDef`. -/
theorem gognHessian_isUnit (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ)
    {R : EuclideanSpace ℝ (Fin p) → ℝ} {m : EuclideanSpace ℝ (Fin p)}
    (hR : (Optimization.hessianMatrix R m).PosDef) : IsUnit (gognHessian φ R m) :=
  (gognHessian_posDef φ hR).isUnit

/-- GOGN search direction $p^{\mathrm{GO}}(m) = -(H^{\mathrm{GO}}(m))^{-1} \nabla F(m)$. -/
noncomputable def gognStep (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ)
    (R : EuclideanSpace ℝ (Fin p) → ℝ) (m : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (-(gognHessian φ R m)⁻¹ *ᵥ (∇ (empiricalObjective φ R) m).ofLp)
theorem gognStep_def (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ)
    (R : EuclideanSpace ℝ (Fin p) → ℝ) (m : EuclideanSpace ℝ (Fin p)) : gognStep φ R m =
      WithLp.toLp 2 (-(gognHessian φ R m)⁻¹ *ᵥ (∇ (empiricalObjective φ R) m).ofLp) := rfl
@[simp, grind =] theorem gognStep_ofLp (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ)
    (R : EuclideanSpace ℝ (Fin p) → ℝ) (m : EuclideanSpace ℝ (Fin p)) :
    (gognStep φ R m).ofLp = -(gognHessian φ R m)⁻¹ *ᵥ (∇ (empiricalObjective φ R) m).ofLp := rfl

/-- Normal-equation identity $H^{\mathrm{GO}}(m) p^{\mathrm{GO}}(m) = -\nabla F(m)$. -/
theorem gognHessian_mulVec_gognStep (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ)
    {R : EuclideanSpace ℝ (Fin p) → ℝ} {m : EuclideanSpace ℝ (Fin p)}
    (hR : (Optimization.hessianMatrix R m).PosDef) :
    gognHessian φ R m *ᵥ (gognStep φ R m).ofLp = -(∇ (empiricalObjective φ R) m).ofLp := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (gognHessian_isUnit φ hR)
  rw [gognStep_ofLp, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Gradient-Only Gauss–Newton parameter update $m + \alpha \, p^{\mathrm{GO}}(m)$. -/
noncomputable def gognUpdate (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ)
    (R : EuclideanSpace ℝ (Fin p) → ℝ) (m : EuclideanSpace ℝ (Fin p)) (α : ℝ) :
    EuclideanSpace ℝ (Fin p) := m + α • gognStep φ R m
theorem gognUpdate_def (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ)
    (R : EuclideanSpace ℝ (Fin p) → ℝ) (m : EuclideanSpace ℝ (Fin p)) (α : ℝ) :
    gognUpdate φ R m α = m + α • gognStep φ R m := rfl
@[simp, grind =] theorem gognUpdate_apply (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ)
    (R : EuclideanSpace ℝ (Fin p) → ℝ) (m : EuclideanSpace ℝ (Fin p)) (α : ℝ) :
    gognUpdate φ R m α = m + α • gognStep φ R m := rfl

/-- Equivalence between the GOGN quadratic subproblem and the explicit step `gognStep`. -/
theorem isMinOn_gognQuadSubproblem_iff {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ}
    {R : EuclideanSpace ℝ (Fin p) → ℝ} {m : EuclideanSpace ℝ (Fin p)}
    (hφ : ∀ i, DifferentiableAt ℝ (φ i) m) (hR2 : ContDiffAt ℝ 2 R m)
    (hRpos : (Optimization.hessianMatrix R m).PosDef) (v : EuclideanSpace ℝ (Fin p)) :
    IsMinOn (quadSubproblemObj (∇ (empiricalMisfit φ) m + ∇ R m) (gognHessian φ R m)) univ v ↔
      v = gognStep φ R m := by
  have hgrad : ∇ (empiricalMisfit φ) m + ∇ R m = ∇ (empiricalObjective φ R) m := by
    rw [gradient_empiricalMisfit hφ,
      gradient_empiricalObjective hφ (hR2.differentiableAt (by norm_num))]
  rw [hgrad, isMinOn_quadSubproblemObj_iff _ (gognHessian_posDef φ hRpos), gognStep_def]

/-- Unique global solvability of the GOGN quadratic subproblem. -/
theorem existsUnique_isMinOn_gognQuadSubproblem {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ}
    {R : EuclideanSpace ℝ (Fin p) → ℝ} {m : EuclideanSpace ℝ (Fin p)}
    (hφ : ∀ i, DifferentiableAt ℝ (φ i) m) (hR2 : ContDiffAt ℝ 2 R m)
    (hRpos : (Optimization.hessianMatrix R m).PosDef) :
    ∃! v : EuclideanSpace ℝ (Fin p),
      IsMinOn (quadSubproblemObj (∇ (empiricalMisfit φ) m + ∇ R m) (gognHessian φ R m)) univ v :=
  ⟨gognStep φ R m, (isMinOn_gognQuadSubproblem_iff hφ hR2 hRpos _).mpr rfl,
    fun v hv ↦ (isMinOn_gognQuadSubproblem_iff hφ hR2 hRpos v).mp hv⟩

/-! ### 6. Least-Squares GOGN Specializations -/

section LeastSquaresGOGN
variable (G : Fin N → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
  (d : Fin N → EuclideanSpace ℝ (Fin n)) (R : EuclideanSpace ℝ (Fin p) → ℝ)

/-- GOGN Jacobian specialized to nonlinear least-squares misfits. -/
noncomputable def lsGognJacobian (m : EuclideanSpace ℝ (Fin p)) : Matrix (Fin N) (Fin p) ℝ :=
  gognJacobian (experimentMisfit G d) m
theorem lsGognJacobian_def (m : EuclideanSpace ℝ (Fin p)) :
    lsGognJacobian G d m = gognJacobian (experimentMisfit G d) m := rfl
@[simp, grind =] theorem lsGognJacobian_eq_gognJacobian (m : EuclideanSpace ℝ (Fin p)) :
    lsGognJacobian G d m = gognJacobian (experimentMisfit G d) m := rfl
/-- GOGN Hessian specialized to nonlinear least-squares misfits. -/
noncomputable def lsGognHessian (m : EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  gognHessian (experimentMisfit G d) R m
theorem lsGognHessian_def (m : EuclideanSpace ℝ (Fin p)) :
    lsGognHessian G d R m = gognHessian (experimentMisfit G d) R m := rfl
@[simp, grind =] theorem lsGognHessian_eq_gognHessian (m : EuclideanSpace ℝ (Fin p)) :
    lsGognHessian G d R m = gognHessian (experimentMisfit G d) R m := rfl
/-- GOGN step specialized to nonlinear least-squares misfits. -/
noncomputable def lsGognStep (m : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  gognStep (experimentMisfit G d) R m
theorem lsGognStep_def (m : EuclideanSpace ℝ (Fin p)) :
    lsGognStep G d R m = gognStep (experimentMisfit G d) R m := rfl
@[simp, grind =] theorem lsGognStep_eq_gognStep (m : EuclideanSpace ℝ (Fin p)) :
    lsGognStep G d R m = gognStep (experimentMisfit G d) R m := rfl
/-- GOGN parameter update specialized to nonlinear least-squares misfits. -/
noncomputable def lsGognUpdate (m : EuclideanSpace ℝ (Fin p)) (α : ℝ) :
    EuclideanSpace ℝ (Fin p) := gognUpdate (experimentMisfit G d) R m α
theorem lsGognUpdate_def (m : EuclideanSpace ℝ (Fin p)) (α : ℝ) :
    lsGognUpdate G d R m α = gognUpdate (experimentMisfit G d) R m α := rfl
@[simp, grind =] theorem lsGognUpdate_eq_gognUpdate (m : EuclideanSpace ℝ (Fin p)) (α : ℝ) :
    lsGognUpdate G d R m α = gognUpdate (experimentMisfit G d) R m α := rfl
end LeastSquaresGOGN
end GOGN

end Papers.arxiv_2603_06899
