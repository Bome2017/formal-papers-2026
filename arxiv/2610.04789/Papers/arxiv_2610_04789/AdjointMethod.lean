

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Solmaz Kia, "From Inverse Problems to
   Adjoint Gradients: A Discrete, Implementation-Oriented Tutorial on PDE-Constrained
   Optimization", arXiv:2610.04789v1, https://arxiv.org/abs/2610.04789v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.AdjointSensitivity.FirstOrder
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Discrete Adjoint Method for PDE-Constrained Optimization

This module formalizes Section 3 (`sec:adjoint`) of Solmaz Kia,
*From Inverse Problems to Adjoint Gradients: A Discrete, Implementation-Oriented Tutorial on
PDE-Constrained Optimization* (`arXiv:2610.04789v1`, `Tutorial.tex`).

## Main declarations

* `DiscreteAdjoint.linearizedDescentFunctional`,
  `DiscreteAdjoint.linearizedDescentFunctional_eq_reducedGrad_dotProduct`,
  `DiscreteAdjoint.adjointSteepestDescentDir`,
  `DiscreteAdjoint.adjointSteepestDescentDir_eq_neg_adjointGrad`,
  `DiscreteAdjoint.linearizedDescentFunctional_adjointSteepestDescentDir_nonpos`,
  `DiscreteAdjoint.linearizedDescentFunctional_adjointSteepestDescentDir_lt_zero`:
  first-order Taylor perturbation, descent condition, state-perturbation elimination, and the
  adjoint steepest descent direction.
* `DiscreteAdjoint.reducedObjective`,
  `DiscreteAdjoint.coordGrad_reducedObjective_eq_inverseForm`,
  `DiscreteAdjoint.exists_implicitReducedObj_grad`:
  reduced objective along an implicit state branch, inverse-transpose reduced gradient identity,
  and local smooth implicit state reduction with strict descent for small positive step sizes.
* `DiscreteAdjoint.forwardSensitivityCol`,
  `DiscreteAdjoint.partialJacX_mulVec_forwardSensitivityCol`,
  `DiscreteAdjoint.forwardSensitivityCol_eq_col_sensitivityMatrix`,
  `DiscreteAdjoint.coordGrad_reducedObjective_apply_eq_forwardSensitivity`,
  `DiscreteAdjoint.forwardSensitivity_adjoint_duality`,
  `DiscreteAdjoint.coordGrad_reducedObjective_eq_adjoint`:
  forward-sensitivity column equations and equivalence between the $m$-solve forward-sensitivity
  method and the single-solve adjoint-state method.
* `DiscreteAdjoint.exampleConstraint`, `DiscreteAdjoint.exampleObjective`,
  `DiscreteAdjoint.example_forwardSensitivity_eq_adjoint`,
  `DiscreteAdjoint.exists_implicitReducedObj_grad_example`:
  concrete nonlinear `Fin 2 × Fin 2` witness verifying the adjoint multiplier, forward-vs-adjoint
  duality, nonzero steepest descent direction, and strict objective decrease.

## Source correspondence

Corresponds to `Tutorial.tex`, Section 3 (`sec:adjoint`):
* First-order Taylor expansions and (`eq:descent`):
  `linearizedDescentFunctional`, `isLittleO_objective_sub_linearizedDescentFunctional`,
  `isLittleO_constraint_sub_linearized`, `exists_pos_forall_mem_Ioc_objective_lt`,
  `isForwardTangent_iff_eq_neg_inv_mulVec`,
  `linearizedDescentFunctional_eq_reducedGrad_dotProduct`,
  `linearizedDescentFunctional_nonpos_iff`.
* Steepest descent direction (`eq::descent`):
  `adjointSteepestDescentDir`, `adjointSteepestDescentDir_eq_neg_adjointGrad`,
  `linearizedDescentFunctional_adjointSteepestDescentDir_nonpos`,
  `linearizedDescentFunctional_adjointSteepestDescentDir_lt_zero`.
* Reduced objective and implicit gradient (`eq:reduced_grad1`), (`eq::g_reduced`):
  `reducedObjective`, `coordGrad_reducedObjective_eq_chainRule`,
  `coordGrad_reducedObjective_eq_inverseForm`,
  `adjointSteepestDescentDir_eq_neg_coordGrad_reducedObjective`,
  `exists_implicitReducedObj_grad`.
* Forward sensitivity vs. adjoint state (`eq::adjoint_eq`), (`eq:reduced_grad2`):
  `forwardSensitivityCol`, `partialJacX_mulVec_forwardSensitivityCol`,
  `forwardSensitivityCol_eq_col_sensitivityMatrix`,
  `coordGrad_reducedObjective_apply_eq_forwardSensitivity`,
  `forwardSensitivity_adjoint_duality`, `coordGrad_reducedObjective_eq_adjoint`,
  `isFirstOrderAdjoint_iff_eq_neg_inv_transpose`.
-/

@[expose] public section

namespace Papers.arxiv_2610_04789

namespace DiscreteAdjoint

open AdjointSensitivity Asymptotics Filter Set Topology
open scoped ContDiff Matrix

/-! ### 1. First-Order Taylor Perturbation and Descent Condition -/

section TaylorAndDescent

variable {XIdx UIdx : Type*}

/-- Linearized first-order variation `(∂J/∂x)ᵀ Δx + (∂J/∂p)ᵀ Δp` of an objective `J(x, p)`. -/
noncomputable def linearizedDescentFunctional [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    (J : (XIdx → ℝ) → (UIdx → ℝ) → ℝ)
    (x : XIdx → ℝ) (p : UIdx → ℝ) (dx : XIdx → ℝ) (dp : UIdx → ℝ) : ℝ :=
  partialGradX J x p ⬝ᵥ dx + partialGradU J x p ⬝ᵥ dp

lemma linearizedDescentFunctional_def [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    (J : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) (x : XIdx → ℝ) (p : UIdx → ℝ) :
    linearizedDescentFunctional J x p =
      fun dx dp ↦ partialGradX J x p ⬝ᵥ dx + partialGradU J x p ⬝ᵥ dp := rfl

@[simp, grind =] lemma linearizedDescentFunctional_apply [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    (J : (XIdx → ℝ) → (UIdx → ℝ) → ℝ)
    (x : XIdx → ℝ) (p : UIdx → ℝ) (dx : XIdx → ℝ) (dp : UIdx → ℝ) :
    linearizedDescentFunctional J x p dx dp =
      partialGradX J x p ⬝ᵥ dx + partialGradU J x p ⬝ᵥ dp := rfl

/-- The joint Fréchet derivative of `J` evaluated at `(dx, dp)` equals
`linearizedDescentFunctional J x p dx dp`. -/
theorem fderiv_uncurry_eq_linearizedDescentFunctional [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {J : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {x : XIdx → ℝ} {p : UIdx → ℝ}
    (hJ_diff : DifferentiableAt ℝ (Function.uncurry J) (x, p))
    (dx : XIdx → ℝ) (dp : UIdx → ℝ) :
    fderiv ℝ (Function.uncurry J) (x, p) (dx, dp) =
      linearizedDescentFunctional J x p dx dp := by
  rw [linearizedDescentFunctional_apply, fderiv_uncurry_scalar hJ_diff]

/-- First-order Taylor expansion of `J` around `(x, p)`:
`J(x + Δx, p + Δp) - J(x, p) - linearizedDescentFunctional J x p Δx Δp = o(‖(Δx, Δp)‖)`. -/
theorem isLittleO_objective_sub_linearizedDescentFunctional [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {J : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {x : XIdx → ℝ} {p : UIdx → ℝ}
    (hJ_diff : DifferentiableAt ℝ (Function.uncurry J) (x, p)) :
    (fun z : (XIdx → ℝ) × (UIdx → ℝ) ↦
      J (x + z.1) (p + z.2) - J x p - linearizedDescentFunctional J x p z.1 z.2)
      =o[𝓝 (0, 0)] id := by
  have hlo := hasFDerivAt_iff_isLittleO_nhds_zero.mp hJ_diff.hasFDerivAt
  refine hlo.congr_left fun z ↦ ?_
  simp [Function.uncurry, fderiv_uncurry_eq_linearizedDescentFunctional hJ_diff]

/-- First-order Taylor expansion of the state residual `F` around a feasible point `F x p = 0`:
`F(x + Δx, p + Δp) - (∂F/∂x · Δx + ∂F/∂p · Δp) = o(‖(Δx, Δp)‖)`. -/
theorem isLittleO_constraint_sub_linearized [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {F : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)} {x : XIdx → ℝ} {p : UIdx → ℝ}
    (hzero : F x p = 0)
    (hF_diff : DifferentiableAt ℝ (Function.uncurry F) (x, p)) :
    (fun z : (XIdx → ℝ) × (UIdx → ℝ) ↦
      F (x + z.1) (p + z.2) - (partialJacX F x p *ᵥ z.1 + partialJacU F x p *ᵥ z.2))
      =o[𝓝 (0, 0)] id := by
  have hlo := hasFDerivAt_iff_isLittleO_nhds_zero.mp hF_diff.hasFDerivAt
  refine hlo.congr_left fun z ↦ ?_
  simp [Function.uncurry, hzero, fderiv_uncurry_vec hF_diff]

/-- If the linearized objective variation along `(dx, dp)` is strictly negative at `(x, p)`,
then sufficiently small positive steps decrease `J`. -/
theorem exists_pos_forall_mem_Ioc_objective_lt [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {J : (XIdx → ℝ) → (UIdx → ℝ) → ℝ}
    {x : XIdx → ℝ} {p : UIdx → ℝ} {dx : XIdx → ℝ} {dp : UIdx → ℝ}
    (hJ_diff : DifferentiableAt ℝ (Function.uncurry J) (x, p))
    (hneg : linearizedDescentFunctional J x p dx dp < 0) :
    ∃ αMax > 0, ∀ α ∈ Set.Ioc (0 : ℝ) αMax, J (x + α • dx) (p + α • dp) < J x p := by
  let ψ : ℝ → ℝ := fun α ↦ J (x + α • dx) (p + α • dp)
  have hline : HasDerivAt (fun α : ℝ ↦ (x + α • dx, p + α • dp)) (dx, dp) (0 : ℝ) := by
    have h1 : HasDerivAt (fun α : ℝ ↦ x + α • dx) dx (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dx).const_add x
    have h2 : HasDerivAt (fun α : ℝ ↦ p + α • dp) dp (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dp).const_add p
    exact h1.prodMk h2
  have hψ : HasDerivAt ψ (linearizedDescentFunctional J x p dx dp) (0 : ℝ) := by
    have hcomp : HasDerivAt (fun α : ℝ ↦ Function.uncurry J (x + α • dx, p + α • dp))
        (fderiv ℝ (Function.uncurry J) (x, p) (dx, dp)) (0 : ℝ) :=
      (hJ_diff.hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    simpa [ψ, Function.uncurry, fderiv_uncurry_eq_linearizedDescentFunctional hJ_diff] using hcomp
  have htend := hψ.tendsto_slope_zero_right
  have hev : ∀ᶠ α in 𝓝[>] (0 : ℝ), α⁻¹ * (ψ α - ψ 0) < 0 := by
    simpa only [zero_add, smul_eq_mul] using htend.eventually (Iio_mem_nhds hneg)
  obtain ⟨αMax, hαMax_pos, hIoc⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hev
  refine ⟨αMax, hαMax_pos, fun α hα ↦ ?_⟩
  have hslope : α⁻¹ * (ψ α - ψ 0) < 0 := hIoc hα
  have hdiff_neg : ψ α - ψ 0 < 0 := by
    nlinarith [hα.1, inv_pos.mpr hα.1, hslope]
  have hψ0 : ψ 0 = J x p := by simp [ψ]
  linarith

/-- Linearized constraint relation: when `∂F/∂x` is invertible, `IsForwardTangent F x p dp dx`
holds if and only if `dx = -(∂F/∂x)⁻¹ (∂F/∂p · dp)`. -/
theorem isForwardTangent_iff_eq_neg_inv_mulVec [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {F : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)} {x : XIdx → ℝ} {p dp : UIdx → ℝ} {dx : XIdx → ℝ}
    (hJac : IsUnit (partialJacX F x p)) :
    IsForwardTangent F x p dp dx ↔
      dx = -(partialJacX F x p)⁻¹ *ᵥ (partialJacU F x p *ᵥ dp) := by
  rw [← eq_sensitivityMatrix_mulVec_iff_isForwardTangent hJac, sensitivityMatrix_def,
    Matrix.mulVec_mulVec]

/-- Eliminating the induced state perturbation `dx` from `linearizedDescentFunctional` yields the
reduced gradient inner product `(-(∂F/∂p)ᵀ (∂F/∂x)⁻ᵀ ∂J/∂x + ∂J/∂p) ⬝ᵥ dp`. -/
theorem linearizedDescentFunctional_eq_reducedGrad_dotProduct [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    (J : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) {F : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)}
    {x : XIdx → ℝ} {p dp : UIdx → ℝ} {dx : XIdx → ℝ}
    (htan : IsForwardTangent F x p dp dx) (hJac : IsUnit (partialJacX F x p)) :
    linearizedDescentFunctional J x p dx dp =
      (-(partialJacU F x p)ᵀ *ᵥ ((partialJacX F x p)ᵀ)⁻¹ *ᵥ partialGradX J x p +
        partialGradU J x p) ⬝ᵥ dp := by
  have hdx : dx = sensitivityMatrix F x p *ᵥ dp :=
    (eq_sensitivityMatrix_mulVec_iff_isForwardTangent hJac).mpr htan
  have h1 : partialGradX J x p ⬝ᵥ (sensitivityMatrix F x p *ᵥ dp) =
      (-(partialJacU F x p)ᵀ *ᵥ ((partialJacX F x p)ᵀ)⁻¹ *ᵥ partialGradX J x p) ⬝ᵥ dp := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, sensitivityMatrix_def,
      Matrix.neg_mul, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
    simp only [Matrix.neg_mul, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
  rw [linearizedDescentFunctional_apply, hdx, h1, add_dotProduct]

/-- Reduced-gradient equivalence for the first-order descent condition. -/
theorem linearizedDescentFunctional_nonpos_iff [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    (J : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) {F : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)}
    {x : XIdx → ℝ} {p dp : UIdx → ℝ} {dx : XIdx → ℝ}
    (htan : IsForwardTangent F x p dp dx) (hJac : IsUnit (partialJacX F x p)) :
    linearizedDescentFunctional J x p dx dp ≤ 0 ↔
      (-(partialJacU F x p)ᵀ *ᵥ ((partialJacX F x p)ᵀ)⁻¹ *ᵥ partialGradX J x p +
        partialGradU J x p) ⬝ᵥ dp ≤ 0 := by
  rw [linearizedDescentFunctional_eq_reducedGrad_dotProduct J htan hJac]

/-- Adjoint steepest descent direction
`d = -(-(∂F/∂p)ᵀ (∂F/∂x)⁻ᵀ ∂J/∂x + ∂J/∂p)` in parameter space. -/
noncomputable def adjointSteepestDescentDir [Fintype XIdx] [DecidableEq XIdx] [DecidableEq UIdx]
    (J : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) (F : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ))
    (x : XIdx → ℝ) (p : UIdx → ℝ) : UIdx → ℝ :=
  -(-(partialJacU F x p)ᵀ *ᵥ ((partialJacX F x p)ᵀ)⁻¹ *ᵥ partialGradX J x p +
    partialGradU J x p)

lemma adjointSteepestDescentDir_def [Fintype XIdx] [DecidableEq XIdx] [DecidableEq UIdx]
    (J : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) (F : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ))
    (x : XIdx → ℝ) (p : UIdx → ℝ) :
    adjointSteepestDescentDir J F x p =
      -(-(partialJacU F x p)ᵀ *ᵥ ((partialJacX F x p)ᵀ)⁻¹ *ᵥ partialGradX J x p +
        partialGradU J x p) := rfl

@[simp, grind =] lemma adjointSteepestDescentDir_apply [Fintype XIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    (J : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) (F : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ))
    (x : XIdx → ℝ) (p : UIdx → ℝ) (j : UIdx) :
    adjointSteepestDescentDir J F x p j =
      -(-(partialJacU F x p)ᵀ *ᵥ ((partialJacX F x p)ᵀ)⁻¹ *ᵥ partialGradX J x p +
        partialGradU J x p) j := rfl

/-- Expression of `adjointSteepestDescentDir` in terms of `firstOrderAdjoint`. -/
theorem adjointSteepestDescentDir_eq_neg_adjointGrad [Fintype XIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    (J : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) (F : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ))
    (x : XIdx → ℝ) (p : UIdx → ℝ) :
    adjointSteepestDescentDir J F x p =
      -((partialJacU F x p)ᵀ *ᵥ firstOrderAdjoint J F x p + partialGradU J x p) := by
  rw [adjointSteepestDescentDir_def, firstOrderAdjoint_def]
  simp only [Matrix.neg_mulVec, Matrix.mulVec_neg]

/-- Along the adjoint steepest descent direction `d = adjointSteepestDescentDir J F x p` with
induced forward tangent `dx`, the linearized objective variation equals `-(d ⬝ᵥ d)`. -/
theorem linearizedDescentFunctional_adjointSteepestDescentDir_eq_neg_dotProduct
    [Fintype XIdx] [Fintype UIdx] [DecidableEq XIdx] [DecidableEq UIdx]
    (J : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) {F : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)}
    {x : XIdx → ℝ} {p : UIdx → ℝ} {dx : XIdx → ℝ}
    (htan : IsForwardTangent F x p (adjointSteepestDescentDir J F x p) dx)
    (hJac : IsUnit (partialJacX F x p)) :
    linearizedDescentFunctional J x p dx (adjointSteepestDescentDir J F x p) =
      -(adjointSteepestDescentDir J F x p ⬝ᵥ adjointSteepestDescentDir J F x p) := by
  rw [linearizedDescentFunctional_eq_reducedGrad_dotProduct J htan hJac]
  have hneg :
      -(partialJacU F x p)ᵀ *ᵥ ((partialJacX F x p)ᵀ)⁻¹ *ᵥ partialGradX J x p +
          partialGradU J x p =
        -adjointSteepestDescentDir J F x p := by
    rw [adjointSteepestDescentDir_def, neg_neg]
  rw [hneg, neg_dotProduct]

private lemma dotProduct_self_nonneg [Fintype UIdx] (v : UIdx → ℝ) : 0 ≤ v ⬝ᵥ v := by
  rw [dotProduct]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

private lemma dotProduct_self_pos [Fintype UIdx] {v : UIdx → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  rw [dotProduct]
  refine lt_of_lt_of_le (mul_self_pos.mpr hj) ?_
  exact Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (v i)) (Finset.mem_univ j)

/-- The linearized objective variation along `adjointSteepestDescentDir` is always non-positive. -/
theorem linearizedDescentFunctional_adjointSteepestDescentDir_nonpos
    [Fintype XIdx] [Fintype UIdx] [DecidableEq XIdx] [DecidableEq UIdx]
    (J : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) {F : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)}
    {x : XIdx → ℝ} {p : UIdx → ℝ} {dx : XIdx → ℝ}
    (htan : IsForwardTangent F x p (adjointSteepestDescentDir J F x p) dx)
    (hJac : IsUnit (partialJacX F x p)) :
    linearizedDescentFunctional J x p dx (adjointSteepestDescentDir J F x p) ≤ 0 := by
  rw [linearizedDescentFunctional_adjointSteepestDescentDir_eq_neg_dotProduct J htan hJac]
  exact neg_nonpos.mpr (dotProduct_self_nonneg _)

/-- When the reduced gradient (equivalently `adjointSteepestDescentDir`) is nonzero, the
linearized objective variation along `adjointSteepestDescentDir` is strictly negative. -/
theorem linearizedDescentFunctional_adjointSteepestDescentDir_lt_zero
    [Fintype XIdx] [Fintype UIdx] [DecidableEq XIdx] [DecidableEq UIdx]
    (J : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) {F : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)}
    {x : XIdx → ℝ} {p : UIdx → ℝ} {dx : XIdx → ℝ}
    (htan : IsForwardTangent F x p (adjointSteepestDescentDir J F x p) dx)
    (hJac : IsUnit (partialJacX F x p))
    (hne : adjointSteepestDescentDir J F x p ≠ 0) :
    linearizedDescentFunctional J x p dx (adjointSteepestDescentDir J F x p) < 0 := by
  rw [linearizedDescentFunctional_adjointSteepestDescentDir_eq_neg_dotProduct J htan hJac]
  exact neg_lt_zero.mpr (dotProduct_self_pos hne)

end TaylorAndDescent

/-! ### 2. Reduced Objective and Implicit State Map -/

section ReducedObjective

variable {XIdx UIdx : Type*}

/-- Reduced objective `Ĵ(p) = J(x(p), p)` evaluated along an implicit state map `xMap`. -/
def reducedObjective (J : (XIdx → ℝ) → (UIdx → ℝ) → ℝ)
    (xMap : (UIdx → ℝ) → (XIdx → ℝ)) (p : UIdx → ℝ) : ℝ :=
  J (xMap p) p

lemma reducedObjective_def (J : (XIdx → ℝ) → (UIdx → ℝ) → ℝ)
    (xMap : (UIdx → ℝ) → (XIdx → ℝ)) :
    reducedObjective J xMap = fun p ↦ J (xMap p) p := rfl

@[simp, grind =] lemma reducedObjective_apply (J : (XIdx → ℝ) → (UIdx → ℝ) → ℝ)
    (xMap : (UIdx → ℝ) → (XIdx → ℝ)) (p : UIdx → ℝ) :
    reducedObjective J xMap p = J (xMap p) p := rfl

/-- Chain rule for the reduced objective:
`∇_p Ĵ(p) = (∂x/∂p)ᵀ ∂J/∂x + ∂J/∂p`. -/
theorem coordGrad_reducedObjective_eq_chainRule [Fintype XIdx] [Finite UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {J : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {xMap : (UIdx → ℝ) → (XIdx → ℝ)} {p : UIdx → ℝ}
    (hJ_diff : DifferentiableAt ℝ (Function.uncurry J) (xMap p, p))
    (hx : DifferentiableAt ℝ xMap p) :
    coordGrad (reducedObjective J xMap) p =
      (coordJacobian xMap p)ᵀ *ᵥ partialGradX J (xMap p) p + partialGradU J (xMap p) p := by
  rw [reducedObjective_def, coordGrad_comp_stateMap hJ_diff hx, add_comm]

/-- Inverse-transpose reduced gradient identity along any differentiable implicit state branch:
`∇_p Ĵ(p) = -(∂F/∂p)ᵀ (∂F/∂x)⁻ᵀ ∂J/∂x + ∂J/∂p`. -/
theorem coordGrad_reducedObjective_eq_inverseForm [Fintype XIdx] [Finite UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {J : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {F : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)}
    {xMap : (UIdx → ℝ) → (XIdx → ℝ)} {p : UIdx → ℝ}
    (hF_ev : ∀ᶠ p' in 𝓝 p, F (xMap p') p' = 0)
    (hJ_diff : DifferentiableAt ℝ (Function.uncurry J) (xMap p, p))
    (hF_diff : DifferentiableAt ℝ (Function.uncurry F) (xMap p, p))
    (hx : DifferentiableAt ℝ xMap p)
    (hJac : IsUnit (partialJacX F (xMap p) p)) :
    coordGrad (reducedObjective J xMap) p =
      -(partialJacU F (xMap p) p)ᵀ *ᵥ
          ((partialJacX F (xMap p) p)ᵀ)⁻¹ *ᵥ partialGradX J (xMap p) p +
        partialGradU J (xMap p) p := by
  rw [reducedObjective_def, coordGrad_reduced_eq_firstOrderAdjoint hF_ev hJ_diff hF_diff hx hJac,
    firstOrderAdjoint_def, Matrix.neg_mulVec, Matrix.mulVec_neg, ← Matrix.neg_mulVec, add_comm]

/-- The steepest descent direction coincides with the negative reduced gradient:
`adjointSteepestDescentDir J F (xMap p) p = -coordGrad (reducedObjective J xMap) p`. -/
theorem adjointSteepestDescentDir_eq_neg_coordGrad_reducedObjective
    [Fintype XIdx] [Finite UIdx] [DecidableEq XIdx] [DecidableEq UIdx]
    {J : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {F : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)}
    {xMap : (UIdx → ℝ) → (XIdx → ℝ)} {p : UIdx → ℝ}
    (hF_ev : ∀ᶠ p' in 𝓝 p, F (xMap p') p' = 0)
    (hJ_diff : DifferentiableAt ℝ (Function.uncurry J) (xMap p, p))
    (hF_diff : DifferentiableAt ℝ (Function.uncurry F) (xMap p, p))
    (hx : DifferentiableAt ℝ xMap p)
    (hJac : IsUnit (partialJacX F (xMap p) p)) :
    adjointSteepestDescentDir J F (xMap p) p = -coordGrad (reducedObjective J xMap) p := by
  rw [coordGrad_reducedObjective_eq_inverseForm hF_ev hJ_diff hF_diff hx hJac,
    adjointSteepestDescentDir_def]

/-- If `φ : (UIdx → ℝ) → ℝ` is differentiable at `p` and `coordGrad φ p ⬝ᵥ d < 0`, then
sufficiently small positive steps along `d` strictly decrease `φ`. -/
theorem exists_pos_forall_mem_Ioc_lt_of_coordGrad_dotProduct_neg
    [Fintype UIdx] [DecidableEq UIdx]
    {φ : (UIdx → ℝ) → ℝ} {p d : UIdx → ℝ}
    (hφ : DifferentiableAt ℝ φ p) (hneg : coordGrad φ p ⬝ᵥ d < 0) :
    ∃ αMax > 0, ∀ α ∈ Set.Ioc (0 : ℝ) αMax, φ (p + α • d) < φ p := by
  let ψ : ℝ → ℝ := fun α ↦ φ (p + α • d)
  have hline : HasDerivAt (fun α : ℝ ↦ p + α • d) d (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add p
  have hψ : HasDerivAt ψ (coordGrad φ p ⬝ᵥ d) (0 : ℝ) := by
    have hcomp : HasDerivAt (fun α : ℝ ↦ φ (p + α • d)) (fderiv ℝ φ p d) (0 : ℝ) :=
      (hφ.hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    simpa [ψ, fderiv_eq_dotProduct_coordGrad] using hcomp
  have htend := hψ.tendsto_slope_zero_right
  have hev : ∀ᶠ α in 𝓝[>] (0 : ℝ), α⁻¹ * (ψ α - ψ 0) < 0 := by
    simpa only [zero_add, smul_eq_mul] using htend.eventually (Iio_mem_nhds hneg)
  obtain ⟨αMax, hαMax_pos, hIoc⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hev
  refine ⟨αMax, hαMax_pos, fun α hα ↦ ?_⟩
  have hslope : α⁻¹ * (ψ α - ψ 0) < 0 := hIoc hα
  have hdiff_neg : ψ α - ψ 0 < 0 := by
    nlinarith [hα.1, inv_pos.mpr hα.1, hslope]
  have hψ0 : ψ 0 = φ p := by simp [ψ]
  linarith

/-- Starting from a regular feasible point `F x₀ p₀ = 0` with invertible `∂F/∂x(x₀, p₀)` and
$C^n$ (`n ≠ 0`) constraint `F` on an open set `Ω`, `exists_implicitStateMap` produces an open
neighborhood `W ∋ p₀` and $C^n$ state branch `xMap` satisfying both the inverse-transpose and
adjoint-state reduced gradient formulas on `W`, together with strict descent along
`adjointSteepestDescentDir` when the reduced gradient at `p₀` is nonzero. -/
theorem exists_implicitReducedObj_grad [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {J : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {F : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)}
    {Ω : Set ((XIdx → ℝ) × (UIdx → ℝ))} {n : ℕ∞ω} {x₀ : XIdx → ℝ} {p₀ : UIdx → ℝ}
    (hΩ : IsOpen Ω) (hJ_diff : DifferentiableOn ℝ (Function.uncurry J) Ω)
    (hF_cd : ContDiffOn ℝ n (Function.uncurry F) Ω) (hn : n ≠ 0)
    (hmem : (x₀, p₀) ∈ Ω) (hzero : F x₀ p₀ = 0) (hJac : IsUnit (partialJacX F x₀ p₀)) :
    ∃ (W : Set (UIdx → ℝ)) (xMap : (UIdx → ℝ) → (XIdx → ℝ)),
      IsOpen W ∧ p₀ ∈ W ∧ xMap p₀ = x₀ ∧ ContDiffOn ℝ n xMap W ∧
      (∀ p ∈ W, (xMap p, p) ∈ Ω ∧ F (xMap p) p = 0 ∧ IsUnit (partialJacX F (xMap p) p)) ∧
      (∀ p ∈ W,
        coordGrad (reducedObjective J xMap) p =
          -(partialJacU F (xMap p) p)ᵀ *ᵥ
              ((partialJacX F (xMap p) p)ᵀ)⁻¹ *ᵥ partialGradX J (xMap p) p +
            partialGradU J (xMap p) p ∧
        coordGrad (reducedObjective J xMap) p =
          (partialJacU F (xMap p) p)ᵀ *ᵥ firstOrderAdjoint J F (xMap p) p +
            partialGradU J (xMap p) p) ∧
      (coordGrad (reducedObjective J xMap) p₀ ≠ 0 →
        ∃ αMax > 0, ∀ α ∈ Set.Ioc (0 : ℝ) αMax,
          reducedObjective J xMap (p₀ + α • adjointSteepestDescentDir J F x₀ p₀) <
            reducedObjective J xMap p₀) := by
  obtain ⟨W, V, xMap, hW_open, _, _, hV_sub, hp₀W, hx₀, hxMap_cd, hW_spec, _⟩ :=
    exists_implicitStateMap hΩ hF_cd hn hmem hzero hJac
  have hW_sub : ∀ p ∈ W, (xMap p, p) ∈ Ω := fun p hp ↦ hV_sub (hW_spec p hp).1
  have hW_zero : ∀ p ∈ W, F (xMap p) p = 0 := fun p hp ↦ (hW_spec p hp).2.1
  have hW_unit : ∀ p ∈ W, IsUnit (partialJacX F (xMap p) p) := fun p hp ↦ (hW_spec p hp).2.2
  have hW_grad : ∀ p ∈ W,
      coordGrad (reducedObjective J xMap) p =
        -(partialJacU F (xMap p) p)ᵀ *ᵥ
            ((partialJacX F (xMap p) p)ᵀ)⁻¹ *ᵥ partialGradX J (xMap p) p +
          partialGradU J (xMap p) p ∧
      coordGrad (reducedObjective J xMap) p =
        (partialJacU F (xMap p) p)ᵀ *ᵥ firstOrderAdjoint J F (xMap p) p +
          partialGradU J (xMap p) p := by
    intro p hp
    have hF_ev : ∀ᶠ p' in 𝓝 p, F (xMap p') p' = 0 :=
      Filter.Eventually.mono (hW_open.mem_nhds hp) hW_zero
    have hJp : DifferentiableAt ℝ (Function.uncurry J) (xMap p, p) :=
      hJ_diff.differentiableAt (hΩ.mem_nhds (hW_sub p hp))
    have hFp : DifferentiableAt ℝ (Function.uncurry F) (xMap p, p) :=
      (hF_cd.contDiffAt (hΩ.mem_nhds (hW_sub p hp))).differentiableAt hn
    have hxp : DifferentiableAt ℝ xMap p :=
      (hxMap_cd.contDiffAt (hW_open.mem_nhds hp)).differentiableAt hn
    refine ⟨coordGrad_reducedObjective_eq_inverseForm hF_ev hJp hFp hxp (hW_unit p hp), ?_⟩
    rw [reducedObjective_def,
      coordGrad_reduced_eq_firstOrderAdjoint hF_ev hJp hFp hxp (hW_unit p hp), add_comm]
  refine ⟨W, xMap, hW_open, hp₀W, hx₀, hxMap_cd,
    fun p hp ↦ ⟨hW_sub p hp, hW_zero p hp, hW_unit p hp⟩, hW_grad, fun hne ↦ ?_⟩
  have hF_ev0 : ∀ᶠ p' in 𝓝 p₀, F (xMap p') p' = 0 :=
    Filter.Eventually.mono (hW_open.mem_nhds hp₀W) hW_zero
  have hJ0 : DifferentiableAt ℝ (Function.uncurry J) (xMap p₀, p₀) :=
    hJ_diff.differentiableAt (hΩ.mem_nhds (hW_sub p₀ hp₀W))
  have hF0 : DifferentiableAt ℝ (Function.uncurry F) (xMap p₀, p₀) :=
    (hF_cd.contDiffAt (hΩ.mem_nhds (hW_sub p₀ hp₀W))).differentiableAt hn
  have hx0_diff : DifferentiableAt ℝ xMap p₀ :=
    (hxMap_cd.contDiffAt (hW_open.mem_nhds hp₀W)).differentiableAt hn
  have hred_diff : DifferentiableAt ℝ (reducedObjective J xMap) p₀ := by
    rw [reducedObjective_def]
    exact DifferentiableAt.comp p₀ (g := Function.uncurry J) (f := fun p' ↦ (xMap p', p'))
      hJ0 (hx0_diff.prodMk differentiableAt_id)
  have hd_eq : adjointSteepestDescentDir J F x₀ p₀ = -coordGrad (reducedObjective J xMap) p₀ := by
    rw [← hx₀]
    exact adjointSteepestDescentDir_eq_neg_coordGrad_reducedObjective
      hF_ev0 hJ0 hF0 hx0_diff (hx₀ ▸ hJac)
  have hdot_neg :
      coordGrad (reducedObjective J xMap) p₀ ⬝ᵥ adjointSteepestDescentDir J F x₀ p₀ < 0 := by
    rw [hd_eq, dotProduct_neg]
    exact neg_lt_zero.mpr (dotProduct_self_pos hne)
  exact exists_pos_forall_mem_Ioc_lt_of_coordGrad_dotProduct_neg hred_diff hdot_neg

end ReducedObjective

/-! ### 3. Forward-Sensitivity vs. Adjoint-State Method Equivalence -/

section ForwardVsAdjoint

variable {XIdx UIdx : Type*}

/-- Column `j` of the forward state sensitivity matrix `s_j = ∂x/∂p_j` computed by
evaluating `AdjointSensitivity.forwardTangent` on the `j`-th standard basis vector. -/
noncomputable def forwardSensitivityCol [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    (F : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ))
    (x : XIdx → ℝ) (p : UIdx → ℝ) (j : UIdx) : XIdx → ℝ :=
  AdjointSensitivity.forwardTangent F x p (Pi.single j 1)

lemma forwardSensitivityCol_def [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    (F : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ))
    (x : XIdx → ℝ) (p : UIdx → ℝ) (j : UIdx) :
    forwardSensitivityCol F x p j =
      AdjointSensitivity.forwardTangent F x p (Pi.single j 1) := rfl

@[simp, grind =] lemma forwardSensitivityCol_apply [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    (F : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ))
    (x : XIdx → ℝ) (p : UIdx → ℝ) (j : UIdx) (i : XIdx) :
    forwardSensitivityCol F x p j i =
      AdjointSensitivity.forwardTangent F x p (Pi.single j 1) i := rfl

/-- Columnwise forward-sensitivity linear system: `(∂F/∂x) s_j = -(∂F/∂p)_j`. -/
theorem partialJacX_mulVec_forwardSensitivityCol [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {F : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)} {x : XIdx → ℝ} {p : UIdx → ℝ}
    (hJac : IsUnit (partialJacX F x p)) (j : UIdx) :
    partialJacX F x p *ᵥ forwardSensitivityCol F x p j = -(partialJacU F x p).col j := by
  have htan := isForwardTangent_forwardTangent (g := F) (x := x) (u := p) hJac (Pi.single j 1)
  rw [isForwardTangent_iff] at htan
  have hcol : partialJacU F x p *ᵥ Pi.single j 1 = (partialJacU F x p).col j := by
    ext i
    simp [Matrix.col_apply]
  rw [forwardSensitivityCol_def, eq_neg_of_add_eq_zero_left htan, hcol]

/-- Identification of `forwardSensitivityCol F x p j` with the `j`-th column of
`AdjointSensitivity.sensitivityMatrix F x p`. -/
theorem forwardSensitivityCol_eq_col_sensitivityMatrix [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    (F : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)) (x : XIdx → ℝ) (p : UIdx → ℝ) (j : UIdx) :
    forwardSensitivityCol F x p j = (sensitivityMatrix F x p).col j := by
  rw [forwardSensitivityCol_def, forwardTangent_def]
  ext i
  simp [Matrix.col_apply]

/-- Along a differentiable implicit state branch `xMap`, `forwardSensitivityCol F (xMap p) p j`
equals column `j` of `coordJacobian xMap p`. -/
theorem forwardSensitivityCol_eq_col_coordJacobian [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {F : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)} {xMap : (UIdx → ℝ) → (XIdx → ℝ)} {p : UIdx → ℝ}
    (hF_ev : ∀ᶠ p' in 𝓝 p, F (xMap p') p' = 0)
    (hF_diff : DifferentiableAt ℝ (Function.uncurry F) (xMap p, p))
    (hx : DifferentiableAt ℝ xMap p)
    (hJac : IsUnit (partialJacX F (xMap p) p)) (j : UIdx) :
    forwardSensitivityCol F (xMap p) p j = (coordJacobian xMap p).col j := by
  rw [forwardSensitivityCol_eq_col_sensitivityMatrix,
    coordJacobian_eq_sensitivityMatrix hF_ev hF_diff hx hJac]

/-- Entrywise reduced gradient via forward sensitivities:
`(∇_p Ĵ(p))_j = ∂J/∂x ⬝ᵥ s_j + ∂J/∂p_j`. -/
theorem coordGrad_reducedObjective_apply_eq_forwardSensitivity [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {J : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {F : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)}
    {xMap : (UIdx → ℝ) → (XIdx → ℝ)} {p : UIdx → ℝ}
    (hF_ev : ∀ᶠ p' in 𝓝 p, F (xMap p') p' = 0)
    (hJ_diff : DifferentiableAt ℝ (Function.uncurry J) (xMap p, p))
    (hF_diff : DifferentiableAt ℝ (Function.uncurry F) (xMap p, p))
    (hx : DifferentiableAt ℝ xMap p)
    (hJac : IsUnit (partialJacX F (xMap p) p)) (j : UIdx) :
    (coordGrad (reducedObjective J xMap) p) j =
      partialGradX J (xMap p) p ⬝ᵥ forwardSensitivityCol F (xMap p) p j +
        partialGradU J (xMap p) p j := by
  rw [coordGrad_reducedObjective_eq_chainRule hJ_diff hx, Pi.add_apply,
    coordJacobian_eq_sensitivityMatrix hF_ev hF_diff hx hJac]
  have hcol :
      ((sensitivityMatrix F (xMap p) p)ᵀ *ᵥ partialGradX J (xMap p) p) j =
        partialGradX J (xMap p) p ⬝ᵥ forwardSensitivityCol F (xMap p) p j := by
    rw [forwardSensitivityCol_eq_col_sensitivityMatrix, Matrix.mulVec, dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.transpose_apply, Matrix.col_apply, mul_comm]
  rw [hcol]

/-- **Forward-Sensitivity vs. Adjoint-State Duality**: for any adjoint multiplier `lam` solving
`(∂F/∂x)ᵀ λ = -∂J/∂x` when `∂F/∂x` is invertible, each forward-sensitivity contraction
`(∂J/∂x)ᵀ s_j` equals the adjoint contraction `λᵀ (∂F/∂p · e_j)`. -/
theorem forwardSensitivity_adjoint_duality [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {J : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {F : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)}
    {x : XIdx → ℝ} {p : UIdx → ℝ} {lam : XIdx → ℝ}
    (hJac : IsUnit (partialJacX F x p))
    (hlam : IsFirstOrderAdjoint J F x p lam) (j : UIdx) :
    partialGradX J x p ⬝ᵥ forwardSensitivityCol F x p j =
      lam ⬝ᵥ (partialJacU F x p *ᵥ Pi.single j 1) := by
  rw [isFirstOrderAdjoint_iff] at hlam
  have hgrad : partialGradX J x p = -((partialJacX F x p)ᵀ *ᵥ lam) :=
    (neg_eq_iff_eq_neg.mpr hlam).symm
  have hcol : partialJacX F x p *ᵥ forwardSensitivityCol F x p j =
      -(partialJacU F x p *ᵥ Pi.single j 1) := by
    have h1 := partialJacX_mulVec_forwardSensitivityCol hJac j
    have h2 : partialJacU F x p *ᵥ Pi.single j 1 = (partialJacU F x p).col j := by
      ext i; simp [Matrix.col_apply]
    rwa [← h2] at h1
  calc
    partialGradX J x p ⬝ᵥ forwardSensitivityCol F x p j
      = (-((partialJacX F x p)ᵀ *ᵥ lam)) ⬝ᵥ forwardSensitivityCol F x p j := by rw [hgrad]
    _ = -(((partialJacX F x p)ᵀ *ᵥ lam) ⬝ᵥ forwardSensitivityCol F x p j) := neg_dotProduct _ _
    _ = -(lam ⬝ᵥ (partialJacX F x p *ᵥ forwardSensitivityCol F x p j)) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    _ = -(lam ⬝ᵥ -(partialJacU F x p *ᵥ Pi.single j 1)) := by rw [hcol]
    _ = lam ⬝ᵥ (partialJacU F x p *ᵥ Pi.single j 1) := by rw [dotProduct_neg, neg_neg]

/-- Reduced gradient via the adjoint state `\eqref{eq:reduced_grad2}`:
`∇_p Ĵ(p) = (∂F/∂p)ᵀ λ + ∂J/∂p`. -/
theorem coordGrad_reducedObjective_eq_adjoint [Fintype XIdx] [Finite UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {J : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {F : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)}
    {xMap : (UIdx → ℝ) → (XIdx → ℝ)} {p : UIdx → ℝ} {lam : XIdx → ℝ}
    (hF_ev : ∀ᶠ p' in 𝓝 p, F (xMap p') p' = 0)
    (hJ_diff : DifferentiableAt ℝ (Function.uncurry J) (xMap p, p))
    (hF_diff : DifferentiableAt ℝ (Function.uncurry F) (xMap p, p))
    (hx : DifferentiableAt ℝ xMap p)
    (hlam : IsFirstOrderAdjoint J F (xMap p) p lam) :
    coordGrad (reducedObjective J xMap) p =
      (partialJacU F (xMap p) p)ᵀ *ᵥ lam + partialGradU J (xMap p) p := by
  rw [reducedObjective_def, coordGrad_reduced_of_isFirstOrderAdjoint hF_ev hJ_diff hF_diff hx hlam,
    add_comm]

/-- Adjoint equation characterization `\eqref{eq::adjoint_eq}`: when `∂F/∂x` is invertible,
`(∂F/∂x)ᵀ λ = -∂J/∂x` holds if and only if `λ = -(∂F/∂x)⁻ᵀ ∂J/∂x`. -/
theorem isFirstOrderAdjoint_iff_eq_neg_inv_transpose [Fintype XIdx] [DecidableEq XIdx]
    (J : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) {F : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)}
    {x : XIdx → ℝ} {p : UIdx → ℝ} {lam : XIdx → ℝ}
    (hJac : IsUnit (partialJacX F x p)) :
    IsFirstOrderAdjoint J F x p lam ↔
      lam = -((partialJacX F x p)ᵀ)⁻¹ *ᵥ partialGradX J x p := by
  rw [← eq_firstOrderAdjoint_iff_isFirstOrderAdjoint hJac, firstOrderAdjoint_def]

end ForwardVsAdjoint

/-! ### 4. Concrete Nonlinear 2D PDE-Constrained Witness -/

section NonlinearWitness

/-- Concrete nonlinear state constraint `F(x, p) = (x₀ p₀ - 1, x₁ + x₀ p₁)` on `Fin 2 → ℝ`. -/
noncomputable def exampleConstraint (x p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 0 * p 0 - 1, x 1 + x 0 * p 1]

lemma exampleConstraint_def :
    exampleConstraint = fun x p : Fin 2 → ℝ ↦ ![x 0 * p 0 - 1, x 1 + x 0 * p 1] := rfl

@[simp, grind =] lemma exampleConstraint_apply (x p : Fin 2 → ℝ) (i : Fin 2) :
    exampleConstraint x p i = (![x 0 * p 0 - 1, x 1 + x 0 * p 1] : Fin 2 → ℝ) i := rfl

/-- Quadratic objective `J(x, p) = (1/2) (x₀² + x₁²) + (1/2) (p₀² + p₁²)` on `Fin 2 → ℝ`. -/
noncomputable def exampleObjective (x p : Fin 2 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) + (1 / 2 : ℝ) * (p 0 ^ 2 + p 1 ^ 2)

lemma exampleObjective_def :
    exampleObjective = fun x p : Fin 2 → ℝ ↦
      (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) + (1 / 2 : ℝ) * (p 0 ^ 2 + p 1 ^ 2) := rfl

@[simp, grind =] lemma exampleObjective_apply (x p : Fin 2 → ℝ) :
    exampleObjective x p =
      (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) + (1 / 2 : ℝ) * (p 0 ^ 2 + p 1 ^ 2) := rfl

/-- Reference state `x₀ = ![1, -1]` for the concrete nonlinear witness. -/
noncomputable def exampleX0 : Fin 2 → ℝ := ![1, -1]

/-- Reference parameter `p₀ = ![1, 1]` for the concrete nonlinear witness. -/
noncomputable def exampleP0 : Fin 2 → ℝ := ![1, 1]

/-- Explicit implicit state branch `x(p) = ![p₀⁻¹, -p₁ / p₀]` for `p₀ ≠ 0`. -/
noncomputable def exampleStateMap (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(p 0)⁻¹, -p 1 / p 0]

lemma exampleStateMap_def :
    exampleStateMap = fun p : Fin 2 → ℝ ↦ ![(p 0)⁻¹, -p 1 / p 0] := rfl

@[simp, grind =] lemma exampleStateMap_apply (p : Fin 2 → ℝ) (i : Fin 2) :
    exampleStateMap p i = (![(p 0)⁻¹, -p 1 / p 0] : Fin 2 → ℝ) i := rfl

/-- Explicit adjoint vector `λ = ![-2, 1]` at `(exampleX0, exampleP0)`. -/
noncomputable def exampleAdjoint : Fin 2 → ℝ := ![-2, 1]

/-- Explicit steepest descent direction `d = ![1, -2]` at `(exampleX0, exampleP0)`. -/
noncomputable def exampleDescentDir : Fin 2 → ℝ := ![1, -2]

private lemma hasFDerivAt_proj_fin2 (k : Fin 2) (z : Fin 2 → ℝ) :
    HasFDerivAt (fun y : Fin 2 → ℝ ↦ y k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k) z :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).hasFDerivAt

private lemma exampleConstraint_contDiff :
    ContDiff ℝ ∞ (Function.uncurry exampleConstraint) := by
  have hx0 : ContDiff ℝ ∞ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ q.1 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).contDiff.comp
      contDiff_fst
  have hx1 : ContDiff ℝ ∞ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ q.1 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).contDiff.comp
      contDiff_fst
  have hp0 : ContDiff ℝ ∞ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ q.2 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).contDiff.comp
      contDiff_snd
  have hp1 : ContDiff ℝ ∞ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ q.2 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).contDiff.comp
      contDiff_snd
  rw [contDiff_pi]
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ q.1 0 * q.2 0 - 1)
    exact (hx0.mul hp0).sub contDiff_const
  · change ContDiff ℝ ∞ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ q.1 1 + q.1 0 * q.2 1)
    exact hx1.add (hx0.mul hp1)

private lemma exampleObjective_contDiff :
    ContDiff ℝ ∞ (Function.uncurry exampleObjective) := by
  have hx0 : ContDiff ℝ ∞ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ q.1 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).contDiff.comp
      contDiff_fst
  have hx1 : ContDiff ℝ ∞ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ q.1 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).contDiff.comp
      contDiff_fst
  have hp0 : ContDiff ℝ ∞ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ q.2 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).contDiff.comp
      contDiff_snd
  have hp1 : ContDiff ℝ ∞ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ q.2 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).contDiff.comp
      contDiff_snd
  change ContDiff ℝ ∞ fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
    (1 / 2 : ℝ) * (q.1 0 ^ 2 + q.1 1 ^ 2) + (1 / 2 : ℝ) * (q.2 0 ^ 2 + q.2 1 ^ 2)
  exact (contDiff_const.mul ((hx0.pow 2).add (hx1.pow 2))).add
    (contDiff_const.mul ((hp0.pow 2).add (hp1.pow 2)))

private lemma partialJacX_exampleConstraint (x p : Fin 2 → ℝ) :
    partialJacX exampleConstraint x p =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then p 0 else 0)
        else (if j = 0 then p 1 else 1) := by
  have h0 : HasFDerivAt (fun x' : Fin 2 → ℝ ↦ exampleConstraint x' p 0)
      (p 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)) x := by
    have heq : (fun x' : Fin 2 → ℝ ↦ exampleConstraint x' p 0) =
        fun x' ↦ p 0 * x' 0 - 1 := by
      ext x'; simp [exampleConstraint, mul_comm]
    rw [heq]
    exact ((hasFDerivAt_proj_fin2 0 x).const_mul (p 0)).sub_const (1 : ℝ)
  have h1 : HasFDerivAt (fun x' : Fin 2 → ℝ ↦ exampleConstraint x' p 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2) +
        p 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)) x := by
    have heq : (fun x' : Fin 2 → ℝ ↦ exampleConstraint x' p 1) =
        fun x' ↦ x' 1 + p 1 * x' 0 := by
      ext x'; simp [exampleConstraint, mul_comm]
    rw [heq]
    exact (hasFDerivAt_proj_fin2 1 x).fun_add ((hasFDerivAt_proj_fin2 0 x).const_mul (p 1))
  ext i j
  rw [partialJacX_apply]
  fin_cases i
  · change fderiv ℝ (fun x' : Fin 2 → ℝ ↦ exampleConstraint x' p 0) x (Pi.single j 1) = _
    rw [h0.fderiv]
    fin_cases j <;> simp
  · change fderiv ℝ (fun x' : Fin 2 → ℝ ↦ exampleConstraint x' p 1) x (Pi.single j 1) = _
    rw [h1.fderiv]
    fin_cases j <;> simp

private lemma partialJacU_exampleConstraint (x p : Fin 2 → ℝ) :
    partialJacU exampleConstraint x p =
      Matrix.of fun i j : Fin 2 ↦ if i = j then x 0 else 0 := by
  have h0 : HasFDerivAt (fun p' : Fin 2 → ℝ ↦ exampleConstraint x p' 0)
      (x 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)) p := by
    have heq : (fun p' : Fin 2 → ℝ ↦ exampleConstraint x p' 0) =
        fun p' ↦ x 0 * p' 0 - 1 := by
      ext p'; simp [exampleConstraint]
    rw [heq]
    exact ((hasFDerivAt_proj_fin2 0 p).const_mul (x 0)).sub_const (1 : ℝ)
  have h1 : HasFDerivAt (fun p' : Fin 2 → ℝ ↦ exampleConstraint x p' 1)
      (x 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)) p := by
    have heq : (fun p' : Fin 2 → ℝ ↦ exampleConstraint x p' 1) =
        fun p' ↦ x 1 + x 0 * p' 1 := by
      ext p'; simp [exampleConstraint]
    rw [heq]
    have hsum := (hasFDerivAt_const (x 1) p).fun_add ((hasFDerivAt_proj_fin2 1 p).const_mul (x 0))
    simpa only [zero_add] using hsum
  ext i j
  rw [partialJacU_apply]
  fin_cases i
  · change fderiv ℝ (fun p' : Fin 2 → ℝ ↦ exampleConstraint x p' 0) p (Pi.single j 1) = _
    rw [h0.fderiv]
    fin_cases j <;> simp
  · change fderiv ℝ (fun p' : Fin 2 → ℝ ↦ exampleConstraint x p' 1) p (Pi.single j 1) = _
    rw [h1.fderiv]
    fin_cases j <;> simp

private lemma partialGradX_exampleObjective (x p : Fin 2 → ℝ) :
    partialGradX exampleObjective x p = x := by
  have hf : HasFDerivAt (fun x' : Fin 2 → ℝ ↦ exampleObjective x' p)
      (x 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) +
        x 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)) x := by
    have hd0 : HasFDerivAt (fun x' : Fin 2 → ℝ ↦ x' 0 ^ 2)
        ((2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)) x := by
      have hm := (hasFDerivAt_proj_fin2 0 x).fun_mul (hasFDerivAt_proj_fin2 0 x)
      simpa only [pow_two, two_mul, add_smul] using hm
    have hd1 : HasFDerivAt (fun x' : Fin 2 → ℝ ↦ x' 1 ^ 2)
        ((2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)) x := by
      have hm := (hasFDerivAt_proj_fin2 1 x).fun_mul (hasFDerivAt_proj_fin2 1 x)
      simpa only [pow_two, two_mul, add_smul] using hm
    have hsum := ((hd0.fun_add hd1).const_mul (1 / 2 : ℝ)).add_const
      ((1 / 2 : ℝ) * (p 0 ^ 2 + p 1 ^ 2))
    have hlin :
        (1 / 2 : ℝ) •
            ((2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) +
              (2 * x 1) •
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)) =
          x 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) +
            x 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2) := by
      rw [smul_add, smul_smul, smul_smul]
      have hx0 : (1 / 2 : ℝ) * (2 * x 0) = x 0 := by ring
      have hx1 : (1 / 2 : ℝ) * (2 * x 1) = x 1 := by ring
      rw [hx0, hx1]
    rw [hlin] at hsum
    exact hsum
  ext i
  rw [partialGradX_apply, hf.fderiv]
  fin_cases i <;> simp

private lemma partialGradU_exampleObjective (x p : Fin 2 → ℝ) :
    partialGradU exampleObjective x p = p := by
  have hf : HasFDerivAt (fun p' : Fin 2 → ℝ ↦ exampleObjective x p')
      (p 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) +
        p 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)) p := by
    have hd0 : HasFDerivAt (fun p' : Fin 2 → ℝ ↦ p' 0 ^ 2)
        ((2 * p 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)) p := by
      have hm := (hasFDerivAt_proj_fin2 0 p).fun_mul (hasFDerivAt_proj_fin2 0 p)
      simpa only [pow_two, two_mul, add_smul] using hm
    have hd1 : HasFDerivAt (fun p' : Fin 2 → ℝ ↦ p' 1 ^ 2)
        ((2 * p 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)) p := by
      have hm := (hasFDerivAt_proj_fin2 1 p).fun_mul (hasFDerivAt_proj_fin2 1 p)
      simpa only [pow_two, two_mul, add_smul] using hm
    have hsum := (hasFDerivAt_const ((1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2)) p).fun_add
      ((hd0.fun_add hd1).const_mul (1 / 2 : ℝ))
    have hlin :
        (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) +
          (1 / 2 : ℝ) •
            ((2 * p 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) +
              (2 * p 1) •
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)) =
          p 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) +
            p 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2) := by
      rw [zero_add, smul_add, smul_smul, smul_smul]
      have hp0 : (1 / 2 : ℝ) * (2 * p 0) = p 0 := by ring
      have hp1 : (1 / 2 : ℝ) * (2 * p 1) = p 1 := by ring
      rw [hp0, hp1]
    rw [hlin] at hsum
    exact hsum
  ext j
  rw [partialGradU_apply, hf.fderiv]
  fin_cases j <;> simp

/-- Feasibility of `(exampleX0, exampleP0)` for `exampleConstraint`. -/
theorem exampleConstraint_feasible : exampleConstraint exampleX0 exampleP0 = 0 := by
  ext i
  fin_cases i <;> norm_num [exampleConstraint, exampleX0, exampleP0]

/-- Exact feasibility of `exampleStateMap` wherever `p 0 ≠ 0`. -/
theorem exampleConstraint_stateMap {p : Fin 2 → ℝ} (hp0 : p 0 ≠ 0) :
    exampleConstraint (exampleStateMap p) p = 0 := by
  ext i
  fin_cases i
  · simp [exampleConstraint, exampleStateMap, inv_mul_cancel₀ hp0]
  · dsimp [exampleConstraint, exampleStateMap]
    field_simp
    ring

/-- Invertibility of `partialJacX exampleConstraint exampleX0 exampleP0`. -/
theorem isUnit_partialJacX_exampleConstraint :
    IsUnit (partialJacX exampleConstraint exampleX0 exampleP0) := by
  rw [isUnit_partialJacX_iff_det_ne_zero, partialJacX_exampleConstraint, Matrix.det_fin_two]
  norm_num [exampleX0, exampleP0]

/-- Explicit verification that `exampleAdjoint = ![-2, 1]` solves the adjoint equation at
`(exampleX0, exampleP0)`. -/
theorem isFirstOrderAdjoint_exampleAdjoint :
    IsFirstOrderAdjoint exampleObjective exampleConstraint exampleX0 exampleP0 exampleAdjoint := by
  rw [isFirstOrderAdjoint_iff, partialJacX_exampleConstraint, partialGradX_exampleObjective]
  ext i
  fin_cases i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.of_apply, exampleX0, exampleP0, exampleAdjoint]
    norm_num
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.of_apply, exampleX0, exampleP0, exampleAdjoint]
    norm_num

/-- Explicit forward sensitivity column `s₀ = ![-1, 1]` for parameter coordinate `0`. -/
theorem forwardSensitivityCol_exampleConstraint_zero :
    forwardSensitivityCol exampleConstraint exampleX0 exampleP0 0 = ![-1, 1] := by
  symm
  rw [forwardSensitivityCol_def, forwardTangent_def,
    eq_sensitivityMatrix_mulVec_iff_isForwardTangent isUnit_partialJacX_exampleConstraint,
    isForwardTangent_iff, partialJacX_exampleConstraint, partialJacU_exampleConstraint]
  ext i
  fin_cases i <;>
    simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Pi.single_apply, Fin.isValue, exampleX0, exampleP0,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num

/-- Explicit forward sensitivity column `s₁ = ![0, -1]` for parameter coordinate `1`. -/
theorem forwardSensitivityCol_exampleConstraint_one :
    forwardSensitivityCol exampleConstraint exampleX0 exampleP0 1 = ![0, -1] := by
  symm
  rw [forwardSensitivityCol_def, forwardTangent_def,
    eq_sensitivityMatrix_mulVec_iff_isForwardTangent isUnit_partialJacX_exampleConstraint,
    isForwardTangent_iff, partialJacX_exampleConstraint, partialJacU_exampleConstraint]
  ext i
  fin_cases i <;>
    simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Pi.single_apply, Fin.isValue, exampleX0, exampleP0,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num

/-- Concrete verification of forward-sensitivity vs. adjoint-state agreement at `(exampleX0,
exampleP0)` for both parameter coordinates `j : Fin 2`. -/
theorem example_forwardSensitivity_eq_adjoint (j : Fin 2) :
    partialGradX exampleObjective exampleX0 exampleP0 ⬝ᵥ
        forwardSensitivityCol exampleConstraint exampleX0 exampleP0 j =
      exampleAdjoint ⬝ᵥ (partialJacU exampleConstraint exampleX0 exampleP0 *ᵥ Pi.single j 1) ∧
    (j = 0 →
      partialGradX exampleObjective exampleX0 exampleP0 ⬝ᵥ
        forwardSensitivityCol exampleConstraint exampleX0 exampleP0 j = -2) ∧
    (j = 1 →
      partialGradX exampleObjective exampleX0 exampleP0 ⬝ᵥ
        forwardSensitivityCol exampleConstraint exampleX0 exampleP0 j = 1) := by
  refine ⟨forwardSensitivity_adjoint_duality isUnit_partialJacX_exampleConstraint
    isFirstOrderAdjoint_exampleAdjoint j, ?_, ?_⟩
  · intro hj
    subst hj
    rw [partialGradX_exampleObjective, forwardSensitivityCol_exampleConstraint_zero,
      dotProduct, Fin.sum_univ_two]
    norm_num [exampleX0]
  · intro hj
    subst hj
    rw [partialGradX_exampleObjective, forwardSensitivityCol_exampleConstraint_one,
      dotProduct, Fin.sum_univ_two]
    norm_num [exampleX0]

/-- Explicit reduced gradient `∇_p Ĵ(p₀) = ![-1, 2]` along `exampleStateMap`. -/
theorem coordGrad_reducedObjective_example :
    coordGrad (reducedObjective exampleObjective exampleStateMap) exampleP0 = ![-1, 2] := by
  have hF_ev : ∀ᶠ p' in 𝓝 exampleP0, exampleConstraint (exampleStateMap p') p' = 0 := by
    have hopen : IsOpen {p : Fin 2 → ℝ | p 0 ≠ 0} :=
      isOpen_ne.preimage (continuous_apply (0 : Fin 2))
    have hmem : exampleP0 ∈ {p : Fin 2 → ℝ | p 0 ≠ 0} := by norm_num [exampleP0]
    exact Filter.Eventually.mono (hopen.mem_nhds hmem) fun p hp ↦ exampleConstraint_stateMap hp
  have hx_diff : DifferentiableAt ℝ exampleStateMap exampleP0 := by
    have h0 : DifferentiableAt ℝ (fun p : Fin 2 → ℝ ↦ (p 0)⁻¹) exampleP0 :=
      (hasFDerivAt_proj_fin2 0 exampleP0).differentiableAt.inv (by norm_num [exampleP0])
    have h1 : DifferentiableAt ℝ (fun p : Fin 2 → ℝ ↦ -p 1 / p 0) exampleP0 := by
      have hm := ((hasFDerivAt_proj_fin2 1 exampleP0).differentiableAt.fun_neg).fun_mul
        ((hasFDerivAt_proj_fin2 0 exampleP0).differentiableAt.fun_inv (by norm_num [exampleP0]))
      simpa only [div_eq_mul_inv] using hm
    rw [exampleStateMap_def, differentiableAt_pi]
    intro i
    fin_cases i
    · exact h0
    · exact h1
  have hx0_self : exampleStateMap exampleP0 = exampleX0 := by
    ext i
    fin_cases i <;> norm_num [exampleStateMap, exampleX0, exampleP0]
  have hgrad := coordGrad_reducedObjective_eq_adjoint hF_ev
    (exampleObjective_contDiff.differentiable (by simp) _)
    (exampleConstraint_contDiff.differentiable (by simp) _)
    hx_diff (hx0_self.symm ▸ isFirstOrderAdjoint_exampleAdjoint)
  rw [hgrad, hx0_self, partialJacU_exampleConstraint, partialGradU_exampleObjective]
  ext j
  fin_cases j <;>
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.of_apply, Fin.isValue, exampleX0, exampleP0, exampleAdjoint,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num

/-- Explicit nonzero steepest descent direction `exampleDescentDir = ![1, -2]` and strictly
negative linearized descent variation `-5 < 0`. -/
theorem adjointSteepestDescentDir_example :
    adjointSteepestDescentDir exampleObjective exampleConstraint exampleX0 exampleP0 =
      exampleDescentDir ∧
    exampleDescentDir ≠ 0 ∧
    linearizedDescentFunctional exampleObjective exampleX0 exampleP0
      (forwardTangent exampleConstraint exampleX0 exampleP0 exampleDescentDir)
      exampleDescentDir = -5 := by
  have hd : adjointSteepestDescentDir exampleObjective exampleConstraint exampleX0 exampleP0 =
      exampleDescentDir := by
    rw [adjointSteepestDescentDir_eq_neg_adjointGrad,
      ← (eq_firstOrderAdjoint_iff_isFirstOrderAdjoint
        isUnit_partialJacX_exampleConstraint).mpr isFirstOrderAdjoint_exampleAdjoint,
      partialJacU_exampleConstraint, partialGradU_exampleObjective]
    ext j
    fin_cases j <;>
      simp only [Pi.neg_apply, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.transpose_apply, Matrix.of_apply, Fin.isValue, exampleX0, exampleP0,
        exampleAdjoint, exampleDescentDir, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      norm_num
  have hne : exampleDescentDir ≠ 0 := by
    intro h
    have h0 := congr_fun h 0
    norm_num [exampleDescentDir] at h0
  have hlin :
      linearizedDescentFunctional exampleObjective exampleX0 exampleP0
        (forwardTangent exampleConstraint exampleX0 exampleP0 exampleDescentDir)
        exampleDescentDir = -5 := by
    have htan := isForwardTangent_forwardTangent (g := exampleConstraint)
      (x := exampleX0) (u := exampleP0) isUnit_partialJacX_exampleConstraint exampleDescentDir
    rw [← hd] at htan
    rw [← hd, linearizedDescentFunctional_adjointSteepestDescentDir_eq_neg_dotProduct
      exampleObjective htan isUnit_partialJacX_exampleConstraint, hd, dotProduct, Fin.sum_univ_two]
    norm_num [exampleDescentDir]
  exact ⟨hd, hne, hlin⟩

/-- Applying `exists_implicitReducedObj_grad` to the concrete nonlinear 2D system yields a
$C^\infty$ implicit state branch around `exampleP0` with strict objective decrease along
`exampleDescentDir`. -/
theorem exists_implicitReducedObj_grad_example :
    ∃ (W : Set (Fin 2 → ℝ)) (xMap : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      IsOpen W ∧ exampleP0 ∈ W ∧ xMap exampleP0 = exampleX0 ∧ ContDiffOn ℝ ∞ xMap W ∧
      coordGrad (reducedObjective exampleObjective xMap) exampleP0 = ![-1, 2] ∧
      ∃ αMax > 0, ∀ α ∈ Set.Ioc (0 : ℝ) αMax,
        reducedObjective exampleObjective xMap (exampleP0 + α • exampleDescentDir) <
          reducedObjective exampleObjective xMap exampleP0 := by
  let Ω : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)) := {q | 0 < q.2 0}
  have hΩ : IsOpen Ω := isOpen_lt continuous_const ((continuous_apply 0).comp continuous_snd)
  have hmem : (exampleX0, exampleP0) ∈ Ω := by norm_num [Ω, exampleP0]
  obtain ⟨W, xMap, hW_open, hp₀W, hx₀, hxMap_cd, _, hW_grad, hdesc⟩ :=
    exists_implicitReducedObj_grad hΩ
      (exampleObjective_contDiff.differentiable (by simp)).differentiableOn
      exampleConstraint_contDiff.contDiffOn (by simp)
      hmem exampleConstraint_feasible isUnit_partialJacX_exampleConstraint
  have hgrad0 : coordGrad (reducedObjective exampleObjective xMap) exampleP0 = ![-1, 2] := by
    have h1 := (hW_grad exampleP0 hp₀W).2
    rw [hx₀, ← (eq_firstOrderAdjoint_iff_isFirstOrderAdjoint
      isUnit_partialJacX_exampleConstraint).mpr isFirstOrderAdjoint_exampleAdjoint,
      partialJacU_exampleConstraint, partialGradU_exampleObjective] at h1
    rw [h1]
    ext j
    fin_cases j <;>
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
        Matrix.of_apply, Fin.isValue, exampleX0, exampleP0, exampleAdjoint,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
  have hne : coordGrad (reducedObjective exampleObjective xMap) exampleP0 ≠ 0 := by
    rw [hgrad0]
    intro h
    have h0 := congr_fun h 0
    norm_num at h0
  obtain ⟨αMax, hαMax_pos, hIoc⟩ := hdesc hne
  rw [adjointSteepestDescentDir_example.1] at hIoc
  exact ⟨W, xMap, hW_open, hp₀W, hx₀, hxMap_cd, hgrad0, αMax, hαMax_pos, hIoc⟩

end NonlinearWitness

end DiscreteAdjoint

end Papers.arxiv_2610_04789
