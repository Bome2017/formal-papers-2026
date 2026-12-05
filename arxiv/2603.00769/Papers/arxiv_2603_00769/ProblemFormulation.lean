module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haiming Song, Jinda Yang, Yuran Yang,
   Jianhua Yuan, "An Inexact Alternating Direction Method of Multipliers for Constrained
   Parabolic Optimal Distributed Control Problems", arXiv:2603.00769,
   https://arxiv.org/abs/2603.00769. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.ADMM.Basic
public import PaperLib.Optimization.Control.VariationalDiscretization
public import Papers.arxiv_2603_00769.ProximalSubproblem

import Mathlib.Topology.MetricSpace.Contracting

/-!
# Parabolic Optimal Control Problem Formulation, Smooth Objective $J$, and KKT Saddle Points

This module formalizes the constrained parabolic optimal distributed control problem of Song, Yang,
Yang, and Yuan (`arXiv:2603.00769`), connecting the space-time parabolic state and adjoint
equations to the Hilbert-space tracking objective $J(u)$, its Fréchet gradient $DJ(u)$, its
strong monotonicity and $L$-Lipschitz cocoercivity estimates, the ADMM augmented Lagrangian
$L_\beta(u, z, \lambda)$, the saddle-point variational inequality, KKT optimality conditions, and
existence and uniqueness of the optimal control via Banach's fixed-point theorem.

## Main declarations

- **Smooth tracking objective $J$, Fréchet gradient $DJ$, strong monotonicity, and cocoercivity**:
  `Papers.«arxiv-2603.00769».smoothObjective`,
  `Papers.«arxiv-2603.00769».smoothObjective_eq_gamma_mul_reducedTrackingCost`,
  `Papers.«arxiv-2603.00769».smoothObjectiveGrad`,
  `Papers.«arxiv-2603.00769».hasFDerivAt_smoothObjective`,
  `Papers.«arxiv-2603.00769».smoothObjective_sub_eq`,
  `Papers.«arxiv-2603.00769».inner_smoothObjectiveGrad_sub_ge`,
  `Papers.«arxiv-2603.00769».smoothObjective_sub_ge_strongConvex`,
  `Papers.«arxiv-2603.00769».smoothLipConst`,
  `Papers.«arxiv-2603.00769».smoothLipConst_eq_opNorm_adjoint_comp`,
  `Papers.«arxiv-2603.00769».norm_smoothObjectiveGrad_sub_le`,
  `Papers.«arxiv-2603.00769».smoothObjective_sub_ge_lip`.
- **Space-time cylinders and coercive parabolic state/adjoint superposition**:
  `Papers.«arxiv-2603.00769».spaceTimeCylinder`,
  `Papers.«arxiv-2603.00769».spaceTimeCylinder_mono`,
  `Papers.«arxiv-2603.00769».parabolicCoerciveState_affine_eq`,
  `Papers.«arxiv-2603.00769».parabolicCoerciveAdjoint_eq_adjoint_sub`.
- **Full objective $\mathcal{J}$, augmented Lagrangian $L_\beta$, saddle-point VI, and
  well-posedness**:
  `Papers.«arxiv-2603.00769».fullObjective`,
  `Papers.«arxiv-2603.00769».parabolicAugLagrangian`,
  `Papers.«arxiv-2603.00769».parabolicAugLagrangian_eq_admmAugLagrangian`,
  `Papers.«arxiv-2603.00769».IsOptimalSaddlePoint`,
  `Papers.«arxiv-2603.00769».isOptimalSaddlePoint_iff_kkt`,
  `Papers.«arxiv-2603.00769».IsOptimalSaddlePoint.primal_optimal`,
  `Papers.«arxiv-2603.00769».existsUnique_optimalControl`.

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2603.00769`):
- Section 1, eqs. `\label{eq:obj}`, `\label{eq:state equation}`, `\label{eq:control constraint}`,
  and Section 2, eqs. `\label{eq:affine operator}`, `\label{eq:reformulated model problem}`,
  `\label{eq:augmented Lagrangian functional}`, `\label{eq:adjoint equation k+1}`,
  `\label{eq:state equation k+1}`: `spaceTimeCylinder`, `parabolicCoerciveState_affine_eq`,
  `parabolicCoerciveAdjoint_eq_adjoint_sub`, `smoothObjective`, `fullObjective`,
  `parabolicAugLagrangian`, `parabolicAugLagrangian_eq_admmAugLagrangian`.
- Section 3.1, eqs. `\label{eq:L-Lip}`, `\label{eq:descent of Lip}`,
  `\label{eq:strongly monotone}`, `\label{eq:desent of strong con}`, and
  `\label{eq:variational inequality}`: `smoothObjectiveGrad`, `hasFDerivAt_smoothObjective`,
  `smoothLipConst`, `norm_smoothObjectiveGrad_sub_le`, `smoothObjective_sub_ge_lip`,
  `inner_smoothObjectiveGrad_sub_ge`, `smoothObjective_sub_ge_strongConvex`,
  `IsOptimalSaddlePoint`, `isOptimalSaddlePoint_iff_kkt`, `existsUnique_optimalControl`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2603_00769

/-! ### 1. Smooth tracking objective $J(u)$, gradient $DJ(u)$, strong convexity, and cocoercivity -/

section SmoothObjective

variable {U Y : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Smooth quadratic tracking-and-regularization functional
$J(u) = \frac{\gamma_d}{2} \|y_0 + \bar{S} u - y_d\|^2 + \frac{1}{2} \|u\|^2$
associated with the affine control-to-state map $S(u) = y_0 + \bar{S} u$. -/
noncomputable def smoothObjective (SBar : U →L[ℝ] Y) (y₀ y_d : Y) (γ_d : ℝ) (u : U) : ℝ :=
  (γ_d / 2) * ‖y₀ + SBar u - y_d‖ ^ 2 + (1 / 2) * ‖u‖ ^ 2

lemma smoothObjective_def (SBar : U →L[ℝ] Y) (y₀ y_d : Y) (γ_d : ℝ) (u : U) :
    smoothObjective SBar y₀ y_d γ_d u =
      (γ_d / 2) * ‖y₀ + SBar u - y_d‖ ^ 2 + (1 / 2) * ‖u‖ ^ 2 := rfl

@[simp, grind =]
lemma smoothObjective_apply (SBar : U →L[ℝ] Y) (y₀ y_d : Y) (γ_d : ℝ) (u : U) :
    smoothObjective SBar y₀ y_d γ_d u =
      (γ_d / 2) * ‖y₀ + SBar u - y_d‖ ^ 2 + (1 / 2) * ‖u‖ ^ 2 := rfl

/-- When $0 \le \gamma_d$, `smoothObjective` is nonnegative everywhere. -/
theorem smoothObjective_nonneg (SBar : U →L[ℝ] Y) (y₀ y_d : Y) {γ_d : ℝ} (hγd : 0 ≤ γ_d) (u : U) :
    0 ≤ smoothObjective SBar y₀ y_d γ_d u := by
  rw [smoothObjective_apply]; positivity

/-- Rescaling identity connecting `smoothObjective` to `OptimalControl.reducedTrackingCost`
for $\gamma_d \ne 0$: $J(u) = \gamma_d \, J_r(u; \gamma_d^{-1})$. -/
theorem smoothObjective_eq_gamma_mul_reducedTrackingCost (SBar : U →L[ℝ] Y) (y₀ y_d : Y)
    {γ_d : ℝ} (hγd : γ_d ≠ 0) (u : U) :
    smoothObjective SBar y₀ y_d γ_d u =
      γ_d * OptimalControl.reducedTrackingCost SBar y₀ y_d γ_d⁻¹ u := by
  rw [smoothObjective_apply, OptimalControl.reducedTrackingCost_apply]
  field_simp [hγd]

section CompleteSpaces

variable [CompleteSpace U] [CompleteSpace Y]

/-- Riesz gradient $DJ(u) = u + \gamma_d \bar{S}^*(y_0 + \bar{S} u - y_d)$ of `smoothObjective`. -/
noncomputable def smoothObjectiveGrad (SBar : U →L[ℝ] Y) (y₀ y_d : Y) (γ_d : ℝ) (u : U) : U :=
  u + γ_d • SBar.adjoint (y₀ + SBar u - y_d)

lemma smoothObjectiveGrad_def (SBar : U →L[ℝ] Y) (y₀ y_d : Y) (γ_d : ℝ) (u : U) :
    smoothObjectiveGrad SBar y₀ y_d γ_d u = u + γ_d • SBar.adjoint (y₀ + SBar u - y_d) := rfl

@[simp, grind =]
lemma smoothObjectiveGrad_apply (SBar : U →L[ℝ] Y) (y₀ y_d : Y) (γ_d : ℝ) (u : U) :
    smoothObjectiveGrad SBar y₀ y_d γ_d u = u + γ_d • SBar.adjoint (y₀ + SBar u - y_d) := rfl

/-- Rescaling identity connecting `smoothObjectiveGrad` to `OptimalControl.reducedTrackingGrad`
for $\gamma_d \ne 0$. -/
theorem smoothObjectiveGrad_eq_gamma_mul_reducedTrackingGrad (SBar : U →L[ℝ] Y) (y₀ y_d : Y)
    {γ_d : ℝ} (hγd : γ_d ≠ 0) (u : U) :
    smoothObjectiveGrad SBar y₀ y_d γ_d u =
      γ_d • OptimalControl.reducedTrackingGrad SBar y₀ y_d γ_d⁻¹ u := by
  rw [smoothObjectiveGrad_apply, OptimalControl.reducedTrackingGrad_apply, smul_add, smul_smul,
    mul_inv_cancel₀ hγd, one_smul, add_comm]

/-- Explicit Fréchet differentiability of `smoothObjective` with Riesz gradient
`smoothObjectiveGrad`. -/
theorem hasFDerivAt_smoothObjective (SBar : U →L[ℝ] Y) (y₀ y_d : Y) (γ_d : ℝ) (u : U) :
    HasFDerivAt (smoothObjective SBar y₀ y_d γ_d)
      ((innerSL ℝ) (smoothObjectiveGrad SBar y₀ y_d γ_d u)) u := by
  by_cases hγd : γ_d = 0
  · subst hγd
    have hfun : smoothObjective SBar y₀ y_d 0 =
        OptimalControl.reducedTrackingCost (0 : U →L[ℝ] Y) 0 0 1 := by
      ext v
      simp [smoothObjective_apply, OptimalControl.reducedTrackingCost_apply]
    have hgrad : smoothObjectiveGrad SBar y₀ y_d 0 u =
        OptimalControl.reducedTrackingGrad (0 : U →L[ℝ] Y) 0 0 1 u := by
      simp [smoothObjectiveGrad_apply, OptimalControl.reducedTrackingGrad_apply]
    rw [hfun, hgrad]
    exact OptimalControl.hasFDerivAt_reducedTrackingCost (0 : U →L[ℝ] Y) 0 0 1 u
  · have hfun : smoothObjective SBar y₀ y_d γ_d =
        fun v ↦ γ_d * OptimalControl.reducedTrackingCost SBar y₀ y_d γ_d⁻¹ v :=
      funext (smoothObjective_eq_gamma_mul_reducedTrackingCost SBar y₀ y_d hγd)
    rw [hfun, smoothObjectiveGrad_eq_gamma_mul_reducedTrackingGrad SBar y₀ y_d hγd]
    have h1 := (OptimalControl.hasFDerivAt_reducedTrackingCost SBar y₀ y_d γ_d⁻¹ u).const_mul γ_d
    convert h1 using 1
    ext h
    simp [innerSL_apply_apply]

/-- Exact quadratic difference identity for `smoothObjective`:
$J(u_1) - J(u_2) = \langle DJ(u_2), u_1 - u_2 \rangle + \frac{\gamma_d}{2} \|\bar{S}(u_1 - u_2)\|^2
+ \frac{1}{2} \|u_1 - u_2\|^2$. -/
theorem smoothObjective_sub_eq (SBar : U →L[ℝ] Y) (y₀ y_d : Y) (γ_d : ℝ) (u₁ u₂ : U) :
    smoothObjective SBar y₀ y_d γ_d u₁ - smoothObjective SBar y₀ y_d γ_d u₂ =
      ⟪smoothObjectiveGrad SBar y₀ y_d γ_d u₂, u₁ - u₂⟫_ℝ +
        (γ_d / 2) * ‖SBar (u₁ - u₂)‖ ^ 2 + (1 / 2) * ‖u₁ - u₂‖ ^ 2 := by
  rw [smoothObjective_apply, smoothObjective_apply, smoothObjectiveGrad_apply]
  have hstate : y₀ + SBar u₁ - y_d = (y₀ + SBar u₂ - y_d) + SBar (u₁ - u₂) := by
    rw [map_sub]; abel
  have hu_norm : ‖u₁‖ ^ 2 = ‖u₂‖ ^ 2 + 2 * ⟪u₂, u₁ - u₂⟫_ℝ + ‖u₁ - u₂‖ ^ 2 := by
    conv_lhs => rw [show u₁ = u₂ + (u₁ - u₂) by abel]
    exact norm_add_sq_real u₂ (u₁ - u₂)
  rw [hstate, norm_add_sq_real, hu_norm, inner_add_left, real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left]
  ring

/-- Difference formula for `smoothObjectiveGrad`:
$DJ(u_1) - DJ(u_2) = (u_1 - u_2) + \gamma_d \bar{S}^*(\bar{S}(u_1 - u_2))$. -/
theorem smoothObjectiveGrad_sub_eq (SBar : U →L[ℝ] Y) (y₀ y_d : Y) (γ_d : ℝ) (u₁ u₂ : U) :
    smoothObjectiveGrad SBar y₀ y_d γ_d u₁ - smoothObjectiveGrad SBar y₀ y_d γ_d u₂ =
      (u₁ - u₂) + γ_d • SBar.adjoint (SBar (u₁ - u₂)) := by
  simp only [smoothObjectiveGrad_apply]
  have harg : (y₀ + SBar u₁ - y_d) - (y₀ + SBar u₂ - y_d) = SBar (u₁ - u₂) := by
    rw [map_sub]; abel
  calc
    (u₁ + γ_d • SBar.adjoint (y₀ + SBar u₁ - y_d)) -
        (u₂ + γ_d • SBar.adjoint (y₀ + SBar u₂ - y_d))
        = (u₁ - u₂) + γ_d • (SBar.adjoint (y₀ + SBar u₁ - y_d) -
            SBar.adjoint (y₀ + SBar u₂ - y_d)) := by rw [smul_sub]; abel
    _ = (u₁ - u₂) + γ_d • SBar.adjoint (SBar (u₁ - u₂)) := by rw [← map_sub, harg]

/-- Exact coercivity inner-product identity for `smoothObjectiveGrad`:
$\langle DJ(u_1) - DJ(u_2), u_1 - u_2 \rangle =
\|u_1 - u_2\|^2 + \gamma_d \|\bar{S}(u_1 - u_2)\|^2$. -/
theorem inner_smoothObjectiveGrad_sub_eq (SBar : U →L[ℝ] Y) (y₀ y_d : Y) (γ_d : ℝ) (u₁ u₂ : U) :
    ⟪smoothObjectiveGrad SBar y₀ y_d γ_d u₁ - smoothObjectiveGrad SBar y₀ y_d γ_d u₂,
      u₁ - u₂⟫_ℝ = ‖u₁ - u₂‖ ^ 2 + γ_d * ‖SBar (u₁ - u₂)‖ ^ 2 := by
  rw [smoothObjectiveGrad_sub_eq, inner_add_left, real_inner_self_eq_norm_sq,
    real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]

/-- Modulus-$1$ strong monotonicity of $DJ$ when $0 \le \gamma_d$:
$\|u_1 - u_2\|^2 \le \langle DJ(u_1) - DJ(u_2), u_1 - u_2 \rangle$. -/
theorem inner_smoothObjectiveGrad_sub_ge (SBar : U →L[ℝ] Y) (y₀ y_d : Y)
    {γ_d : ℝ} (hγd : 0 ≤ γ_d) (u₁ u₂ : U) :
    ‖u₁ - u₂‖ ^ 2 ≤
      ⟪smoothObjectiveGrad SBar y₀ y_d γ_d u₁ - smoothObjectiveGrad SBar y₀ y_d γ_d u₂,
        u₁ - u₂⟫_ℝ := by
  rw [inner_smoothObjectiveGrad_sub_eq]
  linarith [mul_nonneg hγd (sq_nonneg ‖SBar (u₁ - u₂)‖)]

/-- Strong convexity descent inequality with modulus $1$ for $J$ when $0 \le \gamma_d$:
$J(u_2) + \langle DJ(u_2), u_1 - u_2 \rangle + \frac{1}{2} \|u_1 - u_2\|^2 \le J(u_1)$. -/
theorem smoothObjective_sub_ge_strongConvex (SBar : U →L[ℝ] Y) (y₀ y_d : Y)
    {γ_d : ℝ} (hγd : 0 ≤ γ_d) (u₁ u₂ : U) :
    smoothObjective SBar y₀ y_d γ_d u₂ + ⟪smoothObjectiveGrad SBar y₀ y_d γ_d u₂, u₁ - u₂⟫_ℝ +
        (1 / 2) * ‖u₁ - u₂‖ ^ 2 ≤
      smoothObjective SBar y₀ y_d γ_d u₁ := by
  have hexp := smoothObjective_sub_eq SBar y₀ y_d γ_d u₁ u₂
  have hnonneg : 0 ≤ (γ_d / 2) * ‖SBar (u₁ - u₂)‖ ^ 2 := by positivity
  linarith

end CompleteSpaces

/-- Lipschitz constant $L = 1 + \gamma_d \|\bar{S}\|^2 = 1 + \gamma_d \|\bar{S}^* \bar{S}\|$
of the gradient operator $DJ$. -/
noncomputable def smoothLipConst (SBar : U →L[ℝ] Y) (γ_d : ℝ) : ℝ :=
  1 + γ_d * ‖SBar‖ ^ 2

lemma smoothLipConst_def (SBar : U →L[ℝ] Y) (γ_d : ℝ) :
    smoothLipConst SBar γ_d = 1 + γ_d * ‖SBar‖ ^ 2 := rfl

section CompleteLip

variable [CompleteSpace U] [CompleteSpace Y]

/-- Hilbert $C^*$-norm identity $\|\bar{S}^* \bar{S}\| = \|\bar{S}\|^2$. -/
theorem opNorm_adjoint_comp_self_eq_sq (SBar : U →L[ℝ] Y) :
    ‖SBar.adjoint.comp SBar‖ = ‖SBar‖ ^ 2 := by
  refine le_antisymm ?_ ?_
  · calc
      ‖SBar.adjoint.comp SBar‖ ≤ ‖SBar.adjoint‖ * ‖SBar‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖SBar‖ * ‖SBar‖ := by rw [LinearIsometryEquiv.norm_map]
      _ = ‖SBar‖ ^ 2 := by ring
  · have hbound : ‖SBar‖ ≤ Real.sqrt ‖SBar.adjoint.comp SBar‖ := by
      refine ContinuousLinearMap.opNorm_le_bound SBar (Real.sqrt_nonneg _) fun u ↦ ?_
      have hsq : ‖SBar u‖ ^ 2 ≤ ‖SBar.adjoint.comp SBar‖ * ‖u‖ ^ 2 := by
        calc
          ‖SBar u‖ ^ 2 = ⟪SBar u, SBar u⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
          _ = ⟪u, SBar.adjoint (SBar u)⟫_ℝ := (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
          _ ≤ ‖u‖ * ‖SBar.adjoint (SBar u)‖ := real_inner_le_norm _ _
          _ ≤ ‖u‖ * (‖SBar.adjoint.comp SBar‖ * ‖u‖) :=
            mul_le_mul_of_nonneg_left ((SBar.adjoint.comp SBar).le_opNorm u) (norm_nonneg u)
          _ = ‖SBar.adjoint.comp SBar‖ * ‖u‖ ^ 2 := by ring
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
        mul_pow, Real.sq_sqrt (norm_nonneg _)]
      exact hsq
    calc
      ‖SBar‖ ^ 2 ≤ (Real.sqrt ‖SBar.adjoint.comp SBar‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hbound 2
      _ = ‖SBar.adjoint.comp SBar‖ := Real.sq_sqrt (norm_nonneg _)

/-- Equivalence with the paper's formula $L = 1 + \gamma_d \|\bar{S}^* \bar{S}\|$. -/
theorem smoothLipConst_eq_opNorm_adjoint_comp (SBar : U →L[ℝ] Y) (γ_d : ℝ) :
    smoothLipConst SBar γ_d = 1 + γ_d * ‖SBar.adjoint.comp SBar‖ := by
  rw [smoothLipConst_def, opNorm_adjoint_comp_self_eq_sq]

end CompleteLip

/-- For $0 \le \gamma_d$, `1 ≤ smoothLipConst SBar γ_d`. -/
theorem one_le_smoothLipConst (SBar : U →L[ℝ] Y) {γ_d : ℝ} (hγd : 0 ≤ γ_d) :
    1 ≤ smoothLipConst SBar γ_d := by
  rw [smoothLipConst_def]; linarith [mul_nonneg hγd (sq_nonneg ‖SBar‖)]

/-- For $0 \le \gamma_d$, `0 < smoothLipConst SBar γ_d`. -/
theorem smoothLipConst_pos (SBar : U →L[ℝ] Y) {γ_d : ℝ} (hγd : 0 ≤ γ_d) :
    0 < smoothLipConst SBar γ_d :=
  lt_of_lt_of_le zero_lt_one (one_le_smoothLipConst SBar hγd)

section CompleteLipGrad

variable [CompleteSpace U] [CompleteSpace Y]

/-- Global $L$-Lipschitz continuity $\|DJ(u_1) - DJ(u_2)\| \le L \|u_1 - u_2\|$ for
$0 \le \gamma_d$. -/
theorem norm_smoothObjectiveGrad_sub_le (SBar : U →L[ℝ] Y) (y₀ y_d : Y)
    {γ_d : ℝ} (hγd : 0 ≤ γ_d) (u₁ u₂ : U) :
    ‖smoothObjectiveGrad SBar y₀ y_d γ_d u₁ - smoothObjectiveGrad SBar y₀ y_d γ_d u₂‖ ≤
      smoothLipConst SBar γ_d * ‖u₁ - u₂‖ := by
  rw [smoothObjectiveGrad_sub_eq, smoothLipConst_def]
  calc
    ‖(u₁ - u₂) + γ_d • SBar.adjoint (SBar (u₁ - u₂))‖
        ≤ ‖u₁ - u₂‖ + ‖γ_d • SBar.adjoint (SBar (u₁ - u₂))‖ := norm_add_le _ _
    _ = ‖u₁ - u₂‖ + γ_d * ‖SBar.adjoint (SBar (u₁ - u₂))‖ := by
        rw [norm_smul, Real.norm_of_nonneg hγd]
    _ ≤ ‖u₁ - u₂‖ + γ_d * (‖SBar.adjoint‖ * ‖SBar (u₁ - u₂)‖) := by
        gcongr; exact SBar.adjoint.le_opNorm _
    _ ≤ ‖u₁ - u₂‖ + γ_d * (‖SBar‖ * (‖SBar‖ * ‖u₁ - u₂‖)) := by
        rw [LinearIsometryEquiv.norm_map]; gcongr; exact SBar.le_opNorm _
    _ = (1 + γ_d * ‖SBar‖ ^ 2) * ‖u₁ - u₂‖ := by ring

/-- Cocoercivity / $L$-smoothness descent inequality for $J$ when $0 \le \gamma_d$:
$J(u_2) + \langle DJ(u_2), u_1 - u_2 \rangle + \frac{1}{2L} \|DJ(u_1) - DJ(u_2)\|^2 \le J(u_1)$. -/
theorem smoothObjective_sub_ge_lip (SBar : U →L[ℝ] Y) (y₀ y_d : Y)
    {γ_d : ℝ} (hγd : 0 ≤ γ_d) (u₁ u₂ : U) :
    smoothObjective SBar y₀ y_d γ_d u₂ + ⟪smoothObjectiveGrad SBar y₀ y_d γ_d u₂, u₁ - u₂⟫_ℝ +
        (1 / (2 * smoothLipConst SBar γ_d)) *
          ‖smoothObjectiveGrad SBar y₀ y_d γ_d u₁ - smoothObjectiveGrad SBar y₀ y_d γ_d u₂‖ ^ 2 ≤
      smoothObjective SBar y₀ y_d γ_d u₁ := by
  set L := smoothLipConst SBar γ_d
  have hL_pos : 0 < L := smoothLipConst_pos SBar hγd
  set d := u₁ - u₂
  set w := SBar.adjoint (SBar d)
  have hgrad_norm : ‖smoothObjectiveGrad SBar y₀ y_d γ_d u₁ -
      smoothObjectiveGrad SBar y₀ y_d γ_d u₂‖ ^ 2 ≤
      L * (‖d‖ ^ 2 + γ_d * ‖SBar d‖ ^ 2) := by
    have hdiff := smoothObjectiveGrad_sub_eq SBar y₀ y_d γ_d u₁ u₂
    have hinner : ⟪d, γ_d • w⟫_ℝ = γ_d * ‖SBar d‖ ^ 2 := by
      dsimp only [w]
      rw [real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
        real_inner_self_eq_norm_sq]
    have hw_norm : ‖w‖ ^ 2 ≤ ‖SBar‖ ^ 2 * ‖SBar d‖ ^ 2 := by
      have h1 : ‖w‖ ≤ ‖SBar‖ * ‖SBar d‖ := by
        simpa only [w, LinearIsometryEquiv.norm_map] using SBar.adjoint.le_opNorm (SBar d)
      nlinarith [norm_nonneg w, norm_nonneg SBar, norm_nonneg (SBar d)]
    have hSd_norm : ‖SBar d‖ ^ 2 ≤ ‖SBar‖ ^ 2 * ‖d‖ ^ 2 := by
      have h1 := SBar.le_opNorm d
      nlinarith [norm_nonneg (SBar d), norm_nonneg SBar, norm_nonneg d]
    have hexp_grad : ‖d + γ_d • w‖ ^ 2 = ‖d‖ ^ 2 + 2 * γ_d * ‖SBar d‖ ^ 2 + γ_d ^ 2 * ‖w‖ ^ 2 := by
      rw [norm_add_sq_real, hinner, norm_smul, Real.norm_of_nonneg hγd]
      ring
    rw [hdiff, hexp_grad]
    dsimp only [L, smoothLipConst]
    have h1 : γ_d ^ 2 * ‖w‖ ^ 2 ≤ γ_d ^ 2 * (‖SBar‖ ^ 2 * ‖SBar d‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hw_norm (sq_nonneg γ_d)
    have h2 : γ_d * ‖SBar d‖ ^ 2 ≤ γ_d * (‖SBar‖ ^ 2 * ‖d‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hSd_norm hγd
    nlinarith
  have hquad := smoothObjective_sub_eq SBar y₀ y_d γ_d u₁ u₂
  have hdiv : (1 / (2 * L)) *
      ‖smoothObjectiveGrad SBar y₀ y_d γ_d u₁ - smoothObjectiveGrad SBar y₀ y_d γ_d u₂‖ ^ 2 ≤
      (1 / 2) * (‖d‖ ^ 2 + γ_d * ‖SBar d‖ ^ 2) := by
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    calc
      ‖smoothObjectiveGrad SBar y₀ y_d γ_d u₁ - smoothObjectiveGrad SBar y₀ y_d γ_d u₂‖ ^ 2
          ≤ L * (‖d‖ ^ 2 + γ_d * ‖SBar d‖ ^ 2) := hgrad_norm
      _ = 2 * L * ((1 / 2) * (‖d‖ ^ 2 + γ_d * ‖SBar d‖ ^ 2)) := by ring
  dsimp only [d] at hdiv
  linarith

end CompleteLipGrad

end SmoothObjective

/-! ### 2. Space-time cylinders and coercive parabolic state/adjoint superposition -/

section ParabolicOperators

/-- Space-time cylinder $\Omega \times (0, T)$ for a spatial domain $\Omega$ and time horizon $T$.
-/
def spaceTimeCylinder {E : Type*} (Ω : Set E) (T : ℝ) : Set (E × ℝ) :=
  Ω ×ˢ Set.Ioo 0 T

lemma spaceTimeCylinder_def {E : Type*} (Ω : Set E) (T : ℝ) :
    spaceTimeCylinder Ω T = Ω ×ˢ Set.Ioo 0 T := rfl

@[simp, grind =]
lemma mem_spaceTimeCylinder_iff {E : Type*} {Ω : Set E} {T : ℝ} {p : E × ℝ} :
    p ∈ spaceTimeCylinder Ω T ↔ p.1 ∈ Ω ∧ p.2 ∈ Set.Ioo 0 T := Iff.rfl

/-- Inclusion of control subdomain $\Omega_{\mathrm{sub}} \subseteq \Omega$ implies cylinder
inclusion $G = \Omega_{\mathrm{sub}} \times (0, T) \subseteq \Omega \times (0, T) = Q$. -/
theorem spaceTimeCylinder_mono {E : Type*} {Ω_sub Ω : Set E} (hsub : Ω_sub ⊆ Ω) (T : ℝ) :
    spaceTimeCylinder Ω_sub T ⊆ spaceTimeCylinder Ω T :=
  Set.prod_mono_left hsub

/-- Affine superposition $S(u) = y_0 + \bar{S} u$ for a coercive parabolic state equation
$O \psi \varphi = \langle f + C_{\mathrm{ctrl}} u, C \varphi \rangle$ with homogeneous state
operator $\bar{S} = \mathrm{OptimalControl.coerciveControlToObs}\ hO\ C$ and zero-control state
$y_0 = C(\mathrm{OptimalControl.coerciveStateSol}\ hO\ C\ f\ 0)$. -/
theorem parabolicCoerciveState_affine_eq {Z Y : Type*}
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {O : Z →L[ℝ] Z →L[ℝ] ℝ} (hO : IsCoercive O) (C : Z →L[ℝ] Y) (f u : Y) :
    C (OptimalControl.coerciveStateSol hO C f u) =
      C (OptimalControl.coerciveStateSol hO C f 0) +
        OptimalControl.coerciveControlToObs hO C u :=
  OptimalControl.obs_coerciveStateSol_eq hO C f u

/-- Backward adjoint parabolic identity $\bar{S}^*(S(u) - y_d) = C p$ where $p$ solves the
adjoint equation $O \tau p = \langle S(u) - y_d, C \tau \rangle$. -/
theorem parabolicCoerciveAdjoint_eq_adjoint_sub {Z Y : Type*}
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {O : Z →L[ℝ] Z →L[ℝ] ℝ} (hO : IsCoercive O) (C : Z →L[ℝ] Y) (f y_d u : Y) :
    (OptimalControl.coerciveControlToObs hO C).adjoint
        (C (OptimalControl.coerciveStateSol hO C f u) - y_d) =
      C (OptimalControl.coerciveAdjointSol hO C y_d (OptimalControl.coerciveStateSol hO C f u)) :=
  OptimalControl.adjoint_coerciveControlToObs_obs_sub hO C f y_d u

end ParabolicOperators

/-! ### 3. Full objective $\mathcal{J}$, augmented Lagrangian $L_\beta$, saddle points, and
existence -/

section SaddlePointAndExistence

variable {α : Type*} [MeasurableSpace α] {Y : Type*}
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Full nonsmooth control objective $\mathcal{J}(u) = J(u) + \gamma_s \|u\|_1$ on $L^2(\mu)$. -/
noncomputable def fullObjective {μ : Measure α} (SBar : Lp ℝ 2 μ →L[ℝ] Y) (y₀ y_d : Y)
    (γ_d γ_s : ℝ) (u : Lp ℝ 2 μ) : ℝ :=
  smoothObjective SBar y₀ y_d γ_d u + γ_s * l1NormLp u

lemma fullObjective_def {μ : Measure α} (SBar : Lp ℝ 2 μ →L[ℝ] Y) (y₀ y_d : Y)
    (γ_d γ_s : ℝ) (u : Lp ℝ 2 μ) :
    fullObjective SBar y₀ y_d γ_d γ_s u =
      smoothObjective SBar y₀ y_d γ_d u + γ_s * l1NormLp u := rfl

/-- Extended-real augmented Lagrangian functional
$L_\beta(u, z, \lambda) = J(u) + R(z) - \langle \lambda, u - z \rangle +
\frac{\beta}{2} \|u - z\|^2$ for the split parabolic optimal control problem. -/
noncomputable def parabolicAugLagrangian {μ : Measure α} (SBar : Lp ℝ 2 μ →L[ℝ] Y) (y₀ y_d : Y)
    (γ_d γ_s a b β : ℝ) (u z lam : Lp ℝ 2 μ) : EReal :=
  ((smoothObjective SBar y₀ y_d γ_d u : ℝ) : EReal) + nonsmoothReg μ γ_s a b z +
    ((-⟪lam, u - z⟫_ℝ + (β / 2) * ‖u - z‖ ^ 2 : ℝ) : EReal)

lemma parabolicAugLagrangian_def {μ : Measure α} (SBar : Lp ℝ 2 μ →L[ℝ] Y) (y₀ y_d : Y)
    (γ_d γ_s a b β : ℝ) (u z lam : Lp ℝ 2 μ) :
    parabolicAugLagrangian SBar y₀ y_d γ_d γ_s a b β u z lam =
      ((smoothObjective SBar y₀ y_d γ_d u : ℝ) : EReal) + nonsmoothReg μ γ_s a b z +
        ((-⟪lam, u - z⟫_ℝ + (β / 2) * ‖u - z‖ ^ 2 : ℝ) : EReal) := rfl

/-- Exact identification of `parabolicAugLagrangian` with `ADMM.admmAugLagrangian` under
$A = I$, $B = -I$, $c = 0$, and dual sign $-\lambda$. -/
theorem parabolicAugLagrangian_eq_admmAugLagrangian {μ : Measure α} (SBar : Lp ℝ 2 μ →L[ℝ] Y)
    (y₀ y_d : Y) (γ_d γ_s a b β : ℝ) (u z lam : Lp ℝ 2 μ) :
    parabolicAugLagrangian SBar y₀ y_d γ_d γ_s a b β u z lam =
      ADMM.admmAugLagrangian (fun v ↦ ((smoothObjective SBar y₀ y_d γ_d v : ℝ) : EReal))
        (nonsmoothReg μ γ_s a b) (ContinuousLinearMap.id ℝ (Lp ℝ 2 μ))
        (-ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) 0 β u z (-lam) := by
  rw [parabolicAugLagrangian_def, ADMM.admmAugLagrangian_eq]
  simp only [ContinuousLinearMap.id_apply, neg_apply, sub_zero,
    inner_neg_left, ← sub_eq_add_neg]

/-- Saddle-point variational-inequality optimality predicate for $\omega^* = (u^*, z^*, \lambda^*)$:
$u^* = z^* \in \mathcal{C}$ and
$J(u) + \gamma_s \|z\|_1 - J(u^*) - \gamma_s \|z^*\|_1 - \langle \lambda^*, u - z \rangle \ge 0$
for all $u \in L^2(\mu)$ and $z \in \mathcal{C}$. -/
def IsOptimalSaddlePoint {μ : Measure α} (SBar : Lp ℝ 2 μ →L[ℝ] Y) (y₀ y_d : Y)
    (γ_d γ_s a b : ℝ) (uStar zStar lamStar : Lp ℝ 2 μ) : Prop :=
  uStar = zStar ∧ zStar ∈ admissibleBox μ a b ∧
    ∀ (u : Lp ℝ 2 μ) {z : Lp ℝ 2 μ}, z ∈ admissibleBox μ a b →
      0 ≤ smoothObjective SBar y₀ y_d γ_d u + γ_s * l1NormLp z -
        smoothObjective SBar y₀ y_d γ_d uStar - γ_s * l1NormLp zStar -
        ⟪lamStar, u - z⟫_ℝ

lemma isOptimalSaddlePoint_def {μ : Measure α} (SBar : Lp ℝ 2 μ →L[ℝ] Y) (y₀ y_d : Y)
    (γ_d γ_s a b : ℝ) (uStar zStar lamStar : Lp ℝ 2 μ) :
    IsOptimalSaddlePoint SBar y₀ y_d γ_d γ_s a b uStar zStar lamStar =
      (uStar = zStar ∧ zStar ∈ admissibleBox μ a b ∧
        ∀ (u : Lp ℝ 2 μ) {z : Lp ℝ 2 μ}, z ∈ admissibleBox μ a b →
          0 ≤ smoothObjective SBar y₀ y_d γ_d u + γ_s * l1NormLp z -
            smoothObjective SBar y₀ y_d γ_d uStar - γ_s * l1NormLp zStar -
            ⟪lamStar, u - z⟫_ℝ) := rfl

/-- Any `IsOptimalSaddlePoint` $(u^*, z^*, \lambda^*)$ is globally optimal for $\mathcal{J}$ on
`admissibleBox μ a b`. -/
theorem IsOptimalSaddlePoint.primal_optimal {μ : Measure α} {SBar : Lp ℝ 2 μ →L[ℝ] Y}
    {y₀ y_d : Y} {γ_d γ_s a b : ℝ} {uStar zStar lamStar : Lp ℝ 2 μ}
    (hopt : IsOptimalSaddlePoint SBar y₀ y_d γ_d γ_s a b uStar zStar lamStar)
    {u : Lp ℝ 2 μ} (hu : u ∈ admissibleBox μ a b) :
    fullObjective SBar y₀ y_d γ_d γ_s uStar ≤ fullObjective SBar y₀ y_d γ_d γ_s u := by
  obtain ⟨huz, _, hvi⟩ := hopt
  have h := hvi u hu
  rw [sub_self, inner_zero_right, sub_zero, ← huz] at h
  rw [fullObjective_def, fullObjective_def]
  linarith

/-- KKT characterization of `IsOptimalSaddlePoint`: for $0 \le \gamma_d$,
$\omega^* = (u^*, z^*, \lambda^*)$ satisfies the saddle-point variational inequality if and only
if $u^* = z^*$, $DJ(u^*) = \lambda^*$, and $-\lambda^* \in \partial R(z^*)$. -/
theorem isOptimalSaddlePoint_iff_kkt [CompleteSpace Y] {μ : Measure α}
    (SBar : Lp ℝ 2 μ →L[ℝ] Y) (y₀ y_d : Y) {γ_d : ℝ} (hγd : 0 ≤ γ_d) (γ_s a b : ℝ)
    (uStar zStar lamStar : Lp ℝ 2 μ) :
    IsOptimalSaddlePoint SBar y₀ y_d γ_d γ_s a b uStar zStar lamStar ↔
      uStar = zStar ∧ smoothObjectiveGrad SBar y₀ y_d γ_d uStar = lamStar ∧
        MemSubdiffNonsmoothReg μ γ_s a b zStar (-lamStar) := by
  constructor
  · rintro ⟨huz, hzStar, hvi⟩
    refine ⟨huz, ?_, hzStar, fun w hw ↦ ?_⟩
    · apply ext_inner_right ℝ
      intro d
      have hlin : ∀ (v : Lp ℝ 2 μ) (t : ℝ), 0 < t →
          0 ≤ t * ⟪smoothObjectiveGrad SBar y₀ y_d γ_d uStar - lamStar, v⟫_ℝ +
            t ^ 2 * ((γ_d / 2) * ‖SBar v‖ ^ 2 + (1 / 2) * ‖v‖ ^ 2) := by
        intro v t ht
        have h := hvi (uStar + t • v) hzStar
        have hexp := smoothObjective_sub_eq SBar y₀ y_d γ_d (uStar + t • v) uStar
        rw [add_sub_cancel_left, map_smul, norm_smul, norm_smul, Real.norm_of_nonneg ht.le,
          mul_pow, mul_pow, real_inner_smul_right] at hexp
        have hinner_eq : ⟪lamStar, (uStar + t • v) - zStar⟫_ℝ = t * ⟪lamStar, v⟫_ℝ := by
          have hsplit : (uStar + t • v) - zStar = t • v := by rw [← huz]; abel
          rw [hsplit, real_inner_smul_right]
        rw [hinner_eq] at h
        rw [inner_sub_left]
        linarith
      have hnonneg : ∀ v : Lp ℝ 2 μ,
          0 ≤ ⟪smoothObjectiveGrad SBar y₀ y_d γ_d uStar - lamStar, v⟫_ℝ := by
        intro v
        set a₁ := ⟪smoothObjectiveGrad SBar y₀ y_d γ_d uStar - lamStar, v⟫_ℝ
        set b₁ := (γ_d / 2) * ‖SBar v‖ ^ 2 + (1 / 2) * ‖v‖ ^ 2
        have hb₁ : 0 ≤ b₁ := by dsimp only [b₁]; positivity
        by_contra ha
        push Not at ha
        rcases eq_or_lt_of_le hb₁ with hb0 | hbpos
        · have h1 := hlin v 1 zero_lt_one
          dsimp only [a₁, b₁] at hb0 ha
          rw [← hb0] at h1
          linarith
        · set t := (-a₁) / (2 * b₁)
          have ht : 0 < t := div_pos (neg_pos.mpr ha) (by linarith)
          have htb : t * b₁ = (-a₁) / 2 := by
            dsimp only [t]; field_simp [hbpos.ne']
          have h1 := hlin v t ht
          have h2 : t * a₁ + t ^ 2 * b₁ = t * (a₁ + t * b₁) := by ring
          have hneg_inner : a₁ + t * b₁ < 0 := by
            dsimp only [a₁, b₁] at htb ⊢; linarith
          have hneg_prod : t * (a₁ + t * b₁) < 0 := mul_neg_of_pos_of_neg ht hneg_inner
          dsimp only [a₁, b₁] at h2 hneg_prod
          linarith
      have h1 := hnonneg d
      have h2 := hnonneg (-d)
      rw [inner_neg_right] at h2
      rw [inner_sub_left] at h1 h2
      linarith
    · have h := hvi uStar hw
      have hinner_eq : ⟪lamStar, uStar - w⟫_ℝ = -⟪w - zStar, lamStar⟫_ℝ := by
        rw [huz, show zStar - w = -(w - zStar) by abel, inner_neg_right, real_inner_comm]
      rw [hinner_eq] at h
      rw [inner_neg_left]
      linarith [real_inner_comm (w - zStar) lamStar]
  · rintro ⟨huz, rfl, hsub⟩
    refine ⟨huz, hsub.1, fun u {z} hz ↦ ?_⟩
    have hsc := smoothObjective_sub_ge_strongConvex SBar y₀ y_d hγd u uStar
    have hsq : 0 ≤ (1 / 2 : ℝ) * ‖u - uStar‖ ^ 2 := by positivity
    have hR := hsub.2 z hz
    rw [inner_neg_left, real_inner_comm] at hR
    have hsplit : u - z = (u - uStar) - (z - zStar) := by rw [huz]; abel
    have hinner_eq : ⟪smoothObjectiveGrad SBar y₀ y_d γ_d uStar, u - z⟫_ℝ =
        ⟪smoothObjectiveGrad SBar y₀ y_d γ_d uStar, u - uStar⟫_ℝ -
          ⟪smoothObjectiveGrad SBar y₀ y_d γ_d uStar, z - zStar⟫_ℝ := by
      rw [hsplit, inner_sub_right]
    rw [hinner_eq]
    linarith [real_inner_comm (z - zStar) (smoothObjectiveGrad SBar y₀ y_d γ_d uStar)]

/-- Existence and uniqueness of the optimal control $u^* \in \mathcal{C}$ and saddle point
$(u^*, u^*, DJ(u^*))$ on a finite measure space when $a \le b$, $0 \le \gamma_d$, and
$0 \le \gamma_s$. -/
theorem existsUnique_optimalControl [CompleteSpace Y] {μ : Measure α} [IsFiniteMeasure μ]
    (SBar : Lp ℝ 2 μ →L[ℝ] Y) (y₀ y_d : Y) {γ_d γ_s a b : ℝ}
    (hγd : 0 ≤ γ_d) (hγs : 0 ≤ γ_s) (hab : a ≤ b) :
    ∃! uStar : Lp ℝ 2 μ,
      IsOptimalSaddlePoint SBar y₀ y_d γ_d γ_s a b uStar uStar
        (smoothObjectiveGrad SBar y₀ y_d γ_d uStar) := by
  set L := smoothLipConst SBar γ_d
  have hL_ge : 1 ≤ L := one_le_smoothLipConst SBar hγd
  set β : ℝ := L ^ 2
  have hβ_pos : 0 < β := by dsimp only [β]; positivity
  set T : Lp ℝ 2 μ → Lp ℝ 2 μ := fun u ↦
    lpBoxSoft μ hab (γ_s / β) (u - β⁻¹ • smoothObjectiveGrad SBar y₀ y_d γ_d u)
  have hfixed_iff : ∀ u : Lp ℝ 2 μ, Function.IsFixedPt T u ↔
      IsOptimalSaddlePoint SBar y₀ y_d γ_d γ_s a b u u
        (smoothObjectiveGrad SBar y₀ y_d γ_d u) := by
    intro u
    rw [isOptimalSaddlePoint_iff_kkt SBar y₀ y_d hγd γ_s a b]
    simp only [true_and, Function.IsFixedPt]
    dsimp only [T]
    rw [eq_comm, ← vi_iff_eq_lpBoxSoft hab hγs hβ_pos u
      (smoothObjectiveGrad SBar y₀ y_d γ_d u) u]
    constructor
    · rintro ⟨hmem, hvi⟩
      refine ⟨hmem, fun w hw ↦ ?_⟩
      have h := hvi w hw
      simp only [sub_self, smul_zero, sub_zero, inner_neg_left, real_inner_comm] at h ⊢
      linarith
    · intro hsub
      refine ⟨hsub.1, fun w hw ↦ ?_⟩
      have h := hsub.2 w hw
      simp only [sub_self, smul_zero, sub_zero, inner_neg_left, real_inner_comm] at h ⊢
      linarith
  set qSq : ℝ := 1 - 1 / L ^ 2
  have hqSq_nonneg : 0 ≤ qSq := by
    dsimp only [qSq]
    have hL2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith
    have : 1 / L ^ 2 ≤ 1 := div_le_one_of_le₀ hL2 (by positivity)
    linarith
  have hqSq_lt_one : qSq < 1 := by
    dsimp only [qSq]
    have : 0 < 1 / L ^ 2 := by positivity
    linarith
  set K : ℝ≥0 := ⟨Real.sqrt qSq, Real.sqrt_nonneg _⟩
  have hK_lt : K < 1 := by
    change Real.sqrt qSq < 1
    rw [Real.sqrt_lt' zero_lt_one, one_pow]
    exact hqSq_lt_one
  have hcontract : ContractingWith K T := by
    refine ⟨hK_lt, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    change ‖T u₁ - T u₂‖ ≤ Real.sqrt qSq * ‖u₁ - u₂‖
    set g₁ := smoothObjectiveGrad SBar y₀ y_d γ_d u₁
    set g₂ := smoothObjectiveGrad SBar y₀ y_d γ_d u₂
    have h1 := norm_lpBoxSoft_sub_le μ hab (div_nonneg hγs hβ_pos.le)
      (u₁ - β⁻¹ • g₁) (u₂ - β⁻¹ • g₂)
    have hdiff_eq : (u₁ - β⁻¹ • g₁) - (u₂ - β⁻¹ • g₂) = (u₁ - u₂) - β⁻¹ • (g₁ - g₂) := by
      rw [smul_sub]; abel
    have hsq : ‖(u₁ - u₂) - β⁻¹ • (g₁ - g₂)‖ ^ 2 ≤ qSq * ‖u₁ - u₂‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hβ_pos.le),
        real_inner_smul_right, real_inner_comm]
      have hmono := inner_smoothObjectiveGrad_sub_ge SBar y₀ y_d hγd u₁ u₂
      have hlip := norm_smoothObjectiveGrad_sub_le SBar y₀ y_d hγd u₁ u₂
      have hlip_sq : ‖g₁ - g₂‖ ^ 2 ≤ L ^ 2 * ‖u₁ - u₂‖ ^ 2 := by
        nlinarith [norm_nonneg (g₁ - g₂), norm_nonneg (u₁ - u₂)]
      have hcoeff_pos : 0 ≤ 2 * β⁻¹ := by positivity
      have hterm1 : 2 * β⁻¹ * ‖u₁ - u₂‖ ^ 2 ≤ 2 * β⁻¹ * ⟪g₁ - g₂, u₁ - u₂⟫_ℝ :=
        mul_le_mul_of_nonneg_left hmono hcoeff_pos
      have hterm2 : (β⁻¹ * ‖g₁ - g₂‖) ^ 2 ≤ β⁻¹ ^ 2 * (L ^ 2 * ‖u₁ - u₂‖ ^ 2) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hlip_sq (sq_nonneg _)
      have hid : (1 - 2 * β⁻¹ + β⁻¹ ^ 2 * L ^ 2) = qSq := by
        dsimp only [β, qSq]
        field_simp [hL_ge]
        ring
      nlinarith
    have hnorm_le : ‖(u₁ - u₂) - β⁻¹ • (g₁ - g₂)‖ ≤ Real.sqrt qSq * ‖u₁ - u₂‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
        mul_pow, Real.sq_sqrt hqSq_nonneg]
      exact hsq
    exact h1.trans (hdiff_eq ▸ hnorm_le)
  refine ⟨hcontract.fixedPoint T, (hfixed_iff _).mp (hcontract.fixedPoint_isFixedPt), ?_⟩
  intro u hu
  exact hcontract.fixedPoint_unique ((hfixed_iff u).mpr hu)

end SaddlePointAndExistence

end Papers.arxiv_2603_00769
