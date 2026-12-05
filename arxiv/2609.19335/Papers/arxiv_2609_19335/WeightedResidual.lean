

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Badr Oulgiht, "Deep Learning for Singular
   PDEs: A Weighted Neural Network Approach", arXiv:2609.19335v1,
   https://arxiv.org/abs/2609.19335v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19335.ConstrainedNetwork
public import Papers.arxiv_2609_19335.VariationalTheory

import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Singularity-Aware Weighted Residual Loss and Evaluation Metrics for Singular Elliptic PINNs

Formalizes the physics-informed differential residual, singularity-aware residual weighting,
standard and weighted collocation loss functionals, parameter-space smoothness and compact-set
optimization, and quantitative $L^2$, $L^\infty$, and test-residual evaluation metrics of
Badr Oulgiht, *Deep Learning for Singular PDEs: A Weighted Neural Network Approach*
(`arXiv:2609.19335v1`, `main.tex`).

## Main declarations

- **Coordinate Laplacian & 1D bridge**: `laplacian_eq_sum_second_partial`,
  `laplacian_hardConstrainedNN_eq_sum_second_partial`, `laplacian_comp_euclid1D_symm`,
  `laplacian_hardConstrainedNN_boundaryFactorEuclid1D`.
- **Residuals & PDE equivalence**: `forcedPdeResidual`, `pdeResidual`, `physicsResidual`,
  `isClassicalSingularDirichletSol_hardConstrainedNN_iff`, `contDiffOn_physicsResidual_uncurry`,
  `tendsto_physicsResidual_frontier_atBot`.
- **Weighted loss & optimization**: `pointwiseWeight`, `singularityWeight`, `collocationMSE`,
  `weightedCollocationLoss`, `standardResidualLoss`, `weightedResidualLoss`,
  `weightedResidualLoss_eq_standard_add_beta_mul`, `standardResidualLoss_lt_weightedResidualLoss`,
  `contDiff_weightedResidualLoss_parameterEquiv`, `exists_isMinOn_weightedResidualLoss`.
- **Evaluation metrics & 1D invariance**: `l2NormOn`, `relativeL2Error`, `supNormOn`,
  `supNormOn_eq_eLpNorm_top_toReal`, `l2NormOn_le_sqrt_measure_mul_supNormOn`, `relativeLInfError`,
  `l2NormOn_euclid1D_image`, `supNormOn_euclid1D_image`, `residualMSE`, `physicsResidualMSE`.

## Source correspondence

From `main.tex` (`arXiv:2609.19335v1`), lines 350–376, 493–512,
and 747–1445:

- `\label{eq:mathematical_residual}`, `\label{eq:methodology_residual}`: `forcedPdeResidual`,
  `pdeResidual`, `pdeResidual_eq_forcedPdeResidual_zero`, `physicsResidual`.
- `\label{subsec:physics_residual}`, `\label{eq:nn_laplacian}`, `\label{eq:physics_residual}`,
  `\label{eq:collocation_set}`, `\label{eq:standard_residual_loss}`:
  `laplacian_eq_sum_second_partial`, `laplacian_hardConstrainedNN_eq_sum_second_partial`,
  `laplacian_comp_euclid1D_symm`, `laplacian_hardConstrainedNN_boundaryFactorEuclid1D`,
  `isClassicalSingularDirichletSol_hardConstrainedNN_iff`,
  `isClassicalSingularDirichletSol_hardConstrainedNN_iff_of_contDiff`,
  `contDiffAt_physicsResidual`, `contDiffOn_physicsResidual`, `contDiffOn_physicsResidual_uncurry`,
  `tendsto_singularSource_hardConstrainedNN_frontier`, `tendsto_physicsResidual_frontier_atBot`,
  `tendsto_abs_physicsResidual_frontier_atTop`, `collocationMSE`, `standardResidualLoss`.
- `\label{subsec:weighted_loss}`, `\label{subsec:training_procedure}`, `\label{alg:pinn}`,
  `\label{eq:weight_function}`, `\label{eq:weight_lower_bound}`, `\label{eq:weighted_loss}`,
  `\label{eq:standard_loss}`, `\label{eq:expanded_weighted_loss}`,
  `\label{eq:optimization_problem}`, `\label{eq:standard_loss_training}`,
  `\label{eq:weighted_loss_training}`: `pointwiseWeight`, `singularityWeight`,
  `one_lt_pointwiseWeight`, `one_lt_singularityWeight_of_mem`, `strictAntiOn_pointwiseWeight`,
  `singularityWeight_lt_of_hardConstrainedNN_lt`, `tendsto_pointwiseWeight_nhdsGT_zero`,
  `tendsto_singularityWeight_frontier_atTop`, `weightedCollocationLoss`, `weightedResidualLoss`,
  `weightedResidualLoss_expanded`, `weightedResidualLoss_eq_standard_add_beta_mul`,
  `weightedResidualLoss_zero_beta`, `tendsto_weightedResidualLoss_nhds_zero`,
  `standardResidualLoss_nonneg`, `weightedResidualLoss_nonneg`,
  `standardResidualLoss_le_weightedResidualLoss`, `standardResidualLoss_lt_weightedResidualLoss`,
  `weightedResidualLoss_mono_beta`, `weightedResidualLoss_strictMono_beta`,
  `weightedResidualLoss_eq_zero_iff_forall_physicsResidual_eq_zero`,
  `weightedResidualLoss_eq_zero_iff_standardResidualLoss_eq_zero`,
  `contDiff_standardResidualLoss_parameterEquiv`, `contDiff_weightedResidualLoss_parameterEquiv`,
  `bddBelow_range_weightedResidualLoss`, `exists_isMinOn_weightedResidualLoss`.
- `\label{subsec:evaluation_metrics}`, `\label{eq:relative_l2_error}`,
  `\label{eq:relative_linf_error}`, `\label{eq:residual_mse}`: `l2NormOn`,
  `l2NormOn_sq_eq_setIntegral`, `l2NormOn_eq_sqrt_setIntegral`, `l2NormOn_pos_of_continuousOn_pos`,
  `relativeL2Error`, `relativeL2Error_eq_zero_iff_ae`, `relativeL2Error_eq_zero_iff_eqOn`,
  `supNormOn`, `supNormOn_eq_eLpNorm_top_toReal`, `l2NormOn_le_sqrt_measure_mul_supNormOn`,
  `relativeLInfError`, `relativeLInfError_eq_zero_iff_eqOn`, `l2NormOn_euclid1D_image`,
  `relativeL2Error_euclid1D_image`, `supNormOn_euclid1D_image`, `relativeLInfError_euclid1D_image`,
  `residualMSE`, `physicsResidualMSE`, `residualMSE_nonneg`, `residualMSE_eq_zero_iff`.

-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2609_19335

/-! ### 1. Coordinate Laplacian Expansion and One-Dimensional Bridge -/

section CoordinateLaplacian

/-- Coordinate second-partial-derivative expansion of `Δ u x` on `ℝ^d` when `u` is `C^2` at `x`. -/
theorem laplacian_eq_sum_second_partial {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) :
    Δ u x = ∑ i : Fin d,
      deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦ u (x + s • EuclideanSpace.single i 1)) t) 0 := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hud : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y :=
    (hu.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hf']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.basisFun_apply]
  set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • e) e t := fun t ↦ by
    simpa [one_smul] using ((hasDerivAt_id t).smul_const e).const_add x
  have htend0 : Filter.Tendsto (fun t : ℝ ↦ x + t • e) (𝓝 0) (𝓝 x) := by
    simpa using (hline 0).continuousAt.tendsto
  have hev : (fun t : ℝ ↦ deriv (fun s : ℝ ↦ u (x + s • e)) t) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ fderiv ℝ u (x + t • e) e := by
    filter_upwards [htend0.eventually hud] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hline t)).deriv
  rw [hev.deriv_eq]
  have hg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ u y e)
      (fderiv ℝ (fun y ↦ fderiv ℝ u y e) x) (x + (0 : ℝ) • e) := by
    rw [zero_smul, add_zero]; exact (hf'.clm_apply (differentiableAt_const e)).hasFDerivAt
  exact (hg.comp_hasDerivAt 0 (hline 0)).deriv.symm

/-- Coordinate second-partial-derivative formula for `Δ (hardConstrainedNN η w θ) x` when `η` is
`C^2` at `x`. -/
theorem laplacian_hardConstrainedNN_eq_sum_second_partial {L d : ℕ}
    {η : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hη : ContDiffAt ℝ 2 η x) (w : Fin L → ℕ) (θ : (tanhMLPSpec d w).Parameters) :
    Δ (hardConstrainedNN η w θ) x = ∑ i : Fin d, deriv (fun t : ℝ ↦
      deriv (fun s : ℝ ↦ hardConstrainedNN η w θ (x + s • EuclideanSpace.single i 1)) t) 0 :=
  laplacian_eq_sum_second_partial (contDiffAt_hardConstrainedNN hη w θ)

/-- Pulling back `g : ℝ → ℝ` along `euclid1D.symm` identifies `Δ` at `euclid1D x` with `g''(x)`. -/
theorem laplacian_comp_euclid1D_symm (g : ℝ → ℝ) (x : ℝ) :
    Δ (g ∘ euclid1D.symm) (euclid1D x) = deriv (deriv g) x := by
  rw [congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right euclid1D.symm g) (euclid1D x),
    Function.comp_apply, euclid1D.symm_apply_apply,
    InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one]

/-- Evaluating `Δ (hardConstrainedNN boundaryFactorEuclid1D w θ)` at `euclid1D x` yields
`deriv (deriv (hardConstrainedNN1D w θ)) x`. -/
theorem laplacian_hardConstrainedNN_boundaryFactorEuclid1D {L : ℕ} (w : Fin L → ℕ)
    (θ : (tanhMLPSpec 1 w).Parameters) (x : ℝ) :
    Δ (hardConstrainedNN boundaryFactorEuclid1D w θ) (euclid1D x) =
      deriv (deriv (hardConstrainedNN1D w θ)) x := by
  have hfun : hardConstrainedNN boundaryFactorEuclid1D w θ =
      hardConstrainedNN1D w θ ∘ euclid1D.symm := funext fun y ↦ by
    rw [Function.comp_apply, hardConstrainedNN1D_eq_hardConstrainedNN, euclid1D.apply_symm_apply]
  rw [hfun, laplacian_comp_euclid1D_symm]

end CoordinateLaplacian

/-! ### 2. Differential Residuals, Classical Solutions, Smoothness, and Boundary Blow-Up -/

section PhysicsResidual

variable {L d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- Pointwise differential residual `-Δ u(x) - u(x)^{-α} - f(x)` of `-Δ u = u^{-α} + f` on `ℝ^d`. -/
noncomputable def forcedPdeResidual (α : ℝ) (f u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := -Δ u x - singularSource α (u x) - f x
theorem forcedPdeResidual_def (α : ℝ) (f u : EuclideanSpace ℝ (Fin d) → ℝ) :
    forcedPdeResidual α f u = fun x ↦ -Δ u x - singularSource α (u x) - f x := by rfl
@[simp, grind =] theorem forcedPdeResidual_apply (α : ℝ) (f u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    forcedPdeResidual α f u x = -Δ u x - singularSource α (u x) - f x := by rfl

/-- Pointwise differential residual `-Δ u(x) - u(x)^{-α}` of `-Δ u = u^{-α}` on `ℝ^d`. -/
noncomputable def pdeResidual (α : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := -Δ u x - singularSource α (u x)
theorem pdeResidual_def (α : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    pdeResidual α u = fun x ↦ -Δ u x - singularSource α (u x) := by rfl
@[simp, grind =] theorem pdeResidual_apply (α : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    pdeResidual α u x = -Δ u x - singularSource α (u x) := by rfl

/-- The unforced residual `pdeResidual α u` coincides with `forcedPdeResidual α 0 u`. -/
theorem pdeResidual_eq_forcedPdeResidual_zero (α : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    pdeResidual α u = forcedPdeResidual α 0 u := by ext x; simp

/-- Physics-informed neural residual `R(x; θ) = -Δ û(x; θ) - û(x; θ)^{-α}`. -/
noncomputable def physicsResidual (α : ℝ) (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : Fin L → ℕ) (θ : (tanhMLPSpec d w).Parameters) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  pdeResidual α (hardConstrainedNN η w θ) x
theorem physicsResidual_def (α : ℝ) (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : Fin L → ℕ) (θ : (tanhMLPSpec d w).Parameters) :
    physicsResidual α η w θ = pdeResidual α (hardConstrainedNN η w θ) := by rfl
theorem physicsResidual_eq_sub (α : ℝ) (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : Fin L → ℕ) (θ : (tanhMLPSpec d w).Parameters) (x : EuclideanSpace ℝ (Fin d)) :
    physicsResidual α η w θ x =
      -Δ (hardConstrainedNN η w θ) x - singularSource α (hardConstrainedNN η w θ x) := by rfl
@[simp, grind =] theorem physicsResidual_apply (α : ℝ) (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : Fin L → ℕ) (θ : (tanhMLPSpec d w).Parameters) (x : EuclideanSpace ℝ (Fin d)) :
    physicsResidual α η w θ x = -Δ (hardConstrainedNN η w θ) x -
      singularSource α (η x * Real.softplus (nnOutput d w θ x)) := by
  rw [physicsResidual_eq_sub, hardConstrainedNN_apply]

section BoundaryFactorProps

variable {η : EuclideanSpace ℝ (Fin d) → ℝ}

private lemma continuousOn_hardConstrainedNN_closure (hη_cont : ContinuousOn η (closure Ω))
    (w : Fin L → ℕ) (θ : (tanhMLPSpec d w).Parameters) :
    ContinuousOn (hardConstrainedNN η w θ) (closure Ω) := by
  rw [funext (hardConstrainedNN_apply η w θ)]
  exact hη_cont.mul ((contDiff_softplus (n := 0)).continuous.comp
    (contDiff_nnOutput d w θ (n := 0)).continuous).continuousOn

/-- Exact PDE characterization for hard-constrained PINNs: when `η ∈ C(Ω̄) ∩ C^2(Ω)` satisfies
`IsBoundaryFactor Ω η`, `hardConstrainedNN η w θ` solves `IsClassicalSingularDirichletSol Ω α` iff
`physicsResidual α η w θ` vanishes throughout `Ω`. -/
theorem isClassicalSingularDirichletSol_hardConstrainedNN_iff {α : ℝ}
    (hη : IsBoundaryFactor Ω η) (hη_cont : ContinuousOn η (closure Ω))
    (hη_cd : ∀ x ∈ Ω, ContDiffAt ℝ 2 η x) (w : Fin L → ℕ) (θ : (tanhMLPSpec d w).Parameters) :
    IsClassicalSingularDirichletSol Ω α (hardConstrainedNN η w θ) ↔
      ∀ x ∈ Ω, physicsResidual α η w θ x = 0 := by
  rw [isClassicalSingularDirichletSol_iff]
  refine ⟨fun h x hx ↦ sub_eq_zero.mpr (h.2.2.2.2 x hx),
    fun hpde ↦ ⟨continuousOn_hardConstrainedNN_closure hη_cont w θ,
      fun _ hx ↦ contDiffAt_hardConstrainedNN (hη_cd _ hx) w θ,
      fun _ hx ↦ hardConstrainedNN_pos_of_mem hη w θ hx,
      fun _ hx ↦ hardConstrainedNN_eq_zero_of_mem_frontier hη w θ hx,
      fun x hx ↦ sub_eq_zero.mp (hpde x hx)⟩⟩

/-- Smooth boundary-factor corollary: when `η ∈ C^2(ℝ^d)` satisfies `IsBoundaryFactor Ω η`,
`hardConstrainedNN η w θ` solves `IsClassicalSingularDirichletSol Ω α` iff `physicsResidual` is
identically zero on `Ω`. -/
theorem isClassicalSingularDirichletSol_hardConstrainedNN_iff_of_contDiff {α : ℝ}
    (hη : IsBoundaryFactor Ω η) (hη_cd : ContDiff ℝ 2 η) (w : Fin L → ℕ)
    (θ : (tanhMLPSpec d w).Parameters) :
    IsClassicalSingularDirichletSol Ω α (hardConstrainedNN η w θ) ↔
      ∀ x ∈ Ω, physicsResidual α η w θ x = 0 :=
  isClassicalSingularDirichletSol_hardConstrainedNN_iff hη hη_cd.continuous.continuousOn
    (fun _ _ ↦ hη_cd.contDiffAt) w θ

private lemma contDiff_laplacian_snd {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U : P × EuclideanSpace ℝ (Fin d) → ℝ} (hU : ContDiff ℝ (⊤ : ℕ∞) U) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : P × EuclideanSpace ℝ (Fin d) ↦ Δ (fun y ↦ U (p.1, y)) p.2) := by
  let E := EuclideanSpace ℝ (Fin d)
  have htop : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp
  have hD₁ : ContDiff ℝ (⊤ : ℕ∞) (fun p : P × E ↦ fderiv ℝ (fun y ↦ U (p.1, y)) p.2) :=
    ContDiff.fderiv (hU.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd))
      contDiff_snd htop
  have hD₂ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : P × E ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ U (p.1, z)) y) p.2) :=
    ContDiff.fderiv (hD₁.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd))
      contDiff_snd htop
  have htr : (fun p : P × E ↦ Δ (fun y ↦ U (p.1, y)) p.2) =
      TauCeti.traceL ∘ fun p : P × E ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ U (p.1, z)) y) p.2 :=
    funext fun p ↦ TauCeti.laplacian_eq_traceL (fun y ↦ U (p.1, y)) p.2
  exact htr ▸ TauCeti.traceL.contDiff.comp hD₂

private lemma contDiffAt_physicsResidual_uncurry (α : ℝ) (hη : IsBoundaryFactor Ω η)
    (hη_cd : ContDiff ℝ (⊤ : ℕ∞) η) {w : Fin L → ℕ}
    {p : ((tanhMLPSpec d w).ParameterIndex → ℝ) × EuclideanSpace ℝ (Fin d)} (hp : p.2 ∈ Ω) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q : ((tanhMLPSpec d w).ParameterIndex → ℝ) × EuclideanSpace ℝ (Fin d) ↦
        physicsResidual α η w ((tanhMLPSpec d w).parameterEquiv q.1) q.2) p := by
  have hU := contDiff_hardConstrainedNN_uncurry (n := (⊤ : ℕ∞)) hη_cd w
  rw [funext fun q : ((tanhMLPSpec d w).ParameterIndex → ℝ) × EuclideanSpace ℝ (Fin d) ↦
    physicsResidual_eq_sub α η w ((tanhMLPSpec d w).parameterEquiv q.1) q.2]
  exact (contDiff_laplacian_snd hU).neg.contDiffAt.sub
    ((contDiffAt_singularSource (hardConstrainedNN_pos_of_mem hη w _ hp) α).comp p hU.contDiffAt)

/-- Pointwise `C^∞` smoothness of `physicsResidual α η w θ` at `x ∈ Ω` under `IsBoundaryFactor Ω η`
and `ContDiff ℝ (⊤ : ℕ∞) η`. -/
theorem contDiffAt_physicsResidual (α : ℝ) (hη : IsBoundaryFactor Ω η)
    (hη_cd : ContDiff ℝ (⊤ : ℕ∞) η) (w : Fin L → ℕ) (θ : (tanhMLPSpec d w).Parameters)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    ContDiffAt ℝ (⊤ : ℕ∞) (physicsResidual α η w θ) x := by
  let v := (tanhMLPSpec d w).parameterEquiv.symm θ
  have heq : physicsResidual α η w θ =
      (fun q : ((tanhMLPSpec d w).ParameterIndex → ℝ) × EuclideanSpace ℝ (Fin d) ↦
        physicsResidual α η w ((tanhMLPSpec d w).parameterEquiv q.1) q.2) ∘
      fun y : EuclideanSpace ℝ (Fin d) ↦ (v, y) := by funext y; simp [v]
  exact heq ▸ (contDiffAt_physicsResidual_uncurry α hη hη_cd (p := (v, x)) hx).comp x
    (contDiff_const.prodMk contDiff_id).contDiffAt

/-- Interior `C^∞` smoothness of `physicsResidual α η w θ` on `Ω` under `IsBoundaryFactor Ω η` and
`ContDiff ℝ (⊤ : ℕ∞) η`. -/
theorem contDiffOn_physicsResidual (α : ℝ) (hη : IsBoundaryFactor Ω η)
    (hη_cd : ContDiff ℝ (⊤ : ℕ∞) η) (w : Fin L → ℕ) (θ : (tanhMLPSpec d w).Parameters) :
    ContDiffOn ℝ (⊤ : ℕ∞) (physicsResidual α η w θ) Ω :=
  fun _ hx ↦ (contDiffAt_physicsResidual α hη hη_cd w θ hx).contDiffWithinAt

/-- Joint `C^∞` smoothness of `physicsResidual` in flattened parameters and coordinates on
`Set.univ ×ˢ Ω` under `IsBoundaryFactor Ω η` and `ContDiff ℝ (⊤ : ℕ∞) η`. -/
theorem contDiffOn_physicsResidual_uncurry (α : ℝ) (hη : IsBoundaryFactor Ω η)
    (hη_cd : ContDiff ℝ (⊤ : ℕ∞) η) (w : Fin L → ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ((tanhMLPSpec d w).ParameterIndex → ℝ) × EuclideanSpace ℝ (Fin d) ↦
        physicsResidual α η w ((tanhMLPSpec d w).parameterEquiv p.1) p.2) (Set.univ ×ˢ Ω) :=
  fun _ hp ↦ (contDiffAt_physicsResidual_uncurry α hη hη_cd hp.2).contDiffWithinAt

private lemma tendsto_hardConstrainedNN_nhdsGT_zero_frontier (hη : IsBoundaryFactor Ω η)
    (hη_cont : ContinuousOn η (closure Ω)) (w : Fin L → ℕ) (θ : (tanhMLPSpec d w).Parameters)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ frontier Ω) :
    Filter.Tendsto (hardConstrainedNN η w θ) (nhdsWithin x₀ Ω) (nhdsWithin 0 (Set.Ioi 0)) := by
  have hc : Filter.Tendsto (hardConstrainedNN η w θ) (nhdsWithin x₀ Ω)
      (𝓝 (hardConstrainedNN η w θ x₀)) :=
    (continuousOn_hardConstrainedNN_closure hη_cont w θ x₀ hx₀.1).mono subset_closure
  rw [hardConstrainedNN_eq_zero_of_mem_frontier hη w θ hx₀] at hc
  exact tendsto_nhdsWithin_iff.mpr
    ⟨hc, eventually_mem_nhdsWithin.mono fun _ hx ↦ hardConstrainedNN_pos_of_mem hη w θ hx⟩

/-- For `α > 0`, `û(x; θ)^{-α} → +∞` as `x ∈ Ω` approaches `x₀ ∈ frontier Ω`. -/
theorem tendsto_singularSource_hardConstrainedNN_frontier {α : ℝ} (hα : 0 < α)
    (hη : IsBoundaryFactor Ω η) (hη_cont : ContinuousOn η (closure Ω))
    (w : Fin L → ℕ) (θ : (tanhMLPSpec d w).Parameters)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ frontier Ω) :
    Filter.Tendsto (fun x ↦ singularSource α (hardConstrainedNN η w θ x))
      (nhdsWithin x₀ Ω) Filter.atTop :=
  (tendsto_singularSource_nhdsGT_zero hα).comp
    (tendsto_hardConstrainedNN_nhdsGT_zero_frontier hη hη_cont w θ hx₀)

/-- Boundary residual blow-up for smooth hard-constrained PINNs: for `η ∈ C^2(ℝ^d)` satisfying
`IsBoundaryFactor Ω η` and `0 < α`, `physicsResidual α η w θ` diverges to `-∞` at `frontier Ω`. -/
theorem tendsto_physicsResidual_frontier_atBot {α : ℝ} (hα : 0 < α)
    (hη : IsBoundaryFactor Ω η) (hη_cd : ContDiff ℝ 2 η) (w : Fin L → ℕ)
    (θ : (tanhMLPSpec d w).Parameters) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ frontier Ω) :
    Filter.Tendsto (physicsResidual α η w θ) (nhdsWithin x₀ Ω) Filter.atBot := by
  have hlap : Filter.Tendsto (fun x ↦ -Δ (hardConstrainedNN η w θ) x)
      (nhdsWithin x₀ Ω) (𝓝 (-Δ (hardConstrainedNN η w θ) x₀)) :=
    ((contDiff_hardConstrainedNN hη_cd w θ).continuous_laplacian.neg.continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds
  have hsrc := tendsto_singularSource_hardConstrainedNN_frontier hα hη
    hη_cd.continuous.continuousOn w θ hx₀
  refine Filter.tendsto_atBot.mpr fun b ↦ ?_
  filter_upwards [hlap.eventually (gt_mem_nhds (lt_add_one _)),
    hsrc.eventually (Filter.eventually_ge_atTop (-Δ (hardConstrainedNN η w θ) x₀ + 1 - b))]
    with x hx₁ hx₂
  rw [physicsResidual_eq_sub]; linarith

/-- Magnitude blow-up `|R(x; θ)| → +∞` along `Ω` at `x₀ ∈ frontier Ω` for `η ∈ C^2(ℝ^d)`. -/
theorem tendsto_abs_physicsResidual_frontier_atTop {α : ℝ} (hα : 0 < α)
    (hη : IsBoundaryFactor Ω η) (hη_cd : ContDiff ℝ 2 η) (w : Fin L → ℕ)
    (θ : (tanhMLPSpec d w).Parameters) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ frontier Ω) :
    Filter.Tendsto (fun x ↦ |physicsResidual α η w θ x|) (nhdsWithin x₀ Ω) Filter.atTop :=
  Filter.tendsto_abs_atBot_atTop.comp
    (tendsto_physicsResidual_frontier_atBot hα hη hη_cd w θ hx₀)

end BoundaryFactorProps

end PhysicsResidual

/-! ### 3. Singularity-Aware Weights, Residual Losses, and Parameter Optimization -/

section PointwiseWeight

/-- Scalar singularity-aware weight `1 + β s^{-α}` as a function of predicted amplitude `s`. -/
noncomputable def pointwiseWeight (α β s : ℝ) : ℝ := 1 + β * singularSource α s
theorem pointwiseWeight_def (α β s : ℝ) :
    pointwiseWeight α β s = 1 + β * singularSource α s := by rfl
@[simp, grind =] theorem pointwiseWeight_zero_beta (α s : ℝ) : pointwiseWeight α 0 s = 1 := by
  rw [pointwiseWeight_def, zero_mul, add_zero]

private lemma one_le_pointwiseWeight (α : ℝ) {β s : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s) :
    1 ≤ pointwiseWeight α β s := by
  rw [pointwiseWeight_def]; linarith [mul_nonneg hβ (singularSource_nonneg hs α)]

/-- Strict lower bound `1 < pointwiseWeight α β s` for `0 < β` and `0 < s`. -/
theorem one_lt_pointwiseWeight (α : ℝ) {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) :
    1 < pointwiseWeight α β s := by
  rw [pointwiseWeight_def]; linarith [mul_pos hβ (singularSource_pos hs α)]

/-- For `0 < α` and `0 < β`, `pointwiseWeight α β` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_pointwiseWeight {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    StrictAntiOn (pointwiseWeight α β) (Set.Ioi 0) := fun _ hx _ hy hxy ↦ by
  rw [pointwiseWeight_def, pointwiseWeight_def]
  linarith [mul_lt_mul_of_pos_left (strictAntiOn_singularSource hα hx hy hxy) hβ]

/-- For `0 < α` and `0 < β`, `pointwiseWeight α β s → +∞` as `s → 0^+`. -/
theorem tendsto_pointwiseWeight_nhdsGT_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Filter.Tendsto (pointwiseWeight α β) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  refine Filter.tendsto_atTop.mpr fun b ↦ ?_
  filter_upwards [((tendsto_singularSource_nhdsGT_zero hα).const_mul_atTop hβ).eventually
    (Filter.eventually_ge_atTop (b - 1))] with s hs
  rw [pointwiseWeight_def]; linarith

end PointwiseWeight

section CollocationCombinators

variable {E : Type*} {N_r : ℕ}

/-- Unweighted mean-squared residual `(1 / N_r) ∑_{i=1}^{N_r} R(x_i)^2` over `X_r : Fin N_r → E`. -/
def collocationMSE (X_r : Fin N_r → E) (R : E → ℝ) : ℝ :=
  (N_r : ℝ)⁻¹ * ∑ i : Fin N_r, (R (X_r i)) ^ 2
theorem collocationMSE_def (X_r : Fin N_r → E) (R : E → ℝ) :
    collocationMSE X_r R = (N_r : ℝ)⁻¹ * ∑ i : Fin N_r, (R (X_r i)) ^ 2 := by rfl
@[simp, grind =] theorem collocationMSE_zero_right (X_r : Fin N_r → E) :
    collocationMSE X_r 0 = 0 := by simp [collocationMSE_def]

/-- Nonnegativity of `collocationMSE X_r R` for any collocation family `X_r` and residual `R`. -/
theorem collocationMSE_nonneg (X_r : Fin N_r → E) (R : E → ℝ) : 0 ≤ collocationMSE X_r R :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N_r)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For `0 < N_r`, `collocationMSE X_r R = 0` iff `R (X_r i) = 0` for all `i`. -/
theorem collocationMSE_eq_zero_iff (hN : 0 < N_r) (X_r : Fin N_r → E) (R : E → ℝ) :
    collocationMSE X_r R = 0 ↔ ∀ i, R (X_r i) = 0 := by
  rw [collocationMSE_def, mul_eq_zero_iff_left (inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne')),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]; simp

/-- Weighted mean-squared collocation loss `(1 / N_r) ∑_{i=1}^{N_r} W(x_i) R(x_i)^2`. -/
def weightedCollocationLoss (X_r : Fin N_r → E) (W R : E → ℝ) : ℝ :=
  (N_r : ℝ)⁻¹ * ∑ i : Fin N_r, W (X_r i) * (R (X_r i)) ^ 2
theorem weightedCollocationLoss_def (X_r : Fin N_r → E) (W R : E → ℝ) :
    weightedCollocationLoss X_r W R = (N_r : ℝ)⁻¹ * ∑ i : Fin N_r, W (X_r i) * (R (X_r i)) ^ 2 := by
  rfl
@[simp, grind =] theorem weightedCollocationLoss_const_one (X_r : Fin N_r → E) (R : E → ℝ) :
    weightedCollocationLoss X_r (fun _ ↦ 1) R = collocationMSE X_r R := by
  simp [weightedCollocationLoss_def, collocationMSE_def]
@[simp, grind =] theorem weightedCollocationLoss_zero_right (X_r : Fin N_r → E) (W : E → ℝ) :
    weightedCollocationLoss X_r W 0 = 0 := by simp [weightedCollocationLoss_def]

/-- Nonnegativity of `weightedCollocationLoss X_r W R` when `0 ≤ W (X_r i)` for all `i`. -/
theorem weightedCollocationLoss_nonneg {X_r : Fin N_r → E} {W : E → ℝ}
    (hW : ∀ i, 0 ≤ W (X_r i)) (R : E → ℝ) : 0 ≤ weightedCollocationLoss X_r W R :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N_r))
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hW i) (sq_nonneg _))

private lemma weightedCollocationLoss_mono_weight {X_r : Fin N_r → E} {W₁ W₂ : E → ℝ}
    (hW : ∀ i, W₁ (X_r i) ≤ W₂ (X_r i)) (R : E → ℝ) :
    weightedCollocationLoss X_r W₁ R ≤ weightedCollocationLoss X_r W₂ R :=
  mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hW i) (sq_nonneg _))
    (inv_nonneg.mpr (Nat.cast_nonneg N_r))

private lemma weightedCollocationLoss_strictMono_weight (hN : 0 < N_r) {X_r : Fin N_r → E}
    {W₁ W₂ R : E → ℝ} (hW : ∀ i, W₁ (X_r i) < W₂ (X_r i)) (hR : ∃ i, R (X_r i) ≠ 0) :
    weightedCollocationLoss X_r W₁ R < weightedCollocationLoss X_r W₂ R :=
  let ⟨i₀, hi₀⟩ := hR
  mul_lt_mul_of_pos_left
    (Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_right (hW i).le (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_right (hW i₀) (sq_pos_of_ne_zero hi₀)⟩)
    (inv_pos.mpr (Nat.cast_pos.mpr hN))

/-- When `1 ≤ W (X_r i)` for all `i`, `collocationMSE X_r R ≤ weightedCollocationLoss X_r W R`. -/
theorem collocationMSE_le_weightedCollocationLoss {X_r : Fin N_r → E} {W : E → ℝ}
    (hW : ∀ i, 1 ≤ W (X_r i)) (R : E → ℝ) :
    collocationMSE X_r R ≤ weightedCollocationLoss X_r W R := by
  rw [← weightedCollocationLoss_const_one]; exact weightedCollocationLoss_mono_weight hW R

/-- Strict amplification over unweighted MSE when `0 < N_r`, `1 < W (X_r i)` on `X_r`, and
`R (X_r i) ≠ 0` for some `i`. -/
theorem collocationMSE_lt_weightedCollocationLoss (hN : 0 < N_r) {X_r : Fin N_r → E}
    {W R : E → ℝ} (hW : ∀ i, 1 < W (X_r i)) (hR : ∃ i, R (X_r i) ≠ 0) :
    collocationMSE X_r R < weightedCollocationLoss X_r W R := by
  rw [← weightedCollocationLoss_const_one]; exact weightedCollocationLoss_strictMono_weight hN hW hR

/-- Under `0 < N_r` and `0 < W (X_r i)` on `X_r`, `weightedCollocationLoss X_r W R = 0` iff
`R (X_r i) = 0` for all `i`. -/
theorem weightedCollocationLoss_eq_zero_iff (hN : 0 < N_r) {X_r : Fin N_r → E} {W : E → ℝ}
    (hW : ∀ i, 0 < W (X_r i)) (R : E → ℝ) :
    weightedCollocationLoss X_r W R = 0 ↔ ∀ i, R (X_r i) = 0 := by
  rw [weightedCollocationLoss_def,
    mul_eq_zero_iff_left (inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne')),
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hW i).le (sq_nonneg _)]
  exact forall_congr' fun i ↦ by
    rw [imp_iff_right (Finset.mem_univ i), mul_eq_zero_iff_left (hW i).ne', sq_eq_zero_iff]

end CollocationCombinators

section NeuralWeightedLoss

variable {L d N_r : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- Singularity-aware spatial weighting function `w(x; θ) = 1 + β / û(x; θ)^α`. -/
noncomputable def singularityWeight (α β : ℝ) (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : Fin L → ℕ) (θ : (tanhMLPSpec d w).Parameters) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  pointwiseWeight α β (hardConstrainedNN η w θ x)
theorem singularityWeight_def (α β : ℝ) (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : Fin L → ℕ) (θ : (tanhMLPSpec d w).Parameters) :
    singularityWeight α β η w θ = fun x ↦ pointwiseWeight α β (hardConstrainedNN η w θ x) := by rfl
theorem singularityWeight_apply (α β : ℝ) (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : Fin L → ℕ) (θ : (tanhMLPSpec d w).Parameters) (x : EuclideanSpace ℝ (Fin d)) :
    singularityWeight α β η w θ x = 1 + β * singularSource α (hardConstrainedNN η w θ x) := by rfl
@[simp, grind =] theorem singularityWeight_zero_beta (α : ℝ) (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : Fin L → ℕ) (θ : (tanhMLPSpec d w).Parameters) (x : EuclideanSpace ℝ (Fin d)) :
    singularityWeight α 0 η w θ x = 1 := pointwiseWeight_zero_beta α _

/-- Standard unweighted PINN residual loss `L_std(θ) = (1 / N_r) ∑_{i=1}^{N_r} R(x_i; θ)^2`. -/
noncomputable def standardResidualLoss (α : ℝ) (η : EuclideanSpace ℝ (Fin d) → ℝ) (w : Fin L → ℕ)
    (X_r : Fin N_r → EuclideanSpace ℝ (Fin d)) (θ : (tanhMLPSpec d w).Parameters) : ℝ :=
  collocationMSE X_r (physicsResidual α η w θ)
theorem standardResidualLoss_def (α : ℝ) (η : EuclideanSpace ℝ (Fin d) → ℝ) (w : Fin L → ℕ)
    (X_r : Fin N_r → EuclideanSpace ℝ (Fin d)) (θ : (tanhMLPSpec d w).Parameters) :
    standardResidualLoss α η w X_r θ = collocationMSE X_r (physicsResidual α η w θ) := by rfl
theorem standardResidualLoss_apply (α : ℝ) (η : EuclideanSpace ℝ (Fin d) → ℝ) (w : Fin L → ℕ)
    (X_r : Fin N_r → EuclideanSpace ℝ (Fin d)) (θ : (tanhMLPSpec d w).Parameters) :
    standardResidualLoss α η w X_r θ =
      (N_r : ℝ)⁻¹ * ∑ i : Fin N_r, (physicsResidual α η w θ (X_r i)) ^ 2 := by rfl

/-- Singularity-aware weighted loss `L_w(θ) = (1 / N_r) ∑_{i=1}^{N_r} w(x_i; θ) R(x_i; θ)^2`. -/
noncomputable def weightedResidualLoss (α β : ℝ) (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : Fin L → ℕ) (X_r : Fin N_r → EuclideanSpace ℝ (Fin d))
    (θ : (tanhMLPSpec d w).Parameters) : ℝ :=
  weightedCollocationLoss X_r (singularityWeight α β η w θ) (physicsResidual α η w θ)
theorem weightedResidualLoss_def (α β : ℝ) (η : EuclideanSpace ℝ (Fin d) → ℝ) (w : Fin L → ℕ)
    (X_r : Fin N_r → EuclideanSpace ℝ (Fin d)) (θ : (tanhMLPSpec d w).Parameters) :
    weightedResidualLoss α β η w X_r θ =
      weightedCollocationLoss X_r (singularityWeight α β η w θ) (physicsResidual α η w θ) := by rfl
theorem weightedResidualLoss_apply (α β : ℝ) (η : EuclideanSpace ℝ (Fin d) → ℝ) (w : Fin L → ℕ)
    (X_r : Fin N_r → EuclideanSpace ℝ (Fin d)) (θ : (tanhMLPSpec d w).Parameters) :
    weightedResidualLoss α β η w X_r θ = (N_r : ℝ)⁻¹ * ∑ i : Fin N_r,
      singularityWeight α β η w θ (X_r i) * (physicsResidual α η w θ (X_r i)) ^ 2 := by rfl

/-- Expanded weighted residual loss `(1 / N_r) ∑ (1 + β / û(x_i; θ)^α) R(x_i; θ)^2`. -/
theorem weightedResidualLoss_expanded (α β : ℝ) (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : Fin L → ℕ) (X_r : Fin N_r → EuclideanSpace ℝ (Fin d))
    (θ : (tanhMLPSpec d w).Parameters) :
    weightedResidualLoss α β η w X_r θ = (N_r : ℝ)⁻¹ * ∑ i : Fin N_r,
      (1 + β * singularSource α (hardConstrainedNN η w θ (X_r i))) *
        (physicsResidual α η w θ (X_r i)) ^ 2 := by rfl

/-- Affine decomposition `L_w(θ) = L_std(θ) + β * (1 / N_r) ∑ û(x_i; θ)^{-α} R(x_i; θ)^2`. -/
theorem weightedResidualLoss_eq_standard_add_beta_mul (α β : ℝ)
    (η : EuclideanSpace ℝ (Fin d) → ℝ) (w : Fin L → ℕ)
    (X_r : Fin N_r → EuclideanSpace ℝ (Fin d)) (θ : (tanhMLPSpec d w).Parameters) :
    weightedResidualLoss α β η w X_r θ = standardResidualLoss α η w X_r θ +
      β * ((N_r : ℝ)⁻¹ * ∑ i : Fin N_r, singularSource α (hardConstrainedNN η w θ (X_r i)) *
        (physicsResidual α η w θ (X_r i)) ^ 2) := by
  rw [weightedResidualLoss_expanded, standardResidualLoss_apply]
  simp_rw [add_mul, one_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

/-- Setting `β = 0` in `weightedResidualLoss` recovers `standardResidualLoss` identically. -/
@[simp, grind =] theorem weightedResidualLoss_zero_beta (α : ℝ) (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : Fin L → ℕ) (X_r : Fin N_r → EuclideanSpace ℝ (Fin d))
    (θ : (tanhMLPSpec d w).Parameters) :
    weightedResidualLoss α 0 η w X_r θ = standardResidualLoss α η w X_r θ := by
  rw [weightedResidualLoss_eq_standard_add_beta_mul, zero_mul, add_zero]

/-- As `β → 0`, `weightedResidualLoss α β η w X_r θ → standardResidualLoss α η w X_r θ`. -/
theorem tendsto_weightedResidualLoss_nhds_zero (α : ℝ) (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : Fin L → ℕ) (X_r : Fin N_r → EuclideanSpace ℝ (Fin d))
    (θ : (tanhMLPSpec d w).Parameters) :
    Filter.Tendsto (fun β ↦ weightedResidualLoss α β η w X_r θ) (𝓝 0)
      (𝓝 (standardResidualLoss α η w X_r θ)) := by
  have hcont : Continuous (fun β : ℝ ↦ weightedResidualLoss α β η w X_r θ) := by
    rw [funext fun β ↦ weightedResidualLoss_eq_standard_add_beta_mul α β η w X_r θ]
    exact continuous_const.add (continuous_id.mul continuous_const)
  simpa [weightedResidualLoss_zero_beta] using (hcont.continuousAt (x := (0 : ℝ))).tendsto

/-- Nonnegativity of `standardResidualLoss` for all network parameters `θ`. -/
theorem standardResidualLoss_nonneg (α : ℝ) (η : EuclideanSpace ℝ (Fin d) → ℝ) (w : Fin L → ℕ)
    (X_r : Fin N_r → EuclideanSpace ℝ (Fin d)) (θ : (tanhMLPSpec d w).Parameters) :
    0 ≤ standardResidualLoss α η w X_r θ := collocationMSE_nonneg X_r _

section InteriorWeightedLoss

variable {η : EuclideanSpace ℝ (Fin d) → ℝ} {X_r : Fin N_r → EuclideanSpace ℝ (Fin d)}

private lemma one_le_singularityWeight_of_mem (α : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (hη : IsBoundaryFactor Ω η) (w : Fin L → ℕ) (θ : (tanhMLPSpec d w).Parameters)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) : 1 ≤ singularityWeight α β η w θ x :=
  one_le_pointwiseWeight α hβ (hardConstrainedNN_pos_of_mem hη w θ hx).le

/-- Strict interior weight lower bound `1 < singularityWeight α β η w θ x` on `Ω` for `0 < β`. -/
theorem one_lt_singularityWeight_of_mem (α : ℝ) {β : ℝ} (hβ : 0 < β)
    (hη : IsBoundaryFactor Ω η) (w : Fin L → ℕ) (θ : (tanhMLPSpec d w).Parameters)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) : 1 < singularityWeight α β η w θ x :=
  one_lt_pointwiseWeight α hβ (hardConstrainedNN_pos_of_mem hη w θ hx)

/-- Smaller positive predicted values receive strictly larger weights when `0 < α` and `0 < β`. -/
theorem singularityWeight_lt_of_hardConstrainedNN_lt {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {w : Fin L → ℕ} {θ : (tanhMLPSpec d w).Parameters} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : 0 < hardConstrainedNN η w θ x)
    (hxy : hardConstrainedNN η w θ x < hardConstrainedNN η w θ y) :
    singularityWeight α β η w θ y < singularityWeight α β η w θ x :=
  strictAntiOn_pointwiseWeight hα hβ hx (hx.trans hxy) hxy

/-- Boundary blow-up `singularityWeight α β η w θ x → +∞` at `frontier Ω` for `0 < α, β`. -/
theorem tendsto_singularityWeight_frontier_atTop {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hη : IsBoundaryFactor Ω η) (hη_cont : ContinuousOn η (closure Ω)) (w : Fin L → ℕ)
    (θ : (tanhMLPSpec d w).Parameters) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ frontier Ω) :
    Filter.Tendsto (singularityWeight α β η w θ) (nhdsWithin x₀ Ω) Filter.atTop :=
  (tendsto_pointwiseWeight_nhdsGT_zero hα hβ).comp
    (tendsto_hardConstrainedNN_nhdsGT_zero_frontier hη hη_cont w θ hx₀)

/-- Nonnegativity of `weightedResidualLoss` for `0 ≤ β` and interior points `X_r i ∈ Ω`. -/
theorem weightedResidualLoss_nonneg (α : ℝ) {β : ℝ} (hβ : 0 ≤ β) (hη : IsBoundaryFactor Ω η)
    (w : Fin L → ℕ) (hX : ∀ i, X_r i ∈ Ω) (θ : (tanhMLPSpec d w).Parameters) :
    0 ≤ weightedResidualLoss α β η w X_r θ :=
  weightedCollocationLoss_nonneg
    (fun i ↦ zero_le_one.trans (one_le_singularityWeight_of_mem α hβ hη w θ (hX i))) _

/-- For `0 ≤ β` and `X_r i ∈ Ω`, `standardResidualLoss ≤ weightedResidualLoss`. -/
theorem standardResidualLoss_le_weightedResidualLoss (α : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (hη : IsBoundaryFactor Ω η) (w : Fin L → ℕ) (hX : ∀ i, X_r i ∈ Ω)
    (θ : (tanhMLPSpec d w).Parameters) :
    standardResidualLoss α η w X_r θ ≤ weightedResidualLoss α β η w X_r θ :=
  collocationMSE_le_weightedCollocationLoss
    (fun i ↦ one_le_singularityWeight_of_mem α hβ hη w θ (hX i)) _

/-- Strict amplification `standardResidualLoss < weightedResidualLoss` when `0 < N_r`, `0 < β`,
`X_r i ∈ Ω`, and `physicsResidual ≠ 0` at some `X_r i`. -/
theorem standardResidualLoss_lt_weightedResidualLoss (hN : 0 < N_r) (α : ℝ) {β : ℝ} (hβ : 0 < β)
    (hη : IsBoundaryFactor Ω η) (w : Fin L → ℕ) (hX : ∀ i, X_r i ∈ Ω)
    {θ : (tanhMLPSpec d w).Parameters} (hR : ∃ i, physicsResidual α η w θ (X_r i) ≠ 0) :
    standardResidualLoss α η w X_r θ < weightedResidualLoss α β η w X_r θ :=
  collocationMSE_lt_weightedCollocationLoss hN
    (fun i ↦ one_lt_singularityWeight_of_mem α hβ hη w θ (hX i)) hR

/-- Monotonicity of `weightedResidualLoss` in `β` for interior collocation points `X_r i ∈ Ω`. -/
theorem weightedResidualLoss_mono_beta (α : ℝ) (hη : IsBoundaryFactor Ω η) (w : Fin L → ℕ)
    (hX : ∀ i, X_r i ∈ Ω) (θ : (tanhMLPSpec d w).Parameters) {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    weightedResidualLoss α β₁ η w X_r θ ≤ weightedResidualLoss α β₂ η w X_r θ :=
  weightedCollocationLoss_mono_weight (fun i ↦ by
    rw [singularityWeight_apply, singularityWeight_apply]
    linarith [mul_le_mul_of_nonneg_right hβ
      (singularSource_pos (hardConstrainedNN_pos_of_mem hη w θ (hX i)) α).le]) _

/-- Strict monotonicity of `weightedResidualLoss` in `β` when `0 < N_r`, `X_r i ∈ Ω`, and
`physicsResidual` is nonzero at some `X_r i`. -/
theorem weightedResidualLoss_strictMono_beta (hN : 0 < N_r) (α : ℝ) (hη : IsBoundaryFactor Ω η)
    (w : Fin L → ℕ) (hX : ∀ i, X_r i ∈ Ω) {θ : (tanhMLPSpec d w).Parameters}
    (hR : ∃ i, physicsResidual α η w θ (X_r i) ≠ 0) {β₁ β₂ : ℝ} (hβ : β₁ < β₂) :
    weightedResidualLoss α β₁ η w X_r θ < weightedResidualLoss α β₂ η w X_r θ :=
  weightedCollocationLoss_strictMono_weight hN (fun i ↦ by
    rw [singularityWeight_apply, singularityWeight_apply]
    linarith [mul_lt_mul_of_pos_right hβ
      (singularSource_pos (hardConstrainedNN_pos_of_mem hη w θ (hX i)) α)]) hR

/-- For `0 < N_r`, `0 ≤ β`, and `X_r i ∈ Ω`, `weightedResidualLoss = 0` iff `physicsResidual = 0`
on `X_r`. -/
theorem weightedResidualLoss_eq_zero_iff_forall_physicsResidual_eq_zero (hN : 0 < N_r) (α : ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (hη : IsBoundaryFactor Ω η) (w : Fin L → ℕ) (hX : ∀ i, X_r i ∈ Ω)
    (θ : (tanhMLPSpec d w).Parameters) :
    weightedResidualLoss α β η w X_r θ = 0 ↔ ∀ i, physicsResidual α η w θ (X_r i) = 0 :=
  weightedCollocationLoss_eq_zero_iff hN
    (fun i ↦ zero_lt_one.trans_le (one_le_singularityWeight_of_mem α hβ hη w θ (hX i))) _

/-- For `0 < N_r`, `0 ≤ β`, and `X_r i ∈ Ω`, `weightedResidualLoss = 0` iff
`standardResidualLoss = 0`. -/
theorem weightedResidualLoss_eq_zero_iff_standardResidualLoss_eq_zero (hN : 0 < N_r) (α : ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (hη : IsBoundaryFactor Ω η) (w : Fin L → ℕ) (hX : ∀ i, X_r i ∈ Ω)
    (θ : (tanhMLPSpec d w).Parameters) :
    weightedResidualLoss α β η w X_r θ = 0 ↔ standardResidualLoss α η w X_r θ = 0 := by
  rw [weightedResidualLoss_eq_zero_iff_forall_physicsResidual_eq_zero hN α hβ hη w hX θ,
    standardResidualLoss_def, collocationMSE_eq_zero_iff hN X_r]

private lemma contDiff_physicsResidual_at_point (α : ℝ) (hη : IsBoundaryFactor Ω η)
    (hη_cd : ContDiff ℝ (⊤ : ℕ∞) η) (w : Fin L → ℕ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun v : (tanhMLPSpec d w).ParameterIndex → ℝ ↦
        physicsResidual α η w ((tanhMLPSpec d w).parameterEquiv v) x) :=
  contDiff_iff_contDiffAt.mpr fun v ↦
    (contDiffAt_physicsResidual_uncurry α hη hη_cd (p := (v, x)) hx).comp v
      (contDiff_id.prodMk contDiff_const).contDiffAt

/-- Parameter-space `C^∞` smoothness of `standardResidualLoss` in flattened coordinates under
`IsBoundaryFactor Ω η`, `ContDiff ℝ (⊤ : ℕ∞) η`, and `∀ i, X_r i ∈ Ω`. -/
theorem contDiff_standardResidualLoss_parameterEquiv (α : ℝ) (hη : IsBoundaryFactor Ω η)
    (hη_cd : ContDiff ℝ (⊤ : ℕ∞) η) (w : Fin L → ℕ) (hX : ∀ i, X_r i ∈ Ω) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v : (tanhMLPSpec d w).ParameterIndex → ℝ ↦
      standardResidualLoss α η w X_r ((tanhMLPSpec d w).parameterEquiv v)) := by
  rw [funext fun v ↦ standardResidualLoss_apply α η w X_r ((tanhMLPSpec d w).parameterEquiv v)]
  exact contDiff_const.mul
    (ContDiff.sum fun i _ ↦ (contDiff_physicsResidual_at_point α hη hη_cd w (hX i)).pow 2)

/-- Parameter-space `C^∞` smoothness of `weightedResidualLoss` in flattened coordinates under
`IsBoundaryFactor Ω η`, `ContDiff ℝ (⊤ : ℕ∞) η`, and `∀ i, X_r i ∈ Ω`. -/
theorem contDiff_weightedResidualLoss_parameterEquiv (α β : ℝ) (hη : IsBoundaryFactor Ω η)
    (hη_cd : ContDiff ℝ (⊤ : ℕ∞) η) (w : Fin L → ℕ) (hX : ∀ i, X_r i ∈ Ω) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v : (tanhMLPSpec d w).ParameterIndex → ℝ ↦
      weightedResidualLoss α β η w X_r ((tanhMLPSpec d w).parameterEquiv v)) := by
  have hU := contDiff_hardConstrainedNN_uncurry (n := (⊤ : ℕ∞)) hη_cd w
  rw [funext fun v ↦ weightedResidualLoss_expanded α β η w X_r ((tanhMLPSpec d w).parameterEquiv v)]
  refine contDiff_const.mul (ContDiff.sum fun i _ ↦ ?_)
  have hsrc_i : ContDiff ℝ (⊤ : ℕ∞) (fun v : (tanhMLPSpec d w).ParameterIndex → ℝ ↦
      singularSource α (hardConstrainedNN η w ((tanhMLPSpec d w).parameterEquiv v) (X_r i))) :=
    contDiff_iff_contDiffAt.mpr fun v ↦
      (contDiffAt_singularSource (hardConstrainedNN_pos_of_mem hη w _ (hX i)) α).comp v
        (hU.comp (contDiff_id.prodMk contDiff_const)).contDiffAt
  exact (contDiff_const.add (contDiff_const.mul hsrc_i)).mul
    ((contDiff_physicsResidual_at_point α hη hη_cd w (hX i)).pow 2)

/-- Global lower-boundedness of `weightedResidualLoss` when `0 ≤ β` and `∀ i, X_r i ∈ Ω`. -/
theorem bddBelow_range_weightedResidualLoss (α : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (hη : IsBoundaryFactor Ω η) (w : Fin L → ℕ) (hX : ∀ i, X_r i ∈ Ω) :
    BddBelow (Set.range (weightedResidualLoss α β η w X_r)) :=
  ⟨0, by rintro _ ⟨θ, rfl⟩; exact weightedResidualLoss_nonneg α hβ hη w hX θ⟩

/-- Existence of a global minimizer `θ* ∈ K` of `weightedResidualLoss` on nonempty compact `K` in
`(tanhMLPSpec d w).Parameters` under `IsBoundaryFactor Ω η`, `ContDiff ℝ (⊤ : ℕ∞) η`, and
`∀ i, X_r i ∈ Ω`. -/
theorem exists_isMinOn_weightedResidualLoss (α β : ℝ) (hη : IsBoundaryFactor Ω η)
    (hη_cd : ContDiff ℝ (⊤ : ℕ∞) η) (w : Fin L → ℕ) (hX : ∀ i, X_r i ∈ Ω)
    {K : Set (tanhMLPSpec d w).Parameters} (hK_comp : IsCompact K) (hK_ne : K.Nonempty) :
    ∃ θStar ∈ K, IsMinOn (weightedResidualLoss α β η w X_r) K θStar := by
  have hsymm : Continuous (tanhMLPSpec d w).parameterEquiv.symm :=
    continuous_pi fun ⟨k, s⟩ ↦ s.casesOn
      (fun ⟨o, j⟩ ↦ by
        rw [funext fun θ ↦ (tanhMLPSpec d w).parameterEquiv_symm_apply_inl θ k o j]
        exact (continuous_apply j).comp
          ((continuous_apply o).comp (continuous_fst.comp (continuous_apply k))))
      (fun o ↦ by
        rw [funext fun θ ↦ (tanhMLPSpec d w).parameterEquiv_symm_apply_inr θ k o]
        exact (continuous_apply o).comp (continuous_snd.comp (continuous_apply k)))
  have heq : weightedResidualLoss α β η w X_r =
      (fun v ↦ weightedResidualLoss α β η w X_r ((tanhMLPSpec d w).parameterEquiv v)) ∘
      (tanhMLPSpec d w).parameterEquiv.symm := by funext θ; simp
  exact hK_comp.exists_isMinOn hK_ne (heq ▸
    ((contDiff_weightedResidualLoss_parameterEquiv α β hη hη_cd w hX).continuous.comp
      hsymm).continuousOn)

end InteriorWeightedLoss

end NeuralWeightedLoss

/-! ### 4. Evaluation Metrics and Isometric One-Dimensional Invariance -/

section EvaluationMetrics

variable {E : Type*}

/-- Real-valued $L^2(\Omega)$ seminorm `(eLpNorm u 2 (volume.restrict Ω)).toReal`. -/
noncomputable def l2NormOn [MeasureSpace E] (Ω : Set E) (u : E → ℝ) : ℝ :=
  (MeasureTheory.eLpNorm u 2 (volume.restrict Ω)).toReal
theorem l2NormOn_def [MeasureSpace E] (Ω : Set E) (u : E → ℝ) :
    l2NormOn Ω u = (MeasureTheory.eLpNorm u 2 (volume.restrict Ω)).toReal := by rfl
@[simp, grind =] theorem l2NormOn_zero [MeasureSpace E] (Ω : Set E) : l2NormOn Ω 0 = 0 := by
  simp [l2NormOn_def]

/-- Nonnegativity of `l2NormOn Ω u`. -/
theorem l2NormOn_nonneg [MeasureSpace E] (Ω : Set E) (u : E → ℝ) : 0 ≤ l2NormOn Ω u :=
  ENNReal.toReal_nonneg

/-- For `u ∈ L^2(Ω)`, `l2NormOn Ω u ^ 2 = ∫ x in Ω, (u x)^2`. -/
theorem l2NormOn_sq_eq_setIntegral [MeasureSpace E] {Ω : Set E} {u : E → ℝ}
    (hu : MemLp u 2 (volume.restrict Ω)) : l2NormOn Ω u ^ 2 = ∫ x in Ω, (u x) ^ 2 := by
  rw [l2NormOn_def, ← Lp.norm_toLp u hu, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (hu.coeFn_toLp.mono fun x hx ↦ ?_)
  dsimp only; rw [hx, RCLike.inner_apply, conj_trivial, sq]

/-- For `u ∈ L^2(Ω)`, `l2NormOn Ω u = √(∫ x in Ω, (u x)^2)`. -/
theorem l2NormOn_eq_sqrt_setIntegral [MeasureSpace E] {Ω : Set E} {u : E → ℝ}
    (hu : MemLp u 2 (volume.restrict Ω)) : l2NormOn Ω u = Real.sqrt (∫ x in Ω, (u x) ^ 2) := by
  rw [← l2NormOn_sq_eq_setIntegral hu, Real.sqrt_sq (l2NormOn_nonneg Ω u)]

private lemma l2NormOn_eq_zero_iff_ae [MeasureSpace E] {Ω : Set E} {u : E → ℝ}
    (hu : MemLp u 2 (volume.restrict Ω)) : l2NormOn Ω u = 0 ↔ u =ᵐ[volume.restrict Ω] 0 := by
  rw [l2NormOn_def, ENNReal.toReal_eq_zero_iff, or_iff_left hu.eLpNorm_ne_top,
    eLpNorm_eq_zero_iff two_ne_zero]

/-- On a nonempty open domain `Ω` where `volume` assigns positive measure to nonempty open sets,
every continuous strictly positive `u ∈ L^2(Ω)` satisfies `0 < l2NormOn Ω u`. -/
theorem l2NormOn_pos_of_continuousOn_pos [TopologicalSpace E] [MeasureSpace E]
    [OpensMeasurableSpace E] [(volume : Measure E).IsOpenPosMeasure] {Ω : Set E}
    (hopen : IsOpen Ω) (hΩ : Ω.Nonempty) {u : E → ℝ} (hu : MemLp u 2 (volume.restrict Ω))
    (hu_cont : ContinuousOn u Ω) (hupos : ∀ x ∈ Ω, 0 < u x) : 0 < l2NormOn Ω u := by
  rcases hΩ with ⟨x₀, hx₀⟩
  by_contra hle
  have hae := (l2NormOn_eq_zero_iff_ae hu).mp (le_antisymm (not_lt.mp hle) (l2NormOn_nonneg Ω u))
  have hU_open : IsOpen (Ω ∩ u ⁻¹' Set.Ioi 0) := hu_cont.isOpen_inter_preimage hopen isOpen_Ioi
  have hU_zero : (volume.restrict Ω) (Ω ∩ u ⁻¹' Set.Ioi 0) = 0 :=
    measure_mono_null (fun _ hx ↦ ne_of_gt hx.2) (ae_iff.mp hae)
  rw [Measure.restrict_apply hU_open.measurableSet, inter_eq_left.mpr inter_subset_left] at hU_zero
  exact hU_open.measure_ne_zero volume ⟨x₀, hx₀, hupos x₀ hx₀⟩ hU_zero

/-- Relative $L^2(\Omega)$ error `‖uRef - uHat‖_{L^2(Ω)} / ‖uRef‖_{L^2(Ω)}`. -/
noncomputable def relativeL2Error [MeasureSpace E] (Ω : Set E) (uRef uHat : E → ℝ) : ℝ :=
  l2NormOn Ω (uRef - uHat) / l2NormOn Ω uRef
theorem relativeL2Error_def [MeasureSpace E] (Ω : Set E) (uRef uHat : E → ℝ) :
    relativeL2Error Ω uRef uHat = l2NormOn Ω (uRef - uHat) / l2NormOn Ω uRef := by rfl
@[simp, grind =] theorem relativeL2Error_self [MeasureSpace E] (Ω : Set E) (uRef : E → ℝ) :
    relativeL2Error Ω uRef uRef = 0 := by
  rw [relativeL2Error_def, sub_self, l2NormOn_zero, zero_div]

/-- Nonnegativity of `relativeL2Error Ω uRef uHat`. -/
theorem relativeL2Error_nonneg [MeasureSpace E] (Ω : Set E) (uRef uHat : E → ℝ) :
    0 ≤ relativeL2Error Ω uRef uHat := div_nonneg (l2NormOn_nonneg Ω _) (l2NormOn_nonneg Ω _)

/-- When `uRef, uHat ∈ L^2(Ω)` and `0 < l2NormOn Ω uRef`, `relativeL2Error Ω uRef uHat = 0` iff
`uRef = uHat` almost everywhere on `Ω`. -/
theorem relativeL2Error_eq_zero_iff_ae [MeasureSpace E] {Ω : Set E} {uRef uHat : E → ℝ}
    (hRef : MemLp uRef 2 (volume.restrict Ω)) (hHat : MemLp uHat 2 (volume.restrict Ω))
    (hpos : 0 < l2NormOn Ω uRef) :
    relativeL2Error Ω uRef uHat = 0 ↔ uRef =ᵐ[volume.restrict Ω] uHat := by
  rw [relativeL2Error_def, div_eq_zero_iff, or_iff_left hpos.ne',
    l2NormOn_eq_zero_iff_ae (hRef.sub hHat)]
  exact ⟨fun h ↦ h.mono fun _ hx ↦ sub_eq_zero.mp hx,
    fun h ↦ h.mono fun _ hx ↦ sub_eq_zero.mpr hx⟩

/-- On open `Ω` with `IsOpenPosMeasure`, for continuous `uRef, uHat ∈ L^2(Ω)` and
`0 < l2NormOn Ω uRef`, `relativeL2Error Ω uRef uHat = 0 ↔ Set.EqOn uRef uHat Ω`. -/
theorem relativeL2Error_eq_zero_iff_eqOn [TopologicalSpace E] [MeasureSpace E]
    [OpensMeasurableSpace E] [(volume : Measure E).IsOpenPosMeasure] {Ω : Set E}
    (hopen : IsOpen Ω) {uRef uHat : E → ℝ}
    (hRef : MemLp uRef 2 (volume.restrict Ω)) (hHat : MemLp uHat 2 (volume.restrict Ω))
    (hRef_cont : ContinuousOn uRef Ω) (hHat_cont : ContinuousOn uHat Ω)
    (hpos : 0 < l2NormOn Ω uRef) :
    relativeL2Error Ω uRef uHat = 0 ↔ Set.EqOn uRef uHat Ω := by
  rw [relativeL2Error_eq_zero_iff_ae hRef hHat hpos]
  refine ⟨fun hae x₀ hx₀ ↦ ?_,
    fun heq ↦ (ae_restrict_iff' hopen.measurableSet).mpr (ae_of_all _ heq)⟩
  by_contra hne
  have hU_open : IsOpen (Ω ∩ (uRef - uHat) ⁻¹' ({0} : Set ℝ)ᶜ) :=
    (hRef_cont.sub hHat_cont).isOpen_inter_preimage hopen isOpen_compl_singleton
  have hU_zero : (volume.restrict Ω) (Ω ∩ (uRef - uHat) ⁻¹' ({0} : Set ℝ)ᶜ) = 0 :=
    measure_mono_null (fun _ hx ↦ sub_ne_zero.mp hx.2) (ae_iff.mp hae)
  rw [Measure.restrict_apply hU_open.measurableSet, inter_eq_left.mpr inter_subset_left] at hU_zero
  exact hU_open.measure_ne_zero volume ⟨x₀, hx₀, sub_ne_zero.mpr hne⟩ hU_zero

/-- Uniform supremum seminorm `sup_{x ∈ Ω} |u(x)|` over `Ω : Set E`. -/
noncomputable def supNormOn (Ω : Set E) (u : E → ℝ) : ℝ := sSup ((fun x ↦ |u x|) '' Ω)
theorem supNormOn_def (Ω : Set E) (u : E → ℝ) : supNormOn Ω u = sSup ((fun x ↦ |u x|) '' Ω) := by
  rfl
@[simp, grind =] theorem supNormOn_zero (Ω : Set E) : supNormOn Ω 0 = 0 := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ
  · simp [supNormOn_def]
  · rw [supNormOn_def]; change sSup ((fun _ : E ↦ |(0 : ℝ)|) '' Ω) = 0
    rw [hΩ.image_const, abs_zero, csSup_singleton]

/-- Pointwise bound `|u x| ≤ supNormOn Ω u` for `x ∈ Ω` when `|u|` is bounded above on `Ω`. -/
theorem le_supNormOn {Ω : Set E} {u : E → ℝ} {x : E} (hx : x ∈ Ω)
    (hbdd : BddAbove ((fun x ↦ |u x|) '' Ω)) : |u x| ≤ supNormOn Ω u := le_csSup hbdd ⟨x, hx, rfl⟩

/-- Nonnegativity of `supNormOn Ω u` on nonempty `Ω` when `|u|` is bounded above on `Ω`. -/
theorem supNormOn_nonneg {Ω : Set E} (hΩ : Ω.Nonempty) {u : E → ℝ}
    (hbdd : BddAbove ((fun x ↦ |u x|) '' Ω)) : 0 ≤ supNormOn Ω u :=
  let ⟨x, hx⟩ := hΩ; (abs_nonneg (u x)).trans (le_supNormOn hx hbdd)

/-- Least-upper-bound characterization `supNormOn Ω u ≤ C ↔ ∀ x ∈ Ω, |u x| ≤ C`. -/
theorem supNormOn_le_iff {Ω : Set E} (hΩ : Ω.Nonempty) {u : E → ℝ}
    (hbdd : BddAbove ((fun x ↦ |u x|) '' Ω)) {C : ℝ} :
    supNormOn Ω u ≤ C ↔ ∀ x ∈ Ω, |u x| ≤ C := by
  rw [supNormOn_def, csSup_le_iff hbdd (hΩ.image _), forall_mem_image]

/-- Strict positivity `0 < supNormOn Ω u` when `|u|` is bounded above on `Ω` and `0 < u x` for
some `x ∈ Ω`. -/
theorem supNormOn_pos_of_exists_pos {Ω : Set E} {u : E → ℝ}
    (hbdd : BddAbove ((fun x ↦ |u x|) '' Ω)) (hpos : ∃ x ∈ Ω, 0 < u x) : 0 < supNormOn Ω u :=
  let ⟨_, hx, hux⟩ := hpos; (hux.trans_le (le_abs_self _)).trans_le (le_supNormOn hx hbdd)

/-- Agreement between `supNormOn Ω u` and `(eLpNorm u ⊤ (volume.restrict Ω)).toReal` for bounded
continuous `u` on open `Ω` under `IsOpenPosMeasure`. -/
theorem supNormOn_eq_eLpNorm_top_toReal [TopologicalSpace E] [MeasureSpace E]
    [OpensMeasurableSpace E] [(volume : Measure E).IsOpenPosMeasure] {Ω : Set E}
    (hopen : IsOpen Ω) {u : E → ℝ} (hu_cont : ContinuousOn u Ω)
    (hbdd : BddAbove ((fun x ↦ |u x|) '' Ω)) :
    supNormOn Ω u = (MeasureTheory.eLpNorm u ⊤ (volume.restrict Ω)).toReal := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ
  · simp [supNormOn_def]
  · set μ : Measure E := volume.restrict Ω
    have hu_meas : AEStronglyMeasurable u μ :=
      (hu_cont.aemeasurable hopen.measurableSet).aestronglyMeasurable
    have heLp_le : eLpNorm u ⊤ μ ≤ ENNReal.ofReal (supNormOn Ω u) := by
      rw [eLpNorm_exponent_top hu_meas]
      exact eLpNormEssSup_le_of_ae_bound ((ae_restrict_iff' hopen.measurableSet).mpr
        (ae_of_all _ fun _ hx ↦ by simpa [Real.norm_eq_abs] using le_supNormOn hx hbdd))
    have heLp_ne_top : eLpNorm u ⊤ μ ≠ ⊤ := (lt_of_le_of_lt heLp_le ENNReal.ofReal_lt_top).ne
    refine le_antisymm ?_ (ENNReal.toReal_le_of_le_ofReal (supNormOn_nonneg hΩ hbdd) heLp_le)
    rw [supNormOn_le_iff hΩ hbdd]
    intro x₀ hx₀
    by_contra hlt; rw [not_le] at hlt
    set U : Set E := Ω ∩ (fun x ↦ |u x|) ⁻¹' Set.Ioi (eLpNorm u ⊤ μ).toReal
    have hU_open : IsOpen U :=
      (continuous_abs.comp_continuousOn hu_cont).isOpen_inter_preimage hopen isOpen_Ioi
    have hae_ess : ∀ᵐ x ∂μ, ‖u x‖ₑ ≤ eLpNorm u ⊤ μ := by
      rw [eLpNorm_exponent_top hu_meas]; exact eNorm_ae_le_eLpNormEssSup u μ
    have hU_sub : U ⊆ {x | ¬ ‖u x‖ₑ ≤ eLpNorm u ⊤ μ} := fun x hx hle_x ↦
      not_le_of_gt hx.2 ((ENNReal.ofReal_le_iff_le_toReal heLp_ne_top).mp
        (by simpa [Real.eNorm_eq_ofReal_abs] using hle_x))
    have hU_zero : μ U = 0 := measure_mono_null hU_sub (ae_iff.mp hae_ess)
    rw [Measure.restrict_apply hU_open.measurableSet, inter_eq_left.mpr inter_subset_left]
      at hU_zero
    exact hU_open.measure_ne_zero volume ⟨x₀, hx₀, hlt⟩ hU_zero

/-- Dominance `l2NormOn Ω u ≤ √(volume(Ω)) · supNormOn Ω u` on any nonempty finite-measure domain
`Ω` whenever `u` is a.e. strongly measurable on `Ω` and bounded above. -/
theorem l2NormOn_le_sqrt_measure_mul_supNormOn [MeasureSpace E] {Ω : Set E}
    (hvol : volume Ω ≠ ⊤) (hΩ : Ω.Nonempty) {u : E → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict Ω))
    (hbdd : BddAbove ((fun x ↦ |u x|) '' Ω)) :
    l2NormOn Ω u ≤ Real.sqrt (volume Ω).toReal * supNormOn Ω u := by
  set μ : Measure E := volume.restrict Ω
  set N : Set E := {x | u x ≠ hu.mk u x}
  have hvol_T : volume (toMeasurable μ N ∩ Ω) = 0 := by
    rw [← Measure.restrict_apply (measurableSet_toMeasurable μ N), measure_toMeasurable]
    exact ae_iff.mp hu.ae_eq_mk
  set S : Set E := {x | supNormOn Ω u < ‖hu.mk u x‖}
  have hS_meas : MeasurableSet S :=
    measurableSet_lt measurable_const hu.stronglyMeasurable_mk.norm.measurable
  have hS_sub : S ∩ Ω ⊆ toMeasurable μ N ∩ Ω := fun x ⟨hxS, hxΩ⟩ ↦
    ⟨subset_toMeasurable μ N fun heq ↦ by
      have hxlt : supNormOn Ω u < ‖hu.mk u x‖ := hxS
      rw [← heq, Real.norm_eq_abs] at hxlt
      exact not_lt_of_ge (le_supNormOn hxΩ hbdd) hxlt, hxΩ⟩
  have hμS : μ S = 0 := by
    rw [Measure.restrict_apply hS_meas]; exact measure_mono_null hS_sub hvol_T
  have hae_bound : ∀ᵐ x ∂μ, ‖u x‖ ≤ supNormOn Ω u := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null hμS (ae_iff.mp hu.ae_eq_mk))
    by_cases hmk : u x = hu.mk u x
    · exact Or.inl (by change supNormOn Ω u < ‖hu.mk u x‖; rw [← hmk]; exact not_le.mp hx)
    · exact Or.inr hmk
  have heLp := eLpNorm_le_of_ae_bound (p := 2) hu hae_bound
  have htwo : ((2 : ℝ≥0∞).toReal)⁻¹ = (1 / 2 : ℝ) := by norm_num
  rw [Measure.restrict_apply_univ, htwo] at heLp
  have htoReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hvol) ENNReal.ofReal_ne_top)
    heLp
  rw [l2NormOn_def]
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (supNormOn_nonneg hΩ hbdd),
    ← Real.sqrt_eq_rpow] at htoReal

/-- Relative $L^\infty(\Omega)$ error `‖uRef - uHat‖_{L^∞(Ω)} / ‖uRef‖_{L^∞(Ω)}`. -/
noncomputable def relativeLInfError (Ω : Set E) (uRef uHat : E → ℝ) : ℝ :=
  supNormOn Ω (uRef - uHat) / supNormOn Ω uRef
theorem relativeLInfError_def (Ω : Set E) (uRef uHat : E → ℝ) :
    relativeLInfError Ω uRef uHat = supNormOn Ω (uRef - uHat) / supNormOn Ω uRef := by rfl
@[simp, grind =] theorem relativeLInfError_self (Ω : Set E) (uRef : E → ℝ) :
    relativeLInfError Ω uRef uRef = 0 := by
  rw [relativeLInfError_def, sub_self, supNormOn_zero, zero_div]

/-- On nonempty `Ω` with bounded `|uRef - uHat|` and `0 < supNormOn Ω uRef`,
`relativeLInfError Ω uRef uHat = 0 ↔ Set.EqOn uRef uHat Ω`. -/
theorem relativeLInfError_eq_zero_iff_eqOn {Ω : Set E} (hΩ : Ω.Nonempty)
    {uRef uHat : E → ℝ} (hbdd : BddAbove ((fun x ↦ |(uRef - uHat) x|) '' Ω))
    (hpos : 0 < supNormOn Ω uRef) :
    relativeLInfError Ω uRef uHat = 0 ↔ Set.EqOn uRef uHat Ω := by
  rw [relativeLInfError_def, div_eq_zero_iff, or_iff_left hpos.ne']
  refine ⟨fun hzero x hx ↦ sub_eq_zero.mp (abs_nonpos_iff.mp (hzero ▸ le_supNormOn hx hbdd)),
    fun heq ↦ le_antisymm ?_ (supNormOn_nonneg hΩ hbdd)⟩
  rw [supNormOn_le_iff hΩ hbdd]; intro x hx; simp [Pi.sub_apply, heq hx]

/-- Isometric invariance of `l2NormOn` between `s : Set ℝ` and `euclid1D '' s`. -/
theorem l2NormOn_euclid1D_image (s : Set ℝ) (u : EuclideanSpace ℝ (Fin 1) → ℝ) :
    l2NormOn (euclid1D '' s) u = l2NormOn s (u ∘ euclid1D) := by
  let e : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) := euclid1D.toHomeomorph.toMeasurableEquiv
  have hcoe : (e : ℝ → EuclideanSpace ℝ (Fin 1)) = euclid1D := rfl
  have hrest : (volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict (euclid1D '' s) =
      ((volume : Measure ℝ).restrict s).map e := by
    rw [← euclid1D.measurePreserving.map_eq, ← hcoe, e.restrict_map, hcoe,
      preimage_image_eq s euclid1D.injective]
  rw [l2NormOn_def, l2NormOn_def, hrest, e.measurableEmbedding.eLpNorm_map_measure, hcoe]

/-- Isometric invariance of `relativeL2Error` between `s : Set ℝ` and `euclid1D '' s`. -/
theorem relativeL2Error_euclid1D_image (s : Set ℝ) (uRef uHat : EuclideanSpace ℝ (Fin 1) → ℝ) :
    relativeL2Error (euclid1D '' s) uRef uHat =
      relativeL2Error s (uRef ∘ euclid1D) (uHat ∘ euclid1D) := by
  rw [relativeL2Error_def, relativeL2Error_def, l2NormOn_euclid1D_image, l2NormOn_euclid1D_image]
  rfl

/-- Isometric invariance of `supNormOn` between `s : Set ℝ` and `euclid1D '' s`. -/
theorem supNormOn_euclid1D_image (s : Set ℝ) (u : EuclideanSpace ℝ (Fin 1) → ℝ) :
    supNormOn (euclid1D '' s) u = supNormOn s (u ∘ euclid1D) := by
  rw [supNormOn_def, supNormOn_def, image_image]; rfl

/-- Isometric invariance of `relativeLInfError` between `s : Set ℝ` and `euclid1D '' s`. -/
theorem relativeLInfError_euclid1D_image (s : Set ℝ) (uRef uHat : EuclideanSpace ℝ (Fin 1) → ℝ) :
    relativeLInfError (euclid1D '' s) uRef uHat =
      relativeLInfError s (uRef ∘ euclid1D) (uHat ∘ euclid1D) := by
  rw [relativeLInfError_def, relativeLInfError_def, supNormOn_euclid1D_image,
    supNormOn_euclid1D_image]; rfl

/-- Test-set mean-squared residual error `(1 / NTest) ∑_{j=1}^{NTest} R(x_j^{test})^2`. -/
def residualMSE {NTest : ℕ} (XTest : Fin NTest → E) (R : E → ℝ) : ℝ := collocationMSE XTest R
theorem residualMSE_def {NTest : ℕ} (XTest : Fin NTest → E) (R : E → ℝ) :
    residualMSE XTest R = collocationMSE XTest R := by rfl

/-- Nonnegativity of `residualMSE XTest R`. -/
theorem residualMSE_nonneg {NTest : ℕ} (XTest : Fin NTest → E) (R : E → ℝ) :
    0 ≤ residualMSE XTest R := collocationMSE_nonneg XTest R

/-- For `0 < NTest`, `residualMSE XTest R = 0` iff `R` vanishes at every test point `XTest j`. -/
theorem residualMSE_eq_zero_iff {NTest : ℕ} (hN : 0 < NTest) (XTest : Fin NTest → E) (R : E → ℝ) :
    residualMSE XTest R = 0 ↔ ∀ j, R (XTest j) = 0 := collocationMSE_eq_zero_iff hN XTest R

/-- Test-point mean-squared physics residual `(1 / NTest) ∑_{j=1}^{NTest} R(x_j^{test}; θ)^2`. -/
noncomputable def physicsResidualMSE {L d NTest : ℕ} (α : ℝ)
    (η : EuclideanSpace ℝ (Fin d) → ℝ) (w : Fin L → ℕ)
    (XTest : Fin NTest → EuclideanSpace ℝ (Fin d)) (θ : (tanhMLPSpec d w).Parameters) : ℝ :=
  residualMSE XTest (physicsResidual α η w θ)
theorem physicsResidualMSE_def {L d NTest : ℕ} (α : ℝ) (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : Fin L → ℕ) (XTest : Fin NTest → EuclideanSpace ℝ (Fin d))
    (θ : (tanhMLPSpec d w).Parameters) :
    physicsResidualMSE α η w XTest θ = residualMSE XTest (physicsResidual α η w θ) := by rfl
theorem physicsResidualMSE_apply {L d NTest : ℕ} (α : ℝ) (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : Fin L → ℕ) (XTest : Fin NTest → EuclideanSpace ℝ (Fin d))
    (θ : (tanhMLPSpec d w).Parameters) :
    physicsResidualMSE α η w XTest θ =
      (NTest : ℝ)⁻¹ * ∑ j : Fin NTest, (physicsResidual α η w θ (XTest j)) ^ 2 := by rfl

end EvaluationMetrics

end Papers.arxiv_2609_19335

end

end
