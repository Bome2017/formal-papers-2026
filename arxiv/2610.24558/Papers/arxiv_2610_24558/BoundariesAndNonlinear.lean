module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Smerlak, "Optimal Trading Filters
   and the Value of Predictive Signals", arXiv:2610.24558 (v1),
   https://arxiv.org/abs/2610.24558v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2610_24558.Basic
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite Windows, Liquidation Profiles, Power-Law Continuation, and Nonlinear Costs

This module formalizes Section V, Appendix C, and
Appendix D of Matteo Smerlak, *Optimal Trading Filters and the Value
of Predictive Signals* (`arXiv:2610.24558v1`).

## Main declarations

- `finiteWindowObjective`, `finiteWindowOptimalRate`, `finiteWindow_completion_of_squares`,
  `finiteWindow_le_optimal`, `finiteWindow_eq_optimal_iff`, and `finiteWindow_normal_eq`:
  constrained Hilbert-space affine projection for finite trading horizons with inherited impact
  and terminal inventory constraints.
- `expLiquidationInteriorRate`, `expLiquidationBlock`, `expLiquidation_total_trade`,
  `expLiquidation_constant_impact`, `powerLawLiquidationRate`, and
  `powerLawLiquidation_total_trade`: Obizhaeva-Wang exponential endpoint-block and
  Gatheral-Schied-Slynko power-law signal-free liquidation profiles.
- `powerLawKernelBetaFactorization`, `inheritedMemoryPhi`, `initializedFractionalPolicy`,
  `riemannLiouville_power_law_inversion`, `marginalCost_eq_marginalEarnings`,
  `initializedFractionalPolicy_of_optimality_eq`, `initializedFractionalPolicy_small_time`,
  `initialTrade_asymptotic`, `initializedFractionalPolicy_cumulative_asymptotic`,
  `halfLineSignalEarnings`, `halfLineTruncatedObjective`, `halfLineEulerLagrange_stationarity`,
  and `halfLineRelativeObjective_eq`: beta factorization of the power-law kernel,
  Riemann-Liouville fractional optimality derivation, small-time trading-rate asymptotics, and
  half-line relative optimality.
- `scalarFenchelConjugate`, `pointwise_fenchel_optimality`, `strictConvex_pointwise_uniqueness`,
  `convexOn_toReal_scalarFenchelConjugate`, `conditional_jensen_convex_value`,
  `nonlinearTradingObjective`, `nonlinearOptimalPolicy`, `nonlinearOptimalValue`,
  `nonlinearOptimalPolicy_mem`, `nonlinearObjective_eq_projected`,
  `nonlinearOptimalPolicy_value`, `nonlinearObjective_le_optimal`,
  `nonlinearObjective_eq_optimal_iff`, and `nonlinearOptimalValue_le_anticipative`:
  pointwise Fenchel conjugacy, causal policy reconstruction, uniqueness under strict convexity,
  and conditional Jensen value comparison.

## Source correspondence

- `\label{eq:windowfriction}`, `\label{eq:finiteprojection}`: `finiteWindowObjective`,
  `finiteWindowOptimalRate`, `finiteWindow_completion_of_squares`, `finiteWindow_le_optimal`,
  `finiteWindow_eq_optimal_iff`, `finiteWindow_normal_eq`.
- `\label{eq:liquidationprofiles}`: `expLiquidationInteriorRate`, `expLiquidationBlock`,
  `expLiquidation_total_trade`, `expLiquidation_constant_impact`, `powerLawLiquidationRate`,
  `powerLawLiquidation_total_trade`.
- `\label{eq:initialmemory}`, `\label{eq:initializedfractional}`: `inheritedMemoryPhi`,
  `initializedFractionalPolicy`, `marginalCost_eq_marginalEarnings`,
  `initializedFractionalPolicy_of_optimality_eq`.
- `\label{eq:initialtrade}`: `initializedFractionalPolicy_small_time`,
  `initialTrade_asymptotic`, `initializedFractionalPolicy_cumulative_asymptotic`.
- `\label{eq:halflinerelative}`: `powerLawKernelBetaFactorization`,
  `riemannLiouville_power_law_inversion`, `halfLineSignalEarnings`,
  `halfLineTruncatedObjective`, `halfLineEulerLagrange_stationarity`,
  `halfLineRelativeObjective_eq`.
- `\label{eq:convexresponse}`: `scalarFenchelConjugate`, `pointwise_fenchel_optimality`,
  `strictConvex_pointwise_uniqueness`, `convexOn_toReal_scalarFenchelConjugate`,
  `conditional_jensen_convex_value`, `nonlinearTradingObjective`, `nonlinearOptimalPolicy`,
  `nonlinearOptimalValue`, `nonlinearOptimalPolicy_mem`, `nonlinearObjective_eq_projected`,
  `nonlinearOptimalPolicy_value`, `nonlinearObjective_le_optimal`,
  `nonlinearObjective_eq_optimal_iff`, `nonlinearOptimalValue_le_anticipative`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_24558

open scoped InnerProductSpace
open Asymptotics Filter MeasureTheory Set Topology

/-! ### 1. Finite-Window Constrained Affine Projection -/

section FiniteWindow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Finite-horizon quadratic trading objective
`J_T(u) = \langle b_T, u \rangle - \frac{1}{2}\|\mathsf{F}_{T,+} u\|_2^2`. -/
noncomputable def finiteWindowObjective (FPlus : H ≃L[ℝ] H) (b_T u : H) : ℝ :=
  ⟪b_T, u⟫_ℝ - (1 / 2 : ℝ) * ‖FPlus u‖ ^ 2

omit [CompleteSpace H] in
/-- Definitional unfolding lemma for `finiteWindowObjective`. -/
theorem finiteWindowObjective_def (FPlus : H ≃L[ℝ] H) (b_T u : H) :
    finiteWindowObjective FPlus b_T u = ⟪b_T, u⟫_ℝ - (1 / 2 : ℝ) * ‖FPlus u‖ ^ 2 := by
  unfold finiteWindowObjective; rfl

/-- Optimal finite-window trading rate:
`u^\star = \mathsf{F}_{T,+}^{-1}
  \mathrm{Proj}_{\mathsf{F}_{T,+}\mathcal{U}}\bigl((\mathsf{F}_{T,+}^*)^{-1} b_T\bigr)`. -/
noncomputable def finiteWindowOptimalRate (FPlus : H ≃L[ℝ] H) (U : AffineSubspace ℝ H)
    [Nonempty U] [(U.map FPlus.toAffineMap).direction.HasOrthogonalProjection]
    (b_T : H) : H :=
  let U' := U.map FPlus.toAffineMap
  let u₀ : U' := Classical.arbitrary U'
  let ξ : H := (FPlus.symm : H →L[ℝ] H).adjoint b_T
  FPlus.symm ((u₀ : H) + (U'.direction.starProjection (ξ - (u₀ : H)) : H))

/-- The optimal finite-window trading rate belongs to the feasible affine subspace `\mathcal{U}`. -/
theorem finiteWindowOptimalRate_mem (FPlus : H ≃L[ℝ] H) (U : AffineSubspace ℝ H)
    [Nonempty U] [(U.map FPlus.toAffineMap).direction.HasOrthogonalProjection]
    (b_T : H) :
    finiteWindowOptimalRate FPlus U b_T ∈ U := by
  set U' := U.map FPlus.toAffineMap
  set u₀ : U' := Classical.arbitrary U'
  set ξ : H := (FPlus.symm : H →L[ℝ] H).adjoint b_T
  have hp_mem : (u₀ : H) + (U'.direction.starProjection (ξ - (u₀ : H)) : H) ∈ U' := by
    rw [add_comm, ← vadd_eq_add]
    exact AffineSubspace.vadd_mem_of_mem_direction
      (U'.direction.starProjection_apply_mem (ξ - (u₀ : H))) u₀.property
  rcases hp_mem with ⟨u₁, hu₁, hFu₁⟩
  unfold finiteWindowOptimalRate
  dsimp only
  rw [← hFu₁]
  change FPlus.symm (FPlus u₁) ∈ U
  rwa [FPlus.symm_apply_apply]

private lemma FPlus_finiteWindowOptimalRate_sub_mem_orthogonal (FPlus : H ≃L[ℝ] H)
    (U : AffineSubspace ℝ H) [Nonempty U]
    [(U.map FPlus.toAffineMap).direction.HasOrthogonalProjection] (b_T : H) :
    (FPlus.symm : H →L[ℝ] H).adjoint b_T - FPlus (finiteWindowOptimalRate FPlus U b_T) ∈
      (U.map FPlus.toAffineMap).directionᗮ := by
  set U' := U.map FPlus.toAffineMap
  set u₀ : U' := Classical.arbitrary U'
  set ξ : H := (FPlus.symm : H →L[ℝ] H).adjoint b_T
  have hF : FPlus (finiteWindowOptimalRate FPlus U b_T) =
      (u₀ : H) + (U'.direction.starProjection (ξ - (u₀ : H)) : H) := FPlus.apply_symm_apply _
  have hsub : ξ - FPlus (finiteWindowOptimalRate FPlus U b_T) =
      (ξ - (u₀ : H)) - (U'.direction.starProjection (ξ - (u₀ : H)) : H) := by rw [hF]; abel
  rw [hsub]
  exact U'.direction.sub_starProjection_mem_orthogonal (ξ - (u₀ : H))

private lemma finiteWindow_inner_bT_eq (FPlus : H ≃L[ℝ] H) (b_T v : H) :
    ⟪b_T, v⟫_ℝ = ⟪(FPlus.symm : H →L[ℝ] H).adjoint b_T, FPlus v⟫_ℝ := by
  have hv : v = (FPlus.symm : H →L[ℝ] H) (FPlus v) := (FPlus.symm_apply_apply v).symm
  conv_lhs => rw [hv]
  exact (ContinuousLinearMap.adjoint_inner_left (FPlus.symm : H →L[ℝ] H) (FPlus v) b_T).symm

/-- Exact completion of squares around `u^\star` on the affine constraint set `\mathcal{U}`:
`J_T(u) = J_T(u^\star) - \frac{1}{2}\|\mathsf{F}_{T,+} u - \mathsf{F}_{T,+} u^\star\|_2^2`. -/
theorem finiteWindow_completion_of_squares (FPlus : H ≃L[ℝ] H) (U : AffineSubspace ℝ H)
    [Nonempty U] [(U.map FPlus.toAffineMap).direction.HasOrthogonalProjection]
    (b_T : H) {u : H} (hu : u ∈ U) :
    finiteWindowObjective FPlus b_T u =
      finiteWindowObjective FPlus b_T (finiteWindowOptimalRate FPlus U b_T) -
        (1 / 2 : ℝ) * ‖FPlus u - FPlus (finiteWindowOptimalRate FPlus U b_T)‖ ^ 2 := by
  set U' := U.map FPlus.toAffineMap
  set ξ : H := (FPlus.symm : H →L[ℝ] H).adjoint b_T
  set uStar : H := finiteWindowOptimalRate FPlus U b_T
  have hdir : FPlus u -ᵥ FPlus uStar ∈ U'.direction :=
    AffineSubspace.vsub_mem_direction ⟨u, hu, rfl⟩
      ⟨uStar, finiteWindowOptimalRate_mem FPlus U b_T, rfl⟩
  have hinner0 : ⟪ξ - FPlus uStar, FPlus u - FPlus uStar⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal hdir
      (FPlus_finiteWindowOptimalRate_sub_mem_orthogonal FPlus U b_T)
  have hdiff_inner :
      ⟪ξ, FPlus u⟫_ℝ - ⟪ξ, FPlus uStar⟫_ℝ = ⟪FPlus uStar, FPlus u - FPlus uStar⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right] at hinner0; linarith
  have hnorm_expand : ‖FPlus u‖ ^ 2 =
      ‖FPlus uStar‖ ^ 2 + 2 * ⟪FPlus uStar, FPlus u - FPlus uStar⟫_ℝ +
        ‖FPlus u - FPlus uStar‖ ^ 2 := by
    have hsplit : FPlus u = FPlus uStar + (FPlus u - FPlus uStar) := by abel
    conv_lhs => rw [hsplit]
    exact norm_add_sq_real (FPlus uStar) (FPlus u - FPlus uStar)
  unfold finiteWindowObjective
  rw [finiteWindow_inner_bT_eq FPlus b_T u, finiteWindow_inner_bT_eq FPlus b_T uStar]
  change ⟪ξ, FPlus u⟫_ℝ - (1 / 2 : ℝ) * ‖FPlus u‖ ^ 2 =
    ⟪ξ, FPlus uStar⟫_ℝ - (1 / 2 : ℝ) * ‖FPlus uStar‖ ^ 2 - (1 / 2 : ℝ) * ‖FPlus u - FPlus uStar‖ ^ 2
  linarith

/-- Optimality inequality `J_T(u) \le J_T(u^\star)` for every `u \in \mathcal{U}`. -/
theorem finiteWindow_le_optimal (FPlus : H ≃L[ℝ] H) (U : AffineSubspace ℝ H)
    [Nonempty U] [(U.map FPlus.toAffineMap).direction.HasOrthogonalProjection]
    (b_T : H) {u : H} (hu : u ∈ U) :
    finiteWindowObjective FPlus b_T u ≤
      finiteWindowObjective FPlus b_T (finiteWindowOptimalRate FPlus U b_T) := by
  rw [finiteWindow_completion_of_squares FPlus U b_T hu]
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖FPlus u - FPlus (finiteWindowOptimalRate FPlus U b_T)‖ ^ 2 := by
    positivity
  linarith

/-- Uniqueness characterization `J_T(u) = J_T(u^\star) \iff u = u^\star` on `\mathcal{U}`. -/
theorem finiteWindow_eq_optimal_iff (FPlus : H ≃L[ℝ] H) (U : AffineSubspace ℝ H)
    [Nonempty U] [(U.map FPlus.toAffineMap).direction.HasOrthogonalProjection]
    (b_T : H) {u : H} (hu : u ∈ U) :
    finiteWindowObjective FPlus b_T u =
        finiteWindowObjective FPlus b_T (finiteWindowOptimalRate FPlus U b_T) ↔
      u = finiteWindowOptimalRate FPlus U b_T := by
  rw [finiteWindow_completion_of_squares FPlus U b_T hu]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hsq0 : ‖FPlus u - FPlus (finiteWindowOptimalRate FPlus U b_T)‖ ^ 2 = 0 := by linarith
  exact FPlus.injective (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)))

/-- Variational normal equation
`\langle \mathsf{F}_{T,+} u^\star, \mathsf{F}_{T,+} v \rangle = \langle b_T, v \rangle`
for every direction `v \in \mathrm{dir}(\mathcal{U})`. -/
theorem finiteWindow_normal_eq (FPlus : H ≃L[ℝ] H) (U : AffineSubspace ℝ H)
    [Nonempty U] [(U.map FPlus.toAffineMap).direction.HasOrthogonalProjection]
    (b_T : H) {v : H} (hv : v ∈ U.direction) :
    ⟪FPlus (finiteWindowOptimalRate FPlus U b_T), FPlus v⟫_ℝ = ⟪b_T, v⟫_ℝ := by
  have hv' : FPlus v ∈ (U.map FPlus.toAffineMap).direction := by
    rw [AffineSubspace.map_direction]; exact ⟨v, hv, rfl⟩
  have hinner0 := Submodule.inner_left_of_mem_orthogonal hv'
    (FPlus_finiteWindowOptimalRate_sub_mem_orthogonal FPlus U b_T)
  rw [inner_sub_left] at hinner0
  rw [finiteWindow_inner_bT_eq FPlus b_T v]
  linarith

end FiniteWindow

/-! ### 2. Signal-Free Liquidation Profiles -/

section LiquidationProfiles

/-- Interior trading rate `-x \theta_m / (2 + \theta_m T)` of the Obizhaeva-Wang exponential-impact
liquidation profile. -/
noncomputable def expLiquidationInteriorRate (x θ_m T : ℝ) : ℝ :=
  -(x * θ_m) / (2 + θ_m * T)

/-- Endpoint block size `-x / (2 + \theta_m T)` at `t = 0` and `t = T` of the Obizhaeva-Wang
exponential-impact liquidation profile. -/
noncomputable def expLiquidationBlock (x θ_m T : ℝ) : ℝ :=
  -x / (2 + θ_m * T)

/-- Total inventory liquidated by the exponential-impact profile equals `-x`. -/
theorem expLiquidation_total_trade {x θ_m T : ℝ} (h : 2 + θ_m * T ≠ 0) :
    expLiquidationBlock x θ_m T +
      (∫ _ in (0 : ℝ)..T, expLiquidationInteriorRate x θ_m T) +
      expLiquidationBlock x θ_m T = -x := by
  unfold expLiquidationBlock expLiquidationInteriorRate
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_simp [h]
  ring

private lemma integral_exp_liquidation_left (θ_m t : ℝ) :
    (∫ s in (0 : ℝ)..t, Real.exp (-θ_m * (t - s)) * θ_m) = 1 - Real.exp (-θ_m * t) := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun r ↦ Real.exp (-θ_m * (t - r))) (Real.exp (-θ_m * (t - s)) * θ_m) s := by
    intro s _
    have h1 : HasDerivAt (fun r : ℝ ↦ -θ_m * (t - r)) θ_m s := by
      simpa using ((hasDerivAt_id s).const_sub t).const_mul (-θ_m)
    simpa using h1.exp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 t)]
  simp

private lemma integral_exp_liquidation_right (θ_m t T : ℝ) :
    (∫ s in t..T, Real.exp (-θ_m * (s - t)) * θ_m) = 1 - Real.exp (-θ_m * (T - t)) := by
  have hderiv : ∀ s ∈ uIcc t T,
      HasDerivAt (fun r ↦ -Real.exp (-θ_m * (r - t))) (Real.exp (-θ_m * (s - t)) * θ_m) s := by
    intro s _
    have h1 : HasDerivAt (fun r : ℝ ↦ -θ_m * (r - t)) (-θ_m) s := by
      simpa using ((hasDerivAt_id s).sub_const t).const_mul (-θ_m)
    simpa using h1.exp.const_mul (-1 : ℝ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) t T)]
  simp
  ring

/-- Constant transient impact `-2x / (2 + \theta_m T)` along `[0, T]` generated by the
Obizhaeva-Wang exponential-impact liquidation profile. -/
theorem expLiquidation_constant_impact {x θ_m T : ℝ} (h : 2 + θ_m * T ≠ 0) (t : ℝ) :
    expLiquidationBlock x θ_m T * Real.exp (-θ_m * t) +
      (∫ s in (0 : ℝ)..t, Real.exp (-θ_m * (t - s)) * expLiquidationInteriorRate x θ_m T) +
      (∫ s in t..T, Real.exp (-θ_m * (s - t)) * expLiquidationInteriorRate x θ_m T) +
      expLiquidationBlock x θ_m T * Real.exp (-θ_m * (T - t)) =
      -(2 * x) / (2 + θ_m * T) := by
  have hleft :
      (∫ s in (0 : ℝ)..t, Real.exp (-θ_m * (t - s)) * expLiquidationInteriorRate x θ_m T) =
        (-x / (2 + θ_m * T)) * (1 - Real.exp (-θ_m * t)) := by
    have hfactor : (fun s ↦ Real.exp (-θ_m * (t - s)) * expLiquidationInteriorRate x θ_m T) =
        (fun s ↦ (-x / (2 + θ_m * T)) * (Real.exp (-θ_m * (t - s)) * θ_m)) := by
      ext s; unfold expLiquidationInteriorRate; ring
    rw [hfactor, intervalIntegral.integral_const_mul, integral_exp_liquidation_left θ_m t]
  have hright :
      (∫ s in t..T, Real.exp (-θ_m * (s - t)) * expLiquidationInteriorRate x θ_m T) =
        (-x / (2 + θ_m * T)) * (1 - Real.exp (-θ_m * (T - t))) := by
    have hfactor : (fun s ↦ Real.exp (-θ_m * (s - t)) * expLiquidationInteriorRate x θ_m T) =
        (fun s ↦ (-x / (2 + θ_m * T)) * (Real.exp (-θ_m * (s - t)) * θ_m)) := by
      ext s; unfold expLiquidationInteriorRate; ring
    rw [hfactor, intervalIntegral.integral_const_mul, integral_exp_liquidation_right θ_m t T]
  rw [hleft, hright]
  unfold expLiquidationBlock
  field_simp [h]
  ring

private lemma beta_eq_gamma_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ProbabilityTheory.beta a b = Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  rw [← TauCeti.integral_rpow_mul_one_sub_rpow ha hb, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm,
    Real.betaIntegral_eq_gamma_div ha hb]

private lemma beta_pos_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < ProbabilityTheory.beta a b := by
  rw [beta_eq_gamma_div ha hb]
  have hga := Real.Gamma_pos_of_pos ha
  have hgb := Real.Gamma_pos_of_pos hb
  have hgab := Real.Gamma_pos_of_pos (add_pos ha hb)
  positivity

/-- Gatheral-Schied-Slynko power-law signal-free liquidation profile
`u_{\mathrm{pow}}^\star(t) =
  -x [t(T-t)]^{\nu_m - 1} / (T^{2\nu_m - 1}\mathrm{B}(\nu_m, \nu_m))`. -/
noncomputable def powerLawLiquidationRate (x ν_m T t : ℝ) : ℝ :=
  -(x * (t * (T - t)) ^ (ν_m - 1)) / (T ^ (2 * ν_m - 1) * ProbabilityTheory.beta ν_m ν_m)

/-- Total inventory liquidated by the power-law profile on `[0, T]` equals `-x`. -/
theorem powerLawLiquidation_total_trade {x ν_m T : ℝ} (hT : 0 < T) (hν : 0 < ν_m) :
    (∫ t in (0 : ℝ)..T, powerLawLiquidationRate x ν_m T t) = -x := by
  have hT_ne : T ≠ 0 := ne_of_gt hT
  have hbeta_ne : ProbabilityTheory.beta ν_m ν_m ≠ 0 := ne_of_gt (beta_pos_of_pos hν hν)
  have hscale :
      (∫ t in (0 : ℝ)..T, (t * (T - t)) ^ (ν_m - 1)) =
        T * ∫ s in (0 : ℝ)..1, ((T * s) * (T - T * s)) ^ (ν_m - 1) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun t : ℝ ↦ (t * (T - t)) ^ (ν_m - 1)) hT_ne (a := 0) (b := 1)
    simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hT_ne, one_mul]
  have hinner_eq :
      (∫ s in (0 : ℝ)..1, ((T * s) * (T - T * s)) ^ (ν_m - 1)) =
        T ^ (2 * ν_m - 2) * ∫ s in (0 : ℝ)..1, s ^ (ν_m - 1) * (1 - s) ^ (ν_m - 1) := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm,
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s ⟨hs0, hs1⟩ ↦ ?_
    have h1s : 0 < 1 - s := sub_pos.mpr hs1
    have hprod : (T * s) * (T - T * s) = T ^ (2 : ℕ) * (s * (1 - s)) := by ring
    rw [hprod, Real.mul_rpow (sq_nonneg T) (mul_nonneg (le_of_lt hs0) (le_of_lt h1s)),
      Real.mul_rpow (le_of_lt hs0) (le_of_lt h1s), ← Real.rpow_natCast T 2,
      ← Real.rpow_mul (le_of_lt hT)]
    have hexp : ((2 : ℕ) : ℝ) * (ν_m - 1) = 2 * ν_m - 2 := by norm_num; ring
    rw [hexp]
  unfold powerLawLiquidationRate
  simp only [neg_div, intervalIntegral.integral_neg, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_const_mul, hscale, hinner_eq,
    TauCeti.integral_rpow_mul_one_sub_rpow hν hν]
  have hT_pow : T * (T ^ (2 * ν_m - 2) * ProbabilityTheory.beta ν_m ν_m) =
      T ^ (2 * ν_m - 1) * ProbabilityTheory.beta ν_m ν_m := by
    calc T * (T ^ (2 * ν_m - 2) * ProbabilityTheory.beta ν_m ν_m)
        = (T ^ (1 : ℝ) * T ^ (2 * ν_m - 2)) * ProbabilityTheory.beta ν_m ν_m := by
          rw [Real.rpow_one]; ring
      _ = T ^ (1 + (2 * ν_m - 2)) * ProbabilityTheory.beta ν_m ν_m := by rw [← Real.rpow_add hT]
      _ = T ^ (2 * ν_m - 1) * ProbabilityTheory.beta ν_m ν_m := by ring_nf
  rw [hT_pow]
  have hden_ne : T ^ (2 * ν_m - 1) * ProbabilityTheory.beta ν_m ν_m ≠ 0 :=
    mul_ne_zero (ne_of_gt (Real.rpow_pos_of_pos hT _)) hbeta_ne
  field_simp [hden_ne]

end LiquidationProfiles

/-! ### 3. Power-Law Kernel Beta Factorization and Half-Line Continuation -/

section PowerLawContinuation

private lemma integral_Ioi_shift (g : ℝ → ℝ) (c : ℝ) :
    (∫ u in Ioi c, g u) = ∫ u in Ioi (0 : ℝ), g (u + c) := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_add_right_eq_self (fun u : ℝ ↦ (Ioi c).indicator g u) c]
  congr 1 with u
  by_cases hu : 0 < u
  · have huc : c < u + c := lt_add_of_pos_left c hu
    simp [Set.indicator, hu, huc]
  · have huc : ¬ c < u + c := by linarith
    simp [Set.indicator, hu, huc]

private lemma powerLawKernelBetaFactorization_of_lt {ν_m s t : ℝ} (hν_lo : 1 / 2 < ν_m)
    (hν_hi : ν_m < 1) (hst : s < t) :
    (∫ r in Ioi (max t s), (r - t) ^ (-ν_m) * (r - s) ^ (-ν_m)) =
      |t - s| ^ (1 - 2 * ν_m) * ProbabilityTheory.beta (1 - ν_m) (2 * ν_m - 1) := by
  have hδ : 0 < t - s := sub_pos.mpr hst
  have ha : 0 < 1 - ν_m := sub_pos.mpr hν_hi
  have hb : 0 < 2 * ν_m - 1 := by linarith
  rw [max_eq_left (le_of_lt hst), abs_of_pos hδ]
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
    (fun r : ℝ ↦ (r - t) ^ (-ν_m) * (r - s) ^ (-ν_m)) (t / (t - s)) hδ
  have hmul_zero : (t - s) * (t / (t - s)) = t := mul_div_cancel₀ t (ne_of_gt hδ)
  rw [hmul_zero, smul_eq_mul] at hcomp
  have hscale_ioi :
      (∫ r in Ioi t, (r - t) ^ (-ν_m) * (r - s) ^ (-ν_m)) =
        (t - s) * ∫ u in Ioi (t / (t - s)),
          ((t - s) * u - t) ^ (-ν_m) * ((t - s) * u - s) ^ (-ν_m) := by
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hδ), one_mul]
  have hbeta := TauCeti.integral_rpow_mul_one_add_rpow ha hb
  have hsub1 : (1 - ν_m) - 1 = -ν_m := by ring
  have hsub2 : -((1 - ν_m) + (2 * ν_m - 1)) = -ν_m := by ring
  rw [hsub1, hsub2] at hbeta
  have hintegrand :
      (∫ u in Ioi (0 : ℝ),
        ((t - s) * (u + t / (t - s)) - t) ^ (-ν_m) *
          ((t - s) * (u + t / (t - s)) - s) ^ (-ν_m)) =
        (t - s) ^ (-2 * ν_m) * ∫ u in Ioi (0 : ℝ), u ^ (-ν_m) * (1 + u) ^ (-ν_m) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [mem_Ioi] at hu
    have h1 : (t - s) * (u + t / (t - s)) - t = (t - s) * u := by rw [mul_add, hmul_zero]; ring
    have h2 : (t - s) * (u + t / (t - s)) - s = (t - s) * (1 + u) := by
      rw [mul_add, hmul_zero]; ring
    rw [h1, h2, Real.mul_rpow (le_of_lt hδ) (le_of_lt hu),
      Real.mul_rpow (le_of_lt hδ) (by linarith)]
    have hpow : (t - s) ^ (-ν_m) * (t - s) ^ (-ν_m) = (t - s) ^ (-2 * ν_m) := by
      rw [← Real.rpow_add hδ]; ring_nf
    calc (t - s) ^ (-ν_m) * u ^ (-ν_m) * ((t - s) ^ (-ν_m) * (1 + u) ^ (-ν_m))
        = ((t - s) ^ (-ν_m) * (t - s) ^ (-ν_m)) * (u ^ (-ν_m) * (1 + u) ^ (-ν_m)) := by ring
      _ = (t - s) ^ (-2 * ν_m) * (u ^ (-ν_m) * (1 + u) ^ (-ν_m)) := by rw [hpow]
  rw [hscale_ioi, integral_Ioi_shift, hintegrand, hbeta]
  calc (t - s) * ((t - s) ^ (-2 * ν_m) * ProbabilityTheory.beta (1 - ν_m) (2 * ν_m - 1))
      = ((t - s) ^ (1 : ℝ) * (t - s) ^ (-2 * ν_m)) *
          ProbabilityTheory.beta (1 - ν_m) (2 * ν_m - 1) := by rw [Real.rpow_one]; ring
    _ = (t - s) ^ (1 + -2 * ν_m) * ProbabilityTheory.beta (1 - ν_m) (2 * ν_m - 1) := by
        rw [← Real.rpow_add hδ]
    _ = (t - s) ^ (1 - 2 * ν_m) * ProbabilityTheory.beta (1 - ν_m) (2 * ν_m - 1) := by ring_nf

/-- Beta-function factorization of the fractional power-law kernel
`\int_{\max(t, s)}^\infty (r - t)^{-\nu_m} (r - s)^{-\nu_m}\,dr =
  |t - s|^{1 - 2\nu_m} \mathrm{B}(1 - \nu_m, 2\nu_m - 1)`
for `1/2 < \nu_m < 1` and `t \ne s`. -/
theorem powerLawKernelBetaFactorization {ν_m s t : ℝ} (hν_lo : 1 / 2 < ν_m) (hν_hi : ν_m < 1)
    (hne : t ≠ s) :
    (∫ r in Ioi (max t s), (r - t) ^ (-ν_m) * (r - s) ^ (-ν_m)) =
      |t - s| ^ (1 - 2 * ν_m) * ProbabilityTheory.beta (1 - ν_m) (2 * ν_m - 1) := by
  rcases lt_trichotomy s t with hst | rfl | hts
  · exact powerLawKernelBetaFactorization_of_lt hν_lo hν_hi hst
  · exact absurd rfl hne
  · have hswap := powerLawKernelBetaFactorization_of_lt hν_lo hν_hi hts
    rw [max_comm, abs_sub_comm] at hswap
    simpa only [mul_comm] using hswap

/-- Inherited fractional memory from realized past trading rates
`\phi_{\mathrm{past}}(t) =
  \frac{1}{\Gamma(1 - \nu_m)} \int_{-\infty}^0 (t - s)^{-\nu_m} u_s^{\mathrm{past}}\,ds`. -/
noncomputable def inheritedMemoryPhi (ν_m : ℝ) (uPast : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Real.Gamma (1 - ν_m))⁻¹ * ∫ s in Iic (0 : ℝ), (t - s) ^ (-ν_m) * uPast s

/-- Optimal half-line fractional continuation policy:
`u_t^\star = c_s D_{0+}^{1-\nu_m}\alpha_t -
  \frac{\sin(\pi\nu_m)}{\pi} t^{\nu_m - 1}
    \int_{-\infty}^0 \frac{(-s)^{1-\nu_m}}{t - s} u_s^{\mathrm{past}}\,ds`. -/
noncomputable def initializedFractionalPolicy (ν_m γ θ_s β : ℝ) (α uPast : ℝ → ℝ)
    (t : ℝ) : ℝ :=
  (θ_s ^ (1 - ν_m) / (γ * (θ_s + β))) *
      MeasureTheory.riemannLiouvilleDeriv (1 - ν_m) 0 α t -
    (Real.sin (Real.pi * ν_m) / Real.pi) * t ^ (ν_m - 1) *
      ∫ s in Iic (0 : ℝ), ((-s) ^ (1 - ν_m) / (t - s)) * uPast s

/-- Riemann-Liouville fractional integral inversion on the power law `s^{\nu_m - 1}`:
`(I_{0+}^{1 - \nu_m} (\cdot^{\nu_m - 1}))(t) = \Gamma(\nu_m)` for `0 < \nu_m < 1` and `t > 0`. -/
theorem riemannLiouville_power_law_inversion {ν_m t : ℝ} (hν0 : 0 < ν_m) (hν1 : ν_m < 1)
    (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleIntegral (1 - ν_m) 0 (fun s ↦ s ^ (ν_m - 1)) t =
      Real.Gamma ν_m := by
  have h1 := MeasureTheory.riemannLiouvilleIntegral_sub_rpow
    (α := 1 - ν_m) (β := ν_m - 1) (a := 0) (x := t) (by linarith) (by linarith) ht
  simpa [sub_zero, show (ν_m - 1) + 1 = ν_m by ring,
    show 1 - ν_m + (ν_m - 1) + 1 = 1 by ring,
    show 1 - ν_m + (ν_m - 1) = 0 by ring] using h1

/-- Fractional Euler-Lagrange matching: for the OU conditional
forecast `\mathbb{E}_t[\alpha_r] = e^{-\theta_s(r - t)}\alpha_t` and
`c_s = \theta_s^{1 - \nu_m} / (\gamma(\theta_s + \beta))`, evaluating the adapted marginal
fractional cost at `y_r = c_s \mathbb{E}_t[\alpha_r]` equals the discounted marginal signal
earnings `\alpha_t / (\theta_s + \beta)`. -/
theorem marginalCost_eq_marginalEarnings {ν_m γ θ_s β t α_t : ℝ}
    (hν1 : ν_m < 1) (hγ : γ ≠ 0) (hθ : 0 < θ_s) (hθβ : θ_s + β ≠ 0) :
    (γ / Real.Gamma (1 - ν_m)) *
      (∫ r in Ioi t, (r - t) ^ (-ν_m) *
        ((θ_s ^ (1 - ν_m) / (γ * (θ_s + β))) * (Real.exp (-θ_s * (r - t)) * α_t))) =
      α_t / (θ_s + β) := by
  have h1ν : 0 < 1 - ν_m := sub_pos.mpr hν1
  have hG_ne : Real.Gamma (1 - ν_m) ≠ 0 := (Real.Gamma_pos_of_pos h1ν).ne'
  rw [integral_Ioi_shift]
  have hrew : (fun u : ℝ ↦ (u + t - t) ^ (-ν_m) *
      ((θ_s ^ (1 - ν_m) / (γ * (θ_s + β))) * (Real.exp (-θ_s * (u + t - t)) * α_t))) =
      fun u : ℝ ↦ ((θ_s ^ (1 - ν_m) / (γ * (θ_s + β))) * α_t) *
        (u ^ (-ν_m) * Real.exp (-θ_s * u)) := by
    ext u; rw [add_sub_cancel_right]; ring
  rw [hrew, MeasureTheory.integral_const_mul]
  have hgam : (∫ u in Ioi (0 : ℝ), u ^ (-ν_m) * Real.exp (-θ_s * u)) =
      (1 / θ_s) ^ (1 - ν_m) * Real.Gamma (1 - ν_m) := by
    have h0 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 - ν_m) (r := θ_s) h1ν hθ
    have hrew_int : (fun u : ℝ ↦ u ^ (-ν_m) * Real.exp (-θ_s * u)) =
        fun u : ℝ ↦ u ^ ((1 - ν_m) - 1) * Real.exp (-(θ_s * u)) := by
      ext u; congr 2 <;> ring
    rw [hrew_int]
    exact h0
  rw [hgam, one_div, Real.inv_rpow hθ.le]
  have hθ_ne : θ_s ^ (1 - ν_m) ≠ 0 := (Real.rpow_pos_of_pos hθ _).ne'
  field_simp [hγ, hG_ne, hθβ, hθ_ne]

private lemma pastKernel_intervalIntegrable {ν_m b : ℝ} (hν0 : 0 < ν_m) (hb : 0 ≤ b) :
    IntervalIntegrable (fun v : ℝ ↦ v ^ (ν_m - 1) / (1 + v)) volume 0 b := by
  have hdom : IntervalIntegrable (fun v : ℝ ↦ v ^ (ν_m - 1)) volume 0 b :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  refine hdom.mono_fun' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    exact (measurable_id.pow_const _).div (measurable_const.add measurable_id)
  · rw [Filter.EventuallyLE, ae_restrict_iff' (by simp [hb])]
    refine Filter.Eventually.of_forall fun v hv ↦ ?_
    rw [uIoc_of_le hb] at hv
    have hv0 : 0 < v := hv.1
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.rpow_nonneg hv0.le _) (by linarith))]
    exact div_le_self (Real.rpow_nonneg hv0.le _) (by linarith)

private lemma pastKernel_hasDerivAt {ν_m z : ℝ} (hν0 : 0 < ν_m) (hz : 0 < z) :
    HasDerivAt (fun w : ℝ ↦ ∫ v in (0 : ℝ)..w, v ^ (ν_m - 1) / (1 + v))
      (z ^ (ν_m - 1) / (1 + z)) z := by
  let h : ℝ → ℝ := fun v ↦ v ^ (ν_m - 1) / (1 + v)
  have hh_contOn : ContinuousOn h (Ioi 0) := by
    refine (ContinuousOn.rpow_const continuousOn_id fun v hv ↦
      Or.inl (ne_of_gt (mem_Ioi.mp hv))).div ?_ fun v hv ↦ by linarith [mem_Ioi.mp hv]
    exact (continuous_const.add continuous_id).continuousOn
  have hh_meas : StronglyMeasurableAtFilter h (𝓝 z) volume :=
    hh_contOn.stronglyMeasurableAtFilter isOpen_Ioi (μ := volume) z hz
  exact intervalIntegral.integral_hasDerivAt_right
    (pastKernel_intervalIntegrable hν0 hz.le) hh_meas (hh_contOn.continuousAt (Ioi_mem_nhds hz))

private lemma pastKernel_abel_integral {ν_m t s : ℝ} (hν0 : 0 < ν_m) (hν1 : ν_m < 1)
    (ht : 0 < t) (hs : s < 0) :
    (∫ r in Ioo (0 : ℝ) t, (t - r) ^ (ν_m - 1) * (r - s) ^ (-ν_m)) =
      ∫ v in (0 : ℝ)..(t / (-s)), v ^ (ν_m - 1) / (1 + v) := by
  let h : ℝ → ℝ := fun v ↦ v ^ (ν_m - 1) / (1 + v)
  let H : ℝ → ℝ := fun z ↦ ∫ v in (0 : ℝ)..z, h v
  let G : ℝ → ℝ := fun r ↦ -H ((t - r) / (r - s))
  have hs_pos : 0 < -s := neg_pos.mpr hs
  have hH_cont : ContinuousOn H (Ici 0) := by
    intro z hz
    have h1 : ContinuousOn H (uIcc 0 (z + 1)) :=
      intervalIntegral.continuousOn_primitive_interval'
        (pastKernel_intervalIntegrable hν0 (by linarith [mem_Ici.mp hz])) left_mem_uIcc
    have hsub : Icc 0 (z + 1) ∈ nhdsWithin z (Ici 0) :=
      mem_nhdsWithin.mpr ⟨Iio (z + 1), isOpen_Iio, show z < z + 1 by linarith,
        fun y ⟨hy1, hy2⟩ ↦ ⟨hy2, hy1.le⟩⟩
    rw [uIcc_of_le (by linarith [mem_Ici.mp hz])] at h1
    exact (h1 z ⟨mem_Ici.mp hz, by linarith⟩).mono_of_mem_nhdsWithin hsub
  have hG_cont : ContinuousOn G (uIcc 0 t) := by
    rw [uIcc_of_le ht.le]
    refine ContinuousOn.neg (hH_cont.comp ?_ fun r hr ↦
      div_nonneg (sub_nonneg.mpr hr.2) (by linarith [hr.1]))
    exact (continuous_const.sub continuous_id).continuousOn.div
      (continuous_id.sub continuous_const).continuousOn fun r hr ↦ by dsimp; linarith [hr.1]
  have hG_deriv : ∀ r ∈ Ioo 0 t,
      HasDerivAt G ((t - r) ^ (ν_m - 1) * (r - s) ^ (-ν_m)) r := by
    intro r hr
    have htr : 0 < t - r := sub_pos.mpr hr.2
    have hrs : 0 < r - s := by linarith [hr.1]
    have hts : 0 < t - s := by linarith
    have hz_pos : 0 < (t - r) / (r - s) := div_pos htr hrs
    have hquot_deriv : HasDerivAt (fun u : ℝ ↦ (t - u) / (u - s))
        (-(t - s) / (r - s) ^ 2) r := by
      have hd1 : HasDerivAt (fun u : ℝ ↦ t - u) (-1) r := (hasDerivAt_id r).const_sub t
      have hd2 : HasDerivAt (fun u : ℝ ↦ u - s) 1 r := (hasDerivAt_id r).sub_const s
      convert hd1.div hd2 hrs.ne' using 1; ring
    have hcomp := ((pastKernel_hasDerivAt hν0 hz_pos).comp r hquot_deriv).neg
    convert hcomp using 1
    · rfl
    have h1z : 1 + (t - r) / (r - s) = (t - s) / (r - s) := by field_simp [hrs.ne']; ring
    have hdiv_pow : ((t - r) / (r - s)) ^ (ν_m - 1) =
        (t - r) ^ (ν_m - 1) / (r - s) ^ (ν_m - 1) := Real.div_rpow htr.le hrs.le (ν_m - 1)
    rw [h1z, hdiv_pow]
    have hpow_combine : (r - s) ^ (-(ν_m - 1)) * (r - s) ^ (1 : ℝ) * (r - s) ^ (-2 : ℝ) =
        (r - s) ^ (-ν_m) := by
      rw [← Real.rpow_add hrs, ← Real.rpow_add hrs]; congr 1; ring
    have hrs_inv1 : (r - s) ^ (ν_m - 1) ≠ 0 := (Real.rpow_pos_of_pos hrs _).ne'
    calc (t - r) ^ (ν_m - 1) * (r - s) ^ (-ν_m)
        = (t - r) ^ (ν_m - 1) * ((r - s) ^ (-(ν_m - 1)) * (r - s) ^ (1 : ℝ) *
            (r - s) ^ (-2 : ℝ)) := by rw [hpow_combine]
      _ = -((t - r) ^ (ν_m - 1) / (r - s) ^ (ν_m - 1) / ((t - s) / (r - s)) *
            (-(t - s) / (r - s) ^ 2)) := by
            rw [Real.rpow_neg hrs.le, Real.rpow_one, Real.rpow_neg hrs.le,
              show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            field_simp [hrs.ne', hts.ne', hrs_inv1]
  have hint_r : IntervalIntegrable
      (fun r : ℝ ↦ (t - r) ^ (ν_m - 1) * (r - s) ^ (-ν_m)) volume 0 t := by
    have hdom :
        IntervalIntegrable (fun r : ℝ ↦ (-s) ^ (-ν_m) * (t - r) ^ (ν_m - 1)) volume 0 t := by
      have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (ν_m - 1)) volume 0 t :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have h1 : IntervalIntegrable (fun r : ℝ ↦ (t - r) ^ (ν_m - 1)) volume 0 t := by
        simpa [sub_self] using (h0.comp_sub_left t).symm
      exact h1.const_mul _
    refine hdom.mono_fun' ?_ ?_
    · exact (((measurable_const.sub measurable_id).pow_const _).mul
        ((measurable_id.sub measurable_const).pow_const _)).aestronglyMeasurable
    · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
      refine Filter.Eventually.of_forall fun r hr ↦ ?_
      rw [uIoc_of_le ht.le] at hr
      have htr : 0 ≤ t - r := sub_nonneg.mpr hr.2
      have hrs : 0 < r - s := by linarith [hr.1]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg htr _)
        (Real.rpow_nonneg hrs.le _)), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg htr _)
      exact Real.rpow_le_rpow_of_nonpos hs_pos (by linarith [hr.1]) (by linarith)
  have hG_tend0 : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT ht]
    exact (hG_cont 0 left_mem_uIcc).mono_left
      (nhdsWithin_mono 0 (uIcc_of_le ht.le ▸ Ioo_subset_Icc_self))
  have hG_tendt : Tendsto G (𝓝[<] t) (𝓝 (G t)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT ht]
    exact (hG_cont t right_mem_uIcc).mono_left
      (nhdsWithin_mono t (uIcc_of_le ht.le ▸ Ioo_subset_Icc_self))
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (f := G) ht hG_deriv
      hint_r hG_tend0 hG_tendt]
  have hH0 : H 0 = 0 := intervalIntegral.integral_same
  have hGt : G t = 0 := by dsimp [G]; rw [sub_self, zero_div, hH0, neg_zero]
  have hG0 : G 0 = -H (t / (-s)) := by dsimp [G]; rw [sub_zero, zero_sub]
  rw [hGt, hG0, sub_neg_eq_add, zero_add]

/-- Exact Riemann-Liouville derivative of the past-trade power-law kernel
`(t - r)^{\nu_m - 1}(r - s)^{-\nu_m}` for `0 < \nu_m < 1`, `t > 0`, and `s < 0`. -/
theorem pastKernel_rlDeriv_eq {ν_m t s : ℝ} (hν0 : 0 < ν_m) (hν1 : ν_m < 1)
    (ht : 0 < t) (hs : s < 0) :
    HasDerivAt (fun τ : ℝ ↦ (Real.Gamma ν_m * Real.Gamma (1 - ν_m))⁻¹ *
      ∫ r in Ioo (0 : ℝ) τ, (τ - r) ^ (ν_m - 1) * (r - s) ^ (-ν_m))
      ((Real.sin (Real.pi * ν_m) / Real.pi) * t ^ (ν_m - 1) *
        ((-s) ^ (1 - ν_m) / (t - s))) t := by
  have hs_pos : 0 < -s := neg_pos.mpr hs
  have hts : 0 < t - s := by linarith
  have hlin : HasDerivAt (fun τ : ℝ ↦ τ / (-s)) (1 / (-s)) t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const ((-s)⁻¹)
  have hcomp := (pastKernel_hasDerivAt hν0 (div_pos ht hs_pos)).comp t hlin
  have hscaled := hcomp.const_mul (Real.Gamma ν_m * Real.Gamma (1 - ν_m))⁻¹
  have hev : (fun τ : ℝ ↦ (Real.Gamma ν_m * Real.Gamma (1 - ν_m))⁻¹ *
      ∫ r in Ioo (0 : ℝ) τ, (τ - r) ^ (ν_m - 1) * (r - s) ^ (-ν_m)) =ᶠ[𝓝 t]
      (fun τ : ℝ ↦ (Real.Gamma ν_m * Real.Gamma (1 - ν_m))⁻¹ *
        ∫ v in (0 : ℝ)..(τ / (-s)), v ^ (ν_m - 1) / (1 + v)) := by
    filter_upwards [Ioi_mem_nhds ht] with τ hτ
    rw [pastKernel_abel_integral hν0 hν1 (mem_Ioi.mp hτ) hs]
  refine (hscaled.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [Real.Gamma_mul_Gamma_one_sub ν_m, inv_div, Real.div_rpow ht.le hs_pos.le]
  have h1s : 1 + t / (-s) = (t - s) / (-s) := by field_simp [hs.ne]; ring
  rw [h1s]
  have hs_pow : (-s) ^ (1 - ν_m) * (-s) ^ (ν_m - 1) = 1 := by
    rw [← Real.rpow_add hs_pos, show 1 - ν_m + (ν_m - 1) = 0 by ring, Real.rpow_zero]
  have hs_rpow_ne : (-s) ^ (ν_m - 1) ≠ 0 := (Real.rpow_pos_of_pos hs_pos _).ne'
  calc (Real.sin (Real.pi * ν_m) / Real.pi) *
        ((t ^ (ν_m - 1) / (-s) ^ (ν_m - 1)) / ((t - s) / (-s)) * (1 / (-s)))
      = (Real.sin (Real.pi * ν_m) / Real.pi) * t ^ (ν_m - 1) *
          (((-s) ^ (1 - ν_m) * (-s) ^ (ν_m - 1)) / ((-s) ^ (ν_m - 1) * (t - s))) := by
            rw [hs_pow]; field_simp [hs.ne, hts.ne', hs_rpow_ne]
    _ = (Real.sin (Real.pi * ν_m) / Real.pi) * t ^ (ν_m - 1) *
          ((-s) ^ (1 - ν_m) / (t - s)) := by
            field_simp [hs_rpow_ne, hts.ne']

/-- Fractional optimality derivation: if the total impact
state `y = \phi_{\mathrm{past}} + I_{0+}^{1-\nu_m} u^\star` satisfies `y(r) = c_s \alpha(r)` on
`(0, T)`, applying the initialized Riemann-Liouville derivative `D_{0+}^{1-\nu_m}` recovers
`u^\star(t) = \mathrm{initializedFractionalPolicy}(\nu_m, \gamma, \theta_s, \beta, \alpha,
  u^{\mathrm{past}}, t)`. -/
theorem initializedFractionalPolicy_of_optimality_eq {ν_m γ θ_s β T t : ℝ}
    {α uPast uStar : ℝ → ℝ}
    (hν0 : 0 < ν_m) (hν1 : ν_m < 1) (ht : t ∈ Ioo 0 T)
    (hu_cont : ContinuousOn uStar (Icc 0 T))
    (hα_diff : DifferentiableAt ℝ (MeasureTheory.riemannLiouvilleIntegral ν_m 0 α) t)
    (hphi_int : ∀ r ∈ Ioo 0 T,
      MeasureTheory.RiemannLiouvilleIntegrable ν_m 0 (inheritedMemoryPhi ν_m uPast) r)
    (hphi_diff : DifferentiableAt ℝ
      (MeasureTheory.riemannLiouvilleIntegral ν_m 0 (inheritedMemoryPhi ν_m uPast)) t)
    (hphi_rl : MeasureTheory.riemannLiouvilleDeriv (1 - ν_m) 0 (inheritedMemoryPhi ν_m uPast) t =
      (Real.sin (Real.pi * ν_m) / Real.pi) * t ^ (ν_m - 1) *
        ∫ s in Iic (0 : ℝ), ((-s) ^ (1 - ν_m) / (t - s)) * uPast s)
    (hopt_eq : ∀ r ∈ Ioo 0 T,
      MeasureTheory.riemannLiouvilleIntegral (1 - ν_m) 0 uStar r +
        inheritedMemoryPhi ν_m uPast r =
      (θ_s ^ (1 - ν_m) / (γ * (θ_s + β))) * α r) :
    uStar t = initializedFractionalPolicy ν_m γ θ_s β α uPast t := by
  set c_s := θ_s ^ (1 - ν_m) / (γ * (θ_s + β))
  have hab : 0 < T := ht.1.trans ht.2
  have hu_rl : MeasureTheory.riemannLiouvilleDeriv (1 - ν_m) 0
      (MeasureTheory.riemannLiouvilleIntegral (1 - ν_m) 0 uStar) t = uStar t :=
    MeasureTheory.riemannLiouvilleDeriv_riemannLiouvilleIntegral
      (α := 1 - ν_m) (a := 0) (b := T) (x := t) (by linarith) (by linarith) hu_cont ht
  have hint_u_diff : DifferentiableAt ℝ
      (MeasureTheory.riemannLiouvilleIntegral ν_m 0
        (MeasureTheory.riemannLiouvilleIntegral (1 - ν_m) 0 uStar)) t := by
    have hev : MeasureTheory.riemannLiouvilleIntegral ν_m 0
        (MeasureTheory.riemannLiouvilleIntegral (1 - ν_m) 0 uStar) =ᶠ[𝓝 t]
        fun r ↦ ∫ s in Ioo 0 r, uStar s := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
      rw [MeasureTheory.riemannLiouvilleIntegral_riemannLiouvilleIntegral
        hν0 (by linarith) hu_cont (Ioo_subset_Icc_self hr),
        add_sub_cancel, MeasureTheory.riemannLiouvilleIntegral_one]
    have hprim : HasDerivAt (fun r ↦ ∫ s in Ioo 0 r, uStar s) (uStar t) t := by
      let fext : ℝ → ℝ := fun r ↦ uStar (max 0 (min T r))
      have hfext : Continuous fext :=
        hu_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
          fun r ↦ ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
      have hfext_eq : EqOn fext uStar (Icc 0 T) := fun r hr ↦ by
        simp [fext, min_eq_right hr.2, max_eq_right hr.1]
      have hd := intervalIntegral.integral_hasDerivAt_right (hfext.intervalIntegrable 0 t)
        hfext.aestronglyMeasurable.stronglyMeasurableAtFilter hfext.continuousAt
      rw [hfext_eq (Ioo_subset_Icc_self ht)] at hd
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
      rw [intervalIntegral.integral_of_le hr.1.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
        (hfext_eq ⟨hs.1.le, hs.2.le.trans hr.2.le⟩).symm
    exact (hprim.congr_of_eventuallyEq hev).differentiableAt
  have hev_eq : (MeasureTheory.riemannLiouvilleIntegral ν_m 0
      (MeasureTheory.riemannLiouvilleIntegral (1 - ν_m) 0 uStar) +
      MeasureTheory.riemannLiouvilleIntegral ν_m 0 (inheritedMemoryPhi ν_m uPast)) =ᶠ[𝓝 t]
      (c_s • MeasureTheory.riemannLiouvilleIntegral ν_m 0 α) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    dsimp only [Pi.add_apply, Pi.smul_apply]
    have hint1 : MeasureTheory.RiemannLiouvilleIntegrable ν_m 0
        (MeasureTheory.riemannLiouvilleIntegral (1 - ν_m) 0 uStar) r :=
      MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hν0
        ((MeasureTheory.continuousOn_riemannLiouvilleIntegral (by linarith) hab.le hu_cont).mono
          (Icc_subset_Icc_right hr.2.le))
    have hsum_r := MeasureTheory.riemannLiouvilleIntegral_add hint1 (hphi_int r hr)
    have hcongr_r : MeasureTheory.riemannLiouvilleIntegral ν_m 0
        (MeasureTheory.riemannLiouvilleIntegral (1 - ν_m) 0 uStar +
          inheritedMemoryPhi ν_m uPast) r =
        MeasureTheory.riemannLiouvilleIntegral ν_m 0 (fun s ↦ c_s * α s) r :=
      MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦
        hopt_eq s ⟨hs.1, hs.2.trans hr.2⟩
    have hsmul_r : MeasureTheory.riemannLiouvilleIntegral ν_m 0 (fun s ↦ c_s * α s) r =
        c_s * MeasureTheory.riemannLiouvilleIntegral ν_m 0 α r := by
      change MeasureTheory.riemannLiouvilleIntegral ν_m 0 (c_s • α) r = _
      rw [MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul]
    rw [smul_eq_mul]
    linarith
  have hderiv_eq := hev_eq.deriv_eq
  have hsmul_eq : deriv (c_s • MeasureTheory.riemannLiouvilleIntegral ν_m 0 α) t =
      c_s * deriv (MeasureTheory.riemannLiouvilleIntegral ν_m 0 α) t := by
    change deriv (fun r ↦ c_s * MeasureTheory.riemannLiouvilleIntegral ν_m 0 α r) t = _
    exact deriv_const_mul c_s hα_diff
  rw [deriv_add hint_u_diff hphi_diff, hsmul_eq] at hderiv_eq
  have h1ν : 1 - (1 - ν_m) = ν_m := by ring
  have hu_deriv : deriv (MeasureTheory.riemannLiouvilleIntegral ν_m 0
      (MeasureTheory.riemannLiouvilleIntegral (1 - ν_m) 0 uStar)) t = uStar t := by
    simpa [MeasureTheory.riemannLiouvilleDeriv_def, h1ν] using hu_rl
  have hphi_deriv : deriv (MeasureTheory.riemannLiouvilleIntegral ν_m 0
      (inheritedMemoryPhi ν_m uPast)) t =
      (Real.sin (Real.pi * ν_m) / Real.pi) * t ^ (ν_m - 1) *
        ∫ s in Iic (0 : ℝ), ((-s) ^ (1 - ν_m) / (t - s)) * uPast s := by
    simpa [MeasureTheory.riemannLiouvilleDeriv_def, h1ν] using hphi_rl
  have hα_deriv : deriv (MeasureTheory.riemannLiouvilleIntegral ν_m 0 α) t =
      MeasureTheory.riemannLiouvilleDeriv (1 - ν_m) 0 α t := by
    rw [MeasureTheory.riemannLiouvilleDeriv_def, h1ν]
  dsimp [initializedFractionalPolicy]
  change uStar t = c_s * MeasureTheory.riemannLiouvilleDeriv (1 - ν_m) 0 α t -
    (Real.sin (Real.pi * ν_m) / Real.pi) * t ^ (ν_m - 1) *
      ∫ s in Iic (0 : ℝ), ((-s) ^ (1 - ν_m) / (t - s)) * uPast s
  rw [hu_deriv, hphi_deriv, hα_deriv] at hderiv_eq
  linarith

/-- Small-time trading-rate asymptotic for `initializedFractionalPolicy`: for `0 < \nu_m < 1`
and `C^1` signal path `\alpha`,
`u^\star(t) = \frac{\Delta_0}{\Gamma(\nu_m)} t^{\nu_m - 1} + o(t^{\nu_m - 1})` as
`t \downarrow 0`, where `\Delta_0 = c_s \alpha(0) - \phi_{\mathrm{past}}(0)`. -/
theorem initializedFractionalPolicy_small_time {ν_m γ θ_s β T : ℝ} {α uPast : ℝ → ℝ}
    (hν0 : 0 < ν_m) (hν1 : ν_m < 1) (hT : 0 < T)
    (hα : ContDiffOn ℝ 1 α (Icc 0 T))
    (huPast_int : IntegrableOn (fun s : ℝ ↦ (-s) ^ (-ν_m) * ‖uPast s‖) (Iic 0))
    (huPast_meas : AEStronglyMeasurable uPast (volume.restrict (Iic 0))) :
    (fun t ↦ initializedFractionalPolicy ν_m γ θ_s β α uPast t -
      (((θ_s ^ (1 - ν_m) / (γ * (θ_s + β))) * α 0 - inheritedMemoryPhi ν_m uPast 0) /
        Real.Gamma ν_m) * t ^ (ν_m - 1)) =o[𝓝[>] 0] (fun t ↦ t ^ (ν_m - 1)) := by
  set c_s := θ_s ^ (1 - ν_m) / (γ * (θ_s + β))
  have h1ν : 0 < 1 - ν_m := sub_pos.mpr hν1
  have hGν_ne : Real.Gamma ν_m ≠ 0 := (Real.Gamma_pos_of_pos hν0).ne'
  have hG1ν_ne : Real.Gamma (1 - ν_m) ≠ 0 := (Real.Gamma_pos_of_pos h1ν).ne'
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hα.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl)
  have hcap_bound : ∀ t ∈ Ioo 0 T,
      ‖MeasureTheory.caputoDeriv (1 - ν_m) 0 α t‖ ≤ M * t ^ ν_m / Real.Gamma (ν_m + 1) := by
    intro t ht
    rw [MeasureTheory.caputoDeriv_def]
    have hcongr : MeasureTheory.riemannLiouvilleIntegral ν_m 0 (deriv α) t =
        MeasureTheory.riemannLiouvilleIntegral ν_m 0 (derivWithin α (Icc 0 T)) t := by
      refine MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ ?_
      exact (derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 (hs.2.trans ht.2))).symm
    rw [show 1 - (1 - ν_m) = ν_m by ring, hcongr]
    simpa [sub_zero] using MeasureTheory.norm_riemannLiouvilleIntegral_le hν0 ht.1.le
      fun s hs ↦ hM s ⟨hs.1.le, (hs.2.trans ht.2).le⟩
  have hrl_α : (fun t ↦ MeasureTheory.riemannLiouvilleDeriv (1 - ν_m) 0 α t -
      (α 0 / Real.Gamma ν_m) * t ^ (ν_m - 1)) =o[𝓝[>] 0] (fun t ↦ t ^ (ν_m - 1)) := by
    have hcap_o : (fun t ↦ MeasureTheory.caputoDeriv (1 - ν_m) 0 α t) =o[𝓝[>] 0]
        (fun t ↦ t ^ (ν_m - 1)) := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      have hG_pos : 0 < Real.Gamma (ν_m + 1) := Real.Gamma_pos_of_pos (by linarith)
      have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT.le⟩)
      have hlim : Tendsto (fun t : ℝ ↦ (M / Real.Gamma (ν_m + 1)) * t) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := M / Real.Gamma (ν_m + 1))).mul
          (continuousWithinAt_id (x := (0 : ℝ)) (s := Ioi (0 : ℝ)))
      filter_upwards [Ioo_mem_nhdsGT hT, (tendsto_order.mp hlim).2 c hc] with t ht hct
      have ht_pos : 0 < t := ht.1
      have hpow_split : t ^ ν_m = t * t ^ (ν_m - 1) := by
        conv_lhs => rw [show ν_m = 1 + (ν_m - 1) by ring]
        rw [Real.rpow_add ht_pos, Real.rpow_one]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
      calc ‖MeasureTheory.caputoDeriv (1 - ν_m) 0 α t‖
          ≤ M * t ^ ν_m / Real.Gamma (ν_m + 1) := hcap_bound t ht
        _ = ((M / Real.Gamma (ν_m + 1)) * t) * t ^ (ν_m - 1) := by rw [hpow_split]; ring
        _ ≤ c * t ^ (ν_m - 1) :=
            mul_le_mul_of_nonneg_right hct.le (Real.rpow_pos_of_pos ht_pos _).le
    refine hcap_o.congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsGT hT] with t ht
    rw [MeasureTheory.riemannLiouvilleDeriv_eq_caputoDeriv_add (by linarith) hα ht]
    simp only [sub_zero, show 1 - (1 - ν_m) = ν_m by ring, show -(1 - ν_m) = ν_m - 1 by ring,
      smul_eq_mul]
    ring
  let K : ℝ → ℝ := fun t ↦ (Real.sin (Real.pi * ν_m) / Real.pi) *
    ∫ s in Iic (0 : ℝ), ((-s) ^ (1 - ν_m) / (t - s)) * uPast s
  have hK_lim : Tendsto K (𝓝[>] 0) (𝓝 (inheritedMemoryPhi ν_m uPast 0 / Real.Gamma ν_m)) := by
    have hint_lim : Tendsto
        (fun t : ℝ ↦ ∫ s in Iic (0 : ℝ), ((-s) ^ (1 - ν_m) / (t - s)) * uPast s)
        (𝓝[>] 0) (𝓝 (∫ s in Iic (0 : ℝ), (-s) ^ (-ν_m) * uPast s)) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun s : ℝ ↦ (-s) ^ (-ν_m) * ‖uPast s‖) ?_ ?_ huPast_int ?_
      · filter_upwards [self_mem_nhdsWithin] with t _
        have hm : Measurable (fun s : ℝ ↦ (-s) ^ (1 - ν_m) / (t - s)) :=
          (measurable_id.neg.pow_const _).div (measurable_const.sub measurable_id)
        exact hm.aestronglyMeasurable.mul huPast_meas
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [ae_restrict_iff' measurableSet_Iic]
        have hne0 : ∀ᵐ s ∂volume, s ≠ (0 : ℝ) := by rw [ae_iff]; simp
        filter_upwards [hne0] with s hs_ne hs_le
        have hs0 : s < 0 := lt_of_le_of_ne (mem_Iic.mp hs_le) hs_ne
        have hs_pos : 0 < -s := neg_pos.mpr hs0
        have ht0 : 0 < t := mem_Ioi.mp ht
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.rpow_nonneg hs_pos.le _)
          (by linarith))]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [div_le_iff₀ (by linarith)]
        calc (-s) ^ (1 - ν_m)
            = (-s) ^ (-ν_m) * (-s) ^ (1 : ℝ) := by
                rw [← Real.rpow_add hs_pos]; congr 1; ring
          _ = (-s) ^ (-ν_m) * (-s) := by rw [Real.rpow_one]
          _ ≤ (-s) ^ (-ν_m) * (t - s) :=
                mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hs_pos.le _)
      · rw [ae_restrict_iff' measurableSet_Iic]
        have hne0 : ∀ᵐ s ∂volume, s ≠ (0 : ℝ) := by rw [ae_iff]; simp
        filter_upwards [hne0] with s hs_ne hs_le
        have hs0 : s < 0 := lt_of_le_of_ne (mem_Iic.mp hs_le) hs_ne
        have hs_pos : 0 < -s := neg_pos.mpr hs0
        have hlim_s : Tendsto (fun t : ℝ ↦ ((-s) ^ (1 - ν_m) / (t - s)) * uPast s) (𝓝[>] 0)
            (𝓝 (((-s) ^ (1 - ν_m) / (0 - s)) * uPast s)) :=
          (tendsto_const_nhds.div
            ((continuousWithinAt_id (x := (0 : ℝ)) (s := Ioi (0 : ℝ))).sub tendsto_const_nhds)
            (by dsimp; linarith)).mul tendsto_const_nhds
        have hval_s : ((-s) ^ (1 - ν_m) / (0 - s)) * uPast s = (-s) ^ (-ν_m) * uPast s := by
          congr 1
          rw [zero_sub, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hs_pos]
          congr 1; ring
        rwa [hval_s] at hlim_s
    have hmul := (tendsto_const_nhds (x := Real.sin (Real.pi * ν_m) / Real.pi)).mul hint_lim
    have hlim_val : (Real.sin (Real.pi * ν_m) / Real.pi) *
        ∫ s in Iic (0 : ℝ), (-s) ^ (-ν_m) * uPast s =
        inheritedMemoryPhi ν_m uPast 0 / Real.Gamma ν_m := by
      have hrefl := Real.Gamma_mul_Gamma_one_sub ν_m
      dsimp [inheritedMemoryPhi]
      simp only [zero_sub]
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm ((Real.Gamma (1 - ν_m))⁻¹),
        mul_assoc _ _ (Real.Gamma ν_m)⁻¹, ← mul_inv, mul_comm (Real.Gamma (1 - ν_m)), hrefl]
      field_simp [hGν_ne, hG1ν_ne]
    rwa [hlim_val] at hmul
  have hK_o : (fun t ↦ (K t - inheritedMemoryPhi ν_m uPast 0 / Real.Gamma ν_m) * t ^ (ν_m - 1))
      =o[𝓝[>] 0] (fun t ↦ t ^ (ν_m - 1)) := by
    have hsub0 : Tendsto (fun t ↦ K t - inheritedMemoryPhi ν_m uPast 0 / Real.Gamma ν_m)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using hK_lim.sub
        (tendsto_const_nhds (x := inheritedMemoryPhi ν_m uPast 0 / Real.Gamma ν_m))
    have hdiv0 : Tendsto
        (fun t ↦ ((K t - inheritedMemoryPhi ν_m uPast 0 / Real.Gamma ν_m) * t ^ (ν_m - 1)) /
          t ^ (ν_m - 1)) (𝓝[>] 0) (𝓝 0) := by
      refine hsub0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (mem_Ioi.mp ht) _).ne').symm
    exact (Asymptotics.isLittleO_iff_tendsto' (by
      filter_upwards [self_mem_nhdsWithin] with t ht h0
      exact absurd h0 (Real.rpow_pos_of_pos (mem_Ioi.mp ht) _).ne')).mpr hdiv0
  have hcomb := (hrl_α.const_mul_left c_s).sub hK_o
  refine hcomb.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with t _
  dsimp [initializedFractionalPolicy, K, c_s]
  ring

/-- Small-time cumulative trade asymptotic: if
`u^\star(t) = \frac{\Delta_0}{\Gamma(\nu_m)} t^{\nu_m - 1} + o(t^{\nu_m - 1})` as `t \downarrow 0`,
then
`\int_0^\varepsilon u^\star(t)\,dt =
  \frac{\Delta_0}{\Gamma(1 + \nu_m)} \varepsilon^{\nu_m} + o(\varepsilon^{\nu_m})`
as `\varepsilon \downarrow 0`. -/
theorem initialTrade_asymptotic {ν_m Δ_0 : ℝ} {uStar : ℝ → ℝ} (hν : 0 < ν_m)
    (hu : (fun t ↦ uStar t - (Δ_0 / Real.Gamma ν_m) * t ^ (ν_m - 1)) =o[𝓝[>] 0]
      (fun t ↦ t ^ (ν_m - 1)))
    (hu_int : ∀ᶠ ε in 𝓝[>] 0, IntervalIntegrable uStar volume 0 ε) :
    (fun ε ↦ (∫ t in (0 : ℝ)..ε, uStar t) - (Δ_0 / Real.Gamma (1 + ν_m)) * ε ^ ν_m)
      =o[𝓝[>] 0] (fun ε ↦ ε ^ ν_m) := by
  have hν_ne : ν_m ≠ 0 := ne_of_gt hν
  have hexp_gt : -1 < ν_m - 1 := by linarith
  have hgamma_add : Real.Gamma (1 + ν_m) = ν_m * Real.Gamma ν_m := by
    rw [add_comm, Real.Gamma_add_one hν_ne]
  have hlead_int : ∀ {ε : ℝ}, 0 < ε →
      (∫ t in (0 : ℝ)..ε, (Δ_0 / Real.Gamma ν_m) * t ^ (ν_m - 1)) =
        (Δ_0 / Real.Gamma (1 + ν_m)) * ε ^ ν_m := by
    intro ε _
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hexp_gt),
      sub_add_cancel, Real.zero_rpow hν_ne, sub_zero, hgamma_add]
    ring
  rw [Asymptotics.isLittleO_iff] at hu ⊢
  intro c hc
  have hbound_t := hu (mul_pos hc hν)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hbound_t hu_int ⊢
  rcases hbound_t with ⟨δ₁, hδ₁, h1⟩
  rcases hu_int with ⟨δ₂, hδ₂, h2⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε hε_dist hε_pos ↦ ?_⟩
  rw [mem_Ioi] at hε_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hε_dist
  have hε_lt1 : ε < δ₁ := lt_of_lt_of_le hε_dist (min_le_left _ _)
  have hε_lt2 : ε < δ₂ := lt_of_lt_of_le hε_dist (min_le_right _ _)
  have hε_int : IntervalIntegrable uStar volume 0 ε :=
    h2 (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_lt2) hε_pos
  have hlead_integrable :
      IntervalIntegrable (fun t ↦ (Δ_0 / Real.Gamma ν_m) * t ^ (ν_m - 1)) volume 0 ε :=
    (intervalIntegral.intervalIntegrable_rpow' hexp_gt).const_mul _
  have hdiff_eq :
      (∫ t in (0 : ℝ)..ε, uStar t) - (Δ_0 / Real.Gamma (1 + ν_m)) * ε ^ ν_m =
        ∫ t in (0 : ℝ)..ε, (uStar t - (Δ_0 / Real.Gamma ν_m) * t ^ (ν_m - 1)) := by
    rw [← hlead_int hε_pos, ← intervalIntegral.integral_sub hε_int hlead_integrable]
  rw [hdiff_eq, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hε_pos ν_m)]
  have hbound_int :
      IntervalIntegrable (fun t ↦ c * ν_m * t ^ (ν_m - 1)) volume 0 ε :=
    (intervalIntegral.intervalIntegrable_rpow' hexp_gt).const_mul (c * ν_m)
  have hnorm_le :
      |∫ t in (0 : ℝ)..ε, (uStar t - (Δ_0 / Real.Gamma ν_m) * t ^ (ν_m - 1))| ≤
        ∫ t in (0 : ℝ)..ε, c * ν_m * t ^ (ν_m - 1) := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le (le_of_lt hε_pos) ?_ hbound_int
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    have ht_pos : 0 < t := ht.1
    have hb := h1 (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact lt_of_le_of_lt ht.2 hε_lt1) ht_pos
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos ht_pos _)] at hb
    exact hb
  have hrhs : (∫ t in (0 : ℝ)..ε, c * ν_m * t ^ (ν_m - 1)) = c * ε ^ ν_m := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hexp_gt),
      sub_add_cancel, Real.zero_rpow hν_ne, sub_zero]
    field_simp [hν_ne]
  exact hnorm_le.trans_eq hrhs

/-- Cumulative small-time trade asymptotic for `initializedFractionalPolicy`. -/
theorem initializedFractionalPolicy_cumulative_asymptotic {ν_m γ θ_s β T : ℝ}
    {α uPast : ℝ → ℝ}
    (hν0 : 0 < ν_m) (hν1 : ν_m < 1) (hT : 0 < T)
    (hα : ContDiffOn ℝ 1 α (Icc 0 T))
    (huPast_int : IntegrableOn (fun s : ℝ ↦ (-s) ^ (-ν_m) * ‖uPast s‖) (Iic 0))
    (huPast_meas : AEStronglyMeasurable uPast (volume.restrict (Iic 0)))
    (hu_int : ∀ᶠ ε in 𝓝[>] 0,
      IntervalIntegrable (initializedFractionalPolicy ν_m γ θ_s β α uPast) volume 0 ε) :
    (fun ε ↦ (∫ t in (0 : ℝ)..ε, initializedFractionalPolicy ν_m γ θ_s β α uPast t) -
      (((θ_s ^ (1 - ν_m) / (γ * (θ_s + β))) * α 0 - inheritedMemoryPhi ν_m uPast 0) /
        Real.Gamma (1 + ν_m)) * ε ^ ν_m) =o[𝓝[>] 0] (fun ε ↦ ε ^ ν_m) :=
  initialTrade_asymptotic hν0
    (initializedFractionalPolicy_small_time hν0 hν1 hT hα huPast_int huPast_meas) hu_int

/-- Expected cumulative signal earnings on `[0, T]` for position trajectory
`\pi_t = e^{-\beta t}\pi_0 + \int_0^t e^{-\beta(t - s)} u_s\,ds`. -/
noncomputable def halfLineSignalEarnings {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (β : ℝ) (α : Ω → ℝ → ℝ) (π₀ : Ω → ℝ) (u : Ω → ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ ω, (∫ t in (0 : ℝ)..T, α ω t *
    (Real.exp (-β * t) * π₀ ω + ∫ s in (0 : ℝ)..t, Real.exp (-β * (t - s)) * u ω s)) ∂μ

/-- Truncated half-line objective on `[0, T]` combining expected signal earnings and
Riemann-Liouville fractional impact energy. -/
noncomputable def halfLineTruncatedObjective {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ν_m γ β : ℝ) (α : Ω → ℝ → ℝ) (π₀ : Ω → ℝ) (phiPast u : Ω → ℝ → ℝ) (T : ℝ) : ℝ :=
  halfLineSignalEarnings μ β α π₀ u T -
    (γ / 2) * ∫ ω, (∫ t in (0 : ℝ)..T,
      (phiPast ω t + MeasureTheory.riemannLiouvilleIntegral (1 - ν_m) 0 (u ω) t) ^ 2) ∂μ

/-- Half-line Euler-Lagrange stationarity identity: for an OU
signal with rate `\theta_s > 0`, discounting `\beta > 0`, and fractional impact exponent
`0 < \nu_m < 1`, the marginal discounted signal gain
`\int_s^\infty e^{-(\theta_s + \beta)(t - s)}\,dt` equals the marginal fractional impact
kernel integral
`\frac{\gamma c_s}{\Gamma(1 - \nu_m)} \int_s^\infty (r - s)^{-\nu_m} e^{-\theta_s(r - s)}\,dr`. -/
theorem halfLineEulerLagrange_stationarity {ν_m γ θ_s β s : ℝ}
    (hν1 : ν_m < 1) (hγ : γ ≠ 0) (hθ : 0 < θ_s) (hβ : 0 < β) :
    (∫ t in Ioi s, Real.exp (-(θ_s + β) * (t - s))) =
      (γ * (θ_s ^ (1 - ν_m) / (γ * (θ_s + β))) / Real.Gamma (1 - ν_m)) *
        ∫ r in Ioi s, (r - s) ^ (-ν_m) * Real.exp (-θ_s * (r - s)) := by
  have h1ν : 0 < 1 - ν_m := sub_pos.mpr hν1
  have hG_ne : Real.Gamma (1 - ν_m) ≠ 0 := (Real.Gamma_pos_of_pos h1ν).ne'
  have hθβ : 0 < θ_s + β := add_pos hθ hβ
  have hθ_ne : θ_s ^ (1 - ν_m) ≠ 0 := (Real.rpow_pos_of_pos hθ _).ne'
  have hlhs : (∫ t in Ioi s, Real.exp (-(θ_s + β) * (t - s))) = (θ_s + β)⁻¹ := by
    rw [integral_Ioi_shift]
    have h0 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (r := θ_s + β) zero_lt_one hθβ
    have hrew : (fun u : ℝ ↦ Real.exp (-(θ_s + β) * (u + s - s))) =
        fun u : ℝ ↦ u ^ ((1 : ℝ) - 1) * Real.exp (-((θ_s + β) * u)) := by
      ext u; rw [add_sub_cancel_right, sub_self, Real.rpow_zero, one_mul]; congr 1; ring
    rw [hrew, h0]
    simp [Real.Gamma_one]
  have hrhs : (∫ r in Ioi s, (r - s) ^ (-ν_m) * Real.exp (-θ_s * (r - s))) =
      (1 / θ_s) ^ (1 - ν_m) * Real.Gamma (1 - ν_m) := by
    rw [integral_Ioi_shift]
    have hrew : (fun u : ℝ ↦ (u + s - s) ^ (-ν_m) * Real.exp (-θ_s * (u + s - s))) =
        fun u : ℝ ↦ u ^ ((1 - ν_m) - 1) * Real.exp (-(θ_s * u)) := by
      ext u; rw [add_sub_cancel_right]; congr 2 <;> ring
    rw [hrew]
    exact Real.integral_rpow_mul_exp_neg_mul_Ioi h1ν hθ
  rw [hlhs, hrhs, one_div, Real.inv_rpow hθ.le]
  field_simp [hγ, hG_ne, hθβ.ne', hθ_ne]

private lemma integral_add_quad_expand {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f g h : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    (∫ ω, (f ω + 2 * g ω + h ω) ∂μ) = (∫ ω, f ω ∂μ) + 2 * (∫ ω, g ω ∂μ) + ∫ ω, h ω ∂μ := by
  have hfg : Integrable (fun ω ↦ f ω + 2 * g ω) μ := hf.add (hg.const_mul 2)
  rw [integral_add hfg hh, integral_add hf (hg.const_mul 2), integral_const_mul]

/-- Half-line relative optimality identity: when the first
variation vanishes asymptotically,
`\lim_{T \to \infty} [J_T(u^\star + w) - J_T(u^\star)] =
  -\frac{\gamma}{2} \mathbb{E}_0 \int_0^\infty |I_{0+}^{1-\nu_m} w|^2\,dt`. -/
theorem halfLineRelativeObjective_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ν_m γ β : ℝ} {α : Ω → ℝ → ℝ} {π₀ : Ω → ℝ} {phiPast uStar w : Ω → ℝ → ℝ}
    (hrl_int : ∀ ω t,
      MeasureTheory.RiemannLiouvilleIntegrable (1 - ν_m) 0 (uStar ω) t ∧
      MeasureTheory.RiemannLiouvilleIntegrable (1 - ν_m) 0 (w ω) t)
    (hint_gain_u : ∀ T, Integrable
      (fun ω ↦ ∫ t in (0 : ℝ)..T, α ω t *
        (Real.exp (-β * t) * π₀ ω + ∫ s in (0 : ℝ)..t, Real.exp (-β * (t - s)) * uStar ω s)) μ)
    (hint_gain_w : ∀ T, Integrable
      (fun ω ↦ ∫ t in (0 : ℝ)..T, α ω t *
        ∫ s in (0 : ℝ)..t, Real.exp (-β * (t - s)) * w ω s) μ)
    (hint_gain_t : ∀ ω T,
      IntervalIntegrable
        (fun t ↦ α ω t * (Real.exp (-β * t) * π₀ ω +
          ∫ s in (0 : ℝ)..t, Real.exp (-β * (t - s)) * uStar ω s)) volume 0 T ∧
      IntervalIntegrable
        (fun t ↦ α ω t * ∫ s in (0 : ℝ)..t, Real.exp (-β * (t - s)) * w ω s) volume 0 T)
    (hint_gain_s : ∀ ω t,
      IntervalIntegrable (fun s ↦ Real.exp (-β * (t - s)) * uStar ω s) volume 0 t ∧
      IntervalIntegrable (fun s ↦ Real.exp (-β * (t - s)) * w ω s) volume 0 t)
    (hint_yStar : ∀ T, Integrable
      (fun ω ↦ ∫ t in (0 : ℝ)..T,
        (phiPast ω t +
          MeasureTheory.riemannLiouvilleIntegral (E := ℝ) (1 - ν_m) 0 (uStar ω) t) ^ 2) μ)
    (hint_cross : ∀ T, Integrable
      (fun ω ↦ ∫ t in (0 : ℝ)..T,
        (phiPast ω t +
          MeasureTheory.riemannLiouvilleIntegral (E := ℝ) (1 - ν_m) 0 (uStar ω) t) *
          MeasureTheory.riemannLiouvilleIntegral (E := ℝ) (1 - ν_m) 0 (w ω) t) μ)
    (hint_w : ∀ T, Integrable
      (fun ω ↦ ∫ t in (0 : ℝ)..T,
        (MeasureTheory.riemannLiouvilleIntegral (E := ℝ) (1 - ν_m) 0 (w ω) t) ^ 2) μ)
    (hint_t : ∀ ω T,
      IntervalIntegrable
        (fun t ↦ (phiPast ω t +
          MeasureTheory.riemannLiouvilleIntegral (E := ℝ) (1 - ν_m) 0 (uStar ω) t) ^ 2)
        volume 0 T ∧
      IntervalIntegrable
        (fun t ↦ (phiPast ω t +
          MeasureTheory.riemannLiouvilleIntegral (E := ℝ) (1 - ν_m) 0 (uStar ω) t) *
          MeasureTheory.riemannLiouvilleIntegral (E := ℝ) (1 - ν_m) 0 (w ω) t) volume 0 T ∧
      IntervalIntegrable
        (fun t ↦ (MeasureTheory.riemannLiouvilleIntegral (E := ℝ) (1 - ν_m) 0 (w ω) t) ^ 2)
        volume 0 T)
    (hfirst_var : Tendsto
      (fun T ↦ (∫ ω, (∫ t in (0 : ℝ)..T, α ω t *
        ∫ s in (0 : ℝ)..t, Real.exp (-β * (t - s)) * w ω s) ∂μ) -
        γ * ∫ ω, (∫ t in (0 : ℝ)..T,
          (phiPast ω t +
            MeasureTheory.riemannLiouvilleIntegral (E := ℝ) (1 - ν_m) 0 (uStar ω) t) *
            MeasureTheory.riemannLiouvilleIntegral (E := ℝ) (1 - ν_m) 0 (w ω) t) ∂μ)
      atTop (𝓝 0))
    {energyW : ℝ}
    (henergy_lim : Tendsto
      (fun T ↦ ∫ ω, (∫ t in (0 : ℝ)..T,
        (MeasureTheory.riemannLiouvilleIntegral (E := ℝ) (1 - ν_m) 0 (w ω) t) ^ 2) ∂μ)
      atTop (𝓝 energyW)) :
    Tendsto
      (fun T ↦ halfLineTruncatedObjective μ ν_m γ β α π₀ phiPast
          (fun ω t ↦ uStar ω t + w ω t) T -
        halfLineTruncatedObjective μ ν_m γ β α π₀ phiPast uStar T)
      atTop (𝓝 (-(γ / 2) * energyW)) := by
  have hgain_diff : ∀ T,
      halfLineSignalEarnings μ β α π₀ (fun ω t ↦ uStar ω t + w ω t) T -
        halfLineSignalEarnings μ β α π₀ uStar T =
      ∫ ω, (∫ t in (0 : ℝ)..T, α ω t *
        ∫ s in (0 : ℝ)..t, Real.exp (-β * (t - s)) * w ω s) ∂μ := by
    intro T
    unfold halfLineSignalEarnings
    have hinner : ∀ ω,
        (∫ t in (0 : ℝ)..T, α ω t * (Real.exp (-β * t) * π₀ ω +
          ∫ s in (0 : ℝ)..t, Real.exp (-β * (t - s)) * (uStar ω s + w ω s))) =
        (∫ t in (0 : ℝ)..T, α ω t * (Real.exp (-β * t) * π₀ ω +
          ∫ s in (0 : ℝ)..t, Real.exp (-β * (t - s)) * uStar ω s)) +
        (∫ t in (0 : ℝ)..T, α ω t *
          ∫ s in (0 : ℝ)..t, Real.exp (-β * (t - s)) * w ω s) := by
      intro ω
      rcases hint_gain_t ω T with ⟨ht1, ht2⟩
      have hfn : (fun t ↦ α ω t * (Real.exp (-β * t) * π₀ ω +
          ∫ s in (0 : ℝ)..t, Real.exp (-β * (t - s)) * (uStar ω s + w ω s))) =
          fun t ↦ α ω t * (Real.exp (-β * t) * π₀ ω +
            ∫ s in (0 : ℝ)..t, Real.exp (-β * (t - s)) * uStar ω s) +
          α ω t * ∫ s in (0 : ℝ)..t, Real.exp (-β * (t - s)) * w ω s := by
        ext t
        rcases hint_gain_s ω t with ⟨hs1, hs2⟩
        have hmul : (fun s ↦ Real.exp (-β * (t - s)) * (uStar ω s + w ω s)) =
            fun s ↦ Real.exp (-β * (t - s)) * uStar ω s +
              Real.exp (-β * (t - s)) * w ω s := by ext s; ring
        rw [hmul, intervalIntegral.integral_add hs1 hs2]; ring
      rw [hfn, intervalIntegral.integral_add ht1 ht2]
    simp_rw [hinner]
    rw [integral_add (hint_gain_u T) (hint_gain_w T), add_sub_cancel_left]
  have hdiff : ∀ T,
      halfLineTruncatedObjective μ ν_m γ β α π₀ phiPast
          (fun ω t ↦ uStar ω t + w ω t) T -
        halfLineTruncatedObjective μ ν_m γ β α π₀ phiPast uStar T =
        ((∫ ω, (∫ t in (0 : ℝ)..T, α ω t *
          ∫ s in (0 : ℝ)..t, Real.exp (-β * (t - s)) * w ω s) ∂μ) -
          γ * ∫ ω, (∫ t in (0 : ℝ)..T,
            (phiPast ω t +
              MeasureTheory.riemannLiouvilleIntegral (E := ℝ) (1 - ν_m) 0 (uStar ω) t) *
              MeasureTheory.riemannLiouvilleIntegral (E := ℝ) (1 - ν_m) 0 (w ω) t) ∂μ) -
        (γ / 2) * ∫ ω, (∫ t in (0 : ℝ)..T,
          (MeasureTheory.riemannLiouvilleIntegral (E := ℝ) (1 - ν_m) 0 (w ω) t) ^ 2) ∂μ := by
    intro T
    let I := MeasureTheory.riemannLiouvilleIntegral (E := ℝ) (1 - ν_m) 0
    have hinner_int : ∀ ω,
        (∫ t in (0 : ℝ)..T, (phiPast ω t + I (fun s ↦ uStar ω s + w ω s) t) ^ 2) =
          (∫ t in (0 : ℝ)..T, (phiPast ω t + I (uStar ω) t) ^ 2) +
          2 * (∫ t in (0 : ℝ)..T, (phiPast ω t + I (uStar ω) t) * I (w ω) t) +
          (∫ t in (0 : ℝ)..T, (I (w ω) t) ^ 2) := by
      intro ω
      rcases hint_t ω T with ⟨h1, h2, h3⟩
      have hsq :
          (fun t ↦ (phiPast ω t + I (fun s ↦ uStar ω s + w ω s) t) ^ 2) =
            (fun t ↦ ((phiPast ω t + I (uStar ω) t) ^ 2 +
              2 * ((phiPast ω t + I (uStar ω) t) * I (w ω) t)) + (I (w ω) t) ^ 2) := by
        ext t
        rcases hrl_int ω t with ⟨hu_rl, hw_rl⟩
        have hadd : I (fun s ↦ uStar ω s + w ω s) t = I (uStar ω) t + I (w ω) t :=
          MeasureTheory.riemannLiouvilleIntegral_add (E := ℝ) hu_rl hw_rl
        rw [hadd]; ring
      rw [hsq, intervalIntegral.integral_add (h1.add (h2.const_mul 2)) h3,
        intervalIntegral.integral_add h1 (h2.const_mul 2), intervalIntegral.integral_const_mul]
    unfold halfLineTruncatedObjective
    dsimp only [I] at hinner_int
    simp_rw [hinner_int]
    rw [integral_add_quad_expand μ (hint_yStar T) (hint_cross T) (hint_w T)]
    linarith [hgain_diff T]
  simp_rw [hdiff]
  simpa using hfirst_var.sub (henergy_lim.const_mul (γ / 2))

end PowerLawContinuation

/-! ### 4. Causally Separable Convex Costs -/

section NonlinearCosts

/-- One-dimensional Fenchel conjugate
`\phi^*(\zeta) = \sup_{y \in \mathbb{R}} (y\zeta - \phi(y))`
for a cost functional `\phi : \mathbb{R} \to \overline{\mathbb{R}}`. -/
noncomputable def scalarFenchelConjugate (φ : ℝ → EReal) (ζ : ℝ) : EReal :=
  TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) φ ζ

/-- Definitional unfolding lemma for `scalarFenchelConjugate`. -/
theorem scalarFenchelConjugate_apply (φ : ℝ → EReal) (ζ : ℝ) :
    scalarFenchelConjugate φ ζ = ⨆ y : ℝ, (((y * ζ : ℝ) : EReal) - φ y) := by
  unfold scalarFenchelConjugate; rw [TauCeti.fenchelConjugate_apply]; rfl

/-- Pointwise Fenchel optimality: if `y^\star` satisfies the
Fenchel-Young equality `y^\star \zeta = \phi(y^\star) + \phi^*(\zeta)`, then `y^\star` maximizes
`y \mapsto y\zeta - \phi(y)` over `\mathbb{R}` with optimal value `\phi^*(\zeta)`. -/
theorem pointwise_fenchel_optimality {φ : ℝ → ℝ} {ζ yStar : ℝ}
    (hconj_ne_top : scalarFenchelConjugate (fun x ↦ (φ x : EReal)) ζ ≠ ⊤)
    (hyStar : yStar * ζ - φ yStar =
      (scalarFenchelConjugate (fun x ↦ (φ x : EReal)) ζ).toReal) :
    (∀ y : ℝ, y * ζ - φ y ≤ (scalarFenchelConjugate (fun x ↦ (φ x : EReal)) ζ).toReal) ∧
      yStar * ζ - φ yStar = (scalarFenchelConjugate (fun x ↦ (φ x : EReal)) ζ).toReal := by
  refine ⟨fun y ↦ ?_, hyStar⟩
  have hle := TauCeti.le_toReal_add_toReal_fenchelConjugate (B := LinearMap.mul ℝ ℝ)
    (f := fun x ↦ (φ x : EReal)) (x := y) (y := ζ) (EReal.coe_ne_top _) hconj_ne_top
  simp only [LinearMap.mul_apply', EReal.toReal_coe] at hle
  unfold scalarFenchelConjugate; linarith

/-- Strict convexity of `\phi` guarantees uniqueness of the pointwise Fenchel-Young maximizer
`y^\star`. -/
theorem strictConvex_pointwise_uniqueness {φ : ℝ → ℝ}
    (hstrict : StrictConvexOn ℝ univ φ) {ζ y₁ y₂ : ℝ}
    (hconj_ne_top : scalarFenchelConjugate (fun x ↦ (φ x : EReal)) ζ ≠ ⊤)
    (hy₁ : y₁ * ζ - φ y₁ = (scalarFenchelConjugate (fun x ↦ (φ x : EReal)) ζ).toReal)
    (hy₂ : y₂ * ζ - φ y₂ = (scalarFenchelConjugate (fun x ↦ (φ x : EReal)) ζ).toReal) :
    y₁ = y₂ := by
  by_contra hne
  have hmid_le : ((1 / 2 : ℝ) * y₁ + (1 / 2 : ℝ) * y₂) * ζ -
      φ ((1 / 2 : ℝ) * y₁ + (1 / 2 : ℝ) * y₂) ≤
      (scalarFenchelConjugate (fun x ↦ (φ x : EReal)) ζ).toReal :=
    (pointwise_fenchel_optimality hconj_ne_top hy₁).1 _
  have hstrict_mid : φ ((1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂) <
      (1 / 2 : ℝ) • φ y₁ + (1 / 2 : ℝ) • φ y₂ :=
    hstrict.2 (mem_univ y₁) (mem_univ y₂) hne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hstrict_mid
  linarith

/-- Real-valued Fenchel conjugate `\zeta \mapsto (\phi^*(\zeta)).\mathrm{toReal}` is convex
wherever `\phi^*(\zeta) \in \mathbb{R}`. -/
theorem convexOn_toReal_scalarFenchelConjugate {φ : ℝ → EReal}
    (hfin : ∀ ζ : ℝ, scalarFenchelConjugate φ ζ ≠ ⊥ ∧ scalarFenchelConjugate φ ζ ≠ ⊤) :
    ConvexOn ℝ univ (fun ζ ↦ (scalarFenchelConjugate φ ζ).toReal) := by
  have hepi := TauCeti.convex_epigraph_fenchelConjugate (LinearMap.mul ℝ ℝ) φ
  rw [convexOn_iff_forall_pos]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hmem_x : (x, (scalarFenchelConjugate φ x).toReal) ∈
      {p : ℝ × ℝ | scalarFenchelConjugate φ p.1 ≤ (p.2 : EReal)} := by
    change scalarFenchelConjugate φ x ≤ ((scalarFenchelConjugate φ x).toReal : EReal)
    rw [EReal.coe_toReal (hfin x).2 (hfin x).1]
  have hmem_y : (y, (scalarFenchelConjugate φ y).toReal) ∈
      {p : ℝ × ℝ | scalarFenchelConjugate φ p.1 ≤ (p.2 : EReal)} := by
    change scalarFenchelConjugate φ y ≤ ((scalarFenchelConjugate φ y).toReal : EReal)
    rw [EReal.coe_toReal (hfin y).2 (hfin y).1]
  have hcomb := hepi hmem_x hmem_y (le_of_lt ha) (le_of_lt hb) hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_ofPred_eq] at hcomb
  have hne_bot : TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) φ (a * x + b * y) ≠ ⊥ :=
    (hfin (a * x + b * y)).1
  exact EReal.toReal_le_toReal hcomb hne_bot (EReal.coe_ne_top _)

/-- Conditional Jensen inequality for the convex value function `\phi^*`:
`\mathbb{E}[\phi^*(\mathbb{E}[\xi \mid \mathcal{M}])] \le \mathbb{E}[\phi^*(\xi)]`. -/
theorem conditional_jensen_convex_value {Ω : Type*} {m m0 : MeasurableSpace Ω}
    {μ : Measure Ω} (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    {φStar : ℝ → ℝ} (hφ_cvx : ConvexOn ℝ univ φStar)
    {ξ : Ω → ℝ} (hξ_int : Integrable ξ μ) (hφ_int : Integrable (φStar ∘ ξ) μ)
    (hφ_cond_int : Integrable (φStar ∘ μ[ξ | m]) μ) :
    (∫ ω, φStar (μ[ξ | m] ω) ∂μ) ≤ ∫ ω, φStar (ξ ω) ∂μ := by
  have hae : φStar ∘ μ[ξ | m] ≤ᵐ[μ] μ[φStar ∘ ξ | m] :=
    hφ_cvx.map_condExp_le_of_finiteDimensional hm hξ_int hφ_int
  calc (∫ ω, φStar (μ[ξ | m] ω) ∂μ)
      ≤ ∫ ω, μ[φStar ∘ ξ | m] ω ∂μ := integral_mono_ae hφ_cond_int integrable_condExp hae
    _ = ∫ ω, φStar (ξ ω) ∂μ := integral_condExp hm

/-- Causally separable nonlinear trading objective
`\mathbb{E}[\xi B\pi - \phi(B\pi)]`. -/
noncomputable def nonlinearTradingObjective {Ω X : Type*} [MeasurableSpace Ω]
    [AddCommGroup X] [Module ℝ X] (B : X ≃ₗ[ℝ] (Ω → ℝ)) (μ : Measure Ω)
    (φ : ℝ → ℝ) (ξ : Ω → ℝ) (π : X) : ℝ :=
  (∫ ω, ξ ω * B π ω ∂μ) - ∫ ω, φ (B π ω) ∂μ

/-- Reconstructed optimal policy `\pi^\star = B^{-1} y^\star` from a pointwise
subdifferential selection `y^\star \in \partial\phi^*(\zeta)`. -/
noncomputable def nonlinearOptimalPolicy {Ω X : Type*} [AddCommGroup X] [Module ℝ X]
    (B : X ≃ₗ[ℝ] (Ω → ℝ)) (yStar : Ω → ℝ) : X :=
  B.symm yStar

/-- Expected Fenchel conjugate value `v^\star = \mathbb{E}[\phi^*(\zeta)]`. -/
noncomputable def nonlinearOptimalValue {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (φ : ℝ → ℝ) (ζ : Ω → ℝ) : ℝ :=
  ∫ ω, (scalarFenchelConjugate (fun x ↦ (φ x : EReal)) (ζ ω)).toReal ∂μ

/-- Causal admissibility of the reconstructed policy `\pi^\star = B^{-1} y^\star \in \mathcal{M}`
whenever `y^\star` is adapted. -/
theorem nonlinearOptimalPolicy_mem {Ω X : Type*} {m : MeasurableSpace Ω}
    [AddCommGroup X] [Module ℝ X] {M : Submodule ℝ X} {B : X ≃ₗ[ℝ] (Ω → ℝ)}
    (hBM : ∀ π : X, π ∈ M ↔ StronglyMeasurable[m] (B π))
    {yStar : Ω → ℝ} (hyStar : StronglyMeasurable[m] yStar) :
    nonlinearOptimalPolicy B yStar ∈ M := by
  rw [hBM, nonlinearOptimalPolicy, B.apply_symm_apply]
  exact hyStar

/-- Tower-property reduction of the nonlinear objective on adapted policies: for
`\pi \in \mathcal{M}`,
`\mathbb{E}[\xi B\pi] - \mathbb{E}[\phi(B\pi)] = \mathbb{E}[\zeta B\pi - \phi(B\pi)]`
with `\zeta = \mathbb{E}[\xi \mid \mathcal{M}]`. -/
theorem nonlinearObjective_eq_projected {Ω X : Type*} {m m0 : MeasurableSpace Ω}
    {μ : Measure Ω} (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    [AddCommGroup X] [Module ℝ X] {M : Submodule ℝ X} {B : X ≃ₗ[ℝ] (Ω → ℝ)}
    (hBM : ∀ π : X, π ∈ M ↔ StronglyMeasurable[m] (B π))
    {φ : ℝ → ℝ} {ξ : Ω → ℝ} (hξ : Integrable ξ μ)
    {π : X} (hπ : π ∈ M)
    (hξB : Integrable (fun ω ↦ ξ ω * B π ω) μ)
    (hζB : Integrable (fun ω ↦ μ[ξ | m] ω * B π ω) μ)
    (hφB : Integrable (fun ω ↦ φ (B π ω)) μ) :
    nonlinearTradingObjective B μ φ ξ π =
      ∫ ω, (μ[ξ | m] ω * B π ω - φ (B π ω)) ∂μ := by
  have hBπ : StronglyMeasurable[m] (B π) := (hBM π).mp hπ
  have htower : (∫ ω, ξ ω * B π ω ∂μ) = ∫ ω, μ[ξ | m] ω * B π ω ∂μ := by
    calc (∫ ω, ξ ω * B π ω ∂μ)
        = ∫ ω, μ[ξ * B π | m] ω ∂μ := (integral_condExp hm).symm
      _ = ∫ ω, μ[ξ | m] ω * B π ω ∂μ :=
          integral_congr_ae (condExp_mul_of_stronglyMeasurable_right hBπ hξB hξ)
  unfold nonlinearTradingObjective
  rw [htower, ← integral_sub hζB hφB]

/-- Exact value attainment of `\pi^\star = B^{-1} y^\star`:
`J(\pi^\star) = \mathbb{E}[\phi^*(\mathbb{E}[\xi \mid \mathcal{M}])]`. -/
theorem nonlinearOptimalPolicy_value {Ω X : Type*} {m m0 : MeasurableSpace Ω}
    {μ : Measure Ω} (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    [AddCommGroup X] [Module ℝ X] {M : Submodule ℝ X} {B : X ≃ₗ[ℝ] (Ω → ℝ)}
    (hBM : ∀ π : X, π ∈ M ↔ StronglyMeasurable[m] (B π))
    {φ : ℝ → ℝ} {ξ yStar : Ω → ℝ} (hξ : Integrable ξ μ)
    (hyStar_meas : StronglyMeasurable[m] yStar)
    (hξy : Integrable (fun ω ↦ ξ ω * yStar ω) μ)
    (hζy : Integrable (fun ω ↦ μ[ξ | m] ω * yStar ω) μ)
    (hφy : Integrable (fun ω ↦ φ (yStar ω)) μ)
    (hyStar_opt : ∀ ω, yStar ω * μ[ξ | m] ω - φ (yStar ω) =
      (scalarFenchelConjugate (fun x ↦ (φ x : EReal)) (μ[ξ | m] ω)).toReal) :
    nonlinearTradingObjective B μ φ ξ (nonlinearOptimalPolicy B yStar) =
      nonlinearOptimalValue μ φ (μ[ξ | m]) := by
  have hmem : nonlinearOptimalPolicy B yStar ∈ M := nonlinearOptimalPolicy_mem hBM hyStar_meas
  have hξB : Integrable (fun ω ↦ ξ ω * B (nonlinearOptimalPolicy B yStar) ω) μ := by
    simpa [nonlinearOptimalPolicy] using hξy
  have hζB : Integrable (fun ω ↦ μ[ξ | m] ω * B (nonlinearOptimalPolicy B yStar) ω) μ := by
    simpa [nonlinearOptimalPolicy] using hζy
  have hφB : Integrable (fun ω ↦ φ (B (nonlinearOptimalPolicy B yStar) ω)) μ := by
    simpa [nonlinearOptimalPolicy] using hφy
  rw [nonlinearObjective_eq_projected hm hBM hξ hmem hξB hζB hφB]
  unfold nonlinearOptimalValue
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [nonlinearOptimalPolicy, B.apply_symm_apply]
  rw [mul_comm, hyStar_opt ω]

private lemma integrable_toReal_scalarFenchelConjugate {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {φ : ℝ → ℝ} {ζ yStar : Ω → ℝ}
    (hζy : Integrable (fun ω ↦ ζ ω * yStar ω) μ) (hφy : Integrable (fun ω ↦ φ (yStar ω)) μ)
    (hyStar_opt : ∀ ω, yStar ω * ζ ω - φ (yStar ω) =
      (scalarFenchelConjugate (fun x ↦ (φ x : EReal)) (ζ ω)).toReal) :
    Integrable
      (fun ω ↦ (scalarFenchelConjugate (fun x ↦ (φ x : EReal)) (ζ ω)).toReal) μ := by
  have hcongr : (fun ω ↦ (scalarFenchelConjugate (fun x ↦ (φ x : EReal)) (ζ ω)).toReal) =
      fun ω ↦ ζ ω * yStar ω - φ (yStar ω) := by
    ext ω; rw [← hyStar_opt ω]; ring
  rw [hcongr]; exact hζy.sub hφy

/-- Global optimality of `\pi^\star = B^{-1} y^\star` over all causal adapted policies
`\pi \in \mathcal{M}`. -/
theorem nonlinearObjective_le_optimal {Ω X : Type*} {m m0 : MeasurableSpace Ω}
    {μ : Measure Ω} (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    [AddCommGroup X] [Module ℝ X] {M : Submodule ℝ X} {B : X ≃ₗ[ℝ] (Ω → ℝ)}
    (hBM : ∀ π : X, π ∈ M ↔ StronglyMeasurable[m] (B π))
    {φ : ℝ → ℝ} {ξ yStar : Ω → ℝ} (hξ : Integrable ξ μ)
    (hconj_ne_top : ∀ ω, scalarFenchelConjugate (fun x ↦ (φ x : EReal)) (μ[ξ | m] ω) ≠ ⊤)
    (hyStar_meas : StronglyMeasurable[m] yStar)
    (hξy : Integrable (fun ω ↦ ξ ω * yStar ω) μ)
    (hζy : Integrable (fun ω ↦ μ[ξ | m] ω * yStar ω) μ)
    (hφy : Integrable (fun ω ↦ φ (yStar ω)) μ)
    (hyStar_opt : ∀ ω, yStar ω * μ[ξ | m] ω - φ (yStar ω) =
      (scalarFenchelConjugate (fun x ↦ (φ x : EReal)) (μ[ξ | m] ω)).toReal)
    {π : X} (hπ : π ∈ M)
    (hξB : Integrable (fun ω ↦ ξ ω * B π ω) μ)
    (hζB : Integrable (fun ω ↦ μ[ξ | m] ω * B π ω) μ)
    (hφB : Integrable (fun ω ↦ φ (B π ω)) μ) :
    nonlinearTradingObjective B μ φ ξ π ≤
      nonlinearTradingObjective B μ φ ξ (nonlinearOptimalPolicy B yStar) := by
  rw [nonlinearObjective_eq_projected hm hBM hξ hπ hξB hζB hφB,
    nonlinearOptimalPolicy_value hm hBM hξ hyStar_meas hξy hζy hφy hyStar_opt]
  unfold nonlinearOptimalValue
  refine integral_mono (hζB.sub hφB)
    (integrable_toReal_scalarFenchelConjugate hζy hφy hyStar_opt) fun ω ↦ ?_
  rw [mul_comm (μ[ξ | m] ω) (B π ω)]
  exact (pointwise_fenchel_optimality (hconj_ne_top ω) (hyStar_opt ω)).1 (B π ω)

/-- Almost-everywhere uniqueness of the optimal causal policy `\pi^\star` when the convex
cost `\phi` is strictly convex. -/
theorem nonlinearObjective_eq_optimal_iff {Ω X : Type*} {m m0 : MeasurableSpace Ω}
    {μ : Measure Ω} (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    [AddCommGroup X] [Module ℝ X] {M : Submodule ℝ X} {B : X ≃ₗ[ℝ] (Ω → ℝ)}
    (hBM : ∀ π : X, π ∈ M ↔ StronglyMeasurable[m] (B π))
    {φ : ℝ → ℝ} (hstrict : StrictConvexOn ℝ univ φ)
    {ξ yStar : Ω → ℝ} (hξ : Integrable ξ μ)
    (hconj_ne_top : ∀ ω, scalarFenchelConjugate (fun x ↦ (φ x : EReal)) (μ[ξ | m] ω) ≠ ⊤)
    (hyStar_meas : StronglyMeasurable[m] yStar)
    (hξy : Integrable (fun ω ↦ ξ ω * yStar ω) μ)
    (hζy : Integrable (fun ω ↦ μ[ξ | m] ω * yStar ω) μ)
    (hφy : Integrable (fun ω ↦ φ (yStar ω)) μ)
    (hyStar_opt : ∀ ω, yStar ω * μ[ξ | m] ω - φ (yStar ω) =
      (scalarFenchelConjugate (fun x ↦ (φ x : EReal)) (μ[ξ | m] ω)).toReal)
    {π : X} (hπ : π ∈ M)
    (hξB : Integrable (fun ω ↦ ξ ω * B π ω) μ)
    (hζB : Integrable (fun ω ↦ μ[ξ | m] ω * B π ω) μ)
    (hφB : Integrable (fun ω ↦ φ (B π ω)) μ) :
    nonlinearTradingObjective B μ φ ξ π =
      nonlinearTradingObjective B μ φ ξ (nonlinearOptimalPolicy B yStar) ↔ B π =ᵐ[μ] yStar := by
  have hval_int := integrable_toReal_scalarFenchelConjugate hζy hφy hyStar_opt
  rw [nonlinearObjective_eq_projected hm hBM hξ hπ hξB hζB hφB,
    nonlinearOptimalPolicy_value hm hBM hξ hyStar_meas hξy hζy hφy hyStar_opt]
  unfold nonlinearOptimalValue
  have hle_pt : ∀ ω, μ[ξ | m] ω * B π ω - φ (B π ω) ≤
      (scalarFenchelConjugate (fun x ↦ (φ x : EReal)) (μ[ξ | m] ω)).toReal := fun ω ↦ by
    rw [mul_comm (μ[ξ | m] ω) (B π ω)]
    exact (pointwise_fenchel_optimality (hconj_ne_top ω) (hyStar_opt ω)).1 (B π ω)
  have hdiff_nn : (0 : Ω → ℝ) ≤ᵐ[μ] fun ω ↦
      (scalarFenchelConjugate (fun x ↦ (φ x : EReal)) (μ[ξ | m] ω)).toReal -
        (μ[ξ | m] ω * B π ω - φ (B π ω)) :=
    Filter.Eventually.of_forall fun ω ↦ sub_nonneg.mpr (hle_pt ω)
  have hsub_eq : (∫ ω, (scalarFenchelConjugate (fun x ↦ (φ x : EReal)) (μ[ξ | m] ω)).toReal ∂μ) -
      (∫ ω, (μ[ξ | m] ω * B π ω - φ (B π ω)) ∂μ) =
      ∫ ω, ((scalarFenchelConjugate (fun x ↦ (φ x : EReal)) (μ[ξ | m] ω)).toReal -
        (μ[ξ | m] ω * B π ω - φ (B π ω))) ∂μ :=
    (integral_sub hval_int (hζB.sub hφB)).symm
  rw [eq_comm, ← sub_eq_zero, hsub_eq,
    integral_eq_zero_iff_of_nonneg_ae hdiff_nn (hval_int.sub (hζB.sub hφB))]
  refine ⟨fun hae ↦ hae.mono fun ω hω ↦ ?_, fun hae ↦ hae.mono fun ω hω ↦ ?_⟩
  · have hpt_eq : B π ω * μ[ξ | m] ω - φ (B π ω) =
        (scalarFenchelConjugate (fun x ↦ (φ x : EReal)) (μ[ξ | m] ω)).toReal := by
      have h0 : (scalarFenchelConjugate (fun x ↦ (φ x : EReal)) (μ[ξ | m] ω)).toReal -
          (μ[ξ | m] ω * B π ω - φ (B π ω)) = 0 := hω
      linarith [mul_comm (B π ω) (μ[ξ | m] ω)]
    exact strictConvex_pointwise_uniqueness hstrict (hconj_ne_top ω) hpt_eq (hyStar_opt ω)
  · dsimp only [Pi.zero_apply]
    rw [hω, mul_comm, hyStar_opt ω, sub_self]

/-- Value comparison with the anticipative benchmark:
`\mathbb{E}[\phi^*(\mathbb{E}[\xi \mid \mathcal{M}])] \le \mathbb{E}[\phi^*(\xi)]`. -/
theorem nonlinearOptimalValue_le_anticipative {Ω : Type*} {m m0 : MeasurableSpace Ω}
    {μ : Measure Ω} (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    {φ : ℝ → ℝ}
    (hfin : ∀ ζ : ℝ, scalarFenchelConjugate (fun x ↦ (φ x : EReal)) ζ ≠ ⊥ ∧
      scalarFenchelConjugate (fun x ↦ (φ x : EReal)) ζ ≠ ⊤)
    {ξ : Ω → ℝ} (hξ_int : Integrable ξ μ)
    (hφ_int : Integrable
      (fun ω ↦ (scalarFenchelConjugate (fun x ↦ (φ x : EReal)) (ξ ω)).toReal) μ)
    (hφ_cond_int : Integrable
      (fun ω ↦ (scalarFenchelConjugate (fun x ↦ (φ x : EReal)) (μ[ξ | m] ω)).toReal) μ) :
    nonlinearOptimalValue μ φ (μ[ξ | m]) ≤ nonlinearOptimalValue μ φ ξ :=
  conditional_jensen_convex_value hm
    (convexOn_toReal_scalarFenchelConjugate hfin) hξ_int hφ_int hφ_cond_int

end NonlinearCosts

end Papers.arxiv_2610_24558

end
