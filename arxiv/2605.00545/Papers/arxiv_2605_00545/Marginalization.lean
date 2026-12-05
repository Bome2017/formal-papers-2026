module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junda Ying, Yuxuan Wang, Bowen Yang, Peijie
   Zhou, Lei Zhang, "Beyond Continuity: Simulation-free Reconstruction of Discrete Branching
   Dynamics from Single-cell Snapshots", arXiv:2605.00545 (v1),
   https://arxiv.org/abs/2605.00545v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Papers.arxiv_2605_00545.Defs
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Marginalization of Unbalanced Conditional Measure Paths and Conditional Gaussian Paths

Formalizes the conditional-to-marginal Fokker–Planck, score, and probability-flow drift
marginalization theory, the conditional Gaussian measure path (CGMP) closed-form generators, and
the fundamental weighted Gaussian solution of the branching Brownian motion (BBM) evolution PDE
from `arXiv:2605.00545v1` (Sections 4.2, 4.5 and Appendices A.1, A.2).

## Main declarations

- `Papers.arxiv_2605_00545.condDensity`, `Papers.arxiv_2605_00545.marginalDensity`,
  `Papers.arxiv_2605_00545.marginalDrift`, `Papers.arxiv_2605_00545.marginalGrowth`:
  mass-decoupled conditional measure path $\rho_t(\bm{x}\mid \bm{z}) = m_t(\bm{z})
  \tilde{\rho}_t(\bm{x}\mid \bm{z})$ and posterior-weighted marginal density, drift, and growth
  rate integrated against a conditioning measure $q$.
- `Papers.arxiv_2605_00545.marginal_satisfiesFokkerPlanckSourceAt`,
  `Papers.arxiv_2605_00545.scoreFunc_marginalDensity`,
  `Papers.arxiv_2605_00545.probFlowDrift_marginalDensity`, and finite-support specializations
  `marginal_satisfiesFokkerPlanckSourceAt_of_finite`, `scoreFunc_marginalDensity_of_finite`,
  `probFlowDrift_marginalDensity_of_finite`: marginalization of the Fokker–Planck equation with
  source term, score function, and probability-flow ODE drift under parametric-integral domination.
- `Papers.arxiv_2605_00545.cgmpDensity`, `Papers.arxiv_2605_00545.cgmpMeasureDensity`,
  `Papers.arxiv_2605_00545.cgmpProbFlowDrift`, `Papers.arxiv_2605_00545.cgmpGrowthRate`,
  `Papers.arxiv_2605_00545.cgmpScore`, `Papers.arxiv_2605_00545.cgmpDrift`,
  `Papers.arxiv_2605_00545.scoreFunc_cgmpMeasureDensity`,
  `Papers.arxiv_2605_00545.cgmpDensity_satisfiesContinuitySourceAt_zero`,
  `Papers.arxiv_2605_00545.cgmpMeasureDensity_satisfiesContinuitySourceAt`,
  `Papers.arxiv_2605_00545.cgmpMeasureDensity_satisfiesFokkerPlanckSourceAt`: closed-form score,
  growth rate, probability-flow drift, and Fokker–Planck generation for conditional Gaussian
  measure paths.
- `Papers.arxiv_2605_00545.bbmHeatDensity`,
  `Papers.arxiv_2605_00545.bbmHeatDensity_satisfiesBBMEvolutionAt`,
  `Papers.arxiv_2605_00545.bbmTimeInvariantGaussianDensity`,
  `Papers.arxiv_2605_00545.not_satisfiesBBMEvolutionAt_time_invariant_variance`: fundamental
  weighted heat-kernel solution $e^{rt}\mathcal{N}(\bm{x}\mid \bm{x}_0, \nu^2 t\mathrm{I})$ of the
  BBM evolution equation and disproof of the time-invariant covariance formula.

## Source correspondence

Read against `camera_ready.tex` (`arXiv:2605.00545v1`):
- Section 4.2 Eqs. `\label{conditional FPK equation with source term}`,
  `\label{marginal}` (lines 402–431): `condDensity`, `marginalDensity`, `marginalDrift`,
  `marginalGrowth`, `smul_marginalDrift_eq_integral`, `mul_marginalGrowth_eq_integral`.
- Theorem 4.1 `\label{thm:marginalization}` (lines 433–436) and Appendix A.1
  `\label{pf:marginalization}` (lines 787–821): `marginal_satisfiesFokkerPlanckSourceAt`,
  `scoreFunc_marginalDensity`, `probFlowDrift_marginalDensity`,
  `marginal_satisfiesFokkerPlanckSourceAt_of_finite`, `scoreFunc_marginalDensity_of_finite`,
  `probFlowDrift_marginalDensity_of_finite`.
- Section 4.2 Eq. `\label{CGMP}` & Proposition 4.2 `\label{prop:CGMP}` (lines 439–458) and
  Appendix A.2 `\label{pf:CGMP}` (lines 826–879): `cgmpDensity`, `cgmpMeasureDensity`,
  `cgmpDensity_eq`, `cgmpDensity_pos`, `integral_cgmpDensity`, `cgmpProbFlowDrift`,
  `cgmpGrowthRate`, `cgmpScore`, `cgmpDrift`, `scoreFunc_cgmpDensity`,
  `scoreFunc_cgmpMeasureDensity`, `cgmpDensity_satisfiesContinuitySourceAt_zero`,
  `cgmpMeasureDensity_satisfiesContinuitySourceAt`,
  `cgmpMeasureDensity_satisfiesFokkerPlanckSourceAt`, `probFlowDrift_cgmpMeasureDensity`.
- Section 4.5 line 516 & Eq. `\label{BBM eqn}` (lines 331–335, 515–516): `bbmHeatDensity`,
  `bbmHeatDensity_satisfiesBBMEvolutionAt`, `bbmTimeInvariantGaussianDensity`,
  `not_satisfiesBBMEvolutionAt_bbmTimeInvariantGaussianDensity`,
  `not_satisfiesBBMEvolutionAt_time_invariant_variance`.

## Formalization Notes

- Section 4.5 line 516 writes the weighted Gaussian solution of Eq. `\label{BBM eqn}` as
  $\rho_t(\bm{x}) = e^{rt}\mathcal{N}(\bm{x}\mid \bm{0}, \nu^2 \mathrm{I})$, omitting the factor
  $t$ in the covariance $\nu^2 t \mathrm{I}$. `bbmHeatDensity_satisfiesBBMEvolutionAt` proves that
  $e^{rt}\mathcal{N}(\bm{x}\mid \bm{x}_0, \nu^2 t \mathrm{I})$ solves `SatisfiesBBMEvolutionAt`
  for $t > 0$ and $\nu > 0$, whereas `not_satisfiesBBMEvolutionAt_time_invariant_variance` proves
  that $e^{rt}\mathcal{N}(\bm{x}\mid \bm{0}, \nu^2 \mathrm{I})$ fails `SatisfiesBBMEvolutionAt` at
  $(t, \bm{x}) = (1, \bm{0})$ for $d = 1$, $\nu = 1$, $q = 0$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_00545

open Filter InnerProductSpace Laplacian MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal Gradient MatrixOrder NNReal RealInnerProductSpace Topology

/-! ### 1. Conditional and marginal measure paths -/

section CondDefs

variable {d : ℕ} {Z : Type*}

/-- Mass-decoupled conditional measure density
$\rho_t(\bm{x}\mid \bm{z}) = m_t(\bm{z})\tilde{\rho}_t(\bm{x}\mid \bm{z})$. -/
def condDensity (m : ℝ → Z → ℝ) (ρTilde : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (z : Z) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  m t z * ρTilde t z x

/-- Definitional unfolding of `condDensity`. -/
theorem condDensity_def (m : ℝ → Z → ℝ) (ρTilde : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (z : Z) (x : EuclideanSpace ℝ (Fin d)) :
    condDensity m ρTilde t z x = m t z * ρTilde t z x :=
  rfl

end CondDefs

section MarginalDefs

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]

/-- Marginal measure density $\rho_t(\bm{x}) = \int \rho_t(\bm{x}\mid \bm{z})\,q(\mathrm{d}\bm{z})$
obtained by integrating a conditional density against a conditioning measure `q`. -/
def marginalDensity (q : Measure Z) (ρCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, ρCond t z x ∂q

/-- Definitional unfolding of `marginalDensity`. -/
theorem marginalDensity_def (q : Measure Z) (ρCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    marginalDensity q ρCond t x = ∫ z, ρCond t z x ∂q :=
  rfl

/-- Marginal drift vector field
$\bm{u}_t(\bm{x}) = \int \frac{\rho_t(\bm{x}\mid \bm{z})}{\rho_t(\bm{x})}
\bm{u}_t(\bm{x}\mid \bm{z})\,q(\mathrm{d}\bm{z})$. -/
def marginalDrift (q : Measure Z) (ρCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ)
    (uCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ z, (ρCond t z x * (marginalDensity q ρCond t x)⁻¹) • uCond t z x ∂q

/-- Definitional unfolding of `marginalDrift`. -/
theorem marginalDrift_def (q : Measure Z) (ρCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ)
    (uCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    marginalDrift q ρCond uCond t x =
      ∫ z, (ρCond t z x * (marginalDensity q ρCond t x)⁻¹) • uCond t z x ∂q :=
  rfl

/-- Ratio form of `marginalDrift` with `ρCond t z x / marginalDensity q ρCond t x`. -/
theorem marginalDrift_eq_integral_div (q : Measure Z)
    (ρCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ)
    (uCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    marginalDrift q ρCond uCond t x =
      ∫ z, (ρCond t z x / marginalDensity q ρCond t x) • uCond t z x ∂q := by
  simp_rw [marginalDrift_def, div_eq_mul_inv]

/-- Clearing the marginal density denominator in `marginalDrift`: when $\rho_t(\bm{x}) \neq 0$,
$\rho_t(\bm{x})\,\bm{u}_t(\bm{x}) = \int \rho_t(\bm{x}\mid \bm{z})\bm{u}_t(\bm{x}\mid \bm{z})\,
q(\mathrm{d}\bm{z})$. -/
theorem smul_marginalDrift_eq_integral {q : Measure Z}
    {ρCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ}
    {uCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hmarg : marginalDensity q ρCond t x ≠ 0) :
    marginalDensity q ρCond t x • marginalDrift q ρCond uCond t x =
      ∫ z, ρCond t z x • uCond t z x ∂q := by
  rw [marginalDrift_def, ← integral_smul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [smul_smul, mul_comm (marginalDensity q ρCond t x), mul_assoc, inv_mul_cancel₀ hmarg, mul_one]

/-- Marginal growth rate
$g_t(\bm{x}) = \int g_t(\bm{x}\mid \bm{z}) \frac{\rho_t(\bm{x}\mid \bm{z})}{\rho_t(\bm{x})}\,
q(\mathrm{d}\bm{z})$. -/
def marginalGrowth (q : Measure Z) (ρCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ)
    (gCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, gCond t z x * (ρCond t z x / marginalDensity q ρCond t x) ∂q

/-- Definitional unfolding of `marginalGrowth`. -/
theorem marginalGrowth_def (q : Measure Z) (ρCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ)
    (gCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    marginalGrowth q ρCond gCond t x =
      ∫ z, gCond t z x * (ρCond t z x / marginalDensity q ρCond t x) ∂q :=
  rfl

/-- Clearing the marginal density denominator in `marginalGrowth`: when $\rho_t(\bm{x}) \neq 0$,
$\rho_t(\bm{x})\,g_t(\bm{x}) = \int g_t(\bm{x}\mid \bm{z})\rho_t(\bm{x}\mid \bm{z})\,
q(\mathrm{d}\bm{z})$. -/
theorem mul_marginalGrowth_eq_integral {q : Measure Z}
    {ρCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ}
    {gCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hmarg : marginalDensity q ρCond t x ≠ 0) :
    marginalDensity q ρCond t x * marginalGrowth q ρCond gCond t x =
      ∫ z, gCond t z x * ρCond t z x ∂q := by
  rw [marginalGrowth_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  field_simp [hmarg]

/-- Right-multiplied form of `mul_marginalGrowth_eq_integral` matching the source term
$g_t(\bm{x})\rho_t(\bm{x})$. -/
theorem marginalGrowth_mul_eq_integral {q : Measure Z}
    {ρCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ}
    {gCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hmarg : marginalDensity q ρCond t x ≠ 0) :
    marginalGrowth q ρCond gCond t x * marginalDensity q ρCond t x =
      ∫ z, gCond t z x * ρCond t z x ∂q := by
  rw [mul_comm, mul_marginalGrowth_eq_integral hmarg]

end MarginalDefs

/-! ### 2. Marginalization of Fokker–Planck with source, score, and probability-flow drift -/

section MarginalizationTheorems

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]

private lemma hasGradientAt_marginalDensity {q : Measure Z}
    {ρCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {Ux : Set (EuclideanSpace ℝ (Fin d))} {Bx : Z → ℝ}
    (hUx : Ux ∈ 𝓝 x)
    (hρ_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun z ↦ ρCond t z y) q)
    (hρ_int : Integrable (fun z ↦ ρCond t z x) q)
    (hdρ_meas : AEStronglyMeasurable (fun z ↦ fderiv ℝ (fun y ↦ ρCond t z y) x) q)
    (hdρ_diff : ∀ᵐ z ∂q, ∀ y ∈ Ux, DifferentiableAt ℝ (fun w ↦ ρCond t z w) y)
    (hdρ_bound : ∀ᵐ z ∂q, ∀ y ∈ Ux, ‖fderiv ℝ (fun w ↦ ρCond t z w) y‖ ≤ Bx z)
    (hBx_int : Integrable Bx q) :
    Integrable (fun z ↦ gradient (fun y ↦ ρCond t z y) x) q ∧
      HasGradientAt (marginalDensity q ρCond t)
        (∫ z, gradient (fun y ↦ ρCond t z y) x ∂q) x := by
  have hfderiv : HasFDerivAt (marginalDensity q ρCond t)
      (∫ z, fderiv ℝ (fun y ↦ ρCond t z y) x ∂q) x :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le hUx hρ_meas hρ_int hdρ_meas hdρ_bound hBx_int
      (hdρ_diff.mono fun z hz y hy ↦ (hz y hy).hasFDerivAt)
  have hdf_int : Integrable (fun z ↦ fderiv ℝ (fun y ↦ ρCond t z y) x) q := by
    refine hBx_int.mono' hdρ_meas ?_
    filter_upwards [hdρ_bound] with z hz using hz x (mem_of_mem_nhds hUx)
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearEquiv
  have hgrad_eq : (fun z ↦ gradient (fun y ↦ ρCond t z y) x) =
      fun z ↦ L (fderiv ℝ (fun y ↦ ρCond t z y) x) := by
    funext z; simp [gradient, L]
  have hgrad_int : Integrable (fun z ↦ gradient (fun y ↦ ρCond t z y) x) q := by
    rw [hgrad_eq]
    exact L.toContinuousLinearMap.integrable_comp hdf_int
  refine ⟨hgrad_int, ?_⟩
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdual : toDual ℝ (EuclideanSpace ℝ (Fin d)) (∫ z, gradient (fun y ↦ ρCond t z y) x ∂q) =
      ∫ z, fderiv ℝ (fun y ↦ ρCond t z y) x ∂q := by
    rw [hgrad_eq, L.integral_comp_comm (fun z ↦ fderiv ℝ (fun y ↦ ρCond t z y) x)]
    exact (toDual ℝ (EuclideanSpace ℝ (Fin d))).apply_symm_apply _
  rwa [hdual]

/-- **Score Marginalization Identity**: under spatial parametric-integral domination of `ρCond t`
around `x`, if `ρCond t z x ≠ 0` for `q`-a.e. `z` and `marginalDensity q ρCond t x ≠ 0`, the
marginal score equals the posterior-weighted integral of the conditional scores. -/
theorem scoreFunc_marginalDensity {q : Measure Z}
    {ρCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {Ux : Set (EuclideanSpace ℝ (Fin d))} {Bx : Z → ℝ}
    (hUx : Ux ∈ 𝓝 x)
    (hρ_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun z ↦ ρCond t z y) q)
    (hρ_int : Integrable (fun z ↦ ρCond t z x) q)
    (hdρ_meas : AEStronglyMeasurable (fun z ↦ fderiv ℝ (fun y ↦ ρCond t z y) x) q)
    (hdρ_diff : ∀ᵐ z ∂q, ∀ y ∈ Ux, DifferentiableAt ℝ (fun w ↦ ρCond t z w) y)
    (hdρ_bound : ∀ᵐ z ∂q, ∀ y ∈ Ux, ‖fderiv ℝ (fun w ↦ ρCond t z w) y‖ ≤ Bx z)
    (hBx_int : Integrable Bx q)
    (hρ_ne : ∀ᵐ z ∂q, ρCond t z x ≠ 0)
    (hmarg_ne : marginalDensity q ρCond t x ≠ 0) :
    scoreFunc (marginalDensity q ρCond) t x =
      ∫ z, (ρCond t z x / marginalDensity q ρCond t x) •
        scoreFunc (fun s y ↦ ρCond s z y) t x ∂q := by
  obtain ⟨_, hgrad⟩ := hasGradientAt_marginalDensity hUx hρ_meas hρ_int hdρ_meas hdρ_diff
    hdρ_bound hBx_int
  rw [scoreFunc_eq_inv_smul_gradient hgrad.differentiableAt hmarg_ne, hgrad.gradient,
    ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [hdρ_diff, hρ_ne] with z hz hzne
  have hsc := smul_scoreFunc_eq_gradient (ρ := fun s y ↦ ρCond s z y)
    (hz x (mem_of_mem_nhds hUx)) hzne
  rw [← hsc, smul_smul, div_eq_mul_inv, mul_comm]

/-- **Probability-Flow Drift Marginalization Identity**: under spatial parametric-integral
domination of `ρCond t` around `x` and integrability of the conditional flux `z ↦ ρCond t z x •
uCond t z x`, the marginal probability-flow ODE drift equals the posterior-weighted integral of the
conditional probability-flow ODE drifts. -/
theorem probFlowDrift_marginalDensity {q : Measure Z} {ν : ℝ}
    {ρCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ}
    {uCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {Ux : Set (EuclideanSpace ℝ (Fin d))} {Bx : Z → ℝ}
    (hUx : Ux ∈ 𝓝 x)
    (hρ_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun z ↦ ρCond t z y) q)
    (hρ_int : Integrable (fun z ↦ ρCond t z x) q)
    (hdρ_meas : AEStronglyMeasurable (fun z ↦ fderiv ℝ (fun y ↦ ρCond t z y) x) q)
    (hdρ_diff : ∀ᵐ z ∂q, ∀ y ∈ Ux, DifferentiableAt ℝ (fun w ↦ ρCond t z w) y)
    (hdρ_bound : ∀ᵐ z ∂q, ∀ y ∈ Ux, ‖fderiv ℝ (fun w ↦ ρCond t z w) y‖ ≤ Bx z)
    (hBx_int : Integrable Bx q)
    (hJ_int : Integrable (fun z ↦ ρCond t z x • uCond t z x) q)
    (hρ_ne : ∀ᵐ z ∂q, ρCond t z x ≠ 0)
    (hmarg_ne : marginalDensity q ρCond t x ≠ 0) :
    probFlowDrift ν (marginalDensity q ρCond) (marginalDrift q ρCond uCond) t x =
      ∫ z, (ρCond t z x / marginalDensity q ρCond t x) •
        probFlowDrift ν (fun s y ↦ ρCond s z y) (fun s y ↦ uCond s z y) t x ∂q := by
  obtain ⟨hgrad_int, _⟩ := hasGradientAt_marginalDensity hUx hρ_meas hρ_int hdρ_meas hdρ_diff
    hdρ_bound hBx_int
  rw [probFlowDrift_def, marginalDrift_eq_integral_div,
    scoreFunc_marginalDensity hUx hρ_meas hρ_int hdρ_meas hdρ_diff hdρ_bound hBx_int hρ_ne
      hmarg_ne, ← integral_smul]
  have hu_int : Integrable (fun z ↦ (ρCond t z x / marginalDensity q ρCond t x) •
      uCond t z x) q := by
    have heq : (fun z ↦ (ρCond t z x / marginalDensity q ρCond t x) • uCond t z x) =
        fun z ↦ (marginalDensity q ρCond t x)⁻¹ • (ρCond t z x • uCond t z x) := by
      funext z; rw [div_eq_mul_inv, mul_comm, smul_smul]
    rw [heq]
    exact hJ_int.smul ((marginalDensity q ρCond t x)⁻¹)
  have hs_int : Integrable (fun z ↦ (ν ^ 2 / 2) • ((ρCond t z x / marginalDensity q ρCond t x) •
      scoreFunc (fun s y ↦ ρCond s z y) t x)) q := by
    refine ((hgrad_int.smul ((marginalDensity q ρCond t x)⁻¹)).smul (ν ^ 2 / 2)).congr ?_
    filter_upwards [hdρ_diff, hρ_ne] with z hz hzne
    dsimp only [Pi.smul_apply]
    have hsc := smul_scoreFunc_eq_gradient (ρ := fun s y ↦ ρCond s z y)
      (hz x (mem_of_mem_nhds hUx)) hzne
    rw [← hsc, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  rw [← integral_sub hu_int hs_int]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [probFlowDrift_def, smul_sub, smul_comm (ν ^ 2 / 2)]

/-- **Marginalization of the Fokker–Planck Equation with Source Term**: if `q`-almost every
conditional path `(ρCond · z ·, uCond · z ·, gCond · z ·)` satisfies
`SatisfiesFokkerPlanckSourceAt` at `(t, x)` under standard temporal, spatial $C^2$, and flux
parametric-integral domination and `marginalDensity q ρCond t x ≠ 0`, then `(marginalDrift,
marginalGrowth)` generates `marginalDensity` via `SatisfiesFokkerPlanckSourceAt` at `(t, x)`. -/
theorem marginal_satisfiesFokkerPlanckSourceAt {q : Measure Z} {ν : ℝ}
    {ρCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ}
    {uCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {Ut : Set ℝ} {Ux : Set (EuclideanSpace ℝ (Fin d))}
    {Bt : Z → ℝ} {Bx : ℕ → Z → ℝ} {BJ : Z → ℝ}
    (hUt : Ut ∈ 𝓝 t) (hUx_open : IsOpen Ux) (hx : x ∈ Ux)
    (hρ_t_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun z ↦ ρCond s z x) q)
    (hdt_meas : AEStronglyMeasurable (fun z ↦ deriv (fun s ↦ ρCond s z x) t) q)
    (hdt_diff : ∀ᵐ z ∂q, ∀ s ∈ Ut, DifferentiableAt ℝ (fun τ ↦ ρCond τ z x) s)
    (hdt_bound : ∀ᵐ z ∂q, ∀ s ∈ Ut, ‖deriv (fun τ ↦ ρCond τ z x) s‖ ≤ Bt z)
    (hBt_int : Integrable Bt q)
    (hρ_x_meas : ∀ y ∈ Ux, ∀ k ≤ 2,
      AEStronglyMeasurable (fun z ↦ iteratedFDeriv ℝ k (fun w ↦ ρCond t z w) y) q)
    (hρ_x_c2 : ∀ᵐ z ∂q, ContDiffOn ℝ 2 (fun w ↦ ρCond t z w) Ux)
    (hρ_x_bound : ∀ᵐ z ∂q, ∀ y ∈ Ux, ∀ k ≤ 2,
      ‖iteratedFDeriv ℝ k (fun w ↦ ρCond t z w) y‖ ≤ Bx k z)
    (hBx_int : ∀ k ≤ 2, Integrable (Bx k) q)
    (hJ_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun z ↦ ρCond t z y • uCond t z y) q)
    (hJ_int : Integrable (fun z ↦ ρCond t z x • uCond t z x) q)
    (hdJ_meas : AEStronglyMeasurable
      (fun z ↦ fderiv ℝ (fun y ↦ ρCond t z y • uCond t z y) x) q)
    (hJ_diff : ∀ᵐ z ∂q, ∀ y ∈ Ux, DifferentiableAt ℝ (fun w ↦ ρCond t z w • uCond t z w) y)
    (hdJ_bound : ∀ᵐ z ∂q, ∀ y ∈ Ux,
      ‖fderiv ℝ (fun w ↦ ρCond t z w • uCond t z w) y‖ ≤ BJ z)
    (hBJ_int : Integrable BJ q)
    (hfp : ∀ᵐ z ∂q, SatisfiesFokkerPlanckSourceAt ν (fun s y ↦ ρCond s z y)
      (fun s y ↦ uCond s z y) (fun s y ↦ gCond s z y) t x)
    (hmarg_ne : marginalDensity q ρCond t x ≠ 0) :
    SatisfiesFokkerPlanckSourceAt ν (marginalDensity q ρCond)
      (marginalDrift q ρCond uCond) (marginalGrowth q ρCond gCond) t x := by
  have hUx_nhds : Ux ∈ 𝓝 x := hUx_open.mem_nhds hx
  have hρ_int : Integrable (fun z ↦ ρCond t z x) q := by
    have hm0 := hρ_x_meas x hx 0 (by lia)
    have h0_eq : (fun z ↦ ρCond t z x) =
        fun z ↦ (iteratedFDeriv ℝ 0 (fun w ↦ ρCond t z w) x) ![] := by
      funext z; simp
    rw [h0_eq]
    let ev0 : ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ EuclideanSpace ℝ (Fin d)) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ EuclideanSpace ℝ (Fin d)) ℝ ![]
    refine ev0.integrable_comp ((hBx_int 0 (by lia)).mono' hm0 ?_)
    filter_upwards [hρ_x_bound] with z hz using hz x hx 0 (by lia)
  obtain ⟨hdt_int, hdt_hasDeriv⟩ :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le hUt hρ_t_meas hρ_int hdt_meas hdt_bound
      hBt_int (hdt_diff.mono fun z hz s hs ↦ (hz s hs).hasDerivAt)
  have htaylor_cond : ∀ᵐ z ∂q,
      HasFTaylorSeriesUpToOn (2 : ℕ) (fun w ↦ ρCond t z w)
        (fun y ↦ ftaylorSeries ℝ (fun w ↦ ρCond t z w) y) Ux := by
    filter_upwards [hρ_x_c2] with z hz
    exact (hz.ftaylorSeriesWithin hUx_open.uniqueDiffOn).congr_series fun k _ y hy ↦
      iteratedFDerivWithin_of_isOpen k hUx_open hy
  have htaylor_marg :
      HasFTaylorSeriesUpToOn (2 : ℕ) (marginalDensity q ρCond t)
        (fun y i ↦ ∫ z, iteratedFDeriv ℝ i (fun w ↦ ρCond t z w) y ∂q) Ux :=
    hasFTaylorSeriesUpToOn_integral_of_le_bound hUx_open
      (fun y hy i hi ↦ hρ_x_meas y hy i (Nat.cast_le.mp hi))
      (hρ_x_bound.mono fun z hz y hy i hi ↦ hz y hy i (Nat.cast_le.mp hi))
      (fun i hi ↦ hBx_int i (Nat.cast_le.mp hi))
      htaylor_cond
  have hcw : ContDiffWithinAt ℝ (2 : ℕ) (marginalDensity q ρCond t) Ux x := by
    rw [contDiffWithinAt_nat, insert_eq_of_mem hx]
    exact ⟨Ux, self_mem_nhdsWithin, _, htaylor_marg⟩
  have hmarg_c2 : ContDiffAt ℝ 2 (marginalDensity q ρCond t) x := hcw.contDiffAt hUx_nhds
  have hiter2_int : Integrable (fun z ↦ iteratedFDeriv ℝ 2 (fun w ↦ ρCond t z w) x) q := by
    refine (hBx_int 2 le_rfl).mono' (hρ_x_meas x hx 2 le_rfl) ?_
    filter_upwards [hρ_x_bound] with z hz using hz x hx 2 le_rfl
  have hiter2_eq : iteratedFDeriv ℝ 2 (marginalDensity q ρCond t) x =
      ∫ z, iteratedFDeriv ℝ 2 (fun w ↦ ρCond t z w) x ∂q := by
    rw [← iteratedFDerivWithin_of_isOpen 2 hUx_open hx,
      ← htaylor_marg.eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl hUx_open.uniqueDiffOn hx]
  let L₂ : (EuclideanSpace ℝ (Fin d) [×2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ∑ i, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin d)) ℝ
      ![stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d)) i,
        stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d)) i]
  have hlap_int : Integrable (fun z ↦ Δ (fun w ↦ ρCond t z w) x) q := by
    have heq : (fun z ↦ Δ (fun w ↦ ρCond t z w) x) =
        fun z ↦ L₂ (iteratedFDeriv ℝ 2 (fun w ↦ ρCond t z w) x) := by
      funext z; exact TauCeti.laplacian_eq_traceL_iteratedFDeriv _ x
    rw [heq]
    exact L₂.integrable_comp hiter2_int
  have hlap_eq : Δ (marginalDensity q ρCond t) x = ∫ z, Δ (fun w ↦ ρCond t z w) x ∂q := by
    rw [TauCeti.laplacian_eq_traceL_iteratedFDeriv, hiter2_eq]
    change L₂ (∫ z, iteratedFDeriv ℝ 2 (fun w ↦ ρCond t z w) x ∂q) = _
    rw [← L₂.integral_comp_comm hiter2_int]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    exact (TauCeti.laplacian_eq_traceL_iteratedFDeriv _ x).symm
  have hJ_fderiv : HasFDerivAt (fun y ↦ ∫ z, ρCond t z y • uCond t z y ∂q)
      (∫ z, fderiv ℝ (fun w ↦ ρCond t z w • uCond t z w) x ∂q) x :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le hUx_nhds hJ_meas hJ_int hdJ_meas hdJ_bound
      hBJ_int (hJ_diff.mono fun z hz y hy ↦ (hz y hy).hasFDerivAt)
  have hdJ_int : Integrable (fun z ↦ fderiv ℝ (fun w ↦ ρCond t z w • uCond t z w) x) q := by
    refine hBJ_int.mono' hdJ_meas ?_
    filter_upwards [hdJ_bound] with z hz using hz x hx
  have hdiv_int :
      Integrable (fun z ↦ vecDivergence (fun w ↦ ρCond t z w • uCond t z w) x) q :=
    (TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin d))).integrable_comp hdJ_int
  have hmarg_ne_loc : ∀ᶠ y in 𝓝 x, marginalDensity q ρCond t y ≠ 0 :=
    hmarg_c2.continuousAt.eventually_ne hmarg_ne
  have hflux_loc :
      (fun y ↦ marginalDensity q ρCond t y • marginalDrift q ρCond uCond t y) =ᶠ[𝓝 x]
        fun y ↦ ∫ z, ρCond t z y • uCond t z y ∂q :=
    hmarg_ne_loc.mono fun y hy ↦ smul_marginalDrift_eq_integral hy
  have hdiv_eq :
      vecDivergence (fun y ↦ marginalDensity q ρCond t y • marginalDrift q ρCond uCond t y) x =
        ∫ z, vecDivergence (fun w ↦ ρCond t z w • uCond t z w) x ∂q := by
    rw [vecDivergence_congr_eventuallyEq hflux_loc, vecDivergence_def, hJ_fderiv.fderiv,
      ← (TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin d))).integral_comp_comm hdJ_int]
    rfl
  have hdrift_diff : DifferentiableAt ℝ (marginalDrift q ρCond uCond t) x := by
    have heq : marginalDrift q ρCond uCond t =ᶠ[𝓝 x]
        fun y ↦ (marginalDensity q ρCond t y)⁻¹ • ∫ z, ρCond t z y • uCond t z y ∂q := by
      filter_upwards [hmarg_ne_loc] with y hy
      rw [← smul_marginalDrift_eq_integral hy, smul_smul, inv_mul_cancel₀ hy, one_smul]
    exact (((hmarg_c2.differentiableAt two_ne_zero).inv hmarg_ne).smul
      hJ_fderiv.differentiableAt).congr_of_eventuallyEq heq
  refine ⟨hdt_hasDeriv.differentiableAt, hmarg_c2, hdrift_diff, ?_⟩
  have hg_ae : (fun z ↦ gCond t z x * ρCond t z x) =ᵐ[q]
      fun z ↦ deriv (fun s ↦ ρCond s z x) t +
        vecDivergence (fun w ↦ ρCond t z w • uCond t z w) x -
        (ν ^ 2 / 2) * Δ (fun w ↦ ρCond t z w) x := by
    filter_upwards [hfp] with z hz
    linarith [hz.pde_eq]
  have hg_int : Integrable (fun z ↦ gCond t z x * ρCond t z x) q :=
    ((hdt_int.add hdiv_int).sub (hlap_int.const_mul (ν ^ 2 / 2))).congr hg_ae.symm
  have hpde_int :
      (∫ z, (deriv (fun s ↦ ρCond s z x) t +
          vecDivergence (fun w ↦ ρCond t z w • uCond t z w) x) ∂q) =
        ∫ z, ((ν ^ 2 / 2) * Δ (fun w ↦ ρCond t z w) x + gCond t z x * ρCond t z x) ∂q :=
    integral_congr_ae (hfp.mono fun z hz ↦ hz.pde_eq)
  rw [integral_add hdt_int hdiv_int,
    integral_add (hlap_int.const_mul (ν ^ 2 / 2)) hg_int, integral_const_mul] at hpde_int
  have hdt_eq : deriv (fun s ↦ marginalDensity q ρCond s x) t =
      ∫ z, deriv (fun s ↦ ρCond s z x) t ∂q := hdt_hasDeriv.deriv
  rw [hdt_eq, hdiv_eq, hlap_eq, marginalGrowth_mul_eq_integral hmarg_ne]
  exact hpde_int

/-- Finite-support specialization of `scoreFunc_marginalDensity` for a finite discrete conditioning
space `Z`, requiring only pointwise spatial differentiability and nonvanishing densities. -/
theorem scoreFunc_marginalDensity_of_finite [Finite Z] [MeasurableSingletonClass Z]
    (q : Measure Z) [IsFiniteMeasure q]
    {ρCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hdρ : ∀ z, DifferentiableAt ℝ (fun y ↦ ρCond t z y) x)
    (hρ_ne : ∀ z, ρCond t z x ≠ 0)
    (hmarg_ne : marginalDensity q ρCond t x ≠ 0) :
    scoreFunc (marginalDensity q ρCond) t x =
      ∫ z, (ρCond t z x / marginalDensity q ρCond t x) •
        scoreFunc (fun s y ↦ ρCond s z y) t x ∂q := by
  cases nonempty_fintype Z
  have hmarg_sum : marginalDensity q ρCond t =
      fun y ↦ ∑ z : Z, q.real {z} * ρCond t z y := by
    funext y
    rw [marginalDensity_def, integral_fintype Integrable.of_finite]
    simp_rw [smul_eq_mul]
  have hfderiv : HasFDerivAt (marginalDensity q ρCond t)
      (∑ z : Z, q.real {z} • fderiv ℝ (fun y ↦ ρCond t z y) x) x := by
    rw [hmarg_sum]
    simpa using HasFDerivAt.fun_sum fun z _ ↦ (hdρ z).hasFDerivAt.const_mul (q.real {z})
  have hgrad : gradient (marginalDensity q ρCond t) x =
      ∑ z : Z, q.real {z} • gradient (fun y ↦ ρCond t z y) x := by
    simp only [gradient, hfderiv.fderiv, map_sum, map_smul]
  rw [scoreFunc_eq_inv_smul_gradient hfderiv.differentiableAt hmarg_ne, hgrad,
    integral_fintype Integrable.of_finite, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hsc := smul_scoreFunc_eq_gradient (ρ := fun s y ↦ ρCond s z y) (hdρ z) (hρ_ne z)
  rw [← hsc, smul_smul, smul_smul, smul_smul]
  congr 1
  ring

/-- Finite-support specialization of `probFlowDrift_marginalDensity` for a finite discrete
conditioning space `Z`. -/
theorem probFlowDrift_marginalDensity_of_finite [Finite Z] [MeasurableSingletonClass Z]
    (q : Measure Z) [IsFiniteMeasure q] {ν : ℝ}
    {ρCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ}
    {uCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hdρ : ∀ z, DifferentiableAt ℝ (fun y ↦ ρCond t z y) x)
    (hρ_ne : ∀ z, ρCond t z x ≠ 0)
    (hmarg_ne : marginalDensity q ρCond t x ≠ 0) :
    probFlowDrift ν (marginalDensity q ρCond) (marginalDrift q ρCond uCond) t x =
      ∫ z, (ρCond t z x / marginalDensity q ρCond t x) •
        probFlowDrift ν (fun s y ↦ ρCond s z y) (fun s y ↦ uCond s z y) t x ∂q := by
  cases nonempty_fintype Z
  rw [probFlowDrift_def, marginalDrift_eq_integral_div,
    scoreFunc_marginalDensity_of_finite q hdρ hρ_ne hmarg_ne, ← integral_smul,
    ← integral_sub Integrable.of_finite Integrable.of_finite]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [probFlowDrift_def, smul_sub, smul_comm (ν ^ 2 / 2)]

/-- Finite-support specialization of `marginal_satisfiesFokkerPlanckSourceAt` for a finite discrete
conditioning space `Z`: pointwise `SatisfiesFokkerPlanckSourceAt` for each `z : Z` directly implies
`SatisfiesFokkerPlanckSourceAt` for `(marginalDensity, marginalDrift, marginalGrowth)` with no
auxiliary uniform domination bounds. -/
theorem marginal_satisfiesFokkerPlanckSourceAt_of_finite [Finite Z] [MeasurableSingletonClass Z]
    (q : Measure Z) [IsFiniteMeasure q] {ν : ℝ}
    {ρCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ}
    {uCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hfp : ∀ z, SatisfiesFokkerPlanckSourceAt ν (fun s y ↦ ρCond s z y)
      (fun s y ↦ uCond s z y) (fun s y ↦ gCond s z y) t x)
    (hmarg_ne : marginalDensity q ρCond t x ≠ 0) :
    SatisfiesFokkerPlanckSourceAt ν (marginalDensity q ρCond)
      (marginalDrift q ρCond uCond) (marginalGrowth q ρCond gCond) t x := by
  cases nonempty_fintype Z
  have hmarg_t : (fun s ↦ marginalDensity q ρCond s x) =
      fun s ↦ ∑ z : Z, q.real {z} * ρCond s z x := by
    funext s
    rw [marginalDensity_def, integral_fintype Integrable.of_finite]
    simp_rw [smul_eq_mul]
  have hmarg_x : marginalDensity q ρCond t =
      fun y ↦ ∑ z : Z, q.real {z} * ρCond t z y := by
    funext y
    rw [marginalDensity_def, integral_fintype Integrable.of_finite]
    simp_rw [smul_eq_mul]
  have hdt : HasDerivAt (fun s ↦ marginalDensity q ρCond s x)
      (∑ z : Z, q.real {z} * deriv (fun s ↦ ρCond s z x) t) t := by
    rw [hmarg_t]
    exact HasDerivAt.fun_sum fun z _ ↦ ((hfp z).diff_time.hasDerivAt).const_mul (q.real {z})
  have hc2 : ContDiffAt ℝ 2 (marginalDensity q ρCond t) x := by
    rw [hmarg_x]
    exact ContDiffAt.sum fun z _ ↦ contDiffAt_const.mul (hfp z).contDiff_space
  have hmarg_ne_loc : ∀ᶠ y in 𝓝 x, marginalDensity q ρCond t y ≠ 0 :=
    hc2.continuousAt.eventually_ne hmarg_ne
  have hflux_sum : (fun y ↦ ∫ z, ρCond t z y • uCond t z y ∂q) =
      fun y ↦ ∑ z : Z, q.real {z} • (ρCond t z y • uCond t z y) := by
    funext y
    exact integral_fintype Integrable.of_finite
  have hJ_fderiv : HasFDerivAt (fun y ↦ ∫ z, ρCond t z y • uCond t z y ∂q)
      (∑ z : Z, q.real {z} • fderiv ℝ (fun y ↦ ρCond t z y • uCond t z y) x) x := by
    rw [hflux_sum]
    exact HasFDerivAt.fun_sum fun z _ ↦
      ((((hfp z).contDiff_space.differentiableAt two_ne_zero).smul
        (hfp z).diff_drift).hasFDerivAt).const_smul (q.real {z})
  have hdrift_diff : DifferentiableAt ℝ (marginalDrift q ρCond uCond t) x := by
    have heq : marginalDrift q ρCond uCond t =ᶠ[𝓝 x]
        fun y ↦ (marginalDensity q ρCond t y)⁻¹ • ∫ z, ρCond t z y • uCond t z y ∂q := by
      filter_upwards [hmarg_ne_loc] with y hy
      rw [← smul_marginalDrift_eq_integral hy, smul_smul, inv_mul_cancel₀ hy, one_smul]
    exact (((hc2.differentiableAt two_ne_zero).inv hmarg_ne).smul
      hJ_fderiv.differentiableAt).congr_of_eventuallyEq heq
  refine ⟨hdt.differentiableAt, hc2, hdrift_diff, ?_⟩
  have hflux_loc :
      (fun y ↦ marginalDensity q ρCond t y • marginalDrift q ρCond uCond t y) =ᶠ[𝓝 x]
        fun y ↦ ∫ z, ρCond t z y • uCond t z y ∂q :=
    hmarg_ne_loc.mono fun y hy ↦ smul_marginalDrift_eq_integral hy
  have hdiv_eq :
      vecDivergence (fun y ↦ marginalDensity q ρCond t y • marginalDrift q ρCond uCond t y) x =
        ∑ z : Z, q.real {z} * vecDivergence (fun y ↦ ρCond t z y • uCond t z y) x := by
    rw [vecDivergence_congr_eventuallyEq hflux_loc, vecDivergence_def, hJ_fderiv.fderiv, map_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [map_smul, smul_eq_mul, vecDivergence_def]
  have hlap_eq : Δ (marginalDensity q ρCond t) x =
      ∑ z : Z, q.real {z} * Δ (fun y ↦ ρCond t z y) x := by
    rw [hmarg_x]
    have hiter : fderiv ℝ (fderiv ℝ (fun y ↦ ∑ z : Z, q.real {z} * ρCond t z y)) x =
        ∑ z : Z, q.real {z} • fderiv ℝ (fderiv ℝ (fun y ↦ ρCond t z y)) x := by
      have h1 : fderiv ℝ (fun y ↦ ∑ z : Z, q.real {z} * ρCond t z y) =ᶠ[𝓝 x]
          fun y ↦ ∑ z : Z, q.real {z} • fderiv ℝ (fun w ↦ ρCond t z w) y := by
        have hloc : ∀ z : Z, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun w ↦ ρCond t z w) y := fun z ↦
          ((hfp z).contDiff_space.eventually (by simp)).mono fun y hy ↦
            hy.differentiableAt two_ne_zero
        filter_upwards [Filter.eventually_all.mpr hloc] with y hy
        simpa using (HasFDerivAt.fun_sum fun z _ ↦ (hy z).hasFDerivAt.const_mul (q.real {z})).fderiv
      rw [h1.fderiv_eq]
      exact (HasFDerivAt.fun_sum fun z _ ↦
        ((((hfp z).contDiff_space.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
          |>.differentiableAt one_ne_zero).hasFDerivAt).const_smul (q.real {z})).fderiv
    rw [TauCeti.laplacian_eq_traceL, hiter, map_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [map_smul, smul_eq_mul, ← TauCeti.laplacian_eq_traceL]
  rw [hdt.deriv, hdiv_eq, hlap_eq, marginalGrowth_mul_eq_integral hmarg_ne,
    integral_fintype Integrable.of_finite]
  simp_rw [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hpz := congrArg (q.real {z} * ·) (hfp z).pde_eq
  linarith

end MarginalizationTheorems

/-! ### 3. Conditional Gaussian measure path (CGMP) -/

section CGMP

variable {d : ℕ} {Z : Type*}

/-- Isotropic conditional Gaussian probability density
$\tilde{\rho}_t(\bm{x}\mid \bm{z}) = \mathcal{N}(\bm{x}\mid \bm{\eta}_t(\bm{z}),
\sigma_t(\bm{z})^2 \mathrm{I})$ on `EuclideanSpace ℝ (Fin d)`. -/
def cgmpDensity (η : ℝ → Z → EuclideanSpace ℝ (Fin d)) (σ : ℝ → Z → ℝ)
    (t : ℝ) (z : Z) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal (η t z)
    ((σ t z) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) x

/-- Definitional unfolding of `cgmpDensity`. -/
theorem cgmpDensity_def (η : ℝ → Z → EuclideanSpace ℝ (Fin d)) (σ : ℝ → Z → ℝ)
    (t : ℝ) (z : Z) (x : EuclideanSpace ℝ (Fin d)) :
    cgmpDensity η σ t z x =
      TauCeti.Probability.multivariateGaussianPDFReal (η t z)
        ((σ t z) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) x :=
  rfl

/-- Mass-weighted conditional Gaussian measure density
$\rho_t(\bm{x}\mid \bm{z}) = m_t(\bm{z})\,\mathcal{N}(\bm{x}\mid \bm{\eta}_t(\bm{z}),
\sigma_t(\bm{z})^2 \mathrm{I})$. -/
def cgmpMeasureDensity (m : ℝ → Z → ℝ) (η : ℝ → Z → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → Z → ℝ) : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ :=
  condDensity m (cgmpDensity η σ)

/-- Definitional unfolding of `cgmpMeasureDensity`. -/
theorem cgmpMeasureDensity_def (m : ℝ → Z → ℝ) (η : ℝ → Z → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → Z → ℝ) (t : ℝ) (z : Z) (x : EuclideanSpace ℝ (Fin d)) :
    cgmpMeasureDensity m η σ t z x = m t z * cgmpDensity η σ t z x :=
  rfl

private lemma smul_one_eq_diagonal (c : ℝ) :
    c • (1 : Matrix (Fin d) (Fin d) ℝ) = Matrix.diagonal fun _ : Fin d ↦ c := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

private lemma posDef_smul_one {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  rw [smul_one_eq_diagonal]
  exact Matrix.PosDef.diagonal fun _ ↦ hc

private lemma inv_smul_one {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- Explicit closed-form Gaussian formula for `cgmpDensity` when `0 < σ t z`:
$(2\pi)^{-d/2}\sigma_t(\bm{z})^{-d}\exp\!\big(-\|\bm{x}-\bm{\eta}_t(\bm{z})\|^2 /
(2\sigma_t(\bm{z})^2)\big)$. -/
theorem cgmpDensity_eq {η : ℝ → Z → EuclideanSpace ℝ (Fin d)} {σ : ℝ → Z → ℝ}
    {t : ℝ} {z : Z} (hσ : 0 < σ t z) (x : EuclideanSpace ℝ (Fin d)) :
    cgmpDensity η σ t z x =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * (σ t z) ^ (-(d : ℝ)) *
        Real.exp (-‖x - η t z‖ ^ 2 / (2 * (σ t z) ^ 2)) := by
  have hσ2 : (σ t z) ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  rw [cgmpDensity_def, congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def _ _) x,
    Fintype.card_fin]
  have hdet : (((σ t z) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).det) ^ (-(1 : ℝ) / 2) =
      (σ t z) ^ (-(d : ℝ)) := by
    rw [smul_one_eq_diagonal, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    have hpow : (((σ t z) ^ 2) ^ d : ℝ) = (σ t z) ^ ((2 : ℝ) * (d : ℝ)) := by
      rw [← Real.rpow_natCast ((σ t z) ^ 2) d, ← Real.rpow_natCast (σ t z) 2,
        ← Real.rpow_mul hσ.le]
      norm_cast
    rw [hpow, ← Real.rpow_mul hσ.le]
    congr 1
    ring
  have hquad : -⟪x - η t z,
      ((σ t z) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹.toEuclideanLin (x - η t z)⟫_ℝ / 2 =
        -‖x - η t z‖ ^ 2 / (2 * (σ t z) ^ 2) := by
    rw [inv_smul_one hσ2, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      ContinuousLinearMap.coe_coe, map_smul, map_one, smul_apply, one_apply_eq_self,
      inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  rw [hdet, hquad]

/-- Strict positivity of `cgmpDensity` when `0 < σ t z`. -/
theorem cgmpDensity_pos {η : ℝ → Z → EuclideanSpace ℝ (Fin d)} {σ : ℝ → Z → ℝ}
    {t : ℝ} {z : Z} (hσ : 0 < σ t z) (x : EuclideanSpace ℝ (Fin d)) :
    0 < cgmpDensity η σ t z x := by
  rw [cgmpDensity_eq hσ]
  positivity

/-- Lebesgue integrability of `cgmpDensity η σ t z` on `EuclideanSpace ℝ (Fin d)` when
`0 < σ t z`. -/
theorem integrable_cgmpDensity {η : ℝ → Z → EuclideanSpace ℝ (Fin d)} {σ : ℝ → Z → ℝ}
    {t : ℝ} {z : Z} (hσ : 0 < σ t z) :
    Integrable (cgmpDensity η σ t z) volume := by
  set S : Matrix (Fin d) (Fin d) ℝ := (σ t z) ^ 2 • 1
  have hlaw := TauCeti.Probability.multivariateGaussian_eq_withDensity
    (posDef_smul_one (sq_pos_of_pos hσ)) (η t z)
  have huniv :
      (volume.withDensity (TauCeti.Probability.multivariateGaussianPDF (η t z) S)) Set.univ = 1 :=
    hlaw ▸ measure_univ
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at huniv
  have hmeas := TauCeti.Probability.measurable_multivariateGaussianPDFReal (η t z) S
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x ↦ (cgmpDensity_pos hσ x).le)]
  have hpdf : (fun a ↦ ENNReal.ofReal (cgmpDensity η σ t z a)) =
      TauCeti.Probability.multivariateGaussianPDF (η t z) S :=
    (TauCeti.Probability.multivariateGaussianPDF_def (η t z) S).symm
  rw [hpdf, huniv]
  exact ENNReal.one_lt_top

/-- Unit normalization $\int_{\mathbb{R}^d} \tilde{\rho}_t(\bm{x}\mid \bm{z})\,\mathrm{d}\bm{x} = 1$
of `cgmpDensity` when `0 < σ t z`. -/
theorem integral_cgmpDensity {η : ℝ → Z → EuclideanSpace ℝ (Fin d)} {σ : ℝ → Z → ℝ}
    {t : ℝ} {z : Z} (hσ : 0 < σ t z) :
    (∫ x, cgmpDensity η σ t z x) = 1 := by
  set S : Matrix (Fin d) (Fin d) ℝ := (σ t z) ^ 2 • 1
  have hlaw := TauCeti.Probability.multivariateGaussian_eq_withDensity
    (posDef_smul_one (sq_pos_of_pos hσ)) (η t z)
  have huniv :
      (volume.withDensity (TauCeti.Probability.multivariateGaussianPDF (η t z) S)) Set.univ = 1 :=
    hlaw ▸ measure_univ
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at huniv
  have hmeas := TauCeti.Probability.measurable_multivariateGaussianPDFReal (η t z) S
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x ↦ (cgmpDensity_pos hσ x).le)
    hmeas.aestronglyMeasurable]
  have hpdf : (fun a ↦ ENNReal.ofReal (cgmpDensity η σ t z a)) =
      TauCeti.Probability.multivariateGaussianPDF (η t z) S :=
    (TauCeti.Probability.multivariateGaussianPDF_def (η t z) S).symm
  rw [hpdf, huniv, ENNReal.toReal_one]

/-- Spatial smoothness ($C^\infty$) of `cgmpDensity` when `0 < σ t z`. -/
theorem contDiff_cgmpDensity {η : ℝ → Z → EuclideanSpace ℝ (Fin d)} {σ : ℝ → Z → ℝ}
    {t : ℝ} {z : Z} (hσ : 0 < σ t z) :
    ContDiff ℝ ∞ (cgmpDensity η σ t z) := by
  have heq : cgmpDensity η σ t z = fun x ↦
      ((2 * Real.pi) ^ (-(d : ℝ) / 2) * (σ t z) ^ (-(d : ℝ))) *
        Real.exp (-‖x - η t z‖ ^ 2 / (2 * (σ t z) ^ 2)) :=
    funext (cgmpDensity_eq hσ)
  rw [heq]
  exact contDiff_const.mul (Real.contDiff_exp.comp
    ((((contDiff_id.sub contDiff_const).norm_sq ℝ).neg).div_const _))

/-- Conditional probability-flow ODE drift of a CGMP:
$\bm{u}^{\circ}_t(\bm{x}\mid \bm{z}) = \frac{\sigma_t'(\bm{z})}{\sigma_t(\bm{z})}
(\bm{x} - \bm{\eta}_t(\bm{z})) + \bm{\eta}_t'(\bm{z})$. -/
def cgmpProbFlowDrift (η : ℝ → Z → EuclideanSpace ℝ (Fin d)) (σ : ℝ → Z → ℝ)
    (t : ℝ) (z : Z) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (deriv (fun s ↦ σ s z) t / σ t z) • (x - η t z) + deriv (fun s ↦ η s z) t

/-- Definitional unfolding of `cgmpProbFlowDrift`. -/
theorem cgmpProbFlowDrift_def (η : ℝ → Z → EuclideanSpace ℝ (Fin d)) (σ : ℝ → Z → ℝ)
    (t : ℝ) (z : Z) (x : EuclideanSpace ℝ (Fin d)) :
    cgmpProbFlowDrift η σ t z x =
      (deriv (fun s ↦ σ s z) t / σ t z) • (x - η t z) + deriv (fun s ↦ η s z) t :=
  rfl

/-- Conditional instantaneous log-mass growth rate of a CGMP:
$g_t(\bm{x}\mid \bm{z}) = \partial_t \ln m_t(\bm{z})$. -/
def cgmpGrowthRate (m : ℝ → Z → ℝ) (t : ℝ) (z : Z) (_x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun s ↦ Real.log (m s z)) t

/-- Definitional unfolding of `cgmpGrowthRate`. -/
theorem cgmpGrowthRate_def (m : ℝ → Z → ℝ) (t : ℝ) (z : Z) (x : EuclideanSpace ℝ (Fin d)) :
    cgmpGrowthRate m t z x = deriv (fun s ↦ Real.log (m s z)) t :=
  rfl

/-- Conditional score of a CGMP:
$\bm{s}_t(\bm{x}\mid \bm{z}) = -\frac{\bm{x} - \bm{\eta}_t(\bm{z})}{\sigma_t(\bm{z})^2}$. -/
def cgmpScore (η : ℝ → Z → EuclideanSpace ℝ (Fin d)) (σ : ℝ → Z → ℝ)
    (t : ℝ) (z : Z) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -((σ t z) ^ 2)⁻¹ • (x - η t z)

/-- Definitional unfolding of `cgmpScore`. -/
theorem cgmpScore_def (η : ℝ → Z → EuclideanSpace ℝ (Fin d)) (σ : ℝ → Z → ℝ)
    (t : ℝ) (z : Z) (x : EuclideanSpace ℝ (Fin d)) :
    cgmpScore η σ t z x = -((σ t z) ^ 2)⁻¹ • (x - η t z) :=
  rfl

/-- Conditional Fokker–Planck SDE drift of a CGMP:
$\bm{u}_t(\bm{x}\mid \bm{z}) = \bm{u}^{\circ}_t(\bm{x}\mid \bm{z}) +
\frac{\nu^2}{2}\bm{s}_t(\bm{x}\mid \bm{z})$. -/
def cgmpDrift (ν : ℝ) (η : ℝ → Z → EuclideanSpace ℝ (Fin d)) (σ : ℝ → Z → ℝ)
    (t : ℝ) (z : Z) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  cgmpProbFlowDrift η σ t z x + (ν ^ 2 / 2) • cgmpScore η σ t z x

/-- Definitional unfolding of `cgmpDrift`. -/
theorem cgmpDrift_def (ν : ℝ) (η : ℝ → Z → EuclideanSpace ℝ (Fin d)) (σ : ℝ → Z → ℝ)
    (t : ℝ) (z : Z) (x : EuclideanSpace ℝ (Fin d)) :
    cgmpDrift ν η σ t z x = cgmpProbFlowDrift η σ t z x + (ν ^ 2 / 2) • cgmpScore η σ t z x :=
  rfl

private lemma hasGradientAt_quad_cgmp (η₀ : EuclideanSpace ℝ (Fin d)) {σ₀ : ℝ}
    (hσ : σ₀ ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y ↦ -‖y - η₀‖ ^ 2 / (2 * σ₀ ^ 2)) (-(σ₀ ^ 2)⁻¹ • (x - η₀)) x := by
  have hnorm := (hasStrictFDerivAt_norm_sq (x - η₀)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const η₀)
  have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ -‖y - η₀‖ ^ 2 / (2 * σ₀ ^ 2)) =
      fun y ↦ (-(2 * σ₀ ^ 2)⁻¹) * (((fun z ↦ ‖z‖ ^ 2) ∘ fun y ↦ id y - η₀) y) := by
    funext y
    simp only [Function.comp_apply, id_eq]
    ring
  have hclm : toDual ℝ (EuclideanSpace ℝ (Fin d)) (-(σ₀ ^ 2)⁻¹ • (x - η₀)) =
      (-(2 * σ₀ ^ 2)⁻¹) • (((2 : ℕ) • innerSL ℝ (x - η₀)).comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) := by
    ext v
    simp only [map_smul, toDual_apply_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, nsmul_eq_mul, Nat.cast_ofNat,
      innerSL_apply_apply, smul_eq_mul]
    field_simp [hσ]
  rw [heq, hasGradientAt_iff_hasFDerivAt, hclm]
  exact hnorm.const_mul (-(2 * σ₀ ^ 2)⁻¹)

/-- Closed-form score of the normalized Gaussian path `cgmpDensity`: when `0 < σ t z`,
`scoreFunc (fun s y ↦ cgmpDensity η σ s z y) t x = cgmpScore η σ t z x`. -/
theorem scoreFunc_cgmpDensity {η : ℝ → Z → EuclideanSpace ℝ (Fin d)} {σ : ℝ → Z → ℝ}
    {t : ℝ} {z : Z} (hσ : 0 < σ t z) (x : EuclideanSpace ℝ (Fin d)) :
    scoreFunc (fun s y ↦ cgmpDensity η σ s z y) t x = cgmpScore η σ t z x := by
  rw [scoreFunc_def, cgmpScore_def]
  set C : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * (σ t z) ^ (-(d : ℝ))
  have hC : 0 < C := by positivity
  have hlog : (fun y ↦ Real.log (cgmpDensity η σ t z y)) =
      fun y ↦ Real.log C + (-‖y - η t z‖ ^ 2 / (2 * (σ t z) ^ 2)) := by
    funext y
    rw [cgmpDensity_eq hσ, Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hcg : HasGradientAt (fun y ↦ Real.log C + (-‖y - η t z‖ ^ 2 / (2 * (σ t z) ^ 2)))
      (-((σ t z) ^ 2)⁻¹ • (x - η t z)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (hasGradientAt_quad_cgmp (η t z) hσ.ne' x).hasFDerivAt.const_add (Real.log C)
  rw [hlog, hcg.gradient]

/-- Closed-form score of the mass-weighted CGMP `cgmpMeasureDensity`: because $m_t(\bm{z}) > 0$ is
spatially constant, its score coincides with `cgmpScore η σ t z x`. -/
theorem scoreFunc_cgmpMeasureDensity {m : ℝ → Z → ℝ}
    {η : ℝ → Z → EuclideanSpace ℝ (Fin d)} {σ : ℝ → Z → ℝ}
    {t : ℝ} {z : Z} (hm : 0 < m t z) (hσ : 0 < σ t z) (x : EuclideanSpace ℝ (Fin d)) :
    scoreFunc (fun s y ↦ cgmpMeasureDensity m η σ s z y) t x = cgmpScore η σ t z x := by
  rw [scoreFunc_def]
  have hlog : (fun y ↦ Real.log (cgmpMeasureDensity m η σ t z y)) =
      fun y ↦ Real.log (m t z) + Real.log (cgmpDensity η σ t z y) := by
    funext y
    rw [cgmpMeasureDensity_def, Real.log_mul hm.ne' (cgmpDensity_pos hσ y).ne']
  have hdiff : DifferentiableAt ℝ (fun y ↦ Real.log (cgmpDensity η σ t z y)) x :=
    ((contDiff_cgmpDensity hσ).contDiffAt.differentiableAt (by simp)).log
      (cgmpDensity_pos hσ x).ne'
  have hcg : HasGradientAt (fun y ↦ Real.log (m t z) + Real.log (cgmpDensity η σ t z y))
      (gradient (fun y ↦ Real.log (cgmpDensity η σ t z y)) x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact hdiff.hasGradientAt.hasFDerivAt.const_add (Real.log (m t z))
  rw [hlog, hcg.gradient, ← scoreFunc_def (fun s y ↦ cgmpDensity η σ s z y) t x,
    scoreFunc_cgmpDensity hσ]

/-- The normalized conditional Gaussian density `cgmpDensity` satisfies the source-free continuity
equation $\partial_t \tilde{\rho}_t + \nabla \cdot (\tilde{\rho}_t \bm{u}^{\circ}_t) = 0$ with
velocity `cgmpProbFlowDrift`. -/
theorem cgmpDensity_satisfiesContinuitySourceAt_zero
    {η : ℝ → Z → EuclideanSpace ℝ (Fin d)} {σ : ℝ → Z → ℝ}
    {t : ℝ} {z : Z} (hσ : 0 < σ t z)
    (hσ_diff : DifferentiableAt ℝ (fun s ↦ σ s z) t)
    (hη_diff : DifferentiableAt ℝ (fun s ↦ η s z) t)
    (x : EuclideanSpace ℝ (Fin d)) :
    SatisfiesContinuitySourceAt (fun s y ↦ cgmpDensity η σ s z y)
      (fun s y ↦ cgmpProbFlowDrift η σ s z y) 0 t x := by
  have hσ_loc : ∀ᶠ s in 𝓝 t, 0 < σ s z := hσ_diff.continuousAt.eventually (lt_mem_nhds hσ)
  have heq_t : (fun s ↦ cgmpDensity η σ s z x) =ᶠ[𝓝 t] fun s ↦
      (2 * Real.pi) ^ (-(d : ℝ) / 2) *
        ((σ s z) ^ (-(d : ℝ)) * Real.exp (-‖x - η s z‖ ^ 2 / (2 * (σ s z) ^ 2))) := by
    filter_upwards [hσ_loc] with s hs
    rw [cgmpDensity_eq hs, mul_assoc]
  set σ' : ℝ := deriv (fun s ↦ σ s z) t
  set η' : EuclideanSpace ℝ (Fin d) := deriv (fun s ↦ η s z) t
  have hd_pow : HasDerivAt (fun s ↦ (σ s z) ^ (-(d : ℝ)))
      (σ' * (-(d : ℝ)) * (σ t z) ^ (-(d : ℝ) - 1)) t :=
    hσ_diff.hasDerivAt.rpow_const (Or.inl hσ.ne')
  have hd_neg_norm : HasDerivAt (fun s ↦ -‖x - η s z‖ ^ 2) (2 * ⟪x - η t z, η'⟫_ℝ) t := by
    have hsub0 : HasDerivAt (fun s ↦ x - η s z) (0 - η') t :=
      HasDerivAt.sub (hasDerivAt_const t x) hη_diff.hasDerivAt
    rw [zero_sub] at hsub0
    have hinn : (fun s ↦ -‖x - η s z‖ ^ 2) = fun s ↦ -⟪x - η s z, x - η s z⟫_ℝ := by
      funext s; rw [real_inner_self_eq_norm_sq]
    rw [hinn]
    convert (hsub0.inner ℝ hsub0).neg using 1
    rw [inner_neg_left, inner_neg_right, real_inner_comm η']
    ring
  have hd_denom : HasDerivAt (fun s ↦ 2 * (σ s z) ^ 2) (4 * σ t z * σ') t := by
    convert (hσ_diff.hasDerivAt.pow 2).const_mul 2 using 1
    ring
  set q' : ℝ := ((2 * ⟪x - η t z, η'⟫_ℝ) * (2 * (σ t z) ^ 2) -
    (-‖x - η t z‖ ^ 2) * (4 * σ t z * σ')) / (2 * (σ t z) ^ 2) ^ 2
  have hd_quot : HasDerivAt (fun s ↦ -‖x - η s z‖ ^ 2 / (2 * (σ s z) ^ 2)) q' t :=
    hd_neg_norm.div hd_denom (mul_pos two_pos (sq_pos_of_pos hσ)).ne'
  have hd_time : HasDerivAt (fun s ↦ cgmpDensity η σ s z x)
      ((2 * Real.pi) ^ (-(d : ℝ) / 2) *
        ((σ' * (-(d : ℝ)) * (σ t z) ^ (-(d : ℝ) - 1)) *
            Real.exp (-‖x - η t z‖ ^ 2 / (2 * (σ t z) ^ 2)) +
          (σ t z) ^ (-(d : ℝ)) * (Real.exp (-‖x - η t z‖ ^ 2 / (2 * (σ t z) ^ 2)) * q'))) t :=
    ((hd_pow.mul hd_quot.exp).const_mul _).congr_of_eventuallyEq heq_t
  have hρ_diff : DifferentiableAt ℝ (cgmpDensity η σ t z) x :=
    (contDiff_cgmpDensity hσ).contDiffAt.differentiableAt (by simp)
  have hu_diff : DifferentiableAt ℝ (cgmpProbFlowDrift η σ t z) x := by
    change DifferentiableAt ℝ (fun y ↦ (σ' / σ t z) • (y - η t z) + η') x
    exact (((differentiableAt_id.sub_const (η t z)).const_smul (σ' / σ t z)).add
      (differentiableAt_const η'))
  refine ⟨hd_time.differentiableAt, hρ_diff, hu_diff, ?_⟩
  have hgrad_ρ : gradient (cgmpDensity η σ t z) x =
      cgmpDensity η σ t z x • (-((σ t z) ^ 2)⁻¹ • (x - η t z)) := by
    rw [← cgmpScore_def, ← scoreFunc_cgmpDensity hσ x]
    exact (smul_scoreFunc_eq_gradient (ρ := fun s y ↦ cgmpDensity η σ s z y) hρ_diff
      (cgmpDensity_pos hσ x).ne').symm
  have hdiv_u : vecDivergence (cgmpProbFlowDrift η σ t z) x = (σ' / σ t z) * (d : ℝ) :=
    vecDivergence_smul_sub_add_const (σ' / σ t z) (η t z) η' x
  have hdiv : vecDivergence (fun y ↦ cgmpDensity η σ t z y • cgmpProbFlowDrift η σ t z y) x =
      cgmpDensity η σ t z x *
        (-(((σ t z) ^ 2)⁻¹ * ((σ' / σ t z) * ‖x - η t z‖ ^ 2 + ⟪x - η t z, η'⟫_ℝ)) +
          (σ' / σ t z) * (d : ℝ)) := by
    rw [vecDivergence_smul hρ_diff hu_diff, hgrad_ρ, hdiv_u, cgmpProbFlowDrift_def,
      inner_smul_left, inner_smul_left, inner_add_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    simp only [map_neg, conj_trivial]
    ring
  have hdt_simp : deriv (fun s ↦ cgmpDensity η σ s z x) t =
      cgmpDensity η σ t z x * (-(d : ℝ) * (σ' / σ t z) + q') := by
    rw [hd_time.deriv, cgmpDensity_eq hσ, Real.rpow_sub_one hσ.ne' (-(d : ℝ))]
    ring
  rw [hdt_simp, hdiv]
  simp only [Pi.zero_apply, zero_mul]
  have hσ_ne : σ t z ≠ 0 := hσ.ne'
  dsimp only [q']
  field_simp [hσ_ne]
  ring

/-- **Conditional Gaussian Continuity Equation with Source Term**: when `0 < m t z`, `0 < σ t z`,
and `m · z`, `σ · z`, `η · z` are differentiable at `t`, the weighted Gaussian path
`cgmpMeasureDensity m η σ` satisfies `SatisfiesContinuitySourceAt` with velocity
`cgmpProbFlowDrift η σ` and growth rate `cgmpGrowthRate m`. -/
theorem cgmpMeasureDensity_satisfiesContinuitySourceAt
    {m : ℝ → Z → ℝ} {η : ℝ → Z → EuclideanSpace ℝ (Fin d)} {σ : ℝ → Z → ℝ}
    {t : ℝ} {z : Z} (hm : 0 < m t z) (hσ : 0 < σ t z)
    (hm_diff : DifferentiableAt ℝ (fun s ↦ m s z) t)
    (hσ_diff : DifferentiableAt ℝ (fun s ↦ σ s z) t)
    (hη_diff : DifferentiableAt ℝ (fun s ↦ η s z) t)
    (x : EuclideanSpace ℝ (Fin d)) :
    SatisfiesContinuitySourceAt (fun s y ↦ cgmpMeasureDensity m η σ s z y)
      (fun s y ↦ cgmpProbFlowDrift η σ s z y)
      (fun s y ↦ cgmpGrowthRate m s z y) t x := by
  have h0 := cgmpDensity_satisfiesContinuitySourceAt_zero hσ hσ_diff hη_diff x
  have hdt : HasDerivAt (fun s ↦ cgmpMeasureDensity m η σ s z x)
      (deriv (fun s ↦ m s z) t * cgmpDensity η σ t z x +
        m t z * deriv (fun s ↦ cgmpDensity η σ s z x) t) t :=
    hm_diff.hasDerivAt.mul h0.diff_time.hasDerivAt
  refine ⟨hdt.differentiableAt, (differentiableAt_const (m t z)).mul h0.diff_space,
    h0.diff_drift, ?_⟩
  have hflux : (fun y ↦ cgmpMeasureDensity m η σ t z y • cgmpProbFlowDrift η σ t z y) =
      fun y ↦ m t z • (cgmpDensity η σ t z y • cgmpProbFlowDrift η σ t z y) := by
    funext y; rw [cgmpMeasureDensity_def, mul_smul]
  have hflux_diff :
      DifferentiableAt ℝ (fun y ↦ cgmpDensity η σ t z y • cgmpProbFlowDrift η σ t z y) x :=
    (h0.diff_space.hasFDerivAt.smul h0.diff_drift.hasFDerivAt).differentiableAt
  have hg : cgmpGrowthRate m t z x = deriv (fun s ↦ m s z) t / m t z := by
    rw [cgmpGrowthRate_def, (hm_diff.hasDerivAt.log hm.ne').deriv]
  have hpde0 := h0.pde_eq
  simp only [Pi.zero_apply, zero_mul] at hpde0
  have hcancel : deriv (fun s ↦ m s z) t / m t z * (m t z * cgmpDensity η σ t z x) =
      deriv (fun s ↦ m s z) t * cgmpDensity η σ t z x := by
    field_simp [hm.ne']
  rw [hdt.deriv, hflux, vecDivergence_const_smul (m t z) hflux_diff,
    hg, cgmpMeasureDensity_def, hcancel, add_assoc, ← mul_add, hpde0, mul_zero, add_zero]

/-- Recovering `cgmpProbFlowDrift` as the `probFlowDrift` of `cgmpMeasureDensity` and
`cgmpDrift`. -/
theorem probFlowDrift_cgmpMeasureDensity {ν : ℝ} {m : ℝ → Z → ℝ}
    {η : ℝ → Z → EuclideanSpace ℝ (Fin d)} {σ : ℝ → Z → ℝ}
    {t : ℝ} {z : Z} (hm : 0 < m t z) (hσ : 0 < σ t z) (x : EuclideanSpace ℝ (Fin d)) :
    probFlowDrift ν (fun s y ↦ cgmpMeasureDensity m η σ s z y)
      (fun s y ↦ cgmpDrift ν η σ s z y) t x = cgmpProbFlowDrift η σ t z x := by
  rw [probFlowDrift_def, cgmpDrift_def, scoreFunc_cgmpMeasureDensity hm hσ x, add_sub_cancel_right]

/-- **Conditional Gaussian Fokker–Planck Equation with Source Term**: when `0 < m t z`,
`0 < σ t z`, and `m · z`, `σ · z`, `η · z` are differentiable at `t`, the weighted Gaussian path
`cgmpMeasureDensity m η σ` satisfies `SatisfiesFokkerPlanckSourceAt ν` with SDE drift
`cgmpDrift ν η σ` and growth rate `cgmpGrowthRate m`. -/
theorem cgmpMeasureDensity_satisfiesFokkerPlanckSourceAt {ν : ℝ}
    {m : ℝ → Z → ℝ} {η : ℝ → Z → EuclideanSpace ℝ (Fin d)} {σ : ℝ → Z → ℝ}
    {t : ℝ} {z : Z} (hm : 0 < m t z) (hσ : 0 < σ t z)
    (hm_diff : DifferentiableAt ℝ (fun s ↦ m s z) t)
    (hσ_diff : DifferentiableAt ℝ (fun s ↦ σ s z) t)
    (hη_diff : DifferentiableAt ℝ (fun s ↦ η s z) t)
    (x : EuclideanSpace ℝ (Fin d)) :
    SatisfiesFokkerPlanckSourceAt ν (fun s y ↦ cgmpMeasureDensity m η σ s z y)
      (fun s y ↦ cgmpDrift ν η σ s z y)
      (fun s y ↦ cgmpGrowthRate m s z y) t x := by
  have hsmooth : ContDiff ℝ ∞ (fun y ↦ cgmpMeasureDensity m η σ t z y) :=
    contDiff_const.mul (contDiff_cgmpDensity hσ)
  have hc2 : ContDiffAt ℝ 2 (fun y ↦ cgmpMeasureDensity m η σ t z y) x :=
    (hsmooth.of_le (by simp)).contDiffAt
  have hloc : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun w ↦ cgmpMeasureDensity m η σ t z w) y :=
    .of_forall fun y ↦ hsmooth.differentiable (by simp) y
  have hne : cgmpMeasureDensity m η σ t z x ≠ 0 :=
    (mul_pos hm (cgmpDensity_pos hσ x)).ne'
  rw [satisfiesFokkerPlanckSourceAt_iff_satisfiesContinuitySourceAt hc2 hloc hne]
  have hpf : probFlowDrift ν (fun s y ↦ cgmpMeasureDensity m η σ s z y)
      (fun s y ↦ cgmpDrift ν η σ s z y) t = cgmpProbFlowDrift η σ t z :=
    funext (probFlowDrift_cgmpMeasureDensity hm hσ)
  have hce := cgmpMeasureDensity_satisfiesContinuitySourceAt hm hσ hm_diff hσ_diff hη_diff x
  refine ⟨hce.diff_time, hce.diff_space, ?_, ?_⟩
  · rw [hpf]; exact hce.diff_drift
  · simp_rw [hpf]; exact hce.pde_eq

end CGMP

/-! ### 4. BBM fundamental weighted Gaussian solution and time-invariant variance disproof -/

section BBMHeat

variable {d : ℕ}

/-- Fundamental weighted Gaussian heat-kernel density
$\rho_t(\bm{x}) = e^{rt}\mathcal{N}(\bm{x}\mid \bm{x}_0, \nu^2 t\mathrm{I})$ for branching Brownian
motion with diffusion parameter `ν`, net Malthusian growth rate `r`, and initial center `x₀`. -/
def bbmHeatDensity (ν r : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (r * t) *
    TauCeti.Probability.multivariateGaussianPDFReal x₀
      ((ν ^ 2 * t) • (1 : Matrix (Fin d) (Fin d) ℝ)) x

/-- Definitional unfolding of `bbmHeatDensity`. -/
theorem bbmHeatDensity_def (ν r : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    bbmHeatDensity ν r x₀ t x =
      Real.exp (r * t) *
        TauCeti.Probability.multivariateGaussianPDFReal x₀
          ((ν ^ 2 * t) • (1 : Matrix (Fin d) (Fin d) ℝ)) x :=
  rfl

/-- For `0 < ν` and `0 < t`, the weighted Gaussian heat kernel
`bbmHeatDensity ν (bbmNetRate q) x₀` solves the BBM evolution equation `SatisfiesBBMEvolutionAt`. -/
theorem bbmHeatDensity_satisfiesBBMEvolutionAt {ν : ℝ} (hν : 0 < ν) (q : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    SatisfiesBBMEvolutionAt ν q (bbmHeatDensity ν (bbmNetRate q) x₀) t x := by
  let r : ℝ := bbmNetRate q
  let m : ℝ → Unit → ℝ := fun s _ ↦ Real.exp (r * s)
  let η : ℝ → Unit → EuclideanSpace ℝ (Fin d) := fun _ _ ↦ x₀
  let σ : ℝ → Unit → ℝ := fun s _ ↦ ν * Real.sqrt s
  have hσ_pos : 0 < σ t () := mul_pos hν (Real.sqrt_pos.mpr ht)
  have hm_diff : DifferentiableAt ℝ (fun s ↦ m s ()) t :=
    ((differentiableAt_id.const_mul r).exp)
  have hσ_diff : DifferentiableAt ℝ (fun s ↦ σ s ()) t :=
    (Real.hasDerivAt_sqrt ht.ne').differentiableAt.const_mul ν
  have hfp := cgmpMeasureDensity_satisfiesFokkerPlanckSourceAt (ν := ν) (m := m) (η := η) (σ := σ)
    (z := ()) (Real.exp_pos _) hσ_pos hm_diff hσ_diff (differentiableAt_const x₀) x
  have heq_pos : ∀ {s : ℝ}, 0 < s → ∀ y,
      cgmpMeasureDensity m η σ s () y = bbmHeatDensity ν r x₀ s y := by
    intro s hs y
    rw [cgmpMeasureDensity_def, cgmpDensity_def, bbmHeatDensity_def]
    congr 3
    dsimp only [σ]
    rw [mul_pow, Real.sq_sqrt hs.le]
  have heq_t : (fun y ↦ cgmpMeasureDensity m η σ t () y) = bbmHeatDensity ν r x₀ t :=
    funext (heq_pos ht)
  have heq_s : (fun s ↦ cgmpMeasureDensity m η σ s () x) =ᶠ[𝓝 t]
      fun s ↦ bbmHeatDensity ν r x₀ s x :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ heq_pos hs x
  have hdrift_zero : ∀ y, cgmpDrift ν η σ t () y = 0 := by
    intro y
    rw [cgmpDrift_def, cgmpProbFlowDrift_def, cgmpScore_def]
    have hdσ : deriv (fun s ↦ σ s ()) t = ν * (1 / (2 * Real.sqrt t)) :=
      ((Real.hasDerivAt_sqrt ht.ne').const_mul ν).deriv
    have hdη : deriv (fun s ↦ η s ()) t = 0 := deriv_const t x₀
    rw [hdσ, hdη, add_zero]
    dsimp only [σ, η]
    rw [mul_pow, Real.sq_sqrt ht.le, smul_smul, ← add_smul]
    have hcoeff : ν * (1 / (2 * Real.sqrt t)) / (ν * Real.sqrt t) +
        ν ^ 2 / 2 * -(ν ^ 2 * t)⁻¹ = 0 := by
      have hν_ne : ν ≠ 0 := hν.ne'
      have hsq_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
      have ht_ne : t ≠ 0 := ht.ne'
      field_simp [hν_ne, hsq_ne, ht_ne]
      rw [Real.sq_sqrt ht.le]
      ring
    rw [hcoeff, zero_smul]
  have hg_eq : cgmpGrowthRate m t () x = r := by
    rw [cgmpGrowthRate_def]
    have hlog : (fun s ↦ Real.log (m s ())) = fun s ↦ r * s := by
      funext s; exact Real.log_exp (r * s)
    rw [hlog]
    simp
  rw [satisfiesBBMEvolutionAt_iff]
  refine ⟨hfp.diff_time.congr_of_eventuallyEq heq_s.symm, heq_t ▸ hfp.contDiff_space, ?_⟩
  have hpde := hfp.pde_eq
  rw [heq_s.deriv_eq, heq_pos ht x, heq_t, hg_eq] at hpde
  simp_rw [hdrift_zero, smul_zero] at hpde
  have hzero_fn : (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : EuclideanSpace ℝ (Fin d))) = 0 := rfl
  rw [hzero_fn, vecDivergence_zero, add_zero] at hpde
  exact hpde

/-- Weighted Gaussian density $\rho_t(\bm{x}) = e^{rt}\mathcal{N}(\bm{x}\mid \bm{x}_0,
\nu^2\mathrm{I})$ with time-invariant covariance $\nu^2\mathrm{I}$ (omitting the linear time factor
$t$). -/
def bbmTimeInvariantGaussianDensity (ν r : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (r * t) *
    TauCeti.Probability.multivariateGaussianPDFReal x₀
      ((ν ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) x

/-- In any positive spatial dimension `1 ≤ d` and for any positive diffusion `0 < ν` and branching
mechanism `q : ℕ → ℝ`, the time-invariant-variance Gaussian formula
$e^{rt}\mathcal{N}(\bm{x}\mid \bm{0}, \nu^2\mathrm{I})$ fails `SatisfiesBBMEvolutionAt` at
`x = 0`. -/
theorem not_satisfiesBBMEvolutionAt_bbmTimeInvariantGaussianDensity
    (hd : 1 ≤ d) {ν : ℝ} (hν : 0 < ν) (q : ℕ → ℝ) (t : ℝ) :
    ¬ SatisfiesBBMEvolutionAt ν q
      (bbmTimeInvariantGaussianDensity ν (bbmNetRate q) (0 : EuclideanSpace ℝ (Fin d))) t 0 := by
  intro h
  rw [satisfiesBBMEvolutionAt_iff] at h
  rcases h with ⟨_, _, hpde⟩
  set r : ℝ := bbmNetRate q
  let G : EuclideanSpace ℝ (Fin d) → ℝ :=
    cgmpDensity (fun _ (_ : Unit) ↦ (0 : EuclideanSpace ℝ (Fin d))) (fun _ _ ↦ ν) t ()
  have hG_pos : 0 < G 0 := cgmpDensity_pos hν 0
  have hdt : deriv (fun s ↦ bbmTimeInvariantGaussianDensity (d := d) ν r 0 s 0) t =
      r * (Real.exp (r * t) * G 0) := by
    have hs : (fun s ↦ bbmTimeInvariantGaussianDensity (d := d) ν r 0 s 0) =
        fun s ↦ Real.exp (r * s) * G 0 := rfl
    rw [hs]
    have hd1 : HasDerivAt (fun s ↦ Real.exp (r * s) * G 0)
        ((Real.exp (r * t) * r) * G 0) t := by
      simpa using (((hasDerivAt_id t).const_mul r).exp).mul_const (G 0)
    rw [hd1.deriv]
    ring
  set C : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * ν ^ (-(d : ℝ))
  have hC_pos : 0 < C := by positivity
  let φ : ℝ → ℝ := fun u ↦ Real.exp (r * t) * C * Real.exp (-u / (2 * ν ^ 2))
  have hφ_c2 : ContDiff ℝ 2 φ :=
    contDiff_const.mul (Real.contDiff_exp.comp ((contDiff_id.neg).div_const (2 * ν ^ 2)))
  have hρ_eq : bbmTimeInvariantGaussianDensity ν r (0 : EuclideanSpace ℝ (Fin d)) t =
      fun y ↦ φ (‖y‖ ^ 2) := by
    funext y
    change Real.exp (r * t) * G y = φ (‖y‖ ^ 2)
    dsimp only [G]
    rw [cgmpDensity_eq (η := fun _ (_ : Unit) ↦ (0 : EuclideanSpace ℝ (Fin d)))
      (σ := fun _ _ ↦ ν) hν y, sub_zero]
    dsimp only [φ, C]
    ring
  have hφ_deriv : deriv φ 0 = -(Real.exp (r * t) * C) / (2 * ν ^ 2) := by
    have hd0 : HasDerivAt φ
        ((Real.exp (r * t) * C) * (Real.exp (-0 / (2 * ν ^ 2)) * (-1 / (2 * ν ^ 2)))) 0 := by
      have hu : HasDerivAt (fun u : ℝ ↦ -u / (2 * ν ^ 2)) (-1 / (2 * ν ^ 2)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).neg).div_const (2 * ν ^ 2)
      exact (hu.exp).const_mul (Real.exp (r * t) * C)
    rw [hd0.deriv]
    simp only [neg_zero, zero_div, Real.exp_zero, one_mul]
    ring
  have hlap : Δ (bbmTimeInvariantGaussianDensity ν r (0 : EuclideanSpace ℝ (Fin d)) t) 0 =
      -(d : ℝ) * (Real.exp (r * t) * C) / ν ^ 2 := by
    rw [hρ_eq, hφ_c2.laplacian_comp_norm_sq 0, norm_zero, sq, zero_mul, mul_zero, zero_mul,
      zero_add, finrank_euclideanSpace_fin, hφ_deriv]
    field_simp [hν.ne']
  have hρ0 : bbmTimeInvariantGaussianDensity ν r (0 : EuclideanSpace ℝ (Fin d)) t 0 =
      Real.exp (r * t) * G 0 := rfl
  rw [hdt, hlap, hρ0] at hpde
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hneg : (ν ^ 2 / 2) * (-(d : ℝ) * (Real.exp (r * t) * C) / ν ^ 2) < 0 := by
    have hsimp : (ν ^ 2 / 2) * (-(d : ℝ) * (Real.exp (r * t) * C) / ν ^ 2) =
        -((d : ℝ) * (Real.exp (r * t) * C) / 2) := by
      field_simp [hν.ne']
    rw [hsimp, neg_lt_zero]
    positivity
  linarith

/-- Concrete counterexample for $d = 1, \nu = 1, q = 0$ at $(t, x) = (1, 0)$: the time-invariant
covariance formula $e^{rt}\mathcal{N}(\bm{x}\mid \bm{0}, \nu^2\mathrm{I})$ does not satisfy
`SatisfiesBBMEvolutionAt`. -/
theorem not_satisfiesBBMEvolutionAt_time_invariant_variance :
    ¬ SatisfiesBBMEvolutionAt 1 0
      (bbmTimeInvariantGaussianDensity 1 (bbmNetRate 0) (0 : EuclideanSpace ℝ (Fin 1))) 1 0 :=
  not_satisfiesBBMEvolutionAt_bbmTimeInvariantGaussianDensity le_rfl one_pos 0 1

end BBMHeat

end Papers.arxiv_2605_00545
