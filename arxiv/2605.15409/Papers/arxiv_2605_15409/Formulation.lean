module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvie Bronsard, Charles S. Peskin, "A
   Model of a Buoyancy-Driven Heat Exchanger, with Implications for Optimal Design",
   arXiv:2605.15409, https://arxiv.org/abs/2605.15409. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2605_15409.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mathematical Formulation: Bernoulli Boundary Conditions, Conservation Laws, Power, and Scaling

Formalization of Section 2 (`main.tex`, `arXiv:2605.15409`)
on top of `Papers.arxiv-2605.15409.Defs`.

## Main declarations

- **Compressible Euler and Bernoulli streamline derivation**:
  `IsSteadyCompressibleEulerAt`, `IsAdiabaticEOSOn`, `IsStreamline`,
  `inv_density_smul_gradient_pressure_eq`, `inv_density_smul_gradient_pressure_diatomic`,
  `hasDerivAt_bernoulli_along_streamline`, `bernoulli_const_on_streamline`,
  `bernoulli_inflow_of_streamline`, `hasInflowBernoulliBC_of_3d_streamlines`, and a concrete 3D
  rotating compressible vortex witness on `EuclideanSpace ℝ (Fin 3)`.
- **Conservation-law equivalence**:
  `heatTransferFlux`, `massFlux_eq_of_hasDerivWithinAt_zero`, `heatFlux_div_massFlux`,
  `isFullConservationSolution_iff_isReducedFluxSolution`.
- **Power, specific power cost, and efficiency**:
  `powerAt`, `heatExchangeRate`, `zeroHeatSpecificPower`, `efficiency`,
  `efficiencyFromPower`, `powerAt_const_on_Icc`, `powerAt_eq_formula`,
  `powerAt_eq_formula_of_continuousOn`, `efficiency_eq_zeroHeat_rel`, `efficiency_mem_Ioo`.
- **Nondimensionalization equivalence and scale height**:
  `adiabaticScaleHeight`, `dimless_g'_eq_height_div_scaleHeight`,
  `dimlessHeatExchangeRate`, `dimlessZeroHeatPower`, `dimlessEfficiency`,
  `ExchangerState.isRegular_toDimless`, `ExchangerState.isRegular_toDimless_iff`,
  `isDimlessODE_toDimless_iff`, `hasDimlessBC_toDimless_iff`, `isDimlessSolution_toDimless_iff`,
  `DimlessState.toPhysical`, `toDimless_toPhysical`, `isFullConservationSolution_toPhysical`,
  `dimlessEfficiency_toDimless_eq`, `relativeFlux_toDimless_eq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.15409`, Section 2):
- `\eqref{masscons}`–`\eqref{energycons}`: conservation-law equivalence.
- Section 2.1 (`\label{bc}`, `\eqref{gen_mom_cons}`–`\eqref{outbc2}`): compressible Euler to
  compressible Bernoulli streamline theorem and inflow boundary conditions.
- Section 2.2 (`\label{eff}`, `\eqref{pwr}`–`\eqref{effdef}`): power invariance, integrated
  power formula, and efficiency bounds.
- Section 2.3 (`\label{dimless}`, `\eqref{idealgas}`–`E'`): nondimensionalization equivalence
  and adiabatic atmospheric scale height.
- Section 4 (normalized fresh-air flux remark): `relativeFlux_toDimless_eq`.

## Formalization Notes

In Section 2.1 (`main.tex`, lines 282–283), the adiabatic
inflow pressure-density equations print exponent `5/7` where `γ = 7/5` is intended (matching
line 226 and Sections 2.3 and 3). Here `HasInflowBernoulliBC` and the compressible Bernoulli
derivation use the consistent diatomic exponent `diatomicGamma = 7/5`.
-/

@[expose] public section

namespace Papers.arxiv_2605_15409

open InnerProductSpace MeasureTheory Set
open scoped Gradient RealInnerProductSpace Topology

/-! ### 1. Interval Constancy Helper and Steady Compressible Euler to Bernoulli -/

section CompressibleBernoulli

/-- Helper: a real function with vanishing derivative within `[a, b]` (`a < b`) is constant on
`[a, b]`. -/
private lemma const_on_Icc_of_hasDerivWithinAt_zero {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f 0 (Icc a b) x) :
    ∀ x y, x ∈ Icc a b → y ∈ Icc a b → f x = f y := by
  have huniq : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hdiff : DifferentiableOn ℝ f (Icc a b) := fun x hx ↦ (hf x hx).differentiableWithinAt
  have hfderiv : ∀ x ∈ Icc a b, fderivWithin ℝ f (Icc a b) x = 0 := by
    intro x hx
    have hfd := (hf x hx).hasFDerivWithinAt
    rw [hfd.fderivWithin (huniq x hx)]
    ext
    simp
  intro x y hx hy
  exact (convex_Icc a b).is_const_of_fderivWithin_eq_zero hdiff hfderiv hx hy

/-- Steady compressible Euler momentum equation $\rho (u \cdot \nabla u) + \nabla p = 0$ at
a point `x` in an inner product space `E`. -/
def IsSteadyCompressibleEulerAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (u : E → E) (p ρ : E → ℝ) (x : E) : Prop :=
  ρ x • fderiv ℝ u x (u x) + gradient p x = 0

/-- Unfolding formula for `IsSteadyCompressibleEulerAt`. -/
lemma isSteadyCompressibleEulerAt_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (u : E → E) (p ρ : E → ℝ) (x : E) :
    IsSteadyCompressibleEulerAt u p ρ x = (ρ x • fderiv ℝ u x (u x) + gradient p x = 0) := rfl

/-- Characterization of `IsSteadyCompressibleEulerAt`. -/
@[simp, grind =]
lemma isSteadyCompressibleEulerAt_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {u : E → E} {p ρ : E → ℝ} {x : E} :
    IsSteadyCompressibleEulerAt u p ρ x ↔ ρ x • fderiv ℝ u x (u x) + gradient p x = 0 :=
  Iff.rfl

/-- Adiabatic equation of state $p / \rho^\gamma = p_{\mathrm{res}} / \rho_{\mathrm{res}}^\gamma$
on a domain `Ω`. -/
def IsAdiabaticEOSOn {E : Type*} (Ω : Set E) (γ pRes ρRes : ℝ) (p ρ : E → ℝ) : Prop :=
  ∀ x ∈ Ω, p x / ρ x ^ γ = pRes / ρRes ^ γ

/-- Unfolding formula for `IsAdiabaticEOSOn`. -/
lemma isAdiabaticEOSOn_def {E : Type*} (Ω : Set E) (γ pRes ρRes : ℝ) (p ρ : E → ℝ) :
    IsAdiabaticEOSOn Ω γ pRes ρRes p ρ = (∀ x ∈ Ω, p x / ρ x ^ γ = pRes / ρRes ^ γ) := rfl

/-- Characterization of `IsAdiabaticEOSOn`. -/
@[simp, grind =]
lemma isAdiabaticEOSOn_iff {E : Type*} {Ω : Set E} {γ pRes ρRes : ℝ} {p ρ : E → ℝ} :
    IsAdiabaticEOSOn Ω γ pRes ρRes p ρ ↔ ∀ x ∈ Ω, p x / ρ x ^ γ = pRes / ρRes ^ γ :=
  Iff.rfl

/-- On a domain of strictly positive density, the adiabatic EOS is equivalent to
$p(x) = (p_{\mathrm{res}} / \rho_{\mathrm{res}}^\gamma) \rho(x)^\gamma$. -/
theorem isAdiabaticEOSOn_iff_eq_mul {E : Type*} {Ω : Set E} {γ pRes ρRes : ℝ} {p ρ : E → ℝ}
    (hρ : ∀ x ∈ Ω, 0 < ρ x) :
    IsAdiabaticEOSOn Ω γ pRes ρRes p ρ ↔
      ∀ x ∈ Ω, p x = (pRes / ρRes ^ γ) * ρ x ^ γ := by
  rw [isAdiabaticEOSOn_iff]
  refine forall₂_congr fun x hx ↦ ?_
  have hpow : ρ x ^ γ ≠ 0 := (Real.rpow_pos_of_pos (hρ x hx) γ).ne'
  exact div_eq_iff hpow

/-- Streamline condition $\gamma'(s) = u(\gamma(s))$ along an interval `I`. -/
def IsStreamline {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ → E) (u : E → E) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, HasDerivAt γ (u (γ s)) s

/-- Unfolding formula for `IsStreamline`. -/
lemma isStreamline_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ → E) (u : E → E) (I : Set ℝ) :
    IsStreamline γ u I = (∀ s ∈ I, HasDerivAt γ (u (γ s)) s) := rfl

/-- Characterization of `IsStreamline`. -/
@[simp, grind =]
lemma isStreamline_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {u : E → E} {I : Set ℝ} :
    IsStreamline γ u I ↔ ∀ s ∈ I, HasDerivAt γ (u (γ s)) s := Iff.rfl

/-- Helper: under the adiabatic EOS near `x` with positive density and differentiable `ρ`,
`p` has gradient `((pRes / ρRes ^ γ) * γ * ρ x ^ (γ - 1)) • gradient ρ x`. -/
private lemma hasGradientAt_pressure_of_adiabaticEOS {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} {γ pRes ρRes : ℝ}
    {p ρ : E → ℝ} {x : E} (hΩ : Ω ∈ 𝓝 x) (hρ : ∀ y ∈ Ω, 0 < ρ y)
    (heos : IsAdiabaticEOSOn Ω γ pRes ρRes p ρ) (hρdiff : DifferentiableAt ℝ ρ x) :
    HasGradientAt p (((pRes / ρRes ^ γ) * γ * ρ x ^ (γ - 1)) • gradient ρ x) x := by
  have hxρ : 0 < ρ x := hρ x (mem_of_mem_nhds hΩ)
  have hp_pow : HasFDerivAt (fun y ↦ (pRes / ρRes ^ γ) * ρ y ^ γ)
      (((pRes / ρRes ^ γ) * (γ * ρ x ^ (γ - 1))) • toDual ℝ E (gradient ρ x)) x := by
    simpa [smul_smul] using
      (hρdiff.hasGradientAt.hasFDerivAt.rpow_const (Or.inl hxρ.ne')).const_mul (pRes / ρRes ^ γ)
  have heq : p =ᶠ[𝓝 x] fun y ↦ (pRes / ρRes ^ γ) * ρ y ^ γ := by
    filter_upwards [hΩ] with y hy; exact (isAdiabaticEOSOn_iff_eq_mul hρ).mp heos y hy
  refine hasGradientAt_iff_hasFDerivAt.mpr ?_
  rw [map_smul, mul_assoc]
  exact hp_pow.congr_of_eventuallyEq heq

/-- Helper: under the adiabatic EOS near `x` with positive density and differentiable `ρ`,
`p / ρ` has gradient `((pRes / ρRes ^ γ) * (γ - 1) * ρ x ^ (γ - 2)) • gradient ρ x`. -/
private lemma hasGradientAt_pressure_div_density_of_adiabaticEOS {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E}
    {γ pRes ρRes : ℝ} {p ρ : E → ℝ} {x : E} (hΩ : Ω ∈ 𝓝 x)
    (hρ : ∀ y ∈ Ω, 0 < ρ y) (heos : IsAdiabaticEOSOn Ω γ pRes ρRes p ρ)
    (hρdiff : DifferentiableAt ℝ ρ x) :
    HasGradientAt (fun y ↦ p y / ρ y)
      (((pRes / ρRes ^ γ) * (γ - 1) * ρ x ^ (γ - 2)) • gradient ρ x) x := by
  have hxρ : 0 < ρ x := hρ x (mem_of_mem_nhds hΩ)
  have hpr_pow : HasFDerivAt (fun y ↦ (pRes / ρRes ^ γ) * ρ y ^ (γ - 1))
      (((pRes / ρRes ^ γ) * ((γ - 1) * ρ x ^ (γ - 1 - 1))) • toDual ℝ E (gradient ρ x)) x := by
    simpa [smul_smul] using
      (hρdiff.hasGradientAt.hasFDerivAt.rpow_const (Or.inl hxρ.ne')).const_mul (pRes / ρRes ^ γ)
  have heq : (fun y ↦ p y / ρ y) =ᶠ[𝓝 x] fun y ↦ (pRes / ρRes ^ γ) * ρ y ^ (γ - 1) := by
    filter_upwards [hΩ] with y hy
    rw [(isAdiabaticEOSOn_iff_eq_mul hρ).mp heos y hy, mul_div_assoc,
      Real.rpow_sub (hρ y hy) γ 1, Real.rpow_one]
  refine hasGradientAt_iff_hasFDerivAt.mpr ?_
  have hpow_exp : γ - 1 - 1 = γ - 2 := by ring
  rw [map_smul, mul_assoc, ← hpow_exp]
  exact hpr_pow.congr_of_eventuallyEq heq

/-- Under the adiabatic equation of state and differentiable positive density, pressure `p` is
differentiable at `x`. -/
theorem differentiableAt_pressure_of_adiabaticEOS {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} {γ pRes ρRes : ℝ}
    {p ρ : E → ℝ} {x : E} (hΩ : Ω ∈ 𝓝 x) (hρ : ∀ y ∈ Ω, 0 < ρ y)
    (heos : IsAdiabaticEOSOn Ω γ pRes ρRes p ρ) (hρdiff : DifferentiableAt ℝ ρ x) :
    DifferentiableAt ℝ p x :=
  (hasGradientAt_pressure_of_adiabaticEOS hΩ hρ heos hρdiff).differentiableAt

/-- Under the adiabatic equation of state and differentiable positive density, the specific ratio
`p / ρ` is differentiable at `x`. -/
theorem differentiableAt_pressure_div_density_of_adiabaticEOS {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} {γ pRes ρRes : ℝ}
    {p ρ : E → ℝ} {x : E} (hΩ : Ω ∈ 𝓝 x) (hρ : ∀ y ∈ Ω, 0 < ρ y)
    (heos : IsAdiabaticEOSOn Ω γ pRes ρRes p ρ) (hρdiff : DifferentiableAt ℝ ρ x) :
    DifferentiableAt ℝ (fun y ↦ p y / ρ y) x :=
  (hasGradientAt_pressure_div_density_of_adiabaticEOS hΩ hρ heos hρdiff).differentiableAt

/-- Thermodynamic gradient identity under the adiabatic EOS for $\gamma \neq 1$:
$\rho(x)^{-1} \nabla p(x) = \frac{\gamma}{\gamma - 1} \nabla(p / \rho)(x)$. -/
theorem inv_density_smul_gradient_pressure_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} {γ pRes ρRes : ℝ}
    {p ρ : E → ℝ} {x : E} (hΩ : Ω ∈ 𝓝 x) (hγ : γ ≠ 1) (hρ : ∀ y ∈ Ω, 0 < ρ y)
    (heos : IsAdiabaticEOSOn Ω γ pRes ρRes p ρ) (hρdiff : DifferentiableAt ℝ ρ x) :
    (ρ x)⁻¹ • gradient p x = (γ / (γ - 1)) • gradient (fun y ↦ p y / ρ y) x := by
  have hxρ : 0 < ρ x := hρ x (mem_of_mem_nhds hΩ)
  rw [(hasGradientAt_pressure_of_adiabaticEOS hΩ hρ heos hρdiff).gradient,
    (hasGradientAt_pressure_div_density_of_adiabaticEOS hΩ hρ heos hρdiff).gradient,
    smul_smul, smul_smul]
  congr 1
  have hpow : (ρ x)⁻¹ * ρ x ^ (γ - 1) = ρ x ^ (γ - 2) := by
    rw [inv_mul_eq_div, ← Real.rpow_sub_one hxρ.ne']; ring_nf
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  calc
    (ρ x)⁻¹ * (pRes / ρRes ^ γ * γ * ρ x ^ (γ - 1))
        = (pRes / ρRes ^ γ * γ) * ((ρ x)⁻¹ * ρ x ^ (γ - 1)) := by ring
    _ = (pRes / ρRes ^ γ * γ) * ρ x ^ (γ - 2) := by rw [hpow]
    _ = γ / (γ - 1) * (pRes / ρRes ^ γ * (γ - 1) * ρ x ^ (γ - 2)) := by field_simp [hγ1]

/-- Diatomic specialization ($\gamma = 7/5$) of the thermodynamic gradient identity:
$\rho(x)^{-1} \nabla p(x) = \frac{7}{2} \nabla(p / \rho)(x)$. -/
theorem inv_density_smul_gradient_pressure_diatomic {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} {pRes ρRes : ℝ}
    {p ρ : E → ℝ} {x : E} (hΩ : Ω ∈ 𝓝 x) (hρ : ∀ y ∈ Ω, 0 < ρ y)
    (heos : IsAdiabaticEOSOn Ω diatomicGamma pRes ρRes p ρ)
    (hρdiff : DifferentiableAt ℝ ρ x) :
    (ρ x)⁻¹ • gradient p x = (7 / 2 : ℝ) • gradient (fun y ↦ p y / ρ y) x := by
  have h := inv_density_smul_gradient_pressure_eq hΩ (by norm_num [diatomicGamma_eq])
    hρ heos hρdiff
  rwa [(by rw [diatomicGamma_eq]; norm_num : diatomicGamma / (diatomicGamma - 1) = (7 / 2 : ℝ))]
    at h

/-- Enthalpy-gradient form of the steady compressible Euler momentum equation for a diatomic
adiabatic gas: $(u \cdot \nabla u)(x) + \frac{7}{2} \nabla(p/\rho)(x) = 0$. -/
theorem steadyEuler_enthalpy_gradient_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} {pRes ρRes : ℝ}
    {u : E → E} {p ρ : E → ℝ} {x : E} (hΩ : Ω ∈ 𝓝 x) (hρ : ∀ y ∈ Ω, 0 < ρ y)
    (heos : IsAdiabaticEOSOn Ω diatomicGamma pRes ρRes p ρ)
    (hρdiff : DifferentiableAt ℝ ρ x) (heuler : IsSteadyCompressibleEulerAt u p ρ x) :
    fderiv ℝ u x (u x) + (7 / 2 : ℝ) • gradient (fun y ↦ p y / ρ y) x = 0 := by
  have hxρ : 0 < ρ x := hρ x (mem_of_mem_nhds hΩ)
  rw [isSteadyCompressibleEulerAt_iff] at heuler
  have hsmul := congrArg ((ρ x)⁻¹ • ·) heuler
  rwa [smul_add, smul_smul, inv_mul_cancel₀ hxρ.ne', one_smul, smul_zero,
    inv_density_smul_gradient_pressure_diatomic hΩ hρ heos hρdiff] at hsmul

/-- Along any streamline $\gamma$ in an adiabatic steady compressible Euler flow of a diatomic
gas ($\gamma = 7/5$), the Bernoulli quantity $\frac{1}{2}\|u(\gamma(s))\|^2 +
\frac{7}{2}\frac{p(\gamma(s))}{\rho(\gamma(s))}$ has vanishing derivative. -/
theorem hasDerivAt_bernoulli_along_streamline {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} {pRes ρRes : ℝ}
    {u : E → E} {p ρ : E → ℝ} {γ : ℝ → E} {s : ℝ}
    (hΩ : Ω ∈ 𝓝 (γ s)) (hρ : ∀ y ∈ Ω, 0 < ρ y)
    (heos : IsAdiabaticEOSOn Ω diatomicGamma pRes ρRes p ρ)
    (hudiff : DifferentiableAt ℝ u (γ s)) (hρdiff : DifferentiableAt ℝ ρ (γ s))
    (heuler : IsSteadyCompressibleEulerAt u p ρ (γ s))
    (hstream : HasDerivAt γ (u (γ s)) s) :
    HasDerivAt
      (fun t ↦ (1 / 2 : ℝ) * ‖u (γ t)‖ ^ 2 + (7 / 2 : ℝ) * (p (γ t) / ρ (γ t))) 0 s := by
  have hkin : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * ‖u (γ t)‖ ^ 2)
      ⟪fderiv ℝ u (γ s) (u (γ s)), u (γ s)⟫ s := by
    have h := (hudiff.hasFDerivAt.comp_hasDerivAt s hstream).norm_sq.const_mul (1 / 2 : ℝ)
    change HasDerivAt (fun t ↦ (1 / 2 : ℝ) * ‖u (γ t)‖ ^ 2) _ s at h
    simpa [real_inner_comm] using h
  have hpr_diff := differentiableAt_pressure_div_density_of_adiabaticEOS hΩ hρ heos hρdiff
  have hpr_comp : HasDerivAt (fun t ↦ p (γ t) / ρ (γ t))
      ⟪gradient (fun y ↦ p y / ρ y) (γ s), u (γ s)⟫ s := by
    have h := hpr_diff.hasGradientAt.hasFDerivAt.comp_hasDerivAt s hstream
    change HasDerivAt (fun t ↦ p (γ t) / ρ (γ t)) _ s at h
    simpa [toDual_apply_apply] using h
  have henth : HasDerivAt (fun t ↦ (7 / 2 : ℝ) * (p (γ t) / ρ (γ t)))
      ⟪(7 / 2 : ℝ) • gradient (fun y ↦ p y / ρ y) (γ s), u (γ s)⟫ s := by
    simpa [real_inner_smul_left] using hpr_comp.const_mul (7 / 2 : ℝ)
  have hsum := hkin.add henth
  have hzero : ⟪fderiv ℝ u (γ s) (u (γ s)), u (γ s)⟫ +
      ⟪(7 / 2 : ℝ) • gradient (fun y ↦ p y / ρ y) (γ s), u (γ s)⟫ = 0 := by
    rw [← inner_add_left,
      steadyEuler_enthalpy_gradient_eq hΩ hρ heos hρdiff heuler, inner_zero_left]
  rwa [hzero] at hsum

/-- Compressible Bernoulli streamline constant theorem: the specific Bernoulli invariant
$\frac{1}{2}\|u\|^2 + \frac{7}{2}(p/\rho)$ is constant along every streamline in a convex
parameter interval `I`. -/
theorem bernoulli_const_on_streamline {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} {pRes ρRes : ℝ}
    {u : E → E} {p ρ : E → ℝ} {γ : ℝ → E} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : Convex ℝ I) (hγΩ : ∀ s ∈ I, γ s ∈ Ω)
    (hρ : ∀ y ∈ Ω, 0 < ρ y) (heos : IsAdiabaticEOSOn Ω diatomicGamma pRes ρRes p ρ)
    (hudiff : DifferentiableOn ℝ u Ω) (hρdiff : DifferentiableOn ℝ ρ Ω)
    (heuler : ∀ y ∈ Ω, IsSteadyCompressibleEulerAt u p ρ y)
    (hstream : IsStreamline γ u I) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ I) (hs₂ : s₂ ∈ I) :
    (1 / 2 : ℝ) * ‖u (γ s₁)‖ ^ 2 + (7 / 2 : ℝ) * (p (γ s₁) / ρ (γ s₁)) =
      (1 / 2 : ℝ) * ‖u (γ s₂)‖ ^ 2 + (7 / 2 : ℝ) * (p (γ s₂) / ρ (γ s₂)) := by
  rcases eq_or_ne s₁ s₂ with rfl | hne
  · rfl
  refine const_on_Icc_of_hasDerivWithinAt_zero
    (f := fun t ↦ (1 / 2 : ℝ) * ‖u (γ t)‖ ^ 2 + (7 / 2 : ℝ) * (p (γ t) / ρ (γ t)))
    (min_lt_max.mpr hne) (fun s hs ↦ ?_) s₁ s₂ left_mem_uIcc right_mem_uIcc
  have hsI : s ∈ I := hI.ordConnected.uIcc_subset hs₁ hs₂ hs
  have hnhds : Ω ∈ 𝓝 (γ s) := hΩ.mem_nhds (hγΩ s hsI)
  exact (hasDerivAt_bernoulli_along_streamline hnhds hρ heos
    (hudiff.differentiableAt hnhds) (hρdiff.differentiableAt hnhds)
    (heuler (γ s) (hγΩ s hsI)) (hstream s hsI)).hasDerivWithinAt

/-- Derivation of the compressible Bernoulli inflow relation and adiabatic pressure-density
relation from a stagnant ideal-gas reservoir along an adiabatic steady Euler streamline. -/
theorem bernoulli_inflow_of_streamline {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} {R m TRes pRes ρRes TIn : ℝ}
    {u : E → E} {p ρ : E → ℝ} {γ : ℝ → E} {I : Set ℝ} {sRes sIn : ℝ}
    (hΩ : IsOpen Ω) (hI : Convex ℝ I) (hγΩ : ∀ s ∈ I, γ s ∈ Ω)
    (hρ : ∀ y ∈ Ω, 0 < ρ y) (heos : IsAdiabaticEOSOn Ω diatomicGamma pRes ρRes p ρ)
    (hudiff : DifferentiableOn ℝ u Ω) (hρdiff : DifferentiableOn ℝ ρ Ω)
    (heuler : ∀ y ∈ Ω, IsSteadyCompressibleEulerAt u p ρ y)
    (hstream : IsStreamline γ u I) (hsRes : sRes ∈ I) (hsIn : sIn ∈ I)
    (huRes : u (γ sRes) = 0) (hpRes : p (γ sRes) = pRes) (hρRes : ρ (γ sRes) = ρRes)
    (hρRes_pos : 0 < ρRes)
    (heos_res : pRes = idealGasPressure R m ρRes TRes)
    (heos_in : p (γ sIn) = idealGasPressure R m (ρ (γ sIn)) TIn) :
    (1 / 2 : ℝ) * ‖u (γ sIn)‖ ^ 2 + idealGasEnthalpy R m TIn = idealGasEnthalpy R m TRes ∧
      p (γ sIn) / ρ (γ sIn) ^ diatomicGamma = pRes / ρRes ^ diatomicGamma := by
  have hconst := bernoulli_const_on_streamline hΩ hI hγΩ hρ heos hudiff hρdiff heuler
    hstream hsIn hsRes
  simp only [huRes, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, zero_add, hpRes, hρRes] at hconst
  have hin_eq : (7 / 2 : ℝ) * (p (γ sIn) / ρ (γ sIn)) = idealGasEnthalpy R m TIn := by
    rw [heos_in, idealGasPressure_apply, idealGasEnthalpy_apply]
    field_simp [(hρ (γ sIn) (hγΩ sIn hsIn)).ne']
  have hres_eq : (7 / 2 : ℝ) * (pRes / ρRes) = idealGasEnthalpy R m TRes := by
    rw [heos_res, idealGasPressure_apply, idealGasEnthalpy_apply]; field_simp [hρRes_pos.ne']
  rw [hin_eq, hres_eq] at hconst
  exact ⟨hconst, heos (γ sIn) (hγΩ sIn hsIn)⟩

/-- Three-dimensional specialization (`EuclideanSpace ℝ (Fin 3)`) deriving `HasInflowBernoulliBC`
from two steady compressible Euler entrance streamlines connecting the interior and exterior
stagnant reservoirs to the tube 1 ($z = 0$) and tube 2 ($z = H$) inlets. -/
theorem hasInflowBernoulliBC_of_3d_streamlines {P : ExchangerParams} {S : ExchangerState}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin 3))} {ρInt : ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p₁ p₂ ρ₁ ρ₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 3)} {I₁ I₂ : Set ℝ} {sR₁ sI₁ sR₂ sI₂ : ℝ}
    (hΩ₁ : IsOpen Ω₁) (hI₁ : Convex ℝ I₁) (hγΩ₁ : ∀ s ∈ I₁, γ₁ s ∈ Ω₁)
    (hρ₁ : ∀ y ∈ Ω₁, 0 < ρ₁ y) (heos₁ : IsAdiabaticEOSOn Ω₁ diatomicGamma S.pInt ρInt p₁ ρ₁)
    (hu₁diff : DifferentiableOn ℝ u₁ Ω₁) (hρ₁diff : DifferentiableOn ℝ ρ₁ Ω₁)
    (heuler₁ : ∀ y ∈ Ω₁, IsSteadyCompressibleEulerAt u₁ p₁ ρ₁ y)
    (hstream₁ : IsStreamline γ₁ u₁ I₁) (hsR₁ : sR₁ ∈ I₁) (hsI₁ : sI₁ ∈ I₁)
    (huR₁ : u₁ (γ₁ sR₁) = 0) (hpR₁ : p₁ (γ₁ sR₁) = S.pInt) (hρR₁ : ρ₁ (γ₁ sR₁) = ρInt)
    (hρInt_pos : 0 < ρInt) (heos_int : S.pInt = idealGasPressure P.R P.m ρInt P.TInt)
    (hmatch₁_u : ‖u₁ (γ₁ sI₁)‖ = |S.u₁ 0|)
    (hmatch₁_p : p₁ (γ₁ sI₁) = S.p₁ 0) (hmatch₁_ρ : ρ₁ (γ₁ sI₁) = S.ρ₁ 0)
    (heos_in₁ : S.p₁ 0 = idealGasPressure P.R P.m (S.ρ₁ 0) (S.T₁ 0))
    (hΩ₂ : IsOpen Ω₂) (hI₂ : Convex ℝ I₂) (hγΩ₂ : ∀ s ∈ I₂, γ₂ s ∈ Ω₂)
    (hρ₂ : ∀ y ∈ Ω₂, 0 < ρ₂ y) (heos₂ : IsAdiabaticEOSOn Ω₂ diatomicGamma P.pExt P.ρExt p₂ ρ₂)
    (hu₂diff : DifferentiableOn ℝ u₂ Ω₂) (hρ₂diff : DifferentiableOn ℝ ρ₂ Ω₂)
    (heuler₂ : ∀ y ∈ Ω₂, IsSteadyCompressibleEulerAt u₂ p₂ ρ₂ y)
    (hstream₂ : IsStreamline γ₂ u₂ I₂) (hsR₂ : sR₂ ∈ I₂) (hsI₂ : sI₂ ∈ I₂)
    (huR₂ : u₂ (γ₂ sR₂) = 0) (hpR₂ : p₂ (γ₂ sR₂) = P.pExt) (hρR₂ : ρ₂ (γ₂ sR₂) = P.ρExt)
    (hρExt_pos : 0 < P.ρExt) (heos_ext : P.pExt = idealGasPressure P.R P.m P.ρExt P.TExt)
    (hmatch₂_u : ‖u₂ (γ₂ sI₂)‖ = |S.u₂ P.H|)
    (hmatch₂_p : p₂ (γ₂ sI₂) = S.p₂ P.H) (hmatch₂_ρ : ρ₂ (γ₂ sI₂) = S.ρ₂ P.H)
    (heos_in₂ : S.p₂ P.H = idealGasPressure P.R P.m (S.ρ₂ P.H) (S.T₂ P.H)) :
    HasInflowBernoulliBC P S := by
  have h1 := bernoulli_inflow_of_streamline hΩ₁ hI₁ hγΩ₁ hρ₁ heos₁ hu₁diff hρ₁diff heuler₁
    hstream₁ hsR₁ hsI₁ huR₁ hpR₁ hρR₁ hρInt_pos heos_int (by rwa [hmatch₁_p, hmatch₁_ρ])
  have h2 := bernoulli_inflow_of_streamline hΩ₂ hI₂ hγΩ₂ hρ₂ heos₂ hu₂diff hρ₂diff heuler₂
    hstream₂ hsR₂ hsI₂ huR₂ hpR₂ hρR₂ hρExt_pos heos_ext (by rwa [hmatch₂_p, hmatch₂_ρ])
  rw [hmatch₁_u, sq_abs, hmatch₁_p, hmatch₁_ρ] at h1
  rw [hmatch₂_u, sq_abs, hmatch₂_p, hmatch₂_ρ] at h2
  exact ⟨h1.1, h2.1, ρInt, hρInt_pos, heos_int, h1.2, h2.2⟩

/-- Concrete 3D solid-body rotating velocity field
$u(x_0, x_1, x_2) = (-x_1, x_0, 0)$ on `EuclideanSpace ℝ (Fin 3)` as a continuous linear map. -/
noncomputable def vortexVelCLM :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ !₂[-x 1, x 0, 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }

/-- Evaluation formula for `vortexVelCLM`. -/
@[simp, grind =]
lemma vortexVelCLM_apply (x : EuclideanSpace ℝ (Fin 3)) :
    vortexVelCLM x = !₂[-x 1, x 0, 0] := rfl

/-- Concrete 3D rotating compressible density field
$\rho(x) = (1 + (x_0^2 + x_1^2) / 7)^{5/2}$ on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def vortexDensity (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 + ((x 0) ^ 2 + (x 1) ^ 2) / 7) ^ (5 / 2 : ℝ)

/-- Concrete 3D rotating compressible pressure field
$p(x) = \rho(x)^{7/5} = (1 + (x_0^2 + x_1^2) / 7)^{7/2}$ on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def vortexPressure (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (vortexDensity x) ^ diatomicGamma

/-- Concrete 3D witness establishing joint satisfiability of `IsSteadyCompressibleEulerAt`,
`IsAdiabaticEOSOn`, and `IsStreamline` on `EuclideanSpace ℝ (Fin 3)` with nonconstant
density, nonconstant pressure, and nonzero curved flow. -/
theorem exists_3d_steadyEuler_adiabatic_streamline :
    ∃ (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (p ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3)),
      IsAdiabaticEOSOn univ diatomicGamma 1 1 p ρ ∧
      (∀ x, IsSteadyCompressibleEulerAt u p ρ x) ∧ IsStreamline γ u univ ∧ u (γ 0) ≠ 0 := by
  let u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦ vortexVelCLM x
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s ↦ Real.cos s • !₂[(1 : ℝ), 0, 0] + Real.sin s • !₂[(0 : ℝ), 1, 0]
  have hρ_pos : ∀ x, 0 < vortexDensity x := fun x ↦
    Real.rpow_pos_of_pos (by positivity) _
  have heos : IsAdiabaticEOSOn univ diatomicGamma 1 1 vortexPressure vortexDensity := by
    intro x _
    rw [vortexPressure, div_self (Real.rpow_pos_of_pos (hρ_pos x) _).ne', Real.one_rpow, div_one]
  have hpr_eq : ∀ x, vortexPressure x / vortexDensity x = 1 + ((x 0) ^ 2 + (x 1) ^ 2) / 7 := by
    intro x
    rw [vortexPressure]
    nth_rw 2 [← Real.rpow_one (vortexDensity x)]
    rw [← Real.rpow_sub (hρ_pos x), vortexDensity, ← Real.rpow_mul (by positivity)]
    rw [(by rw [diatomicGamma_eq]; norm_num : (5 / 2 : ℝ) * (diatomicGamma - 1) = 1),
      Real.rpow_one]
  have hρ_diff : ∀ x, DifferentiableAt ℝ vortexDensity x := fun x ↦ by
    have hc0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiableAt (x := x)
    have hc1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).differentiableAt (x := x)
    have hbase : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦
        1 + ((y 0) ^ 2 + (y 1) ^ 2) / 7) x := by
      simpa [div_eq_mul_inv] using
        (((hc0.pow 2).add (hc1.pow 2)).mul_const (1 / 7 : ℝ)).const_add 1
    exact hbase.rpow_const (Or.inl (by positivity))
  have heuler : ∀ x, IsSteadyCompressibleEulerAt u vortexPressure vortexDensity x := by
    intro x
    rw [isSteadyCompressibleEulerAt_iff]
    have hc0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := x)
    have hc1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt (x := x)
    have hpr_fd : HasGradientAt (fun y ↦ vortexPressure y / vortexDensity y)
        !₂[(2 / 7 : ℝ) * x 0, (2 / 7 : ℝ) * x 1, 0] x := by
      have hcomb := (((hc0.pow 2).add (hc1.pow 2)).mul_const (1 / 7 : ℝ)).const_add 1
      have hquad : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦
          1 + ((y 0) ^ 2 + (y 1) ^ 2) / 7)
          (toDual ℝ (EuclideanSpace ℝ (Fin 3)) !₂[(2 / 7 : ℝ) * x 0, (2 / 7 : ℝ) * x 1, 0]) x := by
        refine (hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
          simp [div_eq_mul_inv])).congr_fderiv ?_
        ext v; simp [toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_three]; ring
      rw [show (fun y ↦ vortexPressure y / vortexDensity y) =
        fun y ↦ 1 + ((y 0) ^ 2 + (y 1) ^ 2) / 7 from funext hpr_eq]
      exact hasGradientAt_iff_hasFDerivAt.mpr hquad
    have hgrad_p : (vortexDensity x)⁻¹ • gradient vortexPressure x = !₂[x 0, x 1, 0] := by
      rw [inv_density_smul_gradient_pressure_diatomic Filter.univ_mem
        (fun y _ ↦ hρ_pos y) heos (hρ_diff x), hpr_fd.gradient]
      ext i; fin_cases i <;> simp <;> ring
    have hgrad_p' : gradient vortexPressure x = vortexDensity x • !₂[x 0, x 1, 0] := by
      have h := congrArg (vortexDensity x • ·) hgrad_p
      rwa [smul_smul, mul_inv_cancel₀ (hρ_pos x).ne', one_smul] at h
    rw [vortexVelCLM.hasFDerivAt.fderiv, hgrad_p', ← smul_add]
    have hsum : vortexVelCLM (vortexVelCLM x) + !₂[x 0, x 1, 0] = 0 := by
      ext i; fin_cases i <;> simp [vortexVelCLM_apply]
    rw [hsum, smul_zero]
  have hstream : IsStreamline γ u univ := fun s _ ↦ by
    have hc := ((Real.hasDerivAt_cos s).smul_const (!₂[(1 : ℝ), 0, 0])).add
      ((Real.hasDerivAt_sin s).smul_const (!₂[(0 : ℝ), 1, 0]))
    refine hc.congr_deriv ?_; ext i; fin_cases i <;> simp [u, γ, vortexVelCLM_apply]
  refine ⟨u, vortexPressure, vortexDensity, γ, heos, heuler, hstream, ?_⟩
  intro hzero
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hzero
  simp [u, γ, vortexVelCLM_apply] at h1

end CompressibleBernoulli

/-! ### 2. Conservation-Law Equivalence -/

section ConservationEquivalence

/-- Inter-tube conductive heat transfer flux $q(z) = \sigma (T_1(z) - T_2(z))$ from warm rising
tube 1 to cool descending tube 2 ($q = q_2 = -q_1$). -/
noncomputable def heatTransferFlux (P : ExchangerParams) (S : ExchangerState) (z : ℝ) : ℝ :=
  P.σ * (S.T₁ z - S.T₂ z)

/-- Unfolding formula for `heatTransferFlux`. -/
lemma heatTransferFlux_def (P : ExchangerParams) (S : ExchangerState) (z : ℝ) :
    heatTransferFlux P S z = P.σ * (S.T₁ z - S.T₂ z) := rfl

/-- Evaluation formula for `heatTransferFlux`. -/
@[simp, grind =]
lemma heatTransferFlux_apply (P : ExchangerParams) (S : ExchangerState) (z : ℝ) :
    heatTransferFlux P S z = P.σ * (S.T₁ z - S.T₂ z) := rfl

/-- Mass conservation along $[0, H]$ together with the inlet flux conditions $\rho_1(0) u_1(0)
= \Phi$ and $\rho_2(H) u_2(H) = -\Phi$ forces constant mass flux $\rho_1 u_1 = \Phi$ and
$\rho_2 u_2 = -\Phi$ across the entire interval $[0, H]$. -/
theorem massFlux_eq_of_hasDerivWithinAt_zero {P : ExchangerParams} {S : ExchangerState}
    (hP : P.IsAdmissible)
    (hm₁ : ∀ z ∈ Icc 0 P.H, HasDerivWithinAt (fun x ↦ S.ρ₁ x * S.u₁ x * P.A) 0 (Icc 0 P.H) z)
    (hm₂ : ∀ z ∈ Icc 0 P.H, HasDerivWithinAt (fun x ↦ S.ρ₂ x * S.u₂ x * P.A) 0 (Icc 0 P.H) z)
    (hbc₁ : S.ρ₁ 0 * S.u₁ 0 = S.Φ) (hbc₂ : S.ρ₂ P.H * S.u₂ P.H = -S.Φ) :
    ∀ z ∈ Icc 0 P.H, S.ρ₁ z * S.u₁ z = S.Φ ∧ S.ρ₂ z * S.u₂ z = -S.Φ := by
  have hH : 0 < P.H := hP.2.2.2.1
  have hA : P.A ≠ 0 := hP.2.2.2.2.2.1.ne'
  intro z hz
  have h1 := const_on_Icc_of_hasDerivWithinAt_zero hH hm₁ z 0 hz ⟨le_rfl, hH.le⟩
  have h2 := const_on_Icc_of_hasDerivWithinAt_zero hH hm₂ z P.H hz ⟨hH.le, le_rfl⟩
  rw [hbc₁] at h1
  rw [hbc₂] at h2
  exact ⟨mul_right_cancel₀ hA h1, mul_right_cancel₀ hA h2⟩

/-- Identity $q_i / (\rho_i u_i) = -q / \Phi$ for both tubes, where $q_1 = -q$, $q_2 = q$,
$\rho_1 u_1 = \Phi$, and $\rho_2 u_2 = -\Phi$. -/
theorem heatFlux_div_massFlux {P : ExchangerParams} {S : ExchangerState} {z : ℝ}
    (h1 : S.ρ₁ z * S.u₁ z = S.Φ) (h2 : S.ρ₂ z * S.u₂ z = -S.Φ) :
    (-heatTransferFlux P S z) / (S.ρ₁ z * S.u₁ z) = -heatTransferFlux P S z / S.Φ ∧
      heatTransferFlux P S z / (S.ρ₂ z * S.u₂ z) = -heatTransferFlux P S z / S.Φ := by
  rw [h1, h2, neg_div, div_neg]
  exact ⟨rfl, rfl⟩

/-- Helper: equivalence of full momentum conservation and reduced momentum ODE for one tube
with signed mass flux `Φs` ($\Phi$ or $-\Phi$). -/
private lemma momentum_conservation_iff {H A Φs g z : ℝ} {p ρ u : ℝ → ℝ}
    (hA : A ≠ 0) (hρ_ne : ∀ x ∈ Icc 0 H, ρ x ≠ 0)
    (hflux : ∀ x ∈ Icc 0 H, ρ x * u x = Φs) (hz : z ∈ Icc 0 H) :
    HasDerivWithinAt (fun x ↦ p x * A + u x * A * ρ x * u x) (-ρ z * g * A) (Icc 0 H) z ↔
      HasDerivWithinAt (fun x ↦ p x + Φs ^ 2 / ρ x) (-ρ z * g) (Icc 0 H) z := by
  have heq : ∀ x ∈ Icc 0 H, p x + Φs ^ 2 / ρ x = (p x * A + u x * A * ρ x * u x) / A := by
    intro x hx
    have hrx := hρ_ne x hx
    have hu : u x = Φs / ρ x := by rw [← hflux x hx, mul_div_cancel_left₀ _ hrx]
    rw [hu]
    field_simp [hA, hrx]
  have heq_mul : ∀ x ∈ Icc 0 H, p x * A + u x * A * ρ x * u x = (p x + Φs ^ 2 / ρ x) * A := by
    intro x hx
    rw [heq x hx, div_mul_cancel₀ _ hA]
  constructor
  · intro hm
    have hm' := hm.div_const A
    have hd : (-ρ z * g * A) / A = -ρ z * g := by field_simp [hA]
    rw [hd] at hm'
    exact hm'.congr heq (heq z hz)
  · intro hm
    exact (hm.mul_const A).congr heq_mul (heq_mul z hz)

/-- Helper: equivalence of full energy conservation and reduced energy ODE for one tube with
signed mass flux `Φs` and heat source `q`. -/
private lemma energy_conservation_iff {R m A Φs q g H z : ℝ} {p T ρ u : ℝ → ℝ}
    (hA : A ≠ 0) (hΦ : Φs ≠ 0) (hρ_ne : ∀ x ∈ Icc 0 H, ρ x ≠ 0)
    (hp : ∀ x ∈ Icc 0 H, p x = idealGasPressure R m (ρ x) (T x))
    (hflux : ∀ x ∈ Icc 0 H, ρ x * u x = Φs) (hz : z ∈ Icc 0 H) :
    HasDerivWithinAt
        (fun x ↦ p x * A * u x +
          (idealGasInternalEnergy R m (T x) * ρ x + (1 / 2 : ℝ) * ρ x * u x ^ 2) * A * u x)
        (q - ρ z * g * A * u z) (Icc 0 H) z ↔
      HasDerivWithinAt (fun x ↦ idealGasEnthalpy R m (T x) + (1 / 2 : ℝ) * (Φs / ρ x) ^ 2)
        (q / (A * Φs) - g) (Icc 0 H) z := by
  have hAF : A * Φs ≠ 0 := mul_ne_zero hA hΦ
  have heq : ∀ x ∈ Icc 0 H,
      idealGasEnthalpy R m (T x) + (1 / 2 : ℝ) * (Φs / ρ x) ^ 2 =
        (p x * A * u x +
          (idealGasInternalEnergy R m (T x) * ρ x + (1 / 2 : ℝ) * ρ x * u x ^ 2) * A * u x) /
          (A * Φs) := by
    intro x hx
    have hrx := hρ_ne x hx
    have hu : u x = Φs / ρ x := by rw [← hflux x hx, mul_div_cancel_left₀ _ hrx]
    rw [hp x hx, hu, idealGasPressure_apply, idealGasInternalEnergy_apply, idealGasEnthalpy_apply]
    field_simp [hA, hΦ, hrx]
    ring
  have heq_mul : ∀ x ∈ Icc 0 H,
      p x * A * u x +
          (idealGasInternalEnergy R m (T x) * ρ x + (1 / 2 : ℝ) * ρ x * u x ^ 2) * A * u x =
        (A * Φs) * (idealGasEnthalpy R m (T x) + (1 / 2 : ℝ) * (Φs / ρ x) ^ 2) := by
    intro x hx
    rw [heq x hx, mul_div_cancel₀ _ hAF]
  have hd : (q - ρ z * g * A * u z) / (A * Φs) = q / (A * Φs) - g := by
    have hrz := hρ_ne z hz
    have huz : u z = Φs / ρ z := by rw [← hflux z hz, mul_div_cancel_left₀ _ hrz]
    rw [huz]
    field_simp [hA, hΦ, hrz]
  constructor
  · intro he
    have he' := he.div_const (A * Φs)
    rw [hd] at he'
    exact he'.congr heq (heq z hz)
  · intro he
    have he' := he.const_mul (A * Φs)
    have hd' : (A * Φs) * (q / (A * Φs) - g) = q - ρ z * g * A * u z := by
      rw [← hd, mul_div_cancel₀ _ hAF]
    rw [hd'] at he'
    exact he'.congr heq_mul (heq_mul z hz)

/-- Exact bidirectional equivalence between the full conservation-law system
`IsFullConservationSolution` and the reduced flux-form ODE system `IsReducedFluxSolution` under
admissible physical parameters and regular states. -/
theorem isFullConservationSolution_iff_isReducedFluxSolution
    {P : ExchangerParams} {S : ExchangerState} (hP : P.IsAdmissible) (hS : S.IsRegular P) :
    IsFullConservationSolution P S ↔ IsReducedFluxSolution P S := by
  obtain ⟨_, _, _, _, _, hA_pos, _⟩ := (ExchangerParams.isAdmissible_iff).mp hP
  obtain ⟨hΦ_pos, _, hreg⟩ := (ExchangerState.isRegular_iff).mp hS
  have hA_ne : P.A ≠ 0 := hA_pos.ne'
  have hΦ_ne : S.Φ ≠ 0 := hΦ_pos.ne'
  have hnΦ_ne : -S.Φ ≠ 0 := neg_ne_zero.mpr hΦ_ne
  rw [isFullConservationSolution_def, isReducedFluxSolution_def]
  constructor
  · intro hfull z hz
    have hρ1 : ∀ x ∈ Icc 0 P.H, S.ρ₁ x ≠ 0 := fun x hx ↦ (hreg x hx).2.2.1.ne'
    have hρ2 : ∀ x ∈ Icc 0 P.H, S.ρ₂ x ≠ 0 := fun x hx ↦ (hreg x hx).2.2.2.1.ne'
    have hp1 : ∀ x ∈ Icc 0 P.H, S.p₁ x = idealGasPressure P.R P.m (S.ρ₁ x) (S.T₁ x) :=
      fun x hx ↦ (hfull x hx).1
    have hp2 : ∀ x ∈ Icc 0 P.H, S.p₂ x = idealGasPressure P.R P.m (S.ρ₂ x) (S.T₂ x) :=
      fun x hx ↦ (hfull x hx).2.1
    have hfl1 : ∀ x ∈ Icc 0 P.H, S.ρ₁ x * S.u₁ x = S.Φ := fun x hx ↦ (hfull x hx).2.2.1
    have hfl2 : ∀ x ∈ Icc 0 P.H, S.ρ₂ x * S.u₂ x = -S.Φ := fun x hx ↦ (hfull x hx).2.2.2.1
    obtain ⟨_, _, _, _, _, _, hm₁, hm₂, he₁, he₂⟩ := hfull z hz
    have hm₂' := (momentum_conservation_iff hA_ne hρ2 hfl2 hz).mp hm₂
    simp only [neg_sq] at hm₂'
    refine ⟨hp1 z hz, hp2 z hz, hfl1 z hz, hfl2 z hz,
      (momentum_conservation_iff hA_ne hρ1 hfl1 hz).mp hm₁, hm₂', ?_, ?_⟩
    · have he1' := (energy_conservation_iff hA_ne hΦ_ne hρ1 hp1 hfl1 hz).mp he₁
      have hdv : (-P.σ * (S.T₁ z - S.T₂ z) * P.W) / (P.A * S.Φ) - P.g =
          -(P.σ * (S.T₁ z - S.T₂ z)) / S.Φ * (P.W / P.A) - P.g := by
        field_simp [hA_ne, hΦ_ne]
      rwa [hdv] at he1'
    · have he2' := (energy_conservation_iff hA_ne hnΦ_ne hρ2 hp2 hfl2 hz).mp he₂
      have hdv : (P.σ * (S.T₁ z - S.T₂ z) * P.W) / (P.A * (-S.Φ)) - P.g =
          -(P.σ * (S.T₁ z - S.T₂ z)) / S.Φ * (P.W / P.A) - P.g := by
        field_simp [hA_ne, hΦ_ne]
      have hfn : (fun x ↦ idealGasEnthalpy P.R P.m (S.T₂ x) + (1 / 2 : ℝ) * (-S.Φ / S.ρ₂ x) ^ 2) =
          fun x ↦ idealGasEnthalpy P.R P.m (S.T₂ x) + (1 / 2 : ℝ) * (S.Φ / S.ρ₂ x) ^ 2 := by
        ext x; ring
      rwa [hdv, hfn] at he2'
  · intro hred z hz
    have hρ1 : ∀ x ∈ Icc 0 P.H, S.ρ₁ x ≠ 0 := fun x hx ↦ (hreg x hx).2.2.1.ne'
    have hρ2 : ∀ x ∈ Icc 0 P.H, S.ρ₂ x ≠ 0 := fun x hx ↦ (hreg x hx).2.2.2.1.ne'
    have hp1 : ∀ x ∈ Icc 0 P.H, S.p₁ x = idealGasPressure P.R P.m (S.ρ₁ x) (S.T₁ x) :=
      fun x hx ↦ (hred x hx).1
    have hp2 : ∀ x ∈ Icc 0 P.H, S.p₂ x = idealGasPressure P.R P.m (S.ρ₂ x) (S.T₂ x) :=
      fun x hx ↦ (hred x hx).2.1
    have hfl1 : ∀ x ∈ Icc 0 P.H, S.ρ₁ x * S.u₁ x = S.Φ := fun x hx ↦ (hred x hx).2.2.1
    have hfl2 : ∀ x ∈ Icc 0 P.H, S.ρ₂ x * S.u₂ x = -S.Φ := fun x hx ↦ (hred x hx).2.2.2.1
    obtain ⟨_, _, _, _, hm₁, hm₂, he₁, he₂⟩ := hred z hz
    have hm₂' : HasDerivWithinAt (fun x ↦ S.p₂ x + (-S.Φ) ^ 2 / S.ρ₂ x) (-S.ρ₂ z * P.g)
        (Icc 0 P.H) z := by
      simpa only [neg_sq] using hm₂
    refine ⟨hp1 z hz, hp2 z hz, hfl1 z hz, hfl2 z hz, ?_, ?_,
      (momentum_conservation_iff hA_ne hρ1 hfl1 hz).mpr hm₁,
      (momentum_conservation_iff hA_ne hρ2 hfl2 hz).mpr hm₂', ?_, ?_⟩
    · exact (hasDerivWithinAt_const z (Icc 0 P.H) (S.Φ * P.A)).congr
        (fun x hx ↦ by rw [hfl1 x hx]) (by rw [hfl1 z hz])
    · exact (hasDerivWithinAt_const z (Icc 0 P.H) (-S.Φ * P.A)).congr
        (fun x hx ↦ by rw [hfl2 x hx]) (by rw [hfl2 z hz])
    · refine (energy_conservation_iff hA_ne hΦ_ne hρ1 hp1 hfl1 hz).mpr ?_
      have hdv : -(P.σ * (S.T₁ z - S.T₂ z)) / S.Φ * (P.W / P.A) - P.g =
          (-P.σ * (S.T₁ z - S.T₂ z) * P.W) / (P.A * S.Φ) - P.g := by
        field_simp [hA_ne, hΦ_ne]
      rwa [← hdv]
    · refine (energy_conservation_iff hA_ne hnΦ_ne hρ2 hp2 hfl2 hz).mpr ?_
      have hdv : -(P.σ * (S.T₁ z - S.T₂ z)) / S.Φ * (P.W / P.A) - P.g =
          (P.σ * (S.T₁ z - S.T₂ z) * P.W) / (P.A * (-S.Φ)) - P.g := by
        field_simp [hA_ne, hΦ_ne]
      have hfn : (fun x ↦ idealGasEnthalpy P.R P.m (S.T₂ x) + (1 / 2 : ℝ) * (S.Φ / S.ρ₂ x) ^ 2) =
          fun x ↦ idealGasEnthalpy P.R P.m (S.T₂ x) + (1 / 2 : ℝ) * (-S.Φ / S.ρ₂ x) ^ 2 := by
        ext x; ring
      rwa [← hdv, ← hfn]

end ConservationEquivalence

/-! ### 3. Power, Specific Power Cost, and Efficiency -/

section PowerEfficiency

/-- Total upward energy flux (power required to maintain interior temperature $T_{\mathrm{int}}$)
across the horizontal plane at height `z`. -/
noncomputable def powerAt (P : ExchangerParams) (S : ExchangerState) (z : ℝ) : ℝ :=
  (P.A * S.u₁ z * S.p₁ z +
    P.A * S.u₁ z * (idealGasInternalEnergy P.R P.m (S.T₁ z) * S.ρ₁ z +
      (1 / 2 : ℝ) * S.ρ₁ z * S.u₁ z ^ 2)) +
  (P.A * S.u₂ z * S.p₂ z +
    P.A * S.u₂ z * (idealGasInternalEnergy P.R P.m (S.T₂ z) * S.ρ₂ z +
      (1 / 2 : ℝ) * S.ρ₂ z * S.u₂ z ^ 2))

/-- Unfolding formula for `powerAt`. -/
lemma powerAt_def (P : ExchangerParams) (S : ExchangerState) (z : ℝ) :
    powerAt P S z =
      (P.A * S.u₁ z * S.p₁ z +
        P.A * S.u₁ z * (idealGasInternalEnergy P.R P.m (S.T₁ z) * S.ρ₁ z +
          (1 / 2 : ℝ) * S.ρ₁ z * S.u₁ z ^ 2)) +
      (P.A * S.u₂ z * S.p₂ z +
        P.A * S.u₂ z * (idealGasInternalEnergy P.R P.m (S.T₂ z) * S.ρ₂ z +
          (1 / 2 : ℝ) * S.ρ₂ z * S.u₂ z ^ 2)) := rfl

/-- Evaluation formula for `powerAt`. -/
@[simp, grind =]
lemma powerAt_apply (P : ExchangerParams) (S : ExchangerState) (z : ℝ) :
    powerAt P S z =
      (P.A * S.u₁ z * S.p₁ z +
        P.A * S.u₁ z * (idealGasInternalEnergy P.R P.m (S.T₁ z) * S.ρ₁ z +
          (1 / 2 : ℝ) * S.ρ₁ z * S.u₁ z ^ 2)) +
      (P.A * S.u₂ z * S.p₂ z +
        P.A * S.u₂ z * (idealGasInternalEnergy P.R P.m (S.T₂ z) * S.ρ₂ z +
          (1 / 2 : ℝ) * S.ρ₂ z * S.u₂ z ^ 2)) := rfl

/-- Total scaled inter-tube heat exchange rate $Q = \frac{W}{A} \int_0^H \sigma (T_1 - T_2)\, dz$.
-/
noncomputable def heatExchangeRate (P : ExchangerParams) (S : ExchangerState) : ℝ :=
  (P.W / P.A) * ∫ z in (0 : ℝ)..P.H, heatTransferFlux P S z

/-- Unfolding formula for `heatExchangeRate`. -/
lemma heatExchangeRate_def (P : ExchangerParams) (S : ExchangerState) :
    heatExchangeRate P S = (P.W / P.A) * ∫ z in (0 : ℝ)..P.H, heatTransferFlux P S z := rfl

/-- Evaluation formula for `heatExchangeRate`. -/
@[simp, grind =]
lemma heatExchangeRate_apply (P : ExchangerParams) (S : ExchangerState) :
    heatExchangeRate P S = (P.W / P.A) * ∫ z in (0 : ℝ)..P.H, heatTransferFlux P S z := rfl

/-- Zero-heat-exchange specific power cost $(P / (A \Phi))_{Q = 0} =
\frac{7}{2}\frac{R}{m}(T_{\mathrm{int}} - T_{\mathrm{ext}}) - g H$. -/
noncomputable def zeroHeatSpecificPower (P : ExchangerParams) : ℝ :=
  (7 / 2 : ℝ) * (P.R / P.m) * (P.TInt - P.TExt) - P.g * P.H

/-- Unfolding formula for `zeroHeatSpecificPower`. -/
lemma zeroHeatSpecificPower_def (P : ExchangerParams) :
    zeroHeatSpecificPower P =
      (7 / 2 : ℝ) * (P.R / P.m) * (P.TInt - P.TExt) - P.g * P.H := rfl

/-- Evaluation formula for `zeroHeatSpecificPower`. -/
@[simp, grind =]
lemma zeroHeatSpecificPower_apply (P : ExchangerParams) :
    zeroHeatSpecificPower P =
      (7 / 2 : ℝ) * (P.R / P.m) * (P.TInt - P.TExt) - P.g * P.H := rfl

/-- Heat exchanger efficiency $E = \frac{Q / \Phi}{\frac{7}{2}\frac{R}{m}(T_{\mathrm{int}} -
T_{\mathrm{ext}}) - g H}$. -/
noncomputable def efficiency (P : ExchangerParams) (S : ExchangerState) : ℝ :=
  (heatExchangeRate P S / S.Φ) / zeroHeatSpecificPower P

/-- Unfolding formula for `efficiency`. -/
lemma efficiency_def (P : ExchangerParams) (S : ExchangerState) :
    efficiency P S = (heatExchangeRate P S / S.Φ) / zeroHeatSpecificPower P := rfl

/-- Evaluation formula for `efficiency`. -/
@[simp, grind =]
lemma efficiency_apply (P : ExchangerParams) (S : ExchangerState) :
    efficiency P S = (heatExchangeRate P S / S.Φ) / zeroHeatSpecificPower P := rfl

/-- Efficiency expressed directly as the relative reduction in specific power cost compared to
the insulating zero-heat-exchange baseline `zeroHeatSpecificPower P`. -/
noncomputable def efficiencyFromPower (P : ExchangerParams) (S : ExchangerState) (z : ℝ) : ℝ :=
  (zeroHeatSpecificPower P - powerAt P S z / (P.A * S.Φ)) / zeroHeatSpecificPower P

/-- Unfolding formula for `efficiencyFromPower`. -/
lemma efficiencyFromPower_def (P : ExchangerParams) (S : ExchangerState) (z : ℝ) :
    efficiencyFromPower P S z =
      (zeroHeatSpecificPower P - powerAt P S z / (P.A * S.Φ)) / zeroHeatSpecificPower P := rfl

/-- Evaluation formula for `efficiencyFromPower`. -/
@[simp, grind =]
lemma efficiencyFromPower_apply (P : ExchangerParams) (S : ExchangerState) (z : ℝ) :
    efficiencyFromPower P S z =
      (zeroHeatSpecificPower P - powerAt P S z / (P.A * S.Φ)) / zeroHeatSpecificPower P := rfl

/-- Enthalpy-plus-kinetic form of `powerAt` at any height `z` where the ideal gas law and
counterflow mass flux relations hold. -/
theorem powerAt_eq_enthalpy {P : ExchangerParams} {S : ExchangerState} {z : ℝ}
    (hp₁ : S.p₁ z = idealGasPressure P.R P.m (S.ρ₁ z) (S.T₁ z))
    (hp₂ : S.p₂ z = idealGasPressure P.R P.m (S.ρ₂ z) (S.T₂ z))
    (hfl₁ : S.ρ₁ z * S.u₁ z = S.Φ) (hfl₂ : S.ρ₂ z * S.u₂ z = -S.Φ) :
    powerAt P S z = P.A * S.Φ *
      ((7 / 2 : ℝ) * (P.R / P.m) * (S.T₁ z - S.T₂ z) +
        (1 / 2 : ℝ) * (S.u₁ z ^ 2 - S.u₂ z ^ 2)) := by
  simp only [powerAt_apply, hp₁, hp₂, idealGasPressure_apply, idealGasInternalEnergy_apply]
  calc
    _ = P.A * (S.ρ₁ z * S.u₁ z) *
          ((7 / 2 : ℝ) * (P.R / P.m) * S.T₁ z + (1 / 2 : ℝ) * S.u₁ z ^ 2) +
        P.A * (S.ρ₂ z * S.u₂ z) *
          ((7 / 2 : ℝ) * (P.R / P.m) * S.T₂ z + (1 / 2 : ℝ) * S.u₂ z ^ 2) := by ring
    _ = _ := by rw [hfl₁, hfl₂]; ring

/-- Height independence of power: for admissible parameters and any full conservation solution,
`powerAt P S z` is constant across $z \in [0, H]$. -/
theorem powerAt_const_on_Icc {P : ExchangerParams} {S : ExchangerState}
    (hP : P.IsAdmissible) (hfull : IsFullConservationSolution P S)
    {z₁ z₂ : ℝ} (hz₁ : z₁ ∈ Icc 0 P.H) (hz₂ : z₂ ∈ Icc 0 P.H) :
    powerAt P S z₁ = powerAt P S z₂ := by
  refine const_on_Icc_of_hasDerivWithinAt_zero hP.2.2.2.1 (fun z hz ↦ ?_) z₁ z₂ hz₁ hz₂
  obtain ⟨_, _, hfl₁, hfl₂, _, _, _, _, he₁, he₂⟩ := hfull z hz
  have hsum := he₁.add he₂
  have hzero : (-P.σ * (S.T₁ z - S.T₂ z) * P.W - S.ρ₁ z * P.g * P.A * S.u₁ z) +
      (P.σ * (S.T₁ z - S.T₂ z) * P.W - S.ρ₂ z * P.g * P.A * S.u₂ z) = 0 := by
    calc _ = -(S.ρ₁ z * S.u₁ z + S.ρ₂ z * S.u₂ z) * P.g * P.A := by ring
    _ = 0 := by rw [hfl₁, hfl₂]; ring
  rw [hzero] at hsum
  exact hsum.congr (fun x _ ↦ by simp only [Pi.add_apply, powerAt_apply]; ring)
    (by simp only [Pi.add_apply, powerAt_apply]; ring)

/-- Integrated power formula: under admissible parameters, regular state, reduced flux equations,
inflow Bernoulli boundary conditions, and integrable inter-tube temperature difference, the power
at every $z \in [0, H]$ equals $A \Phi (\frac{7}{2}\frac{R}{m}(T_{\mathrm{int}} - T_{\mathrm{ext}})
- g H - Q / \Phi)$. -/
theorem powerAt_eq_formula {P : ExchangerParams} {S : ExchangerState}
    (hP : P.IsAdmissible) (hS : S.IsRegular P)
    (hred : IsReducedFluxSolution P S) (hbc : HasInflowBernoulliBC P S)
    (hint : IntervalIntegrable (fun z ↦ S.T₁ z - S.T₂ z) volume 0 P.H)
    {z : ℝ} (hz : z ∈ Icc 0 P.H) :
    powerAt P S z = P.A * S.Φ *
      ((7 / 2 : ℝ) * (P.R / P.m) * (P.TInt - P.TExt) - P.g * P.H -
        heatExchangeRate P S / S.Φ) := by
  obtain ⟨_, _, _, hH_pos, _, hA_pos, _⟩ := (ExchangerParams.isAdmissible_iff).mp hP
  obtain ⟨hΦ_pos, _, hreg⟩ := (ExchangerState.isRegular_iff).mp hS
  have hfull := (isFullConservationSolution_iff_isReducedFluxSolution hP hS).mpr hred
  have hH_mem : P.H ∈ Icc 0 P.H := ⟨hH_pos.le, le_rfl⟩
  have h0_mem : (0 : ℝ) ∈ Icc 0 P.H := ⟨le_rfl, hH_pos.le⟩
  rw [isReducedFluxSolution_def] at hred
  let F₁ : ℝ → ℝ := fun x ↦ idealGasEnthalpy P.R P.m (S.T₁ x) + (1 / 2 : ℝ) * (S.Φ / S.ρ₁ x) ^ 2
  let gFun : ℝ → ℝ := fun x ↦ -(P.σ * (S.T₁ x - S.T₂ x)) / S.Φ * (P.W / P.A) - P.g
  have hF₁_deriv : ∀ x ∈ Icc 0 P.H, HasDerivWithinAt F₁ (gFun x) (Icc 0 P.H) x :=
    fun x hx ↦ (hred x hx).2.2.2.2.2.2.1
  have hg_int : IntervalIntegrable gFun volume 0 P.H :=
    ((hint.const_mul (-P.σ / S.Φ * (P.W / P.A))).sub
      (intervalIntegrable_const (c := P.g))).congr (fun x _ ↦ by dsimp only [gFun]; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hH_pos.le
    (fun x hx ↦ (hF₁_deriv x hx).continuousWithinAt)
    (fun x hx ↦ (hF₁_deriv x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    hg_int
  have hint_eq : ∫ x in (0 : ℝ)..P.H, gFun x = -heatExchangeRate P S / S.Φ - P.g * P.H := by
    have hrewrite : gFun = fun x ↦
        (-1 / S.Φ * (P.W / P.A)) * (P.σ * (S.T₁ x - S.T₂ x)) - P.g := by
      ext x; dsimp only [gFun]; ring
    rw [hrewrite, intervalIntegral.integral_sub
      ((hint.const_mul P.σ).const_mul (-1 / S.Φ * (P.W / P.A))) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp only [heatExchangeRate_apply, heatTransferFlux_apply, sub_zero, smul_eq_mul]; ring
  rw [hint_eq] at hftc
  obtain ⟨hbc₁, hbc₂, _⟩ := hbc
  have hfl₁_0 := (hred 0 h0_mem).2.2.1
  have hfl₁_H := (hred P.H hH_mem).2.2.1
  have hfl₂_H := (hred P.H hH_mem).2.2.2.1
  have hF₁_0 : F₁ 0 = idealGasEnthalpy P.R P.m P.TInt := by
    dsimp only [F₁]; rw [← hfl₁_0, mul_div_cancel_left₀ _ (hreg 0 h0_mem).2.2.1.ne']; linarith
  have hF₁_H : F₁ P.H = (7 / 2 : ℝ) * (P.R / P.m) * S.T₁ P.H + (1 / 2 : ℝ) * S.u₁ P.H ^ 2 := by
    dsimp only [F₁]; rw [← hfl₁_H, mul_div_cancel_left₀ _ (hreg P.H hH_mem).2.2.1.ne',
      idealGasEnthalpy_apply]; ring
  have hF₂_H : (7 / 2 : ℝ) * (P.R / P.m) * S.T₂ P.H + (1 / 2 : ℝ) * S.u₂ P.H ^ 2 =
      idealGasEnthalpy P.R P.m P.TExt := by rw [← hbc₂, idealGasEnthalpy_apply]; ring
  rw [powerAt_const_on_Icc hP hfull hz hH_mem,
    powerAt_eq_enthalpy (hred P.H hH_mem).1 (hred P.H hH_mem).2.1 hfl₁_H hfl₂_H]
  congr 1
  rw [idealGasEnthalpy_apply] at hF₁_0 hF₂_H
  have hftc' : -(heatExchangeRate P S / S.Φ) - P.g * P.H = F₁ P.H - F₁ 0 := by
    rw [← neg_div]; exact hftc
  calc _ = ((7 / 2 : ℝ) * (P.R / P.m) * S.T₁ P.H + (1 / 2 : ℝ) * S.u₁ P.H ^ 2) -
          ((7 / 2 : ℝ) * (P.R / P.m) * S.T₂ P.H + (1 / 2 : ℝ) * S.u₂ P.H ^ 2) := by ring
    _ = F₁ P.H - (7 / 2 : ℝ) * (P.R * P.TExt / P.m) := by rw [hF₁_H, hF₂_H]
    _ = (F₁ 0 - heatExchangeRate P S / S.Φ - P.g * P.H) -
          (7 / 2 : ℝ) * (P.R * P.TExt / P.m) := by linarith [hftc']
    _ = _ := by rw [hF₁_0]; ring

/-- Corollary of `powerAt_eq_formula` assuming continuity of `S.T₁` and `S.T₂` on $[0, H]$. -/
theorem powerAt_eq_formula_of_continuousOn {P : ExchangerParams} {S : ExchangerState}
    (hP : P.IsAdmissible) (hS : S.IsRegular P)
    (hred : IsReducedFluxSolution P S) (hbc : HasInflowBernoulliBC P S)
    (hT₁ : ContinuousOn S.T₁ (Icc 0 P.H)) (hT₂ : ContinuousOn S.T₂ (Icc 0 P.H))
    {z : ℝ} (hz : z ∈ Icc 0 P.H) :
    powerAt P S z = P.A * S.Φ *
      ((7 / 2 : ℝ) * (P.R / P.m) * (P.TInt - P.TExt) - P.g * P.H -
        heatExchangeRate P S / S.Φ) :=
  powerAt_eq_formula hP hS hred hbc
    ((hT₁.sub hT₂).intervalIntegrable_of_Icc hP.2.2.2.1.le) hz

/-- Relative specific power-cost characterization of heat exchanger efficiency. -/
theorem efficiency_eq_zeroHeat_rel {P : ExchangerParams} {S : ExchangerState}
    (hP : P.IsAdmissible) (hS : S.IsRegular P)
    (hred : IsReducedFluxSolution P S) (hbc : HasInflowBernoulliBC P S)
    (hint : IntervalIntegrable (fun z ↦ S.T₁ z - S.T₂ z) volume 0 P.H)
    {z : ℝ} (hz : z ∈ Icc 0 P.H) :
    efficiencyFromPower P S z = efficiency P S := by
  have hpwr := powerAt_eq_formula hP hS hred hbc hint hz
  have hAF_ne : P.A * S.Φ ≠ 0 := mul_ne_zero hP.2.2.2.2.2.1.ne' hS.1.ne'
  rw [efficiencyFromPower_apply, efficiency_apply, hpwr, mul_div_cancel_left₀ _ hAF_ne,
    zeroHeatSpecificPower_apply]
  congr 1; ring

/-- When $P > 0$ and $Q > 0$ alongside admissibility, regularity, and the reduced ODE with
inflow Bernoulli BCs, the zero-heat specific power cost is positive and the efficiency lies in
$(0, 1)$. -/
theorem efficiency_mem_Ioo {P : ExchangerParams} {S : ExchangerState}
    (hP : P.IsAdmissible) (hS : S.IsRegular P)
    (hred : IsReducedFluxSolution P S) (hbc : HasInflowBernoulliBC P S)
    (hint : IntervalIntegrable (fun z ↦ S.T₁ z - S.T₂ z) volume 0 P.H)
    (hpwr : 0 < powerAt P S P.H) (hQ : 0 < heatExchangeRate P S) :
    0 < zeroHeatSpecificPower P ∧ efficiency P S ∈ Ioo 0 1 := by
  have hformula := powerAt_eq_formula hP hS hred hbc hint ⟨hP.2.2.2.1.le, le_rfl⟩
  rw [← zeroHeatSpecificPower_apply] at hformula
  have hAF : 0 < P.A * S.Φ := mul_pos hP.2.2.2.2.2.1 hS.1
  have hdiff_pos : 0 < zeroHeatSpecificPower P - heatExchangeRate P S / S.Φ := by nlinarith
  have hQΦ_pos : 0 < heatExchangeRate P S / S.Φ := div_pos hQ hS.1
  have hzero_pos : 0 < zeroHeatSpecificPower P := by linarith
  exact ⟨hzero_pos, by rw [efficiency_apply]; exact div_pos hQΦ_pos hzero_pos,
    by rw [efficiency_apply, div_lt_one hzero_pos]; linarith⟩

end PowerEfficiency

/-! ### 4. Nondimensionalization Equivalence, Scale Height, and Efficiency -/

section Nondimensionalization

/-- Adiabatic atmospheric scale height $H_{\mathrm{atm}} = R T_{\mathrm{ext}} / (m g)$. -/
noncomputable def adiabaticScaleHeight (P : ExchangerParams) : ℝ :=
  P.R * P.TExt / (P.m * P.g)

/-- Unfolding formula for `adiabaticScaleHeight`. -/
lemma adiabaticScaleHeight_def (P : ExchangerParams) :
    adiabaticScaleHeight P = P.R * P.TExt / (P.m * P.g) := rfl

/-- Evaluation formula for `adiabaticScaleHeight`. -/
@[simp, grind =]
lemma adiabaticScaleHeight_apply (P : ExchangerParams) :
    adiabaticScaleHeight P = P.R * P.TExt / (P.m * P.g) := rfl

/-- Scale-height identity: $g' = H / (R T_{\mathrm{ext}} / (m g))$. -/
theorem dimless_g'_eq_height_div_scaleHeight (P : ExchangerParams) :
    P.toDimensionless.g' = P.H / adiabaticScaleHeight P := by
  rw [ExchangerParams.toDimensionless_g', adiabaticScaleHeight_apply]
  by_cases hm : P.m = 0
  · simp [hm]
  by_cases hg : P.g = 0
  · simp [hg]
  by_cases hRT : P.R * P.TExt = 0
  · simp [hRT]
  field_simp [hm, hg, hRT]

/-- Dimensionless heat exchange rate $Q' = \int_0^1 \sigma' (T_1'(z') - T_2'(z'))\, dz'$. -/
noncomputable def dimlessHeatExchangeRate (D : DimensionlessParams) (S : DimlessState) : ℝ :=
  ∫ z' in (0 : ℝ)..1, D.σ' * (S.T₁ z' - S.T₂ z')

/-- Unfolding formula for `dimlessHeatExchangeRate`. -/
lemma dimlessHeatExchangeRate_def (D : DimensionlessParams) (S : DimlessState) :
    dimlessHeatExchangeRate D S = ∫ z' in (0 : ℝ)..1, D.σ' * (S.T₁ z' - S.T₂ z') := rfl

/-- Evaluation formula for `dimlessHeatExchangeRate`. -/
@[simp, grind =]
lemma dimlessHeatExchangeRate_apply (D : DimensionlessParams) (S : DimlessState) :
    dimlessHeatExchangeRate D S = ∫ z' in (0 : ℝ)..1, D.σ' * (S.T₁ z' - S.T₂ z') := rfl

/-- Dimensionless zero-heat specific power cost $\frac{7}{2}(T_{\mathrm{int}}' - 1) - g'$. -/
noncomputable def dimlessZeroHeatPower (D : DimensionlessParams) : ℝ :=
  (7 / 2 : ℝ) * (D.TInt' - 1) - D.g'

/-- Unfolding formula for `dimlessZeroHeatPower`. -/
lemma dimlessZeroHeatPower_def (D : DimensionlessParams) :
    dimlessZeroHeatPower D = (7 / 2 : ℝ) * (D.TInt' - 1) - D.g' := rfl

/-- Evaluation formula for `dimlessZeroHeatPower`. -/
@[simp, grind =]
lemma dimlessZeroHeatPower_apply (D : DimensionlessParams) :
    dimlessZeroHeatPower D = (7 / 2 : ℝ) * (D.TInt' - 1) - D.g' := rfl

/-- Dimensionless heat exchanger efficiency
$E' = \frac{Q' / \Phi'}{\frac{7}{2}(T_{\mathrm{int}}' - 1) - g'}$. -/
noncomputable def dimlessEfficiency (D : DimensionlessParams) (S : DimlessState) : ℝ :=
  (dimlessHeatExchangeRate D S / S.Φ) / dimlessZeroHeatPower D

/-- Unfolding formula for `dimlessEfficiency`. -/
lemma dimlessEfficiency_def (D : DimensionlessParams) (S : DimlessState) :
    dimlessEfficiency D S = (dimlessHeatExchangeRate D S / S.Φ) / dimlessZeroHeatPower D := rfl

/-- Evaluation formula for `dimlessEfficiency`. -/
@[simp, grind =]
lemma dimlessEfficiency_apply (D : DimensionlessParams) (S : DimlessState) :
    dimlessEfficiency D S = (dimlessHeatExchangeRate D S / S.Φ) / dimlessZeroHeatPower D := rfl

/-- Helper: scale `HasDerivWithinAt` on `[0, H]` to `[0, 1]` via `z' ↦ H * z'`. -/
private lemma hasDerivWithinAt_comp_mul_Icc {H d z' : ℝ} {f : ℝ → ℝ} (hH : 0 < H)
    (hf : HasDerivWithinAt f d (Icc 0 H) (H * z')) :
    HasDerivWithinAt (fun x' ↦ f (H * x')) (H * d) (Icc 0 1) z' := by
  have hmaps : MapsTo (fun x' ↦ H * x') (Icc 0 1) (Icc 0 H) :=
    fun x' hx' ↦ ⟨mul_nonneg hH.le hx'.1, by nlinarith [hx'.2]⟩
  have hlin : HasDerivWithinAt (fun x' ↦ H * x') H (Icc 0 1) z' := by
    simpa using (hasDerivWithinAt_id z' (Icc 0 1)).const_mul H
  have hc := hf.comp z' hlin hmaps
  rw [mul_comm d H] at hc
  exact hc.congr (fun _ _ ↦ rfl) rfl

/-- Helper: unscale `HasDerivWithinAt` from `[0, 1]` to `[0, H]` via `z ↦ z / H`. -/
private lemma hasDerivWithinAt_of_comp_mul_Icc {H d z : ℝ} {f : ℝ → ℝ} (hH : 0 < H)
    (hf : HasDerivWithinAt (fun x' ↦ f (H * x')) d (Icc 0 1) (z / H)) :
    HasDerivWithinAt f (d / H) (Icc 0 H) z := by
  have hmaps : MapsTo (fun x ↦ x / H) (Icc 0 H) (Icc 0 1) :=
    fun x hx ↦ ⟨div_nonneg hx.1 hH.le, (div_le_one hH).mpr hx.2⟩
  have hlin : HasDerivWithinAt (fun x ↦ x / H) H⁻¹ (Icc 0 H) z := by
    simpa using (hasDerivWithinAt_id z (Icc 0 H)).div_const H
  have hc := hf.comp z hlin hmaps
  rw [← div_eq_mul_inv] at hc
  exact hc.congr (fun x _ ↦ by dsimp; rw [mul_div_cancel₀ _ hH.ne'])
    (by dsimp; rw [mul_div_cancel₀ _ hH.ne'])

/-- Helper: equivalence of scaled derivatives under $g(H x') = s f(x')$ with $d_1 = H d_2 / s$. -/
private lemma hasDerivWithinAt_scaled_iff {H s d₁ d₂ z : ℝ} (hH : 0 < H) (hs : s ≠ 0)
    {f g : ℝ → ℝ} (hfg : ∀ x', g (H * x') = s * f x') (hd : d₁ = (H * d₂) / s) :
    HasDerivWithinAt f d₁ (Icc 0 1) (z / H) ↔ HasDerivWithinAt g d₂ (Icc 0 H) z := by
  have hmul : H * (z / H) = z := mul_div_cancel₀ z hH.ne'
  have hgf : ∀ x', f x' = (1 / s) * g (H * x') := fun x' ↦ by rw [hfg x']; field_simp [hs]
  constructor
  · intro hf
    have hsf : HasDerivWithinAt (fun x' ↦ g (H * x')) (s * d₁) (Icc 0 1) (z / H) :=
      (hf.const_mul s).congr (fun x' _ ↦ hfg x') (hfg (z / H))
    have hf' := hasDerivWithinAt_of_comp_mul_Icc hH hsf
    rwa [(by rw [hd]; field_simp [hH.ne', hs] : s * d₁ / H = d₂)] at hf'
  · intro hg
    have hg_at : HasDerivWithinAt g d₂ (Icc 0 H) (H * (z / H)) := by rwa [hmul]
    have hg' := ((hasDerivWithinAt_comp_mul_Icc hH hg_at).const_mul (1 / s)).congr
      (fun x' _ ↦ hgf x') (hgf (z / H))
    rwa [(by rw [hd]; field_simp [hs] : (1 / s) * (H * d₂) = d₁)] at hg'

/-- Helper: characteristic speed $u_{\mathrm{char}} = \sqrt{R T_{\mathrm{ext}} / m}$ properties
under `ExchangerParams.IsAdmissible`. -/
private lemma charSpeed_props {P : ExchangerParams} (hP : P.IsAdmissible) :
    0 < Real.sqrt (P.R * P.TExt / P.m) ∧
      (Real.sqrt (P.R * P.TExt / P.m)) ^ 2 = P.R * P.TExt / P.m ∧
      P.pExt = P.ρExt * (Real.sqrt (P.R * P.TExt / P.m)) ^ 2 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, heos⟩ := (ExchangerParams.isAdmissible_iff).mp hP
  have hc2 : 0 < P.R * P.TExt / P.m := by
    have := (ExchangerParams.isAdmissible_iff).mp hP
    positivity
  have hsq : (Real.sqrt (P.R * P.TExt / P.m)) ^ 2 = P.R * P.TExt / P.m := Real.sq_sqrt hc2.le
  rw [idealGasPressure_apply] at heos
  exact ⟨Real.sqrt_pos.mpr hc2, hsq, by rw [hsq]; exact heos⟩

/-- Nondimensionalization preserves positivity regularity for admissible parameters. -/
theorem ExchangerState.isRegular_toDimless {P : ExchangerParams} {S : ExchangerState}
    (hP : P.IsAdmissible) (hS : S.IsRegular P) : (S.toDimless P).IsRegular := by
  obtain ⟨_, _, _, hH, _, _, _, hTExt, _, _, hpExt, hρExt, _⟩ :=
    (ExchangerParams.isAdmissible_iff).mp hP
  obtain ⟨hu_pos, _⟩ := charSpeed_props hP
  obtain ⟨hΦ, hpInt, hreg⟩ := (ExchangerState.isRegular_iff).mp hS
  rw [DimlessState.isRegular_iff]
  refine ⟨div_pos hΦ (mul_pos hρExt hu_pos), div_pos hpInt hpExt, fun z' hz' ↦ ?_⟩
  obtain ⟨hT1, hT2, hρ1, hρ2, hp1, hp2, _⟩ :=
    hreg (P.H * z') ⟨mul_nonneg hH.le hz'.1, by nlinarith [hz'.2]⟩
  exact ⟨div_pos hT1 hTExt, div_pos hT2 hTExt, div_pos hρ1 hρExt, div_pos hρ2 hρExt,
    div_pos hp1 hpExt, div_pos hp2 hpExt⟩

/-- Full equivalence of regularity under `ExchangerParams.IsAdmissible` and the counterflow mass
flux relation $\rho_1 u_1 = \Phi$, $\rho_2 u_2 = -\Phi$. -/
theorem ExchangerState.isRegular_toDimless_iff {P : ExchangerParams} {S : ExchangerState}
    (hP : P.IsAdmissible)
    (hflux : ∀ z ∈ Icc 0 P.H, S.ρ₁ z * S.u₁ z = S.Φ ∧ S.ρ₂ z * S.u₂ z = -S.Φ) :
    (S.toDimless P).IsRegular ↔ S.IsRegular P := by
  refine ⟨fun hD ↦ ?_, fun hS ↦ S.isRegular_toDimless hP hS⟩
  obtain ⟨_, _, _, hH, _, _, _, hTExt, _, _, hpExt, hρExt, _⟩ :=
    (ExchangerParams.isAdmissible_iff).mp hP
  obtain ⟨hu_pos, _⟩ := charSpeed_props hP
  obtain ⟨hΦ', hpInt', hreg'⟩ := (DimlessState.isRegular_iff).mp hD
  have hΦ : 0 < S.Φ := (div_pos_iff_of_pos_right (mul_pos hρExt hu_pos)).mp hΦ'
  rw [ExchangerState.isRegular_iff]
  refine ⟨hΦ, (div_pos_iff_of_pos_right hpExt).mp hpInt', fun z hz ↦ ?_⟩
  have hmul : P.H * (z / P.H) = z := mul_div_cancel₀ z hH.ne'
  obtain ⟨hT1, hT2, hρ1, hρ2, hp1, hp2⟩ :=
    hreg' (z / P.H) ⟨div_nonneg hz.1 hH.le, (div_le_one hH).mpr hz.2⟩
  simp only [ExchangerState.toDimless_T₁, ExchangerState.toDimless_T₂,
    ExchangerState.toDimless_ρ₁, ExchangerState.toDimless_ρ₂,
    ExchangerState.toDimless_p₁, ExchangerState.toDimless_p₂, hmul]
    at hT1 hT2 hρ1 hρ2 hp1 hp2
  have hρ1' := (div_pos_iff_of_pos_right hρExt).mp hρ1
  have hρ2' := (div_pos_iff_of_pos_right hρExt).mp hρ2
  obtain ⟨hf1, hf2⟩ := hflux z hz
  exact ⟨(div_pos_iff_of_pos_right hTExt).mp hT1, (div_pos_iff_of_pos_right hTExt).mp hT2,
    hρ1', hρ2', (div_pos_iff_of_pos_right hpExt).mp hp1, (div_pos_iff_of_pos_right hpExt).mp hp2,
    (mul_pos_iff_of_pos_left hρ1').mp (by rwa [hf1]),
    (mul_neg_iff.mp (by rw [hf2]; linarith : S.ρ₂ z * S.u₂ z < 0)).elim
      (·.2) (fun h ↦ absurd h.1 hρ2'.not_gt)⟩

/-- Helper: equivalence of dimensional and dimensionless ideal gas law. -/
private lemma idealGas_toDimless_iff {P : ExchangerParams} (hP : P.IsAdmissible) {p T ρ : ℝ} :
    p / P.pExt = (T / P.TExt) * (ρ / P.ρExt) ↔ p = idealGasPressure P.R P.m ρ T := by
  obtain ⟨_, hm, _, _, _, _, _, hTExt, _, _, hpExt, hρExt, heos⟩ :=
    (ExchangerParams.isAdmissible_iff).mp hP
  rw [idealGasPressure_apply] at heos ⊢
  constructor <;> intro h
  · rw [(div_eq_iff hpExt.ne').mp h, heos]; field_simp [hTExt.ne', hρExt.ne', hm.ne']
  · rw [h, heos]; field_simp [hTExt.ne', hρExt.ne', hm.ne']

/-- Helper: equivalence of dimensional and dimensionless momentum ODE for one tube. -/
private lemma momentumODE_toDimless_iff {P : ExchangerParams} {S : ExchangerState}
    (hP : P.IsAdmissible) {p ρ : ℝ → ℝ} {z : ℝ} :
    HasDerivWithinAt (fun x' ↦ p (P.H * x') / P.pExt +
        (S.Φ / (P.ρExt * Real.sqrt (P.R * P.TExt / P.m))) ^ 2 / (ρ (P.H * x') / P.ρExt))
      (-(ρ (P.H * (z / P.H)) / P.ρExt) * P.toDimensionless.g') (Icc 0 1) (z / P.H) ↔
      HasDerivWithinAt (fun x ↦ p x + S.Φ ^ 2 / ρ x) (-ρ z * P.g) (Icc 0 P.H) z := by
  obtain ⟨_, hm, _, hH, _, _, _, hTExt, _, _, hpExt, hρExt, _⟩ :=
    (ExchangerParams.isAdmissible_iff).mp hP
  obtain ⟨_, huc2, hp_char⟩ := charSpeed_props hP
  have hmul : P.H * (z / P.H) = z := mul_div_cancel₀ z hH.ne'
  have hc2_pos : 0 < P.R * P.TExt / P.m := by positivity
  refine hasDerivWithinAt_scaled_iff hH hpExt.ne' (fun x' ↦ ?_) ?_
  · simp only [div_pow, mul_pow, huc2]
    rw [hp_char, huc2]; field_simp [hρExt.ne', hTExt.ne', hm.ne', hc2_pos.ne']
  · rw [hmul, ExchangerParams.toDimensionless_g', hp_char, huc2]
    field_simp [hH.ne', hρExt.ne', hc2_pos.ne']

/-- Helper: equivalence of dimensional and dimensionless energy ODE for one tube. -/
private lemma energyODE_toDimless_iff {P : ExchangerParams} {S : ExchangerState}
    (hP : P.IsAdmissible) (hΦ_pos : 0 < S.Φ) {T ρ : ℝ → ℝ} {z : ℝ} :
    HasDerivWithinAt
        (fun x' ↦ (7 / 2 : ℝ) * (T (P.H * x') / P.TExt) +
          (1 / 2 : ℝ) * ((S.Φ / (P.ρExt * Real.sqrt (P.R * P.TExt / P.m))) /
            (ρ (P.H * x') / P.ρExt)) ^ 2)
        (-(P.toDimensionless.σ' / (S.toDimless P).Φ) *
          (S.T₁ (P.H * (z / P.H)) / P.TExt - S.T₂ (P.H * (z / P.H)) / P.TExt) -
          P.toDimensionless.g') (Icc 0 1) (z / P.H) ↔
      HasDerivWithinAt (fun x ↦ idealGasEnthalpy P.R P.m (T x) + (1 / 2 : ℝ) * (S.Φ / ρ x) ^ 2)
        (-(P.σ * (S.T₁ z - S.T₂ z)) / S.Φ * (P.W / P.A) - P.g) (Icc 0 P.H) z := by
  obtain ⟨hR, hm, _, hH, _, hA, _, hTExt, _, _, _, hρExt, _⟩ :=
    (ExchangerParams.isAdmissible_iff).mp hP
  obtain ⟨hu_pos, huc2, hp_char⟩ := charSpeed_props hP
  have hmul : P.H * (z / P.H) = z := mul_div_cancel₀ z hH.ne'
  have hc2_pos : 0 < P.R * P.TExt / P.m := by positivity
  refine hasDerivWithinAt_scaled_iff hH hc2_pos.ne' (fun x' ↦ ?_) ?_
  · rw [idealGasEnthalpy_apply]; simp only [div_pow, mul_pow, huc2]
    field_simp [hTExt.ne', hρExt.ne', hm.ne', hc2_pos.ne']
  · rw [hmul, ExchangerParams.toDimensionless_σ', ExchangerParams.toDimensionless_g',
      ExchangerState.toDimless_Φ, hp_char, huc2]
    field_simp [hH.ne', hA.ne', hTExt.ne', hρExt.ne', hΦ_pos.ne', hu_pos.ne', hm.ne', hR.ne']

/-- Bidirectional ODE equivalence between `IsDimlessODE` on `S.toDimless P` and
`IsReducedFluxSolution` on `S` under admissible parameters, regularity, and counterflow mass
fluxes. -/
theorem isDimlessODE_toDimless_iff {P : ExchangerParams} {S : ExchangerState}
    (hP : P.IsAdmissible) (hS : S.IsRegular P)
    (hflux : ∀ z ∈ Icc 0 P.H, S.ρ₁ z * S.u₁ z = S.Φ ∧ S.ρ₂ z * S.u₂ z = -S.Φ) :
    IsDimlessODE P.toDimensionless (S.toDimless P) ↔ IsReducedFluxSolution P S := by
  have hH : 0 < P.H := hP.2.2.2.1
  have hΦ : 0 < S.Φ := hS.1
  rw [isDimlessODE_def, isReducedFluxSolution_def]
  constructor
  · intro hdim z hz
    have hmul : P.H * (z / P.H) = z := mul_div_cancel₀ z hH.ne'
    obtain ⟨hp1, hp2, hm1, hm2, he1, he2⟩ :=
      hdim (z / P.H) ⟨div_nonneg hz.1 hH.le, (div_le_one hH).mpr hz.2⟩
    simp only [ExchangerState.toDimless_p₁, ExchangerState.toDimless_p₂,
      ExchangerState.toDimless_T₁, ExchangerState.toDimless_T₂,
      ExchangerState.toDimless_ρ₁, ExchangerState.toDimless_ρ₂, hmul] at hp1 hp2
    exact ⟨(idealGas_toDimless_iff hP).mp hp1, (idealGas_toDimless_iff hP).mp hp2,
      (hflux z hz).1, (hflux z hz).2,
      (momentumODE_toDimless_iff hP).mp hm1, (momentumODE_toDimless_iff hP).mp hm2,
      (energyODE_toDimless_iff hP hΦ).mp he1, (energyODE_toDimless_iff hP hΦ).mp he2⟩
  · intro hred z' hz'
    have hz : P.H * z' ∈ Icc 0 P.H := ⟨mul_nonneg hH.le hz'.1, by nlinarith [hz'.2]⟩
    have hdiv : (P.H * z') / P.H = z' := mul_div_cancel_left₀ z' hH.ne'
    obtain ⟨hp1, hp2, _, _, hm1, hm2, he1, he2⟩ := hred (P.H * z') hz
    have hm1' := (momentumODE_toDimless_iff hP (p := S.p₁) (ρ := S.ρ₁) (z := P.H * z')).mpr hm1
    have hm2' := (momentumODE_toDimless_iff hP (p := S.p₂) (ρ := S.ρ₂) (z := P.H * z')).mpr hm2
    have he1' := (energyODE_toDimless_iff hP hΦ (T := S.T₁) (ρ := S.ρ₁) (z := P.H * z')).mpr he1
    have he2' := (energyODE_toDimless_iff hP hΦ (T := S.T₂) (ρ := S.ρ₂) (z := P.H * z')).mpr he2
    rw [hdiv] at hm1' hm2' he1' he2'
    exact ⟨(idealGas_toDimless_iff hP).mpr hp1, (idealGas_toDimless_iff hP).mpr hp2,
      hm1', hm2', he1', he2'⟩

/-- Forward direction of `isDimlessODE_toDimless_iff` directly from `IsReducedFluxSolution`. -/
theorem isDimlessODE_toDimless_of_isReducedFluxSolution {P : ExchangerParams}
    {S : ExchangerState} (hP : P.IsAdmissible) (hS : S.IsRegular P)
    (hred : IsReducedFluxSolution P S) :
    IsDimlessODE P.toDimensionless (S.toDimless P) :=
  (isDimlessODE_toDimless_iff hP hS fun z hz ↦
    ⟨(hred z hz).2.2.1, (hred z hz).2.2.2.1⟩).mpr hred

/-- Helper: equivalence of dimensional and dimensionless stagnation enthalpy boundary conditions. -/
private lemma bernoulliBC_toDimless_iff {P : ExchangerParams} (hP : P.IsAdmissible)
    (T ρ u Φs TRes : ℝ) (hρ : ρ ≠ 0) (hflux : ρ * u = Φs) :
    (7 / 2 : ℝ) * (T / P.TExt) +
        (1 / 2 : ℝ) * ((|Φs| / (P.ρExt * Real.sqrt (P.R * P.TExt / P.m))) / (ρ / P.ρExt)) ^ 2 =
        (7 / 2 : ℝ) * (TRes / P.TExt) ↔
      (1 / 2 : ℝ) * u ^ 2 + idealGasEnthalpy P.R P.m T = idealGasEnthalpy P.R P.m TRes := by
  obtain ⟨hR, hm, _, _, _, _, _, hTExt, _, _, _, hρExt, _⟩ :=
    (ExchangerParams.isAdmissible_iff).mp hP
  obtain ⟨_, huc2, _⟩ := charSpeed_props hP
  have hc2_pos : 0 < P.R * P.TExt / P.m := by positivity
  have hu : u = Φs / ρ := by rw [← hflux, mul_div_cancel_left₀ _ hρ]
  have hmul : ((7 / 2 : ℝ) * (T / P.TExt) +
        (1 / 2 : ℝ) * ((|Φs| / (P.ρExt * Real.sqrt (P.R * P.TExt / P.m))) /
          (ρ / P.ρExt)) ^ 2) * (P.R * P.TExt / P.m) =
      (1 / 2 : ℝ) * u ^ 2 + idealGasEnthalpy P.R P.m T := by
    rw [hu, idealGasEnthalpy_apply]; simp only [div_pow, mul_pow, huc2, sq_abs]
    field_simp [hTExt.ne', hρExt.ne', hm.ne', hR.ne']; ring
  have hrhs : (7 / 2 : ℝ) * (TRes / P.TExt) * (P.R * P.TExt / P.m) =
      idealGasEnthalpy P.R P.m TRes := by
    rw [idealGasEnthalpy_apply]; field_simp [hTExt.ne', hm.ne']
  constructor <;> intro h
  · have h' := congrArg (· * (P.R * P.TExt / P.m)) h; rwa [hmul, hrhs] at h'
  · exact mul_right_cancel₀ hc2_pos.ne' (by rw [hmul, hrhs, h])

/-- Bidirectional boundary-condition equivalence between `HasDimlessBC` and
`HasInflowBernoulliBC ∧ HasOutflowPressureBC` under ambient pressure identification `P.p0 = P.pExt`
and inlet mass-flux relations. -/
theorem hasDimlessBC_toDimless_iff {P : ExchangerParams} {S : ExchangerState}
    (hP : P.IsAdmissible) (hS : S.IsRegular P) (hp0 : P.p0 = P.pExt)
    (hflux₀ : S.ρ₁ 0 * S.u₁ 0 = S.Φ) (hfluxH : S.ρ₂ P.H * S.u₂ P.H = -S.Φ) :
    HasDimlessBC P.toDimensionless (S.toDimless P) ↔
      HasInflowBernoulliBC P S ∧ HasOutflowPressureBC P S := by
  obtain ⟨hR, hm, _, hH, _, _, _, hTExt, hTInt, _, hpExt, hρExt, _⟩ :=
    (ExchangerParams.isAdmissible_iff).mp hP
  obtain ⟨_, huc2, hp_char⟩ := charSpeed_props hP
  obtain ⟨hΦ_pos, _, hreg⟩ := (ExchangerState.isRegular_iff).mp hS
  have hTInt_pos : 0 < P.TInt := hTExt.trans hTInt
  have hρ₁0_pos : 0 < S.ρ₁ 0 := (hreg 0 ⟨le_rfl, hH.le⟩).2.2.1
  have hρ₂H_pos : 0 < S.ρ₂ P.H := (hreg P.H ⟨hH.le, le_rfl⟩).2.2.2.1
  have hbc1_iff : (7 / 2 : ℝ) * (S.toDimless P).T₁ 0 +
      (1 / 2 : ℝ) * ((S.toDimless P).Φ / (S.toDimless P).ρ₁ 0) ^ 2 =
      (7 / 2 : ℝ) * P.toDimensionless.TInt' ↔
      (1 / 2 : ℝ) * S.u₁ 0 ^ 2 + idealGasEnthalpy P.R P.m (S.T₁ 0) =
        idealGasEnthalpy P.R P.m P.TInt := by
    simpa [ExchangerState.toDimless_T₁, ExchangerState.toDimless_Φ, ExchangerState.toDimless_ρ₁,
      ExchangerParams.toDimensionless_TInt', abs_of_pos hΦ_pos] using
      bernoulliBC_toDimless_iff hP (S.T₁ 0) (S.ρ₁ 0) (S.u₁ 0) S.Φ P.TInt hρ₁0_pos.ne' hflux₀
  have hbc2_iff : (7 / 2 : ℝ) * (S.toDimless P).T₂ 1 +
      (1 / 2 : ℝ) * ((S.toDimless P).Φ / (S.toDimless P).ρ₂ 1) ^ 2 = 7 / 2 ↔
      (1 / 2 : ℝ) * S.u₂ P.H ^ 2 + idealGasEnthalpy P.R P.m (S.T₂ P.H) =
        idealGasEnthalpy P.R P.m P.TExt := by
    simpa [ExchangerState.toDimless_T₂, ExchangerState.toDimless_Φ, ExchangerState.toDimless_ρ₂,
      div_self hTExt.ne', abs_neg, abs_of_pos hΦ_pos] using
      bernoulliBC_toDimless_iff hP (S.T₂ P.H) (S.ρ₂ P.H) (S.u₂ P.H) (-S.Φ) P.TExt
        hρ₂H_pos.ne' hfluxH
  have had1_iff :
      (S.toDimless P).p₁ 0 / (S.toDimless P).ρ₁ 0 ^ diatomicGamma =
          (S.toDimless P).pInt / ((S.toDimless P).pInt / P.toDimensionless.TInt') ^ diatomicGamma ↔
        ∃ ρInt : ℝ, 0 < ρInt ∧ S.pInt = idealGasPressure P.R P.m ρInt P.TInt ∧
          S.p₁ 0 / S.ρ₁ 0 ^ diatomicGamma = S.pInt / ρInt ^ diatomicGamma := by
    let ρInt₀ : ℝ := S.pInt / (P.R * P.TInt / P.m)
    have hρInt₀_pos : 0 < ρInt₀ := by dsimp [ρInt₀]; positivity
    have hρInt₀_eq : S.pInt = idealGasPressure P.R P.m ρInt₀ P.TInt := by
      rw [idealGasPressure_apply]; dsimp [ρInt₀]; field_simp [hR.ne', hTInt_pos.ne', hm.ne']
    have hρInt₀_ratio : ρInt₀ / P.ρExt = (S.toDimless P).pInt / P.toDimensionless.TInt' := by
      rw [ExchangerState.toDimless_pInt, ExchangerParams.toDimensionless_TInt']
      dsimp [ρInt₀]; rw [hp_char, huc2]
      field_simp [hR.ne', hTExt.ne', hTInt_pos.ne', hρExt.ne', hm.ne']
    have hρE_pow : P.ρExt ^ diatomicGamma ≠ 0 := (Real.rpow_pos_of_pos hρExt _).ne'
    have hscale : (S.toDimless P).p₁ 0 / (S.toDimless P).ρ₁ 0 ^ diatomicGamma =
        (S.p₁ 0 / S.ρ₁ 0 ^ diatomicGamma) * (P.ρExt ^ diatomicGamma / P.pExt) := by
      rw [ExchangerState.toDimless_p₁, ExchangerState.toDimless_ρ₁, mul_zero,
        Real.div_rpow hρ₁0_pos.le hρExt.le]
      field_simp [hpExt.ne', hρE_pow, (Real.rpow_pos_of_pos hρ₁0_pos _).ne']
    have hscale_res : (S.toDimless P).pInt /
          ((S.toDimless P).pInt / P.toDimensionless.TInt') ^ diatomicGamma =
        (S.pInt / ρInt₀ ^ diatomicGamma) * (P.ρExt ^ diatomicGamma / P.pExt) := by
      rw [← hρInt₀_ratio, ExchangerState.toDimless_pInt, Real.div_rpow hρInt₀_pos.le hρExt.le]
      field_simp [hpExt.ne', hρE_pow, (Real.rpow_pos_of_pos hρInt₀_pos _).ne']
    have hfac_pos : P.ρExt ^ diatomicGamma / P.pExt ≠ 0 := by positivity
    constructor
    · intro h; rw [hscale, hscale_res] at h
      exact ⟨ρInt₀, hρInt₀_pos, hρInt₀_eq, mul_right_cancel₀ hfac_pos h⟩
    · rintro ⟨ρInt, _, hpeos, hEq⟩
      have hρ_eq : ρInt = ρInt₀ := by
        rw [idealGasPressure_apply] at hpeos; dsimp [ρInt₀]; rw [hpeos]
        field_simp [hR.ne', hTInt_pos.ne', hm.ne']
      rw [hscale, hscale_res, ← hρ_eq, hEq]
  have had2_iff :
      (S.toDimless P).p₂ 1 / (S.toDimless P).ρ₂ 1 ^ diatomicGamma = 1 ↔
        S.p₂ P.H / S.ρ₂ P.H ^ diatomicGamma = P.pExt / P.ρExt ^ diatomicGamma := by
    rw [ExchangerState.toDimless_p₂, ExchangerState.toDimless_ρ₂, mul_one,
      Real.div_rpow hρ₂H_pos.le hρExt.le]
    have hden_ne : (P.pExt / P.ρExt ^ diatomicGamma) ≠ 0 :=
      (div_pos hpExt (Real.rpow_pos_of_pos hρExt _)).ne'
    have hrew : (S.p₂ P.H / P.pExt) / (S.ρ₂ P.H ^ diatomicGamma / P.ρExt ^ diatomicGamma) =
        (S.p₂ P.H / S.ρ₂ P.H ^ diatomicGamma) / (P.pExt / P.ρExt ^ diatomicGamma) := by
      field_simp [hpExt.ne', (Real.rpow_pos_of_pos hρExt _).ne',
        (Real.rpow_pos_of_pos hρ₂H_pos _).ne']
    rw [hrew, div_eq_one_iff_eq hden_ne]
  have hout1_iff : (S.toDimless P).p₁ 1 = 1 ↔ S.p₁ P.H = P.p0 := by
    rw [ExchangerState.toDimless_p₁, mul_one, div_eq_one_iff_eq hpExt.ne', hp0]
  have hout2_iff : (S.toDimless P).p₂ 0 = (S.toDimless P).pInt ↔ S.p₂ 0 = S.pInt := by
    rw [ExchangerState.toDimless_p₂, ExchangerState.toDimless_pInt, mul_zero]
    exact div_left_inj₀ hpExt.ne'
  rw [hasDimlessBC_def, hasInflowBernoulliBC_def, hasOutflowPressureBC_def]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    obtain ⟨ρInt, hρInt, hpInt, ha1⟩ := had1_iff.mp h2
    exact ⟨⟨hbc1_iff.mp h1, hbc2_iff.mp h3, ρInt, hρInt, hpInt, ha1, had2_iff.mp h4⟩,
      hout1_iff.mp h5, hout2_iff.mp h6⟩
  · rintro ⟨⟨h1, h3, ρInt, hρInt, hpInt, ha1, ha2⟩, h5, h6⟩
    exact ⟨hbc1_iff.mpr h1, had1_iff.mpr ⟨ρInt, hρInt, hpInt, ha1⟩,
      hbc2_iff.mpr h3, had2_iff.mpr ha2, hout1_iff.mpr h5, hout2_iff.mpr h6⟩

/-- Full boundary-value-problem equivalence between `IsDimlessSolution` on `S.toDimless P` and
the full dimensional conservation system with inflow Bernoulli and outflow pressure BCs. -/
theorem isDimlessSolution_toDimless_iff {P : ExchangerParams} {S : ExchangerState}
    (hP : P.IsAdmissible) (hp0 : P.p0 = P.pExt)
    (hflux : ∀ z ∈ Icc 0 P.H, S.ρ₁ z * S.u₁ z = S.Φ ∧ S.ρ₂ z * S.u₂ z = -S.Φ) :
    IsDimlessSolution P.toDimensionless (S.toDimless P) ↔
      S.IsRegular P ∧ IsFullConservationSolution P S ∧
        HasInflowBernoulliBC P S ∧ HasOutflowPressureBC P S := by
  have hH : 0 < P.H := hP.2.2.2.1
  have hf0 : S.ρ₁ 0 * S.u₁ 0 = S.Φ := (hflux 0 ⟨le_rfl, hH.le⟩).1
  have hfH : S.ρ₂ P.H * S.u₂ P.H = -S.Φ := (hflux P.H ⟨hH.le, le_rfl⟩).2
  rw [isDimlessSolution_iff]
  constructor
  · rintro ⟨hregD, hodeD, hbcD⟩
    have hS : S.IsRegular P := (S.isRegular_toDimless_iff hP hflux).mp hregD
    have hfull : IsFullConservationSolution P S :=
      (isFullConservationSolution_iff_isReducedFluxSolution hP hS).mpr
        ((isDimlessODE_toDimless_iff hP hS hflux).mp hodeD)
    have hbc := (hasDimlessBC_toDimless_iff hP hS hp0 hf0 hfH).mp hbcD
    exact ⟨hS, hfull, hbc.1, hbc.2⟩
  · rintro ⟨hS, hfull, hbc1, hbc2⟩
    exact ⟨S.isRegular_toDimless hP hS,
      (isDimlessODE_toDimless_iff hP hS hflux).mpr
        ((isFullConservationSolution_iff_isReducedFluxSolution hP hS).mp hfull),
      (hasDimlessBC_toDimless_iff hP hS hp0 hf0 hfH).mpr ⟨hbc1, hbc2⟩⟩

/-- Physical reconstruction map sending a `DimlessState` back to an `ExchangerState` via the
reference scales of `P`. -/
noncomputable def DimlessState.toPhysical (P : ExchangerParams) (S : DimlessState) :
    ExchangerState where
  T₁ z := P.TExt * S.T₁ (z / P.H)
  T₂ z := P.TExt * S.T₂ (z / P.H)
  ρ₁ z := P.ρExt * S.ρ₁ (z / P.H)
  ρ₂ z := P.ρExt * S.ρ₂ (z / P.H)
  p₁ z := P.pExt * S.p₁ (z / P.H)
  p₂ z := P.pExt * S.p₂ (z / P.H)
  u₁ z := Real.sqrt (P.R * P.TExt / P.m) * (S.Φ / S.ρ₁ (z / P.H))
  u₂ z := -(Real.sqrt (P.R * P.TExt / P.m) * (S.Φ / S.ρ₂ (z / P.H)))
  Φ := P.ρExt * Real.sqrt (P.R * P.TExt / P.m) * S.Φ
  pInt := P.pExt * S.pInt

/-- Evaluation lemma for `(S.toPhysical P).T₁`. -/
@[simp, grind =] lemma DimlessState.toPhysical_T₁ (P : ExchangerParams) (S : DimlessState)
    (z : ℝ) : (S.toPhysical P).T₁ z = P.TExt * S.T₁ (z / P.H) := rfl

/-- Evaluation lemma for `(S.toPhysical P).T₂`. -/
@[simp, grind =] lemma DimlessState.toPhysical_T₂ (P : ExchangerParams) (S : DimlessState)
    (z : ℝ) : (S.toPhysical P).T₂ z = P.TExt * S.T₂ (z / P.H) := rfl

/-- Evaluation lemma for `(S.toPhysical P).ρ₁`. -/
@[simp, grind =] lemma DimlessState.toPhysical_ρ₁ (P : ExchangerParams) (S : DimlessState)
    (z : ℝ) : (S.toPhysical P).ρ₁ z = P.ρExt * S.ρ₁ (z / P.H) := rfl

/-- Evaluation lemma for `(S.toPhysical P).ρ₂`. -/
@[simp, grind =] lemma DimlessState.toPhysical_ρ₂ (P : ExchangerParams) (S : DimlessState)
    (z : ℝ) : (S.toPhysical P).ρ₂ z = P.ρExt * S.ρ₂ (z / P.H) := rfl

/-- Evaluation lemma for `(S.toPhysical P).p₁`. -/
@[simp, grind =] lemma DimlessState.toPhysical_p₁ (P : ExchangerParams) (S : DimlessState)
    (z : ℝ) : (S.toPhysical P).p₁ z = P.pExt * S.p₁ (z / P.H) := rfl

/-- Evaluation lemma for `(S.toPhysical P).p₂`. -/
@[simp, grind =] lemma DimlessState.toPhysical_p₂ (P : ExchangerParams) (S : DimlessState)
    (z : ℝ) : (S.toPhysical P).p₂ z = P.pExt * S.p₂ (z / P.H) := rfl

/-- Evaluation lemma for `(S.toPhysical P).u₁`. -/
@[simp, grind =] lemma DimlessState.toPhysical_u₁ (P : ExchangerParams) (S : DimlessState)
    (z : ℝ) :
    (S.toPhysical P).u₁ z = Real.sqrt (P.R * P.TExt / P.m) * (S.Φ / S.ρ₁ (z / P.H)) := rfl

/-- Evaluation lemma for `(S.toPhysical P).u₂`. -/
@[simp, grind =] lemma DimlessState.toPhysical_u₂ (P : ExchangerParams) (S : DimlessState)
    (z : ℝ) :
    (S.toPhysical P).u₂ z = -(Real.sqrt (P.R * P.TExt / P.m) * (S.Φ / S.ρ₂ (z / P.H))) := rfl

/-- Evaluation lemma for `(S.toPhysical P).Φ`. -/
@[simp, grind =] lemma DimlessState.toPhysical_Φ (P : ExchangerParams) (S : DimlessState) :
    (S.toPhysical P).Φ = P.ρExt * Real.sqrt (P.R * P.TExt / P.m) * S.Φ := rfl

/-- Evaluation lemma for `(S.toPhysical P).pInt`. -/
@[simp, grind =] lemma DimlessState.toPhysical_pInt (P : ExchangerParams) (S : DimlessState) :
    (S.toPhysical P).pInt = P.pExt * S.pInt := rfl

/-- Right-inverse identity `(S.toPhysical P).toDimless P = S` under admissible `P`. -/
theorem toDimless_toPhysical {P : ExchangerParams} {S : DimlessState} (hP : P.IsAdmissible) :
    (S.toPhysical P).toDimless P = S := by
  obtain ⟨_, _, _, hH, _, _, _, hTExt, _, _, hpExt, hρExt, _⟩ :=
    (ExchangerParams.isAdmissible_iff).mp hP
  obtain ⟨hu_pos, _⟩ := charSpeed_props hP
  ext z' <;> simp [mul_div_cancel_left₀, hH.ne', hTExt.ne', hρExt.ne', hpExt.ne', hu_pos.ne']

/-- Helper: counterflow mass-flux identities hold on `S.toPhysical P` when densities are positive.
-/
private lemma toPhysical_flux {P : ExchangerParams} {S : DimlessState} (hP : P.IsAdmissible)
    (hρ : ∀ z' ∈ Icc 0 1, 0 < S.ρ₁ z' ∧ 0 < S.ρ₂ z') :
    ∀ z ∈ Icc 0 P.H,
      (S.toPhysical P).ρ₁ z * (S.toPhysical P).u₁ z = (S.toPhysical P).Φ ∧
      (S.toPhysical P).ρ₂ z * (S.toPhysical P).u₂ z = -(S.toPhysical P).Φ := by
  have hH : 0 < P.H := hP.2.2.2.1
  intro z hz
  obtain ⟨h1, h2⟩ := hρ (z / P.H) ⟨div_nonneg hz.1 hH.le, (div_le_one hH).mpr hz.2⟩
  simp only [DimlessState.toPhysical_ρ₁, DimlessState.toPhysical_ρ₂, DimlessState.toPhysical_u₁,
    DimlessState.toPhysical_u₂, DimlessState.toPhysical_Φ]
  exact ⟨by field_simp [h1.ne'], by field_simp [h2.ne']⟩

/-- Physical reconstruction preserves regularity under admissible `P`. -/
theorem isRegular_toPhysical {P : ExchangerParams} {S : DimlessState}
    (hP : P.IsAdmissible) (hS : S.IsRegular) : (S.toPhysical P).IsRegular P := by
  have hflux := toPhysical_flux hP (fun z' hz' ↦ ⟨(hS.2.2 z' hz').2.2.1, (hS.2.2 z' hz').2.2.2.1⟩)
  refine ((S.toPhysical P).isRegular_toDimless_iff hP hflux).mp ?_
  rwa [toDimless_toPhysical hP]

/-- Physical reconstruction lifts a regular dimensionless ODE solution to a full dimensional
conservation solution. -/
theorem isFullConservationSolution_toPhysical {P : ExchangerParams} {S : DimlessState}
    (hP : P.IsAdmissible) (hS : S.IsRegular) (hode : IsDimlessODE P.toDimensionless S) :
    IsFullConservationSolution P (S.toPhysical P) := by
  have hreg := isRegular_toPhysical hP hS
  have hflux := toPhysical_flux hP (fun z' hz' ↦ ⟨(hS.2.2 z' hz').2.2.1, (hS.2.2 z' hz').2.2.2.1⟩)
  have hred : IsReducedFluxSolution P (S.toPhysical P) := by
    refine (isDimlessODE_toDimless_iff hP hreg hflux).mp ?_; rwa [toDimless_toPhysical hP]
  exact (isFullConservationSolution_iff_isReducedFluxSolution hP hreg).mpr hred

/-- Complete two-way BVP equivalence on the reconstructed physical state `S.toPhysical P`. -/
theorem isPhysicalSolution_toPhysical_iff {P : ExchangerParams} {S : DimlessState}
    (hP : P.IsAdmissible) (hp0 : P.p0 = P.pExt) :
    IsDimlessSolution P.toDimensionless S ↔
      (S.toPhysical P).IsRegular P ∧ IsFullConservationSolution P (S.toPhysical P) ∧
        HasInflowBernoulliBC P (S.toPhysical P) ∧ HasOutflowPressureBC P (S.toPhysical P) := by
  have hH : 0 < P.H := hP.2.2.2.1
  have hρExt : 0 < P.ρExt := hP.2.2.2.2.2.2.2.2.2.2.2.1
  constructor
  · intro hsol
    have hflux := toPhysical_flux hP
      (fun z' hz' ↦ ⟨(hsol.1.2.2 z' hz').2.2.1, (hsol.1.2.2 z' hz').2.2.2.1⟩)
    refine (isDimlessSolution_toDimless_iff hP hp0 hflux).mp ?_; rwa [toDimless_toPhysical hP]
  · rintro ⟨hreg, hfull, hbc1, hbc2⟩
    have hflux := toPhysical_flux hP (fun z' hz' ↦ by
      have hz : P.H * z' ∈ Icc 0 P.H := ⟨mul_nonneg hH.le hz'.1, by nlinarith [hz'.2]⟩
      obtain ⟨_, _, h1, h2, _⟩ := (ExchangerState.isRegular_iff).mp hreg |>.2.2 (P.H * z') hz
      simp only [DimlessState.toPhysical_ρ₁, DimlessState.toPhysical_ρ₂,
        mul_div_cancel_left₀ z' hH.ne'] at h1 h2
      exact ⟨(mul_pos_iff_of_pos_left hρExt).mp h1, (mul_pos_iff_of_pos_left hρExt).mp h2⟩)
    have hsol := (isDimlessSolution_toDimless_iff hP hp0 hflux).mpr ⟨hreg, hfull, hbc1, hbc2⟩
    rwa [toDimless_toPhysical hP] at hsol

/-- Scale invariance of heat exchanger efficiency: $E' = E$ under nondimensionalization. -/
theorem dimlessEfficiency_toDimless_eq {P : ExchangerParams} {S : ExchangerState}
    (hP : P.IsAdmissible) :
    dimlessEfficiency P.toDimensionless (S.toDimless P) = efficiency P S := by
  obtain ⟨_, hm, _, hH, _, hA, _, hTExt, _, _, _, hρExt, _⟩ :=
    (ExchangerParams.isAdmissible_iff).mp hP
  obtain ⟨hu_pos, huc2, hp_char⟩ := charSpeed_props hP
  have hc2_pos : 0 < P.R * P.TExt / P.m := by positivity
  have hQ : dimlessHeatExchangeRate P.toDimensionless (S.toDimless P) =
      heatExchangeRate P S / (P.pExt * Real.sqrt (P.R * P.TExt / P.m)) := by
    rw [dimlessHeatExchangeRate_apply, heatExchangeRate_apply]
    simp only [ExchangerParams.toDimensionless_σ', ExchangerState.toDimless_T₁,
      ExchangerState.toDimless_T₂, heatTransferFlux_apply]
    have hfun : (fun z' ↦ ((P.W * P.H / P.A) *
          (P.TExt / (P.pExt * Real.sqrt (P.R * P.TExt / P.m))) * P.σ) *
          (S.T₁ (P.H * z') / P.TExt - S.T₂ (P.H * z') / P.TExt)) =
        fun z' ↦ ((P.W * P.H / P.A) / (P.pExt * Real.sqrt (P.R * P.TExt / P.m))) *
          (P.σ * (S.T₁ (P.H * z') - S.T₂ (P.H * z'))) := by ext z'; field_simp [hTExt.ne']
    rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun z ↦ P.σ * (S.T₁ z - S.T₂ z)) hH.ne']
    simp only [mul_zero, mul_one, smul_eq_mul]; field_simp [hH.ne', hA.ne']
  have hZ : dimlessZeroHeatPower P.toDimensionless =
      zeroHeatSpecificPower P / (P.R * P.TExt / P.m) := by
    rw [dimlessZeroHeatPower_apply, zeroHeatSpecificPower_apply,
      ExchangerParams.toDimensionless_TInt', ExchangerParams.toDimensionless_g']
    field_simp [hTExt.ne', hm.ne', hc2_pos.ne']
  rw [dimlessEfficiency_apply, efficiency_apply, hQ, hZ, ExchangerState.toDimless_Φ, hp_char, huc2]
  field_simp [hρExt.ne', hu_pos.ne', hc2_pos.ne']

/-- Scale invariance of normalized fresh-air flux ratios $\Phi_1' / \Phi_0' = \Phi_1 / \Phi_0$. -/
theorem relativeFlux_toDimless_eq {P : ExchangerParams} {S₁ S₀ : ExchangerState}
    (hP : P.IsAdmissible) :
    (S₁.toDimless P).Φ / (S₀.toDimless P).Φ = S₁.Φ / S₀.Φ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hρExt, _⟩ := (ExchangerParams.isAdmissible_iff).mp hP
  obtain ⟨hu_pos, _⟩ := charSpeed_props hP
  rw [ExchangerState.toDimless_Φ, ExchangerState.toDimless_Φ]; field_simp [hρExt.ne', hu_pos.ne']

end Nondimensionalization

end Papers.arxiv_2605_15409
