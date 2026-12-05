module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Xin Xie, "Electromechanical Domain Wall
   Propagation in Dielectric Elastomers: An Exact Geometric Resolution via Conformal Mapping",
   arXiv:2609.03913 (v1), https://arxiv.org/abs/2609.03913. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2609.03913/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2609_03913.ConformalElectrodynamics
public import Papers.arxiv_2609_03913.MidplaneMetricExpansion
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact Variational Principle, Topological Mass, and Gent Hyperelasticity

This module formalizes Sections IV and V (Equations (6), (8)–(12)) of Yu-Xin Xie,
*Electromechanical Domain Wall Propagation in Dielectric Elastomers: An Exact Geometric
Resolution via Conformal Mapping* (`arXiv:2609.03913v1`), building on the Equation (7)
complex-analytic mid-plane Taylor expansion in
`Papers.«arxiv-2609.03913».MidplaneMetricExpansion`.

## Main declarations

- `Papers.«arxiv-2609.03913».pullbackPotentialIntegrand`,
  `Papers.«arxiv-2609.03913».pullbackPotentialEnergy`,
  `Papers.«arxiv-2609.03913».stripElectrostaticEnergy_slice`,
  `Papers.«arxiv-2609.03913».stripElectrostaticEnergy_pullback_upper`,
  `Papers.«arxiv-2609.03913».stripElectrostaticEnergy_pullback_lower`: The pulled-back total
  potential energy $\Pi = \int [H W(\lambda) - \frac{1}{2}\varepsilon V_0^2 (\lambda / |f'|)]
  \,\mathrm{d}X$ and conformal electrostatic strip-slice pull-back (Equation (6)).
- `Papers.«arxiv-2609.03913».xiDeriv`,
  `Papers.«arxiv-2609.03913».xiDeriv_physicalThickness_div`,
  `Papers.«arxiv-2609.03913».xiSecondDeriv_physicalThickness_div`: The coordinate transformation
  $\partial_\xi = (H / \lambda^2)\partial_X$ applied to $h = H / \lambda$.
- `Papers.«arxiv-2609.03913».secondOrderCurvatureIntegral_eq_ibp`,
  `Papers.«arxiv-2609.03913».secondOrderCurvatureIntegral_vanishingBoundary`,
  `Papers.«arxiv-2609.03913».secondOrderCurvatureIntegral_tendsto_farField`: The exact
  integration-by-parts identity
  $\int \frac{\lambda^2}{H}(-\frac{1}{12}\frac{H^2}{\lambda^5}\lambda_{XX})\,\mathrm{d}X =
  -\frac{1}{4}H \int \frac{\lambda_X^2}{\lambda^4}\,\mathrm{d}X$ for both finite vanishing-gradient
  endpoints and far-field heteroclinic limits $R \to +\infty$ (Equation (8)).
- `Papers.«arxiv-2609.03913».nominalElectrostaticEnergy`,
  `Papers.«arxiv-2609.03913».uniformLagrangian`,
  `Papers.«arxiv-2609.03913».topologicalMass`,
  `Papers.«arxiv-2609.03913».localizedLagrangian`,
  `Papers.«arxiv-2609.03913».localizedLagrangian_eq_sigmaModel`,
  `Papers.«arxiv-2609.03913».expandedPotentialEnergy_tendsto_localizedLagrangianIntegral_farField`:
  The localized Lagrangian density $\mathcal{L} = H W(\lambda) -
  \frac{\varepsilon V_0^2 \lambda^2}{2H} + \frac{\varepsilon V_0^2 H}{48\lambda^4}\lambda_X^2 =
  \mathcal{L}_0(\lambda) + \frac{1}{2}M(\lambda)\lambda_X^2$ with topological mass
  $M(\lambda) = \frac{\varepsilon V_0^2 H}{24\lambda^4}$ (Equations (9)–(10)).
- `Papers.«arxiv-2609.03913».gentInvariantExcess`,
  `Papers.«arxiv-2609.03913».gentStrainEnergy`,
  `Papers.«arxiv-2609.03913».hasDerivAt_gentStrainEnergy`,
  `Papers.«arxiv-2609.03913».tendsto_gentStrainEnergy_barrier_atTop`: The Gent hyperelastic
  strain-stiffening energy
  $W(\lambda) = -\frac{\mu J_m}{2}\ln(1 - \frac{\lambda^2+\lambda^{-2}-2}{J_m})$
  (Equation (11)) and its logarithmic infinite energy barrier as $I_1 - 3 \to J_m^-$.
- `Papers.«arxiv-2609.03913».effectiveEnergyDensity`,
  `Papers.«arxiv-2609.03913».IsSpinodalUnstable`,
  `Papers.«arxiv-2609.03913».isSpinodalUnstable_iff_secondDeriv_le`: The loss-of-ellipticity
  and spinodal instability condition $\partial_\lambda^2 [W(\lambda) - P_e(\lambda)] \le 0$
  (Equation (12)).
-/

public section

namespace Papers.arxiv_2609_03913

open Filter Interval intervalIntegral MeasureTheory Real Set

/-! ## Section IV.A: Metric Expansion and Integration by Parts -/

/-- **Equation (6) Integrand (`m0903a.tex:90–92`)**:
The pulled-back total potential energy density in the reference coordinate $X$,
$$H W(\lambda) - \frac{\varepsilon V_0^2}{2} \frac{\lambda}{|f'|}.$$ -/
noncomputable def pullbackPotentialIntegrand (H ε V₀ : ℝ) (W : ℝ → ℝ)
    (lam metricMod : ℝ) : ℝ :=
  H * W lam - (ε * V₀ ^ 2 / 2) * (lam / metricMod)

theorem pullbackPotentialIntegrand_def (H ε V₀ : ℝ) (W : ℝ → ℝ)
    (lam metricMod : ℝ) :
    pullbackPotentialIntegrand H ε V₀ W lam metricMod =
      H * W lam - (ε * V₀ ^ 2 / 2) * (lam / metricMod) := by
  rfl

/-- **Equation (6) Potential Energy Functional on an Interval $[a, b]$ (`m0903a.tex:90–92`)**:
$$\Pi_{[a,b]} = \int_a^b \left[ H W(\lambda(X)) -
\frac{\varepsilon V_0^2}{2} \frac{\lambda(X)}{|f'(X)|} \right] \mathrm{d}X.$$ -/
noncomputable def pullbackPotentialEnergy (H ε V₀ : ℝ) (W : ℝ → ℝ)
    (lam metricMod : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ X in a..b, pullbackPotentialIntegrand H ε V₀ W (lam X) (metricMod X)

theorem pullbackPotentialEnergy_def (H ε V₀ : ℝ) (W : ℝ → ℝ)
    (lam metricMod : ℝ → ℝ) (a b : ℝ) :
    pullbackPotentialEnergy H ε V₀ W lam metricMod a b =
      ∫ X in a..b, pullbackPotentialIntegrand H ε V₀ W (lam X) (metricMod X) := by
  rfl

/-- **Transverse Conformal Strip Electrostatic Energy Slice (`m0903a.tex:89–92`)**:
At any parametric station $\xi \in \mathbb{R}$ where $f'(\xi + \mathrm{i}\eta) \ne 0$ across
$\eta \in [-1/2, 1/2]$, conformal invariance cancels the $\eta$-varying Jacobian
$|f'(\xi + \mathrm{i}\eta)|^2$ against $|\mathbf{E}(\xi + \mathrm{i}\eta)|^2 =
V_0^2 / |f'(\xi + \mathrm{i}\eta)|^2$, giving
$$\int_{-1/2}^{1/2} \frac{1}{2}\varepsilon |\mathbf{E}(\xi + \mathrm{i}\eta)|^2
|f'(\xi + \mathrm{i}\eta)|^2 \,\mathrm{d}\eta = \frac{\varepsilon V_0^2}{2}.$$ -/
theorem stripElectrostaticEnergy_slice {ε V₀ ξ : ℝ} {f : ℂ → ℂ}
    (hf : ∀ η ∈ Icc (-1 / 2 : ℝ) (1 / 2 : ℝ), deriv f (stripPoint ξ η) ≠ 0) :
    (∫ η in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (1 / 2 : ℝ) * ε * ‖physicalComplexElectricField V₀ f (stripPoint ξ η)‖ ^ 2 *
          ‖deriv f (stripPoint ξ η)‖ ^ 2) =
      ε * V₀ ^ 2 / 2 := by
  have hcongr :
      EqOn
        (fun η : ℝ =>
          (1 / 2 : ℝ) * ε * ‖physicalComplexElectricField V₀ f (stripPoint ξ η)‖ ^ 2 *
            ‖deriv f (stripPoint ξ η)‖ ^ 2)
        (fun _ : ℝ => ε * V₀ ^ 2 / 2)
        (uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ)) := by
    intro η hη
    have hη' : η ∈ Icc (-1 / 2 : ℝ) (1 / 2 : ℝ) := by
      rwa [uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hη
    have hnorm : ‖deriv f (stripPoint ξ η)‖ ≠ 0 := norm_ne_zero_iff.mpr (hf η hη')
    dsimp only
    rw [(physicalElectricField_norm V₀ f (stripPoint ξ η)).1, div_pow, sq_abs]
    field_simp [hnorm]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- **Conformal Electrostatic Strip Energy Pull-Back at the Upper Boundary (`m0903a.tex:89–92`)**:
Multiplying the transverse conformal electrostatic slice integral across
$\eta \in [-1/2, 1/2]$ by the upper-boundary kinematic pull-back rate
$\mathrm{d}\xi/\mathrm{d}X = \lambda / |f'(\xi + \mathrm{i}/2)|$ from Equation (1) yields the
electrostatic energy density term
$\frac{\varepsilon V_0^2}{2} \frac{\lambda}{|f'(\xi + \mathrm{i}/2)|}$ of Equation (6). -/
theorem stripElectrostaticEnergy_pullback_upper {ε V₀ lam ξ : ℝ} {f : ℂ → ℂ}
    (hf : ∀ η ∈ Icc (-1 / 2 : ℝ) (1 / 2 : ℝ), deriv f (stripPoint ξ η) ≠ 0) :
    (∫ η in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (1 / 2 : ℝ) * ε * ‖physicalComplexElectricField V₀ f (stripPoint ξ η)‖ ^ 2 *
          ‖deriv f (stripPoint ξ η)‖ ^ 2) *
      kinematicPullbackRate lam (boundaryMetricUpper f ξ) =
    (ε * V₀ ^ 2 / 2) * (lam / boundaryMetricUpper f ξ) := by
  rw [stripElectrostaticEnergy_slice hf, kinematicPullbackRate_apply]

/-- **Conformal Electrostatic Strip Energy Pull-Back at the Lower Boundary (`m0903a.tex:89–92`)**:
Analogous to `stripElectrostaticEnergy_pullback_upper` using the lower boundary metric
$|f'(\xi - \mathrm{i}/2)|$. -/
theorem stripElectrostaticEnergy_pullback_lower {ε V₀ lam ξ : ℝ} {f : ℂ → ℂ}
    (hf : ∀ η ∈ Icc (-1 / 2 : ℝ) (1 / 2 : ℝ), deriv f (stripPoint ξ η) ≠ 0) :
    (∫ η in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (1 / 2 : ℝ) * ε * ‖physicalComplexElectricField V₀ f (stripPoint ξ η)‖ ^ 2 *
          ‖deriv f (stripPoint ξ η)‖ ^ 2) *
      kinematicPullbackRate lam (boundaryMetricLower f ξ) =
    (ε * V₀ ^ 2 / 2) * (lam / boundaryMetricLower f ξ) := by
  rw [stripElectrostaticEnergy_slice hf, kinematicPullbackRate_apply]

/-- The differential operator $\partial_\xi = \frac{H}{\lambda(X)^2} \partial_X$ mapping
parametric strip gradients to the Lagrangian reference coordinate $X$ (`m0903a.tex:97`). -/
noncomputable def xiDeriv (H : ℝ) (lam g : ℝ → ℝ) (X : ℝ) : ℝ :=
  (H / lam X ^ 2) * deriv g X

theorem xiDeriv_def (H : ℝ) (lam g : ℝ → ℝ) (X : ℝ) :
    xiDeriv H lam g X = (H / lam X ^ 2) * deriv g X := by
  rfl

/-- **First Parametric Gradient of Physical Thickness (`m0903a.tex:95–97`)**:
Under the incompressibility constraint $h(X) = H / \lambda(X)$ and
$\partial_\xi = \frac{H}{\lambda^2}\partial_X$, the first parametric derivative of $h$ is
$$\partial_\xi h(X) = -\frac{H^2 \lambda'(X)}{\lambda(X)^4}, \qquad
\frac{\partial_\xi h(X)}{h(X)} = -\frac{H \lambda'(X)}{\lambda(X)^3}.$$ -/
theorem xiDeriv_physicalThickness {H : ℝ} {lam : ℝ → ℝ} {X : ℝ}
    (hlam : DifferentiableAt ℝ lam X)
    (hnz : lam X ≠ 0) :
    xiDeriv H lam (fun x => physicalThickness H (lam x)) X =
      -H ^ 2 * deriv lam X / lam X ^ 4 := by
  have hd : HasDerivAt (fun x => physicalThickness H (lam x))
      (-H * deriv lam X / lam X ^ 2) X := by
    simp only [physicalThickness_apply]
    have h1 := (hlam.hasDerivAt.inv hnz).const_mul H
    convert h1 using 1
    · ext x; rw [div_eq_mul_inv]; rfl
    · ring
  rw [xiDeriv_def, hd.deriv]
  field_simp [hnz]

theorem xiDeriv_physicalThickness_div {H : ℝ} {lam : ℝ → ℝ} {X : ℝ}
    (hH : H ≠ 0)
    (hlam : DifferentiableAt ℝ lam X)
    (hnz : lam X ≠ 0) :
    xiDeriv H lam (fun x => physicalThickness H (lam x)) X /
        physicalThickness H (lam X) =
      -H * deriv lam X / lam X ^ 3 := by
  rw [xiDeriv_physicalThickness hlam hnz, physicalThickness_apply]
  field_simp [hH, hnz]

theorem xiDeriv_physicalThickness_div_sq {H : ℝ} {lam : ℝ → ℝ} {X : ℝ}
    (hH : H ≠ 0)
    (hlam : DifferentiableAt ℝ lam X)
    (hnz : lam X ≠ 0) :
    (xiDeriv H lam (fun x => physicalThickness H (lam x)) X /
        physicalThickness H (lam X)) ^ 2 =
      H ^ 2 * deriv lam X ^ 2 / lam X ^ 6 := by
  rw [xiDeriv_physicalThickness_div hH hlam hnz]
  ring

/-- **Second Parametric Gradient of Physical Thickness (`m0903a.tex:95–102`)**:
Applying $\partial_\xi = \frac{H}{\lambda^2}\partial_X$ twice to $h(X) = H / \lambda(X)$ yields
$$\frac{\partial_\xi^2 h(X)}{h(X)} =
-\frac{H^2 \lambda''(X)}{\lambda(X)^5} + \frac{4 H^2 \lambda'(X)^2}{\lambda(X)^6}.$$ -/
theorem xiSecondDeriv_physicalThickness_div {H : ℝ} {lam : ℝ → ℝ} {X : ℝ}
    (hH : H ≠ 0)
    (hlam₁ : ∀ᶠ x in nhds X, DifferentiableAt ℝ lam x)
    (hlam₂ : DifferentiableAt ℝ (deriv lam) X)
    (hnz : ∀ᶠ x in nhds X, lam x ≠ 0) :
    xiDeriv H lam (xiDeriv H lam (fun x => physicalThickness H (lam x))) X /
        physicalThickness H (lam X) =
      -H ^ 2 * deriv (deriv lam) X / lam X ^ 5 +
        4 * H ^ 2 * deriv lam X ^ 2 / lam X ^ 6 := by
  have hfirst :
      xiDeriv H lam (fun x => physicalThickness H (lam x)) =ᶠ[nhds X]
        fun x => (-H ^ 2 * deriv lam x) * (lam x ^ 4)⁻¹ := by
    filter_upwards [hlam₁, hnz] with x hx1 hxnz
    rw [xiDeriv_physicalThickness hx1 hxnz, div_eq_mul_inv]
  rw [xiDeriv_def, hfirst.deriv_eq, physicalThickness_apply]
  have hlamX : DifferentiableAt ℝ lam X := hlam₁.self_of_nhds
  have hX : lam X ≠ 0 := hnz.self_of_nhds
  have hpow := hlamX.hasDerivAt.pow 4
  have hpow_nz : lam X ^ 4 ≠ 0 := pow_ne_zero 4 hX
  have hinv := hpow.inv hpow_nz
  have hnum := hlam₂.hasDerivAt.const_mul (-H ^ 2)
  have hprod := hnum.mul hinv
  have hd : deriv (fun x => (-H ^ 2 * deriv lam x) * (lam x ^ 4)⁻¹) X =
      -H ^ 2 * deriv (deriv lam) X * (lam X ^ 4)⁻¹ +
        -H ^ 2 * deriv lam X * (-(↑4 * lam X ^ (4 - 1) * deriv lam X) / (lam X ^ 4) ^ 2) :=
    hprod.deriv
  rw [hd]
  field_simp [hH, hX]
  ring

/-- Pointwise differentiation identity underlying the integration by parts in Equation (8):
$$\frac{\mathrm{d}}{\mathrm{d}X}\left(-\frac{H}{12}\frac{\lambda'(X)}{\lambda(X)^3}\right) =
\frac{\lambda(X)^2}{H}\left(-\frac{1}{12}\frac{H^2}{\lambda(X)^5}\lambda''(X)\right) +
\frac{1}{4}H\frac{\lambda'(X)^2}{\lambda(X)^4}.$$ -/
theorem hasDerivAt_ibpBoundaryTerm {H : ℝ} {lam : ℝ → ℝ} {X : ℝ}
    (hH : H ≠ 0)
    (hlam₁ : DifferentiableAt ℝ lam X)
    (hlam₂ : DifferentiableAt ℝ (deriv lam) X)
    (hnz : lam X ≠ 0) :
    HasDerivAt (fun x => -(H / 12) * (deriv lam x * (lam x ^ 3)⁻¹))
      ((lam X ^ 2 / H) * (-(1 / 12 : ℝ) * (H ^ 2 / lam X ^ 5) * deriv (deriv lam) X) +
        (1 / 4 : ℝ) * H * (deriv lam X ^ 2 / lam X ^ 4)) X := by
  have hpow := hlam₁.hasDerivAt.pow 3
  have hpow_nz : lam X ^ 3 ≠ 0 := pow_ne_zero 3 hnz
  have hinv := hpow.inv hpow_nz
  have hprod := (hlam₂.hasDerivAt.mul hinv).const_mul (-(H / 12))
  refine hprod.congr_deriv ?_
  simp only [Pi.inv_apply, Pi.pow_apply]
  field_simp [hH, hnz]
  ring

/-- **Equation (8) with General Boundary Terms (`m0903a.tex:99–102`)**:
Integrating the second-order derivative term by parts over $[a, b]$ yields
$$\int_a^b \frac{\lambda(X)^2}{H}
\left(-\frac{1}{12}\frac{H^2}{\lambda(X)^5}\lambda_{XX}\right)\mathrm{d}X =
\left[-\frac{H}{12}\frac{\lambda_X}{\lambda^3}\right]_a^b -
\frac{1}{4}H \int_a^b \frac{\lambda_X^2}{\lambda^4}\,\mathrm{d}X.$$ -/
theorem secondOrderCurvatureIntegral_eq_ibp {H a b : ℝ} {lam : ℝ → ℝ}
    (hH : H ≠ 0)
    (hlam₁ : ∀ x ∈ uIcc a b, DifferentiableAt ℝ lam x)
    (hlam₂ : ∀ x ∈ uIcc a b, DifferentiableAt ℝ (deriv lam) x)
    (hnz : ∀ x ∈ uIcc a b, lam x ≠ 0)
    (hInt₂ : IntervalIntegrable
      (fun x => (lam x ^ 2 / H) *
        (-(1 / 12 : ℝ) * (H ^ 2 / lam x ^ 5) * deriv (deriv lam) x))
      volume a b)
    (hInt₁ : IntervalIntegrable
      (fun x => (1 / 4 : ℝ) * H * (deriv lam x ^ 2 / lam x ^ 4))
      volume a b) :
    (∫ x in a..b,
        (lam x ^ 2 / H) *
          (-(1 / 12 : ℝ) * (H ^ 2 / lam x ^ 5) * deriv (deriv lam) x)) =
      (-(H / 12) * (deriv lam b / lam b ^ 3) -
        -(H / 12) * (deriv lam a / lam a ^ 3)) -
      (1 / 4 : ℝ) * H * ∫ x in a..b, deriv lam x ^ 2 / lam x ^ 4 := by
  let B : ℝ → ℝ := fun x => -(H / 12) * (deriv lam x * (lam x ^ 3)⁻¹)
  let f₂ : ℝ → ℝ := fun x =>
    (lam x ^ 2 / H) * (-(1 / 12 : ℝ) * (H ^ 2 / lam x ^ 5) * deriv (deriv lam) x)
  let f₁ : ℝ → ℝ := fun x => (1 / 4 : ℝ) * H * (deriv lam x ^ 2 / lam x ^ 4)
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt B (f₂ x + f₁ x) x := by
    intro x hx
    exact hasDerivAt_ibpBoundaryTerm hH (hlam₁ x hx) (hlam₂ x hx) (hnz x hx)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hInt₂.add hInt₁)
  rw [intervalIntegral.integral_add hInt₂ hInt₁] at hFTC
  have hInt_const :
      (∫ x in a..b, f₁ x) =
        (1 / 4 : ℝ) * H * ∫ x in a..b, deriv lam x ^ 2 / lam x ^ 4 := by
    unfold f₁
    rw [intervalIntegral.integral_const_mul]
  have hBa : B a = -(H / 12) * (deriv lam a / lam a ^ 3) := by
    simp [B, div_eq_mul_inv]
  have hBb : B b = -(H / 12) * (deriv lam b / lam b ^ 3) := by
    simp [B, div_eq_mul_inv]
  linarith

/-- **Equation (8) with Vanishing Far-Field Gradients (`m0903a.tex:99–102`)**:
When the far-field stretch gradients vanish ($\lambda'(a) = \lambda'(b) = 0$), integration by
parts annihilates the boundary terms and yields
$$\int_a^b \frac{\lambda^2}{H}\left(-\frac{1}{12}\frac{H^2}{\lambda^5}\lambda_{XX}\right)
\mathrm{d}X = -\frac{1}{4}H \int_a^b \frac{\lambda_X^2}{\lambda^4}\,\mathrm{d}X.$$ -/
theorem secondOrderCurvatureIntegral_vanishingBoundary {H a b : ℝ} {lam : ℝ → ℝ}
    (hH : H ≠ 0)
    (hlam₁ : ∀ x ∈ uIcc a b, DifferentiableAt ℝ lam x)
    (hlam₂ : ∀ x ∈ uIcc a b, DifferentiableAt ℝ (deriv lam) x)
    (hnz : ∀ x ∈ uIcc a b, lam x ≠ 0)
    (hInt₂ : IntervalIntegrable
      (fun x => (lam x ^ 2 / H) *
        (-(1 / 12 : ℝ) * (H ^ 2 / lam x ^ 5) * deriv (deriv lam) x))
      volume a b)
    (hInt₁ : IntervalIntegrable
      (fun x => (1 / 4 : ℝ) * H * (deriv lam x ^ 2 / lam x ^ 4))
      volume a b)
    (ha : deriv lam a = 0)
    (hb : deriv lam b = 0) :
    (∫ x in a..b,
        (lam x ^ 2 / H) *
          (-(1 / 12 : ℝ) * (H ^ 2 / lam x ^ 5) * deriv (deriv lam) x)) =
      -(1 / 4 : ℝ) * H * ∫ x in a..b, deriv lam x ^ 2 / lam x ^ 4 := by
  rw [secondOrderCurvatureIntegral_eq_ibp hH hlam₁ hlam₂ hnz hInt₂ hInt₁, ha, hb]
  ring

/-- **Equation (8) under Vanishing Far-Field Gradients ($R \to +\infty$, `m0903a.tex:99–102`)**:
For any global $C^2$ nonvanishing stretch profile $\lambda : \mathbb{R} \to \mathbb{R}$ approaching
nonzero far-field phases $\lambda(\pm\infty) = \lambda_{2,1}$ with vanishing far-field gradients
$\lambda_X(\pm\infty) = 0$ (including every heteroclinic domain wall with strictly positive
gradient everywhere on $\mathbb{R}$), the integration-by-parts boundary terms vanish as
$R \to +\infty$:
$$\lim_{R \to +\infty} \left[
\int_{-R}^{R} \frac{\lambda^2}{H}\left(-\frac{1}{12}\frac{H^2}{\lambda^5}\lambda_{XX}\right)
\mathrm{d}X - \left(-\frac{1}{4}H \int_{-R}^{R} \frac{\lambda_X^2}{\lambda^4}\,\mathrm{d}X\right)
\right] = 0.$$ -/
theorem secondOrderCurvatureIntegral_tendsto_farField {H lam₁ lam₂ : ℝ} {lam : ℝ → ℝ}
    (hH : H ≠ 0)
    (hlam₁ : ∀ x : ℝ, DifferentiableAt ℝ lam x)
    (hlam₂ : ∀ x : ℝ, DifferentiableAt ℝ (deriv lam) x)
    (hnz : ∀ x : ℝ, lam x ≠ 0)
    (hInt₂ : ∀ R : ℝ, IntervalIntegrable
      (fun x => (lam x ^ 2 / H) *
        (-(1 / 12 : ℝ) * (H ^ 2 / lam x ^ 5) * deriv (deriv lam) x))
      volume (-R) R)
    (hInt₁ : ∀ R : ℝ, IntervalIntegrable
      (fun x => (1 / 4 : ℝ) * H * (deriv lam x ^ 2 / lam x ^ 4))
      volume (-R) R)
    (hLeft : Tendsto lam atBot (nhds lam₁))
    (hRight : Tendsto lam atTop (nhds lam₂))
    (hlam₁_nz : lam₁ ≠ 0)
    (hlam₂_nz : lam₂ ≠ 0)
    (hDerivLeft : Tendsto (deriv lam) atBot (nhds 0))
    (hDerivRight : Tendsto (deriv lam) atTop (nhds 0)) :
    Tendsto
      (fun R : ℝ =>
        (∫ x in (-R)..R,
            (lam x ^ 2 / H) *
              (-(1 / 12 : ℝ) * (H ^ 2 / lam x ^ 5) * deriv (deriv lam) x)) -
          (-(1 / 4 : ℝ) * H * ∫ x in (-R)..R, deriv lam x ^ 2 / lam x ^ 4))
      atTop (nhds 0) := by
  have hRightTerm : Tendsto (fun R : ℝ => deriv lam R / lam R ^ 3) atTop (nhds 0) := by
    have h := hDerivRight.div (hRight.pow 3) (pow_ne_zero 3 hlam₂_nz)
    rw [zero_div] at h
    exact h.congr (fun _ => rfl)
  have hLeftTerm : Tendsto (fun R : ℝ => deriv lam (-R) / lam (-R) ^ 3) atTop (nhds 0) := by
    have hneg : Tendsto (fun R : ℝ => -R) atTop atBot := tendsto_neg_atTop_atBot
    have h := (hDerivLeft.comp hneg).div ((hLeft.comp hneg).pow 3) (pow_ne_zero 3 hlam₁_nz)
    rw [zero_div] at h
    exact h.congr (fun _ => rfl)
  have hBdry :
      Tendsto
        (fun R : ℝ =>
          -(H / 12) * (deriv lam R / lam R ^ 3) - -(H / 12) * (deriv lam (-R) / lam (-R) ^ 3))
        atTop (nhds 0) := by
    have h := (hRightTerm.const_mul (-(H / 12))).sub (hLeftTerm.const_mul (-(H / 12)))
    simpa using h
  refine hBdry.congr (fun R => ?_)
  have hibp := secondOrderCurvatureIntegral_eq_ibp (a := -R) (b := R) hH
    (fun x _ => hlam₁ x) (fun x _ => hlam₂ x) (fun x _ => hnz x) (hInt₂ R) (hInt₁ R)
  linarith

/-- **Algebraic Convergence of All First- and Second-Order Gradient Terms (`m0903a.tex:103`)**:
In the inverse metric expansion
$\frac{\lambda}{|f'|} \approx \frac{\lambda^2}{H}[1 + \frac{1}{12}\frac{\partial_\xi^2 h}{h} -
\frac{1}{8}\frac{(\partial_\xi h)^2}{h^2}]$,
the integrated-by-parts $\lambda_{XX}$ contribution
($-\frac{1}{4}H \frac{\lambda_X^2}{\lambda^4}$) combines with the remaining first-order
gradient terms ($(\frac{4}{12} - \frac{1}{8}) H \frac{\lambda_X^2}{\lambda^4} =
\frac{5}{24} H \frac{\lambda_X^2}{\lambda^4}$) to yield
$(-\frac{1}{4} + \frac{5}{24}) H \frac{\lambda_X^2}{\lambda^4} =
-\frac{1}{24} H \frac{\lambda_X^2}{\lambda^4}$. -/
theorem gradientCoefficients_convergence (H lam dlam : ℝ) (hH : H ≠ 0) (hlam : lam ≠ 0) :
    -(1 / 4 : ℝ) * H * (dlam ^ 2 / lam ^ 4) +
      (lam ^ 2 / H) *
        ((1 / 12 : ℝ) * (4 * H ^ 2 * dlam ^ 2 / lam ^ 6) -
          (1 / 8 : ℝ) * (H ^ 2 * dlam ^ 2 / lam ^ 6)) =
    -(1 / 24 : ℝ) * H * (dlam ^ 2 / lam ^ 4) := by
  field_simp [hH, hlam]
  ring

/-- **Pointwise Expansion of the Inverse Conformal Metric (`m0903a.tex:94–102`)**:
Substituting the Lagrangian thickness derivatives $\partial_\xi h / h$ and
$\partial_\xi^2 h / h$ into the first-order reciprocal of Equation (7),
$\frac{\lambda^2}{H}\left[1 + \frac{1}{12}\frac{\partial_\xi^2 h}{h} -
\frac{1}{8}\left(\frac{\partial_\xi h}{h}\right)^2\right]$,
separates into the uniform electrostatic term $\lambda^2 / H$, the second-order curvature term
entering Equation (8), and the first-order gradient contribution
$\frac{5}{24} H (\lambda_X^2 / \lambda^4)$. -/
theorem expandedInverseMetric_eq_lagrangianTerms {H : ℝ} {lam : ℝ → ℝ} {X : ℝ}
    (hH : H ≠ 0)
    (hlam₁ : ∀ᶠ x in nhds X, DifferentiableAt ℝ lam x)
    (hlam₂ : DifferentiableAt ℝ (deriv lam) X)
    (hnz : ∀ᶠ x in nhds X, lam x ≠ 0) :
    (lam X ^ 2 / H) *
        (1 + (1 / 12 : ℝ) *
            (xiDeriv H lam (xiDeriv H lam (fun x => physicalThickness H (lam x))) X /
              physicalThickness H (lam X)) -
          (1 / 8 : ℝ) *
            (xiDeriv H lam (fun x => physicalThickness H (lam x)) X /
              physicalThickness H (lam X)) ^ 2) =
      lam X ^ 2 / H +
        (lam X ^ 2 / H) *
          (-(1 / 12 : ℝ) * (H ^ 2 / lam X ^ 5) * deriv (deriv lam) X) +
        (5 / 24 : ℝ) * H * (deriv lam X ^ 2 / lam X ^ 4) := by
  rw [xiSecondDeriv_physicalThickness_div hH hlam₁ hlam₂ hnz,
    xiDeriv_physicalThickness_div_sq hH hlam₁.self_of_nhds hnz.self_of_nhds]
  have hX : lam X ≠ 0 := hnz.self_of_nhds
  field_simp [hH, hX]
  ring

/-! ## Section IV.B: Localized Lagrangian with Non-Trivial Metric -/

/-- Nominal electrostatic energy density $P_e(\lambda) = \frac{\varepsilon V_0^2 \lambda^2}{2 H^2}$
of the unperturbed uniform state (`m0903a.tex:110, 127`). -/
noncomputable def nominalElectrostaticEnergy (ε V₀ H lam : ℝ) : ℝ :=
  ε * V₀ ^ 2 * lam ^ 2 / (2 * H ^ 2)

theorem nominalElectrostaticEnergy_def (ε V₀ H lam : ℝ) :
    nominalElectrostaticEnergy ε V₀ H lam =
      ε * V₀ ^ 2 * lam ^ 2 / (2 * H ^ 2) := by
  rfl

@[simp]
theorem nominalElectrostaticEnergy_apply (ε V₀ H lam : ℝ) :
    nominalElectrostaticEnergy ε V₀ H lam =
      ε * V₀ ^ 2 * lam ^ 2 / (2 * H ^ 2) := by
  rfl

/-- Unperturbed uniform energy landscape
$\mathcal{L}_0(\lambda) = H W(\lambda) - P_e(\lambda) H$ (`m0903a.tex:110`). -/
noncomputable def uniformLagrangian (H ε V₀ : ℝ) (W : ℝ → ℝ) (lam : ℝ) : ℝ :=
  H * W lam - nominalElectrostaticEnergy ε V₀ H lam * H

theorem uniformLagrangian_def (H ε V₀ : ℝ) (W : ℝ → ℝ) (lam : ℝ) :
    uniformLagrangian H ε V₀ W lam =
      H * W lam - nominalElectrostaticEnergy ε V₀ H lam * H := by
  rfl

theorem uniformLagrangian_eq (H ε V₀ : ℝ) (W : ℝ → ℝ) (lam : ℝ) (hH : H ≠ 0) :
    uniformLagrangian H ε V₀ W lam =
      H * W lam - ε * V₀ ^ 2 * lam ^ 2 / (2 * H) := by
  rw [uniformLagrangian_def, nominalElectrostaticEnergy_apply]
  field_simp [hH]

/-- **Exact Topological Mass Term (`m0903a.tex:114`)**:
$$M(\lambda) = \frac{\varepsilon V_0^2 H}{24 \lambda^4}.$$ -/
noncomputable def topologicalMass (ε V₀ H lam : ℝ) : ℝ :=
  ε * V₀ ^ 2 * H / (24 * lam ^ 4)

theorem topologicalMass_def (ε V₀ H lam : ℝ) :
    topologicalMass ε V₀ H lam = ε * V₀ ^ 2 * H / (24 * lam ^ 4) := by
  rfl

@[simp]
theorem topologicalMass_apply (ε V₀ H lam : ℝ) :
    topologicalMass ε V₀ H lam = ε * V₀ ^ 2 * H / (24 * lam ^ 4) := by
  rfl

theorem topologicalMass_pos {ε V₀ H lam : ℝ}
    (hε : 0 < ε) (hV₀ : V₀ ≠ 0) (hH : 0 < H) (hlam : lam ≠ 0) :
    0 < topologicalMass ε V₀ H lam := by
  rw [topologicalMass_apply]
  have hV2 : 0 < V₀ ^ 2 := sq_pos_of_ne_zero hV₀
  have hlam4 : 0 < lam ^ 4 := by
    have h2 : 0 < lam ^ 2 := sq_pos_of_ne_zero hlam
    nlinarith
  positivity

/-- Strong nonlinear $\lambda^{-4}$ scaling of the topological mass term (`m0903a.tex:114`). -/
theorem topologicalMass_mul_scale (ε V₀ H c lam : ℝ) :
    topologicalMass ε V₀ H (c * lam) =
      c⁻¹ ^ 4 * topologicalMass ε V₀ H lam := by
  rw [topologicalMass_apply, topologicalMass_apply]
  ring

/-- **Equation (9) (Exact Localized Lagrangian Density, `m0903a.tex:107–109`)**:
$$\mathcal{L} = H W(\lambda) - \frac{\varepsilon V_0^2 \lambda^2}{2H} +
\frac{\varepsilon V_0^2 H}{48 \lambda^4} \lambda_X^2.$$ -/
noncomputable def localizedLagrangian (H ε V₀ : ℝ) (W : ℝ → ℝ) (lam dlam : ℝ) : ℝ :=
  H * W lam - ε * V₀ ^ 2 * lam ^ 2 / (2 * H) +
    ε * V₀ ^ 2 * H / (48 * lam ^ 4) * dlam ^ 2

theorem localizedLagrangian_def (H ε V₀ : ℝ) (W : ℝ → ℝ) (lam dlam : ℝ) :
    localizedLagrangian H ε V₀ W lam dlam =
      H * W lam - ε * V₀ ^ 2 * lam ^ 2 / (2 * H) +
        ε * V₀ ^ 2 * H / (48 * lam ^ 4) * dlam ^ 2 := by
  rfl

/-- **Equation (10) (1D Nonlinear $\sigma$-Model Decomposition, `m0903a.tex:110–114`)**:
$$\mathcal{L}(\lambda, \lambda_X) =
\mathcal{L}_0(\lambda) + \frac{1}{2} M(\lambda) \lambda_X^2.$$ -/
theorem localizedLagrangian_eq_sigmaModel (H ε V₀ : ℝ) (W : ℝ → ℝ) (lam dlam : ℝ)
    (hH : H ≠ 0) :
    localizedLagrangian H ε V₀ W lam dlam =
      uniformLagrangian H ε V₀ W lam +
        (1 / 2 : ℝ) * topologicalMass ε V₀ H lam * dlam ^ 2 := by
  rw [localizedLagrangian_def, uniformLagrangian_eq H ε V₀ W lam hH, topologicalMass_apply]
  ring

/-- **Variational Reduction of Expanded Potential Energy to Equation (9) (`m0903a.tex:99–109`)**:
Under the second-order inverse metric expansion and vanishing far-field stretch gradients
$\lambda'(a) = \lambda'(b) = 0$, the potential energy integral converges exactly to the
localized Lagrangian integral $\int_a^b \mathcal{L}(\lambda(X), \lambda'(X))\,\mathrm{d}X$. -/
theorem expandedPotentialEnergy_eq_localizedLagrangianIntegral {H ε V₀ a b : ℝ}
    {W : ℝ → ℝ} {lam : ℝ → ℝ}
    (hH : H ≠ 0)
    (hlam₁ : ∀ x ∈ uIcc a b, DifferentiableAt ℝ lam x)
    (hlam₂ : ∀ x ∈ uIcc a b, DifferentiableAt ℝ (deriv lam) x)
    (hnz : ∀ x ∈ uIcc a b, lam x ≠ 0)
    (hInt₀ : IntervalIntegrable
      (fun x => H * W (lam x) - ε * V₀ ^ 2 * lam x ^ 2 / (2 * H)) volume a b)
    (hInt₂ : IntervalIntegrable
      (fun x => (lam x ^ 2 / H) *
        (-(1 / 12 : ℝ) * (H ^ 2 / lam x ^ 5) * deriv (deriv lam) x))
      volume a b)
    (hInt₁ : IntervalIntegrable
      (fun x => deriv lam x ^ 2 / lam x ^ 4) volume a b)
    (ha : deriv lam a = 0)
    (hb : deriv lam b = 0) :
    (∫ x in a..b,
        (H * W (lam x) - ε * V₀ ^ 2 * lam x ^ 2 / (2 * H))) -
      (ε * V₀ ^ 2 / 2) *
        ((∫ x in a..b,
            (lam x ^ 2 / H) *
              (-(1 / 12 : ℝ) * (H ^ 2 / lam x ^ 5) * deriv (deriv lam) x)) +
          (5 / 24 : ℝ) * H * ∫ x in a..b, deriv lam x ^ 2 / lam x ^ 4) =
      ∫ x in a..b, localizedLagrangian H ε V₀ W (lam x) (deriv lam x) := by
  have hInt₁' : IntervalIntegrable
      (fun x => (1 / 4 : ℝ) * H * (deriv lam x ^ 2 / lam x ^ 4)) volume a b :=
    hInt₁.const_mul ((1 / 4 : ℝ) * H)
  rw [secondOrderCurvatureIntegral_vanishingBoundary hH hlam₁ hlam₂ hnz hInt₂ hInt₁' ha hb]
  have hInt_kin : IntervalIntegrable
      (fun x => ε * V₀ ^ 2 * H / (48 * lam x ^ 4) * deriv lam x ^ 2) volume a b := by
    have hEq : (fun x => ε * V₀ ^ 2 * H / (48 * lam x ^ 4) * deriv lam x ^ 2) =
        fun x => (ε * V₀ ^ 2 * H / 48) * (deriv lam x ^ 2 / lam x ^ 4) := by
      ext x; ring
    rw [hEq]
    exact hInt₁.const_mul (ε * V₀ ^ 2 * H / 48)
  have hSplit :
      (∫ x in a..b, localizedLagrangian H ε V₀ W (lam x) (deriv lam x)) =
        (∫ x in a..b, (H * W (lam x) - ε * V₀ ^ 2 * lam x ^ 2 / (2 * H))) +
          (ε * V₀ ^ 2 * H / 48) * ∫ x in a..b, deriv lam x ^ 2 / lam x ^ 4 := by
    unfold localizedLagrangian
    rw [intervalIntegral.integral_add hInt₀ hInt_kin]
    congr 1
    have hEq : (fun x => ε * V₀ ^ 2 * H / (48 * lam x ^ 4) * deriv lam x ^ 2) =
        fun x => (ε * V₀ ^ 2 * H / 48) * (deriv lam x ^ 2 / lam x ^ 4) := by
      ext x; ring
    rw [hEq, intervalIntegral.integral_const_mul]
  rw [hSplit]
  ring

/-- **Variational Reduction to Equation (9) under Vanishing Far-Field Gradients
($R \to +\infty$, `m0903a.tex:99–109`)**:
For any global $C^2$ nonvanishing stretch profile $\lambda : \mathbb{R} \to \mathbb{R}$ approaching
nonzero far-field phases $\lambda(\pm\infty) = \lambda_{2,1}$ with vanishing far-field gradients
$\lambda_X(\pm\infty) = 0$ (such as a heteroclinic domain wall), the difference between the
second-order expanded potential energy functional on $[-R, R]$ and the localized Lagrangian
integral $\int_{-R}^{R} \mathcal{L}(\lambda(X), \lambda'(X))\,\mathrm{d}X$ vanishes as
$R \to +\infty$. -/
theorem expandedPotentialEnergy_tendsto_localizedLagrangianIntegral_farField
    {H ε V₀ lam₁ lam₂ : ℝ} {W : ℝ → ℝ} {lam : ℝ → ℝ}
    (hH : H ≠ 0)
    (hlam₁ : ∀ x : ℝ, DifferentiableAt ℝ lam x)
    (hlam₂ : ∀ x : ℝ, DifferentiableAt ℝ (deriv lam) x)
    (hnz : ∀ x : ℝ, lam x ≠ 0)
    (hInt₀ : ∀ R : ℝ, IntervalIntegrable
      (fun x => H * W (lam x) - ε * V₀ ^ 2 * lam x ^ 2 / (2 * H)) volume (-R) R)
    (hInt₂ : ∀ R : ℝ, IntervalIntegrable
      (fun x => (lam x ^ 2 / H) *
        (-(1 / 12 : ℝ) * (H ^ 2 / lam x ^ 5) * deriv (deriv lam) x))
      volume (-R) R)
    (hInt₁ : ∀ R : ℝ, IntervalIntegrable
      (fun x => deriv lam x ^ 2 / lam x ^ 4) volume (-R) R)
    (hLeft : Tendsto lam atBot (nhds lam₁))
    (hRight : Tendsto lam atTop (nhds lam₂))
    (hlam₁_nz : lam₁ ≠ 0)
    (hlam₂_nz : lam₂ ≠ 0)
    (hDerivLeft : Tendsto (deriv lam) atBot (nhds 0))
    (hDerivRight : Tendsto (deriv lam) atTop (nhds 0)) :
    Tendsto
      (fun R : ℝ =>
        ((∫ x in (-R)..R,
            (H * W (lam x) - ε * V₀ ^ 2 * lam x ^ 2 / (2 * H))) -
          (ε * V₀ ^ 2 / 2) *
            ((∫ x in (-R)..R,
                (lam x ^ 2 / H) *
                  (-(1 / 12 : ℝ) * (H ^ 2 / lam x ^ 5) * deriv (deriv lam) x)) +
              (5 / 24 : ℝ) * H * ∫ x in (-R)..R, deriv lam x ^ 2 / lam x ^ 4)) -
          ∫ x in (-R)..R, localizedLagrangian H ε V₀ W (lam x) (deriv lam x))
      atTop (nhds 0) := by
  have hIBP := secondOrderCurvatureIntegral_tendsto_farField hH hlam₁ hlam₂ hnz hInt₂
    (fun R => (hInt₁ R).const_mul ((1 / 4 : ℝ) * H))
    hLeft hRight hlam₁_nz hlam₂_nz hDerivLeft hDerivRight
  have hScaled := hIBP.const_mul (-(ε * V₀ ^ 2 / 2))
  rw [mul_zero] at hScaled
  refine hScaled.congr (fun R => ?_)
  have hInt_kin : IntervalIntegrable
      (fun x => ε * V₀ ^ 2 * H / (48 * lam x ^ 4) * deriv lam x ^ 2) volume (-R) R := by
    have hEq : (fun x => ε * V₀ ^ 2 * H / (48 * lam x ^ 4) * deriv lam x ^ 2) =
        fun x => (ε * V₀ ^ 2 * H / 48) * (deriv lam x ^ 2 / lam x ^ 4) := by
      ext x; ring
    rw [hEq]
    exact (hInt₁ R).const_mul (ε * V₀ ^ 2 * H / 48)
  have hSplit :
      (∫ x in (-R)..R, localizedLagrangian H ε V₀ W (lam x) (deriv lam x)) =
        (∫ x in (-R)..R, (H * W (lam x) - ε * V₀ ^ 2 * lam x ^ 2 / (2 * H))) +
          (ε * V₀ ^ 2 * H / 48) * ∫ x in (-R)..R, deriv lam x ^ 2 / lam x ^ 4 := by
    unfold localizedLagrangian
    rw [intervalIntegral.integral_add (hInt₀ R) hInt_kin]
    congr 1
    have hEq : (fun x => ε * V₀ ^ 2 * H / (48 * lam x ^ 4) * deriv lam x ^ 2) =
        fun x => (ε * V₀ ^ 2 * H / 48) * (deriv lam x ^ 2 / lam x ^ 4) := by
      ext x; ring
    rw [hEq, intervalIntegral.integral_const_mul]
  rw [hSplit]
  ring

/-! ## Section V: Hyperelastic Constitutive Formulation -/

/-- Dimensionless first invariant excess $I_1 - 3 = \lambda^2 + \lambda^{-2} - 2$ under
plane-strain incompressible deformation ($\lambda_1 = \lambda, \lambda_2 = \lambda^{-1},
\lambda_3 = 1$, `m0903a.tex:122`). -/
noncomputable def gentInvariantExcess (lam : ℝ) : ℝ :=
  lam ^ 2 + lam⁻¹ ^ 2 - 2

theorem gentInvariantExcess_def (lam : ℝ) :
    gentInvariantExcess lam = lam ^ 2 + lam⁻¹ ^ 2 - 2 := by
  rfl

@[simp]
theorem gentInvariantExcess_one : gentInvariantExcess 1 = 0 := by
  simp [gentInvariantExcess]
  ring

theorem gentInvariantExcess_inv (lam : ℝ) :
    gentInvariantExcess lam⁻¹ = gentInvariantExcess lam := by
  simp [gentInvariantExcess, add_comm]

theorem gentInvariantExcess_eq_sq {lam : ℝ} (hlam : lam ≠ 0) :
    gentInvariantExcess lam = (lam - lam⁻¹) ^ 2 := by
  rw [gentInvariantExcess_def]
  field_simp [hlam]
  ring

theorem gentInvariantExcess_nonneg {lam : ℝ} (hlam : lam ≠ 0) :
    0 ≤ gentInvariantExcess lam := by
  rw [gentInvariantExcess_eq_sq hlam]
  exact sq_nonneg _

/-- **Equation (11) (Gent Hyperelastic Strain Energy Density, `m0903a.tex:121–124`)**:
$$W(\lambda) = -\frac{\mu J_m}{2} \ln\left(1 - \frac{\lambda^2 + \lambda^{-2} - 2}{J_m}\right),$$
where $\mu$ is the initial shear modulus and $J_m$ is the dimensionless limit of the first
invariant. -/
noncomputable def gentStrainEnergy (μ J_m lam : ℝ) : ℝ :=
  -(μ * J_m / 2) * Real.log (1 - (lam ^ 2 + lam⁻¹ ^ 2 - 2) / J_m)

theorem gentStrainEnergy_def (μ J_m lam : ℝ) :
    gentStrainEnergy μ J_m lam =
      -(μ * J_m / 2) * Real.log (1 - (lam ^ 2 + lam⁻¹ ^ 2 - 2) / J_m) := by
  rfl

@[simp]
theorem gentStrainEnergy_one (μ J_m : ℝ) :
    gentStrainEnergy μ J_m 1 = 0 := by
  rw [gentStrainEnergy_def]
  norm_num

theorem gentStrainEnergy_inv (μ J_m lam : ℝ) :
    gentStrainEnergy μ J_m lam⁻¹ = gentStrainEnergy μ J_m lam := by
  rw [gentStrainEnergy_def, gentStrainEnergy_def, inv_inv, add_comm (lam⁻¹ ^ 2) (lam ^ 2)]

/-- On the physically admissible stretch domain $0 \le \lambda^2 + \lambda^{-2} - 2 < J_m$
with $\mu > 0$ and $J_m > 0$, the Gent strain energy density is non-negative. -/
theorem gentStrainEnergy_nonneg {μ J_m lam : ℝ}
    (hμ : 0 ≤ μ) (hJm : 0 < J_m) (hlam : lam ≠ 0)
    (hAdm : lam ^ 2 + lam⁻¹ ^ 2 - 2 < J_m) :
    0 ≤ gentStrainEnergy μ J_m lam := by
  rw [gentStrainEnergy_def]
  have hEx : 0 ≤ lam ^ 2 + lam⁻¹ ^ 2 - 2 := gentInvariantExcess_nonneg hlam
  have hpos : 0 < 1 - (lam ^ 2 + lam⁻¹ ^ 2 - 2) / J_m := by
    have : (lam ^ 2 + lam⁻¹ ^ 2 - 2) / J_m < 1 := (div_lt_one hJm).mpr hAdm
    linarith
  have hle : 1 - (lam ^ 2 + lam⁻¹ ^ 2 - 2) / J_m ≤ 1 := by
    have : 0 ≤ (lam ^ 2 + lam⁻¹ ^ 2 - 2) / J_m := div_nonneg hEx (le_of_lt hJm)
    linarith
  have hlog : Real.log (1 - (lam ^ 2 + lam⁻¹ ^ 2 - 2) / J_m) ≤ 0 :=
    Real.log_nonpos (le_of_lt hpos) hle
  have hcoef : -(μ * J_m / 2) ≤ 0 := by
    have : 0 ≤ μ * J_m / 2 := by positivity
    linarith
  exact mul_nonneg_of_nonpos_of_nonpos hcoef hlog

/-- First derivative of the Gent strain energy density:
$$W'(\lambda) = \frac{\mu J_m (\lambda - \lambda^{-3})}{J_m - (\lambda^2 + \lambda^{-2} - 2)}.$$ -/
theorem hasDerivAt_gentStrainEnergy {μ J_m lam : ℝ}
    (hJm : J_m ≠ 0) (hlam : lam ≠ 0)
    (hAdm : 1 - (lam ^ 2 + lam⁻¹ ^ 2 - 2) / J_m ≠ 0) :
    HasDerivAt (gentStrainEnergy μ J_m)
      (μ * J_m * (lam - lam⁻¹ ^ 3) / (J_m - (lam ^ 2 + lam⁻¹ ^ 2 - 2))) lam := by
  have hpow1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * lam) lam := by
    have hp := hasDerivAt_pow 2 lam
    refine hp.congr_deriv ?_
    ring
  have hpow2 : HasDerivAt (fun x : ℝ => x⁻¹ ^ 2) (-2 * lam⁻¹ ^ 3) lam := by
    have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-(lam ^ 2)⁻¹) lam := hasDerivAt_inv hlam
    have hp := hinv.pow 2
    change HasDerivAt (fun x : ℝ => x⁻¹ ^ 2) _ lam at hp
    refine hp.congr_deriv ?_
    norm_num
    field_simp [hlam]
  have hExcess : HasDerivAt (fun x : ℝ => x ^ 2 + x⁻¹ ^ 2 - 2)
      (2 * lam - 2 * lam⁻¹ ^ 3) lam := by
    have hadd := (hpow1.add hpow2).sub_const (2 : ℝ)
    refine hadd.congr_deriv ?_
    ring
  have hArg : HasDerivAt (fun x : ℝ => 1 - (x ^ 2 + x⁻¹ ^ 2 - 2) / J_m)
      (-(2 * lam - 2 * lam⁻¹ ^ 3) / J_m) lam := by
    have hdiv := hExcess.div_const J_m
    have hsub := (hasDerivAt_const lam (1 : ℝ)).sub hdiv
    refine hsub.congr_deriv ?_
    ring
  have hLog := hArg.log hAdm
  have hFull := hLog.const_mul (-(μ * J_m / 2))
  change HasDerivAt (gentStrainEnergy μ J_m) _ lam at hFull
  refine hFull.congr_deriv ?_
  have hSub_nz : J_m - (lam ^ 2 + lam⁻¹ ^ 2 - 2) ≠ 0 := by
    intro hzero
    apply hAdm
    rw [sub_eq_zero] at hzero
    rw [← hzero, div_self hJm, sub_self]
  field_simp [hJm, hlam, hAdm, hSub_nz]

/-- **Infinite Strain-Stiffening Energy Barrier of the Gent Model (`m0903a.tex:131`)**:
As the dimensionless extensibility slack $u = 1 - (\lambda^2 + \lambda^{-2} - 2) / J_m \to 0^+$
(i.e. as $\lambda$ approaches the locking stretch determined by $J_m$), the Gent strain energy
$W = -\frac{\mu J_m}{2}\ln u$ diverges to $+\infty$. -/
theorem tendsto_gentStrainEnergy_barrier_atTop {μ J_m : ℝ}
    (hμ : 0 < μ) (hJm : 0 < J_m) :
    Tendsto (fun u : ℝ => -(μ * J_m / 2) * Real.log u)
      (nhdsWithin 0 (Ioi 0)) atTop := by
  have hcoef : 0 < μ * J_m / 2 := by positivity
  have hneg : Tendsto (fun u : ℝ => -Real.log u) (nhdsWithin 0 (Ioi 0)) atTop :=
    Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hmul := Filter.Tendsto.const_mul_atTop hcoef hneg
  refine hmul.congr ?_
  intro u
  ring

/-- **Direct Locking-Stretch Divergence of the Gent Strain Energy (`m0903a.tex:122, 131`)**:
If $\lambda_{\max} > 1$ is the physical locking stretch determined by
$\lambda_{\max}^2 + \lambda_{\max}^{-2} - 2 = J_m$, then $W(\lambda) \to +\infty$ as
$\lambda \to \lambda_{\max}^-$. -/
theorem tendsto_gentStrainEnergy_lockingStretch_atTop {μ J_m lam_max : ℝ}
    (hμ : 0 < μ) (hJm : 0 < J_m) (hMax : 1 < lam_max)
    (hLock : lam_max ^ 2 + lam_max⁻¹ ^ 2 - 2 = J_m) :
    Tendsto (gentStrainEnergy μ J_m) (nhdsWithin lam_max (Iio lam_max)) atTop := by
  let u : ℝ → ℝ := fun x => 1 - (x ^ 2 + x⁻¹ ^ 2 - 2) / J_m
  have hu_cont : ContinuousAt u lam_max := by
    have hnz : lam_max ≠ 0 := by linarith
    refine continuousAt_const.sub ((((continuousAt_id.pow 2).add
      ((continuousAt_id.inv₀ hnz).pow 2)).sub continuousAt_const).div_const J_m)
  have hu_val : u lam_max = 0 := by
    dsimp [u]
    rw [hLock, div_self (ne_of_gt hJm), sub_self]
  have hu_pos : ∀ᶠ x in nhdsWithin lam_max (Iio lam_max), u x ∈ Ioi (0 : ℝ) := by
    have hIoo : Ioo (1 : ℝ) lam_max ∈ nhdsWithin lam_max (Iio lam_max) :=
      Ioo_mem_nhdsLT hMax
    filter_upwards [hIoo] with x hx
    dsimp [u]
    rw [mem_Ioi, sub_pos, div_lt_one hJm, ← hLock]
    have hx_pos : 0 < x := by linarith [hx.1]
    have hM_pos : 0 < lam_max := by linarith
    have hprod_gt : 1 < x * lam_max := by nlinarith [hx.1]
    have hsub :
        (lam_max ^ 2 + lam_max⁻¹ ^ 2 - 2) - (x ^ 2 + x⁻¹ ^ 2 - 2) =
          (lam_max ^ 2 - x ^ 2) * (1 - 1 / (x ^ 2 * lam_max ^ 2)) := by
      field_simp [ne_of_gt hx_pos, ne_of_gt hM_pos]
      ring
    have h1 : 0 < lam_max ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have h2 : 0 < 1 - 1 / (x ^ 2 * lam_max ^ 2) := by
      have hsq : 1 < x ^ 2 * lam_max ^ 2 := by nlinarith [hprod_gt]
      have hdiv : 1 / (x ^ 2 * lam_max ^ 2) < 1 := (div_lt_one (by positivity)).mpr hsq
      linarith
    linarith [mul_pos h1 h2]
  have hu_tendsto : Tendsto u (nhdsWithin lam_max (Iio lam_max)) (nhdsWithin 0 (Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u
      (hu_val ▸ hu_cont.tendsto.mono_left nhdsWithin_le_nhds) hu_pos
  exact (tendsto_gentStrainEnergy_barrier_atTop hμ hJm).comp hu_tendsto

/-- Effective homogeneous energy density $W(\lambda) - P_e(\lambda)$ of the unperturbed uniform
state (`m0903a.tex:127–130`). -/
noncomputable def effectiveEnergyDensity (W : ℝ → ℝ) (ε V₀ H lam : ℝ) : ℝ :=
  W lam - nominalElectrostaticEnergy ε V₀ H lam

theorem effectiveEnergyDensity_def (W : ℝ → ℝ) (ε V₀ H lam : ℝ) :
    effectiveEnergyDensity W ε V₀ H lam =
      W lam - nominalElectrostaticEnergy ε V₀ H lam := by
  rfl

/-- First derivative of the nominal electrostatic energy density:
$P_e'(\lambda) = \frac{\varepsilon V_0^2 \lambda}{H^2}$. -/
theorem hasDerivAt_nominalElectrostaticEnergy (ε V₀ H lam : ℝ) :
    HasDerivAt (nominalElectrostaticEnergy ε V₀ H)
      (ε * V₀ ^ 2 * lam / H ^ 2) lam := by
  unfold nominalElectrostaticEnergy
  have hpow := hasDerivAt_pow 2 lam
  have hmul := (hpow.const_mul (ε * V₀ ^ 2)).div_const (2 * H ^ 2)
  refine hmul.congr_deriv ?_
  ring

@[simp]
theorem deriv_nominalElectrostaticEnergy (ε V₀ H lam : ℝ) :
    deriv (nominalElectrostaticEnergy ε V₀ H) lam =
      ε * V₀ ^ 2 * lam / H ^ 2 :=
  (hasDerivAt_nominalElectrostaticEnergy ε V₀ H lam).deriv

/-- Second derivative of the nominal electrostatic energy density:
$P_e''(\lambda) = \frac{\varepsilon V_0^2}{H^2}$. -/
@[simp]
theorem secondDeriv_nominalElectrostaticEnergy (ε V₀ H lam : ℝ) :
    deriv (deriv (nominalElectrostaticEnergy ε V₀ H)) lam =
      ε * V₀ ^ 2 / H ^ 2 := by
  have hEq : deriv (nominalElectrostaticEnergy ε V₀ H) =
      fun x : ℝ => (ε * V₀ ^ 2 / H ^ 2) * x := by
    ext x
    rw [deriv_nominalElectrostaticEnergy]
    ring
  rw [hEq]
  simp

/-- **Equation (12) (Loss of Ellipticity and Spinodal Instability, `m0903a.tex:127–130`)**:
The homogeneous state becomes unstable when the Hessian of the effective energy landscape
loses positive definiteness:
$$\frac{\partial^2}{\partial\lambda^2}\left[W(\lambda) - P_e(\lambda)\right] \le 0.$$ -/
def IsSpinodalUnstable (W : ℝ → ℝ) (ε V₀ H lam : ℝ) : Prop :=
  deriv (deriv (effectiveEnergyDensity W ε V₀ H)) lam ≤ 0

theorem isSpinodalUnstable_def (W : ℝ → ℝ) (ε V₀ H lam : ℝ) :
    IsSpinodalUnstable W ε V₀ H lam ↔
      deriv (deriv (effectiveEnergyDensity W ε V₀ H)) lam ≤ 0 := by
  rfl

@[simp]
theorem isSpinodalUnstable_iff (W : ℝ → ℝ) (ε V₀ H lam : ℝ) :
    IsSpinodalUnstable W ε V₀ H lam ↔
      deriv (deriv (effectiveEnergyDensity W ε V₀ H)) lam ≤ 0 := by
  rfl

/-- **Explicit Threshold Form of the Spinodal Condition (`m0903a.tex:127–130`)**:
For any elastic strain energy $W$ twice differentiable near $\lambda$, loss of ellipticity
$\partial_\lambda^2 [W(\lambda) - P_e(\lambda)] \le 0$ holds if and only if the elastic tangent
modulus falls below the electrostatic softening curvature:
$$W''(\lambda) \le \frac{\varepsilon V_0^2}{H^2}.$$ -/
theorem isSpinodalUnstable_iff_secondDeriv_le {W : ℝ → ℝ} {ε V₀ H lam : ℝ}
    (hW₁ : ∀ᶠ x in nhds lam, DifferentiableAt ℝ W x)
    (hW₂ : DifferentiableAt ℝ (deriv W) lam) :
    IsSpinodalUnstable W ε V₀ H lam ↔
      deriv (deriv W) lam ≤ ε * V₀ ^ 2 / H ^ 2 := by
  have h1 :
      deriv (effectiveEnergyDensity W ε V₀ H) =ᶠ[nhds lam]
        fun x => deriv W x - (ε * V₀ ^ 2 / H ^ 2) * x := by
    filter_upwards [hW₁] with x hx
    have hd := hx.hasDerivAt.sub (hasDerivAt_nominalElectrostaticEnergy ε V₀ H x)
    have hd' : deriv (effectiveEnergyDensity W ε V₀ H) x =
        deriv W x - ε * V₀ ^ 2 * x / H ^ 2 := hd.deriv
    rw [hd']
    ring
  have h2 : deriv (deriv (effectiveEnergyDensity W ε V₀ H)) lam =
      deriv (deriv W) lam - ε * V₀ ^ 2 / H ^ 2 := by
    rw [h1.deriv_eq]
    have hd2 : HasDerivAt (fun x : ℝ => (ε * V₀ ^ 2 / H ^ 2) * x)
        (ε * V₀ ^ 2 / H ^ 2) lam := by
      simpa using (hasDerivAt_id lam).const_mul (ε * V₀ ^ 2 / H ^ 2)
    exact (hW₂.hasDerivAt.sub hd2).deriv
  rw [isSpinodalUnstable_iff, h2, sub_nonpos]

/-- Second derivative of the Gent strain energy density on the admissible domain
$J_m - (\lambda^2 + \lambda^{-2} - 2) \ne 0$:
$$W''(\lambda) = \mu J_m \frac{(1 + 3\lambda^{-4})(J_m - (\lambda^2 + \lambda^{-2} - 2)) +
2(\lambda - \lambda^{-3})^2}{(J_m - (\lambda^2 + \lambda^{-2} - 2))^2}.$$ -/
theorem hasDerivAt_deriv_gentStrainEnergy {μ J_m lam : ℝ}
    (hJm : J_m ≠ 0) (hlam : lam ≠ 0)
    (hAdm : 1 - (lam ^ 2 + lam⁻¹ ^ 2 - 2) / J_m ≠ 0) :
    HasDerivAt (deriv (gentStrainEnergy μ J_m))
      (μ * J_m *
        ((1 + 3 * lam⁻¹ ^ 4) * (J_m - (lam ^ 2 + lam⁻¹ ^ 2 - 2)) +
          2 * (lam - lam⁻¹ ^ 3) ^ 2) /
        (J_m - (lam ^ 2 + lam⁻¹ ^ 2 - 2)) ^ 2) lam := by
  let f : ℝ → ℝ := fun x =>
    μ * J_m * (x - x⁻¹ ^ 3) / (J_m - (x ^ 2 + x⁻¹ ^ 2 - 2))
  have hCont_arg : ContinuousAt (fun x : ℝ => 1 - (x ^ 2 + x⁻¹ ^ 2 - 2) / J_m) lam :=
    continuousAt_const.sub ((((continuousAt_id.pow 2).add
      ((continuousAt_id.inv₀ hlam).pow 2)).sub continuousAt_const).div_const J_m)
  have hEv_nz : ∀ᶠ x in nhds lam, x ≠ 0 := continuousAt_id.eventually_ne hlam
  have hEv_adm : ∀ᶠ x in nhds lam, 1 - (x ^ 2 + x⁻¹ ^ 2 - 2) / J_m ≠ 0 :=
    hCont_arg.eventually_ne hAdm
  have hEq : deriv (gentStrainEnergy μ J_m) =ᶠ[nhds lam] f := by
    filter_upwards [hEv_nz, hEv_adm] with x hx_nz hx_adm
    exact (hasDerivAt_gentStrainEnergy hJm hx_nz hx_adm).deriv
  have hDen_nz : J_m - (lam ^ 2 + lam⁻¹ ^ 2 - 2) ≠ 0 := by
    intro hzero
    apply hAdm
    rw [sub_eq_zero] at hzero
    rw [← hzero, div_self hJm, sub_self]
  have hInv : HasDerivAt (fun x : ℝ => x⁻¹) (-(lam ^ 2)⁻¹) lam := hasDerivAt_inv hlam
  have hNum : HasDerivAt (fun x : ℝ => μ * J_m * (x - x⁻¹ ^ 3))
      (μ * J_m * (1 + 3 * lam⁻¹ ^ 4)) lam := by
    have hp3 : HasDerivAt (fun x : ℝ => x⁻¹ ^ 3) (-3 * lam⁻¹ ^ 4) lam := by
      have hp := hInv.pow 3
      change HasDerivAt (fun x : ℝ => x⁻¹ ^ 3) _ lam at hp
      refine hp.congr_deriv ?_
      norm_num
      field_simp [hlam]
    have hsub := ((hasDerivAt_id lam).sub hp3).const_mul (μ * J_m)
    refine hsub.congr_deriv ?_
    ring
  have hDen : HasDerivAt (fun x : ℝ => J_m - (x ^ 2 + x⁻¹ ^ 2 - 2))
      (-(2 * lam - 2 * lam⁻¹ ^ 3)) lam := by
    have hp1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * lam) lam := by
      refine (hasDerivAt_pow 2 lam).congr_deriv ?_; ring
    have hp2 : HasDerivAt (fun x : ℝ => x⁻¹ ^ 2) (-2 * lam⁻¹ ^ 3) lam := by
      have hp := hInv.pow 2
      change HasDerivAt (fun x : ℝ => x⁻¹ ^ 2) _ lam at hp
      refine hp.congr_deriv ?_
      norm_num
      field_simp [hlam]
    have hd := (hasDerivAt_const lam J_m).sub ((hp1.add hp2).sub_const 2)
    refine hd.congr_deriv ?_
    ring
  have hQuo := (hNum.div hDen hDen_nz).congr_of_eventuallyEq hEq
  refine hQuo.congr_deriv ?_
  field_simp [hDen_nz, hlam]
  ring

/-- **Concrete Gent-Model Spinodal Instability and Re-Stabilization (`m0903a.tex:120–131`)**:
For the Gent dielectric elastomer with $\mu = 1, J_m = 100, H = 1, \varepsilon = 1, V_0 = 3/2$
(electrostatic softening curvature $\varepsilon V_0^2 / H^2 = 9/4$):
1. At the undeformed thick state $\lambda = 1$, $W''(1) = 4 > 9/4$ (elliptic / stable);
2. At intermediate stretch $\lambda = 2$, $W''(2) < 9/4$ (spinodal instability, Equation (12));
3. At high stretch $\lambda = 9$ near the locking barrier, $W''(9) > 9/4$ (re-stabilized thin
   phase). -/
theorem gentModel_spinodal_and_restabilization :
    ¬ IsSpinodalUnstable (gentStrainEnergy 1 100) 1 (3 / 2) 1 1 ∧
    IsSpinodalUnstable (gentStrainEnergy 1 100) 1 (3 / 2) 1 2 ∧
    ¬ IsSpinodalUnstable (gentStrainEnergy 1 100) 1 (3 / 2) 1 9 := by
  have hDiff_at : ∀ lam : ℝ, lam ≠ 0 →
      1 - (lam ^ 2 + lam⁻¹ ^ 2 - 2) / (100 : ℝ) ≠ 0 →
      (∀ᶠ x in nhds lam, DifferentiableAt ℝ (gentStrainEnergy 1 100) x) ∧
      DifferentiableAt ℝ (deriv (gentStrainEnergy 1 100)) lam ∧
      deriv (deriv (gentStrainEnergy 1 100)) lam =
        100 * ((1 + 3 * lam⁻¹ ^ 4) * (100 - (lam ^ 2 + lam⁻¹ ^ 2 - 2)) +
          2 * (lam - lam⁻¹ ^ 3) ^ 2) /
        (100 - (lam ^ 2 + lam⁻¹ ^ 2 - 2)) ^ 2 := by
    intro lam hnz hadm
    have hCont : ContinuousAt (fun x : ℝ => 1 - (x ^ 2 + x⁻¹ ^ 2 - 2) / (100 : ℝ)) lam :=
      continuousAt_const.sub ((((continuousAt_id.pow 2).add
        ((continuousAt_id.inv₀ hnz).pow 2)).sub continuousAt_const).div_const 100)
    have hEv1 : ∀ᶠ x in nhds lam, DifferentiableAt ℝ (gentStrainEnergy 1 100) x := by
      filter_upwards [continuousAt_id.eventually_ne hnz, hCont.eventually_ne hadm] with x hx1 hx2
      exact (hasDerivAt_gentStrainEnergy (by norm_num) hx1 hx2).differentiableAt
    have hd2 := hasDerivAt_deriv_gentStrainEnergy (μ := 1) (J_m := 100) (by norm_num) hnz hadm
    refine ⟨hEv1, hd2.differentiableAt, ?_⟩
    simpa [one_mul] using hd2.deriv
  obtain ⟨h1a, h1b, h1c⟩ := hDiff_at 1 (by norm_num) (by norm_num)
  obtain ⟨h2a, h2b, h2c⟩ := hDiff_at 2 (by norm_num) (by norm_num)
  obtain ⟨h9a, h9b, h9c⟩ := hDiff_at 9 (by norm_num) (by norm_num)
  rw [isSpinodalUnstable_iff_secondDeriv_le h1a h1b, h1c,
    isSpinodalUnstable_iff_secondDeriv_le h2a h2b, h2c,
    isSpinodalUnstable_iff_secondDeriv_le h9a h9b, h9c]
  norm_num

/-- Scaling relation $\mathcal{L}_0(\lambda) = H (W(\lambda) - P_e(\lambda))$ between the
uniform Lagrangian density and the effective energy density (`m0903a.tex:110, 129`). -/
theorem uniformLagrangian_eq_mul_effectiveEnergyDensity (H ε V₀ : ℝ) (W : ℝ → ℝ) (lam : ℝ) :
    uniformLagrangian H ε V₀ W lam = H * effectiveEnergyDensity W ε V₀ H lam := by
  rw [uniformLagrangian_def, effectiveEnergyDensity_def]
  ring

end Papers.arxiv_2609_03913

end
